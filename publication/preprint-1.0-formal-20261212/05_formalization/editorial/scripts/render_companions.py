#!/usr/bin/env python3
"""Render the Poisson formal companions using Pandoc and XeLaTeX.

Use --preview only before the immutable source commit has been supplied.
Final builds require the concrete source link and produce auditable hashes.
The original manuscript PDFs are never read or written by this script.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent.parent
LAYOUT = ROOT / "layout"
TMP = ROOT / "tmp/pdfs"
RECORDS = ROOT / "validation/render"
PDFS = ROOT / "output/pdf"
TEX = ROOT / "output/tex"
MARKER = "__POISSON_SOURCE_COMMIT__"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def pandoc(text, target="latex"):
    return subprocess.run([
        "pandoc",
        "--from=markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+autolink_bare_uris-smart",
        "--to="+target, "--no-highlight", "--wrap=none"
    ], input=text, text=True, capture_output=True, check=True).stdout

def collect_math(node):
    if isinstance(node, dict):
        if node.get("t") == "Math":
            yield node["c"][1]
        for value in node.values():
            yield from collect_math(value)
    elif isinstance(node, list):
        for value in node:
            yield from collect_math(value)

def break_code(match):
    value = match.group(1)
    if re.fullmatch(r"[0-9a-f]{35,}", value):
        value = r"\allowbreak{}".join(re.findall(".{1,8}", value))
    value = re.sub(r"(?<=[a-z])(?=[A-Z])", r"\\allowbreak{}", value)
    value = value.replace(r"\_", r"\_\allowbreak{}")
    value = value.replace(".", r".\allowbreak{}").replace("/", r"/\allowbreak{}").replace("-", r"-\allowbreak{}")
    return r"\texttt{" + value.removesuffix(r"\allowbreak{}") + "}"

def build(language, preview):
    md = ROOT / f"companion-{language}.md"
    original = md.read_text()
    config = json.loads((ROOT / "release-links.json").read_text())
    has_marker = MARKER in original
    if has_marker and not preview:
        raise SystemExit("Finalize the immutable source commit before a final render.")
    if not preview:
        commit = config.get("source_commit") or ""
        if not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise SystemExit("release-links.json must record the immutable source commit.")
        required = f'https://github.com/{config["repository"]}/tree/{commit}/{config["source_path"]}'
        if required not in original:
            raise SystemExit("The source URL disagrees with the release configuration.")
    forbidden = ["Private author review", "Revisión privada", "TODO", "FIXME", "reserved until", "pending DOI"]
    if any(s in original for s in forbidden):
        raise SystemExit("Unresolved review metadata in "+str(md))
    title, body = original.split("\n", 1)
    assert title.startswith("# ")
    metadata, heading = body.split("## ", 1)
    body = "## " + heading
    content = pandoc(body)
    content = re.sub(r"\\texttt\{([^{}]*)\}", break_code, content)
    content = re.sub(
        r"(?m)^([^\\\n][^\n]{0,179})\n\n(?=\\\[)",
        lambda m: r"\Needspace{5\baselineskip}"+"\n"+m.group(1)+"\n\n", content)
    preamble = (LAYOUT / f"series_{language}.tex").read_text()
    if language == "es":
        preamble = preamble.replace(
            r"\usepackage[spanish,es-noshorthands,es-tabla]{babel}",
            r"\usepackage[spanish,provide=*]{babel}")
    preamble += r"""
\usepackage{unicode-math}
\setmathfont{latinmodern-math.otf}
\AtBeginDocument{\let\setminus\smallsetminus}
\usepackage{enumitem}
\newcommand{\passthrough}[1]{#1}
\setlength{\tabcolsep}{4pt}
\setlength{\LTpost}{0.3\baselineskip}
\renewcommand{\arraystretch}{1.08}
\setlength{\parskip}{4pt plus 1pt}
\raggedbottom
\widowpenalty=10000 \clubpenalty=10000
\hypersetup{unicode=true,colorlinks=true,allcolors=blue!32!black,pdfauthor={Juan Pablo Traverso Gianini}}
"""
    header = re.sub(r"\\texttt\{([^{}]*)\}", break_code, pandoc(metadata.strip()).strip())
    tex = (
        preamble+"\n\\begin{document}\n\\begin{center}\n"
        +"{\\LARGE\\bfseries "+pandoc(title[2:]).strip()+"\\par}\n\\vspace{2mm}\n"
        +header+"\n\\end{center}\n\n"+content+"\n\\end{document}\n"
    )
    identifier = hashlib.sha256(tex.encode()).hexdigest()[:32]
    tex = tex.replace(
        r"\begin{document}",
        r"\AddToHook{shipout/firstpage}{\special{pdf:trailerid [ <"
        +identifier+"> <"+identifier+"> ]}}\n"+r"\begin{document}",1)
    work = TMP / md.stem
    work.mkdir(parents=True, exist_ok=True)
    path = work / (md.stem+".tex")
    path.write_text(tex)
    env = dict(os.environ)
    env["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    env["FORCE_SOURCE_DATE"] = "1"
    texmf = TMP/"texmf-var"
    env.update(
        TEXMF="{"+str(texmf)+",/usr/share/texlive/texmf-dist,/usr/share/texmf}",
        TEXMFVAR=str(texmf), TEXMFCONFIG=str(TMP/"texmf-config"),
        TEXMFCACHE=str(texmf), TEXFORMATS=str(texmf)+"//:")
    has_xelatex = shutil.which("xelatex") and shutil.which("kpsewhich") and subprocess.run(
        ["kpsewhich","xelatex.fmt"],capture_output=True,env=env).returncode==0
    if has_xelatex:
        command=["xelatex","-interaction=nonstopmode","-halt-on-error","-file-line-error",path.name]
        passes=2
    elif shutil.which("tectonic"):
        command=["tectonic","--keep-logs","--keep-intermediates",path.name]
        passes=1
    else:
        raise SystemExit("A complete XeLaTeX installation or Tectonic is required.")
    RECORDS.mkdir(parents=True,exist_ok=True)
    runs=[]
    for run in range(passes):
        p=subprocess.run(command,cwd=work,env=env,capture_output=True,text=True,timeout=1800)
        runs.append(f"Invocation {run+1}; exit {p.returncode}\n"+p.stdout+p.stderr)
        if p.returncode:
            (RECORDS/(md.stem+"-build.log")).write_text("\n".join(runs))
            print(p.stdout[-7000:])
            raise SystemExit(p.returncode)
    (RECORDS/(md.stem+"-build.log")).write_text("\n".join(runs))
    log=path.with_suffix(".log").read_text()
    (RECORDS/(md.stem+".log")).write_text(log)
    issues=[line for line in log.splitlines()
            if re.search(r"Overfull|Undefined control|undefined references|Missing character",line)]
    expressions=list(collect_math(json.loads(pandoc(original,"json"))))
    normalize=lambda s:re.sub(r"\s+","",s)
    normalized_tex=normalize(tex)
    missing=[m for m in expressions if normalize(m) not in normalized_tex]
    if missing:
        raise SystemExit("Mathematical expression was not preserved: "+repr(missing[:2]))
    pdf=path.with_suffix(".pdf")
    info=subprocess.run(["pdfinfo",str(pdf)],capture_output=True,text=True,check=True).stdout
    (RECORDS/(md.stem+"-pdfinfo.txt")).write_text(info)
    PDFS.mkdir(parents=True,exist_ok=True)
    TEX.mkdir(parents=True,exist_ok=True)
    pdf_target=PDFS/pdf.name
    tex_target=TEX/path.name
    shutil.copy2(pdf,pdf_target)
    shutil.copy2(path,tex_target)
    result={
        "status":"LAYOUT_REVIEW_REQUIRED" if issues else ("PREVIEW_ONLY" if preview else "PASS"),
        "preview":preview,"language":language,"source":str(md.relative_to(ROOT)),
        "pdf":str(pdf_target.relative_to(ROOT)),"tex":str(tex_target.relative_to(ROOT)),
        "source_sha256":sha(md),"tex_sha256":sha(tex_target),"pdf_sha256":sha(pdf_target),
        "pdf_bytes":pdf_target.stat().st_size,
        "math_expressions_preserved":len(expressions),
        "pages":int(re.search(r"Pages:\s+(\d+)",info).group(1)),
        "engine":subprocess.run([command[0],"--version"],capture_output=True,text=True,check=True).stdout.splitlines()[0],
        "pandoc":subprocess.run(["pandoc","--version"],capture_output=True,text=True,check=True).stdout.splitlines()[0],
        "tex_issues":issues,"visual_review":"PENDING","unresolved_source_marker":has_marker}
    (RECORDS/(md.stem+"-receipt.json")).write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:result[k] for k in ["language","status","pages","math_expressions_preserved","tex_issues"]}))
    return result

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--language",choices=["en","es"])
    parser.add_argument("--preview",action="store_true")
    args=parser.parse_args()
    results=[build(language,args.preview) for language in ([args.language] if args.language else ["en","es"])]
    receipt={
        "schema":"poisson-formal-companion-render-v1",
        "status":"PREVIEW_ONLY" if args.preview else ("PASS" if all(x["status"]=="PASS" for x in results) else "LAYOUT_REVIEW_REQUIRED"),
        "manuscript_version":"1.0","formal_revision":"2026-12-12","outputs":results,
        "layout_sources":{str(p.relative_to(ROOT)):sha(p) for p in [Path(__file__),*sorted(LAYOUT.glob("*.tex"))]}}
    (ROOT/"validation/PDF-RENDER-RECEIPT.json").write_text(json.dumps(receipt,indent=2)+"\n")

if __name__=="__main__":
    main()
