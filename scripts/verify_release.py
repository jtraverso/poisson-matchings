#!/usr/bin/env python3
"""Release gate for the bilingual Poisson preprint; requires the proof ZIP."""
from pathlib import Path
from zipfile import ZipFile
import hashlib, re, subprocess, sys, tempfile
R=Path(__file__).resolve().parents[1]
P=R/'preprints/POISSON'
DOI='10.5281/zenodo.24954502'
REPO='https://github.com/jtraverso/poisson-matchings'
def check(value,description):
    if not value: raise AssertionError(description)
    print('PASS:',description)
def verify():
    manuscript=P/'01_manuscript'
    formal=P/'05_formalization'
    source=R/'formalization'
    en=(manuscript/'poisson-matchings-en.tex').read_text()
    es=(manuscript/'poisson-matchings-es.tex').read_text()
    for lang,tex in [('en',en),('es',es)]:
        for ext in ('tex','md','pdf'):
            f=manuscript/f'poisson-matchings-{lang}.{ext}'
            check(f.is_file() and f.stat().st_size>8000,f'{lang} manuscript {ext}')
            f=formal/f'companion-{lang}.{ext}'
            check(f.is_file() and f.stat().st_size>1500,f'{lang} formal companion {ext}')
        md=(manuscript/f'poisson-matchings-{lang}.md').read_text()
        check(DOI in md and REPO in md and 'Claude Opus 5.5' in md,f'{lang} DOI, repository, AI clause')
        check('private_papers/' not in tex and 'independent audit' not in tex,f'{lang} clean public metadata')
    for label in ('label','ref','eqref','bibitem'):
        a=sorted(re.findall(r'\\'+label+r'\{([^}]+)\}',en))
        b=sorted(re.findall(r'\\'+label+r'\{([^}]+)\}',es))
        check(a==b,f'{label} parity in English and Spanish')
    for env in ('theorem','lemma','corollary','proof','equation','align*','figure','table'):
        check(en.count('\\begin{'+env+'}')==es.count('\\begin{'+env+'}') and
              en.count('\\end{'+env+'}')==es.count('\\end{'+env+'}'),f'{env} environment parity')
    check(en.count('\\bibitem')==es.count('\\bibitem')==11,'eleven identical citations')
    check('r^{-1/4}' in en and '3.460241' in en and 'r^{-1/4}' in es and '3.460241' in es,'critical mathematical results present')
    ax=(formal/'appendix-axioms.txt').read_bytes()
    check(ax.count(b'depends on axioms')==32 and b'sorry' not in ax and
          ax.count(b'[propext, Classical.choice, Quot.sound]')==32,'32 classical-axiom reports')
    proof=formal/'poisson-matchings-proof.zip'
    check(proof.is_file() and proof.stat().st_size>100000,'self-contained proof archive')
    with ZipFile(proof) as z:
        names=set(z.namelist())
        check(z.testzip() is None and len(names)==150 and len(z.namelist())==150,'proof ZIP integrity and source count')
        for name in ('lean-toolchain','lake-manifest.json','Poisson.lean','Poisson/LindemannBasic.lean',
                     'Poisson/AsymptoticOrder.lean','verification/appendix-axioms.txt',
                     'supplements/k6/verify.py','supplements/common-mean/bisect.py',
                     'supplements/common-mean/verify.py','supplements/capped/verify.py',
                     'scripts/check_sealed.py','certificates/certo/replay.py'):
            check(name in names,'proof archive contains '+name)
        check(z.read('verification/appendix-axioms.txt')==ax,'proof archive matches axiom audit')
        checks=[line.split('  ',1) for line in z.read('verification/sources.sha256').decode('utf8').splitlines() if line.strip()]
        check(all(name in names and hashlib.sha256(z.read(name)).hexdigest()==digest for digest,name in checks),
              f'proof ZIP: {len(checks)} pinned source SHA-256 checks')
        if source.exists():
            check((source/'Poisson/AsymptoticOrder.lean').is_file(),'complete Lean sources in repository')
            check(all((source/name).is_file() and hashlib.sha256((source/name).read_bytes()).hexdigest()==digest
                      for digest,name in checks),'repository matches proof source checksum manifest')
        with tempfile.TemporaryDirectory(prefix='poisson-capped-') as tmp:
            script=Path(tmp)/'verify.py'
            script.write_bytes(z.read('supplements/capped/verify.py'))
            proc=subprocess.run([sys.executable,str(script)],capture_output=True,text=True,timeout=120)
            check(proc.returncode==0,'strict capped-mass rational certificate (from proof ZIP)')
    check((R/'CITATION.cff').is_file() and REPO in (R/'CITATION.cff').read_text(),'official repository in CITATION.cff')
    import fitz
    for lang in ('en','es'):
        for stem,folder in [(f'poisson-matchings-{lang}',manuscript),(f'companion-{lang}',formal)]:
            with fitz.open(folder/(stem+'.pdf')) as pdf:
                txt='\n'.join(page.get_text() for page in pdf)
                check(DOI in txt and 1<=len(pdf)<=20,stem+' PDF DOI and pages')
                for page in pdf:
                    for w in page.get_text('words'):
                        if min(w[0],w[1]) < -0.6 or w[2]>page.rect.width+0.6 or w[3]>page.rect.height+0.6:
                            raise AssertionError(stem+' PDF text outside page')
    check((P/'02_validation/README.md').is_file(),'validation record included')
    for p in sorted(R.rglob('*.md')):
        if any(part in {'.git','.github','.lake','formalization','archives','__pycache__'} for part in p.relative_to(R).parts):
            continue
        for target in re.findall(r'!?\[[^\]\n]+\]\(([^)\n]+)\)',p.read_text()):
            if target.startswith(('https://','http://','mailto:','#')):
                continue
            dest=(p.parent/target.split('#',1)[0]).resolve()
            check(dest.is_relative_to(R) and dest.exists(),f'local link {p.relative_to(R)} -> {target}')
    manifest=P/'04_integrity/manifest_sha256.txt'
    check(manifest.is_file(),'release integrity manifest present')
    if manifest.is_file():
        rows=[line.split('  ',1) for line in manifest.read_text().splitlines() if line.strip()]
        for sha,path in rows:
            f=R/path
            check(f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest()==sha,'SHA-256 '+path)
        actual={str(f.relative_to(R)) for f in R.rglob('*') if f.is_file() and f!=manifest
                and 'formalization' not in f.parts and 'archives' not in f.parts
                and '.github' not in f.parts and '.lake' not in f.parts
                and '.git' not in f.parts and '__pycache__' not in f.parts}
        check(len(rows)==len(actual) and {name for _,name in rows}==actual,'complete manifest coverage')
    print('PASS: Release 1.0 preflight complete')
if __name__=='__main__': verify()
