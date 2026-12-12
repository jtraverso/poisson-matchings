#!/usr/bin/env python3
"""Replace the single source-commit marker in each companion, once."""
import argparse
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent.parent
MARKER="__POISSON_SOURCE_COMMIT__"

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("commit")
    args=parser.parse_args()
    if not re.fullmatch(r"[0-9a-f]{40}",args.commit):
        raise SystemExit("Expected the full immutable Git commit SHA.")
    paths=[ROOT/"companion-en.md",ROOT/"companion-es.md"]
    sources=[p.read_text() for p in paths]
    if any(s.count(MARKER)!=1 for s in sources):
        raise SystemExit("Each companion must contain exactly one unresolved source marker.")
    cfg=json.loads((ROOT/"release-links.json").read_text())
    if cfg.get("source_commit"):
        raise SystemExit("The source commit was already finalized.")
    for p,s in zip(paths,sources):
        p.write_text(s.replace(MARKER,args.commit))
    cfg["source_commit"]=args.commit
    (ROOT/"release-links.json").write_text(json.dumps(cfg,indent=2)+"\n")
    print("Both companions now link to source commit "+args.commit+".")

if __name__=="__main__":
    main()
