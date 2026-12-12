#!/usr/bin/env python3
"""Verify the complete Poisson formal revision and copy its frozen release assets."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import zipfile

TAG = "v1.0-formal-20261212"
STEM = "poisson-matchings-preprint-1.0-formal-20261212"
FORMAL = "poisson-matchings-formal-complete-20261212"
RELEASE = Path("publication/preprint-1.0-formal-20261212")
SOURCE = Path("formalization/supplements/poisson-closure-20261212")
EXPECTED = {
    "poisson-matchings-en.pdf", "poisson-matchings-es.pdf",
    "poisson-companion-20261212-en.pdf", "poisson-companion-20261212-es.pdf",
    FORMAL + ".zip", STEM + ".zip", STEM + ".zip.sha256", "SHA256SUMS",
}
ORIGINAL_PDFS = {
    "poisson-matchings-en.pdf": "55119419e1910581f13ff85ab362b75eba175d67c28eb98f2f882b95478d51d3",
    "poisson-matchings-es.pdf": "bbe72d17215498dd3bbd625e602e7a6df7a1aa2136b9ffba3bb596e1a3547c45",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def zip_members(path, prefix):
    with zipfile.ZipFile(path) as archive:
        entries = archive.infolist()
        require(all(not e.is_dir() for e in entries), "Unexpected ZIP directory entries")
        require(len(entries) == len({e.filename for e in entries}), "Duplicate ZIP member")
        result = {}
        for entry in entries:
            name = entry.filename
            pure = PurePosixPath(name)
            require(not pure.is_absolute() and ".." not in pure.parts and "\\" not in name,
                    "Unsafe ZIP member: " + name)
            require(name.startswith(prefix + "/"), "Unexpected archive root")
            relative = name[len(prefix) + 1:]
            require(bool(relative), "Empty ZIP path")
            require((entry.external_attr >> 16) & 0o170000 != 0o120000, "ZIP symlink")
            result[relative] = archive.read(entry)
        return result


def checksum_lines(data):
    result = {}
    for line in data.decode("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in result, "Duplicate checksum entry")
        require(len(digest) == 64 and all(c in "0123456789abcdef" for c in digest),
                "Invalid SHA-256")
        result[name] = digest
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    parser.add_argument("--dest", type=Path, required=True)
    args = parser.parse_args()
    root = args.repo_root.resolve()
    release, source = root / RELEASE, root / SOURCE
    metadata = json.loads((release / "RELEASE-METADATA.json").read_text())
    require(metadata["tag"] == TAG and metadata["manuscript_version"] == "1.0",
            "Unexpected edition identity")
    require(len(metadata["formal_source_commit"]) == 40
            and all(c in "0123456789abcdef" for c in metadata["formal_source_commit"]),
            "Invalid immutable source commit")
    require(metadata["formal_scope_status"] == "COMPLETE_FOR_PROVED_MANUSCRIPT_CLAIMS",
            "The manuscript scope gate is not complete")
    source_url = ("https://github.com/jtraverso/poisson-matchings/tree/"
                  + metadata["formal_source_commit"] + "/" + SOURCE.as_posix())
    for language in ("en", "es"):
        companion = (release / "05_formalization" / ("companion-" + language + ".md")).read_text()
        require("__POISSON_SOURCE_COMMIT__" not in companion and source_url in companion,
                "Companion does not cite the frozen complete source")
    spec = json.loads((source / "SOURCE-MANIFEST.json").read_text())
    require(spec["pending_claims"] == [], "Unclosed proved claims remain")
    declared_index = json.loads((release / "RELEASE-ASSETS.json").read_text())
    require(declared_index["tag"] == TAG
            and declared_index["formal_source_commit"] == metadata["formal_source_commit"],
            "Asset index has a stale tag or source anchor")
    declared = declared_index["assets"]
    require(set(declared) == EXPECTED, "Wrong declared release asset set")
    assets = {p.name: p for p in (release / "assets").iterdir()}
    require(set(assets) == EXPECTED, "Wrong on-disk release asset set")
    data = {}
    for name, path in assets.items():
        require(path.is_file() and not path.is_symlink(), "Invalid release asset")
        data[name] = path.read_bytes()
        require(len(data[name]) == declared[name]["bytes"] and sha(data[name]) == declared[name]["sha256"],
                "Release asset differs from its freeze: " + name)
    for name, digest in ORIGINAL_PDFS.items():
        require(sha(data[name]) == digest, "Original manuscript PDF changed")
    require(checksum_lines(data["SHA256SUMS"]) == {
        name: sha(payload) for name, payload in data.items() if name != "SHA256SUMS"
    }, "Release checksum manifest is incomplete or stale")
    require(checksum_lines(data[STEM + ".zip.sha256"]) == {STEM + ".zip": sha(data[STEM + ".zip"])},
            "Full archive checksum mismatch")
    formal = zip_members(assets[FORMAL + ".zip"], FORMAL)
    require(declared_index["formal_source_members"] == len(formal),
            "Asset index has a stale formal-source member count")
    committed = {p.relative_to(source).as_posix(): p.read_bytes()
                 for p in source.rglob("*") if p.is_file() and "__pycache__" not in p.parts}
    require(formal == committed, "Formal archive differs from the committed source package")
    full = zip_members(assets[STEM + ".zip"], STEM)
    require(declared_index["distribution_members"] == len(full),
            "Asset index has a stale distribution member count")
    manifest = "04_integrity/manifest_sha256.txt"
    require(manifest in full, "Distribution integrity manifest is missing")
    require(checksum_lines(full[manifest]) == {
        name: sha(payload) for name, payload in full.items() if name != manifest
    }, "Distribution member integrity mismatch")
    current_distribution = {}
    for folder in ("01_manuscript", "02_validation", "03_reproducibility", "05_formalization"):
        for path in (release / folder).rglob("*"):
            require(not path.is_symlink(), "Unexpected distribution source symlink")
            if path.is_file() and "__pycache__" not in path.parts:
                current_distribution[path.relative_to(release).as_posix()] = path.read_bytes()
    for name in ("README.md", "RELEASE_NOTES.md", "RELEASE-METADATA.json", "LICENSE.md", "NOTICE.md"):
        path = release / name
        require(path.is_file() and not path.is_symlink(), "Invalid distribution document")
        current_distribution[name] = path.read_bytes()
    current_distribution["05_formalization/" + FORMAL + ".zip"] = data[FORMAL + ".zip"]
    require({name: payload for name, payload in full.items() if name != manifest}
            == current_distribution,
            "Distribution does not contain the current documents and verified formal archive")
    for name in ORIGINAL_PDFS:
        require(full["01_manuscript/" + name] == data[name],
                "Distribution manuscript differs from the direct release PDF")
    for language in ("en", "es"):
        require(full["05_formalization/companion-" + language + ".pdf"]
                == data["poisson-companion-20261212-" + language + ".pdf"],
                "Distribution companion differs from the direct release PDF")
    args.dest.mkdir(parents=True, exist_ok=True)
    require(not any(args.dest.iterdir()), "Destination must be empty")
    for name, path in sorted(assets.items()):
        shutil.copyfile(path, args.dest / name)
    print(json.dumps({"status": "PASS_RELEASE_ASSETS", "tag": TAG, "assets": len(assets),
                      "formal_source_members": len(formal), "distribution_members": len(full),
                      "source_anchor_commit": metadata["formal_source_commit"]}, indent=2))


if __name__ == "__main__":
    main()
