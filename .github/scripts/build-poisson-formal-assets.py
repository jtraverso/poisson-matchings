#!/usr/bin/env python3
"""Build deterministic assets for the dated formal revision of Poisson Preprint 1.0."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import zipfile

STEM = "poisson-matchings-preprint-1.0-formal-20261212"
FORMAL = "poisson-matchings-formal-complete-20261212"
RELEASE = Path("publication/preprint-1.0-formal-20261212")
SOURCE = Path("formalization/supplements/poisson-closure-20261212")
DATE = (2026, 12, 12, 0, 0, 0)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical_json(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def collect(root):
    result = {}
    for path in sorted(root.rglob("*")):
        if "__pycache__" in path.parts:
            continue
        if path.is_symlink():
            raise ValueError("Source symlink is not allowed: " + str(path))
        if path.is_file():
            result[path.relative_to(root).as_posix()] = path.read_bytes()
    return result


def archive_bytes(prefix, files):
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(prefix + "/" + name, date_time=DATE)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return output.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    args = parser.parse_args()
    root = args.repo_root.resolve()
    release, source = root / RELEASE, root / SOURCE
    metadata = json.loads((release / "RELEASE-METADATA.json").read_text())
    if metadata["formal_scope_status"] != "COMPLETE_FOR_PROVED_MANUSCRIPT_CLAIMS":
        raise ValueError("Formal scope is not complete")
    if json.loads((source / "SOURCE-MANIFEST.json").read_text())["pending_claims"]:
        raise ValueError("Pending proved claims remain")
    formal_sources = collect(source)
    formal_zip = archive_bytes(FORMAL, formal_sources)
    package = {}
    for folder in ("01_manuscript", "02_validation", "03_reproducibility", "05_formalization"):
        for name, data in collect(release / folder).items():
            package[folder + "/" + name] = data
    for name in ("README.md", "RELEASE_NOTES.md", "RELEASE-METADATA.json", "LICENSE.md", "NOTICE.md"):
        package[name] = (release / name).read_bytes()
    package["05_formalization/" + FORMAL + ".zip"] = formal_zip
    checksum = "".join(sha(data) + "  " + name + "\n" for name, data in sorted(package.items())).encode()
    package["04_integrity/manifest_sha256.txt"] = checksum
    full_zip = archive_bytes(STEM, package)
    assets = {
        "poisson-matchings-en.pdf": package["01_manuscript/poisson-matchings-en.pdf"],
        "poisson-matchings-es.pdf": package["01_manuscript/poisson-matchings-es.pdf"],
        "poisson-companion-20261212-en.pdf": package["05_formalization/companion-en.pdf"],
        "poisson-companion-20261212-es.pdf": package["05_formalization/companion-es.pdf"],
        FORMAL + ".zip": formal_zip,
        STEM + ".zip": full_zip,
        STEM + ".zip.sha256": (sha(full_zip) + "  " + STEM + ".zip\n").encode(),
    }
    assets["SHA256SUMS"] = "".join(sha(data) + "  " + name + "\n" for name, data in sorted(assets.items())).encode()
    destination = release / "assets"
    destination.mkdir(parents=True, exist_ok=True)
    existing = {p.name for p in destination.iterdir()}
    if existing - set(assets):
        raise ValueError("Unexpected files in asset destination")
    for name, data in assets.items():
        path = destination / name
        if path.exists() and path.read_bytes() != data:
            raise ValueError("Refusing to replace conflicting frozen asset: " + name)
        path.write_bytes(data)
    index = {"tag": metadata["tag"], "formal_source_commit": metadata["formal_source_commit"],
             "formal_source_members": len(formal_sources), "distribution_members": len(package),
             "assets": {name: {"bytes": len(data), "sha256": sha(data)} for name, data in sorted(assets.items())}}
    target = release / "RELEASE-ASSETS.json"
    encoded = canonical_json(index)
    if target.exists() and target.read_bytes() != encoded:
        raise ValueError("Refusing to replace a conflicting asset index")
    target.write_bytes(encoded)
    print(json.dumps({"status": "BUILT", "assets": len(assets),
                      "formal_source_members": len(formal_sources),
                      "distribution_members": len(package)}, indent=2))


if __name__ == "__main__":
    main()
