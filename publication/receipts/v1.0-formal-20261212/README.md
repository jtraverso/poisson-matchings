# Verified publication — complete Poisson formal companion

**Published and verified on December 12, 2026.**

The complete formal revision of *Poisson bounds for marked matchings and the
optimal retained mass* is public in GitHub and Zenodo. The mathematical
manuscript remains Preprint 1.0, first published on December 7; the formal
companion is the revision dated December 12.

- [Official GitHub release: `v1.0-formal-20261212`](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0-formal-20261212)
- [Public Zenodo record](https://zenodo.org/records/24954502)
- [Version DOI: 10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502)
- [Concept DOI: 10.5281/zenodo.24954501](https://doi.org/10.5281/zenodo.24954501)
- [Combined publication receipt](PUBLICATION-RECEIPT.json)

## Immutable edition

| Item | Identifier |
|---|---|
| Complete formal source | `7ffd3552e3817d5531866b7764c6a5310d344faf` |
| Source package tree | `5e86909ff40fb15196d232a1a52baa94bbf902aa` |
| Approved publication candidate | `b4e2f6ccd8b033594c48a80902ffdc596a0f5fcf` |
| Author-approved merge and release tag | `42025ff7c704440556e82a973fd85de2af0e09cb` |
| Candidate and merge tree | `479c39d3b77ad6a3769b72494df17ca477ca84b6` |
| Frozen publication directory tree | `97c0134022619937a7476de7927c5ea492bcf8f7` |
| Original manuscript tag `v1.0` | `b36f9d30eed01e28f190079b8a2dd646171d9695` |

The source, manuscripts, companions, archives, and release assets retain their
frozen bytes. This directory adds operational evidence of CI and public
publication. The original `v1.0` release and its nine assets were independently
checked for preservation. Both manuscript PDFs match their original hashes.

## Fresh Lean verification

The candidate passed [PR CI](pr-ci/CI-VERIFICATION-RECEIPT.md). After the approved
merge, a second clean [main CI](main-ci/CI-VERIFICATION-RECEIPT.md) passed before
the publisher was enabled.

| Check | Result |
|---|---:|
| Project sources freshly compiled in each run | 174 |
| External or prior project objects reused | 0 |
| Source and generated verification receipts checked | 177 |
| Mathematical source modules in the census | 155 |
| Owned kernel declarations | 3,049 |
| Proposition-typed declarations | 2,571 |
| Declarations of class `theorem` | 2,567 |
| Public proofs checked through ordinary import | 1,535 |
| Named public interfaces | 310: 227 theorems and 83 definitions |
| Distinct manuscript interface names | 83 |
| Certified manuscript claim rows | 37 |
| Numbered manuscript statements covered | 9 |
| Pending proved claims | 0 |

Both fresh runs produced the exact frozen kernel-census hash:

```text
b31e01dd89f6c3505d7fb42b4365c899331e795e5c880125266922f02d7ed355
```

The accepted transitive axiom union is `Classical.choice`, `Quot.sound`, and
`propext`. The certified strict project and its generated verifiers have zero
warnings. The separate [historical workflow receipt](main-ci/LEGACY-CI-RECEIPT.json)
documents the original registration template and its historical warnings.

The complete [main CI artifact](main-ci/fresh-main-artifacts-48990423770.zip)
is retained here permanently, alongside the decoded job logs and selected
fresh receipts. It contains the original 365 artifact files, including the
complete census and verification logs; its SHA-256 is
`51f53c96b56a6ba36f39b99544280d27441515f05bbc1addcad3b55e410e125c`.

The [frozen internal audit](../../preprint-1.0-formal-20261212/02_validation/AUDIT.md)
and [independent final package review](FINAL-PUBLICATION-PACKAGE-REVIEW.json)
explain the mathematical correspondence, source roles, editorial checks, and
safe archive extraction.

## Publication checks

The GitHub publisher downloaded and hashed every asset before reporting
`PUBLISHED_VERIFIED`. An independent API read confirmed the public release,
the tag commit, all eight SHA-256 digests, and preservation of the original
release. See [GITHUB-PUBLICATION-RECEIPT.json](GITHUB-PUBLICATION-RECEIPT.json).

The public Zenodo API reports the record as submitted, open, and complete.
DataCite reports the DOI as `findable`, and the DOI resolves with HTTP 200 to
the public record. All eight Zenodo files were then downloaded without
authentication and hashed against the approved assets. See
[ZENODO-PUBLICATION-RECEIPT.json](ZENODO-PUBLICATION-RECEIPT.json) and
[PUBLIC-DOI-CHECK.json](PUBLIC-DOI-CHECK.json).

The GitHub release was published at **15:28:03 UTC**; the Zenodo record was
created at **15:29:33 UTC** on December 12. Zenodo retains December 7 as the
manuscript's first-publication date, while its description identifies the
December 12 formal revision.

`SHA256SUMS` inventories this evidence directory. Preparation snapshots and
time-stamped CI observations retain the states they recorded; the current
publication result is the combined receipt linked above.

## Español

La revisión formal completa está publicada en GitHub y Zenodo, con el DOI
activo. El merge conserva exactamente el candidato aprobado. Las dos
recompilaciones limpias verificaron todas las fuentes, las exportaciones y los
enunciados del manuscrito. Los ocho archivos publicados coinciden con los hashes
del paquete congelado. Estos recibos documentan la publicación y conservan la
evidencia del CI sin modificar los documentos ni las fuentes de la edición.
