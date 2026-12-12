# Poisson bounds for marked matchings and the optimal retained mass

**Preprint 1.0 · December 7, 2026**  
**Complete formal companion · December 12, 2026**

Juan Pablo Traverso Gianini · [ORCID](https://orcid.org/0009-0003-6068-4096)

[DOI: 10.5281/zenodo.24954502](https://doi.org/10.5281/zenodo.24954502) ·
[Dated formal release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0-formal-20261212) ·
[Original manuscript release](https://github.com/jtraverso/poisson-matchings/releases/tag/v1.0)

This edition combines the original bilingual Preprint 1.0 with the complete
formal companion revised on December 12. Both original manuscript PDFs are
preserved byte for byte. The new source package proves the general contact
theorem for every rank at least three, the precise numerical cells, and the
additional mathematical assertions in the article.

## Read and verify

| Material | English | Español |
|---|---|---|
| Manuscript | [PDF](01_manuscript/poisson-matchings-en.pdf) · [Markdown](01_manuscript/poisson-matchings-en.md) | [PDF](01_manuscript/poisson-matchings-es.pdf) · [Markdown](01_manuscript/poisson-matchings-es.md) |
| Revised formal companion | [PDF](05_formalization/companion-en.pdf) · [Markdown](05_formalization/companion-en.md) | [PDF](05_formalization/companion-es.pdf) · [Markdown](05_formalization/companion-es.md) |

The [internal audit](02_validation/AUDIT.md) maps the proved manuscript claims
to Lean and records the independent semantic review. The source package supplies
the complete kernel census, the exhaustive public-proof client, the named
manuscript interface, exact dependency pins, and source provenance. Its public
entry point is `import PoissonFormalSupplement`.

The [reproduction instructions](03_reproducibility/README.md) explain the clean
strict build. The only transitive axioms accepted by the audit are
`Classical.choice`, `Quot.sound`, and `propext`.

[RELEASE-METADATA.json](RELEASE-METADATA.json) identifies the immutable source
commit, the historical manuscript commit, the formal revision, and the DOI.
The extracted distribution includes a complete SHA-256 manifest; GitHub and
Zenodo also provide separate manuscript and companion PDFs and a standalone
formal-source ZIP.

## Español

Esta entrega reúne el Preprint 1.0 original y su complemento formal completo,
revisado el 12 de diciembre de 2026. Conserva íntegros los PDF del manuscrito y
añade las pruebas generales de contacto, los intervalos numéricos exactos y las
afirmaciones auxiliares del artículo.

La auditoría identifica cada resultado y sus endpoints públicos. El proyecto
autocontenido permite recompilar las pruebas, repetir el censo del kernel y
comprobar las exportaciones. La versión anterior y sus evidencias históricas
permanecen disponibles en el tag `v1.0`.

## Licenses

The manuscripts and companions use CC BY 4.0. Original Lean and Python code
uses Apache License 2.0. The source archive retains the licenses and notices
for its imported dependencies. See [LICENSE.md](LICENSE.md) and [NOTICE.md](NOTICE.md).
