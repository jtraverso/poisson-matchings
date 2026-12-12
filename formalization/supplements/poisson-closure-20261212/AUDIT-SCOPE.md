# Audit scope and count definitions

The statement-to-endpoint correspondence establishes which manuscript claims are represented. The source build, kernel census, and independent import clients verify the implementation and its public availability. Their counts measure different things.

| Receipt field | Meaning |
|---|---|
| `source_modules` | Every Lean source in the certified project, including mathematical implementations, the isolated registry definitions, public barrels, clients, and audit tooling |
| `mathematics_modules_in_census` | Modules whose owned kernel declarations belong to the mathematical implementation environment imported by `PoissonFormalSupplement` |
| `kernel_declarations` | All owned kernel constants in that scope, including definitions, theorem declarations, private auxiliaries, constructors, and compiler-generated constants |
| `kernel_theorems` | Constants represented by Lean as theorem declarations |
| `kernel_proofs` | Constants whose type is a proposition, including proof-valued definitions |
| `public_proofs` | Proof-valued constants with public names, each checked through the independent public-import client |
| `named_endpoints` | The explicitly named original appendix interfaces and supplemental interfaces, including their definitions |

The census records full kernel types, declaration ownership, visibility, universe parameters, proof status, and transitive axioms. It checks private auxiliaries as well as public declarations. Its accepted axiom set is exactly the standard allowlist `propext`, `Classical.choice`, and `Quot.sound`.

The exhaustive public client imports `PoissonFormalSupplement` and the audit tool. The tool itself imports only Lean. For each public proof it checks name resolution and equality of the recorded type, ownership, universes, kind, visibility, and axiom information. A second client elaborates the explicitly named interfaces and records their full types. The named interface list and the exhaustive census remain separate artifacts.

## Original registry and implementation

The original Poisson archive contains 93 Lean files. Its `Challenge.lean` file is the statement-only registry template, containing 89 expected placeholders. The unchanged template is preserved under `provenance/original-v1/`; the original README and reproduction notes identify its purpose. It is outside the certified imports.

The four `Specification.*` files define the registry's expressions and contain no theorem declarations. They compile independently. Their names coincide with the corresponding definitions in the solution modules, so the public mathematical environment imports the implementations in `Poisson`. The source manifest gives the registry files the explicit role `registry_specification` and retains their individual strict-build receipts.

`Solution.lean` imports the implementation library. Both original audit modules are compiled as source tasks. The original appendix's 32 named interfaces are also checked by the new independent named client.

## Compiler and dependency provenance

All mathematical source bytes are bound to `SOURCE-MANIFEST.json`. Original Poisson files are checked against their Git blob identifiers at `v1.0`; the necessary Paper IV sources are bound to source commit `6b69e4838e5e7d8d45680404d9a174fc4eefe6a1`. The two overlapping source collections have identical bytes wherever they share a module.

Lean and Mathlib are fixed by the included toolchain and dependency manifest. The wrapper checks the compiler binary and the Git revision of each dependency. The default public replay compiles every project source anew. Optional continuation checks an earlier successful module's source, direct dependency objects, log, and output hashes within the same isolated output directory. The aggregate receipt distinguishes these modes explicitly.

Historical component receipts preserve the individual strict runs that first certified the new developments. The aggregate receipt records the integrated source graph and its exported kernel environment. Object and log hashes describe their own executions; reproduction compares source pins and proof checks, while recording fresh output hashes for the new run.
## Final manuscript correspondence

The completed public client checks every one of the 83 distinct interface names in the 37 certified manuscript claim rows. These cover all nine numbered statements. The source mapping also retains an internal Lean proof step, an attributed external comparison, and the two explicit research questions; those three categories are distinct from new proof obligations.

The final aggregate receipt records 174 compiled sources, 155 mathematical census modules, 3,049 kernel declarations, 2,571 proof-valued declarations, 2,567 theorem-kind declarations, 1,535 public proofs and 310 named public interfaces. The component census contributes 270 supplemental names; the remaining named interfaces consist of the original appendix's 32 endpoints and eight additional original/source-A names required by the manuscript mapping.

The final local run used no external source-A objects. Its checked continuation reused only successful objects produced in the same isolated build output. The prior environment identity and every compiled sidecar are mandatory for reuse. The historical one-time environment record applies solely to the exact observed 165-source checkpoint bound by its receipt hashes; it is not a generic cache-admission rule.
