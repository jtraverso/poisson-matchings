# Reproducing the general-contact supplement

The supported recorded environment is Linux x86_64, Python 3.10 or newer, Git, and the pinned Lean distribution. A fresh dependency setup also needs the usual Lean/Mathlib tools, including a C toolchain and curl. The Lean executable's SHA-256 is checked before compilation.

## Package integrity

From this supplement directory:

```sh
python3 -B verify_package.py
```

This checks the package manifest, exact new-source inventory, and archived receipt hashes. The compiler runs are reproduced by the next command.

## Fresh source and kernel replay

Install `leanprover/lean4:v4.35.0-rc3` with elan, or provide the unpacked official Linux x86_64 distribution. With elan:

```sh
elan toolchain install leanprover/lean4:v4.35.0-rc3
POISSON_LEAN_PREFIX=$(elan run leanprover/lean4:v4.35.0-rc3 lean --print-prefix)
python3 -B rebuild.py \
  --lean-prefix "$POISSON_LEAN_PREFIX" \
  --output-dir /absolute/path/to/poisson-contact-build \
  --jobs 2
```

The output directory must be separate from this checkout and from any supplied source or build cache. The script:

1. Retrieves the 68 required local Lean sources and supporting notices from source A at its full immutable commit SHA, checking every source hash.
2. Copies the eight supplement/client source files and the pinned toolchain and dependency manifest into an isolated project.
3. Initializes Mathlib and its dependencies, obtains their compiler cache, and checks every dependency revision against the pinned manifest.
4. Compiles the required source-A modules, all supplement sources, the archived clients, and a generated combined client with warnings treated as errors.
5. Checks every one of the 41 public declarations through the combined module. It records complete kernel types and rejects any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

Successful completion produces `REBUILD-RECEIPT.json`, `MODULE-RECEIPTS.json`, `PUBLIC-ENDPOINTS.json`, individual module receipts, and compiler logs in the output directory. A fresh replay records `base_modules_freshly_compiled: 68`.

The manifest uses source hashes to identify the mathematical input. Fresh compiler objects and runtime logs are recorded for that run; their bytes are not required to equal historical outputs from a different filesystem layout.

## Existing source extraction

To avoid downloading source A, pass an extraction whose root contains `lean/` and `audit/`:

```sh
python3 -B rebuild.py \
  --base-source /absolute/path/to/source-A \
  --lean-prefix /absolute/path/to/lean-4.35.0-rc3-linux \
  --output-dir /absolute/path/to/poisson-contact-build
```

Every selected source is still checked against its recorded SHA-256. The extraction is read only.

## Verified source-A build cache

An existing build of source A can also supply the 68 local compiler objects and Mathlib cache:

```sh
python3 -B rebuild.py \
  --base-source /absolute/path/to/formal-closure \
  --reuse-base-build /absolute/path/to/formal-closure \
  --lean-prefix /absolute/path/to/lean-4.35.0-rc3-linux \
  --output-dir /absolute/path/to/poisson-contact-build \
  --jobs 2
```

This mode verifies source and recorded object hashes, copies the local compiler artifacts into the isolated output, and reads the dependency cache without changing it. It recompiles every new supplement source and public client. Its final receipt explicitly records `build_mode: verified_source_A_cache` and `base_modules_reused: 68`.

`--prepare-only` performs source acquisition and hash checks without invoking Lean. It records `PREPARED`, not a kernel-verification result.

## Archived development receipts

The `activity/` and `uniqueness/` directories preserve the exact original source files, compiler logs, public-client outputs, and receipts. Absolute paths in those historical commands identify the original run. `rebuild.py` is the portable entry point for a new replay. The original scripts are retained because the receipts bind their bytes.

The foundation is [source A in `jtraverso/lovasz-theta`](https://github.com/jtraverso/lovasz-theta/tree/6b69e4838e5e7d8d45680404d9a174fc4eefe6a1/preprints/PSD-QUADRATIC-IV/05_formalization/source). This supplement does not require copying the full Paper IV project into the Poisson repository.
