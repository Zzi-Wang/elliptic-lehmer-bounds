# Verification records

From the root of the `elliptic-lehmer-bounds` repository, enter `EffectiveBogomolov/` and follow the [build instructions](../README.md#reproduce-the-build). The default `lake build` compiles the full development and checks all 5,712 local public theorem and lemma reports. The commands below provide additional checks on the ten entry points listed in [the root module](../EffectiveBogomolov.lean).

## Build environment

The [clean build](LakeBuild.log) ran on Windows x64 with Lean 4.37.0 and Lake 5.0.0-src+8ace68f. Only mathlib and its eight ordinary dependencies were prepared under `.lake/packages`. The project had no `.lake/build` or `.lake/config` directory. Both `LEAN_PATH` and `LEAN_SRC_PATH` were unset. Lake compiled Stacks, Mordell, Bogomolov and SchemeBridge from the sources in this repository.

The run started at 15:23:29 UTC on 30 December 2026 and finished at 21:09:53 UTC with exit status 0. It used `LEAN_NUM_THREADS=2` to limit concurrent work. A [second build](LakeRepeat.log) also passed with the default thread settings.

Lake reported 30,434 jobs, including dependencies and intermediate steps. The output contained exactly one module object for each of the 5,991 modules in the project import graph.

| Project component | Modules |
| --- | ---: |
| Local proofs in Bogomolov and SchemeBridge | 1,063 |
| Bundled sources from Stacks and Mordell | 4,925 |
| Top-level modules | 3 |

The local proof libraries treat warnings as errors. The clean build recorded 114 warnings in upstream sources, 7 in Stacks and 107 in Mordell. They concern deprecated names, unused variables, overlapping instance parameters and suggested proof simplifications. No warning reported a proof placeholder.

## What was checked

- [Inspect.log](Inspect.log) records the underlying definitions, theorem types and axiom reports.
- [Theorems.tsv](Theorems.tsv) lists each public local declaration with its source location and axiom set. The last column indicates inclusion in the export for the ten entry points. That export contains 4,651 of the 5,712 local public theorems and lemmas.
- [Replay.log](Replay.log) records the replay of 180,643 declarations in a fresh Lean kernel environment. [Replay.lean](Replay.lean) checks the permitted axioms and compares the types and proof terms of the ten targets with the originals.
- [Nanoda.log](Nanoda.log) records the independent check of 182,485 exported declarations by Nanoda 0.4.31. The Lean exporter includes groups of related inductive types, constructors and recursors, so the two declaration counts can differ. The printed signatures omit the proof bodies. The checker reads the full proof terms.

All ten targets use exactly `propext`, `Classical.choice` and `Quot.sound`. The [Nanoda configuration](nanoda.json) treats any additional axiom as a hard error.

## Reproduce the additional checks

After `lake build`, stay in `elliptic-lehmer-bounds/EffectiveBogomolov/` for all commands below. The first two inspect the statements and replay the proofs using the Lean kernel supplied by the pinned toolchain.

```sh
lake env lean -j1 -DwarningAsError=true Audit/Inspect.lean
lake env lean -j1 -s 65536 -DwarningAsError=true --run Audit/Replay.lean EffectiveBogomolov SchemeBridge.effective_bogomolov SchemeBridge.paperV SchemeBridge.paperV_explicit SchemeBridge.paperV_Qbar SchemeBridge.effective_projective SchemeBridge.paperV_rational SchemeBridge.Polarization.minimum_isGLB SchemeBridge.Polarization.obstruction_isLeast SchemeBridge.paperV_dense_threshold SchemeBridge.paperV_height
```

For the independent check, use a toolchain providing `leanexport` and `nanoda_bin`. The export command writes a large UTF-8 file. Use a POSIX shell or PowerShell 7.4 or newer to preserve its bytes when redirecting standard output.

```sh
lake env leanexport EffectiveBogomolov -- SchemeBridge.effective_bogomolov SchemeBridge.paperV SchemeBridge.paperV_explicit SchemeBridge.paperV_Qbar SchemeBridge.effective_projective SchemeBridge.paperV_rational SchemeBridge.Polarization.minimum_isGLB SchemeBridge.Polarization.obstruction_isLeast SchemeBridge.paperV_dense_threshold SchemeBridge.paperV_height > PaperV.jsonl
lake env nanoda_bin Audit/nanoda.json
```

The [SHA-256 digest](ProofExport.sha256) identifies the 2,590,492,074-byte export used for this check. The repository contains the verification logs and the commands needed to regenerate the export. Generated object files and the export itself are excluded.
