# Verification report

## Packaged source checks · 6 December 2026

Executable Lean tokens were compared to the historically checked mathematical source, including all companion modules and 31 paired comparator statements. Namespaces, definitions, statements and proofs are preserved. Selected comments and file locations changed. Lake source-directory entries preserve module paths. Lightweight checks cover local import completeness, dependency pins, source inventory, hashes, documentation links and public content.

The preparation checks did not include compilation. The clean checkout build on 10 December described below verifies the packaged source-directory settings and compilation interfaces. No new Comparator or standalone kernel replay was performed.

The lightweight checker passed for 836 preserved Lean files and 31 target
contracts. Vendor inventories, complete local import resolution, nine public
dependency pins, all four configuration inventories, documentation links,
file hashes and historical evidence bindings passed. Shell syntax and citation
metadata checks passed. The candidate contains no Git history, automation
directory, cache, symlink or bytecode file.

## Clean Cloud build · 10 December 2026

The tested release source commit is cea140c90d466f3ff94fd9188a3c36bdab0cd383. A fresh isolated checkout
of that commit started with no project build directory. All companion source
came from its bundled vendor directories. Previously built artifacts were
used only for the nine public dependencies at their locked revisions.
The checkout contained the exact 885-file reviewed payload.

On Linux 6.18.64 x86-64 with Lean v4.36.0-rc2,
compiler b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, the ordinary
lake build passed all **9,904 jobs** with exit 0 in **874 seconds**.
All **828 production modules** have freshly compiled artifacts.
The build included **500 guarded axiom checks** and reported existing
deprecation and linter warnings.

The following compilation checks also exited 0:

    lake build +ComparatorChecks.Core.Solution +ComparatorChecks.Analysis.Solution +ComparatorChecks.Probability.Solution +ComparatorChecks.Ensembles.Solution
    lake env lean verification/Check.lean
    python3 -B verification/check.py --axiom-log statement-axioms.log

All **31 transitive axiom reports** use exactly propext, Classical.choice
and Quot.sound. The source inventories, dependency closure, signatures,
file hashes and historical evidence bindings passed the packaged Python check.

No mathematical source, build setting, dependency revision, comparator
configuration or executable script needed repair. The subsequent changes
add this report, build evidence and refreshed file hashes.
The Comparator and additional kernel results below remain historical.
Compilation and axiom checking do not independently establish agreement with
the paper. The conditional and omitted mathematical scope is unchanged.

[Build record](verification/evidence/clean-cloud-build.json) ·
[Build summary](verification/evidence/clean-cloud-build.txt) ·
[Axiom reports](verification/evidence/clean-cloud-axioms.txt)

## Preserved verification · 5 December 2026

| Check | Scope | Exit |
| --- | --- | --- |
| Sandboxed Comparator Core | 3 targets | 0 |
| Sandboxed Comparator Analysis, after import repair | 10 targets | 0 |
| Sandboxed Comparator Probability | 5 targets | 0 |
| Sandboxed Comparator Ensembles | 13 targets | 0 |
| Core additional checkers | Lean paranoid, Lean4Lean, Nanoda, Con-Leche, Con-Ron and default kernel | 0 |
| Clean ordinary build | 9,904 jobs including axiom guards | 0 |
| Final ordinary build | 9,904 jobs | 0 |

The toolchain was Lean v4.36.0-rc2, compiler b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, with the fixed public revisions in verification/source.json. Comparator checked statements and their definitions, the transitive axiom policy and default kernel acceptance with Bubblewrap enabled. Lean4Lean reported 47,995 declarations for Core. Con-Leche and Con-Ron reported 47,994 and described their in-process Lean.Syntax inductive-block handling in the evidence.

The first Analysis solution build failed because two proof imports were missing. Both were supplied and Analysis passed on rerun. The initial multi-suite launcher therefore exited 1. The repaired Analysis launcher exited 0. Initial host and container sandbox probes also failed before judgment. Successful checks used real Bubblewrap inside a non-root Linux container.

## Preserved kernel and axiom checks · 3 December 2026

A production kernel replay accepted 12,982 project declarations over 364 Mathlib and Lean imports. The focused statement check reported 93 transitive axiom sets, each exactly propext, Classical.choice and Quot.sound. The full build included 500 guarded axiom checks. These records cover the same production mathematical sources used by the later Comparator run.

## Evidence binding

The evidence directory holds verdict and diagnostic excerpts with original log SHA-256 values in archival-hashes.json. Build traces, machine paths and unrelated warnings are omitted. Acceptance lines and failed-launch diagnostics are retained. Raw records remain outside this package.

The content binding is recorded in verification/evidence/source-binding.json, including per-suite target counts, configuration hashes, token hashes and historical exit statuses. The lightweight checker verifies that binding and the excerpt digests. Lexical comparison binds historical proof and definition content to the relocated source. Comparator module names and configuration values are preserved, while scripts refer to their new filesystem locations. This establishes source correspondence, with no new compiled acceptance claim for the packaged layout.

[Source identity](verification/source.json) · [Actual mathematical scope](CORRESPONDENCE.md)
