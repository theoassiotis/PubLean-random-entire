# Verification

Python 3.11 or later checks source inventories and contracts.

    python3 verification/check.py
    lake exe cache get
    lake build
    lake build +ComparatorChecks.Core.Solution +ComparatorChecks.Analysis.Solution +ComparatorChecks.Probability.Solution +ComparatorChecks.Ensembles.Solution
    lake env lean verification/Check.lean
    bash scripts/verify-comparator.sh

The complete sequence is scripts/verify.sh. The comparator script accepts --paranoid and an optional list of Core, Analysis, Probability and Ensembles suites. It invokes the pinned toolchain's actual lake comparator with Bubblewrap enabled. Linux user namespaces are required.

The only permitted axioms are propext, Classical.choice and Quot.sound. Intentional theorem placeholders occur in designated Challenge.lean files. Solutions never import those files. The default production target OV includes its guarded axiom module.

[Results and evidence](VERIFICATION_REPORT.md) · [Statement contracts](verification/statements.json) · [Dependency pins](verification/source.json)
