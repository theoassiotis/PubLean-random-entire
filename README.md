# Random entire functions in Lean

Selected results of Theodoros Assiotis, *Random entire functions from random polynomials with real zeros*, [arXiv:2202.03362v3](https://arxiv.org/pdf/2202.03362v3).

The formalisation proves the deterministic O–V equivalence of Proposition 2.5, matrix and coherent-array convergence and realization in Theorems 3.1 and 4.3, Corollary 3.3 for the explicit Gaussian matrix law, unique realization in Proposition 4.8, and the analytic and measure results of Section 5. It also includes the scalar extension of Remark 5.5 and the specified beta=2 Hua–Pickrell and inverse-Bessel applications.

The root import is OV. Principal entry points are OV/MainResults.lean, OV/Proposition25.lean, OV/BesselIdentification.lean, OV/HuaPickrellPVBridge.lean and OV/Remark55.lean. The boundary inputs are supplied by proved code. The Airy application is an analytic implication with an explicit stochastic input.

## Build

Use the toolchain in lean-toolchain, Lean v4.36.0-rc2.

    lake exe cache get
    lake build
    python3 verification/check.py
    lake build +ComparatorChecks.Core.Solution +ComparatorChecks.Analysis.Solution +ComparatorChecks.Probability.Solution +ComparatorChecks.Ensembles.Solution
    lake env lean verification/Check.lean
    bash scripts/verify-comparator.sh

The complete sequence is scripts/verify.sh. Comparator requires Linux and Bubblewrap user namespaces. Its --paranoid option selects the additional bundled checkers.

[Correspondence](CORRESPONDENCE.md) maps the actual scope to declarations.
[Corrections](CORRECTIONS.md) records mathematical differences.
[Verification](VERIFICATION.md) gives commands.
[Verification report](VERIFICATION_REPORT.md) distinguishes historical results and checks of this snapshot.
[Dependencies](DEPENDENCIES.md) and [references](REFERENCES.md) describe the libraries.

Licensed under [Apache License 2.0](LICENSE). See [third-party notices](THIRD_PARTY_NOTICES.md).
