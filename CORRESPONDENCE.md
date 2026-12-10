# Mathematical correspondence

Source [arXiv:2202.03362v3](https://arxiv.org/pdf/2202.03362v3), 19 September 2022.
This 24-page version has no appendix. The table covers selected results.
Comparator names are relative to PaperComparator followed by the suite.
The production declarations have the same final names under OV, OV.Main,
OV.Higher or OV.MatrixModel. The full 31 signatures are in
[verification/statements.json](verification/statements.json).

| Source | Suite and declarations | Checked scope |
| --- | --- | --- |
| Def. 2.2 and Eq. (1), Prop. 2.5 | Core · `canonicalProduct_hasProdLocallyUniformlyOn`, `E_entire`, `proposition_2_5_on_compacts` | Actual entire function and canonical products. Both O–V implications. Both zero-padded signed ranks and scalar moments are visible in the statement. Every complex compact, including those meeting roots. |
| Remarks 2.6–2.7 | Analysis · `continuous_EContinuous`, `remark_2_7` | Compact-open continuity and the nonnegative-row ordinary product, including its linear prefactor. |
| Thm. 3.1 and Cor. 3.3 | Probability · `theorem_3_1`, `corollary_3_3` | All invariant Hermitian probability laws, recovery of the prescribed boundary law, a.s. determinant convergence at z/N and realization of every LP law. Cor. 3.3 uses the actual Eq. (8) law. |
| Thm. 4.3 and Prop. 4.8 | Probability · `theorem_4_3`, `proposition_4_8_matrix`, `proposition_4_8_array` | Every finite β>0 and coherent array, the actual AN boundary law and a.s. convergence on all compacts. Both realization assertions in Thm. 4.3. Unique matrix and array realizations for every LP law, which implies the Airy-law specialization. |
| Props. 4.6–4.7 | Analysis · `proposition_4_6`, `proposition_4_7_analytic` | Real-to-complex upgrade with LP membership. **Conditional** analytic application in Prop. 4.7, given a.s. entireness and a.s. real compact C² convergence. The actual stochastic input of Thm. 4.5 is outside the checker. |
| Prop. 5.1, Lemma 5.3, Props. 5.6–5.7 | Analysis · `proposition_5_1`, `lemma_5_3`, `proposition_5_6`, `proposition_5_7` | Uniform-in-parameters estimate, both cubic limits, bijectivity of the explicit pushforward along E, and the two-way real-radius principal value criterion for every complex argument. |
| Remark 5.5 | Analysis · `remark_5_5`, `remark_5_5_order_two` | Corrected scalar result for every integer r≥2, with product convergence, entireness, continuity, estimate, coordinate-limit upgrade and exact identification at r=2. |
| §§3.2, 4.2 finite ensembles | Ensembles · `point_one_complete`, `huaPickrell_consistent`, `inverseLaguerre_consistent` | Exact Weyl normalization, both matrix densities, Laguerre and inversion formulas, and adjacent coherence for all admissible native parameters and β>0. |
| §§3.2, 4.2 canonical limits | Ensembles · `huaPickrell_convergence`, `inverseLaguerre_convergence`, `huaPickrell_matrix_convergence` | All admissible model parameters with the actual boundary law. Complex HP matrix convergence at β=2. The general-β inverse-Laguerre formula allows the residual linear exponential. |
| §3.2 inverse-Bessel | Ensembles · `inverseLaguerre_bessel_identification`, `inverseLaguerre_bessel_convergence` | β=2 and every η>−1. Same prescribed boundary, trace and inverse-Bessel correlations, and ordinary-product matrix limit. |
| §3.2 Hua–Pickrell | Ensembles · `huaPickrell_determinantal_identification`, `huaPickrell_boundary_gaussian_zero`, `huaPickrell_boundary_principalValue`, `huaPickrell_pv_convergence`, `huaPickrell_zero_sine_kernel` | β=2. Complex admissible Gaussian-remainder identity. Real admissible correlations and full real-radius strict cutoff. Reciprocal sine kernel at s=0, including its diagonal. |


## Definitions, hypotheses and normalization

Rows are weakly decreasing real tuples with ties and zero entries.
Zero-based sequence indexing includes a harmless initial empty row.
Both reciprocal-root magnitude sequences are padded with zeros.
The parameter topology monitors alphaPlus, alphaMinus, gamma1 and delta.
The Gaussian remainder is delta minus both square sums.

LP is the range of the explicit canonical product in the actual
compact-open continuous-function space, with its Borel structure.
Raw array rows are divided once by N, and squared mass uses N squared.
The corner determinant is det(I−z H_N/N).
One probability-one event contains every compact-set convergence statement.

The link convention is theta=beta/2, beta>0. The matrix case uses theta=1.
The HP domain is Re(s)>−1/2 and the inverse-Laguerre domain is eta>−1.
Exact trace and inverse-Bessel identification use beta=2, H=2L inverse,
and inverse kernel 8/(xy) J_eta(8/x,8/y).
The all-beta inverse-Laguerre formula retains a possible linear exponential.
Real HP determinantal and principal-value assertions use real s>−1/2 at
beta=2. Its zero Gaussian remainder holds for all complex Re(s)>−1/2
at beta=2. The higher-order scalar result covers every integer r>=2
with unsigned r-mass, arbitrary lower moments and signed counterterms.

## Trusted imports and proof scope

Core imports OV.Definitions and its Mathlib prerequisites. It contains
none of the three target proofs. Analysis uses renormalized functions,
the Borel LP carrier, cutoff sums and products, higher-order bounds and
soft-edge data. Probability uses the actual AN boundary construction,
matrix realization and unitary action. Ensembles uses the actual
canonical laws and kernels. Some definition-bearing imports also contain
proved theorems. These form the fixed mathematical environment compared
by Comparator. There are no definition holes.

The analytic Airy implication alone has an external stochastic convergence
input. The final main exports have no AN classification or diagonal provider
hypothesis. Coherence and invariance are the actual mathematical properties.
[Corrections and alternative proofs](CORRECTIONS.md)

## Partial and omitted claims

The full Taylor series in (2), the eventwise concrete matrix mixture and
invariant-event ergodicity surrounding (9), the operator determinant and
Schatten claims in Remarks 5.4–5.5, nonreal HP determinantal and principal-value
identities, general-beta named operator laws, reciprocal sine-process
pushforward, stochastic Airy construction and coupling, universality,
Painleve, moment and cross-model applications are outside the checked scope.
The sine theorem gives kernel values including the diagonal.
Proposition 4.8 specializes a result for every LP law and requires no
construction of the Airy law.
