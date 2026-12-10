# Corrections, proof routes and limitations

Locations refer to [arXiv:2202.03362v3](https://arxiv.org/pdf/2202.03362v3).

## RE-C1 · Definition 4.1, page 10

The printed product runs through N although the upper row has N+1 entries. The degree-N deletion polynomial requires all N+1 entries except the selected entry. For N=1 and y=(2,1), the printed root is 2−d₁/d₂, below 1 when d₁>d₂, contrary to interlacing. OV.Orbital.weightedDeletePolynomial uses the full deletion range of Assiotis–Najnudel Definition 1.1. The coherent-array and ensemble results use that kernel.

## RE-C2 · Remark 5.5, page 19

Both negative counterterms print (−αᵢ⁺)^j. The corrected term is (−αᵢ⁻)^j, which cancels the logarithmic terms of the corresponding factor. At r=2, one negative magnitude 1, gamma1=0 and delta=1, the printed formula gives (1+z)exp(−z²/2), while (1) gives (1+z)exp(−z). OV.Higher.factor and E use signed negative magnitudes. OV.Higher.remark_5_5_order_two proves exact agreement at r=2.

## RE-C3 · Remark 5.4, page 19

The displayed residual is delta−Σ(α⁺)²+Σ(α⁻)². Equation (4) requires subtracting both sums. OV.Parameters.gamma2 and OV.E_eq_signedCanonical use two minus signs. The operator identity and quadratic estimate in this remark are outside the checked scope.

## RE-C4 · Ordering and normalization

The eigenvalue map on page 7 must be non-increasing to take values in (3). Lean orders with multiplicity. The HP consistency label on page 12 uses s in place of printed eta. The raw-row O–V statistics in footnote 5 require division by the rank. A proof display for Proposition 4.6 on page 17 drops z from (1−zxᵢ). The formal statements use the normalization and factors of Propositions 2.5 and 4.6.

## RE-P1 · Alternative proofs of Propositions 2.5, 4.6 and 5.1

Scalar product estimates replace Montel, Hadamard factorisation and regularized-operator estimates. Derivatives recover moments, compact parameter subsequences recover signed lists, and cancellation retains multiplicity. The identity theorem gives the real-to-complex upgrade. Proposition 5.1 uses the absolute constant L=10. The sharper constant in the printed proof is outside this result.

## DEP-C1 · Assiotis–Najnudel, arXiv:1905.08684v2

The Gaussian variance in Theorem 1.13 is gamma2/theta, agreeing with characteristic function (8). The theta=infinity characteristic expression includes its argument. The positive-theta Dunkl denominator is xᵢ−xⱼ, retaining the plus interaction sign. The bundled OrbitalBeta definitions use these conventions. At theta=1, the diagonal variance is gamma2 and matches the Random Entire matrix model.

Matching AN Section 8 exponents gives s_AN=s+1−theta and tau_AN=eta+2−2theta. Its printed domains cannot be identified with the native general-beta domains by parameter names. Native ensemble normalization and consistency are proved directly for the Random Entire domains.

## DEP-C2 · Signed Hua–Pickrell kernel

The real signed Bessel kernel uses the sign on its second Bessel factor and a 1/pi prefactor with the gamma ratio, on the punctured line. It agrees with Qiu (58), has bare coefficient 1/2 and intensity 1/(pi x²) at s=0. ISDE.huaPickrellBesselCoefficient_mul_factors checks this coefficient. This convention corrects Definition 5.2 of arXiv:2408.00717v2. A sign gauge occurs on opposite half-lines in the reciprocal sine comparison and cancels in correlation determinants.

## RE-S1 · Scope

[CORRESPONDENCE.md](CORRESPONDENCE.md) identifies partial and conditional results. Remark 5.5 is scalar. Proposition 4.7 assumes its stochastic input. Named ensemble identifications have the stated beta and parameter ranges.
