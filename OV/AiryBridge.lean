module

public import OV.RealDerivatives
public import OV.SortedTuples

/-! # The analytic implication in Proposition 4.7

The real C2 limit supplied by the cited Lambert–Paquette theorem is explicit
input. No stochastic Airy function, Brownian construction, or Gaussian beta
ensemble coupling is postulated as an axiom in this module.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace OV

/-- The real-compact C2 part of the all-derivative convergence in Theorem 4.5. -/
def RealC2Converges (P : ℕ → ℂ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ K : Set ℝ, IsCompact K →
    TendstoUniformlyOn (fun N (t : ℝ) => P N t) (fun t : ℝ => F t) atTop K ∧
    TendstoUniformlyOn (fun N => deriv (fun t : ℝ => P N t))
      (deriv (fun t : ℝ => F t)) atTop K ∧
    TendstoUniformlyOn (fun N => deriv (deriv (fun t : ℝ => P N t)))
      (deriv (deriv (fun t : ℝ => F t))) atTop K

theorem renormalized_realC2_to_complex {x : (N : ℕ) → Tuple N} {c : ℕ → ℝ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F)
    (hreal : RealC2Converges (fun N => renormalizedPolynomial (x N) (c N)) F) :
    ∃ ω : Parameters, E ω = F ∧
      TendstoLocallyUniformlyOn (fun N => renormalizedPolynomial (x N) (c N)) F atTop univ := by
  obtain ⟨h0, h1, h2⟩ := hreal (Icc (-1) 1) isCompact_Icc
  have hPn (N : ℕ) := renormalizedPolynomial_entire (x N) (c N)
  have hd (N : ℕ) : deriv (fun t : ℝ => renormalizedPolynomial (x N) (c N) t) =
      fun t : ℝ => deriv (renormalizedPolynomial (x N) (c N)) t :=
    funext (deriv_realRestriction (hPn N))
  have hdd (N : ℕ) : deriv (deriv (fun t : ℝ => renormalizedPolynomial (x N) (c N) t)) =
      fun t : ℝ => deriv (deriv (renormalizedPolynomial (x N) (c N))) t :=
    funext (secondDeriv_realRestriction (hPn N))
  have hdF : deriv (fun t : ℝ => F t) = fun t : ℝ => deriv F t :=
    funext (deriv_realRestriction hF)
  have hddF : deriv (deriv (fun t : ℝ => F t)) = fun t : ℝ => deriv (deriv F) t :=
    funext (secondDeriv_realRestriction hF)
  simp_rw [hd, hdF] at h1
  simp_rw [hdd, hddF] at h2
  exact proposition_4_6 hF (by norm_num : (0 : ℝ) < 1)
    (h0.mono Ioo_subset_Icc_self) (h1.mono Ioo_subset_Icc_self) (h2.mono Ioo_subset_Icc_self)

/-- The source soft-edge coordinates, including the factor 2 and N^(2/3). -/
noncomputable def softEdgePoint {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  2 * (N : ℝ) ^ (2 / 3 : ℝ) * (lam i - 1)

noncomputable def softEdgeReciprocals {N : ℕ} (lam : Fin N → ℝ) : Tuple N :=
  Tuple.ofFunction (fun i => (softEdgePoint lam i)⁻¹)

/-- Exactly P_N in Section 4.3, with renormalisation exp(-N^(1/3) z). -/
noncomputable def softEdgePolynomial {N : ℕ} (lam : Fin N → ℝ) : ℂ → ℂ :=
  renormalizedPolynomial (softEdgeReciprocals lam) (-(N : ℝ) ^ (1 / 3 : ℝ))

theorem softEdgePolynomial_eq {N : ℕ} (lam : Fin N → ℝ) (z : ℂ) :
    softEdgePolynomial lam z = Complex.exp ((-(N : ℝ) ^ (1 / 3 : ℝ) : ℝ) * (z : ℂ)) *
      ∏ i : Fin N, (1 - z / ((2 * (N : ℝ) ^ (2 / 3 : ℝ) * (lam i - 1) : ℝ) : ℂ)) := by
  rw [softEdgePolynomial, softEdgeReciprocals, Tuple.ofFunction_renormalized]
  simp only [softEdgePoint, Complex.ofReal_inv, div_eq_mul_inv]

/-- **Proposition 4.7, analytic implication**: on the coupling supplied by
Theorem 4.5, its real C2 convergence and entireness imply complex locally
uniform convergence and LP membership. All compact sets share one event. -/
theorem proposition_4_7_analytic {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (lam : S → (N : ℕ) → Fin N → ℝ) (F : S → ℂ → ℂ)
    (h45 : ∀ᵐ s ∂μ, Differentiable ℂ (F s) ∧
      RealC2Converges (fun N => softEdgePolynomial (lam s N)) (F s)) :
    ∀ᵐ s ∂μ, ∃ ω : Parameters, E ω = F s ∧
      ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn
        (fun N => softEdgePolynomial (lam s N)) (F s) atTop K := by
  filter_upwards [h45] with s hs
  obtain ⟨ω, he, ht⟩ := renormalized_realC2_to_complex hs.1 hs.2
  refine ⟨ω, he, ?_⟩
  intro K hK
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp ht K (subset_univ K) hK

end OV
