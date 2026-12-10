import OV.Remark55
import OV.AiryBridge
import OV.Proposition57
import OV.CubicContinuity
import OV.Proposition51
import OV.Proposition56

                                                             

set_option autoImplicit false

open OV Filter Set MeasureTheory Matrix
open scoped Topology

namespace PaperComparator.Analysis

theorem continuous_EContinuous : Continuous EContinuous :=
  OV.continuous_EContinuous

theorem remark_2_7 {x : (N : ℕ) → Tuple N} {ω : Parameters} (h : Conditions x ω)
    (hx : ∀ n i, 0 ≤ (x n).x i) :
    ω.neg = 0 ∧ Summable ω.pos ∧ (∑' i, ω.pos i) ≤ ω.gamma1 ∧ ω.gamma2 = 0 ∧
      ∀ z : ℂ, E ω z = Complex.exp (((-ω.gamma1 + ∑' i, ω.pos i : ℝ) : ℂ) * z) *
        (∏' i, (1 - z * (ω.pos i : ℂ))) :=
  OV.remark_2_7 h hx

theorem proposition_4_6 {x : (N : ℕ) → Tuple N} {c : ℕ → ℝ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    (hreal : TendstoUniformlyOn (fun n (t : ℝ) => renormalizedPolynomial (x n) (c n) t)
      (fun t : ℝ => g t) atTop (Ioo (-r) r))
    (hfirst : TendstoUniformlyOn (fun n (t : ℝ) => deriv (renormalizedPolynomial (x n) (c n)) t)
      (fun t : ℝ => deriv g t) atTop (Ioo (-r) r))
    (hsecond : TendstoUniformlyOn (fun n (t : ℝ) =>
        deriv (deriv (renormalizedPolynomial (x n) (c n))) t)
      (fun t : ℝ => deriv (deriv g) t) atTop (Ioo (-r) r)) :
    ∃ ν : Parameters, E ν = g ∧
      TendstoLocallyUniformlyOn (fun n => renormalizedPolynomial (x n) (c n)) g atTop univ :=
  OV.proposition_4_6 hg hr hreal hfirst hsecond

theorem proposition_4_7_analytic {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (lam : S → (N : ℕ) → Fin N → ℝ) (F : S → ℂ → ℂ)
    (h45 : ∀ᵐ s ∂μ, Differentiable ℂ (F s) ∧
      RealC2Converges (fun N => softEdgePolynomial (lam s N)) (F s)) :
    ∀ᵐ s ∂μ, ∃ ω : Parameters, E ω = F s ∧
      ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn
        (fun N => softEdgePolynomial (lam s N)) (F s) atTop K :=
  OV.proposition_4_7_analytic μ lam F h45

theorem proposition_5_1 : ∃ L : ℝ, 0 < L ∧ ∀ (ω ν : Parameters) (z : ℂ),
    ‖E ω z - E ν z‖ ≤
      Real.exp (|ω.gamma1| * ‖z‖ + 5 * ω.delta * ‖z‖ ^ 2) *
        (Real.exp (|ω.gamma1 - ν.gamma1| * ‖z‖ + |ω.delta - ν.delta| / 2 * ‖z‖ ^ 2) - 1) +
      ‖z‖ * (∑' i, (|ω.pos i - ν.pos i| ^ 3 + |ω.neg i - ν.neg i| ^ 3)) ^ (1 / 3 : ℝ) *
        Real.exp (|ν.gamma1| * ‖z‖ + ν.delta / 2 * ‖z‖ ^ 2 +
          L * (‖z‖ * (Real.sqrt ω.delta + Real.sqrt ν.delta) + 1) ^ 3) :=
  OV.proposition_5_1

theorem lemma_5_3 {ω : ℕ → Parameters} {ν : Parameters} (h : Tendsto ω atTop (𝓝 ν)) :
    Tendsto (fun n => ∑' i, |(ω n).pos i - ν.pos i| ^ 3) atTop (𝓝 0) ∧
      Tendsto (fun n => ∑' i, |(ω n).neg i - ν.neg i| ^ 3) atTop (𝓝 0) :=
  OV.lemma_5_3 h

theorem proposition_5_6 :
    Function.Bijective (fun ν : ProbabilityMeasure Parameters => ν.map (fun p => (⟨EContinuous p, ⟨p, rfl⟩⟩ : LaguerrePolya))) :=
  OV.proposition_5_6

theorem proposition_5_7 (ω : Parameters) :
    (∀ z : ℂ, Tendsto (fun R : ℝ => pvProduct ω R z) atTop (𝓝 (E ω z))) ↔
      Tendsto (pvSum ω) atTop (𝓝 ω.gamma1) ∧ ω.gamma2 = 0 :=
  OV.proposition_5_7 ω

open OV.Higher in
theorem remark_5_5 (r : ℕ) (hr : 2≤r) :
    (∀ ω : Parameters r hr,
      HasProdLocallyUniformlyOn (fun i z => factor r (z*(ω.pos i : ℂ)))
        (product r ω.pos) univ ∧
      HasProdLocallyUniformlyOn (fun i z => factor r (z*((-ω.neg i : ℝ) : ℂ)))
        (product r (fun i => -ω.neg i)) univ) ∧
    (∀ ω : Parameters r hr, Differentiable ℂ (E ω)) ∧
    Continuous (@EContinuous r hr) ∧
    (∀ (ω ν : Parameters r hr) (z : ℂ), ‖E ω z-E ν z‖≤differenceBound ω ν z) ∧
    (∀ (ω : ℕ → Parameters r hr) (ν : Parameters r hr), Tendsto ω atTop (𝓝 ν) →
      Tendsto (fun n => distance (ω n) ν) atTop (𝓝 0) ∧
      TendstoLocallyUniformlyOn (fun n => E (ω n)) (E ν) atTop univ) :=
  OV.Higher.remark_5_5 r hr

open OV.Higher in
theorem remark_5_5_order_two :
    (∀ ω : OV.Parameters, parametersTwoHomeomorph ω = fromOriginal ω) ∧
    (∀ (ω : OV.Parameters) (z : ℂ), E (parametersTwoHomeomorph ω) z = OV.E ω z) :=
  OV.Higher.remark_5_5_order_two

end PaperComparator.Analysis
