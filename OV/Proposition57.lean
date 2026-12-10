module

public import OV.PrincipalValueCutoffs

/-! # Proposition 5.7: principal-value products and parameter conditions -/

@[expose] public section

open Filter Set
open scoped Topology

namespace OV

theorem canonicalProduct_I_ne_zero {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2)) :
    canonicalProduct a Complex.I ≠ 0 := by
  intro hz
  obtain ⟨i, hi⟩ := (canonicalProduct_eq_zero_iff ha Complex.I).mp hz
  have he := congrArg Complex.re hi
  norm_num [Complex.mul_re] at he

theorem signedCanonical_I_ne_zero (ω : Parameters) : signedCanonical ω Complex.I ≠ 0 := by
  have hn : Summable (fun i => (-ω.neg i) ^ 2) := by simpa using ω.neg_sq_summable
  exact mul_ne_zero (canonicalProduct_I_ne_zero ω.pos_sq_summable) (canonicalProduct_I_ne_zero hn)

theorem pvCanonical_norm_I (ω : Parameters) (R : ℝ) :
    ‖pvCanonical ω R Complex.I‖ = ‖pvProduct ω R Complex.I‖ := by
  rw [pvCanonical_eq, norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

theorem E_norm_I (ω : Parameters) :
    ‖E ω Complex.I‖ = Real.exp (ω.gamma2 / 2) * ‖signedCanonical ω Complex.I‖ := by
  rw [E_eq_signedCanonical, norm_mul, Complex.norm_exp]
  have he : (-(ω.gamma1 : ℂ) * Complex.I - (ω.gamma2 : ℂ) / 2 * Complex.I ^ 2).re =
      ω.gamma2 / 2 := by norm_num [Complex.I_sq, Complex.mul_re, Complex.div_re]
  rw [he]

/-- The modulus at i detects exactly the residual Gaussian factor. -/
theorem gamma2_eq_zero_of_pvProduct_tendsto (ω : Parameters)
    (h : ∀ z : ℂ, Tendsto (fun R : ℝ => pvProduct ω R z) atTop (𝓝 (E ω z))) : ω.gamma2 = 0 := by
  have ht := (h Complex.I).norm.congr (fun R => (pvCanonical_norm_I ω R).symm)
  have he := tendsto_nhds_unique ht (pvCanonical_tendsto ω Complex.I).norm
  have hm : Real.exp (ω.gamma2 / 2) * ‖signedCanonical ω Complex.I‖ =
      1 * ‖signedCanonical ω Complex.I‖ := by
    rw [← E_norm_I, he, one_mul]
  have hexp := mul_right_cancel₀ (norm_ne_zero_iff.mpr (signedCanonical_I_ne_zero ω)) hm
  have hzero : ω.gamma2 / 2 = 0 := Real.exp_injective (by simpa using hexp)
  linarith

theorem exists_real_pos_E_ne_zero (ω : Parameters) : ∃ t : ℝ, 0 < t ∧ E ω t ≠ 0 := by
  have hc : Continuous (fun t : ℝ => E ω t) := (E_entire ω).continuous.comp Complex.continuous_ofReal
  have hh : ∀ᶠ t : ℝ in 𝓝 0, E ω t ≠ 0 := hc.continuousAt.eventually_ne (by simp)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨ε / 2, by positivity, hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε / 2)]
  linarith

/-- Real evaluation near zero recovers the principal-value sum without a
modulo-2*pi ambiguity. -/
theorem pvSum_tendsto_of_pvProduct_tendsto (ω : Parameters)
    (h : ∀ z : ℂ, Tendsto (fun R : ℝ => pvProduct ω R z) atTop (𝓝 (E ω z))) :
    Tendsto (pvSum ω) atTop (𝓝 ω.gamma1) := by
  have hγ := gamma2_eq_zero_of_pvProduct_tendsto ω h
  obtain ⟨t, ht, htE⟩ := exists_real_pos_E_ne_zero ω
  have hC : signedCanonical ω t ≠ 0 := by
    intro hc
    apply htE
    rw [E_eq_signedCanonical, hc, mul_zero]
  have he : E ω t / signedCanonical ω t = Complex.exp (-(ω.gamma1 : ℂ) * (t : ℂ)) := by
    rw [E_eq_signedCanonical, hγ]
    simp [hC]
  have hratio := (h (t : ℂ)).div (pvCanonical_tendsto ω (t : ℂ)) hC
  rw [he] at hratio
  have hExp : Tendsto (fun R => Complex.exp (-((t : ℂ) * (pvSum ω R : ℂ)))) atTop
      (𝓝 (Complex.exp (-(ω.gamma1 : ℂ) * (t : ℂ)))) := by
    apply hratio.congr'
    filter_upwards [(pvCanonical_tendsto ω (t : ℂ)).eventually_ne hC] with R hR
    change pvProduct ω R (t : ℂ) / pvCanonical ω R (t : ℂ) = _
    rw [pvProduct_eq]
    exact mul_div_cancel_right₀ _ hR
  have hExpR : Tendsto (fun R => Real.exp (-(t * pvSum ω R))) atTop
      (𝓝 (Real.exp (-(t * ω.gamma1)))) := by
    have hh := (Complex.continuous_re.tendsto _).comp hExp
    simpa only [Function.comp_def, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_re, neg_mul, mul_comm ω.gamma1 t] using hh
  have hlog := (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp hExpR
  have hlin : Tendsto (fun R => -(t * pvSum ω R)) atTop (𝓝 (-(t * ω.gamma1))) := by
    simpa only [Function.comp_def, Real.log_exp] using hlog
  have hdiv := hlin.div_const (-t)
  simpa only [neg_mul, neg_div_neg_eq, mul_div_cancel_left₀ _ ht.ne'] using hdiv

/-- The forward direction needs exactly the principal-value trace and no Gaussian part. -/
theorem pvProduct_tendsto_of_parameters (ω : Parameters)
    (hs : Tendsto (pvSum ω) atTop (𝓝 ω.gamma1)) (hγ : ω.gamma2 = 0) (z : ℂ) :
    Tendsto (fun R : ℝ => pvProduct ω R z) atTop (𝓝 (E ω z)) := by
  have hsC := (Complex.continuous_ofReal.tendsto ω.gamma1).comp hs
  have he := (Complex.continuous_exp.tendsto _).comp ((hsC.const_mul z).neg)
  have hp := he.mul (pvCanonical_tendsto ω z)
  rw [E_eq_signedCanonical, hγ]
  simp only [Complex.ofReal_zero, zero_div, zero_mul, sub_zero]
  have hcomm : -(z * (ω.gamma1 : ℂ)) = -(ω.gamma1 : ℂ) * z := by ring
  simpa only [Function.comp_def, hcomm, pvProduct_eq] using hp

/-- **Proposition 5.7**. For R>=1 these are exactly the finite products and sums
with magnitude cutoff R^(-2) in equations (26)–(27). -/
theorem proposition_5_7 (ω : Parameters) :
    (∀ z : ℂ, Tendsto (fun R : ℝ => pvProduct ω R z) atTop (𝓝 (E ω z))) ↔
      Tendsto (pvSum ω) atTop (𝓝 ω.gamma1) ∧ ω.gamma2 = 0 := by
  constructor
  · intro h
    exact ⟨pvSum_tendsto_of_pvProduct_tendsto ω h, gamma2_eq_zero_of_pvProduct_tendsto ω h⟩
  · rintro ⟨hs, hγ⟩ z
    exact pvProduct_tendsto_of_parameters ω hs hγ z

end OV
