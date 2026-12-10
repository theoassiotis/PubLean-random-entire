module

public import OV.PositiveZeros

/-! # Finite threshold cutoffs for the principal-value products in Proposition 5.7 -/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace OV

abbrev NonzeroIndex (a : ℕ → ℝ) := {i : ℕ // a i ≠ 0}

/-- Equal to R^(-2) for R>=1; the harmless extension makes it positive at every R. -/
noncomputable def cutoffThreshold (R : ℝ) : ℝ := ((max R 1)⁻¹) ^ 2

theorem cutoffThreshold_of_one_le {R : ℝ} (hR : 1 ≤ R) :
    cutoffThreshold R = (R⁻¹) ^ 2 := by
  simp only [cutoffThreshold, max_eq_left hR]

theorem cutoffThreshold_pos (R : ℝ) : 0 < cutoffThreshold R := by
  apply sq_pos_of_pos
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

theorem cutoffThreshold_tendsto : Tendsto cutoffThreshold atTop (𝓝 (0 : ℝ)) := by
  change Tendsto (fun R : ℝ => ((max R 1)⁻¹) ^ 2) atTop (𝓝 (0 : ℝ))
  have hm : Tendsto (fun R : ℝ => max R 1) atTop atTop :=
    tendsto_atTop_mono (fun R => le_max_left R 1) tendsto_id
  simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_inv_atTop_zero.comp hm).pow 2

theorem finite_above_threshold {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2))
    {ε : ℝ} (hε : 0 < ε) : {i | ε < a i}.Finite := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_abs_of_summable_sq ha).eventually_lt_const hε)
  apply (Finset.finite_toSet (range M)).subset
  intro i hi
  simp only [mem_coe, Finset.mem_range]
  by_contra hn
  have h := hM i (by omega)
  exact (not_lt_of_ge (le_abs_self (a i) |>.trans h.le)) hi

/-- Thresholds select indices, so coincident values retain their multiplicities. -/
noncomputable def rootCutoff {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2))
    (R : ℝ) : Finset (NonzeroIndex a) :=
  (Set.Finite.preimage Subtype.val_injective.injOn
    (finite_above_threshold ha (cutoffThreshold_pos R))).toFinset

@[simp] theorem mem_rootCutoff {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2))
    (R : ℝ) (i : NonzeroIndex a) : i ∈ rootCutoff ha R ↔ cutoffThreshold R < a i.val := by
  classical
  simp [rootCutoff]

theorem rootCutoff_tendsto {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2))
    (ha0 : ∀ i, 0 ≤ a i) : Tendsto (rootCutoff ha) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro s
  change ∀ᶠ R in atTop, ∀ i ∈ s, i ∈ rootCutoff ha R
  apply (eventually_all_finset s).mpr
  intro i _
  have hi : 0 < a i.val := lt_of_le_of_ne (ha0 _) (Ne.symm i.property)
  simpa only [mem_rootCutoff] using cutoffThreshold_tendsto.eventually_lt_const hi

/-- Canonical factors over threshold cutoffs converge even at zeros of the limit. -/
theorem canonicalProduct_cutoff_tendsto {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (ha0 : ∀ i, 0 ≤ a i) (z : ℂ) :
    Tendsto (fun R => ∏ i ∈ rootCutoff ha R, factor (z * (a i.val : ℂ))) atTop
      (𝓝 (canonicalProduct a z)) := by
  have htriv : ∀ i : ℕ, i ∉ range (Subtype.val : NonzeroIndex a → ℕ) →
      factor (z * (a i : ℂ)) = 1 := by
    intro i hi
    have hz : a i = 0 := by
      by_contra hn
      exact hi ⟨⟨i, hn⟩, rfl⟩
    simp [hz]
  have hp := (Subtype.val_injective.hasProd_iff htriv).mpr
    ((canonicalProduct_hasProdLocallyUniformlyOn ha).hasProd (mem_univ z))
  change Tendsto (fun s : Finset (NonzeroIndex a) =>
    ∏ i ∈ s, factor (z * (a i.val : ℂ))) atTop (𝓝 (canonicalProduct a z)) at hp
  exact hp.comp (rootCutoff_tendsto ha ha0)

/-- Negative coordinates use the same magnitude cutoff and the opposite canonical sign. -/
theorem canonicalProduct_neg_cutoff_tendsto {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (ha0 : ∀ i, 0 ≤ a i) (z : ℂ) :
    Tendsto (fun R => ∏ i ∈ rootCutoff ha R, factor (z * (-a i.val : ℂ))) atTop
      (𝓝 (canonicalProduct (fun i => -a i) z)) := by
  have h := canonicalProduct_cutoff_tendsto ha ha0 (-z)
  simpa only [canonicalProduct, Complex.ofReal_neg, neg_mul, mul_neg] using h

noncomputable def pvSum (ω : Parameters) (R : ℝ) : ℝ :=
  (∑ i ∈ rootCutoff ω.pos_sq_summable R, ω.pos i.val) -
    (∑ i ∈ rootCutoff ω.neg_sq_summable R, ω.neg i.val)

noncomputable def pvProduct (ω : Parameters) (R : ℝ) (z : ℂ) : ℂ :=
  (∏ i ∈ rootCutoff ω.pos_sq_summable R, (1 - z * (ω.pos i.val : ℂ))) *
    (∏ i ∈ rootCutoff ω.neg_sq_summable R, (1 + z * (ω.neg i.val : ℂ)))

noncomputable def pvCanonical (ω : Parameters) (R : ℝ) (z : ℂ) : ℂ :=
  (∏ i ∈ rootCutoff ω.pos_sq_summable R, factor (z * (ω.pos i.val : ℂ))) *
    (∏ i ∈ rootCutoff ω.neg_sq_summable R, factor (z * (-ω.neg i.val : ℂ)))

noncomputable def signedCanonical (ω : Parameters) (z : ℂ) : ℂ :=
  canonicalProduct ω.pos z * canonicalProduct (fun i => -ω.neg i) z

theorem pvCanonical_tendsto (ω : Parameters) (z : ℂ) :
    Tendsto (fun R => pvCanonical ω R z) atTop (𝓝 (signedCanonical ω z)) :=
  (canonicalProduct_cutoff_tendsto ω.pos_sq_summable ω.pos_nonneg z).mul
    (canonicalProduct_neg_cutoff_tendsto ω.neg_sq_summable ω.neg_nonneg z)

theorem pvCanonical_eq (ω : Parameters) (R : ℝ) (z : ℂ) :
    pvCanonical ω R z = pvProduct ω R z * Complex.exp (z * (pvSum ω R : ℂ)) := by
  classical
  unfold pvCanonical pvProduct pvSum
  simp only [factor, Finset.prod_mul_distrib, ← Complex.exp_sum,
    mul_neg, sub_neg_eq_add, Complex.ofReal_sub, Complex.ofReal_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [mul_sub, Complex.exp_sub]
  simp only [Complex.exp_neg]
  ring

theorem pvProduct_eq (ω : Parameters) (R : ℝ) (z : ℂ) :
    pvProduct ω R z = Complex.exp (-(z * (pvSum ω R : ℂ))) * pvCanonical ω R z := by
  rw [pvCanonical_eq]
  have he : Complex.exp (-(z * (pvSum ω R : ℂ))) * Complex.exp (z * (pvSum ω R : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    _ = 1 * pvProduct ω R z := (one_mul _).symm
    _ = _ := by rw [← he]; ring

theorem E_eq_signedCanonical (ω : Parameters) (z : ℂ) :
    E ω z = Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.gamma2 : ℂ) / 2 * z ^ 2) *
      signedCanonical ω z := by rw [E, signedCanonical]; ring

end OV
