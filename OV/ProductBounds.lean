module

public import OV.ParameterFunctions

/-! # Global product bounds used in the quantitative Proposition 5.1 -/

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- The global quadratic bound used in the paper, proved from the existing local estimate. -/
theorem norm_factor_le_exp_four_sq (w : ℂ) : ‖factor w‖ ≤ Real.exp (4 * ‖w‖ ^ 2) := by
  by_cases hw : ‖w‖ ≤ 1
  · calc
      _ ≤ ‖factor w - 1‖ + 1 := by simpa using norm_le_norm_sub_add (factor w) 1
      _ ≤ 3 * ‖w‖ ^ 2 + 1 := by linarith [norm_factor_sub_one_le hw]
      _ ≤ Real.exp (3 * ‖w‖ ^ 2) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])
  · have hr : 1 ≤ ‖w‖ := le_of_lt (lt_of_not_ge hw)
    calc
      _ = ‖1 - w‖ * ‖Complex.exp w‖ := norm_mul _ _
      _ ≤ (1 + ‖w‖) * Real.exp ‖w‖ := by
        gcongr
        · simpa using norm_sub_le (1 : ℂ) w
        · exact Complex.norm_exp_le_exp_norm w
      _ ≤ Real.exp ‖w‖ * Real.exp ‖w‖ := by
        gcongr
        linarith [Real.add_one_le_exp ‖w‖]
      _ = Real.exp (2 * ‖w‖) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem norm_canonicalProduct_le {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    ‖canonicalProduct a z‖ ≤ Real.exp (4 * ‖z‖ ^ 2 * (∑' i, (a i) ^ 2)) := by
  have hp := (canonicalProduct_hasProdLocallyUniformlyOn ha).hasProd (Set.mem_univ z)
  apply le_of_tendsto hp.norm
  apply Eventually.of_forall
  intro s
  calc
    _ = ∏ i ∈ s, ‖factor (z * (a i : ℂ))‖ := norm_prod _ _
    _ ≤ ∏ i ∈ s, Real.exp (4 * ‖z‖ ^ 2 * (a i) ^ 2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      simpa only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc] using
        norm_factor_le_exp_four_sq (z * (a i : ℂ))
    _ = Real.exp (4 * ‖z‖ ^ 2 * ∑ i ∈ s, (a i) ^ 2) := by rw [← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ha.sum_le_tsum s (fun _ _ => sq_nonneg _)) (by positivity))

/-- The intermediate product in the paper's factorisation is bounded quadratically. -/
theorem norm_quadraticProduct_le {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    ‖quadraticProduct a z‖ ≤ Real.exp ((9 / 2 : ℝ) * ‖z‖ ^ 2 * (∑' i, (a i) ^ 2)) := by
  rw [quadraticProduct_eq_canonicalProduct ha, norm_mul]
  have hex : ‖Complex.exp (z ^ 2 / 2 * (↑(∑' i, (a i) ^ 2) : ℂ))‖ ≤
      Real.exp (‖z‖ ^ 2 / 2 * (∑' i, (a i) ^ 2)) := by
    have hs : 0 ≤ ∑' i, (a i) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
    calc
      _ ≤ Real.exp ‖z ^ 2 / 2 * (↑(∑' i, (a i) ^ 2) : ℂ)‖ := Complex.norm_exp_le_exp_norm _
      _ = _ := by simp [norm_pow, abs_of_nonneg hs]
  calc
    _ ≤ Real.exp (4 * ‖z‖ ^ 2 * (∑' i, (a i) ^ 2)) *
        Real.exp (‖z‖ ^ 2 / 2 * (∑' i, (a i) ^ 2)) :=
      mul_le_mul (norm_canonicalProduct_le ha z) hex (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end OV
