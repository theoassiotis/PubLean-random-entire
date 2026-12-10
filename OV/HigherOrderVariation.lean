module

public import OV.HigherOrderBounds
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
set_option autoImplicit false

open Finset Set

namespace OV.Higher

theorem hasDerivAt_counterterm (r : ℕ) (w : ℂ) :
    HasDerivAt (counterterm r) (∑ j ∈ range r, w^j) w := by
  have h := ((Complex.hasDerivAt_logTaylor r (-w)).comp w (hasDerivAt_id w).neg).neg
  convert h using 1
  · rfl
  · simp only [mul_neg, mul_one, neg_neg]
    apply sum_congr rfl
    intro j _
    rw [← mul_pow]
    simp

theorem hasDerivAt_factor (r : ℕ) (w : ℂ) :
    HasDerivAt (factor r) (-(w^r) * Complex.exp (counterterm r w)) w := by
  have h := ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).mul
    (hasDerivAt_counterterm r w).cexp
  convert h using 1
  · rfl
  · calc
      _ = ((∑ j ∈ range r, w^j) * (1-w) - 1) * Complex.exp (counterterm r w) := by
        rw [geom_sum_mul_neg]
        ring
      _ = _ := by simp only [Pi.sub_apply, id_eq]; ring

theorem norm_factor_deriv_le (r : ℕ) {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) :
    ‖-(w^r) * Complex.exp (counterterm r w)‖ ≤
      R^r * Real.exp ((r : ℝ) * (max 1 R)^r) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hw
  rw [norm_mul, norm_neg, norm_pow]
  have he : ‖Complex.exp (counterterm r w)‖ ≤
      Real.exp ((r : ℝ) * (max 1 R)^r) :=
    (Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr (norm_counterterm_le (le_max_left _ _) (hw.trans (le_max_right _ _))))
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw _) he (norm_nonneg _) (by positivity)

theorem factor_sub_le (r : ℕ) {v w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖factor r w - factor r v‖ ≤
      (R^r * Real.exp ((r : ℝ) * (max 1 R)^r)) * ‖w-v‖ := by
  apply (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hasDerivAt_factor r u).hasDerivWithinAt)
    (fun u hu => norm_factor_deriv_le r (by simpa using hu))
    (by simpa using hv) (by simpa using hw)

/-- A global order-(r+1) deviation bound, with one uniform constant on a disk. -/
theorem factor_sub_one_le_disk (r : ℕ) {w : ℂ} {R : ℝ} (hR : 0 ≤ R) (hw : ‖w‖ ≤ R) :
    ‖factor r w - 1‖ ≤ ‖w‖^(r+1) * Real.exp ((r : ℝ) * (max 1 R)^r) := by
  have h := factor_sub_le r (v := 0) (w := w) (norm_nonneg w)
    (by simpa using norm_nonneg w) (le_refl ‖w‖)
  simp only [factor_zero, sub_zero] at h
  calc
    _ ≤ (‖w‖^r * Real.exp ((r : ℝ) * (max 1 ‖w‖)^r)) * ‖w‖ := h
    _ ≤ (‖w‖^r * Real.exp ((r : ℝ) * (max 1 R)^r)) * ‖w‖ := by
      gcongr
    _ = _ := by rw [pow_succ]; ring

theorem factor_coeff_sub_le (r : ℕ) (z : ℂ) (a b : ℝ) {M : ℝ}
    (hab : max |a| |b| ≤ M) :
    ‖factor r (z * (a : ℂ)) - factor r (z * (b : ℂ))‖ ≤
      ‖z‖^(r+1) * |a-b| * (|a|^r + |b|^r) *
        Real.exp ((r : ℝ) * (max 1 (‖z‖ * M))^r) := by
  let A := max |a| |b|
  have hA : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hv : ‖z * (a : ℂ)‖ ≤ ‖z‖ * A := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have hw : ‖z * (b : ℂ)‖ ≤ ‖z‖ * A := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  have hn : ‖z * (a : ℂ) - z * (b : ℂ)‖ = ‖z‖ * |a-b| := by
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hp : A^r ≤ |a|^r + |b|^r := by
    rcases le_total |a| |b| with h | h
    · rw [show A = |b| from max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [show A = |a| from max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ((‖z‖ * A)^r * Real.exp ((r : ℝ) * (max 1 (‖z‖ * A))^r)) *
        ‖z * (a : ℂ) - z * (b : ℂ)‖ := factor_sub_le r (by positivity) hw hv
    _ = ‖z‖^(r+1) * |a-b| * A^r *
        Real.exp ((r : ℝ) * (max 1 (‖z‖ * A))^r) := by rw [hn, mul_pow, pow_succ]; ring
    _ ≤ _ := by gcongr

end OV.Higher
