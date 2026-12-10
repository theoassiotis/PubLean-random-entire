module

public import OV.ProductBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Elementary variation estimates for genus-two factors

These estimates replace the regularised-operator determinant machinery used in
the source proof of Proposition 5.1.
-/

@[expose] public section

open Finset Set

namespace OV

theorem norm_prod_le_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ Real.exp (c i)) :
    ‖∏ i ∈ s, f i‖ ≤ Real.exp (∑ i ∈ s, c i) := by
  rw [norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hf

/-- A telescoping estimate with one common product majorant. -/
theorem norm_prod_sub_prod_le_exp_sum {ι : Type*} (s : Finset ι)
    (f g : ι → ℂ) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ Real.exp (c i))
    (hg : ∀ i ∈ s, ‖g i‖ ≤ Real.exp (c i)) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤
      Real.exp (∑ i ∈ s, c i) * ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih' := ih (fun i hi => hc i (mem_insert_of_mem hi))
      (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hg i (mem_insert_of_mem hi))
    have hgp := norm_prod_le_exp_sum s g c (fun i hi => hg i (mem_insert_of_mem hi))
    have hfa := hf a (mem_insert_self _ _)
    have hca : 1 ≤ Real.exp (c a) := Real.one_le_exp (hc a (mem_insert_self _ _))
    rw [prod_insert ha, prod_insert ha, sum_insert ha, sum_insert ha]
    calc
      _ = ‖f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) +
          (f a - g a) * ∏ i ∈ s, g i‖ := by congr 1; ring
      _ ≤ ‖f a‖ * ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ +
          ‖f a - g a‖ * ‖∏ i ∈ s, g i‖ := by
        simpa only [norm_mul] using norm_add_le
          (f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)) ((f a - g a) * ∏ i ∈ s, g i)
      _ ≤ Real.exp (c a) * (Real.exp (∑ i ∈ s, c i) * ∑ i ∈ s, ‖f i - g i‖) +
          ‖f a - g a‖ * Real.exp (∑ i ∈ s, c i) := by
        gcongr
      _ ≤ Real.exp (c a) * Real.exp (∑ i ∈ s, c i) *
          (‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖) := by
        nlinarith [mul_le_mul_of_nonneg_right hca
          (mul_nonneg (norm_nonneg (f a - g a)) (Real.exp_pos (∑ i ∈ s, c i)).le)]
      _ = _ := by rw [Real.exp_add]

theorem hasDerivAt_quadraticFactor (w : ℂ) :
    HasDerivAt quadraticFactor (-(w ^ 2) * Complex.exp (w + w ^ 2 / 2)) w := by
  have hi := hasDerivAt_id w
  have he := (hi.add ((hi.pow 2).div_const 2)).cexp
  have h := ((hasDerivAt_const w (1 : ℂ)).sub hi).mul he
  convert h using 1
  · funext u
    rfl
  · change -(w ^ 2) * Complex.exp (w + w ^ 2 / 2) =
      (0 - 1) * Complex.exp (w + w ^ 2 / 2) +
        (1 - w) * (Complex.exp (w + w ^ 2 / 2) * (1 + 2 * w ^ (2 - 1) * 1 / 2))
    ring

theorem norm_quadraticFactor_le (w : ℂ) :
    ‖quadraticFactor w‖ ≤ Real.exp ((9 / 2 : ℝ) * ‖w‖ ^ 2) := by
  have he : quadraticFactor w = factor w * Complex.exp (w ^ 2 / 2) := by
    rw [quadraticFactor, factor, Complex.exp_add]
    ring
  rw [he, norm_mul]
  calc
    _ ≤ Real.exp (4 * ‖w‖ ^ 2) * Real.exp (‖w‖ ^ 2 / 2) := by
      apply mul_le_mul (norm_factor_le_exp_four_sq w) _ (norm_nonneg _) (Real.exp_pos _).le
      convert Complex.norm_exp_le_exp_norm (w ^ 2 / 2) using 1; norm_num [norm_div, norm_pow]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem norm_quadraticFactor_deriv_le {w : ℂ} {R : ℝ} (_hR : 0 ≤ R) (hw : ‖w‖ ≤ R) :
    ‖-(w ^ 2) * Complex.exp (w + w ^ 2 / 2)‖ ≤ R ^ 2 * Real.exp (R + R ^ 2 / 2) := by
  rw [norm_mul, norm_neg, norm_pow]
  have hex : ‖Complex.exp (w + w ^ 2 / 2)‖ ≤ Real.exp (R + R ^ 2 / 2) := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ‖w‖ + ‖w ^ 2 / 2‖ := norm_add_le _ _
      _ = ‖w‖ + ‖w‖ ^ 2 / 2 := by norm_num [norm_div, norm_pow]
      _ ≤ _ := by gcongr
  exact mul_le_mul (by gcongr) hex (norm_nonneg _) (sq_nonneg _)

theorem norm_quadraticFactor_sub_le {v w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖quadraticFactor w - quadraticFactor v‖ ≤
      (R ^ 2 * Real.exp (R + R ^ 2 / 2)) * ‖w - v‖ := by
  apply (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hasDerivAt_quadraticFactor u).hasDerivWithinAt)
    (fun u hu => norm_quadraticFactor_deriv_le hR (by simpa using hu))
    (by simpa using hv) (by simpa using hw)

theorem norm_quadraticFactor_coeff_sub_le (z : ℂ) (a b : ℝ) {ρ : ℝ}
    (hab : |a| + |b| ≤ ρ) :
    ‖quadraticFactor (z * (a : ℂ)) - quadraticFactor (z * (b : ℂ))‖ ≤
      ‖z‖ ^ 3 * |a - b| * (|a| + |b|) ^ 2 *
        Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2) := by
  have hρ : 0 ≤ ρ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hab
  have hv : ‖z * (a : ℂ)‖ ≤ ‖z‖ * (|a| + |b|) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hw : ‖z * (b : ℂ)‖ ≤ ‖z‖ * (|a| + |b|) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact le_add_of_nonneg_left (abs_nonneg _)
  have he : Real.exp (‖z‖ * (|a| + |b|) + (‖z‖ * (|a| + |b|)) ^ 2 / 2) ≤
      Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    rw [mul_pow]
    gcongr
  have hn : ‖z * (a : ℂ) - z * (b : ℂ)‖ = ‖z‖ * |a - b| := by
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ((‖z‖ * (|a| + |b|)) ^ 2 *
        Real.exp (‖z‖ * (|a| + |b|) + (‖z‖ * (|a| + |b|)) ^ 2 / 2)) *
          ‖z * (a : ℂ) - z * (b : ℂ)‖ :=
      norm_quadraticFactor_sub_le (by positivity) hw hv
    _ ≤ ((‖z‖ * (|a| + |b|)) ^ 2 *
        Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2)) * (‖z‖ * |a - b|) := by
      rw [hn]
      gcongr
    _ = _ := by ring

end OV
