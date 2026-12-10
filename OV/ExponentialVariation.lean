module

public import OV.InfiniteProductVariation

/-! # The exponential prefactor estimates in Proposition 5.1 -/

@[expose] public section

namespace OV

theorem norm_cexp_sub_one_le (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
  simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1

theorem norm_cexp_sub_cexp_le {u v : ℂ} {A B : ℝ}
    (hu : ‖u‖ ≤ A) (hv : ‖v - u‖ ≤ B) :
    ‖Complex.exp u - Complex.exp v‖ ≤ Real.exp A * (Real.exp B - 1) := by
  have he : Complex.exp u - Complex.exp v = Complex.exp u * (1 - Complex.exp (v - u)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, show u + (v - u) = v by ring]
  rw [he, norm_mul, norm_sub_rev]
  exact mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hu))
    ((norm_cexp_sub_one_le _).trans (sub_le_sub_right (Real.exp_le_exp.mpr hv) 1))
    (norm_nonneg _) (Real.exp_pos _).le

noncomputable def gaussianPart (ω : Parameters) (z : ℂ) : ℂ :=
  Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.delta : ℂ) / 2 * z ^ 2)

theorem E_eq_parts (ω : Parameters) (z : ℂ) : E ω z = gaussianPart ω z * quadraticPart ω z := by
  rw [E_eq_quadraticProduct, gaussianPart, quadraticPart]
  ring

theorem norm_quadraticPart_le (ω : Parameters) (z : ℂ) :
    ‖quadraticPart ω z‖ ≤ Real.exp ((9 / 2 : ℝ) * ω.delta * ‖z‖ ^ 2) := by
  have hn : Summable (fun i => (-ω.neg i) ^ 2) := by simpa using ω.neg_sq_summable
  rw [quadraticPart, norm_mul]
  calc
    _ ≤ Real.exp ((9 / 2 : ℝ) * ‖z‖ ^ 2 * (∑' i, (ω.pos i) ^ 2)) *
        Real.exp ((9 / 2 : ℝ) * ‖z‖ ^ 2 * (∑' i, (-ω.neg i) ^ 2)) :=
      mul_le_mul (norm_quadraticProduct_le ω.pos_sq_summable z)
        (norm_quadraticProduct_le hn z) (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((9 / 2 : ℝ) * ‖z‖ ^ 2 *
        ((∑' i, (ω.pos i) ^ 2) + ∑' i, (ω.neg i) ^ 2)) := by
      simp only [neg_sq]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left ω.square_sum_le
        (by positivity : 0 ≤ (9 / 2 : ℝ) * ‖z‖ ^ 2)
      exact Real.exp_le_exp.mpr (by nlinarith [hh])

theorem norm_quadratic_exponent_le (g d : ℝ) (z : ℂ) :
    ‖-(g : ℂ) * z - (d : ℂ) / 2 * z ^ 2‖ ≤ |g| * ‖z‖ + |d| / 2 * ‖z‖ ^ 2 := by
  calc
    _ ≤ ‖-(g : ℂ) * z‖ + ‖(d : ℂ) / 2 * z ^ 2‖ := norm_sub_le _ _
    _ = _ := by norm_num [norm_mul, norm_neg, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs]

theorem norm_gaussianPart_le (ω : Parameters) (z : ℂ) :
    ‖gaussianPart ω z‖ ≤ Real.exp (|ω.gamma1| * ‖z‖ + ω.delta / 2 * ‖z‖ ^ 2) := by
  apply (Complex.norm_exp_le_exp_norm _).trans
  apply Real.exp_le_exp.mpr
  simpa only [abs_of_nonneg ω.delta_nonneg] using norm_quadratic_exponent_le ω.gamma1 ω.delta z

theorem gaussianPart_diff_le (ω ν : Parameters) (z : ℂ) :
    ‖gaussianPart ω z - gaussianPart ν z‖ ≤
      Real.exp (|ω.gamma1| * ‖z‖ + ω.delta / 2 * ‖z‖ ^ 2) *
        (Real.exp (|ω.gamma1 - ν.gamma1| * ‖z‖ + |ω.delta - ν.delta| / 2 * ‖z‖ ^ 2) - 1) := by
  apply norm_cexp_sub_cexp_le
  · simpa only [abs_of_nonneg ω.delta_nonneg] using norm_quadratic_exponent_le ω.gamma1 ω.delta z
  · have he : (-(ν.gamma1 : ℂ) * z - (ν.delta : ℂ) / 2 * z ^ 2) -
        (-(ω.gamma1 : ℂ) * z - (ω.delta : ℂ) / 2 * z ^ 2) =
        -((ν.gamma1 - ω.gamma1 : ℝ) : ℂ) * z - ((ν.delta - ω.delta : ℝ) : ℂ) / 2 * z ^ 2 := by
      push_cast
      ring
    rw [he]
    simpa only [abs_sub_comm] using norm_quadratic_exponent_le
      (ν.gamma1 - ω.gamma1) (ν.delta - ω.delta) z

end OV
