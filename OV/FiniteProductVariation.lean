module

public import OV.CubicHolder

/-! # Quantitative variation of finite genus-two products -/

@[expose] public section

open Finset

namespace OV

theorem four_sq_exp_le_exp_cube {t : ℝ} (ht : 0 ≤ t) :
    4 * t ^ 2 * Real.exp (t + 5 * t ^ 2) ≤ Real.exp (10 * (t + 1) ^ 3) := by
  calc
    _ ≤ Real.exp (4 * t ^ 2) * Real.exp (t + 5 * t ^ 2) := by
      gcongr
      linarith [Real.add_one_le_exp (4 * t ^ 2)]
    _ = Real.exp (t + 9 * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t, pow_nonneg ht 3])

theorem finite_quadraticProduct_diff_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (z : ℂ)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∑ i ∈ s, (a i) ^ 2 ≤ A) (hb : ∑ i ∈ s, (b i) ^ 2 ≤ B)
    (hd : ∑ i ∈ s, |a i - b i| ^ 3 ≤ D) :
    ‖(∏ i ∈ s, quadraticFactor (z * (a i : ℂ))) -
        ∏ i ∈ s, quadraticFactor (z * (b i : ℂ))‖ ≤
      ‖z‖ * D ^ (1 / 3 : ℝ) *
        Real.exp (10 * (‖z‖ * (Real.sqrt A + Real.sqrt B) + 1) ^ 3) := by
  let ρ := Real.sqrt A + Real.sqrt B
  have hρ : 0 ≤ ρ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hAB : A + B ≤ ρ ^ 2 := by
    dsimp [ρ]
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB,
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
  have hab (i : ι) (hi : i ∈ s) : |a i| + |b i| ≤ ρ := by
    have hai := (single_le_sum (fun j (_ : j ∈ s) => sq_nonneg (a j)) hi).trans ha
    have hbi := (single_le_sum (fun j (_ : j ∈ s) => sq_nonneg (b j)) hi).trans hb
    have hsa : |a i| ≤ Real.sqrt A := by
      nlinarith [sq_abs (a i), Real.sq_sqrt hA, Real.sqrt_nonneg A, abs_nonneg (a i)]
    have hsb : |b i| ≤ Real.sqrt B := by
      nlinarith [sq_abs (b i), Real.sq_sqrt hB, Real.sqrt_nonneg B, abs_nonneg (b i)]
    exact add_le_add hsa hsb
  let c := fun i => (9 / 2 : ℝ) * ‖z‖ ^ 2 * ((a i) ^ 2 + (b i) ^ 2)
  have hc (i : ι) : 0 ≤ c i := by dsimp [c]; positivity
  have hqa (i : ι) : ‖quadraticFactor (z * (a i : ℂ))‖ ≤ Real.exp (c i) := by
    apply (norm_quadraticFactor_le _).trans
    apply Real.exp_le_exp.mpr
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp [c]
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg (b i))]
  have hqb (i : ι) : ‖quadraticFactor (z * (b i : ℂ))‖ ≤ Real.exp (c i) := by
    apply (norm_quadraticFactor_le _).trans
    apply Real.exp_le_exp.mpr
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp [c]
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg (a i))]
  have ht := norm_prod_sub_prod_le_exp_sum s
    (fun i => quadraticFactor (z * (a i : ℂ))) (fun i => quadraticFactor (z * (b i : ℂ)))
    c (fun i _ => hc i) (fun i _ => hqa i) (fun i _ => hqb i)
  have hsumc : ∑ i ∈ s, c i ≤ (9 / 2 : ℝ) * ‖z‖ ^ 2 * ρ ^ 2 := by
    simp only [c, ← mul_sum, sum_add_distrib]
    apply mul_le_mul_of_nonneg_left ((add_le_add ha hb).trans hAB)
    positivity
  have hh := weighted_cube_holder s (fun i => |a i - b i|) (fun i => |a i| + |b i|)
    hD hρ (fun _ _ => abs_nonneg _) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    hd (sum_abs_add_cube_le s a b hA hB ha hb)
  have hdiff : (∑ i ∈ s, ‖quadraticFactor (z * (a i : ℂ)) - quadraticFactor (z * (b i : ℂ))‖) ≤
      (‖z‖ ^ 3 * Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2)) *
        (4 * ρ ^ 2 * D ^ (1 / 3 : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ s, ‖z‖ ^ 3 * |a i - b i| * (|a i| + |b i|) ^ 2 *
          Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2) :=
        sum_le_sum (fun i hi => norm_quadraticFactor_coeff_sub_le z (a i) (b i) (hab i hi))
      _ = (‖z‖ ^ 3 * Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2)) *
          ∑ i ∈ s, |a i - b i| * (|a i| + |b i|) ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  calc
    _ ≤ Real.exp (∑ i ∈ s, c i) *
        ∑ i ∈ s, ‖quadraticFactor (z * (a i : ℂ)) - quadraticFactor (z * (b i : ℂ))‖ := ht
    _ ≤ Real.exp ((9 / 2 : ℝ) * ‖z‖ ^ 2 * ρ ^ 2) *
        ((‖z‖ ^ 3 * Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2)) *
          (4 * ρ ^ 2 * D ^ (1 / 3 : ℝ))) := by
      exact mul_le_mul (Real.exp_le_exp.mpr hsumc) hdiff (sum_nonneg (fun _ _ => norm_nonneg _))
        (Real.exp_pos _).le
    _ = (‖z‖ * D ^ (1 / 3 : ℝ)) *
        (4 * (‖z‖ * ρ) ^ 2 * Real.exp (‖z‖ * ρ + 5 * (‖z‖ * ρ) ^ 2)) := by
      have he : Real.exp ((9 / 2 : ℝ) * ‖z‖ ^ 2 * ρ ^ 2) *
          Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2) =
            Real.exp (‖z‖ * ρ + 5 * (‖z‖ * ρ) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = (‖z‖ * D ^ (1 / 3 : ℝ)) * (4 * (‖z‖ * ρ) ^ 2) *
            (Real.exp ((9 / 2 : ℝ) * ‖z‖ ^ 2 * ρ ^ 2) *
              Real.exp (‖z‖ * ρ + ‖z‖ ^ 2 * ρ ^ 2 / 2)) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (four_sq_exp_le_exp_cube (by positivity)) (by positivity)

end OV
