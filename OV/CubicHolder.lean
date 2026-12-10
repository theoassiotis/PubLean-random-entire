module

public import OV.QuadraticVariation
public import Mathlib.Analysis.MeanInequalities

/-! # Finite cubic Hölder estimates for the quantitative product bound -/

@[expose] public section

open Finset

namespace OV

theorem sum_abs_cube_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (ha : ∑ i ∈ s, (a i) ^ 2 ≤ A) :
    ∑ i ∈ s, |a i| ^ 3 ≤ A * Real.sqrt A := by
  have hb (i : ι) (hi : i ∈ s) : |a i| ≤ Real.sqrt A := by
    have hs := (single_le_sum (fun j (_ : j ∈ s) => sq_nonneg (a j)) hi).trans ha
    nlinarith [sq_abs (a i), Real.sq_sqrt hA, Real.sqrt_nonneg A, abs_nonneg (a i)]
  calc
    _ ≤ ∑ i ∈ s, (a i) ^ 2 * Real.sqrt A := by
      apply sum_le_sum
      intro i hi
      have hh := mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg (a i))
      rw [pow_succ, sq_abs]
      exact hh
    _ = (∑ i ∈ s, (a i) ^ 2) * Real.sqrt A := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)

theorem sum_abs_add_cube_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ i ∈ s, (a i) ^ 2 ≤ A) (hb : ∑ i ∈ s, (b i) ^ 2 ≤ B) :
    ∑ i ∈ s, (|a i| + |b i|) ^ 3 ≤ 4 * (Real.sqrt A + Real.sqrt B) ^ 3 := by
  have hcube (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
  calc
    _ ≤ ∑ i ∈ s, 4 * (|a i| ^ 3 + |b i| ^ 3) :=
      sum_le_sum (fun i _ => hcube _ _ (abs_nonneg _) (abs_nonneg _))
    _ = 4 * ((∑ i ∈ s, |a i| ^ 3) + ∑ i ∈ s, |b i| ^ 3) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 4 * (A * Real.sqrt A + B * Real.sqrt B) := by
      gcongr
      · exact sum_abs_cube_le s a hA ha
      · exact sum_abs_cube_le s b hB hb
    _ ≤ _ := by
      nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sqrt_nonneg A, Real.sqrt_nonneg B,
        mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]

theorem weighted_cube_holder {ι : Type*} (s : Finset ι) (d u : ι → ℝ)
    {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hsd : ∑ i ∈ s, (d i) ^ 3 ≤ D) (hsu : ∑ i ∈ s, (u i) ^ 3 ≤ 4 * ρ ^ 3) :
    ∑ i ∈ s, d i * (u i) ^ 2 ≤ 4 * ρ ^ 2 * D ^ (1 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate 3 (3 / 2) := by
    constructor <;> norm_num
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hd
    (fun i (_ : i ∈ s) => sq_nonneg (u i))
  have he (i : ι) (hi : i ∈ s) : ((u i) ^ 2) ^ (3 / 2 : ℝ) = (u i) ^ 3 := by
    rw [← Real.rpow_natCast (u i) 2, ← Real.rpow_mul (hu i hi)]
    norm_num
  have hh' : ∑ i ∈ s, d i * (u i) ^ 2 ≤
      (∑ i ∈ s, (d i) ^ 3) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, (u i) ^ 3) ^ (2 / 3 : ℝ) := by
    have heq : (∑ i ∈ s, ((u i) ^ 2) ^ (3 / 2 : ℝ)) = ∑ i ∈ s, (u i) ^ 3 :=
      sum_congr rfl he
    rw [heq] at hh
    have hpow (i : ι) : (d i) ^ (3 : ℝ) = (d i) ^ (3 : ℕ) := Real.rpow_natCast _ _
    simp_rw [hpow] at hh
    norm_num only [Real.rpow_natCast, show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] at hh
    exact hh
  have h4 : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
    calc
      _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hrpow : (ρ ^ 3) ^ (2 / 3 : ℝ) = ρ ^ 2 := by
    rw [← Real.rpow_natCast ρ 3, ← Real.rpow_mul hρ]
    norm_num
  calc
    _ ≤ (∑ i ∈ s, (d i) ^ 3) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, (u i) ^ 3) ^ (2 / 3 : ℝ) := hh'
    _ ≤ D ^ (1 / 3 : ℝ) * (4 * ρ ^ 3) ^ (2 / 3 : ℝ) := by
      exact mul_le_mul
        (Real.rpow_le_rpow (sum_nonneg (fun i hi => pow_nonneg (hd i hi) _)) hsd (by norm_num))
        (Real.rpow_le_rpow (sum_nonneg (fun i hi => pow_nonneg (hu i hi) _)) hsu (by norm_num))
        (Real.rpow_nonneg (sum_nonneg (fun i hi => pow_nonneg (hu i hi) _)) _)
        (Real.rpow_nonneg hD _)
    _ = D ^ (1 / 3 : ℝ) * ((4 : ℝ) ^ (2 / 3 : ℝ) * ρ ^ 2) := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hρ _), hrpow]
    _ ≤ D ^ (1 / 3 : ℝ) * (4 * ρ ^ 2) := by gcongr
    _ = _ := by ring

end OV
