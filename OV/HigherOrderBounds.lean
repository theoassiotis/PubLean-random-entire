module

public import OV.HigherOrderDefinitions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.PSeries

@[expose] public section
set_option autoImplicit false

open Finset Filter Set
open scoped Topology

namespace OV.Higher

/-- A polynomial counterterm bound on any disk of radius at least one. -/
theorem norm_counterterm_le {r : ℕ} {w : ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hw : ‖w‖ ≤ R) : ‖counterterm r w‖ ≤ (r : ℝ) * R ^ r := by
  rw [counterterm_eq_sum]
  calc
    _ ≤ ∑ j ∈ range r, ‖w ^ (j + 1) / (j + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range r, R ^ r := by
      apply sum_le_sum
      intro j hj
      have hj' : j + 1 ≤ r := by have := mem_range.mp hj; omega
      have hd : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hn : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (j + 1)
      rw [norm_div, norm_pow, hn]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
      calc
        ‖w‖ ^ (j + 1) ≤ R ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg _) hw _
        _ ≤ R ^ r := pow_le_pow_right₀ hR hj'
        _ ≤ R ^ r * ((j : ℝ) + 1) := le_mul_of_one_le_right (by positivity) hd
    _ = _ := by simp

noncomputable def growthConstant (r : ℕ) : ℝ := ((r : ℝ) + 1) * 2 ^ r

theorem growthConstant_pos (r : ℕ) : 0 < growthConstant r := by unfold growthConstant; positivity

/-- The global order-r bound on the elementary genus-r factor. -/
theorem norm_factor_le {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    ‖factor r w‖ ≤ Real.exp (growthConstant r * ‖w‖ ^ r) := by
  by_cases hw : ‖w‖ ≤ 1 / 2
  · have hf := norm_factor_sub_one_le hr hw
    have ht : ‖w‖ ^ (r + 1) ≤ ‖w‖ ^ r := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    have hC : (2 : ℝ) ≤ growthConstant r := by
      have hpow : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      have hr' : (2 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ r+1)
      unfold growthConstant
      nlinarith
    calc
      _ ≤ ‖factor r w - 1‖ + 1 := by simpa using norm_le_norm_sub_add (factor r w) 1
      _ ≤ 2 * ‖w‖ ^ r + 1 := by linarith
      _ ≤ Real.exp (2 * ‖w‖ ^ r) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (by positivity))
  · let R := max 1 ‖w‖
    have hR : 1 ≤ R := le_max_left _ _
    have hwR : ‖w‖ ≤ R := le_max_right _ _
    have hpow : R ≤ R ^ r := by
      calc
        R = R ^ 1 := (pow_one R).symm
        _ ≤ _ := pow_le_pow_right₀ hR hr
    have hR2 : R ≤ 2 * ‖w‖ := max_le (by linarith) (by nlinarith [norm_nonneg w])
    calc
      _ = ‖1 - w‖ * ‖Complex.exp (counterterm r w)‖ := norm_mul _ _
      _ ≤ (1 + ‖w‖) * Real.exp ((r : ℝ) * R ^ r) := by
        apply mul_le_mul
        · simpa using norm_sub_le (1 : ℂ) w
        · exact (Complex.norm_exp_le_exp_norm _).trans
            (Real.exp_le_exp.mpr (norm_counterterm_le hR hwR))
        · exact norm_nonneg _
        · positivity
      _ ≤ Real.exp (R ^ r) * Real.exp ((r : ℝ) * R ^ r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by linarith [Real.add_one_le_exp ‖w‖] : 1 + ‖w‖ ≤ Real.exp ‖w‖).trans
          (Real.exp_le_exp.mpr (hwR.trans hpow))
      _ = Real.exp (((r : ℝ) + 1) * R ^ r) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        unfold growthConstant
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR2 r) (by positivity)

/-- Ordered r-mass controls every rank, including repeated coordinates. -/
theorem rank_pow_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hao : Antitone a)
    (hs : Summable (fun i => (a i)^r)) (i : ℕ) :
    ((i : ℝ) + 1) * (a i)^r ≤ ∑' j, (a j)^r := by
  calc
    _ = ∑ _j ∈ range (i+1), (a i)^r := by simp
    _ ≤ ∑ j ∈ range (i+1), (a j)^r := by
      apply sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ (ha i) (hao (by have := mem_range.mp hj; omega)) _
    _ ≤ _ := hs.sum_le_tsum _ (fun j _ => pow_nonneg (ha j) _)

theorem rank_majorant {r : ℕ} (hr : 0 < r) {a C : ℝ} (hC : 0 ≤ C) (i : ℕ)
    (ha : ((i : ℝ) + 1) * |a| ^ r ≤ C) :
    |a| ^ (r+1) ≤ C ^ ((r+1 : ℕ) / (r : ℝ)) /
      ((i : ℝ) + 1) ^ ((r+1 : ℕ) / (r : ℝ)) := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : (|a| ^ r) ^ ((r+1 : ℕ) / (r : ℝ)) = |a| ^ (r+1) := by
    rw [← Real.rpow_natCast |a| r, ← Real.rpow_mul (abs_nonneg a)]
    rw [← Real.rpow_natCast |a| (r + 1)]
    field_simp [hr']
  have hdiv : |a|^r ≤ C / ((i : ℝ)+1) := by
    apply (le_div_iff₀ hi).mpr
    simpa only [mul_comm] using ha
  have h := Real.rpow_le_rpow (pow_nonneg (abs_nonneg a) r) hdiv
    (by positivity : (0 : ℝ) ≤ (r+1 : ℕ) / (r : ℝ))
  rw [he, Real.div_rpow hC hi.le] at h
  exact h

end OV.Higher
