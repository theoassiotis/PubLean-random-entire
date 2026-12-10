module
public import OV.HigherOrderContinuity
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Finset Set
open scoped Topology
namespace OV.Higher

theorem rank_lp_summable {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i : ℕ, ((i : ℝ)+1)*|a i|^r ≤ C) : Summable (fun i => |a i|^(r+1)) := by
  let q : ℝ := ((r : ℝ)+1)/(r : ℝ)
  have hq : 1 < q := by
    apply (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < r) : (0 : ℝ)<r)).mpr
    linarith
  have hu := ((Real.summable_one_div_nat_add_rpow 1 q).mpr hq).mul_left (C^q)
  apply hu.of_nonneg_of_le (fun i => by positivity)
  intro i
  have he : |(i : ℝ)+1| = (i : ℝ)+1 := abs_of_nonneg (by positivity)
  simpa only [q, he, mul_one_div, Nat.cast_add, Nat.cast_one] using
    rank_majorant (by omega : 0 < r) hC i (ha i)

theorem summable_pos_difference {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) :
    Summable (fun i => |ω.pos i-ν.pos i|^(r+1)) := by
  apply rank_lp_summable (by omega : 1 ≤ r) (add_nonneg ω.mass_nonneg ν.mass_nonneg)
  intro i
  apply rank_difference_le (ω.pos_nonneg i) (ν.pos_nonneg i)
  · have hh := ω.pos_rank_le i
    rw [abs_of_nonneg (ω.pos_nonneg i)] at hh
    linarith [ν.mass_nonneg]
  · have hh := ν.pos_rank_le i
    rw [abs_of_nonneg (ν.pos_nonneg i)] at hh
    linarith [ω.mass_nonneg]

theorem summable_neg_difference {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) :
    Summable (fun i => |ω.neg i-ν.neg i|^(r+1)) := by
  apply rank_lp_summable (by omega : 1 ≤ r) (add_nonneg ω.mass_nonneg ν.mass_nonneg)
  intro i
  apply rank_difference_le (ω.neg_nonneg i) (ν.neg_nonneg i)
  · have hh := ω.neg_rank_le i
    rw [abs_of_nonneg (ω.neg_nonneg i)] at hh
    linarith [ν.mass_nonneg]
  · have hh := ν.neg_rank_le i
    rw [abs_of_nonneg (ν.neg_nonneg i)] at hh
    linarith [ω.mass_nonneg]

noncomputable def distancePower {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) : ℝ :=
  (∑' i, |ω.pos i-ν.pos i|^(r+1)) + ∑' i, |ω.neg i-ν.neg i|^(r+1)
noncomputable def distance {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) : ℝ :=
  (distancePower ω ν)^((r+1 : ℕ)⁻¹ : ℝ)

theorem distancePower_nonneg {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) :
    0 ≤ distancePower ω ν := by unfold distancePower; positivity

theorem coordinate_le_distance {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) (i : ℕ) :
    |ω.pos i-ν.pos i| ≤ distance ω ν ∧ |ω.neg i-ν.neg i| ≤ distance ω ν := by
  have hp : |ω.pos i-ν.pos i|^(r+1) ≤ distancePower ω ν := by
    exact ((summable_pos_difference ω ν).le_tsum i (fun _ _ => by positivity)).trans
      (le_add_of_nonneg_right (tsum_nonneg fun i => by positivity))
  have hn : |ω.neg i-ν.neg i|^(r+1) ≤ distancePower ω ν := by
    exact ((summable_neg_difference ω ν).le_tsum i (fun _ _ => by positivity)).trans
      (le_add_of_nonneg_left (tsum_nonneg fun i => by positivity))
  constructor
  · have hh := Real.rpow_le_rpow (by positivity : 0 ≤ |ω.pos i-ν.pos i|^(r+1)) hp
      (by positivity : 0 ≤ ((r+1 : ℕ)⁻¹ : ℝ))
    simpa only [distance, Real.pow_rpow_inv_natCast (abs_nonneg _) (by omega : r+1 ≠ 0)] using hh
  · have hh := Real.rpow_le_rpow (by positivity : 0 ≤ |ω.neg i-ν.neg i|^(r+1)) hn
      (by positivity : 0 ≤ ((r+1 : ℕ)⁻¹ : ℝ))
    simpa only [distance, Real.pow_rpow_inv_natCast (abs_nonneg _) (by omega : r+1 ≠ 0)] using hh

theorem distance_tendsto_zero {r : ℕ} {hr : 2 ≤ r} {ω : ℕ → Parameters r hr}
    {ν : Parameters r hr} (h : Tendsto ω atTop (𝓝 ν)) :
    Tendsto (fun n => distance (ω n) ν) atTop (𝓝 0) := by
  have hh := (lemma_5_3 h).1.add (lemma_5_3 h).2
  have hp : 0 < ((r+1 : ℕ)⁻¹ : ℝ) := by positivity
  simpa only [distance, distancePower, add_zero, Real.zero_rpow hp.ne'] using
    hh.rpow_const (Or.inr hp.le)
end OV.Higher
