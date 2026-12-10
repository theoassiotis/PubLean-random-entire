module

public import OV.HigherOrderVariation
public import Mathlib.Analysis.Normed.Ring.InfiniteProd

@[expose] public section
set_option autoImplicit false

open Filter Finset Set Metric
open scoped Topology

namespace OV.Higher

theorem abs_le_mass_add_one {r : ℕ} (hr : 1 ≤ r) {a C : ℝ}
    (hC : 0 ≤ C) (ha : |a|^r ≤ C) : |a| ≤ C+1 := by
  by_cases h : |a| ≤ 1
  · linarith
  · have he : |a| ≤ |a|^r := by
      calc
        |a| = |a|^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hr
    linarith

/-- One summable disk majorant for every rank-bounded coefficient family.
The order-(r+1) derivative estimate avoids a separate exceptional finite head. -/
theorem factor_majorant {r : ℕ} (hr : 1 ≤ r) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧
      ∀ (i : ℕ) (a : ℝ) (z : ℂ), ((i : ℝ)+1)*|a|^r ≤ C → ‖z‖ ≤ R →
        ‖factor r (z * (a : ℂ)) - 1‖ ≤ u i := by
  let q : ℝ := ((r : ℝ)+1)/(r : ℝ)
  let B := R * (C+1)
  let D := R^(r+1) * Real.exp ((r : ℝ)*(max 1 B)^r) * C^q
  let u (i : ℕ) := D / ((i : ℝ)+1)^q
  have hr0 : 0 < r := by omega
  have hq : 1 < q := by
    apply (lt_div_iff₀ (by exact_mod_cast hr0 : (0 : ℝ)<r)).mpr
    linarith
  have hs : Summable u := by
    have h := ((Real.summable_one_div_nat_add_rpow 1 q).mpr hq).mul_left D
    have he (i : ℕ) : |(i : ℝ)+1| = (i : ℝ)+1 := abs_of_nonneg (by positivity)
    simpa only [u, he, mul_one_div] using h
  refine ⟨u, hs, fun i => by dsimp [u, D]; positivity, ?_⟩
  intro i a z ha hz
  have hpow : |a|^r ≤ C := by
    have hh : |a|^r ≤ ((i : ℝ)+1)*|a|^r :=
      le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    exact hh.trans ha
  have habs := abs_le_mass_add_one hr hC hpow
  have hw : ‖z * (a : ℂ)‖ ≤ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hz habs (abs_nonneg _) hR
  have hmaj : |a|^(r+1) ≤ C^q / ((i : ℝ)+1)^q := by
    simpa only [q, Nat.cast_add, Nat.cast_one] using rank_majorant hr0 hC i ha
  calc
    _ ≤ ‖z * (a : ℂ)‖^(r+1) * Real.exp ((r : ℝ)*(max 1 B)^r) :=
      factor_sub_one_le_disk r (by dsimp [B]; positivity) hw
    _ = ‖z‖^(r+1) * |a|^(r+1) * Real.exp ((r : ℝ)*(max 1 B)^r) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    _ ≤ R^(r+1) * (C^q / ((i : ℝ)+1)^q) * Real.exp ((r : ℝ)*(max 1 B)^r) := by
      gcongr
    _ = u i := by dsimp [u, D]; ring

theorem product_hasProdUniformlyOn {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i : ℕ, ((i : ℝ)+1)*|a i|^r ≤ C)
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z => factor r (z * (a i : ℂ))) (product r a) K := by
  obtain ⟨R, hbound⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let S := max R 0
  obtain ⟨u, hu, hu0, hmajor⟩ := factor_majorant hr hC (le_max_right R 0)
  have hdev : ∀ᶠ i in atTop, ∀ z ∈ K,
      ‖factor r (z * (a i : ℂ))-1‖ ≤ u i := by
    exact Eventually.of_forall fun i z hz => hmajor i (a i) z (ha i)
      ((show ‖z‖ ≤ R by simpa using hbound hz).trans (le_max_left _ _))
  have hcts : ∀ i, ContinuousOn (fun z : ℂ => factor r (z*(a i : ℂ))-1) K := by
    intro i
    exact (((factor_entire r).continuous.comp (continuous_id.mul continuous_const)).sub
      continuous_const).continuousOn
  have h := hu.hasProdUniformlyOn_nat_one_add hK hdev hcts
  convert! h using 1 <;> simp only [add_sub_cancel]
  rfl

theorem product_hasProdLocallyUniformlyOn {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i : ℕ, ((i : ℝ)+1)*|a i|^r ≤ C) :
    HasProdLocallyUniformlyOn (fun i z => factor r (z*(a i : ℂ)))
      (product r a) univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  exact product_hasProdUniformlyOn hr hC ha hK

theorem product_entire {r : ℕ} (hr : 1 ≤ r) {a : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i : ℕ, ((i : ℝ)+1)*|a i|^r ≤ C) :
    Differentiable ℂ (product r a) := by
  rw [← differentiableOn_univ]
  have ht := (product_hasProdLocallyUniformlyOn hr hC ha).tendstoLocallyUniformlyOn_finsetRange
  apply ht.differentiableOn _ isOpen_univ
  apply Eventually.of_forall
  intro n
  apply Differentiable.differentiableOn
  unfold factor counterterm Complex.logTaylor
  fun_prop

namespace Parameters
variable {r : ℕ} {hr : 2 ≤ r}

theorem pos_rank_le (ω : Parameters r hr) (i : ℕ) :
    ((i : ℝ)+1) * |ω.pos i|^r ≤ ω.mass := by
  rw [abs_of_nonneg (ω.pos_nonneg i)]
  have h := rank_pow_le ω.pos_nonneg ω.pos_ordered ω.pos_summable i
  have hn : 0 ≤ ∑' j, (ω.neg j)^r := tsum_nonneg fun j => pow_nonneg (ω.neg_nonneg j) r
  exact h.trans (by have := ω.mass_le; dsimp [mass]; linarith)

theorem neg_rank_le (ω : Parameters r hr) (i : ℕ) :
    ((i : ℝ)+1) * |ω.neg i|^r ≤ ω.mass := by
  rw [abs_of_nonneg (ω.neg_nonneg i)]
  have h := rank_pow_le ω.neg_nonneg ω.neg_ordered ω.neg_summable i
  have hp : 0 ≤ ∑' j, (ω.pos j)^r := tsum_nonneg fun j => pow_nonneg (ω.pos_nonneg j) r
  exact h.trans (by have := ω.mass_le; dsimp [mass]; linarith)

end Parameters

theorem E_entire {r : ℕ} {hr : 2 ≤ r} (ω : Parameters r hr) : Differentiable ℂ (E ω) := by
  have hp := product_entire (by omega : 1 ≤ r) ω.mass_nonneg ω.pos_rank_le
  have hn : Differentiable ℂ (product r (fun i => -ω.neg i)) := product_entire (by omega : 1 ≤ r) ω.mass_nonneg
    (fun i => by simpa only [abs_neg] using ω.neg_rank_le i)
  have he : Differentiable ℂ (prefactor ω) := by unfold prefactor; fun_prop
  exact (he.mul hp).mul hn

end OV.Higher
