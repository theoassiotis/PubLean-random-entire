module
public import OV.HigherOrderContinuity
public import OV.QuadraticVariation
public import OV.HigherOrderDistance
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Finset Set
open scoped Topology
namespace OV.Higher

/-- A finite-product bound uniform in the number of factors. -/
theorem finite_product_bound {ι : Type*} {r : ℕ} (hr : 1 ≤ r) (a : ι → ℝ) (s : Finset ι) (z : ℂ) :
    ‖∏ i ∈ s, factor r (z*(a i : ℂ))‖ ≤
      Real.exp (growthConstant r * ‖z‖^r * ∑ i ∈ s, |a i|^r) := by
  have h := OV.norm_prod_le_exp_sum (s) (fun i => factor r (z*(a i : ℂ)))
    (fun i => growthConstant r * ‖z‖^r * |a i|^r) (fun i _ => by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_assoc] using
        norm_factor_le hr (z*(a i : ℂ)))
  simpa only [← mul_sum] using h

/-- A quantitative estimate needing only finite r-mass and a common
coordinate-distance bound. All constants are explicit and independent of n. -/
theorem finite_product_difference {ι : Type*} {r : ℕ} (hr : 1 ≤ r) (a b : ι → ℝ)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : Summable (fun i => |a i|^r)) (hb : Summable (fun i => |b i|^r))
    (haA : ∑' i, |a i|^r ≤ A) (hbB : ∑' i, |b i|^r ≤ B)
    (hd : ∀ i, |a i-b i| ≤ D) (s : Finset ι) (z : ℂ) :
    ‖(∏ i ∈ s, factor r (z*(a i : ℂ))) -
      ∏ i ∈ s, factor r (z*(b i : ℂ))‖ ≤
      Real.exp (growthConstant r * ‖z‖^r * (A+B)) *
        (‖z‖^(r+1) * D * (A+B) *
          Real.exp ((r : ℝ)*(max 1 (‖z‖*(A+B+2)))^r)) := by
  have hCr : 0 ≤ growthConstant r := (growthConstant_pos r).le
  let c (i : ι) := growthConstant r * ‖z‖^r * (|a i|^r+|b i|^r)
  have hc0 (i : ι) : 0 ≤ c i := by dsimp [c]; positivity
  have hfa (i : ι) : ‖factor r (z*(a i : ℂ))‖ ≤ Real.exp (c i) := by
    apply (norm_factor_le hr _).trans
    apply Real.exp_le_exp.mpr
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    dsimp [c]
    nlinarith [mul_nonneg (le_of_lt (growthConstant_pos r)) (pow_nonneg (norm_nonneg z) r),
      pow_nonneg (abs_nonneg (b i)) r]
  have hfb (i : ι) : ‖factor r (z*(b i : ℂ))‖ ≤ Real.exp (c i) := by
    apply (norm_factor_le hr _).trans
    apply Real.exp_le_exp.mpr
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    dsimp [c]
    nlinarith [mul_nonneg (le_of_lt (growthConstant_pos r)) (pow_nonneg (norm_nonneg z) r),
      pow_nonneg (abs_nonneg (a i)) r]
  have hmass : ∑ i ∈ s, (|a i|^r+|b i|^r) ≤ A+B := by
    rw [sum_add_distrib]
    exact add_le_add ((ha.sum_le_tsum _ (fun _ _ => by positivity)).trans haA)
      ((hb.sum_le_tsum _ (fun _ _ => by positivity)).trans hbB)
  have hcs : ∑ i ∈ s, c i ≤ growthConstant r * ‖z‖^r*(A+B) := by
    simp only [c, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hmass (by positivity)
  have hdif (i : ι) :
      ‖factor r (z*(a i : ℂ))-factor r (z*(b i : ℂ))‖ ≤
        ‖z‖^(r+1)*D*(|a i|^r+|b i|^r)*
          Real.exp ((r : ℝ)*(max 1 (‖z‖*(A+B+2)))^r) := by
    have ha' := abs_le_mass_add_one hr hA ((ha.le_tsum i (fun j _ => by positivity)).trans haA)
    have hb' := abs_le_mass_add_one hr hB ((hb.le_tsum i (fun j _ => by positivity)).trans hbB)
    apply (factor_coeff_sub_le r z (a i) (b i) (M := A+B+2) (max_le (by linarith) (by linarith))).trans
    gcongr
    exact hd i
  have hds : (∑ i ∈ s, ‖factor r (z*(a i : ℂ))-factor r (z*(b i : ℂ))‖) ≤
      ‖z‖^(r+1)*D*(A+B)*Real.exp ((r : ℝ)*(max 1 (‖z‖*(A+B+2)))^r) := by
    calc
      _ ≤ ∑ i ∈ s, ‖z‖^(r+1)*D*(|a i|^r+|b i|^r)*
          Real.exp ((r : ℝ)*(max 1 (‖z‖*(A+B+2)))^r) := sum_le_sum fun i _ => hdif i
      _ = ‖z‖^(r+1)*D*(∑ i ∈ s, (|a i|^r+|b i|^r))*
          Real.exp ((r : ℝ)*(max 1 (‖z‖*(A+B+2)))^r) := by simp only [sum_mul, mul_sum]
      _ ≤ _ := by gcongr
  exact (OV.norm_prod_sub_prod_le_exp_sum (s) _ _ c (fun i _ => hc0 i)
    (fun i _ => hfa i) (fun i _ => hfb i)).trans
      (mul_le_mul (Real.exp_le_exp.mpr hcs) hds (by positivity) (by positivity))

noncomputable def productPart {r : ℕ} {hr : 2 ≤ r} (ω : Parameters r hr) (z : ℂ) : ℂ :=
  product r ω.pos z * product r (fun i => -ω.neg i) z

theorem productPart_tendsto {r : ℕ} {hr : 2 ≤ r} (ω : Parameters r hr) (z : ℂ) :
    Tendsto (fun N => (∏ i ∈ range N, factor r (z*(ω.pos i : ℂ))) *
      ∏ i ∈ range N, factor r (z*((-ω.neg i : ℝ) : ℂ))) atTop (𝓝 (productPart ω z)) :=
  (((product_hasProdLocallyUniformlyOn (by omega : 1 ≤ r) ω.mass_nonneg ω.pos_rank_le).hasProd
    (mem_univ z)).tendsto_prod_nat).mul
      (((product_hasProdLocallyUniformlyOn (by omega : 1 ≤ r) ω.mass_nonneg
        (a := fun i => -ω.neg i) (fun i => by simpa only [abs_neg] using ω.neg_rank_le i)).hasProd
          (mem_univ z)).tendsto_prod_nat)

theorem productPart_bound {r : ℕ} {hr : 2 ≤ r} (ω : Parameters r hr) (z : ℂ) :
    ‖productPart ω z‖ ≤ Real.exp (growthConstant r*‖z‖^r*ω.mass) := by
  classical
  have hCr := (growthConstant_pos r).le
  apply le_of_tendsto (productPart_tendsto ω z).norm
  apply Eventually.of_forall
  intro N
  let a : ℕ ⊕ ℕ → ℝ := Sum.elim ω.pos (fun i => -ω.neg i)
  let s := (range N).disjSum (range N)
  have he : (∏ i ∈ range N, factor r (z*(ω.pos i : ℂ))) *
      (∏ i ∈ range N, factor r (z*((-ω.neg i : ℝ) : ℂ))) =
      ∏ i ∈ s, factor r (z*(a i : ℂ)) := by simp only [s, a, prod_disjSum, Sum.elim_inl, Sum.elim_inr]
  rw [he]
  apply (finite_product_bound (by omega : 1 ≤ r) a s z).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [s, a, sum_disjSum, Sum.elim_inl, Sum.elim_inr, abs_neg,
    abs_of_nonneg (ω.pos_nonneg _), abs_of_nonneg (ω.neg_nonneg _)]
  exact (add_le_add (ω.pos_summable.sum_le_tsum _ (fun i _ => pow_nonneg (ω.pos_nonneg i) r))
    (ω.neg_summable.sum_le_tsum _ (fun i _ => pow_nonneg (ω.neg_nonneg i) r))).trans ω.mass_le

theorem productPart_difference {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) (z : ℂ) :
    ‖productPart ω z-productPart ν z‖ ≤
      Real.exp (growthConstant r*‖z‖^r*(ω.mass+ν.mass)) *
        (‖z‖^(r+1)*distance ω ν*(ω.mass+ν.mass)*
          Real.exp ((r : ℝ)*(max 1 (‖z‖*(ω.mass+ν.mass+2)))^r)) := by
  classical
  let a : ℕ ⊕ ℕ → ℝ := Sum.elim ω.pos (fun i => -ω.neg i)
  let b : ℕ ⊕ ℕ → ℝ := Sum.elim ν.pos (fun i => -ν.neg i)
  let s (N : ℕ) := (range N).disjSum (range N)
  have hlim : Tendsto (fun N => ‖(∏ i ∈ s N, factor r (z*(a i : ℂ)))-
      ∏ i ∈ s N, factor r (z*(b i : ℂ))‖) atTop (𝓝 ‖productPart ω z-productPart ν z‖) := by
    simpa only [s, a, b, prod_disjSum, Sum.elim_inl, Sum.elim_inr] using
      ((productPart_tendsto ω z).sub (productPart_tendsto ν z)).norm
  have hmass (p : Parameters r hr) :
      Summable (fun i : ℕ ⊕ ℕ => |Sum.elim p.pos (fun j => -p.neg j) i|^r) ∧
      (∑' i : ℕ ⊕ ℕ, |Sum.elim p.pos (fun j => -p.neg j) i|^r) ≤ p.mass := by
    have hp : Summable (fun i => |p.pos i|^r) := by
      simpa only [abs_of_nonneg (p.pos_nonneg _)] using p.pos_summable
    have hn : Summable (fun i => |-p.neg i|^r) := by
      simpa only [abs_neg, abs_of_nonneg (p.neg_nonneg _)] using p.neg_summable
    have hs : Summable (fun i : ℕ ⊕ ℕ => |Sum.elim p.pos (fun j => -p.neg j) i|^r) :=
      Summable.sum _ hp hn
    refine ⟨hs, ?_⟩
    rw [Summable.tsum_sum
      (f := fun i : ℕ ⊕ ℕ => |Sum.elim p.pos (fun j => -p.neg j) i| ^ r) hp hn]
    simpa only [Sum.elim_inl, Sum.elim_inr, abs_neg,
      abs_of_nonneg (p.pos_nonneg _), abs_of_nonneg (p.neg_nonneg _), Parameters.mass] using p.mass_le
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro N
  apply finite_product_difference (by omega : 1 ≤ r) a b ω.mass_nonneg ν.mass_nonneg
    (Real.rpow_nonneg (distancePower_nonneg ω ν) _) (hmass ω).1 (hmass ν).1 (hmass ω).2 (hmass ν).2
  intro i
  cases i with
  | inl i => exact (coordinate_le_distance ω ν i).1
  | inr i => simpa only [a, b, Sum.elim_inr, neg_sub_neg, abs_sub_comm, distance] using
      (coordinate_le_distance ω ν i).2

end OV.Higher
