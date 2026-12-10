module

public import OV.FiniteProductVariation

/-! # Quantitative variation of the infinite products -/

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

theorem summable_abs_sub_cube {ι : Type*} {a b : ι → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (hb : Summable (fun i => (b i) ^ 2)) :
    Summable (fun i => |a i - b i| ^ 3) := by
  have hA : 0 ≤ ∑' i, (a i) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ ∑' i, (b i) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  apply summable_of_sum_le (fun i => pow_nonneg (abs_nonneg (a i - b i)) 3)
    (c := 4 * (Real.sqrt (∑' i, (a i) ^ 2) + Real.sqrt (∑' i, (b i) ^ 2)) ^ 3)
  intro s
  calc
    _ ≤ ∑ i ∈ s, (|a i| + |b i|) ^ 3 := by
      apply sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub (a i) (b i)) 3
    _ ≤ _ := sum_abs_add_cube_le s a b hA hB
      (ha.sum_le_tsum s (fun _ _ => sq_nonneg _)) (hb.sum_le_tsum s (fun _ _ => sq_nonneg _))

theorem quadraticProduct_hasProd {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    HasProd (fun i => quadraticFactor (z * (a i : ℂ))) (quadraticProduct a z) := by
  have hs : HasSum (fun i => ((a i) ^ 2 : ℂ)) (↑(∑' i, (a i) ^ 2) : ℂ) :=
    by simpa only [Complex.ofReal_pow] using Complex.hasSum_ofReal.mpr ha.hasSum
  have he := (hs.mul_left (z ^ 2 / 2)).cexp
  have hc := (canonicalProduct_hasProdLocallyUniformlyOn ha).hasProd (Set.mem_univ z)
  rw [quadraticProduct_eq_canonicalProduct ha]
  convert hc.mul he using 1
  funext i
  simp only [factor, quadraticFactor, Function.comp_apply]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

noncomputable def quadraticPart (ω : Parameters) (z : ℂ) : ℂ :=
  quadraticProduct ω.pos z * quadraticProduct (fun i => -ω.neg i) z

noncomputable def cubicDistanceCube (ω ν : Parameters) : ℝ :=
  ∑' i, (|ω.pos i - ν.pos i| ^ 3 + |ω.neg i - ν.neg i| ^ 3)

theorem cubicDistanceCube_nonneg (ω ν : Parameters) : 0 ≤ cubicDistanceCube ω ν := by
  unfold cubicDistanceCube
  exact tsum_nonneg (fun _ => by positivity)

theorem cubicDistanceCube_eq (ω ν : Parameters) :
    cubicDistanceCube ω ν = (∑' i, |ω.pos i - ν.pos i| ^ 3) + ∑' i, |ω.neg i - ν.neg i| ^ 3 :=
  (summable_abs_sub_cube ω.pos_sq_summable ν.pos_sq_summable).tsum_add
    (summable_abs_sub_cube ω.neg_sq_summable ν.neg_sq_summable)

theorem quadraticPart_diff_le (ω ν : Parameters) (z : ℂ) :
    ‖quadraticPart ω z - quadraticPart ν z‖ ≤
      ‖z‖ * (cubicDistanceCube ω ν) ^ (1 / 3 : ℝ) *
        Real.exp (10 * (‖z‖ * (Real.sqrt ω.delta + Real.sqrt ν.delta) + 1) ^ 3) := by
  classical
  let a : ℕ ⊕ ℕ → ℝ := Sum.elim ω.pos (fun i => -ω.neg i)
  let b : ℕ ⊕ ℕ → ℝ := Sum.elim ν.pos (fun i => -ν.neg i)
  let s (N : ℕ) := (range N).disjSum (range N)
  have hnω : Summable (fun i => (-ω.neg i) ^ 2) := by simpa using ω.neg_sq_summable
  have hnν : Summable (fun i => (-ν.neg i) ^ 2) := by simpa using ν.neg_sq_summable
  have hω := ((quadraticProduct_hasProd ω.pos_sq_summable z).tendsto_prod_nat).mul
    ((quadraticProduct_hasProd hnω z).tendsto_prod_nat)
  have hν := ((quadraticProduct_hasProd ν.pos_sq_summable z).tendsto_prod_nat).mul
    ((quadraticProduct_hasProd hnν z).tendsto_prod_nat)
  have hlim : Tendsto (fun N => ‖(∏ i ∈ s N, quadraticFactor (z * (a i : ℂ))) -
      ∏ i ∈ s N, quadraticFactor (z * (b i : ℂ))‖) atTop
        (𝓝 ‖quadraticPart ω z - quadraticPart ν z‖) := by
    simpa only [s, prod_disjSum, a, b, Sum.elim_inl, Sum.elim_inr, quadraticPart] using (hω.sub hν).norm
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro N
  apply finite_quadraticProduct_diff_le (s N) a b z ω.delta_nonneg ν.delta_nonneg
    (cubicDistanceCube_nonneg ω ν)
  · simp only [s, sum_disjSum, a, Sum.elim_inl, Sum.elim_inr, neg_sq]
    exact (add_le_add
      (ω.pos_sq_summable.sum_le_tsum _ (fun _ _ => sq_nonneg _))
      (ω.neg_sq_summable.sum_le_tsum _ (fun _ _ => sq_nonneg _))).trans ω.square_sum_le
  · simp only [s, sum_disjSum, b, Sum.elim_inl, Sum.elim_inr, neg_sq]
    exact (add_le_add
      (ν.pos_sq_summable.sum_le_tsum _ (fun _ _ => sq_nonneg _))
      (ν.neg_sq_summable.sum_le_tsum _ (fun _ _ => sq_nonneg _))).trans ν.square_sum_le
  · simp only [s, sum_disjSum, a, b, Sum.elim_inl, Sum.elim_inr, neg_sub_neg, abs_sub_comm]
    rw [cubicDistanceCube_eq]
    exact add_le_add
      ((summable_abs_sub_cube ω.pos_sq_summable ν.pos_sq_summable).sum_le_tsum _
        (fun _ _ => by positivity))
      ((summable_abs_sub_cube ω.neg_sq_summable ν.neg_sq_summable).sum_le_tsum _
        (fun _ _ => by positivity))

end OV
