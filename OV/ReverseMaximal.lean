module

public import OV.ReverseL2
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Maximal inequality for decreasing conditional expectations -/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace OV.Reverse

def reversedFiltration {Ω : Type*} {m0 : MeasurableSpace Ω}
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0) (N : ℕ) : Filtration ℕ m0 where
  seq n := m (N - n)
  mono' := fun _ _ hij => hm (Nat.sub_le_sub_left hij N)
  le' n := hle (N - n)

/-- Doob's inequality on a finite chain read in reverse order. -/
theorem maximal_finite {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    (h : Ω → ℝ) (ε : ℝ≥0) (N : ℕ) :
    (ε : ℝ≥0∞) * μ {ω | ∃ k ≤ N, (ε : ℝ) ≤ |μ[h | m k] ω|} ≤
      ENNReal.ofReal (∫ ω, |h ω| ∂μ) := by
  let ℱ := reversedFiltration m hm hle N
  let F : ℕ → Ω → ℝ := fun n => μ[h | ℱ n]
  have hf : Martingale F ℱ μ := martingale_condExp h ℱ μ
  have hs := hf.submartingale.sup hf.neg.submartingale
  have hn : 0 ≤ F ⊔ -F := by
    intro n ω
    change 0 ≤ max (F n ω) (-F n ω)
    rw [← abs_eq_max_neg]
    exact abs_nonneg _
  have hi := maximal_ineq hs hn (ε := ε) N
  have he : {ω | (ε : ℝ) ≤ (range (N + 1)).sup' nonempty_range_add_one
      (fun k => (F ⊔ -F) k ω)} = {ω | ∃ k ≤ N, (ε : ℝ) ≤ |μ[h | m k] ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range,
      Pi.sup_apply, Pi.neg_apply, ← abs_eq_max_neg]
    constructor
    · rintro ⟨j, hj, ht⟩
      exact ⟨N - j, Nat.sub_le _ _, ht⟩
    · rintro ⟨k, hk, ht⟩
      refine ⟨N - k, by omega, ?_⟩
      simpa only [F, ℱ, reversedFiltration, Nat.sub_sub_self hk] using ht
  rw [he] at hi
  have ht : (fun ω => (F ⊔ -F) N ω) = fun ω => |μ[h | m 0] ω| := by
    funext ω
    simp [F, ℱ, reversedFiltration, ← abs_eq_max_neg]
  rw [ht] at hi
  refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (setIntegral_le_integral integrable_condExp.abs (Eventually.of_forall (fun _ => abs_nonneg _))).trans
    (integral_abs_condExp_le h)

/-- The maximal inequality is uniform over the whole decreasing chain. -/
theorem maximal_condExp {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    (h : Ω → ℝ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ k, (ε : ℝ) ≤ |μ[h | m k] ω|} ≤
      ENNReal.ofReal (∫ ω, |h ω| ∂μ) := by
  let A : ℕ → Set Ω := fun N => {ω | ∃ k ≤ N, (ε : ℝ) ≤ |μ[h | m k] ω|}
  have hA : Monotone A := by
    intro n l hnl ω
    rintro ⟨k, hk, ht⟩
    exact ⟨k, hk.trans hnl, ht⟩
  have he : {ω | ∃ k, (ε : ℝ) ≤ |μ[h | m k] ω|} = ⋃ N, A N := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  rw [he, hA.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le (fun N => maximal_finite μ m hm hle h ε N)

end OV.Reverse
