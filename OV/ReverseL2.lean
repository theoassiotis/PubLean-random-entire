module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Decreasing conditional expectations in L2 -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace OV.Reverse

theorem projection_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ n, (V n).HasOrthogonalProjection] (hV : Antitone V)
    (x : H) {n m : ℕ} (hnm : n ≤ m) :
    ‖(V n).starProjection x - (V m).starProjection x‖ ^ 2 =
      ‖(V n).starProjection x‖ ^ 2 - ‖(V m).starProjection x‖ ^ 2 := by
  have hmem := hV hnm ((V m).starProjection_apply_mem x)
  have hinner : inner ℝ ((V n).starProjection x) ((V m).starProjection x) =
      ‖(V m).starProjection x‖ ^ 2 := by
    rw [Submodule.inner_starProjection_left_eq_right,
      (V n).starProjection_eq_self_iff.mpr hmem]
    have ho := (V m).starProjection_inner_eq_zero x ((V m).starProjection x)
      ((V m).starProjection_apply_mem x)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at ho
    linarith
  rw [norm_sub_sq_real, hinner]
  ring

/-- Orthogonal projections onto decreasing closed subspaces form a Cauchy sequence. -/
theorem cauchySeq_projections {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ n, (V n).HasOrthogonalProjection] (hV : Antitone V) (x : H) :
    CauchySeq (fun n => (V n).starProjection x) := by
  let e : ℕ → ℝ := fun n => ‖(V n).starProjection x‖ ^ 2
  have he : Antitone e := by
    intro n m hnm
    have hi := projection_energy V hV x hnm
    have hp := sq_nonneg ((‖(V n).starProjection x - (V m).starProjection x‖))
    change e m ≤ e n
    dsimp [e] at *
    linarith
  have hb : BddBelow (range e) := ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have ht := tendsto_atTop_ciInf he hb
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds
    (show (⨅ n, e n) < (⨅ n, e n) + ε ^ 2 by nlinarith [sq_pos_of_pos hε]))).exists
  refine ⟨N, fun n hn => ?_⟩
  have hi := projection_energy V hV x hn
  have hl : (⨅ i, e i) ≤ e n := ciInf_le hb n
  rw [dist_eq_norm, norm_sub_rev]
  dsimp [e] at hN hl
  nlinarith [norm_nonneg ((V N).starProjection x - (V n).starProjection x)]

theorem exists_L2_limit {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    (f : Ω →₂[μ] ℝ) :
    ∃ g : Ω →₂[μ] ℝ, Tendsto (fun n =>
      (condExpL2 ℝ ℝ (hle n) f : Ω →₂[μ] ℝ)) atTop (𝓝 g) := by
  have (n : ℕ) : Fact (m n ≤ m0) := ⟨hle n⟩
  let V : ℕ → Submodule ℝ (Ω →₂[μ] ℝ) := fun n => lpMeas ℝ ℝ (m n) 2 μ
  have hV : Antitone V := by
    intro n k hnk v hv
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hv).mono (hm hnk))
  have hc := cauchySeq_projections V hV f
  exact cauchySeq_tendsto_of_complete hc

theorem exists_L2_limit_meas {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    (f : Ω →₂[μ] ℝ) :
    ∃ g : Ω →₂[μ] ℝ, Tendsto (fun n =>
      (condExpL2 ℝ ℝ (hle n) f : Ω →₂[μ] ℝ)) atTop (𝓝 g) ∧
      ∀ n, AEStronglyMeasurable[m n] g μ := by
  obtain ⟨g, hg⟩ := exists_L2_limit μ m hm hle f
  refine ⟨g, hg, fun n => ?_⟩
  apply (isClosed_aestronglyMeasurable (p := 2) (F := ℝ) (μ := μ) (hle n)).mem_of_tendsto hg
  filter_upwards [eventually_ge_atTop n] with j hj
  exact (aestronglyMeasurable_condExpL2 (hle j) f).mono (hm hj)

/-- Decreasing conditional expectations of an L2 random variable converge in L1.
The limit is measurable modulo null sets for every sigma-algebra in the chain. -/
theorem exists_condExp_L1_limit {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∃ g : Ω →₂[μ] ℝ,
      Tendsto (fun n => eLpNorm (μ[f | m n] - (g : Ω → ℝ)) 1 μ) atTop (𝓝 0) ∧
      ∀ n, AEStronglyMeasurable[m n] g μ := by
  obtain ⟨g, hg, hgm⟩ := exists_L2_limit_meas μ m hm hle (hf.toLp f)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ g).mp hg
  have he (n : ℕ) : eLpNorm (μ[f | m n] - (g : Ω → ℝ)) 2 μ =
      eLpNorm ((condExpL2 ℝ ℝ (hle n) (hf.toLp f) : Ω → ℝ) - (g : Ω → ℝ)) 2 μ :=
    eLpNorm_congr_ae ((hf.condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) (hle n)).symm.sub EventuallyEq.rfl)
  have ht' : Tendsto (fun n => eLpNorm (μ[f | m n] - (g : Ω → ℝ)) 2 μ) atTop (𝓝 0) := by
    simpa only [he] using ht
  refine ⟨g, ?_, hgm⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

end OV.Reverse
