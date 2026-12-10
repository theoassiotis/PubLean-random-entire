module

public import OV.AscendingBlocks

/-! # The higher-row Markov property characterises coherence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.Orbital

/-- AN (6), stated independently of the finite orbital factorisation. -/
def MarkovArrayLaw (θ : ℝ) (hθ : 0 < θ) (M : ProbabilityMeasure InterlacingArray) : Prop :=
  ∀ K, ∀ E : Set InterlacingArray, MeasurableSet[tailSigma K] E →
    ∀ X : Set (Tuple K), MeasurableSet X →
      (M : Measure _) (E ∩ {a | a.row K ∈ X}) =
        ∫⁻ a in E, dixonAndersonKernel K θ hθ (a.row (K + 1)) X ∂(M : Measure _)

/-- The empty zeroth row makes no additional demand on the paper's positive-level identity. -/
theorem markovArrayLaw_iff_positive (θ : ℝ) (hθ : 0 < θ) (M : ProbabilityMeasure InterlacingArray) :
    MarkovArrayLaw θ hθ M ↔ ∀ K, 0 < K →
      ∀ E : Set InterlacingArray, MeasurableSet[tailSigma K] E →
        ∀ X : Set (Tuple K), MeasurableSet X →
          (M : Measure _) (E ∩ {a | a.row K ∈ X}) =
            ∫⁻ a in E, dixonAndersonKernel K θ hθ (a.row (K + 1)) X ∂(M : Measure _) := by
  constructor
  · intro hm K _
    exact hm K
  · intro hm K
    cases K with
    | zero =>
      intro E _ X _
      by_cases hX : X.Nonempty
      · have hx : X = Set.univ := Set.eq_univ_of_forall (fun a =>
          (Subsingleton.elim hX.choose a) ▸ hX.choose_spec)
        simp [hx]
      · simp [Set.not_nonempty_iff_eq_empty.mp hX]
    | succ K => exact hm _ (Nat.succ_pos K)

theorem CoherentArrayLaw.markov {θ : ℝ} {hθ : 0 < θ} {M : ProbabilityMeasure InterlacingArray}
    (hc : CoherentArrayLaw θ hθ M) : MarkovArrayLaw θ hθ M :=
  fun K _ hE _ hX => hc.tail_event K hE hX

theorem MarkovArrayLaw.coherentRows {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hm : MarkovArrayLaw θ hθ M) :
    CoherentRows θ hθ (rowLaw M) := by
  intro K
  ext X hX
  change (((M : Measure InterlacingArray).map (fun a => a.row (K + 1))).bind
    (dixonAndersonKernel K θ hθ)) X = ((M : Measure InterlacingArray).map (fun a => a.row K)) X
  rw [Measure.bind_apply hX (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hX) (InterlacingArray.measurable_row _),
    Measure.map_apply (InterlacingArray.measurable_row _) hX]
  have he := hm K Set.univ MeasurableSet.univ X hX
  simpa only [Set.univ_inter, Measure.restrict_univ, Set.preimage] using he.symm

/-- The Markov event identity determines the joint law of a higher observable and the next row. -/
theorem MarkovArrayLaw.joint {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hm : MarkovArrayLaw θ hθ M)
    (K : ℕ) {B : Type*} [MeasurableSpace B] (Y : InterlacingArray → B)
    (hY : @Measurable InterlacingArray B (tailSigma K) inferInstance Y)
    (next : B → Tuple (K + 1)) (hn : Measurable next)
    (hnext : ∀ a, next (Y a) = a.row (K + 1)) :
    (M : Measure _).map (fun a => (Y a, a.row K)) =
      ((M : Measure _).map Y) ⊗ₘ ((dixonAndersonKernel K θ hθ).comap next hn) := by
  have hYm : Measurable Y := hY.mono (tailSigma_le K) le_rfl
  apply Measure.ext_prod
  intro E X hE hX
  rw [Measure.map_apply (hYm.prodMk (InterlacingArray.measurable_row K)) (hE.prod hX),
    Measure.compProd_apply_prod hE hX]
  simp only [Kernel.comap_apply]
  erw [setLIntegral_map hE ((Kernel.measurable_coe _ hX).comp hn) hYm]
  simpa only [Function.comp_apply, hnext, Set.preimage, Set.mem_prod,
    Set.ofPred_and] using hm K (Y ⁻¹' E) (hY hE) X hX

/-- Finite blocks are uniquely determined by the Markov property and the one-row marginals. -/
theorem MarkovArrayLaw.block_eq {θ : ℝ} {hθ : 0 < θ}
    {M L : ProbabilityMeasure InterlacingArray} (hm : MarkovArrayLaw θ hθ M)
    (hl : MarkovArrayLaw θ hθ L) (hrows : ∀ N, rowLaw M N = rowLaw L N) (K d : ℕ) :
    (M : Measure _).map (AscendingBlock.read K d) = (L : Measure _).map (AscendingBlock.read K d) := by
  induction d generalizing K with
  | zero => exact congrArg (fun ν : ProbabilityMeasure (Tuple K) => (ν : Measure (Tuple K))) (hrows K)
  | succ d ih =>
    have hM := hm.joint K (AscendingBlock.read (K + 1) d)
      (AscendingBlock.measurable_read_tailSigma (Nat.lt_succ_self K) d)
      (AscendingBlock.head (K + 1) d) (AscendingBlock.measurable_head _ _)
      (AscendingBlock.head_read _ _)
    have hL := hl.joint K (AscendingBlock.read (K + 1) d)
      (AscendingBlock.measurable_read_tailSigma (Nat.lt_succ_self K) d)
      (AscendingBlock.head (K + 1) d) (AscendingBlock.measurable_head _ _)
      (AscendingBlock.head_read _ _)
    rw [ih (K + 1)] at hM
    have he := congrArg (fun ν : Measure (AscendingBlock (K + 1) d × Tuple K) =>
      ν.map Prod.swap) (hM.trans hL.symm)
    rw [Measure.map_map measurable_swap ((AscendingBlock.measurable_read _ _).prodMk
      (InterlacingArray.measurable_row _)),
      Measure.map_map measurable_swap ((AscendingBlock.measurable_read _ _).prodMk
      (InterlacingArray.measurable_row _))] at he
    exact he

theorem MarkovArrayLaw.coherent {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hm : MarkovArrayLaw θ hθ M) :
    CoherentArrayLaw θ hθ M := by
  let L := infiniteArrayLaw hm.coherentRows
  have hcL : CoherentArrayLaw θ hθ L := infiniteArrayLaw_coherent hm.coherentRows
  have hrows (N : ℕ) : rowLaw M N = rowLaw L N := (infiniteArrayLaw_rowLaw hm.coherentRows N).symm
  have hblock := hm.block_eq hcL.markov hrows
  have hproj : IsProjectiveLimit ((M : Measure _).map InterlacingArray.row)
      (subsetLaw θ hθ (rowLaw L)) := by
    intro S
    have he := congrArg (fun ν : Measure (AscendingBlock 0 (S.sup id)) =>
      ν.map (AscendingBlock.select (S.sup id) S (fun _ hi => Finset.le_sup (f := id) hi)))
      (hblock 0 (S.sup id))
    rw [Measure.map_map (AscendingBlock.measurable_select _ _ _) (AscendingBlock.measurable_read _ _),
      Measure.map_map (AscendingBlock.measurable_select _ _ _) (AscendingBlock.measurable_read _ _),
      AscendingBlock.select_read] at he
    rw [Measure.map_map S.measurable_restrict InterlacingArray.continuous_rows.measurable]
    have hlast := hcL.projectiveLimit S
    rw [Measure.map_map S.measurable_restrict InterlacingArray.continuous_rows.measurable] at hlast
    exact he.trans hlast
  have he : M = L := by
    apply ProbabilityMeasure.toMeasure_injective
    apply measurableEmbedding_arrayRows.map_injective
    exact hproj.unique hcL.projectiveLimit
  exact he.symm ▸ hcL

theorem coherentArrayLaw_iff_markov (θ : ℝ) (hθ : 0 < θ) (M : ProbabilityMeasure InterlacingArray) :
    CoherentArrayLaw θ hθ M ↔ MarkovArrayLaw θ hθ M := ⟨CoherentArrayLaw.markov, MarkovArrayLaw.coherent⟩

end OV.Orbital
