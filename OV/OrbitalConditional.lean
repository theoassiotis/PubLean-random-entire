module

public import OV.TailConditioning
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Orbital conditional expectations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

namespace OV.Orbital

/-- All rows through level N sampled from row N+1. -/
noncomputable def lowerKernel (θ : ℝ) (hθ : 0 < θ) (N : ℕ) :
    Kernel (Tuple (N + 1)) (Rows N) := orbitalKernel θ hθ N ∘ₖ dixonAndersonKernel N θ hθ

instance lowerKernel_isMarkovKernel (θ : ℝ) (hθ : 0 < θ) (N : ℕ) :
    IsMarkovKernel (lowerKernel θ hθ N) := by unfold lowerKernel; infer_instance

/-- Integrating out one row while retaining an arbitrary higher-row observable. -/
theorem MarkovArrayLaw.step_lintegral {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hm : MarkovArrayLaw θ hθ M)
    (K : ℕ) {B : Type*} [MeasurableSpace B] (Y : InterlacingArray → B)
    (hY : @Measurable InterlacingArray B (tailSigma K) inferInstance Y)
    {f : B × Tuple K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f (Y a, a.row K) ∂(M : Measure _) =
      ∫⁻ a, ∫⁻ x, f (Y a, x) ∂dixonAndersonKernel K θ hθ (a.row (K + 1)) ∂(M : Measure _) := by
  let Z := fun a : InterlacingArray => (Y a, a.row (K + 1))
  have hZ := hY.prodMk (AscendingBlock.measurable_row_tailSigma (Nat.lt_succ_self K))
  have hZm := hZ.mono (tailSigma_le K) le_rfl
  have he := hm.joint K Z hZ Prod.snd measurable_snd (fun _ => rfl)
  have hf' : Measurable (fun p : (B × Tuple (K + 1)) × Tuple K => f (p.1.1, p.2)) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have hi := congrArg (fun ν : Measure ((B × Tuple (K + 1)) × Tuple K) =>
    ∫⁻ p, f (p.1.1, p.2) ∂ν) he
  rw [lintegral_map hf' (hZm.prodMk (InterlacingArray.measurable_row K)),
    Measure.lintegral_compProd hf',
    lintegral_map (hf'.lintegral_kernel_prod_right') hZm] at hi
  exact hi

/-- Integrating out an entire finite block, retaining all higher information. -/
theorem MarkovArrayLaw.lower_lintegral {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hm : MarkovArrayLaw θ hθ M)
    (N : ℕ) {B : Type*} [MeasurableSpace B] (Y : InterlacingArray → B)
    (hY : @Measurable InterlacingArray B (tailSigma N) inferInstance Y)
    {f : B × Rows N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f (Y a, Rows.ofArray N a) ∂(M : Measure _) =
      ∫⁻ a, ∫⁻ r, f (Y a, r) ∂lowerKernel θ hθ N (a.row (N + 1)) ∂(M : Measure _) := by
  induction N generalizing B with
  | zero => simpa only [lowerKernel, orbitalKernel, Kernel.id_comp, Rows.ofArray] using hm.step_lintegral 0 Y hY hf
  | succ N ih =>
    let Z := fun a : InterlacingArray => (Y a, a.row (N + 1))
    have hZ : @Measurable InterlacingArray (B × Tuple (N + 1)) (tailSigma N) inferInstance Z :=
      (hY.mono (tailSigma_antitone (Nat.le_succ N)) le_rfl).prodMk
        (AscendingBlock.measurable_row_tailSigma (Nat.lt_succ_self N))
    let f' : (B × Tuple (N + 1)) × Rows N → ℝ≥0∞ := fun p => f (p.1.1, (p.1.2, p.2))
    have hf' : Measurable f' := hf.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    let g : B × Tuple (N + 1) → ℝ≥0∞ := fun p =>
      ∫⁻ r, f (p.1, (p.2, r)) ∂lowerKernel θ hθ N p.2
    have hg : Measurable g := hf'.lintegral_kernel_prod_right'
      (κ := (lowerKernel θ hθ N).prodMkLeft B)
    have hi := ih Z hZ hf'
    change (∫⁻ a, f' (Z a, Rows.ofArray N a) ∂(M : Measure _)) = _
    rw [hi]
    change (∫⁻ a, g (Y a, a.row (N + 1)) ∂(M : Measure _)) = _
    rw [hm.step_lintegral (N + 1) Y hY hg]
    apply lintegral_congr
    intro a
    symm
    erw [lowerKernel, Kernel.lintegral_comp _ _ _ (hf.comp measurable_prodMk_left)]
    apply lintegral_congr
    intro x
    rw [orbitalKernel_succ_apply]
    erw [lintegral_map (hf.comp measurable_prodMk_left) measurable_prodMk_left]
    rfl

/-- Joint law of all lower rows and a higher observable which retains the next row. -/
theorem MarkovArrayLaw.lower_joint {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hm : MarkovArrayLaw θ hθ M)
    (N : ℕ) {B : Type*} [MeasurableSpace B] (Y : InterlacingArray → B)
    (hY : @Measurable InterlacingArray B (tailSigma N) inferInstance Y)
    (next : B → Tuple (N + 1)) (hn : Measurable next) (hnext : ∀ a, next (Y a) = a.row (N + 1)) :
    (M : Measure _).map (fun a => (Y a, Rows.ofArray N a)) =
      ((M : Measure _).map Y) ⊗ₘ ((lowerKernel θ hθ N).comap next hn) := by
  have hYm := hY.mono (tailSigma_le N) le_rfl
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (hYm.prodMk (Rows.measurable_ofArray N)), Measure.lintegral_compProd hf]
  erw [lintegral_map (hf.lintegral_kernel_prod_right') hYm]
  simpa only [Kernel.comap_apply, hnext] using hm.lower_lintegral N Y hY hf

/-- Expectation against the orbital distribution with deterministic top row. -/
noncomputable def orbitalAverage (θ : ℝ) (hθ : 0 < θ) (N : ℕ)
    (f : Rows N → ℝ) (y : Tuple N) : ℝ := ∫ r, f r ∂orbitalKernel θ hθ N y

theorem measurable_orbitalAverage (θ : ℝ) (hθ : 0 < θ) (N : ℕ)
    {f : Rows N → ℝ} (hf : Measurable f) : Measurable (orbitalAverage θ hθ N f) :=
  hf.stronglyMeasurable.integral_kernel.measurable

theorem orbitalAverage_succ (θ : ℝ) (hθ : 0 < θ) (N : ℕ)
    {f : Rows (N + 1) → ℝ} (hf : Measurable f) (y : Tuple (N + 1)) :
    orbitalAverage θ hθ (N + 1) f y = ∫ r, f (y, r) ∂lowerKernel θ hθ N y := by
  rw [orbitalAverage, orbitalKernel_succ_apply,
    integral_map measurable_prodMk_left.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
  rfl

/-- Conditional orbital expectation on every higher-row event. -/
theorem CoherentArrayLaw.setIntegral_orbitalAverage {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M)
    (N : ℕ) {f : Rows (N + 1) → ℝ} (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ r, ‖f r‖ ≤ C) {E : Set InterlacingArray} (hE : MeasurableSet[tailSigma N] E) :
    ∫ a in E, f (Rows.ofArray (N + 1) a) ∂(M : Measure _) =
      ∫ a in E, orbitalAverage θ hθ (N + 1) f (a.row (N + 1)) ∂(M : Measure _) := by
  classical
  let tag : InterlacingArray → Bool := fun a => if a ∈ E then true else false
  have htag : @Measurable InterlacingArray Bool (tailSigma N) inferInstance tag :=
    measurable_const.piecewise hE measurable_const
  let Y := fun a : InterlacingArray => (tag a, a.row (N + 1))
  have hY := htag.prodMk (AscendingBlock.measurable_row_tailSigma (Nat.lt_succ_self N))
  have hYm := hY.mono (tailSigma_le N) le_rfl
  let F : (Bool × Tuple (N + 1)) × Rows N → ℝ := fun p => if p.1.1 = true then f (p.1.2, p.2) else 0
  have hF : Measurable F :=
    (hf.comp (measurable_fst.snd.prodMk measurable_snd)).piecewise
      (measurableSet_eq_fun measurable_fst.fst measurable_const) measurable_const
  have hFb : ∀ p, ‖F p‖ ≤ C := by
    intro p
    dsimp [F]
    split_ifs
    · exact hb _
    · simpa only [Real.norm_eq_abs, abs_zero] using hC
  have he := hc.markov.lower_joint N Y hY Prod.snd measurable_snd (fun _ => rfl)
  have hi : Integrable F ((M : Measure _).map (fun a => (Y a, Rows.ofArray N a))) :=
    Integrable.of_bound hF.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall hFb)
  have hi' : Integrable F (((M : Measure _).map Y) ⊗ₘ
      ((lowerKernel θ hθ N).comap Prod.snd measurable_snd)) := he ▸ hi
  have hx := congrArg (fun ν : Measure ((Bool × Tuple (N + 1)) × Rows N) => ∫ p, F p ∂ν) he
  rw [integral_map (hYm.prodMk (Rows.measurable_ofArray N)).aemeasurable
      hF.stronglyMeasurable.aestronglyMeasurable,
    Measure.integral_compProd hi',
    integral_map hYm.aemeasurable (hF.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable] at hx
  have hleft : (fun a => F (Y a, Rows.ofArray N a)) = E.indicator (fun a => f (Rows.ofArray (N + 1) a)) := by
    funext a
    by_cases ha : a ∈ E <;> simp [F, Y, tag, ha, Rows.ofArray]
  let κ : Kernel (Bool × Tuple (N + 1)) (Rows N) :=
    (lowerKernel θ hθ N).comap Prod.snd measurable_snd
  have hright : (fun a : InterlacingArray => ∫ r, F (Y a, r) ∂κ (Y a)) =
      E.indicator (fun a => orbitalAverage θ hθ (N + 1) f (a.row (N + 1))) := by
    funext a
    by_cases ha : a ∈ E <;> simp [F, Y, tag, ha, orbitalAverage_succ θ hθ N hf, κ, Kernel.comap_apply]
  erw [hleft, hright, integral_indicator (tailSigma_le N _ hE), integral_indicator (tailSigma_le N _ hE)] at hx
  exact hx

/-- The orbital conditional-expectation formula, AN §4, for a bounded Borel finite-block function. -/
theorem CoherentArrayLaw.condExp_orbitalAverage {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M)
    (N : ℕ) {f : Rows (N + 1) → ℝ} (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ r, ‖f r‖ ≤ C) :
    (M : Measure _)[(fun a => f (Rows.ofArray (N + 1) a)) | tailSigma N] =ᵐ[(M : Measure _)]
      fun a => orbitalAverage θ hθ (N + 1) f (a.row (N + 1)) := by
  have hfi : Integrable (fun a => f (Rows.ofArray (N + 1) a)) (M : Measure _) :=
    Integrable.of_bound (hf.comp (Rows.measurable_ofArray _)).stronglyMeasurable.aestronglyMeasurable
      C (Eventually.of_forall (fun _ => hb _))
  have hgm : @Measurable InterlacingArray ℝ (tailSigma N) inferInstance
      (fun a => orbitalAverage θ hθ (N + 1) f (a.row (N + 1))) :=
    (measurable_orbitalAverage θ hθ (N + 1) hf).comp
      (AscendingBlock.measurable_row_tailSigma (Nat.lt_succ_self N))
  have hgb (a : InterlacingArray) : ‖orbitalAverage θ hθ (N + 1) f (a.row (N + 1))‖ ≤ C := by
    have := orbitalKernel_isMarkovKernel θ hθ (N + 1)
    simpa only [orbitalAverage, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := orbitalKernel θ hθ (N + 1) (a.row (N + 1)))
        (Eventually.of_forall hb))
  have hgi : Integrable (fun a : InterlacingArray => orbitalAverage θ hθ (N + 1) f (a.row (N + 1))) (M : Measure _) :=
    Integrable.of_bound (hgm.mono (tailSigma_le N) le_rfl).stronglyMeasurable.aestronglyMeasurable
      C (Eventually.of_forall hgb)
  symm
  exact ae_eq_condExp_of_forall_setIntegral_eq (tailSigma_le N) hfi
    (fun _ _ _ => hgi.integrableOn)
    (fun _ hE _ => (hc.setIntegral_orbitalAverage N hf C hC hb hE).symm)
    hgm.stronglyMeasurable.aestronglyMeasurable

/-- The same formula for a fixed smaller block observed from any higher positive level. -/
theorem CoherentArrayLaw.condExp_restricted_orbitalAverage {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M)
    {K : ℕ} (N : ℕ) (hKN : K ≤ N + 1) {f : Rows K → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ r, ‖f r‖ ≤ C) :
    (M : Measure _)[(fun a => f (Rows.ofArray K a)) | tailSigma N] =ᵐ[(M : Measure _)]
      fun a => orbitalAverage θ hθ (N + 1) (f ∘ Rows.restrict (N + 1) K hKN) (a.row (N + 1)) := by
  have he := hc.condExp_orbitalAverage N (hf.comp (Rows.measurable_restrict hKN)) C hC
    (fun _ => hb _)
  simpa only [Function.comp_apply, Rows.restrict_ofArray] using he

end OV.Orbital
