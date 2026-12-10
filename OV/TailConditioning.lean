module

public import OV.MarkovConverse
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-!
# Tail conditioning and extremality

Assiotis–Najnudel §4: conditioning a coherent law on a tail event of positive
probability preserves coherence; consequently an extremal coherent law has a
trivial remote-tail sigma-algebra. No tail-triviality premise is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.Orbital

/-- Higher-row sigma-algebras decrease as the cutoff level increases. -/
theorem tailSigma_antitone : Antitone tailSigma := by
  intro K L hKL
  rw [tailSigma_eq_iSup_rows L]
  apply iSup_le
  intro d
  exact (AscendingBlock.measurable_row_tailSigma (by omega : K < L + (d + 1))).comap_le

/-- Intersection of the higher-row sigma-algebras, AN's F_{-infinity}. -/
@[instance_reducible] def remoteTailSigma : MeasurableSpace InterlacingArray := ⨅ K, tailSigma K

theorem remoteTailSigma_le (K : ℕ) : remoteTailSigma ≤ tailSigma K := iInf_le _ K

theorem remoteTailSigma_le_ambient : remoteTailSigma ≤
    (inferInstance : MeasurableSpace InterlacingArray) :=
  (remoteTailSigma_le 0).trans (tailSigma_le 0)

/-- Normalised restriction to an event of nonzero probability. -/
noncomputable def conditionedLaw (M : ProbabilityMeasure InterlacingArray)
    (A : Set InterlacingArray) (hA0 : (M : Measure InterlacingArray) A ≠ 0) : ProbabilityMeasure InterlacingArray :=
  ⟨(M : Measure InterlacingArray)[|A], cond_isProbabilityMeasure hA0⟩

/-- The Markov identity survives conditioning on an event in every higher-row sigma-algebra. -/
theorem MarkovArrayLaw.condition_tail {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hm : MarkovArrayLaw θ hθ M)
    {A : Set InterlacingArray} (hA : MeasurableSet[remoteTailSigma] A)
    (hA0 : (M : Measure InterlacingArray) A ≠ 0) : MarkovArrayLaw θ hθ (conditionedLaw M A hA0) := by
  intro K E hE X hX
  have hEm := tailSigma_le K _ hE
  have hXm : MeasurableSet {a : InterlacingArray | a.row K ∈ X} :=
    InterlacingArray.measurable_row K hX
  have he := hm K (E ∩ A) (hE.inter (remoteTailSigma_le K _ hA)) X hX
  change ((M : Measure InterlacingArray)[|A]) (E ∩ {a | a.row K ∈ X}) =
    ∫⁻ a in E, dixonAndersonKernel K θ hθ (a.row (K + 1)) X ∂((M : Measure InterlacingArray)[|A])
  rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply (hEm.inter hXm),
    Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict hEm]
  change ((M : Measure InterlacingArray) A)⁻¹ * (M : Measure InterlacingArray) ((E ∩ {a | a.row K ∈ X}) ∩ A) =
    ((M : Measure InterlacingArray) A)⁻¹ * ∫⁻ a in E ∩ A,
      dixonAndersonKernel K θ hθ (a.row (K + 1)) X ∂(M : Measure InterlacingArray)
  have hs : (E ∩ {a | a.row K ∈ X}) ∩ A = (E ∩ A) ∩ {a | a.row K ∈ X} := by
    ext a
    simp only [Set.mem_inter_iff]
    tauto
  rw [hs, he]

/-- The tail-conditioned probability measure satisfies the original finite-factorisation definition. -/
theorem CoherentArrayLaw.condition_tail {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M)
    {A : Set InterlacingArray} (hA : MeasurableSet[remoteTailSigma] A)
    (hA0 : (M : Measure InterlacingArray) A ≠ 0) : CoherentArrayLaw θ hθ (conditionedLaw M A hA0) :=
  (hc.markov.condition_tail hA hA0).coherent

/-- Ordinary extremality: no nontrivial convex decomposition into coherent probability laws.
The coefficient is written in ENNReal, with `0 < p < 1`, so it is a finite real probability. -/
def ExtremalCoherentArrayLaw (θ : ℝ) (hθ : 0 < θ) (M : ProbabilityMeasure InterlacingArray) : Prop :=
  CoherentArrayLaw θ hθ M ∧ ∀ P Q : ProbabilityMeasure InterlacingArray,
    CoherentArrayLaw θ hθ P → CoherentArrayLaw θ hθ Q →
    ∀ p : ℝ≥0∞, 0 < p → p < 1 →
      (M : Measure InterlacingArray) = p • (P : Measure InterlacingArray) +
        (1 - p) • (Q : Measure InterlacingArray) → P = M ∧ Q = M

/-- Splitting a probability law into its two normalised restrictions. -/
theorem conditionedLaw_decomposition (M : ProbabilityMeasure InterlacingArray)
    {A : Set InterlacingArray} (hA : MeasurableSet A) (hA0 : (M : Measure InterlacingArray) A ≠ 0)
    (hAc0 : (M : Measure InterlacingArray) Aᶜ ≠ 0) :
    (M : Measure InterlacingArray) = (M : Measure InterlacingArray) A • (conditionedLaw M A hA0 : Measure InterlacingArray) +
      (1 - (M : Measure InterlacingArray) A) • (conditionedLaw M Aᶜ hAc0 : Measure InterlacingArray) := by
  have hAc : (M : Measure InterlacingArray) Aᶜ = 1 - (M : Measure InterlacingArray) A := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ]
  change (M : Measure InterlacingArray) = (M : Measure InterlacingArray) A • (((M : Measure InterlacingArray) A)⁻¹ • (M : Measure InterlacingArray).restrict A) +
    (1 - (M : Measure InterlacingArray) A) • (((M : Measure InterlacingArray) Aᶜ)⁻¹ • (M : Measure InterlacingArray).restrict Aᶜ)
  rw [← hAc, smul_smul, smul_smul,
    ENNReal.mul_inv_cancel hA0 (measure_ne_top _ _),
    ENNReal.mul_inv_cancel hAc0 (measure_ne_top _ _), one_smul, one_smul,
    Measure.restrict_add_restrict_compl hA]

/-- AN §4: every remote-tail event has probability zero or one under an extremal coherent law. -/
theorem ExtremalCoherentArrayLaw.tail_zero_one {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hM : ExtremalCoherentArrayLaw θ hθ M)
    {A : Set InterlacingArray} (hA : MeasurableSet[remoteTailSigma] A) :
    (M : Measure InterlacingArray) A = 0 ∨ (M : Measure InterlacingArray) A = 1 := by
  classical
  by_cases hA0 : (M : Measure InterlacingArray) A = 0
  · exact Or.inl hA0
  right
  by_contra hA1
  have hAm := remoteTailSigma_le_ambient _ hA
  have hAc0 : (M : Measure InterlacingArray) Aᶜ ≠ 0 := fun he => hA1 ((prob_compl_eq_zero_iff hAm).mp he)
  have hP := hM.1.condition_tail hA hA0
  have hQ := hM.1.condition_tail hA.compl hAc0
  have he := (hM.2 (conditionedLaw M A hA0) (conditionedLaw M Aᶜ hAc0) hP hQ
    ((M : Measure InterlacingArray) A) (pos_iff_ne_zero.mpr hA0) (lt_of_le_of_ne prob_le_one hA1)
    (conditionedLaw_decomposition M hAm hA0 hAc0)).1
  have hp : (conditionedLaw M A hA0 : Measure InterlacingArray) A = 1 :=
    cond_apply_self hA0 (measure_ne_top _ _)
  rw [he] at hp
  exact hA1 hp

/-- Tail triviality packaged as Mathlib's zero-one measure on the remote-tail sigma-algebra. -/
theorem ExtremalCoherentArrayLaw.isZeroOneMeasure_tail {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hM : ExtremalCoherentArrayLaw θ hθ M) :
    IsZeroOneMeasure ((M : Measure InterlacingArray).trim remoteTailSigma_le_ambient) := by
  constructor
  intro A hA
  simpa only [trim_measurableSet_eq remoteTailSigma_le_ambient hA] using hM.tail_zero_one hA

end OV.Orbital
