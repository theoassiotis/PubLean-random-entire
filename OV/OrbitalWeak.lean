module

public import OV.OrbitalLimits
public import OV.FiniteRowTopology
public import OV.CountableWeak

/-!
# Almost-sure weak convergence of finite orbital restrictions

Assiotis–Najnudel Proposition 3.1. Extremality is the only additional hypothesis
on a coherent array law. Both the top-row orbital law and its lower restriction
are the existing Gamma/root-map orbital kernels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace OV.Orbital

/-- Orbital probability on rows through K, sampled downward from a row at N >= K. -/
noncomputable def restrictedOrbitalProbability (θ : ℝ) (hθ : 0 < θ) {K N : ℕ}
    (h : K ≤ N) (y : Tuple N) : ProbabilityMeasure (Rows K) := by
  letI := downLink_isMarkovKernel θ hθ N K h
  exact ⟨(orbitalKernel θ hθ K ∘ₖ downLink θ hθ N K) y, inferInstance⟩

@[simp] theorem coe_restrictedOrbitalProbability (θ : ℝ) (hθ : 0 < θ) {K N : ℕ}
    (h : K ≤ N) (y : Tuple N) :
    (restrictedOrbitalProbability θ hθ h y : Measure (Rows K)) =
      (orbitalKernel θ hθ K ∘ₖ downLink θ hθ N K) y := rfl

/-- This probability is exactly the restriction of the full orbital distribution. -/
theorem restrictedOrbitalProbability_eq_map (θ : ℝ) (hθ : 0 < θ) {K N : ℕ}
    (h : K ≤ N) (y : Tuple N) :
    (restrictedOrbitalProbability θ hθ h y : Measure (Rows K)) =
      ((orbitalKernel θ hθ N) y).map (Rows.restrict N K h) := by
  rw [coe_restrictedOrbitalProbability, ← orbitalKernel_restrict θ hθ h,
    Kernel.map_apply _ (Rows.measurable_restrict h)]

/-- The finite-block marginal of an infinite array probability. -/
noncomputable def finiteRowLaw (M : ProbabilityMeasure InterlacingArray) (K : ℕ) :
    ProbabilityMeasure (Rows K) := M.map (Rows.ofArray K)

@[simp] theorem coe_finiteRowLaw (M : ProbabilityMeasure InterlacingArray) (K : ℕ) :
    (finiteRowLaw M K : Measure (Rows K)) = (M : Measure InterlacingArray).map (Rows.ofArray K) :=
  ProbabilityMeasure.toMeasure_map _

/-- Under coherence this is the previously constructed finite orbital law. -/
theorem CoherentArrayLaw.finiteRowLaw_eq {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hM : CoherentArrayLaw θ hθ M) (K : ℕ) :
    (finiteRowLaw M K : Measure (Rows K)) = finiteLaw θ hθ K (rowLaw M K) := by
  rw [coe_finiteRowLaw, hM K]

/-- Total indexing of the orbital approximation. For N >= K the level is exactly N;
the finitely many earlier indices use level K. -/
noncomputable def finiteOrbitalApproximation (θ : ℝ) (hθ : 0 < θ) (K N : ℕ)
    (a : InterlacingArray) : ProbabilityMeasure (Rows K) :=
  if h : K ≤ N then restrictedOrbitalProbability θ hθ h (a.row N)
  else restrictedOrbitalProbability θ hθ le_rfl (a.row K)

@[simp] theorem finiteOrbitalApproximation_of_le (θ : ℝ) (hθ : 0 < θ) {K N : ℕ}
    (h : K ≤ N) (a : InterlacingArray) :
    finiteOrbitalApproximation θ hθ K N a = restrictedOrbitalProbability θ hθ h (a.row N) := by
  simp only [finiteOrbitalApproximation, dite_eq_left h]

/-- Each fixed Borel set has convergent orbital probabilities a.s. This is a
per-set statement; the weak-convergence theorem below constructs a common event. -/
theorem ExtremalCoherentArrayLaw.ae_tendsto_orbital_set {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hM : ExtremalCoherentArrayLaw θ hθ M)
    {K : ℕ} {s : Set (Rows K)} (hs : MeasurableSet s) :
    ∀ᵐ a ∂(M : Measure InterlacingArray),
      Tendsto (fun N => (finiteOrbitalApproximation θ hθ K N a : Measure (Rows K)).real s)
        atTop (𝓝 ((finiteRowLaw M K : Measure (Rows K)).real s)) := by
  let f : Rows K → ℝ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hb : ∀ r, ‖f r‖ ≤ 1 := by
    intro r
    by_cases hr : r ∈ s <;> simp [f, hr]
  have he : (∫ a, f (Rows.ofArray K a) ∂(M : Measure InterlacingArray)) =
      (finiteRowLaw M K : Measure (Rows K)).real s := by
    rw [coe_finiteRowLaw, ← integral_map (Rows.measurable_ofArray K).aemeasurable
      hf.stronglyMeasurable.aestronglyMeasurable]
    exact integral_indicator_one hs
  filter_upwards [hM.ae_tendsto_orbitalAverage hf 1 zero_le_one hb] with a ha
  rw [he] at ha
  have ht := (tendsto_add_atTop_iff_nat
    (f := fun N => restrictedOrbitalAverage θ hθ f N (a.row N)) 1).mp ha
  apply ht.congr'
  filter_upwards [eventually_ge_atTop K] with N hN
  rw [finiteOrbitalApproximation_of_le θ hθ hN, coe_restrictedOrbitalProbability]
  exact integral_indicator_one hs

/-- The fixed-level form of AN Proposition 3.1. -/
theorem ExtremalCoherentArrayLaw.ae_tendsto_finiteOrbitalApproximation
    {θ : ℝ} {hθ : 0 < θ} {M : ProbabilityMeasure InterlacingArray}
    (hM : ExtremalCoherentArrayLaw θ hθ M) (K : ℕ) :
    ∀ᵐ a ∂(M : Measure InterlacingArray),
      Tendsto (fun N => finiteOrbitalApproximation θ hθ K N a) atTop (𝓝 (finiteRowLaw M K)) := by
  exact ae_tendsto_probabilityMeasure_of_measurableSet _ _
    (fun _ hs => hM.ae_tendsto_orbital_set hs)

/-- Assiotis–Najnudel Proposition 3.1: on one probability-one event, the orbital
distributions sampled from the successive top rows converge weakly to every
finite-block marginal of the extremal coherent law. -/
theorem proposition_3_1 {θ : ℝ} {hθ : 0 < θ} {M : ProbabilityMeasure InterlacingArray}
    (hM : ExtremalCoherentArrayLaw θ hθ M) :
    ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K,
      Tendsto (fun N => finiteOrbitalApproximation θ hθ K N a) atTop (𝓝 (finiteRowLaw M K)) :=
  ae_all_iff.mpr (fun K => hM.ae_tendsto_finiteOrbitalApproximation K)

/-- An equivalent indexing with top level N+K, so every term is a genuine
restriction without a finite-prefix convention. -/
theorem ExtremalCoherentArrayLaw.ae_tendsto_restrictedOrbitalProbability
    {θ : ℝ} {hθ : 0 < θ} {M : ProbabilityMeasure InterlacingArray}
    (hM : ExtremalCoherentArrayLaw θ hθ M) :
    ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K,
      Tendsto (fun N => restrictedOrbitalProbability θ hθ (by omega : K ≤ N + K)
        (a.row (N + K))) atTop (𝓝 (finiteRowLaw M K)) := by
  filter_upwards [proposition_3_1 hM] with a ha
  intro K
  apply ((ha K).comp (tendsto_add_atTop_nat K)).congr'
  exact Eventually.of_forall (fun N =>
    finiteOrbitalApproximation_of_le θ hθ (by omega : K ≤ N + K) a)

/-- The deterministic approximating family used after Proposition 3.1 exists;
it may be chosen as the rows of a single interlacing array. -/
theorem ExtremalCoherentArrayLaw.exists_orbitalApproximation
    {θ : ℝ} {hθ : 0 < θ} {M : ProbabilityMeasure InterlacingArray}
    (hM : ExtremalCoherentArrayLaw θ hθ M) :
    ∃ a : InterlacingArray, ∀ K,
      Tendsto (fun N => finiteOrbitalApproximation θ hθ K N a) atTop (𝓝 (finiteRowLaw M K)) :=
  (proposition_3_1 hM).exists

end OV.Orbital
