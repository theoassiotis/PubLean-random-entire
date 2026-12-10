module

public import OV.OrbitalConditional
public import OV.ReverseConvergence

/-! # Almost-sure convergence of orbital expectations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal ProbabilityTheory

namespace OV.Orbital

/-- Expectation of a fixed finite block under the orbital law at level N. -/
noncomputable def restrictedOrbitalAverage (θ : ℝ) (hθ : 0 < θ) {K : ℕ}
    (f : Rows K → ℝ) (N : ℕ) (y : Tuple N) : ℝ :=
  ∫ r, f r ∂(orbitalKernel θ hθ K ∘ₖ downLink θ hθ N K) y

theorem orbitalAverage_restrict {θ : ℝ} {hθ : 0 < θ} {K N : ℕ} (h : K ≤ N)
    {f : Rows K → ℝ} (hf : Measurable f) (y : Tuple N) :
    orbitalAverage θ hθ N (f ∘ Rows.restrict N K h) y = restrictedOrbitalAverage θ hθ f N y := by
  have he := congrArg (fun κ : Kernel (Tuple N) (Rows K) => ∫ r, f r ∂κ y)
    (orbitalKernel_restrict θ hθ h)
  rw [Kernel.map_apply _ (Rows.measurable_restrict h),
    integral_map (Rows.measurable_restrict h).aemeasurable hf.stronglyMeasurable.aestronglyMeasurable] at he
  exact he

/-- For any coherent law, orbital expectations converge to the remote-tail conditional expectation. -/
theorem CoherentArrayLaw.ae_tendsto_orbitalAverage {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M)
    {K : ℕ} {f : Rows K → ℝ} (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ r, ‖f r‖ ≤ C) :
    ∀ᵐ a ∂(M : Measure InterlacingArray),
      Tendsto (fun N => restrictedOrbitalAverage θ hθ f (N + 1) (a.row (N + 1))) atTop
        (𝓝 ((M : Measure InterlacingArray)[(fun a => f (Rows.ofArray K a)) | remoteTailSigma] a)) := by
  have hfm : MemLp (fun a : InterlacingArray => f (Rows.ofArray K a)) 2 (M : Measure _) :=
    MemLp.of_bound (hf.comp (Rows.measurable_ofArray K)).stronglyMeasurable.aestronglyMeasurable C
      (Eventually.of_forall (fun _ => hb _))
  have ht := Reverse.ae_tendsto_condExp_iInf (M : Measure InterlacingArray)
    tailSigma tailSigma_antitone tailSigma_le hfm
  have he : ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ N, K ≤ N + 1 →
      (M : Measure InterlacingArray)[(fun a => f (Rows.ofArray K a)) | tailSigma N] a =
        restrictedOrbitalAverage θ hθ f (N + 1) (a.row (N + 1)) := by
    rw [ae_all_iff]
    intro N
    by_cases hKN : K ≤ N + 1
    · have h := hc.condExp_restricted_orbitalAverage N hKN hf C hC hb
      filter_upwards [h] with a ha _
      exact ha.trans (orbitalAverage_restrict hKN hf _)
    · exact Eventually.of_forall (fun _ h => (hKN h).elim)
  filter_upwards [ht, he] with a ha he
  apply ha.congr'
  filter_upwards [eventually_ge_atTop K] with N hN
  exact he N (by omega)

/-- Under tail triviality, remote-tail conditional expectation is the ordinary expectation. -/
theorem ExtremalCoherentArrayLaw.condExp_remoteTail {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hM : ExtremalCoherentArrayLaw θ hθ M)
    {f : InterlacingArray → ℝ} (hf : Integrable f (M : Measure InterlacingArray)) :
    (M : Measure InterlacingArray)[f | remoteTailSigma] =ᵐ[(M : Measure InterlacingArray)]
      fun _ => ∫ a, f a ∂(M : Measure InterlacingArray) := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq remoteTailSigma_le_ambient hf
    (fun _ _ _ => (integrable_const _).integrableOn)
  · intro E hE _
    rcases hM.tail_zero_one hE with h | h
    · rw [Measure.restrict_eq_zero.mpr h]
      simp
    · have hae : ∀ᵐ a ∂(M : Measure InterlacingArray), a ∈ E :=
        (mem_ae_iff_prob_eq_one (remoteTailSigma_le_ambient _ hE)).mpr h
      rw [Measure.restrict_eq_self_of_ae_mem hae]
      simp
  · exact stronglyMeasurable_const.aestronglyMeasurable

/-- AN §4's convergence of each bounded Borel finite-block test function, on one a.s. event. -/
theorem ExtremalCoherentArrayLaw.ae_tendsto_orbitalAverage {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hM : ExtremalCoherentArrayLaw θ hθ M)
    {K : ℕ} {f : Rows K → ℝ} (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ r, ‖f r‖ ≤ C) :
    ∀ᵐ a ∂(M : Measure InterlacingArray),
      Tendsto (fun N => restrictedOrbitalAverage θ hθ f (N + 1) (a.row (N + 1))) atTop
        (𝓝 (∫ a, f (Rows.ofArray K a) ∂(M : Measure InterlacingArray))) := by
  have hi : Integrable (fun a : InterlacingArray => f (Rows.ofArray K a)) (M : Measure _) :=
    Integrable.of_bound (hf.comp (Rows.measurable_ofArray K)).stronglyMeasurable.aestronglyMeasurable C
      (Eventually.of_forall (fun _ => hb _))
  filter_upwards [hM.1.ae_tendsto_orbitalAverage hf C hC hb,
    hM.condExp_remoteTail hi] with a ht he
  exact he ▸ ht

/-- A prescribed countable family of tests converges on one common full-measure event. -/
theorem ExtremalCoherentArrayLaw.ae_tendsto_orbitalAverage_countable {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hM : ExtremalCoherentArrayLaw θ hθ M)
    (K : ℕ → ℕ) (f : (j : ℕ) → Rows (K j) → ℝ) (hf : ∀ j, Measurable (f j))
    (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j r, ‖f j r‖ ≤ C j) :
    ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ j,
      Tendsto (fun N => restrictedOrbitalAverage θ hθ (f j) (N + 1) (a.row (N + 1))) atTop
        (𝓝 (∫ a, f j (Rows.ofArray (K j) a) ∂(M : Measure InterlacingArray))) :=
  ae_all_iff.mpr (fun j => hM.ae_tendsto_orbitalAverage (hf j) (C j) (hC j) (hb j))

end OV.Orbital
