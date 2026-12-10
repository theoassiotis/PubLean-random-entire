module

public import OV.ReverseMaximal
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Almost-sure convergence of decreasing conditional expectations -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace OV.Reverse

/-- An L1 limit measurable for every sigma-algebra is also the almost-sure limit. -/
theorem ae_tendsto_of_L1 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    (f g : Ω → ℝ) (hg : Integrable g μ) (hgm : ∀ n, AEStronglyMeasurable[m n] g μ)
    (ht : Tendsto (fun n => eLpNorm (μ[f | m n] - g) 1 μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | m n] ω) atTop (𝓝 (g ω)) := by
  have hCE (n k : ℕ) (hnk : n ≤ k) :
      μ[μ[f | m n] - g | m k] =ᵐ[μ] μ[f | m k] - g :=
    (condExp_sub integrable_condExp hg (m k)).trans
      ((condExp_condExp_of_le (hm hnk) (hle n)).sub
        (condExp_of_aestronglyMeasurable' (hle k) (hgm k) hg))
  have hbad (ε : ℝ≥0) (hε : 0 < ε) :
      μ {ω | ∀ n, ∃ k ≥ n, (ε : ℝ) ≤ |μ[f | m k] ω - g ω|} = 0 := by
    let A : Set Ω := {ω | ∀ n, ∃ k ≥ n, (ε : ℝ) ≤ |μ[f | m k] ω - g ω|}
    have hb (n : ℕ) : (ε : ℝ≥0∞) * μ A ≤ eLpNorm (μ[f | m n] - g) 1 μ := by
      have ha : ∀ᵐ ω ∂μ, ∀ k, n ≤ k → μ[μ[f | m n] - g | m k] ω = μ[f | m k] ω - g ω := by
        rw [ae_all_iff]
        intro k
        by_cases hk : n ≤ k
        · filter_upwards [hCE n k hk] with ω hω using fun _ => hω
        · exact Eventually.of_forall (fun _ h => (hk h).elim)
      have hsub : A ≤ᵐ[μ] {ω | ∃ k, (ε : ℝ) ≤ |μ[μ[f | m n] - g | m k] ω|} := by
        filter_upwards [ha] with ω hω hA
        obtain ⟨k, hkn, hk⟩ := hA n
        exact ⟨k, by rw [hω k hkn]; exact hk⟩
      have hi := (mul_le_mul' (le_refl (ε : ℝ≥0∞)) (measure_mono_ae hsub)).trans
        (maximal_condExp μ m hm hle (μ[f | m n] - g) ε)
      have hint : Integrable (μ[f | m n] - g) μ := integrable_condExp.sub hg
      simpa only [← Real.norm_eq_abs, ofReal_integral_norm_eq_lintegral_eNorm hint,
        ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable] using hi
    have hz : (ε : ℝ≥0∞) * μ A ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hb)
    have hp : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
    exact (mul_eq_zero.mp (le_antisymm hz bot_le)).resolve_left hp
  have ha (j : ℕ) : ∀ᵐ ω ∂μ, ∃ n, ∀ k ≥ n,
      |μ[f | m k] ω - g ω| < 1 / (j + 1 : ℝ) := by
    let ε : ℝ≥0 := ⟨1 / (j + 1 : ℝ), by positivity⟩
    have hε : 0 < ε := by change (0 : ℝ) < 1 / (j + 1 : ℝ); positivity
    have hz := hbad ε hε
    have he : ∀ᵐ ω ∂μ, ω ∉ {ω | ∀ n, ∃ k ≥ n, (ε : ℝ) ≤ |μ[f | m k] ω - g ω|} :=
      ae_iff.mpr (by simpa only [not_not, Set.mem_ofPred_eq] using hz)
    filter_upwards [he] with ω hω
    change ¬ (∀ n, ∃ k ≥ n, (ε : ℝ) ≤ |μ[f | m k] ω - g ω|) at hω
    push Not at hω
    exact hω
  have hall := ae_all_iff.mpr ha
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := hω j
  exact ⟨n, fun k hk => by simpa only [Real.dist_eq] using (hn k hk).trans hj⟩

noncomputable def reverseLimit {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (m : ℕ → MeasurableSpace Ω) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  limUnder atTop (fun n => μ[f | m n] ω)

/-- A single version of the limit is measurable for the intersection sigma-algebra. -/
theorem stronglyMeasurable_reverseLimit {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (f : Ω → ℝ) :
    StronglyMeasurable[⨅ n, m n] (reverseLimit μ m f) := by
  have hn (k : ℕ) : StronglyMeasurable[m k] (reverseLimit μ m f) := by
    let : MeasurableSpace Ω := m k
    have ht : StronglyMeasurable[m k] (fun ω =>
        limUnder atTop (fun n => μ[f | m (n + k)] ω)) :=
      StronglyMeasurable.limUnder (fun n => stronglyMeasurable_condExp.mono
        (hm (Nat.le_add_left k n)))
    have he : (fun ω => limUnder atTop (fun n => μ[f | m (n + k)] ω)) = reverseLimit μ m f := by
      funext ω
      change Filter.lim (Filter.map ((fun n => μ[f | m n] ω) ∘ (fun n => n + k)) atTop) = _
      rw [← Filter.map_map, Filter.map_add_atTop_eq_nat]
      rfl
    exact he ▸ ht
  exact (Measurable.of_comap_le (le_iInf (fun n => (hn n).measurable.comap_le))).stronglyMeasurable

/-- The downward martingale theorem needed here, for square-integrable real variables. -/
theorem ae_tendsto_condExp {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | m n] ω) atTop (𝓝 (reverseLimit μ m f ω))) ∧
      Tendsto (fun n => eLpNorm (μ[f | m n] - reverseLimit μ m f) 1 μ) atTop (𝓝 0) := by
  obtain ⟨g, ht, hgm⟩ := exists_condExp_L1_limit μ m hm hle hf
  have hgi : Integrable (g : Ω → ℝ) μ := memLp_one_iff_integrable.mp
    ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have ha := ae_tendsto_of_L1 μ m hm hle f g hgi hgm ht
  have he : reverseLimit μ m f =ᵐ[μ] (g : Ω → ℝ) := ha.mono (fun _ h => h.limUnder_eq)
  refine ⟨?_, ?_⟩
  · filter_upwards [ha, he] with ω hω heω
    exact heω.symm ▸ hω
  · have he' (n : ℕ) : eLpNorm (μ[f | m n] - reverseLimit μ m f) 1 μ =
        eLpNorm (μ[f | m n] - (g : Ω → ℝ)) 1 μ :=
      eLpNorm_congr_ae (EventuallyEq.rfl.sub he)
    simpa only [he'] using ht

theorem integrable_reverseLimit {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : Integrable (reverseLimit μ m f) μ := by
  obtain ⟨g, ht, hgm⟩ := exists_condExp_L1_limit μ m hm hle hf
  have hgi : Integrable (g : Ω → ℝ) μ := memLp_one_iff_integrable.mp
    ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have ha := ae_tendsto_of_L1 μ m hm hle f g hgi hgm ht
  have he : reverseLimit μ m f =ᵐ[μ] (g : Ω → ℝ) := ha.mono (fun _ h => h.limUnder_eq)
  exact hgi.congr he.symm

/-- Identification of the limit with conditional expectation on the actual intersection. -/
theorem reverseLimit_ae_eq_condExp_iInf {Ω : Type*} {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace Ω) (hm : Antitone m)
    (hle : ∀ n, m n ≤ m0) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    reverseLimit μ m f =ᵐ[μ] μ[f | ⨅ n, m n] := by
  have hleInf : (⨅ n, m n) ≤ m0 := (iInf_le m 0).trans (hle 0)
  have hfi : Integrable f μ := memLp_one_iff_integrable.mp
    (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hgi := integrable_reverseLimit μ m hm hle hf
  have ht := (ae_tendsto_condExp μ m hm hle hf).2
  apply ae_eq_condExp_of_forall_setIntegral_eq hleInf hfi (fun _ _ _ => hgi.integrableOn)
  · intro E hE _
    have hInt := tendsto_setIntegral_of_L1' (reverseLimit μ m f)
      (Eventually.of_forall (fun _ : ℕ => integrable_condExp)) ht E
    have he (n : ℕ) : ∫ ω in E, μ[f | m n] ω ∂μ = ∫ ω in E, f ω ∂μ :=
      setIntegral_condExp (hle n) hfi ((iInf_le m n) _ hE)
    have hConst : Tendsto (fun n : ℕ => ∫ ω in E, μ[f | m n] ω ∂μ)
        atTop (𝓝 (∫ ω in E, f ω ∂μ)) := by simp only [he]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hInt hConst
  · exact (stronglyMeasurable_reverseLimit μ m hm f).aestronglyMeasurable

/-- Downward conditional expectations converge almost surely to the intersection conditional expectation. -/
theorem ae_tendsto_condExp_iInf {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | m n] ω) atTop (𝓝 (μ[f | ⨅ n, m n] ω)) := by
  filter_upwards [(ae_tendsto_condExp μ m hm hle hf).1,
    reverseLimit_ae_eq_condExp_iInf μ m hm hle hf] with ω ht he
  exact he ▸ ht

theorem tendsto_L1_condExp_iInf {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace Ω) (hm : Antitone m) (hle : ∀ n, m n ≤ m0)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n => eLpNorm (μ[f | m n] - μ[f | ⨅ n, m n]) 1 μ) atTop (𝓝 0) := by
  have he := reverseLimit_ae_eq_condExp_iInf μ m hm hle hf
  have he' (n : ℕ) : eLpNorm (μ[f | m n] - μ[f | ⨅ n, m n]) 1 μ =
      eLpNorm (μ[f | m n] - reverseLimit μ m f) 1 μ :=
    eLpNorm_congr_ae (EventuallyEq.rfl.sub he.symm)
  simpa only [he'] using (ae_tendsto_condExp μ m hm hle hf).2

end OV.Reverse
