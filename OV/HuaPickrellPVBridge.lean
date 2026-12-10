module
public import OV.HuaPickrellAnnuli
public import OV.Proposition57
public import Mathlib.Topology.Algebra.Order.Floor
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology
namespace OV.Main
open ISDE OrbitalBeta.Draft OrbitalBeta.Foundations

noncomputable def hpTraceTest (r x : ℝ) : ℝ := if r < |x| then x else 0

theorem hpTraceTest_summable (ω : Omega) {r : ℝ} (hr : 0<r) :
    Summable (fun i : ℕ ⊕ ℕ => hpTraceTest r (huaPickrellSignedPoint ω i)) := by
  have hs := summable_boundary_point_tests ω (hpTraceTest r)
    ⟨r, hr, fun x hx => if_neg (not_lt.mpr hx.le)⟩
  exact Summable.sum _ hs.1 hs.2

theorem hpCutoff_eq_signed_tsum (ω : Omega) {r : ℝ} (hr : 0<r) :
    huaPickrellPrincipalValueCutoff r ω =
      ∑' i : ℕ ⊕ ℕ, hpTraceTest r (huaPickrellSignedPoint ω i) := by
  have hs := summable_boundary_point_tests ω (hpTraceTest r)
    ⟨r, hr, fun x hx => if_neg (not_lt.mpr hx.le)⟩
  rw [Summable.tsum_sum
    (f := fun i : ℕ ⊕ ℕ => hpTraceTest r (huaPickrellSignedPoint ω i)) hs.1 hs.2]
  have he (i : ℕ) : hpTraceTest r (-ω.alphaMinus i) =
      -(if r<ω.alphaMinus i then ω.alphaMinus i else 0) := by
    simp only [hpTraceTest, abs_neg, abs_of_nonneg (ω.minus_nonneg i)]
    split_ifs <;> simp
  change huaPickrellPrincipalValueCutoff r ω =
    (∑' i, hpTraceTest r (ω.alphaPlus i)) + ∑' i, hpTraceTest r (-ω.alphaMinus i)
  simp_rw [he]
  simp only [huaPickrellPrincipalValueCutoff, hpTraceTest, abs_of_nonneg (ω.plus_nonneg _)]
  rw [tsum_neg, sub_eq_add_neg]

theorem hpTraceTest_variation {n : ℕ} {r : ℝ}
    (hr : hpRadius (n+1)≤r) (hru : r≤hpRadius n) (x : ℝ) :
    |hpTraceTest r x-hpTraceTest (hpRadius n) x| ≤
      (hpAnnulus n).indicator (fun _ => hpRadius n) x := by
  by_cases hx : x∈hpAnnulus n
  · rw [indicator_of_mem hx]
    have hh := hpAnnulus_mem.mp hx
    unfold hpTraceTest
    split_ifs <;> simp only [sub_self, abs_zero, sub_zero, zero_sub, abs_neg]
    all_goals first | exact (hpRadius_pos n).le | exact hh.2
  · rw [indicator_of_notMem hx]
    have hn : ¬ (hpRadius (n+1)≤|x| ∧ |x|≤hpRadius n) :=
      fun h => hx (hpAnnulus_mem.mpr h)
    unfold hpTraceTest
    split_ifs <;> simp only [sub_self, abs_zero, sub_zero, zero_sub, abs_neg]
    all_goals first | exact le_refl _ | (exfalso; apply hn; constructor <;> linarith)

theorem hp_cutoff_variation (ω : Omega) {n : ℕ} {r : ℝ}
    (hr : hpRadius (n+1)≤r) (hru : r≤hpRadius n) :
    |huaPickrellPrincipalValueCutoff r ω-huaPickrellPrincipalValueCutoff (hpRadius n) ω| ≤
      hpAnnulusError n ω := by
  classical
  have hr0 : 0<r := (hpRadius_pos _).trans_le hr
  let S := huaPickrellActiveLabels (hpAnnulus_compact n) (hpAnnulus_punctured n) ω
  let f (i : ℕ ⊕ ℕ) := hpTraceTest r (huaPickrellSignedPoint ω i)-
    hpTraceTest (hpRadius n) (huaPickrellSignedPoint ω i)
  rw [hpCutoff_eq_signed_tsum ω hr0, hpCutoff_eq_signed_tsum ω (hpRadius_pos n),
    ← (hpTraceTest_summable ω hr0).tsum_sub (hpTraceTest_summable ω (hpRadius_pos n))]
  have hzero (i : ℕ ⊕ ℕ) (hi : i∉S) : f i=0 := by
    have hnot : huaPickrellSignedPoint ω i ∉ hpAnnulus n :=
      fun h => hi ((mem_huaPickrellActiveLabels _ _ ω i).mpr h)
    have hh := hpTraceTest_variation hr hru (huaPickrellSignedPoint ω i)
    rw [indicator_of_notMem hnot] at hh
    exact abs_nonpos_iff.mp hh
  change |∑' i, f i|≤_
  rw [tsum_eq_sum hzero]
  calc
    _ ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, hpRadius n := sum_le_sum fun i hi => by
      have hh := hpTraceTest_variation hr hru (huaPickrellSignedPoint ω i)
      rwa [indicator_of_mem ((mem_huaPickrellActiveLabels _ _ ω i).mp hi)] at hh
    _ = hpAnnulusError n ω := by
      simp [hpAnnulusError, hp_count_eq_card, S, mul_comm]

theorem hpRadius_floor_bounds {R : ℝ} (hR : 0≤R) :
    hpRadius (⌊R⌋₊+1)≤((R+1)^2)⁻¹ ∧ ((R+1)^2)⁻¹≤hpRadius ⌊R⌋₊ := by
  have hL := Nat.floor_le hR
  have hU := Nat.lt_floor_add_one R
  simp only [hpRadius_eq, Nat.cast_add, Nat.cast_one]
  constructor
  · apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith
  · apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith

theorem hp_pv_real_of_scheduled (ω : Omega)
    (hs : HuaPickrellPrincipalValueExact ω)
    (ha : Tendsto (fun n => hpAnnulusError n ω) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => huaPickrellPrincipalValueCutoff (((R+1)^2)⁻¹) ω)
      atTop (𝓝 ω.gamma1) := by
  have hn : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop := (show Monotone (Nat.floor : ℝ → ℕ) from fun a b hab => Nat.floor_mono hab).tendsto_atTop_atTop
    (fun b => ⟨(b : ℝ), by simp⟩)
  have hseq : Tendsto (fun R : ℝ => huaPickrellPrincipalValueCutoff (hpRadius ⌊R⌋₊) ω)
      atTop (𝓝 ω.gamma1) := by
    exact hs.comp hn
  have herr : Tendsto (fun R : ℝ => hpAnnulusError ⌊R⌋₊ ω) atTop (𝓝 0) := ha.comp hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun R => huaPickrellPrincipalValueCutoff (hpRadius ⌊R⌋₊) ω-hpAnnulusError ⌊R⌋₊ ω)
    (h := fun R => huaPickrellPrincipalValueCutoff (hpRadius ⌊R⌋₊) ω+hpAnnulusError ⌊R⌋₊ ω)
    (by simpa using hseq.sub herr) (by simpa using hseq.add herr)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hh := hp_cutoff_variation ω (hpRadius_floor_bounds hR).1 (hpRadius_floor_bounds hR).2
    linarith [(abs_le.mp hh).1]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hh := hp_cutoff_variation ω (hpRadius_floor_bounds hR).1 (hpRadius_floor_bounds hR).2
    linarith [(abs_le.mp hh).2]

/-- The exact same strict principal value, now along all real radii. -/
theorem huaPickrell_core_principalValue (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∀ᵐ ω ∂(huaPickrellCoreBoundaryLaw (s : ℂ) (by simpa using hs) : Measure Omega),
      Tendsto (fun R : ℝ => huaPickrellPrincipalValueCutoff ((R^2)⁻¹) ω)
        atTop (𝓝 ω.gamma1) := by
  have hdet := huaPickrell_determinantal_identification s hs
  have hAnn := hp_annulusError_tendsto hdet hs
  have hPV := ae_huaPickrellBoundaryPrincipalValueExact_of_smallSquareBound s hs
    (huaPickrellFiniteSmallSquareBound (s : ℂ) (by simpa using hs))
  filter_upwards [hAnn, hPV] with ω hA hP
  have hsub : Tendsto (fun R : ℝ => R-1) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b+1, fun R hR => by linarith⟩
  have ht := (hp_pv_real_of_scheduled ω hP hA).comp hsub
  simpa only [Function.comp_def, sub_add_cancel] using ht

theorem rootCutoff_sum_eq_tsum {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2)) (R : ℝ) :
    (∑ i ∈ rootCutoff ha R, a i.val) =
      ∑' i, if cutoffThreshold R<a i then a i else 0 := by
  classical
  let f (i : ℕ) := if cutoffThreshold R<a i then a i else 0
  have hs : Function.support f ⊆ {i | a i≠0} := by
    intro i hi he
    simp only [Function.mem_support, f, he, ite_self] at hi
    exact hi rfl
  rw [← tsum_subtype_eq_of_support_subset hs]
  change (∑ i ∈ rootCutoff ha R, a i.val) = ∑' i : NonzeroIndex a, f i.val
  rw [tsum_eq_sum (s := rootCutoff ha R)]
  · exact Finset.sum_congr rfl (fun i hi => by
      dsimp [f]
      rw [if_pos ((mem_rootCutoff ha R i).mp hi)])
  · intro i hi
    exact if_neg (fun h => hi ((mem_rootCutoff ha R i).mpr h))

theorem pvSum_eq_core_cutoff (p : OV.Parameters) (R : ℝ) :
    pvSum p R = huaPickrellPrincipalValueCutoff (cutoffThreshold R)
      (OrbitalBetaRandomEntire.ofParameters p) := by
  rw [pvSum, rootCutoff_sum_eq_tsum, rootCutoff_sum_eq_tsum]
  rfl

/-- Full real-cutoff PV and gamma2=0 for the prescribed native beta=2 law.
The scheduled result is an input proved by the imported ISDE code; its
extension to all real cutoffs has been discharged above. -/
theorem huaPickrell_boundary_principalValue (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∀ᵐ p ∂(huaPickrellBoundaryLaw (s : ℂ) (by simpa using hs) : Measure OV.Parameters),
      Tendsto (pvSum p) atTop (𝓝 p.gamma1) ∧ p.gamma2=0 := by
  have hp := huaPickrell_core_principalValue s hs
  rw [huaPickrellCoreBoundaryLaw, ProbabilityMeasure.toMeasure_map] at hp
  have hpn := (Measure.tendsto_ae_map OrbitalBetaRandomEntire.measurable_ofParameters.aemeasurable).eventually hp
  filter_upwards [hpn, huaPickrell_boundary_gaussian_zero (s : ℂ) (by simpa using hs)] with p hP hG
  refine ⟨hP.congr' ?_, hG⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [pvSum_eq_core_cutoff, cutoffThreshold_of_one_le hR, inv_pow]

/-- The explicit principal-value product formula for every real s>-1/2,
with its coefficients distributed according to the proved signed Bessel law. -/
theorem huaPickrell_boundary_pvProduct (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∀ᵐ p ∂(huaPickrellBoundaryLaw (s : ℂ) (by simpa using hs) : Measure OV.Parameters),
      ∀ z : ℂ, Tendsto (fun R : ℝ => pvProduct p R z) atTop (𝓝 (OV.E p z)) := by
  filter_upwards [huaPickrell_boundary_principalValue s hs] with p hp
  exact (proposition_5_7 p).mpr hp

/-- Same-law beta=2 HP assembly: literal determinant convergence and the
full real-radius PV product on one almost-sure matrix event. -/
theorem huaPickrell_pv_convergence (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∃ ω : MatrixModel.InfiniteHermitian → OV.Parameters, Measurable ω ∧
      (Ensembles.canonicalHuaPickrellMatrixLaw ⟨(s : ℂ), by change -(1/2 : ℝ)<s; linarith⟩).map ω =
        huaPickrellBoundaryLaw (s : ℂ) (by simpa using hs) ∧
      ∀ᵐ A ∂(Ensembles.canonicalHuaPickrellMatrixLaw ⟨(s : ℂ), by change -(1/2 : ℝ)<s; linarith⟩ :
        Measure MatrixModel.InfiniteHermitian),
        (∀ z : ℂ, Tendsto (fun R : ℝ => pvProduct (ω A) R z) atTop (𝓝 (OV.E (ω A) z))) ∧
        ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn
          (fun (N : ℕ) (z : ℂ) => Matrix.det (1-(z/(N : ℂ)) • (MatrixModel.corner N A).val))
          (OV.E (ω A)) atTop K := by
  obtain ⟨ω,hω,hlaw,hc⟩ := huaPickrell_identified_convergence (s : ℂ) (by simpa using hs)
  refine ⟨ω,hω,hlaw,?_⟩
  have hP : ∀ᵐ A ∂(Ensembles.canonicalHuaPickrellMatrixLaw ⟨(s : ℂ), by change -(1/2 : ℝ)<s; linarith⟩ :
      Measure MatrixModel.InfiniteHermitian),
      ∀ z : ℂ, Tendsto (fun R : ℝ => pvProduct (ω A) R z) atTop (𝓝 (OV.E (ω A) z)) :=
    (Measure.tendsto_ae_map hω.aemeasurable).eventually (by
      rw [← ProbabilityMeasure.toMeasure_map, hlaw]
      exact huaPickrell_boundary_pvProduct s hs)
  filter_upwards [hP,hc] with A hA hC
  exact ⟨hA,hC.2⟩

end OV.Main
