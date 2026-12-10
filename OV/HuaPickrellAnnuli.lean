module
public import OV.HuaPickrellIntensityBound
public import ISDE.HuaPickrellInfiniteRows
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace OV.Main
open ISDE OrbitalBeta.Draft

noncomputable def hpRadius (n : ℕ) : ℝ := (((n : ℝ)+1)^2)⁻¹
noncomputable def hpAnnulus (n : ℕ) : Set ℝ :=
  Icc (-(hpRadius n)) (-(hpRadius (n+1))) ∪ Icc (hpRadius (n+1)) (hpRadius n)

theorem hpRadius_pos (n : ℕ) : 0<hpRadius n := by unfold hpRadius; positivity

theorem hpRadius_eq (n : ℕ) : hpRadius n = (((n : ℝ)+1)^2)⁻¹ := rfl

theorem hpRadius_antitone : Antitone hpRadius := by
  intro m n hmn
  rw [hpRadius_eq, hpRadius_eq]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) 2

theorem hpRadius_le_one (n : ℕ) : hpRadius n≤1 := by
  have hh := hpRadius_antitone (Nat.zero_le n)
  simpa [hpRadius] using hh

theorem hpAnnulus_compact (n : ℕ) : IsCompact (hpAnnulus n) := isCompact_Icc.union isCompact_Icc

theorem hpAnnulus_mem {n : ℕ} {x : ℝ} :
    x ∈ hpAnnulus n ↔ hpRadius (n+1)≤|x| ∧ |x|≤hpRadius n := by
  simp only [hpAnnulus, mem_union, mem_Icc]
  rw [abs_le, le_abs]
  constructor
  · rintro (h | h)
    · exact ⟨Or.inr (by linarith [h.2]), ⟨h.1, by linarith [hpRadius_pos n, hpRadius_pos (n+1)]⟩⟩
    · exact ⟨Or.inl h.1, ⟨by linarith [hpRadius_pos n, hpRadius_pos (n+1)], h.2⟩⟩
  · rintro ⟨h, hx⟩
    rcases h with h | h
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, by linarith⟩

theorem hpAnnulus_punctured (n : ℕ) : hpAnnulus n ⊆ huaPickrellPointSpace := by
  intro x hx
  have hh := hpAnnulus_mem.mp hx
  change x≠0
  intro he
  subst x
  simp only [abs_zero] at hh
  linarith [hpRadius_pos (n+1)]

theorem hpAnnulus_volume (n : ℕ) :
    volume.real (hpAnnulus n) ≤ 2*(hpRadius n-hpRadius (n+1)) := by
  have hle := hpRadius_antitone (Nat.le_succ n)
  have hh := measureReal_union_le (μ := (volume : Measure ℝ))
    (Icc (-(hpRadius n)) (-(hpRadius (n+1)))) (Icc (hpRadius (n+1)) (hpRadius n))
  simpa only [Real.volume_real_Icc, neg_sub_neg,
    max_eq_left (sub_nonneg.mpr hle), hpAnnulus, two_mul] using hh

theorem hp_annulus_algebra (C : ℝ) (hC : 0≤C) (n : ℕ) :
    C/(hpRadius (n+1))^2 * (2*(hpRadius n-hpRadius (n+1))) ≤ 24*C*((n : ℝ)+1) := by
  let t : ℝ := (n : ℝ)+1
  have ht : 1≤t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht0 : 0<t := by linarith
  have ht1 : 0<t+1 := by linarith
  have he : C/(hpRadius (n+1))^2 * (2*(hpRadius n-hpRadius (n+1))) =
      2*C*(2*t+1)*((t+1)^2/t^2) := by
    simp only [hpRadius_eq, Nat.cast_add, Nat.cast_one]
    dsimp [t]
    field_simp
    ring
  rw [he]
  have hrat : (t+1)^2/t^2≤4 := by
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
    nlinarith
  calc
    _ ≤ 2*C*(3*t)*4 := by gcongr <;> linarith
    _ = _ := by dsimp [t]; ring

theorem hp_annulus_mean_bound (s : ℝ) {C : ℝ} (hC : 0≤C)
    (hbound : ∀ x : ℝ, x≠0 → |x|≤1 → huaPickrellBesselKernel s x x≤C/x^2) (n : ℕ) :
    (∫ x in hpAnnulus n, huaPickrellBesselKernel s x x) ≤ 24*C*((n : ℝ)+1) := by
  let W := hpAnnulus n
  have hW := hpAnnulus_compact n
  have hp := hpAnnulus_punctured n
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict W) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hW.measure_lt_top⟩
  have hdiag : ContinuousOn (fun x => huaPickrellBesselKernel s x x) W :=
    (continuousOn_huaPickrellBesselKernel s).comp
      (continuous_id.prodMk continuous_id).continuousOn (fun x hx => ⟨hp hx, hp hx⟩)
  have hi := hdiag.integrableOn_compact (μ := (volume : Measure ℝ)) hW
  have hh : ∀ x ∈ W, huaPickrellBesselKernel s x x≤C/(hpRadius (n+1))^2 := by
    intro x hx
    have hx' := hpAnnulus_mem.mp hx
    apply (hbound x (hp hx) (hx'.2.trans (hpRadius_le_one n))).trans
    apply div_le_div_of_nonneg_left hC (sq_pos_of_pos (hpRadius_pos (n+1)))
    simpa only [sq_abs] using pow_le_pow_left₀ (hpRadius_pos (n+1)).le hx'.1 2
  calc
    _ ≤ ∫ _x in W, C/(hpRadius (n+1))^2 :=
      integral_mono_ae hi (integrable_const _) (by
        filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
        exact hh x hx)
    _ = C/(hpRadius (n+1))^2 * volume.real W := by simp [integral_const, mul_comm]
    _ ≤ C/(hpRadius (n+1))^2 * (2*(hpRadius n-hpRadius (n+1))) := by
      exact mul_le_mul_of_nonneg_left (hpAnnulus_volume n) (by positivity)
    _ ≤ _ := hp_annulus_algebra C hC n

/-- The entire annulus is controlled, so this covers every intervening
cutoff, including cutoffs passing through a repeated root. -/
noncomputable def hpAnnulusError (n : ℕ) (ω : Omega) : ℝ :=
  hpRadius n * (huaPickrellWindowCount (hpAnnulus n) ω).toReal

theorem hp_count_measurable (n : ℕ) : Measurable (huaPickrellWindowCount (hpAnnulus n)) :=
  Measurable.tsum fun i => (measurable_const.indicator (hpAnnulus_compact n).measurableSet).comp
    (measurable_huaPickrellSignedPoint i)

theorem hp_count_eq_card (n : ℕ) (ω : Omega) :
    huaPickrellWindowCount (hpAnnulus n) ω =
      ((huaPickrellActiveLabels (hpAnnulus_compact n) (hpAnnulus_punctured n) ω).card : ℝ≥0∞) := by
  classical
  let S := huaPickrellActiveLabels (hpAnnulus_compact n) (hpAnnulus_punctured n) ω
  unfold huaPickrellWindowCount
  rw [tsum_eq_sum (s := S)]
  · have he (i : ℕ ⊕ ℕ) (hi : i ∈ S) :
        hp_HuaPickrellInfiniteRows_windowMark (hpAnnulus n) ω i = 1 := by
      exact indicator_of_mem ((mem_huaPickrellActiveLabels _ _ ω i).mp hi) _
    simp only [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  · intro i hi
    apply indicator_of_notMem
    exact fun hx => hi ((mem_huaPickrellActiveLabels _ _ ω i).mpr hx)

theorem hp_count_square_bound {s : ℝ} {μ : Measure Omega} [IsProbabilityMeasure μ]
    (hμ : IsHuaPickrellDeterminantal s μ) {C : ℝ} (hC : 0≤C)
    (hbound : ∀ x : ℝ, x≠0 → |x|≤1 → huaPickrellBesselKernel s x x≤C/x^2) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((hpAnnulusError n ω)^2) ∂μ) ≤
      ENNReal.ofReal (((24*C)+(24*C)^2)*(1/((n : ℝ)+1)^2)) := by
  let X := fun ω : Omega => (huaPickrellWindowCount (hpAnnulus n) ω).toReal
  let m := ∫ x in hpAnnulus n, huaPickrellBesselKernel s x x
  let k := 24*C
  let t := (n : ℝ)+1
  have ht : 1≤t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht0 : 0<t := by linarith
  obtain ⟨hLp, hmean, hvar⟩ := hμ.windowCount_moments (hpAnnulus_compact n) (hpAnnulus_punctured n)
  have hm0 : 0≤m := by dsimp [m]; rw [← hmean]; exact integral_nonneg fun ω => ENNReal.toReal_nonneg
  have hm := hp_annulus_mean_bound s hC hbound n
  change m≤k*t at hm
  have hk : 0≤k := by dsimp [k]; positivity
  have hsq : (∫ ω, (X ω)^2 ∂μ)≤m+m^2 := by
    rw [variance_eq_sub hLp, hmean] at hvar
    change (∫ ω, (X ω)^2 ∂μ)-m^2≤m at hvar
    linarith
  have hi : Integrable (fun ω => (X ω)^2) μ := hLp.integrable_sq
  have he : (fun ω => (hpAnnulusError n ω)^2) = fun ω => (hpRadius n)^2*(X ω)^2 := by
    funext ω
    exact mul_pow _ _ _
  have hI : Integrable (fun ω => (hpAnnulusError n ω)^2) μ := by rw [he]; exact hi.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all μ fun ω => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [he, integral_const_mul]
  have hh : m+m^2≤k*t+(k*t)^2 := add_le_add hm (pow_le_pow_left₀ hm0 hm 2)
  calc
    _ ≤ (hpRadius n)^2*(k*t+(k*t)^2) :=
      mul_le_mul_of_nonneg_left (hsq.trans hh) (sq_nonneg _)
    _ ≤ (k+k^2)*(1/t^2) := by
      rw [hpRadius_eq]
      change ((t^2)⁻¹)^2*(k*t+(k*t)^2)≤(k+k^2)*(1/t^2)
      apply (mul_le_mul_iff_right₀ (pow_pos ht0 4)).mp
      field_simp
      nlinarith [mul_nonneg hk (mul_nonneg ht0.le (sub_nonneg.mpr ht))]

theorem hp_annulusError_tendsto {s : ℝ} {μ : Measure Omega} [IsProbabilityMeasure μ]
    (hμ : IsHuaPickrellDeterminantal s μ) (hs : (-1/2 : ℝ)<s) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => hpAnnulusError n ω) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := huaPickrell_intensity_bound s hs
  apply ae_tendsto_of_principalValue_l2_bound (fun n => hpAnnulusError n) (fun _ => 0)
    ((24*C)+(24*C)^2)
  · intro n
    exact (((hp_count_measurable n).ennreal_toReal.const_mul _).sub measurable_const).aemeasurable
  · intro n
    simpa only [sub_zero] using hp_count_square_bound hμ hC hbound n

end OV.Main
