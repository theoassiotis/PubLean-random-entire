module

public import OV.HigherOrderProducts
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Finset Set
open scoped Topology

namespace OV.Higher

theorem product_tendstoUniformlyOn {r : ℕ} (hr : 1 ≤ r)
    {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hbound : ∀ᶠ n in atTop, ∀ i : ℕ, ((i : ℝ)+1)*|a n i|^r ≤ C)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => product r (a n)) (product r b) atTop K := by
  by_cases hKe : K = ∅
  · simp [hKe, TendstoUniformlyOn]
  have : Nonempty K := by simpa only [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty] using hKe
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let S := max R 0
  have hz (z : K) : ‖(z : ℂ)‖ ≤ S :=
    (show ‖(z : ℂ)‖ ≤ R by simpa using hR z.property).trans (le_max_left _ _)
  obtain ⟨u, hu, hu0, hmajor⟩ := factor_majorant hr hC (le_max_right R 0)
  have hb (i : ℕ) : ((i : ℝ)+1)*|b i|^r ≤ C :=
    le_of_tendsto (((ha i).abs.pow r).const_mul ((i : ℝ)+1))
      (hbound.mono fun n hn => hn i)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (t : ℝ) : C(K, ℂ) := ⟨fun z => factor r ((z : ℂ)*(t : ℂ))-1,
    ((factor_entire r).continuous.comp (continuous_subtype_val.mul continuous_const)).sub
      continuous_const⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry F
    change Continuous (fun p : ℝ × K => factor r ((p.2 : ℂ)*(p.1 : ℂ))-1)
    exact ((factor_entire r).continuous.comp ((continuous_subtype_val.comp continuous_snd).mul
      (Complex.continuous_ofReal.comp continuous_fst))).sub continuous_const
  have hn : ∀ᶠ n in atTop, ∀ i, ‖F (a n i)‖ ≤ u i := by
    filter_upwards [hbound] with n hn i
    rw [ContinuousMap.norm_le _ (hu0 i)]
    exact fun z => hmajor i (a n i) z (hn i) (hz z)
  have hbF (i : ℕ) : ‖F (b i)‖ ≤ u i := by
    rw [ContinuousMap.norm_le _ (hu0 i)]
    exact fun z => hmajor i (b i) z (hb i) (hz z)
  have hbM : Multipliable (fun i => 1 + F (b i)) :=
    multipliable_one_add_of_summable (hu.of_norm_bounded (by simpa only [norm_norm] using hbF))
  have hM : ∀ᶠ n in atTop, Multipliable (fun i => 1 + F (a n i)) := by
    filter_upwards [hn] with n hn
    exact multipliable_one_add_of_summable (hu.of_norm_bounded (by simpa only [norm_norm] using hn))
  have ht := tendsto_tprod_one_add_of_dominated_convergence hu
    (fun i => hF.continuousAt.tendsto.comp (ha i)) hn
  have htU := ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, ← tendstoUniformlyOn_univ]
  apply ((tendstoUniformlyOn_univ.mpr htU).congr ?_).congr_right ?_
  · filter_upwards [hM] with n hn z _
    have he := ContinuousMap.tprod_apply hn z
    trans ∏' i, (1 + F (a n i)) z
    · exact he.symm
    · apply tprod_congr
      intro i
      change 1 + (factor r ((z : ℂ)*(a n i : ℂ))-1) = _
      ring
  · intro z _
    have he := ContinuousMap.tprod_apply hbM z
    trans ∏' i, (1 + F (b i)) z
    · exact he.symm
    · apply tprod_congr
      intro i
      change 1 + (factor r ((z : ℂ)*(b i : ℂ))-1) = _
      ring

theorem rank_difference_le {r : ℕ} {a b C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (i : ℕ)
    (ha : ((i : ℝ)+1)*a^r ≤ C) (hb : ((i : ℝ)+1)*b^r ≤ C) :
    ((i : ℝ)+1)*|a-b|^r ≤ C := by
  rcases le_total a b with h | h
  · have hd : |a-b| ≤ b := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd r) (by positivity)).trans hb
  · have hd : |a-b| ≤ a := by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd r) (by positivity)).trans ha

/-- Generalized Lemma 5.3: bounded ordered r-mass upgrades coordinate
convergence to norm convergence in l^(r+1). -/
theorem rank_lp_tendsto {r : ℕ} (hr : 1 ≤ r)
    {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha0 : ∀ n i, 0 ≤ a n i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hbound : ∀ᶠ n in atTop, ∀ i : ℕ, ((i : ℝ)+1)*(a n i)^r ≤ C)
    (hb : ∀ i : ℕ, ((i : ℝ)+1)*(b i)^r ≤ C) :
    Tendsto (fun n => ∑' i, |a n i-b i|^(r+1)) atTop (𝓝 0) := by
  let q : ℝ := ((r : ℝ)+1)/(r : ℝ)
  let u (i : ℕ) := C^q / ((i : ℝ)+1)^q
  have hq : 1 < q := by
    apply (lt_div_iff₀ (by exact_mod_cast (by omega : 0 < r) : (0 : ℝ)<r)).mpr
    linarith
  have hu : Summable u := by
    have h := ((Real.summable_one_div_nat_add_rpow 1 q).mpr hq).mul_left (C^q)
    have he (i : ℕ) : |(i : ℝ)+1| = (i : ℝ)+1 := abs_of_nonneg (by positivity)
    simpa only [u, he, mul_one_div] using h
  have hlim (i : ℕ) : Tendsto (fun n => |a n i-b i|^(r+1)) atTop (𝓝 (0 : ℝ)) := by
    simpa using ((ha i).sub_const (b i)).abs.pow (r+1)
  have hdom : ∀ᶠ n in atTop, ∀ i, ‖|a n i-b i|^(r+1)‖ ≤ u i := by
    filter_upwards [hbound] with n hn i
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    simpa only [u, q, Nat.cast_add, Nat.cast_one] using
      rank_majorant (by omega : 0 < r) hC i
        (rank_difference_le (ha0 n i) (hb0 i) i (hn i) (hb i))
  simpa using tendsto_tsum_of_dominated_convergence hu hlim hdom

theorem lemma_5_3 {r : ℕ} {hr : 2 ≤ r} {ω : ℕ → Parameters r hr} {ν : Parameters r hr}
    (h : Tendsto ω atTop (𝓝 ν)) :
    Tendsto (fun n => ∑' i, |(ω n).pos i-ν.pos i|^(r+1)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑' i, |(ω n).neg i-ν.neg i|^(r+1)) atTop (𝓝 0) := by
  have hm := Parameters.continuous_mass.tendsto ν |>.comp h
  have hb := hm.eventually_le_const (lt_add_one ν.mass)
  have hC : 0 ≤ ν.mass+1 := by linarith [ν.mass_nonneg]
  constructor
  · apply rank_lp_tendsto (by omega : 1 ≤ r) hC (fun n => (ω n).pos_nonneg) ν.pos_nonneg
      (fun i => ((Parameters.continuous_pos i).tendsto ν).comp h) _ _
    · filter_upwards [hb] with n hn i
      simpa only [abs_of_nonneg ((ω n).pos_nonneg i)] using ((ω n).pos_rank_le i).trans hn
    · intro i
      have hh := ν.pos_rank_le i
      rw [abs_of_nonneg (ν.pos_nonneg i)] at hh
      linarith
  · apply rank_lp_tendsto (by omega : 1 ≤ r) hC (fun n => (ω n).neg_nonneg) ν.neg_nonneg
      (fun i => ((Parameters.continuous_neg i).tendsto ν).comp h) _ _
    · filter_upwards [hb] with n hn i
      simpa only [abs_of_nonneg ((ω n).neg_nonneg i)] using ((ω n).neg_rank_le i).trans hn
    · intro i
      have hh := ν.neg_rank_le i
      rw [abs_of_nonneg (ν.neg_nonneg i)] at hh
      linarith

noncomputable def prefactorContinuous {r : ℕ} {hr : 2 ≤ r} (ω : Parameters r hr) : C(ℂ, ℂ) :=
  ⟨prefactor ω, by unfold prefactor; fun_prop⟩

theorem continuous_prefactorContinuous {r : ℕ} {hr : 2 ≤ r} :
    Continuous (@prefactorContinuous r hr) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Parameters r hr × ℂ =>
    Complex.exp (-∑ j : Fin r, (p.1.moment j : ℂ)*p.2^(j.val+1)/(j.val+1)))
  apply Complex.continuous_exp.comp
  apply Continuous.neg
  apply continuous_finsetSum
  intro j _
  exact ((Complex.continuous_ofReal.comp ((Parameters.continuous_moment j).comp continuous_fst)).mul
    (continuous_snd.pow _)).div_const _

theorem E_tendstoLocallyUniformlyOn {r : ℕ} {hr : 2 ≤ r}
    {ω : ℕ → Parameters r hr} {ν : Parameters r hr} (h : Tendsto ω atTop (𝓝 ν)) :
    TendstoLocallyUniformlyOn (fun n => E (ω n)) (E ν) atTop univ := by
  have hm := Parameters.continuous_mass.tendsto ν |>.comp h
  have hb := hm.eventually_le_const (lt_add_one ν.mass)
  have hC : 0 ≤ ν.mass+1 := by linarith [ν.mass_nonneg]
  have hp : TendstoLocallyUniformlyOn (fun n => product r (ω n).pos)
      (product r ν.pos) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    apply product_tendstoUniformlyOn (by omega : 1 ≤ r) hC
      (fun i => ((Parameters.continuous_pos i).tendsto ν).comp h) _ hK
    filter_upwards [hb] with n hn i
    exact ((ω n).pos_rank_le i).trans hn
  have hn : TendstoLocallyUniformlyOn (fun n => product r (fun i => -(ω n).neg i))
      (product r (fun i => -ν.neg i)) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    apply product_tendstoUniformlyOn (by omega : 1 ≤ r) hC
      (fun i => (((Parameters.continuous_neg i).tendsto ν).comp h).neg) _ hK
    filter_upwards [hb] with n hn i
    simpa only [abs_neg, Function.comp_apply] using ((ω n).neg_rank_le i).trans hn
  have hf : TendstoLocallyUniformlyOn (fun n => prefactor (ω n)) (prefactor ν) atTop univ := by
    have ht := continuous_prefactorContinuous.tendsto ν |>.comp h
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht) K hK
  have hpc : ContinuousOn (product r ν.pos) univ :=
    (product_entire (by omega : 1 ≤ r) ν.mass_nonneg ν.pos_rank_le).continuous.continuousOn
  have hnc : ContinuousOn (product r (fun i => -ν.neg i)) univ :=
    (product_entire (by omega : 1 ≤ r) ν.mass_nonneg
      (fun i => by simpa only [abs_neg] using ν.neg_rank_le i)).continuous.continuousOn
  have hfc : ContinuousOn (prefactor ν) univ := (prefactorContinuous ν).continuous.continuousOn
  exact (hf.fun_mul₀ hp hfc hpc).fun_mul₀ hn (hfc.mul hpc) hnc

noncomputable def EContinuous {r : ℕ} {hr : 2 ≤ r} (ω : Parameters r hr) : C(ℂ, ℂ) :=
  ⟨E ω, (E_entire ω).continuous⟩

theorem continuous_EContinuous {r : ℕ} {hr : 2 ≤ r} : Continuous (@EContinuous r hr) := by
  apply continuous_iff_seqContinuous.mpr
  intro ω ν h
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
    (E_tendstoLocallyUniformlyOn h) K (subset_univ K) hK

end OV.Higher
