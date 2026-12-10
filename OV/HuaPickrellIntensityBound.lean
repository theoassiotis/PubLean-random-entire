module
public import OV.HuaPickrellIdentification
public import CauchyMoments.BesselProductIntegrability
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set
open scoped Topology
namespace OV.Main
open ISDE CauchyMoments

/-- The positive-order energy estimate, extended over the compact initial interval. -/
theorem bessel_sq_bound_ge_one_pos (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 1≤t → t*(realBesselJ a t)^2≤C := by
  obtain ⟨R,C,hR,hC,hbound⟩ := exists_realBesselJ_sq_bound_infty a ha
  have hc : ContinuousOn (fun t : ℝ => t*(realBesselJ a t)^2) (Icc 1 R) :=
    continuousOn_id.mul (((continuousOn_realBesselJ a).mono
      (fun (t : ℝ) (ht : t ∈ Icc (1 : ℝ) R) => by change 0<t; linarith [ht.1])).pow 2)
  obtain ⟨D,hD⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max C D, hC.trans (le_max_left _ _), fun t ht => ?_⟩
  rcases le_total t R with h | h
  · exact (hD (mem_image_of_mem _ ⟨ht,h⟩)).trans (le_max_right _ _)
  · exact (hbound t h).trans (le_max_left _ _)

/-- The adjacent-order recurrence covers the remaining orders a>-1. -/
theorem bessel_sq_bound_ge_one (a : ℝ) (ha : -1<a) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 1≤t → t*(realBesselJ a t)^2≤C := by
  obtain ⟨C,hC,hc⟩ := bessel_sq_bound_ge_one_pos (a+1) (by linarith)
  obtain ⟨D,hD,hd⟩ := bessel_sq_bound_ge_one_pos (a+2) (by linarith)
  refine ⟨8*(a+1)^2*C+2*D, by positivity, fun t ht => ?_⟩
  have ht0 : 0<t := by linarith
  have hf := besselJ_recurrence_real_full a t ha ht0
  have hg := hc t ht
  have hh := hd t ht
  have hi : (t⁻¹)^2≤1 := by
    have hp : 0≤t⁻¹ := inv_nonneg.mpr ht0.le
    have hq : t⁻¹≤1 := (inv_le_one₀ ht0).mpr ht
    nlinarith
  have he : t*(realBesselJ a t)^2 ≤
      8*(a+1)^2*(t⁻¹)^2*(t*(realBesselJ (a+1) t)^2)+
        2*(t*(realBesselJ (a+2) t)^2) := by
    rw [hf]
    have hh' : (2*(a+1)/t*realBesselJ (a+1) t-realBesselJ (a+2) t)^2 ≤
        2*(2*(a+1)/t*realBesselJ (a+1) t)^2+2*(realBesselJ (a+2) t)^2 := by
      nlinarith only [sq_nonneg (2*(a+1)/t*realBesselJ (a+1) t+realBesselJ (a+2) t)]
    convert mul_le_mul_of_nonneg_left hh' ht0.le using 1 <;> simp only [div_eq_mul_inv] <;> ring

  calc
    _ ≤ _ := he
    _ ≤ 8*(a+1)^2*1*C+2*D := by gcongr
    _ = _ := by ring

/-- The weighted inverse Wronskian identity does not require a moment-range
restriction on s; differentiability on the positive half-line suffices. -/
theorem hp_weighted_inverse_wronskian (f g : ℝ → ℝ) (a b x : ℝ) (hx : 0<x)
    (hf : DifferentiableAt ℝ f x⁻¹) (hg : DifferentiableAt ℝ g x⁻¹) :
    let P := fun t : ℝ => a*t^(-(1/2:ℝ))*f t⁻¹
    let Q := fun t : ℝ => b*t^(-(1/2:ℝ))*g t⁻¹
    Q x*deriv P x-deriv Q x*P x=
      a*b/x^3*(deriv g x⁻¹*f x⁻¹-g x⁻¹*deriv f x⁻¹) := by
  have hw := (hasDerivAt_id x).rpow_const (p := -(1/2:ℝ)) (Or.inl hx.ne')
  have hi := hasDerivAt_inv hx.ne'
  have hp := ((hw.const_mul a).mul (hf.hasDerivAt.comp x hi)).deriv
  have hq := ((hw.const_mul b).mul (hg.hasDerivAt.comp x hi)).deriv
  have hsquare : (x^(-(1/2:ℝ)))^2=x⁻¹ := by
    rw [←Real.rpow_two,←Real.rpow_mul hx.le]
    rw [show (-(1/2:ℝ))*2=(-1:ℝ) by ring,Real.rpow_neg_one]
  change deriv (fun t : ℝ => a*t^(-(1/2:ℝ))*f t⁻¹) x=_ at hp
  change deriv (fun t : ℝ => b*t^(-(1/2:ℝ))*g t⁻¹) x=_ at hq
  dsimp only
  rw [hp,hq]
  calc
    _ = a*b*(x^(-(1/2:ℝ)))^2/x^2*(deriv g x⁻¹*f x⁻¹-g x⁻¹*deriv f x⁻¹) := by dsimp; ring
    _ = _ := by rw [hsquare]; field_simp

theorem hp_density_wronskian (s x : ℝ) (hs : (-1/2 : ℝ)<s) (hx : 0<x) :
    huaPickrellBesselKernel s x x = besselDensityWronskian s x⁻¹/(2*x^3) := by
  rw [huaPickrellBesselKernel_diagonal_eq_limitingCauchyBesselDensity s x hx]
  have hw := hp_weighted_inverse_wronskian (realBesselJ (s-1/2)) (realBesselJ (s+1/2))
    ((2:ℝ)^(2*s-1/2)*Real.Gamma (s+1/2))
    ((2:ℝ)^(2*s+1/2)*Real.Gamma (s+3/2)) x hx
    (hasDerivAt_realBesselJ _ _ (inv_pos.mpr hx)).differentiableAt
    (hasDerivAt_realBesselJ _ _ (inv_pos.mpr hx)).differentiableAt
  change besselLimitQ s x*deriv (besselLimitP s) x-deriv (besselLimitQ s) x*besselLimitP s x=_ at hw
  have hc := huaPickrellBesselCoefficient_mul_factors s (by linarith)
  unfold limitingCauchyBesselDensity
  rw [hw]
  have hcoeff : Real.Gamma (s+1)^2/(Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2)) =
      huaPickrellBesselCoefficient s := by unfold huaPickrellBesselCoefficient; ring
  rw [hcoeff]
  change huaPickrellBesselCoefficient s * (_ / x^3 * besselDensityWronskian s x⁻¹) = _
  calc
    _ = (huaPickrellBesselCoefficient s *
      ((2:ℝ)^(2*s-1/2)*Real.Gamma (s+1/2)) *
      ((2:ℝ)^(2*s+1/2)*Real.Gamma (s+3/2))) * besselDensityWronskian s x⁻¹ / x^3 := by ring
    _ = _ := by rw [hc]; ring

theorem hp_wronskian_bound (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 1≤t → |besselDensityWronskian s t|≤C/t := by
  obtain ⟨A,hA,ha⟩ := bessel_sq_bound_ge_one (s-1/2) (by linarith)
  obtain ⟨B,hB,hb⟩ := bessel_sq_bound_ge_one (s+1/2) (by linarith)
  refine ⟨(1+|s|)*(A+B), by positivity, fun t ht => ?_⟩
  have ht0 : 0<t := by linarith
  have hd1 := (hasDerivAt_realBesselJ (s-1/2) t ht0).deriv
  have hd2 := (hasDerivAt_realBesselJ (s+1/2) t ht0).deriv
  have hr := besselJ_recurrence_real_full (s-1/2) t (by linarith) ht0
  have he : besselDensityWronskian s t =
      (realBesselJ (s-1/2) t)^2+(realBesselJ (s+1/2) t)^2 -
        2*s/t*realBesselJ (s-1/2) t*realBesselJ (s+1/2) t := by
    unfold besselDensityWronskian
    rw [hd1,hd2]
    simp only [show s-1/2+1=s+1/2 by ring, show s+1/2+1=s-1/2+2 by ring] at *
    have hr' : realBesselJ (s-1/2+2) t =
      2*(s+1/2)/t*realBesselJ (s+1/2) t-realBesselJ (s-1/2) t := by linarith [hr]
    rw [hr']
    ring
  have hpair : 2*|realBesselJ (s-1/2) t*realBesselJ (s+1/2) t| ≤
      (realBesselJ (s-1/2) t)^2+(realBesselJ (s+1/2) t)^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|realBesselJ (s-1/2) t|-|realBesselJ (s+1/2) t|),
      sq_abs (realBesselJ (s-1/2) t), sq_abs (realBesselJ (s+1/2) t)]
  have hsum : (realBesselJ (s-1/2) t)^2+(realBesselJ (s+1/2) t)^2≤(A+B)/t := by
    apply (le_div_iff₀ ht0).mpr
    nlinarith [ha t ht, hb t ht]
  rw [he]
  calc
    _ ≤ (realBesselJ (s-1/2) t)^2+(realBesselJ (s+1/2) t)^2+
      2*|s|/t*|realBesselJ (s-1/2) t*realBesselJ (s+1/2) t| := by
        have hh := abs_sub ((realBesselJ (s-1/2) t)^2+(realBesselJ (s+1/2) t)^2)
          (2*s/t*realBesselJ (s-1/2) t*realBesselJ (s+1/2) t)
        rw [abs_of_nonneg (show 0≤(realBesselJ (s-1/2) t)^2+(realBesselJ (s+1/2) t)^2 from
          add_nonneg (sq_nonneg _) (sq_nonneg _))] at hh
        simpa only [abs_mul, abs_div, abs_of_pos ht0, abs_of_nonneg (by norm_num : (0:ℝ)≤2),
          mul_assoc] using hh
    _ ≤ (1+|s|/t)*((realBesselJ (s-1/2) t)^2+(realBesselJ (s+1/2) t)^2) := by
      have hh := mul_le_mul_of_nonneg_left hpair (div_nonneg (abs_nonneg s) ht0.le)
      convert add_le_add_left hh ((realBesselJ (s-1/2) t)^2+(realBesselJ (s+1/2) t)^2) using 1 <;> ring
    _ ≤ (1+|s|)*( (A+B)/t) := by
      gcongr
      exact div_le_self (abs_nonneg s) ht
    _ = _ := by ring

theorem huaPickrell_intensity_bound (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, x≠0 → |x|≤1 →
      huaPickrellBesselKernel s x x ≤ C/x^2 := by
  obtain ⟨C,hC,hbound⟩ := hp_wronskian_bound s hs
  have hp (x : ℝ) (hx : 0<x) (hx1 : x≤1) :
      huaPickrellBesselKernel s x x ≤ (C/2)/x^2 := by
    rw [hp_density_wronskian s x hs hx]
    have hi : 1≤x⁻¹ := (one_le_inv₀ hx).mpr hx1
    have hh := (le_abs_self (besselDensityWronskian s x⁻¹)).trans (hbound _ hi)
    apply (div_le_iff₀ (by positivity : 0<2*x^3)).mpr
    field_simp [hx.ne'] at hh ⊢
    nlinarith
  refine ⟨C/2, by positivity, fun x hx hx1 => ?_⟩
  rcases lt_or_gt_of_ne hx with h | h
  · have hh := hp (-x) (by linarith) (by simpa only [abs_of_neg h] using hx1)
    simpa only [huaPickrellBesselKernel_neg_neg, neg_sq] using hh
  · exact hp x h (by simpa only [abs_of_pos h] using hx1)
end OV.Main
