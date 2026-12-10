module

public import OV.ExponentialVariation
public import OV.Tail

/-! The parameter space and explicit entire-function formula of Remark 5.5.
Index j : Fin r stores the paper's delta_(j+1). The negative counterterms
use -alphaMinus; the printed alphaPlus in that product is a source typo.
The r=2 specialization will be identified with the original E, not a new law.
-/

@[expose] public section
set_option autoImplicit false

open Filter Finset Set
open scoped Topology

namespace OV.Higher

/-- The first r logarithmic counterterms. The Taylor expression is a
polynomial; an explicit power-sum identity is proved below. -/
noncomputable def counterterm (r : ℕ) (w : ℂ) : ℂ :=
  -Complex.logTaylor (r + 1) (-w)

/-- The Weierstrass factor with r counterterms (genus r). -/
noncomputable def factor (r : ℕ) (w : ℂ) : ℂ :=
  (1 - w) * Complex.exp (counterterm r w)

structure Parameters (r : ℕ) (hr : 2 ≤ r) where
  pos : ℕ → ℝ
  neg : ℕ → ℝ
  moment : Fin r → ℝ
  pos_nonneg : ∀ i, 0 ≤ pos i
  neg_nonneg : ∀ i, 0 ≤ neg i
  pos_ordered : Antitone pos
  neg_ordered : Antitone neg
  pos_summable : Summable (fun i => (pos i) ^ r)
  neg_summable : Summable (fun i => (neg i) ^ r)
  mass_le : (∑' i, (pos i) ^ r) + (∑' i, (neg i) ^ r) ≤
    moment ⟨r - 1, by omega⟩

namespace Parameters
variable {r : ℕ} {hr : 2 ≤ r}

def coordinates (ω : Parameters r hr) : ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin r → ℝ) :=
  ((ω.pos, ω.neg), ω.moment)

instance : TopologicalSpace (Parameters r hr) :=
  TopologicalSpace.induced coordinates inferInstance

theorem continuous_coordinates : Continuous (@coordinates r hr) := continuous_induced_dom

instance : FirstCountableTopology (Parameters r hr) :=
  (show Topology.IsInducing (@coordinates r hr) from ⟨rfl⟩).firstCountableTopology

theorem coordinates_injective : Function.Injective (@coordinates r hr) := by
  intro a b h
  cases a
  cases b
  simp only [coordinates, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

theorem continuous_pos (i : ℕ) : Continuous (fun ω : Parameters r hr => ω.pos i) :=
  (continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp continuous_coordinates))

theorem continuous_neg (i : ℕ) : Continuous (fun ω : Parameters r hr => ω.neg i) :=
  (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_coordinates))

theorem continuous_moment (j : Fin r) : Continuous (fun ω : Parameters r hr => ω.moment j) :=
  (continuous_apply j).comp (continuous_snd.comp continuous_coordinates)

def mass (ω : Parameters r hr) : ℝ := ω.moment ⟨r - 1, by omega⟩

theorem mass_nonneg (ω : Parameters r hr) : 0 ≤ ω.mass :=
  (add_nonneg (tsum_nonneg fun i => pow_nonneg (ω.pos_nonneg i) r)
    (tsum_nonneg fun i => pow_nonneg (ω.neg_nonneg i) r)).trans ω.mass_le

theorem continuous_mass : Continuous (@mass r hr) := continuous_moment _

end Parameters

noncomputable def product (r : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' i, factor r (z * (a i : ℂ))

noncomputable def prefactor {r : ℕ} {hr : 2 ≤ r} (ω : Parameters r hr) (z : ℂ) : ℂ :=
  Complex.exp (-∑ j : Fin r, (ω.moment j : ℂ) * z ^ (j.val + 1) / (j.val + 1))

noncomputable def E {r : ℕ} {hr : 2 ≤ r} (ω : Parameters r hr) (z : ℂ) : ℂ :=
  prefactor ω z * product r ω.pos z * product r (fun i => -ω.neg i) z

/-- The power-sum expression is exactly the counterterm in Remark 5.5. -/
theorem counterterm_eq_sum (r : ℕ) (w : ℂ) :
    counterterm r w = ∑ j ∈ range r, w ^ (j + 1) / (j + 1) := by
  unfold counterterm Complex.logTaylor
  rw [sum_range_succ']
  simp only [pow_zero, Nat.cast_zero, div_zero, add_zero]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have hs : (-1 : ℂ) ^ (j + 1 + 1) * (-w) ^ (j + 1) = -w ^ (j + 1) := by
    rw [pow_succ (-1 : ℂ) (j + 1), neg_pow]
    calc
      _ = ((-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ (j + 1)) * (-w ^ (j + 1)) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [hs]
  push_cast
  ring

@[simp] theorem counterterm_zero (r : ℕ) : counterterm r 0 = 0 := by
  simp [counterterm, Complex.logTaylor_at_zero]

@[simp] theorem factor_zero (r : ℕ) : factor r 0 = 1 := by simp [factor]

theorem factor_entire (r : ℕ) : Differentiable ℂ (factor r) := by
  unfold factor counterterm Complex.logTaylor
  fun_prop

noncomputable def remainder (r : ℕ) (w : ℂ) : ℂ :=
  Complex.log (1 - w) + counterterm r w

theorem factor_eq_exp_remainder (r : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    factor r w = Complex.exp (remainder r w) := by
  have hn : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    simp only [this, norm_one, lt_self_iff_false] at hw
  rw [remainder, Complex.exp_add, Complex.exp_log hn, factor]

theorem norm_remainder_le {r : ℕ} (hr : 1 ≤ r) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖remainder r w‖ ≤ ‖w‖ ^ (r + 1) := by
  have h := Complex.norm_log_sub_logTaylor_le r
    (show ‖-w‖ < 1 by rw [norm_neg]; linarith)
  have hi : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖w‖) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hr' : (2 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ r + 1)
  calc
    _ ≤ ‖w‖ ^ (r + 1) * (1 - ‖w‖)⁻¹ / ((r : ℝ) + 1) := by
      simpa only [remainder, counterterm, sub_eq_add_neg, norm_neg] using h
    _ ≤ ‖w‖ ^ (r + 1) * 2 / ((r : ℝ) + 1) := by gcongr
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < (r : ℝ) + 1)).mpr
      exact mul_le_mul_of_nonneg_left hr' (by positivity)

theorem norm_factor_sub_one_le {r : ℕ} (hr : 1 ≤ r) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖factor r w - 1‖ ≤ 2 * ‖w‖ ^ (r + 1) := by
  have he := norm_remainder_le hr hw
  have hsmall : ‖remainder r w‖ ≤ 1 :=
    he.trans (pow_le_one₀ (norm_nonneg w) (by linarith : ‖w‖ ≤ 1))
  rw [factor_eq_exp_remainder r (by linarith)]
  exact (Complex.norm_exp_sub_one_le hsmall).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))

end OV.Higher
