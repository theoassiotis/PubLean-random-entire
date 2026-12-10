module

public import OV.RenormalizedPolynomials
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Entire functions are determined on a real neighbourhood -/

@[expose] public section

open Filter Set
open scoped Topology

namespace OV

theorem entire_eq_of_real_interval {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    (he : ∀ t : ℝ, t ∈ Ioo (-r) r → f t = g t) : f = g := by
  let t : ℕ → ℝ := fun n => r * (1 / ((n : ℝ) + 1))
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  have hz : Tendsto (fun n => (t n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp ht
  have hmem : ∀ᶠ n in atTop, (t n : ℂ) ∈ {z | f z = g z} \ {(0 : ℂ)} := by
    filter_upwards [ht.eventually (Ioo_mem_nhds (by linarith : -r < 0) hr)] with n hn
    refine ⟨he (t n) hn, ?_⟩
    have hp : 0 < t n := by dsimp [t]; positivity
    simpa only [mem_singleton_iff, Complex.ofReal_eq_zero] using hp.ne'
  have hc : (0 : ℂ) ∈ closure ({z | f z = g z} \ {(0 : ℂ)}) :=
    mem_closure_of_tendsto hz hmem
  have heq := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eqOn_of_preconnected_of_mem_closure
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) isPreconnected_univ (mem_univ (0 : ℂ)) hc
  exact funext (fun z => heq (mem_univ z))

end OV
