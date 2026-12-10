module

public import OV.Proposition46
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Real restrictions of entire functions have the same first two derivatives -/

@[expose] public section

namespace OV

theorem deriv_realRestriction {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t : ℝ) :
    deriv (fun u : ℝ => f (u : ℂ)) t = deriv f (t : ℂ) :=
  (hf (t : ℂ)).hasDerivAt.comp_ofReal.deriv

theorem secondDeriv_realRestriction {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t : ℝ) :
    deriv (deriv (fun u : ℝ => f (u : ℂ))) t = deriv (deriv f) (t : ℂ) := by
  have he : deriv (fun u : ℝ => f (u : ℂ)) = fun u : ℝ => deriv f (u : ℂ) :=
    funext (deriv_realRestriction hf)
  rw [he]
  exact deriv_realRestriction hf.deriv t

end OV
