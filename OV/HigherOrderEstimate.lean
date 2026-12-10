module
public import OV.HigherOrderQuantitative
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Finset Set
open scoped Topology
namespace OV.Higher

noncomputable def exponent {r : ℕ} (d : Fin r → ℝ) (z : ℂ) : ℂ :=
  -∑ j : Fin r, (d j : ℂ)*z^(j.val+1)/(j.val+1)
noncomputable def momentBound {r : ℕ} (d : Fin r → ℝ) (R : ℝ) : ℝ :=
  ∑ j : Fin r, |d j| * R^(j.val+1)/(j.val+1)

theorem norm_exponent_le {r : ℕ} (d : Fin r → ℝ) (z : ℂ) :
    ‖exponent d z‖ ≤ momentBound d ‖z‖ := by
  rw [exponent, norm_neg]
  apply (norm_sum_le _ _).trans_eq
  apply sum_congr rfl
  intro j _
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  norm_cast

theorem exponent_sub {r : ℕ} (d e : Fin r → ℝ) (z : ℂ) :
    exponent e z-exponent d z = exponent (fun j => e j-d j) z := by
  unfold exponent
  simp only [Complex.ofReal_sub, sub_mul, sub_div]
  rw [sum_sub_distrib]
  ring

noncomputable def differenceBound {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) (z : ℂ) : ℝ :=
      Real.exp (momentBound ω.moment ‖z‖ + growthConstant r*‖z‖^r*ω.mass) *
        (Real.exp (momentBound (fun j => ν.moment j-ω.moment j) ‖z‖)-1) +
      Real.exp (momentBound ν.moment ‖z‖) *
        (Real.exp (growthConstant r*‖z‖^r*(ω.mass+ν.mass)) *
          (‖z‖^(r+1)*distance ω ν*(ω.mass+ν.mass)*
            Real.exp ((r : ℝ)*(max 1 (‖z‖*(ω.mass+ν.mass+2)))^r)))

/-- Explicit arbitrary-order analogue of Proposition 5.1. The exponent
constant growthConstant r depends only on r, and the coefficient distance
is exactly the l^(r+1) distance on both ordered signed sequences. -/
theorem proposition_5_1 {r : ℕ} {hr : 2 ≤ r} (ω ν : Parameters r hr) (z : ℂ) :
    ‖E ω z-E ν z‖ ≤
      Real.exp (momentBound ω.moment ‖z‖ + growthConstant r*‖z‖^r*ω.mass) *
        (Real.exp (momentBound (fun j => ν.moment j-ω.moment j) ‖z‖)-1) +
      Real.exp (momentBound ν.moment ‖z‖) *
        (Real.exp (growthConstant r*‖z‖^r*(ω.mass+ν.mass)) *
          (‖z‖^(r+1)*distance ω ν*(ω.mass+ν.mass)*
            Real.exp ((r : ℝ)*(max 1 (‖z‖*(ω.mass+ν.mass+2)))^r))) := by
  have hp : ‖prefactor ω z-prefactor ν z‖ ≤
      Real.exp (momentBound ω.moment ‖z‖) *
        (Real.exp (momentBound (fun j => ν.moment j-ω.moment j) ‖z‖)-1) :=
    OV.norm_cexp_sub_cexp_le (norm_exponent_le ω.moment z)
      (by change ‖exponent ν.moment z-exponent ω.moment z‖ ≤ _
          rw [exponent_sub]; exact norm_exponent_le _ z)
  have hn : ‖prefactor ν z‖ ≤ Real.exp (momentBound ν.moment ‖z‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (norm_exponent_le _ z))
  calc
    _ = ‖(prefactor ω z-prefactor ν z)*productPart ω z +
        prefactor ν z*(productPart ω z-productPart ν z)‖ := by
      unfold E productPart
      congr 1
      ring
    _ ≤ ‖prefactor ω z-prefactor ν z‖*‖productPart ω z‖ +
        ‖prefactor ν z‖*‖productPart ω z-productPart ν z‖ := by
      simpa only [norm_mul] using norm_add_le
        ((prefactor ω z-prefactor ν z)*productPart ω z)
        (prefactor ν z*(productPart ω z-productPart ν z))
    _ ≤ (Real.exp (momentBound ω.moment ‖z‖) *
        (Real.exp (momentBound (fun j => ν.moment j-ω.moment j) ‖z‖)-1)) *
        Real.exp (growthConstant r*‖z‖^r*ω.mass) +
      Real.exp (momentBound ν.moment ‖z‖) *
        (Real.exp (growthConstant r*‖z‖^r*(ω.mass+ν.mass)) *
          (‖z‖^(r+1)*distance ω ν*(ω.mass+ν.mass)*
            Real.exp ((r : ℝ)*(max 1 (‖z‖*(ω.mass+ν.mass+2)))^r))) := by
      exact add_le_add
        (mul_le_mul hp (productPart_bound ω z) (norm_nonneg _) (by
          have hh : 0 ≤ momentBound (fun j => ν.moment j-ω.moment j) ‖z‖ := by
            unfold momentBound
            exact sum_nonneg fun j _ => by positivity
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp hh))))
        (mul_le_mul hn (productPart_difference ω ν z) (norm_nonneg _) (Real.exp_pos _).le)
    _ = _ := by rw [Real.exp_add]; ring
end OV.Higher
