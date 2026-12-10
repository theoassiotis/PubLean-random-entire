module

public import OV.RenormalizedPolynomials
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorting finite real vectors without changing their characteristic products -/

@[expose] public section

namespace OV.Tuple

noncomputable def ofFunction {N : ℕ} (f : Fin N → ℝ) : OV.Tuple N where
  x := f ∘ _root_.Tuple.sortDesc f
  ordered := _root_.Tuple.antitone_sortDesc f

theorem ofFunction_prod {N : ℕ} (f : Fin N → ℝ) {R : Type*} [CommMonoid R] (g : ℝ → R) :
    (∏ i : Fin N, g ((ofFunction f).x i)) = ∏ i : Fin N, g (f i) :=
  Equiv.prod_comp (_root_.Tuple.sortDesc f) (fun i => g (f i))

theorem ofFunction_polynomial {N : ℕ} (f : Fin N → ℝ) (z : ℂ) :
    (ofFunction f).polynomial z = ∏ i : Fin N, (1 - z * (f i : ℂ)) :=
  ofFunction_prod f (fun t => 1 - z * (t : ℂ))

theorem ofFunction_renormalized {N : ℕ} (f : Fin N → ℝ) (c : ℝ) (z : ℂ) :
    renormalizedPolynomial (ofFunction f) c z =
      Complex.exp ((c : ℂ) * z) * ∏ i : Fin N, (1 - z * (f i : ℂ)) := by
  rw [renormalizedPolynomial, ofFunction_polynomial]

end OV.Tuple
