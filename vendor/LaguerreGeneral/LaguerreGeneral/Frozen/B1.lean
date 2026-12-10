module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Frozen.Partial

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

noncomputable def b1Expr (n : ℕ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, partialExpr n i f x

end LaguerreGeneral
