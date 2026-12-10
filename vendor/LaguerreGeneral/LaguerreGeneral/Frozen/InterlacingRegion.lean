module

public import LaguerreGeneral.Imports

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

def interlacingRegion (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Set (Fin n → ℝ) :=
  {y | ∀ i : Fin n, x i.castSucc ≤ y i ∧ y i ≤ x i.succ}

end LaguerreGeneral
