module

public import OV.CoherentArrays

/-! # The coordinate topology on finite row collections -/

@[expose] public section

open MeasureTheory

namespace OV.Orbital.Rows

@[reducible] instance topologicalSpace : (N : ℕ) → TopologicalSpace (Rows N)
  | 0 => inferInstanceAs (TopologicalSpace (Tuple 0))
  | N + 1 => @instTopologicalSpaceProd _ _ inferInstance (topologicalSpace N)

instance polishSpace (N : ℕ) : PolishSpace (Rows N) := by
  induction N with
  | zero => exact inferInstanceAs (PolishSpace (Tuple 0))
  | succ N ih => exact inferInstanceAs (PolishSpace (Tuple (N + 1) × Rows N))

instance borelSpace (N : ℕ) : BorelSpace (Rows N) := by
  induction N with
  | zero => exact inferInstanceAs (BorelSpace (Tuple 0))
  | succ N ih => exact inferInstanceAs (BorelSpace (Tuple (N + 1) × Rows N))

theorem continuous_top (N : ℕ) : Continuous (top N) := by
  cases N
  · exact continuous_id
  · exact continuous_fst

theorem continuous_restrict {K N : ℕ} (h : K ≤ N) : Continuous (restrict N K h) := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst K
    simpa using continuous_id (X := Rows 0)
  | succ N ih =>
    by_cases he : K = N + 1
    · subst K
      simpa using continuous_id (X := Rows (N + 1))
    · rw [restrict_succ (by omega : K ≤ N)]
      exact (ih (by omega)).comp continuous_snd

theorem continuous_ofArray (N : ℕ) : Continuous (ofArray N) := by
  induction N with
  | zero => exact InterlacingArray.continuous_row 0
  | succ N ih => exact (InterlacingArray.continuous_row (N + 1)).prodMk ih

end OV.Orbital.Rows
