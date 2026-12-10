module

public import OV.InfiniteOrbital
public import OV.TailMarkov

/-! # Finite blocks, ordered from the lowest row upward

This auxiliary product representation is used to reconstruct finite laws from
the downward Markov property. The existing array and orbital-law types are unchanged.
-/

@[expose] public section

open MeasureTheory Set

namespace OV.Orbital

abbrev AscendingBlock (K : ℕ) : ℕ → Type
  | 0 => Tuple K
  | d + 1 => Tuple K × AscendingBlock (K + 1) d

namespace AscendingBlock

@[reducible] instance measurableSpace (K : ℕ) : (d : ℕ) → MeasurableSpace (AscendingBlock K d)
  | 0 => inferInstanceAs (MeasurableSpace (Tuple K))
  | d + 1 => @Prod.instMeasurableSpace _ _ inferInstance (measurableSpace (K + 1) d)

def head (K : ℕ) : (d : ℕ) → AscendingBlock K d → Tuple K
  | 0 => id
  | _ + 1 => Prod.fst

theorem measurable_head (K d : ℕ) : Measurable (head K d) := by
  cases d
  · exact measurable_id
  · exact measurable_fst

def read (K : ℕ) : (d : ℕ) → InterlacingArray → AscendingBlock K d
  | 0 => fun a => a.row K
  | d + 1 => fun a => (a.row K, read (K + 1) d a)

theorem measurable_read (K d : ℕ) : Measurable (read K d) := by
  induction d generalizing K with
  | zero => exact InterlacingArray.measurable_row K
  | succ d ih => exact (InterlacingArray.measurable_row K).prodMk (ih (K + 1))

@[simp] theorem head_read (K d : ℕ) (a : InterlacingArray) : head K d (read K d a) = a.row K := by
  cases d <;> rfl

theorem measurable_row_tailSigma {K J : ℕ} (h : K < J) :
    @Measurable InterlacingArray (Tuple J) (tailSigma K) inferInstance (fun a => a.row J) := by
  obtain ⟨d, rfl⟩ : ∃ d, J = K + (d + 1) := ⟨J - K - 1, by omega⟩
  apply Measurable.of_comap_le
  rw [tailSigma_eq_iSup_rows]
  exact le_iSup (fun n : ℕ =>
    (inferInstance : MeasurableSpace (Tuple (K + (n + 1)))).comap
      (fun a : InterlacingArray => a.row (K + (n + 1)))) d

theorem measurable_read_tailSigma {K J : ℕ} (h : K < J) (d : ℕ) :
    @Measurable InterlacingArray (AscendingBlock J d) (tailSigma K) inferInstance (read J d) := by
  induction d generalizing J with
  | zero => exact measurable_row_tailSigma h
  | succ d ih => exact (measurable_row_tailSigma h).prodMk (ih (by omega))

/-- Read any level in the block. -/
def get (K : ℕ) : (d i : ℕ) → K ≤ i → i ≤ K + d → AscendingBlock K d → Tuple i
  | 0, i, hKi, hiK, r => by
    have he : i = K := by omega
    subst i
    exact r
  | d + 1, i, hKi, hiK, r => if he : i = K then he ▸ r.1
      else get (K + 1) d i (by omega) (by omega) r.2

theorem measurable_get (K d i : ℕ) (hKi : K ≤ i) (hiK : i ≤ K + d) :
    Measurable (get K d i hKi hiK) := by
  induction d generalizing K with
  | zero =>
    have he : i = K := by omega
    subst i
    exact measurable_id
  | succ d ih =>
    by_cases he : i = K
    · subst i
      simpa [get] using measurable_fst (α := Tuple K) (β := AscendingBlock (K + 1) d)
    · simp only [get, dite_eq_right he]
      exact (ih (K + 1) (by omega) (by omega)).comp measurable_snd

@[simp] theorem get_read (K d i : ℕ) (hKi : K ≤ i) (hiK : i ≤ K + d) (a : InterlacingArray) :
    get K d i hKi hiK (read K d a) = a.row i := by
  induction d generalizing K with
  | zero =>
    have he : i = K := by omega
    subst i
    rfl
  | succ d ih =>
    by_cases he : i = K
    · subst i
      simp [get, read]
    · simp only [get, dite_eq_right he, read]
      exact ih (K + 1) (by omega) (by omega)

def select (N : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ N) :
    AscendingBlock 0 N → (i : S) → Tuple i :=
  fun b i => get 0 N i.val (Nat.zero_le _) (by simpa using hS i.val i.property) b

theorem measurable_select (N : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ N) :
    Measurable (select N S hS) :=
  Measurable.of_eval (fun i => measurable_get 0 N i.val (Nat.zero_le _)
    (by simpa using hS i.val i.property))

theorem select_read (N : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ N) :
    select N S hS ∘ read 0 N = S.restrict ∘ InterlacingArray.row := by
  funext a i
  exact get_read 0 N i.val _ _ a

end AscendingBlock
end OV.Orbital
