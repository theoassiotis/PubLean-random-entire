module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A countable-event criterion for almost-sure weak convergence

Finite intersections of a countable open basis form a countable pi-system.
Convergence on these sets, on one common event, implies weak convergence by
Mathlib's Portmanteau criterion. No separability of the sup-norm space C_b is used.
-/

@[expose] public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace OV

/-- A.s. convergence on each Borel set separately implies a.s. weak convergence
on a second-countable space. The common event is obtained from a countable
pi-system of open sets, not by intersecting uncountably many events. -/
theorem ae_tendsto_probabilityMeasure_of_measurableSet
    {A X : Type*} [MeasurableSpace A] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {P : Measure A}
    (ν : A → ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (h : ∀ s : Set X, MeasurableSet s → ∀ᵐ a ∂P,
      Tendsto (fun n => (ν a n : Measure X).real s) atTop (𝓝 ((μ : Measure X).real s))) :
    ∀ᵐ a ∂P, Tendsto (ν a) atTop (𝓝 μ) := by
  classical
  let F : Finset (countableBasis X) → Set X := fun t => ⋂ s ∈ t, (s : Set X)
  let S : Set (Set X) := range F
  have hSc : S.Countable := countable_range F
  have hSo : ∀ s ∈ S, IsOpen s := by
    rintro _ ⟨t, rfl⟩
    exact isOpen_biInter_finset (fun s _ => isOpen_of_mem_countableBasis s.property)
  have hS : IsPiSystem S := by
    rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩ _
    refine ⟨t ∪ u, ?_⟩
    ext x
    simp only [F, mem_iInter, Finset.mem_union, mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩
    · rintro ⟨ht, hu⟩ s (hs | hs)
      · exact ht s hs
      · exact hu s hs
  have hsmall : ∀ u : Set X, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    intro u hu x hx
    obtain ⟨s, hs, hxs, hsu⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hu
    refine ⟨s, ⟨{⟨s, hs⟩}, ?_⟩, ?_, hsu⟩
    · ext y
      simp only [F, mem_iInter, Finset.mem_singleton]
      exact ⟨fun h => h ⟨s, hs⟩ rfl, fun h t ht => by subst t; exact h⟩
    exact (isOpen_of_mem_countableBasis hs).mem_nhds hxs
  have hall : ∀ᵐ a ∂P, ∀ s ∈ S,
      Tendsto (fun n => (ν a n : Measure X).real s) atTop (𝓝 ((μ : Measure X).real s)) :=
    (ae_ball_iff hSc).mpr (fun s hs => h s (hSo s hs).measurableSet)
  filter_upwards [hall] with a ha
  apply hS.tendsto_probabilityMeasure_of_tendsto_of_mem
    (fun s hs => (hSo s hs).measurableSet) hsmall
  intro s hs
  exact NNReal.tendsto_coe.mp (by simpa using ha s hs)

end OV
