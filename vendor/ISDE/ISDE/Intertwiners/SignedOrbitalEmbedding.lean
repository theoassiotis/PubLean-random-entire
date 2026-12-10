module

public import ISDE.Intertwiners.OrbitalLinks
public import OrbitalBeta.Foundations.OVApproximation

@[expose] public section
set_option autoImplicit false

/-! The signed finite embedding (40), its properness and its C₀ pullback.
The state space and total-second-moment topology are the pinned orbital ones. -/

open Filter Finset Set Topology
open scoped BigOperators

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

@[simp] theorem embedOrbitalRow_gamma1 (n : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).gamma1 = (∑ i, b.val i) / ((n+1 : ℕ) : ℝ) := by
  simp [embedOrbitalRow, rowBoundary_gamma1, gamma1At, rowSum]

@[simp] theorem embedOrbitalRow_delta (n : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).delta = ∑ i, (b.val i / ((n+1 : ℕ) : ℝ))^2 := by
  simp [embedOrbitalRow, rowBoundary_delta, deltaAt]

/-- The last coordinate in (40) uses a single square of the rank divisor. -/
theorem embedOrbitalRow_delta_eq (n : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).delta = (∑ i, b.val i ^ 2) / (((n+1 : ℕ) : ℝ)^2) := by
  rw [embedOrbitalRow_delta]
  simp only [div_pow, sum_div]

@[simp] theorem embedOrbitalRow_alphaPlus (n k : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).alphaPlus k =
      if h : k < n+1 then max (b.val ⟨k,h⟩) 0 / ((n+1 : ℕ) : ℝ) else 0 := by
  unfold embedOrbitalRow
  change (rowBoundary _ n).deltaCoordinates.1 k = _
  rw [rowBoundary_coordinates]
  simp [statisticCoordinates, alphaPlusAt]

@[simp] theorem embedOrbitalRow_alphaMinus (n k : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).alphaMinus k =
      if h : k < n+1 then max (-b.val ⟨n-k,by omega⟩) 0 / ((n+1 : ℕ) : ℝ) else 0 := by
  unfold embedOrbitalRow
  change (rowBoundary _ n).deltaCoordinates.2.1 k = _
  rw [rowBoundary_coordinates]
  simp [statisticCoordinates, alphaMinusAt]

/-- Continuity is in the total-second-moment topology on the signed boundary. -/
theorem continuous_embedOrbitalRow (n : ℕ) : Continuous (embedOrbitalRow n) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun b : Row (n+1) =>
    ((embedOrbitalRow n b).alphaPlus, (embedOrbitalRow n b).alphaMinus,
      (embedOrbitalRow n b).gamma1, (embedOrbitalRow n b).delta))
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · apply continuous_pi
    intro k
    simp only [embedOrbitalRow_alphaPlus]
    split_ifs with hk
    · exact (((continuous_apply (⟨k,hk⟩ : Fin (n+1))).comp continuous_subtype_val).max continuous_const).div_const _
    · exact continuous_const
  · apply continuous_pi
    intro k
    simp only [embedOrbitalRow_alphaMinus]
    split_ifs with hk
    · exact ((((continuous_apply (⟨n-k,by omega⟩ : Fin (n+1))).comp continuous_subtype_val).neg).max continuous_const).div_const _
    · exact continuous_const
  · simp only [embedOrbitalRow_gamma1]
    exact (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val).div_const _
  · simp only [embedOrbitalRow_delta]
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_subtype_val).div_const _).pow 2


end ISDE
