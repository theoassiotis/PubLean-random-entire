module
public import ISDE.Approximation.ThetaOne
public import OrbitalBeta.Boundary.MainResults
public import OrbitalBeta.Foundations.OVApproximation
@[expose] public section
set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Topology ProbabilityTheory
namespace ISDE
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation
/-- The constructed boundary interface at `θ = β/2 = 1`. -/
noncomputable def unitaryOrbitalBoundary : BoundaryInterface thetaOne := boundaryInterface thetaOne

/-- The finite orbital projection from rank `N + 1` to rank `k + 1`. -/
noncomputable def finiteDACorner (k N : ℕ) (hk : k ≤ N) :
    Kernel (Row (N + 1)) (Row (k + 1)) :=
  finiteOrbitalRowKernel (dixonAnderson (.finite thetaOne)) k N hk

instance finiteDACorner_isMarkov (k N : ℕ) (hk : k ≤ N) :
    IsMarkovKernel (finiteDACorner k N hk) := by
  unfold finiteDACorner
  infer_instance

/-- The pure row law from the constructed probability boundary. -/
noncomputable def boundaryDACorner (k : ℕ) : Kernel Omega (Row (k + 1)) :=
  (pureKernel unitaryOrbitalBoundary.pure unitaryOrbitalBoundary.mixture.1).map (fun a => a k)

instance boundaryDACorner_isMarkov (k : ℕ) : IsMarkovKernel (boundaryDACorner k) := by
  unfold boundaryDACorner
  letI := pureKernel_isMarkov unitaryOrbitalBoundary.pure unitaryOrbitalBoundary.mixture.1
  exact Kernel.IsMarkovKernel.map _ (measurable_pi_apply k)

theorem boundaryDACorner_apply (k : ℕ) (ω : Omega) :
    boundaryDACorner k ω =
      (unitaryOrbitalBoundary.pure ω : Measure Array).map (fun a => a k) :=
  Kernel.map_apply
    (pureKernel unitaryOrbitalBoundary.pure unitaryOrbitalBoundary.mixture.1) (measurable_pi_apply k) ω

def arrayWithRow (N : ℕ) (b : Row (N + 1)) : Array :=
  fun j => if h : N = j then h ▸ b else ⟨0, fun _ _ _ => le_rfl⟩

@[simp] theorem arrayWithRow_apply_self (N : ℕ) (b : Row (N + 1)) :
    arrayWithRow N b N = b := by simp [arrayWithRow]

/-- The unscaled finite embedding (40) into the full orbital boundary. -/
noncomputable def embedOrbitalRow (N : ℕ) (b : Row (N + 1)) : Omega :=
  rowBoundary (arrayWithRow N b) N

theorem rowBoundary_eq_embedOrbitalRow (a : Array) (n : ℕ) :
    rowBoundary a n = embedOrbitalRow n (a n) := by
  apply deltaCoordinates_injective
  rw [embedOrbitalRow, rowBoundary_coordinates, rowBoundary_coordinates]
  have hplus : alphaPlusAt a n = alphaPlusAt (arrayWithRow n (a n)) n := by
    funext k
    unfold alphaPlusAt
    rw [arrayWithRow_apply_self]
  have hminus : alphaMinusAt a n = alphaMinusAt (arrayWithRow n (a n)) n := by
    funext k
    unfold alphaMinusAt
    rw [arrayWithRow_apply_self]
  simp only [statisticCoordinates, gamma1At, deltaAt, arrayWithRow_apply_self, ← hplus, ← hminus]


end ISDE
