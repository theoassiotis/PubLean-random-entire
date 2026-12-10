module
public import OV.HuaPickrellBoundaryAdapter
@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace ISDE
open OrbitalBeta.Draft
/-- Static coherent boundary, identified from the actual normalized rows. -/
noncomputable def huaPickrellBoundaryEquilibrium (s : ℂ) (hs : (-1/2 : ℝ) < s.re) :
    ProbabilityMeasure Omega := OV.Main.huaPickrellCoreBoundaryLaw s hs

theorem huaPickrellBoundaryEquilibrium_marginal (s : ℂ) (hs : (-1/2 : ℝ) < s.re) (n : ℕ) :
    boundaryDACorner n ∘ₘ (huaPickrellBoundaryEquilibrium s hs : Measure Omega) =
      (huaPickrellSignedRow s hs n : Measure (Row (n+1))) :=
  OV.Main.huaPickrellCoreBoundaryLaw_marginal s hs n
end ISDE
