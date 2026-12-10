module

public import OV.InverseWishartBoundaryAdapter
public import OV.MainResults
public import InverseWishart.MainReduction
public import InverseWishart.LaguerreHardEdge
public import InverseWishart.LaguerreFixedWindow

/-! The actual beta=2 inverse-Laguerre boundary, at the native scale
H -> 2 H^-1, is the inverse-Bessel determinantal law and has exact trace.
All inverse-Wishart analytic inputs are supplied by proved code. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Set Matrix
open scoped Topology

namespace OV.Main
open Ensembles MatrixModel

noncomputable def inverseLaguerreBoundaryLaw (η : ILParameter) : ProbabilityMeasure Parameters :=
  (canonicalInverseLaguerreMatrixInput η).boundaryLaw (boundaryTheorems 1 zero_lt_one)

noncomputable def inverseLaguerreWishartBoundaryLaw (η : ILParameter) :
    ProbabilityMeasure InverseWishart.Omega :=
  (inverseLaguerreBoundaryLaw η).map InverseWishart.NativeReuseCheck.parametersEquiv

private theorem matrix_boundary_eq (η : ILParameter)
    (hM : InfiniteInvariant (canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian)) :
    MatrixModel.matrixBoundaryLaw (boundaryTheorems 1 zero_lt_one)
      (canonicalInverseLaguerreMatrixLaw η) hM = inverseLaguerreBoundaryLaw η := by
  let D := canonicalInverseLaguerreMatrixInput η
  change (boundaryTheorems 1 zero_lt_one).lawEquiv.symm
      ⟨D.matrixLaw.map cornerArray, _⟩ =
    (boundaryTheorems 1 zero_lt_one).lawEquiv.symm ⟨D.arrayLaw, D.coherent⟩
  exact congrArg (boundaryTheorems 1 zero_lt_one).lawEquiv.symm
    (Subtype.ext D.matrixLaw_cornerArray)

/-- The joint support and determinantal statement holds for our prescribed
canonical boundary law, not an unspecified alternative mixing witness. -/
theorem inverseLaguerre_bessel_identification (η : ILParameter) :
    (inverseLaguerreWishartBoundaryLaw η : Measure InverseWishart.Omega)
        InverseWishart.omegaPlusZero = 1 ∧
      InverseWishart.HasDeterminantalPositiveSpectrum (inverseLaguerreWishartBoundaryLaw η)
        (InverseWishart.inverseBesselKernel η.value) := by
  let M := canonicalInverseLaguerreMatrixLaw η
  have hM : InverseWishart.IsInverseWishart η.value M := by
    intro N
    change (canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian).map
      (MatrixModel.corner (N + 1)) = _
    rw [canonicalInverseLaguerreMatrixLaw_corner_density]
    exact InverseWishart.NativeReuseCheck.inverseLaguerreLebesgueLaw_eq
      η.value η.admissible _
  have hi : InfiniteInvariant (M : Measure InfiniteHermitian) :=
    (infiniteInvariant_iff_unitaryInfinityInvariant _).mpr
      (canonicalInverseLaguerreMatrixInput η).matrixLaw_invariant
  obtain ⟨r, hr, hrec, hmap⟩ := InverseWishart.NativeReuseCheck.nativeBoundaryRecovery
    (boundaryTheorems 1 zero_lt_one) M hi
  have he := matrix_boundary_eq η hi
  rw [he] at hmap
  exact InverseWishart.inverseWishart_recovered_law
    InverseWishart.NativeReuseCheck.finiteWeylFormula InverseWishart.laguerreHardEdgeLimit
    InverseWishart.laguerreIntermediateWavefunctionBounds η.admissible hM hr hrec
    (congrArg ProbabilityMeasure.toMeasure hmap)

/-- The missing trace equality, now a theorem for every eta>-1. -/
theorem inverseLaguerre_boundary_trace (η : ILParameter) :
    ∀ᵐ p ∂(inverseLaguerreBoundaryLaw η : Measure Parameters), p.gamma1 = ∑' i, p.pos i := by
  have hs := (inverseLaguerre_bessel_identification η).1
  have hm : ∀ᵐ w ∂(inverseLaguerreWishartBoundaryLaw η : Measure InverseWishart.Omega),
      w ∈ InverseWishart.omegaPlusZero := by
    apply (ae_iff_measure_eq InverseWishart.measurableSet_omegaPlusZero.nullMeasurableSet).mpr
    simpa only [measure_univ, InverseWishart.omegaPlusZero] using hs
  rw [inverseLaguerreWishartBoundaryLaw, ProbabilityMeasure.toMeasure_map] at hm
  have h : ∀ᵐ p ∂(inverseLaguerreBoundaryLaw η : Measure Parameters),
      InverseWishart.NativeReuseCheck.parametersEquiv p ∈ InverseWishart.omegaPlusZero :=
    (Measure.tendsto_ae_map
      InverseWishart.NativeReuseCheck.parametersEquiv.measurable.aemeasurable).eventually hm
  filter_upwards [h] with p hp
  exact hp.2.2.2.2

theorem inverseLaguerre_boundary_pureProduct (η : ILParameter) :
    ∀ᵐ p ∂(inverseLaguerreBoundaryLaw η : Measure Parameters),
      ∀ z : ℂ, E p z = ∏' i, (1 - z * (p.pos i : ℂ)) := by
  have hs := Ensembles.inverseLaguerre_matrix_boundary_support
    (canonicalInverseLaguerreMatrixInput η) (boundaryTheorems 1 zero_lt_one)
  filter_upwards [hs, inverseLaguerre_boundary_trace η] with p hp ht z
  have he := E_eq_ordinaryProduct p hp.1 hp.2.2.2 hp.2.1 z
  simpa only [ht, neg_add_cancel, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] using he

/-- The literal determinant polynomials converge on one full-measure event
to the pure Bessel product, with the prescribed, identified boundary law. -/
theorem inverseLaguerre_bessel_convergence (η : ILParameter) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧
      (canonicalInverseLaguerreMatrixLaw η).map ω = inverseLaguerreBoundaryLaw η ∧
      ∀ᵐ A ∂(canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian),
        (∀ z : ℂ, E (ω A) z = ∏' i, (1 - z * ((ω A).pos i : ℂ))) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
            (fun z => ∏' i, (1 - z * ((ω A).pos i : ℂ))) atTop K := by
  obtain ⟨ω, hω, hlaw, hc⟩ := inverseLaguerre_matrix_convergence η
  change (canonicalInverseLaguerreMatrixLaw η).map ω = inverseLaguerreBoundaryLaw η at hlaw
  refine ⟨ω, hω, hlaw, ?_⟩
  have hp := inverseLaguerre_boundary_pureProduct η
  have ha : ∀ᵐ A ∂(canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian),
      ∀ z : ℂ, E (ω A) z = ∏' i, (1 - z * ((ω A).pos i : ℂ)) :=
    (Measure.tendsto_ae_map hω.aemeasurable).eventually (by
      rw [← ProbabilityMeasure.toMeasure_map, hlaw]
      exact hp)
  filter_upwards [hc, ha] with A hA hpA
  exact ⟨hpA, fun K hK => (hA K hK).congr_right (fun z _ => hpA z)⟩

end OV.Main
