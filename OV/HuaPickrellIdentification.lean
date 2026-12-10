module
public import OV.HuaPickrellBoundaryAdapter
public import ISDE.Intertwiners.HuaPickrellExplicitEquilibrium
public import ISDE.HuaPickrellZeroSineKernel
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Matrix
open scoped Topology
namespace OV.Main
open Ensembles MatrixModel OrbitalBetaRandomEntire

/-- The actual canonical beta=2 Hua–Pickrell boundary has the signed
Bessel determinantal correlations, for every real s>-1/2. -/
theorem huaPickrell_determinantal_identification (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ISDE.IsHuaPickrellDeterminantal s
      (huaPickrellCoreBoundaryLaw (s : ℂ) (by simpa using hs) : Measure OrbitalBeta.Draft.Omega) :=
  ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s hs

/-- The Gaussian remainder vanishes on the full complex parameter range.
No principal-value assertion for nonreal s is made. -/
theorem huaPickrell_boundary_gaussian_zero (s : ℂ) (hs : (-1/2 : ℝ)<s.re) :
    ∀ᵐ p ∂(huaPickrellBoundaryLaw s hs : Measure Parameters), p.gamma2 = 0 := by
  have hh := ISDE.ae_huaPickrellBoundaryEquilibrium_gaussianRemainder_zero s hs
  change ∀ᵐ w ∂(huaPickrellCoreBoundaryLaw s hs : Measure OrbitalBeta.Draft.Omega), w.gamma2=0 at hh
  rw [huaPickrellCoreBoundaryLaw, ProbabilityMeasure.toMeasure_map] at hh
  exact (Measure.tendsto_ae_map measurable_ofParameters.aemeasurable).eventually hh

                                                                     
                                                                        
                                                                 
theorem huaPickrell_boundary_scheduled_pv (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∀ᵐ p ∂(huaPickrellBoundaryLaw (s : ℂ) (by simpa using hs) : Measure Parameters),
      p.gamma2=0 ∧ Tendsto (fun m =>
        (∑' i, if ISDE.huaPickrellPrincipalValueRadius m ≤ p.pos i then p.pos i else 0) -
          ∑' i, if ISDE.huaPickrellPrincipalValueRadius m ≤ p.neg i then p.neg i else 0)
        atTop (𝓝 p.gamma1) := by
  have hh := (ISDE.huaPickrellBoundaryEquilibrium_exactLift s hs).1
  change ∀ᵐ w ∂(huaPickrellCoreBoundaryLaw (s : ℂ) (by simpa using hs) :
    Measure OrbitalBeta.Draft.Omega), w ∈ ISDE.huaPickrellExactLift at hh
  rw [huaPickrellCoreBoundaryLaw, ProbabilityMeasure.toMeasure_map] at hh
  exact (Measure.tendsto_ae_map measurable_ofParameters.aemeasurable).eventually hh

/-- Characteristic polynomials and the identified law use the same
canonical recovery. The only parameter premise is Re(s)>-1/2. -/
theorem huaPickrell_identified_convergence (s : ℂ) (hs : (-1/2 : ℝ)<s.re) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧
      (canonicalHuaPickrellMatrixLaw ⟨s, by linarith⟩).map ω = huaPickrellBoundaryLaw s hs ∧
      ∀ᵐ A ∂(canonicalHuaPickrellMatrixLaw ⟨s, by linarith⟩ : Measure InfiniteHermitian),
        (ω A).gamma2=0 ∧ ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) =>
            det (1-(z/(N : ℂ)) • (corner N A).val)) (E (ω A)) atTop K := by
  obtain ⟨ω, hω, hlaw, hc⟩ := huaPickrell_matrix_convergence ⟨s, by linarith⟩
  change (canonicalHuaPickrellMatrixLaw ⟨s, by linarith⟩).map ω = huaPickrellBoundaryLaw s hs at hlaw
  refine ⟨ω, hω, hlaw, ?_⟩
  have ha : ∀ᵐ A ∂(canonicalHuaPickrellMatrixLaw ⟨s, by linarith⟩ : Measure InfiniteHermitian),
      (ω A).gamma2=0 := (Measure.tendsto_ae_map hω.aemeasurable).eventually (by
    rw [← ProbabilityMeasure.toMeasure_map, hlaw]
    exact huaPickrell_boundary_gaussian_zero s hs)
  filter_upwards [ha, hc] with A hA hC
  exact ⟨hA, hC⟩

/-- At s=0 the signed kernel is exactly the reciprocal sine kernel,
including its diagonal value and Lebesgue normalization. -/
theorem huaPickrell_zero_sine_kernel :
    (∀ z w : ℝ, z≠0 → w≠0 → z≠w → ISDE.huaPickrellBesselKernel 0 z w =
      (1/Real.pi)*(Real.sin (w⁻¹-z⁻¹)/(z-w))) ∧
    (∀ z : ℝ, z≠0 → ISDE.huaPickrellBesselKernel 0 z z = 1/(Real.pi*z^2)) :=
  ⟨fun _ _ hz hw hzw => ISDE.huaPickrellBesselKernel_zero_offDiagonal hz hw hzw,
    fun _ hz => ISDE.huaPickrellBesselKernel_zero_diagonal hz⟩
end OV.Main
