import OV.BesselIdentification
import OV.HuaPickrellPVBridge

                                                             

set_option autoImplicit false

open OV Filter Set MeasureTheory Matrix
open OV.MatrixModel OV.Ensembles OV.Main OrbitalBetaRandomEntire
open scoped Topology ENNReal ProbabilityTheory

namespace PaperComparator.Ensembles

theorem point_one_complete (N : ℕ) (s : HPParameter) (η : ILParameter) :
    (hermitianLebesgue N = ENNReal.ofReal
      (Real.pi ^ (N * (N - 1) / 2) / (∏ k ∈ Finset.range N, (k.factorial : ℝ))) •
        (matrixOrbitalKernel N ∘ₘ (chamberVolume N).withDensity
          (fun x => ENNReal.ofReal (vandermondePower 2 x.x)))) ∧
    (∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ∞ ∧
      (canonicalHuaPickrellMatrixLaw s : Measure InfiniteHermitian).map (corner N) =
        Z⁻¹ • (hermitianLebesgue N).withDensity (fun A => hpMatrixBody s.value N (eigenvalues A))) ∧
    (∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ∞ ∧
      (canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian).map (corner N) =
        Z⁻¹ • (hermitianLebesgue N).withDensity (inverseLaguerreMatrixDensity η.value)) ∧
    (∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ∞ ∧
      (laguerreLebesgueLaw η N : Measure (Hermitian N)) =
        Z⁻¹ • (hermitianLebesgue N).withDensity (laguerreMatrixDensity η.value)) ∧
    ((positiveHermitianLebesgue N).map scaledInverse = inverseJacobianHermitianMeasure N) ∧
    ((laguerreLebesgueLaw η N : Measure (Hermitian N)).map scaledInverse =
      (inverseLaguerreLebesgueLaw η N : Measure (Hermitian N))) :=
  OV.MatrixModel.point_one_complete N s η

theorem huaPickrell_consistent (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    HuaPickrellConsistency β hβ s :=
  OV.Ensembles.huaPickrell_consistent β hβ s

theorem inverseLaguerre_consistent (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    InverseLaguerreConsistency β hβ η :=
  OV.Ensembles.inverseLaguerre_consistent β hβ η

theorem huaPickrell_matrix_convergence (s : HPParameter) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧
      (canonicalHuaPickrellMatrixLaw s).map ω =
        (canonicalHuaPickrellMatrixInput s).boundaryLaw (boundaryTheorems 1 zero_lt_one) ∧
      ∀ᵐ A ∂(canonicalHuaPickrellMatrixLaw s : Measure InfiniteHermitian),
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
            (E (ω A)) atTop K :=
  OV.Main.huaPickrell_matrix_convergence s

theorem huaPickrell_convergence (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      (canonicalHuaPickrellArrayLaw β hβ s).map ω =
        (canonicalHuaPickrellInput β hβ s).boundaryLaw
          (boundaryTheorems (β / 2) (div_pos hβ (by norm_num))) ∧
      ∀ᵐ a ∂(canonicalHuaPickrellArrayLaw β hβ s : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K :=
  OV.Main.huaPickrell_convergence β hβ s

theorem inverseLaguerre_convergence (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      (canonicalInverseLaguerreArrayLaw β hβ η).map ω =
        (canonicalInverseLaguerreInput β hβ η).boundaryLaw
          (boundaryTheorems (β / 2) (div_pos hβ (by norm_num))) ∧
      ∀ᵐ a ∂(canonicalInverseLaguerreArrayLaw β hβ η : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧ PositiveBoundary (ω a) ∧
        (∀ z : ℂ, E (ω a) z =
          Complex.exp (((-(ω a).gamma1 + ∑' i, (ω a).pos i : ℝ) : ℂ) * z) *
            (∏' i, (1 - z * ((ω a).pos i : ℂ)))) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K :=
  OV.Main.inverseLaguerre_convergence β hβ η

theorem inverseLaguerre_bessel_identification (η : ILParameter) :
    (inverseLaguerreWishartBoundaryLaw η : Measure InverseWishart.Omega)
        InverseWishart.omegaPlusZero = 1 ∧
      InverseWishart.HasDeterminantalPositiveSpectrum (inverseLaguerreWishartBoundaryLaw η)
        (InverseWishart.inverseBesselKernel η.value) :=
  OV.Main.inverseLaguerre_bessel_identification η

theorem inverseLaguerre_bessel_convergence (η : ILParameter) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧
      (canonicalInverseLaguerreMatrixLaw η).map ω = inverseLaguerreBoundaryLaw η ∧
      ∀ᵐ A ∂(canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian),
        (∀ z : ℂ, E (ω A) z = ∏' i, (1 - z * ((ω A).pos i : ℂ))) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
            (fun z => ∏' i, (1 - z * ((ω A).pos i : ℂ))) atTop K :=
  OV.Main.inverseLaguerre_bessel_convergence η

theorem huaPickrell_determinantal_identification (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ISDE.IsHuaPickrellDeterminantal s
      (huaPickrellCoreBoundaryLaw (s : ℂ) (by simpa using hs) : Measure OrbitalBeta.Draft.Omega) :=
  OV.Main.huaPickrell_determinantal_identification s hs

theorem huaPickrell_boundary_gaussian_zero (s : ℂ) (hs : (-1/2 : ℝ)<s.re) :
    ∀ᵐ p ∂(huaPickrellBoundaryLaw s hs : Measure Parameters), p.gamma2 = 0 :=
  OV.Main.huaPickrell_boundary_gaussian_zero s hs

theorem huaPickrell_boundary_principalValue (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∀ᵐ p ∂(huaPickrellBoundaryLaw (s : ℂ) (by simpa using hs) : Measure OV.Parameters),
      Tendsto (pvSum p) atTop (𝓝 p.gamma1) ∧ p.gamma2=0 :=
  OV.Main.huaPickrell_boundary_principalValue s hs

theorem huaPickrell_pv_convergence (s : ℝ) (hs : (-1/2 : ℝ)<s) :
    ∃ ω : MatrixModel.InfiniteHermitian → OV.Parameters, Measurable ω ∧
      (Ensembles.canonicalHuaPickrellMatrixLaw ⟨(s : ℂ), by change -(1/2 : ℝ)<s; linarith⟩).map ω =
        huaPickrellBoundaryLaw (s : ℂ) (by simpa using hs) ∧
      ∀ᵐ A ∂(Ensembles.canonicalHuaPickrellMatrixLaw ⟨(s : ℂ), by change -(1/2 : ℝ)<s; linarith⟩ :
        Measure MatrixModel.InfiniteHermitian),
        (∀ z : ℂ, Tendsto (fun R : ℝ => pvProduct (ω A) R z) atTop (𝓝 (OV.E (ω A) z))) ∧
        ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn
          (fun (N : ℕ) (z : ℂ) => Matrix.det (1-(z/(N : ℂ)) • (MatrixModel.corner N A).val))
          (OV.E (ω A)) atTop K :=
  OV.Main.huaPickrell_pv_convergence s hs

theorem huaPickrell_zero_sine_kernel :
    (∀ z w : ℝ, z≠0 → w≠0 → z≠w → ISDE.huaPickrellBesselKernel 0 z w =
      (1/Real.pi)*(Real.sin (w⁻¹-z⁻¹)/(z-w))) ∧
    (∀ z : ℝ, z≠0 → ISDE.huaPickrellBesselKernel 0 z z = 1/(Real.pi*z^2)) :=
  OV.Main.huaPickrell_zero_sine_kernel

end PaperComparator.Ensembles
