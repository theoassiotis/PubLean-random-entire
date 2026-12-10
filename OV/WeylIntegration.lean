module

public import OV.MatrixLebesgueSourceDensities

/-! # Exact Weyl integration for arbitrary Hermitian matrix test functions -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Ensembles

/-- Entry Lebesgue measure decomposes into Haar orbital measures and the
squared Vandermonde on the decreasing chamber, with its exact scalar. -/
theorem hermitianLebesgue_eq_weyl (N : ℕ) :
    hermitianLebesgue N = weylConstant N •
      (matrixOrbitalKernel N ∘ₘ (chamberVolume N).withDensity
        (fun x => ENNReal.ofReal (vandermondePower 2 x.x))) := by
  rw [← invariant_sfinite_eq_spectral_mixture (hermitianLebesgue N) (hermitianLebesgue_invariant N),
    hermitianLebesgue_map_eigenvalues, Measure.comp_smul]

/-- Weyl's integration formula for every nonnegative Borel matrix function,
not only spectral functions. `weylConstant_eq` gives pi^(N(N-1)/2)/prod k!.
The orbital kernel is the pushforward of probability Haar measure. -/
theorem weyl_integration (N : ℕ) (f : Hermitian N → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ A, f A ∂hermitianLebesgue N =
      weylConstant N * ∫⁻ x, ENNReal.ofReal (vandermondePower 2 x.x) *
        (∫⁻ U, f (conjugate U (diagonal x)) ∂unitaryHaar N) ∂chamberVolume N := by
  rw [hermitianLebesgue_eq_weyl, lintegral_smul_measure]
  change weylConstant N • (∫⁻ A, f A ∂Measure.bind
    ((chamberVolume N).withDensity (fun x => ENNReal.ofReal (vandermondePower 2 x.x)))
      (matrixOrbitalKernel N)) = _
  rw [Measure.lintegral_bind (matrixOrbitalKernel N).aemeasurable hf.aemeasurable]
  have hD : Measurable (fun x : Tuple N => ENNReal.ofReal (vandermondePower 2 x.x)) :=
    ((measurable_vandermondePower 2 N).comp Tuple.measurable_x).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hf.lintegral_kernel]
  simp only [smul_eq_mul, Pi.mul_apply]
  congr 1
  apply lintegral_congr
  intro x
  rw [matrixOrbitalKernel_apply]
  have hU : Measurable (fun U : UnitaryMatrix N => conjugate U (diagonal x)) :=
    ((continuous_conjugate N).comp (continuous_id.prodMk continuous_const)).measurable
  rw [lintegral_map hf hU]


/-- Point 1, with the accepted AN boundary results absent from the hypotheses
and dependencies: exact Weyl measure, both canonical matrix densities, and
Laguerre/scaled-inverse transport, in the full source parameter domains. -/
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
      (inverseLaguerreLebesgueLaw η N : Measure (Hermitian N))) := by
  refine ⟨?_, canonicalHuaPickrellMatrixLaw_corner_lebesgue s N,
    canonicalInverseLaguerreMatrixLaw_corner_lebesgue η N, laguerreLebesgueLaw_density η N,
    positiveHermitianLebesgue_map_scaledInverse N, laguerreLebesgueLaw_map_scaledInverse η N⟩
  rw [← weylConstant_eq]
  exact hermitianLebesgue_eq_weyl N

end OV.MatrixModel
