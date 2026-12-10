module

public import OV.MainResults
public import ISDE.Intertwiners.HuaPickrellSignedRow
public import ISDE.Intertwiners.OrbitalLinks

/-! Static identification with the exact canonical Hua–Pickrell law.
The proof uses actual normalized finite rows and the proved AN mixture
bijection. No diffusion, equilibrium assertion or HP boundary law is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal ProbabilityTheory

namespace OV.Main
open Ensembles MatrixModel OrbitalBetaRandomEntire
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations
open MatrixBougerol MatrixBougerol.ChamberDensity MatrixBougerol.HuaPickrellOrdered

noncomputable def huaPickrellBoundaryLaw (s : ℂ) (hs : (-1/2 : ℝ) < s.re) :
    ProbabilityMeasure OV.Parameters :=
  (canonicalHuaPickrellMatrixInput ⟨s, by linarith⟩).boundaryLaw (boundaryTheorems 1 zero_lt_one)

noncomputable def huaPickrellCoreBoundaryLaw (s : ℂ) (hs : (-1/2 : ℝ) < s.re) :
    ProbabilityMeasure Omega := (huaPickrellBoundaryLaw s hs).map ofParameters

theorem hpRawWeight_eq_matrixWeight (s : ℂ) (N : ℕ) (x : Fin N → ℝ) :
    hpRawWeight 2 s x = eigenvalueWeight s N x := by
  have hone (t : ℝ) : hpOneBody 2 s N t = scalarWeight s N t := by
    unfold hpOneBody scalarWeight
    congr 2
    unfold hpShift
    ring
  unfold hpRawWeight eigenvalueWeight
  simp_rw [hone]
  rw [Orbital.vandermondePower_eq_abs_det_rpow, Real.rpow_two, sq_abs, ← vandermonde_eq_det]
  exact mul_comm _ _

theorem huaPickrell_native_row_map_val (s : ℂ) (hs : (-1/2 : ℝ) < s.re) (N : ℕ) :
    ((canonicalHuaPickrellMatrixInput ⟨s, by linarith⟩).rows N : Measure (Tuple N)).map Tuple.x =
      ISDE.huaPickrellDecreasingMeasure s N hs := by
  let c := ENNReal.ofReal (orderedNormalizer s N hs)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (orderedNormalizer_pos s N hs)).ne'
  have hc' : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hraw : (hpUnnormalized 2 s N).map Tuple.x = c • ISDE.huaPickrellDecreasingMeasure s N hs := by
    rw [hpUnnormalized_map_x]
    simp_rw [hpRawWeight_eq_matrixWeight]
    unfold ISDE.huaPickrellDecreasingMeasure orderedDensity
    rw [← withDensity_smul _ ((continuous_eigenvalueWeight s N).measurable.div_const _).ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [] with x
    change ENNReal.ofReal (eigenvalueWeight s N x) = c * ENNReal.ofReal
      (eigenvalueWeight s N x / orderedNormalizer s N hs)
    rw [← ENNReal.ofReal_mul (orderedNormalizer_pos s N hs).le]
    congr 1
    exact (mul_div_cancel₀ _ (orderedNormalizer_pos s N hs).ne').symm
  have hm := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) hraw
  rw [Measure.map_apply Tuple.measurable_x MeasurableSet.univ] at hm
  simp only [Set.preimage_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at hm
  change (((hpUnnormalized 2 s N univ)⁻¹ • hpUnnormalized 2 s N).map Tuple.x) = _
  rw [Measure.map_smul _ Tuple.measurable_x.aemeasurable, hraw, smul_smul, hm,
    ENNReal.inv_mul_cancel hc hc', one_smul]

theorem huaPickrell_native_row (s : ℂ) (hs : (-1/2 : ℝ) < s.re) (n : ℕ) :
    ((canonicalHuaPickrellMatrixInput ⟨s, by linarith⟩).rows (n+1)).map ofTuple =
      ISDE.huaPickrellSignedRow s hs n := by
  apply ProbabilityMeasure.toMeasure_injective
  have hval : MeasurableEmbedding (Subtype.val : Row (n+1) → Fin (n+1) → ℝ) :=
    (Tuple.isClosedEmbedding_x (n+1)).measurableEmbedding.comp (rowEquiv (n+1)).measurableEmbedding
  apply hval.map_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_subtype_coe (measurable_ofTuple _)]
  change ((canonicalHuaPickrellMatrixInput ⟨s, by linarith⟩).rows (n+1) : Measure (Tuple (n+1))).map Tuple.x = _
  exact (huaPickrell_native_row_map_val s hs (n+1)).trans
    (ISDE.map_val_huaPickrellSignedRowMeasure s (n+1) hs).symm

theorem huaPickrellCoreBoundaryLaw_mix (s : ℂ) (hs : (-1/2 : ℝ) < s.re) :
    ISDE.unitaryOrbitalBoundary.mix (huaPickrellCoreBoundaryLaw s hs) =
      forgetLaw (canonicalHuaPickrellMatrixInput ⟨s, by linarith⟩).arrayLaw := by
  let D := canonicalHuaPickrellMatrixInput ⟨s, by linarith⟩
  let t := ISDE.Approximation.thetaOne
  have h := congrArg Subtype.val
    ((nativeBoundaryLawEquiv t).apply_symm_apply ⟨D.arrayLaw, D.coherent⟩)
  change packLaw (ISDE.unitaryOrbitalBoundary.mix (huaPickrellCoreBoundaryLaw s hs)) = D.arrayLaw at h
  have hh := congrArg forgetLaw h
  rw [forgetLaw_packLaw _ ((ISDE.unitaryOrbitalBoundary.mixture.2.1 _).1.1)] at hh
  exact hh

theorem huaPickrellCoreBoundaryLaw_mix_marginal (s : ℂ) (hs : (-1/2 : ℝ) < s.re) (n : ℕ) :
    (ISDE.unitaryOrbitalBoundary.mix (huaPickrellCoreBoundaryLaw s hs) : Measure Array).map
      (fun a => a n) = (ISDE.huaPickrellSignedRow s hs n : Measure (Row (n+1))) := by
  rw [huaPickrellCoreBoundaryLaw_mix]
  have he := congrArg ProbabilityMeasure.toMeasure (huaPickrell_native_row s hs n)
  rw [ProbabilityMeasure.toMeasure_map] at he
  rw [← he]
  let D := canonicalHuaPickrellMatrixInput ⟨s, by linarith⟩
  rw [← D.rowLaw (n+1)]
  change ((D.arrayLaw : Measure InterlacingArray).map forgetArray).map (fun a => a n) =
    ((D.arrayLaw : Measure InterlacingArray).map (fun a => a.row (n+1))).map ofTuple
  rw [Measure.map_map (measurable_pi_apply n) measurable_forgetArray,
    Measure.map_map (measurable_ofTuple _) (InterlacingArray.measurable_row _)]
  rfl

theorem huaPickrellCoreBoundaryLaw_marginal (s : ℂ) (hs : (-1/2 : ℝ) < s.re) (n : ℕ) :
    ISDE.boundaryDACorner n ∘ₘ (huaPickrellCoreBoundaryLaw s hs : Measure Omega) =
      (ISDE.huaPickrellSignedRow s hs n : Measure (Row (n+1))) := by
  rw [← huaPickrellCoreBoundaryLaw_mix_marginal s hs n]
  ext U hU
  rw [Measure.bind_apply hU (Kernel.aemeasurable _),
    Measure.map_apply (measurable_pi_apply n) hU,
    (ISDE.unitaryOrbitalBoundary.mixture.2.1 (huaPickrellCoreBoundaryLaw s hs)).2 _
      ((measurable_pi_apply n) hU)]
  apply lintegral_congr
  intro w
  rw [ISDE.boundaryDACorner_apply, Measure.map_apply (measurable_pi_apply n) hU]

end OV.Main
