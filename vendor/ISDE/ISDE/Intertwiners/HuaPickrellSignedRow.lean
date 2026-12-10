module

public import MatrixBougerol.HuaPickrellOrderedMeasure
public import MatrixBougerol.ChamberDensity
public import OrbitalBeta.Foundations.RowPolynomial

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! The normalized finite Hua–Pickrell law on decreasing signed orbital    
rows. Static measure transport has finite dynamics and coherence as       
explicit inputs. The Matrix Bougerol modules HuaPickrellOrderedMeasure,

ChamberDensity and HuaPickrellSpectralTransport supply the      
finite measures. Reversal has unit Jacobian and   
preserves Re(s)>-1/2.                                                     
                                           -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations
open MatrixBougerol MatrixBougerol.ChamberDensity MatrixBougerol.HuaPickrellOrdered

private theorem normalizedWeightMeasure_eq_smul (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) (μ : Measure (Fin N → ℝ)) :
    μ.withDensity (fun x => ENNReal.ofReal (orderedDensity s N hs x)) =
      ENNReal.ofReal ((orderedNormalizer s N hs)⁻¹) •
        μ.withDensity (fun x => ENNReal.ofReal (eigenvalueWeight s N x)) := by
  rw [← withDensity_smul _ ((continuous_eigenvalueWeight s N).measurable.ennreal_ofReal)]
  congr 1
  funext x
  simp only [orderedDensity, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [ENNReal.ofReal_mul (eigenvalueWeight_nonneg s N x), mul_comm]

/-- The same literal normalized eigenvalue density, on the weak decreasing
chamber; the normalizer is unchanged by coordinate reversal. -/
noncomputable def huaPickrellDecreasingMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) : Measure (Fin N → ℝ) :=
  (volume.restrict (decreasingChamber N)).withDensity
    (fun x => ENNReal.ofReal (orderedDensity s N hs x))

theorem map_reverse_huaPickrellDecreasingMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    (huaPickrellDecreasingMeasure s N hs).map reverseCoordinates = orderedMeasure s N hs := by
  rw [huaPickrellDecreasingMeasure, normalizedWeightMeasure_eq_smul,
    orderedMeasure, normalizedWeightMeasure_eq_smul]
  exact map_scaled_decreasingWeightMeasure s N _

theorem huaPickrellDecreasingMeasure_eq_map_reverse (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    huaPickrellDecreasingMeasure s N hs = (orderedMeasure s N hs).map reverseCoordinates := by
  rw [← map_reverse_huaPickrellDecreasingMeasure s N hs,
    Measure.map_map (measurePreserving_reverseCoordinates N).measurable
      (measurePreserving_reverseCoordinates N).measurable]
  have he : reverseCoordinates ∘ (reverseCoordinates : (Fin N → ℝ) → _) = id :=
    funext (reverseCoordinates_involutive N)
  rw [he, Measure.map_id]

instance huaPickrellDecreasingMeasure_isProbabilityMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) : IsProbabilityMeasure (huaPickrellDecreasingMeasure s N hs) := by
  rw [huaPickrellDecreasingMeasure_eq_map_reverse]
  infer_instance

theorem huaPickrellDecreasingMeasure_ae_antitone (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    ∀ᵐ x ∂huaPickrellDecreasingMeasure s N hs, Antitone x := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem (measurableSet_decreasingChamber N)

                                                                             
noncomputable def huaPickrellSignedRowMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) : Measure (Row N) :=
  (huaPickrellDecreasingMeasure s N hs).comap Subtype.val

theorem map_val_huaPickrellSignedRowMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    (huaPickrellSignedRowMeasure s N hs).map Subtype.val =
      (volume.restrict {x : Fin N → ℝ | Antitone x}).withDensity
        (fun x => ENNReal.ofReal
          (eigenvalueWeight s N x / orderedNormalizer s N hs)) := by
  change ((huaPickrellDecreasingMeasure s N hs).comap
    (Subtype.val : Row N → Fin N → ℝ)).map Subtype.val = huaPickrellDecreasingMeasure s N hs
  have hm := map_comap_subtype_coe (isClosed_row N).measurableSet
    (huaPickrellDecreasingMeasure s N hs)
  have hr := Measure.restrict_eq_self_of_ae_mem (s := {x : Fin N → ℝ | Antitone x})
    (huaPickrellDecreasingMeasure_ae_antitone s N hs)
  exact hm.trans hr

/-- The literal Vandermonde-square density, with the paper's skew parameter
and the existing chamber normalizer. No factorial or scale is added. -/
theorem map_val_huaPickrellSignedRowMeasure_density (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    (huaPickrellSignedRowMeasure s N hs).map Subtype.val =
      (volume.restrict {x : Fin N → ℝ | Antitone x}).withDensity
        (fun x => ENNReal.ofReal
          (CauchyMoments.eigenvalueVandermonde x ^ 2 *
            (∏ i, (1 + x i ^ 2) ^ (-s.re - (N : ℝ)) *
              Real.exp (2 * s.im * Real.arctan (x i))) /
            orderedNormalizer s N hs)) :=
  map_val_huaPickrellSignedRowMeasure s N hs

instance huaPickrellSignedRowMeasure_isProbabilityMeasure (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) : IsProbabilityMeasure (huaPickrellSignedRowMeasure s N hs) := by
  apply (MeasurableEmbedding.subtype_coe (isClosed_row N).measurableSet).isProbabilityMeasure_comap
  filter_upwards [huaPickrellDecreasingMeasure_ae_antitone s N hs] with a ha
  exact ⟨⟨a,ha⟩,rfl⟩

/-- Coincident coordinates have zero law, although the law is defined on
the full weak chamber and no simple-spectrum premise is imposed. -/
theorem huaPickrellSignedRowMeasure_ae_strictAnti (s : ℂ) (N : ℕ)
    (hs : (-1/2 : ℝ) < s.re) :
    ∀ᵐ a ∂huaPickrellSignedRowMeasure s N hs, StrictAnti a.val := by
  have hinj : ∀ᵐ x ∂huaPickrellDecreasingMeasure s N hs, Function.Injective x := by
    rw [huaPickrellDecreasingMeasure,
      ae_withDensity_iff (measurable_orderedDensity s N hs).ennreal_ofReal]
    apply Filter.Eventually.of_forall
    intro x hx
    by_contra hnot
    apply hx
    simp only [orderedDensity, eigenvalueWeight_zero_of_not_injective s N x hnot,
      zero_div, ENNReal.ofReal_zero]
  have hm : (huaPickrellSignedRowMeasure s N hs).map Subtype.val =
      huaPickrellDecreasingMeasure s N hs := map_val_huaPickrellSignedRowMeasure s N hs
  have hmap : ∀ᵐ x ∂(huaPickrellSignedRowMeasure s N hs).map
      (Subtype.val : Row N → Fin N → ℝ), Function.Injective x := by
    rw [hm]
    exact hinj
  have h := ae_of_ae_map (show Measurable (Subtype.val : Row N → Fin N → ℝ) from
    measurable_subtype_coe).aemeasurable hmap
  filter_upwards [h] with a ha
  exact a.property.strictAnti_iff_injective.mpr ha

/-- The finite equilibrium input at the paper's rank `n+1`. -/
noncomputable def huaPickrellSignedRow (s : ℂ) (hs : (-1/2 : ℝ) < s.re) (n : ℕ) :
    ProbabilityMeasure (Row (n+1)) := ⟨huaPickrellSignedRowMeasure s (n+1) hs, inferInstance⟩


end ISDE
