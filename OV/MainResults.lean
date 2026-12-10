module

public import OV.ANBoundary
public import OV.UnitaryInfinityApplications
public import OV.HuaPickrellCanonicalApplications
public import OV.InverseLaguerreCanonicalApplications
public import OV.WeylIntegration

/-! # Main results with proved AN boundary and diagonal inputs. These

entry points supply the mixture classification, prescribed O–V recovery  
and pure diagonal law by proof. The hypotheses are positive beta, coherence
or invariance, and admissible ensemble parameters. This module asserts  
no trace, point-process, stochastic Airy or Painleve identification. 
                                                                        
-/

@[expose] public section

set_option autoImplicit false

open Matrix MeasureTheory Filter Set
open scoped Topology

namespace OV.Main
open MatrixModel

noncomputable def boundaryLaw (β : ℝ) (hβ : 0 < β)
    (M : ProbabilityMeasure InterlacingArray)
    (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M) : ProbabilityMeasure Parameters :=
  (boundaryTheorems (β / 2) (div_pos hβ (by norm_num))).boundaryLaw M hM

/-- Theorem 4.3, both assertions, with no AN/classification input. -/
theorem theorem_4_3 (β : ℝ) (hβ : 0 < β) :
    (∀ (M : ProbabilityMeasure InterlacingArray)
      (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M),
      ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
        M.map ω = boundaryLaw β hβ M hM ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K) ∧
    (∀ ρ : ProbabilityMeasure LaguerrePolya,
      ∃ M : ProbabilityMeasure InterlacingArray,
        Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
          ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
            TendstoUniformlyOn
              (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
              ((F a).val : ℂ → ℂ) atTop K) :=
  OV.theorem_4_3 β hβ (boundaryTheorems (β / 2) (div_pos hβ (by norm_num)))

theorem theorem_4_3_convergence (β : ℝ) (hβ : 0 < β)
    (M : ProbabilityMeasure InterlacingArray)
    (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧ M.map ω = boundaryLaw β hβ M hM ∧
      ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
          (E (ω a)) atTop K := (theorem_4_3 β hβ).1 M hM

theorem theorem_4_3_realisation (β : ℝ) (hβ : 0 < β) (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃ M : ProbabilityMeasure InterlacingArray,
      Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
      ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            ((F a).val : ℂ → ℂ) atTop K := (theorem_4_3 β hβ).2 ρ

noncomputable def matrixBoundaryLaw (M : ProbabilityMeasure InfiniteHermitian)
    (hM : UnitaryInfinityInvariant (M : Measure InfiniteHermitian)) : ProbabilityMeasure Parameters :=
  MatrixModel.matrixBoundaryLaw (boundaryTheorems 1 zero_lt_one) M
    ((infiniteInvariant_iff_unitaryInfinityInvariant _).mpr hM)

/-- Theorem 3.1, both assertions, using the literal U(infinity) action and
exact source z/N scaling. No old OV or AN input is assumed. -/
theorem theorem_3_1 :
    (∀ (M : ProbabilityMeasure InfiniteHermitian)
      (hM : UnitaryInfinityInvariant (M : Measure InfiniteHermitian)),
      ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧ M.map ω = matrixBoundaryLaw M hM ∧
        ∀ᵐ A ∂(M : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
            (E (ω A)) atTop K) ∧
    (∀ ρ : ProbabilityMeasure LaguerrePolya, ∃ M : ProbabilityMeasure InfiniteHermitian,
      UnitaryInfinityInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ) :=
  ⟨OV.theorem_3_1_convergence_unitaryInfinity (boundaryTheorems 1 zero_lt_one),
    OV.theorem_3_1_realisation_unitaryInfinity (boundaryTheorems 1 zero_lt_one)⟩

theorem theorem_3_1_convergence (M : ProbabilityMeasure InfiniteHermitian)
    (hM : UnitaryInfinityInvariant (M : Measure InfiniteHermitian)) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧ M.map ω = matrixBoundaryLaw M hM ∧
      ∀ᵐ A ∂(M : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
          (E (ω A)) atTop K := theorem_3_1.1 M hM

theorem theorem_3_1_realisation (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃ M : ProbabilityMeasure InfiniteHermitian,
      UnitaryInfinityInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ := theorem_3_1.2 ρ

/-- The concrete Gaussian/rank-one law in equation (8) has the prescribed
pure boundary; the full iid diagonal theorem is supplied by its actual proof. -/
theorem equation8Law_eq_pureBoundaryMatrixLaw (ω : Parameters) :
    equation8Law ω = pureBoundaryMatrixLaw (boundaryTheorems 1 zero_lt_one) ω :=
  MatrixModel.equation8Law_eq_pureBoundaryMatrixLaw (boundaryTheorems 1 zero_lt_one) pureDiagonalTheorem ω

theorem equation8Law_boundaryLaw (ω : Parameters) :
    MatrixModel.matrixBoundaryLaw (boundaryTheorems 1 zero_lt_one)
      (equation8Law ω) (equation8Law_invariant ω) = diracProba ω :=
  MatrixModel.equation8Law_boundaryLaw (boundaryTheorems 1 zero_lt_one) pureDiagonalTheorem ω

/-- Corollary 3.3 for the actual equation (8) matrix law, without an AN premise. -/
theorem corollary_3_3 (ω : Parameters) :
    ∀ᵐ A ∂(equation8Law ω : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
        (E ω) atTop K :=
  OV.corollary_3_3_equation8 (boundaryTheorems 1 zero_lt_one) pureDiagonalTheorem ω

/-- Unique coherent realization for every LP law, stronger than the restricted
Airy-law assertion and independent of any Airy stochastic limit theorem. -/
theorem proposition_4_8_array (β : ℝ) (hβ : 0 < β) (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃! M : ProbabilityMeasure InterlacingArray,
      Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧ RealisesLP M ρ :=
  OV.proposition_4_8_array β hβ (boundaryTheorems (β / 2) (div_pos hβ (by norm_num))) ρ

end OV.Main

namespace OV.Main
open MatrixModel

/-- Unique invariant matrix realization, with the literal unitary action. -/
theorem proposition_4_8_matrix (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃! M : ProbabilityMeasure InfiniteHermitian,
      UnitaryInfinityInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ := by
  obtain ⟨M,hM,hunique⟩ := OV.proposition_4_8_matrix (boundaryTheorems 1 zero_lt_one) ρ
  refine ⟨M, ⟨(infiniteInvariant_iff_unitaryInfinityInvariant _).mp hM.1, hM.2⟩, ?_⟩
  intro Q hQ
  exact hunique Q ⟨(infiniteInvariant_iff_unitaryInfinityInvariant _).mpr hQ.1, hQ.2⟩

open Ensembles

/-- The HP application in its full native parameter range, with AN supplied.
No named limiting point process or extra trace formula is asserted. -/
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
  Ensembles.huaPickrell_convergence_from_AN β hβ s
    (boundaryTheorems (β / 2) (div_pos hβ (by norm_num)))

/-- The IL application with the currently justified residual exponential.
The separate trace equality is deliberately not a hypothesis or a conclusion. -/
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
  Ensembles.inverseLaguerre_convergence_from_AN β hβ η
    (boundaryTheorems (β / 2) (div_pos hβ (by norm_num)))

theorem huaPickrell_matrix_convergence (s : HPParameter) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧
      (canonicalHuaPickrellMatrixLaw s).map ω =
        (canonicalHuaPickrellMatrixInput s).boundaryLaw (boundaryTheorems 1 zero_lt_one) ∧
      ∀ᵐ A ∂(canonicalHuaPickrellMatrixLaw s : Measure InfiniteHermitian),
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
            (E (ω A)) atTop K :=
  Ensembles.huaPickrell_matrix_convergence_from_AN s (boundaryTheorems 1 zero_lt_one)

theorem inverseLaguerre_matrix_convergence (η : ILParameter) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧
      (canonicalInverseLaguerreMatrixLaw η).map ω =
        (canonicalInverseLaguerreMatrixInput η).boundaryLaw (boundaryTheorems 1 zero_lt_one) ∧
      ∀ᵐ A ∂(canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian),
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
            (E (ω A)) atTop K :=
  Ensembles.inverseLaguerre_matrix_convergence_from_AN η (boundaryTheorems 1 zero_lt_one)

end OV.Main
