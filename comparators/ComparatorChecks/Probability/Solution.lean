import OV.MainResults

                                                             

set_option autoImplicit false

open OV Filter Set MeasureTheory Matrix
open OV.MatrixModel
open scoped Topology

namespace PaperComparator.Probability

theorem theorem_3_1 :
    (∀ (M : ProbabilityMeasure InfiniteHermitian)
      (hM : UnitaryInfinityInvariant (M : Measure InfiniteHermitian)),
      ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧ M.map ω = MatrixModel.matrixBoundaryLaw (OV.Main.boundaryTheorems 1 zero_lt_one) M
          ((infiniteInvariant_iff_unitaryInfinityInvariant _).mpr hM) ∧
        ∀ᵐ A ∂(M : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
            (E (ω A)) atTop K) ∧
    (∀ ρ : ProbabilityMeasure LaguerrePolya, ∃ M : ProbabilityMeasure InfiniteHermitian,
      UnitaryInfinityInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ) :=
  OV.Main.theorem_3_1

theorem corollary_3_3 (ω : Parameters) :
    ∀ᵐ A ∂(equation8Law ω : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => det (1 - (z / (N : ℂ)) • (corner N A).val))
        (E ω) atTop K :=
  OV.Main.corollary_3_3 ω

theorem theorem_4_3 (β : ℝ) (hβ : 0 < β) :
    (∀ (M : ProbabilityMeasure InterlacingArray)
      (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M),
      ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
        M.map ω = (OV.Main.boundaryTheorems (β / 2) (div_pos hβ (by norm_num))).boundaryLaw M hM ∧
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
  OV.Main.theorem_4_3 β hβ

theorem proposition_4_8_matrix (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃! M : ProbabilityMeasure InfiniteHermitian,
      UnitaryInfinityInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ :=
  OV.Main.proposition_4_8_matrix ρ

theorem proposition_4_8_array (β : ℝ) (hβ : 0 < β) (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃! M : ProbabilityMeasure InterlacingArray,
      Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧ RealisesLP M ρ :=
  OV.Main.proposition_4_8_array β hβ ρ

end PaperComparator.Probability
