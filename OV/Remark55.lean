module
public import OV.HigherOrderEstimate
public import OV.HigherOrderTwo
/-! Remark 5.5, arXiv:2202.03362v3, with scalar genus-r products.
The printed negative exponential contains alphaPlus where alphaMinus is
required. The corrected formula is recorded in HigherOrderDefinitions.
No assertion that genus-r functions belong to the genus-one LP space is made.
-/
@[expose] public section
set_option autoImplicit false
open Filter Set
open scoped Topology
namespace OV.Higher

/-- **Remark 5.5.** Arbitrary integer order r>=2: the products exist locally
uniformly, E is entire and continuous in the product parameter topology,
the explicit l^(r+1) difference estimate holds, and coordinate convergence
implies both l^(r+1) and locally uniform convergence. -/
theorem remark_5_5 (r : ℕ) (hr : 2≤r) :
    (∀ ω : Parameters r hr,
      HasProdLocallyUniformlyOn (fun i z => factor r (z*(ω.pos i : ℂ)))
        (product r ω.pos) univ ∧
      HasProdLocallyUniformlyOn (fun i z => factor r (z*((-ω.neg i : ℝ) : ℂ)))
        (product r (fun i => -ω.neg i)) univ) ∧
    (∀ ω : Parameters r hr, Differentiable ℂ (E ω)) ∧
    Continuous (@EContinuous r hr) ∧
    (∀ (ω ν : Parameters r hr) (z : ℂ), ‖E ω z-E ν z‖≤differenceBound ω ν z) ∧
    (∀ (ω : ℕ → Parameters r hr) (ν : Parameters r hr), Tendsto ω atTop (𝓝 ν) →
      Tendsto (fun n => distance (ω n) ν) atTop (𝓝 0) ∧
      TendstoLocallyUniformlyOn (fun n => E (ω n)) (E ν) atTop univ) := by
  refine ⟨?_, E_entire, continuous_EContinuous, ?_, ?_⟩
  · intro ω
    exact ⟨product_hasProdLocallyUniformlyOn (by omega : 1≤r) ω.mass_nonneg ω.pos_rank_le,
      product_hasProdLocallyUniformlyOn (by omega : 1≤r) ω.mass_nonneg
        (fun i => by simpa only [abs_neg] using ω.neg_rank_le i)⟩
  · exact fun ω ν z => proposition_5_1 ω ν z
  · intro ω ν h
    exact ⟨distance_tendsto_zero h, E_tendstoLocallyUniformlyOn h⟩

/-- The source's Omega-hat(2)=Omega-hat includes agreement of the functions,
not just a bijection of carriers. -/
theorem remark_5_5_order_two :
    (∀ ω : OV.Parameters, parametersTwoHomeomorph ω = fromOriginal ω) ∧
    (∀ (ω : OV.Parameters) (z : ℂ), E (parametersTwoHomeomorph ω) z = OV.E ω z) :=
  ⟨fun _ => rfl, E_fromOriginal⟩
end OV.Higher
