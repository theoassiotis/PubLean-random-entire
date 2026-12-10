import OV.Proposition25

                                                             

set_option autoImplicit false

open OV Filter Set MeasureTheory Matrix
open scoped Topology

namespace PaperComparator.Core

theorem proposition_2_5_on_compacts (x : (N : ℕ) → Tuple N) (ω : Parameters) :
    ((∀ i, Tendsto (fun N => (x N).pos i) atTop (𝓝 (ω.pos i))) ∧
      (∀ i, Tendsto (fun N => (x N).neg i) atTop (𝓝 (ω.neg i))) ∧
      Tendsto (fun N => (x N).sum) atTop (𝓝 ω.gamma1) ∧
      Tendsto (fun N => (x N).sumSq) atTop (𝓝 ω.delta)) ↔
    ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun N => (x N).polynomial) (E ω) atTop K :=
  OV.proposition_2_5_on_compacts x ω

theorem canonicalProduct_hasProdLocallyUniformlyOn {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) :
    HasProdLocallyUniformlyOn (fun i z => factor (z * (a i : ℂ)))
      (canonicalProduct a) Set.univ :=
  OV.canonicalProduct_hasProdLocallyUniformlyOn ha

theorem E_entire (ω : Parameters) : Differentiable ℂ (E ω) :=
  OV.E_entire ω

end PaperComparator.Core
