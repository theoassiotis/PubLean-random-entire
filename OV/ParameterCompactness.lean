module

public import OV.ParameterFunctions

/-! # Compactness of parameters with bounded scalar coordinates -/

@[expose] public section

open Filter Set
open scoped Topology

namespace OV.Parameters

/-- Convergence of gamma1 and delta supplies a convergent parameter subsequence.
The root coordinates need not be assumed to converge in advance. -/
theorem exists_subseq_of_moments {ω : ℕ → Parameters} {γ δ : ℝ}
    (hg : Tendsto (fun n => (ω n).gamma1) atTop (𝓝 γ))
    (hd : Tendsto (fun n => (ω n).delta) atTop (𝓝 δ)) :
    ∃ (ν : Parameters) (ns : ℕ → ℕ), StrictMono ns ∧
      Tendsto (ω ∘ ns) atTop (𝓝 ν) ∧ ν.gamma1 = γ ∧ ν.delta = δ := by
  have hδ : 0 ≤ δ := ge_of_tendsto hd (.of_forall fun n => (ω n).delta_nonneg)
  let B := δ + 2
  let S : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | (∀ i, p.1 i ∈ Icc 0 B) ∧ (∀ i, p.2 i ∈ Icc 0 B)}
  have hS : IsCompact S :=
    (isCompact_pi_infinite (fun _ : ℕ => isCompact_Icc)).prod
      (isCompact_pi_infinite (fun _ : ℕ => isCompact_Icc))
  let Box := S ×ˢ (Icc (γ - 1) (γ + 1) ×ˢ Icc 0 (δ + 1))
  have hBox : IsCompact Box := hS.prod (isCompact_Icc.prod isCompact_Icc)
  have hK : IsCompact (coordinates ⁻¹' Box) := isClosedEmbedding_coordinates.isCompact_preimage hBox
  have hb : ∀ᶠ n in atTop, ω n ∈ coordinates ⁻¹' Box := by
    filter_upwards [hg.eventually_const_le (sub_one_lt _),
      hg.eventually_le_const (lt_add_one _), hd.eventually_le_const (lt_add_one _)] with n hlo hhi hδn
    change ((∀ i, (ω n).pos i ∈ Icc 0 B) ∧ (∀ i, (ω n).neg i ∈ Icc 0 B)) ∧
      ((ω n).gamma1 ∈ Icc (γ - 1) (γ + 1)) ∧ ((ω n).delta ∈ Icc 0 (δ + 1))
    refine ⟨⟨?_, ?_⟩, ⟨hlo, hhi⟩, ⟨(ω n).delta_nonneg, hδn⟩⟩
    · intro i
      refine ⟨(ω n).pos_nonneg i, ?_⟩
      have hi := (ω n).pos_rank_sq_le i
      dsimp [B]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg ((ω n).pos i)),
        sq_nonneg ((ω n).pos i - 1)]
    · intro i
      refine ⟨(ω n).neg_nonneg i, ?_⟩
      have hi := (ω n).neg_rank_sq_le i
      dsimp [B]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg ((ω n).neg i)),
        sq_nonneg ((ω n).neg i - 1)]
  obtain ⟨ν, _, ns, hns, hlim⟩ := hK.tendsto_subseq' hb.frequently
  exact ⟨ν, ns, hns, hlim,
    tendsto_nhds_unique ((continuous_gamma1.tendsto ν).comp hlim) (hg.comp hns.tendsto_atTop),
    tendsto_nhds_unique ((continuous_delta.tendsto ν).comp hlim) (hd.comp hns.tendsto_atTop)⟩

end OV.Parameters
