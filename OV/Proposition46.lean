module

public import OV.RealIdentity
public import OV.ParameterCompactness

/-!
# Proposition 4.6: real-neighbourhood convergence gives entire convergence

The proof uses compactness of the explicit parameter space and the identity
principle, avoiding Montel and Hadamard factorisation. Only the first two
derivatives at zero and pointwise convergence on a real interval are needed.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace OV

/-- The two derivatives at zero recover the scalar coordinates of renormalised polynomials. -/
theorem renormalized_moments {x : (N : ℕ) → Tuple N} {c : ℕ → ℝ} {d q : ℂ}
    (hfirst : Tendsto (fun n => deriv (renormalizedPolynomial (x n) (c n)) 0) atTop (𝓝 d))
    (hsecond : Tendsto (fun n => deriv (deriv (renormalizedPolynomial (x n) (c n))) 0) atTop (𝓝 q)) :
    Tendsto (fun n => ((x n).toParameters (c n)).gamma1) atTop (𝓝 (-d.re)) ∧
      Tendsto (fun n => ((x n).toParameters (c n)).delta) atTop (𝓝 ((-d.re) ^ 2 - q.re)) := by
  have hd : Tendsto (fun n => -(((x n).sum - c n : ℝ) : ℂ)) atTop (𝓝 d) :=
    hfirst.congr (fun n => (renormalizedPolynomial_jet (x n) (c n)).first.deriv)
  have hq : Tendsto (fun n => (((x n).sum - c n : ℝ) : ℂ) ^ 2 - ((x n).sumSq : ℂ)) atTop
      (𝓝 q) := hsecond.congr (fun n => (renormalizedPolynomial_jet (x n) (c n)).second.deriv)
  have hg : Tendsto (fun n => (x n).sum - c n) atTop (𝓝 (-d.re)) := by
    simpa only [Function.comp_def, Complex.neg_re, Complex.ofReal_re, neg_neg] using
      (Complex.continuous_re.tendsto (-d)).comp hd.neg
  have hqR : Tendsto (fun n => ((x n).sum - c n) ^ 2 - (x n).sumSq) atTop (𝓝 q.re) := by
    simpa only [Function.comp_def, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto q).comp hq
  refine ⟨hg, ?_⟩
  simpa only [sub_sub_cancel, Tuple.toParameters] using (hg.pow 2).sub hqR

/-- A stronger form of Proposition 4.6: pointwise convergence on a real interval,
plus convergence of just the two derivatives at zero, suffices. -/
theorem real_interval_convergence_entire {x : (N : ℕ) → Tuple N} {c : ℕ → ℝ}
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    (hreal : ∀ t : ℝ, t ∈ Ioo (-r) r →
      Tendsto (fun n => renormalizedPolynomial (x n) (c n) t) atTop (𝓝 (g t)))
    (hfirst : Tendsto (fun n => deriv (renormalizedPolynomial (x n) (c n)) 0) atTop
      (𝓝 (deriv g 0)))
    (hsecond : Tendsto (fun n => deriv (deriv (renormalizedPolynomial (x n) (c n))) 0) atTop
      (𝓝 (deriv (deriv g) 0))) :
    ∃ ν : Parameters, E ν = g ∧
      TendstoLocallyUniformlyOn (fun n => renormalizedPolynomial (x n) (c n)) g atTop univ := by
  let p (n : ℕ) := (x n).toParameters (c n)
  obtain ⟨hγ, hδ⟩ := renormalized_moments hfirst hsecond
  have identify (ν : Parameters) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
      (hlim : Tendsto (p ∘ ns) atTop (𝓝 ν)) : E ν = g := by
    apply entire_eq_of_real_interval (E_entire ν) hg hr
    intro t ht
    have he := (E_tendstoLocallyUniformlyOn hlim).tendsto_at (mem_univ (t : ℂ))
    have he' : Tendsto (fun n => renormalizedPolynomial (x (ns n)) (c (ns n)) t) atTop
        (𝓝 (E ν t)) := by
      simpa only [p, Function.comp_apply, Tuple.E_toParameters] using he
    exact tendsto_nhds_unique he' ((hreal t ht).comp hns)
  obtain ⟨ν, ns, hns, hlim, _, _⟩ := Parameters.exists_subseq_of_moments (ω := p) hγ hδ
  have he := identify ν ns hns.tendsto_atTop hlim
  have hp : Tendsto p atTop (𝓝 ν) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ks hks
    obtain ⟨η, ms, hms, hsub, _, _⟩ := Parameters.exists_subseq_of_moments
      (ω := p ∘ ks) (hγ.comp hks) (hδ.comp hks)
    have hη := identify η (ks ∘ ms) (hks.comp hms.tendsto_atTop) hsub
    have hην := E_injective (hη.trans he.symm)
    exact ⟨ms, hην ▸ hsub⟩
  refine ⟨ν, he, ?_⟩
  have hc := E_tendstoLocallyUniformlyOn hp
  rw [he] at hc
  simpa only [p, Tuple.E_toParameters] using hc

/-- **Proposition 4.6**, with an explicit real interval around zero. -/
theorem proposition_4_6 {x : (N : ℕ) → Tuple N} {c : ℕ → ℝ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    (hreal : TendstoUniformlyOn (fun n (t : ℝ) => renormalizedPolynomial (x n) (c n) t)
      (fun t : ℝ => g t) atTop (Ioo (-r) r))
    (hfirst : TendstoUniformlyOn (fun n (t : ℝ) => deriv (renormalizedPolynomial (x n) (c n)) t)
      (fun t : ℝ => deriv g t) atTop (Ioo (-r) r))
    (hsecond : TendstoUniformlyOn (fun n (t : ℝ) =>
        deriv (deriv (renormalizedPolynomial (x n) (c n))) t)
      (fun t : ℝ => deriv (deriv g) t) atTop (Ioo (-r) r)) :
    ∃ ν : Parameters, E ν = g ∧
      TendstoLocallyUniformlyOn (fun n => renormalizedPolynomial (x n) (c n)) g atTop univ := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  apply real_interval_convergence_entire hg hr (fun t ht => hreal.tendsto_at ht)
  · simpa using hfirst.tendsto_at h0
  · simpa using hsecond.tendsto_at h0

end OV
