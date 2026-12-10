module

public import OV.ExponentialVariation

/-! # Proposition 5.1, with an explicit universal constant

The proof uses scalar mean-value estimates, finite-product telescoping and
Hölder's inequality. It does not require regularised operator determinants.
-/

@[expose] public section

namespace OV

/-- Equation (20), with the absolute constant L=10. -/
theorem proposition_5_1_bound (ω ν : Parameters) (z : ℂ) :
    ‖E ω z - E ν z‖ ≤
      Real.exp (|ω.gamma1| * ‖z‖ + 5 * ω.delta * ‖z‖ ^ 2) *
        (Real.exp (|ω.gamma1 - ν.gamma1| * ‖z‖ + |ω.delta - ν.delta| / 2 * ‖z‖ ^ 2) - 1) +
      ‖z‖ * (cubicDistanceCube ω ν) ^ (1 / 3 : ℝ) *
        Real.exp (|ν.gamma1| * ‖z‖ + ν.delta / 2 * ‖z‖ ^ 2 +
          10 * (‖z‖ * (Real.sqrt ω.delta + Real.sqrt ν.delta) + 1) ^ 3) := by
  have he : E ω z - E ν z = quadraticPart ω z * (gaussianPart ω z - gaussianPart ν z) +
      gaussianPart ν z * (quadraticPart ω z - quadraticPart ν z) := by
    rw [E_eq_parts, E_eq_parts]
    ring
  rw [he]
  calc
    _ ≤ ‖quadraticPart ω z‖ * ‖gaussianPart ω z - gaussianPart ν z‖ +
        ‖gaussianPart ν z‖ * ‖quadraticPart ω z - quadraticPart ν z‖ := by
      simpa only [norm_mul] using norm_add_le
        (quadraticPart ω z * (gaussianPart ω z - gaussianPart ν z))
        (gaussianPart ν z * (quadraticPart ω z - quadraticPart ν z))
    _ ≤ Real.exp ((9 / 2 : ℝ) * ω.delta * ‖z‖ ^ 2) *
          (Real.exp (|ω.gamma1| * ‖z‖ + ω.delta / 2 * ‖z‖ ^ 2) *
            (Real.exp (|ω.gamma1 - ν.gamma1| * ‖z‖ + |ω.delta - ν.delta| / 2 * ‖z‖ ^ 2) - 1)) +
        Real.exp (|ν.gamma1| * ‖z‖ + ν.delta / 2 * ‖z‖ ^ 2) *
          (‖z‖ * (cubicDistanceCube ω ν) ^ (1 / 3 : ℝ) *
            Real.exp (10 * (‖z‖ * (Real.sqrt ω.delta + Real.sqrt ν.delta) + 1) ^ 3)) := by
      exact add_le_add
        (mul_le_mul (norm_quadraticPart_le ω z) (gaussianPart_diff_le ω ν z)
          (norm_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul (norm_gaussianPart_le ν z) (quadraticPart_diff_le ω ν z)
          (norm_nonneg _) (Real.exp_pos _).le)
    _ = _ := by
      have hfirst : Real.exp ((9 / 2 : ℝ) * ω.delta * ‖z‖ ^ 2) *
          Real.exp (|ω.gamma1| * ‖z‖ + ω.delta / 2 * ‖z‖ ^ 2) =
            Real.exp (|ω.gamma1| * ‖z‖ + 5 * ω.delta * ‖z‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Real.exp_add (|ν.gamma1| * ‖z‖ + ν.delta / 2 * ‖z‖ ^ 2)]
      linear_combination (Real.exp (|ω.gamma1 - ν.gamma1| * ‖z‖ +
        |ω.delta - ν.delta| / 2 * ‖z‖ ^ 2) - 1) * hfirst

/-- **Proposition 5.1**. One absolute constant works for all parameters and z. -/
theorem proposition_5_1 : ∃ L : ℝ, 0 < L ∧ ∀ (ω ν : Parameters) (z : ℂ),
    ‖E ω z - E ν z‖ ≤
      Real.exp (|ω.gamma1| * ‖z‖ + 5 * ω.delta * ‖z‖ ^ 2) *
        (Real.exp (|ω.gamma1 - ν.gamma1| * ‖z‖ + |ω.delta - ν.delta| / 2 * ‖z‖ ^ 2) - 1) +
      ‖z‖ * (∑' i, (|ω.pos i - ν.pos i| ^ 3 + |ω.neg i - ν.neg i| ^ 3)) ^ (1 / 3 : ℝ) *
        Real.exp (|ν.gamma1| * ‖z‖ + ν.delta / 2 * ‖z‖ ^ 2 +
          L * (‖z‖ * (Real.sqrt ω.delta + Real.sqrt ν.delta) + 1) ^ 3) :=
  ⟨10, by norm_num, proposition_5_1_bound⟩

end OV
