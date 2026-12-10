module
public import OV.HigherOrderContinuity
public import OV.ParameterFunctions
@[expose] public section
set_option autoImplicit false
open Filter Finset Set
open scoped Topology
namespace OV.Higher

/-- The original parameter space is precisely the r=2 space, with
(delta1,delta2)=(gamma1,delta). -/
def fromOriginal (ω : OV.Parameters) : Parameters 2 (by omega) where
  pos := ω.pos
  neg := ω.neg
  moment := ![ω.gamma1, ω.delta]
  pos_nonneg := ω.pos_nonneg
  neg_nonneg := ω.neg_nonneg
  pos_ordered := ω.pos_ordered
  neg_ordered := ω.neg_ordered
  pos_summable := ω.pos_sq_summable
  neg_summable := ω.neg_sq_summable
  mass_le := ω.square_sum_le

def toOriginal (ω : Parameters 2 (by omega)) : OV.Parameters where
  pos := ω.pos
  neg := ω.neg
  gamma1 := ω.moment 0
  delta := ω.moment 1
  pos_nonneg := ω.pos_nonneg
  neg_nonneg := ω.neg_nonneg
  pos_ordered := ω.pos_ordered
  neg_ordered := ω.neg_ordered
  pos_sq_summable := ω.pos_summable
  neg_sq_summable := ω.neg_summable
  square_sum_le := ω.mass_le

def parametersTwoEquiv : OV.Parameters ≃ Parameters 2 (by omega) where
  toFun := fromOriginal
  invFun := toOriginal
  left_inv ω := by cases ω; rfl
  right_inv ω := by
    apply Parameters.coordinates_injective
    apply Prod.ext
    · rfl
    · funext j
      fin_cases j <;> simp [Parameters.coordinates, fromOriginal, toOriginal]

theorem continuous_fromOriginal : Continuous fromOriginal := by
  apply continuous_induced_rng.mpr
  change Continuous (fun ω : OV.Parameters => ((ω.pos, ω.neg), ![ω.gamma1, ω.delta]))
  apply Continuous.prodMk (continuous_fst.comp OV.Parameters.continuous_coordinates)
  apply continuous_pi
  intro j
  fin_cases j
  · exact OV.Parameters.continuous_gamma1
  · exact OV.Parameters.continuous_delta

theorem continuous_toOriginal : Continuous toOriginal := by
  apply continuous_induced_rng.mpr
  change Continuous (fun ω : Parameters 2 (by omega) =>
    ((ω.pos, ω.neg), (ω.moment 0, ω.moment 1)))
  exact (continuous_fst.comp Parameters.continuous_coordinates).prodMk
    ((Parameters.continuous_moment 0).prodMk (Parameters.continuous_moment 1))

def parametersTwoHomeomorph : OV.Parameters ≃ₜ Parameters 2 (by omega) where
  toEquiv := parametersTwoEquiv
  continuous_toFun := continuous_fromOriginal
  continuous_invFun := continuous_toOriginal

theorem factor_two (w : ℂ) : factor 2 w = OV.quadraticFactor w := by
  have hc : counterterm 2 w = w+w^2/2 := by
    rw [counterterm_eq_sum]
    norm_num [sum_range_succ]
  simp only [factor, hc, OV.quadraticFactor]

theorem E_fromOriginal (ω : OV.Parameters) (z : ℂ) : E (fromOriginal ω) z = OV.E ω z := by
  rw [OV.E_eq_quadraticProduct]
  have hp : ∀ a : ℕ → ℝ, product 2 a z = OV.quadraticProduct a z := by
    intro a
    unfold product OV.quadraticProduct
    exact tprod_congr fun i => factor_two _
  have he : prefactor (fromOriginal ω) z =
      Complex.exp (-(ω.gamma1 : ℂ)*z-(ω.delta : ℂ)/2*z^2) := by
    unfold prefactor
    simp only [Fin.sum_univ_two, fromOriginal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.val_zero, Fin.val_one]
    congr 1
    norm_num
    ring
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) he (hp ω.pos)) (hp (fun i => -ω.neg i))

end OV.Higher
