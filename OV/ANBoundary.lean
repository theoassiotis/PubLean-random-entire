module

public import OrbitalBetaRandomEntire.PureDiagonalExport
public import OrbitalBetaRandomEntire.Theorem43Export

                                                                            

                                                                             
                                                                             
                                                                             
                                                                          
  

@[expose] public section

namespace OV.Main

/-- The proved mixture classification and measurable prescribed O–V recovery,
for every positive finite theta. -/
noncomputable def boundaryTheorems (θ : ℝ) (hθ : 0 < θ) : Orbital.BoundaryTheorems θ hθ :=
  OrbitalBetaRandomEntire.nativeBoundaryTheorems ⟨θ,hθ⟩

/-- The proved full infinite iid Gaussian/centered-Gamma diagonal law at
exactly theta=1, for the same constructed boundary mixture. -/
theorem pureDiagonalTheorem : Orbital.PureDiagonalTheorem (boundaryTheorems 1 zero_lt_one) :=
  OrbitalBetaRandomEntire.nativePureDiagonalTheorem

end OV.Main
