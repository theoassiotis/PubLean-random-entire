module

import OV.MainResults
import OV.BesselIdentification
import OV.HuaPickrellIdentification
import OV.HuaPickrellPVBridge
import OV.Remark55


import OV.Proposition25
import OV.Proposition56
import OV.Theorem43
import OV.ArrayRealisation
import OV.CubicContinuity
import OV.Proposition46
import OV.PositiveZeros
import OV.Proposition57
import OV.ProductBounds
import OV.MatrixOrbital
import OV.MatrixClassification
import OV.HermitianCompression
import OV.MatrixProjective
import OV.HaarBranchingReduction
import OV.Proposition51
import OV.HaarDirichlet
import OV.AiryBridge
import OV.MatrixRealisation
import OV.IndependentSeries
import OV.GaussianRankOneMoments
import OV.RankOneSeriesInvariance
import OV.UpperGaussianIndependence
import OV.Equation8Invariance
import OV.PureBoundaryIdentification
import OV.UnitaryInfinityApplications
import OV.EnsembleMatrixApplications
import OV.NormalizedEnsembleApplications
import OV.EnsembleConsistencyReduction
import OV.EnsembleSimpleRows
import OV.NeretinLaguerreIntegral
import OV.InverseLaguerreCanonicalApplications
import OV.HuaPickrellCanonicalApplications
import OV.ComplexSquaredRadiusVolume
import OV.WeylIntegration
import OV.EnsembleNormalization
import OV.HuaPickrellIntegrability
import OV.AlmostSureBridge
import OV.StateSpaces
import OV.OrbitalPolynomial
import OV.DixonAnderson
import OV.TailMarkov
import OV.InfiniteOrbital
import OV.TailConditioning
import OV.OrbitalLimits
import OV.OrbitalWeak
import OV.OrbitalTrace

/-!
The default build checks that the final theorem and canonical-product construction
use only Lean's standard logical axioms. Any new axiom, including a proof placeholder,
changes these messages and makes the build fail.
-/

/-- info: 'OV.proposition_2_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.proposition_2_5

/-- info: 'OV.proposition_2_5_on_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.proposition_2_5_on_compacts

/-- info: 'OV.canonicalProduct_tendstoLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.canonicalProduct_tendstoLocallyUniformlyOn

/-- info: 'OV.canonicalProduct_entire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.canonicalProduct_entire

/-- info: 'OV.E_entire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.E_entire

/-- info: 'OV.ae_scaled_characteristic_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.ae_scaled_characteristic_converges

/-- info: 'OV.ae_scaled_characteristic_converges_on_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.ae_scaled_characteristic_converges_on_compacts

/-- info: 'OV.Parameters.isClosedEmbedding_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Parameters.isClosedEmbedding_coordinates

/-- info: 'OV.InterlacingArray.isClosedEmbedding_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.InterlacingArray.isClosedEmbedding_row

/-- info: 'OV.Orbital.weightedDeletePolynomial_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.weightedDeletePolynomial_natDegree

/-- info: 'OV.Orbital.existsUnique_interlacing_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.existsUnique_interlacing_roots

/-- info: 'OV.Orbital.weightedDeletePolynomial_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.weightedDeletePolynomial_splits

/-- info: 'OV.Orbital.continuous_interlacingRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.continuous_interlacingRoots

/-- info: 'OV.Orbital.symmetricDirichlet_ae_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.symmetricDirichlet_ae_pos

/-- info: 'OV.Orbital.dixonAndersonKernel_isMarkovKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.dixonAndersonKernel_isMarkovKernel

/-- info: 'OV.Orbital.dixonAndersonKernel_interlaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.dixonAndersonKernel_interlaces

/-- info: 'OV.Orbital.continuous_dixonAndersonProbability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.continuous_dixonAndersonProbability

/-- info: 'OV.Orbital.downLink_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.downLink_comp

/-- info: 'OV.Orbital.orbitalKernel_ae_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.orbitalKernel_ae_interlacing

/-- info: 'OV.Orbital.orbitalKernel_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.orbitalKernel_restrict

/-- info: 'OV.Orbital.CoherentRows.finiteLaw_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.CoherentRows.finiteLaw_restrict

/-- info: 'OV.Orbital.finiteLaw_tail_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.finiteLaw_tail_event

/-- info: 'OV.Orbital.CoherentArrayLaw.coherentRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.CoherentArrayLaw.coherentRows

/-- info: 'OV.Orbital.tailSigma_eq_iSup_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.tailSigma_eq_iSup_rows

/-- info: 'OV.Orbital.CoherentArrayLaw.tail_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.CoherentArrayLaw.tail_event

/-- info: 'OV.Orbital.rawArrayLaw_ae_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.rawArrayLaw_ae_interlacing

/-- info: 'OV.Orbital.infiniteArrayLaw_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.infiniteArrayLaw_finite

/-- info: 'OV.Orbital.existsUnique_coherentArrayLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.existsUnique_coherentArrayLaw

/-- info: 'OV.Orbital.coherentRows_iff_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.coherentRows_iff_existsUnique

/-- info: 'OV.Orbital.coherentArrayLawEquivRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.coherentArrayLawEquivRows

/-- info: 'OV.Orbital.coherentArrayLaw_iff_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.coherentArrayLaw_iff_markov

/-- info: 'OV.Orbital.CoherentArrayLaw.condition_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.CoherentArrayLaw.condition_tail

/-- info: 'OV.Orbital.ExtremalCoherentArrayLaw.tail_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.ExtremalCoherentArrayLaw.tail_zero_one

/-- info: 'OV.Orbital.ExtremalCoherentArrayLaw.isZeroOneMeasure_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.ExtremalCoherentArrayLaw.isZeroOneMeasure_tail

/-- info: 'OV.Orbital.CoherentArrayLaw.condExp_restricted_orbitalAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.CoherentArrayLaw.condExp_restricted_orbitalAverage

/-- info: 'OV.Reverse.maximal_condExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Reverse.maximal_condExp

/-- info: 'OV.Reverse.ae_tendsto_condExp_iInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Reverse.ae_tendsto_condExp_iInf

/-- info: 'OV.Reverse.tendsto_L1_condExp_iInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Reverse.tendsto_L1_condExp_iInf

/-- info: 'OV.Orbital.CoherentArrayLaw.ae_tendsto_orbitalAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OV.Orbital.CoherentArrayLaw.ae_tendsto_orbitalAverage

/-- info: 'OV.Orbital.ExtremalCoherentArrayLaw.ae_tendsto_orbitalAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.ExtremalCoherentArrayLaw.ae_tendsto_orbitalAverage

/-- info: 'OV.Orbital.ExtremalCoherentArrayLaw.ae_tendsto_orbitalAverage_countable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.ExtremalCoherentArrayLaw.ae_tendsto_orbitalAverage_countable

/-- info: 'OV.ae_tendsto_probabilityMeasure_of_measurableSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.ae_tendsto_probabilityMeasure_of_measurableSet

/-- info: 'OV.Orbital.restrictedOrbitalProbability_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.restrictedOrbitalProbability_eq_map

/-- info: 'OV.Orbital.ExtremalCoherentArrayLaw.ae_tendsto_orbital_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.ExtremalCoherentArrayLaw.ae_tendsto_orbital_set

/-- info: 'OV.Orbital.proposition_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.proposition_3_1

/-- info: 'OV.Orbital.ExtremalCoherentArrayLaw.ae_tendsto_restrictedOrbitalProbability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.ExtremalCoherentArrayLaw.ae_tendsto_restrictedOrbitalProbability

/-- info: 'OV.Orbital.ExtremalCoherentArrayLaw.exists_orbitalApproximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.ExtremalCoherentArrayLaw.exists_orbitalApproximation

/-- info: 'OV.Orbital.interlacingRoots_trace_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.interlacingRoots_trace_difference

/-- info: 'OV.Orbital.dixonAndersonKernel_trace_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.dixonAndersonKernel_trace_difference

/-- info: 'OV.Orbital.dixonAndersonKernel_trace_difference_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.dixonAndersonKernel_trace_difference_gamma

/-- info: 'OV.E_tendstoLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.E_tendstoLocallyUniformlyOn

/-- info: 'OV.continuous_EContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.continuous_EContinuous

/-- info: 'OV.E_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.E_injective

/-- info: 'OV.tendsto_parameters_of_EContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.tendsto_parameters_of_EContinuous

/-- info: 'OV.parameterHomeomorphLP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.parameterHomeomorphLP

/-- info: 'OV.parameterMeasurableEquivLP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.parameterMeasurableEquivLP

/-- info: 'OV.proposition_5_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.proposition_5_6

/-- info: 'OV.parameterLawPushforward_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.parameterLawPushforward_apply

/-- info: 'OV.existsUnique_parameterLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.existsUnique_parameterLaw

/-- info: 'OV.parameterLawHomeomorphLP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.parameterLawHomeomorphLP

/-- info: 'OV.Orbital.BoundaryTheorems.exists_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.BoundaryTheorems.exists_boundary

/-- info: 'OV.map_parameterFunctionLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.map_parameterFunctionLaw

/-- info: 'OV.theorem_4_3_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.theorem_4_3_convergence

/-- info: 'OV.theorem_4_3_limitLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.theorem_4_3_limitLaw

/-- info: 'OV.theorem_4_3_randomArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.theorem_4_3_randomArray

/-- info: 'OV.theorem_4_3_realisation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.theorem_4_3_realisation

/-- info: 'OV.theorem_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.theorem_4_3

/-- info: 'OV.lemma_5_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.lemma_5_3

/-- info: 'OV.proposition_4_8_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.proposition_4_8_array

/-- info: 'OV.Tuple.E_toParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Tuple.E_toParameters

/-- info: 'OV.Parameters.exists_subseq_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Parameters.exists_subseq_of_moments

/-- info: 'OV.entire_eq_of_real_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.entire_eq_of_real_interval

/-- info: 'OV.real_interval_convergence_entire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.real_interval_convergence_entire

/-- info: 'OV.proposition_4_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.proposition_4_6

/-- info: 'OV.remark_2_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.remark_2_7

/-- info: 'OV.proposition_5_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.proposition_5_7

/-- info: 'OV.norm_quadraticProduct_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.norm_quadraticProduct_le

/-- info: 'OV.MatrixModel.continuous_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.continuous_eigenvalues

/-- info: 'OV.MatrixModel.eigenvalues_eq_iff_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.eigenvalues_eq_iff_conjugate

/-- info: 'OV.MatrixModel.matrixOrbitalKernel_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.matrixOrbitalKernel_invariant

/-- info: 'OV.MatrixModel.invariantSpectralEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.invariantSpectralEquiv

/-- info: 'OV.MatrixModel.compression_charpoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.compression_charpoly_eval

/-- info: 'OV.MatrixModel.eigenvalues_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.eigenvalues_compression

/-- info: 'OV.MatrixModel.eigenvalues_interlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.eigenvalues_interlace

/-- info: 'OV.MatrixModel.continuous_cornerArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.continuous_cornerArray

/-- info: 'OV.MatrixModel.invariant_eq_of_cornerArray_law_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.invariant_eq_of_cornerArray_law_eq

/-- info: 'OV.MatrixModel.matrixLawEquivCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.matrixLawEquivCorners

/-- info: 'OV.MatrixModel.infiniteMatrixLaw_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.infiniteMatrixLaw_invariant

/-- info: 'OV.MatrixModel.compression_spectrum_law_of_haarRowDirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.compression_spectrum_law_of_haarRowDirichlet

/-- info: 'OV.proposition_5_1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.proposition_5_1_bound

/-- info: 'OV.proposition_5_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.proposition_5_1

/-- info: 'OV.proposition_4_7_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.proposition_4_7_analytic

/-- info: 'OV.softEdgePolynomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.softEdgePolynomial_eq

/-- info: 'OV.MatrixModel.exists_unitary_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.exists_unitary_row

/-- info: 'OV.MatrixModel.normalizedGaussian_eq_haar_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.normalizedGaussian_eq_haar_column

/-- info: 'OV.MatrixModel.stdGaussian_complex_halfSquared_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.stdGaussian_complex_halfSquared_gamma

/-- info: 'OV.MatrixModel.haarRowDirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.haarRowDirichlet

/-- info: 'OV.MatrixModel.matrixOrbitalKernel_compression_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.matrixOrbitalKernel_compression_spectrum

/-- info: 'OV.MatrixModel.invariant_cornerArray_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.invariant_cornerArray_coherent

/-- info: 'OV.MatrixModel.matrixArrayEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.matrixArrayEquiv

/-- info: 'OV.theorem_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.theorem_3_1

/-- info: 'OV.proposition_4_8_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.proposition_4_8_matrix

/-- info: 'OV.corollary_3_3_boundaryLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.corollary_3_3_boundaryLaw

/-- info: 'OV.MatrixModel.equation8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.equation8

/-- info: 'OV.MatrixModel.rankOnePartial_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.rankOnePartial_tendsto

/-- info: 'OV.Series.ae_summable_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Series.ae_summable_conditional

/-- info: 'OV.Series.ae_summable_weighted_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Series.ae_summable_weighted_complex

/-- info: 'OV.MatrixModel.standardComplexGaussian_normSq_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.standardComplexGaussian_normSq_gamma

/-- info: 'OV.MatrixModel.integral_gamma_one_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.integral_gamma_one_pow

/-- info: 'OV.MatrixModel.equation8_ae_series_converge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.equation8_ae_series_converge

/-- info: 'OV.MatrixModel.measurable_equation8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.measurable_equation8

/-- info: 'OV.MatrixModel.equation8InputLaw_ae_series_converge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.equation8InputLaw_ae_series_converge

/-- info: 'OV.MatrixModel.rankOneSeriesLaw_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.rankOneSeriesLaw_invariant

/-- info: 'OV.MatrixModel.gaussianHermitianLaw_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianHermitianLaw_invariant

/-- info: 'OV.MatrixModel.gaussianHermitianLaw_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianHermitianLaw_diagonal

/-- info: 'OV.MatrixModel.gaussianHermitianLaw_offDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianHermitianLaw_offDiagonal

/-- info: 'OV.MatrixModel.gaussianHermitian_upper_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianHermitian_upper_independent

/-- info: 'OV.MatrixModel.gueLaw_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gueLaw_invariant

/-- info: 'OV.MatrixModel.equation8Law_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.equation8Law_invariant

/-- info: 'OV.equation8_random_boundary_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.equation8_random_boundary_convergence

/-- info: 'OV.MatrixModel.invariant_eq_of_realDiagonal_law_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.invariant_eq_of_realDiagonal_law_eq

/-- info: 'OV.MatrixModel.infiniteInvariant_eq_of_diagonal_law_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.infiniteInvariant_eq_of_diagonal_law_eq

/-- info: 'OV.MatrixModel.equation8Law_joint_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.equation8Law_joint_diagonal

/-- info: 'OV.MatrixModel.equation8Law_eq_pureBoundaryMatrixLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.equation8Law_eq_pureBoundaryMatrixLaw

/-- info: 'OV.MatrixModel.equation8Law_boundaryLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.equation8Law_boundaryLaw

/-- info: 'OV.corollary_3_3_equation8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.corollary_3_3_equation8

/-- info: 'OV.MatrixModel.infiniteInvariant_iff_unitaryInfinityInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.infiniteInvariant_iff_unitaryInfinityInvariant

/-- info: 'OV.MatrixModel.unitaryInfinityOf_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.unitaryInfinityOf_injective

/-- info: 'OV.theorem_3_1_convergence_unitaryInfinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.theorem_3_1_convergence_unitaryInfinity

/-- info: 'OV.theorem_3_1_realisation_unitaryInfinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.theorem_3_1_realisation_unitaryInfinity

/-- info: 'OV.MatrixModel.equation8Law_unitaryInfinityInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.equation8Law_unitaryInfinityInvariant

/-! Concrete ensembles: all external inputs remain explicit arguments. -/

/-- info: 'OV.Ensembles.hpOneBody_eq_complexPowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpOneBody_eq_complexPowers

/-- info: 'OV.Ensembles.chamberVolume_map_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.chamberVolume_map_x

/-- info: 'OV.Ensembles.hpUnnormalized_zero_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpUnnormalized_zero_mass

/-- info: 'OV.Ensembles.ilUnnormalized_zero_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.ilUnnormalized_zero_mass

/-- info: 'OV.Ensembles.integrable_hpOneBody_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.integrable_hpOneBody_one

/-- info: 'OV.Ensembles.CoherentDensityFamily.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.CoherentDensityFamily.unique

/-- info: 'OV.Ensembles.CoherentDensityFamily.limitLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.CoherentDensityFamily.limitLaw

/-- info: 'OV.Ensembles.huaPickrellRows_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrellRows_apply

/-- info: 'OV.Ensembles.inverseLaguerreRows_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreRows_apply

/-- info: 'OV.Ensembles.huaPickrell_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_convergence

/-- info: 'OV.Ensembles.inverseLaguerre_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_convergence

/-- info: 'OV.Ensembles.measurableSet_positiveBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.measurableSet_positiveBoundary

/-- info: 'OV.Ensembles.inverseLaguerre_boundary_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_boundary_support

/-- info: 'OV.Ensembles.inverseLaguerre_boundary_pureProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_boundary_pureProduct

/-- info: 'OV.Ensembles.CoherentDensityFamily.matrixLaw_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.CoherentDensityFamily.matrixLaw_corner

/-- info: 'OV.Ensembles.CoherentDensityFamily.matrixLaw_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.CoherentDensityFamily.matrixLaw_unique

/-- info: 'OV.Ensembles.huaPickrell_matrix_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_matrix_convergence

/-- info: 'OV.Ensembles.inverseLaguerre_matrix_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_matrix_convergence

/-- info: 'OV.Ensembles.inverseLaguerre_matrix_boundary_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_matrix_boundary_support

/-! Internal normalization: no finite-mass source premises remain. -/

/-- info: 'OV.Ensembles.vandermondePower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.vandermondePower_le

/-- info: 'OV.Ensembles.hpWeight_le_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpWeight_le_product

/-- info: 'OV.Ensembles.hpUnnormalized_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpUnnormalized_positive

/-- info: 'OV.Ensembles.ilUnnormalized_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.ilUnnormalized_positive

/-- info: 'OV.Ensembles.integrable_hpWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.integrable_hpWeight

/-- info: 'OV.Ensembles.hpUnnormalized_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpUnnormalized_mass

/-- info: 'OV.Ensembles.integrableOn_inverseGammaWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.integrableOn_inverseGammaWeight

/-- info: 'OV.Ensembles.integrable_ilEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.integrable_ilEnvelope

/-- info: 'OV.Ensembles.integrable_ilWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.integrable_ilWeight

/-- info: 'OV.Ensembles.ilUnnormalized_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.ilUnnormalized_mass

/-- info: 'OV.Ensembles.huaPickrellInput_iff_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrellInput_iff_consistency

/-- info: 'OV.Ensembles.inverseLaguerreInput_iff_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreInput_iff_consistency

/-- info: 'OV.Ensembles.huaPickrellArrayLaw_rowLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrellArrayLaw_rowLaw

/-- info: 'OV.Ensembles.inverseLaguerreArrayLaw_rowLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreArrayLaw_rowLaw

/-- info: 'OV.Ensembles.huaPickrell_convergence_of_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_convergence_of_consistent

/-- info: 'OV.Ensembles.inverseLaguerre_convergence_of_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_convergence_of_consistent

/-- info: 'OV.Ensembles.huaPickrellMatrixLaw_spectralRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrellMatrixLaw_spectralRows

/-- info: 'OV.Ensembles.inverseLaguerreMatrixLaw_spectralRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreMatrixLaw_spectralRows

/-- info: 'OV.Ensembles.huaPickrell_matrix_convergence_of_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_matrix_convergence_of_consistent

/-- info: 'OV.Ensembles.inverseLaguerre_matrix_convergence_of_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_matrix_convergence_of_consistent

/-! Dixon–Anderson density: proved from the actual Gamma/root kernel. -/

/-- info: 'OV.Orbital.weightedDeletePolynomial_residueWeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.weightedDeletePolynomial_residueWeights

/-- info: 'OV.Orbital.residueWeights_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.residueWeights_sum

/-- info: 'OV.Orbital.interlacingHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.interlacingHomeomorph

/-- info: 'OV.Orbital.openInterlacingHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.openInterlacingHomeomorph

/-- info: 'OV.Orbital.dixonAndersonKernel_ae_strictInterlaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.dixonAndersonKernel_ae_strictInterlaces

/-- info: 'OV.Orbital.abs_det_rootCoefficientMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.abs_det_rootCoefficientMatrix

/-- info: 'OV.Orbital.abs_det_gammaRootJacobianMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.abs_det_gammaRootJacobianMatrix

/-- info: 'OV.Orbital.hasFDerivAt_gammaRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.hasFDerivAt_gammaRootMap

/-- info: 'OV.Orbital.gammaRootMap_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.gammaRootMap_injOn

/-- info: 'OV.Orbital.gammaRootMap_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.gammaRootMap_image

/-- info: 'OV.Orbital.lintegral_gammaRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_gammaRootMap

/-- info: 'OV.finiteProduct_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.finiteProduct_withDensity

/-- info: 'OV.Orbital.gammaVector_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.gammaVector_density

/-- info: 'OV.Orbital.lintegral_dixonAndersonKernel_augmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_dixonAndersonKernel_augmented

/-- info: 'OV.Orbital.gammaRoot_density_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.gammaRoot_density_factorization

/-- info: 'OV.Orbital.lintegral_gammaRootDomain_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_gammaRootDomain_separated

/-- info: 'OV.Orbital.dixonAndersonKernel_density_residues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.dixonAndersonKernel_density_residues

/-- info: 'OV.Orbital.residueDensityReal_eq_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.residueDensityReal_eq_standard

/-- info: 'OV.Orbital.open_closed_gap_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.open_closed_gap_restrict

/-- info: 'OV.Orbital.dixonAndersonDensityReal_eq_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.dixonAndersonDensityReal_eq_source

/-- info: 'OV.Orbital.dixonAndersonKernel_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.dixonAndersonKernel_density

/-- info: 'OV.Orbital.dixonAndersonDensity_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.dixonAndersonDensity_normalized

/-- info: 'OV.Ensembles.huaPickrellRow_ae_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrellRow_ae_strictAnti

/-- info: 'OV.Ensembles.inverseLaguerreRow_ae_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreRow_ae_strictAnti

/-- info: 'OV.Ensembles.normalize_comp_of_proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.normalize_comp_of_proportional

/-- info: 'OV.Ensembles.coherentRows_iff_raw_proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.coherentRows_iff_raw_proportional

/-- info: 'OV.Ensembles.huaPickrellConsistency_iff_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrellConsistency_iff_raw

/-- info: 'OV.Ensembles.inverseLaguerreConsistency_iff_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreConsistency_iff_raw

/-! Neretin Laguerre integral, internally proved from Gamma normalization. -/

/-- info: 'OV.Orbital.borderedPolynomial_isMonicOfDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.borderedPolynomial_isMonicOfDegree

/-- info: 'OV.Orbital.borderedPolynomial_coeff_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.borderedPolynomial_coeff_trace

/-- info: 'OV.Orbital.exists_bordered_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.exists_bordered_roots

/-- info: 'OV.Orbital.borderedPolynomial_reverseResidues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.borderedPolynomial_reverseResidues

/-- info: 'OV.Orbital.borderedRoots_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.borderedRoots_positive_iff

/-- info: 'OV.Orbital.reverseRootMap_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.reverseRootMap_injOn

/-- info: 'OV.Orbital.reverseRootMap_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.reverseRootMap_image

/-- info: 'OV.Orbital.laguerreRootMap_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.laguerreRootMap_image

/-- info: 'OV.Orbital.abs_det_reverseRootJacobianMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.abs_det_reverseRootJacobianMatrix

/-- info: 'OV.Orbital.hasFDerivAt_reverseRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.hasFDerivAt_reverseRootMap

/-- info: 'OV.Orbital.hasFDerivAt_laguerreRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.hasFDerivAt_laguerreRootMap

/-- info: 'OV.Orbital.abs_det_laguerreRootDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.abs_det_laguerreRootDerivative

/-- info: 'OV.Orbital.lintegral_laguerreRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_laguerreRootMap

/-- info: 'OV.Orbital.laguerreRootMap_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.laguerreRootMap_product

/-- info: 'OV.Orbital.lintegral_mixedGammaPDFReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_mixedGammaPDFReal

/-- info: 'OV.Orbital.laguerreInterlacingWeight_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.laguerreInterlacingWeight_factorization

/-- info: 'OV.Orbital.neretin_laguerre_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.neretin_laguerre_integral

/-- info: 'OV.Orbital.laguerreRootFactor_eq_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.laguerreRootFactor_eq_source

/-- info: 'OV.Orbital.neretin_laguerre_integral_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.neretin_laguerre_integral_source

/-- info: 'OV.Orbital.neretin_laguerre_integral_inverse_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.neretin_laguerre_integral_inverse_parameters

/-! Inverse-Laguerre consistency, now internally proved. -/

/-- info: 'OV.Orbital.reciprocalReverse_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.reciprocalReverse_involutive

/-- info: 'OV.Orbital.reciprocalReverse_image_positiveUpperGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.reciprocalReverse_image_positiveUpperGap

/-- info: 'OV.Orbital.hasFDerivAt_reciprocalReverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.hasFDerivAt_reciprocalReverse

/-- info: 'OV.Orbital.abs_det_reciprocalReverseDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.abs_det_reciprocalReverseDerivative

/-- info: 'OV.Orbital.lintegral_reciprocalReverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_reciprocalReverse

/-- info: 'OV.Orbital.abs_det_vandermonde_reciprocalReverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.abs_det_vandermonde_reciprocalReverse

/-- info: 'OV.Orbital.reciprocalReverse_cross_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.reciprocalReverse_cross_rpow

/-- info: 'OV.Orbital.reciprocalLaguerreWeight_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.reciprocalLaguerreWeight_factorization

/-- info: 'OV.Orbital.lintegral_reciprocalLaguerreWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_reciprocalLaguerreWeight

/-- info: 'OV.Orbital.reciprocalLaguerreRootFactor_eq_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.reciprocalLaguerreRootFactor_eq_source

/-- info: 'OV.Orbital.reciprocal_laguerre_integral_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.reciprocal_laguerre_integral_source

/-- info: 'OV.Ensembles.ilAdjacentConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.ilAdjacentConstant_pos

/-- info: 'OV.Ensembles.ilAdjacentIntegrand_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.ilAdjacentIntegrand_factorization

/-- info: 'OV.Ensembles.reciprocal_laguerre_integral_inverse_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.reciprocal_laguerre_integral_inverse_parameters

/-- info: 'OV.Ensembles.ilAdjacentIntegrand_eq_weight_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.ilAdjacentIntegrand_eq_weight_density

/-- info: 'OV.Ensembles.inverseLaguerre_adjacent_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_adjacent_integral

/-- info: 'OV.Orbital.dixonAnderson_comp_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.dixonAnderson_comp_density

/-- info: 'OV.Ensembles.ilUnnormalized_map_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.ilUnnormalized_map_x

/-- info: 'OV.Ensembles.inverseLaguerre_adjacent_integral_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_adjacent_integral_all

/-- info: 'OV.Ensembles.lintegral_openInterlacingDensity_il' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.lintegral_openInterlacingDensity_il

/-- info: 'OV.Ensembles.inverseLaguerre_raw_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_raw_comp

/-- info: 'OV.Ensembles.inverseLaguerre_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_consistent

/-- info: 'OV.Ensembles.canonicalInverseLaguerreInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalInverseLaguerreInput

/-- info: 'OV.Ensembles.canonicalInverseLaguerreArrayLaw_rowLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalInverseLaguerreArrayLaw_rowLaw

/-- info: 'OV.Ensembles.inverseLaguerre_convergence_from_AN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_convergence_from_AN

/-- info: 'OV.Ensembles.canonicalInverseLaguerreMatrixInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalInverseLaguerreMatrixInput

/-- info: 'OV.Ensembles.canonicalInverseLaguerreMatrixLaw_spectralRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalInverseLaguerreMatrixLaw_spectralRows

/-- info: 'OV.Ensembles.inverseLaguerre_matrix_convergence_from_AN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerre_matrix_convergence_from_AN

/-! Full complex-parameter Hua–Pickrell consistency, internally proved. -/

/-- info: 'OV.Orbital.huaRootMap_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.huaRootMap_injOn

/-- info: 'OV.Orbital.huaRootMap_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.huaRootMap_image

/-- info: 'OV.Orbital.hasFDerivAt_huaRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.hasFDerivAt_huaRootMap

/-- info: 'OV.Orbital.abs_det_huaRootDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.abs_det_huaRootDerivative

/-- info: 'OV.Orbital.lintegral_huaRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_huaRootMap

/-- info: 'OV.Orbital.bordered_complex_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.bordered_complex_product

/-- info: 'OV.Orbital.huaRootMap_complex_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.huaRootMap_complex_product

/-- info: 'OV.Orbital.interlacing_arctan_sum_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.interlacing_arctan_sum_bounds

/-- info: 'OV.Orbital.huaRootMap_modulus_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.huaRootMap_modulus_product

/-- info: 'OV.Orbital.huaRootMap_log_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.huaRootMap_log_difference

/-- info: 'OV.Orbital.huaRootMap_arctan_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.huaRootMap_arctan_sum

/-- info: 'OV.Orbital.huaRootMap_cross_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.huaRootMap_cross_rpow

/-- info: 'OV.Orbital.huaInterlacingWeight_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.huaInterlacingWeight_factorization

/-- info: 'OV.Orbital.hua_interlacing_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.hua_interlacing_integral

/-- info: 'OV.Ensembles.hpAdjacentIntegrand_eq_weight_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpAdjacentIntegrand_eq_weight_density

/-- info: 'OV.Ensembles.hpAdjacentIntegrand_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpAdjacentIntegrand_factorization

/-- info: 'OV.Ensembles.hpLowerFactor_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpLowerFactor_identity

/-- info: 'OV.Ensembles.huaPickrell_adjacent_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_adjacent_integral

/-- info: 'OV.Ensembles.hpUnnormalized_map_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpUnnormalized_map_x

/-- info: 'OV.Ensembles.huaPickrell_adjacent_integral_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_adjacent_integral_all

/-- info: 'OV.Ensembles.lintegral_openInterlacingDensity_hp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.lintegral_openInterlacingDensity_hp

/-- info: 'OV.Ensembles.huaPickrell_raw_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_raw_comp

/-- info: 'OV.Ensembles.huaPickrell_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_consistent

/-- info: 'OV.Ensembles.hpAdjacentConstant_eq_mass_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpAdjacentConstant_eq_mass_ratio

/-- info: 'OV.Ensembles.hpAdjacentConstant_pos_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpAdjacentConstant_pos_finite

/-- info: 'OV.Ensembles.canonicalHuaPickrellInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalHuaPickrellInput

/-- info: 'OV.Ensembles.canonicalHuaPickrellArrayLaw_rowLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalHuaPickrellArrayLaw_rowLaw

/-- info: 'OV.Ensembles.huaPickrell_convergence_from_AN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_convergence_from_AN

/-- info: 'OV.Ensembles.canonicalHuaPickrellMatrixInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalHuaPickrellMatrixInput

/-- info: 'OV.Ensembles.canonicalHuaPickrellMatrixLaw_spectralRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalHuaPickrellMatrixLaw_spectralRows

/-- info: 'OV.Ensembles.huaPickrell_matrix_convergence_from_AN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.huaPickrell_matrix_convergence_from_AN

/-! Independent-entry Hermitian Lebesgue measure and border integration. -/

/-- info: 'OV.finitePi_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.finitePi_withDensity

/-- info: 'OV.MatrixModel.entryCoordinates_fromEntryCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.entryCoordinates_fromEntryCoordinates

/-- info: 'OV.MatrixModel.fromEntryCoordinates_entryCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.fromEntryCoordinates_entryCoordinates

/-- info: 'OV.MatrixModel.hermitianLebesgue_map_entryCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_map_entryCoordinates

/-- info: 'OV.MatrixModel.lintegral_hermitianLebesgue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_hermitianLebesgue

/-- info: 'OV.MatrixModel.gaussianHermitianLaw_entryCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianHermitianLaw_entryCoordinates

/-- info: 'OV.MatrixModel.gaussianEntryLaw_map_fromEntryCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianEntryLaw_map_fromEntryCoordinates

/-- info: 'OV.MatrixModel.standardComplexGaussian_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.standardComplexGaussian_density

/-- info: 'OV.MatrixModel.integrable_standardComplexPDFReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.integrable_standardComplexPDFReal

/-- info: 'OV.MatrixModel.hermitianEnergy_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianEnergy_eq_sum

/-- info: 'OV.MatrixModel.sum_symmetric_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.sum_symmetric_matrix

/-- info: 'OV.MatrixModel.hermitianEnergy_eq_entryCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianEnergy_eq_entryCoordinates

/-- info: 'OV.MatrixModel.hermitianEnergy_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianEnergy_conjugate

/-- info: 'OV.MatrixModel.gaussianEntryLaw_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianEntryLaw_density

/-- info: 'OV.MatrixModel.gaussianEntryPDF_eq_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianEntryPDF_eq_hermitian

/-- info: 'OV.MatrixModel.gaussianHermitianLaw_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.gaussianHermitianLaw_density

/-- info: 'OV.MatrixModel.hermitianLebesgue_eq_unweighted_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_eq_unweighted_gaussian

/-- info: 'OV.MatrixModel.hermitianLebesgue_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_invariant

/-- info: 'OV.MatrixModel.borderCoordinates_borderHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.borderCoordinates_borderHermitian

/-- info: 'OV.MatrixModel.borderHermitian_borderCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.borderHermitian_borderCoordinates

/-- info: 'OV.MatrixModel.hermitianEnergy_border' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianEnergy_border

/-- info: 'OV.MatrixModel.strictUpperSuccIndex_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.strictUpperSuccIndex_bijective

/-- info: 'OV.MatrixModel.splitUpperEquiv_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.splitUpperEquiv_volume

/-- info: 'OV.MatrixModel.splitEntryBorder_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.splitEntryBorder_volume

/-- info: 'OV.MatrixModel.hermitianLebesgue_borderCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_borderCoordinates

/-- info: 'OV.MatrixModel.lintegral_hermitianLebesgue_border' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_hermitianLebesgue_border

/-- info: 'OV.MatrixModel.complex_squaredRadius_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.complex_squaredRadius_volume

/-- info: 'OV.MatrixModel.complex_squaredRadii_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.complex_squaredRadii_volume


/-! ## Point 1: exact Weyl integration and actual HP/IL matrix densities -/

/-- info: 'OV.MatrixModel.arrowMatrix_eq_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.arrowMatrix_eq_blocks

/-- info: 'OV.MatrixModel.det_arrowMatrix_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.det_arrowMatrix_of_ne_zero

/-- info: 'OV.MatrixModel.arrowMatrix_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.arrowMatrix_map

/-- info: 'OV.MatrixModel.det_arrowMatrix_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.det_arrowMatrix_domain

/-- info: 'OV.MatrixModel.charmatrix_border_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.charmatrix_border_diagonal

/-- info: 'OV.MatrixModel.charpoly_border_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.charpoly_border_diagonal

/-- info: 'OV.MatrixModel.eigenvalues_border_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.eigenvalues_border_diagonal

/-- info: 'OV.sigmaFinite_ennreal_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.sigmaFinite_ennreal_smul

/-- info: 'OV.finitePi_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.finitePi_const_smul

/-- info: 'OV.MatrixModel.complex_squaredRadii_volume_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.complex_squaredRadii_volume_explicit

/-- info: 'OV.MatrixModel.integrable_isotropicComplexPDFReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.integrable_isotropicComplexPDFReal

/-- info: 'OV.MatrixModel.isotropicVectorPDF_eq_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.isotropicVectorPDF_eq_product

/-- info: 'OV.MatrixModel.isotropicVectorGaussian_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.isotropicVectorGaussian_density

/-- info: 'OV.MatrixModel.unitary_mulVec_sum_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.unitary_mulVec_sum_norm_sq

/-- info: 'OV.MatrixModel.isotropicVectorGaussian_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.isotropicVectorGaussian_unitary

/-- info: 'OV.MatrixModel.complexVectorVolume_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.complexVectorVolume_unitary

/-- info: 'OV.Orbital.lintegral_reverseRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_reverseRootMap

/-- info: 'OV.MatrixModel.continuous_radialBorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.continuous_radialBorder

/-- info: 'OV.MatrixModel.eigenvalues_border_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.eigenvalues_border_radial

/-- info: 'OV.MatrixModel.radialBorder_reverseRootMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.radialBorder_reverseRootMap

/-- info: 'OV.MatrixModel.snocMeasurableEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.snocMeasurableEquiv_apply

/-- info: 'OV.MatrixModel.snocMeasurableEquiv_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.snocMeasurableEquiv_volume

/-- info: 'OV.MatrixModel.lintegral_snoc_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_snoc_positive

/-- info: 'OV.MatrixModel.lintegral_snoc_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_snoc_pullback

/-- info: 'OV.MatrixModel.lintegral_radialBorder_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_radialBorder_coordinates

/-- info: 'OV.MatrixModel.lintegral_border_diagonal_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_border_diagonal_radial

/-- info: 'OV.MatrixModel.lintegral_border_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_border_diagonal

/-- info: 'OV.MatrixModel.conjugate_border' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.conjugate_border

/-- info: 'OV.MatrixModel.lintegral_border_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_border_conjugate

/-- info: 'OV.MatrixModel.lintegral_border_eq_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_border_eq_diagonal

/-- info: 'OV.Orbital.strictAnti_of_rawLowerGaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.strictAnti_of_rawLowerGaps

/-- info: 'OV.Orbital.lower_strictAnti_of_rawLowerGaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lower_strictAnti_of_rawLowerGaps

/-- info: 'OV.Orbital.measurableSet_rawLowerGaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.measurableSet_rawLowerGaps

/-- info: 'OV.Orbital.measurableSet_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.measurableSet_strictAnti

/-- info: 'OV.Orbital.lintegral_gap_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_gap_vandermonde

/-- info: 'OV.Orbital.lintegral_rawLowerGaps_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_rawLowerGaps_vandermonde

/-- info: 'OV.Orbital.measurable_vandermondeNN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.measurable_vandermondeNN

/-- info: 'OV.Orbital.vandermondeNN_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.vandermondeNN_ne_top

/-- info: 'OV.Orbital.vandermondeNN_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.vandermondeNN_pos

/-- info: 'OV.Orbital.measurableSet_jointGaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.measurableSet_jointGaps

/-- info: 'OV.Orbital.lintegral_interlacing_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Orbital.lintegral_interlacing_switch

/-- info: 'OV.MatrixModel.rawDiagonal_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.rawDiagonal_tuple

/-- info: 'OV.MatrixModel.continuous_rawDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.continuous_rawDiagonal

/-- info: 'OV.MatrixModel.measurable_spectralBorderIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.measurable_spectralBorderIntegral

/-- info: 'OV.MatrixModel.vandermondeNN_square_mul_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.vandermondeNN_square_mul_ratio

/-- info: 'OV.MatrixModel.spectralBorderIntegral_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.spectralBorderIntegral_weighted

/-- info: 'OV.MatrixModel.lintegral_spectralBorderIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_spectralBorderIntegral

/-- info: 'OV.MatrixModel.weylConstant_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weylConstant_zero

/-- info: 'OV.MatrixModel.weylConstant_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weylConstant_succ

/-- info: 'OV.MatrixModel.weylConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weylConstant_pos

/-- info: 'OV.MatrixModel.weylConstant_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weylConstant_ne_top

/-- info: 'OV.MatrixModel.hermitianLebesgue_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_zero

/-- info: 'OV.MatrixModel.lintegral_hermitianLebesgue_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_hermitianLebesgue_spectrum

/-- info: 'OV.MatrixModel.hermitianLebesgue_map_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_map_spectrum

/-- info: 'OV.MatrixModel.vandermondeNN_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.vandermondeNN_sq_eq

/-- info: 'OV.MatrixModel.vandermondeNN_eq_zero_of_not_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.vandermondeNN_eq_zero_of_not_strictAnti

/-- info: 'OV.MatrixModel.lintegral_vandermonde_strict_eq_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_vandermonde_strict_eq_closed

/-- info: 'OV.MatrixModel.hermitianLebesgue_map_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_map_eigenvalues

/-- info: 'OV.MatrixModel.weightedHermitianMeasure_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weightedHermitianMeasure_map

/-- info: 'OV.MatrixModel.weightedHermitianMeasure_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weightedHermitianMeasure_invariant

/-- info: 'OV.MatrixModel.weightedHermitianMeasure_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weightedHermitianMeasure_mass

/-- info: 'OV.MatrixModel.weightedHermitianMeasure_finitePositiveMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weightedHermitianMeasure_finitePositiveMass

/-- info: 'OV.MatrixModel.normalized_weightedHermitianMeasure_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.normalized_weightedHermitianMeasure_map

/-- info: 'OV.MatrixModel.normalized_weightedHermitianMeasure_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.normalized_weightedHermitianMeasure_invariant

/-- info: 'OV.Ensembles.measurable_hpMatrixBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.measurable_hpMatrixBody

/-- info: 'OV.Ensembles.measurable_ilMatrixBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.measurable_ilMatrixBody

/-- info: 'OV.Ensembles.weightedChamberMeasure_hpMatrixBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.weightedChamberMeasure_hpMatrixBody

/-- info: 'OV.Ensembles.weightedChamberMeasure_ilMatrixBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.weightedChamberMeasure_ilMatrixBody

/-- info: 'OV.Ensembles.hpMatrixBody_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.hpMatrixBody_mass

/-- info: 'OV.Ensembles.ilMatrixBody_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.ilMatrixBody_mass

/-- info: 'OV.Ensembles.canonicalHuaPickrellMatrixLaw_corner_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalHuaPickrellMatrixLaw_corner_density

/-- info: 'OV.Ensembles.canonicalInverseLaguerreMatrixLaw_corner_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalInverseLaguerreMatrixLaw_corner_density

/-- info: 'OV.MatrixModel.measurable_scaledInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.measurable_scaledInverse

/-- info: 'OV.MatrixModel.scaledInverse_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledInverse_conjugate

/-- info: 'OV.MatrixModel.scaledInverse_involutive_of_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledInverse_involutive_of_det_ne_zero

/-- info: 'OV.MatrixModel.det_eq_prod_ordered_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.det_eq_prod_ordered_eigenvalues

/-- info: 'OV.MatrixModel.det_ne_zero_of_positive_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.det_ne_zero_of_positive_eigenvalues

/-- info: 'OV.MatrixModel.scaledReciprocalReverse_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledReciprocalReverse_involutive

/-- info: 'OV.MatrixModel.scaledReciprocalReverse_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledReciprocalReverse_strictAnti

/-- info: 'OV.MatrixModel.scaledReciprocalReverse_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledReciprocalReverse_antitone

/-- info: 'OV.MatrixModel.isOpen_positiveStrictChamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.isOpen_positiveStrictChamber

/-- info: 'OV.MatrixModel.scaledReciprocalReverse_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledReciprocalReverse_mem

/-- info: 'OV.MatrixModel.scaledReciprocalReverse_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledReciprocalReverse_image

/-- info: 'OV.MatrixModel.hasFDerivAt_scaledReciprocalReverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hasFDerivAt_scaledReciprocalReverse

/-- info: 'OV.MatrixModel.abs_det_scaledReciprocalDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.abs_det_scaledReciprocalDerivative

/-- info: 'OV.MatrixModel.lintegral_scaledReciprocalReverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_scaledReciprocalReverse

/-- info: 'OV.MatrixModel.scaledInverse_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledInverse_diagonal

/-- info: 'OV.MatrixModel.eigenvalues_scaledInverse_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.eigenvalues_scaledInverse_diagonal

/-- info: 'OV.MatrixModel.eigenvalues_scaledInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.eigenvalues_scaledInverse

/-- info: 'OV.MatrixModel.scaledInverse_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledInverse_positive

/-- info: 'OV.MatrixModel.card_strictUpper_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.card_strictUpper_succ

/-- info: 'OV.MatrixModel.hermitian_entry_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitian_entry_dimension

/-- info: 'OV.MatrixModel.indexPairs_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.indexPairs_card_eq

/-- info: 'OV.MatrixModel.abs_det_vandermonde_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.abs_det_vandermonde_scale

/-- info: 'OV.MatrixModel.abs_det_vandermonde_scaledReciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.abs_det_vandermonde_scaledReciprocal

/-- info: 'OV.MatrixModel.inverseJacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.inverseJacobian_pos

/-- info: 'OV.MatrixModel.inverseJacobian_weyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.inverseJacobian_weyl

/-- info: 'OV.MatrixModel.invariant_sfinite_eq_spectral_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.invariant_sfinite_eq_spectral_mixture

/-- info: 'OV.MatrixModel.invariant_sfinite_eq_of_spectral_law_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.invariant_sfinite_eq_of_spectral_law_eq

/-- info: 'OV.MatrixModel.measurableSet_positiveRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.measurableSet_positiveRaw

/-- info: 'OV.MatrixModel.measurable_positiveRawBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.measurable_positiveRawBody

/-- info: 'OV.MatrixModel.measurable_positiveBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.measurable_positiveBody

/-- info: 'OV.MatrixModel.positiveHermitianLebesgue_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.positiveHermitianLebesgue_eq_restrict

/-- info: 'OV.MatrixModel.positiveHermitianLebesgue_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.positiveHermitianLebesgue_invariant

/-- info: 'OV.MatrixModel.lintegral_positiveHermitian_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_positiveHermitian_spectrum

/-- info: 'OV.MatrixModel.positiveHermitianLebesgue_ae_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.positiveHermitianLebesgue_ae_positive

/-- info: 'OV.MatrixModel.measurable_scaledReciprocalReverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.measurable_scaledReciprocalReverse

/-- info: 'OV.MatrixModel.measurable_inverseJacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.measurable_inverseJacobian

/-- info: 'OV.MatrixModel.lintegral_positive_scaledInverse_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_positive_scaledInverse_spectrum

/-- info: 'OV.MatrixModel.inverseJacobian_weyl_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.inverseJacobian_weyl_ennreal

/-- info: 'OV.MatrixModel.lintegral_positive_inverseJacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.lintegral_positive_inverseJacobian

/-- info: 'OV.MatrixModel.inverseJacobianHermitianMeasure_eq_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.inverseJacobianHermitianMeasure_eq_weighted

/-- info: 'OV.MatrixModel.inverseJacobianHermitianMeasure_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.inverseJacobianHermitianMeasure_invariant

/-- info: 'OV.MatrixModel.scaledInverse_positiveLebesgue_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.scaledInverse_positiveLebesgue_invariant

/-- info: 'OV.MatrixModel.positiveHermitianLebesgue_map_scaledInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.positiveHermitianLebesgue_map_scaledInverse

/-- info: 'OV.MatrixModel.positiveHermitian_withDensity_map_scaledInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.positiveHermitian_withDensity_map_scaledInverse

/-- info: 'OV.Ensembles.measurable_laguerreProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.measurable_laguerreProduct

/-- info: 'OV.Ensembles.measurable_inverseLaguerreProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.measurable_inverseLaguerreProduct

/-- info: 'OV.Ensembles.inverseJacobian_eq_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseJacobian_eq_rpow

/-- info: 'OV.Ensembles.inverseLaguerreProduct_scaledReciprocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreProduct_scaledReciprocal

/-- info: 'OV.Ensembles.inverseLaguerreMatrixRaw_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreMatrixRaw_eq

/-- info: 'OV.Ensembles.inverseLaguerreMatrixRaw_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreMatrixRaw_mass

/-- info: 'OV.Ensembles.inverseLaguerreMatrixRaw_map_scaledInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreMatrixRaw_map_scaledInverse

/-- info: 'OV.Ensembles.laguerreMatrixRaw_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.laguerreMatrixRaw_mass

/-- info: 'OV.Ensembles.normalize_map_of_proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.normalize_map_of_proportional

/-- info: 'OV.Ensembles.inverseLaguerreLebesgueLaw_map_scaledInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreLebesgueLaw_map_scaledInverse

/-- info: 'OV.Ensembles.laguerreLebesgueLaw_map_scaledInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.laguerreLebesgueLaw_map_scaledInverse

/-- info: 'OV.MatrixModel.sum_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.sum_eigenvalues

/-- info: 'OV.MatrixModel.trace_eq_sum_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.trace_eq_sum_ordered

/-- info: 'OV.MatrixModel.trace_re_eq_sum_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.trace_re_eq_sum_ordered

/-- info: 'OV.MatrixModel.exists_ordered_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.exists_ordered_eigenvalue

/-- info: 'OV.MatrixModel.posDef_iff_ordered_eigenvalues_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.posDef_iff_ordered_eigenvalues_pos

/-- info: 'OV.MatrixModel.trace_inv_re_eq_sum_reciprocals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.trace_inv_re_eq_sum_reciprocals

/-- info: 'OV.MatrixModel.det_re_eq_prod_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.det_re_eq_prod_ordered

/-- info: 'OV.MatrixModel.laguerreProduct_eq_det_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.laguerreProduct_eq_det_trace

/-- info: 'OV.MatrixModel.inverseLaguerreProduct_eq_det_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.inverseLaguerreProduct_eq_det_trace

/-- info: 'OV.MatrixModel.inverseJacobian_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.inverseJacobian_eq_det

/-- info: 'OV.MatrixModel.hpMatrixBody_eq_complexPowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hpMatrixBody_eq_complexPowers

/-- info: 'OV.MatrixModel.hermitianLebesgue_ae_eigenvalues_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_ae_eigenvalues_ne_zero

/-- info: 'OV.MatrixModel.posSemidef_iff_ordered_eigenvalues_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.posSemidef_iff_ordered_eigenvalues_nonneg

/-- info: 'OV.MatrixModel.hermitianLebesgue_ae_posSemidef_iff_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_ae_posSemidef_iff_posDef

/-- info: 'OV.Ensembles.laguerreMatrixRaw_eq_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.laguerreMatrixRaw_eq_density

/-- info: 'OV.Ensembles.inverseLaguerreMatrixRaw_eq_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreMatrixRaw_eq_density

/-- info: 'OV.Ensembles.laguerreLebesgueLaw_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.laguerreLebesgueLaw_density

/-- info: 'OV.Ensembles.inverseLaguerreLebesgueLaw_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.inverseLaguerreLebesgueLaw_density

/-- info: 'OV.Ensembles.canonicalHuaPickrellMatrixLaw_corner_lebesgue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalHuaPickrellMatrixLaw_corner_lebesgue

/-- info: 'OV.Ensembles.canonicalInverseLaguerreMatrixLaw_corner_lebesgue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Ensembles.canonicalInverseLaguerreMatrixLaw_corner_lebesgue

/-- info: 'OV.MatrixModel.weylConstant_eq_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weylConstant_eq_product

/-- info: 'OV.MatrixModel.weylConstant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weylConstant_eq

/-- info: 'OV.MatrixModel.hermitianLebesgue_eq_weyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.hermitianLebesgue_eq_weyl

/-- info: 'OV.MatrixModel.weyl_integration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.weyl_integration

/-- info: 'OV.MatrixModel.point_one_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.MatrixModel.point_one_complete

/-! Constructed AN proofs and main results: no external theorem inputs. -/

/-- info: 'OV.Main.boundaryTheorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.boundaryTheorems

/-- info: 'OV.Main.pureDiagonalTheorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.pureDiagonalTheorem

/-- info: 'OV.Main.theorem_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.theorem_3_1

/-- info: 'OV.Main.theorem_3_1_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.theorem_3_1_convergence

/-- info: 'OV.Main.theorem_3_1_realisation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.theorem_3_1_realisation

/-- info: 'OV.Main.theorem_4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.theorem_4_3

/-- info: 'OV.Main.theorem_4_3_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.theorem_4_3_convergence

/-- info: 'OV.Main.theorem_4_3_realisation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.theorem_4_3_realisation

/-- info: 'OV.Main.corollary_3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.corollary_3_3

/-- info: 'OV.Main.proposition_4_8_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.proposition_4_8_array

/-- info: 'OV.Main.proposition_4_8_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.proposition_4_8_matrix

/-- info: 'OV.Main.huaPickrell_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_convergence

/-- info: 'OV.Main.inverseLaguerre_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.inverseLaguerre_convergence

/-- info: 'OV.Main.huaPickrell_matrix_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_matrix_convergence

/-- info: 'OV.Main.inverseLaguerre_matrix_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.inverseLaguerre_matrix_convergence

/-- info: 'OV.Main.equation8Law_eq_pureBoundaryMatrixLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.equation8Law_eq_pureBoundaryMatrixLaw

/-- info: 'OV.Main.equation8Law_boundaryLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.equation8Law_boundaryLaw

/-- info: 'OrbitalBeta.theorem113' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OrbitalBeta.theorem113

/-- info: 'OrbitalBeta.theorem116' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OrbitalBeta.theorem116

/-- info: 'OrbitalBeta.theorem36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OrbitalBeta.theorem36

/-- info: 'OV.Main.inverseLaguerre_bessel_identification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.inverseLaguerre_bessel_identification

/-- info: 'OV.Main.inverseLaguerre_boundary_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.inverseLaguerre_boundary_trace

/-- info: 'OV.Main.inverseLaguerre_boundary_pureProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.inverseLaguerre_boundary_pureProduct

/-- info: 'OV.Main.inverseLaguerre_bessel_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.inverseLaguerre_bessel_convergence

/-- info: 'OV.Main.huaPickrell_determinantal_identification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_determinantal_identification

/-- info: 'OV.Main.huaPickrell_boundary_gaussian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_boundary_gaussian_zero

/-- info: 'OV.Main.huaPickrell_boundary_scheduled_pv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_boundary_scheduled_pv

/-- info: 'OV.Main.huaPickrell_identified_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_identified_convergence

/-- info: 'OV.Main.huaPickrell_zero_sine_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_zero_sine_kernel

/-- info: 'OV.Higher.remark_5_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Higher.remark_5_5

/-- info: 'OV.Higher.remark_5_5_order_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Higher.remark_5_5_order_two

/-- info: 'OV.Higher.proposition_5_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Higher.proposition_5_1

/-- info: 'OV.Higher.lemma_5_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Higher.lemma_5_3

/-- info: 'OV.Higher.E_fromOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Higher.E_fromOriginal

/-- info: 'OV.Higher.continuous_EContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Higher.continuous_EContinuous

/-- info: 'OV.Higher.productPart_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Higher.productPart_difference

/-- info: 'OV.Main.huaPickrell_intensity_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_intensity_bound

/-- info: 'OV.Main.hp_annulusError_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.hp_annulusError_tendsto

/-- info: 'OV.Main.hp_pv_real_of_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.hp_pv_real_of_scheduled

/-- info: 'OV.Main.huaPickrell_core_principalValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_core_principalValue

/-- info: 'OV.Main.huaPickrell_boundary_principalValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_boundary_principalValue

/-- info: 'OV.Main.huaPickrell_boundary_pvProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_boundary_pvProduct

/-- info: 'OV.Main.huaPickrell_pv_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OV.Main.huaPickrell_pv_convergence
