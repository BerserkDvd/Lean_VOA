/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Modularity.SubalgebraRestriction
import VOA.Examples.HeisenbergReconstruction
import VOA.Examples.HeisenbergMoments
import VOA.Examples.VirasoroMoments
import VOA.Examples.LeeYangCosetIdentification
import VOA.Examples.Sl2CosetCharacter
import VOA.Examples.Sl2CosetDescent
import VOA.Examples.Sl2CosetCoinvariants
import VOA.Examples.Sl2SugawaraSymbols
import VOA.Examples.Sl2LevelOneCartan
import VOA.Filtered.LiSymbol
import VOA.Examples.Sl2SugawaraCreation
import VOA.Examples.Sl2CosetPBW
import VOA.Examples.Sl2HorizontalCount
import VOA.Examples.Sl2CartanPairs
import VOA.Examples.Sl2CosetBasis
import VOA.Examples.Sl2LevelOneCount
import VOA.Examples.VirasoroVacuumHom
import VOA.Examples.Sl2DiagonalVOA
import VOA.Examples.Sl2VirasoroCoset
import VOA.Examples.Sl3CubicCoset
import VOA.Examples.TypeAAlternant
import VOA.Examples.Sl3CosetPBW
import VOA.Examples.Sl3SingletThree
import VOA.Examples.Sl3CosetCharacter
import VOA.Examples.Sl3CosetVOA
import VOA.Examples.TypeACosetCurrents
import VOA.Examples.Sl3ModelComparison
import VOA.Examples.PrimaryBilinear
import VOA.Examples.FermionDressing
import VOA.Examples.FermionFreeLimit
import VOA.Examples.FreeCreationWords
import VOA.Examples.FreeSingletBasis
import VOA.Examples.TraceComparison
import VOA.Examples.TraceDescent
import VOA.Examples.TraceNonresonance
import VOA.Examples.TracePositiveDescent
import VOA.Examples.TraceSimplicity
import VOA.Examples.TraceNullBound
import VOA.Examples.TraceFirstNull
import VOA.Examples.TraceRootNormalization
import VOA.Examples.TraceNullFormula
import VOA.Examples.TraceIdeal
import VOA.Examples.Sl3LeeYang
import VOA.Examples.Sl3AdmissibleBound
import VOA.Examples.AdmissibleIdeal
import VOA.Classification.COne.HeisenbergCoset

#print axioms VOA.QuotVOA.homogeneous_mem_of_L0_stable
#print axioms VOA.piHom_mem_of_L0_stable
#print axioms VOA.IsVirasoroVector.self_product
#print axioms VOA.IsVirasoroVector.of_products
#print axioms VOA.heisenbergTensor_virasoro
#print axioms VOA.VOASubalgebra.toVOA_eq_restriction
#print axioms VOA.ModeCommutant.regular_iff_commute
#print axioms VOA.ModeCommutant.triple_commutant
#print axioms VOA.ModeCommutant.commutant_iterProdSpan
#print axioms VOA.ModeCommutant.simple_of_lowering_modes
#print axioms VOA.ModeCommutant.simple_of_currents
#print axioms VOA.ModeCommutant.Denominator.of_generators
#print axioms VOA.ModeCommutant.Denominator.coset
#print axioms VOA.ModeCommutant.Denominator.isVOAHom_subtype
#print axioms VOA.ModeCommutant.Denominator.grading_eq
#print axioms VOA.IsVOAHom.map_grading_of_conformal
#print axioms VOA.VacuumMoments.probe_injective
#print axioms VOA.VacuumMoments.reconstruct_with_probes
#print axioms VOA.VacuumMoments.reconstruct_conformal
#print axioms VOA.VacuumMoments.ker_probe_eq_maxGradedIdeal
#print axioms VOA.VacuumMoments.reconstruct_quotients
#print axioms VOA.VacuumMoments.moment_eq_of_mode_commutators
#print axioms VOA.VacuumMoments.stress_moments
#print axioms VOA.VacuumMoments.Family.moments_of_modes
#print axioms VOA.VacuumMoments.Family.reconstruct_conformal_at
#print axioms VOA.VacuumMoments.Family.reconstruct_quotients_at
#print axioms VOA.RationalFamily.determines_of_polynomials
#print axioms VOA.RationalFamily.determines_of_grid
#print axioms VOA.RationalFamily.determines_of_infinite
#print axioms VOA.heisenbergVOA_isSimple
#print axioms VOA.heisenbergVOA_strongly_generated
#print axioms VOA.HeisenbergMoments.rationalMoments
#print axioms VOA.HeisenbergMoments.rationalMoments_via_modes
#print axioms VOA.HeisenbergMoments.recognize
#print axioms VOA.HeisenbergCoset.denominator
#print axioms VOA.HeisenbergCoset.other_product
#print axioms VOA.HeisenbergCoset.reconstruct_coset
#print axioms VOA.DiagonalProjection.injOn
#print axioms VOA.DiagonalProjection.separates_bra
#print axioms VOA.DiagonalProjection.vacuumProjection_injective
#print axioms VOA.DiagonalProjection.current_finrank_le
#print axioms VOA.Sl2DiagonalProjection.coset_finrank_le
#print axioms VOA.Sl2DiagonalProjection.projection_injective
#print axioms VOA.Sl2DiagonalProjection.eq_zero_of_one
#print axioms VOA.Sl2DiagonalProjection.project_sugawara
#print axioms VOA.Sl2DiagonalProjection.level_one_quadratic
#print axioms VOA.Sl2CosetConcrete.project_quasiprimary
#print axioms VOA.Sl2CosetConcrete.coset_level_four_null
#print axioms VOA.LeeYangRecognition.identify
#print axioms VOA.LeeYangTransferAssembly.existsUnique_cosetEquiv
#print axioms VOA.LeeYangTransferAssembly.cosetIdentification
#print axioms VOA.LeeYangTransferAssembly.coset_injective
#print axioms VOA.ZeroEigenspace.nilpotent_of_commutator
#print axioms VOA.ZeroEigenspace.lift
#print axioms VOA.FieldImage.stable
#print axioms VOA.DiagonalProjection.vacuum_tmul_project_mem
#print axioms VOA.Sl2Casimir.trivial_of_casimir
#print axioms VOA.Sl2Sugawara.eigen_nonpos_all
#print axioms VOA.Sl2Sugawara.generalized_zero_iff
#print axioms VOA.Sl2Sugawara.map_coset
#print axioms VOA.Sl2DiagonalQuotient.projection_surjective
#print axioms VOA.Sl2DiagonalQuotient.projection_mode
#print axioms VOA.Sl2DiagonalQuotient.projection_conformal
#print axioms VOA.Sl2DiagonalQuotient.levelOneProjection_surjective_of_fraction
#print axioms VOA.QuotientCharacter.ker_eq
#print axioms VOA.Sl2DiagonalQuotient.identify
#print axioms VOA.Sl2CosetSimplicity.generates_vacuum
#print axioms VOA.Sl2CosetSimplicity.ideal_dichotomy
#print axioms VOA.Sl2CosetDescent.identify
#print axioms VOA.Sl2CosetDescent.minimalModel
#print axioms VOA.Sl2Sugawara.shifted_energy_surjective
#print axioms VOA.Sl2Sugawara.current_mem_energy_range
#print axioms VOA.Sl2Sugawara.energy_quotient_injOn
#print axioms VOA.Sl2Sugawara.transfer
#print axioms VOA.Sl2Sugawara.graded_representative
#print axioms VOA.Sl2Sugawara.coset_finrank_le_coinvariants
#print axioms VOA.Sl2Sugawara.universal_generated
#print axioms VOA.Sl2Sugawara.diagonal_coeff_independent
#print axioms VOA.Sl2LevelOneCartan.conformalVector
#print axioms VOA.Sl2LevelOneCartan.cartan_primary
#print axioms VOA.Sl2LevelOneCartan.neutral_span
#print axioms VOA.Sl2LevelOneCartan.neutral_primary
#print axioms VOA.HasLiSymbol.linearIndependent
#print axioms VOA.Sl2Sugawara.quadratic_mode_creation
#print axioms VOA.Sl2Sugawara.rightBra_coset
#print axioms VOA.Sl2Sugawara.cosetWord_symbol
#print axioms VOA.Sl2Sugawara.cosetWord_independent
#print axioms VOA.Sl2Sugawara.neutral_surjects
#print axioms VOA.Sl2Sugawara.lowering_injective
#print axioms VOA.Sl2Sugawara.coinvariants_add_two_le_zero
#print axioms VOA.Sl2Sugawara.partitionBound_of_charges
#print axioms VOA.Sl2Sugawara.virasoro_finrank_le_coset
#print axioms VOA.Sl2Sugawara.cosetWord_span
#print axioms VOA.Sl2Sugawara.descendantMap_injective
#print axioms VOA.Sl2Sugawara.descendantMap_surjective
#print axioms VOA.Sl2Sugawara.eq_descendantMap
#print axioms VOA.Sl2Sugawara.descendantMap_vacuum
#print axioms VOA.Sl2Sugawara.descendantMap_conformal
#print axioms VOA.Sl2LevelOneCartan.Paired.left_zero
#print axioms VOA.Sl2LevelOneCartan.withOne_bound
#print axioms VOA.Sl2LevelOneCartan.charge_comparison
#print axioms VOA.Sl2LevelOneCartan.partitionBound
#print axioms VOA.Sl2CosetDescent.levelOne_basis
#print axioms VOA.Sl2CosetDescent.levelOne_character
#print axioms VOA.Sl2CosetDescent.levelOne_bijective
#print axioms VOA.Sl2CosetDescent.levelOne_bijective_of_modes
#print axioms VOA.VacuumMoments.Cyclic.hom_of_intertwining
#print axioms VOA.VirModule.vacuumMap_hom
#print axioms VOA.VirModule.existsUnique_vacuumMap
#print axioms VOA.Sl2DiagonalQuotient.difference_virasoro
#print axioms VOA.Sl2DiagonalQuotient.diagonalCosetVOA
#print axioms VOA.Sl2CosetDescent.descendantMap_hom
#print axioms VOA.Sl2CosetDescent.universalCoset_charge
#print axioms VOA.Sl2CosetDescent.universal_realization
#print axioms VOA.Sl2CosetDescent.simple_realization
#print axioms VOA.Sl2CosetDescent.minimalModel_realization
#print axioms VOA.AffineGeneral.InvariantCubic.eval_double
#print axioms VOA.AffineGeneral.traceCubic_cycle
#print axioms VOA.AffineGeneral.VacuumCurrents.cubic_mem
#print axioms VOA.AffineGeneral.VacuumCurrents.cubic_detect
#print axioms VOA.AffineGeneral.VacuumCurrents.tensorCubic_primary
#print axioms VOA.AffineGeneral.VacuumCurrents.cosetOmega_mem
#print axioms VOA.AffineGeneral.VacuumCurrents.coset_second
#print axioms VOA.AffineGeneral.VacuumCurrents.coset_virasoro
#print axioms VOA.Sl3CubicCoset.universal_pair
#print axioms VOA.Sl3CubicCoset.simple_pair
#print axioms VOA.TypeAAlternant.det_shifted
#print axioms VOA.TypeAAlternant.tower_product
#print axioms VOA.LeadingSymbol.represents_normal
#print axioms VOA.CreationWord.independent
#print axioms VOA.AffineGeneral.CurrentLength.read_word
#print axioms VOA.AffineGeneral.VacuumCurrents.cubic_symbol
#print axioms VOA.Sl3CubicCoset.independent_section
#print axioms VOA.Sl3CubicCoset.words_independent
#print axioms VOA.Sl3CubicCoset.word_mem
#print axioms VOA.Sl3CubicCoset.graded_independent
#print axioms VOA.Sl3CubicCoset.character_lower_bound
#print axioms VOA.Sl3CubicCoset.universal_pair_noncritical
#print axioms VOA.DiagonalProjection.sum_slice
#print axioms VOA.AffineGeneral.VacuumCurrents.positive_of_one
#print axioms VOA.AffineGeneral.VacuumCurrents.sugawara_primary
#print axioms VOA.AffineGeneral.VacuumCurrents.primary_project_casimir
#print axioms VOA.AffineGeneral.VacuumCurrents.resonances_finite
#print axioms VOA.AffineGeneral.VacuumCurrents.project_kernel_of_test
#print axioms VOA.AffineGeneral.VacuumCurrents.horizontalMap_injective
#print axioms VOA.AffineGeneral.VacuumCurrents.horizontal_upper_bound
#print axioms VOA.AffineGeneral.VacuumCurrents.injective_through_three
#print axioms VOA.AffineGeneral.VacuumCurrents.horizontal_two_le
#print axioms VOA.AffineGeneral.VacuumCurrents.one_eq_zero_of_primary
#print axioms VOA.AffineGeneral.VacuumCurrents.sl3_horizontal_three
#print axioms VOA.Sl3CubicCoset.exceptional_countable
#print axioms VOA.Sl3CubicCoset.beyond_resonances
#print axioms VOA.Sl3CubicCoset.character_upper_bound
#print axioms VOA.Sl3CubicCoset.simple_character_upper_bound
#print axioms VOA.Sl3CubicCoset.singlet_lower_bound
#print axioms VOA.Sl3CubicCoset.complete_of_singlet_bound
#print axioms VOA.Sl3CubicCoset.low_character
#print axioms VOA.Sl3CubicCoset.low_ordered_span
#print axioms VOA.Sl3CubicCoset.singlet_three
#print axioms VOA.Sl3CubicCoset.character_three
#print axioms VOA.Sl3CubicCoset.complete_three
#print axioms VOA.Sl3CubicCoset.complete_through_three
#print axioms VOA.ChargedFermion.exterior_eq
#print axioms VOA.ChargedFermion.sector_eq
#print axioms VOA.ChargedFermion.sector_stable
#print axioms VOA.ChargedFermion.character_eq
#print axioms VOA.ChargedFermion.det_squares
#print axioms VOA.ChargedFermion.molien_density
#print axioms VOA.ChargedFermion.molien_stable
#print axioms VOA.ChargedFermion.molien_eq
#print axioms VOA.ChargedFermion.remove_charge
#print axioms VOA.ChargedFermion.coeff_molien
#print axioms VOA.ChargedFermion.coeff_remove_charge
#print axioms VOA.TypeAMolienWeyl.extract_density
#print axioms VOA.OscillatorTowers.coeff_product
#print axioms VOA.OscillatorTowers.of_recurrence
#print axioms VOA.AffineSl3.Weyl.cas_kernel_pos
#print axioms VOA.AffineSl3.Weyl.cas_kernel_zero
#print axioms VOA.AffineSl3.Weyl.odd_square
#print axioms VOA.AffineSl3.Weyl.even_square
#print axioms VOA.AffineSl3.Weyl.toOdd_surjective
#print axioms VOA.AffineSl3.Weyl.ker_toOdd
#print axioms VOA.AffineSl3.Weyl.multiplicity
#print axioms VOA.AffineGeneral.VacuumCurrents.horizontal_weyl
#print axioms VOA.AffineGeneral.VacuumCurrents.quadratic_primary_pair
#print axioms VOA.Sl3CubicCoset.fermionic_count
#print axioms VOA.Sl3CubicCoset.finite_exterior_count
#print axioms VOA.Sl3CubicCoset.six_terms
#print axioms VOA.Sl3CubicCoset.chargeTerm_eq
#print axioms VOA.Sl3CubicCoset.momentum_count
#print axioms VOA.Sl3CubicCoset.singlet_weyl
#print axioms VOA.Sl3CubicCoset.complete_of_momenta
#print axioms VOA.Sl3CubicCoset.cartan_relation
#print axioms VOA.Sl3CubicCoset.level_one_cartan
#print axioms VOA.Sl3CubicCoset.energy_of_primary
#print axioms VOA.Sl3CubicCoset.CartanModel.below
#print axioms VOA.Sl3CubicCoset.CartanModel.ground_step
#print axioms VOA.Sl3CubicCoset.CartanModel.ground
#print axioms VOA.Sl3CubicCoset.CartanModel.positive_product
#print axioms VOA.Sl3CubicCoset.CartanModel.recurrence
#print axioms VOA.Sl3CubicCoset.CartanModel.sector_dimension
#print axioms VOA.Sl3CubicCoset.level_one_model
#print axioms VOA.Sl3CubicCoset.momentum_character
#print axioms VOA.Sl3CubicCoset.singlet_count
#print axioms VOA.Sl3CubicCoset.character
#print axioms VOA.Sl3CubicCoset.complete
#print axioms VOA.Sl3CubicCoset.generic_basis
#print axioms VOA.Sl3CubicCoset.large_level
#print axioms VOA.SpinThree.Pair.ward
#print axioms VOA.SpinThree.even_products
#print axioms VOA.SpinThree.Pair.quasi_one
#print axioms VOA.SpinThree.Pair.quasi_two
#print axioms VOA.SpinThree.Pair.separate_four
#print axioms VOA.SpinThree.Pair.recognize
#print axioms VOA.SpinThree.Inclusion.restrict
#print axioms VOA.SpinThree.Inclusion.word_basis
#print axioms VOA.AffineGeneral.VacuumCurrents.CurrentFields.triple_same
#print axioms VOA.AffineGeneral.VacuumCurrents.eval_diagonal_zero
#print axioms VOA.AffineGeneral.VacuumCurrents.top_cube
#print axioms VOA.AffineGeneral.VacuumCurrents.cubic_fifth
#print axioms VOA.AffineGeneral.VacuumCurrents.tensor_central
#print axioms VOA.AffineGeneral.VacuumCurrents.diagonal_pair
#print axioms VOA.AffineGeneral.VacuumCurrents.diagonal_products
#print axioms VOA.AffineGeneral.VacuumCurrents.diagonalVOA
#print axioms VOA.AffineGeneral.VacuumCurrents.diagonal_inclusion
#print axioms VOA.AffineGeneral.VacuumCurrents.diagonal_grade_equiv
#print axioms VOA.AffineGeneral.VacuumCurrents.internal_relations
#print axioms VOA.AffineSl3.jordan_contract
#print axioms VOA.AffineSl3.trace_contraction
#print axioms VOA.VertexOperatorAlgebra.tensor
#print axioms VOA.Sl3CubicCoset.singlet_four_upper
#print axioms VOA.Sl3CubicCoset.central_formula
#print axioms VOA.Sl3CubicCoset.scale_exists
#print axioms VOA.Sl3CubicCoset.regular_charge
#print axioms VOA.Sl3CubicCoset.scale_central
#print axioms VOA.Sl3CubicCoset.trace_central
#print axioms VOA.Sl3CubicCoset.products_of_bounds
#print axioms VOA.AffineGeneral.VacuumCurrents.universal_cyclic
#print axioms VOA.AffineGeneral.VacuumCurrents.simple_separates
#print axioms VOA.AffineGeneral.VacuumCurrents.simple_horizontal_injective
#print axioms VOA.AffineGeneral.VacuumCurrents.simple_horizontal_bound
#print axioms VOA.Sl3CubicCoset.singularCharges_finite
#print axioms VOA.Sl3CubicCoset.simple_bound
#print axioms VOA.Sl3CubicCoset.simpleCoset
#print axioms VOA.Sl3CubicCoset.simpleCoset_charge
#print axioms VOA.Sl3CubicCoset.simple_relations
#print axioms VOA.Sl3CubicCoset.exists_simple_relations
#print axioms VOA.Sl3CubicCoset.level_one_relations
#print axioms VOA.AffineGeneral.MatrixCurrent.slide
#print axioms VOA.AffineGeneral.MatrixCurrent.sandwich
#print axioms VOA.AffineGeneral.MatrixCurrent.channel
#print axioms VOA.AffineGeneral.MatrixCurrent.shift_unshift
#print axioms VOA.AffineGeneral.MatrixCurrent.unshift_shift
#print axioms VOA.AffineGeneral.MatrixCurrent.regular_of_re_pos
#print axioms VOA.AffineGeneral.MatrixCurrent.nondegenerate
#print axioms VOA.AffineGeneral.MatrixCurrent.adjoint
#print axioms VOA.AffineGeneral.MatrixCurrent.change_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.casimir
#print axioms VOA.AffineGeneral.MatrixCurrent.data
#print axioms VOA.AffineGeneral.MatrixCurrent.equation
#print axioms VOA.AffineGeneral.MatrixCurrent.lift_equivariant
#print axioms VOA.AffineGeneral.MatrixCurrent.lift_one
#print axioms VOA.AffineGeneral.MatrixCurrent.lift_positive
#print axioms VOA.AffineGeneral.MatrixCurrent.companion_moving
#print axioms VOA.AffineGeneral.MatrixCurrent.coefficient_mem
#print axioms VOA.AffineGeneral.MatrixCurrent.coefficient_project
#print axioms VOA.AffineGeneral.MatrixCurrent.paired_piece
#print axioms VOA.AffineGeneral.MatrixCurrent.regular_exceptions
#print axioms VOA.AffineGeneral.MatrixCurrent.moving_unique
#print axioms VOA.AffineGeneral.MatrixCurrent.simple_companion_unique
#print axioms VOA.AffineGeneral.MatrixCurrent.coefficient_initial
#print axioms VOA.AffineGeneral.MatrixCurrent.coefficient_first
#print axioms VOA.AffineGeneral.MatrixCurrent.coefficient_second
#print axioms VOA.AffineGeneral.MatrixCurrent.coefficient_stress
#print axioms VOA.AffineGeneral.MatrixCurrent.expansion_first
#print axioms VOA.AffineGeneral.MatrixCurrent.expansion_evaluate
#print axioms VOA.AffineGeneral.MatrixCurrent.tested_evaluate
#print axioms VOA.AffineGeneral.MatrixCurrent.tested_origin
#print axioms VOA.AffineGeneral.MatrixCurrent.tested_first
#print axioms VOA.AffineGeneral.MatrixCurrent.dimension
#print axioms VOA.AffineGeneral.MatrixCurrent.coset
#print axioms VOA.AffineGeneral.MatrixCurrent.coset_charge
#print axioms VOA.AffineGeneral.MatrixCurrent.current_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.current_zero
#print axioms VOA.AffineGeneral.MatrixCurrent.current_one
#print axioms VOA.AffineGeneral.MatrixCurrent.current_two
#print axioms VOA.AffineGeneral.MatrixCurrent.current_projection
#print axioms VOA.AffineGeneral.MatrixCurrent.bilinear_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.bilinear_moving
#print axioms VOA.AffineGeneral.MatrixCurrent.dressed_mem
#print axioms VOA.AffineGeneral.MatrixCurrent.dressed_projection
#print axioms VOA.AffineGeneral.MatrixCurrent.positive_bilinear
#print axioms VOA.AffineGeneral.MatrixCurrent.bare_limit
#print axioms VOA.AffineGeneral.MatrixCurrent.dressed_first
#print axioms VOA.ComplexFermion.single
#print axioms VOA.ComplexFermion.Model.cons
#print axioms VOA.ComplexFermion.fock
#print axioms VOA.ComplexFermion.Family.car
#print axioms VOA.ComplexFermion.Family.act_ψ
#print axioms VOA.ComplexFermion.Family.act_χ
#print axioms VOA.ComplexFermion.Family.ward_zero
#print axioms VOA.ComplexFermion.Family.ward_pos
#print axioms VOA.ComplexFermion.Family.comm
#print axioms VOA.ComplexFermion.Family.affine
#print axioms VOA.ComplexFermion.Family.dualPrimaries
#print axioms VOA.ComplexFermion.Family.moving
#print axioms VOA.ComplexFermion.Family.charge_comm
#print axioms VOA.ComplexFermion.Family.affine_charge
#print axioms VOA.ComplexFermion.Family.charge_neutral
#print axioms VOA.ComplexFermion.Family.charge_pos
#print axioms VOA.ComplexFermion.Family.stripped_initial
#print axioms VOA.ComplexFermion.Family.stripped_first
#print axioms VOA.ComplexFermion.Family.stripped_highest
#print axioms VOA.ComplexFermion.Family.stripped_zero
#print axioms VOA.ComplexFermion.Family.stripped_pos
#print axioms VOA.ComplexFermion.Family.stripped_moving
#print axioms VOA.ComplexFermion.Family.stripped_grade
#print axioms VOA.ComplexFermion.Family.charged_invariant
#print axioms VOA.ComplexFermion.Family.neutral_invariant
#print axioms VOA.ComplexFermion.Family.neutral_highest
#print axioms VOA.ComplexFermion.Family.charged_first
#print axioms VOA.ComplexFermion.Family.neutral_first
#print axioms VOA.ComplexFermion.Family.neutral_projection
#print axioms VOA.ComplexFermion.Family.neutral_limit
#print axioms VOA.ComplexFermion.Family.fock_invariants
#print axioms VOA.SeriesExponential.power_vanish
#print axioms VOA.SeriesExponential.stable
#print axioms VOA.SeriesExponential.exponential_delay
#print axioms VOA.SeriesExponential.exponential_mem
#print axioms VOA.SeriesExponential.Relation.pass
#print axioms VOA.Sl2SemiInfinite.TranslationCovariant.T_divided
#print axioms VOA.Sl2SemiInfinite.TranslationCovariant.divided_one
#print axioms VOA.Sl2SemiInfinite.TranslationCovariant.divided_product
#print axioms VOA.ComplexFermion.Family.cubic_cancel
#print axioms VOA.ComplexFermion.Family.translated_cubic
#print axioms VOA.ComplexFermion.Family.endpoint
#print axioms VOA.ComplexFermion.Family.two_colors
#print axioms VOA.ComplexFermion.Family.unit_recursion
#print axioms VOA.ComplexFermion.Family.bare_recursion
#print axioms VOA.ComplexFermion.Family.single_recursion
#print axioms VOA.ComplexFermion.Family.single_exponential
#print axioms VOA.ComplexFermion.Family.series_equation
#print axioms VOA.ComplexFermion.Family.stripped_recursion
#print axioms VOA.ComplexFermion.Family.stripped_eq_companion
#print axioms VOA.ComplexFermion.Family.neutral_eq_affine
#print axioms VOA.ComplexFermion.Family.stripped_cyclic
#print axioms VOA.ComplexFermion.Family.simple_comparison
#print axioms VOA.ComplexFermion.Family.sends_neutral
#print axioms VOA.ComplexFermion.Family.models_coset
#print axioms VOA.ComplexFermion.Family.fock_to_coset
#print axioms VOA.SeriesExponential.Compatible.commute
#print axioms VOA.SeriesExponential.Compatible.apply_exp
#print axioms VOA.SeriesExponential.Compatible.euler_exp
#print axioms VOA.SeriesExponential.Compatible.solution
#print axioms VOA.AffineGeneral.MatrixCurrent.companion_equation
#print axioms VOA.AffineGeneral.MatrixCurrent.companion_unique
#print axioms VOA.AffineGeneral.MatrixCurrent.paired_companion
#print axioms VOA.AffineGeneral.MatrixCurrent.map_coefficient
#print axioms VOA.AffineGeneral.VacuumCurrents.Paired.act
#print axioms VOA.AffineGeneral.VacuumCurrents.Compares.intertwines
#print axioms VOA.AffineGeneral.VacuumCurrents.exists_comparison
#print axioms VOA.AffineGeneral.VacuumCurrents.Compares.cyclic_surjective
#print axioms VOA.AffineGeneral.VacuumCurrents.to_simple
#print axioms VOA.SuperVertexAlgebra.ground_creation
#print axioms VOA.ComplexFermion.Family.diagonal_euler
#print axioms VOA.ComplexFermion.Family.diagonal_exponential
#print axioms VOA.ComplexFermion.Family.diagonal_stripped
#print axioms VOA.ComplexFermion.Family.charged_exponential_limit
#print axioms VOA.ComplexFermion.Family.neutral_exponential_limit
#print axioms VOA.VertexOperatorAlgebra.ext_data
#print axioms VOA.QuotVOA.maxQuotient_congr
#print axioms VOA.AffineGeneral.Sl3Comparison.affineVOA_eq
#print axioms VOA.AffineGeneral.Sl3Comparison.maxIdeal_eq
#print axioms VOA.AffineGeneral.Sl3Comparison.simpleVOA_equiv
#print axioms VOA.PolynomialDifferentials.constant_of_partials
#print axioms VOA.PolynomialDifferentials.chain
#print axioms VOA.PolynomialDifferentials.degree_partial
#print axioms VOA.PolynomialDifferentials.IndependentGradients.independent
#print axioms VOA.PolynomialDifferentials.triangular
#print axioms VOA.PowerSumJets.entry
#print axioms VOA.PowerSumJets.of_block
#print axioms VOA.PowerSumJets.full
#print axioms VOA.PowerSumJets.centered
#print axioms VOA.Oscillator.System.lower_create
#print axioms VOA.Oscillator.System.Has.create
#print axioms VOA.Oscillator.System.Has.vanish
#print axioms VOA.Oscillator.System.Has.raise
#print axioms VOA.Oscillator.System.represents
#print axioms VOA.LeadingSymbol.represents_vacuum
#print axioms VOA.LeadingSymbol.represents_translate
#print axioms VOA.LeadingSymbol.represents_negative
#print axioms VOA.LeadingSymbol.represents_sum_on
#print axioms VOA.LeadingSymbol.represents_exponential
#print axioms VOA.ComplexFermion.Family.stripped_axis
#print axioms VOA.ComplexFermion.Family.companion_axis
#print axioms VOA.ComplexFermion.Family.diagonal_of_model
#print axioms VOA.AffineGeneral.MatrixCurrent.axis_pair
#print axioms VOA.AffineGeneral.MatrixCurrent.axis_comm
#print axioms VOA.AffineGeneral.MatrixCurrent.axis_symbol
#print axioms VOA.AffineGeneral.MatrixCurrent.diagonal_symbol
#print axioms VOA.AffineGeneral.MatrixCurrent.free_symbol
#print axioms VOA.AffineGeneral.MatrixCurrent.independent_of_diagonal
#print axioms VOA.AffineGeneral.MatrixCurrent.free_horizontal
#print axioms VOA.AffineGeneral.MatrixCurrent.singlet_bound
#print axioms VOA.AffineGeneral.MatrixCurrent.simple_diagonal
#print axioms VOA.AffineGeneral.MatrixCurrent.free_independent
#print axioms VOA.AffineGeneral.MatrixCurrent.projected_independent
#print axioms VOA.AffineGeneral.MatrixCurrent.free_character_bound
#print axioms VOA.TypeAWeyl.pair_step
#print axioms VOA.TypeAWeyl.radial_prod
#print axioms VOA.TypeAWeyl.radial_identity
#print axioms VOA.TypeAWeyl.trace_zero
#print axioms VOA.TypeAWeyl.alt_origin
#print axioms VOA.TypeAWeyl.normSq_step
#print axioms VOA.TypeAWeyl.Action.cas_comm
#print axioms VOA.TypeAWeyl.Action.Stable.finite_weights
#print axioms VOA.TypeAWeyl.Action.Stable.cas_kernel
#print axioms VOA.TypeAWeyl.Action.Stable.inf_ker
#print axioms VOA.TypeAWeyl.Action.Stable.image_kernel
#print axioms VOA.TypeAWeyl.Action.Stable.trace_step
#print axioms VOA.TypeAWeyl.Action.Stable.trace_sum
#print axioms VOA.TypeAWeyl.Action.Stable.multiplicity_complex
#print axioms VOA.TypeAWeyl.Action.Stable.multiplicity
#print axioms VOA.AffineGeneral.MatrixCurrent.matrixRoot_lie
#print axioms VOA.AffineGeneral.MatrixCurrent.matrixAction_fixed
#print axioms VOA.AffineGeneral.MatrixCurrent.singlet_weyl
#print axioms VOA.AffineGeneral.MatrixCurrent.diagonal_second
#print axioms VOA.AffineGeneral.MatrixCurrent.cartan_stress
#print axioms VOA.AffineGeneral.MatrixCurrent.groundEnergy_step
#print axioms VOA.AffineGeneral.MatrixCurrent.doubled_energy
#print axioms VOA.AffineGeneral.MatrixCurrent.charged_product
#print axioms VOA.AffineGeneral.MatrixCurrent.simple_cartan_model
#print axioms VOA.AffineGeneral.MatrixCurrent.simple_singlet_count
#print axioms VOA.AffineGeneral.MatrixCurrent.free_character
#print axioms VOA.AffineGeneral.MatrixCurrent.basis_of_model
#print axioms VOA.AffineGeneral.MatrixCurrent.singlet_basis
#print axioms VOA.Specializes.affine_inverse
#print axioms VOA.Specializes.finite_zero
#print axioms VOA.Specializes.independent
#print axioms VOA.Specializes.fiber
#print axioms VOA.VertexOperatorAlgebra.projected_iterate
#print axioms VOA.VacuumMoments.injective_of_grades
#print axioms VOA.VacuumMoments.projected_equiv
#print axioms VOA.AffineGeneral.VacuumCurrents.sample_vacuum
#print axioms VOA.AffineGeneral.VacuumCurrents.tensor_left_mode
#print axioms VOA.AffineGeneral.VacuumCurrents.sample_creation
#print axioms VOA.AffineGeneral.MatrixCurrent.sample_lift
#print axioms VOA.AffineGeneral.MatrixCurrent.coefficient_specializes
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.word_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.word_specializes
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.dependent_finite
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.orderings_finite
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.injective
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.complete_of_independent
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.incomplete_finite
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.Complete.character
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.Complete.ordered_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.total_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.exceptions_finite
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.large_level_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.exceptions_countable
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.generic_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_algebra
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_generator
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.strong_generation
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.projection_graded
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.field_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.act_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.act_specializes
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.moment_specializes
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.moments_eq
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.projected_act_eq
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.projection_injective
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.generator_zero
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.comparison
#print axioms VOA.VacuumMoments.wordSpace_step
#print axioms VOA.VacuumMoments.wordSpace_closed
#print axioms VOA.VacuumMoments.generated_eq_words
#print axioms VOA.VacuumMoments.generated_inclusion
#print axioms VOA.VacuumMoments.generated_cyclic
#print axioms VOA.VacuumMoments.generated_moment
#print axioms VOA.VacuumMoments.simpleMark_stress
#print axioms VOA.VacuumMoments.reconstruct_generated
#print axioms VOA.VacuumMoments.Cyclic.linear_hom_of_modes
#print axioms VOA.VacuumMoments.projected_surjection
#print axioms VOA.VacuumMoments.generated_descent
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.generated_simple
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.generated_simple_generators
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.generated_simple_series
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.positive_comparison
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_projection_injective
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.descent
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_descent
#print axioms VOA.SeriesGenerators.independent_of_recovery
#print axioms VOA.SeriesGenerators.independent
#print axioms VOA.TypeAWeyl.Action.Integral.spectrum
#print axioms VOA.TypeAWeyl.Action.Integral.fixed_of_square
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceSeries.recover_powers
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceSeries.independent
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceSeries.contract
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceSeries.lift_symbol
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceSeries.coefficient_symbol
#print axioms VOA.AffineGeneral.MatrixCurrent.trace_independent
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_independent
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_lower_bound
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.complete_of_nonresonant
#print axioms VOA.AffineGeneral.MatrixCurrent.integral_tensor
#print axioms VOA.AffineGeneral.MatrixCurrent.grade_spectrum
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.resonance_integral
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.arithmetic_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.left_half_plane
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.nonrational_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.eigen_nonpos
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.semisimple
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.quotient_injOn
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.mode_range
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.lift
#print axioms VOA.AffineGeneral.MatrixCurrent.diagonal_energy
#print axioms VOA.AffineGeneral.MatrixCurrent.singlet_representative
#print axioms VOA.AffineGeneral.MatrixCurrent.piece_upper_bound
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.upper_bound
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.Free.strong
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.Free.character
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_free
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_positive
#print axioms VOA.AffineGeneral.MatrixCurrent.lift_invariant
#print axioms VOA.AffineGeneral.MatrixCurrent.lift_projection
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_covers
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.Free.span_target
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_strong
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.positive_descent
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_generation
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_generation
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_ordered_span
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.quotient
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.relation_iff
#print axioms VOA.AffineGeneral.MatrixCurrent.energy_split
#print axioms VOA.AffineGeneral.MatrixCurrent.commutes_energy
#print axioms VOA.AffineGeneral.MatrixCurrent.vacuum_from_image
#print axioms VOA.AffineGeneral.MatrixCurrent.simple_of_image
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_of_projection
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_coset
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.null_tests
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_null_tests
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.positive_model
#print axioms VOA.TypeAWeyl.WeightBound.degree
#print axioms VOA.TypeAWeyl.Action.Integral.max_weight
#print axioms VOA.TypeAWeyl.opposite_action
#print axioms VOA.TypeAWeyl.stable_coefficients
#print axioms VOA.TypeAWeyl.paired_weight
#print axioms VOA.AffineGeneral.MatrixCurrent.total_boundedSpan
#print axioms VOA.AffineGeneral.MatrixCurrent.grade_bounded
#print axioms VOA.AffineGeneral.MatrixCurrent.primary_degree
#print axioms VOA.AffineGeneral.MatrixCurrent.projection_obstruction
#print axioms VOA.AffineGeneral.MatrixCurrent.boundary_slice
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.complete_of_injective
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.transfer_of_injective
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.injective_below
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.basis_below
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.both_below
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.integral_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.null_degree
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.null_boundary
#print axioms VOA.AffineGeneral.MatrixCurrent.root_twice
#print axioms VOA.AffineGeneral.MatrixCurrent.rootPower_one
#print axioms VOA.AffineGeneral.MatrixCurrent.primary_vanishes
#print axioms VOA.AffineGeneral.MatrixCurrent.power_vanishes
#print axioms VOA.AffineGeneral.MatrixCurrent.simple_power
#print axioms VOA.AffineGeneral.MatrixCurrent.ground_mem
#print axioms VOA.AffineGeneral.MatrixCurrent.ground_lower
#print axioms VOA.AffineGeneral.MatrixCurrent.simple_zero_L
#print axioms VOA.AffineGeneral.MatrixCurrent.probe_zero
#print axioms VOA.AffineGeneral.MatrixCurrent.string_L
#print axioms VOA.AffineGeneral.MatrixCurrent.probe_string
#print axioms VOA.AffineGeneral.MatrixCurrent.ground_string_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.transfer_power
#print axioms VOA.AffineGeneral.MatrixCurrent.strict_piece_bound
#print axioms VOA.AffineGeneral.MatrixCurrent.strict_of_root_power
#print axioms VOA.AffineGeneral.MatrixCurrent.vacuum_class
#print axioms VOA.AffineGeneral.MatrixCurrent.class_null
#print axioms VOA.AffineGeneral.MatrixCurrent.nonzero_string
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_root_relation
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.drop_of_power
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.representative_unique
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.root_representative
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.first_drop
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.power_class
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.killed_class
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.root_null
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.first_null
#print axioms VOA.AffineGeneral.MatrixCurrent.lowest_modes
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.first_null_modes
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.integral_first_null
#print axioms VOA.IsVOAHom.map_piHom
#print axioms VOA.IsVOAHom.range_grade
#print axioms VOA.IsVOAHom.grade_dimension
#print axioms VOA.IsVOAHom.simple_grade_dimension
#print axioms VOA.TypeAWeyl.Action.Stable.string_mem
#print axioms VOA.TypeAWeyl.Action.Stable.string_raise
#print axioms VOA.TypeAWeyl.Action.Stable.string_nonzero
#print axioms VOA.TypeAWeyl.Action.Stable.extreme_swap
#print axioms VOA.TypeAWeyl.WeightBound.saturation
#print axioms VOA.TypeAWeyl.WeightBound.root_of_pair
#print axioms VOA.TypeAWeyl.Action.Integral.root_of_casimir
#print axioms VOA.TypeAWeyl.Action.Stable.project_weight
#print axioms VOA.TypeAWeyl.Action.Integral.dual_weight
#print axioms VOA.TypeAWeyl.contractRight_tmul
#print axioms VOA.TypeAWeyl.contractRight_ne
#print axioms VOA.TypeAWeyl.contractRight_space
#print axioms VOA.AffineGeneral.MatrixCurrent.total_refinedSpan
#print axioms VOA.AffineGeneral.MatrixCurrent.grade_refined
#print axioms VOA.AffineGeneral.MatrixCurrent.primary_coefficients
#print axioms VOA.AffineGeneral.MatrixCurrent.initial_primary
#print axioms VOA.AffineGeneral.MatrixCurrent.grade_stable
#print axioms VOA.AffineGeneral.MatrixCurrent.extreme_line
#print axioms VOA.AffineGeneral.MatrixCurrent.weight_sum
#print axioms VOA.AffineGeneral.MatrixCurrent.primary_root
#print axioms VOA.AffineGeneral.MatrixCurrent.ground_coordinate
#print axioms VOA.AffineGeneral.MatrixCurrent.boundary_rank
#print axioms VOA.AffineGeneral.MatrixCurrent.boundary_submodule
#print axioms VOA.AffineGeneral.MatrixCurrent.probe_class
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.natural_shift
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.piece_ge
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.null_bound
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.character_of_descent
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_character
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.first_multiplicity
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.integral_multiplicity
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.root_scalar
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.common_of_line
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.common_null
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.integral_common_null
#print axioms VOA.SeparatingRows.select
#print axioms VOA.SeparatingRows.solve
#print axioms VOA.SeparatingRows.reconstruct
#print axioms VOA.SeparatingRows.through_class
#print axioms VOA.SeparatingRows.recover_line
#print axioms VOA.SeparatingRows.recovers_of_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.ker_momentRows
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.read_even
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.read_root
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.formula_of_common
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.first_formula
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.integral_formula
#print axioms VOA.FieldImage.isIdeal
#print axioms VOA.FieldImage.le_iff
#print axioms VOA.FieldImage.span_eq_words
#print axioms VOA.DiagonalProjection.vacuumFiber_ideal
#print axioms VOA.DiagonalProjection.vacuumFiber_project
#print axioms VOA.DiagonalProjection.tensor_ker_le
#print axioms VOA.AffineGeneral.VacuumCurrents.descend
#print axioms VOA.AffineGeneral.MatrixCurrent.root_nilpotent
#print axioms VOA.AffineGeneral.MatrixCurrent.primary_difference
#print axioms VOA.AffineGeneral.MatrixCurrent.occurring_bound
#print axioms VOA.AffineGeneral.MatrixCurrent.vacuum_energy
#print axioms VOA.AffineGeneral.MatrixCurrent.no_primary
#print axioms VOA.AffineGeneral.MatrixCurrent.simple_of_root_relations
#print axioms VOA.AffineGeneral.MatrixCurrent.root_ideal
#print axioms VOA.AffineGeneral.MatrixCurrent.boundary_coefficient
#print axioms VOA.AffineGeneral.MatrixCurrent.boundary_image
#print axioms VOA.AffineGeneral.MatrixCurrent.invariant_from_image
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.tensor_kills_null
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.principal_of_tensor
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.principal_null
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.integral_generation
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.presentation_of_principal
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.one_relation
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.integral_presentation
#print axioms VOA.VertexOperatorAlgebra.translation_detected
#print axioms VOA.VertexOperatorAlgebra.detect_of_translation
#print axioms VOA.AffineGeneral.VacuumCurrents.creationSquare_vacuum
#print axioms VOA.AffineGeneral.VacuumCurrents.creationSquare_zero
#print axioms VOA.AffineGeneral.VacuumCurrents.creationSquare_first
#print axioms VOA.AffineGeneral.VacuumCurrents.creationSquare_second
#print axioms VOA.AffineGeneral.VacuumCurrents.sugawara_on_invariant
#print axioms VOA.AffineGeneral.VacuumCurrents.project_negative_current
#print axioms VOA.AffineGeneral.VacuumCurrents.project_creationSquare
#print axioms VOA.AffineGeneral.VacuumCurrents.project_ambient_negative
#print axioms VOA.AffineGeneral.VacuumCurrents.project_coset_translation
#print axioms VOA.AffineGeneral.VacuumCurrents.project_coset_minus_two
#print axioms VOA.AffineGeneral.VacuumCurrents.projected_modes
#print axioms VOA.AffineGeneral.VacuumCurrents.simple_project_injective
#print axioms VOA.Sl3CubicCoset.quadratic_of_bounds
#print axioms VOA.Sl3CubicCoset.level_one_quadratic
#print axioms VOA.LeeYangRecognition.projected_relation
#print axioms VOA.LeeYangRecognition.primary_zero
#print axioms VOA.LeeYangRecognition.restricted_primary_zero
#print axioms VOA.LeeYangRecognition.unique_equiv
#print axioms VOA.Sl3CubicCoset.Boundary.projection_injective
#print axioms VOA.Sl3CubicCoset.Boundary.projection_modes
#print axioms VOA.Sl3CubicCoset.Boundary.level_four_null
#print axioms VOA.Sl3CubicCoset.Boundary.central_charge
#print axioms VOA.Sl3CubicCoset.Boundary.coset_simple
#print axioms VOA.Sl3CubicCoset.Boundary.cubic_zero
#print axioms VOA.Sl3CubicCoset.Boundary.spin_three_zero
#print axioms VOA.Sl3CubicCoset.Boundary.identification
#print axioms VOA.Sl3CubicCoset.Boundary.rank_two_to_one
#print axioms VOA.AffineGeneral.MatrixCurrent.casimir_weight
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.admissible_regular
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.boundary_obstruction
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_fractional
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.charge_fractional
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.resonance_weight
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.admissible_basis_of_weight_test
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.Complete.null_zero
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.sl3_degree
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.sl3_admissible_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.sl3_admissible_null_degree
#print axioms VOA.AffineGeneral.MatrixCurrent.kernel_representative
#print axioms VOA.AffineGeneral.MatrixCurrent.graded_kernel_representative
#print axioms VOA.AffineGeneral.MatrixCurrent.weight_mismatch
#print axioms VOA.AffineGeneral.MatrixCurrent.sector_representative
#print axioms VOA.AffineGeneral.MatrixCurrent.kernel_rank
#print axioms VOA.AffineGeneral.MatrixCurrent.kernel_submodule
#print axioms VOA.AffineGeneral.MatrixCurrent.generator_of_primary
#print axioms VOA.AffineGeneral.MatrixCurrent.coefficient_image
#print axioms VOA.AffineGeneral.MatrixCurrent.tensor_ground_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.tensor_zeroPart
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.exists_part
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.zeroPart_mem
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.zeroPart_class
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.zeroPart_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.CurrentEnergy.zeroPart_map
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.RootGenerator.kernel
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.tensor_null
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.rank_of_current_generator
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.null_zero_of_bound
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.injective_of_null_zero
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.sector_estimates
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.estimates_of_current_generator
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.Estimates.lower
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.root_estimates
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.root_basis
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.groundLift_grade
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.groundLift_nonzero
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.groundLift_null
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.groundLift_principal
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.presentation_at
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.RootGenerator.of_primary
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.presentation_of_ground
#print axioms VOA.AffineGeneral.MatrixCurrent.LinkedTranslation.energy
#print axioms VOA.AffineGeneral.MatrixCurrent.LinkedTranslation.initial
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.fractional_shift
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.admissible_presentation
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.presentation_at_integral
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.integral_presentation_at
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.admissible_presentation_one
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.primary
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.below
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.ground_step
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.ground
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.recurrence
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.sector_dimension
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.sector_character
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.singlet_molien
#print axioms VOA.AffineGeneral.MatrixCurrent.CartanModel.singlet_count
#print axioms VOA.CreationWord.state_zero_mode
#print axioms VOA.CreationWord.parts_weight
#print axioms VOA.CreationWord.parts_bound
#print axioms VOA.Sl3CubicCoset.universal_sixth
#print axioms VOA.Sl3CubicCoset.universal_products
#print axioms VOA.Sl3CubicCoset.simple_products
#print axioms VOA.Sl3CubicCoset.wThree
#print axioms VOA.Sl3CubicCoset.wThree_charge
#print axioms VOA.Sl3CubicCoset.relations
#print axioms VOA.Sl3CubicCoset.ordered_basis
#print axioms VOA.Sl3CubicCoset.presentationExceptions_countable
#print axioms VOA.Sl3CubicCoset.presentation
#print axioms VOA.Sl3CubicCoset.exists_presentation
#print axioms VOA.VirasoroMoments.kernel
#print axioms VOA.VirasoroMoments.identify_quotient
#print axioms VOA.VirasoroMoments.simple_zero
#print axioms VOA.VirasoroMoments.invisible_stress
#print axioms VOA.ModeCommutant.commutant_singleton_eq
#print axioms VOA.Classification.COne.DMCOne.IsHeisVector.virasoro
#print axioms VOA.Classification.COne.DMCOne.IsHeisVector.denominator

/- Exercise both family comparison theorems on the charge-zero quotient.
A singleton base tests all hypotheses with no interpolation step. -/
namespace CosetReconstructionTests

open VOA VOA.VacuumMoments VOA.VirasoroMoments VOA.VirSimple VOA.VirModule VOA.QuotVOA

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def fibre (W : VertexOperatorAlgebra V) (hv : W.vacuum ≠ 0) :
    Family Unit (fun _ : Unit => V) where
  alg _ := W
  gen _ := mark W
  nonzero _ := hv

private theorem scalar_simple : trivialVOAℂ.IsSimple :=
  ⟨top_ne_bot, fun I _ => IsSimpleOrder.eq_bot_or_eq_top I⟩

private theorem scalar_cyclic : Cyclic trivialVOAℂ (mark trivialVOAℂ) := by
  obtain ⟨e, ⟨hh, hω⟩, _⟩ := simple_zero
  have hc := (simple_cyclic 0).map hh e.surjective
  have hm : e.toLinearMap ∘ mark (virasoroSimple 0) = mark trivialVOAℂ :=
    funext fun _ => hω
  rwa [hm] at hc

private abbrev scalars := fibre trivialVOAℂ scalar_simple.vacuum_ne_zero

private theorem agrees (W : VertexOperatorAlgebra V) (hv : W.vacuum ≠ 0) (hc : W.centralCharge = 0) :
    (fibre W hv).AgreeOnSamples scalars Set.univ :=
  fun w => ⟨_, determines_univ _, fun _ _ => stress_moments hv _ hc w⟩

example : ∃! e : (VirUniv 0 ⧸ maxIdealVir 0) ≃ₗ[ℂ] ℂ,
    IsVOAHom (virasoroSimple 0) trivialVOAℂ e.toLinearMap ∧
    (∀ i, e (mark (virasoroSimple 0) i) = mark trivialVOAℂ i) ∧
    e (virasoroSimple 0).conformalVector = trivialVOAℂ.conformalVector :=
  Family.reconstruct_conformal_at (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    (agrees (virasoroSimple 0) (virasoroSimple_vacuum_ne_zero 0) rfl) ()
    (simple_cyclic 0) scalar_cyclic (virasoroSimple_isSimple 0) scalar_simple () rfl rfl

example : ∃! e : (VirUniv 0 ⧸ maxIdealVir 0) ≃ₗ[ℂ] (ℂ ⧸ maxGradedIdeal trivialVOAℂ),
    IsVOAHom (virasoroSimple 0) (maxQuotientVOA trivialVOAℂ) e.toLinearMap ∧
    ∀ i, e (mark (virasoroSimple 0) i) = mark (maxQuotientVOA trivialVOAℂ) i :=
  Family.reconstruct_quotients_at (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    (agrees (virasoroVOA 0) (vacVec_ne_zero 0) rfl) () (cyclic 0).quotient scalar_cyclic.quotient

end
end CosetReconstructionTests

/- Also check the transitive dependencies of every declaration in the new modules. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let modules := [
    `VOA.Core.DeterminingSet,
    `VOA.Core.RationalFamily,
    `VOA.Core.VirasoroVector,
    `VOA.Core.HeisenbergVector,
    `VOA.Core.GradedVARestriction,
    `VOA.Core.ModeCommutant,
    `VOA.Core.CosetVOA,
    `VOA.Core.VacuumMoments,
    `VOA.Core.CurrentMoments,
    `VOA.Core.DiagonalProjection,
    `VOA.Core.CurrentProjection,
    `VOA.Examples.Sl2DiagonalProjection,
    `VOA.Examples.Sl2CurrentDetection,
    `VOA.Examples.Sl2ProjectedSugawara,
    `VOA.Examples.Sl2LevelOneQuadratic,
    `VOA.Examples.LeeYangRecognition,
    `VOA.Examples.LeeYangCosetNull,
    `VOA.Examples.LeeYangCosetIdentification,
    `VOA.Core.ZeroEigenspace,
    `VOA.Core.QuotientCharacter,
    `VOA.Core.FieldImage,
    `VOA.Core.TensorVacuumProjection,
    `VOA.Examples.Sl2CasimirKernel,
    `VOA.Examples.Sl2SugawaraKernel,
    `VOA.Examples.Sl2CosetExact,
    `VOA.Examples.Sl2DiagonalQuotient,
    `VOA.Examples.Sl2CosetCharacter,
    `VOA.Examples.Sl2CosetSimplicity,
    `VOA.Examples.Sl2CosetDescent,
    `VOA.Examples.Sl2CosetCoinvariants,
    `VOA.Examples.Sl2SugawaraSymbols,
    `VOA.Examples.Sl2LevelOneCartan,
    `VOA.Filtered.LiSymbol,
    `VOA.Examples.Sl2SugawaraCreation,
    `VOA.Examples.Sl2CosetPBW,
    `VOA.Examples.Sl2HorizontalCount,
    `VOA.Examples.Sl2CartanPairs,
    `VOA.Examples.Sl2CosetBasis,
    `VOA.Examples.Sl2LevelOneCount,
    `VOA.Examples.VirasoroVacuumHom,
    `VOA.Examples.Sl2DiagonalVOA,
    `VOA.Examples.Sl2VirasoroCoset,
    `VOA.Examples.InvariantCubic,
    `VOA.Examples.AffineCubicModes,
    `VOA.Examples.AffineVacuumCurrents,
    `VOA.Examples.DiagonalCubic,
    `VOA.Examples.CubicDetection,
    `VOA.Examples.TraceCubic,
    `VOA.Examples.CubicPrimary,
    `VOA.Examples.AffineTensorConformal,
    `VOA.Examples.DiagonalSugawara,
    `VOA.Examples.CosetStressTensor,
    `VOA.Examples.CosetStressModes,
    `VOA.Examples.CubicCoset,
    `VOA.Examples.DiagonalVirasoro,
    `VOA.Examples.Sl3CubicCoset,
    `VOA.Examples.TypeAAlternant,
    `VOA.Filtered.LeadingSymbol,
    `VOA.Filtered.CurrentLength,
    `VOA.Filtered.TensorCurrentLength,
    `VOA.Examples.CurrentInvariants,
    `VOA.Examples.Sl3Companion,
    `VOA.Filtered.IndependentCreationWords,
    `VOA.Examples.CurrentSymbolFields,
    `VOA.Examples.TensorCurrentSymbols,
    `VOA.Examples.CurrentWordGrading,
    `VOA.Examples.CubicCreationWords,
    `VOA.Examples.Sl3CosetPBW,
    `VOA.Examples.TensorGradeProjection,
    `VOA.Examples.PrimaryCasimir,
    `VOA.Examples.HorizontalProjection,
    `VOA.Examples.HorizontalLowWeights,
    `VOA.Examples.Sl3CosetBounds,
    `VOA.Examples.HorizontalCurrentTest,
    `VOA.Examples.Sl3RootPair,
    `VOA.Examples.Sl3SingletThree,
    `VOA.Commutative.ChargedFermion,
    `VOA.Commutative.TypeAMolienWeyl,
    `VOA.Commutative.OscillatorTowers,
    `VOA.Examples.FermionMolienWeyl,
    `VOA.Examples.Sl3RootWeights,
    `VOA.Examples.Sl3WeightCasimir,
    `VOA.Examples.Sl3WeylExtraction,
    `VOA.Examples.Sl3HorizontalWeyl,
    `VOA.Examples.Sl3FermionCount,
    `VOA.Examples.Sl3LevelOneCartan,
    `VOA.Examples.Sl3Momentum,
    `VOA.Examples.Sl3Oscillators,
    `VOA.Examples.Sl3CosetCharacter,
    `VOA.Examples.SpinThreeWard,
    `VOA.Examples.SpinThreeProducts,
    `VOA.Examples.CubicTopProduct,
    `VOA.Examples.CubicCentralTerm,
    `VOA.Examples.Sl3TraceContraction,
    `VOA.Examples.DiagonalSpinThree,
    `VOA.Examples.Sl3WeightFour,
    `VOA.Examples.DiagonalCurrentVOA,
    `VOA.Examples.SpinThreeRestriction,
    `VOA.Examples.SimpleCurrentProjection,
    `VOA.Examples.Sl3WThree,
    `VOA.Examples.Sl3CosetVOA,
    `VOA.Examples.MatrixTraceTensor,
    `VOA.Examples.SpecialLinearTrace,
    `VOA.Examples.AffineMatrixLift,
    `VOA.Examples.MatrixEndpointPair,
    `VOA.Examples.MatrixEndpointGrading,
    `VOA.Examples.MatrixEndpointStress,
    `VOA.Examples.MatrixCurrentScaling,
    `VOA.Examples.TypeACosetCurrents,
    `VOA.Examples.Sl3ModelComparison,
    `VOA.Examples.PrimaryBilinear,
    `VOA.Examples.ComplexFermions,
    `VOA.Examples.FermionCurrents,
    `VOA.Examples.SeriesExponential,
    `VOA.Examples.FermionCharge,
    `VOA.Examples.FermionDressing,
    `VOA.Examples.DividedTranslation,
    `VOA.Examples.FermionTranslation,
    `VOA.Examples.FermionRecursion,
    `VOA.Examples.SeriesEuler,
    `VOA.Examples.FermionChargeRecursion,
    `VOA.Examples.FermionComparison,
    `VOA.Examples.AffineCyclicComparison,
    `VOA.Examples.FermionSimpleQuotient,
    `VOA.Examples.FermionFreeLimit,
    `VOA.Commutative.PolynomialDifferentials,
    `VOA.Commutative.PowerSumJets,
    `VOA.Filtered.OscillatorSymbol,
    `VOA.Filtered.TranslatedSymbols,
    `VOA.Filtered.GradedCreationWords,
    `VOA.Examples.CartanOscillators,
    `VOA.Examples.CartanExponential,
    `VOA.Examples.FreeCreationWords,
    `VOA.Commutative.WeylRadial,
    `VOA.Commutative.WeylTrace,
    `VOA.Representation.MatrixAction,
    `VOA.Representation.MatrixCasimir,
    `VOA.Representation.MatrixWeightTrace,
    `VOA.Representation.MatrixMultiplicity,
    `VOA.Examples.MatrixRootCurrents,
    `VOA.Examples.CartanStress,
    `VOA.Examples.CartanGround,
    `VOA.Examples.CartanSectors,
    `VOA.Examples.TypeASinglets,
    `VOA.Examples.FreeSingletBasis,
    `VOA.Core.RegularSpecialization,
    `VOA.Core.ProjectedIterate,
    `VOA.Examples.ProjectedCurrents,
    `VOA.Examples.ProjectedMatrixLift,
    `VOA.Examples.ProjectedTraceWords,
    `VOA.Examples.TypeACosetBounds,
    `VOA.Examples.TypeACosetBasis,
    `VOA.Examples.TraceMoments,
    `VOA.Core.ProjectedReconstruction,
    `VOA.Examples.TraceComparison,
    `VOA.Core.GeneratedMoments,
    `VOA.Core.ProjectedDescent,
    `VOA.Examples.TraceQuotients,
    `VOA.Examples.TraceDescent,
    `VOA.Commutative.TriangularJets,
    `VOA.Examples.TracePowerSeries,
    `VOA.Examples.TraceDiagonal,
    `VOA.Examples.TracePBWSymbol,
    `VOA.Examples.TracePBWBasis,
    `VOA.Representation.MatrixSpectrum,
    `VOA.Examples.MatrixCurrentWeights,
    `VOA.Examples.TraceNonresonance,
    `VOA.Examples.MatrixEnergy,
    `VOA.Examples.MatrixEnergyRange,
    `VOA.Examples.DiagonalMatrixEnergy,
    `VOA.Examples.MatrixCoinvariants,
    `VOA.Examples.TracePositiveBasis,
    `VOA.Examples.MatrixEnergyQuotient,
    `VOA.Examples.TracePositiveDescent,
    `VOA.Examples.TraceSimplicity,
    `VOA.Representation.MatrixWeightBounds,
    `VOA.Examples.MatrixGradeWeights,
    `VOA.Examples.MatrixPairedWeights,
    `VOA.Examples.MatrixResonanceBound,
    `VOA.Examples.TraceNullBound,
    `VOA.Examples.MatrixRootPowers,
    `VOA.Examples.MatrixRootGround,
    `VOA.Examples.MatrixGroundProbe,
    `VOA.Examples.MatrixNullCoinvariants,
    `VOA.Examples.TraceFirstNull,
    `VOA.Core.GradedQuotientDimension,
    `VOA.Representation.MatrixStrings,
    `VOA.Representation.MatrixExtreme,
    `VOA.Representation.MatrixWeightProjection,
    `VOA.Examples.MatrixRootLine,
    `VOA.Examples.MatrixBoundary,
    `VOA.Examples.MatrixNullLine,
    `VOA.Examples.TraceMultiplicity,
    `VOA.Examples.TraceRootNormalization,
    `VOA.Core.SeparatingRows,
    `VOA.Examples.TraceNullFormula,
    `VOA.Core.PrincipalIdeal,
    `VOA.Core.TensorIdeal,
    `VOA.Examples.MatrixIntegrable,
    `VOA.Examples.MatrixPrimaryBound,
    `VOA.Examples.CurrentQuotient,
    `VOA.Examples.MatrixAffineIdeal,
    `VOA.Examples.MatrixNullImage,
    `VOA.Examples.TraceIdeal,
    `VOA.Examples.SingletDetection,
    `VOA.Examples.CurrentQuadratic,
    `VOA.Examples.Sl3Quadratic,
    `VOA.Examples.ProjectedSugawara,
    `VOA.Examples.Sl3LeeYang,
    `VOA.Examples.TraceAdmissible,
    `VOA.Examples.AdmissibleSpectrum,
    `VOA.Examples.Sl3AdmissibleBound,
    `VOA.Examples.CurrentIdealClasses,
    `VOA.Examples.TraceIdealBounds,
    `VOA.Examples.CurrentIdealLift,
    `VOA.Examples.CurrentProjectionZero,
    `VOA.Examples.TracePrincipalLift,
    `VOA.Examples.TracePresentation,
    `VOA.Examples.AdmissibleIdeal,
    `VOA.Core.MomentQuotient,
    `VOA.Core.MomentFamily,
    `VOA.Modularity.SubalgebraRestriction,
    `VOA.Examples.HeisenbergCoset,
    `VOA.Examples.HeisenbergReconstruction,
    `VOA.Examples.HeisenbergMoments,
    `VOA.Examples.VirasoroMoments,
    `VOA.Classification.COne.HeisenbergCoset]
  let mut count : Nat := 0
  for mod in modules do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      let extra := (← collectAxioms c).filter fun a => !allowed.contains a
      unless extra.isEmpty do
        throwError "{c} depends on {extra}"
      count := count + 1
  logInfo m!"Checked {count} declarations across {modules.length} modules."
