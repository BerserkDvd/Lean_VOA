/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnWAlgebra

/-!
Axiom audit for the Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` and the Miura algebra `W_N`
(audit probe; not part of `lake build`).  Registered in `scripts/audit/run_axiom_audits.py` as
the probe `DrinfeldSokolovMiura`: every declaration below must depend on `propext`,
`Classical.choice` and `Quot.sound` only.
-/

-- The headline: the reduction is `W_N`.
#print axioms VOA.DSSln.exists_dsCohEquivW
#print axioms VOA.DSSln.dsCohEquivW
#print axioms VOA.DSSln.coe_dsCohEquivW
#print axioms VOA.DSSln.dsCohEquivW_vacuum
#print axioms VOA.DSSln.dsCohEquivW_smul

-- The complex of `V^ℓ(𝔰𝔩_N)` and its cohomology.
#print axioms VOA.DSSln.kd
#print axioms VOA.DSSln.Data
#print axioms VOA.DSSln.Data.chi
#print axioms VOA.DSSln.Data.Jchi
#print axioms VOA.DSSln.Data.cub
#print axioms VOA.DSSln.Data.q
#print axioms VOA.DSSln.Data.Q
#print axioms VOA.DSSln.Data.Q_sq
#print axioms VOA.DSSln.Data.differential
#print axioms VOA.DSSln.dsDifferential
#print axioms VOA.DSSln.dsSVA
#print axioms VOA.DSSln.dsData_J
#print axioms VOA.DSSln.dsData_trace
#print axioms VOA.DSSln.dsData_free
#print axioms VOA.DSSln.dsCohEquiv
#print axioms VOA.DSSln.Data.Q_Dseq_zero
#print axioms VOA.DSSln.Data.Dseq
#print axioms VOA.DSSln.Data.Wgen
#print axioms VOA.DSSln.Data.slotW
#print axioms VOA.DSSln.Data.wState
#print axioms VOA.DSSln.hd
#print axioms VOA.DSSln.Data.gen₁
#print axioms VOA.DSSln.Data.Free
#print axioms VOA.DSSln.Data.wSpan
#print axioms VOA.DSSln.Data.closed_eq_add_exact
#print axioms VOA.DSSln.Data.wSpan_exact_eq_zero
#print axioms VOA.DSSln.Data.wState_li
#print axioms VOA.DSSln.Data.cohEquiv

-- The Miura map.
#print axioms VOA.DSSln.Data.miura
#print axioms VOA.DSSln.Data.miuraCoh
#print axioms VOA.DSSln.Data.miura_Q
#print axioms VOA.DSSln.Data.miura_Wgen
#print axioms VOA.DSSln.Data.miuraCoh_injective
#print axioms VOA.DSSln.Data.miuraCoh_vacuum
#print axioms VOA.DSSln.Data.miuraCoh_smul
#print axioms VOA.DSSln.gen_decouple
#print axioms VOA.DSSln.Data.imS_le_com
#print axioms VOA.DSSln.Data.imS_le_subalgebra
#print axioms VOA.DSSln.Data.commutant_le_imS
#print axioms VOA.DSSln.Data.cohEquivW
#print axioms VOA.DSSln.Data.cohEquivW_vacuum
#print axioms VOA.DSSln.Data.cohEquivW_smul

-- The Miura algebra and `W_N`.
#print axioms VOA.Miura.gen
#print axioms VOA.Miura.lam
#print axioms VOA.Miura.ambient
#print axioms VOA.Miura.subalgebra
#print axioms VOA.Miura.genS
#print axioms VOA.Miura.wAlgebra_conformalVector
#print axioms VOA.Miura.gen_one
#print axioms VOA.Miura.gen_two
#print axioms VOA.Miura.gen_eq_zero_of_lt
#print axioms VOA.Miura.algebra
#print axioms VOA.Miura.conformalVector_eq
#print axioms VOA.Miura.subalgebra_le_restriction
#print axioms VOA.Miura.ambient_centralCharge_eq
#print axioms VOA.Miura.wAlgebra
#print axioms VOA.Miura.wAlgebra_centralCharge
#print axioms VOA.Miura.wAlgebra_isVOAHom

-- General results used on the way.
#print axioms VOA.BRST.Differential
#print axioms VOA.BRST.Differential.Coh
#print axioms VOA.BRST.Differential.smul_prj
#print axioms VOA.BRST.Differential.vacuum
#print axioms VOA.BRST.Differential.cohMap_smul
#print axioms VOA.BRST.Differential.equivOfComplement
#print axioms VOA.heisenbergDenominator
#print axioms VOA.ComplexFermion.fock_generates
#print axioms VOA.TensorVA.mode_left_tmul
#print axioms VOA.TensorVA.mode_right_tmul
#print axioms VOA.HeisenbergN.smul_vacuum_neg
#print axioms VOA.HeisenbergN.oscSystem
#print axioms VOA.PartialDerivatives.mem_supported_of_pderiv_eq_zero
#print axioms VOA.PartialDerivatives.derivation_aeval_of_const
#print axioms VOA.TriangularAlgebraicIndependent.algebraicIndependent_of_triangular
#print axioms VOA.TriangularBasis.linearIndependent
