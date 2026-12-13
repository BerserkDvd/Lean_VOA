/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.Singular
import VOA.Examples.Sl3FermionCount

/-!
# The Cartan conformal vector of the simple affine sl₃ VOA at level one

The difference of the two quadratic states upstairs is singular. Passing
to the simple quotient identifies their energy operators.
-/

namespace VOA.Sl3CubicCoset

open AffineGeneral AffineGeneral.VacuumCurrents AffineSl3
noncomputable section

section Test

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {v : M}
  (A : VacuumCurrents form 1 v)

def cartanState : M := (1/2 : ℂ) •
  (A.op (-1) h1 (A.op (-1) (dualGenerator 6) v) +
    A.op (-1) h2 (A.op (-1) (dualGenerator 7) v))

private theorem test_pair (x a b : Sl3) :
    A.op 1 x (A.op (-1) a (A.op (-1) b v)) =
      form x b • A.op (-1) a v + A.op (-1) ⁅⁅x,a⁆,b⁆ v +
        form x a • A.op (-1) b v := by
  rw [one_create, one_create_vac, zero_create, A.vacuum 0 le_rfl]
  simp only [map_zero, zero_add, one_mul, map_smul]

private theorem test_basis (i : Fin 8) :
    A.op 1 (generator i) (cartanState A) = A.op (-1) (generator i) v := by
  have hh : h1 = (2 : ℂ) • dualGenerator 6 - dualGenerator 7 := by
    norm_num [dualGenerator]; module
  have hh' : h2 = (2 : ℂ) • dualGenerator 7 - dualGenerator 6 := by
    norm_num [dualGenerator]; module
  have p : form (generator i) h1 =
      2 * (if i = 6 then (1 : ℂ) else 0) - (if i = 7 then 1 else 0) := by
    rw [hh, map_sub, map_smul, generator_dual, generator_dual, smul_eq_mul]
  have q : form (generator i) h2 =
      2 * (if i = 7 then (1 : ℂ) else 0) - (if i = 6 then 1 else 0) := by
    rw [hh', map_sub, map_smul, generator_dual, generator_dual, smul_eq_mul]
  have h (j : Fin 8) : ⁅generator j,h1⁆ = -((weight1 j : ℂ) • generator j) := by
    rw [← lie_skew, h1_generator]
  have k (j : Fin 8) : ⁅generator j,h2⁆ = -((weight2 j : ℂ) • generator j) := by
    rw [← lie_skew, h2_generator]
  rw [cartanState, map_smul, map_add, test_pair, test_pair, p, q, generator_dual,
    generator_dual]
  simp only [dualGenerator, Matrix.cons_val, lie_smul, lie_add, neg_lie, smul_lie,
    h, k, map_smul, map_neg, map_add, LinearMap.smul_apply, LinearMap.neg_apply,
    LinearMap.add_apply]
  fin_cases i <;> norm_num [weight1, weight2, generator] <;> module

theorem test_cartan (x : Sl3) :
    A.op 1 x (cartanState A) = A.op (-1) x v := by
  rw [← reconstruct x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, test_basis A]

end Test

local notation "A" => universal sl3Data 1

private theorem create_mem (a : Sl3) {x : Vacuum sl3Data 1} {n : ℤ}
    (h : x ∈ gradingZA sl3Data 1 n) :
    (A).op (-1) a x ∈ gradingZA sl3Data 1 (n - -1) := by
  rw [← reconstruct a]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have e := J_mem_gradingZA sl3Data 1 i (-1) n h
  change (A).op (-1) (chevalleyBasis i) x ∈ _ at e
  rwa [chevalleyBasis_apply] at e

theorem cartan_relation :
    ∀ n : ℤ, 0 < n → ∀ x, (A).op n x (omegaA sl3Data 1 - cartanState A) = 0 := by
  apply (A).positive_of_one sl3Data (by change (3 : ℂ) ≠ 0; norm_num)
  intro a
  rw [map_sub, universal_sugawara, one_sugawara sl3Data A level_one, test_cartan, sub_self]

theorem cartan_mem : cartanState A ∈ gradingZA sl3Data 1 2 := by
  have h := vacuumA_mem_gradingZA_zero sl3Data 1
  rw [show (2 : ℤ) = 0 - -1 - -1 by decide]
  unfold cartanState
  apply Submodule.smul_mem
  exact Submodule.add_mem _ (create_mem h1 (create_mem (dualGenerator 6) h))
    (create_mem h2 (create_mem (dualGenerator 7) h))

open Sl2CosetConcrete

def energy (a b : ℤ) := a^2 + b^2 - a*b

theorem energy_of_primary {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra M) (B : VacuumCurrents form 1 V.vacuum)
    (hr : Realized V.toPreVertexAlgebra.toSuper B)
    (hc : V.conformalVector = cartanState B)
    {v : M} {d a b : ℤ} (hd : v ∈ V.grading d)
    (hx : B.op 0 h1 v = (2 * (a : ℂ) - b) • v)
    (hy : B.op 0 h2 v = (2 * (b : ℂ) - a) • v)
    (ha : ∀ n : ℤ, 0 < n → B.op n h1 v = 0)
    (hb : ∀ n : ℤ, 0 < n → B.op n h2 v = 0) (hv : v ≠ 0) :
    d = energy a b := by
  have p := quadratic_primary_pair V.toPreVertexAlgebra.toSuper (voaTranslation V)
    (DSMor.mem_parity_zero_toSuper _) B hr (u := v)
  have p₁ := p h1 (dualGenerator 6) ha (by
    intro n hn
    norm_num [dualGenerator, LinearMap.add_apply, LinearMap.smul_apply, ha n hn, hb n hn])
  have p₂ := p h2 (dualGenerator 7) hb (by
    intro n hn
    norm_num [dualGenerator, LinearMap.add_apply, LinearMap.smul_apply, ha n hn, hb n hn])
  have e : (d : ℂ) • v = (energy a b : ℂ) • v := by
    rw [← V.L_zero_grading _ hd, VertexOperatorAlgebra.L_def, zero_add, hc,
      cartanState, map_smul, mode_smul, LinearMap.smul_apply, map_add, mode_add,
      LinearMap.add_apply]
    erw [p₁, p₂]
    norm_num [energy, dualGenerator, LinearMap.add_apply, LinearMap.smul_apply, hx, hy]
    module
  exact_mod_cast (smul_left_injective ℂ hv e)


/-- The full affine conformal vector reduces to the rank-two Cartan one. -/
theorem level_one_cartan : levelOneVOA.conformalVector = cartanState levelOneAction := by
  have hs : SingP sl3Data 1 (omegaA sl3Data 1 - cartanState A) :=
    fun i n hn => cartan_relation n hn (sl3Data.generator i)
  have e := simpleProjection_eq_zero_of_SingP sl3Data 1 level_one hs
    (by decide : (0 : ℤ) < 2) (Submodule.sub_mem _ (omegaA_mem sl3Data 1) cartan_mem)
  rw [map_sub, sub_eq_zero] at e
  change simpleProjection sl3Data 1 level_one (omegaA sl3Data 1) = _
  rw [e, cartanState, map_smul, map_add]
  have h (x : Sl3) (v : Vacuum sl3Data 1) :
      simpleProjection sl3Data 1 level_one ((A).op (-1) x v) =
        levelOneAction.op (-1) x (simpleProjection sl3Data 1 level_one v) :=
    (simple_modes sl3Data 1 level_one (-1) x v).symm
  simp only [h]
  rfl

end
end VOA.Sl3CubicCoset
