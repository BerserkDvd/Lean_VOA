/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.InvariantCubic
import VOA.Examples.AffineSl3Lie

/-!
# The symmetric trace cubic in type A
-/

namespace VOA.AffineGeneral

open LieAlgebra.SpecialLinear
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem trace_inv (x a b c : sl n ℂ) :
    Matrix.trace (⁅x,a⁆.val * b.val * c.val) +
    Matrix.trace (a.val * ⁅x,b⁆.val * c.val) +
    Matrix.trace (a.val * b.val * ⁅x,c⁆.val) = 0 := by
  simp only [sl_bracket, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm x.val, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

/-- Polarization of twice the trace of the cube. -/
def traceCubic (n : Type*) [Fintype n] [DecidableEq n] : InvariantCubic (sl n ℂ) where
  form :=
    { toFun := fun a =>
        { toFun := fun b =>
            { toFun := fun c => Matrix.trace (a.val * b.val * c.val) +
                Matrix.trace (b.val * a.val * c.val)
              map_add' := by intros; simp [Matrix.mul_add]; abel
              map_smul' := by intros; simp [mul_add] }
          map_add' := by intros; ext; simp [Matrix.mul_add, Matrix.add_mul]; abel
          map_smul' := by intros; ext; simp [mul_add] }
      map_add' := by intros; ext; simp [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := by intros; ext; simp [mul_add] }
  swap a b c := add_comm _ _
  flip a b c := by
    change Matrix.trace (a.val * b.val * c.val) + Matrix.trace (b.val * a.val * c.val) =
      Matrix.trace (a.val * c.val * b.val) + Matrix.trace (c.val * a.val * b.val)
    rw [Matrix.trace_mul_comm _ c.val, Matrix.trace_mul_comm _ b.val,
      Matrix.mul_assoc c.val, Matrix.mul_assoc b.val, add_comm]
  inv x a b c := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    linear_combination trace_inv x a b c + trace_inv x b a c

/-- Every triple of distinct coordinates detects the cubic. -/
theorem traceCubic_cycle {i j k : n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (traceCubic n).form (single i j hij 1) (single j k hjk 1) (single k i hki 1) = 1 := by
  change Matrix.trace (Matrix.single i j (1 : ℂ) * Matrix.single j k 1 * Matrix.single k i 1) +
    Matrix.trace (Matrix.single j k (1 : ℂ) * Matrix.single i j 1 * Matrix.single k i 1) = 1
  rw [Matrix.single_mul_single_of_ne _ _ _ _ hki, zero_mul, Matrix.trace_zero, add_zero,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same, Matrix.trace_single_eq_same]
  simp

open AffineSl3 in
theorem traceCubic_sl3 : (traceCubic (Fin 3)).form e1 e2 f12 = 1 :=
  traceCubic_cycle (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide) (by decide)

end
end VOA.AffineGeneral
