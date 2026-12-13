/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CartanGround
import VOA.Examples.MatrixRootPowers

/-!
# An explicit string of ground states along a root

Successive odd modes of the opposite root realize the lattice points
on a root line. The corresponding positive modes return the preceding
ground states with coefficient one.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I
variable {i j : Fin n}
local notation "L" => sl (Fin n) ℂ
variable (W : VertexOperatorAlgebra M) (B : VacuumCurrents (form (Fin n)) 1 W.vacuum)
  (C : CartanModel W B)
local notation "E" => matrixRoot i j
local notation "F" => matrixRoot j i

omit [NeZero n] in
def rootCharge (i j : I) (q : ℕ) : Wt := q • root j i

omit [NeZero n] in
theorem charge_step (i j : I) (q : ℕ) :
    rootCharge i j (q + 1) = rootCharge i j q + root j i := by
  simp [rootCharge, add_smul]

omit [NeZero n] in
theorem charge_pair (h : i ≠ j) (q : ℕ) :
    rootCharge i j q i = -(q : ℤ) ∧ rootCharge i j q j = q := by
  simp [rootCharge, root, h, h.symm]

omit [NeZero n] in
theorem charge_energy (h : i ≠ j) (q : ℕ) :
    groundEnergy (rootCharge i j q) = (q : ℤ)^2 := by
  induction q with
  | zero => simp [groundEnergy, normSq, rootCharge]
  | succ q ih =>
    rw [charge_step, groundEnergy_step _ _ _ h.symm, ih, (charge_pair h q).1,
      (charge_pair h q).2, Nat.cast_succ]
    ring

def rootGround (i j : I) : ℕ → M
  | 0 => W.vacuum
  | q + 1 => B.op (-(2 * q + 1)) (matrixRoot j i) (rootGround i j q)

include C in
theorem ground_mem (i j : I) (q : ℕ) :
    rootGround W B i j q ∈ sector W B (rootCharge i j q) ((q : ℤ)^2) := by
  induction q with
  | zero =>
    rw [rootGround, rootCharge, zero_smul, Nat.cast_zero, zero_pow (by decide)]
    refine ⟨W.vacuum_mem, fun i => ?_⟩
    simpa using! B.vacuum 0 le_rfl (axis i)
  | succ q ih =>
    rw [rootGround, charge_step, Nat.cast_succ,
      show ((q : ℤ) + 1)^2 = q^2 - -(2 * q + 1) by ring]
    exact C.root_shift j i _ ih

include C in
theorem ground_lower (h : i ≠ j) (q : ℕ) :
    B.op (2 * q + 1) E (rootGround W B i j (q + 1)) = rootGround W B i j q := by
  have hq := ground_mem W B C i j q
  have hz := C.below (C.root_shift i j (2 * q + 1) hq) (by
    rw [groundEnergy_step _ _ _ h, charge_energy h, (charge_pair h q).1, (charge_pair h q).2]
    omega)
  have ha := ((sector_mem W B).mp hq).2
  rw [rootGround, B.comm, hz, map_zero, zero_add, add_neg_cancel, matrixRoot_lie,
    ite_eq_left rfl, ite_eq_left rfl, root_pair h, ite_eq_left rfl, map_sub, LinearMap.sub_apply]
  change B.op 0 (axis i) _ - B.op 0 (axis j) _ + _ = _
  rw [ha i, ha j, (charge_pair h q).1, (charge_pair h q).2, ← sub_smul, ← add_smul]
  push_cast
  ring_nf
  simp

end
end VOA.AffineGeneral.MatrixCurrent
