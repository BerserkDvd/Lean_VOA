/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CubicTopProduct

/-!
# Central term of a diagonal cubic field

All four cubic summands give the same contracted triple of first modes
up to sign. The sign comes from the diagonal annihilation equation.
-/

namespace VOA.AffineGeneral.VacuumCurrents
open Sl2SemiInfinite Sl2CosetConcrete InvariantCubic
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {k l : ℂ} (D : LieData κ ι) (t : InvariantCubic 𝔤)

def cubicCentral (k l : ℂ) : ℂ :=
  3 * k * (k + D.h) * (2*k + D.h) * l * (l + D.h) * (2*l + D.h) *
    (k+l+D.h) * (k+l+2*D.h) * (2*k+2*l+3*D.h) *
    eval D t (fun x y z => t.form x y z)

variable {U : SuperVertexAlgebra M} {A : VacuumCurrents κ k U.vacuum}
  {B : VacuumCurrents κ l U.vacuum}

private theorem contract_scalar (r : ℂ) (v : M) :
    eval D t (fun x y z => (r * t.form x y z) • v) =
      (r * eval D t (fun x y z => t.form x y z)) • v := by
  simp only [eval, Finset.mul_sum, Finset.sum_smul, smul_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

private theorem pure_zero (A : VacuumCurrents κ k U.vacuum) (x : 𝔤) :
    A.op 0 x (A.op (-1) x U.vacuum) = 0 := by
  rw [zero_create, A.vacuum 0 le_rfl, lie_self]
  simp

theorem cubic_fifth (V : VacuumGrading U) (H : TranslationCovariant U)
    (X : CurrentFields U A) (Y : CurrentFields U B)
    (h : A.Commutes B) (hd : D.h ≠ 0)
    (hu : cubic D t A B ∈ U.grading 3) :
    mode (U.Y (cubic D t A B)) 5 (cubic D t A B) = cubicCentral D t k l • U.vacuum := by
  let u := cubic D t A B
  let r := l * (2*l+D.h) * (l+D.h) * (3*(k+D.h)*(2*k+D.h)*k)
  have ab (x : 𝔤) : A.op 0 x (B.op (-1) x U.vacuum) = 0 := by
    rw [← h, A.vacuum 0 le_rfl, map_zero]
  have ba (x : 𝔤) : B.op 0 x (A.op (-1) x U.vacuum) = 0 := by
    rw [h, B.vacuum 0 le_rfl, map_zero]
  have move (x : 𝔤) : B.op 1 x u = -A.op 1 x u := by
    have e := cubic_mem D t A B h hd 1 (by decide) x
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans
      (show A.op 1 x u + B.op 1 x u = 0 from e))
  have aaa (x y z : 𝔤) :
      A.op 1 z (A.op 1 y (A.op 1 x u)) = (r * t.form x y z) • U.vacuum := by
    rw [show u = cubic D t A B from rfl, cubic_detect D t A B h]
    unfold r
    rw [mul_assoc (l * _ * _)]
  have baa (x y z : 𝔤) :
      B.op 1 z (A.op 1 y (A.op 1 x u)) = (-r * t.form x y z) • U.vacuum := by
    rw [h, h, move, map_neg, map_neg, aaa, t.swap z, t.flip x, neg_mul, neg_smul]
  have abb (x y z : 𝔤) :
      A.op 1 z (B.op 1 y (B.op 1 x u)) = (r * t.form x y z) • U.vacuum := by
    rw [move, map_neg, map_neg, h, move, map_neg, map_neg, neg_neg, aaa, t.swap y x z]
  have bbb (x y z : 𝔤) :
      B.op 1 z (B.op 1 y (B.op 1 x u)) = (-r * t.form x y z) • U.vacuum := by
    rw [move, map_neg, map_neg, h, h, abb, t.flip y z x, t.swap y x z, neg_mul, neg_smul]
  change mode (U.Y (cubic D t A B)) 5 u = _
  have hw : u ∈ U.grading 3 := hu
  rw [cubic]
  simp only [map_add, map_sub, map_smul, mode_add, mode_sub, mode_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    top_cube D t V H X X (pure_zero A) hw, top_cube D t V H X Y ab hw,
    top_cube D t V H Y X ba hw, top_cube D t V H Y Y (pure_zero B) hw,
    aaa, baa, abb, bbb, contract_scalar]
  unfold cubicCentral r
  module

end
end VOA.AffineGeneral.VacuumCurrents
