/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.InvariantCubic

/-!
# Quadratic and cubic invariants over a coefficient algebra

Evaluate the two raised tensors on an arbitrary linear functional with
values in a commutative algebra. The restriction formulas also work for
power series and polynomial families.
-/

namespace VOA.AffineGeneral.CurrentInvariants

open InvariantCubic
noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : LieData κ ι)
  {R : Type*} [CommRing R] [Algebra ℂ R]
  (t : InvariantCubic 𝔤) (f : 𝔤 →ₗ[ℂ] R)

/-- Dual-basis quadratic polynomial. -/
def quadratic : R := ∑ i, f (D.basis i) * f (D.dual i)

/-- The cubic polynomial of a symmetric invariant tensor. -/
def cubic : R := eval D t (fun a b c => f a * (f b * f c))

variable {I : Type*} [Fintype I] (a : I → 𝔤) (r : I → R)

/-- Pair a linear combination of Lie algebra elements with the argument. -/
def restrict (κ : LinearMap.BilinForm ℂ 𝔤) : 𝔤 →ₗ[ℂ] R where
  toFun x := ∑ j, κ (a j) x • r j
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

theorem contract (g : 𝔤 →ₗ[ℂ] R) :
    ∑ i, restrict a r κ (D.basis i) * g (D.dual i) = ∑ j, r j * g (a j) := by
  simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul,
    Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have e := congrArg g (dual_sum D (a j))
  rw [map_sum] at e
  simp only [map_smul] at e
  rw [e]

theorem quadratic_restrict :
    quadratic D (restrict a r κ) = ∑ i, ∑ j, κ (a j) (a i) • (r i * r j) := by
  rw [quadratic, contract]
  simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Algebra.mul_smul_comm]

private theorem contract_aux (x y : 𝔤) :
    ∑ i, t.form x y (D.dual i) • restrict a r κ (D.basis i) =
      ∑ j, t.form x y (a j) • r j := by
  have h := contract D a r ((Algebra.linearMap ℂ R).comp (t.form x y))
  simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, ← Algebra.smul_def,
    mul_comm _ (algebraMap ℂ R _)] using h

theorem cubic_restrict :
    cubic D t (restrict a r κ) =
      ∑ i, ∑ j, ∑ k, t.form (a i) (a j) (a k) • (r i * (r j * r k)) := by
  let u := restrict a r κ
  let g (x : 𝔤) : 𝔤 →ₗ[ℂ] R :=
    { toFun := fun y => ∑ k, t.form x y (a k) • r k
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_smul, Finset.smul_sum] }
  let h : 𝔤 →ₗ[ℂ] R :=
    { toFun := fun x => ∑ j, r j * g x (a j)
      map_add' := by intros; simp [g, add_smul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intros
        simp [g, mul_smul, Finset.smul_sum, ← Algebra.mul_smul_comm] }
  have e (x : 𝔤) : ∑ j, u (D.basis j) * g x (D.dual j) = h x := contract D a r (g x)
  have e' (x y : 𝔤) : ∑ i, t.form x y (D.dual i) • u (D.basis i) = g x y :=
    contract_aux D t a r x y
  unfold cubic eval
  change ∑ i, ∑ j, ∑ k, t.form (D.dual i) (D.dual j) (D.dual k) •
    (u (D.basis i) * (u (D.basis j) * u (D.basis k))) = _
  simp only [← Algebra.mul_smul_comm, ← Finset.mul_sum, e', e]
  rw [show ∑ i, u (D.basis i) * h (D.dual i) = _ from contract D a r h]
  simp only [h, g, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Algebra.mul_smul_comm]

end
end VOA.AffineGeneral.CurrentInvariants
