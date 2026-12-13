/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.SimpleQuotient
import VOA.Examples.AffineSimpleQuotient

/-!
# Vacuum current actions, tensor products and diagonal invariants

The action is linear in the Lie algebra element and has a specified
vacuum. It can act on a larger module or pass to a quotient.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VOA.AffineGeneral
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} {v : M} {w : N}

/-- The affine Lie algebra relations on a pointed module. -/
structure VacuumCurrents (κ : LinearMap.BilinForm ℂ 𝔤) (k : ℂ) (v : M) where
  op : ℤ → 𝔤 →ₗ[ℂ] End ℂ M
  vacuum : ∀ n, 0 ≤ n → ∀ x, op n x v = 0
  comm : ∀ m n x y u, op m x (op n y u) =
    op n y (op m x u) + op (m + n) ⁅x, y⁆ u +
      (if m+n = 0 then (m : ℂ) * k * κ x y else 0) • u

namespace VacuumCurrents

variable (A : VacuumCurrents κ k v) (B : VacuumCurrents κ l w)

/-- The common kernel for the full polynomial loop algebra. -/
def invariants : Submodule ℂ M where
  carrier := {u | ∀ n, 0 ≤ n → ∀ x, A.op n x u = 0}
  zero_mem' := by intro n _ x; exact map_zero _
  add_mem' := by intro a b ha hb n hn x; rw [map_add, ha n hn, hb n hn, add_zero]
  smul_mem' := by intro c a ha n hn x; rw [map_smul, ha n hn, smul_zero]

/-- The mode of index one generates the positive currents when the
adjoint Casimir is nonzero. No condition on the zero modes is needed. -/
theorem positive_of_one (D : LieData κ ι) (hd : D.h ≠ 0) {u : M}
    (ho : ∀ a, A.op 1 a u = 0) (n : ℤ) (hn : 0 < n) : ∀ x, A.op n x u = 0 := by
  change 1 ≤ n at hn
  induction n, hn using Int.leInduction with
  | base => exact ho
  | succ n hn ih =>
    intro x
    have kill (a b : 𝔤) : A.op (n+1) ⁅a, b⁆ u = 0 := by
      have h := A.comm n 1 a b u
      rw [ho, ih, map_zero, map_zero, zero_add, ite_eq_right (by omega), zero_smul,
        add_zero] at h
      exact h.symm
    have h := congrArg (fun y => A.op (n+1) y u) (D.casimir x)
    simp only [map_sum, LinearMap.sum_apply, kill, Finset.sum_const_zero,
      map_smul, LinearMap.smul_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (mul_ne_zero two_ne_zero hd)

/-- For nonzero adjoint Casimir, the zero and first modes suffice. -/
theorem mem_iff (D : LieData κ ι) (hd : D.h ≠ 0) (u : M) :
    u ∈ A.invariants ↔ (∀ x, A.op 0 x u = 0) ∧ (∀ x, A.op 1 x u = 0) := by
  constructor
  · exact fun h => ⟨h 0 le_rfl, h 1 (by decide)⟩
  rintro ⟨hz,ho⟩ n hn
  rcases hn.eq_or_lt with h | h
  · subst n
    exact hz
  · exact A.positive_of_one D hd ho n h

/-- Lift to the first tensor factor with an arbitrary spectator vacuum. -/
def left (w : N) : VacuumCurrents κ k (v ⊗ₜ[ℂ] w) where
  op n := (LinearMap.rTensorHom N).comp (A.op n)
  vacuum n hn x := by
    change (A.op n x).rTensor N (v ⊗ₜ[ℂ] w) = _
    rw [LinearMap.rTensor_tmul, A.vacuum n hn, TensorProduct.zero_tmul]
  comm m n x y u := by
    change (A.op m x).rTensor N ((A.op n y).rTensor N u) =
      (A.op n y).rTensor N ((A.op m x).rTensor N u) +
        (A.op (m + n) ⁅x, y⁆).rTensor N u + _ • u
    induction u with
    | tmul a b => simp only [LinearMap.rTensor_tmul, A.comm m n, TensorProduct.add_tmul,
        TensorProduct.smul_tmul']
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]; abel

/-- Lift to the second tensor factor. -/
def right (v : M) : VacuumCurrents κ l (v ⊗ₜ[ℂ] w) where
  op n := (LinearMap.lTensorHom M).comp (B.op n)
  vacuum n hn x := by
    change (B.op n x).lTensor M (v ⊗ₜ[ℂ] w) = _
    rw [LinearMap.lTensor_tmul, B.vacuum n hn, TensorProduct.tmul_zero]
  comm m n x y u := by
    change (B.op m x).lTensor M ((B.op n y).lTensor M u) =
      (B.op n y).lTensor M ((B.op m x).lTensor M u) +
        (B.op (m + n) ⁅x, y⁆).lTensor M u + _ • u
    induction u with
    | tmul a b => simp only [LinearMap.lTensor_tmul, B.comm m n, TensorProduct.tmul_add,
        TensorProduct.tmul_smul]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]; abel

variable {u : M} (C : VacuumCurrents κ l v)

/-- The two loop actions commute at every pair of mode indices. -/
def Commutes : Prop := ∀ m n x y a, C.op n y (A.op m x a) = A.op m x (C.op n y a)

theorem Commutes.symm (h : A.Commutes C) : C.Commutes A :=
  fun m n x y a => (h n m y x a).symm

theorem tensor_commutes : (A.left w).Commutes (B.right v) := by
  intro m n x y a
  induction a with
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Diagonal action at the sum of the levels. -/
def diagonal (h : A.Commutes C) : VacuumCurrents κ (k+l) v where
  op n := A.op n + C.op n
  vacuum n hn x := by simp [A.vacuum n hn, C.vacuum n hn]
  comm m n x y a := by
    simp only [LinearMap.add_apply, map_add, A.comm m n, C.comm m n, h m n, h n m]
    split <;> simp only [mul_add, add_mul, add_smul, zero_smul]
    all_goals abel

/-- The diagonal vacuum action on a tensor product. -/
def tensor : VacuumCurrents κ (k+l) (v ⊗ₜ[ℂ] w) :=
  diagonal _ _ (tensor_commutes A B)

theorem tensor_tmul (n : ℤ) (x : 𝔤) (a : M) (b : N) :
    (A.tensor B).op n x (a ⊗ₜ[ℂ] b) =
      A.op n x a ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] B.op n x b := rfl

/-- The current operators built from a linear family of VOA states. -/
def modes (V : VertexOperatorAlgebra M) (g : 𝔤 →ₗ[ℂ] M) (n : ℤ) :
    𝔤 →ₗ[ℂ] End ℂ M where
  toFun x := mode (V.Y (g x)) n
  map_add' x y := by rw [map_add, map_add, mode_add]
  map_smul' c x := by rw [map_smul, map_smul, mode_smul, RingHom.id_apply]

open AffineLie
variable [FiniteDimensional ℂ 𝔤] (D : LieData κ ι)

def universal (k : ℂ) : VacuumCurrents κ k (vacuumA D k) where
  op n := (vacuumRho κ D.invariant k).toLinearMap.comp (ofLoopₗ κ D.invariant n)
  vacuum n hn x := vacuum_pos_annihilate κ D.invariant k x n hn
  comm m n x y a := by
    change vacuumRho κ D.invariant k (ofLoop κ D.invariant x m)
      (vacuumRho κ D.invariant k (ofLoop κ D.invariant y n) a) = _
    rw [vacuumRho_comm, affine_bracket, map_add, LinearMap.add_apply, ← add_assoc]
    split
    · rw [map_smul, LinearMap.smul_apply, vacuum_acts_central, LinearMap.smul_apply,
        LinearMap.id_apply, smul_smul, show (m : ℂ) * κ x y * k = m * k * κ x y by ring]
      rfl
    · rw [map_zero, LinearMap.zero_apply, zero_smul]
      rfl

theorem universal_modes (k : ℂ) (hk : k + D.h ≠ 0) (n : ℤ) :
    modes (affineVOA D k hk) (currentState D k) n = (universal D k).op n := by
  apply D.basis.ext
  intro i
  change mode (YA D k hk (J D k i (-1) (vacuumA D k))) n = J D k i n
  rw [YA_current_state, Jfield_mode]

theorem simple_modes (k : ℂ) (hk : k + D.h ≠ 0) (n : ℤ) (x : 𝔤) (a : Vacuum D k) :
    modes (simpleVOA D k hk) (simpleCurrentState D k hk) n x (simpleProjection D k hk a) =
      simpleProjection D k hk ((universal D k).op n x a) := by
  rw [← universal_modes D k hk]
  exact SimpleQuot.maxQuotientVOA_mkQ_smul (affineVOA D k hk) _ _ _

def simple (k : ℂ) (hk : k + D.h ≠ 0) : VacuumCurrents κ k (simpleVOA D k hk).vacuum where
  op := modes (simpleVOA D k hk) (simpleCurrentState D k hk)
  vacuum n hn x := ((simpleVOA D k hk).creation _).2 n hn
  comm m n x y a := by
    obtain ⟨a,rfl⟩ := (maxIdeal D k hk).mkQ_surjective a
    change modes _ _ m x (modes _ _ n y (simpleProjection D k hk a)) = _
    rw [simple_modes, simple_modes]
    change _ = modes _ _ n y (modes _ _ m x (simpleProjection D k hk a)) +
      modes _ _ (m + n) ⁅x, y⁆ (simpleProjection D k hk a) + _ • simpleProjection D k hk a
    rw [simple_modes, simple_modes, simple_modes, (universal D k).comm, map_add,
      map_add, map_smul]

end VacuumCurrents
end
end VOA.AffineGeneral
