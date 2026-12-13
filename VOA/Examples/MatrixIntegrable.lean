/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixRootPowers
import VOA.Examples.MatrixCurrentWeights

/-!
# Integrability from an affine root relation

Local nilpotence of a creation mode propagates from the vacuum by
the adjoint string of a matrix root. The opposite positive mode then
bounds every pair of coordinates of a primary weight.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I
local notation "L" => sl (Fin n) ℂ

section
variable (T : End ℂ M)

private theorem persists {x : M} {a b : ℕ} (h : (T ^ a) x = 0) (hab : a ≤ b) :
    (T ^ b) x = 0 := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, pow_add, End.mul_apply, h, map_zero]

private def locallyKilled : Submodule ℂ M where
  carrier := {x | ∃ r : ℕ, (T ^ r) x = 0}
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a + b, by rw [map_add, persists T ha (by omega), persists T hb (by omega),
      add_zero]⟩
  smul_mem' := by
    rintro c x ⟨r,hr⟩
    exact ⟨r, by rw [map_smul,hr,smul_zero]⟩

private theorem killed_step (F : End ℂ M)
    (hc : ∀ x ∈ locallyKilled T, T (F x) - F (T x) ∈ locallyKilled T)
    (x : M) (hx : x ∈ locallyKilled T) : F x ∈ locallyKilled T := by
  obtain ⟨r,hr⟩ := hx
  induction r generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hr
    rw [hr,map_zero]
    exact Submodule.zero_mem _
  | succ r ih =>
    have h := hc x ⟨_,hr⟩
    rw [pow_succ,End.mul_apply] at hr
    have hm := (locallyKilled T).add_mem h (ih (T x) hr)
    rw [sub_add_cancel] at hm
    obtain ⟨s,hs⟩ := hm
    exact ⟨s+1,by rw [pow_succ, End.mul_apply, hs]⟩

end

variable {k : ℂ} {v : M} (A : VacuumCurrents (form (Fin n)) k v)

omit [NeZero n] in
private theorem adjoint_step (e a : L) (m : ℤ)
    (h : ∀ x ∈ locallyKilled (A.op (-1) e),
      A.op (-1 + m) ⁅e, a⁆ x ∈ locallyKilled (A.op (-1) e)) :
    ∀ x ∈ locallyKilled (A.op (-1) e), A.op m a x ∈ locallyKilled (A.op (-1) e) := by
  apply killed_step
  intro x hx
  rw [A.comm, add_assoc, add_sub_cancel_left]
  exact Submodule.add_mem _ (h x hx) (Submodule.smul_mem _ _ hx)

theorem root_nilpotent (hg : NegativeGenerated A) {i j : I} (hij : i ≠ j)
    {q : ℕ} (hz : rootPower A (matrixRoot i j) q = 0) (x : M) :
    ∃ r : ℕ, ((A.op (-1) (matrixRoot i j)) ^ r) x = 0 := by
  let e := matrixRoot i j
  let T := A.op (-1) e
  have hv : v ∈ locallyKilled T := by
    have he (r : ℕ) : (T ^ r) v = rootPower A e r := by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ',End.mul_apply,ih]; rfl
    exact ⟨q,(he q).trans hz⟩
  change x ∈ locallyKilled T
  suffices h : locallyKilled T = ⊤ by rw [h]; trivial
  apply hg _ hv
  intro m _ a
  apply adjoint_step
  apply adjoint_step
  apply adjoint_step
  intro y _
  have he : ⁅e,⁅e, a⁆⁆ = (-2 * form I a e) • e := by
    rw [← lie_skew e a, lie_neg, lie_skew]
    exact root_twice hij a
  rw [he,lie_smul,lie_self,smul_zero,map_zero,LinearMap.zero_apply]
  exact Submodule.zero_mem _

section
variable {i j : Fin n} {w : Fin n → ℤ} {x : M} {S : Submodule ℂ M}
local notation "F" => A.op (-1) (matrixRoot i j)
local notation "E" => A.op 1 (matrixRoot j i)

private theorem power_weight (hx : x ∈ (matrixAction A).space S w) (a : I) (r : ℕ) :
    A.op 0 (axis a) (((F) ^ r) x) =
      ((w a : ℂ) + r * (root i j a : ℂ)) • (((F) ^ r) x) := by
  induction r with
  | zero => simpa using! hx.2 a
  | succ r ih =>
    rw [pow_succ',End.mul_apply,A.comm,ih,axis_root]
    simp only [map_smul,LinearMap.smul_apply,zero_add,Int.cast_zero,zero_mul,
      ite_self,zero_smul,add_zero,← add_smul,Nat.cast_succ]
    ring_nf

private theorem lower_power (hij : i ≠ j) (hx : x ∈ (matrixAction A).space S w)
    (hp : (E) x = 0) (r : ℕ) :
    (E) (((F) ^ (r + 1)) x) =
      (((r : ℂ) + 1) * (k + w j - w i - r)) • (((F) ^ r) x) := by
  have step (m : ℕ) :
      (E) (((F) ^ (m + 1)) x) =
        (F) ((E) (((F) ^ m) x)) +
        (k + w j - w i - 2 * m) • (((F) ^ m) x) := by
    rw [pow_succ',End.mul_apply,A.comm,add_neg_cancel,matrixRoot_lie,
      ite_eq_left rfl,ite_eq_left rfl,root_pair hij.symm,ite_eq_left rfl,
      Int.cast_one,one_mul,mul_one,map_sub,LinearMap.sub_apply]
    change _ + (A.op 0 (axis j) _ - A.op 0 (axis i) _) + _ = _
    rw [power_weight A hx, power_weight A hx,add_assoc,← sub_smul,← add_smul]
    simp [root,hij,hij.symm]
    ring_nf
  induction r with
  | zero =>
    rw [step]
    simp [hp]
  | succ r ih =>
    rw [step, ih, map_smul, ← End.mul_apply, ← pow_succ', ← add_smul, Nat.cast_succ]
    ring_nf

theorem primary_difference (hg : NegativeGenerated A) {κ : ℕ} (hk : k = κ)
    (hij : i ≠ j) (hz : rootPower A (matrixRoot i j) (κ + 1) = 0)
    (hx : x ∈ (matrixAction A).space S w) (hne : x ≠ 0) (hp : (E) x = 0) :
    w i - w j ≤ κ := by
  obtain ⟨r,hr⟩ := root_nilpotent A hg hij hz x
  by_contra! hlt
  induction r with
  | zero => exact hne hr
  | succ r ih =>
    apply ih
    have h := lower_power A hij hx hp r
    rw [hr, map_zero] at h
    have h' : k + w j - w i - r ≠ 0 := by
      rw [hk]
      exact_mod_cast (show (κ : ℤ) + w j - w i - r ≠ 0 by omega)
    exact (smul_eq_zero.mp h.symm).resolve_left (mul_ne_zero
      (by exact_mod_cast Nat.succ_ne_zero r) h')

end

end
end VOA.AffineGeneral.MatrixCurrent
