/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Inversion away from the generalized zero space

The inverse is characterized by two equations. This gives naturality for
commuting maps and preservation of every stable subspace, even if the
ambient space is an algebraic sum of finite pieces.
-/

namespace VOA.RelativeCochain.Spectral
open Module (End)
noncomputable section
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Every vector belongs to some finite invariant subspace. -/
def LocallyFinite (D : End K E) : Prop :=
  ∀ x, ∃ S : Submodule K E, FiniteDimensional K S ∧ x ∈ S ∧ ∀ y ∈ S, D y ∈ S

/-- The zero-extended inverse of D, with D^n separating the two summands. -/
structure Inverse (D : End K E) (n : ℕ) where
  R : End K E
  image : ∀ x, R x ∈ LinearMap.range (D ^ n)
  residual : ∀ x, (D ^ n) (x - D (R x)) = 0
  separated : Disjoint (LinearMap.ker (D ^ n)) (LinearMap.range (D ^ n))
  stable : ∀ S : Submodule K E, (∀ y ∈ S, D y ∈ S) → ∀ x ∈ S, R x ∈ S

variable {D : End K E} {n : ℕ}

private theorem pow_comm (D : End K E) (n : ℕ) (x : E) :
    (D ^ n) (D x) = D ((D ^ n) x) :=
  by rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']

private theorem inj_on_image
    (hd : Disjoint (LinearMap.ker (D ^ n)) (LinearMap.range (D ^ n))) (hn : 0 < n)
    {x y : E} (hx : x ∈ LinearMap.range (D ^ n)) (hy : y ∈ LinearMap.range (D ^ n))
    (h : D x = D y) : x = y := by
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hd _ _ ((LinearMap.range (D ^ n)).sub_mem hx hy)
  apply Module.End.pow_map_zero_of_le (show 1 ≤ n from hn)
  rw [pow_one, map_sub, h, sub_self]

private theorem unique
    (hd : Disjoint (LinearMap.ker (D ^ n)) (LinearMap.range (D ^ n))) (hn : 0 < n)
    {x y z : E} (hy : y ∈ LinearMap.range (D ^ n)) (hz : z ∈ LinearMap.range (D ^ n))
    (ey : (D ^ n) (x - D y) = 0) (ez : (D ^ n) (x - D z) = 0) : y = z := by
  apply inj_on_image hd hn hy hz
  apply sub_eq_zero.mp
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hz
  apply Submodule.disjoint_def.mp hd
  · rw [LinearMap.mem_ker, map_sub]
    rw [map_sub, sub_eq_zero] at ey ez
    exact sub_eq_zero.mpr (ey.symm.trans ez)
  · exact ⟨D a - D b, by rw [map_sub, pow_comm, pow_comm, ha, hb]⟩

/-- Local finite-dimensional inversion, also inside any specified stable subspace. -/
private theorem solve (hf : LocallyFinite D)
    (hd : Disjoint (LinearMap.ker (D ^ n)) (LinearMap.range (D ^ n))) (hn : 0 < n)
    (S : Submodule K E) (hs : ∀ y ∈ S, D y ∈ S) (x : E) (hx : x ∈ S) :
    ∃ y ∈ S, y ∈ LinearMap.range (D ^ n) ∧ (D ^ n) (x - D y) = 0 := by
  obtain ⟨T, hT, hxt, ht⟩ := hf x
  let U := (T ⊓ S) ⊓ LinearMap.range (D ^ n)
  have : FiniteDimensional K U :=
    Submodule.finiteDimensional_of_le (show U ≤ T from inf_le_left.trans inf_le_left)
  let L : End K U := D.restrict (by
    rintro z ⟨⟨hz, hzs⟩, w, rfl⟩
    exact ⟨⟨ht _ hz, hs _ hzs⟩, D w, pow_comm D n w⟩)
  have hi : Function.Injective L := fun a b h =>
    Subtype.ext (inj_on_image hd hn a.2.2 b.2.2 (congrArg Subtype.val h))
  have hm (k : ℕ) : (D ^ k) x ∈ T ⊓ S := by
    induction k with
    | zero => exact ⟨hxt, hx⟩
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact ⟨ht _ ih.1, hs _ ih.2⟩
  have hsurj (k : ℕ) : Function.Surjective (L ^ k) := by
    induction k with
    | zero => exact fun a => ⟨a, rfl⟩
    | succ k ih =>
      rw [pow_succ']
      exact (LinearMap.surjective_of_injective hi).comp ih
  obtain ⟨y, hy⟩ := hsurj (n+1) ⟨(D ^ n) x, hm n, x, rfl⟩
  have he (k : ℕ) : ((L ^ k) y : E) = (D ^ k) (y : E) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  refine ⟨y, y.2.1.2, y.2.2, ?_⟩
  have h := (he (n+1)).symm.trans (congrArg Subtype.val hy)
  rw [map_sub, sub_eq_zero, ← Module.End.mul_apply, ← pow_succ]
  exact h.symm

/-- Construct the inverse without choosing a basis, eigenvalues, or a complement. -/
def inverse (hf : LocallyFinite D)
    (hd : Disjoint (LinearMap.ker (D ^ n)) (LinearMap.range (D ^ n))) (hn : 0 < n) :
    Inverse D n := by
  have hex (x : E) : ∃ y ∈ LinearMap.range (D ^ n), (D ^ n) (x - D y) = 0 := by
    obtain ⟨y, _, hy⟩ := solve hf hd hn ⊤ (fun _ _ => trivial) x trivial
    exact ⟨y, hy⟩
  choose r hr er using hex
  refine ⟨⟨⟨r, ?_⟩, ?_⟩, hr, er, hd, ?_⟩
  · intro x y
    apply unique hd hn (hr _) ((LinearMap.range _).add_mem (hr x) (hr y)) (er _)
    rw [map_add, add_sub_add_comm, map_add, er, er, zero_add]
  · intro c x
    change r (c • x) = c • r x
    apply unique hd hn (hr _) ((LinearMap.range _).smul_mem c (hr x)) (er _)
    rw [map_smul, ← smul_sub, map_smul, er, smul_zero]
  · intro S hs x hx
    obtain ⟨y, hy, hr', e⟩ := solve hf hd hn S hs x hx
    change r x ∈ S
    rwa [unique hd hn (hr x) hr' (er x) e]

theorem Inverse.natural (I : Inverse D n) (hn : 0 < n) (f : End K E)
    (h : ∀ x, D (f x) = f (D x)) (x : E) : I.R (f x) = f (I.R x) := by
  have hp (k : ℕ) (v : E) : (D ^ k) (f v) = f ((D ^ k) v) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, h]
  refine unique I.separated hn (I.image _) ?_ (I.residual _) ?_
  · obtain ⟨y, hy⟩ := I.image x
    exact ⟨f y, by rw [hp, hy]⟩
  · rw [h, ← map_sub, hp, I.residual, map_zero]

def Inverse.P (I : Inverse D n) : End K E := 1 - D * I.R

theorem Inverse.fixed (I : Inverse D n) (hn : 0 < n) {x : E}
    (hx : (D ^ n) x = 0) : I.R x = 0 ∧ I.P x = x := by
  have h : I.R x = 0 := unique I.separated hn (I.image x) (Submodule.zero_mem _)
    (I.residual x) (by rw [map_zero, sub_zero, hx])
  exact ⟨h, by change x - D (I.R x) = x; rw [h, map_zero, sub_zero]⟩

/-- Fitting decomposition on a finite piece. The cutoff may vary with the piece. -/
theorem fitting [FiniteDimensional K E] (D : End K E) :
    ∃ n : ℕ, 0 < n ∧ (⨆ m : ℕ, LinearMap.ker (D ^ m)) = LinearMap.ker (D ^ n) ∧
      Nonempty (Inverse D n) := by
  obtain ⟨n, h, hs, hn⟩ := (D.eventually_disjoint_ker_pow_range_pow.and
    (D.eventually_iSup_ker_pow_eq.and (Filter.eventually_gt_atTop 0))).exists
  exact ⟨n, hn, hs, ⟨inverse (fun x => ⟨⊤, inferInstance, trivial, fun _ _ => trivial⟩) h hn⟩⟩

end
end VOA.RelativeCochain.Spectral
