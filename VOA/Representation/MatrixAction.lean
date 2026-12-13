/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Commutative.WeylTrace
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-!
# Integral weight spaces for matrix operators

The ambient module may be infinite dimensional. A separate stable
subspace permits working one finite grade at a time.
-/

namespace VOA.TypeAWeyl
open Module Finset
noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

/-- The matrix-unit relations for a representation of gl(n). -/
structure Action (n : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] where
  E : Fin n → Fin n → End ℂ M
  comm : ∀ i j k l v, E i j (E k l v) = E k l (E i j v) +
    ((if j = k then E i l v else 0) - (if l = i then E k j v else 0))

namespace Action
variable (A : Action n M)

def cas : End ℂ M := ∑ i, ∑ j, A.E i j * A.E j i

theorem cas_apply (v : M) : A.cas v = ∑ i, ∑ j, A.E i j (A.E j i v) := by
  simp only [cas, LinearMap.sum_apply, End.mul_apply]

theorem cas_comm (k l : I) (v : M) :
    A.cas (A.E k l v) = A.E k l (A.cas v) := by
  have h (i j : I) : A.E k l (A.E i j (A.E j i v)) =
      A.E i j (A.E j i (A.E k l v)) +
        (if l = j then A.E i j (A.E k i v) else 0) -
        (if i = k then A.E i j (A.E j l v) else 0) +
        (if l = i then A.E k j (A.E j i v) else 0) -
        (if j = k then A.E i l (A.E j i v) else 0) := by
    rw [A.comm k l i j, A.comm k l j i, map_add, map_sub, apply_ite (A.E i j),
      apply_ite (A.E i j), map_zero]
    abel
  rw [cas_apply, cas_apply]
  simp only [map_sum, h, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun i j => if i = k then A.E i j (A.E j l v) else 0),
    sum_comm (f := fun i j => if l = i then A.E k j (A.E j i v) else 0)]
  simp

def Stable (G : Submodule ℂ M) : Prop := ∀ i j v, v ∈ G → A.E i j v ∈ G

def space (G : Submodule ℂ M) (w : Wt) : Submodule ℂ M where
  carrier := {v | v ∈ G ∧ ∀ i, A.E i i v = (w i : ℂ) • v}
  zero_mem' := ⟨G.zero_mem, by simp⟩
  add_mem' hx hy := ⟨G.add_mem hx.1 hy.1, by simp [map_add, hx.2, hy.2, smul_add]⟩
  smul_mem' c _ hx := ⟨G.smul_mem c hx.1, by simp [hx.2, smul_comm c]⟩

def fixed (G : Submodule ℂ M) : Submodule ℂ M :=
  G ⊓ ⨅ i, ⨅ j, LinearMap.ker (A.E i j)

theorem mem_fixed {G : Submodule ℂ M} {v : M} :
    v ∈ A.fixed G ↔ v ∈ G ∧ ∀ i j, A.E i j v = 0 := by
  simp [fixed]

variable {A} {G : Submodule ℂ M} {w : Fin n → ℤ} {v : M}

theorem Stable.move (h : A.Stable G) (i j : I) (hv : v ∈ A.space G w) :
    A.E i j v ∈ A.space G (w + root i j) := by
  refine ⟨h _ _ _ hv.1, fun k => ?_⟩
  rw [A.comm, hv.2, map_smul]
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp_all only [root, Pi.add_apply, Pi.sub_apply, Pi.single_apply, eq_comm,
      ite_true, ite_false] <;>
    simp_all [add_smul]

theorem Stable.cas_mem (h : A.Stable G) (hv : v ∈ A.space G w) :
    A.cas v ∈ A.space G w := by
  refine ⟨?_, fun i => ?_⟩
  · rw [cas_apply]
    exact G.sum_mem fun i _ => G.sum_mem fun j _ => h i j _ (h j i _ hv.1)
  · rw [← cas_comm, hv.2, map_smul]

instance space_finite [FiniteDimensional ℂ G] (A : Action n M) (w : Wt) :
    FiniteDimensional ℂ (A.space G w) :=
  Module.Finite.of_injective (Submodule.inclusion (show A.space G w ≤ G from fun _ h => h.1))
    (Submodule.inclusion_injective _)

theorem Stable.finite_weights [FiniteDimensional ℂ G] (h : A.Stable G) :
    Set.Finite {w | ∃ v ∈ A.space G w, v ≠ 0} := by
  let T (i : I) : End ℂ G := (A.E i i).restrict (h i i)
  let s (i : I) := (fun z : ℤ => (z : ℂ)) ⁻¹' {z | (T i).HasEigenvalue z}
  have hs (i : I) : (s i).Finite :=
    (T i).finite_hasEigenvalue.preimage Int.cast_injective.injOn
  apply (Set.Finite.pi' hs).subset
  rintro u ⟨x, hx, ne⟩ i
  apply End.hasEigenvalue_of_hasEigenvector (x := (⟨x, hx.1⟩ : G))
  exact ⟨End.mem_eigenspace_iff.mpr (Subtype.ext (hx.2 i)), fun e => ne (congrArg Subtype.val e)⟩

end Action

def normSq (w : Wt) : ℤ := ∑ i, (w i)^2

theorem normSq_pos {w : Wt} (hw : w ≠ 0) : 0 < normSq w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact sum_pos' (fun k _ => sq_nonneg (w k))
    ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩

theorem normSq_step (w : Wt) (i j : I) (h : i ≠ j) :
    normSq (w + root i j) = normSq w + 2 * (w i - w j + 1) := by
  have e (k : I) : ((w + root i j) k)^2 = (w k)^2 +
      (if i = k then 2 * w i + 1 else 0) + (if j = k then 1 - 2 * w j else 0) := by
    by_cases hi : i = k
    · subst k; simp [root, h, Ne.symm h]; ring
    by_cases hj : j = k
    · subst k; simp [root, h, Ne.symm h]; ring
    simp [root, hi, hj, Ne.symm hi, Ne.symm hj]
  simp only [normSq, e, sum_add_distrib, Fintype.sum_ite_eq]
  ring

end
end VOA.TypeAWeyl
