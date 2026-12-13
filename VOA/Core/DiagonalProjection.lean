/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Projection of joint diagonal invariants

Given operators on two vector spaces, a joint invariant tensor is determined
by contraction against a single functional on the first space, provided no
nonzero stable subspace lies in its kernel. Only the first representation
has to satisfy this condition. The index set can be infinite and neither
representation has to be finite dimensional.
-/

namespace VOA.DiagonalProjection

noncomputable section
open TensorProduct Module

variable {K I V U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

/-- No nonzero stable subspace is invisible to the functional. -/
def Separates (A : I → End K V) (ε : V →ₗ[K] K) : Prop :=
  ∀ S : Submodule K V, (∀ i x, x ∈ S → A i x ∈ S) → S ≤ LinearMap.ker ε → S = ⊥

/-- Joint kernel of the diagonal operators. -/
def invariants (A : I → End K V) (B : I → End K U) : Submodule K (V ⊗[K] U) :=
  ⨅ i, LinearMap.ker ((A i).rTensor U + (B i).lTensor V)

theorem mem_iff {A : I → End K V} {B : I → End K U} {x : V ⊗[K] U} :
    x ∈ invariants A B ↔ ∀ i, (A i).rTensor U x + (B i).lTensor V x = 0 := by
  simp only [invariants, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.add_apply]

/-- Contraction on the first factor. -/
def project (ε : V →ₗ[K] K) : V ⊗[K] U →ₗ[K] U :=
  (TensorProduct.lid K U).toLinearMap.comp (ε.rTensor U)

@[simp] theorem project_tmul (ε : V →ₗ[K] K) (v : V) (u : U) :
    project ε (v ⊗ₜ[K] u) = ε v • u := by simp [project]

/-- Contracting on the second factor gives the coefficient space of a tensor. -/
private def coeff (x : V ⊗[K] U) : (U →ₗ[K] K) →ₗ[K] V :=
  { toFun := fun f => TensorProduct.rid K V (f.lTensor V x)
    map_add' := by intros; simp [LinearMap.lTensor_add]
    map_smul' := by intros; simp [LinearMap.lTensor_smul] }

@[simp] private theorem coeff_apply (x : V ⊗[K] U) (f : U →ₗ[K] K) :
    coeff x f = TensorProduct.rid K V (f.lTensor V x) := rfl

private theorem coeff_zero {x : V ⊗[K] U} (h : ∀ f, coeff x f = 0) : x = 0 := by
  let b := Free.chooseBasis K V
  let c := Free.chooseBasis K U
  apply (b.tensorProduct c).repr.injective
  rw [map_zero]
  ext ⟨i, j⟩
  have hc : (b.tensorProduct c).repr x (i,j) = b.coord i (coeff x (c.coord j)) := by
    clear h
    simp only [coeff_apply]
    induction x using TensorProduct.inductionOn with
    | tmul v u => simp [Basis.coord_apply]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [hc, h, map_zero]
  rfl

variable {A : I → End K V} {B : I → End K U} {ε : V →ₗ[K] K}

private theorem coeff_stable {x : V ⊗[K] U} (hx : x ∈ invariants A B)
    (i : I) (f : U →ₗ[K] K) : A i (coeff x f) = coeff x (-(f.comp (B i))) := by
  have h := mem_iff.mp hx i
  have hf := congrArg ((TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)) h
  rw [map_add, map_zero, ← eq_neg_iff_add_eq_zero] at hf
  simp only [coeff_apply]
  calc
    _ = ((TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)) ((A i).rTensor U x) := by
      clear hx h hf
      induction x using TensorProduct.inductionOn with
      | tmul => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    _ = _ := by
      rw [hf]
      clear hx h hf
      induction x using TensorProduct.inductionOn with
      | tmul => simp
      | add x y hx hy => simp only [map_add, neg_add, hx, hy]

/-- Every joint invariant is determined by its projection. -/
theorem eq_zero (hs : Separates A ε) {x : V ⊗[K] U}
    (hx : x ∈ invariants A B) (hp : project ε x = 0) : x = 0 := by
  have hS : LinearMap.range (coeff x) = ⊥ := by
    apply hs
    · rintro i _ ⟨f, rfl⟩
      exact ⟨_, (coeff_stable hx i f).symm⟩
    · rintro _ ⟨f, rfl⟩
      have h : ε (coeff x f) = f (project ε x) := by
        simp only [coeff_apply]
        clear hx hp
        induction x using TensorProduct.inductionOn with
        | tmul => simp [mul_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [LinearMap.mem_ker, h, hp, map_zero]
  apply coeff_zero
  intro f
  have hm := LinearMap.mem_range_self (coeff x) f
  rw [hS] at hm
  exact hm

theorem injOn (hs : Separates A ε) (B : I → End K U) :
    Set.InjOn (project ε) (invariants A B : Set (V ⊗[K] U)) := by
  intro x hx y hy he
  exact sub_eq_zero.mp (eq_zero hs ((invariants A B).sub_mem hx hy)
    (by rw [map_sub, he, sub_self]))

/-- Operators killed on the left by the functional still kill the projection on the right. -/
theorem right_annihilates {x : V ⊗[K] U} (hx : x ∈ invariants A B)
    (i : I) (hi : ∀ v, ε (A i v) = 0) : B i (project ε x) = 0 := by
  have h := congrArg (project ε) (mem_iff.mp hx i)
  rw [map_zero] at h
  refine Eq.trans ?_ h
  clear hx h
  induction x using TensorProduct.inductionOn with
  | tmul => simp [hi]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- A dimension bound on any subspace of joint invariants with known projection target. -/
theorem finrank_le (hs : Separates A ε) {S : Submodule K (V ⊗[K] U)}
    {T : Submodule K U} [Module.Finite K T]
    (hS : S ≤ invariants A B) (hT : ∀ x ∈ S, project ε x ∈ T) :
    finrank K S ≤ finrank K T := by
  let f : S →ₗ[K] T := ((project ε).comp S.subtype).codRestrict T fun x => hT x x.property
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun x y h =>
    Subtype.ext (injOn hs B (hS x.property) (hS y.property) (congrArg Subtype.val h))

end
end VOA.DiagonalProjection
