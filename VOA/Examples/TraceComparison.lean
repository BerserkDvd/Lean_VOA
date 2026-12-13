/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.ProjectedReconstruction
import VOA.Examples.TraceMoments

/-!
# Comparing first factors in diagonal type A cosets

Projected words agree at the same level, even at exceptional levels
for the basis theorem. When both projections are isomorphisms in each
grade, this comparison identifies the conformal vertex algebras.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents OscillatorTowers DiagonalProjection VacuumMoments
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)

namespace TraceFactor
universe u

/-- Index a constant-level family by the possible first factors. -/
private structure Member (n : ℕ) (k : TraceLevel n) where
  space : Type u
  [add : AddCommGroup space]
  [mod : Module ℂ space]
  factor : TraceFactor n k space

attribute [local instance] Member.add Member.mod

variable {k : TraceLevel n} {V U : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] (C : TraceFactor n k V) (E : TraceFactor n k U)

theorem moments_eq {α : Type*} (s : α → ℕ) (w : VacuumMoments.Word α) :
    moment C.algebra (C.field ∘ s) C.vacuum_ne_zero w =
      moment E.algebra (E.field ∘ s) E.vacuum_ne_zero w := by
  let x : Member n k := { space := V, factor := C }
  let y : Member n k := { space := U, factor := E }
  exact (moment_specializes s (fun _ : Member.{u} n k => k)
    (V := fun p => p.space) (fun p => p.factor) w).fiber (x := x) (y := y) rfl

private theorem eq_by_dual {M : Type*} [AddCommGroup M] [Module ℂ M]
    {a b : M} (h : ∀ f : M →ₗ[ℂ] ℂ, f a = f b) : a = b := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  rw [map_sub, h f, sub_self]

theorem projected_act_eq {α : Type*} (s : α → ℕ) (w : VacuumMoments.Word α) :
    C.projection (act C.algebra (C.field ∘ s) w C.algebra.vacuum) =
      E.projection (act E.algebra (E.field ∘ s) w E.algebra.vacuum) := by
  let x : Member n k := { space := V, factor := C }
  let y : Member n k := { space := U, factor := E }
  apply eq_by_dual
  intro f
  exact (act_specializes s (fun _ : Member.{u} n k => k)
    (V := fun p => p.space) (fun p => p.factor) w f).fiber (x := x) (y := y) rfl

theorem projection_injective (h : ∀ d, C.Complete d) : Function.Injective C.projection := by
  refine injective_of_grades C.projection C.projection_graded ?_
  intro j x hx e
  have hx' : C.toSinglets j ⟨x,hx⟩ = 0 := Subtype.ext e
  have hz := (h j).bijective.1 (hx'.trans (map_zero (C.toSinglets j)).symm)
  exact congrArg Subtype.val hz

local notation "N" => (Fintype.card I : ℂ)

theorem generator_zero :
    C.generator 0 = ((k.val+1+N)/(N*k.val*1)) • C.algebra.conformalVector :=
  Subtype.ext (coefficient_stress C.Z W C.A B D rfl k.property.1 (levelOne_regular I)
    k.property.2 C.stress (simple_sugawara D 1 (levelOne_shift I)))

private theorem stress_image {M P : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] {u v : M} {a b : P} {c : ℂ} (hc : c ≠ 0)
    (hu : u = c • v) (ha : a = c • b) (e : M ≃ₗ[ℂ] P) (he : e u = a) : e v = b := by
  rw [hu, ha, map_smul] at he
  exact smul_right_injective P hc he

private theorem marked_equiv {α M P R : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
    (Z : VertexOperatorAlgebra M) (T : VertexOperatorAlgebra P) (a : α → M) (b : α → P)
    (ca : Cyclic Z a) (cb : Cyclic T b) (p : M →ₗ[ℂ] R) (q : P →ₗ[ℂ] R)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (test : ∀ w, p (act Z a w Z.vacuum) = q (act T b w T.vacuum))
    (i : α) {c : ℂ} (hc : c ≠ 0)
    (ha : a i = c • Z.conformalVector) (hb : b i = c • T.conformalVector) :
    ∃! e : M ≃ₗ[ℂ] P, IsVOAHom Z T e.toLinearMap ∧ (∀ j, e (a j) = b j) ∧
      e Z.conformalVector = T.conformalVector ∧ ∀ x, q (e x) = p x := by
  obtain ⟨e,hom,hgen,hproj⟩ := projected_equiv ca cb p q hp hq test
  have hw := stress_image hc ha hb e (hgen i)
  exact ⟨e, ⟨hom,hgen,hw,hproj⟩, fun t ht =>
    LinearEquiv.ext fun x => hq ((ht.2.2.2 x).trans (hproj x).symm)⟩

/-- The equivalence preserves the chosen generators, the conformal vector
and the vacuum projection. Uniqueness follows from injectivity of the projection. -/
theorem comparison (h : ∀ d, C.Complete d) (g : ∀ d, E.Complete d) :
    ∃! e : (C.A.tensor B).invariants ≃ₗ[ℂ] (E.A.tensor B).invariants,
      IsVOAHom C.algebra E.algebra e.toLinearMap ∧
      (∀ i, e (C.generator i) = E.generator i) ∧
      e C.algebra.conformalVector = E.algebra.conformalVector ∧
      ∀ x, E.projection (e x) = C.projection x := by
  have hc := C.projection_injective h
  have he := E.projection_injective g
  have ac := cyclic_of_strong C.algebra C.generator (C.strong_generation h)
  have ae := cyclic_of_strong E.algebra E.generator (E.strong_generation g)
  have hn : (k.val+1+N)/(N*k.val*1) ≠ 0 :=
    div_ne_zero k.property.2 (mul_ne_zero (mul_ne_zero card_ne (regular_level k.property.1))
      one_ne_zero)
  exact marked_equiv C.algebra E.algebra C.generator E.generator ac ae
    C.projection E.projection hc he (C.projected_act_eq E (spin (n := n + 1)))
    0 hn C.generator_zero E.generator_zero

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
