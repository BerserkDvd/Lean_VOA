/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.InvariantFormPStep
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Detecting states by two lowering operators

On a positive grade the operator L(1)L(-1) is injective. If a finite
dimensional subspace of the next grade has room for at most one more
state besides the translations, a single test on a quasi-primary
completes the detection criterion.
-/

namespace VOA.VertexOperatorAlgebra
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (V : VertexOperatorAlgebra M)

private theorem no_negative_eigenvalue (d a : ℕ) (ha : 0 < a) {x : M}
    (hx : x ∈ V.grading d) (h : V.L (-1) (V.L 1 x) + (a : ℂ) • x = 0) : x = 0 := by
  induction d generalizing a x with
  | zero =>
    rw [Nat.cast_zero, V.vacuum_grade] at hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hv : V.L 1 V.vacuum = 0 := (V.creation _).2 _ (by decide)
    rw [map_smul,hv,smul_zero,map_zero,zero_add] at h
    exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast ha.ne')
  | succ d ih =>
    have hm := V.L_one_lower hx
    rw [Nat.cast_succ, add_sub_cancel_right] at hm
    have hs := congrArg (fun f : End ℂ M => f (V.L 1 x)) V.L_one_L_neg_one
    simp only [Ring.lie_def, LinearMap.sub_apply, End.mul_apply, two_smul,
      LinearMap.add_apply, V.L_zero_grading _ hm, Int.cast_natCast] at hs
    have e := congrArg (V.L 1) h
    rw [map_add,map_smul,map_zero] at e
    have hz := ih (a + 2*d) (by omega) hm (by
      push_cast
      linear_combination (norm := module) e - hs)
    rw [hz,map_zero,zero_add] at h
    exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast ha.ne')

theorem translation_detected {d : ℕ} (hd : 0 < d) {x : M}
    (hx : x ∈ V.grading d) (h : V.L 1 (V.L (-1) x) = 0) : x = 0 := by
  have e := congrArg (fun f : End ℂ M => f x) V.L_one_L_neg_one
  simp only [Ring.lie_def,LinearMap.sub_apply,End.mul_apply,two_smul,LinearMap.add_apply,
    V.L_zero_grading _ hx,Int.cast_natCast,h] at e
  apply no_negative_eigenvalue V d (2*d) (by omega) hx
  push_cast
  linear_combination (norm := module) -e

theorem detect_of_translation {d : ℕ} (hd : 0 < d) (S T : Submodule ℂ M)
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T]
    (hs : S ≤ V.grading d) (ht : ∀ x ∈ S, V.L (-1) x ∈ T)
    (hb : finrank ℂ T ≤ finrank ℂ S + 1)
    (P : End ℂ M) {u : M} (hu : u ∈ T) (h1 : V.L 1 u = 0) (hp : P u ≠ 0)
    {x : M} (hx : x ∈ T) (hx1 : V.L 1 x = 0) (hxp : P x = 0) : x = 0 := by
  let f : S × ℂ →ₗ[ℂ] T :=
    { toFun y := ⟨V.L (-1) y.1.val + y.2 • u, T.add_mem (ht _ y.1.property) (T.smul_mem _ hu)⟩
      map_add' a b := by apply Subtype.ext; simp [add_smul]; abel
      map_smul' a b := by apply Subtype.ext; simp [smul_add,smul_smul] }
  have detect (y : S × ℂ) (hy : V.L 1 (f y).val = 0) (hz : P (f y).val = 0) : y = 0 := by
    change V.L 1 (V.L (-1) y.1.val + y.2 • u) = 0 at hy
    rw [map_add,map_smul,h1,smul_zero,add_zero] at hy
    have e := V.translation_detected hd (hs y.1.property) hy
    change P (V.L (-1) y.1.val + y.2 • u) = 0 at hz
    rw [e,map_zero,zero_add,map_smul] at hz
    exact Prod.ext (Subtype.ext e) ((smul_eq_zero.mp hz).resolve_right hp)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    exact detect y (by rw [hy]; exact map_zero _) (by rw [hy]; exact map_zero _)
  have he : finrank ℂ (S × ℂ) = finrank ℂ T := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
    rwa [finrank_prod,Module.finrank_self]
  obtain ⟨y,hy⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi ⟨x,hx⟩
  have e := detect y (by rw [hy]; exact hx1) (by rw [hy]; exact hxp)
  rw [e,map_zero] at hy
  exact congrArg Subtype.val hy.symm

end
end VOA.VertexOperatorAlgebra
