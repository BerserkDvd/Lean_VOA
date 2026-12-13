/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.RegularSpecialization
import VOA.Core.ProjectedDescent
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Reconstruction from projected generator words

An injective linear test on each algebra can replace the separating
family of vacuum moments. The common target need not have any products.
-/

namespace VOA
noncomputable section

/-- A single rational expression gives identical values over the same parameter. -/
theorem Specializes.fiber {L K : Type*} [Field K] {t f : L → K} {a : K}
    (h : Specializes t f a) {x y : L} (he : t x = t y) : f x = f y := by
  obtain ⟨p,q,_,_,h⟩ := h
  apply mul_right_cancel₀ (h y).1
  rw [← (h y).2, ← he, (h x).2]

namespace VacuumMoments

variable {ι V U M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
  {Z : VertexOperatorAlgebra V} {W : VertexOperatorAlgebra U} {g : ι → V} {f : ι → U}

/-- Grade preservation makes injectivity a test on the natural-number grades. -/
theorem injective_of_grades (p : V →ₗ[ℂ] U)
    (h : ∀ j : ℤ, ∀ x ∈ Z.grading j, p x ∈ W.grading j)
    (hi : ∀ j : ℕ, ∀ x ∈ Z.grading j, p x = 0 → x = 0) : Function.Injective p := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  classical
  have aux (n : ℤ) : p (piHom Z n x) = piHom W n (p x) := by
    have hsum : p x = ∑ j ∈ (DirectSum.decompose Z.grading x).support, p (piHom Z j x) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose Z.grading x]
      exact map_sum p _ _
    rw [hsum, map_sum, Finset.sum_eq_single n]
    · rw [piHom_of_mem W (h n _ (piHom_mem Z n x))]
    · intro j _ hj
      rw [piHom_of_mem_ne W hj (h j _ (piHom_mem Z j x))]
    · intro hn
      rw [DFinsupp.notMem_support_iff] at hn
      rw [show piHom Z n x = 0 from by rw [piHom_apply, hn]; rfl, map_zero, map_zero]
  rw [← DirectSum.sum_support_decompose Z.grading x]
  apply Finset.sum_eq_zero
  intro j _
  have hj := piHom_mem Z j x
  rcases le_or_gt 0 j with e | e
  · exact hi j.toNat _ (by rwa [Int.toNat_of_nonneg e]) ((aux j).trans (by rw [hx,map_zero]))
  rw [Z.positivity j e, Submodule.mem_bot] at hj
  exact hj

/-- Reconstruct the marked vertex algebra and identify its comparison map. -/
theorem projected_equiv (hg : Cyclic Z g) (hf : Cyclic W f)
    (p : V →ₗ[ℂ] M) (q : U →ₗ[ℂ] M)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (he : ∀ w, p (act Z g w Z.vacuum) = q (act W f w W.vacuum)) :
    ∃ e : V ≃ₗ[ℂ] U, IsVOAHom Z W e.toLinearMap ∧ (∀ i, e (g i) = f i) ∧
      ∀ x, q (e x) = p x := by
  obtain ⟨e,hom,surj,marks,h⟩ := projected_surjection hg hf p q hq he
  have inj : Function.Injective e := fun x y eq =>
    hp ((h x).symm.trans ((congrArg q eq).trans (h y)))
  exact ⟨LinearEquiv.ofBijective e ⟨inj, surj⟩, hom, marks, h⟩

end VacuumMoments
end
end VOA
