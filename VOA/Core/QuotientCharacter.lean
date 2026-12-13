/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.QuotientVOA
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Identifying a simple quotient by an upper bound on its character

For a nonzero vacuum image with ideal kernel, the dimensions of the
images of the weight spaces are bounded below by those of the simple
quotient. The reverse inequalities force equality of the kernels.
The recipient need only be a vector space.
-/

namespace VOA.QuotientCharacter

open QuotVOA
open Module (finrank)

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M) (f : M →ₗ[ℂ] N)

private theorem grade_kernel {U : Type*} [AddCommGroup U] [Module ℂ U]
    (g : M →ₗ[ℂ] U) (S : Submodule ℂ M) [FiniteDimensional ℂ S]
    (hle : LinearMap.ker f ≤ LinearMap.ker g)
    (hr : finrank ℂ (S.map f) ≤ finrank ℂ (S.map g)) :
    LinearMap.ker g ⊓ S ≤ LinearMap.ker f := by
  have h : LinearMap.ker (f.domRestrict S) = LinearMap.ker (g.domRestrict S) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · intro x hx
      exact hle (show f x = 0 from hx)
    have e := (f.domRestrict S).finrank_range_add_finrank_ker
    have d := (g.domRestrict S).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict] at e d
    omega
  intro x hx
  have hmem : (⟨x,hx.2⟩ : S) ∈ LinearMap.ker (g.domRestrict S) := hx.1
  rw [← h] at hmem
  exact hmem

/-- It suffices to bound the dimension of the image in each weight.
No simplicity assumption on the image is needed. -/
theorem ker_eq (hi : V.IsIdeal (LinearMap.ker f)) (hv : f V.vacuum ≠ 0)
    (hb : ∀ n, finrank ℂ ((V.grading n).map f) ≤
      finrank ℂ ((maxQuotientVOA V).grading n)) :
    LinearMap.ker f = maxGradedIdeal V := by
  have hle : LinearMap.ker f ≤ maxGradedIdeal V := le_maxGradedIdeal' hi hv
  refine le_antisymm hle ((maxGradedIdeal_isGradedIdeal V).le.trans (iSup_le fun n => ?_))
  have : FiniteDimensional ℂ (V.grading n) := V.finrank n
  have hk : LinearMap.ker (maxGradedIdeal V).mkQ = maxGradedIdeal V := Submodule.ker_mkQ _
  have h := grade_kernel f (maxGradedIdeal V).mkQ (V.grading n)
    (by rw [hk]; exact hle) (hb n)
  rwa [hk] at h

/-- The isomorphism given by equality of the kernel with the maximal ideal. -/
theorem existsUnique_equiv_of_ker (hs : Function.Surjective f)
    (he : LinearMap.ker f = maxGradedIdeal V) :
    ∃! e : (M ⧸ maxGradedIdeal V) ≃ₗ[ℂ] N, ∀ x, e ((maxGradedIdeal V).mkQ x) = f x := by
  let F := (maxGradedIdeal V).liftQ f he.ge
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ he.le
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨(maxGradedIdeal V).mkQ x, rfl⟩
  refine ⟨LinearEquiv.ofBijective F ⟨inj,surj⟩, fun _ => rfl, ?_⟩
  intro e he'
  ext z
  obtain ⟨x,rfl⟩ := (maxGradedIdeal V).mkQ_surjective z
  exact he' x

/-- A surjective map satisfying the character test uniquely identifies
its target with the simple quotient, compatibly with the projection. -/
theorem existsUnique_equiv (hi : V.IsIdeal (LinearMap.ker f)) (hv : f V.vacuum ≠ 0)
    (hs : Function.Surjective f) (hb : ∀ n, finrank ℂ ((V.grading n).map f) ≤
      finrank ℂ ((maxQuotientVOA V).grading n)) :
    ∃! e : (M ⧸ maxGradedIdeal V) ≃ₗ[ℂ] N, ∀ x, e ((maxGradedIdeal V).mkQ x) = f x :=
  existsUnique_equiv_of_ker V f hs (ker_eq V f hi hv hb)

end VOA.QuotientCharacter
