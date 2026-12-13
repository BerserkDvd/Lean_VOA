/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.QuotientCharacter
import VOA.Examples.Sl2DiagonalQuotient
import VOA.Examples.Sl2CosetConcreteVertex

/-!
# A character criterion for diagonal cosets

The last step of Arakawa–Creutzig–Linshaw, §12. A graded surjection from
a vacuum algebra onto the coset before taking the affine quotient and a
coefficientwise upper bound on the character after quotienting suffice.
Neither of these two representation-theoretic inputs is assumed globally.
-/

namespace VOA.Sl2DiagonalQuotient

open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete Sl2Sugawara QuotVOA
open Module (finrank)
open scoped TensorProduct

noncomputable section

variable {M N R : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup R] [Module ℂ R]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N) {k l : ℂ}
  (A : AffineSl2Action V.toPreVertexAlgebra.toSuper k)
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)

local notation "A₁" => maxQuotientAffineAction V A
local notation "D₀" => TranslatedAffineSl2Action.toAffineSl2Action (diagonal V W A B)
local notation "D₁" => TranslatedAffineSl2Action.toAffineSl2Action
  (diagonal (maxQuotientVOA V) W A₁ B)
local notation "T₀" => TranslatedAffineSl2Action.translation (diagonal V W A B)
local notation "T₁" => TranslatedAffineSl2Action.translation (diagonal (maxQuotientVOA V) W A₁ B)

theorem quotient_grade {d : ℂ} {x : M} (hx : x ∈ V.toPreVertexAlgebra.toSuper.grading d) :
    (maxGradedIdeal V).mkQ x ∈ (maxQuotientVOA V).toPreVertexAlgebra.toSuper.grading d := by
  by_cases h : ∃ n : ℕ, (n : ℂ) = d
  · obtain ⟨n,rfl⟩ := h
    change x ∈ V.toPreVertexAlgebra.gradingC _ at hx
    change _ ∈ (maxQuotientVOA V).toPreVertexAlgebra.gradingC _
    rw [← Int.cast_natCast, PreVertexAlgebra.gradingC_intCast] at hx ⊢
    exact Submodule.mem_map_of_mem hx
  · rw [voaNatSupported V d h, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _

theorem projection_grade (d : ℂ) {x : cosetSubspace D₀} (hx : x ∈ cosetGradingC D₀ d) :
    projection V W A B x ∈ cosetGradingC D₁ d := by
  let Q := LinearMap.rTensor N (maxGradedIdeal V).mkQ
  let S := TensorVA.tenGrading (maxQuotientVOA V).toPreVertexAlgebra.toSuper
    W.toPreVertexAlgebra.toSuper d
  refine TensorVA.tenGrading_induction V.toPreVertexAlgebra.toSuper
    W.toPreVertexAlgebra.toSuper (h := d) (motive := fun z => Q z ∈ S)
    ?_ ?_ ?_ ?_ (u := x.val) hx
  · rw [map_zero]; exact S.zero_mem
  · intro u v hu hv
    rw [map_add]
    exact S.add_mem hu hv
  · intro c u hu
    rw [map_smul]
    exact S.smul_mem c hu
  · intro i u hu v hv
    unfold Q
    rw [LinearMap.rTensor_tmul]
    exact TensorVA.tmul_mem_tenGrading _ _ (quotient_grade V hu) hv

/-- Identify the actual quotient coset. The equivalence respects the
vacuum and all products and is unique over the specified universal map. -/
theorem identify (hV : V.vacuum ≠ 0) (hW : W.vacuum ≠ 0) (hd : Nonresonant (k + l))
    (U : VertexOperatorAlgebra R) (f : R →ₗ[ℂ] cosetSubspace D₀)
    (hs : Function.Surjective f) (hv : f U.vacuum = cosetVacuum D₀)
    (hm : ∀ x n y, f (U.smul x n y) = cosetMode D₀ T₀ (f x) n (f y))
    (hg : ∀ n x, x ∈ U.grading n → f x ∈ cosetGradingC D₀ n)
    (hb : ∀ n : ℤ, finrank ℂ (cosetGradingC D₁ n) ≤
      finrank ℂ ((maxQuotientVOA U).grading n)) :
    ∃! e : (R ⧸ maxGradedIdeal U) ≃ₗ[ℂ] cosetSubspace D₁,
      (∀ x, e ((maxGradedIdeal U).mkQ x) = projection V W A B (f x)) ∧
      e (maxQuotientVOA U).vacuum = cosetVacuum D₁ ∧
      ∀ x n y, e ((maxQuotientVOA U).smul x n y) = cosetMode D₁ T₁ (e x) n (e y) := by
  let F := (projection V W A B).comp f
  have fv : F U.vacuum = cosetVacuum D₁ := by
    rw [LinearMap.comp_apply, hv, projection_vacuum]
  have fm (x n y) : F (U.smul x n y) = cosetMode D₁ T₁ (F x) n (F y) := by
    rw [LinearMap.comp_apply, hm, projection_mode]
    rfl
  have hi : U.IsIdeal (LinearMap.ker F) := by
    intro x y n hy
    rw [LinearMap.mem_ker] at hy ⊢
    rw [fm, hy, map_zero]
  have hn : F U.vacuum ≠ 0 := by
    rw [fv]
    intro he
    apply tensorSVA_vacuum_ne_zero _ _ (voaParityCompatible (maxQuotientVOA V))
      (voaParityCompatible W) (voaTensorGradingHyp (maxQuotientVOA V) W)
      (isSimple_maxQuotientVOA' V hV).vacuum_ne_zero hW
    exact congrArg Subtype.val he
  have hr (n : ℤ) : finrank ℂ ((U.grading n).map F) ≤
      finrank ℂ ((maxQuotientVOA U).grading n) := by
    refine le_trans (Submodule.finrank_mono (show (U.grading n).map F ≤
      cosetGradingC D₁ n from ?_)) (hb n)
    rintro _ ⟨x, hx, rfl⟩
    exact projection_grade V W A B _ (hg n x hx)
  obtain ⟨e, he, hu⟩ := QuotientCharacter.existsUnique_equiv U F hi hn
    ((projection_surjective V W A B hd).comp hs) hr
  refine ⟨e, ⟨he, (he U.vacuum).trans fv, ?_⟩, fun g h => hu g h.1⟩
  intro x n y
  obtain ⟨a,rfl⟩ := (maxGradedIdeal U).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (maxGradedIdeal U).mkQ_surjective y
  rw [SimpleQuot.maxQuotientVOA_mkQ_smul, he, he, he, fm]

end
end VOA.Sl2DiagonalQuotient
