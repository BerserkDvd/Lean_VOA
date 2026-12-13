/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2CosetExact
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Descending the diagonal commutant through a maximal graded ideal

The quotient map on the first tensor factor preserves the vacuum,
all vertex products and the difference of the Sugawara vectors.
At nonresonant diagonal level its restriction to the commutant is
surjective. This is the quotient step of Arakawa–Creutzig–Linshaw,
*W-algebras as coset vertex algebras*, §12, for sl₂.
-/

namespace VOA.Sl2DiagonalQuotient

open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete Sl2DiagonalProjection Sl2Sugawara
open QuotVOA
open scoped TensorProduct

noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N) {k l : ℂ}
  (A : AffineSl2Action V.toPreVertexAlgebra.toSuper k)
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)

local notation "V₀" => V.toPreVertexAlgebra.toSuper
local notation "W₀" => W.toPreVertexAlgebra.toSuper
local notation "q" => Submodule.mkQ (maxGradedIdeal V)
local notation "Q" => LinearMap.rTensor N q

theorem quotient_mode (a : M) (n : ℤ) (x : M) :
    q (mode ((V₀).Y a) n x) =
      mode ((maxQuotientVOA V).toPreVertexAlgebra.toSuper.Y (q a)) n (q x) :=
  (SimpleQuot.maxQuotientVOA_mkQ_smul V a n x).symm

/-- Naturality of the product field for the first-factor quotient. -/
theorem tensor_mode (u : M ⊗[ℂ] N) (n : ℤ) (v : M ⊗[ℂ] N) :
    Q (mode (TensorVA.tenY V₀ W₀ u) n v) =
      mode (TensorVA.tenY (maxQuotientVOA V).toPreVertexAlgebra.toSuper W₀ (Q u)) n (Q v) := by
  induction u with
  | add x y hx hy => rw [map_add, map_add, map_add, mode_add, mode_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, hx, hy]
  | tmul a b =>
    induction v with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      have hb : b ∈ (W₀).parity 0 := DSMor.mem_parity_zero_toSuper _ _
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, mode_apply, mode_apply,
        TensorVA.tenY_tmul_parity _ _ _ hb, TensorVA.tenY_tmul_parity _ _ _ hb,
        TensorVA.kappaTen_zero, TensorVA.kappaTen_zero, LinearMap.id_apply,
        LinearMap.id_apply, TensorVA.rawCoeff_tmul, TensorVA.rawCoeff_tmul,
        map_finsum _ (TensorVA.raw_support V₀ W₀ a b _ x y)]
      apply finsum_congr
      intro m
      have h := quotient_mode V a (-m-1) x
      simp only [mode_apply, show -(-m-1)-1 = m by omega] at h
      rw [LinearMap.rTensor_tmul, h]

/-- Diagonal action with its actual translation on the two ordinary factors. -/
def diagonal := tensorTranslatedAffineAction
  (⟨A, voaTranslation V⟩ : TranslatedAffineSl2Action V₀ k)
  (⟨B, voaTranslation W⟩ : TranslatedAffineSl2Action W₀ l)
  (voaParityCompatible V) (voaParityCompatible W) (voaTensorGradingHyp V W)

local notation "A₁" => maxQuotientAffineAction V A
local notation "D₀" => TranslatedAffineSl2Action.toAffineSl2Action (diagonal V W A B)
local notation "D₁" => TranslatedAffineSl2Action.toAffineSl2Action
  (diagonal (maxQuotientVOA V) W A₁ B)

theorem tensor_current (a : Fin 3) : Q ((D₀).current a) = (D₁).current a := by
  change Q (tensorCurrentState A B a) = tensorCurrentState A₁ B a
  rw [tensorCurrentState, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
  rfl

theorem intertwines (a : Fin 3) (n : ℤ) (x : M ⊗[ℂ] N) :
    Q (Jop D₀ a n x) = Jop D₁ a n (Q x) := by
  change Q (mode (TensorVA.tenY V₀ W₀ ((D₀).current a)) n x) =
    mode (TensorVA.tenY (maxQuotientVOA V).toPreVertexAlgebra.toSuper W₀ ((D₁).current a)) n (Q x)
  rw [tensor_mode, tensor_current]

/-- Restriction of the tensor projection to the two current commutants. -/
def projection : cosetSubspace D₀ →ₗ[ℂ] cosetSubspace D₁ :=
  ((Q).comp (cosetSubspace D₀).subtype).codRestrict _ fun x =>
    map_mem D₀ D₁ Q (intertwines V W A B) x.property

theorem projection_vacuum :
    projection V W A B (cosetVacuum D₀) = cosetVacuum D₁ := by
  apply Subtype.ext
  change Q ((V₀).vacuum ⊗ₜ[ℂ] (W₀).vacuum) = (maxQuotientVOA V).vacuum ⊗ₜ[ℂ] (W₀).vacuum
  rw [LinearMap.rTensor_tmul]
  rfl

theorem projection_mode (x y : cosetSubspace D₀) (n : ℤ) :
    projection V W A B (cosetMode D₀ (diagonal V W A B).translation x n y) =
      cosetMode D₁ (diagonal (maxQuotientVOA V) W A₁ B).translation
        (projection V W A B x) n (projection V W A B y) :=
  Subtype.ext (tensor_mode V W x n y)

theorem projection_surjective (hk : Nonresonant (k + l)) :
    Function.Surjective (projection V W A B) := by
  have h := map_coset_of_surjective D₀ (diagonal V W A B).translation D₁ Q
    (intertwines V W A B) hk
    (natSupported_tensorSVA _ _ _ _ _ (voaNatSupported V) (voaNatSupported W))
    (LinearMap.rTensor_surjective N (maxGradedIdeal V).mkQ_surjective)
  intro y
  obtain ⟨x, hx, he⟩ := (show y.val ∈ (cosetSubspace D₀).map Q by rw [h]; exact y.property)
  exact ⟨⟨x,hx⟩, Subtype.ext he⟩

theorem quotient_sugawara : q (sugawaraState A) = sugawaraState A₁ := by
  simp only [sugawaraState, quadraticState, map_smul, map_sum, quotient_mode]
  rfl

private theorem map_sugawara {U R : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup R] [Module ℂ R] {S : SuperVertexAlgebra U} {P : SuperVertexAlgebra R}
    (C : AffineSl2Action S k) (D : AffineSl2Action P k) (f : U →ₗ[ℂ] R)
    (hc : ∀ i, f (C.current i) = D.current i)
    (hf : ∀ a n x, f (Jop C a n x) = Jop D a n (f x)) :
    f (sugawaraState C) = sugawaraState D := by
  unfold Jop at hf
  simp only [sugawaraState, quadraticState, map_smul, map_sum, hf, hc]

theorem tensor_sugawara : Q (sugawaraState D₀) = sugawaraState D₁ :=
  map_sugawara D₀ D₁ Q (tensor_current V W A B) (intertwines V W A B)

/-- The projection preserves the normalized coset stress tensor. -/
theorem projection_conformal (hk : k + 2 ≠ 0) (hl : l + 2 ≠ 0) (hd : k + l + 2 ≠ 0) :
    projection V W A B (tensorCosetConformalState A B hk hl hd
      (voaParityCompatible V) (voaParityCompatible W) (voaTensorGradingHyp V W)) =
    tensorCosetConformalState A₁ B hk hl hd (voaParityCompatible (maxQuotientVOA V))
      (voaParityCompatible W) (voaTensorGradingHyp (maxQuotientVOA V) W) := by
  apply Subtype.ext
  change Q (tensorSugawaraState A B - sugawaraState D₀) =
    tensorSugawaraState A₁ B - sugawaraState D₁
  rw [map_sub, tensor_sugawara, tensorSugawaraState, map_add,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, quotient_sugawara]
  rfl

section Affine

open AffineSl2GeneralRigidity

variable (t : ℂ) (ht : t + 2 ≠ 0)

theorem one_ne_critical : (1 : ℂ) + 2 ≠ 0 := by norm_num

/-- The canonical map from the universal-first-factor diagonal coset at
levels (t,1) to the corresponding simple-first-factor coset. -/
abbrev levelOneProjection :=
  projection (universal t ht) (simple 1 one_ne_critical)
    (universalAction t ht).toAffineSl2Action (simpleAction 1 one_ne_critical).toAffineSl2Action

theorem levelOneProjection_surjective (hd : Nonresonant (t + 1)) :
    Function.Surjective (levelOneProjection t ht) :=
  projection_surjective _ _ _ _ hd

/-- In particular every admissible sl₂ level satisfies the hypotheses.
Reduction to lowest terms is unnecessary for this step. -/
theorem nonresonant_succ_of_fraction {p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (h : t + 2 = (p : ℂ) / r) : Nonresonant (t + 1) := by
  apply nonresonant_of_pos
  rw [show t + 1 + 2 = t + 2 + 1 by ring, h]
  have he : (p : ℂ) / r = ((p / (r : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.add_re, Complex.ofReal_re, Complex.one_re]
  positivity

theorem levelOneProjection_surjective_of_fraction
    {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (h : t + 2 = (p : ℂ) / r) :
    Function.Surjective (levelOneProjection t ht) :=
  levelOneProjection_surjective t ht (nonresonant_succ_of_fraction t hp hr h)

end Affine
end
end VOA.Sl2DiagonalQuotient
