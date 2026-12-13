/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.QuotientCharacter
import VOA.Examples.Sl2CosetSimplicity
import VOA.Examples.VirasoroSimple
import VOA.Examples.VirasoroVOA

/-!
# Descent of universal coset realizations for sl₂

A surjection from a vacuum algebra to the universal-first-factor
coset identifies its simple quotient with the simple-factor coset.
The argument uses exactness at nonresonant diagonal level and direct
simplicity of the target, independently of branching characters.
-/

namespace VOA.Sl2CosetDescent

open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete Sl2Sugawara Sl2DiagonalQuotient
open AffineSl2GeneralRigidity QuotVOA

noncomputable section

section General
variable {N R : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
  (k : ℂ) (hk : k + 2 ≠ 0) (W : VertexOperatorAlgebra N) {l : ℂ}
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)

local notation "A₀" => TranslatedAffineSl2Action.toAffineSl2Action (universalAction k hk)
local notation "A₁" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction k hk)
local notation "D₀" => diagonal (universal k hk) W A₀ B
local notation "D₁" => diagonal (simple k hk) W A₁ B
local notation "C₀" => TranslatedAffineSl2Action.toAffineSl2Action D₀
local notation "C₁" => TranslatedAffineSl2Action.toAffineSl2Action D₁
local notation "T₀" => TranslatedAffineSl2Action.translation D₀
local notation "T₁" => TranslatedAffineSl2Action.translation D₁
local notation "Q" => projection (universal k hk) W A₀ B

set_option maxHeartbeats 600000 in
-- Comparing the descended action with the simple action unfolds both tensor products.
/-- The only input about the universal realization is a surjective
vacuum and product preserving linear map. Gradedness is unnecessary. -/
theorem identify (hs : W.IsSimple) (hd : Nonresonant (k + l))
    (U : VertexOperatorAlgebra R) (f : R →ₗ[ℂ] cosetSubspace C₀)
    (hf : Function.Surjective f) (hv : f U.vacuum = cosetVacuum C₀)
    (hm : ∀ x n y, f (U.smul x n y) = cosetMode C₀ T₀ (f x) n (f y)) :
    ∃! e : (R ⧸ maxGradedIdeal U) ≃ₗ[ℂ] cosetSubspace C₁,
      (∀ x, e ((maxGradedIdeal U).mkQ x) = Q (f x)) ∧
      e (maxQuotientVOA U).vacuum = cosetVacuum C₁ ∧
      ∀ x n y, e ((maxQuotientVOA U).smul x n y) = cosetMode C₁ T₁ (e x) n (e y) := by
  let F : R →ₗ[ℂ] cosetSubspace C₁ := (Q).comp f
  have surj : Function.Surjective F :=
    (projection_surjective (universal k hk) W A₀ B hd).comp hf
  have fv : F U.vacuum = cosetVacuum C₁ := by
    exact (congrArg Q hv).trans (projection_vacuum (universal k hk) W A₀ B)
  have fm (x n y) : F (U.smul x n y) = cosetMode C₁ T₁ (F x) n (F y) :=
    (congrArg Q (hm x n y)).trans (projection_mode (universal k hk) W A₀ B (f x) (f y) n)
  have hi : U.IsIdeal (LinearMap.ker F) := by
    intro x y n hy
    rw [LinearMap.mem_ker] at hy ⊢
    rw [fm, hy, map_zero]
  have hn : F U.vacuum ≠ 0 := by
    rw [fv]
    intro he
    apply tensorSVA_vacuum_ne_zero _ _ (simpleParityCompatible k hk)
      (voaParityCompatible W) (voaTensorGradingHyp (simple k hk) W)
      (simpleVacuum_ne_zero k hk) hs.vacuum_ne_zero
    exact congrArg Subtype.val he
  have hle := le_maxGradedIdeal' hi hn
  have he : LinearMap.ker F = maxGradedIdeal U := by
    have stable : ∀ x ∈ (maxGradedIdeal U).map F, ∀ n y,
        cosetMode C₁ T₁ x n y ∈ (maxGradedIdeal U).map F := by
      rintro _ ⟨a, ha, rfl⟩ n y
      obtain ⟨b,rfl⟩ := surj y
      exact ⟨_, absorbsLeft_of_isIdeal (maxGradedIdeal_isIdeal U) a b n ha, fm a n b⟩
    have hbot := Sl2CosetSimplicity.ideal_dichotomy k hk W B hs hd _ stable
    refine le_antisymm hle ?_
    rcases hbot with h | h
    · intro x hx
      have hmem := Submodule.mem_map_of_mem (f := F) hx
      rwa [h, Submodule.mem_bot] at hmem
    · have hu : U.vacuum ≠ 0 := fun hu => hn (by rw [hu, map_zero])
      obtain ⟨x,hx,hxv⟩ := (show F U.vacuum ∈ (maxGradedIdeal U).map F by rw [h]; trivial)
      have hdiff : U.vacuum - x ∈ LinearMap.ker F := by
        rw [LinearMap.mem_ker, map_sub, hxv, sub_self]
      have hvac := (maxGradedIdeal U).add_mem (hle hdiff) hx
      rw [sub_add_cancel] at hvac
      exact (vacuum_not_mem_maxGradedIdeal U hu hvac).elim
  obtain ⟨e, he', hu⟩ := QuotientCharacter.existsUnique_equiv_of_ker U F surj he
  refine ⟨e, ⟨he', (he' U.vacuum).trans fv, ?_⟩, fun g h => hu g h.1⟩
  intro x n y
  obtain ⟨a,rfl⟩ := (maxGradedIdeal U).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (maxGradedIdeal U).mkQ_surjective y
  rw [SimpleQuot.maxQuotientVOA_mkQ_smul, he', he', he', fm]

end General

section LevelOne

open VirModule VirSimple

variable (k : ℂ) (hk : k + 2 ≠ 0) (p r : ℕ)

local notation "L" => simple 1 one_ne_critical
local notation "A₀" => TranslatedAffineSl2Action.toAffineSl2Action (universalAction k hk)
local notation "A₁" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction k hk)
local notation "B" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction 1 one_ne_critical)
local notation "D₀" => diagonal (universal k hk) L A₀ B
local notation "D₁" => diagonal (simple k hk) L A₁ B
local notation "C₀" => TranslatedAffineSl2Action.toAffineSl2Action D₀
local notation "C₁" => TranslatedAffineSl2Action.toAffineSl2Action D₁
local notation "T₀" => TranslatedAffineSl2Action.translation D₀
local notation "T₁" => TranslatedAffineSl2Action.translation D₁
local notation "c" => (minimalCentralCharge p (p + r) : ℂ)

/-- The predicted minimal-model central charge at shifted level p / r. -/
theorem central_charge (hp : 0 < p) (hr : 0 < r) (h : k + 2 = (p : ℂ) / r) :
    3 * k / (k + 2) + 1 - 3 * (k + 1) / (k + 1 + 2) = c := by
  have hk' : k = (p : ℂ) / r - 2 := eq_sub_of_add_eq h
  have ep : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have er : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have es : (p : ℂ) + r ≠ 0 := by exact_mod_cast (by omega : p + r ≠ 0)
  rw [show k + 1 + 2 = k + 2 + 1 by ring, h,
    show (p : ℂ) / r + 1 = ((p : ℂ) + r) / r by field_simp, hk']
  unfold minimalCentralCharge
  push_cast
  field_simp
  ring

set_option maxHeartbeats 800000 in
-- Specialization also compares both Virasoro quotient carriers and the two Sugawara states.
/-- Conditional rank-one minimal-model identification. The input is the
universal Virasoro realization before the first affine quotient. Only
surjectivity there is required. No branching or simplicity input remains. -/
theorem minimalModel (hp : 0 < p) (hr : 0 < r) (h : k + 2 = (p : ℂ) / r)
    (f : VirUniv c →ₗ[ℂ] cosetSubspace C₀)
    (hf : Function.Surjective f) (hv : f (virasoroVOA c).vacuum = cosetVacuum C₀)
    (hm : ∀ x n y, f ((virasoroVOA c).smul x n y) = cosetMode C₀ T₀ (f x) n (f y))
    (hw : f (virasoroVOA c).conformalVector = tensorCosetConformalState A₀ B hk
      one_ne_critical (nonresonant_succ_of_fraction k hp hr h).ne
      (universalParityCompatible k hk) (simpleParityCompatible 1 one_ne_critical)
      (voaTensorGradingHyp (universal k hk) L)) :
    ∃! e : (VirUniv c ⧸ maxIdealVir c) ≃ₗ[ℂ] cosetSubspace C₁,
      (∀ x, e ((maxIdealVir c).mkQ x) = levelOneProjection k hk (f x)) ∧
      e (virasoroSimple c).vacuum = cosetVacuum C₁ ∧
      (∀ x n y, e ((virasoroSimple c).smul x n y) = cosetMode C₁ T₁ (e x) n (e y)) ∧
      e (virasoroSimple c).conformalVector = tensorCosetConformalState A₁ B hk
        one_ne_critical (nonresonant_succ_of_fraction k hp hr h).ne
        (simpleParityCompatible k hk) (simpleParityCompatible 1 one_ne_critical)
        (simpleTensorGradingHyp k hk 1 one_ne_critical) := by
  have hd := nonresonant_succ_of_fraction k hp hr h
  obtain ⟨e, ⟨he,hev,hem⟩, hu⟩ := identify k hk L B (simple_isSimple 1 one_ne_critical)
    hd (virasoroVOA c) f hf hv hm
  refine ⟨e, ⟨he, hev, hem, ?_⟩, fun g hg => hu g ⟨hg.1, hg.2.1, hg.2.2.1⟩⟩
  exact (he (virasoroVOA c).conformalVector).trans
    ((congrArg (levelOneProjection k hk) hw).trans
      (projection_conformal (universal k hk) L A₀ B hk one_ne_critical hd.ne))

end LevelOne
end
end VOA.Sl2CosetDescent
