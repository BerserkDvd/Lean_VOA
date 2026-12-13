/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2LevelOneCount
import VOA.Examples.Sl2DiagonalVOA
import VOA.Examples.VirasoroVacuumHom

/-!
# Virasoro realization of the diagonal sl₂ coset

With a universal first factor the ordered-word bijection is the universal
Virasoro homomorphism. Exactness and simplicity descend this identification
to the simple first factor, including all positive rational shifted levels.
-/

namespace VOA.Sl2CosetDescent

open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete Sl2Sugawara Sl2DiagonalQuotient
open AffineSl2GeneralRigidity QuotVOA VirModule VirSimple

noncomputable section

variable (k : ℂ) (hk : k + 2 ≠ 0)

local notation "U" => universal k hk
local notation "A₀" => TranslatedAffineSl2Action.toAffineSl2Action (universalAction k hk)
local notation "A₁" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction k hk)

section General
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (W : VertexOperatorAlgebra M)
  {l : ℂ} (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)
  (hl : l + 2 ≠ 0) (hd : k + l + 2 ≠ 0) (hb : sugawaraState B = W.conformalVector)

local notation "C" => diagonalCosetVOA U W A₀ B hk hl hd (universalAction_sugawara k hk) hb

/-- At the matching charge the explicit ordered-word map preserves all
vertex products, even when the second level is different from one. -/
theorem descendantMap_hom (z : ℂ) (hc : (C).centralCharge = z) :
    IsVOAHom (virasoroVOA z) C (descendantMap k hk W B hl hd z) := by
  have e := eq_descendantMap k hk W B hl hd z (vacuumMap C hc)
    (vacuumMap_vacuum C hc) (fun n x => vacuumMap_mode C hc (-(n : ℤ) - 1) x)
  rw [← e]
  exact vacuumMap_hom C hc

end General

local notation "L" => simple 1 one_ne_critical
local notation "B" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction 1 one_ne_critical)

/-- The central charge of the diagonal coset with second level one. -/
def diagonalCharge (k : ℂ) : ℂ := 1 - 6 / ((k + 2) * (k + 3))

variable (hr : Nonresonant (k + 1))

/-- The commutant inside the product of the universal level-k and simple
level-one vacuum algebras, with the difference conformal vector. -/
def universalCoset (hr : Nonresonant (k + 1)) :=
  diagonalCosetVOA U L A₀ B hk one_ne_critical hr.ne
    (universalAction_sugawara k hk) (simpleAction_sugawara 1 one_ne_critical)

/-- The corresponding commutant with both factors simple. -/
def simpleCoset (hr : Nonresonant (k + 1)) :=
  diagonalCosetVOA (simple k hk) L A₁ B hk one_ne_critical hr.ne
    (simpleAction_sugawara k hk) (simpleAction_sugawara 1 one_ne_critical)

theorem universalCoset_charge :
    (universalCoset k hk hr).centralCharge = diagonalCharge k := by
  change (U).centralCharge + (L).centralCharge - 3 * (k + 1) / (k + 1 + 2) = _
  rw [AffineVOA.Inst.closed_centralCharge, bCentralCharge, diagonalCharge]
  have hd : k + 3 ≠ 0 := by rw [show k + 3 = k + 1 + 2 by ring]; exact hr.ne
  rw [show k + 1 + 2 = k + 3 by ring]
  field_simp
  ring

local notation "φ" => descendantMap k hk L B one_ne_critical hr.ne (diagonalCharge k)

/-- Conformal isomorphism at every noncritical first level with
nonresonant diagonal level, on the full universal vacuum modules. -/
theorem universal_realization :
    Function.Bijective φ ∧
      IsVOAHom (virasoroVOA (diagonalCharge k)) (universalCoset k hk hr) φ ∧
      φ (virasoroVOA (diagonalCharge k)).conformalVector =
        (universalCoset k hk hr).conformalVector :=
  ⟨levelOne_bijective k hk hr _,
    descendantMap_hom k hk L B one_ne_critical hr.ne (simpleAction_sugawara 1 one_ne_critical)
      _ (universalCoset_charge k hk hr),
    descendantMap_conformal k hk L B one_ne_critical hr.ne _⟩

local notation "C₁" => TranslatedAffineSl2Action.toAffineSl2Action
  (diagonal (simple k hk) L A₁ B)

/-- The unique compatible conformal equivalence after passage to the simple
first factor. The source is the simple Virasoro VOA at the computed charge. -/
theorem simple_realization :
    ∃! e : (VirUniv (diagonalCharge k) ⧸ maxIdealVir (diagonalCharge k)) ≃ₗ[ℂ] cosetSubspace C₁,
      (∀ x, e ((maxIdealVir (diagonalCharge k)).mkQ x) = levelOneProjection k hk (φ x)) ∧
      IsVOAHom (virasoroSimple (diagonalCharge k)) (simpleCoset k hk hr) e.toLinearMap ∧
      e (virasoroSimple (diagonalCharge k)).conformalVector =
        (simpleCoset k hk hr).conformalVector := by
  obtain ⟨hf,hm,hw⟩ := universal_realization k hk hr
  obtain ⟨e,⟨he,hev,hem⟩,hu⟩ := identify k hk L B (simple_isSimple 1 one_ne_critical)
    hr (virasoroVOA (diagonalCharge k)) φ hf.2 hm.map_vacuum hm.map_smul
  refine ⟨e, ⟨he, ⟨hev,hem⟩, ?_⟩, fun g hg =>
    hu g ⟨hg.1, hg.2.1.map_vacuum, hg.2.1.map_smul⟩⟩
  exact (he (virasoroVOA (diagonalCharge k)).conformalVector).trans
    ((congrArg (levelOneProjection k hk) hw).trans
      (projection_conformal U L A₀ B hk one_ne_critical hr.ne))

variable (p r : ℕ)
local notation "c" => (minimalCentralCharge p (p + r) : ℂ)

/-- The rank-one minimal-model theorem for positive rational shifted level.
Take p at least two and p,r coprime for the usual minimal-model labels. -/
theorem minimalModel_realization (hp : 0 < p) (hr' : 0 < r) (h : k + 2 = (p : ℂ) / r) :
    ∃ e : (VirUniv c ⧸ maxIdealVir c) ≃ₗ[ℂ] cosetSubspace C₁,
      IsVOAHom (virasoroSimple c)
        (simpleCoset k hk (nonresonant_succ_of_fraction k hp hr' h)) e.toLinearMap ∧
      e (virasoroSimple c).conformalVector =
        (simpleCoset k hk (nonresonant_succ_of_fraction k hp hr' h)).conformalVector := by
  have hs := nonresonant_succ_of_fraction k hp hr' h
  have hc : diagonalCharge k = c := by
    rw [← universalCoset_charge k hk hs]
    change (U).centralCharge + (L).centralCharge - 3 * (k + 1) / (k + 1 + 2) = _
    rw [AffineVOA.Inst.closed_centralCharge, bCentralCharge]
    exact central_charge k p r hp hr' h
  rw [← hc]
  obtain ⟨e, he, _⟩ := simple_realization k hk hs
  exact ⟨e, he.2⟩

end
end VOA.Sl2CosetDescent
