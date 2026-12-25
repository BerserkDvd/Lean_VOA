/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedGradings

/-!
# Coordinates on the hatted span of an induced module

The monomials in the hatted generators on the vectors `b_j` of a basis of the bottom are a basis of
the hatted span of an induced module of the complex of `𝔰𝔩_N` (`Induced.hatVec_li`,
`Induced.inert_hatVec`).  This file has the coordinates (`Induced.coordX`), induction on the vectors
of the span (`Induced.hatVec_induction`), and the depth of the monomials (`Induced.Dρ_hatVec`).

## Main declarations

* `Induced.coordX`, `Induced.coordX_hatVec`, `Induced.coordX_eigen`,
  `Induced.linearCombination_coordX`.
* `Induced.hatVec_induction`, `Induced.Dρ_hatVec`.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E) {J : Type*} [Finite J] (b : Module.Basis J ℂ E)

variable (hF : D₀.Free)

/-- The coordinates of the vectors of the span in the monomials on the bottom. -/
def coordX : M →ₗ[ℂ] (J × Idx₂ N →₀ ℂ) :=
  ((Finsupp.linearCombination ℂ (I.hatVec b)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (I.hatVec_li b hF))).choose

omit [Finite J] in
theorem coordX_hatVec (p : J × Idx₂ N) : I.coordX b hF (I.hatVec b p) = Finsupp.single p 1 := by
  have h := LinearMap.congr_fun ((Finsupp.linearCombination ℂ
    (I.hatVec b)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (I.hatVec_li b hF))).choose_spec (Finsupp.single p 1)
  rwa [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at h

/-- Induction on the vectors of the span, for a basis of the bottom. -/
theorem hatVec_induction {C : M → Prop} (h0 : C 0) (hadd : ∀ a c, C a → C c → C (a + c))
    (hv : ∀ p, C (I.hatVec b p)) (hsmul : ∀ (r : ℂ) a, C a → C (r • a)) {y : M}
    (hy : y ∈ I.hatX) : C y := by
  rw [← I.inert_hatVec b] at hy
  refine Submodule.span_induction (p := fun y _ => C y) ?_ h0 (fun a c _ _ ha hc => hadd a c ha hc)
    (fun r a _ ha => hsmul r a ha) hy
  rintro _ ⟨p, rfl⟩
  exact hv p

theorem coordX_eigen {A : End ℂ M} {c : J × Idx₂ N → ℂ}
    (h : ∀ p, A (I.hatVec b p) = c p • I.hatVec b p) {y : M} (hy : y ∈ I.hatX) (p : J × Idx₂ N) :
    I.coordX b hF (A y) p = c p * I.coordX b hF y p := by
  refine I.hatVec_induction b (C := fun y => I.coordX b hF (A y) p = c p * I.coordX b hF y p)
    ?_ ?_ ?_ ?_ hy
  · simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
  · intro a d ha hd
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, ha, hd, mul_add]
  · intro p'
    rw [h, map_smul, coordX_hatVec, Finsupp.smul_apply, smul_eq_mul]
    by_cases e : p' = p
    · rw [e]
    · rw [Finsupp.single_eq_of_ne' e, mul_zero, mul_zero]
  · intro r a ha
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, ha, smul_eq_mul]
    ring

/-- The expansion of a vector of the span in the monomials on the bottom. -/
theorem linearCombination_coordX {y : M} (hy : y ∈ I.hatX) :
    Finsupp.linearCombination ℂ (I.hatVec b) (I.coordX b hF y) = y := by
  refine I.hatVec_induction b (C := fun y =>
    Finsupp.linearCombination ℂ (I.hatVec b) (I.coordX b hF y) = y) ?_ ?_ ?_ ?_ hy
  · simp only [map_zero]
  · intro a d ha hd
    rw [map_add, map_add, ha, hd]
  · intro p
    rw [coordX_hatVec, Finsupp.linearCombination_single, one_smul]
  · intro r a ha
    rw [map_smul, map_smul, ha]

variable {c₀ : ℂ} {δ : J → ℕ}
  (hb : ∀ j, ∑ t : Fin N, (t.val : ℂ) • I.e t t (b j) = (c₀ + δ j) • b j)

include hb

omit [Finite J] in
theorem Dρ_hatVec (p : J × Idx₂ N) : (D.Dρ - c₀ • 1) (I.hatVec b p) =
    ((δ p.1 + hatDepth p.2.1 p.2.2 : ℕ) : ℂ) • I.hatVec b p := by
  rw [LinearMap.sub_apply, hatVec, I.Dρ_R (hb p.1) (D₀.hatState_mem _ _), Dρ_hatState, map_smul,
    LinearMap.smul_apply, Module.End.one_apply, ← add_smul, ← sub_smul]
  congr 1
  push_cast
  ring

end Data.Induced

end

end VOA.DSSln
