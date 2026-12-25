/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnDuality
import VOA.Examples.DSSlnTwoLabels

/-!
# Feigin–Frenkel duality exchanges the two labels of the Drinfeld–Sokolov reductions

Let `N = n + 2`, let `(ℓ + N)(ℓ' + N) = 1`, and let `F` and `G` be irreducible finite-dimensional
representations of `𝔰𝔩_N` with the highest weights `λ` and `μ`.  The reductions of `V^ℓ(𝔰𝔩_N)` and
`V^{ℓ'}(𝔰𝔩_N)` are isomorphic (`DSSln.exists_dsDualEquiv`).

**Theorem** (`DSSln.exists_weylReduction_duality`).  At an irrational level `ℓ` the reduction of the
Weyl module `V^ℓ(F)` with the character shifted by `−μ ∘ rev` and the reduction of the Weyl module
`V^{ℓ'}(G)` with the character shifted by `−λ ∘ rev` are isomorphic modules, through this duality.

This is Theorem 2.2 of Arakawa and E. Frenkel for `𝔰𝔩_N`.  The proof has the form of their second
proof (section 4.1): both reductions are irreducible modules with given highest weights, and the
scaling of the bosons that gives the duality exchanges the highest weights
(`Miura.scaleN_mem_twoLabel`).  They describe the reductions with resolutions by Wakimoto modules;
here this is `Examples.DSSlnTwoLabels`, which rests on the coset construction and on the bound for
the fundamental modules.

## Main declarations

* `DSSln.exists_equiv_of_dualLabels`, `DSSln.existsUnique_dual_state`.
* **`DSSln.exists_weylReduction_duality`**.

## References
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura WeakModule TypeAWeyl
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : ℕ}

/-- Isomorphisms with the free-field modules `T_{ν,ν'}` at `α` and `T_{ν',ν}` at the dual parameter
give an isomorphism of the two spaces, which takes the action of a polynomial at the dual parameter
to the action of the scaled polynomial. -/
theorem exists_equiv_of_dualLabels {α α' : ℂ} (h : α' = dualParam α) (hα : α + 1 ≠ 0)
    (hα' : α' + 1 ≠ 0) {ν ν' : Fin (n + 2) → ℤ} {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (e₁ : X ≃ₗ[ℂ] (twoLabelSub α hα n ν ν').carrier)
    (e₂ : Y ≃ₗ[ℂ] (twoLabelSub α' hα' n ν' ν).carrier) :
    ∃ e : Y ≃ₗ[ℂ] X,
      (∀ (x : X) (y : Y), (e₁ x).1 = 1 → (e₂ y).1 = 1 → e y = x) ∧
      ∀ (f : X → X) (g : Y → Y) (P' : FockN (n + 2)) (m : ℤ),
        (∀ x, (e₁ (f x)).1 = mode ((fock α hα (twoLabelMomentum α ν ν')).YM
          (scaleN (n + 2) (-(α + 1)⁻¹) P')) m (e₁ x).1) →
        (∀ y, (e₂ (g y)).1 =
          mode ((fock α' hα' (twoLabelMomentum α' ν' ν)).YM P') m (e₂ y).1) →
        ∀ y, e (g y) = f (e y) := by
  subst h
  let S := (scaleEquiv (n + 2) (dualScale_ne hα)).ofSubmodules _ _ (scaleN_mem_twoLabel α hα n ν ν')
  have hS : ∀ z, (S z).1 = scaleN (n + 2) (-(α + 1)⁻¹) z.1 := fun z => rfl
  refine ⟨(e₂.trans S).trans e₁.symm, fun x y hx hy => ?_, fun f g P' m hf hg y => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hS, hy, hx, map_one]
  · simp only [LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hf, hS, hg, LinearEquiv.apply_symm_apply, hS]
    exact dual_fock_twoLabel α hα n ν ν' P' m _

variable (ℓ ℓ' : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) (hℓ' : ℓ' + (slD n).h ≠ 0)
  (h : (ℓ + ((n + 2 : ℕ) : ℂ)) * (ℓ' + ((n + 2 : ℕ) : ℂ)) = 1)

include h in
/-- The level dual to an irrational level is irrational. -/
theorem dualLevel_irrational (hirr : ∀ q : ℚ, ℓ ≠ q) (q : ℚ) : ℓ' ≠ q := fun hq =>
  dualParam_irrational (alpha_irrational n hirr) (q + (n + 2 : ℕ)) (by
    rw [← dualParam_of_levels h, hq]
    push_cast
    ring)

include h in
/-- **The duality on the states**: for every state `u'` of `W_N` at the level `ℓ'` there is exactly
one state of `W_N` at the level `ℓ` whose polynomial is that of `u'`, with the bosons scaled by
`−1/(ℓ + N)`. -/
theorem existsUnique_dual_state (u' : WState (ℓ' + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ' hℓ') n) :
    ∃! u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n,
      wPoly _ _ n u = scaleN (n + 2) (-(ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹) (wPoly _ _ n u') := by
  have key : ∀ (α' : ℂ) (hα' : α' + 1 ≠ 0), α' = dualParam (ℓ + ((n + 2 : ℕ) : ℂ) - 1) →
      ∀ P ∈ wSubmodule α' hα' (n + 2), scaleN (n + 2) (-(ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹) P ∈
        wSubmodule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) := by
    rintro _ hα' rfl P hP
    rw [← map_dual_wSubmodule (alpha_ne n ℓ hℓ)]
    exact ⟨P, hP, rfl⟩
  exact existsUnique_wPoly (key _ _ (dualParam_of_levels h) _ (coe_mem_wSubmodule _ _ n u'))

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} (hF : (repAction σ).Irreducible)
  {lam : Fin (n + 2) → ℤ} {φ : F} (hφ : IsHighestVector σ lam φ)
  {G : Type*} [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
  {τ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ G} (hG : (repAction τ).Irreducible)
  {μ : Fin (n + 2) → ℤ} {γ : G} (hγ : IsHighestVector τ μ γ)

include h in
/-- **Feigin–Frenkel duality exchanges the two labels of the reductions.**  Let `F` and `G` be
irreducible finite-dimensional representations of `𝔰𝔩_N` with the highest weights `λ` and `μ`, let
`(ℓ + N)(ℓ' + N) = 1`, and let `ℓ` be irrational.  The reduction of the Weyl module `V^{ℓ'}(G)` with
the character shifted by `−λ ∘ rev` is isomorphic to the reduction of the Weyl module `V^ℓ(F)` with
the character shifted by `−μ ∘ rev`: the classes of the highest weight vectors correspond, and the
action of a state `u'` of `W_N` at the level `ℓ'` corresponds to the action of its image `u` under
the duality, the scaling of the bosons by `−1/(ℓ + N)` (`existsUnique_dual_state`). -/
theorem exists_weylReduction_duality (hirr : ∀ q : ℚ, ℓ ≠ q) :
    ∃ e : WeylReduction n ℓ' hℓ' hG (dualWeight lam) ≃ₗ[ℂ] WeylReduction n ℓ hℓ hF (dualWeight μ),
      e (weylVector n ℓ' hℓ' hG hγ (dualWeight lam)) = weylVector n ℓ hℓ hF hφ (dualWeight μ) ∧
      ∀ (u' : WState (ℓ' + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ' hℓ') n)
        (u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n),
        wPoly _ _ n u =
            scaleN (n + 2) (-(ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹) (wPoly _ _ n u') →
        ∀ m y, e (mode ((weylReductionModule n ℓ' hℓ' hG
            (dualWeight_dominant hφ.dominant)).YM u') m y) =
          mode ((weylReductionModule n ℓ hℓ hF (dualWeight_dominant hγ.dominant)).YM u) m (e y) :=
  (exists_weylReductionEquiv_coe n ℓ hℓ hF hφ hirr
    (dualWeight_dominant hγ.dominant)).elim fun e₁ h₁ =>
  (exists_weylReductionEquiv_coe n ℓ' hℓ' hG hγ (dualLevel_irrational ℓ ℓ' h hirr)
    (dualWeight_dominant hφ.dominant)).elim fun e₂ h₂ =>
  (exists_equiv_of_dualLabels (dualParam_of_levels h) (alpha_ne n ℓ hℓ) (alpha_ne n ℓ' hℓ')
    e₁ e₂).elim fun e he => ⟨e, he.1 _ _ h₁.1 h₂.1, fun u' u hu m y =>
      he.2 (fun x => mode ((weylReductionModule n ℓ hℓ hF
          (dualWeight_dominant hγ.dominant)).YM u) m x)
        (fun x => mode ((weylReductionModule n ℓ' hℓ' hG
          (dualWeight_dominant hφ.dominant)).YM u') m x) _ m
        (fun x => hu ▸ h₁.2 u m x) (fun y => h₂.2 u' m y) y⟩

end

end VOA.DSSln
