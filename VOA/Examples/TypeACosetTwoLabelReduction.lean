/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnTwoLabels
import VOA.Examples.TypeACosetTwoLabels

/-!
# The coset construction and the reduction give the same modules of `W_N`

Let `N = n + 2`, and let `k` and `ℓ` be levels with `(ℓ + N)(k + N + 1) = k + N`, so that the coset
of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` and the Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` are the same algebra
`W_N` (`exists_cosetEquivDS_of_irrational`).  Let `F` be an irreducible finite-dimensional
representation of `𝔰𝔩_N` with highest weight `λ`, and `μ` a dominant weight with
`∑_i μ_i = ∑_i λ_i + ∑_i w_i`, `ν = −μ ∘ rev`.

**Theorem** (`exists_multiplicity_equiv_weylReduction`).  At every irrational level `k` the
multiplicity space of the weight `μ` in `V^k(F) ⊗ M_w` and the reduction of the Weyl module `V^ℓ(F)`
with the character shifted by `ν` are isomorphic modules: there is a linear isomorphism that takes
the action of a state of the coset to the action of the state of `W_N` with the same polynomial in
the bosons.

Both are the module `T_{ν,ν'}` with two labels, `ν' = −λ ∘ rev` (`Examples.TypeACosetTwoLabels`,
`Examples.DSSlnTwoLabels`).

## Main declarations

* `DSSln.exists_equiv_of_twoLabel`.
* `DSSln.alpha_eq_cosetAlpha`, `reductionLevel_irrational` — the parameters of the constructions.
* `DSSln.existsUnique_reduction_state` — the states of the coset as states of `W_N`.
* **`DSSln.exists_multiplicity_equiv_weylReduction`**.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura TypeAWeyl WeakModule TraceFactor
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : ℕ}

/-- Two modules that are isomorphic to the module `T_{ν,ν'}`, at parameters `α` and `α'` that are
equal, are isomorphic. -/
theorem exists_equiv_of_twoLabel {α α' : ℂ} (h : α' = α) (hα : α + 1 ≠ 0) (hα' : α' + 1 ≠ 0)
    {ν ν' : Fin (n + 2) → ℤ} {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] (e₁ : X ≃ₗ[ℂ] (twoLabelSub α hα n ν ν').carrier)
    (e₂ : Y ≃ₗ[ℂ] (twoLabelSub α' hα' n ν ν').carrier) :
    ∃ e : X ≃ₗ[ℂ] Y, ∀ (f : X → X) (g : Y → Y) (P : FockN (n + 2)) (m : ℤ),
      (∀ x, ((e₁ (f x) : (twoLabelSub α hα n ν ν').carrier) : FockN (n + 2)) =
        mode ((fock α hα (twoLabelMomentum α ν ν')).YM P) m (e₁ x).1) →
      (∀ y, ((e₂ (g y) : (twoLabelSub α' hα' n ν ν').carrier) : FockN (n + 2)) =
        mode ((fock α' hα' (twoLabelMomentum α' ν ν')).YM P) m (e₂ y).1) →
      ∀ x, e (f x) = g (e x) := by
  subst h
  refine ⟨e₁.trans e₂.symm, fun f g P m hf hg x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [hf, hg, LinearEquiv.apply_symm_apply]

variable (k : TraceLevel n) (w : Fin (n + 2) → ℤ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)
  (h : (ℓ + ((n + 2 : ℕ) : ℂ)) * (k.val + ((n + 2 : ℕ) : ℂ) + 1) = k.val + ((n + 2 : ℕ) : ℂ))

include h in
/-- The parameters of the two constructions agree. -/
theorem alpha_eq_cosetAlpha : ℓ + ((n + 2 : ℕ) : ℂ) - 1 = cosetAlpha k := by
  have h1 := traceLevel_shift_one k
  refine mul_right_cancel₀ h1 ?_
  rw [cosetAlpha, neg_mul, inv_mul_cancel₀ h1]
  linear_combination h

include h in
/-- The level `ℓ` of the reduction is irrational if the level `k` of the coset construction is. -/
theorem reductionLevel_irrational (hk : ∀ q : ℚ, k.val ≠ q) (q : ℚ) : ℓ ≠ q := fun hq =>
  cosetAlpha_irrational hk (q + (n + 2 : ℕ)) (by
    rw [← alpha_eq_cosetAlpha k ℓ h, hq]
    push_cast
    ring)

include h in
/-- **The states of the coset as states of `W_N` at the level of the reduction**: for every state
`a` of the coset there is exactly one state of `W_N` at `α = ℓ + N − 1` with the same polynomial in
the bosons. -/
theorem existsUnique_reduction_state (hk : ∀ q : ℚ, k.val ≠ q)
    (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) :
    ∃! u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n, wPoly _ _ n u = cosetW k a :=
  existsUnique_wPoly
    ((wSubmodule_congr (alpha_eq_cosetAlpha k ℓ h) (cosetAlpha_ne k) (alpha_ne n ℓ hℓ) (n + 2)).le
      (cosetW_mem_wSubmodule k (level_parameter hk) a))

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} (hE : (repAction σ).Irreducible)
  {lam μ : Fin (n + 2) → ℤ} {φ : F} (hφ : IsHighestVector σ lam φ)

include hφ in
/-- The multiplicity space in terms of the polynomials in the bosons. -/
theorem exists_cosetWeylEquiv_coe (hk : ∀ q : ℚ, k.val ≠ q)
    (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    ∃ Ξ : CosetWeylMult k w σ μ ≃ₗ[ℂ] (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n (dualWeight μ)
      (dualWeight lam)).carrier, ∀ (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants)
        (m : ℤ) (u : CosetWeylMult k w σ μ),
          ((Ξ (mode ((cosetWeylMultModule k w μ hE).YM a) m u) : (twoLabelSub (cosetAlpha k)
            (cosetAlpha_ne k) n (dualWeight μ) (dualWeight lam)).carrier) : FockN (n + 2)) =
              mode ((fock (cosetAlpha k) (cosetAlpha_ne k) (twoLabelMomentum (cosetAlpha k)
                (dualWeight μ) (dualWeight lam))).YM (cosetW k a)) m (Ξ u).1 :=
  (nonempty_cosetWeylEquiv k w hE hk hφ hμ hdom).elim fun Ξ => ⟨Ξ.toLinearEquiv, fun a m u =>
    (congrArg Subtype.val ((Ξ.map_mode a m u).trans
      (cosetTwoLabel_mode hk (dualWeight μ) (dualWeight lam) a m _))).trans
        (Submodule'.toWeakModule_mode (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n (dualWeight μ)
          (dualWeight lam)) _ m (Ξ.toLinearEquiv u))⟩

include h hφ in
/-- **The coset construction and the Drinfeld–Sokolov construction with two labels agree.**  Let `F`
be an irreducible finite-dimensional representation of `𝔰𝔩_N` with highest weight `λ`, let `μ` be a
dominant weight and `w` a weight with `∑_i μ_i = ∑_i λ_i + ∑_i w_i`, let the level `k` be
irrational, and let `(ℓ + N)(k + N + 1) = k + N`.  Then the multiplicity space of `μ` in
`V^k(F) ⊗ M_w` is isomorphic to the reduction of the Weyl module `V^ℓ(F)` with the character shifted
by `ν = −μ ∘ rev`: the action of a state of the coset corresponds to the action of the state of
`W_N` with the same polynomial in the bosons. -/
theorem exists_multiplicity_equiv_weylReduction (hk : ∀ q : ℚ, k.val ≠ q)
    (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    ∃ e : CosetWeylMult k w σ μ ≃ₗ[ℂ] WeylReduction n ℓ hℓ hE (dualWeight μ),
      ∀ (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants)
        (u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n), wPoly _ _ n u = cosetW k a →
        ∀ m x, e (mode ((cosetWeylMultModule k w μ hE).YM a) m x) =
          mode ((weylReductionModule n ℓ hℓ hE (dualWeight_dominant hdom)).YM u) m (e x) :=
  (exists_cosetWeylEquiv_coe k w hE hφ hk hμ hdom).elim fun Ξ₁ h₁ =>
    (exists_weylReductionEquiv_coe n ℓ hℓ hE hφ (reductionLevel_irrational k ℓ h hk)
      (dualWeight_dominant hdom)).elim fun Ξ₂ h₂ =>
        (exists_equiv_of_twoLabel (alpha_eq_cosetAlpha k ℓ h) (cosetAlpha_ne k) (alpha_ne n ℓ hℓ)
          Ξ₁ Ξ₂).elim fun e he => ⟨e, fun a u hu m x =>
            he (fun x => mode ((cosetWeylMultModule k w μ hE).YM a) m x)
              (fun y => mode ((weylReductionModule n ℓ hℓ hE
                (dualWeight_dominant hdom)).YM u) m y)
              (cosetW k a) m (h₁ a m) (fun y => hu ▸ h₂.2 u m y) x⟩

end

end VOA.DSSln
