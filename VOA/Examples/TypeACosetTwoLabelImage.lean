/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetTwoLabelDimension

/-!
# The multiplicity spaces of `V^k(F) ⊗ M` as modules of `W_N` with two labels

Let `F` be an irreducible finite-dimensional representation of `𝔰𝔩_N` with the highest weight `λ`,
`M_w` a spectral flow of a level-one algebra `W`, and `μ` a dominant weight with
`∑_i μ_i = ∑_i λ_i + ∑_i w_i`.  Let the level `k` be irrational, and let the coset of
`V^k(𝔰𝔩_N) ⊗ W` be `W_N` at the parameter `α = −1/(k + N + 1)` (`CosetIsW`).

**Theorem** (`exists_weylPhiEquiv`).  The multiplicity space of the weight `μ` in `V^k(F) ⊗ M_w` is
the module `T_{ν,ν'}` of `W_N`, the submodule of the Fock module of momentum `(α + 1) ν − ν'` that
the vector `1` generates, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`; the isomorphism intertwines the coset
with `W_N`.

The isomorphism takes a vector to its polynomial (`weylPhi`).  The polynomials contain `T_{ν,ν'}`
(`Examples.TypeACosetTwoLabelPieces`), and the graded dimensions of the two spaces are given by the
same character (`Miura.finrank_twoLabelSub`), so they are equal.

## Main declarations

* **`range_weylPhi`**, `weylPhiEquiv`, `weylPhiEquiv_cosetAct`, **`exists_weylPhiEquiv`**.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl TypeAWeyl.Action WeakModule
open scoped TensorProduct
open Module (End finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ) (hk : k + (slD n).h ≠ 0)
  {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)

section Image

variable {J : Type*} [Finite J] {b : Module.Basis J ℂ F} {δ : J → ℕ} {c₀ : ℂ} {j₀ : J}
  {lam μ : Fin (n + 2) → ℤ}
  (H : (weylInduced n k hk hz).Weights b δ c₀ j₀ fun t => (lam t : ℂ) - mean lam)
  (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0) {v : V} (hv : Extremal W B (μ - lam - w) v)
  (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) {α : ℂ} {hα : α + 1 ≠ 0} (hW : CosetIsW C k hk α hα)
  {φ : F} (hE : (repAction σ).Irreducible) (hφ : IsHighestVector σ lam φ)
  (hirr : ∀ q : ℚ, k ≠ q) (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r)
  {η : J → Fin (n + 2) → ℤ} {c : ℂ}
  (hη : ∀ j t, (weylInduced n k hk hz).e t t (b j) = ((η j t : ℂ) - c) • b j)
  (hhigh : ∀ f : F, (∀ r s, r < s → (weylInduced n k hk hz).e r s f = 0) → ∃ a : ℂ, f = a • b j₀)

include hW hE hφ hirr hdom hη hhigh in
/-- **The polynomials of the multiplicity space of the weight `μ`** form the module `T_{ν,ν'}` of
`W_N` with the two labels `ν = −μ ∘ rev` and `ν' = −λ ∘ rev`. -/
theorem range_weylPhi : LinearMap.range (weylPhi C hi w k hk hz H hk1 hv hμ) =
    (twoLabelSub α hα n (dualWeight μ) (dualWeight lam)).carrier := by
  obtain ⟨D₀, hD₀⟩ := exists_extremalDegree w hμ
  exact GradedCount.range_eq_of_degree (iSup_multPiece C hi w k hk hz (μ := μ) hE hφ)
    (gradingWN_iSup_eq_top (n + 2)) (cosetL0_multPiece C hi w k hk hz hk1 hW.vector_mem)
    (fock_degree α hα _) (weylPhi_cosetL0 C hi w k hk hz H hk1 hv hμ hW)
    (weylPhi_injective' C hi w k hk hz H hk1 hv hμ hE hφ hirr hη hhigh)
    (multPiece_eq_bot C hi w k hk hz hμ hE hφ hirr hdom hD₀)
    (multPiece_ne_bot C hi w k hk hz hμ hE hφ hirr hdom hD₀)
    (multPiece_finite C hi w k hk hz hE hφ)
    (twoLabelSub_le_range C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh)
    (one_mem_twoLabelSub α hα n (dualWeight μ) (dualWeight lam)) (vacuumN_mem_gradingWN (n + 2))
    one_ne_zero fun d => le_of_eq (Nat.cast_injective (R := ℤ)
      ((finrank_multPiece_add C hi w k hk hz hμ hE hφ hirr hdom hD₀ d).trans
        (finrank_twoLabelSub (hW.irrational hirr) (dualWeight_dominant hdom)
          (dualWeight_dominant hφ.dominant) d).symm))

/-- **The multiplicity space of the weight `μ` in `V^k(F) ⊗ M_w`** is the module `T_{ν,ν'}` of `W_N`
with the labels `ν = −μ ∘ rev` and `ν' = −λ ∘ rev`: the linear isomorphism that takes a vector to
its polynomial. -/
def weylPhiEquiv : weylMultiplicity C hi w k σ μ ≃ₗ[ℂ]
    (twoLabelSub α hα n (dualWeight μ) (dualWeight lam)).carrier :=
  (LinearEquiv.ofInjective (weylPhi C hi w k hk hz H hk1 hv hμ)
    (weylPhi_injective' C hi w k hk hz H hk1 hv hμ hE hφ hirr hη hhigh)).trans
      (LinearEquiv.ofEq _ _ (range_weylPhi C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh))

theorem coe_weylPhiEquiv (u : weylMultiplicity C hi w k σ μ) :
    (weylPhiEquiv C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh u : FockN (n + 2)) =
      weylPhi C hi w k hk hz H hk1 hv hμ u := rfl

/-- **The isomorphism intertwines the coset with `W_N`**: if the Miura image of the vector `a` of
the coset is the state `x` of `W_N`, then the isomorphism takes `a₍ₘ₎u` to `x₍ₘ₎` applied to the
image of `u`. -/
theorem weylPhiEquiv_cosetAct {a : Vacuum (slD n) k ⊗[ℂ] V}
    (ha : a ∈ ((baseFactor C).diag k).invariants) (x : WState α hα n)
    (hx : relOp (k + ((n + 2 : ℕ) : ℂ)) B (wPoly α hα n x) (1 ⊗ₜ[ℂ] W.vacuum) =
      (baseFactor C).miura k hk (SecondFactor.emb V k a)) (m : ℤ)
    (u : weylMultiplicity C hi w k σ μ) :
    weylPhiEquiv C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh
        ⟨weylCosetAct C hi w k hk hz a m u.1, weylCosetAct_mem C hi w k hk hz ha m u.2⟩ =
      mode ((twoLabelModule α hα n (dualWeight μ) (dualWeight lam)).YM x) m
        (weylPhiEquiv C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh u) :=
  Subtype.ext ((weylPhi_mode C hi w k hk hz H hk1 hv hμ hW ha hx m u).trans
    (Submodule'.toWeakModule_mode (twoLabelSub α hα n (dualWeight μ) (dualWeight lam)) x m
      (weylPhiEquiv C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh u)).symm)

end Image

/-- **The multiplicity spaces with two labels.**  Let `F` be an irreducible representation of
highest weight `λ`, and `μ` a dominant weight with `∑_i μ_i = ∑_i λ_i + ∑_i w_i`.  At an irrational
level at which the coset is `W_N` at the parameter `α`, the multiplicity space of the weight `μ` in
`V^k(F) ⊗ M_w` is isomorphic to the module `T_{ν,ν'}` of `W_N`, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`, and
the isomorphism intertwines the coset with `W_N`. -/
theorem exists_weylPhiEquiv {lam μ : Fin (n + 2) → ℤ} {φ : F} (hE : (repAction σ).Irreducible)
    (hφ : IsHighestVector σ lam φ) (hirr : ∀ q : ℚ, k ≠ q)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    {α : ℂ} {hα : α + 1 ≠ 0} (hW : CosetIsW C k hk α hα) :
    ∃ Ξ : weylMultiplicity C hi w k σ μ ≃ₗ[ℂ]
      (twoLabelSub α hα n (dualWeight μ) (dualWeight lam)).carrier,
      ∀ (a : Vacuum (slD n) k ⊗[ℂ] V) (ha : a ∈ ((baseFactor C).diag k).invariants)
        (x : WState α hα n), relOp (k + ((n + 2 : ℕ) : ℂ)) B (wPoly α hα n x) (1 ⊗ₜ[ℂ] W.vacuum) =
          (baseFactor C).miura k hk (SecondFactor.emb V k a) →
        ∀ (m : ℤ) (u : weylMultiplicity C hi w k σ μ),
          Ξ ⟨weylCosetAct C hi w k hk hz a m u.1, weylCosetAct_mem C hi w k hk hz ha m u.2⟩ =
            mode ((twoLabelModule α hα n (dualWeight μ) (dualWeight lam)).YM x) m (Ξ u) :=
  (exists_extremal C (μ - lam - w) (sum_sub_sub_eq_zero hμ)).elim fun _ hv =>
    weylWeights_elim k hk hz hE hφ fun _ _ _ _ _ _ H hη hhigh =>
      ⟨weylPhiEquiv C hi w k hk hz H (level_one_ne k hirr) hv hμ hW hE hφ hirr hdom hη hhigh,
        fun _ ha x hx m u => weylPhiEquiv_cosetAct C hi w k hk hz H (level_one_ne k hirr) hv hμ hW
          hE hφ hirr hdom hη hhigh ha x hx m u⟩

end

end VOA.DSSln
