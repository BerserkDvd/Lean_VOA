/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNJointKernel

/-!
# The reductions of the Weyl modules with two labels and the free fields

Let `N = n + 2`, let `F` be an irreducible finite-dimensional representation of `𝔰𝔩_N` with the
highest weight `μ`, `ν' = −μ ∘ rev`, and let `ν` be a dominant weight.  Let `T_{ν,ν'}` be the module
of `W_N` that the vector `1` generates in the Fock module of momentum `κν − ν'`,
`κ = α + 1 = ℓ + N`.

**Theorem** (`weylReductionModule_twoLabel`).  At every irrational level `ℓ` the Drinfeld–Sokolov
reduction of the Weyl module `V^ℓ(F)` with the character shifted by `ν`, which is a module of `W_N`
at every level `ℓ ≠ −N` (`weylReductionModule`), is irreducible and isomorphic to `T_{ν,ν'}`; the
class of the highest weight vector of `F` goes to the vector `1`.

**Theorem** (`weylReductionModule_dual`).  For `ν = 0`, the principal reduction, this is the
degenerate module `T^∨_{ν'}` of the second family (`Examples.MiuraDuality`), the joint kernel of the
dual screening operators.

**Theorem** (`exists_miura_weylReduction`).  At every irrational level the Miura map is an
isomorphism of the space of the closed vectors of ghost number zero in the hatted span of the
complex, which represent the classes of the reduction, with `T_{ν,ν'}`.

## The proof

The dimensions of the reduction are known at every level (`Examples.DSSlnInducedVanishing`), and at
an irrational level they are those of `T_{ν,ν'}` (`Miura.finrank_twoLabelSub`, which is proved with
the coset construction).  The module `T_{ν,ν'}` is irreducible (`Examples.WNFundamental`).  This is
enough for the first two theorems (`weylReductionModule_of`).  For the third one, the Miura map is
injective on the closed vectors of ghost number zero in the hatted span
(`Examples.DSSlnInducedInjective`), and the image contains `T_{ν,ν'}`.

## Main declarations

* `Data.Induced.Weights.finrank_image`, `Data.Induced.Weights.map_eq_of_le`.
* **`exists_miura_weylReduction`**, **`weylReductionModule_twoLabel`**,
  `exists_weylReductionEquiv_coe`, **`weylReductionModule_dual`**.

## References
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536, Theorems 2.3 and 4.3.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura WeakModule TypeAWeyl TypeAWeyl.Action
open scoped TensorProduct
open Module (End finrank)
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §1  The dimensions of the Miura image -/

namespace Data.Induced

variable {n : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ (n + 2) ℓ} {D : Data W (n + 2) ℓ} {S₀ : M₀} {E : Type*} [AddCommGroup E]
  [Module ℂ E] {I : D₀.Induced D E} {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {δ ε : J → ℕ}
  {e₀ c₀ c₁ : ℂ} {j₀ : J} {lam : Fin (n + 2) → ℂ} {σ : Fin (n + 2) → ℕ}

/-- **The dimensions of the Miura image** of the reduction of an induced module, if the Miura map is
injective on the closed vectors of ghost number zero in the hatted span: in every degree the number
of pairs of a vector of the basis of the bottom and a monomial in the letters that are not paired by
the shifted character. -/
theorem Weights.finrank_image (H : I.Weights b δ c₀ j₀ lam)
    (HB : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) (hε : ε j₀ = 0) (hF : D₀.Free) (hS : D₀.Stress S₀)
    (hinj : ∀ y ∈ I.hatClosedX σ, I.miuraX hF (b.coord j₀) y = 0 → y = 0) (d : ℕ) :
    finrank ℂ ((I.hatClosedX σ).map (I.miuraX hF (b.coord j₀)) ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) =
        Nat.card {p : J × (KerSlot σ →₀ ℕ) // closedDeg σ ε p = d} := by
  have h1 : (I.hatClosedX σ).map (I.miuraX hF (b.coord j₀)) ⊓ gradingWN (n + 2) d =
      (I.pieceX σ S₀ (e₀ + c₁) d).map (I.miuraX hF (b.coord j₀)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy, rfl⟩, hd⟩
      obtain ⟨B, g, hg, hE, hB, hsum⟩ := Weights.exists_sum_closed HB hF hS hy
      refine ⟨g d, ⟨hg d, End.mem_eigenspace_iff.mpr (hE d)⟩, ?_⟩
      have h2 := component_sum (g := fun k => I.miuraX hF (b.coord j₀) (g k))
        (fun k => H.miuraX_mem_gradingWN HB hε hF hS (hg k).1 (hE k)) (B := B)
        (fun k hk => by rw [hB k hk, map_zero]) d
      rw [← map_sum, hsum, (mem_gradingWN.mp hd).weightedHomogeneousComponent_same] at h2
      exact h2.symm
    · rintro _ ⟨y, ⟨hy, hyE⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, H.miuraX_mem_gradingWN HB hε hF hS hy.1 (End.mem_eigenspace_iff.mp hyE)⟩
  obtain ⟨u, hu, hu', hspan⟩ := HB.exists_closed_basis hF hS
  have h2 : finrank ℂ (I.pieceX σ S₀ (e₀ + c₁) d) =
      Nat.card {p : J × (KerSlot σ →₀ ℕ) // closedDeg σ ε p = d} :=
    (GradedFamilies.finrank_inf_eigenspace hu (fun p => (hu' p).2) (fun p => (hu' p).1) hspan d
      (finite_closedDeg σ ε d)).2
  have h3 : Function.Injective ((I.miuraX hF (b.coord j₀)).domRestrict
    (I.pieceX σ S₀ (e₀ + c₁) d)) := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => Subtype.ext (hinj y y.2.1 hy)
  rw [h1, ← h2, ← LinearMap.finrank_range_of_inj h3, LinearMap.range_domRestrict]

/-- **The Miura image of the reduction of an induced module**, if the Miura map is injective on the
closed vectors: a submodule of the image that is not smaller than the reduction is the image. -/
theorem Weights.map_eq_of_le (H : I.Weights b δ c₀ j₀ lam)
    (HB : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) (hε : ε j₀ = 0) (hF : D₀.Free) (hS : D₀.Stress S₀)
    (hinj : ∀ y ∈ I.hatClosedX σ, I.miuraX hF (b.coord j₀) y = 0 → y = 0) {ν : Fin (n + 2) → ℤ}
    (hn : D₀.LiNilpotent fun t => ν (Fin.rev t))
    (hσ : ∀ r s : Fin (n + 2), s.val = r.val + 1 → (σ r : ℤ) = ν (Fin.rev s) - ν (Fin.rev r))
    (hα : ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0) {P : Fin (n + 2) → ℂ}
    (hp : ∀ t, ∑ a, theta t a * (P a - momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν a) = lam t)
    {T : Submodule ℂ (FockN (n + 2))} (hT : T ≤ (H.imageSub hF hn hσ hα hp).carrier)
    (hdim : ∀ d : ℕ, Nat.card {p : J × (KerSlot σ →₀ ℕ) // closedDeg σ ε p = d} ≤
      finrank ℂ (T ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2)))) :
    (I.hatClosedX σ).map (I.miuraX hF (b.coord j₀)) = T :=
  le_antisymm (le_of_finrank_le hT (H.imageSub_le_iSup hF hn hσ hα hp HB hε hS) fun d =>
    (H.finrank_image HB hε hF hS hinj d).le.trans (hdim d)) hT

end Data.Induced

/-! ## §2  The reductions of the Weyl modules with two labels -/

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F}
  (hE : (repAction σ).Irreducible) {μ : Fin (n + 2) → ℤ} {φ : F} (hφ : IsHighestVector σ μ φ)

section Miura

variable {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e) {J : Type} [Fintype J]
  {b : Module.Basis J ℂ F} {δ : J → ℕ} {η : J → Fin (n + 2) → ℤ} {j₀ : J}

include hE hφ in
/-- The Miura image of the reductions, for a basis of weight vectors of the representation. -/
theorem miura_weylReduction (hirr : ∀ q : ℚ, ℓ ≠ q)
    (H : (weylInduced n ℓ hℓ hz).Weights b δ (weylDepth μ) j₀ (fun t => (μ t : ℂ) - mean μ))
    (HB : ∀ s : Fin (n + 2) → ℕ, (weylInduced n ℓ hℓ hz).WeightBasis b s
      ((affineVOA (slD n) ℓ hℓ).conformalVector ⊗ₜ[ℂ] (ghM n).W.vacuum)
        ((2 * (ℓ + (slD n).h))⁻¹ * z) (weylDepth μ) (weylFlow s μ) δ fun j => flowGap s μ (η j))
    (hj₀ : b j₀ = φ) (hη : η j₀ = μ) (hsum : ∀ j, ∑ t, η j t = ∑ t, μ t)
    (hle : ∀ (a : Fin (n + 2) → ℤ), (∀ i j, i < j → a i ≤ a j) → ∀ j, coval a μ ≤ coval a (η j))
    (hcount : ∀ f : (Fin (n + 2) → ℤ) → ℤ, ∑ j, f (η j) =
      ∑ᶠ w, (finrank ℂ (((repAction σ).shift (mean μ)).space ⊤ w) : ℤ) * f w)
    (hdiag : ∀ j t, (weylInduced n ℓ hℓ hz).e t t (b j) = ((η j t : ℂ) - mean μ) • b j)
    {ν : Fin (n + 2) → ℤ} (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    (∀ y ∈ (weylInduced n ℓ hℓ hz).hatClosedX (charModes ν),
      (weylInduced n ℓ hℓ hz).miuraX (dsData_free n ℓ hℓ) (b.coord j₀) y = 0 → y = 0) ∧
    ((weylInduced n ℓ hℓ hz).hatClosedX (charModes ν)).map
      ((weylInduced n ℓ hℓ hz).miuraX (dsData_free n ℓ hℓ) (b.coord j₀)) =
        (twoLabelSub (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n ν (dualWeight μ)).carrier := by
  have hF := dsData_free n ℓ hℓ
  have hS := dsData_stress n ℓ hℓ
  have hα := alpha_ne n ℓ hℓ
  have hκ : ℓ + ((n + 2 : ℕ) : ℂ) ≠ 0 := by rwa [sub_add_cancel] at hα
  have hhigh : ∀ f : F, (∀ r s, r < s → (weylInduced n ℓ hℓ hz).e r s f = 0) →
      ∃ a : ℂ, f = a • b j₀ := fun f hf => by
    rw [hj₀]
    exact exists_smul_of_weylInduced ℓ hℓ hz hE hφ f hf
  have hinj : ∀ y ∈ (weylInduced n ℓ hℓ hz).hatClosedX (charModes ν),
      (weylInduced n ℓ hℓ hz).miuraX hF (b.coord j₀) y = 0 → y = 0 := fun y hy hy0 =>
    Data.Induced.eq_zero_of_miuraX H hF hS (HB (charModes ν)).energy hdiag hhigh hκ hirr hy hy0
  have hε : (fun j => flowGap (charModes ν) μ (η j)) j₀ = 0 := by
    change flowGap (charModes ν) μ (η j₀) = 0
    rw [hη, flowGap, sub_self, Int.toNat_zero]
  have hp : ∀ t : Fin (n + 2), ∑ a, theta t a *
      (twoLabelMomentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν (dualWeight μ) a -
        momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν a) = (μ t : ℂ) - mean μ := fun t => by
    rw [← sum_theta_dualWeight n μ t]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [twoLabelMomentum]
    ring
  have hn := Data.liNilpotent_rev hS hF ν
  refine ⟨hinj, H.map_eq_of_le (HB (charModes ν)) hε hF hS hinj hn (charModes_eq hν) hα hp
    (Submodule'.generated_le (H.imageSub hF hn (charModes_eq hν) hα hp)
      (H.one_mem_imageSub hF hn (charModes_eq hν) hα hp)) fun d => ?_⟩
  have h3 := finrank_twoLabelSub (hα := hα) (alpha_irrational n hirr) hν
    (dualWeight_dominant hφ.dominant) d
  rw [← card_closedDeg hE hφ hν hsum hle hcount d] at h3
  exact_mod_cast h3.ge

include hφ in
/-- **The Miura image of the reductions of a Weyl module**, at every irrational level.  Let `F` be
an irreducible representation of `𝔰𝔩_N` with the highest weight `μ` and the highest weight vector
`φ`, `ν' = −μ ∘ rev`.  There is a linear form `ε` on `F` with `ε(φ) = 1` such that for every
dominant weight `ν` the Miura map of the form `ε` is an isomorphism of the space of the closed
vectors of ghost number zero in the hatted span, for the character shifted by `ν`, with the module
`T_{ν,ν'}` of `W_N`. -/
theorem exists_miura_weylReduction (hirr : ∀ q : ℚ, ℓ ≠ q) :
    ∃ ε : F →ₗ[ℂ] ℂ, ε φ = 1 ∧ ∀ ν : Fin (n + 2) → ℤ,
      (∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) →
        (∀ y ∈ (weylCx n ℓ hℓ hE).hatClosedX (charModes ν),
          (weylCx n ℓ hℓ hE).miuraX (dsData_free n ℓ hℓ) ε y = 0 → y = 0) ∧
        ((weylCx n ℓ hℓ hE).hatClosedX (charModes ν)).map
          ((weylCx n ℓ hℓ hE).miuraX (dsData_free n ℓ hℓ) ε) =
            (twoLabelSub (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n ν
              (dualWeight μ)).carrier :=
  (exists_weylWeights n ℓ hℓ (exists_repCasimir σ hE).choose_spec hE hφ).elim fun _ h =>
    h.elim fun _ h => h.elim fun b h => h.elim fun _ h => h.elim fun _ h => h.elim fun j₀ h =>
      ⟨b.coord j₀, by
        rw [← h.2.2.1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same],
        fun _ hν => miura_weylReduction n ℓ hℓ hE hφ (exists_repCasimir σ hE).choose_spec hirr h.1
          h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2 hν⟩

end Miura

/-- **The Drinfeld–Sokolov reductions of the Weyl modules with two labels.**  Let `F` be an
irreducible finite-dimensional representation of `𝔰𝔩_N` with the highest weight `μ`, let `ν` be a
dominant weight, and let the level `ℓ` be irrational.  Then the reduction of the Weyl module
`V^ℓ(F)` with the label `ν` is an irreducible module of `W_N`, isomorphic to the free-field module
`T_{ν,ν'}` with two labels, `ν' = −μ ∘ rev`, with the class of the highest weight vector of `F` as
the vector `1`. -/
theorem weylReductionModule_twoLabel (hirr : ∀ q : ℚ, ℓ ≠ q) {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    (weylReductionModule n ℓ hℓ hE hν).IsIrreducible ∧
      ∃ e : (weylReductionModule n ℓ hℓ hE hν).Equiv
          (twoLabelModule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n ν (dualWeight μ)),
        (e.toLinearEquiv (weylVector n ℓ hℓ hE hφ ν)).1 = 1 :=
  have hν' := dualWeight_dominant hφ.dominant
  weylReductionModule_of n ℓ hℓ hE hφ hν rfl _ (one_mem_twoLabelSub _ _ _ _ _)
    (twoLabelModule_irreducible_of_irrational (alpha_irrational n hirr) hν hν')
    fun d => (finrank_twoLabelSub (alpha_irrational n hirr) hν hν' d).ge

/-- The isomorphism of the reduction with `T_{ν,ν'}`, in terms of the polynomials in the bosons. -/
theorem exists_weylReductionEquiv_coe (hirr : ∀ q : ℚ, ℓ ≠ q) {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    ∃ Ξ : WeylReduction n ℓ hℓ hE ν ≃ₗ[ℂ] (twoLabelSub (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ)
      n ν (dualWeight μ)).carrier, (Ξ (weylVector n ℓ hℓ hE hφ ν)).1 = 1 ∧
        ∀ (u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n) (m : ℤ)
          (x : WeylReduction n ℓ hℓ hE ν),
          (Ξ (mode ((weylReductionModule n ℓ hℓ hE hν).YM u) m x)).1 =
            mode ((fock (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (twoLabelMomentum
              (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν (dualWeight μ))).YM (wPoly _ _ n u)) m (Ξ x).1 :=
  (weylReductionModule_twoLabel n ℓ hℓ hE hφ hirr hν).2.elim fun Ξ h1 =>
    ⟨Ξ.toLinearEquiv, h1, fun u m x => (congrArg Subtype.val (Ξ.map_mode u m x)).trans
      (Submodule'.toWeakModule_mode (twoLabelSub (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n ν
        (dualWeight μ)) _ m _)⟩

/-- **The principal Drinfeld–Sokolov reductions of the Weyl modules.**  Let `F` be an irreducible
finite-dimensional representation of `𝔰𝔩_N` with the highest weight `μ`, and let the level `ℓ` be
irrational.  Then the principal reduction of the Weyl module `V^ℓ(F)` is an irreducible module of
`W_N`, isomorphic to the degenerate module `T^∨_{ν'}` of the second family, `ν' = −μ ∘ rev`, at the
parameter `α = ℓ + N − 1`, with the class of the highest weight vector of `F` as the vector
`1`. -/
theorem weylReductionModule_dual (hirr : ∀ q : ℚ, ℓ ≠ q) :
    (weylReductionModule n ℓ hℓ hE (ν := 0) fun _ _ _ => le_rfl).IsIrreducible ∧
      ∃ e : (weylReductionModule n ℓ hℓ hE (ν := 0) fun _ _ _ => le_rfl).Equiv (dualDegenerateSub
          (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n (dualWeight μ)).toWeakModule,
        (e.toLinearEquiv (weylVector n ℓ hℓ hE hφ 0)).1 = 1 := by
  have hα := alpha_ne n ℓ hℓ
  have hκ := alpha_irrational n hirr
  have hν' := dualWeight_dominant hφ.dominant
  refine weylReductionModule_of n ℓ hℓ hE hφ _ (twoLabelMomentum_zero_left _ _).symm _
    (one_mem_dualDegenerate hα hν') (dualDegenerateModule_irreducible_of_irrational hν' hα hκ)
      fun d => ?_
  have h := finrank_twoLabelSub (hα := hα) hκ (ν := 0) (fun _ _ _ => le_rfl) hν' d
  rw [twoLabelSub_eq_dualDegenerate hν' hα hκ] at h
  exact h.ge

end

end VOA.DSSln
