/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetIrrational
import VOA.Examples.TypeACosetWeylCount
import VOA.Examples.WNFundamental

/-!
# The multiplicity spaces of `V^k(F) ⊗ M` and `W_N`

Let `F` be an irreducible finite-dimensional representation of `𝔰𝔩_N` with the highest weight `λ`,
`M_w` a spectral flow of a level-one algebra `W`, and `μ` a dominant weight with
`∑_i μ_i = ∑_i λ_i + ∑_i w_i`.  Let the coset of `V^k(𝔰𝔩_N) ⊗ W` be `W_N` at the parameter
`α = −1/(k + N + 1)` (`CosetIsW`), and let `k` be irrational.

The map `weylPhi` of `Examples.TypeACosetWeylPolynomial` takes the multiplicity space of the weight
`μ` in `V^k(F) ⊗ M_w` to polynomials without the sum of the bosons, and intertwines the coset with
`W_N` on the Fock module of momentum `(α + 1) ν − ν'`, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`.

* It is injective (`weylPhi_injective'`), and its range is a submodule (`weylPhiSub`).
* The multiplicity space is graded; its pieces have the dimensions of the character with two labels
  (`finrank_multPiece`), and the lowest one is spanned by one vector (`finrank_multPiece_lowest`).
* The range contains the vector `1`, which is the image of a vector of the lowest degree
  (`exists_weylPhi_one`), and the module `T_{ν,ν'}` that this vector generates
  (`twoLabelSub_le_range`).

## Main declarations

* `weylPhiSub`, `cosetL0`, `weylPhi_cosetL0`, `multPiece`, `finrank_multPiece`,
  `finrank_multPiece_lowest`, `weylPhi_injective'`.
* **`exists_weylPhi_one`**, **`twoLabelSub_le_range`**.
* `weylWeights_elim`.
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

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-! ## §1  The polynomials of the highest weight vectors -/

section Image

variable {J : Type*} [Finite J] {b : Module.Basis J ℂ F} {δ : J → ℕ} {c₀ : ℂ} {j₀ : J}
  {lam μ : Fin (n + 2) → ℤ}
  (H : (weylInduced n k hk hz).Weights b δ c₀ j₀ fun t => (lam t : ℂ) - mean lam)
  (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0) {v : V} (hv : Extremal W B (μ - lam - w) v)
  (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) {α : ℂ} {hα : α + 1 ≠ 0} (hW : CosetIsW C k hk α hα)

include hW in
/-- **The polynomials of the products with the vectors of the coset**: if the Miura image of the
vector `a` of the coset is the state `x` of `W_N`, then the polynomial of `a₍ₘ₎u` is `x₍ₘ₎` applied
to that of `u`. -/
theorem weylPhi_mode {a : Vacuum (slD n) k ⊗[ℂ] V} (ha : a ∈ ((baseFactor C).diag k).invariants)
    {x : WState α hα n} (hx : relOp (k + ((n + 2 : ℕ) : ℂ)) B (wPoly α hα n x) (1 ⊗ₜ[ℂ] W.vacuum) =
      (baseFactor C).miura k hk (SecondFactor.emb V k a)) (m : ℤ)
    (u : weylMultiplicity C hi w k σ μ) :
    weylPhi C hi w k hk hz H hk1 hv hμ
        ⟨weylCosetAct C hi w k hk hz a m u.1, weylCosetAct_mem C hi w k hk hz ha m u.2⟩ =
      mode ((wFock α hα n (twoLabelMomentum α (dualWeight μ) (dualWeight lam))).YM x) m
        (weylPhi C hi w k hk hz H hk1 hv hμ u) :=
  weylPhi_cosetAct C hi w k hk hz H hk1 hv hμ α hα hW.level ha (wPoly_mem x)
    (hW.centred (wPoly_mem x)) hx m u

/-- **The polynomials of the vectors of a multiplicity space form a module of `W_N`**, a submodule
of the Fock module of momentum `(α + 1) ν − ν'`. -/
def weylPhiSub :
    Submodule' (wFock α hα n (twoLabelMomentum α (dualWeight μ) (dualWeight lam))) where
  carrier := LinearMap.range (weylPhi C hi w k hk hz H hk1 hv hμ)
  act_mem u m x hx := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨a, ha⟩ := hW.onto _ (wPoly_mem u)
    exact ⟨_, weylPhi_mode C hi w k hk hz H hk1 hv hμ hW a.2 ha m y⟩

/-- The conformal vector of the coset, on a multiplicity space. -/
def cosetL0 (hω : cosetVector C k hk ∈ ((baseFactor C).diag k).invariants) (μ : Fin (n + 2) → ℤ) :
    End ℂ (weylMultiplicity C hi w k σ μ) :=
  (weylCosetAct C hi w k hk hz (cosetVector C k hk) 1).restrict
    fun _ hu => weylCosetAct_mem C hi w k hk hz hω 1 hu

/-- The conformal vector of the coset acts on the polynomials as that of `W_N`: it is the degree
plus the conformal weight. -/
theorem weylPhi_cosetL0 (u : weylMultiplicity C hi w k σ μ) :
    weylPhi C hi w k hk hz H hk1 hv hμ (cosetL0 C hi w k hk hz hW.vector_mem μ u) =
      ((ambient α hα (n + 2)).L 0 + confWeight α
        (twoLabelMomentum α (dualWeight μ) (dualWeight lam)) • (1 : End ℂ (FockN (n + 2))))
          (weylPhi C hi w k hk hz H hk1 hv hμ u) := by
  have h1 := weylPhi_cosetAct C hi w k hk hz H hk1 hv hμ α hα hW.level hW.vector_mem
    (coe_mem_wSubmodule α hα n _) (hW.centred (coe_mem_wSubmodule α hα n _)) hW.vector 1 u
  exact h1.trans (conformal_mode_eq (hα := hα) _
    (mem_centred.mp (weylPhi_mem_centred C hi w k hk hz H hk1 hv hμ u)))

/-- The degree operator of the Fock module, with the conformal weight. -/
theorem fock_degree (α : ℂ) (hα : α + 1 ≠ 0) (c : ℂ) (d : ℕ) (y : FockN (n + 2))
    (hy : y ∈ gradingWN (n + 2) d) :
    ((ambient α hα (n + 2)).L 0 + c • (1 : End ℂ (FockN (n + 2)))) y = ((d : ℂ) + c) • y := by
  have h1 := (ambient α hα (n + 2)).L_zero_grading _ (mem_gradingZN_of_gradingWN hy)
  rw [LinearMap.add_apply, h1, LinearMap.smul_apply, Module.End.one_apply, add_smul,
    Int.cast_natCast]

/-! ### The pieces of the multiplicity space -/

/-- The vectors of a given degree in a multiplicity space. -/
def multPiece (μ : Fin (n + 2) → ℤ) (d : ℕ) : Submodule ℂ (weylMultiplicity C hi w k σ μ) :=
  (weylFlowPiece C hi w k hk hz d).comap (weylMultiplicity C hi w k σ μ).subtype

variable {φ : F} (hE : (repAction σ).Irreducible) (hφ : IsHighestVector σ lam φ)
  (hirr : ∀ q : ℚ, k ≠ q) (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r)

include hE hφ in
theorem iSup_multPiece : ⨆ d, multPiece C hi w k hk hz μ d = ⊤ :=
  GradedCount.iSup_comap_subtype
    (weylMultiplicity_le_iSup C hi w k hk hz (rep_integral hE hφ))

include hE hφ in
theorem multPiece_finite (d : ℕ) : FiniteDimensional ℂ (multPiece C hi w k hk hz μ d) := by
  have := (flowWeylDiag_grading C hi w k hk hz (rep_integral hE hφ)).finite d
  exact Module.Finite.of_injective ((weylMultiplicity C hi w k σ μ).subtype.restrict
    (p := multPiece C hi w k hk hz μ d) (q := weylFlowPiece C hi w k hk hz d) fun _ hu => hu)
    fun a b h => by
      have h1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h1)

include hk1 in
theorem cosetL0_multPiece (hω : cosetVector C k hk ∈ ((baseFactor C).diag k).invariants) (d : ℕ)
    (u : weylMultiplicity C hi w k σ μ) (hu : u ∈ multPiece C hi w k hk hz μ d) :
    cosetL0 C hi w k hk hz hω μ u = ((d : ℂ) + cosetShift k z w μ) • u :=
  Subtype.ext (weylCosetAct_cosetVector C hi w k hk hz hk1 u.2 hu)

omit [Finite J] [FiniteDimensional ℂ F] in
include hμ in
theorem exists_extremalDegree : ∃ D₀ : ℕ, extremalDegree w (μ - lam) = D₀ := by
  have hsum : ∑ i, (μ - lam) i = ∑ i, w i := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hμ]
    ring
  refine Int.eq_ofNat_of_zero_le ?_
  have h1 := two_mul_extremalDegree hsum
  have h2 : 0 ≤ ∑ i, ((μ - lam) i * (μ - lam) i + w i * w i) := Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  omega

section Count

variable {D₀ : ℕ} (hD₀ : extremalDegree w (μ - lam) = D₀)

include hE hφ hirr hdom hμ hD₀

/-- **The dimensions of the pieces** of a multiplicity space are the coefficients of the character
with two labels. -/
theorem finrank_multPiece (d : ℕ) : (finrank ℂ (multPiece C hi w k hk hz μ d) : ℤ) =
    twoLabelCount (labelWeight (dualWeight μ)) (labelWeight (dualWeight lam)) (d - D₀) := by
  rw [← hD₀, ← finrank_weylMultiplicity C hi w k hk hz hE hφ hirr hdom hμ d]
  exact congrArg Nat.cast (GradedCount.finrank_comap_subtype _ _)

theorem finrank_multPiece_add (d : ℕ) :
    (finrank ℂ (multPiece C hi w k hk hz μ (D₀ + d)) : ℤ) =
      twoLabelCount (labelWeight (dualWeight μ)) (labelWeight (dualWeight lam)) d :=
  (finrank_multPiece C hi w k hk hz hμ hE hφ hirr hdom hD₀ (D₀ + d)).trans
    (congrArg (twoLabelCount _ _) (by push_cast; ring))

/-- **The lowest piece** of a multiplicity space is one-dimensional. -/
theorem finrank_multPiece_lowest : finrank ℂ (multPiece C hi w k hk hz μ D₀) = 1 := by
  have h := finrank_multPiece_add C hi w k hk hz hμ hE hφ hirr hdom hD₀ 0
  rw [Nat.cast_zero, twoLabelCount_zero (labelWeight_strictMono (dualWeight_dominant hdom))
    (labelWeight_strictMono (dualWeight_dominant hφ.dominant))] at h
  exact_mod_cast h

theorem multPiece_ne_bot : multPiece C hi w k hk hz μ D₀ ≠ ⊥ := fun h => by
  have h1 := finrank_multPiece_lowest C hi w k hk hz hμ hE hφ hirr hdom hD₀
  have h2 : finrank ℂ (multPiece C hi w k hk hz μ D₀) = 0 :=
    (congrArg (fun P : Submodule ℂ (weylMultiplicity C hi w k σ μ) => finrank ℂ P) h).trans
      (finrank_bot ℂ _)
  omega

theorem multPiece_eq_bot (d : ℕ) (hd : d < D₀) : multPiece C hi w k hk hz μ d = ⊥ := by
  have h := finrank_multPiece C hi w k hk hz hμ hE hφ hirr hdom hD₀ d
  rw [twoLabelCount_of_neg (labelWeight_mono (dualWeight_dominant hdom))
    (labelWeight_mono (dualWeight_dominant hφ.dominant)) (by omega)] at h
  have := multPiece_finite C hi w k hk hz (μ := μ) hE hφ d
  exact Submodule.finrank_eq_zero.mp (by exact_mod_cast h)

end Count

/-! ### The vector `1` -/

include hW hφ hirr hdom in
/-- **Every nonzero module of polynomials of vectors of the multiplicity space contains `1`.** -/
theorem one_mem_of_le_range
    {P : Submodule' (wFock α hα n (twoLabelMomentum α (dualWeight μ) (dualWeight lam)))}
    (hP : P.carrier ≤ LinearMap.range (weylPhi C hi w k hk hz H hk1 hv hμ)) (hne : P.carrier ≠ ⊥) :
    (1 : FockN (n + 2)) ∈ P.carrier :=
  one_mem_of_irrational (hW.irrational hirr) (dualWeight_dominant hdom)
    (dualWeight_dominant hφ.dominant) P (fun y hy => by
      obtain ⟨u, rfl⟩ := hP hy
      exact mem_centred.mp (weylPhi_mem_centred C hi w k hk hz H hk1 hv hμ u)) hne

section One

variable {η : J → Fin (n + 2) → ℤ} {c : ℂ}
  (hη : ∀ j t, (weylInduced n k hk hz).e t t (b j) = ((η j t : ℂ) - c) • b j)
  (hhigh : ∀ f : F, (∀ r s, r < s → (weylInduced n k hk hz).e r s f = 0) → ∃ a : ℂ, f = a • b j₀)

include hE hφ hirr hη hhigh

/-- **A vector of the multiplicity space is determined by its polynomial**, at an irrational
level. -/
theorem weylPhi_injective' : Function.Injective (weylPhi C hi w k hk hz H hk1 hv hμ) :=
  weylPhi_injective C hi w k hk hz H hk1 hv hμ hη hhigh hirr
    (isCompl_flowWeylDiag C hi w k hz hE hφ hirr).disjoint

include hW hdom

/-- **The vector `1` is the polynomial of a vector of the lowest degree** of the multiplicity
space. -/
theorem exists_weylPhi_one {D₀ : ℕ} (hD₀ : extremalDegree w (μ - lam) = D₀) :
    ∃ u ∈ multPiece C hi w k hk hz μ D₀, weylPhi C hi w k hk hz H hk1 hv hμ u = 1 := by
  have hpos := multPiece_ne_bot C hi w k hk hz hμ hE hφ hirr hdom hD₀
  have hinj := weylPhi_injective' C hi w k hk hz H hk1 hv hμ hE hφ hirr hη hhigh
  have hne : LinearMap.range (weylPhi C hi w k hk hz H hk1 hv hμ) ≠ ⊥ := fun h => by
    obtain ⟨u, -, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
    refine hu (hinj (((Submodule.mem_bot ℂ).mp ?_).trans (map_zero _).symm))
    exact h ▸ (LinearMap.mem_range_self _ u : _ ∈ LinearMap.range _)
  obtain ⟨u, hu⟩ := one_mem_of_le_range C hi w k hk hz H hk1 hv hμ hW hφ hirr hdom
    (P := weylPhiSub C hi w k hk hz H hk1 hv hμ hW) le_rfl hne
  refine ⟨u, (GradedCount.mem_lowest (iSup_multPiece C hi w k hk hz hE hφ)
    (gradingWN_iSup_eq_top (n + 2)) (cosetL0_multPiece C hi w k hk hz hk1 hW.vector_mem)
    (fock_degree α hα _) (weylPhi_cosetL0 C hi w k hk hz H hk1 hv hμ hW) hinj
    (multPiece_eq_bot C hi w k hk hz hμ hE hφ hirr hdom hD₀) hpos ?_ ?_).1, hu⟩
  · rw [hu]
    exact vacuumN_mem_gradingWN (n + 2)
  · rintro rfl
    rw [map_zero] at hu
    exact zero_ne_one hu

/-- **The polynomials of the vectors of the multiplicity space contain the module `T_{ν,ν'}`.** -/
theorem twoLabelSub_le_range : (twoLabelSub α hα n (dualWeight μ) (dualWeight lam)).carrier ≤
    LinearMap.range (weylPhi C hi w k hk hz H hk1 hv hμ) := by
  obtain ⟨D₀, hD₀⟩ := exists_extremalDegree w hμ
  obtain ⟨u, -, hu⟩ := exists_weylPhi_one C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh hD₀
  exact Submodule'.generated_le (weylPhiSub C hi w k hk hz H hk1 hv hμ hW) ⟨u, hu⟩

end One

end Image

/-- A vector of an irreducible representation that is killed by the strictly upper triangular
matrices is a multiple of the highest weight vector. -/
theorem exists_smul_of_weylInduced {lam : Fin (n + 2) → ℤ} {φ : F} (hE : (repAction σ).Irreducible)
    (hφ : IsHighestVector σ lam φ) (f : F)
    (hf : ∀ r s, r < s → (weylInduced n k hk hz).e r s f = 0) : ∃ a : ℂ, f = a • φ := by
  refine (irreducible_shift hE (mean lam)).exists_smul_of_upper hφ.isHighest hφ.ne_zero
    fun i j hij => ?_
  rw [Action.shift_E, ite_eq_right hij.ne, zero_smul, add_zero]
  exact hf i j hij

/-- The weights of the bottom of the Weyl module of an irreducible representation, for the proof of
a proposition. -/
theorem weylWeights_elim {lam : Fin (n + 2) → ℤ} {φ : F} (hE : (repAction σ).Irreducible)
    (hφ : IsHighestVector σ lam φ) {Q : Prop}
    (h : ∀ {J : Type} [Finite J] (b : Module.Basis J ℂ F) (δ : J → ℕ) (c₀ : ℂ) (j₀ : J)
      (η : J → Fin (n + 2) → ℤ) (c : ℂ),
      (weylInduced n k hk hz).Weights b δ c₀ j₀ (fun t => (lam t : ℂ) - mean lam) →
      (∀ j t, (weylInduced n k hk hz).e t t (b j) = ((η j t : ℂ) - c) • b j) →
      (∀ f : F, (∀ r s, r < s → (weylInduced n k hk hz).e r s f = 0) → ∃ a : ℂ, f = a • b j₀) → Q) :
    Q := by
  obtain ⟨J, _, b, δ, η, j₀, H, -, hj₀, -, -, -, -, hdiag⟩ := exists_weylWeights n k hk hz hE hφ
  refine h b δ _ j₀ η _ H hdiag fun f hf => ?_
  rw [hj₀]
  exact exists_smul_of_weylInduced k hk hz hE hφ f hf

theorem sum_sub_sub_eq_zero {N : ℕ} {μ lam w : Fin N → ℤ}
    (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) : ∑ i, (μ - lam - w) i = 0 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hμ]
  ring

end

end VOA.DSSln
