/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnShiftedCount
import VOA.Examples.DSSlnWeylComplex
import VOA.Examples.WNHighestWeight
import VOA.Examples.WNTwoLabelCount
import VOA.Examples.WNTwoLabels
import VOA.Representation.MatrixWeightBasis

/-!
# The Drinfeld–Sokolov reductions of the Weyl modules of `𝔰𝔩_N`

Let `N = n + 2`, `ℓ + N ≠ 0`, let `F` be an irreducible finite-dimensional representation of `𝔰𝔩_N`
with the highest weight `μ`, and let `ν` be a dominant weight.  The *reduction* of the Weyl module
`V^ℓ(F)` with the label `ν` is the cohomology in ghost number zero of the complex
`V^ℓ(F) ⊗ (bc)^{N(N−1)/2}` with the differential of the principal character shifted by `ν`,

  `Q = Q₀ + ∑_r c^{r,r+1}₍σ_r₎`,  `σ_r = ν_{N−2−r} − ν_{N−1−r}`

(`DSSln.WeylReduction`).  For `ν = 0` this is the principal Drinfeld–Sokolov reduction.

**The reduction is a module of `W_N`** at `α = ℓ + N − 1`, at every level `ℓ ≠ −N`
(`DSSln.weylReductionModule`): the states of `W_N` are the classes of the closed states of the
complex of `V^ℓ(𝔰𝔩_N)`, and these act by their modes, twisted by the spectral flow of `ν`
(`DSSln.weylAct`); for `ν = 0` they act by their modes (`DSSln.weylAct_zero`).

**Theorem** (`DSSln.weylReductionModule_of`).  Let `T` be an irreducible submodule of the Fock
module of momentum `(ℓ + N)ν − ν'`, `ν' = −μ ∘ rev`, over `W_N` that contains the vector `1`; so `T`
is the submodule `T_{ν,ν'}` that `1` generates.  If `T` has at least the dimensions of the character
with two labels (`Examples.WNTwoLabelCount`), then the reduction of `V^ℓ(F)` with the label `ν` is
isomorphic to `T`, and the class of the highest weight vector of `F` goes to `1`.

At every level `ℓ ≠ −N` the cohomology of the complex is concentrated in ghost number zero, and the
character of the reduction is known (`Examples.DSSlnWeylCharacter`).

## The proof

The complex is that of an induced module (`Examples.DSSlnWeylComplex`), so these are cases of the
statements of `Examples.DSSlnReductionModule` and `Examples.DSSlnInducedModule`.  The number of the
monomials that label a basis of the reduction is that of `Examples.DSSlnShiftedCount`, and the sum
over a weight basis of `F` is computed with Weyl's character formula (`DSSln.card_closedDeg`).

## Main declarations

* `DSSln.weylDepth`, `DSSln.weylFlow`, `DSSln.exists_weylWeights` — the weights of the bottom.
* `DSSln.flowHt_charModes`, **`DSSln.card_closedDeg`** — the number of the basis vectors of a
  degree.
* **`DSSln.WeylReduction`**, `DSSln.weylAct`, `DSSln.weylAct_zero`, `DSSln.weylVector`.
* **`DSSln.weylReductionModule`**, `weylReductionModule_mode`, **`DSSln.weylReductionModule_of`**.

## References
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536, sections 2 and 4.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura WeakModule TypeAWeyl TypeAWeyl.Action
open scoped TensorProduct
open Module (End finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §1  The weights of the shifted character -/

/-- The coweight of the grading that the differential preserves. -/
def flowCo {N : ℕ} (s : Fin N → ℕ) (i : Fin N) : ℤ := flowHt s i.val

theorem flowCo_mono {N : ℕ} (s : Fin N → ℕ) (i j : Fin N) (hij : i < j) :
    flowCo s i ≤ flowCo s j := by
  have h := flowHt_mono s (Nat.le_of_lt hij)
  rw [flowCo, flowCo]
  omega

/-- For the character shifted by a dominant weight the coweight of the grading is that of the
weight, up to a constant. -/
theorem flowHt_charModes {n : ℕ} {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) (i : Fin (n + 2)) :
    flowCo (charModes ν) i = labelWeight ν i - ν (Fin.rev 0) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    have h : (⟨0, hi⟩ : Fin (n + 2)) = 0 := rfl
    rw [flowCo, labelWeight, h]
    simp [flowHt]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := flowHt_succ (charModes ν) ⟨i, by omega⟩
    have h3 := charModes_eq hν ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
    rw [flowCo, labelWeight] at h1 ⊢
    change ((flowHt (charModes ν) (i + 1) : ℕ) : ℤ) = _
    have h4 : flowHt (charModes ν) (i + 1) =
        flowHt (charModes ν) i + charModes ν ⟨i, by omega⟩ + 1 := h2
    have h5 : ((flowHt (charModes ν) i : ℕ) : ℤ) = ((i : ℕ) : ℤ) + ν (Fin.rev ⟨i, by omega⟩) -
        ν (Fin.rev 0) := h1
    rw [h4]
    push_cast
    rw [h5, h3]
    ring

/-- The value of the coweight on a weight minus that on the highest weight. -/
def flowGap {N : ℕ} (s : Fin N → ℕ) (μ η : Fin N → ℤ) : ℕ :=
  (coval (flowCo s) η - coval (flowCo s) μ).toNat

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F}

/-! ## §2  The weights of the bottom -/

/-- The depth of a highest weight vector of weight `μ`: the sum `∑_t t (μ_t − mean μ)`. -/
def weylDepth {N : ℕ} (μ : Fin N → ℤ) : ℂ :=
  (Action.height μ : ℂ) - ∑ t : Fin N, (t.val : ℂ) * mean μ

/-- The value on the highest weight of the coweight of the grading that the differential preserves:
`∑_t m_t (μ_t − mean μ)`. -/
def weylFlow {N : ℕ} (s : Fin N → ℕ) (μ : Fin N → ℤ) : ℂ :=
  ∑ t : Fin N, (flowHt s t.val : ℂ) * ((μ t : ℂ) - mean μ)

section Weights

variable {ℓ' : ℂ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {D₀ : Data W₀ (n + 2) ℓ'}
  {D : Data W (n + 2) ℓ'} {S₀ : M₀} {e₀ : ℂ}

/-- **The weights of the bottom of an induced module** that is an irreducible representation `F` of
`𝔰𝔩_N` with the highest weight `μ`: a basis `b_j` of vectors of the weights `η_j` that contains the
highest weight vector. -/
theorem exists_repWeights (I : D₀.Induced D F)
    (he : ∀ (r s : Fin (n + 2)) (f : F), I.e r s f = σ (proj (unit (r, s))) f)
    (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f)
    (hE : (repAction σ).Irreducible) {μ : Fin (n + 2) → ℤ} {φ : F} (hφ : IsHighestVector σ μ φ) :
    ∃ (J : Type) (_ : Fintype J) (b : Module.Basis J ℂ F) (δ : J → ℕ)
      (η : J → Fin (n + 2) → ℤ) (j₀ : J),
      I.Weights b δ (weylDepth μ) j₀ (fun t => (μ t : ℂ) - mean μ) ∧
      (∀ s : Fin (n + 2) → ℕ, I.WeightBasis b s S₀ e₀ (weylDepth μ) (weylFlow s μ) δ
        fun j => flowGap s μ (η j)) ∧
      b j₀ = φ ∧ η j₀ = μ ∧ (∀ j, ∑ t, η j t = ∑ t, μ t) ∧
      (∀ (a : Fin (n + 2) → ℤ), (∀ i j, i < j → a i ≤ a j) → ∀ j, coval a μ ≤ coval a (η j)) ∧
      (∀ f : (Fin (n + 2) → ℤ) → ℤ, ∑ j, f (η j) =
        ∑ᶠ w, (finrank ℂ (((repAction σ).shift (mean μ)).space ⊤ w) : ℤ) * f w) ∧
      ∀ j t, I.e t t (b j) = ((η j t : ℂ) - mean μ) • b j := by
  have hA := irreducible_shift hE (mean μ)
  obtain ⟨J, hJ, b, η, j₀, hmem, hj₀, hη, hlt, hsum⟩ :=
    hA.exists_weight_basis hφ.isHighest hφ.ne_zero
  have hle : ∀ j, Action.height μ ≤ Action.height (η j) := fun j => by
    by_cases hj : j = j₀
    · rw [hj, hη]
    · exact (hlt j hj).le
  have hcov : ∀ (a : Fin (n + 2) → ℤ), (∀ i j, i < j → a i ≤ a j) → ∀ j,
      coval a μ ≤ coval a (η j) := fun a ha j =>
    hA.coval_le hφ.isHighest hφ.ne_zero (hmem j) (b.ne_zero j) ha
  have hdiag : ∀ j t, σ (proj (unit (t, t))) (b j) = ((η j t : ℂ) - mean μ) • b j := fun j t => by
    have h := (hmem j).2 t
    rw [Action.shift_E, ite_eq_left rfl] at h
    have h1 : σ (proj (unit (t, t))) (b j) + mean μ • b j = (η j t : ℂ) • b j := h
    rw [sub_smul, ← h1, add_sub_cancel_right]
  refine ⟨J, hJ, b, fun j => (Action.height (η j) - Action.height μ).toNat, η, j₀,
    ⟨fun j => ?_, fun j => ?_, fun t => ?_, fun r s hrs => ?_⟩,
    fun s => ⟨henergy, fun j => ?_, fun j => ?_⟩, hj₀, hη, fun j => ?_, hcov,
    hsum, fun j t => by rw [he, hdiag]⟩
  · simp only [he, hdiag, smul_smul, ← Finset.sum_smul]
    congr 1
    have h1 : (((Action.height (η j) - Action.height μ).toNat : ℕ) : ℂ) =
        ((Action.height (η j) - Action.height μ : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hle j))]
    rw [h1, weylDepth]
    simp only [mul_sub, Finset.sum_sub_distrib]
    push_cast [Action.height]
    ring
  · constructor
    · intro h0
      by_contra hj
      have := hlt j hj
      omega
    · intro hj
      rw [hj, hη, sub_self, Int.toNat_zero]
  · rw [he, hj₀]
    exact hφ.weight t
  · rw [he, hj₀]
    exact hφ.upper r s hrs
  · simp only [he, hdiag, smul_smul, ← Finset.sum_smul]
    congr 1
    have h1 : (((Action.height (η j) - Action.height μ).toNat : ℕ) : ℂ) =
        ((Action.height (η j) - Action.height μ : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hle j))]
    rw [h1, weylDepth]
    simp only [mul_sub, Finset.sum_sub_distrib]
    push_cast [Action.height]
    ring
  · simp only [he, hdiag, smul_smul, ← Finset.sum_smul]
    congr 1
    have h1 : ((flowGap s μ (η j) : ℕ) : ℂ) =
        ((coval (flowCo s) (η j) - coval (flowCo s) μ : ℤ) : ℂ) := by
      rw [flowGap, ← Int.cast_natCast,
        Int.toNat_of_nonneg (sub_nonneg.mpr (hcov _ (flowCo_mono s) j))]
    rw [h1, weylFlow]
    simp only [mul_sub, Finset.sum_sub_distrib, coval, flowCo]
    push_cast
    ring
  · have h0 : ∑ t, σ (proj (unit (t, t))) (b j) = 0 := by
      have h : σ (∑ i, axis i) (b j) = 0 := by rw [axis_sum, map_zero, LinearMap.zero_apply]
      rwa [map_sum, LinearMap.sum_apply] at h
    simp only [hdiag, ← Finset.sum_smul] at h0
    have h1 := (smul_eq_zero.mp h0).resolve_right (b.ne_zero j)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mean, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)), sub_eq_zero] at h1
    exact_mod_cast h1

variable {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e) (hE : (repAction σ).Irreducible)
  {μ : Fin (n + 2) → ℤ} {φ : F} (hφ : IsHighestVector σ μ φ)

include hE hφ in
/-- **The weights of the bottom of the complex of the Weyl module** of an irreducible representation
with the highest weight `μ`. -/
theorem exists_weylWeights : ∃ (J : Type) (_ : Fintype J) (b : Module.Basis J ℂ F) (δ : J → ℕ)
    (η : J → Fin (n + 2) → ℤ) (j₀ : J),
      (weylInduced n ℓ hℓ hz).Weights b δ (weylDepth μ) j₀ (fun t => (μ t : ℂ) - mean μ) ∧
      (∀ s : Fin (n + 2) → ℕ, (weylInduced n ℓ hℓ hz).WeightBasis b s
        ((affineVOA (slD n) ℓ hℓ).conformalVector ⊗ₜ[ℂ] (ghM n).W.vacuum)
          ((2 * (ℓ + (slD n).h))⁻¹ * z) (weylDepth μ) (weylFlow s μ) δ
            fun j => flowGap s μ (η j)) ∧
      b j₀ = φ ∧ η j₀ = μ ∧ (∀ j, ∑ t, η j t = ∑ t, μ t) ∧
      (∀ (a : Fin (n + 2) → ℤ), (∀ i j, i < j → a i ≤ a j) → ∀ j, coval a μ ≤ coval a (η j)) ∧
      (∀ f : (Fin (n + 2) → ℤ) → ℤ, ∑ j, f (η j) =
        ∑ᶠ w, (finrank ℂ (((repAction σ).shift (mean μ)).space ⊤ w) : ℤ) * f w) ∧
      ∀ j t, (weylInduced n ℓ hℓ hz).e t t (b j) = ((η j t : ℂ) - mean μ) • b j :=
  exists_repWeights n (weylInduced n ℓ hℓ hz) (fun _ _ _ => rfl)
    (weylInduced_energy n ℓ hℓ hz) hE hφ

end Weights

/-! ## §3  The number of the basis vectors of a degree -/

variable {n}

/-- The number of the pairs of a given sum of degrees. -/
theorem card_pairs {J Z : Type*} [Fintype J] (ε : J → ℕ) (k : Z → ℕ)
    (hfin : ∀ d, {z | k z = d}.Finite) (d : ℕ) :
    Nat.card {p : J × Z // ε p.1 + k p.2 = d} =
      ∑ j, if ε j ≤ d then Nat.card {z // k z = d - ε j} else 0 := by
  have : ∀ j, Finite {z : Z // ε j + k z = d} := fun j =>
    ((hfin (d - ε j)).subset fun z (hz : ε j + k z = d) => by
      change k z = d - ε j
      omega).to_subtype
  rw [Nat.card_congr ({ toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
                        invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
                        left_inv := fun _ => rfl
                        right_inv := fun _ => rfl } :
      {p : J × Z // ε p.1 + k p.2 = d} ≃ Σ j, {z : Z // ε j + k z = d}), Nat.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun z => by omega)
  · have : IsEmpty {z : Z // ε j + k z = d} := ⟨fun z => h (by have := z.2; omega)⟩
    exact Nat.card_of_isEmpty

variable (hE : (repAction σ).Irreducible) {μ : Fin (n + 2) → ℤ} {φ : F}
  (hφ : IsHighestVector σ μ φ)

include hE hφ in
/-- **The number of the basis vectors of a degree** of the reduction of the Weyl module `V^ℓ(F)`
with the label `ν` is the coefficient of the character with the two labels `ν` and `μ`. -/
theorem card_closedDeg {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) {J : Type*} [Fintype J]
    {η : J → Fin (n + 2) → ℤ} (hsum : ∀ j, ∑ t, η j t = ∑ t, μ t)
    (hle : ∀ (a : Fin (n + 2) → ℤ), (∀ i j, i < j → a i ≤ a j) → ∀ j, coval a μ ≤ coval a (η j))
    (hcount : ∀ f : (Fin (n + 2) → ℤ) → ℤ, ∑ j, f (η j) =
      ∑ᶠ w, (finrank ℂ (((repAction σ).shift (mean μ)).space ⊤ w) : ℤ) * f w) (d : ℕ) :
    (Nat.card {p : J × (KerSlot (charModes ν) →₀ ℕ) //
      closedDeg (charModes ν) (fun j => flowGap (charModes ν) μ (η j)) p = d} : ℤ) =
        twoLabelCount (labelWeight ν) (labelWeight (dualWeight μ)) d := by
  have hgap : ∀ j, ((flowGap (charModes ν) μ (η j) : ℕ) : ℤ) =
      coval (labelWeight ν) (η j) - coval (labelWeight ν) μ := fun j => by
    rw [flowGap, Int.toNat_of_nonneg (sub_nonneg.mpr (hle _ (flowCo_mono _) j))]
    simp only [coval, flowHt_charModes hν, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum j]
    ring
  rw [← sum_degenerate_eq hν (irreducible_shift hE (mean μ)) hφ.isHighest hφ.ne_zero,
    ← hcount fun w => degenerateCount ν (d - (coval (labelWeight ν) w - coval (labelWeight ν) μ))]
  refine Eq.trans (congrArg Nat.cast (card_pairs (fun j => flowGap (charModes ν) μ (η j))
    (kerDeg (charModes ν) 2) (fun m => ?_) d)) ?_
  · have h := finite_closedDeg (charModes ν) (fun _ : Unit => 0) m
    refine Set.Finite.of_finite_image (f := fun ζ => ((), ζ)) (h.subset ?_)
      fun _ _ _ _ e => (Prod.mk.inj e).2
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (Nat.zero_add _).trans hζ
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hgap, degenerateCount]
    by_cases h : flowGap (charModes ν) μ (η j) ≤ d
    · rw [ite_eq_left h, ite_eq_left (by omega), card_kerSlot hν,
        show ((d : ℤ) - (flowGap (charModes ν) μ (η j) : ℕ)).toNat =
          d - flowGap (charModes ν) μ (η j) by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega), Nat.cast_zero]

/-! ## §4  The reduction of a Weyl module -/

variable (n)

/-- The complex of the Weyl module of an irreducible representation. -/
abbrev weylCx := weylInduced n ℓ hℓ (exists_repCasimir σ hE).choose_spec

/-- **The Drinfeld–Sokolov reduction of the Weyl module** `V^ℓ(F)` of `𝔰𝔩_N` with the label `ν`, for
an irreducible representation `F`: the cohomology in ghost number zero of the complex
`V^ℓ(F) ⊗ (bc)^{N(N−1)/2}` with the differential of the reduction of `V^ℓ(𝔰𝔩_N)` with the character
shifted by the modes `charModes ν`, which for a dominant weight `ν` are `ν_{N−2−r} − ν_{N−1−r}`.
For `ν = 0` it is the principal reduction. -/
def WeylReduction (ν : Fin (n + 2) → ℤ) : Type _ := (weylCx n ℓ hℓ hE).CohX (charModes ν)

variable (ν : Fin (n + 2) → ℤ)

instance : AddCommGroup (WeylReduction n ℓ hℓ hE ν) :=
  inferInstanceAs (AddCommGroup ((weylCx n ℓ hℓ hE).CohX (charModes ν)))

instance : Module ℂ (WeylReduction n ℓ hℓ hE ν) :=
  inferInstanceAs (Module ℂ ((weylCx n ℓ hℓ hE).CohX (charModes ν)))

variable {ν}
variable (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)

/-- **The action of the closed states**: the class of a closed state of ghost number zero of the
complex of `V^ℓ(𝔰𝔩_N)` acts on the reduction of the Weyl module by its modes, twisted by the
spectral flow of the label `ν`. -/
def weylAct (a : (dsData n ℓ hℓ).CohZero 1 fun _ => 0) (m : ℤ) :
    End ℂ (WeylReduction n ℓ hℓ hE ν) :=
  (weylCx n ℓ hℓ hE).twAct (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) ν)
    (dsData_free n ℓ hℓ) (charModes_eq hν) m a

/-- **For the label zero the closed states act by their modes.** -/
theorem weylAct_zero (a : (dsData n ℓ hℓ).closedZero 1 fun _ => 0) (m : ℤ)
    (v : (weylCx n ℓ hℓ hE).closedX (charModes 0)) :
    ∃ h : (weylCx n ℓ hℓ hE).modeL m a v ∈ (weylCx n ℓ hℓ hE).closedX (charModes 0),
      weylAct n ℓ hℓ hE (ν := 0) (fun _ _ _ => le_rfl) ((dsData n ℓ hℓ).cohZeroMk 1 _ a) m
        ((weylCx n ℓ hℓ hE).cohMk _ v) = (weylCx n ℓ hℓ hE).cohMk _ ⟨_, h⟩ :=
  (weylCx n ℓ hℓ hE).twAct_zero (dsData_free n ℓ hℓ)
    (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) 0)
    (charModes_eq fun _ _ _ => le_rfl) m a v

/-- **The reduction of a Weyl module as a module of `W_N`** at `α = ℓ + N − 1`, at every level `ℓ ≠
−N`: the states of `W_N`, as classes of closed states of the complex of `V^ℓ(𝔰𝔩_N)`, act by their
twisted modes (`weylReductionModule_mode`). -/
def weylReductionModule : WeakModule (wN (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n)
    (WeylReduction n ℓ hℓ hE ν) :=
  (weylCx n ℓ hℓ hE).reductionModule
    (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) ν) (dsData_free n ℓ hℓ)
    (charModes_eq hν) (alpha_ne n ℓ hℓ) (Nat.succ_ne_zero _)

theorem weylReductionModule_mode (a : (dsData n ℓ hℓ).CohZero 1 fun _ => 0) (m : ℤ)
    (v : WeylReduction n ℓ hℓ hE ν) :
    mode ((weylReductionModule n ℓ hℓ hE hν).YM (reductionToW n ℓ hℓ a)) m v =
      weylAct n ℓ hℓ hE hν a m v :=
  (weylCx n ℓ hℓ hE).reductionModule_mode
    (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) ν) (dsData_free n ℓ hℓ)
    (charModes_eq hν) (alpha_ne n ℓ hℓ) (Nat.succ_ne_zero _) a m v

include hφ in
/-- **A highest weight vector of `F` is a closed vector of the complex.** -/
theorem weylBot_mem_closedX : (weylCx n ℓ hℓ hE).bot φ ∈ (weylCx n ℓ hℓ hE).closedX
    (charModes ν) := by
  obtain ⟨J, _, b, δ, η, j₀, H, -, hj₀, -⟩ :=
    exists_weylWeights n ℓ hℓ (exists_repCasimir σ hE).choose_spec hE hφ
  rw [← hj₀]
  exact (weylCx n ℓ hℓ hE).hatClosedX_le (charModes ν) H.bot_mem_hatClosedX

/-- The class of a highest weight vector of `F`. -/
def weylVector (ν : Fin (n + 2) → ℤ) : WeylReduction n ℓ hℓ hE ν :=
  (weylCx n ℓ hℓ hE).cohMk (charModes ν)
    ⟨(weylCx n ℓ hℓ hE).bot φ, weylBot_mem_closedX n ℓ hℓ hE hφ⟩

/-! ## §5  The comparison with the free fields -/

/-- The momentum of the module `T^∨_ν`, on the images of the diagonal currents. -/
theorem sum_theta_dualWeight (μ : Fin (n + 2) → ℤ) (t : Fin (n + 2)) :
    ∑ a, theta t a * (-(dualWeight μ a : ℂ)) = (μ t : ℂ) - mean μ := by
  have h1 : ∀ a, theta t a * (-(dualWeight μ a : ℂ)) =
      (if a = Fin.rev t then (μ (Fin.rev a) : ℂ) else 0) -
        ((n + 2 : ℕ) : ℂ)⁻¹ * (μ (Fin.rev a) : ℂ) := fun a => by
    rw [theta, dualWeight, Int.cast_neg, neg_neg, sub_mul, one_div]
    split_ifs <;> ring
  have h2 : ∑ a, (μ (Fin.rev a) : ℂ) = ∑ a, (μ a : ℂ) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), Fin.rev_rev, ← Finset.mul_sum, h2, mean]

/-- **The reductions of the Weyl modules with two labels.**  Let `F` be an irreducible
finite-dimensional representation of `𝔰𝔩_N` with the highest weight `μ`, `ν` a dominant weight and
`ℓ + N ≠ 0`.  Let `T` be an irreducible submodule of the Fock module of momentum `(ℓ + N)ν − ν'`,
`ν' = −μ ∘ rev`, over `W_N` at `α = ℓ + N − 1`, that contains the vector `1`; so `T` is the
submodule `T_{ν,ν'}` that `1` generates.  If its dimensions are at least those of the character with
the two labels, then the reduction of the Weyl module `V^ℓ(F)` with the label `ν` is an irreducible
module of `W_N`, isomorphic to `T`, with the class of the highest weight vector of `F` as the vector
`1`. -/
theorem weylReductionModule_of {P : Fin (n + 2) → ℂ}
    (hP : P = twoLabelMomentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν (dualWeight μ))
    (T : Submodule' (wFock (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n P))
    (h1T : (1 : FockN (n + 2)) ∈ T.carrier) (hirr : T.toWeakModule.IsIrreducible)
    (hdim : ∀ d : ℕ, twoLabelCount (labelWeight ν) (labelWeight (dualWeight μ)) d ≤
      (finrank ℂ (T.carrier ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) : ℤ)) :
    (weylReductionModule n ℓ hℓ hE hν).IsIrreducible ∧
      ∃ e : (weylReductionModule n ℓ hℓ hE hν).Equiv T.toWeakModule,
        ((e.toLinearEquiv (weylVector n ℓ hℓ hE hφ ν) : T.carrier) : FockN (n + 2)) = 1 := by
  obtain ⟨J, _, b, δ, η, j₀, H, HB, hj₀, hη, hsum, hle, hcount, -⟩ :=
    exists_weylWeights n ℓ hℓ (exists_repCasimir σ hE).choose_spec hE hφ
  have hF := dsData_free n ℓ hℓ
  have hS := dsData_stress n ℓ hℓ
  have hε : (fun j => flowGap (charModes ν) μ (η j)) j₀ = 0 := by
    change flowGap (charModes ν) μ (η j₀) = 0
    rw [hη, flowGap, sub_self, Int.toNat_zero]
  have hp : ∀ t : Fin (n + 2), ∑ a, theta t a *
      (P a - momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν a) = (μ t : ℂ) - mean μ := fun t => by
    rw [← sum_theta_dualWeight n μ t]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hP, twoLabelMomentum]
    ring
  have hdim' : ∀ d : ℕ, Nat.card {p : J × (KerSlot (charModes ν) →₀ ℕ) //
      closedDeg (charModes ν) (fun j => flowGap (charModes ν) μ (η j)) p = d} ≤
        finrank ℂ (T.carrier ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) := fun d => by
    have h := hdim d
    rw [← card_closedDeg hE hφ hν hsum hle hcount d] at h
    exact_mod_cast h
  have hv : weylVector n ℓ hℓ hE hφ ν = (weylCx n ℓ hℓ hE).cohMk (charModes ν)
      ⟨(weylCx n ℓ hℓ hE).bot (b j₀),
        (weylCx n ℓ hℓ hE).hatClosedX_le (charModes ν) H.bot_mem_hatClosedX⟩ :=
    congrArg ((weylCx n ℓ hℓ hE).cohMk (charModes ν))
      (Subtype.ext (congrArg (weylCx n ℓ hℓ hE).bot hj₀.symm))
  obtain ⟨h1, e, h2⟩ := H.irreducible_and_equiv (HB (charModes ν)) hε hF hS
    (Data.liNilpotent_rev hS hF ν) (charModes_eq hν) (alpha_ne n ℓ hℓ) hp T h1T hirr hdim'
  exact ⟨h1, e, by rw [hv]; exact h2⟩

end

end VOA.DSSln
