/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetTwoLabelImage
import VOA.Examples.TypeACosetWeylModule

/-!
# The coset construction of the modules of `W_N` with two labels

Let `N = n + 2`.  The coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, the vectors killed by the nonnegative modes
of the diagonal currents, is `W_N` at the parameter `α = −1/(k + N + 1)`
(`Examples.TypeACosetIrrational`).  Let `F` be an irreducible finite-dimensional representation of
`𝔰𝔩_N` with the highest weight `λ`, `V^k(F)` its Weyl module, and `M_w` the module of `L₁(𝔰𝔩_N)`
given by the spectral flow with an integral weight `w`; for `w = 0` it is `L₁(𝔰𝔩_N)`.  The coset
acts on `V^k(F) ⊗ M_w` by the products `a₍ₘ₎u` (`cosetWeylModule`) and commutes with the diagonal
currents.  So the space `CosetWeylMult k w σ μ` of the highest weight vectors of a weight `μ` of the
diagonal currents, the **multiplicity space**, is a module of the coset
(`cosetWeylMultModule`).  This holds at every level of the coset construction (`TraceLevel`).

**Theorem** (`nonempty_cosetWeylEquiv`, `cosetWeylMultModule_irreducible`).  At every irrational
level the multiplicity space of a dominant weight `μ` with `∑_i μ_i = ∑_i λ_i + ∑_i w_i` is an
irreducible module of the coset, isomorphic to the module `T_{ν,ν'}` of `W_N` with the labels
`ν = −μ ∘ rev` and `ν' = −λ ∘ rev`: the submodule of the Fock module of momentum `(α + 1) ν − ν'`
that the vector `1` generates (`Examples.WNTwoLabels`).

**Theorem** (`exists_cosetWeylDecomposition`).  At every irrational level

  `V^k(F_λ) ⊗ M_w ≅ ⨁_μ V^{k+1}(F_μ) ⊗ T_{ν(μ),ν(λ)}`,   `ν(μ) = −μ ∘ rev`,

as a module of the affine Lie algebra at the level `k + 1` and of `W_N`; the sum is over the
dominant weights `μ` with `∑_i μ_i = ∑_i λ_i + ∑_i w_i`.

For the trivial representation `F` the Weyl module is `V^k(𝔰𝔩_N)`, and `T_{ν,0}` is the joint kernel
of the shifted screening operators: this case is `Examples.TypeACosetWNModules`.  Arakawa, Creutzig
and Linshaw prove the decomposition for the Weyl modules of every simply laced Lie algebra at every
irrational level (Theorem 11.1 of the paper below), with other methods and another description of
the modules of the W-algebra.

## The proof

The multiplicity spaces are identified in `Examples.TypeACosetTwoLabelImage`, for a general
level-one algebra.  The decomposition follows with the complete reducibility at irrational level
(`Examples.WeylDecomposition`).

## Main declarations

* `CosetWeylMult`, **`cosetWeylMultModule`**, `cosetWeylMultModule_mode`.
* `cosetTwoLabel` — `T_{ν,ν'}` as a module of the coset.
* **`nonempty_cosetWeylEquiv`**, `cosetWeylMultModule_irreducible`.
* `DominantWeight`, `exists_irreducible_family`, `completeFamily`.
* `IsCosetWeylDecomposition`, **`exists_cosetWeylDecomposition`**.

## References
* T. Arakawa, T. Creutzig and A. Linshaw, *W-algebras as coset vertex algebras*, Invent. Math. 218
  (2019) 145–195, arXiv:1801.03822.
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura TypeAWeyl WeakModule TraceFactor
open scoped TensorProduct DirectSum
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : ℕ}

/-! ## §1  The multiplicity spaces -/

section Mult

variable (k : TraceLevel n) (w : Fin (n + 2) → ℤ) {F : Type*} [AddCommGroup F] [Module ℂ F]
  (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) (μ : Fin (n + 2) → ℤ)

/-- **The multiplicity space** of the weight `μ` in `V^k(F) ⊗ M_w`: the highest weight vectors of
weight `μ` of the diagonal currents, `V^k(F)` the Weyl module of a representation `F` of `𝔰𝔩_N` and
`M_w` the spectral flow of `L₁(𝔰𝔩_N)` by the weight `w`.  A type of its own, so that the instances
stay shallow. -/
def CosetWeylMult : Type _ := weylMultiplicity (l1_cartanModel n) (l1_integral n) w k.val σ μ

instance : AddCommGroup (CosetWeylMult k w σ μ) :=
  inferInstanceAs (AddCommGroup (weylMultiplicity (l1_cartanModel n) (l1_integral n) w k.val σ μ))

instance : Module ℂ (CosetWeylMult k w σ μ) :=
  inferInstanceAs (Module ℂ (weylMultiplicity (l1_cartanModel n) (l1_integral n) w k.val σ μ))

/-- The vectors of the multiplicity space as vectors of `V^k(F) ⊗ M_w`. -/
def cosetWeylVal : CosetWeylMult k w σ μ →ₗ[ℂ]
    WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n :=
  (weylMultiplicity (l1_cartanModel n) (l1_integral n) w k.val σ μ).subtype

theorem cosetWeylVal_injective : Function.Injective (cosetWeylVal k w σ μ) :=
  Submodule.injective_subtype _

/-- The vectors of the multiplicity space are the highest weight vectors of the diagonal
currents. -/
theorem range_cosetWeylVal : LinearMap.range (cosetWeylVal k w σ μ) =
    highest (flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val σ) μ :=
  Submodule.range_subtype _

variable {σ} [FiniteDimensional ℂ F] (hE : (repAction σ).Irreducible)

/-- **The multiplicity space as a module of the coset**, at every level of the coset construction
(`TraceLevel`): a submodule of `V^k(F) ⊗ M_w`, on which the coset acts by the products `a₍ₘ₎u`
(`cosetWeylModule`), since the coset commutes with the diagonal currents. -/
def cosetWeylMultModule : WeakModule (cosetVOA k) (CosetWeylMult k w σ μ) :=
  (cosetWeylSub k w hE μ).toWeakModule

/-- The states of the coset act on the multiplicity space as on `V^k(F) ⊗ M_w`. -/
theorem cosetWeylMultModule_mode (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants)
    (m : ℤ) (u : CosetWeylMult k w σ μ) :
    (mode ((cosetWeylMultModule k w μ hE).YM a) m u).1 = cosetWeylAct k w hE a.1 m u.1 :=
  LinearMap.congr_fun (cosetWeylModule_mode k w hE a m) u.1

/-- The product `a₍ₘ₎u` as a vector of the multiplicity space. -/
def cosetWeylMultAct (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ)
    (u : CosetWeylMult k w σ μ) : CosetWeylMult k w σ μ :=
  ⟨cosetWeylAct k w hE a.1 m u.1, cosetWeylAct_mem k w hE a m u.2⟩

end Mult

/-! ## §2  The modules `T_{ν,ν'}` as modules of the coset -/

section Irrational

variable {k : TraceLevel n} (hk : ∀ q : ℚ, k.val ≠ q)

/-- **The module `T_{ν,ν'}` of `W_N` as a module of the coset.** -/
def cosetTwoLabel (ν ν' : Fin (n + 2) → ℤ) : WeakModule (cosetVOA k)
    (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n ν ν').carrier :=
  (twoLabelModule (cosetAlpha k) (cosetAlpha_ne k) n ν ν').comap
    (cosetEquivW_isVOAHom k (level_parameter hk) (lowInjective_of_nonrational k hk))

/-- The coset acts on `T_{ν,ν'}` through its isomorphism with `W_N`. -/
theorem cosetTwoLabel_mode (ν ν' : Fin (n + 2) → ℤ)
    (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ)
    (x : (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n ν ν').carrier) :
    mode ((cosetTwoLabel hk ν ν').YM a) m x =
      mode ((twoLabelModule (cosetAlpha k) (cosetAlpha_ne k) n ν ν').YM
        (cosetEquivW k (lowInjective_of_nonrational k hk) (level_parameter hk) a))
          m x := by
  unfold cosetTwoLabel
  exact comap_mode _ _ a m x

theorem cosetTwoLabel_irreducible {ν ν' : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (hν' : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν' b ≤ ν' a) :
    (cosetTwoLabel hk ν ν').IsIrreducible :=
  comap_irreducible (twoLabelModule_irreducible_of_irrational (hα := cosetAlpha_ne k)
      (cosetAlpha_irrational hk) hν hν')
    (cosetEquivW_isVOAHom k (level_parameter hk) (lowInjective_of_nonrational k hk))
      (cosetEquivW k (lowInjective_of_nonrational k hk)
        (level_parameter hk)).surjective

end Irrational

/-! ## §3  The theorem -/

section Statement

variable (k : TraceLevel n) (w : Fin (n + 2) → ℤ) {F : Type*} [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} (hE : (repAction σ).Irreducible)
  {lam μ : Fin (n + 2) → ℤ}

/-- The multiplicity space is the module `T_{ν,ν'}`, compatibly with the actions of the coset. -/
theorem exists_cosetWeylEquiv (hk : ∀ q : ℚ, k.val ≠ q) {φ : F}
    (hφ : IsHighestVector σ lam φ) (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    ∃ Ξ : CosetWeylMult k w σ μ ≃ₗ[ℂ] (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n (dualWeight μ)
      (dualWeight lam)).carrier, ∀ (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants)
        (m : ℤ) (u : CosetWeylMult k w σ μ), Ξ (cosetWeylMultAct k w μ hE a m u) =
          mode ((cosetTwoLabel hk (dualWeight μ) (dualWeight lam)).YM a) m (Ξ u) :=
  (exists_weylPhiEquiv (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
    (exists_repCasimir σ hE).choose_spec hE hφ hk hdom hμ (coset_isW hk)).elim fun Ξ hΞ =>
      ⟨Ξ, fun a m u => (hΞ a.1 a.2 (cosetEquivW k (lowInjective_of_nonrational k hk)
        (level_parameter hk) a) (relOp_cosetW k a) m u).trans
          (cosetTwoLabel_mode hk (dualWeight μ) (dualWeight lam) a m _).symm⟩

/-- **The coset construction of the modules of `W_N` with two labels.**  Let `F` be a
finite-dimensional irreducible representation of `𝔰𝔩_N` with highest weight `λ`, `w` a weight, and
`μ` a dominant weight with `∑_i μ_i = ∑_i λ_i + ∑_i w_i`, and let the level `k` be irrational.  Then
the space of the highest weight vectors of weight `μ` of the diagonal currents of `V^k(F) ⊗ M_w` is
an irreducible module of the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)`, isomorphic to the module `T_{ν,ν'}` of
`W_N`, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`, at the parameter `α = −1/(k + N + 1)`; the coset acts on
`T_{ν,ν'}` through its isomorphism with `W_N`. -/
theorem nonempty_cosetWeylEquiv (hk : ∀ q : ℚ, k.val ≠ q) {φ : F}
    (hφ : IsHighestVector σ lam φ) (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    Nonempty ((cosetWeylMultModule k w μ hE).Equiv
      (cosetTwoLabel hk (dualWeight μ) (dualWeight lam))) :=
  (exists_cosetWeylEquiv k w hE hk hφ hμ hdom).elim fun Ξ hΞ => ⟨⟨Ξ, fun a m u =>
    (congrArg Ξ (Subtype.ext (cosetWeylMultModule_mode k w μ hE a m u))).trans (hΞ a m u)⟩⟩

/-- The multiplicity spaces of the dominant weights are irreducible modules of the coset. -/
theorem cosetWeylMultModule_irreducible (hk : ∀ q : ℚ, k.val ≠ q) {φ : F}
    (hφ : IsHighestVector σ lam φ) (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    (cosetWeylMultModule k w μ hE).IsIrreducible :=
  (nonempty_cosetWeylEquiv k w hE hk hφ hμ hdom).elim fun e => e.irreducible
    (cosetTwoLabel_irreducible hk (dualWeight_dominant hdom) (dualWeight_dominant hφ.dominant))

end Statement

/-! ## §4  The dominant weights -/

/-- **The dominant weights** with the same sum of entries as `w`. -/
abbrev DominantWeight (w : Fin (n + 2) → ℤ) : Type :=
  {μ : Fin (n + 2) → ℤ // (∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) ∧ ∑ i, μ i = ∑ i, w i}

/-- There is a finite-dimensional irreducible representation for every dominant weight. -/
theorem exists_irreducible_family (w : Fin (n + 2) → ℤ) : ∃ (F : DominantWeight w → Type)
    (_ : ∀ μ, AddCommGroup (F μ)) (_ : ∀ μ, Module ℂ (F μ))
    (σ : ∀ μ, sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ (F μ)) (e : ∀ μ, F μ),
    (∀ μ, FiniteDimensional ℂ (F μ)) ∧ (∀ μ, (repAction (σ μ)).Irreducible) ∧
      ∀ μ, IsHighestVector (σ μ) μ.1 (e μ) := by
  choose F h₁ h₂ σ e h using fun μ : DominantWeight w => exists_irreducible_rep μ.2.1
  exact ⟨F, h₁, h₂, σ, e, fun μ => (h μ).1, fun μ => (h μ).2.1, fun μ => (h μ).2.2⟩

/-- A family of irreducible representations with the dominant weights with a given sum of entries as
highest weights is complete for the modules whose weights lie in their class. -/
theorem completeFamily {w : Fin (n + 2) → ℤ} {F : DominantWeight w → Type*}
    [∀ μ, AddCommGroup (F μ)]
    [∀ μ, Module ℂ (F μ)] [∀ μ, FiniteDimensional ℂ (F μ)]
    {σ : ∀ μ, sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ (F μ)} {e : ∀ μ, F μ}
    (hirr : ∀ μ, (repAction (σ μ)).Irreducible) (he : ∀ μ, IsHighestVector (σ μ) μ.1 (e μ))
    {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X] {v : X}
    {A : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) k v}
    (hA : ((matrixAction A).shift ((meanQ w : ℚ) : ℂ)).Integral) :
    CompleteFamily A σ (fun μ : DominantWeight w => μ.1) e where
  irreducible := hirr
  highest := he
  injective μ μ' h := Subtype.ext (h.eq_of_sum (μ.2.2.trans μ'.2.2.symm))
  surjective ν hν hne := by
    obtain ⟨μ, hμ, hm⟩ := exists_sameWeight hA fun h => hne (eq_bot_iff.mpr fun u hu =>
      h.le hu.2.2)
    refine ⟨⟨μ, fun r s hrs => ?_, ?_⟩, hμ⟩
    · have h1 := hν r s hrs
      have h2 := hμ r s
      omega
    · rw [meanQ_cast] at hm
      have h1 : (((n + 2 : ℕ) : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      have h2 := mul_left_cancel₀ h1 hm
      exact_mod_cast h2

/-! ## §5  The decomposition -/

theorem meanQ_add {N : ℕ} (a b : Fin N → ℤ) : meanQ (a + b) = meanQ a + meanQ b := by
  simp only [meanQ, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, mul_add]

section Decomposition

variable (k : TraceLevel n) (w : Fin (n + 2) → ℤ) {F : Type*} [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} (hE : (repAction σ).Irreducible)
  (lam : Fin (n + 2) → ℤ) (hk : ∀ q : ℚ, k.val ≠ q)
  {F' : DominantWeight (lam + w) → Type*} [∀ μ, AddCommGroup (F' μ)] [∀ μ, Module ℂ (F' μ)]
  [∀ μ, FiniteDimensional ℂ (F' μ)] (σ' : ∀ μ, sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ (F' μ))

/-- `V^k(F) ⊗ M_w` is a graded module of the diagonal currents. -/
theorem twoLabel_grading {φ : F} (hφ : IsHighestVector σ lam φ) :
    IntegralGrading (flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val σ)
      (weylFlowPiece (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
        (exists_repCasimir σ hE).choose_spec) :=
  flowWeylDiag_grading (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
    (exists_repCasimir σ hE).choose_spec (rep_integral hE hφ)

omit [FiniteDimensional ℂ F] in
include hE in
theorem twoLabel_integral {φ : F} (hφ : IsHighestVector σ lam φ) :
    ((matrixAction (flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val σ)).shift
      ((meanQ (lam + w) : ℚ) : ℂ)).Integral := by
  rw [meanQ_add]
  exact flowWeylDiag_integral (l1_cartanModel n) (l1_integral n) w k.val (rep_integral hE hφ)

omit [FiniteDimensional ℂ F] in
variable {lam w} in
theorem sum_dominantWeight (μ : DominantWeight (lam + w)) :
    ∑ i, μ.1 i = ∑ i, lam i + ∑ i, w i :=
  μ.2.2.trans (by simp only [Pi.add_apply, Finset.sum_add_distrib])

/-- **A decomposition of `V^k(F) ⊗ M_w`** into Weyl modules of level `k + 1`, tensored with the
modules `T_{ν,ν'}` of `W_N`, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`: a linear isomorphism that intertwines
the currents, which act on the Weyl modules and by the diagonal currents, and the coset, which acts
on `T_{ν,ν'}` through its isomorphism with `W_N` and on `V^k(F) ⊗ M_w` by the products
(`cosetWeylModule`). -/
structure IsCosetWeylDecomposition (Θ : (⨁ μ : DominantWeight (lam + w),
    WeylModule (slD n).invariant (k.val + 1) (σ' μ) ⊗[ℂ]
      (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n (dualWeight μ.1) (dualWeight lam)).carrier)
        ≃ₗ[ℂ] WeylModule (slD n).invariant k.val σ ⊗[ℂ] L1Space n) : Prop where
  /-- The isomorphism intertwines the currents of level `k + 1`. -/
  op : ∀ μ (m : ℤ) (x : sl (Fin (n + 2)) ℂ) v t,
    Θ (weylSummand σ' μ ((weylSmooth (slD n).invariant (σ' μ)).op m x v) t) =
      (flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val σ).op m x (Θ (weylSummand σ' μ v t))
  /-- The isomorphism intertwines the coset. -/
  act : ∀ μ (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) (m : ℤ) v t,
    Θ (weylSummand σ' μ v (mode ((cosetTwoLabel hk (dualWeight μ.1) (dualWeight lam)).YM a) m t)) =
      mode ((cosetWeylModule k w hE).YM a) m (Θ (weylSummand σ' μ v t))

/-- **The decomposition of `V^k(F_λ) ⊗ M_w`.**  Let `F_λ` be a finite-dimensional irreducible
representation of `𝔰𝔩_N` with highest weight `λ`, and `M_w` the module of `L₁(𝔰𝔩_N)` given by the
spectral flow with an integral weight `w`; for `w = 0` it is `L₁(𝔰𝔩_N)`.  For every dominant weight
`μ` with `∑_i μ_i = ∑_i λ_i + ∑_i w_i` let `F_μ` be a finite-dimensional irreducible representation
with highest weight `μ`.  At every irrational level `k`

  `V^k(F_λ) ⊗ M_w ≅ ⨁_μ V^{k+1}(F_μ) ⊗ T_{ν(μ),ν(λ)}`,   `ν(μ) = −μ ∘ rev`,

as a module of the affine Lie algebra at the level `k + 1` and of the coset `W_N`. -/
theorem exists_cosetWeylDecomposition {φ : F} (hφ : IsHighestVector σ lam φ)
    (hirr : ∀ μ, (repAction (σ' μ)).Irreducible) {e : ∀ μ, F' μ}
    (he : ∀ μ, IsHighestVector (σ' μ) μ.1 (e μ)) :
    ∃ Θ, IsCosetWeylDecomposition k w hE lam hk σ' Θ := by
  let f := fun μ : DominantWeight (lam + w) =>
    (nonempty_cosetWeylEquiv k w hE hk hφ (sum_dominantWeight μ) μ.2.1).some.symm
  let ψ : ∀ μ : DominantWeight (lam + w),
      (twoLabelSub (cosetAlpha k) (cosetAlpha_ne k) n (dualWeight μ.1) (dualWeight lam)).carrier
        ≃ₗ[ℂ] highest (flowWeylDiag (l1_cartanModel n) (l1_integral n) w k.val σ) μ.1 :=
    fun μ => (f μ).toLinearEquiv
  have hψ : ∀ (μ : DominantWeight (lam + w)) a m t,
      (ψ μ (mode ((cosetTwoLabel hk (dualWeight μ.1) (dualWeight lam)).YM a) m t)).1 =
        cosetWeylAct k w hE a.1 m (ψ μ t).1 := fun μ a m t =>
    (congrArg Subtype.val ((f μ).map_mode a m t)).trans
      (cosetWeylMultModule_mode k w μ.1 hE a m ((f μ).toLinearEquiv t))
  have hF := completeFamily hirr he (twoLabel_integral k w hE lam hφ)
  exact ⟨weylDecomposition hF (twoLabel_grading k w hE lam hφ) (level_add_one_ne hk) ψ,
    { op := weylDecomposition_op hF (twoLabel_grading k w hE lam hφ) (level_add_one_ne hk) ψ
      act := fun μ a m v t => (weylDecomposition_commutant hF (twoLabel_grading k w hE lam hφ)
        (level_add_one_ne hk) ψ (fun j x u => op_cosetWeylAct k w hE a j x m u) μ v
          (hψ μ a m t)).trans (LinearMap.congr_fun (cosetWeylModule_mode k w hE a m) _).symm }⟩

end Decomposition

end

end VOA.DSSln
