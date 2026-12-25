/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetTwoLabelDimension

/-!
# The degenerate modules of `W_N` at every irrational parameter

Let `N = n + 2`, let `ν` be a dominant weight, and let `κ = α + 1` be irrational.  The degenerate
module `T_ν` is the joint kernel of the screening operators with the shifted modes in the Fock
module of momentum `κν`, on the polynomials without the sum of the bosons (`Examples.WNDegenerate`);
the module `T_{ν,0}` is the submodule of the same Fock module that the vector `1` generates
(`Examples.WNTwoLabels`).

**Theorem.**
* `T_ν = T_{ν,0}` (`Miura.twoLabelSub_eq_degenerate`): the vector `1` generates the joint kernel.
* `T_ν` is irreducible (`Miura.degenerateModule_irreducible_of_irrational`).
* The graded dimensions of `T_ν` are those at `α = 0` (`Miura.finrank_degenerate_of_irrational`).

The same holds for the second family `T^∨_ν` (`Examples.MiuraDuality`), the joint kernel of the dual
screening operators in the Fock module of momentum `−ν`: `T^∨_ν = T_{0,ν}`
(`Miura.twoLabelSub_eq_dualDegenerate`), and it is irreducible
(`Miura.dualDegenerateModule_irreducible_of_irrational`).

## The proof

The dimensions of the joint kernel are known from the Drinfeld–Sokolov reduction with the shifted
character (`Examples.DSSlnScreeningLift`, `Examples.DSSlnShiftedCount`), and those of `T_{ν,0}` from
the coset construction (`Miura.finrank_twoLabelSub`).  Both are independent of the irrational
parameter, and they agree at a generic one (`Miura.twoLabelCount_zero_right`).  Since `T_{ν,0}` is
contained in `T_ν`, the two are equal, and `T_{ν,0}` is irreducible (`Examples.WNFundamental`).

## Main declarations

* `WeakModule.Submodule'.irreducible_congr`, `Miura.le_of_finrank_le`.
* `Miura.twoLabelCount_zero_right`.
* **`Miura.twoLabelSub_eq_degenerate`**, `Miura.twoLabelEquivDegenerate`,
  **`Miura.degenerateModule_irreducible_of_irrational`**.
* **`Miura.twoLabelSub_eq_dualDegenerate`**,
  **`Miura.dualDegenerateModule_irreducible_of_irrational`**.
-/

namespace VOA.WeakModule

/-- Whether a submodule is irreducible depends only on its space. -/
theorem Submodule'.irreducible_congr {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    {W : VertexOperatorAlgebra 𝒱} {M : Type*} [AddCommGroup M] [Module ℂ M] {A : WeakModule W M}
    {S T : Submodule' A} (h : S.carrier = T.carrier) (hS : S.toWeakModule.IsIrreducible) :
    T.toWeakModule.IsIrreducible := by
  obtain ⟨S, hS'⟩ := S
  obtain ⟨T, hT'⟩ := T
  subst h
  exact hS

end VOA.WeakModule

namespace VOA.Miura

open HeisenbergN WeakModule
open Module (finrank)

noncomputable section

/-! ## §1  Graded spaces of polynomials -/

/-- A graded space of polynomials that contains a second one of at least the same dimensions is
equal to it. -/
theorem le_of_finrank_le {N : ℕ} {T R : Submodule ℂ (FockN N)} (hTR : T ≤ R)
    (hR : R ≤ ⨆ d : ℤ, R ⊓ gradingZN N d)
    (hd : ∀ d : ℕ, finrank ℂ (R ⊓ gradingWN N d : Submodule ℂ (FockN N)) ≤
      finrank ℂ (T ⊓ gradingWN N d : Submodule ℂ (FockN N))) : R ≤ T := by
  refine hR.trans (iSup_le fun d => ?_)
  rcases lt_or_ge d 0 with h | h
  · rw [gradingZN_of_neg h, inf_bot_eq]
    exact bot_le
  · rw [gradingZN_of_nonneg h]
    have h1 : T ⊓ gradingWN N d.toNat ≤ R ⊓ gradingWN N d.toNat := inf_le_inf_right _ hTR
    have := gradingWN_finiteDimensional N d.toNat
    have : FiniteDimensional ℂ (R ⊓ gradingWN N d.toNat : Submodule ℂ (FockN N)) :=
      Submodule.finiteDimensional_of_le inf_le_right
    rw [← Submodule.eq_of_le_of_finrank_le h1 (hd _)]
    exact inf_le_left

variable {n : ℕ} {ν : Fin (n + 2) → ℤ} (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)

/-! ## §2  The character with one label -/

include hν in
/-- **The character with one label**: the alternating sum for the labels `ν` and `0` gives the
graded dimensions of the degenerate module `T_ν` at `α = 0`. -/
theorem twoLabelCount_zero_right (d : ℕ) :
    twoLabelCount (labelWeight ν) (labelWeight (0 : Fin (n + 2) → ℤ)) d =
      finrank ℂ (degenerate 0 ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) := by
  obtain ⟨α, hκ, hE⟩ := exists_generic_parameter hν
  have hα : α + 1 ≠ 0 := fun h0 => hκ 0 (by rw [h0, Rat.cast_zero])
  rw [← finrank_twoLabelSub (hα := hα) hκ hν (fun _ _ _ => le_rfl) d,
    twoLabelSub_zero_right α hα n ν hν (degenerateModule_irreducible hν hα hE),
    finrank_degenerate_eq hα hE]

/-! ## §3  The first family -/

variable {α : ℂ} (hα : α + 1 ≠ 0) (hκ : ∀ x : ℚ, α + 1 ≠ x)

include hν in
theorem twoLabelSub_le_degenerate : (twoLabelSub α hα n ν 0).carrier ≤ degenerate α ν := by
  have h : ∀ p, p = momentum α ν →
      (Submodule'.generated (wFock α hα n p) 1).carrier ≤ degenerate α ν := by
    rintro _ rfl
    exact (degenerateSub α hα n ν).generated_le (one_mem_degenerate α hν)
  exact h _ (twoLabelMomentum_zero_right α ν)

include hν hκ

/-- **The vector `1` generates the joint kernel of the shifted screening operators**, for a dominant
weight `ν` at every irrational parameter: `T_ν = T_{ν,0}`. -/
theorem twoLabelSub_eq_degenerate : (twoLabelSub α hα n ν 0).carrier = degenerate α ν := by
  refine le_antisymm (twoLabelSub_le_degenerate hν hα)
    (le_of_finrank_le (twoLabelSub_le_degenerate hν hα) (degenerate_le_iSup hα ν) fun d => ?_)
  have h1 := finrank_twoLabelSub (hα := hα) hκ hν (ν' := 0) (fun _ _ _ => le_rfl) d
  rw [twoLabelCount_zero_right hν] at h1
  rw [finrank_degenerate_of_irrational hκ hν]
  exact_mod_cast h1.ge

/-- **The degenerate module `T_ν` of a dominant weight `ν` is irreducible at every irrational
parameter.** -/
theorem degenerateModule_irreducible_of_irrational : (degenerateModule α hα n ν).IsIrreducible := by
  have h : ∀ p, p = momentum α ν →
      (Submodule'.generated (wFock α hα n p) 1).toWeakModule.IsIrreducible →
        (Submodule'.generated (wFock α hα n p) 1).carrier = degenerate α ν →
          (degenerateModule α hα n ν).IsIrreducible := by
    rintro _ rfl h1 h2
    exact Submodule'.irreducible_congr (T := degenerateSub α hα n ν) h2 h1
  exact h _ (twoLabelMomentum_zero_right α ν)
    (twoLabelModule_irreducible_of_irrational (hα := hα) hκ hν (fun _ _ _ => le_rfl))
      (twoLabelSub_eq_degenerate hν hα hκ)

/-- **`T_{ν,0}` is the joint kernel `T_ν`, as a module of `W_N`**, at every irrational
parameter. -/
def twoLabelEquivDegenerate : (twoLabelModule α hα n ν 0).Equiv (degenerateModule α hα n ν) where
  toLinearEquiv := LinearEquiv.ofEq _ _ (twoLabelSub_eq_degenerate hν hα hκ)
  map_mode u m x := Subtype.ext (congrArg (fun p => mode ((wFock α hα n p).YM u) m x.1)
    (twoLabelMomentum_zero_right α ν))

/-! ## §4  The second family -/

/-- **The module `T^∨_ν` of the second family is irreducible at every irrational parameter**, for a
dominant weight `ν`. -/
theorem dualDegenerateModule_irreducible_of_irrational :
    (dualDegenerateModule α hα n ν).IsIrreducible :=
  dualDegenerateModule_irreducible α hα n
    (degenerateModule_irreducible_of_irrational hν (dualParam_ne hα) (dualParam_irrational hκ))

/-- **The vector `1` generates the joint kernel of the dual screening operators**, for a dominant
weight `ν` at every irrational parameter: `T^∨_ν = T_{0,ν}`. -/
theorem twoLabelSub_eq_dualDegenerate : (twoLabelSub α hα n 0 ν).carrier = dualDegenerate α ν :=
  twoLabelSub_zero_left α hα n ν hν (dualDegenerateModule_irreducible_of_irrational hν hα hκ)

end

end VOA.Miura
