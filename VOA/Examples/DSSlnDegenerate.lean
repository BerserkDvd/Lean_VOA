/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNJointKernel

/-!
# The degenerate modules of `W_N` by the Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)`

Let `N = n + 2`, let `ℓ + N ≠ 0`, and let `ν : Fin N → ℤ` be a dominant weight, `ν_a ≥ ν_{a+1}`.  On
the complex `V^ℓ(𝔰𝔩_N) ⊗ (bc)^{N(N−1)/2}` of the principal Drinfeld–Sokolov reduction take the
differential

  `Q₀ + ∑_r c^{r,r+1}₍f_r₎`,  `f_r = ν_{N−2−r} − ν_{N−1−r} ≥ 0`,

where `Q₀` is the differential of the zero character; for `ν = 0` it is the differential of the
reduction.  Its cohomology in ghost number zero is the *reduction with the shifted character*
(`DSSln.ShiftedReduction`).  At every level `ℓ ≠ −N` it is a module of the reduction, that is of
`W_N` at `α = ℓ + N − 1` (`shiftedReductionModule`): the closed states of the complex act by their
modes twisted by the spectral flow of `∑_t ν_{N−1−t} Ĵ_tt`.

**Theorem** (`DSSln.shiftedReductionModule_irreducible_and_equiv`).  At every irrational level `ℓ`
this module is irreducible and isomorphic to the degenerate module `T_ν` of `Examples.WNDegenerate`,
and the class of the vacuum is its highest weight vector.

This is the case of a one-dimensional bottom of the general statement on induced modules
(`Examples.DSSlnInducedModule`), with the irreducibility of `T_ν` (`Examples.WNJointKernel`) and its
dimensions (`Examples.DSSlnShiftedCount`).  In the notation of `Examples.DSSlnWeylReduction` it is
the reduction of the Weyl module of the trivial representation.

## Main declarations

* `DSSln.ShiftedReduction`, `shiftedVacuum`.
* **`shiftedReductionModule`**, `shiftedReductionModule_mode`,
  **`shiftedReductionModule_irreducible_and_equiv`**.

## References
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura WeakModule
open scoped TensorProduct
open Module (End finrank)

noncomputable section

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)

/-! ## §1  The reduction with a shifted character -/

variable (ν : Fin (n + 2) → ℤ)

/-- **The Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` with the character shifted by a weight** `ν`:
the cohomology in ghost number zero of the complex of `V^ℓ(𝔰𝔩_N)` with the differential
`Q₀ + ∑_r c^{r,r+1}₍f_r₎`, `f_r = ν_{N−2−r} − ν_{N−1−r}`, for a dominant weight `ν`. -/
def ShiftedReduction : Type := (dsData n ℓ hℓ).self.CohX (charModes ν)

instance : AddCommGroup (ShiftedReduction n ℓ hℓ ν) :=
  inferInstanceAs (AddCommGroup ((dsData n ℓ hℓ).self.CohX (charModes ν)))

instance : Module ℂ (ShiftedReduction n ℓ hℓ ν) :=
  inferInstanceAs (Module ℂ ((dsData n ℓ hℓ).self.CohX (charModes ν)))

/-- The class of the vacuum of the complex. -/
def shiftedVacuum : ShiftedReduction n ℓ hℓ ν :=
  (dsData n ℓ hℓ).self.cohMk (charModes ν) ⟨(dsSVA n ℓ hℓ).vacuum,
    (dsData n ℓ hℓ).self_space_eq_top ▸ Submodule.mem_top,
      (Data.vacuum_mem_hatClosed (D := dsData n ℓ hℓ) (charModes ν)).2⟩

variable {ν} (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)

/-- **The reduction with the shifted character as a module of `W_N`** at `α = ℓ + N − 1`, at every
level `ℓ ≠ −N`: the states of `W_N`, as classes of closed states of the complex, act by their modes,
twisted by the spectral flow of the weight (`shiftedReductionModule_mode`). -/
def shiftedReductionModule :
    WeakModule (wN (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n) (ShiftedReduction n ℓ hℓ ν) :=
  (dsData n ℓ hℓ).self.reductionModule
    (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) ν) (dsData_free n ℓ hℓ)
    (charModes_eq hν) (alpha_ne n ℓ hℓ) (Nat.succ_ne_zero _)

theorem shiftedReductionModule_mode (a : (dsData n ℓ hℓ).CohZero 1 fun _ => 0) (m : ℤ)
    (v : ShiftedReduction n ℓ hℓ ν) :
    mode ((shiftedReductionModule n ℓ hℓ hν).YM (reductionToW n ℓ hℓ a)) m v =
      (dsData n ℓ hℓ).self.twAct
        (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) ν) (dsData_free n ℓ hℓ)
        (charModes_eq hν) m a v :=
  (dsData n ℓ hℓ).self.reductionModule_mode
    (Data.liNilpotent_rev (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) ν) (dsData_free n ℓ hℓ)
    (charModes_eq hν) (alpha_ne n ℓ hℓ) (Nat.succ_ne_zero _) a m v

/-! ## §2  The comparison with the free fields -/

/-- **The degenerate modules of `W_N` by the Drinfeld–Sokolov reduction.**  Let `ν` be a dominant
integral weight and let the level `ℓ` be irrational.  Then the reduction of `V^ℓ(𝔰𝔩_N)` with the
character shifted by `ν` is an irreducible module of `W_N`, isomorphic to the degenerate module
`T_ν` at the parameter `α = ℓ + N − 1`, with the class of the vacuum as the highest weight vector
`1`. -/
theorem shiftedReductionModule_irreducible_and_equiv (hirr : ∀ q : ℚ, ℓ ≠ q) :
    (shiftedReductionModule n ℓ hℓ hν).IsIrreducible ∧
      ∃ e : (shiftedReductionModule n ℓ hℓ hν).Equiv
          (degenerateModule (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) n ν),
        ((e.toLinearEquiv (shiftedVacuum n ℓ hℓ ν) :
          degenerate (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν) : FockN (n + 2)) = 1 := by
  have hF := dsData_free n ℓ hℓ
  have hS := dsData_stress n ℓ hℓ
  have hα := alpha_ne n ℓ hℓ
  have hdim : ∀ d : ℕ, Nat.card {p : Unit × (KerSlot (charModes ν) →₀ ℕ) //
      closedDeg (charModes ν) (fun _ => 0) p = d} ≤
        finrank ℂ ((degenerateSub _ hα n ν).carrier ⊓ gradingWN (n + 2) d :
          Submodule ℂ (FockN (n + 2))) := fun d =>
    (Data.card_closedDeg_unit (charModes ν) d).trans (Data.card_kerSlot hS hF hα hν hirr d) |>.le
  obtain ⟨h1, e, h2⟩ := (dsData n ℓ hℓ).self_weights.irreducible_and_equiv
    ((dsData n ℓ hℓ).self_weightBasis (charModes ν) _) rfl hF hS (Data.liNilpotent_rev hS hF ν)
    (charModes_eq hν) hα (P := momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν)
    (fun t => Finset.sum_eq_zero fun a _ => by rw [sub_self, mul_zero])
    (degenerateSub _ hα n ν) (one_mem_degenerate _ hν)
    (degenerateModule_irreducible_of_irrational hν hα (alpha_irrational n hirr)) hdim
  refine ⟨h1, e, Eq.trans (congrArg (fun v => ((e.toLinearEquiv v :
    degenerate (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν) : FockN (n + 2))) ?_) h2⟩
  refine congrArg ((dsData n ℓ hℓ).self.cohMk (charModes ν)) (Subtype.ext ?_)
  change (dsSVA n ℓ hℓ).vacuum = (Data.selfBasis () : ℂ) • (dsSVA n ℓ hℓ).vacuum
  rw [Data.selfBasis, Module.Basis.singleton_apply, one_smul]

end

end VOA.DSSln
