/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
/-
Non-vacuity witnesses for the Drinfeld–Sokolov reductions of the Weyl modules of affine `𝔰𝔩_N`
(audit probe; not part of `lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met.  The headlines are
instantiated here for every `N = n + 2` and all dominant weights.  The hypotheses on the level are
discharged; by `exists_irrep` there is a representation for every dominant weight:

* the concentration of the cohomology, the character of the reductions and their structure of a
  module of `W_N` at the level `ℓ = 0` (`concentrated_level_zero`, `character_level_zero`,
  `module_level_zero`), a rational level;
* the irreducibility of the modules with two labels, and the kernel of the screening operators, at
  the parameter `α = √2` (`irreducible_sqrt_two`, `screening_sqrt_two`);
* the joint kernels of the shifted screening operators as Miura images, at the level `ℓ = √2`
  (`joint_kernel_sqrt_two`).

The theorem `DSSln.weylReductionModule_of` has a hypothesis on the dimensions of a submodule of a
Fock module.  It is not verified here.

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/WeylModuleReductionNonVacuity.lean
-/
import Mathlib.NumberTheory.Real.Irrational
import VOA.Examples.DSSlnInducedInjective
import VOA.Examples.DSSlnWeylCharacter
import VOA.Examples.WNTwoLabelProducts

/-- `witness name := proof` declares `theorem name : type_of% proof := proof`, so that the
statement is exactly the instantiated headline. -/
local macro doc:(docComment)? "witness " n:ident " := " t:term : command =>
  `($[$doc]? theorem $n : type_of% $t := $t)

namespace VOA.WeylModuleReductionNonVacuity

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent TypeAWeyl
open LieAlgebra.SpecialLinear DSSln Miura
open Module (End)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An irreducible finite-dimensional representation of `𝔰𝔩_N` with a highest weight vector of
weight `μ`. -/
structure Irrep (n : ℕ) (μ : Fin (n + 2) → ℤ) where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℂ E]
  [finite : FiniteDimensional ℂ E]
  ρ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ E
  irreducible : (repAction ρ).Irreducible
  e : E
  highest : IsHighestVector ρ μ e

attribute [instance] Irrep.group Irrep.module Irrep.finite

/-- For every dominant weight there is one. -/
theorem exists_irrep {n : ℕ} {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) : Nonempty (Irrep n μ) := by
  obtain ⟨E, _, _, ρ, e, _, hρ, he⟩ := exists_irreducible_rep hμ
  exact ⟨⟨E, ρ, hρ, e, he⟩⟩

/-! ### The level zero -/

theorem level_zero_ne (n : ℕ) : (0 : ℂ) + (slD n).h ≠ 0 := by
  rw [slD_h, zero_add]
  exact_mod_cast Nat.succ_ne_zero (n + 1)

/-- **Witness** for `DSSln.weylCx_concentrated` at `ℓ = 0`. -/
witness concentrated_level_zero := fun {n : ℕ} {μ : Fin (n + 2) → ℤ} (F : Irrep n μ)
    (f : Fin (n + 2) → ℕ) =>
  weylCx_concentrated n 0 (level_zero_ne n) F.irreducible f

/-- **Witness** for `DSSln.weylReduction_character` at `ℓ = 0`. -/
witness character_level_zero := fun {n : ℕ} {μ ν : Fin (n + 2) → ℤ} (F : Irrep n μ)
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) =>
  weylReduction_character n 0 (level_zero_ne n) F.highest F.irreducible hν

/-- **Witness** for `DSSln.weylReductionModule` at `ℓ = 0`: the reduction as a module of `W_N` at the
parameter `α = N − 1`. -/
def module_level_zero {n : ℕ} {μ ν : Fin (n + 2) → ℤ} (F : Irrep n μ)
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) :
    WeakModule (wN (0 + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n 0 (level_zero_ne n)) n)
      (WeylReduction n 0 (level_zero_ne n) F.irreducible ν) :=
  weylReductionModule n 0 (level_zero_ne n) F.irreducible hν

/-! ### The irrational number `√2` -/

theorem sqrt_two_irrational (q : ℚ) : ((√2 : ℝ) : ℂ) ≠ q := fun h =>
  irrational_sqrt_two ⟨q, by exact_mod_cast h.symm⟩

theorem parameter_irrational (q : ℚ) : ((√2 : ℝ) : ℂ) + 1 ≠ q := fun h =>
  sqrt_two_irrational (q - 1) (by rw [Rat.cast_sub, Rat.cast_one, ← h, add_sub_cancel_right])

theorem parameter_ne : ((√2 : ℝ) : ℂ) + 1 ≠ 0 := fun h =>
  parameter_irrational 0 (by rw [h, Rat.cast_zero])

/-- **Witness** for `Miura.twoLabelModule_irreducible_of_irrational` at `α = √2`. -/
witness irreducible_sqrt_two := fun {n : ℕ} {ν μ : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) =>
  twoLabelModule_irreducible_of_irrational (hα := parameter_ne) parameter_irrational hν hμ

/-- **Witness** for `Miura.screeningKernel_eq_wSubmodule_of_irrational` at `α = √2`. -/
witness screening_sqrt_two := fun (n d : ℕ) =>
  screeningKernel_eq_wSubmodule_of_irrational (n := n) (hα := parameter_ne) parameter_irrational d

theorem level_ne' (n : ℕ) : ((√2 : ℝ) : ℂ) + ((n + 2 : ℕ) : ℂ) ≠ 0 := fun h =>
  sqrt_two_irrational (-((n + 2 : ℕ) : ℚ)) (by
    push_cast at h ⊢
    linear_combination h)

theorem level_ne (n : ℕ) : ((√2 : ℝ) : ℂ) + (slD n).h ≠ 0 := by
  have h := level_ne' n
  rw [slD_h]
  push_cast at h
  exact h

/-- **Witness** for `DSSln.Data.Stress.exists_closed_of_degenerate`, for the complex of
`V^ℓ(𝔰𝔩_N)` at `ℓ = √2`. -/
witness joint_kernel_sqrt_two := fun {n : ℕ} {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    {P : HeisenbergN.FockN (n + 2)}
    (hP : P ∈ degenerate (((√2 : ℝ) : ℂ) + ((n + 2 : ℕ) : ℂ) - 1) ν) =>
  (dsData_stress n _ (level_ne n)).exists_closed_of_degenerate (dsData_free n _ (level_ne n))
    (Nat.succ_ne_zero _) sqrt_two_irrational (charModes_eq hν) hP

end

end VOA.WeylModuleReductionNonVacuity

#print axioms VOA.WeylModuleReductionNonVacuity.exists_irrep
#print axioms VOA.WeylModuleReductionNonVacuity.concentrated_level_zero
#print axioms VOA.WeylModuleReductionNonVacuity.character_level_zero
#print axioms VOA.WeylModuleReductionNonVacuity.module_level_zero
#print axioms VOA.WeylModuleReductionNonVacuity.irreducible_sqrt_two
#print axioms VOA.WeylModuleReductionNonVacuity.screening_sqrt_two
#print axioms VOA.WeylModuleReductionNonVacuity.joint_kernel_sqrt_two
