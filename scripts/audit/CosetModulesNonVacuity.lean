/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
/-
Non-vacuity witnesses for the coset construction of the modules of `W_N` and its comparison with the
Drinfeld–Sokolov reductions (audit probe; not part of `lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met.  The headlines assume
an irrational level, irreducible representations of given highest weights, and a relation between the
sums of the entries of the weights.  They are instantiated here at the level `√2`, for every
`N = n + 2`, all dominant weights and all spectral flows of `L₁(𝔰𝔩_N)`.  The hypotheses on the level
are discharged; by `exists_irrep` there is a representation for every dominant weight, and for given
`λ` and `μ` the weight `w = μ − λ` satisfies the condition on the sums:

* the coset construction and the decomposition (`coset_sqrt_two`, `decomposition_sqrt_two`);
* the joint kernels (`joint_kernel_sqrt_two`);
* the reductions of the Weyl modules (`reduction_sqrt_two`);
* the comparison of the two constructions, and duality (`comparison_sqrt_two`, `duality_sqrt_two`).

For `N = 3`, `λ = w = ω₁` and `μ = ω₂` the coset construction, the comparison and duality are stated
without any hypothesis (`coset_sl_three`, `comparison_sl_three`, `duality_sl_three`).

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/CosetModulesNonVacuity.lean
-/
import Mathlib.NumberTheory.Real.Irrational
import VOA.Examples.DSSlnWeylDuality
import VOA.Examples.TypeACosetTwoLabelReduction
import VOA.Examples.WNDualCharacter

/-- `witness name := proof` declares `theorem name : type_of% proof := proof`, so that the
statement is exactly the instantiated headline. -/
local macro doc:(docComment)? "witness " n:ident " := " t:term : command =>
  `($[$doc]? theorem $n : type_of% $t := $t)

namespace VOA.CosetModulesNonVacuity

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent TypeAWeyl
open AffineGeneral.MatrixCurrent.TraceFactor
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

/-- A choice for the dominant weights with a given sum of entries. -/
def rep {n : ℕ} {w : Fin (n + 2) → ℤ} (μ : DominantWeight w) : Irrep n μ.1 :=
  (exists_irrep μ.2.1).some

theorem sqrt_two_irrational (q : ℚ) : ((√2 : ℝ) : ℂ) ≠ q := fun h =>
  irrational_sqrt_two ⟨q, by exact_mod_cast h.symm⟩

/-- The level `√2` of the coset. -/
def level (n : ℕ) : TraceLevel n := (nonrational_basis n sqrt_two_irrational).choose

theorem level_val (n : ℕ) : (level n).val = ((√2 : ℝ) : ℂ) :=
  (nonrational_basis n sqrt_two_irrational).choose_spec.1

theorem level_irrational (n : ℕ) (q : ℚ) : (level n).val ≠ q :=
  level_val n ▸ sqrt_two_irrational q

/-- **Witness** for `DSSln.nonempty_cosetWeylEquiv` and `DSSln.cosetWeylMultModule_irreducible` at
`k = √2`. -/
theorem coset_sqrt_two {n : ℕ} {lam μ : Fin (n + 2) → ℤ} (w : Fin (n + 2) → ℤ) (F : Irrep n lam)
    (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) :
    (cosetWeylMultModule (level n) w μ F.irreducible).IsIrreducible ∧
      Nonempty ((cosetWeylMultModule (level n) w μ F.irreducible).Equiv
        (cosetTwoLabel (level_irrational n) (dualWeight μ) (dualWeight lam))) :=
  ⟨cosetWeylMultModule_irreducible (level n) w F.irreducible (level_irrational n) F.highest hμ hdom,
    nonempty_cosetWeylEquiv (level n) w F.irreducible (level_irrational n) F.highest hμ hdom⟩

/-- **Witness** for `DSSln.exists_cosetWeylDecomposition` at `k = √2`. -/
witness decomposition_sqrt_two := fun {n : ℕ} {lam : Fin (n + 2) → ℤ} (w : Fin (n + 2) → ℤ)
    (F : Irrep n lam) =>
  exists_cosetWeylDecomposition (level n) w F.irreducible lam (level_irrational n)
    (fun μ : DominantWeight (lam + w) => (rep μ).ρ) F.highest (fun μ => (rep μ).irreducible)
    fun μ => (rep μ).highest

/-! ### The joint kernels -/

theorem parameter_irrational (q : ℚ) : ((√2 : ℝ) : ℂ) + 1 ≠ q := fun h =>
  sqrt_two_irrational (q - 1) (by rw [Rat.cast_sub, Rat.cast_one, ← h, add_sub_cancel_right])

theorem parameter_ne : ((√2 : ℝ) : ℂ) + 1 ≠ 0 := fun h =>
  parameter_irrational 0 (by rw [h, Rat.cast_zero])

/-- **Witness** for `Miura.degenerateModule_irreducible_of_irrational` at `α = √2`. -/
witness joint_kernel_sqrt_two := fun {n : ℕ} {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) =>
  degenerateModule_irreducible_of_irrational hν parameter_ne parameter_irrational

/-! ### The Drinfeld–Sokolov reduction -/

theorem reduction_level_ne' (n : ℕ) : ((√2 : ℝ) : ℂ) + ((n + 2 : ℕ) : ℂ) ≠ 0 := fun h =>
  sqrt_two_irrational (-((n + 2 : ℕ) : ℚ)) (by
    push_cast at h ⊢
    linear_combination h)

theorem reduction_level_ne (n : ℕ) : ((√2 : ℝ) : ℂ) + (slD n).h ≠ 0 := by
  have h := reduction_level_ne' n
  rw [slD_h]
  push_cast at h
  exact h

/-- **Witness** for `DSSln.weylReductionModule_twoLabel` at `ℓ = √2`. -/
witness reduction_sqrt_two := fun {n : ℕ} {μ ν : Fin (n + 2) → ℤ} (F : Irrep n μ)
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) =>
  weylReductionModule_twoLabel n _ (reduction_level_ne n) F.irreducible F.highest
    sqrt_two_irrational hν

/-- The level `ℓ = α + 1 − N` of the reduction for the coset at `k = √2`. -/
def reductionLevel (n : ℕ) : ℂ := cosetAlpha (level n) + 1 - ((n + 2 : ℕ) : ℂ)

theorem reductionLevel_ne (n : ℕ) : reductionLevel n + (slD n).h ≠ 0 := by
  rw [reductionLevel, slD_h]
  push_cast
  simpa using cosetAlpha_ne (level n)

/-- `(ℓ + N)(k + N + 1) = k + N`. -/
theorem reductionLevel_rel (n : ℕ) : (reductionLevel n + ((n + 2 : ℕ) : ℂ)) *
    ((level n).val + ((n + 2 : ℕ) : ℂ) + 1) = (level n).val + ((n + 2 : ℕ) : ℂ) := by
  rw [reductionLevel, sub_add_cancel]
  exact cosetAlpha_rel (level n)

/-- **Witness** for `DSSln.exists_multiplicity_equiv_weylReduction` at `k = √2`. -/
witness comparison_sqrt_two := fun {n : ℕ} {lam μ : Fin (n + 2) → ℤ} (w : Fin (n + 2) → ℤ)
    (F : Irrep n lam) (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r) =>
  exists_multiplicity_equiv_weylReduction (level n) w (reductionLevel n) (reductionLevel_ne n)
    (reductionLevel_rel n) F.irreducible F.highest (level_irrational n) hμ hdom

/-- The level dual to `√2`. -/
def dualLevel (n : ℕ) : ℂ := (((√2 : ℝ) : ℂ) + ((n + 2 : ℕ) : ℂ))⁻¹ - ((n + 2 : ℕ) : ℂ)

theorem dualLevel_rel (n : ℕ) : (((√2 : ℝ) : ℂ) + ((n + 2 : ℕ) : ℂ)) *
    (dualLevel n + ((n + 2 : ℕ) : ℂ)) = 1 := by
  rw [dualLevel, sub_add_cancel]
  exact mul_inv_cancel₀ (reduction_level_ne' n)

theorem dualLevel_ne (n : ℕ) : dualLevel n + (slD n).h ≠ 0 := fun h => by
  have h1 := dualLevel_rel n
  rw [slD_h] at h
  push_cast at h h1
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- **Witness** for `DSSln.exists_weylReduction_duality` at `ℓ = √2`. -/
witness duality_sqrt_two := fun {n : ℕ} {lam μ : Fin (n + 2) → ℤ} (F : Irrep n lam)
    (G : Irrep n μ) =>
  exists_weylReduction_duality _ (dualLevel n) (reduction_level_ne n) (dualLevel_ne n)
    (dualLevel_rel n) F.irreducible F.highest G.irreducible G.highest sqrt_two_irrational

/-! ### A closed instance for `𝔰𝔩₃` -/

/-- The first fundamental weight of `𝔰𝔩₃`. -/
def omega₁ : Fin (1 + 2) → ℤ := ![1, 0, 0]

/-- The second fundamental weight of `𝔰𝔩₃`. -/
def omega₂ : Fin (1 + 2) → ℤ := ![1, 1, 0]

theorem omega₁_dominant : ∀ r s : Fin (1 + 2), r < s → omega₁ s ≤ omega₁ r := by decide

theorem omega₂_dominant : ∀ r s : Fin (1 + 2), r < s → omega₂ s ≤ omega₂ r := by decide

theorem omega_sum : ∑ i, omega₂ i = ∑ i, omega₁ i + ∑ i, omega₁ i := by decide

/-- Representations with the highest weights `ω₁` and `ω₂`. -/
def F₁ : Irrep 1 omega₁ := (exists_irrep omega₁_dominant).some

@[inherit_doc F₁]
def F₂ : Irrep 1 omega₂ := (exists_irrep omega₂_dominant).some

/-- The coset construction for `N = 3`, `λ = w = ω₁`, `μ = ω₂`, at `k = √2`. -/
witness coset_sl_three := coset_sqrt_two omega₁ F₁ omega_sum omega₂_dominant

/-- The comparison for `N = 3`, `λ = w = ω₁`, `μ = ω₂`, at `k = √2`. -/
witness comparison_sl_three := comparison_sqrt_two omega₁ F₁ omega_sum omega₂_dominant

/-- Duality for `N = 3`, `λ = ω₁`, `μ = ω₂`, at `ℓ = √2`. -/
witness duality_sl_three := duality_sqrt_two F₁ F₂

end

end VOA.CosetModulesNonVacuity

#print axioms VOA.CosetModulesNonVacuity.exists_irrep
#print axioms VOA.CosetModulesNonVacuity.coset_sqrt_two
#print axioms VOA.CosetModulesNonVacuity.decomposition_sqrt_two
#print axioms VOA.CosetModulesNonVacuity.joint_kernel_sqrt_two
#print axioms VOA.CosetModulesNonVacuity.reduction_sqrt_two
#print axioms VOA.CosetModulesNonVacuity.comparison_sqrt_two
#print axioms VOA.CosetModulesNonVacuity.duality_sqrt_two
#print axioms VOA.CosetModulesNonVacuity.coset_sl_three
#print axioms VOA.CosetModulesNonVacuity.comparison_sl_three
#print axioms VOA.CosetModulesNonVacuity.duality_sl_three
