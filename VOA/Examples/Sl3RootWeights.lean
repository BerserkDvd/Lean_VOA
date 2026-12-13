/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.AffineSl3Structure
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic

/-!
# Root-lattice weight spaces in an sl₃ representation

The coordinates (a,b) stand for aα₁+bα₂. We need only the positive cone
and impose no weight decomposition on the ambient representation.
-/

namespace VOA.AffineSl3.Weyl

open LieModule
noncomputable section
open LieAlgebra.SpecialLinear

local macro "root_bracket" : tactic =>
  `(tactic| (apply Subtype.ext
             ext i j
             fin_cases i <;> fin_cases j <;>
               norm_num [sl_bracket, Ring.lie_def, e1, e2, e12, f1, f2, f12,
                 Matrix.mul_apply, Fin.sum_univ_three, Matrix.single, Fin.reduceFinMk,
                 Fin.mk.injEq, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
                 show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]))

theorem e1_f2 : ⁅e1, f2⁆ = 0 := by root_bracket
theorem e2_f1 : ⁅e2, f1⁆ = 0 := by root_bracket
theorem e1_e12 : ⁅e1, e12⁆ = 0 := by root_bracket
theorem e2_e12 : ⁅e2, e12⁆ = 0 := by root_bracket
theorem f1_f12 : ⁅f1, f12⁆ = 0 := by root_bracket
theorem f2_f12 : ⁅f2, f12⁆ = 0 := by root_bracket
theorem e1_f12 : ⁅e1, f12⁆ = -f2 := by root_bracket
theorem e2_f12 : ⁅e2, f12⁆ = f1 := by root_bracket
theorem e12_f1 : ⁅e12, f1⁆ = -e2 := by root_bracket
theorem e12_f2 : ⁅e12, f2⁆ = e1 := by root_bracket

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule Sl3 M] [LieModule ℂ Sl3 M]

/-- The joint eigenspace of the two simple coroots. -/
def wt (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule Sl3 M]
    [LieModule ℂ Sl3 M] (a b : ℕ) : Submodule ℂ M where
  carrier := {v | ⁅h1, v⁆ = (2 * (a : ℂ) - b) • v ∧ ⁅h2, v⁆ = (2 * (b : ℂ) - a) • v}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨h, k⟩ ⟨p, q⟩
    simp [lie_add, h, k, p, q, smul_add]
  smul_mem' := by
    rintro c v ⟨h, k⟩
    simp [lie_smul, h, k, smul_comm c]

theorem e1_wt {a b : ℕ} {v : M} (h : v ∈ wt M a b) :
    ⁅e1, v⁆ ∈ wt M (a + 1) b := by
  have h₁ : ⁅h1, e1⁆ = (2 : ℂ) • e1 := by
    simpa [generator, weight1] using h1_generator 0
  have h₂ : ⁅h2, e1⁆ = (-1 : ℂ) • e1 := by
    simpa [generator, weight2] using h2_generator 0
  constructor
  · rw [leibniz_lie, h₁, smul_lie, h.1, lie_smul, ← add_smul]
    push_cast
    ring_nf
  · rw [leibniz_lie, h₂, smul_lie, h.2, lie_smul, ← add_smul]
    push_cast
    ring_nf

theorem e2_wt {a b : ℕ} {v : M} (h : v ∈ wt M a b) :
    ⁅e2, v⁆ ∈ wt M a (b + 1) := by
  have h₁ : ⁅h1, e2⁆ = (-1 : ℂ) • e2 := by
    simpa [generator, weight1] using h1_generator 1
  have h₂ : ⁅h2, e2⁆ = (2 : ℂ) • e2 := by
    simpa [generator, weight2] using h2_generator 1
  constructor
  · rw [leibniz_lie, h₁, smul_lie, h.1, lie_smul, ← add_smul]
    push_cast
    ring_nf
  · rw [leibniz_lie, h₂, smul_lie, h.2, lie_smul, ← add_smul]
    push_cast
    ring_nf

theorem e12_wt {a b : ℕ} {v : M} (h : v ∈ wt M a b) :
    ⁅e12, v⁆ ∈ wt M (a + 1) (b + 1) := by
  have h₁ : ⁅h1, e12⁆ = (1 : ℂ) • e12 := by
    simpa [generator, weight1] using h1_generator 2
  have h₂ : ⁅h2, e12⁆ = (1 : ℂ) • e12 := by
    simpa [generator, weight2] using h2_generator 2
  constructor
  · rw [leibniz_lie, h₁, smul_lie, h.1, lie_smul, ← add_smul]
    push_cast
    ring_nf
  · rw [leibniz_lie, h₂, smul_lie, h.2, lie_smul, ← add_smul]
    push_cast
    ring_nf

theorem f1_wt {a b : ℕ} {v : M} (h : v ∈ wt M (a + 1) b) :
    ⁅f1, v⁆ ∈ wt M a b := by
  have h₁ : ⁅h1, f1⁆ = (-2 : ℂ) • f1 := by
    simpa [generator, weight1] using h1_generator 3
  have h₂ : ⁅h2, f1⁆ = (1 : ℂ) • f1 := by
    simpa [generator, weight2] using h2_generator 3
  constructor
  · rw [leibniz_lie, h₁, smul_lie, h.1, lie_smul, ← add_smul]
    push_cast
    ring_nf
  · rw [leibniz_lie, h₂, smul_lie, h.2, lie_smul, ← add_smul]
    push_cast
    ring_nf

theorem f2_wt {a b : ℕ} {v : M} (h : v ∈ wt M a (b + 1)) :
    ⁅f2, v⁆ ∈ wt M a b := by
  have h₁ : ⁅h1, f2⁆ = (1 : ℂ) • f2 := by
    simpa [generator, weight1] using h1_generator 4
  have h₂ : ⁅h2, f2⁆ = (-2 : ℂ) • f2 := by
    simpa [generator, weight2] using h2_generator 4
  constructor
  · rw [leibniz_lie, h₁, smul_lie, h.1, lie_smul, ← add_smul]
    push_cast
    ring_nf
  · rw [leibniz_lie, h₂, smul_lie, h.2, lie_smul, ← add_smul]
    push_cast
    ring_nf

theorem f12_wt {a b : ℕ} {v : M} (h : v ∈ wt M (a + 1) (b + 1)) :
    ⁅f12, v⁆ ∈ wt M a b := by
  have h₁ : ⁅h1, f12⁆ = (-1 : ℂ) • f12 := by
    simpa [generator, weight1] using h1_generator 5
  have h₂ : ⁅h2, f12⁆ = (-1 : ℂ) • f12 := by
    simpa [generator, weight2] using h2_generator 5
  constructor
  · rw [leibniz_lie, h₁, smul_lie, h.1, lie_smul, ← add_smul]
    push_cast
    ring_nf
  · rw [leibniz_lie, h₂, smul_lie, h.2, lie_smul, ← add_smul]
    push_cast
    ring_nf

end
end VOA.AffineSl3.Weyl
