/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.VirasoroVector

/-!
# A Heisenberg current gives a Virasoro vector of central charge one

Only the singular products of the current are needed. There is no assumption
about the ambient stress tensor, primarity or a choice of representation.
-/

namespace VOA

open VertexOperatorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {h : V} {k : ℂ}

/-- The quadratic stress tensor of a current at nonzero level. -/
noncomputable def heisenbergTensor (W : VertexOperatorAlgebra V) (h : V) (k : ℂ) : V :=
  (1 / (2 * k)) • W.smul h (-1) h

/-- The only singular product of the current with its stress tensor is the double pole. -/
theorem current_smul_heisenbergTensor (hk : k ≠ 0)
    (hh : ∀ i : ℤ, 0 ≤ i → W.smul h i h = if i = 1 then k • W.vacuum else 0)
    (n : ℤ) (hn : 0 ≤ n) :
    W.smul h n (heisenbergTensor W h k) = if n = 1 then h else 0 := by
  have e := W.commutator_of_support h h h n (-1) {1} (fun i hi he => by
    rw [hh i hi, ite_eq_right (show i ≠ 1 by simpa using he)])
  rw [Finset.sum_singleton, hh 1 zero_le_one, ite_eq_left rfl,
    PreVertexAlgebra.smul_smul_left, PreVertexAlgebra.smul_vacuum_left, hh n hn] at e
  rw [heisenbergTensor, PreVertexAlgebra.smul_smul_right, sub_eq_iff_eq_add.mp e]
  by_cases he : n = 1
  · subst n
    rw [ite_eq_left rfl, show (1 : ℤ) + -1 - 1 = -1 by decide, ite_eq_left rfl,
      PreVertexAlgebra.smul_smul_right, PreVertexAlgebra.smul_vacuum_neg_one,
      show cbz 1 1 = 1 by simp [cbz, gBinom], one_smul, ← two_smul ℂ, smul_smul,
      smul_smul, one_div, mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hk), one_smul,
      ite_eq_left rfl]
  · rw [ite_eq_right he, ite_eq_right (by omega : n + -1 - 1 ≠ -1)]
    simp [he]

/-- Jacobi evaluates the commutator with the creation mode directly. -/
theorem heisenbergTensor_creation (hk : k ≠ 0)
    (hh : ∀ i : ℤ, 0 ≤ i → W.smul h i h = if i = 1 then k • W.vacuum else 0)
    (n : ℤ) (x : V) :
    W.smul (heisenbergTensor W h k) n (W.smul h (-1) x) =
      W.smul h (-1) (W.smul (heisenbergTensor W h k) n x) + W.smul h (n - 2) x := by
  have e := W.commutator_of_support h (heisenbergTensor W h k) x (-1) n {1} (fun i hi he => by
    rw [current_smul_heisenbergTensor hk hh i hi, ite_eq_right (show i ≠ 1 by simpa using he)])
  rw [Finset.sum_singleton, current_smul_heisenbergTensor hk hh 1 zero_le_one, ite_eq_left rfl,
    show cbz (-1) 1 = -1 by simp [cbz, gBinom], neg_one_smul,
    show (-1 : ℤ) + n - 1 = n - 2 by ring] at e
  rw [← sub_neg_eq_add, ← e, sub_sub_cancel]

/-- The quadratic Sugawara construction in rank one, on the entire ambient VOA. -/
theorem heisenbergTensor_virasoro (hk : k ≠ 0)
    (hh : ∀ i : ℤ, 0 ≤ i → W.smul h i h = if i = 1 then k • W.vacuum else 0) :
    IsVirasoroVector W (heisenbergTensor W h k) 1 := by
  let d := heisenbergTensor W h k
  have e (i : ℤ) (hi : 0 ≤ i) : W.smul d i d =
      (1 / (2 * k)) • (W.smul h (-1) (W.smul h (i - 2) W.vacuum) + W.smul h (i - 2) h) := by
    have eh := heisenbergTensor_creation hk hh i W.vacuum
    rw [PreVertexAlgebra.smul_vacuum_neg_one, W.smul_vacuum_nonneg _ hi,
      PreVertexAlgebra.smul_zero_right, zero_add] at eh
    change W.smul d i ((1 / (2 * k)) • W.smul h (-1) h) = _
    rw [PreVertexAlgebra.smul_smul_right, heisenbergTensor_creation hk hh, eh]
  have pos (i : ℤ) (hi : 2 ≤ i) : W.smul d i d =
      (1 / (2 * k)) • (if i - 2 = 1 then k • W.vacuum else 0) := by
    rw [e i (by omega), W.smul_vacuum_nonneg _ (by omega), PreVertexAlgebra.smul_zero_right,
      zero_add, hh _ (by omega)]
  apply IsVirasoroVector.of_products
  · rw [e 0 le_rfl]
    have ht := W.L_neg_one_deriv h h (-1)
    rw [← W.T_eq_Lneg1, W.smul_T_apply, neg_neg, one_smul] at ht
    change _ = W.toPreVertexAlgebra.T ((1 / (2 * k)) • W.smul h (-1) h)
    rw [map_smul, sub_eq_iff_eq_add.mp ht, add_comm]
    rfl
  · rw [e 1 zero_le_one, show (1 : ℤ) - 2 = -1 by decide, PreVertexAlgebra.smul_vacuum_neg_one,
      heisenbergTensor]
    module
  · rw [pos 2 le_rfl, ite_eq_right (by decide), smul_zero]
  · rw [pos 3 (by decide), ite_eq_left (by decide), smul_smul]
    congr 1
    field_simp
  · intro i hi
    rw [pos i (by omega), ite_eq_right (by omega), smul_zero]

end VOA
