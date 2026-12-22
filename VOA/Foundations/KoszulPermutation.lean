/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Foundations.Parity
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Koszul sign of a permutation

Let `q₀, …, q_{n-1}` be the parities of `n` homogeneous vectors.  When the vectors are rearranged,
every exchange of two odd vectors contributes a sign.  For a permutation `σ` the total sign is the
product over the inversions of `σ`,

  `ε(σ, q) = ∏_{i < j, σ i > σ j} ε(q_{σ i}, q_{σ j})`.

It is a cocycle, `ε(σ τ, q) = ε(τ, q ∘ σ) ε(σ, q)`.  It is `1` if all vectors are even and the sign
of the permutation if all vectors are odd.

## Main declarations

* `koszulPerm σ q` — the sign, with `koszulPerm_mul`, `koszulPerm_even`, `koszulPerm_odd`.
* `koszulPerm_swap_adj`, `koszulPerm_cycleRange_symm`, `koszulPerm_decomposeFin_symm` — its value
  for the exchange of two neighbours, for the permutation that moves one entry to the front, and
  for a permutation that fixes the first entry.
* `koszulPerm_update` — its dependence on the parity of one vector.
-/

open scoped BigOperators

namespace VOA

variable {n : ℕ}

/-- The Koszul sign of a permutation of vectors of parities `q`: the product of
`koszul (q (σ i)) (q (σ j))` over all inversions, that is, all `i < j` with `σ j < σ i`. -/
def koszulPerm (σ : Equiv.Perm (Fin n)) (q : Fin n → ZMod 2) : ℂ :=
  ∏ j, ∏ i ∈ Finset.Iio j, if σ j < σ i then koszul (q (σ i)) (q (σ j)) else 1

@[simp] theorem koszulPerm_one (q : Fin n → ZMod 2) : koszulPerm 1 q = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ hi =>
    ite_eq_right (Finset.mem_Iio.mp hi).not_gt

/-- There are no signs for even vectors. -/
@[simp] theorem koszulPerm_even (σ : Equiv.Perm (Fin n)) : koszulPerm σ (fun _ => 0) = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => by simp

/-- For odd vectors the Koszul sign is the sign of the permutation. -/
theorem koszulPerm_odd (σ : Equiv.Perm (Fin n)) :
    koszulPerm σ (fun _ => 1) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, koszulPerm]
  push_cast
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
  have hne : σ i ≠ σ j := σ.injective.ne (Finset.mem_Iio.mp hi).ne
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

theorem koszulPerm_ne_zero (σ : Equiv.Perm (Fin n)) (q : Fin n → ZMod 2) : koszulPerm σ q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun _ _ => by
    split_ifs <;> simp

private theorem koszulPerm_eq_prod_finPairsLT (σ : Equiv.Perm (Fin n)) (q : Fin n → ZMod 2) :
    koszulPerm σ q = ∏ x ∈ Equiv.Perm.finPairsLT n,
      if σ x.1 < σ x.2 then koszul (q (σ x.2)) (q (σ x.1)) else 1 := by
  rw [koszulPerm, Finset.prod_sigma']
  refine Finset.prod_congr ?_ fun _ _ => rfl
  simp [Finset.ext_iff, Equiv.Perm.mem_finPairsLT]

/-- **The Koszul sign is a cocycle.** -/
theorem koszulPerm_mul (σ τ : Equiv.Perm (Fin n)) (q : Fin n → ZMod 2) :
    koszulPerm (σ * τ) q = koszulPerm τ (q ∘ σ) * koszulPerm σ q := by
  -- Write the last factor as a product over the pairs `τ i`, `τ j`.
  have h := Finset.prod_nbij (Equiv.Perm.signBijAux τ) Equiv.Perm.signBijAux_mem
    Equiv.Perm.signBijAux_injOn Equiv.Perm.signBijAux_surj
    (g := fun x => if σ x.1 < σ x.2 then koszul (q (σ x.2)) (q (σ x.1)) else 1) fun _ _ => rfl
  rw [koszulPerm_eq_prod_finPairsLT σ, ← h, koszulPerm_eq_prod_finPairsLT,
    koszulPerm_eq_prod_finPairsLT, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hτ : τ x.2 ≠ τ x.1 := τ.injective.ne (Equiv.Perm.mem_finPairsLT.mp hx).ne
  have hσ : σ (τ x.2) ≠ σ (τ x.1) := σ.injective.ne hτ
  rcases lt_or_gt_of_ne hτ with h | h <;> rcases lt_or_gt_of_ne hσ with h' | h' <;>
    simp [Equiv.Perm.signBijAux, h, h', h.not_gt, h'.not_gt, koszul_comm]

/-- The exchange of two neighbours. -/
theorem koszulPerm_swap_adj (k : Fin n) (q : Fin (n + 1) → ZMod 2) :
    koszulPerm (Equiv.swap k.castSucc k.succ) q = koszul (q k.castSucc) (q k.succ) := by
  have hinv : ∀ i j : Fin (n + 1), i < j →
      (Equiv.swap k.castSucc k.succ j < Equiv.swap k.castSucc k.succ i ↔
        i = k.castSucc ∧ j = k.succ) := fun i j hij => by
    simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ] at hij ⊢
    split_ifs <;> simp_all <;> omega
  rw [koszulPerm, Finset.prod_eq_single k.succ, Finset.prod_eq_single k.castSucc]
  · rw [ite_eq_left ((hinv _ _ Fin.castSucc_lt_succ).mpr ⟨rfl, rfl⟩), Equiv.swap_apply_left,
      Equiv.swap_apply_right, koszul_comm]
  · exact fun i hi hne => ite_eq_right fun h =>
      hne ((hinv i _ (Finset.mem_Iio.mp hi)).mp h).1
  · exact fun h => absurd (Finset.mem_Iio.mpr Fin.castSucc_lt_succ) h
  · exact fun j _ hne => Finset.prod_eq_one fun i hi => ite_eq_right fun h =>
      hne ((hinv i j (Finset.mem_Iio.mp hi)).mp h).2
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem prod_Iio_eq_prod_ite (j : Fin n) (f : Fin n → ℂ) :
    ∏ i ∈ Finset.Iio j, f i = ∏ i, if i < j then f i else 1 := by
  rw [← Finset.prod_filter]
  exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

private theorem koszulPerm_eq_prod (σ : Equiv.Perm (Fin n)) (q : Fin n → ZMod 2) :
    koszulPerm σ q =
      ∏ j, ∏ i, if i < j then if σ j < σ i then koszul (q (σ i)) (q (σ j)) else 1 else 1 :=
  Finset.prod_congr rfl fun _ _ => prod_Iio_eq_prod_ite _ _

/-- A permutation that fixes the first entry. -/
theorem koszulPerm_decomposeFin_symm (τ : Equiv.Perm (Fin n)) (q : Fin (n + 1) → ZMod 2) :
    koszulPerm (Equiv.Perm.decomposeFin.symm (0, τ)) q = koszulPerm τ (fun i => q i.succ) := by
  simp [koszulPerm_eq_prod, Fin.prod_univ_succ]

/-- The permutation that moves the entry `i` to the front. -/
theorem koszulPerm_cycleRange_symm (i : Fin (n + 1)) (q : Fin (n + 1) → ZMod 2) :
    koszulPerm i.cycleRange.symm q = ∏ a ∈ Finset.Iio i, koszul (q i) (q a) := by
  rw [prod_Iio_eq_prod_ite, Fin.prod_univ_succAbove _ i, koszulPerm_eq_prod, Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, lt_irrefl,
    ite_false, Fin.not_lt_zero, Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff,
    Fin.succAbove_lt_succAbove_iff, one_mul, Finset.prod_const_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_eq_one fun k _ => ?_, mul_one]
  split_ifs with h₁ h₂
  · exact absurd h₂ h₁.not_gt
  · rfl
  · rfl

/-- The change of the sign when the parity of one vector changes.  Let an operator of parity `p`
act on the vector that the rearranged row has in position `j`.  Then it makes no difference whether
the vectors are rearranged first, or the operator acts first. -/
theorem koszulPerm_update (σ : Equiv.Perm (Fin n)) (q : Fin n → ZMod 2) (p : ZMod 2) (j : Fin n) :
    koszulPerm σ (Function.update q (σ j) (p + q (σ j))) *
        ∏ i ∈ Finset.Iio j, koszul p (q (σ i)) =
      koszulPerm σ q * ∏ a ∈ Finset.Iio (σ j), koszul p (q a) := by
  -- The factors in which the changed parity occurs.
  have h (b a : Fin n) :
      (if a < b then if σ b < σ a then
        koszul (Function.update q (σ j) (p + q (σ j)) (σ a))
          (Function.update q (σ j) (p + q (σ j)) (σ b)) else 1 else 1) =
      (if a < b then if σ b < σ a then koszul (q (σ a)) (q (σ b)) else 1 else 1) *
        ((if a = j then if j < b ∧ σ b < σ j then koszul p (q (σ b)) else 1 else 1) *
          if b = j then if a < j ∧ σ j < σ a then koszul p (q (σ a)) else 1 else 1) := by
    by_cases hab : a < b ∧ σ b < σ a
    · obtain ⟨hab, hσ⟩ := hab
      rw [ite_eq_left hab, ite_eq_left hσ, ite_eq_left hab, ite_eq_left hσ]
      rcases eq_or_ne a j with rfl | ha
      · have hb : b ≠ a := hab.ne'
        rw [Function.update_self, Function.update_of_ne (σ.injective.ne hb), koszul_add_left]
        simp [hab, hσ, hb, mul_comm]
      · rcases eq_or_ne b j with rfl | hb
        · rw [Function.update_self, Function.update_of_ne (σ.injective.ne ha), koszul_add_right]
          simp [hab, hσ, ha, koszul_comm p, mul_comm]
        · rw [Function.update_of_ne (σ.injective.ne ha), Function.update_of_ne (σ.injective.ne hb)]
          simp [ha, hb]
    · have h' (x : ℂ) : (if a < b then if σ b < σ a then x else 1 else 1) = 1 := by
        rw [← ite_and, ite_eq_right hab]
      rw [h', h']
      rcases eq_or_ne a j with rfl | ha
      · rw [ite_eq_right hab]
        rcases eq_or_ne b a with rfl | hb
        · simp
        · simp [hb]
      · rcases eq_or_ne b j with rfl | hb
        · simp [ha, hab]
        · simp [ha, hb]
  rw [koszulPerm_eq_prod, koszulPerm_eq_prod, prod_Iio_eq_prod_ite, prod_Iio_eq_prod_ite,
    ← Equiv.prod_comp σ fun a => if a < σ j then koszul p (q a) else 1]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.prod_comm (f := fun b a => if b = j then _ else _)]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with hi | rfl | hi
  · rcases lt_or_gt_of_ne (σ.injective.ne hi.ne) with hσ | hσ
    · simp [hi, hσ, hi.not_gt, hσ.not_gt]
    · simp [hi, hσ, hi.not_gt, hσ.not_gt]
  · simp
  · rcases lt_or_gt_of_ne (σ.injective.ne hi.ne') with hσ | hσ
    · simp [hi, hσ, hi.not_gt, hσ.not_gt]
    · simp [hi, hσ, hi.not_gt, hσ.not_gt]

end VOA
