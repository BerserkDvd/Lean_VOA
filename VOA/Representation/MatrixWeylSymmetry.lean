/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.GroupTheory.Perm.Sign
import VOA.Representation.MatrixAction

/-!
# The multiplicities of the weights are symmetric

On a finite-dimensional space on which the matrix units `E_ij` of `𝔤𝔩_n` act, the dimension of the
space of the vectors of weight `w ∈ ℤⁿ` does not change if the entries of `w` are permuted
(`Action.Stable.finrank_space_perm`).

For a transposition of two indices `i, j` this is the representation theory of the subalgebra `𝔰𝔩₂`
of `E_ij, E_ji`: if `w_i − w_j = m ≥ 0`, the power `E_ji^m` maps the vectors of weight `w` to those
of the transposed weight, and it is injective (`Action.eq_zero_of_pow`), by the formula for
`E_ij E_ji^k` (`Action.E_pow_comm`).

## Main declarations

* `Action.pow_mem_space`, `Action.E_pow_comm`, `Action.eq_zero_of_pow`.
* **`Action.Stable.finrank_space_perm`**.
-/

namespace VOA.TypeAWeyl.Action

open Finset Equiv
open Module (End finrank)

noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M} {G : Submodule ℂ M}

theorem pow_succ_apply (T : End ℂ M) (k : ℕ) (v : M) : T ((T ^ k) v) = (T ^ (k + 1)) v := by
  rw [pow_succ', End.mul_apply]

/-- The weights along a root. -/
theorem pow_mem_space (h : A.Stable G) {w : Fin n → ℤ} {v : M} (hv : v ∈ A.space G w) (i j : Fin n)
    (m : ℕ) : ((A.E i j) ^ m) v ∈ A.space G (w + (m : ℤ) • root i j) := by
  induction m with
  | zero => rwa [pow_zero, Nat.cast_zero, zero_smul, add_zero]
  | succ m ih =>
    rw [pow_succ', End.mul_apply]
    have h1 := h.move i j ih
    rwa [add_assoc, ← add_one_zsmul, ← Nat.cast_succ] at h1

/-- `E_ij E_ji^{k+1} v = E_ji^{k+1} E_ij v + (k + 1)(w_i − w_j − k) E_ji^k v` for a vector `v` of
weight `w`. -/
theorem E_pow_comm (h : A.Stable G) {i j : Fin n} (hij : i ≠ j) {w : Fin n → ℤ} {v : M}
    (hv : v ∈ A.space G w) (k : ℕ) :
    A.E i j (((A.E j i) ^ (k + 1)) v) = ((A.E j i) ^ (k + 1)) (A.E i j v) +
      (((k : ℂ) + 1) * ((w i : ℂ) - w j - k)) • ((A.E j i) ^ k) v := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_zero, A.comm i j j i v, ite_eq_left rfl, ite_eq_left rfl, hv.2, hv.2,
      ← sub_smul, End.one_apply]
    norm_num
  | succ k ih =>
    have h1 := pow_mem_space h hv j i (k + 1)
    rw [← pow_succ_apply _ (k + 1), A.comm i j j i, ih, ite_eq_left rfl, ite_eq_left rfl,
      h1.2, h1.2, map_add, map_smul, pow_succ_apply, pow_succ_apply, add_assoc, ← sub_smul,
      ← add_smul, ← pow_succ_apply _ (k + 1)]
    congr 2
    have e1 : (w + ((k + 1 : ℕ) : ℤ) • root j i) i = w i - (k + 1) := by
      simp [root, hij]
      ring
    have e2 : (w + ((k + 1 : ℕ) : ℤ) • root j i) j = w j + (k + 1) := by
      simp [root, hij.symm]
    rw [e1, e2]
    push_cast
    ring

/-- **The powers of a lowering operator are injective** on a weight space, up to the reflected
weight. -/
theorem eq_zero_of_pow (h : A.Stable G) {i j : Fin n} (hij : i ≠ j) :
    ∀ (a : ℕ) {w : Fin n → ℤ} {v : M}, v ∈ A.space G w → ((A.E i j) ^ a) v = 0 →
      ∀ k : ℕ, (k : ℤ) ≤ w i - w j → ((A.E j i) ^ k) v = 0 → v = 0 := by
  intro a
  induction a with
  | zero => exact fun _ h0 _ _ _ => h0
  | succ a ih =>
    intro w v hv ha k
    induction k with
    | zero => exact fun _ h0 => h0
    | succ k ihk =>
      intro hk h0
      have h1 := E_pow_comm h hij hv k
      rw [h0, map_zero] at h1
      have hc : ((k : ℂ) + 1) * ((w i : ℂ) - w j - k) ≠ 0 := by
        refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) ?_
        have h2 : (w i - w j - k : ℤ) ≠ 0 := by
          push_cast at hk
          omega
        exact_mod_cast h2
      have hy : A.E i j v = 0 := by
        refine ih (h.move i j hv) (by rwa [← End.mul_apply, ← pow_succ]) (k + 2) ?_ ?_
        · have e1 : (w + root i j) i = w i + 1 := by simp [root, hij]
          have e2 : (w + root i j) j = w j - 1 := by simp [root, hij.symm]; ring
          rw [e1, e2]
          push_cast at hk ⊢
          omega
        · have h3 := congrArg (A.E j i) h1
          rw [map_zero, map_add, map_smul, pow_succ_apply, pow_succ_apply, h0, smul_zero,
            add_zero] at h3
          exact h3.symm
      refine ihk (by push_cast at hk ⊢; omega) ?_
      rw [hy, map_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left hc

variable [FiniteDimensional ℂ G]

/-- The root operators act nilpotently on the weight vectors. -/
theorem exists_pow_eq_zero (h : A.Stable G) {i j : Fin n} (hij : i ≠ j) {w : Fin n → ℤ} {v : M}
    (hv : v ∈ A.space G w) : ∃ a : ℕ, ((A.E i j) ^ a) v = 0 := by
  by_contra h0
  have hinj : Function.Injective fun a : ℕ => w + (a : ℤ) • root i j := fun a b hab => by
    have h1 := congrFun hab i
    simpa [root, hij] using h1
  exact Set.infinite_of_injective_forall_mem hinj (s := {w | ∃ v ∈ A.space G w, v ≠ 0})
    (fun a => ⟨_, pow_mem_space h hv i j a, fun e => h0 ⟨a, e⟩⟩) h.finite_weights

theorem finrank_space_le (h : A.Stable G) {i j : Fin n} (hij : i ≠ j) {w : Fin n → ℤ}
    (hw : w j ≤ w i) : finrank ℂ (A.space G w) ≤ finrank ℂ (A.space G (w ∘ swap i j)) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hw)
  have e : w + (m : ℤ) • root j i = w ∘ swap i j := funext fun k => by
    rw [Function.comp_apply]
    by_cases hi : k = i
    · subst hi
      rw [swap_apply_left]
      simp [root, hij]
      omega
    · by_cases hj : k = j
      · subst hj
        rw [swap_apply_right]
        simp [root, hij.symm]
        omega
      · rw [swap_apply_of_ne_of_ne hi hj]
        simp [root, hi, hj]
  let f : A.space G w →ₗ[ℂ] A.space G (w ∘ swap i j) :=
    ((A.E j i) ^ m).restrict fun v hv => e ▸ pow_mem_space h hv j i m
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨a, ha⟩ := exists_pow_eq_zero h hij v.2
  exact Subtype.ext (eq_zero_of_pow h hij a v.2 ha m hm.ge
    (congrArg Subtype.val (LinearMap.mem_ker.mp hv)))

/-- **The weight multiplicities are symmetric** under the permutations of the entries. -/
theorem Stable.finrank_space_perm (h : A.Stable G) (w : Fin n → ℤ) (σ : Perm (Fin n)) :
    finrank ℂ (A.space G (w ∘ σ)) = finrank ℂ (A.space G w) := by
  have key : ∀ (i j : Fin n) (w : Fin n → ℤ), i ≠ j →
      finrank ℂ (A.space G (w ∘ swap i j)) = finrank ℂ (A.space G w) := fun i j w hij => by
    have hs : (w ∘ swap i j) ∘ swap i j = w := funext fun k => by
      simp only [Function.comp_apply, swap_apply_self]
    have hs' : (w ∘ swap i j) ∘ swap j i = w := by rw [swap_comm j i, hs]
    rcases le_total (w j) (w i) with hle | hle
    · refine le_antisymm ?_ (finrank_space_le h hij hle)
      have h1 := finrank_space_le h hij.symm (w := w ∘ swap i j) (by
        simpa only [Function.comp_apply, swap_apply_left, swap_apply_right] using hle)
      rwa [hs'] at h1
    · refine le_antisymm ?_ ?_
      · have h1 := finrank_space_le h hij (w := w ∘ swap i j) (by
          simpa only [Function.comp_apply, swap_apply_left, swap_apply_right] using hle)
        rwa [hs] at h1
      · have h1 := finrank_space_le h hij.symm hle
        rwa [swap_comm j i] at h1
  induction σ using Perm.swap_induction_on generalizing w with
  | one => rfl
  | swap_mul f x y hxy ih =>
    rw [Perm.coe_mul, ← Function.comp_assoc, ih, key x y w hxy]

end

end VOA.TypeAWeyl.Action
