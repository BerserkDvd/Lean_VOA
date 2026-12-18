/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.RankedWords
import VOA.Core.SortedSlots

/-!
# Leading terms of products over slots

`Examples.RankedWords` compares operators on a vertex superalgebra through their leading terms for
the filtration by the rank of creation words, and `Core.KoszulSlots` writes monomials as
products over ordered slots.  Here the two are combined:

* the leading term of a product over slots is the product of the leading terms
  (`Lead.sprod`), in particular for the operators `aᵏ f^ε` of a paired slot (`Lead.pairOp`)
  and for the powers of one operator (`Lead.powOp`);
* for an operator `Q` and an operator `x` whose commutator with `Q` has leading term `c`, the
  operators `xᵏ` and `[Q, xᵏ⁺¹] / (k + 1)` of `KoszulSlots.derivOp` have the leading terms
  `xᵏ` and `xᵏ c` (`Lead.derivOp`), provided the commutator of `c` and `x` has lower rank.

## Main declarations

* `RankedWords.sum_map_sort`, `Lead.sprod`, `Lead.pairOp`, `Lead.powOp` — products over slots.
* `RankedWords.comm_pow_mem_Shlt`, `comm_pow_eq`, `Lead.derivOp` — the commutators with powers.
-/

namespace VOA.RankedWords

open Module (End)
open KoszulSlots

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M}
variable {𝔖 : Type*} {g : 𝔖 → M} {r : 𝔖 → ℕ}
variable {Λ : Type*} [LinearOrder Λ]

theorem sum_map_sort (s : Finset Λ) (f : Λ → ℕ) :
    ((s.sort (· ≤ ·)).map f).sum = ∑ c ∈ s, f c := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

/-- **The leading term of a product over slots.** -/
theorem Lead.sprod {T : Type*} [AddZeroClass T] {G G₀ : Λ → T → End ℂ M} {ρ : Λ → T → ℕ}
    (h : ∀ l t, Lead W g r (G l t) (G₀ l t) (ρ l t)) (κ : Λ →₀ T) :
    Lead W g r (sprod G κ) (sprod G₀ κ) (∑ c ∈ κ.support, ρ c (κ c)) := by
  have h1 := Lead.list_prod (W := W) (g := g) (r := r) (fun l => G l (κ l))
    (fun l => G₀ l (κ l)) (fun l => ρ l (κ l)) (κ.support.sort (· ≤ ·)) (fun l _ => h l (κ l))
  rwa [sum_map_sort] at h1

omit [LinearOrder Λ] in
theorem Lead.pairOp {a a₀ f f₀ : Λ → End ℂ M} {ra rf : Λ → ℕ}
    (ha : ∀ l, Lead W g r (a l) (a₀ l) (ra l)) (hf : ∀ l, Lead W g r (f l) (f₀ l) (rf l))
    (l : Λ) (t : ℕ × Fin 2) :
    Lead W g r (KoszulSlots.pairOp a f l t) (KoszulSlots.pairOp a₀ f₀ l t)
      (t.1 * ra l + t.2.val * rf l) :=
  ((ha l).pow t.1).mul ((hf l).pow t.2.val)

omit [LinearOrder Λ] in
theorem Lead.powOp {a a₀ : Λ → End ℂ M} {ra : Λ → ℕ}
    (ha : ∀ l, Lead W g r (a l) (a₀ l) (ra l)) (l : Λ) (k : ℕ) :
    Lead W g r (KoszulSlots.powOp a l k) (KoszulSlots.powOp a₀ l k) (k * ra l) :=
  (ha l).pow k

/-- The commutator with a power has lower rank when the commutator has. -/
theorem comm_pow_mem_Shlt {A B : End ℂ M} {a b : ℕ} (hB : B ∈ Sh W g r b)
    (h : A * B - B * A ∈ Shlt W g r (a + b)) (m : ℕ) :
    A * B ^ m - B ^ m * A ∈ Shlt W g r (a + m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one, one_mul, sub_self]
    exact Submodule.zero_mem _
  | succ m ih =>
    have e : A * B ^ (m + 1) - B ^ (m + 1) * A =
        (A * B ^ m - B ^ m * A) * B + B ^ m * (A * B - B * A) := by
      rw [pow_succ]
      noncomm_ring
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · exact Shlt_mono (by rw [Nat.succ_mul]; omega) (Shlt.mul_Sh ih hB)
    · exact Shlt_mono (by rw [Nat.succ_mul]; omega) (Sh.mul_Shlt (Sh.pow hB m) h)

omit [Module ℂ M] in
/-- The commutator of an operator with a power. -/
theorem comm_pow_eq {R : Type*} [Ring R] (Q A : R) (k : ℕ) :
    Q * A ^ (k + 1) - A ^ (k + 1) * Q =
      ∑ i ∈ Finset.range (k + 1), A ^ i * (Q * A - A * Q) * A ^ (k - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Q * A ^ (k + 1 + 1) - A ^ (k + 1 + 1) * Q =
        (Q * A ^ (k + 1) - A ^ (k + 1) * Q) * A + A ^ (k + 1) * (Q * A - A * Q) := by
      rw [pow_succ A (k + 1)]
      noncomm_ring
    rw [e, ih, Finset.sum_range_succ _ (k + 1), Finset.sum_mul, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, ← pow_succ, show k - i + 1 = k + 1 - i by omega]

omit [LinearOrder Λ] in
/-- **The leading terms of the operators `xᵏ` and `[Q, xᵏ⁺¹] / (k + 1)`.** -/
theorem Lead.derivOp {Q : End ℂ M} {x c : Λ → End ℂ M} {rx rc : Λ → ℕ}
    (hx : ∀ l, x l ∈ Sh W g r (rx l)) (hc : ∀ l, c l ∈ Sh W g r (rc l))
    (hQ : ∀ l, (Q * x l - x l * Q) - c l ∈ Shlt W g r (rc l))
    (hcomm : ∀ l, c l * x l - x l * c l ∈ Shlt W g r (rc l + rx l))
    (l : Λ) (t : ℕ × Fin 2) :
    Lead W g r (KoszulSlots.derivOp Q x l t) (KoszulSlots.pairOp x c l t)
      (t.1 * rx l + t.2.val * rc l) := by
  obtain ⟨k, e⟩ := t
  by_cases he : e = 1
  · subst he
    have hrank : k * rx l + ((1 : Fin 2)).val * rc l = k * rx l + rc l := by simp
    have hpair : KoszulSlots.pairOp x c l (k, 1) = x l ^ k * c l := by
      rw [KoszulSlots.pairOp]
      simp
    have h0 : x l ^ k * c l ∈ Sh W g r (k * rx l + rc l) := Sh.mul (Sh.pow (hx l) k) (hc l)
    have hterm : ∀ i ∈ Finset.range (k + 1),
        Lead W g r (x l ^ i * (Q * x l - x l * Q) * x l ^ (k - i)) (x l ^ k * c l)
          (k * rx l + rc l) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsum : i * rx l + rc l + (k - i) * rx l = k * rx l + rc l := by
        have : i * rx l + (k - i) * rx l = k * rx l := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hik]
        omega
      have L1 : Lead W g r (Q * x l - x l * Q) (c l) (rc l) := ⟨hc l, hQ l⟩
      have L2 := ((Lead.refl (Sh.pow (hx l) i)).mul L1).mul (Lead.refl (Sh.pow (hx l) (k - i)))
      rw [hsum] at L2
      refine L2.trans h0 ?_
      have e2 : x l ^ i * c l * x l ^ (k - i) - x l ^ k * c l =
          x l ^ i * (c l * x l ^ (k - i) - x l ^ (k - i) * c l) := by
        have : x l ^ k = x l ^ i * x l ^ (k - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hik]
        rw [this]
        noncomm_ring
      rw [e2]
      refine Shlt_mono (le_of_eq ?_) (Sh.mul_Shlt (Sh.pow (hx l) i)
        (comm_pow_mem_Shlt (hx l) (hcomm l) (k - i)))
      omega
    rw [hrank, hpair, KoszulSlots.derivOp_odd, comm_pow_eq, Finset.smul_sum]
    refine Lead.sum_smul _ _ _ ?_ hterm h0
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (by
      have : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rwa [Nat.cast_add, Nat.cast_one] at this)
  · have he0 : e = 0 := fin2_eq_zero_of_ne_one he
    subst he0
    have hpair : KoszulSlots.pairOp x c l (k, 0) = x l ^ k := by
      rw [KoszulSlots.pairOp]
      simp
    rw [KoszulSlots.derivOp_even, hpair]
    exact (Lead.refl (Sh.pow (hx l) k)).mono (by simp)

end VOA.RankedWords
