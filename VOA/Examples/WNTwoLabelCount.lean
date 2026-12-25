/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Algebra.Order.Rearrangement
import VOA.Examples.WNCharacter

/-!
# The series of the characters with two labels

Let `N = n + 2`.  For two families `A`, `B` of `N` integers put

  `∑_d c_d q^d = ∑_τ sgn(τ) q^{∑_i A_i (B_i − B_{τ(i)})} / ∏_{j ≥ 1} (1 − q^j)^{N−1}`

(`Miura.twoLabelCount`).  This is symmetric in `A` and `B` (`Miura.twoLabelCount_comm`), and it does
not change when the same integer is added to all `A_i` (`Miura.twoLabelCount_add_const`).

For two dominant weights `ν`, `ν'` take `A_i = i + ν_{N−1−i}` and `B_i = i + ν'_{N−1−i}`
(`Miura.labelWeight`).

**Theorem** (`Miura.sum_degenerate_eq`).  Let `F` be an irreducible finite-dimensional
representation of the matrix units of highest weight `μ`, `ν' = −μ ∘ rev`, so that `B_i = i − μ_i`.
Then the series above is the product of the character of the degenerate module `T_ν` **at `α = 0`**
and of the character of `F`, graded by the value of the coweight `A` on the weights minus its value
on `μ`.

For `ν = 0` this is `Miura.finrank_degenerate_eq_character`: then `T_ν = W_N`, and the coweight is
the height.

## Main declarations

* `Miura.twoLabelCount`, `twoLabelCount_comm`, `twoLabelCount_add_const`, `twoLabelCount_of_neg`,
  `twoLabelCount_zero`.
* `Miura.degenerateCount`, `Miura.labelWeight`, `Miura.degenerateCount_eq`,
  `Miura.degenerateCount_zero`, **`Miura.sum_degenerate_eq`**.

## References
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536, formula (4.19), for the reductions of the
  Weyl modules of every simple Lie algebra.
-/

namespace VOA.Miura

open TypeAWeyl TypeAWeyl.Action Finset Equiv HeisenbergN
open Module (finrank)

noncomputable section

variable {n : ℕ}

/-! ## §1  The alternating sum -/

/-- **The coefficients of the character with two labels**,
`∑_τ sgn(τ) q^{∑_i A_i (B_i − B_{τ(i)})} / ∏_j (1 − q^j)^{N−1}`. -/
def twoLabelCount (A B : Fin (n + 2) → ℤ) (d : ℤ) : ℤ :=
  ∑ τ : Perm (Fin (n + 2)), (Perm.sign τ : ℤ) * oscCount (n + 1) (d - ∑ i, A i * (B i - B (τ i)))

/-- **The symmetry in the two labels.** -/
theorem twoLabelCount_comm (A B : Fin (n + 2) → ℤ) (d : ℤ) :
    twoLabelCount A B d = twoLabelCount B A d := by
  rw [twoLabelCount, ← Equiv.sum_comp (Equiv.inv (Perm (Fin (n + 2)))), twoLabelCount]
  refine sum_congr rfl fun τ _ => ?_
  rw [Equiv.inv_apply, Perm.sign_inv]
  congr 3
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · rw [← Equiv.sum_comp τ]
    refine sum_congr rfl fun i _ => ?_
    rw [show (τ⁻¹ : Perm (Fin (n + 2))) (τ i) = i from τ.symm_apply_apply i, mul_comm]

theorem twoLabelCount_add_const (A B : Fin (n + 2) → ℤ) (c d : ℤ) :
    twoLabelCount (fun i => A i + c) B d = twoLabelCount A B d := by
  refine sum_congr rfl fun τ _ => ?_
  congr 3
  have h : ∑ i, (B i - B (τ i)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp τ, sub_self]
  simp only [add_mul, sum_add_distrib, ← mul_sum, h, mul_zero, add_zero]

/-- The exponents of the character with two labels are not negative. -/
theorem sum_perm_nonneg {N : ℕ} {A B : Fin N → ℤ} (hA : ∀ i j : Fin N, i < j → A i ≤ A j)
    (hB : ∀ i j : Fin N, i < j → B i ≤ B j) (τ : Perm (Fin N)) :
    0 ≤ ∑ i, A i * (B i - B (τ i)) := by
  have h1 : Monovary A B := fun i j hij => by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hA i j h
    · exact le_rfl
    · exact absurd hij (not_lt.mpr (hB j i h))
  have h2 := h1.sum_mul_comp_perm_le_sum_mul (σ := τ)
  have h3 : ∑ i, A i * (B i - B (τ i)) = ∑ i, A i * B i - ∑ i, A i * B (τ i) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => mul_sub _ _ _
  rw [h3]
  exact sub_nonneg.mpr h2

theorem twoLabelCount_of_neg {n : ℕ} {A B : Fin (n + 2) → ℤ}
    (hA : ∀ i j : Fin (n + 2), i < j → A i ≤ A j) (hB : ∀ i j : Fin (n + 2), i < j → B i ≤ B j)
    {d : ℤ} (hd : d < 0) : twoLabelCount A B d = 0 :=
  sum_eq_zero fun τ _ => by
    rw [oscCount_of_neg (by have := sum_perm_nonneg hA hB τ; omega), mul_zero]

theorem oscCount_zero (r : ℕ) : oscCount r 0 = 1 := by
  rw [oscCount, ite_eq_left le_rfl, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_pow]
  have h : PowerSeries.constantCoeff (QSeries.reciprocalEuler : PowerSeries ℤ) = 1 := by
    rw [QSeries.reciprocalEuler, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]
  rw [h, one_pow]

/-- **The character with two labels starts with `1`**, for strictly increasing families. -/
theorem twoLabelCount_zero {n : ℕ} {A B : Fin (n + 2) → ℤ} (hA : StrictMono A) (hB : StrictMono B) :
    twoLabelCount A B 0 = 1 := by
  rw [twoLabelCount, sum_eq_single 1]
  · rw [Perm.sign_one, Units.val_one, one_mul, sum_eq_zero fun i _ => by
      rw [Perm.one_apply, sub_self, mul_zero], sub_zero, oscCount_zero]
  · intro τ _ hτ
    have h1 : Monovary A B := fun i j h => hA.monotone (hB.lt_iff_lt.mp h).le
    have h2 : ∑ i, A i * B (τ i) < ∑ i, A i * B i := by
      refine h1.sum_mul_comp_perm_lt_sum_mul_iff.mpr fun h => hτ ?_
      have h3 : StrictMono τ := by
        have h4 : Monotone τ := fun i j hij => by
          by_contra hlt
          have h5 := h (hB (not_le.mp hlt))
          have h6 : i = j := le_antisymm hij (hA.le_iff_le.mp h5)
          exact hlt (h6 ▸ le_rfl)
        exact h4.strictMono_of_injective τ.injective
      have h7 : ⇑τ = id := (h3.range_inj_of_wellFoundedLT strictMono_id).mp (by
        rw [τ.surjective.range_eq, Set.range_id])
      exact Equiv.ext fun i => congrFun h7 i
    have h3 : ∑ i, A i * (B i - B (τ i)) = ∑ i, A i * B i - ∑ i, A i * B (τ i) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => mul_sub _ _ _
    rw [oscCount_of_neg (by omega), mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-! ## §2  The degenerate modules -/

/-- The dimension of the piece of degree `k` of the degenerate module `T_ν` at `α = 0`; zero for
negative `k`. -/
def degenerateCount (ν : Fin (n + 2) → ℤ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (finrank ℂ (degenerate 0 ν ⊓ gradingWN (n + 2) k.toNat :
    Submodule ℂ (FockN (n + 2))) : ℤ) else 0

/-- The value of an increasing coweight on the weights `i − σ(i)` is not negative. -/
theorem coval_weight_nonneg {A : Fin (n + 2) → ℤ} (hA : ∀ i j : Fin (n + 2), i < j → A i ≤ A j)
    (σ : Perm (Fin (n + 2))) : 0 ≤ coval A (weight σ) := by
  have h1 : Monovary A fun i : Fin (n + 2) => (i.val : ℤ) := fun i j hij => by
    have h : (i.val : ℤ) < j.val := hij
    exact hA i j (Fin.lt_def.mpr (by exact_mod_cast h))
  have h2 := h1.sum_mul_comp_perm_le_sum_mul (σ := σ)
  have h3 : coval A (weight σ) = ∑ i, A i * (i.val : ℤ) - ∑ i, A i * ((σ i).val : ℤ) := by
    rw [coval, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [weight, mul_sub]
  rw [h3]
  exact sub_nonneg.mpr h2

/-- The coweight of a dominant weight. -/
def labelWeight (ν : Fin (n + 2) → ℤ) (i : Fin (n + 2)) : ℤ := i.val + ν (Fin.rev i)

/-- The entries of a dominant weight decrease, in reversed order. -/
theorem rev_le_rev {ν : Fin (n + 2) → ℤ} (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (i j : Fin (n + 2)) (hij : i < j) : ν (Fin.rev i) ≤ ν (Fin.rev j) := by
  have key : ∀ (k : ℕ) (a b : Fin (n + 2)), b.val = a.val + k → ν b ≤ ν a := by
    intro k
    induction k with
    | zero =>
      intro a b h
      rw [show b = a from Fin.ext (by omega)]
    | succ k ih =>
      intro a b h
      have hb := b.isLt
      exact (hν ⟨a.val + k, by omega⟩ b (by simp only; omega)).trans (ih a _ rfl)
  have h1 : i.val < j.val := hij
  exact key (j.val - i.val) (Fin.rev j) (Fin.rev i) (by
    rw [Fin.val_rev, Fin.val_rev]
    have := j.isLt
    omega)

theorem labelWeight_mono {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) (i j : Fin (n + 2)) (hij : i < j) :
    labelWeight ν i ≤ labelWeight ν j := by
  have h1 : i.val < j.val := hij
  have h2 := rev_le_rev hν i j hij
  rw [labelWeight, labelWeight]
  omega

theorem labelWeight_strictMono {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) : StrictMono (labelWeight ν) :=
  fun i j hij => add_lt_add_of_lt_of_le (by exact_mod_cast hij) (rev_le_rev hν i j hij)

/-- **The character of a degenerate module**, as an alternating sum. -/
theorem degenerateCount_eq {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) (k : ℤ) :
    degenerateCount ν k = ∑ σ : Perm (Fin (n + 2)), (Perm.sign σ : ℤ) *
      oscCount (n + 1) (k - coval (labelWeight ν) (weight σ)) := by
  have hmono := labelWeight_mono hν
  by_cases hk : 0 ≤ k
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [degenerateCount, ite_eq_left hk, Int.toNat_natCast]
    have h1 : dualWeight (fun i => -ν (Fin.rev i)) = ν := funext fun a => by
      rw [dualWeight, Fin.rev_rev, neg_neg]
    have h2 := finrank_degenerate_zero (n := n) (μ := fun i => -ν (Fin.rev i)) (fun i j hij => by
      have h3 := rev_le_rev hν i j hij
      omega) d
    rw [h1] at h2
    rw [h2]
    refine sum_congr rfl fun σ _ => ?_
    congr 3
    rw [coval]
    exact sum_congr rfl fun i _ => by rw [labelWeight, sub_neg_eq_add]
  · rw [degenerateCount, ite_eq_right hk]
    refine (sum_eq_zero fun σ _ => ?_).symm
    have h1 := coval_weight_nonneg hmono σ
    rw [oscCount_of_neg (by omega), mul_zero]

theorem labelWeight_zero : labelWeight (0 : Fin (n + 2) → ℤ) = stair (n + 2) :=
  funext fun i => by rw [labelWeight, Pi.zero_apply, add_zero, stair]

theorem labelWeight_dualWeight (μ : Fin (n + 2) → ℤ) :
    labelWeight (dualWeight μ) = fun i => (i.val : ℤ) - μ i := funext fun i => by
  rw [labelWeight, dualWeight, Fin.rev_rev, sub_eq_add_neg]

/-- For the weight zero the dimensions are those of `W_N`. -/
theorem degenerateCount_zero (k : ℤ) : degenerateCount (0 : Fin (n + 2) → ℤ) k = genCount n k := by
  rw [degenerateCount_eq (fun _ _ _ => le_rfl), genCount_eq, labelWeight_zero]
  rfl

/-! ## §3  The character with two labels -/

/-- **The series with two labels** is the product of the character of the degenerate module `T_ν` at
`α = 0` and of the character of the irreducible representation of highest weight `μ`, graded by the
value of the coweight of `ν` on the weights minus its value on `μ`. -/
theorem sum_degenerate_eq {ν : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) {F : Type*} [AddCommGroup F]
    [Module ℂ F] [FiniteDimensional ℂ F] {A : Action (n + 2) F} (hA : A.Irreducible)
    {μ : Fin (n + 2) → ℤ} {v : F} (hv : A.IsHighest μ v) (h0 : v ≠ 0) (d : ℤ) :
    ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
      degenerateCount ν (d - (coval (labelWeight ν) η - coval (labelWeight ν) μ)) =
        twoLabelCount (labelWeight ν) (labelWeight (dualWeight μ)) d := by
  rw [labelWeight_dualWeight]
  have htop : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  have hfin : (Function.support fun η => (finrank ℂ (A.space ⊤ η) : ℤ)).Finite := by
    refine htop.finite_weights.subset fun η hη => ?_
    by_contra h3
    refine hη ?_
    have h4 : A.space ⊤ η = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => by
      by_contra hx0
      exact h3 ⟨x, hx, hx0⟩
    change ((finrank ℂ (A.space ⊤ η) : ℕ) : ℤ) = 0
    rw [h4, finrank_bot, Nat.cast_zero]
  have h1 := hA.sum_character hv h0 (labelWeight ν) fun x =>
    oscCount (n + 1) (d + coval (labelWeight ν) μ - x)
  have h2 : ∑ τ : Perm (Fin (n + 2)), (Perm.sign τ : ℤ) * oscCount (n + 1)
      (d + coval (labelWeight ν) μ - coval (labelWeight ν)
        ((μ - stair (n + 2)) ∘ τ + stair (n + 2))) =
        twoLabelCount (labelWeight ν) (fun i => i.val - μ i) d := by
    refine sum_congr rfl fun τ _ => ?_
    congr 2
    rw [coval_add]
    simp only [coval, Function.comp_apply, Pi.sub_apply, stair, mul_sub, sum_sub_distrib]
    ring
  rw [← h2, ← h1]
  simp only [degenerateCount_eq hν, mul_sum]
  rw [finsum_sum_comm]
  · refine sum_congr rfl fun σ _ => ?_
    rw [mul_finsum]
    refine finsum_congr fun η => ?_
    rw [mul_left_comm]
    congr 3
    ring_nf
  · exact fun σ _ => hfin.subset fun η hη h => hη (by
      change (finrank ℂ (A.space ⊤ η) : ℤ) * _ = 0
      rw [show (finrank ℂ (A.space ⊤ η) : ℤ) = 0 from h, zero_mul])

end

end VOA.Miura
