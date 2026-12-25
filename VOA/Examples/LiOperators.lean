/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.NormalProductCalculus

/-!
# Li's operators of a current

Let `h` be a current in a vertex superalgebra with a translation operator: an even state with
`h₍₁₎h = c 𝟙` and `h₍ⱼ₎h = 0` for the other `j ≥ 0`.  *Li's operators* `E_k`, `k ≥ 0`, are the
coefficients of

  `Δ(z) = exp (∑_{m ≥ 1} (−1)^{m−1} h₍ₘ₎ z^{−m} / m) = ∑_k E_k z^{−k}`.

They are defined here by the recursion `k E_k = ∑_{m=1}^k (−1)^{m−1} E_{k−m} h₍ₘ₎`, so no
convergence or local nilpotency enters.

The theorem of this file is **Li's identity** in components (`E_mode`): if `u` has the charge
`q ∈ ℤ`, that is `h₍₀₎u = q u`, then for all `n` and `x`

  `E_k (u₍ₙ₎x) = ∑_{r + s + p = k} C(q − r, s) (E_r u)₍ₙ₊ₛ₎ (E_p x)`.

As an identity of series it reads `Δ(w) Y(u, z) = (1 + z/w)^q Y(Δ(w + z)u, z) Δ(w)`.  It is what
makes `u ↦ Y(z^{h₍₀₎} Δ(z)u, z)` a module structure: the shift of the zero mode of a current, for
`h₍₀₎ = 0` (`Examples.ShiftedModule`), and the spectral flow in general.

## The proof

By induction on `k`, from the commutators of the `h₍ₘ₎` with `u₍ₙ₎`.  With

  `B(u, n, K) = ∑_{r + s = K} C(q − r, s) (E_r u)₍ₙ₊ₛ₎`

the step is the identity

  `∑_{m ≤ K} (−1)^m ∑_j C(m, j) B(h₍ⱼ₎u, n + m − j, K − m) = (q − K) B(u, n, K)`

(`sum_cur_B`), which follows from Vandermonde's identity (`sum_choose_cbz`) and from the recursion
of the `E_k`, in the form `∑_{m ≤ R} (−1)^m E_{R−m} h₍ₘ₎ = E_R h₍₀₎ − R E_R` (`sum_E_cur`).

## Main declarations

* `LiOp.IsCurrent` — the currents.
* `LiOp.E`, `E_zero`, `E_succ`, `sum_E_cur` — Li's operators.
* `LiOp.cur_comm` — the commutator of `h₍ₘ₎`, `m ≥ 0`, with a mode of any state.
* `LiOp.B`, `sum_cur_B`, **`E_mode`**, `E_mode_sum` — Li's identity.
* `LiOp.exists_product_bound` — a bound for the products of the states `E_r u` and `E_p v`.

## References
* H. Li, *The physics superselection principle in vertex operator algebra theory*, J. Algebra 196
  (1997) 436–457; arXiv:q-alg/9504026, under another title.
-/

namespace VOA.LiOp

open Sl2SemiInfinite
open Module (End)
open Finset (range)

/-! ## §1  Binomial coefficients -/

/-- `(−1)^t C(t + j, j)` is the binomial coefficient `C(−j−1, t)`. -/
theorem cbz_neg_succ (j t : ℕ) :
    cbz (-(j : ℤ) - 1) t = (-1 : ℂ) ^ t * ((t + j).choose j : ℂ) := by
  rw [cbz_apply_nonneg _ (Int.natCast_nonneg t), Int.toNat_natCast,
    VertexOperatorAlgebra.gBinom_negsucc, mul_div_assoc, Nat.add_comm t j,
    Nat.choose_symm_add, Nat.add_choose,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial_add j t)
      (by exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero t))]
  push_cast
  rfl

/-- **An alternating Vandermonde identity**:
`∑_m (−1)^m C(m, j) C(Q, L − m) = (−1)^j C(Q − j − 1, L − j)`, for a sum over any range that
contains the nonzero terms. -/
theorem sum_choose_cbz (Q L : ℤ) (j N : ℕ) (hN : L ≤ N) :
    ∑ m ∈ range (N + 1), ((-1 : ℂ) ^ m * (m.choose j : ℂ)) * cbz Q (L - m) =
      (-1 : ℂ) ^ j * cbz (Q - j - 1) (L - j) := by
  have hV := cbz_mul_vandermonde (-(j : ℤ) - 1) Q (L - j)
  rw [show (-(j : ℤ) - 1 + Q) = Q - j - 1 by ring] at hV
  rw [← hV]
  have hs : (Function.support fun i : ℤ => cbz (-(j : ℤ) - 1) i * cbz Q (L - j - i)) ⊆
      ↑((range (N + 1)).image fun m : ℕ => (m : ℤ) - j) := by
    intro i hi
    rw [Function.mem_support] at hi
    have h0 : 0 ≤ i := by
      by_contra h
      exact hi (by rw [cbz_apply_neg _ (by omega), zero_mul])
    have h1 : i ≤ L - j := by
      by_contra h
      exact hi (by rw [cbz_apply_neg Q (by omega), mul_zero])
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨(i + j).toNat, by omega, by omega⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image (fun a _ b _ h => by
    have : (a : ℤ) - j = (b : ℤ) - j := h
    omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m < j
  · rw [Nat.choose_eq_zero_of_lt hm, cbz_apply_neg (-(j : ℤ) - 1) (by omega)]
    simp
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm)
    rw [show ((j + t : ℕ) : ℤ) - j = (t : ℤ) by push_cast; ring, cbz_neg_succ,
      show L - ((j + t : ℕ) : ℤ) = L - j - t by push_cast; ring, Nat.add_comm j t, pow_add]
    ring

/-- `Q C(Q − 1, L) = (Q − L) C(Q, L)`. -/
theorem mul_cbz_pred (Q L : ℤ) : (Q : ℂ) * cbz (Q - 1) L = ((Q : ℂ) - L) * cbz Q L := by
  by_cases hL : L < 0
  · rw [cbz_apply_neg _ hL, cbz_apply_neg _ hL, mul_zero, mul_zero]
  · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hL)
    rw [cbz_apply_nonneg _ (Int.natCast_nonneg t), cbz_apply_nonneg _ (Int.natCast_nonneg t),
      Int.toNat_natCast, gBinom, gBinom, ← mul_div_assoc, ← mul_div_assoc]
    congr 1
    have h1 := prod_falling_succ (Q : ℂ) t
    rw [Finset.prod_range_succ] at h1
    push_cast
    rw [← h1]
    ring

/-! ## §2  Currents and the commutators of their modes -/

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **A current of level `c`**: an even state `h` with `h₍₁₎h = c 𝟙` and `h₍ⱼ₎h = 0` for the
other `j ≥ 0`. -/
structure IsCurrent (W : SuperVertexAlgebra M) (h : M) (c : ℂ) : Prop where
  even : h ∈ W.parity 0
  one : mode (W.Y h) 1 h = c • W.vacuum
  other : ∀ j : ℕ, j ≠ 1 → mode (W.Y h) j h = 0

variable {W : SuperVertexAlgebra M}

/-- **The commutator of a nonnegative mode of an even state with a mode of any state**, on a
vector. -/
theorem cur_comm (H : TranslationCovariant W) {h : M} (hh : h ∈ W.parity 0) (m : ℕ) (u : M)
    (n : ℤ) (x : M) :
    mode (W.Y h) m (mode (W.Y u) n x) = mode (W.Y u) n (mode (W.Y h) m x) +
      ∑ j ∈ range (m + 1), (m.choose j : ℂ) • mode (W.Y (mode (W.Y h) j u)) (n + m - j) x := by
  have hu : u ∈ ⨆ q, W.parity q := by
    rw [W.parity_isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | mem q u hu =>
    obtain ⟨K, hK⟩ := W.regularity h u
    have h1 := NPCalc.comm_apply H hh hu (max K.toNat (m + 1))
      (fun j hj => hK j (by omega)) m n x
    rw [koszul_zero_left, one_smul] at h1
    rw [h1]
    congr 1
    refine ((Finset.sum_subset (Finset.range_mono (le_max_right K.toNat (m + 1))) ?_).trans
      (Finset.sum_congr rfl fun j _ => ?_)).symm
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_smul]
    · by_cases hj : j ≤ m
      · rw [gBinom_natCast_eq_choose hj, add_comm (m : ℤ) n]
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hj), VertexOperatorAlgebra.gBinom_natCast_eq_zero
          (not_le.mp hj), Nat.cast_zero, zero_smul, zero_smul]
  | zero =>
    simp only [map_zero, mode_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero,
      add_zero]
  | add u v _ _ hu hv =>
    simp only [map_add, mode_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib, hu, hv]
    abel

/-- The nonnegative modes of a current commute with one another. -/
theorem IsCurrent.comm (H : TranslationCovariant W) {h : M} {c : ℂ} (hh : IsCurrent W h c)
    (i j : ℕ) (x : M) :
    mode (W.Y h) i (mode (W.Y h) j x) = mode (W.Y h) j (mode (W.Y h) i x) := by
  rw [cur_comm H hh.even i h j x, Finset.sum_eq_zero, add_zero]
  intro l _
  by_cases hl : l = 1
  · subst hl
    rw [Nat.cast_one, hh.one, map_smul, mode_smul, LinearMap.smul_apply, NPCalc.vacuum_mode]
    by_cases h0 : (j : ℤ) + i - 1 = -1
    · have hi : i = 0 := by omega
      subst hi
      simp
    · rw [ite_eq_right h0, smul_zero, smul_zero]
  · rw [hh.other l hl, map_zero, mode_zero, LinearMap.zero_apply, smul_zero]

/-! ## §3  Li's operators -/

variable (W)

/-- **Li's operators** of a state `h`: the coefficients of
`exp (∑_{m ≥ 1} (−1)^{m−1} h₍ₘ₎ z^{−m} / m)`, by the recursion
`(k + 1) E_{k+1} = ∑_{m ≤ k} (−1)^m E_{k−m} h₍ₘ₊₁₎`. -/
noncomputable def E (h : M) : ℕ → End ℂ M
  | 0 => 1
  | k + 1 => ((k : ℂ) + 1)⁻¹ • ∑ m ∈ (range (k + 1)).attach,
      (-1 : ℂ) ^ (m : ℕ) • (E h (k - m) * mode (W.Y h) (((m : ℕ) : ℤ) + 1))
termination_by k => k
decreasing_by omega

@[simp] theorem E_zero (h : M) : E W h 0 = 1 := by rw [E]

/-- The recursion of Li's operators, on a vector. -/
theorem E_succ (h : M) (k : ℕ) (x : M) :
    ((k : ℂ) + 1) • E W h (k + 1) x =
      ∑ m ∈ range (k + 1), (-1 : ℂ) ^ m • E W h (k - m) (mode (W.Y h) ((m : ℤ) + 1) x) := by
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [E, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hne, one_smul, LinearMap.sum_apply,
    ← Finset.sum_attach (range (k + 1))]
  rfl

variable {W}

/-- The recursion with the term of the zero mode:
`∑_{m ≤ R} (−1)^m E_{R−m} h₍ₘ₎ = E_R h₍₀₎ − R E_R`. -/
theorem sum_E_cur (h : M) (R : ℕ) (x : M) :
    ∑ m ∈ range (R + 1), (-1 : ℂ) ^ m • E W h (R - m) (mode (W.Y h) m x) =
      E W h R (mode (W.Y h) 0 x) - (R : ℂ) • E W h R x := by
  rcases R with _ | k
  · simp
  · rw [Finset.sum_range_succ', Nat.cast_zero, pow_zero, one_smul, Nat.sub_zero, add_comm,
      sub_eq_add_neg]
    congr 1
    rw [Nat.cast_succ, E_succ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.succ_sub_succ, pow_succ, mul_neg_one, neg_smul, Nat.cast_succ]

/-! ## §4  Li's identity -/

variable (W)

/-- The coefficient `B(u, n, K) = ∑_{r + s = K} C(q − r, s) (E_r u)₍ₙ₊ₛ₎` of
`(1 + z/w)^q Y(Δ(w + z)u, z)`. -/
noncomputable def B (h : M) (q : ℤ) (u : M) (n : ℤ) (K : ℕ) : End ℂ M :=
  ∑ r ∈ range (K + 1), cbz (q - r) ((K : ℤ) - r) • mode (W.Y (E W h r u)) (n + K - r)

variable {W}

/-- The sum that defines `B` may be taken over a larger range. -/
theorem B_apply (h : M) (q : ℤ) (u : M) (n : ℤ) {K N : ℕ} (hN : K ≤ N) (x : M) :
    B W h q u n K x =
      ∑ r ∈ range (N + 1), cbz (q - r) ((K : ℤ) - r) • mode (W.Y (E W h r u)) (n + K - r) x := by
  rw [B, LinearMap.sum_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
  rw [LinearMap.smul_apply, cbz_apply_neg _ (by simp at hr; omega), zero_smul]

theorem B_smul (h : M) (q : ℤ) (c : ℂ) (u : M) (n : ℤ) (K : ℕ) :
    B W h q (c • u) n K = c • B W h q u n K := by
  rw [B, B, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, map_smul, mode_smul, smul_comm]

/-- A double sum over a square of terms that vanish above the diagonal `r + j = K`, summed along
the antidiagonals. -/
theorem sum_square_eq {A : Type*} [AddCommMonoid A] (K : ℕ) (φ : ℕ → ℕ → A)
    (hφ : ∀ r j, K < r + j → φ r j = 0) :
    ∑ r ∈ range (K + 1), ∑ j ∈ range (K + 1), φ r j =
      ∑ R ∈ range (K + 1), ∑ j ∈ range (R + 1), φ (R - j) j := by
  have h1 := Finset.sum_range_diag_flip (K + 1) fun j r => φ r j
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < K + 1 := Finset.mem_range.mp hj
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun r _ hr => hφ r j ?_
  have := Finset.mem_range.not.mp hr
  omega

/-- **The binomial step of Li's identity**: for a state `u` of charge `q`,
`∑_{m ≤ K} (−1)^m ∑_j C(m, j) B(h₍ⱼ₎u, n + m − j, K − m) = (q − K) B(u, n, K)`. -/
theorem sum_cur_B {h : M} {q : ℤ} {u : M} (hu : mode (W.Y h) 0 u = (q : ℂ) • u) (n : ℤ) (K : ℕ)
    (x : M) :
    ∑ m ∈ range (K + 1), (-1 : ℂ) ^ m • ∑ j ∈ range (K + 1), (m.choose j : ℂ) •
        B W h q (mode (W.Y h) j u) (n + m - j) (K - m) x =
      ((q : ℂ) - K) • B W h q u n K x := by
  -- the terms, with the sum over `m` performed
  set G : ℕ → ℕ → M := fun r j => mode (W.Y (E W h r (mode (W.Y h) j u))) (n + K - r - j) x
    with hG
  have h1 : ∀ m ∈ range (K + 1), (-1 : ℂ) ^ m • ∑ j ∈ range (K + 1), (m.choose j : ℂ) •
      B W h q (mode (W.Y h) j u) (n + m - j) (K - m) x =
      ∑ j ∈ range (K + 1), ∑ r ∈ range (K + 1),
        (((-1 : ℂ) ^ m * (m.choose j : ℂ)) * cbz (q - r) ((K : ℤ) - r - m)) • G r j := by
    intro m hm
    have hm' : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [B_apply h q _ _ (Nat.sub_le K m), Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, smul_smul, Nat.cast_sub hm', hG,
      show (K : ℤ) - m - r = K - r - m by ring,
      show n + m - j + ((K : ℤ) - m) - r = n + K - r - j by ring]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ j ∈ range (K + 1), ∑ m ∈ range (K + 1), ∑ r ∈ range (K + 1),
      (((-1 : ℂ) ^ m * (m.choose j : ℂ)) * cbz (q - r) ((K : ℤ) - r - m)) • G r j =
      ∑ r ∈ range (K + 1), ((-1 : ℂ) ^ j * cbz (q - r - j - 1) ((K : ℤ) - r - j)) • G r j := by
    intro j _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_smul, sum_choose_cbz _ _ _ _ (by omega)]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm, sum_square_eq K _ (fun r j hrj => by
    rw [cbz_apply_neg _ (by omega), mul_zero, zero_smul]), B_apply h q u n le_rfl,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  -- the sum along an antidiagonal is the recursion of Li's operators
  have h3 : ∀ j ∈ range (R + 1),
      ((-1 : ℂ) ^ j * cbz (q - (R - j : ℕ) - j - 1) ((K : ℤ) - (R - j : ℕ) - j)) • G (R - j) j =
      cbz (q - R - 1) ((K : ℤ) - R) •
        mode (W.Y ((-1 : ℂ) ^ j • E W h (R - j) (mode (W.Y h) j u))) (n + K - R) x := by
    intro j hj
    have hj' : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_smul, mode_smul, LinearMap.smul_apply, smul_smul, mul_comm, hG]
    simp only [Nat.cast_sub hj']
    rw [show q - ((R : ℤ) - j) - j - 1 = q - R - 1 by ring,
      show (K : ℤ) - ((R : ℤ) - j) - j = K - R by ring,
      show n + K - ((R : ℤ) - j) - j = n + K - R by ring]
  rw [Finset.sum_congr rfl h3, ← Finset.smul_sum]
  have h4 : ∑ j ∈ range (R + 1),
      mode (W.Y ((-1 : ℂ) ^ j • E W h (R - j) (mode (W.Y h) j u))) (n + K - R) x =
      ((q : ℂ) - R) • mode (W.Y (E W h R u)) (n + K - R) x := by
    rw [← NPCalc.mode_Y_sum, sum_E_cur, hu, map_smul, ← sub_smul, map_smul, mode_smul,
      LinearMap.smul_apply]
  rw [h4, smul_smul, smul_smul]
  congr 1
  have h5 := mul_cbz_pred (q - R) (K - R)
  push_cast at h5
  rw [mul_comm, h5]
  ring

/-- The binomial step without its first term, for the induction in Li's identity. -/
theorem sum_cur_B_succ {h : M} {q : ℤ} {u : M} (hu : mode (W.Y h) 0 u = (q : ℂ) • u) (n : ℤ)
    (K : ℕ) (x : M) :
    ∑ m ∈ range K, (-1 : ℂ) ^ m • ∑ j ∈ range (m + 2), ((m + 1).choose j : ℂ) •
        B W h q (mode (W.Y h) j u) (n + (m + 1 : ℕ) - j) (K - (m + 1)) x =
      (K : ℂ) • B W h q u n K x := by
  have hs := sum_cur_B hu n K x
  rw [Finset.sum_range_succ'] at hs
  have h0 : ∑ j ∈ range (K + 1), ((0 : ℕ).choose j : ℂ) •
      B W h q (mode (W.Y h) j u) (n + (0 : ℕ) - j) (K - 0) x = (q : ℂ) • B W h q u n K x := by
    rw [Finset.sum_eq_single 0]
    · rw [Nat.choose_self, Nat.cast_one, one_smul, Nat.cast_zero, Nat.sub_zero, add_zero, sub_zero,
        hu, B_smul, LinearMap.smul_apply]
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj), Nat.cast_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h
  rw [h0, pow_zero, one_smul] at hs
  have h1 : ∀ m ∈ range K, (-1 : ℂ) ^ (m + 1) • ∑ j ∈ range (K + 1), ((m + 1).choose j : ℂ) •
      B W h q (mode (W.Y h) j u) (n + (m + 1 : ℕ) - j) (K - (m + 1)) x =
      -((-1 : ℂ) ^ m • ∑ j ∈ range (m + 2), ((m + 1).choose j : ℂ) •
        B W h q (mode (W.Y h) j u) (n + (m + 1 : ℕ) - j) (K - (m + 1)) x) := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    rw [pow_succ, mul_neg_one, neg_smul]
    congr 2
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.not.mp hj; omega), Nat.cast_zero,
      zero_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, sub_smul, neg_add_eq_sub,
    sub_right_inj] at hs
  exact hs

/-- **Li's identity.**  For a current `h` and a state `u` of integral charge `q`,

  `E_k (u₍ₙ₎x) = ∑_{p ≤ k} B(u, n, k − p) (E_p x)`,
  `B(u, n, K) = ∑_{r + s = K} C(q − r, s) (E_r u)₍ₙ₊ₛ₎`. -/
theorem E_mode (H : TranslationCovariant W) {h : M} {c : ℂ} (hh : IsCurrent W h c) {q : ℤ}
    (k : ℕ) : ∀ (u : M), mode (W.Y h) 0 u = (q : ℂ) • u → ∀ (n : ℤ) (x : M),
      E W h k (mode (W.Y u) n x) =
        ∑ p ∈ range (k + 1), B W h q u n (k - p) (E W h p x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u hu n x
  rcases k with _ | k
  · simp [B]
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  -- the states `h₍ⱼ₎u` have the same charge
  have hj : ∀ j : ℕ, mode (W.Y h) 0 (mode (W.Y h) j u) = (q : ℂ) • mode (W.Y h) j u := by
    intro j
    have h0 := hh.comm H 0 j u
    rw [Nat.cast_zero] at h0
    rw [h0, hu, map_smul]
  refine smul_right_injective M hne ?_
  change ((k : ℂ) + 1) • E W h (k + 1) (mode (W.Y u) n x) =
    ((k : ℂ) + 1) • ∑ p ∈ range (k + 1 + 1), B W h q u n (k + 1 - p) (E W h p x)
  rw [E_succ]
  -- the commutator, then the induction hypothesis
  have h1 : ∀ m ∈ range (k + 1),
      (-1 : ℂ) ^ m • E W h (k - m) (mode (W.Y h) ((m : ℤ) + 1) (mode (W.Y u) n x)) =
      (∑ p ∈ range (k + 1 - m), (-1 : ℂ) ^ m • B W h q u n (k - (m + p))
          (E W h p (mode (W.Y h) ((m : ℤ) + 1) x))) +
        ∑ p ∈ range (k + 1 - m), (-1 : ℂ) ^ m • ∑ j ∈ range (m + 2), ((m + 1).choose j : ℂ) •
          B W h q (mode (W.Y h) j u) (n + (m + 1 : ℕ) - j) (k - (m + p)) (E W h p x) := by
    intro m hm
    have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hc := cur_comm H hh.even (m + 1) u n x
    rw [Nat.cast_succ] at hc
    rw [hc, map_add, smul_add, ih (k - m) (by omega) u hu, map_sum, show k + 1 - m = k - m + 1 by
      omega]
    congr 1
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [Nat.sub_sub]
    · rw [← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ih (k - m) (by omega) _ (hj j), Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [Nat.sub_sub, Nat.cast_succ]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  -- the first sum
  have h2 : ∑ m ∈ range (k + 1), ∑ p ∈ range (k + 1 - m), (-1 : ℂ) ^ m •
      B W h q u n (k - (m + p)) (E W h p (mode (W.Y h) ((m : ℤ) + 1) x)) =
      ∑ t ∈ range (k + 1), ((t : ℂ) + 1) • B W h q u n (k - t) (E W h (t + 1) x) := by
    rw [← Finset.sum_range_diag_flip (k + 1) fun m p => (-1 : ℂ) ^ m •
      B W h q u n (k - (m + p)) (E W h p (mode (W.Y h) ((m : ℤ) + 1) x))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← map_smul, E_succ, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [map_smul, Nat.add_sub_cancel' hm']
  -- the second sum
  have h3 : ∑ m ∈ range (k + 1), ∑ p ∈ range (k + 1 - m), (-1 : ℂ) ^ m •
      ∑ j ∈ range (m + 2), ((m + 1).choose j : ℂ) •
        B W h q (mode (W.Y h) j u) (n + (m + 1 : ℕ) - j) (k - (m + p)) (E W h p x) =
      ∑ p ∈ range (k + 1), ((k : ℂ) + 1 - p) • B W h q u n (k + 1 - p) (E W h p x) := by
    rw [← Finset.sum_range_diag_flip (k + 1) fun m p => (-1 : ℂ) ^ m •
      ∑ j ∈ range (m + 2), ((m + 1).choose j : ℂ) •
        B W h q (mode (W.Y h) j u) (n + (m + 1 : ℕ) - j) (k - (m + p)) (E W h p x)]
    have hflip := Finset.sum_range_diag_flip (k + 1) fun p m => (-1 : ℂ) ^ m •
      ∑ j ∈ range (m + 2), ((m + 1).choose j : ℂ) •
        B W h q (mode (W.Y h) j u) (n + (m + 1 : ℕ) - j) (k - (m + p)) (E W h p x)
    refine Eq.trans ?_ (hflip.trans ?_)
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show t + 1 - 1 - m = t - m by omega, show t - (t - m) = m by omega]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hs := sum_cur_B_succ hu n (k + 1 - p) (E W h p x)
      rw [Nat.cast_sub (by omega), Nat.cast_succ] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show k + 1 - p - (m + 1) = k - (m + p) by omega]
  have h4 : ∑ t ∈ range (k + 1), ((t : ℂ) + 1) • B W h q u n (k - t) (E W h (t + 1) x) =
      ∑ p ∈ range (k + 1 + 1), (p : ℂ) • B W h q u n (k + 1 - p) (E W h p x) := by
    rw [Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_succ, Nat.succ_sub_succ]
  have h5 : ∑ p ∈ range (k + 1), ((k : ℂ) + 1 - p) • B W h q u n (k + 1 - p) (E W h p x) =
      ∑ p ∈ range (k + 1 + 1), ((k : ℂ) + 1 - p) • B W h q u n (k + 1 - p) (E W h p x) := by
    rw [Finset.sum_range_succ _ (k + 1), Nat.cast_succ, sub_self, zero_smul, add_zero]
  rw [h2, h3, h4, h5, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← add_smul]
  congr 1
  ring

/-- **Li's identity** with finite sums, for a state `u` of integral charge `q`:
`E_k (u₍ₛ₎v) = ∑_{p + r + t = k} C(q − r, t) (E_r u)₍ₛ₊ₜ₎ (E_p v)`. -/
theorem E_mode_sum (H : TranslationCovariant W) {h : M} {c : ℂ} (hh : IsCurrent W h c) {q : ℤ}
    {u : M} (hu : mode (W.Y h) 0 u = (q : ℂ) • u) (k : ℕ) (v : M) (s : ℤ) :
    E W h k (mode (W.Y u) s v) = ∑ p ∈ range (k + 1), ∑ r ∈ range (k - p + 1),
      cbz (q - r) (((k - p : ℕ) : ℤ) - r) • mode (W.Y (E W h r u)) (s + (k - p : ℕ) - r)
        (E W h p v) := by
  refine (E_mode H hh k u hu s v).trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [B, LinearMap.sum_apply]
  rfl

/-- A bound beyond which the products of the states `E_r u` and `E_p v` vanish. -/
theorem exists_product_bound {h u v : M} (hu : ∃ K, ∀ k : ℕ, K ≤ k → E W h k u = 0)
    (hv : ∃ K, ∀ k : ℕ, K ≤ k → E W h k v = 0) (ℓ : ℤ) :
    ∃ K : ℕ, (∀ k : ℕ, K < k → E W h k u = 0) ∧ (∀ k : ℕ, K < k → E W h k v = 0) ∧
      ∀ r p t : ℕ, K < r + p + t → mode (W.Y (E W h r u)) (ℓ + t) (E W h p v) = 0 := by
  obtain ⟨R₁, hR₁⟩ := hu
  obtain ⟨R₂, hR₂⟩ := hv
  choose N hN using fun q : ℕ × ℕ => W.regularity (E W h q.1 u) (E W h q.2 v)
  refine ⟨R₁ + R₂ + (range R₁ ×ˢ range R₂).sup fun q => (N q - ℓ).toNat,
    fun k hk => hR₁ k (by omega), fun k hk => hR₂ k (by omega), fun r p t hK => ?_⟩
  by_cases hr : R₁ ≤ r
  · rw [hR₁ r hr, map_zero, mode_zero, LinearMap.zero_apply]
  by_cases hp : R₂ ≤ p
  · rw [hR₂ p hp, map_zero]
  refine hN (r, p) _ ?_
  have h2 : (N (r, p) - ℓ).toNat ≤ (range R₁ ×ˢ range R₂).sup fun q => (N q - ℓ).toNat :=
    Finset.le_sup (f := fun q => (N q - ℓ).toNat)
      (Finset.mk_mem_product (Finset.mem_range.mpr (not_le.mp hr))
        (Finset.mem_range.mpr (not_le.mp hp)))
  omega

end VOA.LiOp
