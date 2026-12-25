/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Data.Nat.Choose.Cast
import VOA.Core.LocalSystemJacobi

/-!
# The commutator formula for the products of fields

Let `a₍ₙ₎b` be the products of two fields on a vector space (`Fld.prod`, in
`Core.FieldProductIterate`). For mutually local fields `a`, `b` and **every** field `c`

  `a₍ₘ₎(b₍ₙ₎c) = b₍ₙ₎(a₍ₘ₎c) + ∑_s C(m, s) (a₍ₛ₎b)₍ₘ₊ₙ₋ₛ₎c`

(`Fld.prod_commutator`): the products `a₍ₘ₎` with the fields of a mutually local family act on the
space of all fields with the commutators of the modes of a vertex algebra.  No condition relates `c`
to `a` and `b`.

## The proof

On a given vector all sums in the products of three fields are finite, with a common bound
(`Fld.Bound`, `Fld.exists_bound`), so an iterated product is a finite double sum of modes
(`Fld.mode_prod_prod`).  In the difference of the two sides only the commutators of the modes of `a`
and `b` remain (`Fld.mode_prod_prod_sub`); these are finite sums of modes of the products `a₍ₛ₎b`
(`Fld.mode_commutator_eq_sum`).  The coefficients are compared with Vandermonde's identity
(`sum_gBinom_sub`, `sum_gBinom_natCast`).

## Main declarations

* `sum_gBinom_mul`, `sum_gBinom_sub`, `sum_gBinom_natCast` — binomial identities.
* `Fld.ext_mode`, `Fld.mode_prod_eq_sum`, `Fld.mode_prod_prod`, `Fld.mode_commutator_eq_sum`.
* **`Fld.prod_commutator`** — the commutator formula.
* `Fld.deriv_prod` — the derivative of a product, `∂(a₍ₙ₎b) = a₍ₙ₎∂b − n a₍ₙ₋₁₎b`.
-/

namespace VOA

open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  Binomial identities -/

/-- `C(m, i) C(m − i, s) = C(m, s) C(m − s, i)`. -/
theorem gBinom_mul_gBinom_sub (m : ℤ) (i s : ℕ) :
    gBinom m i * gBinom (m - i) s = gBinom m s * gBinom (m - s) i := by
  have key : ∀ i s : ℕ, (i.factorial : ℂ) * s.factorial * (gBinom m i * gBinom (m - i) s) =
      ∏ u ∈ range (i + s), ((m : ℂ) - u) := by
    intro i s
    rw [show (i.factorial : ℂ) * s.factorial * (gBinom m i * gBinom (m - i) s) =
      (i.factorial * gBinom m i) * (s.factorial * gBinom (m - i) s) by ring, gBinom_mul_factorial,
      gBinom_mul_factorial, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    push_cast
    ring
  have hf : (i.factorial : ℂ) * s.factorial ≠ 0 :=
    mul_ne_zero (by exact_mod_cast i.factorial_ne_zero) (by exact_mod_cast s.factorial_ne_zero)
  refine mul_left_cancel₀ hf ?_
  rw [key i s, mul_comm (i.factorial : ℂ), key s i, add_comm]

/-- Vandermonde's identity for the generalized binomial coefficients. -/
theorem sum_gBinom_mul (m n : ℤ) (r : ℕ) :
    ∑ i ∈ range (r + 1), gBinom m i * gBinom n (r - i) = gBinom (m + n) r := by
  have h := cbz_mul_vandermonde m n r
  rw [cbz_apply_nonneg _ (Int.natCast_nonneg r), Int.toNat_natCast,
    finsum_eq_finsetSum_of_support_subset _ (s := (range (r + 1)).image fun i : ℕ => (i : ℤ))
      (fun i hi => ?_), Finset.sum_image fun _ _ _ _ h => Nat.cast_injective h] at h
  · rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [cbz_apply_nonneg _ (Int.natCast_nonneg i), cbz_apply_nonneg _ (by omega), Int.toNat_natCast,
      show ((r : ℤ) - i).toNat = r - i by omega]
  · rw [Finset.coe_image, Set.mem_image]
    by_cases h0 : 0 ≤ i
    · by_cases h1 : i ≤ r
      · exact ⟨i.toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by omega⟩
      · refine absurd ?_ hi
        change cbz m i * cbz n (r - i) = 0
        rw [cbz_apply_neg n (by omega : (r : ℤ) - i < 0), mul_zero]
    · refine absurd ?_ hi
      change cbz m i * cbz n (r - i) = 0
      rw [cbz_apply_neg m (by omega : i < 0), zero_mul]

/-- `∑_{i + j = r} C(m, i) C(n, j) C(m − i, s) = C(m, s) C(m + n − s, r)`. -/
theorem sum_gBinom_sub (m n : ℤ) (r s : ℕ) :
    ∑ i ∈ range (r + 1), gBinom m i * gBinom n (r - i) * gBinom (m - i) s =
      gBinom m s * gBinom (m + n - s) r := by
  rw [show m + n - s = (m - s) + n by ring, ← sum_gBinom_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, gBinom_mul_gBinom_sub]
  ring

/-- `C(m, s + u) C(s + u, s) = C(m, s) C(m − s, u)`. -/
theorem gBinom_add_mul (m : ℤ) (s u : ℕ) :
    gBinom m (s + u) * gBinom ((s + u : ℕ) : ℤ) s = gBinom m s * gBinom (m - s) u := by
  have h1 : (((s + u : ℕ) : ℤ) - (u : ℕ) : ℤ) = s := by push_cast; ring
  have hsu : ((s + u).factorial : ℂ) ≠ 0 := by exact_mod_cast (s + u).factorial_ne_zero
  have hs : (s.factorial : ℂ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  have hu : (u.factorial : ℂ) ≠ 0 := by exact_mod_cast u.factorial_ne_zero
  have e1 : gBinom ((s + u : ℕ) : ℤ) s = (s + u).factorial / (s.factorial * u.factorial) := by
    rw [FieldCombinatorics.gBinom_natCast_eq_choose (Nat.le_add_right s u),
      Nat.cast_choose ℂ (Nat.le_add_right s u), Nat.add_sub_cancel_left]
  have e2 : (s.factorial : ℂ) * u.factorial * (gBinom m s * gBinom (m - s) u) =
      (s + u).factorial * gBinom m (s + u) := by
    rw [gBinom_mul_factorial, Finset.prod_range_add,
      show (s.factorial : ℂ) * u.factorial * (gBinom m s * gBinom (m - s) u) =
        (s.factorial * gBinom m s) * (u.factorial * gBinom (m - s) u) by ring, gBinom_mul_factorial,
      gBinom_mul_factorial]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    push_cast
    ring
  refine mul_left_cancel₀ (mul_ne_zero hs hu) ?_
  rw [e2, e1]
  field_simp

/-- `∑_{i + j = s + r} C(m, i) C(n, j) C(i, s) = C(m, s) C(m + n − s, r)`. -/
theorem sum_gBinom_natCast (m n : ℤ) (r s : ℕ) :
    ∑ i ∈ range (s + r + 1), gBinom m i * gBinom n (s + r - i) * gBinom (i : ℤ) s =
      gBinom m s * gBinom (m + n - s) r := by
  rw [add_assoc, Finset.sum_range_add, Finset.sum_eq_zero fun i hi => by
    rw [FieldProductIterate.gBinom_natCast_eq_zero (Finset.mem_range.mp hi), mul_zero], zero_add,
    show m + n - s = (m - s) + n by ring, ← sum_gBinom_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_right_comm, gBinom_add_mul, show s + r - (s + u) = r - u by omega]
  ring

/-- For `t < s` the sum vanishes. -/
theorem sum_gBinom_natCast_of_lt (m n : ℤ) {t s : ℕ} (h : t < s) :
    ∑ i ∈ range (t + 1), gBinom m i * gBinom n (t - i) * gBinom (i : ℤ) s = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [FieldProductIterate.gBinom_natCast_eq_zero (by rw [Finset.mem_range] at hi; omega),
      mul_zero]

/-- A sum over a square of terms that vanish above the diagonal `i + j < K`, along the
antidiagonals. -/
theorem sum_square_eq_antidiagonal {A : Type*} [AddCommMonoid A] (K : ℕ) (φ : ℕ → ℕ → A)
    (hφ : ∀ i j, K ≤ i + j → φ i j = 0) :
    ∑ i ∈ range K, ∑ j ∈ range K, φ i j = ∑ r ∈ range K, ∑ i ∈ range (r + 1), φ i (r - i) := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_of_injOn (fun x : (_ : ℕ) × ℕ => (⟨x.2, x.1 - x.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨r, i⟩ h ⟨r', i'⟩ h' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at h h'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨rfl, e2⟩ := e
    have : r = r' := by omega
    subst this
    rfl
  · rintro ⟨r, i⟩ h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at h ⊢
    omega
  · rintro ⟨i, j⟩ h hn
    refine hφ i j ?_
    by_contra hlt
    refine hn ⟨⟨i + j, i⟩, ?_, ?_⟩
    · simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio]
      omega
    · simp
  · rintro ⟨r, i⟩ _
    rfl

/-! ## §2  The products of fields with finite sums -/

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

namespace Fld

/-- Two fields with the same modes are equal. -/
theorem ext_mode {a b : Fld M} (h : ∀ (n : ℤ) (x : M), mode a.1 n x = mode b.1 n x) : a = b := by
  refine Subtype.ext (funext fun q => LinearMap.ext fun x => ?_)
  have h1 := h (-q - 1) x
  rwa [mode_apply, mode_apply, show -(-q - 1) - 1 = q by ring] at h1

/-- The modes of a product of two fields, as a finite sum over a long range. -/
theorem mode_prod_eq_sum (a b : Fld M) (ell N : ℤ) (x : M) {K : ℕ}
    (ha : ∀ i : ℕ, K ≤ i → mode a.1 i x = 0) (hb : ∀ i : ℕ, K ≤ i → mode b.1 (N + i) x = 0) :
    mode (prod ell a b).1 N x = ∑ i ∈ range K, ((-1 : ℂ) ^ i * gBinom ell i) •
      (mode a.1 (ell - i) (mode b.1 (N + i) x) -
        (-1 : ℂ) ^ ell • mode b.1 (ell + N - i) (mode a.1 i x)) := by
  rw [mode_prod_iterate, finsum_eq_finsetSum_of_support_subset]
  intro i hi
  by_contra h
  rw [Finset.coe_range, Set.mem_Iio, not_lt] at h
  refine hi ?_
  change ((-1 : ℂ) ^ i * gBinom ell i) • (mode a.1 (ell - i) (mode b.1 (N + i) x) -
    (-1 : ℂ) ^ ell • mode b.1 (ell + N - i) (mode a.1 i x)) = 0
  rw [ha i h, hb i h, map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- A number `K` beyond which the modes that occur in the products of three fields vanish. -/
structure Bound (a b c : Fld M) (m n N : ℤ) (x : M) (K : ℕ) : Prop where
  a_x : ∀ i : ℕ, K ≤ i → mode a.1 i x = 0
  b_x : ∀ j : ℕ, K ≤ j → mode b.1 j x = 0
  c_x : ∀ q : ℤ, (K : ℤ) ≤ q + |N| → mode c.1 q x = 0
  b_a : ∀ i j : ℕ, K ≤ j → mode b.1 j (mode a.1 i x) = 0
  a_b : ∀ i j : ℕ, K ≤ i → mode a.1 i (mode b.1 j x) = 0
  c_a : ∀ (i : ℕ) (q : ℤ), (K : ℤ) ≤ q + |m| + |n| + |N| + i → mode c.1 q (mode a.1 i x) = 0
  c_b : ∀ (j : ℕ) (q : ℤ), (K : ℤ) ≤ q + |m| + |n| + |N| + j → mode c.1 q (mode b.1 j x) = 0

/-- Such a number exists, and every larger number has the property too. -/
theorem exists_bound (a b c : Fld M) (m n N : ℤ) (x : M) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Bound a b c m n N x K := by
  obtain ⟨A, hA⟩ := mode_eventually_zero a x
  obtain ⟨B, hB⟩ := mode_eventually_zero b x
  obtain ⟨C, hC⟩ := mode_eventually_zero c x
  choose Ab hAb using fun j : ℕ => mode_eventually_zero a (mode b.1 j x)
  choose Ba hBa using fun i : ℕ => mode_eventually_zero b (mode a.1 i x)
  choose Ca hCa using fun i : ℕ => mode_eventually_zero c (mode a.1 i x)
  choose Cb hCb using fun j : ℕ => mode_eventually_zero c (mode b.1 j x)
  have hle : ∀ (f : ℕ → ℤ) (R i : ℕ), i < R → (f i).toNat ≤ ∑ i ∈ range R, (f i).toNat :=
    fun f R i hi => Finset.single_le_sum (f := fun i => (f i).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)
  refine ⟨A.toNat + B.toNat + C.toNat + ∑ j ∈ range B.toNat, (Ab j).toNat +
    ∑ i ∈ range A.toNat, (Ba i).toNat + ∑ i ∈ range A.toNat, (Ca i).toNat +
      ∑ j ∈ range B.toNat, (Cb j).toNat + m.natAbs + n.natAbs + N.natAbs, fun K hK => ?_⟩
  have e1 : |m| = m.natAbs := Int.abs_eq_natAbs m
  have e2 : |n| = n.natAbs := Int.abs_eq_natAbs n
  have e3 : |N| = N.natAbs := Int.abs_eq_natAbs N
  refine ⟨fun i hi => hA i (by omega), fun j hj => hB j (by omega), fun q hq => hC q (by omega),
    fun i j hj => ?_, fun i j hi => ?_, fun i q hq => ?_, fun j q hq => ?_⟩
  · by_cases h : i < A.toNat
    · have := hle Ba _ i h
      exact hBa i j (by omega)
    · rw [hA i (by omega), map_zero]
  · by_cases h : j < B.toNat
    · have := hle Ab _ j h
      exact hAb j i (by omega)
    · rw [hB j (by omega), map_zero]
  · by_cases h : i < A.toNat
    · have := hle Ca _ i h
      exact hCa i q (by omega)
    · rw [hA i (by omega), map_zero]
  · by_cases h : j < B.toNat
    · have := hle Cb _ j h
      exact hCb j q (by omega)
    · rw [hB j (by omega), map_zero]

theorem Bound.swap {a b c : Fld M} {m n N : ℤ} {x : M} {K : ℕ} (h : Bound a b c m n N x K) :
    Bound b a c n m N x K where
  a_x := h.b_x
  b_x := h.a_x
  c_x := h.c_x
  b_a i j hj := h.a_b j i hj
  a_b i j hi := h.b_a j i hi
  c_a i q hq := h.c_b i q (by omega)
  c_b j q hq := h.c_a j q (by omega)

/-! ## §3  The commutator formula -/

/-- **An iterated product of three fields**, as a finite double sum. -/
theorem mode_prod_prod {a b c : Fld M} {m n N : ℤ} {x : M} {K : ℕ} (h : Bound a b c m n N x K) :
    mode (prod m a (prod n b c)).1 N x = ∑ i ∈ range K, ∑ j ∈ range K,
      (((-1 : ℂ) ^ i * gBinom m i) * ((-1 : ℂ) ^ j * gBinom n j)) •
        (mode a.1 (m - i) (mode b.1 (n - j) (mode c.1 (N + i + j) x)) -
          (-1 : ℂ) ^ n • mode a.1 (m - i) (mode c.1 (n + N + i - j) (mode b.1 j x)) -
          (-1 : ℂ) ^ m • mode b.1 (n - j) (mode c.1 (m + N - i + j) (mode a.1 i x)) +
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n) •
            mode c.1 (m + n + N - i - j) (mode b.1 j (mode a.1 i x))) := by
  have eN := neg_abs_le N
  have em := neg_abs_le m
  have en := neg_abs_le n
  have am := abs_nonneg m
  have an := abs_nonneg n
  have h1 : ∀ i : ℕ, mode (prod n b c).1 (N + i) x = ∑ j ∈ range K, ((-1 : ℂ) ^ j * gBinom n j) •
      (mode b.1 (n - j) (mode c.1 (N + i + j) x) -
        (-1 : ℂ) ^ n • mode c.1 (n + (N + i) - j) (mode b.1 j x)) := fun i =>
    mode_prod_eq_sum b c n (N + i) x h.b_x fun j hj => h.c_x _ (by omega)
  have h2 : ∀ i : ℕ, mode (prod n b c).1 (m + N - i) (mode a.1 i x) =
      ∑ j ∈ range K, ((-1 : ℂ) ^ j * gBinom n j) •
        (mode b.1 (n - j) (mode c.1 (m + N - i + j) (mode a.1 i x)) -
          (-1 : ℂ) ^ n • mode c.1 (n + (m + N - i) - j) (mode b.1 j (mode a.1 i x))) := fun i =>
    mode_prod_eq_sum b c n (m + N - i) (mode a.1 i x) (fun j hj => h.b_a i j hj)
      fun j hj => h.c_a i _ (by omega)
  rw [mode_prod_eq_sum a (prod n b c) m N x h.a_x fun i hi => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, h2, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n + (N + i) - j = n + N + i - j by ring,
      show n + (m + N - i) - j = m + n + N - i - j by ring]
    simp only [map_smul, map_sub]
    module
  · rw [h1]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h.c_x _ (by omega), h.c_b j _ (by omega), map_zero, smul_zero, sub_zero, smul_zero]

/-- The difference of the two iterated products: only the commutators of the modes of `a` and `b`
remain. -/
theorem mode_prod_prod_sub {a b c : Fld M} {m n N : ℤ} {x : M} {K : ℕ}
    (h : Bound a b c m n N x K) :
    mode (prod m a (prod n b c)).1 N x - mode (prod n b (prod m a c)).1 N x =
      ∑ i ∈ range K, ∑ j ∈ range K, (((-1 : ℂ) ^ i * gBinom m i) * ((-1 : ℂ) ^ j * gBinom n j)) •
        ((mode a.1 (m - i) (mode b.1 (n - j) (mode c.1 (N + i + j) x)) -
            mode b.1 (n - j) (mode a.1 (m - i) (mode c.1 (N + i + j) x))) -
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n) • mode c.1 (m + n + N - i - j)
            (mode a.1 i (mode b.1 j x) - mode b.1 j (mode a.1 i x))) := by
  rw [mode_prod_prod h, mode_prod_prod h.swap,
    Finset.sum_comm (f := fun i j => (((-1 : ℂ) ^ i * gBinom n i) *
      ((-1 : ℂ) ^ j * gBinom m j)) • _),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show N + j + i = N + i + j by ring, show m + N + j - i = m + N - i + j by ring,
    show n + N - j + i = n + N + i - j by ring, show n + m + N - j - i = m + n + N - i - j by ring,
    map_sub]
  module

/-- **The commutator of the modes** of two mutually local fields, with a finite sum. -/
theorem mode_commutator_eq_sum {a b : Fld M} (h : Local a.1 b.1) {S : ℕ}
    (hS : ∀ s : ℕ, S ≤ s → prod s a b = 0) (p q : ℤ) (y : M) :
    mode a.1 p (mode b.1 q y) - mode b.1 q (mode a.1 p y) =
      ∑ s ∈ range S, gBinom p s • mode (prod s a b).1 (p + q - s) y := by
  obtain ⟨T, hT, e⟩ := commutator_prod_bound_of_local h p q
  have h1 := LinearMap.congr_fun e y
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.sum_apply] at h1
  rw [h1, Fin.sum_univ_eq_sum_range
    (fun s : ℕ => (gBinom p s • mode (prod s a b).1 (p + q - s)) y) T]
  have hz : ∀ s : ℕ, prod s a b = 0 → (gBinom p s • mode (prod s a b).1 (p + q - s)) y = 0 := by
    intro s hs
    rw [hs, zero_val, mode_zero, smul_zero, LinearMap.zero_apply]
  rcases le_total S T with hST | hST
  · exact (Finset.sum_subset (Finset.range_mono hST) fun s _ hs => hz s (hS s (by
      rwa [Finset.mem_range, not_lt] at hs))).symm
  · exact Finset.sum_subset (Finset.range_mono hST) fun s _ hs => hz s (hT s (by
      rwa [Finset.mem_range, not_lt] at hs))

theorem mode_smul_val (r : ℂ) (a : Fld M) (n : ℤ) : mode (r • a).1 n = r • mode a.1 n := by
  rw [smul_val, mode_smul]

theorem mode_sum_val {ι : Type*} (s : Finset ι) (f : ι → Fld M) (n : ℤ) (x : M) :
    mode (∑ i ∈ s, f i).1 n x = ∑ i ∈ s, mode (f i).1 n x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_val, mode_zero, LinearMap.zero_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_val, mode_add,
      LinearMap.add_apply, ih]

/-- The first of the two sums in the commutator formula. -/
theorem sum_square_first {K : ℕ} (m n : ℤ) (s : ℕ) (f : ℕ → M) (hf : ∀ r, K ≤ r → f r = 0) :
    ∑ i ∈ range K, ∑ j ∈ range K, (((-1 : ℂ) ^ i * gBinom m i) * ((-1 : ℂ) ^ j * gBinom n j) *
      gBinom (m - i) s) • f (i + j) =
        ∑ r ∈ range K, ((-1 : ℂ) ^ r * (gBinom m s * gBinom (m + n - s) r)) • f r := by
  rw [sum_square_eq_antidiagonal K _ fun i j hij => by rw [hf _ hij, smul_zero]]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sum_gBinom_sub, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel' hi']
  congr 1
  have e : (-1 : ℂ) ^ r = (-1) ^ i * (-1) ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [e]
  ring

/-- The second of the two sums in the commutator formula. -/
theorem sum_square_second {K : ℕ} (m n : ℤ) (s : ℕ) (hs : s ≤ K) (f : ℤ → M)
    (hf : ∀ r : ℤ, (K : ℤ) - s ≤ r → f r = 0) :
    ∑ i ∈ range K, ∑ j ∈ range K, (((-1 : ℂ) ^ i * gBinom m i) * ((-1 : ℂ) ^ j * gBinom n j) *
      gBinom (i : ℤ) s) • f ((i + j : ℕ) - s) =
        ∑ r ∈ range K, ((-1 : ℂ) ^ (r + s) * (gBinom m s * gBinom (m + n - s) r)) • f r := by
  rw [sum_square_eq_antidiagonal K _ fun i j hij => by rw [hf _ (by omega), smul_zero]]
  have h1 : ∀ t : ℕ, ∑ i ∈ range (t + 1), (((-1 : ℂ) ^ i * gBinom m i) *
      ((-1 : ℂ) ^ (t - i) * gBinom n (t - i)) * gBinom (i : ℤ) s) • f ((i + (t - i) : ℕ) - s) =
        ((-1 : ℂ) ^ t * ∑ i ∈ range (t + 1), gBinom m i * gBinom n (t - i) * gBinom (i : ℤ) s) •
          f (t - s) := by
    intro t
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel' hi']
    congr 1
    have e : (-1 : ℂ) ^ t = (-1) ^ i * (-1) ^ (t - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [e]
    ring
  simp only [h1]
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun t ht => by
    rw [sum_gBinom_natCast_of_lt m n (Finset.mem_range.mp ht), mul_zero, zero_smul], zero_add,
    add_comm s L, Finset.sum_range_add (n := L) (m := s),
      Finset.sum_eq_zero (s := range s) fun r _ => by
      rw [hf _ (by push_cast; omega), smul_zero], add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_gBinom_natCast, add_comm s r]
  congr 2
  push_cast
  ring

/-- **The commutator formula for the products of fields**: for mutually local fields `a`, `b` and
every field `c`,

  `a₍ₘ₎(b₍ₙ₎c) = b₍ₙ₎(a₍ₘ₎c) + ∑_s C(m, s) (a₍ₛ₎b)₍ₘ₊ₙ₋ₛ₎c`. -/
theorem prod_commutator {a b : Fld M} (h : Local a.1 b.1) {S : ℕ}
    (hS : ∀ s : ℕ, S ≤ s → prod s a b = 0) (c : Fld M) (m n : ℤ) :
    prod m a (prod n b c) = prod n b (prod m a c) +
      ∑ s ∈ range S, gBinom m s • prod (m + n - s) (prod s a b) c := by
  refine ext_mode fun N x => ?_
  rw [add_val, mode_add, LinearMap.add_apply, ← sub_eq_iff_eq_add', mode_sum_val]
  -- a common bound for all sums
  obtain ⟨K₀, hK₀⟩ := exists_bound a b c m n N x
  choose R hR using fun s : ℕ => mode_eventually_zero (prod s a b) x
  set K := K₀ + S + ∑ s ∈ range S, (R s).toNat with hKdef
  have hRK : ∀ s < S, ∀ r : ℤ, (K : ℤ) - s ≤ r → mode (prod s a b).1 r x = 0 := by
    intro s hs r hr
    have h1 : (R s).toNat ≤ ∑ s ∈ range S, (R s).toNat :=
      Finset.single_le_sum (f := fun s => (R s).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
    exact hR s r (by omega)
  have hB := hK₀ K (by omega)
  have eN := neg_abs_le N
  have hsgn : ∀ s : ℕ, (-1 : ℂ) ^ (m + n - s) = (-1) ^ m * (-1) ^ n * (-1) ^ s := by
    intro s
    have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    rw [zpow_sub₀ h1, zpow_add₀ h1, zpow_natCast, div_eq_mul_inv, ← inv_pow, inv_neg, inv_one]
  rw [mode_prod_prod_sub hB]
  -- the terms, sorted by the products of `a` and `b`
  have hterm : ∀ i j : ℕ, (((-1 : ℂ) ^ i * gBinom m i) * ((-1 : ℂ) ^ j * gBinom n j)) •
      ((mode a.1 (m - i) (mode b.1 (n - j) (mode c.1 (N + i + j) x)) -
          mode b.1 (n - j) (mode a.1 (m - i) (mode c.1 (N + i + j) x))) -
        ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n) • mode c.1 (m + n + N - i - j)
          (mode a.1 i (mode b.1 j x) - mode b.1 j (mode a.1 i x))) =
      ∑ s ∈ range S, ((((-1 : ℂ) ^ i * gBinom m i) * ((-1 : ℂ) ^ j * gBinom n j) *
          gBinom (m - i) s) • mode (prod s a b).1 (m + n - s - (i + j : ℕ))
            (mode c.1 (N + (i + j : ℕ)) x) -
        ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n) • (((-1 : ℂ) ^ i * gBinom m i) *
          ((-1 : ℂ) ^ j * gBinom n j) * gBinom (i : ℤ) s) • mode c.1
            (m + n - s + N - ((i + j : ℕ) - s : ℤ)) (mode (prod s a b).1 ((i + j : ℕ) - s) x)) := by
    intro i j
    rw [mode_commutator_eq_sum h hS, mode_commutator_eq_sum h hS, map_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show (m - i + (n - j) - s : ℤ) = m + n - s - (i + j : ℕ) by push_cast; ring,
      show (N + i + j : ℤ) = N + (i + j : ℕ) by push_cast; ring,
      show (m + n - s + N - ((i + j : ℕ) - s : ℤ) : ℤ) = m + n + N - i - j by push_cast; ring,
      show ((i + j : ℕ) - s : ℤ) = i + j - s by push_cast; ring, map_smul]
    module
  simp only [hterm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.mp hs
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sum_square_first (K := K) m n s (fun r => mode (prod s a b).1 (m + n - s - (r : ℕ))
      (mode c.1 (N + (r : ℕ)) x)) (fun r hr => by rw [hB.c_x _ (by omega), map_zero]),
    sum_square_second (K := K) m n s (by omega) (fun r => mode c.1 (m + n - s + N - r)
      (mode (prod s a b).1 r x)) (fun r hr => by rw [hRK s hs' r hr, map_zero]),
    mode_smul_val, LinearMap.smul_apply,
    mode_prod_eq_sum (prod s a b) c (m + n - s) N x (K := K) (fun r hr => hRK s hs' r (by omega))
      (fun r hr => hB.c_x _ (by omega)), Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsgn, pow_add]
  module

/-! ## §4  The derivative -/

theorem mode_deriv_val (a : Fld M) (n : ℤ) (x : M) :
    mode (Fld.deriv a).1 n x = (-(n : ℂ)) • mode a.1 (n - 1) x := by
  rw [deriv_val, VOA.mode_deriv, ← Int.cast_smul_eq_zsmul ℂ, LinearMap.smul_apply, Int.cast_neg]

theorem gBinom_one_right (m : ℤ) : gBinom m 1 = m := by
  rw [gBinom, Finset.prod_range_one, Nat.factorial_one, Nat.cast_zero, sub_zero,
    Nat.cast_one, div_one]

theorem sub_mul_gBinom (m : ℤ) (i : ℕ) : ((m : ℂ) - i) * gBinom m i = m * gBinom (m - 1) i := by
  have h := gBinom_mul_gBinom_sub m i 1
  rw [gBinom_one_right, gBinom_one_right, Nat.cast_one] at h
  rw [mul_comm, ← h]
  push_cast
  ring

theorem succ_mul_gBinom (m : ℤ) (i : ℕ) :
    ((i : ℂ) + 1) * gBinom m (i + 1) = m * gBinom (m - 1) i := by
  have h := gBinom_add_mul m 1 i
  rw [gBinom_one_right, gBinom_one_right, Nat.cast_one, add_comm 1 i] at h
  rw [mul_comm, ← h]
  push_cast
  ring

/-- **The derivative of a product**: `∂(a₍ₙ₎b) = a₍ₙ₎∂b − n a₍ₙ₋₁₎b`. -/
theorem deriv_prod (n : ℤ) (a b : Fld M) :
    Fld.deriv (prod n a b) = prod n a (Fld.deriv b) - (n : ℂ) • prod (n - 1) a b := by
  refine ext_mode fun N x => ?_
  obtain ⟨A, hA⟩ := mode_eventually_zero a x
  obtain ⟨B, hB⟩ := mode_eventually_zero b x
  set K := A.toNat + B.toNat + N.natAbs + 1 with hK
  have ha : ∀ i : ℕ, K ≤ i → mode a.1 i x = 0 := fun i hi => hA i (by omega)
  have hb : ∀ i : ℕ, K ≤ i → mode b.1 (N - 1 + i) x = 0 := fun i hi => hB _ (by omega)
  have e1 : mode (prod n a (Fld.deriv b) - (n : ℂ) • prod (n - 1) a b).1 N x =
      mode (prod n a (Fld.deriv b)).1 N x - (n : ℂ) • mode (prod (n - 1) a b).1 N x := by
    rw [sub_eq_add_neg, ← neg_smul, add_val, mode_add, LinearMap.add_apply, mode_smul_val,
      LinearMap.smul_apply, neg_smul, ← sub_eq_add_neg]
  rw [e1, mode_deriv_val, mode_prod_eq_sum a b n (N - 1) x (K := K + 1)
    (fun i hi => ha i (by omega))
      (fun i hi => hb i (by omega)),
    mode_prod_eq_sum a (Fld.deriv b) n N x (K := K + 1) (fun i hi => ha i (by omega))
      (fun i hi => by
      rw [mode_deriv_val, show N + i - 1 = N - 1 + i by ring, hb i (by omega), smul_zero]),
    mode_prod_eq_sum a b (n - 1) N x (K := K) ha (fun i hi => hB _ (by omega))]
  -- the terms of the sums
  set P : ℕ → M := fun i => mode a.1 (n - i) (mode b.1 (N - 1 + i) x) with hP
  set R : ℕ → M := fun i => mode b.1 (n + N - 1 - i) (mode a.1 i x) with hR
  have h0 : (-1 : ℂ) ^ (n - 1) = -(-1 : ℂ) ^ n := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
    ring
  have t1 : ∀ i : ℕ, (mode a.1 (n - i) (mode b.1 (N - 1 + i) x) -
      (-1 : ℂ) ^ n • mode b.1 (n + (N - 1) - i) (mode a.1 i x)) = P i - (-1 : ℂ) ^ n • R i := by
    intro i
    rw [hP, hR]
    dsimp only
    rw [show n + (N - 1) - (i : ℤ) = n + N - 1 - i by ring]
  have t2 : ∀ i : ℕ, (mode a.1 (n - i) (mode (Fld.deriv b).1 (N + i) x) -
      (-1 : ℂ) ^ n • mode (Fld.deriv b).1 (n + N - i) (mode a.1 i x)) =
        (-((N : ℂ) + i)) • P i + ((-1 : ℂ) ^ n * ((n : ℂ) + N - i)) • R i := by
    intro i
    rw [mode_deriv_val, mode_deriv_val, map_smul, hP, hR]
    dsimp only
    rw [show N + (i : ℤ) - 1 = N - 1 + i by ring, show n + N - (i : ℤ) - 1 = n + N - 1 - i by ring]
    push_cast
    module
  have t3 : ∀ i : ℕ, (mode a.1 (n - 1 - i) (mode b.1 (N + i) x) -
      (-1 : ℂ) ^ (n - 1) • mode b.1 (n - 1 + N - i) (mode a.1 i x)) =
        P (i + 1) + (-1 : ℂ) ^ n • R i := by
    intro i
    rw [h0, hP, hR]
    dsimp only
    rw [show n - ((i + 1 : ℕ) : ℤ) = n - 1 - i by push_cast; ring,
      show N - 1 + ((i + 1 : ℕ) : ℤ) = N + i by push_cast; ring,
      show n - 1 + N - (i : ℤ) = n + N - 1 - i by ring]
    module
  simp only [t1, t2, t3]
  have hRK : R K = 0 := by
    rw [hR]
    dsimp only
    rw [ha K le_rfl, map_zero]
  -- the first sums cancel after a shift of the index
  have s1 : ∑ i ∈ range (K + 1), (((-1 : ℂ) ^ i * gBinom n i) * i) • P i =
      -∑ i ∈ range K, ((n : ℂ) * ((-1 : ℂ) ^ i * gBinom (n - 1) i)) • P (i + 1) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_smul, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_smul]
    congr 1
    have h := succ_mul_gBinom n i
    push_cast
    rw [pow_succ]
    linear_combination (-(-1 : ℂ) ^ i) * h
  have s2 : ∑ i ∈ range (K + 1), (((-1 : ℂ) ^ i * gBinom n i) * ((n : ℂ) - i)) • R i =
      ∑ i ∈ range K, ((n : ℂ) * ((-1 : ℂ) ^ i * gBinom (n - 1) i)) • R i := by
    rw [Finset.sum_range_succ, hRK, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    linear_combination ((-1 : ℂ) ^ i) * sub_mul_gBinom n i
  have k1 : (-(N : ℂ)) • ∑ i ∈ range (K + 1), ((-1 : ℂ) ^ i * gBinom n i) •
        (P i - (-1 : ℂ) ^ n • R i) -
      ∑ i ∈ range (K + 1), ((-1 : ℂ) ^ i * gBinom n i) •
        ((-((N : ℂ) + i)) • P i + ((-1 : ℂ) ^ n * ((n : ℂ) + N - i)) • R i) =
      ∑ i ∈ range (K + 1), (((-1 : ℂ) ^ i * gBinom n i) * i) • P i -
        (-1 : ℂ) ^ n • ∑ i ∈ range (K + 1), (((-1 : ℂ) ^ i * gBinom n i) *
          ((n : ℂ) - i)) • R i := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  have k2 : (n : ℂ) • ∑ i ∈ range K, ((-1 : ℂ) ^ i * gBinom (n - 1) i) •
        (P (i + 1) + (-1 : ℂ) ^ n • R i) =
      ∑ i ∈ range K, ((n : ℂ) * ((-1 : ℂ) ^ i * gBinom (n - 1) i)) • P (i + 1) +
        (-1 : ℂ) ^ n • ∑ i ∈ range K, ((n : ℂ) * ((-1 : ℂ) ^ i * gBinom (n - 1) i)) • R i := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  rw [s1, s2] at k1
  rw [k2]
  refine eq_sub_of_add_eq ?_
  rw [sub_eq_iff_eq_add] at k1
  rw [k1]
  abel

end Fld

end

end VOA
