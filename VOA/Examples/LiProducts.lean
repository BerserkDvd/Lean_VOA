/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.EvenJacobi
import VOA.Examples.LiJacobi

/-!
# Products twisted by a current

Let `V` be a vertex superalgebra with a translation operator `T`, and let `h` be a current with Li's
operators `E_k` (`Examples.LiOperators`).  The *twisted products* of two states are

  `b^h₍ₙ₎x = ∑_k (E_k b)₍ₙ₋ₖ₎x`   (`LiOp.tw`).

* **The Jacobi identity** (`LiOp.tw_jacobi`).  If `u` is an even state of charge zero, `h₍₀₎u = 0`,
  then the twisted products by `u` and by every even state `b` satisfy the Jacobi identity.  It is a
  case of the statement of `Examples.LiJacobi`.  Nothing is assumed about the charge of `b`; for a
  state `b` of charge `q` the fields `z^q ∑ b^h₍ₙ₎z^{−n−1}` with the correct power of `z` need not
  have integral exponents.
* **Skew symmetry** (`LiOp.sum_divS_tw`).  Let `C_l` be the coefficients of
  `exp (∑_{m ≥ 1} h₍₋ₘ₎ z^m/m)`.  Then

    `∑_i (−1)^i (T + h₍₋₁₎)^i/i! (b^h₍ᵢ₊ₘ₎a) = (−1)^{m+1} ∑_l C_l ∑_k (−1)^k a₍ₗ₊ₘ₋ₖ₎(E_k b)`.

  It is the skew symmetry of `V` together with `exp (z(T + h₍₋₁₎)) = C(z) exp (zT)`
  (`LiOp.divS_eq`).

## Main declarations

* `LiOp.tw`, `LiOp.tw_eq_sum`, **`LiOp.tw_jacobi`**.
* `LiOp.cre`, `LiOp.cre_succ` — the exponential of the creation modes of a current.
* `LiOp.divS`, `LiOp.divS_eq`, `LiOp.sum_divS_divT`, **`LiOp.sum_divS_tw`**.
-/

namespace VOA.LiOp

open Sl2SemiInfinite
open Module (End)
open Finset (range)

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {h : M}

/-! ## §1  The twisted products -/

variable (W h) in
/-- **The twisted products** `b^h₍ₙ₎x = ∑_k (E_k b)₍ₙ₋ₖ₎x`. -/
def tw (n : ℤ) (b x : M) : M := ∑ᶠ k : ℕ, mode (W.Y (E W h k b)) (n - k) x

theorem tw_eq_sum {b : M} {K : ℕ} (hK : ∀ k : ℕ, K ≤ k → E W h k b = 0) (n : ℤ) (x : M) :
    tw W h n b x = ∑ k ∈ range K, mode (W.Y (E W h k b)) (n - k) x := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  refine hk ?_
  change mode (W.Y (E W h k b)) (n - k) x = 0
  rw [hK k (not_lt.mp hlt), map_zero, mode_zero, LinearMap.zero_apply]

/-- The twisted products by a state that is killed by the positive modes of the current. -/
theorem tw_of_primary {b : M} (hb : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 1) b = 0) (n : ℤ) (x : M) :
    tw W h n b x = mode (W.Y b) n x := by
  have hE : ∀ k : ℕ, 1 ≤ k → E W h k b = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    refine (smul_eq_zero.mp ((E_succ W h j b).trans ?_)).resolve_left hne
    exact Finset.sum_eq_zero fun m _ => by rw [hb m, map_zero, smul_zero]
  rw [tw_eq_sum hE, Finset.sum_range_one, E_zero, Nat.cast_zero, sub_zero]
  rfl

theorem tw_add_left {b b' : M} (hb : ∃ K, ∀ k : ℕ, K ≤ k → E W h k b = 0)
    (hb' : ∃ K, ∀ k : ℕ, K ≤ k → E W h k b' = 0) (n : ℤ) (x : M) :
    tw W h n (b + b') x = tw W h n b x + tw W h n b' x := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨L, hL⟩ := hb'
  have h1 : ∀ k : ℕ, max K L ≤ k → E W h k b = 0 := fun k hk => hK k (le_trans (le_max_left _ _) hk)
  have h2 : ∀ k : ℕ, max K L ≤ k → E W h k b' = 0 := fun k hk =>
    hL k (le_trans (le_max_right _ _) hk)
  rw [tw_eq_sum h1, tw_eq_sum h2, tw_eq_sum (K := max K L) fun k hk => by
    rw [map_add, h1 k hk, h2 k hk, add_zero], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_add, mode_add, LinearMap.add_apply]

theorem tw_smul_left (c : ℂ) {b : M} (hb : ∃ K, ∀ k : ℕ, K ≤ k → E W h k b = 0) (n : ℤ) (x : M) :
    tw W h n (c • b) x = c • tw W h n b x := by
  obtain ⟨K, hK⟩ := hb
  rw [tw_eq_sum hK, tw_eq_sum (K := K) fun k hk => by rw [map_smul, hK k hk, smul_zero],
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, mode_smul, LinearMap.smul_apply]

theorem tw_add_right {b : M} (hb : ∃ K, ∀ k : ℕ, K ≤ k → E W h k b = 0) (n : ℤ) (x y : M) :
    tw W h n b (x + y) = tw W h n b x + tw W h n b y := by
  obtain ⟨K, hK⟩ := hb
  simp only [tw_eq_sum hK, map_add, Finset.sum_add_distrib]

theorem tw_smul_right (c : ℂ) {b : M} (hb : ∃ K, ∀ k : ℕ, K ≤ k → E W h k b = 0) (n : ℤ) (x : M) :
    tw W h n b (c • x) = c • tw W h n b x := by
  obtain ⟨K, hK⟩ := hb
  simp only [tw_eq_sum hK, map_smul, Finset.smul_sum]

/-! ## §2  The Jacobi identity -/

/-- The twisted products are the modes of the twisted fields of charge zero. -/
theorem tw_eq_mode (hn : Nilpotent W h) (n : ℤ) (b x : M) :
    tw W h n b x = mode (chargeY hn W.Y 0 b) n x := by
  obtain ⟨K, hK⟩ := hn b
  rw [tw_eq_sum hK, chargeY_mode hn W.Y 0 b hK]
  simp only [add_zero]

/-- **The Jacobi identity of the twisted products** for an even state `u` of charge zero and every
even state `b`, with finite sums over all sufficiently long ranges. -/
theorem tw_jacobi (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) (hn : Nilpotent W h)
    {u b : M} (hu0 : mode (W.Y h) 0 u = 0) (hue : u ∈ W.parity 0) (hbe : b ∈ W.parity 0) (x : M)
    (ℓ m n : ℤ) : ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
          (tw W h (ℓ + m - i) u (tw W h (n + i) b x) -
            negOnePow ℓ • tw W h (ℓ + n - i) b (tw W h (m + i) u x)) =
        ∑ i ∈ range J, cbz m i • tw W h (m + n - i) (mode (W.Y u) (ℓ + i) b) x := by
  have h1 := chargeY_jacobi hn W.Y H hh (q := 0) 0 (v := b) (x := x)
    (by rw [hu0, Int.cast_zero, zero_smul]) (fun r p ℓ m n =>
      H.even_jacobi_sum (E_mem_even hh.even r hue) (E_mem_even hh.even p hbe) x ℓ m n) ℓ m n
  simpa only [tw_eq_mode hn, JacobiSum, add_zero] using h1

/-! ## §3  The exponential of the creation modes -/

variable (W h) in
/-- **The coefficients of** `exp (∑_{m ≥ 1} h₍₋ₘ₎ z^m/m)`, by the recursion
`(l + 1) C_{l+1} = ∑_{m ≤ l} h₍₋ₘ₋₁₎ C_{l−m}`. -/
def cre : ℕ → End ℂ M
  | 0 => 1
  | l + 1 => ((l : ℂ) + 1)⁻¹ • ∑ m ∈ (range (l + 1)).attach,
      mode (W.Y h) (-((m : ℕ) : ℤ) - 1) * cre (l - m)
termination_by l => l
decreasing_by omega

@[simp] theorem cre_zero : cre W h 0 = 1 := by rw [cre]

theorem cre_succ (l : ℕ) (x : M) : ((l : ℂ) + 1) • cre W h (l + 1) x =
    ∑ m ∈ range (l + 1), mode (W.Y h) (-(m : ℤ) - 1) (cre W h (l - m) x) := by
  have hne : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  rw [cre, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hne, one_smul, LinearMap.sum_apply,
    ← Finset.sum_attach (range (l + 1))]
  rfl

/-- The negative modes of a current commute. -/
theorem IsCurrent.comm_neg (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c)
    (i j : ℕ) (x : M) : mode (W.Y h) (-(i : ℤ) - 1) (mode (W.Y h) (-(j : ℤ) - 1) x) =
      mode (W.Y h) (-(j : ℤ) - 1) (mode (W.Y h) (-(i : ℤ) - 1) x) := by
  have h1 := NPCalc.comm_apply H hh.even hh.even 2 (fun j hj => hh.other j (by omega))
    (-(i : ℤ) - 1) (-(j : ℤ) - 1) x
  rw [koszul_zero_left, one_smul] at h1
  rw [h1, Finset.sum_range_succ, Finset.sum_range_one, hh.other 0 (by omega), map_zero, mode_zero,
    LinearMap.zero_apply, smul_zero, zero_add, Nat.cast_one, hh.one, map_smul, mode_smul,
    LinearMap.smul_apply, NPCalc.vacuum_mode, ite_eq_right (by omega), smul_zero, smul_zero,
    add_zero]

/-- `T h₍₋ₘ₋₁₎ = h₍₋ₘ₋₁₎ T + (m + 1) h₍₋ₘ₋₂₎`. -/
theorem T_neg_mode (H : TranslationCovariant W) (m : ℕ) (x : M) :
    H.T (mode (W.Y h) (-(m : ℤ) - 1) x) = mode (W.Y h) (-(m : ℤ) - 1) (H.T x) +
      ((m : ℂ) + 1) • mode (W.Y h) (-((m + 1 : ℕ) : ℤ) - 1) x := by
  have h1 := LinearMap.congr_fun (H.comm_Ycoeff h (m : ℤ)) x
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ] at h1
  rw [mode_apply, mode_apply, show -(-(m : ℤ) - 1) - 1 = m by ring,
    show -(-((m + 1 : ℕ) : ℤ) - 1) - 1 = (m : ℤ) + 1 by push_cast; ring]
  rw [sub_eq_iff_eq_add'.mp h1]
  push_cast
  rfl

/-- `(T + h₍₋₁₎) C_l = C_l T + (l + 1) C_{l+1}`. -/
theorem T_cre (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) (l : ℕ) (x : M) :
    H.T (cre W h l x) + mode (W.Y h) (-1) (cre W h l x) =
      cre W h l (H.T x) + ((l : ℂ) + 1) • cre W h (l + 1) x := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  rcases l with _ | l
  · rw [cre_succ, cre_zero, Finset.sum_range_one, Nat.sub_zero, cre_zero, Nat.cast_zero, neg_zero,
      zero_sub]
    rfl
  have hne : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  refine smul_right_injective M hne ?_
  change ((l : ℂ) + 1) • _ = ((l : ℂ) + 1) • _
  -- the recursion, with the modes moved to the left
  have h1 : ((l : ℂ) + 1) • H.T (cre W h (l + 1) x) =
      ∑ m ∈ range (l + 1), (mode (W.Y h) (-(m : ℤ) - 1) (cre W h (l - m) (H.T x)) +
        ((l - m : ℕ) + 1 : ℂ) • mode (W.Y h) (-(m : ℤ) - 1) (cre W h (l - m + 1) x) -
        mode (W.Y h) (-1) (mode (W.Y h) (-(m : ℤ) - 1) (cre W h (l - m) x)) +
        ((m : ℂ) + 1) • mode (W.Y h) (-((m + 1 : ℕ) : ℤ) - 1) (cre W h (l - m) x)) := by
    rw [← map_smul, cre_succ, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 := ih (l - m) (by omega)
    rw [T_neg_mode H, eq_sub_of_add_eq h2, map_sub, map_add, map_smul]
    have h3 := hh.comm_neg H m 0 (cre W h (l - m) x)
    rw [Nat.cast_zero, neg_zero, zero_sub] at h3
    rw [h3]
  have h4 : ∑ m ∈ range (l + 1), (((l - m : ℕ) + 1 : ℂ) • mode (W.Y h) (-(m : ℤ) - 1)
      (cre W h (l - m + 1) x) +
        ((m : ℂ) + 1) • mode (W.Y h) (-((m + 1 : ℕ) : ℤ) - 1) (cre W h (l - m) x)) =
      ((l : ℂ) + 1) • ((((l + 1 : ℕ) : ℂ) + 1) • cre W h (l + 1 + 1) x) := by
    rw [cre_succ, Finset.smul_sum, Finset.sum_add_distrib]
    have h5 : ∑ m ∈ range (l + 1), ((l - m : ℕ) + 1 : ℂ) • mode (W.Y h) (-(m : ℤ) - 1)
        (cre W h (l - m + 1) x) =
        ∑ m ∈ range (l + 1 + 1), ((l : ℂ) + 1 - m) • mode (W.Y h) (-(m : ℤ) - 1)
          (cre W h (l + 1 - m) x) := by
      rw [Finset.sum_range_succ _ (l + 1), Nat.cast_succ, sub_self, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Nat.cast_sub hm', show l - m + 1 = l + 1 - m by omega]
      congr 1
      ring
    have h6 : ∑ m ∈ range (l + 1), ((m : ℂ) + 1) • mode (W.Y h) (-((m + 1 : ℕ) : ℤ) - 1)
        (cre W h (l - m) x) =
        ∑ m ∈ range (l + 1 + 1), (m : ℂ) • mode (W.Y h) (-(m : ℤ) - 1)
          (cre W h (l + 1 - m) x) := by
      rw [Finset.sum_range_succ' _ (l + 1), Nat.cast_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.succ_sub_succ]
      congr 1
      push_cast
      ring
    rw [h5, h6, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← add_smul]
    congr 1
    ring
  have h7 : ∑ m ∈ range (l + 1), mode (W.Y h) (-1) (mode (W.Y h) (-(m : ℤ) - 1)
      (cre W h (l - m) x)) = ((l : ℂ) + 1) • mode (W.Y h) (-1) (cre W h (l + 1) x) := by
    rw [← map_sum, ← cre_succ, map_smul]
  have h8 : ∑ m ∈ range (l + 1), mode (W.Y h) (-(m : ℤ) - 1) (cre W h (l - m) (H.T x)) =
      ((l : ℂ) + 1) • cre W h (l + 1) (H.T x) := (cre_succ l _).symm
  rw [smul_add, h1, smul_add, ← h4, ← h7, ← h8]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-! ## §4  Skew symmetry -/

/-- The divided powers of `T + h₍₋₁₎`. -/
def divS (H : TranslationCovariant W) (h : M) (i : ℕ) : End ℂ M :=
  ((i.factorial : ℂ)⁻¹) • (H.T + mode (W.Y h) (-1)) ^ i

@[simp] theorem divS_zero (H : TranslationCovariant W) (h : M) : divS H h 0 = 1 := by simp [divS]

theorem S_divS (H : TranslationCovariant W) (h : M) (i : ℕ) (x : M) :
    H.T (divS H h i x) + mode (W.Y h) (-1) (divS H h i x) =
      ((i : ℂ) + 1) • divS H h (i + 1) x := by
  have hne : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [← LinearMap.add_apply, divS, divS, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    smul_smul, pow_succ', Module.End.mul_apply, Nat.factorial_succ]
  congr 1
  push_cast
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- `exp (z(T + h₍₋₁₎)) = C(z) exp (zT)`. -/
theorem divS_eq (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) (k : ℕ) (x : M) :
    divS H h k x = ∑ l ∈ range (k + 1), cre W h l (H.divT (k - l) x) := by
  induction k with
  | zero => rw [divS_zero, Finset.sum_range_one, cre_zero, Nat.sub_zero, H.divT_zero]; rfl
  | succ k ih =>
    have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    refine smul_right_injective M hne ?_
    change ((k : ℂ) + 1) • _ = ((k : ℂ) + 1) • _
    rw [← S_divS, ih, map_sum, map_sum, ← Finset.sum_add_distrib]
    have h1 : ∀ l ∈ range (k + 1), H.T (cre W h l (H.divT (k - l) x)) +
        mode (W.Y h) (-1) (cre W h l (H.divT (k - l) x)) =
        (((k - l : ℕ) : ℂ) + 1) • cre W h l (H.divT (k + 1 - l) x) +
          ((l : ℂ) + 1) • cre W h (l + 1) (H.divT (k - l) x) := fun l hl => by
      rw [T_cre H hh, H.T_divT, map_smul,
        show k - l + 1 = k + 1 - l by have := Finset.mem_range.mp hl; omega]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.smul_sum]
    have h5 : ∑ l ∈ range (k + 1), (((k - l : ℕ) : ℂ) + 1) • cre W h l (H.divT (k + 1 - l) x) =
        ∑ l ∈ range (k + 1 + 1), ((k : ℂ) + 1 - l) • cre W h l (H.divT (k + 1 - l) x) := by
      rw [Finset.sum_range_succ _ (k + 1), Nat.cast_succ, sub_self, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
      congr 1
      ring
    have h6 : ∑ l ∈ range (k + 1), ((l : ℂ) + 1) • cre W h (l + 1) (H.divT (k - l) x) =
        ∑ l ∈ range (k + 1 + 1), (l : ℂ) • cre W h l (H.divT (k + 1 - l) x) := by
      rw [Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.succ_sub_succ, Nat.cast_succ]
    rw [h5, h6, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_smul]
    congr 1
    ring

/-- `∑_{i + j = l} (−1)^j T^{(i)} T^{(j)} = δ_{l,0}`. -/
theorem sum_divT_divT (H : TranslationCovariant W) (l : ℕ) (x : M) :
    ∑ j ∈ range (l + 1), (-1 : ℂ) ^ j • H.divT (l - j) (H.divT j x) = if l = 0 then x else 0 := by
  have h1 : ∀ j ∈ range (l + 1), (-1 : ℂ) ^ j • H.divT (l - j) (H.divT j x) =
      ((l.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ j * (l.choose j : ℂ))) • (H.T ^ l) x := by
    intro j hj
    have hj' : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : ((l.choose j : ℕ) : ℂ) * ((j.factorial : ℂ) * ((l - j).factorial : ℂ)) =
        (l.factorial : ℂ) := by
      rw [← Nat.choose_mul_factorial_mul_factorial hj']
      push_cast
      ring
    have h3 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have h4 : ((l - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (l - j).factorial_ne_zero
    have h5 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    rw [TranslationCovariant.divT, TranslationCovariant.divT, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hj',
      smul_smul, smul_smul]
    congr 1
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h5, ← h2]
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, ← Finset.mul_sum]
  have h2 : ∑ j ∈ range (l + 1), (-1 : ℂ) ^ j * (l.choose j : ℂ) = if l = 0 then 1 else 0 := by
    have h3 := Int.alternating_sum_range_choose (n := l)
    have h4 := congrArg (Int.cast (R := ℂ)) h3
    push_cast at h4
    rw [h4]
  rw [h2]
  split_ifs with h0
  · subst h0
    simp
  · rw [mul_zero, zero_smul]

/-- `∑_{i + j = l} (−1)^j (T + h₍₋₁₎)^{(i)} T^{(j)} = C_l`. -/
theorem sum_divS_divT (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) (l : ℕ) (x : M) :
    ∑ j ∈ range (l + 1), (-1 : ℂ) ^ j • divS H h (l - j) (H.divT j x) = cre W h l x := by
  have h1 : ∀ j ∈ range (l + 1), (-1 : ℂ) ^ j • divS H h (l - j) (H.divT j x) =
      ∑ a ∈ range (l - j + 1), (-1 : ℂ) ^ j • cre W h a (H.divT (l - j - a) (H.divT j x)) :=
    fun j _ => by rw [divS_eq H hh, Finset.smul_sum]
  have h2 : ∀ a ∈ range (l + 1), ∑ j ∈ range (l - a + 1),
      (-1 : ℂ) ^ j • cre W h a (H.divT (l - j - a) (H.divT j x)) =
        if a = l then cre W h l x else 0 := by
    intro a ha
    have ha' : a ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h3 := congrArg (cre W h a) (sum_divT_divT H (l - a) x)
    rw [map_sum] at h3
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (h3.trans ?_)
    · rw [map_smul, show l - j - a = l - a - j by omega]
    · by_cases h0 : a = l
      · rw [ite_eq_left (by omega), ite_eq_left h0, h0]
      · rw [ite_eq_right (by omega), ite_eq_right h0, map_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm' (t' := range (l + 1)) (s' := fun a =>
    range (l - a + 1)) (fun j a => by simp only [Finset.mem_range]; omega),
    Finset.sum_congr rfl h2, Finset.sum_ite_eq' (range (l + 1)) l, ite_eq_left
      (Finset.self_mem_range_succ l)]

/-- **Skew symmetry for the twisted products**: for even states `a`, `b`

  `∑_i (−1)^i (T + h₍₋₁₎)^{(i)} (b^h₍ᵢ₊ₘ₎a) = (−1)^{m+1} ∑_l C_l ∑_k (−1)^k a₍ₗ₊ₘ₋ₖ₎(E_k b)`,

where the sums run over all sufficiently long ranges. -/
theorem sum_divS_tw (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) {a b : M}
    (ha : a ∈ W.parity 0) (hb : b ∈ W.parity 0) {K : ℕ} (hK : ∀ k : ℕ, K ≤ k → E W h k b = 0)
    (m : ℤ) {L : ℕ} (hL : ∀ l : ℕ, L ≤ l → ∀ k ∈ range K,
      mode (W.Y a) (l + m - k) (E W h k b) = 0) :
    ∑ i ∈ range (L + 1), (-1 : ℂ) ^ i • divS H h i (tw W h (i + m) b a) =
      negOnePow (m + 1) • ∑ l ∈ range (L + 1), cre W h l
        (∑ k ∈ range K, (-1 : ℂ) ^ k • mode (W.Y a) (l + m - k) (E W h k b)) := by
  have hone : ∀ k : ℕ, negOnePow (-(k : ℤ)) = (-1 : ℂ) ^ k := fun k => by
    rw [← negOnePow_natCast, negOnePow, negOnePow]
    simp only [even_neg]
  -- the twisted products by skew symmetry
  have h1 : ∀ i ∈ range (L + 1), (-1 : ℂ) ^ i • divS H h i (tw W h (i + m) b a) =
      ∑ j ∈ range (L + 1), ∑ k ∈ range K, (negOnePow (m + 1) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ j) •
        divS H h i (H.divT j (mode (W.Y a) ((i + j : ℕ) + m - k) (E W h k b))) := by
    intro i _
    rw [tw_eq_sum hK, map_sum, Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [H.skew_sum ha (E_mem_even hh.even k hb) (K := L + 1) (i + m - k) fun j hj => by
      have h2 := hL (i + j) (by omega) k hk
      rwa [show ((i + j : ℕ) : ℤ) + m - k = i + m - k + j by push_cast; ring] at h2, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_smul, show (i : ℤ) + m - k + j = ((i + j : ℕ) : ℤ) + m - k by
      push_cast; ring]
    congr 1
    rw [show (i : ℤ) + m - k + 1 = i + (m + 1 + -(k : ℤ)) by ring, negOnePow_add, negOnePow_add,
      hone, negOnePow_natCast]
    have h3 : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (negOnePow (m + 1) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ j) * h3
  rw [Finset.sum_congr rfl h1]
  -- the terms with `i + j ≥ L` vanish
  rw [sum_square_eq L (fun i j => ∑ k ∈ range K, (negOnePow (m + 1) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ j) •
      divS H h i (H.divT j (mode (W.Y a) ((i + j : ℕ) + m - k) (E W h k b))))
    (fun i j hij => Finset.sum_eq_zero fun k hk => by
      rw [hL (i + j) (by omega) k hk, map_zero, map_zero, smul_zero]), Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← sum_divS_divT H hh, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), smul_smul, smul_smul,
    mul_assoc]

end

end VOA.LiOp
