/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnComplex

/-!
# The hatted currents of the Drinfeld–Sokolov complex of `𝔰𝔩_N`

The hatted currents `Ĵ_rs = J_rs + Γ_rs` add to each current the ghost current
`Γ_rs = ∑_k b_rk c^sk − ∑_i b_is c^ir` of the matrix unit `E_rs`.  The differential of a ghost
`b` is a hatted current, shifted by the character (`Q_b'`).  For `s ≤ r`, that is, on the lower
triangular subalgebra `𝔟₋`:

* the hatted currents act on the ghosts `b` as on `𝔤/𝔟₋` and on the ghosts `c` by the dual
  action (`comm_Jhat_b`, `comm_Jhat_c`);
* their operator products are those of the currents of `𝔟₋` at the level `ℓ + N`, the ghost
  currents contributing `N` times the trace form (`Gam_one_Gam`, `Jhat_mode_Jhat`,
  `comm_Jhat_Jhat`);
* their differentials are polynomials in the hatted currents and the ghosts `c` alone
  (`Q_Jhat`, `Q_Jhat_diag`, `Q_Jhat_lt`).

## Main declarations

* `DSSln.Data.Gam`, `Jhat` — the ghost currents and the hatted currents.
* `DSSln.Data.comm_Jhat_b`, `comm_Jhat_c` — the action on the ghosts.
* `DSSln.Data.Jhat_mode_Jhat`, `comm_Jhat_Jhat` — **the products of the hatted currents of
  `𝔟₋`.**
* `DSSln.Data.Q_Jhat`, `Q_Jhat_diag`, `Q_Jhat_lt` — their differentials.
-/

namespace VOA.DSSln

open Sl2SemiInfinite NPCalc
open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

namespace Data

variable {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ} (D : Data W N ℓ)

/-! ## The ghost currents -/

/-- The ghost current of the matrix unit `E_rs`: `∑ b_rk c^sk − ∑ b_is c^ir`. -/
noncomputable def Gam (r s : Fin N) : M := ∑ k, D.B r k (D.c s k) - ∑ i, D.B i s (D.c i r)

/-- **The hatted current** `Ĵ_rs = J_rs + Γ_rs`. -/
noncomputable def Jhat (r s : Fin N) : M := D.J r s + D.Gam r s

theorem Bc_even (a b d e : Fin N) : D.B a b (D.c d e) ∈ W.parity 0 := by
  have h := W.parity_mode _ (D.b_odd a b) _ (D.c_odd d e) (-1)
  rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h

theorem Gam_even (r s : Fin N) : D.Gam r s ∈ W.parity 0 :=
  Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ => D.Bc_even _ _ _ _)
    (Submodule.sum_mem _ fun _ _ => D.Bc_even _ _ _ _)

theorem Jhat_even (r s : Fin N) : D.Jhat r s ∈ W.parity 0 :=
  Submodule.add_mem _ (D.J_even r s) (D.Gam_even r s)

/-- The differential of a ghost `b` is the hatted current, shifted by the character. -/
theorem Q_b' (χ : ℂ) (p q : Fin N) :
    D.Q χ (D.b p q) = if p < q then D.Jhat p q + chi χ p q • W.vacuum else 0 := by
  rw [D.Q_b]
  by_cases h : p < q
  · rw [ite_eq_left h, ite_eq_left h, Jhat, Gam, Jchi]
    simp only [D.B_c, Finset.sum_neg_distrib]
    abel
  · rw [ite_eq_right h, ite_eq_right h]

/-! ## The ghost currents on the ghosts -/

theorem Bc_mode_b (a b d e r s : Fin N) (k : ℕ) :
    mode (W.Y (D.B a b (D.c d e))) k (D.b r s) =
      if k = 0 ∧ d = r ∧ e = s ∧ d < e then D.b a b else 0 := by
  rw [B, NPCalc.nprod_apply D.H (D.b_odd a b) (D.c_odd d e) k (D.b r s) 1 0
    (fun j hj => by
      rw [show (k : ℤ) + (j : ℤ) = ((k + j : ℕ) : ℤ) by push_cast; ring, D.c_b,
        ite_eq_right (fun h => by omega)])
    (fun j _ => D.b_b a b r s j), Finset.sum_range_one, Finset.sum_range_zero, smul_zero,
    add_zero, Nat.cast_zero, sub_zero, add_zero, D.c_b]
  by_cases h : k = 0 ∧ d = r ∧ e = s ∧ d < e
  · rw [ite_eq_left h, ite_eq_left h, (W.creation _).1]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem Bc_mode_c (a b d e r s : Fin N) (k : ℕ) :
    mode (W.Y (D.B a b (D.c d e))) k (D.c r s) =
      if k = 0 ∧ a = r ∧ b = s ∧ a < b then -D.c d e else 0 := by
  have e0 : mode (W.Y (D.b a b)) ((0 : ℕ) : ℤ) (D.c r s) =
      if a = r ∧ b = s ∧ a < b then W.vacuum else 0 := by
    simpa using D.b_c a b r s 0
  rw [B, NPCalc.nprod_apply D.H (D.b_odd a b) (D.c_odd d e) k (D.c r s) 0 1
    (fun j _ => by
      rw [show (k : ℤ) + (j : ℤ) = ((k + j : ℕ) : ℤ) by push_cast; ring, D.c_c])
    (fun j hj => by rw [D.b_c, ite_eq_right (fun h => by omega)]), Finset.sum_range_zero,
    zero_add, Finset.sum_range_one, koszul_one_one, neg_one_smul, e0, Nat.cast_zero, sub_zero]
  by_cases h : a = r ∧ b = s ∧ a < b
  · rw [ite_eq_left h]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left ⟨rfl, h⟩, Nat.cast_zero, zero_sub, (W.creation _).1]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
      rw [ite_eq_right (fun hh => hk hh.1),
        show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; ring,
        (W.creation _).2 _ (Int.natCast_nonneg k'), neg_zero]
  · rw [ite_eq_right h, map_zero, neg_zero, ite_eq_right (fun hh => h hh.2)]

theorem Gam_mode_b (r s a b : Fin N) (k : ℕ) :
    mode (W.Y (D.Gam r s)) k (D.b a b) =
      if k = 0 ∧ a < b then (if s = a then D.b r b else 0) - (if r = b then D.b a s else 0)
      else 0 := by
  rw [Gam, map_sub, mode_sub, LinearMap.sub_apply, mode_Y_sum, mode_Y_sum]
  simp only [D.Bc_mode_b]
  by_cases h : k = 0 ∧ a < b
  · obtain ⟨hk, hab⟩ := h
    rw [ite_eq_left ⟨hk, hab⟩]
    congr 1
    · by_cases hs : s = a
      · subst hs
        rw [ite_eq_left rfl, Finset.sum_eq_single b]
        · rw [ite_eq_left ⟨hk, rfl, rfl, hab⟩]
        · intro k' _ hk'
          rw [ite_eq_right (fun hh => hk' hh.2.2.1)]
        · intro hh
          exact absurd (Finset.mem_univ b) hh
      · rw [ite_eq_right hs]
        exact Finset.sum_eq_zero fun k' _ => ite_eq_right (fun hh => hs hh.2.1)
    · by_cases hr : r = b
      · subst hr
        rw [ite_eq_left rfl, Finset.sum_eq_single a]
        · rw [ite_eq_left ⟨hk, rfl, rfl, hab⟩]
        · intro i _ hi
          rw [ite_eq_right (fun hh => hi hh.2.1)]
        · intro hh
          exact absurd (Finset.mem_univ a) hh
      · rw [ite_eq_right hr]
        exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hh => hr hh.2.2.1)
  · rw [ite_eq_right h]
    have h1 : ∀ k' : Fin N, ¬ (k = 0 ∧ s = a ∧ k' = b ∧ s < k') := by
      rintro k' ⟨hk, rfl, rfl, hlt⟩
      exact h ⟨hk, hlt⟩
    have h2 : ∀ i : Fin N, ¬ (k = 0 ∧ i = a ∧ r = b ∧ i < r) := by
      rintro i ⟨hk, rfl, rfl, hlt⟩
      exact h ⟨hk, hlt⟩
    simp only [h1, h2, ite_false, Finset.sum_const_zero, sub_zero]

theorem Gam_mode_c (r s a b : Fin N) (k : ℕ) :
    mode (W.Y (D.Gam r s)) k (D.c a b) =
      if k = 0 ∧ a < b then (if s = b then D.c a r else 0) - (if r = a then D.c s b else 0)
      else 0 := by
  rw [Gam, map_sub, mode_sub, LinearMap.sub_apply, mode_Y_sum, mode_Y_sum]
  simp only [D.Bc_mode_c]
  by_cases h : k = 0 ∧ a < b
  · obtain ⟨hk, hab⟩ := h
    rw [ite_eq_left ⟨hk, hab⟩, sub_eq_add_neg, add_comm, sub_eq_add_neg]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      by_cases hs : s = b
      · subst hs
        rw [ite_eq_left rfl, Finset.sum_eq_single a]
        · rw [ite_eq_left ⟨hk, rfl, rfl, hab⟩, neg_neg]
        · intro i _ hi
          rw [ite_eq_right (fun hh => hi hh.2.1), neg_zero]
        · intro hh
          exact absurd (Finset.mem_univ a) hh
      · rw [ite_eq_right hs]
        exact Finset.sum_eq_zero fun i _ => by
          rw [ite_eq_right (fun hh => hs hh.2.2.1), neg_zero]
    · by_cases hr : r = a
      · subst hr
        rw [ite_eq_left rfl, Finset.sum_eq_single b]
        · rw [ite_eq_left ⟨hk, rfl, rfl, hab⟩]
        · intro k' _ hk'
          rw [ite_eq_right (fun hh => hk' hh.2.2.1)]
        · intro hh
          exact absurd (Finset.mem_univ b) hh
      · rw [ite_eq_right hr, neg_zero]
        exact Finset.sum_eq_zero fun k' _ => ite_eq_right (fun hh => hr hh.2.1)
  · rw [ite_eq_right h]
    have h1 : ∀ k' : Fin N, ¬ (k = 0 ∧ r = a ∧ k' = b ∧ r < k') := by
      rintro k' ⟨hk, rfl, rfl, hlt⟩
      exact h ⟨hk, hlt⟩
    have h2 : ∀ i : Fin N, ¬ (k = 0 ∧ i = a ∧ s = b ∧ i < s) := by
      rintro i ⟨hk, rfl, rfl, hlt⟩
      exact h ⟨hk, hlt⟩
    simp only [h1, h2, ite_false, Finset.sum_const_zero, sub_zero]

/-! ## The hatted currents on the ghosts -/

theorem Jhat_mode_b (r s a b : Fin N) (k : ℕ) :
    mode (W.Y (D.Jhat r s)) k (D.b a b) =
      if k = 0 ∧ a < b then (if s = a then D.b r b else 0) - (if r = b then D.b a s else 0)
      else 0 := by
  rw [Jhat, map_add, mode_add, LinearMap.add_apply, D.J_b, zero_add, D.Gam_mode_b]

theorem Jhat_mode_c (r s a b : Fin N) (k : ℕ) :
    mode (W.Y (D.Jhat r s)) k (D.c a b) =
      if k = 0 ∧ a < b then (if s = b then D.c a r else 0) - (if r = a then D.c s b else 0)
      else 0 := by
  rw [Jhat, map_add, mode_add, LinearMap.add_apply, D.J_c, zero_add, D.Gam_mode_c]

/-- The hatted currents act on the ghosts `b` as on `𝔤/𝔟₋`. -/
theorem comm_Jhat_b (r s a b : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.Jhat r s)) m (mode (W.Y (D.b a b)) n x) =
      mode (W.Y (D.b a b)) n (mode (W.Y (D.Jhat r s)) m x) +
        mode (W.Y (if a < b then (if s = a then D.b r b else 0) - (if r = b then D.b a s else 0)
          else 0)) (m + n) x := by
  have h := comm_apply D.H (D.Jhat_even r s) (D.b_odd a b) 1
    (fun j hj => by rw [D.Jhat_mode_b, ite_eq_right (fun hh => by omega)]) m n x
  have e0 : mode (W.Y (D.Jhat r s)) ((0 : ℕ) : ℤ) (D.b a b) =
      if a < b then (if s = a then D.b r b else 0) - (if r = b then D.b a s else 0) else 0 := by
    rw [D.Jhat_mode_b]
    by_cases hab : a < b
    · rw [ite_eq_left ⟨rfl, hab⟩, ite_eq_left hab]
    · rw [ite_eq_right (fun hh => hab hh.2), ite_eq_right hab]
  rw [h, koszul_zero_left, one_smul, Finset.sum_range_one, gBinom_zero, one_smul, e0,
    Nat.cast_zero, sub_zero]

/-- The hatted currents act on the ghosts `c` by the dual action. -/
theorem comm_Jhat_c (r s a b : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.Jhat r s)) m (mode (W.Y (D.c a b)) n x) =
      mode (W.Y (D.c a b)) n (mode (W.Y (D.Jhat r s)) m x) +
        mode (W.Y (if a < b then (if s = b then D.c a r else 0) - (if r = a then D.c s b else 0)
          else 0)) (m + n) x := by
  have h := comm_apply D.H (D.Jhat_even r s) (D.c_odd a b) 1
    (fun j hj => by rw [D.Jhat_mode_c, ite_eq_right (fun hh => by omega)]) m n x
  have e0 : mode (W.Y (D.Jhat r s)) ((0 : ℕ) : ℤ) (D.c a b) =
      if a < b then (if s = b then D.c a r else 0) - (if r = a then D.c s b else 0) else 0 := by
    rw [D.Jhat_mode_c]
    by_cases hab : a < b
    · rw [ite_eq_left ⟨rfl, hab⟩, ite_eq_left hab]
    · rw [ite_eq_right (fun hh => hab hh.2), ite_eq_right hab]
  rw [h, koszul_zero_left, one_smul, Finset.sum_range_one, gBinom_zero, one_smul, e0,
    Nat.cast_zero, sub_zero]

/-! ## The products of the ghost currents of `𝔟₋` -/

theorem B_apply_of_not_lt {a b : Fin N} (h : ¬ a < b) (x : M) : D.B a b x = 0 := by
  rw [D.B_of_not_lt h, LinearMap.zero_apply]

/-- A ghost current on a product `b c`: the zero mode is a derivation. -/
theorem Gam_zero_Bc (r s a b d e : Fin N) :
    mode (W.Y (D.Gam r s)) 0 (D.B a b (D.c d e)) =
      (if a < b ∧ s = a then D.B r b (D.c d e) else 0) -
        (if a < b ∧ r = b then D.B a s (D.c d e) else 0) +
      (if d < e ∧ s = e then D.B a b (D.c d r) else 0) -
        (if d < e ∧ r = d then D.B a b (D.c s e) else 0) := by
  have h := even_zeroMode_deriv (zeroModeCommutator_of_translation D.H) (D.Gam_even r s)
    (D.b a b) (D.c d e) (-1)
  have e1 : mode (W.Y (D.Gam r s)) 0 (D.b a b) =
      (if a < b ∧ s = a then D.b r b else 0) - (if a < b ∧ r = b then D.b a s else 0) := by
    have := D.Gam_mode_b r s a b 0
    rw [Nat.cast_zero] at this
    rw [this]
    by_cases hab : a < b
    · simp only [hab, true_and, and_self, ite_true]
    · simp only [hab, false_and, and_false, ite_false, sub_zero]
  have e2 : mode (W.Y (D.Gam r s)) 0 (D.c d e) =
      (if d < e ∧ s = e then D.c d r else 0) - (if d < e ∧ r = d then D.c s e else 0) := by
    have := D.Gam_mode_c r s d e 0
    rw [Nat.cast_zero] at this
    rw [this]
    by_cases hde : d < e
    · simp only [hde, true_and, and_self, ite_true]
    · simp only [hde, false_and, and_false, ite_false, sub_zero]
  change mode (W.Y (D.Gam r s)) 0 (mode (W.Y (D.b a b)) (-1) (D.c d e)) = _
  rw [h, e1, e2, map_sub, mode_sub, LinearMap.sub_apply, map_sub, add_sub_assoc]
  congr 1
  · congr 1 <;> split_ifs <;> simp only [map_zero, mode_zero, LinearMap.zero_apply]
  · congr 1 <;> split_ifs <;> simp only [map_zero]

/-- The two halves of a ghost current. -/
noncomputable def Pp (t u : Fin N) : M := ∑ k, D.B t k (D.c u k)

/-- The two halves of a ghost current. -/
noncomputable def Pm (t u : Fin N) : M := ∑ i, D.B i u (D.c i t)

theorem Gam_eq (t u : Fin N) : D.Gam t u = D.Pp t u - D.Pm t u := rfl

theorem Gam_zero_Pp {r s t u : Fin N} (hrs : s ≤ r) (htu : u ≤ t) :
    mode (W.Y (D.Gam r s)) 0 (D.Pp t u) =
      (if s = t then D.Pp r u else 0) - (if u = r then D.Pp t s else 0) := by
  rw [Pp, map_sum]
  simp only [D.Gam_zero_Bc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have S1 : (∑ k, if t < k ∧ s = t then D.B r k (D.c u k) else 0) =
      if s = t then D.Pp r u else 0 := by
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left rfl, Pp]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : s < k
      · rw [ite_eq_left ⟨hk, rfl⟩]
      · rw [ite_eq_right (fun hh => hk hh.1),
          D.B_apply_of_not_lt (fun hr => hk (lt_of_le_of_lt hrs hr))]
    · rw [ite_eq_right hst]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right (fun hh => hst hh.2)
  have S2 : (∑ k, if t < k ∧ r = k then D.B t s (D.c u k) else 0) =
      if t < r then D.B t s (D.c u r) else 0 := by
    rw [Finset.sum_eq_single r]
    · by_cases h : t < r
      · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h]
    · intro k _ hk
      rw [ite_eq_right (fun hh => hk hh.2.symm)]
    · intro hh
      exact absurd (Finset.mem_univ r) hh
  have S3 : (∑ k, if u < k ∧ s = k then D.B t k (D.c u r) else 0) =
      if u < s then D.B t s (D.c u r) else 0 := by
    rw [Finset.sum_eq_single s]
    · by_cases h : u < s
      · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h]
    · intro k _ hk
      rw [ite_eq_right (fun hh => hk hh.2.symm)]
    · intro hh
      exact absurd (Finset.mem_univ s) hh
  have S4 : (∑ k, if u < k ∧ r = u then D.B t k (D.c s k) else 0) =
      if u = r then D.Pp t s else 0 := by
    by_cases hur : u = r
    · subst hur
      rw [ite_eq_left rfl, Pp]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : u < k
      · rw [ite_eq_left ⟨hk, rfl⟩]
      · rw [ite_eq_right (fun hh => hk hh.1),
          D.B_apply_of_not_lt (fun ht => hk (lt_of_le_of_lt htu ht))]
    · rw [ite_eq_right hur]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right (fun hh => hur hh.2.symm)
  have S23 : (if t < r then D.B t s (D.c u r) else 0) =
      if u < s then D.B t s (D.c u r) else 0 := by
    by_cases hts : t < s
    · rw [ite_eq_left (lt_of_lt_of_le hts hrs), ite_eq_left (lt_of_le_of_lt htu hts)]
    · rw [D.B_apply_of_not_lt hts, ite_self, ite_self]
  rw [S1, S2, S3, S4, S23]
  abel

theorem Gam_zero_Pm {r s t u : Fin N} (hrs : s ≤ r) (htu : u ≤ t) :
    mode (W.Y (D.Gam r s)) 0 (D.Pm t u) =
      (if s = t then D.Pm r u else 0) - (if u = r then D.Pm t s else 0) := by
  rw [Pm, map_sum]
  simp only [D.Gam_zero_Bc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have S1 : (∑ i, if i < u ∧ s = i then D.B r u (D.c i t) else 0) =
      if s < u then D.B r u (D.c s t) else 0 := by
    rw [Finset.sum_eq_single s]
    · by_cases h : s < u
      · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h]
    · intro i _ hi
      rw [ite_eq_right (fun hh => hi hh.2.symm)]
    · intro hh
      exact absurd (Finset.mem_univ s) hh
  have S2 : (∑ i, if i < u ∧ r = u then D.B i s (D.c i t) else 0) =
      if u = r then D.Pm t s else 0 := by
    by_cases hur : u = r
    · subst hur
      rw [ite_eq_left rfl, Pm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i < u
      · rw [ite_eq_left ⟨hi, rfl⟩]
      · rw [ite_eq_right (fun hh => hi hh.1),
          D.B_apply_of_not_lt (fun hs => hi (lt_of_lt_of_le hs hrs))]
    · rw [ite_eq_right hur]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hh => hur hh.2.symm)
  have S3 : (∑ i, if i < t ∧ s = t then D.B i u (D.c i r) else 0) =
      if s = t then D.Pm r u else 0 := by
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left rfl, Pm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i < s
      · rw [ite_eq_left ⟨hi, rfl⟩]
      · rw [ite_eq_right (fun hh => hi hh.1),
          D.B_apply_of_not_lt (fun hu => hi (lt_of_lt_of_le hu htu))]
    · rw [ite_eq_right hst]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hh => hst hh.2)
  have S4 : (∑ i, if i < t ∧ r = i then D.B i u (D.c s t) else 0) =
      if r < t then D.B r u (D.c s t) else 0 := by
    rw [Finset.sum_eq_single r]
    · by_cases h : r < t
      · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h]
    · intro i _ hi
      rw [ite_eq_right (fun hh => hi hh.2.symm)]
    · intro hh
      exact absurd (Finset.mem_univ r) hh
  have S14 : (if s < u then D.B r u (D.c s t) else 0) =
      if r < t then D.B r u (D.c s t) else 0 := by
    by_cases hru : r < u
    · rw [ite_eq_left (lt_of_le_of_lt hrs hru), ite_eq_left (lt_of_lt_of_le hru htu)]
    · rw [D.B_apply_of_not_lt hru, ite_self, ite_self]
  rw [S1, S2, S3, S4, S14]
  abel

/-- **The zero products of the ghost currents of `𝔟₋`** are the brackets. -/
theorem Gam_zero_Gam {r s t u : Fin N} (hrs : s ≤ r) (htu : u ≤ t) :
    mode (W.Y (D.Gam r s)) 0 (D.Gam t u) =
      (if s = t then D.Gam r u else 0) - (if u = r then D.Gam t s else 0) := by
  rw [D.Gam_eq t u, map_sub, D.Gam_zero_Pp hrs htu, D.Gam_zero_Pm hrs htu]
  by_cases h1 : s = t <;> by_cases h2 : u = r <;>
    simp only [h1, h2, ite_true, ite_false, Gam_eq, sub_zero, zero_sub] <;> abel

/-- The positive modes of a ghost current on a product `b c`: one double contraction. -/
theorem Gam_pos_Bc (r s a b d e : Fin N) (k : ℕ) (hk : 1 ≤ k) :
    mode (W.Y (D.Gam r s)) k (D.B a b (D.c d e)) =
      if k = 1 then ((if a < b ∧ s = a ∧ r = d ∧ b = e ∧ r < b then (1 : ℂ) else 0) -
        (if a < b ∧ r = b ∧ a = d ∧ s = e ∧ a < s then 1 else 0)) • W.vacuum else 0 := by
  have e1 : mode (W.Y (D.Gam r s)) ((0 : ℕ) : ℤ) (D.b a b) =
      (if a < b ∧ s = a then D.b r b else 0) - (if a < b ∧ r = b then D.b a s else 0) := by
    rw [D.Gam_mode_b]
    by_cases hab : a < b
    · simp only [hab, true_and, and_self, ite_true]
    · simp only [hab, false_and, and_false, ite_false, sub_zero]
  have h := comm_apply D.H (D.Gam_even r s) (D.b_odd a b) 1
    (fun j hj => by rw [D.Gam_mode_b, ite_eq_right (fun hh => by omega)]) k (-1) (D.c d e)
  change mode (W.Y (D.Gam r s)) k (mode (W.Y (D.b a b)) (-1) (D.c d e)) = _
  rw [h, D.Gam_mode_c, ite_eq_right (fun hh => by omega), map_zero, smul_zero, zero_add,
    Finset.sum_range_one, gBinom_zero, one_smul, e1, Nat.cast_zero, sub_zero, map_sub, mode_sub,
    LinearMap.sub_apply]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [show ((k' + 1 : ℕ) : ℤ) + -1 = (k' : ℤ) by push_cast; ring]
  have f1 : mode (W.Y (if a < b ∧ s = a then D.b r b else 0)) k' (D.c d e) =
      if k' = 0 ∧ a < b ∧ s = a ∧ r = d ∧ b = e ∧ r < b then W.vacuum else 0 := by
    by_cases h1 : a < b ∧ s = a
    · rw [ite_eq_left h1, D.b_c]
      by_cases h2 : k' = 0 ∧ r = d ∧ b = e ∧ r < b
      · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, h1.1, h1.2, h2.2⟩]
      · rw [ite_eq_right h2, ite_eq_right (fun hh => h2 ⟨hh.1, hh.2.2.2⟩)]
    · rw [ite_eq_right h1, map_zero, mode_zero, LinearMap.zero_apply,
        ite_eq_right (fun hh => h1 ⟨hh.2.1, hh.2.2.1⟩)]
  have f2 : mode (W.Y (if a < b ∧ r = b then D.b a s else 0)) k' (D.c d e) =
      if k' = 0 ∧ a < b ∧ r = b ∧ a = d ∧ s = e ∧ a < s then W.vacuum else 0 := by
    by_cases h1 : a < b ∧ r = b
    · rw [ite_eq_left h1, D.b_c]
      by_cases h2 : k' = 0 ∧ a = d ∧ s = e ∧ a < s
      · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, h1.1, h1.2, h2.2⟩]
      · rw [ite_eq_right h2, ite_eq_right (fun hh => h2 ⟨hh.1, hh.2.2.2⟩)]
    · rw [ite_eq_right h1, map_zero, mode_zero, LinearMap.zero_apply,
        ite_eq_right (fun hh => h1 ⟨hh.2.1, hh.2.2.1⟩)]
  rw [f1, f2]
  by_cases hk' : k' = 0
  · subst hk'
    rw [ite_eq_left rfl, sub_smul]
    congr 1
    · by_cases h1 : a < b ∧ s = a ∧ r = d ∧ b = e ∧ r < b
      · rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left h1, one_smul]
      · rw [ite_eq_right (fun hh => h1 hh.2), ite_eq_right h1, zero_smul]
    · by_cases h1 : a < b ∧ r = b ∧ a = d ∧ s = e ∧ a < s
      · rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left h1, one_smul]
      · rw [ite_eq_right (fun hh => h1 hh.2), ite_eq_right h1, zero_smul]
  · rw [ite_eq_right (fun hh => hk' hh.1), ite_eq_right (fun hh => hk' hh.1), sub_zero,
      ite_eq_right (by omega)]

theorem Gam_one_Bc (r s a b d e : Fin N) :
    mode (W.Y (D.Gam r s)) 1 (D.B a b (D.c d e)) =
      ((if a < b ∧ s = a ∧ r = d ∧ b = e ∧ r < b then (1 : ℂ) else 0) -
        (if a < b ∧ r = b ∧ a = d ∧ s = e ∧ a < s then 1 else 0)) • W.vacuum := by
  have h := D.Gam_pos_Bc r s a b d e 1 le_rfl
  rw [Nat.cast_one, ite_eq_left rfl] at h
  exact h

theorem sum_lt_add_sum_gt (x : Fin N) :
    (∑ k : Fin N, if x < k then (1 : ℂ) else 0) + (∑ i : Fin N, if i < x then (1 : ℂ) else 0) =
      (N : ℂ) - 1 := by
  rw [← Finset.sum_add_distrib]
  have h : ∀ k : Fin N, ((if x < k then (1 : ℂ) else 0) + if k < x then (1 : ℂ) else 0) =
      1 - if k = x then 1 else 0 := by
    intro k
    rcases lt_trichotomy x k with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), ite_eq_right (ne_of_gt h)]
      norm_num
    · subst h
      simp
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, ite_eq_right (ne_of_lt h)]
      norm_num
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem Gam_one_Bc₁ (r s t u k : Fin N) :
    mode (W.Y (D.Gam r s)) 1 (D.B t k (D.c u k)) =
      ((if t < k ∧ s = t ∧ r = u ∧ r < k then (1 : ℂ) else 0) -
        (if t < k ∧ r = k ∧ t = u ∧ s = k ∧ t < s then 1 else 0)) • W.vacuum := by
  rw [D.Gam_one_Bc]
  congr 2
  exact if_congr ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2⟩⟩ rfl rfl

theorem Gam_one_Bc₂ (r s t u i : Fin N) :
    mode (W.Y (D.Gam r s)) 1 (D.B i u (D.c i t)) =
      ((if i < u ∧ s = i ∧ r = i ∧ u = t ∧ r < u then (1 : ℂ) else 0) -
        (if i < u ∧ r = u ∧ s = t ∧ i < s then 1 else 0)) • W.vacuum := by
  rw [D.Gam_one_Bc]
  congr 2
  exact if_congr ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, rfl, h.2.2.1, h.2.2.2⟩⟩ rfl rfl

/-- The count behind the trace form of the action of `𝔟₋` on `𝔤/𝔟₋`. -/
theorem kd_count {r s t u : Fin N} (hrs : s ≤ r) (htu : u ≤ t) :
    (∑ k : Fin N, ((if t < k ∧ s = t ∧ r = u ∧ r < k then (1 : ℂ) else 0) -
        (if t < k ∧ r = k ∧ t = u ∧ s = k ∧ t < s then 1 else 0))) -
      (∑ i : Fin N, ((if i < u ∧ s = i ∧ r = i ∧ u = t ∧ r < u then (1 : ℂ) else 0) -
        (if i < u ∧ r = u ∧ s = t ∧ i < s then 1 else 0))) =
      (N : ℂ) * kd N r s t u := by
  have c1 : ∀ k : Fin N, (t < k ∧ s = t ∧ r = u ∧ r < k) ↔
      ((r = s ∧ t = u ∧ r = t) ∧ r < k) := by
    intro k
    constructor
    · rintro ⟨-, rfl, rfl, h5⟩
      have e : r = s := le_antisymm htu hrs
      exact ⟨⟨e, e.symm, e⟩, h5⟩
    · rintro ⟨⟨rfl, rfl, rfl⟩, h⟩
      exact ⟨h, rfl, rfl, h⟩
  have c2 : ∀ k : Fin N, (t < k ∧ r = k ∧ t = u ∧ s = k ∧ t < s) ↔
      ((r = s ∧ t = u ∧ t < r) ∧ k = r) := by
    intro k
    constructor
    · rintro ⟨h1, rfl, rfl, rfl, -⟩
      exact ⟨⟨rfl, rfl, h1⟩, rfl⟩
    · rintro ⟨⟨rfl, rfl, h⟩, rfl⟩
      exact ⟨h, rfl, rfl, rfl, h⟩
  have c3 : ∀ i : Fin N, (i < u ∧ s = i ∧ r = i ∧ u = t ∧ r < u) ↔
      ((r = s ∧ t = u ∧ r < t) ∧ i = r) := by
    intro i
    constructor
    · rintro ⟨-, rfl, rfl, rfl, h5⟩
      exact ⟨⟨rfl, rfl, h5⟩, rfl⟩
    · rintro ⟨⟨rfl, rfl, h⟩, rfl⟩
      exact ⟨h, rfl, rfl, rfl, h⟩
  have c4 : ∀ i : Fin N, (i < u ∧ r = u ∧ s = t ∧ i < s) ↔
      ((r = s ∧ t = u ∧ r = t) ∧ i < r) := by
    intro i
    constructor
    · rintro ⟨-, rfl, rfl, h5⟩
      have e : r = s := le_antisymm htu hrs
      exact ⟨⟨e, e.symm, e⟩, e ▸ h5⟩
    · rintro ⟨⟨rfl, rfl, rfl⟩, h⟩
      exact ⟨h, rfl, rfl, h⟩
  have s1 : (∑ k : Fin N, if t < k ∧ s = t ∧ r = u ∧ r < k then (1 : ℂ) else 0) =
      if r = s ∧ t = u ∧ r = t then ∑ k : Fin N, (if r < k then (1 : ℂ) else 0) else 0 := by
    rw [← sum_ite_const]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ite_and]
    exact if_congr (c1 k) rfl rfl
  have s4 : (∑ i : Fin N, if i < u ∧ r = u ∧ s = t ∧ i < s then (1 : ℂ) else 0) =
      if r = s ∧ t = u ∧ r = t then ∑ i : Fin N, (if i < r then (1 : ℂ) else 0) else 0 := by
    rw [← sum_ite_const]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ite_and]
    exact if_congr (c4 i) rfl rfl
  have s2 : (∑ k : Fin N, if t < k ∧ r = k ∧ t = u ∧ s = k ∧ t < s then (1 : ℂ) else 0) =
      if r = s ∧ t = u ∧ t < r then 1 else 0 := by
    have h : ∀ k : Fin N, (if t < k ∧ r = k ∧ t = u ∧ s = k ∧ t < s then (1 : ℂ) else 0) =
        if k = r then (if r = s ∧ t = u ∧ t < r then 1 else 0) else 0 := by
      intro k
      rw [if_congr (c2 k) rfl rfl, ← ite_and]
      exact if_congr and_comm rfl rfl
    simp only [h]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
  have s3 : (∑ i : Fin N, if i < u ∧ s = i ∧ r = i ∧ u = t ∧ r < u then (1 : ℂ) else 0) =
      if r = s ∧ t = u ∧ r < t then 1 else 0 := by
    have h : ∀ i : Fin N, (if i < u ∧ s = i ∧ r = i ∧ u = t ∧ r < u then (1 : ℂ) else 0) =
        if i = r then (if r = s ∧ t = u ∧ r < t then 1 else 0) else 0 := by
      intro i
      rw [if_congr (c3 i) rfl rfl, ← ite_and]
      exact if_congr and_comm rfl rfl
    simp only [h]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
  have hN : (N : ℂ) ≠ 0 := by
    have : 0 < N := Fin.pos r
    exact_mod_cast this.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, s1, s2, s3, s4, kd]
  by_cases hd : r = s ∧ t = u
  · obtain ⟨h1, h2⟩ := hd
    have k2 : r = s ∧ t = u := ⟨h1, h2⟩
    by_cases h3 : r = t
    · have p1 : r = s ∧ t = u ∧ r = t := ⟨h1, h2, h3⟩
      have p2 : ¬ (r = s ∧ t = u ∧ t < r) := fun hh => (ne_of_gt hh.2.2) h3
      have p3 : ¬ (r = s ∧ t = u ∧ r < t) := fun hh => (ne_of_lt hh.2.2) h3
      have k1 : s = t ∧ u = r := ⟨h1.symm.trans h3, h2.symm.trans h3.symm⟩
      rw [ite_eq_left p1, ite_eq_left p1, ite_eq_right p2, ite_eq_right p3, ite_eq_left k1,
        ite_eq_left k2, sub_zero, zero_sub, sub_neg_eq_add, sum_lt_add_sum_gt]
      field_simp
    · have p1 : ¬ (r = s ∧ t = u ∧ r = t) := fun hh => h3 hh.2.2
      have k1 : ¬ (s = t ∧ u = r) := fun hh => h3 (h1.trans hh.1)
      rcases lt_or_gt_of_ne h3 with h | h
      · have p2 : ¬ (r = s ∧ t = u ∧ t < r) := fun hh => not_lt.mpr h.le hh.2.2
        have p3 : r = s ∧ t = u ∧ r < t := ⟨h1, h2, h⟩
        rw [ite_eq_right p1, ite_eq_right p1, ite_eq_right p2, ite_eq_left p3, ite_eq_right k1,
          ite_eq_left k2]
        field_simp
        ring
      · have p2 : r = s ∧ t = u ∧ t < r := ⟨h1, h2, h⟩
        have p3 : ¬ (r = s ∧ t = u ∧ r < t) := fun hh => not_lt.mpr h.le hh.2.2
        rw [ite_eq_right p1, ite_eq_right p1, ite_eq_left p2, ite_eq_right p3, ite_eq_right k1,
          ite_eq_left k2]
        field_simp
        ring
  · have k1 : ¬ (s = t ∧ u = r) := by
      rintro ⟨rfl, rfl⟩
      exact hd ⟨le_antisymm htu hrs, le_antisymm hrs htu⟩
    have p1 : ¬ (r = s ∧ t = u ∧ r = t) := fun hh => hd ⟨hh.1, hh.2.1⟩
    have p2 : ¬ (r = s ∧ t = u ∧ t < r) := fun hh => hd ⟨hh.1, hh.2.1⟩
    have p3 : ¬ (r = s ∧ t = u ∧ r < t) := fun hh => hd ⟨hh.1, hh.2.1⟩
    rw [ite_eq_right p1, ite_eq_right p1, ite_eq_right p2, ite_eq_right p3, ite_eq_right k1,
      ite_eq_right hd]
    ring

/-- **The first products of the ghost currents of `𝔟₋`**: `N` times the trace form. -/
theorem Gam_one_Gam {r s t u : Fin N} (hrs : s ≤ r) (htu : u ≤ t) :
    mode (W.Y (D.Gam r s)) 1 (D.Gam t u) = ((N : ℂ) * kd N r s t u) • W.vacuum := by
  rw [D.Gam_eq t u, map_sub, Pp, Pm, map_sum, map_sum,
    Finset.sum_congr rfl (fun k _ => D.Gam_one_Bc₁ r s t u k),
    Finset.sum_congr rfl (fun i _ => D.Gam_one_Bc₂ r s t u i), ← Finset.sum_smul,
    ← Finset.sum_smul, ← sub_smul, kd_count hrs htu]

theorem Gam_high_Gam (r s t u : Fin N) (k : ℕ) (hk : 2 ≤ k) :
    mode (W.Y (D.Gam r s)) k (D.Gam t u) = 0 := by
  have h1 : ∀ a b d e, mode (W.Y (D.Gam r s)) k (D.B a b (D.c d e)) = 0 := fun a b d e => by
    rw [D.Gam_pos_Bc r s a b d e k (by omega), ite_eq_right (by omega)]
  rw [D.Gam_eq t u, map_sub, Pp, Pm, map_sum, map_sum]
  simp only [h1, Finset.sum_const_zero, sub_zero]

/-! ## The hatted currents of `𝔟₋` -/

theorem J_mode_Gam (r s t u : Fin N) (k : ℕ) : mode (W.Y (D.J r s)) k (D.Gam t u) = 0 := by
  have h : ∀ a b d e, mode (W.Y (D.J r s)) k (D.B a b (D.c d e)) = 0 := fun a b d e => by
    rw [B, D.comm_J_b, D.J_c, map_zero]
  rw [D.Gam_eq t u, map_sub, Pp, Pm, map_sum, map_sum]
  simp only [h, Finset.sum_const_zero, sub_zero]

theorem Bc_mode_J (a b d e t u : Fin N) (k : ℕ) :
    mode (W.Y (D.B a b (D.c d e))) k (D.J t u) = 0 := by
  rw [B, NPCalc.nprod_apply D.H (D.b_odd a b) (D.c_odd d e) k (D.J t u) 0 0
    (fun j _ => by
      rw [show (k : ℤ) + (j : ℤ) = ((k + j : ℕ) : ℤ) by push_cast; ring, D.c_J])
    (fun j _ => D.b_J t u a b j), Finset.sum_range_zero, Finset.sum_range_zero, smul_zero,
    add_zero]

theorem Gam_mode_J (r s t u : Fin N) (k : ℕ) : mode (W.Y (D.Gam r s)) k (D.J t u) = 0 := by
  rw [Gam, map_sub, mode_sub, LinearMap.sub_apply, mode_Y_sum, mode_Y_sum]
  simp only [D.Bc_mode_J, Finset.sum_const_zero, sub_zero]

/-- **The products of the hatted currents of `𝔟₋`**: those of the currents of `𝔟₋` at level
`ℓ + N`. -/
theorem Jhat_mode_Jhat {r s t u : Fin N} (hrs : s ≤ r) (htu : u ≤ t) (k : ℕ) :
    mode (W.Y (D.Jhat r s)) k (D.Jhat t u) =
      if k = 0 then (if s = t then D.Jhat r u else 0) - (if u = r then D.Jhat t s else 0)
      else if k = 1 then ((ℓ + N) * kd N r s t u) • W.vacuum else 0 := by
  rw [Jhat, Jhat, map_add, map_add, mode_add, LinearMap.add_apply, LinearMap.add_apply, D.J_J,
    D.J_mode_Gam, D.Gam_mode_J, add_zero, zero_add]
  by_cases h0 : k = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl, Nat.cast_zero, D.Gam_zero_Gam hrs htu]
    by_cases h1 : s = t <;> by_cases h2 : u = r <;>
      simp only [h1, h2, ite_true, ite_false, Jhat, sub_zero, zero_sub] <;> abel
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : k = 1
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left rfl, Nat.cast_one, D.Gam_one_Gam hrs htu, ← add_smul,
        add_mul]
    · rw [ite_eq_right h1, ite_eq_right h1, D.Gam_high_Gam r s t u k (by omega), add_zero]

/-- **The commutation relations of the modes of the hatted currents of `𝔟₋`.** -/
theorem comm_Jhat_Jhat {r s t u : Fin N} (hrs : s ≤ r) (htu : u ≤ t) (m n : ℤ) (x : M) :
    mode (W.Y (D.Jhat r s)) m (mode (W.Y (D.Jhat t u)) n x) =
      mode (W.Y (D.Jhat t u)) n (mode (W.Y (D.Jhat r s)) m x) +
        mode (W.Y ((if s = t then D.Jhat r u else 0) - (if u = r then D.Jhat t s else 0)))
          (m + n) x +
        (if m + n = 0 then (m : ℂ) * ((ℓ + N) * kd N r s t u) else 0) • x := by
  have h := comm_apply D.H (D.Jhat_even r s) (D.Jhat_even t u) 2
    (fun j hj => by
      rw [D.Jhat_mode_Jhat hrs htu, ite_eq_right (by omega), ite_eq_right (by omega)]) m n x
  have e1 : gBinom m 1 = (m : ℂ) := by
    rw [gBinom]
    norm_num
  have e2 : mode (W.Y (D.Jhat r s)) ((0 : ℕ) : ℤ) (D.Jhat t u) =
      (if s = t then D.Jhat r u else 0) - (if u = r then D.Jhat t s else 0) := by
    rw [D.Jhat_mode_Jhat hrs htu, ite_eq_left rfl]
  have e3 : mode (W.Y (D.Jhat r s)) ((1 : ℕ) : ℤ) (D.Jhat t u) =
      ((ℓ + N) * kd N r s t u) • W.vacuum := by
    rw [D.Jhat_mode_Jhat hrs htu, ite_eq_right one_ne_zero, ite_eq_left rfl]
  rw [h, koszul_zero_left, one_smul, Finset.sum_range_succ, Finset.sum_range_one, gBinom_zero,
    one_smul, e1, e2, e3, add_assoc, map_smul, mode_smul, LinearMap.smul_apply, vacuum_mode,
    smul_smul, Nat.cast_zero, sub_zero, Nat.cast_one]
  congr 2
  by_cases hmn : m + n = 0
  · rw [ite_eq_left (by omega), ite_eq_left hmn]
  · rw [ite_eq_right (by omega), ite_eq_right hmn, smul_zero, zero_smul]

/-! ## Products with a ghost `c` on the right -/

/-- A product `b c`, times a ghost `c`: one contraction. -/
theorem Bc_neg_c (a b d e r s : Fin N) :
    mode (W.Y (D.B a b (D.c d e))) (-1) (D.c r s) = D.B a b (D.C d e (D.c r s)) -
      if a = r ∧ b = s ∧ a < b then D.H.T (D.c d e) else 0 := by
  have e0 : mode (W.Y (D.b a b)) ((0 : ℕ) : ℤ) (D.c r s) =
      if a = r ∧ b = s ∧ a < b then W.vacuum else 0 := by
    simpa using D.b_c a b r s 0
  rw [B, NPCalc.nprod_apply D.H (D.b_odd a b) (D.c_odd d e) (-1) (D.c r s) 1 1
    (fun j hj => by
      rw [show (-1 : ℤ) + (j : ℤ) = ((j - 1 : ℕ) : ℤ) by omega, D.c_c])
    (fun j hj => by rw [D.b_c, ite_eq_right (fun h => by omega)]), Finset.sum_range_one,
    Finset.sum_range_one, koszul_one_one, neg_one_smul, e0, Nat.cast_zero, sub_zero, add_zero,
    show (-1 : ℤ) - 1 = -2 by norm_num, ← sub_eq_add_neg]
  congr 1
  split_ifs with hc
  · rw [T_eq, sub_zero]
  · rw [map_zero]

/-- A ghost current times a ghost `c`. -/
theorem Gam_neg_c (r k s q : Fin N) :
    mode (W.Y (D.Gam r k)) (-1) (D.c s q) =
      ∑ t, D.B r t (D.C k t (D.c s q)) - ∑ t, D.B t k (D.C t r (D.c s q)) -
        (if r = s ∧ r < q then D.H.T (D.c k q) else 0) +
        (if k = q ∧ s < k then D.H.T (D.c s r) else 0) := by
  rw [Gam, map_sub, mode_sub, LinearMap.sub_apply, mode_Y_sum, mode_Y_sum]
  simp only [D.Bc_neg_c, Finset.sum_sub_distrib]
  have h1 : (∑ t, if r = s ∧ t = q ∧ r < t then D.H.T (D.c k t) else 0) =
      if r = s ∧ r < q then D.H.T (D.c k q) else 0 := by
    rw [Finset.sum_eq_single q]
    · exact if_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, rfl, h.2⟩⟩ rfl rfl
    · intro t _ ht
      rw [ite_eq_right (fun hh => ht hh.2.1)]
    · intro hh
      exact absurd (Finset.mem_univ q) hh
  have h2 : (∑ t, if t = s ∧ k = q ∧ t < k then D.H.T (D.c t r) else 0) =
      if k = q ∧ s < k then D.H.T (D.c s r) else 0 := by
    rw [Finset.sum_eq_single s]
    · exact if_congr ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨rfl, h.1, h.2⟩⟩ rfl rfl
    · intro t _ ht
      rw [ite_eq_right (fun hh => ht hh.1)]
    · intro hh
      exact absurd (Finset.mem_univ s) hh
  rw [h1, h2]
  abel

/-- A creation mode of `c` on a ghost current. -/
theorem C_Gam (s a r a' : Fin N) :
    D.C s a (D.Gam r a') =
      -∑ t, D.B r t (D.C s a (D.c a' t)) + ∑ t, D.B t a' (D.C s a (D.c t r)) := by
  have h : ∀ p q d e, D.C s a (D.B p q (D.c d e)) = -D.B p q (D.C s a (D.c d e)) := by
    intro p q d e
    rw [D.B_C, neg_neg]
  rw [Gam, map_sub, map_sum, map_sum]
  simp only [h, Finset.sum_neg_distrib]
  abel

/-! ## The differential on the hatted currents of `𝔟₋` -/

theorem C_c_swap (k t s : Fin N) : D.C k t (D.c s k) = -D.C s k (D.c k t) := by
  have h := D.C_C k t s k W.vacuum
  rwa [C, C, (W.creation _).1, (W.creation _).1] at h

theorem C_c_swap' (t r s k : Fin N) : D.C t r (D.c s k) = -D.C s k (D.c t r) := by
  have h := D.C_C t r s k W.vacuum
  rwa [C, C, (W.creation _).1, (W.creation _).1] at h

/-- The cubic terms with `b_r·`. -/
theorem cubic_r (r s : Fin N) :
    (∑ k, ∑ t, if r < k then D.B r t (D.C k t (D.c s k)) else 0) +
        ∑ k, ∑ m, D.B r k (D.C s m (D.c m k)) =
      ∑ a, ∑ t, if a ≤ r then D.B r t (D.C s a (D.c a t)) else 0 := by
  rw [Finset.sum_comm (f := fun k m => D.B r k (D.C s m (D.c m k))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [D.C_c_swap a t s, map_neg]
  by_cases h : r < a
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), neg_add_cancel]
  · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), zero_add]

/-- The cubic terms with `b_·s`. -/
theorem cubic_s (r s : Fin N) :
    (∑ i, ∑ t, if i < s then D.B t s (D.C t i (D.c i r)) else 0) -
        ∑ i, ∑ m, D.B i s (D.C i m (D.c m r)) =
      -∑ a, ∑ t, if s ≤ a then D.B t s (D.C t a (D.c a r)) else 0 := by
  rw [Finset.sum_comm (f := fun i m => D.B i s (D.C i m (D.c m r))), ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : a < s
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), sub_self, neg_zero]
  · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), zero_sub]

/-- The mixed cubic terms. -/
theorem cubic_mix (r s : Fin N) :
    -(∑ k, ∑ t, if r < k then D.B t k (D.C t r (D.c s k)) else 0) -
        (∑ i, ∑ t, if i < s then D.B i t (D.C s t (D.c i r)) else 0) =
      (∑ a, ∑ t, if s ≤ a then D.B a t (D.C s t (D.c a r)) else 0) -
        ∑ a, ∑ t, if a ≤ r then D.B t a (D.C s a (D.c t r)) else 0 := by
  have e1 : (∑ k, ∑ t, if r < k then D.B t k (D.C t r (D.c s k)) else 0) =
      -∑ a, ∑ t, if r < t then D.B a t (D.C s t (D.c a r)) else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [D.C_c_swap' a r s t, map_neg]
    split_ifs
    · rfl
    · rw [neg_zero]
  have e2 : (∑ a, ∑ t, if a ≤ r then D.B t a (D.C s a (D.c t r)) else 0) =
      ∑ a, ∑ t, if t ≤ r then D.B a t (D.C s t (D.c a r)) else 0 := Finset.sum_comm
  rw [e1, e2, neg_neg, sub_eq_sub_iff_add_eq_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : r < t <;> by_cases h2 : a < s
  · rw [ite_eq_left h1, ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2),
      ite_eq_left h2]
    abel
  · rw [ite_eq_left h1, ite_eq_right (not_le.mpr h1), ite_eq_left (not_lt.mp h2),
      ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left (not_lt.mp h1), ite_eq_right (not_le.mpr h2),
      ite_eq_left h2]
  · rw [ite_eq_right h1, ite_eq_left (not_lt.mp h1), ite_eq_left (not_lt.mp h2),
      ite_eq_right h2]
    abel

/-- The terms with the derivative of a ghost add up to `N − 1`. -/
theorem count_T {r s : Fin N} (hrs : s ≤ r) (X : M) :
    (∑ k : Fin N, if r < k ∧ s < k then X else 0) + (∑ i : Fin N, if i < s ∧ i < r then X else 0) +
        (∑ a : Fin N, if s ≤ a ∧ a < r then X else 0) = ((N : ℂ) - 1) • X := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h : ∀ x : Fin N, ((if r < x ∧ s < x then X else 0) + (if x < s ∧ x < r then X else 0) +
      if s ≤ x ∧ x < r then X else 0) = X - if x = r then X else 0 := by
    intro x
    rcases lt_trichotomy x r with h | h | h
    · rw [ite_eq_right (fun hh => not_lt.mpr h.le hh.1), ite_eq_right (ne_of_lt h), sub_zero,
        zero_add]
      by_cases hs : x < s
      · rw [ite_eq_left ⟨hs, h⟩, ite_eq_right (fun hh => not_le.mpr hs hh.1), add_zero]
      · rw [ite_eq_right (fun hh => hs hh.1), ite_eq_left ⟨not_lt.mp hs, h⟩, zero_add]
    · subst h
      rw [ite_eq_right (fun hh => lt_irrefl _ hh.1), ite_eq_right (fun hh => lt_irrefl _ hh.2),
        ite_eq_right (fun hh => lt_irrefl _ hh.2), ite_eq_left rfl, sub_self, add_zero, add_zero]
    · rw [ite_eq_left ⟨h, lt_of_le_of_lt hrs h⟩, ite_eq_right (fun hh => not_lt.mpr h.le hh.2),
        ite_eq_right (fun hh => not_lt.mpr h.le hh.2), ite_eq_right (ne_of_gt h), sub_zero,
        add_zero, add_zero]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul]

theorem Gam_neg_c₁ (r k s : Fin N) :
    mode (W.Y (D.Gam r k)) (-1) (D.c s k) =
      ∑ t, D.B r t (D.C k t (D.c s k)) - ∑ t, D.B t k (D.C t r (D.c s k)) +
        if s < k then D.H.T (D.c s r) else 0 := by
  rw [D.Gam_neg_c]
  have h1 : (if r = s ∧ r < k then D.H.T (D.c k k) else 0) = 0 := by
    rw [D.c_self, map_zero, ite_self]
  have h2 : (if k = k ∧ s < k then D.H.T (D.c s r) else 0) =
      if s < k then D.H.T (D.c s r) else 0 := if_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ rfl rfl
  rw [h1, h2, sub_zero]

theorem Gam_neg_c₂ (i s r : Fin N) :
    mode (W.Y (D.Gam i s)) (-1) (D.c i r) =
      ∑ t, D.B i t (D.C s t (D.c i r)) - ∑ t, D.B t s (D.C t i (D.c i r)) -
        if i < r then D.H.T (D.c s r) else 0 := by
  rw [D.Gam_neg_c]
  have h1 : (if i = i ∧ i < r then D.H.T (D.c s r) else 0) =
      if i < r then D.H.T (D.c s r) else 0 := if_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ rfl rfl
  have h2 : (if s = r ∧ i < s then D.H.T (D.c i i) else 0) = 0 := by
    rw [D.c_self, map_zero, ite_self]
  rw [h1, h2, add_zero]

omit [Module ℂ M] in
theorem ite_sum_sub_add (P : Prop) [Decidable P] (f g : Fin N → M) (h : M) :
    (if P then (∑ t, f t - ∑ t, g t + h) else 0) =
      (∑ t, if P then f t else 0) - (∑ t, if P then g t else 0) + if P then h else 0 := by
  by_cases hP : P
  · simp only [hP, ite_true]
  · simp only [hP, ite_false, Finset.sum_const_zero, sub_zero, add_zero]

omit [Module ℂ M] in
theorem ite_sum_sub_sub (P : Prop) [Decidable P] (f g : Fin N → M) (h : M) :
    (if P then (∑ t, f t - ∑ t, g t - h) else 0) =
      (∑ t, if P then f t else 0) - (∑ t, if P then g t else 0) - if P then h else 0 := by
  by_cases hP : P
  · simp only [hP, ite_true]
  · simp only [hP, ite_false, Finset.sum_const_zero, sub_zero]

/-- The ghost part of the formula for the differential on the hatted currents of `𝔟₋`. -/
theorem Gam_identity {r s : Fin N} (hrs : s ≤ r) :
    (∑ k, if r < k then mode (W.Y (D.Gam r k)) (-1) (D.c s k) else 0) +
        ∑ k, ∑ m, D.B r k (D.C s m (D.c m k)) -
        (∑ i, if i < s then mode (W.Y (D.Gam i s)) (-1) (D.c i r) else 0) -
        ∑ i, ∑ m, D.B i s (D.C i m (D.c m r)) =
      (∑ a, if s ≤ a then mode (W.Y (D.Gam a s)) (-1) (D.c a r) else 0) -
        (∑ a, if a ≤ r then D.C s a (D.Gam r a) else 0) +
        ((N : ℂ) - 1) • D.H.T (D.c s r) := by
  have hG1 : (∑ k, if r < k then mode (W.Y (D.Gam r k)) (-1) (D.c s k) else 0) =
      (∑ k, ∑ t, if r < k then D.B r t (D.C k t (D.c s k)) else 0) -
        (∑ k, ∑ t, if r < k then D.B t k (D.C t r (D.c s k)) else 0) +
        ∑ k : Fin N, if r < k ∧ s < k then D.H.T (D.c s r) else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.Gam_neg_c₁, ite_sum_sub_add, ← ite_and]
  have hG3 : (∑ i, if i < s then mode (W.Y (D.Gam i s)) (-1) (D.c i r) else 0) =
      (∑ i, ∑ t, if i < s then D.B i t (D.C s t (D.c i r)) else 0) -
        (∑ i, ∑ t, if i < s then D.B t s (D.C t i (D.c i r)) else 0) -
        ∑ i : Fin N, if i < s ∧ i < r then D.H.T (D.c s r) else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.Gam_neg_c₂, ite_sum_sub_sub, ← ite_and]
  have hR1 : (∑ a, if s ≤ a then mode (W.Y (D.Gam a s)) (-1) (D.c a r) else 0) =
      (∑ a, ∑ t, if s ≤ a then D.B a t (D.C s t (D.c a r)) else 0) -
        (∑ a, ∑ t, if s ≤ a then D.B t s (D.C t a (D.c a r)) else 0) -
        ∑ a : Fin N, if s ≤ a ∧ a < r then D.H.T (D.c s r) else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [D.Gam_neg_c₂, ite_sum_sub_sub, ← ite_and]
  have hR2 : (∑ a, if a ≤ r then D.C s a (D.Gam r a) else 0) =
      -(∑ a, ∑ t, if a ≤ r then D.B r t (D.C s a (D.c a t)) else 0) +
        ∑ a, ∑ t, if a ≤ r then D.B t a (D.C s a (D.c t r)) else 0 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [D.C_Gam]
    by_cases ha : a ≤ r
    · simp only [ha, ite_true]
    · simp only [ha, ite_false, Finset.sum_const_zero, neg_zero, add_zero]
  have h1 := D.cubic_r r s
  have h2 := D.cubic_s r s
  have h3 := D.cubic_mix r s
  have h4 := count_T hrs (D.H.T (D.c s r))
  rw [hG1, hG3, hR1, hR2, ← h4, ← h1]
  rw [sub_eq_iff_eq_add] at h2
  rw [h2]
  rw [sub_eq_iff_eq_add] at h3
  rw [neg_eq_iff_eq_neg] at h3
  rw [h3]
  abel

theorem chi_eq_zero_of_not_lt (χ : ℂ) {a b : Fin N} (h : ¬ a < b) : chi χ a b = 0 := by
  rw [chi, ite_eq_right]
  intro hh
  exact h (by
    have : a.val < b.val := by omega
    exact this)

/-- The differential on a product `b c`. -/
theorem Q_Bc' (χ : ℂ) (a b d e : Fin N) :
    D.Q χ (D.B a b (D.c d e)) =
      (if a < b then mode (W.Y (D.Jhat a b)) (-1) (D.c d e) else 0) + chi χ a b • D.c d e +
        ∑ m, D.B a b (D.C d m (D.c m e)) := by
  rw [B, D.Q_mode_odd χ (D.b_odd a b), D.Q_b', D.Q_c, map_neg, sub_neg_eq_add, map_sum]
  congr 1
  by_cases h : a < b
  · rw [ite_eq_left h, ite_eq_left h, map_add, mode_add, LinearMap.add_apply, map_smul, mode_smul,
      LinearMap.smul_apply, vacuum_mode, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right h, map_zero, mode_zero, LinearMap.zero_apply,
      chi_eq_zero_of_not_lt χ h, zero_smul, add_zero]

/-- **The differential on the hatted currents of `𝔟₋`** (Arakawa–Molev): for `s ≤ r`,

  `Q Ĵ_rs = ∑_{a ≥ s} Ĵ_as c^ar − ∑_{a ≤ r} c^sa Ĵ_ra + (ℓ + N − 1) ∂c^sr
      + χ (c^{s,r+1} − c^{s−1,r})`. -/
theorem Q_Jhat (χ : ℂ) {r s : Fin N} (hrs : s ≤ r) :
    D.Q χ (D.Jhat r s) =
      (∑ a, if s ≤ a then mode (W.Y (D.Jhat a s)) (-1) (D.c a r) else 0) -
        (∑ a, if a ≤ r then D.C s a (D.Jhat r a) else 0) +
        (ℓ + N - 1) • D.H.T (D.c s r) + ∑ k, chi χ r k • D.c s k - ∑ i, chi χ i s • D.c i r := by
  have hJ1 : (∑ k, if r < k then mode (W.Y (D.Jhat r k)) (-1) (D.c s k) else 0) =
      (∑ k, if r < k then mode (W.Y (D.J r k)) (-1) (D.c s k) else 0) +
        ∑ k, if r < k then mode (W.Y (D.Gam r k)) (-1) (D.c s k) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Jhat, map_add, mode_add, LinearMap.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  have hJ2 : (∑ i, if i < s then mode (W.Y (D.Jhat i s)) (-1) (D.c i r) else 0) =
      (∑ i, if i < s then mode (W.Y (D.J i s)) (-1) (D.c i r) else 0) +
        ∑ i, if i < s then mode (W.Y (D.Gam i s)) (-1) (D.c i r) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Jhat, map_add, mode_add, LinearMap.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  have hJ3 : (∑ a, if s ≤ a then mode (W.Y (D.Jhat a s)) (-1) (D.c a r) else 0) =
      (∑ a, if s ≤ a then mode (W.Y (D.J a s)) (-1) (D.c a r) else 0) +
        ∑ a, if s ≤ a then mode (W.Y (D.Gam a s)) (-1) (D.c a r) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Jhat, map_add, mode_add, LinearMap.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  have hJ4 : (∑ a, if a ≤ r then D.C s a (D.Jhat r a) else 0) =
      (∑ a, if a ≤ r then mode (W.Y (D.J r a)) (-1) (D.c s a) else 0) +
        ∑ a, if a ≤ r then D.C s a (D.Gam r a) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Jhat, map_add, D.C_J]
    split_ifs
    · rfl
    · rw [add_zero]
  have hA : (∑ a, mode (W.Y (D.J r a)) (-1) (D.c s a)) =
      (∑ k, if r < k then mode (W.Y (D.J r k)) (-1) (D.c s k) else 0) +
        ∑ a, if a ≤ r then mode (W.Y (D.J r a)) (-1) (D.c s a) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : r < a
    · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), zero_add]
  have hB : (∑ a, mode (W.Y (D.J a s)) (-1) (D.c a r)) =
      (∑ i, if i < s then mode (W.Y (D.J i s)) (-1) (D.c i r) else 0) +
        ∑ a, if s ≤ a then mode (W.Y (D.J a s)) (-1) (D.c a r) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a < s
    · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_lt.mp h), zero_add]
  have hG := D.Gam_identity hrs
  rw [Jhat, map_add, D.Q_J', Gam, map_sub, map_sum, map_sum]
  simp only [D.Q_Bc', Finset.sum_add_distrib]
  rw [hJ1, hJ2, hJ3, hJ4, hA, hB]
  rw [sub_eq_iff_eq_add] at hG
  rw [sub_eq_iff_eq_add] at hG
  rw [← eq_sub_iff_add_eq] at hG
  rw [hG, show (ℓ + (N : ℂ) - 1) = ℓ + ((N : ℂ) - 1) by ring, add_smul]
  abel

/-- A diagonal hatted current through a ghost `c`. -/
theorem C_Jhat_diag {s r : Fin N} (h : s < r) :
    D.C s r (D.Jhat r r) = mode (W.Y (D.Jhat r r)) (-1) (D.c s r) - D.H.T (D.c s r) := by
  have e := D.comm_Jhat_c r r s r (-1) (-1) W.vacuum
  have e1 : (if s < r then (if r = r then D.c s r else 0) - (if r = s then D.c r r else 0)
      else 0) = D.c s r := by
    rw [ite_eq_left h, ite_eq_left rfl, ite_eq_right (ne_of_gt h), sub_zero]
  rw [(W.creation _).1, (W.creation _).1, e1, show (-1 : ℤ) + -1 = -2 by norm_num, ← T_eq] at e
  rw [C, e, add_sub_cancel_right]

/-- The differential on a diagonal hatted current. -/
theorem Q_Jhat_diag (χ : ℂ) (r : Fin N) :
    D.Q χ (D.Jhat r r) = ∑ k, chi χ r k • D.c r k - ∑ i, chi χ i r • D.c i r := by
  rw [D.Q_Jhat χ le_rfl, D.c_self, map_zero, smul_zero, add_zero]
  have h1 : (∑ a, if r ≤ a then mode (W.Y (D.Jhat a r)) (-1) (D.c a r) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      split_ifs with h
      · rw [D.c_of_not_lt (not_lt.mpr h), map_zero]
      · rfl
  have h2 : (∑ a, if a ≤ r then D.C r a (D.Jhat r a) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      split_ifs with h
      · rw [D.C_of_not_lt (not_lt.mpr h), LinearMap.zero_apply]
      · rfl
  rw [h1, h2, sub_zero, zero_add]

/-- **The differential on a hatted current of the lower nilpotent subalgebra**, in the form
used for the generators: the two diagonal terms are combined into `Ĵ_ss − Ĵ_rr`. -/
theorem Q_Jhat_lt (χ : ℂ) {r s : Fin N} (h : s < r) :
    D.Q χ (D.Jhat r s) =
      mode (W.Y (D.Jhat s s - D.Jhat r r)) (-1) (D.c s r) +
        (∑ a, if s < a then mode (W.Y (D.Jhat a s)) (-1) (D.c a r) else 0) -
        (∑ a, if a < r then D.C s a (D.Jhat r a) else 0) +
        (ℓ + N) • D.H.T (D.c s r) + ∑ k, chi χ r k • D.c s k - ∑ i, chi χ i s • D.c i r := by
  have h1 : (∑ a, if s ≤ a then mode (W.Y (D.Jhat a s)) (-1) (D.c a r) else 0) =
      mode (W.Y (D.Jhat s s)) (-1) (D.c s r) +
        ∑ a, if s < a then mode (W.Y (D.Jhat a s)) (-1) (D.c a r) else 0 := by
    have e : ∀ a, (if s ≤ a then mode (W.Y (D.Jhat a s)) (-1) (D.c a r) else 0) =
        (if a = s then mode (W.Y (D.Jhat s s)) (-1) (D.c s r) else 0) +
          if s < a then mode (W.Y (D.Jhat a s)) (-1) (D.c a r) else 0 := by
      intro a
      rcases lt_trichotomy s a with h' | h' | h'
      · rw [ite_eq_left h'.le, ite_eq_right (ne_of_gt h'), ite_eq_left h', zero_add]
      · subst h'
        rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero]
      · rw [ite_eq_right (not_le.mpr h'), ite_eq_right (ne_of_lt h'),
          ite_eq_right (not_lt.mpr h'.le), add_zero]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ a, if a ≤ r then D.C s a (D.Jhat r a) else 0) =
      D.C s r (D.Jhat r r) + ∑ a, if a < r then D.C s a (D.Jhat r a) else 0 := by
    have e : ∀ a, (if a ≤ r then D.C s a (D.Jhat r a) else 0) =
        (if a = r then D.C s r (D.Jhat r r) else 0) +
          if a < r then D.C s a (D.Jhat r a) else 0 := by
      intro a
      rcases lt_trichotomy a r with h' | h' | h'
      · rw [ite_eq_left h'.le, ite_eq_right (ne_of_lt h'), ite_eq_left h', zero_add]
      · subst h'
        rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero]
      · rw [ite_eq_right (not_le.mpr h'), ite_eq_right (ne_of_gt h'),
          ite_eq_right (not_lt.mpr h'.le), add_zero]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [D.Q_Jhat χ h.le, h1, h2, D.C_Jhat_diag h, map_sub, mode_sub, LinearMap.sub_apply,
    show (ℓ + (N : ℂ)) = (ℓ + N - 1) + 1 by ring, add_smul, one_smul]
  module

end Data

end VOA.DSSln
