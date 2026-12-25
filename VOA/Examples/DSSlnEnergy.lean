/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.GradedCount
import VOA.Examples.DSSlnGhostNumber
import VOA.Examples.DSSlnMiuraImage
import VOA.Examples.DSSlnScreening
import VOA.Examples.LiOperators

/-!
# The energy on the Drinfeld–Sokolov complex at irrational level

Consider a freely generated complex of `𝔰𝔩_N` (`Examples.DSSlnComplex`) with the differential `Q₀`
of the zero character.  At an irrational level the closed vectors of ghost number zero in the span
of the monomials in the hatted currents of the lower triangular matrices are the polynomials in the
diagonal hatted currents: they have depth zero (`Stress.depth_zero_of_closed`).

## The proof

* Let `S` be a stress tensor for the currents (`Data.Stress`), for example the Sugawara vector.
  With the stress tensor `−∑ b ∂c` of the ghosts it gives a vector `ω` (`Data.om`) for which the
  hatted currents have weight one (`Stress.conf_Jhat`), and which is closed (`Stress.Q_om`).
* By the first elimination `ω` is, up to an exact vector, a vector of the span, and by its products
  with the diagonal hatted currents this is their Sugawara vector at the level `ℓ + N` with a
  background charge (`Data.sugC`, `Stress.om_eq`).
* So on a closed vector of the span killed by the positive modes of the diagonal hatted currents the
  weight, a natural number `h`, is given by the zero modes, and `2(ℓ + N) h` is an integer.  At an
  irrational level this forces `h = 0` (`Stress.depth_zero_of_weight`).

## Main declarations

* `DSSln.skew_apply`, `Conf`, `Conf.shift`, `Conf.mode`, `high_nprod` — products with a conformal
  vector.
* `DSSln.Data.Stress`, `Data.Gst`, `Data.om`, `Stress.conf_Jhat`, `Stress.Q_om`, `Stress.Jhat_om`.
* `DSSln.Data.sugC`, `Jhat_sugC`, `Stress.om_eq`, `Stress.om_eq_sugC`.
* `DSSln.Data.wtSpace`, `hatSpan_le_wtSpace` — the weights for the diagonal hatted currents.
* **`DSSln.Data.Stress.depth_zero_of_closed`.**
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)

noncomputable section

/-! ## §1  Products with an even state -/

section General

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M}
  (H : TranslationCovariant W) {ω : M} (hω : ω ∈ W.parity 0)

include H in
/-- **Skew symmetry** for the products of an even state with a state, when the products in the other
order vanish from the index `K` on. -/
theorem skew_apply {p : ZMod 2} {v : M} (hv : v ∈ W.parity p) (K : ℕ)
    (hK : ∀ i : ℕ, K ≤ i → mode (W.Y v) i ω = 0) (hω : ω ∈ W.parity 0) (j : ℕ) :
    mode (W.Y ω) j v = -∑ i ∈ Finset.range K, gBinom (-1) i •
      mode (W.Y (mode (W.Y v) i ω)) (-1 + j - i) W.vacuum := by
  have h := comm_apply H hv hω K hK (-1) j W.vacuum
  rw [(W.creation ω).2 j (Int.natCast_nonneg j), map_zero, (W.creation v).1, koszul_zero_right,
    one_smul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The products of index zero and one of `ω` with `x` are those of a conformal vector with a state
of weight `h`. -/
def Conf (ω x : M) (h : ℂ) : Prop :=
  mode (W.Y ω) 0 x = H.T x ∧ mode (W.Y ω) 1 x = h • x

variable {H}

theorem Conf.add {x y : M} {h : ℂ} (hx : Conf H ω x h) (hy : Conf H ω y h) : Conf H ω (x + y) h :=
  ⟨by rw [map_add, map_add, hx.1, hy.1], by rw [map_add, smul_add, hx.2, hy.2]⟩

theorem Conf.smul {x : M} {h : ℂ} (c : ℂ) (hx : Conf H ω x h) : Conf H ω (c • x) h :=
  ⟨by rw [map_smul, map_smul, hx.1], by rw [map_smul, hx.2, smul_comm]⟩

theorem Conf.zero (h : ℂ) : Conf H ω 0 h :=
  ⟨by rw [map_zero, map_zero], by rw [map_zero, smul_zero]⟩

theorem Conf.neg {x : M} {h : ℂ} (hx : Conf H ω x h) : Conf H ω (-x) h := by
  rw [← neg_one_smul ℂ x]
  exact hx.smul _

theorem Conf.sub {x y : M} {h : ℂ} (hx : Conf H ω x h) (hy : Conf H ω y h) :
    Conf H ω (x - y) h := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Conf.sum {ι : Type*} (s : Finset ι) {x : ι → M} {h : ℂ} (hx : ∀ i ∈ s, Conf H ω (x i) h) :
    Conf H ω (∑ i ∈ s, x i) h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Conf.zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a s)).add (ih fun i hi =>
      hx i (Finset.mem_insert_of_mem hi))

include hω in
/-- **The mode `ω₍₁₎` shifts the modes of a state of weight `h`.** -/
theorem Conf.shift {u : M} {h : ℂ} (hu : Conf H ω u h) (n : ℤ) :
    Shift (mode (W.Y ω) 1) (mode (W.Y u) n) (h - n - 1) := by
  intro x
  have h1 := LiOp.cur_comm H hω 1 u n x
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, hu.1, hu.2] at h1
  rw [h1, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, one_smul, mode_Y_T H,
    map_smul, mode_smul, LinearMap.smul_apply, show n + 1 - 0 - 1 = n by ring,
    show n + 1 - 1 = n by ring, ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  module

include hω in
/-- The products of two states with weights. -/
theorem Conf.mode {u v : M} {h h' : ℂ} (hu : Conf H ω u h) (hv : Conf H ω v h') (n : ℤ) :
    Conf H ω (mode (W.Y u) n v) (h + h' - n - 1) := by
  refine ⟨?_, ?_⟩
  · have h1 := LiOp.cur_comm H hω 0 u n v
    rw [Finset.sum_range_one, Nat.cast_zero, hu.1, hv.1] at h1
    rw [h1, Nat.choose_self, Nat.cast_one, one_smul, mode_Y_T H, mode_T H,
      show n + 0 - 0 = n by ring]
    simp only [neg_smul]
    abel
  · rw [(hu.shift hω n).apply_eigen hv.2]
    congr 1
    ring

include hω in
/-- The higher products of `ω` with a normally ordered product. -/
theorem high_nprod {u v : M} {h : ℂ} (hu : Conf H ω u h)
    (hu' : ∀ j : ℕ, 2 ≤ j → VOA.mode (W.Y ω) j u = 0) (j : ℕ) :
    VOA.mode (W.Y ω) (j + 2 : ℕ) (VOA.mode (W.Y u) (-1) v) =
      VOA.mode (W.Y u) (-1) (VOA.mode (W.Y ω) (j + 2 : ℕ) v) +
        (((j : ℂ) + 2) * h - (j + 1)) • VOA.mode (W.Y u) j v := by
  have h1 := LiOp.cur_comm H hω (j + 2) u (-1) v
  rw [h1, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun i _ => ?_, zero_add,
    Nat.cast_zero, zero_add, Nat.cast_one, hu.1, hu.2, mode_Y_T H, map_smul, mode_smul,
    LinearMap.smul_apply]
  · congr 1
    rw [Nat.choose_zero_right, Nat.choose_one_right,
      show -1 + ((j + 2 : ℕ) : ℤ) - 1 = j by push_cast; ring,
      show -1 + ((j + 2 : ℕ) : ℤ) - 0 - 1 = j by push_cast; ring,
      show -1 + ((j + 2 : ℕ) : ℤ) - 0 = (j : ℤ) + 1 by push_cast; ring, ← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    module
  · rw [hu' (i + 1 + 1) (by omega), map_zero, mode_zero, LinearMap.zero_apply, smul_zero]

end General

/-! ## §2  The conformal vector of the complex -/

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- **A stress tensor for the currents**: an even state with respect to which the currents are
primary of weight one, and whose products with the ghosts are regular. -/
structure Stress (S : M) : Prop where
  even : S ∈ W.parity 0
  J_S : ∀ (r s : Fin N) (j : ℕ), mode (W.Y (D.J r s)) j S = if j = 1 then D.J r s else 0
  b_S : ∀ (r s : Fin N) (j : ℕ), mode (W.Y (D.b r s)) j S = 0
  c_S : ∀ (r s : Fin N) (j : ℕ), mode (W.Y (D.c r s)) j S = 0

variable {D} {S : M} (hS : D.Stress S)

include hS

theorem Stress.S_J (r s : Fin N) (j : ℕ) : mode (W.Y S) j (D.J r s) =
    if j = 0 then D.H.T (D.J r s) else if j = 1 then D.J r s else 0 := by
  rw [skew_apply D.H (D.J_even r s) 2 (fun i hi => by rw [hS.J_S, ite_eq_right (by omega)]) hS.even,
    Finset.sum_range_succ, Finset.sum_range_one, hS.J_S, hS.J_S, ite_eq_right (by omega),
    ite_eq_left rfl, map_zero, mode_zero, LinearMap.zero_apply, smul_zero, zero_add, gBinom_neg_one,
    pow_one, neg_one_smul, neg_neg]
  rcases Nat.lt_trichotomy j 1 with h | h | h
  · obtain rfl : j = 0 := by omega
    rw [ite_eq_left rfl, T_eq D.H]
    norm_num
  · subst h
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    norm_num
    exact (W.creation _).1
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    rw [show (-1 : ℤ) + ((m + 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (m : ℤ) by push_cast; ring]
    exact (W.creation _).2 _ (Int.natCast_nonneg m)

theorem Stress.S_b (r s : Fin N) (j : ℕ) : mode (W.Y S) j (D.b r s) = 0 := by
  rw [skew_apply D.H (D.b_odd r s) 0 (fun i _ => hS.b_S r s i) hS.even,
    Finset.sum_range_zero, neg_zero]

theorem Stress.S_c (r s : Fin N) (j : ℕ) : mode (W.Y S) j (D.c r s) = 0 := by
  rw [skew_apply D.H (D.c_odd r s) 0 (fun i _ => hS.c_S r s i) hS.even,
    Finset.sum_range_zero, neg_zero]

omit hS in
/-- The products of `b ∂c` with a state whose only singular products with `b` and `c` are those of
index zero. -/
theorem BTc_mode (r s : Fin N) {x X Y : M} (hb : ∀ i : ℕ, mode (W.Y (D.b r s)) i x =
    if i = 0 then X else 0)
    (hc : ∀ i : ℕ, mode (W.Y (D.c r s)) i x = if i = 0 then Y else 0) (j : ℕ) :
    mode (W.Y (D.B r s (D.H.T (D.c r s)))) j x =
      (if j ≤ 1 then -mode (W.Y (D.b r s)) ((j : ℤ) - 2) Y else 0) +
        ((j : ℂ) - 1) • mode (W.Y (D.c r s)) ((j : ℤ) - 2) X := by
  have hT : ∀ (n : ℤ) (y : M), mode (W.Y (D.H.T (D.c r s))) n y =
      (-n) • mode (W.Y (D.c r s)) (n - 1) y := fun n y => mode_Y_T D.H _ n y
  have hTx : ∀ i : ℕ, mode (W.Y (D.H.T (D.c r s))) i x = if i = 1 then -Y else 0 := by
    intro i
    rw [hT]
    rcases Nat.lt_trichotomy i 1 with h | h | h
    · obtain rfl : i = 0 := by omega
      rw [Nat.cast_zero, neg_zero, zero_smul, ite_eq_right (by omega)]
    · subst h
      have h0 := hc 0
      rw [Nat.cast_zero, ite_eq_left rfl] at h0
      rw [Nat.cast_one, sub_self, h0, ite_eq_left rfl, neg_smul, one_smul]
    · rw [show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega, hc, ite_eq_right (by omega), smul_zero,
        ite_eq_right (by omega)]
  rw [B, NPCalc.nprod_apply D.H (D.b_odd r s) (D.H.T_mem_parity (D.c_odd r s)) j x 2 1
    (fun i hi => ?_)
    (fun i hi => by rw [hb, ite_eq_right (by omega)])]
  · have hk : koszul (1 : ZMod 2) 1 = -1 := by
      rw [koszul]
      norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one, hb, ite_eq_left rfl, hk,
      show (j : ℤ) + ((0 : ℕ) : ℤ) = ((j : ℕ) : ℤ) by simp,
      show (j : ℤ) + ((1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, hTx, hTx, hT,
      show (j : ℤ) - 1 - ((0 : ℕ) : ℤ) - 1 = (j : ℤ) - 2 by push_cast; ring,
      ← Int.cast_smul_eq_zsmul ℂ]
    congr 1
    · rcases Nat.lt_trichotomy j 1 with h | h | h
      · obtain rfl : j = 0 := by omega
        rw [ite_eq_right (by omega), map_zero, zero_add, ite_eq_left rfl,
          ite_eq_left (by omega), map_neg]
        rfl
      · subst h
        rw [ite_eq_left rfl, ite_eq_right (by omega), map_zero, add_zero,
          ite_eq_left le_rfl, map_neg]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        map_zero, map_zero,
          add_zero]
    · push_cast
      module
  · rw [show (j : ℤ) + (i : ℤ) = ((j + i : ℕ) : ℤ) by push_cast; ring, hTx, ite_eq_right (by omega)]

variable (D) in
/-- **The stress tensor of the ghosts**, `−∑ b ∂c`: the ghosts `b` have weight one, the ghosts `c`
weight zero. -/
def Gst : M := -∑ r, ∑ s, D.B r s (D.H.T (D.c r s))

omit hS

theorem Gst_even : D.Gst ∈ W.parity 0 := by
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_)
  have h := W.parity_mode _ (D.b_odd r s) _ (D.H.T_mem_parity (D.c_odd r s)) (-1)
  rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h

theorem Gst_mode (j : ℕ) (x : M) : mode (W.Y D.Gst) j x =
    -∑ r, ∑ s, mode (W.Y (D.B r s (D.H.T (D.c r s)))) j x := by
  rw [Gst, map_neg, mode_neg, LinearMap.neg_apply, mode_Y_sum]
  simp only [mode_Y_sum]

theorem Gst_c (a b : Fin N) (j : ℕ) :
    mode (W.Y D.Gst) j (D.c a b) = if j = 0 then D.H.T (D.c a b) else 0 := by
  have h : ∀ r s : Fin N, mode (W.Y (D.B r s (D.H.T (D.c r s)))) j (D.c a b) =
      if a = r ∧ b = s then ((j : ℂ) - 1) • mode (W.Y (D.c a b)) ((j : ℤ) - 2) W.vacuum else 0 := by
    intro r s
    rw [BTc_mode (D := D) r s (X := if r = a ∧ s = b ∧ r < s then W.vacuum else 0) (Y := 0)
      (fun i => by
        rw [D.b_c]
        by_cases hi : i = 0
        · simp only [hi, true_and, ite_true]
        · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi])
      (fun i => by rw [D.c_c, ite_self]), map_zero, neg_zero, ite_self, zero_add]
    by_cases h1 : a = r ∧ b = s
    · obtain ⟨rfl, rfl⟩ := h1
      rw [ite_eq_left (⟨rfl, rfl⟩ : a = a ∧ b = b)]
      by_cases h2 : a < b
      · rw [ite_eq_left (⟨rfl, rfl, h2⟩ : a = a ∧ b = b ∧ a < b)]
      · rw [D.c_of_not_lt h2, map_zero, mode_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    · rw [ite_eq_right (fun h => h1 ⟨h.1.symm, h.2.1.symm⟩), ite_eq_right h1, map_zero, smul_zero]
  rw [Gst_mode]
  simp only [h]
  rw [sum_pair a b fun _ _ => ((j : ℂ) - 1) • mode (W.Y (D.c a b)) ((j : ℤ) - 2) W.vacuum]
  rcases Nat.lt_trichotomy j 1 with h | h | h
  · obtain rfl : j = 0 := by omega
    rw [ite_eq_left rfl, T_eq D.H]
    norm_num
  · subst h
    norm_num
  · rw [ite_eq_right (by omega), show (j : ℤ) - 2 = ((j - 2 : ℕ) : ℤ) by omega,
      (W.creation _).2 _ (Int.natCast_nonneg _), smul_zero, neg_zero]

theorem Gst_b (a b : Fin N) (j : ℕ) : mode (W.Y D.Gst) j (D.b a b) =
    if j = 0 then D.H.T (D.b a b) else if j = 1 then D.b a b else 0 := by
  have h : ∀ r s : Fin N, mode (W.Y (D.B r s (D.H.T (D.c r s)))) j (D.b a b) =
      if a = r ∧ b = s then (if j ≤ 1 then -mode (W.Y (D.b a b)) ((j : ℤ) - 2) W.vacuum else 0)
        else 0 := by
    intro r s
    rw [BTc_mode (D := D) r s (X := 0) (Y := if r = a ∧ s = b ∧ r < s then W.vacuum else 0)
      (fun i => by rw [D.b_b, ite_self])
      (fun i => by
        rw [D.c_b]
        by_cases hi : i = 0
        · simp only [hi, true_and, ite_true]
        · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi]), map_zero, smul_zero, add_zero]
    by_cases h1 : a = r ∧ b = s
    · obtain ⟨rfl, rfl⟩ := h1
      rw [ite_eq_left (⟨rfl, rfl⟩ : a = a ∧ b = b)]
      by_cases h2 : a < b
      · rw [ite_eq_left (⟨rfl, rfl, h2⟩ : a = a ∧ b = b ∧ a < b)]
      · rw [D.b_of_not_lt h2, map_zero, mode_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    · have h2 : (if r = a ∧ s = b ∧ r < s then W.vacuum else (0 : M)) = 0 :=
        ite_eq_right (fun h => h1 ⟨h.1.symm, h.2.1.symm⟩)
      rw [h2, ite_eq_right h1, map_zero, neg_zero, ite_self]
  rw [Gst_mode]
  simp only [h]
  rw [sum_pair a b fun _ _ => if j ≤ 1 then -mode (W.Y (D.b a b)) ((j : ℤ) - 2) W.vacuum else 0]
  rcases Nat.lt_trichotomy j 1 with h | h | h
  · obtain rfl : j = 0 := by omega
    rw [ite_eq_left rfl, ite_eq_left (by omega), neg_neg, T_eq D.H]
    norm_num
  · subst h
    rw [ite_eq_left le_rfl, neg_neg, ite_eq_right (by omega), ite_eq_left rfl]
    norm_num
    exact (W.creation _).1
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]

theorem Gst_J (a b : Fin N) (j : ℕ) : mode (W.Y D.Gst) j (D.J a b) = 0 := by
  have h : ∀ r s : Fin N, mode (W.Y (D.B r s (D.H.T (D.c r s)))) j (D.J a b) = 0 := by
    intro r s
    rw [BTc_mode (D := D) r s (X := 0) (Y := 0) (fun i => by rw [D.b_J, ite_self])
      (fun i => by rw [D.c_J, ite_self]), map_zero, map_zero, neg_zero, ite_self,
        smul_zero, add_zero]
  rw [Gst_mode]
  simp only [h, Finset.sum_const_zero, neg_zero]

variable (D S) in
/-- **The conformal vector of the complex**: a stress tensor for the currents plus that of the
ghosts. -/
def om : M := S + D.Gst

include hS in
theorem Stress.om_even : D.om S ∈ W.parity 0 := Submodule.add_mem _ hS.even Gst_even

theorem om_mode (j : ℕ) (x : M) :
    mode (W.Y (D.om S)) j x = mode (W.Y S) j x + mode (W.Y D.Gst) j x := by
  rw [om, map_add, mode_add, LinearMap.add_apply]

include hS

theorem Stress.om_J (r s : Fin N) (j : ℕ) : mode (W.Y (D.om S)) j (D.J r s) =
    if j = 0 then D.H.T (D.J r s) else if j = 1 then D.J r s else 0 := by
  rw [om_mode, hS.S_J, Gst_J, add_zero]

theorem Stress.om_b (r s : Fin N) (j : ℕ) : mode (W.Y (D.om S)) j (D.b r s) =
    if j = 0 then D.H.T (D.b r s) else if j = 1 then D.b r s else 0 := by
  rw [om_mode, hS.S_b, Gst_b, zero_add]

theorem Stress.om_c (r s : Fin N) (j : ℕ) : mode (W.Y (D.om S)) j (D.c r s) =
    if j = 0 then D.H.T (D.c r s) else 0 := by
  rw [om_mode, hS.S_c, Gst_c, zero_add]

theorem Stress.conf_J (r s : Fin N) : Conf D.H (D.om S) (D.J r s) 1 :=
  ⟨hS.om_J r s 0, (hS.om_J r s 1).trans (one_smul ℂ _).symm⟩

theorem Stress.conf_b (r s : Fin N) : Conf D.H (D.om S) (D.b r s) 1 :=
  ⟨hS.om_b r s 0, (hS.om_b r s 1).trans (one_smul ℂ _).symm⟩

theorem Stress.conf_c (r s : Fin N) : Conf D.H (D.om S) (D.c r s) 0 :=
  ⟨hS.om_c r s 0, (hS.om_c r s 1).trans (zero_smul ℂ _).symm⟩

theorem Stress.conf_Bc (a b d e : Fin N) : Conf D.H (D.om S) (D.B a b (D.c d e)) 1 := by
  have h := (hS.conf_b a b).mode hS.om_even (hS.conf_c d e) (-1)
  norm_num at h
  exact h

/-- The hatted currents have weight one. -/
theorem Stress.conf_Jhat (r s : Fin N) : Conf D.H (D.om S) (D.Jhat r s) 1 := by
  rw [Jhat, Gam]
  exact (hS.conf_J r s).add ((Conf.sum _ fun k _ => hS.conf_Bc r k s k).sub
    (Conf.sum _ fun i _ => hS.conf_Bc i s i r))

/-- The higher products of the conformal vector with a product `b c`. -/
theorem Stress.om_high_Bc (a b d e : Fin N) (j : ℕ) :
    mode (W.Y (D.om S)) (j + 2 : ℕ) (D.B a b (D.c d e)) =
      if j = 0 ∧ a = d ∧ b = e ∧ a < b then W.vacuum else 0 := by
  rw [B, high_nprod hS.om_even (hS.conf_b a b) (fun j hj => by
    rw [hS.om_b, ite_eq_right (by omega), ite_eq_right (by omega)]), hS.om_c,
      ite_eq_right (by omega),
    map_zero, zero_add, D.b_c]
  have e : ((j : ℂ) + 2) * 1 - (j + 1) = 1 := by ring
  rw [e, one_smul]

/-! ## §3  The conformal vector is closed -/

omit hS in
theorem Jchi_zero (r s : Fin N) : D.Jchi 0 r s = D.J r s := by
  rw [Jchi, chi_zero, zero_smul, add_zero]

/-- The differential of the zero character has weight one. -/
theorem Stress.conf_q : Conf D.H (D.om S) (D.q 0) 1 := by
  rw [q, cub]
  refine (Conf.sum _ fun r _ => Conf.sum _ fun s _ => ?_).sub
    (Conf.sum _ fun i _ => Conf.sum _ fun j _ => Conf.sum _ fun k _ => ?_)
  · have h := (hS.conf_J r s).mode hS.om_even (hS.conf_c r s) (-1)
    norm_num at h
    rwa [Jchi_zero]
  · have h := (hS.conf_c i j).mode hS.om_even ((hS.conf_c j k).mode hS.om_even
    (hS.conf_b i k) (-1)) (-1)
    norm_num at h
    exact h

/-- The differential of the zero character is primary. -/
theorem Stress.om_high_q (j : ℕ) : mode (W.Y (D.om S)) (j + 2 : ℕ) (D.q 0) = 0 := by
  have hc : ∀ (r s : Fin N) (j : ℕ), 2 ≤ j → mode (W.Y (D.om S)) j (D.c r s) = 0 :=
    fun r s j hj => by
    rw [hS.om_c, ite_eq_right (by omega)]
  have h1 : ∀ r s : Fin N, mode (W.Y (D.om S)) (j + 2 : ℕ)
      (mode (W.Y (D.Jchi 0 r s)) (-1) (D.c r s)) = 0 := by
    intro r s
    rw [Jchi_zero, high_nprod hS.om_even (hS.conf_J r s) (fun j hj => by
      rw [hS.om_J, ite_eq_right (by omega), ite_eq_right (by omega)]),
        hc r s _ (by omega), map_zero,
      zero_add, D.J_c, smul_zero]
  have h2 : ∀ i k l : Fin N, mode (W.Y (D.om S)) (j + 2 : ℕ) (D.C i k (D.C k l (D.b i l))) = 0 := by
    intro i k l
    by_cases hik : i < k
    · rw [C, high_nprod hS.om_even (hS.conf_c i k) (hc i k),
        high_nprod hS.om_even (hS.conf_c k l) (hc k l), hS.om_b, ite_eq_right (by omega),
        ite_eq_right (by omega), map_zero, zero_add, D.c_b, ite_eq_right (fun h => hik.ne' h.2.1),
        smul_zero, map_zero, zero_add]
      have h3 : mode (W.Y (D.c i k)) j (mode (W.Y (D.c k l)) (-1) (D.b i l)) = 0 := by
        rw [D.ann_c_C, D.c_b]
        by_cases hkl : k = l
        · subst hkl
          rw [D.C_of_not_lt (lt_irrefl k), LinearMap.zero_apply, neg_zero]
        · rw [ite_eq_right (fun h => hkl h.2.2.1), map_zero, neg_zero]
      rw [h3, smul_zero]
    · rw [D.C_of_not_lt hik, LinearMap.zero_apply, map_zero]
  rw [q, cub, map_sub, map_sum, map_sum]
  simp only [map_sum, h1, h2, Finset.sum_const_zero, sub_zero]

/-- **The conformal vector is closed** for the differential of the zero character. -/
theorem Stress.Q_om : D.Q 0 (D.om S) = 0 := by
  have h := zero_skew D.H (D.q_odd 0) hS.om_even (fun j hj => by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    exact hS.om_high_q m)
  rw [hS.conf_q.1, hS.conf_q.2, one_smul, sub_self, smul_zero, neg_zero] at h
  exact h

/-- The differential of the zero character commutes with the modes of the conformal vector. -/
theorem Stress.Q_om_mode (n : ℤ) (x : M) :
    D.Q 0 (mode (W.Y (D.om S)) n x) = mode (W.Y (D.om S)) n (D.Q 0 x) := by
  rw [D.Q_mode_even 0 hS.om_even, hS.Q_om, map_zero, mode_zero, LinearMap.zero_apply, zero_add]

/-- The conformal vector has ghost number zero. -/
theorem Stress.Gh_om : D.Gh (D.om S) = 0 := by
  have h1 : D.Gh S = 0 := by
    rw [Gh_apply, g, mode_Y_sum]
    simp only [mode_Y_sum]
    have h : ∀ r s : Fin N, mode (W.Y (D.B r s (D.c r s))) 0 S = 0 := by
      intro r s
      have h := NPCalc.nprod_apply D.H (D.b_odd r s) (D.c_odd r s) 0 S 0 0
        (fun j _ => by rw [zero_add, hS.c_S]) (fun j _ => hS.b_S r s j)
      rw [Finset.sum_range_zero, Finset.sum_range_zero, smul_zero, add_zero] at h
      exact h
    simp only [h, Finset.sum_const_zero, neg_zero]
  have h2 : D.Gh D.Gst = 0 := by
    rw [Gst, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h3 : D.Gh (D.H.T (D.c r s)) = (1 : ℂ) • D.H.T (D.c r s) := by
      rw [T_eq D.H, (D.shift_Gh_c r s (-2)).apply_eigen (by rw [D.Gh_vacuum, zero_smul]), zero_add]
    rw [B, (D.shift_Gh_b r s (-1)).apply_eigen h3, add_neg_cancel, zero_smul]
  rw [om, map_add, h1, h2, add_zero]

/-! ## §4  The Sugawara vector of the diagonal hatted currents -/

variable (N) in
/-- The background charge of a diagonal hatted current. -/
def bg (t : Fin N) : ℂ :=
  (∑ k : Fin N, if t < k then (1 : ℂ) else 0) - ∑ i : Fin N, if i < t then (1 : ℂ) else 0

omit hS in
theorem sum_bg : ∑ t, bg N t = 0 := by
  simp only [bg, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

omit hS in
theorem ite_smul_vac {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (x : M) :
    (∑ k, if P k then x else 0) = (∑ k, if P k then (1 : ℂ) else 0) • x := by
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [ite_smul, one_smul, zero_smul]

theorem Stress.om_high_Jhat (t : Fin N) (j : ℕ) : mode (W.Y (D.om S)) (j + 2 : ℕ) (D.Jhat t t) =
    if j = 0 then bg N t • W.vacuum else 0 := by
  rw [Jhat, Gam, map_add, map_sub, map_sum, map_sum, hS.om_J, ite_eq_right (by omega),
    ite_eq_right (by omega), zero_add]
  simp only [hS.om_high_Bc]
  by_cases hj : j = 0
  · simp only [hj, true_and, ite_true]
    rw [ite_smul_vac (fun k => t < k) W.vacuum, ite_smul_vac (fun i => i < t) W.vacuum, ← sub_smul]
    rfl
  · simp only [hj, false_and, ite_false, Finset.sum_const_zero, sub_zero]

/-- **The products of the diagonal hatted currents with the conformal vector.** -/
theorem Stress.Jhat_om (t : Fin N) (j : ℕ) : mode (W.Y (D.Jhat t t)) j (D.om S) =
    if j = 1 then D.Jhat t t else if j = 2 then -(bg N t • W.vacuum) else 0 := by
  have hc := hS.conf_Jhat t t
  have h2 := hS.om_high_Jhat t 0
  rw [ite_eq_left rfl, zero_add] at h2
  rw [skew_apply D.H hS.om_even 3 (fun i hi => by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    rw [hS.om_high_Jhat, ite_eq_right (by omega)]) (D.Jhat_even t t)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h2, Nat.cast_zero,
    Nat.cast_one, hc.1, hc.2, one_smul, mode_Y_T D.H, map_smul, mode_smul, LinearMap.smul_apply,
    vacuum_mode, gBinom_neg_one, gBinom_neg_one, gBinom_neg_one, ← Int.cast_smul_eq_zsmul ℂ]
  rw [show (-1 : ℤ) + j - 0 - 1 = (j : ℤ) - 2 by ring, show (-1 : ℤ) + j - 1 = (j : ℤ) - 2 by ring,
    if_congr (show (-1 : ℤ) + j - (2 : ℕ) = -1 ↔ j = 2 by push_cast; omega) rfl rfl]
  rcases Nat.lt_trichotomy j 1 with h | h | h
  · obtain rfl : j = 0 := by omega
    norm_num
  · subst h
    norm_num
    exact (W.creation _).1
  · have h0 : mode (W.Y (D.Jhat t t)) ((j : ℤ) - 2) W.vacuum = 0 := by
      rw [show (j : ℤ) - 2 = ((j - 2 : ℕ) : ℤ) by omega]
      exact (W.creation _).2 _ (Int.natCast_nonneg _)
    rw [h0, ite_eq_right (show ¬ j = 1 by omega)]
    by_cases hj : j = 2
    · subst hj
      norm_num
    · rw [ite_eq_right hj, ite_eq_right hj]
      simp only [smul_zero, add_zero, neg_zero]

omit hS

/-- The commutators of the diagonal hatted currents. -/
theorem comm_diag (u t : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.Jhat u u)) m (mode (W.Y (D.Jhat t t)) n x) =
      mode (W.Y (D.Jhat t t)) n (mode (W.Y (D.Jhat u u)) m x) +
        (if m + n = 0 then (m : ℂ) * ((ℓ + N) * kd N u u t t) else 0) • x := by
  have h := D.comm_Jhat_Jhat (le_refl u) (le_refl t) m n x
  have h0 : ((if u = t then D.Jhat u t else 0) - (if t = u then D.Jhat t u else 0)) = 0 := by
    by_cases hut : u = t
    · subst hut
      rw [sub_self]
    · rw [ite_eq_right hut, ite_eq_right (Ne.symm hut), sub_zero]
  rw [h0, map_zero, mode_zero, LinearMap.zero_apply, add_zero] at h
  exact h

variable (D) in
/-- **The Sugawara vector of the diagonal hatted currents** with its background charge. -/
def sugC : M := (2 * (ℓ + N))⁻¹ • (∑ t, mode (W.Y (D.Jhat t t)) (-1) (D.Jhat t t) -
  ∑ t, bg N t • D.H.T (D.Jhat t t))

theorem kd_diag (u t : Fin N) : kd N u u t t = (if u = t then 1 else 0) - (N : ℂ)⁻¹ := by
  rw [kd, ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ t = t)]
  congr 1
  by_cases h : u = t
  · rw [ite_eq_left ⟨h, h.symm⟩, ite_eq_left h]
  · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h]

theorem Jhat_mode_diag (u t : Fin N) (j : ℕ) : mode (W.Y (D.Jhat u u)) j (D.Jhat t t) =
    if j = 1 then ((ℓ + N) * kd N u u t t) • W.vacuum else 0 := by
  have h := comm_diag (D := D) u t j (-1) W.vacuum
  rw [(W.creation _).1, (W.creation _).2 j (Int.natCast_nonneg j), map_zero, zero_add] at h
  rw [h]
  by_cases hj : j = 1
  · subst hj
    rw [ite_eq_left (by norm_num), ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right (by omega), ite_eq_right hj, zero_smul]

theorem Jhat_mode_square (u t : Fin N) (j : ℕ) :
    mode (W.Y (D.Jhat u u)) j (mode (W.Y (D.Jhat t t)) (-1) (D.Jhat t t)) =
      if j = 1 then (2 * ((ℓ + N) * kd N u u t t)) • D.Jhat t t else 0 := by
  rw [comm_diag, Jhat_mode_diag]
  by_cases hj : j = 1
  · subst hj
    rw [ite_eq_left (show ((1 : ℕ) : ℤ) + -1 = 0 by norm_num), ite_eq_left rfl,
      ite_eq_left rfl, map_smul,
      (W.creation _).1]
    push_cast
    module
  · rw [ite_eq_right (show ¬ (j : ℤ) + -1 = 0 by omega), ite_eq_right hj, ite_eq_right hj, map_zero,
      zero_smul, add_zero]

theorem Jhat_mode_T (u t : Fin N) (j : ℕ) :
    mode (W.Y (D.Jhat u u)) j (D.H.T (D.Jhat t t)) =
      if j = 2 then (2 * ((ℓ + N) * kd N u u t t)) • W.vacuum else 0 := by
  rw [mode_T D.H, Jhat_mode_diag, ← Int.cast_smul_eq_zsmul ℂ]
  have h1 : D.H.T (if j = 1 then ((ℓ + N) * kd N u u t t) • W.vacuum else 0) = 0 := by
    split_ifs
    · rw [map_smul, D.H.vacuum_zero, smul_zero]
    · rw [map_zero]
  rw [h1, zero_add]
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [ite_eq_right (by omega), Nat.cast_zero, Int.cast_zero, zero_smul]
  · rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, Jhat_mode_diag]
    by_cases hj : j = 2
    · subst hj
      rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul]
      norm_num
    · rw [ite_eq_right (by omega), ite_eq_right hj, smul_zero]

/-- The product of a diagonal hatted current with the Sugawara vector. -/
theorem Jhat_sugC (hF : D.Free) (hκ : ℓ + N ≠ 0) (u : Fin N) (j : ℕ) :
    mode (W.Y (D.Jhat u u)) j D.sugC =
      if j = 1 then D.Jhat u u else if j = 2 then -(bg N u • W.vacuum) else 0 := by
  rw [sugC, map_smul, map_sub, map_sum, map_sum]
  simp only [map_smul, Jhat_mode_square, Jhat_mode_T]
  have h2 : (2 * (ℓ + N)) ≠ 0 := mul_ne_zero two_ne_zero hκ
  by_cases h1 : j = 1
  · subst h1
    simp only [ite_true, show ¬ (1 = 2) by omega, ite_false, smul_zero,
      Finset.sum_const_zero, sub_zero]
    have e : (∑ t, (2 * ((ℓ + N) * kd N u u t t)) • D.Jhat t t) = (2 * (ℓ + N)) • D.Jhat u u := by
      have h3 : ∀ t, (2 * ((ℓ + N) * kd N u u t t)) • D.Jhat t t =
          (if u = t then (2 * (ℓ + N)) • D.Jhat t t else 0) -
            (2 * (ℓ + N) * (N : ℂ)⁻¹) • D.Jhat t t := by
        intro t
        rw [kd_diag]
        split_ifs <;> module
      simp only [h3, Finset.sum_sub_distrib]
      rw [← Finset.smul_sum, D.sum_Jhat_diag hF.trace, smul_zero, sub_zero, sum_single]
    rw [e, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · by_cases h3 : j = 2
    · subst h3
      simp only [ite_true, show ¬ (2 = 1) by omega, ite_false, Finset.sum_const_zero, zero_sub]
      have e : (∑ t, bg N t • (2 * ((ℓ + N) * kd N u u t t)) • W.vacuum) =
          (2 * (ℓ + N)) • bg N u • W.vacuum := by
        have h4 : ∀ t, bg N t • (2 * ((ℓ + N) * kd N u u t t)) • W.vacuum =
            (if u = t then (2 * (ℓ + N)) • bg N t • W.vacuum else 0) -
              bg N t • ((2 * (ℓ + N) * (N : ℂ)⁻¹) • W.vacuum) := by
          intro t
          rw [kd_diag]
          split_ifs <;> module
        simp only [h4, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, sum_bg, zero_smul, sub_zero, sum_single]
      rw [e, smul_neg, smul_smul, inv_mul_cancel₀ h2, one_smul]
    · simp only [h1, h3, ite_false, smul_zero, Finset.sum_const_zero, sub_zero]

theorem Q_sugC : D.Q 0 D.sugC = 0 := by
  rw [sugC, map_smul, map_sub, map_sum, map_sum]
  simp only [D.Q_zero_comm_diag, D.Q_zero_Jhat_diag, map_smul, D.Q_T, map_zero, smul_zero,
    Finset.sum_const_zero, sub_zero]

theorem sugC_even : D.sugC ∈ W.parity 0 := by
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sum_mem _ fun t _ => ?_)
    (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (D.H.T_mem_parity (D.Jhat_even t t))))
  have h := W.parity_mode _ (D.Jhat_even t t) _ (D.Jhat_even t t) (-1)
  rwa [add_zero] at h

theorem sugC_mem_hatSpan (hF : D.Free) : D.sugC ∈ D.hatSpan := by
  have h : ∀ t, D.Jhat t t ∈ D.hatSpan := fun t => D.Jhat_mem_hatSpan hF le_rfl
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sum_mem _ fun t _ =>
    D.mode_mem_hatSpan hF (h t) (h t) _) (Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (D.T_mem_hatSpan hF (h t))))

theorem Gh_sugC : D.Gh D.sugC = 0 := by
  have h1 : ∀ t, D.Gh (mode (W.Y (D.Jhat t t)) (-1) (D.Jhat t t)) = 0 := fun t => by
    rw [(D.shift_Gh_Jhat t t _).apply_eigen (D.Gh_Jhat t t), add_zero, zero_smul]
  have h2 : ∀ t, D.Gh (D.H.T (D.Jhat t t)) = 0 := fun t => by
    rw [T_eq D.H, (D.shift_Gh_Jhat t t _).apply_eigen (μ := 0)
      (by rw [D.Gh_vacuum, zero_smul]), add_zero,
      zero_smul]
  rw [sugC, map_smul, map_sub, map_sum, map_sum]
  simp only [map_smul, h1, h2, smul_zero, Finset.sum_const_zero, sub_zero]

/-- An operator that commutes with the diagonal hatted currents and kills the vacuum kills the
vectors of depth zero. -/
theorem eq_zero_of_depth_zero (hF : D.Free) {A : End ℂ M}
    (hA : ∀ (t : Fin N) (n : ℤ) (x : M), A (mode (W.Y (D.Jhat t t)) n x) =
      mode (W.Y (D.Jhat t t)) n (A x)) (h0 : A W.vacuum = 0) {v : M} (hv : v ∈ D.hatSpan)
    (hv0 : D.Dρ v = 0) : A v = 0 := by
  have hhd : ∀ (m' : ℕ) (n : ℤ) (x : M), A (mode (W.Y (hd D.Jhat 0 m')) n x) =
      mode (W.Y (hd D.Jhat 0 m')) n (A x) := by
    intro m' n x
    rw [hd, map_sum, mode_finset_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum, mode_finset_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : r.val = s.val + 0 ∧ s.val < m'
    · have hrs : r = s := Fin.ext (by omega)
      subst hrs
      rw [ite_eq_left h]
      exact hA r n x
    · rw [ite_eq_right h, map_zero, mode_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have key : ∀ κ₂ : Slot N →₀ ℕ × Fin 2, hatDepth κ₂ 0 = 0 → A (D.hatState κ₂ 0) = 0 := by
    intro κ₂ h
    obtain ⟨-, hκ⟩ := hatDepth_eq_zero h
    rw [hatState, sprod_zero, Module.End.one_apply, sprod]
    rw [comm_list_prod A (fun l => pairOp (slotX W D.gen₂) (slotC W D.gen₂) l (κ₂ l)) _
      (fun l hl y => ?_) W.vacuum, h0, map_zero]
    obtain ⟨h1, h2⟩ := hκ l ((Finset.mem_sort _).mp hl)
    change A ((slotX W D.gen₂ l ^ (κ₂ l).1 * slotC W D.gen₂ l ^ (κ₂ l).2.val) y) =
      (slotX W D.gen₂ l ^ (κ₂ l).1 * slotC W D.gen₂ l ^ (κ₂ l).2.val) (A y)
    rw [h1, Fin.val_zero, pow_zero, mul_one]
    rcases Nat.mul_eq_zero.mp h2 with h3 | h3
    · rw [h3, pow_zero]
      rfl
    · refine comm_pow A _ (fun z => ?_) _ y
      have e : D.gen₂ (Sp.x (ofLex l).1) = hd D.Jhat 0 ((ofLex l).1.i.val + 1) := by
        change hd D.Jhat ((ofLex l).1.ht - 1) _ = _
        rw [h3]
      change A (mode (W.Y (D.gen₂ (Sp.x (ofLex l).1))) _ z) =
        mode (W.Y (D.gen₂ (Sp.x (ofLex l).1))) _ (A z)
      rw [e]
      exact hhd _ _ z
  have h := D.mem_span_depth_zero hF hv hv0
  refine (LinearMap.mem_ker.mp ((Submodule.span_le.mpr ?_ : _ ≤ LinearMap.ker A) h))
  rintro _ ⟨κ₂, hκ, rfl⟩
  exact key κ₂ hκ

/-! ## §5  The weights -/

/-- The weights of the creation modes of the hatted generators. -/
def wtSp : Sp N × ℕ → ℕ
  | (Sp.x _, n) => n + 1
  | (Sp.c _, n) => n
  | (Sp.p _, n) => n + 1
  | _ => 0

theorem Stress.shift_om_op (hS : D.Stress S) (x : Sp N × ℕ) :
    Shift (mode (W.Y (D.om S)) 1) (op W D.gen₂ x) (wtSp x : ℂ) := by
  have hhd : ∀ p m' : ℕ, Conf D.H (D.om S) (hd D.Jhat p m') 1 := fun p m' =>
    Conf.sum _ fun r _ => Conf.sum _ fun s _ => by
      split_ifs
      · exact hS.conf_Jhat r s
      · exact Conf.zero _
  obtain ⟨u, n⟩ := x
  cases u with
  | e γ =>
    change Shift _ (mode (W.Y 0) _) ((0 : ℕ) : ℂ)
    rw [map_zero, mode_zero]
    exact Shift.zero _
  | b γ =>
    change Shift _ (mode (W.Y 0) _) ((0 : ℕ) : ℂ)
    rw [map_zero, mode_zero]
    exact Shift.zero _
  | x γ =>
    refine ((hhd _ _).shift hS.om_even _).congr ?_
    change (1 : ℂ) - ((-(n : ℤ) - 1 : ℤ) : ℂ) - 1 = ((n + 1 : ℕ) : ℂ)
    push_cast
    ring
  | c γ =>
    refine ((hS.conf_c γ.i γ.j).shift hS.om_even _).congr ?_
    change (0 : ℂ) - ((-(n : ℤ) - 1 : ℤ) : ℂ) - 1 = (n : ℂ)
    push_cast
    ring
  | p d =>
    refine ((hhd _ _).shift hS.om_even _).congr ?_
    change (1 : ℂ) - ((-(n : ℤ) - 1 : ℤ) : ℂ) - 1 = ((n + 1 : ℕ) : ℂ)
    push_cast
    ring

/-- **The monomials in the hatted generators have a weight.** -/
theorem Stress.om_hatState (hS : D.Stress S) (j : Idx₂ N) :
    mode (W.Y (D.om S)) 1 (D.hatState j.1 j.2) = (hatValue wtSp j.1 j.2 : ℂ) • D.hatState j.1 j.2 :=
  D.eigen_hatState hS.shift_om_op ((W.creation _).2 1 (by norm_num)) j.1 j.2

theorem Stress.om_mem_hatSpan (hS : D.Stress S) {v : M} (hv : v ∈ D.hatSpan) :
    mode (W.Y (D.om S)) 1 v ∈ D.hatSpan := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [show mode (W.Y (D.om S)) 1 ((fun j : Idx₂ N => D.hatState j.1 j.2) j) =
      _ from hS.om_hatState j]
    exact Submodule.smul_mem _ _ (D.hatState_mem _ _)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

theorem hatSpan_expansion (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) :
    (∑ j ∈ ((D.hatBasis hF).repr ⟨v, hv⟩).support,
      (D.hatBasis hF).repr ⟨v, hv⟩ j • D.hatState j.1 j.2) = v := by
  have h' := congrArg Subtype.val ((D.hatBasis hF).linearCombination_repr ⟨v, hv⟩)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h'
  simpa only [Submodule.coe_smul, D.hatBasis_apply] using h'

/-- The monomials that occur in a vector killed by an operator with the monomials as eigenvectors
have the eigenvalue zero. -/
theorem value_eq_zero (hF : D.Free) {A : End ℂ M} {a : Idx₂ N → ℂ}
    (hA : ∀ j : Idx₂ N, A (D.hatState j.1 j.2) = a j • D.hatState j.1 j.2) {v : M}
      (hv : v ∈ D.hatSpan)
    (h0 : A v = 0) (j : Idx₂ N) (hj : j ∈ ((D.hatBasis hF).repr ⟨v, hv⟩).support) : a j = 0 := by
  have h1 := congrArg A (hatSpan_expansion hF hv)
  rw [h0, map_sum] at h1
  simp only [map_smul, hA, smul_smul] at h1
  have h2 := linearIndependent_iff'.mp (D.hat_li hF) _ _ h1 j hj
  exact (mul_eq_zero.mp h2).resolve_left (Finsupp.mem_support_iff.mp hj)

/-- **A vector of the span of the hatted monomials of ghost number zero and weight zero** is a
multiple of the vacuum. -/
theorem Stress.eq_smul_vacuum (hS : D.Stress S) (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan)
    (hg : D.Gh v = 0) (hw : mode (W.Y (D.om S)) 1 v = 0) : ∃ c : ℂ, v = c • W.vacuum := by
  have hone : ∀ j ∈ ((D.hatBasis hF).repr ⟨v, hv⟩).support, D.hatState j.1 j.2 = W.vacuum := by
    rintro ⟨κ₂, ω⟩ hj
    have h1 := value_eq_zero hF (fun j => D.eigen_hatState D.shift_Gh_op D.Gh_vacuum j.1
      j.2) hv hg _ hj
    have h2 := value_eq_zero hF hS.om_hatState hv hw _ hj
    have h1' : hatValue ghSp κ₂ ω = 0 := by exact_mod_cast h1
    have h2' : hatValue wtSp κ₂ ω = 0 := by exact_mod_cast h2
    rw [hatValue, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff] at h1' h2'
    have hκ : κ₂ = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro l hl
      have h3 := h1'.1 l hl
      have h4 := h2'.1 l hl
      simp only [ghSp, wtSp, mul_zero, mul_one, zero_add] at h3 h4
      refine Finsupp.mem_support_iff.mp hl (Prod.ext ?_ (Fin.ext h3))
      rcases Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp h4).1 with h5 | h5
      · exact h5
      · omega
    have hω : ω = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro ν hν
      have h4 := h2'.2 ν hν
      simp only [wtSp] at h4
      rcases Nat.mul_eq_zero.mp h4 with h5 | h5
      · exact Finsupp.mem_support_iff.mp hν h5
      · omega
    subst hκ hω
    rw [hatState, sprod_zero, sprod_zero]
    rfl
  refine ⟨∑ j ∈ ((D.hatBasis hF).repr ⟨v, hv⟩).support, (D.hatBasis hF).repr ⟨v, hv⟩ j, ?_⟩
  rw [Finset.sum_smul]
  conv_lhs => rw [← hatSpan_expansion hF hv]
  exact Finset.sum_congr rfl fun j hj => by rw [hone j hj]

/-! ## §6  The energy of a closed vector -/

/-- The mode of index one of the Sugawara vector on a vector killed by the positive modes of the
diagonal hatted currents. -/
theorem sugC_one {v : M} (hv : ∀ (t : Fin N) (m : ℕ), mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) v = 0) :
    mode (W.Y D.sugC) 1 v = (2 * (ℓ + N))⁻¹ •
      (∑ t, mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.Jhat t t)) 0 v) +
        ∑ t, bg N t • mode (W.Y (D.Jhat t t)) 0 v) := by
  have h1 : ∀ t, mode (W.Y (mode (W.Y (D.Jhat t t)) (-1) (D.Jhat t t))) 1 v =
      mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.Jhat t t)) 0 v) := by
    intro t
    rw [NPCalc.nprod_apply D.H (D.Jhat_even t t) (D.Jhat_even t t) 1 v 0 1
      (fun j _ => by rw [show (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ) by push_cast; ring]; exact hv t j)
      (fun j hj => by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        exact hv t m), Finset.sum_range_zero, Finset.sum_range_one, zero_add,
          koszul_zero_left, one_smul]
    norm_num
  have h2 : ∀ t, mode (W.Y (D.H.T (D.Jhat t t))) 1 v = -mode (W.Y (D.Jhat t t)) 0 v := by
    intro t
    rw [mode_Y_T D.H, sub_self, neg_smul, one_smul]
  rw [sugC, map_smul, mode_smul, LinearMap.smul_apply, map_sub, mode_sub, LinearMap.sub_apply,
    mode_Y_sum, mode_Y_sum]
  simp only [map_smul, mode_smul, LinearMap.smul_apply, h1, h2, smul_neg, Finset.sum_neg_distrib,
    sub_neg_eq_add]

/-- A vector of ghost number zero of the span killed by all the nonnegative modes of the diagonal
hatted currents is a multiple of the vacuum. -/
theorem Stress.eq_smul_vacuum_of_killed (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0) {v : M}
    (hv : v ∈ D.hatSpan) (hg : D.Gh v = 0) (hk : ∀ (t : Fin N) (m : ℕ),
      mode (W.Y (D.Jhat t t)) m v = 0) :
    ∃ c : ℂ, v = c • W.vacuum := by
  refine hS.eq_smul_vacuum hF hv hg ?_
  have hd : D.Dρ v = 0 := by
    rw [D.Dρ_eq, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun t _ => by
      have h := hk t 0
      rw [Nat.cast_zero] at h
      rw [LinearMap.smul_apply, h, smul_zero]
  -- the difference of the two vectors commutes with the diagonal hatted currents
  have h1 : (mode (W.Y (D.om S)) 1 - mode (W.Y D.sugC) 1) v = 0 := by
    refine eq_zero_of_depth_zero hF (A := mode (W.Y (D.om S)) 1 - mode (W.Y D.sugC) 1)
      (fun t n x => ?_) ?_ hv hd
    · have h2 := comm_apply D.H (D.Jhat_even t t) (Submodule.sub_mem _ hS.om_even sugC_even)
        0 (fun j _ => by rw [map_sub, hS.Jhat_om, Jhat_sugC hF hκ, sub_self]) n 1 x
      rw [Finset.sum_range_zero, add_zero, koszul_zero_left, one_smul, map_sub, mode_sub] at h2
      exact h2.symm
    · rw [LinearMap.sub_apply, (W.creation _).2 1 (by norm_num),
      (W.creation _).2 1 (by norm_num), sub_self]
  rw [LinearMap.sub_apply, sub_eq_zero] at h1
  rw [h1, sugC_one fun t m => hk t (m + 1)]
  have h0 : ∀ t, mode (W.Y (D.Jhat t t)) 0 v = 0 := fun t => by
    have h := hk t 0
    rwa [Nat.cast_zero] at h
  simp only [h0, map_zero, smul_zero, Finset.sum_const_zero, add_zero]

/-- **The conformal vector is the Sugawara vector of the diagonal hatted currents**, up to a
multiple of the vacuum and an exact vector. -/
theorem Stress.om_eq (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0) :
    ∃ (c : ℂ) (y : M), D.om S = D.sugC + c • W.vacuum + D.Q 0 y := by
  have hQ : ∀ y, D.Qt 0 (fun _ => 0) y = D.Q 0 y := fun y => by rw [D.Qt_zero_char]
  obtain ⟨w, hw, hg, -, y, -, h⟩ := D.exists_hat_rep 0 (fun _ => 0) hF (z := D.om S - D.sugC)
    (by rw [hQ, map_sub, hS.Q_om, Q_sugC, sub_self]) (by rw [map_sub, hS.Gh_om, Gh_sugC, sub_self])
  rw [hQ] at h
  obtain ⟨c, hc⟩ := hS.eq_smul_vacuum_of_killed hF hκ hw hg fun t m => by
    refine D.hat_exact_eq_zero 0 (fun _ => 0) hF (D.mode_mem_hatSpan hF
      (D.Jhat_mem_hatSpan hF le_rfl) hw _)
      (by rw [(D.shift_Gh_Jhat t t m).apply_eigen (μ := 0) (by rw [hg, zero_smul]),
        add_zero, zero_smul])
      (y := -mode (W.Y (D.Jhat t t)) m y) ?_
    have h2 := congrArg (fun z => mode (W.Y (D.Jhat t t)) m z) h
    simp only [map_sub, hS.Jhat_om, Jhat_sugC hF hκ, sub_self, zero_sub] at h2
    rw [map_neg, hQ, D.Q_zero_comm_diag, ← h2, neg_neg]
  exact ⟨c, y, by rw [← hc, ← h]; abel⟩

/-- **The weight of a closed vector** of ghost number zero is given by the Sugawara vector of the
diagonal hatted currents. -/
theorem Stress.om_eq_sugC (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0) {v : M}
    (hv : v ∈ D.hatSpan)
    (hg : D.Gh v = 0) (hQ : D.Q 0 v = 0) : mode (W.Y (D.om S)) 1 v = mode (W.Y D.sugC) 1 v := by
  obtain ⟨c, y, h⟩ := hS.om_eq hF hκ
  have h1 : mode (W.Y (D.Q 0 y)) 1 v = D.Q 0 (mode (W.Y y) 1 v) := by
    obtain ⟨a₀, h₀, a₁, h₁, rfl⟩ := W.toParityGrading.exists_parity_decomp y
    have e₀ := D.Q_mode_even 0 h₀ v 1
    have e₁ := D.Q_mode_odd 0 h₁ v 1
    rw [hQ, map_zero, add_zero] at e₀
    rw [hQ, map_zero, sub_zero] at e₁
    rw [map_add, map_add, mode_add, LinearMap.add_apply, ← e₀, ← e₁, map_add, mode_add,
      LinearMap.add_apply, map_add]
  have h2 : mode (W.Y (D.om S)) 1 v - mode (W.Y D.sugC) 1 v = D.Q 0 (mode (W.Y y) 1 v) := by
    rw [h, map_add, map_add, mode_add, mode_add, LinearMap.add_apply,
      LinearMap.add_apply, h1, map_smul,
      mode_smul, LinearMap.smul_apply, vacuum_mode, ite_eq_right (by norm_num), smul_zero]
    abel
  have hgs : ∀ u : M, D.Gh u = 0 → u ∈ W.parity 0 → D.Gh (mode (W.Y u) 1 v) = 0 := fun u hu hp => by
    rw [(D.shift_Gh hp (by rw [hu, zero_smul]) 1).apply_eigen (μ := 0) (δ := 0)
      (by rw [hg, zero_smul]),
      add_zero, zero_smul]
  refine sub_eq_zero.mp (D.hat_exact_eq_zero 0 (fun _ => 0) hF
    (Submodule.sub_mem _ (hS.om_mem_hatSpan hv) (D.mode_mem_hatSpan hF (sugC_mem_hatSpan hF) hv _))
    (by rw [map_sub, hgs _ hS.Gh_om hS.om_even, hgs _ Gh_sugC sugC_even, sub_self])
    (y := mode (W.Y y) 1 v) (by rw [h2, D.Qt_zero_char]))

/-! ## §7  The weights for the diagonal hatted currents -/

variable (D) in
/-- The vectors on which the zero modes of the diagonal hatted currents are the integers `λ_t`. -/
def wtSpace (lam : Fin N → ℤ) : Submodule ℂ M where
  carrier := {v | ∀ t, mode (W.Y (D.Jhat t t)) 0 v = (lam t : ℂ) • v}
  zero_mem' t := by rw [map_zero, smul_zero]
  add_mem' hu hv t := by rw [map_add, hu t, hv t, smul_add]
  smul_mem' c _ hu t := by rw [map_smul, hu t, smul_comm]

theorem mem_wtSpace {lam : Fin N → ℤ} {v : M} :
    v ∈ D.wtSpace lam ↔ ∀ t, mode (W.Y (D.Jhat t t)) 0 v = (lam t : ℂ) • v := Iff.rfl

/-- The weight of the matrix unit `E_rs`. -/
def rootWt (r s t : Fin N) : ℤ := (if t = r then 1 else 0) - if t = s then 1 else 0

theorem shift_wt_Jhat {r s : Fin N} (hsr : s ≤ r) (t : Fin N) (n : ℤ) :
    Shift (mode (W.Y (D.Jhat t t)) 0) (mode (W.Y (D.Jhat r s)) n) (rootWt r s t : ℂ) := by
  intro x
  have h := D.comm_Jhat_Jhat (le_refl t) hsr 0 n x
  rw [h, zero_add]
  have h0 : (if n = 0 then ((0 : ℤ) : ℂ) * ((ℓ + N) * kd N t t r s) else 0) = 0 := by
    split_ifs <;> simp
  have h1 : ((if t = r then D.Jhat t s else 0) - (if s = t then D.Jhat r t else 0)) =
      (rootWt r s t : ℂ) • D.Jhat r s := by
    rw [rootWt]
    by_cases h1 : t = r <;> by_cases h2 : t = s
    · subst h1 h2
      simp
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm h2), ite_eq_left rfl, ite_eq_right h2]
      simp
    · subst h2
      rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl]
      simp
    · rw [ite_eq_right h1, ite_eq_right (Ne.symm h2), ite_eq_right h1, ite_eq_right h2]
      simp
  rw [h0, zero_smul, add_zero, h1, map_smul, mode_smul, LinearMap.smul_apply]

theorem shift_wt_c (a b : Fin N) (t : Fin N) (n : ℤ) :
    Shift (mode (W.Y (D.Jhat t t)) 0) (mode (W.Y (D.c a b)) n) (rootWt b a t : ℂ) := by
  intro x
  have h := D.comm_Jhat_c t t a b 0 n x
  rw [h, zero_add]
  by_cases hab : a < b
  · have h1 : ((if t = b then D.c a t else 0) - (if t = a then D.c t b else 0)) =
        (rootWt b a t : ℂ) • D.c a b := by
      rw [rootWt]
      by_cases h1 : t = b <;> by_cases h2 : t = a
      · subst h1 h2
        exact absurd hab (lt_irrefl _)
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_left rfl, ite_eq_right h2]
        simp
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl]
        simp
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
        simp
    rw [ite_eq_left hab, h1, map_smul, mode_smul, LinearMap.smul_apply]
  · rw [ite_eq_right hab, D.c_of_not_lt hab, map_zero, mode_zero]
    simp only [LinearMap.zero_apply, smul_zero]

/-- An operator with a weight maps the weight spaces to the weight spaces. -/
theorem apply_mem_wtSpace {A : End ℂ M} {δ lam : Fin N → ℤ}
    (hA : ∀ t, Shift (mode (W.Y (D.Jhat t t)) 0) A (δ t : ℂ)) {v : M} (hv : v ∈ D.wtSpace lam) :
    A v ∈ D.wtSpace (lam + δ) := fun t => by
  rw [(hA t).apply_eigen (hv t), Pi.add_apply]
  push_cast
  rfl

theorem vacuum_mem_wtSpace : W.vacuum ∈ D.wtSpace 0 := fun t => by
  rw [(W.creation _).2 0 le_rfl, Pi.zero_apply, Int.cast_zero, zero_smul]

/-- **The span of the hatted monomials is the sum of its weight spaces.** -/
theorem hatSpan_le_wtSpace (hF : D.Free) :
    D.hatSpan ≤ ⨆ lam : Fin N → ℤ, D.hatSpan ⊓ D.wtSpace lam := by
  set T := ⨆ lam : Fin N → ℤ, D.hatSpan ⊓ D.wtSpace lam with hT
  have key : ∀ {A : End ℂ M} (δ : Fin N → ℤ), (∀ v ∈ D.hatSpan, A v ∈ D.hatSpan) →
      (∀ t, Shift (mode (W.Y (D.Jhat t t)) 0) A (δ t : ℂ)) → ∀ y ∈ T, A y ∈ T := by
    intro A δ hA hS y hy
    induction hy using Submodule.iSup_induction' with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | mem lam x hx =>
      exact Submodule.mem_iSup_of_mem (lam + δ) ⟨hA x hx.1, apply_mem_wtSpace hS hx.2⟩
  have hhd : ∀ (p m' : ℕ) (n : ℤ), ∀ y ∈ T, mode (W.Y (hd D.Jhat p m')) n y ∈ T := by
    intro p m' n y hy
    rw [hd, mode_Y_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mode_Y_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    split_ifs with h
    · have hsr : s ≤ r := by
        rw [Fin.le_def]
        omega
      exact key (rootWt r s) (fun v hv => D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF hsr) hv _)
        (fun t => shift_wt_Jhat hsr t n) y hy
    · rw [map_zero, mode_zero]
      exact Submodule.zero_mem _
  have hc : ∀ (a b : Fin N) (n : ℤ), ∀ y ∈ T, mode (W.Y (D.c a b)) n y ∈ T := fun a b n =>
    key (rootWt b a) (fun v hv => D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF a b) hv _)
      (fun t => shift_wt_c a b t n)
  have hop : ∀ x, ∀ y ∈ T, op W D.gen₂ x y ∈ T := by
    rintro ⟨u, n⟩ y hy
    cases u with
    | e γ =>
      change mode (W.Y 0) _ y ∈ T
      rw [map_zero, mode_zero]
      exact Submodule.zero_mem _
    | b γ =>
      change mode (W.Y 0) _ y ∈ T
      rw [map_zero, mode_zero]
      exact Submodule.zero_mem _
    | x γ => exact hhd _ _ _ y hy
    | c γ => exact hc _ _ _ y hy
    | p d => exact hhd _ _ _ y hy
  have hvac : W.vacuum ∈ T := Submodule.mem_iSup_of_mem 0 ⟨by
    have h := D.hatState_mem 0 0
    rwa [hatState, sprod_zero, sprod_zero] at h, vacuum_mem_wtSpace⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  refine sprod_mem (fun l t y hy => ?_) _ (sprod_mem (fun l t y hy => ?_) _ hvac)
  · exact pow_mem_of_stable (hop _) _ (pow_mem_of_stable (hop _) _ hy)
  · exact pow_mem_of_stable (hop _) _ hy

/-! ## §8  Closed vectors at an irrational level -/

variable (N) in
/-- The background charge as an integer. -/
def bgZ (t : Fin N) : ℤ :=
  (∑ k : Fin N, if t < k then (1 : ℤ) else 0) - ∑ i : Fin N, if i < t then (1 : ℤ) else 0

theorem bgZ_cast (t : Fin N) : ((bgZ N t : ℤ) : ℂ) = bg N t := by
  rw [bgZ, bg]
  push_cast
  rfl

variable (D) in
/-- Twice the level times the energy of the Sugawara vector on the vectors killed by the positive
modes. -/
def quadA : End ℂ M :=
  ∑ t, mode (W.Y (D.Jhat t t)) 0 * mode (W.Y (D.Jhat t t)) 0 + ∑ t,
    bg N t • mode (W.Y (D.Jhat t t)) 0

theorem quadA_wtSpace {lam : Fin N → ℤ} {v : M} (hv : v ∈ D.wtSpace lam) :
    D.quadA v = ((∑ t, lam t * lam t + ∑ t, bgZ N t * lam t : ℤ) : ℂ) • v := by
  rw [quadA, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  have h1 : ∀ t, (mode (W.Y (D.Jhat t t)) 0 * mode (W.Y (D.Jhat t t)) 0) v =
      ((lam t : ℂ) * lam t) • v := fun t => by
    rw [Module.End.mul_apply, hv t, map_smul, hv t, smul_smul]
  have h2 : ∀ t, (bg N t • mode (W.Y (D.Jhat t t)) 0) v = (bg N t * lam t) • v := fun t => by
    rw [LinearMap.smul_apply, hv t, smul_smul]
  simp only [h1, h2]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]
  push_cast
  simp only [bgZ_cast]

/-- An eigenvalue of an operator that is diagonalizable with integral eigenvalues is an integer. -/
theorem _root_.VOA.DSSln.integral_eigenvalue {A : End ℂ M} {v : M}
    (hv : v ∈ ⨆ a : ℤ, End.eigenspace A (a : ℂ)) (h0 : v ≠ 0) {c : ℂ} (hc : A v = c • v) :
    ∃ a : ℤ, c = a := by
  by_contra hne
  push Not at hne
  refine h0 (Submodule.disjoint_def.mp ((End.eigenspaces_iSupIndep A) c) v
    (End.mem_eigenspace_iff.mpr hc) ?_)
  refine (iSup_le fun a => ?_ : (⨆ a : ℤ, End.eigenspace A (a : ℂ)) ≤ _) hv
  exact le_iSup₂_of_le (a : ℂ) (fun h => hne a h.symm) le_rfl

/-- The weights of the vectors of the span of the hatted monomials are natural numbers. -/
theorem Stress.eq_zero_of_weight (hS : D.Stress S) (hF : D.Free) {v : M}
    (hv : v ∈ D.hatSpan) {e : ℂ}
    (he : ∀ m : ℕ, e ≠ m) (h : mode (W.Y (D.om S)) 1 v = e • v) : v = 0 := by
  have h1 := value_eq_zero hF (A := mode (W.Y (D.om S)) 1 - e • 1)
    (a := fun j => (hatValue wtSp j.1 j.2 : ℂ) - e) (fun j => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        hS.om_hatState, sub_smul]) hv
    (by rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, h, sub_self])
  rw [← hatSpan_expansion hF hv]
  refine Finset.sum_eq_zero fun j hj => ?_
  exact absurd (sub_eq_zero.mp (h1 j hj)).symm (he _)

theorem Dρ_eq_sum (v : M) : D.Dρ v = ∑ t : Fin N, (t.val : ℂ) • mode (W.Y (D.Jhat t t)) 0 v := by
  rw [D.Dρ_eq, LinearMap.sum_apply]
  rfl

/-- The operator `Dρ` commutes with the modes of the diagonal hatted currents. -/
theorem Dρ_comm_diag (t : Fin N) (n : ℤ) (v : M) :
    D.Dρ (mode (W.Y (D.Jhat t t)) n v) = mode (W.Y (D.Jhat t t)) n (D.Dρ v) := by
  rw [Dρ_eq_sum, Dρ_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [comm_diag, map_smul]
  have h0 : (if (0 : ℤ) + n = 0 then ((0 : ℤ) : ℂ) * ((ℓ + N) * kd N s s t t) else 0) = 0 := by
    split_ifs <;> simp
  rw [h0, zero_smul, add_zero]

/-- **A closed vector of a weight, at an irrational level, has depth zero.** -/
theorem Stress.depth_zero_of_weight (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0)
    (hirr : ∀ q : ℚ, ℓ ≠ q) : ∀ (h : ℕ) {v : M}, v ∈ D.hatSpan → D.Gh v = 0 → D.Q 0 v = 0 →
      mode (W.Y (D.om S)) 1 v = (h : ℂ) • v → D.Dρ v = 0 := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro v hv hg hQ hw
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      obtain ⟨c, rfl⟩ := hS.eq_smul_vacuum hF hv hg (by rw [hw, Nat.cast_zero, zero_smul])
      rw [map_smul, D.Dρ_vacuum, smul_zero]
    · -- the positive modes of the diagonal hatted currents kill `Dρ v`
      have hk : ∀ (t : Fin N) (m : ℕ), mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) (D.Dρ v) = 0 := by
        intro t m
        rw [← Dρ_comm_diag]
        have hv' := D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF (le_refl t)) hv ((m + 1 : ℕ) : ℤ)
        have hg' : D.Gh (mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) v) = 0 := by
          rw [(D.shift_Gh_Jhat t t _).apply_eigen (μ := 0) (by rw [hg, zero_smul]),
            add_zero, zero_smul]
        have hQ' : D.Q 0 (mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) v) = 0 := by
          rw [D.Q_zero_comm_diag, hQ, map_zero]
        have hw' : mode (W.Y (D.om S)) 1 (mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) v) =
            ((h : ℂ) - (m + 1)) • mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) v := by
          rw [((hS.conf_Jhat t t).shift hS.om_even _).apply_eigen hw]
          congr 1
          push_cast
          ring
        by_cases hm : m + 1 ≤ h
        · refine ih (h - (m + 1)) (by omega) hv' hg' hQ' ?_
          rw [hw', Nat.cast_sub hm]
          push_cast
          rfl
        · rw [hS.eq_zero_of_weight hF hv' (fun j hj => hm ?_) hw', map_zero]
          have h1 : (h : ℂ) = ((j + (m + 1) : ℕ) : ℂ) := by
            push_cast
            linear_combination hj
          have h2 : h = j + (m + 1) := by exact_mod_cast h1
          omega
      by_contra hne
      have hu := D.Dρ_mem_hatSpan hv
      have hgu : D.Gh (D.Dρ v) = 0 := by
        rw [Dρ_eq_sum, map_sum]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [map_smul, (D.shift_Gh_Jhat t t 0).apply_eigen (μ := 0)
          (by rw [hg, zero_smul]), add_zero,
          zero_smul, smul_zero]
      have hQu : D.Q 0 (D.Dρ v) = 0 := by
        have h1 := D.shift_Q_zero v
        rw [hQ, map_zero, zero_smul, add_zero] at h1
        exact h1.symm
      have hwu : mode (W.Y (D.om S)) 1 (D.Dρ v) = (h : ℂ) • D.Dρ v := by
        rw [Dρ_eq_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul, ((hS.conf_Jhat t t).shift hS.om_even 0).apply_eigen hw,
          Int.cast_zero, sub_zero,
          sub_self, add_zero, smul_comm]
      have h1 := hS.om_eq_sugC hF hκ hu hgu hQu
      rw [hwu, sugC_one hk] at h1
      have h2 : D.quadA (D.Dρ v) = (2 * (ℓ + N) * h) • D.Dρ v := by
        have h3 : D.quadA (D.Dρ v) = ∑ t, mode (W.Y (D.Jhat t t)) 0
          (mode (W.Y (D.Jhat t t)) 0 (D.Dρ v)) +
            ∑ t, bg N t • mode (W.Y (D.Jhat t t)) 0 (D.Dρ v) := by
          rw [quadA, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
          rfl
        rw [h3, mul_smul, h1, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hκ), one_smul]
      have h4 : D.Dρ v ∈ ⨆ a : ℤ, End.eigenspace D.quadA (a : ℂ) :=
        (iSup_le fun lam => le_iSup_of_le (∑ t, lam t * lam t + ∑ t, bgZ N t * lam t) fun x hx =>
          End.mem_eigenspace_iff.mpr (quadA_wtSpace hx.2) :
            (⨆ lam : Fin N → ℤ, D.hatSpan ⊓ D.wtSpace lam) ≤ _) (hatSpan_le_wtSpace hF hu)
      obtain ⟨a, ha⟩ := integral_eigenvalue h4 hne h2
      have hh : (h : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      refine hirr (a / (2 * h) - N) ?_
      push_cast
      field_simp
      linear_combination ha

/-- **At an irrational level the closed vectors of ghost number zero for the zero character have
depth zero**, in the span of the hatted monomials. -/
theorem Stress.depth_zero_of_closed (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0)
    (hirr : ∀ q : ℚ, ℓ ≠ q) {v : M} (hv : v ∈ D.hatSpan) (hg : D.Gh v = 0) (hQ : D.Q 0 v = 0) :
    D.Dρ v = 0 := by
  -- the closed vectors are the sum of their pieces of a weight
  let K : Submodule ℂ M := D.hatSpan ⊓ (LinearMap.ker D.Gh ⊓ LinearMap.ker (D.Q 0))
  have hK : ∀ x ∈ K, mode (W.Y (D.om S)) 1 x ∈ K := by
    rintro x ⟨h1, h2, h3⟩
    have h2' : D.Gh x = 0 := h2
    have h3' : D.Q 0 x = 0 := h3
    refine ⟨hS.om_mem_hatSpan h1, LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · rw [(D.shift_Gh hS.om_even (δ := 0) (by rw [hS.Gh_om, zero_smul])
        1).apply_eigen (μ := 0) (by rw [h2', zero_smul]), add_zero, zero_smul]
    · rw [hS.Q_om_mode, h3', map_zero]
  have hwt : D.hatSpan ≤ ⨆ h : ℕ, End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem (hatValue wtSp j.1 j.2)
      (End.mem_eigenspace_iff.mpr (hS.om_hatState j))
  obtain ⟨s, g, hg', rfl⟩ := GradedCount.exists_sum (hwt hv)
  have h1 := GradedCount.mem_of_sum_mem (E := mode (W.Y (D.om S)) 1) (c := fun h : ℕ => (h : ℂ))
    Nat.cast_injective hK s g (fun h _ => End.mem_eigenspace_iff.mp (hg' h)) ⟨hv, hg, hQ⟩
  rw [map_sum]
  exact Finset.sum_eq_zero fun h hh => hS.depth_zero_of_weight hF hκ hirr h
    (h1 h hh).1 (h1 h hh).2.1
    (h1 h hh).2.2 (End.mem_eigenspace_iff.mp (hg' h))

end Data

end

end VOA.DSSln
