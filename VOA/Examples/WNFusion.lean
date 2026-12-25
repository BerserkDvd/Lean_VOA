/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.FockIntertwiner
import VOA.Examples.WNHighestWeight

/-!
# Fusion of the Fock modules of `W_N` with a fundamental module

Let `N = n + 2` and let `κ = α + 1 ≠ 0` be the level of the bosons.

**Intertwining operators.**  The modes of `W_N` on a Fock module do not see a common shift of the
momentum.  So for all momenta `p`, `q`, `r` with `r = p + q` up to a shift, the vectors of the Fock
module `F_q` act by fields from `F_p` to `F_r` (`Miura.wInt`).  The operator uses the momentum `q`
without its mean; then the modes `b₍ₖ₎a` of polynomials `b`, `a` without the sum of the bosons do
not contain it either (`Miura.wInt_centred`).

**The selection rule.**  Let `ω_r = (1, …, 1, 0, …, 0)` with `r` entries `1`, and let `T` be a
submodule of the Fock module of momentum `−ω_r` that contains the vector `1`.  For every set `S` of
`r` indices and every momentum `p` there is a three-point function on `T` with the highest weight
`χ_p` at zero and `χ_{p − e_S}` at infinity, where `e_S` is the indicator of `S`
(`Miura.exists_solution`).  It is the constant term of `b(1)1`, `b(1) = ∑_k b₍ₖ₎`, for the
intertwining operator from `F_{p̃}`, where `p̃` is the momentum for which the numbers `p̃_a − aα`
are the numbers `p_a − aα` permuted such that those with `a ∈ S` come first.

Suppose that `T` is spanned modulo the products `u₍₋ₖ₎b` by at most `C(N, r)` vectors, and that the
highest weights `χ_{p − e_S}` are different.  Then every three-point function with the highest
weight `χ_p` at zero is a linear combination of these.  So if `L₀` acts at infinity by a scalar on
such a function, not zero, then the scalar is one of the conformal weights `h(p − e_S)`
(`Miura.fusion_right`).  In the same way, if `L₀` acts at zero by a scalar on a three-point function
with the highest weight `χ_q` at infinity, not zero, then the scalar is one of the `h(q + e_S)`, if
the highest weights `χ_{q + e_S}` are different (`Miura.fusion_left`).

## Main declarations

* `Miura.cen`, **`Miura.wInt`**, `wInt_mem`, `wInt_one`, **`wInt_centred`**.
* `Miura.fund`, `Miura.ind`, `Miura.exists_solution`.
* **`Miura.fusion_right`**, **`Miura.fusion_left`**, `Miura.fusion_right_functional`,
  `Miura.fusion_left_functional`.
-/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

variable {n : ℕ} {α : ℂ} {hα : α + 1 ≠ 0}

/-! ## §1  The intertwining operators -/

/-- The momentum without its mean. -/
def cen (q : Fin (n + 2) → ℂ) (a : Fin (n + 2)) : ℂ := q a - (∑ b, q b) / ((n + 2 : ℕ) : ℂ)

theorem sum_cen (q : Fin (n + 2) → ℂ) : ∑ a, cen q a = 0 := by
  have hN : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [cen, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN, sub_self]

/-- **The intertwining operators between the Fock modules of `W_N`**, for momenta `r = p + q` up to
a common shift. -/
def wInt {p q r : Fin (n + 2) → ℂ} (h : ∃ c, ∀ a, r a = p a + q a + c) :
    WeakIntertwiner (wFock α hα n q) (wFock α hα n p) (wFock α hα n r) where
  act := fockIntAct α hα p (cen q)
  truncation := (fockInt α hα p (cen q)).truncation
  jacobi u b x ℓ m k := by
    obtain ⟨c, hc⟩ := h
    have hq : ∀ j, mode ((fock α hα (cen q)).YM (wPoly α hα n u)) j =
        mode ((wFock α hα n q).YM u) j := fun j =>
      (wFock_congr (p := cen q) (p' := q) (c := (∑ b, q b) / ((n + 2 : ℕ) : ℂ)) (fun a => by
        rw [cen, sub_add_cancel]) u j).symm
    have hr : ∀ j, mode ((fock α hα (p + cen q)).YM (wPoly α hα n u)) j =
        mode ((wFock α hα n r).YM u) j := fun j =>
      (wFock_congr (p := p + cen q) (p' := r) (c := c + (∑ b, q b) / ((n + 2 : ℕ) : ℂ)) (fun a => by
        rw [hc, Pi.add_apply, cen]
        ring) u j).symm
    have h1 := fockIntAct_jacobi α hα p (cen q) (wPoly α hα n u) b x ℓ m k
    simp only [hq, hr] at h1
    exact h1

variable {p q r : Fin (n + 2) → ℂ} (h : ∃ c, ∀ a, r a = p a + q a + c)

theorem wInt_act (b x : FockN (n + 2)) (k : ℤ) :
    (wInt (hα := hα) h).act b k x = (fockInt α hα p (cen q)).act b k x := rfl

/-- The degrees of the modes. -/
theorem wInt_mem {b x : FockN (n + 2)} {e d : ℤ} (hb : b ∈ gradingZN (n + 2) e)
    (hx : x ∈ gradingZN (n + 2) d) (k : ℤ) :
    (wInt (hα := hα) h).act b k x ∈ gradingZN (n + 2) (e + d - k - 1) :=
  fockInt_mem α hα p (cen q) hb hx k

/-- The operator of the vector `1`. -/
theorem wInt_one (k : ℤ) : (wInt (hα := hα) h).act 1 k = vop (cen q) (α + 1)⁻¹ k :=
  fockInt_one α hα p (cen q) k

/-- The nonnegative modes of the sum of the bosons on a polynomial that does not contain it. -/
theorem fockCur_sum_eq (p : Fin (n + 2) → ℂ) {x : FockN (n + 2)}
    (hx : ∀ l, sumDerivN (n + 2) l x = 0) (i : ℕ) :
    fockCur α p (fun _ => 1) i x = if i = 0 then (∑ a, p a) • x else 0 := by
  rw [fockCur_eq]
  have h1 : oscQ (α + 1) (fun _ => (1 : ℂ)) (i : ℤ) x = 0 := by
    simp only [oscQ, one_smul, LinearMap.sum_apply]
    rcases i with _ | i
    · exact Finset.sum_eq_zero fun a _ => by rw [Nat.cast_zero, oscN_zero, LinearMap.zero_apply]
    · rw [Nat.cast_succ]
      exact sum_oscN_eq_zero (α + 1) hx i
  simp only [h1, zero_add, one_mul, Nat.cast_eq_zero]

/-- **The modes of polynomials without the sum of the bosons** do not contain it. -/
theorem wInt_centred {b x : FockN (n + 2)} (hb : ∀ l, sumDerivN (n + 2) l b = 0)
    (hx : ∀ l, sumDerivN (n + 2) l x = 0) (k : ℤ) (l : ℕ) :
    sumDerivN (n + 2) l ((wInt (hα := hα) h).act b k x) = 0 := by
  obtain ⟨J, hJ⟩ := (fockInt α hα p (cen q)).comm (currentStateN (n + 2) fun _ => 1) b
    ((l + 1 : ℕ) : ℤ) k x
  have h1 := hJ J le_rfl
  rw [fock_currentStateN, fock_currentStateN, fockCur_sum_eq p hx,
    ite_eq_right (Nat.succ_ne_zero l),
    map_zero, sub_zero, Finset.sum_eq_zero fun i _ => ?_] at h1
  · -- the positive modes are the derivatives
    have h2 : fockCur α (p + cen q) (fun _ => 1) ((l + 1 : ℕ) : ℤ)
        ((wInt (hα := hα) h).act b k x) =
        (((l + 1 : ℕ) : ℂ) * (α + 1)) • sumDerivN (n + 2) l ((wInt (hα := hα) h).act b k x) := by
      rw [fockCur_eq, ite_eq_right (by omega), add_zero, sumDerivN_apply, Finset.smul_sum]
      simp only [oscQ, one_smul, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [oscN_apply_pos _ _ _ (by omega), smul_smul,
        show (((l + 1 : ℕ) : ℤ) - 1).toNat = l by omega]
      norm_cast
    rw [wInt_act] at h2 ⊢
    rw [h1] at h2
    exact (smul_eq_zero.mp h2.symm).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)) hα)
  · rw [fock_currentStateN, fockCur_sum_eq (cen q) hb, sum_cen]
    split_ifs
    · rw [zero_smul, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
    · rw [map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]

/-! ## §2  The relations for the vector `1` and for the constant term -/

section Relations

variable {ℬ Z : Type*} [AddCommGroup ℬ] [Module ℂ ℬ] [AddCommGroup Z] [Module ℂ Z]
  {P : WeakModule (wN α hα n) ℬ}

/-- **Three-point functions with the vector** `1` satisfy the relations for its highest weight. -/
theorem rel_one_right {B : WeakModule (wN α hα n) Z} (Φ : WeakIntertwiner P (wFock α hα n p) B)
    {π : Z →ₗ[ℂ] ℂ} (hfin : ∀ b, (Function.support fun k : ℤ => π (Φ.act b k 1)).Finite)
    (h1 : ∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, ∀ j : ℤ, j < s - 1 → ∀ (b : ℬ) (k : ℤ),
      π (mode (B.YM u) j (Φ.act b k 1)) = 0) (G : Set (WState α hα n)) :
    P.Rel G rightRule (hwChar α hα n p) (Φ.block π 1 hfin) :=
  fun s hs u hu _ k hk b => WeakIntertwiner.block_right hfin (h1 s hs u hu)
    (fun j hj b k => by rw [mode_one_of_le p hu hj, map_zero, map_zero]) hs
    (fun b k => by rw [hwChar_mode_one p hu, map_smul, map_smul, smul_eq_mul]) k hk b

/-- **Three-point functions with the constant term** satisfy the relations for its highest
weight. -/
theorem rel_ct_left {A : WeakModule (wN α hα n) Z} (Φ : WeakIntertwiner P A
    (wFock α hα n r)) {x : Z}
    (hfin : ∀ b, (Function.support fun k : ℤ => ct (n + 2) (Φ.act b k x)).Finite)
    (h2 : ∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, ∀ j : ℤ, s ≤ j → ∀ (b : ℬ) (k : ℤ),
      ct (n + 2) (Φ.act b k (mode (A.YM u) j x)) = 0) (G : Set (WState α hα n)) :
    P.Rel G leftRule (hwChar α hα n r) (Φ.block (ct (n + 2)) x hfin) :=
  fun s hs u hu _ k hk b => WeakIntertwiner.block_left hfin
    (fun _ hj _ _ => ct_mode_of_lt r hu hj _) (h2 s hs u hu) hs
    (fun _ _ => ct_mode_zero r hu _) k hk b

end Relations

/-- The highest weight of the conformal vector is the conformal weight. -/
theorem hwChar_conformal (p : Fin (n + 2) → ℂ) :
    hwChar α hα n p (wN α hα n).conformalVector = confWeight α p := by
  rw [hwChar_of_mem p (wN α hα n).conformal_mem]
  have h := conformal_mode_one α hα n p
  refine (congrArg (ct (n + 2)) (?_ : _ = confWeight α p • (1 : FockN (n + 2)))).trans ?_
  · rw [show (2 : ℤ) - 1 = 1 by norm_num]
    exact h
  · rw [map_smul, ct_one, smul_eq_mul, mul_one]

/-! ## §3  The three-point functions of a fundamental module -/

/-- The fundamental weight `ω_r = (1, …, 1, 0, …, 0)`. -/
def fund (r : ℕ) (a : Fin (n + 2)) : ℤ := if a.val < r then 1 else 0

/-- The indicator of a set of indices. -/
def ind (S : Finset (Fin (n + 2))) (a : Fin (n + 2)) : ℤ := if a ∈ S then 1 else 0

/-- A permutation that takes the first `r` indices to a given set. -/
theorem exists_perm {r : ℕ} (hr : r ≤ n + 2) {S : Finset (Fin (n + 2))} (hS : S.card = r) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), ∀ a, ind S (σ a) = fund r a := by
  classical
  let T : Finset (Fin (n + 2)) := Finset.univ.filter fun a => a.val < r
  have hT : T.card = S.card := by
    rw [hS, Fin.card_filter_val_lt]
    exact min_eq_right hr
  let e := Finset.equivOfCardEq hT
  refine ⟨Equiv.extendSubtype (p := (· ∈ T)) (q := (· ∈ S)) e, fun a => ?_⟩
  by_cases ha : a.val < r
  · rw [ind, fund, ite_eq_left ha]
    exact ite_eq_left (Equiv.extendSubtype_mem (p := (· ∈ T)) (q := (· ∈ S)) e a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
  · rw [ind, fund, ite_eq_right ha]
    exact ite_eq_right (Equiv.extendSubtype_not_mem (p := (· ∈ T)) (q := (· ∈ S)) e a
      fun h => ha (Finset.mem_filter.mp h).2)

section Solution

variable (T : Submodule' (wFock α hα n q))

theorem sol_fin (b : T.carrier) : (Function.support fun k : ℤ =>
    ct (n + 2) (((wInt (hα := hα) h).restrict T).act b k 1)).Finite :=
  WeakIntertwiner.finite_support (wInt (hα := hα) h) (ct (n + 2)) 1 (gradingZN_iSup_eq_top _)
    (fun e b hb => ⟨e - 1, fun k hk => ct_of_mem (d := e + 0 - k - 1) (by omega)
      (wInt_mem h hb one_mem_gradingZN k)⟩) b

/-- The constant term of `b(1)1`, for the vectors `b` of a submodule of a Fock module. -/
def sol : T.carrier →ₗ[ℂ] ℂ :=
  ((wInt (hα := hα) h).restrict T).block (ct (n + 2)) 1 (sol_fin h T)

theorem sol_one (h1T : (1 : FockN (n + 2)) ∈ T.carrier) : sol h T ⟨1, h1T⟩ = 1 := by
  refine (WeakIntertwiner.block_of_unique (sol_fin h T) (b := ⟨1, h1T⟩) (-1) fun k hk =>
    ct_of_mem (d := 0 + 0 - k - 1) (by omega)
      (wInt_mem h one_mem_gradingZN one_mem_gradingZN k)).trans ?_
  rw [WeakIntertwiner.restrict_act, wInt_one, vop_one,
    show -(-1 : ℤ) - 1 = 0 by norm_num, gamZ_zero,
    ct_one]

theorem sol_right (G : Set (WState α hα n)) :
    T.toWeakModule.Rel G rightRule (hwChar α hα n p) (sol h T) :=
  rel_one_right ((wInt (hα := hα) h).restrict T) (sol_fin h T)
    (fun _ _ _ hu _ hj _ _ => ct_mode_of_lt _ hu hj _) G

theorem sol_left (G : Set (WState α hα n)) :
    T.toWeakModule.Rel G leftRule (hwChar α hα n r) (sol h T) :=
  rel_ct_left ((wInt (hα := hα) h).restrict T) (sol_fin h T)
    (fun _ _ _ hu _ hj _ _ => by rw [mode_one_of_le _ hu hj, map_zero, map_zero]) G

end Solution

variable {m : ℕ} {T : Submodule' (wFock α hα n q)} (hq : ∃ c : ℂ, ∀ a, q a = c - fund m a)
  (h1T : (1 : FockN (n + 2)) ∈ T.carrier)

include hq h1T

/-- **A three-point function on a submodule of the Fock module of momentum** `−ω_r`, for every set
`S` of `r` indices: with the highest weight `χ_p` at zero and `χ_{p − e_S}` at infinity. -/
theorem exists_solution (hm : m ≤ n + 2) (p : Fin (n + 2) → ℂ) {S : Finset (Fin (n + 2))}
    (hS : S.card = m) : ∃ F : T.carrier →ₗ[ℂ] ℂ, F ≠ 0 ∧
      T.toWeakModule.Rel Set.univ rightRule (hwChar α hα n p) F ∧
      T.toWeakModule.Rel Set.univ leftRule (hwChar α hα n fun a => p a - ind S a) F := by
  obtain ⟨σ, hσ⟩ := exists_perm hm hS
  obtain ⟨c, hc⟩ := hq
  have h : ∃ c, ∀ a, dot α σ (fun a => p a - ind S a) a = dot α σ p a + q a + c :=
    ⟨-c, fun a => by
      rw [dot, dot, hσ, hc]
      ring⟩
  refine ⟨sol (hα := hα) h T, fun h0 => ?_, ?_, ?_⟩
  · have h2 := sol_one h T h1T
    rw [h0, LinearMap.zero_apply] at h2
    exact zero_ne_one h2
  · rw [← hwChar_dot σ p]
    exact sol_right h T _
  · rw [← hwChar_dot σ fun a => p a - ind S a]
    exact sol_left h T _

variable {J : Type*} [Finite J] {g : ℤ → Submodule ℂ T.carrier} {v : J → T.carrier}
  (hC : T.toWeakModule.C1Span Set.univ g v) (hcard : Nat.card J ≤ (n + 2).choose m)

include hC hcard

/-- **The selection rule at infinity.**  Let `T` be spanned modulo the products `u₍₋ₖ₎b` by at most
`C(N, r)` vectors.  Let `f ≠ 0` be a three-point function on `T` with the highest weight `χ_p` at
zero, on which `L₀` acts at infinity by a scalar.  This scalar is `h(p − e_S)` for a set `S` of `r`
indices, if the highest weights `χ_{p − e_S}` are different. -/
theorem fusion_right (hm : m ≤ n + 2)
    (hp : ∀ S S' : Finset (Fin (n + 2)), S.card = m → S'.card = m →
      (∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, hwChar α hα n (fun a => p a - ind S a) u =
        hwChar α hα n (fun a => p a - ind S' a) u) → S = S')
    {f : T.carrier →ₗ[ℂ] ℂ} (hf : T.toWeakModule.Rel Set.univ rightRule (hwChar α hα n p) f)
    (hf0 : f ≠ 0) {c : ℂ} (hc : ∀ b, f (T.toWeakModule.binMode (leftRule.1 2 1) 1
      (wN α hα n).conformalVector b) = leftRule.2 1 * c * f b) :
    ∃ S : Finset (Fin (n + 2)), S.card = m ∧ confWeight α (fun a => p a - ind S a) = c := by
  have h1 : ∀ S : {S : Finset (Fin (n + 2)) // S.card = m}, ∃ F : T.carrier →ₗ[ℂ] ℂ, F ≠ 0 ∧
      T.toWeakModule.Rel Set.univ rightRule (hwChar α hα n p) F ∧
      T.toWeakModule.Rel Set.univ leftRule (hwChar α hα n fun a => p a - ind S.1 a) F :=
    fun S => exists_solution hq h1T hm p S.2
  choose F hF0 hF1 hF2 using h1
  obtain ⟨S, hS⟩ := hC.selection hF1 hF0 (ρ' := leftRule) one_ne_zero
    (χ' := fun S => hwChar α hα n fun a => p a - ind S.1 a) hF2
    (fun S S' h => Subtype.ext (hp S.1 S'.1 S.2 S'.2 h))
    (by rwa [Nat.card_eq_fintype_card (α := {S : Finset (Fin (n + 2)) // S.card = m}),
      Fintype.card_finset_len, Fintype.card_fin]) hf hf0 (s := 2) (by norm_num)
    (wN α hα n).conformal_mem hc
  exact ⟨S.1, S.2, (hwChar_conformal _).symm.trans hS⟩

/-- **The selection rule at zero.**  Let `T` be spanned modulo the products `u₍₋ₖ₎b` by at most
`C(N, r)` vectors.  Let `f ≠ 0` be a three-point function on `T` with the highest weight `χ_p` at
infinity, on which `L₀` acts at zero by a scalar.  This scalar is `h(p + e_S)` for a set `S` of `r`
indices, if the highest weights `χ_{p + e_S}` are different. -/
theorem fusion_left (hm : m ≤ n + 2) (hp : ∀ S S' : Finset (Fin (n + 2)), S.card = m → S'.card = m →
      (∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, hwChar α hα n (fun a => p a + ind S a) u =
        hwChar α hα n (fun a => p a + ind S' a) u) → S = S')
    {f : T.carrier →ₗ[ℂ] ℂ} (hf : T.toWeakModule.Rel Set.univ leftRule (hwChar α hα n p) f)
    (hf0 : f ≠ 0) {c : ℂ} (hc : ∀ b, f (T.toWeakModule.binMode (rightRule.1 2 1) 1
      (wN α hα n).conformalVector b) = rightRule.2 1 * c * f b) :
    ∃ S : Finset (Fin (n + 2)), S.card = m ∧ confWeight α (fun a => p a + ind S a) = c := by
  have h1 : ∀ S : {S : Finset (Fin (n + 2)) // S.card = m}, ∃ F : T.carrier →ₗ[ℂ] ℂ, F ≠ 0 ∧
      T.toWeakModule.Rel Set.univ rightRule (hwChar α hα n fun a => p a + ind S.1 a) F ∧
      T.toWeakModule.Rel Set.univ leftRule (hwChar α hα n p) F := fun S => by
    obtain ⟨F, h2, h3, h4⟩ := exists_solution hq h1T hm (fun a => p a + ind S.1 a) S.2
    simp only [add_sub_cancel_right] at h4
    exact ⟨F, h2, h3, h4⟩
  choose F hF0 hF1 hF2 using h1
  obtain ⟨S, hS⟩ := hC.selection hF2 hF0 (ρ' := rightRule) (by simp [rightRule])
    (χ' := fun S => hwChar α hα n fun a => p a + ind S.1 a) hF1
    (fun S S' h => Subtype.ext (hp S.1 S'.1 S.2 S'.2 h))
    (by rwa [Nat.card_eq_fintype_card (α := {S : Finset (Fin (n + 2)) // S.card = m}),
      Fintype.card_finset_len, Fintype.card_fin]) hf hf0 (s := 2) (by norm_num)
    (wN α hα n).conformal_mem hc
  exact ⟨S.1, S.2, (hwChar_conformal _).symm.trans hS⟩

/-! ## §4  The selection rules for functionals -/

/-- **The selection rule for a functional on products with the vector** `1`, for a module `T` as in
`fusion_right`.  Let `π` be a functional that vanishes on the vectors obtained from the `b₍ₖ₎1` by
raising modes, and on which `L₀` acts by the scalar `c`. If it does not vanish on all `b₍ₖ₎1`, then
`c = h(p − e_S)` for a set `S` of `r` indices. -/
theorem fusion_right_functional (hm : m ≤ n + 2)
    (hp : ∀ S S' : Finset (Fin (n + 2)), S.card = m → S'.card = m →
      (∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, hwChar α hα n (fun a => p a - ind S a) u =
        hwChar α hα n (fun a => p a - ind S' a) u) → S = S')
    (Φ : WeakIntertwiner (wFock α hα n q) (wFock α hα n p) (wFock α hα n r))
    {π : FockN (n + 2) →ₗ[ℂ] ℂ}
    (hfin : ∀ b : FockN (n + 2), (Function.support fun k : ℤ => π (Φ.act b k 1)).Finite)
    (hlow : ∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, ∀ j : ℤ, j < s - 1 →
      ∀ b ∈ T.carrier, ∀ k : ℤ, π (mode ((wFock α hα n r).YM u) j (Φ.act b k 1)) = 0) {c : ℂ}
    (hc : ∀ b ∈ T.carrier, ∀ k : ℤ,
      π (mode ((wFock α hα n r).YM (wN α hα n).conformalVector) 1 (Φ.act b k 1)) =
        c * π (Φ.act b k 1))
    {b₀ : FockN (n + 2)} (hb₀ : b₀ ∈ T.carrier) {k₀ : ℤ} (h0 : π (Φ.act b₀ k₀ 1) ≠ 0)
    (hk₀ : ∀ k ≠ k₀, π (Φ.act b₀ k 1) = 0) :
    ∃ S : Finset (Fin (n + 2)), S.card = m ∧ confWeight α (fun a => p a - ind S a) = c := by
  have hfin' : ∀ b : T.carrier, (Function.support fun k : ℤ =>
      π ((Φ.restrict T).act b k 1)).Finite := fun b => hfin b
  have hlow' : ∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, ∀ j : ℤ, j < s - 1 →
      ∀ (b : T.carrier) (k : ℤ),
        π (mode ((wFock α hα n r).YM u) j ((Φ.restrict T).act b k 1)) = 0 :=
    fun s hs u hu j hj b k => hlow s hs u hu j hj b b.2 k
  refine fusion_right hq h1T hC hcard hm hp (rel_one_right (Φ.restrict T) hfin' hlow' Set.univ)
    (fun h1 => h0 ?_) (WeakIntertwiner.block_left hfin' (s := 2)
      (hlow' 2 (by norm_num) _ (wN α hα n).conformal_mem)
      (fun j hj b k => by
        rw [mode_one_of_le _ (wN α hα n).conformal_mem hj, map_zero, map_zero]) (by norm_num)
      (fun b k => hc b b.2 k) 1 le_rfl)
  have h2 := LinearMap.congr_fun h1 ⟨b₀, hb₀⟩
  rw [LinearMap.zero_apply, WeakIntertwiner.block_of_unique hfin' k₀ hk₀] at h2
  exact h2

/-- **The selection rule for the constant term of products** `b₍ₖ₎x`, for a module `T` as in
`fusion_left`.  Let the constant term vanish
on the products with the vectors obtained from `x` by lowering modes, and let `L₀` act on `x` by the
scalar `c`.  If the constant term does not vanish on all `b₍ₖ₎x`, then `c = h(r + e_S)` for a set
`S` of indices. -/
theorem fusion_left_functional (hm : m ≤ n + 2)
    (hr : ∀ S S' : Finset (Fin (n + 2)), S.card = m → S'.card = m →
      (∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, hwChar α hα n (fun a => r a + ind S a) u =
        hwChar α hα n (fun a => r a + ind S' a) u) → S = S')
    (Φ : WeakIntertwiner (wFock α hα n q) (wFock α hα n p) (wFock α hα n r)) {x : FockN (n + 2)}
    (hfin : ∀ b : FockN (n + 2), (Function.support fun k : ℤ => ct (n + 2) (Φ.act b k x)).Finite)
    (hlow : ∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, ∀ j : ℤ, s ≤ j →
      ∀ b ∈ T.carrier, ∀ k : ℤ,
        ct (n + 2) (Φ.act b k (mode ((wFock α hα n p).YM u) j x)) = 0) {c : ℂ}
    (hc : ∀ b ∈ T.carrier, ∀ k : ℤ,
      ct (n + 2) (Φ.act b k (mode ((wFock α hα n p).YM (wN α hα n).conformalVector) 1 x)) =
        c * ct (n + 2) (Φ.act b k x))
    {b₀ : FockN (n + 2)} (hb₀ : b₀ ∈ T.carrier) {k₀ : ℤ} (h0 : ct (n + 2) (Φ.act b₀ k₀ x) ≠ 0)
    (hk₀ : ∀ k ≠ k₀, ct (n + 2) (Φ.act b₀ k x) = 0) :
    ∃ S : Finset (Fin (n + 2)), S.card = m ∧ confWeight α (fun a => r a + ind S a) = c := by
  have hfin' : ∀ b : T.carrier, (Function.support fun k : ℤ =>
      ct (n + 2) ((Φ.restrict T).act b k x)).Finite := fun b => hfin b
  have hlow' : ∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, ∀ j : ℤ, s ≤ j →
      ∀ (b : T.carrier) (k : ℤ),
        ct (n + 2) ((Φ.restrict T).act b k (mode ((wFock α hα n p).YM u) j x)) = 0 :=
    fun s hs u hu j hj b k => hlow s hs u hu j hj b b.2 k
  have h1 := rel_ct_left (Φ.restrict T) hfin' hlow' Set.univ
  have h4 : (Φ.restrict T).block (ct (n + 2)) x hfin' ⟨b₀, hb₀⟩ = ct (n + 2) (Φ.act b₀ k₀ x) :=
    WeakIntertwiner.block_of_unique hfin' (b := ⟨b₀, hb₀⟩) k₀ hk₀
  have h2 : (Φ.restrict T).block (ct (n + 2)) x hfin' ≠ 0 := fun h1 => h0 (by
    rw [← h4, h1, LinearMap.zero_apply])
  have h3 := WeakIntertwiner.block_right hfin' (s := 2) (c := c)
    (fun j hj b k => ct_mode_of_lt _ (wN α hα n).conformal_mem hj _)
    (hlow' 2 (by norm_num) _ (wN α hα n).conformal_mem) (by norm_num)
    (fun b k => hc b b.2 k) 1 le_rfl
  exact fusion_left hq h1T hC hcard hm hr h1 h2 h3

end

end VOA.Miura
