/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnHat

/-!
# Closed generators in the Drinfeld–Sokolov complex of `𝔰𝔩_N`

The column determinants of Arakawa and Molev: `Dseq i` is the determinant of the rows and
columns `i, …, N − 1` of the matrix with entries `σ + Ĵ_ii` on the diagonal, the hatted currents
`Ĵ_ji` below it and `−1` just above it, where `σ = (ℓ + N − 1) τ` and `τ v = ∂v + v τ`, as a
polynomial in `σ`; it is defined by the expansion along the first column.

The differential of each determinant is a combination of the smaller ones,
`Q D_i = −∑_m c^{i−1,m} D_{m+1}` (`Q_Dseq`), so the coefficients of the full determinant `D_0`
are closed (`Q_Dseq_zero`).  These are the generators `Wgen d = Dseq 0 (N − 2 − d)` of the
cohomology (`Examples.DSSlnLeading`, `Examples.DSSlnKoszul`).

The proof is by induction on `N − i`.  The states killed by the nonnegative modes of the ghosts
`c^ab` with `b ≤ j` (`Kill`) are preserved by the creation modes of the hatted currents of `𝔟₋`
with larger indices (`Kill.Jhat`), and on them the differential of a hatted current acts by a
simple formula (`QJhat_mode_lt`).

## Main declarations

* `DSSln.Data.Kill`, `Kill.Jhat`, `QJhat_mode_lt`.
* `DSSln.Data.sigMul`, `Dseq`, `Drow`, `step` — the determinants and the inductive step.
* `DSSln.Data.Q_Dseq`, `Q_Dseq_zero` — **the coefficients of the column determinant are
  closed.**
-/

namespace VOA.DSSln

open Sl2SemiInfinite NPCalc
open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

namespace Data

variable {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}

/-! ## States killed by the annihilation modes with small indices -/

/-- The states killed by the nonnegative modes of the ghosts `c^ab` with `b ≤ j`, of the hatted
currents `Ĵ_ab` with `b < a ≤ j`, and of the differences `Ĵ_aa − Ĵ_bb` with `a, b ≤ j`. -/
def Kill (D : Data W N ℓ) (j : Fin N) (X : M) : Prop :=
  (∀ (a b : Fin N) (n : ℕ), b ≤ j → mode (W.Y (D.c a b)) n X = 0) ∧
  (∀ (a b : Fin N) (n : ℕ), b < a → a ≤ j → mode (W.Y (D.Jhat a b)) n X = 0) ∧
  (∀ (a b : Fin N) (n : ℕ), a ≤ j → b ≤ j →
    mode (W.Y (D.Jhat a a)) n X = mode (W.Y (D.Jhat b b)) n X)

variable {D : Data W N ℓ} {j : Fin N} {X Y : M}

theorem Kill.vacuum (D : Data W N ℓ) (j : Fin N) : D.Kill j W.vacuum :=
  ⟨fun _ _ n _ => (W.creation _).2 n (Int.natCast_nonneg n),
    fun _ _ n _ _ => (W.creation _).2 n (Int.natCast_nonneg n),
    fun _ _ n _ _ => by
      rw [(W.creation _).2 n (Int.natCast_nonneg n), (W.creation _).2 n (Int.natCast_nonneg n)]⟩

theorem Kill.zero (D : Data W N ℓ) (j : Fin N) : D.Kill j 0 :=
  ⟨fun _ _ _ _ => map_zero _, fun _ _ _ _ _ => map_zero _, fun _ _ _ _ _ => by
    rw [map_zero, map_zero]⟩

theorem Kill.add (hX : D.Kill j X) (hY : D.Kill j Y) : D.Kill j (X + Y) :=
  ⟨fun a b n h => by rw [map_add, hX.1 a b n h, hY.1 a b n h, add_zero],
    fun a b n h h' => by rw [map_add, hX.2.1 a b n h h', hY.2.1 a b n h h', add_zero],
    fun a b n h h' => by rw [map_add, map_add, hX.2.2 a b n h h', hY.2.2 a b n h h']⟩

theorem Kill.smul (z : ℂ) (hX : D.Kill j X) : D.Kill j (z • X) :=
  ⟨fun a b n h => by rw [map_smul, hX.1 a b n h, smul_zero],
    fun a b n h h' => by rw [map_smul, hX.2.1 a b n h h', smul_zero],
    fun a b n h h' => by rw [map_smul, map_smul, hX.2.2 a b n h h']⟩

theorem Kill.sum {ι : Type*} (S : Finset ι) (f : ι → M) (h : ∀ i ∈ S, D.Kill j (f i)) :
    D.Kill j (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Kill.zero D j
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Kill.mono {j' : Fin N} (h : j' ≤ j) (hX : D.Kill j X) : D.Kill j' X :=
  ⟨fun a b n hb => hX.1 a b n (le_trans hb h), fun a b n hab ha => hX.2.1 a b n hab (le_trans ha h),
    fun a b n ha hb => hX.2.2 a b n (le_trans ha h) (le_trans hb h)⟩

/-- A mode that kills a vector, with all the lower nonnegative modes, kills its translate. -/
theorem ann_T (D : Data W N ℓ) {a : M} (h : ∀ n : ℕ, mode (W.Y a) n X = 0) (n : ℕ) :
    mode (W.Y a) n (D.H.T X) = 0 := by
  rw [mode_T, h n, map_zero, zero_add]
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_smul]
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, h n, smul_zero]

theorem Kill.T (hX : D.Kill j X) : D.Kill j (D.H.T X) := by
  refine ⟨fun a b n hb => D.ann_T (fun m => hX.1 a b m hb) n,
    fun a b n hab ha => D.ann_T (fun m => hX.2.1 a b m hab ha) n, fun a b n ha hb => ?_⟩
  rw [mode_T, mode_T, hX.2.2 a b n ha hb]
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_smul, zero_smul]
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, hX.2.2 a b n ha hb]

/-- A creation mode of a hatted current of `𝔟₋` with larger indices preserves these states. -/
theorem Kill.Jhat {p q : Fin N} (hqp : q ≤ p) (hjq : j < q) (hX : D.Kill j X) :
    D.Kill j (mode (W.Y (D.Jhat p q)) (-1) X) := by
  refine ⟨fun a b n hb => ?_, fun a b n hab ha => ?_, fun a b n ha hb => ?_⟩
  · have h := D.comm_Jhat_c p q a b (-1) n X
    have e : (if a < b then (if q = b then D.c a p else 0) - (if p = a then D.c q b else 0)
        else 0) = 0 := by
      by_cases hab : a < b
      · have hqb : q ≠ b := ne_of_gt (lt_of_le_of_lt hb hjq)
        have hpa : p ≠ a :=
          ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le hab (le_trans hb hjq.le)) hqp)
        rw [ite_eq_left hab, ite_eq_right hqb, ite_eq_right hpa, sub_zero]
      · rw [ite_eq_right hab]
    rw [e, map_zero, mode_zero, LinearMap.zero_apply, add_zero, hX.1 a b n hb, map_zero] at h
    exact h.symm
  · have h := D.comm_Jhat_Jhat hab.le hqp n (-1) X
    have hbp : b ≠ p := ne_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hab ha) (le_trans hjq.le hqp))
    have hqa : q ≠ a := ne_of_gt (lt_of_le_of_lt ha hjq)
    have hk : kd N a b p q = 0 := by
      rw [kd, ite_eq_right (fun hh => hbp hh.1), ite_eq_right (fun hh => (ne_of_gt hab) hh.1),
        sub_zero]
    rw [ite_eq_right hbp, ite_eq_right hqa, sub_zero, map_zero, mode_zero, LinearMap.zero_apply,
      add_zero, hk, mul_zero, mul_zero, ite_self, zero_smul, add_zero, hX.2.1 a b n hab ha,
      map_zero] at h
    exact h
  · have key : ∀ a' : Fin N, a' ≤ j → mode (W.Y (D.Jhat a' a')) n (mode (W.Y (D.Jhat p q)) (-1) X) =
        mode (W.Y (D.Jhat p q)) (-1) (mode (W.Y (D.Jhat a' a')) n X) +
          (if (n : ℤ) + -1 = 0 then (n : ℂ) * ((ℓ + N) * (-(if p = q then (N : ℂ)⁻¹ else 0)))
            else 0) • X := by
      intro a' ha'
      have h := D.comm_Jhat_Jhat (le_refl a') hqp n (-1) X
      have hap : a' ≠ p := ne_of_lt (lt_of_le_of_lt ha' (lt_of_lt_of_le hjq hqp))
      have hqa : q ≠ a' := ne_of_gt (lt_of_le_of_lt ha' hjq)
      have hk : kd N a' a' p q = -(if p = q then (N : ℂ)⁻¹ else 0) := by
        rw [kd, ite_eq_right (fun hh => hap hh.1), zero_sub]
        congr 1
        exact if_congr ⟨fun hh => hh.2, fun hh => ⟨rfl, hh⟩⟩ rfl rfl
      rw [ite_eq_right hap, ite_eq_right hqa, sub_zero, map_zero, mode_zero,
        LinearMap.zero_apply, add_zero, hk] at h
      exact h
    rw [key a ha, key b hb, hX.2.2 a b n ha hb]

/-! ## The differential of a hatted current, as an operator on these states -/

section Modes

variable (D : Data W N ℓ)

theorem mode_Y_ite (c : Prop) [Decidable c] (x : M) (n : ℤ) (y : M) :
    mode (W.Y (if c then x else 0)) n y = if c then mode (W.Y x) n y else 0 := by
  split_ifs
  · rfl
  · rw [map_zero, mode_zero, LinearMap.zero_apply]

theorem QJhat_mode_diag (χ : ℂ) (i : Fin N) (X : M) :
    mode (W.Y (D.Q χ (D.Jhat i i))) (-1) X =
      ∑ k, chi χ i k • D.C i k X - ∑ m, chi χ m i • D.C m i X := by
  rw [D.Q_Jhat_diag, map_sub, mode_sub, LinearMap.sub_apply, mode_Y_sum, mode_Y_sum]
  simp only [map_smul, mode_smul, LinearMap.smul_apply]

theorem nprod_Jdiff_c {i j : Fin N} (h : i < j) (hX : D.Kill j X) :
    mode (W.Y (mode (W.Y (D.Jhat i i - D.Jhat j j)) (-1) (D.c i j))) (-1) X =
      mode (W.Y (D.Jhat i i)) (-1) (D.C i j X) - mode (W.Y (D.Jhat j j)) (-1) (D.C i j X) := by
  rw [NPCalc.nprod_apply D.H (Submodule.sub_mem _ (D.Jhat_even i i) (D.Jhat_even j j))
    (D.c_odd i j) (-1) X 1 0
    (fun p hp => by
      rw [show (-1 : ℤ) + (p : ℤ) = ((p - 1 : ℕ) : ℤ) by omega]
      exact hX.1 i j (p - 1) le_rfl)
    (fun p _ => by
      rw [map_sub, mode_sub, LinearMap.sub_apply, hX.2.2 i j p h.le le_rfl, sub_self]),
    Finset.sum_range_one, Finset.sum_range_zero, smul_zero, add_zero, Nat.cast_zero, sub_zero,
    add_zero, map_sub, mode_sub, LinearMap.sub_apply]

theorem nprod_Jhat_c {i j a : Fin N} (hia : i < a) (hX : D.Kill j X) :
    mode (W.Y (mode (W.Y (D.Jhat a i)) (-1) (D.c a j))) (-1) X =
      mode (W.Y (D.Jhat a i)) (-1) (D.C a j X) := by
  by_cases haj : a < j
  · rw [NPCalc.nprod_apply D.H (D.Jhat_even a i) (D.c_odd a j) (-1) X 1 0
      (fun p hp => by
        rw [show (-1 : ℤ) + (p : ℤ) = ((p - 1 : ℕ) : ℤ) by omega]
        exact hX.1 a j (p - 1) le_rfl)
      (fun p _ => hX.2.1 a i p hia haj.le),
      Finset.sum_range_one, Finset.sum_range_zero, smul_zero, add_zero, Nat.cast_zero, sub_zero,
      add_zero]
  · rw [D.c_of_not_lt haj, map_zero, map_zero, mode_zero, LinearMap.zero_apply,
      D.C_of_not_lt haj, LinearMap.zero_apply, map_zero]

theorem nprod_C_Jhat {i j a : Fin N} (haj : a < j) (hX : D.Kill j X) :
    mode (W.Y (D.C i a (D.Jhat j a))) (-1) X = D.C i a (mode (W.Y (D.Jhat j a)) (-1) X) := by
  rw [C, NPCalc.nprod_apply D.H (D.c_odd i a) (D.Jhat_even j a) (-1) X 1 0
    (fun p hp => by
      rw [show (-1 : ℤ) + (p : ℤ) = ((p - 1 : ℕ) : ℤ) by omega]
      exact hX.2.1 j a (p - 1) haj le_rfl)
    (fun p _ => hX.1 i a p haj.le),
    Finset.sum_range_one, Finset.sum_range_zero, smul_zero, add_zero, Nat.cast_zero, sub_zero,
    add_zero]

/-- **The differential of a hatted current of the lower nilpotent subalgebra, as an operator**
on the states killed by the annihilation modes with indices at most `j`. -/
theorem QJhat_mode_lt (χ : ℂ) {i j : Fin N} (h : i < j) (hX : D.Kill j X) :
    mode (W.Y (D.Q χ (D.Jhat j i))) (-1) X =
      mode (W.Y (D.Jhat i i)) (-1) (D.C i j X) - mode (W.Y (D.Jhat j j)) (-1) (D.C i j X) +
        (∑ a, if i < a then mode (W.Y (D.Jhat a i)) (-1) (D.C a j X) else 0) -
        (∑ a, if a < j then D.C i a (mode (W.Y (D.Jhat j a)) (-1) X) else 0) +
        (ℓ + N) • mode (W.Y (D.c i j)) (-2) X + ∑ k, chi χ j k • D.C i k X -
        ∑ m, chi χ m i • D.C m j X := by
  have h2 : ∀ a, mode (W.Y (if i < a then mode (W.Y (D.Jhat a i)) (-1) (D.c a j) else 0)) (-1) X =
      if i < a then mode (W.Y (D.Jhat a i)) (-1) (D.C a j X) else 0 := by
    intro a
    rw [mode_Y_ite]
    split_ifs with hia
    · exact D.nprod_Jhat_c hia hX
    · rfl
  have h3 : ∀ a, mode (W.Y (if a < j then D.C i a (D.Jhat j a) else 0)) (-1) X =
      if a < j then D.C i a (mode (W.Y (D.Jhat j a)) (-1) X) else 0 := by
    intro a
    rw [mode_Y_ite]
    split_ifs with haj
    · exact D.nprod_C_Jhat haj hX
    · rfl
  have h4 : mode (W.Y ((ℓ + N) • D.H.T (D.c i j))) (-1) X =
      (ℓ + N) • mode (W.Y (D.c i j)) (-2) X := by
    rw [map_smul, mode_smul, LinearMap.smul_apply, mode_Y_T, neg_neg, one_smul]
    rfl
  have h1 := D.nprod_Jdiff_c h hX
  rw [D.Q_Jhat_lt χ h]
  generalize mode (W.Y (D.Jhat i i - D.Jhat j j)) (-1) (D.c i j) = A1 at h1 ⊢
  simp only [map_add, map_sub, mode_add, mode_sub, LinearMap.add_apply, LinearMap.sub_apply,
    mode_Y_sum]
  rw [h1, h4]
  simp only [h2, h3, map_smul, mode_smul, LinearMap.smul_apply]

end Modes

/-! ## The column determinant -/

section Generators

variable (D : Data W N ℓ)

/-- Left multiplication by `σ = (ℓ + N − 1) τ` on polynomials in `σ` with coefficients in the
algebra, where `τ v = ∂v + v τ`: the coefficient of `σ^r`. -/
noncomputable def sigMul (d : ℕ → M) (r : ℕ) : M :=
  (ℓ + N - 1) • D.H.T (d r) + if r = 0 then 0 else d (r - 1)

/-- **The column determinants** of Arakawa and Molev: `Dseq i` is the determinant of the rows
and columns `i, …, N − 1` of the matrix with entries `σ + Ĵ_ii` on the diagonal, `Ĵ_ji` below it
and `−1` just above it, where `σ = (ℓ + N − 1) τ`, as a polynomial in `σ` (`Dseq i r` is the
coefficient of `σ^r`), defined by the expansion along the first column. -/
noncomputable def Dseq (i : ℕ) : ℕ → M :=
  if h : i < N then
    fun r => D.sigMul (Dseq (i + 1)) r +
      mode (W.Y (D.Jhat ⟨i, h⟩ ⟨i, h⟩)) (-1) (Dseq (i + 1) r) +
      ∑ j : Fin N, if _hj : i < j.val then
        mode (W.Y (D.Jhat j ⟨i, h⟩)) (-1) (Dseq (j.val + 1) r) else 0
  else fun r => if r = 0 then W.vacuum else 0
termination_by N - i
decreasing_by
  all_goals omega

theorem Dseq_of_not_lt {i : ℕ} (h : ¬ i < N) (r : ℕ) :
    D.Dseq i r = if r = 0 then W.vacuum else 0 := by
  rw [Dseq, dite_eq_right h]

theorem Dseq_of_lt {i : ℕ} (h : i < N) (r : ℕ) :
    D.Dseq i r = D.sigMul (D.Dseq (i + 1)) r +
      mode (W.Y (D.Jhat ⟨i, h⟩ ⟨i, h⟩)) (-1) (D.Dseq (i + 1) r) +
      ∑ j : Fin N, if i < j.val then
        mode (W.Y (D.Jhat j ⟨i, h⟩)) (-1) (D.Dseq (j.val + 1) r) else 0 := by
  rw [Dseq, dite_eq_left h]
  simp only [dite_eq_ite]

/-- The determinant of the rows and columns from `i` on is killed by the annihilation modes
with indices below `i`. -/
theorem Dseq_kill : ∀ (n i : ℕ), N - i = n → ∀ (j : Fin N), j.val < i → ∀ r,
    D.Kill j (D.Dseq i r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn j hj r
    by_cases h : i < N
    · rw [D.Dseq_of_lt h]
      have hji : j < (⟨i, h⟩ : Fin N) := Fin.lt_def.mpr hj
      refine (?_ : D.Kill j _).add ?_ |>.add (Kill.sum _ _ fun m _ => ?_)
      · rw [sigMul]
        refine (Kill.smul _
          (Kill.T (ih (N - (i + 1)) (by omega) (i + 1) rfl j (by omega) r))).add ?_
        split_ifs
        · exact Kill.zero D j
        · exact ih (N - (i + 1)) (by omega) (i + 1) rfl j (by omega) (r - 1)
      · exact Kill.Jhat le_rfl hji (ih (N - (i + 1)) (by omega) (i + 1) rfl j (by omega) r)
      · split_ifs with hm
        · exact Kill.Jhat (Fin.le_def.mpr (le_of_lt hm)) hji
            (ih (N - (m.val + 1)) (by omega) (m.val + 1) rfl j (by omega) r)
        · exact Kill.zero D j
    · rw [D.Dseq_of_not_lt h]
      split_ifs
      · exact Kill.vacuum D j
      · exact Kill.zero D j

/-- The creation mode of the ghost `c^{i−1,m}`; zero for `i = 0`. -/
noncomputable def Cprev (i : ℕ) (m : Fin N) : End ℂ M :=
  if h : 0 < i ∧ i - 1 < N then D.C ⟨i - 1, h.2⟩ m else 0

theorem Cprev_succ (j m : Fin N) : D.Cprev (j.val + 1) m = D.C j m := by
  rw [Cprev, dite_eq_left ⟨Nat.succ_pos _, by simp⟩]
  rfl

theorem Cprev_of_lt {i : ℕ} {m : Fin N} (h : m.val < i) : D.Cprev i m = 0 := by
  rw [Cprev]
  split_ifs with h'
  · exact D.C_of_not_lt (by
      rw [Fin.lt_def]
      simp only
      omega)
  · rfl

theorem Cprev_of_not_lt {i : ℕ} (h : ¬ i < N + 1) (m : Fin N) : D.Cprev i m = 0 := by
  rw [Cprev, dite_eq_right (fun h' => h (by omega))]

/-- The sum over the ghosts just above the row `i`. -/
theorem sum_chi_left (i j : Fin N) (Y : M) :
    (∑ m, chi 1 m i • D.C m j Y) = D.Cprev i.val j Y := by
  rw [Cprev]
  by_cases h : 0 < i.val
  · have h' : 0 < i.val ∧ i.val - 1 < N := ⟨h, by omega⟩
    rw [dite_eq_left h', Finset.sum_eq_single (⟨i.val - 1, h'.2⟩ : Fin N)]
    · rw [chi, ite_eq_left (by simp only; omega), one_smul]
    · intro m _ hm
      rw [chi, ite_eq_right (fun hh => hm (Fin.ext (by simp only; omega))), zero_smul]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [dite_eq_right (fun h' => h h'.1), LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [chi, ite_eq_right (by omega), zero_smul]

/-- The sum over the ghosts just below: a shift of the row index. -/
theorem sum_chi_right (i k : Fin N) (X R : Fin N → M)
    (hrel : ∀ j k : Fin N, k.val = j.val + 1 → X j = R k) :
    (∑ j, if i ≤ j then chi 1 j k • D.C i k (X j) else 0) = D.C i k (R k) := by
  by_cases hik : i < k
  · have hk : k.val - 1 < N := by omega
    rw [Finset.sum_eq_single (⟨k.val - 1, hk⟩ : Fin N)]
    · have h1 : i ≤ (⟨k.val - 1, hk⟩ : Fin N) := by
        rw [Fin.le_def]
        have : i.val < k.val := hik
        simp only
        omega
      have h2 : k.val = (⟨k.val - 1, hk⟩ : Fin N).val + 1 := by
        have : i.val < k.val := hik
        simp only
        omega
      rw [ite_eq_left h1, chi, ite_eq_left h2, one_smul, hrel _ k h2]
    · intro j _ hj
      have : ¬ k.val = j.val + 1 := fun hh => hj (Fin.ext (by simp only; omega))
      rw [chi, ite_eq_right this, zero_smul, ite_self]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [D.C_of_not_lt hik, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [LinearMap.zero_apply, smul_zero, ite_self]

omit [Module ℂ M] in
theorem sum_le_split (i : Fin N) (f : Fin N → M) :
    (∑ j, if i ≤ j then f j else 0) = f i + ∑ j, if i < j then f j else 0 := by
  have h : ∀ j, (if i ≤ j then f j else 0) =
      (if j = i then f i else 0) + if i < j then f j else 0 := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h.le, ite_eq_right (ne_of_gt h), ite_eq_left h, zero_add]
    · subst h
      rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero]
    · rw [ite_eq_right (not_le.mpr h), ite_eq_right (ne_of_lt h), ite_eq_right (not_lt.mpr h.le),
        add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The expansion of a determinant along its first column, for a family `X` of minors and a
family `z` of their coefficients of one degree less. -/
noncomputable def Drow (X z : Fin N → M) (k : Fin N) : M :=
  ((ℓ + N - 1) • D.H.T (X k) + z k) + mode (W.Y (D.Jhat k k)) (-1) (X k) +
    ∑ j, if k < j then mode (W.Y (D.Jhat j k)) (-1) (X j) else 0

theorem Dseq_eq_Drow (k : Fin N) (r : ℕ) :
    D.Dseq k.val r = D.Drow (fun m => D.Dseq (m.val + 1) r)
      (fun m => if r = 0 then 0 else D.Dseq (m.val + 1) (r - 1)) k := by
  rw [D.Dseq_of_lt k.isLt, sigMul, Drow]
  rfl

/-- **The inductive step**: if the differential of every minor `X j`, `j ≥ i`, is
`−∑ c^{jm} X_m`, then the differential of the expansion along the column `i` is
`−∑ c^{i−1,m} X_m`. -/
theorem step (i : Fin N) (X z : Fin N → M)
    (hK : ∀ j, D.Kill j (X j))
    (hQ : ∀ j, i ≤ j → D.Q 1 (X j) = -∑ m, D.C j m (X m))
    (hQz : D.Q 1 (z i) = -∑ m, D.C i m (z m))
    (hrel : ∀ j k : Fin N, k.val = j.val + 1 → X j = D.Drow X z k) :
    D.Q 1 (D.Drow X z i) = -∑ m, D.Cprev i.val m (X m) := by
  have e_T : D.H.T (∑ m, D.C i m (X m)) =
      ∑ m, D.C i m (D.H.T (X m)) + ∑ m, mode (W.Y (D.c i m)) (-2) (X m) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h := mode_T D.H (D.c i m) (-1) (X m)
    rw [show (-1 : ℤ) - 1 = -2 by norm_num, neg_smul, one_smul] at h
    rw [C, h]
    abel
  have e_sum : ∀ j, D.Q 1 (if i < j then mode (W.Y (D.Jhat j i)) (-1) (X j) else 0) =
      if i < j then (mode (W.Y (D.Q 1 (D.Jhat j i))) (-1) (X j) +
        mode (W.Y (D.Jhat j i)) (-1) (D.Q 1 (X j))) else 0 := by
    intro j
    split_ifs
    · exact D.Q_mode_even 1 (D.Jhat_even j i) (X j) (-1)
    · exact map_zero _
  have e_main : ∀ j, (if i < j then (mode (W.Y (D.Q 1 (D.Jhat j i))) (-1) (X j) +
        mode (W.Y (D.Jhat j i)) (-1) (D.Q 1 (X j))) else 0) =
      (if i < j then mode (W.Y (D.Jhat i i)) (-1) (D.C i j (X j)) else 0) -
        (if i < j then mode (W.Y (D.Jhat j j)) (-1) (D.C i j (X j)) else 0) +
        (if i < j then ∑ a, (if i < a then mode (W.Y (D.Jhat a i)) (-1) (D.C a j (X j))
          else 0) else 0) -
        (if i < j then ∑ a, (if a < j then D.C i a (mode (W.Y (D.Jhat j a)) (-1) (X j))
          else 0) else 0) +
        (if i < j then (ℓ + N) • mode (W.Y (D.c i j)) (-2) (X j) else 0) +
        (if i < j then ∑ k, chi 1 j k • D.C i k (X j) else 0) -
        (if i < j then D.Cprev i.val j (X j) else 0) -
        (if i < j then mode (W.Y (D.Jhat j i)) (-1) (∑ m, D.C j m (X m)) else 0) := by
    intro j
    by_cases hij : i < j
    · simp only [hij, ite_true]
      rw [D.QJhat_mode_lt 1 hij (hK j), hQ j hij.le, D.sum_chi_left, map_neg]
      abel
    · simp only [hij, ite_false, sub_zero, add_zero]
  have s1 : (∑ j, if i < j then mode (W.Y (D.Jhat i i)) (-1) (D.C i j (X j)) else 0) =
      mode (W.Y (D.Jhat i i)) (-1) (∑ m, D.C i m (X m)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rfl
    · rw [D.C_of_not_lt hij, LinearMap.zero_apply, map_zero]
  have s2 : (∑ k, D.C i k (mode (W.Y (D.Jhat k k)) (-1) (X k))) =
      (∑ j, if i < j then mode (W.Y (D.Jhat j j)) (-1) (D.C i j (X j)) else 0) -
        ∑ m, mode (W.Y (D.c i m)) (-2) (X m) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hik : i < k
    · have e := D.comm_Jhat_c k k i k (-1) (-1) (X k)
      have e1 : (if i < k then (if k = k then D.c i k else 0) - (if k = i then D.c k k else 0)
          else 0) = D.c i k := by
        rw [ite_eq_left hik, ite_eq_left rfl, ite_eq_right (ne_of_gt hik), sub_zero]
      rw [e1, show (-1 : ℤ) + -1 = -2 by norm_num] at e
      rw [ite_eq_left hik, C, e, add_sub_cancel_right]
    · rw [ite_eq_right hik, D.C_of_not_lt hik, LinearMap.zero_apply, D.c_of_not_lt hik, map_zero,
        mode_zero, LinearMap.zero_apply, sub_zero]
  have s3 : (∑ j, if i < j then ∑ a, (if i < a then mode (W.Y (D.Jhat a i)) (-1) (D.C a j (X j))
        else 0) else 0) =
      ∑ j, if i < j then mode (W.Y (D.Jhat j i)) (-1) (∑ m, D.C j m (X m)) else 0 := by
    have hR : (∑ j, if i < j then mode (W.Y (D.Jhat j i)) (-1) (∑ m, D.C j m (X m)) else 0) =
        ∑ a, ∑ j, if i < a then mode (W.Y (D.Jhat a i)) (-1) (D.C a j (X j)) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · rw [map_sum]
      · rw [Finset.sum_const_zero]
    rw [hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      split_ifs with hia
      · rw [D.C_of_not_lt (fun haj => hij (lt_trans hia haj)), LinearMap.zero_apply, map_zero]
      · rfl
  have s4 : (∑ j, if i < j then ∑ a, (if a < j then D.C i a (mode (W.Y (D.Jhat j a)) (-1) (X j))
        else 0) else 0) =
      ∑ k, D.C i k (∑ j, if k < j then mode (W.Y (D.Jhat j k)) (-1) (X j) else 0) := by
    have hR : (∑ k, D.C i k (∑ j, if k < j then mode (W.Y (D.Jhat j k)) (-1) (X j) else 0)) =
        ∑ a, ∑ j, if a < j then D.C i a (mode (W.Y (D.Jhat j a)) (-1) (X j)) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · rw [map_zero]
    rw [hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      split_ifs with haj
      · rw [D.C_of_not_lt (fun hia => hij (lt_trans hia haj)), LinearMap.zero_apply]
      · rfl
  have s5 : (∑ j, if i < j then (ℓ + N) • mode (W.Y (D.c i j)) (-2) (X j) else 0) =
      (ℓ + N) • ∑ m, mode (W.Y (D.c i m)) (-2) (X m) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rfl
    · rw [D.c_of_not_lt hij, map_zero, mode_zero, LinearMap.zero_apply, smul_zero]
  have s6 : (∑ k, chi 1 i k • D.C i k (X i)) +
        (∑ j, if i < j then ∑ k, chi 1 j k • D.C i k (X j) else 0) =
      ∑ k, D.C i k (D.Drow X z k) := by
    have h1 := sum_le_split i fun j => ∑ k, chi 1 j k • D.C i k (X j)
    rw [← h1]
    have h2 : ∀ j, (if i ≤ j then ∑ k, chi 1 j k • D.C i k (X j) else 0) =
        ∑ k, if i ≤ j then chi 1 j k • D.C i k (X j) else 0 := by
      intro j
      split_ifs
      · rfl
      · rw [Finset.sum_const_zero]
    simp only [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => D.sum_chi_right i k X (D.Drow X z) hrel
  have s6' : (∑ k, D.C i k (D.Drow X z k)) =
      ((ℓ + N - 1) • ∑ m, D.C i m (D.H.T (X m)) + ∑ m, D.C i m (z m)) +
        ∑ k, D.C i k (mode (W.Y (D.Jhat k k)) (-1) (X k)) +
        ∑ k, D.C i k (∑ j, if k < j then mode (W.Y (D.Jhat j k)) (-1) (X j) else 0) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Drow, map_add, map_add, map_add, map_smul]
  have s7 : (∑ m, D.Cprev i.val m (X m)) =
      D.Cprev i.val i (X i) + ∑ j, if i < j then D.Cprev i.val j (X j) else 0 := by
    rw [← sum_le_split i fun j => D.Cprev i.val j (X j)]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with him
    · rfl
    · rw [D.Cprev_of_lt (Fin.lt_def.mp (not_le.mp him)), LinearMap.zero_apply]
  rw [Drow, map_add, map_add, map_add, map_smul, D.Q_T, hQ i le_rfl, hQz,
    D.Q_mode_even 1 (D.Jhat_even i i), hQ i le_rfl, D.QJhat_mode_diag, D.sum_chi_left, map_sum]
  simp only [e_sum, e_main, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [s1, s3, s4, s5, s7, map_neg, map_neg, e_T]
  have s6e := eq_sub_of_add_eq s6
  rw [s6e, s6', s2]
  module

/-- **The differential of the column determinants**:
`Q D_i = −∑_m c^{i−1,m} D_{m+1}`. -/
theorem Q_Dseq : ∀ (n i : ℕ), N - i = n → ∀ r,
    D.Q 1 (D.Dseq i r) = -∑ m : Fin N, D.Cprev i m (D.Dseq (m.val + 1) r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn r
    by_cases h : i < N
    · have e : D.Dseq i r = _ := D.Dseq_eq_Drow ⟨i, h⟩ r
      have hc : ∀ m, D.Cprev (i + 1) m = D.C ⟨i, h⟩ m := fun m => D.Cprev_succ ⟨i, h⟩ m
      rw [e]
      refine D.step ⟨i, h⟩ _ _ (fun j => ?_) (fun j hj => ?_) ?_ (fun j k hk => ?_)
      · exact D.Dseq_kill _ _ rfl j (Nat.lt_succ_self _) r
      · have h1 := ih (N - (j.val + 1)) (by
          have : i ≤ j.val := hj
          omega) (j.val + 1) rfl r
        simp only [D.Cprev_succ] at h1
        exact h1
      · by_cases hr : r = 0
        · simp only [hr, ite_true, map_zero, Finset.sum_const_zero, neg_zero]
        · simp only [hr, ite_false]
          have h1 := ih (N - (i + 1)) (by omega) (i + 1) rfl (r - 1)
          simp only [hc] at h1
          exact h1
      · rw [← hk]
        exact D.Dseq_eq_Drow k r
    · rw [D.Dseq_of_not_lt h]
      have hz : ∀ m : Fin N, D.Cprev i m = 0 := fun m => D.Cprev_of_lt (by omega)
      simp only [hz, LinearMap.zero_apply, Finset.sum_const_zero, neg_zero]
      split_ifs
      · exact D.Q_vacuum 1
      · exact map_zero _

/-- **The coefficients of the column determinant are closed.** -/
theorem Q_Dseq_zero (r : ℕ) : D.Q 1 (D.Dseq 0 r) = 0 := by
  rw [D.Q_Dseq _ 0 rfl r]
  have hz : ∀ m : Fin N, D.Cprev 0 m = 0 := fun m => by
    rw [Cprev, dite_eq_right (fun h => absurd h.1 (lt_irrefl 0))]
  simp only [hz, LinearMap.zero_apply, Finset.sum_const_zero, neg_zero]

end Generators

end Data

end VOA.DSSln
