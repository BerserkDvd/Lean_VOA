/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MiuraScreeningKernel
import VOA.Examples.ShiftedModule

/-!
# Fock modules with momentum, and their screening operators

Let `N` free bosons `J_a` have the level `κ = α + 1`, and let `p : Fin N → ℂ`.  The **Fock module**
`F_p` of momentum `p` is the space of polynomials in the creation modes with the zero modes
`J_a(0) = p_a`.  It is the module of the bosons shifted by the current `∑_a (p_a/κ) J_a`
(`Miura.fock`), so the fields of all states act on it, in particular those of the Miura algebra.

For a charge `q : Fin N → ℂ` the modes `V₍ⱼ₎` of the vertex operator of charge `q`
(`HeisenbergN.vop`) satisfy `J_a(n) V₍ⱼ₎ = V₍ⱼ₎ J_a(n) + q_a V₍ⱼ₊ₙ₎` for **all** `n`, if the
source has the momentum `p` and the target the momentum `p + q` (`fockOsc_vop`).

The theorem of the file: for the charge `q = e_a − e_{a+1}` and the mode
`j = (p_a − p_{a+1})/κ`, if this number is an integer, the operator

  `V₍ⱼ₎ : F_p → F_{p+q}`

commutes with all modes of all states of the Miura algebra `W_N` (`screening_intertwines`).  It is
the *screening operator* of the pair of neighbouring bosons.  For `p = 0` it is the zero mode, and
the joint kernel of these zero modes for all pairs of neighbours, on the polynomials without the sum
of the bosons, is `W_N` for `α` outside a countable set (`Examples.MiuraScreeningKernel`).

## The proof

The states whose modes commute with the operator contain the vacuum and are closed under all
products (`WeakModule.intertwined`).  They contain the currents orthogonal to `q`, and the state
`q₍₋₁₎q − 2α ∂q` of the current `q = J_a − J_{a+1}` (`quadratic_mem`): this is the only computation
with infinite sums.  Hence they contain the coefficients of `(α∂ + J_{a+1})(α∂ + J_a)`, and then the
coefficients of the whole product `(α∂ + J_{N−1}) ⋯ (α∂ + J_0)`.

## Main declarations

* `Miura.momState`, `Miura.fock`, `fock_mode_eq_sum`, `Miura.fockOsc`, `fock_X`,
  `fock_currentStateN`.
* `Miura.fockOsc_vop` — the zero modes included.
* `Miura.quadratic_mem`, `Miura.gen_mem_scrInt`.
* `Miura.wSubmodule_le_of_tseq`, `wSubmodule_le_of_currents`, `wSubmodule_le_of_gen` — criteria for
  containing `W_N`.
* **`Miura.screening_intertwines`.**
-/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

variable {N : ℕ} (α : ℂ) (hα : α + 1 ≠ 0)

/-! ## §1  The Fock module of a momentum -/

/-- The state of the current that shifts the zero modes of the bosons by the momentum `p`. -/
def momState (p : Fin N → ℂ) : FockN N := currentStateN N fun a => (α + 1)⁻¹ * p a

theorem momState_mem (p : Fin N → ℂ) : momState α p ∈ (ambient α hα N).grading 1 :=
  currentStateN_mem_grading N (α + 1) hα (lam α N) _

theorem mode_momState (p : Fin N → ℂ) (n : ℤ) :
    mode ((ambient α hα N).Y (momState α p)) n =
      oscBgN N (α + 1) (fun a => (α + 1)⁻¹ * p a) n :=
  mode_YN_currentStateN N (α + 1) _ n

theorem mode_momState_zero (p : Fin N → ℂ) :
    mode ((ambient α hα N).Y (momState α p)) 0 = 0 := by
  rw [mode_momState, oscBgN_zero]

/-- **The Fock module of momentum `p`** of the algebra of `N` bosons. -/
def fock (p : Fin N → ℂ) : WeakModule (ambient α hα N) (FockN N) :=
  (adjointWeakModule (ambient α hα N)).shift (momState_mem α hα p) (mode_momState_zero α hα p)

/-- The modes of a state on the Fock module of momentum `p`, by Li's operators. -/
theorem fock_mode_eq_sum (p : Fin N → ℂ) {u : FockN N} {K : ℕ}
    (hK : ∀ k : ℕ, K ≤ k → LiOp.E (ambient α hα N).toPreVertexAlgebra.toSuper
      (momState α p) k u = 0)
    (n : ℤ) (x : FockN N) :
    mode ((fock α hα p).YM u) n x = ∑ k ∈ range K, mode ((ambient α hα N).Y
      (LiOp.E (ambient α hα N).toPreVertexAlgebra.toSuper (momState α p) k u)) (n - k) x :=
  (adjointWeakModule (ambient α hα N)).shift_mode (momState_mem α hα p) (mode_momState_zero α hα p)
    hK n x

/-- The modes of the bosons on the Fock module of momentum `p`: the zero modes are scalars. -/
def fockOsc (p : Fin N → ℂ) (a : Fin N) (n : ℤ) : End ℂ (FockN N) :=
  oscN N (α + 1) a n + if n = 0 then p a • 1 else 0

theorem fockOsc_of_ne (p : Fin N → ℂ) (a : Fin N) {n : ℤ} (hn : n ≠ 0) :
    fockOsc α p a n = oscN N (α + 1) a n := by
  rw [fockOsc, ite_eq_right hn, add_zero]

theorem fockOsc_zero (p : Fin N → ℂ) (a : Fin N) (x : FockN N) : fockOsc α p a 0 x = p a • x := by
  rw [fockOsc, ite_eq_left rfl, oscN_zero, zero_add, LinearMap.smul_apply, Module.End.one_apply]

theorem ambient_mode_X (a : Fin N) (n : ℤ) :
    mode ((ambient α hα N).Y (X (0, a))) n = oscN N (α + 1) a n :=
  DSSln.FV_mode_X α hα a n

/-- **The bosons on the Fock module.** -/
theorem fock_X (p : Fin N → ℂ) (a : Fin N) (n : ℤ) :
    mode ((fock α hα p).YM (X (0, a))) n = fockOsc α p a n := by
  refine LinearMap.ext fun x => ?_
  have h1 : mode ((ambient α hα N).Y (momState α p)) 1 (X (0, a)) =
      p a • (ambient α hα N).vacuum := by
    rw [mode_momState, oscBgN, LinearMap.sum_apply, Finset.sum_eq_single a]
    · rw [LinearMap.smul_apply, oscN_apply_pos N _ _ one_pos, Int.cast_one, one_smul,
        show ((1 : ℤ) - 1).toNat = 0 from rfl, pderiv_X_self, smul_smul,
        mul_comm (α + 1)⁻¹, mul_assoc, inv_mul_cancel₀ hα, mul_one]
      rfl
    · intro b _ hb
      rw [LinearMap.smul_apply, oscN_apply_pos N _ _ one_pos,
        show ((1 : ℤ) - 1).toNat = 0 from rfl, pderiv_X_of_ne (by simpa using hb.symm), smul_zero,
        smul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have h2 : ∀ m : ℕ, mode ((ambient α hα N).Y (momState α p)) ((m : ℤ) + 2) (X (0, a)) = 0 := by
    intro m
    rw [mode_momState, oscBgN, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [LinearMap.smul_apply, oscN_apply_pos N _ _ (by omega),
      show ((m : ℤ) + 2 - 1).toNat = m + 1 by omega,
      pderiv_X_of_ne (by simp), smul_zero, smul_zero, smul_zero]
  have h3 := shift_mode_of_current (adjointWeakModule (ambient α hα N)) (momState_mem α hα p)
    (mode_momState_zero α hα p) h1 h2 n x
  refine h3.trans ?_
  change mode ((ambient α hα N).Y (X (0, a))) n x + _ = _
  rw [ambient_mode_X, fockOsc, LinearMap.add_apply]
  split_ifs <;> simp

/-- The modes of the current with coefficients `θ` on the Fock module. -/
def fockCur (p θ : Fin N → ℂ) (n : ℤ) : End ℂ (FockN N) := ∑ a, θ a • fockOsc α p a n

theorem fock_currentStateN (p θ : Fin N → ℂ) (n : ℤ) :
    mode ((fock α hα p).YM (currentStateN N θ)) n = fockCur α p θ n := by
  refine LinearMap.ext fun x => ?_
  rw [currentStateN, mode_YM_sum, fockCur, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, mode_smul, fock_X]

/-- The modes of a current: the zero mode is a scalar, the others are those of the bosons. -/
theorem fockCur_eq (p θ : Fin N → ℂ) (n : ℤ) (x : FockN N) :
    fockCur α p θ n x = oscQ (α + 1) θ n x + if n = 0 then (∑ a, θ a * p a) • x else 0 := by
  simp only [fockCur, oscQ, LinearMap.sum_apply, LinearMap.smul_apply, fockOsc, LinearMap.add_apply,
    smul_add, Finset.sum_add_distrib]
  congr 1
  split_ifs
  · simp only [LinearMap.smul_apply, Module.End.one_apply, smul_smul, Finset.sum_smul]
  · simp

/-! ## §2  The vertex operators between Fock modules -/

include hα in
/-- **The commutation of the bosons with the vertex operators, zero modes included**: the vertex
operator of charge `q` takes the momentum `p` to `p + q`. -/
theorem fockOsc_vop (p q : Fin N → ℂ) (a : Fin N) (n j : ℤ) (x : FockN N) :
    fockOsc α (p + q) a n (vop q (α + 1)⁻¹ j x) =
      vop q (α + 1)⁻¹ j (fockOsc α p a n x) + q a • vop q (α + 1)⁻¹ (j + n) x := by
  by_cases hn : n = 0
  · subst hn
    rw [fockOsc_zero, fockOsc_zero, map_smul, add_zero, Pi.add_apply, add_smul]
  · rw [fockOsc_of_ne α _ _ hn, fockOsc_of_ne α _ _ hn,
      oscN_vop (mul_inv_cancel₀ hα) q a hn j x]

include hα in
/-- The commutation for a combination of the bosons. -/
theorem fockCur_vop (p q θ : Fin N → ℂ) (n j : ℤ) (x : FockN N) :
    fockCur α (p + q) θ n (vop q (α + 1)⁻¹ j x) =
      vop q (α + 1)⁻¹ j (fockCur α p θ n x) +
        (∑ a, θ a * q a) • vop q (α + 1)⁻¹ (j + n) x := by
  simp only [fockCur, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fockOsc_vop α hα, smul_add, smul_smul]

/-- The states whose modes commute with the operator `V₍ⱼ₎ : F_p → F_{p+q}`. -/
abbrev scrInt (p q : Fin N → ℂ) (j : ℤ) : Submodule ℂ (FockN N) :=
  intertwined (fock α hα p) (fock α hα (p + q)) (vop q (α + 1)⁻¹ j)

/-- The currents orthogonal to the charge commute with the vertex operator. -/
theorem currentStateN_mem_scrInt (p q θ : Fin N → ℂ) (j : ℤ) (h : ∑ a, θ a * q a = 0) :
    currentStateN N θ ∈ scrInt α hα p q j := by
  intro n x
  rw [fock_currentStateN, fock_currentStateN, fockCur_vop α hα, h, zero_smul, add_zero]

theorem X_mem_scrInt (p q : Fin N → ℂ) (j : ℤ) {a : Fin N} (h : q a = 0) :
    (X (0, a) : FockN N) ∈ scrInt α hα p q j := by
  intro n x
  rw [fock_X, fock_X, fockOsc_vop α hα, h, zero_smul, add_zero]

/-- The translates of intertwined states are intertwined. -/
theorem dN_mem_scrInt {p q : Fin N → ℂ} {j : ℤ} {u : FockN N} (hu : u ∈ scrInt α hα p q j) :
    dN N u ∈ scrInt α hα p q j := by
  intro n x
  have h1 := act_T_covariance (fock α hα p) u n x
  have h2 := act_T_covariance (fock α hα (p + q)) u n (vop q (α + 1)⁻¹ j x)
  have h3 : (ambient α hα N).L (-1) u = dN N u :=
    backgroundChargeVOA_L_neg_one_apply N (α + 1) hα (lam α N) u
  rw [h3] at h1 h2
  rw [act_def, act_def] at h1 h2
  rw [h1, h2, map_smul, hu]

/-- Multiplication by a creation variable of depth zero of an intertwined boson. -/
theorem X_mul_mem_scrInt {p q : Fin N → ℂ} {j : ℤ} {a : Fin N} (h : q a = 0) {u : FockN N}
    (hu : u ∈ scrInt α hα p q j) : X (0, a) * u ∈ scrInt α hα p q j := by
  have h1 := product_mem_intertwined (X_mem_scrInt α hα p q j h) hu (-1)
  rwa [ambient_mode_X, oscN_apply_neg N _ a (by norm_num)] at h1

/-! ## §3  The quadratic state -/

/-- **A shift of the summation index** in a sum of two functions of an integer, `f` and `g`, that
vanish for large arguments and for which `g(−1−t) − f(t)` does not depend on `t`. -/
theorem sum_shift {X : Type*} [AddCommGroup X] [Module ℂ X] (f g : ℤ → X) (c : X) (B : ℕ)
    (hf : ∀ s : ℤ, (B : ℤ) ≤ s → f s = 0) (hg : ∀ s : ℤ, (B : ℤ) ≤ s → g s = 0)
    (hc : ∀ t : ℤ, g (-1 - t) = f t + c) (n : ℤ) {I : ℕ} (hI : B + n.natAbs ≤ I) :
    ∑ i ∈ range I, (f (n + i) + g (i - n)) = ∑ i ∈ range I, (f i + g i) + (n : ℂ) • c := by
  have key : ∀ k : ℤ, k.natAbs ≤ n.natAbs → (k + 1).natAbs ≤ n.natAbs →
      ∑ i ∈ range I, (f (k + 1 + i) + g (i - (k + 1))) =
        ∑ i ∈ range I, (f (k + i) + g (i - k)) + c := by
    intro k hk hk'
    have h1 := Finset.sum_range_succ' (fun i : ℕ => f (k + i)) I
    have h2 := Finset.sum_range_succ (fun i : ℕ => f (k + i)) I
    have h3 := Finset.sum_range_succ' (fun i : ℕ => g (i - (k + 1))) I
    have h4 := Finset.sum_range_succ (fun i : ℕ => g (i - (k + 1))) I
    rw [hf (k + I) (by omega), add_zero] at h2
    rw [hg (I - (k + 1)) (by omega), add_zero] at h4
    rw [h2] at h1
    rw [h4] at h3
    have h5 : ∀ i : ℕ, f (k + 1 + i) = f (k + (i + 1 : ℕ)) := fun i => by
      congr 1
      push_cast
      ring
    have h6 : ∀ i : ℕ, g (i - k) = g ((i + 1 : ℕ) - (k + 1)) := fun i => by
      congr 1
      push_cast
      ring
    simp only [Finset.sum_add_distrib, h5, h6]
    rw [h1, h3, Nat.cast_zero, add_zero, show (0 : ℤ) - (k + 1) = -1 - k by ring, hc k]
    abel
  have hpos : ∀ m : ℕ, m ≤ n.natAbs →
      ∑ i ∈ range I, (f ((m : ℤ) + i) + g (i - (m : ℤ))) =
        ∑ i ∈ range I, (f i + g i) + (m : ℂ) • c := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Nat.cast_succ, key m (by omega) (by omega), ih (by omega), Nat.cast_succ, add_smul,
        one_smul, add_assoc]
  have hneg : ∀ m : ℕ, m ≤ n.natAbs →
      ∑ i ∈ range I, (f (-(m : ℤ) + i) + g (i - -(m : ℤ))) =
        ∑ i ∈ range I, (f i + g i) - (m : ℂ) • c := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := key (-((m + 1 : ℕ) : ℤ)) (by omega) (by push_cast; omega)
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, ih (by omega)] at h1
      rw [eq_sub_of_add_eq h1.symm, Nat.cast_succ, add_smul, one_smul, sub_sub]
  rcases Int.natAbs_eq n with h | h
  · have h1 := hpos n.natAbs le_rfl
    rw [← h] at h1
    rw [h1]
    congr 2
    simpa using congrArg (Int.cast : ℤ → ℂ) h.symm
  · have h1 := hneg n.natAbs le_rfl
    rw [← h] at h1
    rw [h1, sub_eq_add_neg, ← neg_smul]
    congr 2
    have h2 := congrArg (Int.cast : ℤ → ℂ) h.symm
    rwa [Int.cast_neg, Int.cast_natCast] at h2

/-- The vertex operators act locally nilpotently: `V₍ₛ₎x = 0` for large `s`. -/
theorem exists_vop_eq_zero (q : Fin N → ℂ) (β : ℂ) (x : FockN N) :
    ∃ B : ℕ, ∀ s : ℤ, (B : ℤ) ≤ s → vop q β s x = 0 := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun s hs => ?_⟩
    rw [vop_C, gamZ_of_neg _ _ (by omega), smul_zero]
  | add x y hx hy =>
    obtain ⟨B, hB⟩ := hx
    obtain ⟨C, hC⟩ := hy
    exact ⟨max B C, fun s hs => by rw [map_add, hB s (by omega), hC s (by omega), add_zero]⟩
  | mul_X x a hx =>
    obtain ⟨B, hB⟩ := hx
    refine ⟨B + a.1 + 1, fun s hs => ?_⟩
    rw [mul_comm x, show (X a : FockN N) = X (a.1, a.2) from rfl, vop_X_mul, hB s (by omega),
      hB (s - a.1 - 1) (by omega), mul_zero, smul_zero, sub_zero]

include hα in
/-- The normal ordered product of the current and the vertex operator of the same charge, on Fock
modules with momentum: `∑_i (q(−1−i) V₍ₗ₊ᵢ₎ + V₍ₗ₋₁₋ᵢ₎ q(i)) = κ (m − l) V₍ₗ₋₁₎`, where
`κ m = (q, p)`. -/
theorem sum_fockCur_vop (p q : Fin N → ℂ) (m : ℤ) (hm : (α + 1) * m = ∑ a, q a * p a)
    (x : FockN N) :
    ∃ B : ℕ, ∀ (l : ℤ) (I : ℕ), B + l.natAbs ≤ I →
      ∑ i ∈ range I, (vop q (α + 1)⁻¹ (l - 1 - i) (fockCur α p q i x) +
          fockCur α (p + q) q (-1 - i) (vop q (α + 1)⁻¹ (l + i) x)) =
        ((α + 1) * (m - l)) • vop q (α + 1)⁻¹ (l - 1) x := by
  obtain ⟨B, hB⟩ := vop_nprod (mul_inv_cancel₀ hα) q x
  refine ⟨B + 1, fun l I hI => ?_⟩
  have h1 := hB l I I (by omega) (by omega)
  have h2 : ∀ i ∈ range I, vop q (α + 1)⁻¹ (l - 1 - i) (fockCur α p q i x) =
      vop q (α + 1)⁻¹ (l - 1 - i) (oscQ (α + 1) q i x) +
        if i = 0 then (((α + 1) * m) • vop q (α + 1)⁻¹ (l - 1) x) else 0 := by
    intro i _
    rw [fockCur_eq, map_add, hm]
    congr 1
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left (by simp), ite_eq_left rfl, map_smul, Nat.cast_zero, sub_zero]
    · rw [ite_eq_right (by exact_mod_cast hi), ite_eq_right hi, map_zero]
  have h3 : ∀ i ∈ range I, fockCur α (p + q) q (-1 - i) (vop q (α + 1)⁻¹ (l + i) x) =
      oscQ (α + 1) q (-1 - i) (vop q (α + 1)⁻¹ (l + i) x) := by
    intro i _
    rw [fockCur_eq, ite_eq_right (by omega), add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
    Finset.sum_add_distrib, Finset.sum_ite_eq' (range I) 0,
    ite_eq_left (Finset.mem_range.mpr (by omega)), add_right_comm, add_comm (∑ i ∈ range I, _), h1,
    ← add_smul]
  congr 1
  ring

/-- **The quadratic state**: for a charge of norm two and `m = (q, p)/κ` the state
`q₍₋₁₎q − 2α ∂q` commutes with the vertex operator mode `V₍ₘ₎ : F_p → F_{p+q}`. -/
theorem quadratic_mem (p q : Fin N → ℂ) (hq : ∑ a, q a * q a = 2) (m : ℤ)
    (hm : (α + 1) * m = ∑ a, q a * p a) :
    mode ((ambient α hα N).Y (currentStateN N q)) (-1) (currentStateN N q) -
      (2 * α) • dN N (currentStateN N q) ∈ scrInt α hα p q m := by
  intro n x
  set u : FockN N := currentStateN N q with hu
  set V : ℤ → End ℂ (FockN N) := vop q (α + 1)⁻¹ with hV
  -- the commutation of the current with the vertex operator
  have hc : ∀ (k j : ℤ) (y : FockN N), fockCur α (p + q) q k (V j y) =
      V j (fockCur α p q k y) + (2 : ℂ) • V (j + k) y := by
    intro k j y
    rw [hV, fockCur_vop α hα, hq]
  -- the translate of the current
  have hT : ∀ (p' : Fin N → ℂ) (y : FockN N), mode ((fock α hα p').YM (dN N u)) n y =
      (-(n : ℂ)) • fockCur α p' q (n - 1) y := by
    intro p' y
    have h1 := act_T_covariance (fock α hα p') u n y
    have h3 : (ambient α hα N).L (-1) u = dN N u :=
      backgroundChargeVOA_L_neg_one_apply N (α + 1) hα (lam α N) u
    rw [h3, act_def, act_def, hu, fock_currentStateN] at h1
    exact h1
  -- the square of the current
  have hsq : ∀ (p' : Fin N → ℂ) (y : FockN N), ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I →
      mode ((fock α hα p').YM (mode ((ambient α hα N).Y u) (-1) u)) n y =
        ∑ i ∈ range I, (fockCur α p' q (-1 - i) (fockCur α p' q (n + i) y) +
          fockCur α p' q (n - 1 - i) (fockCur α p' q i y)) := by
    intro p' y
    obtain ⟨I₀, h⟩ := product_mode (fock α hα p') u u y (-1) n
    refine ⟨I₀, fun I hI => (h I hI).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    have h2 : (-1 : ℂ) ^ i * cbz (-1) i = 1 := by
      have h3 := LiOp.cbz_neg_succ 0 i
      rw [Nat.cast_zero, neg_zero, zero_sub, add_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one] at h3
      rw [h3, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h4 : negOnePow (-1) = -1 := by
      rw [show (-1 : ℤ) = 0 - 1 by ring, negOnePow_pred, show negOnePow 0 = 1 by simp [negOnePow]]
    rw [h2, one_smul, h4, neg_one_smul, sub_neg_eq_add, hu, fock_currentStateN,
      fock_currentStateN, fock_currentStateN, fock_currentStateN,
      show (-1 : ℤ) + n - i = n - 1 - i by ring]
  obtain ⟨I₁, h₁⟩ := hsq p x
  obtain ⟨I₂, h₂⟩ := hsq (p + q) (V m x)
  obtain ⟨B₁, hB₁⟩ := sum_fockCur_vop α hα p q m hm x
  obtain ⟨B₂, hB₂⟩ := exists_vop_eq_zero q (α + 1)⁻¹ x
  obtain ⟨B₃, hB₃⟩ : ∃ B : ℕ, ∀ s : ℤ, (B : ℤ) ≤ s → fockCur α p q s x = 0 := by
    obtain ⟨B, hB⟩ := (fock α hα p).truncation u x
    refine ⟨B.toNat, fun s hs => ?_⟩
    rw [← fock_currentStateN α hα]
    exact hB s (by omega)
  -- the two halves of the normal ordered product of the current and the vertex operator
  set f : ℤ → FockN N := fun s => V (m + n - 1 - s) (fockCur α p q s x) with hf
  set g : ℤ → FockN N := fun s => fockCur α (p + q) q (-1 - s) (V (m + n + s) x) with hg
  set I := I₁ + I₂ + B₁ + B₂ + B₃ + 2 * (m + n).natAbs + n.natAbs with hI
  have e₁ := h₁ I (by omega)
  have e₂ := h₂ I (by omega)
  have e₃ : ∑ i ∈ range I, (f i + g i) =
      ((α + 1) * (m - (m + n))) • V (m + n - 1) x := by
    have h := hB₁ (m + n) I (by omega)
    rw [Int.cast_add] at h
    exact h
  have e₄ := sum_shift f g ((2 : ℂ) • V (m + n - 1) x) (B₂ + B₃ + (m + n).natAbs)
    (fun s hs => by rw [hf]; exact (congrArg _ (hB₃ s (by omega))).trans (map_zero _))
    (fun s hs => by rw [hg]; exact (congrArg _ (hB₂ _ (by omega))).trans (map_zero _))
    (fun t => by
      change fockCur α (p + q) q (-1 - (-1 - t)) (V (m + n + (-1 - t)) x) =
        V (m + n - 1 - t) (fockCur α p q t x) + _
      rw [show (-1 : ℤ) - (-1 - t) = t by ring, show m + n + (-1 - t) = m + n - 1 - t by ring, hc,
        sub_add_cancel]) n (I := I) (by omega)
  have hk : ∀ a b : ℤ, V m (fockCur α p q a (fockCur α p q b x)) =
      fockCur α (p + q) q a (fockCur α (p + q) q b (V m x)) -
        (2 : ℂ) • V (m + a) (fockCur α p q b x) -
        (2 : ℂ) • fockCur α (p + q) q a (V (m + b) x) := by
    intro a b
    rw [hc b m x, map_add, map_smul, hc a m]
    abel
  have e₅ : V m (mode ((fock α hα p).YM (mode ((ambient α hα N).Y u) (-1) u)) n x) =
      mode ((fock α hα (p + q)).YM (mode ((ambient α hα N).Y u) (-1) u)) n (V m x) -
        (2 : ℂ) • ∑ i ∈ range I, (f (n + i) + g (i - n)) -
        (2 : ℂ) • ∑ i ∈ range I, (f i + g i) := by
    rw [e₁, e₂, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have i₁ : f (n + i) = V (m + (-1 - i)) (fockCur α p q (n + i) x) := by
      rw [hf]
      change V (m + n - 1 - (n + i)) _ = _
      rw [show m + n - 1 - (n + (i : ℤ)) = m + (-1 - i) by ring]
    have i₂ : g i = fockCur α (p + q) q (-1 - i) (V (m + (n + i)) x) := by
      rw [hg]
      change fockCur α (p + q) q (-1 - i) (V (m + n + i) x) = _
      rw [show m + n + (i : ℤ) = m + (n + i) by ring]
    have i₃ : f i = V (m + (n - 1 - i)) (fockCur α p q i x) := by
      rw [hf]
      change V (m + n - 1 - i) _ = _
      rw [show m + n - 1 - (i : ℤ) = m + (n - 1 - i) by ring]
    have i₄ : g (i - n) = fockCur α (p + q) q (n - 1 - i) (V (m + i) x) := by
      rw [hg]
      change fockCur α (p + q) q (-1 - (i - n)) (V (m + n + (i - n)) x) = _
      rw [show (-1 : ℤ) - (i - n) = n - 1 - i by ring, show m + n + ((i : ℤ) - n) = m + i by ring]
    rw [map_add, hk, hk, i₁, i₂, i₃, i₄]
    module
  have e₆ : ∀ (p' : Fin N → ℂ) (y : FockN N),
      mode ((fock α hα p').YM (mode ((ambient α hα N).Y u) (-1) u - (2 * α) • dN N u)) n y =
        mode ((fock α hα p').YM (mode ((ambient α hα N).Y u) (-1) u)) n y -
          (2 * α) • mode ((fock α hα p').YM (dN N u)) n y := by
    intro p' y
    rw [map_sub, map_smul]
    rfl
  have e₇ := hc (n - 1) m x
  rw [show m + (n - 1) = m + n - 1 by ring] at e₇
  rw [e₆, e₆, map_sub, map_smul, hT, hT, e₅, e₄, e₃, map_smul, e₇]
  module

/-! ## §4  The Miura generators -/

/-- The charge `e_a − e_b` of a pair of bosons. -/
def pairQ (a b : Fin N) (c : Fin N) : ℂ := (if c = a then 1 else 0) - if c = b then 1 else 0

theorem pairQ_eq_pairCharge (a b : Fin N) :
    pairQ a b = pairCharge (Fin.rev a) (Fin.rev b) := by
  funext c
  rw [pairQ, pairCharge, Fin.rev_rev, Fin.rev_rev]

theorem sum_pairQ_mul (a b : Fin N) (θ : Fin N → ℂ) : ∑ c, pairQ a b c * θ c = θ a - θ b := by
  simp [pairQ, sub_mul, Finset.sum_sub_distrib]

theorem pairQ_norm {a b : Fin N} (hab : a ≠ b) : ∑ c, pairQ a b c * pairQ a b c = 2 := by
  rw [sum_pairQ_mul]
  simp only [pairQ, ite_true, ite_eq_right hab, ite_eq_right hab.symm]
  norm_num

theorem currentStateN_pairQ (a b : Fin N) :
    currentStateN N (pairQ a b) = X (0, a) - X (0, b) := by
  simp [currentStateN, pairQ, sub_smul, Finset.sum_sub_distrib]

/-- The mode `−1` of a current multiplies by it. -/
theorem mode_currentStateN_neg_one (θ : Fin N → ℂ) (x : FockN N) :
    mode ((ambient α hα N).Y (currentStateN N θ)) (-1) x = currentStateN N θ * x := by
  change mode (YN N (α + 1) (currentStateN N θ)) (-1) x = _
  rw [mode_YN_currentStateN, oscBgN_apply_neg N _ _ (by norm_num)]
  rfl

/-- **The quadratic coefficient** of `(α∂ + J_b)(α∂ + J_a)`, for `b` next to `a`, commutes with the
vertex operator mode `V₍ₘ₎ : F_p → F_{p+q}`, `q = e_a − e_b`, `m = (p_a − p_b)/κ`. -/
theorem pair_mem_scrInt (p : Fin N → ℂ) {a b : Fin N} (hab : a ≠ b) (m : ℤ)
    (hm : (α + 1) * m = p a - p b) :
    X (0, b) * X (0, a) + α • dN N (X (0, a)) ∈ scrInt α hα p (pairQ a b) m := by
  have h1 := quadratic_mem α hα p (pairQ a b) (pairQ_norm hab) m (by rw [hm, sum_pairQ_mul])
  have h2 : (X (0, a) + X (0, b) : FockN N) ∈ scrInt α hα p (pairQ a b) m := by
    have h := currentStateN_mem_scrInt α hα p (pairQ a b)
      (fun c => (if c = a then 1 else 0) + if c = b then 1 else 0) m (by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, pairQ, ite_eq_right hab, ite_eq_right hab.symm]
        norm_num)
    simpa [currentStateN, add_smul, Finset.sum_add_distrib] using h
  have h3 := product_mem_intertwined h2 h2 (-1)
  have h4 : ∀ x : FockN N, mode ((ambient α hα N).Y (X (0, a) + X (0, b))) (-1) x =
      X (0, a) * x + X (0, b) * x := by
    intro x
    rw [map_add, mode_add, LinearMap.add_apply, ambient_mode_X, ambient_mode_X,
      oscN_apply_neg N _ _ (by norm_num), oscN_apply_neg N _ _ (by norm_num)]
    rfl
  rw [h4] at h3
  rw [mode_currentStateN_neg_one, currentStateN_pairQ] at h1
  have h5 := Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ (1 / 4 : ℂ) h3)
    (Submodule.smul_mem _ (1 / 4 : ℂ) h1)) (Submodule.smul_mem _ (α / 2) (dN_mem_scrInt α hα h2))
  refine (congrArg (· ∈ scrInt α hα p (pairQ a b) m) ?_).mpr h5
  have h6 : (X (0, a) * (X (0, a) + X (0, b)) + X (0, b) * (X (0, a) + X (0, b)) : FockN N) =
      (X (0, a) * X (0, a) + X (0, b) * X (0, b)) + (2 : ℂ) • (X (0, b) * X (0, a)) := by
    rw [two_smul]
    ring
  have h7 : ((X (0, a) - X (0, b)) * (X (0, a) - X (0, b)) : FockN N) =
      (X (0, a) * X (0, a) + X (0, b) * X (0, b)) - (2 : ℂ) • (X (0, b) * X (0, a)) := by
    rw [two_smul]
    ring
  rw [h6, h7, map_add, map_sub]
  module

/-- The coefficients of the product over the first `L` bosons do not contain the other bosons. -/
theorem pderiv_embN {L : ℕ} (h : L ≤ N) (n : ℕ) {c : Fin N} (hc : L ≤ c.val) (x : FockN L) :
    pderiv (n, c) (DSSln.embN L h x) = 0 := by
  induction x using MvPolynomial.induction_on with
  | C r =>
    rw [DSSln.embN, rename_C, pderiv_C]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul_X x i hx =>
    rw [map_mul, Derivation.leibniz, hx, smul_zero, add_zero,
      show (X i : FockN L) = X (i.1, i.2) from rfl, DSSln.embN_X, pderiv_X_of_ne, smul_zero]
    intro h1
    have h2 := congrArg (fun q : ℕ × Fin N => q.2.val) h1
    have h3 := i.2.isLt
    simp only [Fin.val_castLE] at h2
    omega

theorem pderiv_tseq (α : ℂ) {L : ℕ} (h : L ≤ N) (j n : ℕ) {c : Fin N} (hc : L ≤ c.val) :
    pderiv (n, c) (MiuraStep.tseq (dN N) α (DSSln.bosN N) L j) = 0 := by
  by_cases hj : j ≤ L
  · rw [DSSln.tseq_gen α L h j hj, pderiv_embN h n hc]
  · rw [MiuraStep.tseq_eq_zero_of_lt _ _ _ _ _ (not_le.mp hj), map_zero]

/-- The nonnegative modes of a boson kill the polynomials that do not contain it. -/
theorem oscN_eq_zero {c : Fin N} {x : FockN N} (hx : ∀ n, pderiv (n, c) x = 0) (i : ℕ) :
    oscN N (α + 1) c i x = 0 := by
  rcases i with _ | i
  · rw [Nat.cast_zero, oscN_zero, LinearMap.zero_apply]
  · rw [oscN_apply_pos N _ _ (by positivity), show (((i + 1 : ℕ) : ℤ) - 1).toNat = i by omega, hx,
      smul_zero, smul_zero]

/-- The mode `−1` of the quadratic coefficient multiplies the polynomials that do not contain the
two bosons. -/
theorem mode_pair_neg_one {a b : Fin N} {x : FockN N} (ha : ∀ n, pderiv (n, a) x = 0)
    (hb : ∀ n, pderiv (n, b) x = 0) :
    mode ((ambient α hα N).Y (X (0, b) * X (0, a) + α • dN N (X (0, a)))) (-1) x =
      (X (0, b) * X (0, a) + α • dN N (X (0, a))) * x := by
  have h1 : mode ((ambient α hα N).Y (X (0, b) * X (0, a))) (-1) x =
      X (0, b) * (X (0, a) * x) := by
    obtain ⟨I₀, h⟩ := product_mode (adjointWeakModule (ambient α hα N)) (X (0, b)) (X (0, a)) x
      (-1) (-1)
    have h2 := h (I₀ + 1) (Nat.le_succ _)
    have h3 : mode ((ambient α hα N).Y (X (0, b))) (-1) (X (0, a)) = X (0, b) * X (0, a) := by
      rw [ambient_mode_X, oscN_apply_neg N _ _ (by norm_num)]
      rfl
    rw [h3] at h2
    refine h2.trans ?_
    rw [Finset.sum_eq_single 0]
    · change _ • (mode ((ambient α hα N).Y (X (0, b))) _
          (mode ((ambient α hα N).Y (X (0, a))) _ x) - _ • mode ((ambient α hα N).Y (X (0, a))) _
          (mode ((ambient α hα N).Y (X (0, b))) _ x)) = _
      simp only [ambient_mode_X]
      rw [oscN_eq_zero α hb, map_zero, smul_zero, sub_zero, Nat.cast_zero, sub_zero, add_zero,
        cbz_zero, pow_zero, mul_one, one_smul, oscN_apply_neg N _ _ (by norm_num),
        oscN_apply_neg N _ _ (by norm_num)]
      rfl
    · intro i _ hi
      change _ • (mode ((ambient α hα N).Y (X (0, b))) _
          (mode ((ambient α hα N).Y (X (0, a))) _ x) - _ • mode ((ambient α hα N).Y (X (0, a))) _
          (mode ((ambient α hα N).Y (X (0, b))) _ x)) = _
      simp only [ambient_mode_X]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [oscN_eq_zero α hb, show (-1 : ℤ) + (i.succ : ℕ) = (i : ℕ) by push_cast; ring,
        oscN_eq_zero α ha, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  have h2 : mode ((ambient α hα N).Y (dN N (X (0, a)))) (-1) x = dN N (X (0, a)) * x := by
    have h3 := act_T_covariance (adjointWeakModule (ambient α hα N)) (X (0, a)) (-1) x
    have h4 : (ambient α hα N).L (-1) (X (0, a)) = dN N (X (0, a)) :=
      backgroundChargeVOA_L_neg_one_apply N (α + 1) hα (lam α N) _
    rw [h4] at h3
    refine h3.trans ?_
    change _ • mode ((ambient α hα N).Y (X (0, a))) _ x = _
    rw [ambient_mode_X, oscN_apply_neg N _ _ (by norm_num), dN_X]
    simp
  rw [map_add, map_smul, mode_add, mode_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2,
    add_mul, smul_mul_assoc, mul_assoc]

/-- One step of the product, for a boson that commutes with the vertex operator. -/
theorem tstep_mem {p q : Fin N → ℂ} {m : ℤ} {a : Fin N} (ha : q a = 0) {c : ℕ → FockN N}
    (hc : ∀ j, c j ∈ scrInt α hα p q m) (j : ℕ) :
    MiuraStep.tstep (dN N) α (X (0, a)) c j ∈ scrInt α hα p q m := by
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (X_mul_mem_scrInt α hα ha (hc j)))
    (Submodule.smul_mem _ _ (dN_mem_scrInt α hα (hc j)))
  split_ifs
  · exact Submodule.zero_mem _
  · exact hc _

/-- Two steps of the product, for the two bosons of the vertex operator. -/
theorem tstep_tstep_mem (p : Fin N → ℂ) {a b : Fin N} (hab : a ≠ b) (m : ℤ)
    (hm : (α + 1) * m = p a - p b) {c : ℕ → FockN N}
    (hc : ∀ j, c j ∈ scrInt α hα p (pairQ a b) m) (ha : ∀ j n, pderiv (n, a) (c j) = 0)
    (hb : ∀ j n, pderiv (n, b) (c j) = 0) (j : ℕ) :
    MiuraStep.tstep (dN N) α (X (0, b)) (MiuraStep.tstep (dN N) α (X (0, a)) c) j ∈
      scrInt α hα p (pairQ a b) m := by
  -- the coefficients, with the index shifted down
  set c' : ℕ → FockN N := fun j => if j = 0 then 0 else c (j - 1) with hc'
  set c'' : ℕ → FockN N := fun j => if j = 0 then 0 else c' (j - 1) with hc''
  have h' : ∀ j, c' j ∈ scrInt α hα p (pairQ a b) m := fun j => by
    rw [hc']
    dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact hc _
  have h'' : ∀ j, c'' j ∈ scrInt α hα p (pairQ a b) m := fun j => by
    rw [hc'']
    dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact h' _
  -- the sum of the two bosons commutes with the vertex operator
  have hs : ∀ u ∈ scrInt α hα p (pairQ a b) m,
      (X (0, a) + X (0, b)) * u ∈ scrInt α hα p (pairQ a b) m := by
    intro u hu
    have h := currentStateN_mem_scrInt α hα p (pairQ a b)
      (fun c => (if c = a then 1 else 0) + if c = b then 1 else 0) m (by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, pairQ, ite_eq_right hab, ite_eq_right hab.symm]
        norm_num)
    have h1 := product_mem_intertwined h hu (-1)
    rw [mode_currentStateN_neg_one] at h1
    simpa [currentStateN, add_smul, Finset.sum_add_distrib] using h1
  have hP : (X (0, b) * X (0, a) + α • dN N (X (0, a))) * c j ∈
      scrInt α hα p (pairQ a b) m := by
    have h1 := product_mem_intertwined (pair_mem_scrInt α hα p hab m hm) (hc j) (-1)
    rwa [mode_pair_neg_one α hα (ha j) (hb j)] at h1
  have key : MiuraStep.tstep (dN N) α (X (0, b)) (MiuraStep.tstep (dN N) α (X (0, a)) c) j =
      c'' j + (X (0, a) + X (0, b)) * c' j + (2 * α) • dN N (c' j) +
        (X (0, b) * X (0, a) + α • dN N (X (0, a))) * c j +
        α • ((X (0, a) + X (0, b)) * dN N (c j)) + (α * α) • dN N (dN N (c j)) := by
    have e : ∀ i, MiuraStep.tstep (dN N) α (X (0, a)) c i =
        c' i + X (0, a) * c i + α • dN N (c i) := fun i => rfl
    have e0 : (if j = 0 then 0 else MiuraStep.tstep (dN N) α (X (0, a)) c (j - 1)) =
        c'' j + X (0, a) * c' j + α • dN N (c' j) := by
      rw [hc'', hc']
      dsimp only
      split_ifs with h0 h1
      · simp
      · rw [e, hc']
        dsimp only
        rw [ite_eq_left h1]
      · rw [e, hc']
        dsimp only
        rw [ite_eq_right h1]
    rw [MiuraStep.tstep, e0, e, map_add, map_add, Derivation.leibniz, Derivation.map_smul,
      smul_eq_mul, smul_eq_mul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    rw [mul_assoc, mul_comm (c j) (dN N (X (0, a)))]
    module
  rw [key]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (h'' j) (hs _ (h' j)))
      (Submodule.smul_mem _ _ (dN_mem_scrInt α hα (h' j)))) hP)
        (Submodule.smul_mem _ _ (hs _ (dN_mem_scrInt α hα (hc j)))))
          (Submodule.smul_mem _ _ (dN_mem_scrInt α hα (dN_mem_scrInt α hα (hc j))))

/-- The coefficients of the product over the first `L` bosons commute with the vertex operator,
unless `L` separates the two bosons. -/
theorem tseq_mem_scrInt (p : Fin N → ℂ) {a b : Fin N} (hab : b.val = a.val + 1) (m : ℤ)
    (hm : (α + 1) * m = p a - p b) (L : ℕ) (hL : L ≤ N) (hL' : L ≠ a.val + 1) (j : ℕ) :
    MiuraStep.tseq (dN N) α (DSSln.bosN N) L j ∈ scrInt α hα p (pairQ a b) m := by
  have hne : a ≠ b := fun h => by
    rw [h] at hab
    omega
  induction L using Nat.strong_induction_on generalizing j with
  | _ L ih =>
  rcases L with _ | L
  · rw [MiuraStep.tseq_zero]
    split_ifs
    · exact vacuum_mem_intertwined _ _ _
    · exact Submodule.zero_mem _
  · by_cases h1 : L = a.val + 1
    · subst h1
      have h2 : ∀ L, MiuraStep.tseq (dN N) α (DSSln.bosN N) (L + 1) = MiuraStep.tstep (dN N) α
          (DSSln.bosN N L) (MiuraStep.tseq (dN N) α (DSSln.bosN N) L) := fun L => rfl
      have h3 : DSSln.bosN N (a.val + 1) = X (0, b) := by
        rw [DSSln.bosN, dite_eq_left (by omega)]
        congr 2
        exact Fin.ext hab.symm
      have h4 : DSSln.bosN N a.val = X (0, a) := by
        rw [DSSln.bosN, dite_eq_left a.isLt]
      rw [h2, h2, h3, h4]
      refine tstep_tstep_mem α hα p hne m hm (fun j => ih a.val (by omega) (by omega) (by omega) j)
        (fun j n => pderiv_tseq α (by omega) j n le_rfl)
        (fun j n => pderiv_tseq α (by omega) j n (by omega)) j
    · rw [MiuraStep.tseq_succ, DSSln.bosN, dite_eq_left (by omega : L < N)]
      refine tstep_mem α hα ?_ (fun j => ih L (Nat.lt_succ_self L) (by omega) h1 j) j
      rw [pairQ, ite_eq_right (fun h => hL' (by rw [← h])), ite_eq_right (fun h => h1 (by
        rw [← hab, ← h])), sub_zero]

/-- **The Miura generators commute with the screening operators.** -/
theorem gen_mem_scrInt (p : Fin N → ℂ) {a b : Fin N} (hab : b.val = a.val + 1) (m : ℤ)
    (hm : (α + 1) * m = p a - p b) (r : ℕ) : gen α N r ∈ scrInt α hα p (pairQ a b) m := by
  by_cases hr : r ≤ N
  · have h1 := tseq_mem_scrInt α hα p hab m hm N le_rfl (by omega) (N - r)
    rwa [DSSln.tseq_gen α N le_rfl (N - r) (Nat.sub_le _ _), DSSln.embN_self,
      Nat.sub_sub_self hr] at h1
  · rw [gen_eq_zero_of_lt α N r (not_le.mp hr)]
    exact Submodule.zero_mem _

/-! ## §5  The algebra `W_N` -/

/-- The spaces of `W_N` at equal parameters are equal. -/
theorem wSubmodule_congr {α α' : ℂ} (h : α' = α) (hα : α + 1 ≠ 0) (hα' : α' + 1 ≠ 0) (N : ℕ) :
    wSubmodule α hα N = wSubmodule α' hα' N := by
  subst h
  rfl

/-- **A criterion for containing `W_N`**: a space of states that contains the vacuum and the
coefficients of the product over the bosons without their sum, and is closed under all products,
contains the space of `W_N`. -/
theorem wSubmodule_le_of_tseq (n : ℕ) {S : Submodule ℂ (FockN (n + 2))}
    (h1 : (1 : FockN (n + 2)) ∈ S)
    (hS : ∀ u ∈ S, ∀ v ∈ S, ∀ k : ℤ, mode ((ambient α hα (n + 2)).Y u) k v ∈ S)
    (hu : ∀ j, MiuraStep.tseq (dN (n + 2)) α DSSln.ybos (n + 2) j ∈ S) :
    wSubmodule α hα (n + 2) ≤ S := by
  obtain ⟨ℓ, rfl, hℓ⟩ := DSSln.exists_level α hα n
  rw [DSSln.wSubmodule_eq_imS n ℓ hℓ, DSSln.Data.imS, Submodule.map_le_iff_le_comap,
    DSSln.Data.wSpan, Submodule.span_le]
  rintro _ ⟨ω, rfl⟩
  change (DSSln.dsData n ℓ hℓ).miura _ ((DSSln.dsData n ℓ hℓ).wState ω) ∈ S
  rw [(DSSln.dsData n ℓ hℓ).miura_wState (DSSln.dsData_free n ℓ hℓ) hα ω]
  induction DSSln.wordOf ω with
  | nil => exact h1
  | cons a w ih =>
    refine hS _ ?_ _ ih _
    rw [DSSln.Data.uGen, (DSSln.dsData n ℓ hℓ).miura_Wgen]
    exact hu _

/-- The mode `−1` of a boson without the sum of the bosons multiplies by it. -/
theorem mode_ybos_neg_one (a : ℕ) (v : FockN N) :
    mode ((ambient α hα N).Y (DSSln.ybos a)) (-1) v = DSSln.ybos a * v := by
  rw [DSSln.ybos]
  split_ifs with h
  · exact mode_currentStateN_neg_one α hα _ v
  · rw [map_zero, mode_zero, LinearMap.zero_apply, zero_mul]

/-- The mode `−2` on the vacuum is the translation. -/
theorem mode_neg_two_one (v : FockN N) :
    mode ((ambient α hα N).Y v) (-2) (1 : FockN N) = dN N v := by
  have h3 := NPCalc.T_eq (Sl2CosetConcrete.voaTranslation (ambient α hα N)) v
  exact h3.symm.trans (backgroundChargeVOA_L_neg_one_apply N (α + 1) hα _ v)

/-- **The criterion for the currents**: a space of states that is closed under all products and
contains the vacuum and the currents orthogonal to the sum of the bosons contains `W_N`. -/
theorem wSubmodule_le_of_currents (n : ℕ) {S : Submodule ℂ (FockN (n + 2))}
    (h1 : (1 : FockN (n + 2)) ∈ S)
    (hS : ∀ u ∈ S, ∀ v ∈ S, ∀ k : ℤ, mode ((ambient α hα (n + 2)).Y u) k v ∈ S)
    (hcur : ∀ θ : Fin (n + 2) → ℂ, ∑ a, θ a = 0 → currentStateN (n + 2) θ ∈ S) :
    wSubmodule α hα (n + 2) ≤ S := by
  have hy : ∀ a, (DSSln.ybos a : FockN (n + 2)) ∈ S := by
    intro a
    rw [DSSln.ybos]
    split_ifs with h
    · exact hcur _ (DSSln.sum_theta_snd _)
    · exact Submodule.zero_mem _
  have hmul : ∀ a, ∀ v ∈ S, (DSSln.ybos a : FockN (n + 2)) * v ∈ S := fun a v hv =>
    mode_ybos_neg_one α hα a v ▸ hS _ (hy a) _ hv (-1)
  have hT : ∀ v ∈ S, dN (n + 2) v ∈ S := fun v hv =>
    mode_neg_two_one α hα v ▸ hS _ hv _ h1 (-2)
  have key : ∀ L j, MiuraStep.tseq (dN (n + 2)) α DSSln.ybos L j ∈ S := by
    intro L
    induction L with
    | zero =>
      intro j
      rw [MiuraStep.tseq_zero]
      split_ifs
      · exact h1
      · exact Submodule.zero_mem _
    | succ L ih =>
      intro j
      rw [MiuraStep.tseq_succ]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (hmul _ _ (ih j)))
        (Submodule.smul_mem _ _ (hT _ (ih j)))
      split_ifs
      · exact Submodule.zero_mem _
      · exact ih _
  exact wSubmodule_le_of_tseq α hα n h1 hS (key (n + 2))

/-- The criterion for the Miura generators. -/
theorem wSubmodule_le_of_gen (n : ℕ) {S : Submodule ℂ (FockN (n + 2))}
    (h1 : (1 : FockN (n + 2)) ∈ S)
    (hS : ∀ u ∈ S, ∀ v ∈ S, ∀ k : ℤ, mode ((ambient α hα (n + 2)).Y u) k v ∈ S)
    (hgen : ∀ r, gen α (n + 2) r ∈ S) : wSubmodule α hα (n + 2) ≤ S := by
  refine wSubmodule_le_of_tseq α hα n h1 hS fun j => ?_
  rw [DSSln.tseq_ybos_eq]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_comm]
  exact sumMapN_mul_mem (n + 2) _ hα (fun m y hy => hS _ (hgen 1) _ hy _) _ (hgen _)

/-- **The screening operators commute with `W_N`.**  Let `b = a + 1` and let `m = (p_a − p_b)/κ` be
an integer.  The mode `V₍ₘ₎` of the vertex operator of charge `q = e_a − e_b`, as a map from the
Fock module of momentum `p` to that of momentum `p + q`, commutes with all modes of all states of
`W_N`. -/
theorem screening_intertwines (n : ℕ) (p : Fin (n + 2) → ℂ) {a b : Fin (n + 2)}
    (hab : b.val = a.val + 1) (m : ℤ) (hm : (α + 1) * m = p a - p b) {u : FockN (n + 2)}
    (hu : u ∈ wSubmodule α hα (n + 2)) (k : ℤ) (x : FockN (n + 2)) :
    vop (pairQ a b) (α + 1)⁻¹ m (mode ((fock α hα p).YM u) k x) =
      mode ((fock α hα (p + pairQ a b)).YM u) k (vop (pairQ a b) (α + 1)⁻¹ m x) :=
  wSubmodule_le_of_gen α hα n (vacuum_mem_intertwined _ _ _)
    (fun _ hu _ hv k => product_mem_intertwined hu hv k)
    (gen_mem_scrInt α hα p hab m hm) hu k x

end

end VOA.Miura
