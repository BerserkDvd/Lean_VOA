/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeCharge

/-!
# A rank-independent proof of nilpotency

The anomaly is tested by contracting with b. Once the total level is zero,
every such contraction vanishes. Positive ghost number then detects both
the total-current invariance of the BRST state and its zero self-product.
-/

namespace VOA.AffineGeneral
open ComplexFermion Sl2SemiInfinite
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
  {e : Module.Basis ι ℂ 𝔤} {F : Family ι W}
namespace Gauge
variable (A : Gauge e F)
local notation "b" => F.ψ
local notation "c" => F.χ
local notation "J" => adjointGhost e F
local notation "f" => structureConstant e
local notation "Y" => W.Y

private theorem b_total_q (a i : ι) (n m : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    mode (Y (b i)) m (mode (Y (A.total a)) n A.q) = 0 := by
  have e := F.translation.mode_commutator_two (F.odd i 0) (A.total_even a)
    (fun j hj => by rw [A.b_total i a j (by omega), ite_eq_right (by omega)]) m n
  rw [koszul_zero_right, one_smul, A.b_total i a 0 le_rfl, A.b_total i a 1 (by omega),
    ite_eq_left rfl, ite_eq_right one_ne_zero, map_zero, mode_zero, smul_zero, add_zero,
    map_neg, mode_neg] at e
  have t := LinearMap.congr_fun e A.q
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply,
    A.b_q i m hm, Family.mode_sum] at t
  simp only [map_smul, mode_smul, LinearMap.smul_apply, A.b_q _ (m+n) (by omega)] at t
  rw [sub_eq_iff_eq_add.mp t]
  by_cases h : m = 0
  · subst m
    by_cases hn' : n = 0
    · subst n
      simp only [zero_add, ite_true, A.total_simple, neg_add_cancel]
    · simpa [hn'] using A.total_positive a i n (by omega)
  · simp [h, show m + n ≠ 0 by omega]

/-- All singular products of the total current with the charge vanish. -/
theorem total_q (a : ι) (n : ℤ) (hn : 0 ≤ n) :
    mode (Y (A.total a)) n A.q = 0 := by
  have hw := W.grading_mode _ (A.total_wt a) _ A.weight n
  rw [show 1 + 1 - (n : ℂ) - 1 = ((1 - n : ℤ) : ℂ) by push_cast; ring] at hw
  by_cases hh : 0 ≤ 1 - n
  · obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le hh
    rw [hr, Int.cast_natCast] at hw
    apply F.detect A.nonneg r 0 _ hw _ (fun i m hm => A.b_total_q a i n m hn hm)
    rw [F.number_derivation (A.total_even a), A.total_neutral, A.degree, map_zero,
      mode_zero, LinearMap.zero_apply, zero_add, Nat.cast_zero, zero_add, one_smul]
  · rw [A.nonneg _ (by omega)] at hw
    exact hw

theorem total_comm (a : ι) (n : ℤ) :
    mode (Y (A.total a)) n * A.Q = A.Q * mode (Y (A.total a)) n := by
  have e := F.translation.mode_commutator_bound (A.total_even a) A.odd 0
    (fun j _ => A.total_q a j (by omega)) n 0
  simp only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty,
    sub_eq_zero] at e
  exact e

theorem Q_total (a : ι) : A.Q (A.total a) = 0 := by
  have e := LinearMap.congr_fun (A.total_comm a (-1)) W.vacuum
  rw [Module.End.mul_apply, Module.End.mul_apply, Q, (W.creation _).2 0 le_rfl,
    map_zero, (W.creation _).1] at e
  exact e.symm

theorem Q_wt (w : ℂ) (x : V) (hx : x ∈ W.grading w) : A.Q x ∈ W.grading w := by
  have h := W.grading_mode _ A.weight _ hx 0
  rw [show 1 + w - ((0 : ℤ) : ℂ) - 1 = w by push_cast; ring] at h
  exact h

theorem number_Q (x : V) : F.number (A.Q x) = A.Q x + A.Q (F.number x) := by
  rw [Q, F.number_derivation A.odd, A.degree]

/-- The actual residue on its own BRST state vanishes. -/
theorem Q_q : A.Q A.q = 0 := by
  apply F.detect A.nonneg 1 1 _ (by rw [Nat.cast_one]; exact A.Q_wt 1 _ A.weight)
  · rw [A.number_Q, A.degree, Nat.cast_one, add_smul, one_smul]
  · intro i m hm
    have e := LinearMap.congr_fun (A.cartan i m) A.q
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      A.b_q i m hm, A.total_q i m hm] at e
    split at e
    · rwa [A.Q_total, add_zero] at e
    · rwa [map_zero, add_zero] at e

theorem Q_sq : A.Q * A.Q = 0 := by
  have e := F.translation.zero_mode_commutator A.odd A.odd 0
  rw [koszul_one_one, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ,
    show mode (Y A.q) 0 A.q = 0 from A.Q_q, map_zero,
    mode_zero] at e
  exact (smul_eq_zero.mp e).resolve_left two_ne_zero

end Gauge
end
end VOA.AffineGeneral
