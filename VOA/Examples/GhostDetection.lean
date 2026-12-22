/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.FermionCurrents
import VOA.Examples.Sl2SemiInfiniteNormalOrder

/-!
# Detecting positive ghost number with antighost modes

For a charged family in a larger superalgebra, nonnegative b modes separate
states of positive ghost number. The argument uses the actual trace current,
normal ordering and the absence of negative integral weights. No Fock
generation is needed.
-/

namespace VOA.ComplexFermion.Family
open Sl2SemiInfinite
open Module (End)
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : SuperVertexAlgebra V} (F : Family ι W)

/-- Ghost number, with c of degree +1 and b of degree -1. -/
def number : End ℂ V := -F.charge 0

theorem number_ψ (i : ι) : F.number (F.ψ i) = -F.ψ i := by
  change -(mode (W.Y (F.state 1)) 0 (F.ψ i)) = _
  rw [F.act_ψ _ _ _ le_rfl]
  simp [Matrix.one_apply]

theorem number_χ (i : ι) : F.number (F.χ i) = F.χ i := by
  change -(mode (W.Y (F.state 1)) 0 (F.χ i)) = _
  rw [F.act_χ _ _ _ le_rfl]
  simp [Matrix.one_apply]

theorem number_derivation {p : ZMod 2} {x : V} (hx : x ∈ W.parity p) (m : ℤ) (y : V) :
    F.number (mode (W.Y x) m y) =
      mode (W.Y (F.number x)) m y + mode (W.Y x) m (F.number y) := by
  have e := LinearMap.congr_fun (F.translation.zero_mode_commutator (F.even 1) hx m) y
  simp only [koszul_zero_left, one_smul, LinearMap.sub_apply, Module.End.mul_apply] at e
  change -(mode (W.Y (F.state 1)) 0 _) = mode (W.Y (-(mode (W.Y (F.state 1)) 0 x))) m y +
    mode (W.Y x) m (-(mode (W.Y (F.state 1)) 0 y))
  rw [map_neg, mode_neg, LinearMap.neg_apply, map_neg, ← e]
  abel

/-- Evaluation as a linear map in the first state. -/
def atMode (W : SuperVertexAlgebra V) (m : ℤ) (x : V) : V →ₗ[ℂ] V where
  toFun y := mode (W.Y y) m x
  map_add' := by intros; rw [map_add, mode_add]; rfl
  map_smul' := by intros; rw [map_smul, mode_smul]; rfl

omit [DecidableEq ι] in
theorem mode_sum (W : SuperVertexAlgebra V) (f : ι → V) (m : ℤ) (x : V) :
    mode (W.Y (∑ i, f i)) m x = ∑ i, mode (W.Y (f i)) m x :=
  map_sum (atMode W m x) f _

theorem number_zero (x : V)
    (hb : ∀ i m, 0 ≤ m → mode (W.Y (F.ψ i)) m x = 0)
    (hc : ∀ i m, 0 ≤ m → mode (W.Y (F.χ i)) m x = 0) : F.number x = 0 := by
  have e : F.state 1 = ∑ i, mode (W.Y (F.ψ i)) (-1) (F.χ i) := by
    change (∑ i, ∑ j, (1 : Matrix ι ι ℂ) i j • mode (W.Y (F.ψ i)) (-1) (F.χ j)) = _
    simp [Matrix.one_apply]
  change -(mode (W.Y (F.state 1)) 0 x) = 0
  rw [e, mode_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  change mode (W.Y (mode (W.Y (F.gen i 0)) (-1) (F.gen i 1))) 0 x = 0
  rw [F.translation.normal_product_mode (F.odd i 0) (F.odd i 1)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  rw [normalOrderedε_apply]
  split
  · rw [Module.End.mul_apply]
    have t := hc i m (by omega)
    rw [mode_apply] at t
    rw [show (-(0 : ℤ) - 1 - m) = -m - 1 by omega, t, map_zero]
  · rw [LinearMap.smul_apply, Module.End.mul_apply]
    have t := hb i (-m-1) (by omega)
    rw [mode_apply, show -(-m-1)-1 = m by omega] at t
    rw [t, map_zero, smul_zero]

theorem detect (hW : ∀ n : ℤ, n < 0 → W.grading n = ⊥)
    (n d : ℕ) (x : V) (hx : x ∈ W.grading n)
    (hd : F.number x = ((d : ℂ) + 1) • x)
    (hb : ∀ i m, 0 ≤ m → mode (W.Y (F.ψ i)) m x = 0) : x = 0 := by
  induction n using Nat.strong_induction_on generalizing d x with
  | h n ih =>
    have hc (i : ι) (m : ℤ) (hm : 0 ≤ m) : mode (W.Y (F.χ i)) m x = 0 := by
      have hw : F.χ i ∈ W.grading 0 := F.weight i 1
      have he := W.grading_mode _ hw _ hx m
      rw [show 0 + (n : ℂ) - m - 1 = ((n - m - 1 : ℤ) : ℂ) by push_cast; ring] at he
      by_cases h : 0 ≤ (n : ℤ) - m - 1
      · obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le h
        rw [hr, Int.cast_natCast] at he
        apply ih r (by omega) (d+1) _ he
        · rw [F.number_derivation (F.odd i 1), F.number_χ, hd, map_smul]
          push_cast
          module
        · intro j k hk
          have e := LinearMap.congr_fun (F.car j i 0 1 k m) x
          rw [ite_eq_right (by omega), LinearMap.add_apply, Module.End.mul_apply,
            Module.End.mul_apply, hb j k hk, map_zero, add_zero] at e
          exact e
      · rw [hW _ (by omega)] at he
        exact he
    rw [F.number_zero x hb hc] at hd
    exact (smul_eq_zero.mp hd.symm).resolve_left (by
      rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end
end VOA.ComplexFermion.Family
