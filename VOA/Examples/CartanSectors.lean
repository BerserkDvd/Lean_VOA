/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CartanGround

/-!
# Multiplicities of level-one type A Cartan weights

Freeze successive oscillator modes. The next annihilator is surjective
onto the lower grade, with kernel obtained by freezing that mode too.
This extends the two-colour recurrence to any number of colours.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents OscillatorTowers
noncomputable section

variable {r : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (V : VertexOperatorAlgebra M) (B : VacuumCurrents (form (Fin (r + 1))) 1 V.vacuum)
local notation "Idx" => Fin (r + 1)
local notation "Wt" => Fin (r + 1) → ℤ

namespace CartanModel

def H (i : Fin r) := axis i.castSucc
def K (i : Fin r) := axis i.castSucc - axis (Fin.last r)

theorem H_comm (i j : Fin r) : ⁅H i,H j⁆ = 0 := axis_comm _ _

theorem K_comm (i j : Fin r) : ⁅H i,K j⁆ = 0 := by
  simp [H, K, lie_sub, axis_comm]

theorem dual_pair (i j : Fin r) : form Idx (H i) (K j) = if i = j then 1 else 0 := by
  simp [H, K, axis_pair, eq_comm]

private theorem all_axes (v : M) (m : ℤ) (h : ∀ i, B.op m (H i) v = 0)
    (j : Idx) : B.op m (axis j) v = 0 := by
  cases j using Fin.lastCases
  · have e := congrArg (fun x => B.op m x v) (axis_sum (n := r+1))
    simp only [Fin.sum_univ_castSucc, map_add, map_sum, LinearMap.add_apply,
      LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at e
    change (∑ i : Fin r, B.op m (H i) v) + _ = _ at e
    simpa only [h, Finset.sum_const_zero, zero_add] using e
  · exact h _

/-- Impose the first s i positive-mode conditions for each colour i. -/
def frozen (w : Wt) (d : ℤ) (s : Fin r → ℕ) : Submodule ℂ M where
  carrier := {v | v ∈ sector V B w d ∧
    ∀ i (m : ℕ), m < s i → B.op (↑m+1) (H i) v = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, p⟩ ⟨hv, q⟩
    exact ⟨Submodule.add_mem _ hu hv, fun i m h => by rw [map_add, p i m h, q i m h, add_zero]⟩
  smul_mem' := by
    rintro c v ⟨hv, p⟩
    exact ⟨Submodule.smul_mem _ _ hv, fun i m h => by rw [map_smul, p i m h, smul_zero]⟩

instance frozen_finite (w : Wt) (d : ℤ) (s : Fin r → ℕ) :
    FiniteDimensional ℂ (frozen V B w d s) :=
  Submodule.finiteDimensional_of_le
    (show frozen V B w d s ≤ sector V B w d from fun _ h => h.1)

variable {V B} (C : CartanModel V B) {w : Fin (r + 1) → ℤ} {d : ℤ} {v : M} {s : Fin r → ℕ}

include C

theorem lower (i : Fin r) (n : ℤ) (hn : 0 < n) (h : v ∈ frozen V B w d s) :
    B.op n (H i) v ∈ frozen V B w (d-n) s := by
  refine ⟨C.neutral_shift _ _ (fun j => axis_comm j _) h.1, ?_⟩
  intro j m hm
  rw [B.comm, h.2 j m hm, H_comm, ite_eq_right (by omega)]
  simp

theorem raise (i : Fin r) (n : ℤ) (hs : (s i : ℤ) < n)
    (h : v ∈ frozen V B w d s) :
    B.op (-n) (K i) v ∈ frozen V B w (d+n) s := by
  rw [← sub_neg_eq_add]
  refine ⟨C.neutral_shift _ _ (fun j => by simp [K, lie_sub, axis_comm]) h.1, ?_⟩
  intro j m hm
  rw [B.comm, h.2 j m hm, K_comm, dual_pair]
  by_cases he : j = i
  · subst j
    rw [ite_eq_right (show (m : ℤ) + 1 + -n ≠ 0 by omega)]
    simp
  · simp [he]

omit C in
theorem oscillator_comm (B : VacuumCurrents (form (Fin (r + 1))) 1 V.vacuum)
    (i : Fin r) (n : ℤ) (v : M) :
    B.op n (H i) (B.op (-n) (K i) v) =
      B.op (-n) (K i) (B.op n (H i) v) + (n : ℂ) • v := by
  rw [B.comm, K_comm, dual_pair]
  simp

/-- The annihilation-creation product has no nonpositive integral
multiple of the frequency as an eigenvalue. -/
theorem positive_product (i : Fin r) (n : ℤ) (hn : 0 < n)
    {d : ℤ} {v : M} (hv : v ∈ sector V B w d) (t : ℕ)
    (hr : B.op n (H i) (B.op (-n) (K i) v) = (-(t : ℂ) * n) • v) :
    v = 0 := by
  by_cases hd : d < groundEnergy w
  · exact C.below hv hd
  have e : B.op (-n) (K i) (B.op n (H i) v) = (-((t : ℂ)+1) * n) • v := by
    rw [oscillator_comm] at hr
    rw [eq_sub_of_add_eq hr]
    module
  have hu := C.neutral_shift (H i) n (fun j => axis_comm j _) hv
  have hz : B.op n (H i) v = 0 := positive_product i n hn hu (t+1) (by
    rw [e, map_smul, Nat.cast_add, Nat.cast_one])
  rw [hz, map_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (mul_ne_zero
    (neg_ne_zero.mpr (by exact_mod_cast (Nat.succ_ne_zero t)))
    (by exact_mod_cast hn.ne'))
termination_by (d - groundEnergy w + 1).toNat
decreasing_by omega

/-- Exact dimension recurrence obtained from one annihilation mode. -/
theorem recurrence (w : Wt) (d : ℤ) (s : Fin r → ℕ) (i : Fin r) :
    Module.finrank ℂ (frozen V B w d s) =
      Module.finrank ℂ (frozen V B w (d - (↑(s i)+1)) s) +
      Module.finrank ℂ (frozen V B w d (advance s i)) := by
  let n : ℤ := ↑(s i)+1
  have hn : 0 < n := by unfold n; omega
  let S := frozen V B w d s
  let T := frozen V B w (d-n) s
  let f : S →ₗ[ℂ] T := (B.op n (H i)).restrict (fun _ h => C.lower i n hn h)
  let g : T →ₗ[ℂ] S := (B.op (-n) (K i)).restrict (by
    intro v hv
    have e := C.raise i n (by unfold n; omega) hv
    rwa [sub_add_cancel] at e)
  have inj : Function.Injective (f.comp g) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    apply C.positive_product i n hn v.property.1 0
    simpa only [Nat.cast_zero, neg_zero, zero_mul, zero_smul] using
      (show B.op n (H i) (B.op (-n) (K i) v.val) = 0 from congrArg Subtype.val hv)
  have onto : Function.Surjective f := by
    intro v
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective inj v
    exact ⟨g w, hw⟩
  have hk : (LinearMap.ker f).map S.subtype = frozen V B w d (advance s i) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.property.1, ?_⟩
      intro j m hm
      by_cases he : j = i ∧ m = s i
      · obtain ⟨rfl, rfl⟩ := he
        exact congrArg Subtype.val (LinearMap.mem_ker.mp hw)
      · exact w.property.2 j m (by unfold advance at hm; split at hm <;> grind)
    · rintro ⟨hv, h⟩
      have hs : v ∈ S := ⟨hv, fun j m hm => h j m (by unfold advance; split <;> omega)⟩
      exact ⟨⟨v, hs⟩, LinearMap.mem_ker.mpr (Subtype.ext (h i (s i) (by simp [advance]))), rfl⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top,
    ← Submodule.finrank_map_subtype_eq S, hk] at h
  exact h.symm

theorem frozen_ground (w : Wt) (s : Fin r → ℕ) :
    frozen V B w (groundEnergy w) s = sector V B w (groundEnergy w) := by
  refine le_antisymm (fun _ h => h.1) ?_
  intro v h
  exact ⟨h, fun i m _ => C.below (C.neutral_shift (H i) _ (fun j => axis_comm j _) h)
    (by omega)⟩

theorem frozen_base (w : Wt) (hw : ∑ i, w i = 0) (d : ℕ) (s : Fin r → ℕ) (hs : ∀ i, d ≤ s i) :
    (Module.finrank ℂ (frozen V B w (groundEnergy w + d) s) : ℤ) =
      if d = 0 then 1 else 0 := by
  split
  next hd =>
    subst d
    rw [Nat.cast_zero, add_zero, C.frozen_ground, C.ground w hw, Nat.cast_one]
  next hd =>
    have e : frozen V B w (groundEnergy w + d) s = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      by_contra hne
      have ann (i : Fin r) (n : ℤ) (hn : 0 < n) : B.op n (H i) x = 0 := by
        by_cases hn' : (d : ℤ) < n
        · exact C.below (C.lower i n hn hx).1 (by omega)
        rw [show n = ↑(n-1).toNat + 1 by omega]
        exact hx.2 i _ (by have := hs i; omega)
      have he := C.primary hx.1 (fun i m hm =>
        all_axes V B x m (fun j => ann j m hm) i) hne
      unfold groundEnergy at he
      omega
    rw [e, finrank_bot, Nat.cast_zero]

open PowerSeries QSeries QSeries.JTP

/-- The actual multiplicity at energy d above any momentum ground state
is the rank-r oscillator coefficient, with no integrability or character hypothesis. -/
theorem sector_dimension (w : Wt) (hw : ∑ i, w i = 0) (d : ℕ) :
    (Module.finrank ℂ (sector V B w (groundEnergy w + d)) : ℤ) =
      coeff d (reciprocalEuler ^ r : PowerSeries ℤ) := by
  let f (n : ℕ) (s : Fin r → ℕ) : ℤ := Module.finrank ℂ (frozen V B w (groundEnergy w + n) s)
  have step (n : ℕ) (s : Fin r → ℕ) (i : Fin r) (hi : s i < n) :
      f n s = f (n - (s i + 1)) s + f n (advance s i) := by
    unfold f
    rw [C.recurrence w _ s i, Nat.cast_add, show
      groundEnergy w + n - (↑(s i) + 1) = groundEnergy w + ↑(n - (s i + 1)) by omega]
  have h := of_recurrence f step (C.frozen_base w hw) d (fun _ => 0)
  have e : frozen V B w (groundEnergy w + d) (fun _ => 0) =
      sector V B w (groundEnergy w + d) :=
    le_antisymm (fun _ hv => hv.1) (fun _ hv => ⟨hv, fun i m hm => (Nat.not_lt_zero m hm).elim⟩)
  unfold f at h
  rw [e] at h
  simpa using h

end CartanModel

end
end VOA.AffineGeneral.MatrixCurrent
