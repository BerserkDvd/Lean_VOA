/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3Momentum

/-!
# Counting the oscillator excitations in each affine Cartan sector

The next positive mode maps onto the lower grade. Its kernel imposes
one additional annihilation condition. This gives the oscillator
recurrence without having to construct a basis of the Fock space.
-/

namespace VOA.Sl3CubicCoset
open AffineGeneral AffineGeneral.VacuumCurrents AffineSl3
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  (V : VertexOperatorAlgebra M) (B : VacuumCurrents form 1 V.vacuum)
open OscillatorTowers
namespace CartanModel

def H (i : Fin 2) : Sl3 := ![h1,h2] i
def K (i : Fin 2) : Sl3 := ![dualGenerator 6, dualGenerator 7] i

theorem H_comm (i j : Fin 2) : ⁅H i,H j⁆ = 0 := by
  fin_cases i <;> fin_cases j <;> simp [H, h12, h21]

theorem K_comm (i j : Fin 2) : ⁅H i,K j⁆ = 0 := by
  fin_cases i <;> fin_cases j <;> simp [H, K, dualGenerator, lie_smul, h12, h21]

theorem dual_pair (i j : Fin 2) : form (H i) (K j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  · exact generator_dual 6 6
  · exact generator_dual 6 7
  · exact generator_dual 7 6
  · exact generator_dual 7 7

/-- Impose the first s i positive-mode conditions for each colour i. -/
def frozen (a b d : ℤ) (s : Fin 2 → ℕ) : Submodule ℂ M where
  carrier := {v | v ∈ sectorSpace V B a b d ∧
    ∀ i (m : ℕ), m < s i → B.op (↑m+1) (H i) v = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, p⟩ ⟨hv, q⟩
    exact ⟨Submodule.add_mem _ hu hv, fun i m h => by rw [map_add, p i m h, q i m h, add_zero]⟩
  smul_mem' := by
    rintro c v ⟨hv, p⟩
    exact ⟨Submodule.smul_mem _ _ hv, fun i m h => by rw [map_smul, p i m h, smul_zero]⟩

instance frozen_finite (a b d : ℤ) (s : Fin 2 → ℕ) :
    FiniteDimensional ℂ (frozen V B a b d s) :=
  Submodule.finiteDimensional_of_le
    (show frozen V B a b d s ≤ sectorSpace V B a b d from fun _ h => h.1)

variable {V B} (C : CartanModel V B) {a b d : ℤ} {v : M} {s : Fin 2 → ℕ}

include C

theorem lower (i : Fin 2) (n : ℤ) (hn : 0 < n) (h : v ∈ frozen V B a b d s) :
    B.op n (H i) v ∈ frozen V B a b (d-n) s := by
  refine ⟨C.neutral_shift _ _ (H_comm 0 i) (H_comm 1 i) h.1, ?_⟩
  intro j m hm
  rw [B.comm, h.2 j m hm, H_comm, ite_eq_right (by omega)]
  simp

theorem raise (i : Fin 2) (n : ℤ) (hs : (s i : ℤ) < n)
    (h : v ∈ frozen V B a b d s) :
    B.op (-n) (K i) v ∈ frozen V B a b (d+n) s := by
  rw [← sub_neg_eq_add]
  refine ⟨C.neutral_shift _ _ (K_comm 0 i) (K_comm 1 i) h.1, ?_⟩
  intro j m hm
  rw [B.comm, h.2 j m hm, K_comm, dual_pair]
  by_cases he : j = i
  · subst j
    rw [ite_eq_right (show (m : ℤ) + 1 + -n ≠ 0 by omega)]
    simp
  · simp [he]

omit C in
theorem oscillator_comm (B : VacuumCurrents form 1 V.vacuum) (i : Fin 2) (n : ℤ) (v : M) :
    B.op n (H i) (B.op (-n) (K i) v) =
      B.op (-n) (K i) (B.op n (H i) v) + (n : ℂ) • v := by
  rw [B.comm, K_comm, dual_pair]
  simp

/-- The annihilation-creation product has no nonpositive integral
multiple of the frequency as an eigenvalue. -/
theorem positive_product (i : Fin 2) (n : ℤ) (hn : 0 < n)
    {d : ℤ} {v : M} (hv : v ∈ sectorSpace V B a b d) (r : ℕ)
    (hr : B.op n (H i) (B.op (-n) (K i) v) = (-(r : ℂ) * n) • v) :
    v = 0 := by
  by_cases hd : d < energy a b
  · exact C.below hv hd
  have e : B.op (-n) (K i) (B.op n (H i) v) = (-((r : ℂ)+1) * n) • v := by
    rw [oscillator_comm] at hr
    rw [eq_sub_of_add_eq hr]
    module
  have hu := C.neutral_shift (H i) n (H_comm 0 i) (H_comm 1 i) hv
  have hz : B.op n (H i) v = 0 := positive_product i n hn hu (r+1) (by
    rw [e, map_smul, Nat.cast_add, Nat.cast_one])
  rw [hz, map_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (mul_ne_zero
    (neg_ne_zero.mpr (by exact_mod_cast (Nat.succ_ne_zero r)))
    (by exact_mod_cast hn.ne'))
termination_by (d - energy a b + 1).toNat
decreasing_by omega


/-- Exact dimension recurrence obtained from one annihilation mode. -/
theorem recurrence (a b d : ℤ) (s : Fin 2 → ℕ) (i : Fin 2) :
    Module.finrank ℂ (frozen V B a b d s) =
      Module.finrank ℂ (frozen V B a b (d - (↑(s i)+1)) s) +
      Module.finrank ℂ (frozen V B a b d (advance s i)) := by
  let n : ℤ := ↑(s i)+1
  have hn : 0 < n := by unfold n; omega
  let S := frozen V B a b d s
  let T := frozen V B a b (d-n) s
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
  have hk : (LinearMap.ker f).map S.subtype = frozen V B a b d (advance s i) := by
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


theorem frozen_ground (a b : ℤ) (s : Fin 2 → ℕ) :
    frozen V B a b (energy a b) s = sectorSpace V B a b (energy a b) := by
  refine le_antisymm (fun _ h => h.1) ?_
  intro v h
  exact ⟨h, fun i m _ => C.below (C.neutral_shift (H i) _ (H_comm 0 i) (H_comm 1 i) h)
    (by omega)⟩

theorem frozen_base (a b : ℤ) (d : ℕ) (s : Fin 2 → ℕ) (hs : ∀ i, d ≤ s i) :
    (Module.finrank ℂ (frozen V B a b (energy a b + d) s) : ℤ) =
      if d = 0 then 1 else 0 := by
  split
  next hd =>
    subst d
    rw [Nat.cast_zero, add_zero, C.frozen_ground, C.ground, Nat.cast_one]
  next hd =>
    have e : frozen V B a b (energy a b + d) s = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      by_contra hne
      have ann (i : Fin 2) (n : ℤ) (hn : 0 < n) : B.op n (H i) x = 0 := by
        by_cases hn' : (d : ℤ) < n
        · exact C.below (C.lower i n hn hx).1 (by omega)
        rw [show n = ↑(n-1).toNat + 1 by omega]
        exact hx.2 i _ (by have := hs i; omega)
      have he := energy_of_primary V B C.real C.stress hx.1.1 hx.1.2.1 hx.1.2.2
        (ann 0) (ann 1) hne
      omega
    rw [e, finrank_bot, Nat.cast_zero]

open PowerSeries QSeries QSeries.JTP

/-- The actual multiplicity at energy d above any momentum ground state
is the two-boson coefficient, with no integrability or character hypothesis. -/
theorem sector_dimension (a b : ℤ) (d : ℕ) :
    (Module.finrank ℂ (sectorSpace V B a b (energy a b + d)) : ℤ) =
      coeff d (reciprocalEuler ^ 2 : PowerSeries ℤ) := by
  let f (n : ℕ) (s : Fin 2 → ℕ) : ℤ := Module.finrank ℂ (frozen V B a b (energy a b + n) s)
  have step (n : ℕ) (s : Fin 2 → ℕ) (i : Fin 2) (hi : s i < n) :
      f n s = f (n - (s i + 1)) s + f n (advance s i) := by
    unfold f
    rw [C.recurrence a b _ s i, Nat.cast_add, show
      energy a b + n - (↑(s i) + 1) = energy a b + ↑(n - (s i + 1)) by omega]
  have h := of_recurrence f step (C.frozen_base a b) d (fun _ => 0)
  have e : frozen V B a b (energy a b + d) (fun _ => 0) =
      sectorSpace V B a b (energy a b + d) :=
    le_antisymm (fun _ hv => hv.1) (fun _ hv => ⟨hv, fun i m hm => (Nat.not_lt_zero m hm).elim⟩)
  unfold f at h
  rw [e] at h
  simpa using h

end CartanModel
end
end VOA.Sl3CubicCoset
