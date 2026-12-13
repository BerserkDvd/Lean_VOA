/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Commutative.PolynomialDifferentials
import VOA.Filtered.IndependentCreationWords

/-!
# Leading symbols detected by oscillator annihilators

The mode pairing can be degenerate. A homogeneous symbol of order d
is detected by d successive annihilation operators. Creation multiplies
symbols by linear polynomials, and the positive modes act by partial
differentiation. No basis of the ambient module is assumed.
-/

namespace VOA.Oscillator
open MvPolynomial Module
noncomputable section
variable {I V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "P" => MvPolynomial (I × ℕ) ℂ

/-- Linear coordinates and normalized oscillator modes on a vacuum module. -/
structure System (I V : Type*) [AddCommGroup V] [Module ℂ V] where
  vac : V
  ne : vac ≠ 0
  op : ℤ → I → End ℂ V
  coord : I → ℕ → MvPolynomial (I × ℕ) ℂ
  pair : I → I → ℕ → ℕ → ℂ
  vacuum : ∀ m, 0 ≤ m → ∀ i, op m i vac = 0
  zero : ∀ i j (r : ℕ) v, op 0 i (op (-(r:ℤ)-1) j v) = op (-(r:ℤ)-1) j (op 0 i v)
  contraction : ∀ i j (m r : ℕ) v,
    op (↑m+1) i (op (-(r:ℤ)-1) j v) =
      op (-(r:ℤ)-1) j (op (↑m+1) i v) + (((m:ℂ)+1) * pair i j m r) • v
  constant : ∀ i r, constantCoeff (coord i r) = 0
  partial_coord : ∀ i j m r, pderiv (i,m) (coord j r) = MvPolynomial.C (pair i j m r)

namespace System
variable (S : System I V)

def lower (i : I) (m : ℕ) : End ℂ V := ((m:ℂ)+1)⁻¹ • S.op (↑m+1) i

theorem lower_vac (i : I) (m : ℕ) : S.lower i m S.vac = 0 := by
  rw [lower, LinearMap.smul_apply, S.vacuum _ (by omega), smul_zero]

theorem lower_create (i j : I) (m r : ℕ) (v : V) :
    S.lower i m (S.op (-(r:ℤ)-1) j v) =
      S.op (-(r:ℤ)-1) j (S.lower i m v) + S.pair i j m r • v := by
  have h : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  simp only [lower, LinearMap.smul_apply, S.contraction i j m r, smul_add,
    map_smul, mul_smul, inv_smul_smul₀ h]

/-- A recursive test for an upper bound on length and its leading term. -/
def Has : ℕ → V → P → Prop
  | 0, v, p => ∃ c : ℂ, v = c • S.vac ∧ p = MvPolynomial.C c
  | d+1, v, p => (∀ i, S.op 0 i v = 0) ∧ constantCoeff p = 0 ∧
      ∀ i m, Has d (S.lower i m v) (pderiv (i,m) p)

theorem vac_has : S.Has 0 S.vac 1 := ⟨1, by simp, by simp⟩

theorem has_zero (d : ℕ) : S.Has d 0 0 := by
  induction d with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ d ih =>
    rw [Has]
    simp only [map_zero, ih, implies_true, and_self]

variable {S} {d : ℕ} {v w : V} {p q : MvPolynomial (I × ℕ) ℂ}

theorem Has.central (h : S.Has d v p) (i : I) : S.op 0 i v = 0 := by
  cases d with
  | zero =>
    obtain ⟨c,rfl,_⟩ := h
    rw [map_smul, S.vacuum _ le_rfl, smul_zero]
  | succ => exact h.1 i

theorem Has.add (h : S.Has d v p) (g : S.Has d w q) : S.Has d (v+w) (p+q) := by
  induction d generalizing v w p q with
  | zero =>
    obtain ⟨a,rfl,rfl⟩ := h
    obtain ⟨b,rfl,rfl⟩ := g
    exact ⟨a+b, (add_smul ..).symm, (map_add ..).symm⟩
  | succ d ih =>
    rw [Has] at h g ⊢
    refine ⟨fun i => by rw [map_add, h.1, g.1, add_zero],
      by rw [map_add, h.2.1, g.2.1, add_zero], fun i m => ?_⟩
    rw [map_add, map_add]
    exact ih (h.2.2 i m) (g.2.2 i m)

theorem Has.smul (h : S.Has d v p) (c : ℂ) : S.Has d (c • v) (c • p) := by
  induction d generalizing v p with
  | zero =>
    obtain ⟨a,rfl,rfl⟩ := h
    exact ⟨c*a, (mul_smul ..).symm, by rw [Algebra.smul_def, algebraMap_eq, map_mul]⟩
  | succ d ih =>
    rw [Has] at h ⊢
    refine ⟨fun i => by rw [map_smul, h.1, smul_zero],
      by rw [Algebra.smul_def, algebraMap_eq, map_mul, h.2.1, mul_zero], fun i m => ?_⟩
    rw [map_smul, Derivation.map_smul]
    exact ih (h.2.2 i m)

theorem Has.raise (h : S.Has d v p) : S.Has (d+1) v 0 := by
  induction d generalizing v p with
  | zero =>
    obtain ⟨c,rfl,_⟩ := h
    rw [Has]
    simp only [map_smul, S.vacuum 0 le_rfl, S.lower_vac, smul_zero, map_zero, S.has_zero,
      implies_true, and_self]
  | succ d ih =>
    rw [Has] at h ⊢
    refine ⟨h.1, map_zero _, fun i m => ?_⟩
    rw [map_zero]
    exact ih (h.2.2 i m)

theorem Has.vanish (h : S.Has d 0 p) : p = 0 := by
  induction d generalizing p with
  | zero =>
    obtain ⟨c,hc,rfl⟩ := h
    rw [(smul_eq_zero.mp hc.symm).resolve_right S.ne, map_zero]
  | succ d ih =>
    rw [Has] at h
    have hp : ∀ a, pderiv a p = 0 := by
      rintro ⟨i,m⟩
      apply ih
      simpa only [map_zero] using h.2.2 i m
    rw [PolynomialDifferentials.constant_of_partials hp, ← constantCoeff_eq, h.2.1, map_zero]

theorem Has.create (h : S.Has d v p) (j : I) (r : ℕ) :
    S.Has (d+1) (S.op (-(r:ℤ)-1) j v) (S.coord j r * p) := by
  induction d generalizing v p with
  | zero =>
    obtain ⟨c,rfl,rfl⟩ := h
    rw [Has]
    refine ⟨fun i => by rw [S.zero, map_smul, S.vacuum _ le_rfl, smul_zero, map_zero],
      by rw [map_mul, S.constant, zero_mul], fun i m => ?_⟩
    rw [S.lower_create, map_smul, S.lower_vac, smul_zero, map_zero, zero_add,
      pderiv_mul, S.partial_coord, pderiv_C, mul_zero, add_zero, smul_smul, ← map_mul]
    exact ⟨_,rfl,rfl⟩
  | succ d ih =>
    rw [Has]
    refine ⟨fun i => by rw [S.zero, h.central i, map_zero],
      by rw [map_mul, S.constant, zero_mul], fun i m => ?_⟩
    rw [S.lower_create, pderiv_mul, S.partial_coord, add_comm (MvPolynomial.C _ * p),
      ← MvPolynomial.smul_eq_C_mul]
    exact (ih (h.2.2 i m)).add (h.smul _)

theorem Has.nonnegative (h : S.Has d v p) (i : I) (m : ℤ) (hm : 0 ≤ m) :
    S.Has (d+1) (S.op m i v) 0 := by
  by_cases e : m = 0
  · rw [e, h.central]
    exact S.has_zero _
  obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m-1)
  have hn : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  rw [show m = (r:ℤ)+1 by omega]
  cases d with
  | zero =>
    obtain ⟨c,rfl,_⟩ := h
    rw [map_smul, S.vacuum _ (by omega), smul_zero]
    exact S.has_zero _
  | succ d =>
    have g := ((h.2.2 i r).smul ((r:ℂ)+1)).raise.raise
    rwa [lower, LinearMap.smul_apply, smul_inv_smul₀ hn] at g

def symbols (S : System I V) : LeadingSymbol V P where
  has := S.Has
  zero := S.has_zero
  add := Has.add
  smul c _ _ _ h := h.smul c
  raise := Has.raise
  vanish := Has.vanish

/-- The formal coordinate series is the symbol of the generating field. -/
theorem represents {W : SuperVertexAlgebra V} (S : System I V) (i : I) (x : V)
    (h : ∀ n, mode (W.Y x) n = S.op n i) :
    S.symbols.Represents W 1 x (PowerSeries.mk (S.coord i)) := by
  intro n v q hv m
  change S.Has n v q at hv
  have e := h (-m-1)
  rw [mode_apply, show -(-m-1)-1 = m by omega] at e
  rw [e, Nat.add_comm 1, LeadingSymbol.seriesCoeff]
  split
  · rename_i hm
    rw [PowerSeries.coeff_mk]
    have a := hv.create i m.toNat
    rw [Int.toNat_of_nonneg hm] at a
    exact a
  · rw [zero_mul]
    exact hv.nonnegative i _ (by omega)

end System

end
end VOA.Oscillator
