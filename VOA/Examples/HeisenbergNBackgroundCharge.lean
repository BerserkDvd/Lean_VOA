/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.HeisenbergNVOA

/-!
# Free bosons with a background charge

The rank-`r` Heisenberg vertex algebra at level `k ≠ 0` carries a family of conformal vectors
indexed by a **background charge** `λ : Fin r → ℂ`,

  `ω^λ = ω − ∑ₐ λₐ · aᵃ₋₂|0⟩`,   `Lₙ^λ = Lₙ + (n+1) ∑ₐ λₐ aᵃₙ`,

with central charge `r − 12 k ∑ₐ λₐ²`.  In terms of fields this is
`T^λ(z) = T(z) − ∑ₐ λₐ ∂αᵃ(z)`.  The state–field map, the vacuum and the grading are those of
`heisenbergNVOA r k hk`; only the conformal vector and the central charge change.

This is the rank-`r`, level-`k` version of `Examples.FreeBosonGeneralC` and
`Examples.VirasoroFock`, with the same sign convention: at `r = 1`, `k = 1` the formula for
`LbgN` is the one for the linear-dilaton modes `Lld` there.

## Why the deformation is cheap

`FockN r` is the vacuum module, so the zero modes `aᵃ₀` vanish, and the coefficient `n + 1`
vanishes at `n = -1`.  Hence `L₀^λ = L₀` and `L₋₁^λ = L₋₁`: the weight grading and the
translation operator do not move, and VOA2 and VOA3 are the undeformed statements.

## Main declarations

* `oscBgN r k lam n` — the modes of the background current `∑ₐ λₐ αᵃ(z)`.
* `LbgN r k lam n` — the deformed Virasoro modes, and `LbgN_virasoro`, their Virasoro relation
  with central charge `r − 12 k ∑ₐ λₐ²`.
* `omegaBgN r k lam` — the deformed conformal vector, and `mode_YN_omegaBgN`, the bridge
  `mode (YN ω^λ) (n+1) = Lₙ^λ`.
* `backgroundChargeVOA r k hk lam : VertexOperatorAlgebra (FockN r)` and
  `backgroundChargeVOA_centralCharge`.
* `currentStateN r mu` — the current `∑ₐ μₐ aᵃ₋₁|0⟩`, with its products
  (`currentStateN_products`: a Heisenberg current of level `k ∑ₐ μₐ²`) and
  `backgroundChargeVOA_L_one_currentStateN`: it is primary exactly when `∑ₐ λₐ μₐ = 0`.
* `omegaBgN_eq` — the deformed conformal vector as a polynomial.
* `dN r` — the translation derivation `∂ X (i,a) = (i+1) X (i+1,a)` of the Fock space, with
  `LvirN_neg_one_apply`: `L₋₁ = dN` at every nonzero level.

## References
* Feigin–Fuks; Kac, *Vertex Algebras for Beginners*, §3.5 and Example 4.9a (the conformal
  vectors of the free boson).
-/

namespace VOA

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HeisenbergN

open scoped BigOperators
open MvPolynomial
open Module (End)

/-! ## §1  The background current -/

/-- The modes of the **background current** `∑ₐ λₐ αᵃ(z)`: `oscBgN r k lam n = ∑ₐ λₐ aᵃₙ`. -/
noncomputable def oscBgN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) (n : ℤ) : End ℂ (FockN r) :=
  ∑ a : Fin r, lam a • oscN r k a n

/-- The zero mode of the background current vanishes on the vacuum module. -/
@[simp] theorem oscBgN_zero (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) : oscBgN r k lam 0 = 0 := by
  simp only [oscBgN, oscN_zero, smul_zero, Finset.sum_const_zero]

/-- One oscillator against the background current:
`[aᵃₘ, ∑_b λ_b aᵇₙ] = m δ_{m+n,0} k λₐ`. -/
theorem oscN_comm_oscBgN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) (a : Fin r) (m n : ℤ) :
    oscN r k a m * oscBgN r k lam n - oscBgN r k lam n * oscN r k a m
      = (if m + n = 0 then (m : ℂ) * k * lam a else 0) • (LinearMap.id : End ℂ (FockN r)) := by
  have hterm : ∀ b : Fin r,
      oscN r k a m * (lam b • oscN r k b n) - (lam b • oscN r k b n) * oscN r k a m
        = if a = b then
            (if m + n = 0 then (m : ℂ) * k * lam a else 0) • (LinearMap.id : End ℂ (FockN r))
          else 0 := by
    intro b
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, oscN_comm]
    by_cases hab : a = b
    · subst hab
      by_cases hmn : m + n = 0
      · rw [ite_eq_left ⟨rfl, hmn⟩, ite_eq_left rfl, ite_eq_left hmn, smul_smul]
        congr 1
        ring
      · rw [ite_eq_right (fun h => hmn h.2), ite_eq_left rfl, ite_eq_right hmn, zero_smul,
          smul_zero]
    · rw [ite_eq_right (fun h => hab h.1), ite_eq_right hab, zero_smul, smul_zero]
  rw [oscBgN, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_ite_eq Finset.univ a,
    ite_eq_left (Finset.mem_univ a)]

/-- **The background current is a Heisenberg current of level `k ∑ₐ λₐ²`**:
`[∑ₐ λₐ aᵃₘ, ∑_b λ_b aᵇₙ] = m δ_{m+n,0} · k ∑ₐ λₐ²`. -/
theorem oscBgN_comm (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) (m n : ℤ) :
    oscBgN r k lam m * oscBgN r k lam n - oscBgN r k lam n * oscBgN r k lam m
      = (if m + n = 0 then (m : ℂ) * (k * ∑ a : Fin r, lam a ^ 2) else 0)
          • (LinearMap.id : End ℂ (FockN r)) := by
  have hsum : oscBgN r k lam m * oscBgN r k lam n - oscBgN r k lam n * oscBgN r k lam m
      = ∑ a : Fin r, lam a •
          (oscN r k a m * oscBgN r k lam n - oscBgN r k lam n * oscN r k a m) := by
    rw [show oscBgN r k lam m = ∑ a : Fin r, lam a • oscN r k a m from rfl,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [hsum]
  simp only [oscN_comm_oscBgN]
  by_cases hmn : m + n = 0
  · simp only [ite_eq_left hmn, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · simp only [ite_eq_right hmn, zero_smul, smul_zero, Finset.sum_const_zero]

/-- **`[Lₘ, ∑ₐ λₐ aᵃₙ] = -n ∑ₐ λₐ aᵃ_{m+n}`**: the background current is primary of weight `1`
for the undeformed Virasoro modes. -/
theorem LvirN_comm_oscBgN (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) (m n : ℤ) :
    LvirN r k m * oscBgN r k lam n - oscBgN r k lam n * LvirN r k m
      = (-(n : ℂ)) • oscBgN r k lam (m + n) := by
  simp only [oscBgN]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, LvirN_comm_oscN r k hk, smul_comm]

/-! ## §2  The deformed Virasoro modes `Lₙ^λ = Lₙ + (n+1) ∑ₐ λₐ aᵃₙ` -/

/-- The **background-charge Virasoro modes** `Lₙ^λ = Lₙ + (n+1) ∑ₐ λₐ aᵃₙ` on the rank-`r`
Fock space at level `k`. -/
noncomputable def LbgN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) (n : ℤ) : End ℂ (FockN r) :=
  LvirN r k n + ((n : ℂ) + 1) • oscBgN r k lam n

/-- **The background-charge Virasoro relation**, central charge `c = r − 12 k ∑ₐ λₐ²`:
`[Lₘ^λ, Lₙ^λ] = (m−n) L_{m+n}^λ + δ_{m+n,0} · (m³−m)/12 · c`. -/
theorem LbgN_virasoro (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) (m n : ℤ) :
    LbgN r k lam m * LbgN r k lam n - LbgN r k lam n * LbgN r k lam m
      = ((m : ℂ) - n) • LbgN r k lam (m + n)
        + (if m + n = 0 then
              ((m : ℂ) ^ 3 - m) / 12 * ((r : ℂ) - 12 * k * ∑ a : Fin r, lam a ^ 2)
            else 0) • (LinearMap.id : End ℂ (FockN r)) := by
  -- expand the bracket into the four sub-commutators
  have hexpand : LbgN r k lam m * LbgN r k lam n - LbgN r k lam n * LbgN r k lam m
      = (LvirN r k m * LvirN r k n - LvirN r k n * LvirN r k m)
        + ((n : ℂ) + 1) • (LvirN r k m * oscBgN r k lam n - oscBgN r k lam n * LvirN r k m)
        + ((m : ℂ) + 1) • (oscBgN r k lam m * LvirN r k n - LvirN r k n * oscBgN r k lam m)
        + (((m : ℂ) + 1) * ((n : ℂ) + 1))
            • (oscBgN r k lam m * oscBgN r k lam n - oscBgN r k lam n * oscBgN r k lam m) := by
    simp only [LbgN, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  -- the `[osc, Lvir]` cross bracket, rewritten as `+m • osc_{m+n}`
  have hBC : oscBgN r k lam m * LvirN r k n - LvirN r k n * oscBgN r k lam m
      = (m : ℂ) • oscBgN r k lam (m + n) := by
    have h := LvirN_comm_oscBgN r k hk lam n m
    rw [add_comm n m] at h
    rw [← neg_sub, h]
    module
  rw [hexpand, L_virasoroN r k hk m n, LvirN_comm_oscBgN r k hk lam m n, hBC,
    oscBgN_comm r k lam m n]
  by_cases hmn : m + n = 0
  · obtain rfl : n = -m := by omega
    have h0 : m + -m = (0 : ℤ) := by ring
    rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, h0, LbgN, oscBgN_zero]
    push_cast
    module
  · rw [ite_eq_right hmn, ite_eq_right hmn, ite_eq_right hmn, LbgN]
    push_cast
    module

/-- **`L₀` is undeformed**: the zero modes `aᵃ₀` vanish on the vacuum module. -/
theorem LbgN_zero (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) : LbgN r k lam 0 = LvirN r k 0 := by
  rw [LbgN, oscBgN_zero, smul_zero, add_zero]

/-- **`L₋₁` is undeformed**: the coefficient `n + 1` vanishes at `n = -1`. -/
theorem LbgN_neg_one (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) :
    LbgN r k lam (-1) = LvirN r k (-1) := by
  rw [LbgN, show (((-1 : ℤ) : ℂ) + 1) = 0 from by push_cast; ring, zero_smul, add_zero]

/-- The deformed modes annihilate the vacuum for `n ≥ -1`. -/
theorem LbgN_vacuum (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) {n : ℤ} (hn : -1 ≤ n) :
    LbgN r k lam n (vacuumN r) = 0 := by
  rw [LbgN, LinearMap.add_apply, LvirN_vacuum r k hn, LinearMap.smul_apply, zero_add]
  rcases eq_or_lt_of_le hn with h | h
  · rw [← h]
    norm_num
  · have hosc : oscBgN r k lam n (vacuumN r) = 0 := by
      rw [oscBgN, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [LinearMap.smul_apply, oscN_vacuum r k a n (by omega), smul_zero]
    rw [hosc, smul_zero]

/-! ## §3  The states `aᵃ₋₂|0⟩` and their vertex operators -/

/-- The creation mode `aᵃ₋₂` applied to the vacuum is the generator `X (1, a)`. -/
theorem oscN_neg_two_vacuum (r : ℕ) (k : ℂ) (a : Fin r) :
    oscN r k a (-2) (vacuumN r) = X (1, a) := by
  have h : (-(-2 : ℤ) - 1).toNat = (1 : ℕ) := by decide
  rw [oscN_apply_neg r k a (by norm_num : (-2 : ℤ) < 0), h, vacuumN, mul_one]

/-- A single generator as a monomial. -/
theorem X_eq_monomialN (r : ℕ) (i : ℕ) (a : Fin r) :
    (X (i, a) : FockN r) = monomial (Finsupp.single (i, a) 1) 1 := by
  rw [X]

/-- `monoWordN (single (i,a) 1) = [(i,a)]`: a single creation has the one generator. -/
theorem monoWordN_single_one (r : ℕ) (i : ℕ) (a : Fin r) :
    monoWordN (Finsupp.single (i, a) 1) = [(i, a)] := by
  unfold monoWordN
  rw [show (Finsupp.single (i, a) 1 : (ℕ × Fin r) →₀ ℕ).support = {(i, a)} from
    Finsupp.support_single (i, a) (by norm_num : (1 : ℕ) ≠ 0)]
  simp

/-- **The vertex operator of a generator**: `YN(X (i,a), z) = (i!)⁻¹ ∂ⁱαᵃ(z)`. -/
theorem YN_X (r : ℕ) (k : ℂ) (i : ℕ) (a : Fin r) :
    YN r k (X (i, a) : FockN r) = genFieldN r k a i := by
  rw [X_eq_monomialN, YN_monomial_one, YmonN, monoWordN_single_one]
  change nprod (genFieldN_isField r k a i) (idFieldN_isField r) = genFieldN r k a i
  rw [nprod_idFieldN]

/-- `YN(aᵃ₋₂|0⟩, z) = ∂_z αᵃ(z)`. -/
theorem YN_oscN_neg_two_vacuum (r : ℕ) (k : ℂ) (a : Fin r) :
    YN r k (oscN r k a (-2) (vacuumN r)) = dcurrentN r k a 1 := by
  rw [oscN_neg_two_vacuum, YN_X, genFieldN, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

/-- **The modes of `YN(aᵃ₋₂|0⟩, z)`**: `mode (YN aᵃ₋₂|0⟩) (n+1) = −(n+1) · aᵃₙ`. -/
theorem mode_YN_a2 (r : ℕ) (k : ℂ) (a : Fin r) (n : ℤ) :
    mode (YN r k (oscN r k a (-2) (vacuumN r))) (n + 1) = (-((n : ℂ) + 1)) • oscN r k a n := by
  rw [YN_oscN_neg_two_vacuum, dcurrentN_mode]
  simp only [Finset.prod_range_one, Nat.cast_zero, Nat.cast_one, sub_zero]
  rw [show (n + 1 : ℤ) - 1 = n from by ring, ← Int.cast_smul_eq_zsmul ℂ]
  norm_num

/-- `aᵃ₋₂|0⟩` has conformal weight `2`. -/
theorem oscN_neg_two_vacuum_mem_gradingWN (r : ℕ) (k : ℂ) (a : Fin r) :
    oscN r k a (-2) (vacuumN r) ∈ gradingWN r 2 := by
  have h := oscN_neg_weight r k a (n := -2) (by norm_num) (vacuumN_mem_gradingWN r)
  have e : (0 + (-(-2 : ℤ)).toNat) = 2 := by decide
  rwa [e] at h

/-! ## §4  The deformed conformal vector `ω^λ = ω − ∑ₐ λₐ aᵃ₋₂|0⟩` -/

/-- The **background state** `∑ₐ λₐ aᵃ₋₂|0⟩`, whose vertex operator is `∑ₐ λₐ ∂αᵃ(z)`. -/
noncomputable def bgStateN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) : FockN r :=
  ∑ a : Fin r, lam a • oscN r k a (-2) (vacuumN r)

/-- **The background-charge conformal vector** `ω^λ = ω − ∑ₐ λₐ aᵃ₋₂|0⟩`.  The sign matches
`LbgN`: see `mode_YN_omegaBgN`. -/
noncomputable def omegaBgN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) : FockN r :=
  ωN r k - bgStateN r k lam

/-- At `λ = 0` the deformed conformal vector is the undeformed one. -/
theorem omegaBgN_zero (r : ℕ) (k : ℂ) : omegaBgN r k 0 = ωN r k := by
  simp only [omegaBgN, bgStateN, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]

/-- **`conformal_mem`.**  `ω^λ ∈ 𝒱₂`: both `ω` and the `aᵃ₋₂|0⟩` have weight `2`. -/
theorem omegaBgN_mem_gradingZN_two (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) :
    omegaBgN r k lam ∈ gradingZN r 2 := by
  have h2 : ∀ a : Fin r, oscN r k a (-2) (vacuumN r) ∈ gradingZN r 2 := fun a => by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl]
    exact mem_gradingZN_of_gradingWN (oscN_neg_two_vacuum_mem_gradingWN r k a)
  rw [omegaBgN, bgStateN]
  exact Submodule.sub_mem _ (ωN_mem_gradingZN_two r k)
    (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h2 a))

/-- The modes of the vertex operator of the background state:
`mode (YN ∑ₐ λₐ aᵃ₋₂|0⟩) (n+1) = −(n+1) ∑ₐ λₐ aᵃₙ`. -/
theorem mode_YN_bgStateN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) (n : ℤ) :
    mode (YN r k (bgStateN r k lam)) (n + 1) = (-((n : ℂ) + 1)) • oscBgN r k lam n := by
  rw [bgStateN, map_sum, mode_apply, formalDistN_sum_apply, oscBgN, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := mode_YN_a2 r k a n
  rw [mode_apply] at h
  rw [map_smul, show (lam a • YN r k (oscN r k a (-2) (vacuumN r))) (-(n + 1) - 1)
      = lam a • YN r k (oscN r k a (-2) (vacuumN r)) (-(n + 1) - 1) from rfl, h, smul_comm]

/-- **The bridge.**  The `(n+1)`-st mode of the deformed conformal vector is the
background-charge Virasoro mode: `ω^λ₍ₙ₊₁₎ = Lₙ + (n+1) ∑ₐ λₐ aᵃₙ = LbgN r k lam n`. -/
theorem mode_YN_omegaBgN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) (n : ℤ) :
    mode (YN r k (omegaBgN r k lam)) (n + 1) = LbgN r k lam n := by
  rw [omegaBgN, map_sub, mode_sub, ← LvirN_eq_mode_YN_omega, mode_YN_bgStateN, LbgN]
  module

/-- The `L₀`-operator of the deformed conformal vector equals the undeformed one. -/
theorem mode_one_omegaBgN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) :
    mode (YN r k (omegaBgN r k lam)) 1 = mode (YN r k (ωN r k)) 1 := by
  have h := mode_YN_omegaBgN r k lam 0
  rw [LbgN_zero, LvirN_eq_mode_YN_omega r k 0] at h
  rw [show (0 : ℤ) + 1 = 1 from by ring] at h
  exact h

/-- The translation operator `L₋₁` of the deformed conformal vector equals the undeformed
one. -/
theorem mode_zero_omegaBgN (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) :
    mode (YN r k (omegaBgN r k lam)) 0 = mode (YN r k (ωN r k)) 0 := by
  have h := mode_YN_omegaBgN r k lam (-1)
  rw [LbgN_neg_one, LvirN_eq_mode_YN_omega r k (-1)] at h
  rw [show (-1 : ℤ) + 1 = 0 from by ring] at h
  exact h

/-! ## §5  The three conformal axioms for `ω^λ` -/

/-- **VOA1 for `ω^λ`** in the `VertexOperatorAlgebra.virasoro` shape, with
`centralCharge = r − 12 k ∑ₐ λₐ²`. -/
theorem confBgN_virasoro (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) (m n : ℤ) :
    ⁅mode (YN r k (omegaBgN r k lam)) (m + 1), mode (YN r k (omegaBgN r k lam)) (n + 1)⁆
      = ((m : ℂ) - n) • mode (YN r k (omegaBgN r k lam)) (m + n + 1)
        + (if m + n = 0 then
              (((m : ℂ) ^ 3 - m) / 12 * ((r : ℂ) - 12 * k * ∑ a : Fin r, lam a ^ 2))
                • (1 : End ℂ (FockN r))
            else 0) := by
  rw [mode_YN_omegaBgN r k lam m, mode_YN_omegaBgN r k lam n, mode_YN_omegaBgN r k lam (m + n),
    Ring.lie_def, LbgN_virasoro r k hk,
    show (1 : End ℂ (FockN r)) = (LinearMap.id : End ℂ (FockN r)) from rfl]
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, ite_eq_left hmn]
  · rw [ite_eq_right hmn, ite_eq_right hmn, zero_smul]

/-- **VOA2 for `ω^λ`**: `L₀` acts by the conformal weight, since
`mode (YN ω^λ) 1 = mode (YN ω) 1`. -/
theorem confBgN_L0_grading (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) {n : ℤ}
    (v : FockN r) (hv : v ∈ gradingZN r n) :
    mode (YN r k (omegaBgN r k lam)) 1 v = (n : ℂ) • v := by
  rw [mode_one_omegaBgN]
  exact conf_L0_gradingN r k hk v hv

/-- **VOA3 for `ω^λ`**: `YN(L₋₁v, z) = ∂_z YN(v,z)`, since
`mode (YN ω^λ) 0 = mode (YN ω) 0`. -/
theorem confBgN_translation (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) (v : FockN r) :
    YN r k (mode (YN r k (omegaBgN r k lam)) 0 v) = deriv (YN r k v) := by
  rw [mode_zero_omegaBgN]
  exact conf_translationN r k hk v

/-! ## §6  The VOA `backgroundChargeVOA r k hk λ` at central charge `r − 12 k ∑ₐ λₐ²` -/

/-- **Free bosons with a background charge**: the rank-`r` Heisenberg vertex algebra at level
`k ≠ 0` on `FockN r`, with the conformal vector `ω^λ = ω − ∑ₐ λₐ aᵃ₋₂|0⟩`.  Central charge
`c = r − 12 k ∑ₐ λₐ²`.

Everything except `conformalVector`, `conformal_mem`, `centralCharge` and `virasoro` is the
same data as `heisenbergNVOA r k hk`: the underlying `PreVertexAlgebra` is `heisVAN r k hk`,
and VOA2 and VOA3 hold because `L₀` and `L₋₁` are undeformed. -/
noncomputable def backgroundChargeVOA (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) :
    VertexOperatorAlgebra (FockN r) where
  toPreVertexAlgebra := heisVAN r k hk
  conformalVector := omegaBgN r k lam
  conformal_mem := omegaBgN_mem_gradingZN_two r k lam
  centralCharge := (r : ℂ) - 12 * k * ∑ a : Fin r, lam a ^ 2
  virasoro := fun m n => confBgN_virasoro r k hk lam m n
  L0_grading := fun v hv => confBgN_L0_grading r k hk lam v hv
  translation := fun v => confBgN_translation r k hk lam v
  vacuum_grade := gradingZN_zero_eq_span_vacuum r
  positivity := fun n hn => gradingZN_positivity r n hn

/-- **The central charge of free bosons with a background charge is `r − 12 k ∑ₐ λₐ²`.** -/
theorem backgroundChargeVOA_centralCharge (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) :
    (backgroundChargeVOA r k hk lam).centralCharge
      = (r : ℂ) - 12 * k * ∑ a : Fin r, lam a ^ 2 := rfl

/-- The conformal vector of `backgroundChargeVOA r k hk λ` is `ω^λ`. -/
theorem backgroundChargeVOA_conformalVector (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) :
    (backgroundChargeVOA r k hk lam).conformalVector = omegaBgN r k lam := rfl

/-- The underlying vertex algebra is the Heisenberg one, untouched by the deformation. -/
theorem backgroundChargeVOA_toPreVertexAlgebra (r : ℕ) (k : ℂ) (hk : k ≠ 0)
    (lam : Fin r → ℂ) :
    (backgroundChargeVOA r k hk lam).toPreVertexAlgebra = heisVAN r k hk := rfl

/-- The Virasoro modes of `backgroundChargeVOA r k hk λ` are the `LbgN`. -/
theorem backgroundChargeVOA_L (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) (n : ℤ) :
    (backgroundChargeVOA r k hk lam).L n = LbgN r k lam n :=
  mode_YN_omegaBgN r k lam n

/-! ## §7  Sanity checks -/

/-- At `λ = 0` the central charge is the free-boson `c = r`. -/
theorem backgroundChargeVOA_zero_centralCharge (r : ℕ) (k : ℂ) (hk : k ≠ 0) :
    (backgroundChargeVOA r k hk 0).centralCharge = (heisenbergNVOA r k hk).centralCharge := by
  rw [backgroundChargeVOA_centralCharge, heisenbergN_central_charge]
  simp

/-- At `λ = 0` the conformal vector is the undeformed Heisenberg one. -/
theorem backgroundChargeVOA_zero_conformalVector (r : ℕ) (k : ℂ) (hk : k ≠ 0) :
    (backgroundChargeVOA r k hk 0).conformalVector = (heisenbergNVOA r k hk).conformalVector :=
  omegaBgN_zero r k

/-- `L₀` is the same operator for every `λ`: the weight grading never moves. -/
theorem backgroundChargeVOA_L_zero (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) :
    (backgroundChargeVOA r k hk lam).L 0 = (heisenbergNVOA r k hk).L 0 := by
  have h := mode_one_omegaBgN r k lam
  rw [show (1 : ℤ) = (0 : ℤ) + 1 from by ring] at h
  exact h

/-- `L₋₁` is the same operator for every `λ`: translation never moves. -/
theorem backgroundChargeVOA_L_neg_one (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ) :
    (backgroundChargeVOA r k hk lam).L (-1) = (heisenbergNVOA r k hk).L (-1) := by
  have h := mode_zero_omegaBgN r k lam
  rw [show (0 : ℤ) = (-1 : ℤ) + 1 from by ring] at h
  exact h

/-! ## §8  Currents: linear combinations of the bosons -/

/-- The **current** `J^μ = ∑ₐ μₐ aᵃ₋₁|0⟩`, the state of the field `∑ₐ μₐ αᵃ(z)`. -/
noncomputable def currentStateN (r : ℕ) (mu : Fin r → ℂ) : FockN r :=
  ∑ a : Fin r, mu a • (X (0, a) : FockN r)

/-- The modes of the vertex operator of a current are the `∑ₐ μₐ aᵃₙ`. -/
theorem mode_YN_currentStateN (r : ℕ) (k : ℂ) (mu : Fin r → ℂ) (n : ℤ) :
    mode (YN r k (currentStateN r mu)) n = oscBgN r k mu n := by
  rw [currentStateN, map_sum, mode_apply, formalDistN_sum_apply, oscBgN]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, YN_X, genFieldN_zero]
  change mu a • currentN r k a (-n - 1) = _
  rw [show currentN r k a (-n - 1) = oscN r k a n from by rw [← currentN_mode, mode_apply]]

/-- A nonnegative mode of a current annihilates the vacuum. -/
theorem oscBgN_vacuum (r : ℕ) (k : ℂ) (mu : Fin r → ℂ) {n : ℤ} (hn : 0 ≤ n) :
    oscBgN r k mu n (vacuumN r) = 0 := by
  rw [oscBgN, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun a _ => by
    rw [LinearMap.smul_apply, oscN_vacuum r k a n hn, smul_zero]

/-- A creation mode of a current is multiplication by a linear form. -/
theorem oscBgN_apply_neg (r : ℕ) (k : ℂ) (mu : Fin r → ℂ) {n : ℤ} (hn : n < 0) (p : FockN r) :
    oscBgN r k mu n p = (∑ a : Fin r, mu a • (X ((-n - 1).toNat, a) : FockN r)) * p := by
  rw [oscBgN, LinearMap.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, oscN_apply_neg r k a hn, smul_mul_assoc]

/-- A current is created from the vacuum by its mode `−1`. -/
theorem oscBgN_neg_one_vacuum (r : ℕ) (k : ℂ) (mu : Fin r → ℂ) :
    oscBgN r k mu (-1) (vacuumN r) = currentStateN r mu := by
  rw [oscBgN_apply_neg r k mu (show (-1 : ℤ) < 0 from by norm_num),
    show (-(-1 : ℤ) - 1).toNat = 0 from by decide, vacuumN, mul_one, currentStateN]

/-- Two currents: `[∑ₐ λₐ aᵃₘ, ∑_b μ_b aᵇₙ] = m δ_{m+n,0} · k ∑ₐ λₐ μₐ`. -/
theorem oscBgN_comm_oscBgN (r : ℕ) (k : ℂ) (lam mu : Fin r → ℂ) (m n : ℤ) :
    oscBgN r k lam m * oscBgN r k mu n - oscBgN r k mu n * oscBgN r k lam m
      = (if m + n = 0 then (m : ℂ) * (k * ∑ a : Fin r, lam a * mu a) else 0)
          • (LinearMap.id : End ℂ (FockN r)) := by
  have hsum : oscBgN r k lam m * oscBgN r k mu n - oscBgN r k mu n * oscBgN r k lam m
      = ∑ a : Fin r, lam a •
          (oscN r k a m * oscBgN r k mu n - oscBgN r k mu n * oscN r k a m) := by
    rw [show oscBgN r k lam m = ∑ a : Fin r, lam a • oscN r k a m from rfl,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [hsum]
  simp only [oscN_comm_oscBgN]
  by_cases hmn : m + n = 0
  · simp only [ite_eq_left hmn, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · simp only [ite_eq_right hmn, zero_smul, smul_zero, Finset.sum_const_zero]

/-- **Products of two currents**: `J^μ₍ᵢ₎J^ν = δ_{i,1} · k ∑ₐ μₐνₐ · |0⟩` for `i ≥ 0`, whatever
the background charge.  In particular `J^μ` is a Heisenberg current of level `k ∑ₐ μₐ²`. -/
theorem currentStateN_products (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam mu nu : Fin r → ℂ)
    (i : ℤ) (hi : 0 ≤ i) :
    (backgroundChargeVOA r k hk lam).smul (currentStateN r mu) i (currentStateN r nu)
      = if i = 1 then
          (k * ∑ a : Fin r, mu a * nu a) • (backgroundChargeVOA r k hk lam).vacuum
        else 0 := by
  change mode (YN r k (currentStateN r mu)) i (currentStateN r nu)
    = if i = 1 then (k * ∑ a : Fin r, mu a * nu a) • vacuumN r else 0
  rw [mode_YN_currentStateN, ← oscBgN_neg_one_vacuum r k nu]
  have e := DFunLike.congr_fun (oscBgN_comm_oscBgN r k mu nu i (-1)) (vacuumN r)
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    oscBgN_vacuum r k mu hi, map_zero, sub_zero, LinearMap.smul_apply, LinearMap.id_apply] at e
  rw [e]
  by_cases h : i = 1
  · subst h
    rw [ite_eq_left (show (1 : ℤ) + -1 = 0 from by norm_num), ite_eq_left rfl, Int.cast_one,
      one_mul]
  · rw [ite_eq_right (fun he => h (by omega)), ite_eq_right h, zero_smul]

/-- The generator `X (0, a)`, that is `aᵃ₋₁|0⟩`, has conformal weight one. -/
theorem X_zero_mem_gradingWN (r : ℕ) (a : Fin r) : (X (0, a) : FockN r) ∈ gradingWN r 1 := by
  have h := oscN_neg_weight r 1 a (n := -1) (by norm_num) (vacuumN_mem_gradingWN r)
  have e : (0 + (-(-1 : ℤ)).toNat) = 1 := by decide
  rwa [e, oscN_neg_one_vacuum] at h

/-- A current has conformal weight one. -/
theorem currentStateN_mem_gradingWN (r : ℕ) (mu : Fin r → ℂ) :
    currentStateN r mu ∈ gradingWN r 1 :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (X_zero_mem_gradingWN r a)

/-- A current has conformal weight one, for every background charge. -/
theorem currentStateN_mem_grading (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam mu : Fin r → ℂ) :
    currentStateN r mu ∈ (backgroundChargeVOA r k hk lam).grading 1 := by
  have h := mem_gradingZN_of_gradingWN (currentStateN_mem_gradingWN r mu)
  rw [show ((1 : ℕ) : ℤ) = (1 : ℤ) from rfl] at h
  exact h

/-- **`L₁^λ J^μ = 2k ∑ₐ λₐμₐ · |0⟩`**: for the background charge `λ`, a current `J^μ` is primary
exactly when `∑ₐ λₐ μₐ = 0`. -/
theorem backgroundChargeVOA_L_one_currentStateN (r : ℕ) (k : ℂ) (hk : k ≠ 0)
    (lam mu : Fin r → ℂ) :
    (backgroundChargeVOA r k hk lam).smul (backgroundChargeVOA r k hk lam).conformalVector 2
        (currentStateN r mu)
      = (2 * (k * ∑ a : Fin r, lam a * mu a)) • (backgroundChargeVOA r k hk lam).vacuum := by
  change mode (YN r k (omegaBgN r k lam)) 2 (currentStateN r mu)
    = (2 * (k * ∑ a : Fin r, lam a * mu a)) • vacuumN r
  have e1 : LvirN r k 1 (oscBgN r k mu (-1) (vacuumN r)) = 0 := by
    have e := DFunLike.congr_fun (LvirN_comm_oscBgN r k hk mu 1 (-1)) (vacuumN r)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      LvirN_vacuum r k (show (-1 : ℤ) ≤ 1 from by norm_num), map_zero, sub_zero,
      show (1 : ℤ) + -1 = 0 from by norm_num, oscBgN_zero, smul_zero,
      LinearMap.zero_apply] at e
    exact e
  have e2 : oscBgN r k lam 1 (oscBgN r k mu (-1) (vacuumN r))
      = (k * ∑ a : Fin r, lam a * mu a) • vacuumN r := by
    have e := DFunLike.congr_fun (oscBgN_comm_oscBgN r k lam mu 1 (-1)) (vacuumN r)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      oscBgN_vacuum r k lam zero_le_one, map_zero, sub_zero,
      ite_eq_left (show (1 : ℤ) + -1 = 0 from by norm_num), LinearMap.smul_apply,
      LinearMap.id_apply, Int.cast_one, one_mul] at e
    exact e
  rw [show (2 : ℤ) = 1 + 1 from rfl, mode_YN_omegaBgN, LbgN, LinearMap.add_apply,
    LinearMap.smul_apply, ← oscBgN_neg_one_vacuum r k mu, e1, e2, zero_add, smul_smul]
  congr 1
  norm_num

/-- The `(−1)`-product with a current is multiplication by its linear form. -/
theorem currentStateN_smul_neg_one (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam mu : Fin r → ℂ)
    (v : FockN r) :
    (backgroundChargeVOA r k hk lam).smul (currentStateN r mu) (-1) v
      = currentStateN r mu * v := by
  change mode (YN r k (currentStateN r mu)) (-1) v = _
  rw [mode_YN_currentStateN, oscBgN_apply_neg r k mu (show (-1 : ℤ) < 0 from by norm_num),
    show (-(-1 : ℤ) - 1).toNat = 0 from by decide, currentStateN]

/-- The derivative of a current: `T J^μ = ∑ₐ μₐ aᵃ₋₂|0⟩`. -/
theorem T_currentStateN (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam mu : Fin r → ℂ) :
    (backgroundChargeVOA r k hk lam).toPreVertexAlgebra.T (currentStateN r mu)
      = ∑ a : Fin r, mu a • (X (1, a) : FockN r) := by
  change mode (YN r k (currentStateN r mu)) (-2) (vacuumN r) = _
  rw [mode_YN_currentStateN, oscBgN_apply_neg r k mu (show (-2 : ℤ) < 0 from by norm_num),
    show (-(-2 : ℤ) - 1).toNat = 1 from by decide, vacuumN, mul_one]

/-! ## §9  The conformal vectors as polynomials -/

/-- The undeformed conformal vector as a polynomial: `ω = (1/2k) ∑ₐ (aᵃ₋₁)²|0⟩`. -/
theorem ωN_eq_sum_sq (r : ℕ) (k : ℂ) :
    ωN r k = (1 / (2 * k)) • ∑ a : Fin r, (X (0, a) : FockN r) ^ 2 := by
  rw [ωN, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [ωNa, oscN_neg_one_sq_vacuumN]

/-- The background state as a polynomial: `∑ₐ λₐ aᵃ₋₂|0⟩`. -/
theorem bgStateN_eq_sum (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) :
    bgStateN r k lam = ∑ a : Fin r, lam a • (X (1, a) : FockN r) := by
  rw [bgStateN]
  exact Finset.sum_congr rfl fun a _ => by rw [oscN_neg_two_vacuum]

/-- **The deformed conformal vector as a polynomial**:
`ω^λ = (1/2k) ∑ₐ (aᵃ₋₁)²|0⟩ − ∑ₐ λₐ aᵃ₋₂|0⟩`. -/
theorem omegaBgN_eq (r : ℕ) (k : ℂ) (lam : Fin r → ℂ) :
    omegaBgN r k lam = (1 / (2 * k)) • (∑ a : Fin r, (X (0, a) : FockN r) ^ 2)
      - ∑ a : Fin r, lam a • (X (1, a) : FockN r) := by
  rw [omegaBgN, ωN_eq_sum_sq, bgStateN_eq_sum]

/-! ## §10  Translation as a derivation of the Fock space -/

/-- The **translation derivation** of the rank-`r` Fock space: `∂ X (i,a) = (i+1) X (i+1,a)`,
that is, `∂ aᵃ₋₍ᵢ₊₁₎ = (i+1) aᵃ₋₍ᵢ₊₂₎`.  It does not depend on the level. -/
noncomputable def dN (r : ℕ) : Derivation ℂ (FockN r) (FockN r) :=
  mkDerivation ℂ fun ia : ℕ × Fin r => ((ia.1 : ℂ) + 1) • (X (ia.1 + 1, ia.2) : FockN r)

@[simp] theorem dN_X (r : ℕ) (i : ℕ) (a : Fin r) :
    dN r (X (i, a)) = ((i : ℂ) + 1) • (X (i + 1, a) : FockN r) :=
  mkDerivation_X ℂ _ (i, a)

/-- **`L₋₁` is the translation derivation**, at every nonzero level. -/
theorem LvirN_neg_one_apply (r : ℕ) (k : ℂ) (hk : k ≠ 0) (p : FockN r) :
    LvirN r k (-1) p = dN r p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : (MvPolynomial.C c : FockN r) = c • vacuumN r := by
      rw [vacuumN, MvPolynomial.smul_eq_C_mul, mul_one]
    rw [hC, map_smul, LvirN_vacuum r k (by norm_num), smul_zero, Derivation.map_smul, vacuumN,
      Derivation.map_one_eq_zero, smul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p ia h =>
    obtain ⟨i, a⟩ := ia
    have hosc : p * X (i, a) = oscN r k a (-(i : ℤ) - 1) p := by
      rw [oscN_apply_neg r k a (by omega),
        show (-(-(i : ℤ) - 1) - 1).toNat = i from by omega, mul_comm]
    have hs : (-((-(i : ℤ) - 1 : ℤ) : ℂ)) = (i : ℂ) + 1 := by push_cast; ring
    have hL : LvirN r k (-1) (p * X (i, a))
        = ((i : ℂ) + 1) • (X (i + 1, a) * p) + X (i, a) * LvirN r k (-1) p := by
      rw [hosc, LvirN_oscN r k hk a (-1) (-(i : ℤ) - 1) p, hs,
        oscN_apply_neg r k a (by omega : (-1 : ℤ) + (-(i : ℤ) - 1) < 0),
        oscN_apply_neg r k a (by omega : -(i : ℤ) - 1 < 0),
        show (-((-1 : ℤ) + (-(i : ℤ) - 1)) - 1).toNat = i + 1 from by omega,
        show (-(-(i : ℤ) - 1) - 1).toNat = i from by omega]
    rw [hL, h, Derivation.leibniz, dN_X, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_comm p]

/-- `L₋₁` of the bosons with a background charge is the translation derivation. -/
theorem backgroundChargeVOA_L_neg_one_apply (r : ℕ) (k : ℂ) (hk : k ≠ 0) (lam : Fin r → ℂ)
    (p : FockN r) : (backgroundChargeVOA r k hk lam).L (-1) p = dN r p := by
  rw [backgroundChargeVOA_L_neg_one]
  change mode (YN r k (ωN r k)) (-1 + 1) p = _
  rw [← LvirN_eq_mode_YN_omega, LvirN_neg_one_apply r k hk]

end HeisenbergN

end VOA
