/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.ScreeningKernel
import VOA.Core.SuperAutomorphism
import VOA.Core.SuperSkewSymmetry
import VOA.Foundations.OperatorInsertion

/-!
# Nonnegative modes and zero modes in a super near-VOA

For homogeneous `u` and `v` and `m ≥ 0` the commutator of `u₍ₘ₎` with any mode of `v` involves only
the products `u₍ⱼ₎ v` with `j ≤ m`:

  `u₍ₘ₎ (v₍ₛ₎ w) = ε(u, v) v₍ₛ₎ (u₍ₘ₎ w) + ∑_{j ≤ m} C(m, j) (u₍ⱼ₎ v)₍ₘ₊ₛ₋ⱼ₎ w`.

For `m = 0` this says that the zero mode `a₍₀₎` of a state of parity `p` is a derivation of parity
`p` of all products.  The zero mode of a derivative `L₋₁ x` vanishes, and on the conformal vector
`ω` the zero mode of a Virasoro primary `a` of weight `h` is `(h - 1) L₋₁ a`.  So the zero mode of
a primary of weight one is a derivation that annihilates `ω`.  For an even state these are the two
hypotheses `IsSuperScreening.leibniz` and `IsSuperScreening.conformal` of `Core.ScreeningKernel`,
which therefore hold for every even primary of weight one.

## Main declarations

* `SuperNearVOA.smul_natCast_smul_homog` — **the commutator formula for a nonnegative mode**, with
  an explicit range of summation; `mode_commutatorε` is the version for all modes.
* `SuperNearVOA.smul_natCast_smul` — the same formula when the second state is not homogeneous.
* `SuperNearVOA.smul_zero_smul` — **zero modes are derivations**; `smul_zero_smul_homog` is the
  version for a homogeneous second state.
* `SuperNearVOA.smul_L_neg_one_zero` — the zero mode of a derivative vanishes.
* `SuperNearVOA.smul_zero_conformalVector` — the zero mode of a primary on the conformal vector.
* `SuperNearVOA.L_conformalVector_of_pos` — the positive modes `L_m` on the conformal vector.
* `Screening.isSuperScreening_of_primary` — **an even primary of weight one is a screening
  current.**

## References

* V. Kac, *Vertex algebras for beginners*, 2nd edition, Amer. Math. Soc. (1998), Chapter 4.
-/

open Module (End)

namespace VOA

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

namespace SuperNearVOA

variable (V : SuperNearVOA 𝒱)

/-- The zero mode of a derivative vanishes. -/
theorem smul_L_neg_one_zero (x y : 𝒱) : V.smul (V.L (-1) x) 0 y = 0 := by
  rw [V.smul_T_applyε, neg_zero, zero_smul]

/-- **The commutator formula for a nonnegative mode**:
`u₍ₘ₎ (v₍ₛ₎ w) = ε(u, v) v₍ₛ₎ (u₍ₘ₎ w) + ∑_{j ≤ m} C(m, j) (u₍ⱼ₎ v)₍ₘ₊ₛ₋ⱼ₎ w`. -/
theorem smul_natCast_smul_homog {p q : ZMod 2} {u v : 𝒱} (hu : u ∈ V.parity p) (hv : v ∈ V.parity q)
    (m : ℕ) (s : ℤ) (w : 𝒱) :
    V.smul u (m : ℤ) (V.smul v s w) =
      koszul p q • V.smul v s (V.smul u (m : ℤ) w) +
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) • V.smul (V.smul u (j : ℤ) v) (m + s - j) w := by
  obtain ⟨N, hN, h⟩ := commBoundε V hu hv m s
  have hcomm := LinearMap.congr_fun h w
  rw [modeBracketε_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.mul_apply, End.mul_apply,
    LinearMap.sum_apply, sub_eq_iff_eq_add'] at hcomm
  refine hcomm.trans (congrArg _ ?_)
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (gBinom (m : ℤ) j •
    mode (V.Y (V.smul u (j : ℤ) v)) ((m : ℤ) + s - (j : ℤ))) w) N]
  -- Both sums can be extended to a common range.
  rw [Finset.sum_subset (Finset.range_mono (le_max_left N (m + 1))) fun j _ hj => ?_,
    Finset.sum_subset (Finset.range_mono (le_max_right N (m + 1))) fun j _ hj => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt j m with hjm | hjm
    · rw [gBinom_natCast_eq_choose hjm]
      rfl
    · rw [gBinom, Finset.prod_eq_zero (Finset.mem_range.mpr hjm) (by push_cast; ring), zero_div,
        Nat.choose_eq_zero_of_lt hjm, Nat.cast_zero, zero_smul, zero_smul, LinearMap.zero_apply]
  · rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hj; omega), Nat.cast_zero,
      zero_smul]
  · rw [Finset.mem_range, not_lt] at hj
    rw [hN j hj, map_zero, mode_zero, smul_zero, LinearMap.zero_apply]

/-- The commutator formula for a nonnegative mode of a state of parity `p`, when the second state is
arbitrary: the Koszul sign becomes a Koszul operator. -/
theorem smul_natCast_smul {p : ZMod 2} {u : 𝒱} (hu : u ∈ V.parity p) (m : ℕ) (v : 𝒱) (s : ℤ)
    (w : 𝒱) :
    V.smul u (m : ℤ) (V.smul v s w) =
      V.smul (V.toParityGrading.koszulOp p v) s (V.smul u (m : ℤ) w) +
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) • V.smul (V.smul u (j : ℤ) v) (m + s - j) w := by
  obtain ⟨v₀, h₀, v₁, h₁, rfl⟩ := V.toParityGrading.exists_parity_decomp v
  rw [map_add, V.toParityGrading.koszulOp_homog p h₀, V.toParityGrading.koszulOp_homog p h₁]
  simp only [V.smul_add_left, V.smul_add_right, V.smul_smul_left, smul_add,
    Finset.sum_add_distrib, V.smul_natCast_smul_homog hu h₀, V.smul_natCast_smul_homog hu h₁]
  abel

/-- The zero mode of a state of parity `p` passes the modes of a state of parity `q`. -/
theorem smul_zero_smul_homog {p q : ZMod 2} {a u : 𝒱} (ha : a ∈ V.parity p) (hu : u ∈ V.parity q)
    (n : ℤ) (v : 𝒱) :
    V.smul a 0 (V.smul u n v) =
      V.smul (V.smul a 0 u) n v + koszul p q • V.smul u n (V.smul a 0 v) := by
  have h := V.smul_natCast_smul_homog ha hu 0 n v
  simpa [add_comm] using h

/-- **The zero mode of a state of parity `p` is a derivation of parity `p` of all products.** -/
theorem smul_zero_smul {p : ZMod 2} {a : 𝒱} (ha : a ∈ V.parity p) (u : 𝒱) (n : ℤ) (v : 𝒱) :
    V.smul a 0 (V.smul u n v) =
      V.smul (V.smul a 0 u) n v + V.smul (V.toParityGrading.koszulOp p u) n (V.smul a 0 v) := by
  have h := V.smul_natCast_smul ha 0 u n v
  simpa [add_comm] using h

/-- The zero mode of a Virasoro primary `a` of weight `h` maps the conformal vector to
`(h - 1) L₋₁ a`. -/
theorem smul_zero_conformalVector {p : ZMod 2} {a : 𝒱} (ha : a ∈ V.parity p) {h : ℂ}
    (hwt : a ∈ V.grading h) (hprim : ∀ k : ℕ, 1 ≤ k → V.L (k : ℤ) a = 0) :
    V.smul a 0 V.conformalVector = (h - 1) • V.L (-1) a := by
  have hmode : ∀ j : ℕ, V.smul V.conformalVector ((0 + j : ℕ) : ℤ) a = V.L ((j : ℤ) - 1) a := by
    intro j
    rw [V.L_def, zero_add, sub_add_cancel]
    rfl
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, V.superSkew_mode_nat ha V.conformal_parity 0,
    koszul_zero_right, one_smul,
    finsum_eq_sum_of_support_subset _ (s := Finset.range 2) fun j hj => ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, hmode, hmode]
    simp only [Nat.cast_zero, Nat.cast_one, zero_sub, sub_self, Nat.factorial_zero,
      Nat.factorial_one, inv_one, mul_one, pow_zero, pow_one, zero_add, End.one_apply,
      V.L0_eigenvalue hwt, map_smul, smul_smul]
    rw [← add_smul]
    congr 1
    ring
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    refine hj ?_
    dsimp only
    rw [hmode, show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, hprim (j - 1) (by omega), map_zero,
      smul_zero]

/-- The positive modes `L_m` on the conformal vector: only `L₂ ω = (c / 2) 𝟙` is nonzero. -/
theorem L_conformalVector_of_pos {m : ℤ} (hm : 0 < m) :
    V.L m V.conformalVector = if m = 2 then (V.centralCharge / 2) • V.vacuum else 0 := by
  have hvac (k : ℤ) (hk : -1 ≤ k) : V.L k V.vacuum = 0 := V.smul_vacuum_eq_zero _ (by omega)
  have h := DFunLike.congr_fun (V.virasoro_L m (-2)) V.vacuum
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, hvac m (by omega), map_zero, sub_zero,
    show V.L (-2) V.vacuum = V.conformalVector from V.smul_neg_one_vacuum _, LinearMap.add_apply,
    LinearMap.smul_apply, hvac _ (by omega), smul_zero, zero_add] at h
  rw [h]
  by_cases hm2 : m = 2
  · subst hm2
    rw [ite_eq_left (by norm_num), ite_eq_left rfl, LinearMap.smul_apply, Module.End.one_apply]
    congr 1
    push_cast
    ring
  · rw [ite_eq_right (by omega), ite_eq_right hm2, LinearMap.zero_apply]

end SuperNearVOA

/-- **An even Virasoro primary of weight one is a screening current**: its zero mode is a
derivation that annihilates the conformal vector. -/
theorem Screening.isSuperScreening_of_primary (V : SuperNearVOA 𝒱) {a : 𝒱}
    (hwt : a ∈ V.grading 1) (heven : a ∈ V.parity 0)
    (hprim : ∀ k : ℕ, 1 ≤ k → V.L (k : ℤ) a = 0) : IsSuperScreening V a where
  weight_one := hwt
  even := heven
  leibniz u n v := by
    have h := V.smul_zero_smul heven u n v
    rwa [ParityGrading.koszulOp_zero_apply] at h
  conformal := by
    have h := V.smul_zero_conformalVector heven hwt hprim
    rwa [sub_self, zero_smul] at h

end VOA
