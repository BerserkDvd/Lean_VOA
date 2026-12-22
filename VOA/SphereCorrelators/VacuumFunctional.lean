/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.InvariantFormCanonical
import VOA.Core.SuperAutomorphism
import VOA.Core.SuperSkewSymmetry

/-!
# Vacuum functionals

Correlation functions on the sphere need one datum besides the vertex algebra: the expectation value
`ω(u)` of a single state, a linear functional on the state space.  This file isolates the properties
of `ω` that the theory uses.  A `VacuumFunctional` is even, takes the value `1` on the vacuum, and
satisfies

  `ω(u) = 0` and `k < 0` imply `ω(u₍ₖ₎ x) = 0` for all `x`,

that is, the creation modes of a state without expectation value annihilate the out-vacuum.  It
follows that `ω(u₍₋₁₎ x) = ω(u) ω(x)`, that `ω` vanishes on derivatives, and that
`ω(u₍ₘ₎ v) = ± (-1)^(m + 1) ω(v₍ₘ₎ u)`.  A `MobiusVacuumFunctional` satisfies in addition
`ω(L₁ x) = 0`; then `ω` is invariant under the whole of `𝔰𝔩₂`, spanned by `L₋₁`, `L₀`, `L₁`.

If the states of weight zero are the multiples of the vacuum and all other weights have positive
real part, the coefficient of the vacuum is a vacuum functional; it is Möbius invariant if
`L₁ 𝒱₁ = 0`.  This covers ordinary and super vertex operator algebras.  With other states of weight
zero, every character of the algebra that they form gives a vacuum functional.  The definition does
not ask for any of these conditions, so it also applies to algebras with weights that are unbounded
below, once a functional is given.

## Main declarations

* `VacuumFunctional`, `MobiusVacuumFunctional` — the two structures.
* `VacuumFunctional.map_smul_neg_one`, `map_smul_le_neg_two`, `map_Lneg1`, `map_smul_symm` — the
  consequences listed above; `map_smul_symm'` is the last one for arbitrary states.
* `MobiusVacuumFunctional.map_L_of_le_one` — `ω ∘ L_n = 0` for all `n ≤ 1`.
* `VacuumFunctional.ofCharacter` — **vacuum functionals from characters of the algebra of states of
  weight zero.**
* `VacuumFunctional.ofWeightZero` — **the coefficient of the vacuum as a vacuum functional**, with
  the special cases `VacuumFunctional.ofVOA`, `ofSuperVOA` and
  `MobiusVacuumFunctional.ofVOA`, `ofSuperVOA`.
* `VacuumFunctional.ofVOA_of_mem_ne`, `ofSuperVOA_of_mem_ne` and
  `MobiusVacuumFunctional.map_of_mem_ne` — these functionals vanish on states of nonzero weight.
* `UniqueVacuum`, `UniqueVacuum.vacuumFunctional` — the same for a super near-VOA in which the
  vacuum spans the weight zero; by `UniqueVacuum.eq_vacuumFunctional` this is the only vacuum
  functional that vanishes on states of nonzero weight.
* `UniqueVacuum.mobius`, `UniqueVacuum.L_one_eq_zero` — it is Möbius invariant if and only if `L₁`
  vanishes on the states of weight one.
* `VacuumFunctional.map_L0`, `VacuumFunctional.map_of_weight_preserving` — a functional with this
  property vanishes on the image of `L₀` and, if the vacuum spans the weight zero, on the image of
  every operator that preserves the weight and annihilates the vacuum.
-/

open scoped BigOperators

namespace VOA

universe u

/-- Every state is the sum of its even and its odd part. -/
theorem SuperNearVOA.parProj_zero_add_one {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (V : SuperNearVOA 𝒱) (u : 𝒱) : V.parProj 0 u + V.parProj 1 u = u := by
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := V.toParityGrading.exists_parity_decomp u
  rw [map_add, map_add, V.parProj_of_mem h₀, V.parProj_of_mem h₁,
    V.parProj_of_mem_ne one_ne_zero h₁, V.parProj_of_mem_ne zero_ne_one h₀, add_zero, zero_add]

/-- The vacuum acts as the identity in mode `-1` and by zero in the other modes. -/
private theorem smul_vacuum_left {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] (V : SuperNearVOA 𝒱)
    (n : ℤ) (v : 𝒱) : V.smul V.vacuum n v = if n = -1 then v else 0 := by
  rw [SuperVertexAlgebra.smul_def, V.vacuum_Y, mode_one]
  split_ifs <;> simp

end VOA

namespace VOA.SphereCorrelators

universe u

/-- A **vacuum functional** on a super near-VOA: an even linear functional `ω` with `ω(𝟙) = 1` that
vanishes on `u₍ₖ₎ x` whenever `k < 0` and `ω(u) = 0`. -/
structure VacuumFunctional {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] (V : SuperNearVOA 𝒱) where
  /-- The underlying linear functional. -/
  toLinearMap : 𝒱 →ₗ[ℂ] ℂ
  /-- Normalization: `ω(𝟙) = 1`. -/
  map_vacuum : toLinearMap V.vacuum = 1
  /-- `ω` vanishes on odd states. -/
  map_odd : ∀ u : 𝒱, u ∈ V.parity 1 → toLinearMap u = 0
  /-- If `ω(u) = 0` and `k < 0`, then `ω(u₍ₖ₎ x) = 0` for all `x`. -/
  map_smul_neg : ∀ u : 𝒱, toLinearMap u = 0 → ∀ k : ℤ, k < 0 → ∀ x : 𝒱,
    toLinearMap (V.smul u k x) = 0

/-- A **Möbius-invariant vacuum functional**: in addition `ω(L₁ x) = 0`.  Then `ω(L_n x) = 0` for
all `n ≤ 1`, see `MobiusVacuumFunctional.map_L_of_le_one`. -/
structure MobiusVacuumFunctional {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (V : SuperNearVOA 𝒱) extends VacuumFunctional V where
  /-- Invariance under special conformal transformations: `ω(L₁ x) = 0`. -/
  map_L1 : ∀ x : 𝒱, toLinearMap (V.L 1 x) = 0

namespace VacuumFunctional

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱}

instance : FunLike (VacuumFunctional V) 𝒱 ℂ where
  coe ω := ω.toLinearMap
  coe_injective := by
    intro ω₁ ω₂ h
    cases ω₁; cases ω₂
    congr
    exact DFunLike.coe_injective h

instance : LinearMapClass (VacuumFunctional V) ℂ 𝒱 ℂ where
  map_add ω := ω.toLinearMap.map_add
  map_smulₛₗ ω := ω.toLinearMap.map_smul

@[simp] theorem coe_toLinearMap (ω : VacuumFunctional V) (x : 𝒱) : ω.toLinearMap x = ω x := rfl

@[simp] theorem apply_vacuum (ω : VacuumFunctional V) : ω V.vacuum = 1 := ω.map_vacuum

theorem apply_odd (ω : VacuumFunctional V) {u : 𝒱} (hu : u ∈ V.parity 1) : ω u = 0 :=
  ω.map_odd u hu

theorem apply_smul_neg (ω : VacuumFunctional V) {u : 𝒱} (hu : ω u = 0) {k : ℤ} (hk : k < 0)
    (x : 𝒱) : ω (V.smul u k x) = 0 :=
  ω.map_smul_neg u hu k hk x

/-- The projection `u ↦ u - ω(u) 𝟙` onto the kernel of `ω`. -/
noncomputable def kerPart (ω : VacuumFunctional V) : 𝒱 →ₗ[ℂ] 𝒱 where
  toFun u := u - ω u • V.vacuum
  map_add' u v := by simp [add_smul]; abel
  map_smul' c u := by simp [mul_smul, smul_sub]

theorem kerPart_apply (ω : VacuumFunctional V) (u : 𝒱) :
    ω.kerPart u = u - ω u • V.vacuum := rfl

@[simp] theorem map_kerPart (ω : VacuumFunctional V) (u : 𝒱) : ω (ω.kerPart u) = 0 := by
  rw [kerPart_apply, map_sub, map_smul, smul_eq_mul, ω.apply_vacuum, mul_one, sub_self]

@[simp] theorem kerPart_vacuum (ω : VacuumFunctional V) : ω.kerPart V.vacuum = 0 := by
  rw [kerPart_apply, ω.apply_vacuum, one_smul, sub_self]

theorem kerPart_eq_self_of_map_zero (ω : VacuumFunctional V) {u : 𝒱} (hu : ω u = 0) :
    ω.kerPart u = u := by
  rw [kerPart_apply, hu, zero_smul, sub_zero]

/-- The projection to the kernel preserves the parity. -/
theorem kerPart_mem_parity (ω : VacuumFunctional V) {p : ZMod 2} {u : 𝒱} (hu : u ∈ V.parity p) :
    ω.kerPart u ∈ V.parity p := by
  rcases zmod2_cases p with rfl | rfl
  · rw [kerPart_apply]
    exact Submodule.sub_mem _ hu (Submodule.smul_mem _ _ V.vacuum_parity)
  · rw [ω.kerPart_eq_self_of_map_zero (ω.apply_odd hu)]
    exact hu

/-- The projection to the kernel commutes with the parity projections. -/
theorem parProj_kerPart (ω : VacuumFunctional V) (p : ZMod 2) (u : 𝒱) :
    V.parProj p (ω.kerPart u) = ω.kerPart (V.parProj p u) := by
  rcases zmod2_cases p with rfl | rfl
  · rw [kerPart_apply, kerPart_apply, map_sub, map_smul, V.parProj_of_mem V.vacuum_parity]
    have hmap : ω u = ω (V.parProj 0 u) := by
      conv_lhs => rw [← V.parProj_zero_add_one u]
      rw [map_add, ω.apply_odd (V.parProj_mem 1 u), add_zero]
    rw [hmap]
  · rw [kerPart_apply, map_sub, map_smul,
      V.parProj_of_mem_ne (by decide : (0 : ZMod 2) ≠ 1) V.vacuum_parity, smul_zero, sub_zero,
      ω.kerPart_eq_self_of_map_zero (ω.apply_odd (V.parProj_mem 1 u))]

/-- A vacuum functional vanishes on derivatives. -/
theorem map_Lneg1 (ω : VacuumFunctional V) (x : 𝒱) : ω (V.L (-1) x) = 0 := by
  have h1 := V.creation_powε (ω.kerPart x) 1
  simp only [Nat.cast_one, Nat.factorial_one, inv_one, one_smul, pow_one] at h1
  have hL : V.L (-1) (ω.kerPart x) = V.L (-1) x := by
    rw [kerPart_apply, map_sub, map_smul, V.L_neg_one_vacuumε, smul_zero, sub_zero]
  rw [← hL, ← h1]
  exact ω.apply_smul_neg (ω.map_kerPart x) (by omega : (-1 : ℤ) - 1 < 0) V.vacuum

/-- A vacuum functional vanishes on iterated derivatives. -/
theorem map_Lneg1_pow (ω : VacuumFunctional V) {k : ℕ} (hk : k ≠ 0) (x : 𝒱) :
    ω ((V.L (-1) ^ k) x) = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ', Module.End.mul_apply]
  exact ω.map_Lneg1 _

/-- **Factorization on normally ordered products**: `ω(u₍₋₁₎ x) = ω(u) ω(x)`. -/
theorem map_smul_neg_one (ω : VacuumFunctional V) (u x : 𝒱) :
    ω (V.smul u (-1) x) = ω u * ω x := by
  have hu : u = ω.kerPart u + ω u • V.vacuum := by
    rw [kerPart_apply, sub_add_cancel]
  conv_lhs => rw [hu]
  rw [V.smul_add_left, V.smul_smul_left, smul_vacuum_left V]
  simp only [↓reduceIte, map_add, map_smul, smul_eq_mul,
    ω.apply_smul_neg (ω.map_kerPart u) (by omega : (-1 : ℤ) < 0) x, zero_add]

/-- `ω(u₍ₖ₎ x) = 0` for every `k ≤ -2` and all `u`. -/
theorem map_smul_le_neg_two (ω : VacuumFunctional V) (u x : 𝒱) {k : ℤ} (hk : k ≤ -2) :
    ω (V.smul u k x) = 0 := by
  have hu : u = ω.kerPart u + ω u • V.vacuum := by
    rw [kerPart_apply, sub_add_cancel]
  conv_lhs => rw [hu]
  have hne : k ≠ -1 := by omega
  rw [V.smul_add_left, V.smul_smul_left, smul_vacuum_left V, ite_eq_right_iff.mpr (fun h =>
    absurd h hne), smul_zero, add_zero]
  exact ω.apply_smul_neg (ω.map_kerPart u) (by omega) x

/-- **Skew-symmetry under a vacuum functional**: for homogeneous `u` and `v`,
`ω(u₍ₘ₎ v) = ε(u, v) (-1)^(m + 1) ω(v₍ₘ₎ u)`. -/
theorem map_smul_symm (ω : VacuumFunctional V) {p q : ZMod 2} {u v : 𝒱}
    (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (m : ℤ) :
    ω (V.smul u m v) = (koszul p q * negOnePow (m + 1)) * ω (V.smul v m u) := by
  rw [V.superSkew_mode hu hv m, map_smul, smul_eq_mul,
    map_finsum ω (V.superSkew_finite_support u v m)]
  rw [finsum_eq_single _ (0 : ℕ)]
  · simp [mul_assoc]
  · intro j hj
    rw [map_smul, smul_eq_mul, ω.map_Lneg1_pow hj, mul_zero]

/-- Skew-symmetry under a vacuum functional for states that need not be homogeneous: the Koszul sign
only depends on the parity of `v`, because `ω` vanishes on odd states. -/
theorem map_smul_symm' (ω : VacuumFunctional V) (u v : 𝒱) (m : ℤ) :
    ω (V.smul u m v) = negOnePow (m + 1) * ω (V.smul (V.toParityGrading.koszulOp 1 v) m u) := by
  have key {p q : ZMod 2} {u v : 𝒱} (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) :
      ω (V.smul u m v) =
        negOnePow (m + 1) * ω (V.smul (V.toParityGrading.koszulOp 1 v) m u) := by
    have hodd (h : q + p = 1) : ω (V.smul v m u) = 0 := by
      have h' := V.smul_mem_parity hv hu m
      rw [h] at h'
      exact ω.apply_odd h'
    rw [ω.map_smul_symm hu hv, V.toParityGrading.koszulOp_homog 1 hv, V.smul_smul_left, map_smul,
      smul_eq_mul]
    rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl
    · simp
    · rw [hodd (by decide), mul_zero, mul_zero, mul_zero]
    · simp
    · ring
  obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := V.toParityGrading.exists_parity_decomp u
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := V.toParityGrading.exists_parity_decomp v
  simp only [map_add, V.smul_add_left, V.smul_add_right, mul_add, key hu₀ hv₀, key hu₀ hv₁,
    key hu₁ hv₀, key hu₁ hv₁]
  ring

/-- Skew-symmetry for a nonnegative mode, with a natural-number exponent. -/
theorem map_smul_symm_nat (ω : VacuumFunctional V) {p q : ZMod 2} {u v : 𝒱}
    (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (m : ℕ) :
    ω (V.smul u (m : ℤ) v) = (koszul p q * (-1 : ℂ) ^ (m + 1)) * ω (V.smul v (m : ℤ) u) := by
  rw [ω.map_smul_symm hu hv (m : ℤ),
    show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    VertexOperatorAlgebra.negOnePow_eq_zpow, zpow_natCast]

/-- A nonnegative mode depends on a state only through its projection to the kernel. -/
theorem map_smul_kerPart_nat (ω : VacuumFunctional V) (u v : 𝒱) (m : ℕ) :
    ω (V.smul (ω.kerPart u) (m : ℤ) v) = ω (V.smul u (m : ℤ) v) := by
  have hne : (m : ℤ) ≠ -1 := by omega
  rw [kerPart_apply, sub_eq_add_neg, ← neg_smul, V.smul_add_left, V.smul_smul_left,
    smul_vacuum_left V, ite_eq_right hne, smul_zero, add_zero]

/-! ## The coefficient of the vacuum -/

/-- A functional that vanishes on the states of nonzero weight sees only the component of weight
zero. -/
theorem map_wtProj_zero (V : SuperNearVOA 𝒱) {ω : 𝒱 →ₗ[ℂ] ℂ}
    (hne : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0) (x : 𝒱) : ω (V.wtProj 0 x) = ω x := by
  obtain ⟨s, hs, hs0⟩ := V.exists_sum_wtProj x
  conv_rhs => rw [← hs, map_sum]
  exact (Finset.sum_eq_single 0 (fun h _ hh => hne h hh _ (V.wtProj_mem h x))
    fun h => by rw [hs0 0 h, map_zero]).symm

/-- A vacuum functional that vanishes on the states of nonzero weight vanishes on the image of
`L₀`. -/
theorem map_L0 (ω : VacuumFunctional V) (hne : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0) (x : 𝒱) :
    ω (V.L 0 x) = 0 := by
  obtain ⟨s, hs, -⟩ := V.exists_sum_wtProj x
  rw [← hs, map_sum, map_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [V.L0_eigenvalue (V.wtProj_mem h x), map_smul]
  rcases eq_or_ne h 0 with rfl | hh
  · rw [zero_smul]
  · rw [hne h hh _ (V.wtProj_mem h x), smul_zero]

/-- **Vacuum functionals from the states of weight zero.**  If all weights other than zero have
positive real part, the states of weight zero form an algebra under `u₍₋₁₎ x`.  A functional that
vanishes on all other weights is a vacuum functional as soon as it is a character of this algebra.
This condition is also necessary, by `VacuumFunctional.map_smul_neg_one`. -/
noncomputable def ofCharacter (V : SuperNearVOA 𝒱) (ω : 𝒱 →ₗ[ℂ] ℂ) (h1 : ω V.vacuum = 1)
    (hmul : ∀ u ∈ V.grading 0, ∀ x ∈ V.grading 0, ω (V.smul u (-1) x) = ω u * ω x)
    (hne : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → V.grading h ≠ ⊥ → 0 < h.re) : VacuumFunctional V where
  toLinearMap := ω
  map_vacuum := h1
  map_odd u hu := by
    -- Let `a` be the component of weight zero of `u`.  The products `a₍ₘ₎ a` with `m ≥ 0` have
    -- negative weight, so skew-symmetry gives `a₍₋₁₎ a = -a₍₋₁₎ a`.
    have ha := V.wtProj_mem 0 u
    have hodd := V.wtProj_mem_parity 0 hu
    have hskew := V.superSkew_mode hodd hodd (-1)
    rw [finsum_eq_single _ 0 fun j hj => ?_, koszul_one_one, Nat.cast_zero, add_zero,
      neg_add_cancel, show negOnePow 0 = 1 from ite_eq_left Even.zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, mul_one, one_smul, pow_zero, Module.End.one_apply,
      neg_one_smul] at hskew
    · have h := congrArg ω hskew
      rw [map_neg, self_eq_neg, hmul _ ha _ ha] at h
      rw [← map_wtProj_zero V hne]
      exact mul_self_eq_zero.mp h
    · have hmem := V.smul_mem_grading ha ha (-1 + j)
      rw [show (0 : ℂ) + 0 - ((-1 + (j : ℤ) : ℤ) : ℂ) - 1 = -j by push_cast; ring] at hmem
      have hbot : V.grading (-j) = ⊥ := by
        by_contra hb
        have := hpos _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hj)) hb
        rw [Complex.neg_re, Complex.natCast_re] at this
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      rw [hbot, Submodule.mem_bot] at hmem
      rw [hmem, map_zero, smul_zero]
  map_smul_neg u hu k hk x := by
    -- It is enough to treat homogeneous components `a` of `u` and `b` of `x`.
    have key : ∀ g h : ℂ, ω (V.smul (V.wtProj g u) k (V.wtProj h x)) = 0 := by
      intro g h
      by_cases hg : V.grading g = ⊥
      · have := V.wtProj_mem g u
        rw [hg, Submodule.mem_bot] at this
        rw [this, V.smul_zero_leftε, map_zero]
      by_cases hh : V.grading h = ⊥
      · have := V.wtProj_mem h x
        rw [hh, Submodule.mem_bot] at this
        rw [this, V.smul_zero_rightε, map_zero]
      by_cases hz : g + h - k - 1 = 0
      · -- The product has weight zero only if both factors do, and then `k = -1`.
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
        have hre := congrArg Complex.re hz
        simp only [Complex.add_re, Complex.sub_re, Complex.intCast_re, Complex.one_re,
          Complex.zero_re] at hre
        have nonneg (a : ℂ) (ha : V.grading a ≠ ⊥) : 0 ≤ a.re := by
          by_cases h0 : a = 0
          · rw [h0, Complex.zero_re]
          · exact (hpos a h0 ha).le
        obtain rfl : g = 0 := by
          by_contra h0
          linarith [hpos g h0 hg, nonneg h hh]
        obtain rfl : h = 0 := by
          by_contra h0
          linarith [hpos h h0 hh, nonneg 0 hg]
        obtain rfl : k = -1 := by
          have : (k : ℂ) = -1 := by linear_combination -hz
          exact_mod_cast this
        rw [hmul _ (V.wtProj_mem 0 u) _ (V.wtProj_mem 0 x), map_wtProj_zero V hne, hu, zero_mul]
      · exact hne _ hz _ (V.smul_mem_grading (V.wtProj_mem g u) (V.wtProj_mem h x) k)
    obtain ⟨s, hs, -⟩ := V.exists_sum_wtProj u
    obtain ⟨t, ht, -⟩ := V.exists_sum_wtProj x
    have hsum : V.smul u k x = ∑ g ∈ s, ∑ h ∈ t, V.smul (V.wtProj g u) k (V.wtProj h x) := by
      have hl : ∀ y, V.smul u k y = ∑ g ∈ s, V.smul (V.wtProj g u) k y := fun y => by
        conv_lhs => rw [← hs]
        exact map_sum (AddMonoidHom.mk' (V.smul · k y) fun a b => V.smul_add_left a b k y) _ _
      rw [hl]
      refine Finset.sum_congr rfl fun g _ => ?_
      conv_lhs => rw [← ht]
      exact map_sum (mode (V.Y _) k) _ _
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun h _ => key g h

@[simp] theorem ofCharacter_apply (V : SuperNearVOA 𝒱) (ω : 𝒱 →ₗ[ℂ] ℂ) (h1 : ω V.vacuum = 1)
    (hmul : ∀ u ∈ V.grading 0, ∀ x ∈ V.grading 0, ω (V.smul u (-1) x) = ω u * ω x)
    (hne : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → V.grading h ≠ ⊥ → 0 < h.re) (x : 𝒱) :
    ofCharacter V ω h1 hmul hne hpos x = ω x := rfl

/-- **The coefficient of the vacuum as a vacuum functional.**  Let `ω` be a functional that vanishes
on all weights other than zero, and suppose that every state `x` of weight zero is the multiple
`ω(x) 𝟙` of the vacuum.  If all weights other than zero have positive real part, `ω` is a vacuum
functional. -/
noncomputable def ofWeightZero (V : SuperNearVOA 𝒱) (ω : 𝒱 →ₗ[ℂ] ℂ) (h1 : ω V.vacuum = 1)
    (h0 : ∀ x ∈ V.grading 0, x = ω x • V.vacuum) (hne : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → V.grading h ≠ ⊥ → 0 < h.re) : VacuumFunctional V :=
  ofCharacter V ω h1 (fun u hu x _ => by
    conv_lhs => rw [h0 u hu]
    rw [V.smul_smul_left, map_smul, smul_vacuum_left V, ite_eq_left rfl, smul_eq_mul]) hne hpos

/-- If the states of weight zero are the multiples of the vacuum, a vacuum functional that vanishes
on the states of nonzero weight also vanishes on the image of every operator that preserves the
weight and annihilates the vacuum.  Examples of such operators are the zero mode of a state of
weight one and a BRST differential. -/
theorem map_of_weight_preserving (ω : VacuumFunctional V)
    (hne : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0)
    (h0 : ∀ x ∈ V.grading 0, ∃ c : ℂ, x = c • V.vacuum) {D : Module.End ℂ 𝒱}
    (hD : ∀ h, ∀ x ∈ V.grading h, D x ∈ V.grading h) (hvac : D V.vacuum = 0) (x : 𝒱) :
    ω (D x) = 0 := by
  obtain ⟨s, hs, -⟩ := V.exists_sum_wtProj x
  rw [← hs, map_sum, map_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rcases eq_or_ne h 0 with rfl | hh
  · obtain ⟨c, hc⟩ := h0 _ (V.wtProj_mem 0 x)
    rw [hc, map_smul, hvac, smul_zero, map_zero]
  · exact hne h hh _ (hD h _ (V.wtProj_mem h x))

/-- The case of the zero mode of a state of weight one. -/
theorem map_smul_zero_of_weight_one (ω : VacuumFunctional V)
    (hne : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0)
    (h0 : ∀ x ∈ V.grading 0, ∃ c : ℂ, x = c • V.vacuum) {J : 𝒱} (hJ : J ∈ V.grading 1) (x : 𝒱) :
    ω (V.smul J 0 x) = 0 :=
  ω.map_of_weight_preserving hne h0 (D := mode (V.Y J) 0) (fun h y hy => by
    have := V.smul_mem_grading hJ hy 0
    rwa [Int.cast_zero, sub_zero, add_sub_cancel_left] at this) ((V.creation J).2 0 le_rfl) x

/-- The coefficient of the vacuum vanishes on the states of nonzero complex weight. -/
theorem vacCoord_of_mem_grading_ne (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0) (h : ℂ)
    (hh : h ≠ 0) (x : 𝒱) (hx : x ∈ W.toSuper.toSuperNearVOA.grading h) :
    vacCoord W hne x = 0 := by
  change x ∈ W.toPreVertexAlgebra.gradingC h at hx
  by_cases hn : ∃ n : ℤ, (n : ℂ) = h
  · obtain ⟨n, rfl⟩ := hn
    rw [PreVertexAlgebra.gradingC_intCast] at hx
    exact vacCoord_of_mem_ne W hne (by exact_mod_cast hh) hx
  · rw [W.toPreVertexAlgebra.gradingC_of_not_int hn, Submodule.mem_bot] at hx
    rw [hx, map_zero]

/-- The vacuum functional of a vertex operator algebra: the coefficient of the vacuum. -/
noncomputable def ofVOA (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0) :
    VacuumFunctional W.toSuper.toSuperNearVOA :=
  ofWeightZero _ (vacCoord W hne) (vacCoord_vacuum W hne)
    (fun x hx => by
      have hx' : x ∈ W.grading 0 := by
        change x ∈ W.toPreVertexAlgebra.gradingC 0 at hx
        rwa [show (0 : ℂ) = ((0 : ℤ) : ℂ) by norm_num, PreVertexAlgebra.gradingC_intCast] at hx
      rw [← grade0_of_mem_zero W hx', grade0_eq_vacCoord_smul W hne x]
      congr 1
      rw [map_smul, vacCoord_vacuum, smul_eq_mul, mul_one])
    (vacCoord_of_mem_grading_ne W hne)
    (fun h hh hbot => by
      change W.toPreVertexAlgebra.gradingC h ≠ ⊥ at hbot
      by_cases hn : ∃ n : ℤ, (n : ℂ) = h
      · obtain ⟨n, rfl⟩ := hn
        rw [PreVertexAlgebra.gradingC_intCast] at hbot
        have h0 : n ≠ 0 := by exact_mod_cast hh
        have h1 : ¬ n < 0 := fun h => hbot (W.positivity n h)
        rw [Complex.intCast_re]
        exact_mod_cast lt_of_le_of_ne (not_lt.mp h1) h0.symm
      · exact absurd (W.toPreVertexAlgebra.gradingC_of_not_int hn) hbot)

@[simp] theorem ofVOA_apply (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0) (x : 𝒱) :
    ofVOA W hne x = vacCoord W hne x := rfl

theorem ofVOA_of_mem_ne (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0) (h : ℂ) (hh : h ≠ 0)
    (x : 𝒱) (hx : x ∈ W.toSuper.toSuperNearVOA.grading h) : ofVOA W hne x = 0 :=
  vacCoord_of_mem_grading_ne W hne h hh x hx

/-- The vacuum functional of a vertex operator algebra vanishes on the image of the zero mode of a
state of weight one. -/
theorem ofVOA_smul_zero (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0) {J : 𝒱}
    (hJ : J ∈ W.grading 1) (x : 𝒱) : ofVOA W hne (W.smul J 0 x) = 0 := by
  refine (ofVOA W hne).map_smul_zero_of_weight_one (ofVOA_of_mem_ne W hne)
    (fun y hy => ?_) (J := J) ?_ x
  · change y ∈ W.toPreVertexAlgebra.gradingC 0 at hy
    rw [← Int.cast_zero, PreVertexAlgebra.gradingC_intCast, W.vacuum_grade] at hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, hc.symm⟩
  · change J ∈ W.toPreVertexAlgebra.gradingC 1
    rwa [← Int.cast_one, PreVertexAlgebra.gradingC_intCast]

/-- The coefficient of the vacuum in the component of weight zero, for a super vertex operator
algebra; the super version of `vacCoord`. -/
noncomputable def superVacCoord (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0) :
    𝒱 →ₗ[ℂ] ℂ :=
  letI : DirectSum.Decomposition W.toSuperNearVOA.grading := W.toSuperNearVOA.wtDecomp
  ((LinearEquiv.toSpanNonzeroSingleton ℂ 𝒱 W.vacuum hne).symm.toLinearMap).comp
    ((LinearEquiv.ofEq _ _ W.vacuum_grade).toLinearMap.comp
      ((DirectSum.component ℂ ℂ (fun h => W.toSuperNearVOA.grading h) 0).comp
        (DirectSum.decomposeLinearEquiv W.toSuperNearVOA.grading).toLinearMap))

theorem wtProj_zero_eq_superVacCoord_smul (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (x : 𝒱) : W.toSuperNearVOA.wtProj 0 x = superVacCoord W hne x • W.vacuum := by
  let _ : DirectSum.Decomposition W.toSuperNearVOA.grading := W.toSuperNearVOA.wtDecomp
  have hkey := LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul ℂ 𝒱 W.vacuum hne
    ((LinearEquiv.ofEq _ _ W.vacuum_grade)
      ((DirectSum.component ℂ ℂ (fun h => W.toSuperNearVOA.grading h) 0)
        ((DirectSum.decomposeLinearEquiv W.toSuperNearVOA.grading) x)))
  exact hkey.symm

theorem superVacCoord_vacuum (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0) :
    superVacCoord W hne W.vacuum = 1 := by
  have h := wtProj_zero_eq_superVacCoord_smul W hne W.vacuum
  rw [W.toSuperNearVOA.wtProj_of_mem W.vacuum_mem] at h
  have hsub : (1 - superVacCoord W hne W.vacuum) • W.vacuum = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]; exact h
  rcases smul_eq_zero.mp hsub with hc | hv
  · exact (sub_eq_zero.mp hc).symm
  · exact absurd hv hne

theorem superVacCoord_of_mem_ne (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (h : ℂ) (hh : h ≠ 0) (x : 𝒱) (hx : x ∈ W.grading h) :
    superVacCoord W hne x = 0 := by
  have heq := wtProj_zero_eq_superVacCoord_smul W hne x
  rw [W.toSuperNearVOA.wtProj_of_mem_ne hh hx] at heq
  rcases smul_eq_zero.mp heq.symm with hc | hv
  · exact hc
  · exact absurd hv hne

/-- The vacuum functional of a super vertex operator algebra whose weights other than zero have
positive real part: the coefficient of the vacuum.  No relation between spin and statistics is
assumed. -/
noncomputable def ofSuperVOA (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → W.grading h ≠ ⊥ → 0 < h.re) :
    VacuumFunctional W.toSuperNearVOA :=
  ofWeightZero _ (superVacCoord W hne) (superVacCoord_vacuum W hne)
    (fun x hx => (W.toSuperNearVOA.wtProj_of_mem hx).symm.trans
      (wtProj_zero_eq_superVacCoord_smul W hne x))
    (superVacCoord_of_mem_ne W hne) hpos

@[simp] theorem ofSuperVOA_apply (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → W.grading h ≠ ⊥ → 0 < h.re) (x : 𝒱) :
    ofSuperVOA W hne hpos x = superVacCoord W hne x := rfl

theorem ofSuperVOA_of_mem_ne (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → W.grading h ≠ ⊥ → 0 < h.re) (h : ℂ) (hh : h ≠ 0) (x : 𝒱)
    (hx : x ∈ W.grading h) : ofSuperVOA W hne hpos x = 0 :=
  superVacCoord_of_mem_ne W hne h hh x hx

/-- The vacuum functional of a super vertex operator algebra vanishes on the image of every operator
that preserves the weight and annihilates the vacuum. -/
theorem ofSuperVOA_of_weight_preserving (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → W.grading h ≠ ⊥ → 0 < h.re) {D : Module.End ℂ 𝒱}
    (hD : ∀ h, ∀ x ∈ W.grading h, D x ∈ W.grading h) (hvac : D W.vacuum = 0) (x : 𝒱) :
    ofSuperVOA W hne hpos (D x) = 0 :=
  (ofSuperVOA W hne hpos).map_of_weight_preserving
    (ofSuperVOA_of_mem_ne W hne hpos)
    (fun y hy => ⟨_, (W.toSuperNearVOA.wtProj_of_mem hy).symm.trans
      (wtProj_zero_eq_superVacCoord_smul W hne y)⟩) hD hvac x

end VacuumFunctional

/-! ## The canonical vacuum functional -/

/-- A super near-VOA has a **unique vacuum** if the vacuum is nonzero and spans the states of weight
zero, and all other weights have positive real part. -/
structure UniqueVacuum {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] (V : SuperNearVOA 𝒱) :
    Prop where
  vacuum_ne_zero : V.vacuum ≠ 0
  weight_zero : V.grading 0 ≤ Submodule.span ℂ {V.vacuum}
  pos : ∀ h : ℂ, h ≠ 0 → V.grading h ≠ ⊥ → 0 < h.re

namespace UniqueVacuum

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱} (H : UniqueVacuum V)
include H

/-- A super near-VOA with a unique vacuum is a super vertex operator algebra. -/
def superVOA : SuperVertexOperatorAlgebra 𝒱 :=
  V.toSVOA (le_antisymm H.weight_zero ((Submodule.span_singleton_le_iff_mem _ _).mpr V.vacuum_mem))
    fun h hh => by
      by_contra hb
      exact lt_asymm hh (H.pos h (fun h0 => hh.ne (by rw [h0, Complex.zero_re])) hb)

/-- **The canonical vacuum functional**: the coefficient of the vacuum. -/
noncomputable def vacuumFunctional : VacuumFunctional V :=
  .ofSuperVOA H.superVOA H.vacuum_ne_zero H.pos

theorem vacuumFunctional_of_mem_ne (h : ℂ) (hh : h ≠ 0) (x : 𝒱) (hx : x ∈ V.grading h) :
    H.vacuumFunctional x = 0 :=
  VacuumFunctional.ofSuperVOA_of_mem_ne H.superVOA H.vacuum_ne_zero H.pos h hh x hx

/-- The canonical vacuum functional is the only one that vanishes on all states of nonzero
weight. -/
theorem eq_vacuumFunctional (ω : VacuumFunctional V)
    (hω : ∀ h ≠ 0, ∀ x ∈ V.grading h, ω x = 0) : ω = H.vacuumFunctional := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (H.weight_zero (V.wtProj_mem 0 x))
  refine (VacuumFunctional.map_wtProj_zero V hω x).symm.trans (Eq.trans ?_
    (VacuumFunctional.map_wtProj_zero V H.vacuumFunctional_of_mem_ne x))
  rw [← hc, map_smul, map_smul]
  exact congrArg _ (ω.map_vacuum.trans H.vacuumFunctional.map_vacuum.symm)

end UniqueVacuum

/-! ## Möbius-invariant vacuum functionals -/

namespace MobiusVacuumFunctional

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱}

theorem apply_L1 (ω : MobiusVacuumFunctional V) (x : 𝒱) :
    ω.toVacuumFunctional (V.L 1 x) = 0 := ω.map_L1 x

/-- Scale invariance `ω(L₀ x) = 0` follows from `ω(L₁ x) = 0`, `ω(L₋₁ x) = 0`,
and the Virasoro relation `[L₁, L₋₁] = 2 L₀`. -/
theorem map_L0 (ω : MobiusVacuumFunctional V) (x : 𝒱) :
    ω.toVacuumFunctional (V.L 0 x) = 0 := by
  have hvir := DFunLike.congr_fun (V.virasoro_L 1 (-1)) x
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at hvir
  have h0 : (1 : ℤ) + (-1 : ℤ) = 0 := by omega
  have hcc : (((1 : ℤ) : ℂ) ^ 3 - (1 : ℤ)) / 12 * V.centralCharge = 0 := by norm_num
  rw [h0] at hvir
  simp only [↓reduceIte, hcc, zero_smul, LinearMap.zero_apply, add_zero] at hvir
  have h2 : (((1 : ℤ) : ℂ) - (-1 : ℤ)) = 2 := by norm_num
  rw [h2] at hvir
  have happ := congrArg ω.toVacuumFunctional hvir
  rw [map_sub, map_smul, smul_eq_mul, ω.apply_L1,
    ω.toVacuumFunctional.map_Lneg1, sub_self] at happ
  exact (mul_eq_zero.mp happ.symm).resolve_left (by norm_num)

/-- A Möbius-invariant vacuum functional vanishes on the states of nonzero weight. -/
theorem map_of_mem_ne (ω : MobiusVacuumFunctional V) (h : ℂ) (hh : h ≠ 0) (x : 𝒱)
    (hx : x ∈ V.grading h) : ω.toVacuumFunctional x = 0 := by
  have h0 := ω.map_L0 x
  rw [V.L0_eigenvalue hx, map_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left hh

/-- The expectation value of the conformal vector vanishes. -/
theorem map_conformalVector (ω : MobiusVacuumFunctional V) :
    ω.toVacuumFunctional V.conformalVector = 0 :=
  ω.map_of_mem_ne 2 two_ne_zero _ V.conformal_mem

/-- Under a Möbius-invariant vacuum functional, `ω(Lₙ x) = 0` for every `n ≤ 1`. -/
theorem map_L_of_le_one (ω : MobiusVacuumFunctional V) {n : ℤ} (hn : n ≤ 1) (x : 𝒱) :
    ω.toVacuumFunctional (V.L n x) = 0 := by
  by_cases h1 : n = 1
  · subst h1; exact ω.apply_L1 x
  · by_cases h0 : n = 0
    · subst h0; exact ω.map_L0 x
    · by_cases hm1 : n = -1
      · subst hm1; exact ω.toVacuumFunctional.map_Lneg1 x
      · have hlt : n + 1 < 0 := by omega
        change ω.toVacuumFunctional (V.smul V.conformalVector (n + 1) x) = 0
        exact ω.toVacuumFunctional.apply_smul_neg ω.map_conformalVector hlt x

/-- The vacuum functional of a vertex operator algebra with `L₁ 𝒱₁ = 0` is Möbius invariant.  This
is also the condition for the existence of a nonzero invariant bilinear form. -/
noncomputable def ofVOA (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (hqp : ∀ v, v ∈ W.grading 1 → W.L 1 v = 0) :
    MobiusVacuumFunctional W.toSuper.toSuperNearVOA where
  __ := VacuumFunctional.ofVOA W hne
  map_L1 x := by
    classical
    let _ : DirectSum.Decomposition W.grading := W.isInternal.chooseDecomposition
    have hsum : ∑ n ∈ (DirectSum.decompose W.grading x).support,
        ((DirectSum.decompose W.grading x n : 𝒱)) = x :=
      DirectSum.sum_support_decompose W.grading x
    have hL1 : W.toSuper.toSuperNearVOA.L 1 x = W.L 1 x := rfl
    change vacCoord W hne (W.toSuper.toSuperNearVOA.L 1 x) = 0
    rw [hL1, ← hsum, map_sum, map_sum]
    refine Finset.sum_eq_zero (fun n _ => ?_)
    set xn : 𝒱 := (DirectSum.decompose W.grading x n : 𝒱)
    have hxn : xn ∈ W.grading n := (DirectSum.decompose W.grading x n).2
    by_cases hn1 : n = 1
    · subst hn1
      rw [hqp xn hxn, map_zero]
    · have hmem : W.L 1 xn ∈ W.grading (n - 1) := by
        have hm := W.smul_mem_grading W.conformal_mem hxn 2
        have heq : (2 : ℤ) + n - 2 - 1 = n - 1 := by ring
        rw [heq] at hm
        exact hm
      exact vacCoord_of_mem_ne W hne (by omega : n - 1 ≠ 0) hmem

/-- The vacuum functional of a super vertex operator algebra with `L₁ 𝒱₁ = 0`, whose weights other
than zero have positive real part, is Möbius invariant. -/
noncomputable def ofSuperVOA (W : SuperVertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (hpos : ∀ h : ℂ, h ≠ 0 → W.grading h ≠ ⊥ → 0 < h.re)
    (hqp : ∀ v, v ∈ W.grading 1 → W.L 1 v = 0) :
    MobiusVacuumFunctional W.toSuperNearVOA where
  __ := VacuumFunctional.ofSuperVOA W hne hpos
  map_L1 x := by
    obtain ⟨s, hs, -⟩ := W.toSuperNearVOA.exists_sum_wtProj x
    change VacuumFunctional.superVacCoord W hne (W.toSuperNearVOA.L 1 x) = 0
    conv_lhs => rw [← hs]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero (fun h _ => ?_)
    set xh := W.toSuperNearVOA.wtProj h x
    have hxh : xh ∈ W.grading h := W.toSuperNearVOA.wtProj_mem h x
    by_cases hh1 : h = 1
    · subst hh1
      have hL1 : W.toSuperNearVOA.L 1 xh = W.L 1 xh := rfl
      rw [hL1, hqp xh hxh, map_zero]
    · have hmem : W.toSuperNearVOA.L 1 xh ∈ W.grading (h - 1) := by
        have hm := W.toSuperNearVOA.smul_mem_grading W.conformal_mem hxh 2
        have heq : (2 : ℂ) + h - (2 : ℤ) - 1 = h - 1 := by push_cast; ring
        rw [heq] at hm
        exact hm
      exact VacuumFunctional.superVacCoord_of_mem_ne W hne _ (sub_ne_zero.mpr hh1) _ hmem

end MobiusVacuumFunctional

namespace UniqueVacuum

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱} (H : UniqueVacuum V)

/-- The vacuum functional of a super near-VOA with a unique vacuum is Möbius invariant if `L₁`
vanishes on the states of weight one. -/
noncomputable def mobius (h1 : ∀ v ∈ V.grading 1, V.L 1 v = 0) : MobiusVacuumFunctional V :=
  .ofSuperVOA H.superVOA H.vacuum_ne_zero H.pos h1

@[simp] theorem mobius_toVacuumFunctional (h1 : ∀ v ∈ V.grading 1, V.L 1 v = 0) :
    (H.mobius h1).toVacuumFunctional = H.vacuumFunctional := rfl

include H in
/-- The condition in `UniqueVacuum.mobius` is necessary. -/
theorem L_one_eq_zero (ω : MobiusVacuumFunctional V) {v : 𝒱} (hv : v ∈ V.grading 1) :
    V.L 1 v = 0 := by
  have hm := V.smul_mem_grading V.conformal_mem hv 2
  rw [show (2 : ℂ) + 1 - (2 : ℤ) - 1 = 0 by push_cast; ring] at hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (H.weight_zero hm)
  have h := ω.apply_L1 v
  change ω.toVacuumFunctional (V.smul V.conformalVector 2 v) = 0 at h
  rw [← hc, map_smul, VacuumFunctional.apply_vacuum, smul_eq_mul, mul_one] at h
  change V.smul V.conformalVector 2 v = 0
  rw [← hc, h, zero_smul]

end UniqueVacuum

end VOA.SphereCorrelators
