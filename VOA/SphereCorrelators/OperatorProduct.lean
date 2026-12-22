/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.SuperBorcherdsIdentity
import VOA.SphereCorrelators.ModeExpansion
import VOA.SphereCorrelators.Permutation

/-!
# The operator product expansion

The expansion of a correlation function at `z₀ = z₁` is

  `⟨u(z₀) x(z₁) w(z₂) ⋯⟩ = ∑_{m : ℤ} (z₀ - z₁)^(-m-1) ⟨(u₍ₘ₎ x)(z₁) w(z₂) ⋯⟩`.

The singular terms, `m ≥ 0`, can be read off from the recursion that defines the correlation
functions.  For the regular terms, `m < 0`, both sides are expanded in the region
`|z₁| > |z₂| > ⋯`, where the statement becomes the associativity formula for the modes of
`u₍ₘ₎ x`.  Permutation symmetry gives the expansion at the other insertions.

## Main declarations

* `VacuumFunctional.map_smul_smul_neg` — the expectation value of a mode of `u₍₋ₘ₋₁₎ x`.
* `sphereCorr_laurentSlot` — **the operator product expansion at any insertion, to all orders.**
* `sphereCorr_laurentSlot_zero` — the same for the first two insertions and states that need not be
  homogeneous.

## References

* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras and
  modules*, Mem. Amer. Math. Soc. 494 (1993), Section 3.
-/

namespace VOA.SphereCorrelators

universe u

variable {n : ℕ} {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱}

/-! ## The regular terms for the first two insertions -/

/-- **The expectation value of a mode of `u₍₋ₘ₋₁₎ x`.**  The associativity formula expresses this
mode through products of modes of `u` and `x`.  A vacuum functional annihilates all creation modes
on the left except `u₍₋₁₎`, so that the terms with `u` on the left contribute only
`ω(u) ω(x₍ₜ₎ y)`, for `m = 0`.  Any bound `M > t - m` on the summation index gives the same sum. -/
theorem VacuumFunctional.map_smul_smul_neg (ω : VacuumFunctional V) {p q : ZMod 2} {u x : 𝒱}
    (hu : u ∈ V.parity p) (hx : x ∈ V.parity q) (m : ℕ) (t : ℤ) (y : 𝒱) {M : ℕ} (hM : t - m < M) :
    ω (V.smul (V.smul u (-(m : ℤ) - 1) x) t y) =
      (if m = 0 then ω u else 0) * ω (V.smul x t y) +
        ∑ i ∈ Finset.range M, ((-1) ^ m * ((m + i).choose m : ℂ) * koszul p q) *
          ω (V.smul x (t - 1 - (m + i : ℕ)) (V.smul u i y)) := by
  have hcoef (i : ℕ) : ((-1 : ℂ) ^ i * gBinom (-(m : ℤ) - 1) i) = (m + i).choose m := by
    rw [VertexOperatorAlgebra.gBinom_negsucc, Nat.cast_add_choose, ← mul_div_assoc, ← mul_assoc,
      ← mul_pow]
    norm_num
  have hsign : (-1 : ℂ) ^ (-(m : ℤ) - 1) = -(-1) ^ m := by
    rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one, div_neg, div_one,
      ← inv_pow, inv_neg_one]
  -- The terms with large `i` vanish.
  obtain ⟨N₁, hN₁⟩ := V.regularity x y
  obtain ⟨N₂, hN₂⟩ := V.regularity u y
  let R := M + ((N₁ - t).toNat + N₂.toNat)
  rw [V.mode_iterate_negε hu hx,
    finsum_eq_sum_of_support_subset (s := Finset.range (R + 1)) _ fun i hi => ?_, map_sum]
  · have hterm (i : ℕ) : ω (((-1 : ℂ) ^ i * gBinom (-(m : ℤ) - 1) i) •
        (V.smul u (-(m : ℤ) - 1 - i) (V.smul x (t + i) y) -
          (koszul p q * (-1 : ℂ) ^ (-(m : ℤ) - 1)) •
            V.smul x (-(m : ℤ) - 1 + t - i) (V.smul u i y))) =
        (if i = 0 then (if m = 0 then ω u else 0) * ω (V.smul x t y) else 0) +
          ((-1) ^ m * ((m + i).choose m : ℂ) * koszul p q) *
            ω (V.smul x (t - 1 - (m + i : ℕ)) (V.smul u i y)) := by
      rw [hcoef, hsign, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul,
        show -(m : ℤ) - 1 + t - i = t - 1 - (m + i : ℕ) by push_cast; ring]
      have hfirst : ((m + i).choose m : ℂ) *
          ω (V.smul u (-(m : ℤ) - 1 - i) (V.smul x (t + i) y)) =
          if i = 0 then (if m = 0 then ω u else 0) * ω (V.smul x t y) else 0 := by
        by_cases hi : i = 0
        · by_cases hm : m = 0
          · subst hi hm
            simp [ω.map_smul_neg_one]
          · rw [ω.map_smul_le_neg_two _ _ (by omega), mul_zero, ite_eq_left hi, ite_eq_right hm,
              zero_mul]
        · rw [ω.map_smul_le_neg_two _ _ (by omega), mul_zero, ite_eq_right hi]
      rw [mul_sub, hfirst]
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr R.succ_pos)]
    congr 1
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
    rw [Finset.mem_range, not_lt] at hi
    rw [ω.map_smul_le_neg_two _ _ (by omega), mul_zero]
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    refine hi ?_
    dsimp only
    have h₁ : V.smul x (t + i) y = 0 := hN₁ _ (by omega)
    have h₂ : V.smul u i y = 0 := hN₂ _ (by omega)
    rw [h₁, h₂, V.smul_zero_rightε, V.smul_zero_rightε, smul_zero, sub_zero, smul_zero]

/-- The coefficient of `(z₀ - z₁)^m`, `m ≥ 0`, in `⟨u(z₀) x(z₁) w₀(z₂) ⋯⟩`, from the recursion: the
poles at `z₂, z₃, …` are expanded at `z₀ = z₁`, and the pole at `z₁` does not contribute. -/
private theorem sphereCorr_laurentSlot_zero_eq (ω : VacuumFunctional V) {p : ZMod 2} {u : 𝒱}
    (hu : u ∈ V.parity p) (x : 𝒱) (w : Fin n → 𝒱) (m : ℕ) {N : ℕ}
    (hN : ∀ j, ∀ s : ℕ, N ≤ s → V.smul u (s : ℤ) ((Fin.cons x w : Fin (n + 1) → 𝒱) j) = 0) :
    (laurentSlot (n + 1) 0 (sphereCorr ω (n + 2) (Fin.cons u (Fin.cons x w)))).coeff m =
      (if m = 0 then ω u else 0) • sphereCorr ω (n + 1) (Fin.cons x w) +
        ∑ j : Fin n, ∑ s ∈ Finset.range N, ((-1) ^ m * ((s + m).choose m : ℂ)) •
          (zPole (n + 1) 0 j.succ (s + m) *
            sphereCorr ω (n + 1) (Fin.cons (koszulOp V p x) (modeAt V p u j s w))) := by
  rw [sphereCorr_eq_polarSum ω (v := Fin.cons u (Fin.cons x w)) hu hN,
    laurentSlot_polarSum_coeff_natCast]
  simp only [Fin.cons_zero, Fin.cons_succ, modeAt_cons_succ]
  rw [ite_smul, zero_smul]

/-- The regular part of the operator product expansion of the first two insertions, for homogeneous
states: the coefficients of the two sides in the region `|z₁| > |z₂| > ⋯` agree. -/
private theorem sphereCorr_laurentSlot_zero_natCast (ω : VacuumFunctional V) {p q : ZMod 2}
    {u x : 𝒱} (hu : u ∈ V.parity p) (hx : x ∈ V.parity q) (w : Fin n → 𝒱) (m : ℕ) :
    (laurentSlot (n + 1) 0 (sphereCorr ω (n + 2) (Fin.cons u (Fin.cons x w)))).coeff m =
      sphereCorr ω (n + 1) (Fin.cons (V.smul u (-(m : ℤ) - 1) x) w) := by
  obtain ⟨N, hN⟩ := exists_forall_smul_eq_zero V u (Fin.cons x w)
  rw [sphereCorr_laurentSlot_zero_eq ω hu x w m hN]
  refine eq_of_radialCoeff fun k => ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, k 0 - m < M := ⟨(k 0 - m).toNat + 1, by omega⟩
  -- The expansion of one term of the recursion.
  have hterm (j : Fin n) (s : ℕ) :
      radialCoeff (n + 1) k (zPole (n + 1) 0 j.succ (s + m) *
        sphereCorr ω (n + 1) (Fin.cons (koszulOp V p x) (modeAt V p u j s w))) =
      ∑ i ∈ Finset.range M, ((m + i).choose (s + m) : ℂ) *
        (koszul p q * ω (V.smul x (k 0 - 1 - (m + i : ℕ)) (modeWord V (modeAt V p u j s w)
          (Function.update (Fin.tail k) j (Fin.tail k j + (i - s : ℕ)))))) := by
    have hreg (r : ℤ) (hr : r < -1) : infCoeff n r
        (sphereCorr ω (n + 1) (Fin.cons (koszulOp V p x) (modeAt V p u j s w))) = 0 := by
      rw [infCoeff_apply, sphereCorr_laurentInf_neg ω _ (by omega)]
    rw [radialCoeff_succ, infCoeff_zPole_mul j _ hreg (k 0) (M := m + M) (by push_cast; omega),
      Finset.sum_range_add, Finset.sum_eq_zero fun c hc => ?_, zero_add, map_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, radialCoeff_zVar_pow_mul]
      have h := radialCoeff_sphereCorr ω (Fin.cons (koszulOp V p x) (modeAt V p u j s w))
        (Fin.cons (k 0 - 1 - (m + i : ℕ))
          (Function.update (Fin.tail k) j (Fin.tail k j + (m + i - (s + m) : ℕ))))
      rw [radialCoeff_succ, Fin.cons_zero, Fin.tail_cons] at h
      rw [h, modeWord_cons, Fin.cons_zero, Fin.tail_cons,
        V.toParityGrading.koszulOp_homog p hx, V.smul_smul_left, map_smul, smul_eq_mul,
        smul_eq_mul, show m + i - (s + m) = i - s by omega]
    · rw [Finset.mem_range] at hc
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  rw [radialCoeff_sphereCorr, modeWord_cons, ω.map_smul_smul_neg hu hx m (k 0) _ hM, map_add,
    map_smul, radialCoeff_sphereCorr, modeWord_cons, smul_eq_mul]
  refine congrArg _ ?_
  -- The mode `u₍ᵢ₎` acting on the remaining insertions.
  have hmode (i : ℕ) (r : ℤ) : ω (V.smul x r (V.smul u i (modeWord V w (Fin.tail k)))) =
      ∑ j : Fin n, ∑ s ∈ Finset.range N, (i.choose s : ℂ) *
        ω (V.smul x r (modeWord V (modeAt V p u j s w)
          (Function.update (Fin.tail k) j (Fin.tail k j + (i - s : ℕ))))) := by
    let L : 𝒱 →ₗ[ℂ] ℂ := ω.toLinearMap ∘ₗ mode (V.Y x) r
    change L _ = ∑ j : Fin n, ∑ s ∈ Finset.range N, (i.choose s : ℂ) * L _
    rw [smul_natCast_modeWord V hu]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
    · intro s _ hs
      rw [Finset.mem_range, not_lt] at hs
      have h0 : modeWord V (modeAt V p u j s w)
          (Function.update (Fin.tail k) j (Fin.tail k j + (i - s : ℕ))) = 0 :=
        modeWord_eq_zero V _ j (by rw [modeAt_self]; exact hN j.succ s hs)
      rw [h0, map_zero, mul_zero]
    · intro s _ hs
      rw [Finset.mem_range, not_lt] at hs
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  -- The coefficients agree.
  simp only [hterm, hmode, map_sum, map_smul, Finset.mul_sum, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  have hchoose : ((s + m).choose m : ℂ) * ((m + i).choose (s + m) : ℂ) =
      ((m + i).choose m : ℂ) * (i.choose s : ℂ) := by
    have h := Nat.choose_mul (n := m + i) (k := s + m) (s := m) (Nat.le_add_left m s)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
    rw [mul_comm]
    exact_mod_cast h
  linear_combination ((-1) ^ m * koszul p q * ω (V.smul x (k 0 - 1 - (m + i : ℕ))
    (modeWord V (modeAt V p u j s w)
      (Function.update (Fin.tail k) j (Fin.tail k j + (i - s : ℕ)))))) * hchoose

/-! ## The operator product expansion -/

/-- **The operator product expansion.**  For every `m : ℤ`, the coefficient of
`(z₀ - z_{j+1})^(-m-1)` in `⟨u(z₀) v₀(z₁) ⋯⟩` is the correlation function in which `u₍ₘ₎ v_j`
replaces `v_j`, with the Koszul sign of the insertions before `v_j`. -/
theorem sphereCorr_laurentSlot (ω : VacuumFunctional V) {p : ZMod 2} {u : 𝒱}
    (hu : u ∈ V.parity p) (j : Fin n) (v : Fin n → 𝒱) (m : ℤ) :
    (laurentSlot n j (sphereCorr ω (n + 1) (Fin.cons u v))).coeff (-m - 1) =
      sphereCorr ω n (modeAt V p u j m v) := by
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rw [show -(-(k : ℤ) - 1) - 1 = k by ring]
    cases n with
    | zero => exact j.elim0
    | succ n =>
      -- Both sides are multilinear in `v`, so `v` can be assumed homogeneous.
      let g : Fin (n + 1) → 𝒱 →ₗ[ℂ] 𝒱 := fun i =>
        if i < j then koszulOp V p else if i = j then mode (V.Y u) (-(k : ℤ) - 1) else LinearMap.id
      have hg (v : Fin (n + 1) → 𝒱) : modeAt V p u j (-(k : ℤ) - 1) v = fun i => g i (v i) := by
        funext i
        dsimp only [g, modeAt, ParityGrading.actAt]
        split_ifs with h₁ h₂
        · rfl
        · rw [h₂]; rfl
        · rfl
      have hLR : (slotCoeff (n + 1) j k).compMultilinearMap ((sphereCorr ω (n + 2)).curryLeft u) =
          (sphereCorr ω (n + 1)).compLinearMap g :=
        V.toParityGrading.multilinearMap_ext fun q v hv => by
          rw [MultilinearMap.compLinearMap_apply, ← hg]
          refine (sphereCorr_isKoszulSymmetric ω (n + 2)).laurentSlot_coeff
            (sphereCorr_isKoszulSymmetric ω (n + 1)) hu
            (fun q x hx => V.smul_mem_parity hu hx _) ?_ j hv
          intro q v hv
          obtain ⟨x, w, rfl⟩ : ∃ x w', v = Fin.cons x w' :=
            ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
          rw [ParityGrading.actAt_cons_zero]
          exact sphereCorr_laurentSlot_zero_natCast ω hu (hv 0) w k
      rw [hg]
      exact DFunLike.congr_fun hLR v
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact sphereCorr_laurentSlot_neg_homog ω j (v := Fin.cons u v) hu k

/-- The operator product expansion of the first two insertions; the states need not be
homogeneous. -/
theorem sphereCorr_laurentSlot_zero (ω : VacuumFunctional V) (u x : 𝒱) (w : Fin n → 𝒱) (m : ℤ) :
    (laurentSlot (n + 1) 0 (sphereCorr ω (n + 2) (Fin.cons u (Fin.cons x w)))).coeff (-m - 1) =
      sphereCorr ω (n + 1) (Fin.cons (V.smul u m x) w) := by
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := V.toParityGrading.exists_parity_decomp u
  rw [MultilinearMap.cons_add, map_add, HahnSeries.coeff_add, sphereCorr_laurentSlot ω h₀,
    sphereCorr_laurentSlot ω h₁, modeAt_cons_zero, modeAt_cons_zero, V.smul_add_left,
    MultilinearMap.cons_add]

end VOA.SphereCorrelators
