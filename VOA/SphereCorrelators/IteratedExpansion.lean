/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.FieldCombinatorics
import VOA.SphereCorrelators.PolarSum

/-!
# The commutator formula for iterated expansions

Let `F(z₀, z₁, z₂, …)` be a partial fraction expansion in `z₀`.  It can be expanded first at
`z₀ = z₂` and then at `z₁ = z₂`, or first at `z₁ = z₂` and then at `z₀ = z₂`.  In both cases the
coefficients are functions of `z₂, z₃, …`.  The two expansions differ only by the contribution of
the poles at `z₀ = z₁`: if `G_i(z₁, z₂, …)` is the coefficient of `(z₀ - z₁)^(-i-1)`, then the
coefficients of `(z₀ - z₂)^(-m-1) (z₁ - z₂)^(-k-1)` satisfy

  `(z₁ first) - (z₀ first) = ∑_i (m choose i) [(z₁ - z₂)^(-(m+k-i)-1)] G_i`.

This is the commutator formula `[u₍ₘ₎, v₍ₖ₎] = ∑_i (m choose i) (u₍ᵢ₎v)₍ₘ₊ₖ₋ᵢ₎` of a vertex
algebra, in terms of rational functions.  On the level of formal distributions it is the difference
between the expansions of `(z₀ - z₁)^(-i-1)` in the two regions (`expand_jump`).

## Main declarations

* `iterCoeff n a b` — the coefficient of `(z₀ - z₂)^a (z₁ - z₂)^b` in the expansion first at
  `z₀ = z₂` and then at `z₁ = z₂`.
* `iterCoeff_swap_sub` — **the commutator formula.**
-/

open scoped BigOperators

namespace VOA.SphereCorrelators

variable {n : ℕ}

/-- The coefficient of `(z₀ - z₂)^a (z₁ - z₂)^b`, where the function is first expanded at `z₀ = z₂`
and then at `z₁ = z₂`.  The coefficient of the expansion in the opposite order is obtained if the
variables `z₀` and `z₁` of the function are exchanged first. -/
noncomputable def iterCoeff (n : ℕ) (a b : ℤ) : MvRat (n + 3) →ₗ[ℂ] MvRat (n + 1) :=
  slotCoeff (n + 1) 0 b ∘ₗ slotCoeff (n + 2) 1 a

theorem iterCoeff_apply (a b : ℤ) (F : MvRat (n + 3)) : iterCoeff n a b F =
    (laurentSlot (n + 1) 0 ((laurentSlot (n + 2) 1 F).coeff a)).coeff b := rfl

/-- A function that depends on `z₀` but not on `z₁`: only the coefficients are functions of the
other variables. -/
private theorem laurentSlot_one_swap_shift0 (f : MvRat (n + 2)) :
    laurentSlot (n + 2) 1 (permAct (Equiv.swap 0 1) (shift0 (n + 2) f)) =
      mapLaurent (shift0 (n + 1)) (laurentSlot (n + 1) 0 f) := by
  have h : ((laurentSlot (n + 2) 1).comp (permAct (Equiv.swap 0 1))).comp (shift0 (n + 2)) =
      (mapLaurent (shift0 (n + 1))).comp (laurentSlot (n + 1) 0) := by
    refine MvRat.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, shift0_zVar, permAct_zVar]
    cases i using Fin.cases with
    | zero =>
      rw [show Equiv.swap (0 : Fin (n + 3)) 1 (Fin.succ 0) = 0 from Equiv.swap_apply_right _ _,
        laurentSlot_zVar_zero, laurentSlot_zVar_zero, map_add, mapLaurent_C, mapLaurent_single,
        shift0_zVar]
      rfl
    | succ k =>
      rw [show Equiv.swap (0 : Fin (n + 3)) 1 k.succ.succ = k.succ.succ from
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h),
        laurentSlot_zVar_succ, laurentSlot_zVar_succ, mapLaurent_C, shift0_zVar]
  exact DFunLike.congr_fun h f

/-- The expansion of a product of a function of `z₀, z₂, …` and a function of `z₁, z₂, …`. -/
private theorem iterCoeff_mul (f g : MvRat (n + 2)) (a b : ℤ) :
    iterCoeff n a b (permAct (Equiv.swap 0 1) (shift0 (n + 2) f) * shift0 (n + 2) g) =
      (laurentSlot (n + 1) 0 f).coeff a * (laurentSlot (n + 1) 0 g).coeff b := by
  rw [iterCoeff_apply, map_mul, laurentSlot_shift0, laurent_coeff_mul_C,
    laurentSlot_one_swap_shift0, mapLaurent_coeff, map_mul, laurentSlot_shift0,
    laurent_coeff_C_mul]

/-- The two expansions agree for a product of a function of `z₀, z₂, …` and a function of
`z₁, z₂, …`. -/
private theorem iterCoeff_swap_mul (f g : MvRat (n + 2)) (a b : ℤ) :
    iterCoeff n b a (permAct (Equiv.swap 0 1)
        (permAct (Equiv.swap 0 1) (shift0 (n + 2) f) * shift0 (n + 2) g)) =
      iterCoeff n a b (permAct (Equiv.swap 0 1) (shift0 (n + 2) f) * shift0 (n + 2) g) := by
  rw [map_mul, permAct_swap_swap, mul_comm, iterCoeff_mul, iterCoeff_mul, mul_comm]

/-- The second expansion of a term with a pole at `z₂ = z₁`. -/
private theorem laurentSlot_zPole_one_zero_mul_coeff (e : ℕ) (H : MvRat (n + 2)) (r : ℤ) :
    (laurentSlot (n + 1) 0 (zPole (n + 2) 1 0 e * H)).coeff r =
      (-1 : ℂ) ^ (e + 1) • (laurentSlot (n + 1) 0 H).coeff (r + e + 1) := by
  rw [zPole_swap, smul_mul_assoc, algHom_laurent_smul, HahnSeries.coeff_smul, map_mul,
    show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, laurentSlot_zPole_self,
    laurent_coeff_single_one_mul, show r - (-(e : ℤ) - 1) = r + e + 1 by ring]

private theorem gBinom_natCast (m s : ℕ) : gBinom (m : ℤ) s = m.choose s := by
  rcases le_or_gt s m with h | h
  · exact FieldCombinatorics.gBinom_natCast_eq_choose h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, gBinom,
      Finset.prod_eq_zero (Finset.mem_range.mpr h) (by push_cast; ring), zero_div]

private theorem gBinom_neg (r s : ℕ) :
    gBinom (-(r : ℤ) - 1) s = (-1) ^ s * ((s + r).choose r : ℂ) := by
  rw [FieldCombinatorics.gBinom_negsucc, add_comm s r, Nat.cast_add_choose, mul_div_assoc]

/-- A pole at `z₀ = z₁` in the expansion first at `z₀ = z₂` and then at `z₁ = z₂`. -/
private theorem iterCoeff_zPole_mul (H : MvRat (n + 2)) (s : ℕ) (m k : ℤ) :
    iterCoeff n (-m - 1) (-k - 1) (zPole (n + 3) 0 1 s * shift0 (n + 2) H) =
      if 0 ≤ m then 0 else
        -gBinom m s • (laurentSlot (n + 1) 0 H).coeff (-(m + k - s) - 1) := by
  rw [iterCoeff_apply, map_mul, laurentSlot_shift0, laurent_coeff_mul_C,
    show (1 : Fin (n + 3)) = Fin.succ 0 from rfl]
  split_ifs with hm
  · rw [laurentSlot_zPole_other_neg (by simp) s (by omega), zero_mul, map_zero,
      HahnSeries.coeff_zero]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -(r : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rw [show -(-(r : ℤ) - 1) - 1 = r by ring, laurentSlot_zPole_other_coeff (by simp) s r,
      smul_mul_assoc, algHom_laurent_smul, HahnSeries.coeff_smul,
      laurentSlot_zPole_one_zero_mul_coeff, smul_smul, gBinom_neg,
      show -k - 1 + (s + r : ℕ) + 1 = -(-(r : ℤ) - 1 + k - s) - 1 by push_cast; ring]
    congr 1
    have h : ((-1 : ℂ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
    rw [pow_succ, pow_add]
    linear_combination (-((s + r).choose r : ℂ) * (-1) ^ s) * h

/-- A pole at `z₀ = z₁` in the expansion first at `z₁ = z₂` and then at `z₀ = z₂`. -/
private theorem iterCoeff_swap_zPole_mul (H : MvRat (n + 2)) (s : ℕ) (m k : ℤ) :
    iterCoeff n (-k - 1) (-m - 1)
        (permAct (Equiv.swap 0 1) (zPole (n + 3) 0 1 s * shift0 (n + 2) H)) =
      if 0 ≤ m then gBinom m s • (laurentSlot (n + 1) 0 H).coeff (-(m + k - s) - 1) else 0 := by
  obtain ⟨L, hL⟩ := laurent_exists_bddBelow (laurentSlot (n + 1) 0 H)
  have hpole (r : ℕ) : (laurentSlot (n + 2) 1 (zPole (n + 3) 1 0 s)).coeff r =
      ((-1) ^ (s + 1) * ((-1) ^ r * ((s + r).choose r : ℂ))) • zPole (n + 2) 1 0 (s + r) := by
    rw [zPole_swap, algHom_laurent_smul, HahnSeries.coeff_smul, ← smul_smul]
    exact congrArg _ (laurentSlot_zPole_other_coeff (k := 0) (by simp) s r)
  have hneg : ∀ r < 0, (laurentSlot (n + 2) 1 (zPole (n + 3) 1 0 s)).coeff r = 0 := fun r hr => by
    rw [zPole_swap, algHom_laurent_smul, HahnSeries.coeff_smul]
    exact (congrArg _ (laurentSlot_zPole_other_neg (k := 0) (by simp) s hr)).trans (smul_zero _)
  have hL' : ∀ r < L, (mapLaurent (shift0 (n + 1)) (laurentSlot (n + 1) 0 H)).coeff r = 0 :=
    fun r hr => by rw [mapLaurent_coeff, hL r hr, map_zero]
  rw [iterCoeff_apply, map_mul, permAct_zPole, Equiv.swap_apply_left, Equiv.swap_apply_right,
    map_mul, laurentSlot_one_swap_shift0, laurent_coeff_mul_eq_sum_Icc hneg hL', map_sum,
    HahnSeries.coeff_sum]
  -- Only the term `r = m - s` contributes.
  have hterm (r : ℤ) (hr : 0 ≤ r) :
      (laurentSlot (n + 1) 0 ((laurentSlot (n + 2) 1 (zPole (n + 3) 1 0 s)).coeff r *
        (mapLaurent (shift0 (n + 1)) (laurentSlot (n + 1) 0 H)).coeff (-k - 1 - r))).coeff
          (-m - 1) =
      if r = m - s then gBinom m s • (laurentSlot (n + 1) 0 H).coeff (-(m + k - s) - 1) else 0 := by
    lift r to ℕ using hr
    rw [hpole, mapLaurent_coeff, smul_mul_assoc, algHom_laurent_smul, HahnSeries.coeff_smul,
      laurentSlot_zPole_one_zero_mul_coeff, laurentSlot_shift0, laurent_coeff_C]
    split_ifs with h₁ h₂ h₂
    · obtain rfl : m = (s + r : ℕ) := by omega
      rw [smul_smul, gBinom_natCast, Nat.choose_symm_add,
        show -k - 1 - (r : ℤ) = -((s + r : ℕ) + k - s) - 1 by push_cast; ring]
      congr 1
      have h : ((-1 : ℂ) ^ (s + r + 1)) * (-1) ^ (s + r + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination ((s + r).choose r : ℂ) * h
    · omega
    · omega
    · rw [smul_zero, smul_zero]
  rw [Finset.sum_congr rfl fun r hr => hterm r (Finset.mem_Icc.mp hr).1, Finset.sum_ite_eq']
  split_ifs with h₁ h₂ h₂
  · rfl
  · rw [Finset.mem_Icc] at h₁; omega
  · rcases lt_or_ge m s with hms | hms
    · lift m to ℕ using h₂
      rw [gBinom_natCast, Nat.choose_eq_zero_of_lt (by exact_mod_cast hms), Nat.cast_zero,
        zero_smul]
    · rw [hL _ (by rw [Finset.mem_Icc] at h₁; omega), smul_zero]
  · rfl

/-- **The commutator formula for iterated expansions.**  Let `F` be the function with the partial
fraction expansion `polarSum N c G` in `z₀`, so that `G 0 i` is the coefficient of
`(z₀ - z₁)^(-i-1)`.  The expansion of `F` first at `z₁ = z₂` and then at `z₀ = z₂` differs from the
expansion in the opposite order by the contributions of the poles at `z₀ = z₁`. -/
theorem iterCoeff_swap_sub (N : ℕ) (c : MvRat (n + 2)) (G : Fin (n + 2) → ℕ → MvRat (n + 2))
    (m k : ℤ) :
    iterCoeff n (-k - 1) (-m - 1) (permAct (Equiv.swap 0 1) (polarSum N c G)) -
        iterCoeff n (-m - 1) (-k - 1) (polarSum N c G) =
      ∑ i ∈ Finset.range N,
        gBinom m i • (laurentSlot (n + 1) 0 (G 0 i)).coeff (-(m + k - i) - 1) := by
  obtain ⟨D, hD⟩ : ∃ D : MvRat (n + 3) →ₗ[ℂ] MvRat (n + 1), ∀ F, D F =
      iterCoeff n (-k - 1) (-m - 1) (permAct (Equiv.swap 0 1) F) -
        iterCoeff n (-m - 1) (-k - 1) F :=
    ⟨iterCoeff n (-k - 1) (-m - 1) ∘ₗ (permAct (Equiv.swap 0 1)).toLinearMap -
      iterCoeff n (-m - 1) (-k - 1), fun _ => rfl⟩
  rw [← hD]
  have hsmooth (f g : MvRat (n + 2)) :
      D (permAct (Equiv.swap 0 1) (shift0 (n + 2) f) * shift0 (n + 2) g) = 0 := by
    rw [hD, iterCoeff_swap_mul, sub_self]
  have hpole (H : MvRat (n + 2)) (s : ℕ) : D (zPole (n + 3) 0 1 s * shift0 (n + 2) H) =
      gBinom m s • (laurentSlot (n + 1) 0 H).coeff (-(m + k - s) - 1) := by
    rw [hD, iterCoeff_swap_zPole_mul, iterCoeff_zPole_mul]
    split_ifs
    · rw [sub_zero]
    · rw [zero_sub, neg_smul, neg_neg]
  have hc : D (shift0 (n + 2) c) = 0 := by simpa using hsmooth 1 c
  rw [polarSum, map_add, hc, zero_add, map_sum, Fin.sum_univ_succ,
    Finset.sum_eq_zero (s := Finset.univ) fun j _ => ?_, add_zero, map_sum]
  · exact Finset.sum_congr rfl fun s _ => hpole (G 0 s) s
  · rw [map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h := hsmooth (zPole (n + 2) 0 j.succ s) (G j.succ s)
    rwa [shift0_zPole, permAct_zPole, show Equiv.swap (0 : Fin (n + 3)) 1 (Fin.succ 0) = 0 from
      Equiv.swap_apply_right _ _, show Equiv.swap (0 : Fin (n + 3)) 1 j.succ.succ = j.succ.succ from
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)] at h

end VOA.SphereCorrelators
