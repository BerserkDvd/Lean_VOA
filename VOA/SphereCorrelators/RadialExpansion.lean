/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.ExpansionAtInfinity

/-!
# Expansion of a rational function in the region `|z₀| > |z₁| > ⋯`

A rational function of `z₀, …, z_{n-1}` can be expanded at `z₀ = ∞`, with coefficients that are
rational functions of `z₁, …, z_{n-1}`, then the coefficients can be expanded at `z₁ = ∞`, and so
on.  For a function whose poles are on the diagonals this is its Laurent expansion in the region
`|z₀| > |z₁| > ⋯ > |z_{n-1}|`:

  `(z_i - z_j)^(-m-1) = ∑_k C(k, m) z_j^(k-m) z_i^(-k-1)`   for `i < j`.

The function is determined by its coefficients.

## Main declarations

* `laurentInf_zPole_coeff` — the expansion of a pole at `z₀ = ∞`.
* `radialCoeff n k` — **the coefficient of `∏ z_i^(-k_i-1)` in the expansion in the region
  `|z₀| > |z₁| > ⋯`**, a linear functional on the rational functions of `n` variables.
* `eq_zero_of_radialCoeff` — a function with vanishing coefficients is zero.
* `radialCoeff_zVar_pow_mul` — multiplication by a power of a variable shifts the coefficients.
* `exists_eq_algebraMap_of_pderivRat` — a function whose derivatives all vanish is constant.
-/

namespace VOA.SphereCorrelators

variable {n : ℕ}

/-! ## The expansion of a pole at infinity -/

/-- The coefficients of the expansion at infinity of `(z₀ - z_{j+1}) f`. -/
private theorem laurentInf_zDiff_mul_coeff (j : Fin n) (f : MvRat (n + 1)) (r : ℤ) :
    (laurentInf n (zDiff (n + 1) 0 j.succ * f)).coeff r =
      (laurentInf n f).coeff (r + 1) - zVar n j * (laurentInf n f).coeff r := by
  rw [map_mul, zDiff, map_sub, laurentInf_zVar_zero, laurentInf_zVar_succ, sub_mul,
    HahnSeries.coeff_sub, laurent_coeff_single_one_mul, laurent_coeff_C_mul, sub_neg_eq_add]

/-- **The expansion of a pole at infinity**: the coefficient of `z₀^(-k-1)` in
`(z₀ - z)^(-m-1)` is `C(k, m) z^(k-m)`. -/
theorem laurentInf_zPole_coeff (j : Fin n) (m k : ℕ) :
    (laurentInf n (zPole (n + 1) 0 j.succ m)).coeff ((k : ℤ) + 1) =
      (k.choose m : ℂ) • zVar n j ^ (k - m) := by
  have hne : zDiff (n + 1) 0 j.succ ≠ 0 := zDiff_ne_zero (Fin.succ_ne_zero j).symm
  have hstep : ∀ m r, (laurentInf n (zPole (n + 1) 0 j.succ m)).coeff (r + 1) =
      zVar n j * (laurentInf n (zPole (n + 1) 0 j.succ m)).coeff r +
        (laurentInf n (zDiff (n + 1) 0 j.succ * zPole (n + 1) 0 j.succ m)).coeff r := fun m r => by
    rw [laurentInf_zDiff_mul_coeff, add_sub_cancel]
  induction m generalizing k with
  | zero =>
    have hone : zDiff (n + 1) 0 j.succ * zPole (n + 1) 0 j.succ 0 = 1 := by
      rw [zPole, zero_add, pow_one, mul_inv_cancel₀ hne]
    induction k with
    | zero =>
      rw [Nat.cast_zero, hstep, laurentInf_zPole_le_zero n j 0 le_rfl, hone, map_one,
        laurent_coeff_one]
      simp
    | succ k ih =>
      rw [hstep, Nat.cast_succ, ih, hone, map_one, laurent_coeff_one,
        ite_eq_right (by omega : ((k : ℤ) + 1) ≠ 0), add_zero]
      simp [pow_succ']
  | succ m ihm =>
    have hlow : zDiff (n + 1) 0 j.succ * zPole (n + 1) 0 j.succ (m + 1) =
        zPole (n + 1) 0 j.succ m := by
      rw [zPole, pow_succ', ← mul_assoc, mul_inv_cancel₀ hne, one_mul, zPole]
    induction k with
    | zero =>
      rw [Nat.cast_zero, hstep, laurentInf_zPole_le_zero n j (m + 1) le_rfl, hlow,
        laurentInf_zPole_le_zero n j m le_rfl]
      simp
    | succ k ih =>
      rw [hstep, Nat.cast_succ, ih, hlow, ihm, Nat.choose_succ_succ, Nat.cast_add, add_smul,
        Nat.add_sub_add_right, add_comm, mul_smul_comm]
      congr 1
      rcases lt_or_ge m k with h | h
      · rw [← pow_succ', show k - (m + 1) + 1 = k - m by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul, zero_smul]

/-! ## The iterated expansion -/

/-- The coefficient of `z₀^(-k-1)` in the expansion at `z₀ = ∞`, as a linear map. -/
noncomputable def infCoeff (n : ℕ) (k : ℤ) : MvRat (n + 1) →ₗ[ℂ] MvRat n where
  toFun F := (laurentInf n F).coeff (k + 1)
  map_add' F G := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c F := by rw [algHom_laurent_smul, HahnSeries.coeff_smul, RingHom.id_apply]

theorem infCoeff_apply (k : ℤ) (F : MvRat (n + 1)) :
    infCoeff n k F = (laurentInf n F).coeff (k + 1) := rfl

theorem infCoeff_shift0 (k : ℤ) (F : MvRat n) :
    infCoeff n k (shift0 n F) = if k = -1 then F else 0 := by
  rw [infCoeff_apply, laurentInf_shift0, laurent_coeff_C]
  exact if_congr (by omega) rfl rfl

theorem infCoeff_mul_shift0 (k : ℤ) (G : MvRat (n + 1)) (F : MvRat n) :
    infCoeff n k (G * shift0 n F) = infCoeff n k G * F := by
  rw [infCoeff_apply, map_mul, laurentInf_shift0, laurent_coeff_mul_C, infCoeff_apply]

theorem infCoeff_zPole (j : Fin n) (m k : ℕ) :
    infCoeff n k (zPole (n + 1) 0 j.succ m) = (k.choose m : ℂ) • zVar n j ^ (k - m) :=
  laurentInf_zPole_coeff j m k

theorem infCoeff_zPole_neg (j : Fin n) (m : ℕ) {k : ℤ} (hk : k < 0) :
    infCoeff n k (zPole (n + 1) 0 j.succ m) = 0 :=
  laurentInf_zPole_le_zero n j m (by omega)

/-- The expansion at infinity of the product of a pole with a function `F` that is regular at
infinity.  Any bound `M > t` on the summation index gives the same sum. -/
theorem infCoeff_zPole_mul (j : Fin n) (m : ℕ) {F : MvRat (n + 1)}
    (hF : ∀ k : ℤ, k < -1 → infCoeff n k F = 0) (t : ℤ) {M : ℕ} (hM : t < M) :
    infCoeff n t (zPole (n + 1) 0 j.succ m * F) =
      ∑ c ∈ Finset.range M, (c.choose m : ℂ) • (zVar n j ^ (c - m) * infCoeff n (t - 1 - c) F) := by
  have hF' : ∀ r < (0 : ℤ), (laurentInf n F).coeff r = 0 := fun r hr => by
    have h := hF (r - 1) (by omega)
    rwa [infCoeff_apply, sub_add_cancel] at h
  rw [infCoeff_apply, map_mul,
    laurent_coeff_mul_eq_sum_Icc (A := 1) (fun r hr => laurentInf_zPole_le_zero n j m (by omega))
      hF']
  symm
  refine Finset.sum_bij_ne_zero (fun c _ _ => (c : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro c _ hc
    rw [Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    by_contra h
    refine hc ?_
    rw [hF _ (by omega), mul_zero, smul_zero]
  · intro c _ _ c' _ _ h
    exact_mod_cast add_right_cancel h
  · intro k hk _
    rw [Finset.mem_Icc] at hk
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = c + 1 := ⟨(k - 1).toNat, by omega⟩
    refine ⟨c, Finset.mem_range.mpr (by omega), ?_, rfl⟩
    rwa [infCoeff_apply, show t - 1 - c + 1 = t + 1 - (c + 1) by ring, ← smul_mul_assoc,
      ← laurentInf_zPole_coeff]
  · intro c _ _
    rw [laurentInf_zPole_coeff, smul_mul_assoc, infCoeff_apply,
      show t - 1 - c + 1 = t + 1 - (c + 1) by ring]

/-- **The coefficient of `z₀^(-k₀-1) z₁^(-k₁-1) ⋯` in the expansion of a rational function in the
region `|z₀| > |z₁| > ⋯`.** -/
noncomputable def radialCoeff : ∀ n : ℕ, (Fin n → ℤ) → MvRat n →ₗ[ℂ] ℂ
  | 0, _ => MvRat.constEquiv.toLinearMap
  | n + 1, k => radialCoeff n (Fin.tail k) ∘ₗ infCoeff n (k 0)

theorem radialCoeff_zero (k : Fin 0 → ℤ) (F : MvRat 0) :
    radialCoeff 0 k F = MvRat.constEquiv F := rfl

theorem radialCoeff_succ (k : Fin (n + 1) → ℤ) (F : MvRat (n + 1)) :
    radialCoeff (n + 1) k F = radialCoeff n (Fin.tail k) (infCoeff n (k 0) F) := rfl

/-- **A rational function is determined by its expansion in the region `|z₀| > |z₁| > ⋯`.** -/
theorem eq_zero_of_radialCoeff {F : MvRat n} (h : ∀ k, radialCoeff n k F = 0) : F = 0 := by
  induction n with
  | zero => exact (map_eq_zero_iff _ MvRat.constEquiv.injective).mp (h Fin.elim0)
  | succ n ih =>
    refine laurentInf_injective n ((HahnSeries.ext (funext fun r => ?_)).trans (map_zero _).symm)
    refine ih fun k => ?_
    have hk := h (Fin.cons (r - 1) k)
    rwa [radialCoeff_succ, Fin.cons_zero, Fin.tail_cons, infCoeff_apply, sub_add_cancel] at hk

theorem eq_of_radialCoeff {F G : MvRat n} (h : ∀ k, radialCoeff n k F = radialCoeff n k G) :
    F = G :=
  sub_eq_zero.mp (eq_zero_of_radialCoeff fun k => by rw [map_sub, h, sub_self])

/-- Multiplication by a power of `z_j` shifts the coefficients of the expansion. -/
theorem radialCoeff_zVar_pow_mul (k : Fin n → ℤ) (j : Fin n) (e : ℕ) (F : MvRat n) :
    radialCoeff n k (zVar n j ^ e * F) =
      radialCoeff n (Function.update k j (k j + e)) F := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [radialCoeff_succ, radialCoeff_succ, infCoeff_apply, map_mul, map_pow]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.tail_update_zero, Function.update_self, laurentInf_zVar_zero, HahnSeries.single_pow,
        one_pow, laurent_coeff_single_one_mul, infCoeff_apply, nsmul_eq_mul]
      congr 2
      ring
    | succ j =>
      rw [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        laurentInf_zVar_succ, ← map_pow, laurent_coeff_C_mul, ih]
      rfl

/-! ## Functions with vanishing derivatives -/

/-- The coefficients of the derivative with respect to `z₀`. -/
theorem infCoeff_pderivRat_zero (k : ℤ) (F : MvRat (n + 1)) :
    infCoeff n k (pderivRat 0 F) = -(k : ℂ) • infCoeff n (k - 1) F := by
  rw [infCoeff_apply, infCoeff_apply, laurentInf_pderivRat_zero, HahnSeries.coeff_neg,
    laurent_coeff_single_one_mul, laurent_deriv_coeff, neg_smul,
    show k + 1 - 2 + 1 = k - 1 + 1 by ring]
  push_cast
  rw [show (k : ℂ) + 1 - 2 + 1 = k by ring]

/-- A function whose derivative with respect to `z₀` vanishes does not depend on `z₀`. -/
theorem exists_eq_shift0_of_pderivRat {F : MvRat (n + 1)} (h : pderivRat 0 F = 0) :
    ∃ G, F = shift0 n G := by
  refine ⟨infCoeff n (-1) F, laurentInf_injective n (HahnSeries.ext (funext fun r => ?_))⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
  change infCoeff n k F = infCoeff n k (shift0 n _)
  rw [infCoeff_shift0]
  split_ifs with hk
  · rw [hk]
  · have h1 := infCoeff_pderivRat_zero (k + 1) F
    rw [h, map_zero, add_sub_cancel_right, eq_comm, smul_eq_zero] at h1
    exact h1.resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega)))

/-- **A rational function whose derivatives all vanish is constant.** -/
theorem exists_eq_algebraMap_of_pderivRat : ∀ {n : ℕ} {F : MvRat n},
    (∀ i, pderivRat i F = 0) → ∃ c : ℂ, F = algebraMap ℂ (MvRat n) c
  | 0, F, _ => ⟨MvRat.constEquiv F, (MvRat.constEquiv.symm_apply_apply F).symm⟩
  | n + 1, F, h => by
    obtain ⟨G, rfl⟩ := exists_eq_shift0_of_pderivRat (h 0)
    obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_pderivRat (F := G) fun i =>
      (shift0 n).toRingHom.injective <| by
        rw [map_zero]
        exact (pderivRat_shift0_succ i G).symm.trans (h i.succ)
    exact ⟨c, (shift0 n).commutes c⟩

end VOA.SphereCorrelators
