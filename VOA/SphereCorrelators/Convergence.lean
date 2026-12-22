/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import VOA.SphereCorrelators.Evaluation
import VOA.SphereCorrelators.ModeExpansion

/-!
# Convergence of the mode expansions

For complex numbers with `|z₀| > |z₁| > ⋯ > |z_{n-1}|` the series

  `∑_k ω(v₀₍ₖ₀₎ (v₁₍ₖ₁₎ (⋯ 𝟙))) z₀^(-k₀-1) z₁^(-k₁-1) ⋯`

of vacuum expectation values converges absolutely, and its sum is the value of the correlation
function `⟨v₀(z₀) v₁(z₁) ⋯⟩` at the point `z`.

This is a property of the elements of `ConfRing n`.  By partial fractions in `z₀` it reduces to the
expansion of `(z₀ - z_j)^(-m-1)` in powers of `z_j / z₀` and to the same statement for `n - 1`
variables.  The last point can be `0`, because the expansion has no negative powers of the last
variable.

## Main declarations

* `radialCoeff_eq_zero_of_isTop` — the expansion of an element of `ConfRing n` has no negative
  powers of the last variable.
* `hasSum_radialCoeff` — **the expansion of an element of `ConfRing n` in the region
  `|z₀| > |z₁| > ⋯` converges to its value.**
* `hasSum_sphereCorr` — **a correlation function is the sum of its series of vacuum expectation
  values.**

`HasSum` is convergence of the sums over finite sets of exponents.  For complex numbers this is
absolute convergence.
-/

namespace VOA.SphereCorrelators

variable {n : ℕ}

/-! ## The coefficients of a partial fraction expansion -/

theorem radialCoeff_zVar_pow_mul_shift0 (a : ℕ) (k : Fin (n + 1) → ℤ) (c : MvRat n) :
    radialCoeff (n + 1) k (zVar (n + 1) 0 ^ a * shift0 n c) =
      if k 0 = -(a : ℤ) - 1 then radialCoeff n (Fin.tail k) c else 0 := by
  rw [radialCoeff_succ, infCoeff_mul_shift0, infCoeff_apply, map_pow, laurentInf_zVar_zero,
    HahnSeries.single_pow, one_pow, laurent_coeff_single, ite_mul, one_mul, zero_mul]
  rw [apply_ite (radialCoeff n (Fin.tail k)), map_zero]
  exact if_congr (by rw [nsmul_eq_mul]; omega) rfl rfl

theorem radialCoeff_zPole_mul_shift0 (j : Fin n) (m i : ℕ) (k : Fin n → ℤ) (c : MvRat n) :
    radialCoeff (n + 1) (Fin.cons (i : ℤ) k) (zPole (n + 1) 0 j.succ m * shift0 n c) =
      (i.choose m : ℂ) * radialCoeff n (Function.update k j (k j + (i - m : ℕ))) c := by
  rw [radialCoeff_succ, Fin.cons_zero, Fin.tail_cons, infCoeff_mul_shift0, infCoeff_zPole,
    smul_mul_assoc, map_smul, radialCoeff_zVar_pow_mul, smul_eq_mul]

theorem radialCoeff_zPole_mul_shift0_of_lt (j : Fin n) (m : ℕ) {k : Fin (n + 1) → ℤ} (hk : k 0 < m)
    (c : MvRat n) : radialCoeff (n + 1) k (zPole (n + 1) 0 j.succ m * shift0 n c) = 0 := by
  obtain ⟨i, k, rfl⟩ : ∃ i k', k = Fin.cons i k' := ⟨k 0, Fin.tail k, (Fin.cons_self_tail k).symm⟩
  rw [Fin.cons_zero] at hk
  rcases lt_or_ge i 0 with h | h
  · rw [radialCoeff_succ, Fin.cons_zero, infCoeff_mul_shift0, infCoeff_zPole_neg j m h, zero_mul,
      map_zero]
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [radialCoeff_zPole_mul_shift0, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- The expansion of an element of `ConfRing n` in the region `|z₀| > |z₁| > ⋯` has no negative
powers of the last variable. -/
theorem radialCoeff_eq_zero_of_isTop {F : MvRat n} (hF : F ∈ ConfRing n) {l : Fin n} (hl : IsTop l)
    {k : Fin n → ℤ} (hk : 0 ≤ k l) : radialCoeff n k F = 0 := by
  induction n with
  | zero => exact l.elim0
  | succ n ih =>
    refine ConfRing.induction_succ (P := fun F => radialCoeff (n + 1) k F = 0) (fun a c hc => ?_)
      (fun j m c hc => ?_) (fun F G hF hG => by rw [map_add, hF, hG, add_zero]) hF
    · rw [radialCoeff_zVar_pow_mul_shift0]
      split_ifs with h
      · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr (fun h0 : l = 0 => by rw [h0, h] at hk; omega)
        exact ih hc (fun i => Fin.succ_le_succ_iff.mp (hl i.succ)) hk
      · rfl
    · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr
        (fun h0 : l = 0 => (Fin.succ_pos j).not_ge (h0 ▸ hl j.succ))
      rcases lt_or_ge (k 0) m with h | h
      · exact radialCoeff_zPole_mul_shift0_of_lt j m h c
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg m).trans h)
        rw [← Fin.cons_self_tail k, hi, radialCoeff_zPole_mul_shift0,
          ih hc (fun i => Fin.succ_le_succ_iff.mp (hl i.succ)), mul_zero]
        have hk' : 0 ≤ Fin.tail k l := hk
        rcases eq_or_ne l j with rfl | hj
        · rw [Function.update_self]; omega
        · rwa [Function.update_of_ne hj]

/-! ## Convergence -/

/-- The expansion of `(z - w)^(-m-1)` for `|w| < |z|`. -/
theorem hasSum_zPole {z w : ℂ} (h : ‖w‖ < ‖z‖) (m : ℕ) :
    HasSum (fun i : ℕ => ((m + i).choose m : ℂ) * z ^ (-((m + i : ℕ) : ℤ) - 1) * w ^ i)
      ((z - w)⁻¹ ^ (m + 1)) := by
  have hz : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg w).trans_lt h)
  have hr : ‖w / z‖ < 1 := by rwa [norm_div, div_lt_one ((norm_nonneg w).trans_lt h)]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one m hr).mul_left (z⁻¹ ^ (m + 1)) using 1
  · funext i
    rw [show -((m + i : ℕ) : ℤ) - 1 = -((m + 1 + i : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_add, div_pow, inv_pow, add_comm i m]
    field_simp
  · rw [one_div, ← inv_pow, ← mul_pow, ← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ hz]

/-- The product of two convergent series of complex numbers. -/
private theorem hasSum_mul_prod {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ} {a b : ℂ} (hf : HasSum f a)
    (hg : HasSum g b) : HasSum (fun x : ι × κ => f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm (summable_norm_iff.mpr hf.summable)
    (summable_norm_iff.mpr hg.summable))

private theorem hasSum_zVar_pow_mul {c : MvRat n} {z : Fin (n + 1) → ℂ} {s : ℂ}
    (h : HasSum (fun k : Fin n → ℤ => radialCoeff n k c * ∏ i, z i.succ ^ (-k i - 1)) s) (a : ℕ) :
    HasSum (fun k : Fin (n + 1) → ℤ => radialCoeff (n + 1) k (zVar (n + 1) 0 ^ a * shift0 n c) *
      ∏ i, z i ^ (-k i - 1)) (z 0 ^ a * s) := by
  have hg : Function.Injective fun k : Fin n → ℤ => (Fin.cons (-(a : ℤ) - 1) k : Fin (n + 1) → ℤ) :=
    fun k k' h => (Fin.cons_injective2 h).2
  refine (hg.hasSum_iff fun k hk => ?_).mp ?_
  · rw [radialCoeff_zVar_pow_mul_shift0, ite_eq_right, zero_mul]
    exact fun h => hk ⟨Fin.tail k, by dsimp only; rw [← h, Fin.cons_self_tail]⟩
  · convert h.mul_left (z 0 ^ a) using 1
    funext k
    rw [Function.comp_apply, radialCoeff_zVar_pow_mul_shift0, Fin.cons_zero, ite_eq_left rfl,
      Fin.tail_cons, Fin.prod_univ_succ, Fin.cons_zero, neg_sub, sub_neg_eq_add,
      add_sub_cancel_left, zpow_natCast]
    simp only [Fin.cons_succ]
    ring

private theorem hasSum_zPole_mul {c : MvRat n} (hc : c ∈ ConfRing n) {z : Fin (n + 1) → ℂ}
    (hz : StrictAnti fun i => ‖z i‖) {s : ℂ}
    (h : HasSum (fun k : Fin n → ℤ => radialCoeff n k c * ∏ i, z i.succ ^ (-k i - 1)) s)
    (j : Fin n) (m : ℕ) :
    HasSum (fun k : Fin (n + 1) → ℤ => radialCoeff (n + 1) k
      (zPole (n + 1) 0 j.succ m * shift0 n c) * ∏ i, z i ^ (-k i - 1))
        ((z 0 - z j.succ)⁻¹ ^ (m + 1) * s) := by
  -- The exponents of the terms are `k₀ = m + i` and `k_{j+1} = k'_j - i`.
  let g : ℕ × (Fin n → ℤ) → Fin (n + 1) → ℤ := fun x =>
    Fin.cons ((m + x.1 : ℕ) : ℤ) (Function.update x.2 j (x.2 j - x.1))
  have hg : Function.Injective g := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h0 : ((m + i : ℕ) : ℤ) = (m + i' : ℕ) := congrFun h 0
    obtain rfl : i = i' := by omega
    refine Prod.ext rfl (funext fun l => ?_)
    have hl : Function.update k j (k j - i) l = Function.update k' j (k' j - i) l :=
      congrFun h l.succ
    rcases eq_or_ne l j with rfl | hl'
    · simpa using hl
    · simpa [hl'] using hl
  have hpole := hasSum_zPole (hz (Fin.succ_pos j)) m
  refine (hg.hasSum_iff fun k hk => ?_).mp ?_
  · rw [radialCoeff_zPole_mul_shift0_of_lt, zero_mul]
    by_contra h
    refine hk ⟨((k 0 - m).toNat, Function.update (Fin.tail k) j (Fin.tail k j + (k 0 - m))),
      funext (Fin.cases ?_ fun l => ?_)⟩
    · change ((m + (k 0 - m).toNat : ℕ) : ℤ) = k 0
      omega
    · change Function.update (Function.update (Fin.tail k) j _) j
        (Function.update (Fin.tail k) j _ j - ((k 0 - m).toNat : ℤ)) l = Fin.tail k l
      rcases eq_or_ne l j with rfl | hl
      · rw [Function.update_self, Function.update_self]; omega
      · rw [Function.update_of_ne hl, Function.update_of_ne hl]
  · convert hasSum_mul_prod hpole h using 1
    funext ⟨i, k⟩
    have hk : Function.update (Function.update k j (k j - i)) j
        (Function.update k j (k j - i) j + (m + i - m : ℕ)) = k := by
      rw [Nat.add_sub_cancel_left, Function.update_self, sub_add_cancel, Function.update_idem,
        Function.update_eq_self]
    change radialCoeff (n + 1) (Fin.cons ((m + i : ℕ) : ℤ) (Function.update k j (k j - i))) _ *
      ∏ l, z l ^ (-(Fin.cons ((m + i : ℕ) : ℤ) (Function.update k j (k j - i)) :
        Fin (n + 1) → ℤ) l - 1) = _
    rw [radialCoeff_zPole_mul_shift0, hk, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rcases eq_or_ne (radialCoeff n k c) 0 with h0 | h0
    · rw [h0, mul_zero, zero_mul, zero_mul, mul_zero]
    have hw : ∏ l, z l.succ ^ (-(Function.update k j (k j - i)) l - 1) =
        z j.succ ^ i * ∏ l, z l.succ ^ (-k l - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun l => z l.succ ^ (-k l - 1)) (Finset.mem_univ j), ← mul_assoc,
        Function.update_self]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
      rcases eq_or_ne (z j.succ) 0 with hz0 | hz0
      · -- Only the last point can be `0`, and there are no negative powers of the last variable.
        have hneg : k j < 0 := not_le.mp fun hk => h0 <| radialCoeff_eq_zero_of_isTop hc
          (fun l => not_lt.mp fun hl => (norm_nonneg (z l.succ)).not_gt <|
            (hz (Fin.succ_lt_succ_iff.mpr hl)).trans_eq (by simp [hz0])) hk
        obtain ⟨e, he⟩ : ∃ e : ℕ, k j = -(e : ℤ) - 1 := ⟨(-k j - 1).toNat, by omega⟩
        rw [he, show -(-(e : ℤ) - 1 - i) - 1 = ((i + e : ℕ) : ℤ) by push_cast; ring,
          show -(-(e : ℤ) - 1) - 1 = (e : ℤ) by ring, zpow_natCast, zpow_natCast, pow_add]
      · rw [← zpow_natCast, ← zpow_add₀ hz0]
        congr 1
        ring
    rw [hw]
    ring

/-- **The expansion of an element of `ConfRing n` converges absolutely to its value in the region
`|z₀| > |z₁| > ⋯`.** -/
theorem hasSum_radialCoeff {F : MvRat n} (hF : F ∈ ConfRing n) {z : Fin n → ℂ}
    (hz : StrictAnti fun i => ‖z i‖) :
    HasSum (fun k : Fin n → ℤ => radialCoeff n k F * ∏ i, z i ^ (-k i - 1)) (MvRat.eval z F) := by
  have inj {n : ℕ} {z : Fin n → ℂ} (hz : StrictAnti fun i => ‖z i‖) : Function.Injective z :=
    fun i j h => hz.injective (congrArg norm h)
  induction n with
  | zero =>
    obtain ⟨c, rfl⟩ := MvRat.constEquiv.symm.surjective F
    rw [show MvRat.eval z (MvRat.constEquiv.symm c) = c from MvRat.eval_algebraMap z c]
    convert hasSum_unique (fun k : Fin 0 → ℤ => radialCoeff 0 k (MvRat.constEquiv.symm c) *
      ∏ i, z i ^ (-k i - 1))
    rw [radialCoeff_zero, AlgEquiv.apply_symm_apply, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
  | succ n ih =>
    have hz' : StrictAnti fun i => ‖Fin.tail z i‖ := fun i j h => hz (Fin.succ_lt_succ_iff.mpr h)
    refine (ConfRing.induction_succ (P := fun F => F ∈ ConfRing (n + 1) ∧
      HasSum (fun k : Fin (n + 1) → ℤ => radialCoeff (n + 1) k F * ∏ i, z i ^ (-k i - 1))
        (MvRat.eval z F)) (fun a c hc => ?_) (fun j m c hc => ?_) (fun F G hF hG => ?_) hF).2
    · have h0 := pow_mem (zVar_mem_confRing (n + 1) 0) a
      refine ⟨mul_mem h0 (shift0_mem_confRing hc), ?_⟩
      rw [MvRat.eval_mul (inj hz) h0 (shift0_mem_confRing hc), MvRat.eval_zVar_pow,
        MvRat.eval_shift0 (inj hz') hc]
      exact hasSum_zVar_pow_mul (ih hc hz') a
    · have h0 := zPole_mem_confRing (Fin.succ_ne_zero j).symm m
      refine ⟨mul_mem h0 (shift0_mem_confRing hc), ?_⟩
      rw [MvRat.eval_mul (inj hz) h0 (shift0_mem_confRing hc), MvRat.eval_shift0 (inj hz') hc,
        MvRat.eval_zPole ((inj hz).ne (Fin.succ_ne_zero j).symm)]
      exact hasSum_zPole_mul hc hz (ih hc hz') j m
    · refine ⟨add_mem hF.1 hG.1, ?_⟩
      rw [MvRat.eval_add (inj hz) hF.1 hG.1]
      simp only [map_add, add_mul]
      exact hF.2.add hG.2

/-- **A correlation function is the sum of its series of vacuum expectation values** for
`|z₀| > |z₁| > ⋯`. -/
theorem hasSum_sphereCorr {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱}
    (ω : VacuumFunctional V) (v : Fin n → 𝒱) {z : Fin n → ℂ} (hz : StrictAnti fun i => ‖z i‖) :
    HasSum (fun k : Fin n → ℤ => ω (modeWord V v k) * ∏ i, z i ^ (-k i - 1))
      (MvRat.eval z (sphereCorr ω n v)) := by
  simpa only [radialCoeff_sphereCorr] using hasSum_radialCoeff (sphereCorr_mem_confRing ω n v) hz

end VOA.SphereCorrelators
