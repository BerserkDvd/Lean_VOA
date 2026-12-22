/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.SuperZeroModes
import VOA.SphereCorrelators.RadialExpansion
import VOA.SphereCorrelators.Uniqueness

/-!
# Correlation functions as generating functions of vacuum expectation values

The usual definition of a correlation function is as the rational function to which the series

  `∑ ω(v₀₍ₖ₀₎ (v₁₍ₖ₁₎ (⋯ 𝟙))) z₀^(-k₀-1) z₁^(-k₁-1) ⋯`

converges in the region `|z₀| > |z₁| > ⋯`.  In this library the correlation functions are defined by
a recursion.  This file proves that the two definitions agree.

Since a rational function is determined by its expansion, identities between correlation functions
can be read off from identities between vacuum expectation values.

## Main declarations

* `modeWord V v k` — the state `v₀₍ₖ₀₎ (v₁₍ₖ₁₎ (⋯ 𝟙))`.
* `smul_natCast_modeWord` — a nonnegative mode acting on such a state is a sum over the insertions.
* `radialCoeff_sphereCorr` — **the coefficients of the expansion of a correlation function in the
  region `|z₀| > |z₁| > ⋯` are the vacuum expectation values `ω(v₀₍ₖ₀₎ (v₁₍ₖ₁₎ (⋯ 𝟙)))`.**
* `sphereCorr_eq_iff`, `sphereCorr_eq_zero_iff` — correlation functions agree, or vanish, exactly
  when the vacuum expectation values do.

## References

* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras and
  modules*, Mem. Amer. Math. Soc. 494 (1993), Section 3.
-/

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {n : ℕ}

/-! ## Words in the modes applied to the vacuum -/

/-- The state `v₀₍ₖ₀₎ (v₁₍ₖ₁₎ (⋯ 𝟙))`. -/
noncomputable def modeWord (V : SuperNearVOA 𝒱) : ∀ {n : ℕ}, (Fin n → 𝒱) → (Fin n → ℤ) → 𝒱
  | 0, _, _ => V.vacuum
  | _ + 1, v, k => V.smul (v 0) (k 0) (modeWord V (Fin.tail v) (Fin.tail k))

section modeWord

variable (V : SuperNearVOA 𝒱)

@[simp] theorem modeWord_zero (v : Fin 0 → 𝒱) (k : Fin 0 → ℤ) : modeWord V v k = V.vacuum := rfl

theorem modeWord_succ (v : Fin (n + 1) → 𝒱) (k : Fin (n + 1) → ℤ) :
    modeWord V v k = V.smul (v 0) (k 0) (modeWord V (Fin.tail v) (Fin.tail k)) := rfl

@[simp] theorem modeWord_cons (u : 𝒱) (w : Fin n → 𝒱) (k : Fin (n + 1) → ℤ) :
    modeWord V (Fin.cons u w) k = V.smul u (k 0) (modeWord V w (Fin.tail k)) := rfl

/-- Every product `x₍ₖ₎ y` is such a word. -/
theorem modeWord_pair (x y : 𝒱) (k : ℤ) : modeWord V ![x, y] ![k, -1] = V.smul x k y := by
  change V.smul x k (V.smul y (-1) V.vacuum) = V.smul x k y
  rw [V.smul_def y, (V.creation y).1]

/-- The word vanishes if one of the states does. -/
theorem modeWord_eq_zero {v : Fin n → 𝒱} (k : Fin n → ℤ) (j : Fin n) (hj : v j = 0) :
    modeWord V v k = 0 := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [modeWord_succ]
    refine Fin.cases (fun hj => ?_) (fun j hj => ?_) j hj
    · rw [hj, V.smul_zero_leftε]
    · rw [ih (v := Fin.tail v) (Fin.tail k) j hj, V.smul_zero_rightε]

/-- A mode is additive in the state it acts on. -/
private theorem smul_sum {ι : Type*} (s : Finset ι) (u : 𝒱) (m : ℤ) (f : ι → 𝒱) :
    V.smul u m (∑ i ∈ s, f i) = ∑ i ∈ s, V.smul u m (f i) :=
  map_sum (mode (V.Y u) m) f s

/-- **A nonnegative mode `u₍ₖ₎` acting on `w₀₍ₗ₀₎ (w₁₍ₗ₁₎ (⋯ 𝟙))`** is a sum over the insertions:
the mode annihilates the vacuum, and its commutator with a mode of `w_j` involves the products
`u₍ₘ₎ w_j` with `m ≤ k`. -/
theorem smul_natCast_modeWord {p : ZMod 2} {u : 𝒱} (hu : u ∈ V.parity p) (k : ℕ)
    (w : Fin n → 𝒱) (l : Fin n → ℤ) :
    V.smul u (k : ℤ) (modeWord V w l) =
      ∑ j : Fin n, ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℂ) •
          modeWord V (modeAt V p u j m w) (Function.update l j (l j + (k - m : ℕ))) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (V.creation u).2 k (Int.natCast_nonneg k)
  | succ n ih =>
    obtain ⟨x, w, rfl⟩ : ∃ x w', w = Fin.cons x w' :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    rw [modeWord_cons, V.smul_natCast_smul hu, ih, Fin.sum_univ_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [modeAt_cons_zero, modeWord_cons, Function.update_self, Fin.tail_update_zero]
      congr 2
      rw [Finset.mem_range] at hm
      omega
    · rw [smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [modeAt_cons_succ, modeWord_cons, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Fin.tail_update_succ, V.smul_smul_right]
      rfl

end modeWord

/-! ## The expansion of the correlation functions -/

variable {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V)

/-- The expansion of a correlation function at `z₀ = ∞`: the coefficient of `z₀^(-k-1)` with `k ≥ 0`
is a sum over the insertions, with the products `v₀₍ₘ₎ v_j` for `m ≤ k`. -/
theorem infCoeff_sphereCorr_natCast {p : ZMod 2} {u : 𝒱} (hu : u ∈ V.parity p) (k : ℕ)
    (w : Fin n → 𝒱) :
    infCoeff n k (sphereCorr ω (n + 1) (Fin.cons u w)) =
      ∑ j : Fin n, ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℂ) • (zVar n j ^ (k - m) * sphereCorr ω n (modeAt V p u j m w)) := by
  obtain ⟨N, hN⟩ := exists_forall_smul_eq_zero V u w
  rw [sphereCorr_succ_range ω (v := Fin.cons u w) hu (N := max N (k + 1))
      (fun j m hm => hN j m ((le_max_left _ _).trans hm)), map_add, map_smul, infCoeff_shift0,
    ite_eq_right (by omega : (k : ℤ) ≠ -1), smul_zero, zero_add, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, ← Finset.sum_subset (Finset.range_mono (le_max_right N (k + 1))) fun m _ hm => ?_]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [infCoeff_mul_shift0, infCoeff_zPole, smul_mul_assoc]
    rfl
  · rw [Finset.mem_range, not_lt] at hm
    rw [infCoeff_mul_shift0, infCoeff_zPole, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
      zero_smul, zero_mul]

/-- **The coefficients of the expansion of a correlation function in the region `|z₀| > |z₁| > ⋯`
are vacuum expectation values**: the coefficient of `z₀^(-k₀-1) z₁^(-k₁-1) ⋯` is
`ω(v₀₍ₖ₀₎ (v₁₍ₖ₁₎ (⋯ 𝟙)))`. -/
theorem radialCoeff_sphereCorr (v : Fin n → 𝒱) (k : Fin n → ℤ) :
    radialCoeff n k (sphereCorr ω n v) = ω (modeWord V v k) := by
  induction n with
  | zero => rw [radialCoeff_zero, sphereCorr_zero, map_one, modeWord_zero, ω.apply_vacuum]
  | succ n ih =>
    obtain ⟨x, w, rfl⟩ : ∃ x w', v = Fin.cons x w' :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    rw [radialCoeff_succ, modeWord_cons]
    rcases lt_trichotomy (k 0) (-1) with hk | hk | hk
    · rw [infCoeff_apply, sphereCorr_laurentInf_neg ω _ (by omega), map_zero,
        ω.map_smul_le_neg_two x _ (by omega)]
    · rw [infCoeff_apply, hk, neg_add_cancel, sphereCorr_laurentInf_zero, map_smul,
        ω.map_smul_neg_one]
      exact congrArg (ω x * ·) (ih w (Fin.tail k))
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k 0 = m := ⟨(k 0).toNat, by omega⟩
      rw [hm]
      -- Split the first state into its even and odd parts.
      obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := V.toParityGrading.exists_parity_decomp x
      rw [MultilinearMap.cons_add, V.smul_add_left]
      simp only [map_add]
      congr 1 <;>
      · rw [infCoeff_sphereCorr_natCast ω ‹_›, smul_natCast_modeWord V ‹_›]
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        rw [radialCoeff_zVar_pow_mul, ih]

/-- **Two correlation functions agree if and only if the corresponding vacuum expectation values
agree**; the two functions can belong to different vertex algebras. -/
theorem sphereCorr_eq_iff {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℂ 𝒲] {W : SuperNearVOA 𝒲}
    {ω : VacuumFunctional V} {ω' : VacuumFunctional W} {v : Fin n → 𝒱} {w : Fin n → 𝒲} :
    sphereCorr ω n v = sphereCorr ω' n w ↔
      ∀ k : Fin n → ℤ, ω (modeWord V v k) = ω' (modeWord W w k) := by
  refine ⟨fun h k => ?_, fun h => eq_of_radialCoeff fun k => ?_⟩
  · have hk := congrArg (radialCoeff n k) h
    rwa [radialCoeff_sphereCorr, radialCoeff_sphereCorr] at hk
  · rw [radialCoeff_sphereCorr, radialCoeff_sphereCorr, h]

/-- A correlation function vanishes if and only if the corresponding vacuum expectation values
vanish. -/
theorem sphereCorr_eq_zero_iff {ω : VacuumFunctional V} {v : Fin n → 𝒱} :
    sphereCorr ω n v = 0 ↔ ∀ k : Fin n → ℤ, ω (modeWord V v k) = 0 := by
  refine ⟨fun h k => ?_, fun h => eq_zero_of_radialCoeff fun k => ?_⟩
  · have hk := congrArg (radialCoeff n k) h
    rwa [radialCoeff_sphereCorr, map_zero] at hk
  · rw [radialCoeff_sphereCorr, h]

end VOA.SphereCorrelators
