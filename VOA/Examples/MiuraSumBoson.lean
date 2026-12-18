/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Commutative.PartialDerivatives
import VOA.Examples.MiuraWAlgebra

/-!
# The sum boson of the Miura algebra

For `N` free bosons, the Heisenberg current `W^(1) = ∑_a J^[a]` of the Miura algebra is the sum
of the bosons.  Its creation modes multiply by the modes of the sum boson (`sumMapN`,
`sumMapN_X_mul`), its zero mode vanishes, and its annihilation modes are the derivatives along
the sum boson (`sumDerivN`, `smul_gen_one_pos`).  So a state commutes with `W^(1)` exactly when
these derivatives kill it (`mem_commutant_gen_one_iff`), and the modes of such a state commute
with the multiplication by the polynomials in the modes of the sum boson (`smul_sumMapN_mul`).

The retraction `X (p, a) ↦ X (p, a) − (1/N) ∑_b X (p, b)` onto the traceless bosons
(`retractN`) kills the modes of the sum boson (`retractN_sumMapN`) and fixes the states killed
by the derivatives along the sum boson (`retractN_eq_self`).

## Main declarations

* `Miura.sumMapN`, `sumDerivN`, `retractN` — the sum boson, the derivatives along it, and the
  retraction onto the traceless bosons.
* `Miura.retractN_sumMapN`, `retractN_eq_self`.
* `Miura.smul_gen_one_pos`, `sumMapN_X_mul`, `mem_commutant_gen_one_iff`.
* `Miura.sumMapN_mul_mem`, `smul_sumMapN_mul` — the multiplication by the polynomials in the
  modes of the sum boson.
-/

namespace VOA

namespace Miura

open scoped BigOperators
open PartialDerivatives
open MvPolynomial HeisenbergN

noncomputable section

variable (N : ℕ)

/-! ## §1  The sum boson and the traceless bosons -/

/-- The sum map: `a₋ₚ₋₁ ↦ ∑_b J^[b]₋ₚ₋₁`. -/
def sumMapN : FockN 1 →ₐ[ℂ] FockN N :=
  aeval fun p : ℕ × Fin 1 => ∑ b : Fin N, (X (p.1, b) : FockN N)

theorem sumMapN_X (n : ℕ) (a : Fin 1) : sumMapN N (X (n, a)) = ∑ b : Fin N, X (n, b) :=
  aeval_X _ _

/-- The derivative along the sum boson in the mode `p`. -/
def sumDerivN (p : ℕ) : Derivation ℂ (FockN N) (FockN N) :=
  ∑ a : Fin N, pderiv (p, a)

theorem sumDerivN_apply (p : ℕ) (y : FockN N) :
    sumDerivN N p y = ∑ a : Fin N, pderiv (p, a) y := by
  have h := congrFun (map_sum Derivation.coeFnAddMonoidHom
    (fun a : Fin N => (pderiv (p, a) : Derivation ℂ (FockN N) (FockN N))) Finset.univ) y
  rw [Finset.sum_apply] at h
  exact h

theorem sumDerivN_X (m j : ℕ) (a : Fin N) :
    sumDerivN N m (X (j, a)) = if j = m then 1 else 0 := by
  rw [sumDerivN_apply]
  simp only [pderiv_X, Pi.single_apply, Prod.mk.injEq]
  by_cases hj : j = m
  · simp [hj]
  · simp [hj]

/-- The chain rule for the sum map. -/
theorem pderiv_sumMapN (n : ℕ) (b : Fin N) (q : FockN 1) :
    pderiv (n, b) (sumMapN N q) = sumMapN N (pderiv (n, 0) q) := by
  have hD : ∀ i : ℕ × Fin 1, pderiv (n, b) (∑ c : Fin N, (X (i.1, c) : FockN N))
      = if i ∈ ({(n, 0)} : Finset (ℕ × Fin 1)) then MvPolynomial.C 1 else 0 := by
    rintro ⟨j, a⟩
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [map_sum]
    simp only [pderiv_X, Pi.single_apply, Prod.mk.injEq, Finset.mem_singleton]
    by_cases hj : j = n
    · simp [hj]
    · simp [hj]
  have h := derivation_aeval_of_const (pderiv (n, b))
    (fun p : ℕ × Fin 1 => ∑ c : Fin N, (X (p.1, c) : FockN N)) {(n, 0)} (fun _ => 1) hD q
  rw [Finset.sum_singleton, one_smul] at h
  exact h

theorem sumDerivN_sumMapN (n : ℕ) (q : FockN 1) :
    sumDerivN N n (sumMapN N q) = (N : ℂ) • sumMapN N (pderiv (n, 0) q) := by
  rw [sumDerivN_apply, Finset.sum_congr rfl fun b _ => pderiv_sumMapN N n b q, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

/-- The sum map commutes with the translations. -/
theorem dN_sumMapN (q : FockN 1) : dN N (sumMapN N q) = sumMapN N (dN 1 q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    obtain ⟨i, a⟩ := v
    have e1 : dN 1 (p * X (i, a)) = p * (((i : ℂ) + 1) • X (i + 1, a)) + X (i, a) * dN 1 p := by
      rw [Derivation.leibniz, dN_X, smul_eq_mul, smul_eq_mul]
    have e2 : dN N (∑ b : Fin N, (X (i, b) : FockN N)) =
        ((i : ℂ) + 1) • ∑ b : Fin N, (X (i + 1, b) : FockN N) := by
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => dN_X N i b
    rw [map_mul, sumMapN_X, Derivation.leibniz, e2, hp, e1, map_add, map_mul, map_mul, map_smul,
      sumMapN_X, sumMapN_X, smul_eq_mul, smul_eq_mul]

/-- The shear `J^[a] ↦ J^[a] + J^[o]` for `a ≠ o`. -/
def shearN (o : Fin N) : FockN N →ₐ[ℂ] FockN N :=
  aeval fun q : ℕ × Fin N => if q.2 = o then X q else (X q + X (q.1, o) : FockN N)

/-- The inverse shear `J^[a] ↦ J^[a] − J^[o]` for `a ≠ o`. -/
def unshearN (o : Fin N) : FockN N →ₐ[ℂ] FockN N :=
  aeval fun q : ℕ × Fin N => if q.2 = o then X q else (X q - X (q.1, o) : FockN N)

theorem unshearN_shearN (o : Fin N) (y : FockN N) : unshearN N o (shearN N o y) = y := by
  have h : (unshearN N o).comp (shearN N o) = AlgHom.id ℂ (FockN N) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    obtain ⟨j, a⟩ := v
    by_cases ha : a = o
    · simp [shearN, unshearN, ha]
    · simp [shearN, unshearN, ha]
  exact DFunLike.congr_fun h y

theorem shearN_unshearN (o : Fin N) (y : FockN N) : shearN N o (unshearN N o y) = y := by
  have h : (shearN N o).comp (unshearN N o) = AlgHom.id ℂ (FockN N) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    obtain ⟨j, a⟩ := v
    by_cases ha : a = o
    · simp [shearN, unshearN, ha]
    · simp [shearN, unshearN, ha]
  exact DFunLike.congr_fun h y

/-- The chain rule for the inverse shear: the derivative along the sum boson becomes the
derivative in the modes of `J^[o]`. -/
theorem sumDerivN_unshearN (o : Fin N) (m : ℕ) (z : FockN N) :
    sumDerivN N m (unshearN N o z) = unshearN N o (pderiv (m, o) z) := by
  have hD : ∀ i : ℕ × Fin N, sumDerivN N m
      (if i.2 = o then X i else (X i - X (i.1, o) : FockN N))
        = if i ∈ ({(m, o)} : Finset (ℕ × Fin N)) then MvPolynomial.C 1 else 0 := by
    rintro ⟨j, a⟩
    by_cases ha : a = o
    · by_cases hj : j = m
      · simp [sumDerivN_X, ha, hj]
      · simp [sumDerivN_X, ha, hj]
    · simp [sumDerivN_X, ha]
  have h := derivation_aeval_of_const (sumDerivN N m)
    (fun q : ℕ × Fin N => if q.2 = o then X q else (X q - X (q.1, o) : FockN N)) {(m, o)}
    (fun _ => 1) hD z
  rw [Finset.sum_singleton, one_smul] at h
  exact h

/-- The retraction onto the traceless bosons, `X (p, a) ↦ X (p, a) − (1/N) ∑_b X (p, b)`. -/
def retractN : FockN N →ₐ[ℂ] FockN N :=
  aeval fun q : ℕ × Fin N => (X q - (1 / (N : ℂ)) • ∑ b : Fin N, X (q.1, b) : FockN N)

theorem retractN_X (j : ℕ) (a : Fin N) :
    retractN N (X (j, a)) = X (j, a) - (1 / (N : ℂ)) • ∑ b : Fin N, X (j, b) :=
  aeval_X _ _

theorem retractN_sum_X (hN : N ≠ 0) (j : ℕ) : retractN N (∑ b : Fin N, X (j, b)) = 0 := by
  rw [map_sum]
  simp only [retractN_X]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hN),
    one_smul, sub_self]

/-- The retraction kills the modes of the sum boson. -/
theorem retractN_sumMapN (hN : N ≠ 0) (q : FockN 1) :
    retractN N (sumMapN N q) = algebraMap ℂ (FockN N) (constantCoeff q) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [sumMapN, aeval_C, AlgHom.commutes, constantCoeff_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    obtain ⟨n, a⟩ := v
    rw [map_mul, map_mul, hp, sumMapN_X, retractN_sum_X N hN, mul_zero, map_mul, constantCoeff_X,
      mul_zero, map_zero]

/-- **The retraction fixes the states killed by the derivatives along the sum boson.** -/
theorem retractN_eq_self (hN : N ≠ 0) {y : FockN N} (h : ∀ m, sumDerivN N m y = 0) :
    retractN N y = y := by
  obtain ⟨o, -⟩ : ∃ o : Fin N, True := ⟨⟨0, Nat.pos_of_ne_zero hN⟩, trivial⟩
  have hy : y = unshearN N o (shearN N o y) := (unshearN_shearN N o y).symm
  have hs : shearN N o y ∈ supported ℂ {i : ℕ × Fin N | i.2 ≠ o} := by
    refine mem_supported_of_pderiv_eq_zero fun i hi => ?_
    obtain ⟨m, a⟩ := i
    have ha : a = o := not_not.mp hi
    rw [ha]
    have e := h m
    rw [hy, sumDerivN_unshearN] at e
    have e' := congrArg (shearN N o) e
    rwa [shearN_unshearN, map_zero] at e'
  rw [supported_eq_range_rename] at hs
  obtain ⟨w, hw⟩ := hs
  have hcomp : (retractN N).comp ((unshearN N o).comp (rename
      (Subtype.val : {i : ℕ × Fin N | i.2 ≠ o} → ℕ × Fin N))) =
      (unshearN N o).comp (rename (Subtype.val : {i : ℕ × Fin N | i.2 ≠ o} → ℕ × Fin N)) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    obtain ⟨⟨j, a⟩, ha⟩ := v
    have ha' : a ≠ o := ha
    simp only [AlgHom.comp_apply, rename_X, unshearN, aeval_X, ite_eq_right ha', map_sub,
      retractN]
    module
  rw [hy, ← hw]
  exact DFunLike.congr_fun hcomp w

/-! ## §2  The modes of `W^(1)` -/

section Modes

variable (α : ℂ) (hα : α + 1 ≠ 0)

/-- The modes of `W^(1)` on the bosons. -/
theorem smul_gen_one_eq_sum (n : ℤ) (y : FockN N) :
    (ambient α hα N).smul (gen α N 1) n y = ∑ a : Fin N, oscN N (α + 1) a n y := by
  rw [gen_one_eq_currentStateN]
  change mode (YN N (α + 1) (currentStateN N fun _ => 1)) n y = _
  rw [mode_YN_currentStateN, oscBgN, LinearMap.sum_apply]
  simp only [one_smul]

/-- The zero mode of `W^(1)` vanishes. -/
theorem smul_gen_one_zero (y : FockN N) : (ambient α hα N).smul (gen α N 1) 0 y = 0 := by
  rw [smul_gen_one_eq_sum]
  simp only [oscN_zero, LinearMap.zero_apply, Finset.sum_const_zero]

/-- The annihilation modes of `W^(1)` are the derivatives along the sum boson. -/
theorem smul_gen_one_pos (m : ℕ) (y : FockN N) :
    (ambient α hα N).smul (gen α N 1) ((m : ℤ) + 1) y =
      (((m : ℂ) + 1) * (α + 1)) • sumDerivN N m y := by
  rw [smul_gen_one_eq_sum, sumDerivN_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [oscN_apply_pos _ _ _ (by omega), show (((m : ℤ) + 1) - 1).toNat = m by omega, smul_smul]
  congr 1
  push_cast
  ring

/-- The creation modes of `W^(1)` multiply by the modes of the sum boson. -/
theorem sumMapN_X_mul (m : ℕ) (w : FockN N) :
    sumMapN N (X (m, 0)) * w = (ambient α hα N).smul (gen α N 1) (-(m : ℤ) - 1) w := by
  rw [smul_gen_one_eq_sum, sumMapN_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [oscN_apply_neg _ _ _ (by omega), show (-(-(m : ℤ) - 1) - 1).toNat = m by omega]

/-- **A state commutes with `W^(1)` if and only if the derivatives along the sum boson kill
it.** -/
theorem mem_commutant_gen_one_iff (y : FockN N) :
    y ∈ ModeCommutant.commutant (ambient α hα N) {gen α N 1} ↔ ∀ m, sumDerivN N m y = 0 := by
  rw [ModeCommutant.mem_iff]
  constructor
  · intro h m
    have h' := h (gen α N 1) rfl ((m : ℤ) + 1) (by omega)
    rw [smul_gen_one_pos] at h'
    refine (smul_eq_zero.mp h').resolve_left (mul_ne_zero ?_ hα)
    exact_mod_cast Nat.succ_ne_zero m
  · intro h a ha n hn
    rw [Set.mem_singleton_iff.mp ha]
    rcases hn.eq_or_lt with rfl | hn
    · exact smul_gen_one_zero N α hα y
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [smul_gen_one_pos, h m, smul_zero]

/-- A subspace stable under the creation modes of `W^(1)` is stable under the multiplication by
the polynomials in the modes of the sum boson. -/
theorem sumMapN_mul_mem {S : Submodule ℂ (FockN N)}
    (hS : ∀ m : ℕ, ∀ y ∈ S, (ambient α hα N).smul (gen α N 1) (-(m : ℤ) - 1) y ∈ S)
    (q : FockN 1) {s : FockN N} (hs : s ∈ S) : sumMapN N q * s ∈ S := by
  induction q using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [show sumMapN N (MvPolynomial.C a) = MvPolynomial.C a from aeval_C _ a, C_mul']
    exact S.smul_mem a hs
  | add p q hp hq =>
    rw [map_add, add_mul]
    exact S.add_mem (hp hs) (hq hs)
  | mul_X p v hp =>
    obtain ⟨m, a⟩ := v
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [map_mul, mul_comm (sumMapN N p), mul_assoc, sumMapN_X_mul N α hα]
    exact hS m _ (hp hs)

/-- The modes of a state that commutes with `W^(1)` commute with the multiplication by the
polynomials in the modes of the sum boson. -/
theorem smul_sumMapN_mul {u : FockN N}
    (hu : u ∈ ModeCommutant.commutant (ambient α hα N) {gen α N 1}) (n : ℤ) (q : FockN 1)
    (w : FockN N) :
    (ambient α hα N).smul u n (sumMapN N q * w) = sumMapN N q * (ambient α hα N).smul u n w := by
  have hcomm : ∀ m n' : ℤ, Commute (mode ((ambient α hα N).Y (gen α N 1)) m)
      (mode ((ambient α hα N).Y u) n') :=
    ModeCommutant.regular_iff_commute.mp fun n' hn' => hu (gen α N 1) rfl n' hn'
  induction q using MvPolynomial.induction_on generalizing w with
  | C a =>
    rw [show sumMapN N (MvPolynomial.C a) = MvPolynomial.C a from aeval_C _ a, C_mul', C_mul',
      PreVertexAlgebra.smul_smul_right]
  | add p q hp hq =>
    rw [map_add, add_mul, add_mul, PreVertexAlgebra.smul_add_right, hp, hq]
  | mul_X p v hp =>
    obtain ⟨m, a⟩ := v
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [map_mul, mul_assoc, mul_assoc, sumMapN_X_mul N α hα, hp, sumMapN_X_mul N α hα]
    congr 1
    exact (DFunLike.congr_fun (hcomm (-(m : ℤ) - 1) n).eq w).symm

end Modes

end

end Miura

end VOA
