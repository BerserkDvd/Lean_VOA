/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DiagonalMatrixEnergy
import VOA.Examples.MatrixHighest

/-!
# The Sugawara energy on a stable subspace of a vertex algebra

For currents of `𝔰𝔩_n` at a level `k ≠ −n` in an even vertex algebra `U`, let `E = S₍₁₎` be the mode
of the Sugawara vector `S`.  On the vectors killed by the positive modes the Casimir operator is
`2(k + n) E` (`cas_eq_sugawaraEnergy`).

Let `Y` be a subspace of `U` that is stable under the currents, given by an injective map that
intertwines the currents.  If the conformal weights of `U` are natural numbers, `Y` is graded by
finite-dimensional pieces, in the sense of `Examples.MatrixHighest` (`grading_of_inclusion`); and
`E` acts on its highest weight vectors by the Casimir scalar (`energy_highest_of_inclusion`).

## Main declarations

* `VacuumCurrents.sum_form_bracket`, `high_sugawara`, `op_sugawara` — the products `x₍ₘ₎S` of the
  currents with the Sugawara vector, `m ≥ 0`.
* `MatrixCurrent.cas_eq_sugawaraEnergy`, **`grading_of_inclusion`**,
  **`energy_highest_of_inclusion`**.
-/

namespace VOA

open Module (End)

/-! ## §1  The products of the currents with the Sugawara vector -/

namespace AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite

noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ} {v : M}
  (D : LieData κ ι) (A : VacuumCurrents κ k v)

/-- The invariant form contracted with the adjoint action vanishes. -/
theorem sum_form_bracket (x : 𝔤) : ∑ i, κ ⁅x, D.basis i⁆ (D.dual i) = 0 := by
  have h1 : ∑ i, κ ⁅x, D.basis i⁆ (D.dual i) = ∑ i, κ ⁅x, D.dual i⁆ (D.basis i) :=
    InvariantCubic.dual_exchange D (fun a c => κ ⁅x, a⁆ c)
      (fun c => ⟨fun a b => by simp, fun r a => by simp⟩)
      (fun a => ⟨fun c d => by simp, fun r c => by simp⟩)
  have h2 : ∀ i, κ ⁅x, D.dual i⁆ (D.basis i) = -κ ⁅x, D.basis i⁆ (D.dual i) := fun i => by
    rw [D.invariant.invariant, D.invariant.invariant, ← lie_skew, map_neg]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_neg_distrib] at h1
  exact self_eq_neg.mp h1

/-- **The products `x₍ₘ₎S` with the Sugawara vector vanish for `m ≥ 2`.** -/
theorem high_sugawara (m : ℤ) (hm : 2 ≤ m) (x : 𝔤) : A.op m x (sugawara D A) = 0 := by
  have hone : ∀ (m : ℤ), 1 ≤ m → ∀ a b : 𝔤, A.op m a (A.op (-1) b v) =
      if m = 1 then (k * κ a b) • v else 0 := by
    intro m hm a b
    rw [A.comm, A.vacuum m (by omega), map_zero, zero_add, A.vacuum _ (by omega), zero_add]
    by_cases h : m = 1
    · subst h
      rw [ite_eq_left (by norm_num), ite_eq_left rfl]
      push_cast
      rw [one_mul]
    · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
  have h : ∀ i, A.op m x (A.op (-1) (D.basis i) (A.op (-1) (D.dual i) v)) =
      if m = 2 then (k * κ ⁅x, D.basis i⁆ (D.dual i)) • v else 0 := fun i => by
    rw [A.comm, hone m (by omega), ite_eq_right (by omega : ¬ m = 1), map_zero, zero_add,
      hone _ (by omega), ite_eq_right (by omega : ¬ m + -1 = 0), zero_smul, add_zero]
    by_cases h2 : m = 2
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  rw [sugawara, map_smul, map_sum, Finset.sum_congr rfl fun i _ => h i]
  by_cases h2 : m = 2
  · simp only [ite_eq_left h2]
    rw [← Finset.sum_smul, ← Finset.mul_sum, sum_form_bracket, mul_zero, zero_smul, smul_zero]
  · simp only [ite_eq_right h2, Finset.sum_const_zero, smul_zero]

/-- **The products of the currents with the Sugawara vector.** -/
theorem op_sugawara (hk : k + D.h ≠ 0) (x : 𝔤) (i : ℕ) :
    A.op i x (sugawara D A) = if i = 1 then A.op (-1) x v else 0 := by
  rcases i with _ | _ | i
  · rw [ite_eq_right (by omega)]
    exact zero_sugawara D A x
  · rw [ite_eq_left (by omega)]
    exact one_sugawara D A hk x
  · rw [ite_eq_right (by omega)]
    exact high_sugawara D A _ (by push_cast; omega) x

end

end AffineGeneral.VacuumCurrents

/-! ## §2  The energy operator -/

namespace AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl Sl2SemiInfinite Sl2CosetConcrete

noncomputable section

variable {n : ℕ} [Nontrivial (Fin n)] [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ}
  {U : SuperVertexAlgebra M} (A : VacuumCurrents (form (Fin n)) k U.vacuum)
  (H : TranslationCovariant U) (he : ∀ x, x ∈ U.parity 0) (hr : Realized U A)
  (hk : k + (n : ℂ) ≠ 0)

omit [NeZero n] in
theorem data_h : (data (Fin n)).h = (n : ℂ) := by
  change ((Fintype.card (Fin n) : ℕ) : ℂ) = n
  rw [Fintype.card_fin]

include H he hr hk in
/-- **The Casimir operator on the vectors killed by the positive modes** is the energy times
`2(k + n)`. -/
theorem cas_eq_sugawaraEnergy {x : M} (hp : ∀ m : ℤ, 0 < m → ∀ a, A.op m a x = 0) :
    (matrixAction A).cas x = (2 * (k + n)) • sugawaraEnergy U A x := by
  have hk' : k + (data (Fin n)).h ≠ 0 := by rwa [data_h]
  unfold sugawaraEnergy
  rw [sugawara_primary (data (Fin n)) U H he A hr hp, data_h, smul_inv_smul₀
    (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hk)]
  rw [change_basis (data (Fin n)) (fun a b => A.op 0 b (A.op 0 a x))]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact ((matrixAction A).cas_apply x)
  · intro; constructor <;> intros <;> simp
  · intro; constructor <;> intros <;> simp

omit [Nontrivial (Fin n)] in
include hr in
/-- **The grading of a stable subspace** of a vertex algebra with currents, if the conformal weights
of the vertex algebra are natural numbers.  The subspace is given by an injective linear map `f`
that intertwines currents `B` with the currents `A` of the vertex algebra. -/
theorem grading_of_inclusion (hs : DSMor.NatSupported U.grading)
    (h1 : ∀ a, A.op (-1) a U.vacuum ∈ U.grading 1) {Y : Type*} [AddCommGroup Y]
      [Module ℂ Y] {y₀ : Y}
    (B : VacuumCurrents (form (Fin n)) k y₀) (f : Y →ₗ[ℂ] M) (hf : Function.Injective f)
    (hB : ∀ m x y, f (B.op m x y) = A.op m x (f y)) (hi : ⨆ μ, weightVec B μ = ⊤)
    (htop : ⨆ d : ℕ, (U.grading ((d : ℕ) : ℂ)).comap f = ⊤) :
    IntegralGrading B (fun d : ℕ => (U.grading ((d : ℕ) : ℂ)).comap f) where
  finite d := by
    have := U.finrank ((d : ℕ) : ℂ)
    exact Module.Finite.of_injective
      (f.restrict (p := (U.grading ((d : ℕ) : ℂ)).comap f) (q := U.grading ((d : ℕ) : ℂ))
        fun _ hy => hy)
      fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  top := htop
  integral := hi
  lower d e m hde x u hu := by
    have h := weight_shift U A hr h1 m x _ (f u) (Submodule.mem_comap.mp hu)
    rw [Submodule.mem_comap, hB]
    rwa [show ((d : ℕ) : ℂ) - (m : ℂ) = ((e : ℕ) : ℂ) by
      have : ((e : ℤ) : ℂ) = ((d - m : ℤ) : ℂ) := by rw [hde]
      push_cast at this
      exact this.symm] at h
  below d m hdm x u hu := by
    have h := weight_shift U A hr h1 m x _ (f u) (Submodule.mem_comap.mp hu)
    rw [hs _ (by
      rintro ⟨j, hj⟩
      have h2 : ((j : ℤ) : ℂ) = ((d - m : ℤ) : ℂ) := by
        push_cast
        exact hj
      have h3 : (j : ℤ) = d - m := Int.cast_injective h2
      omega), Submodule.mem_bot, ← hB] at h
    exact hf (h.trans (map_zero f).symm)

include H he hr hk in
/-- **The Sugawara energy on the highest weight vectors** of a stable subspace, given as in
`grading_of_inclusion`. -/
theorem energy_highest_of_inclusion {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {y₀ : Y}
    (B : VacuumCurrents (form (Fin n)) k y₀) (f : Y →ₗ[ℂ] M) (hf : Function.Injective f)
    (hB : ∀ m x y, f (B.op m x y) = A.op m x (f y)) (E : End ℂ Y)
    (hE : ∀ y, f (E y) = sugawaraEnergy U A (f y)) {μ : Fin n → ℤ} {u : Y}
    (hu : u ∈ highest B μ) : E u = ((2 * (k + n))⁻¹ * (casValue μ : ℂ)) • u := by
  have h1 := cas_highest hu.2.1 hu.2.2
  have h2 : (2 * (k + (n : ℂ))) • E u = (matrixAction B).cas u := by
    refine hf ?_
    have h := cas_eq_sugawaraEnergy A H he hr hk (x := f u)
      (fun m hm a => by rw [← hB, hu.1 m hm a, map_zero])
    rw [map_smul, hE, ← h, Action.cas_apply, Action.cas_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact ((hB 0 _ _).trans (congrArg (A.op 0 (matrixRoot i j)) (hB 0 _ _))).symm
  rw [mul_smul, ← h1, ← h2, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hk), one_smul]

end

end AffineGeneral.MatrixCurrent

end VOA
