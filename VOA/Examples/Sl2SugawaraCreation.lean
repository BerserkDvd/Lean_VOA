/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2DiagonalQuotient

/-!
# Creation modes of the diagonal coset tensor

On diagonal invariants the normally ordered diagonal Casimir has only
two-creation terms. Taking the vacuum coefficient on the second factor
then gives a recursion entirely on the first factor.
-/

namespace VOA.Sl2Sugawara

open AffineVOA Sl2SemiInfinite Sl2Coset Sl2CosetConcrete Sl2DiagonalProjection
open Sl2DiagonalQuotient VacuumMoments
open scoped TensorProduct

noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ}

section Creation

variable {V : SuperVertexAlgebra M} (A : AffineSl2Action V k) (T : TranslationCovariant V)

/-- The two-creation part of the quadratic current. -/
def pairSum (n : ℕ) (x : M) : M :=
  ∑ p ∈ Finset.antidiagonal n, ∑ i : Fin 3, ∑ j : Fin 3,
    kappaInv i j • Jop A i (-(p.1 : ℤ)-1) (Jop A j (-(p.2 : ℤ)-1) x)

include T in
private theorem pair_creation (i j : Fin 3) (n : ℕ) {x : M} (hx : x ∈ cosetSubspace A) :
    mode (V.Y (Jop A i (-1) (A.current j))) (-(n : ℤ)-1) x =
      ∑ p ∈ Finset.antidiagonal n, Jop A i (-(p.1 : ℤ)-1) (Jop A j (-(p.2 : ℤ)-1) x) := by
  rw [T.normal_product_mode (A.current_even i) (A.current_even j),
    finsum_eq_sum_of_support_subset _ (s := Finset.Icc (0 : ℤ) n)]
  · apply Finset.sum_nbij' (fun m => (m.toNat, n - m.toNat)) (fun p : ℕ × ℕ => (p.1 : ℤ))
    · simp only [Finset.mem_Icc, Finset.mem_antidiagonal]
      intros
      omega
    · simp only [Finset.mem_Icc, Finset.mem_antidiagonal]
      intros
      omega
    · simp only [Finset.mem_Icc]
      intros
      omega
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      exact Prod.ext (by simp) (by simp only [Int.toNat_natCast]; omega)
    intro m hm
    obtain ⟨hm, hm'⟩ := Finset.mem_Icc.mp hm
    rw [normalOrderedε_apply, ite_eq_left hm, Module.End.mul_apply]
    simp only [Jop, mode_apply, show -(-(m.toNat : ℤ)-1)-1 = m by omega,
      show -(-((n - m.toNat : ℕ) : ℤ)-1)-1 = -(-(n : ℤ)-1)-1-m by omega]
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra h
    apply hm
    rw [normalOrderedε_apply, koszul_zero_left]
    split
    · have e := hx j (m - n - 1) (by omega)
      simp only [mode_apply, show -(m - n - 1)-1 = -(-(n : ℤ)-1)-1-m by omega] at e
      rw [Module.End.mul_apply, e, map_zero]
    · have e := hx i (-m-1) (by omega)
      simp only [mode_apply, show -(-m-1)-1 = m by omega] at e
      rw [one_smul, Module.End.mul_apply, e, map_zero]

include T in
theorem quadratic_mode_creation (n : ℕ) {x : M} (hx : x ∈ cosetSubspace A) :
    mode (V.Y (quadraticState A)) (-(n : ℤ)-1) x = pairSum A n x := by
  have h : mode (V.Y (quadraticState A)) (-(n : ℤ)-1) x =
      ∑ i : Fin 3, ∑ j : Fin 3, kappaInv i j •
        mode (V.Y (Jop A i (-1) (A.current j))) (-(n : ℤ)-1) x := by
    simp only [quadraticState, Jop, Fin.sum_univ_three, map_smul, map_add,
      mode_smul, mode_add, LinearMap.smul_apply, LinearMap.add_apply]
  rw [h, pairSum, Finset.sum_comm (s := Finset.antidiagonal n)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := Finset.antidiagonal n)]
  simp only [pair_creation A T _ _ n hx, Finset.smul_sum]

end Creation

variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (A : AffineSl2Action V.toPreVertexAlgebra.toSuper k)
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l) (hv : W.vacuum ≠ 0)

local notation "V₀" => V.toPreVertexAlgebra.toSuper
local notation "W₀" => W.toPreVertexAlgebra.toSuper
local notation "D" => TranslatedAffineSl2Action.toAffineSl2Action (diagonal V W A B)

/-- Take the vacuum coefficient of the right tensor factor. -/
def rightBra : M ⊗[ℂ] N →ₗ[ℂ] M :=
  (DiagonalProjection.project (bra W hv)).comp (TensorProduct.comm ℂ M N).toLinearMap

local notation "P" => rightBra (M := M) W hv

@[simp] theorem rightBra_tmul (x : M) (y : N) : P (x ⊗ₜ[ℂ] y) = bra W hv y • x := by
  simp [rightBra]

theorem rightBra_left (u : M) (m : ℤ) (z : M ⊗[ℂ] N) :
    P (mode (TensorVA.tenY V₀ W₀ (u ⊗ₜ[ℂ] (W₀).vacuum)) m z) =
      mode ((V₀).Y u) m (P z) := by
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y => rw [mode_apply, tenY_left_unit, rightBra_tmul, rightBra_tmul, map_smul]; rfl

theorem rightBra_right {u : N} {j m : ℤ} (hj : 0 < j) (hu : u ∈ W.grading j) (hm : m < 0)
    (z : M ⊗[ℂ] N) :
    P (mode (TensorVA.tenY V₀ W₀ ((V₀).vacuum ⊗ₜ[ℂ] u)) m z) = 0 := by
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul x y =>
    have he : u ∈ (W₀).parity 0 := DSMor.mem_parity_zero_toSuper _ _
    rw [mode_apply, tenY_right_unit_even _ _ he, rightBra_tmul]
    change bra W hv (W.smul u m y) • x = 0
    rw [bra_creation hv hj hu hm, zero_smul]

theorem rightBra_current (a : Fin 3) {m : ℤ} (hm : m < 0) (z : M ⊗[ℂ] N) :
    P (Jop D a m z) = Jop A a m (P z) := by
  change P (mode (TensorVA.tenY V₀ W₀ (tensorCurrentState A B a)) m z) = _
  rw [tensorCurrentState, map_add, mode_add, LinearMap.add_apply, map_add,
    rightBra_left, rightBra_right V W hv (by decide) (weight_one B a) hm, add_zero]

theorem rightBra_pairSum (n : ℕ) (z : M ⊗[ℂ] N) :
    P (pairSum D n z) = pairSum A n (P z) := by
  have h (a : Fin 3) (t : ℕ) := rightBra_current V W A B hv a
    (show -(t : ℤ)-1 < 0 by omega)
  simp only [pairSum, map_sum, map_smul, h]

variable (hk : k + 2 ≠ 0) (hl : l + 2 ≠ 0) (hd : k + l + 2 ≠ 0)

/-- One step of the projected vacuum descendant recursion. -/
theorem rightBra_coset (n : ℕ) (x : cosetSubspace D) :
    P (cosetMode D (diagonal V W A B).translation
      (tensorCosetConformalState A B hk hl hd (voaParityCompatible V)
        (voaParityCompatible W) (voaTensorGradingHyp V W)) (-(n : ℤ)-1) x).val =
      (2 * (k + 2))⁻¹ • V.smul (quadraticState A) (-(n : ℤ)-1) (P x.val) -
      (2 * (k + l + 2))⁻¹ • pairSum A n (P x.val) := by
  have h₂ : sugawaraState B ∈ W.grading 2 := by
    rw [← W.toPreVertexAlgebra.gradingC_intCast 2, Int.cast_ofNat]
    exact sugawaraState_weight B
  change P (mode (TensorVA.tenY V₀ W₀
    (sugawaraState A ⊗ₜ[ℂ] (W₀).vacuum + (V₀).vacuum ⊗ₜ[ℂ] sugawaraState B -
      sugawaraState D)) (-(n : ℤ)-1) x.val) = _
  rw [map_sub, mode_sub, LinearMap.sub_apply, map_sub, map_add, mode_add,
    LinearMap.add_apply, map_add, rightBra_left, rightBra_right V W hv (by decide) h₂
      (by omega), add_zero, sugawaraState, sugawaraState, map_smul, mode_smul,
    LinearMap.smul_apply, map_smul, mode_smul, LinearMap.smul_apply, map_smul]
  have e := quadratic_mode_creation D (diagonal V W A B).translation n x.property
  rw [← rightBra_pairSum V W A B hv, ← e]
  rfl

end
end VOA.Sl2Sugawara
