/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Modules.ContravariantPairing
import VOA.Modules.SquareZero

/-!
# Contravariant pairings of tensor products of modules

Let `W₁`, `W₂` be vertex operator algebras with modules `M₁`, `M₁'` of `W₁` and `M₂`, `M₂'` of `W₂`,
and let `B₁ : M₁ × M₁' → ℂ`, `B₂ : M₂ × M₂' → ℂ` be contravariant pairings
(`Modules.ContravariantPairing`), twisted by linear maps `θ₁`, `θ₂` of the algebras.  The algebra
`W₁ ⊗ W₂` acts on `M₁ ⊗ M₂` by

  `(a ⊗ b)₍ₘ₎(u ⊗ v) = ∑_j a₍₋ⱼ₋₁₎u ⊗ b₍ₘ₊ⱼ₎v`   (`IsTensorAct`).

**Theorem** (`tenPairing_act`).  The pairing `B₁ ⊗ B₂` is contravariant: for a state `c` of weight
`D` of `W₁ ⊗ W₂`

  `B(c₍ₘ₎U, X) = (−1)^D ∑_r 1/r! B(U, (L₁^r θc)₍₂D₋ₘ₋₂₋ᵣ₎X)`,

with `θ = θ₁ ⊗ θ₂` and `L₁ = L₁ ⊗ 1 + 1 ⊗ L₁`.

So if a subspace `T` of `M₁' ⊗ M₂'` is stable under the modes of a subalgebra that is stable under
`θ` and `L₁`, then the vectors of `M₁ ⊗ M₂` that annihilate `T` are stable under these modes as well
(`tenPairing_annihilator`).

## Main declarations

* `tenPairing`, `tenPairing_injective`, `IsTensorAct`, `tenL1`, `tenL1_pow_tmul`, `tenWeight`.
* `tenPairing_act_tmul`, **`tenPairing_act`**, **`tenPairing_annihilator`**.
-/

namespace VOA

open Module (End)
open Finset (range)
open scoped TensorProduct

noncomputable section

variable {𝒱₁ 𝒱₂ M₁ M₂ M₁' M₂' : Type*} [AddCommGroup 𝒱₁] [Module ℂ 𝒱₁] [AddCommGroup 𝒱₂]
  [Module ℂ 𝒱₂] [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₁']
  [Module ℂ M₁'] [AddCommGroup M₂'] [Module ℂ M₂'] {W₁ : VertexOperatorAlgebra 𝒱₁}
  {W₂ : VertexOperatorAlgebra 𝒱₂}

/-! ## §1  Definitions -/

/-- **The tensor product of two pairings.** -/
def tenPairing (B₁ : M₁ →ₗ[ℂ] M₁' →ₗ[ℂ] ℂ) (B₂ : M₂ →ₗ[ℂ] M₂' →ₗ[ℂ] ℂ) :
    M₁ ⊗[ℂ] M₂ →ₗ[ℂ] M₁' ⊗[ℂ] M₂' →ₗ[ℂ] ℂ :=
  TensorProduct.dualDistrib ℂ M₁' M₂' ∘ₗ TensorProduct.map B₁ B₂

theorem tenPairing_tmul (B₁ : M₁ →ₗ[ℂ] M₁' →ₗ[ℂ] ℂ) (B₂ : M₂ →ₗ[ℂ] M₂' →ₗ[ℂ] ℂ) (u : M₁) (v : M₂)
    (x : M₁') (y : M₂') : tenPairing B₁ B₂ (u ⊗ₜ[ℂ] v) (x ⊗ₜ[ℂ] y) = B₁ u x * B₂ v y := rfl

/-- **The tensor product of two pairings is nondegenerate** in the first argument if both are. -/
theorem tenPairing_injective {B₁ : M₁ →ₗ[ℂ] M₁' →ₗ[ℂ] ℂ} {B₂ : M₂ →ₗ[ℂ] M₂' →ₗ[ℂ] ℂ}
    (h₁ : Function.Injective B₁) (h₂ : Function.Injective B₂) :
    Function.Injective (tenPairing B₁ B₂) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun U hU => ?_
  let e := Module.Basis.ofVectorSpace ℂ M₂
  obtain ⟨f, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight e).symm.surjective U
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hU
  -- the components of the first factor pair to zero
  have h3 : ∀ i, f i = 0 := fun i => by
    refine h₁ (((LinearMap.ext fun x => ?_) : B₁ (f i) = 0).trans (map_zero B₁).symm)
    have h4 : ∑ i ∈ f.support, B₁ (f i) x • e i = 0 := by
      refine h₂ (((LinearMap.ext fun y => ?_) : _ = (0 : M₂' →ₗ[ℂ] ℂ)).trans (map_zero B₂).symm)
      have h5 := LinearMap.congr_fun hU (x ⊗ₜ[ℂ] y)
      rw [Finsupp.sum, map_sum, LinearMap.sum_apply] at h5
      rw [map_sum, LinearMap.sum_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h5
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, tenPairing_tmul]
    by_cases hi : i ∈ f.support
    · exact linearIndependent_iff'.mp e.linearIndependent f.support _ h4 i hi
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
  rw [show f = 0 from Finsupp.ext h3, map_zero]

/-- **The action of the tensor product of two algebras** on the tensor product of two modules: the
operators `act a m` are linear in the state, and on pure tensors
`(a ⊗ b)₍ₘ₎(u ⊗ v) = ∑_j a₍₋ⱼ₋₁₎u ⊗ b₍ₘ₊ⱼ₎v`. -/
structure IsTensorAct (A₁ : WeakModule W₁ M₁) (A₂ : WeakModule W₂ M₂)
    (act : 𝒱₁ ⊗[ℂ] 𝒱₂ → ℤ → End ℂ (M₁ ⊗[ℂ] M₂)) : Prop where
  add : ∀ a b m, act (a + b) m = act a m + act b m
  smul : ∀ (c : ℂ) a m, act (c • a) m = c • act a m
  tmul : ∀ a b (m : ℤ) u v, act (a ⊗ₜ[ℂ] b) m (u ⊗ₜ[ℂ] v) =
    ∑ᶠ j : ℤ, mode (A₁.YM a) (-j - 1) u ⊗ₜ[ℂ] mode (A₂.YM b) (m + j) v

namespace IsTensorAct

variable {A₁ : WeakModule W₁ M₁} {A₂ : WeakModule W₂ M₂}
  {act : 𝒱₁ ⊗[ℂ] 𝒱₂ → ℤ → End ℂ (M₁ ⊗[ℂ] M₂)} (h : IsTensorAct A₁ A₂ act)

include h

theorem zero (m : ℤ) : act 0 m = 0 := by
  have h1 := h.smul 0 0 m
  rwa [zero_smul, zero_smul] at h1

theorem sum {ι : Type*} (s : Finset ι) (f : ι → 𝒱₁ ⊗[ℂ] 𝒱₂) (m : ℤ) :
    act (∑ i ∈ s, f i) m = ∑ i ∈ s, act (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, h.zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add, ih]

omit h in
/-- The products of a pure tensor with a pure tensor have finitely many terms. -/
theorem finite_support (A₁ : WeakModule W₁ M₁) (A₂ : WeakModule W₂ M₂) (a : 𝒱₁) (b : 𝒱₂) (m : ℤ)
    (u : M₁) (v : M₂) : (Function.support fun j : ℤ =>
      mode (A₁.YM a) (-j - 1) u ⊗ₜ[ℂ] mode (A₂.YM b) (m + j) v).Finite := by
  obtain ⟨T₁, h₁⟩ := A₁.truncation a u
  obtain ⟨T₂, h₂⟩ := A₂.truncation b v
  refine Set.Finite.subset (Set.finite_Icc (-T₁) (T₂ - m)) fun j hj => ?_
  rw [Set.mem_Icc]
  refine ⟨not_lt.mp fun h0 => hj ?_, not_lt.mp fun h0 => hj ?_⟩
  · exact (congrArg (· ⊗ₜ[ℂ] _) (h₁ _ (by omega))).trans (TensorProduct.zero_tmul _ _)
  · exact (congrArg (_ ⊗ₜ[ℂ] ·) (h₂ _ (by omega))).trans (TensorProduct.tmul_zero _ _)

/-- The pairing with a product. -/
theorem pairing_right {N₁ N₂ : Type*} [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂]
    [Module ℂ N₂] (B₁ : N₁ →ₗ[ℂ] M₁ →ₗ[ℂ] ℂ) (B₂ : N₂ →ₗ[ℂ] M₂ →ₗ[ℂ] ℂ) (a : 𝒱₁) (b : 𝒱₂) (m : ℤ)
    (u : N₁) (v : N₂) (x : M₁) (y : M₂) :
    tenPairing B₁ B₂ (u ⊗ₜ[ℂ] v) (act (a ⊗ₜ[ℂ] b) m (x ⊗ₜ[ℂ] y)) =
      ∑ᶠ j : ℤ, B₁ u (mode (A₁.YM a) (-j - 1) x) * B₂ v (mode (A₂.YM b) (m + j) y) := by
  rw [h.tmul, map_finsum _ (finite_support A₁ A₂ a b m x y)]
  exact finsum_congr fun j => tenPairing_tmul _ _ _ _ _ _

theorem pairing_left {N₁ N₂ : Type*} [AddCommGroup N₁] [Module ℂ N₁] [AddCommGroup N₂]
    [Module ℂ N₂] (B₁ : M₁ →ₗ[ℂ] N₁ →ₗ[ℂ] ℂ) (B₂ : M₂ →ₗ[ℂ] N₂ →ₗ[ℂ] ℂ) (a : 𝒱₁) (b : 𝒱₂) (m : ℤ)
    (u : M₁) (v : M₂) (x : N₁) (y : N₂) :
    tenPairing B₁ B₂ (act (a ⊗ₜ[ℂ] b) m (u ⊗ₜ[ℂ] v)) (x ⊗ₜ[ℂ] y) =
      ∑ᶠ j : ℤ, B₁ (mode (A₁.YM a) (-j - 1) u) x * B₂ (mode (A₂.YM b) (m + j) v) y := by
  refine (congrArg ((tenPairing B₁ B₂).flip (x ⊗ₜ[ℂ] y)) (h.tmul a b m u v)).trans ?_
  rw [map_finsum _ (finite_support A₁ A₂ a b m u v)]
  exact finsum_congr fun j => (LinearMap.flip_apply (tenPairing B₁ B₂) _ (x ⊗ₜ[ℂ] y)).trans
    (tenPairing_tmul B₁ B₂ (mode (A₁.YM a) (-j - 1) u) (mode (A₂.YM b) (m + j) v) x y)

end IsTensorAct

variable (W₁ W₂) in
/-- The operator `L₁` of a tensor product. -/
def tenL1 : End ℂ (𝒱₁ ⊗[ℂ] 𝒱₂) := (W₁.L 1).rTensor 𝒱₂ + (W₂.L 1).lTensor 𝒱₁

/-- The divided powers of the operator `L₁` of a tensor product. -/
theorem tenL1_pow_tmul (r : ℕ) (a : 𝒱₁) (b : 𝒱₂) :
    ((r.factorial : ℂ)⁻¹) • (tenL1 W₁ W₂ ^ r) (a ⊗ₜ[ℂ] b) = ∑ i ∈ range (r + 1),
      (((i.factorial : ℂ)⁻¹) * (((r - i).factorial : ℂ)⁻¹)) •
        ((W₁.L 1 ^ i) a ⊗ₜ[ℂ] (W₂.L 1 ^ (r - i)) b) := by
  have hc : Commute ((W₁.L 1).rTensor 𝒱₂) ((W₂.L 1).lTensor 𝒱₁) := by
    refine TensorProduct.ext' fun x y => ?_
    rfl
  rw [tenL1, hc.add_pow, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [LinearMap.rTensor_pow, LinearMap.lTensor_pow, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, map_smul,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, smul_smul]
  congr 1
  have h1 : ((r.choose i : ℕ) : ℂ) * i.factorial * (r - i).factorial = r.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h2 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have h3 : ((r - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (r - i).factorial_ne_zero
  have h4 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  field_simp
  linear_combination h1

/-! ## §2  The contravariance of the tensor product -/

/-- A bound beyond which the modes of finitely many states vanish on a vector. -/
theorem WeakModule.exists_bound_family (A : WeakModule W₁ M₁) (f : ℕ → 𝒱₁) (K : ℕ) (x : M₁) :
    ∃ T : ℤ, ∀ s < K, ∀ n : ℤ, T ≤ n → mode (A.YM (f s)) n x = 0 := by
  induction K with
  | zero => exact ⟨0, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ K ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := A.truncation (f K) x
    refine ⟨max T T', fun s hs n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
    · exact hT s h n ((le_max_left _ _).trans hn)
    · exact hT' n ((le_max_right _ _).trans hn)

/-- The product of two finite sums of functions of an index, summed over the index. -/
theorem sum_mul_sum_index (S : Finset ℤ) (K : ℕ) (c d : ℂ) (w : ℕ → ℂ) (X Y : ℕ → ℤ → ℂ) :
    ∑ j ∈ S, (c * ∑ s ∈ range K, w s * X s j) * (d * ∑ t ∈ range K, w t * Y t j) =
      c * d * ∑ s ∈ range K, ∑ t ∈ range K, w s * w t * ∑ j ∈ S, X s j * Y t j := by
  have h1 : ∀ j, (c * ∑ s ∈ range K, w s * X s j) * (d * ∑ t ∈ range K, w t * Y t j) =
      c * d * ∑ s ∈ range K, ∑ t ∈ range K, w s * w t * (X s j * Y t j) := fun j => by
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_)
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm

section Main

variable {A₁ : WeakModule W₁ M₁} {A₂ : WeakModule W₂ M₂} {A₁' : WeakModule W₁ M₁'}
  {A₂' : WeakModule W₂ M₂'} {θ₁ : 𝒱₁ →ₗ[ℂ] 𝒱₁} {θ₂ : 𝒱₂ →ₗ[ℂ] 𝒱₂} {B₁ : M₁ →ₗ[ℂ] M₁' →ₗ[ℂ] ℂ}
  {B₂ : M₂ →ₗ[ℂ] M₂' →ₗ[ℂ] ℂ} {act : 𝒱₁ ⊗[ℂ] 𝒱₂ → ℤ → End ℂ (M₁ ⊗[ℂ] M₂)}
  {act' : 𝒱₁ ⊗[ℂ] 𝒱₂ → ℤ → End ℂ (M₁' ⊗[ℂ] M₂')} (hA : IsTensorAct A₁ A₂ act)
  (hA' : IsTensorAct A₁' A₂' act') (h₁ : Contravariant A₁ A₁' θ₁ B₁)
  (h₂ : Contravariant A₂ A₂' θ₂ B₂)

include hA hA' h₁ h₂ in
/-- **The contravariance on pure tensors.** -/
theorem tenPairing_act_tmul {p q : ℕ} {a : 𝒱₁} {b : 𝒱₂} (ha : a ∈ W₁.grading p)
    (hb : b ∈ W₂.grading q) (ha' : θ₁ a ∈ W₁.grading p) (hb' : θ₂ b ∈ W₂.grading q) {K : ℕ}
    (hK : p + q < K) (m : ℤ) (u : M₁) (v : M₂) (x : M₁') (y : M₂') :
    tenPairing B₁ B₂ (act (a ⊗ₜ[ℂ] b) m (u ⊗ₜ[ℂ] v)) (x ⊗ₜ[ℂ] y) =
      (-1 : ℂ) ^ (p + q) * ∑ r ∈ range K, ((r.factorial : ℂ)⁻¹) *
        tenPairing B₁ B₂ (u ⊗ₜ[ℂ] v) (act' ((tenL1 W₁ W₂ ^ r) (θ₁ a ⊗ₜ[ℂ] θ₂ b))
          (2 * (p + q : ℕ) - m - 2 - r) (x ⊗ₜ[ℂ] y)) := by
  -- the matrix elements of the two factors
  set X : ℕ → ℤ → ℂ := fun s j =>
    B₁ u (mode (A₁'.YM ((W₁.L 1 ^ s) (θ₁ a))) (2 * p + j - 1 - s) x) with hX
  set Y : ℕ → ℤ → ℂ := fun t j =>
    B₂ v (mode (A₂'.YM ((W₂.L 1 ^ t) (θ₂ b))) (2 * q - m - j - 2 - t) y) with hY
  set w : ℕ → ℂ := fun s => (s.factorial : ℂ)⁻¹ with hw
  obtain ⟨T₁, hT₁⟩ := A₁'.exists_bound_family (fun s => (W₁.L 1 ^ s) (θ₁ a)) K x
  obtain ⟨T₂, hT₂⟩ := A₂'.exists_bound_family (fun s => (W₂.L 1 ^ s) (θ₂ b)) K y
  obtain ⟨T₃, hT₃⟩ := A₁.truncation a u
  obtain ⟨T₄, hT₄⟩ := A₂.truncation b v
  set R : ℤ := |T₁| + |T₂| + |T₃| + |T₄| + |m| + 2 * p + 2 * q + K + 5 with hR
  set S : Finset ℤ := Finset.Icc (-R) R with hS
  have e₁ := neg_abs_le T₁
  have e₁' := le_abs_self T₁
  have e₂ := neg_abs_le T₂
  have e₂' := le_abs_self T₂
  have e₃ := neg_abs_le T₃
  have e₃' := le_abs_self T₃
  have e₄ := neg_abs_le T₄
  have e₄' := le_abs_self T₄
  have e₅ := neg_abs_le m
  have e₅' := le_abs_self m
  have hXY : ∀ s < K, ∀ t < K, ∀ j ∉ S, X s j * Y t j = 0 := by
    intro s hs t ht j hj
    rw [hS, Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rcases hj with hj | hj
    · have h0 : Y t j = 0 := by
        rw [hY]
        change B₂ v _ = 0
        rw [hT₂ t ht _ (by omega), map_zero]
      rw [h0, mul_zero]
    · have h0 : X s j = 0 := by
        rw [hX]
        change B₁ u _ = 0
        rw [hT₁ s hs _ (by omega), map_zero]
      rw [h0, zero_mul]
  -- the left side
  have hL : tenPairing B₁ B₂ (act (a ⊗ₜ[ℂ] b) m (u ⊗ₜ[ℂ] v)) (x ⊗ₜ[ℂ] y) =
      (-1 : ℂ) ^ (p + q) * ∑ s ∈ range K, ∑ t ∈ range K, w s * w t * ∑ j ∈ S, X s j * Y t j := by
    rw [hA.pairing_left, finsum_eq_sum_of_support_subset (s := S), pow_add,
      ← sum_mul_sum_index S K _ _ w X Y]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [h₁.eq_sum ha ha' (by omega : p < K), h₂.eq_sum hb hb' (by omega : q < K), smul_eq_mul,
        smul_eq_mul]
      congr 2
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [smul_eq_mul, hX]
        change _ = w s * B₁ u (mode (A₁'.YM ((W₁.L 1 ^ s) (θ₁ a))) (2 * p + j - 1 - s) x)
        rw [show 2 * (p : ℤ) - (-j - 1) - 2 - s = 2 * p + j - 1 - s by ring]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [smul_eq_mul, hY]
        change _ = w t * B₂ v (mode (A₂'.YM ((W₂.L 1 ^ t) (θ₂ b))) (2 * q - m - j - 2 - t) y)
        rw [show 2 * (q : ℤ) - (m + j) - 2 - t = 2 * q - m - j - 2 - t by ring]
    · intro j hj
      by_contra h0
      rw [Finset.mem_coe, hS, Finset.mem_Icc, not_and_or, not_le, not_le] at h0
      refine hj ?_
      rcases h0 with h0 | h0
      · change B₁ (mode (A₁.YM a) (-j - 1) u) x * _ = 0
        rw [hT₃ _ (by omega), map_zero, LinearMap.zero_apply, zero_mul]
      · change _ * B₂ (mode (A₂.YM b) (m + j) v) y = 0
        rw [hT₄ _ (by omega), map_zero, LinearMap.zero_apply, mul_zero]
  -- the right side
  have hRt : ∀ r ∈ range K, ((r.factorial : ℂ)⁻¹) *
      tenPairing B₁ B₂ (u ⊗ₜ[ℂ] v) (act' ((tenL1 W₁ W₂ ^ r) (θ₁ a ⊗ₜ[ℂ] θ₂ b))
        (2 * (p + q : ℕ) - m - 2 - r) (x ⊗ₜ[ℂ] y)) =
      ∑ i ∈ range (r + 1), w i * w (r - i) * ∑ j ∈ S, X i j * Y (r - i) j := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [← smul_eq_mul, ← map_smul, ← LinearMap.smul_apply, ← hA'.smul, tenL1_pow_tmul, hA'.sum,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hA'.smul, LinearMap.smul_apply, map_smul, smul_eq_mul, hA'.pairing_right]
    refine congrArg _ ?_
    rw [← finsum_comp_equiv (Equiv.subLeft ((i : ℤ) - 2 * p)), ← finsum_eq_sum_of_support_subset
      (fun j => X i j * Y (r - i) j) (s := S)]
    · refine finsum_congr fun j => ?_
      rw [hX, hY, Equiv.subLeft_apply]
      change _ = B₁ u (mode (A₁'.YM ((W₁.L 1 ^ i) (θ₁ a))) (2 * p + j - 1 - i) x) *
        B₂ v (mode (A₂'.YM ((W₂.L 1 ^ (r - i)) (θ₂ b))) (2 * q - m - j - 2 - (r - i : ℕ)) y)
      rw [show -((i : ℤ) - 2 * p - j) - 1 = 2 * p + j - 1 - i by ring,
        show 2 * ((p + q : ℕ) : ℤ) - m - 2 - r + ((i : ℤ) - 2 * p - j) =
          2 * q - m - j - 2 - (r - i : ℕ) by push_cast [Nat.cast_sub hi']; ring]
    · intro j hj
      by_contra h0
      exact hj (hXY i (by omega) (r - i) (by omega) j h0)
  rw [hL, Finset.sum_congr rfl hRt,
    sum_triangle_eq K (fun i l => w i * w l * ∑ j ∈ S, X i j * Y l j) fun i l hil => ?_]
  have h0 : ∀ j, X i j * Y l j = 0 := by
    intro j
    rcases le_or_gt i p with h3 | h3
    · have h4 : Y l j = 0 := by
        rw [hY]
        change B₂ v (mode (A₂'.YM ((W₂.L 1 ^ l) (θ₂ b))) _ y) = 0
        rw [W₂.L_one_pow_eq_zero hb' (by omega), map_zero, mode_zero, LinearMap.zero_apply,
          map_zero]
      rw [h4, mul_zero]
    · have h4 : X i j = 0 := by
        rw [hX]
        change B₁ u (mode (A₁'.YM ((W₁.L 1 ^ i) (θ₁ a))) _ x) = 0
        rw [W₁.L_one_pow_eq_zero ha' (by omega), map_zero, mode_zero, LinearMap.zero_apply,
          map_zero]
      rw [h4, zero_mul]
  rw [Finset.sum_eq_zero fun j _ => h0 j, mul_zero]

variable (W₁ W₂) in
/-- The states of weight `D` of the tensor product of two algebras. -/
def tenWeight (D : ℕ) : Submodule ℂ (𝒱₁ ⊗[ℂ] 𝒱₂) :=
  Submodule.span ℂ {c | ∃ p q : ℕ, p + q = D ∧ ∃ a ∈ W₁.grading p, ∃ b ∈ W₂.grading q,
    a ⊗ₜ[ℂ] b = c}

variable (hθ₁ : ∀ (d : ℤ), ∀ a ∈ W₁.grading d, θ₁ a ∈ W₁.grading d)
  (hθ₂ : ∀ (d : ℤ), ∀ b ∈ W₂.grading d, θ₂ b ∈ W₂.grading d)

include hA hA' h₁ h₂ hθ₁ hθ₂ in
/-- **The tensor product of two contravariant pairings is contravariant**: for a state `c` of weight
`D` of the tensor product of the two algebras,

  `B(c₍ₘ₎U, X) = (−1)^D ∑_r 1/r! B(U, (L₁^r θc)₍₂D₋ₘ₋₂₋ᵣ₎X)`. -/
theorem tenPairing_act {D : ℕ} {c : 𝒱₁ ⊗[ℂ] 𝒱₂} (hc : c ∈ tenWeight W₁ W₂ D) (m : ℤ)
    (U : M₁ ⊗[ℂ] M₂) (X : M₁' ⊗[ℂ] M₂') :
    tenPairing B₁ B₂ (act c m U) X = (-1 : ℂ) ^ D * ∑ r ∈ range (D + 1), ((r.factorial : ℂ)⁻¹) *
      tenPairing B₁ B₂ U (act' ((tenL1 W₁ W₂ ^ r) (TensorProduct.map θ₁ θ₂ c))
        (2 * (D : ℤ) - m - 2 - r) X) := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨p, q, rfl, a, ha, b, hb, rfl⟩ := hc
    induction U using TensorProduct.inductionOn with
    | tmul u v =>
      induction X using TensorProduct.inductionOn with
      | tmul x y =>
        exact tenPairing_act_tmul hA hA' h₁ h₂ ha hb (hθ₁ _ a ha) (hθ₂ _ b hb)
          (Nat.lt_succ_self _) m u v x y
      | add X Y hX hY => simp only [map_add, hX, hY, mul_add, Finset.sum_add_distrib]
    | add U V hU hV =>
      simp only [map_add, LinearMap.add_apply, hU, hV, mul_add, Finset.sum_add_distrib]
  | zero =>
    simp only [hA.zero, map_zero, hA'.zero, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]
  | add c c' _ _ hc hc' =>
    simp only [hA.add, map_add, hA'.add, LinearMap.add_apply, hc, hc', mul_add,
      Finset.sum_add_distrib]
  | smul z c _ hc =>
    simp only [hA.smul, map_smul, hA'.smul, LinearMap.smul_apply, hc, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

include hA hA' h₁ h₂ hθ₁ hθ₂ in
/-- **Annihilators of stable subspaces are stable.**  Let `C` be a space of states of the tensor
product that is stable under the twist and `L₁`, and let `T` be a subspace of the second module that
is stable under the modes of `C`.  Then the vectors of the first module that annihilate `T` are
stable under the modes of the homogeneous states in `C`. -/
theorem tenPairing_annihilator {C : Submodule ℂ (𝒱₁ ⊗[ℂ] 𝒱₂)}
    (hCθ : ∀ c ∈ C, TensorProduct.map θ₁ θ₂ c ∈ C) (hCL : ∀ c ∈ C, tenL1 W₁ W₂ c ∈ C)
    {T : Submodule ℂ (M₁' ⊗[ℂ] M₂')} (hT : ∀ c ∈ C, ∀ (m : ℤ), ∀ X ∈ T, act' c m X ∈ T) {D : ℕ}
    {c : 𝒱₁ ⊗[ℂ] 𝒱₂} (hcC : c ∈ C) (hc : c ∈ tenWeight W₁ W₂ D) (m : ℤ) {U : M₁ ⊗[ℂ] M₂}
    (hU : ∀ X ∈ T, tenPairing B₁ B₂ U X = 0) :
    ∀ X ∈ T, tenPairing B₁ B₂ (act c m U) X = 0 := fun X hX => by
  rw [tenPairing_act hA hA' h₁ h₂ hθ₁ hθ₂ hc, Finset.sum_eq_zero fun r _ => ?_, mul_zero]
  have h3 : ∀ r : ℕ, (tenL1 W₁ W₂ ^ r) (TensorProduct.map θ₁ θ₂ c) ∈ C := fun r => by
    induction r with
    | zero => exact hCθ c hcC
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hCL _ ih
  rw [hU _ (hT _ (h3 r) _ X hX), mul_zero]

end Main

end

end VOA
