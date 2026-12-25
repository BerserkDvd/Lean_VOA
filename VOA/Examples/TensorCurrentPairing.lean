/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.GradedCount
import VOA.Examples.TypeACosetEnergy
import VOA.Modules.ContravariantTensor

/-!
# Diagonal currents and pairings of tensor products

Let currents of a Lie algebra `𝔤` act on two spaces `M₁`, `M₂` and on two spaces `M₁'`, `M₂'`, with
pairings `M_i × M_i' → ℂ` for which the currents are adjoint up to a twist `θ` of `𝔤`.  Then the
diagonal currents on `M₁ ⊗ M₂` and `M₁' ⊗ M₂'` are adjoint up to `θ` for the tensor product of the
pairings (`tenPairing_tensor_op`).

Let `W₁`, `W₂` be vertex operator algebras with currents of `𝔤`.  The coset of `W₁ ⊗ W₂` consists of
the vectors killed by the nonnegative modes of the diagonal currents
(`AffineGeneral.VacuumCurrents.invariants`).  It is stable under the twists of `W₁ ⊗ W₂`
(`map_twist_mem_invariants`) and under `L₁` (`tenL1_mem_invariants`), and it is spanned by
homogeneous vectors (`invariants_le_iSup`).  These are the conditions of
`tenPairing_annihilator`.

## Main declarations

* `VertexOperatorAlgebra.L_zero_current`, `VertexOperatorAlgebra.L_one_current` — the commutators
  of `L₀` and `L₁` with a primary current.
* **`tenPairing_tensor_op`**, `tenPairing_sumOp`.
* `AffineGeneral.VacuumCurrents.IsPrimary`, **`map_twist_mem_invariants`**, `sumOp_mem_invariants`,
  **`tenL1_mem_invariants`**, `iSup_tenWeight`, **`invariants_le_iSup`**.
* **`tenPairing_annihilator_invariants`**.
-/

namespace VOA

open Module (End)
open scoped TensorProduct

noncomputable section

/-! ## §1  General facts -/

/-- **The commutator of `L₁` with the modes of a primary state of weight one**:
`[L₁, g₍ₘ₎] = −m g₍ₘ₊₁₎`. -/
theorem VertexOperatorAlgebra.L_one_current {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (W : VertexOperatorAlgebra 𝒱) {g : 𝒱} (hg : g ∈ W.grading 1) (h1 : W.L 1 g = 0) (m : ℤ)
    (a : 𝒱) : W.L 1 (mode (W.Y g) m a) = mode (W.Y g) m (W.L 1 a) -
      (m : ℂ) • mode (W.Y g) (m + 1) a := by
  have hI : ∀ i : ℕ, 3 ≤ i → mode (W.Y W.conformalVector) i g = 0 := fun i hi => by
    have h := W.grading_mode _ W.conformal_mem g hg i
    rw [W.positivity _ (by omega), Submodule.mem_bot] at h
    exact h
  have h := (adjointWeakModule W).mode_comm W.conformalVector g hI 2 m a
  have e0 : mode (W.Y W.conformalVector) ((0 : ℕ) : ℤ) g = W.L (-1) g := rfl
  have e1 : mode (W.Y W.conformalVector) ((1 : ℕ) : ℤ) g = g :=
    (W.L_zero_grading g hg).trans (by rw [Int.cast_one, one_smul])
  have e2 : mode (W.Y W.conformalVector) ((2 : ℕ) : ℤ) g = 0 := h1
  have c1 : cbz 2 ((1 : ℕ) : ℤ) = 2 := by simp [cbz, gBinom]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, e0, e1, e2, map_zero,
    mode_zero, LinearMap.zero_apply, smul_zero, add_zero, Nat.cast_zero, cbz_zero, one_smul, c1,
    (adjointWeakModule W).mode_T, Nat.cast_one, sub_zero, show (2 : ℤ) + m - 1 = m + 1 by ring] at h
  have h2 : mode (W.Y W.conformalVector) 2 (mode (W.Y g) m a) -
      mode (W.Y g) m (mode (W.Y W.conformalVector) 2 a) =
        (-((2 + m : ℤ) : ℂ)) • mode (W.Y g) (m + 1) a + (2 : ℂ) • mode (W.Y g) (m + 1) a := h
  change mode (W.Y W.conformalVector) 2 (mode (W.Y g) m a) =
    mode (W.Y g) m (mode (W.Y W.conformalVector) 2 a) - _
  rw [sub_eq_iff_eq_add.mp h2]
  push_cast
  module

/-- The commutator of `L₀` with the modes of a state of weight one: `[L₀, g₍ₘ₎] = −m g₍ₘ₎`. -/
theorem VertexOperatorAlgebra.L_zero_current {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (W : VertexOperatorAlgebra 𝒱) {g : 𝒱} (hg : g ∈ W.grading 1) (m : ℤ) (a : 𝒱) :
    W.L 0 (mode (W.Y g) m a) = mode (W.Y g) m (W.L 0 a) - (m : ℂ) • mode (W.Y g) m a := by
  have h : W.L 0 (mode (W.Y g) m a) = mode (W.Y g) m (W.L 0 a) + mode (W.Y (W.L 0 g)) m a -
      ((m : ℂ) + 1) • mode (W.Y g) m a := (adjointWeakModule W).L0_mode g m a
  rw [h, W.L_zero_grading g hg, Int.cast_one, one_smul]
  module

/-- The pieces of the nonnegative weights span a vertex operator algebra. -/
theorem VertexOperatorAlgebra.iSup_grading_nat {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (W : VertexOperatorAlgebra 𝒱) : ⨆ d : ℕ, W.grading d = ⊤ := by
  rw [eq_top_iff, ← W.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun d => ?_
  rcases lt_or_ge d 0 with hd | hd
  · rw [W.positivity d hd]
    exact bot_le
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    exact le_iSup (fun d : ℕ => W.grading d) m

/-- The currents of a tensor product are adjoint up to the twist if those of the factors are. -/
theorem tenPairing_tensor_op {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    {M₁ M₂ M₁' M₂' : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup M₁'] [Module ℂ M₁'] [AddCommGroup M₂'] [Module ℂ M₂'] {k l : ℂ} {v₁ : M₁}
    {v₂ : M₂} {v₁' : M₁'} {v₂' : M₂'} {A : AffineGeneral.VacuumCurrents κ k v₁}
    {B : AffineGeneral.VacuumCurrents κ l v₂} {A' : AffineGeneral.VacuumCurrents κ k v₁'}
    {B' : AffineGeneral.VacuumCurrents κ l v₂'} {P₁ : M₁ →ₗ[ℂ] M₁' →ₗ[ℂ] ℂ}
    {P₂ : M₂ →ₗ[ℂ] M₂' →ₗ[ℂ] ℂ} {θ : 𝔤 → 𝔤}
    (h₁ : ∀ (m : ℤ) x u v, P₁ (A.op m x u) v = -P₁ u (A'.op (-m) (θ x) v))
    (h₂ : ∀ (m : ℤ) x u v, P₂ (B.op m x u) v = -P₂ u (B'.op (-m) (θ x) v)) (m : ℤ) (x : 𝔤)
    (U : M₁ ⊗[ℂ] M₂) (X : M₁' ⊗[ℂ] M₂') : tenPairing P₁ P₂ ((A.tensor B).op m x U) X =
      -tenPairing P₁ P₂ U ((A'.tensor B').op (-m) (θ x) X) := by
  induction U using TensorProduct.inductionOn with
  | tmul u v =>
    induction X using TensorProduct.inductionOn with
    | tmul a b =>
      rw [AffineGeneral.VacuumCurrents.tensor_tmul, AffineGeneral.VacuumCurrents.tensor_tmul,
        map_add, LinearMap.add_apply, map_add, tenPairing_tmul, tenPairing_tmul, tenPairing_tmul,
        tenPairing_tmul, h₁, h₂]
      ring
    | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY, neg_add]
  | add U V hU hV => rw [map_add, map_add, LinearMap.add_apply, hU, hV, map_add,
      LinearMap.add_apply, neg_add]

/-- Operators on the two factors with adjoints. -/
theorem tenPairing_sumOp {M₁ M₂ M₁' M₂' : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂]
    [Module ℂ M₂] [AddCommGroup M₁'] [Module ℂ M₁'] [AddCommGroup M₂'] [Module ℂ M₂']
    {P₁ : M₁ →ₗ[ℂ] M₁' →ₗ[ℂ] ℂ} {P₂ : M₂ →ₗ[ℂ] M₂' →ₗ[ℂ] ℂ} {S : End ℂ M₁} {S' : End ℂ M₁'}
    {T : End ℂ M₂} {T' : End ℂ M₂'} (hS : ∀ u v, P₁ (S u) v = P₁ u (S' v))
    (hT : ∀ u v, P₂ (T u) v = P₂ u (T' v)) (U : M₁ ⊗[ℂ] M₂) (X : M₁' ⊗[ℂ] M₂') :
    tenPairing P₁ P₂ (DSSln.sumOp S T U) X = tenPairing P₁ P₂ U (DSSln.sumOp S' T' X) := by
  induction U using TensorProduct.inductionOn with
  | tmul u v =>
    induction X using TensorProduct.inductionOn with
    | tmul a b =>
      rw [DSSln.sumOp_tmul, DSSln.sumOp_tmul, map_add, LinearMap.add_apply, map_add,
        tenPairing_tmul, tenPairing_tmul, tenPairing_tmul, tenPairing_tmul, hS, hT]
    | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY]
  | add U V hU hV => rw [map_add, map_add, LinearMap.add_apply, hU, hV, map_add,
      LinearMap.add_apply]

/-! ## §2  The invariants of the diagonal currents of a tensor product -/

section Invariants

open AffineGeneral AffineGeneral.VacuumCurrents

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {𝒱₁ 𝒱₂ : Type*}
  [AddCommGroup 𝒱₁] [Module ℂ 𝒱₁] [AddCommGroup 𝒱₂] [Module ℂ 𝒱₂] {W₁ : VertexOperatorAlgebra 𝒱₁}
  {W₂ : VertexOperatorAlgebra 𝒱₂} {k l : ℂ} (A : VacuumCurrents κ k W₁.vacuum)
  (B : VacuumCurrents κ l W₂.vacuum)

/-- **Currents given by primary states of weight one** of a vertex operator algebra. -/
structure AffineGeneral.VacuumCurrents.IsPrimary : Prop where
  real : ∀ (m : ℤ) x, mode (W₁.Y (A.op (-1) x W₁.vacuum)) m = A.op m x
  weight : ∀ x, A.op (-1) x W₁.vacuum ∈ W₁.grading 1
  primary : ∀ x, W₁.L 1 (A.op (-1) x W₁.vacuum) = 0

variable {A B}

theorem AffineGeneral.VacuumCurrents.IsPrimary.L_zero (hA : A.IsPrimary) (m : ℤ) (x : 𝔤) (a : 𝒱₁) :
    W₁.L 0 (A.op m x a) = A.op m x (W₁.L 0 a) - (m : ℂ) • A.op (m + (0 : ℕ)) x a := by
  have h := W₁.L_zero_current (hA.weight x) m a
  rw [hA.real] at h
  rw [Nat.cast_zero, add_zero, h]

theorem AffineGeneral.VacuumCurrents.IsPrimary.L_one (hA : A.IsPrimary) (m : ℤ) (x : 𝔤) (a : 𝒱₁) :
    W₁.L 1 (A.op m x a) = A.op m x (W₁.L 1 a) - (m : ℂ) • A.op (m + (1 : ℕ)) x a := by
  have h := W₁.L_one_current (hA.weight x) (hA.primary x) m a
  rwa [hA.real, hA.real] at h

/-- A twist of the two factors preserves the invariants of the diagonal currents. -/
theorem map_twist_mem_invariants {θ : 𝔤 → 𝔤} (hθ : ∀ x, θ (θ x) = x) {θ₁ : 𝒱₁ →ₗ[ℂ] 𝒱₁}
    {θ₂ : 𝒱₂ →ₗ[ℂ] 𝒱₂} (h₁ : ∀ (m : ℤ) x a, θ₁ (A.op m x a) = A.op m (θ x) (θ₁ a))
    (h₂ : ∀ (m : ℤ) x b, θ₂ (B.op m x b) = B.op m (θ x) (θ₂ b)) {c : 𝒱₁ ⊗[ℂ] 𝒱₂}
    (hc : c ∈ (A.tensor B).invariants) : TensorProduct.map θ₁ θ₂ c ∈ (A.tensor B).invariants := by
  have h : ∀ (m : ℤ) x (c : 𝒱₁ ⊗[ℂ] 𝒱₂), TensorProduct.map θ₁ θ₂ ((A.tensor B).op m x c) =
      (A.tensor B).op m (θ x) (TensorProduct.map θ₁ θ₂ c) := fun m x c => by
    induction c using TensorProduct.inductionOn with
    | tmul a b =>
      rw [tensor_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, tensor_tmul, h₁, h₂]
    | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]
  intro m hm x
  have h3 := h m (θ x) c
  rw [hc m hm, map_zero, hθ] at h3
  exact h3.symm

/-- **Operators with the commutators** `[T, x₍ₘ₎] = −m x₍ₘ₊ₛ₎`, `s ≥ 0`, on the two factors preserve
the invariants of the diagonal currents. -/
theorem sumOp_mem_invariants {T₁ : End ℂ 𝒱₁} {T₂ : End ℂ 𝒱₂} {s : ℕ}
    (h₁ : ∀ (m : ℤ) x a, T₁ (A.op m x a) = A.op m x (T₁ a) - (m : ℂ) • A.op (m + s) x a)
    (h₂ : ∀ (m : ℤ) x b, T₂ (B.op m x b) = B.op m x (T₂ b) - (m : ℂ) • B.op (m + s) x b)
    {c : 𝒱₁ ⊗[ℂ] 𝒱₂} (hc : c ∈ (A.tensor B).invariants) :
    DSSln.sumOp T₁ T₂ c ∈ (A.tensor B).invariants := by
  have h : ∀ (m : ℤ) x (c : 𝒱₁ ⊗[ℂ] 𝒱₂), DSSln.sumOp T₁ T₂ ((A.tensor B).op m x c) =
      (A.tensor B).op m x (DSSln.sumOp T₁ T₂ c) - (m : ℂ) • (A.tensor B).op (m + s) x c :=
      fun m x c => by
    induction c using TensorProduct.inductionOn with
    | tmul a b =>
      rw [tensor_tmul, map_add, DSSln.sumOp_tmul, DSSln.sumOp_tmul, DSSln.sumOp_tmul, map_add,
        tensor_tmul, tensor_tmul, tensor_tmul, h₁, h₂, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
      abel
    | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add, map_add, smul_add]; abel
  intro m hm x
  have h3 := h m x c
  rw [hc m hm, hc (m + s) (by omega), map_zero, smul_zero, sub_zero] at h3
  exact h3.symm

/-- **The operator `L₁` of the tensor product preserves the invariants** of the diagonal
currents. -/
theorem tenL1_mem_invariants (hA : A.IsPrimary) (hB : B.IsPrimary) {c : 𝒱₁ ⊗[ℂ] 𝒱₂}
    (hc : c ∈ (A.tensor B).invariants) : tenL1 W₁ W₂ c ∈ (A.tensor B).invariants :=
  sumOp_mem_invariants (T₁ := W₁.L 1) (T₂ := W₂.L 1) hA.L_one hB.L_one hc

variable (W₁ W₂) in
theorem iSup_tenWeight : ⨆ D, tenWeight W₁ W₂ D = ⊤ := by
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  have ha : a ∈ ⨆ d : ℕ, W₁.grading d := W₁.iSup_grading_nat ▸ Submodule.mem_top
  have hb : b ∈ ⨆ d : ℕ, W₂.grading d := W₂.iSup_grading_nat ▸ Submodule.mem_top
  rw [SetLike.mem_coe]
  induction ha using Submodule.iSup_induction' with
  | mem p a ha =>
    induction hb using Submodule.iSup_induction' with
    | mem q b hb =>
      exact Submodule.mem_iSup_of_mem (p + q)
        (Submodule.subset_span ⟨p, q, rfl, a, ha, b, hb, rfl⟩)
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
  | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hy

/-- **The invariants of the diagonal currents are spanned by homogeneous ones.** -/
theorem invariants_le_iSup (hA : A.IsPrimary) (hB : B.IsPrimary) :
    (A.tensor B).invariants ≤ ⨆ D, (A.tensor B).invariants ⊓ tenWeight W₁ W₂ D := by
  refine GradedCount.le_iSup_inf (iSup_tenWeight W₁ W₂) (E := DSSln.sumOp (W₁.L 0) (W₂.L 0))
    (c := fun D : ℕ => (D : ℂ)) Nat.cast_injective (fun D c hc => ?_)
      fun c hc => sumOp_mem_invariants hA.L_zero hB.L_zero hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨p, q, rfl, a, ha, b, hb, rfl⟩ := hc
    rw [DSSln.sumOp_tmul, W₁.L_zero_grading a ha, W₂.L_zero_grading b hb,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
    push_cast
    rfl
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul z x _ hx => rw [map_smul, hx, smul_comm]

/-- **Annihilators of subspaces stable under the coset.**  Let `T` be a subspace of `M₁' ⊗ M₂'` that
is stable under the modes of the invariants of the diagonal currents.  Then the vectors of `M₁ ⊗ M₂`
that annihilate `T`, for the tensor product of two contravariant pairings, are stable under these
modes. -/
theorem tenPairing_annihilator_invariants {M₁ M₂ M₁' M₂' : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₁'] [Module ℂ M₁'] [AddCommGroup M₂']
    [Module ℂ M₂'] {A₁ : WeakModule W₁ M₁} {A₂ : WeakModule W₂ M₂} {A₁' : WeakModule W₁ M₁'}
    {A₂' : WeakModule W₂ M₂'} {θ₁ : 𝒱₁ →ₗ[ℂ] 𝒱₁} {θ₂ : 𝒱₂ →ₗ[ℂ] 𝒱₂} {P₁ : M₁ →ₗ[ℂ] M₁' →ₗ[ℂ] ℂ}
    {P₂ : M₂ →ₗ[ℂ] M₂' →ₗ[ℂ] ℂ} {act : 𝒱₁ ⊗[ℂ] 𝒱₂ → ℤ → End ℂ (M₁ ⊗[ℂ] M₂)}
    {act' : 𝒱₁ ⊗[ℂ] 𝒱₂ → ℤ → End ℂ (M₁' ⊗[ℂ] M₂')} (hA : A.IsPrimary) (hB : B.IsPrimary)
    (hact : IsTensorAct A₁ A₂ act) (hact' : IsTensorAct A₁' A₂' act')
    (h₁ : Contravariant A₁ A₁' θ₁ P₁) (h₂ : Contravariant A₂ A₂' θ₂ P₂)
    (hθ₁ : ∀ (d : ℤ), ∀ a ∈ W₁.grading d, θ₁ a ∈ W₁.grading d)
    (hθ₂ : ∀ (d : ℤ), ∀ b ∈ W₂.grading d, θ₂ b ∈ W₂.grading d) {θ : 𝔤 → 𝔤}
    (hθ : ∀ x, θ (θ x) = x) (hA' : ∀ (m : ℤ) x a, θ₁ (A.op m x a) = A.op m (θ x) (θ₁ a))
    (hB' : ∀ (m : ℤ) x b, θ₂ (B.op m x b) = B.op m (θ x) (θ₂ b)) {T : Submodule ℂ (M₁' ⊗[ℂ] M₂')}
    (hT : ∀ c ∈ (A.tensor B).invariants, ∀ (m : ℤ), ∀ X ∈ T, act' c m X ∈ T) {c : 𝒱₁ ⊗[ℂ] 𝒱₂}
    (hc : c ∈ (A.tensor B).invariants) (m : ℤ) {U : M₁ ⊗[ℂ] M₂}
    (hU : ∀ X ∈ T, tenPairing P₁ P₂ U X = 0) :
    ∀ X ∈ T, tenPairing P₁ P₂ (act c m U) X = 0 := by
  have h3 := invariants_le_iSup hA hB hc
  clear hc
  intro X hX
  induction h3 using Submodule.iSup_induction' with
  | mem D c hc =>
    exact tenPairing_annihilator hact hact' h₁ h₂ hθ₁ hθ₂
      (fun c hc => map_twist_mem_invariants hθ hA' hB' hc)
      (fun c hc => tenL1_mem_invariants hA hB hc) hT hc.1 hc.2 m hU X hX
  | zero => rw [hact.zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  | add c d _ _ hc hd =>
    rw [hact.add, LinearMap.add_apply, map_add, LinearMap.add_apply, hc, hd, add_zero]

end Invariants

end

end VOA
