/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.CreationModes

/-!
# The tensor product of a Weyl module with a module of the creation modes

Let `V^k(E)` be the Weyl module of a representation `E` of `𝔤`, and let `Y` be a space with an
action of the creation modes `x₍₋ₙ₋₁₎`, `n ≥ 0`, of the currents of `𝔤`, for example a smooth module
of any level.  The creation modes act on `V^k(E) ⊗ Y` by the diagonal action.

**Theorem** (`weylTensor_isCompl`).  The subspace `E ⊗ Y` of `V^k(E) ⊗ Y` is a complement of the sum
of the images of the creation modes.

So the coinvariants of the creation modes are `E ⊗ Y`.

The projection to `E ⊗ Y` along the images is constructed as a map `V^k(E) → Hom(Y, E ⊗ Y)`, with
the action `T ↦ −T ∘ x₍₋ₙ₋₁₎` of the creation modes on the target: a Weyl module is free over the
creation modes (`exists_weyl_creation_map`).

## Main declarations

* `CreationModule.dual`, `CreationModule.tensor`, `CreationModule.image`.
* `weyl_creation_induction`.
* `exists_weylTensor_projection`, **`weylTensor_isCompl`**.
-/

namespace VOA.AffineGeneral

open Module (End)
open VOA.AffineLie
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ}

namespace CreationModule

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The creation modes on the linear maps from a creation module: `T ↦ −T ∘ x₍₋ₙ₋₁₎`. -/
def dual (A : CreationModule 𝔤 Y) (Z : Type*) [AddCommGroup Z] [Module ℂ Z] :
    CreationModule 𝔤 (Y →ₗ[ℂ] Z) where
  op n :=
    { toFun := fun x => -LinearMap.lcomp ℂ Z (A.op n x)
      map_add' := fun x y => by
        ext T u
        simp only [map_add, LinearMap.neg_apply, LinearMap.lcomp_apply, LinearMap.add_apply]
        abel
      map_smul' := fun c x => by
        ext T u
        simp only [map_smul, LinearMap.neg_apply, LinearMap.lcomp_apply, LinearMap.smul_apply,
          RingHom.id_apply, smul_neg] }
  comm m n x y T := by
    ext u
    change -(-T (A.op n y (A.op m x u))) = -(-T (A.op m x (A.op n y u))) +
      -T (A.op (m + n + 1) ⁅x, y⁆ u)
    rw [A.comm m n x y u, map_add]
    abel

theorem dual_op (A : CreationModule 𝔤 Y) {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (n : ℕ) (x : 𝔤)
    (T : Y →ₗ[ℂ] Z) (y : Y) : (A.dual Z).op n x T y = -T (A.op n x y) := rfl

/-- **The diagonal action** of the creation modes on a tensor product. -/
def tensor (A : CreationModule 𝔤 X) (B : CreationModule 𝔤 Y) : CreationModule 𝔤 (X ⊗[ℂ] Y) where
  op n :=
    { toFun := fun x => (A.op n x).rTensor Y + (B.op n x).lTensor X
      map_add' := fun x y => by
        rw [map_add, map_add, LinearMap.rTensor_add, LinearMap.lTensor_add]
        abel
      map_smul' := fun c x => by
        rw [map_smul, map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, smul_add,
          RingHom.id_apply] }
  comm m n x y u := by
    induction u with
    | add u v hu hv => simp only [map_add, hu, hv]; abel
    | tmul a b =>
      change ((A.op m x).rTensor Y + (B.op m x).lTensor X) (A.op n y a ⊗ₜ b + a ⊗ₜ B.op n y b) =
        ((A.op n y).rTensor Y + (B.op n y).lTensor X) (A.op m x a ⊗ₜ b + a ⊗ₜ B.op m x b) +
          (A.op (m + n + 1) ⁅x, y⁆ a ⊗ₜ b + a ⊗ₜ B.op (m + n + 1) ⁅x, y⁆ b)
      simp only [LinearMap.add_apply, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      rw [A.comm m n x y a, B.comm m n x y b, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel

theorem tensor_op_tmul (A : CreationModule 𝔤 X) (B : CreationModule 𝔤 Y) (n : ℕ) (x : 𝔤) (a : X)
    (b : Y) : (A.tensor B).op n x (a ⊗ₜ[ℂ] b) = A.op n x a ⊗ₜ b + a ⊗ₜ B.op n x b := rfl

/-- **The sum of the images of the creation modes.** -/
def image (A : CreationModule 𝔤 X) : Submodule ℂ X :=
  ⨆ p : ℕ × 𝔤, LinearMap.range (A.op p.1 p.2)

theorem op_mem_image (A : CreationModule 𝔤 X) (n : ℕ) (x : 𝔤) (u : X) : A.op n x u ∈ A.image :=
  Submodule.mem_iSup_of_mem (n, x) ⟨u, rfl⟩

/-- A linear map that vanishes on the images of all the creation modes. -/
theorem image_le_ker (A : CreationModule 𝔤 X) {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {f : X →ₗ[ℂ] Z} (h : ∀ n x u, f (A.op n x u) = 0) : A.image ≤ LinearMap.ker f :=
  iSup_le fun p => by
    rintro _ ⟨u, rfl⟩
    exact h p.1 p.2 u

end CreationModule

section Weyl

variable (hκ : κ.IsInvariant) {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E}

/-- **Induction on the vectors of a Weyl module**: a subspace that contains the bottom and is stable
under the creation modes is everything. -/
theorem weyl_creation_induction {P : Submodule ℂ (WeylModule hκ k ρ)}
    (h0 : ∀ e, weylBottom hκ ρ e ∈ P)
    (h1 : ∀ (n : ℕ) (x : 𝔤), ∀ u ∈ P, (weylSmooth hκ ρ).op (-(n : ℤ) - 1) x u ∈ P) : P = ⊤ := by
  have h2 : ∀ (e : E) (v : vacuumSpace κ hκ k),
      createOn hκ (weylSmooth hκ (k := k) ρ) (weylBottom hκ ρ e) v ∈ P := fun e v => by
    have h3 : (⊤ : Submodule ℂ (vacuumSpace κ hκ k)) ≤
        P.comap (createOn hκ (weylSmooth hκ (k := k) ρ) (weylBottom hκ ρ e)) := by
      rw [← vacuum_creAll hκ]
      refine iSup_le fun n => Submodule.span_le.mpr ?_
      rintro _ ⟨L, -, rfl⟩
      induction L with
      | nil => exact (Submodule.mem_comap.mpr (by
          rw [CreationModule.creWord_nil, createOn_vacuum]
          exact h0 e))
      | cons a L ih =>
        refine Submodule.mem_comap.mpr ?_
        have h4 := createOn_op (weylSmooth hκ (k := k) ρ) (weylBottom hκ ρ e) a.2 a.1
          ((vacuumSmooth hκ k).creation.creWord L (vacuumVector κ hκ k))
        exact h4 ▸ h1 a.2 a.1 _ ih
    exact h3 Submodule.mem_top
  refine eq_top_iff.mpr fun u _ => ?_
  obtain ⟨t, rfl⟩ := (createOn_weyl_bijective k hκ ρ).2 u
  induction t with
  | add t t' h h' => rw [map_add]; exact Submodule.add_mem _ (h trivial) (h' trivial)
  | tmul e v => exact h2 e v

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (A : CreationModule 𝔤 Y)

/-- **The projection of the tensor product to** `E ⊗ Y`: it is the identity on `E ⊗ Y` and vanishes
on the images of the creation modes. -/
theorem exists_weylTensor_projection : ∃ θ : WeylModule hκ k ρ ⊗[ℂ] Y →ₗ[ℂ] E ⊗[ℂ] Y,
    (∀ t, θ ((weylBottom hκ ρ).rTensor Y t) = t) ∧
      ((weylSmooth hκ (k := k) ρ).creation.tensor A).image ≤ LinearMap.ker θ := by
  obtain ⟨φ, h1, h2⟩ := exists_weyl_creation_map (k := k) hκ (ρ := ρ) (A.dual (E ⊗[ℂ] Y))
    (TensorProduct.mk ℂ E Y)
  refine ⟨TensorProduct.lift φ, fun t => ?_, CreationModule.image_le_ker _ fun n x u => ?_⟩
  · induction t with
    | add t t' h h' => rw [map_add, map_add, h, h']
    | tmul e y =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lift.tmul, h1]
      rfl
  · induction u with
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | tmul u y =>
      rw [CreationModule.tensor_op_tmul, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      have h3 := LinearMap.congr_fun (h2 n x u) y
      rw [CreationModule.dual_op] at h3
      exact (congrArg (· + φ u (A.op n x y)) h3).trans (neg_add_cancel _)

/-- **The coinvariants of the creation modes on the tensor product** `V^k(E) ⊗ Y` are `E ⊗ Y`. -/
theorem weylTensor_isCompl : IsCompl (LinearMap.range ((weylBottom hκ (k := k) ρ).rTensor Y))
    ((weylSmooth hκ (k := k) ρ).creation.tensor A).image := by
  obtain ⟨θ, h1, h2⟩ := exists_weylTensor_projection (k := k) hκ (ρ := ρ) A
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro _ ⟨t, rfl⟩ ht
    have h3 := h1 t
    rw [LinearMap.mem_ker.mp (h2 ht)] at h3
    rw [← h3, map_zero]
  · set R := LinearMap.range ((weylBottom hκ (k := k) ρ).rTensor Y) ⊔
      ((weylSmooth hκ (k := k) ρ).creation.tensor A).image
    have h3 : (⨅ y : Y, R.comap ((TensorProduct.mk ℂ (WeylModule hκ k ρ) Y).flip y)) = ⊤ := by
      refine weyl_creation_induction hκ (fun e => ?_) fun n x u hu => ?_
      · refine Submodule.mem_iInf _ |>.mpr fun y => Submodule.mem_sup_left ⟨e ⊗ₜ y, rfl⟩
      · refine Submodule.mem_iInf _ |>.mpr fun y => ?_
        have h4 := (Submodule.mem_iInf _).mp hu (A.op n x y)
        have h5 : (weylSmooth hκ (k := k) ρ).op (-(n : ℤ) - 1) x u ⊗ₜ[ℂ] y + u ⊗ₜ A.op n x y ∈ R :=
          Submodule.mem_sup_right (CreationModule.op_mem_image
            ((weylSmooth hκ (k := k) ρ).creation.tensor A) n x (u ⊗ₜ y))
        exact (Submodule.add_mem_iff_left R h4).mp h5
    intro z _
    induction z with
    | add z z' h h' => exact Submodule.add_mem _ (h trivial) (h' trivial)
    | tmul u y =>
      have h4 : u ∈ ⨅ y : Y, R.comap ((TensorProduct.mk ℂ (WeylModule hκ k ρ) Y).flip y) := by
        rw [h3]
        exact Submodule.mem_top
      exact (Submodule.mem_iInf _).mp h4 y

end Weyl

end

end VOA.AffineGeneral
