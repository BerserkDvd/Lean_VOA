/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.KoszulSlotsTensor

/-!
# Koszul pairs shifted by scalars

Let a space have a basis of vectors `∏_λ u_λ^{k_λ} b_λ^{ε_λ} · s_j`, products over ordered slots as
in `Core.KoszulSlots`.  For scalars `x_λ` the vectors `∏_λ (u_λ + x_λ)^{k_λ} b_λ^{ε_λ} · s_j` are a
basis as well (`shift_linearIndependent`, `shift_span_eq_top`).  This is `Core.KoszulSlotsTensor`
for a second space of dimension one.

It is used for the differentials of a Drinfeld–Sokolov complex with different characters: the image
of a ghost `b` changes by a multiple of the vacuum.

## Main declarations

* `KoszulSlots.sprod_intertwine`, `pairOp_intertwine`.
* **`KoszulSlots.shift_linearIndependent`, `shift_span_eq_top`.**
-/

namespace VOA.KoszulSlots

open Module (End)
open scoped TensorProduct

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
variable {Λ : Type*} [LinearOrder Λ]

/-- A map that intertwines the operators of the slots intertwines their products. -/
theorem sprod_intertwine {T : Type*} [AddZeroClass T] {e : M₁ →ₗ[ℂ] M₂} {G₁ : Λ → T → End ℂ M₁}
    {G₂ : Λ → T → End ℂ M₂} (h : ∀ l t y, e (G₁ l t y) = G₂ l t (e y)) (κ : Λ →₀ T) (y : M₁) :
    e (sprod G₁ κ y) = sprod G₂ κ (e y) := by
  rw [sprod, sprod]
  induction κ.support.sort (· ≤ ·) with
  | nil => rfl
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, h, ih]

theorem pow_intertwine {e : M₁ →ₗ[ℂ] M₂} {A₁ : End ℂ M₁} {A₂ : End ℂ M₂}
    (h : ∀ y, e (A₁ y) = A₂ (e y)) (k : ℕ) (y : M₁) : e ((A₁ ^ k) y) = (A₂ ^ k) (e y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

omit [LinearOrder Λ] in
theorem pairOp_intertwine {e : M₁ →ₗ[ℂ] M₂} {u₁ b₁ : Λ → End ℂ M₁} {u₂ b₂ : Λ → End ℂ M₂}
    (hu : ∀ l y, e (u₁ l y) = u₂ l (e y)) (hb : ∀ l y, e (b₁ l y) = b₂ l (e y)) (l : Λ)
    (t : ℕ × Fin 2) (y : M₁) : e (pairOp u₁ b₁ l t y) = pairOp u₂ b₂ l t (e y) := by
  rw [pairOp, pairOp, Module.End.mul_apply, Module.End.mul_apply, pow_intertwine (hu l),
    pow_intertwine (hb l)]

variable (u b : Λ → End ℂ M₁) (x : Λ → ℂ) {J : Type*}

/-- The family of the shifted operators, through the tensor product with a space of dimension
one. -/
theorem rid_vec (s : J → M₁) (p : (Λ →₀ ℕ × Fin 2) × (J × Unit)) :
    TensorProduct.rid ℂ M₁ (vec (pairOp (uTen u fun l => x l • (1 : End ℂ ℂ)) (bTen ℂ b))
        (fun q : J × Unit => s q.1 ⊗ₜ[ℂ] Module.Basis.singleton Unit ℂ q.2) p) =
      vec (pairOp (fun l => u l + x l • 1) b) s (p.1, p.2.1) := by
  have h1 : ∀ l (y : M₁ ⊗[ℂ] ℂ), (TensorProduct.rid ℂ M₁).toLinearMap
      (uTen u (fun l => x l • (1 : End ℂ ℂ)) l y) =
        (u l + x l • 1) ((TensorProduct.rid ℂ M₁).toLinearMap y) := by
    intro l y
    induction y with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul m r =>
      rw [uTen_tmul]
      simp only [LinearEquiv.coe_coe, map_add, TensorProduct.rid_tmul, LinearMap.smul_apply,
        Module.End.one_apply, LinearMap.add_apply, map_smul, smul_eq_mul]
      rw [mul_smul, smul_add, smul_comm (x l) r]
  have h2 : ∀ l (y : M₁ ⊗[ℂ] ℂ), (TensorProduct.rid ℂ M₁).toLinearMap (bTen ℂ b l y) =
      b l ((TensorProduct.rid ℂ M₁).toLinearMap y) := by
    intro l y
    induction y with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul m r =>
      rw [bTen, LinearMap.rTensor_tmul]
      simp only [LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul]
  have h3 := sprod_intertwine (e := (TensorProduct.rid ℂ M₁).toLinearMap)
    (pairOp_intertwine h1 h2) p.1
    (s p.2.1 ⊗ₜ[ℂ] Module.Basis.singleton Unit ℂ p.2.2)
  refine h3.trans ?_
  rw [vec, LinearEquiv.coe_coe, TensorProduct.rid_tmul, Module.Basis.singleton_apply, one_smul]

/-- **The monomials in the shifted operators are linearly independent**, when the monomials in the
original ones are a basis. -/
theorem shift_linearIndependent (s : J → M₁)
    (bA : Module.Basis ((Λ →₀ ℕ × Fin 2) × J) ℂ M₁) (hbA : ∀ p, bA p = vec (pairOp u b) s p) :
    LinearIndependent ℂ (vec (pairOp (fun l => u l + x l • 1) b) s) := by
  have h := (ten_linearIndependent u b (fun l => x l • (1 : End ℂ ℂ)) s bA hbA
    (Module.Basis.singleton Unit ℂ)).map' (TensorProduct.rid ℂ M₁).toLinearMap (LinearEquiv.ker _)
  have h2 := h.comp (fun p : (Λ →₀ ℕ × Fin 2) × J => (p.1, (p.2, ()))) fun p q h => by
    simp only [Prod.mk.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  refine (linearIndependent_equiv' (Equiv.refl _) (funext fun p => ?_)).mp h2
  exact (rid_vec u b x s (p.1, (p.2, ()))).symm

/-- **The monomials in the shifted operators span.** -/
theorem shift_span_eq_top (s : J → M₁)
    (bA : Module.Basis ((Λ →₀ ℕ × Fin 2) × J) ℂ M₁) (hbA : ∀ p, bA p = vec (pairOp u b) s p) :
    Submodule.span ℂ (Set.range (vec (pairOp (fun l => u l + x l • 1) b) s)) = ⊤ := by
  have h := ten_span_eq_top u b (fun l => x l • (1 : End ℂ ℂ)) s bA hbA
    (Module.Basis.singleton Unit ℂ)
  rw [eq_top_iff]
  intro m _
  have hm : (TensorProduct.rid ℂ M₁).symm m ∈ Submodule.span ℂ (Set.range
      (vec (pairOp (uTen u fun l => x l • (1 : End ℂ ℂ)) (bTen ℂ b))
        (fun q : J × Unit => s q.1 ⊗ₜ[ℂ] Module.Basis.singleton Unit ℂ q.2))) := by
    rw [h]
    exact Submodule.mem_top
  have h1 := Submodule.mem_map_of_mem (f := (TensorProduct.rid ℂ M₁).toLinearMap) hm
  rw [Submodule.map_span, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact ⟨(p.1, p.2.1), (rid_vec u b x s p).symm⟩

end VOA.KoszulSlots
