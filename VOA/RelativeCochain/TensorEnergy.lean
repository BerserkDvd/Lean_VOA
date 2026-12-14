/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.RelativeCochain.SpectralRetract
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Separating the oscillator energy in a relative complex

A coefficient argument on algebraic tensors. No basis of eigenvectors
is needed on the possibly nonsemisimple first factor.
-/

namespace VOA.RelativeCochain.Spectral
open TensorProduct Module
noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Semisimple at zero and no strictly negative integral eigenvalues. -/
structure Regular (J : End K V) : Prop where
  zero : ∀ x, J (J x) = 0 → J x = 0
  negative : ∀ m : ℕ, m ≠ 0 → ∀ x, J x + m • x = 0 → x = 0

/-- Homogeneous coefficient functionals of nonnegative weights separate points.
For a graded algebra use the duals of the projections onto its weight spaces. -/
def Oscillator (H : End K W) : Prop :=
  ∀ w, (∀ n : ℕ, ∀ f : W →ₗ[K] K, (∀ y, f (H y) = n • f y) → f w = 0) → w = 0

def total (J : End K V) (H : End K W) : End K (V ⊗[K] W) :=
  J.rTensor W + H.lTensor V

def right (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)

def left (g : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (g.rTensor W)

@[simp] theorem right_pure (f : W →ₗ[K] K) (x : V) (y : W) :
    right f (x ⊗ₜ[K] y) = f y • x := by simp [right]

@[simp] theorem left_pure (g : V →ₗ[K] K) (x : V) (y : W) :
    left g (x ⊗ₜ[K] y) = g x • y := by simp [left]

theorem pair (x : V ⊗[K] W) (g : V →ₗ[K] K) (f : W →ₗ[K] K) :
    f (left g x) = g (right f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp [mul_comm]
  | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]

/-- Algebraic separation, also in infinite dimension. -/
theorem left_zero {x : V ⊗[K] W} (h : ∀ g : V →ₗ[K] K, left g x = 0) : x = 0 := by
  let b := Free.chooseBasis K V
  let c := Free.chooseBasis K W
  apply (b.tensorProduct c).repr.injective
  rw [map_zero]
  ext ⟨i,j⟩
  have he : (b.tensorProduct c).repr x (i,j) = c.coord j (left (b.coord i) x) := by
    clear h
    induction x using TensorProduct.inductionOn with
    | tmul => simp [Basis.coord_apply, mul_comm]
    | add _ _ h k => simp only [map_add, Finsupp.add_apply, h, k]
  rw [he, h, map_zero]
  rfl

variable {H : End K W} {J : End K V}

theorem Oscillator.ext_zero (ho : Oscillator H) {x : V ⊗[K] W}
    (h : ∀ n : ℕ, ∀ f : W →ₗ[K] K, (∀ y, f (H y) = n • f y) → right f x = 0) :
    x = 0 := by
  apply left_zero
  intro g
  apply ho
  intro n f hf
  rw [pair, h n f hf, map_zero]

theorem left_action (x : V ⊗[K] W) (g : V →ₗ[K] K) (b : End K W) :
    left g (b.lTensor V x) = b (left g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h k => simp only [map_add, h, k]

theorem right_action (x : V ⊗[K] W) (f : W →ₗ[K] K) (J : End K V) :
    right f (J.rTensor W x) = J (right f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h k => simp only [map_add, h, k]

theorem right_total (x : V ⊗[K] W) (J : End K V) (n : ℕ)
    (f : W →ₗ[K] K) (hf : ∀ y, f (H y) = n • f y) :
    right f (total J H x) = J (right f x) + n • right f x := by
  rw [total, LinearMap.add_apply, map_add, right_action]
  congr 1
  induction x using TensorProduct.inductionOn with
  | tmul v w => simp [hf, mul_smul, Nat.cast_smul_eq_nsmul]
  | add _ _ h k => simp only [map_add, smul_add, h, k]

theorem split_zero (hj : Regular J) (ho : Oscillator H) {x : V ⊗[K] W}
    (hx : total J H x = 0) : J.rTensor W x = 0 ∧ H.lTensor V x = 0 := by
  have h : J.rTensor W x = 0 := by
    apply ho.ext_zero
    intro n f hf
    rw [right_action]
    have e := (right_total x J n f hf).symm
    rw [hx, map_zero] at e
    by_cases hn : n = 0
    · simpa [hn] using e
    · rw [hj.negative n hn _ e, map_zero]
  refine ⟨h, ?_⟩
  change J.rTensor W x + H.lTensor V x = 0 at hx
  rwa [h, zero_add] at hx

theorem Regular.total (hj : Regular J) (ho : Oscillator H) :
    Regular (Spectral.total J H) where
  zero x hx := by
    apply ho.ext_zero
    intro n f hf
    have e := (right_total (Spectral.total J H x) J n f hf).symm
    rw [hx, map_zero, right_total x J n f hf] at e
    rw [right_total x J n f hf]
    by_cases hn : n = 0
    · simp only [hn, zero_smul, add_zero] at e ⊢
      exact hj.zero _ e
    · exact hj.negative n hn _ e
  negative m hm x hx := by
    apply ho.ext_zero
    intro n f hf
    apply hj.negative (n + m) (by omega)
    rw [add_smul, ← add_assoc, ← right_total x J n f hf, ← map_nsmul, ← map_add, hx, map_zero]

/-- A vacuum line in the joint kernel suffices. In particular H alone
may have many zero modes. -/
theorem peel {ι : Type*} (hj : Regular J) (ho : Oscillator H)
    (b : ι → End K W) (u : W) (ε : W →ₗ[K] K)
    (clean : ∀ w, H w = 0 → (∀ a, b a w = 0) → w = ε w • u)
    {x : V ⊗[K] W} (hx : total J H x = 0) (hb : ∀ a, (b a).lTensor V x = 0) :
    J (right ε x) = 0 ∧ x = right ε x ⊗ₜ[K] u := by
  obtain ⟨h₁,h₂⟩ := split_zero hj ho hx
  constructor
  · rw [← right_action, h₁, map_zero]
  · apply sub_eq_zero.mp
    apply left_zero
    intro g
    rw [map_sub, left_pure, ← pair, sub_eq_zero]
    exact clean _ (by rw [← left_action, h₂, map_zero])
      (fun a => by rw [← left_action, hb, map_zero])

end
end VOA.RelativeCochain.Spectral
