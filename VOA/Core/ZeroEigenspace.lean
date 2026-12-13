/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lifting the zero eigenspace

Two linear algebra tools for locally finite actions. A nonzero weight
operator for a commutator is nilpotent in finite dimension. A vector
killed modulo a stable kernel lifts to a vector killed upstairs when
the zero eigenvalue is semisimple on a finite stable piece containing it.
-/

namespace VOA.ZeroEigenspace

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

open Module (End)

theorem nilpotent_of_commutator [CharZero K] [FiniteDimensional K M]
    (H E : End K M) {t : K} (ht : t ≠ 0) (h : H * E - E * H = t • E) :
    IsNilpotent E := by
  let D : End K (End K M) := LinearMap.mulLeft K H - LinearMap.mulRight K H
  have hp (n : ℕ) : H * E ^ n - E ^ n * H = ((n : K) * t) • E ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul, add_smul]
      calc
        _ = (H * E ^ n - E ^ n * H) * E + E ^ n * (H * E - E * H) := by
          rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
          abel
        _ = _ := by rw [ih, h, smul_mul_assoc, mul_smul_comm]
  by_contra hn
  have hi : Function.Injective (fun n : ℕ => (n : K) * t) :=
    fun _ _ he => Nat.cast_injective (mul_right_cancel₀ ht he)
  apply (Set.infinite_range_of_injective hi)
  refine D.finite_hasEigenvalue.subset ?_
  rintro _ ⟨n, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (hp n), fun he => hn ⟨n, he⟩⟩

theorem eventually_zero [CharZero K] (H E : End K M) {t : K} (ht : t ≠ 0)
    (h : ∀ x, H (E x) - E (H x) = t • E x)
    (S : Submodule K M) [FiniteDimensional K S]
    (hH : ∀ x ∈ S, H x ∈ S) (hE : ∀ x ∈ S, E x ∈ S) :
    ∃ n : ℕ, ∀ x ∈ S, (E ^ n) x = 0 := by
  let F := E.restrict (p := S) (fun {_} hx => hE _ hx)
  let G := H.restrict (p := S) (fun {_} hx => hH _ hx)
  obtain ⟨n, hn⟩ := nilpotent_of_commutator G F ht (by
    ext x
    exact h x)
  have e (m : ℕ) (x : S) : ((F ^ m) x : M) = (E ^ m) (x : M) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  refine ⟨n, fun x hx => ?_⟩
  change (E ^ n) (↑(⟨x,hx⟩ : S)) = 0
  rw [← e, hn]
  rfl

private theorem range_sup_ker [FiniteDimensional K M] (D : End K M)
    (h : ∀ x, D (D x) = 0 → D x = 0) :
    LinearMap.range D ⊔ LinearMap.ker D = ⊤ := by
  have hi : LinearMap.range D ⊓ LinearMap.ker D = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩, hx⟩
    exact h x hx
  apply Submodule.eq_top_of_finrank_eq
  have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range D) (LinearMap.ker D)
  rwa [hi, finrank_bot, add_zero, D.finrank_range_add_finrank_ker] at e

/-- Correct a lift by an element of the kernel. Only the zero eigenspace
needs to be semisimple. No spectral assumptions are made on the target. -/
theorem lift (D : End K M) (Q : M →ₗ[K] N) (S : Submodule K M)
    [FiniteDimensional K S] (hS : ∀ x ∈ S, D x ∈ S)
    (hQ : ∀ x, Q x = 0 → Q (D x) = 0)
    (h : ∀ x ∈ S, D (D x) = 0 → D x = 0)
    {x : M} (hx : x ∈ S) (hxQ : Q (D x) = 0) :
    ∃ y ∈ S, D y = 0 ∧ Q y = Q x := by
  let T := S ⊓ LinearMap.ker Q
  have : FiniteDimensional K T := Submodule.finiteDimensional_of_le
    (show T ≤ S from inf_le_left)
  let F : End K T := D.restrict (fun {v} hv => ⟨hS v hv.1, hQ v hv.2⟩)
  have he : LinearMap.range F ⊔ LinearMap.ker F = ⊤ := by
    apply range_sup_ker
    exact fun v hv => Subtype.ext (h v v.property.1 (congrArg Subtype.val hv))
  let z : T := ⟨D x, hS x hx, hxQ⟩
  obtain ⟨_, ⟨w,rfl⟩, u, hu, hw⟩ := Submodule.mem_sup.mp
    (show z ∈ LinearMap.range F ⊔ LinearMap.ker F by rw [he]; trivial)
  have e : D (w : M) + (u : M) = D x := congrArg Subtype.val hw
  have hwQ : Q w = 0 := w.property.2
  have hy := S.sub_mem hx w.property.1
  refine ⟨x - w, hy, h _ hy ?_, by rw [map_sub, hwQ, sub_zero]⟩
  rw [map_sub, ← e, add_sub_cancel_left]
  exact congrArg Subtype.val (show F u = 0 from hu)

end VOA.ZeroEigenspace
