/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.RegularSpecialization
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Kernels of families of linear maps under specialization

Let `f l` be linear maps on a finite-dimensional space whose matrix elements are rational functions
of a parameter `t l`, regular at zero, with the values given by a map `f₀` (`Specializes`).  The
dimension of the kernel of `f l` is at most that of `f₀`, for all but finitely many `l`
(`Specializes.finite_finrank_ker_lt`); in particular, if `f₀` is injective, then `f l` is injective
for all but finitely many `l` (`Specializes.finite_not_injective`).
-/

namespace VOA.Specializes

variable {L K : Type*} [Field K] {t : L → K} {E F : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- **The dimension of the kernel does not grow**, outside a finite set of the parameter. -/
theorem finite_finrank_ker_lt [FiniteDimensional K E] (ht : Function.Injective t)
    (f : L → E →ₗ[K] F) (f₀ : E →ₗ[K] F)
    (h : ∀ (x : E) (φ : F →ₗ[K] K), Specializes t (fun l => φ (f l x)) (φ (f₀ x))) :
    {l | Module.finrank K (LinearMap.ker f₀) < Module.finrank K (LinearMap.ker (f l))}.Finite := by
  have hrn : ∀ g : E →ₗ[K] F, Module.finrank K (LinearMap.range g) +
      Module.finrank K (LinearMap.ker g) = Module.finrank K E :=
    fun g => g.finrank_range_add_finrank_ker
  have b : Module.Basis (Fin (Module.finrank K (LinearMap.range f₀))) K (LinearMap.range f₀) :=
    Module.finBasis K _
  have hex : ∀ i, ∃ y, f₀ y = ((b i : LinearMap.range f₀) : F) := fun i =>
    LinearMap.mem_range.mp (b i).2
  choose c hc using hex
  have hv : LinearIndependent K fun i => ((b i : LinearMap.range f₀) : F) := by
    have h := b.linearIndependent.map' (LinearMap.range f₀).subtype (Submodule.ker_subtype _)
    exact h
  have hfin := Specializes.independent (t := t) (u := fun l i => f l (c i)) ht hv
    (fun i φ => by
      rw [← hc i]
      exact h _ φ)
  refine hfin.subset fun l hl hli => ?_
  have hli' : LinearIndependent K fun i =>
      (⟨f l (c i), LinearMap.mem_range_self _ _⟩ : LinearMap.range (f l)) :=
    LinearIndependent.of_comp (LinearMap.range (f l)).subtype hli
  have hcard := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := hrn f₀
  have h2 := hrn (f l)
  change Module.finrank K (LinearMap.ker f₀) < Module.finrank K (LinearMap.ker (f l)) at hl
  omega

/-- **Injectivity persists** outside a finite set of the parameter. -/
theorem finite_not_injective [FiniteDimensional K E] (ht : Function.Injective t)
    (f : L → E →ₗ[K] F) (f₀ : E →ₗ[K] F)
    (h : ∀ (x : E) (φ : F →ₗ[K] K), Specializes t (fun l => φ (f l x)) (φ (f₀ x)))
    (h0 : ∀ x, f₀ x = 0 → x = 0) : {l | ∃ x, f l x = 0 ∧ x ≠ 0}.Finite := by
  refine (finite_finrank_ker_lt ht f f₀ h).subset ?_
  rintro l ⟨x, hx, hne⟩
  have h1 : LinearMap.ker f₀ = ⊥ := LinearMap.ker_eq_bot'.mpr h0
  change Module.finrank K (LinearMap.ker f₀) < Module.finrank K (LinearMap.ker (f l))
  rw [h1, finrank_bot, Module.finrank_pos_iff]
  exact ⟨⟨x, hx⟩, 0, fun h2 => hne (congrArg Subtype.val h2)⟩

end VOA.Specializes
