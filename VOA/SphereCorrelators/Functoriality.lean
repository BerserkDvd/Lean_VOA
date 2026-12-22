/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.ModeExpansion

/-!
# Correlation functions and homomorphisms

A homomorphism of vertex superalgebras that intertwines the vacuum functionals preserves all
correlation functions.  The argument needs only a relation between the states of the two algebras
that is compatible with the vacuum and with all products, and this more general form also applies to
subquotients, such as the cohomology of a differential.

## Main declarations

* `sphereCorr_eq_of_rel` — **related insertions have the same correlation functions.**
* `sphereCorr_map` — the case of a homomorphism.
* `VacuumFunctional.pullback`, `MobiusVacuumFunctional.pullback` — a vacuum functional restricts to
  a subalgebra, and more generally along a homomorphism.
-/

namespace VOA.SphereCorrelators

universe u v

variable {𝒱₁ : Type u} [AddCommGroup 𝒱₁] [Module ℂ 𝒱₁] {V₁ : SuperNearVOA 𝒱₁}
variable {𝒱₂ : Type v} [AddCommGroup 𝒱₂] [Module ℂ 𝒱₂] {V₂ : SuperNearVOA 𝒱₂} {n : ℕ}

/-- **Related insertions have the same correlation functions.**  Here `r` is a relation between the
states of two vertex superalgebras that contains the pair of the two vacua, is compatible with all
products, and relates only states with the same expectation value. -/
theorem sphereCorr_eq_of_rel (ω₁ : VacuumFunctional V₁) (ω₂ : VacuumFunctional V₂)
    {r : 𝒱₁ → 𝒱₂ → Prop} (hvac : r V₁.vacuum V₂.vacuum)
    (hsmul : ∀ {u u' x x'}, r u u' → r x x' → ∀ k : ℤ, r (V₁.smul u k x) (V₂.smul u' k x'))
    (hω : ∀ {x x'}, r x x' → ω₁ x = ω₂ x') {v : Fin n → 𝒱₁} {v' : Fin n → 𝒱₂}
    (h : ∀ i, r (v i) (v' i)) : sphereCorr ω₁ n v = sphereCorr ω₂ n v' := by
  refine sphereCorr_eq_iff.mpr fun k => hω ?_
  induction n with
  | zero => exact hvac
  | succ n ih => exact hsmul (h 0) (ih (fun i => h i.succ) (Fin.tail k)) (k 0)

/-- **A homomorphism that intertwines the vacuum functionals preserves correlation functions.** -/
theorem sphereCorr_map (ω₁ : VacuumFunctional V₁) (ω₂ : VacuumFunctional V₂) (f : 𝒱₁ → 𝒱₂)
    (hvac : f V₁.vacuum = V₂.vacuum)
    (hsmul : ∀ u k x, f (V₁.smul u k x) = V₂.smul (f u) k (f x)) (hω : ∀ x, ω₂ (f x) = ω₁ x)
    (v : Fin n → 𝒱₁) : sphereCorr ω₂ n (f ∘ v) = sphereCorr ω₁ n v :=
  (sphereCorr_eq_of_rel ω₁ ω₂ (r := fun x y => f x = y) hvac
    (fun {u u' x x'} hu hx k => by rw [hsmul, hu, hx]) (fun {x x'} hx => by rw [← hω, hx])
    fun _ => rfl).symm

/-- The restriction of a vacuum functional along a parity-preserving homomorphism. -/
def VacuumFunctional.pullback (ω : VacuumFunctional V₂) (f : 𝒱₁ →ₗ[ℂ] 𝒱₂)
    (hvac : f V₁.vacuum = V₂.vacuum) (hpar : ∀ p, ∀ x ∈ V₁.parity p, f x ∈ V₂.parity p)
    (hsmul : ∀ u k x, f (V₁.smul u k x) = V₂.smul (f u) k (f x)) : VacuumFunctional V₁ where
  toLinearMap := ω.toLinearMap ∘ₗ f
  map_vacuum := (congrArg ω hvac).trans ω.map_vacuum
  map_odd u hu := ω.apply_odd (hpar 1 u hu)
  map_smul_neg u hu k hk x := (congrArg ω (hsmul u k x)).trans (ω.apply_smul_neg hu hk (f x))

@[simp] theorem VacuumFunctional.pullback_apply (ω : VacuumFunctional V₂) (f : 𝒱₁ →ₗ[ℂ] 𝒱₂)
    (hvac : f V₁.vacuum = V₂.vacuum) (hpar : ∀ p, ∀ x ∈ V₁.parity p, f x ∈ V₂.parity p)
    (hsmul : ∀ u k x, f (V₁.smul u k x) = V₂.smul (f u) k (f x)) (x : 𝒱₁) :
    ω.pullback f hvac hpar hsmul x = ω (f x) := rfl

/-- The restriction of a Möbius-invariant vacuum functional along a homomorphism that also preserves
the conformal vector. -/
def MobiusVacuumFunctional.pullback (ω : MobiusVacuumFunctional V₂) (f : 𝒱₁ →ₗ[ℂ] 𝒱₂)
    (hvac : f V₁.vacuum = V₂.vacuum) (hconf : f V₁.conformalVector = V₂.conformalVector)
    (hpar : ∀ p, ∀ x ∈ V₁.parity p, f x ∈ V₂.parity p)
    (hsmul : ∀ u k x, f (V₁.smul u k x) = V₂.smul (f u) k (f x)) : MobiusVacuumFunctional V₁ where
  __ := ω.toVacuumFunctional.pullback f hvac hpar hsmul
  map_L1 x := by
    refine Eq.trans (congrArg ω.toVacuumFunctional ?_) (ω.map_L1 (f x))
    exact (hsmul V₁.conformalVector 2 x).trans (by rw [hconf]; rfl)

end VOA.SphereCorrelators
