/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.DeterminingSet
import VOA.Core.MomentQuotient

/-!
# Reconstruction in families

The parameter type is arbitrary. A class of scalar functions and a set on
which restriction is injective give a criterion for equality of moments.
Only reconstruction at a particular point uses hypotheses on that fibre.
-/

namespace VOA.VacuumMoments

open QuotVOA

noncomputable section

variable {X ι : Type*}

/-- A marked complex VOA at each parameter value. A family can have singular
fibres, so simplicity and generation are imposed only at the comparison point. -/
structure Family (ι : Type*) (V : X → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] where
  alg : ∀ x, VertexOperatorAlgebra (V x)
  gen : ∀ x, ι → V x
  nonzero : ∀ x, (alg x).vacuum ≠ 0

namespace Family

variable {V U : X → Type*}
variable [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
variable [∀ x, AddCommGroup (U x)] [∀ x, Module ℂ (U x)]
variable (F : Family ι V) (G : Family ι U)

/-- Vacuum moments in the individual fibres. -/
def coeff (w : Word ι) (x : X) : ℂ :=
  moment (F.alg x) (F.gen x) (F.nonzero x) w

/-- Each word coefficient belongs to the specified class of scalar functions. -/
def HasMomentsIn (A : Set (X → ℂ)) : Prop := ∀ w, F.coeff w ∈ A

/-- A sufficient criterion using finite expansions on sections. The sections
need neither independence nor a fixed fibre dimension. -/
theorem moments_of_modes (A : Subalgebra ℂ (X → ℂ)) {β : Type*} (b : β → ∀ x, V x)
    (b₀ : β) (h₀ : ∀ x, b b₀ x = (F.alg x).vacuum)
    (hbra : ∀ j, (fun x => bra (F.alg x) (F.nonzero x) (b j x)) ∈ A)
    (hmode : ∀ i n j, ∃ (s : Finset β) (a : β → X → ℂ), (∀ k ∈ s, a k ∈ A) ∧
      ∀ x, (F.alg x).smul (F.gen x i) n (b j x) = ∑ k ∈ s, a k x • b k x) :
    F.HasMomentsIn A := by
  have aux (w : Word ι) (j : β) :
      (fun x => bra (F.alg x) (F.nonzero x)
        (act (F.alg x) (F.gen x) w (b j x))) ∈ A := by
    induction w using List.reverseRecOn generalizing j with
    | nil => exact hbra j
    | append_singleton w l ih =>
      obtain ⟨i, n⟩ := l
      obtain ⟨s, a, ha, h⟩ := hmode i n j
      simp only [act_append, act_cons, act_nil, h, map_sum, map_smul, smul_eq_mul]
      let c : β → X → ℂ :=
        fun k x => bra (F.alg x) (F.nonzero x) (act (F.alg x) (F.gen x) w (b k x))
      have hm : ∑ k ∈ s, a k * c k ∈ A := A.sum_mem fun k hk => A.mul_mem (ha k hk) (ih k)
      convert hm using 1
      funext x
      rw [Finset.sum_apply]
      rfl
  intro w
  simpa only [h₀] using! aux w b₀

/-- Each word can use a different set of samples determining the coefficient class. -/
def AgreeOnSamples (A : Set (X → ℂ)) : Prop :=
  ∀ w, ∃ s : Set X, Determines A s ∧ Set.EqOn (F.coeff w) (G.coeff w) s

variable {F G} {A : Set (X → ℂ)}

theorem coeff_eq (hF : F.HasMomentsIn A) (hG : G.HasMomentsIn A)
    (h : F.AgreeOnSamples G A) (w : Word ι) : F.coeff w = G.coeff w := by
  obtain ⟨s, hs, he⟩ := h w
  exact hs _ (hF w) _ (hG w) he

/-- Transfer scalar agreement on determining sets to a unique isomorphism at a
simple cyclic fibre. The two sides can have different state spaces. -/
theorem reconstruct_at (hF : F.HasMomentsIn A) (hG : G.HasMomentsIn A)
    (h : F.AgreeOnSamples G A) (x : X)
    (hg : Cyclic (F.alg x) (F.gen x)) (hf : Cyclic (G.alg x) (G.gen x))
    (hs : (F.alg x).IsSimple) (ht : (G.alg x).IsSimple) :
    ∃! e : V x ≃ₗ[ℂ] U x, IsVOAHom (F.alg x) (G.alg x) e.toLinearMap ∧
      ∀ i, e (F.gen x i) = G.gen x i :=
  reconstruct hg hf hs ht (fun w => congrFun (coeff_eq hF hG h w) x)

/-- The conformal version, with the same mark for the stress tensor in both fibres. -/
theorem reconstruct_conformal_at (hF : F.HasMomentsIn A) (hG : G.HasMomentsIn A)
    (h : F.AgreeOnSamples G A) (x : X)
    (hg : Cyclic (F.alg x) (F.gen x)) (hf : Cyclic (G.alg x) (G.gen x))
    (hs : (F.alg x).IsSimple) (ht : (G.alg x).IsSimple) (i : ι)
    (hω : F.gen x i = (F.alg x).conformalVector) (hω' : G.gen x i = (G.alg x).conformalVector) :
    ∃! e : V x ≃ₗ[ℂ] U x, IsVOAHom (F.alg x) (G.alg x) e.toLinearMap ∧
      (∀ j, e (F.gen x j) = G.gen x j) ∧ e (F.alg x).conformalVector = (G.alg x).conformalVector :=
  reconstruct_conformal hg hf hs ht (fun w => congrFun (coeff_eq hF hG h w) x) i hω hω'

/-- The same samples determine the simple quotients at points where the
quotient marks are cyclic. -/
theorem reconstruct_quotients_at (hF : F.HasMomentsIn A) (hG : G.HasMomentsIn A)
    (h : F.AgreeOnSamples G A) (x : X)
    (hg : Cyclic (maxQuotientVOA (F.alg x)) (quotientGen (F.alg x) (F.gen x)))
    (hf : Cyclic (maxQuotientVOA (G.alg x)) (quotientGen (G.alg x) (G.gen x))) :
    ∃! e : (V x ⧸ maxGradedIdeal (F.alg x)) ≃ₗ[ℂ] (U x ⧸ maxGradedIdeal (G.alg x)),
      IsVOAHom (maxQuotientVOA (F.alg x)) (maxQuotientVOA (G.alg x)) e.toLinearMap ∧
      ∀ i, e (quotientGen (F.alg x) (F.gen x) i) = quotientGen (G.alg x) (G.gen x) i :=
  reconstruct_quotients (F.nonzero x) (G.nonzero x) hg hf
    (fun w => congrFun (coeff_eq hF hG h w) x)

end Family
end
end VOA.VacuumMoments
