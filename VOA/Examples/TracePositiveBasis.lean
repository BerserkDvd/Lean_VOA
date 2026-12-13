/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceNonresonance
import VOA.Examples.MatrixCoinvariants

/-!
# Free generation of universal diagonal type A cosets

When the diagonal shifted level has positive real part, coinvariants
supply the upper bound in every grade. The universal first factor
attains it even if its vacuum projection has a kernel.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents OscillatorTowers DiagonalProjection VacuumMoments
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)

namespace TraceFactor
variable {k : TraceLevel n} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (C : TraceFactor n k V)
local notation "N" => (Fintype.card I : ℂ)

theorem energy_control (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re) :
    CurrentEnergy (ambient C.Z W) (C.A.tensor B)
      (sugawaraEnergy (ambient C.Z W) (C.A.tensor B)) :=
  diagonal_energy C.Z W C.A B C.real (simple_realized D 1 (levelOne_shift I))
    C.one (simple_weightOne D 1 (levelOne_shift I)) (integral_of_generated C.A hg)
    (integral_of_generated B (simple_generated 1 (levelOne_shift I))) hp
    (cosetOmega_mem D C.Z W C.A B card_ne (regular_shift k.property.1) (levelOne_shift I)
      k.property.2 C.stress (simple_sugawara D 1 (levelOne_shift I)))

private theorem upper_aux {M P R : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
    [FiniteDimensional ℂ P] (f : M →ₗ[ℂ] P) (hf : Function.Injective f)
    (h : Module.finrank ℂ P ≤ Module.finrank ℂ R)
    {r : ℕ} (hc : Module.finrank ℂ R = r) : Module.finrank ℂ M ≤ r :=
  (LinearMap.finrank_le_finrank_of_injective hf).trans (h.trans_eq hc)

theorem toPiece_injective (d : ℕ) : Function.Injective (C.toPiece d) := by
  intro u v e
  have h := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext h)

theorem upper_bound (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re) (d : ℕ) :
    Module.finrank ℂ (C.algebra.grading d) ≤ Nat.card (TraceParts n d) :=
  @upper_aux _ _ _ _ _ _ _ _ _ (piece_finite (ambient C.Z W) (C.A.tensor B) d) (C.toPiece d)
    (C.toPiece_injective d)
    (piece_upper_bound C.Z W C.A B (C.energy_control hg hp) hg
      (simple_realized D 1 (levelOne_shift I)) (simple_weightOne D 1 (levelOne_shift I))
      (integral_of_generated B (simple_generated 1 (levelOne_shift I))) d)
    (Nat.card (TraceParts n d)) (simple_singlet_count (n := n) d)

/-- The free character and arbitrary ordered bases, without a projection hypothesis. -/
structure Free : Prop where
  count : ∀ d : ℕ, Module.finrank ℂ (C.algebra.grading d) = Nat.card (TraceParts n d)
  basis : ∀ (d : ℕ) (w : Ordering n d),
    ∃ b : Module.Basis (TraceParts n d) ℂ (C.algebra.grading d),
      ∀ p, (b p).val = C.word (w p).val

private theorem make_basis {M α : Type*} [AddCommGroup M] [Module ℂ M] [Finite α]
    (S : Submodule ℂ M) [FiniteDimensional ℂ S] (v : α → S) (hi : LinearIndependent ℂ v)
    (hc : Module.finrank ℂ S = Nat.card α) :
    ∃ b : Module.Basis α ℂ S, ∀ p, (b p).val = (v p).val := by
  let := Fintype.ofFinite α
  have hcard := (Nat.card_eq_fintype_card (α := α)).symm.trans hc.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hi hcard, fun p => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem free_of_bounds (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    (hi : ∀ (d : ℕ) (w : Ordering n d), LinearIndependent ℂ (C.gradedWord w)) :
    C.Free := by
  have hc (d : ℕ) := le_antisymm (C.upper_bound hg hp d)
    (C.lower_bound_of_independent (defaultOrdering n d) (hi d _))
  exact ⟨hc,fun d w => @make_basis _ _ _ _ _ (C.algebra.grading d)
    (C.algebra.finrank d) (C.gradedWord w) (hi d w) (hc d)⟩

theorem Free.character (h : C.Free) (d : ℕ) :
    (Module.finrank ℂ (C.algebra.grading d) : ℤ) =
      PowerSeries.coeff d (∏ i : Fin (n + 1), tower (i.val + 1) : PowerSeries ℤ) :=
  (congrArg Nat.cast (h.count d)).trans
    (coeff_product (R := ℤ) (fun i : Fin (n + 1) => i.val+1) d).symm

theorem Free.total (h : C.Free) (w : ∀ d, Ordering n d) :
    ∃ b : Module.Basis (Σ d, TraceParts n d) ℂ (C.A.tensor B).invariants,
      ∀ d p, b ⟨d, p⟩ = C.word (w d p).val := by
  choose b hb using fun d => h.basis d (w d)
  have hi : DirectSum.IsInternal (fun d : ℕ => C.algebra.grading d) :=
    isInternal_comp_of_bot (f := fun d : ℕ => (d:ℤ)) Nat.cast_injective C.algebra.isInternal
      (fun i he => C.algebra.positivity i (by
        by_contra e
        exact he ⟨i.toNat, by omega⟩))
  refine ⟨hi.collectedBasis b, fun d p => ?_⟩
  exact (congrFun (hi.collectedBasis_coe b) ⟨d, p⟩).trans (hb d p)

private theorem strong_aux {M α : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (g : α → M) (w : (i : ℕ) → TraceParts n i → List (α × ℕ))
    (h : ∃ b : Module.Basis (Σ d, TraceParts n d) ℂ M, ∀ d p,
      b ⟨d, p⟩ = CreationWord.state Z.toPreVertexAlgebra.toSuper g (w d p)) :
    iterProdSpan Z (Set.range g) = ⊤ := by
  obtain ⟨b,hb⟩ := h
  apply eq_top_iff.mpr
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨d, p⟩,rfl⟩
  rw [hb]
  exact state_iterated Z g _

theorem Free.strong (h : C.Free) : iterProdSpan C.algebra (Set.range C.generator) = ⊤ :=
  strong_aux C.algebra C.generator (fun d p => (defaultOrdering n d p).val)
    (Free.total C h (defaultOrdering n))

/-- All grades at once, including every positive integral level. -/
theorem universal_free (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) :
    (universalFactor k).Free :=
  (universalFactor k).free_of_bounds (universal_generated k.val) hp
    (fun _ => universal_graded_independent k)

theorem universal_positive (r : ℕ) (z : ℂ) (hz : 0 < z.re) :
    (universalFactor (positiveLevel r z hz)).Free :=
  universal_free _ (by
    change 0 < (z + 1 + (Fintype.card (Fin (r + 2)) : ℂ)).re
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
    positivity)

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
