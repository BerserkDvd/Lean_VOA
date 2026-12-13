/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.ProjectedTraceWords
import Mathlib.Data.List.Permutation

/-!
# Graded bases and projection to the horizontal singlets

At fixed grade the exceptional set of levels can be chosen simultaneously
for every ordering of the modes, even with different choices on each multiset.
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

/-- Choose one ordered list representing each multiset. -/
abbrev Ordering (n d : ℕ) :=
  ∀ p : TraceParts n d, {w : List (Fin (n + 1) × ℕ) // ↑w = p.val}

theorem orderings_finite (n d : ℕ) : Finite (Ordering n d) := by
  have h (p : TraceParts n d) : Finite {w : List (Fin (n + 1) × ℕ) // ↑w = p.val} := by
    apply Set.finite_coe_iff.mpr
    apply (List.finite_toSet p.val.toList.permutations).subset
    intro w hw
    exact List.mem_permutations.mpr (Multiset.coe_eq_coe.mp
      ((show (w : Multiset _) = p.val from hw).trans p.val.coe_toList.symm))
  unfold Ordering
  infer_instance

def defaultOrdering (n d : ℕ) : Ordering n d := fun p => ⟨p.val.toList, p.val.coe_toList⟩

variable {d : ℕ}

theorem ordered_degree (w : Ordering n d) (p : TraceParts n d) : degree (w p).val = d := by
  have h := p.property
  rw [← (w p).property, Multiset.map_coe, Multiset.sum_coe] at h
  exact h

private theorem grade_nat {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U : SuperVertexAlgebra M) (r : ℕ) (x : M) (h : x ∈ U.grading (↑(r : ℤ))) :
    x ∈ U.grading r := by rwa [Int.cast_natCast] at h

section
variable {k : TraceLevel n} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (C : TraceFactor n k V)

def toPiece (d : ℕ) :
    C.algebra.grading d →ₗ[ℂ] piece (ambient C.Z W) (C.A.tensor B) d where
  toFun x := ⟨x.val.val, grade_nat (ambient C.Z W) d _ x.property, x.val.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First vacuum projection on the internal grading. -/
def toSinglets (d : ℕ) : C.algebra.grading d →ₗ[ℂ] horizontal W B d :=
  (horizontalMap C.Z W C.A B C.real C.one C.nonzero d).comp (C.toPiece d)

theorem injective (hr : k.val ∉ resonances D W B d) : Function.Injective (C.toSinglets d) := by
  intro u v e
  have h := horizontalMap_injective D C.Z W C.A B C.real C.one C.nonzero C.stress
    (regular_shift k.property.1) d hr (a₁ := C.toPiece d u) (a₂ := C.toPiece d v) e
  have he := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext he)

/-- Every graded word is a vector in the coset's own grading. -/
def gradedWord (w : Ordering n d) (p : TraceParts n d) : C.algebra.grading d :=
  ⟨C.word (w p).val, Eq.mp (congrArg (fun j : ℕ =>
    C.word (w p).val ∈ C.algebra.grading j) (ordered_degree w p)) (C.word_grade (w p).val)⟩

/-- Basis and character together with surjectivity of the actual vacuum projection. -/
structure Complete (d : ℕ) : Prop where
  bijective : Function.Bijective (C.toSinglets d)
  count : Module.finrank ℂ (C.algebra.grading d) = Nat.card (TraceParts n d)
  basis : ∀ w : Ordering n d, ∃ b : Module.Basis (TraceParts n d) ℂ (C.algebra.grading d),
    ∀ p, (b p).val = C.word (w p).val

private theorem basis_bijection {M U : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup U] [Module ℂ U] (S : Submodule ℂ M) [FiniteDimensional ℂ S]
    [FiniteDimensional ℂ U] {α β : Type*} [Finite α] (w₀ : β)
    (g : β → α → S) (f : S →ₗ[ℂ] U) (inj : Function.Injective f)
    (cnt : Module.finrank ℂ U = Nat.card α) (hi : ∀ w, LinearIndependent ℂ (g w)) :
    Function.Bijective f ∧ Module.finrank ℂ S = Nat.card α ∧
      ∀ w, ∃ b : Module.Basis α ℂ S, ∀ i, (b i).val = (g w i).val := by
  let := Fintype.ofFinite α
  have e : Module.finrank ℂ S = Module.finrank ℂ U := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    rw [cnt, Nat.card_eq_fintype_card]
    exact (hi w₀).fintype_card_le_finrank
  have hc := e.trans cnt
  refine ⟨⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp inj⟩,
    hc, fun w => ?_⟩
  have hcard := (Nat.card_eq_fintype_card (α := α)).symm.trans hc.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ (hi w) hcard, fun p => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

theorem complete_of_injective (hinj : Function.Injective (C.toSinglets d))
    (hi : ∀ w : Ordering n d,
      LinearIndependent ℂ (fun p => C.projection (C.word (w p).val))) :
    C.Complete d := by
  let := C.algebra.finrank d
  let := horizontal_finite W B d
  have hind (w : Ordering n d) : LinearIndependent ℂ (C.gradedWord w) :=
    LinearIndependent.of_comp (v := C.gradedWord w)
      (C.projection.comp (C.algebra.grading d).subtype) (hi w)
  have h := basis_bijection (C.algebra.grading d) (defaultOrdering n d) C.gradedWord
    (C.toSinglets d) hinj (simple_singlet_count d) hind
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem complete_of_independent (hr : k.val ∉ resonances D W B d)
    (hi : ∀ w : Ordering n d,
      LinearIndependent ℂ (fun p => C.projection (C.word (w p).val))) :
    C.Complete d :=
  C.complete_of_injective (C.injective hr) hi

end

/-- One finite exceptional set works for all orderings in a fixed grade. -/
theorem incomplete_finite {L : Type*} (k : L → TraceLevel n) (hi : Function.Injective k)
    {V : L → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (C : ∀ p, TraceFactor n (k p) (V p)) (d : ℕ) : {p | ¬ (C p).Complete d}.Finite := by
  classical
  let := orderings_finite n d
  have h (w : Ordering n d) :
      {p | ¬ LinearIndependent ℂ
        (fun i => (C p).projection ((C p).word (w i).val))}.Finite :=
    dependent_finite k C hi (fun i => (w i).val)
      (fun i j e => Subtype.ext ((w i).property.symm.trans (e.trans (w j).property)))
  have hr := (resonances_finite D W B d).preimage
    (show Set.InjOn (fun p => (k p).val) _ from (Subtype.val_injective.comp hi).injOn)
  apply (hr.union (Set.finite_iUnion h)).subset
  intro p hp
  by_contra he
  exact hp ((C p).complete_of_independent (fun e => he (.inl e))
    fun w => Classical.byContradiction fun e => he (.inr (Set.mem_iUnion.mpr ⟨w,e⟩)))

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
