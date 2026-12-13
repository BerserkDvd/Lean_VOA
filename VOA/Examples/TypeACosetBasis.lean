/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TypeACosetBounds

/-!
# Generic type A diagonal cosets with the simple level-one second factor

Outside a countable set of complex levels, the trace fields of spins
2 through N give ordered bases in every grade. At any fixed grade the
conclusion holds throughout a right half-plane. The first factor may
be universal or simple.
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

section
variable {k : TraceLevel n} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (C : TraceFactor n k V)

theorem Complete.character {d : ℕ} (h : C.Complete d) :
    (Module.finrank ℂ (C.algebra.grading d) : ℤ) =
      PowerSeries.coeff d (∏ i : Fin (n + 1), tower (i.val + 1) : PowerSeries ℤ) := by
  have e := coeff_product (R := ℤ) (fun i : Fin (n + 1) => i.val+1) d
  exact (congrArg Nat.cast h.count).trans e.symm

theorem Complete.ordered_basis {d : ℕ} (h : C.Complete d)
    (w : TraceParts n d → List (Fin (n + 1) × ℕ))
    (hw : ∀ p, (w p : Multiset (Fin (n + 1) × ℕ)) = p.val) :
    ∃ b : Module.Basis (TraceParts n d) ℂ (C.algebra.grading d), ∀ p,
      (b p).val = CreationWord.state C.algebra.toPreVertexAlgebra.toSuper C.generator (w p) :=
  h.basis (fun p => ⟨w p, hw p⟩)

/-- A basis for the entire VOA, with a free choice of ordering for each multiset. -/
theorem total_basis (h : ∀ d, C.Complete d) (w : ∀ d, Ordering n d) :
    ∃ b : Module.Basis (Σ d, TraceParts n d) ℂ (C.A.tensor B).invariants,
      ∀ d p, b ⟨d,p⟩ = C.word (w d p).val := by
  choose b hb using fun d => (h d).basis (w d)
  have hi : DirectSum.IsInternal (fun d : ℕ => C.algebra.grading d) :=
    isInternal_comp_of_bot (f := fun d : ℕ => (d:ℤ)) Nat.cast_injective C.algebra.isInternal
      (fun i he => C.algebra.positivity i (by
        by_contra e
        exact he ⟨i.toNat, by omega⟩))
  refine ⟨hi.collectedBasis b, fun d p => ?_⟩
  exact (congrFun (hi.collectedBasis_coe b) ⟨d,p⟩).trans (hb d p)

end

/-- Both first factors, at the same level. -/
def Both (k : TraceLevel n) (d : ℕ) : Prop :=
  (universalFactor k).Complete d ∧ (simpleFactor k).Complete d

theorem exceptions_finite (n d : ℕ) : {k : TraceLevel n | ¬ Both k d}.Finite := by
  have u := incomplete_finite (n := n) id Function.injective_id universalFactor d
  have s := incomplete_finite (n := n) id Function.injective_id simpleFactor d
  apply (u.union s).subset
  intro k hk
  exact not_and_or.mp hk

/-- The threshold may depend on the grade. -/
theorem large_level_basis (n d : ℕ) :
    ∃ R : ℝ, ∀ z : ℂ, R < z.re → ∃ k : TraceLevel n, k.val = z ∧ Both k d := by
  obtain ⟨r,hr⟩ := ((exceptions_finite n d).image (fun k => k.val.re)).bddAbove
  refine ⟨max 0 r, fun z hz => ?_⟩
  have pos : 0 < z.re := (le_max_left _ _).trans_lt hz
  have hd : z+1+(Fintype.card (Fin (n + 2)) : ℂ) ≠ 0 :=
    regular_shift (regular_of_re_pos (ι := Fin (n + 2)) (z+1) (by simp; linarith))
  let k : TraceLevel n := ⟨z, regular_of_re_pos z pos, hd⟩
  refine ⟨k, rfl, ?_⟩
  by_contra e
  exact hz.not_ge ((hr ⟨k,e,rfl⟩).trans (le_max_right _ _))

/-- The excluded set includes poles of the recursion and the critical diagonal level. -/
def exceptions (n : ℕ) : Set ℂ :=
  insert (-(Fintype.card (Fin (n + 2)) : ℂ)-1) {z | ¬ Regular (Fin (n + 2)) z} ∪
    ⋃ d : ℕ, Subtype.val '' {k : TraceLevel n | ¬ Both k d}

theorem exceptions_countable (n : ℕ) : (exceptions n).Countable :=
  ((regular_exceptions (ι := Fin (n + 2))).insert _).union
    (Set.countable_iUnion fun d => ((exceptions_finite n d).image _).countable)

/-- Simultaneous freeness and projection isomorphism in all degrees. -/
theorem generic_basis (n : ℕ) {z : ℂ} (hz : z ∉ exceptions n) :
    ∃ k : TraceLevel n, k.val = z ∧ ∀ d : ℕ, Both k d := by
  have hr : Regular (Fin (n + 2)) z := by
    by_contra e
    exact hz (.inl (.inr e))
  have hd : z+1+(Fintype.card (Fin (n + 2)) : ℂ) ≠ 0 := by
    intro h
    exact hz (.inl (.inl (eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h))))
  let k : TraceLevel n := ⟨z, hr, hd⟩
  refine ⟨k,rfl,fun d => ?_⟩
  by_contra e
  exact hz (.inr (Set.mem_iUnion.mpr ⟨d,k,e,rfl⟩))

/-- The universal specialization is the concrete diagonal coset. -/
theorem universal_algebra (k : TraceLevel n) :
    (universalFactor k).algebra =
      coset I k.val (regular_shift k.property.1) k.property.2 := rfl

theorem universal_generator (k : TraceLevel n) (i : Fin (n + 1)) :
    (universalFactor k).generator i = current I k.val k.property.1 (spin i) := rfl

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
