/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TypeACosetBasis

/-!
# Vacuum coefficients of arbitrary trace modes

Allow all coefficients of the matrix series, arbitrary integer modes,
and repetitions of levels. Each scalar test has a single rational
expression over the whole family, including a value at inverse level zero.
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

/-- Membership of any creation word in the usual strong-generation span. -/
theorem state_iterated {α M : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (g : α → M) (w : List (α × ℕ)) :
    CreationWord.state Z.toPreVertexAlgebra.toSuper g w ∈ iterProdSpan Z (Set.range g) := by
  induction w with
  | nil => exact vacuum_mem_iterProdSpan Z _
  | cons a w ih =>
    have h := smul_mem_iterProdSpan Z (Set.range g) (Set.mem_range_self a.1)
      (m := (a.2:ℤ)+1) (by omega) ih
    rw [show -((a.2:ℤ)+1) = -↑a.2 - 1 by omega] at h
    exact h

private theorem iterated_top {α M β : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (g : α → M) (b : Module.Basis β ℂ M)
    (hb : ∀ i, ∃ w, b i = CreationWord.state Z.toPreVertexAlgebra.toSuper g w) :
    iterProdSpan Z (Set.range g) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨w,hw⟩ := hb i
  rw [hw]
  exact state_iterated Z g w

private theorem iterated_all {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (g : Fin (n + 1) → M)
    (h : ∃ b : Module.Basis (Σ d, TraceParts n d) ℂ M,
      ∀ d p, b ⟨d, p⟩ = CreationWord.state Z.toPreVertexAlgebra.toSuper g
        (defaultOrdering n d p).val) : iterProdSpan Z (Set.range g) = ⊤ := by
  obtain ⟨b,hb⟩ := h
  exact iterated_top Z g b (fun i => ⟨_, hb i.1 i.2⟩)

theorem strong_generation (h : ∀ d, C.Complete d) :
    iterProdSpan C.algebra (Set.range C.generator) = ⊤ :=
  iterated_all C.algebra C.generator (C.total_basis h (defaultOrdering n))

private theorem proj_initial {M U : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup U] [Module ℂ U] (Z : VertexOperatorAlgebra M) (hv : Z.vacuum ≠ 0) (u : U) :
    project (bra Z hv) (Z.vacuum ⊗ₜ[ℂ] u) = u := by
  rw [project_tmul, bra_vacuum, one_smul]

theorem projection_vacuum : C.projection C.algebra.vacuum = (W).vacuum := by
  change project (bra C.Z C.nonzero) (C.Z.vacuum ⊗ₜ[ℂ] (W).vacuum) = _
  exact proj_initial C.Z C.nonzero (W).vacuum

theorem vacuum_ne_zero : C.algebra.vacuum ≠ 0 := by
  intro h
  exact (simple_cartan_model (n := n)).nonzero
    (C.projection_vacuum.symm.trans ((congrArg C.projection h).trans (map_zero _)))

private theorem int_grade {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (j : ℤ) (u : M)
    (h : u ∈ Z.toPreVertexAlgebra.toSuper.grading (j : ℂ)) :
    u ∈ Z.grading j := by
  rw [← Z.toPreVertexAlgebra.gradingC_intCast]
  exact h

theorem projection_graded (j : ℤ) (u : (C.A.tensor B).invariants)
    (hu : u ∈ C.algebra.grading j) : C.projection u ∈ (W).grading j :=
  int_grade W j _ (project_grading C.nonzero (W).toPreVertexAlgebra.toSuper
    (h := (j : ℂ)) (x := u.val) hu)

/-- Every normalized coefficient, including those beyond the generating spins. -/
def field (s : ℕ) : (C.A.tensor B).invariants :=
  ⟨coefficient C.A (companion B) s, coefficient_mem C.A B _ k.property.1
    (companion_moving B (levelOne_regular I)) _⟩

private theorem cast_nat {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : SuperVertexAlgebra M) (s : ℕ) (u : M) (h : u ∈ Z.grading s) :
    u ∈ Z.grading (↑(s:ℤ)) := by rwa [Int.cast_natCast]

theorem field_grade (s : ℕ) : C.field s ∈ C.algebra.grading s :=
  cast_nat (ambient C.Z W) s _ (coefficient_grade C.Z W C.A
    (raises_of_current C.Z C.A C.real C.one) _
    (companion_grade W B (raises_of_current W B (simple_realized D 1 (levelOne_shift I))
      (simple_weightOne D 1 (levelOne_shift I)))) s)

end

variable {α : Type*} (s : α → ℕ)

/-- A negative resulting degree forces the intermediate state to vanish. -/
def modeDegree : VacuumMoments.Word α → ℤ
  | [] => 0
  | (i,j) :: w => (s i:ℤ) + modeDegree w - j - 1

theorem act_grade {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (g : α → M) (hg : ∀ i, g i ∈ Z.grading (s i))
    (w : VacuumMoments.Word α) :
    act Z g w Z.vacuum ∈ Z.grading (modeDegree s w).toNat := by
  have h : act Z g w Z.vacuum ∈ Z.grading (modeDegree s w) := by
    induction w with
    | nil => exact Z.vacuum_mem
    | cons a w ih => exact Z.grading_mode _ (hg a.1) _ ih a.2
  rcases le_or_gt 0 (modeDegree s w) with h0 | h0
  · rwa [Int.toNat_of_nonneg h0]
  rw [Z.positivity _ h0, Submodule.mem_bot] at h
  rw [h]
  exact Submodule.zero_mem _

section
variable {L : Type*} (k : L → TraceLevel n) {V : L → Type*}
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  (C : ∀ p, TraceFactor n (k p) (V p))

/-- Specialization for arbitrary projected matrix elements, including annihilation modes. -/
theorem act_specializes (w : VacuumMoments.Word α) (f : H →ₗ[ℂ] ℂ) :
    Specializes (fun p => (k p).val⁻¹)
      (fun p => f ((C p).projection
        (act (C p).algebra ((C p).field ∘ s) w (C p).algebra.vacuum)))
      (f (act W (freeCurrent B ∘ s) w (W).vacuum)) := by
  induction w generalizing f with
  | nil =>
    simp only [act_nil, projection_vacuum]
    exact Specializes.const _ _
  | cons a w ih =>
    exact coefficient_specializes (fun p => (k p).property.1) (fun p => (C p).Z) W
      (fun p => (C p).nonzero) (fun p => (C p).A) B (fun p => (C p).real)
      (fun p => (C p).one)
      (fun p => (act (C p).algebra ((C p).field ∘ s) w (C p).algebra.vacuum).val)
      (fun p => (act (C p).algebra ((C p).field ∘ s) w (C p).algebra.vacuum).property)
      (d := (modeDegree s w).toNat)
      (fun p => act_grade s (C p).algebra ((C p).field ∘ s) (fun i => (C p).field_grade (s i)) w)
      (act W (freeCurrent B ∘ s) w (W).vacuum) ih (companion B) (s a.1) a.2 f

theorem moment_specializes (w : VacuumMoments.Word α) :
    Specializes (fun p => (k p).val⁻¹)
      (fun p => moment (C p).algebra ((C p).field ∘ s) (C p).vacuum_ne_zero w)
      (moment W (freeCurrent B ∘ s) (simple_cartan_model (n := n)).nonzero w) := by
  have h := act_specializes s k C w (bra W (simple_cartan_model (n := n)).nonzero)
  have e (p : L) := bra_map (C p).algebra (C p).vacuum_ne_zero
    (simple_cartan_model (n := n)).nonzero (C p).projection_vacuum (C p).projection_graded
  simp only [e] at h
  exact h

end
end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
