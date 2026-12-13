/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FreeSingletBasis
import VOA.Examples.ProjectedMatrixLift

/-!
# Projected words of trace currents at varying level

Use the same argument for a universal first factor and for a simple
quotient. The states are formed by the internal product of the coset.
Projection is applied only after evaluating the entire word.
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

/-- The levels where the matrix recursion and the two Sugawara vectors exist. -/
abbrev TraceLevel (n : ℕ) :=
  {k : ℂ // Regular (Fin (n + 2)) k ∧ k + 1 + (Fintype.card (Fin (n + 2)) : ℂ) ≠ 0}

/-- A first tensor factor with its given Sugawara conformal vector. -/
structure TraceFactor (n : ℕ) (k : TraceLevel n) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  Z : VertexOperatorAlgebra V
  A : VacuumCurrents (form (Fin (n + 2))) k.val Z.vacuum
  real : Realized Z.toPreVertexAlgebra.toSuper A
  one : WeightOne Z A
  nonzero : Z.vacuum ≠ 0
  stress : Z.conformalVector = sugawara (data (Fin (n + 2))) A
  cov : ∀ i, A.Covariant (Z.L i) i

namespace TraceFactor

def universalFactor (k : TraceLevel n) : TraceFactor n k (Vacuum D k.val) where
  Z := affineVOA D k.val (regular_shift k.property.1)
  A := universal D k.val
  real := universal_realized D k.val (regular_shift k.property.1)
  one := universal_weightOne D k.val (regular_shift k.property.1)
  nonzero := vacuumA_ne_zero D k.val
  stress := universal_sugawara D k.val
  cov := universal_covariant D k.val (regular_shift k.property.1)

def simpleFactor (k : TraceLevel n) :
    TraceFactor n k (Vacuum D k.val ⧸ maxIdeal D k.val (regular_shift k.property.1)) where
  Z := simpleVOA D k.val (regular_shift k.property.1)
  A := simple D k.val (regular_shift k.property.1)
  real := simple_realized D k.val (regular_shift k.property.1)
  one := simple_weightOne D k.val (regular_shift k.property.1)
  nonzero := (simpleVOA_isSimple D k.val (regular_shift k.property.1)).vacuum_ne_zero
  stress := simple_sugawara D k.val (regular_shift k.property.1)
  cov := simple_covariant D k.val (regular_shift k.property.1)

section
variable {k : TraceLevel n} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (C : TraceFactor n k V)

def algebra : VertexOperatorAlgebra (C.A.tensor B).invariants :=
  diagonalVOA C.Z W D C.A B C.real (simple_realized D 1 (levelOne_shift I))
    (cosetOmega_mem D C.Z W C.A B card_ne (regular_shift k.property.1)
      (levelOne_shift I) k.property.2 C.stress (simple_sugawara D 1 (levelOne_shift I)))
    (coset_virasoro D C.Z W C.A B card_ne (regular_shift k.property.1) (levelOne_shift I)
      k.property.2 C.stress (simple_sugawara D 1 (levelOne_shift I)) C.real
      (simple_realized D 1 (levelOne_shift I)) C.cov (simple_covariant D 1 (levelOne_shift I)))

def generator (i : Fin (n + 1)) : (C.A.tensor B).invariants :=
  ⟨coefficient C.A (companion B) (spin i), coefficient_mem C.A B _ k.property.1
    (companion_moving B (levelOne_regular I)) _⟩

private theorem grade_cast {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U : SuperVertexAlgebra M) (d : ℕ) (x : M) (h : x ∈ U.grading d) :
    x ∈ U.grading (↑(d:ℤ)) := by rwa [Int.cast_natCast]

theorem generator_grade (i : Fin (n + 1)) : C.generator i ∈ C.algebra.grading (spin i) := by
  change coefficient C.A (companion B) (spin i) ∈ (ambient C.Z W).grading (↑(spin i : ℤ))
  apply grade_cast
  exact coefficient_grade C.Z W C.A (raises_of_current C.Z C.A C.real C.one) _
    (companion_grade W B (raises_of_current W B (simple_realized D 1 (levelOne_shift I))
      (simple_weightOne D 1 (levelOne_shift I)))) _

def word (w : List (Fin (n + 1) × ℕ)) : (C.A.tensor B).invariants :=
  CreationWord.state C.algebra.toPreVertexAlgebra.toSuper C.generator w

def degree (w : List (Fin (n + 1) × ℕ)) : ℕ :=
  (w.map (OscillatorTowers.weight (fun i => i.val+1))).sum

theorem state_grade {M : Type*} [AddCommGroup M] [Module ℂ M] (Z : VertexOperatorAlgebra M)
    (u : Fin (n + 1) → M) (hu : ∀ i, u i ∈ Z.grading (spin i)) (w : List (Fin (n + 1) × ℕ)) :
    CreationWord.state Z.toPreVertexAlgebra.toSuper u w ∈ Z.grading (degree w) := by
  induction w with
  | nil => exact Z.vacuum_mem
  | cons a w ih =>
    have h := Z.grading_mode _ (hu a.1) _ ih (-(a.2:ℤ)-1)
    rw [show (spin a.1:ℤ) + degree w - (-(a.2:ℤ)-1) - 1 = (degree (a::w):ℤ) by
      simp [degree, OscillatorTowers.weight, spin]; omega] at h
    exact h

theorem word_grade (w : List (Fin (n + 1) × ℕ)) : C.word w ∈ C.algebra.grading (degree w) :=
  state_grade C.algebra C.generator C.generator_grade w

def projection : (C.A.tensor B).invariants →ₗ[ℂ] H :=
  (project (bra C.Z C.nonzero)).comp (C.A.tensor B).invariants.subtype

private theorem initial {M U : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup U] [Module ℂ U] (Z : VertexOperatorAlgebra M) (hv : Z.vacuum ≠ 0) (u : U) :
    project (bra Z hv) (Z.vacuum ⊗ₜ[ℂ] u) = u := by
  rw [project_tmul, bra_vacuum, one_smul]

end

section
variable {L : Type*} (k : L → TraceLevel n) {V : L → Type*}
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  (C : ∀ p, TraceFactor n (k p) (V p))

theorem word_specializes (w : List (Fin (n + 1) × ℕ)) (f : H →ₗ[ℂ] ℂ) :
    Specializes (fun p => (k p).val⁻¹)
      (fun p => f ((C p).projection ((C p).word w)))
      (f (CreationWord.state (W).toPreVertexAlgebra.toSuper
        (fun i => freeCurrent B (spin i)) w)) := by
  induction w generalizing f with
  | nil =>
    have h (p : L) : (C p).projection ((C p).word []) = (W).vacuum := by
      change project (bra (C p).Z (C p).nonzero) ((C p).Z.vacuum ⊗ₜ[ℂ] (W).vacuum) = _
      exact initial _ _ _
    simp only [h, CreationWord.state]
    exact Specializes.const _ _
  | cons a w ih =>
    exact coefficient_specializes (fun p => (k p).property.1) (fun p => (C p).Z) W
      (fun p => (C p).nonzero) (fun p => (C p).A) B (fun p => (C p).real)
      (fun p => (C p).one) (fun p => ((C p).word w).val) (fun p => ((C p).word w).property)
      (d := degree w) (fun p => (C p).word_grade w)
      (CreationWord.state (W).toPreVertexAlgebra.toSuper
        (fun i => freeCurrent B (spin i)) w)
      ih (companion B) (spin a.1) (-(a.2:ℤ)-1) f

/-- Exceptional parameters for independence of actual projected products. -/
theorem dependent_finite (hi : Function.Injective k) {τ : Type*} [Finite τ]
    (w : τ → List (Fin (n + 1) × ℕ))
    (hw : Function.Injective fun i => (w i : Multiset (Fin (n + 1) × ℕ))) :
    {p | ¬ LinearIndependent ℂ (fun i => (C p).projection ((C p).word (w i)))}.Finite :=
  Specializes.independent (t := fun p => (k p).val⁻¹)
    (fun _ _ h => hi (Subtype.ext (inv_injective h))) (free_independent w hw)
    (fun i => word_specializes k C (w i))

end

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
