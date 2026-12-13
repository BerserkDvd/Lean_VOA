/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TracePBWSymbol
import VOA.Examples.TraceDescent

/-!
# Independence of the universal trace words at regular levels

The first factor retains its full current filtration. Consequently
the proof works even when projection to the second factor has a kernel.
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

section
variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  (Z : VertexOperatorAlgebra U) (k : TraceLevel n)

theorem trace_independent (hz : Z.vacuum ≠ 0)
    (F : ℕ → Matrix I I ℂ →ₗ[ℂ] U)
    (hF : ∀ a, F 0 a = Matrix.trace a • Z.vacuum)
    {τ : Type*} (w : τ → List (Fin (n + 1) × ℕ))
    (hi : Function.Injective fun a => (w a : Multiset (Fin (n + 1) × ℕ))) :
    LinearIndependent ℂ (fun a => CreationWord.state
      (ambient (affineVOA D k.val (regular_shift k.property.1)) Z)
      (fun i => coefficient (universal D k.val) F (spin i)) (w a)) := by
  let j := TraceSeries.diagonal I
  let ε := bra Z hz
  let S := CurrentLength.symbols D k.val (TraceSeries.current j) ε
  let f (i : Fin (n + 1)) := TraceSeries.normalized k.val j (spin i)
  have hv : S.has 0 (ambient (affineVOA D k.val (regular_shift k.property.1)) Z).vacuum 1 :=
    CurrentLength.vacuum D k.val (TraceSeries.current j) ε (bra_vacuum Z hz)
  have hs (i : Fin (n + 1)) :
      S.Represents (ambient (affineVOA D k.val (regular_shift k.property.1)) Z) (spin i)
        (coefficient (universal D k.val) F (spin i)) (f i) :=
    TraceSeries.coefficient_symbol j TraceSeries.diagonal_sum Z ε
      (regular_shift k.property.1) F hF (spin i)
  have hf : AlgebraicIndependent ℂ (CreationWord.coefficients f) :=
    TraceSeries.independent k.val n k.property.1
  exact CreationWord.independent (ambient (affineVOA D k.val (regular_shift k.property.1)) Z)
    _ S spin f hv hs w hi hf

end

namespace TraceFactor

theorem word_val {k : TraceLevel n} {U : Type*} [AddCommGroup U] [Module ℂ U]
    (C : TraceFactor n k U) (w : List (Fin (n + 1) × ℕ)) :
    (C.word w).val = CreationWord.state (ambient C.Z W)
      (fun i => coefficient C.A (companion B) (spin i)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    exact congrArg (fun x => mode ((ambient C.Z W).Y
      (coefficient C.A (companion B) (spin a.1))) (-(a.2:ℤ)-1) x) ih

private theorem independent_of_values {M N τ : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) (u : τ → M) (v : τ → N)
    (e : ∀ i, f (u i) = v i) (h : LinearIndependent ℂ v) : LinearIndependent ℂ u := by
  apply LinearIndependent.of_comp f
  rwa [show f ∘ u = v from funext e]

/-- Any choice of orders is allowed, provided the multiplicity vectors are distinct. -/
theorem universal_independent (k : TraceLevel n) {τ : Type*}
    (w : τ → List (Fin (n + 1) × ℕ))
    (hi : Function.Injective fun a => (w a : Multiset (Fin (n + 1) × ℕ))) :
    LinearIndependent ℂ (fun a => (universalFactor k).word (w a)) := by
  have he := trace_independent W k
    (simpleVOA_isSimple D 1 (levelOne_shift I)).vacuum_ne_zero
    (companion B) (companion_moving B (levelOne_regular I)).initial w hi
  exact independent_of_values ((universalFactor k).A.tensor B).invariants.subtype
    (fun a => (universalFactor k).word (w a)) _ (fun a => word_val _ (w a)) he

theorem universal_graded_independent (k : TraceLevel n) {d : ℕ} (w : Ordering n d) :
    LinearIndependent ℂ ((universalFactor k).gradedWord w) :=
  LinearIndependent.of_comp ((universalFactor k).algebra.grading d).subtype
    (universal_independent k (fun p => (w p).val)
      fun a b e => Subtype.ext ((w a).property.symm.trans (e.trans (w b).property)))

private theorem lower {M α : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [Finite α] {v : α → M} (h : LinearIndependent ℂ v) :
    Nat.card α ≤ Module.finrank ℂ M := by
  let := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact h.fintype_card_le_finrank

theorem lower_bound_of_independent {k : TraceLevel n} {U : Type*}
    [AddCommGroup U] [Module ℂ U] (C : TraceFactor n k U) {d : ℕ} (w : Ordering n d)
    (h : LinearIndependent ℂ (C.gradedWord w)) :
    Nat.card (TraceParts n d) ≤ Module.finrank ℂ (C.algebra.grading d) :=
  @lower _ _ _ _ (C.algebra.finrank d) _ _ h

def LowerBound {k : TraceLevel n} {U : Type*} [AddCommGroup U] [Module ℂ U]
    (C : TraceFactor n k U) (d : ℕ) : Prop :=
  Nat.card (TraceParts n d) ≤ Module.finrank ℂ (C.algebra.grading d)

theorem universal_lower_bound (k : TraceLevel n) (d : ℕ) :
    (universalFactor k).LowerBound d :=
  lower_bound_of_independent (universalFactor k) (defaultOrdering n d)
    (universal_graded_independent k _)

section
variable {k : TraceLevel n} {U V : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] (C : TraceFactor n k U) (E : TraceFactor n k V)

private theorem state_eq_act {M α : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (g : α → M) (w : List (α × ℕ)) :
    CreationWord.state Z.toPreVertexAlgebra.toSuper g w =
      act Z g (w.map fun a => (a.1, -(a.2:ℤ)-1)) Z.vacuum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [CreationWord.state, ih]
    rfl

private theorem projected_eq {α M N L : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (X : VertexOperatorAlgebra M) (Y : VertexOperatorAlgebra N)
    (x : α → M) (y : α → N) (p : M → L) (q : N → L)
    (h : ∀ w, p (act X x w X.vacuum) = q (act Y y w Y.vacuum)) (w : List (α × ℕ)) :
    p (CreationWord.state X.toPreVertexAlgebra.toSuper x w) =
    q (CreationWord.state Y.toPreVertexAlgebra.toSuper y w) := by
  rw [state_eq_act, state_eq_act, h]

theorem projected_word_eq (w : List (Fin (n + 1) × ℕ)) :
    C.projection (C.word w) = E.projection (E.word w) :=
  projected_eq C.algebra E.algebra C.generator E.generator C.projection E.projection
    (C.projected_act_eq E (spin (n := n + 1))) w

private theorem projected_independent {M N α : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : Submodule ℂ N) (f : M →ₗ[ℂ] P)
    (hf : Function.Injective f) (v : α → M) (g : α → N)
    (he : ∀ a, (f (v a)).val = g a) (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ g := by
  rw [← show P.subtype ∘ f ∘ v = g from funext he]
  exact (hv.map' f (LinearMap.ker_eq_bot.mpr hf)).map' P.subtype
    (LinearMap.ker_eq_bot.mpr P.subtype_injective)

theorem transfer_of_injective {d : ℕ} (hc : Function.Injective (C.toSinglets d))
    (he : Function.Injective (E.toSinglets d))
    (h : ∀ w : Ordering n d, LinearIndependent ℂ (C.gradedWord w)) : E.Complete d := by
  apply E.complete_of_injective he
  intro w
  exact projected_independent (horizontal W B d) (C.toSinglets d) hc
    (C.gradedWord w) (fun p => E.projection (E.word (w p).val))
    (fun p => C.projected_word_eq E (w p).val) (h w)

theorem transfer_basis {d : ℕ} (hr : k.val ∉ resonances D W B d)
    (h : ∀ w : Ordering n d, LinearIndependent ℂ (C.gradedWord w)) : E.Complete d :=
  transfer_of_injective C E (C.injective hr) (E.injective hr) h

/-- The finite spectral obstruction suffices. No extra determinant
exceptional set is needed, for any choice of first factor. -/
theorem complete_of_nonresonant {d : ℕ} (hr : k.val ∉ resonances D W B d) :
    C.Complete d :=
  transfer_basis (universalFactor k) C hr (universal_graded_independent k)

end

end TraceFactor

end
end VOA.AffineGeneral.MatrixCurrent
