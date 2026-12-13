/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.SeparatingRows
import VOA.Examples.TraceRootNormalization

/-!
# A determinant formula for the first null in ordered trace words

Use vacuum moments as rows and the ordered words as columns. One
additional row measures the even Virasoro probe on level-one
representatives modulo the diagonal energy. This fixes the normalization
without using any coordinates of the null vector as input.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection VacuumMoments QuotVOA SeparatingRows Module
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "N" => (Fintype.card I : ℂ)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)

namespace TraceFactor
variable {k : TraceLevel n} {κ q d : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (C : TraceFactor n k V)

def momentRows (d : ℕ) : C.algebra.grading d →ₗ[ℂ] (VacuumMoments.Word (Fin (n + 1)) → ℂ) :=
  (probe C.algebra C.generator C.vacuum_ne_zero).comp (C.algebra.grading d).subtype

theorem ker_momentRows (ht : C.NullTests) (d : ℕ) :
    LinearMap.ker (C.momentRows d) = nullSpace C.algebra d :=
  (LinearMap.ker_comp (C.algebra.grading d).subtype
    (probe C.algebra C.generator C.vacuum_ne_zero)).trans
    (congrArg (Submodule.comap (C.algebra.grading d).subtype) (ht.2.trans ht.1))

/-- A measurement on the coset grade specified by its values on any
homogeneous representatives in the right vacuum module. -/
def ReadsEven (q : ℕ) (g : Dual ℂ (C.algebra.grading (↑(q * (q + 1) : ℕ)))) : Prop :=
  ∀ (x : C.algebra.grading (↑(q * (q + 1) : ℕ))) (y : H),
    y ∈ (W).toPreVertexAlgebra.toSuper.grading (↑(q * (q + 1) : ℕ)) →
    C.Represents x.val y → g x = evenProbe W simple_cartan_model.nonzero q y

theorem read_even (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    (hf : C.Free) (q : ℕ) : ∃! g, C.ReadsEven q g := by
  let d := q * (q + 1)
  let p := C.classMap.comp ((C.A.tensor B).invariants.subtype.comp (C.algebra.grading d).subtype)
  let u := C.classMap.comp (TensorProduct.mk ℂ V H C.Z.vacuum)
  let S := (W).toPreVertexAlgebra.toSuper.grading d
  let f := evenProbe W simple_cartan_model.nonzero q
  have hr (x : C.algebra.grading d) : ∃ y ∈ S, p x = u y :=
    graded_representative C.Z W C.A B (C.energy_control hg hp) hg d (C.toPiece d x).property.1
  have hc := ((simple_singlet_count (n := n) d).trans (hf.count d).symm).le.trans (C.piece_ge d)
  have he (y : H) (hy : y ∈ S) (z : H) (hz : z ∈ S) (h : u y = u z) : f y = f z := by
    have e : (1 : ℂ) • u y = u z := (one_smul _ _).trans h
    exact (one_smul ℂ (f y)).symm.trans
      (probe_class C.Z W C.A B (C.energy_control hg hp) hg simple_cartan_model
        (integral_of_generated B (simple_generated 1 (levelOne_shift I))) hc
        f (probe_zero W B simple_cartan_model (simple_zero_L D 1 (levelOne_shift I)) q)
        hy hz e)
  exact through_class (K := ℂ) (V := ↥(C.algebra.grading d)) (P := H) p u S f hr he

theorem read_root {g : Dual ℂ (C.algebra.grading (↑(q * (q + 1) : ℕ)))}
    (hg : C.ReadsEven q g)
    {x : C.algebra.grading (↑(q * (q + 1) : ℕ))} {i j : I} (hne : i ≠ j)
    (hx : C.Represents x.val (rootState i j q)) : g x = q.factorial :=
  (hg x (rootState i j q) (ground_string_grade W B simple_cartan_model i j q) hx).trans
    (probe_string W B simple_cartan_model (simple_covariant D 1 (levelOne_shift I))
      (simple_zero_L D 1 (levelOne_shift I)) hne q)

open Classical in
/-- Every ordering admits a finite determinant formula. The rows can
be selected independently for each ordering and each level. -/
def NullFormula (q : ℕ) : Prop :=
  let d := q * (q + 1)
  let := Fintype.ofFinite (TraceParts n d)
  C.CommonNull q ∧ (∃! g, C.ReadsEven q g) ∧
    ∀ x : C.algebra.grading d, (∀ i j : I, i ≠ j → C.Represents x.val (rootState i j q)) →
      nullSpace C.algebra d = ℂ ∙ x →
      ∀ g, C.ReadsEven q g → ∀ w : Ordering n d,
        Recovers (C.gradedWord w) (C.momentRows d) g (q.factorial : ℂ) x

private theorem read_common (q : ℕ)
    (x : C.algebra.grading (↑(q * (q + 1) : ℕ)))
    (h : ∀ i j : I, i ≠ j → C.Represents x.val (rootState i j q))
    (g : Dual ℂ (C.algebra.grading (↑(q * (q + 1) : ℕ)))) (he : C.ReadsEven q g) :
    g x = q.factorial :=
  C.read_root (q := q) (i := 0) (j := 1) (g := g) (x := x) he zero_ne_one (h 0 1 zero_ne_one)

private theorem word_basis (hf : C.Free) (d : ℕ) (w : Ordering n d) :
    ∃ b : Basis (TraceParts n d) ℂ (C.algebra.grading d), ∀ i, b i = C.gradedWord w i :=
  (hf.basis d w).imp fun _ he i => Subtype.ext (he i)

open Classical in
theorem formula_of_common (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    (hf : C.Free) (ht : C.NullTests) (hc : C.CommonNull q) : C.NullFormula q :=
  let d := q * (q + 1)
  letI := Fintype.ofFinite (TraceParts n d)
  ⟨hc, C.read_even hg hp hf q, fun x hx hs g he w =>
    recovers_of_basis (V := ↥(C.algebra.grading d)) (C.gradedWord w) (C.momentRows d) g
      (q.factorial : ℂ) (by exact_mod_cast Nat.factorial_ne_zero q) x
      ((C.ker_momentRows ht d).trans hs) (C.read_common q x hx g he) (C.word_basis hf d w)⟩

end

theorem first_formula (hk : k.val = κ) : (universalFactor k).NullFormula (κ + 1) :=
  formula_of_common _ (universal_generated k.val) (natural_shift hk) (universal_basis k)
    (universal_null_tests k (natural_shift hk)) (common_null hk)

theorem integral_formula (r κ : ℕ) (hk : 0 < κ) :
    (universalFactor (positiveLevel r κ (by simpa using hk))).NullFormula (κ + 1) :=
  first_formula (κ := κ) rfl

end TraceFactor

end
end VOA.AffineGeneral.MatrixCurrent
