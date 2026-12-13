/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceIdeal

/-!
# Presentations of a diagonal coset by a homogeneous relation

A first null generating the ideal specifies the first character
correction and a presentation by words in the trace modes. At positive
integral level all clauses hold at degree (k+1)(k+2).
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection TypeAWeyl QuotVOA
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)
local notation "N" => (Fintype.card I : ℂ)

namespace TraceFactor

open VacuumMoments
variable {k : TraceLevel n} {M U : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup U] [Module ℂ U] (C : TraceFactor n k M) (F : TraceFactor n k U)

/-- The first null is singular, spans its grade in the kernel, and
generates every relation under integer modes of the marked currents. -/
def PresentationAt (d : ℕ) : Prop :=
  (∀ t < d, Both k t) ∧
  Module.finrank ℂ (F.algebra.grading d) + 1 = Nat.card (TraceParts n d) ∧
  ∃ e : (C.A.tensor B).invariants →ₗ[ℂ] (F.A.tensor B).invariants,
    IsVOAHom C.algebra F.algebra e ∧ Function.Surjective e ∧
    (∀ i, e (C.generator i) = F.generator i) ∧
    e C.algebra.conformalVector = F.algebra.conformalVector ∧
    ∃ x : C.algebra.grading d, x ≠ 0 ∧ nullSpace C.algebra d = ℂ ∙ x ∧
      (∀ (l m : ℤ) (a : C.algebra.grading l), l ≤ m → C.algebra.smul a.val m x.val = 0) ∧
      FieldImage.span (C.algebra.Y x.val) = maxGradedIdeal C.algebra ∧
      LinearMap.ker e = Submodule.span ℂ (Set.range fun w => act C.algebra C.generator w x.val)

private theorem rank_one {P : Type*} [AddCommGroup P] [Module ℂ P]
    (S : Submodule ℂ P) [FiniteDimensional ℂ S] (hr : Module.finrank ℂ S ≤ 1)
    {x : P} (hx : x ∈ S) (hn : x ≠ 0) :
    Module.finrank ℂ S = 1 ∧ S = ℂ ∙ x := by
  have h : (⟨x,hx⟩ : S) ≠ 0 := fun e => hn (congrArg Subtype.val e)
  have e := Nat.le_antisymm hr (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,h⟩)
  refine ⟨e, le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩
  intro y hy
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h).mp e ⟨y,hy⟩
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩


private theorem principal_line {P : Type*} [AddCommGroup P] [Module ℂ P]
    (Z : VertexOperatorAlgebra P) {d : ℕ}
    (hl : ∀ t : ℕ, ∀ y : Z.grading t, y.val ∈ maxGradedIdeal Z → y ≠ 0 → d ≤ t)
    (hr : Module.finrank ℂ (nullSpace Z d) ≤ 1)
    {x : Z.grading d} (hn : x ≠ 0) (hx : x.val ∈ maxGradedIdeal Z) :
    Module.finrank ℂ (nullSpace Z d) = 1 ∧ nullSpace Z d = ℂ ∙ x ∧
    ∀ (l m : ℤ) (a : Z.grading l), l ≤ m → Z.smul a.val m x.val = 0 := by
  let := Z.finrank d
  obtain ⟨h1,line⟩ := rank_one _ hr (x := x) hx hn
  exact ⟨h1,line,fun _ _ a hm =>
    lowest_modes Z (maxGradedIdeal_isIdeal _) hl x hx a.property hm⟩

private theorem one_drop {q u r : ℕ} (h : q + u = r) (e : u = 1) : q + 1 = r := e ▸ h

theorem presentation_at {d : ℕ} (ht : C.NullTests) (hu : C.Free)
    (hd : C.FullDescent F) (hs : F.algebra.IsSimple)
    (hb : ∀ t < d, Both k t)
    (hl : ∀ t : ℕ, ∀ y : C.algebra.grading t, y.val ∈ maxGradedIdeal C.algebra → y ≠ 0 → d ≤ t)
    (hr : Module.finrank ℂ (nullSpace C.algebra d) ≤ 1)
    {x : C.algebra.grading d} (hn : x ≠ 0) (hx : x.val ∈ maxGradedIdeal C.algebra)
    (hp : FieldImage.span (C.algebra.Y x.val) = maxGradedIdeal C.algebra) :
    C.PresentationAt F d := by
  obtain ⟨e,hom,sur,marks,conf,_,ker⟩ := hd.exists
  obtain ⟨h1,line,sing⟩ := principal_line C.algebra hl hr hn hx
  have he := one_drop (character_of_descent C F hu hs hd d) h1
  refine ⟨hb,he,e,hom,sur,marks,conf,x,hn,line,sing,hp,?_⟩
  exact (ker.trans ht.1).trans (hp.symm.trans
    (FieldImage.span_eq_words C.algebra C.generator
      (cyclic_of_strong C.algebra C.generator (strong_of_free C hu)) x.val))

variable {κ : ℕ}

/-- At positive integral level every clause holds at the first null
degree, with no hypothesis on the affine ideal. -/
theorem presentation_at_integral (hk : k.val = κ) :
    (universalFactor k).PresentationAt (simpleFactor k) ((κ + 1) * (κ + 2)) := by
  have hp := natural_shift hk
  have ht := universal_null_tests k hp
  obtain ⟨⟨x, ⟨_, hx, line⟩, _⟩, hprin⟩ := principal_null hk
  have hx' : x ∈ nullSpace (universalFactor k).algebra (↑((κ + 1) * (κ + 2) : ℕ)) :=
    line.ge (Submodule.mem_span_singleton_self x)
  exact presentation_at (universalFactor k) (simpleFactor k) ht (universal_basis k) (quotient k)
    (simple_coset k hp) (fun _ hd => both_below hk hd)
    (fun _ _ hy hne => null_degree (universalFactor k) (universal_generated k.val) ht hk hy hne)
    (first_multiplicity hk).1.le hx hx' (hprin x hx hx')

theorem integral_presentation_at (r κ : ℕ) (hk : 0 < κ) :
    let k := positiveLevel r κ (by simpa using hk)
    (universalFactor k).PresentationAt (simpleFactor k) ((κ + 1) * (κ + 2)) :=
  presentation_at_integral (κ := κ) rfl

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
