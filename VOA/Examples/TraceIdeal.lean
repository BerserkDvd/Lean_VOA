/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.PrincipalIdeal
import VOA.Examples.MatrixNullImage
import VOA.Examples.TraceNullFormula

/-!
# A single defining null relation for the simple diagonal type A coset

At every positive integral level, any nonzero vector in the first
null line generates the maximal ideal of the universal coset. Its
field coefficients on coset states already span the whole ideal.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection VacuumMoments QuotVOA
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
variable {k : TraceLevel n} {κ : ℕ}

section
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (C : TraceFactor n k V) (F : TraceFactor n k U)

theorem tensor_kills_null (p : V →ₗ[ℂ] U) (h0 : p C.Z.vacuum = F.Z.vacuum)
    (hc : ∀ m a x, p (C.A.op m a x) = F.A.op m a (p x))
    (hgr : ∀ d x, x ∈ C.Z.grading d → p x ∈ F.Z.grading d)
    (hi : Function.Injective F.projection) (ht : C.NullTests)
    {y : (C.A.tensor B).invariants} (hy : y ∈ maxGradedIdeal C.algebra) :
    p.rTensor H y.val = 0 := by
  have hm : p.rTensor H y.val ∈ (F.A.tensor B).invariants := by
    intro m hn a
    exact (tensor_current_map C.Z W C.A B F.Z F.A p hc m a y.val).symm.trans
      ((congrArg (p.rTensor H) (y.property m hn a)).trans (map_zero _))
  have he : C.projection y = 0 := LinearMap.mem_ker.mp (ht.1.ge hy)
  have e : F.projection ⟨_,hm⟩ = C.projection y :=
    bra_tensor C.Z F.Z p h0 C.nonzero F.nonzero hgr y.val
  exact congrArg Subtype.val (hi (e.trans (he.trans (map_zero F.projection).symm)))

/-- Any nonzero vector on the first null line is a principal generator. -/
def PrincipalNull (q : ℕ) : Prop :=
  C.CommonNull q ∧ ∀ x : C.algebra.grading (↑(q * (q + 1) : ℕ)),
    x ≠ 0 → x ∈ nullSpace C.algebra (↑(q * (q + 1) : ℕ)) →
    FieldImage.span (C.algebra.Y x.val) = maxGradedIdeal C.algebra

theorem principal_of_tensor (hg : NegativeGenerated C.A) (ht : C.NullTests)
    (hk : k.val = κ) (hn : C.CommonNull (κ + 1))
    (p : V →ₗ[ℂ] U) (hp : Function.Surjective p) (hker : LinearMap.ker p ≤ maxGradedIdeal C.Z)
    (hy : ∀ y : (C.A.tensor B).invariants, y ∈ maxGradedIdeal C.algebra → p.rTensor H y.val = 0) :
    C.PrincipalNull (κ + 1) := by
  refine ⟨hn,?_⟩
  intro x hx hx'
  apply le_antisymm ((FieldImage.le_iff C.algebra (maxGradedIdeal_isIdeal _)).mpr hx')
  intro y h
  have he : C.projection x.val = 0 := LinearMap.mem_ker.mp (ht.1.ge hx')
  have hne : x.val.val ≠ 0 := fun e => hx (Subtype.ext (Subtype.ext e))
  have hz := (C.toPiece ((κ + 1) * (κ + 2)) x).property
  have hle := boundary_image C.Z W C.A B C.real C.one hg C.stress
    (integral_of_generated B (simple_generated 1 (levelOne_shift I))) simple_cartan_model
    C.nonzero (simpleVOA_isSimple D 1 (levelOne_shift I)) hk hz he hne p hp hker
  exact invariant_from_image (ambient C.Z W) (C.A.tensor B) (ambient_translation C.Z W)
    (ambient_even C.Z W) (tensor_realized C.Z W C.A B C.real
      (simple_realized D 1 (levelOne_shift I))) (C.energy_control hg (natural_shift hk))
    C.algebra (fun _ _ _ => rfl) (x := x.val) (y := y)
    (hle (LinearMap.mem_ker.mpr (hy y h))) _
    (FieldImage.isIdeal C.algebra x.val) (FieldImage.self_mem C.algebra x.val)

/-- The kernel of the full conformal quotient is the span of words of
integer trace modes on the normalized relation. -/
def OneRelation (q : ℕ) : Prop :=
  C.NullFormula q ∧
  ∃ e : (C.A.tensor B).invariants →ₗ[ℂ] (F.A.tensor B).invariants,
    IsVOAHom C.algebra F.algebra e ∧ Function.Surjective e ∧
    (∀ i, e (C.generator i) = F.generator i) ∧
    e C.algebra.conformalVector = F.algebra.conformalVector ∧
    ∃ x : C.algebra.grading (↑(q * (q + 1) : ℕ)),
      (∀ i j : I, i ≠ j → C.Represents x.val (rootState i j q)) ∧ x ≠ 0 ∧
      nullSpace C.algebra (↑(q * (q + 1) : ℕ)) = ℂ ∙ x ∧
      LinearMap.ker e = Submodule.span ℂ (Set.range fun w => act C.algebra C.generator w x.val)

theorem presentation_of_principal {q : ℕ} (hg : C.Strong) (ht : C.NullTests)
    (hd : C.FullDescent F) (hf : C.NullFormula q) (hp : C.PrincipalNull q) :
    C.OneRelation F q := by
  obtain ⟨e,hom,sur,marks,conf,_,ker⟩ := hd.exists
  obtain ⟨x,rep,hx,line⟩ := hp.1.exists
  have hx' : x ∈ nullSpace C.algebra (↑(q * (q + 1) : ℕ)) := by
    exact line.ge (Submodule.mem_span_singleton_self x)
  refine ⟨hf,e,hom,sur,marks,conf,x,rep,hx,line,?_⟩
  exact (ker.trans ht.1).trans ((hp.2 x hx hx').symm.trans
    (FieldImage.span_eq_words C.algebra C.generator
      (cyclic_of_strong C.algebra C.generator hg) x.val))

end

theorem principal_null (hk : k.val = κ) : (universalFactor k).PrincipalNull (κ + 1) := by
  have ht := universal_null_tests k (natural_shift hk)
  refine principal_of_tensor (universalFactor k) (universal_generated k.val) ht hk
    (common_null hk) (simpleProjection D k.val (regular_shift k.property.1))
    (maxIdeal D k.val (regular_shift k.property.1)).mkQ_surjective
    (Submodule.ker_mkQ _).le ?_
  exact fun _ hy => tensor_kills_null (universalFactor k) (simpleFactor k)
    (simpleProjection D k.val (regular_shift k.property.1)) rfl
    (fun m a x => (simple_modes D k.val (regular_shift k.property.1) m a x).symm)
    (fun _ _ h => SimpleQuot.maxQuotientVOA_mkQ_grading
      (affineVOA D k.val (regular_shift k.property.1)) h)
    (simple_projection_injective k) ht hy

theorem integral_generation (r κ : ℕ) (hk : 0 < κ) :
    (universalFactor (positiveLevel r κ (by simpa using hk))).PrincipalNull (κ + 1) :=
  principal_null (κ := κ) rfl

theorem one_relation (hk : k.val = κ) :
    (universalFactor k).OneRelation (simpleFactor k) (κ + 1) :=
  presentation_of_principal (universalFactor k) (simpleFactor k) (q := κ + 1)
    (universal_generation k)
    (universal_null_tests k (natural_shift hk))
    (quotient k) (first_formula hk) (principal_null hk)

theorem integral_presentation (r κ : ℕ) (hk : 0 < κ) :
    let k := positiveLevel r κ (by simpa using hk)
    (universalFactor k).OneRelation (simpleFactor k) (κ + 1) :=
  one_relation (κ := κ) rfl

end TraceFactor

end
end VOA.AffineGeneral.MatrixCurrent
