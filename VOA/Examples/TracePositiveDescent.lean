/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TracePositiveBasis
import VOA.Examples.MatrixEnergyQuotient

/-!
# Strong generation after passing to a simple first factor

Lifting invariants gives equality of the two projected spaces.
The universal basis thus gives a spanning family after descent,
with exactly the projection kernel as relations.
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
variable {k : TraceLevel n} {V U : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] (C : TraceFactor n k V) (E : TraceFactor n k U)
local notation "N" => (Fintype.card I : ℂ)

/-- The conformal quotient map on the entire cosets. -/
def FullDescent : Prop :=
  ∃! e : (C.A.tensor B).invariants →ₗ[ℂ] (E.A.tensor B).invariants,
    IsVOAHom C.algebra E.algebra e ∧ Function.Surjective e ∧
    (∀ i, e (C.generator i) = E.generator i) ∧
    e C.algebra.conformalVector = E.algebra.conformalVector ∧
    (∀ x, E.projection (e x) = C.projection x) ∧ LinearMap.ker e = LinearMap.ker C.projection

/-- Strong generation, with the ordinary negative-mode definition. -/
def Strong {M : Type*} [AddCommGroup M] [Module ℂ M] (F : TraceFactor n k M) : Prop :=
  iterProdSpan F.algebra (Set.range F.generator) = ⊤

private theorem span_by_projection {M P R α : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
    (p : M →ₗ[ℂ] R) (q : P →ₗ[ℂ] R) (b : Module.Basis α ℂ M) (v : α → P)
    (hq : Function.Injective q) (he : ∀ a, p (b a) = q (v a))
    (hs : ∀ y, ∃ x, p x = q y) : Submodule.span ℂ (Set.range v) = ⊤ := by
  let S := Submodule.span ℂ (Set.range v)
  have hm : LinearMap.range p ≤ S.map q := by
    rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨v a,Submodule.subset_span (Set.mem_range_self a),(he a).symm⟩
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x,hx⟩ := hs y
  obtain ⟨z,hz,e⟩ := hm (show q y ∈ LinearMap.range p from ⟨x,hx⟩)
  exact (hq e) ▸ hz

def Covers : Prop := ∀ y, ∃ x, C.projection x = E.projection y

private theorem span_aux {M P R : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
    (p : M →ₗ[ℂ] R) (q : P →ₗ[ℂ] R) (u : ∀ d, TraceParts n d → M)
    (v : ∀ d, TraceParts n d → P) (hq : Function.Injective q)
    (he : ∀ d a, p (u d a) = q (v d a)) (hs : ∀ y, ∃ x, p x = q y)
    (hb : ∃ b : Module.Basis (Σ d, TraceParts n d) ℂ M, ∀ d a, b ⟨d, a⟩ = u d a) :
    Submodule.span ℂ (Set.range (fun i : Σ d, TraceParts n d => v i.1 i.2)) = ⊤ := by
  obtain ⟨b,hb⟩ := hb
  exact span_by_projection p q b _ hq
    (fun i => (congrArg p (hb i.1 i.2)).trans (he i.1 i.2)) hs

theorem Free.span_target (h : C.Free) (hq : Function.Injective E.projection)
    (hs : C.Covers E) (w : ∀ d, Ordering n d) :
    Submodule.span ℂ (Set.range (fun i : Σ d, TraceParts n d =>
      E.word (w i.1 i.2).val)) = ⊤ :=
  span_aux C.projection E.projection (fun d p => C.word (w d p).val)
    (fun d p => E.word (w d p).val) hq (fun _ _ => C.projected_word_eq E _) hs
    (Free.total C h w)

private theorem strong_of_span {M α β : Type*} [AddCommGroup M] [Module ℂ M]
    (Z : VertexOperatorAlgebra M) (g : α → M) (w : β → List (α × ℕ))
    (hs : Submodule.span ℂ (Set.range fun i =>
      CreationWord.state Z.toPreVertexAlgebra.toSuper g (w i)) = ⊤) :
    iterProdSpan Z (Set.range g) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact state_iterated Z g _

theorem Free.strong_target (h : C.Free) (hq : Function.Injective E.projection)
    (hs : C.Covers E) : E.Strong :=
  strong_of_span E.algebra E.generator
    (fun i : Σ d, TraceParts n d => (defaultOrdering n i.1 i.2).val)
    (Free.span_target C E h hq hs (defaultOrdering n))

private theorem descend {α M P R : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
    (Z : VertexOperatorAlgebra M) (T : VertexOperatorAlgebra P) (a : α → M) (b : α → P)
    (ca : Cyclic Z a) (cb : Cyclic T b) (p : M →ₗ[ℂ] R) (q : P →ₗ[ℂ] R)
    (hq : Function.Injective q)
    (test : ∀ w, p (act Z a w Z.vacuum) = q (act T b w T.vacuum))
    (i : α) {c : ℂ} (hc : c ≠ 0) (ha : a i = c • Z.conformalVector)
    (hb : b i = c • T.conformalVector) :
    ∃! e : M →ₗ[ℂ] P, IsVOAHom Z T e ∧ Function.Surjective e ∧ (∀ j, e (a j) = b j) ∧
      e Z.conformalVector = T.conformalVector ∧ (∀ x, q (e x) = p x) ∧
      LinearMap.ker e = LinearMap.ker p := by
  obtain ⟨e,hom,sur,hgen,hproj⟩ := projected_surjection ca cb p q hq test
  refine ⟨e, ⟨hom,sur,hgen,?_,hproj,?_⟩, fun t ht =>
    LinearMap.ext fun x => hq ((ht.2.2.2.2.1 x).trans (hproj x).symm)⟩
  · have eq := hgen i
    rw [ha, hb, map_smul] at eq
    exact smul_right_injective P hc eq
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hproj, ← map_zero q, hq.eq_iff]

theorem full_descent (ha : C.Strong) (hb : E.Strong) (hq : Function.Injective E.projection) :
    C.FullDescent E := by
  have hn : (k.val+1+N)/(N*k.val*1) ≠ 0 :=
    div_ne_zero k.property.2 (mul_ne_zero (mul_ne_zero card_ne (regular_level k.property.1))
      one_ne_zero)
  exact descend C.algebra E.algebra C.generator E.generator
    (cyclic_of_strong _ _ ha) (cyclic_of_strong _ _ hb) C.projection E.projection hq
    (C.projected_act_eq E (spin (n := n + 1))) 0 hn C.generator_zero E.generator_zero

theorem covers_of_map (q : V →ₗ[ℂ] U) (hv : q C.Z.vacuum = E.Z.vacuum)
    (hc : ∀ m a x, q (C.A.op m a x) = E.A.op m a (q x))
    (hgr : ∀ i x, x ∈ C.Z.grading i → q x ∈ E.Z.grading i) (hs : Function.Surjective q)
    (hm : ∀ x m y, q.rTensor H (mode ((ambient C.Z W).Y x) m y) =
      mode ((ambient E.Z W).Y (q.rTensor H x)) m (q.rTensor H y))
    (hg : NegativeGenerated C.A) (hg' : NegativeGenerated E.A)
    (hp : 0 < (k.val + 1 + N).re) : C.Covers E :=
  lift_projection C.Z W C.A B E.Z E.A q hv hc C.nonzero E.nonzero hgr hs hm
    (C.energy_control hg hp) (E.energy_control hg' hp)

end

local notation "N" => (Fintype.card I : ℂ)

theorem universal_covers (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) :
    (universalFactor k).Covers (simpleFactor k) :=
  covers_of_map (universalFactor k) (simpleFactor k)
    (simpleProjection D k.val (regular_shift k.property.1)) rfl
    (fun m a x => (simple_modes D k.val (regular_shift k.property.1) m a x).symm)
    (fun _ _ hx => SimpleQuot.maxQuotientVOA_mkQ_grading
      (affineVOA D k.val (regular_shift k.property.1)) hx)
    (maxIdeal D k.val (regular_shift k.property.1)).mkQ_surjective
    (Sl2DiagonalQuotient.tensor_mode (affineVOA D k.val (regular_shift k.property.1)) W)
    (universal_generated k.val) (simple_generated k.val (regular_shift k.property.1)) hp

theorem simple_strong (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) :
    (simpleFactor k).Strong :=
  Free.strong_target _ _ (universal_free k hp) (simple_projection_injective k)
    (universal_covers k hp)

theorem positive_descent (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) :
    (universalFactor k).FullDescent (simpleFactor k) :=
  full_descent _ _ (Free.strong _ (universal_free k hp)) (simple_strong k hp)
    (simple_projection_injective k)

section
variable {k : TraceLevel n} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (C : TraceFactor n k V)

theorem free_of_complete (h : ∀ d, C.Complete d) : C.Free :=
  ⟨fun d => (h d).count, fun d => (h d).basis⟩

theorem strong_of_free (h : C.Free) : C.Strong := Free.strong C h

end

private theorem complete_other (k : TraceLevel n) (hp : ¬ 0 < (k.val + 1 + N).re) :
    ∀ d, Both k d := by
  apply left_half_plane
  simp only [Complex.add_re, Complex.one_re] at hp ⊢
  linarith

/-- On the entire domain of the normalized recursion and both Sugawara
vectors, the universal coset has the free character and arbitrary ordered bases. -/
theorem universal_basis (k : TraceLevel n) : (universalFactor k).Free := by
  by_cases hp : 0 < (k.val + 1 + N).re
  · exact universal_free k hp
  exact free_of_complete _ (fun d => (complete_other k hp d).1)

theorem universal_generation (k : TraceLevel n) : (universalFactor k).Strong :=
  strong_of_free _ (universal_basis k)

/-- Strong generation of the full diagonal kernel with simple first factor. -/
theorem simple_generation (k : TraceLevel n) : (simpleFactor k).Strong := by
  by_cases hp : 0 < (k.val + 1 + N).re
  · exact simple_strong k hp
  exact strong_of_free _ (free_of_complete _ (fun d => (complete_other k hp d).2))

/-- The full projection-kernel presentation, with no spectral exclusion. -/
theorem quotient (k : TraceLevel n) :
    (universalFactor k).FullDescent (simpleFactor k) :=
  full_descent _ _ (universal_generation k) (simple_generation k)
    (simple_projection_injective k)

/-- Every ordering of the universal basis gives a spanning family in the image. -/
def OrderedSpan {k : TraceLevel n} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (C : TraceFactor n k V) : Prop :=
  ∀ w : ∀ d, Ordering n d, Submodule.span ℂ (Set.range
    (fun i : Σ d, TraceParts n d => C.word (w i.1 i.2).val)) = ⊤

theorem simple_ordered_span (k : TraceLevel n) : (simpleFactor k).OrderedSpan := by
  by_cases hp : 0 < (k.val + 1 + N).re
  · exact Free.span_target _ _ (universal_basis k) (simple_projection_injective k)
      (universal_covers k hp)
  exact Free.span_target (simpleFactor k) (simpleFactor k)
    (free_of_complete _ (fun d => (complete_other k hp d).2)) (simple_projection_injective k)
    (fun y => ⟨y,rfl⟩)

section
variable {k : TraceLevel n} {V U : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] (C : TraceFactor n k V) (E : TraceFactor n k U)

private theorem test_sum {M R α : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup R] [Module ℂ R] (f : M →ₗ[ℂ] R) (hf : Function.Injective f)
    (x : α → M) (y : α → R) (he : ∀ i, f (x i) = y i) (s : Finset α) (c : α → ℂ) :
    (∑ i ∈ s, c i • x i) = 0 ↔ (∑ i ∈ s, c i • y i) = 0 := by
  have e : f (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • y i := by
    simp only [map_sum, map_smul, he]
  rw [← e, ← map_zero f, hf.eq_iff]

/-- Test any finite linear combination of creation words using only the
first vacuum coefficients computed in a different first factor. -/
theorem relation_iff (hq : Function.Injective E.projection) {α : Type*}
    (s : Finset α) (c : α → ℂ) (w : α → List (Fin (n + 1) × ℕ)) :
    (∑ i ∈ s, c i • E.word (w i)) = 0 ↔
    (∑ i ∈ s, c i • C.projection (C.word (w i))) = 0 :=
  test_sum E.projection hq (fun i => E.word (w i))
    (fun i => C.projection (C.word (w i))) (fun i => E.projected_word_eq C (w i)) s c

end

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
