/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TracePositiveDescent
import VOA.Examples.Sl2CosetSimplicity
import VOA.Core.MomentQuotient

/-!
# Simplicity and the maximal ideal for diagonal type A cosets

Locality and a nonzero first vacuum coefficient give access to the
tensor vacuum. Splitting by diagonal energy restricts that calculation
to products in the coset. This identifies the full projection kernel
with the maximal graded ideal.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl Sl2SemiInfinite Sl2CosetConcrete
open Module (End)
open scoped TensorProduct
noncomputable section

open DiagonalProjection VacuumMoments QuotVOA

section
variable {n : ℕ} [Nontrivial (Fin n)] [NeZero n]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ}
  (U : SuperVertexAlgebra M) (A : VacuumCurrents (form (Fin n)) k U.vacuum)
  (H : TranslationCovariant U) (he : ∀ x, x ∈ U.parity 0) (hr : Realized U A)
  (h : CurrentEnergy U A (sugawaraEnergy U A))
local notation "D" => data (Fin n)
local notation "E" => sugawaraEnergy U A

include h in
theorem energy_split (x : M) :
    ∃ u ∈ A.invariants, ∃ z, x = u + E z := by
  let Q := (LinearMap.range E).mkQ
  have zero (v : M) : Q (E v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩
  obtain ⟨u,hu,e⟩ := h.lift Q (fun a _ => zero a) (zero x)
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq (LinearMap.range E)).mp e.symm
  exact ⟨u,hu,z,by rw [hz, add_sub_cancel]⟩

omit [NeZero n] in
include H he hr in
theorem commutes_energy {x : M} (hx : x ∈ A.invariants) (m : ℤ) (y : M) :
    E (mode (U.Y x) m y) = mode (U.Y x) m (E y) := by
  have e := H.mode_commutator_bound (he (sugawara D A)) (he x) 0
    (fun j _ => sugawara_zero D U H he A hr hx j (Int.natCast_nonneg j)) 1 m
  simp only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty, sub_eq_zero] at e
  exact congrArg (fun f : End ℂ M => f y) e

include H he hr h in
/-- Restrict an ambient field-image computation to invariant states. -/
theorem invariant_from_image (Z : VertexOperatorAlgebra A.invariants)
    (hm : ∀ x m y, (Z.smul x m y).val = mode (U.Y x.val) m y.val)
    {x y : A.invariants} (hx : y.val ∈ FieldImage.span (U.Y x.val))
    (P : Submodule ℂ A.invariants) (hp : Z.IsIdeal P) (hxp : x ∈ P) :
    y ∈ P := by
  have hs : FieldImage.span (U.Y x.val) ≤
      P.map A.invariants.subtype ⊔ LinearMap.range E := by
    apply iSup_le
    rintro m _ ⟨y,rfl⟩
    obtain ⟨u,hu,z,rfl⟩ := energy_split U A h y
    have e : U.Y x.val m = mode (U.Y x.val) (-m-1) := by
      rw [mode_apply, show -(-m-1)-1 = m by omega]
    rw [map_add, e]
    apply Submodule.add_mem_sup
    · exact ⟨_,absorbsLeft_of_isIdeal hp x ⟨u,hu⟩ (-m-1) hxp,hm _ _ _⟩
    exact ⟨_, commutes_energy U A H he hr x.property (-m-1) z⟩
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp (hs hx)
  have hz : E z ∈ A.invariants := by
    rw [eq_sub_of_add_eq' e]
    exact A.invariants.sub_mem y.property u.property
  rw [h.square_zero z (h.vanishes _ hz), add_zero] at e
  exact (show u = y from Subtype.ext e) ▸ hu

include H he hr h in
theorem vacuum_from_image (Z : VertexOperatorAlgebra A.invariants)
    (hv : Z.vacuum.val = U.vacuum)
    (hm : ∀ x m y, (Z.smul x m y).val = mode (U.Y x.val) m y.val)
    {x : A.invariants} (hx : U.vacuum ∈ FieldImage.span (U.Y x.val))
    (P : Submodule ℂ A.invariants) (hp : Z.IsIdeal P) (hxp : x ∈ P) :
    Z.vacuum ∈ P := by
  apply invariant_from_image U A H he hr h Z hm _ P hp hxp
  rwa [hv]

include H he hr h in
theorem simple_of_image (Z : VertexOperatorAlgebra A.invariants)
    (hv : Z.vacuum.val = U.vacuum)
    (hm : ∀ x m y, (Z.smul x m y).val = mode (U.Y x.val) m y.val)
    (hn : Z.vacuum ≠ 0)
    (ht : ∀ x : A.invariants, x ≠ 0 → U.vacuum ∈ FieldImage.span (U.Y x.val)) :
    Z.IsSimple := by
  constructor
  · intro e
    have hz : Z.vacuum ∈ (⊤ : Submodule ℂ A.invariants) := Submodule.mem_top
    rw [e, Submodule.mem_bot] at hz
    exact hn hz
  intro P hp
  by_cases e : P = ⊥
  · exact Or.inl e
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  exact Or.inr (eq_top_of_vacuum_mem hp
    (vacuum_from_image U A H he hr h Z hv hm (ht x hne) P hp hx))

end

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "N" => (Fintype.card I : ℂ)

namespace TraceFactor

section
variable {k : TraceLevel n} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (C : TraceFactor n k V)

theorem simple_of_projection (hg : NegativeGenerated C.A)
    (hp : 0 < (k.val + 1 + N).re) (hi : Function.Injective C.projection) :
    C.algebra.IsSimple := by
  refine simple_of_image (ambient C.Z W) (C.A.tensor B) (ambient_translation C.Z W)
    (ambient_even C.Z W) (tensor_realized C.Z W C.A B C.real
      (simple_realized D 1 (levelOne_shift I))) (C.energy_control hg hp)
    C.algebra rfl (fun _ _ _ => rfl) C.vacuum_ne_zero ?_
  intro x hx
  exact Sl2CosetSimplicity.tensor_vacuum C.Z W C.nonzero (simpleVOA_isSimple D 1
    (levelOne_shift I)) (x := x.val) (fun he => hx (hi (he.trans (map_zero C.projection).symm)))

end

/-- Simplicity of the actual current kernel, including all positive integral levels. -/
theorem simple_coset (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) :
    (simpleFactor k).algebra.IsSimple :=
  simple_of_projection _ (simple_generated k.val (regular_shift k.property.1)) hp
    (simple_projection_injective k)

section
variable {k : TraceLevel n} {V U : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] (C : TraceFactor n k V) (E : TraceFactor n k U)

/-- Two tests for membership of the maximal graded ideal. -/
def NullTests : Prop :=
  LinearMap.ker C.projection = maxGradedIdeal C.algebra ∧
    LinearMap.ker (probe C.algebra C.generator C.vacuum_ne_zero) = LinearMap.ker C.projection

private theorem kernel_aux {M P R S : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup R] [Module ℂ R]
    (Z : VertexOperatorAlgebra M) (T : VertexOperatorAlgebra P) (p : M →ₗ[ℂ] R)
    (g : S → M) (hz : Z.vacuum ≠ 0) (ht : T.IsSimple)
    (hc : Cyclic Z g)
    (h : ∃ f : M →ₗ[ℂ] P, IsVOAHom Z T f ∧ Function.Surjective f ∧
      LinearMap.ker f = LinearMap.ker p) :
    LinearMap.ker p = maxGradedIdeal Z ∧
      LinearMap.ker (probe Z g hz) = LinearMap.ker p := by
  obtain ⟨f,hf,hs,he⟩ := h
  have e := he.symm.trans (hf.ker_eq_maxGradedIdeal hs ht)
  exact ⟨e, (ker_probe_eq_maxGradedIdeal hz hc.quotient).trans e.symm⟩

theorem null_tests (hg : C.Strong) (he : E.algebra.IsSimple) (h : C.FullDescent E) :
    C.NullTests :=
  kernel_aux C.algebra E.algebra C.projection C.generator C.vacuum_ne_zero he
    (cyclic_of_strong _ _ hg) (h.exists.imp fun _ hf => ⟨hf.1,hf.2.1,hf.2.2.2.2.2⟩)

end

theorem universal_null_tests (k : TraceLevel n) (hp : 0 < (k.val + 1 + N).re) :
    (universalFactor k).NullTests :=
  null_tests _ _ (universal_generation k) (simple_coset k hp) (quotient k)

/-- All positive real parts, with no extra regularity or genericity assumptions. -/
theorem positive_model (r : ℕ) (z : ℂ) (hz : 0 < z.re) :
    let k := positiveLevel r z hz
    (universalFactor k).Free ∧ (simpleFactor k).Strong ∧
      (simpleFactor k).algebra.IsSimple ∧
      (universalFactor k).FullDescent (simpleFactor k) ∧ (universalFactor k).NullTests := by
  let k := positiveLevel r z hz
  have hp : 0 < (k.val + 1 + (Fintype.card (Fin (r + 2)) : ℂ)).re := by
    change 0 < (z + 1 + (Fintype.card (Fin (r + 2)) : ℂ)).re
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
    positivity
  exact ⟨universal_basis k, simple_generation k, simple_coset k hp, quotient k,
    universal_null_tests k hp⟩

end TraceFactor

end
end VOA.AffineGeneral.MatrixCurrent
