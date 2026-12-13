/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceIdeal
import VOA.Examples.CurrentIdealClasses
import VOA.Examples.TraceAdmissible

/-!
# A character bound from one affine ideal generator

If the first affine vacuum ideal is generated in grade b with charge
a times a root, its diagonal null space in grade b + a² + t has
dimension at most the rank-(N−1) oscillator coefficient at t.
No Casimir exclusions at intermediate grades are needed.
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
variable {k : TraceLevel n} {b a d : ℕ} {i j : Fin (n + 2)}
local notation "V" => Vacuum D (Subtype.val k)
local notation "C" => universalFactor k
local notation "π₁" =>
  simpleProjection D (Subtype.val k) (regular_shift (And.left (Subtype.property k)))

/-- OPEN input: no instance is constructed in this library, at any level.
A hypothesis entirely in the affine vacuum, with the sign of the
weight chosen so that the opposite lattice ground is rootGround i j a.
For admissible levels the literature note cites Kac–Wakimoto, Corollary 1,
and Arakawa, Proposition 6.14, for a vector of this kind. That result
is not formalized here. -/
structure RootGenerator (k : TraceLevel n) (s : Vacuum D k.val) (b a : ℕ) (i j : I) : Prop where
  distinct : i ≠ j
  grade : s ∈ (universalFactor k).Z.toPreVertexAlgebra.toSuper.grading b
  charge : ∀ l, (universalFactor k).A.op 0 (axis l) s = -(rootCharge i j a l : ℂ) • s
  generates : CurrentGenerator (universalFactor k).Z (universalFactor k).A
    (maxGradedIdeal (universalFactor k).Z) s

variable (hp : 0 < (k.val + 1 + (Fintype.card (Fin (n + 2)) : ℂ)).re)
  {s : Vacuum (data (Fin (n + 2))) k.val} (g : RootGenerator k s b a i j)

theorem RootGenerator.kernel (g : RootGenerator k s b a i j) :
    CurrentGenerator (C).Z (C).A (LinearMap.ker π₁) s := by
  unfold simpleProjection
  rw [Submodule.ker_mkQ]
  exact g.generates

include hp in
theorem tensor_null {y : ((C).A.tensor B).invariants} (hy : y ∈ maxGradedIdeal (C).algebra) :
    (π₁).rTensor H y.val = 0 :=
  tensor_kills_null C (simpleFactor k) π₁ rfl
    (fun m a x => (simple_modes D k.val (regular_shift k.property.1) m a x).symm)
    (fun _ _ h => SimpleQuot.maxQuotientVOA_mkQ_grading
      (affineVOA D k.val (regular_shift k.property.1)) h)
    (simple_projection_injective k) (universal_null_tests k hp) hy

section
variable {M U : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
  (A : TraceFactor n k M)

/-- Dimension of the degree-d part of the maximal graded ideal. -/
def nullDim {P : Type} [AddCommGroup P] [Module ℂ P] (Z : VertexOperatorAlgebra P)
    (d : ℕ) : ℕ := Module.finrank ℂ (nullSpace Z d)

include hp in
private theorem rank_aux (hg : NegativeGenerated A.A)
    (p : M →ₗ[ℂ] U) (hsur : Function.Surjective p)
    {u : M} (hu : CurrentGenerator A.Z A.A (LinearMap.ker p) u)
    (hw : ∀ l, A.A.op 0 (axis l) u = -(rootCharge i j a l : ℂ) • u)
    (hb : u ∈ A.Z.toPreVertexAlgebra.toSuper.grading b) (d : ℕ)
    {K : Type} [AddCommGroup K] [Module ℂ K] (Z : VertexOperatorAlgebra K)
    (f : K →ₗ[ℂ] M ⊗[ℂ] H) (hf : Function.Injective f)
    (ht : ∀ x ∈ maxGradedIdeal Z, p.rTensor H (f x) = 0)
    (hgr : ∀ x ∈ Z.grading d, f x ∈ piece (ambient A.Z W) (A.A.tensor B) d) :
    nullDim Z d ≤
      Module.finrank ℂ (sector W B (rootCharge i j a) ((d : ℤ) - b)) := by
  exact kernel_rank (d := d) (b := b) A.Z W A.A B (A.energy_control hg hp)
    p hsur hu (w := rootCharge i j a) hw
    (integral_of_generated B (simple_generated 1 (levelOne_shift I))) simple_cartan_model
    hb ((f.comp (Z.grading d).subtype).comp (nullSpace Z d).subtype)
    ((hf.comp (Z.grading d).subtype_injective).comp (nullSpace Z d).subtype_injective)
    (fun x => ht x.val.val x.property) (fun x => hgr x.val.val x.val.property)

include hp in
theorem rank_of_current_generator (hg : NegativeGenerated A.A)
    (p : M →ₗ[ℂ] U) (hsur : Function.Surjective p)
    (ht : ∀ y : (A.A.tensor B).invariants, y ∈ maxGradedIdeal A.algebra → p.rTensor H y.val = 0)
    {u : M} (hu : CurrentGenerator A.Z A.A (LinearMap.ker p) u)
    (hw : ∀ l, A.A.op 0 (axis l) u = -(rootCharge i j a l : ℂ) • u)
    (hb : u ∈ A.Z.toPreVertexAlgebra.toSuper.grading b) (d : ℕ) :
    nullDim A.algebra d ≤
      Module.finrank ℂ (sector W B (rootCharge i j a) ((d : ℤ) - b)) := by
  exact rank_aux (a := a) (b := b) (i := i) (j := j) hp A hg p hsur hu hw hb d
    A.algebra (A.A.tensor B).invariants.subtype (A.A.tensor B).invariants.subtype_injective
    ht (fun x hx => (A.toPiece d ⟨x,hx⟩).property)

theorem null_zero_of_bound {P : Type} [AddCommGroup P] [Module ℂ P]
    (Z : VertexOperatorAlgebra P) (h : nullDim Z d = 0)
    {x : Z.grading d} (hx : x ∈ nullSpace Z d) : x = 0 := by
  let := Z.finrank d
  exact (Submodule.finrank_eq_zero.mp h).le hx

theorem injective_of_null_zero (ht : A.NullTests)
    (hz : ∀ x : A.algebra.grading d, x ∈ nullSpace A.algebra d → x = 0) :
    Function.Injective (A.toSinglets d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact hz x (ht.1.le (LinearMap.mem_ker.mpr (congrArg Subtype.val hx)))

open PowerSeries QSeries QSeries.JTP in
/-- All three bounds from a single estimate by a charge sector. -/
theorem sector_estimates {r : ℕ} {P : Type} [AddCommGroup P] [Module ℂ P]
    (Z : VertexOperatorAlgebra P)
    (Y : VacuumCurrents (form (Fin (r + 2))) 1 Z.vacuum) (model : CartanModel Z Y)
    {i j : Fin (r + 2)} (hne : i ≠ j) (dims : ℕ → ℕ)
    (h : ∀ d : ℕ, dims d ≤ Module.finrank ℂ (sector Z Y (rootCharge i j a) ((d : ℤ) - b))) :
    (∀ d, d < b + a ^ 2 → dims d = 0) ∧ dims (b + a ^ 2) ≤ 1 ∧
    (∀ t : ℕ, (dims (b + a ^ 2 + t) : ℤ) ≤
      coeff t (reciprocalEuler ^ (r + 1) : PowerSeries ℤ)) := by
  have sum : ∑ l, rootCharge i j a l = 0 := by
    simp [rootCharge,root,Pi.single_apply,mul_sub,Finset.sum_sub_distrib]
  have eq : (a : ℤ)^2 = groundEnergy (rootCharge i j a) := (charge_energy hne a).symm
  refine ⟨?_,(h _).trans ?_,?_⟩
  · intro d hd
    by_contra hn
    obtain ⟨y,hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      ((Nat.pos_of_ne_zero hn).trans_le (h d))
    apply hy
    apply Subtype.ext
    apply model.below y.property
    rw [← eq,← Nat.cast_pow]
    omega
  · rw [Nat.cast_add,Nat.cast_pow,add_sub_cancel_left,eq]
    exact (model.ground _ sum).le
  intro t
  have he := h (b + a ^ 2 + t)
  have e : (↑(b + a ^ 2 + t : ℕ) : ℤ) - b = groundEnergy (rootCharge i j a) + t := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_pow,add_assoc,add_sub_cancel_left,eq]
  rw [e] at he
  exact (Int.ofNat_le.mpr he).trans_eq (model.sector_dimension _ sum t)

open PowerSeries QSeries QSeries.JTP in
def Estimates (b a : ℕ) : Prop :=
  (∀ d : ℕ, d < b + a ^ 2 → nullDim A.algebra d = 0) ∧
  nullDim A.algebra (b + a ^ 2) ≤ 1 ∧
  (∀ t : ℕ, (nullDim A.algebra (b + a ^ 2 + t) : ℤ) ≤
    coeff t (reciprocalEuler ^ (n+1) : PowerSeries ℤ))

include hp in
theorem estimates_of_current_generator (hg : NegativeGenerated A.A)
    (p : M →ₗ[ℂ] U) (hsur : Function.Surjective p)
    (ht : ∀ y : (A.A.tensor B).invariants, y ∈ maxGradedIdeal A.algebra → p.rTensor H y.val = 0)
    {u : M} (hu : CurrentGenerator A.Z A.A (LinearMap.ker p) u)
    (hw : ∀ l, A.A.op 0 (axis l) u = -(rootCharge i j a l : ℂ) • u)
    (hb : u ∈ A.Z.toPreVertexAlgebra.toSuper.grading b) (hne : i ≠ j) :
    A.Estimates b a :=
  sector_estimates (b := b) (a := a) (r := n) W B simple_cartan_model hne
    (fun d => nullDim A.algebra d)
    (rank_of_current_generator (a := a) (b := b) (i := i) (j := j) hp A hg p hsur ht hu hw hb)

theorem Estimates.lower (h : A.Estimates b a) {x : A.algebra.grading d}
    (hx : x ∈ nullSpace A.algebra d) (hn : x ≠ 0) : b + a ^ 2 ≤ d :=
  le_of_not_gt fun hd => hn (null_zero_of_bound (d := d) (x := x) A.algebra (h.1 d hd) hx)

private theorem Estimates.injective (h : A.Estimates b a) (hn : A.NullTests)
    (hd : d < b + a ^ 2) : Function.Injective (A.toSinglets d) :=
  injective_of_null_zero A hn
    (fun x hx => null_zero_of_bound (x := x) (d := d) A.algebra (h.1 d hd) hx)

private theorem injective_of_projection (h : Function.Injective A.projection) (d : ℕ) :
    Function.Injective (A.toSinglets d) := by
  intro x y e
  exact Subtype.ext (h (congrArg Subtype.val e))

end

include hp g in
theorem root_estimates : (C).Estimates b a :=
  estimates_of_current_generator (i := i) (j := j) (a := a) (b := b) hp C
    (universal_generated k.val) π₁
    (maxIdeal D k.val (regular_shift k.property.1)).mkQ_surjective
    (fun y hy => tensor_null hp (y := y) hy) (u := s) g.kernel g.charge g.grade g.distinct

include hp g in
theorem root_basis (hd : d < b + a ^ 2) : Both k d := by
  have hu := Estimates.injective C (root_estimates hp g) (universal_null_tests k hp) hd
  have hs := injective_of_projection (simpleFactor k) (simple_projection_injective k) d
  exact ⟨transfer_of_injective C C hu hu (universal_graded_independent k),
    transfer_of_injective C (simpleFactor k) hu hs (universal_graded_independent k)⟩

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
