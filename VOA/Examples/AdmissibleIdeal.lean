/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TracePrincipalLift
import VOA.Examples.TracePresentation
import VOA.Examples.TraceIdealBounds

/-!
# A criterion for one relation at admissible levels

There are two inputs: an affine vacuum ideal generator, and recovery
of this generator as a coefficient after projection in one finite grade.
The conclusion concerns every grade of the diagonal coset.

Both inputs are OPEN: `RootGenerator` and `GroundTest` are not
instantiated in this library, at any level, so `admissible_presentation`
is a conditional statement with no instance here. For r = 1 its
conclusion is proved without them in `admissible_presentation_one`.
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

/-- Finite part of the shifted affine Weyl orbit of the vacuum.
The translation belongs to the root lattice and is nonzero. -/
def LinkedTranslation (p : ℕ) (w : I → ℤ) : Prop :=
  ∃ (σ : Equiv.Perm I) (t : I → ℤ), ∑ l, t l = 0 ∧ t ≠ 0 ∧
    ∀ l, w l = (l.val : ℤ) - (σ l).val + p * t l

private theorem translation_signs {t : I → ℤ} (ht : ∑ l, t l = 0) (hne : t ≠ 0) :
    (∃ l, 0 < t l) ∧ (∃ l, t l < 0) := by
  constructor
  · by_contra! h
    exact hne (funext fun l =>
      (Finset.sum_eq_zero_iff_of_nonpos (fun x _ => h x)).mp ht l (Finset.mem_univ _))
  · by_contra! h
    exact hne (funext fun l =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => h x)).mp ht l (Finset.mem_univ _))

/-- At least one coordinate is at least a, and one is at most −a.
This implies a bound on the full level-one lattice energy. -/
theorem LinkedTranslation.energy {p : ℕ} (hp : n + 2 ≤ p)
    {w : I → ℤ} (h : LinkedTranslation p w) :
    (↑(p - (n + 1) : ℕ) : ℤ) ^ 2 ≤ normSq w / 2 := by
  obtain ⟨σ,t,ht,hne,hw⟩ := h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := translation_signs ht hne
  have hij : i ≠ j := by rintro rfl; omega
  let u : ℤ := ↑(p - (n + 1) : ℕ)
  have hu : 0 ≤ u := Int.natCast_nonneg _
  have hi' : u ≤ w i := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ t i by omega) (Int.natCast_nonneg p)
    rw [hw]
    unfold u
    omega
  have hj' : u ≤ -w j := by
    have := mul_le_mul_of_nonneg_left (show t j ≤ (-1 : ℤ) by omega) (Int.natCast_nonneg p)
    rw [hw]
    unfold u
    omega
  have h2 : (w i) ^ 2 + (w j) ^ 2 ≤ normSq w := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset I)) (f := fun l => (w l) ^ 2)
      (fun l _ _ => sq_nonneg _)
    simpa [normSq,hij] using hsum
  have h3 := pow_le_pow_left₀ hu hi' 2
  have h4 := pow_le_pow_left₀ hu hj' 2
  rw [neg_sq] at h4
  change u ^ 2 ≤ _
  omega

/-- A linked weight cannot occur above left grade b in total degree b+a². -/
theorem LinkedTranslation.initial {p b q : ℕ} (hp : n + 2 ≤ p)
    {w : I → ℤ} (h : LinkedTranslation p w) (hq : b ≤ q)
    (hr : normSq w / 2 ≤ (b : ℤ) + (↑(p - (n + 1) : ℕ) : ℤ) ^ 2 - q) :
    q = b := by
  have := h.energy hp
  omega

namespace TraceFactor
open VacuumMoments
variable {k : TraceLevel n} {b a : ℕ} {i j : Fin (n + 2)}
local notation "C" => universalFactor k
local notation "π₁" =>
  simpleProjection D (Subtype.val k) (regular_shift (And.left (Subtype.property k)))
variable {s : Vacuum (data (Fin (n + 2))) k.val}

/-- The usual vertex-ideal formulation of the affine input suffices. -/
theorem RootGenerator.of_primary (hij : i ≠ j)
    (hb : s ∈ (C).Z.toPreVertexAlgebra.toSuper.grading b)
    (hw : ∀ l, (C).A.op 0 (axis l) s = -(rootCharge i j a l : ℂ) • s)
    (hs : ∀ m : ℤ, 0 < m → ∀ x, (C).A.op m x s = 0)
    (hj : maxGradedIdeal (C).Z = FieldImage.span ((C).Z.Y s)) :
    RootGenerator k s b a i j := by
  refine ⟨hij,hb,hw,generator_of_primary (C).Z (C).A ?_ hs hj⟩
  intro S hS
  apply (universal_cyclic D k.val (regular_shift k.property.1)).isIdeal
  intro x m y hy
  change modes (affineVOA D k.val (regular_shift k.property.1)) (currentState D k.val) m x y ∈ S
  erw [universal_modes D k.val (regular_shift k.property.1)]
  exact hS m x y hy

/-- OPEN input: not established in this library, at any level, and not
taken from the literature. A one-grade test. The ground lift is
determined by diagonal energy and the two tensor factors before
computing any coset modes. -/
def GroundTest (k : TraceLevel n) (s : Vacuum D k.val) (a : ℕ) (i j : I)
    (hp : 0 < (k.val + 1 + N).re) : Prop :=
  s ≠ 0 ∧ (universalFactor k).Recovers s i j a (universal_generated k.val) hp

/-- Conditional assembly: both hypotheses are OPEN inputs. -/
theorem presentation_of_ground (hp : 0 < (k.val + 1 + N).re)
    (g : RootGenerator k s b a i j) (ht : GroundTest k s a i j hp) :
    (C).PresentationAt (simpleFactor k) (b + a ^ 2) := by
  have hn := universal_null_tests k hp
  have hx := groundLift_null C (simpleFactor k) (universal_generated k.val) hp
    (i := i) (j := j) (a := a) (s := s) π₁ rfl
    (fun m a x => (simple_modes D k.val (regular_shift k.property.1) m a x).symm)
    (fun _ _ hy => SimpleQuot.maxQuotientVOA_mkQ_grading
      (affineVOA D k.val (regular_shift k.property.1)) hy)
    (Sl2DiagonalQuotient.tensor_mode (affineVOA D k.val (regular_shift k.property.1)) W)
    (simple_generated k.val (regular_shift k.property.1)) hn (LinearMap.mem_ker.mp g.kernel.1)
  have hgen := groundLift_principal C (universal_generated k.val) hp π₁
    (maxIdeal D k.val (regular_shift k.property.1)).mkQ_surjective
    (fun _ hy => tensor_null hp hy) g.kernel ht.2 hx
  have hne := groundLift_nonzero C (universal_generated k.val) hp ht.1 ht.2
  exact presentation_at C (simpleFactor k) hn (universal_basis k) (quotient k)
    (simple_coset k hp) (fun _ hd => root_basis hp g hd)
    (fun _ x hy hne => Estimates.lower C (root_estimates hp g) (x := x) hy hne)
    (root_estimates hp g).2.1
    (x := ⟨_, groundLift_grade C (universal_generated k.val) hp
      (i := i) (j := j) (a := a) g.grade⟩)
    (fun e => hne (congrArg Subtype.val e)) hx hgen

variable {p r : ℕ}

theorem fractional_shift (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    0 < ((fractionalLevel n p r hp hr hc).val + 1 + N).re := by
  have hn : 0 < p := by omega
  simp only [fractionalLevel,Fintype.card_fin]
  rw [add_right_comm, sub_add_cancel]
  simp only [Complex.add_re,Complex.div_natCast_re,Complex.natCast_re,Complex.one_re]
  positivity

/-- Conditional on the OPEN inputs `RootGenerator` and `GroundTest`, which
are not instantiated in this library. For N = n + 2, the expected
exponent is a = p − N + 1. The affine grade ar and opposite lattice
energy a² add to a(a+r). -/
theorem admissible_presentation (hp : n + 2 < p) (hr : 0 < r) (hc : Nat.Coprime p r) :
    let k := fractionalLevel n p r hp hr hc
    let a := p - (n + 1)
    ∀ (s : Vacuum D k.val) (i j : I),
      RootGenerator k s (a * r) a i j →
      GroundTest k s a i j (fractional_shift hp hr hc) →
      (universalFactor k).PresentationAt (simpleFactor k) (a * (a + r)) := by
  intro k a s i j g ht
  rw [show a * (a + r) = a * r + a ^ 2 by ring]
  exact presentation_of_ground (fractional_shift hp hr hc) g ht

/-- For r = 1 the conclusion of `admissible_presentation` holds without
`RootGenerator` and `GroundTest`, by the integral theorem. -/
theorem admissible_presentation_one (hp : n + 2 < p) :
    let k := fractionalLevel n p 1 hp Nat.one_pos (Nat.coprime_one_right p)
    let a := p - (n + 1)
    (universalFactor k).PresentationAt (simpleFactor k) (a * (a + 1)) := by
  intro k a
  have hk : k.val = ((p - (n + 2) : ℕ) : ℂ) := by
    change (p : ℂ) / ((1 : ℕ) : ℂ) - (↑(n + 2 : ℕ) : ℂ) = _
    rw [Nat.cast_one, div_one, Nat.cast_sub hp.le]
  have h := presentation_at_integral hk
  have e : (p - (n + 2) + 1) * (p - (n + 2) + 2) = a * (a + 1) := by
    have ha : p - (n + 2) + 1 = a := by omega
    rw [show p - (n + 2) + 2 = p - (n + 2) + 1 + 1 from rfl, ha]
  rwa [e] at h

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
