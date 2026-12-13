/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2SemiInfiniteNormalOrder
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Leading symbols for normally ordered products

A state can be assigned a symbol at a given filtration bound. Increasing
the bound by one gives zero. An even field has a power series of symbols
if every coefficient acts on these symbols by multiplication, with the
singular modes acting by zero at the specified bound.
-/

namespace VOA

open Sl2SemiInfinite
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {R : Type*} [CommRing R] [Algebra ℂ R]

/-- A linear symbol assignment at each filtration bound. -/
structure LeadingSymbol (V R : Type*) [AddCommGroup V] [Module ℂ V]
    [CommRing R] [Algebra ℂ R] where
  has : ℕ → V → R → Prop
  zero : ∀ d, has d 0 0
  add : ∀ {d x y p q}, has d x p → has d y q → has d (x + y) (p + q)
  smul : ∀ c : ℂ, ∀ {d x p}, has d x p → has d (c • x) (c • p)
  raise : ∀ {d x p}, has d x p → has (d + 1) x 0
  vanish : ∀ {d p}, has d 0 p → p = 0

namespace LeadingSymbol
variable (S : LeadingSymbol V R) {a b d : ℕ} {x y : V} {p q : R}

theorem sum {ι : Type*} (s : Finset ι) {f : ι → V} {g : ι → R}
    (h : ∀ i ∈ s, S.has d (f i) (g i)) :
    S.has d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact S.add (h _ (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem weaken (h : S.has a x p) (e : a < b) : S.has b x 0 := by
  induction b, e using Nat.le_induction with
  | base => exact S.raise h
  | succ _ _ ih => exact S.raise ih

theorem independent {ι : Type*} {f : ι → V} {g : ι → R} {w : ι → ℕ}
    (h : ∀ i, S.has (w i) (f i) (g i)) (hg : LinearIndependent ℂ g) :
    LinearIndependent ℂ f := by
  classical
  rw [linearIndependent_iff']
  intro s c he i hi
  by_contra hne
  let t := s.filter fun j => c j ≠ 0
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image t w ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  let r := fun l => if w l = w j then c l else 0
  have top : S.has (w j) (∑ l ∈ s, c l • f l) (∑ l ∈ s, r l • g l) := by
    apply S.sum
    intro l hl
    by_cases hc : c l = 0
    · simpa [r, hc] using S.zero (w j)
    rcases (hmax l (Finset.mem_filter.mpr ⟨hl, hc⟩)).eq_or_lt with e | e
    · simpa [r, e] using S.smul (c l) (h l)
    · simpa [r, e.ne] using S.weaken (S.smul (c l) (h l)) e
  rw [he] at top
  have e := linearIndependent_iff'.mp hg s r (S.vanish top) j (Finset.mem_filter.mp hj).1
  exact (Finset.mem_filter.mp hj).2 (by simpa [r] using e)

/-- Index the power series in the same convention as formal distributions. -/
def seriesCoeff (f : PowerSeries R) (i : ℤ) : R :=
  if 0 ≤ i then PowerSeries.coeff i.toNat f else 0

/-- Field coefficients act with this symbol at the indicated degree. -/
def Represents (U : SuperVertexAlgebra V) (d : ℕ) (x : V) (f : PowerSeries R) : Prop :=
  ∀ (n : ℕ) (v : V) (r : R), S.has n v r → ∀ i : ℤ,
    S.has (d + n) (U.Y x i v) (seriesCoeff f i * r)

variable (U : SuperVertexAlgebra V) {f g : PowerSeries R}

theorem represents_add (hx : S.Represents U d x f) (hy : S.Represents U d y g) :
    S.Represents U d (x + y) (f + g) := by
  intro n v r hv i
  have e : seriesCoeff (f + g) i = seriesCoeff f i + seriesCoeff g i := by
    unfold seriesCoeff
    split <;> simp
  rw [e, add_mul, map_add]
  exact S.add (hx n v r hv i) (hy n v r hv i)

theorem represents_smul (c : ℂ) (hx : S.Represents U d x f) :
    S.Represents U d (c • x) (c • f) := by
  intro n v r hv i
  have e : seriesCoeff (c • f) i = c • seriesCoeff f i := by
    unfold seriesCoeff
    split <;> simp
  rw [e, Algebra.smul_mul_assoc, map_smul]
  exact S.smul c (hx n v r hv i)

theorem represents_sum {ι : Type*} (s : Finset ι) {u : ι → V} {z : ι → PowerSeries R}
    (h : ∀ i, S.Represents U d (u i) (z i)) :
    S.Represents U d (∑ i ∈ s, u i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n v r hv i
    simpa [seriesCoeff] using! S.zero (d + n)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact S.represents_add U (h i) ih

theorem represents_creation (hx : S.Represents U a x f) (hy : S.has b y p) (i : ℕ) :
    S.has (a + b) (mode (U.Y x) (-(i : ℤ) - 1) y) (PowerSeries.coeff i f * p) := by
  rw [mode_apply, show -(-(i : ℤ) - 1) - 1 = i by omega]
  simpa [seriesCoeff] using hx b y p hy i


omit [Algebra ℂ R] in
private theorem convolution (i : ℤ) (s : Finset ℤ) (hs : Finset.Icc 0 i ⊆ s) :
    seriesCoeff (f * g) i =
      ∑ j ∈ s, seriesCoeff f j * seriesCoeff g (i - j) := by
  rw [← Finset.sum_subset hs (fun j _ hj => by
    rw [Finset.mem_Icc] at hj
    unfold seriesCoeff
    split <;> split <;> first | omega | simp)]
  by_cases hi : 0 ≤ i
  · rw [seriesCoeff, ite_eq_left hi, PowerSeries.coeff_mul]
    symm
    apply Finset.sum_nbij' (fun m => (m.toNat, (i - m).toNat)) (fun p : ℕ × ℕ => (p.1 : ℤ))
    · simp only [Finset.mem_Icc, Finset.mem_antidiagonal]
      intros
      omega
    · simp only [Finset.mem_Icc, Finset.mem_antidiagonal]
      intros
      omega
    · simp only [Finset.mem_Icc]
      intros
      omega
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      exact Prod.ext (by simp) (by omega)
    · intro j hj
      rw [Finset.mem_Icc] at hj
      simp only [seriesCoeff, ite_eq_left hj.1, ite_eq_left (sub_nonneg.mpr hj.2)]
  · rw [seriesCoeff, ite_eq_right hi, Finset.Icc_eq_empty_of_lt (by omega),
      Finset.sum_empty]

private theorem field_of_state (u : V) : IsField (U.Y u) := by
  intro v
  obtain ⟨b, hb⟩ := U.regularity u v
  refine ⟨-b, fun i hi => ?_⟩
  have e := hb (-i - 1) (by omega)
  rwa [mode_apply, show -(-i - 1) - 1 = i by omega] at e

/-- Normal ordering multiplies leading series, including all their jets.
The terms with an annihilation mode vanish at the sum of the two bounds. -/
theorem represents_normal (H : TranslationCovariant U) (ex : x ∈ U.parity 0)
    (ey : y ∈ U.parity 0) (hx : S.Represents U a x f) (hy : S.Represents U b y g) :
    S.Represents U (a + b) (mode (U.Y x) (-1) y) (f * g) := by
  classical
  intro n v r hv i
  have e := H.normal_product_mode ex ey (-i - 1) v
  rw [mode_apply, show -(-i - 1) - 1 = i by omega, koszul_zero_left] at e
  let t := normalOrderedε_diag_support_finite 1 (field_of_state U x) (field_of_state U y) i v
  let s := t.toFinset ∪ Finset.Icc 0 i
  rw [e, finsum_eq_sum_of_support_subset _ (s := s) (by
    intro j hj
    exact Finset.mem_union_left _ (t.mem_toFinset.mpr hj)),
    convolution i s (Finset.subset_union_right), Finset.sum_mul]
  apply S.sum
  intro j _
  rw [normalOrderedε_apply]
  split
  · rw [Module.End.mul_apply, Nat.add_assoc, mul_assoc]
    exact hx _ _ _ (hy _ _ _ hv _) _
  · rw [one_smul, Module.End.mul_apply, Nat.add_comm a b, Nat.add_assoc,
      mul_comm (seriesCoeff f j), mul_assoc]
    exact hy _ _ _ (hx _ _ _ hv _) _

end LeadingSymbol
end
end VOA
