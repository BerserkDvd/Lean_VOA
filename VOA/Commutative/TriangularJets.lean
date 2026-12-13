/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Recovering independent series by polynomial operations

An equal number of generators suffices if one can recover each finite
truncation of an independent family from the corresponding truncation.
-/

namespace VOA.SeriesGenerators
open Algebra
noncomputable section
variable {K A I : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A generating family of the same finite size as an independent family
in its subalgebra is itself independent. -/
theorem independent_of_recovery [IsDomain A] [Finite I] {x y : I → A}
    (hy : AlgebraicIndependent K y)
    (h : ∀ i, y i ∈ adjoin K (Set.range x)) : AlgebraicIndependent K x := by
  let B := adjoin K (Set.range x)
  let u : I → B := fun i => ⟨x i, subset_adjoin (Set.mem_range_self i)⟩
  let v : I → B := fun i => ⟨y i, h i⟩
  have hv : AlgebraicIndependent K v := AlgebraicIndependent.of_comp B.val hy
  let C := adjoin K (Set.range u)
  have hall (b : B) : b ∈ C := by
    obtain ⟨a, ha⟩ := b
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact subset_adjoin (Set.mem_range_self (f := u) i)
    | algebraMap r => exact C.algebraMap_mem r
    | add _ _ _ _ ha hb => exact C.add_mem ha hb
    | mul _ _ _ _ ha hb => exact C.mul_mem ha hb
  let : Algebra.IsAlgebraic C B :=
    ⟨fun b => isAlgebraic_algebraMap (A := B) (⟨b, hall b⟩ : C)⟩
  have hu := IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K u
    hv.lift_cardinalMk_le_trdeg
  exact hu.1.map (f := B.val) Subtype.val_injective.injOn

/-- Membership at every coefficient up through order m. -/
def Through (B : Subalgebra K A) (m : ℕ) (f : PowerSeries A) : Prop :=
  ∀ r, r ≤ m → PowerSeries.coeff r f ∈ B

variable {B : Subalgebra K A} {m : ℕ} {f g : PowerSeries A}

theorem Through.smul (h : Through B m f) (c : K) : Through B m (c • f) := by
  intro r hr
  rw [PowerSeries.coeff_smul]
  exact B.smul_mem (h r hr) c

theorem Through.add (h : Through B m f) (hg : Through B m g) : Through B m (f + g) := by
  intro r hr
  rw [map_add]
  exact B.add_mem (h r hr) (hg r hr)

theorem Through.mul (h : Through B m f) (hg : Through B m g) : Through B m (f * g) := by
  intro r hr
  rw [PowerSeries.coeff_mul]
  apply B.sum_mem
  intro p hp
  have := Finset.mem_antidiagonal.mp hp
  exact B.mul_mem (h p.1 (by omega)) (hg p.2 (by omega))

theorem independent [IsDomain A] [Finite I] (x y : I → PowerSeries A)
    (hy : AlgebraicIndependent K (fun p : I × ℕ => PowerSeries.coeff p.2 (y p.1)))
    (h : ∀ (B : Subalgebra K A) (m : ℕ), (∀ i, Through B m (x i)) →
      ∀ i, Through B m (y i)) :
    AlgebraicIndependent K (fun p : I × ℕ => PowerSeries.coeff p.2 (x p.1)) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  obtain ⟨m, hm⟩ := (ht.image Prod.snd).bddAbove
  let e : I × Fin (m + 1) → I × ℕ := fun p => (p.1, p.2)
  let u (p : I × Fin (m + 1)) := PowerSeries.coeff p.2.val (x p.1)
  have hu : AlgebraicIndependent K u := by
    apply independent_of_recovery (hy.comp e (by
      rintro ⟨i,a⟩ ⟨j,b⟩
      simp [e, Fin.ext_iff]))
    intro p
    exact h (adjoin K (Set.range u)) m (fun i r hr =>
      subset_adjoin ⟨(i, ⟨r, by omega⟩), rfl⟩) p.1 p.2.val (by omega)
  let l : t → I × Fin (m + 1) :=
    fun q => (q.val.1, ⟨q.val.2, Nat.lt_succ_of_le (hm (Set.mem_image_of_mem _ q.property))⟩)
  exact hu.comp l (fun a b hab => Subtype.ext (congrArg e hab))

end
end VOA.SeriesGenerators
