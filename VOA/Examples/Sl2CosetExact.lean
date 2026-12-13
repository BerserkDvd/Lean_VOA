/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2SugawaraKernel

/-!
# Exactness of current invariants

An intertwiner of all current modes carries the commutant onto the
intersection of its range with the target commutant. Only the source
needs a bounded grading and a translation. No compatibility of the
intertwiner with a choice of conformal vectors is required.
-/

namespace VOA.Sl2Sugawara

open Sl2SemiInfinite Sl2Coset Sl2DiagonalProjection

noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {V : SuperVertexAlgebra M} {W : SuperVertexAlgebra N} {k l : ℂ}
  (A : AffineSl2Action V k) (T : TranslationCovariant V)

theorem finite_piece (x : M) : ∃ S : Submodule ℂ M, FiniteDimensional ℂ S ∧
    x ∈ S ∧ ∀ y ∈ S, energy A y ∈ S := by
  have hx : x ∈ ⨆ i, V.grading i := by
    rw [V.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction V.grading (motive := fun x => ∃ S : Submodule ℂ M,
    FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ y ∈ S, energy A y ∈ S) hx ?_ ?_ ?_
  · exact fun i _ hy => ⟨_, V.finrank i, hy, energy_grade A i⟩
  · exact ⟨_, V.finrank 0, (V.grading 0).zero_mem, energy_grade A 0⟩
  · intro x y hx hy
    obtain ⟨S, hS, hxs, hs⟩ := hx
    obtain ⟨U, hU, hyu, hu⟩ := hy
    refine ⟨S ⊔ U, inferInstance, Submodule.add_mem_sup hxs hyu, ?_⟩
    intro z hz
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem_sup (hs v hv) (hu w hw)

variable (B : AffineSl2Action W l) (Q : M →ₗ[ℂ] N)
  (hQ : ∀ a n x, Q (Jop A a n x) = Jop B a n (Q x))

include hQ in
theorem map_mem {x : M} (hx : x ∈ cosetSubspace A) : Q x ∈ cosetSubspace B := by
  intro a n hn
  rw [← hQ, show Jop A a n x = 0 from hx a n hn, map_zero]

include T hQ in
/-- Every summand in the normal order has a nonnegative mode on the right. -/
theorem map_energy_eq_zero {x : M} (hx : Q x ∈ cosetSubspace B) : Q (energy A x) = 0 := by
  change energy A x ∈ LinearMap.ker Q
  rw [energy_expand]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro b _
  apply Submodule.sum_mem
  intro c _
  apply Submodule.smul_mem
  rw [quadratic_mode A T]
  apply QuotVOA.finsum_mem_submodule
  intro i
  rw [LinearMap.mem_ker]
  split
  · rw [hQ, hQ, show Jop B c (i + 1) (Q x) = 0 from hx c _ (by omega), map_zero]
  · rw [hQ, hQ, show Jop B b (-i-1) (Q x) = 0 from hx b _ (by omega), map_zero]

include T hQ in
/-- The lift can be taken in the same finite stable subspace, for
example in the same ambient weight space. -/
theorem lift_in (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)
    (S : Submodule ℂ M) [FiniteDimensional ℂ S] (hS : ∀ y ∈ S, energy A y ∈ S)
    {x : M} (hxs : x ∈ S) (hx : Q x ∈ cosetSubspace B) :
    ∃ y ∈ S, y ∈ cosetSubspace A ∧ Q y = Q x := by
  have stable (z : M) (hz : Q z = 0) : Q (energy A z) = 0 :=
    map_energy_eq_zero A T B Q hQ (by rw [hz]; exact (cosetSubspace B).zero_mem)
  have semisimple (z : M) (_ : z ∈ S) (hz : energy A (energy A z) = 0) :
      energy A z = 0 := by
    rw [energy_zero_iff A T hk hV] at hz ⊢
    exact (energy_mem_iff A T hk hV).mp hz
  obtain ⟨y, hy, hy0, he⟩ := ZeroEigenspace.lift (energy A) Q S hS stable semisimple
    hxs (map_energy_eq_zero A T B Q hQ hx)
  exact ⟨y, hy, (energy_zero_iff A T hk hV y).mp hy0, he⟩

include T hQ in
theorem map_coset (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading) :
    (cosetSubspace A).map Q = LinearMap.range Q ⊓ cosetSubspace B := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, map_mem A B Q hQ hx⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨S, _, hxs, hS⟩ := finite_piece A x
    obtain ⟨y, _, hy, he⟩ := lift_in A T B Q hQ hk hV S hS hxs hx
    exact ⟨y, hy, he⟩

include T hQ in
theorem map_coset_of_surjective (hk : Nonresonant k) (hV : DSMor.NatSupported V.grading)
    (hq : Function.Surjective Q) : (cosetSubspace A).map Q = cosetSubspace B := by
  rw [map_coset A T B Q hQ hk hV, LinearMap.range_eq_top.mpr hq, top_inf_eq]

end
end VOA.Sl2Sugawara
