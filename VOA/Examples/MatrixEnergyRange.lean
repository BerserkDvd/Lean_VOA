/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixEnergy

/-!
# Exactness and coinvariants for a current energy

Every invariant in the image of an energy intertwiner has an invariant
lift. Nonpositive current modes lie in the image of the energy.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl Sl2SemiInfinite Sl2CosetConcrete
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ}
local notation "I" => Fin n
local notation "L" => sl (Fin n) ℂ
local notation "N" => (Fintype.card (Fin n) : ℂ)
variable {U : SuperVertexAlgebra M} {A : VacuumCurrents (form (Fin n)) k U.vacuum}
  {E : End ℂ M}

/-- Split off the zero eigenspace inside a finite stable subspace. -/
theorem split_zero (F : End ℂ M) (S : Submodule ℂ M) [FiniteDimensional ℂ S]
    (hs : ∀ x ∈ S, F x ∈ S) (h : ∀ x ∈ S, F (F x) = 0 → F x = 0)
    {x : M} (hx : x ∈ S) : ∃ y ∈ S, F y = 0 ∧ ∃ z, x = y + F z := by
  let Q := (LinearMap.range F).mkQ
  have hq (y : M) : Q (F y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩
  obtain ⟨y,hy,hf,he⟩ := ZeroEigenspace.lift F Q S hs (fun t _ => hq t) h hx (hq x)
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq (LinearMap.range F)).mp he.symm
  exact ⟨y,hy,hf,z,by rw [hz, add_sub_cancel]⟩

namespace CurrentEnergy
variable (h : CurrentEnergy U A E)
include h

local instance : DirectSum.Decomposition U.grading :=
  U.isInternal.chooseDecomposition U.grading

theorem square_zero (x : M) (hx : E (E x) = 0) : E x = 0 := by
  have hq (d : ℂ) (y : M) := BRST.homogProj_shift U.grading E (Equiv.refl ℂ) h.grade d y
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj U.grading x
  rw [← hs, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  apply h.semisimple d _ (homogProj_mem _ _ _)
  rw [← hq d x, Equiv.refl_apply, ← hq d (E x), hx, map_zero]

theorem quotient_injOn : Set.InjOn (LinearMap.range E).mkQ (A.invariants : Set M) := by
  intro x hx y hy e
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq (LinearMap.range E)).mp e
  have he : E (E z) = 0 := by rw [hz]; exact h.vanishes _ (A.invariants.sub_mem hx hy)
  exact sub_eq_zero.mp (hz.symm.trans (h.square_zero z he))

theorem split_grade {d : ℂ} {x : M} (hx : x ∈ U.grading d) :
    ∃ y ∈ U.grading d, y ∈ A.invariants ∧ ∃ z, x = y + E z := by
  let := U.finrank d
  obtain ⟨y,hy,hf,g⟩ := split_zero E _ (h.grade d) (h.semisimple d) hx
  exact ⟨y,hy,(h.ker_iff hy).mp hf,g⟩

theorem shifted_surjective {d : ℂ} {x : M} (hx : x ∈ U.grading d)
    (r : ℕ) (hr : 0 < r) : ∃ y, E y + (r : ℂ) • y = x := by
  let := U.finrank d
  let F : End ℂ (U.grading d) := E.restrict (fun {_} => h.grade d _) +
    (r : ℂ) • LinearMap.id
  have hi : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have e : E y.val + (r : ℂ) • y.val = 0 := congrArg Subtype.val hy
    have he : E y.val = -(r : ℂ) • y.val := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left e
    have hz := (h.eigen_nonpos y.property he).2
    exact Subtype.ext ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hr.ne'))
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi (⟨x,hx⟩ : U.grading d)
  exact ⟨y, congrArg Subtype.val hy⟩

theorem mode_range (m : ℤ) (hm : m ≤ 0) (a : L) (x : M) :
    A.op m a x ∈ LinearMap.range E := by
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj U.grading x
  rw [← hs, map_sum]
  apply Submodule.sum_mem
  intro d _
  have hx := homogProj_mem U.grading d x
  rcases hm.eq_or_lt with rfl | hneg
  · obtain ⟨y,_,hy,z,e⟩ := h.split_grade hx
    refine ⟨A.op 0 a z, ?_⟩
    rw [e, map_add, show A.op 0 a y = 0 from hy 0 le_rfl a, zero_add, h.comm,
      Int.cast_zero, zero_smul, sub_zero]
  obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
  obtain ⟨y,hy⟩ := h.shifted_surjective hx r (by omega)
  refine ⟨A.op m a y, ?_⟩
  rw [← hy, map_add, map_smul, h.comm, show (m : ℂ) = -(r:ℂ) by
    exact_mod_cast (by omega : m = -(r:ℤ)), neg_smul, sub_neg_eq_add]

theorem lift {V : Type*} [AddCommGroup V] [Module ℂ V] (Q : M →ₗ[ℂ] V)
    (hq : ∀ x, Q x = 0 → Q (E x) = 0) {x : M} (hx : Q (E x) = 0) :
    ∃ y ∈ A.invariants, Q y = Q x := by
  have stable : ∃ S : Submodule ℂ M, FiniteDimensional ℂ S ∧ x ∈ S ∧
      ∀ y ∈ S, E y ∈ S := by
    have hu : x ∈ ⨆ d, U.grading d := by rw [U.isInternal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction U.grading (motive := fun x =>
      ∃ S : Submodule ℂ M, FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ y ∈ S, E y ∈ S) hu
      (fun d _ hy => ⟨_, U.finrank d, hy, h.grade d⟩)
      ⟨_, U.finrank 0, (U.grading 0).zero_mem, h.grade 0⟩ ?_
    rintro a b ⟨S,_,ha,hs⟩ ⟨T,_,hb,ht⟩
    refine ⟨S ⊔ T, inferInstance, Submodule.add_mem_sup ha hb, ?_⟩
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem_sup (hs a ha) (ht b hb)
  obtain ⟨S,_,hs,ht⟩ := stable
  obtain ⟨y,_,hy,e⟩ := ZeroEigenspace.lift E Q S ht hq (fun a _ => h.square_zero a) hs hx
  refine ⟨y,?_,e⟩
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj U.grading y
  rw [← hs]
  apply Submodule.sum_mem
  intro d _
  apply (h.ker_iff (homogProj_mem _ _ _)).mp
  rw [← BRST.homogProj_shift U.grading E (Equiv.refl ℂ) h.grade d y, hy, map_zero]

end CurrentEnergy
end
end VOA.AffineGeneral.MatrixCurrent
