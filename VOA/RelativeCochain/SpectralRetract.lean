/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.RelativeCochain.Fitting
import VOA.RelativeCochain.Cochain

/-!
# A cochain contraction from the anticommutator of two operators

The result uses a locally finite energy. It needs no inner product and
allows arbitrary Jordan blocks away from zero.
-/

namespace VOA.RelativeCochain.Spectral
open Module (End)
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The cochain complex supported at degree zero. -/
abbrev single (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : ZGradedComplex K where
  carrier := V
  degSub j := if j = 0 then ⊤ else ⊥
  d := 0
  d_sq := by simp
  d_deg _ := by simp

def classOf (x : V) : (single K V).Cohomology 0 :=
  (single K V).mkCoh 0 ⟨x, by change x ∈ (⊤ : Submodule K V); trivial, rfl⟩

variable (C : ZGradedComplex K) (G : End K C.carrier)

/-- The energy defined by an odd homotopy operator. -/
def energy : End K C.carrier := C.d.comp G + G.comp C.d

theorem energy_comm (x : C.carrier) : energy C G (C.d x) = C.d (energy C G x) := by
  simp only [energy, LinearMap.add_apply, LinearMap.comp_apply, C.d_d, map_zero,
    map_add, zero_add, add_zero]

def Lowers : Prop := ∀ j, ∀ x ∈ C.degSub j, G x ∈ C.degSub (j - 1)

theorem energy_preserves (hg : Lowers C G) (j : ℤ) (x : C.carrier) (hx : x ∈ C.degSub j) :
    energy C G x ∈ C.degSub j := by
  refine Submodule.add_mem _ ?_ ?_
  · simpa only [sub_add_cancel] using! C.d_mem_degSub (hg j x hx)
  · simpa only [add_sub_cancel_right] using! hg _ _ (C.d_mem_degSub hx)

variable {C G}

/-- Contract the invertible summand, leaving the entire generalized kernel. -/
theorem homotopy {n : ℕ} (I : Inverse (energy C G) n) (hn : 0 < n) (x : C.carrier) :
    x - I.P x = C.d (G (I.R x)) + G (I.R (C.d x)) := by
  rw [I.natural hn C.d (energy_comm C G)]
  change x - (x - energy C G (I.R x)) = energy C G (I.R x)
  exact sub_sub_cancel _ _

variable (C) (i : V →ₗ[K] C.carrier)

/-- Package an actual family of closed degree-zero representatives. -/
def inclusion (hg : ∀ v, i v ∈ C.degSub 0) (hc : ∀ v, C.d (i v) = 0) :
    ZGradedMap (single K V) C where
  toLinearMap := i
  map_deg j := by
    rintro _ ⟨(v : V), hv, rfl⟩
    by_cases hj : j = 0
    · exact hj.symm ▸ hg v
    · change v ∈ (if j = 0 then ⊤ else ⊥ : Submodule K V) at hv
      rw [ite_eq_right hj, Submodule.mem_bot] at hv
      change i v ∈ _
      rw [hv, map_zero]
      exact Submodule.zero_mem _
  comm_d := by
    apply LinearMap.ext
    intro (v : V)
    change C.d (i v) = i 0
    rw [hc, map_zero]

/-- Data giving, in particular, an inverse on representatives of the ungraded quotient. -/
structure Retraction where
  p : C.carrier →ₗ[K] V
  h : End K C.carrier
  left : ∀ v, p (i v) = v
  chain : ∀ x, p (C.d x) = 0
  degree : ∀ j, j ≠ 0 → ∀ x ∈ C.degSub j, p x = 0
  lower : Lowers C h
  htpy : ∀ x, x - i (p x) = C.d (h x) + h (C.d x)

variable {C i}

/-- Construct the projection and the homotopy globally from local finiteness,
the kernel identification, and semisimplicity at zero. -/
def retract (hg : Lowers C G) (hf : LocallyFinite (energy C G))
    (hs : ∀ x, energy C G (energy C G x) = 0 → energy C G x = 0)
    (hk : ∀ x, energy C G x = 0 ↔ x ∈ LinearMap.range i)
    (hi : Function.Injective i) (hc : ∀ v, C.d (i v) = 0)
    (hsep : ∀ j, j ≠ 0 → ∀ v, i v ∈ C.degSub j → v = 0) :
    Retraction C i := by
  let D := energy C G
  have hd : Disjoint (LinearMap.ker (D ^ 1)) (LinearMap.range (D ^ 1)) := by
    rw [pow_one, Submodule.disjoint_def]
    rintro _ hx ⟨y, rfl⟩
    exact hs _ hx
  let I := inverse hf hd Nat.one_pos
  have hP (x) : I.P x ∈ LinearMap.range i := (hk _).mp (by
    have e := I.residual x
    rw [pow_one] at e
    exact e)
  let e := LinearEquiv.ofInjective i hi
  let p := e.symm.toLinearMap.comp (I.P.codRestrict (LinearMap.range i) hP)
  have ip (x) : i (p x) = I.P x :=
    congrArg Subtype.val (e.apply_symm_apply (⟨I.P x, hP x⟩ : LinearMap.range i))
  refine ⟨p, G.comp I.R, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    apply hi
    rw [ip]
    exact (I.fixed Nat.one_pos (x := i v) (by
      rw [pow_one]; exact (hk _).mpr ⟨v, rfl⟩)).2
  · intro x
    apply hi
    rw [ip, map_zero]
    have hp : I.P (C.d x) = C.d (I.P x) := by
      change C.d x - D (I.R (C.d x)) = C.d (x - D (I.R x))
      rw [I.natural Nat.one_pos C.d (energy_comm C G), map_sub, energy_comm]
    rw [hp, ← ip, hc]
  · intro j hj x hx
    apply hsep j hj
    rw [ip]
    exact (C.degSub j).sub_mem hx (energy_preserves C G hg j _
      (I.stable _ (energy_preserves C G hg j) x hx))
  · exact fun j x hx => hg j _ (I.stable _ (energy_preserves C G hg j) x hx)
  · intro x
    rw [ip]
    exact homotopy I Nat.one_pos x

namespace Retraction
variable (r : Retraction C i)
include r

def projection : ZGradedMap C (single K V) where
  toLinearMap := r.p
  map_deg j := by
    rintro _ ⟨x, hx, rfl⟩
    change r.p x ∈ (if j = 0 then ⊤ else ⊥ : Submodule K V)
    split
    · trivial
    · exact r.degree j ‹_› x hx
  comm_d := by
    apply LinearMap.ext
    intro x
    exact (r.chain x).symm

theorem comparison (hg : ∀ v, i v ∈ C.degSub 0) (hc : ∀ v, C.d (i v) = 0) :
    (inclusion C i hg hc).IsQuasiIso ∧ r.projection.IsQuasiIso := by
  let u := inclusion C i hg hc
  have left (j : ℤ) : Function.LeftInverse (r.projection.HMap j) (u.HMap j) := by
    intro z
    obtain ⟨x, rfl⟩ := (single K V).mkCoh_surjective j z
    exact congrArg ((single K V).mkCoh j)
      (Subtype.ext (r.left x.val) : r.projection.onCycles j (u.onCycles j x) = x)
  have right (j : ℤ) : Function.LeftInverse (u.HMap j) (r.projection.HMap j) := by
    intro z
    obtain ⟨x, rfl⟩ := C.mkCoh_surjective j z
    symm
    change C.mkCoh j x = C.mkCoh j (u.onCycles j (r.projection.onCycles j x))
    rw [← sub_eq_zero, ← map_sub, C.mkCoh_eq_zero_iff]
    refine ⟨r.h x.val, r.lower j x.val x.2.1, ?_⟩
    have e := r.htpy x.val
    rw [LinearMap.mem_ker.mp x.2.2, map_zero, add_zero] at e
    exact e.symm
  exact ⟨fun j => ⟨(left j).injective, (right j).surjective⟩,
    fun j => ⟨(right j).injective, (left j).surjective⟩⟩

theorem acyclic {j : ℤ} (hj : j ≠ 0) : C.IsAcyclicAt j := by
  intro x
  refine ⟨r.h x.val, r.lower j x.val x.2.1, ?_⟩
  have e := r.htpy x.val
  rw [r.degree j hj x.val x.2.1, map_zero, sub_zero, LinearMap.mem_ker.mp x.2.2,
    map_zero, add_zero] at e
  exact e.symm

theorem representatives {x : C.carrier} (hx : C.d x = 0) :
    ∃! v, ∃ y, C.d y = x - i v := by
  refine ⟨r.p x, ⟨r.h x, ?_⟩, ?_⟩
  · rw [r.htpy, hx, map_zero, add_zero]
  · rintro v ⟨y, hy⟩
    have h := congrArg r.p hy
    rw [r.chain, map_sub, r.left, eq_comm, sub_eq_zero] at h
    exact h.symm

end Retraction
end
end VOA.RelativeCochain.Spectral
