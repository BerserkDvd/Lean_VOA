/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugePrimitive

/-! # A spectral comparison for general relative gauging -/

namespace VOA.AffineGeneral
open ComplexFermion Sl2SemiInfinite
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
  {D : LieData κ ι} {F : Family ι W}
namespace Gauge
variable (A : Gauge D F)
local notation "b" => F.ψ
local notation "c" => F.χ
local notation "J" => D.adjointGhost F
local notation "f" => D.structureConstant
local notation "Y" => W.Y

open VOA.RelativeCochain VOA.RelativeCochain.Spectral

namespace Dual
variable {A : Gauge D F} (P : Dual A)

/-- Conformal zero mode of the weight-two primitive. -/
def G : End ℂ A.rel.carrier :=
  (mode (Y P.primitive) 1).restrict (fun x hx => A.relative_mode _ P.relative x hx 1)

def E : End ℂ V := mode (Y (P.quad + stress F)) 1

theorem lower : Lowers A.rel P.G := by
  intro j x hx
  have h := (F.mem_grading j x.val).mp hx
  apply (F.mem_grading (j-1) _).mpr
  change F.number (mode (Y P.primitive) 1 x.val) = (↑(j-1 : ℤ) : ℂ) •
    mode (Y P.primitive) 1 x.val
  rw [F.number_derivation P.odd, P.number, map_neg, mode_neg, LinearMap.neg_apply,
    h, map_smul, Int.cast_sub, Int.cast_one]
  module

theorem energy_identity (x : A.relative) :
    (energy A.rel P.G x).val = P.E x.val := by
  rw [E, ← P.transgression]
  exact RelativeEnergy.cartan A.absolute P.odd x.val

theorem local_energy : LocallyFinite (energy A.rel P.G) := by
  apply RelativeEnergy.finite_of_embedding A.relative.subtype A.relative.subtype_injective
    (energy A.rel P.G) P.E P.energy_identity
  apply RelativeEnergy.finite W
  intro w x hx
  have h := W.grading_mode _ (A.Q_wt 2 _ P.weight) _ hx 1
  rw [P.transgression, show 2 + w - ((1 : ℤ) : ℂ) - 1 = w by push_cast; ring] at h
  exact h

theorem boundary : ∃ y : A.relative, y ∈ A.rel.degSub (-1) ∧
    (A.rel.d y).val = P.quad + stress F := by
  refine ⟨⟨P.primitive,P.relative⟩, ?_, P.transgression⟩
  apply (F.mem_grading (-1) P.primitive).mpr
  rw [P.number, Int.cast_neg, Int.cast_one, neg_one_smul]

end Dual

/-- A candidate space of vacuum representatives, with the actual embedding.
In tensor applications this is the joint kernel of the first current action. -/
structure Insertion (A : Gauge D F) (S : Type*) [AddCommGroup S] [Module ℂ S] where
  embed : S →ₗ[ℂ] V
  inj : Function.Injective embed
  bare : ∀ x, Bare F (embed x)
  singlet : ∀ x a m, 0 ≤ m → mode (Y (A.K a)) m (embed x) = 0

namespace Insertion
variable {S : Type*} [AddCommGroup S] [Module ℂ S] {A : Gauge D F} (I : Insertion A S)

def i : S →ₗ[ℂ] A.rel.carrier :=
  I.embed.codRestrict A.relative fun x => A.relative_bare (I.bare x) fun a =>
    I.singlet x a 0 le_rfl

theorem inj_i : Function.Injective I.i := fun _ _ h => I.inj (congrArg Subtype.val h)
theorem closed (x : S) : A.rel.d (I.i x) = 0 :=
  Subtype.ext (A.Q_closed (I.bare x) (I.singlet x))

theorem degree (x : S) : I.i x ∈ A.rel.degSub 0 := by
  apply (F.mem_grading 0 (I.embed x)).mpr
  rw [(I.bare x).neutral, Int.cast_zero, zero_smul]

def mapH : S →ₗ[ℂ] Total A.rel := toTotal I.i I.closed

theorem representative (x : S) :
    forget A.rel 0 ((inclusion A.rel I.i I.degree I.closed).HMap 0 (classOf x)) =
      I.mapH x := rfl

theorem map_mode (x y z : S) (m : ℤ)
    (h : I.embed z = mode (Y (I.embed x)) m (I.embed y)) :
    I.mapH z = A.stable.prod m (I.mapH x) (I.mapH y) := by
  let Z (v : S) : A.stable.Z := ⟨I.i v, I.closed v⟩
  exact congrArg A.stable.I.mkQ (show Z z = A.stable.productZ m (Z x) (Z y) from
    Subtype.ext (Subtype.ext h))

def vacuumClass : Total A.rel :=
  (boundaries A.rel).mkQ ⟨⟨W.vacuum, A.vacuum_mem⟩, Subtype.ext ((W.creation A.q).2 0 le_rfl)⟩

theorem map_vacuum (v : S) (hv : I.embed v = W.vacuum) :
    I.mapH v = vacuumClass (A := A) := by
  exact congrArg (boundaries A.rel).mkQ (Subtype.ext (Subtype.ext hv) :
    (⟨I.i v, I.closed v⟩ : LinearMap.ker A.rel.d) =
    ⟨⟨W.vacuum, A.vacuum_mem⟩, Subtype.ext ((W.creation A.q).2 0 le_rfl)⟩)

theorem map_translation (v x z : S) (hv : I.embed v = W.vacuum)
    (hz : I.embed z = mode (Y (I.embed x)) (-2) W.vacuum) :
    I.mapH z = A.stable.prod (-2) (I.mapH x) (vacuumClass (A := A)) := by
  rw [← I.map_vacuum v hv]
  exact I.map_mode x v z (-2) (by rw [hv, hz])

variable (P : Dual A)
  (semisimple : ∀ x ∈ A.relative, P.E (P.E x) = 0 → P.E x = 0)
  (kernel : ∀ x ∈ A.relative, P.E x = 0 ↔ x ∈ LinearMap.range I.embed)

def deformation
    (hs : ∀ x ∈ A.relative, P.E (P.E x) = 0 → P.E x = 0)
    (hk : ∀ x ∈ A.relative, P.E x = 0 ↔ x ∈ LinearMap.range I.embed) : Retraction A.rel I.i := by
  refine retract P.lower P.local_energy ?_ ?_ I.inj_i I.closed ?_
  · intro x h
    apply Subtype.ext
    rw [P.energy_identity]
    apply hs x.val x.2
    rw [← P.energy_identity, ← P.energy_identity, h]
    rfl
  · intro x
    rw [← Subtype.val_inj, P.energy_identity]
    change P.E x.val = 0 ↔ _
    rw [hk x.val x.2]
    exact ⟨fun ⟨v,h⟩ => ⟨v,Subtype.ext h⟩, fun ⟨v,h⟩ => ⟨v,congrArg Subtype.val h⟩⟩
  · intro j hj v hv
    apply I.inj_i
    rw [map_zero]
    exact Submodule.disjoint_def.mp (A.internal.submodule_iSupIndep.pairwiseDisjoint hj)
      _ hv (I.degree v)

include semisimple kernel in
/-- The two spectral tests concern a specified mode on relative **states**.
No dimension, semisimplicity of the whole action, or cohomological input occurs. -/
theorem comparison :
    Function.Bijective I.mapH ∧
    Function.Bijective (fun x => (inclusion A.rel I.i I.degree I.closed).HMap 0 (classOf x)) ∧
    (∀ j : ℤ, j ≠ 0 → Subsingleton (A.rel.Cohomology j)) ∧
    (∀ x, A.rel.d x = 0 → ∃! v, ∃ y, A.rel.d y = x - I.i v) := by
  let r := I.deformation P semisimple kernel
  exact ⟨(r.totalEquiv I.closed).bijective, r.zero_bijective I.degree I.closed,
    fun j hj => (A.rel.isAcyclicAt_iff_subsingleton j).mp (r.acyclic hj),
    fun x hx => r.representatives hx⟩

end Insertion
end Gauge
end
end VOA.AffineGeneral
