/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceSimplicity
import VOA.Examples.MatrixRootGround

/-!
# Projection along the range of a diagonal current energy

The zero part is characterized by two linear conditions. It preserves
ambient grades and commutes with maps intertwining the energies.
-/

namespace VOA.AffineGeneral.MatrixCurrent.CurrentEnergy
open VacuumCurrents Module
noncomputable section

variable {n : ℕ} [NeZero n] {k : ℂ}
  {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  {U : SuperVertexAlgebra M} {A : VacuumCurrents (form (Fin n)) k U.vacuum}
  {E : End ℂ M} (h : CurrentEnergy U A E)

include h in
theorem exists_part (x : M) :
    ∃ y ∈ A.invariants, (LinearMap.range E).mkQ y = (LinearMap.range E).mkQ x := by
  have he (y : M) : (LinearMap.range E).mkQ (E y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩
  exact h.lift _ (fun y _ => he y) (he x)

/-- The unique vector in the zero eigenspace congruent to the input
modulo the image of the energy. -/
def zeroPart : M →ₗ[ℂ] M where
  toFun x := (h.exists_part x).choose
  map_add' x y := by
    apply h.quotient_injOn (h.exists_part _).choose_spec.1
      (A.invariants.add_mem (h.exists_part _).choose_spec.1 (h.exists_part _).choose_spec.1)
    rw [(h.exists_part _).choose_spec.2,map_add,map_add,(h.exists_part _).choose_spec.2,
      (h.exists_part _).choose_spec.2]
  map_smul' c x := by
    change _ = c • _
    apply h.quotient_injOn (h.exists_part _).choose_spec.1
      (A.invariants.smul_mem c (h.exists_part _).choose_spec.1)
    rw [(h.exists_part _).choose_spec.2,map_smul,map_smul,(h.exists_part _).choose_spec.2]

theorem zeroPart_mem (x : M) : h.zeroPart x ∈ A.invariants :=
  (h.exists_part x).choose_spec.1

theorem zeroPart_class (x : M) :
    (LinearMap.range E).mkQ (h.zeroPart x) = (LinearMap.range E).mkQ x :=
  (h.exists_part x).choose_spec.2

theorem zeroPart_grade {d : ℂ} {x : M} (hx : x ∈ U.grading d) :
    h.zeroPart x ∈ U.grading d := by
  obtain ⟨y,hy,ha,z,hz⟩ := h.split_grade hx
  have e : h.zeroPart x = y :=
    h.quotient_injOn (h.zeroPart_mem x) ha
      ((h.zeroPart_class x).trans ((Submodule.Quotient.eq _).mpr ⟨z,eq_sub_of_add_eq' hz.symm⟩))
  rwa [e]

theorem zeroPart_map {Z : SuperVertexAlgebra P}
    {B : VacuumCurrents (form (Fin n)) k Z.vacuum}
    {F : End ℂ P} (h' : CurrentEnergy Z B F) (p : M →ₗ[ℂ] P)
    (he : ∀ x, p (E x) = F (p x))
    (hi : ∀ x ∈ A.invariants, p x ∈ B.invariants) (x : M) :
    p (h.zeroPart x) = h'.zeroPart (p x) := by
  apply h'.quotient_injOn (hi _ (h.zeroPart_mem x)) (h'.zeroPart_mem _)
  rw [zeroPart_class]
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq _).mp (h.zeroPart_class x)
  exact (Submodule.Quotient.eq _).mpr ⟨p z, by rw [← he,hz,map_sub]⟩

end
end VOA.AffineGeneral.MatrixCurrent.CurrentEnergy

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open Sl2CosetConcrete Sl2SemiInfinite
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n]
  {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  {k : ℂ}
local notation "I" => Fin n
local notation "L" => sl (Fin n) ℂ
variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
  (X : VacuumCurrents (form (Fin n)) k V.vacuum)
  (Y : VacuumCurrents (form (Fin n)) 1 W.vacuum)
local notation "T" => ambient V W

open VacuumMoments

theorem tensor_ground_grade {b : ℕ} {s : M} (hb : s ∈ V.toPreVertexAlgebra.toSuper.grading b)
    (C : CartanModel W Y) (i j : I) (a : ℕ) :
    s ⊗ₜ[ℂ] rootGround W Y i j a ∈ (T).grading (↑(↑(b + a^2 : ℕ) : ℤ)) := by
  have hw := (ground_mem W Y C i j a).1
  rw [← W.toPreVertexAlgebra.gradingC_intCast, ← Nat.cast_pow,Int.cast_natCast] at hw
  rw [Int.cast_natCast,Nat.cast_add]
  exact tmul_mem_tenGrading_add V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
    hb hw

variable [Nontrivial (Fin n)] {U : Type*} [AddCommGroup U] [Module ℂ U]
  (Z : VertexOperatorAlgebra U) (A : VacuumCurrents (form (Fin n)) k Z.vacuum)
local notation "J" => X.tensor Y

theorem tensor_zeroPart (p : M →ₗ[ℂ] U) (h0 : p V.vacuum = Z.vacuum)
    (hc : ∀ m a x, p (X.op m a x) = A.op m a (p x))
    (hgr : ∀ d x, x ∈ V.grading d → p x ∈ Z.grading d)
    (hm : ∀ x m y, p.rTensor P (mode ((T).Y x) m y) =
      mode ((ambient Z W).Y (p.rTensor P x)) m (p.rTensor P y))
    (h : CurrentEnergy T J (sugawaraEnergy T J))
    (h' : CurrentEnergy (ambient Z W) (A.tensor Y) (sugawaraEnergy (ambient Z W) (A.tensor Y)))
    (hv : V.vacuum ≠ 0) (hz : Z.vacuum ≠ 0)
    {s : M} (hs : p s = 0) (y : P) :
    project (bra V hv) (h.zeroPart (s ⊗ₜ[ℂ] y)) = 0 := by
  let t := p.rTensor P
  have ht0 : t (V.vacuum ⊗ₜ[ℂ] W.vacuum) = Z.vacuum ⊗ₜ[ℂ] W.vacuum := by
    rw [LinearMap.rTensor_tmul,h0]
  have tc := tensor_current_map V W X Y Z A p hc
  have hi (x : M ⊗[ℂ] P) (hx : x ∈ (J).invariants) : t x ∈ (A.tensor Y).invariants := by
    intro m hn a
    exact (tc m a x).symm.trans ((congrArg t (hx m hn a)).trans (map_zero t))
  have he := h.zeroPart_map h' t (energy_map T (ambient Z W) J (A.tensor Y) t ht0 hm tc) hi
    (s ⊗ₜ[ℂ] y)
  have hx : t (s ⊗ₜ[ℂ] y) = 0 := by
    rw [LinearMap.rTensor_tmul,hs,TensorProduct.zero_tmul]
  rw [hx,map_zero] at he
  rw [← bra_tensor V Z p h0 hv hz hgr,he,map_zero]

end
end VOA.AffineGeneral.MatrixCurrent
