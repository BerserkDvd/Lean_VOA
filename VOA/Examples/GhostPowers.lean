/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2GhostGround
import VOA.Examples.ComplexFermions

/-! # Removing zero-mode degeneracy for any positive number of ghost pairs -/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite SympFerm Ghost TensorVA
open VOA.RelativeCochain.Spectral
open scoped TensorProduct
noncomputable section

/-- Iterated tensor powers retain the actual state fields and the joint kernel theorem. -/
structure GhostPower (n : ℕ) where
  space : Type
  [group : AddCommGroup space]
  [mod : Module ℂ space]
  sva : SuperVertexAlgebra space
  par : ParityCompatible sva
  nat : DSMor.NatSupported sva.grading
  nz : sva.vacuum ≠ 0
  gen : Fin n → Fin 2 → space
  odd : ∀ a i, gen a i ∈ sva.parity 1
  weight : ∀ a i, gen a i ∈ sva.grading (if i = 0 then 1 else 0)
  cov : TranslationCovariant sva
  product : ∀ i j a d (m : ℤ), 0 ≤ m →
    mode (sva.Y (gen i a)) m (gen j d) =
      if i = j ∧ a + 1 = d ∧ m = 0 then sva.vacuum else 0
  generated : ∀ S : Submodule ℂ space, sva.vacuum ∈ S →
    (∀ i a k x, x ∈ S → sva.Y (gen i a) k x ∈ S) → ∀ x, x ∈ S
  clean : ∀ x ∈ sva.grading 0, (∀ a, mode (sva.Y (gen a 0)) 0 x = 0) →
    x ∈ Submodule.span ℂ {sva.vacuum}

attribute [instance] GhostPower.group GhostPower.mod

namespace GhostPower

private theorem singleWeight (i : Fin 2) :
    stWordSF [(0,i)] ∈ bcGhostSVA.grading (if i = 0 then 1 else 0) := by
  rw [stWordSF_singleton]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact b_mem_gradingGh_one
  · exact c_mem_gradingGh_zero

def one : GhostPower 1 where
  space := FockSF
  sva := bcGhostSVA
  par := DSMor.parityCompatible_bcGhostSVA
  nat := DSMor.natSupported_bcGhostSVA
  nz := (one_ne_zero : (1 : FockSF) ≠ 0)
  gen _ i := stWordSF [(0,i)]
  odd _ := singleton_odd
  weight _ := singleWeight
  cov := ComplexFermion.single.translation
  product := ComplexFermion.single.product
  generated S hv hs x := by
    suffices ⊤ ≤ S from this (Submodule.mem_top (x := x))
    rw [← stWordSF_span, Submodule.span_le]
    rintro _ ⟨l,rfl⟩
    induction l with
    | nil => exact hv
    | cons p l ih =>
      have h := hs 0 p.2 (p.1 : ℤ) _ ih
      rw [field_one, ghField, ite_eq_left (by omega), Int.toNat_natCast] at h
      exact h
  clean x hx h := one_pair hx (by
    have e := h 0
    rw [field_one] at e
    exact e)

variable {n : ℕ} (P : GhostPower n)

def nextGen (a : Fin (n + 1)) (i : Fin 2) : P.space ⊗[ℂ] FockSF :=
  Fin.cases (P.sva.vacuum ⊗ₜ[ℂ] stWordSF [(0,i)])
    (fun j => P.gen j i ⊗ₜ[ℂ] bcGhostSVA.vacuum) a

def next : GhostPower (n+1) where
  space := P.space ⊗[ℂ] FockSF
  sva := tensorSVA P.sva bcGhostSVA P.par DSMor.parityCompatible_bcGhostSVA
    (DSMor.tensorGradingHyp_of_natSupported _ _ P.nat DSMor.natSupported_bcGhostSVA)
  par := parityCompatible_tensorSVA _ _ _ _ _
  nat := natSupported_tensorSVA _ _ _ _ _ P.nat DSMor.natSupported_bcGhostSVA
  nz := tensorSVA_vacuum_ne_zero _ _ _ _ _ P.nz (one_ne_zero : (1 : FockSF) ≠ 0)
  gen := P.nextGen
  odd a i := by
    cases a using Fin.cases with
    | zero =>
      exact tmul_mem_tenParity P.sva bcGhostSVA P.sva.vacuum_parity (singleton_odd i)
    | succ j =>
      exact tmul_mem_tenParity P.sva bcGhostSVA (P.odd j i) bcGhostSVA.vacuum_parity
  weight a i := by
    cases a using Fin.cases with
    | zero => simpa only [zero_add] using!
        tmul_mem_tenGrading_add P.sva bcGhostSVA P.sva.vacuum_mem (singleWeight i)
    | succ j => simpa only [add_zero] using!
        tmul_mem_tenGrading_add P.sva bcGhostSVA (P.weight j i) bcGhostSVA.vacuum_mem
  cov := translationCovariant_tensorSVA P.cov ComplexFermion.single.translation _ _ _
  product i j a d m hm := by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [nextGen, Fin.cases_zero, Fin.cases_succ, Fin.succ_inj, Fin.succ_ne_zero,
        Ne.symm (Fin.succ_ne_zero _), false_and, ite_false, mode_apply] <;>
      change tenY P.sva bcGhostSVA _ (-m-1) _ = _
    · have h := ComplexFermion.single.product 0 0 a d m hm
      simp only [ComplexFermion.single, true_and, mode_apply] at h
      rw [tenY_right_unit, h]
      simp only [true_and]
      split <;> first | rfl | exact TensorProduct.tmul_zero _ _
    · rename_i j
      rw [tenY_right_unit_parity P.sva bcGhostSVA (singleton_odd a) (P.odd j d),
        TensorVA.Ycoeff_vacuum_neg bcGhostSVA _ (by omega), TensorProduct.tmul_zero, smul_zero]
    · rw [tenY_left_unit, TensorVA.Ycoeff_vacuum_neg P.sva _ (by omega),
        TensorProduct.zero_tmul]
    · rename_i i j
      have h := P.product i j a d m hm
      rw [mode_apply] at h
      rw [tenY_left_unit, h]
      split <;> first | rfl | exact TensorProduct.zero_tmul _ _
  generated S hv hs x := by
    have right (z : FockSF) : P.sva.vacuum ⊗ₜ[ℂ] z ∈ S := by
      apply one.generated (S.comap (TensorProduct.mk ℂ _ _ P.sva.vacuum)) hv _ z
      intro i a k y hy
      change FockSF at y
      have e := hs 0 a k _ hy
      change tenY P.sva bcGhostSVA (P.sva.vacuum ⊗ₜ[ℂ] stWordSF [(0,a)]) k
        (P.sva.vacuum ⊗ₜ[ℂ] y) ∈ S at e
      rw [tenY_right_unit] at e
      exact e
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => exact S.add_mem hx hy
    | tmul y z =>
      apply P.generated (S.comap ((TensorProduct.mk ℂ _ _).flip z)) (right z) _ y
      intro i a k w hw
      have e := hs i.succ a k _ hw
      change tenY P.sva bcGhostSVA (P.gen i a ⊗ₜ[ℂ] bcGhostSVA.vacuum) k
        (w ⊗ₜ[ℂ] z) ∈ S at e
      rw [tenY_left_unit] at e
      exact e
  clean x hx h := by
    obtain ⟨v,hv,rfl⟩ := strip_weight P.sva P.nat hx (h 0)
    have e (a : Fin n) : mode (P.sva.Y (P.gen a 0)) 0 v = 0 := by
      have t := h a.succ
      change tenY P.sva bcGhostSVA (P.gen a 0 ⊗ₜ[ℂ] bcGhostSVA.vacuum) (-1)
        (v ⊗ₜ[ℂ] vacSF) = 0 at t
      rw [tenY_left_unit] at t
      exact cancel_vac t
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (P.clean v hv e)
    exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩

def power : (r : ℕ) → GhostPower (r+1)
  | 0 => one
  | r+1 => (power r).next

def fields : ComplexFermion.Family (Fin n) P.sva :=
  ⟨P.cov, P.gen, P.odd, P.weight, P.product⟩

def ground : Ground ℂ P.space (Fin n) :=
  groundOfGrading P.sva P.nat P.nz (fun a => mode (P.sva.Y (P.gen a 0)) 0) P.clean

/-- The generator index here starts with the newest pair. -/
theorem kernel (x : P.space) (hx : P.ground.H x = 0)
    (hb : ∀ a, mode (P.sva.Y (P.gen a 0)) 0 x = 0) :
    x ∈ Submodule.span ℂ {P.sva.vacuum} :=
  Submodule.mem_span_singleton.mpr ⟨P.ground.ε x, (P.ground.clean x hx hb).symm⟩

end GhostPower
end
end VOA.RelativeEnergy
