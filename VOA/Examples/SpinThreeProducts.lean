/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.SpinThreeWard

/-!
# Recognition of the Zamolodchikov W₃ singular products

In weight four the two positive Virasoro modes separate the three
descendants unless 22 + 5c vanishes. This pins down the nonlinear term
without computing the OPE of two composite fields.
-/

namespace VOA.SpinThree
open Sl2SemiInfinite Sl2CosetConcrete AffineGeneral.VacuumCurrents
open Module (End)
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {U : SuperVertexAlgebra M} {H : TranslationCovariant U} {ω w : M} {c : ℂ}

local notation "L" => fun n : ℤ => mode (U.Y ω) (n + 1)
local notation "P" => fun n : ℤ => mode (U.Y w) n w
local notation "D" => H.T

/-- The standard quasi-primary of weight four. -/
def quasiPrimary (H : TranslationCovariant U) (ω : M) : M :=
  mode (U.Y ω) (-1) ω - (3/10 : ℂ) • H.T (H.T ω)

/-- Singular part of W(z)W(w), in the normalization of central term c/3. -/
structure Products (H : TranslationCovariant U) (ω w : M) (c : ℂ) : Prop where
  high : ∀ j : ℕ, 6 ≤ j → mode (U.Y w) j w = 0
  sixth : mode (U.Y w) 5 w = (c / 3) • U.vacuum
  fifth : mode (U.Y w) 4 w = 0
  fourth : mode (U.Y w) 3 w = (2 : ℂ) • ω
  third : mode (U.Y w) 2 w = H.T ω
  second : mode (U.Y w) 1 w =
    (32/(22 + 5 * c)) • quasiPrimary H ω + (3/10 : ℂ) • H.T (H.T ω)
  first : mode (U.Y w) 0 w =
    (16/(22 + 5 * c)) • H.T (quasiPrimary H ω) + (1/15 : ℂ) • H.T (H.T (H.T ω))

namespace Pair

variable (B : Pair H ω w c)
include B

theorem quasi_one : (L) 1 (quasiPrimary H ω) = 0 := by
  unfold quasiPrimary
  change (L) 1 ((L) (-2) ω - _) = _
  rw [map_sub, map_smul, B.square1, B.ddt1]
  module

theorem quasi_two : (L) 2 (quasiPrimary H ω) = ((22 + 5 * c)/5) • ω := by
  unfold quasiPrimary
  change (L) 2 ((L) (-2) ω - _) = _
  rw [map_sub, map_smul, B.square2, B.ddt2]
  module

theorem separate_four (hc : 22 + 5 * c ≠ 0) (ht : ω ≠ 0) (hw : w ≠ 0)
    (S : Submodule ℂ M) [FiniteDimensional ℂ S] (hd : Module.finrank ℂ S ≤ 3)
    (hq : quasiPrimary H ω ∈ S) (hu : D (D ω) ∈ S) (hv : D w ∈ S)
    {x : M} (hx : x ∈ S) (h1 : (L) 1 x = 0) (h2 : (L) 2 x = 0) :
    x = 0 := by
  by_contra hne
  let f : Fin 4 → S := ![⟨_, hq⟩, ⟨_, hu⟩, ⟨_, hv⟩, ⟨_, hx⟩]
  have hi : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro a e
    have h := congrArg S.subtype e
    simp only [Fin.sum_univ_four, f, Matrix.cons_val, map_add, map_smul, map_zero,
      Submodule.subtype_apply] at h
    have p := congrArg ((L) 1) h
    simp only [map_add, map_smul, B.quasi_one, B.ddt1, B.dw1, h1, map_zero,
      smul_zero, zero_add, add_zero] at p
    have p' := congrArg ((L) 1) p
    simp only [map_add, map_smul, B.dt1, B.primary.2 1 (by decide),
      map_zero, smul_zero, add_zero] at p'
    have hu' : a 1 = 0 := (smul_eq_zero.mp p').resolve_right (by simp [ht])
    rw [hu', zero_smul, zero_add] at p
    have hv' : a 2 = 0 := (smul_eq_zero.mp p).resolve_right (by simp [hw])
    rw [hu', hv', zero_smul, zero_smul, add_zero, add_zero] at h
    have r := congrArg ((L) 2) h
    simp only [map_add, map_smul, B.quasi_two, h2, map_zero, smul_zero, add_zero] at r
    have hq' : a 0 = 0 := (smul_eq_zero.mp r).resolve_right (by simp [hc, ht])
    rw [hq', zero_smul, zero_add] at h
    have hx' := (smul_eq_zero.mp h).resolve_right hne
    intro i
    fin_cases i <;> assumption
  have := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem fourth (hc : c ≠ 0) (hv : U.vacuum ≠ 0)
    (hs : ∃ r : ℂ, (P) 3 = r • ω) (h5 : (P) 5 = (c / 3) • U.vacuum) :
    (P) 3 = (2 : ℂ) • ω := by
  obtain ⟨r, hr⟩ := hs
  have h := B.ward 2 3 (by decide)
  rw [hr, map_smul, B.stress_two, show (2 : ℤ) + 3 = 5 by decide, h5,
    smul_smul, smul_smul] at h
  have e := smul_left_injective ℂ hv h
  push_cast at e
  rw [hr, show r = 2 by apply mul_right_cancel₀ hc; linear_combination 2 * e]


/-- The graded recognition criterion only needs an upper bound in
weight four and a line containing the weight-two self-product. -/
theorem recognize (hc : c ≠ 0) (hd : 22 + 5 * c ≠ 0)
    (hv : U.vacuum ≠ 0) (hw : w ≠ 0)
    (hi : ∀ j : ℕ, 6 ≤ j → (P) j = 0) (h5 : (P) 5 = (c / 3) • U.vacuum)
    (h4 : (P) 4 = 0) (hs : ∃ r : ℂ, (P) 3 = r • ω)
    (S : Submodule ℂ M) [FiniteDimensional ℂ S] (hr : Module.finrank ℂ S ≤ 3)
    (hq : mode (U.Y ω) (-1) ω ∈ S) (hu : D (D ω) ∈ S) (hx : D w ∈ S)
    (hy : (P) 1 ∈ S) : Products H ω w c := by
  have ht : ω ≠ 0 := by
    intro h
    have e := B.stress_two
    rw [h, map_zero] at e
    exact (smul_ne_zero (div_ne_zero hc two_ne_zero) hv) e.symm
  have h3 := B.fourth hc hv hs h5
  obtain ⟨h2, h0⟩ := even_products H B.evenW hi h4 h5
  rw [h3, map_smul] at h2
  have e2 : (P) 2 = D ω := by rw [h2]; module
  have hq' : quasiPrimary H ω ∈ S := S.sub_mem hq (S.smul_mem _ hu)
  have e1 : (P) 1 =
      (32/(22 + 5 * c)) • quasiPrimary H ω + (3/10 : ℂ) • D (D ω) := by
    apply sub_eq_zero.mp
    apply B.separate_four hd ht hw S hr hq' hu hx
      (S.sub_mem hy (S.add_mem (S.smul_mem _ hq') (S.smul_mem _ hu)))
    · rw [map_sub, map_add, map_smul, map_smul, B.quasi_one, B.ddt1, B.ward 1 1 (by decide),
        show (1 : ℤ) + 1 = 2 by decide, e2]
      push_cast
      module
    · rw [map_sub, map_add, map_smul, map_smul, B.quasi_two, B.ddt2, B.ward 2 1 (by decide),
        show (2 : ℤ) + 1 = 3 by decide, h3, smul_smul, smul_smul,
        show 32 / (22 + 5 * c) * ((22 + 5 * c)/5) = 32/5 by field_simp]
      push_cast
      module
  refine ⟨hi, h5, h4, h3, e2, e1, ?_⟩
  change (P) 0 = _
  rw [h0, e1, e2, h3]
  simp only [map_add, map_smul]
  module

theorem scale (r : ℂ) : Pair H ω (r • w) c where
  evenT := B.evenT
  evenW := Submodule.smul_mem _ _ B.evenW
  vir := B.vir
  transT := B.transT
  transW := by rw [map_smul, B.transW, map_smul]
  primary := ⟨by rw [map_smul, B.primary.1, smul_comm],
    fun n hn => by rw [map_smul, B.primary.2 n hn, smul_zero]⟩

end Pair
end
end VOA.SpinThree
