/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.LeadingSymbol
import VOA.Examples.CurrentInvariants
import VOA.Examples.CosetStressModes

/-!
# Leading series of quadratic and cubic currents
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2SemiInfinite InvariantCubic
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : LieData κ ι)
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {R : Type*} [CommRing R] [Algebra ℂ R]
  {k l : ℂ} (J : 𝔤 →ₗ[ℂ] PowerSeries R)
  (S : LeadingSymbol M R) (U : SuperVertexAlgebra M)
  (H : TranslationCovariant U) (he : ∀ x, x ∈ U.parity 0)
  (A : VacuumCurrents κ k U.vacuum) (B : VacuumCurrents κ l U.vacuum)

/-- An affine action with prescribed first-order current symbols. -/
structure CurrentSymbols : Prop where
  realized : Realized U A
  current : ∀ x, S.Represents U 1 (A.op (-1) x U.vacuum) (J x)

theorem symbols_diagonal (hc : A.Commutes B)
    (ha : CurrentSymbols J S U A) (hb : CurrentSymbols 0 S U B) :
    CurrentSymbols J S U (A.diagonal B hc) := by
  constructor
  · intro n x
    simp only [diagonal, LinearMap.add_apply, map_add, mode_add, ha.realized n x,
      hb.realized n x]
  · intro x
    have h := S.represents_add U (ha.current x) (hb.current x)
    rw [LinearMap.zero_apply, add_zero] at h
    exact h

private theorem represents_sub {a b : M} {f g : PowerSeries R} {d : ℕ}
    (hx : S.Represents U d a f) (hy : S.Represents U d b g) :
    S.Represents U d (a - b) (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    S.represents_add U hx (S.represents_smul U (-1) hy)

include H he

theorem symbols_sugawara (ha : CurrentSymbols J S U A) :
    S.Represents U 2 (sugawara D A) ((2 * (k + D.h))⁻¹ • CurrentInvariants.quadratic D J) := by
  apply S.represents_smul
  apply S.represents_sum
  intro i
  have h := S.represents_normal U H (he _) (he _) (ha.current (D.basis i))
    (ha.current (D.dual i))
  rw [ha.realized (-1) (D.basis i)] at h
  exact h

theorem symbols_cube (t : InvariantCubic 𝔤) (G : 𝔤 →ₗ[ℂ] PowerSeries R)
    (ha : CurrentSymbols J S U A) (hb : CurrentSymbols G S U B) :
    S.Represents U 3 (cube D t (A.op (-1)) (B.op (-1)) U.vacuum)
      (eval D t fun x y z => J x * (J y * G z)) := by
  unfold cube eval
  apply S.represents_sum
  intro i
  apply S.represents_sum
  intro j
  apply S.represents_sum
  intro m
  apply S.represents_smul
  have h := S.represents_normal U H (he _) (he _) (ha.current (D.basis j))
    (hb.current (D.basis m))
  rw [ha.realized (-1) (D.basis j)] at h
  have e := S.represents_normal U H (he _) (he _) (ha.current (D.basis i)) h
  rw [ha.realized (-1) (D.basis i)] at e
  exact e

/-- Only the pure first-factor cubic survives at length three. -/
theorem symbols_cubic (t : InvariantCubic 𝔤)
    (ha : CurrentSymbols J S U A) (hb : CurrentSymbols 0 S U B) :
    S.Represents U 3 (cubic D t A B)
      ((l * (2 * l + D.h) * (l + D.h)) • CurrentInvariants.cubic D t J) := by
  have e := represents_sub S U
    (S.represents_add U (represents_sub S U
      (S.represents_smul U (l * (2 * l + D.h) * (l + D.h))
        (symbols_cube D J S U H he A A t J ha ha))
      (S.represents_smul U (3 * (k + D.h) * (2 * l + D.h) * (l + D.h))
        (symbols_cube D J S U H he A B t 0 ha hb)))
      (S.represents_smul U (3 * (k + D.h) * (2 * k + D.h) * (l + D.h))
        (symbols_cube D 0 S U H he B A t J hb ha)))
    (S.represents_smul U (k * (k + D.h) * (2 * k + D.h))
      (symbols_cube D 0 S U H he B B t 0 hb hb))
  simpa only [cubic, CurrentInvariants.cubic, eval, LinearMap.zero_apply, mul_zero,
    zero_mul, smul_zero, Finset.sum_const_zero, sub_zero, add_zero] using e

omit H he in
theorem symbols_difference
    (T : TranslationCovariant U) (even : ∀ x, x ∈ U.parity 0)
    (hc : A.Commutes B) (ha : CurrentSymbols J S U A) (hb : CurrentSymbols 0 S U B) :
    S.Represents U 2
      (sugawara D A + sugawara D B - sugawara D (A.diagonal B hc))
      (((2 * (k + D.h))⁻¹ - (2 * (k + l + D.h))⁻¹) • CurrentInvariants.quadratic D J) := by
  have h := represents_sub S U
    (S.represents_add U (symbols_sugawara D J S U T even A ha)
      (symbols_sugawara D 0 S U T even B hb))
    (symbols_sugawara D J S U T even _ (symbols_diagonal J S U A B hc ha hb))
  simpa only [CurrentInvariants.quadratic, LinearMap.zero_apply, zero_mul,
    Finset.sum_const_zero, smul_zero, add_zero, sub_smul] using h

end
end VOA.AffineGeneral.VacuumCurrents
