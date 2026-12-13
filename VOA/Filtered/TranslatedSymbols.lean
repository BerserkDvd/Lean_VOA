/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.LeadingSymbol
import VOA.Core.Reconstruction

/-!
# Length bounds for translated normal products

Taking a translation does not increase the number of fields. At a
bound charging one additional unit for a translation, its symbol is zero.
-/

namespace VOA.LeadingSymbol
open Sl2SemiInfinite
noncomputable section
variable {V R : Type*} [AddCommGroup V] [Module ℂ V] [CommRing R] [Algebra ℂ R]
  (S : LeadingSymbol V R) (W : VertexOperatorAlgebra V)
  {x y : V} {a b : ℕ} {f g : PowerSeries R}
local notation "U" => W.toPreVertexAlgebra.toSuper

theorem represents_vacuum : S.Represents U 0 W.vacuum 1 := by
  intro n v p hv i
  change S.has (0+n) (W.Y W.vacuum i v) _
  rw [W.vacuum_Y, FormalDist.one_apply, zero_add]
  by_cases h : i = 0
  · subst i
    simpa [seriesCoeff] using hv
  rw [ite_eq_right h, LinearMap.zero_apply]
  have hz : seriesCoeff (1 : PowerSeries R) i = 0 := by
    rw [seriesCoeff]
    split
    · rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
    · rfl
  rw [hz, zero_mul]
  exact S.zero n

theorem represents_translate (hx : S.Represents U a x f) :
    S.Represents U (a+1) (W.toPreVertexAlgebra.T x) 0 := by
  intro n v p hv i
  have h := S.raise (S.smul ((i:ℂ)+1) (hx n v p hv (i+1)))
  change S.has (a+1+n) (W.Y (W.toPreVertexAlgebra.T x) i v) _
  have he := W.mode_Y_T x (-i-1)
  rw [mode_apply, mode_apply, show -(-i-1)-1 = i by omega,
    show -(-i-1-1)-1 = i+1 by omega, show -(-i-1) = i+1 by omega] at he
  rw [he, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_add, Int.cast_one,
    show a+1+n = a+n+1 by omega]
  simpa only [seriesCoeff, map_zero, ite_self, zero_mul] using! h

theorem represents_translates (hx : S.Represents U a x f) (r : ℕ) :
    S.Represents U (a+r) ((W.toPreVertexAlgebra.T ^ r) x) (if r = 0 then f else 0) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ite_eq_right (by omega), ← Nat.add_assoc]
    exact S.represents_translate W ih

theorem represents_negative (H : TranslationCovariant U)
    (hx : S.Represents U a x f) (hy : S.Represents U b y g) (r : ℕ) :
    S.Represents U (a+r+b) (mode (W.Y x) (-(r:ℤ)-1) y)
      (if r = 0 then f*g else 0) := by
  have hn := S.represents_normal U H (DSMor.mem_parity_zero_toSuper _ _)
    (DSMor.mem_parity_zero_toSuper _ _) (S.represents_translates W hx r) hy
  by_cases hr : r = 0
  · subst r
    simpa using! hn
  have hfac : (r.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have e : mode ((U).Y ((W.toPreVertexAlgebra.T ^ r) x)) (-1) y =
      (r.factorial : ℂ) • mode (W.Y x) (-(r:ℤ)-1) y := by
    have t := W.smul_Tpow_neg_one x y r
    rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast] at t
    exact t
  rw [ite_eq_right hr, zero_mul, e] at hn
  have h := S.represents_smul U (r.factorial:ℂ)⁻¹ hn
  rw [ite_eq_right hr]
  rwa [inv_smul_smul₀ hfac, smul_zero] at h

theorem represents_sum_on {ι : Type*} (s : Finset ι) {u : ι → V} {z : ι → PowerSeries R}
    (h : ∀ i ∈ s, S.Represents U a (u i) (z i)) :
    S.Represents U a (∑ i ∈ s, u i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n v r hv i
    simpa [seriesCoeff] using! S.zero (a+n)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact S.represents_add U (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- If a sequence is obtained by exponentiating the integrated creation
modes of x, only repeated first creation survives at maximal length. -/
theorem represents_exponential (H : TranslationCovariant U)
    (hx : S.Represents U 1 x f) (z : ℕ → V) (hz : z 0 = W.vacuum)
    (he : ∀ d : ℕ, (d:ℂ) • z d =
      ∑ r ∈ Finset.range d, mode (W.Y x) (-(r:ℤ)-1) (z (d-(r+1)))) (d : ℕ) :
    S.Represents U d (z d) ((d.factorial:ℂ)⁻¹ • f^d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa [hz] using S.represents_vacuum W
    | succ n =>
      let w (r : ℕ) := if r = 0 then f * ((n.factorial:ℂ)⁻¹ • f^n) else 0
      have hw (r : ℕ) (hr : r ∈ Finset.range (n+1)) :
          S.Represents U (n+1) (mode (W.Y x) (-(r:ℤ)-1) (z (n+1-(r+1)))) (w r) := by
        have le := Finset.mem_range.mp hr
        have e := S.represents_negative W H hx (ih (n+1-(r+1)) (by omega)) r
        rw [show 1+r+(n+1-(r+1)) = n+1 by omega] at e
        by_cases h : r = 0
        · subst r
          simpa [w] using e
        · simpa only [w, ite_eq_right h] using e
      have h := S.represents_sum_on W (Finset.range (n+1)) hw
      have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have e := S.represents_smul U (↑(n+1:ℕ):ℂ)⁻¹ h
      rw [← he, inv_smul_smul₀ hn, Finset.sum_eq_single_of_mem 0
        (Finset.mem_range.mpr (by omega)) (fun r _ hr => by simp [w, hr])] at e
      simp only [w, ite_eq_left rfl, mul_smul_comm, smul_smul, ← pow_succ'] at e
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      exact e

end
end VOA.LeadingSymbol
