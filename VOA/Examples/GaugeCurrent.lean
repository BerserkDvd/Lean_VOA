/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.AdjointGhost
import VOA.Examples.GhostDetection

/-!
# Diagonal matter and ghost currents

All fields may live in one ambient translated superalgebra. The matter
current is the sum of the two gauged currents, independent of the bc fields.
The only singular products required as input are those of the matter action.
-/

namespace VOA.AffineGeneral
open ComplexFermion Sl2SemiInfinite
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
  {e : Module.Basis ι ℂ 𝔤} {F : Family ι W}

/-- A matter current commuting with the charged family, whose level is minus the Killing form.
Integral weights are nonnegative; other weights are not restricted. -/
structure Gauge (e : Module.Basis ι ℂ 𝔤) (F : Family ι W) where
  nonneg : ∀ n : ℤ, n < 0 → W.grading n = ⊥
  K : ι → V
  even : ∀ a, K a ∈ W.parity 0
  wt : ∀ a, K a ∈ W.grading 1
  free : ∀ i t a m, 0 ≤ m → mode (W.Y (F.gen i t)) m (K a) = 0
  simple : ∀ a j, mode (W.Y (K a)) 0 (K j) = ∑ i, structureConstant e a j i • K i
  double : ∀ a j, mode (W.Y (K a)) 1 (K j) = -killingForm ℂ 𝔤 (e a) (e j) • W.vacuum

namespace Gauge
variable (A : Gauge e F)
local notation "b" => F.ψ
local notation "c" => F.χ
local notation "J" => adjointGhost e F
local notation "f" => structureConstant e
local notation "Y" => W.Y


def total (a : ι) := A.K a + J a

theorem ghost_wt (a : ι) : J a ∈ W.grading 1 := by
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ?_
  have h := W.grading_mode _ (F.weight i 0) _ (F.weight j 1) (-1)
  norm_num at h
  exact h

theorem total_wt (a : ι) : A.total a ∈ W.grading 1 :=
  Submodule.add_mem _ (A.wt a) (ghost_wt _)

theorem total_even (a : ι) : A.total a ∈ W.parity 0 :=
  Submodule.add_mem _ (A.even a) (F.even _)

theorem ghost_neutral (a : ι) : F.number (J a) = 0 := by
  change -(mode (Y (F.state 1)) 0 (F.bare 1 (adMatrix e a))) = 0
  rw [F.ward_zero, one_mul, mul_one, sub_self, map_zero, neg_zero]

theorem neutral (a : ι) : F.number (A.K a) = 0 :=
  F.number_zero _ (fun i => A.free i 0 a) (fun i => A.free i 1 a)

theorem total_neutral (a : ι) : F.number (A.total a) = 0 := by
  rw [total, map_add, A.neutral, ghost_neutral, zero_add]

theorem commute {p : ZMod 2} {x y : V} (T : TranslationCovariant W)
    (hx : x ∈ W.parity p) (hy : y ∈ W.parity 0)
    (h : ∀ m, 0 ≤ m → mode (Y x) m y = 0) (m n : ℤ) (v : V) :
    mode (Y y) n (mode (Y x) m v) = mode (Y x) m (mode (Y y) n v) := by
  have e := T.mode_commutator_bound hx hy 0 (fun j _ => h j (by omega)) m n
  simp only [koszul_zero_right, one_smul, Finset.range_zero, Finset.sum_empty,
    sub_eq_zero] at e
  exact LinearMap.congr_fun e.symm v

theorem swap {p : ZMod 2} {x y : V} (T : TranslationCovariant W)
    (hx : x ∈ W.parity p) (hy : y ∈ W.parity 0)
    (h : ∀ m, 0 ≤ m → mode (Y x) m y = 0) (m : ℤ) (hm : 0 ≤ m) :
    mode (Y y) m x = 0 := by
  have e := commute T hx hy h (-1) m W.vacuum
  rw [(W.creation _).1, (W.creation _).2 m hm, map_zero] at e
  exact e

theorem mixed (a j : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (Y (A.K a)) m (J j) = 0 := by
  change mode (Y (A.K a)) m (∑ i, ∑ r, f j r i • mode (Y (b i)) (-1) (c r)) = 0
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
  rw [commute F.translation (F.odd i 0) (A.even a) (A.free i 0 a),
    swap F.translation (F.odd r 1) (A.even a) (A.free r 1 a) m hm, map_zero, smul_zero]

theorem reverse_mixed (a j : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (Y (J a)) m (A.K j) = 0 :=
  swap F.translation (A.even j) (F.even _) (A.mixed j a) m hm

theorem total_simple (a j : ι) :
    mode (Y (A.total a)) 0 (A.total j) = ∑ i, f a j i • A.total i := by
  simp only [total, map_add, mode_add, LinearMap.add_apply, A.mixed _ _ 0 le_rfl,
    A.reverse_mixed _ _ 0 le_rfl, A.simple, ghost_simple, zero_add, add_zero,
    smul_add, Finset.sum_add_distrib]

theorem total_double (a j : ι) :
    mode (Y (A.total a)) 1 (A.total j) = 0 := by
  simp only [total, map_add, mode_add, LinearMap.add_apply, A.mixed _ _ 1 (by decide),
    A.reverse_mixed _ _ 1 (by decide), A.double, ghost_double, zero_add, add_zero,
    neg_smul, neg_add_cancel]

theorem high (nonneg : ∀ n : ℤ, n < 0 → W.grading n = ⊥) {x y : V}
    (hx : x ∈ W.grading 1) (hy : y ∈ W.grading 1) (m : ℤ) (hm : 2 ≤ m) :
    mode (Y x) m y = 0 := by
  have h := W.grading_mode _ hx _ hy m
  rw [show 1 + 1 - (m : ℂ) - 1 = ((1 - m : ℤ) : ℂ) by push_cast; ring,
    nonneg _ (by omega)] at h
  exact h

theorem total_positive (a j : ι) (m : ℤ) (hm : 1 ≤ m) :
    mode (Y (A.total a)) m (A.total j) = 0 := by
  rcases eq_or_lt_of_le hm with rfl | h
  · exact A.total_double _ _
  · exact high A.nonneg (A.total_wt a) (A.total_wt j) m (by omega)

theorem b_total (i a : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (Y (b i)) m (A.total a) = if m = 0 then -(∑ j, f a i j • b j) else 0 := by
  rw [total, map_add, A.free i 0 a m hm, zero_add]
  exact F.reverse_ψ _ i m hm

end Gauge
end
end VOA.AffineGeneral
