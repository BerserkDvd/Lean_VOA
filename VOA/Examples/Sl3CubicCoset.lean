/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.Sl3Instance
import VOA.Examples.CubicCoset
import VOA.Examples.DiagonalVirasoro
import VOA.Examples.TraceCubic

/-!
# The first higher-spin generator of the diagonal sl₃ coset

With a simple level-one second factor, the trace cubic gives a nonzero
weight-three primary independent of the derivative of the weight-two
state. Both universal and simple first factors are covered.
-/

namespace VOA.Sl3CubicCoset

open AffineGeneral AffineGeneral.VacuumCurrents
open scoped TensorProduct
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The primary equations, the central term and independence are all
statements about the actual tensor-product state-field map. -/
structure SpinThreePair (U : SuperVertexAlgebra M) (S : Submodule ℂ M)
    (ω u : M) (c : ℂ) : Prop where
  stress_mem : ω ∈ S
  virasoro : VirasoroModes U ω c
  central : mode (U.Y ω) 3 ω = (c / 2) • U.vacuum
  cubic_mem : u ∈ S
  nonzero : u ≠ 0
  primary : PrimaryThree U ω u
  independent : ∀ a : ℂ, u ≠ a • mode (U.Y ω) 0 ω

def charge (k : ℂ) : ℂ := 2 - 24 / ((k + 3) * (k + 4))

theorem charge_eq (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0) :
    centralChargeA sl3Data k + centralChargeA sl3Data 1 -
      centralChargeA sl3Data (k + 1) = charge k := by
  simp only [centralChargeA, Fintype.card_fin, charge, show sl3Data.h = 3 from rfl]
  rw [show k + 1 + 3 = k + 4 by ring]
  push_cast
  field_simp
  ring

theorem level_one : (1 : ℂ) + sl3Data.h ≠ 0 := by
  change (1 : ℂ) + 3 ≠ 0
  norm_num

theorem spin_three_of_ne_zero (k : ℂ) (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
    (X : VacuumCurrents AffineSl3.form k V.vacuum)
    (Y : VacuumCurrents AffineSl3.form 1 W.vacuum)
    (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)
    (hu : tensorCubic sl3Data (traceCubic (Fin 3)) X Y ≠ 0)
    (hx : V.conformalVector = sugawara sl3Data X) (hy : W.conformalVector = sugawara sl3Data Y)
    (rx : Realized V.toPreVertexAlgebra.toSuper X) (ry : Realized W.toPreVertexAlgebra.toSuper Y)
    (ha : ∀ n, X.Covariant (V.L n) n) (hb : ∀ n, Y.Covariant (W.L n) n) :
    SpinThreePair (ambient V W) (X.tensor Y).invariants
      (cosetOmega sl3Data V W X Y) (tensorCubic sl3Data (traceCubic (Fin 3)) X Y)
      (charge k) := by
  have hh : sl3Data.h ≠ 0 := by change (3 : ℂ) ≠ 0; norm_num
  have hkl : k + 1 + sl3Data.h ≠ 0 := by
    change k + 1 + 3 ≠ 0
    rw [show k + 1 + 3 = k + 4 by ring]
    exact hd
  have hω := cosetOmega_mem sl3Data V W X Y hh hk level_one hkl hx hy
  have ht := tensorCubic_mem sl3Data (traceCubic (Fin 3)) hh X Y
  have hp := tensorCubic_primary sl3Data (traceCubic (Fin 3)) V W X Y hh rx ry ha hb
  have e := coset_mode sl3Data V W X Y rx ry hω
  have hvira := coset_virasoro sl3Data V W X Y hh hk level_one hkl hx hy rx ry ha hb
  rw [charge_eq k hk hd] at hvira
  refine ⟨hω, hvira, ?_, ht, hu, hp, ?_⟩
  · have ce := e 2 (by decide)
    rw [show (2 : ℤ) + 1 = 3 by decide] at ce
    rw [ce, coset_second sl3Data V W X Y hx hy ha hb, charge_eq k hk hd]
    rfl
  · have he := (coset_mode sl3Data V W X Y rx ry ht 1 (by decide)).symm.trans
      (hp.2 1 (by decide))
    intro a
    rw [show (0 : ℤ) = -1 + 1 by decide, e (-1) le_rfl]
    exact ne_derivative V W (coset_weight sl3Data V W X Y hx hy ha hb)
      (coset_first sl3Data V W X Y hx hy ha hb) hu he a

theorem spin_three (k : ℂ) (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
    (X : VacuumCurrents AffineSl3.form k V.vacuum)
    (Y : VacuumCurrents AffineSl3.form 1 W.vacuum)
    (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0) (h0 : k ≠ 0) (h2 : 2 * k + 3 ≠ 0)
    (hv : V.vacuum ≠ 0) (hw : W.vacuum ≠ 0)
    (hx : V.conformalVector = sugawara sl3Data X) (hy : W.conformalVector = sugawara sl3Data Y)
    (rx : Realized V.toPreVertexAlgebra.toSuper X) (ry : Realized W.toPreVertexAlgebra.toSuper Y)
    (ha : ∀ n, X.Covariant (V.L n) n) (hb : ∀ n, Y.Covariant (W.L n) n) :
    SpinThreePair (ambient V W) (X.tensor Y).invariants
      (cosetOmega sl3Data V W X Y) (tensorCubic sl3Data (traceCubic (Fin 3)) X Y)
      (charge k) := by
  have hu := tensorCubic_ne_zero sl3Data (traceCubic (Fin 3)) V W X Y hv hw
    (traceCubic_sl3.trans_ne one_ne_zero) h0 hk h2 one_ne_zero level_one
    (by change 2 * (1 : ℂ) + 3 ≠ 0; norm_num)
  exact spin_three_of_ne_zero k V W X Y hk hd hu hx hy rx ry ha hb

abbrev levelOneVOA := simpleVOA sl3Data 1 level_one
abbrev levelOneAction := simple sl3Data 1 level_one

/-- Universal first factor and the actual simple quotient at level one. -/
theorem universal_pair (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)
    (h0 : k ≠ 0) (h2 : 2 * k + 3 ≠ 0) :
    SpinThreePair (ambient (affineVOA sl3Data k hk) levelOneVOA)
      ((universal sl3Data k).tensor levelOneAction).invariants
      (cosetOmega sl3Data (affineVOA sl3Data k hk) levelOneVOA (universal sl3Data k) levelOneAction)
      (tensorCubic sl3Data (traceCubic (Fin 3)) (universal sl3Data k) levelOneAction)
      (charge k) :=
  spin_three k (affineVOA sl3Data k hk) levelOneVOA (universal sl3Data k) levelOneAction
    hk hd h0 h2 (vacuumA_ne_zero sl3Data k) (simpleVOA_isSimple sl3Data 1 level_one).vacuum_ne_zero
    (universal_sugawara sl3Data k) (simple_sugawara sl3Data 1 level_one)
    (universal_realized sl3Data k hk) (simple_realized sl3Data 1 level_one)
    (universal_covariant sl3Data k hk) (simple_covariant sl3Data 1 level_one)

/-- Both factors simple. In particular this applies at all positive integral levels. -/
theorem simple_pair (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)
    (h0 : k ≠ 0) (h2 : 2 * k + 3 ≠ 0) :
    SpinThreePair (ambient (simpleVOA sl3Data k hk) levelOneVOA)
      ((simple sl3Data k hk).tensor levelOneAction).invariants
      (cosetOmega sl3Data (simpleVOA sl3Data k hk) levelOneVOA (simple sl3Data k hk) levelOneAction)
      (tensorCubic sl3Data (traceCubic (Fin 3)) (simple sl3Data k hk) levelOneAction)
      (charge k) :=
  spin_three k (simpleVOA sl3Data k hk) levelOneVOA (simple sl3Data k hk) levelOneAction
    hk hd h0 h2 (simpleVOA_isSimple sl3Data k hk).vacuum_ne_zero
    (simpleVOA_isSimple sl3Data 1 level_one).vacuum_ne_zero
    (simple_sugawara sl3Data k hk) (simple_sugawara sl3Data 1 level_one)
    (simple_realized sl3Data k hk) (simple_realized sl3Data 1 level_one)
    (simple_covariant sl3Data k hk) (simple_covariant sl3Data 1 level_one)

end
end VOA.Sl3CubicCoset
