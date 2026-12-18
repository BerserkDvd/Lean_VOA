/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.CosetVOA
import VOA.Core.HeisenbergVector

/-!
# A primary Heisenberg current is a coset denominator

Let `h` be a state of a vertex operator algebra whose only singular self-product is
`h₍₁₎h = k·𝟙` with `k ≠ 0`.  Its quadratic stress tensor `d = (1/2k) h₍₋₁₎h` is a Virasoro
vector of central charge one (`heisenbergTensor_virasoro`).  If `h` moreover has weight one
and is primary for the ambient stress tensor, then `ω − d` commutes with `h`, so the commutant
of `h` is a vertex operator algebra of central charge `c − 1`.

Both stress tensors act on the current in the same way: for `n ≥ 0`,

  `d₍ₙ₎h = h₍ₙ₋₂₎𝟙 = ω₍ₙ₎h`.

The first equality needs only the self-products; the second is the statement that `h` is
primary of weight one.

`Classification.COne.HeisenbergCoset` reaches the same conclusion for a current of level one in
a strongly rational vertex operator algebra, where primarity is automatic.  Here primarity is a
hypothesis and the level is any nonzero number, as needed for free bosons with a background
charge, where a current need not be primary (`Examples.MiuraWAlgebra`).

## Main results

* `heisenbergTensor_smul_current` — `d₍ₙ₎h = h₍ₙ₋₂₎𝟙` for `n ≥ 0`.
* `conformalVector_smul_primary_one` — `ω₍ₙ₎h = h₍ₙ₋₂₎𝟙` for `n ≥ 0`, when `h` is primary of
  weight one.
* `heisenbergDenominator` — the resulting `ModeCommutant.Denominator`, whose `coset` is the
  commutant of `h` with central charge `c − 1`.
-/

namespace VOA

open VertexOperatorAlgebra ModeCommutant

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {h : V} {k : ℂ}

/-- The quadratic stress tensor acts on its current by `d₍ₙ₎h = h₍ₙ₋₂₎𝟙` for `n ≥ 0`:
`d₍₀₎h = Th`, `d₍₁₎h = h`, and the higher products vanish. -/
theorem heisenbergTensor_smul_current (hk : k ≠ 0)
    (hh : ∀ i : ℤ, 0 ≤ i → W.smul h i h = if i = 1 then k • W.vacuum else 0)
    (n : ℤ) (hn : 0 ≤ n) :
    W.smul (heisenbergTensor W h k) n h = W.smul h (n - 2) W.vacuum := by
  have e := heisenbergTensor_creation hk hh n W.vacuum
  rw [PreVertexAlgebra.smul_vacuum_neg_one, W.smul_vacuum_nonneg _ hn,
    PreVertexAlgebra.smul_zero_right, zero_add] at e
  exact e

/-- The ambient stress tensor acts on a primary state of weight one by `ω₍ₙ₎h = h₍ₙ₋₂₎𝟙` for
`n ≥ 0`: `L₋₁h = Th`, `L₀h = h`, `L₁h = 0`, and the higher modes vanish by weight. -/
theorem conformalVector_smul_primary_one (hwt : h ∈ W.grading 1)
    (hprim : W.smul W.conformalVector 2 h = 0) (n : ℤ) (hn : 0 ≤ n) :
    W.smul W.conformalVector n h = W.smul h (n - 2) W.vacuum := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | h3
  · have hT := DFunLike.congr_fun W.T_eq_Lneg1 h
    rw [PreVertexAlgebra.T_apply] at hT
    exact hT.symm
  · have h0 := W.L0_grading h hwt
    rw [Int.cast_one, one_smul] at h0
    rw [show (1 : ℤ) - 2 = -1 from by decide, PreVertexAlgebra.smul_vacuum_neg_one]
    exact h0
  · rw [hprim, show (2 : ℤ) - 2 = 0 from by decide, W.smul_vacuum_nonneg _ le_rfl]
  · have hm := W.smul_mem_grading W.conformal_mem hwt n
    rw [W.positivity _ (by omega), Submodule.mem_bot] at hm
    rw [hm, W.smul_vacuum_nonneg _ (by omega)]

/-- **A primary Heisenberg current of weight one is a coset denominator.**  Its quadratic
stress tensor has central charge one, and the difference from the ambient stress tensor
commutes with the current. -/
theorem heisenbergDenominator (hk : k ≠ 0)
    (hh : ∀ i : ℤ, 0 ≤ i → W.smul h i h = if i = 1 then k • W.vacuum else 0)
    (hwt : h ∈ W.grading 1) (hprim : W.smul W.conformalVector 2 h = 0) :
    Denominator W {h} (heisenbergTensor W h k) 1 := by
  apply Denominator.of_generators
  · have h1 := subset_iterProdSpan W {h} (Set.mem_singleton h)
    exact (iterProdSpan W {h}).smul_mem (1 / (2 * k))
      (smul_mem_iterProdSpan W {h} (Set.mem_singleton h) (le_refl 1) h1)
  · exact heisenbergTensor_virasoro hk hh
  · rintro _ rfl n hn
    rw [heisenbergTensor_smul_current hk hh n hn,
      conformalVector_smul_primary_one hwt hprim n hn]

/-- The commutant of a primary Heisenberg current of weight one has central charge `c − 1`. -/
theorem heisenbergDenominator_centralCharge (hk : k ≠ 0)
    (hh : ∀ i : ℤ, 0 ≤ i → W.smul h i h = if i = 1 then k • W.vacuum else 0)
    (hwt : h ∈ W.grading 1) (hprim : W.smul W.conformalVector 2 h = 0) :
    (heisenbergDenominator hk hh hwt hprim).coset.centralCharge = W.centralCharge - 1 :=
  Denominator.centralCharge _

end VOA
