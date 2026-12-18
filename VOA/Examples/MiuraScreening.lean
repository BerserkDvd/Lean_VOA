/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnScreening
import VOA.Examples.DSSlnWAlgebra

/-!
# The Miura algebra `W_N` is killed by the screening operators

For every `N ≥ 2` and every `α ≠ −1`, the states of `W_N = Miura.wAlgebra α`, as polynomials in
the `N` free bosons at level `α + 1`, are killed by the `N − 1` screening operators

  `S_i = vop (scrCharge i (i+1)) (α + 1)⁻¹ 0`,

the zero modes of the vertex operators of charges `e_j − e_{j+1}` at `β = 1/(α + 1)`
(`Examples.HeisenbergNVertexOperator`).

This is one half of the characterization of `W_N` by screening operators of Feigin and Frenkel.
The proof goes through the Drinfeld–Sokolov reduction: every state of `W_N` is the Miura image
of a cocycle in the span of the hatted monomials (`DSSln.Data.commutant_le_imS`), and the Miura
image of such a cocycle is killed by the screening operators
(`DSSln.Data.vop_miura_eq_zero`).

## Main declarations

* `DSSln.Data.vop_imS_eq_zero` — the statement for a freely generated complex.
* `DSSln.vop_wAlgebra_eq_zero` — **`W_N` lies in the joint kernel of the screening
  operators.**
-/

namespace VOA.DSSln

open Miura HeisenbergN

noncomputable section

namespace Data

variable {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ) (hF : D.Free)

/-- The image of the Miura map on the cohomology is killed by the screening operators. -/
theorem vop_imS_eq_zero {i i' : Fin N} (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0)
    {x : FockN N} (hx : x ∈ D.imS hF) : vop (scrCharge i i') (ℓ + N)⁻¹ 0 x = 0 := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact D.vop_miura_eq_zero hF hi hκ (Data.wSpan_le_hatSpan hF hw) (D.Q_wSpan hw)

end Data

/-- The statement for the parameter `α = ℓ + N − 1` of the reduction at level `ℓ`. -/
theorem vop_wAlgebra_level (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) {i i' : Fin (n + 2)}
    (hi : i'.val = i.val + 1)
    (x : ModeCommutant.commutant
      (Miura.algebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2))
      {Miura.genS (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) 1}) :
    vop (scrCharge i i') (ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1)⁻¹ 0
      ((x : (Miura.subalgebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2)).carrier) :
        FockN (n + 2)) = 0 := by
  have hκ : ℓ + ((n + 2 : ℕ) : ℂ) ≠ 0 := by
    have h := alpha_ne n ℓ hℓ
    rwa [sub_add_cancel] at h
  rw [sub_add_cancel]
  exact (dsData n ℓ hℓ).vop_imS_eq_zero (dsData_free n ℓ hℓ) hi hκ
    ((dsData n ℓ hℓ).commutant_le_imS (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) (by omega) x)

/-- **The Miura algebra `W_N` lies in the joint kernel of the screening operators**, for every
`N = n + 2` and every `α ≠ −1`: the zero mode of the vertex operator of the charge of a simple
root, at `β = 1/(α + 1)`, kills every state of `W_N`. -/
theorem vop_wAlgebra_eq_zero (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) {i i' : Fin (n + 2)}
    (hi : i'.val = i.val + 1)
    (x : ModeCommutant.commutant (Miura.algebra α hα (n + 2)) {Miura.genS α hα (n + 2) 1}) :
    vop (scrCharge i i') (α + 1)⁻¹ 0
      ((x : (Miura.subalgebra α hα (n + 2)).carrier) : FockN (n + 2)) = 0 := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ℂ, α = ℓ + ((n + 2 : ℕ) : ℂ) - 1 :=
    ⟨α + 1 - ((n + 2 : ℕ) : ℂ), by ring⟩
  have hℓ : ℓ + (slD n).h ≠ 0 := by
    rw [slD_h]
    rw [sub_add_cancel] at hα
    convert hα using 1
    push_cast
    ring
  exact vop_wAlgebra_level n ℓ hℓ hi x

end

end VOA.DSSln
