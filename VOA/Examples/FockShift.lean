/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MiuraFock
import VOA.Modules.ModuleOfFields

/-!
# Shifts of the Fock modules of the bosons

The Fock module `F_p` of momentum `p : Fin N → ℂ` is the algebra of `N` free bosons, shifted by a
current (`Miura.fock`).  Here the shifts are composed: the shift of `F_p` by the current of the
momentum `q` is `F_{p+q}` (`Miura.fock_shift_mode`).  In terms of modes, with Li's operators `E_k`
of the current of `q`,

  `u₍ₙ₎` on `F_{p+q}` is `∑_k (E_k u)₍ₙ₋ₖ₎` on `F_p`   (`Miura.fock_add_mode`).

The two modules have the same modes of the bosons, and the bosons generate the algebra
(`Miura.generatedBy_bosons`).

## Main declarations

* `Miura.generatedBy_bosons` — the bosons generate the algebra.
* `Miura.fock_shift_mode`, **`Miura.fock_add_mode`** — the composition of two shifts.
-/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

variable {N : ℕ} (α : ℂ) (hα : α + 1 ≠ 0)

/-- **The bosons generate their algebra.** -/
theorem generatedBy_bosons :
    (ambient α hα N).GeneratedBy (Set.range fun a : Fin N => (X (0, a) : FockN N)) := by
  intro S h1 hS
  refine eq_top_iff.mpr fun P _ => ?_
  have hX : ∀ (k : ℕ) (a : Fin N) (Q : FockN N), Q ∈ S → X (k, a) * Q ∈ S := fun k a Q hQ => by
    have h := hS _ ⟨a, rfl⟩ (-(k : ℤ) - 1) Q hQ
    change mode ((ambient α hα N).Y (X (0, a))) (-(k : ℤ) - 1) Q ∈ S at h
    rw [ambient_mode_X, oscN_apply_neg N _ _ (by omega),
      show (-(-(k : ℤ) - 1) - 1).toNat = k by omega] at h
    exact h
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : (MvPolynomial.C c : FockN N) = c • 1 := by
      rw [MvPolynomial.smul_eq_C_mul, mul_one]
    rw [h]
    exact S.smul_mem c h1
  | add P Q hP hQ => exact S.add_mem (hP trivial) (hQ trivial)
  | mul_X P i hP =>
    rw [mul_comm]
    exact hX i.1 i.2 P (hP trivial)

/-- **The composition of two shifts**: the Fock module of momentum `p`, shifted by the current of
the momentum `q`, is the Fock module of momentum `p + q`. -/
theorem fock_shift_mode (p q : Fin N → ℂ) (u : FockN N) (n : ℤ) (x : FockN N) :
    mode (((fock α hα p).shift (momState_mem α hα q) (mode_momState_zero α hα q)).YM u) n x =
      mode ((fock α hα (p + q)).YM u) n x := by
  have h := (generatedBy_bosons (N := N) α hα).mem_intertwined
    (A := (fock α hα p).shift (momState_mem α hα q) (mode_momState_zero α hα q))
    (B := fock α hα (p + q)) (f := LinearMap.id) (by
      rintro _ ⟨a, rfl⟩
      refine WeakModule.mem_intertwined.mpr fun m y => ?_
      rw [LinearMap.id_apply, LinearMap.id_apply, fock_X]
      have h1 : mode ((ambient α hα N).Y (momState α q)) 1 (X (0, a)) =
          q a • (ambient α hα N).vacuum := by
        rw [mode_momState, oscBgN, LinearMap.sum_apply, Finset.sum_eq_single a]
        · rw [LinearMap.smul_apply, oscN_apply_pos N _ _ one_pos, Int.cast_one, one_smul,
            show ((1 : ℤ) - 1).toNat = 0 from rfl, pderiv_X_self, smul_smul,
            mul_comm (α + 1)⁻¹, mul_assoc, inv_mul_cancel₀ hα, mul_one]
          rfl
        · intro b _ hb
          rw [LinearMap.smul_apply, oscN_apply_pos N _ _ one_pos,
            show ((1 : ℤ) - 1).toNat = 0 from rfl, pderiv_X_of_ne (by simpa using hb.symm),
            smul_zero, smul_zero, smul_zero]
        · exact fun h => absurd (Finset.mem_univ a) h
      have h2 : ∀ m : ℕ, mode ((ambient α hα N).Y (momState α q)) ((m : ℤ) + 2) (X (0, a)) = 0 := by
        intro m
        rw [mode_momState, oscBgN, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [LinearMap.smul_apply, oscN_apply_pos N _ _ (by omega),
          show ((m : ℤ) + 2 - 1).toNat = m + 1 by omega,
          pderiv_X_of_ne (by simp), smul_zero, smul_zero, smul_zero]
      refine (shift_mode_of_current (fock α hα p) (momState_mem α hα q) (mode_momState_zero α hα q)
        h1 h2 m y).trans ?_
      rw [fock_X, fockOsc, fockOsc, LinearMap.add_apply, LinearMap.add_apply, add_assoc]
      congr 1
      split_ifs
      · rw [LinearMap.smul_apply, LinearMap.smul_apply, Pi.add_apply, add_smul,
          Module.End.one_apply]
      · rw [LinearMap.zero_apply, add_zero]) u
  have h2 := WeakModule.mem_intertwined.mp h n x
  rwa [LinearMap.id_apply, LinearMap.id_apply] at h2

/-- **The modes on a Fock module as modes on another one**: `u₍ₙ₎` on `F_{p+q}` is
`∑_k (E_k u)₍ₙ₋ₖ₎` on `F_p`, with Li's operators of the current of the momentum `q`. -/
theorem fock_add_mode (p q : Fin N → ℂ) {u : FockN N} {K : ℕ}
    (hK : ∀ k : ℕ, K ≤ k → LiOp.E (ambient α hα N).toPreVertexAlgebra.toSuper
      (momState α q) k u = 0) (n : ℤ) (x : FockN N) :
    mode ((fock α hα (p + q)).YM u) n x = ∑ k ∈ range K, mode ((fock α hα p).YM
      (LiOp.E (ambient α hα N).toPreVertexAlgebra.toSuper (momState α q) k u)) (n - k) x := by
  rw [← fock_shift_mode]
  exact (fock α hα p).shift_mode (momState_mem α hα q) (mode_momState_zero α hα q) hK n x

end

end VOA.Miura
