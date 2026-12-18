/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.HeisenbergNBackgroundCharge
import VOA.Core.VirasoroVector
import VOA.Filtered.OscillatorSymbol

/-!
# Products with the currents of free bosons, and their oscillators

In the Fock space `FockN r` of `r` free bosons at level `k ≠ 0` a state is a polynomial in the
variables `X (p, j)`, the creation modes `aʲ₋ₚ₋₁` on the vacuum.  The products `u₍ₙ₎v` of two
states of `heisenbergNVOA r k hk` are determined by three facts (§1):

* the products with the current `aʲ` are the oscillator modes (`smul_X_zero`);
* peeling a creation variable off the second state,

    `u₍ₙ₎(X(s,j)·v) = X(s,j)·u₍ₙ₎v − ∑_{q ≥ 1} C(−s−1, q) (aʲ₍q₎u)₍ₙ₋ₛ₋₁₋q₎ v`,

  with `aʲ₍q₎u = q k ∂u/∂X(q−1, j)` (`smul_X_mul`), from the commutator formula;
* on the vacuum, `u₍ₙ₎𝟙 = 0` for `n ≥ 0` and `u₍₋ₘ₋₁₎𝟙 = Tᵐu/m!` (`smul_vacuum_neg`), with
  `T` the derivation `X(p,j) ↦ (p+1) X(p+1,j)` (`heisenbergNVOA_L_neg_one`).

§2 packages the oscillators of the bosons as an `Oscillator.System` (`oscSystem`), the input of
the leading symbols of `Filtered.OscillatorSymbol`: the coordinates are `k X (a, p)`, and the
pairing of the modes `aᵃ₍ₘ₊₁₎` and `aᵇ₍₋ₚ₋₁₎` is `k δₐᵦ δₘₚ`.

## Main declarations

* `HeisenbergN.smul_X_zero`, `HeisenbergN.smul_X_mul`, `HeisenbergN.heisenbergNVOA_L_neg_one`,
  `HeisenbergN.smul_dN`, `HeisenbergN.smul_vacuum_neg` — the three facts.
* `HeisenbergN.oscSystem r k` — the oscillators of `r` bosons at level `k`.
-/

namespace VOA

open MvPolynomial
open Module (End)

namespace HeisenbergN

/-! ## §1  Three facts about the products -/

section Products

variable (r : ℕ) (k : ℂ) (hk : k ≠ 0)

/-- The products with the state of the current `aʲ` are the oscillator modes. -/
theorem smul_X_zero (j : Fin r) (m : ℤ) (v : FockN r) :
    (heisenbergNVOA r k hk).smul (X (0, j)) m v = oscN r k j m v := by
  rw [PreVertexAlgebra.smul_def, ← oscN_neg_one_vacuum r k j]
  change mode (YN r k (oscN r k j (-1) (vacuumN r))) m v = _
  rw [YN_current, mode_apply, currentN_apply, show -(-m - 1) - 1 = m by ring]

/-- **Peeling a creation variable off the second state.** -/
theorem smul_X_mul (u v : FockN r) (n : ℤ) (s : ℕ) (j : Fin r) (S : Finset ℤ)
    (hS : ∀ i : ℤ, 0 ≤ i → i ∉ S → oscN r k j i u = 0) :
    (heisenbergNVOA r k hk).smul u n (X (s, j) * v) =
      X (s, j) * (heisenbergNVOA r k hk).smul u n v -
        ∑ i ∈ S, cbz (-(s : ℤ) - 1) i •
          (heisenbergNVOA r k hk).smul (oscN r k j i u) (n - s - 1 - i) v := by
  have e := (heisenbergNVOA r k hk).commutator_of_support (X (0, j)) u v (-(s : ℤ) - 1) n S
    (fun i hi hn => by rw [smul_X_zero]; exact hS i hi hn)
  simp only [smul_X_zero] at e
  rw [oscN_apply_neg r k j (by omega), oscN_apply_neg r k j (by omega),
    show (-(-(s : ℤ) - 1) - 1).toNat = s by omega] at e
  have hidx : ∀ i : ℤ, -(s : ℤ) - 1 + n - i = n - s - 1 - i := fun i => by ring
  simp only [hidx] at e
  rw [← e]
  abel

/-- The translation operator of `heisenbergNVOA` is the derivation `dN`. -/
theorem heisenbergNVOA_L_neg_one (u : FockN r) :
    (heisenbergNVOA r k hk).L (-1) u = dN r u := by
  rw [VertexOperatorAlgebra.L_def, show (-1 : ℤ) + 1 = 0 by ring]
  change mode (YN r k (ωN r k)) 0 u = _
  rw [← LvirN_neg_one_apply r k hk u, LvirN_eq_mode_YN_omega, show (-1 : ℤ) + 1 = 0 by ring]

/-- The products of a translated state: `(Tu)₍ₙ₎ = −n u₍ₙ₋₁₎`. -/
theorem smul_dN (u : FockN r) (n : ℤ) (x : FockN r) :
    (heisenbergNVOA r k hk).smul (dN r u) n x =
      (-(n : ℂ)) • (heisenbergNVOA r k hk).smul u (n - 1) x := by
  rw [← heisenbergNVOA_L_neg_one r k hk u, PreVertexAlgebra.smul_def,
    VertexOperatorAlgebra.Y_L_neg_one, mode_deriv, PreVertexAlgebra.smul_def,
    ← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg]
  rfl

/-- **The negative products with the vacuum**: `u₍₋ₘ₋₁₎𝟙 = Tᵐu/m!`. -/
theorem smul_vacuum_neg (m : ℕ) (u : FockN r) :
    (heisenbergNVOA r k hk).smul u (-(m : ℤ) - 1) (1 : FockN r) =
      ((m.factorial : ℂ))⁻¹ • (dN r)^[m] u := by
  induction m generalizing u with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero_apply,
      Nat.cast_zero, neg_zero, zero_sub]
    exact (heisenbergNVOA r k hk).toPreVertexAlgebra.smul_vacuum_neg_one u
  | succ m ih =>
    have h := smul_dN r k hk u (-(m : ℤ) - 1) 1
    rw [ih, show -(m : ℤ) - 1 - 1 = -((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at h
    set S := (heisenbergNVOA r k hk).smul u (-((m + 1 : ℕ) : ℤ) - 1) 1
    have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hD : (dN r)^[m] (dN r u) = ((m.factorial : ℂ) * ((m : ℂ) + 1)) • S := by
      have h2 := congrArg (fun x => (m.factorial : ℂ) • x) h
      simp only [smul_smul, mul_inv_cancel₀ hfac, one_smul] at h2
      rw [h2]
      congr 1
      push_cast
      ring
    rw [Function.iterate_succ_apply, hD, smul_smul, Nat.factorial_succ]
    push_cast
    rw [show ((↑m + 1) * (m.factorial : ℂ))⁻¹ * ((m.factorial : ℂ) * (↑m + 1)) = 1 by
      field_simp, one_smul]

end Products


/-! ## §2  The oscillators of `r` bosons -/

/-- The oscillators of `r` bosons at level `k`, with the coordinates `k X (a, p)`. -/
noncomputable def oscSystem (r : ℕ) (k : ℂ) : Oscillator.System (Fin r) (FockN r) where
  vac := 1
  ne := one_ne_zero
  op n a := oscN r k a n
  coord a p := k • X (a, p)
  pair a b m p := if a = b ∧ m = p then k else 0
  vacuum m hm a := by
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · rw [oscN_apply_pos r k a hm]
      simp
  zero a b p v := by simp
  contraction a b m p v := by
    rw [oscN_apply_neg r k b (by omega), oscN_apply_neg r k b (by omega),
      oscN_apply_pos r k a (by omega), oscN_apply_pos r k a (by omega),
      show (-(-(p : ℤ) - 1) - 1).toNat = p by omega,
      show ((m : ℤ) + 1 - 1).toNat = m by omega, Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    push_cast
    by_cases h : a = b ∧ m = p
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ite_true, mul_one, mul_smul_comm, smul_add]
      module
    · rw [ite_eq_right (fun e => h ⟨e.2.symm, e.1.symm⟩), ite_eq_right h]
      simp only [mul_zero, add_zero, zero_smul, mul_smul_comm]
  constant a p := by simp
  partial_coord a b m p := by
    rw [Derivation.map_smul, pderiv_X, Pi.single_apply]
    by_cases h : a = b ∧ m = p
    · obtain ⟨rfl, rfl⟩ := h
      simp [MvPolynomial.smul_eq_C_mul]
    · rw [ite_eq_right (fun e => h ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩),
        ite_eq_right h]
      simp

end HeisenbergN

end VOA
