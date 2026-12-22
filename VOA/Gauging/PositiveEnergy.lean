/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSMorphismSl2

/-!
# Gradings bounded below, with finitely many weights below any bound

`DSMor.NatSupported` asks for natural weights, which excludes symplectic bosons of weight one
half. The condition used here asks for weights of nonnegative real part, finitely many of them
with real part below any bound. It holds for natural and for half-integral weights, it is stable
under tensor products, and it supplies the finiteness that `TensorVA.tensorSVA` needs.
-/

namespace VOA

open scoped TensorProduct
open TensorVA

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- Weights have nonnegative real part, and finitely many of them lie below any bound. -/
structure PositiveEnergy (G : ℂ → Submodule ℂ A) : Prop where
  nonneg : ∀ h, G h ≠ ⊥ → 0 ≤ h.re
  finite : ∀ r : ℝ, {h | G h ≠ ⊥ ∧ h.re ≤ r}.Finite

namespace PositiveEnergy

theorem eq_bot {G : ℂ → Submodule ℂ A} (hG : PositiveEnergy G) {h : ℂ} (hh : h.re < 0) :
    G h = ⊥ := by
  by_contra hne
  exact absurd (hG.nonneg h hne) (not_le.mpr hh)

/-- Negative integers are not weights. -/
theorem int {G : ℂ → Submodule ℂ A} (hG : PositiveEnergy G) (n : ℤ) (hn : n < 0) :
    G (n : ℂ) = ⊥ :=
  hG.eq_bot (by rw [Complex.intCast_re]; exact_mod_cast hn)

/-- Natural weights are a special case. -/
theorem of_natSupported {G : ℂ → Submodule ℂ A} (hG : DSMor.NatSupported G) :
    PositiveEnergy G where
  nonneg h hne := by
    by_contra hh
    refine hne (hG h ?_)
    rintro ⟨n, rfl⟩
    exact hh (by rw [Complex.natCast_re]; exact Nat.cast_nonneg n)
  finite r := by
    refine ((Set.finite_Iic ⌊r⌋₊).image (fun n : ℕ => (n : ℂ))).subset ?_
    rintro h ⟨hne, hr⟩
    by_cases hn : ∃ n : ℕ, (n : ℂ) = h
    · obtain ⟨n, rfl⟩ := hn
      rw [Complex.natCast_re] at hr
      exact ⟨n, Nat.le_floor hr, rfl⟩
    · exact absurd (hG h hn) hne

/-- Half-integral weights, bounded below by zero, are another. -/
theorem of_half_nat {G : ℂ → Submodule ℂ A} (hG : ∀ h, G h ≠ ⊥ → ∃ n : ℕ, (n : ℂ) = 2 * h) :
    PositiveEnergy G where
  nonneg h hne := by
    obtain ⟨n, hn⟩ := hG h hne
    have hr := congrArg Complex.re hn
    rw [Complex.natCast_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at hr
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  finite r := by
    refine ((Set.finite_Iic ⌊2 * r⌋₊).image (fun n : ℕ => (n : ℂ) / 2)).subset ?_
    rintro h ⟨hne, hr⟩
    obtain ⟨n, hn⟩ := hG h hne
    have hn' := congrArg Complex.re hn
    rw [Complex.natCast_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at hn'
    refine ⟨n, Nat.le_floor (by linarith), ?_⟩
    simp only
    rw [hn]
    ring

variable {V : SuperVertexAlgebra A} {W : SuperVertexAlgebra B}

/-- A weight of the tensor product is a sum of weights of the factors. -/
theorem exists_of_tenGrading_ne_bot {h : ℂ} (hh : tenGrading V W h ≠ ⊥) :
    ∃ a b, V.grading a ≠ ⊥ ∧ W.grading b ≠ ⊥ ∧ a + b = h := by
  by_contra hne
  refine hh ?_
  rw [tenGrading, iSup_eq_bot]
  intro a
  by_cases ha : V.grading a = ⊥
  · rw [ha, DSMor.tenSub_bot_left]
  · by_cases hb : W.grading (h - a) = ⊥
    · rw [hb, DSMor.tenSub_bot_right]
    · exact absurd ⟨a, h - a, ha, hb, by ring⟩ hne

/-- The condition is stable under tensor products. -/
theorem tenGrading (hV : PositiveEnergy V.grading) (hW : PositiveEnergy W.grading) :
    PositiveEnergy (TensorVA.tenGrading V W) where
  nonneg h hh := by
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_of_tenGrading_ne_bot hh
    rw [Complex.add_re]
    exact add_nonneg (hV.nonneg a ha) (hW.nonneg b hb)
  finite r := by
    refine (((hV.finite r).prod (hW.finite r)).image fun p : ℂ × ℂ => p.1 + p.2).subset ?_
    rintro h ⟨hh, hr⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_of_tenGrading_ne_bot hh
    rw [Complex.add_re] at hr
    have h1 := hV.nonneg a ha
    have h2 := hW.nonneg b hb
    exact ⟨(a, b), ⟨⟨ha, by linarith⟩, hb, by linarith⟩, rfl⟩

/-- Weight spaces of the tensor product are finite-dimensional. -/
theorem finiteDimensional (hV : PositiveEnergy V.grading) (hW : PositiveEnergy W.grading)
    (h : ℂ) : FiniteDimensional ℂ (TensorVA.tenGrading V W h) := by
  let S := {a | V.grading a ≠ ⊥ ∧ a.re ≤ h.re}
  have : Finite S := hV.finite h.re
  have (i : S) : FiniteDimensional ℂ (tenSub (V.grading i) (W.grading (h - i))) := by
    have := V.finrank i
    have := W.finrank (h - i)
    exact DSMor.tenSub_finiteDimensional _ _
  refine Submodule.finiteDimensional_of_le
    (S₂ := ⨆ i : S, tenSub (V.grading i) (W.grading (h - i))) (iSup_le fun a => ?_)
  by_cases ha : V.grading a = ⊥
  · rw [ha, DSMor.tenSub_bot_left]
    exact bot_le
  by_cases hb : W.grading (h - a) = ⊥
  · rw [hb, DSMor.tenSub_bot_right]
    exact bot_le
  have hr := hW.nonneg _ hb
  rw [Complex.sub_re] at hr
  exact le_iSup (fun i : S => tenSub (V.grading i) (W.grading (h - i))) ⟨a, ha, by linarith⟩

/-- The hypothesis of `TensorVA.tensorSVA`. -/
theorem tensorGradingHyp (hV : PositiveEnergy V.grading) (hW : PositiveEnergy W.grading) :
    TensorGradingHyp V W :=
  DSMor.tensorGradingHyp_of_finrank V W (hV.finiteDimensional hW)

end PositiveEnergy

end VOA
