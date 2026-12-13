/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CurrentWordGrading
import VOA.Examples.TensorCurrentSymbols
import VOA.Examples.CubicCoset

/-!
# Creation words in the quadratic and cubic fields

A polynomial section for the two leading series proves independence
for every list of letters with distinct multiplicity data. The argument
uses a universal first factor and permits quotients on the second.
-/

namespace VOA.AffineGeneral.CubicWords

open VacuumCurrents
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [LinearOrder ι]
  (D : LieData κ ι) (k : ℂ)
  {R : Type*} [CommRing R] [Algebra ℂ R] (J : 𝔤 →ₗ[ℂ] PowerSeries R)
  (t : InvariantCubic 𝔤) (hk : k + D.h ≠ 0)
  {N : Type*} [AddCommGroup N] [Module ℂ N] {l : ℂ}
  (W : VertexOperatorAlgebra N) (Y : VacuumCurrents κ l W.vacuum)

local notation "V" => affineVOA D k hk
local notation "A" => universal D k
local notation "U" => ambient (affineVOA D k hk) W

/-- Indices zero and one stand for spins two and three. -/
def fields (i : Fin 2) : Vacuum D k ⊗[ℂ] N :=
  if i = 0 then cosetOmega D V W A Y else tensorCubic D t A Y

abbrev Letter := Fin 2 × ℕ

/-- Modes are indexed by derivative order, with zero for the state itself. -/
def descendant (w : List Letter) : Vacuum D k ⊗[ℂ] N :=
  CreationWord.state U (fields D k t hk W Y) w

/-- Energy of a monomial with letter degrees 2+r and 3+r. -/
def energy (w : List Letter) : ℕ :=
  (w.map fun a => (if a.1 = 0 then 2 else 3) + a.2).sum

def leading (l : ℂ) (i : Fin 2) : PowerSeries R :=
  if i = 0 then
    ((2 * (k + D.h))⁻¹ - (2 * (k + l + D.h))⁻¹) • CurrentInvariants.quadratic D J
  else (l * (2 * l + D.h) * (l + D.h)) • CurrentInvariants.cubic D t J

variable (hy : Realized W.toPreVertexAlgebra.toSuper Y)
  (hω : W.conformalVector = sugawara D Y)

include hy hω in
theorem independent (hw : W.vacuum ≠ 0)
    (hf : AlgebraicIndependent ℂ (CreationWord.coefficients (leading D k J t l)))
    {τ : Type*} (w : τ → List Letter)
    (hi : Function.Injective fun j => (w j : Multiset Letter)) :
    LinearIndependent ℂ (fun j => descendant D k t hk W Y (w j)) := by
  let ε := VacuumMoments.bra W hw
  let S := CurrentLength.symbols D k J ε
  have hv : S.has 0 (ambient V W).vacuum 1 :=
    CurrentLength.vacuum D k J ε (VacuumMoments.bra_vacuum W hw)
  let d : Fin 2 → ℕ := fun i => if i = 0 then 2 else 3
  have hs (i : Fin 2) :
      S.Represents U (d i) (fields D k t hk W Y i) (leading D k J t l i) := by
    unfold fields leading d
    split
    · exact stress_symbol D k J W Y ε hk hy hω
    · exact cubic_symbol D k J W Y ε hk t hy
  exact CreationWord.independent U (fields D k t hk W Y) S d _ hv hs w hi hf

variable (hd : D.h ≠ 0) (hl : l + D.h ≠ 0) (hkl : k + l + D.h ≠ 0)
  (hc : ∀ n, Y.Covariant (W.L n) n)

include hy hω hd hl hkl in
theorem mem (w : List Letter) :
    descendant D k t hk W Y w ∈ ((A).tensor Y).invariants := by
  have hr := tensor_realized V W A Y (universal_realized D k hk) hy
  apply word_mem U ((A).tensor Y) (ambient_translation V W) hr (ambient_even V W)
    (fields D k t hk W Y) _ w
  intro i
  rw [fields]
  split
  · exact cosetOmega_mem D V W A Y hd hk hl hkl (universal_sugawara D k) hω
  · exact tensorCubic_mem D t hd A Y

include hω hc in
theorem graded (w : List Letter) :
    descendant D k t hk W Y w ∈ (U).grading (energy w : ℂ) := by
  let h : Fin 2 → ℂ := fun i => if i = 0 then 2 else 3
  have hu (i : Fin 2) : fields D k t hk W Y i ∈ (U).grading (h i) := by
    apply ambient_grading
    unfold fields h
    split
    · exact coset_weight D V W A Y (universal_sugawara D k) hω (universal_covariant D k hk) hc
    · exact cubic_weight D t _ _ (ambientL_vacuum V W 0 le_rfl)
        (covariant_left A V W (universal_covariant D k hk 0))
        (covariant_right Y V W (hc 0))
  have e : (energy w : ℂ) = CreationWord.weight h w := by
    induction w with
    | nil => simp [energy, CreationWord.weight]
    | cons a w ih =>
      change ((if a.1 = 0 then 2 else 3 : ℕ) + a.2 + energy w : ℕ) =
        h a.1 + a.2 + CreationWord.weight h w
      push_cast
      rw [ih]
  rw [e]
  exact CreationWord.state_mem_grading U _ h hu w

end
end VOA.AffineGeneral.CubicWords
