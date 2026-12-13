/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3Oscillators

/-!
# The graded basis of the generic diagonal sl₃ commutant

The level-one calculation gives the exact horizontal multiplicity in
every grade. Away from the resonances of the first-vacuum projection
the ordered words in the two explicit fields are a basis. This is a
statement about the commutant with universal first factor.
-/

namespace VOA.Sl3CubicCoset

open AffineGeneral AffineGeneral.VacuumCurrents AffineSl3 PowerSeries QSeries QSeries.JTP
noncomputable section

theorem level_one_model : CartanModel levelOneVOA levelOneAction where
  real := simple_realized sl3Data 1 level_one
  one := simple_weightOne sl3Data 1 level_one
  stress := level_one_cartan
  nonzero := (simpleVOA_isSimple sl3Data 1 level_one).vacuum_ne_zero

theorem cartan_dimension {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra M) (B : VacuumCurrents form 1 V.vacuum) (d a b : ℕ) :
    Module.finrank ℂ (cartanWeight V B d a b) =
      Module.finrank ℂ (sectorSpace V B a b d) := by
  let S := V.toPreVertexAlgebra.toSuper.grading d
  have e : (cartanWeight V B d a b).map S.subtype = sectorSpace V B a b d := by
    have hs : S = V.grading d := by
      rw [← V.toPreVertexAlgebra.gradingC_intCast, Int.cast_natCast]
      rfl
    ext x
    constructor
    · rintro ⟨v, ⟨h,k⟩, rfl⟩
      refine ⟨hs ▸ (show v.val ∈ S from v.property), ?_, ?_⟩
      · rw [Int.cast_natCast, Int.cast_natCast]; exact h
      · rw [Int.cast_natCast, Int.cast_natCast]; exact k
    · rintro ⟨hx,h,k⟩
      refine ⟨⟨x, hs.symm ▸ hx⟩, ⟨?_, ?_⟩, rfl⟩
      · simpa only [Int.cast_natCast] using h
      · simpa only [Int.cast_natCast] using k
  rw [← e]
  exact (Submodule.finrank_map_subtype_eq _ _).symm

private theorem doubled_energy (a b : ℕ) :
    (↑(a ^ 2 + ((b : ℤ) - a).natAbs ^ 2 + b ^ 2) : ℤ) = 2 * energy a b := by
  push_cast
  rw [sq_abs]
  unfold energy
  ring

theorem momentum_character (d a b : ℕ) :
    mult d a b = coeff (2 * d) (momentum a b) := by
  rw [mult, cartan_dimension, momentum, coeff_X_pow_mul']
  have e := doubled_energy a b
  split
  next h =>
    let n := ((d : ℤ) - energy a b).toNat
    have hn : (d : ℤ) = energy a b + n := by unfold n; omega
    rw [show 2 * d - (a ^ 2 + ((b : ℤ) - a).natAbs ^ 2 + b ^ 2) = 2*n by
      unfold n; omega, coeff_expand_mul, hn]
    exact level_one_model.sector_dimension _ _ _
  next h =>
    have hz : sectorSpace levelOneVOA levelOneAction a b d = ⊥ :=
      eq_bot_iff.mpr fun _ hv => level_one_model.below hv (by omega)
    rw [hz, finrank_bot, Nat.cast_zero]

/-- All horizontal multiplicities in the actual level-one vacuum algebra. -/
theorem singlet_count (d : ℕ) :
    Module.finrank ℂ (singlets d) = Nat.card (Partitions d) :=
  singlet_count_of_momenta d fun a b _ => momentum_character d a b

variable (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)

include hd in
theorem character (d : ℕ) (hn : k ∉ exceptional d) :
    Module.finrank ℂ (grade k hk d) = Nat.card (Partitions d) :=
  le_antisymm ((character_upper_bound k hk d hn).trans (singlet_count d).le)
    (character_lower_bound k hk hd d)

theorem complete (d : ℕ) (hn : k ∉ exceptional d) :
    Submodule.span ℂ (Set.range (gradedWord k hk hd d)) = ⊤ ∧
      Function.Bijective (toSinglets k hk d) :=
  complete_of_singlet_bound k hk hd d hn (singlet_count d).le

/-- A single level outside a countable set works in all grades. -/
theorem generic_basis (hn : k ∉ ⋃ d, exceptional d) (d : ℕ) :
    LinearIndependent ℂ (gradedWord k hk hd d) ∧
    Submodule.span ℂ (Set.range (gradedWord k hk hd d)) = ⊤ ∧
      Function.Bijective (toSinglets k hk d) :=
  ⟨graded_independent k hk hd d, complete k hk hd d
    (fun h => hn (Set.mem_iUnion.mpr ⟨d, h⟩))⟩

/-- At each fixed grade the same result holds for sufficiently large
real part of the first level. The bound can depend on the grade. -/
theorem large_level (d : ℕ) : ∃ R : ℝ, ∀ k : ℂ, R < k.re →
    ∀ (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0),
    Submodule.span ℂ (Set.range (gradedWord k hk hd d)) = ⊤ ∧
      Function.Bijective (toSinglets k hk d) :=
  (beyond_resonances d).imp fun _ h k hr hk hd => complete k hk hd d (h k hr)

end
end VOA.Sl3CubicCoset
