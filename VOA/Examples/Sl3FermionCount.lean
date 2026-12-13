/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FermionMolienWeyl
import VOA.Examples.Sl3HorizontalWeyl
import VOA.Examples.Sl3SingletThree

/-!
# Three complex fermions and the diagonal sl₃ character

The Molien–Weyl coefficient after removing the charge oscillator is the
two-colour partition number in every weight. On the affine side the
horizontal Weyl formula is unconditional. Comparing the two calculations
only requires the six indicated level-one Cartan multiplicities.
-/

namespace VOA.Sl3CubicCoset

open AffineGeneral AffineGeneral.VacuumCurrents ChargedFermion TypeAMolienWeyl
open PowerSeries QSeries QSeries.JTP
noncomputable section

/-- The two colours are precisely the modes already indexing the
independent ordered words in the coset. -/
theorem parts_eq (d : ℕ) :
    OscillatorTowers.Parts (fun i : Fin 2 => i.val + 1) d = Partitions d := by
  have h : OscillatorTowers.weight (fun i : Fin 2 => i.val + 1) = weight := by
    funext ⟨i, r⟩
    fin_cases i <;> simp [OscillatorTowers.weight, weight]
  unfold OscillatorTowers.Parts Partitions
  rw [h]

/-- All weights and all equal-charge sectors. At charge 3m, the vacuum
shift is 3m² in the doubled grading. -/
theorem fermionic_count (d : ℕ) (m : ℤ) :
    coeff (3 * m.natAbs ^ 2 + 2 * d) (evenEuler * molien 3 m : PowerSeries ℤ) =
      (Nat.card (Partitions d) : ℤ) := by
  have h := coeff_remove_charge (R := ℤ) 2 m d
  rw [parts_eq] at h
  exact h

/-- One can work entirely with finite exterior products. In weight d,
the first d odd modes of each species already suffice. Both Weyl
denominators are present, so the unnormalized result carries a factor 6. -/
theorem finite_exterior_count (d b : ℕ) (hb : d ≤ b) :
    coeff (2 * d) (evenEuler * extract (sector b) 0 (density 3) : PowerSeries ℤ) =
      6 * (Nat.card (Partitions d) : ℤ) := by
  have he := ((molien_stable (R := ℤ) b 3 0).mul_left evenEuler).coeff_eq
    (show 2 * d < 2 * b + 1 by omega)
  have h : coeff (2 * d) (evenEuler * molien 3 0 : PowerSeries ℤ) =
      (Nat.card (Partitions d) : ℤ) := by simpa using fermionic_count d 0
  rw [extract_density, mul_left_comm, ← nsmul_eq_mul, map_nsmul]
  simp only [he, h, nsmul_eq_mul]
  norm_num [Nat.factorial]

/-- The six charge vectors in the Weyl numerator are of the form
(a,b-a,-b) in fermion coordinates. -/
def chargeTerm (f : ℤ → PowerSeries ℤ) (a b : ℕ) : PowerSeries ℤ :=
  f a * f ((b : ℤ) - a) * f (-(b : ℤ))

theorem six_terms (f : ℤ → PowerSeries ℤ) :
    toeplitz f 3 0 = chargeTerm f 0 0 - chargeTerm f 1 0 - chargeTerm f 0 1 +
      chargeTerm f 2 1 + chargeTerm f 1 2 - chargeTerm f 2 2 := by
  rw [toeplitz, Matrix.det_fin_three]
  norm_num [Matrix.of_apply, chargeTerm]
  ring

/-- The remaining two bosons in a fixed A₂ momentum sector. -/
def momentum (a b : ℕ) : PowerSeries ℤ :=
  X ^ (a ^ 2 + ((b : ℤ) - a).natAbs ^ 2 + b ^ 2) *
    expand 2 two_ne_zero (reciprocalEuler ^ 2)

theorem chargeTerm_eq (a b : ℕ) :
    evenEuler * chargeTerm character a b = momentum a b := by
  simp only [momentum, chargeTerm, character_eq, Int.natAbs_neg, Int.natAbs_natCast,
    map_pow, pow_add]
  have h := evenEuler_mul_expand_reciprocalEuler (R := ℤ)
  linear_combination
    (X ^ (a ^ 2) * X ^ (((b : ℤ) - a).natAbs ^ 2) * X ^ (b ^ 2) *
      (expand 2 two_ne_zero reciprocalEuler) ^ 2) * h

/-- Weyl extraction from the six lattice character terms. -/
theorem momentum_count (d : ℕ) :
    coeff (2 * d) (momentum 0 0) - coeff (2 * d) (momentum 1 0) -
      coeff (2 * d) (momentum 0 1) + coeff (2 * d) (momentum 2 1) +
      coeff (2 * d) (momentum 1 2) - coeff (2 * d) (momentum 2 2) =
      (Nat.card (Partitions d) : ℤ) := by
  have h : coeff (2 * d) (evenEuler * molien 3 0 : PowerSeries ℤ) =
      (Nat.card (Partitions d) : ℤ) := by simpa using fermionic_count d 0
  rw [molien, six_terms] at h
  simpa only [mul_add, mul_sub, chargeTerm_eq, map_add, map_sub] using h

/-- Multiplicity in the actual simple affine quotient. -/
def mult (d a b : ℕ) : ℤ :=
  Module.finrank ℂ (cartanWeight levelOneVOA levelOneAction d a b)

theorem singlet_weyl (d : ℕ) :
    (Module.finrank ℂ (singlets d) : ℤ) =
      mult d 0 0 - mult d 1 0 - mult d 0 1 + mult d 2 1 + mult d 1 2 - mult d 2 2 :=
  horizontal_weyl levelOneVOA levelOneAction (simple_realized sl3Data 1 level_one)
    (simple_weightOne sl3Data 1 level_one) d

/-- Six momentum multiplicities suffice. This comparison is the
representation-theoretic input to the following two theorems. -/
def MomentumComparison (d : ℕ) : Prop :=
  ∀ a b : ℕ, (a, b) ∈ ({(0, 0), (1, 0), (0, 1), (2, 1), (1, 2), (2, 2)} :
    Finset (ℕ × ℕ)) → mult d a b = coeff (2 * d) (momentum a b)

theorem singlet_count_of_momenta (d : ℕ) (h : MomentumComparison d) :
    Module.finrank ℂ (singlets d) = Nat.card (Partitions d) := by
  apply Nat.cast_injective (R := ℤ)
  rw [singlet_weyl, h 0 0 (by decide), h 1 0 (by decide), h 0 1 (by decide),
    h 2 1 (by decide), h 1 2 (by decide), h 2 2 (by decide)]
  exact momentum_count d

theorem complete_of_momenta (k : ℂ) (hk : k + 3 ≠ 0) (hd : k + 4 ≠ 0)
    (d : ℕ) (hn : k ∉ exceptional d) (h : MomentumComparison d) :
    Submodule.span ℂ (Set.range (gradedWord k hk hd d)) = ⊤ ∧
      Function.Bijective (toSinglets k hk d) :=
  complete_of_singlet_bound k hk hd d hn (singlet_count_of_momenta d h).le

end
end VOA.Sl3CubicCoset
