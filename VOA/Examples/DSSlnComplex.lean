/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.NormalProductCalculus
import VOA.Examples.ComplexFermions
import VOA.Core.BRSTDifferential

/-!
# The Drinfeld–Sokolov complex of `𝔰𝔩_N`

The data of the complex (`DSSln.Data W N ℓ`) in a super vertex algebra `W`: currents `J r s`,
`r, s : Fin N`, with the operator products of `𝔰𝔩_N` at level `ℓ` (the matrix units, with the
trace form `kd` on their traceless parts), and a family of charged fermions `b_rs`, `c^rs`
indexed by the positive roots `r < s`, which commute with the currents.

For a character `χ` of the simple roots, the BRST current is

  `q = ∑_{r<s} (J_rs + χ_rs) c^rs − ∑_{i<j<k} c^ij c^jk b_ik`,

and the differential `Q χ` is its zero mode.  `Q χ` is an odd derivation of all the products,
commutes with the translation, and squares to zero (`Q_sq`): it is a BRST differential
(`Data.differential`), so its cohomology has a vacuum and products (`Core.BRSTDifferential`).
At `χ = 1` this is the Drinfeld–Sokolov reduction of `𝔰𝔩_N` for the principal nilpotent.

## Main declarations

* `DSSln.Root`, `kd`, `Data` — the positive roots, the trace form, the data of the complex.
* `DSSln.Data.b`, `c`, `Jchi`, `q`, `Q` — the ghosts, the shifted currents, the BRST current and
  the differential.
* `DSSln.Data.Q_c`, `Q_b`, `Q_J`, `Q_T` — the differential on the generators.
* `DSSln.Data.Q_g`, `Q_q`, `Q_sq` — the BRST current is exact and closed, and **`Q² = 0`.**
* `DSSln.Data.differential` — the complex as a BRST differential.
-/

namespace VOA.DSSln

open Sl2SemiInfinite NPCalc
open Module (End)

/-- The positive roots of `𝔰𝔩_N`: the pairs `i < j`. -/
abbrev Root (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-! ## Sums of indicator terms -/

section Sums

variable {ι A : Type*} [Fintype ι] [AddCommMonoid A]

theorem sum_ite_const (P : Prop) [Decidable P] (g : ι → A) :
    (∑ k, if P then g k else 0) = if P then ∑ k, g k else 0 := by
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

variable [DecidableEq ι]

theorem sum_single (p : ι) (g : ι → A) : (∑ i, if p = i then g i else 0) = g p := by
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ p)]

theorem sum_pair (p q : ι) (g : ι → ι → A) :
    (∑ i, ∑ k, if p = i ∧ q = k then g i k else 0) = g p q := by
  have h : ∀ i, (∑ k, if p = i ∧ q = k then g i k else 0) = if p = i then g i q else 0 := by
    intro i
    by_cases hi : p = i
    · simp only [hi, true_and, ite_true]
      exact sum_single q (g i)
    · simp only [hi, false_and, ite_false, Finset.sum_const_zero]
  simp only [h]
  exact sum_single p fun i => g i q

end Sums

/-- The trace form of `𝔰𝔩_N` on the traceless parts of the matrix units `E_rs`, `E_tu`. -/
noncomputable def kd (N : ℕ) (r s t u : Fin N) : ℂ :=
  (if s = t ∧ u = r then 1 else 0) - (if r = s ∧ t = u then (N : ℂ)⁻¹ else 0)

/-- **The data of the complex**: in a super vertex algebra, a family of ghosts `b_α`, `c^α`
indexed by the positive roots, and even states `J_rs` with the products of the currents of the
traceless parts of the matrix units at level `ℓ`, commuting with the ghosts. -/
structure Data (W : SuperVertexAlgebra M) (N : ℕ) (ℓ : ℂ) where
  gh : ComplexFermion.Family (Root N) W
  J : Fin N → Fin N → M
  J_even : ∀ r s, J r s ∈ W.parity 0
  J_J : ∀ (r s t u : Fin N) (n : ℕ), mode (W.Y (J r s)) n (J t u) =
    if n = 0 then (if s = t then J r u else 0) - (if u = r then J t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • W.vacuum else 0
  J_gh : ∀ (r s : Fin N) (γ : Root N) (a : Fin 2) (n : ℕ),
    mode (W.Y (J r s)) n (gh.gen γ a) = 0

namespace Data

variable {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ} (D : Data W N ℓ)

/-- The translation. -/
abbrev H : TranslationCovariant W := D.gh.translation

/-- The ghost `b_rs`, zero unless `r < s`. -/
noncomputable def b (r s : Fin N) : M := if h : r < s then D.gh.gen ⟨(r, s), h⟩ 0 else 0

/-- The ghost `c^rs`, zero unless `r < s`. -/
noncomputable def c (r s : Fin N) : M := if h : r < s then D.gh.gen ⟨(r, s), h⟩ 1 else 0

theorem b_of_not_lt {r s : Fin N} (h : ¬ r < s) : D.b r s = 0 := dite_eq_right h

theorem c_of_not_lt {r s : Fin N} (h : ¬ r < s) : D.c r s = 0 := dite_eq_right h

theorem b_of_lt {r s : Fin N} (h : r < s) : D.b r s = D.gh.gen ⟨(r, s), h⟩ 0 := dite_eq_left h

theorem c_of_lt {r s : Fin N} (h : r < s) : D.c r s = D.gh.gen ⟨(r, s), h⟩ 1 := dite_eq_left h

@[simp] theorem b_self (r : Fin N) : D.b r r = 0 := D.b_of_not_lt (lt_irrefl r)

@[simp] theorem c_self (r : Fin N) : D.c r r = 0 := D.c_of_not_lt (lt_irrefl r)

theorem b_odd (r s : Fin N) : D.b r s ∈ W.parity 1 := by
  by_cases h : r < s
  · rw [D.b_of_lt h]
    exact D.gh.odd _ _
  · rw [D.b_of_not_lt h]
    exact Submodule.zero_mem _

theorem c_odd (r s : Fin N) : D.c r s ∈ W.parity 1 := by
  by_cases h : r < s
  · rw [D.c_of_lt h]
    exact D.gh.odd _ _
  · rw [D.c_of_not_lt h]
    exact Submodule.zero_mem _

/-! ## The singular products of the generators -/

theorem b_c (r s t u : Fin N) (n : ℕ) :
    mode (W.Y (D.b r s)) n (D.c t u) =
      if n = 0 ∧ r = t ∧ s = u ∧ r < s then W.vacuum else 0 := by
  by_cases h : r < s
  · by_cases h' : t < u
    · rw [D.b_of_lt h, D.c_of_lt h', D.gh.product _ _ _ _ _ (Int.natCast_nonneg n)]
      simp only [Subtype.mk.injEq, Prod.mk.injEq, zero_add, true_and, Nat.cast_eq_zero]
      by_cases h1 : n = 0 ∧ r = t ∧ s = u
      · rw [ite_eq_left ⟨⟨h1.2.1, h1.2.2⟩, h1.1⟩, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h⟩]
      · rw [ite_eq_right (fun hh => h1 ⟨hh.2, hh.1.1, hh.1.2⟩),
          ite_eq_right (fun hh => h1 ⟨hh.1, hh.2.1, hh.2.2.1⟩)]
    · rw [D.c_of_not_lt h', map_zero, ite_eq_right]
      rintro ⟨-, rfl, rfl, -⟩
      exact h' h
  · rw [D.b_of_not_lt h, map_zero, mode_zero, LinearMap.zero_apply,
      ite_eq_right (fun hh => h hh.2.2.2)]

theorem c_b (r s t u : Fin N) (n : ℕ) :
    mode (W.Y (D.c r s)) n (D.b t u) =
      if n = 0 ∧ r = t ∧ s = u ∧ r < s then W.vacuum else 0 := by
  by_cases h : r < s
  · by_cases h' : t < u
    · rw [D.c_of_lt h, D.b_of_lt h', D.gh.product _ _ _ _ _ (Int.natCast_nonneg n)]
      simp only [Subtype.mk.injEq, Prod.mk.injEq, show (1 : Fin 2) + 1 = 0 from rfl, true_and,
        Nat.cast_eq_zero]
      by_cases h1 : n = 0 ∧ r = t ∧ s = u
      · rw [ite_eq_left ⟨⟨h1.2.1, h1.2.2⟩, h1.1⟩, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h⟩]
      · rw [ite_eq_right (fun hh => h1 ⟨hh.2, hh.1.1, hh.1.2⟩),
          ite_eq_right (fun hh => h1 ⟨hh.1, hh.2.1, hh.2.2.1⟩)]
    · rw [D.b_of_not_lt h', map_zero, ite_eq_right]
      rintro ⟨-, rfl, rfl, -⟩
      exact h' h
  · rw [D.c_of_not_lt h, map_zero, mode_zero, LinearMap.zero_apply,
      ite_eq_right (fun hh => h hh.2.2.2)]

theorem b_b (r s t u : Fin N) (n : ℕ) : mode (W.Y (D.b r s)) n (D.b t u) = 0 := by
  by_cases h : r < s
  · by_cases h' : t < u
    · rw [D.b_of_lt h, D.b_of_lt h', D.gh.product _ _ _ _ _ (Int.natCast_nonneg n), ite_eq_right]
      rintro ⟨-, h1, -⟩
      exact absurd h1 (by decide)
    · rw [D.b_of_not_lt h', map_zero]
  · rw [D.b_of_not_lt h, map_zero, mode_zero, LinearMap.zero_apply]

theorem c_c (r s t u : Fin N) (n : ℕ) : mode (W.Y (D.c r s)) n (D.c t u) = 0 := by
  by_cases h : r < s
  · by_cases h' : t < u
    · rw [D.c_of_lt h, D.c_of_lt h', D.gh.product _ _ _ _ _ (Int.natCast_nonneg n), ite_eq_right]
      rintro ⟨-, h1, -⟩
      exact absurd h1 (by decide)
    · rw [D.c_of_not_lt h', map_zero]
  · rw [D.c_of_not_lt h, map_zero, mode_zero, LinearMap.zero_apply]

theorem J_b (r s t u : Fin N) (n : ℕ) : mode (W.Y (D.J r s)) n (D.b t u) = 0 := by
  by_cases h : t < u
  · rw [D.b_of_lt h, D.J_gh]
  · rw [D.b_of_not_lt h, map_zero]

theorem J_c (r s t u : Fin N) (n : ℕ) : mode (W.Y (D.J r s)) n (D.c t u) = 0 := by
  by_cases h : t < u
  · rw [D.c_of_lt h, D.J_gh]
  · rw [D.c_of_not_lt h, map_zero]

/-! ## The relations of the modes -/

theorem comm_J_b (r s t u : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.J r s)) m (mode (W.Y (D.b t u)) n x) =
      mode (W.Y (D.b t u)) n (mode (W.Y (D.J r s)) m x) := by
  have h := comm_apply D.H (D.J_even r s) (D.b_odd t u) 0 (fun j _ => D.J_b r s t u j) m n x
  simpa only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty, add_zero] using h

theorem comm_J_c (r s t u : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.J r s)) m (mode (W.Y (D.c t u)) n x) =
      mode (W.Y (D.c t u)) n (mode (W.Y (D.J r s)) m x) := by
  have h := comm_apply D.H (D.J_even r s) (D.c_odd t u) 0 (fun j _ => D.J_c r s t u j) m n x
  simpa only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty, add_zero] using h

theorem anti_b_b (r s t u : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.b r s)) m (mode (W.Y (D.b t u)) n x) =
      -mode (W.Y (D.b t u)) n (mode (W.Y (D.b r s)) m x) := by
  have h := comm_apply D.H (D.b_odd r s) (D.b_odd t u) 0 (fun j _ => D.b_b r s t u j) m n x
  simpa only [koszul_one_one, neg_smul, one_smul, Finset.range_zero, Finset.sum_empty,
    add_zero] using h

theorem anti_c_c (r s t u : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.c r s)) m (mode (W.Y (D.c t u)) n x) =
      -mode (W.Y (D.c t u)) n (mode (W.Y (D.c r s)) m x) := by
  have h := comm_apply D.H (D.c_odd r s) (D.c_odd t u) 0 (fun j _ => D.c_c r s t u j) m n x
  simpa only [koszul_one_one, neg_smul, one_smul, Finset.range_zero, Finset.sum_empty,
    add_zero] using h

theorem anti_b_c (r s t u : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.b r s)) m (mode (W.Y (D.c t u)) n x) =
      -mode (W.Y (D.c t u)) n (mode (W.Y (D.b r s)) m x) +
        if m + n + 1 = 0 ∧ r = t ∧ s = u ∧ r < s then x else 0 := by
  have h := comm_apply D.H (D.b_odd r s) (D.c_odd t u) 1
    (fun j hj => by rw [D.b_c, ite_eq_right (fun hh => by omega)]) m n x
  rw [h, koszul_one_one, neg_one_smul, Finset.sum_range_one, gBinom_zero, one_smul, D.b_c]
  congr 1
  by_cases hc : r = t ∧ s = u ∧ r < s
  · rw [ite_eq_left ⟨rfl, hc⟩, vacuum_mode]
    by_cases hmn : m + n + 1 = 0
    · rw [ite_eq_left (by push_cast; omega), ite_eq_left ⟨hmn, hc⟩]
    · rw [ite_eq_right (by push_cast; omega), ite_eq_right (fun hh => hmn hh.1)]
  · rw [ite_eq_right (fun hh => hc hh.2), map_zero, mode_zero, LinearMap.zero_apply,
      ite_eq_right (fun hh => hc hh.2)]

theorem anti_c_b (r s t u : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.c r s)) m (mode (W.Y (D.b t u)) n x) =
      -mode (W.Y (D.b t u)) n (mode (W.Y (D.c r s)) m x) +
        if m + n + 1 = 0 ∧ r = t ∧ s = u ∧ r < s then x else 0 := by
  rw [D.anti_b_c t u r s n m x, neg_add, neg_neg, add_assoc]
  by_cases hc : m + n + 1 = 0 ∧ r = t ∧ s = u ∧ r < s
  · obtain ⟨h1, rfl, rfl, h4⟩ := hc
    rw [ite_eq_left ⟨by omega, rfl, rfl, h4⟩, ite_eq_left ⟨h1, rfl, rfl, h4⟩, neg_add_cancel,
      add_zero]
  · have hc' : ¬ (n + m + 1 = 0 ∧ t = r ∧ u = s ∧ t < u) := by
      rintro ⟨h1, rfl, rfl, h4⟩
      exact hc ⟨by omega, rfl, rfl, h4⟩
    rw [ite_eq_right hc, ite_eq_right hc', neg_zero, add_zero, add_zero]

/-- The bracket of two currents, as a state. -/
noncomputable def br (r s t u : Fin N) : M :=
  (if s = t then D.J r u else 0) - (if u = r then D.J t s else 0)

theorem comm_J_J (r s t u : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.J r s)) m (mode (W.Y (D.J t u)) n x) =
      mode (W.Y (D.J t u)) n (mode (W.Y (D.J r s)) m x) +
        mode (W.Y (D.br r s t u)) (m + n) x +
        (if m + n = 0 then (m : ℂ) * (ℓ * kd N r s t u) else 0) • x := by
  have h := comm_apply D.H (D.J_even r s) (D.J_even t u) 2
    (fun j hj => by
      rw [D.J_J, ite_eq_right (by omega), ite_eq_right (by omega)]) m n x
  have e1 : gBinom m 1 = (m : ℂ) := by
    rw [gBinom]
    norm_num
  have e2 : mode (W.Y (D.J r s)) ((0 : ℕ) : ℤ) (D.J t u) = D.br r s t u := by
    rw [D.J_J, ite_eq_left rfl]
    rfl
  have e3 : mode (W.Y (D.J r s)) ((1 : ℕ) : ℤ) (D.J t u) = (ℓ * kd N r s t u) • W.vacuum := by
    rw [D.J_J, ite_eq_right one_ne_zero, ite_eq_left rfl]
  rw [h, koszul_zero_left, one_smul, Finset.sum_range_succ, Finset.sum_range_one, gBinom_zero,
    one_smul, e1, e2, e3, add_assoc, map_smul, mode_smul, LinearMap.smul_apply, vacuum_mode,
    smul_smul, Nat.cast_zero, sub_zero, Nat.cast_one]
  congr 2
  by_cases hmn : m + n = 0
  · rw [ite_eq_left (by omega), ite_eq_left hmn]
  · rw [ite_eq_right (by omega), ite_eq_right hmn, smul_zero, zero_smul]

/-- The annihilation modes of the ghosts kill the currents. -/
theorem b_J (r s t u : Fin N) (n : ℕ) : mode (W.Y (D.b t u)) n (D.J r s) = 0 := by
  have h := D.comm_J_b r s t u (-1) n W.vacuum
  rw [(W.creation _).1, (W.creation _).2 n (Int.natCast_nonneg n), map_zero] at h
  exact h.symm ▸ rfl

theorem c_J (r s t u : Fin N) (n : ℕ) : mode (W.Y (D.c t u)) n (D.J r s) = 0 := by
  have h := D.comm_J_c r s t u (-1) n W.vacuum
  rw [(W.creation _).1, (W.creation _).2 n (Int.natCast_nonneg n), map_zero] at h
  exact h.symm ▸ rfl

/-! ## The BRST current -/

/-- The character `χ` on the simple roots. -/
noncomputable def chi (χ : ℂ) (r s : Fin N) : ℂ := if s.val = r.val + 1 then χ else 0

/-- The current `J_rs` shifted by the character. -/
noncomputable def Jchi (χ : ℂ) (r s : Fin N) : M := D.J r s + chi χ r s • W.vacuum

theorem Jchi_even (χ : ℂ) (r s : Fin N) : D.Jchi χ r s ∈ W.parity 0 :=
  Submodule.add_mem _ (D.J_even r s) (Submodule.smul_mem _ _ W.vacuum_parity)

theorem Jchi_mode (χ : ℂ) (r s : Fin N) (n : ℤ) (x : M) :
    mode (W.Y (D.Jchi χ r s)) n x =
      mode (W.Y (D.J r s)) n x + chi χ r s • (if n = -1 then x else 0) := by
  rw [Jchi, map_add, mode_add, LinearMap.add_apply, map_smul, mode_smul, LinearMap.smul_apply,
    vacuum_mode]

/-- The creation mode `c^rs₍₋₁₎`. -/
noncomputable abbrev C (r s : Fin N) : End ℂ M := mode (W.Y (D.c r s)) (-1)

/-- The creation mode `b_rs₍₋₁₎`. -/
noncomputable abbrev B (r s : Fin N) : End ℂ M := mode (W.Y (D.b r s)) (-1)

theorem C_of_not_lt {r s : Fin N} (h : ¬ r < s) : D.C r s = 0 := by
  rw [C, D.c_of_not_lt h, map_zero, mode_zero]

theorem B_of_not_lt {r s : Fin N} (h : ¬ r < s) : D.B r s = 0 := by
  rw [B, D.b_of_not_lt h, map_zero, mode_zero]

/-- The cubic ghost term `∑ c^ij c^jk b_ik`. -/
noncomputable def cub : M := ∑ i, ∑ j, ∑ k, D.C i j (D.C j k (D.b i k))

/-- **The BRST current** `∑ (J_rs + χ_rs) c^rs − ∑ c^ij c^jk b_ik`. -/
noncomputable def q (χ : ℂ) : M :=
  (∑ r, ∑ s, mode (W.Y (D.Jchi χ r s)) (-1) (D.c r s)) - D.cub

theorem q_odd (χ : ℂ) : D.q χ ∈ W.parity 1 := by
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_)
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun k _ => ?_)
  · have h := W.parity_mode _ (D.Jchi_even χ r s) _ (D.c_odd r s) (-1)
    rwa [zero_add] at h
  · have h1 := W.parity_mode _ (D.c_odd j k) _ (D.b_odd i k) (-1)
    have h2 := W.parity_mode _ (D.c_odd i j) _ h1 (-1)
    rwa [show (1 : ZMod 2) + (1 + 1) = 1 by decide] at h2

/-- **The differential**: the zero mode of the BRST current. -/
noncomputable def Q (χ : ℂ) : End ℂ M := mode (W.Y (D.q χ)) 0

/-! ## The products of the generators with the BRST current -/

theorem c_mode_Jc (χ : ℂ) (p q r s : Fin N) (n : ℕ) :
    mode (W.Y (D.c p q)) n (mode (W.Y (D.Jchi χ r s)) (-1) (D.c r s)) = 0 := by
  rw [Jchi_mode, map_add, ← D.comm_J_c, D.c_c, map_zero, zero_add, ite_eq_left rfl, map_smul,
    D.c_c, smul_zero]

/-- An annihilation mode of `b` through a creation mode of `c`. -/
theorem ann_b_C (r s t u : Fin N) (n : ℕ) (x : M) :
    mode (W.Y (D.b r s)) n (D.C t u x) = -D.C t u (mode (W.Y (D.b r s)) n x) +
      if n = 0 ∧ r = t ∧ s = u ∧ r < s then x else 0 := by
  rw [C, D.anti_b_c r s t u n (-1) x]
  congr 1
  by_cases h : n = 0 ∧ r = t ∧ s = u ∧ r < s
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.2⟩]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h ⟨by omega, hh.2⟩)]

/-- An annihilation mode of `c` through a creation mode of `b`. -/
theorem ann_c_B (r s t u : Fin N) (n : ℕ) (x : M) :
    mode (W.Y (D.c r s)) n (D.B t u x) = -D.B t u (mode (W.Y (D.c r s)) n x) +
      if n = 0 ∧ r = t ∧ s = u ∧ r < s then x else 0 := by
  rw [B, D.anti_c_b r s t u n (-1) x]
  congr 1
  by_cases h : n = 0 ∧ r = t ∧ s = u ∧ r < s
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.2⟩]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h ⟨by omega, hh.2⟩)]

theorem ann_c_C (r s t u : Fin N) (n : ℕ) (x : M) :
    mode (W.Y (D.c r s)) n (D.C t u x) = -D.C t u (mode (W.Y (D.c r s)) n x) :=
  D.anti_c_c r s t u n (-1) x

theorem ann_b_B (r s t u : Fin N) (n : ℕ) (x : M) :
    mode (W.Y (D.b r s)) n (D.B t u x) = -D.B t u (mode (W.Y (D.b r s)) n x) :=
  D.anti_b_b r s t u n (-1) x

theorem c_mode_ccb (p q i j k : Fin N) (n : ℕ) :
    mode (W.Y (D.c p q)) n (D.C i j (D.C j k (D.b i k))) =
      if n = 0 ∧ p = i ∧ q = k ∧ p < q then D.C i j (D.c j k) else 0 := by
  rw [D.ann_c_C, D.ann_c_C, map_neg, neg_neg, D.c_b]
  by_cases h : n = 0 ∧ p = i ∧ q = k ∧ p < q
  · rw [ite_eq_left h, ite_eq_left h, (W.creation _).1]
  · rw [ite_eq_right h, ite_eq_right h, map_zero, map_zero]

theorem C_c_of_not_lt {p q : Fin N} (h : ¬ p < q) (j : Fin N) : D.C p j (D.c j q) = 0 := by
  by_cases h1 : p < j
  · rw [D.c_of_not_lt (fun h2 => h (lt_trans h1 h2)), map_zero]
  · rw [D.C_of_not_lt h1, LinearMap.zero_apply]

theorem c_mode_q (χ : ℂ) (p q : Fin N) (n : ℕ) :
    mode (W.Y (D.c p q)) n (D.q χ) = if n = 0 then -∑ j, D.C p j (D.c j q) else 0 := by
  rw [Data.q, Data.cub, map_sub, map_sum]
  simp only [map_sum, c_mode_Jc, c_mode_ccb, Finset.sum_const_zero, zero_sub]
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    congr 1
    by_cases hpq : p < q
    · simp only [hn, hpq, true_and, and_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => sum_pair p q fun i k => D.C i j (D.c j k)
    · simp only [hpq, and_false, ite_false, Finset.sum_const_zero, D.C_c_of_not_lt hpq]
  · rw [ite_eq_right hn]
    simp only [hn, false_and, ite_false, Finset.sum_const_zero, neg_zero]

theorem b_mode_Jc (χ : ℂ) (p q r s : Fin N) (n : ℕ) :
    mode (W.Y (D.b p q)) n (mode (W.Y (D.Jchi χ r s)) (-1) (D.c r s)) =
      if n = 0 ∧ p = r ∧ q = s ∧ p < q then D.Jchi χ r s else 0 := by
  rw [Jchi_mode, map_add, ← D.comm_J_b, D.b_c, ite_eq_left rfl, map_smul, D.b_c]
  by_cases h : n = 0 ∧ p = r ∧ q = s ∧ p < q
  · rw [ite_eq_left h, ite_eq_left h, (W.creation _).1, Jchi]
  · rw [ite_eq_right h, ite_eq_right h, map_zero, smul_zero, add_zero]

theorem b_mode_ccb (p q i j k : Fin N) (n : ℕ) :
    mode (W.Y (D.b p q)) n (D.C i j (D.C j k (D.b i k))) =
      (if n = 0 ∧ p = i ∧ q = j ∧ p < q then D.C j k (D.b i k) else 0) -
        (if n = 0 ∧ p = j ∧ q = k ∧ p < q then D.C i j (D.b i k) else 0) := by
  rw [D.ann_b_C, D.ann_b_C, D.b_b, map_zero, neg_zero, zero_add, add_comm, sub_eq_add_neg]
  congr 2
  by_cases h : n = 0 ∧ p = j ∧ q = k ∧ p < q
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem b_mode_q (χ : ℂ) (p q : Fin N) (n : ℕ) :
    mode (W.Y (D.b p q)) n (D.q χ) =
      if n = 0 ∧ p < q then
        D.Jchi χ p q - (∑ k, D.C q k (D.b p k) - ∑ i, D.C i p (D.b i q))
      else 0 := by
  rw [Data.q, Data.cub, map_sub, map_sum]
  simp only [map_sum, b_mode_Jc, b_mode_ccb, Finset.sum_sub_distrib]
  by_cases h : n = 0 ∧ p < q
  · obtain ⟨hn, hpq⟩ := h
    rw [ite_eq_left ⟨hn, hpq⟩]
    simp only [hn, hpq, true_and, and_true]
    congr 1
    · exact sum_pair p q fun r s => D.Jchi χ r s
    · congr 1
      · simp only [sum_ite_const]
        exact sum_pair p q fun i j => ∑ k, D.C j k (D.b i k)
      · exact Finset.sum_congr rfl fun i _ => sum_pair p q fun j k => D.C i j (D.b i k)
  · rw [ite_eq_right h]
    have h' : ∀ a b : Fin N, ¬ (n = 0 ∧ p = a ∧ q = b ∧ p < q) := fun a b hh => h ⟨hh.1, hh.2.2.2⟩
    simp only [h', ite_false, Finset.sum_const_zero, sub_zero]

theorem br_even (r s t u : Fin N) : D.br r s t u ∈ W.parity 0 := by
  refine Submodule.sub_mem _ ?_ ?_
  · split_ifs
    · exact D.J_even _ _
    · exact Submodule.zero_mem _
  · split_ifs
    · exact D.J_even _ _
    · exact Submodule.zero_mem _

theorem br_mode_c (r s t u p q : Fin N) (n : ℕ) :
    mode (W.Y (D.br r s t u)) n (D.c p q) = 0 := by
  rw [br, map_sub, mode_sub, LinearMap.sub_apply]
  split_ifs <;> simp only [D.J_c, map_zero, mode_zero, LinearMap.zero_apply, sub_zero]

theorem J_mode_Jc (χ : ℂ) (t u r s : Fin N) (n : ℕ) :
    mode (W.Y (D.J t u)) n (mode (W.Y (D.Jchi χ r s)) (-1) (D.c r s)) =
      if n = 0 then mode (W.Y (D.br t u r s)) (-1) (D.c r s)
      else if n = 1 then (ℓ * kd N t u r s) • D.c r s else 0 := by
  rw [Jchi_mode, map_add, ite_eq_left rfl, map_smul, D.J_c, smul_zero, add_zero,
    D.comm_J_J t u r s n (-1), D.J_c, map_zero, zero_add]
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left rfl, Nat.cast_zero, zero_add, ite_eq_right (by norm_num), zero_smul,
      add_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0
    have h := D.br_mode_c t u r s r s m
    rw [show ((m + 1 : ℕ) : ℤ) + -1 = (m : ℤ) by push_cast; ring, h, zero_add,
      ite_eq_right h0]
    by_cases h1 : m = 0
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left (by norm_num)]
      norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_smul]

theorem J_mode_ccb (t u i j k : Fin N) (n : ℕ) :
    mode (W.Y (D.J t u)) n (D.C i j (D.C j k (D.b i k))) = 0 := by
  rw [C, C, D.comm_J_c, D.comm_J_c, D.J_b, map_zero, map_zero]

theorem J_mode_q (χ : ℂ) (t u : Fin N) (n : ℕ) :
    mode (W.Y (D.J t u)) n (D.q χ) =
      if n = 0 then ∑ r, ∑ s, mode (W.Y (D.br t u r s)) (-1) (D.c r s)
      else if n = 1 then ∑ r, ∑ s, (ℓ * kd N t u r s) • D.c r s else 0 := by
  rw [Data.q, Data.cub, map_sub, map_sum]
  simp only [map_sum, J_mode_Jc, J_mode_ccb, Finset.sum_const_zero, sub_zero]
  split_ifs <;> simp only [Finset.sum_const_zero]

/-! ## The differential on the generators -/

theorem Q_c (χ : ℂ) (p q : Fin N) : D.Q χ (D.c p q) = -∑ j, D.C p j (D.c j q) := by
  have h0 : mode (W.Y (D.c p q)) 0 (D.q χ) = -∑ j, D.C p j (D.c j q) := by
    simpa using D.c_mode_q χ p q 0
  have h1 : mode (W.Y (D.c p q)) 1 (D.q χ) = 0 := by
    simpa using D.c_mode_q χ p q 1
  rw [Q, zero_skew D.H (D.q_odd χ) (D.c_odd p q)
    (fun j hj => by rw [c_mode_q, ite_eq_right (by omega)]), h0, h1, map_zero, sub_zero,
    koszul_one_one, neg_one_smul, neg_neg]

theorem Q_b (χ : ℂ) (p q : Fin N) :
    D.Q χ (D.b p q) =
      if p < q then D.Jchi χ p q - (∑ k, D.C q k (D.b p k) - ∑ i, D.C i p (D.b i q)) else 0 := by
  have h0 : mode (W.Y (D.b p q)) 0 (D.q χ) =
      if p < q then D.Jchi χ p q - (∑ k, D.C q k (D.b p k) - ∑ i, D.C i p (D.b i q))
      else 0 := by
    simpa using D.b_mode_q χ p q 0
  have h1 : mode (W.Y (D.b p q)) 1 (D.q χ) = 0 := by
    simpa using D.b_mode_q χ p q 1
  rw [Q, zero_skew D.H (D.q_odd χ) (D.b_odd p q)
    (fun j hj => by rw [b_mode_q, ite_eq_right (by omega)]), h0, h1, map_zero, sub_zero,
    koszul_one_one, neg_one_smul, neg_neg]

theorem Q_J (χ : ℂ) (t u : Fin N) :
    D.Q χ (D.J t u) = -(∑ r, ∑ s, mode (W.Y (D.br t u r s)) (-1) (D.c r s)) +
      ∑ r, ∑ s, (ℓ * kd N t u r s) • D.H.T (D.c r s) := by
  have h0 : mode (W.Y (D.J t u)) 0 (D.q χ) =
      ∑ r, ∑ s, mode (W.Y (D.br t u r s)) (-1) (D.c r s) := by
    simpa using D.J_mode_q χ t u 0
  have h1 : mode (W.Y (D.J t u)) 1 (D.q χ) = ∑ r, ∑ s, (ℓ * kd N t u r s) • D.c r s := by
    simpa using D.J_mode_q χ t u 1
  rw [Q, zero_skew D.H (D.q_odd χ) (D.J_even t u)
    (fun j hj => by rw [J_mode_q, ite_eq_right (by omega), ite_eq_right (by omega)]), h0, h1,
    koszul_zero_right, one_smul, neg_sub, sub_eq_neg_add, map_sum]
  simp only [map_sum, map_smul]

/-! ## The derivation property -/

theorem Q_vacuum (χ : ℂ) : D.Q χ W.vacuum = 0 := (W.creation _).2 0 le_rfl

/-- The differential on a product with an odd first factor. -/
theorem Q_mode_odd (χ : ℂ) {u : M} (hu : u ∈ W.parity 1) (v : M) (n : ℤ) :
    D.Q χ (mode (W.Y u) n v) = mode (W.Y (D.Q χ u)) n v - mode (W.Y u) n (D.Q χ v) := by
  have h := odd_zeroMode_deriv (zeroModeCommutator_of_translation D.H) (D.q_odd χ) u v n
  rw [BRST.sgn_homog hu, parSign_one, neg_one_smul, map_neg, mode_neg, LinearMap.neg_apply,
    ← sub_eq_add_neg] at h
  exact h

/-- The differential on a product with an even first factor. -/
theorem Q_mode_even (χ : ℂ) {u : M} (hu : u ∈ W.parity 0) (v : M) (n : ℤ) :
    D.Q χ (mode (W.Y u) n v) = mode (W.Y (D.Q χ u)) n v + mode (W.Y u) n (D.Q χ v) := by
  have h := odd_zeroMode_deriv (zeroModeCommutator_of_translation D.H) (D.q_odd χ) u v n
  rw [BRST.sgn_homog hu, parSign_zero, one_smul] at h
  exact h

/-- The differential commutes with the translation. -/
theorem Q_T (χ : ℂ) (u : M) : D.Q χ (D.H.T u) = D.H.T (D.Q χ u) := by
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := (BRST.parGrading W).exists_parity_decomp u
  rw [map_add, map_add, map_add, map_add, T_eq, T_eq, T_eq, T_eq, D.Q_mode_even χ h₀,
    D.Q_mode_odd χ h₁, D.Q_vacuum, map_zero, map_zero, add_zero, sub_zero]

/-! ## Words in the creation modes of the ghosts -/

theorem C_C (r s t u : Fin N) (x : M) : D.C r s (D.C t u x) = -D.C t u (D.C r s x) :=
  D.anti_c_c r s t u (-1) (-1) x

theorem B_C (r s t u : Fin N) (x : M) : D.B r s (D.C t u x) = -D.C t u (D.B r s x) := by
  rw [B, C, D.anti_b_c r s t u (-1) (-1) x, ite_eq_right (fun h => by omega), add_zero]

theorem B_c (r s t u : Fin N) : D.B r s (D.c t u) = -D.C t u (D.b r s) := by
  have h := D.B_C r s t u W.vacuum
  rwa [C, B, (W.creation _).1, (W.creation _).1] at h

/-- A product of two `c` ghosts, times a `c` ghost. -/
theorem Cc_mode_c (t u v w r s : Fin N) :
    mode (W.Y (D.C t u (D.c v w))) (-1) (D.c r s) = D.C t u (D.C v w (D.c r s)) := by
  rw [C, NPCalc.nprod_apply D.H (D.c_odd t u) (D.c_odd v w) (-1) (D.c r s) 1 0
    (fun j hj => by
      rw [show (-1 : ℤ) + (j : ℤ) = ((j - 1 : ℕ) : ℤ) by omega, D.c_c])
    (fun j _ => D.c_c t u r s j)]
  simp only [Finset.sum_range_one, Nat.cast_zero, sub_zero, add_zero, Finset.range_zero,
    Finset.sum_empty, smul_zero]

/-- A product of a `c` and a `b` ghost, times a `c` ghost: one contraction. -/
theorem Cb_mode_c (t u v w r s : Fin N) :
    mode (W.Y (D.C t u (D.b v w))) (-1) (D.c r s) = D.C t u (D.B v w (D.c r s)) +
      if v = r ∧ w = s ∧ v < w then D.H.T (D.c t u) else 0 := by
  have h := D.b_c v w r s 0
  rw [Nat.cast_zero] at h
  rw [C, NPCalc.nprod_apply D.H (D.c_odd t u) (D.b_odd v w) (-1) (D.c r s) 2 0
    (fun j hj => by
      rw [show (-1 : ℤ) + (j : ℤ) = ((j - 1 : ℕ) : ℤ) by omega, D.b_c,
        ite_eq_right (fun h => by omega)])
    (fun j _ => D.c_c t u r s j), Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_zero, smul_zero, add_zero, Nat.cast_zero, sub_zero, add_zero, Nat.cast_one,
    show (-1 : ℤ) + 1 = 0 by norm_num, h, show (-1 : ℤ) - 1 = -2 by norm_num]
  congr 1
  by_cases hc : v = r ∧ w = s ∧ v < w
  · rw [ite_eq_left ⟨rfl, hc⟩, ite_eq_left hc, T_eq]
  · rw [ite_eq_right (fun hh => hc hh.2), ite_eq_right hc, map_zero]

/-- A product of two `c` ghosts, times a `b` ghost: two contractions. -/
theorem Cc_mode_b (t u v w r s : Fin N) :
    mode (W.Y (D.C t u (D.c v w))) (-1) (D.b r s) = D.C t u (D.C v w (D.b r s)) +
      (if v = r ∧ w = s ∧ v < w then D.H.T (D.c t u) else 0) -
      (if t = r ∧ u = s ∧ t < u then D.H.T (D.c v w) else 0) := by
  have e1 : mode (W.Y (D.c v w)) (-1 + ((1 : ℕ) : ℤ)) (D.b r s) =
      if v = r ∧ w = s ∧ v < w then W.vacuum else 0 := by
    simpa using D.c_b v w r s 0
  have e2 : mode (W.Y (D.c t u)) ((0 : ℕ) : ℤ) (D.b r s) =
      if t = r ∧ u = s ∧ t < u then W.vacuum else 0 := by
    simpa using D.c_b t u r s 0
  rw [C, NPCalc.nprod_apply D.H (D.c_odd t u) (D.c_odd v w) (-1) (D.b r s) 2 1
    (fun j hj => by
      rw [show (-1 : ℤ) + (j : ℤ) = ((j - 1 : ℕ) : ℤ) by omega, D.c_b,
        ite_eq_right (fun h => by omega)])
    (fun j hj => by rw [D.c_b, ite_eq_right (fun h => by omega)]), Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_one, koszul_one_one, neg_one_smul, e1, e2]
  simp only [Nat.cast_zero, Nat.cast_one, sub_zero, add_zero]
  rw [show (-1 : ℤ) - 1 = -2 by norm_num, ← sub_eq_add_neg]
  congr 1
  · congr 1
    split_ifs with hc
    · rw [T_eq]
    · rw [map_zero]
  · split_ifs with hc
    · rw [T_eq]
    · rw [map_zero]

theorem C_J (r s t u : Fin N) : D.C r s (D.J t u) = mode (W.Y (D.J t u)) (-1) (D.c r s) := by
  have h := D.comm_J_c t u r s (-1) (-1) W.vacuum
  rw [(W.creation _).1, (W.creation _).1] at h
  exact h.symm

theorem C_Jchi (χ : ℂ) (r s t u : Fin N) :
    D.C r s (D.Jchi χ t u) = mode (W.Y (D.Jchi χ t u)) (-1) (D.c r s) := by
  rw [Jchi_mode, ite_eq_left rfl, Jchi, map_add, map_smul, D.C_J, C, (W.creation _).1]

/-- **The differential on a current**: `Q J_tu = −∑ J_ts c^us + ∑ J_ru c^rt + ℓ ∂c^ut`. -/
theorem Q_J' (χ : ℂ) (t u : Fin N) :
    D.Q χ (D.J t u) = -(∑ s, mode (W.Y (D.J t s)) (-1) (D.c u s)) +
      ∑ r, mode (W.Y (D.J r u)) (-1) (D.c r t) + ℓ • D.H.T (D.c u t) := by
  have e1 : (∑ r, ∑ s, mode (W.Y (D.br t u r s)) (-1) (D.c r s)) =
      (∑ s, mode (W.Y (D.J t s)) (-1) (D.c u s)) -
        ∑ r, mode (W.Y (D.J r u)) (-1) (D.c r t) := by
    have h : ∀ r s, mode (W.Y (D.br t u r s)) (-1) (D.c r s) =
        (if u = r then mode (W.Y (D.J t s)) (-1) (D.c r s) else 0) -
          (if s = t then mode (W.Y (D.J r u)) (-1) (D.c r s) else 0) := by
      intro r s
      rw [br, map_sub, mode_sub, LinearMap.sub_apply]
      congr 1 <;> split_ifs <;> simp only [map_zero, mode_zero, LinearMap.zero_apply]
    simp only [h, Finset.sum_sub_distrib]
    congr 1
    · simp only [sum_ite_const]
      exact sum_single u fun r => ∑ s, mode (W.Y (D.J t s)) (-1) (D.c r s)
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ t)]
  have e2 : (∑ r, ∑ s, (ℓ * kd N t u r s) • D.H.T (D.c r s)) = ℓ • D.H.T (D.c u t) := by
    have h : ∀ r s, (ℓ * kd N t u r s) • D.H.T (D.c r s) =
        if u = r ∧ t = s then ℓ • D.H.T (D.c r s) else 0 := by
      intro r s
      by_cases hrs : r = s
      · subst hrs
        rw [D.c_self, map_zero, smul_zero, smul_zero, ite_self]
      · rw [kd, ite_eq_right (fun hh : t = u ∧ r = s => hrs hh.2), sub_zero]
        by_cases h1 : u = r ∧ s = t
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.symm⟩, mul_one]
        · rw [ite_eq_right h1, ite_eq_right (fun hh => h1 ⟨hh.1, hh.2.symm⟩), mul_zero, zero_smul]
    simp only [h]
    exact sum_pair u t fun r s => ℓ • D.H.T (D.c r s)
  rw [D.Q_J, e1, e2, neg_sub, sub_eq_neg_add]

/-! ## The square of the differential -/

/-- Minus the ghost number current `∑ b_rs c^rs`. -/
noncomputable def g : M := ∑ r, ∑ s, D.B r s (D.c r s)

theorem mode_ite_c (X : M) (r s : Fin N) :
    mode (W.Y (if r < s then X else 0)) (-1) (D.c r s) = mode (W.Y X) (-1) (D.c r s) := by
  by_cases h : r < s
  · rw [ite_eq_left h]
  · rw [D.c_of_not_lt h, map_zero, map_zero]

theorem Cb_mode_c_diag₁ (r s k : Fin N) :
    mode (W.Y (D.C s k (D.b r k))) (-1) (D.c r s) = D.C r s (D.C s k (D.b r k)) := by
  rw [D.Cb_mode_c, D.B_c, map_neg, D.C_C, neg_neg]
  have h : (if r = r ∧ k = s ∧ r < k then D.H.T (D.c s k) else 0) = 0 := by
    split_ifs with hh
    · obtain ⟨-, rfl, -⟩ := hh
      rw [D.c_self, map_zero]
    · rfl
  rw [h, add_zero]

theorem Cb_mode_c_diag₂ (r s i : Fin N) :
    mode (W.Y (D.C i r (D.b i s))) (-1) (D.c r s) = -D.C i r (D.C r s (D.b i s)) := by
  rw [D.Cb_mode_c, D.B_c, map_neg]
  have h : (if i = r ∧ s = s ∧ i < s then D.H.T (D.c i r) else 0) = 0 := by
    split_ifs with hh
    · obtain ⟨rfl, -, -⟩ := hh
      rw [D.c_self, map_zero]
    · rfl
  rw [h, add_zero]

theorem Q_Bc (χ : ℂ) (r s : Fin N) :
    D.Q χ (D.B r s (D.c r s)) = mode (W.Y (D.Jchi χ r s)) (-1) (D.c r s) -
      ∑ k, D.C r s (D.C s k (D.b r k)) - ∑ i, D.C i r (D.C r s (D.b i s)) +
      ∑ j, D.C r j (D.C j s (D.b r s)) := by
  rw [B, D.Q_mode_odd χ (D.b_odd r s), D.Q_b, D.mode_ite_c, D.Q_c, map_sub, mode_sub,
    LinearMap.sub_apply, map_sub, mode_sub, LinearMap.sub_apply, mode_Y_sum, mode_Y_sum, map_neg,
    sub_neg_eq_add, map_sum]
  simp only [D.Cb_mode_c_diag₁, D.Cb_mode_c_diag₂, Finset.sum_neg_distrib]
  have h : ∀ j, mode (W.Y (D.b r s)) (-1) (D.C r j (D.c j s)) = D.C r j (D.C j s (D.b r s)) := by
    intro j
    change D.B r s (D.C r j (D.c j s)) = _
    rw [D.B_C, D.B_c, map_neg, neg_neg]
  simp only [h]
  abel

/-- **The BRST current is exact**: `q = Q g`. -/
theorem Q_g (χ : ℂ) : D.Q χ D.g = D.q χ := by
  rw [g, map_sum]
  simp only [map_sum, D.Q_Bc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Data.q, Data.cub]
  have e2 : (∑ r, ∑ s, ∑ i, D.C i r (D.C r s (D.b i s))) =
      ∑ i, ∑ j, ∑ k, D.C i j (D.C j k (D.b i k)) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e3 : (∑ r, ∑ s, ∑ j, D.C r j (D.C j s (D.b r s))) =
      ∑ i, ∑ j, ∑ k, D.C i j (D.C j k (D.b i k)) :=
    Finset.sum_congr rfl fun r _ => Finset.sum_comm
  rw [e2, e3]
  abel

theorem Q_parity (χ : ℂ) {p : ZMod 2} {u : M} (hu : u ∈ W.parity p) :
    D.Q χ u ∈ W.parity (1 + p) :=
  W.parity_mode _ (D.q_odd χ) _ hu 0

theorem QQ_c (χ : ℂ) (p q : Fin N) : D.Q χ (D.Q χ (D.c p q)) = 0 := by
  have key : ∀ j, D.Q χ (D.C p j (D.c j q)) =
      -(∑ m, D.C p m (D.C m j (D.c j q))) + ∑ m, D.C p j (D.C j m (D.c m q)) := by
    intro j
    rw [C, D.Q_mode_odd χ (D.c_odd p j), D.Q_c, D.Q_c, map_neg, mode_neg, LinearMap.neg_apply,
      mode_Y_sum, map_neg, sub_neg_eq_add, map_sum]
    simp only [D.Cc_mode_c]
  rw [D.Q_c, map_neg, map_sum]
  simp only [key, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j m => D.C p j (D.C j m (D.c m q))), neg_add_cancel, neg_zero]

theorem Q_Jchi (χ : ℂ) (p q : Fin N) : D.Q χ (D.Jchi χ p q) = D.Q χ (D.J p q) := by
  rw [Jchi, map_add, map_smul, D.Q_vacuum, smul_zero, add_zero]

theorem Cc_mode_b_of_lt₁ {p q : Fin N} (h : p < q) (m k : Fin N) :
    mode (W.Y (D.C q m (D.c m k))) (-1) (D.b p k) = D.C q m (D.C m k (D.b p k)) := by
  rw [D.Cc_mode_b]
  have h1 : (if m = p ∧ k = k ∧ m < k then D.H.T (D.c q m) else 0) = 0 := by
    split_ifs with hh
    · obtain ⟨rfl, -, -⟩ := hh
      rw [D.c_of_not_lt (not_lt.mpr h.le), map_zero]
    · rfl
  have h2 : (if q = p ∧ m = k ∧ q < m then D.H.T (D.c m k) else 0) = 0 :=
    ite_eq_right (fun hh => (ne_of_gt h) hh.1)
  rw [h1, h2, add_zero, sub_zero]

theorem Cc_mode_b_of_lt₂ {p q : Fin N} (h : p < q) (i m : Fin N) :
    mode (W.Y (D.C i m (D.c m p))) (-1) (D.b i q) = D.C i m (D.C m p (D.b i q)) := by
  rw [D.Cc_mode_b]
  have h1 : (if m = i ∧ p = q ∧ m < p then D.H.T (D.c i m) else 0) = 0 :=
    ite_eq_right (fun hh => (ne_of_lt h) hh.2.1)
  have h2 : (if i = i ∧ m = q ∧ i < m then D.H.T (D.c m p) else 0) = 0 := by
    split_ifs with hh
    · obtain ⟨-, rfl, -⟩ := hh
      rw [D.c_of_not_lt (not_lt.mpr h.le), map_zero]
    · rfl
  rw [h1, h2, add_zero, sub_zero]

theorem C_ite₁ {p q : Fin N} (h : p < q) (k : Fin N) (X : M) :
    D.C q k (if p < k then X else 0) = D.C q k X := by
  by_cases hk : p < k
  · rw [ite_eq_left hk]
  · rw [D.C_of_not_lt (fun hq => hk (lt_trans h hq)), LinearMap.zero_apply, LinearMap.zero_apply]

theorem C_ite₂ {p q : Fin N} (h : p < q) (i : Fin N) (X : M) :
    D.C i p (if i < q then X else 0) = D.C i p X := by
  by_cases hi : i < q
  · rw [ite_eq_left hi]
  · rw [D.C_of_not_lt (fun hp => hi (lt_trans hp h)), LinearMap.zero_apply, LinearMap.zero_apply]

theorem Q_Cb₁ (χ : ℂ) {p q : Fin N} (h : p < q) (k : Fin N) :
    D.Q χ (D.C q k (D.b p k)) = -(∑ m, D.C q m (D.C m k (D.b p k))) -
      D.C q k (D.Jchi χ p k) + ∑ k', D.C q k (D.C k k' (D.b p k')) -
      ∑ i, D.C q k (D.C i p (D.b i k)) := by
  rw [C, D.Q_mode_odd χ (D.c_odd q k), D.Q_c, D.Q_b, map_neg, mode_neg, LinearMap.neg_apply,
    mode_Y_sum]
  simp only [D.Cc_mode_b_of_lt₁ h]
  change _ - D.C q k _ = _
  rw [D.C_ite₁ h, map_sub, map_sub, map_sum, map_sum]
  abel

theorem Q_Cb₂ (χ : ℂ) {p q : Fin N} (h : p < q) (i : Fin N) :
    D.Q χ (D.C i p (D.b i q)) = -(∑ m, D.C i m (D.C m p (D.b i q))) -
      D.C i p (D.Jchi χ i q) + ∑ k, D.C i p (D.C q k (D.b i k)) -
      ∑ i', D.C i p (D.C i' i (D.b i' q)) := by
  rw [C, D.Q_mode_odd χ (D.c_odd i p), D.Q_c, D.Q_b, map_neg, mode_neg, LinearMap.neg_apply,
    mode_Y_sum]
  simp only [D.Cc_mode_b_of_lt₂ h]
  change _ - D.C i p _ = _
  rw [D.C_ite₂ h, map_sub, map_sub, map_sum, map_sum]
  abel

theorem Jchi_sum₁ (χ : ℂ) {p q : Fin N} (h : p < q) :
    (∑ k, D.C q k (D.Jchi χ p k)) = ∑ s, mode (W.Y (D.J p s)) (-1) (D.c q s) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D.C_Jchi, Jchi_mode, ite_eq_left rfl, chi]
  by_cases hk : k.val = p.val + 1
  · rw [D.c_of_not_lt (fun hq : q < k => by
      have h1 : p.val < q.val := h
      have h2 : q.val < k.val := hq
      omega), map_zero, smul_zero, add_zero]
  · rw [ite_eq_right hk, zero_smul, add_zero]

theorem Jchi_sum₂ (χ : ℂ) {p q : Fin N} (h : p < q) :
    (∑ i, D.C i p (D.Jchi χ i q)) = ∑ r, mode (W.Y (D.J r q)) (-1) (D.c r p) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.C_Jchi, Jchi_mode, ite_eq_left rfl, chi]
  by_cases hi : q.val = i.val + 1
  · rw [D.c_of_not_lt (fun hp : i < p => by
      have h1 : p.val < q.val := h
      have h2 : i.val < p.val := hp
      omega), map_zero, smul_zero, add_zero]
  · rw [ite_eq_right hi, zero_smul, add_zero]

theorem QQ_b (χ : ℂ) (p q : Fin N) : D.Q χ (D.Q χ (D.b p q)) = 0 := by
  by_cases h : p < q
  · rw [D.Q_b, ite_eq_left h, map_sub, map_sub, map_sum, map_sum, D.Q_Jchi, D.Q_J',
      D.c_of_not_lt (not_lt.mpr h.le), map_zero, smul_zero, add_zero]
    simp only [D.Q_Cb₁ χ h, D.Q_Cb₂ χ h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rw [D.Jchi_sum₁ χ h, D.Jchi_sum₂ χ h]
    have eA : (∑ k, ∑ k', D.C q k (D.C k k' (D.b p k'))) =
        ∑ k, ∑ m, D.C q m (D.C m k (D.b p k)) := Finset.sum_comm
    have eAB : (∑ i, ∑ k, D.C i p (D.C q k (D.b i k))) =
        -∑ k, ∑ i, D.C q k (D.C i p (D.b i k)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => D.C_C i p q k _
    have eB : (∑ i, ∑ i', D.C i p (D.C i' i (D.b i' q))) =
        -∑ i, ∑ m, D.C i m (D.C m p (D.b i q)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => D.C_C i p i' i _
    rw [eA, eAB, eB]
    abel
  · rw [D.b_of_not_lt h, map_zero, map_zero]

/-- **The BRST current is closed.** -/
theorem Q_q (χ : ℂ) : D.Q χ (D.q χ) = 0 := by
  rw [← D.Q_g, g, map_sum, map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hb : D.Q χ (D.b r s) ∈ W.parity 0 := by
    have h := D.Q_parity χ (D.b_odd r s)
    rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h
  rw [B, D.Q_mode_odd χ (D.b_odd r s), map_sub, D.Q_mode_even χ hb, D.Q_mode_odd χ (D.b_odd r s),
    D.QQ_b, D.QQ_c, map_zero, mode_zero, LinearMap.zero_apply, map_zero]
  abel

/-- **The differential squares to zero.** -/
theorem Q_sq (χ : ℂ) : D.Q χ * D.Q χ = 0 := by
  have h := odd_zeroMode_square (zeroModeCommutator_of_translation D.H) (D.q_odd χ)
  change D.Q χ * D.Q χ = _ at h
  rw [h]
  change (1 / 2 : ℂ) • mode (W.Y (D.Q χ (D.q χ))) 0 = 0
  rw [D.Q_q, map_zero, mode_zero, smul_zero]

/-- **The differential as a BRST differential**: an odd derivation of all products with square
zero, so that its cohomology has a vacuum and products. -/
noncomputable def differential (χ : ℂ) : BRST.Differential W where
  Q := D.Q χ
  Q_odd p v hv := by
    have h := D.Q_parity χ hv
    rwa [add_comm (1 : ZMod 2) p] at h
  Q_sq := D.Q_sq χ
  Q_deriv := odd_zeroMode_deriv (zeroModeCommutator_of_translation D.H) (D.q_odd χ)

end Data

end VOA.DSSln
