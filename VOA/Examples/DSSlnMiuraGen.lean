/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiuraImage

/-!
# The Miura generators and the images of the generators of the cohomology

The Miura generators `Miura.gen α N k` of `N` bosons are the coefficients of the product of the
operators `t + X_a + α∂` over the bosons (`tseq_gen`), the bosons added one at a time through
the inclusions `FockN L → FockN N` (`embN`).  Writing each boson as its centred part plus the
mean `X̄` of the bosons, `MiuraStep.tseq_add` separates the mean (`gen_decouple`):

  `gen α N k = ∑_i U_i · P_{i, N − k}`,

where `U_i = tseq ybos N i` are the coefficients of the product over the centred bosons — the
images of the generators of the Drinfeld–Sokolov cohomology (`Examples.DSSlnMiuraImage`) — and
`P_{i, j}` those of the product of `i` operators `t + X̄ + α∂`.

## Main declarations

* `DSSln.embN`, `embN_castSuccN`, `dN_embN` — the inclusions of the Fock spaces.
* `DSSln.bosN`, `tseq_gen` — **the Miura generators as coefficients of a product.**
* `DSSln.Xbar`, `ybos_add_Xbar`, `tseq_congr`, `gen_decouple` — **the separation of the mean.**
-/

namespace VOA.DSSln

open MvPolynomial HeisenbergN

noncomputable section

variable {N : ℕ}

/-! ## §1  The inclusions of the Fock spaces -/

/-- The inclusion of the Fock space of the first `L` bosons into that of `N` bosons. -/
def embN (L : ℕ) (h : L ≤ N) : FockN L →ₐ[ℂ] FockN N := rename (Prod.map id (Fin.castLE h))

theorem embN_X (L : ℕ) (h : L ≤ N) (i : ℕ) (a : Fin L) :
    embN L h (X (i, a)) = X (i, Fin.castLE h a) := by
  rw [embN, rename_X]
  rfl

theorem embN_castSuccN (L : ℕ) (h : L + 1 ≤ N) (p : FockN L) :
    embN (L + 1) h (castSuccN L p) = embN L (by omega) p := by
  rw [embN, castSuccN, embN, rename_rename]
  congr 1

theorem embN_self (p : FockN N) : embN N le_rfl p = p := by
  have e : (Prod.map id (Fin.castLE (le_refl N)) : ℕ × Fin N → ℕ × Fin N) = id := by
    funext x
    exact Prod.ext rfl (Fin.ext rfl)
  rw [embN, e, rename_id_apply]

/-- The inclusions commute with the derivations. -/
theorem dN_embN (L : ℕ) (h : L ≤ N) (p : FockN L) :
    dN N (embN L h p) = embN L h (dN L p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    obtain ⟨i, a⟩ := v
    have e1 : dN L (p * X (i, a)) =
        p * (((i : ℂ) + 1) • X (i + 1, a)) + X (i, a) * dN L p := by
      rw [Derivation.leibniz, dN_X, smul_eq_mul, smul_eq_mul]
    have e2 : dN N (embN L h p * X (i, Fin.castLE h a)) =
        embN L h p * (((i : ℂ) + 1) • X (i + 1, Fin.castLE h a)) +
          X (i, Fin.castLE h a) * dN N (embN L h p) := by
      rw [Derivation.leibniz, dN_X, smul_eq_mul, smul_eq_mul]
    rw [map_mul, embN_X, e2, hp, e1, map_add, map_mul, map_mul, map_smul, embN_X, embN_X]

/-! ## §2  The Miura generators as coefficients of a product -/

/-- The bosons, as a sequence. -/
def bosN (N : ℕ) (a : ℕ) : FockN N := if h : a < N then X (0, ⟨a, h⟩) else 0

/-- **The Miura generators of the first `L` bosons are the coefficients of the product of the
operators `t + X_a + α∂`.** -/
theorem tseq_gen (α : ℂ) : ∀ (L : ℕ) (h : L ≤ N) (j : ℕ), j ≤ L →
    MiuraStep.tseq (dN N) α (bosN N) L j = embN L h (Miura.gen α L (L - j)) := by
  intro L
  induction L with
  | zero =>
    intro h j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [MiuraStep.tseq_zero, ite_eq_left rfl, Nat.sub_zero, Miura.gen_zero, map_one]
  | succ L ih =>
    intro h j hj
    by_cases hjL : j = L + 1
    · subst hjL
      rw [MiuraStep.tseq_self, Nat.sub_self, Miura.gen_zero, map_one]
    · have hj' : j ≤ L := by omega
      have e : L + 1 - j = (L - j) + 1 := by omega
      rw [MiuraStep.tseq_succ, MiuraStep.tstep, e, Miura.gen_succ_succ, map_add, map_add,
        map_mul, map_smul, embN_castSuccN, embN_castSuccN, embN_X, ← dN_embN, embN_castSuccN,
        ih (by omega) j hj']
      have hb : bosN N L = X (0, ⟨L, by omega⟩) := by
        rw [bosN, dite_eq_left (by omega : L < N)]
      rw [hb, show (Fin.castLE h (Fin.last L) : Fin N) = ⟨L, by omega⟩ from Fin.ext rfl]
      by_cases hj0 : j = 0
      · subst hj0
        rw [ite_eq_left rfl, Nat.sub_zero, Miura.gen_eq_zero_of_lt α L (L + 1) (by omega),
          map_zero]
        ring
      · rw [ite_eq_right hj0, ih (by omega) (j - 1) (by omega),
          show L - (j - 1) = L - j + 1 by omega]
        ring

/-! ## §3  The separation of the mean -/

/-- The mean of the bosons. -/
def Xbar (N : ℕ) : FockN N := (1 / (N : ℂ)) • ∑ b : Fin N, X (0, b)

theorem ybos_add_Xbar {a : ℕ} (ha : a < N) : ybos a + Xbar N = X (0, ⟨a, ha⟩) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ybos, dite_eq_left ha, bpoly, Xbar]
  simp only [theta, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.rev_rev, Finset.smul_sum]
  abel

theorem tseq_congr {R : Type*} [CommRing R] [Algebra ℂ R] (d : Derivation ℂ R R) (α : ℂ)
    (ξ ξ' : ℕ → R) : ∀ L : ℕ, (∀ a < L, ξ a = ξ' a) →
      MiuraStep.tseq d α ξ L = MiuraStep.tseq d α ξ' L := by
  intro L
  induction L with
  | zero => exact fun _ => rfl
  | succ L ih =>
    intro h
    funext j
    rw [MiuraStep.tseq_succ, MiuraStep.tseq_succ, ih fun a ha => h a (by omega),
      h L (Nat.lt_succ_self L)]

/-- **The separation of the mean** in the Miura generators: they are combinations of the
coefficients `U_i` of the product over the centred bosons with coefficients polynomial in the
mean and its derivatives. -/
theorem gen_decouple (α : ℂ) {k : ℕ} (hk : k ≤ N) :
    Miura.gen α N k = ∑ i ∈ Finset.range (N + 1),
      MiuraStep.tseq (dN N) α ybos N i *
        MiuraStep.tseq (dN N) α (fun _ => Xbar N) i (N - k) := by
  have h1 := tseq_gen (N := N) α N le_rfl (N - k) (Nat.sub_le N k)
  rw [Nat.sub_sub_self hk, embN_self] at h1
  rw [← h1, tseq_congr (dN N) α (bosN N) (fun a => ybos a + Xbar N) N fun a ha => by
    rw [bosN, dite_eq_left ha, ybos_add_Xbar ha]]
  exact MiuraStep.tseq_add (dN N) α ybos (Xbar N) N (N - k)

end

end VOA.DSSln
