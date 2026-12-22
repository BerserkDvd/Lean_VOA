/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.Permutation

/-!
# Wick's theorem

If all nonnegative products of the first state with the other insertions are multiples of the
vacuum, the recursion for correlation functions becomes the expansion of a sum over pairings with
respect to the partner of the first insertion:

  `⟨v₀(z₀) v₁(z₁) ⋯⟩ = ∑_j ± ⟨v₀(z₀) v_j(z_j)⟩ ⟨v₁(z₁) ⋯ (v_j omitted) ⋯⟩`.

If the same holds for all insertions, repeated use gives the sum over all pairings with the Koszul
sign of the reordering.  `FreeFields` is a family of states of this kind, with operator products

  `a_i(z) a_j(w) ∼ c_ij / (z - w) ^ (k_ij + 1)`.

It covers free bosons and fermions, symplectic bosons and fermions, and ghost systems.

## Main declarations

* `sphereCorr_wick` — **the recursive form of Wick's theorem.**
* `FreeFields` — families of states whose nonnegative products are multiples of the vacuum.
* `FreeFields.sphereCorr_add_two`, `FreeFields.sphereCorr_of_odd` — the recursion for their
  correlation functions, which vanish for an odd number of insertions.
* `FreeFields.sphereCorr_congr` — they are determined by the operator products.
* `FreeFields.sphereCorr_two`, `FreeFields.sphereCorr_four` — the two- and four-point functions.
-/

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱} {n : ℕ}

/-- **Wick's theorem**, in recursive form: `v₀` is contracted with each of the other insertions, and
the remaining ones form a correlation function of `n` insertions.  The sign is the Koszul sign of
moving `v₀` past the insertions that precede its partner. -/
theorem sphereCorr_wick (ω : VacuumFunctional V) {q : Fin (n + 2) → ZMod 2} {v : Fin (n + 2) → 𝒱}
    (hv : ∀ i, v i ∈ V.parity (q i)) (hω : ω (v 0) = 0)
    (hcentral : ∀ (j : Fin (n + 1)) (m : ℕ), ∃ c : ℂ, V.smul (v 0) m (v j.succ) = c • V.vacuum) :
    sphereCorr ω (n + 2) v =
      ∑ j : Fin (n + 1), (∏ i ∈ Finset.Iio j, koszul (q 0) (q i.succ)) •
        ((∑ᶠ m : ℕ, ω (V.smul (v 0) m (v j.succ)) • zPole (n + 2) 0 j.succ m) *
          renameRat ((Fin.succAboveEmb j).trans (Fin.succEmb (n + 1)))
            (sphereCorr ω n fun k => v (j.succAbove k).succ)) := by
  rw [sphereCorr_succ_homog ω hv, hω, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have hren : shift0 (n + 1) (renameRat (Fin.succAboveEmb j)
      (sphereCorr ω n fun k => v (j.succAbove k).succ)) =
      renameRat ((Fin.succAboveEmb j).trans (Fin.succEmb (n + 1)))
        (sphereCorr ω n fun k => v (j.succAbove k).succ) := by
    rw [shift0, ← AlgHom.comp_apply, renameRat_comp]
    rfl
  have hins (x : 𝒱) : Function.update (fun k => v k.succ) j x =
      Fin.insertNth (α := fun _ => 𝒱) j x fun k => v (j.succAbove k).succ := by
    rw [← Fin.insertNth_self_removeNth j fun k => v k.succ, Fin.update_insertNth]
    rfl
  -- The products of `v₀` with its partner are multiples of the vacuum, which can be removed.
  have hterm (m : ℕ) : shift0 (n + 1) (sphereCorr ω (n + 1)
      (Function.update (fun k => v k.succ) j (V.smul (v 0) m (v j.succ)))) =
      ω (V.smul (v 0) m (v j.succ)) • renameRat ((Fin.succAboveEmb j).trans (Fin.succEmb (n + 1)))
        (sphereCorr ω n fun k => v (j.succAbove k).succ) := by
    obtain ⟨c, hc⟩ := hcentral j m
    rw [hc, MultilinearMap.map_update_smul, hins, sphereCorr_insert_vacuum, algHom_rat_smul, hren,
      map_smul, ω.apply_vacuum, smul_eq_mul, mul_one]
  rw [finsum_mul' _ _ ((finite_support_modes V (v 0) (v j.succ)
    (fun m x => ω x • zPole (n + 2) 0 j.succ m) fun m => by simp))]
  refine finsum_congr fun m => ?_
  rw [hterm, mul_smul_comm, smul_mul_assoc]

/-! ## Free fields -/

/-- **Free fields**: states of definite parity with vanishing vacuum expectation value and operator
products `a_i(z) a_j(w) ∼ c_ij / (z - w) ^ (k_ij + 1)`.  Fields of weight one half labelled by a
vector space with a bilinear form are `AffineGeneral.Gauging.FreeFields`. -/
structure FreeFields {ι : Type*} (ω : VacuumFunctional V) (a : ι → 𝒱) (p : ι → ZMod 2)
    (k : ι → ι → ℕ) (c : ι → ι → ℂ) : Prop where
  mem_parity : ∀ i, a i ∈ V.parity (p i)
  map_eq_zero : ∀ i, ω (a i) = 0
  smul_eq : ∀ i j (m : ℕ), V.smul (a i) m (a j) = if m = k i j then c i j • V.vacuum else 0

namespace FreeFields

variable {ι : Type*} {ω : VacuumFunctional V} {a : ι → 𝒱} {p : ι → ZMod 2} {k : ι → ι → ℕ}
  {c : ι → ι → ℂ}

/-- **Wick's theorem for free fields**, in recursive form. -/
theorem sphereCorr_add_two (h : FreeFields ω a p k c) (i : Fin (n + 2) → ι) :
    sphereCorr ω (n + 2) (fun l => a (i l)) =
      ∑ j : Fin (n + 1), ((∏ l ∈ Finset.Iio j, koszul (p (i 0)) (p (i l.succ))) *
        c (i 0) (i j.succ)) • (zPole (n + 2) 0 j.succ (k (i 0) (i j.succ)) *
          renameRat ((Fin.succAboveEmb j).trans (Fin.succEmb (n + 1)))
            (sphereCorr ω n fun l => a (i (j.succAbove l).succ))) := by
  rw [sphereCorr_wick ω (fun l => h.mem_parity (i l)) (h.map_eq_zero _) fun j m => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsum_eq_single _ (k (i 0) (i j.succ)) fun m hm => by
      rw [h.smul_eq, ite_eq_right hm, map_zero, zero_smul], h.smul_eq, ite_eq_left rfl, map_smul,
      ω.apply_vacuum, smul_eq_mul, mul_one, smul_mul_assoc, smul_smul]
  · rw [h.smul_eq]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨0, (zero_smul ℂ _).symm⟩]

/-- Correlation functions of an odd number of free fields vanish. -/
theorem sphereCorr_of_odd (h : FreeFields ω a p k c) : ∀ {n : ℕ} (_ : Odd n) (i : Fin n → ι),
    sphereCorr ω n (fun l => a (i l)) = 0
  | 0, hn, _ => absurd hn (by decide)
  | 1, _, i => by rw [sphereCorr_one, h.map_eq_zero, zero_smul]
  | n + 2, hn, i => by
    rw [h.sphereCorr_add_two]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h.sphereCorr_of_odd (by simpa [Nat.odd_add] using hn), map_zero, mul_zero, smul_zero]

/-- The correlation functions of free fields are determined by their parities and operator
products. -/
theorem sphereCorr_congr {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℂ 𝒲] {W : SuperNearVOA 𝒲}
    {ω' : VacuumFunctional W} {b : ι → 𝒲} (h : FreeFields ω a p k c) (h' : FreeFields ω' b p k c) :
    ∀ {n : ℕ} (i : Fin n → ι), sphereCorr ω n (fun l => a (i l)) = sphereCorr ω' n fun l => b (i l)
  | 0, _ => by rw [sphereCorr_zero, sphereCorr_zero]
  | 1, i => by rw [sphereCorr_one, sphereCorr_one, h.map_eq_zero, h'.map_eq_zero]
  | n + 2, i => by
    rw [h.sphereCorr_add_two, h'.sphereCorr_add_two]
    exact Finset.sum_congr rfl fun j _ => by rw [h.sphereCorr_congr h']

/-- The two-point function of free fields. -/
theorem sphereCorr_two (h : FreeFields ω a p k c) (i j : ι) :
    sphereCorr ω 2 ![a i, a j] = c i j • zPole 2 0 1 (k i j) := by
  have hv : ![a i, a j] = fun l => a (![i, j] l) := by
    funext l; fin_cases l <;> rfl
  rw [hv, h.sphereCorr_add_two, Fin.sum_univ_one, sphereCorr_zero, map_one, mul_one]
  simp

/-- **The four-point function of free fields** is the sum over the three pairings, with the Koszul
signs of the reorderings. -/
theorem sphereCorr_four (h : FreeFields ω a p k c) (i₀ i₁ i₂ i₃ : ι) :
    sphereCorr ω 4 ![a i₀, a i₁, a i₂, a i₃] =
      (c i₀ i₁ * c i₂ i₃) • (zPole 4 0 1 (k i₀ i₁) * zPole 4 2 3 (k i₂ i₃)) +
      (koszul (p i₀) (p i₁) * (c i₀ i₂ * c i₁ i₃)) •
        (zPole 4 0 2 (k i₀ i₂) * zPole 4 1 3 (k i₁ i₃)) +
      (koszul (p i₀) (p i₁) * koszul (p i₀) (p i₂) * (c i₀ i₃ * c i₁ i₂)) •
        (zPole 4 0 3 (k i₀ i₃) * zPole 4 1 2 (k i₁ i₂)) := by
  have hv : ![a i₀, a i₁, a i₂, a i₃] = fun l => a (![i₀, i₁, i₂, i₃] l) := by
    funext l; fin_cases l <;> rfl
  have h₂ (j : Fin 3) : (fun l => a (![i₀, i₁, i₂, i₃] (j.succAbove l).succ)) =
      ![a (![i₀, i₁, i₂, i₃] (j.succAbove 0).succ),
        a (![i₀, i₁, i₂, i₃] (j.succAbove 1).succ)] := by
    funext l; fin_cases l <;> rfl
  have e₀ : Finset.Iio (0 : Fin 3) = ∅ := rfl
  have e₁ : Finset.Iio (1 : Fin 3) = {0} := rfl
  have e₂ : Finset.Iio (2 : Fin 3) = {0, 1} := rfl
  rw [hv, h.sphereCorr_add_two, Fin.sum_univ_three]
  simp only [h₂, h.sphereCorr_two, algHom_rat_smul, renameRat_zPole, mul_smul_comm, smul_smul, e₀,
    e₁, e₂, Finset.prod_empty, Finset.prod_singleton, Finset.prod_pair zero_ne_one, one_mul,
    mul_assoc]
  rfl

end FreeFields

end VOA.SphereCorrelators
