/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnTensor

/-!
# The complex of `𝔰𝔩_N` with a second factor carrying currents

Let `V` be a super vertex algebra with the data of the complex of `Examples.DSSlnComplex` at a
level `ℓ`, and let `L` be a super vertex algebra with even states `b_rs` whose products are
those of the currents of the traceless parts of the matrix units at a level `ℓ'`.  Then the
tensor product `V ⊗ L` carries the data of the complex at the level `ℓ + ℓ'`, with the same
ghosts and with the diagonal currents `J_rs ⊗ 𝟙 + 𝟙 ⊗ b_rs` (`DSSln.Data.tensorRight`).

Its differential, on pure tensors, is that of `V` on the first factor plus the zero modes of
the fields `c^rs ⊗ b_rs` (`Data.tensorRight_Q`):

  `Q (x ⊗ y) = Q x ⊗ y + ∑_{r,s} ∑_m c^rs₍₋ₘ₋₁₎ x ⊗ (b_rs)₍ₘ₎ y`.

With `V` the complex of `V^k(𝔰𝔩_N)` and `L = L₁(𝔰𝔩_N)`, and the zero character, this is the
complex of the semi-infinite cohomology of the strictly upper triangular currents of the diagonal
action, in which the invariants of the diagonal action are closed.

## Main declarations

* `DSSln.mode_right_tmul_of_even`, `mode_tmul_of_even` — the modes of `𝟙 ⊗ b` and of `a ⊗ b`,
  for an even `b`, on pure tensors.
* `DSSln.Data.tensorRight`, `tensorRight_J`, `tensorRight_b`, `tensorRight_c` — **the data.**
* `DSSln.Data.tensorRight_q`, `tensorRight_Q` — **the BRST current and the differential.**
-/

namespace VOA.DSSln

open Sl2SemiInfinite
open TensorVA (mode_left_tmul mode_right_tmul)
open scoped TensorProduct
open Module (End)

noncomputable section

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hL : TensorVA.ParityCompatible L)
  (hg : TensorVA.TensorGradingHyp V L)

/-! ## §1  Modes on pure tensors -/

/-- The modes of an even state of the second factor on a pure tensor with a homogeneous first
factor. -/
theorem mode_right_tmul_of_even {b : B} (hb : b ∈ L.parity 0) {q : ZMod 2} {x : A}
    (hx : x ∈ V.parity q) (y : B) (m : ℤ) :
    mode ((TensorVA.tensorSVA V L hV hL hg).Y (V.vacuum ⊗ₜ[ℂ] b)) m (x ⊗ₜ[ℂ] y) =
      x ⊗ₜ[ℂ] mode (L.Y b) m y := by
  rw [mode_apply, mode_apply]
  have h := tenY_right_unit_parity V L hb hx y (-m - 1)
  rw [koszul_zero_left, one_smul] at h
  exact h

/-- **The modes of `a ⊗ b`, for an even `b`, on a pure tensor.** -/
theorem mode_tmul_of_even (a : A) {b : B} (hb : b ∈ L.parity 0) (n : ℤ) (x : A) (y : B) :
    mode ((TensorVA.tensorSVA V L hV hL hg).Y (a ⊗ₜ[ℂ] b)) n (x ⊗ₜ[ℂ] y) =
      ∑ᶠ m : ℤ, mode (V.Y a) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y b) (n + m) y := by
  rw [mode_apply]
  have h := TensorVA.tenY_tmul_parity V L a hb (-n - 1) (x ⊗ₜ[ℂ] y)
  rw [TensorVA.kappaTen_zero, LinearMap.id_apply, TensorVA.rawCoeff_tmul] at h
  refine h.trans (finsum_congr fun m => ?_)
  rw [mode_apply, mode_apply, show -(-m - 1) - 1 = m by ring,
    show -(n + m) - 1 = -n - 1 - m by ring]

/-! ## §2  The data -/

variable {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ) (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → B) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)

/-- **The data of the complex of a tensor product** of a complex with a second factor carrying
currents of `𝔰𝔩_N`: the same ghosts, and the diagonal currents. -/
def Data.tensorRight : Data (TensorVA.tensorSVA V L hV hL hg) N (ℓ + ℓ') where
  gh :=
    { translation := translationCovariant_tensorSVA D.H HL hV hL hg
      gen := fun γ a => D.gh.gen γ a ⊗ₜ[ℂ] L.vacuum
      odd := by
        intro γ a
        apply TensorVA.tmul_mem_tenParity V L (D.gh.odd γ a)
        rw [sub_self]
        exact L.vacuum_parity
      weight := by
        intro γ a
        have h := tmul_mem_tenGrading_add V L (D.gh.weight γ a) L.vacuum_mem
        rw [add_zero] at h
        exact h
      product := by
        intro γ γ' a c m hm
        rw [mode_left_tmul, D.gh.product γ γ' a c m hm]
        by_cases hc : γ = γ' ∧ a + 1 = c ∧ m = 0
        · rw [ite_eq_left hc, ite_eq_left hc]
          rfl
        · rw [ite_eq_right hc, ite_eq_right hc, TensorProduct.zero_tmul] }
  J := fun r s => D.J r s ⊗ₜ[ℂ] L.vacuum + V.vacuum ⊗ₜ[ℂ] b r s
  J_even := by
    intro r s
    refine Submodule.add_mem _ ?_ ?_
    · apply TensorVA.tmul_mem_tenParity V L (D.J_even r s)
      rw [sub_zero]
      exact L.vacuum_parity
    · apply TensorVA.tmul_mem_tenParity V L V.vacuum_parity
      rw [sub_zero]
      exact b_even r s
  J_J := by
    intro r s t u n
    have e1 := mode_left_tmul V L hV hL hg (D.J r s) (D.J t u) L.vacuum n
    have e2 := mode_left_tmul V L hV hL hg (D.J r s) V.vacuum (b t u) n
    have e3 := mode_right_tmul_of_even V L hV hL hg (b_even r s) (D.J_even t u) L.vacuum n
    have e4 := mode_right_tmul V L hV hL hg (b r s) (b t u) n
    rw [(V.creation _).2 n (Int.natCast_nonneg n), TensorProduct.zero_tmul] at e2
    rw [(L.creation _).2 n (Int.natCast_nonneg n), TensorProduct.tmul_zero] at e3
    rw [D.J_J] at e1
    rw [b_b] at e4
    simp only [map_add, mode_add, LinearMap.add_apply]
    rw [e1, e2, e3, e4]
    simp only [add_zero, zero_add]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub]
      by_cases hst : s = t <;> by_cases hur : u = r
      all_goals
        simp only [hst, hur, ite_true, ite_false, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, sub_zero, zero_sub, add_zero, sub_self, neg_add]
      all_goals abel
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : n = 1
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, add_mul, add_smul,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        rfl
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, add_zero]
  J_gh := by
    intro r s γ a n
    change mode ((TensorVA.tensorSVA V L hV hL hg).Y
      (D.J r s ⊗ₜ[ℂ] L.vacuum + V.vacuum ⊗ₜ[ℂ] b r s)) n (D.gh.gen γ a ⊗ₜ[ℂ] L.vacuum) = 0
    rw [map_add, mode_add, LinearMap.add_apply, mode_left_tmul, D.J_gh, TensorProduct.zero_tmul,
      zero_add, mode_right_tmul_of_even V L hV hL hg (b_even r s) (D.gh.odd γ a),
      (L.creation _).2 n (Int.natCast_nonneg n), TensorProduct.tmul_zero]

@[simp] theorem Data.tensorRight_J (r s : Fin N) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).J r s =
      D.J r s ⊗ₜ[ℂ] L.vacuum + V.vacuum ⊗ₜ[ℂ] b r s := rfl

@[simp] theorem Data.tensorRight_gen (γ : Root N) (a : Fin 2) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).gh.gen γ a =
      D.gh.gen γ a ⊗ₜ[ℂ] L.vacuum := rfl

theorem Data.tensorRight_b (r s : Fin N) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).b r s = D.b r s ⊗ₜ[ℂ] L.vacuum := by
  by_cases h : r < s
  · rw [Data.b_of_lt _ h, Data.b_of_lt _ h]
    rfl
  · rw [Data.b_of_not_lt _ h, Data.b_of_not_lt _ h, TensorProduct.zero_tmul]

theorem Data.tensorRight_c (r s : Fin N) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).c r s = D.c r s ⊗ₜ[ℂ] L.vacuum := by
  by_cases h : r < s
  · rw [Data.c_of_lt _ h, Data.c_of_lt _ h]
    rfl
  · rw [Data.c_of_not_lt _ h, Data.c_of_not_lt _ h, TensorProduct.zero_tmul]

/-! ## §3  The BRST current and the differential -/

theorem Data.tensorRight_Jchi (χ : ℂ) (r s : Fin N) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jchi χ r s =
      D.Jchi χ r s ⊗ₜ[ℂ] L.vacuum + V.vacuum ⊗ₜ[ℂ] b r s := by
  rw [Data.Jchi, Data.Jchi, Data.tensorRight_J, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul']
  change _ + _ + chi χ r s • (V.vacuum ⊗ₜ[ℂ] L.vacuum) = _
  abel

theorem Data.tensorRight_cub :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).cub = D.cub ⊗ₜ[ℂ] L.vacuum := by
  simp only [Data.cub, Data.C, Data.tensorRight_c, Data.tensorRight_b, mode_left_tmul,
    TensorProduct.sum_tmul]

/-- **The BRST current of the tensor product.** -/
theorem Data.tensorRight_q (χ : ℂ) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).q χ =
      D.q χ ⊗ₜ[ℂ] L.vacuum + ∑ r, ∑ s, D.c r s ⊗ₜ[ℂ] b r s := by
  have key : ∀ r s : Fin N,
      mode ((TensorVA.tensorSVA V L hV hL hg).Y
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jchi χ r s)) (-1)
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).c r s) =
      mode (V.Y (D.Jchi χ r s)) (-1) (D.c r s) ⊗ₜ[ℂ] L.vacuum + D.c r s ⊗ₜ[ℂ] b r s := by
    intro r s
    rw [Data.tensorRight_Jchi, Data.tensorRight_c, map_add, mode_add, LinearMap.add_apply,
      mode_left_tmul, mode_right_tmul_of_even V L hV hL hg (b_even r s) (D.c_odd r s),
      (L.creation _).1]
  rw [Data.q, Data.q, Data.tensorRight_cub, TensorProduct.sub_tmul, TensorProduct.sum_tmul]
  simp only [key, Finset.sum_add_distrib, TensorProduct.sum_tmul]
  abel

/-- **The differential of the tensor product on a pure tensor.** -/
theorem Data.tensorRight_Q (χ : ℂ) (x : A) (y : B) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q χ (x ⊗ₜ[ℂ] y) =
      D.Q χ x ⊗ₜ[ℂ] y + ∑ r, ∑ s, ∑ᶠ m : ℤ,
        mode (V.Y (D.c r s)) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y (b r s)) m y := by
  have h1 : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q χ (x ⊗ₜ[ℂ] y) =
      mode ((TensorVA.tensorSVA V L hV hL hg).Y
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).q χ)) 0 (x ⊗ₜ[ℂ] y) := rfl
  rw [h1, Data.tensorRight_q, map_add, mode_add, LinearMap.add_apply, mode_left_tmul,
    NPCalc.mode_Y_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [NPCalc.mode_Y_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mode_tmul_of_even V L hV hL hg (D.c r s) (b_even r s)]
  refine finsum_congr fun m => ?_
  rw [zero_add]

end

end VOA.DSSln
