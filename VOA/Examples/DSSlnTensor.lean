/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnComplex
import VOA.Examples.TensorUnitModes

/-!
# The Drinfeld–Sokolov complex of matter with currents of `𝔰𝔩_N`

Let `V` be a super vertex algebra with even states `j_rs` whose products are those of the
currents of the traceless parts of the matrix units at level `ℓ`, and let `G` be a super
vertex algebra with a family of charged fermions indexed by the positive roots.  Then the
tensor product `V ⊗ G`, with the currents `j_rs ⊗ 𝟙` and the ghosts `𝟙 ⊗ ψ`, carries the data
of `Examples.DSSlnComplex` (`DSSln.Data.ofTensor`), hence the Drinfeld–Sokolov differential.

## Main declarations

* `DSSln.Data.ofTensor`, `ofTensor_J`, `ofTensor_gen` — **the data of the tensor product.**
-/

namespace VOA.DSSln

open Sl2SemiInfinite
open TensorVA (mode_left_tmul mode_right_tmul)
open scoped TensorProduct
open Module (End)

noncomputable section

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (G : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hG : TensorVA.ParityCompatible G)
  (hg : TensorVA.TensorGradingHyp V G)

variable (HV : TranslationCovariant V) {ι : Type*} [DecidableEq ι]
  (F : ComplexFermion.Family ι G) {N : ℕ} (e : Root N ≃ ι) (ℓ : ℂ)
  (j : Fin N → Fin N → A) (j_even : ∀ r s, j r s ∈ V.parity 0)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (V.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • V.vacuum else 0)

/-- **The data of the complex of the tensor product** of matter with currents of `𝔰𝔩_N` and
ghosts indexed by the positive roots. -/
def Data.ofTensor : Data (TensorVA.tensorSVA V G hV hG hg) N ℓ where
  gh :=
    { translation := translationCovariant_tensorSVA HV F.translation hV hG hg
      gen := fun γ a => V.vacuum ⊗ₜ[ℂ] F.gen (e γ) a
      odd := by
        intro γ a
        apply TensorVA.tmul_mem_tenParity V G V.vacuum_parity
        rw [sub_zero]
        exact F.odd _ a
      weight := by
        intro γ a
        have h := tmul_mem_tenGrading_add V G V.vacuum_mem (F.weight (e γ) a)
        rw [zero_add] at h
        exact h
      product := by
        intro γ γ' a b m hm
        rw [mode_right_tmul, F.product (e γ) (e γ') a b m hm]
        by_cases hc : γ = γ' ∧ a + 1 = b ∧ m = 0
        · have hc' : e γ = e γ' ∧ a + 1 = b ∧ m = 0 := ⟨congrArg e hc.1, hc.2⟩
          rw [ite_eq_left hc, ite_eq_left hc']
          rfl
        · have hc' : ¬ (e γ = e γ' ∧ a + 1 = b ∧ m = 0) := fun h' =>
            hc ⟨e.injective h'.1, h'.2⟩
          rw [ite_eq_right hc, ite_eq_right hc', TensorProduct.tmul_zero] }
  J := fun r s => j r s ⊗ₜ[ℂ] G.vacuum
  J_even := by
    intro r s
    apply TensorVA.tmul_mem_tenParity V G (j_even r s)
    rw [sub_zero]
    exact G.vacuum_parity
  J_J := by
    intro r s t u n
    rw [mode_left_tmul, j_j]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_left h0, TensorProduct.sub_tmul]
      congr 1
      · split_ifs
        · rfl
        · rw [TensorProduct.zero_tmul]
      · split_ifs
        · rfl
        · rw [TensorProduct.zero_tmul]
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : n = 1
      · rw [ite_eq_left h1, ite_eq_left h1]
        exact (TensorProduct.smul_tmul' _ _ _).symm
      · rw [ite_eq_right h1, ite_eq_right h1, TensorProduct.zero_tmul]
  J_gh := by
    intro r s γ a n
    rw [mode_left_tmul, (V.creation _).2 (n : ℤ) (Int.natCast_nonneg n), TensorProduct.zero_tmul]

@[simp] theorem Data.ofTensor_J (r s : Fin N) :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).J r s = j r s ⊗ₜ[ℂ] G.vacuum := rfl

@[simp] theorem Data.ofTensor_gen (γ : Root N) (a : Fin 2) :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).gh.gen γ a =
      V.vacuum ⊗ₜ[ℂ] F.gen (e γ) a := rfl

end

end VOA.DSSln
