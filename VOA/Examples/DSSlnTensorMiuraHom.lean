/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiuraHom
import VOA.Examples.DSSlnTensorInvariants

/-!
# The Miura map of the complex with a second factor preserves the products

Let the complex of `𝔰𝔩_N` on `V` be freely generated, `ℓ + N ≠ 0`, and let `L` be an even vertex
algebra with currents of `𝔰𝔩_N`, as in `Examples.DSSlnTensorMiura`.  The Miura map on the closed
vectors of the complex of `V ⊗ L`, with values in the bosons at level `ℓ + N` tensored with `L`,
preserves the products (`Data.cohMiura_mode`):

* the differential is an odd derivation, so the products of closed vectors are closed, and the
  products of a closed vector with an exact one are exact (`Data.mode_closed`,
  `mode_exact_closed`, `mode_closed_exact`);
* the span of the hatted monomials with coefficients in `L` is closed under the products, and
  the Miura map of the first factor tensored with the identity preserves them there
  (`Data.mode_mem_hatTen`, `miuraTen_mode`), by `Examples.DSSlnMiuraHom` and the formula for the
  products of pure tensors.

## Main declarations

* `DSSln.Data.mode_closed`, `mode_exact_closed`, `mode_closed_exact`.
* `DSSln.Data.mode_mem_hatTen`, `miuraTen_mode`.
* `DSSln.Data.cohMiura_mode` — **the Miura map on the closed vectors preserves the products.**
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots HeisenbergN
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  Products of closed and exact vectors -/

section Exact

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  (D : Data W N ℓ) (χ : ℂ)

/-- The parity components of a closed vector are closed. -/
theorem Data.closed_parity {w₀ w₁ : M} (h₀ : w₀ ∈ W.parity 0) (h₁ : w₁ ∈ W.parity 1)
    (h : D.Q χ (w₀ + w₁) = 0) : D.Q χ w₀ = 0 ∧ D.Q χ w₁ = 0 := by
  have e0 : D.Q χ w₀ ∈ W.parity 1 := by
    have h' := D.Q_parity χ h₀
    rwa [add_zero] at h'
  have e1 : D.Q χ w₁ ∈ W.parity 0 := by
    have h' := D.Q_parity χ h₁
    rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h'
  rw [map_add] at h
  have e : D.Q χ w₀ = -D.Q χ w₁ := eq_neg_of_add_eq_zero_left h
  have hz : D.Q χ w₀ = 0 :=
    Submodule.disjoint_def.mp (BRST.parGrading W).isCompl01.disjoint _
      (e ▸ Submodule.neg_mem _ e1) e0
  rw [hz, zero_add] at h
  exact ⟨hz, h⟩

/-- **The products of closed vectors are closed.** -/
theorem Data.mode_closed {z₁ z₂ : M} (h₁ : D.Q χ z₁ = 0) (h₂ : D.Q χ z₂ = 0) (n : ℤ) :
    D.Q χ (mode (W.Y z₁) n z₂) = 0 := by
  obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := (BRST.parGrading W).exists_parity_decomp z₁
  obtain ⟨e₀, e₁⟩ := D.closed_parity χ ha₀ ha₁ h₁
  rw [map_add, mode_add, LinearMap.add_apply, map_add, D.Q_mode_even χ ha₀,
    D.Q_mode_odd χ ha₁, e₀, e₁, h₂, map_zero, mode_zero, LinearMap.zero_apply, map_zero,
    map_zero, add_zero, sub_zero, add_zero]

/-- **The products of an exact vector with a closed vector are exact.** -/
theorem Data.mode_exact_closed (y : M) {z : M} (hz : D.Q χ z = 0) (n : ℤ) :
    ∃ t, mode (W.Y (D.Q χ y)) n z = D.Q χ t := by
  obtain ⟨y₀, h₀, y₁, h₁, rfl⟩ := (BRST.parGrading W).exists_parity_decomp y
  refine ⟨mode (W.Y y₀) n z + mode (W.Y y₁) n z, ?_⟩
  have e0 := D.Q_mode_even χ h₀ z n
  have e1 := D.Q_mode_odd χ h₁ z n
  rw [hz, map_zero, add_zero] at e0
  rw [hz, map_zero, sub_zero] at e1
  simp only [map_add, mode_add, LinearMap.add_apply, e0, e1]

/-- **The products of a closed vector with an exact vector are exact.** -/
theorem Data.mode_closed_exact {w : M} (hw : D.Q χ w = 0) (y : M) (n : ℤ) :
    ∃ t, mode (W.Y w) n (D.Q χ y) = D.Q χ t := by
  obtain ⟨w₀, h₀, w₁, h₁, rfl⟩ := (BRST.parGrading W).exists_parity_decomp w
  obtain ⟨e₀, e₁⟩ := D.closed_parity χ h₀ h₁ hw
  refine ⟨mode (W.Y w₀) n y - mode (W.Y w₁) n y, ?_⟩
  rw [map_sub, D.Q_mode_even χ h₀, D.Q_mode_odd χ h₁, e₀, e₁, map_zero, mode_zero,
    LinearMap.zero_apply, zero_add, zero_sub, sub_neg_eq_add, map_add, mode_add,
    LinearMap.add_apply]

end Exact

/-! ## §2  The span of the hatted monomials with coefficients -/

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hL : TensorVA.ParityCompatible L)
  (hg : TensorVA.TensorGradingHyp V L)
  {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ) (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → B) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)
  (hF : D.Free) (hLev : ∀ y : B, y ∈ L.parity 0) (hα : ℓ + N - 1 + 1 ≠ 0)
  (hFV : TensorVA.ParityCompatible (FV (ℓ + N - 1) hα N))
  (hgF : TensorVA.TensorGradingHyp (FV (ℓ + N - 1) hα N) L)

include hF hLev in
/-- **The span of the hatted monomials with coefficients is closed under the products.** -/
theorem Data.mode_mem_hatTen {w₁ w₂ : A ⊗[ℂ] B} (h₁ : w₁ ∈ D.hatTen B)
    (h₂ : w₂ ∈ D.hatTen B) (n : ℤ) :
    mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n w₂ ∈ D.hatTen B := by
  have key : ∀ w₁ ∈ D.hatTen B, ∀ w₂ ∈ D.hatTen B,
      mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n w₂ ∈ D.hatTen B := by
    intro w₁ h₁
    induction h₁ using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, rfl⟩ := hw
      intro w₂ h₂
      induction h₂ using Submodule.span_induction with
      | mem w' hw' =>
        obtain ⟨x', hx', y', rfl⟩ := hw'
        rw [mode_tmul_of_even V L hV hL hg x (hLev y)]
        exact finsum_mem_submodule _ _ fun m =>
          D.tmul_mem_hatTen (D.mode_mem_hatSpan hF hx hx' _) _
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add p q _ _ hp hq =>
        rw [map_add]
        exact Submodule.add_mem _ hp hq
      | smul c p _ hp =>
        rw [map_smul]
        exact Submodule.smul_mem _ c hp
    | zero =>
      intro w₂ _
      rw [map_zero, mode_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | add p q _ _ hp hq =>
      intro w₂ h₂
      rw [map_add, mode_add, LinearMap.add_apply]
      exact Submodule.add_mem _ (hp w₂ h₂) (hq w₂ h₂)
    | smul c p _ hp =>
      intro w₂ h₂
      rw [map_smul, mode_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ c (hp w₂ h₂)
  exact key w₁ h₁ w₂ h₂

include hLev in
/-- **The Miura map of the first factor preserves the products of the span of the hatted
monomials with coefficients.** -/
theorem Data.miuraTen_mode {w₁ w₂ : A ⊗[ℂ] B} (h₁ : w₁ ∈ D.hatTen B) (h₂ : w₂ ∈ D.hatTen B)
    (n : ℤ) :
    D.miuraTen B hF (mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n w₂) =
      mode ((TensorVA.tensorSVA (FV (ℓ + N - 1) hα N) L hFV hL hgF).Y (D.miuraTen B hF w₁)) n
        (D.miuraTen B hF w₂) := by
  have key : ∀ w₁ ∈ D.hatTen B, ∀ w₂ ∈ D.hatTen B,
      D.miuraTen B hF (mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n w₂) =
        mode ((TensorVA.tensorSVA (FV (ℓ + N - 1) hα N) L hFV hL hgF).Y (D.miuraTen B hF w₁)) n
          (D.miuraTen B hF w₂) := by
    intro w₁ h₁
    induction h₁ using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, rfl⟩ := hw
      intro w₂ h₂
      induction h₂ using Submodule.span_induction with
      | mem w' hw' =>
        obtain ⟨x', hx', y', rfl⟩ := hw'
        have e1 : D.miuraTen B hF
            (∑ᶠ m : ℤ, mode (V.Y x) (-m - 1) x' ⊗ₜ[ℂ] mode (L.Y y) (n + m) y') =
            ∑ᶠ m : ℤ, D.miuraTen B hF
              (mode (V.Y x) (-m - 1) x' ⊗ₜ[ℂ] mode (L.Y y) (n + m) y') :=
          (D.miuraTen B hF).toAddMonoidHom.map_finsum
            (finite_support_mode_tmul_add V L x x' y y' n)
        rw [mode_tmul_of_even V L hV hL hg x (hLev y), e1, D.miuraTen_tmul, D.miuraTen_tmul,
          mode_tmul_of_even (FV (ℓ + N - 1) hα N) L hFV hL hgF _ (hLev y)]
        refine finsum_congr fun m => ?_
        rw [D.miuraTen_tmul, D.miura_mode hF hα hx hx']
      | zero => simp only [map_zero]
      | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
      | smul c p _ hp => rw [map_smul, map_smul, hp, map_smul, map_smul]
    | zero =>
      intro w₂ _
      simp only [map_zero, mode_zero, LinearMap.zero_apply]
    | add p q _ _ hp hq =>
      intro w₂ h₂
      rw [map_add, mode_add, LinearMap.add_apply, map_add, hp w₂ h₂, hq w₂ h₂, map_add,
        map_add, mode_add, LinearMap.add_apply]
    | smul c p _ hp =>
      intro w₂ h₂
      rw [map_smul, mode_smul, LinearMap.smul_apply, map_smul, hp w₂ h₂, map_smul, map_smul,
        mode_smul, LinearMap.smul_apply]
  exact key w₁ h₁ w₂ h₂

/-! ## §3  The Miura map on the closed vectors -/

include hLev in
/-- **The Miura map on the closed vectors of the complex of the tensor product preserves the
products.** -/
theorem Data.cohMiura_mode {z₁ z₂ : A ⊗[ℂ] B}
    (hz₁ : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z₁ = 0)
    (hz₂ : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z₂ = 0) (n : ℤ) :
    Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF
        (mode ((TensorVA.tensorSVA V L hV hL hg).Y z₁) n z₂) =
      mode ((TensorVA.tensorSVA (FV (ℓ + N - 1) hα N) L hFV hL hgF).Y
          (Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z₁)) n
        (Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z₂) := by
  obtain ⟨w₁, hw₁, hq₁, y₁, e₁⟩ :=
    Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz₁
  obtain ⟨w₂, hw₂, hq₂, y₂, e₂⟩ :=
    Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz₂
  obtain ⟨t₁, ht₁⟩ :=
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).mode_exact_closed 0 y₁ hz₂ n
  obtain ⟨t₂, ht₂⟩ :=
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).mode_closed_exact 0 hq₁ y₂ n
  have a1 : mode ((TensorVA.tensorSVA V L hV hL hg).Y z₁) n z₂ =
      mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n z₂ +
        mode ((TensorVA.tensorSVA V L hV hL hg).Y
          ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y₁)) n z₂ := by
    rw [← LinearMap.add_apply, ← mode_add, ← map_add, ← e₁, add_sub_cancel]
  have a2 : mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n z₂ =
      mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n w₂ +
        mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n
          ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y₂) := by
    rw [← map_add, ← e₂, add_sub_cancel]
  have hprod : mode ((TensorVA.tensorSVA V L hV hL hg).Y z₁) n z₂ -
      mode ((TensorVA.tensorSVA V L hV hL hg).Y w₁) n w₂ =
      (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 (t₂ + t₁) := by
    rw [a1, a2, ht₁, ht₂, map_add]
    abel
  rw [Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).mode_closed 0 hz₁ hz₂ n)
      (Data.mode_mem_hatTen V L hV hL hg D hF hLev hw₁ hw₂ n) ⟨t₂ + t₁, hprod⟩,
    Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz₁ hw₁ ⟨y₁, e₁⟩,
    Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz₂ hw₂ ⟨y₂, e₂⟩]
  exact Data.miuraTen_mode V L hV hL hg D hF hLev hα hFV hgF hw₁ hw₂ n

end

end VOA.DSSln
