/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnTensorInvariants

/-!
# The complex with a second factor is natural in the second factor

Let `L` and `L'` be super vertex algebras with currents of `𝔰𝔩_N`, as in
`Examples.DSSlnTensorRight`, and let `f : L → L'` be a linear map that intertwines the modes of the
currents.  For a complex `V` with free data, the map `1 ⊗ f` from the complex of `V ⊗ L` to that of
`V ⊗ L'` commutes with the differentials of the zero character (`Data.tensorRight_Q_map`) and with
the Miura maps on the closed vectors (`Data.cohMiura_map`).

## Main declarations

* `DSSln.Data.tensorRight_Q_map`, `lTensor_mem_hatTen`, `miuraTen_map`, **`Data.cohMiura_map`**.
* `DSSln.mode_lTensor_of_even` — a homomorphism of the second factor gives a homomorphism of the
  tensor products.
-/

namespace VOA.DSSln

open Sl2SemiInfinite KoszulSlots HeisenbergN
open scoped TensorProduct
open Module (End)

noncomputable section

variable {A B B' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup B'] [Module ℂ B']
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B) (L' : SuperVertexAlgebra B')
  (hV : TensorVA.ParityCompatible V) (hL : TensorVA.ParityCompatible L)
  (hL' : TensorVA.ParityCompatible L') (hg : TensorVA.TensorGradingHyp V L)
  (hg' : TensorVA.TensorGradingHyp V L') (f : B →ₗ[ℂ] B')

/-- **A homomorphism of an even second factor gives a homomorphism of the tensor products.** -/
theorem mode_lTensor_of_even (hev : ∀ y, y ∈ L.parity 0) (hev' : ∀ y, y ∈ L'.parity 0)
    (hf : ∀ (a : B) (m : ℤ) (y : B), f (mode (L.Y a) m y) = mode (L'.Y (f a)) m (f y))
    (a u : A ⊗[ℂ] B) (m : ℤ) :
    f.lTensor A (mode ((TensorVA.tensorSVA V L hV hL hg).Y a) m u) =
      mode ((TensorVA.tensorSVA V L' hV hL' hg').Y (f.lTensor A a)) m (f.lTensor A u) := by
  induction a with
  | add a a' ha ha' =>
    rw [map_add, mode_add, LinearMap.add_apply, map_add, ha, ha', map_add, map_add, mode_add,
      LinearMap.add_apply]
  | tmul a b =>
    induction u with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | tmul x y =>
      have e1 : f.lTensor A (∑ᶠ j : ℤ, mode (V.Y a) (-j - 1) x ⊗ₜ[ℂ] mode (L.Y b) (m + j) y) =
          ∑ᶠ j : ℤ, f.lTensor A (mode (V.Y a) (-j - 1) x ⊗ₜ[ℂ] mode (L.Y b) (m + j) y) :=
        (f.lTensor A).toAddMonoidHom.map_finsum (finite_support_mode_tmul_add V L a x b y m)
      rw [mode_tmul_of_even V L hV hL hg a (hev b), e1, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, mode_tmul_of_even V L' hV hL' hg' a (hev' _)]
      refine finsum_congr fun j => ?_
      rw [LinearMap.lTensor_tmul, hf]

variable {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ) (HL : TranslationCovariant L)
  (HL' : TranslationCovariant L') (ℓ' : ℂ)
  (b : Fin N → Fin N → B) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)
  (b' : Fin N → Fin N → B') (b'_even : ∀ r s, b' r s ∈ L'.parity 0)
  (b'_b' : ∀ (r s t u : Fin N) (n : ℕ), mode (L'.Y (b' r s)) n (b' t u) =
    if n = 0 then (if s = t then b' r u else 0) - (if u = r then b' t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L'.vacuum else 0)
  (hf : ∀ (r s : Fin N) (m : ℤ) (y : B), f (mode (L.Y (b r s)) m y) = mode (L'.Y (b' r s)) m (f y))

include hf in
/-- **The map `1 ⊗ f` commutes with the differentials of the zero character.** -/
theorem Data.tensorRight_Q_map (z : A ⊗[ℂ] B) :
    (D.tensorRight V L' hV hL' hg' HL' ℓ' b' b'_even b'_b').Q 0 (f.lTensor A z) =
      f.lTensor A ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z) := by
  induction z with
  | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, Data.tensorRight_Q, Data.tensorRight_Q, map_add,
      LinearMap.lTensor_tmul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfin : (Function.support fun m : ℤ =>
        mode (V.Y (D.c r s)) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y (b r s)) m y).Finite := by
      have h := finite_support_mode_tmul_add V L (D.c r s) x (b r s) y 0
      simpa only [zero_add] using h
    have e1 : f.lTensor A (∑ᶠ m : ℤ,
        mode (V.Y (D.c r s)) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y (b r s)) m y) =
        ∑ᶠ m : ℤ, f.lTensor A
          (mode (V.Y (D.c r s)) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y (b r s)) m y) :=
      (f.lTensor A).toAddMonoidHom.map_finsum hfin
    rw [e1]
    refine finsum_congr fun m => ?_
    rw [LinearMap.lTensor_tmul, hf]

theorem Data.lTensor_mem_hatTen {w : A ⊗[ℂ] B} (hw : w ∈ D.hatTen B) :
    f.lTensor A w ∈ D.hatTen B' := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, y, rfl⟩ := hw
    rw [LinearMap.lTensor_tmul]
    exact D.tmul_mem_hatTen hx _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem Data.miuraTen_map (hF : D.Free) (w : A ⊗[ℂ] B) :
    D.miuraTen B' hF (f.lTensor A w) = f.lTensor (FockN N) (D.miuraTen B hF w) := by
  induction w with
  | add w w' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, D.miuraTen_tmul, D.miuraTen_tmul, LinearMap.lTensor_tmul]

include hf in
/-- **The Miura map on the closed vectors is natural in the second factor.** -/
theorem Data.cohMiura_map (hF : D.Free) {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0) :
    Data.cohMiura V L' hV hL' hg' D HL' ℓ' b' b'_even b'_b' hF (f.lTensor A z) =
      f.lTensor (FockN N) (Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z) := by
  obtain ⟨w, hw, _, y, hy⟩ := Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz
  have hQ := fun z => Data.tensorRight_Q_map V L L' hV hL hL' hg hg' f D HL HL' ℓ' b b_even b_b b'
    b'_even b'_b' hf z
  rw [Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz hw ⟨y, hy⟩, ← Data.miuraTen_map]
  exact Data.cohMiura_eq V L' hV hL' hg' D HL' ℓ' b' b'_even b'_b' hF
    (by rw [hQ, hz, map_zero]) (Data.lTensor_mem_hatTen V f D hw)
    ⟨f.lTensor A y, by rw [hQ, ← hy, map_sub]⟩

end

end VOA.DSSln
