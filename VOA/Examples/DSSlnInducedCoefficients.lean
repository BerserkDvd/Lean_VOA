/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedTensor
import VOA.Examples.DSSlnTensorMiuraHom

/-!
# The complex of an induced module with a second factor

Let `M` be the complex of an induced module with bottom `E` over the complex `M₀` of a vertex
algebra with currents of `𝔰𝔩_N` (`Examples.DSSlnInduced`), and let `L` be an even vertex
algebra with currents of `𝔰𝔩_N`.  Then `M ⊗ L` is the complex of the diagonal currents
(`Examples.DSSlnTensorRight`), and it is again the complex of an induced module with bottom `E`,
over `M₀ ⊗ L` (`Data.Induced.tensorRight`).

This file treats the differential `Q₀` of the zero character on `M ⊗ L`.  The representatives of the
closed vectors are taken in the span `I.hatTen B` of the vectors `x ⊗ y`, with `x` in the span of
the hatted monomials on the bottom.

**Theorem.**  Every closed vector of ghost number zero is a closed vector of ghost number zero of
this span plus an exact vector (`Data.Induced.exists_repTen`), and an exact vector of ghost number
zero in the span vanishes (`Data.Induced.exactTen`).

So the cohomology in ghost number zero is the space of the closed vectors of ghost number zero in
`I.hatTen B`.  The proof is the first elimination of the Koszul letters
(`Core.KoszulSlots`), for an induced module at the zero character.

## Main declarations

* `Data.Induced.hypZ`, `totalZ`, `exists_repZ`, `exactZ` — the first elimination at the zero
  character.
* `Data.Induced.mode_closed_exactZ`, `mode_exact_closedZ`, `mode_repZ` — the products with the
  closed states of the algebra.
* **`Data.Induced.tensorRight`** — the complex with a second factor.
* `Data.Induced.hatTen`, `Q_mem_hatTen`, `inert_hatTen`, `tensorRight_hyps`.
* **`Data.Induced.exists_repTen`**, **`exactTen`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN
open TensorVA (mode_left_tmul)
open scoped TensorProduct
open Module (End)

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-! ## §1  The first elimination at the zero character -/

section Elimination

variable (I : D₀.Induced D E)

theorem R_slotUχ_zero (f : E) (l : Slot N) (v : M₀) :
    I.R f (D₀.slotUχ 0 l v) = D.slotUχ 0 l (I.R f v) := by
  have h := I.R_slotUt (fun _ => 0) f l v
  rw [slotUt, slotUt, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, End.one_apply, End.one_apply] at h
  exact add_right_cancel h

theorem R_pairOpZ (f : E) (l : Slot N) (t : ℕ × Fin 2) (v : M₀) :
    I.R f (pairOp (D₀.slotUχ 0) (slotB W₀ D₀.gen₁) l t v) =
      pairOp (D.slotUχ 0) (slotB W D.gen₁) l t (I.R f v) := by
  rw [pairOp, pairOp, End.mul_apply, End.mul_apply, I.R_pow f (I.R_slotUχ_zero f l),
    I.R_pow f (I.R_slotB f l)]

variable {J S : Type*} (b : Module.Basis J ℂ E) (s : S → M₀)

theorem vecZ (κ : Slot N →₀ ℕ × Fin 2) (p : J × S) :
    vec (pairOp (D.slotUχ 0) (slotB W D.gen₁)) (fun p : J × S => I.R (b p.1) (s p.2)) (κ, p) =
      I.R (b p.1) (vec (pairOp (D₀.slotUχ 0) (slotB W₀ D₀.gen₁)) s (κ, p.2)) := by
  rw [vec, vec, I.R_sprod (b p.1) (I.R_pairOpZ (b p.1))]

/-- **The Koszul structure of the first elimination** for an induced module, from that of the
algebra, at the zero character. -/
theorem hypZ (H : Hyp Rule.oddToEven (D₀.Q 0) (pairOp (D₀.slotUχ 0) (slotB W₀ D₀.gen₁)) s)
    (hQ : ∀ p : J × S, D.Q 0 (I.R (b p.1) (s p.2)) ∈
      inert (fun p : J × S => I.R (b p.1) (s p.2))) :
    Hyp Rule.oddToEven (D.Q 0) (pairOp (D.slotUχ 0) (slotB W D.gen₁))
      (fun p : J × S => I.R (b p.1) (s p.2)) where
  QQ := D.Q_sq 0
  G0 := pairOp_zero _ _
  QG l t y _ := pairOp_QG (D.Q 0) (D.slotUχ_comm 0) (D.slotB_commχ 0) l t y
  QS := hQ
  li := by
    have h1 := I.R_li b H.li
    have h2 : Function.Injective fun q : (Slot N →₀ ℕ × Fin 2) × (J × S) =>
        ((q.2.1, (q.1, q.2.2)) : J × ((Slot N →₀ ℕ × Fin 2) × S)) := fun q q' h => by
      obtain ⟨κ, j, i⟩ := q
      obtain ⟨κ', j', i'⟩ := q'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    have h3 : vec (pairOp (D.slotUχ 0) (slotB W D.gen₁))
        (fun p : J × S => I.R (b p.1) (s p.2)) =
        (fun p : J × ((Slot N →₀ ℕ × Fin 2) × S) => I.R (b p.1)
          (vec (pairOp (D₀.slotUχ 0) (slotB W₀ D₀.gen₁)) s p.2)) ∘
          fun q : (Slot N →₀ ℕ × Fin 2) × (J × S) => (q.2.1, (q.1, q.2.2)) :=
      funext fun q => I.vecZ b s q.1 q.2
    rw [h3]
    exact h1.comp _ h2

/-- The Koszul vectors span the complex. -/
theorem totalZ [Finite J]
    (htop : total (pairOp (D₀.slotUχ 0) (slotB W₀ D₀.gen₁)) s = ⊤) :
    total (pairOp (D.slotUχ 0) (slotB W D.gen₁)) (fun p : J × S => I.R (b p.1) (s p.2)) =
      I.space := by
  cases nonempty_fintype J
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨⟨κ, p⟩, rfl⟩
    rw [I.vecZ]
    exact I.R_mem_space _ _
  · rintro _ ⟨t, rfl⟩
    induction t with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul f v =>
      rw [TensorProduct.lift.tmul, I.R_eq_sum b]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      change v ∈ (total (pairOp (D.slotUχ 0) (slotB W D.gen₁))
        (fun p : J × S => I.R (b p.1) (s p.2))).comap (I.R (b j))
      have hv : v ∈ total (pairOp (D₀.slotUχ 0) (slotB W₀ D₀.gen₁)) s := htop ▸ Submodule.mem_top
      refine Submodule.span_le.mpr ?_ hv
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(i.1, (j, i.2)), I.vecZ b s i.1 (j, i.2)⟩

section Rep

variable [Finite J] (hgh : ⨆ g : ℤ, End.eigenspace D₀.Gh (g : ℂ) = ⊤)
  (H : Hyp Rule.oddToEven (D₀.Q 0) (pairOp (D₀.slotUχ 0) (slotB W₀ D₀.gen₁)) s)
  (htop : total (pairOp (D₀.slotUχ 0) (slotB W₀ D₀.gen₁)) s = ⊤)
  (hQ : ∀ p : J × S, D.Q 0 (I.R (b p.1) (s p.2)) ∈
    inert (fun p : J × S => I.R (b p.1) (s p.2)))
  (hS : inert (fun p : J × S => I.R (b p.1) (s p.2)) ≤
    ⨆ g : ℕ, inert (fun p : J × S => I.R (b p.1) (s p.2)) ⊓ End.eigenspace D.Gh (g : ℂ))

theorem _root_.VOA.DSSln.Data.shift_Gh_Q_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    {W : SuperVertexAlgebra M} (D : Data W N ℓ) : Shift D.Gh (D.Q 0) 1 :=
  D.shift_Gh (D.q_odd 0) D.Gh_q_zero 0

include H htop hQ in
theorem Q_mem_spaceZ {y : M} (hy : y ∈ I.space) : D.Q 0 y ∈ I.space := by
  rw [← I.totalZ b s htop] at hy ⊢
  exact Q_mem_total (I.hypZ b s H hQ) hy

include hgh H htop hQ hS in
/-- **Every closed vector of ghost number zero** is a closed vector of ghost number zero without
Koszul letters, plus an exact vector. -/
theorem exists_repZ {z : M} (hz : z ∈ I.space) (hQz : D.Q 0 z = 0) (hGz : D.Gh z = 0) :
    ∃ w ∈ inert (fun p : J × S => I.R (b p.1) (s p.2)), D.Q 0 w = 0 ∧ D.Gh w = 0 ∧
      ∃ y ∈ I.space, z - w = D.Q 0 y := by
  obtain ⟨w, hw, -, y, hy, h⟩ := closed_decomp (I.hypZ b s H hQ)
    (z := z) (by rw [I.totalZ b s htop]; exact hz) hQz
  rw [I.totalZ b s htop] at hy
  have hle : inert (fun p : J × S => I.R (b p.1) (s p.2)) ≤ I.space := by
    rw [← I.totalZ b s htop]
    exact inert_le_total
  exact exists_closed_rep (fun y => LinearMap.congr_fun (D.Q_sq 0) y) D.shift_Gh_Q_zero
    (fun _ h => I.Gh_mem_space h) (fun _ h => I.Q_mem_spaceZ b s H htop hQ h) (I.space_ghost hgh)
    hle hS hz hQz hGz hw hy h

include H htop hQ hS in
/-- **An exact vector of ghost number zero without Koszul letters vanishes.** -/
theorem exactZ {w y : M} (hw : w ∈ inert (fun p : J × S => I.R (b p.1) (s p.2)))
    (hg : D.Gh w = 0) (hy : y ∈ I.space) (h : w = D.Q 0 y) : w = 0 := by
  obtain ⟨t, ht, e⟩ := exact_inert (I.hypZ b s H hQ) hw (by rw [I.totalZ b s htop]; exact hy) h
  exact eq_zero_of_exact_rep D.shift_Gh_Q_zero hS hg ht e

end Rep

section Products

variable (hst : ∀ (a : M₀) (n : ℤ), ∀ y ∈ I.space, mode (W.Y (I.ι a)) n y ∈ I.space)

include hst

/-- The products of a closed state of the algebra with an exact vector are exact. -/
theorem mode_closed_exactZ {a : M₀} (ha : D₀.Q 0 a = 0) {y : M} (hy : y ∈ I.space) (n : ℤ) :
    ∃ t ∈ I.space, mode (W.Y (I.ι a)) n (D.Q 0 y) = D.Q 0 t := by
  obtain ⟨a₀, h₀, a₁, h₁, rfl⟩ := (BRST.parGrading W₀).exists_parity_decomp a
  obtain ⟨e₀, e₁⟩ := D₀.closed_parity 0 h₀ h₁ ha
  refine ⟨mode (W.Y (I.ι a₀)) n y - mode (W.Y (I.ι a₁)) n y,
    Submodule.sub_mem _ (hst _ _ _ hy) (hst _ _ _ hy), ?_⟩
  have q₀ : D.Q 0 (I.ι a₀) = 0 := by rw [← I.ι_Q, e₀, map_zero]
  have q₁ : D.Q 0 (I.ι a₁) = 0 := by rw [← I.ι_Q, e₁, map_zero]
  rw [map_sub, D.Q_mode_even 0 (I.ι_parity 0 _ h₀), D.Q_mode_odd 0 (I.ι_parity 1 _ h₁), q₀, q₁,
    map_zero, mode_zero, LinearMap.zero_apply, zero_add, zero_sub, sub_neg_eq_add, map_add, map_add,
    mode_add, LinearMap.add_apply]

/-- The products of an exact state of the algebra with a closed vector are exact. -/
theorem mode_exact_closedZ (x : M₀) {z : M} (hz : z ∈ I.space) (hQ : D.Q 0 z = 0) (n : ℤ) :
    ∃ t ∈ I.space, mode (W.Y (I.ι (D₀.Q 0 x))) n z = D.Q 0 t := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := (BRST.parGrading W₀).exists_parity_decomp x
  refine ⟨mode (W.Y (I.ι x₀)) n z + mode (W.Y (I.ι x₁)) n z,
    Submodule.add_mem _ (hst _ _ _ hz) (hst _ _ _ hz), ?_⟩
  have e0 := D.Q_mode_even 0 (I.ι_parity 0 _ h₀) z n
  have e1 := D.Q_mode_odd 0 (I.ι_parity 1 _ h₁) z n
  rw [hQ, map_zero, add_zero] at e0
  rw [hQ, map_zero, sub_zero] at e1
  rw [I.ι_Q]
  simp only [map_add, mode_add, LinearMap.add_apply, e0, e1]

/-- **The products of representatives** are representatives of the products. -/
theorem mode_repZ {a a' : M₀} (ha' : D₀.Q 0 a' = 0) (hx : ∃ x, a - a' = D₀.Q 0 x) {z w : M}
    (hz : z ∈ I.space) (hQ : D.Q 0 z = 0) (hy : ∃ y ∈ I.space, z - w = D.Q 0 y) (n : ℤ) :
    ∃ t ∈ I.space, mode (W.Y (I.ι a)) n z - mode (W.Y (I.ι a')) n w = D.Q 0 t := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy, hyz⟩ := hy
  obtain ⟨t₁, ht₁, h₁⟩ := I.mode_exact_closedZ hst x hz hQ n
  obtain ⟨t₂, ht₂, h₂⟩ := I.mode_closed_exactZ hst ha' hy n
  refine ⟨t₁ + t₂, Submodule.add_mem _ ht₁ ht₂, ?_⟩
  rw [map_add, ← h₁, ← h₂, ← hx, ← hyz, map_sub, map_sub, map_sub, mode_sub, LinearMap.sub_apply]
  abel

end Products

end Elimination

/-! ## §2  The second factor -/

variable {B : Type*} [AddCommGroup B] [Module ℂ B] (I : D₀.Induced D E)
  (L : SuperVertexAlgebra B)
  (hW₀ : TensorVA.ParityCompatible W₀) (hW : TensorVA.ParityCompatible W)
  (hL : TensorVA.ParityCompatible L)
  (hg₀ : TensorVA.TensorGradingHyp W₀ L) (hg : TensorVA.TensorGradingHyp W L)
  (HL : TranslationCovariant L) (ℓ' : ℂ)
  (j : Fin N → Fin N → B) (j_even : ∀ r s, j r s ∈ L.parity 0)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)

/-- **The complex of an induced module with a second factor** that carries currents of `𝔰𝔩_N`: it is
the complex of an induced module with the same bottom, for the diagonal currents. -/
def tensorRight : (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Induced
    (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j) E where
  ι := I.ι.rTensor B
  ι_vacuum := by
    change I.ι.rTensor B (W₀.vacuum ⊗ₜ[ℂ] L.vacuum) = W.vacuum ⊗ₜ[ℂ] L.vacuum
    rw [LinearMap.rTensor_tmul, I.ι_vacuum]
  ι_mode a n c := TensorVA.rTensor_tenY W₀ W L I.ι
    (fun u s x => by
      have h := I.ι_mode u (-s - 1) x
      rwa [mode_apply, mode_apply, show -(-s - 1) - 1 = s by ring] at h)
    I.ι_parity a _ c
  ι_parity p a ha := rTensor_mem_tenParity W₀ W L I.ι_parity p ha
  ι_J r s := by
    rw [Data.tensorRight_J, Data.tensorRight_J, map_add, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, I.ι_J, I.ι_vacuum]
  ι_b r s := by rw [Data.tensorRight_b, Data.tensorRight_b, LinearMap.rTensor_tmul, I.ι_b]
  ι_c r s := by rw [Data.tensorRight_c, Data.tensorRight_c, LinearMap.rTensor_tmul, I.ι_c]
  e := I.e
  R := LinearMap.rTensorHom B ∘ₗ I.R
  R_J f r s n v := by
    rw [LinearMap.comp_apply, LinearMap.coe_rTensorHom, Data.tensorRight_J, Data.tensorRight_J]
    induction v with
    | add x y hx hy =>
      rw [LinearMap.map_add (mode ((TensorVA.tensorSVA W₀ L hW₀ hL hg₀).Y _) _) x y,
        LinearMap.map_add ((I.R f).rTensor B) _ _, hx, hy,
        LinearMap.map_add ((I.R f).rTensor B) x y,
        LinearMap.map_add (mode ((TensorVA.tensorSVA W L hW hL hg).Y _) _) _ _]
    | tmul x y =>
      simp only [map_add, mode_add, LinearMap.add_apply]
      rw [mode_left_tmul, mode_right_tmul_even' W₀ L hW₀ hL hg₀ (j_even r s),
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, mode_left_tmul,
        mode_right_tmul_even' W L hW hL hg (j_even r s), I.R_J]
  R_b f r s m v := by
    rw [LinearMap.comp_apply, LinearMap.coe_rTensorHom, Data.tensorRight_b, Data.tensorRight_b]
    induction v with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [mode_left_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, mode_left_tmul, I.R_b]
  R_c f r s m v := by
    rw [LinearMap.comp_apply, LinearMap.coe_rTensorHom, Data.tensorRight_c, Data.tensorRight_c]
    induction v with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [mode_left_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, mode_left_tmul, I.R_c]
  bottom f r s n := by
    have h : ∀ f, (LinearMap.rTensorHom B ∘ₗ I.R) f (W₀.vacuum ⊗ₜ[ℂ] L.vacuum) =
        I.R f W₀.vacuum ⊗ₜ[ℂ] L.vacuum := fun f => LinearMap.rTensor_tmul _ _ _ _
    change mode ((TensorVA.tensorSVA W L hW hL hg).Y _) n
      ((LinearMap.rTensorHom B ∘ₗ I.R) f (W₀.vacuum ⊗ₜ[ℂ] L.vacuum)) =
        if n = 0 then (LinearMap.rTensorHom B ∘ₗ I.R) (I.e r s f) (W₀.vacuum ⊗ₜ[ℂ] L.vacuum) else 0
    rw [h, h, Data.tensorRight_J, map_add, mode_add, LinearMap.add_apply, mode_left_tmul,
      mode_right_tmul_even' W L hW hL hg (j_even r s), (L.creation _).2 n (Int.natCast_nonneg n),
      TensorProduct.tmul_zero, add_zero, I.bottom]
    split_ifs
    · rfl
    · exact TensorProduct.zero_tmul _ _
  R_injective := by
    rw [lift_rTensorHom]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ I.R_injective).comp
      (TensorProduct.assoc ℂ E M₀ B).symm.injective

/-! ## §3  The span of the hatted monomials with coefficients -/

/-- The ghost number current of a tensor product. -/
theorem _root_.VOA.DSSln.Data.tensorRight_g :
    (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).g = D.g ⊗ₜ[ℂ] L.vacuum := by
  rw [Data.g, Data.g, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun s _ => ?_
  change mode ((TensorVA.tensorSVA W L hW hL hg).Y
    ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).b r s)) (-1)
    ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).c r s) = _
  rw [Data.tensorRight_b, Data.tensorRight_c, mode_left_tmul]

theorem _root_.VOA.DSSln.Data.tensorRight_Gh_tmul (x : M) (y : B) :
    (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh (x ⊗ₜ[ℂ] y) = D.Gh x ⊗ₜ[ℂ] y := by
  rw [Data.Gh_apply, Data.Gh_apply, Data.tensorRight_g, mode_left_tmul, TensorProduct.neg_tmul]

theorem _root_.VOA.DSSln.Data.tensorRight_Gh_eigen {x : M} {g : ℂ} (hx : x ∈ End.eigenspace D.Gh g)
    (y : B) : x ⊗ₜ[ℂ] y ∈ End.eigenspace (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh g := by
  rw [End.mem_eigenspace_iff, Data.tensorRight_Gh_tmul, End.mem_eigenspace_iff.mp hx,
    TensorProduct.smul_tmul']

variable (B) in
/-- **The span of the vectors** `x ⊗ y`, for `x` in the span of the hatted monomials on the
bottom. -/
def hatTen : Submodule ℂ (M ⊗[ℂ] B) :=
  Submodule.span ℂ {v | ∃ x ∈ I.hatX, ∃ y : B, v = x ⊗ₜ[ℂ] y}

theorem tmul_mem_hatTen {x : M} (hx : x ∈ I.hatX) (y : B) : x ⊗ₜ[ℂ] y ∈ I.hatTen B :=
  Submodule.subset_span ⟨x, hx, y, rfl⟩

/-- Induction on the vectors of the span, for a property that is stable under sums and multiples. -/
theorem hatTen_le {P : Submodule ℂ (M ⊗[ℂ] B)} (h : ∀ x ∈ I.hatX, ∀ y : B, x ⊗ₜ[ℂ] y ∈ P) :
    I.hatTen B ≤ P := Submodule.span_le.mpr (by
  rintro _ ⟨x, hx, y, rfl⟩
  exact h x hx y)

section Second

variable (hF : D₀.Free)

include hF in
/-- **The differential of the zero character preserves the span.** -/
theorem Q_mem_hatTen {v : M ⊗[ℂ] B} (hv : v ∈ I.hatTen B) :
    (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 v ∈ I.hatTen B := by
  refine I.hatTen_le (P := (I.hatTen B).comap
    ((D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0)) (fun x hx y => ?_) hv
  rw [Submodule.mem_comap, Data.tensorRight_Q]
  refine Submodule.add_mem _ (I.tmul_mem_hatTen (I.Q_zero_mem_hatX hF hx) y)
    (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
      finsum_mem_submodule _ _ fun m => I.tmul_mem_hatTen ?_ _)
  rw [← I.ι_c]
  exact I.mode_mem_hatX hF (D₀.c_mem_hatSpan hF r s) _ hx

theorem hatTen_le_ghost : I.hatTen B ≤ ⨆ g : ℕ, I.hatTen B ⊓
    End.eigenspace (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh (g : ℂ) := by
  refine I.hatTen_le fun x hx y => ?_
  refine Submodule.iSup_induction _ (motive := fun x => x ⊗ₜ[ℂ] y ∈ _) (I.hatX_le_ghost hx)
    (fun g x hx => ?_) (by rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _)
    fun x x' hx hx' => by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hx'
  exact Submodule.mem_iSup_of_mem g ⟨I.tmul_mem_hatTen hx.1 y,
    Data.tensorRight_Gh_eigen L hW hL hg HL ℓ' j j_even j_j hx.2 y⟩

variable {J β : Type*} (b : Module.Basis J ℂ E) (bL : Module.Basis β ℂ B)

/-- The monomials without Koszul letters with coefficients in a basis of the second factor. -/
theorem inert_hatTen [Finite J] : inert (fun p : J × (Idx₂ N × β) =>
    (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).R (b p.1)
      (D₀.hatState p.2.1.1 p.2.1.2 ⊗ₜ[ℂ] bL p.2.2)) = I.hatTen B := by
  have hR : ∀ p : J × (Idx₂ N × β),
      (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).R (b p.1)
        (D₀.hatState p.2.1.1 p.2.1.2 ⊗ₜ[ℂ] bL p.2.2) = I.hatVec b (p.1, p.2.1) ⊗ₜ[ℂ] bL p.2.2 :=
    fun p => LinearMap.rTensor_tmul _ _ _ _
  refine le_antisymm (Submodule.span_le.mpr ?_) (I.hatTen_le fun x hx y => ?_)
  · rintro _ ⟨p, rfl⟩
    exact Set.mem_of_eq_of_mem (hR p) (I.tmul_mem_hatTen (I.hatVec_mem b _) _)
  · rw [← I.inert_hatVec b] at hx
    set P := inert (fun p : J × (Idx₂ N × β) =>
      (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).R (b p.1)
        (D₀.hatState p.2.1.1 p.2.1.2 ⊗ₜ[ℂ] bL p.2.2))
    refine Submodule.span_induction (p := fun x _ => x ⊗ₜ[ℂ] y ∈ P) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨p, rfl⟩
      refine Submodule.span_induction (p := fun y _ => I.hatVec b p ⊗ₜ[ℂ] y ∈ P) ?_ ?_ ?_ ?_
        (bL.mem_span y)
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨(p.1, (p.2, i)), hR _⟩
      · rw [TensorProduct.tmul_zero]
        exact P.zero_mem
      · exact fun y y' _ _ h h' => by rw [TensorProduct.tmul_add]; exact P.add_mem h h'
      · exact fun c y _ h => by rw [TensorProduct.tmul_smul]; exact P.smul_mem c h
    · rw [TensorProduct.zero_tmul]
      exact P.zero_mem
    · exact fun x x' _ _ h h' => by rw [TensorProduct.add_tmul]; exact P.add_mem h h'
    · exact fun c x _ h => by rw [← TensorProduct.smul_tmul']; exact P.smul_mem c h

/-- The letters of the algebra with a second factor. -/
theorem pairOp_tensorRight : pairOp ((D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).slotUχ 0)
    (slotB (TensorVA.tensorSVA W₀ L hW₀ hL hg₀)
      (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).gen₁) =
      pairOp (uTen D₀.slotU (Data.slotL L j)) (bTen B (slotB W₀ D₀.gen₁)) := by
  rw [show (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).slotUχ 0 =
      uTen D₀.slotU (Data.slotL L j) from
    funext fun l => Data.slotUχ_tensorRight W₀ L hW₀ hL hg₀ D₀ HL ℓ' j j_even j_j l,
    show slotB (TensorVA.tensorSVA W₀ L hW₀ hL hg₀)
      (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).gen₁ = bTen B (slotB W₀ D₀.gen₁) from
    funext fun l => Data.slotB_tensorRight W₀ L hW₀ hL hg₀ D₀ HL ℓ' j j_even j_j l]

include hF in
theorem iSup_ghost_tensorRight : ⨆ g : ℤ, End.eigenspace
    (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Gh (g : ℂ) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  induction z with
  | add z z' h h' => exact Submodule.add_mem _ (h trivial) (h' trivial)
  | tmul x y =>
    have hx : x ∈ ⨆ g : ℤ, End.eigenspace D₀.Gh (g : ℂ) := D₀.iSup_ghost hF ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x => x ⊗ₜ[ℂ] y ∈ _) hx
      (fun g x hx => ?_) (by rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _)
      fun x x' hx hx' => by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hx hx'
    exact Submodule.mem_iSup_of_mem g
      (Data.tensorRight_Gh_eigen L hW₀ hL hg₀ HL ℓ' j j_even j_j hx y)

section Representatives

variable [FiniteDimensional ℂ E]

include hF in
/-- The hypotheses of the first elimination for the complex with a second factor. -/
theorem tensorRight_hyps :
    ∃ s : Idx₂ N × Module.Basis.ofVectorSpaceIndex ℂ B → M₀ ⊗[ℂ] B,
      Hyp Rule.oddToEven ((D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).Q 0)
        (pairOp ((D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).slotUχ 0)
          (slotB (TensorVA.tensorSVA W₀ L hW₀ hL hg₀)
            (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).gen₁)) s ∧
      total (pairOp ((D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).slotUχ 0)
          (slotB (TensorVA.tensorSVA W₀ L hW₀ hL hg₀)
            (D₀.tensorRight W₀ L hW₀ hL hg₀ HL ℓ' j j_even j_j).gen₁)) s = ⊤ ∧
      inert (fun p : Fin (Module.finrank ℂ E) × _ =>
        (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).R (Module.finBasis ℂ E p.1)
          (s p.2)) = I.hatTen B := by
  refine ⟨fun q => D₀.hatState q.1.1 q.1.2 ⊗ₜ[ℂ] Module.Basis.ofVectorSpace ℂ B q.2, ?_, ?_,
    I.inert_hatTen L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j (Module.finBasis ℂ E)
      (Module.Basis.ofVectorSpace ℂ B)⟩
  · rw [pairOp_tensorRight]
    exact Data.hypTen W₀ L hW₀ hL hg₀ D₀ HL ℓ' j j_even j_j hF (Module.Basis.ofVectorSpace ℂ B)
  · rw [pairOp_tensorRight]
    exact ten_span_eq_top D₀.slotU (slotB W₀ D₀.gen₁) (Data.slotL L j)
      (fun j : Idx₂ N => D₀.hatState j.1 j.2) (D₀.koszulBasis hF)
      (fun p => D₀.koszulBasis_apply hF p) (Module.Basis.ofVectorSpace ℂ B)

include hF in
/-- **Every closed vector of ghost number zero** of the complex with a second factor is a closed
vector of ghost number zero of the span, plus an exact vector. -/
theorem exists_repTen {z : M ⊗[ℂ] B}
    (hz : z ∈ (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space)
    (hQ : (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 z = 0)
    (hG : (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh z = 0) :
    ∃ w ∈ I.hatTen B, (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 w = 0 ∧
      (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh w = 0 ∧
      ∃ y ∈ (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space,
        z - w = (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 y := by
  obtain ⟨s, h1, h2, h3⟩ := I.tensorRight_hyps L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF
  have h4 := (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).exists_repZ
    (Module.finBasis ℂ E) s (iSup_ghost_tensorRight L hW₀ hL hg₀ HL ℓ' j j_even j_j hF) h1 h2
    (fun p => by
      rw [h3]
      refine I.Q_mem_hatTen L hW hL hg HL ℓ' j j_even j_j hF ?_
      rw [← h3]
      exact Submodule.subset_span ⟨p, rfl⟩)
    (by
      rw [h3]
      exact I.hatTen_le_ghost L hW hL hg HL ℓ' j j_even j_j) hz hQ hG
  rwa [h3] at h4

include hF in
/-- **An exact vector of ghost number zero in the span vanishes.** -/
theorem exactTen {w y : M ⊗[ℂ] B} (hw : w ∈ I.hatTen B)
    (hG : (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Gh w = 0)
    (hy : y ∈ (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).space)
    (h : w = (D.tensorRight W L hW hL hg HL ℓ' j j_even j_j).Q 0 y) : w = 0 := by
  obtain ⟨s, h1, h2, h3⟩ := I.tensorRight_hyps L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j hF
  refine (I.tensorRight L hW₀ hW hL hg₀ hg HL ℓ' j j_even j_j).exactZ
    (Module.finBasis ℂ E) s h1 h2
    (fun p => by
      rw [h3]
      refine I.Q_mem_hatTen L hW hL hg HL ℓ' j j_even j_j hF ?_
      rw [← h3]
      exact Submodule.subset_span ⟨p, rfl⟩)
    (by
      rw [h3]
      exact I.hatTen_le_ghost L hW hL hg HL ℓ' j j_even j_j) (h3 ▸ hw) hG hy h

end Representatives

end Second

end Data.Induced

end

end VOA.DSSln
