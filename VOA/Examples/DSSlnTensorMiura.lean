/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnTensorKoszul

/-!
# The Miura map of the complex with a second factor

Let the complex of `𝔰𝔩_N` on `V` be freely generated and let `L` carry currents of `𝔰𝔩_N`, as
in `Examples.DSSlnTensorKoszul`.  The Miura map of `V`, tensored with the identity of `L`
(`Data.miuraTen`), takes the span `hatTen` of the hatted monomials with coefficients in `L` to
the bosons tensored with `L`.  It kills the image of that span under the differential of the
zero character (`miuraTen_Q`): on the first factor the Miura map is the projection onto the
part of depth zero, the differential of the first factor preserves the depth and kills the
part of depth zero, and the modes of the ghosts `c` raise the depth.

By the first elimination, a closed vector `z` of `V ⊗ L` differs by an exact vector from a
closed vector `w` of `hatTen`, and the image of `w` does not depend on the choice
(`cohMiura_eq`).  This defines a linear map on the closed vectors that vanishes on the exact
ones (`Data.cohMiura`, `cohMiura_exact`): the Miura map on the semi-infinite cohomology of the
diagonal action.

## Main declarations

* `DSSln.Data.miura_c_mode`, `miura_Q_zero` — the Miura map of the first factor kills the
  images of the modes of the ghosts `c` and of the differential of the zero character.
* `DSSln.Data.miuraTen`, `miuraTen_Q`.
* `DSSln.Data.cohMiura`, `cohMiura_eq`, `cohMiura_of_mem_hatTen`, `cohMiura_exact`,
  `cohMiura_add`, `cohMiura_smul` — **the Miura map on the closed vectors.**
* `DSSln.Data.tensorRight_Jhat`, `diagTen`, `cohMiura_Jhat_diag`, `diagTen_cohMiura` — it
  intertwines the modes of the diagonal hatted currents of the tensor product with the modes of
  the bosons plus those of the currents of the second factor; so the image of a closed vector
  killed by the nonnegative modes of the diagonal currents commutes with the diagonal Cartan
  currents.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots HeisenbergN
open TensorVA (mode_left_tmul mode_right_tmul)
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  The first factor -/

section First

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  (D : Data W N ℓ) (hF : D.Free)

/-- The Miura map kills the images of the modes of the ghosts `c` on the span of the hatted
monomials. -/
theorem Data.miura_c_mode (a b : Fin N) (n : ℤ) {v : M} (hv : v ∈ D.hatSpan) :
    D.miura hF (mode (W.Y (D.c a b)) n v) = 0 := by
  by_cases hab : a < b
  · have hab' : a.val < b.val := hab
    exact D.miura_shift_eq_zero hF (d := b.val - a.val) (by omega)
      ((D.shift_c a b n).congr (Nat.cast_sub hab'.le).symm)
      (fun v hv => D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF a b) hv n) hv
  · rw [D.c_of_not_lt hab, map_zero, mode_zero, LinearMap.zero_apply, map_zero]

/-- The Miura map kills the image of the differential of the zero character on the span of the
hatted monomials. -/
theorem Data.miura_Q_zero {v : M} (hv : v ∈ D.hatSpan) : D.miura hF (D.Q 0 v) = 0 := by
  have h : D.Q 0 v = D.Q 1 v - D.Qc v := by
    rw [D.Q_one_eq, LinearMap.add_apply, add_sub_cancel_right]
  rw [h, map_sub, D.miura_Q hF hv, zero_sub, neg_eq_zero]
  exact D.miura_shift_eq_zero hF le_rfl (D.shift_Qc.congr Nat.cast_one.symm)
    (fun v hv => D.Qc_mem_hatSpan hF hv) hv

end First

/-! ## §2  The Miura map with coefficients -/

section MiuraTen

variable {A : Type*} (B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : SuperVertexAlgebra A} {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ) (hF : D.Free)

/-- **The Miura map of the first factor**, on the tensor product. -/
def Data.miuraTen : A ⊗[ℂ] B →ₗ[ℂ] FockN N ⊗[ℂ] B :=
  TensorProduct.map (D.miura hF) LinearMap.id

variable {B}

theorem Data.miuraTen_tmul (x : A) (y : B) :
    D.miuraTen B hF (x ⊗ₜ[ℂ] y) = D.miura hF x ⊗ₜ[ℂ] y := rfl

end MiuraTen

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hL : TensorVA.ParityCompatible L)
  (hg : TensorVA.TensorGradingHyp V L)
  {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ) (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → B) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)
  (hF : D.Free)

/-- **The Miura map kills the image of the differential** on the span of the hatted monomials
with coefficients. -/
theorem Data.miuraTen_Q {w : A ⊗[ℂ] B} (hw : w ∈ D.hatTen B) :
    D.miuraTen B hF ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 w) = 0 := by
  have key : ∀ w ∈ D.hatTen B,
      D.miuraTen B hF ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 w) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, rfl⟩ := hw
      rw [Data.tensorRight_Q, map_add, D.miuraTen_tmul, D.miura_Q_zero hF hx,
        TensorProduct.zero_tmul, zero_add]
      refine (LinearMap.mem_ker (f := D.miuraTen B hF)).mp
        (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
          finsum_mem_submodule _ _ fun m => ?_)
      rw [LinearMap.mem_ker, D.miuraTen_tmul, D.miura_c_mode hF r s _ hx,
        TensorProduct.zero_tmul]
    | zero => rw [map_zero, map_zero]
    | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | smul c p _ hp => rw [map_smul, map_smul, hp, smul_zero]
  exact key w hw

/-! ## §3  The Miura map on the closed vectors -/

open Classical in
/-- **The Miura map on the closed vectors of the complex of the tensor product**: the image of
a closed vector of the span of the hatted monomials with coefficients that differs from the
given vector by an exact one. -/
def Data.cohMiura (z : A ⊗[ℂ] B) : FockN N ⊗[ℂ] B :=
  if h : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0 then
    D.miuraTen B hF (Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF h).choose
  else 0

/-- **The value does not depend on the choice.** -/
theorem Data.cohMiura_eq {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0) {w : A ⊗[ℂ] B}
    (hw : w ∈ D.hatTen B)
    (hy : ∃ y, z - w = (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y) :
    Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z = D.miuraTen B hF w := by
  rw [Data.cohMiura, dite_eq_left hz]
  obtain ⟨hw₀, -, y₀, hy₀⟩ :=
    (Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz).choose_spec
  set w₀ := (Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz).choose
  obtain ⟨y, hy⟩ := hy
  have hd : w₀ - w = (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 (y - y₀) := by
    rw [map_sub, ← hy, ← hy₀]
    abel
  obtain ⟨t, ht, e⟩ := Data.exact_hatTen V L hV hL hg D HL ℓ' b b_even b_b hF
    (Submodule.sub_mem _ hw₀ hw) hd
  have h0 := Data.miuraTen_Q V L hV hL hg D HL ℓ' b b_even b_b hF ht
  rw [← e, map_sub] at h0
  exact sub_eq_zero.mp h0

/-- On a closed vector of the span it is the Miura map. -/
theorem Data.cohMiura_of_mem_hatTen {w : A ⊗[ℂ] B} (hw : w ∈ D.hatTen B)
    (hQ : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 w = 0) :
    Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF w = D.miuraTen B hF w :=
  Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hQ hw
    ⟨0, by rw [sub_self, map_zero]⟩

/-- **It vanishes on the exact vectors.** -/
theorem Data.cohMiura_exact (y : A ⊗[ℂ] B) :
    Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y) = 0 := by
  have hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y) = 0 := by
    rw [← Module.End.mul_apply, Data.Q_sq, LinearMap.zero_apply]
  rw [Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz (Submodule.zero_mem _)
    ⟨y, by rw [sub_zero]⟩, map_zero]

theorem Data.cohMiura_add {z z' : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0)
    (hz' : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z' = 0) :
    Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF (z + z') =
      Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z +
        Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z' := by
  obtain ⟨w, hw, -, y, hy⟩ := Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz
  obtain ⟨w', hw', -, y', hy'⟩ :=
    Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz'
  rw [Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz hw ⟨y, hy⟩,
    Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz' hw' ⟨y', hy'⟩,
    Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF
      (by rw [map_add, hz, hz', add_zero]) (Submodule.add_mem _ hw hw')
      ⟨y + y', by rw [map_add, ← hy, ← hy']; abel⟩, map_add]

theorem Data.cohMiura_smul (c : ℂ) {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0) :
    Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF (c • z) =
      c • Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z := by
  obtain ⟨w, hw, -, y, hy⟩ := Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz
  rw [Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz hw ⟨y, hy⟩,
    Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF
      (by rw [map_smul, hz, smul_zero]) (Submodule.smul_mem _ c hw)
      ⟨c • y, by rw [map_smul, ← hy, smul_sub]⟩, map_smul]

/-! ## §4  The diagonal hatted currents -/

theorem Data.tensorRight_Gam (r s : Fin N) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Gam r s = D.Gam r s ⊗ₜ[ℂ] L.vacuum := by
  have hB : ∀ p q t u : Fin N,
      (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).B p q
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).c t u) =
      D.B p q (D.c t u) ⊗ₜ[ℂ] L.vacuum := by
    intro p q t u
    change mode ((TensorVA.tensorSVA V L hV hL hg).Y
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).b p q)) (-1)
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).c t u) = _
    rw [Data.tensorRight_b, Data.tensorRight_c, mode_left_tmul]
  rw [Data.Gam, Data.Gam]
  simp only [hB]
  rw [← TensorProduct.sum_tmul, ← TensorProduct.sum_tmul, TensorProduct.sub_tmul]

/-- **The hatted currents of the tensor product**: those of the first factor plus the currents
of the second. -/
theorem Data.tensorRight_Jhat (r s : Fin N) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jhat r s =
      D.Jhat r s ⊗ₜ[ℂ] L.vacuum + V.vacuum ⊗ₜ[ℂ] b r s := by
  rw [Data.Jhat, Data.Jhat, Data.tensorRight_Gam, Data.tensorRight_J, TensorProduct.add_tmul]
  abel

/-- The modes of a hatted current of the tensor product on a pure tensor. -/
theorem Data.tensorRight_Jhat_mode (r s : Fin N) (n : ℤ) (x : A) (y : B) :
    mode ((TensorVA.tensorSVA V L hV hL hg).Y
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jhat r s)) n (x ⊗ₜ[ℂ] y) =
      mode (V.Y (D.Jhat r s)) n x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] mode (L.Y (b r s)) n y := by
  rw [Data.tensorRight_Jhat, map_add, mode_add, LinearMap.add_apply, mode_left_tmul,
    mode_right_tmul_even' V L hV hL hg (b_even r s)]

/-- The operator on the bosons tensored with the second factor that corresponds to a mode of a
diagonal hatted current. -/
def Data.diagTen (t : Fin N) (n : ℤ) : End ℂ (FockN N ⊗[ℂ] B) :=
  (oscθ (ℓ + N) (theta t) n).rTensor B + (mode (L.Y (b t t)) n).lTensor (FockN N)

/-- **The Miura map on the closed vectors intertwines the modes of the diagonal hatted
currents** with the modes of the bosons plus those of the currents of the second factor. -/
theorem Data.cohMiura_Jhat_diag (t : Fin N) (n : ℤ) {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0) :
    Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF
      (mode ((TensorVA.tensorSVA V L hV hL hg).Y
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jhat t t)) n z) =
      Data.diagTen L (ℓ := ℓ) b t n (Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z) := by
  -- the mode preserves the span and is intertwined there
  have key : ∀ w ∈ D.hatTen B,
      mode ((TensorVA.tensorSVA V L hV hL hg).Y
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jhat t t)) n w ∈ D.hatTen B ∧
      D.miuraTen B hF (mode ((TensorVA.tensorSVA V L hV hL hg).Y
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jhat t t)) n w) =
        Data.diagTen L (ℓ := ℓ) b t n (D.miuraTen B hF w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, rfl⟩ := hw
      rw [Data.tensorRight_Jhat_mode]
      refine ⟨Submodule.add_mem _ (D.tmul_mem_hatTen
        (D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) hx n) y)
        (D.tmul_mem_hatTen hx _), ?_⟩
      rw [map_add, D.miuraTen_tmul, D.miuraTen_tmul, D.miuraTen_tmul,
        D.miura_Jhat_diag hF t n hx, Data.diagTen, LinearMap.add_apply, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul]
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact ⟨Submodule.zero_mem _, rfl⟩
    | add p q _ _ hp hq =>
      rw [map_add, map_add, map_add, map_add, hp.2, hq.2]
      exact ⟨Submodule.add_mem _ hp.1 hq.1, rfl⟩
    | smul c p _ hp =>
      rw [map_smul, map_smul, map_smul, map_smul, hp.2]
      exact ⟨Submodule.smul_mem _ _ hp.1, rfl⟩
  obtain ⟨w, hw, -, y, hy⟩ := Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz
  have hcl : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0
      (mode ((TensorVA.tensorSVA V L hV hL hg).Y
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jhat t t)) n z) = 0 := by
    rw [Data.Q_zero_comm_diag, hz, map_zero]
  rw [Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hcl (key w hw).1
      ⟨mode ((TensorVA.tensorSVA V L hV hL hg).Y
        ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jhat t t)) n y, by
          rw [Data.Q_zero_comm_diag, ← hy, map_sub]⟩,
    (key w hw).2, Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz hw ⟨y, hy⟩]

/-- **The image of a closed vector killed by a mode of a diagonal hatted current** is killed by
the corresponding mode of the bosons plus the mode of the current of the second factor. -/
theorem Data.diagTen_cohMiura (t : Fin N) (n : ℤ) {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0)
    (h0 : mode ((TensorVA.tensorSVA V L hV hL hg).Y
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Jhat t t)) n z = 0) :
    Data.diagTen L (ℓ := ℓ) b t n
      (Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z) = 0 := by
  rw [← Data.cohMiura_Jhat_diag V L hV hL hg D HL ℓ' b b_even b_b hF t n hz, h0]
  have h := Data.cohMiura_exact V L hV hL hg D HL ℓ' b b_even b_b hF 0
  rwa [map_zero] at h

end

end VOA.DSSln
