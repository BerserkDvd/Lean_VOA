/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnTensorMiuraHom

/-!
# The Miura map of the complex with a second factor preserves the conformal weights

Let the complex of `𝔰𝔩_N` on `V` be freely generated, with currents of weight one, and let `L`
carry currents of `𝔰𝔩_N` of weight one, as in `Examples.DSSlnTensorMiura`.  Then the Miura map
on the closed vectors of the complex of `V ⊗ L` takes the vectors of a conformal weight to
vectors of the same weight of the bosons tensored with `L` (`Data.cohMiura_mem_grading`).

The states of the words in the hatted generators are homogeneous (`Data.st_mem_grading`), and
the Miura image of such a state is homogeneous of the same weight (`miura_st_mem_gradingWN`):
it is zero if the word has positive depth, and a product of creation polynomials otherwise.  The
differential of the zero character preserves the weights (`Q_zero_mem_grading`).  So a closed
vector of weight `d` differs by an exact vector from a vector of the part of weight `d` of the
span of the hatted monomials with coefficients (`Data.closed_decomp_grading`), by the
independence of the grading.

## Main declarations

* `DSSln.wtSp`, `wwt`, `Data.st_mem_grading`, `Data.Q_zero_mem_grading`.
* `DSSln.Data.miura_st_mem_gradingWN`, `DSSln.mem_FV_grading`.
* `DSSln.Data.hatTenGr`, `closed_decomp_grading`, **`Data.cohMiura_mem_grading`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots HeisenbergN MvPolynomial
open scoped TensorProduct
open Module (End)

noncomputable section

variable {N : ℕ}

/-- The conformal weight of a hatted generator. -/
def wtSp : Sp N → ℕ
  | Sp.x _ => 1
  | Sp.p _ => 1
  | _ => 0

/-- The conformal weight of a word in the hatted generators. -/
def wwt (w : List (Sp N × ℕ)) : ℕ := (w.map fun x => wtSp x.1 + x.2).sum

theorem wwt_cons (x : Sp N × ℕ) (w : List (Sp N × ℕ)) :
    wwt (x :: w) = wtSp x.1 + x.2 + wwt w := by
  rw [wwt, List.map_cons, List.sum_cons, wwt]

/-- A polynomial of a weight lies in the corresponding graded piece of the bosons. -/
theorem mem_FV_grading (α : ℂ) (hα : α + 1 ≠ 0) {P : FockN N} {w : ℕ}
    (hP : P ∈ gradingWN N w) : P ∈ (FV α hα N).grading ((w : ℕ) : ℂ) := by
  have h : P ∈ (Miura.ambient α hα N).toPreVertexAlgebra.gradingC (((w : ℤ)) : ℂ) := by
    rw [PreVertexAlgebra.gradingC_intCast]
    exact mem_gradingZN_of_gradingWN hP
  rwa [Int.cast_natCast] at h

theorem bpoly_mul_mem_gradingWN (θ : Fin N → ℂ) (j : ℕ) {w : ℕ} {p : FockN N}
    (hp : p ∈ gradingWN N w) : bpoly θ j * p ∈ gradingWN N (j + 1 + w) := by
  rw [bpoly, Finset.sum_mul]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have hX := isWeightedHomogeneous_X ℂ (weightFnN (r := N)) (j, a)
  rw [weightFnN_apply] at hX
  exact IsWeightedHomogeneous.mul hX (mem_gradingWN.mp hp)

/-! ## §1  The weights in a complex -/

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

theorem b_mem_grading (r s : Fin N) : D.b r s ∈ W.grading 1 := by
  by_cases h : r < s
  · rw [D.b_of_lt h]
    have h' := D.gh.weight ⟨(r, s), h⟩ 0
    rwa [ite_eq_left rfl] at h'
  · rw [D.b_of_not_lt h]
    exact Submodule.zero_mem _

theorem c_mem_grading (r s : Fin N) : D.c r s ∈ W.grading 0 := by
  by_cases h : r < s
  · rw [D.c_of_lt h]
    have h' := D.gh.weight ⟨(r, s), h⟩ 1
    rwa [ite_eq_right (by decide)] at h'
  · rw [D.c_of_not_lt h]
    exact Submodule.zero_mem _

theorem Bc_mem_grading (a b d e : Fin N) : D.B a b (D.c d e) ∈ W.grading 1 := by
  have h := W.grading_mode _ (D.b_mem_grading a b) _ (D.c_mem_grading d e) (-1)
  rwa [show (1 : ℂ) + 0 - ((-1 : ℤ) : ℂ) - 1 = 1 by push_cast; ring] at h

theorem Gam_mem_grading (r s : Fin N) : D.Gam r s ∈ W.grading 1 :=
  Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ => D.Bc_mem_grading _ _ _ _)
    (Submodule.sum_mem _ fun _ _ => D.Bc_mem_grading _ _ _ _)

variable (hJ : ∀ r s, D.J r s ∈ W.grading 1)

include hJ

theorem Jhat_mem_grading (r s : Fin N) : D.Jhat r s ∈ W.grading 1 :=
  Submodule.add_mem _ (hJ r s) (D.Gam_mem_grading r s)

theorem hd_mem_grading (p m : ℕ) : hd D.Jhat p m ∈ W.grading 1 := by
  rw [hd]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  by_cases h : r.val = s.val + p ∧ s.val < m
  · rw [ite_eq_left h]
    exact D.Jhat_mem_grading hJ r s
  · rw [ite_eq_right h]
    exact Submodule.zero_mem _

/-- The hatted generators are homogeneous. -/
theorem gen₂_mem_grading (u : Sp N) : D.gen₂ u ∈ W.grading ((wtSp u : ℕ) : ℂ) := by
  cases u with
  | e γ => exact Submodule.zero_mem _
  | b γ => exact Submodule.zero_mem _
  | x γ =>
    change hd D.Jhat _ _ ∈ W.grading ((1 : ℕ) : ℂ)
    rw [Nat.cast_one]
    exact D.hd_mem_grading hJ _ _
  | c γ =>
    change D.c γ.i γ.j ∈ W.grading ((0 : ℕ) : ℂ)
    rw [Nat.cast_zero]
    exact D.c_mem_grading _ _
  | p d =>
    change hd D.Jhat _ _ ∈ W.grading ((1 : ℕ) : ℂ)
    rw [Nat.cast_one]
    exact D.hd_mem_grading hJ _ _

/-- **The states of the words in the hatted generators are homogeneous.** -/
theorem st_mem_grading (w : List (Sp N × ℕ)) :
    st W D.gen₂ w ∈ W.grading ((wwt w : ℕ) : ℂ) := by
  induction w with
  | nil =>
    change W.vacuum ∈ W.grading ((0 : ℕ) : ℂ)
    rw [Nat.cast_zero]
    exact W.vacuum_mem
  | cons x w ih =>
    have h := W.grading_mode _ (D.gen₂_mem_grading hJ x.1) _ ih (-(x.2 : ℤ) - 1)
    rw [show ((wtSp x.1 : ℕ) : ℂ) + ((wwt w : ℕ) : ℂ) - ((-(x.2 : ℤ) - 1 : ℤ) : ℂ) - 1 =
      ((wwt (x :: w) : ℕ) : ℂ) by rw [wwt_cons]; push_cast; ring] at h
    exact h

/-- The current of the differential of the zero character has weight one. -/
theorem q_zero_mem_grading : D.q 0 ∈ W.grading 1 := by
  rw [q]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_)
    ?_
  · have hj : D.Jchi 0 r s ∈ W.grading 1 := by
      rw [Jchi, chi_zero, zero_smul, add_zero]
      exact hJ r s
    have h := W.grading_mode _ hj _ (D.c_mem_grading r s) (-1)
    rwa [show (1 : ℂ) + 0 - ((-1 : ℤ) : ℂ) - 1 = 1 by push_cast; ring] at h
  · rw [cub]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun k _ => ?_
    have h1 := W.grading_mode _ (D.c_mem_grading j k) _ (D.b_mem_grading i k) (-1)
    rw [show (0 : ℂ) + 1 - ((-1 : ℤ) : ℂ) - 1 = 1 by push_cast; ring] at h1
    have h2 := W.grading_mode _ (D.c_mem_grading i j) _ h1 (-1)
    rwa [show (0 : ℂ) + 1 - ((-1 : ℤ) : ℂ) - 1 = 1 by push_cast; ring] at h2

/-- **The differential of the zero character preserves the conformal weights.** -/
theorem Q_zero_mem_grading {e : ℂ} {x : M} (hx : x ∈ W.grading e) : D.Q 0 x ∈ W.grading e := by
  have h := W.grading_mode _ (D.q_zero_mem_grading hJ) _ hx 0
  rwa [show (1 : ℂ) + e - ((0 : ℤ) : ℂ) - 1 = e by push_cast; ring] at h

omit hJ

/-- **The Miura image of the state of a word is homogeneous of the weight of the word.** -/
theorem miura_st_mem_gradingWN (hF : D.Free) (w : List (Sp N × ℕ)) :
    D.miura hF (st W D.gen₂ w) ∈ gradingWN N (wwt w) := by
  induction w with
  | nil =>
    change D.miura hF W.vacuum ∈ gradingWN N 0
    rw [D.miura_vacuum hF]
    exact vacuumN_mem_gradingWN N
  | cons x w ih =>
    by_cases hdep : rk depthSp (x :: w) = 0
    · rw [rk_cons] at hdep
      have hx : depthSp x.1 = 0 := by omega
      obtain ⟨u, j⟩ := x
      rw [st_cons, op]
      cases u with
      | e γ =>
        change D.miura hF (mode (W.Y 0) _ _) ∈ _
        rw [map_zero, mode_zero, LinearMap.zero_apply, map_zero]
        exact Submodule.zero_mem _
      | b γ =>
        change D.miura hF (mode (W.Y 0) _ _) ∈ _
        rw [map_zero, mode_zero, LinearMap.zero_apply, map_zero]
        exact Submodule.zero_mem _
      | x γ =>
        have hγ : γ.ht - 1 = 0 := hx
        have e : D.gen₂ (Sp.x γ) = D.Hd (γ.i.val + 1) := by
          change hd D.Jhat (γ.ht - 1) (γ.i.val + 1) = _
          rw [hγ]
        have h := bpoly_mul_mem_gradingWN (thetaHd (γ.i.val + 1)) j ih
        rw [e, D.miura_Hd hF _ _ (D.st_mem_hatSpan hF w), oscθ_creation, wwt_cons]
        change _ ∈ gradingWN N (1 + j + wwt w)
        rwa [show 1 + j + wwt w = j + 1 + wwt w by omega]
      | c γ =>
        have h1 := γ.ht_pos
        have h2 : γ.ht = 0 := hx
        omega
      | p d =>
        have h2 : d.val + 1 = 0 := hx
        omega
    · rw [D.miura_eq_zero_of_eigen hF (D.st_mem_hatSpan hF _)
        (Nat.cast_ne_zero.mpr hdep) (D.Dρ_st _)]
      exact Submodule.zero_mem _

end Data

/-! ## §2  The complex with a second factor -/

section HatTenGr

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : SuperVertexAlgebra A} (L : SuperVertexAlgebra B) {ℓ : ℂ} (D : Data V N ℓ)

/-- The part of a conformal weight of the span of the hatted monomials with coefficients. -/
def Data.hatTenGr (d : ℂ) : Submodule ℂ (A ⊗[ℂ] B) :=
  Submodule.span ℂ {v | ∃ (w : List (Sp N × ℕ)) (e : ℂ) (y : B), y ∈ L.grading e ∧
    ((wwt w : ℕ) : ℂ) + e = d ∧ v = st V D.gen₂ w ⊗ₜ[ℂ] y}

end HatTenGr

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hL : TensorVA.ParityCompatible L)
  (hg : TensorVA.TensorGradingHyp V L)
  {ℓ : ℂ} (D : Data V N ℓ) (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → B) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)
  (hF : D.Free) (hJ : ∀ r s, D.J r s ∈ V.grading 1) (hb : ∀ r s, b r s ∈ L.grading 1)
  (hα : ℓ + N - 1 + 1 ≠ 0)
  (hFV : TensorVA.ParityCompatible (FV (ℓ + N - 1) hα N))
  (hgF : TensorVA.TensorGradingHyp (FV (ℓ + N - 1) hα N) L)

include hJ hb in
/-- The currents of the complex of the tensor product have weight one. -/
theorem Data.tensorRight_J_mem_grading (r s : Fin N) :
    (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).J r s ∈
      (TensorVA.tensorSVA V L hV hL hg).grading 1 := by
  rw [Data.tensorRight_J]
  refine Submodule.add_mem _ ?_ ?_
  · have h := tmul_mem_tenGrading_add V L (hJ r s) L.vacuum_mem
    rwa [add_zero] at h
  · have h := tmul_mem_tenGrading_add V L V.vacuum_mem (hb r s)
    rwa [zero_add] at h

include hF in
theorem Data.hatTenGr_le_hatTen (d : ℂ) : D.hatTenGr L d ≤ D.hatTen B := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, e, y, -, -, rfl⟩
  exact D.tmul_mem_hatTen (D.st_mem_hatSpan hF w) y

include hJ in
theorem Data.hatTenGr_le_grading (d : ℂ) :
    D.hatTenGr L d ≤ (TensorVA.tensorSVA V L hV hL hg).grading d := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, e, y, hy, rfl, rfl⟩
  exact tmul_mem_tenGrading_add V L (D.st_mem_grading hJ w) hy

/-- The span of the hatted monomials with coefficients is the sum of its parts of each
weight. -/
theorem Data.hatTen_le_iSup : D.hatTen B ≤ ⨆ d : ℂ, D.hatTenGr L d := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, y, rfl⟩
  have hx' := D.hatSpan_le_span_st hx
  have hy : y ∈ ⨆ e : ℂ, L.grading e := by
    rw [L.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  have key : ∀ x ∈ Submodule.span ℂ (Set.range (st V D.gen₂)), ∀ y ∈ ⨆ e : ℂ, L.grading e,
      x ⊗ₜ[ℂ] y ∈ ⨆ d : ℂ, D.hatTenGr L d := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      intro y hy
      refine Submodule.iSup_induction (fun e : ℂ => L.grading e)
        (motive := fun y => st V D.gen₂ w ⊗ₜ[ℂ] y ∈ ⨆ d : ℂ, D.hatTenGr L d) hy ?_ ?_ ?_
      · intro e y hy
        exact Submodule.mem_iSup_of_mem (((wwt w : ℕ) : ℂ) + e)
          (Submodule.subset_span ⟨w, e, y, hy, rfl, rfl⟩)
      · rw [TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      · intro y y' h h'
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ h h'
    | zero =>
      intro y _
      rw [TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
    | add p q _ _ hp hq =>
      intro y hy
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ (hp y hy) (hq y hy)
    | smul c p _ hp =>
      intro y hy
      rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ c (hp y hy)
  exact key x hx' y hy

/-- **The Miura map of the first factor takes the part of weight `d` of the span to the weight
`d`** of the bosons tensored with the second factor. -/
theorem Data.miuraTen_hatTenGr {d : ℂ} {w : A ⊗[ℂ] B} (hw : w ∈ D.hatTenGr L d) :
    D.miuraTen B hF w ∈ (TensorVA.tensorSVA (FV (ℓ + N - 1) hα N) L hFV hL hgF).grading d := by
  have key : ∀ w ∈ D.hatTenGr L d, D.miuraTen B hF w ∈
      (TensorVA.tensorSVA (FV (ℓ + N - 1) hα N) L hFV hL hgF).grading d := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, e, y, hy, rfl, rfl⟩ := hv
      rw [D.miuraTen_tmul]
      exact tmul_mem_tenGrading_add _ L
        (mem_FV_grading _ hα (D.miura_st_mem_gradingWN hF w)) hy
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add p q _ _ hp hq =>
      rw [map_add]
      exact Submodule.add_mem _ hp hq
    | smul c p _ hp =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hp
  exact key w hw

include hF hJ hb in
/-- **A closed vector of a conformal weight** differs by an exact vector from a vector of the
part of that weight of the span of the hatted monomials with coefficients. -/
theorem Data.closed_decomp_grading {d : ℂ} {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0)
    (hd : z ∈ (TensorVA.tensorSVA V L hV hL hg).grading d) :
    ∃ w ∈ D.hatTenGr L d,
      ∃ y, z - w = (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y := by
  classical
  obtain ⟨w, hw, -, y, e⟩ := Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz
  have hJ' := Data.tensorRight_J_mem_grading V L hV hL hg D HL ℓ' b b_even b_b hJ hb
  -- the part of the other weights
  let R : Submodule ℂ (A ⊗[ℂ] B) :=
    ⨆ (e : ℂ) (_ : e ≠ d), (TensorVA.tensorSVA V L hV hL hg).grading e
  have hR : ∀ {e : ℂ} {x : A ⊗[ℂ] B}, e ≠ d →
      x ∈ (TensorVA.tensorSVA V L hV hL hg).grading e → x ∈ R := fun he hx =>
    Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem he hx)
  -- `w` is a vector of the part of weight `d` plus a vector of the other weights
  have hw' : ∃ w₀ ∈ D.hatTenGr L d, w - w₀ ∈ R := by
    have h := Data.hatTen_le_iSup V L D hw
    refine Submodule.iSup_induction (fun e : ℂ => D.hatTenGr L e)
      (motive := fun w => ∃ w₀ ∈ D.hatTenGr L d, w - w₀ ∈ R) h ?_ ?_ ?_
    · intro e x hx
      by_cases he : e = d
      · subst he
        exact ⟨x, hx, by rw [sub_self]; exact Submodule.zero_mem _⟩
      · exact ⟨0, Submodule.zero_mem _, by
          rw [sub_zero]
          exact hR he (Data.hatTenGr_le_grading V L hV hL hg D hJ e hx)⟩
    · exact ⟨0, Submodule.zero_mem _, by rw [sub_self]; exact Submodule.zero_mem _⟩
    · rintro x x' ⟨a, ha, ha'⟩ ⟨a', ha2, ha2'⟩
      exact ⟨a + a', Submodule.add_mem _ ha ha2, by
        rw [show x + x' - (a + a') = (x - a) + (x' - a') by abel]
        exact Submodule.add_mem _ ha' ha2'⟩
  -- the same for the differential of `y`
  have hy' : ∃ y₀ ∈ (TensorVA.tensorSVA V L hV hL hg).grading d,
      (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y -
        (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y₀ ∈ R := by
    have h : y ∈ ⨆ e : ℂ, (TensorVA.tensorSVA V L hV hL hg).grading e := by
      rw [(TensorVA.tensorSVA V L hV hL hg).isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (fun e : ℂ => (TensorVA.tensorSVA V L hV hL hg).grading e)
      (motive := fun y => ∃ y₀ ∈ (TensorVA.tensorSVA V L hV hL hg).grading d,
        (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y -
          (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y₀ ∈ R) h ?_ ?_ ?_
    · intro e x hx
      by_cases he : e = d
      · subst he
        exact ⟨x, hx, by rw [sub_self]; exact Submodule.zero_mem _⟩
      · exact ⟨0, Submodule.zero_mem _, by
          rw [map_zero, sub_zero]
          exact hR he ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q_zero_mem_grading
            hJ' hx)⟩
    · exact ⟨0, Submodule.zero_mem _, by rw [sub_self]; exact Submodule.zero_mem _⟩
    · rintro x x' ⟨a, ha, ha'⟩ ⟨a', ha2, ha2'⟩
      exact ⟨a + a', Submodule.add_mem _ ha ha2, by
        rw [map_add, map_add, show
          (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 x +
            (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 x' -
            ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 a +
              (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 a') =
          ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 x -
            (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 a) +
          ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 x' -
            (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 a') by abel]
        exact Submodule.add_mem _ ha' ha2'⟩
  obtain ⟨w₀, hw₀, hwR⟩ := hw'
  obtain ⟨y₀, hy₀, hyR⟩ := hy'
  refine ⟨w₀, hw₀, y₀, ?_⟩
  -- the difference has weight `d` and lies in the part of the other weights
  have hdiff : z - w₀ - (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y₀ ∈
      (TensorVA.tensorSVA V L hV hL hg).grading d :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hd
      (Data.hatTenGr_le_grading V L hV hL hg D hJ d hw₀))
      ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q_zero_mem_grading hJ' hy₀)
  have hdiffR : z - w₀ - (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y₀ ∈ R := by
    have e' : z - w₀ - (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y₀ =
        (w - w₀) + ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y -
          (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 y₀) := by
      rw [← e]
      abel
    rw [e']
    exact Submodule.add_mem _ hwR hyR
  have hindep := (TensorVA.tensorSVA V L hV hL hg).isInternal.submodule_iSupIndep d
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp hindep _ hdiff hdiffR)

include hJ hb in
/-- **The Miura map on the closed vectors preserves the conformal weights.** -/
theorem Data.cohMiura_mem_grading {d : ℂ} {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0)
    (hd : z ∈ (TensorVA.tensorSVA V L hV hL hg).grading d) :
    Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z ∈
      (TensorVA.tensorSVA (FV (ℓ + N - 1) hα N) L hFV hL hgF).grading d := by
  obtain ⟨w, hw, y, e⟩ :=
    Data.closed_decomp_grading V L hV hL hg D HL ℓ' b b_even b_b hF hJ hb hz hd
  rw [Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz
    (Data.hatTenGr_le_hatTen V L D hF d hw) ⟨y, e⟩]
  exact Data.miuraTen_hatTenGr V L hL D hF hα hFV hgF hw

end

end VOA.DSSln
