/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnTensorMiura

/-!
# Invariants of the diagonal currents in the complex with a second factor

Let `V` be an even vertex algebra with currents `j_rs` of `𝔰𝔩_N`, `G` a vertex algebra of
ghosts, and `L` a vertex algebra with currents `b_rs` of `𝔰𝔩_N`.  The complex of `𝔰𝔩_N` on
`V ⊗ G` (`Examples.DSSlnTensor`), tensored with `L` (`Examples.DSSlnTensorRight`), is the
complex of the semi-infinite cohomology of the diagonal currents `j_rs ⊗ 𝟙 + 𝟙 ⊗ b_rs` of
`V ⊗ L`.  This file embeds `V ⊗ L` in it, `x ⊗ y ↦ (x ⊗ 𝟙) ⊗ y` (`insertMid`), and computes
on the image:

* the differential of the zero character: it is the sum over the positive roots `(r, s)` and
  over `m` of the mode `m` of the diagonal current of `(r, s)` followed by the insertion of
  the ghost state `c^rs₍₋ₘ₋₁₎𝟙`, which vanishes for `m < 0` (`Q_insertMid`).  So a vector
  killed by the nonnegative modes of the diagonal currents of the strictly upper triangular
  matrices is closed (`Q_insertMid_eq_zero`);
* the nonnegative modes of the hatted currents: they are the modes of the diagonal currents
  (`Jhat_mode_insertMid`).

The embedding preserves the products (`insertMid_mode`).

## Main declarations

* `DSSln.mode_tmul_of_even_left` — the modes of `a ⊗ b` on `x ⊗ y`, for an even `x`.
* `DSSln.Data.ofTensor_Q_tmul_vacuum`, `ofTensor_Jhat_mode_tmul_vacuum` — the complex of
  `V ⊗ G` on the vectors without ghosts.
* `DSSln.insertMid`, `diagMode`, `Q_insertMid`, **`Q_insertMid_eq_zero`**,
  **`Jhat_mode_insertMid`**, `insertMid_mode`.
-/

namespace VOA.DSSln

open Sl2SemiInfinite
open TensorVA (mode_left_tmul mode_right_tmul)
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  Linear algebra -/

section Linear

variable {A B C M : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]

variable (A C) in
/-- The insertion of a vector of a middle factor: `x ⊗ y ↦ (x ⊗ g) ⊗ y`. -/
def insertMid (g : B) : A ⊗[ℂ] C →ₗ[ℂ] (A ⊗[ℂ] B) ⊗[ℂ] C :=
  TensorProduct.map ((TensorProduct.mk ℂ A B).flip g) LinearMap.id

@[simp] theorem insertMid_tmul (g : B) (x : A) (y : C) :
    insertMid A C g (x ⊗ₜ[ℂ] y) = (x ⊗ₜ[ℂ] g) ⊗ₜ[ℂ] y := rfl

theorem insertMid_zero : insertMid A C (0 : B) = 0 := by
  apply TensorProduct.ext'
  intro x y
  rw [insertMid_tmul, TensorProduct.tmul_zero, TensorProduct.zero_tmul, LinearMap.zero_apply]

/-- A linear map that is, on the pure tensors, a finite sum of pointwise finite sums of linear
maps, is that sum on every vector. -/
theorem eq_sum_finsum_of_tmul {κ ι : Type*} [Fintype κ] (f : A ⊗[ℂ] C →ₗ[ℂ] M)
    (T : κ → ι → A ⊗[ℂ] C →ₗ[ℂ] M)
    (hfin : ∀ c x y, (Function.support fun i => T c i (x ⊗ₜ[ℂ] y)).Finite)
    (h : ∀ x y, f (x ⊗ₜ[ℂ] y) = ∑ c, ∑ᶠ i, T c i (x ⊗ₜ[ℂ] y)) (u : A ⊗[ℂ] C) :
    (∀ c, (Function.support fun i => T c i u).Finite) ∧ f u = ∑ c, ∑ᶠ i, T c i u := by
  induction u with
  | tmul x y => exact ⟨fun c => hfin c x y, h x y⟩
  | add u v hu hv =>
    have hf : ∀ c, (Function.support fun i => T c i (u + v)).Finite := fun c =>
      ((hu.1 c).union (hv.1 c)).subset fun i hi => by
        rw [Function.mem_support, map_add] at hi
        by_contra hc
        rw [Set.mem_union, Function.mem_support, Function.mem_support, not_or, not_not,
          not_not] at hc
        exact hi (by rw [hc.1, hc.2, add_zero])
    refine ⟨hf, ?_⟩
    rw [map_add, hu.2, hv.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← finsum_add_distrib (hu.1 c) (hv.1 c)]
    exact finsum_congr fun i => (map_add _ _ _).symm

end Linear

/-! ## §2  Modes on pure tensors with an even first factor -/

section Modes

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (G : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hG : TensorVA.ParityCompatible G)
  (hg : TensorVA.TensorGradingHyp V G)

theorem finite_support_mode_tmul_add (a x : A) (b y : B) (n : ℤ) :
    (Function.support fun m : ℤ =>
      mode (V.Y a) (-m - 1) x ⊗ₜ[ℂ] mode (G.Y b) (n + m) y).Finite := by
  obtain ⟨K₁, h₁⟩ := V.regularity a x
  obtain ⟨K₂, h₂⟩ := G.regularity b y
  refine (Set.finite_Ioo (-K₁ - 1) (K₂ - n)).subset fun m hm => ?_
  rw [Function.mem_support] at hm
  constructor
  · by_contra h
    exact hm (by rw [h₁ (-m - 1) (by omega), TensorProduct.zero_tmul])
  · by_contra h
    exact hm (by rw [h₂ (n + m) (by omega), TensorProduct.tmul_zero])

/-- **The modes of `a ⊗ b` on a pure tensor with an even first factor.** -/
theorem mode_tmul_of_even_left (a : A) (b : B) (n : ℤ) {x : A} (hx : x ∈ V.parity 0) (y : B) :
    mode ((TensorVA.tensorSVA V G hV hG hg).Y (a ⊗ₜ[ℂ] b)) n (x ⊗ₜ[ℂ] y) =
      ∑ᶠ m : ℤ, mode (V.Y a) (-m - 1) x ⊗ₜ[ℂ] mode (G.Y b) (n + m) y := by
  rw [mode_apply]
  have h := TensorVA.tenY_tmul_apply V G a b (-n - 1) (x ⊗ₜ[ℂ] y)
  rw [TensorVA.kappaTen_tmul, (TensorVA.parGr V).koszulOp_homog 1 hx, koszul_zero_right,
    one_smul, sub_self, map_zero, add_zero, ← two_smul ℂ (x ⊗ₜ[ℂ] y), map_smul, smul_smul,
    inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul, TensorVA.rawCoeff_tmul] at h
  refine h.trans (finsum_congr fun m => ?_)
  rw [mode_apply, mode_apply, show -(-m - 1) - 1 = m by ring,
    show -(n + m) - 1 = -n - 1 - m by ring]

/-- The modes of a state of the second factor on a pure tensor with an even first factor. -/
theorem mode_right_tmul_of_even_left (b : B) (n : ℤ) {x : A} (hx : x ∈ V.parity 0) (y : B) :
    mode ((TensorVA.tensorSVA V G hV hG hg).Y (V.vacuum ⊗ₜ[ℂ] b)) n (x ⊗ₜ[ℂ] y) =
      x ⊗ₜ[ℂ] mode (G.Y b) n y := by
  rw [mode_tmul_of_even_left V G hV hG hg V.vacuum b n hx, finsum_eq_single _ (0 : ℤ)]
  · rw [NPCalc.vacuum_mode, ite_eq_left (by norm_num), add_zero]
  · intro m hm
    rw [NPCalc.vacuum_mode, ite_eq_right (by omega), TensorProduct.zero_tmul]

/-- The states `𝟙 ⊗ g` of a tensor product. -/
def rightSpan {A : Type*} [AddCommGroup A] [Module ℂ A] (V : SuperVertexAlgebra A) (B : Type*)
    [AddCommGroup B] [Module ℂ B] : Submodule ℂ (A ⊗[ℂ] B) :=
  LinearMap.range (TensorProduct.mk ℂ A B V.vacuum)

theorem tmul_mem_rightSpan (g : B) : V.vacuum ⊗ₜ[ℂ] g ∈ rightSpan V B := ⟨g, rfl⟩

theorem mode_mem_rightSpan {a z : A ⊗[ℂ] B} (ha : a ∈ rightSpan V B) (hz : z ∈ rightSpan V B)
    (m : ℤ) : mode ((TensorVA.tensorSVA V G hV hG hg).Y a) m z ∈ rightSpan V B := by
  obtain ⟨g, rfl⟩ := ha
  obtain ⟨g', rfl⟩ := hz
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, mode_right_tmul]
  exact tmul_mem_rightSpan V _

/-- A nonnegative mode of a state `𝟙 ⊗ g` kills the pure tensors `x ⊗ 𝟙` with `x` even. -/
theorem mode_rightSpan_tmul_vacuum {a : A ⊗[ℂ] B} (ha : a ∈ rightSpan V B) {x : A}
    (hx : x ∈ V.parity 0) {m : ℤ} (hm : 0 ≤ m) :
    mode ((TensorVA.tensorSVA V G hV hG hg).Y a) m (x ⊗ₜ[ℂ] G.vacuum) = 0 := by
  obtain ⟨g, rfl⟩ := ha
  rw [TensorProduct.mk_apply, mode_right_tmul_of_even_left V G hV hG hg g m hx,
    (G.creation g).2 m hm, TensorProduct.tmul_zero]

end Modes

/-! ## §3  The complex of `V ⊗ G` on the vectors without ghosts -/

section Ghosts

variable {B : Type*} [AddCommGroup B] [Module ℂ B] {G : SuperVertexAlgebra B} {ι : Type*}
  [DecidableEq ι] (F : ComplexFermion.Family ι G) {N : ℕ} (e : Root N ≃ ι)

/-- The ghost `b_rs` of the second factor; zero unless `r < s`. -/
def ghB (r s : Fin N) : B := if h : r < s then F.gen (e ⟨(r, s), h⟩) 0 else 0

/-- The ghost `c^rs` of the second factor; zero unless `r < s`. -/
def ghC (r s : Fin N) : B := if h : r < s then F.gen (e ⟨(r, s), h⟩) 1 else 0

/-- The state `c^rs₍₋ₘ₋₁₎𝟙` of the ghosts. -/
def ghCState (r s : Fin N) (m : ℤ) : B := mode (G.Y (ghC F e r s)) (-m - 1) G.vacuum

theorem ghCState_of_not_lt {r s : Fin N} (h : ¬ r < s) (m : ℤ) : ghCState F e r s m = 0 := by
  rw [ghCState, ghC, dite_eq_right h, map_zero, mode_zero, LinearMap.zero_apply]

theorem ghCState_of_neg (r s : Fin N) {m : ℤ} (hm : m < 0) : ghCState F e r s m = 0 :=
  (G.creation _).2 _ (by omega)

end Ghosts

section First

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (G : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hG : TensorVA.ParityCompatible G)
  (hg : TensorVA.TensorGradingHyp V G)
  (HV : TranslationCovariant V) {ι : Type*} [DecidableEq ι]
  (F : ComplexFermion.Family ι G) {N : ℕ} (e : Root N ≃ ι) (ℓ : ℂ)
  (j : Fin N → Fin N → A) (j_even : ∀ r s, j r s ∈ V.parity 0)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (V.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • V.vacuum else 0)

theorem Data.ofTensor_b (r s : Fin N) :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).b r s = V.vacuum ⊗ₜ[ℂ] ghB F e r s := by
  by_cases h : r < s
  · rw [Data.b_of_lt _ h, ghB, dite_eq_left h]
    rfl
  · rw [Data.b_of_not_lt _ h, ghB, dite_eq_right h, TensorProduct.tmul_zero]

theorem Data.ofTensor_c (r s : Fin N) :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).c r s = V.vacuum ⊗ₜ[ℂ] ghC F e r s := by
  by_cases h : r < s
  · rw [Data.c_of_lt _ h, ghC, dite_eq_left h]
    rfl
  · rw [Data.c_of_not_lt _ h, ghC, dite_eq_right h, TensorProduct.tmul_zero]

theorem Data.ofTensor_cub_mem :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).cub ∈ rightSpan V B := by
  rw [Data.cub]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun i' _ =>
    Submodule.sum_mem _ fun k _ => ?_
  refine mode_mem_rightSpan V G hV hG hg ?_ (mode_mem_rightSpan V G hV hG hg ?_ ?_ (-1)) (-1)
  · rw [Data.ofTensor_c]
    exact tmul_mem_rightSpan V _
  · rw [Data.ofTensor_c]
    exact tmul_mem_rightSpan V _
  · rw [Data.ofTensor_b]
    exact tmul_mem_rightSpan V _

theorem Data.ofTensor_Gam_mem (r s : Fin N) :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).Gam r s ∈ rightSpan V B := by
  rw [Data.Gam]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => ?_)
    (Submodule.sum_mem _ fun i _ => ?_)
  · refine mode_mem_rightSpan V G hV hG hg ?_ ?_ (-1)
    · rw [Data.ofTensor_b]
      exact tmul_mem_rightSpan V _
    · rw [Data.ofTensor_c]
      exact tmul_mem_rightSpan V _
  · refine mode_mem_rightSpan V G hV hG hg ?_ ?_ (-1)
    · rw [Data.ofTensor_b]
      exact tmul_mem_rightSpan V _
    · rw [Data.ofTensor_c]
      exact tmul_mem_rightSpan V _

/-- **The differential of the zero character on a vector without ghosts**:
`Q (x ⊗ 𝟙) = ∑_{r<s} ∑_m (j_rs)₍ₘ₎ x ⊗ c^rs₍₋ₘ₋₁₎𝟙`. -/
theorem Data.ofTensor_Q_tmul_vacuum {x : A} (hx : x ∈ V.parity 0) :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).Q 0 (x ⊗ₜ[ℂ] G.vacuum) =
      ∑ r, ∑ s, ∑ᶠ m : ℤ, mode (V.Y (j r s)) m x ⊗ₜ[ℂ] ghCState F e r s m := by
  have hq : (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).q 0 =
      (∑ r, ∑ s, j r s ⊗ₜ[ℂ] ghC F e r s) -
        (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).cub := by
    rw [Data.q]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Data.Jchi, Data.chi_zero, zero_smul, add_zero, Data.ofTensor_c, Data.ofTensor_J,
      mode_left_tmul, (V.creation _).1]
  have h1 : (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).Q 0 (x ⊗ₜ[ℂ] G.vacuum) =
      mode ((TensorVA.tensorSVA V G hV hG hg).Y
        ((Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).q 0)) 0 (x ⊗ₜ[ℂ] G.vacuum) := rfl
  rw [h1, hq, map_sub, mode_sub, LinearMap.sub_apply,
    mode_rightSpan_tmul_vacuum V G hV hG hg
      (Data.ofTensor_cub_mem V G hV hG hg HV F e ℓ j j_even j_j) hx le_rfl,
    sub_zero, NPCalc.mode_Y_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [NPCalc.mode_Y_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mode_tmul_of_even_left V G hV hG hg _ _ 0 hx]
  refine Eq.trans (finsum_congr fun m => ?_)
    (finsum_comp_equiv ((Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ)))
      (f := fun m : ℤ => mode (V.Y (j r s)) m x ⊗ₜ[ℂ] ghCState F e r s m))
  change _ = mode (V.Y (j r s)) (-m - 1) x ⊗ₜ[ℂ]
    mode (G.Y (ghC F e r s)) (-(-m - 1) - 1) G.vacuum
  rw [zero_add, show -(-m - 1) - 1 = m by ring]

/-- The modes of the ghosts `c` on a vector without ghosts. -/
theorem Data.ofTensor_c_mode_tmul_vacuum (r s : Fin N) {x : A} (hx : x ∈ V.parity 0) (m : ℤ) :
    mode ((TensorVA.tensorSVA V G hV hG hg).Y
        ((Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).c r s)) (-m - 1)
        (x ⊗ₜ[ℂ] G.vacuum) = x ⊗ₜ[ℂ] ghCState F e r s m := by
  rw [Data.ofTensor_c, mode_right_tmul_of_even_left V G hV hG hg _ _ hx]
  rfl

/-- **The nonnegative modes of the hatted currents on a vector without ghosts** are those of
the currents. -/
theorem Data.ofTensor_Jhat_mode_tmul_vacuum (r s : Fin N) {x : A} (hx : x ∈ V.parity 0)
    {m : ℤ} (hm : 0 ≤ m) :
    mode ((TensorVA.tensorSVA V G hV hG hg).Y
        ((Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).Jhat r s)) m (x ⊗ₜ[ℂ] G.vacuum) =
      mode (V.Y (j r s)) m x ⊗ₜ[ℂ] G.vacuum := by
  rw [Data.Jhat, map_add, mode_add, LinearMap.add_apply, Data.ofTensor_J, mode_left_tmul,
    mode_rightSpan_tmul_vacuum V G hV hG hg
      (Data.ofTensor_Gam_mem V G hV hG hg HV F e ℓ j j_even j_j r s) hx hm, add_zero]

end First

/-! ## §4  The complex with a second factor on the vectors without ghosts -/

section Second

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  (V : SuperVertexAlgebra A) (G : SuperVertexAlgebra B) (L : SuperVertexAlgebra C)
  (hV : TensorVA.ParityCompatible V) (hG : TensorVA.ParityCompatible G)
  (hg : TensorVA.TensorGradingHyp V G)
  (hVG : TensorVA.ParityCompatible (TensorVA.tensorSVA V G hV hG hg))
  (hL : TensorVA.ParityCompatible L)
  (hg' : TensorVA.TensorGradingHyp (TensorVA.tensorSVA V G hV hG hg) L)
  (HV : TranslationCovariant V) {ι : Type*} [DecidableEq ι]
  (F : ComplexFermion.Family ι G) {N : ℕ} (e : Root N ≃ ι) (ℓ : ℂ)
  (j : Fin N → Fin N → A) (j_even : ∀ r s, j r s ∈ V.parity 0)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (V.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • V.vacuum else 0)
  (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → C) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)

/-- A mode of a diagonal current of `V ⊗ L`. -/
def diagMode (r s : Fin N) (m : ℤ) : End ℂ (A ⊗[ℂ] C) :=
  (mode (V.Y (j r s)) m).rTensor C + (mode (L.Y (b r s)) m).lTensor A

theorem diagMode_tmul (r s : Fin N) (m : ℤ) (x : A) (y : C) :
    diagMode V L j b r s m (x ⊗ₜ[ℂ] y) =
      mode (V.Y (j r s)) m x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] mode (L.Y (b r s)) m y := rfl

local notation "D₂" => Data.tensorRight (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg'
  (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j) HL ℓ' b b_even b_b

theorem finite_support_insertMid₁ (r s : Fin N) (x : A) (y : C) :
    (Function.support fun m : ℤ =>
      (mode (V.Y (j r s)) m x ⊗ₜ[ℂ] ghCState F e r s m) ⊗ₜ[ℂ] y).Finite := by
  obtain ⟨K, hK⟩ := V.regularity (j r s) x
  refine (Set.finite_Ico 0 K).subset fun m hm => ?_
  rw [Function.mem_support] at hm
  constructor
  · by_contra h
    exact hm (by rw [ghCState_of_neg F e r s (by omega), TensorProduct.tmul_zero,
      TensorProduct.zero_tmul])
  · by_contra h
    exact hm (by rw [hK m (by omega), TensorProduct.zero_tmul, TensorProduct.zero_tmul])

theorem finite_support_insertMid₂ (r s : Fin N) (x : A) (y : C) :
    (Function.support fun m : ℤ =>
      (x ⊗ₜ[ℂ] ghCState F e r s m) ⊗ₜ[ℂ] mode (L.Y (b r s)) m y).Finite := by
  obtain ⟨K, hK⟩ := L.regularity (b r s) y
  refine (Set.finite_Ico 0 K).subset fun m hm => ?_
  rw [Function.mem_support] at hm
  constructor
  · by_contra h
    exact hm (by rw [ghCState_of_neg F e r s (by omega), TensorProduct.tmul_zero,
      TensorProduct.zero_tmul])
  · by_contra h
    exact hm (by rw [hK m (by omega), TensorProduct.tmul_zero])

/-- The differential of the zero character on a pure tensor without ghosts. -/
theorem Q_insertMid_tmul (hev : ∀ x : A, x ∈ V.parity 0) (x : A) (y : C) :
    (D₂).Q 0 ((x ⊗ₜ[ℂ] G.vacuum) ⊗ₜ[ℂ] y) =
      ∑ r, ∑ s, ∑ᶠ m : ℤ, insertMid A C (ghCState F e r s m)
        (diagMode V L j b r s m (x ⊗ₜ[ℂ] y)) := by
  rw [Data.tensorRight_Q, Data.ofTensor_Q_tmul_vacuum V G hV hG hg HV F e ℓ j j_even j_j (hev x),
    TensorProduct.sum_tmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [TensorProduct.sum_tmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hf0 : (Function.support fun m : ℤ =>
      mode (V.Y (j r s)) m x ⊗ₜ[ℂ] ghCState F e r s m).Finite := by
    obtain ⟨K, hK⟩ := V.regularity (j r s) x
    refine (Set.finite_Ico 0 K).subset fun m hm => ?_
    rw [Function.mem_support] at hm
    constructor
    · by_contra h
      exact hm (by rw [ghCState_of_neg F e r s (by omega), TensorProduct.tmul_zero])
    · by_contra h
      exact hm (by rw [hK m (by omega), TensorProduct.zero_tmul])
  have e1 : (∑ᶠ m : ℤ, mode (V.Y (j r s)) m x ⊗ₜ[ℂ] ghCState F e r s m) ⊗ₜ[ℂ] y =
      ∑ᶠ m : ℤ, (mode (V.Y (j r s)) m x ⊗ₜ[ℂ] ghCState F e r s m) ⊗ₜ[ℂ] y :=
    ((TensorProduct.mk ℂ (A ⊗[ℂ] B) C).flip y).toAddMonoidHom.map_finsum hf0
  have e2 : (∑ᶠ m : ℤ, mode ((TensorVA.tensorSVA V G hV hG hg).Y
        ((Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).c r s)) (-m - 1)
        (x ⊗ₜ[ℂ] G.vacuum) ⊗ₜ[ℂ] mode (L.Y (b r s)) m y) =
      ∑ᶠ m : ℤ, (x ⊗ₜ[ℂ] ghCState F e r s m) ⊗ₜ[ℂ] mode (L.Y (b r s)) m y :=
    finsum_congr fun m => by
      rw [Data.ofTensor_c_mode_tmul_vacuum V G hV hG hg HV F e ℓ j j_even j_j r s (hev x)]
  rw [e1, e2, ← finsum_add_distrib (finite_support_insertMid₁ V G F e j r s x y)
    (finite_support_insertMid₂ G L F e b r s x y)]
  refine finsum_congr fun m => ?_
  rw [diagMode_tmul, map_add, insertMid_tmul, insertMid_tmul]

theorem finite_support_insertMid (r s : Fin N) (x : A) (y : C) :
    (Function.support fun m : ℤ => insertMid A C (ghCState F e r s m)
      (diagMode V L j b r s m (x ⊗ₜ[ℂ] y))).Finite :=
  ((finite_support_insertMid₁ V G F e j r s x y).union
    (finite_support_insertMid₂ G L F e b r s x y)).subset fun m hm => by
      rw [Function.mem_support, diagMode_tmul, map_add, insertMid_tmul, insertMid_tmul] at hm
      by_contra hc
      rw [Set.mem_union, Function.mem_support, Function.mem_support, not_or, not_not,
        not_not] at hc
      exact hm (by rw [hc.1, hc.2, add_zero])

/-- **The differential of the zero character on the vectors without ghosts**: the modes of the
diagonal currents of the positive roots, followed by the insertion of the ghost states
`c^rs₍₋ₘ₋₁₎𝟙`. -/
theorem Q_insertMid (hev : ∀ x : A, x ∈ V.parity 0) (u : A ⊗[ℂ] C) :
    (D₂).Q 0 (insertMid A C G.vacuum u) =
      ∑ r, ∑ s, ∑ᶠ m : ℤ, insertMid A C (ghCState F e r s m) (diagMode V L j b r s m u) := by
  have h := (eq_sum_finsum_of_tmul (κ := Fin N × Fin N) (ι := ℤ)
    (((D₂).Q 0).comp (insertMid A C G.vacuum))
    (fun c m => (insertMid A C (ghCState F e c.1 c.2 m)).comp (diagMode V L j b c.1 c.2 m))
    (fun c x y => finite_support_insertMid V G L F e j b c.1 c.2 x y)
    (fun x y => by
      rw [Fintype.sum_prod_type]
      exact Q_insertMid_tmul V G L hV hG hg hVG hL hg' HV F e ℓ j j_even j_j HL ℓ' b b_even b_b
        hev x y) u).2
  rw [Fintype.sum_prod_type] at h
  exact h

/-- **A vector killed by the nonnegative modes of the diagonal currents of the strictly upper
triangular matrices is closed** for the differential of the zero character. -/
theorem Q_insertMid_eq_zero (hev : ∀ x : A, x ∈ V.parity 0) {u : A ⊗[ℂ] C}
    (hu : ∀ r s : Fin N, r < s → ∀ m : ℤ, 0 ≤ m → diagMode V L j b r s m u = 0) :
    (D₂).Q 0 (insertMid A C G.vacuum u) = 0 := by
  rw [Q_insertMid V G L hV hG hg hVG hL hg' HV F e ℓ j j_even j_j HL ℓ' b b_even b_b hev]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
    finsum_eq_zero_of_forall_eq_zero fun m => ?_
  by_cases hrs : r < s
  · by_cases hm : 0 ≤ m
    · rw [hu r s hrs m hm, map_zero]
    · rw [ghCState_of_neg F e r s (by omega), insertMid_zero, LinearMap.zero_apply]
  · rw [ghCState_of_not_lt F e hrs, insertMid_zero, LinearMap.zero_apply]

/-- **The nonnegative modes of the hatted currents on the vectors without ghosts** are the
modes of the diagonal currents. -/
theorem Jhat_mode_insertMid (hev : ∀ x : A, x ∈ V.parity 0) (r s : Fin N) {m : ℤ} (hm : 0 ≤ m)
    (u : A ⊗[ℂ] C) :
    mode ((TensorVA.tensorSVA (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg').Y ((D₂).Jhat r s))
        m (insertMid A C G.vacuum u) =
      insertMid A C G.vacuum (diagMode V L j b r s m u) := by
  induction u with
  | tmul x y =>
    rw [insertMid_tmul, Data.tensorRight_Jhat_mode,
      Data.ofTensor_Jhat_mode_tmul_vacuum V G hV hG hg HV F e ℓ j j_even j_j r s (hev x) hm,
      diagMode_tmul, map_add, insertMid_tmul, insertMid_tmul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

/-- **The embedding of `V ⊗ L` in the complex preserves the products.** -/
theorem insertMid_mode (hgVL : TensorVA.TensorGradingHyp V L) (hev : ∀ x : A, x ∈ V.parity 0)
    (a u : A ⊗[ℂ] C) (n : ℤ) :
    insertMid A C G.vacuum (mode ((TensorVA.tensorSVA V L hV hL hgVL).Y a) n u) =
      mode ((TensorVA.tensorSVA (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg').Y
        (insertMid A C G.vacuum a)) n (insertMid A C G.vacuum u) := by
  induction a with
  | add a a' ha ha' =>
    rw [map_add, mode_add, LinearMap.add_apply, map_add, ha, ha', map_add, map_add, mode_add,
      LinearMap.add_apply]
  | tmul a₁ a₂ =>
    induction u with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | tmul x y =>
      have hxe : x ⊗ₜ[ℂ] G.vacuum ∈ (TensorVA.tensorSVA V G hV hG hg).parity 0 := by
        apply TensorVA.tmul_mem_tenParity V G (hev x)
        rw [sub_zero]
        exact G.vacuum_parity
      have e1 : insertMid A C G.vacuum
          (∑ᶠ m : ℤ, mode (V.Y a₁) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y a₂) (n + m) y) =
          ∑ᶠ m : ℤ, insertMid A C G.vacuum
            (mode (V.Y a₁) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y a₂) (n + m) y) :=
        (insertMid A C G.vacuum).toAddMonoidHom.map_finsum
          (finite_support_mode_tmul_add V L a₁ x a₂ y n)
      rw [mode_tmul_of_even_left V L hV hL hgVL a₁ a₂ n (hev x) y, e1, insertMid_tmul,
        insertMid_tmul,
        mode_tmul_of_even_left (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg'
          (a₁ ⊗ₜ[ℂ] G.vacuum) a₂ n hxe y]
      refine finsum_congr fun m => ?_
      rw [insertMid_tmul, mode_left_tmul]

end Second

end

end VOA.DSSln
