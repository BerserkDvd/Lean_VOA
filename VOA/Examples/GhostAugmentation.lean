/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedCoefficients

/-!
# Exact vectors without ghosts

Let `V` and `L` be vertex algebras with currents of `𝔰𝔩_N`, `V` even, and let `G` be the Fock space
of the ghosts, one pair for every positive root.  The complex `V ⊗ G ⊗ L` of the diagonal currents
contains `V ⊗ L`, as the vectors without ghosts (`Examples.DSSlnTensorInvariants`).

**Theorem** (`DSSln.mem_upperImage_of_exact`).  A vector of `V ⊗ L` that is exact in the complex,
for the zero character, is a sum of vectors `x₍ₘ₎u` with `m < 0`, for the diagonal currents `x` of
the strictly upper triangular matrices.

The proof uses the *augmentation* of the ghosts, a linear form on `G` that is one on the vacuum and
vanishes on the images of all creation modes (`ComplexFermion.exists_augmentation`).  The
contraction with this form is a projection of the complex to `V ⊗ L` (`DSSln.dropGhosts`).  The
differential is the zero mode of a sum of normally ordered products `c^{rs}J_{rs}` and `c c b`;
under the contraction only the terms with a creation mode of a current survive
(`DSSln.Data.map_Q_zero_mem`).

## Main declarations

* `Ghost.augment`, `formTen`, **`ComplexFermion.exists_augmentation`**.
* `DSSln.modesInto`, `DSSln.Data.map_Q_zero_mem`.
* `DSSln.dropGhosts`, `DSSln.upperImage`, `DSSln.Gh_insertMid`,
  **`DSSln.mem_upperImage_of_exact`**.
-/

namespace VOA

open Sl2SemiInfinite
open Module (End)
open scoped TensorProduct

noncomputable section

/-! ## §1  The augmentation of the ghosts -/

/-- The augmentation of the exterior algebra on the creation modes of one pair of ghosts. -/
def Ghost.augment : SympFerm.FockSF →ₐ[ℂ] ℂ :=
  CliffordAlgebra.lift SympFerm.QSF ⟨0, fun m => by simp⟩

theorem Ghost.augment_creBase (p : ℕ × Fin 2) (x : SympFerm.FockSF) :
    Ghost.augment (SympFerm.creBase p x) = 0 := by
  have h : SympFerm.creBase p x =
      CliffordAlgebra.ι SympFerm.QSF (Finsupp.single p (1 : ℂ)) * x := rfl
  rw [h, map_mul, Ghost.augment, CliffordAlgebra.lift_ι_apply, LinearMap.zero_apply, zero_mul]

section Tensor

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B) (hV : TensorVA.ParityCompatible V)
  (hL : TensorVA.ParityCompatible L) (hg : TensorVA.TensorGradingHyp V L) (β₀ : A →ₗ[ℂ] ℂ)
  (β : B →ₗ[ℂ] ℂ)

/-- The product of two linear forms. -/
def formTen : A ⊗[ℂ] B →ₗ[ℂ] ℂ := (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map β₀ β

theorem formTen_tmul (x : A) (y : B) : formTen β₀ β (x ⊗ₜ[ℂ] y) = β₀ x * β y := by
  rw [formTen, LinearMap.comp_apply, TensorProduct.map_tmul]
  exact TensorProduct.lid_tmul _ _

theorem formTen_left {u : A} {m : ℤ} (h : ∀ x, β₀ (mode (V.Y u) m x) = 0) (z : A ⊗[ℂ] B) :
    formTen β₀ β (mode ((TensorVA.tensorSVA V L hV hL hg).Y (u ⊗ₜ[ℂ] L.vacuum)) m z) = 0 := by
  induction z with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_zero]
  | tmul x y => rw [TensorVA.mode_left_tmul, formTen_tmul, h, zero_mul]

theorem formTen_right {u : B} (hu : u ∈ L.parity 1) {m : ℤ} (h : ∀ y, β (mode (L.Y u) m y) = 0)
    (z : A ⊗[ℂ] B) :
    formTen β₀ β (mode ((TensorVA.tensorSVA V L hV hL hg).Y (V.vacuum ⊗ₜ[ℂ] u)) m z) = 0 := by
  induction z with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_zero]
  | tmul x y =>
    have key : ∀ (q : ZMod 2) (x : A), x ∈ V.parity q →
        formTen β₀ β (mode ((TensorVA.tensorSVA V L hV hL hg).Y (V.vacuum ⊗ₜ[ℂ] u)) m
          (x ⊗ₜ[ℂ] y)) = 0 := fun q x hx => by
      have e : mode ((TensorVA.tensorSVA V L hV hL hg).Y (V.vacuum ⊗ₜ[ℂ] u)) m (x ⊗ₜ[ℂ] y) =
          koszul 1 q • (x ⊗ₜ[ℂ] mode (L.Y u) m y) := tenY_right_unit_parity V L hu hx y (-m - 1)
      rw [e, map_smul, formTen_tmul, h, mul_zero, smul_zero]
    obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := (BRST.parGrading V).exists_parity_decomp x
    rw [TensorProduct.add_tmul, map_add, map_add, key 0 x₀ h₀, key 1 x₁ h₁, add_zero]

end Tensor

/-- **The augmentation of the Fock space of the ghosts**: a linear form that is one on the vacuum
and vanishes on the images of the creation modes. -/
theorem ComplexFermion.exists_augmentation : ∀ n : ℕ, ∃ β : (ComplexFermion.fock n).V →ₗ[ℂ] ℂ,
    β (ComplexFermion.fock n).W.vacuum = 1 ∧ ∀ (i : Fin (n + 1)) (a : Fin 2) (m : ℤ), m < 0 →
      ∀ x, β (mode ((ComplexFermion.fock n).W.Y ((ComplexFermion.fock n).fields.gen i a)) m x) = 0
  | 0 => by
    refine ⟨Ghost.augment.toLinearMap, map_one Ghost.augment, fun i a m hm x => ?_⟩
    change Ghost.augment (Ghost.YGh (SympFerm.stWordSF [((0, a) : ℕ × Fin 2)]) (-m - 1) x) = 0
    rw [Ghost.YGh_word, ghostWord_single_field, Ghost.ghField, ite_eq_left (by omega)]
    exact Ghost.augment_creBase _ _
  | n + 1 => by
    obtain ⟨β₀, h1, h2⟩ := ComplexFermion.exists_augmentation 0
    obtain ⟨β, h3, h4⟩ := ComplexFermion.exists_augmentation n
    refine ⟨formTen β₀ β, ?_, fun i a m hm x => ?_⟩
    · exact (formTen_tmul β₀ β _ _).trans ((congrArg₂ (· * ·) h1 h3).trans (one_mul 1))
    · cases i using Fin.cases with
      | zero =>
        exact formTen_left (ComplexFermion.fock 0).W (ComplexFermion.fock n).W
          (ComplexFermion.fock 0).compatible (ComplexFermion.fock n).compatible
          (DSMor.tensorGradingHyp_of_natSupported _ _ (ComplexFermion.fock 0).supported
            (ComplexFermion.fock n).supported) β₀ β (fun x => h2 0 a m hm x) x
      | succ i =>
        exact formTen_right (ComplexFermion.fock 0).W (ComplexFermion.fock n).W
          (ComplexFermion.fock 0).compatible (ComplexFermion.fock n).compatible
          (DSMor.tensorGradingHyp_of_natSupported _ _ (ComplexFermion.fock 0).supported
            (ComplexFermion.fock n).supported) β₀ β ((ComplexFermion.fock n).fields.odd i a)
          (fun y => h4 i a m hm y) x

/-! ## §2  The values of the differential -/

namespace DSSln

open NPCalc
open Finset (range)

variable {N : ℕ} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M}
  (D : Data W N ℓ) {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (π : M →ₗ[ℂ] Y) (P : Submodule ℂ Y)

/-- The states whose modes of index at most `m` have values in `P` under `π`. -/
def modesInto (W : SuperVertexAlgebra M) (m : ℤ) : Submodule ℂ M where
  carrier := {a | ∀ n : ℤ, n ≤ m → ∀ x, π (mode (W.Y a) n x) ∈ P}
  zero_mem' n _ x := by
    rw [map_zero, mode_zero, LinearMap.zero_apply, map_zero]
    exact P.zero_mem
  add_mem' ha hb n hn x := by
    rw [map_add, mode_add, LinearMap.add_apply, map_add]
    exact P.add_mem (ha n hn x) (hb n hn x)
  smul_mem' c a ha n hn x := by
    rw [map_smul, mode_smul, LinearMap.smul_apply, map_smul]
    exact P.smul_mem c (ha n hn x)

variable {π P}

theorem modesInto_mono {m m' : ℤ} (h : m' ≤ m) : modesInto π P W m ≤ modesInto π P W m' :=
  fun _ ha n hn => ha n (hn.trans h)

/-- The product `a₍₋₁₎b` of two states. -/
theorem modesInto_nprod (H : TranslationCovariant W) {p q : ZMod 2} {a b : M}
    (hp : a ∈ W.parity p) (hq : b ∈ W.parity q) (ha : a ∈ modesInto π P W (-1)) {m : ℤ}
    (hb : b ∈ modesInto π P W m) : mode (W.Y a) (-1) b ∈ modesInto π P W (m + 1) := by
  intro n hn x
  obtain ⟨N₁, h₁⟩ := W.regularity b x
  obtain ⟨N₂, h₂⟩ := W.regularity a x
  rw [NPCalc.nprod_apply H hp hq n x (max (N₁ - n).toNat N₂.toNat) (max (N₁ - n).toNat N₂.toNat)
    (fun j hj => h₁ _ (by omega)) fun j hj => h₂ _ (by omega), map_add, map_smul, map_sum, map_sum]
  exact P.add_mem (P.sum_mem fun j _ => ha _ (by omega) _)
    (P.smul_mem _ (P.sum_mem fun j _ => hb _ (by omega) _))

/-- **The values of the differential of the zero character** under a linear map that takes the
images of the creation modes of the ghosts and of the currents of the strictly upper triangular
matrices to a subspace. -/
theorem Data.map_Q_zero_mem (hb : ∀ r s, D.b r s ∈ modesInto π P W (-1))
    (hc : ∀ r s, D.c r s ∈ modesInto π P W (-1))
    (hJ : ∀ r s, r < s → D.J r s ∈ modesInto π P W (-1)) (x : M) : π (D.Q 0 x) ∈ P := by
  have key : D.q 0 ∈ modesInto π P W 0 := by
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_)
      (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.sum_mem _
        fun k _ => ?_)
    · by_cases hrs : r < s
      · have h1 : D.Jchi 0 r s = D.J r s := by
          rw [Data.Jchi, chi, ite_self, zero_smul, add_zero]
        rw [h1]
        exact modesInto_nprod D.H (D.J_even r s) (D.c_odd r s) (hJ r s hrs) (hc r s)
      · rw [D.c_of_not_lt hrs, map_zero]
        exact Submodule.zero_mem _
    · refine modesInto_mono (by norm_num : (0 : ℤ) ≤ 0 + 1) ?_
      have h1 : D.C j k (D.b i k) ∈ W.parity 0 := by
        have h2 := W.parity_mode _ (D.c_odd j k) _ (D.b_odd i k) (-1)
        rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h2
      exact modesInto_nprod D.H (D.c_odd i j) h1 (hc i j)
        (modesInto_nprod D.H (D.c_odd j k) (D.b_odd i k) (hc j k) (hb i k))
  exact key 0 le_rfl x

/-! ## §3  Exact vectors without ghosts -/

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
  (F : ComplexFermion.Family ι G) (e : Root N ≃ ι)
  (j : Fin N → Fin N → A) (j_even : ∀ r s, j r s ∈ V.parity 0)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (V.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • V.vacuum else 0)
  (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → C) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)
  {β : B →ₗ[ℂ] ℂ} (h1 : β G.vacuum = 1)
  (hβ : ∀ (i : ι) (a : Fin 2) (m : ℤ), m < 0 → ∀ x, β (mode (G.Y (F.gen i a)) m x) = 0)

/-- The contraction of the ghosts with a linear form. -/
def dropGhosts (A C : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    (β : B →ₗ[ℂ] ℂ) : (A ⊗[ℂ] B) ⊗[ℂ] C →ₗ[ℂ] A ⊗[ℂ] C :=
  ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ β.lTensor A).rTensor C

theorem dropGhosts_tmul (x : A) (g : B) (y : C) :
    dropGhosts A C β ((x ⊗ₜ[ℂ] g) ⊗ₜ[ℂ] y) = β g • (x ⊗ₜ[ℂ] y) := by
  rw [dropGhosts, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    TensorProduct.smul_tmul']
  exact congrArg (· ⊗ₜ[ℂ] y) (TensorProduct.rid_tmul _ _)

include h1 in
theorem dropGhosts_insertMid (u : A ⊗[ℂ] C) :
    dropGhosts A C β (insertMid A C G.vacuum u) = u := by
  induction u with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul x y => rw [insertMid_tmul, dropGhosts_tmul, h1, one_smul]

/-- **The sum of the images of the creation modes** of the diagonal currents of the strictly upper
triangular matrices. -/
def upperImage : Submodule ℂ (A ⊗[ℂ] C) :=
  ⨆ (r : Fin N) (s : Fin N) (_ : r < s) (m : ℤ) (_ : m < 0),
    LinearMap.range (diagMode V L j b r s m)

theorem diagMode_mem_upperImage {r s : Fin N} (hrs : r < s) {m : ℤ} (hm : m < 0) (u : A ⊗[ℂ] C) :
    diagMode V L j b r s m u ∈ upperImage V L j b :=
  Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hrs
    (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm ⟨u, rfl⟩))))

theorem upperImage_le {P : Submodule ℂ (A ⊗[ℂ] C)}
    (h : ∀ r s, r < s → ∀ m : ℤ, m < 0 → ∀ u, diagMode V L j b r s m u ∈ P) :
    upperImage V L j b ≤ P :=
  iSup_le fun r => iSup_le fun s => iSup_le fun hrs => iSup_le fun m => iSup_le fun hm => by
    rintro _ ⟨u, rfl⟩
    exact h r s hrs m hm u

/-- **The ghost number of a vector without ghosts** is zero. -/
theorem Gh_insertMid (hev : ∀ x : A, x ∈ V.parity 0) (u : A ⊗[ℂ] C) :
    (Data.tensorRight (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg'
      (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j) HL ℓ' b b_even b_b).Gh
        (insertMid A C G.vacuum u) = 0 := by
  have hg0 : (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).g ∈ rightSpan V B := by
    rw [Data.g]
    refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
    refine mode_mem_rightSpan V G hV hG hg ?_ ?_ (-1)
    · rw [Data.ofTensor_b]
      exact tmul_mem_rightSpan V _
    · rw [Data.ofTensor_c]
      exact tmul_mem_rightSpan V _
  induction u with
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | tmul x y =>
    rw [insertMid_tmul, Data.tensorRight_Gh_tmul, Data.Gh_apply,
      mode_rightSpan_tmul_vacuum V G hV hG hg hg0 (hev x) le_rfl, neg_zero, TensorProduct.zero_tmul]

include h1 hβ in
/-- **A vector without ghosts that is exact for the zero character** is in the sum of the images of
the creation modes of the diagonal currents of the strictly upper triangular matrices. -/
theorem mem_upperImage_of_exact (hev : ∀ x : A, x ∈ V.parity 0) {u : A ⊗[ℂ] C}
    {y : (A ⊗[ℂ] B) ⊗[ℂ] C} (h : insertMid A C G.vacuum u =
      (Data.tensorRight (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg'
        (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j) HL ℓ' b b_even b_b).Q 0 y) :
    u ∈ upperImage V L j b := by
  have hgen : ∀ (i : ι) (a : Fin 2) (n : ℤ), n < 0 → ∀ z : (A ⊗[ℂ] B) ⊗[ℂ] C,
      dropGhosts A C β (mode ((TensorVA.tensorSVA (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg').Y
        ((V.vacuum ⊗ₜ[ℂ] F.gen i a) ⊗ₜ[ℂ] L.vacuum)) n z) = 0 := by
    intro i a n hn z
    induction z with
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', add_zero]
    | tmul x y =>
      rw [TensorVA.mode_left_tmul]
      induction x with
      | add x x' hx hx' => rw [map_add, TensorProduct.add_tmul, map_add, hx, hx', add_zero]
      | tmul x g =>
        rw [mode_right_tmul_of_even_left V G hV hG hg _ _ (hev x), dropGhosts_tmul, hβ i a n hn,
          zero_smul]
  have hz : ∀ (x : (A ⊗[ℂ] B) ⊗[ℂ] C), (∀ (n : ℤ), n < 0 → ∀ z : (A ⊗[ℂ] B) ⊗[ℂ] C,
      dropGhosts A C β (mode ((TensorVA.tensorSVA (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg').Y
        x) n z) = 0) → x ∈ modesInto (dropGhosts A C β) (upperImage V L j b)
          (TensorVA.tensorSVA (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg') (-1) :=
    fun x hx n hn z => by
      rw [hx n (by omega) z]
      exact Submodule.zero_mem _
  have h2 := Data.map_Q_zero_mem (Data.tensorRight (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg'
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j) HL ℓ' b b_even b_b)
    (π := dropGhosts A C β) (P := upperImage V L j b) (fun r s => ?_) (fun r s => ?_)
    (fun r s hrs n hn z => ?_) y
  · rwa [← h, dropGhosts_insertMid G h1] at h2
  · by_cases hrs : r < s
    · rw [Data.b_of_lt _ hrs]
      exact hz _ (hgen _ _)
    · rw [Data.b_of_not_lt _ hrs]
      exact Submodule.zero_mem _
  · by_cases hrs : r < s
    · rw [Data.c_of_lt _ hrs]
      exact hz _ (hgen _ _)
    · rw [Data.c_of_not_lt _ hrs]
      exact Submodule.zero_mem _
  · have h3 : ∀ z : (A ⊗[ℂ] B) ⊗[ℂ] C, dropGhosts A C β (mode ((TensorVA.tensorSVA
        (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg').Y ((Data.tensorRight
          (TensorVA.tensorSVA V G hV hG hg) L hVG hL hg' (Data.ofTensor V G hV hG hg HV F e ℓ j
            j_even j_j) HL ℓ' b b_even b_b).J r s)) n z) =
              diagMode V L j b r s n (dropGhosts A C β z) := by
      intro z
      induction z with
      | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
      | tmul x y =>
        induction x with
        | add x x' hx hx' =>
          rw [TensorProduct.add_tmul, map_add, map_add, hx, hx', map_add, map_add]
        | tmul x g =>
          rw [Data.tensorRight_J, map_add, mode_add, LinearMap.add_apply, Data.ofTensor_J,
            TensorVA.mode_left_tmul, TensorVA.mode_left_tmul,
            mode_right_tmul_even' _ L hVG hL hg' (b_even r s), map_add, dropGhosts_tmul,
            dropGhosts_tmul, dropGhosts_tmul, map_smul, diagMode_tmul, smul_add]
    rw [h3]
    exact diagMode_mem_upperImage V L j b hrs (by omega) _

end Second

end DSSln

end

end VOA
