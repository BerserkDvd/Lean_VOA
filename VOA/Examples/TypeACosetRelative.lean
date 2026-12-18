/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.TypeACosetInvariants
import VOA.Examples.LevelOneRelativeScreening
import VOA.Examples.MiuraScreeningKernel

/-!
# The vectors of the diagonal coset of `𝔰𝔩_N` as polynomials in the relative bosons

For `N = n + 2`, `k + N ≠ 0` and `k + N + 1 ≠ 0`, the Miura image of a vector `u` of the coset
of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` (`Examples.TypeACosetInvariants`) is a polynomial in the relative
bosons of `Examples.LevelOneRelative` on the vacuum:

  `cosetMiura (cosetEmb u) = P(φ')(1 ⊗ 𝟙)`,  `P = cosetPhi u`,

for a unique polynomial `P` without the sum of the bosons (`relOp_cosetPhi`): the image is
killed by the derivatives along the sum of the bosons, because the Miura map takes its values
in the polynomials without it (`sumDerivN_miura`), and by the nonnegative modes of the diagonal
Cartan currents.  The polynomial is killed by the zero modes of the vertex operators of the
simple roots at the parameter `1 + 1/(k + N)` (`vop_cosetPhi`), by the equation of the screening
operators with coefficients and `Examples.LevelOneRelativeScreening`.

## Main declarations

* `DSSln.Data.sumDerivN_miura`, `rTensor_sumDerivN_cohMiura`.
* `HeisenbergN.centred`, `DSSln.relVac`, `relVac_injective`.
* `DSSln.cosetImage`, **`cosetPhi`**, `relOp_cosetPhi`, `cosetPhi_mem_centred`,
  **`vop_cosetPhi`**.
-/

namespace VOA

namespace HeisenbergN

open MvPolynomial Miura

/-- The polynomials without the sum of the bosons: those killed by the derivatives along it. -/
noncomputable def centred (N : ℕ) : Submodule ℂ (FockN N) :=
  ⨅ l, LinearMap.ker (sumDerivN N l : FockN N →ₗ[ℂ] FockN N)

theorem mem_centred {N : ℕ} {P : FockN N} : P ∈ centred N ↔ ∀ l, sumDerivN N l P = 0 := by
  rw [centred, Submodule.mem_iInf]
  rfl

end HeisenbergN

namespace DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  The Miura map takes its values in the polynomials without the sum of the bosons -/

section Centred

variable {N : ℕ}

theorem sum_thetaHd (m : ℕ) : ∑ a : Fin N, thetaHd m a = 0 := by
  simp only [thetaHd]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : t.val < m
  · simp only [ite_eq_left h]
    exact sum_theta_snd t
  · simp only [ite_eq_right h, Finset.sum_const_zero]

theorem sumDerivN_bpoly {θ : Fin N → ℂ} (hθ : ∑ a, θ a = 0) (j l : ℕ) :
    sumDerivN N l (bpoly θ j) = 0 := by
  rw [bpoly, map_sum]
  simp only [Derivation.map_smul, sumDerivN_X]
  rw [← Finset.sum_smul, hθ, zero_smul]

theorem sumDerivN_muState (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) (l : ℕ) :
    sumDerivN N l (muState κ₂ ω) = 0 := by
  rw [muState]
  by_cases h : hatDepth κ₂ ω = 0
  · rw [ite_eq_left h]
    refine Finset.prod_induction _ (fun P : FockN N => sumDerivN N l P = 0) ?_ ?_ ?_
    · intro P Q hP hQ
      rw [Derivation.leibniz, hP, hQ, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro x _
      rw [Derivation.leibniz_pow, sumDerivN_bpoly (sum_thetaHd _), smul_zero, smul_zero]
  · rw [ite_eq_right h, map_zero]

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ) (hF : D.Free)

/-- **The Miura map takes its values in the polynomials without the sum of the bosons.** -/
theorem sumDerivN_miura (s : M) (l : ℕ) : sumDerivN N l (D.miura hF s) = 0 := by
  rw [miura, LinearMap.comp_apply, Module.Basis.constr_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.map_smul, sumDerivN_muState, smul_zero]

end Data

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hL : TensorVA.ParityCompatible L)
  (hg : TensorVA.TensorGradingHyp V L)
  {ℓ : ℂ} (D : Data V N ℓ) (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → B) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)
  (hF : D.Free)

theorem Data.rTensor_sumDerivN_miuraTen (w : A ⊗[ℂ] B) (l : ℕ) :
    (sumDerivN N l : FockN N →ₗ[ℂ] FockN N).rTensor B (D.miuraTen B hF w) = 0 := by
  induction w with
  | add w w' h h' => rw [map_add, map_add, h, h', add_zero]
  | tmul x y =>
    rw [D.miuraTen_tmul, LinearMap.rTensor_tmul]
    change sumDerivN N l (D.miura hF x) ⊗ₜ[ℂ] y = 0
    rw [D.sumDerivN_miura hF, TensorProduct.zero_tmul]

/-- The Miura map on the closed vectors takes its values in the polynomials without the sum of
the bosons, tensored with the second factor. -/
theorem Data.rTensor_sumDerivN_cohMiura (z : A ⊗[ℂ] B) (l : ℕ) :
    (sumDerivN N l : FockN N →ₗ[ℂ] FockN N).rTensor B
      (Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z) = 0 := by
  rw [Data.cohMiura]
  by_cases h : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0
  · rw [dite_eq_left h]
    exact Data.rTensor_sumDerivN_miuraTen V D hF _ l
  · rw [dite_eq_right h, map_zero]

end Centred

/-! ## §2  The polynomial of a vector of the coset -/

variable (n : ℕ) (k : ℂ) (hk : k + (slD n).h ≠ 0)

/-- `L₁(𝔰𝔩_N)` with its currents satisfies the hypotheses of the Cartan counting. -/
theorem l1_cartanModel : CartanModel (l1VOA n) (l1Cur n) :=
  simple_cartan_model

theorem rTensor_sumDerivN_cosetMiura (z : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n)
    (l : ℕ) :
    (sumDerivN (n + 2) l : FockN (n + 2) →ₗ[ℂ] FockN (n + 2)).rTensor (L1Space n)
      (cosetMiura n k hk z) = 0 :=
  Data.rTensor_sumDerivN_cohMiura _ _ _ _ _ _ _ _ _ _ _ _ z l

/-- The modes of the diagonal Cartan currents of `Examples.DSSlnTensorMiura` are those of
`Examples.LevelOneRelative`. -/
theorem diagTen_eq_dgOp (t : Fin (n + 2)) (m : ℤ) :
    Data.diagTen (l1SVA n) (ℓ := k) (l1J n) t m =
      dgOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) t m :=
  congrArg (fun f : End ℂ (L1Space n) =>
      (oscθ (k + ((n + 2 : ℕ) : ℂ)) (theta t) m).rTensor (L1Space n) +
        f.lTensor (FockN (n + 2)))
    (l1_realized n m (proj (unit (t, t))))

/-- The polynomials without the sum of the bosons, in the relative bosons, on the vacuum. -/
def relVac (κ : ℂ) : centred (n + 2) →ₗ[ℂ] FockN (n + 2) ⊗[ℂ] L1Space n :=
  ((relOp κ (l1Cur n)).toLinearMap.flip (1 ⊗ₜ[ℂ] (l1VOA n).vacuum)) ∘ₗ
    (centred (n + 2)).subtype

theorem relVac_apply (κ : ℂ) (P : centred (n + 2)) :
    relVac n κ P = relOp κ (l1Cur n) P.1 (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) := rfl

theorem relVac_injective {κ : ℂ} (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0) :
    Function.Injective (relVac n κ) := by
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  rw [relVac_apply] at hP
  exact Subtype.ext (eq_zero_of_relOp κ (l1Cur n) hκ hκ' (l1_cartanModel n).nonzero
    (fun l i => (l1Cur n).vacuum _ (by omega) _) (mem_centred.mp P.2) hP)

/-- **The Miura image of the vectors of the coset**, as a linear map. -/
def cosetImage : ((universal (slD n) k).tensor (l1Cur n)).invariants →ₗ[ℂ]
    FockN (n + 2) ⊗[ℂ] L1Space n where
  toFun u := cosetMiura n k hk (cosetEmb n k u.1)
  map_add' u v :=
    (congrArg (cosetMiura n k hk) ((cosetEmb n k).map_add u.1 v.1)).trans
      (cosetMiura_add n k hk (cosetEmb_closed n k hk u.2) (cosetEmb_closed n k hk v.2))
  map_smul' c u :=
    (congrArg (cosetMiura n k hk) ((cosetEmb n k).map_smul c u.1)).trans
      (cosetMiura_smul n k hk c (cosetEmb_closed n k hk u.2))

theorem cosetImage_apply (u : ((universal (slD n) k).tensor (l1Cur n)).invariants) :
    cosetImage n k hk u = cosetMiura n k hk (cosetEmb n k u.1) := rfl

variable (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0)

theorem rTensor_sumDerivN_cosetImage
    (u : ((universal (slD n) k).tensor (l1Cur n)).invariants) (l : ℕ) :
    (sumDerivN (n + 1 + 1) l : FockN (n + 1 + 1) →ₗ[ℂ] FockN (n + 1 + 1)).rTensor
      (L1Space n) (cosetImage n k hk u) = 0 :=
  rTensor_sumDerivN_cosetMiura n k hk _ l

theorem dgOp_cosetImage (u : ((universal (slD n) k).tensor (l1Cur n)).invariants)
    (t : Fin (n + 1 + 1)) (m : ℤ) (hm : 0 ≤ m) :
    dgOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) t m (cosetImage n k hk u) = 0 :=
  (congrArg (fun f : End ℂ (FockN (n + 2) ⊗[ℂ] L1Space n) => f (cosetImage n k hk u))
    (diagTen_eq_dgOp n k t m)).symm.trans (diagTen_cosetEmb n k hk u.2 t hm)

include hk1 in
/-- **The Miura image of a vector of the coset is a polynomial in the relative bosons on the
vacuum.** -/
theorem exists_relOp_cosetImage (u : ((universal (slD n) k).tensor (l1Cur n)).invariants) :
    ∃ P : FockN (n + 1 + 1), (∀ l, sumDerivN (n + 1 + 1) l P = 0) ∧
      relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) P (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) =
        cosetImage n k hk u :=
  exists_relOp_of_killed (r := n + 1) (l1_cartanModel n) (k + ((n + 2 : ℕ) : ℂ))
    (coset_kappa_ne n k hk) hk1 (rTensor_sumDerivN_cosetImage n k hk u)
    (dgOp_cosetImage n k hk u)

include hk1 in
theorem cosetImage_mem_range (u : ((universal (slD n) k).tensor (l1Cur n)).invariants) :
    cosetImage n k hk u ∈ LinearMap.range (relVac n (k + ((n + 2 : ℕ) : ℂ))) := by
  have h := exists_relOp_cosetImage n k hk hk1 u
  exact h.elim fun P hP => LinearMap.mem_range.mpr
    ⟨⟨P, (mem_centred.mpr hP.1 : P ∈ centred (n + 1 + 1))⟩, hP.2⟩

/-- **The polynomial of a vector of the coset**: the polynomial without the sum of the bosons
whose value at the relative bosons, on the vacuum, is the Miura image of the vector. -/
def cosetPhi : ((universal (slD n) k).tensor (l1Cur n)).invariants →ₗ[ℂ] FockN (n + 2) :=
  (centred (n + 2)).subtype ∘ₗ
    (LinearEquiv.ofInjective (relVac n (k + ((n + 2 : ℕ) : ℂ)))
      (relVac_injective n (coset_kappa_ne n k hk) hk1)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (cosetImage n k hk) (cosetImage_mem_range n k hk hk1)

theorem cosetPhi_mem_centred (u : ((universal (slD n) k).tensor (l1Cur n)).invariants) :
    cosetPhi n k hk hk1 u ∈ centred (n + 2) :=
  Subtype.property _

/-- **The Miura image of a vector of the coset is its polynomial in the relative bosons, on the
vacuum.** -/
theorem relOp_cosetPhi (u : ((universal (slD n) k).tensor (l1Cur n)).invariants) :
    relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) (cosetPhi n k hk hk1 u)
        (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) = cosetMiura n k hk (cosetEmb n k u.1) := by
  have h := (LinearEquiv.ofInjective (relVac n (k + ((n + 2 : ℕ) : ℂ)))
    (relVac_injective n (coset_kappa_ne n k hk) hk1)).apply_symm_apply
    (LinearMap.codRestrict _ (cosetImage n k hk) (cosetImage_mem_range n k hk hk1) u)
  exact congrArg Subtype.val h

/-- A polynomial without the sum of the bosons is determined by its value at the relative
bosons on the vacuum. -/
theorem eq_cosetPhi {u : ((universal (slD n) k).tensor (l1Cur n)).invariants}
    {P : FockN (n + 2)} (hP : P ∈ centred (n + 2))
    (h : relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) P (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) =
      cosetMiura n k hk (cosetEmb n k u.1)) : P = cosetPhi n k hk hk1 u := by
  have e : relVac n (k + ((n + 2 : ℕ) : ℂ)) ⟨P, hP⟩ =
      relVac n (k + ((n + 2 : ℕ) : ℂ)) ⟨cosetPhi n k hk hk1 u, cosetPhi_mem_centred n k hk hk1 u⟩ :=
    h.trans (relOp_cosetPhi n k hk hk1 u).symm
  exact congrArg Subtype.val (relVac_injective n (coset_kappa_ne n k hk) hk1 e)

/-- **The polynomial of a vector of the coset is killed by the screening operators**: the zero
modes of the vertex operators of the simple roots at the parameter `1 + 1/(k + N)`. -/
theorem vop_cosetPhi (u : ((universal (slD n) k).tensor (l1Cur n)).invariants)
    {i i' : Fin (n + 2)} (hi : i'.val = i.val + 1) :
    vop (pairCharge i' i) (1 + (k + ((n + 2 : ℕ) : ℂ))⁻¹) 0 (cosetPhi n k hk hk1 u) = 0 := by
  have hne : i ≠ i' := fun h => by
    rw [h] at hi
    omega
  have h : scrTen (l1SVA n) (pairCharge i' i) (k + ((n + 2 : ℕ) : ℂ))⁻¹
      ((l1Cur n).op (-1) (matrixRoot i i') (l1VOA n).vacuum)
      (relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) (cosetPhi n k hk hk1 u)
        (1 ⊗ₜ[ℂ] (l1VOA n).vacuum)) = 0 :=
    (congrArg₂ (fun (q : Fin (n + 2) → ℂ) (z : FockN (n + 2) ⊗[ℂ] L1Space n) =>
        scrTen (l1SVA n) q (k + ((n + 2 : ℕ) : ℂ))⁻¹ (l1J n i i') z)
      (scrCharge_eq_pairCharge i i').symm (relOp_cosetPhi n k hk hk1 u)).trans
      (scrTen_cosetEmb n k hk hi u.2)
  exact vop_eq_zero_of_scrTen (l1_cartanModel n) (k + ((n + 2 : ℕ) : ℂ))
    (coset_kappa_ne n k hk) hk1 hne (mem_centred.mp (cosetPhi_mem_centred n k hk hk1 u)) h

end

end DSSln

end VOA
