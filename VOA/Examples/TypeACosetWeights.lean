/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.TypeACosetHom
import VOA.Examples.DSSlnTensorWeights

/-!
# The conformal weights of the polynomials of the vectors of the diagonal coset of `𝔰𝔩_N`

For `N = n + 2`, `k + N ≠ 0` and `k + N + 1 ≠ 0`, the polynomial `cosetPhi u` of a vector `u` of
the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` (`Examples.TypeACosetRelative`) has the conformal weight of
`u` (`cosetPhi_mem_gradingWN`).  With `Examples.TypeACosetRelative` it follows that the
polynomial of a vector of weight `d` lies in the kernel of the screening operators in weight `d`,
at the parameter `1 + 1/(k + N)` (`cosetPhi_mem_screeningKernel`).

The steps: the embedding of the coset in its complex and the Miura map on the closed vectors
preserve the conformal weights (`cosetEmb_mem_grading`, `cosetMiura_mem_grading`, by
`Examples.DSSlnTensorWeights`); and a polynomial `P` without the sum of the bosons such that
`P(φ')(1 ⊗ 𝟙)` has a conformal weight has that weight (`mem_gradingWN_of_relOp`): the constant
coefficient in the bosons of `P(φ')(1 ⊗ 𝟙)` is `P`, with the variables rescaled, in the creation
modes of the Cartan currents on the vacuum, and the polynomials without the sum of the bosons
act faithfully on the vacuum, weight by weight.

## Main declarations

* `MatrixCurrent.scl_mem_gradingWN`, `cf_zero_mem_grading`, **`mem_gradingWN_of_relOp`**.
* `DSSln.cosetEmb_mem_grading`, `cosetMiura_mem_grading`.
* **`DSSln.cosetPhi_mem_gradingWN`**, **`cosetPhi_mem_screeningKernel`**.
-/

namespace VOA

namespace AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents HeisenbergN MvPolynomial Miura DSSln
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  Rescaling the variables preserves the weights -/

section Scale

variable {n : ℕ}

/-- Rescaling the variables multiplies a monomial by a power of the factor. -/
theorem scl_monomial (c : ℂ) (s : (ℕ × Fin n) →₀ ℕ) (a : ℂ) :
    scl c (monomial s a) = monomial s (a * c ^ s.degree) := by
  have key : ∀ s : (ℕ × Fin n) →₀ ℕ,
      (s.prod fun p e => (MvPolynomial.C c * X p : FockN n) ^ e) =
        monomial s (c ^ s.degree) := by
    intro s
    induction s using Finsupp.induction with
    | zero =>
      rw [Finsupp.prod_zero_index, map_zero, pow_zero]
      rfl
    | single_add p e f hp he ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index
          (h := fun p e => (MvPolynomial.C c * X p : FockN n) ^ e) (pow_zero _),
        ih, map_add, Finsupp.degree_single, pow_add, ← monomial_mul_monomial, mul_pow,
        ← map_pow, X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [scl, aeval_monomial, key, algebraMap_eq, C_mul_monomial]

/-- **Rescaling the variables preserves the weights.** -/
theorem scl_mem_gradingWN (c : ℂ) {d : ℕ} {P : FockN n} (hP : P ∈ gradingWN n d) :
    scl c P ∈ gradingWN n d := by
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [scl_monomial]
  exact isWeightedHomogeneous_monomial _ _ _ ((mem_gradingWN.mp hP) (mem_support_iff.mp hs))

/-- A polynomial of a nonzero conformal weight has no constant term. -/
theorem coeff_zero_of_mem_FV_grading (α : ℂ) (hα : α + 1 ≠ 0) {h : ℂ} {P : FockN n}
    (hP : P ∈ (FV α hα n).grading h) (hh : h ≠ 0) : P.coeff 0 = 0 := by
  have hP' : P ∈ (Miura.ambient α hα n).toPreVertexAlgebra.gradingC h := hP
  by_cases hi : ∃ m : ℤ, (m : ℂ) = h
  · obtain ⟨m, rfl⟩ := hi
    rw [PreVertexAlgebra.gradingC_intCast] at hP'
    have hZ : P ∈ gradingZN n m := hP'
    have hm : m ≠ 0 := fun h0 => hh (by rw [h0, Int.cast_zero])
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · rw [gradingZN_of_neg hneg] at hZ
      rw [(Submodule.mem_bot ℂ).mp hZ]
      simp
    · rw [gradingZN_of_nonneg hpos.le] at hZ
      by_contra hne
      have hw := (mem_gradingWN.mp hZ) hne
      rw [map_zero] at hw
      omega
  · rw [PreVertexAlgebra.gradingC_of_not_int _ hi] at hP'
    rw [(Submodule.mem_bot ℂ).mp hP']
    simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The constant coefficient in the bosons of a vector of a conformal weight** has that
weight. -/
theorem cf_zero_mem_grading (α : ℂ) (hα : α + 1 ≠ 0) (L : SuperVertexAlgebra V) {h : ℂ}
    {z : FockN n ⊗[ℂ] V} (hz : z ∈ TensorVA.tenGrading (FV α hα n) L h) :
    cf V 0 z ∈ L.grading h := by
  refine TensorVA.tenGrading_induction (FV α hα n) L
    (motive := fun z => cf V 0 z ∈ L.grading h) ?_ ?_ ?_ ?_ hz
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx
  · intro h₁ a ha b hb
    rw [cf_tmul]
    by_cases h0 : h₁ = 0
    · rw [h0, sub_zero] at hb
      exact Submodule.smul_mem _ _ hb
    · rw [coeff_zero_of_mem_FV_grading α hα ha h0, zero_smul]
      exact Submodule.zero_mem _

end Scale

/-! ## §2  The weight of a polynomial in the relative bosons -/

section Model

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (form (Fin (r + 1))) 1 W.vacuum} (C : CartanModel W B)

include C

/-- **A polynomial without the sum of the bosons whose value at the relative bosons, on the
vacuum, has a conformal weight, has that weight.** -/
theorem mem_gradingWN_of_relOp (κ : ℂ) (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0) (α : ℂ) (hα : α + 1 ≠ 0)
    {d : ℕ} {P : FockN (r + 1)} (hc : ∀ l, sumDerivN (r + 1) l P = 0)
    (hP : relOp κ B P (1 ⊗ₜ[ℂ] W.vacuum) ∈
      TensorVA.tenGrading (FV α hα (r + 1)) W.toPreVertexAlgebra.toSuper ((d : ℕ) : ℂ)) :
    P ∈ gradingWN (r + 1) d := by
  have hc₂ : -(κ + 1)⁻¹ * κ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hκ')) hκ
  have h1 := cf_zero_mem_grading α hα W.toPreVertexAlgebra.toSuper hP
  rw [cf_zero_relOp, cf_tmul, coeff_one_zero, one_smul] at h1
  have h2 : creOp B (scl (-(κ + 1)⁻¹ * κ) P) W.vacuum ∈ W.grading ((d : ℕ) : ℤ) := by
    have h1' : creOp B (scl (-(κ + 1)⁻¹ * κ) P) W.vacuum ∈
        W.toPreVertexAlgebra.gradingC (((d : ℕ) : ℤ) : ℂ) := by
      rw [Int.cast_natCast]
      exact h1
    rwa [PreVertexAlgebra.gradingC_intCast] at h1'
  have hs : creOp B (scl (-(κ + 1)⁻¹ * κ) P) W.vacuum ∈ sector W B 0 d :=
    (sector_mem W B).mpr ⟨h2, fun i => by
      rw [op_zero_axis_creOp, B.vacuum 0 le_rfl, map_zero, Pi.zero_apply, Int.cast_zero,
        zero_smul]⟩
  obtain ⟨Q, hQ, e⟩ := exists_creOp_of_sector C hs
  have hz := eq_zero_of_creOp_vac B C.nonzero _ (scl (-(κ + 1)⁻¹ * κ) P - Q) rfl
    (fun m => by
      rw [map_sub, sumDerivN_scl, hc m, map_zero, smul_zero, (mem_centredGrading.mp hQ).2 m,
        sub_zero])
    (by rw [map_sub, LinearMap.sub_apply, e, sub_self])
  have h3 : scl (-(κ + 1)⁻¹ * κ) P ∈ gradingWN (r + 1) d := by
    rw [sub_eq_zero.mp hz]
    exact (mem_centredGrading.mp hQ).1
  have h4 := scl_mem_gradingWN (-(κ + 1)⁻¹ * κ)⁻¹ h3
  rwa [scl_scl, mul_inv_cancel₀ hc₂, scl_one] at h4

end Model

end

end AffineGeneral.MatrixCurrent

namespace DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura
open scoped TensorProduct
open Module (End)

noncomputable section

variable (n : ℕ) (k : ℂ) (hk : k + (slD n).h ≠ 0)

/-! ## §3  The complex of the coset -/

omit n k hk in
/-- The insertion of the vacuum of a middle factor preserves the conformal weights. -/
theorem insertMid_mem_tenGrading {A G B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup G] [Module ℂ G] [AddCommGroup B] [Module ℂ B] (V : SuperVertexAlgebra A)
    (W : SuperVertexAlgebra G) (L : SuperVertexAlgebra B) (hV : TensorVA.ParityCompatible V)
    (hW : TensorVA.ParityCompatible W) (hg : TensorVA.TensorGradingHyp V W) {d : ℂ}
    {u : A ⊗[ℂ] B} (hu : u ∈ TensorVA.tenGrading V L d) :
    insertMid A B W.vacuum u ∈ TensorVA.tenGrading (TensorVA.tensorSVA V W hV hW hg) L d := by
  refine TensorVA.tenGrading_induction V L
    (motive := fun u => insertMid A B W.vacuum u ∈
      TensorVA.tenGrading (TensorVA.tensorSVA V W hV hW hg) L d) ?_ ?_ ?_ ?_ hu
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx
  · intro h₁ a ha b hb
    have h := tmul_mem_tenGrading_add V W ha W.vacuum_mem
    rw [add_zero] at h
    exact TensorVA.tmul_mem_tenGrading (TensorVA.tensorSVA V W hV hW hg) L h hb

/-- The currents of `V^k(𝔰𝔩_N)` have weight one. -/
theorem cur_mem_grading (x : sl (Fin (n + 2)) ℂ) : cur n k x ∈ (affSVA n k hk).grading 1 :=
  universal_weightOne (slD n) k hk x

theorem ghVacuum_mem_grading (h : ℂ) : (ghM n).W.vacuum ∈ (ghM n).W.grading (h - h) :=
  (sub_self h).symm ▸ (ghM n).W.vacuum_mem

theorem cur_tmul_mem_grading (r s : Fin (n + 2)) :
    cur n k (proj (unit (r, s))) ⊗ₜ[ℂ] (ghM n).W.vacuum ∈
      TensorVA.tenGrading (affSVA n k hk) (ghM n).W 1 :=
  TensorVA.tmul_mem_tenGrading (affSVA n k hk) (ghM n).W
    (cur_mem_grading n k hk (proj (unit (r, s)))) (ghVacuum_mem_grading n 1)

/-- The currents of the complex of `V^k(𝔰𝔩_N)` have weight one. -/
theorem dsData_J_mem_grading (r s : Fin (n + 2)) :
    (dsData n k hk).J r s ∈ (dsSVA n k hk).grading 1 :=
  cur_tmul_mem_grading n k hk r s

/-- The currents of `L₁(𝔰𝔩_N)` have weight one. -/
theorem l1J_mem_grading (r s : Fin (n + 2)) : l1J n r s ∈ (l1SVA n).grading 1 :=
  (l1_cartanModel n).one (proj (unit (r, s)))

/-- **The embedding in the complex of the coset preserves the conformal weights.** -/
theorem cosetEmb_mem_grading {d : ℂ} {u : Vacuum (slD n) k ⊗[ℂ] L1Space n}
    (hu : u ∈ (ambient (affineVOA (slD n) k hk) (l1VOA n)).grading d) :
    cosetEmb n k u ∈ (cosetSVA n k hk).grading d :=
  insertMid_mem_tenGrading (affSVA n k hk) (ghM n).W (l1SVA n) (affSVA_compatible n k hk)
    (ghM n).compatible (ds_gradingHyp n k hk) hu

/-- **The Miura map of the complex of the coset preserves the conformal weights** of the closed
vectors. -/
theorem cosetMiura_mem_grading {d : ℂ}
    {z : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n}
    (hz : (cosetData n k hk).Q 0 z = 0) (hd : z ∈ (cosetSVA n k hk).grading d) :
    cosetMiura n k hk z ∈ (bosonL1SVA n k hk).grading d :=
  Data.cohMiura_mem_grading (dsSVA n k hk) (l1SVA n) (dsSVA_compatible n k hk)
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n)) (coset_gradingHyp n k hk) (dsData n k hk)
    (Sl2CosetConcrete.voaTranslation (l1VOA n)) 1 (l1J n) (l1J_even n) (l1J_l1J n)
    (dsData_free n k hk) (dsData_J_mem_grading n k hk) (l1J_mem_grading n)
    (coset_kappa_ne' n k hk) _ _ hz hd

/-! ## §4  The polynomials of the vectors of the coset -/

variable (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0)

/-- The value at the relative bosons, on the vacuum, of the polynomial of a vector of the coset
of a conformal weight has that weight. -/
theorem relOp_cosetPhi_mem_grading {d : ℂ}
    (u : ((universal (slD n) k).tensor (l1Cur n)).invariants)
    (hu : u.1 ∈ (ambient (affineVOA (slD n) k hk) (l1VOA n)).grading d) :
    relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) (cosetPhi n k hk hk1 u)
        (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) ∈ (bosonL1SVA n k hk).grading d :=
  (relOp_cosetPhi n k hk hk1 u).symm ▸
    cosetMiura_mem_grading n k hk (cosetEmb_closed n k hk u.2) (cosetEmb_mem_grading n k hk hu)

/-- **The polynomial of a vector of the coset of a conformal weight has that weight.** -/
theorem cosetPhi_mem_gradingWN {d : ℕ} (u : ((universal (slD n) k).tensor (l1Cur n)).invariants)
    (hu : u.1 ∈ (ambient (affineVOA (slD n) k hk) (l1VOA n)).grading ((d : ℕ) : ℂ)) :
    cosetPhi n k hk hk1 u ∈ gradingWN (n + 2) d :=
  mem_gradingWN_of_relOp (r := n + 1) (l1_cartanModel n) (k + ((n + 2 : ℕ) : ℂ))
    (coset_kappa_ne n k hk) hk1 (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk)
    (mem_centred.mp (cosetPhi_mem_centred n k hk hk1 u))
    (relOp_cosetPhi_mem_grading n k hk hk1 u hu)

/-- **The polynomial of a vector of the coset of a conformal weight lies in the kernel of the
screening operators in that weight**, at the parameter `1 + 1/(k + N)`. -/
theorem cosetPhi_mem_screeningKernel {d : ℕ}
    (u : ((universal (slD n) k).tensor (l1Cur n)).invariants)
    (hu : u.1 ∈ (ambient (affineVOA (slD n) k hk) (l1VOA n)).grading ((d : ℕ) : ℂ)) :
    cosetPhi n k hk hk1 u ∈ screeningKernel (n + 2) (1 + (k + ((n + 2 : ℕ) : ℂ))⁻¹) d :=
  ⟨cosetPhi_mem_gradingWN n k hk hk1 u hu,
    mem_centred.mp (cosetPhi_mem_centred n k hk hk1 u),
    fun _ _ hi => vop_cosetPhi n k hk hk1 u hi⟩

end

end DSSln

end VOA
