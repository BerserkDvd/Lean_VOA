/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnWeylReduction
import VOA.Examples.MatrixSingularVectors
import VOA.Examples.TypeACosetWeylMultiplicity

/-!
# The map from a multiplicity space of `V^k(F) ⊗ M` to a Fock module of `W_N`

Let `F` be an irreducible representation of `𝔰𝔩_N` with the highest weight `λ`, `M_w` a spectral
flow of a level-one algebra `W`, and `μ` a weight with `∑_i μ_i = ∑_i λ_i + ∑_i w_i`.  The Miura
image of a vector `u` of the multiplicity space of the weight `μ` in `V^k(F) ⊗ M_w`
(`Examples.TypeACosetWeylMultiplicity`) is the value of a unique polynomial `weylPhi u`, without the
sum of the bosons, at the relative bosons, on `1 ⊗ v`, for an extremal vector `v` of `W` of weight
`μ − λ − w`.

* **The map `weylPhi` intertwines the coset with `W_N`** at the parameter `α = −1/(k + N + 1)`,
  acting on the Fock module of the momentum `(α + 1) ν − ν'`, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`
  (`weylPhi_cosetAct`).
* **At an irrational level a vector with vanishing Miura image** is in the sum of the images of the
  creation modes of the diagonal currents (`mem_image_of_weylImage`).  So `weylPhi` is injective if
  the vectors killed by the positive modes do not meet these images (`weylPhi_injective`).

The second statement combines two facts on the complex: a closed vector with vanishing Miura image
is exact (`Examples.DSSlnInducedCoefficientsMiura`), and an exact vector without ghosts is a sum of
images of creation modes (`Examples.GhostAugmentation`).

## Main declarations

* `sum_twoLabelMomentum`, `dgOp_pos_weylImage`, `dgOp_zero_weylImage`.
* `SecondFactor.mem_image_of_exact`.
* **`weylPhi`**, `relOp_weylPhi`, `eq_weylPhi`, **`weylPhi_cosetAct`**.
* **`mem_image_of_weylImage`**, `weylPhi_injective`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl WeakModule
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

section Eigen

variable {X : Type*} [AddCommGroup X] [Module ℂ X] {y d e : X} {a x c : ℂ} {m : ℤ}

theorem eigen_pos (hm : 0 < m) (hd : d = e + if m = 0 then x • y else 0)
    (h : d + (if m = 0 then a else 0) • y = (0 : ℂ) • y) : e = 0 := by
  rw [ite_eq_right hm.ne'] at hd h
  rw [zero_smul, add_zero, hd, add_zero] at h
  exact h

theorem eigen_zero (hd : d = e + if (0 : ℤ) = 0 then x • y else 0)
    (h : d + (if (0 : ℤ) = 0 then a else 0) • y = c • y) : e = (c - a - x) • y := by
  rw [ite_eq_left rfl] at hd h
  have h1 : e = c • y - a • y - x • y := by rw [← h, hd]; abel
  rw [h1, sub_smul, sub_smul]

end Eigen

section Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

/-- The factorization of a linear map through an injective one whose range contains its values. -/
def liftOfInjective (g : Z →ₗ[ℂ] Y) (hg : Function.Injective g) (T : X →ₗ[ℂ] Y)
    (h : ∀ x, ∃ z, g z = T x) : X →ₗ[ℂ] Z :=
  (LinearEquiv.ofInjective g hg).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ T h

theorem apply_liftOfInjective (g : Z →ₗ[ℂ] Y) (hg : Function.Injective g) (T : X →ₗ[ℂ] Y)
    (h : ∀ x, ∃ z, g z = T x) (x : X) : g (liftOfInjective g hg T h x) = T x :=
  LinearEquiv.ofInjective_symm_apply (f := g) (h := hg) (LinearMap.codRestrict _ T h x)

end Lift

theorem mean_add {N : ℕ} {μ a b : Fin N → ℤ} (h : ∑ i, μ i = ∑ i, a i + ∑ i, b i) :
    mean μ = mean a + mean b := by
  rw [mean, mean, mean, ← mul_add, ← Int.cast_sum, ← Int.cast_sum, ← Int.cast_sum,
    ← Int.cast_add, h]

/-- The momentum of the product of the relative bosons with a Fock module. -/
theorem sum_twoLabelMomentum {n : ℕ} {α κ : ℂ} (hrel : (α + 1) * (κ + 1) = κ)
    (μ lam : Fin (n + 2) → ℤ) (θ : Fin (n + 2) → ℂ) :
    ∑ a, θ a * twoLabelMomentum α (dualWeight μ) (dualWeight lam) a =
      ∑ a, θ a * relMomentum α (μ - lam) a + (κ + 1)⁻¹ * ∑ a, θ a * -(dualWeight lam a : ℂ) := by
  have h1 : (κ + 1)⁻¹ = 1 - (α + 1) :=
    (eq_inv_of_mul_eq_one_left (by linear_combination -hrel)).symm
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [twoLabelMomentum, momentum, relMomentum, momentum, Pi.sub_apply]
  push_cast
  ring

namespace SecondFactor

variable {n : ℕ} {P : Type*} [AddCommGroup P] [Module ℂ P] (G : SecondFactor n P)
  (k : ℂ) (hk : k + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} [FiniteDimensional ℂ F] {z : ℂ}
  (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-- The projection of the extension to the Weyl module intertwines the modes of the diagonal
currents. -/
theorem snd_diagMode (r s : Fin (n + 2)) (m : ℤ)
    (u : (Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] P) :
    (LinearMap.snd ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P
        (diagMode (weylExt k hk hz) G.alg (fun r s => (cur n k (proj (unit (r, s))), 0)) G.J r s m
          u) = (G.weylDiag k σ).op m (proj (unit (r, s)))
      ((LinearMap.snd ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P u) := by
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u y =>
    have h1 : (mode ((weylExt k hk hz).Y (cur n k (proj (unit (r, s))), 0)) m u).2 =
        (weylSmooth (slD n).invariant (k := k) σ).op m (proj (unit (r, s))) u.2 :=
      (congrArg Prod.snd ((weylGraded (slD n) hk hz).extension_mode_inl _ u m)).trans
        (LinearMap.congr_fun (weylMod_cur n k hk (proj (unit (r, s))) m) u.2)
    have h2 : mode (G.alg.Y (G.J r s)) m y = G.currents.op m (proj (unit (r, s))) y :=
      LinearMap.congr_fun (G.J_mode r s m) y
    exact tmul_add_congr h1 h2

/-- **A vector without ghosts that is exact** is in the sum of the images of the creation modes of
the diagonal currents. -/
theorem mem_image_of_exact {u : WeylModule (slD n).invariant k σ ⊗[ℂ] P}
    {y : ((Vacuum (slD n) k × WeylModule (slD n).invariant k σ) ⊗[ℂ] (ghM n).V) ⊗[ℂ] P}
    (h : weylEmb P k σ u = (G.weylTen k hk hz).Q 0 y) :
    u ∈ (creations (G.weylDiag k σ)).image := by
  obtain ⟨β, h1, hβ⟩ := ComplexFermion.exists_augmentation (ghN n)
  have h2 := mem_upperImage_of_exact (weylExt k hk hz) (ghM n).W G.alg
    (DSMor.parityCompatible_toSuper _) (ghM n).compatible (weyl_gradingHyp n k hk hz)
    (weylSVA_compatible k hk hz) G.compatible (G.weylHyp k hk hz)
    (weylGraded (slD n) hk hz).extensionTranslation (ghM n).fields (rootEquiv n)
    (fun r s => (cur n k (proj (unit (r, s))), 0)) (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
    (extension_j_j (weylGraded (slD n) hk hz) k (fun r s => cur n k (proj (unit (r, s))))
      (cur_J_J n k hk)) G.translation 1 G.J G.J_even G.J_J h1 hβ (weylExt_even k hk hz) h
  have h3 : upperImage (weylExt k hk hz) G.alg (fun r s => (cur n k (proj (unit (r, s))), 0)) G.J ≤
      (creations (G.weylDiag k σ)).image.comap
        ((LinearMap.snd ℂ (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ)).rTensor P) :=
    upperImage_le _ _ _ _ fun r s _ m hm u => Submodule.mem_comap.mpr
      (Set.mem_of_eq_of_mem (G.snd_diagMode k hk hz r s m u) (op_mem_creations_image _ hm _ _))
  exact Set.mem_of_eq_of_mem (snd_weylIn k u).symm (h3 h2)

end SecondFactor

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ) (hk : k + (slD n).h ≠ 0)
  {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-! ## §1  The Miura image of a highest weight vector -/

omit [FiniteDimensional ℂ F] in
variable (σ) in
/-- The inclusion of a multiplicity space in the space of the vectors killed by the nonnegative
modes of the diagonal currents of the strictly upper triangular matrices. -/
def multUpper (μ : Fin (n + 2) → ℤ) :
    weylMultiplicity C hi w k σ μ →ₗ[ℂ] upper (flowWeylDiag C hi w k σ) where
  toFun u := ⟨u.1, u.2.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Miura image on a multiplicity space. -/
def weylImageH (ε : F →ₗ[ℂ] ℂ) (μ : Fin (n + 2) → ℤ) :
    weylMultiplicity C hi w k σ μ →ₗ[ℂ] FockN (n + 2) ⊗[ℂ] V :=
  weylImage C hi w k hk hz ε ∘ₗ multUpper C hi w k σ μ

/-- The polynomials without the sum of the bosons, in the relative bosons, on `1 ⊗ v`. -/
def relVecC (B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum) (κ : ℂ) (v : V) :
    centred (n + 2) →ₗ[ℂ] FockN (n + 2) ⊗[ℂ] V :=
  ((relOp κ B).toLinearMap.flip (1 ⊗ₜ[ℂ] v)) ∘ₗ (centred (n + 2)).subtype

include C in
theorem relVecC_injective {κ : ℂ} (hκ : κ ≠ 0) (hκ' : κ + 1 ≠ 0) {u : Fin (n + 2) → ℤ}
    (hv : Extremal W B u v) : Function.Injective (relVecC B κ v) := by
  refine (injective_iff_map_eq_zero _).mpr fun P hP => Subtype.ext ?_
  exact eq_zero_of_relOp κ B hκ hκ' hv.ne_zero (fun l i => hv.axis_pos C (by omega) i)
    (mem_centred.mp P.2) hP

section Weights

variable {J : Type*} [Finite J] {b : Module.Basis J ℂ F} {δ : J → ℕ} {c₀ : ℂ} {j₀ : J}
  {lam μ : Fin (n + 2) → ℤ}
  (H : (weylInduced n k hk hz).Weights b δ c₀ j₀ fun t => (lam t : ℂ) - mean lam)

include H in
/-- The positive modes of the diagonal Cartan currents kill the Miura image of a vector that they
kill. -/
theorem dgOp_pos_weylImage (u : upper (flowWeylDiag C hi w k σ)) (t : Fin (n + 2)) {m : ℤ}
    (hm : 0 < m) (h0 : (flowWeylDiag C hi w k σ).op m (axis t) u.1 = 0) :
    dgOp (k + ((n + 2 : ℕ) : ℂ)) B t m (weylImage C hi w k hk hz (b.coord j₀) u) = 0 := by
  have h1 := weylImage_axis C hi w k hk hz H (p := fun a => -(dualWeight lam a : ℂ))
    (sum_theta_dualWeight n lam) (u := u) (t := t) (m := m) hm.le (c := 0)
    (h0.trans (zero_smul ℂ _).symm)
  exact eigen_pos hm (dgOp_flowCur C hi w (k + ((n + 2 : ℕ) : ℂ)) t m _) h1

include H in
/-- The zero modes of the diagonal Cartan currents on the Miura image of a vector of weight `μ`. -/
theorem dgOp_zero_weylImage (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    (u : upper (flowWeylDiag C hi w k σ)) (t : Fin (n + 2))
    (h0 : (flowWeylDiag C hi w k σ).op 0 (axis t) u.1 = ((μ t : ℂ) - mean μ) • u.1) :
    dgOp (k + ((n + 2 : ℕ) : ℂ)) B t 0 (weylImage C hi w k hk hz (b.coord j₀) u) =
      (((μ - lam - w) t : ℤ) : ℂ) • weylImage C hi w k hk hz (b.coord j₀) u := by
  have h1 := weylImage_axis C hi w k hk hz H (p := fun a => -(dualWeight lam a : ℂ))
    (sum_theta_dualWeight n lam) (u := u) (t := t) (m := 0) le_rfl (c := (μ t : ℂ) - mean μ) h0
  refine (eigen_zero (dgOp_flowCur C hi w (k + ((n + 2 : ℕ) : ℂ)) t 0 _) h1).trans
    (congrArg (· • _) ?_)
  rw [mean_add hμ, Pi.sub_apply, Pi.sub_apply]
  push_cast
  ring

variable (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0) {v : V} (hv : Extremal W B (μ - lam - w) v)
  (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)

include H hk1 hv hμ in
/-- **The Miura image of a highest weight vector of weight `μ`** is a polynomial in the relative
bosons on `1 ⊗ v`, for an extremal vector `v` of `W` of weight `μ − λ − w`. -/
theorem exists_relVecC_weylImageH (u : weylMultiplicity C hi w k σ μ) :
    ∃ P, relVecC B (k + ((n + 2 : ℕ) : ℂ)) v P = weylImageH C hi w k hk hz (b.coord j₀) μ u := by
  have h1 := weylImage_centred C hi w k hk hz (b.coord j₀) (multUpper C hi w k σ μ u)
  have h2 := fun (t : Fin (n + 2)) (m : ℤ) (hm : 0 < m) =>
    dgOp_pos_weylImage C hi w k hk hz H (multUpper C hi w k σ μ u) t hm (u.2.1 m hm (axis t))
  have h3 := fun t : Fin (n + 2) =>
    dgOp_zero_weylImage C hi w k hk hz H hμ (multUpper C hi w k σ μ u) t (u.2.2.2 t)
  obtain ⟨P, hP, e⟩ := exists_relOp_of_weight C hv (k + ((n + 2 : ℕ) : ℂ))
    (coset_kappa_ne n k hk) hk1 h1 h2 h3
  exact ⟨⟨P, mem_centred.mpr hP⟩, e⟩

/-- The polynomial of a vector of the multiplicity space, as a polynomial without the sum of the
bosons. -/
def weylPhiC : weylMultiplicity C hi w k σ μ →ₗ[ℂ] centred (n + 2) :=
  liftOfInjective (relVecC B (k + ((n + 2 : ℕ) : ℂ)) v)
    (relVecC_injective C (coset_kappa_ne n k hk) hk1 hv) (weylImageH C hi w k hk hz (b.coord j₀) μ)
    (exists_relVecC_weylImageH C hi w k hk hz H hk1 hv hμ)

/-- **The polynomial of a vector of the multiplicity space** of the weight `μ`: the polynomial
without the sum of the bosons whose value at the relative bosons, on `1 ⊗ v`, is the Miura image of
the vector. -/
def weylPhi : weylMultiplicity C hi w k σ μ →ₗ[ℂ] FockN (n + 2) :=
  (centred (n + 2)).subtype ∘ₗ weylPhiC C hi w k hk hz H hk1 hv hμ

theorem weylPhi_mem_centred (u : weylMultiplicity C hi w k σ μ) :
    weylPhi C hi w k hk hz H hk1 hv hμ u ∈ centred (n + 2) :=
      (weylPhiC C hi w k hk hz H hk1 hv hμ u).2

/-- **The Miura image of a vector of the multiplicity space** is its polynomial in the relative
bosons, on `1 ⊗ v`. -/
theorem relOp_weylPhi (u : weylMultiplicity C hi w k σ μ) :
    relOp (k + ((n + 2 : ℕ) : ℂ)) B (weylPhi C hi w k hk hz H hk1 hv hμ u) (1 ⊗ₜ[ℂ] v) =
      weylImageH C hi w k hk hz (b.coord j₀) μ u :=
  apply_liftOfInjective (relVecC B (k + ((n + 2 : ℕ) : ℂ)) v)
    (relVecC_injective C (coset_kappa_ne n k hk) hk1 hv) (weylImageH C hi w k hk hz (b.coord j₀) μ)
    (exists_relVecC_weylImageH C hi w k hk hz H hk1 hv hμ) u

/-- A polynomial without the sum of the bosons is determined by its value at the relative bosons on
`1 ⊗ v`. -/
theorem eq_weylPhi {u : weylMultiplicity C hi w k σ μ} {P : FockN (n + 2)}
    (hP : P ∈ centred (n + 2))
    (h : relOp (k + ((n + 2 : ℕ) : ℂ)) B P (1 ⊗ₜ[ℂ] v) =
      weylImageH C hi w k hk hz (b.coord j₀) μ u) : P = weylPhi C hi w k hk hz H hk1 hv hμ u := by
  have h1 : relVecC B (k + ((n + 2 : ℕ) : ℂ)) v ⟨P, hP⟩ =
      relVecC B (k + ((n + 2 : ℕ) : ℂ)) v (weylPhiC C hi w k hk hz H hk1 hv hμ u) :=
    h.trans (relOp_weylPhi C hi w k hk hz H hk1 hv hμ u).symm
  exact congrArg Subtype.val (relVecC_injective C (coset_kappa_ne n k hk) hk1 hv h1)

/-! ## §2  The action of the coset -/

variable (α : ℂ) (hα : α + 1 ≠ 0)
  (hrel : (α + 1) * (k + ((n + 2 : ℕ) : ℂ) + 1) = k + ((n + 2 : ℕ) : ℂ))

include hrel in
/-- **The action of the coset on the polynomials of a multiplicity space** is the action of the
bosons at the level `α + 1 = (k + N)/(k + N + 1)` on the Fock module of the momentum
`(α + 1) ν − ν'`, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`: for a vector `a` of the coset with the polynomial
`P`, `weylPhi (a₍ₘ₎u) = P₍ₘ₎ (weylPhi u)`. -/
theorem weylPhi_cosetAct {a : Vacuum (slD n) k ⊗[ℂ] V} (ha : a ∈ ((baseFactor C).diag k).invariants)
    {P : FockN (n + 2)} (hPw : P ∈ wSubmodule α hα (n + 2)) (hP : P ∈ centred (n + 2))
    (hPa : relOp (k + ((n + 2 : ℕ) : ℂ)) B P (1 ⊗ₜ[ℂ] W.vacuum) =
      (baseFactor C).miura k hk (SecondFactor.emb V k a)) (m : ℤ)
    (u : weylMultiplicity C hi w k σ μ) :
    weylPhi C hi w k hk hz H hk1 hv hμ ⟨weylCosetAct C hi w k hk hz a m u.1,
      weylCosetAct_mem C hi w k hk hz ha m u.2⟩ =
      mode ((fock α hα (twoLabelMomentum α (dualWeight μ) (dualWeight lam))).YM P) m
        (weylPhi C hi w k hk hz H hk1 hv hμ u) := by
  symm
  refine eq_weylPhi C hi w k hk hz H hk1 hv hμ (mem_centred.mpr fun l => ?_) ?_
  · rw [sumDerivN_intertwines α hα n _ l hPw,
      mem_centred.mp (weylPhi_mem_centred C hi w k hk hz H hk1 hv hμ u) l, map_zero]
  · exact (weylImage_cosetAct C hi w k hk hz H (sum_theta_dualWeight n lam) hα hrel hk1
      (ξ := μ - lam) hv (fun θ _ => sum_twoLabelMomentum hrel μ lam θ) ha hP hPa m
      (multUpper C hi w k σ μ u) (multUpper C hi w k σ μ
        ⟨weylCosetAct C hi w k hk hz a m u.1, weylCosetAct_mem C hi w k hk hz ha m u.2⟩) rfl
      (relOp_weylPhi C hi w k hk hz H hk1 hv hμ u)).symm

/-! ## §3  Vectors with vanishing Miura image -/

section Kernel

variable {η : J → Fin (n + 2) → ℤ} {c : ℂ}
  (hη : ∀ j t, (weylInduced n k hk hz).e t t (b j) = ((η j t : ℂ) - c) • b j)
  (hhigh : ∀ f : F, (∀ r s, r < s → (weylInduced n k hk hz).e r s f = 0) → ∃ a : ℂ, f = a • b j₀)

include H hη hhigh in
/-- **At an irrational level a vector with vanishing Miura image** is in the sum of the images of
the creation modes of the diagonal currents. -/
theorem mem_image_of_weylImage (hirr : ∀ q : ℚ, k ≠ q) (u : upper (flowWeylDiag C hi w k σ))
    (hu : weylImage C hi w k hk hz (b.coord j₀) u = 0) :
    u.1 ∈ (creations (flowWeylDiag C hi w k σ)).image := by
  have h1 : (modFactor C hi w).weylMiura k hk hz (b.coord j₀) (weylCloseVec C hi w k hk hz u) = 0 :=
    (inr_weylImage C hi w k hk hz (b.coord j₀) u).symm.trans
      ((congrArg ((LinearMap.inr ℂ V V).lTensor (FockN (n + 2))) hu).trans (map_zero _))
  obtain ⟨y, -, hy⟩ := H.exact_of_closedMiura (modFactor C hi w).alg (dsSVA_compatible n k hk)
    (weylSVA_compatible k hk hz) (modFactor C hi w).compatible ((modFactor C hi w).gradingHyp k hk)
    ((modFactor C hi w).weylHyp k hk hz) (modFactor C hi w).translation 1 (modFactor C hi w).J
    (modFactor C hi w).J_even (modFactor C hi w).J_J (dsData_free n k hk) (dsData_stress n k hk)
    (weylInduced_energy n k hk hz) hη hhigh (coset_kappa_ne n k hk) hirr
    (weylCloseVec C hi w k hk hz u) h1
  have h2 := (modFactor C hi w).mem_image_of_exact k hk hz hy
  exact Set.mem_of_eq_of_mem (snd_inr_lTensor u.1).symm (map_mem_creations_image
    ((LinearMap.snd ℂ V V).lTensor (WeylModule (slD n).invariant k σ))
    (fun m x u => (tensor_op_lTensor (weylSmooth (slD n).invariant (k := k) σ).currents
      (modFactor C hi w).currents (flowCur C hi w) (LinearMap.snd ℂ V V) (fun _ _ _ => rfl) m x
        u).symm) h2)

include hη hhigh in
/-- **At an irrational level a vector of the multiplicity space is determined by its polynomial**,
if the singular vectors of the diagonal currents do not meet the images of the creation modes. -/
theorem weylPhi_injective (hirr : ∀ q : ℚ, k ≠ q)
    (hdis : Disjoint (singular (flowWeylDiag C hi w k σ))
      (creations (flowWeylDiag C hi w k σ)).image) :
    Function.Injective (weylPhi C hi w k hk hz H hk1 hv hμ) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => Subtype.ext ?_
  have h1 := relOp_weylPhi C hi w k hk hz H hk1 hv hμ u
  rw [hu, map_zero, LinearMap.zero_apply] at h1
  have h2 := mem_image_of_weylImage C hi w k hk hz H hη hhigh hirr
    (multUpper C hi w k σ μ u) h1.symm
  exact Submodule.disjoint_def.mp hdis u.1 (fun m hm x => u.2.1 m hm x) h2

end Kernel

end Weights

end

end VOA.DSSln
