/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Gauging.Currents
import VOA.Gauging.DualPair
import VOA.Gauging.Representation

/-!
# Free fields of weight one half and their quadratic currents

Let `ω` be a bilinear form on a finite-dimensional space `E`. Free fields of parity `p` are states
`q u` of weight one half, linear in `u ∈ E`, with

`q u (z) q v (w) ~ ω(u, v) / (z - w)`.

For `p = 0` and `ω` alternating they are **symplectic bosons**, also called beta-gamma systems of
weight one half; for `p = 1` and `ω` symmetric they are free fermions. Both cases are treated at
once, with `ε = (-1)^p`.

An endomorphism `A` of `E` that is skew for `ω` defines the current

`J A = (ε / 2) ∑ᵢ :q(bⁱ) q(A bᵢ):`,

where `bⁱ` is the basis with `ω(bⁱ, bⱼ) = δᵢⱼ`.

## Main definitions and results

* `FreeFields`: the structure, with `FreeFields.tensor` and `FreeFields.comap`.
* `FreeFields.quadratic`: the current of an endomorphism; `FreeFields.quadratic_eq` shows that it
  does not depend on the basis.
* `FreeFields.quadratic_field`: `J A` acts on `q u` as `q (A u)`, so `J A ≠ 0` for `A ≠ 0`.
* `FreeFields.quadratic_zero`, `FreeFields.quadratic_one`: `J A (z) J B (w)` has simple pole
  `J (AB - BA)` and double pole `-(ε / 2) tr (AB)`.
* `FreeFields.currents`: a representation preserving `ω` gives currents of level
  `-(ε / 2) tr_E`.
* `FreeFields.quadratic_mem_commutant`: an endomorphism `B` that commutes with the representation,
  and has vanishing mixed traces `tr (ρ x B)`, gives a state in the commutant of its currents.
-/

namespace VOA.AffineGeneral.Gauging

open Sl2SemiInfinite
open Module (End finrank)
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The fields -/

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Free fields of weight one half and parity `p`, with contraction `ω`. The symmetry of `ω` is
forced by the axioms when the vacuum is nonzero. The hypotheses of Wick's theorem, for fields of any
weights and parities, are `SphereCorrelators.FreeFields`. -/
structure FreeFields (p : ZMod 2) (W : SuperVertexAlgebra M) (ω : LinearMap.BilinForm ℂ E) where
  translation : TranslationCovariant W
  /-- The state of a vector. -/
  q : E →ₗ[ℂ] M
  parity : ∀ u, q u ∈ W.parity p
  weight : ∀ u, q u ∈ W.grading (1 / 2)
  product : ∀ u v (n : ℤ), 0 ≤ n →
    mode (W.Y (q u)) n (q v) = if n = 0 then ω u v • W.vacuum else 0
  symm : ∀ u v, ω u v = -koszul p p * ω v u

/-- **Symplectic bosons**: free even fields of weight one half. -/
abbrev SymplecticBosons (W : SuperVertexAlgebra M) (ω : LinearMap.BilinForm ℂ E) :=
  FreeFields 0 W ω

namespace FreeFields

variable {p : ZMod 2} {W : SuperVertexAlgebra M} {ω : LinearMap.BilinForm ℂ E}

local notation "ε" => koszul p p

/-- Restriction to a space mapping to `E`. -/
def comap (X : FreeFields p W ω) (f : E' →ₗ[ℂ] E) : FreeFields p W (ω.compl₁₂ f f) where
  translation := X.translation
  q := X.q ∘ₗ f
  parity _ := X.parity _
  weight _ := X.weight _
  product _ _ n hn := X.product _ _ n hn
  symm _ _ := X.symm _ _

/-- The same fields, with the contraction written differently. -/
def congr (X : FreeFields p W ω) {η : LinearMap.BilinForm ℂ E} (h : ω = η) : FreeFields p W η :=
  { X with
    product := fun u v n hn => by rw [X.product u v n hn, h]
    symm := fun u v => by rw [← h, X.symm] }

variable (X : FreeFields p W ω)

/-- The normally ordered product `:q u q v:`. -/
def normal : E →ₗ[ℂ] E →ₗ[ℂ] M :=
  LinearMap.mk₂ ℂ (fun u v => mode (W.Y (X.q u)) (-1) (X.q v))
    (fun _ _ _ => by rw [map_add, map_add, mode_add, LinearMap.add_apply])
    (fun _ _ _ => by rw [map_smul, map_smul, mode_smul, LinearMap.smul_apply])
    (fun _ _ _ => by rw [map_add, map_add])
    (fun _ _ _ => by rw [map_smul, map_smul])

theorem normal_apply (u v : E) : X.normal u v = mode (W.Y (X.q u)) (-1) (X.q v) := rfl

theorem normal_even (u v : E) : X.normal u v ∈ W.parity 0 := by
  have h := W.parity_mode _ (X.parity u) _ (X.parity v) (-1)
  rwa [CharTwo.add_self_eq_zero] at h

theorem normal_weight (u v : E) : X.normal u v ∈ W.grading 1 := by
  have h := W.grading_mode _ (X.weight u) _ (X.weight v) (-1)
  rwa [show (1 / 2 : ℂ) + 1 / 2 - ((-1 : ℤ) : ℂ) - 1 = 1 by push_cast; ring] at h

/-- The algebra of modes. -/
theorem field_comm (u v : E) (m n : ℤ) (x : M) :
    mode (W.Y (X.q u)) m (mode (W.Y (X.q v)) n x) =
      ε • mode (W.Y (X.q v)) n (mode (W.Y (X.q u)) m x) +
        if m + n = -1 then ω u v • x else 0 := by
  have h := X.translation.mode_commutator_bound (X.parity u) (X.parity v) 1
    (fun j hj => by rw [X.product u v j (by omega), ite_eq_right (by omega)]) m n
  rw [Finset.sum_range_one, gBinom_zero, Nat.cast_zero, X.product u v 0 le_rfl, ite_eq_left rfl,
    one_smul, map_smul, W.vacuum_Y] at h
  have h' := LinearMap.congr_fun h x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, mode_smul,
    mode_apply (1 : FormalDist (End ℂ M)), FormalDist.one_apply] at h'
  rw [sub_eq_iff_eq_add'.mp h']
  congr 1
  by_cases h0 : m + n = -1
  · rw [ite_eq_left (by omega), ite_eq_left h0, Module.End.one_apply]
  · rw [ite_eq_right (by omega), ite_eq_right h0, LinearMap.zero_apply, smul_zero]

/-- Contraction of a field with a normally ordered product. -/
theorem field_normal (u v w : E) (n : ℤ) (hn : 0 ≤ n) :
    mode (W.Y (X.q u)) n (X.normal v w) =
      if n = 0 then ω u v • X.q w + (ε * ω u w) • X.q v else 0 := by
  rw [normal_apply, X.field_comm, X.product u w n hn]
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left (by norm_num), ite_eq_left rfl, map_smul,
      (W.creation _).1, smul_smul, add_comm]
  · rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right h0, map_zero, smul_zero, add_zero]

/-- Normal ordering is symmetric up to the sign of the parity. -/
theorem normal_comm (u v : E) : X.normal u v = ε • X.normal v u := by
  have h := X.field_comm u v (-1) (-1) W.vacuum
  rw [(W.creation _).1, (W.creation _).1, ite_eq_right (by norm_num), add_zero] at h
  exact h

/-- For a nondegenerate form and a nonzero vacuum the fields are linearly independent. -/
theorem q_injective (hω : ω.Nondegenerate) (hne : W.vacuum ≠ 0) : Function.Injective X.q := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => hω.1 u fun v => ?_
  have h := X.product u v 0 le_rfl
  rw [hu, map_zero, mode_zero, LinearMap.zero_apply, ite_eq_left rfl] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hne

/-! ### Quadratic currents -/

variable [FiniteDimensional ℂ E] (hω : ω.Nondegenerate)

/-- The quadratic current of an endomorphism. -/
def quadratic : End ℂ E →ₗ[ℂ] M where
  toFun A := (ε / 2) • DualPair.contract hω (Module.finBasis ℂ E) (X.normal.compl₂ A)
  map_add' A B := by
    simp only [DualPair.contract, LinearMap.compl₂_apply, LinearMap.add_apply, map_add,
      Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    simp only [DualPair.contract, LinearMap.compl₂_apply, LinearMap.smul_apply, map_smul,
      ← Finset.smul_sum, RingHom.id_apply, smul_comm c]

/-- The current in an arbitrary basis. -/
theorem quadratic_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ E)
    (A : End ℂ E) : X.quadratic hω A =
      (ε / 2) • ∑ i, mode (W.Y (X.q (ω.dualBasis hω b i))) (-1) (X.q (A (b i))) :=
  congrArg _ (DualPair.contract_eq hω _ b _)

theorem quadratic_even (A : End ℂ E) : X.quadratic hω A ∈ W.parity 0 :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => X.normal_even _ _)

theorem quadratic_weight (A : End ℂ E) : X.quadratic hω A ∈ W.grading 1 :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => X.normal_weight _ _)

variable {A B : End ℂ E} (hA : ∀ u v, ω (A u) v = -ω u (A v))

include hA in
/-- Contraction of a field with a quadratic current. -/
theorem field_quadratic (u : E) (n : ℤ) (hn : 0 ≤ n) :
    mode (W.Y (X.q u)) n (X.quadratic hω A) = if n = 0 then -X.q (A u) else 0 := by
  rw [X.quadratic_eq hω (Module.finBasis ℂ E), map_smul, map_sum]
  simp only [← normal_apply, X.field_normal _ _ _ n hn]
  split
  · rw [Finset.sum_add_distrib]
    have h1 : ∑ i, ω u (ω.dualBasis hω (Module.finBasis ℂ E) i) •
        X.q (A (Module.finBasis ℂ E i)) = -ε • X.q (A u) := by
      conv_rhs => rw [← DualPair.expand_left hω (Module.finBasis ℂ E) u]
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, X.symm u]
    have h2 : ∑ i, (ε * ω u (A (Module.finBasis ℂ E i))) •
        X.q (ω.dualBasis hω (Module.finBasis ℂ E) i) = -ε • X.q (A u) := by
      conv_rhs => rw [← DualPair.expand_right hω (Module.finBasis ℂ E) (A u)]
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, hA, mul_neg, neg_mul, neg_neg]
    rw [h1, h2, ← add_smul, smul_smul,
      show ε / 2 * (-ε + -ε) = -1 by linear_combination -koszul_mul_self p p, neg_one_smul]
  · rw [Finset.sum_const_zero, smul_zero]

include hA in
/-- Moving a field through a mode of a quadratic current. -/
theorem quadratic_comm (u : E) (m n : ℤ) (v : M) :
    mode (W.Y (X.quadratic hω A)) m (mode (W.Y (X.q u)) n v) =
      mode (W.Y (X.q u)) n (mode (W.Y (X.quadratic hω A)) m v) +
        mode (W.Y (X.q (A u))) (m + n) v := by
  have e := X.translation.mode_commutator_bound (X.parity u) (X.quadratic_even hω A) 1
    (fun r hr => by rw [X.field_quadratic hω hA u r (by omega), ite_eq_right (by omega)]) n m
  simp only [koszul_zero_right, one_smul, Finset.sum_range_one, gBinom_zero, Nat.cast_zero,
    sub_zero, X.field_quadratic hω hA u 0 le_rfl, ite_true, map_neg, mode_neg, add_comm n m] at e
  have t := LinearMap.congr_fun e v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at t
  exact eq_add_of_sub_eq' (by rw [← neg_sub, t, neg_neg])

include hA in
/-- **The current acts on the fields by the endomorphism.** -/
theorem quadratic_field (u : E) (n : ℤ) (hn : 0 ≤ n) :
    mode (W.Y (X.quadratic hω A)) n (X.q u) = if n = 0 then X.q (A u) else 0 := by
  have e := X.quadratic_comm hω hA u n (-1) W.vacuum
  rw [(W.creation _).1, (W.creation _).2 n hn, map_zero, zero_add] at e
  rw [e]
  split
  · subst n
    exact (W.creation _).1
  · exact (W.creation _).2 _ (by omega)

include hA in
/-- The current of a nonzero endomorphism is not zero. -/
theorem quadratic_ne_zero (hne : W.vacuum ≠ 0) (h : A ≠ 0) : X.quadratic hω A ≠ 0 := fun h0 => by
  refine h (LinearMap.ext fun u => X.q_injective hω hne ?_)
  have := X.quadratic_field hω hA u 0 le_rfl
  rwa [h0, map_zero, mode_zero, LinearMap.zero_apply, ite_eq_left rfl, eq_comm, ← map_zero X.q]
    at this

include hA in
theorem quadratic_normal (u v : E) (n : ℤ) (hn : 0 ≤ n) :
    mode (W.Y (X.quadratic hω A)) n (X.normal u v) =
      if n = 0 then X.normal (A u) v + X.normal u (A v)
      else if n = 1 then ω (A u) v • W.vacuum else 0 := by
  rw [normal_apply, X.quadratic_comm hω hA, X.quadratic_field hω hA v n hn]
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl, add_comm, zero_add]
    rfl
  · rw [ite_eq_right h0, ite_eq_right h0, map_zero, zero_add, X.product _ _ _ (by omega)]
    exact if_congr (by omega) rfl rfl

include hA in
/-- Simple pole of two quadratic currents. -/
theorem quadratic_zero : mode (W.Y (X.quadratic hω A)) 0 (X.quadratic hω B) =
    X.quadratic hω (A * B - B * A) := by
  rw [X.quadratic_eq hω (Module.finBasis ℂ E) B, map_smul, map_sum,
    X.quadratic_eq hω (Module.finBasis ℂ E) (A * B - B * A)]
  simp only [← normal_apply, X.quadratic_normal hω hA _ _ 0 le_rfl, ite_true,
    Finset.sum_add_distrib, LinearMap.sub_apply, Module.End.mul_apply, map_sub,
    Finset.sum_sub_distrib]
  have h := DualPair.contract_skew hω (Module.finBasis ℂ E) hA (X.normal.compl₂ B)
  simp only [LinearMap.compl₂_apply] at h
  rw [h, neg_add_eq_sub]

include hA in
/-- Double pole of two quadratic currents. -/
theorem quadratic_one : mode (W.Y (X.quadratic hω A)) 1 (X.quadratic hω B) =
    (-(ε / 2) * LinearMap.trace ℂ E (A * B)) • W.vacuum := by
  rw [X.quadratic_eq hω (Module.finBasis ℂ E) B, map_smul, map_sum,
    DualPair.trace_eq hω (Module.finBasis ℂ E)]
  simp only [← normal_apply, X.quadratic_normal hω hA _ _ 1 zero_le_one, one_ne_zero, ite_false,
    ite_true, hA, neg_smul, Finset.sum_neg_distrib, ← Finset.sum_smul, Module.End.mul_apply,
    smul_neg, smul_smul, neg_mul]

include hA in
/-- There are no poles of higher order. -/
theorem quadratic_high (n : ℤ) (hn : 2 ≤ n) :
    mode (W.Y (X.quadratic hω A)) n (X.quadratic hω B) = 0 := by
  rw [X.quadratic_eq hω (Module.finBasis ℂ E) B, map_smul, map_sum]
  simp only [← normal_apply, X.quadratic_normal hω hA _ _ n (by omega),
    ite_eq_right (show ¬n = 0 by omega), ite_eq_right (show ¬n = 1 by omega),
    Finset.sum_const_zero, smul_zero]

/-- **Currents of a representation.** A finite-dimensional representation preserving the
contraction acts by quadratic currents, with level `-(ε / 2) tr_E`. -/
def currents {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E)
    (hinv : Preserves ρ ω) : Currents W (-(ε / 2) • traceForm ρ) where
  K := X.quadratic hω ∘ₗ (ρ : 𝔤 →ₗ[ℂ] End ℂ E)
  even _ := X.quadratic_even hω _
  weight _ := X.quadratic_weight hω _
  simple x y := (X.quadratic_zero hω (A := ρ x) (B := ρ y) (hinv x)).trans
    (congrArg (X.quadratic hω) (ρ.map_lie x y).symm)
  double x y := X.quadratic_one hω (A := ρ x) (B := ρ y) (hinv x)

theorem currents_K {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E)
    (hinv : Preserves ρ ω) (x : 𝔤) : (X.currents hω ρ hinv).K x = X.quadratic hω (ρ x) := rfl

/-- An endomorphism that commutes with the representation, with vanishing mixed traces, gives a
state with no singular products with the currents. For perfect Lie algebras the mixed traces
vanish by `trace_mul_eq_zero_of_perfect`. -/
theorem quadratic_mem_commutant {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E)
    (hinv : Preserves ρ ω) (hc : ∀ x, Commute (ρ x) B)
    (ht : ∀ x, LinearMap.trace ℂ E (ρ x * B) = 0) :
    X.quadratic hω B ∈ (X.currents hω ρ hinv).commutant := by
  intro x n hn
  rw [currents_K]
  obtain rfl | rfl | h : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · rw [X.quadratic_zero hω (hinv x), (hc x).eq, sub_self, map_zero]
  · rw [X.quadratic_one hω (hinv x), ht, mul_zero, zero_smul]
  · exact X.quadratic_high hω (hinv x) n h

end FreeFields

/-! ### Tensor products -/

variable {ω : LinearMap.BilinForm ℂ E} {η : LinearMap.BilinForm ℂ E'}

/-- Free fields of the same parity on the two factors of a tensor product. -/
def FreeFields.tensor {p : ZMod 2} {U : Space M} {W : Space N} (X : FreeFields p U.va ω)
    (Z : FreeFields p W.va η) : FreeFields p (U.tensor W).va (orthogonalSum ω η) where
  translation := (U.tensor W).cov
  q := ((TensorProduct.mk ℂ M N).flip W.va.vacuum) ∘ₗ X.q ∘ₗ LinearMap.fst ℂ E E' +
    (TensorProduct.mk ℂ M N U.va.vacuum) ∘ₗ Z.q ∘ₗ LinearMap.snd ℂ E E'
  parity u := Submodule.add_mem _
    (TensorVA.tmul_mem_tenParity U.va W.va (X.parity u.1)
      (by rw [sub_self]; exact W.va.vacuum_parity))
    (TensorVA.tmul_mem_tenParity U.va W.va U.va.vacuum_parity
      (by rw [sub_zero]; exact Z.parity u.2))
  weight u := Submodule.add_mem _
    (by simpa only [add_zero] using!
      tmul_mem_tenGrading_add U.va W.va (X.weight u.1) W.va.vacuum_mem)
    (by simpa only [zero_add] using!
      tmul_mem_tenGrading_add U.va W.va U.va.vacuum_mem (Z.weight u.2))
  product u v n hn := by
    change mode ((U.tensor W).va.Y (X.q u.1 ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.q u.2)) n
      (X.q v.1 ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.q v.2) =
        if n = 0 then (ω u.1 v.1 + η u.2 v.2) • (U.va.vacuum ⊗ₜ[ℂ] W.va.vacuum) else 0
    rw [map_add, tensor_mode_add_parity _ (Z.parity u.2) _ (X.parity v.1),
      tensor_mode_add_parity _ (Z.parity u.2) _ U.va.vacuum_parity, X.product _ _ n hn,
      Z.product _ _ n hn, (W.va.creation _).2 n hn, (U.va.creation _).2 n hn,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_zero, add_zero, zero_add,
      koszul_zero_right, one_smul]
    split
    · rw [add_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    · rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  symm u v := by
    rw [orthogonalSum_apply, orthogonalSum_apply, X.symm, Z.symm, mul_add]

namespace FreeFields

variable {p : ZMod 2} {U : Space M} {W : Space N} (X : FreeFields p U.va ω)
  (Z : FreeFields p W.va η)

/-- The free fields of the first summand act on the first factor. -/
theorem tensor_mode_left (u : E) (n : ℤ) (x : M) (y : N) :
    mode ((U.tensor W).va.Y ((X.tensor Z).q (u, 0))) n (x ⊗ₜ[ℂ] y) =
      mode (U.va.Y (X.q u)) n x ⊗ₜ[ℂ] y := by
  change mode ((U.tensor W).va.Y (X.q u ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.q 0)) n _ = _
  rw [map_zero, TensorProduct.tmul_zero, add_zero]
  exact tenY_left_unit U.va W.va _ x y _

/-- The free fields of the second summand act on the second factor, with a sign. -/
theorem tensor_mode_right (v : E') (n : ℤ) {r : ZMod 2} {x : M} (hx : x ∈ U.va.parity r) (y : N) :
    mode ((U.tensor W).va.Y ((X.tensor Z).q (0, v))) n (x ⊗ₜ[ℂ] y) =
      koszul p r • (x ⊗ₜ[ℂ] mode (W.va.Y (Z.q v)) n y) := by
  change mode ((U.tensor W).va.Y (X.q 0 ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] Z.q v)) n _ = _
  rw [map_zero, TensorProduct.zero_tmul, zero_add]
  exact tenY_right_unit_parity U.va W.va (Z.parity v) hx y _

end FreeFields

end
end VOA.AffineGeneral.Gauging
