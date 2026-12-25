/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.ChevalleyDual
import VOA.Examples.TypeACosetTwoLabelPieces
import VOA.Examples.TypeACosetWeylPairing
import VOA.Modules.PairingDuality

/-!
# The graded dimensions of the modules of `W_N` with two labels

Let `N = n + 2`, let `α` be an irrational parameter, and let `ν`, `ν'` be dominant weights.  Let
`T_{ν,ν'}` be the module of `W_N` that the vector `1` generates in the Fock module of momentum
`(α + 1) ν − ν'` (`Examples.WNTwoLabels`).

**Theorem** (`Miura.finrank_twoLabelSub`).  The graded dimensions of `T_{ν,ν'}` are the coefficients
of

  `∑_τ sgn(τ) q^{⟨ν' + ρ − τ(ν' + ρ), ν + ρ⟩} / ∏_j (1 − q^j)^{N−1}`

(`Examples.WNTwoLabelCount`).

## The proof

The proof uses the coset construction.  Every irrational parameter is `α = −1/(k + N + 1)` for an
irrational level `k`.  Let `F` be the irreducible representation of `𝔰𝔩_N` with the highest weight
`λ`, `ν' = −λ ∘ rev`, and `A` the multiplicity space of the weight `μ`, `ν = −μ ∘ rev`, in
`V^k(F) ⊗ M_w`, for a spectral flow `M_w` of `L₁(𝔰𝔩_N)`.  The graded dimensions of `A` are known.
The Miura map takes `A` injectively to polynomials in the bosons, intertwines the coset with `W_N`,
and its image contains `T_{ν,ν'}` (`Examples.TypeACosetTwoLabelPieces`).

It remains to show that the image is `T_{ν,ν'}` (`range_weylPhi_of_pairing`).  The representation
`F` has a contravariant form, so `A` has a pairing with itself.  It is nondegenerate, and the
annihilator of a subspace that is stable under the coset is stable under the coset
(`Examples.TypeACosetWeylPairing`).  So the polynomials of the annihilator of the preimage of
`T_{ν,ν'}` form a submodule for `W_N`.  If it is not zero, it contains the vector `1`, because the
level is irrational.  But `1` is the image of the vector of the lowest degree of `A`, which spans
the piece of this degree, and this vector has a nonzero pairing with itself, while it lies in the
preimage of `T_{ν,ν'}`.  So the annihilator is zero, and by the finite dimensions of the pieces the
preimage of `T_{ν,ν'}` is `A` (`Modules.PairingDuality`).

## Main declarations

* `CosetState`, `multAct`, `multPairing`, `multPairing_annihilator`.
* **`range_weylPhi_of_pairing`**, `finrank_twoLabelSub_of_pairing`.
* **`Miura.finrank_twoLabelSub`**.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl TypeAWeyl.Action WeakModule
open scoped TensorProduct
open Module (End finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ## §1  The polynomials of a multiplicity space -/

section Duality

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ) (hk : k + (slD n).h ≠ 0)
  {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)
  {J : Type*} [Finite J] {b : Module.Basis J ℂ F} {δ : J → ℕ} {c₀ : ℂ} {j₀ : J}
  {lam μ : Fin (n + 2) → ℤ}
  (H : (weylInduced n k hk hz).Weights b δ c₀ j₀ fun t => (lam t : ℂ) - mean lam)
  (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0) {v : V} (hv : Extremal W B (μ - lam - w) v)
  (hμ : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) {α : ℂ} {hα : α + 1 ≠ 0} (hW : CosetIsW C k hk α hα)
  {φ : F} (hE : (repAction σ).Irreducible) (hφ : IsHighestVector σ lam φ)
  (hirr : ∀ q : ℚ, k ≠ q) (hdom : ∀ r s : Fin (n + 2), r < s → μ s ≤ μ r)
  {η : J → Fin (n + 2) → ℤ} {c : ℂ}
  (hη : ∀ j t, (weylInduced n k hk hz).e t t (b j) = ((η j t : ℂ) - c) • b j)
  (hhigh : ∀ f : F, (∀ r s, r < s → (weylInduced n k hk hz).e r s f = 0) → ∃ a : ℂ, f = a • b j₀)
  {θ : V →ₗ[ℂ] V} {P : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hP : FlowPairing C hi θ P)

variable (α) (hα) in
/-- The pairs of a vector of the coset and a state of `W_N` that is its Miura image. -/
abbrev CosetState : Type _ :=
  {p : ((baseFactor C).diag k).invariants × WState α hα n //
    relOp (k + ((n + 2 : ℕ) : ℂ)) B (wPoly α hα n p.2) (1 ⊗ₜ[ℂ] W.vacuum) =
      (baseFactor C).miura k hk (SecondFactor.emb V k p.1.1)}

/-- The products with the vectors of the coset on a multiplicity space. -/
def multAct (μ : Fin (n + 2) → ℤ) (p : CosetState C k hk α hα) (m : ℤ) :
    End ℂ (weylMultiplicity C hi w k σ μ) :=
  (weylCosetAct C hi w k hk hz p.1.1.1 m).restrict
    fun _ hu => weylCosetAct_mem C hi w k hk hz p.1.1.2 m hu

/-- The pairing of a multiplicity space with itself. -/
def multPairing (β : F →ₗ[ℂ] F →ₗ[ℂ] ℂ)
    (hβ : ∀ x e e', β (σ x e) e' = -β e (σ (chevalley _ x) e')) (P : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (μ : Fin (n + 2) → ℤ) :
    weylMultiplicity C hi w k σ μ →ₗ[ℂ] weylMultiplicity C hi w k σ μ →ₗ[ℂ] ℂ :=
  (weylFlowPairing k β hβ P).domRestrict₁₂ _ _

variable {β : F →ₗ[ℂ] F →ₗ[ℂ] ℂ} (hβ : ∀ x e e', β (σ x e) e' = -β e (σ (chevalley _ x) e'))

include hW hP in
/-- **The annihilator of a subspace of a multiplicity space that is stable under the coset** is
stable under the coset. -/
theorem multPairing_annihilator (S : Submodule ℂ (weylMultiplicity C hi w k σ μ))
    (hS : ∀ (p : CosetState C k hk α hα) (m : ℤ), ∀ y ∈ S, multAct C hi w k hk hz μ p m y ∈ S)
    (x : weylMultiplicity C hi w k σ μ) (hx : ∀ y ∈ S, multPairing C hi w k β hβ P μ x y = 0)
    (p : CosetState C k hk α hα) (m : ℤ) :
    ∀ y ∈ S, multPairing C hi w k β hβ P μ (multAct C hi w k hk hz μ p m x) y = 0 := by
  have h1 : ∀ c ∈ ((baseFactor C).diag k).invariants, ∀ (m : ℤ),
      ∀ X ∈ S.map (weylMultiplicity C hi w k σ μ).subtype,
        weylCosetAct C hi w k hk hz c m X ∈ S.map (weylMultiplicity C hi w k σ μ).subtype := by
    rintro c hc m _ ⟨y, hy, rfl⟩
    obtain ⟨u, hu⟩ := hW.mem c hc
    exact ⟨_, hS ⟨(⟨c, hc⟩, u), hu⟩ m y hy, rfl⟩
  intro y hy
  exact weylFlowPairing_annihilator C hi w k hk β hβ hP hz hz h1 p.1.1.2 m (U := x.1)
    (by rintro _ ⟨y, hy, rfl⟩; exact hx y hy) y.1 ⟨y, hy, rfl⟩

include hE hφ hirr hdom hη hhigh hW hP in
/-- **The polynomials of the multiplicity space of the weight `μ`** form the module `T_{ν,ν'}` of
`W_N` with the two labels `ν = −μ ∘ rev` and `ν' = −λ ∘ rev`, at every irrational level, if the
second factor has a contravariant pairing. -/
theorem range_weylPhi_of_pairing : LinearMap.range (weylPhi C hi w k hk hz H hk1 hv hμ) =
    (twoLabelSub α hα n (dualWeight μ) (dualWeight lam)).carrier := by
  obtain ⟨β, hβ0, hβ⟩ := exists_contravariant_form hE hφ
  obtain ⟨D₀, hD₀⟩ := exists_extremalDegree w hμ
  obtain ⟨u, hu, hu1⟩ :=
    exists_weylPhi_one C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh hD₀
  have hinj := weylPhi_injective' C hi w k hk hz H hk1 hv hμ hE hφ hirr hη hhigh
  have hG := iSup_multPiece C hi w k hk hz (μ := μ) hE hφ
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu1
    exact zero_ne_one hu1
  -- the pairing of the multiplicity space with itself
  have hQ : ∀ d d', d ≠ d' → ∀ x ∈ multPiece C hi w k hk hz μ d,
      ∀ y ∈ multPiece C hi w k hk hz μ d', multPairing C hi w k β hβ P μ x y = 0 :=
    fun d d' hd x hx y hy => weylFlowPairing_eq_zero C hi w k hk β hβ hP hz hz hd hx hy
  have hnd : ∀ x, multPairing C hi w k β hβ P μ x = 0 → x = 0 := fun x hx =>
    Subtype.ext (eq_zero_of_weylFlowPairing C hi w k hk β hβ hP hz hirr hE hβ0
      (rep_integral hE hφ) x.2 fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩)
  have hone : ∀ y ∈ multPiece C hi w k hk hz μ D₀, ∃ c : ℂ, y = c • u := fun y hy => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u, hu⟩ : multPiece C hi w k hk hz μ D₀)
      fun h => hu0 (congrArg Subtype.val h)).mp
        (finrank_multPiece_lowest C hi w k hk hz hμ hE hφ hirr hdom hD₀) ⟨y, hy⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hne := GradedCount.pairing_ne_zero hQ hG hu hone fun h => hu0 (hnd u h)
  -- the preimage of `T` has a trivial annihilator
  let T := twoLabelSub α hα n (dualWeight μ) (dualWeight lam)
  have hann : ∀ x, (∀ y ∈ T.carrier.comap (weylPhi C hi w k hk hz H hk1 hv hμ),
      multPairing C hi w k β hβ P μ x y = 0) → x = 0 := fun x hx =>
    eq_zero_of_annihilates (ι := CosetState C k hk α hα)
      (A := wFock α hα n (twoLabelMomentum α (dualWeight μ) (dualWeight lam)))
      (Φ := weylPhi C hi w k hk hz H hk1 hv hμ) (Φ' := weylPhi C hi w k hk hz H hk1 hv hμ)
      (st := fun p => p.1.2) (act := multAct C hi w k hk hz μ) (act' := multAct C hi w k hk hz μ)
      (Q := multPairing C hi w k β hβ P μ) (o := (1 : FockN (n + 2))) hinj
      (fun x => (hW.onto _ (wPoly_mem x)).elim fun a ha => ⟨⟨(a, x), ha⟩, rfl⟩)
      (fun p m u => weylPhi_mode C hi w k hk hz H hk1 hv hμ hW p.1.1.2 p.2 m u)
      (fun p m u => weylPhi_mode C hi w k hk hz H hk1 hv hμ hW p.1.1.2 p.2 m u)
      (multPairing_annihilator C hi w k hk hz hW hP hβ)
      (fun _ h1 h2 => one_mem_of_le_range C hi w k hk hz H hk1 hv hμ hW hφ hirr hdom h1 h2)
      (T := T) (one_mem_twoLabelSub α hα n (dualWeight μ) (dualWeight lam)) hu1 hu1 hne hx
  refine le_antisymm ?_ (twoLabelSub_le_range C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη
    hhigh)
  have htop := GradedCount.eq_top_of_pairing hQ hG (multPiece_finite C hi w k hk hz hE hφ)
    (GradedCount.le_iSup_inf hG (E := cosetL0 C hi w k hk hz hW.vector_mem μ)
      (c := fun d : ℕ => (d : ℂ) + cosetShift k z w μ)
      (fun _ _ h => Nat.cast_injective (add_right_cancel h))
      (cosetL0_multPiece C hi w k hk hz hk1 hW.vector_mem) fun x hx => ?_) hann
  · rintro _ ⟨x, rfl⟩
    exact (htop ▸ Submodule.mem_top : x ∈ T.carrier.comap (weylPhi C hi w k hk hz H hk1 hv hμ))
  · obtain ⟨a, ha⟩ := hW.mem _ hW.vector_mem
    exact Submodule.mem_comap.mpr (Set.mem_of_eq_of_mem
      (weylPhi_mode C hi w k hk hz H hk1 hv hμ hW hW.vector_mem ha 1 x) (T.act_mem a 1 hx))

include hE hφ hirr hdom hη hhigh hW hP H hk1 hv hμ in
/-- **The graded dimensions of `T_{ν,ν'}`**, `ν = −μ ∘ rev`, `ν' = −λ ∘ rev`, from the dimensions of
the multiplicity space. -/
theorem finrank_twoLabelSub_of_pairing (d : ℕ) :
    (finrank ℂ ((twoLabelSub α hα n (dualWeight μ) (dualWeight lam)).carrier ⊓
      gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) : ℤ) =
        twoLabelCount (labelWeight (dualWeight μ)) (labelWeight (dualWeight lam)) d := by
  obtain ⟨D₀, hD₀⟩ := exists_extremalDegree w hμ
  obtain ⟨u, -, hu⟩ := exists_weylPhi_one C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh hD₀
  have hinj := weylPhi_injective' C hi w k hk hz H hk1 hv hμ hE hφ hirr hη hhigh
  have h1 := GradedCount.map_piece (iSup_multPiece C hi w k hk hz (μ := μ) hE hφ)
    (gradingWN_iSup_eq_top (n + 2)) (cosetL0_multPiece C hi w k hk hz hk1 hW.vector_mem)
    (fock_degree α hα _) (weylPhi_cosetL0 C hi w k hk hz H hk1 hv hμ hW) hinj
    (multPiece_eq_bot C hi w k hk hz hμ hE hφ hirr hdom hD₀)
    (multPiece_ne_bot C hi w k hk hz hμ hE hφ hirr hdom hD₀) (x₀ := u)
    (hu.symm ▸ vacuumN_mem_gradingWN (n + 2)) (by
      rintro rfl
      rw [map_zero] at hu
      exact zero_ne_one hu) d
  rw [range_weylPhi_of_pairing C hi w k hk hz H hk1 hv hμ hW hE hφ hirr hdom hη hhigh hP] at h1
  rw [← h1, ← finrank_multPiece_add C hi w k hk hz hμ hE hφ hirr hdom hD₀ d]
  exact congrArg Nat.cast (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ hinj (multPiece C hi w k hk hz μ (D₀ + d)))).symm

end Duality

end

end VOA.DSSln

/-! ## §2  The dimensions of the modules with two labels -/

namespace VOA.Miura

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent
open DSSln HeisenbergN WeakModule TypeAWeyl TypeAWeyl.Action
open Module (End finrank)

noncomputable section

/-- **The graded dimensions of the modules of `W_N` with two labels**, for dominant weights at every
irrational parameter: they are the coefficients of the character with two labels. -/
theorem finrank_twoLabelSub {n : ℕ} {α : ℂ} {hα : α + 1 ≠ 0} (hκ : ∀ x : ℚ, α + 1 ≠ x)
    {ν ν' : Fin (n + 2) → ℤ} (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (hν' : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν' b ≤ ν' a) (d : ℕ) :
    (finrank ℂ ((twoLabelSub α hα n ν ν').carrier ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) : ℤ) = twoLabelCount (labelWeight ν) (labelWeight ν') d := by
  obtain ⟨k, hk, rfl⟩ := exists_irrational_level n hκ
  have hdom : ∀ {ν : Fin (n + 2) → ℤ}, (∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) →
      ∀ r s : Fin (n + 2), r < s → dualWeight ν s ≤ dualWeight ν r := fun hν r s hrs => by
    rw [dualWeight_apply, dualWeight_apply, neg_le_neg_iff]
    exact le_of_step hν (Fin.rev_le_rev.mpr hrs.le)
  obtain ⟨F, _, _, ρ, φ, _, hE, hφ⟩ := exists_irreducible_rep (hdom hν')
  -- a weight with the right sum of the entries
  let w : Fin (n + 2) → ℤ := Pi.single 0 (∑ i, dualWeight ν i - ∑ i, dualWeight ν' i)
  have hμ : ∑ i, dualWeight ν i = ∑ i, dualWeight ν' i + ∑ i, w i := by
    rw [Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _)]
    ring
  obtain ⟨z, hz⟩ := exists_repCasimir ρ hE
  obtain ⟨v, hv⟩ := exists_extremal (l1_cartanModel n) (dualWeight ν - dualWeight ν' - w)
    (sum_sub_sub_eq_zero hμ)
  have h := weylWeights_elim k.val (traceLevel_shift k) hz hE hφ fun _ _ _ _ _ _ H hη hhigh =>
    finrank_twoLabelSub_of_pairing (l1_cartanModel n) (l1_integral n) w k.val (traceLevel_shift k)
      hz H (traceLevel_shift_one k) hv hμ (coset_isW hk) hE hφ hk (hdom hν) hη hhigh
      (l1_flowPairing n) d
  rwa [dualWeight_dualWeight, dualWeight_dualWeight] at h

end

end VOA.Miura
