/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.ModeStabilizer
import VOA.Examples.DSSlnMiuraInjective
import VOA.Examples.MiuraSumBoson

/-!
# The cohomology of the complex of `𝔰𝔩_N` is the Miura algebra `W_N`

Let the complex of `𝔰𝔩_N` be freely generated, `N ≥ 1`, and `α = ℓ + N − 1` with `α + 1 ≠ 0`.
The Miura map on the cohomology is injective and preserves the vacuum and all the products
(`Examples.DSSlnMiuraInjective`, `Examples.DSSlnMiuraProducts`).  Its image `A` is the algebra
`W_N = Miura.wAlgebra`, the commutant of the Heisenberg current `W^(1)` in the Miura algebra
(`commutant_le_imS`, `imS_le_subalgebra`, `imS_le_com`).  So the Miura map is an isomorphism from
the cohomology onto `W_N` that preserves the vacuum and all the products (`cohEquivW`).  For the
complex of `V^ℓ(𝔰𝔩_N)` see `Examples.DSSlnWAlgebra`.

## The argument

The images `U_k` of the closed generators are the coefficients of the product of the operators
`t + Y_a + α∂` over the centred bosons `Y_a` (`Examples.DSSlnMiuraImage`).  They commute with
`W^(1)` because the centred bosons do (`tseq_ybos_mem_com`).  Writing the centred bosons as the
bosons minus their mean expresses each `U_k` through the Miura generators and polynomials in the
modes of the mean (`tseq_ybos_eq`), so the `U_k` lie in the Miura algebra.  Hence `A` lies in
`W_N`.

Conversely let `B` be the span of the products of a polynomial in the modes of the sum boson and
an element of `A` (`sumImS`).  The modes of `W^(1)` preserve `B`, and so do the modes of the
elements of `A`, which commute with `W^(1)` and preserve `A`.  By the separation of the mean in
the opposite direction (`DSSln.gen_decouple`) the Miura generators are sums of such products, so
the Miura algebra lies in `B` (`Core.ModeStabilizer`).  A state of `B` that commutes with `W^(1)`
is fixed by the retraction onto the traceless bosons, which maps `B` to `A`
(`Miura.retractN_eq_self`).  Hence `W_N` lies in `A`.

## Main declarations

* `DSSln.tseq_map`, `tseq_ybos_eq` — the coefficients over the centred bosons in terms of the
  Miura generators.
* `DSSln.Data.imS`, `imS_le_com`, `imS_le_subalgebra` — the image lies in `W_N`.
* `DSSln.Data.sumImS`, `subalgebra_le_sumImS`, `commutant_le_imS` — `W_N` lies in the image.
* `DSSln.Data.cohEquivW`, `cohEquivW_vacuum`, `cohEquivW_smul` — **the cohomology is `W_N`.**
-/

namespace VOA.DSSln

open MvPolynomial HeisenbergN Miura KoszulSlots

noncomputable section

variable {N : ℕ}

/-! ## §1  Coefficients of products of operators -/

/-- The coefficients of a product of operators `t + ξ_a + α∂` commute with an algebra map that
intertwines the derivations. -/
theorem tseq_map {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (d : Derivation ℂ R R) (d' : Derivation ℂ S S) (φ : R →ₐ[ℂ] S)
    (hφ : ∀ x, d' (φ x) = φ (d x)) (α : ℂ) (ξ : ℕ → R) (ξ' : ℕ → S)
    (hξ : ∀ a, ξ' a = φ (ξ a)) :
    ∀ L j, MiuraStep.tseq d' α ξ' L j = φ (MiuraStep.tseq d α ξ L j) := by
  intro L
  induction L with
  | zero =>
    intro j
    rw [MiuraStep.tseq_zero, MiuraStep.tseq_zero, apply_ite φ, map_one, map_zero]
  | succ L ih =>
    intro j
    simp only [MiuraStep.tseq_succ, MiuraStep.tstep, ih, hφ, hξ, map_add, map_mul, map_smul,
      apply_ite φ, map_zero]

/-- The coefficient of `t^L` in a product of `L + 1` operators `t + ξ_a + α∂`. -/
theorem tseq_pred {R : Type*} [CommRing R] [Algebra ℂ R] (d : Derivation ℂ R R) (α : ℂ)
    (ξ : ℕ → R) : ∀ L, MiuraStep.tseq d α ξ (L + 1) L = ∑ a ∈ Finset.range (L + 1), ξ a := by
  intro L
  induction L with
  | zero => simp [MiuraStep.tseq_succ, MiuraStep.tstep, MiuraStep.tseq_zero]
  | succ L ih =>
    rw [MiuraStep.tseq_succ, MiuraStep.tstep, ite_eq_right (Nat.succ_ne_zero L),
      Nat.add_sub_cancel, ih, MiuraStep.tseq_self, Derivation.map_one_eq_zero, smul_zero,
      add_zero, mul_one, Finset.sum_range_succ _ (L + 1)]

theorem tseq_sumMapN (α : ℂ) {η : FockN N} {p : FockN 1} (hp : η = sumMapN N p) (i j : ℕ) :
    MiuraStep.tseq (dN N) α (fun _ => η) i j =
      sumMapN N (MiuraStep.tseq (dN 1) α (fun _ => p) i j) :=
  tseq_map (dN 1) (dN N) (sumMapN N) (dN_sumMapN N) α (fun _ => p) (fun _ => η) (fun _ => hp) i j

theorem Xbar_eq : Xbar N = sumMapN N ((1 / (N : ℂ)) • X (0, 0)) := by
  rw [map_smul, sumMapN_X, Xbar]

theorem neg_Xbar_eq : -Xbar N = sumMapN N (-((1 / (N : ℂ)) • X (0, 0))) := by
  rw [map_neg, ← Xbar_eq]

theorem sum_theta_snd (t : Fin N) : ∑ b : Fin N, theta t b = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos t).ne'
  simp only [theta, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hN, sub_self]

theorem sum_theta_rev (b : Fin N) : ∑ i : Fin N, theta (Fin.rev i) b = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos b).ne'
  simp only [theta, Fin.rev_rev, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hN, sub_self]

/-- The centred bosons add up to zero. -/
theorem sum_ybos : ∑ a ∈ Finset.range N, (ybos a : FockN N) = 0 := by
  rw [Finset.sum_range]
  have e : ∀ i : Fin N, (ybos i.val : FockN N) = ∑ b, theta (Fin.rev i) b • X (0, b) :=
    fun i => by rw [ybos, dite_eq_left i.isLt, bpoly]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_smul, sum_theta_rev, zero_smul]

/-- The coefficient `U_1` of the product over the centred bosons vanishes. -/
theorem tseq_ybos_pred (α : ℂ) (hN : N ≠ 0) : MiuraStep.tseq (dN N) α ybos N (N - 1) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, tseq_pred, sum_ybos]

/-- **The coefficients of the product over the centred bosons in terms of the Miura generators**
and of polynomials in the modes of the mean of the bosons. -/
theorem tseq_ybos_eq (α : ℂ) (j : ℕ) :
    MiuraStep.tseq (dN N) α ybos N j = ∑ i ∈ Finset.range (N + 1), Miura.gen α N (N - i) *
      sumMapN N (MiuraStep.tseq (dN 1) α (fun _ => -((1 / (N : ℂ)) • X (0, 0))) i j) := by
  have h := MiuraStep.tseq_add (dN N) α (fun a => ybos a + Xbar N) (-Xbar N) N j
  simp only [add_neg_cancel_right] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← tseq_congr (dN N) α (bosN N) (fun a => ybos a + Xbar N) N (fun a ha => by
      rw [bosN, dite_eq_left ha, ybos_add_Xbar ha]),
    tseq_gen (N := N) α N le_rfl i hi', embN_self, tseq_sumMapN α neg_Xbar_eq]

/-! ## §2  The centred bosons commute with the sum boson -/

section Com

variable (α : ℂ) (hα : α + 1 ≠ 0)

/-- The states of the bosons that commute with `W^(1)`. -/
abbrev Com1 : Submodule ℂ (FockN N) :=
  ModeCommutant.commutant (Miura.ambient α hα N) {Miura.gen α N 1}

theorem ybos_mem_com (a : ℕ) : (ybos a : FockN N) ∈ Com1 α hα := by
  rw [Com1, mem_commutant_gen_one_iff N α hα]
  intro m
  unfold ybos
  split_ifs with h
  · rw [bpoly, map_sum]
    simp only [Derivation.map_smul, sumDerivN_X]
    rw [← Finset.sum_smul, sum_theta_snd, zero_smul]
  · exact map_zero _

/-- **The coefficients of the product over the centred bosons commute with `W^(1)`.** -/
theorem tseq_ybos_mem_com (α' : ℂ) :
    ∀ L j, MiuraStep.tseq (dN N) α' ybos L j ∈ Com1 α hα := by
  intro L
  induction L with
  | zero =>
    intro j
    rw [MiuraStep.tseq_zero]
    split_ifs
    · exact ModeCommutant.vacuum_mem _ _
    · exact Submodule.zero_mem _
  | succ L ih =>
    intro j
    rw [MiuraStep.tseq_succ, MiuraStep.tstep]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.smul_mem _ _ ?_)
    · split_ifs
      · exact Submodule.zero_mem _
      · exact ih _
    · rw [ybos_mul α hα]
      exact ModeCommutant.smul_mem (ybos_mem_com α hα L) (-1) (ih j)
    · rw [dN_eq_T α hα, PreVertexAlgebra.T_apply]
      exact ModeCommutant.smul_mem (ih j) (-2) (ModeCommutant.vacuum_mem _ _)

/-- **The coefficients of the product over the centred bosons lie in the Miura algebra.** -/
theorem tseq_ybos_mem_subalgebra (j : ℕ) :
    MiuraStep.tseq (dN N) α ybos N j ∈ (Miura.subalgebra α hα N).carrier := by
  rw [tseq_ybos_eq]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_comm]
  exact sumMapN_mul_mem N α hα (fun m y hy => (Miura.subalgebra α hα N).smul_mem _
    (Miura.gen_mem_subalgebra α hα N 1) _ _ hy) _ (Miura.gen_mem_subalgebra α hα N _)

end Com

theorem wordOf_single (ν : Slot3 N) : wordOf (Finsupp.single ν 1) = [ofLex ν] := by
  rw [wordOf, Finsupp.support_single ν one_ne_zero, Finset.sort_singleton, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Finsupp.single_eq_same, List.replicate_one]

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ) (hF : D.Free) (hα : ℓ + N - 1 + 1 ≠ 0)

/-- The monomial of one closed generator is the generator. -/
theorem wState_single (d : Fin (N - 1)) :
    D.wState (Finsupp.single (toLex (d, 0)) 1) = D.Wgen d := by
  have h := KoszulSlots.sprod_single_add (powOp D.slotW) (a := toLex (d, 0)) (t := 1)
    (f := (0 : Slot3 N →₀ ℕ)) (fun c hc => by simp at hc) one_ne_zero
  rw [add_zero, KoszulSlots.sprod_zero, mul_one] at h
  rw [wState, h, powOp, pow_one]
  change W.smul (D.Wgen d) (-((0 : ℕ) : ℤ) - 1) W.vacuum = D.Wgen d
  rw [show -((0 : ℕ) : ℤ) - 1 = -1 by norm_num]
  exact SuperVertexAlgebra.smul_neg_one_vacuum W (D.Wgen d)

theorem Wgen_mem_wSpan (d : Fin (N - 1)) : D.Wgen d ∈ D.wSpan := by
  rw [← D.wState_single d]
  exact Submodule.subset_span ⟨_, rfl⟩

/-! ## §3  The image of the Miura map lies in `W_N` -/

/-- The image of the Miura map on the cohomology: the images of the span of the monomials in
the closed generators. -/
def imS : Submodule ℂ (FockN N) := D.wSpan.map (D.miura hF)

theorem miuraCoh_mem_imS (a : (D.differential 1).Coh) : D.miuraCoh hF a ∈ D.imS hF := by
  obtain ⟨w, rfl⟩ := (Data.cohEquiv hF).surjective a
  rw [D.miuraCoh_cohEquiv hF]
  exact Submodule.mem_map_of_mem w.2

theorem exists_miuraCoh {x : FockN N} (hx : x ∈ D.imS hF) : ∃ a, D.miuraCoh hF a = x := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨Data.cohEquiv hF ⟨w, hw⟩, D.miuraCoh_cohEquiv hF _⟩

theorem one_mem_imS : (1 : FockN N) ∈ D.imS hF := by
  rw [← D.miuraCoh_vacuum hF]
  exact D.miuraCoh_mem_imS hF _

/-- The image is closed under all the products. -/
theorem smul_mem_imS {x y : FockN N} (hx : x ∈ D.imS hF) (hy : y ∈ D.imS hF) (n : ℤ) :
    (Miura.ambient (ℓ + N - 1) hα N).smul x n y ∈ D.imS hF := by
  obtain ⟨a, rfl⟩ := D.exists_miuraCoh hF hx
  obtain ⟨b, rfl⟩ := D.exists_miuraCoh hF hy
  have h := D.miuraCoh_smul hF hα a b n
  change mode ((FV (ℓ + N - 1) hα N).Y (D.miuraCoh hF a)) n (D.miuraCoh hF b) ∈ D.imS hF
  rw [← h]
  exact D.miuraCoh_mem_imS hF _

include hα in
theorem uGen_mem_imS (d : Fin (N - 1)) : D.uGen hF d ∈ D.imS hF := by
  have h := D.miura_wState hF hα (Finsupp.single (toLex (d, 0)) 1)
  rw [wordOf_single] at h
  have e : CreationWord.state (FV (ℓ + N - 1) hα N) (D.uGen hF) [ofLex (toLex (d, 0))] =
      D.uGen hF d := by
    change (FV (ℓ + N - 1) hα N).smul (D.uGen hF d) (-((0 : ℕ) : ℤ) - 1)
      (FV (ℓ + N - 1) hα N).vacuum = _
    rw [show -((0 : ℕ) : ℤ) - 1 = -1 by norm_num]
    exact SuperVertexAlgebra.smul_neg_one_vacuum _ _
  rw [← e, ← h]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩)

theorem uGen_mem_com (d : Fin (N - 1)) : D.uGen hF d ∈ Com1 (ℓ + N - 1) hα := by
  rw [uGen, D.miura_Wgen hF d]
  exact tseq_ybos_mem_com (ℓ + N - 1) hα _ _ _

theorem uGen_mem_subalgebra (d : Fin (N - 1)) :
    D.uGen hF d ∈ (Miura.subalgebra (ℓ + N - 1) hα N).carrier := by
  rw [uGen, D.miura_Wgen hF d]
  exact tseq_ybos_mem_subalgebra (ℓ + N - 1) hα _

theorem state_mem_com (w : List (Fin (N - 1) × ℕ)) :
    CreationWord.state (FV (ℓ + N - 1) hα N) (D.uGen hF) w ∈ Com1 (ℓ + N - 1) hα := by
  induction w with
  | nil => exact ModeCommutant.vacuum_mem _ _
  | cons a w ih =>
    change (Miura.ambient (ℓ + N - 1) hα N).smul (D.uGen hF a.1) (-(a.2 : ℤ) - 1)
      (CreationWord.state (FV (ℓ + N - 1) hα N) (D.uGen hF) w) ∈ _
    exact ModeCommutant.smul_mem (D.uGen_mem_com hF hα a.1) _ ih

theorem state_mem_subalgebra (w : List (Fin (N - 1) × ℕ)) :
    CreationWord.state (FV (ℓ + N - 1) hα N) (D.uGen hF) w ∈
      (Miura.subalgebra (ℓ + N - 1) hα N).carrier := by
  induction w with
  | nil => exact (Miura.subalgebra (ℓ + N - 1) hα N).vacuum_mem
  | cons a w ih =>
    exact (Miura.subalgebra (ℓ + N - 1) hα N).smul_mem _ (D.uGen_mem_subalgebra hF hα a.1) _ _
      ih

/-- **The image commutes with `W^(1)`.** -/
theorem imS_le_com : D.imS hF ≤ Com1 (ℓ + N - 1) hα := by
  rw [imS, Submodule.map_le_iff_le_comap, wSpan, Submodule.span_le]
  rintro _ ⟨ω, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, D.miura_wState hF hα ω]
  exact D.state_mem_com hF hα _

/-- **The image lies in the Miura algebra.** -/
theorem imS_le_subalgebra : D.imS hF ≤ (Miura.subalgebra (ℓ + N - 1) hα N).carrier := by
  rw [imS, Submodule.map_le_iff_le_comap, wSpan, Submodule.span_le]
  rintro _ ⟨ω, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, D.miura_wState hF hα ω]
  exact D.state_mem_subalgebra hF hα _

include hα in
theorem sumDerivN_imS {u : FockN N} (hu : u ∈ D.imS hF) (m : ℕ) : sumDerivN N m u = 0 :=
  (mem_commutant_gen_one_iff N (ℓ + N - 1) hα u).mp (D.imS_le_com hF hα hu) m

include hα in
/-- The coefficients of the product over the centred bosons lie in the image. -/
theorem tseq_ybos_mem_imS (hN : N ≠ 0) {i : ℕ} (hi : i ≤ N) :
    MiuraStep.tseq (dN N) (ℓ + N - 1) ybos N i ∈ D.imS hF := by
  rcases Nat.lt_or_ge i (N - 1) with h | h
  · have hd : N - 2 - i < N - 1 := by omega
    have e : D.uGen hF ⟨N - 2 - i, hd⟩ = MiuraStep.tseq (dN N) (ℓ + N - 1) ybos N i := by
      rw [uGen, D.miura_Wgen hF]
      congr 1
      change N - 2 - (N - 2 - i) = i
      omega
    rw [← e]
    exact D.uGen_mem_imS hF hα _
  · rcases Nat.lt_or_ge i N with h' | h'
    · obtain rfl : i = N - 1 := by omega
      rw [tseq_ybos_pred _ hN]
      exact Submodule.zero_mem _
    · obtain rfl : i = N := by omega
      rw [MiuraStep.tseq_self]
      exact D.one_mem_imS hF

/-! ## §4  `W_N` lies in the image -/

/-- The span of the products of a polynomial in the modes of the sum boson and an element of the
image. -/
def sumImS : Submodule ℂ (FockN N) :=
  LinearMap.range (sumMapN N).toLinearMap * D.imS hF

theorem sumMapN_mul_mem_sumImS (q : FockN 1) {u : FockN N} (hu : u ∈ D.imS hF) :
    sumMapN N q * u ∈ D.sumImS hF :=
  Submodule.mul_mem_mul ⟨q, rfl⟩ hu

theorem sumImS_induction {motive : FockN N → Prop}
    (hmul : ∀ (q : FockN 1) (u : FockN N), u ∈ D.imS hF → motive (sumMapN N q * u))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) {y : FockN N}
    (hy : y ∈ D.sumImS hF) : motive y := by
  refine Submodule.mul_induction_on hy ?_ hadd
  rintro _ ⟨q, rfl⟩ u hu
  exact hmul q u hu

theorem imS_le_sumImS : D.imS hF ≤ D.sumImS hF := fun u hu => by
  simpa using D.sumMapN_mul_mem_sumImS hF 1 hu

theorem one_mem_sumImS : (1 : FockN N) ∈ D.sumImS hF :=
  D.imS_le_sumImS hF (D.one_mem_imS hF)

include hα in
/-- **The retraction onto the traceless bosons maps the products to the image.** -/
theorem retractN_mem_imS (hN : N ≠ 0) {y : FockN N} (hy : y ∈ D.sumImS hF) :
    retractN N y ∈ D.imS hF := by
  refine D.sumImS_induction hF (motive := fun y => retractN N y ∈ D.imS hF) ?_ ?_ hy
  · intro q u hu
    rw [map_mul, retractN_sumMapN N hN, retractN_eq_self N hN (D.sumDerivN_imS hF hα hu),
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hu
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- The modes of `W^(1)` preserve the products. -/
theorem gen_one_mem_stab : Miura.gen (ℓ + N - 1) N 1 ∈
    (Miura.ambient (ℓ + N - 1) hα N).modeStabilizer (D.sumImS hF) := by
  intro n y hy
  refine D.sumImS_induction hF (motive := fun y =>
    (Miura.ambient (ℓ + N - 1) hα N).smul (Miura.gen (ℓ + N - 1) N 1) n y ∈ D.sumImS hF)
    ?_ ?_ hy
  · intro q u hu
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      rw [← sumMapN_X_mul N _ hα, ← mul_assoc, ← map_mul]
      exact D.sumMapN_mul_mem_sumImS hF _ hu
    · rw [smul_gen_one_zero]
      exact Submodule.zero_mem _
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [smul_gen_one_pos, Derivation.leibniz, D.sumDerivN_imS hF hα hu, smul_zero, zero_add,
        sumDerivN_sumMapN, smul_eq_mul, mul_smul_comm, mul_comm u]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (D.sumMapN_mul_mem_sumImS hF _ hu))
  · intro x y hx hy
    rw [PreVertexAlgebra.smul_add_right]
    exact Submodule.add_mem _ hx hy

/-- The modes of the elements of the image preserve the products. -/
theorem imS_le_stab :
    D.imS hF ≤ (Miura.ambient (ℓ + N - 1) hα N).modeStabilizer (D.sumImS hF) := by
  intro u hu n y hy
  refine D.sumImS_induction hF (motive := fun y =>
    (Miura.ambient (ℓ + N - 1) hα N).smul u n y ∈ D.sumImS hF) ?_ ?_ hy
  · intro q v hv
    rw [smul_sumMapN_mul N _ hα (D.imS_le_com hF hα hu)]
    exact D.sumMapN_mul_mem_sumImS hF q (D.smul_mem_imS hF hα hu hv n)
  · intro x y hx hy
    rw [PreVertexAlgebra.smul_add_right]
    exact Submodule.add_mem _ hx hy

/-- The products whose modes preserve the products. -/
abbrev infS : Submodule ℂ (FockN N) :=
  D.sumImS hF ⊓ (Miura.ambient (ℓ + N - 1) hα N).modeStabilizer (D.sumImS hF)

theorem smul_mem_infS {a b : FockN N} (ha : a ∈ D.infS hF hα) (hb : b ∈ D.infS hF hα) (n : ℤ) :
    (Miura.ambient (ℓ + N - 1) hα N).smul a n b ∈ D.infS hF hα :=
  ⟨ha.2 n b hb.1, VertexOperatorAlgebra.smul_mem_modeStabilizer ha.2 hb.2 n⟩

theorem gen_one_mem_infS : Miura.gen (ℓ + N - 1) N 1 ∈ D.infS hF hα := by
  refine ⟨?_, D.gen_one_mem_stab hF hα⟩
  have h := D.sumMapN_mul_mem_sumImS hF (X (0, 0)) (D.one_mem_imS hF)
  rwa [sumMapN_X, mul_one, ← Miura.gen_one] at h

theorem imS_le_infS : D.imS hF ≤ D.infS hF hα :=
  fun _ hu => ⟨D.imS_le_sumImS hF hu, D.imS_le_stab hF hα hu⟩

theorem vacuum_mem_infS : (Miura.ambient (ℓ + N - 1) hα N).vacuum ∈ D.infS hF hα :=
  ⟨D.one_mem_sumImS hF, VertexOperatorAlgebra.vacuum_mem_modeStabilizer _ _⟩

theorem sumMapN_mul_mem_infS (q : FockN 1) {s : FockN N} (hs : s ∈ D.infS hF hα) :
    sumMapN N q * s ∈ D.infS hF hα :=
  sumMapN_mul_mem N _ hα (fun _ _ hy => D.smul_mem_infS hF hα (D.gen_one_mem_infS hF hα) hy _)
    q hs

/-- **The Miura generators lie in the products, and their modes preserve the products.** -/
theorem gen_mem_infS (hN : N ≠ 0) (k : ℕ) : Miura.gen (ℓ + N - 1) N k ∈ D.infS hF hα := by
  rcases Nat.lt_or_ge N k with hk | hk
  · rw [Miura.gen_eq_zero_of_lt _ N k hk]
    exact Submodule.zero_mem _
  · rw [gen_decouple _ hk]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [tseq_sumMapN _ Xbar_eq, mul_comm]
    exact D.sumMapN_mul_mem_infS hF hα _ (D.imS_le_infS hF hα (D.tseq_ybos_mem_imS hF hα hN hi'))

theorem conformalVector_mem_infS (hN : N ≠ 0) :
    (Miura.ambient (ℓ + N - 1) hα N).conformalVector ∈ D.infS hF hα := by
  rw [Miura.conformalVector_eq, PreVertexAlgebra.T_apply]
  have h1 := D.gen_one_mem_infS hF hα
  have h2 := D.gen_mem_infS hF hα hN 2
  have hv := D.vacuum_mem_infS hF hα
  exact Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (D.smul_mem_infS hF hα h1 h1 _))
    (Submodule.smul_mem _ _ (D.smul_mem_infS hF hα h1 hv _))) (Submodule.smul_mem _ _ h2)

/-- **The Miura algebra lies in the products.** -/
theorem subalgebra_le_sumImS (hN : N ≠ 0) :
    (Miura.subalgebra (ℓ + N - 1) hα N).carrier ≤ D.sumImS hF := by
  set A := VertexOperatorAlgebra.stabilizerRestriction (Miura.ambient (ℓ + N - 1) hα N)
    (D.sumImS hF) (D.one_mem_sumImS hF) (D.conformalVector_mem_infS hF hα hN) with hA
  exact (Miura.subalgebra_le_restriction (ℓ + N - 1) hα N A (D.gen_mem_infS hF hα hN)).trans
    inf_le_left

/-- **Every state of `W_N` is the image of a class of the cohomology.** -/
theorem commutant_le_imS (hN : N ≠ 0)
    (x : ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N)
      {Miura.genS (ℓ + N - 1) hα N 1}) :
    ((x : (Miura.subalgebra (ℓ + N - 1) hα N).carrier) : FockN N) ∈ D.imS hF := by
  have h1 : ((x : (Miura.subalgebra (ℓ + N - 1) hα N).carrier) : FockN N) ∈ D.sumImS hF :=
    D.subalgebra_le_sumImS hF hα hN x.1.2
  have h2 : ∀ m, sumDerivN N m ((x : (Miura.subalgebra (ℓ + N - 1) hα N).carrier) : FockN N)
      = 0 := by
    intro m
    have h := x.2 (Miura.genS (ℓ + N - 1) hα N 1) rfl ((m : ℤ) + 1) (by omega)
    have h' : (Miura.ambient (ℓ + N - 1) hα N).smul (Miura.gen (ℓ + N - 1) N 1) ((m : ℤ) + 1)
        ((x : (Miura.subalgebra (ℓ + N - 1) hα N).carrier) : FockN N) = 0 :=
      congrArg Subtype.val h
    rw [smul_gen_one_pos] at h'
    refine (smul_eq_zero.mp h').resolve_left (mul_ne_zero ?_ hα)
    exact_mod_cast Nat.succ_ne_zero m
  rw [← retractN_eq_self N hN h2]
  exact D.retractN_mem_imS hF hα hN h1

/-! ## §5  The isomorphism -/

theorem miuraCoh_mem_subalgebra (a : (D.differential 1).Coh) :
    D.miuraCoh hF a ∈ (Miura.subalgebra (ℓ + N - 1) hα N).carrier :=
  D.imS_le_subalgebra hF hα (D.miuraCoh_mem_imS hF a)

/-- The Miura map on the cohomology, with values in the Miura algebra. -/
def cohToSub : (D.differential 1).Coh →ₗ[ℂ] (Miura.subalgebra (ℓ + N - 1) hα N).carrier :=
  LinearMap.codRestrict _ (D.miuraCoh hF) (D.miuraCoh_mem_subalgebra hF hα)

theorem cohToSub_mem (a : (D.differential 1).Coh) :
    D.cohToSub hF hα a ∈ ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N)
      {Miura.genS (ℓ + N - 1) hα N 1} := by
  intro b hb n hn
  rw [Set.mem_singleton_iff.mp hb]
  apply Subtype.ext
  exact D.imS_le_com hF hα (D.miuraCoh_mem_imS hF a) _ rfl n hn

/-- The Miura map on the cohomology, with values in `W_N`. -/
def cohToW : (D.differential 1).Coh →ₗ[ℂ]
    ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N) {Miura.genS (ℓ + N - 1) hα N 1} :=
  LinearMap.codRestrict _ (D.cohToSub hF hα) (D.cohToSub_mem hF hα)

theorem coe_cohToW (a : (D.differential 1).Coh) :
    (((D.cohToW hF hα a : (Miura.subalgebra (ℓ + N - 1) hα N).carrier)) : FockN N) =
      D.miuraCoh hF a := rfl

theorem cohToW_bijective (hN : N ≠ 0) : Function.Bijective (D.cohToW hF hα) := by
  refine ⟨fun a b h => D.miuraCoh_injective hF hα ?_, fun x => ?_⟩
  · rw [← D.coe_cohToW hF hα a, ← D.coe_cohToW hF hα b, h]
  · obtain ⟨a, ha⟩ := D.exists_miuraCoh hF (D.commutant_le_imS hF hα hN x)
    exact ⟨a, Subtype.ext (Subtype.ext ha)⟩

/-- **The cohomology is `W_N`**: the Miura map is a linear isomorphism from the cohomology onto
the commutant of `W^(1)` in the Miura algebra. -/
def cohEquivW (hN : N ≠ 0) : (D.differential 1).Coh ≃ₗ[ℂ]
    ModeCommutant.commutant (Miura.algebra (ℓ + N - 1) hα N) {Miura.genS (ℓ + N - 1) hα N 1} :=
  LinearEquiv.ofBijective (D.cohToW hF hα) (D.cohToW_bijective hF hα hN)

/-- The isomorphism is the Miura map. -/
theorem coe_cohEquivW (hN : N ≠ 0) (a : (D.differential 1).Coh) :
    (((D.cohEquivW hF hα hN a : (Miura.subalgebra (ℓ + N - 1) hα N).carrier)) : FockN N) =
      D.miuraCoh hF a := rfl

/-- **The isomorphism takes the vacuum to the vacuum.** -/
theorem cohEquivW_vacuum (hN : N ≠ 0) :
    D.cohEquivW hF hα hN (D.differential 1).vacuum = (Miura.wAlgebra (ℓ + N - 1) hα N hN).vacuum :=
  Subtype.ext (Subtype.ext (D.miuraCoh_vacuum hF))

/-- **The isomorphism preserves all the products.** -/
theorem cohEquivW_smul (hN : N ≠ 0) (a : (D.differential 1).Coh) (n : ℤ)
    (b : (D.differential 1).Coh) :
    D.cohEquivW hF hα hN ((D.differential 1).smul a n b) =
      (Miura.wAlgebra (ℓ + N - 1) hα N hN).smul (D.cohEquivW hF hα hN a) n
        (D.cohEquivW hF hα hN b) :=
  Subtype.ext (Subtype.ext (D.miuraCoh_smul hF hα a b n))

/-- The isomorphism takes the class of a closed generator to its image under the Miura map. -/
theorem coe_cohEquivW_Wgen (hN : N ≠ 0) (d : Fin (N - 1)) :
    (((D.cohEquivW hF hα hN (Data.cohEquiv hF ⟨D.Wgen d, D.Wgen_mem_wSpan d⟩) :
      (Miura.subalgebra (ℓ + N - 1) hα N).carrier)) : FockN N) =
        MiuraStep.tseq (dN N) (ℓ + N - 1) ybos N (N - 2 - d.val) := by
  rw [coe_cohEquivW, D.miuraCoh_cohEquiv hF]
  exact D.miura_Wgen hF d

end Data

end

end VOA.DSSln
