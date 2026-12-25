/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnReductionGeneration
import VOA.Examples.WNHighestWeight

/-!
# The Miura image of the reduction of an induced module

The Miura images of the closed vectors of ghost number zero in the hatted span of an induced module
are a submodule of a Fock module of `W_N`, `N = n + 2` (`Induced.Weights.imageSub`).  It contains
the vector `1`, consists of polynomials without the sum of the bosons, and is spanned by homogeneous
vectors.

**Theorem** (`Induced.Weights.exists_c1Span`).  For the principal character this submodule is
spanned by the images of closed lifts of a weight basis of the bottom modulo the products `u₍₋ₖ₎y`,
`k ≥ 1`, with the states `u` of `W_N` of positive weight.

This follows from `Induced.exists_generators` for the coweight zero, where the products are those of
the vertex algebra (`Induced.exists_prodX_zero`).

## Main declarations

* **`Induced.Weights.imageSub`**, `Induced.Weights.one_mem_imageSub`,
  `Induced.Weights.imageSub_centred`, `Induced.Weights.imageSub_le_iSup`.
* `Induced.exists_prodX_zero`, `Data.exists_state`, `Data.Stress.miura_mem_gradingZN`.
* **`Induced.Weights.exists_c1Span`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial Miura
open Module (End finrank)
open scoped TensorProduct
open Finset (range)

noncomputable section

namespace Data.Induced

variable {n : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ (n + 2) ℓ} {D : Data W (n + 2) ℓ} {S₀ : M₀} {E : Type*} [AddCommGroup E]
  [Module ℂ E] {I : D₀.Induced D E} {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {δ ε : J → ℕ}
  {e₀ c₀ c₁ : ℂ} {j₀ : J} {lam : Fin (n + 2) → ℂ} {σ : Fin (n + 2) → ℕ}

/-! ## §1  The image as a submodule -/

section Image

variable (H : I.Weights b δ c₀ j₀ lam) (hF : D₀.Free) {ν : Fin (n + 2) → ℤ}
  (hn : D₀.LiNilpotent fun t => ν (Fin.rev t))
  (hσ : ∀ r s : Fin (n + 2), s.val = r.val + 1 → (σ r : ℤ) = ν (Fin.rev s) - ν (Fin.rev r))
  (hα : ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0) {P : Fin (n + 2) → ℂ}
  (hp : ∀ t, ∑ a, theta t a * (P a - momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν a) = lam t)

/-- **The Miura image of the reduction**: the images of the closed vectors of ghost number zero in
the hatted span, a submodule of the Fock module of momentum `P` over `W_N`. -/
def Weights.imageSub : WeakModule.Submodule' (wFock (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα n P) where
  carrier := (I.hatClosedX σ).map (I.miuraX hF (b.coord j₀))
  act_mem u m x hx := by
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨a, ha⟩ := exists_closed_of_mem (D := D₀) hF hα (by omega) u
    refine ⟨I.twMode hn hF m a v, I.twMode_mem_hatClosedX hn hF hσ a.2 m hv, ?_⟩
    rw [H.miuraX_act hF hn hα hp a.2.1 m hv.1, ha]
    rfl

theorem Weights.mem_imageSub {v : M} (hv : v ∈ I.hatClosedX σ) :
    I.miuraX hF (b.coord j₀) v ∈ (H.imageSub hF hn hσ hα hp).carrier := ⟨v, hv, rfl⟩

theorem Weights.one_mem_imageSub :
    (1 : FockN (n + 2)) ∈ (H.imageSub hF hn hσ hα hp).carrier :=
  ⟨_, H.bot_mem_hatClosedX, miuraX_bot hF⟩

/-- The images do not contain the sum of the bosons. -/
theorem miuraX_centred (φ : E →ₗ[ℂ] ℂ) {y : M} (hy : y ∈ I.hatX) (l : ℕ) :
    sumDerivN (n + 2) l (I.miuraX hF φ y) = 0 :=
  miura_centred hF (I.comp_mem_hatSpan φ hy) l

theorem Weights.imageSub_centred {y : FockN (n + 2)} (hy : y ∈ (H.imageSub hF hn hσ hα hp).carrier)
    (l : ℕ) : sumDerivN (n + 2) l y = 0 := by
  obtain ⟨v, hv, rfl⟩ := hy
  exact miuraX_centred hF _ hv.1 l

/-- **The image is spanned by homogeneous vectors.** -/
theorem Weights.imageSub_le_iSup (HB : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) (hε : ε j₀ = 0)
    (hS : D₀.Stress S₀) : (H.imageSub hF hn hσ hα hp).carrier ≤
      ⨆ d : ℤ, (H.imageSub hF hn hσ hα hp).carrier ⊓ gradingZN (n + 2) d := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨B, g, hg, hgE, -, rfl⟩ := Weights.exists_sum_closed HB hF hS hv
  rw [map_sum]
  exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem (k : ℤ)
    ⟨⟨g k, hg k, rfl⟩, mem_gradingZN_of_gradingWN
      (H.miuraX_mem_gradingWN HB hε hF hS (hg k).1 (hgE k))⟩

end Image

/-! ## §2  The products for the principal character -/

section Principal

/-- The coefficients of the exponential of the zero current. -/
theorem _root_.VOA.LiOp.cre_succ_eq_zero {h : M} (hh : ∀ (m : ℕ) (x : M),
    mode (W.Y h) (-(m : ℤ) - 1) x = 0) (l : ℕ) (x : M) : LiOp.cre W h (l + 1) x = 0 := by
  have hne : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  refine (smul_eq_zero.mp ?_).resolve_left hne
  rw [LiOp.cre_succ]
  exact Finset.sum_eq_zero fun m _ => hh m _

theorem hcur_zero : D.hcur (0 : Fin (n + 2) → ℤ) = 0 := by
  simp [hcur]

/-- **The products for the coweight zero** are the products of the states with the vectors of the
module, up to the sign. -/
theorem exists_prodX_zero (hF : D₀.Free) (hS : D₀.Stress S₀)
    (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f)
    (heven : ∀ f, I.bot f ∈ W.parity 0) {s : Finset ℤ} {g : ℤ → M} (hg : ∀ q ∈ s, g q ∈ I.hatX)
    (hgh : ∀ q ∈ s, D.Gh (g q) = 0)
    (hch : ∀ q ∈ s, mode (W.Y (D.hcur 0)) 0 (g q) = ((0 : ℂ) + q) • g q) {a : M₀}
    (ha : a ∈ W₀.parity 0) (m : ℤ) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      I.prodX 0 s g a m L = negOnePow (m + 1) • mode (W.Y (I.ι a)) m (∑ q ∈ s, g q) := by
  obtain ⟨K, -, h1⟩ := exists_prodX_eq (μ := 0) hF hS henergy heven hg hgh ha
  obtain ⟨L₀, h2⟩ := h1 m
  have h0 : ∀ (k : ℤ) (x : M), mode (W.Y (D.hcur (0 : Fin (n + 2) → ℤ))) k x = 0 := fun k x => by
    rw [hcur_zero, map_zero, mode_zero, LinearMap.zero_apply]
  have hz : ∀ q ∈ s, q ≠ 0 → g q = 0 := fun q hq hne => by
    have h3 := hch q hq
    rw [h0, zero_add] at h3
    exact (smul_eq_zero.mp h3.symm).resolve_left (Int.cast_ne_zero.mpr hne)
  refine ⟨L₀, fun L hL => ?_⟩
  rw [h2 L hL, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hq0 : q = 0
  · subst hq0
    rw [add_zero, Finset.sum_range_succ', Finset.sum_eq_zero fun l _ =>
      LiOp.cre_succ_eq_zero (fun m x => h0 _ x) l _, zero_add, LiOp.cre_zero, Module.End.one_apply,
      Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
        rw [D.liE_succ_eq_zero 0 (fun m => h0 _ _) k, map_zero, smul_zero], zero_add, pow_zero,
      one_smul]
    change _ • mode (W.Y (I.ι a)) _ (LiOp.E W (D.hcur 0) 0 (g 0)) = _
    rw [LiOp.E_zero, Module.End.one_apply, show ((0 : ℕ) : ℤ) + m - ((0 : ℕ) : ℤ) = m by
      push_cast; ring]
  · rw [hz q hq hq0]
    simp only [map_zero, smul_zero, Finset.sum_const_zero]

/-- The Miura images of the closed states of the complex of the algebra are states of `W_N`. -/
theorem _root_.VOA.DSSln.Data.exists_state (hF : D₀.Free)
    (hα : ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0) (a : D₀.hatClosed 1 fun _ => 0) :
    ∃ u : WState (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα n, wPoly _ hα n u = D₀.miura hF a :=
  ⟨cohZeroEquivW hF hα (Nat.succ_ne_zero _) (D₀.cohZeroMk 1 _ ⟨a, a.2.2⟩),
    coe_cohZeroEquivW hF hα (Nat.succ_ne_zero _) a⟩

/-- The Miura image of a homogeneous state of the complex of the algebra. -/
theorem _root_.VOA.DSSln.Data.Stress.miura_mem_gradingZN (hS : D₀.Stress S₀) (hF : D₀.Free)
    {a : M₀} (ha : a ∈ D₀.hatSpan) {h : ℕ} (hd : D₀.flowDeg σ S₀ a = (h : ℂ) • a) :
    D₀.miura hF a ∈ gradingZN (n + 2) h := by
  rw [← D₀.self_miuraX hF]
  refine mem_gradingZN_of_gradingWN (D₀.self_weights.miuraX_mem_gradingWN
    (D₀.self_weightBasis σ S₀) rfl hF hS (by rwa [D₀.self_hatX]) ?_)
  rw [add_zero, zero_smul, sub_zero]
  exact hd

/-! ## §3  The image for the principal character modulo the products -/

variable (H : I.Weights b δ c₀ j₀ lam) (HB : I.WeightBasis b (fun _ => 0) S₀ e₀ c₀ c₁ δ ε)
  (hε : ε j₀ = 0) (hF : D₀.Free) (hS : D₀.Stress S₀) (heven : ∀ f, I.bot f ∈ W.parity 0)
  (hn : D₀.LiNilpotent fun t => (0 : Fin (n + 2) → ℤ) (Fin.rev t))
  (hσ : ∀ r s : Fin (n + 2), s.val = r.val + 1 → (((0 : ℕ) : ℤ)) =
    (0 : Fin (n + 2) → ℤ) (Fin.rev s) - (0 : Fin (n + 2) → ℤ) (Fin.rev r))
  (hα : ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0) {P : Fin (n + 2) → ℂ}
  (hp : ∀ t, ∑ a, theta t a * (P a - momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) 0 a) = lam t)

include HB hε hS heven

/-- **The bound for the image.**  Modulo the products `u₍₋ₖ₎y`, `k ≥ 1`, with states `u` of `W_N` of
positive weight, the Miura image of the reduction with the principal character is spanned by the
images of the lifts of a weight basis of the bottom. -/
theorem Weights.exists_c1Span : ∃ v : J → (H.imageSub (σ := fun _ => 0) hF hn hσ hα hp).carrier,
    (H.imageSub (σ := fun _ => 0) hF hn hσ hα hp).toWeakModule.C1Span Set.univ
      (fun d => (gradingZN (n + 2) d).comap
        (H.imageSub (σ := fun _ => 0) hF hn hσ hα hp).carrier.subtype) v := by
  set R := H.imageSub (σ := fun _ => 0) hF hn hσ hα hp with hR
  obtain ⟨a, s, g, ha, hg, hgs, hspan⟩ := exists_generators (μ := (0 : Fin (n + 2) → ℤ)) (c₂ := 0)
    (q₀ := fun _ => 0) HB HB hF hS heven (fun r s _ => by simp) (fun j => by
      rw [hcur_zero, map_zero, mode_zero, LinearMap.zero_apply]
      simp)
  choose u hu using fun ζ => D₀.exists_state hF hα ⟨a ζ, (ha ζ).1⟩
  have huw : ∀ ζ, u ζ ∈ (wN _ hα n).grading (kerDeg (fun _ : Fin (n + 2) => 0) 2 ζ : ℕ) := by
    intro ζ
    rw [mem_wN_grading, hu]
    exact hS.miura_mem_gradingZN hF (ha ζ).1.1 (ha ζ).2
  let v : J → R.carrier := fun j => ⟨_, H.mem_imageSub hF hn hσ hα hp (hgs j).1⟩
  have hv : ∀ j, ((v j : R.carrier) : FockN (n + 2)) ∈ gradingZN (n + 2) (ε j : ℕ) := fun j =>
    mem_gradingZN_of_gradingWN (H.miuraX_mem_gradingWN HB hε hF hS (hgs j).1.1 (hgs j).2)
  -- the products
  let X : J × (KerSlot (fun _ : Fin (n + 2) => 0) →₀ ℕ) × ℕ → R.carrier := fun i =>
    mode (R.toWeakModule.YM (u i.2.1)) (-(i.2.2 : ℤ) - 1) (v i.1)
  have hX : ∀ i, ((X i : R.carrier) : FockN (n + 2)) ∈ gradingZN (n + 2)
      ((kerDeg (fun _ : Fin (n + 2) => 0) 2 i.2.1 : ℕ) + (ε i.1 : ℕ) + (i.2.2 : ℤ)) := fun i => by
    have h1 := wFock_mode_mem P (huw i.2.1) (hv i.1) (-(i.2.2 : ℤ) - 1)
    rwa [show ((kerDeg (fun _ : Fin (n + 2) => 0) 2 i.2.1 : ℕ) : ℤ) + (ε i.1 : ℕ) -
      (-(i.2.2 : ℤ) - 1) - 1 = (kerDeg (fun _ : Fin (n + 2) => 0) 2 i.2.1 : ℕ) + (ε i.1 : ℕ) +
        (i.2.2 : ℤ) by ring] at h1
  have hp' : ∀ t, ∑ a, theta t a * P a = lam t := fun t => by
    rw [← hp t]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [momentum, Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero]
  have hspan' : R.carrier ≤ Submodule.span ℂ (Set.range fun i => ((X i : R.carrier) :
      FockN (n + 2))) := by
    refine Submodule.map_le_iff_le_comap.mpr (hspan _ fun j ζ m hm => ?_)
    obtain ⟨L₀, hL₀⟩ := exists_prodX_zero hF hS HB.energy heven (fun q hq => (hg j q hq).1)
      (fun q hq => (hg j q hq).2.1) (fun q hq => (hg j q hq).2.2)
      (D₀.even_of_Gh (ha ζ).1.1 (ha ζ).1.2.2) m
    refine ⟨L₀, fun L hL => ?_⟩
    rw [Submodule.mem_comap, hL₀ L hL, map_smul,
      H.miuraX_mode hF hα P hp' (ha ζ).1.1 m (hgs j).1.1]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, ζ, (-m - 1).toNat), ?_⟩)
    change mode ((fock _ hα P).YM (wPoly _ hα n (u ζ))) (-((-m - 1).toNat : ℤ) - 1) _ = _
    rw [hu, show -((-m - 1).toNat : ℤ) - 1 = m by omega]
    rfl
  refine ⟨v, ⟨fun k w hw m d x hx => ?_, fun d hd => ?_, ?_, fun d x hx => ?_⟩⟩
  · have h1 := wFock_mode_mem P hw (show (x : FockN (n + 2)) ∈ gradingZN (n + 2) d from hx) m
    rwa [add_comm k d] at h1
  · change (gradingZN (n + 2) d).comap R.carrier.subtype = ⊥
    rw [gradingZN_of_neg hd, Submodule.comap_bot, Submodule.ker_subtype]
  · exact GradedCount.iSup_comap_subtype (H.imageSub_le_iSup hF hn hσ hα hp HB hε hS)
  · -- the products of the degree of the vector
    have h1 := mem_span_of_homogeneous hX (show (x : FockN (n + 2)) ∈ gradingZN (n + 2) d from hx)
      (hspan' x.2)
    have h2 : (fun i => ((X i : R.carrier) : FockN (n + 2))) ''
        {i | ((kerDeg (fun _ : Fin (n + 2) => 0) 2 i.2.1 : ℕ) + (ε i.1 : ℕ) + (i.2.2 : ℤ)) = d} =
        R.carrier.subtype '' (X '' {i | ((kerDeg (fun _ : Fin (n + 2) => 0) 2 i.2.1 : ℕ) +
          (ε i.1 : ℕ) + (i.2.2 : ℤ)) = d}) := by
      rw [Set.image_image]
      rfl
    rw [h2, ← Submodule.map_span] at h1
    obtain ⟨y, hy, hxy⟩ := h1
    obtain rfl : y = x := Subtype.ext hxy
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ _ ≤ _) hy
    rintro _ ⟨⟨j, ζ, k⟩, hd, rfl⟩
    have hd' : ((kerDeg (fun _ : Fin (n + 2) => 0) 2 ζ : ℕ) + (ε j : ℕ) + (k : ℤ)) = d := hd
    by_cases h0 : kerDeg (fun _ : Fin (n + 2) => 0) 2 ζ = 0
    · -- a state of weight zero
      have h3 : u ζ = ct (n + 2) (wPoly _ hα n (u ζ)) • (wN _ hα n).vacuum := by
        refine wPoly_injective ?_
        rw [map_smul, wPoly_vacuum]
        refine eq_ct_smul ?_
        have h4 := mem_wN_grading.mp (huw ζ)
        rwa [h0, Nat.cast_zero] at h4
      refine Submodule.mem_sup_left ?_
      change mode (R.toWeakModule.YM (u ζ)) (-(k : ℤ) - 1) (v j) ∈ _
      rw [h3, map_smul, mode_smul, LinearMap.smul_apply]
      refine Submodule.smul_mem _ _ ?_
      have h4 := WeakModule.act_vacuum R.toWeakModule (-(k : ℤ) - 1) (v j)
      rw [WeakModule.act_def] at h4
      rw [h4]
      split_ifs
      · exact Submodule.subset_span ⟨j, rfl⟩
      · exact Submodule.zero_mem _
    · refine Submodule.mem_sup_right (Submodule.subset_span ⟨kerDeg (fun _ => 0) 2 ζ,
        Nat.one_le_iff_ne_zero.mpr h0, u ζ, huw ζ, Set.mem_univ _, k + 1, by omega, ε j, ?_, v j,
        hv j, ?_⟩)
      · push_cast
        omega
      · change mode (R.toWeakModule.YM (u ζ)) (-((k + 1 : ℕ) : ℤ)) (v j) =
          mode (R.toWeakModule.YM (u ζ)) (-(k : ℤ) - 1) (v j)
        rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring]

end Principal

end Data.Induced

end

end VOA.DSSln
