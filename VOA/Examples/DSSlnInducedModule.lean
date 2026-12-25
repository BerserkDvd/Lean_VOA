/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedMiura
import VOA.Examples.DSSlnInducedVanishing
import VOA.Examples.DSSlnReductionModule
import VOA.Examples.DSSlnTensorWeights
import VOA.Modules.Transport

/-!
# The reduction of an induced module as a module of `W_N` on free fields

Let `N = n + 2`, let the complex of `𝔰𝔩_N` be freely generated with a stress tensor for the
currents, and let `I` be an induced module with a finite-dimensional bottom, on which the stress
tensor is a scalar, with a highest weight vector `f₀` of weight `λ` (`Induced.Weights`).  Let the
character be shifted by the modes `σ_r = ν_{N−2−r} − ν_{N−1−r}` of a dominant weight `ν`, and let
`P` be the momentum with `P − (ℓ + N)ν` the momentum of `f₀`.

Let `T` be a submodule of the Fock module of momentum `P` over `W_N` that contains the vector `1`
and is irreducible, and let the dimension of its piece of degree `h` be at least the number of pairs
of a vector of a weight basis of the bottom and a monomial in the letters that are not paired by the
shifted character, of degree `h`.

**Theorem** (`Induced.Weights.irreducible_and_equiv`).  The reduction of `I` with the shifted
character, as a module of `W_N` (`Induced.reductionModule` in `Examples.DSSlnReductionModule`), is
irreducible and isomorphic to `T`, with the class of `f₀` as the highest weight vector `1`.

The Miura map of the module is defined on the closed vectors of ghost number zero in the hatted
span. Its image is stable under `W_N` and contains the vector `1`, so it contains `T`
(`Miura.le_of_stable`, `Induced.Weights.le_map`).  It preserves the degree, and in every degree the
space of the closed vectors has the dimension given above (`Examples.DSSlnInducedVanishing`); so it
is an isomorphism onto `T` (`Induced.Weights.piece_eq`, `Induced.Weights.closedEquiv`).

## Main declarations

* `Data.Stress.miura_hatState_mem`, `Induced.Weights.miuraX_mem_gradingWN`.
* `Miura.le_of_stable`, `component_sum`.
* `Induced.Weights.piece_eq`, `Induced.Weights.closedEquiv`, `Induced.Weights.cohEquiv`.
* `Induced.Weights.moduleEquiv`, **`Induced.Weights.irreducible_and_equiv`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial Miura
open Module (End finrank)
open scoped TensorProduct
open Finset (range)

noncomputable section

/-! ## §1  The weights of the images -/

section Weights

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {S₀ : M₀}

/-- **The Miura image of a monomial in the hatted generators** has the weight of the monomial. -/
theorem Data.Stress.miura_hatState_mem (hS : D₀.Stress S₀) (hF : D₀.Free) (j : Idx₂ N) :
    D₀.miura hF (D₀.hatState j.1 j.2) ∈ gradingWN N (hatValue Data.wtSp j.1 j.2) := by
  obtain ⟨κ, ω⟩ := j
  by_cases hd : hatDepth κ ω = 0
  · obtain ⟨rfl, -⟩ := hatDepth_eq_zero hd
    obtain ⟨h, h1, h2⟩ := D₀.depth_zero_induction hF (fun v => ∃ h : ℕ,
      mode (W₀.Y (D₀.om S₀)) 1 v = (h : ℂ) • v ∧ D₀.miura hF v ∈ gradingWN N h)
      ⟨0, by rw [(W₀.creation _).2 1 zero_le_one, Nat.cast_zero, zero_smul], by
        rw [D₀.miura_vacuum hF]
        exact vacuumN_mem_gradingWN N⟩ (by
        rintro l hl w hw ⟨h, h1, h2⟩
        refine ⟨(ofLex l).2 + 1 + h, ?_, ?_⟩
        · refine ((hS.shift_om_op (Sp.x (ofLex l).1, (ofLex l).2)).apply_eigen h1).trans ?_
          change (_ + (((ofLex l).2 + 1 : ℕ) : ℂ)) • _ = _
          rw [← Nat.cast_add, add_comm h]
          rfl
        · rw [D₀.miura_slotX hF hl hw]
          exact bpoly_mul_mem_gradingWN _ _ h2) κ hd
    have h3 := hS.om_hatState (κ, 0)
    rw [h1, ← sub_eq_zero, ← sub_smul] at h3
    have h4 := (smul_eq_zero.mp h3).resolve_right ((Data.hat_li hF).ne_zero (κ, 0))
    rw [← Nat.cast_injective (sub_eq_zero.mp h4)]
    exact h2
  · rw [D₀.miura_hatState, muState, ite_eq_right hd]
    exact Submodule.zero_mem _

/-- On a monomial of depth zero the energy plus the weight of a coweight is the conformal weight. -/
theorem Data.Stress.flowDeg_hatState (hS : D₀.Stress S₀) (hF : D₀.Free) (σ : Fin N → ℕ) {j : Idx₂ N}
    (hj : hatDepth j.1 j.2 = 0) : D₀.flowDeg σ S₀ (D₀.hatState j.1 j.2) =
      (hatValue Data.wtSp j.1 j.2 : ℂ) • D₀.hatState j.1 j.2 := by
  have h0 : D₀.Dρ (D₀.hatState j.1 j.2) = 0 := by
    rw [Data.Dρ_hatState, hj, Nat.cast_zero, zero_smul]
  have h1 : ∀ t : Fin N, mode (W₀.Y (D₀.Jhat t t)) 0 (D₀.hatState j.1 j.2) = 0 := fun t => by
    refine Data.eq_zero_of_depth_zero hF (A := mode (W₀.Y (D₀.Jhat t t)) 0) (fun s n x => ?_)
      ((W₀.creation _).2 0 le_rfl) (D₀.hatState_mem _ _) h0
    rw [Data.comm_diag]
    have h0 : (if (0 : ℤ) + n = 0 then ((0 : ℤ) : ℂ) * ((ℓ + N) * kd N t t s s) else 0) = 0 := by
      split_ifs <;> simp
    rw [h0, zero_smul, add_zero]
  rw [Data.flowDeg, LinearMap.add_apply, hS.om_hatState j, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, h1, smul_zero, Finset.sum_const_zero, add_zero]

namespace Data.Induced

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {I : D₀.Induced D E} {J : Type*} [Finite J]
  {b : Module.Basis J ℂ E} {δ ε : J → ℕ} {e₀ c₀ c₁ : ℂ} {j₀ : J} {lam : Fin N → ℂ} {σ : Fin N → ℕ}
  (H : I.Weights b δ c₀ j₀ lam) (HB : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) (hε : ε j₀ = 0)
  (hF : D₀.Free) (hS : D₀.Stress S₀)

include H HB hε hS in
/-- **The Miura map of the module preserves the grading.** -/
theorem Weights.miuraX_mem_gradingWN {h : ℕ} {y : M} (hy : y ∈ I.hatX)
    (hd : (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) y = (h : ℂ) • y) :
    I.miuraX hF (b.coord j₀) y ∈ gradingWN N h := by
  set Z : End ℂ M := D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1 with hZ
  -- the coordinates on the monomials of depth zero
  have key : ∀ p : J × Idx₂ N, δ p.1 + hatDepth p.2.1 p.2.2 = 0 → ∀ y ∈ I.hatX,
      I.coordX b hF (Z y) p = (hatValue Data.wtSp p.2.1 p.2.2 : ℂ) * I.coordX b hF y p := by
    intro p hp y hy
    refine I.hatVec_induction b (C := fun y => I.coordX b hF (Z y) p =
      (hatValue Data.wtSp p.2.1 p.2.2 : ℂ) * I.coordX b hF y p) ?_ ?_ ?_ ?_ hy
    · simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    · intro a d ha hd
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, ha, hd, mul_add]
    · intro q
      by_cases hq : δ q.1 + hatDepth q.2.1 q.2.2 = 0
      · have hj : q.1 = j₀ := (H.zero _).mp (by omega)
        have h1 : Z (I.hatVec b q) = (hatValue Data.wtSp q.2.1 q.2.2 : ℂ) • I.hatVec b q := by
          rw [hatVec, hZ, HB.flowDeg_R hF hS q.1 (D₀.hatState_mem _ _), LinearMap.add_apply,
            hS.flowDeg_hatState hF σ (by omega), hj, hε, Nat.cast_zero, zero_smul,
            LinearMap.zero_apply, add_zero, map_smul]
        rw [h1, map_smul, I.coordX_hatVec, Finsupp.smul_apply, smul_eq_mul]
        by_cases e : q = p
        · rw [e]
        · rw [Finsupp.single_eq_of_ne' e, mul_zero, mul_zero]
      · have hne : q ≠ p := fun e => hq (e ▸ hp)
        have h1 := I.Dρ_hatVec b H.depth q
        have hcomm : (D.Dρ - c₀ • 1) (Z (I.hatVec b q)) =
            ((δ q.1 + hatDepth q.2.1 q.2.2 : ℕ) : ℂ) • Z (I.hatVec b q) := by
          rw [← map_smul, ← h1]
          have h2 : ∀ x, D.Dρ (D.flowDeg σ (I.ι S₀) x) =
            D.flowDeg σ (I.ι S₀) (D.Dρ x) := fun x => by
            rw [Data.Dρ_eq_sum, Data.Dρ_eq_sum, map_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_smul]
            congr 1
            have h3 := ((I.stress hS).conf_Jhat t t).shift (I.stress hS).om_even 0 x
            rw [Data.flowDeg, LinearMap.add_apply, LinearMap.add_apply, map_add, h3,
              LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
            have h4 : ((1 : ℂ) - ((0 : ℤ) : ℂ) - 1) = 0 := by norm_num
            rw [h4, zero_smul, add_zero]
            congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, Data.comm_diag]
            have h0 : (if (0 : ℤ) + 0 = 0 then ((0 : ℤ) : ℂ) * ((ℓ + N) * kd N t t s s)
              else 0) = 0 := by simp
            rw [h0, zero_smul, add_zero]
          simp only [hZ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
            map_smul, h2]
          module
        have hmem : Z (I.hatVec b q) ∈ I.hatX := (HB.flow_hatX hF hS).1 _ (I.hatVec_mem b q)
        have h3 := I.coordX_eigen b hF (I.Dρ_hatVec b H.depth) hmem p
        rw [hcomm, map_smul, Finsupp.smul_apply, smul_eq_mul, hp, Nat.cast_zero, zero_mul] at h3
        rw [(mul_eq_zero.mp h3).resolve_left (Nat.cast_ne_zero.mpr hq), I.coordX_hatVec,
          Finsupp.single_eq_of_ne' hne, mul_zero]
    · intro r a ha
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, ha, smul_eq_mul]
      ring
  rw [← I.linearCombination_coordX b hF hy, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hp' : I.coordX b hF y p ≠ 0 := Finsupp.mem_support_iff.mp hp
  by_cases h5 : δ p.1 + hatDepth p.2.1 p.2.2 = 0
  · have h2 := key p h5 y hy
    rw [hd, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    have h4 : h = hatValue Data.wtSp p.2.1 p.2.2 :=
      Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hp' h2)
    rw [hatVec, miuraX_R, h4]
    exact Submodule.smul_mem _ _ (hS.miura_hatState_mem hF p.2)
  · rw [H.miuraX_hatVec hF h5]
    exact Submodule.zero_mem _

omit [Finite J] in
include H in
/-- **The highest weight vector of the bottom is closed.** -/
theorem Weights.bot_mem_hatClosedX : I.bot (b j₀) ∈ I.hatClosedX σ := by
  refine ⟨I.bot_mem_hatX _, LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
  · have h0 : ∀ μ : Fin N → ℕ, D.Pt 1 μ (I.bot (b j₀)) = 0 := fun μ => by
      rw [Pt, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [LinearMap.smul_apply, I.c_bot, smul_zero]
    have h1 : D.Q 1 (I.bot (b j₀)) = 0 := by
      rw [I.Q_bot]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hrs : r < s
      · rw [H.upper r s hrs, bot, map_zero, LinearMap.zero_apply, map_zero]
      · rw [D.C_of_not_lt hrs, LinearMap.zero_apply]
    rw [← D.Qt_zero_shift, Qt, LinearMap.add_apply, h0, add_zero] at h1
    rw [Qt, LinearMap.add_apply, h0, add_zero, h1]
  · rw [bot, I.Gh_R, D₀.Gh_vacuum, map_zero]

omit [Finite J] in
theorem miuraX_bot : I.miuraX hF (b.coord j₀) (I.bot (b j₀)) = 1 := by
  rw [bot, miuraX_R, D₀.miura_vacuum hF, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, one_smul]

end Data.Induced

end Weights

/-! ## §2  Stable subspaces -/

/-- **A subspace of a Fock module that is stable under `W_N` and contains the vector `1` contains
every irreducible submodule that contains `1`.** -/
theorem _root_.VOA.Miura.le_of_stable {n : ℕ} {α : ℂ} (hα : α + 1 ≠ 0) {P : Fin (n + 2) → ℂ}
    (T : WeakModule.Submodule' (wFock α hα n P)) (h1T : (1 : FockN (n + 2)) ∈ T.carrier)
    (hirr : T.toWeakModule.IsIrreducible) {R : Submodule ℂ (FockN (n + 2))}
    (hst : ∀ u ∈ wSubmodule α hα (n + 2), ∀ (m : ℤ), ∀ Q ∈ R,
      mode ((fock α hα P).YM u) m Q ∈ R) (h1 : (1 : FockN (n + 2)) ∈ R) : T.carrier ≤ R := by
  let S : WeakModule.Submodule' T.toWeakModule :=
    { carrier := R.comap T.carrier.subtype
      act_mem := fun u m x hx => hst _ (coe_mem_wSubmodule α hα n u) m _ hx }
  intro Q hQ
  rcases hirr.2 S with h | h
  · exfalso
    have h2 : (⟨1, h1T⟩ : T.carrier) ∈ S.carrier := h1
    rw [h, Submodule.mem_bot] at h2
    exact one_ne_zero (congrArg Subtype.val h2)
  · have h2 : (⟨Q, hQ⟩ : T.carrier) ∈ S.carrier := h ▸ Submodule.mem_top
    exact h2

/-- The homogeneous component of a polynomial that is a sum of homogeneous ones. -/
theorem component_sum {N : ℕ} {g : ℕ → FockN N} (hg : ∀ k, g k ∈ gradingWN N k) {B : ℕ}
    (hB : ∀ k, B ≤ k → g k = 0) (h : ℕ) :
    weightedHomogeneousComponent (weightFnN (r := N)) h (∑ k ∈ range B, g k) = g h := by
  rw [map_sum]
  have h1 : ∀ k, weightedHomogeneousComponent (weightFnN (r := N)) h (g k) =
      if k = h then g h else 0 := fun k => by
    split_ifs with e
    · subst e
      exact (mem_gradingWN.mp (hg k)).weightedHomogeneousComponent_same
    · exact (mem_gradingWN.mp (hg k)).weightedHomogeneousComponent_ne _ (Ne.symm e)
  simp only [h1, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with e
  · rfl
  · exact (hB h (not_lt.mp e)).symm

/-! ## §3  The reduction is a module on free fields -/

namespace Data.Induced

variable {n : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ (n + 2) ℓ} {D : Data W (n + 2) ℓ} {S₀ : M₀} {E : Type*} [AddCommGroup E]
  [Module ℂ E] {I : D₀.Induced D E} {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {δ ε : J → ℕ}
  {e₀ c₀ c₁ : ℂ} {j₀ : J} {lam : Fin (n + 2) → ℂ} {σ : Fin (n + 2) → ℕ}
  (H : I.Weights b δ c₀ j₀ lam) (HB : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) (hε : ε j₀ = 0)
  (hF : D₀.Free) (hS : D₀.Stress S₀) {ν : Fin (n + 2) → ℤ}
  (hn : D₀.LiNilpotent fun t => ν (Fin.rev t))
  (hσ : ∀ r s : Fin (n + 2), s.val = r.val + 1 → (σ r : ℤ) = ν (Fin.rev s) - ν (Fin.rev r))
  (hα : ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0) {P : Fin (n + 2) → ℂ}
  (hp : ∀ t, ∑ a, theta t a * (P a - momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν a) = lam t)
  (T : WeakModule.Submodule' (wFock (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα n P))
  (h1T : (1 : FockN (n + 2)) ∈ T.carrier) (hirr : T.toWeakModule.IsIrreducible)
  (hdim : ∀ h : ℕ, Nat.card {p : J × (KerSlot σ →₀ ℕ) // closedDeg σ ε p = h} ≤
    finrank ℂ (T.carrier ⊓ gradingWN (n + 2) h : Submodule ℂ (FockN (n + 2))))

include H hp in
/-- The Miura map of the module takes the twisted modes to the modes on the Fock module of
momentum `P`. -/
theorem Weights.miuraX_act {a : M₀} (ha : a ∈ D₀.hatSpan) (m : ℤ) {v : M} (hv : v ∈ I.hatX) :
    I.miuraX hF (b.coord j₀) (I.twMode hn hF m a v) =
      mode ((fock (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα P).YM (D₀.miura hF a)) m
        (I.miuraX hF (b.coord j₀) v) := by
  have h := H.miuraX_twMode hF hα (P - momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν) hp hn ha m hv
  rwa [sub_add_cancel] at h

include H hn hσ hp h1T hirr in
/-- The Miura images of the closed vectors contain the submodule. -/
theorem Weights.le_map : T.carrier ≤ (I.hatClosedX σ).map (I.miuraX hF (b.coord j₀)) := by
  refine le_of_stable hα T h1T hirr ?_ ⟨_, H.bot_mem_hatClosedX, miuraX_bot hF⟩
  rintro u ⟨x, hx, rfl⟩ m _ ⟨v, hv, rfl⟩
  obtain ⟨a, ha⟩ := exists_closed_of_mem (D := D₀) hF hα (by omega) ⟨x, hx⟩
  refine ⟨I.twMode hn hF m a v, I.twMode_mem_hatClosedX hn hF hσ a.2 m hv, ?_⟩
  rw [H.miuraX_act hF hn hα hp a.2.1 m hv.1, ha]
  rfl

/-- The operator of the degree on the hatted span. -/
def degOp (I : D₀.Induced D E) (σ : Fin (n + 2) → ℕ) (S₀ : M₀) (c : ℂ) : End ℂ M :=
  D.flowDeg σ (I.ι S₀) - c • 1

include HB hF hS in
/-- **The closed vectors of ghost number zero are sums of homogeneous ones.** -/
theorem Weights.exists_sum_closed {y : M} (hy : y ∈ I.hatClosedX σ) : ∃ (B : ℕ) (g : ℕ → M),
    (∀ h, g h ∈ I.hatClosedX σ) ∧ (∀ h, I.degOp σ S₀ (e₀ + c₁) (g h) = (h : ℂ) • g h) ∧
      (∀ h, B ≤ h → g h = 0) ∧ ∑ h ∈ range B, g h = y := by
  obtain ⟨s, -, hs, hspan⟩ := HB.exists_closed_basis hF hS
  refine Submodule.span_induction (p := fun y _ => ∃ (B : ℕ) (g : ℕ → M),
    (∀ h, g h ∈ I.hatClosedX σ) ∧ (∀ h, I.degOp σ S₀ (e₀ + c₁) (g h) = (h : ℂ) • g h) ∧
      (∀ h, B ≤ h → g h = 0) ∧ ∑ h ∈ range B, g h = y) ?_ ?_ ?_ ?_ (hspan y hy)
  · rintro _ ⟨p, rfl⟩
    refine ⟨closedDeg σ ε p + 1, fun h => if h = closedDeg σ ε p then s p else 0, fun h => ?_,
      fun h => ?_, fun h hh => ite_eq_right (by omega), ?_⟩
    · by_cases h0 : h = closedDeg σ ε p
      · simp only [ite_eq_left h0]
        exact (hs p).1
      · simp only [ite_eq_right h0]
        exact Submodule.zero_mem _
    · by_cases h0 : h = closedDeg σ ε p
      · simp only [ite_eq_left h0]
        rw [h0]
        exact (hs p).2
      · simp only [ite_eq_right h0, map_zero, smul_zero]
    · rw [Finset.sum_ite_eq' (range _) _ fun _ => s p, ite_eq_left (Finset.self_mem_range_succ _)]
  · exact ⟨0, fun _ => 0, fun _ => Submodule.zero_mem _, fun _ => by rw [map_zero, smul_zero],
      fun _ _ => rfl, by simp⟩
  · rintro x y _ _ ⟨B, g, hg, hE, hB, rfl⟩ ⟨B', g', hg', hE', hB', rfl⟩
    have h1 : ∀ (B : ℕ) (g : ℕ → M), (∀ h, B ≤ h → g h = 0) → ∀ C, B ≤ C →
        ∑ h ∈ range C, g h = ∑ h ∈ range B, g h := fun B g hB C hC =>
      (Finset.sum_subset (Finset.range_mono hC) fun h _ hh => hB h (by simpa using hh)).symm
    refine ⟨max B B', fun h => g h + g' h, fun h => Submodule.add_mem _ (hg h) (hg' h),
      fun h => by rw [map_add, hE, hE', smul_add], fun h hh => ?_, ?_⟩
    · change g h + g' h = 0
      rw [hB h (le_trans (le_max_left _ _) hh), hB' h (le_trans (le_max_right _ _) hh), add_zero]
    · rw [Finset.sum_add_distrib, h1 B g hB _ (le_max_left _ _), h1 B' g' hB' _ (le_max_right _ _)]
  · rintro c x _ ⟨B, g, hg, hE, hB, rfl⟩
    exact ⟨B, fun h => c • g h, fun h => Submodule.smul_mem _ _ (hg h),
      fun h => by rw [map_smul, hE, smul_comm], fun h hh => by
        change c • g h = 0
        rw [hB h hh, smul_zero],
      by rw [Finset.smul_sum]⟩

/-- The closed vectors of a degree. -/
def pieceX (I : D₀.Induced D E) (σ : Fin (n + 2) → ℕ) (S₀ : M₀) (c : ℂ) (h : ℕ) : Submodule ℂ M :=
  I.hatClosedX σ ⊓ End.eigenspace (I.degOp σ S₀ c) (h : ℂ)

include H HB hε hF hS in
/-- The homogeneous vectors of a space of images of closed vectors are the images of homogeneous
closed vectors. -/
theorem Weights.piece_le_of_le {K : Submodule ℂ (FockN (n + 2))}
    (hK : K ≤ (I.hatClosedX σ).map (I.miuraX hF (b.coord j₀))) (h : ℕ) :
    K ⊓ gradingWN (n + 2) h ≤ (I.pieceX σ S₀ (e₀ + c₁) h).map (I.miuraX hF (b.coord j₀)) := by
  rintro Q ⟨hQ, hw⟩
  obtain ⟨y, hy, rfl⟩ := hK hQ
  obtain ⟨B, g, hg, hE, hB, rfl⟩ := Weights.exists_sum_closed HB hF hS hy
  refine ⟨g h, ⟨hg h, End.mem_eigenspace_iff.mpr (hE h)⟩, ?_⟩
  have h1 := component_sum (g := fun k => I.miuraX hF (b.coord j₀) (g k))
    (fun k => H.miuraX_mem_gradingWN HB hε hF hS (hg k).1 (hE k))
    (fun k hk => by rw [hB k hk, map_zero]) h
  rw [← map_sum, (mem_gradingWN.mp hw).weightedHomogeneousComponent_same] at h1
  exact h1.symm

include H HB hε hF hS hn hσ hp h1T hirr in
/-- The homogeneous vectors of the submodule are the images of homogeneous closed vectors. -/
theorem Weights.piece_le (h : ℕ) : T.carrier ⊓ gradingWN (n + 2) h ≤
    (I.pieceX σ S₀ (e₀ + c₁) h).map (I.miuraX hF (b.coord j₀)) :=
  H.piece_le_of_le HB hε hF hS (H.le_map hF hn hσ hα hp T h1T hirr) h

include H HB hε hF hS hn hσ hp h1T hirr hdim in
/-- **In every degree the Miura map is an isomorphism** from the closed vectors of ghost number zero
onto the submodule: the dimensions agree. -/
theorem Weights.piece_eq (h : ℕ) :
    (I.pieceX σ S₀ (e₀ + c₁) h).map (I.miuraX hF (b.coord j₀)) =
      T.carrier ⊓ gradingWN (n + 2) h ∧
    ∀ y ∈ I.pieceX σ S₀ (e₀ + c₁) h, I.miuraX hF (b.coord j₀) y = 0 → y = 0 := by
  obtain ⟨s, hs, hs', hspan⟩ := HB.exists_closed_basis hF hS
  obtain ⟨hfin, hcard⟩ := GradedFamilies.finrank_inf_eigenspace hs (fun p => (hs' p).2)
    (fun p => (hs' p).1) hspan h (finite_closedDeg σ ε h)
  change Module.Finite ℂ (I.pieceX σ S₀ (e₀ + c₁) h) at hfin
  change finrank ℂ (I.pieceX σ S₀ (e₀ + c₁) h) = _ at hcard
  set C := I.pieceX σ S₀ (e₀ + c₁) h with hC
  set f := I.miuraX hF (b.coord j₀) with hf
  have h1 : T.carrier ⊓ gradingWN (n + 2) h ≤ C.map f :=
    H.piece_le HB hε hF hS hn hσ hα hp T h1T hirr h
  have h2 : finrank ℂ (C.map f) + finrank ℂ (LinearMap.ker (f.domRestrict C)) = finrank ℂ C := by
    have h3 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict C)
    rwa [LinearMap.range_domRestrict] at h3
  have h4 := Submodule.finrank_mono h1
  have h5 := hdim h
  refine ⟨(Submodule.eq_of_le_of_finrank_eq h1 (by omega)).symm, fun y hy hy0 => ?_⟩
  have h7 : finrank ℂ (LinearMap.ker (f.domRestrict C)) = 0 := by omega
  have h8 : (⟨y, hy⟩ : C) ∈ LinearMap.ker (f.domRestrict C) := LinearMap.mem_ker.mpr hy0
  rw [Submodule.finrank_eq_zero.mp h7, Submodule.mem_bot] at h8
  exact congrArg Subtype.val h8

/-- **The Miura map from the closed vectors of ghost number zero onto the submodule.** -/
def Weights.closedEquiv : I.hatClosedX σ ≃ₗ[ℂ] T.carrier :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (I.miuraX hF (b.coord j₀) ∘ₗ (I.hatClosedX σ).subtype) fun v => by
      obtain ⟨B, g, hg, hE, hB, hsum⟩ := Weights.exists_sum_closed HB hF hS v.2
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hsum, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      exact ((H.piece_eq HB hε hF hS hn hσ hα hp T h1T hirr hdim k).1.le
        ⟨g k, ⟨hg k, End.mem_eigenspace_iff.mpr (hE k)⟩, rfl⟩).1) (by
    refine ⟨?_, fun Q => ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨B, g, hg, hE, hB, hsum⟩ := Weights.exists_sum_closed HB hF hS v.2
      have h0 : I.miuraX hF (b.coord j₀) v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      have h1 : ∀ k, g k = 0 := fun k => by
        refine (H.piece_eq HB hε hF hS hn hσ hα hp T h1T hirr hdim k).2 _
          ⟨hg k, End.mem_eigenspace_iff.mpr (hE k)⟩ ?_
        have h2 := component_sum (g := fun k => I.miuraX hF (b.coord j₀) (g k))
          (fun k => H.miuraX_mem_gradingWN HB hε hF hS (hg k).1 (hE k))
          (fun k hk => by rw [hB k hk, map_zero]) k
        rw [← map_sum, hsum, h0, map_zero] at h2
        exact h2.symm
      refine Subtype.ext ?_
      rw [← hsum]
      exact Finset.sum_eq_zero fun k _ => h1 k
    · obtain ⟨v, hv, e⟩ := H.le_map hF hn hσ hα hp T h1T hirr Q.2
      exact ⟨⟨v, hv⟩, Subtype.ext e⟩)

theorem Weights.coe_closedEquiv (v : I.hatClosedX σ) :
    ((H.closedEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim v : T.carrier) : FockN (n + 2)) =
      I.miuraX hF (b.coord j₀) v := rfl

section Module

variable [FiniteDimensional ℂ E]

/-- **The reduction of the induced module is the submodule** of the Fock module, as a vector
space. -/
def Weights.cohEquiv : I.CohX σ ≃ₗ[ℂ] T.carrier :=
  (I.hatCohX σ hF).symm.trans (H.closedEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim)

/-- **The Miura map is an isomorphism of modules of `W_N`** from the reduction of the induced module
onto the submodule `T` of the Fock module. -/
def Weights.moduleEquiv :
    (I.reductionModule hn hF hσ hα (Nat.succ_ne_zero _)).Equiv T.toWeakModule where
  toLinearEquiv := H.cohEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim
  map_mode u m v := by
    obtain ⟨a, rfl⟩ := exists_hatClosed_eq hF hα (Nat.succ_ne_zero _) u
    obtain ⟨v, rfl⟩ := (I.hatCohX σ hF).surjective v
    have h1 : mode ((I.reductionModule hn hF hσ hα (Nat.succ_ne_zero _)).YM
        (cohZeroEquivW hF hα (Nat.succ_ne_zero _) (D₀.cohZeroMk 1 _ ⟨a, a.2.2⟩))) m
          (I.hatCohX σ hF v) = I.hatCohX σ hF
            ⟨I.twMode hn hF m a v, I.twMode_mem_hatClosedX hn hF hσ a.2 m v.2⟩ :=
      I.reductionModule_mode hn hF hσ hα _ _ m _
    rw [h1]
    refine Subtype.ext ?_
    change _ = mode ((fock (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα P).YM
      ((cohZeroEquivW hF hα (Nat.succ_ne_zero _) (D₀.cohZeroMk 1 _ ⟨a, a.2.2⟩) :
        (subalgebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα (n + 2)).carrier) : FockN (n + 2))) m
          (H.cohEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim (I.hatCohX σ hF v) : T.carrier)
    rw [coe_cohZeroEquivW hF hα (Nat.succ_ne_zero _) a, cohEquiv, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      coe_closedEquiv, coe_closedEquiv, H.miuraX_act hF hn hα hp a.2.1 m v.2.1]

/-- The class of the highest weight vector of the bottom goes to the vector `1`. -/
theorem Weights.moduleEquiv_bot :
    (((H.moduleEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim).toLinearEquiv
      (I.cohMk σ ⟨I.bot (b j₀), I.hatClosedX_le σ H.bot_mem_hatClosedX⟩) : T.carrier) :
        FockN (n + 2)) = 1 := by
  have h1 : (H.moduleEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim).toLinearEquiv =
      H.cohEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim := rfl
  rw [← I.hatCohX_apply σ hF ⟨I.bot (b j₀), H.bot_mem_hatClosedX⟩, h1, cohEquiv,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, coe_closedEquiv]
  exact miuraX_bot hF

include H HB hε hS hp h1T hirr hdim in
/-- **The reduction of an induced module** with the character shifted by the modes `σ`.  Under the
hypotheses of this section the reduction of the induced module, as a module of `W_N`
(`Induced.reductionModule`), is irreducible, and it is isomorphic to the submodule `T` of the Fock
module of momentum `P`, with the class of the highest weight vector of the bottom as the vector
`1`. -/
theorem Weights.irreducible_and_equiv :
    (I.reductionModule hn hF hσ hα (Nat.succ_ne_zero _)).IsIrreducible ∧
      ∃ e : (I.reductionModule hn hF hσ hα (Nat.succ_ne_zero _)).Equiv T.toWeakModule,
        ((e.toLinearEquiv (I.cohMk σ ⟨I.bot (b j₀), I.hatClosedX_le σ H.bot_mem_hatClosedX⟩) :
          T.carrier) : FockN (n + 2)) = 1 :=
  ⟨(H.moduleEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim).irreducible hirr,
    H.moduleEquiv HB hε hF hS hn hσ hα hp T h1T hirr hdim,
    H.moduleEquiv_bot HB hε hF hS hn hσ hα hp T h1T hirr hdim⟩

end Module

end Data.Induced

end

end VOA.DSSln
