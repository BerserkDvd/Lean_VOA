/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedCoordinates
import VOA.Examples.FockShift

/-!
# The Miura map of an induced module

Let `I` be an induced module of the complex of `𝔰𝔩_N` with a basis `b_j` of weight vectors of the
bottom, among them a highest weight vector `f₀ = b_{j₀}` of weight `λ` (`Induced.Weights`).  The
Miura map of the algebra (`Examples.DSSlnMiura`) takes the hatted span of the algebra to the
polynomials in the creation modes of `N` bosons.  The *Miura map of the module* is the Miura map of
the algebra on the component along `f₀`: `R f v ↦ ε(f) miura(v)`, `ε` the coordinate of `f₀`
(`Induced.miuraX`).

**Theorem** (`Induced.Weights.miuraX_mode`).  On the hatted span of the module this map intertwines
the modes of every vector of the hatted span of the algebra with the modes of its image on the Fock
module of momentum `p`, if `∑_a θ_t(a) p_a = λ_t`, where the diagonal current `Ĵ_tt` goes to the
boson with the coefficients `θ_t`.

The map kills the vectors of positive depth above the depth of `f₀`, and the modes of a vector of
positive depth raise the depth; so both sides vanish except for polynomials in the diagonal currents
on `f₀`.  There it is enough to consider the diagonal currents, whose zero modes on `f₀` have the
additional term `λ_t`.

**Twisted modes** (`Induced.Weights.miuraX_twMode`).  For the reduction with the character shifted
by the modes `σ_r = ν_{N−2−r} − ν_{N−1−r}` the states of the algebra act by twisted modes
(`Examples.DSSlnInducedAction`).  The map intertwines them with the modes on the Fock module of
momentum `p + (ℓ + N)ν`: the twist adds the momentum `(ℓ + N)ν` (`Examples.FockShift`).

## Main declarations

* `ModeAction.restrict`.
* `Induced.comp`, `Induced.miuraX`, `Induced.miuraX_R`, `Induced.Weights`.
* `Induced.Weights.miuraX_eq_zero_of_eigen`, `Induced.Weights.miuraX_shift_eq_zero`.
* `Induced.miuraX_Hd_neg`, `Induced.Weights.miuraX_Hd_nonneg`.
* **`Induced.Weights.miuraX_mode`**, **`Induced.Weights.miuraX_twMode`**.
-/

namespace VOA

open Sl2SemiInfinite
open Module (End)

/-- The restriction of an action by modes to a smaller space of states. -/
def ModeAction.restrict {𝒱 X : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperVertexAlgebra 𝒱}
    [AddCommGroup X] [Module ℂ X] {H : TranslationCovariant V} {S S' : Submodule ℂ 𝒱}
    (A : ModeAction H S X) (h : S' ≤ S) (hT : ∀ a ∈ S', H.T a ∈ S') : ModeAction H S' X where
  act := A.act
  T_mem := hT
  T_mode a ha := A.T_mode a (h ha)
  nprod ha hb := A.nprod (h ha) (h hb)

end VOA

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial
open Module (End)
open scoped TensorProduct
open Finset (range)

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §1  The component along a linear form on the bottom -/

/-- The component of the vectors of the complex along a linear form on the bottom. -/
def comp (ε : E →ₗ[ℂ] ℂ) : M →ₗ[ℂ] M₀ :=
  (TensorProduct.lid ℂ M₀).toLinearMap ∘ₗ ε.rTensor M₀ ∘ₗ
    ((TensorProduct.lift I.R).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr I.R_injective)).choose

theorem comp_R (ε : E →ₗ[ℂ] ℂ) (f : E) (v : M₀) : I.comp ε (I.R f v) = ε f • v := by
  have h := LinearMap.congr_fun ((TensorProduct.lift I.R).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr I.R_injective)).choose_spec (f ⊗ₜ v)
  rw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.id_apply] at h
  rw [comp, LinearMap.comp_apply, LinearMap.comp_apply, h, LinearMap.rTensor_tmul]
  exact TensorProduct.lid_tmul _ _

theorem comp_mem_hatSpan (ε : E →ₗ[ℂ] ℂ) {y : M} (hy : y ∈ I.hatX) : I.comp ε y ∈ D₀.hatSpan := by
  refine Submodule.iSup_induction _ (motive := fun y => I.comp ε y ∈ D₀.hatSpan) hy
    (fun f x hx => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb
  obtain ⟨v, hv, rfl⟩ := hx
  rw [comp_R]
  exact Submodule.smul_mem _ _ hv

/-- **The Miura map of the module**: the Miura map of the algebra on the component along a linear
form on the bottom. -/
def miuraX (hF : D₀.Free) (ε : E →ₗ[ℂ] ℂ) : M →ₗ[ℂ] FockN N := D₀.miura hF ∘ₗ I.comp ε

theorem miuraX_R (hF : D₀.Free) (ε : E →ₗ[ℂ] ℂ) (f : E) (v : M₀) :
    I.miuraX hF ε (I.R f v) = ε f • D₀.miura hF v := by
  rw [miuraX, LinearMap.comp_apply, comp_R, map_smul]

theorem ι_Dρ (a : M₀) : I.ι (D₀.Dρ a) = D.Dρ (I.ι a) := by
  simp only [Dρ_eq_sum, map_sum, map_smul, I.ι_mode, I.ι_Jhat]

/-! ## §2  Weights of the bottom -/

/-- **A basis of weight vectors of the bottom** `E`, with a highest weight vector `b j₀` of weight
`λ`: the depth of `b j` is `c₀ + δ_j`, with `δ_j ∈ ℕ`, and `δ_j = 0` only for `j = j₀`. -/
structure Weights {J : Type*} (b : Module.Basis J ℂ E) (δ : J → ℕ) (c₀ : ℂ) (j₀ : J)
    (lam : Fin N → ℂ) : Prop where
  depth : ∀ j, ∑ t : Fin N, (t.val : ℂ) • I.e t t (b j) = (c₀ + δ j) • b j
  zero : ∀ j, δ j = 0 ↔ j = j₀
  diag : ∀ t, I.e t t (b j₀) = lam t • b j₀
  upper : ∀ r s, r < s → I.e r s (b j₀) = 0

section Miura

variable {I} {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {δ : J → ℕ} {c₀ : ℂ} {j₀ : J}
  {lam : Fin N → ℂ} (H : I.Weights b δ c₀ j₀ lam) (hF : D₀.Free)

include H

omit [Finite J] in
theorem Weights.coord_mul (j : J) (x : ℂ) : (δ j : ℂ) * (b.coord j₀ (b j) * x) = 0 := by
  by_cases h : δ j = 0
  · rw [h, Nat.cast_zero, zero_mul]
  · have h1 : j ≠ j₀ := fun e => h ((H.zero j).mpr e)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne' h1, zero_mul,
      mul_zero]

/-- The component along the highest weight vector preserves the depth. -/
theorem Weights.comp_Dρ {y : M} (hy : y ∈ I.hatX) :
    I.comp (b.coord j₀) ((D.Dρ - c₀ • 1) y) = D₀.Dρ (I.comp (b.coord j₀) y) := by
  refine I.hatVec_induction b (C := fun y => I.comp (b.coord j₀) ((D.Dρ - c₀ • 1) y) =
    D₀.Dρ (I.comp (b.coord j₀) y)) ?_ ?_ ?_ ?_ hy
  · simp only [map_zero]
  · intro a d ha hd
    simp only [map_add, ha, hd]
  · intro p
    rw [I.Dρ_hatVec b H.depth, map_smul, hatVec, comp_R, map_smul, Dρ_hatState, smul_smul,
      smul_smul]
    congr 1
    have h := H.coord_mul p.1 1
    push_cast
    linear_combination h
  · intro r a ha
    simp only [map_smul, ha]

/-- **The Miura map kills the vectors of positive depth.** -/
theorem Weights.miuraX_eq_zero_of_eigen {y : M} (hy : y ∈ I.hatX) {d : ℂ} (hd : d ≠ 0)
    (he : (D.Dρ - c₀ • 1) y = d • y) : I.miuraX hF (b.coord j₀) y = 0 := by
  have h1 := H.comp_Dρ hy
  rw [he, map_smul] at h1
  exact D₀.miura_eq_zero_of_eigen hF (I.comp_mem_hatSpan _ hy) hd h1.symm

/-- An operator that raises the depth goes to zero. -/
theorem Weights.miuraX_shift_eq_zero {A : End ℂ M} {d : ℕ} (hd : 1 ≤ d) (hA : Shift D.Dρ A d)
    (hAmem : ∀ v ∈ I.hatX, A v ∈ I.hatX) {y : M} (hy : y ∈ I.hatX) :
    I.miuraX hF (b.coord j₀) (A y) = 0 := by
  refine I.hatVec_induction b (C := fun y => I.miuraX hF (b.coord j₀) (A y) = 0) ?_ ?_ ?_ ?_ hy
  · simp only [map_zero]
  · intro a d ha hd
    rw [map_add, map_add, ha, hd, add_zero]
  · intro p
    refine H.miuraX_eq_zero_of_eigen hF (hAmem _ (I.hatVec_mem b p))
      (d := ((δ p.1 + hatDepth p.2.1 p.2.2 + d : ℕ) : ℂ)) (Nat.cast_ne_zero.mpr (by omega)) ?_
    have h1 := I.Dρ_hatVec b H.depth p
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_iff_eq_add,
      ← add_smul] at h1
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hA.apply_eigen h1,
      ← sub_smul]
    congr 1
    push_cast
    ring
  · intro r a ha
    rw [map_smul, map_smul, ha, smul_zero]

/-- The Miura map on a monomial of positive depth. -/
theorem Weights.miuraX_hatVec {p : J × Idx₂ N} (hp : δ p.1 + hatDepth p.2.1 p.2.2 ≠ 0) :
    I.miuraX hF (b.coord j₀) (I.hatVec b p) = 0 :=
  H.miuraX_eq_zero_of_eigen hF (I.hatVec_mem b p) (Nat.cast_ne_zero.mpr hp)
    (I.Dρ_hatVec b H.depth p)

/-! ## §3  The diagonal currents -/

omit H in
theorem ι_Hd (m : ℕ) : I.ι (D₀.Hd m) = D.Hd m := I.ι_hd 0 m

omit H [Finite J] in
/-- The creation modes of the sums of the diagonal hatted currents. -/
theorem miuraX_Hd_neg (ε : E →ₗ[ℂ] ℂ) (m k : ℕ) {y : M} (hy : y ∈ I.hatX) :
    I.miuraX hF ε (mode (W.Y (D.Hd m)) (-(k : ℤ) - 1) y) =
      oscθ (ℓ + N) (thetaHd m) (-(k : ℤ) - 1) (I.miuraX hF ε y) := by
  refine I.hatX_induction (C := fun y => I.miuraX hF ε (mode (W.Y (D.Hd m)) (-(k : ℤ) - 1) y) =
      oscθ (ℓ + N) (thetaHd m) (-(k : ℤ) - 1) (I.miuraX hF ε y)) ?_ ?_ ?_ ?_ hy
  · simp only [map_zero]
  · intro a d ha hd
    simp only [map_add, ha, hd]
  · intro f w
    rw [← I.R_hd, miuraX_R, miuraX_R, D₀.miura_Hd hF m _ (D₀.st_mem_hatSpan hF w), map_smul]
  · intro r a ha
    simp only [map_smul, ha]

/-- The other modes of the sums of the diagonal hatted currents: the zero modes have an additional
term, the weight of the highest weight vector. -/
theorem Weights.miuraX_Hd_nonneg (m n : ℕ) {y : M} (hy : y ∈ I.hatX) :
    I.miuraX hF (b.coord j₀) (mode (W.Y (D.Hd m)) n y) =
      oscθ (ℓ + N) (thetaHd m) n (I.miuraX hF (b.coord j₀) y) +
        (if n = 0 then ∑ t, ind m t * lam t else 0) • I.miuraX hF (b.coord j₀) y := by
  have hstab : ∀ (m : ℕ) (n : ℤ), ∀ v ∈ I.hatX, mode (W.Y (D.Hd m)) n v ∈ I.hatX :=
    fun m n v hv => by
      rw [← ι_Hd (I := I)]
      exact I.mode_mem_hatX hF (D₀.Hd_mem_hatSpan hF m) n hv
  revert m n
  refine I.hatVec_induction b (C := fun y => ∀ m n : ℕ,
    I.miuraX hF (b.coord j₀) (mode (W.Y (D.Hd m)) n y) =
      oscθ (ℓ + N) (thetaHd m) n (I.miuraX hF (b.coord j₀) y) +
        (if n = 0 then ∑ t, ind m t * lam t else 0) • I.miuraX hF (b.coord j₀) y) ?_ ?_ ?_ ?_ hy
  · intro m n
    simp only [map_zero, smul_zero, add_zero]
  · intro a d ha hd m n
    simp only [map_add, ha, hd, smul_add]
    abel
  · intro p
    obtain ⟨j, κ, ω⟩ := p
    by_cases hp : δ j + hatDepth κ ω = 0
    · have hj : j = j₀ := (H.zero j).mp (by omega)
      have hd : hatDepth κ ω = 0 := by omega
      obtain ⟨rfl, -⟩ := hatDepth_eq_zero hd
      subst hj
      refine D₀.depth_zero_induction hF (fun v => ∀ m n : ℕ,
        I.miuraX hF (b.coord j) (mode (W.Y (D.Hd m)) n (I.R (b j) v)) =
          oscθ (ℓ + N) (thetaHd m) n (I.miuraX hF (b.coord j) (I.R (b j) v)) +
            (if n = 0 then ∑ t, ind m t * lam t else 0) •
              I.miuraX hF (b.coord j) (I.R (b j) v)) ?_ ?_ κ hd
      · intro m n
        have h1 : mode (W.Y (D.Hd m)) n (I.R (b j) W₀.vacuum) =
            (if n = 0 then ∑ t, ind m t * lam t else 0) • I.R (b j) W₀.vacuum := by
          rw [mode_Hd, LinearMap.sum_apply]
          have h2 : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) n (I.R (b j) W₀.vacuum) =
              if n = 0 then lam t • I.R (b j) W₀.vacuum else 0 := fun t => by
            refine (I.Jhat_bot t t n (b j)).trans ?_
            rw [H.diag, bot, map_smul, LinearMap.smul_apply]
          simp only [LinearMap.smul_apply, h2]
          by_cases hn : n = 0
          · simp only [hn, ite_eq_left, smul_smul, Finset.sum_smul]
          · simp only [hn, smul_zero, Finset.sum_const_zero, zero_smul, ite_false]
        rw [h1, map_smul, miuraX_R, D₀.miura_vacuum hF, map_smul,
          oscθ_vacuum _ _ (Int.natCast_nonneg n), smul_zero, zero_add]
      · intro l hl w hw ih m n
        have hR : I.R (b j) (slotX W₀ D₀.gen₂ l w) =
            mode (W.Y (D.Hd ((ofLex l).1.i.val + 1))) (-((ofLex l).2 : ℤ) - 1) (I.R (b j) w) := by
          rw [D₀.slotX_cartan hl]
          exact I.R_hd _ _ _ _ _
        have hwX := I.R_mem_hatX (b j) hw
        rw [hR, D.Hd_comm, map_add, miuraX_Hd_neg hF _ _ _ (hstab m n _ hwX), ih m n,
          miuraX_Hd_neg hF _ _ _ hwX, oscθ_comm, sum_thetaHd_mul, map_smul, map_add, map_smul]
        have e : ((((n : ℕ) : ℤ) : ℂ)) * ((ℓ + N) *
            ∑ t : Fin N, ∑ s : Fin N, if t.val < m ∧ s.val < (ofLex l).1.i.val + 1 then
              kd N t t s s else 0) = (((n : ℕ) : ℤ) : ℂ) * (ℓ + N) *
            ∑ t : Fin N, ∑ s : Fin N, if t.val < m ∧ s.val < (ofLex l).1.i.val + 1 then
              kd N t t s s else 0 := by ring
        rw [e]
        abel
    · intro m n
      rw [H.miuraX_hatVec hF hp, map_zero, smul_zero, add_zero]
      refine H.miuraX_eq_zero_of_eigen hF (hstab m n _ (I.hatVec_mem b _))
        (Nat.cast_ne_zero.mpr hp) ?_
      have h1 := I.Dρ_hatVec b H.depth (j, (κ, ω))
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_iff_eq_add,
        ← add_smul] at h1
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        (D.shift_hd 0 m n).apply_eigen h1, ← sub_smul]
      congr 1
      push_cast
      ring
  · intro r a ha m n
    simp only [map_smul, ha, smul_add]
    rw [smul_comm r]

/-! ## §4  All states -/

variable (hα : ℓ + N - 1 + 1 ≠ 0) (p : Fin N → ℂ)

omit H in
/-- The even states of the span of the hatted monomials of the algebra. -/
def _root_.VOA.DSSln.Data.evenHat (D₀ : Data W₀ N ℓ) : Submodule ℂ M₀ :=
  D₀.hatSpan ⊓ W₀.parity 0

omit H [Finite J] in
include hF in
theorem _root_.VOA.DSSln.Data.T_mem_evenHat {a : M₀} (ha : a ∈ D₀.evenHat) :
    D₀.H.T a ∈ D₀.evenHat := by
  refine ⟨D₀.T_mem_hatSpan hF ha.1, ?_⟩
  rw [T_eq]
  exact W₀.parity_mode a ha.2 _ W₀.vacuum_parity _

omit H in
/-- The action of the even states of the span on the Fock module of momentum `p`, through the Miura
map. -/
def _root_.VOA.DSSln.Data.actFock (hF : D₀.Free) (hα : ℓ + N - 1 + 1 ≠ 0) (p : Fin N → ℂ) :
    ModeAction D₀.H D₀.evenHat (FockN N) :=
  ModeAction.ofWeakModule (Miura.fock (ℓ + N - 1) hα p) (D₀.miura hF)
    (fun _ ha => D₀.T_mem_evenHat hF ha)
    (fun a ha => by
      rw [T_eq, D₀.miura_mode hF hα ha.1 D₀.vacuum_mem_hatSpan, D₀.miura_vacuum hF]
      exact (T_eq (Sl2CosetConcrete.voaTranslation (Miura.ambient (ℓ + N - 1) hα N)) _).symm)
    (fun a ha b hb => D₀.miura_mode hF hα ha.1 hb.1 _) inf_le_right

omit H in
/-- The action of the even states of the span on the complex of the module. -/
def actHat (I : D₀.Induced D E) (hF : D₀.Free) : ModeAction D₀.H D₀.evenHat M :=
  I.actW.restrict le_top fun _ ha => D₀.T_mem_evenHat hF ha

variable (hp : ∀ t, ∑ a, theta t a * p a = lam t)

include hp

/-- **The sums of the diagonal hatted currents are intertwined.** -/
theorem Weights.Hd_mem (m : ℕ) : D₀.Hd m ∈ ModeAction.Intertwined (I.actHat hF)
    (D₀.actFock hF hα p) I.hatX (I.miuraX hF (b.coord j₀)) := by
  have heven : D₀.Hd m ∈ W₀.parity 0 := by
    rw [Hd_eq_sum]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (D₀.Jhat_even t t)
  refine ⟨⟨D₀.Hd_mem_hatSpan hF m, heven⟩, fun n y hy => ?_⟩
  refine ⟨I.mode_mem_hatX hF (D₀.Hd_mem_hatSpan hF m) n hy, ?_⟩
  change I.miuraX hF (b.coord j₀) (mode (W.Y (I.ι (D₀.Hd m))) n y) =
    mode ((Miura.fock (ℓ + N - 1) hα p).YM (D₀.miura hF (D₀.Hd m))) n (I.miuraX hF (b.coord j₀) y)
  have h1 : D₀.miura hF (D₀.Hd m) = currentStateN N (thetaHd m) := by
    have h := D₀.miura_Hd hF m (-1) D₀.vacuum_mem_hatSpan
    rwa [(W₀.creation _).1, D₀.miura_vacuum hF, show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num,
      oscθ_creation, mul_one] at h
  have h2 : ∑ a, thetaHd m a * p a = ∑ t, ind m t * lam t := by
    simp only [thetaHd, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hp t, ind, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, zero_mul]
  rw [ι_Hd, h1, Miura.fock_currentStateN, Miura.fockCur_eq, h2, sub_add_cancel]
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [miuraX_Hd_neg hF _ _ _ hy, ite_eq_right (by omega), add_zero]
    rfl
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [H.miuraX_Hd_nonneg hF m k hy]
    congr 1
    by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left (by omega)]
    · rw [ite_eq_right hk, ite_eq_right (by omega), zero_smul]

/-- **The states of the words of depth zero are intertwined.** -/
theorem Weights.st_mem (w : List (Sp N × ℕ)) (hw : rk depthSp w = 0) : st W₀ D₀.gen₂ w ∈
    ModeAction.Intertwined (I.actHat hF) (D₀.actFock hF hα p) I.hatX
      (I.miuraX hF (b.coord j₀)) := by
  induction w with
  | nil =>
    refine ⟨⟨D₀.vacuum_mem_hatSpan, W₀.vacuum_parity⟩, fun n y hy => ?_⟩
    change mode (W.Y (I.ι W₀.vacuum)) n y ∈ I.hatX ∧ I.miuraX hF (b.coord j₀)
      (mode (W.Y (I.ι W₀.vacuum)) n y) = mode ((Miura.fock (ℓ + N - 1) hα p).YM
        (D₀.miura hF W₀.vacuum)) n (I.miuraX hF (b.coord j₀) y)
    have h1 : mode ((Miura.fock (ℓ + N - 1) hα p).YM (1 : FockN N)) n
        (I.miuraX hF (b.coord j₀) y) = if n = -1 then I.miuraX hF (b.coord j₀) y else 0 :=
      (Miura.fock (ℓ + N - 1) hα p).act_vacuum n _
    rw [I.ι_vacuum, vacuum_mode, D₀.miura_vacuum hF, h1]
    split_ifs
    · exact ⟨hy, rfl⟩
    · exact ⟨Submodule.zero_mem _, map_zero _⟩
  | cons x w ih =>
    rw [rk_cons] at hw
    have ih' := ih (by omega)
    have hx : depthSp x.1 = 0 := by omega
    obtain ⟨u, j⟩ := x
    rw [st_cons, op]
    cases u with
    | e γ =>
      change mode (W₀.Y 0) _ _ ∈ _
      rw [map_zero, mode_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | b γ =>
      change mode (W₀.Y 0) _ _ ∈ _
      rw [map_zero, mode_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | x γ =>
      have hγ : γ.ht - 1 = 0 := hx
      have hint : D₀.gen₂ (Sp.x γ) ∈ ModeAction.Intertwined (I.actHat hF) (D₀.actFock hF hα p)
          I.hatX (I.miuraX hF (b.coord j₀)) := by
        change hd D₀.Jhat (γ.ht - 1) (γ.i.val + 1) ∈ _
        rw [hγ]
        exact H.Hd_mem hF hα p hp _
      refine ModeAction.Intertwined.neg_mode ih' ih'.1.2 (fun a ha ha' n => ?_) j hint hint.1.2
      exact ⟨D₀.mode_mem_hatSpan hF ha.1 ih'.1.1 _, by
        have h := W₀.parity_mode a ha' _ ih'.1.2 (-(n : ℤ) - 1)
        rwa [add_zero] at h⟩
    | c γ =>
      have h1 := γ.ht_pos
      have h2 : γ.ht = 0 := hx
      omega
    | p d =>
      have h2 : d.val + 1 = 0 := hx
      omega

/-- **The Miura map of the module intertwines the modes of all the vectors of the span of the hatted
monomials** with the modes of their images on the Fock module of momentum `p`. -/
theorem Weights.miuraX_mode {a : M₀} (ha : a ∈ D₀.hatSpan) (n : ℤ) {y : M} (hy : y ∈ I.hatX) :
    I.miuraX hF (b.coord j₀) (mode (W.Y (I.ι a)) n y) =
      mode ((Miura.fock (ℓ + N - 1) hα p).YM (D₀.miura hF a)) n
        (I.miuraX hF (b.coord j₀) y) := by
  refine Submodule.span_induction (p := fun a _ => I.miuraX hF (b.coord j₀)
    (mode (W.Y (I.ι a)) n y) = mode ((Miura.fock (ℓ + N - 1) hα p).YM (D₀.miura hF a)) n
      (I.miuraX hF (b.coord j₀) y)) ?_ ?_ ?_ ?_ (D₀.hatSpan_le_span_st ha)
  · rintro _ ⟨w, rfl⟩
    by_cases hw : rk depthSp w = 0
    · exact ((H.st_mem hF hα p hp w hw).2 n y hy).2
    · have hshift : Shift D.Dρ (mode (W.Y (I.ι (st W₀ D₀.gen₂ w))) n) (rk depthSp w : ℕ) :=
        fun x => by
          have h := zero_mode_comm D.H D.hρ_even
            (I.ι_parity _ _ (st_mem_parity (D₀.gens₂ hF.trace) w)) n x
          have e : mode (W.Y D.hρ) 0 (I.ι (st W₀ D₀.gen₂ w)) =
              (rk depthSp w : ℂ) • I.ι (st W₀ D₀.gen₂ w) := by
            have h1 := I.ι_Dρ (st W₀ D₀.gen₂ w)
            rw [D₀.Dρ_st, map_smul] at h1
            exact h1.symm
          rw [koszul_zero_left, one_smul, e, map_smul, mode_smul, LinearMap.smul_apply] at h
          exact h
      have hzero : D₀.miura hF (st W₀ D₀.gen₂ w) = 0 :=
        D₀.miura_eq_zero_of_eigen hF (D₀.st_mem_hatSpan hF w) (Nat.cast_ne_zero.mpr hw) (D₀.Dρ_st w)
      rw [hzero, map_zero, mode_zero, LinearMap.zero_apply]
      exact H.miuraX_shift_eq_zero hF (Nat.one_le_iff_ne_zero.mpr hw) hshift
        (fun v hv => I.mode_mem_hatX hF (D₀.st_mem_hatSpan hF w) n hv) hy
  · simp only [map_zero, mode_zero, LinearMap.zero_apply]
  · intro a c _ _ ha hc
    simp only [map_add, mode_add, LinearMap.add_apply, ha, hc]
  · intro r a _ ha
    simp only [map_smul, mode_smul, LinearMap.smul_apply, ha]

/-- **The Miura map of the module intertwines the twisted modes** with the modes on the Fock module
whose momentum is shifted by `(ℓ + N)ν`. -/
theorem Weights.miuraX_twMode {ν : Fin N → ℤ} (hn : D₀.LiNilpotent fun t => ν (Fin.rev t)) {a : M₀}
    (ha : a ∈ D₀.hatSpan) (n : ℤ) {y : M} (hy : y ∈ I.hatX) :
    I.miuraX hF (b.coord j₀) (I.twMode hn hF n a y) =
      mode ((Miura.fock (ℓ + N - 1) hα (p + Miura.momentum (ℓ + N - 1) ν)).YM (D₀.miura hF a)) n
        (I.miuraX hF (b.coord j₀) y) := by
  refine hat_charge_induction hF (fun t => ν (Fin.rev t))
    (P := fun a => I.miuraX hF (b.coord j₀) (I.twMode hn hF n a y) =
      mode ((Miura.fock (ℓ + N - 1) hα (p + Miura.momentum (ℓ + N - 1) ν)).YM (D₀.miura hF a)) n
        (I.miuraX hF (b.coord j₀) y)) ?_ (fun a c h1 h2 => ?_) (fun q a ha hq => ?_) ha
  · simp only [map_zero, LinearMap.zero_apply, mode_zero]
  · simp only [map_add, LinearMap.add_apply, mode_add, h1, h2]
  · obtain ⟨K, hK⟩ := hn a
    have hK' : ∀ k : ℕ, K ≤ k → LiOp.E (Miura.ambient (ℓ + N - 1) hα N).toPreVertexAlgebra.toSuper
        (Miura.momState (ℓ + N - 1) (Miura.momentum (ℓ + N - 1) ν)) k (D₀.miura hF a) = 0 :=
      fun k hk => (miura_liE hα ν hF k ha).symm.trans (by rw [hK k hk, map_zero])
    rw [I.twMode_of_mem hn hF hq n hK, map_sum,
      Miura.fock_add_mode _ hα p _ hK']
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : LiOp.E (Miura.ambient (ℓ + N - 1) hα N).toPreVertexAlgebra.toSuper
        (Miura.momState (ℓ + N - 1) (Miura.momentum (ℓ + N - 1) ν)) k (D₀.miura hF a) =
          D₀.miura hF (D₀.liE (fun t => ν (Fin.rev t)) k a) := (miura_liE hα ν hF k ha).symm
    rw [h1, H.miuraX_mode hF hα p hp (liE_mem_hatSpan _ hF k ha) _ hy]
    by_cases h0 : q = 0
    · rw [h0, add_zero]
    · have h2 : D₀.miura hF (D₀.liE (fun t => ν (Fin.rev t)) k a) = 0 := by
        rw [miura_liE hα ν hF k ha, miura_eq_zero_of_charge hF _ h0 ha hq, map_zero]
      rw [h2, map_zero, mode_zero, mode_zero]

end Miura

end Data.Induced

end

end VOA.DSSln
