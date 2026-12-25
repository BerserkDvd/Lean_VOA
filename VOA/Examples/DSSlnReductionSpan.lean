/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedMiura
import VOA.Examples.DSSlnInducedSymbols
import VOA.Examples.DSSlnInducedVanishing
import VOA.Examples.DSSlnReductionProducts

/-!
# Spaces that contain all closed vectors of the reduction of an induced module

Let the principal character be shifted by the modes `σ_r = μ_{r+1} − μ_r`, let `h` be the current of
the coweight `μ` with the coefficients `C_l` of the exponential of its creation modes, let `u_ζ` be
a homogeneous basis of the kernel of the part `P_σ` of the character on the complex of the algebra,
and let `b_j` be a weight basis of the bottom of an induced module.

**Theorem** (`Induced.hatClosedX_le_products`).  Let a space of closed vectors of ghost number zero
contain, up to vectors of lower depth, the combinations

  `c_m(u_ζ, b_j) = ∑_l C_l (u_ζ)₍ₗ₋ₘ₋₁₎b_j`,  `m ≥ 0`.

Then it contains all closed vectors of ghost number zero of the hatted span.

**Proof.**  Let `S` be the operator `R f v ↦ R f (Tv + h₍₋₁₎v)`.  By `Examples.DSSlnInducedSymbols`

  `c_m(K, f) = ∑_{i ≥ m} S^{(i)} A_{i−m}(K, f)`,  `A_0(K, f) = R f K`

(`Induced.symC_eq`).  If the `c_m` lie in the kernel of `P_σ`, so do the `A_j` (`Induced.symA_mem`),
because `S` preserves this kernel (`Induced.up_Tcur_mem`).  The degree of `A_j` is lower by `j`, so
by induction on the degree the space contains `S^{(i)} R b_j u_ζ` for all `i`, up to vectors of
lower depth (`Induced.up_divS_mem_sup`).  For `i = 0` these are all parts of highest depth of closed
vectors, and the theorem follows by induction on the depth.

## Main declarations

* `Data.Stress.om_zero`, `Data.Tcur`, `Data.Pt_Tcur` — the operator `T + h₍₋₁₎` on the algebra.
* `Induced.symC`, `Induced.symC_eq`.
* `Data.Dρ_mode`, `Induced.flowDeg_mode` — the gradings of the modes.
* `Induced.symKer`, `Induced.up_divS_mem`, `Induced.symC_spec`, `Induced.symA_mem`.
* `Induced.up_divS_mem_sup`, **`Induced.hatClosedX_le_products`**.
-/

namespace VOA.LiOp

open Sl2SemiInfinite
open Module (End)
open Finset (range)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {h : M}

/-- An operator that commutes with the creation modes of the current commutes with their
exponential. -/
theorem cre_comm {A : End ℂ M} (hA : ∀ (m : ℕ) (x : M), A (mode (W.Y h) (-(m : ℤ) - 1) x) =
    mode (W.Y h) (-(m : ℤ) - 1) (A x)) (l : ℕ) : ∀ x, A (cre W h l x) = cre W h l (A x) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro x
  rcases l with _ | l
  · rw [cre_zero]; rfl
  have hne : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  refine smul_right_injective M hne ?_
  change ((l : ℂ) + 1) • _ = ((l : ℂ) + 1) • _
  rw [← map_smul, cre_succ, cre_succ, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [hA, ih (l - m) (by omega)]

/-- An operator that is shifted by the creation modes of the current by their degrees is shifted by
the coefficients of their exponential. -/
theorem cre_shift {A : End ℂ M} (hA : ∀ (m : ℕ) (x : M), A (mode (W.Y h) (-(m : ℤ) - 1) x) =
    mode (W.Y h) (-(m : ℤ) - 1) (A x) + ((m : ℂ) + 1) • mode (W.Y h) (-(m : ℤ) - 1) x) (l : ℕ) :
    ∀ x, A (cre W h l x) = cre W h l (A x) + (l : ℂ) • cre W h l x := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro x
  rcases l with _ | l
  · rw [cre_zero, Nat.cast_zero, zero_smul, add_zero]; rfl
  have hne : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  refine smul_right_injective M hne ?_
  change ((l : ℂ) + 1) • _ = ((l : ℂ) + 1) • _
  rw [← map_smul, cre_succ, map_sum, smul_add, cre_succ, smul_comm, cre_succ, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [hA, ih (l - m) (by omega), map_add, map_smul, add_assoc, ← add_smul]
  push_cast [Nat.cast_sub hm']
  congr 2
  ring

end VOA.LiOp

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc DepthFiltration
open Module (End)
open scoped TensorProduct
open Finset (range)

noncomputable section

/-! ## §1  The operator `T + h₍₋₁₎` on the complex of the algebra -/

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  {D : Data W N ℓ} {S : M}

/-- **The mode of index zero of the conformal vector is the translation.** -/
theorem Stress.om_zero (hS : D.Stress S) (hF : D.Free) (v : M) :
    mode (W.Y (D.om S)) 0 v = D.H.T v := by
  let G : Submodule ℂ M := LinearMap.ker (mode (W.Y (D.om S)) 0 - D.H.T)
  have hG : ∀ {a : M}, a ∈ G ↔ mode (W.Y (D.om S)) 0 a = D.H.T a := fun {a} => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  have hhd : ∀ p m : ℕ, hd D.J p m ∈ G := fun p m =>
    hd_mem G _ _ _ fun r s _ => hG.mpr (hS.conf_J r s).1
  have hgen : ∀ s : Sp N, D.gen₁ s ∈ G := by
    intro s
    cases s with
    | e γ => exact hG.mpr (hS.conf_J _ _).1
    | b γ => exact hG.mpr (hS.conf_b _ _).1
    | x γ => exact hhd _ _
    | c γ => exact hG.mpr (hS.conf_c _ _).1
    | p d => exact hhd _ _
  have h1 : G = ⊤ := by
    refine eq_top_of_stable hF ?_ fun x y hy => ?_
    · rw [hG, (W.creation _).2 0 le_rfl, D.T_vacuum]
    · have h2 := zero_mode_comm D.H hS.om_even ((D.gens₁ hF.trace).g_par x.1) (-(x.2 : ℤ) - 1) y
      have h3 := mode_T D.H (D.gen₁ x.1) (-(x.2 : ℤ) - 1) y
      have h4 := LiOp.T_mode_comm D.H (D.gen₁ x.1) (-(x.2 : ℤ) - 1) y
      rw [koszul_zero_left, one_smul, hG.mp hy, hG.mp (hgen x.1), NPCalc.mode_Y_T,
        ← Int.cast_smul_eq_zsmul ℂ] at h2
      rw [hG, op, h2, h4]
      push_cast
      module
  exact hG.mp (h1 ▸ Submodule.mem_top)

variable (D) in
/-- The operator `T + h₍₋₁₎` for the current of a coweight. -/
def Tcur (μ : Fin N → ℤ) : End ℂ M := D.H.T + mode (W.Y (D.hcur μ)) (-1)

variable (μ : Fin N → ℤ)

theorem Tcur_apply (v : M) : D.Tcur μ v = D.H.T v + mode (W.Y (D.hcur μ)) (-1) v := rfl

theorem Tcur_mem_hatSpan (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) : D.Tcur μ v ∈ D.hatSpan :=
  Submodule.add_mem _ (D.T_mem_hatSpan hF hv) (D.mode_mem_hatSpan hF (Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (D.Jhat_mem_hatSpan hF le_rfl)) hv (-1))

theorem Gh_Tcur (v : M) : D.Gh (D.Tcur μ v) = D.Tcur μ (D.Gh v) := by
  have h1 : D.Gh (D.H.T v) = D.H.T (D.Gh v) := by
    rw [Gh_apply, Gh_apply, map_neg, LiOp.T_mode_comm, Int.cast_zero, zero_smul, sub_zero]
  have h2 : D.Gh (mode (W.Y (D.hcur μ)) (-1) v) = mode (W.Y (D.hcur μ)) (-1) (D.Gh v) := by
    simp only [hcur_mode, map_sum, map_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := D.shift_Gh_Jhat t t (-1) v
    rw [zero_smul, add_zero] at h
    rw [h]
  rw [Tcur_apply, Tcur_apply, map_add, h1, h2]

theorem Dρ_Tcur (v : M) : D.Dρ (D.Tcur μ v) = D.Tcur μ (D.Dρ v) := by
  have h1 := D.shift_T v
  rw [zero_smul, add_zero] at h1
  rw [Tcur_apply, Tcur_apply, map_add, h1]
  simp only [hcur_mode, map_sum, map_smul, Dρ_comm_diag]

/-- The part of the character commutes with `T + h₍₋₁₎`. -/
theorem Pt_Tcur {σ : Fin N → ℕ} (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r)
    (v : M) : D.Pt 1 σ (D.Tcur μ v) = D.Tcur μ (D.Pt 1 σ v) := by
  obtain ⟨c₃, hh⟩ := hcur_isCurrent (D := D) μ
  simp only [Pt, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  by_cases hr : r'.val = r.val + 1
  · congr 1
    have h1 := (charge_c (D := D) μ r r' (-1)).apply_eigen (x := W.vacuum) (μ := 0) (by
      rw [(W.creation _).2 0 le_rfl, zero_smul])
    rw [(W.creation _).1, zero_add, ← hσ r r' hr] at h1
    exact LiOp.odd_S D.H hh (D.c_odd r r') h1 (fun k => by
      rw [hcur_mode]
      refine Finset.sum_eq_zero fun t _ => ?_
      have h2 := D.Jhat_mode_c t t r r' (k + 1)
      rw [ite_eq_right (by omega)] at h2
      push_cast at h2
      rw [h2, smul_zero]) v
  · rw [chi, ite_eq_right hr, zero_smul, zero_smul]

/-- `T + h₍₋₁₎` raises the energy plus the weight by one. -/
theorem Stress.flowDeg_Tcur (hS : D.Stress S) (hF : D.Free) (σ : Fin N → ℕ) (v : M) :
    D.flowDeg σ S (D.Tcur μ v) = D.Tcur μ (D.flowDeg σ S v) + D.Tcur μ v := by
  -- the energy
  have h1 : mode (W.Y (D.om S)) 1 (D.Tcur μ v) =
      D.Tcur μ (mode (W.Y (D.om S)) 1 v) + D.Tcur μ v := by
    have h2 := LiOp.T_mode_comm D.H (D.om S) 1 v
    rw [Int.cast_one, one_smul, sub_self, hS.om_zero hF] at h2
    have h3 : mode (W.Y (D.om S)) 1 (mode (W.Y (D.hcur μ)) (-1) v) =
        mode (W.Y (D.hcur μ)) (-1) (mode (W.Y (D.om S)) 1 v) + mode (W.Y (D.hcur μ)) (-1) v := by
      simp only [hcur_mode, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h4 := (hS.conf_Jhat t t).shift hS.om_even (-1) v
      rw [show (1 : ℂ) - ((-1 : ℤ) : ℂ) - 1 = 1 by push_cast; ring, one_smul] at h4
      rw [h4]
    rw [Tcur_apply, Tcur_apply, map_add, h3, h2]
    abel
  -- the weight
  have h5 : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) 0 (D.Tcur μ v) =
      D.Tcur μ (mode (W.Y (D.Jhat t t)) 0 v) := fun t => by
    have h2 := LiOp.T_mode_comm D.H (D.Jhat t t) 0 v
    rw [Int.cast_zero, zero_smul, sub_zero] at h2
    rw [Tcur_apply, Tcur_apply, map_add, h2]
    congr 1
    simp only [hcur_mode, map_sum, map_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [comm_diag, ite_eq_right (by norm_num), zero_smul, add_zero]
  simp only [flowDeg, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add,
    map_sum, map_smul, h1, h5]
  abel

end Data

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §2  Operators on the words -/

theorem up_up (A B : End ℂ M₀) (y : M) : I.up A (I.up B y) = I.up (A * B) y := by
  have h : ∀ z : E ⊗[ℂ] M₀, I.up A (TensorProduct.lift I.R z) =
      TensorProduct.lift I.R (A.lTensor E z) := by
    intro z
    induction z with
    | tmul f v =>
      rw [TensorProduct.lift.tmul, up_R, LinearMap.lTensor_tmul, TensorProduct.lift.tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  change I.up A (TensorProduct.lift I.R _) = _
  rw [h]
  change _ = TensorProduct.lift I.R ((A * B).lTensor E _)
  rw [LinearMap.lTensor_mul]
  rfl

theorem up_one {y : M} (hy : y ∈ I.space) : I.up 1 y = y :=
  I.space_ext (A := I.up 1) (B := LinearMap.id) (fun f v => by rw [up_R]; rfl) hy

theorem up_add (A B : End ℂ M₀) (y : M) : I.up (A + B) y = I.up A y + I.up B y := by
  simp only [up, LinearMap.lTensor_add, LinearMap.comp_apply, LinearMap.add_apply, map_add]

theorem up_smul (c : ℂ) (A : End ℂ M₀) (y : M) : I.up (c • A) y = c • I.up A y := by
  simp only [up, LinearMap.lTensor_smul, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]

theorem up_zero (y : M) : I.up 0 y = 0 := by
  simp only [up, LinearMap.lTensor_zero, LinearMap.comp_apply, LinearMap.zero_apply, map_zero]

theorem up_sum {ι : Type*} (s : Finset ι) (A : ι → End ℂ M₀) (y : M) :
    I.up (∑ i ∈ s, A i) y = ∑ i ∈ s, I.up (A i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, up_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, up_add, ih]

variable (μ : Fin N → ℤ)

/-- The creation modes of the current of a coweight commute with the maps `R f`. -/
theorem R_hcur (f : E) (m : ℕ) (v : M₀) : I.R f (mode (W₀.Y (D₀.hcur μ)) (-(m : ℤ) - 1) v) =
    mode (W.Y (D.hcur μ)) (-(m : ℤ) - 1) (I.R f v) := by
  simp only [hcur_mode, map_sum, map_smul, I.R_Jhat]

theorem R_cre (f : E) (l : ℕ) : ∀ v : M₀, I.R f (LiOp.cre W₀ (D₀.hcur μ) l v) =
    LiOp.cre W (D.hcur μ) l (I.R f v) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro v
  rcases l with _ | l
  · rw [LiOp.cre_zero, LiOp.cre_zero]; rfl
  have hne : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  refine smul_right_injective M hne ?_
  change ((l : ℂ) + 1) • _ = ((l : ℂ) + 1) • _
  rw [← map_smul, LiOp.cre_succ, LiOp.cre_succ, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [R_hcur, ih (l - m) (by omega)]

theorem up_cre (l : ℕ) {y : M} (hy : y ∈ I.space) :
    I.up (LiOp.cre W₀ (D₀.hcur μ) l) y = LiOp.cre W (D.hcur μ) l y :=
  I.space_ext (A := I.up (LiOp.cre W₀ (D₀.hcur μ) l)) (fun f v => by rw [up_R, R_cre]) hy

/-! ## §3  The parts of highest depth of the products -/

/-- The combination `∑_l C_l K₍ₗ₋ₘ₋₁₎f` of the modes of a state `K` on a bottom vector, with the
exponential of the creation modes of the current of a coweight. -/
def symC (K : M₀) (f : E) (R : ℕ) (m : ℤ) : M :=
  ∑ l ∈ range R, LiOp.cre W (D.hcur μ) l (mode (W.Y (I.ι K)) (l - m - 1) (I.bot f))

/-- **The products in terms of the words**: `∑_l C_l K₍ₗ₋ₘ₋₁₎f = ∑_i S^{(i)} A_{i−m}` with the
divided powers of the operator `S (R f v) = R f (Tv + h₍₋₁₎v)` and the combinations `A_j`
(`symA`). -/
theorem symC_eq (hF : D₀.Free) {K : M₀} {f : E} {B : ℕ}
    (hB : ∀ n : ℤ, (B : ℤ) ≤ n → mode (W.Y (I.ι K)) n (I.bot f) = 0) (m : ℤ) {R : ℕ}
    (hR : (B : ℤ) + m + 1 ≤ R) : I.symC μ K f R m =
      ∑ i ∈ range R, I.up (LiOp.divS D₀.H (D₀.hcur μ) i) (I.symA K f R (i - m)) := by
  obtain ⟨c, hc⟩ := hcur_isCurrent (D := D₀) μ
  have hsp : ∀ n, mode (W.Y (I.ι K)) n (I.bot f) ∈ I.space := fun n =>
    I.mode_mem_space hF K n (I.R_mem_space f _)
  have h1 := LiOp.sum_inversion (t := fun l => I.up (D₀.H.divT l))
    (s := fun k => I.up (LiOp.divS D₀.H (D₀.hcur μ) k))
    (c := fun l => I.up (LiOp.cre W₀ (D₀.hcur μ) l)) (p := I.up 1)
    (b := fun k => mode (W.Y (I.ι K)) (k - m - 1) (I.bot f)) (R := R)
    (fun l x => by
      simp only [up_up, ← up_smul, ← up_sum]
      have h2 : ∑ j ∈ range (l + 1), (-1 : ℂ) ^ j • (D₀.H.divT (l - j) * D₀.H.divT j) =
          if l = 0 then 1 else 0 := by
        refine LinearMap.ext fun v => ?_
        have h3 := LiOp.sum_divT_divT D₀.H l v
        rw [LinearMap.sum_apply]
        refine Eq.trans ?_ (h3.trans ?_)
        · rfl
        · split_ifs <;> rfl
      rw [h2]
      split_ifs
      · rfl
      · rw [up_zero])
    (fun k x => by
      simp only [up_up, ← up_sum]
      congr 2
      refine LinearMap.ext fun v => ?_
      rw [LiOp.divS_eq D₀.H hc, LinearMap.sum_apply]
      rfl)
    (fun k hk => hB _ (by omega)) (fun k => I.up_one (hsp _))
  rw [symC, Finset.sum_congr rfl fun l _ => (I.up_cre μ l (hsp _)).symm, ← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [symA]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show ((r + i : ℕ) : ℤ) - m - 1 = r + (i - m) - 1 by push_cast; ring]

/-! ## §4  The gradings of the modes -/

/-- The depth is a derivation of the products. -/
theorem _root_.VOA.DSSln.Data.Dρ_mode (D : Data W N ℓ) (a y : M) (n : ℤ) :
    D.Dρ (mode (W.Y a) n y) = mode (W.Y (D.Dρ a)) n y + mode (W.Y a) n (D.Dρ y) := by
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := (BRST.parGrading W).exists_parity_decomp a
  have e₀ := zero_mode_comm D.H D.hρ_even h₀ n y
  have e₁ := zero_mode_comm D.H D.hρ_even h₁ n y
  rw [koszul_zero_left, one_smul] at e₀ e₁
  simp only [Dρ, map_add, mode_add, LinearMap.add_apply, e₀, e₁]
  abel

/-- The mode of index one of an even state on a product. -/
theorem _root_.VOA.DSSln.mode_one_mode (H : TranslationCovariant W) {ω : M} (hω : ω ∈ W.parity 0)
    (u y : M) (n : ℤ) : mode (W.Y ω) 1 (mode (W.Y u) n y) = mode (W.Y u) n (mode (W.Y ω) 1 y) +
      mode (W.Y (mode (W.Y ω) 0 u)) (n + 1) y + mode (W.Y (mode (W.Y ω) 1 u)) n y := by
  have h1 : ∀ {q : ZMod 2} {u : M}, u ∈ W.parity q → mode (W.Y ω) 1 (mode (W.Y u) n y) =
      mode (W.Y u) n (mode (W.Y ω) 1 y) + mode (W.Y (mode (W.Y ω) 0 u)) (n + 1) y +
        mode (W.Y (mode (W.Y ω) 1 u)) n y := by
    intro q u hu
    obtain ⟨K, hK⟩ := W.regularity ω u
    have h := comm_apply H hω hu (K.toNat + 2) (fun j hj => hK j (by omega)) 1 n y
    have h2 : ∀ j : ℕ, gBinom 1 (j + 2) = 0 := fun j => by
      have h3 := FieldProductIterate.gBinom_natCast_eq_zero (show 1 < j + 2 by omega)
      exact_mod_cast h3
    rw [koszul_zero_left, one_smul, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero fun j _ => by rw [show j + 1 + 1 = j + 2 from rfl, h2, zero_smul],
      zero_add, gBinom_zero, one_smul, zero_add, show gBinom 1 1 = 1 by simp [gBinom], one_smul,
      Nat.cast_zero, Nat.cast_one, sub_zero, show (1 : ℤ) + n = n + 1 by ring,
      show n + 1 - 1 = n by ring] at h
    rw [h]
    abel
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := (BRST.parGrading W).exists_parity_decomp u
  simp only [map_add, mode_add, LinearMap.add_apply, h1 h₀, h1 h₁]
  abel

theorem ι_om (S₀ : M₀) : I.ι (D₀.om S₀) = D.om (I.ι S₀) := by
  have h2 : ∀ r s, I.ι (D₀.B r s (D₀.H.T (D₀.c r s))) = D.B r s (D.H.T (D.c r s)) := fun r s => by
    rw [B, I.ι_mode, I.ι_b, I.ι_T, I.ι_c]
  simp only [om, Gst, map_add, map_neg, map_sum, h2]

/-- **The energy plus the weight of a mode** of a state of the algebra. -/
theorem flowDeg_mode (hF : D₀.Free) {S₀ : M₀} (hS : D₀.Stress S₀) (σ : Fin N → ℕ) (K : M₀) (n : ℤ)
    (y : M) : D.flowDeg σ (I.ι S₀) (mode (W.Y (I.ι K)) n y) =
      mode (W.Y (I.ι (D₀.flowDeg σ S₀ K))) n y - ((n : ℂ) + 1) • mode (W.Y (I.ι K)) n y +
        mode (W.Y (I.ι K)) n (D.flowDeg σ (I.ι S₀) y) := by
  -- the energy
  have h1 : mode (W.Y (D.om (I.ι S₀))) 1 (mode (W.Y (I.ι K)) n y) =
      mode (W.Y (I.ι K)) n (mode (W.Y (D.om (I.ι S₀))) 1 y) - ((n : ℂ) + 1) •
        mode (W.Y (I.ι K)) n y + mode (W.Y (I.ι (mode (W₀.Y (D₀.om S₀)) 1 K))) n y := by
    rw [mode_one_mode D.H (I.stress hS).om_even, ← I.ι_om, ← I.ι_mode, ← I.ι_mode, hS.om_zero hF,
      I.ι_T, NPCalc.mode_Y_T, ← Int.cast_smul_eq_zsmul ℂ, show n + 1 - 1 = n by ring]
    push_cast
    module
  -- the weights
  have h2 : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (I.ι K)) n y) =
      mode (W.Y (I.ι K)) n (mode (W.Y (D.Jhat t t)) 0 y) +
        mode (W.Y (I.ι (mode (W₀.Y (D₀.Jhat t t)) 0 K))) n y := fun t => by
    obtain ⟨u₀, h₀, u₁, h₁, hu⟩ := (BRST.parGrading W).exists_parity_decomp (I.ι K)
    have e₀ := zero_mode_comm D.H (D.Jhat_even t t) h₀ n y
    have e₁ := zero_mode_comm D.H (D.Jhat_even t t) h₁ n y
    rw [koszul_zero_left, one_smul] at e₀ e₁
    rw [I.ι_mode, I.ι_Jhat, ← hu]
    simp only [map_add, mode_add, LinearMap.add_apply, e₀, e₁]
    abel
  simp only [flowDeg, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, h1, h2,
    map_add, map_sum, map_smul, mode_add, smul_add, Finset.sum_add_distrib]
  have h3 : mode (W.Y (∑ t : Fin N, (flowHt σ t.val : ℂ) •
      I.ι (mode (W₀.Y (D₀.Jhat t t)) 0 K))) n y = ∑ t : Fin N, (flowHt σ t.val : ℂ) •
        mode (W.Y (I.ι (mode (W₀.Y (D₀.Jhat t t)) 0 K))) n y := by
    rw [NPCalc.mode_Y_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_smul, mode_smul, LinearMap.smul_apply]
  simp only [map_sum, map_smul] at h3
  rw [h3]
  abel

/-! ## §5  Homogeneous vectors in the kernel of the part of the character -/

section Spanning

variable {J : Type*} {b : Module.Basis J ℂ E} {σ : Fin N → ℕ} {S₀ : M₀} {e₀ c₀ c₁ : ℂ} {δ ε : J → ℕ}

variable (σ S₀ e₀ c₀ c₁) in
/-- **The homogeneous vectors** of ghost number zero in the hatted span that are killed by the part
of the character: of the depth `c₀ + d` and the degree `e₀ + c₁ + e`. -/
def symKer (d e : ℂ) : Submodule ℂ M :=
  I.hatX ⊓ (LinearMap.ker D.Gh ⊓ (LinearMap.ker (D.Pt 1 σ) ⊓ (End.eigenspace (D.Dρ - c₀ • 1) d ⊓
    End.eigenspace (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) e)))

variable {I}

theorem mem_symKer {d e : ℂ} {x : M} : x ∈ I.symKer σ S₀ e₀ c₀ c₁ d e ↔ x ∈ I.hatX ∧ D.Gh x = 0 ∧
    D.Pt 1 σ x = 0 ∧ (D.Dρ - c₀ • 1) x = d • x ∧
      (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) x = e • x := by
  simp only [symKer, Submodule.mem_inf, LinearMap.mem_ker, End.mem_eigenspace_iff]

variable [Finite J] {μ}

omit μ in
/-- An operator that acts on the vectors `R (b_j) v` through an operator with a shift. -/
theorem up_shift (b : Module.Basis J ℂ E) {T : End ℂ M₀} (hT : ∀ v ∈ D₀.hatSpan, T v ∈ D₀.hatSpan)
    {X : End ℂ M} {X₀ : J → End ℂ M₀} (hX : ∀ j, ∀ v ∈ D₀.hatSpan, X (I.R (b j) v) =
      I.R (b j) (X₀ j v)) {s : ℂ} (hs : ∀ j v, X₀ j (T v) = T (X₀ j v) + s • T v) {x : M}
    (hx : x ∈ I.hatX) : X (I.up T x) = I.up T (X x) + s • I.up T x := by
  cases nonempty_fintype J
  obtain ⟨v, hv, rfl⟩ := I.exists_components b hx
  simp only [map_sum, up_R, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hX j _ (hT _ (hv j)), hX j _ (hv j), up_R, hs, map_add, map_smul]

variable (H : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε) (hF : D₀.Free) (hS : D₀.Stress S₀)
  (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r)

include H hF hS hσ

/-- **The operator** `T + h₍₋₁₎` on the words takes homogeneous vectors in the kernel to such
vectors. -/
theorem up_Tcur_mem {d e : ℂ} {x : M} (hx : x ∈ I.symKer σ S₀ e₀ c₀ c₁ d e) :
    I.up (D₀.Tcur μ) x ∈ I.symKer σ S₀ e₀ c₀ c₁ d (e + 1) := by
  cases nonempty_fintype J
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_symKer.mp hx
  have hT : ∀ v ∈ D₀.hatSpan, D₀.Tcur μ v ∈ D₀.hatSpan := fun v hv => Tcur_mem_hatSpan μ hF hv
  refine mem_symKer.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := I.exists_components b h1
    simp only [map_sum, up_R]
    exact Submodule.sum_mem _ fun j _ => I.R_mem_hatX _ (hT _ (hv j))
  · rw [up_shift b hT (X₀ := fun _ => D₀.Gh) (s := 0) (fun j v _ => I.Gh_R _ v) (fun j v => by
      rw [Gh_Tcur, zero_smul, add_zero]) h1, h2, map_zero, zero_smul, add_zero]
  · rw [up_shift b hT (X₀ := fun _ => D₀.Pt 1 σ) (s := 0) (fun j v _ => I.Pt_R σ _ v) (fun j v => by
      rw [Pt_Tcur μ hσ, zero_smul, add_zero]) h1, h3, map_zero, zero_smul, add_zero]
  · rw [up_shift b hT (X₀ := fun j => D₀.Dρ + (δ j : ℂ) • 1) (s := 0) (fun j v hv => H.Dρ_R j hv)
      (fun j v => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
          Dρ_Tcur, map_add,
          map_smul, zero_smul, add_zero]) h1, h4, map_smul, zero_smul, add_zero]
  · rw [up_shift b hT (X₀ := fun j => D₀.flowDeg σ S₀ + (ε j : ℂ) • 1) (s := 1)
      (fun j v hv => H.flowDeg_R hF hS j hv) (fun j v => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
          hS.flowDeg_Tcur μ hF, map_add, map_smul, one_smul]
        abel) h1, h5, map_smul, one_smul, add_smul, one_smul]

/-- The same for the divided powers. -/
theorem up_divS_mem {d e : ℂ} {x : M} (hx : x ∈ I.symKer σ S₀ e₀ c₀ c₁ d e) (i : ℕ) :
    I.up (LiOp.divS D₀.H (D₀.hcur μ) i) x ∈ I.symKer σ S₀ e₀ c₀ c₁ d (e + i) := by
  have h1 : I.up ((D₀.Tcur μ) ^ i) x ∈ I.symKer σ S₀ e₀ c₀ c₁ d (e + i) := by
    induction i with
    | zero =>
      rw [pow_zero, I.up_one (I.hatX_le_space (mem_symKer.mp hx).1), Nat.cast_zero, add_zero]
      exact hx
    | succ i ih =>
      rw [pow_succ', ← I.up_up, Nat.cast_succ, ← add_assoc]
      exact up_Tcur_mem H hF hS hσ ih
  have h2 : LiOp.divS D₀.H (D₀.hcur μ) i = ((i.factorial : ℂ)⁻¹) • (D₀.Tcur μ) ^ i := rfl
  rw [h2, up_smul]
  exact Submodule.smul_mem _ _ h1

omit [Finite J] H hσ in
/-- The current of a coweight has the degree one. -/
theorem flowDeg_hcur (m : ℕ) (x : M) :
    D.flowDeg σ (I.ι S₀) (mode (W.Y (D.hcur μ)) (-(m : ℤ) - 1) x) =
      mode (W.Y (D.hcur μ)) (-(m : ℤ) - 1) (D.flowDeg σ (I.ι S₀) x) +
        ((m : ℂ) + 1) • mode (W.Y (D.hcur μ)) (-(m : ℤ) - 1) x := by
  have h1 : D₀.flowDeg σ S₀ (D₀.hcur μ) = D₀.hcur μ := by
    simp only [hcur, map_sum, map_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [flowDeg, LinearMap.add_apply, LinearMap.sum_apply, (hS.conf_Jhat t t).2, one_smul,
      Finset.sum_eq_zero fun s _ => ?_, add_zero]
    have h2 := Jhat_mode_diag (D := D₀) s t 0
    rw [ite_eq_right (by norm_num), Nat.cast_zero] at h2
    rw [LinearMap.smul_apply, h2, smul_zero]
  rw [← I.ι_hcur, I.flowDeg_mode hF hS, h1]
  push_cast
  module

omit [Finite J] hσ in
/-- **The parts of highest depth of the products are homogeneous.** -/
theorem symC_spec {K : M₀} (hK : K ∈ D₀.hatSpan) (hKG : D₀.Gh K = 0) {dK eK : ℂ}
    (hKd : D₀.Dρ K = dK • K) (hKe : D₀.flowDeg σ S₀ K = eK • K) (j : J) (R : ℕ) (m : ℤ) :
    I.symC μ K (b j) R m ∈ I.hatX ∧ D.Gh (I.symC μ K (b j) R m) = 0 ∧
      (D.Dρ - c₀ • 1) (I.symC μ K (b j) R m) = (dK + δ j) • I.symC μ K (b j) R m ∧
      (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) (I.symC μ K (b j) R m) =
        (eK + ε j + m) • I.symC μ K (b j) R m := by
  -- the bottom vector
  have hvac : W₀.vacuum ∈ D₀.hatSpan := D₀.vacuum_mem_hatSpan
  have hb1 : D.Gh (I.bot (b j)) = 0 := by rw [bot, I.Gh_R, D₀.Gh_vacuum, map_zero]
  have hb2 : (D.Dρ - c₀ • 1) (I.bot (b j)) = (δ j : ℂ) • I.bot (b j) := by
    have h1 := H.Dρ_R j hvac
    have h2 : D₀.Dρ W₀.vacuum = 0 := (W₀.creation _).2 0 le_rfl
    rw [LinearMap.add_apply, h2, zero_add, LinearMap.smul_apply, Module.End.one_apply,
      map_smul] at h1
    exact h1
  have hb3 : (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) (I.bot (b j)) = (ε j : ℂ) • I.bot (b j) := by
    have h1 := H.flowDeg_R hF hS j hvac
    rw [LinearMap.add_apply, D₀.flowDeg_vacuum, zero_add, LinearMap.smul_apply,
      Module.End.one_apply,
      map_smul] at h1
    exact h1
  have hcomm : ∀ {A : End ℂ M}, (∀ (t : Fin N) (n : ℤ) (x : M), A (mode (W.Y (D.Jhat t t)) n x) =
      mode (W.Y (D.Jhat t t)) n (A x)) → ∀ (l : ℕ) (x : M),
        A (LiOp.cre W (D.hcur μ) l x) = LiOp.cre W (D.hcur μ) l (A x) := fun hA l x =>
    LiOp.cre_comm (fun m x => by simp only [hcur_mode, map_sum, map_smul, hA]) l x
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun l _ => I.cre_mem_hatX μ hF l
      (I.mode_mem_hatX hF hK _ (I.bot_mem_hatX _))
  · rw [symC, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hcomm (fun t n x => by
      have h := D.shift_Gh_Jhat t t n x
      rwa [zero_smul, add_zero] at h), D.Gh_mode, ← I.ι_Gh, hKG, hb1, map_zero, map_zero, mode_zero,
      LinearMap.zero_apply, map_zero, add_zero, map_zero]
  · rw [symC, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : D.Dρ (I.bot (b j)) = (c₀ + δ j) • I.bot (b j) := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_iff_eq_add] at hb2
      rw [hb2]
      module
    rw [LinearMap.sub_apply, hcomm (fun t n x => D.Dρ_comm_diag t n x), D.Dρ_mode,
      ← I.ι_Dρ, hKd, h1]
    simp only [map_smul, mode_smul, LinearMap.smul_apply, Module.End.one_apply, map_add]
    module
  · rw [symC, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : D.flowDeg σ (I.ι S₀) (I.bot (b j)) = (e₀ + c₁ + ε j) • I.bot (b j) := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_iff_eq_add] at hb3
      rw [hb3]
      module
    rw [LinearMap.sub_apply, LiOp.cre_shift (fun m x => flowDeg_hcur hF hS m x),
      I.flowDeg_mode hF hS,
      hKe, h1]
    simp only [map_smul, mode_smul, LinearMap.smul_apply, Module.End.one_apply, map_add, map_sub]
    push_cast
    module

omit [Finite J] hσ in
theorem symC_mem {K : M₀} (hK : K ∈ D₀.hatSpan) (hKG : D₀.Gh K = 0) {dK eK : ℂ}
    (hKd : D₀.Dρ K = dK • K) (hKe : D₀.flowDeg σ S₀ K = eK • K) (j : J) {R : ℕ} {m : ℤ}
    (hP : D.Pt 1 σ (I.symC μ K (b j) R m) = 0) :
    I.symC μ K (b j) R m ∈ I.symKer σ S₀ e₀ c₀ c₁ (dK + δ j) (eK + ε j + m) := by
  obtain ⟨h1, h2, h3, h4⟩ := symC_spec (μ := μ) H hF hS hK hKG hKd hKe j R m
  exact mem_symKer.mpr ⟨h1, h2, hP, h3, h4⟩

omit [Finite J] H hF hS hσ in
theorem symA_mem_space (hF : D₀.Free) (K : M₀) (f : E) (R : ℕ) (j : ℤ) : I.symA K f R j ∈ I.space :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (I.up_mem_space _
    (I.mode_mem_space hF K _ (I.R_mem_space f _)))

/-- **The combinations** `A_j` lie in the kernel of the part of the character, if the parts of
highest depth of the products do. -/
theorem symA_mem {K : M₀} {f : E} {B : ℕ}
    (hB : ∀ n : ℤ, (B : ℤ) ≤ n → mode (W.Y (I.ι K)) n (I.bot f) = 0) {d e : ℂ}
    (hC : ∀ (m : ℤ) (R : ℕ), (B : ℤ) + m + 1 ≤ R →
      I.symC μ K f R m ∈ I.symKer σ S₀ e₀ c₀ c₁ d (e + m)) {R : ℕ} (k : ℕ) :
    ∀ j : ℤ, (B : ℤ) + 1 - j ≤ k → (B : ℤ) + 1 - j ≤ R →
      I.symA K f R j ∈ I.symKer σ S₀ e₀ c₀ c₁ d (e - j) := by
  have hzero : ∀ j : ℤ, (B : ℤ) + 1 ≤ j → I.symA K f R j = 0 := fun j hj =>
    Finset.sum_eq_zero fun r _ => by rw [hB _ (by omega), map_zero, smul_zero]
  induction k with
  | zero =>
    intro j hj _
    rw [hzero j (by push_cast at hj; omega)]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro j hj hR
    by_cases hj0 : (B : ℤ) + 1 ≤ j
    · rw [hzero j hj0]
      exact Submodule.zero_mem _
    obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    have h1 := I.symC_eq μ hF hB (-j) (R := R + 1) (by omega)
    rw [Finset.sum_range_succ', LiOp.divS_zero, I.up_one (symA_mem_space hF K f _ _)] at h1
    have h2 := hC (-j) (R + 1) (by omega)
    have h3 : I.symA K f (R + 1) j = I.symC μ K f (R + 1) (-j) - ∑ i ∈ range R,
        I.up (LiOp.divS D₀.H (D₀.hcur μ) (i + 1)) (I.symA K f (R + 1)
          (((i + 1 : ℕ) : ℤ) - -j)) := by
      rw [h1, add_sub_cancel_left, show ((0 : ℕ) : ℤ) - -j = j by push_cast; ring]
    rw [h3]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun i _ => ?_)
    · rwa [show e + ((-j : ℤ) : ℂ) = e - j by push_cast; ring] at h2
    · have h4 := up_divS_mem H hF hS hσ (ih (((i + 1 : ℕ) : ℤ) - -j) (by push_cast at hj ⊢; omega)
        (by push_cast at hR ⊢; omega)) (i + 1)
      rwa [show e - (((((i + 1 : ℕ) : ℤ) - -j : ℤ)) : ℂ) + ((i + 1 : ℕ) : ℂ) = e - j by
        push_cast; ring] at h4

end Spanning

/-- A vector in the span of independent eigenvectors that is an eigenvector lies in the span of
those with its eigenvalue. -/
theorem _root_.VOA.DSSln.mem_span_eigen {Y : Type*} {k : Y → M} (hk : LinearIndependent ℂ k)
    {A : End ℂ M} {c : Y → ℂ} (hA : ∀ p, A (k p) = c p • k p) {x : M}
    (hx : x ∈ Submodule.span ℂ (Set.range k)) {d : ℂ} (h : A x = d • x) :
    x ∈ Submodule.span ℂ (k '' {p | c p = d}) := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have h1 : ∑ p ∈ a.support, (a p * (c p - d)) • k p = 0 := by
    have h2 := sub_eq_zero.mpr h
    rw [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, hA]
    module
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, ?_, rfl⟩)
  have h3 := linearIndependent_iff'.mp hk a.support _ h1 p hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (Finsupp.mem_support_iff.mp hp))

/-- The parts of highest depth of the products do not depend on the length of the sum. -/
theorem symC_stable {K : M₀} {f : E} {B : ℕ}
    (hB : ∀ n : ℤ, (B : ℤ) ≤ n → mode (W.Y (I.ι K)) n (I.bot f) = 0) {m : ℤ} {R R' : ℕ}
    (hR : (B : ℤ) + m + 1 ≤ R) (hR' : R ≤ R') : I.symC μ K f R' m = I.symC μ K f R m := by
  symm
  refine Finset.sum_subset (Finset.range_mono hR') fun l _ hl => ?_
  have hl' := Finset.mem_range.not.mp hl
  rw [hB _ (by omega), map_zero]

section Main

variable {I} {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {σ : Fin N → ℕ} {S₀ : M₀}
  {e₀ c₀ c₁ : ℂ} {δ ε : J → ℕ} {μ : Fin N → ℤ} (H : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε)
  (hF : D₀.Free) (hS : D₀.Stress S₀)
  (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r)
  {u : (KerSlot σ →₀ ℕ) → M₀} (hu : LinearIndependent ℂ u)
  (hu' : ∀ ζ, u ζ ∈ D₀.hatSpan ∧ D₀.Pt 1 σ (u ζ) = 0 ∧ D₀.Gh (u ζ) = 0 ∧
    D₀.Dρ (u ζ) = (kerDeg σ 1 ζ : ℂ) • u ζ ∧ D₀.flowDeg σ S₀ (u ζ) = (kerDeg σ 2 ζ : ℂ) • u ζ)
  (hspan : ∀ z ∈ D₀.hatSpan, D₀.Pt 1 σ z = 0 → D₀.Gh z = 0 → z ∈ Submodule.span ℂ (Set.range u))
  {𝒴 : Submodule ℂ M} (h𝒴 : 𝒴 ≤ I.hatClosedX σ)
  (hY : ∀ (j : J) (ζ : KerSlot σ →₀ ℕ) (m : ℕ), ∃ R₀ : ℕ, ∀ R ≥ R₀, I.symC μ (u ζ) (b j) R m ∈
    𝒴 ⊔ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) (δ j + kerDeg σ 1 ζ))
  (hP : ∀ (j : J) (ζ : KerSlot σ →₀ ℕ) (m : ℤ), ∃ R₀ : ℕ, ∀ R ≥ R₀,
    D.Pt 1 σ (I.symC μ (u ζ) (b j) R m) = 0)

include H hF hS hu hu' hspan

/-- **The homogeneous vectors in the kernel** are combinations of the vectors `R (b_j) u_ζ` with the
same depth and degree. -/
theorem symKer_le_span {d e : ℂ} : I.symKer σ S₀ e₀ c₀ c₁ d e ≤
    Submodule.span ℂ ((fun p : J × (KerSlot σ →₀ ℕ) => I.R (b p.1) (u p.2)) ''
      {p | ((δ p.1 + kerDeg σ 1 p.2 : ℕ) : ℂ) = d ∧ ((ε p.1 + kerDeg σ 2 p.2 : ℕ) : ℂ) = e}) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_symKer.mp hx
  let k : J × (KerSlot σ →₀ ℕ) → M := fun p => I.R (b p.1) (u p.2)
  have hk : LinearIndependent ℂ k := I.R_li b hu
  have hkA : ∀ p, (D.Dρ - c₀ • 1) (k p) = ((δ p.1 + kerDeg σ 1 p.2 : ℕ) : ℂ) • k p := fun p => by
    refine (H.Dρ_R p.1 (hu' p.2).1).trans ?_
    rw [LinearMap.add_apply, (hu' p.2).2.2.2.1, LinearMap.smul_apply, Module.End.one_apply,
      ← add_smul, map_smul]
    push_cast
    rw [add_comm]
  have hkZ : ∀ p, (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) (k p) =
      ((ε p.1 + kerDeg σ 2 p.2 : ℕ) : ℂ) • k p := fun p => by
    refine (H.flowDeg_R hF hS p.1 (hu' p.2).1).trans ?_
    rw [LinearMap.add_apply, (hu' p.2).2.2.2.2, LinearMap.smul_apply, Module.End.one_apply,
      ← add_smul, map_smul]
    push_cast
    rw [add_comm]
  have h6 := mem_span_eigen hk hkA (WeightBasis.mem_span_kernel (b := b) hspan h1 h3 h2) h4
  -- the second grading, on the family of the given depth
  let Z := {p : J × (KerSlot σ →₀ ℕ) // ((δ p.1 + kerDeg σ 1 p.2 : ℕ) : ℂ) = d}
  have h7 : x ∈ Submodule.span ℂ (Set.range fun p : Z => k p.1) := by
    refine Submodule.span_mono ?_ h6
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  have h8 := mem_span_eigen (hk.comp _ Subtype.val_injective) (fun p : Z => hkZ p.1) h7 h5
  refine Submodule.span_mono ?_ h8
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.1, ⟨p.2, hp⟩, rfl⟩

include hσ hY hP

/-- The images of the homogeneous vectors in the kernel under the divided powers of `T + h₍₋₁₎` are,
up to vectors of lower depth, in the given space of closed vectors. -/
theorem up_divS_mem_sup (d : ℕ) (e : ℕ) : ∀ x ∈ I.symKer σ S₀ e₀ c₀ c₁ d e, ∀ i : ℕ,
    I.up (LiOp.divS D₀.H (D₀.hcur μ) i) x ∈
      𝒴 ⊔ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) d := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro x hx i
  set 𝒵 := 𝒴 ⊔ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) d with h𝒵
  refine (Submodule.span_le (p := 𝒵.comap (I.up (LiOp.divS D₀.H (D₀.hcur μ) i)))).mpr ?_
    (symKer_le_span H hF hS hu hu' hspan hx)
  rintro _ ⟨⟨j, ζ⟩, ⟨hd, he⟩, rfl⟩
  have hd' : δ j + kerDeg σ 1 ζ = d := by exact_mod_cast hd
  have he' : ε j + kerDeg σ 2 ζ = e := by exact_mod_cast he
  change I.up (LiOp.divS D₀.H (D₀.hcur μ) i) (I.R (b j) (u ζ)) ∈ 𝒵
  obtain ⟨B, hB, hA⟩ := I.symProp_of_mem hF (hu' ζ).1 (b j)
  obtain ⟨R₀, hR₀⟩ := hY j ζ i
  -- the parts of highest depth lie in the kernel
  have hC : ∀ (m : ℤ) (R : ℕ), (B : ℤ) + m + 1 ≤ R →
      I.symC μ (u ζ) (b j) R m ∈ I.symKer σ S₀ e₀ c₀ c₁ (d : ℂ) ((e : ℂ) + m) := by
    intro m R hR
    obtain ⟨R₁, hR₁⟩ := hP j ζ m
    have h1 := hR₁ (max R R₁) (le_max_right _ _)
    rw [I.symC_stable μ hB hR (le_max_left _ _)] at h1
    have h2 := symC_mem H hF hS (hu' ζ).1 (hu' ζ).2.2.1 (hu' ζ).2.2.2.1 (hu' ζ).2.2.2.2 j h1
    rwa [← hd', ← he', Nat.cast_add, Nat.cast_add, add_comm (δ j : ℂ), add_comm (ε j : ℂ)]
  set R := max R₀ (B + i + 1) with hR
  have h1 := I.symC_eq μ hF hB (i : ℤ) (R := R) (by
    have := le_max_right R₀ (B + i + 1)
    omega)
  have hiR : i ∈ range R := Finset.mem_range.mpr (by
    have := le_max_right R₀ (B + i + 1)
    omega)
  rw [← Finset.add_sum_erase _ _ hiR, sub_self, hA 0 le_rfl R (by
    have := le_max_right R₀ (B + i + 1)
    omega), ite_eq_left rfl] at h1
  rw [eq_sub_of_add_eq h1.symm]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun i' hi' => ?_)
  · rw [h𝒵, ← hd']
    exact hR₀ R (le_max_left _ _)
  · obtain ⟨hne, hi'R⟩ := Finset.mem_erase.mp hi'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hA _ (by omega) R (by
        have := le_max_right R₀ (B + i + 1)
        omega), ite_eq_right (by omega), map_zero]
      exact Submodule.zero_mem _
    · have h2 := symA_mem H hF hS hσ hB hC (R := R) (B + 1) ((i' : ℤ) - i) (by push_cast; omega) (by
        have := le_max_right R₀ (B + i + 1)
        omega)
      by_cases hlow : i' - i ≤ e
      · refine ih (e - (i' - i)) (by omega) _ ?_ i'
        rwa [show ((e - (i' - i) : ℕ) : ℂ) = (e : ℂ) - ((((i' : ℤ) - i : ℤ)) : ℂ) by
          push_cast [Nat.cast_sub hlow, Nat.cast_sub hgt.le]
          ring]
      · -- the degree is negative
        have h3 := mem_symKer.mp h2
        have h4 := eq_zero_of_not_nat (H.flow_hatX hF hS).2 h3.1 h3.2.2.2.2 fun k hk => by
          have h5 : (e : ℂ) + i = ((k + i' : ℕ) : ℂ) := by
            push_cast at hk ⊢
            linear_combination hk
          have h6 : e + i = k + i' := by exact_mod_cast h5
          omega
        rw [h4, map_zero]
        exact Submodule.zero_mem _

include h𝒴

/-- **The closed vectors are spanned by products.**  Let a space of closed vectors of ghost number
zero contain, up to vectors of lower depth, the combinations `∑_l C_l K₍ₗ₋ₘ₋₁₎f`, `m ≥ 0`, for a
homogeneous basis `K` of the kernel of the part of the character and the vectors `f` of a basis of
the bottom.  Then it contains all closed vectors of ghost number zero of the hatted span. -/
theorem hatClosedX_le_products : I.hatClosedX σ ≤ 𝒴 := by
  have key : ∀ (B : ℕ), ∀ z ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) B,
      D.Qt 1 σ z = 0 → z ∈ 𝒴 := by
    intro B
    induction B with
    | zero =>
      intro z hz _
      rw [below_zero, Submodule.mem_bot] at hz
      rw [hz]
      exact Submodule.zero_mem _
    | succ B ih =>
      intro z hz hQ
      rw [below_succ] at hz
      obtain ⟨z', hz', v, hv, rfl⟩ := Submodule.mem_sup.mp hz
      have hvA := End.mem_eigenspace_iff.mp hv.2
      have hvG : D.Gh v = 0 := by rw [End.mem_eigenspace_iff.mp hv.1.2, zero_smul]
      have hvP : D.Pt 1 σ v = 0 := top_killed (Q₀ := D.Q 0) WeightBasis.comm_Q_zero
        WeightBasis.comm_Pt (below_le_top B hz') hvA hQ
      -- the part of highest depth
      have hvs : v ∈ 𝒴 ⊔ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) B := by
        have h1 := mem_span_eigen (I.R_li b hu) (A := D.Dρ - c₀ • 1)
          (c := fun p : J × (KerSlot σ →₀ ℕ) => ((δ p.1 + kerDeg σ 1 p.2 : ℕ) : ℂ)) (fun p => by
            refine (H.Dρ_R p.1 (hu' p.2).1).trans ?_
            rw [LinearMap.add_apply, (hu' p.2).2.2.2.1, LinearMap.smul_apply, Module.End.one_apply,
              ← add_smul, map_smul]
            push_cast
            rw [add_comm]) (WeightBasis.mem_span_kernel (b := b) hspan hv.1.1 hvP hvG) hvA
        refine Submodule.span_le.mpr ?_ h1
        rintro _ ⟨⟨j, ζ⟩, hd, rfl⟩
        have hd' : δ j + kerDeg σ 1 ζ = B := by exact_mod_cast hd
        have hmem : I.R (b j) (u ζ) ∈ I.symKer σ S₀ e₀ c₀ c₁ ((B : ℕ) : ℂ)
            ((ε j + kerDeg σ 2 ζ : ℕ) : ℂ) := by
          refine mem_symKer.mpr ⟨I.R_mem_hatX _ (hu' ζ).1, ?_, ?_, ?_, ?_⟩
          · rw [I.Gh_R, (hu' ζ).2.2.1, map_zero]
          · rw [I.Pt_R, (hu' ζ).2.1, map_zero]
          · rw [H.Dρ_R j (hu' ζ).1, LinearMap.add_apply, (hu' ζ).2.2.2.1, LinearMap.smul_apply,
              Module.End.one_apply, ← add_smul, map_smul, ← hd']
            push_cast
            rw [add_comm]
          · rw [H.flowDeg_R hF hS j (hu' ζ).1, LinearMap.add_apply, (hu' ζ).2.2.2.2,
              LinearMap.smul_apply, Module.End.one_apply, ← add_smul, map_smul]
            push_cast
            rw [add_comm]
        have h2 := up_divS_mem_sup H hF hS hσ hu hu' hspan hY hP B _ _ hmem 0
        rwa [LiOp.divS_zero, I.up_one (I.R_mem_space _ _)] at h2
      obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hvs
      have h1 : z' + w ∈ 𝒴 := by
        refine ih _ (Submodule.add_mem _ hz' hw) ?_
        have h2 : D.Qt 1 σ y = 0 := (h𝒴 hy).2.1
        have h3 : z' + (y + w) = y + (z' + w) := by abel
        rw [h3, map_add, h2, zero_add] at hQ
        exact hQ
      rw [show z' + (y + w) = y + (z' + w) by abel]
      exact Submodule.add_mem _ hy h1
  intro z hz
  have hz0 : z ∈ I.hatX ⊓ End.eigenspace D.Gh 0 := ⟨hz.1, End.mem_eigenspace_iff.mpr (by
    rw [zero_smul]
    exact hz.2.2)⟩
  obtain ⟨B, hB⟩ := exists_mem_below (fun x hx => H.depth_mem_hatX_Gh hF hx) hz0
    ((H.depth_hatX hF).2 hz.1)
  exact key B z hB hz.2.1

end Main

end Data.Induced

end

end VOA.DSSln
