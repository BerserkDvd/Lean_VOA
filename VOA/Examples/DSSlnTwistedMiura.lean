/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnMiuraHom
import VOA.Examples.DSSlnTwistedAction
import VOA.Examples.WNDegenerate

/-!
# The Miura map on the Drinfeld–Sokolov reduction with a shifted character

Let the complex of `𝔰𝔩_N` be freely generated, let `ν : Fin N → ℤ`, and consider the current
`∑_t ν_{N−1−t} Ĵ_tt` with its twisted modes (`Examples.DSSlnTwistedAction`).

* **The Miura map intertwines Li's operators** of the current with those of the state of the
  momentum `(ℓ + N)ν` (`miura_liE`): the image of the current is this state up to a multiple of the
  sum of the bosons, which acts by zero on the Miura images.  And it kills the states of nonzero
  charge (`miura_eq_zero_of_charge`).  It follows that it takes the twisted modes to the modes on
  the Fock module of momentum `(ℓ + N)ν` (`Examples.DSSlnInducedMiura`).
* **The Miura image of a closed vector lies in the degenerate module `T_ν`**
  (`miura_mem_degenerate`).  The operators `Λ` of `Examples.DSSlnScreening` kill the image of `Q₀`
  and take `c^{i,i+1}₍ₘ₎v` to the mode `V₍ₘ₎` of the vertex operator on the image of `v`, so they
  turn `Q v = 0` into the equations of the screening operators with the shifted modes.
* **At an irrational level the Miura map is injective on the closed vectors of ghost number zero**
  (`Stress.eq_zero_of_miura`).  The part of the character raises the depth by one, so the component
  of lowest depth is closed for the zero character; by `Stress.depth_zero_of_closed` it has depth
  zero, and there the map is injective by induction on the weight.

## Main declarations

* `DSSln.Data.miura_centred`, `miura_hcur`, `miura_liE`.
* `DSSln.Data.hat_charge_induction`, `miura_eq_zero_of_charge`.
* `DSSln.Data.lam_Pt`, **`miura_mem_degenerate`**.
* `DSSln.exists_sum_range`, `DSSln.Data.Stress.eq_zero_of_miura_depth_zero`,
  **`Stress.eq_zero_of_miura`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial Miura
open Module (End)
open Finset (range)

noncomputable section

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  {D : Data W N ℓ} {S : M}

/-! ## §1  The images of the hatted monomials -/

/-- **The Miura images do not contain the sum of the bosons.** -/
theorem miura_centred (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) (m : ℕ) :
    sumDerivN N m (D.miura hF v) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    change sumDerivN N m (D.miura hF (D.hatState j.1 j.2)) = 0
    rw [D.miura_hatState, muState]
    split_ifs
    · have h1 : ∀ s : Finset (Slot N), sumDerivN N m
          (∏ l ∈ s, bpoly (thetaHd ((ofLex l).1.i.val + 1)) (ofLex l).2 ^ (j.1 l).1) = 0 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => rw [Finset.prod_empty, Derivation.map_one_eq_zero]
        | cons l s hl ih =>
          have h2 : sumDerivN N m (bpoly (thetaHd ((ofLex l).1.i.val + 1)) (ofLex l).2) = 0 := by
            rw [bpoly, map_sum]
            simp only [Derivation.map_smul, sumDerivN_X]
            rw [← Finset.sum_smul]
            have h3 : ∑ a, thetaHd (N := N) ((ofLex l).1.i.val + 1) a = 0 := by
              simp only [thetaHd]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun t _ => ?_
              split_ifs
              · exact sum_theta_snd t
              · exact Finset.sum_const_zero
            rw [h3, zero_smul]
          rw [Finset.prod_cons, Derivation.leibniz, ih, smul_zero, zero_add,
            Derivation.leibniz_pow, h2,
            smul_zero, smul_zero, smul_zero]
      exact h1 _
    · rw [map_zero]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, Derivation.map_smul, hx, smul_zero]

variable (hα : ℓ + N - 1 + 1 ≠ 0) (ν : Fin N → ℤ)

/-- **The current of a coweight acts on the Miura images like the state of the momentum.** -/
theorem miura_hcur (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) (m : ℕ) :
    D.miura hF (mode (W.Y (D.hcur fun t => ν (Fin.rev t))) ((m : ℤ) + 1) v) =
      mode ((FV (ℓ + N - 1) hα N).Y (momState (ℓ + N - 1) (momentum (ℓ + N - 1) ν))) ((m : ℤ) + 1)
        (D.miura hF v) := by
  have hκ : ℓ + N - 1 + 1 = ℓ + N := by ring
  have h1 : mode ((FV (ℓ + N - 1) hα N).Y (momState (ℓ + N - 1) (momentum (ℓ + N - 1) ν)))
      ((m : ℤ) + 1) = oscBgN N (ℓ + N) (fun a => (ν a : ℂ)) ((m : ℤ) + 1) := by
    refine (mode_momState (ℓ + N - 1) hα _ _).trans ?_
    rw [hκ]
    congr 1
    funext a
    have hκ0 : ℓ + N ≠ 0 := by rwa [hκ] at hα
    rw [momentum, hκ, ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
  rw [h1, hcur_mode, map_sum]
  simp only [map_smul, D.miura_Jhat_diag hF _ _ hv, oscθ, oscBgN, LinearMap.sum_apply,
    LinearMap.smul_apply]
  set y := D.miura hF v with hy
  have h2 : ∀ t : Fin N, ((ν (Fin.rev t) : ℤ) : ℂ) • ∑ a,
    theta t a • oscN N (ℓ + N) a ((m : ℤ) + 1) y =
      ((ν (Fin.rev t) : ℤ) : ℂ) • oscN N (ℓ + N) (Fin.rev t) ((m : ℤ) + 1) y := by
    intro t
    congr 1
    simp only [theta, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.smul_sum, sum_oscN_eq_zero _ (fun m => miura_centred hF hv m), smul_zero, sub_zero]
  rw [Finset.sum_congr rfl fun t _ => h2 t]
  exact Equiv.sum_comp Fin.revPerm (fun a => (ν a : ℂ) • oscN N (ℓ + N) a ((m : ℤ) + 1) y)

/-- **The Miura map intertwines Li's operators.** -/
theorem miura_liE (hF : D.Free) (k : ℕ) : ∀ {v : M}, v ∈ D.hatSpan →
    D.miura hF (D.liE (fun t => ν (Fin.rev t)) k v) =
      LiOp.E (FV (ℓ + N - 1) hα N) (momState (ℓ + N - 1) (momentum (ℓ + N - 1) ν)) k
        (D.miura hF v) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    cases k with
    | zero => rw [liE, LiOp.E_zero, LiOp.E_zero, Module.End.one_apply, Module.End.one_apply]
    | succ k =>
      have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      have h1 := congrArg (D.miura hF) (LiOp.E_succ W (D.hcur fun t => ν (Fin.rev t)) k v)
      have h2 := LiOp.E_succ (FV (ℓ + N - 1) hα N)
        (momState (ℓ + N - 1) (momentum (ℓ + N - 1) ν)) k (D.miura hF v)
      rw [map_smul, map_sum] at h1
      refine (smul_right_injective _ hk).eq_iff.mp ?_
      refine h1.trans (Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h2.symm)
      rw [map_smul, ← miura_hcur hα ν hF hv m]
      congr 1
      refine ih (k - m) (by omega) ?_
      rw [hcur_mode]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
        (D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) hv _)

/-! ## §2  The Miura map and the charges -/

/-- An additive property of the states of the span of the hatted monomials may be checked on the
states with a charge. -/
theorem hat_charge_induction (hF : D.Free) (μ : Fin N → ℤ) {P : M → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hP : ∀ (q : ℤ) (a : M), a ∈ D.hatSpan →
      a ∈ End.eigenspace (mode (W.Y (D.hcur μ)) 0) (q : ℂ) → P a) {a : M} (ha : a ∈ D.hatSpan) :
    P a := by
  have h := hatSpan_le_wtSpace hF ha
  clear ha
  induction h using Submodule.iSup_induction' with
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | mem lam x hx =>
    refine hP (∑ t, μ t * lam t) x hx.1 (End.mem_eigenspace_iff.mpr ?_)
    rw [hcur_mode, Int.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun t _ => by rw [hx.2 t, smul_smul, Int.cast_mul]

/-- The Miura map kills the states of nonzero charge. -/
theorem miura_eq_zero_of_charge (hF : D.Free) (μ : Fin N → ℤ) {q : ℤ} (hq : q ≠ 0) {a : M}
    (ha : a ∈ D.hatSpan) (h : a ∈ End.eigenspace (mode (W.Y (D.hcur μ)) 0) (q : ℂ)) :
    D.miura hF a = 0 := by
  have h1 := congrArg (D.miura hF) (End.mem_eigenspace_iff.mp h)
  rw [hcur_mode, map_sum, map_smul, Finset.sum_eq_zero fun t _ => ?_] at h1
  · exact (smul_eq_zero.mp h1.symm).resolve_left (Int.cast_ne_zero.mpr hq)
  · rw [map_smul, D.miura_Jhat_diag hF _ _ ha, oscθ, LinearMap.sum_apply,
      Finset.sum_eq_zero fun a _ => by rw [LinearMap.smul_apply, oscN_zero, LinearMap.zero_apply,
        smul_zero], smul_zero]

/-! ## §3  The images of the closed vectors -/

theorem scrCharge_rev (a b : Fin N) : scrCharge (Fin.rev b) (Fin.rev a) = pairQ a b := by
  funext c
  rw [scrCharge, theta, theta, Fin.rev_rev, Fin.rev_rev, pairQ]
  ring

/-- The operator `Λ` of a simple root takes the part of the character to a mode of the vertex
operator. -/
theorem lam_Pt (hF : D.Free) (f : Fin N → ℕ) {i i' : Fin N} (hi : i'.val = i.val + 1) {v : M}
    (hv : v ∈ D.hatSpan) :
    D.lam hF i i' (D.Pt 1 f v) = vop (scrCharge i i') (ℓ + N)⁻¹ (f i) (D.miura hF v) := by
  rw [Pt, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single i (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ _) h),
    LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single i' (fun s _ hs => ?_) (fun h => absurd (Finset.mem_univ _) h),
    LinearMap.smul_apply, map_smul, D.scrInt_hatSpan hF hi hv, ite_eq_left ⟨rfl, rfl⟩, chi,
    ite_eq_left hi, one_smul]
  · rw [LinearMap.smul_apply, map_smul, D.scrInt_hatSpan hF hi hv, ite_eq_right (fun h => hs h.2),
      smul_zero]
  · rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun s _ => by
      rw [LinearMap.smul_apply, map_smul, D.scrInt_hatSpan hF hi hv,
        ite_eq_right (fun h => hr h.1), smul_zero]

/-- **The Miura image of a closed vector is killed by the screening operators with the shifted
modes**: it lies in the degenerate module `T_ν`. -/
theorem miura_mem_degenerate (hF : D.Free) (hκ : ℓ + N ≠ 0) {f : Fin N → ℕ}
    (hf : ∀ r s : Fin N, s.val = r.val + 1 → (f r : ℤ) = ν (Fin.rev s) - ν (Fin.rev r)) {v : M}
    (hv : v ∈ D.hatSpan) (hQ : D.Qt 1 f v = 0) :
    D.miura hF v ∈ degenerate (ℓ + N - 1) ν := by
  refine (mem_degenerate _).mpr ⟨fun m => miura_centred hF hv m, fun a b hab => ?_⟩
  have hi : (Fin.rev a).val = (Fin.rev b).val + 1 := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  have h1 := congrArg (D.lam hF (Fin.rev b) (Fin.rev a)) hQ
  rw [Qt, LinearMap.add_apply, map_add, D.lam_Q_zero hF hi hκ hv, zero_add, map_zero,
    lam_Pt hF f hi hv, scrCharge_rev, hf _ _ hi, Fin.rev_rev, Fin.rev_rev] at h1
  rwa [show ℓ + N - 1 + 1 = ℓ + N by ring]

/-! ## §4  The Miura map is injective on the closed vectors at an irrational level -/

/-- A vector of depth zero and ghost number zero with a weight, which the Miura map kills,
vanishes. -/
theorem Stress.eq_zero_of_miura_weight (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0) :
    ∀ (h : ℕ) {v : M}, v ∈ D.hatSpan → D.Gh v = 0 → D.Dρ v = 0 →
      mode (W.Y (D.om S)) 1 v = (h : ℂ) • v → D.miura hF v = 0 → v = 0 := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro v hv hg hd hw hm
    have hk : ∀ (t : Fin N) (m : ℕ), mode (W.Y (D.Jhat t t)) m v = 0 := by
      intro t m
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        refine eq_zero_of_depth_zero hF (A := mode (W.Y (D.Jhat t t)) 0) (fun s n x => ?_)
          ((W.creation _).2 0 le_rfl) hv hd
        rw [comm_diag]
        have h0 : (if (0 : ℤ) + n = 0 then ((0 : ℤ) : ℂ) * ((ℓ + N) * kd N t t s s)
          else 0) = 0 := by
          split_ifs <;> simp
        rw [h0, zero_smul, add_zero]
      · have hv' := D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF (le_refl t)) hv (m : ℤ)
        have hw' : mode (W.Y (D.om S)) 1 (mode (W.Y (D.Jhat t t)) m v) =
            ((h : ℂ) - m) • mode (W.Y (D.Jhat t t)) m v := by
          rw [((hS.conf_Jhat t t).shift hS.om_even _).apply_eigen hw]
          congr 1
          push_cast
          ring
        by_cases hmh : m ≤ h
        · refine ih (h - m) (by omega) hv' ?_ ?_ ?_ ?_
          · rw [(D.shift_Gh_Jhat t t _).apply_eigen (μ := 0) (by rw [hg, zero_smul]),
            add_zero, zero_smul]
          · rw [Dρ_comm_diag, hd, map_zero]
          · rw [hw', Nat.cast_sub hmh]
          · rw [D.miura_Jhat_diag hF _ _ hv, hm, map_zero]
        · refine hS.eq_zero_of_weight hF hv' (fun j hj => hmh ?_) hw'
          have h1 : (h : ℂ) = ((j + m : ℕ) : ℂ) := by
            push_cast
            linear_combination hj
          have h2 : h = j + m := by exact_mod_cast h1
          omega
    obtain ⟨c, rfl⟩ := hS.eq_smul_vacuum_of_killed hF hκ hv hg hk
    rw [map_smul, D.miura_vacuum hF] at hm
    rw [(smul_eq_zero.mp hm).resolve_right one_ne_zero, zero_smul]

/-- A vector of a subspace that is stable under an operator is the sum of its components, with the
eigenvalues `0, 1, …`, in the subspace. -/
theorem _root_.VOA.DSSln.exists_sum_range {E : End ℂ M} {K : Submodule ℂ M} (hE : ∀ x ∈ K, E x ∈ K)
    {v : M} (hv : v ∈ K) (hsup : v ∈ ⨆ d : ℕ, End.eigenspace E (d : ℂ)) :
    ∃ (B : ℕ) (g : ℕ → M), (∀ d, g d ∈ K) ∧ (∀ d, E (g d) = (d : ℂ) • g d) ∧
      (∀ d, B ≤ d → g d = 0) ∧ ∑ d ∈ range B, g d = v := by
  classical
  obtain ⟨s, g, hg, rfl⟩ := GradedCount.exists_sum hsup
  have h1 := GradedCount.mem_of_sum_mem (E := E) (c := fun d : ℕ => (d : ℂ))
    Nat.cast_injective hE s g
    (fun d _ => End.mem_eigenspace_iff.mp (hg d)) hv
  have hB : ∀ d ∈ s, d < s.sup id + 1 := fun d hd => Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)
  refine ⟨s.sup id + 1, fun d =>
    if d ∈ s then g d else 0, fun d => ?_, fun d => ?_, fun d hd => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h1 d h
    · exact Submodule.zero_mem _
  · dsimp only
    split_ifs
    · exact End.mem_eigenspace_iff.mp (hg d)
    · rw [map_zero, smul_zero]
  · exact ite_eq_right fun h => absurd (hB d h) (by omega)
  · rw [Finset.sum_ite_mem]
    congr 1
    exact Finset.inter_eq_right.mpr fun d hd => Finset.mem_range.mpr (hB d hd)

theorem Stress.hatSpan_le_weight (hS : D.Stress S) :
    D.hatSpan ≤ ⨆ h : ℕ, End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_iSup_of_mem (hatValue wtSp j.1 j.2)
    (End.mem_eigenspace_iff.mpr (hS.om_hatState j))

theorem Stress.om_Dρ (hS : D.Stress S) (v : M) :
    D.Dρ (mode (W.Y (D.om S)) 1 v) = mode (W.Y (D.om S)) 1 (D.Dρ v) := by
  rw [Dρ_eq_sum, Dρ_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := (hS.conf_Jhat t t).shift hS.om_even 0 v
  rw [Int.cast_zero, sub_zero, sub_self, zero_smul, add_zero] at h
  rw [map_smul, h]

/-- **The Miura map is injective on the vectors of depth zero and ghost number zero** of the span of
the hatted monomials. -/
theorem Stress.eq_zero_of_miura_depth_zero (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0) {v : M}
    (hv : v ∈ D.hatSpan) (hg : D.Gh v = 0) (hd : D.Dρ v = 0) (hm : D.miura hF v = 0) : v = 0 := by
  have hα : ℓ + N - 1 + 1 ≠ 0 := by rwa [show ℓ + N - 1 + 1 = ℓ + N by ring]
  let K : Submodule ℂ M := D.hatSpan ⊓ (LinearMap.ker D.Gh ⊓ (LinearMap.ker D.Dρ ⊓
    LinearMap.ker (D.miura hF)))
  have hK : ∀ x ∈ K, mode (W.Y (D.om S)) 1 x ∈ K := by
    rintro x ⟨h1, h2, h3, h4⟩
    have h2' : D.Gh x = 0 := h2
    have h3' : D.Dρ x = 0 := h3
    have h4' : D.miura hF x = 0 := h4
    refine ⟨hS.om_mem_hatSpan h1, LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_,
      LinearMap.mem_ker.mpr ?_⟩
    · rw [(D.shift_Gh hS.om_even (δ := 0) (by rw [hS.Gh_om, zero_smul])
        1).apply_eigen (μ := 0) (by rw [h2', zero_smul]), add_zero, zero_smul]
    · rw [hS.om_Dρ, h3', map_zero]
    · rw [hS.om_eq_sugC hF hκ h1 h2' (D.Q_zero_of_depth_zero hF h1 h3'),
        D.miura_mode hF hα (sugC_mem_hatSpan hF) h1, h4', map_zero]
  obtain ⟨B, g, hgK, hgE, -, hsum⟩ := exists_sum_range hK (v := v) ⟨hv, hg, hd, hm⟩
    (hS.hatSpan_le_weight hv)
  rw [← hsum]
  exact Finset.sum_eq_zero fun h _ => hS.eq_zero_of_miura_weight hF hκ h (hgK h).1 (hgK h).2.1
    (hgK h).2.2.1 (hgE h) (hgK h).2.2.2

theorem hatSpan_le_depth : D.hatSpan ≤ ⨆ d : ℕ, End.eigenspace D.Dρ (d : ℂ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_iSup_of_mem (hatDepth j.1 j.2) (End.mem_eigenspace_iff.mpr
    (D.Dρ_hatState _ _))

/-- The part of the character raises the depth by one. -/
theorem shift_Pt (χ : ℂ) (f : Fin N → ℕ) : Shift D.Dρ (D.Pt χ f) 1 := by
  refine Shift.sum _ fun r _ => Shift.sum _ fun s _ => ?_
  by_cases h : s.val = r.val + 1
  · refine ((D.shift_c r s _).smul _).congr ?_
    rw [h]
    push_cast
    ring
  · rw [chi, ite_eq_right h, zero_smul]
    exact Shift.zero _

/-- **The Miura map is injective on the closed vectors** of ghost number zero of the reduction with
a shifted character, at an irrational level. -/
theorem Stress.eq_zero_of_miura (hS : D.Stress S) (hF : D.Free) (hirr : ∀ q : ℚ, ℓ ≠ q) {χ : ℂ}
    {f : Fin N → ℕ} {v : M} (hv : v ∈ D.hatSpan) (hg : D.Gh v = 0) (hQ : D.Qt χ f v = 0)
    (hm : D.miura hF v = 0) : v = 0 := by
  have hκ : ℓ + N ≠ 0 := fun h => hirr (-(N : ℚ)) (by push_cast; linear_combination h)
  let K : Submodule ℂ M := D.hatSpan ⊓ LinearMap.ker D.Gh
  have hK : ∀ x ∈ K, D.Dρ x ∈ K := by
    rintro x ⟨h1, h2⟩
    have h2' : D.Gh x = 0 := h2
    refine ⟨D.Dρ_mem_hatSpan h1, LinearMap.mem_ker.mpr ?_⟩
    rw [Dρ_eq_sum, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [map_smul, (D.shift_Gh_Jhat t t 0).apply_eigen (μ := 0) (by rw [h2', zero_smul]), add_zero,
      zero_smul, smul_zero]
  obtain ⟨B, g, hgK, hgE, hgB, hsum⟩ := exists_sum_range hK (v := v) ⟨hv, hg⟩ (hatSpan_le_depth hv)
  -- the components of the equation `Q v = 0`
  let t : ℕ → M := fun d => D.Q 0 (g d) + if d = 0 then 0 else D.Pt χ f (g (d - 1))
  have ht : ∀ d : ℕ, t d ∈ End.eigenspace D.Dρ (d : ℂ) := by
    intro d
    refine Submodule.add_mem _ (End.mem_eigenspace_iff.mpr ?_) ?_
    · have h := D.shift_Q_zero.apply_eigen (hgE d)
      rwa [add_zero] at h
    · split_ifs with h
      · exact Submodule.zero_mem _
      · refine End.mem_eigenspace_iff.mpr ?_
        rw [(shift_Pt χ f).apply_eigen (hgE (d - 1)), Nat.cast_sub (by omega)]
        push_cast
        ring_nf
  have hts : ∑ d ∈ range (B + 1), t d = 0 := by
    have h1 : ∑ d ∈ range (B + 1), D.Q 0 (g d) = D.Q 0 v := by
      rw [Finset.sum_range_succ, hgB B le_rfl, map_zero, add_zero, ← map_sum, hsum]
    have h2 : ∑ d ∈ range (B + 1), (if d = 0 then 0 else D.Pt χ f (g (d - 1))) = D.Pt χ f v := by
      rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, ← hsum, map_sum]
      exact Finset.sum_congr rfl fun d _ => by rw [ite_eq_right (Nat.succ_ne_zero d),
        Nat.add_sub_cancel]
    rw [Finset.sum_add_distrib, h1, h2, ← LinearMap.add_apply]
    exact hQ
  have ht0 : ∀ d ∈ range (B + 1), t d = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero fun d : ℕ => End.eigenspace D.Dρ (d : ℂ)).mp
      ((End.eigenspaces_iSupIndep D.Dρ).comp Nat.cast_injective) (range (B + 1)) t
        (fun d _ => ht d) hts
  -- the components vanish, by induction
  have hmg : D.miura hF (g 0) = 0 := by
    rw [← hsum, map_sum] at hm
    rcases Nat.eq_zero_or_pos B with hB | hB
    · rw [hgB 0 (by omega), map_zero]
    · rwa [Finset.sum_eq_single 0 (fun d _ hd => D.miura_eq_zero_of_eigen hF (hgK d).1
        (Nat.cast_ne_zero.mpr hd) (hgE d)) (fun h => absurd (Finset.mem_range.mpr hB) h)] at hm
  have key : ∀ d, g d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      by_cases hdB : B ≤ d
      · exact hgB d hdB
      · have h1 := ht0 d (Finset.mem_range.mpr (by omega))
        have h2 : D.Q 0 (g d) = 0 := by
          simp only [t] at h1
          split_ifs at h1 with h0
          · rwa [add_zero] at h1
          · rwa [ih (d - 1) (by omega), map_zero, add_zero] at h1
        have h3 := hS.depth_zero_of_closed hF hκ hirr (hgK d).1 (hgK d).2 h2
        by_cases h0 : d = 0
        · subst h0
          exact hS.eq_zero_of_miura_depth_zero hF hκ (hgK 0).1 (hgK 0).2 h3 hmg
        · rw [hgE d] at h3
          exact (smul_eq_zero.mp h3).resolve_left (Nat.cast_ne_zero.mpr h0)
  rw [← hsum]
  exact Finset.sum_eq_zero fun d _ => key d

end Data

end

end VOA.DSSln
