/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.KoszulSlotsFiltered
import VOA.Examples.DSSlnShiftedMonomials
import VOA.Examples.DSSlnTwistedMiura

/-!
# The cohomology of the part of the differential of a shifted character

Let `P = ∑_r c^{r,r+1}₍f_r₎` be the part of the differential of the complex of `𝔰𝔩_N` that comes
from the principal character, shifted by natural numbers `f_r` (`Data.Pt`).  On the span of the
monomials in the hatted currents of the lower triangular matrices and the ghosts `c`:

* **the cohomology of `P` vanishes in nonzero ghost number** (`Data.exists_Pt`);
* in ghost number zero the kernel has a basis of closed vectors, one for every monomial in the
  letters that are not paired by `P` (`DSSln.KerSlot`), with that monomial as leading part
  (`Data.exists_kernel_basis`).

The basis can be chosen to consist of eigenvectors for the depth and for the energy plus the weight
of a coweight that `P` preserves.  This coweight is `m`, with `m_{t+1} − m_t = f_t + 1`
(`DSSln.flowHt`); so `m_t − m_s` is the pairing of the root `(s, t)` with `ν + ρ`, if the `f_r` are
the values of the weight `ν` on the simple coroots.  The energy plus this weight is `Data.flowDeg`,
and the current `Ĵ_rs₍₋ₙ₋₁₎` has the degree `n + 1 + m_r − m_s`.

For `f = 0` the letters that are not paired are the currents `Ĵ_{N−1,s}`, `s ≤ N − 2`, of the last
row.

## Main declarations

* `DSSln.flowHt`, `Data.flowDeg`, `DSSln.flowWt` — the grading that the differential preserves.
* `Data.lead_derivP`, **`Data.filteredHyp`**, `Data.gradings`.
* **`Data.exists_Pt`**, **`Data.exists_kernel_basis`**.
-/

namespace VOA.RankedWords

open Module (End)
open KoszulSlots

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M}
variable {𝔖 : Type*} {g : 𝔖 → M} {r : 𝔖 → ℕ}

/-- The commutator with a product over slots has lower rank, if the commutators with the operators
of the slots have. -/
theorem comm_sprod_mem_Shlt {Λ T : Type*} [LinearOrder Λ] [AddZeroClass T] {A : End ℂ M}
    {G : Λ → T → End ℂ M} {ρ : Λ → T → ℕ} (hG : ∀ l t, G l t ∈ Sh W g r (ρ l t))
    (hA : ∀ l t, A * G l t - G l t * A ∈ Shlt W g r (ρ l t)) (κ : Λ →₀ T) :
    A * sprod G κ - sprod G κ * A ∈ Shlt W g r (∑ c ∈ κ.support, ρ c (κ c)) := by
  have key : ∀ L : List Λ, (L.map fun l => G l (κ l)).prod ∈
      Sh W g r (L.map fun l => ρ l (κ l)).sum ∧
      A * (L.map fun l => G l (κ l)).prod - (L.map fun l => G l (κ l)).prod * A ∈
        Shlt W g r (L.map fun l => ρ l (κ l)).sum := by
    intro L
    induction L with
    | nil =>
      refine ⟨one_mem_Sh, ?_⟩
      rw [List.map_nil, List.map_nil, List.prod_nil, mul_one, one_mul, sub_self]
      exact Submodule.zero_mem _
    | cons l L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨Sh.mul (hG l (κ l)) ih.1, ?_⟩
      have e : ∀ B X : End ℂ M, A * (B * X) - B * X * A = (A * B - B * A) * X +
          B * (A * X - X * A) := fun B X => by noncomm_ring
      rw [e]
      exact Submodule.add_mem _ (Shlt.mul_Sh (hA l (κ l)) ih.1) (Sh.mul_Shlt (hG l (κ l)) ih.2)
  have h := (key (κ.support.sort (· ≤ ·))).2
  rwa [sum_map_sort κ.support fun l => ρ l (κ l)] at h

end VOA.RankedWords

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)
open Finset (range)

noncomputable section

variable {N : ℕ}

/-! ## §1  The grading that the differential preserves -/

/-- **The coweight of the grading** that the differential with the shifted character preserves:
`m_t = ∑_{i<t} (f_i + 1)`. -/
def flowHt (f : Fin N → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ range t, ((if h : i < N then f ⟨i, h⟩ else 0) + 1)

theorem flowHt_succ (f : Fin N → ℕ) (t : Fin N) :
    flowHt f (t.val + 1) = flowHt f t.val + f t + 1 := by
  rw [flowHt, Finset.sum_range_succ, dite_eq_left t.isLt, ← flowHt, add_assoc]

theorem flowHt_mono (f : Fin N → ℕ) {s t : ℕ} (h : s ≤ t) : flowHt f s + (t - s) ≤ flowHt f t := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have h : flowHt f (t + 1) = flowHt f t + ((if h : t < N then f ⟨t, h⟩ else 0) + 1) :=
      Finset.sum_range_succ _ _
    omega

/-- The degrees of the letters: the conformal weight plus the weight of the coweight. -/
def flowWt (f : Fin N → ℕ) : Sp N × ℕ → ℕ
  | (Sp.x γ, n) => n + 1 + (flowHt f γ.row.val - flowHt f γ.i.val)
  | (Sp.c γ, n) => n + (flowHt f γ.j.val - flowHt f γ.i.val)
  | (Sp.p d, n) => n + 1 + (flowHt f (N - 1) - flowHt f (N - 2 - d.val))
  | _ => 0

variable (f : Fin N → ℕ)

theorem flowWt_c (l : Slot N) : flowWt f (cLetter l) = flowWt f (xLetter f l) := by
  have h1 := (ofLex l).1.row_succ
  have h2 := flowHt_succ f (ofLex l).1.row
  have h3 := flowHt_mono f (Fin.le_def.mp (ofLex l).1.i_le_row)
  simp only [cLetter, xLetter, flowWt]
  rw [h1, h2]
  omega

theorem depthSp_c (l : Slot N) : depthSp (cLetter l).1 = depthSp (xLetter f l).1 + 1 := by
  have h := (ofLex l).1.ht_pos
  simp only [cLetter, xLetter, depthSp]
  omega

theorem ghSp_c (l : Slot N) : Data.ghSp (cLetter l) = Data.ghSp (xLetter f l) + 1 := rfl

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- **The energy plus the weight of the coweight** `m`, an operator that the differential with the
shifted character preserves. -/
def flowDeg (S : M) : End ℂ M :=
  mode (W.Y (D.om S)) 1 + ∑ t : Fin N, (flowHt f t.val : ℂ) • mode (W.Y (D.Jhat t t)) 0

theorem flowDeg_vacuum (S : M) : D.flowDeg f S W.vacuum = 0 := by
  rw [flowDeg, LinearMap.add_apply, LinearMap.sum_apply, (W.creation _).2 1 zero_le_one, zero_add]
  exact Finset.sum_eq_zero fun t _ => by
    rw [LinearMap.smul_apply, (W.creation _).2 0 le_rfl, smul_zero]

/-- The weight of the coweight. -/
theorem shift_flowHt {A : End ℂ M} {r s : Fin N}
    (hA : ∀ t, Shift (mode (W.Y (D.Jhat t t)) 0) A (rootWt r s t : ℂ)) :
    Shift (∑ t : Fin N, (flowHt f t.val : ℂ) • mode (W.Y (D.Jhat t t)) 0) A
      ((flowHt f r.val : ℂ) - flowHt f s.val) := fun x => by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hA _ x, smul_add, Finset.sum_add_distrib,
    map_sum, map_smul]
  congr 1
  simp only [rootWt, smul_smul, ← Finset.sum_smul]
  congr 1
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

variable {D} {S : M}

theorem Stress.shift_flowDeg_op (hS : D.Stress S) (x : Sp N × ℕ) :
    Shift (D.flowDeg f S) (op W D.gen₃ x) (flowWt f x : ℂ) := by
  have h1 := hS.shift_om_op₃ x
  have key : ∀ {r s : Fin N} {n : ℕ}, op W D.gen₃ x = mode (W.Y (D.Jhat r s)) (-(n : ℤ) - 1) →
      s ≤ r → wtSp x = n + 1 → flowWt f x = n + 1 + (flowHt f r.val - flowHt f s.val) →
        Shift (D.flowDeg f S) (op W D.gen₃ x) (flowWt f x : ℂ) := by
    intro r s n hx hsr hw hf y
    have h2 := D.shift_flowHt f (fun t => D.shift_wt_Jhat hsr t (-(n : ℤ) - 1)) y
    rw [← hx] at h2
    have h3 := flowHt_mono f (Fin.le_def.mp hsr)
    rw [flowDeg, LinearMap.add_apply, LinearMap.add_apply, h1 y, h2, map_add, hw, hf]
    have h4 : ((n + 1 + (flowHt f r.val - flowHt f s.val) : ℕ) : ℂ) =
        ((n + 1 : ℕ) : ℂ) + ((flowHt f r.val : ℂ) - flowHt f s.val) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
    rw [h4]
    module
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ =>
    rw [D.op_e₃]
    exact Shift.zero _
  | b γ =>
    rw [D.op_b₃]
    exact Shift.zero _
  | x γ => exact key (r := γ.row) (s := γ.i) (n := n) rfl γ.i_le_row rfl rfl
  | c γ =>
    intro y
    have h2 := D.shift_flowHt f (fun t => D.shift_wt_c γ.i γ.j t (-(n : ℤ) - 1)) y
    have h3 := flowHt_mono f (le_of_lt (Fin.lt_def.mp γ.lt))
    have h4 : ((n + (flowHt f γ.j.val - flowHt f γ.i.val) : ℕ) : ℂ) =
        (n : ℂ) + ((flowHt f γ.j.val : ℂ) - flowHt f γ.i.val) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
    rw [flowDeg, LinearMap.add_apply, LinearMap.add_apply, h1 y, map_add]
    change _ + _ + (∑ t : Fin N, (flowHt f t.val : ℂ) • mode (W.Y (D.Jhat t t)) 0)
      (mode (W.Y (D.c γ.i γ.j)) (-(n : ℤ) - 1) y) = _ +
        ((n + (flowHt f γ.j.val - flowHt f γ.i.val) : ℕ) : ℂ) • _
    rw [h2, h4]
    change op W D.gen₃ (Sp.c γ, n) _ + (n : ℂ) • op W D.gen₃ (Sp.c γ, n) y +
      (op W D.gen₃ (Sp.c γ, n) _ + _ • op W D.gen₃ (Sp.c γ, n) y) =
        op W D.gen₃ (Sp.c γ, n) _ + op W D.gen₃ (Sp.c γ, n) _ + _ • op W D.gen₃ (Sp.c γ, n) y
    module
  | p d =>
    have hd := d.isLt
    exact key (r := ⟨N - 1, by omega⟩) (s := ⟨N - 2 - d.val, by omega⟩) (n := n) rfl
      (Fin.le_def.mpr (by simp only; omega)) rfl rfl

/-- **The part of the character preserves the grading.** -/
theorem Stress.shift_flowDeg_Pt (hS : D.Stress S) : Shift (D.flowDeg f S) (D.Pt 1 f) 0 := by
  refine Shift.sum _ fun r _ => Shift.sum _ fun s _ => ?_
  by_cases h : s.val = r.val + 1
  · refine Shift.smul _ fun y => ?_
    have h1 := (hS.conf_c r s).shift hS.om_even (f r) y
    have h2 := D.shift_flowHt f (fun t => D.shift_wt_c r s t (f r)) y
    have h3 : (flowHt f s.val : ℂ) = flowHt f r.val + f r + 1 := by
      rw [h, flowHt_succ]
      push_cast
      ring
    rw [flowDeg, LinearMap.add_apply, LinearMap.add_apply, h1, h2, map_add, h3]
    push_cast
    module
  · rw [chi, ite_eq_right h, zero_smul]
    exact Shift.zero _

theorem flowDeg_Gh (hS : D.Stress S) (y : M) :
    D.Gh (D.flowDeg f S y) = D.flowDeg f S (D.Gh y) := by
  rw [flowDeg, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  have h1 := D.shift_Gh (u := D.om S) (δ := 0) hS.om_even (by rw [hS.Gh_om, zero_smul]) 1 y
  rw [h1, zero_smul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, D.shift_Gh_Jhat t t 0 y, zero_smul,
    add_zero]

variable (D)

/-! ## §2  The Koszul structure -/

section Lead

variable (htr : ∑ t, D.J t t = 0)

include htr

theorem comm_opX (l : Slot N) :
    D.Pt 1 f * D.opX f l - D.opX f l * D.Pt 1 f - D.opC l ∈
      Shlt W D.gen₃ rank₃ (rank₃ (cLetter l).1) := by
  have h := D.Pt_x_sub_mem f htr (ofLex l).1 ((ofLex l).2 + f (ofLex l).1.row)
  have e : (f (ofLex l).1.row : ℤ) + (-(((ofLex l).2 + f (ofLex l).1.row : ℕ) : ℤ) - 1) =
      -((ofLex l).2 : ℤ) - 1 := by
    push_cast
    ring
  rw [e] at h
  exact h

theorem comm_opK (z : KerSlot f) : D.Pt 1 f * D.opK f z - D.opK f z * D.Pt 1 f ∈
    Shlt W D.gen₃ rank₃ (rank₃ (kerLetter f z).1) := by
  rcases e : ofLex z with l | ν
  · have hz : kerLetter f z = (Sp.x (ofLex l.1).1, (ofLex l.1).2) := by
      simp only [kerLetter, e]
    rw [opK, hz]
    have h := D.Pt_x_sub_mem f htr (ofLex l.1).1 (ofLex l.1).2
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt l.2
    have e1 : (f (ofLex l.1).1.row : ℤ) + (-((ofLex l.1).2 : ℤ) - 1) = (m : ℤ) := by
      rw [hm]
      push_cast
      ring
    rw [e1] at h
    have h2 := nonneg_mode_mem_Shlt (D.gens₃ htr) (D.strict₃ htr) (Sp.c (ofLex l.1).1) m
    have h3 := Submodule.add_mem _ h h2
    rw [← rank₃_x] at h3
    have e2 : ∀ X : End ℂ M, X - mode (W.Y (D.c (ofLex l.1).1.i (ofLex l.1).1.j)) (m : ℤ) +
        mode (W.Y (D.gen₃ (Sp.c (ofLex l.1).1))) (m : ℤ) = X := fun X => sub_add_cancel X _
    rw [e2] at h3
    exact h3
  · have hz : kerLetter f z = (Sp.p (ofLex ν).1, (ofLex ν).2) := by
      simp only [kerLetter, e]
    rw [opK, hz]
    exact D.Pt_p_mem f htr (ofLex ν).1 (ofLex ν).2

theorem comm_opC_opX (l : Slot N) : D.opC l * D.opX f l - D.opX f l * D.opC l ∈
    Shlt W D.gen₃ rank₃ (rank₃ (cLetter l).1 + rank₃ (xLetter f l).1) := by
  intro ρ z hz
  have h := swap_mem (D.gens₃ htr) (D.strict₃ htr) (cLetter l) (xLetter f l) hz
  have hk : koszul ((D.gens₃ htr).par (cLetter l).1) ((D.gens₃ htr).par (xLetter f l).1) = 1 :=
    koszul_zero_right _
  rw [hk, one_smul] at h
  exact h

/-- The operators `xᵏ` and `[P, xᵏ⁺¹] / (k + 1)` of a slot have the leading terms `xᵏ` and
`xᵏ c`. -/
theorem lead_derivP (l : Slot N) (t : ℕ × Fin 2) :
    Lead W D.gen₃ rank₃ (derivOp (D.Pt 1 f) (D.opX f) l t) (pairOp (D.opX f) D.opC l t)
      (t.1 * rank₃ (xLetter f l).1 + t.2.val * rank₃ (cLetter l).1) :=
  Lead.derivOp (fun l => op_mem_Sh (xLetter f l)) (fun l => op_mem_Sh (cLetter l))
    (D.comm_opX f htr) (D.comm_opC_opX f htr) l t

omit htr in
theorem lead_powK (z : KerSlot f) (k : ℕ) :
    Lead W D.gen₃ rank₃ (powOp (D.opK f) z k) (powOp (D.opK f) z k)
      (k * rank₃ (kerLetter f z).1) :=
  Lead.refl (Sh.pow (op_mem_Sh (kerLetter f z)) k)

/-- The monomials with the operators `[P, xᵏ⁺¹] / (k + 1)` have the leading terms of those with
`xᵏ c`. -/
theorem vec_derivP_sub_mem (p : (Slot N →₀ ℕ × Fin 2) × (KerSlot f →₀ ℕ)) :
    vec (derivOp (D.Pt 1 f) (D.opX f)) (D.kerState f) p - D.shState f p ∈
      Flt W D.gen₃ rank₃ (shRank f p) := by
  have L₂ := Lead.sprod (W := W) (g := D.gen₃) (r := rank₃) (D.lead_derivP f htr) p.1
  have L₃ := Lead.sprod (W := W) (g := D.gen₃) (r := rank₃) (D.lead_powK f) p.2
  have h := (L₂.mul L₃).apply_sub_mem (vacuum_mem_F 0)
  rw [Nat.zero_add] at h
  exact h

theorem shState_mem_F₃ (p : (Slot N →₀ ℕ × Fin 2) × (KerSlot f →₀ ℕ)) :
    D.shState f p ∈ F W D.gen₃ rank₃ (shRank f p) := by
  have L₂ := Lead.sprod (W := W) (g := D.gen₃) (r := rank₃) (D.lead_derivP f htr) p.1
  have L₃ := Lead.sprod (W := W) (g := D.gen₃) (r := rank₃) (D.lead_powK f) p.2
  have h := (L₂.mul L₃).1 0 _ (vacuum_mem_F 0)
  rw [Nat.zero_add] at h
  exact h

theorem sprod_derivP_mem_Sh (κ : Slot N →₀ ℕ × Fin 2) :
    sprod (derivOp (D.Pt 1 f) (D.opX f)) κ ∈ Sh W D.gen₃ rank₃
      (pairRank (fun l => rank₃ (xLetter f l).1) (fun l => rank₃ (cLetter l).1) κ) :=
  (Lead.sprod (W := W) (g := D.gen₃) (r := rank₃) (D.lead_derivP f htr) κ).mem_Sh

/-- **The part of the character lowers the rank of the monomials in the letters that it does not
pair.** -/
theorem Pt_kerState_mem (ζ : KerSlot f →₀ ℕ) : D.Pt 1 f (D.kerState f ζ) ∈
    Flt W D.gen₃ rank₃ (powRank (fun z => rank₃ (kerLetter f z).1) ζ) := by
  have h := comm_sprod_mem_Shlt (W := W) (g := D.gen₃) (r := rank₃) (A := D.Pt 1 f)
    (G := powOp (D.opK f)) (ρ := fun z k => k * rank₃ (kerLetter f z).1)
    (fun z k => Sh.pow (op_mem_Sh (kerLetter f z)) k) (fun z k => by
      have h := comm_pow_mem_Shlt (W := W) (g := D.gen₃) (r := rank₃) (A := D.Pt 1 f) (a := 0)
        (op_mem_Sh (kerLetter f z)) (by rw [Nat.zero_add]; exact D.comm_opK f htr z) k
      rwa [Nat.zero_add] at h) ζ
  have h2 := h 0 _ (vacuum_mem_F 0)
  have h3 : D.Pt 1 f W.vacuum = 0 := by
    rw [Pt, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [LinearMap.smul_apply, (W.creation _).2 _ (Int.natCast_nonneg _), smul_zero]
  rw [Nat.zero_add, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h3, map_zero,
    sub_zero] at h2
  exact h2

end Lead

variable {D} in
/-- **The Koszul structure of the part of the differential of the shifted character**, up to terms
of lower rank. -/
theorem filteredHyp (hF : D.Free) (hS : D.Stress S) : FilteredHyp Rule.evenToOdd (D.Pt 1 f)
    (derivOp (D.Pt 1 f) (D.opX f)) (D.kerState f) (shRank f) (Flt W D.gen₃ rank₃) := by
  have hsub : ∀ p, vec (derivOp (D.Pt 1 f) (D.opX f)) (D.kerState f) p - D.shState f p ∈
      Submodule.span ℂ (D.shState f '' {q | shRank f q < shRank f p}) := fun p =>
    D.Flt₃_le f hF.trace _ (D.vec_derivP_sub_mem f hF.trace p)
  refine ⟨LinearMap.ext (D.Pt_sq 1 f), derivOp_zero _ _, fun l t y ht =>
    derivOp_QG _ (LinearMap.ext (D.Pt_sq 1 f)) _ l t y ht,
    TriangularBasis.linearIndependent (shState_li f hF hS) hsub, fun r => ?_,
    fun a t κ ζ hκ ht => ?_, fun κ ζ => ?_⟩
  · refine le_antisymm ((D.Flt₃_le f hF.trace r).trans (Submodule.span_le.mpr ?_))
      (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, hp, rfl⟩
      refine Submodule.span_mono (Set.image_mono fun q hq => ?_)
        (TriangularBasis.mem_span_image (ρ := shRank f) hsub p)
      exact lt_of_le_of_lt (show shRank f q ≤ shRank f p from hq) hp
    · rintro _ ⟨p, hp, rfl⟩
      have h1 := Submodule.add_mem _ (Flt_le_F _ (D.vec_derivP_sub_mem f hF.trace p))
        (D.shState_mem_F₃ f hF.trace p)
      rw [sub_add_cancel] at h1
      exact F_le_Flt hp h1
  · simp only [shRank]
    rw [pairRank_single_add _ _ _ hκ, pairRank_single_add _ _ _ hκ]
    obtain ⟨k, e⟩ := t
    have he : e = 0 := ht.1
    have hk : k ≠ 0 := ht.2
    subst he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h : rank₃ (xLetter f a).1 = rank₃ (cLetter a).1 := rank₃_x _
    simp only [Rule.evenToOdd, h, Nat.succ_eq_add_one, Nat.add_sub_cancel,
      Fin.val_one, Fin.val_zero]
    ring
  · have h := Sh.apply_Flt (D.sprod_derivP_mem_Sh f hF.trace κ) (D.Pt_kerState_mem f hF.trace ζ)
    rwa [Nat.add_comm] at h

/-! ## §3  Gradings of the Koszul structure -/

variable {f} in
/-- **Gradings**: operators that kill the vacuum, that are shifted by the letters and by the part of
the character, compatibly with the pairs of letters. -/
theorem gradings {ι : Type*} {B : ι → End ℂ M} {δ : ι → Sp N × ℕ → ℕ} {σ : ι → ℕ}
    (h : ∀ i x, Shift (B i) (op W D.gen₃ x) (δ i x : ℂ)) (h0 : ∀ i, B i W.vacuum = 0)
    (hP : ∀ i, Shift (B i) (D.Pt 1 f) (σ i : ℂ))
    (hc : ∀ i l, δ i (cLetter l) = δ i (xLetter f l) + σ i) :
    FilteredHyp.Gradings Rule.evenToOdd (D.Pt 1 f) (derivOp (D.Pt 1 f) (D.opX f)) (D.kerState f) B
      (fun i p => (LetterMonomials.degree (fun l => δ i (xLetter f l)) (fun l => δ i (cLetter l))
        (fun z => δ i (kerLetter f z)) p : ℂ)) (fun i => (σ i : ℂ)) where
  B_vec i p := by
    have h1 : ∀ (z : KerSlot f) (k : ℕ), Shift (B i) (powOp (D.opK f) z k)
        ((k * δ i (kerLetter f z) : ℕ) : ℂ) := fun z k => by
      refine ((h i (kerLetter f z)).pow k).congr ?_
      push_cast
      rfl
    have h2 : ∀ (l : Slot N) (t : ℕ × Fin 2), Shift (B i) (derivOp (D.Pt 1 f) (D.opX f) l t)
        ((t.1 * δ i (xLetter f l) + t.2.val * δ i (cLetter l) : ℕ) : ℂ) := fun l t => by
      obtain ⟨k, e⟩ := t
      by_cases he : e = 0
      · subst he
        rw [derivOp_even]
        refine ((h i (xLetter f l)).pow k).congr ?_
        simp
      · have he : e = 1 := by omega
        subst he
        rw [derivOp_odd]
        have h3 := (h i (xLetter f l)).pow (k + 1)
        refine Shift.smul _ (((hP i).mul h3).congr ?_ |>.sub ((h3.mul (hP i)).congr ?_))
        · rw [hc]
          push_cast
          simp only [Fin.val_one, Nat.cast_one]
          ring
        · rw [hc]
          push_cast
          simp only [Fin.val_one, Nat.cast_one]
          ring
    have h3 := (Shift.sprod (fun (z : KerSlot f) k => k * δ i (kerLetter f z)) h1
      p.2).apply_eigen (x := W.vacuum) (μ := 0) (by rw [h0, zero_smul])
    have h4 := (Shift.sprod (fun (l : Slot N) (t : ℕ × Fin 2) =>
      t.1 * δ i (xLetter f l) + t.2.val * δ i (cLetter l)) h2 p.1).apply_eigen h3
    rw [vec, kerState, h4, LetterMonomials.degree]
    congr 1
    push_cast
    ring
  B_Q i x := by rw [hP i x]
  β_q i a t κ ζ hκ ht := by
    obtain ⟨k, e⟩ := t
    have he : e = 0 := ht.1
    have hk : k ≠ 0 := ht.2
    subst he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have e1 : ∀ t : ℕ × Fin 2, LetterMonomials.degree (fun l => δ i (xLetter f l))
        (fun l => δ i (cLetter l)) (fun z => δ i (kerLetter f z)) (Finsupp.single a t + κ, ζ) =
          t.1 * δ i (xLetter f a) + t.2.val * δ i (cLetter a) +
            LetterMonomials.degree (fun l => δ i (xLetter f l)) (fun l => δ i (cLetter l))
              (fun z => δ i (kerLetter f z)) (κ, ζ) := fun t => by
      have h1 := pairRank_single_add (fun l => δ i (xLetter f l)) (fun l => δ i (cLetter l)) t hκ
      simp only [pairRank] at h1
      simp only [LetterMonomials.degree]
      rw [h1]
      ring
    rw [e1, e1, hc]
    simp only [Rule.evenToOdd, Nat.succ_eq_add_one, Nat.add_sub_cancel, Fin.val_one, Fin.val_zero]
    push_cast
    ring

/-! ## §4  The cohomology of the part of the character -/

/-- The three gradings: the ghost number, the depth and the energy plus the weight. -/
def threeOps (S : M) : Fin 3 → End ℂ M := ![D.Gh, D.Dρ, D.flowDeg f S]

/-- The degrees of the letters for the three gradings. -/
def _root_.VOA.DSSln.threeWts : Fin 3 → Sp N × ℕ → ℕ :=
  ![ghSp, fun x => depthSp x.1, flowWt f]

/-- The values of the three gradings on a monomial in the letters that are not paired. -/
def _root_.VOA.DSSln.kerDeg (i : Fin 3) (ζ : KerSlot f →₀ ℕ) : ℕ :=
  ∑ z ∈ ζ.support, ζ z * threeWts f i (kerLetter f z)

theorem _root_.VOA.DSSln.kerDeg_zero (ζ : KerSlot f →₀ ℕ) : kerDeg f 0 ζ = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  have h : ghSp (kerLetter f z) = 0 := by
    rcases e : ofLex z with l | ν <;> simp only [kerLetter, e, ghSp]
  exact (congrArg (ζ z * ·) h).trans (Nat.mul_zero _)

variable {D}

theorem threeGradings (hS : D.Stress S) :
    FilteredHyp.Gradings Rule.evenToOdd (D.Pt 1 f) (derivOp (D.Pt 1 f) (D.opX f)) (D.kerState f)
      (D.threeOps f S) (fun i p => (LetterMonomials.degree (fun l => threeWts f i (xLetter f l))
        (fun l => threeWts f i (cLetter l)) (fun z => threeWts f i (kerLetter f z)) p : ℂ))
      (fun i => ((![1, 1, 0] : Fin 3 → ℕ) i : ℂ)) := by
  refine D.gradings (fun i x => ?_) (fun i => ?_) (fun i => ?_) (fun i l => ?_)
  · fin_cases i
    · exact D.shift_Gh_op₃ x
    · exact D.shift_gen₃ x.1 _
    · exact hS.shift_flowDeg_op f x
  · fin_cases i
    · exact D.Gh_vacuum
    · exact D.Dρ_vacuum
    · exact D.flowDeg_vacuum f S
  · fin_cases i
    · refine Shift.congr (δ := 1) (Shift.sum _ fun r _ => Shift.sum _ fun s _ =>
        (D.shift_Gh_c r s _).smul _) (by simp)
    · exact (D.shift_Pt 1 f).congr (by simp)
    · exact (hS.shift_flowDeg_Pt f).congr (by simp)
  · fin_cases i
    · exact ghSp_c f l
    · exact depthSp_c f l
    · exact flowWt_c f l

theorem degree_zero_eq (i : Fin 3) (ζ : KerSlot f →₀ ℕ) :
    LetterMonomials.degree (fun l => threeWts f i (xLetter f l))
      (fun l => threeWts f i (cLetter l)) (fun z => threeWts f i (kerLetter f z)) (0, ζ) =
        kerDeg f i ζ := by
  simp [LetterMonomials.degree, kerDeg]

theorem mem_Flt₃ (hF : D.Free) {z : M} (hz : z ∈ D.hatSpan) : ∃ r, z ∈ Flt W D.gen₃ rank₃ r := by
  obtain ⟨ρ, h⟩ := D.mem_F₃ hF.trace hz
  exact ⟨ρ + 1, F_le_Flt (Nat.lt_succ_self ρ) h⟩

theorem Flt₃_le_hatSpan (hF : D.Free) (r : ℕ) : Flt W D.gen₃ rank₃ r ≤ D.hatSpan :=
  (Flt_le_F r).trans (D.F₃_le_hatSpan hF r)

/-- **The complex of the part of the character is exact in nonzero ghost number**, on the span of
the hatted monomials: a closed vector of ghost number `g ≠ 0`, of a given depth, is the image of a
homogeneous vector.  If it is an eigenvector of the energy plus the weight, so is the preimage. -/
theorem exists_Pt (hF : D.Free) (hS : D.Stress S) {z : M} (hz : z ∈ D.hatSpan) {g d : ℂ}
    (hg : g ≠ 0) (hgz : D.Gh z = g • z) (hdz : D.Dρ z = d • z) (hP : D.Pt 1 f z = 0) :
    ∃ y ∈ D.hatSpan, D.Pt 1 f y = z ∧ D.Gh y = (g - 1) • y ∧ D.Dρ y = (d - 1) • y ∧
      ∀ e : ℂ, D.flowDeg f S z = e • z → D.flowDeg f S y = e • y := by
  have h0 : ∀ ζ : KerSlot f →₀ ℕ, (LetterMonomials.degree (fun l => threeWts f 0 (xLetter f l))
      (fun l => threeWts f 0 (cLetter l)) (fun z => threeWts f 0 (kerLetter f z)) (0, ζ) : ℂ) = 0 :=
    fun ζ => by rw [degree_zero_eq, kerDeg_zero, Nat.cast_zero]
  obtain ⟨r, hr⟩ := mem_Flt₃ hF hz
  by_cases hz0 : z = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hz0], by rw [map_zero, smul_zero],
      by rw [map_zero, smul_zero], fun e _ => by rw [map_zero, smul_zero]⟩
  by_cases h : ∃ e : ℂ, D.flowDeg f S z = e • z
  · obtain ⟨e, he⟩ := h
    obtain ⟨y, hy, h1, h2⟩ := (filteredHyp f hF hS).exact_of_ne_zero (threeGradings f hS) (i₀ := 0)
      h0 (c := ![g, d, e]) hg r z hr (fun i => by fin_cases i <;> assumption) hP
    refine ⟨y, Flt₃_le_hatSpan hF r hy, h1, (h2 0).trans ?_, (h2 1).trans ?_, fun e' he' => ?_⟩
    · simp
    · simp
    · have h3 : e' = e := smul_left_injective ℂ hz0 (he'.symm.trans he)
      rw [h3]
      refine (h2 2).trans ?_
      simp
  · obtain ⟨y, hy, h1, h2⟩ := (filteredHyp f hF hS).exact_of_ne_zero
      ((threeGradings f hS).comp (![0, 1] : Fin 2 → Fin 3)) (i₀ := 0)
      h0 (c := ![g, d]) hg r z hr (fun i => by fin_cases i <;> assumption) hP
    refine ⟨y, Flt₃_le_hatSpan hF r hy, h1, (h2 0).trans ?_, (h2 1).trans ?_,
      fun e he => absurd ⟨e, he⟩ h⟩
    · simp
    · simp

/-- **The kernel of the part of the character in ghost number zero** has a basis of homogeneous
vectors labelled by the monomials in the letters that are not paired. -/
theorem exists_kernel_basis (hF : D.Free) (hS : D.Stress S) : ∃ u : (KerSlot f →₀ ℕ) → M,
    LinearIndependent ℂ u ∧ (∀ ζ, u ζ ∈ D.hatSpan ∧ D.Pt 1 f (u ζ) = 0 ∧ D.Gh (u ζ) = 0 ∧
      D.Dρ (u ζ) = (kerDeg f 1 ζ : ℂ) • u ζ ∧ D.flowDeg f S (u ζ) = (kerDeg f 2 ζ : ℂ) • u ζ) ∧
    ∀ z ∈ D.hatSpan, D.Pt 1 f z = 0 → D.Gh z = 0 → z ∈ Submodule.span ℂ (Set.range u) := by
  have H := filteredHyp f hF hS
  have G := threeGradings f hS
  have h0 : ∀ ζ : KerSlot f →₀ ℕ, (LetterMonomials.degree (fun l => threeWts f 0 (xLetter f l))
      (fun l => threeWts f 0 (cLetter l)) (fun z => threeWts f 0 (kerLetter f z)) (0, ζ) : ℂ) = 0 :=
    fun ζ => by rw [degree_zero_eq, kerDeg_zero, Nat.cast_zero]
  choose y hy hyQ hyB using fun ζ => H.exists_closed G (i₀ := 0) h0 (by simp) ζ
  have hB : ∀ (ζ : KerSlot f →₀ ℕ) (i : Fin 3), D.threeOps f S i (D.kerState f ζ - y ζ) =
      (kerDeg f i ζ : ℂ) • (D.kerState f ζ - y ζ) := fun ζ i => by
    have h1 := FilteredHyp.B_s G i ζ
    have h2 := hyB ζ i
    rw [degree_zero_eq] at h1 h2
    rw [map_sub, h1, h2, smul_sub]
  have hmem : ∀ ζ, D.kerState f ζ - y ζ ∈ D.hatSpan := fun ζ => by
    have h1 := D.shState_mem f hF (0, ζ)
    rw [shState, vec, sprod_zero, Module.End.one_apply] at h1
    exact Submodule.sub_mem _ h1 (Flt₃_le_hatSpan hF _ (hy ζ))
  have hsub : ∀ ζ, D.kerState f ζ - y ζ - D.kerState f ζ ∈ Flt W D.gen₃ rank₃ (shRank f (0, ζ)) :=
    fun ζ => by
      rw [sub_sub_cancel_left]
      exact Submodule.neg_mem _ (hy ζ)
  have hGh : ∀ ζ, D.Gh (D.kerState f ζ - y ζ) = 0 := fun ζ => by
    have h := hB ζ 0
    rw [kerDeg_zero, Nat.cast_zero, zero_smul] at h
    exact h
  refine ⟨fun ζ => D.kerState f ζ - y ζ, H.closed_li hsub, fun ζ => ⟨hmem ζ, hyQ ζ, hGh ζ, hB ζ 1,
    hB ζ 2⟩, fun z hz hP hg => ?_⟩
  obtain ⟨r, hr⟩ := mem_Flt₃ hF hz
  refine H.mem_span_closed G (i₀ := 0) (fun p => ?_) hsub hyQ hGh r z hr hg hP
  intro h
  have h1 : ((LetterMonomials.degree (fun l => threeWts f 0 (xLetter f l))
      (fun l => threeWts f 0 (cLetter l)) (fun z => threeWts f 0 (kerLetter f z)) p + 1 : ℕ) :
        ℂ) = 0 := by
    push_cast
    rw [h]
    simp
  exact absurd (Nat.cast_eq_zero.mp h1) (Nat.succ_ne_zero _)

end Data

end

end VOA.DSSln
