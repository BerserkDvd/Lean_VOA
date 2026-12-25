/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.KoszulSlotsShift
import VOA.Examples.DSSlnTensorKoszul

/-!
# The Drinfeld–Sokolov complex with a shifted character

The differential of the principal Drinfeld–Sokolov reduction is the sum of the differential `Q₀` of
the zero character and of the zero modes of the ghosts `c` of the simple roots.  Here these zero
modes are replaced by the modes `f_r`, `r = 0, …, N − 2`, with natural numbers `f_r`:

  `Q = Q₀ + χ ∑_r c^{r,r+1}₍f_r₎`

(`Data.Qt`).  Its square is zero (`Qt_sq`).  Its anticommutators with the modes of the ghosts `b`
are those of the differential of the reduction after the spectral flow by an integral coweight
(`Qt_b_mode_flow`).  The first elimination goes through as for the reduction itself: the images of
the ghosts `b` change by scalars, so the cohomology is that of the span of the monomials in the
hatted currents of the lower triangular matrices and the ghosts `c` (`closed_decomp_t`,
`exact_hat_t`).

## Main declarations

* `DSSln.Data.Qt`, `Qt_zero_shift`, `Qt_zero_char`, **`Qt_sq`**.
* **`DSSln.Data.Qt_b_mode_flow`** — the comparison with the spectral flow.
* `DSSln.Data.slotUt`, `Qt_slotB`, `Qt_slotUt`, `hypt`.
* `DSSln.Data.Qt_mem_hatSpan`, **`closed_decomp_t`, `exact_hat_t`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)

noncomputable section

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  (D : Data W N ℓ) (χ : ℂ) (f : Fin N → ℕ)

/-! ## §1  The differential -/

/-- The part of the differential of the character: the modes `f_r` of the ghosts `c` of the simple
roots `(r, r + 1)`. -/
def Pt : End ℂ M := ∑ r, ∑ s, chi χ r s • mode (W.Y (D.c r s)) (f r)

/-- **The differential with a shifted character**: the differential of the zero character plus the
modes `f_r` of the ghosts `c` of the simple roots. -/
def Qt : End ℂ M := D.Q 0 + D.Pt χ f

theorem Qt_apply (y : M) :
    D.Qt χ f y = D.Q 0 y + ∑ r, ∑ s, chi χ r s • mode (W.Y (D.c r s)) (f r) y := by
  simp only [Qt, Pt, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]

/-- For the character with the modes zero this is the differential of the complex. -/
theorem Qt_zero_shift : D.Qt χ (fun _ => 0) = D.Q χ := by
  ext y
  rw [Qt_apply, Q, Q, D.q_eq χ, map_add, mode_add, LinearMap.add_apply, mode_Y_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mode_Y_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, mode_smul, LinearMap.smul_apply, Nat.cast_zero]

/-- Without the character this is the differential of the zero character. -/
theorem Qt_zero_char : D.Qt 0 f = D.Q 0 := by
  ext y
  rw [Qt_apply]
  simp only [chi_zero, zero_smul, Finset.sum_const_zero, add_zero]

/-- The differential of the zero character kills the ghosts `c` of the simple roots. -/
theorem Q_zero_c_simple {r s : Fin N} (h : s.val = r.val + 1) : D.Q 0 (D.c r s) = 0 := by
  rw [D.Q_c, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h1 : r < j
  · rw [D.c_of_not_lt (r := j) (s := s) (by rw [Fin.lt_def] at h1 ⊢; omega), map_zero]
  · rw [D.C_of_not_lt h1, LinearMap.zero_apply]

theorem chi_smul_Q_zero_c (r s : Fin N) : chi χ r s • D.Q 0 (D.c r s) = 0 := by
  rw [chi]
  split_ifs with h
  · rw [D.Q_zero_c_simple h, smul_zero]
  · rw [zero_smul]

/-- The differential of the zero character anticommutes with the part of the character. -/
theorem Q_zero_Pt (y : M) : D.Q 0 (D.Pt χ f y) = -D.Pt χ f (D.Q 0 y) := by
  simp only [Pt, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    D.Q_mode_odd 0 (D.c_odd _ _), smul_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have h : chi χ r s • mode (W.Y (D.Q 0 (D.c r s))) (f r) y = 0 := by
    rw [← LinearMap.smul_apply, ← mode_smul, ← map_smul, D.chi_smul_Q_zero_c, map_zero, mode_zero,
      LinearMap.zero_apply]
  rw [h, zero_sub]

/-- The sum of anticommuting operators has square zero. -/
theorem _root_.VOA.DSSln.sum_sq_eq_zero {ι : Type*} [Fintype ι] (A : ι → End ℂ M)
    (h : ∀ i j y, A i (A j y) = -A j (A i y)) (y : M) : ∑ i, A i (∑ j, A j y) = 0 := by
  refine eq_zero_of_eq_neg ?_
  simp only [map_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j y

theorem Pt_eq (y : M) : D.Pt χ f y =
    ∑ p : Fin N × Fin N, (chi χ p.1 p.2 • mode (W.Y (D.c p.1 p.2)) (f p.1)) y := by
  rw [Pt, Fintype.sum_prod_type]
  simp only [LinearMap.sum_apply]

theorem Pt_sq (y : M) : D.Pt χ f (D.Pt χ f y) = 0 := by
  rw [Pt_eq, Pt_eq]
  refine sum_sq_eq_zero (fun p : Fin N × Fin N => chi χ p.1 p.2 • mode (W.Y (D.c p.1 p.2)) (f p.1))
    (fun p q y => ?_) y
  simp only [LinearMap.smul_apply, map_smul]
  rw [D.anti_c_c, smul_neg, smul_neg, smul_comm]

/-- **The square of the differential vanishes.** -/
theorem Qt_sq : D.Qt χ f * D.Qt χ f = 0 := by
  ext y
  have h0 : D.Q 0 (D.Q 0 y) = 0 := DFunLike.congr_fun (D.Q_sq 0) y
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  simp only [Qt, LinearMap.add_apply, map_add, h0, D.Q_zero_Pt, D.Pt_sq]
  abel

/-! ## §2  The images of the ghosts `b` -/

/-- The part of the character on a mode of a ghost `b`. -/
theorem Pt_b_mode {i j : Fin N} (hij : i < j) (m : ℤ) (y : M) :
    D.Pt χ f (mode (W.Y (D.b i j)) m y) = (if (f i : ℤ) + m + 1 = 0 then chi χ i j else 0) • y -
      mode (W.Y (D.b i j)) m (D.Pt χ f y) := by
  have h1 : (∑ r, ∑ s, chi χ r s • if (f r : ℤ) + m + 1 = 0 ∧ r = i ∧ s = j ∧ r < s then y else 0) =
      (if (f i : ℤ) + m + 1 = 0 then chi χ i j else 0) • y := by
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · by_cases h : (f i : ℤ) + m + 1 = 0
      · rw [ite_eq_left ⟨h, rfl, rfl, hij⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h, smul_zero, zero_smul]
    · intro s _ hs
      rw [ite_eq_right (fun hh => hs hh.2.2.1), smul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
    · intro r _ hr
      exact Finset.sum_eq_zero fun s _ => by rw [ite_eq_right (fun hh => hr hh.2.1), smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [← h1]
  simp only [Pt, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, D.anti_c_b, smul_add,
    smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-- **The differential with a shifted character and the spectral flow.**  Let `μ` be an integral
coweight with `μ_{r+1} − μ_r = f_r`, and denote by `u'₍ₙ₎ = u₍ₙ₊μ_i−μ_j₎` the modes, after the
spectral flow by `μ`, of a state `u` with the charge of the matrix unit `E_ij`, for example of the
current `J_ij` and of the ghost `b_ij`.  The anticommutator of the differential with `b_ij'₍ₙ₎` is
`K_ij'₍ₙ₎ + χ_ij δ_{n,−1}`, `K_ij = Q₀ b_ij = J_ij + ⋯`.  For `f = 0` and `μ = 0` this is the
anticommutator of the differential of the complex with the modes of `b_ij`.  So in the modes of the
spectral flow the differential with the modes `f_r` in the character has the same anticommutators
with the ghosts `b` as the one without them.

Remark, not proved here: up to a shift of the ghost number, its cohomology is the Drinfeld–Sokolov
reduction of the spectral flow by `μ` of the vacuum module of the affine Lie algebra. -/
theorem Qt_b_mode_flow {μ : Fin N → ℤ} (hμ : ∀ r s : Fin N, s.val = r.val + 1 → μ s - μ r = f r)
    {i j : Fin N} (hij : i < j) (n : ℤ) (y : M) :
    D.Qt χ f (mode (W.Y (D.b i j)) (n + (μ i - μ j)) y) =
      mode (W.Y (D.Q 0 (D.b i j))) (n + (μ i - μ j)) y + (if n = -1 then chi χ i j else 0) • y -
        mode (W.Y (D.b i j)) (n + (μ i - μ j)) (D.Qt χ f y) := by
  have h : (if (f i : ℤ) + (n + (μ i - μ j)) + 1 = 0 then chi χ i j else 0) =
      if n = -1 then chi χ i j else 0 := by
    by_cases hs : j.val = i.val + 1
    · have h1 := hμ i j hs
      by_cases hn : n = -1
      · rw [ite_eq_left hn, ite_eq_left (by omega)]
      · rw [ite_eq_right hn, ite_eq_right (by omega)]
    · rw [chi, ite_eq_right hs, ite_self, ite_self]
  rw [Qt, LinearMap.add_apply, LinearMap.add_apply, map_add, D.Q_mode_odd 0 (D.b_odd i j),
    D.Pt_b_mode χ f hij, h]
  abel

/-- The scalar in the image of a ghost `b` under the differential. -/
def shiftScalar (l : Slot N) : ℂ :=
  if f (ofLex l).1.i = (ofLex l).2 then chi χ (ofLex l).1.i (ofLex l).1.j else 0

/-- The image of a creation mode of a ghost `b` under the differential: the creation mode of the
hatted current plus a scalar. -/
def slotUt (l : Slot N) : End ℂ M :=
  D.slotUχ 0 l + shiftScalar χ f l • 1

theorem Pt_slotB (l : Slot N) (y : M) :
    D.Pt χ f (slotB W D.gen₁ l y) = shiftScalar χ f l • y - slotB W D.gen₁ l (D.Pt χ f y) := by
  refine (D.Pt_b_mode χ f (ofLex l).1.lt (-((ofLex l).2 : ℤ) - 1) y).trans ?_
  have h : (if (f (ofLex l).1.i : ℤ) + (-((ofLex l).2 : ℤ) - 1) + 1 = 0 then
      chi χ (ofLex l).1.i (ofLex l).1.j else 0) = shiftScalar χ f l := by
    rw [shiftScalar]
    by_cases h : f (ofLex l).1.i = (ofLex l).2
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [h]
  rfl

/-- The differential on a creation mode of a ghost `b`. -/
theorem Qt_slotB (l : Slot N) (y : M) :
    D.Qt χ f (slotB W D.gen₁ l y) = D.slotUt χ f l y - slotB W D.gen₁ l (D.Qt χ f y) := by
  simp only [Qt, slotUt, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
    D.slotB_commχ 0 l y, D.Pt_slotB χ f l y]
  abel

/-- The differential commutes with the images of the creation modes of the ghosts `b`. -/
theorem Qt_slotUt (l : Slot N) (y : M) :
    D.Qt χ f (D.slotUt χ f l y) = D.slotUt χ f l (D.Qt χ f y) := by
  have h1 := D.Qt_slotB χ f l y
  have h2 := congrArg (D.Qt χ f) h1
  have h3 : ∀ z, D.Qt χ f (D.Qt χ f z) = 0 := fun z => DFunLike.congr_fun (D.Qt_sq χ f) z
  rw [h3, map_sub, D.Qt_slotB χ f l (D.Qt χ f y), h3, map_zero, sub_zero] at h2
  exact sub_eq_zero.mp h2.symm

/-! ## §3  The first elimination -/

section Free

variable (hF : D.Free)

theorem slotUt_eq (l : Slot N) : D.slotUt χ f l =
    D.slotU l + (shiftScalar χ f l - if (ofLex l).2 = 0 then chi 1 (ofLex l).1.i (ofLex l).1.j
      else 0) • 1 := by
  have h : D.slotU l = D.slotUχ 0 l +
      (if (ofLex l).2 = 0 then chi 1 (ofLex l).1.i (ofLex l).1.j else 0) • 1 := by
    ext y
    rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, slotU, slotUχ, D.Q_one_b,
      ite_eq_left (ofLex l).1.lt, map_add, mode_add, LinearMap.add_apply, map_smul, mode_smul,
      LinearMap.smul_apply, vacuum_mode]
    congr 1
    by_cases h0 : (ofLex l).2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left h0]
    · rw [ite_eq_right (by omega), ite_eq_right h0, smul_zero, zero_smul]
  rw [h, slotUt]
  module

include hF in
/-- The differential preserves the span of the hatted monomials. -/
theorem Qt_mem_hatSpan {v : M} (hv : v ∈ D.hatSpan) : D.Qt χ f v ∈ D.hatSpan := by
  rw [Qt_apply]
  refine Submodule.add_mem _ (D.Q_zero_mem_hatSpan hF hv) (Submodule.sum_mem _ fun r _ =>
    Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (D.mode_mem_hatSpan hF
      (D.c_mem_hatSpan hF r s) hv _))

include hF in
/-- **The Koszul structure of the first elimination.** -/
theorem hypt : Hyp Rule.oddToEven (D.Qt χ f) (pairOp (D.slotUt χ f) (slotB W D.gen₁))
    (fun j : Idx₂ N => D.hatState j.1 j.2) where
  QQ := D.Qt_sq χ f
  G0 := pairOp_zero _ _
  QG l t y _ := pairOp_QG (D.Qt χ f) (D.Qt_slotUt χ f) (D.Qt_slotB χ f) l t y
  QS j := D.Qt_mem_hatSpan χ f hF (D.hatState_mem j.1 j.2)
  li := by
    have h : D.slotUt χ f = fun l => D.slotU l + (shiftScalar χ f l -
      if (ofLex l).2 = 0 then chi 1 (ofLex l).1.i (ofLex l).1.j else 0) • 1 :=
        funext (D.slotUt_eq χ f)
    rw [h]
    exact shift_linearIndependent _ _ _ _ (D.koszulBasis hF) (fun p => D.koszulBasis_apply hF p)

include hF in
theorem totalt_eq_top (x : M) :
    x ∈ total (pairOp (D.slotUt χ f) (slotB W D.gen₁)) (fun j : Idx₂ N => D.hatState j.1 j.2) := by
  have h : D.slotUt χ f = fun l => D.slotU l + (shiftScalar χ f l -
      if (ofLex l).2 = 0 then chi 1 (ofLex l).1.i (ofLex l).1.j else 0) • 1 :=
        funext (D.slotUt_eq χ f)
  have h2 := shift_span_eq_top D.slotU (slotB W D.gen₁) (fun l => shiftScalar χ f l -
    if (ofLex l).2 = 0 then chi 1 (ofLex l).1.i (ofLex l).1.j else 0)
    (fun j : Idx₂ N => D.hatState j.1 j.2) (D.koszulBasis hF) (fun p => D.koszulBasis_apply hF p)
  rw [total, h, h2]
  exact Submodule.mem_top

include hF in
/-- **Every closed vector is a closed vector of the span of the hatted monomials plus an exact
vector.** -/
theorem closed_decomp_t {z : M} (hz : D.Qt χ f z = 0) :
    ∃ w ∈ D.hatSpan, D.Qt χ f w = 0 ∧ ∃ y, z - w = D.Qt χ f y := by
  obtain ⟨w, hw, hQ, y, -, h⟩ := closed_decomp (D.hypt χ f hF) (D.totalt_eq_top χ f hF z) hz
  exact ⟨w, hw, hQ, y, h⟩

include hF in
/-- **An exact vector of the span of the hatted monomials** is the image of a vector of the span. -/
theorem exact_hat_t {w : M} (hw : w ∈ D.hatSpan) {y : M} (h : w = D.Qt χ f y) :
    ∃ t ∈ D.hatSpan, w = D.Qt χ f t := by
  obtain ⟨t, ht, e⟩ := exact_inert (D.hypt χ f hF) hw (D.totalt_eq_top χ f hF y) h
  exact ⟨t, ht, e⟩

end Free

end Data

end

end VOA.DSSln
