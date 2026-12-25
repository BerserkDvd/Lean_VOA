/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedAction
import VOA.Examples.LiProducts

/-!
# Products of states with the bottom vectors of an induced module

Let `I` be an induced module of the complex of `𝔰𝔩_N` (`Examples.DSSlnInduced`), `K` a state in the
span of the hatted monomials of the algebra and `f` a vector of the bottom.  The vector `R f K` is
the word `K` applied to `f`.  This file expresses it by the products `K₍ₙ₎f`: with the translation
`T₀` of the words, `T₀ (R f v) = R f (Tv)`,

  `∑_r (−1)^r T₀^{(r)} (K₍ᵣ₊ⱼ₋₁₎f) = R f K` for `j = 0`, and `= 0` for `j < 0`

(`Induced.symProp_of_mem`).  In other words the field of `K` on `f` is `e^{zT₀}` applied to a series
with the constant term `R f K` and terms of negative degree in `z`.  The proof is an induction on
the word `K`: the creation modes of the letters commute with the maps `R f`, and the other modes
take the bottom to the bottom (`Induced.Letter`).

The identity `∑_i s_i (∑_r (−1)^r t_r b_{r+i}) = ∑_l c_l b_l` for operators such as the divided
powers `t` of `T` and `s` of `T + h₍₋₁₎`, with a current `h`, and the coefficients `c` of the
exponential of the creation modes of `h` (`LiOp.sum_inversion`) is used with it in
`Examples.DSSlnReductionSpan`.

## Main declarations

* `TranslationCovariant.neg_one_divT`, `LiOp.sum_inversion`.
* `Induced.up`, `Induced.space_induction`, `Induced.space_ext` — operators on the words.
* `Induced.Letter`, `Induced.gen₂_letter`.
* `Induced.symA`, `Induced.SymProp`, `Induced.symProp_letter`, **`Induced.symProp_of_mem`**.
-/

/-! ## §1  Sequences and divided powers -/

namespace VOA.Sl2SemiInfinite.TranslationCovariant

open Module (End)
open Finset (range)

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperVertexAlgebra 𝒱}

/-- `a₍₋₁₎T^{(t)} = ∑_i (−1)^i T^{(t−i)} a₍₋ᵢ₋₁₎`. -/
theorem neg_one_divT (H : TranslationCovariant V) (t : ℕ) : ∀ a v : 𝒱,
    mode (V.Y a) (-1) (H.divT t v) =
      ∑ i ∈ range (t + 1), (-1 : ℂ) ^ i • H.divT (t - i) (mode (V.Y a) (-(i : ℤ) - 1) v) := by
  induction t with
  | zero =>
    intro a v
    rw [Finset.sum_range_one, H.divT_zero, pow_zero, one_smul, Nat.cast_zero, neg_zero, zero_sub,
      Module.End.one_apply, Module.End.one_apply]
  | succ t ih =>
    intro a v
    have hne : ((t : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
    refine smul_right_injective 𝒱 hne ?_
    change ((t : ℂ) + 1) • _ = ((t : ℂ) + 1) • _
    -- the commutator with the translation
    have h2 : ∀ (i : ℕ) (x : 𝒱), mode (V.Y (H.T a)) (-(i : ℤ) - 1) x =
        ((i : ℂ) + 1) • mode (V.Y a) (-((i + 1 : ℕ) : ℤ) - 1) x := fun i x => by
      rw [NPCalc.mode_Y_T, ← Int.cast_smul_eq_zsmul ℂ]
      push_cast
      rw [show -(-(i : ℂ) - 1) = (i : ℂ) + 1 by ring, show -(i : ℤ) - 1 - 1 = -((i : ℤ) + 1) - 1 by
        ring]
    have h1 : ((t : ℂ) + 1) • mode (V.Y a) (-1) (H.divT (t + 1) v) =
        H.T (mode (V.Y a) (-1) (H.divT t v)) - mode (V.Y (H.T a)) (-1) (H.divT t v) := by
      have h3 := LiOp.T_neg_mode (h := a) H 0 (H.divT t v)
      have h4 := h2 0 (H.divT t v)
      rw [Nat.cast_zero, neg_zero, zero_sub, Nat.cast_zero, zero_add] at h4
      rw [Nat.cast_zero, neg_zero, zero_sub, H.T_divT, map_smul, Nat.cast_zero,
        zero_add, ← h4] at h3
      exact eq_sub_of_add_eq h3.symm
    rw [h1, ih a v, ih (H.T a) v, map_sum, Finset.smul_sum]
    set x : ℕ → 𝒱 := fun i => H.divT (t + 1 - i) (mode (V.Y a) (-(i : ℤ) - 1) v) with hx
    have h5 : ∑ i ∈ range (t + 1), H.T ((-1 : ℂ) ^ i • H.divT (t - i)
        (mode (V.Y a) (-(i : ℤ) - 1) v)) =
        ∑ i ∈ range (t + 1 + 1), ((-1 : ℂ) ^ i * ((t : ℂ) + 1 - i)) • x i := by
      rw [Finset.sum_range_succ _ (t + 1), Nat.cast_succ, sub_self, mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_smul, H.T_divT, smul_smul, Nat.cast_sub hi', hx]
      simp only
      rw [show t + 1 - i = t - i + 1 by omega]
      congr 1
      ring
    have h6 : ∑ i ∈ range (t + 1), (-1 : ℂ) ^ i • H.divT (t - i)
        (mode (V.Y (H.T a)) (-(i : ℤ) - 1) v) =
        ∑ i ∈ range (t + 1 + 1), (-((-1 : ℂ) ^ i * (i : ℂ))) • x i := by
      rw [Finset.sum_range_succ' _ (t + 1), Nat.cast_zero, mul_zero, neg_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2, map_smul, smul_smul, hx]
      simp only
      rw [show t + 1 - (i + 1) = t - i by omega]
      congr 1
      push_cast
      ring
    rw [h5, h6, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, smul_smul]
    congr 1
    ring

end VOA.Sl2SemiInfinite.TranslationCovariant

namespace VOA.LiOp

open Sl2SemiInfinite
open Module (End)
open Finset (range)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **Inversion of a product with an exponential.**  Let `t_l`, `s_l`, `c_l` be operators with
`∑_j (−1)^j t_{l−j}t_j = δ_{l,0} p` and `s_k = ∑_l c_l t_{k−l}`, like the divided powers of `T` and
of `T + h₍₋₁₎` and the coefficients of the exponential of the creation modes of `h`.  Then for a
sequence `b` that is zero from `R` on,  `∑_i s_i (∑_r (−1)^r t_r b_{r+i}) = ∑_l c_l b_l`. -/
theorem sum_inversion {t s c : ℕ → End ℂ M} {p : End ℂ M}
    (h1 : ∀ (l : ℕ) (x : M), ∑ j ∈ range (l + 1), (-1 : ℂ) ^ j • t (l - j) (t j x) =
      if l = 0 then p x else 0)
    (h2 : ∀ (k : ℕ) (x : M), s k x = ∑ l ∈ range (k + 1), c l (t (k - l) x)) {b : ℕ → M} {R : ℕ}
    (hb : ∀ k : ℕ, R ≤ k → b k = 0) (hp : ∀ k, p (b k) = b k) :
    ∑ i ∈ range R, s i (∑ r ∈ range R, (-1 : ℂ) ^ r • t r (b (r + i))) =
      ∑ l ∈ range R, c l (b l) := by
  rcases R with _ | R
  · simp
  have h3 : ∀ i ∈ range (R + 1), s i (∑ r ∈ range (R + 1), (-1 : ℂ) ^ r • t r (b (r + i))) =
      ∑ l ∈ range (i + 1), c l (t (i - l) (∑ r ∈ range (R + 1), (-1 : ℂ) ^ r • t r (b (r + i)))) :=
    fun i _ => h2 i _
  rw [Finset.sum_congr rfl h3]
  -- exchange the sums
  rw [Finset.sum_comm' (t' := range (R + 1)) (s' := fun l => (range (R + 1)).filter fun i => l ≤ i)
    (fun i l => by simp only [Finset.mem_range, Finset.mem_filter]; omega)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← map_sum]
  congr 1
  -- the inner sum over `u = i − l`
  have h4 : ∑ i ∈ (range (R + 1)).filter (fun i => l ≤ i),
      t (i - l) (∑ r ∈ range (R + 1), (-1 : ℂ) ^ r • t r (b (r + i))) =
      ∑ u ∈ range (R - l + 1), t u (∑ r ∈ range (R + 1), (-1 : ℂ) ^ r • t r (b (r + (u + l)))) := by
    symm
    refine Finset.sum_bij (fun u _ => u + l) (fun u hu => ?_) (fun u _ v _ h => by omega)
      (fun i hi => ?_) (fun u _ => by rw [Nat.add_sub_cancel])
    · have := Finset.mem_range.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      have := Finset.mem_range.mp hi1
      exact ⟨i - l, Finset.mem_range.mpr (by omega), by omega⟩
  have h5 : ∀ u ∈ range (R - l + 1),
      t u (∑ r ∈ range (R + 1), (-1 : ℂ) ^ r • t r (b (r + (u + l)))) =
        ∑ r ∈ range (R - l + 1), (-1 : ℂ) ^ r • t u (t r (b (u + r + l))) := by
    intro u _
    rw [map_sum]
    symm
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (Finset.sum_subset
      (Finset.range_mono (by omega)) fun r _ hr => ?_)
    · rw [map_smul, show u + r + l = r + (u + l) by omega]
    · have hr' := Finset.mem_range.not.mp hr
      rw [hb _ (by omega), map_zero, smul_zero, map_zero]
  rw [h4, Finset.sum_congr rfl h5, sum_square_eq (R - l)
    (fun u r => (-1 : ℂ) ^ r • t u (t r (b (u + r + l)))) (fun u r hur => by
      rw [hb _ (by omega), map_zero, map_zero, smul_zero])]
  have h6 : ∀ T ∈ range (R - l + 1), ∑ r ∈ range (T + 1),
      (-1 : ℂ) ^ r • t (T - r) (t r (b (T - r + r + l))) = if T = 0 then b l else 0 := by
    intro T _
    refine (Finset.sum_congr rfl fun r hr => ?_).trans ((h1 T (b (T + l))).trans ?_)
    · rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    · by_cases hT : T = 0
      · rw [ite_eq_left hT, ite_eq_left hT, hT, zero_add, hp]
      · rw [ite_eq_right hT, ite_eq_right hT]
  rw [Finset.sum_congr rfl h6, Finset.sum_ite_eq' (range (R - l + 1)) 0, ite_eq_left
    (Finset.mem_range.mpr (Nat.succ_pos _))]

end VOA.LiOp

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)
open scoped TensorProduct
open Finset (range)

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §2  Operators on the words -/

/-- The operator `R f v ↦ R f (A v)` on the complex of the module, for an operator `A` on the
complex of the algebra. -/
def up (A : End ℂ M₀) : End ℂ M :=
  TensorProduct.lift I.R ∘ₗ A.lTensor E ∘ₗ
    ((TensorProduct.lift I.R).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr I.R_injective)).choose

theorem up_R (A : End ℂ M₀) (f : E) (v : M₀) : I.up A (I.R f v) = I.R f (A v) := by
  have h := LinearMap.congr_fun ((TensorProduct.lift I.R).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr I.R_injective)).choose_spec (f ⊗ₜ v)
  rw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.id_apply] at h
  rw [up, LinearMap.comp_apply, LinearMap.comp_apply, h, LinearMap.lTensor_tmul,
    TensorProduct.lift.tmul]

/-- Induction on the vectors of the complex. -/
theorem space_induction {C : M → Prop} (hadd : ∀ x y, C x → C y → C (x + y))
    (hR : ∀ f v, C (I.R f v)) {y : M} (hy : y ∈ I.space) : C y := by
  obtain ⟨z, rfl⟩ := hy
  induction z with
  | tmul f v => rw [TensorProduct.lift.tmul]; exact hR f v
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

theorem up_mem_space (A : End ℂ M₀) {y : M} (hy : y ∈ I.space) : I.up A y ∈ I.space := by
  refine I.space_induction (C := fun y => I.up A y ∈ I.space) ?_ ?_ hy
  · exact fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy
  · exact fun f v => by rw [up_R]; exact I.R_mem_space f _

/-- Identities between linear maps on the complex may be checked on the vectors `R f v`. -/
theorem space_ext {X : Type*} [AddCommGroup X] [Module ℂ X] {A B : M →ₗ[ℂ] X}
    (h : ∀ f v, A (I.R f v) = B (I.R f v)) {y : M} (hy : y ∈ I.space) : A y = B y :=
  I.space_induction (C := fun y => A y = B y)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy]) h hy

/-! ## §3  Letters -/

/-- **A letter**: a state of a parity whose creation modes commute with the maps `R f`, and whose
other modes take the bottom to the bottom. -/
structure Letter (a : M₀) (p : ZMod 2) : Prop where
  parity : a ∈ W₀.parity p
  creation : ∀ (f : E) (i : ℕ) (v : M₀), I.R f (mode (W₀.Y a) (-(i : ℤ) - 1) v) =
    mode (W.Y (I.ι a)) (-(i : ℤ) - 1) (I.R f v)
  bottom : ∀ (f : E) (i : ℕ), ∃ f' : E, mode (W.Y (I.ι a)) i (I.bot f) = I.bot f'

variable {I}

theorem Letter.smul {a : M₀} {p : ZMod 2} (h : I.Letter a p) (c : ℂ) : I.Letter (c • a) p where
  parity := Submodule.smul_mem _ c h.parity
  creation f i v := by
    rw [map_smul, mode_smul, LinearMap.smul_apply, map_smul, h.creation, map_smul, map_smul,
      mode_smul, LinearMap.smul_apply]
  bottom f i := by
    obtain ⟨f', hf'⟩ := h.bottom f i
    refine ⟨c • f', ?_⟩
    rw [map_smul, map_smul, mode_smul, LinearMap.smul_apply, hf', bot, bot, map_smul,
      LinearMap.smul_apply]

/-- The translate of a letter is a letter. -/
theorem Letter.T {a : M₀} {p : ZMod 2} (h : I.Letter a p) : I.Letter (D₀.H.T a) p where
  parity := D₀.H.T_mem_parity h.parity
  creation f i v := by
    have h1 := h.creation f (i + 1) v
    push_cast at h1
    rw [I.ι_T, NPCalc.mode_Y_T, NPCalc.mode_Y_T, map_zsmul,
      show -(i : ℤ) - 1 - 1 = -((i : ℤ) + 1) - 1 by ring, h1]
  bottom f i := by
    rcases i with _ | i
    · refine ⟨0, ?_⟩
      rw [I.ι_T, NPCalc.mode_Y_T, Nat.cast_zero, neg_zero, zero_smul, bot, map_zero,
        LinearMap.zero_apply]
    · obtain ⟨f', hf'⟩ := h.bottom f i
      refine ⟨(-((i + 1 : ℕ) : ℤ)) • f', ?_⟩
      rw [I.ι_T, NPCalc.mode_Y_T, show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by push_cast; ring, hf', bot,
        bot, map_zsmul]
      rfl

theorem Letter.divT {a : M₀} {p : ZMod 2} (h : I.Letter a p) (i : ℕ) :
    I.Letter (D₀.H.divT i a) p := by
  have h1 : I.Letter ((D₀.H.T ^ i) a) p := by
    induction i with
    | zero => exact h
    | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact ih.T
  exact h1.smul _

variable (I)

/-- The values of the zero modes of the hatted generators on the bottom. -/
theorem gen₂_bot (s : Sp N) (f : E) (i : ℕ) :
    ∃ f' : E, mode (W.Y (D.gen₂ s)) i (I.bot f) = I.bot f' := by
  have hhd : ∀ p m : ℕ, ∃ f' : E, mode (W.Y (hd D.Jhat p m)) i (I.bot f) = I.bot f' := fun p m => by
    rw [mode_hd]
    simp only [I.Jhat_bot]
    by_cases hi : i = 0
    · refine ⟨hd (fun r s => I.e r s f) p m, ?_⟩
      simp only [hi, ite_true]
      simp only [hd, bot, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · rfl
      · rw [map_zero, LinearMap.zero_apply]
    · refine ⟨0, ?_⟩
      simp only [hi, ite_false, hd, bot, ite_self, Finset.sum_const_zero, map_zero,
        LinearMap.zero_apply]
  have h0 : ∃ f' : E, (0 : M) = I.bot f' := ⟨0, by rw [bot, map_zero, LinearMap.zero_apply]⟩
  cases s with
  | e γ => exact (by simpa [gen₂] using h0)
  | b γ => exact (by simpa [gen₂] using h0)
  | x γ => exact hhd _ _
  | c γ =>
    change ∃ f' : E, mode (W.Y (D.c _ _)) _ _ = _
    rw [I.c_bot]
    exact h0
  | p d => exact hhd _ _

/-- **The hatted generators are letters.** -/
theorem gen₂_letter (hF : D₀.Free) (s : Sp N) : ∃ p, I.Letter (D₀.gen₂ s) p := by
  have G := D₀.gens₂ hF.trace
  refine ⟨G.par s, G.g_par s, fun f i v => ?_, fun f i => ?_⟩
  · have h := I.R_op f (s, i) v
    rwa [op, op, ← I.ι_gen₂] at h
  · rw [I.ι_gen₂]
    exact I.gen₂_bot s f i

/-! ## §4  The products with a bottom vector -/

/-- The combination `∑_r (−1)^r T₀^{(r)} K₍ᵣ₊ⱼ₋₁₎f` of the modes of a state `K` on a bottom vector,
where `T₀` is the translation of the words. -/
def symA (K : M₀) (f : E) (R : ℕ) (j : ℤ) : M :=
  ∑ r ∈ range R, (-1 : ℂ) ^ r • I.up (D₀.H.divT r) (mode (W.Y (I.ι K)) (r + j - 1) (I.bot f))

variable {I} in
/-- A creation mode of a letter through the translation of the words. -/
theorem Letter.neg_one_up {a : M₀} {p : ZMod 2} (h : I.Letter a p) (t : ℕ) {y : M}
    (hy : y ∈ I.space) : mode (W.Y (I.ι a)) (-1) (I.up (D₀.H.divT t) y) =
      ∑ i ∈ range (t + 1), (-1 : ℂ) ^ i •
        I.up (D₀.H.divT (t - i)) (mode (W.Y (I.ι a)) (-(i : ℤ) - 1) y) := by
  refine I.space_ext (A := mode (W.Y (I.ι a)) (-1) ∘ₗ I.up (D₀.H.divT t))
    (B := ∑ i ∈ range (t + 1), (-1 : ℂ) ^ i •
      (I.up (D₀.H.divT (t - i)) ∘ₗ mode (W.Y (I.ι a)) (-(i : ℤ) - 1))) (fun f v => ?_)
        hy |>.trans ?_
  · rw [LinearMap.comp_apply, up_R]
    have h1 := h.creation f 0 (D₀.H.divT t v)
    rw [Nat.cast_zero, neg_zero, zero_sub] at h1
    rw [← h1, D₀.H.neg_one_divT, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, ← h.creation, up_R, map_smul]
  · rw [LinearMap.sum_apply]
    rfl

/-- **The property of the states** `K` that is proved by induction on the words: the products with
every bottom vector `f` vanish from an index `B` on, and
`∑_r (−1)^r T₀^{(r)} K₍ᵣ₊ⱼ₋₁₎f = δ_{j,0} R f K` for `j ≤ 0`. -/
def SymProp (K : M₀) : Prop :=
  ∀ f : E, ∃ B : ℕ, (∀ n : ℤ, (B : ℤ) ≤ n → mode (W.Y (I.ι K)) n (I.bot f) = 0) ∧
    ∀ j : ℤ, j ≤ 0 → ∀ R : ℕ, (B : ℤ) + 1 - j ≤ R → I.symA K f R j = if j = 0 then I.R f K else 0

theorem symProp_vacuum : I.SymProp W₀.vacuum := by
  intro f
  refine ⟨0, fun n hn => ?_, fun j hj R hR => ?_⟩
  · rw [I.ι_vacuum, vacuum_mode, ite_eq_right (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    have h1 : ∀ r ∈ range R, (-1 : ℂ) ^ r • I.up (D₀.H.divT r)
        (mode (W.Y (I.ι W₀.vacuum)) (r + -(m : ℤ) - 1) (I.bot f)) =
          if r = m then (-1 : ℂ) ^ m • I.R f (D₀.H.divT m W₀.vacuum) else 0 := by
      intro r _
      rw [I.ι_vacuum, vacuum_mode]
      by_cases hr : r = m
      · subst hr
        rw [ite_eq_left (by omega), ite_eq_left rfl, bot, up_R]
      · rw [ite_eq_right (by omega), ite_eq_right hr, map_zero, smul_zero]
    rw [symA, Finset.sum_congr rfl h1, Finset.sum_ite_eq' (range R) m, ite_eq_left
      (Finset.mem_range.mpr (by omega))]
    by_cases hm : m = 0
    · subst hm
      rw [pow_zero, one_smul, D₀.H.divT_zero, Module.End.one_apply, ite_eq_left (by simp)]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have h2 : D₀.H.divT (m + 1) W₀.vacuum = 0 := by
        rw [TranslationCovariant.divT, LinearMap.smul_apply, pow_succ, Module.End.mul_apply,
          D₀.H.vacuum_zero, map_zero, smul_zero]
      rw [h2, map_zero, smul_zero, ite_eq_right (by omega)]

theorem symProp_add {K K' : M₀} (h : I.SymProp K) (h' : I.SymProp K') : I.SymProp (K + K') := by
  intro f
  obtain ⟨B, h1, h2⟩ := h f
  obtain ⟨B', h1', h2'⟩ := h' f
  refine ⟨max B B', fun n hn => ?_, fun j hj R hR => ?_⟩
  · rw [map_add, map_add, mode_add, LinearMap.add_apply, h1 n (by omega),
    h1' n (by omega), add_zero]
  · have h3 : I.symA (K + K') f R j = I.symA K f R j + I.symA K' f R j := by
      simp only [symA, map_add, mode_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]
    rw [h3, h2 j hj R (by omega), h2' j hj R (by omega), map_add]
    split_ifs <;> simp

theorem symProp_smul (c : ℂ) {K : M₀} (h : I.SymProp K) : I.SymProp (c • K) := by
  intro f
  obtain ⟨B, h1, h2⟩ := h f
  refine ⟨B, fun n hn => ?_, fun j hj R hR => ?_⟩
  · rw [map_smul, map_smul, mode_smul, LinearMap.smul_apply, h1 n hn, smul_zero]
  · have h3 : I.symA (c • K) f R j = c • I.symA K f R j := by
      simp only [symA, map_smul, mode_smul, LinearMap.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _
    rw [h3, h2 j hj R hR, map_smul]
    split_ifs <;> simp

variable (hF : D₀.Free)

include hF

variable {I} in
/-- **The induction step**: the product of a letter with a state that has the property. -/
theorem symProp_letter {a : M₀} {p : ZMod 2} (ha : I.Letter a p) {K : M₀} {q : ZMod 2}
    (hK : K ∈ W₀.parity q) (h : I.SymProp K) : I.SymProp (mode (W₀.Y a) (-1) K) := by
  intro f
  choose φ hφ using ha.bottom f
  obtain ⟨N₀, hN₀⟩ := W.regularity (I.ι a) (I.bot f)
  set L := N₀.toNat with hL
  have hL' : ∀ i : ℕ, L ≤ i → mode (W.Y (I.ι a)) i (I.bot f) = 0 := fun i hi => hN₀ i (by omega)
  obtain ⟨B₀, hB₀, hA₀⟩ := h f
  choose B' hB' hA' using fun i => h (φ i)
  have hsup : ∀ i < L, B' i ≤ (range L).sup B' := fun i hi =>
    Finset.le_sup (Finset.mem_range.mpr hi)
  -- the modes of the product
  have key : ∀ (n : ℤ) (R : ℕ), (B₀ : ℤ) ≤ n + R →
      mode (W.Y (I.ι (mode (W₀.Y a) (-1) K))) n (I.bot f) =
        ∑ i ∈ range R, mode (W.Y (I.ι a)) (-1 - i) (mode (W.Y (I.ι K)) (n + i) (I.bot f)) +
          koszul p q • ∑ i ∈ range L, mode (W.Y (I.ι K)) (n - 1 - i) (I.bot (φ i)) := by
    intro n R hR
    rw [I.ι_mode, NPCalc.nprod_apply D.H (I.ι_parity _ _ ha.parity) (I.ι_parity _ _ hK) n _ R L
      (fun i hi => hB₀ _ (by omega)) hL']
    simp only [hφ]
  refine ⟨B₀ + (range L).sup B' + L + 1, fun n hn => ?_, fun j hj R hR => ?_⟩
  · push_cast at hn
    rw [key n 0 (by push_cast; omega), Finset.sum_range_zero, zero_add,
      Finset.sum_eq_zero fun i hi => hB' i _ ?_, smul_zero]
    have h1 := hsup i (Finset.mem_range.mp hi)
    have h2 := Finset.mem_range.mp hi
    omega
  push_cast at hR
  -- the two parts of the sum
  have h1 : I.symA (mode (W₀.Y a) (-1) K) f R j =
      ∑ r ∈ range R, ∑ i ∈ range R, (-1 : ℂ) ^ r • I.up (D₀.H.divT r)
        (mode (W.Y (I.ι a)) (-1 - i) (mode (W.Y (I.ι K)) ((r + i : ℕ) + j - 1) (I.bot f))) +
        koszul p q • ∑ i ∈ range L, I.symA K (φ i) R (j - 1 - i) := by
    simp only [symA]
    rw [Finset.sum_comm (s := range L), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [key (r + j - 1) R (by omega), map_add, map_smul, map_sum, map_sum, smul_add,
      Finset.smul_sum, smul_comm _ (koszul p q), Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (r : ℤ) + j - 1 + i = ((r + i : ℕ) : ℤ) + j - 1 by push_cast; ring]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (r : ℤ) + j - 1 - 1 - i = r + (j - 1 - i) - 1 by ring]
  have h2 : ∑ i ∈ range L, I.symA K (φ i) R (j - 1 - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have h3 := hsup i (Finset.mem_range.mp hi)
    have h4 := Finset.mem_range.mp hi
    rw [hA' i (j - 1 - i) (by omega) R (by omega), ite_eq_right (by omega)]
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  rw [h1, h2, smul_zero, add_zero, LiOp.sum_square_eq R (fun r i => (-1 : ℂ) ^ r •
    I.up (D₀.H.divT r) (mode (W.Y (I.ι a)) (-1 - i)
      (mode (W.Y (I.ι K)) ((r + i : ℕ) + j - 1) (I.bot f)))) (fun r i hri => by
    rw [hB₀ _ (by push_cast at hR ⊢; omega), map_zero, map_zero, smul_zero])]
  have h3 : ∀ T ∈ range (R + 1), ∑ i ∈ range (T + 1), (-1 : ℂ) ^ (T - i) •
      I.up (D₀.H.divT (T - i)) (mode (W.Y (I.ι a)) (-1 - i)
        (mode (W.Y (I.ι K)) ((T - i + i : ℕ) + j - 1) (I.bot f))) =
      mode (W.Y (I.ι a)) (-1) ((-1 : ℂ) ^ T • I.up (D₀.H.divT T)
        (mode (W.Y (I.ι K)) (T + j - 1) (I.bot f))) := by
    intro T _
    have hsp : mode (W.Y (I.ι K)) (T + j - 1) (I.bot f) ∈ I.space :=
      I.mode_mem_space hF K _ (I.R_mem_space f _)
    rw [map_smul, ha.neg_one_up T hsp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_add_cancel hi', smul_smul, show (-1 : ℤ) - i = -(i : ℤ) - 1 by ring]
    congr 1
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hi'
    rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow]
    norm_num
  rw [Finset.sum_congr rfl h3, ← map_sum]
  change mode (W.Y (I.ι a)) (-1) (I.symA K f (R + 1) j) = _
  rw [hA₀ j hj (R + 1) (by omega)]
  split_ifs
  · have h4 := ha.creation f 0 K
    rw [Nat.cast_zero, neg_zero, zero_sub] at h4
    exact h4.symm
  · rw [map_zero]

/-- **The words in the hatted generators have the property.** -/
theorem symProp_st (w : List (Sp N × ℕ)) :
    I.SymProp (st W₀ D₀.gen₂ w) ∧ ∃ q, st W₀ D₀.gen₂ w ∈ W₀.parity q := by
  induction w with
  | nil => exact ⟨I.symProp_vacuum, 0, W₀.vacuum_parity⟩
  | cons x w ih =>
    obtain ⟨h1, q, hq⟩ := ih
    obtain ⟨p, hp⟩ := I.gen₂_letter hF x.1
    have h2 : op W₀ D₀.gen₂ x (st W₀ D₀.gen₂ w) =
        mode (W₀.Y (D₀.H.divT x.2 (D₀.gen₂ x.1))) (-1) (st W₀ D₀.gen₂ w) := by
      have h3 := D₀.H.mode_pow_T (D₀.gen₂ x.1) x.2 0 (st W₀ D₀.gen₂ w)
      rw [Nat.factorial_zero, Nat.cast_one, one_smul, Nat.zero_add, Nat.cast_zero, neg_zero,
        zero_sub] at h3
      rw [TranslationCovariant.divT, LinearMap.smul_apply, map_smul, mode_smul,
        LinearMap.smul_apply,
        h3, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr x.2.factorial_ne_zero), one_smul, op]
    rw [st_cons, h2]
    exact ⟨symProp_letter hF (hp.divT x.2) hq h1, _, W₀.parity_mode _ (hp.divT x.2).parity _ hq _⟩

/-- **The states of the span of the hatted monomials have the property.** -/
theorem symProp_of_mem {K : M₀} (hK : K ∈ D₀.hatSpan) : I.SymProp K := by
  have hK' := D₀.hatSpan_le_span_st hK
  clear hK
  induction hK' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, rfl⟩ := hz
    exact (I.symProp_st hF w).1
  | zero => exact (zero_smul ℂ W₀.vacuum) ▸ I.symProp_smul 0 I.symProp_vacuum
  | add a b _ _ ha hb => exact I.symProp_add ha hb
  | smul c a _ ha => exact I.symProp_smul c ha

end Data.Induced

end

end VOA.DSSln
