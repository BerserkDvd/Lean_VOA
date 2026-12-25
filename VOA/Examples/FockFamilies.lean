/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNDegenerate

/-!
# The dependence of the Fock modules on the parameter `α`

The bosons at level `α + 1` act on one fixed space, the polynomials in the creation modes.  On the
Fock module of momentum `(α + 1)ν`, for an integral weight `ν`, all matrix elements of all modes of
the states of `W_N` are rational functions of `α`, regular at `α = 0`.  This file proves it for the
**words** in the generators of `W_N` (`word`), which span `W_N` for every `α`
(`wSubmodule_le_span_word`).

A family of vectors of a given weight is *good* if its matrix elements are rational in `α`, regular
at `α = 0` (`GoodVec`); a family of operators is good if it takes good families of vectors to good
families (`GoodOp`).  A family of states has good modes if all its modes are good (`GoodModes`).
The families with good modes contain the currents and are closed under all products
(`GoodModes.product`), since the modes of a product are sums of products of modes whose number of
terms depends only on the weights.

## Main declarations

* `Miura.Param`, `Miura.Reg`, `Miura.GoodVec`, `Miura.GoodOp`, `Miura.GoodModes`.
* `GoodOp.of_const`, `GoodModes.product`, `goodModes_current_adjoint`, `goodModes_current_fock`.
* `Miura.genW`, `Miura.word`, `word_mem_wSubmodule`, `wSubmodule_le_span_word`,
  **`goodModes_word`**.
-/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  Rational functions of the parameter -/

/-- The noncritical parameters. -/
abbrev Param : Type := {α : ℂ // α + 1 ≠ 0}

/-- The parameter `α = 0`. -/
def zeroPar : Param := ⟨0, by norm_num⟩

theorem param_injective : Function.Injective fun a : Param => a.1 := Subtype.val_injective

/-- **The functions of the parameter that are rational in `α` and regular at `α = 0`.** -/
def Reg (f : Param → ℂ) : Prop := Specializes (fun a : Param => a.1) f (f zeroPar)

namespace Reg

theorem const (c : ℂ) : Reg fun _ => c := Specializes.const _ c

theorem alpha : Reg fun a => a.1 := Specializes.parameter _

variable {f g : Param → ℂ}

theorem add (hf : Reg f) (hg : Reg g) : Reg fun a => f a + g a := Specializes.add hf hg

theorem mul (hf : Reg f) (hg : Reg g) : Reg fun a => f a * g a := Specializes.mul hf hg

theorem kappa : Reg fun a => a.1 + 1 := alpha.add (const 1)

theorem kappa_inv : Reg fun a => (a.1 + 1)⁻¹ :=
  Specializes.inv kappa (by simp [zeroPar]) fun a => a.2

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Param → ℂ} (h : ∀ i ∈ s, Reg (f i)) :
    Reg fun a => ∑ i ∈ s, f i a := Specializes.sum s h

end Reg

/-! ## §2  Good families of vectors and operators -/

variable {N : ℕ}

/-- **A good family of vectors** of weight `d`: its matrix elements are rational in `α`, regular at
`α = 0`. -/
def GoodVec (d : ℤ) (y : Param → FockN N) : Prop :=
  (∀ a, y a ∈ gradingZN N d) ∧ ∀ b : FockN N →ₗ[ℂ] ℂ, Reg fun a => b (y a)

namespace GoodVec

variable {d : ℤ} {y z : Param → FockN N}

theorem const {x : FockN N} (hx : x ∈ gradingZN N d) : GoodVec d fun _ => x :=
  ⟨fun _ => hx, fun b => Reg.const (b x)⟩

theorem zero : GoodVec d fun _ => (0 : FockN N) := const (Submodule.zero_mem _)

theorem add (hy : GoodVec d y) (hz : GoodVec d z) : GoodVec d fun a => y a + z a :=
  ⟨fun a => Submodule.add_mem _ (hy.1 a) (hz.1 a), fun b => by
    simp only [map_add]
    exact (hy.2 b).add (hz.2 b)⟩

theorem smul {f : Param → ℂ} (hf : Reg f) (hy : GoodVec d y) : GoodVec d fun a => f a • y a :=
  ⟨fun a => Submodule.smul_mem _ _ (hy.1 a), fun b => by
    simp only [map_smul, smul_eq_mul]
    exact hf.mul (hy.2 b)⟩

theorem sum {ι : Type*} (s : Finset ι) {y : ι → Param → FockN N} (h : ∀ i ∈ s, GoodVec d (y i)) :
    GoodVec d fun a => ∑ i ∈ s, y i a :=
  ⟨fun a => Submodule.sum_mem _ fun i hi => (h i hi).1 a, fun b => by
    simp only [map_sum]
    exact Reg.sum s fun i hi => (h i hi).2 b⟩

theorem congr {d' : ℤ} (hy : GoodVec d y) (h : d = d') : GoodVec d' y := h ▸ hy

end GoodVec

/-- **A good family of operators** of degree `s`. -/
def GoodOp (s : ℤ) (T : Param → End ℂ (FockN N)) : Prop :=
  ∀ (d : ℤ) (y : Param → FockN N), GoodVec d y → GoodVec (d + s) fun a => T a (y a)

namespace GoodOp

variable {s s' : ℤ} {T T' : Param → End ℂ (FockN N)}

/-- It is enough to test a family of operators on constant vectors. -/
theorem of_const (h : ∀ (d : ℤ) (x : FockN N), x ∈ gradingZN N d → GoodVec (d + s) fun a => T a x) :
    GoodOp s T := by
  intro d y hy
  have := gradingZN_finrank N d
  let e := Module.finBasis ℂ (gradingZN N d)
  choose b hb using fun i => (e.coord i).exists_extend
  have h1 : ∀ a, T a (y a) = ∑ i, b i (y a) • T a (e i : FockN N) := by
    intro a
    have h2 : (y a : FockN N) = ∑ i, b i (y a) • (e i : FockN N) := by
      have h3 := congrArg Subtype.val (e.sum_repr ⟨y a, hy.1 a⟩)
      rw [Submodule.coe_sum] at h3
      refine h3.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      exact congrArg (· • (e i : FockN N)) (LinearMap.congr_fun (hb i) ⟨y a, hy.1 a⟩).symm
    conv_lhs => rw [h2, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  simp only [h1]
  exact GoodVec.sum _ fun i _ => (h d _ (e i).2).smul (hy.2 (b i))

theorem add (hT : GoodOp s T) (hT' : GoodOp s T') : GoodOp s fun a => T a + T' a :=
  fun d y hy => (hT d y hy).add (hT' d y hy)

theorem smul {f : Param → ℂ} (hf : Reg f) (hT : GoodOp s T) : GoodOp s fun a => f a • T a :=
  fun d y hy => (hT d y hy).smul hf

theorem zero : GoodOp s fun _ => (0 : End ℂ (FockN N)) := fun _ _ _ => GoodVec.zero

theorem sum {ι : Type*} (S : Finset ι) {T : ι → Param → End ℂ (FockN N)}
    (h : ∀ i ∈ S, GoodOp s (T i)) : GoodOp s fun a => ∑ i ∈ S, T i a := fun d y hy => by
  simp only [LinearMap.sum_apply]
  exact GoodVec.sum S fun i hi => h i hi d y hy

theorem congr (hT : GoodOp s T) (h : s = s') : GoodOp s' T := h ▸ hT

end GoodOp

/-! ## §3  Families of states with good modes -/

/-- **A family of states of weight `d` with good modes**, on a family of modules on the Fock
space. -/
def GoodModes (𝒜 : ∀ a : Param, WeakModule (ambient a.1 a.2 N) (FockN N)) (d : ℤ)
    (u : Param → FockN N) : Prop :=
  ∀ k : ℤ, GoodOp (d - k - 1) fun a => mode ((𝒜 a).YM (u a)) k

namespace GoodModes

variable {𝒜 : ∀ a : Param, WeakModule (ambient a.1 a.2 N) (FockN N)} {d e : ℤ}
  {u v : Param → FockN N}

theorem zero : GoodModes 𝒜 d fun _ => 0 := fun k => by
  simp only [map_zero, mode_zero]
  exact GoodOp.zero

theorem add (hu : GoodModes 𝒜 d u) (hv : GoodModes 𝒜 d v) : GoodModes 𝒜 d fun a => u a + v a :=
  fun k => by
    simp only [map_add, mode_add]
    exact (hu k).add (hv k)

theorem smul {f : Param → ℂ} (hf : Reg f) (hu : GoodModes 𝒜 d u) :
    GoodModes 𝒜 d fun a => f a • u a := fun k => by
  simp only [map_smul, mode_smul]
  exact (hu k).smul hf

theorem congr (hu : GoodModes 𝒜 d u) (h : d = e) : GoodModes 𝒜 e u := h ▸ hu

/-- The vacuum. -/
theorem one : GoodModes 𝒜 0 fun _ => 1 := by
  intro k
  have h1 : ∀ a, mode ((𝒜 a).YM (1 : FockN N)) k = if k = -1 then 1 else 0 := by
    intro a
    have h2 : (𝒜 a).YM (1 : FockN N) = 1 := (𝒜 a).vacuum_YM
    rw [h2, mode_one]
  simp only [h1]
  split_ifs with hk
  · subst hk
    exact fun d y hy => by simpa using hy
  · exact GoodOp.zero

/-- **The families with good modes are closed under all products.** -/
theorem product (hu : GoodModes 𝒜 d u) (hv : GoodModes 𝒜 e v) (ℓ : ℤ) :
    GoodModes 𝒜 (d + e - ℓ - 1) fun a => mode ((ambient a.1 a.2 N).Y (u a)) ℓ (v a) := by
  intro k c y hy
  -- beyond this bound the modes of the factors lower the weight below zero
  set I : ℕ := max (c + e - k).toNat (c + d).toNat with hI
  have hneg : ∀ {j : ℤ} {z : Param → FockN N}, GoodVec j z → j < 0 → ∀ a, z a = 0 := by
    intro j z hz hj a
    have h1 := hz.1 a
    rwa [gradingZN_of_neg hj, Submodule.mem_bot] at h1
  have h1 : ∀ a, mode ((𝒜 a).YM (mode ((ambient a.1 a.2 N).Y (u a)) ℓ (v a))) k (y a) =
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
        (mode ((𝒜 a).YM (u a)) (ℓ - i) (mode ((𝒜 a).YM (v a)) (k + i) (y a)) +
          (-negOnePow ℓ) • mode ((𝒜 a).YM (v a)) (ℓ + k - i) (mode ((𝒜 a).YM (u a)) i (y a))) := by
    intro a
    rw [(𝒜 a).product_mode_of_bound (u a) (v a) (y a) ℓ k I
      (fun i hi => hneg (hv (k + i) c y hy) (by omega) a)
      (fun i hi => hneg (hu i c y hy) (by omega) a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_smul, sub_eq_add_neg]
  simp only [h1]
  refine GoodVec.sum _ fun i _ => GoodVec.smul (Reg.const _) (GoodVec.add ?_ (GoodVec.smul
    (Reg.const _) ?_))
  · exact (hu (ℓ - i) _ _ (hv (k + i) c y hy)).congr (by ring)
  · exact (hv (ℓ + k - i) _ _ (hu i c y hy)).congr (by ring)

end GoodModes

/-! ## §4  The currents -/

/-- The modes of a boson at level `α + 1` are good. -/
theorem goodOp_oscN (c : Fin N) (k : ℤ) : GoodOp (-k) fun a => oscN N (a.1 + 1) c k := by
  refine GoodOp.of_const fun d x hx => ⟨fun a => ?_, fun b => ?_⟩
  · have h1 := (ambient a.1 a.2 N).grading_mode (X (0, c)) (mem_gradingZN_of_gradingWN
      (X_zero_mem_gradingWN N c)) x hx k
    rw [ambient_mode_X] at h1
    rwa [show ((1 : ℕ) : ℤ) + d - k - 1 = d + -k by push_cast; ring] at h1
  · rcases lt_trichotomy k 0 with hk | hk | hk
    · simp only [oscN_apply_neg N _ c hk]
      exact Reg.const _
    · subst hk
      simp only [oscN_zero, LinearMap.zero_apply, map_zero]
      exact Reg.const _
    · simp only [oscN_apply_pos N _ c hk, map_smul, smul_eq_mul]
      exact (Reg.const _).mul (Reg.kappa.mul (Reg.const _))

/-- **The currents have good modes** on the bosons themselves. -/
theorem goodModes_current_adjoint (θ : Fin N → ℂ) :
    GoodModes (fun a => adjointWeakModule (ambient a.1 a.2 N)) 1 fun _ => currentStateN N θ := by
  intro k
  have h1 : ∀ a : Param, mode ((adjointWeakModule (ambient a.1 a.2 N)).YM (currentStateN N θ)) k =
      ∑ c, θ c • oscN N (a.1 + 1) c k := fun a => mode_YN_currentStateN N (a.1 + 1) θ k
  simp only [h1]
  exact (GoodOp.sum _ fun c _ => (goodOp_oscN c k).smul (Reg.const _)).congr (by ring)

/-- **The currents have good modes** on the Fock modules of momentum `(α + 1)ν`. -/
theorem goodModes_current_fock (ν : Fin N → ℤ) (θ : Fin N → ℂ) :
    GoodModes (fun a => fock a.1 a.2 (momentum a.1 ν)) 1 fun _ => currentStateN N θ := by
  intro k
  have h1 : ∀ a : Param, mode ((fock a.1 a.2 (momentum a.1 ν)).YM (currentStateN N θ)) k =
      (∑ c, θ c • oscN N (a.1 + 1) c k) +
        ((a.1 + 1) * if k = 0 then ∑ c, θ c * ν c else 0) • (1 : End ℂ (FockN N)) := by
    intro a
    refine LinearMap.ext fun x => ?_
    rw [fock_currentStateN, fockCur_eq, LinearMap.add_apply]
    congr 1
    split_ifs
    · rw [LinearMap.smul_apply, Module.End.one_apply, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by rw [momentum]; ring
    · rw [mul_zero, zero_smul, LinearMap.zero_apply]
  simp only [h1]
  refine GoodOp.add ((GoodOp.sum _ fun c _ => (goodOp_oscN c k).smul (Reg.const _)).congr
    (by ring)) ?_
  by_cases hk : k = 0
  · subst hk
    refine GoodOp.smul (Reg.kappa.mul (Reg.const _)) fun d y hy => ?_
    simpa using hy
  · simp only [ite_eq_right hk, mul_zero, zero_smul]
    exact GoodOp.zero

/-! ## §5  The words in the generators of `W_N` -/

section Words

variable {𝒜 : ∀ a : Param, WeakModule (ambient a.1 a.2 N) (FockN N)}
  (hcur : ∀ θ : Fin N → ℂ, GoodModes 𝒜 1 fun _ => currentStateN N θ)

include hcur in
/-- The coefficients of the product over the bosons without their sum have good modes. -/
theorem goodModes_tseq (L : ℕ) : ∀ j : ℕ, j ≤ L →
    GoodModes 𝒜 ((L : ℤ) - j) fun a => MiuraStep.tseq (dN N) a.1 DSSln.ybos L j := by
  have hy : ∀ c, GoodModes 𝒜 1 fun _ => (DSSln.ybos c : FockN N) := by
    intro c
    rw [DSSln.ybos]
    split_ifs
    · exact hcur _
    · exact GoodModes.zero
  induction L with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [MiuraStep.tseq_zero, ite_true]
    exact GoodModes.one.congr (by simp)
  | succ L ih =>
    intro j hj
    by_cases hjL : j ≤ L
    · have h1 : GoodModes 𝒜 (((L + 1 : ℕ) : ℤ) - j) fun a =>
          (DSSln.ybos L : FockN N) * MiuraStep.tseq (dN N) a.1 DSSln.ybos L j := by
        have h2 := (hy L).product (ih j hjL) (-1)
        simp only [mode_ybos_neg_one] at h2
        exact h2.congr (by push_cast; ring)
      have h2 : GoodModes 𝒜 (((L + 1 : ℕ) : ℤ) - j) fun a =>
          dN N (MiuraStep.tseq (dN N) a.1 DSSln.ybos L j) := by
        have h3 := (ih j hjL).product GoodModes.one (-2)
        simp only [mode_neg_two_one] at h3
        exact h3.congr (by push_cast; ring)
      have h3 : GoodModes 𝒜 (((L + 1 : ℕ) : ℤ) - j) fun a =>
          (if j = 0 then 0 else MiuraStep.tseq (dN N) a.1 DSSln.ybos L (j - 1) : FockN N) := by
        split_ifs with h0
        · exact GoodModes.zero
        · exact (ih (j - 1) (by omega)).congr (by
            push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0)]
            ring)
      exact (h3.add h1).add (h2.smul Reg.alpha)
    · obtain rfl : j = L + 1 := by omega
      simp only [MiuraStep.tseq_self]
      exact GoodModes.one.congr (by ring)

end Words

/-- The generator of weight `d + 2` of `W_N`, `N = n + 2`, as a polynomial in the bosons without
their sum. -/
def genW (n : ℕ) (a : Param) (d : Fin (n + 1)) : FockN (n + 2) :=
  MiuraStep.tseq (dN (n + 2)) a.1 DSSln.ybos (n + 2) (n - d.val)

/-- **The words in the generators of `W_N`**: a letter `(d, m)` stands for the mode `−m−1` of the
generator of weight `d + 2`. -/
def word (n : ℕ) (a : Param) (w : List (Fin (n + 1) × ℕ)) : FockN (n + 2) :=
  CreationWord.state (DSSln.FV a.1 a.2 (n + 2)) (genW n a) w

/-- The weight of a word. -/
def wordWt {n : ℕ} (w : List (Fin (n + 1) × ℕ)) : ℕ := (w.map fun c => c.1.val + 2 + c.2).sum

/-- **The words have good modes**, for every family of modules on which the currents have good
modes. -/
theorem goodModes_word {n : ℕ} {𝒜 : ∀ a : Param, WeakModule (ambient a.1 a.2 (n + 2))
    (FockN (n + 2))}
    (hcur : ∀ θ : Fin (n + 2) → ℂ, GoodModes 𝒜 1 fun _ => currentStateN (n + 2) θ)
    (w : List (Fin (n + 1) × ℕ)) : GoodModes 𝒜 (wordWt w) fun a => word n a w := by
  induction w with
  | nil => exact GoodModes.one.congr (by simp [wordWt])
  | cons c w ih =>
    have h1 : GoodModes 𝒜 ((c.1.val : ℤ) + 2) fun a => genW n a c.1 :=
      (goodModes_tseq hcur (n + 2) (n - c.1.val) (by omega)).congr (by
        have := c.1.isLt
        push_cast [Nat.cast_sub (by omega : c.1.val ≤ n)]
        ring)
    refine (h1.product ih (-(c.2 : ℤ) - 1)).congr ?_
    simp only [wordWt, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- `W_N` is closed under all products. -/
theorem mode_mem_wSubmodule (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) {u v : FockN (n + 2)}
    (hu : u ∈ wSubmodule α hα (n + 2)) (hv : v ∈ wSubmodule α hα (n + 2)) (k : ℤ) :
    mode ((ambient α hα (n + 2)).Y u) k v ∈ wSubmodule α hα (n + 2) := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  let z := (wAlgebra α hα (n + 2) (by omega)).smul ⟨x, hx⟩ k ⟨y, hy⟩
  have h1 : (z : (subalgebra α hα (n + 2)).carrier) = (algebra α hα (n + 2)).smul x k y :=
    (wAlgebra_isVOAHom α hα (n + 2) (by omega)).map_smul ⟨x, hx⟩ k ⟨y, hy⟩
  refine ⟨z.1, z.2, ?_⟩
  change ((z : (subalgebra α hα (n + 2)).carrier) : FockN (n + 2)) = _
  rw [h1, algebra_coe_smul]
  rfl

theorem genW_mem_wSubmodule (n : ℕ) (a : Param) (d : Fin (n + 1)) :
    genW n a d ∈ wSubmodule a.1 a.2 (n + 2) := by
  obtain ⟨α, hα⟩ := a
  obtain ⟨ℓ, rfl, hℓ⟩ := DSSln.exists_level α hα n
  rw [DSSln.wSubmodule_eq_imS n ℓ hℓ]
  exact (DSSln.dsData n ℓ hℓ).tseq_ybos_mem_imS (DSSln.dsData_free n ℓ hℓ) hα (by omega)
    (by omega)

/-- The words are states of `W_N`. -/
theorem word_mem_wSubmodule (n : ℕ) (a : Param) (w : List (Fin (n + 1) × ℕ)) :
    word n a w ∈ wSubmodule a.1 a.2 (n + 2) := by
  induction w with
  | nil =>
    refine ⟨(wAlgebra a.1 a.2 (n + 2) (by omega)).vacuum.1,
      (wAlgebra a.1 a.2 (n + 2) (by omega)).vacuum.2, ?_⟩
    have h1 := (wAlgebra_isVOAHom a.1 a.2 (n + 2) (by omega)).map_vacuum
    exact congrArg Subtype.val h1
  | cons c w ih => exact mode_mem_wSubmodule a.1 a.2 n (genW_mem_wSubmodule n a c.1) ih _

/-- **The words span `W_N`.** -/
theorem wSubmodule_le_span_word (n : ℕ) (a : Param) :
    wSubmodule a.1 a.2 (n + 2) ≤ Submodule.span ℂ (Set.range (word n a)) := by
  obtain ⟨α, hα⟩ := a
  obtain ⟨ℓ, rfl, hℓ⟩ := DSSln.exists_level α hα n
  rw [DSSln.wSubmodule_eq_imS n ℓ hℓ, DSSln.Data.imS, Submodule.map_le_iff_le_comap,
    DSSln.Data.wSpan, Submodule.span_le]
  rintro _ ⟨ω, rfl⟩
  have h1 : (DSSln.dsData n ℓ hℓ).uGen (DSSln.dsData_free n ℓ hℓ) = genW n ⟨_, hα⟩ := by
    funext d
    rw [DSSln.Data.uGen, (DSSln.dsData n ℓ hℓ).miura_Wgen]
    rfl
  have h2 := (DSSln.dsData n ℓ hℓ).miura_wState (DSSln.dsData_free n ℓ hℓ) hα ω
  rw [h1] at h2
  exact Submodule.subset_span ⟨DSSln.wordOf ω, h2.symm⟩

end

end VOA.Miura
