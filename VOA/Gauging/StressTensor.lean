/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DiagonalVirasoro
import VOA.Gauging.Closure
import VOA.Gauging.Space

/-!
# Stress tensors

A `StressTensor U c` is an even state of weight two whose residue is translation, whose next
product is the weight, and whose products with itself are those of a stress tensor of central
charge `c`. It turns the vertex superalgebra into a `SuperNearVOA`.

## Main definitions and results

* `Primary`: the products of a state with a primary field, and `Primary.comm`, the commutator of
  their modes.
* `StressTensor.nearVOA`: the resulting super near-VOA.
* `StressTensor.primary_of_weight_one`, `StressTensor.zeroMode_of_weight_one`: for a state of
  weight one everything is determined by its second product with the stress tensor.
* `StressTensor.ofPrimary`: it is enough to check that the fields of a generating set are primary.
* `StressTensor.tensor`: stress tensors of the two factors add, and so do the central charges.
-/

namespace VOA.AffineGeneral.Gauging

open Sl2SemiInfinite Sl2CosetConcrete
open scoped TensorProduct

noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {U : Space M} {W : Space N} {c d : ℂ}

/-- `a` is a primary field of weight `h` for the state `w`. -/
structure Primary (U : Space M) (w : M) (h : ℂ) (a : M) : Prop where
  zero : mode (U.va.Y w) 0 a = U.cov.T a
  one : mode (U.va.Y w) 1 a = h • a
  high : ∀ n : ℤ, 2 ≤ n → mode (U.va.Y w) n a = 0

namespace Primary

variable {w a : M} {h : ℂ} {p : ZMod 2}

/-- Commutator of a mode of `w` with a mode of a primary field. -/
theorem comm (ha : Primary U w h a) (hw : w ∈ U.va.parity 0) (hp : a ∈ U.va.parity p) (n m : ℤ)
    (x : M) : mode (U.va.Y w) n (mode (U.va.Y a) m x) =
      mode (U.va.Y a) m (mode (U.va.Y w) n x) +
        ((h - 1) * n - m) • mode (U.va.Y a) (n + m - 1) x := by
  have e := LinearMap.congr_fun (U.cov.mode_commutator_two hw hp ha.high n m) x
  rw [koszul_zero_left, one_smul, ha.zero, ha.one, map_smul, mode_smul, translation_mode,
    ← Int.cast_smul_eq_zsmul ℂ (-(n + m))] at e
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.smul_apply] at e
  rw [sub_eq_iff_eq_add'.mp e]
  congr 1
  push_cast
  module

/-- Second product of `w` with a bilinear in primary fields containing one derivative. -/
theorem two_bilinear {b : M} {k : ℂ} (ha : Primary U w h a) (hb : Primary U w k b)
    (hw : w ∈ U.va.parity 0) (hp : a ∈ U.va.parity p) :
    mode (U.va.Y w) 2 (mode (U.va.Y a) (-2) b) = (2 * h) • mode (U.va.Y a) (-1) b := by
  rw [ha.comm hw hp, hb.high 2 le_rfl, map_zero, zero_add]
  congr 1
  push_cast
  ring

/-- Third product of `w` with the same bilinear. -/
theorem three_bilinear {b : M} {k : ℂ} (ha : Primary U w h a) (hb : Primary U w k b)
    (hw : w ∈ U.va.parity 0) (hp : a ∈ U.va.parity p) :
    mode (U.va.Y w) 3 (mode (U.va.Y a) (-2) b) = (3 * h - 1) • mode (U.va.Y a) 0 b := by
  rw [ha.comm hw hp, hb.high 3 (by norm_num), map_zero, zero_add]
  congr 1
  push_cast
  ring

/-- The products in the other order, for either parity of the field. -/
theorem reverse (ha : Primary U w h a) (hw : w ∈ U.va.parity 0) (hp : a ∈ U.va.parity p) (n : ℤ)
    (hn : 0 ≤ n) :
    mode (U.va.Y a) n w = (n - 1 + h) • mode (U.va.Y a) (n - 2) U.va.vacuum := by
  have e := ha.comm hw hp (-1) n U.va.vacuum
  rw [(U.va.creation _).2 n hn, map_zero, (U.va.creation _).1, eq_comm, add_eq_zero_iff_eq_neg]
    at e
  rw [e, show -1 + n - 1 = n - 2 by ring, ← neg_smul]
  congr 1
  push_cast
  ring

/-- A field is primary if its products with `w` have the expected form. -/
theorem of_reverse (hw : w ∈ U.va.parity 0) (hp : a ∈ U.va.parity p)
    (h0 : mode (U.va.Y a) 0 w = (h - 1) • U.cov.T a) (h1 : mode (U.va.Y a) 1 w = h • a)
    (h2 : ∀ n : ℤ, 2 ≤ n → mode (U.va.Y a) n w = 0) : Primary U w h a := by
  have key (n : ℤ) (hn : 0 ≤ n) : mode (U.va.Y w) n a =
      ((h - 1) * (n - 1) + h) • mode (U.va.Y a) (n - 2) U.va.vacuum := by
    have e := LinearMap.congr_fun (U.cov.mode_commutator_two hp hw h2 (-1) n) U.va.vacuum
    rw [koszul_zero_right, one_smul, h0, h1, map_smul, mode_smul, translation_mode, map_smul,
      mode_smul, ← Int.cast_smul_eq_zsmul ℂ (-(-1 + n))] at e
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply] at e
    rw [(U.va.creation _).2 n hn, map_zero, (U.va.creation _).1, zero_sub,
      show -1 + n - 1 = n - 2 by ring] at e
    rw [← neg_neg (mode (U.va.Y w) n a), e]
    push_cast
    module
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · rw [key 0 le_rfl, translation_apply]
    norm_num
  · rw [key 1 zero_le_one, show (1 : ℤ) - 2 = -1 by norm_num, (U.va.creation _).1]
    norm_num
  · rw [key n (by omega), (U.va.creation _).2 _ (by omega), smul_zero]

/-- Primary fields of the first factor. -/
theorem tmul_vacuum (ha : Primary U w h a) {r : N} (hr : r ∈ W.va.parity 0) :
    Primary (U.tensor W) (w ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] r) h
      (a ⊗ₜ[ℂ] W.va.vacuum) where
  zero := by
    rw [tensor_mode_add _ hr, ha.zero, (W.va.creation _).2 0 le_rfl, TensorProduct.tmul_zero,
      add_zero, translation_apply, translation_apply]
    exact (tenY_left_unit U.va W.va _ _ _ _).symm
  one := by
    rw [tensor_mode_add _ hr, ha.one, (W.va.creation _).2 1 zero_le_one, TensorProduct.tmul_zero,
      add_zero, TensorProduct.smul_tmul']
  high n hn := by
    rw [tensor_mode_add _ hr, ha.high n hn, (W.va.creation _).2 n (by omega),
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

/-- Primary fields of the second factor. -/
theorem vacuum_tmul {r b : N} (hb : Primary W r h b) (hr : r ∈ W.va.parity 0) (w : M) :
    Primary (U.tensor W) (w ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] r) h
      (U.va.vacuum ⊗ₜ[ℂ] b) where
  zero := by
    rw [tensor_mode_add _ hr, hb.zero, (U.va.creation _).2 0 le_rfl, TensorProduct.zero_tmul,
      zero_add, translation_apply, translation_apply]
    exact (tenY_right_unit U.va W.va _ _ _).symm
  one := by
    rw [tensor_mode_add _ hr, hb.one, (U.va.creation _).2 1 zero_le_one, TensorProduct.zero_tmul,
      zero_add, TensorProduct.tmul_smul]
  high n hn := by
    rw [tensor_mode_add _ hr, hb.high n hn, (U.va.creation _).2 n (by omega),
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

end Primary

/-- A conformal vector, given by its products. -/
structure StressTensor (U : Space M) (c : ℂ) where
  /-- The state. -/
  vector : M
  even : vector ∈ U.va.parity 0
  weight : vector ∈ U.va.grading 2
  zero : ∀ x, mode (U.va.Y vector) 0 x = U.cov.T x
  one : ∀ h, ∀ x ∈ U.va.grading h, mode (U.va.Y vector) 1 x = h • x
  two : mode (U.va.Y vector) 2 vector = 0
  three : mode (U.va.Y vector) 3 vector = (c / 2) • U.va.vacuum

namespace StressTensor

theorem high (S : StressTensor U c) (n : ℤ) (hn : 4 ≤ n) :
    mode (U.va.Y S.vector) n S.vector = 0 := by
  have h := U.va.grading_mode _ S.weight _ S.weight n
  rwa [show (2 : ℂ) + 2 - (n : ℂ) - 1 = ((3 - n : ℤ) : ℂ) by push_cast; ring,
    U.pos.int _ (by omega), Submodule.mem_bot] at h

/-- The same state, with the central charge written differently. -/
def congr (S : StressTensor U c) {d : ℂ} (h : c = d) : StressTensor U d :=
  { S with three := by rw [S.three, h] }

@[simp] theorem congr_vector (S : StressTensor U c) {d : ℂ} (h : c = d) :
    (S.congr h).vector = S.vector := rfl

/-- Products of index at least three with a state of weight one vanish. -/
theorem high_of_weight_one (S : StressTensor U c) {a : M} (ha : a ∈ U.va.grading 1) (n : ℤ)
    (hn : 3 ≤ n) : mode (U.va.Y S.vector) n a = 0 := by
  have h := U.va.grading_mode _ S.weight _ ha n
  rwa [show (2 : ℂ) + 1 - (n : ℂ) - 1 = ((2 - n : ℤ) : ℂ) by push_cast; ring,
    U.pos.int _ (by omega), Submodule.mem_bot] at h

/-- A state of weight one is primary if its second product with the stress tensor vanishes. -/
theorem primary_of_weight_one (S : StressTensor U c) {a : M} (ha : a ∈ U.va.grading 1)
    (h : mode (U.va.Y S.vector) 2 a = 0) : Primary U S.vector 1 a where
  zero := S.zero a
  one := S.one 1 a ha
  high n hn := by
    rcases eq_or_lt_of_le hn with rfl | hn
    · exact h
    · exact S.high_of_weight_one ha n hn

/-- The zero mode of a state `a` of weight one on the stress tensor, `a₍₀₎S = -(S₍₂₎a)₍₋₃₎𝟙`. -/
theorem zeroMode_of_weight_one (S : StressTensor U c) {a : M} {p : ZMod 2}
    (ha : a ∈ U.va.grading 1) (hp : a ∈ U.va.parity p) :
    mode (U.va.Y a) 0 S.vector =
      -mode (U.va.Y (mode (U.va.Y S.vector) 2 a)) (-3) U.va.vacuum := by
  have e := LinearMap.congr_fun (U.cov.mode_commutator_bound S.even hp 3
    (fun j hj => S.high_of_weight_one ha j (by exact_mod_cast hj)) (-1) 0) U.va.vacuum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, LinearMap.sub_apply,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, zero_add, koszul_zero_left,
    one_smul] at e
  rw [(U.va.creation _).2 0 le_rfl, map_zero, (U.va.creation _).1, zero_sub] at e
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, S.zero, S.one 1 a ha, one_smul,
    translation_mode, sub_zero, add_zero] at e
  rw [← neg_neg (mode (U.va.Y a) 0 S.vector), e, neg_inj]
  norm_num [gBinom, Finset.prod_range_succ]

/-- The super near-VOA defined by a stress tensor. -/
def nearVOA (S : StressTensor U c) : SuperNearVOA M where
  __ := U.va
  conformalVector := S.vector
  conformal_mem := S.weight
  conformal_parity := S.even
  centralCharge := c
  virasoro := VacuumCurrents.virasoro_of_products U.va U.cov S.even (S.zero _)
    (S.one 2 _ S.weight) S.two S.three fun j hj => S.high j (by omega)
  L0_grading v hv := S.one _ v hv
  translation v := by
    rw [S.zero]
    exact Y_translation_of_zero_mode U.cov S.even (LinearMap.ext S.zero) v

@[simp] theorem nearVOA_toSuperVertexAlgebra (S : StressTensor U c) :
    S.nearVOA.toSuperVertexAlgebra = U.va := rfl

@[simp] theorem nearVOA_conformalVector (S : StressTensor U c) :
    S.nearVOA.conformalVector = S.vector := rfl

@[simp] theorem nearVOA_centralCharge (S : StressTensor U c) : S.nearVOA.centralCharge = c := rfl

/-- **Criterion.** If the fields of a generating set are primary for `w`, only the self-products
of `w` remain to be checked. -/
def ofPrimary {J : Type*} (gen : J → M) (wt : J → ℂ) (par : J → ZMod 2)
    (hp : ∀ j, gen j ∈ U.va.parity (par j)) (hg : ∀ j, gen j ∈ U.va.grading (wt j))
    (generated : ∀ S : Submodule ℂ M, U.va.vacuum ∈ S →
      (∀ j (n : ℤ), ∀ x ∈ S, mode (U.va.Y (gen j)) n x ∈ S) → S = ⊤)
    (w : M) (even : w ∈ U.va.parity 0) (weight : w ∈ U.va.grading 2)
    (prim : ∀ j, Primary U w (wt j) (gen j)) (two : mode (U.va.Y w) 2 w = 0)
    (three : mode (U.va.Y w) 3 w = (c / 2) • U.va.vacuum) : StressTensor U c where
  vector := w
  even := even
  weight := weight
  zero := by
    have h := generated (LinearMap.ker (mode (U.va.Y w) 0 - U.cov.T))
      (by rw [LinearMap.mem_ker, LinearMap.sub_apply, (U.va.creation _).2 0 le_rfl,
        U.cov.vacuum_zero, sub_zero])
      fun j n x hx => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx ⊢
        have ht := LinearMap.congr_fun (U.cov.covariant (gen j) (-n - 1)) x
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_eq_iff_eq_add',
          LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ] at ht
        rw [(prim j).comm even (hp j), hx, mode_apply (U.va.Y (gen j)) n, ht, zero_add,
          mode_apply (U.va.Y (gen j)) (n - 1), show -(n - 1) - 1 = -n - 1 + 1 by ring]
        congr 2
        push_cast
        ring
    intro x
    have hx : x ∈ LinearMap.ker (mode (U.va.Y w) 0 - U.cov.T) := h ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx
  one h x hx := by
    classical
    let := U.va.isInternal.chooseDecomposition
    let K (h : ℂ) := U.va.grading h ⊓ LinearMap.ker (mode (U.va.Y w) 1 - h • LinearMap.id)
    have hK {h : ℂ} {x : M} : x ∈ K h ↔ x ∈ U.va.grading h ∧ mode (U.va.Y w) 1 x = h • x := by
      rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      rfl
    have top := generated (⨆ h, K h)
      (Submodule.mem_iSup_of_mem 0 (hK.mpr ⟨U.va.vacuum_mem, by
        rw [(U.va.creation _).2 1 zero_le_one, zero_smul]⟩))
      fun j n x hx => by
        refine Submodule.iSup_induction _ (motive := fun x => mode (U.va.Y (gen j)) n x ∈ ⨆ h, K h)
          hx (fun h x hx => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
          fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy
        obtain ⟨hx, he⟩ := hK.mp hx
        refine Submodule.mem_iSup_of_mem _ (hK.mpr ⟨U.va.grading_mode _ (hg j) _ hx n, ?_⟩)
        rw [(prim j).comm even (hp j), he, map_smul, add_sub_cancel_left, ← add_smul]
        congr 1
        push_cast
        ring
    have key (y : M) : mode (U.va.Y w) 1 (homogProj U.va.grading h y) =
        h • homogProj U.va.grading h y := by
      refine Submodule.iSup_induction _ (motive := fun y => mode (U.va.Y w) 1
        (homogProj U.va.grading h y) = h • homogProj U.va.grading h y)
        (top ▸ Submodule.mem_top (x := y)) (fun g z hz => ?_)
        (by rw [map_zero, map_zero, smul_zero])
        fun y z hy hz => by rw [map_add, map_add, hy, hz, smul_add]
      obtain ⟨hz, he⟩ := hK.mp hz
      by_cases hgh : g = h
      · subst hgh
        rw [homogProj_of_mem U.va.grading hz, he]
      · rw [homogProj_of_mem_ne U.va.grading hgh hz, map_zero, smul_zero]
    have := key x
    rwa [homogProj_of_mem U.va.grading hx] at this
  two := two
  three := three

/-- Stress tensors of the two factors add. -/
def tensor (S : StressTensor U c) (R : StressTensor W d) :
    StressTensor (U.tensor W) (c + d) where
  vector := S.vector ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] R.vector
  even := Submodule.add_mem _
    (TensorVA.tmul_mem_tenParity U.va W.va S.even W.va.vacuum_parity)
    (TensorVA.tmul_mem_tenParity U.va W.va U.va.vacuum_parity R.even)
  weight := Submodule.add_mem _
    (by simpa only [add_zero] using! tmul_mem_tenGrading_add U.va W.va S.weight W.va.vacuum_mem)
    (by simpa only [zero_add] using! tmul_mem_tenGrading_add U.va W.va U.va.vacuum_mem R.weight)
  zero x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact ((map_add _ x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add _ x y).symm
    | tmul x y =>
      rw [tensor_mode_add _ R.even, S.zero, R.zero]
      rfl
  one h x hx := by
    refine TensorVA.tenGrading_induction U.va W.va (motive := fun x => mode ((U.tensor W).va.Y
      (S.vector ⊗ₜ[ℂ] W.va.vacuum + U.va.vacuum ⊗ₜ[ℂ] R.vector)) 1 x = h • x)
      (by rw [map_zero, smul_zero]) (fun x y hx hy => by rw [map_add, hx, hy, smul_add])
      (fun a x hx => by rw [map_smul, hx, smul_comm]) (fun a x hx y hy => ?_) hx
    rw [tensor_mode_add _ R.even, S.one a x hx, R.one _ y hy, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, ← add_smul, add_sub_cancel]
  two := by
    rw [map_add, tensor_mode_add _ R.even, tensor_mode_add _ R.even, S.two, R.two,
      (W.va.creation _).2 2 zero_le_two, (U.va.creation _).2 2 zero_le_two,
      TensorProduct.tmul_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      TensorProduct.zero_tmul, add_zero, add_zero]
  three := by
    rw [map_add, tensor_mode_add _ R.even, tensor_mode_add _ R.even, S.three, R.three,
      (W.va.creation _).2 3 zero_le_three, (U.va.creation _).2 3 zero_le_three,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add, add_div, add_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    rfl

end StressTensor

end
end VOA.AffineGeneral.Gauging
