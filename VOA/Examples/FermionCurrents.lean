/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.ComplexFermions
import VOA.Examples.PrimaryBilinear

/-!
# Level-one matrix currents from charged fermions

The simple pole of a fermion against a bilinear follows directly from CAR.
Reversing the mode commutator then gives the current action on each generator.
The double pole of two currents is the ordinary trace form.
-/

namespace VOA.ComplexFermion.Family
open AffineGeneral AffineGeneral.MatrixCurrent LieAlgebra.SpecialLinear
open Sl2SemiInfinite Sl2CosetConcrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : SuperVertexAlgebra V} (F : Family ι W)

local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "tr" => Matrix.trace

private theorem contract (i j k : ι) (a : Fin 2) (m : ℤ) (hm : 0 ≤ m) :
    mode (W.Y (F.gen k a)) m (mode (W.Y (F.ψ i)) (-1) (F.χ j)) =
    (if k = i ∧ a + 1 = 0 ∧ m = 0 then F.χ j else 0) -
    (if k = j ∧ a + 1 = 1 ∧ m = 0 then F.ψ i else 0) := by
  have h := LinearMap.congr_fun (F.car k i a 0 m (-1)) (F.χ j)
  simp only [LinearMap.add_apply, Module.End.mul_apply, χ, F.product _ _ _ _ m hm,
    show m + -1 + 1 = m by omega] at h
  rw [eq_sub_iff_add_eq.mpr h]
  split_ifs <;> simp only [LinearMap.id_apply, LinearMap.zero_apply, map_zero,
    (W.creation _).1, ψ, χ]

variable [Fintype ι]

/-- Matrix current state, with no restriction on the trace. -/
def state : M →ₗ[ℂ] V := bilinear W F.ψ F.χ 1

theorem even (X : M) : F.state X ∈ W.parity 0 := by
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ?_
  have h := W.parity_mode _ (F.odd i 0) _ (F.odd j 1) (-1)
  rw [show (1:ZMod 2) + 1 = 0 by decide] at h
  exact h

theorem reverse_ψ (X : M) (k : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (W.Y (F.ψ k)) m (F.state X) = if m = 0 then -(∑ i, X i k • F.ψ i) else 0 := by
  change mode (W.Y (F.gen k 0)) m (∑ i, ∑ j, X i j •
    mode (W.Y (F.ψ i)) (-1) (F.χ j)) = _
  simp only [map_sum, map_smul, F.contract _ _ _ _ m hm]
  by_cases h : m = 0 <;> simp [h, Finset.sum_neg_distrib]

theorem reverse_χ (X : M) (k : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (W.Y (F.χ k)) m (F.state X) = if m = 0 then ∑ j, X k j • F.χ j else 0 := by
  change mode (W.Y (F.gen k 1)) m (∑ i, ∑ j, X i j •
    mode (W.Y (F.ψ i)) (-1) (F.χ j)) = _
  rw [Finset.sum_comm]
  simp only [map_sum, map_smul, F.contract _ _ _ _ m hm]
  by_cases h : m = 0 <;> simp [h, show (1:Fin 2) + 1 = 0 by decide]

/-- Move an odd generator through a current, using the reverse singular product. -/
private theorem reverse_action (X : M) {v w : V} (hv : v ∈ W.parity 1)
    (h : ∀ (r : ℤ), 0 ≤ r → mode (W.Y v) r (F.state X) = if r = 0 then -w else 0)
    (m n : ℤ) (u : V) :
    mode (W.Y (F.state X)) m (mode (W.Y v) n u) =
      mode (W.Y v) n (mode (W.Y (F.state X)) m u) + mode (W.Y w) (m+n) u := by
  have e := F.translation.mode_commutator_bound hv (F.even X) 1
    (fun r hr => by rw [h r (by omega), ite_eq_right (by omega)]) n m
  simp only [koszul_zero_right, one_smul, Finset.sum_range_one, gBinom_zero,
    Nat.cast_zero, sub_zero, h 0 le_rfl, ite_true, map_neg, mode_neg, add_comm n m] at e
  have t := LinearMap.congr_fun e u
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at t
  exact eq_add_of_sub_eq' (by rw [← neg_sub, t, neg_neg])

private theorem on_state (X : M) {v w : V} (hv : v ∈ W.parity 1)
    (h : ∀ (r : ℤ), 0 ≤ r → mode (W.Y v) r (F.state X) = if r = 0 then -w else 0)
    (m : ℤ) (hm : 0 ≤ m) :
    mode (W.Y (F.state X)) m v = if m = 0 then w else 0 := by
  have e := F.reverse_action X hv h m (-1) W.vacuum
  rw [(W.creation _).1, (W.creation _).2 m hm, map_zero, zero_add] at e
  rw [e]
  split
  · subst m
    exact (W.creation w).1
  · exact (W.creation w).2 _ (by omega)

theorem act_ψ (X : M) (i : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (W.Y (F.state X)) m (F.ψ i) = if m = 0 then ∑ a, X a i • F.ψ a else 0 :=
  F.on_state X (F.odd i 0) (F.reverse_ψ X i) m hm

theorem act_χ (X : M) (j : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (W.Y (F.state X)) m (F.χ j) = if m = 0 then -(∑ a, X j a • F.χ a) else 0 :=
  F.on_state X (F.odd j 1) (by rw [neg_neg]; exact F.reverse_χ X j) m hm

/-- Unstripped two-point coefficients, including the contraction at degree zero. -/
abbrev bare := bilinear W F.ψ F.χ

omit [Fintype ι] in
theorem normalize (i j : ι) : mode (W.Y (F.ψ i)) 0 (F.χ j) =
    if i = j then W.vacuum else 0 := by
  simpa only [zero_add, and_true] using F.product i j 0 1 0 le_rfl

theorem initial (Y : M) : F.bare 0 Y = tr Y • W.vacuum := by
  simp only [bare, bilinear, Nat.cast_zero, neg_zero, F.normalize]
  simp [Matrix.trace, Finset.sum_smul]

private theorem action (X : M) (m : ℤ) (hm : 0 ≤ m) (n : ℤ) (i j : ι) :
    mode (W.Y (F.state X)) m (mode (W.Y (F.ψ i)) n (F.χ j)) =
      mode (W.Y (F.ψ i)) n (if m = 0 then -(∑ a, X j a • F.χ a) else 0) +
      ∑ a, X a i • mode (W.Y (F.ψ a)) (m+n) (F.χ j) := by
  rw [F.reverse_action X (F.odd i 0) (F.reverse_ψ X i), F.act_χ X j m hm]
  let L : V →ₗ[ℂ] V :=
    { toFun := fun y => mode (W.Y y) (m+n) (F.χ j)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  congr 1
  change L (∑ a, X a i • F.ψ a) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

theorem ward_zero (X Y : M) (d : ℕ) :
    mode (W.Y (F.state X)) 0 (F.bare d Y) = F.bare d (X*Y-Y*X) := by
  conv_lhs => rw [← expand Y]
  conv_rhs => rw [← expand Y]
  simp only [bare, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
    mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
  rw [bilinear_unit, F.action X 0 le_rfl, ite_eq_left rfl, map_sub, bilinear_left, bilinear_right,
    zero_add, map_neg, map_sum]
  simp only [map_smul]
  abel_nf

/-- Ward identity for all positive modes, with vanishing above the weight. -/
theorem ward_pos (X Y : M) (d m : ℕ) (hm : 0 < m) :
    mode (W.Y (F.state X)) m (F.bare d Y) =
      if m ≤ d then F.bare (d-m) (X*Y) else 0 := by
  conv_lhs => rw [← expand Y]
  split
  · rename_i h
    conv_rhs => rw [← expand Y]
    simp only [bare, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
    rw [bilinear_unit, F.action X m (by omega), ite_eq_right (by omega),
      map_zero, zero_add, bilinear_left, show (m : ℤ) + -(d : ℤ) = -↑(d-m : ℕ) by omega]
  · simp only [bare, map_sum, map_smul]
    refine Finset.sum_eq_zero fun ⟨i,j⟩ _ => ?_
    rw [bilinear_unit, F.action X m (by omega), ite_eq_right (by omega), map_zero, zero_add]
    suffices h : ∀ a, mode (W.Y (F.ψ a)) ((m:ℤ) + -(d:ℤ)) (F.χ j) = 0 by
      simp only [h, smul_zero, Finset.sum_const_zero]
    intro a
    rw [ψ, χ, F.product _ _ _ _ _ (by omega), ite_eq_right (by omega)]

def op (m : ℤ) : M →ₗ[ℂ] Module.End ℂ V where
  toFun X := mode (W.Y (F.state X)) m
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem op_vacuum (m : ℤ) (hm : 0 ≤ m) (X : M) : F.op m X W.vacuum = 0 :=
  (W.creation _).2 m hm

/-- Affine general linear relations at trace level one. -/
theorem comm (m n : ℤ) (X Y : M) (v : V) :
    F.op m X (F.op n Y v) = F.op n Y (F.op m X v) + F.op (m+n) (X*Y-Y*X) v +
      (if m+n = 0 then (m:ℂ) * tr (X*Y) else 0) • v := by
  have high : ∀ r : ℤ, 2 ≤ r → mode (W.Y (F.state X)) r (F.state Y) = 0 := by
    intro r hr
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
    exact (F.ward_pos X Y 1 q (by omega)).trans (ite_eq_right (by omega))
  have dbl : mode (W.Y (F.state X)) 1 (F.state Y) = tr (X*Y) • W.vacuum :=
    (F.ward_pos X Y 1 1 (by decide)).trans ((ite_eq_left le_rfl).trans (F.initial _))
  have z : mode (W.Y (F.state X)) 0 (F.state Y) = F.state (X*Y-Y*X) :=
    F.ward_zero X Y 1
  have h := F.translation.mode_commutator_two (F.even X) (F.even Y) high m n
  rw [koszul_zero_left, one_smul, z, dbl, map_smul, mode_smul, smul_smul,
    W.vacuum_Y, mode_apply (1 : FormalDist (Module.End ℂ V)), FormalDist.one_apply] at h
  rw [add_assoc, ← sub_eq_iff_eq_add']
  by_cases hmn : m+n = 0
  · rw [ite_eq_left hmn]
    rw [ite_eq_left (by omega)] at h
    exact LinearMap.congr_fun h v
  · rw [ite_eq_right hmn, zero_smul, add_zero]
    rw [ite_eq_right (by omega), smul_zero, add_zero] at h
    exact LinearMap.congr_fun h v

/-- The traceless subalgebra with the unscaled trace form. -/
def affine : VacuumCurrents (form ι) 1 W.vacuum where
  op m :=
    { toFun := fun x => F.op m x.val
      map_add' := fun x y => map_add (F.op m) x.val y.val
      map_smul' := fun c x => map_smul (F.op m) c x.val }
  vacuum m hm x := F.op_vacuum m hm x.val
  comm m n x y v := by
    change F.op m x.val (F.op n y.val v) =
      F.op n y.val (F.op m x.val v) + F.op (m+n) (⁅x,y⁆ : S).val v + _
    rw [sl_bracket, form_apply, mul_one, F.comm]

theorem dualPrimaries : DualPrimaries W F.affine F.ψ F.χ where
  real n x := by
    change mode (W.Y (mode (W.Y (F.state x.val)) (-1) W.vacuum)) n = _
    rw [(W.creation _).1]
    rfl
  even x := by
    change mode (W.Y (F.state x.val)) (-1) W.vacuum ∈ _
    rw [(W.creation _).1]
    exact F.even _
  parity i := ⟨1, F.odd i 0⟩
  positive n hn x i := (F.act_ψ x.val i n (by omega)).trans (ite_eq_right (by omega))
  dualPositive n hn x j := (F.act_χ x.val j n (by omega)).trans (ite_eq_right (by omega))
  defining x i := (F.act_ψ x.val i 0 le_rfl).trans (ite_eq_left rfl)
  dual x j := (F.act_χ x.val j 0 le_rfl).trans (ite_eq_left rfl)
  normalize := F.normalize

theorem moving : Moving F.affine F.bare :=
  bilinear_moving W F.affine F.ψ F.χ F.translation F.dualPrimaries

/-- The trace oscillator in the same normalization as the matrix currents. -/
def charge (n : ℤ) := F.op n 1

theorem charge_comm (m n : ℤ) (v : V) :
    F.charge m (F.charge n v) = F.charge n (F.charge m v) +
      (if m+n = 0 then (m:ℂ) * N else 0) • v := by
  unfold charge
  rw [F.comm, sub_self, map_zero, LinearMap.zero_apply, add_zero, one_mul, Matrix.trace_one]

theorem affine_charge (m n : ℤ) (x : S) (v : V) :
    F.affine.op m x (F.charge n v) = F.charge n (F.affine.op m x v) := by
  change F.op m x.val (F.op n 1 v) = F.op n 1 (F.op m x.val v)
  rw [F.comm, mul_one, one_mul, sub_self, map_zero, LinearMap.zero_apply,
    show tr x.val = 0 from x.property, mul_zero, ite_self, zero_smul, add_zero, add_zero]

theorem charge_neutral (d : ℕ) (X : M) : F.charge 0 (F.bare d X) = 0 := by
  have h := F.ward_zero 1 X d
  rw [one_mul, mul_one, sub_self, map_zero] at h
  exact h

theorem charge_pos (d m : ℕ) (hm : 0 < m) (X : M) :
    F.charge m (F.bare d X) = if m ≤ d then F.bare (d-m) X else 0 := by
  have h := F.ward_pos 1 X d m hm
  rw [one_mul] at h
  exact h

end
end VOA.ComplexFermion.Family
