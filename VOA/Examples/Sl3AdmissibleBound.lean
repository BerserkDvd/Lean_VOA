/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.AdmissibleSpectrum

/-!
# First possible null degrees for three families of sl₃ cosets

For p = 4, 5, 7 and coprime r > 0, both trace bases are complete
strictly below (p − 2)(p + r − 2). The bounds use the small Casimir
values of the A₂ root lattice. They do not assert existence at equality.
-/

namespace VOA.AffineGeneral.MatrixCurrent.TraceFactor
open TypeAWeyl QuotVOA
noncomputable section

private def sq (x y : ℤ) := x^2 + y^2 + (-x - y)^2
private def cas (x y : ℤ) :=
  |x - y| + |x - (-x - y)| + |y - (-x - y)| + sq x y

set_option maxRecDepth 4096 in
private theorem small_check :
    ∀ a b : Fin 17, let x := (a.val : ℤ) - 8
                   let y := (b.val : ℤ) - 8
                   let m := (cas x y).toNat
                   0 < m →
                     (8 ∣ m → 16 ≤ m ∧ 8 ≤ sq x y) ∧
                     (5 ∣ m → 30 ≤ m ∧ 18 ≤ sq x y) ∧
                     (7 ∣ m → 70 ≤ m ∧ 50 ≤ sq x y) := by
  decide +kernel

private theorem check_bounds (x y : ℤ) (h : 0 < (cas x y).toNat) :
    let m := (cas x y).toNat
    (8 ∣ m → 16 ≤ m ∧ 8 ≤ sq x y) ∧
    (5 ∣ m → 30 ≤ m ∧ 18 ≤ sq x y) ∧
    (7 ∣ m → 70 ≤ m ∧ 50 ≤ sq x y) := by
  by_cases hb : 70 ≤ sq x y
  · have e : sq x y ≤ cas x y := le_add_of_nonneg_left (by positivity)
    dsimp only
    omega
  have hx : -8 ≤ x ∧ x ≤ 8 := by
    unfold sq at hb
    constructor <;> nlinarith [sq_nonneg y, sq_nonneg (-x - y)]
  have hy : -8 ≤ y ∧ y ≤ 8 := by
    unfold sq at hb
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (-x - y)]
  let a : Fin 17 := ⟨(x + 8).toNat, by omega⟩
  let b : Fin 17 := ⟨(y + 8).toNat, by omega⟩
  have ha : (a.val : ℤ) - 8 = x := by dsimp [a]; omega
  have hb' : (b.val : ℤ) - 8 = y := by dsimp [b]; omega
  have he := small_check a b
  dsimp only at he
  rw [ha,hb'] at he
  exact he h

private theorem coords (w : Fin 3 → ℤ) (hw : ∑ i, w i = 0) :
    normSq w = sq (w 0) (w 1) ∧ casimirValue w = cas (w 0) (w 1) := by
  rw [Fin.sum_univ_three] at hw
  have hz : w 2 = -w 0 - w 1 := by omega
  have e0 : Finset.Ioi (0 : Fin 3) = {1,2} := by decide
  have e1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have e2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp [normSq, casimirValue, Fin.sum_univ_three, hz, e0, e1, e2, cas, sq]

variable {p r d q : ℕ}

/-- Lattice lower bound for the first possible resonance. -/
theorem sl3_degree (hp : p = 4 ∨ p = 5 ∨ p = 7) (hr : 0 < r) (hc : Nat.Coprime p r)
    (hq : 0 < q) (w : Fin 3 → ℤ) (hw : ∑ i, w i = 0) (hb : normSq w / 2 ≤ (d : ℤ) - q)
    (he : 2 * (p : ℤ) * q = r * casimirValue w) :
    (p - 2) * r ≤ q ∧ (p - 2) * (p + r - 2) ≤ d := by
  obtain ⟨hs,he'⟩ := coords w hw
  rw [hs] at hb
  rw [he'] at he
  let m := (cas (w 0) (w 1)).toNat
  have hpos : 0 < p := by omega
  have hcas : 0 < cas (w 0) (w 1) := pos_of_mul_pos_right
    (show 0 < (r : ℤ) * cas (w 0) (w 1) by rw [← he]; positivity) (by positivity)
  have hm : 0 < m := by unfold m; omega
  have e : 2 * p * q = r * m := by
    have hm' : (m : ℤ) = cas (w 0) (w 1) := Int.toNat_of_nonneg hcas.le
    rw [← hm'] at he
    exact_mod_cast he
  have ht := check_bounds (w 0) (w 1) hm
  have hpm : p ∣ m := hc.dvd_of_dvd_mul_left (by
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rcases hp with rfl | rfl | rfl
  · have hc' : Nat.Coprime 8 r :=
      (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 4) hc).mul_left hc
    have hd : 8 ∣ m := hc'.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_right _ _)
    obtain ⟨hl,hsq⟩ := ht.1 hd
    have hq' : 2 * r ≤ q := by
      dsimp only [m] at e
      nlinarith [Nat.mul_le_mul_left r hl]
    omega
  · obtain ⟨hl,hsq⟩ := ht.2.1 hpm
    have hq' : 3 * r ≤ q := by
      dsimp only [m] at e
      nlinarith [Nat.mul_le_mul_left r hl]
    omega
  · obtain ⟨hl,hsq⟩ := ht.2.2 hpm
    have hq' : 5 * r ≤ q := by
      dsimp only [m] at e
      nlinarith [Nat.mul_le_mul_left r hl]
    omega

/-- Projection isomorphisms, dimensions and ordered bases below the bound. -/
theorem sl3_admissible_basis (hp : p = 4 ∨ p = 5 ∨ p = 7) (hr : 0 < r) (hc : Nat.Coprime p r)
    (hd : d < (p - 2) * (p + r - 2)) :
    Both (fractionalLevel 1 p r (by omega) hr hc) d :=
  admissible_basis_of_weight_test _ hr hc fun _ hq w hw hb he =>
    hd.not_ge (sl3_degree hp hr hc hq w hw hb he).2

/-- Every nonzero homogeneous vacuum null has at least the indicated weight. -/
theorem sl3_admissible_null_degree (hp : p = 4 ∨ p = 5 ∨ p = 7) (hr : 0 < r)
    (hc : Nat.Coprime p r) :
    let C := universalFactor (fractionalLevel 1 p r (by omega) hr hc)
    ∀ x : C.algebra.grading d, x.val ∈ maxGradedIdeal C.algebra → x ≠ 0 →
      (p - 2) * (p + r - 2) ≤ d := by
  intro C x hm hn
  have ht := (simple_fractional (n := 1) (p := p) (by omega) hr hc).2.2.2.2
  exact le_of_not_gt fun hd => hn ((sl3_admissible_basis hp hr hc hd).1.null_zero ht hm)

end
end VOA.AffineGeneral.MatrixCurrent.TraceFactor
