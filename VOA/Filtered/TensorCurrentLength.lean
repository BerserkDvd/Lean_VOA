/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.CurrentLength
import VOA.Filtered.LeadingSymbol
import VOA.Core.DiagonalProjection

/-!
# Leading symbols measured in just one tensor factor

The second module is unrestricted. A functional on it determines
how to read the coefficient at the specified length.
-/

namespace VOA.AffineGeneral.CurrentLength
open VacuumCurrents
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [LinearOrder ι]
  (D : LieData κ ι) (k : ℂ)
  {R : Type*} [CommRing R] [Algebra ℂ R] (J : 𝔤 →ₗ[ℂ] PowerSeries R)

local notation "Letter" => ι ×ₗ ℕ
local notation "A" => universal D k

variable {N : Type*} [AddCommGroup N] [Module ℂ N] (ε : N →ₗ[ℂ] ℂ)


/-- Span of the graphs of the bounded words with their top coefficients. -/
inductive Presents (n : ℕ) : (Vacuum D k ⊗[ℂ] N) → R → Prop
  | pure (l : List (ι ×ₗ ℕ)) (hl : l.length ≤ n) (y : N) :
      Presents n (word D k l ⊗ₜ[ℂ] y)
        (ε y • (if l.length = n then (l.map (value D J)).prod else 0))
  | zero : Presents n 0 0
  | add {x y p q} : Presents n x p → Presents n y q → Presents n (x + y) (p + q)
  | smul (c : ℂ) {x p} : Presents n x p → Presents n (c • x) (c • p)

variable {n : ℕ} {z : Vacuum D k ⊗[ℂ] N} {p : R}

theorem presents_read (h : Presents D k J ε n z p) :
    read D k J n (DiagonalProjection.project ε ((TensorProduct.comm ℂ _ _) z)) = p := by
  induction h with
  | pure l hl y =>
    rw [TensorProduct.comm_tmul, DiagonalProjection.project_tmul,
      map_smul, read_word D k J n l hl]
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c _ hx => rw [map_smul, map_smul, map_smul, hx]

theorem presents_raise (h : Presents D k J ε n z p) : Presents D k J ε (n + 1) z 0 := by
  induction h with
  | pure l hl y =>
    simpa [show l.length ≠ n + 1 by omega] using
      Presents.pure (D := D) (k := k) (J := J) (ε := ε) (n := n + 1)
        l (by omega) y
  | zero => exact .zero
  | add _ _ hx hy => simpa using hx.add hy
  | smul c _ hx => simpa using hx.smul c

def symbols : LeadingSymbol (Vacuum D k ⊗[ℂ] N) R where
  has := Presents D k J ε
  zero _ := .zero
  add := Presents.add
  smul c {_ _ _} h := Presents.smul c h
  raise := presents_raise D k J ε
  vanish {_ _} h := by
    have he := presents_read D k J ε h
    simpa using he.symm

theorem negative_basis (i : Letter) (h : Presents D k J ε n z p) :
    Presents D k J ε (n + 1) ((create D k i).rTensor N z) (value D J i * p) := by
  induction h with
  | pure l hl y =>
    have e := Presents.pure (D := D) (k := k) (J := J) (ε := ε) (n := n + 1)
      (i :: l) (by simp [hl]) y
    simp only [word_cons, List.length_cons, Nat.add_right_cancel_iff, List.map_cons,
      List.prod_cons] at e
    rw [LinearMap.rTensor_tmul, Algebra.mul_smul_comm, mul_ite, mul_zero]
    exact e
  | zero => rw [map_zero, mul_zero]; exact .zero
  | add _ _ hx hy => rw [map_add, mul_add]; exact hx.add hy
  | smul c _ hx => rw [map_smul, Algebra.mul_smul_comm]; exact hx.smul c

theorem negative (x : 𝔤) (r : ℕ) (h : Presents D k J ε n z p) :
    Presents D k J ε (n + 1) (((A).op (-(r : ℤ) - 1) x).rTensor N z)
      (PowerSeries.coeff r (J x) * p) := by
  have e (i : ι) := negative_basis D k J ε (toLex (i, r)) h
  have eq := (symbols D k J ε).sum Finset.univ
    (f := fun i => D.coordinates x i • (create D k (toLex (i, r))).rTensor N z)
    (g := fun i => D.coordinates x i • (value D J (toLex (i, r)) * p))
    (fun i _ => (e i).smul (D.coordinates x i))
  change Presents D k J ε _ ((LinearMap.rTensorHom N ((A).op (-(r : ℤ) - 1) x)) z) _
  rw [← D.reconstruct x]
  simp only [map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, PowerSeries.coeff_smul, Finset.sum_mul,
    Algebra.smul_mul_assoc]
  exact eq

theorem second (T : End ℂ N) (h : Presents D k J ε n z p) :
    ∃ q, Presents D k J ε n (T.lTensor _ z) q := by
  induction h with
  | pure l hl y =>
    rw [LinearMap.lTensor_tmul]
    exact ⟨_, .pure l hl (T y)⟩
  | zero => rw [map_zero]; exact ⟨_, .zero⟩
  | add _ _ hx hy =>
    obtain ⟨_, e⟩ := hx
    obtain ⟨_, f⟩ := hy
    rw [map_add]
    exact ⟨_, e.add f⟩
  | smul c _ hx =>
    obtain ⟨_, e⟩ := hx
    rw [map_smul]
    exact ⟨_, e.smul c⟩


private theorem positive_word (y : N) (l : List (Letter)) (hl : l.length ≤ n)
    (m : ℤ) (hm : 0 ≤ m) (x : 𝔤) :
    ∃ q, Presents D k J ε n ((A).op m x (word D k l) ⊗ₜ[ℂ] y) q := by
  induction l generalizing n m x with
  | nil =>
    rw [word_nil, (A).vacuum m hm, TensorProduct.zero_tmul]
    exact ⟨_, .zero⟩
  | cons i l ih =>
    let r := -((ofLex i).2 : ℤ) - 1
    let a := D.basis (ofLex i).1
    obtain _ | n := n
    · simp at hl
    have hle : l.length ≤ n := by simpa using hl
    change ∃ q, Presents D k J ε (n + 1)
      ((A).op m x ((A).op r a (word D k l)) ⊗ₜ[ℂ] y) q
    rw [(A).comm, TensorProduct.add_tmul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
    obtain ⟨_, h₁⟩ := ih hle m hm x
    have h₂ := negative_basis D k J ε i h₁
    rw [LinearMap.rTensor_tmul] at h₂
    have h₃ : ∃ q, Presents D k J ε (n + 1) ((A).op (m + r) ⁅x, a⁆ (word D k l) ⊗ₜ[ℂ] y) q := by
      by_cases he : 0 ≤ m + r
      · obtain ⟨_, hu⟩ := ih hle (m + r) he ⁅x, a⁆
        exact ⟨_, presents_raise D k J ε hu⟩
      · have hu := negative D k J ε ⁅x, a⁆ (-(m + r) - 1).toNat
          (Presents.pure l hle y)
        rw [LinearMap.rTensor_tmul, show -(((-(m + r) - 1).toNat : ℤ)) - 1 = m + r by omega] at hu
        exact ⟨_, hu⟩
    obtain ⟨_, h₄⟩ := h₃
    exact ⟨_, (h₂.add h₄).add (.smul _ (.pure l (by omega) y))⟩

theorem positive (m : ℤ) (hm : 0 ≤ m) (x : 𝔤) (h : Presents D k J ε n z p) :
    ∃ q, Presents D k J ε n (((A).op m x).rTensor N z) q := by
  induction h with
  | pure l hl y =>
    rw [LinearMap.rTensor_tmul]
    exact positive_word D k J ε y l hl m hm x
  | zero => rw [map_zero]; exact ⟨_, .zero⟩
  | add _ _ hx hy =>
    obtain ⟨_, e⟩ := hx
    obtain ⟨_, f⟩ := hy
    rw [map_add]
    exact ⟨_, e.add f⟩
  | smul c _ hx =>
    obtain ⟨_, e⟩ := hx
    rw [map_smul]
    exact ⟨_, e.smul c⟩

theorem vacuum {y : N} (hy : ε y = 1) :
    (symbols D k J ε).has 0 (vacuumA D k ⊗ₜ[ℂ] y) 1 := by
  have h := Presents.pure (D := D) (k := k) (J := J) (ε := ε) (n := 0) [] le_rfl y
  simpa [hy] using! h

end
end VOA.AffineGeneral.CurrentLength
