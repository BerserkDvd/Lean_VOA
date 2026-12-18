/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnScreening
import VOA.Examples.DSSlnTensorMiura

/-!
# The screening operators with coefficients

Let the complex of `𝔰𝔩_N` on `V` be freely generated, at a level `ℓ` with `ℓ + N ≠ 0`, and let
`L` carry currents `b_rs` of `𝔰𝔩_N`.  For a simple root `(i, i+1)` consider on the bosons
tensored with `L` the operator

  `S (p ⊗ y) = ∑_m V₍₋ₘ₋₁₎ p ⊗ (b_{i,i+1})₍ₘ₎ y`

(`scrTen`), the zero mode of the product of the vertex operator of the bosons of
`Examples.DSSlnScreening` with the current of the root vector of `L`.

**Theorem** (`DSSln.Data.scrTen_cohMiura`).  The Miura image of every closed vector of the
complex of `V ⊗ L`, at the zero character, is killed by these operators.

With the principal character in place of the currents of `L`, it becomes the statement of
`Examples.DSSlnScreening`.  For the complex of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` it is the form in which
the invariants of the diagonal action are seen to be killed by the screening operators.

## The proof

The operator `Λ` of `Examples.DSSlnScreening` reads the coefficient of the ghost `c^{i,i+1}` of
a vector of depth one and replaces the ghost by the vertex operator.  On the span of the hatted
monomials it kills the image of the differential of the zero character (`lam_Q_zero`), and
`Λ (c^{ab}₍ⱼ₎ v)` is `V₍ⱼ₎ (miura v)` for the ghost of the root and zero for the others
(`scrInt_hatSpan`).  The differential of the tensor product is that of `V` plus the zero modes
of `c^{ab} ⊗ b_ab`, so `Λ ⊗ 1` takes the differential of `x ⊗ y` to `S (miura x ⊗ y)`
(`lamTen_Q`).

## Main declarations

* `DSSln.Data.scrInt_hatSpan`, `lam_Q_zero` — the two properties of `Λ` on the whole span.
* `HeisenbergN.exists_vop_eq_zero` — the high modes of the vertex operator vanish on each
  polynomial.
* `DSSln.scrTen`, `scrTen_tmul` — the screening operator with coefficients.
* `DSSln.Data.lamTen`, `lamTen_Q` — `Λ ⊗ 1` on the differential.
* `DSSln.Data.scrTen_cohMiura` — **the Miura images of the closed vectors are killed by the
  screening operators with coefficients.**
-/

namespace VOA

namespace HeisenbergN

open MvPolynomial

variable {N : ℕ}

/-- The high modes of the vertex operator vanish on each polynomial. -/
theorem exists_vop_eq_zero (q : Fin N → ℂ) (β : ℂ) (p : FockN N) :
    ∃ B : ℕ, ∀ j : ℤ, (B : ℤ) ≤ j → vop q β j p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun j hj => by rw [vop_C, gamZ_of_neg q β (by omega), smul_zero]⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨B₁, hB₁⟩ := h₁
    obtain ⟨B₂, hB₂⟩ := h₂
    refine ⟨max B₁ B₂, fun j hj => ?_⟩
    have h1 : (B₁ : ℤ) ≤ j := le_trans (by exact_mod_cast le_max_left B₁ B₂) hj
    have h2 : (B₂ : ℤ) ≤ j := le_trans (by exact_mod_cast le_max_right B₁ B₂) hj
    rw [map_add, hB₁ j h1, hB₂ j h2, add_zero]
  | mul_X p x h =>
    obtain ⟨B, hB⟩ := h
    obtain ⟨n, a⟩ := x
    refine ⟨B + n + 1, fun j hj => ?_⟩
    have hj' : (B : ℤ) + n + 1 ≤ j := by exact_mod_cast hj
    rw [mul_comm, vop_X_mul, hB j (by omega), hB (j - n - 1) (by omega), mul_zero, smul_zero,
      sub_zero]

end HeisenbergN

namespace DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  The operator `Λ` on the span of the hatted monomials -/

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  (D : Data W N ℓ) (hF : D.Free) {i i' : Fin N}

/-- **On every vector of the span of the hatted monomials**, the operator `Λ` takes the modes
of the ghost of the root to the modes of the vertex operator on the Miura image, and kills the
modes of the other ghosts. -/
theorem scrInt_hatSpan (hi : i'.val = i.val + 1) {v : M} (hv : v ∈ D.hatSpan) :
    D.ScrInt hF i i' v := by
  intro a b j
  have key : ∀ u ∈ D.hatSpan, D.lam hF i i' (mode (W.Y (D.c a b)) j u) =
      if a = i ∧ b = i' then vop (scrCharge i i') (ℓ + N)⁻¹ j (D.miura hF u) else 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨κ₂, ω⟩, rfl⟩ := hz
      change D.lam hF i i' (mode (W.Y (D.c a b)) j (D.hatState κ₂ ω)) =
        if a = i ∧ b = i' then
          vop (scrCharge i i') (ℓ + N)⁻¹ j (D.miura hF (D.hatState κ₂ ω)) else 0
      by_cases hd : hatDepth κ₂ ω = 0
      · exact D.scrInt_of_depth_zero hF hi (D.hatState_mem κ₂ ω)
          (by rw [D.Dρ_hatState, hd, Nat.cast_zero, zero_smul]) a b j
      · have hm : D.miura hF (D.hatState κ₂ ω) = 0 :=
          D.miura_eq_zero_of_eigen hF (D.hatState_mem κ₂ ω) (Nat.cast_ne_zero.mpr hd)
            (D.Dρ_hatState κ₂ ω)
        rw [hm, map_zero, ite_self]
        by_cases hab : a < b
        · have hab' : a.val < b.val := hab
          refine D.lam_eq_zero_of_eigen hF hi
            (D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF a b) (D.hatState_mem κ₂ ω) j)
            (δ := (hatDepth κ₂ ω : ℂ) + ((b.val : ℂ) - a.val)) ?_
            ((D.shift_c a b j).apply_eigen (D.Dρ_hatState κ₂ ω))
          intro h1
          have h2 : ((hatDepth κ₂ ω + b.val : ℕ) : ℂ) = ((a.val + 1 : ℕ) : ℂ) := by
            push_cast
            linear_combination h1
          have h3 : hatDepth κ₂ ω + b.val = a.val + 1 := Nat.cast_injective h2
          omega
        · rw [D.c_of_not_lt hab, map_zero, mode_zero, LinearMap.zero_apply, map_zero]
    | zero => simp only [map_zero, ite_self]
    | add y z _ _ hy hz =>
      rw [map_add, map_add, hy, hz, map_add, map_add]
      split_ifs <;> simp
    | smul c y _ hy =>
      rw [map_smul, map_smul, hy, map_smul, map_smul]
      split_ifs <;> simp
  exact key v hv

/-- **The operator `Λ` kills the image of the differential of the zero character** on the span
of the hatted monomials. -/
theorem lam_Q_zero (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) {v : M} (hv : v ∈ D.hatSpan) :
    D.lam hF i i' (D.Q 0 v) = 0 := by
  have hP := D.scrInt_hatSpan hF hi hv
  have h : D.Q 0 v = D.Q 1 v - D.Qc v := by
    rw [D.Q_one_eq, LinearMap.add_apply, add_sub_cancel_right]
  have hQc : D.lam hF i i' (D.Qc v) = vop (scrCharge i i') (ℓ + N)⁻¹ 0 (D.miura hF v) := by
    rw [Qc, mode_Y_sum, map_sum]
    have hterm : ∀ r : Fin N,
        D.lam hF i i' (mode (W.Y (∑ s, chi (1 : ℂ) r s • D.c r s)) 0 v) =
          if r = i then vop (scrCharge i i') (ℓ + N)⁻¹ 0 (D.miura hF v) else 0 := by
      intro r
      rw [mode_Y_sum, map_sum]
      simp only [map_smul, mode_smul, LinearMap.smul_apply, hP r _ 0]
      by_cases hr : r = i
      · subst hr
        rw [ite_eq_left rfl, Finset.sum_eq_single i']
        · rw [ite_eq_left ⟨rfl, rfl⟩, chi, ite_eq_left hi, one_smul]
        · intro s _ hs
          rw [ite_eq_right (fun hh => hs hh.2), smul_zero]
        · intro h'
          exact absurd (Finset.mem_univ i') h'
      · rw [ite_eq_right hr]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right (fun hh => hr hh.1), smul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h, map_sub, D.lam_Q_one hF hi hκ hv, hQc, sub_self]

end Data

/-! ## §2  The screening operator with coefficients -/

section ScrTen

variable {N : ℕ} {B : Type*} [AddCommGroup B] [Module ℂ B] (L : SuperVertexAlgebra B)

theorem finite_support_vop_tmul (q : Fin N → ℂ) (β : ℂ) (e : B) (p : FockN N) (y : B) :
    (Function.support fun m : ℤ => vop q β (-m - 1) p ⊗ₜ[ℂ] mode (L.Y e) m y).Finite := by
  obtain ⟨K₁, h₁⟩ := exists_vop_eq_zero q β p
  obtain ⟨K₂, h₂⟩ := L.regularity e y
  refine (Set.finite_Ioo (-(K₁ : ℤ) - 1) K₂).subset fun m hm => ?_
  rw [Function.mem_support] at hm
  constructor
  · by_contra h
    exact hm (by rw [h₁ (-m - 1) (by omega), TensorProduct.zero_tmul])
  · by_contra h
    exact hm (by rw [h₂ m (by omega), TensorProduct.tmul_zero])

/-- **The screening operator with coefficients**: `p ⊗ y ↦ ∑_m V₍₋ₘ₋₁₎ p ⊗ e₍ₘ₎ y`. -/
def scrTen (q : Fin N → ℂ) (β : ℂ) (e : B) : End ℂ (FockN N ⊗[ℂ] B) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun p y => ∑ᶠ m : ℤ, vop q β (-m - 1) p ⊗ₜ[ℂ] mode (L.Y e) m y)
    (fun p p' y => by
      rw [← finsum_add_distrib (finite_support_vop_tmul L q β e p y)
        (finite_support_vop_tmul L q β e p' y)]
      refine finsum_congr fun m => ?_
      rw [map_add, TensorProduct.add_tmul])
    (fun c p y => by
      rw [smul_finsum' c (finite_support_vop_tmul L q β e p y)]
      refine finsum_congr fun m => ?_
      rw [map_smul, TensorProduct.smul_tmul'])
    (fun p y y' => by
      rw [← finsum_add_distrib (finite_support_vop_tmul L q β e p y)
        (finite_support_vop_tmul L q β e p y')]
      refine finsum_congr fun m => ?_
      rw [map_add, TensorProduct.tmul_add])
    (fun c p y => by
      rw [smul_finsum' c (finite_support_vop_tmul L q β e p y)]
      refine finsum_congr fun m => ?_
      rw [map_smul, TensorProduct.tmul_smul]))

theorem scrTen_tmul (q : Fin N → ℂ) (β : ℂ) (e : B) (p : FockN N) (y : B) :
    scrTen L q β e (p ⊗ₜ[ℂ] y) = ∑ᶠ m : ℤ, vop q β (-m - 1) p ⊗ₜ[ℂ] mode (L.Y e) m y := rfl

end ScrTen

/-! ## §3  `Λ ⊗ 1` on the differential -/

section LamTen

variable {A : Type*} (B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : SuperVertexAlgebra A} {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ) (hF : D.Free) (i i' : Fin N)

/-- The operator `Λ` of the first factor, on the tensor product. -/
def Data.lamTen : A ⊗[ℂ] B →ₗ[ℂ] FockN N ⊗[ℂ] B :=
  TensorProduct.map (D.lam hF i i') LinearMap.id

variable {B}

theorem Data.lamTen_tmul (x : A) (y : B) :
    D.lamTen B hF i i' (x ⊗ₜ[ℂ] y) = D.lam hF i i' x ⊗ₜ[ℂ] y := rfl

end LamTen

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hL : TensorVA.ParityCompatible L)
  (hg : TensorVA.TensorGradingHyp V L)
  {N : ℕ} {ℓ : ℂ} (D : Data V N ℓ) (HL : TranslationCovariant L) (ℓ' : ℂ)
  (b : Fin N → Fin N → B) (b_even : ∀ r s, b r s ∈ L.parity 0)
  (b_b : ∀ (r s t u : Fin N) (n : ℕ), mode (L.Y (b r s)) n (b t u) =
    if n = 0 then (if s = t then b r u else 0) - (if u = r then b t s else 0)
    else if n = 1 then (ℓ' * kd N r s t u) • L.vacuum else 0)
  (hF : D.Free) {i i' : Fin N}

omit [Module ℂ A] [Module ℂ B] in
theorem finite_support_mode_tmul (a x : A) (e y : B) [Module ℂ A] [Module ℂ B]
    (V : SuperVertexAlgebra A) (L : SuperVertexAlgebra B) :
    (Function.support fun m : ℤ => mode (V.Y a) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y e) m y).Finite := by
  obtain ⟨K₁, h₁⟩ := V.regularity a x
  obtain ⟨K₂, h₂⟩ := L.regularity e y
  refine (Set.finite_Ioo (-K₁ - 1) K₂).subset fun m hm => ?_
  rw [Function.mem_support] at hm
  constructor
  · by_contra h
    exact hm (by rw [h₁ (-m - 1) (by omega), TensorProduct.zero_tmul])
  · by_contra h
    exact hm (by rw [h₂ m (by omega), TensorProduct.tmul_zero])

/-- `Λ ⊗ 1` on the differential of a pure tensor. -/
theorem Data.lamTen_Q_tmul (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) {x : A}
    (hx : x ∈ D.hatSpan) (y : B) :
    D.lamTen B hF i i' ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 (x ⊗ₜ[ℂ] y)) =
      scrTen L (scrCharge i i') (ℓ + N)⁻¹ (b i i') (D.miura hF x ⊗ₜ[ℂ] y) := by
  have hP := D.scrInt_hatSpan hF hi hx
  have hterm : ∀ r s : Fin N, D.lamTen B hF i i'
      (∑ᶠ m : ℤ, mode (V.Y (D.c r s)) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y (b r s)) m y) =
      if r = i ∧ s = i' then
        scrTen L (scrCharge i i') (ℓ + N)⁻¹ (b i i') (D.miura hF x ⊗ₜ[ℂ] y) else 0 := by
    intro r s
    have e : D.lamTen B hF i i'
        (∑ᶠ m : ℤ, mode (V.Y (D.c r s)) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y (b r s)) m y) =
        ∑ᶠ m : ℤ, D.lamTen B hF i i'
          (mode (V.Y (D.c r s)) (-m - 1) x ⊗ₜ[ℂ] mode (L.Y (b r s)) m y) :=
      (D.lamTen B hF i i').toAddMonoidHom.map_finsum
        (finite_support_mode_tmul (D.c r s) x (b r s) y V L)
    rw [e]
    simp only [Data.lamTen_tmul, hP r s]
    by_cases h : r = i ∧ s = i'
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ite_true, scrTen_tmul]
    · simp only [h, ite_false, TensorProduct.zero_tmul, finsum_zero]
  rw [Data.tensorRight_Q, map_add, Data.lamTen_tmul, D.lam_Q_zero hF hi hκ hx,
    TensorProduct.zero_tmul, zero_add]
  simp only [map_sum, hterm]
  rw [Finset.sum_eq_single i
      (fun r _ hr => Finset.sum_eq_zero fun s _ => by rw [ite_eq_right (fun h => hr h.1)])
      (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single i' (fun s _ hs => by rw [ite_eq_right (fun h => hs h.2)])
      (fun h => absurd (Finset.mem_univ i') h),
    ite_eq_left ⟨rfl, rfl⟩]

/-- **`Λ ⊗ 1` takes the differential of a vector of the span of the hatted monomials with
coefficients to the screening operator on its Miura image.** -/
theorem Data.lamTen_Q (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) {w : A ⊗[ℂ] B}
    (hw : w ∈ D.hatTen B) :
    D.lamTen B hF i i' ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 w) =
      scrTen L (scrCharge i i') (ℓ + N)⁻¹ (b i i') (D.miuraTen B hF w) := by
  have key : ∀ w ∈ D.hatTen B,
      D.lamTen B hF i i' ((D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 w) =
        scrTen L (scrCharge i i') (ℓ + N)⁻¹ (b i i') (D.miuraTen B hF w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, rfl⟩ := hw
      rw [Data.lamTen_Q_tmul V L hV hL hg D HL ℓ' b b_even b_b hF hi hκ hx, D.miuraTen_tmul]
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | smul c p _ hp => rw [map_smul, map_smul, hp, map_smul, map_smul]
  exact key w hw

/-- **The Miura image of a closed vector of the complex of the tensor product is killed by the
screening operators with coefficients.** -/
theorem Data.scrTen_cohMiura (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) {z : A ⊗[ℂ] B}
    (hz : (D.tensorRight V L hV hL hg HL ℓ' b b_even b_b).Q 0 z = 0) :
    scrTen L (scrCharge i i') (ℓ + N)⁻¹ (b i i')
      (Data.cohMiura V L hV hL hg D HL ℓ' b b_even b_b hF z) = 0 := by
  obtain ⟨w, hw, hQw, y, hy⟩ :=
    Data.closed_decomp_ten V L hV hL hg D HL ℓ' b b_even b_b hF hz
  rw [Data.cohMiura_eq V L hV hL hg D HL ℓ' b b_even b_b hF hz hw ⟨y, hy⟩,
    ← Data.lamTen_Q V L hV hL hg D HL ℓ' b b_even b_b hF hi hκ hw, hQw, map_zero]

end

end DSSln

end VOA
