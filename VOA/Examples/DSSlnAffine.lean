/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnTensor
import VOA.Examples.SpecialLinearTrace
import VOA.Examples.DiagonalSugawara
import VOA.Examples.Sl2CosetConcreteSimple

/-!
# The Drinfeld–Sokolov complex of `V^ℓ(𝔰𝔩_N)`

For `N = n + 2 ≥ 2` and a level `ℓ ≠ −N`, the complex of the principal Drinfeld–Sokolov
reduction of the universal affine vertex algebra `V^ℓ(𝔰𝔩_N)` is the tensor product

  `V^ℓ(𝔰𝔩_N) ⊗ (bc)^{N(N−1)/2}`

of the affine vertex algebra of `AffineGeneral.MatrixCurrent.data` (trace form) with one pair
of ghosts for every positive root (`ComplexFermion.fock`).  The currents `J_rs` are the
currents of the traceless parts of the matrix units; their products are those of
`DSSln.Data` (`cur_mode_cur`, `lie_proj_unit`, `form_proj_unit`), and they commute with the
ghosts.  So `Examples.DSSlnComplex` gives the differential, of square zero
(`DSSln.dsDifferential`), and the diagonal currents add up to zero (`dsData_trace`).

## Main declarations

* `DSSln.slD`, `affSVA`, `ghM`, `rootEquiv`, `dsSVA` — the affine algebra, the ghosts and the
  tensor product.
* `DSSln.op_creation`, `cur`, `cur_mode_cur`, `lie_proj_unit`, `form_proj_unit`, `cur_J_J` —
  the currents.
* `DSSln.dsData`, `dsData_J`, `dsData_trace` — **the data of the complex**, through
  `DSSln.Data.ofTensor` of `Examples.DSSlnTensor`.
* `DSSln.dsDifferential` — **the Drinfeld–Sokolov differential of `V^ℓ(𝔰𝔩_N)`.**
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear
open scoped TensorProduct
open Module (End)

noncomputable section

/-- The Lie algebra `𝔰𝔩_{n+2}` with the trace form. -/
abbrev slD (n : ℕ) := MatrixCurrent.data (Fin (n + 2))

theorem slD_h (n : ℕ) : (slD n).h = (n : ℂ) + 2 := by
  change ((Fintype.card (Fin (n + 2)) : ℕ) : ℂ) = _
  rw [Fintype.card_fin]
  push_cast
  ring

/-! ## §1  The brackets and the form of the matrix units -/

section Matrix

variable {N : ℕ} [Nontrivial (Fin N)]

omit [Nontrivial (Fin N)] in
theorem unit_mul_unit (r s t u : Fin N) :
    unit (r, s) * unit (t, u) = if s = t then unit (r, u) else 0 := by
  by_cases h : s = t
  · subst h
    rw [ite_eq_left rfl]
    simp [unit]
  · rw [ite_eq_right h]
    simp [unit, Matrix.single_mul_single_of_ne _ _ _ _ h]

omit [Nontrivial (Fin N)] in
theorem trace_unit (r s : Fin N) : Matrix.trace (unit (r, s)) = if r = s then (1 : ℂ) else 0 := by
  by_cases h : r = s
  · subst h
    rw [ite_eq_left rfl]
    simp [unit]
  · rw [ite_eq_right h]
    simp [unit, Matrix.trace_single_eq_of_ne _ _ _ h]

/-- The brackets of the traceless parts of the matrix units. -/
theorem lie_proj_unit (r s t u : Fin N) :
    ⁅proj (unit (r, s)), proj (unit (t, u))⁆ =
      (if s = t then proj (unit (r, u)) else 0) - (if u = r then proj (unit (t, s)) else 0) := by
  rw [lie_proj, proj_val, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    sub_sub_sub_cancel_right, unit_mul_unit, unit_mul_unit, map_sub]
  congr 1
  · split_ifs
    · rfl
    · exact map_zero _
  · split_ifs
    · rfl
    · exact map_zero _

/-- The trace form on the traceless parts of the matrix units. -/
theorem form_proj_unit (r s t u : Fin N) :
    MatrixCurrent.form (Fin N) (proj (unit (r, s))) (proj (unit (t, u))) = kd N r s t u := by
  rw [pair_proj, proj_val, sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub, Matrix.trace_smul,
    unit_mul_unit, trace_unit, trace_unit, kd, Fintype.card_fin]
  by_cases h1 : s = t
  · subst h1
    rw [ite_eq_left rfl, trace_unit]
    by_cases h2 : u = r
    · subst h2
      by_cases h3 : u = s
      · subst h3
        simp
      · have h3' : ¬ s = u := fun h => h3 h.symm
        simp [h3, h3']
    · have h2' : ¬ r = u := fun h => h2 h.symm
      by_cases h3 : r = s
      · subst h3
        simp [h2, h2']
      · simp [h2, h2', h3]
  · rw [ite_eq_right h1, Matrix.trace_zero]
    by_cases h3 : r = s
    · subst h3
      by_cases h4 : t = u
      · subst h4
        simp [h1]
      · simp [h1, h4]
    · simp [h1, h3]

theorem proj_one : proj (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  apply Subtype.ext
  rw [proj_val, Matrix.trace_one, div_self card_ne, one_smul, sub_self]
  rfl

omit [Nontrivial (Fin N)] in
theorem sum_unit_diag : ∑ t : Fin N, unit (t, t) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  rw [Matrix.sum_apply]
  have h : ∀ t : Fin N, unit (t, t) i j = if i = t then (if i = j then (1 : ℂ) else 0) else 0 := by
    intro t
    rw [unit, Matrix.single_apply]
    by_cases h1 : i = t
    · subst h1
      by_cases h2 : i = j
      · subst h2
        simp
      · simp [h2]
    · have h1' : ¬ t = i := fun h => h1 h.symm
      simp [h1, h1']
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
    Matrix.one_apply]

end Matrix

/-- **The products of the currents of a module with a vacuum**, from the relations of the
affine algebra. -/
theorem op_creation {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ} {v : M} (A : VacuumCurrents κ k v)
    (x y : 𝔤) (j : ℕ) :
    A.op (j : ℤ) x (A.op (-1) y v) =
      if j = 0 then A.op (-1) ⁅x, y⁆ v else if j = 1 then (k * κ x y) • v else 0 := by
  rw [A.comm, A.vacuum (j : ℤ) (Int.natCast_nonneg j), map_zero, zero_add]
  by_cases h0 : j = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_right (by norm_num), zero_smul, add_zero]
    rfl
  · rw [ite_eq_right h0, A.vacuum ((j : ℤ) + -1) (by omega), zero_add]
    by_cases h1 : j = 1
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left (by norm_num)]
      congr 1
      push_cast
      ring
    · rw [ite_eq_right h1, ite_eq_right (by omega), zero_smul]

/-! ## §2  The affine algebra -/

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)

/-- `V^ℓ(𝔰𝔩_{n+2})` as a super vertex algebra. -/
abbrev affSVA : SuperVertexAlgebra (Vacuum (slD n) ℓ) :=
  (affineVOA (slD n) ℓ hℓ).toPreVertexAlgebra.toSuper

theorem affSVA_vacuum : (affSVA n ℓ hℓ).vacuum = vacuumA (slD n) ℓ := rfl

/-- The current of an element of `𝔰𝔩_{n+2}`. -/
def cur (x : sl (Fin (n + 2)) ℂ) : Vacuum (slD n) ℓ :=
  (universal (slD n) ℓ).op (-1) x (vacuumA (slD n) ℓ)

theorem cur_sub (x y : sl (Fin (n + 2)) ℂ) : cur n ℓ (x - y) = cur n ℓ x - cur n ℓ y := by
  rw [cur, map_sub, LinearMap.sub_apply]
  rfl

theorem cur_zero : cur n ℓ 0 = 0 := by
  rw [cur, map_zero, LinearMap.zero_apply]

theorem cur_sum {ι : Type*} (S : Finset ι) (f : ι → sl (Fin (n + 2)) ℂ) :
    cur n ℓ (∑ i ∈ S, f i) = ∑ i ∈ S, cur n ℓ (f i) := by
  rw [cur, map_sum, LinearMap.sum_apply]
  rfl

/-- The modes of a current are the operators of the affine algebra. -/
theorem cur_realized (x : sl (Fin (n + 2)) ℂ) (m : ℤ) :
    mode ((affSVA n ℓ hℓ).Y (cur n ℓ x)) m = (universal (slD n) ℓ).op m x :=
  universal_realized (slD n) ℓ hℓ m x

/-- **The products of two currents.** -/
theorem cur_mode_cur (x y : sl (Fin (n + 2)) ℂ) (j : ℕ) :
    mode ((affSVA n ℓ hℓ).Y (cur n ℓ x)) j (cur n ℓ y) =
      if j = 0 then cur n ℓ ⁅x, y⁆
      else if j = 1 then (ℓ * MatrixCurrent.form (Fin (n + 2)) x y) • vacuumA (slD n) ℓ
      else 0 :=
  (congrArg (fun f => f (cur n ℓ y)) (cur_realized n ℓ hℓ x j)).trans
    (op_creation (universal (slD n) ℓ) x y j)

theorem cur_ite_sub (p q : Prop) [Decidable p] [Decidable q] (a b : sl (Fin (n + 2)) ℂ) :
    cur n ℓ ((if p then a else 0) - (if q then b else 0)) =
      (if p then cur n ℓ a else 0) - (if q then cur n ℓ b else 0) := by
  rw [cur_sub]
  congr 1
  · split_ifs
    · rfl
    · exact cur_zero n ℓ
  · split_ifs
    · rfl
    · exact cur_zero n ℓ

/-- The products of two currents, with the bracket and the form given. -/
theorem cur_mode_cur_of (x y z : sl (Fin (n + 2)) ℂ) (c : ℂ) (v : Vacuum (slD n) ℓ)
    (hz : ⁅x, y⁆ = z) (hc : MatrixCurrent.form (Fin (n + 2)) x y = c) (hv : cur n ℓ z = v)
    (j : ℕ) :
    mode ((affSVA n ℓ hℓ).Y (cur n ℓ x)) j (cur n ℓ y) =
      if j = 0 then v else if j = 1 then (ℓ * c) • (affSVA n ℓ hℓ).vacuum else 0 := by
  subst hz hc hv
  exact cur_mode_cur n ℓ hℓ x y j

/-- **The products of the currents of the traceless parts of the matrix units.** -/
theorem cur_J_J (r s t u : Fin (n + 2)) (j : ℕ) :
    mode ((affSVA n ℓ hℓ).Y (cur n ℓ (proj (unit (r, s))))) j (cur n ℓ (proj (unit (t, u)))) =
      if j = 0 then (if s = t then cur n ℓ (proj (unit (r, u))) else 0) -
        (if u = r then cur n ℓ (proj (unit (t, s))) else 0)
      else if j = 1 then (ℓ * kd (n + 2) r s t u) • (affSVA n ℓ hℓ).vacuum else 0 :=
  cur_mode_cur_of n ℓ hℓ (proj (unit (r, s))) (proj (unit (t, u))) _ _ _
    (lie_proj_unit r s t u) (form_proj_unit r s t u)
    (cur_ite_sub n ℓ (s = t) (u = r) (proj (unit (r, u))) (proj (unit (t, s)))) j

/-! ## §3  The ghosts and the complex -/

/-- The number of pairs of ghosts, minus one. -/
def ghN (n : ℕ) : ℕ := Fintype.card (Root (n + 2)) - 1

theorem card_root_pos (n : ℕ) : 0 < Fintype.card (Root (n + 2)) :=
  Fintype.card_pos_iff.mpr ⟨⟨(0, 1), Fin.zero_lt_one⟩⟩

/-- The positive roots, numbered. -/
def rootEquiv (n : ℕ) : Root (n + 2) ≃ Fin (ghN n + 1) :=
  (Fintype.equivFin (Root (n + 2))).trans (finCongr (by
    have := card_root_pos n
    rw [ghN]
    omega))

/-- The ghosts: one pair for every positive root. -/
abbrev ghM (n : ℕ) : ComplexFermion.Model (ghN n + 1) := ComplexFermion.fock (ghN n)

theorem affSVA_compatible : TensorVA.ParityCompatible (affSVA n ℓ hℓ) :=
  DSMor.parityCompatible_toSuper _

theorem ds_gradingHyp : TensorVA.TensorGradingHyp (affSVA n ℓ hℓ) (ghM n).W :=
  DSMor.tensorGradingHyp_of_natSupported _ _
    (DSMor.natSupported_toSuper _ (affineVOA (slD n) ℓ hℓ).positivity) (ghM n).supported

/-- **The complex** `V^ℓ(𝔰𝔩_{n+2}) ⊗ (bc)^{(n+2)(n+1)/2}`, as a super vertex algebra. -/
abbrev dsSVA : SuperVertexAlgebra (Vacuum (slD n) ℓ ⊗[ℂ] (ghM n).V) :=
  TensorVA.tensorSVA (affSVA n ℓ hℓ) (ghM n).W (affSVA_compatible n ℓ hℓ) (ghM n).compatible
    (ds_gradingHyp n ℓ hℓ)

/-- **The data of the complex of `V^ℓ(𝔰𝔩_{n+2})`**: the currents of the traceless parts of the
matrix units, and one pair of ghosts for every positive root. -/
def dsData : Data (dsSVA n ℓ hℓ) (n + 2) ℓ :=
  Data.ofTensor (affSVA n ℓ hℓ) (ghM n).W (affSVA_compatible n ℓ hℓ) (ghM n).compatible
    (ds_gradingHyp n ℓ hℓ) (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) ℓ hℓ))
    (ghM n).fields (rootEquiv n) ℓ (fun r s => cur n ℓ (proj (unit (r, s))))
    (fun _ _ => DSMor.mem_parity_zero_toSuper _ _) (cur_J_J n ℓ hℓ)

theorem dsData_J (r s : Fin (n + 2)) :
    (dsData n ℓ hℓ).J r s = cur n ℓ (proj (unit (r, s))) ⊗ₜ[ℂ] (ghM n).W.vacuum := rfl

/-- **The diagonal currents add up to zero.** -/
theorem dsData_trace : ∑ t, (dsData n ℓ hℓ).J t t = 0 := by
  have h : ∀ t : Fin (n + 2), (dsData n ℓ hℓ).J t t =
      cur n ℓ (proj (unit (t, t))) ⊗ₜ[ℂ] (ghM n).W.vacuum := fun t => rfl
  rw [Finset.sum_congr rfl fun t _ => h t, ← TensorProduct.sum_tmul, ← cur_sum, ← map_sum,
    sum_unit_diag, proj_one, cur_zero, TensorProduct.zero_tmul]

/-- **The Drinfeld–Sokolov differential of `V^ℓ(𝔰𝔩_{n+2})`**, for the principal character:
an odd derivation of all products, of square zero.  Its cohomology
`(dsDifferential n ℓ hℓ).Coh` is the principal Drinfeld–Sokolov reduction. -/
def dsDifferential : BRST.Differential (dsSVA n ℓ hℓ) := (dsData n ℓ hℓ).differential 1

end

end VOA.DSSln
