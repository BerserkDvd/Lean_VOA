/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnKoszul

/-!
# The principal grading of the Drinfeld–Sokolov complex of `𝔰𝔩_N`

The zero mode `Dρ` of the hatted current `∑_t t Ĵ_tt` grades the complex: its commutator with
a mode of the hatted current `Ĵ_rs` is `r − s` times that mode, with a mode of a ghost `c^ab`
it is `b − a` times that mode, and it kills the vacuum.  So the monomials in the hatted
generators are eigenvectors of `Dρ` (`Dρ_hatState`), with eigenvalue their *depth*
(`hatDepth`): the diagonal hatted currents have depth zero, the hatted currents below the
diagonal and the ghosts `c` positive depth.

The differential `Q = Q₁` of the principal character is `Q₀ + Q'`, where `Q₀` is the differential
of the zero character, which commutes with `Dρ` and with the modes of the diagonal hatted
currents and kills the vacuum, and `Q'` is a sum of zero modes of ghosts `c` of depth one
(`Q_one_eq`).

## Main declarations

* `DSSln.zero_mode_comm` — the commutator with a zero mode.
* `DSSln.Shift`, `Shift.mul`, `Shift.pow`, `Shift.list_prod`, `Shift.sprod` — operators that
  shift the eigenvalues of an operator.
* `DSSln.Data.hρ`, `Dρ`, `shift_Jhat`, `shift_J`, `shift_b`, `shift_c` — the grading.
* `DSSln.depthSp`, `Data.shift_gen₂`, `hatDepth`, `Data.Dρ_hatState` — **the monomials in the
  hatted generators are eigenvectors.**
* `DSSln.Data.Qc`, `Q_one_eq`, `shift_Q_zero`, `shift_Qc`, `Q_zero_Jhat_diag`,
  `Q_zero_comm_diag` — the two parts of the differential.
-/

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc Sl2SemiInfinite

/-! ## §1  Zero modes and shifts -/

section General

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The commutator with a zero mode** is the mode of the zero product. -/
theorem zero_mode_comm {V : SuperVertexAlgebra M} (H : TranslationCovariant V) {p q : ZMod 2}
    {u v : M} (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (n : ℤ) (x : M) :
    mode (V.Y u) 0 (mode (V.Y v) n x) =
      koszul p q • mode (V.Y v) n (mode (V.Y u) 0 x) + mode (V.Y (mode (V.Y u) 0 v)) n x := by
  obtain ⟨K, hK⟩ := V.regularity u v
  have h := comm_apply H hu hv (K.toNat + 1) (fun j hj => hK j (by omega)) 0 n x
  rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, gBinom_zero, one_smul,
    Nat.cast_zero, zero_add, sub_zero] at h
  · exact h
  · intro j _
    rw [gBinom_lt le_rfl (by push_cast; omega), zero_smul]

theorem mode_finset_sum {ι : Type*} (S : Finset ι) (f : ι → FormalDist (End ℂ M)) (m : ℤ) :
    mode (∑ i ∈ S, f i) m = ∑ i ∈ S, mode (f i) m := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mode_zero]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mode_add, ih]

/-- `A` shifts the eigenvalues of `D` by `δ`. -/
def Shift (D A : End ℂ M) (δ : ℂ) : Prop := ∀ x, D (A x) = A (D x) + δ • A x

namespace Shift

variable {D A B : End ℂ M} {δ ε : ℂ}

theorem one : Shift D 1 0 := fun x => by
  rw [Module.End.one_apply, Module.End.one_apply, zero_smul, add_zero]

theorem zero (δ : ℂ) : Shift D 0 δ := fun x => by
  rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

theorem mul (hA : Shift D A δ) (hB : Shift D B ε) : Shift D (A * B) (δ + ε) := fun x => by
  rw [Module.End.mul_apply, Module.End.mul_apply, hA, hB, map_add, map_smul, add_smul]
  abel

theorem pow (hA : Shift D A δ) : ∀ k : ℕ, Shift D (A ^ k) (k * δ)
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one
  | k + 1 => by
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (pow hA k).mul hA

theorem add (hA : Shift D A δ) (hB : Shift D B δ) : Shift D (A + B) δ := fun x => by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hA, hB, smul_add]
  abel

theorem sub (hA : Shift D A δ) (hB : Shift D B δ) : Shift D (A - B) δ := fun x => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hA, hB, smul_sub]
  abel

theorem smul (c : ℂ) (hA : Shift D A δ) : Shift D (c • A) δ := fun x => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hA, smul_add, smul_comm c δ]

theorem sum {ι : Type*} (S : Finset ι) {A : ι → End ℂ M} (h : ∀ i ∈ S, Shift D (A i) δ) :
    Shift D (∑ i ∈ S, A i) δ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero δ
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem congr (hA : Shift D A δ) (h : δ = ε) : Shift D A ε := h ▸ hA

theorem list_prod {ι : Type*} (A : ι → End ℂ M) (δ : ι → ℂ) (h : ∀ i, Shift D (A i) (δ i)) :
    ∀ L : List ι, Shift D (L.map A).prod (L.map δ).sum
  | [] => by
    rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil]
    exact one
  | i :: L => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (h i).mul (list_prod A δ h L)

/-- An eigenvector goes to an eigenvector. -/
theorem apply_eigen (hA : Shift D A δ) {x : M} {μ : ℂ} (hx : D x = μ • x) :
    D (A x) = (μ + δ) • A x := by
  rw [hA, hx, map_smul, add_smul]

end Shift

theorem Shift.sprod {Λ : Type*} [LinearOrder Λ] {T : Type*} [AddZeroClass T] {D : End ℂ M}
    {G : Λ → T → End ℂ M} (ρ : Λ → T → ℕ) (h : ∀ l t, Shift D (G l t) (ρ l t)) (κ : Λ →₀ T) :
    Shift D (KoszulSlots.sprod G κ) (∑ l ∈ κ.support, ρ l (κ l) : ℕ) := by
  have hL := Shift.list_prod (fun l => G l (κ l)) (fun l => ((ρ l (κ l) : ℕ) : ℂ))
    (fun l => h l (κ l)) (κ.support.sort (· ≤ ·))
  refine hL.congr ?_
  rw [← sum_map_sort κ.support fun l => ρ l (κ l), Nat.cast_list_sum, List.map_map]
  rfl

end General

/-! ## §2  The grading operator -/

variable {N : ℕ}

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- The current of the principal grading, `∑_t t Ĵ_tt`. -/
noncomputable def hρ : M := ∑ t : Fin N, (t.val : ℂ) • D.Jhat t t

theorem hρ_even : D.hρ ∈ W.parity 0 :=
  Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (D.Jhat_even t t)

/-- **The principal grading operator**, the zero mode of `∑_t t Ĵ_tt`. -/
noncomputable def Dρ : End ℂ M := mode (W.Y D.hρ) 0

theorem Dρ_eq : D.Dρ = ∑ t : Fin N, (t.val : ℂ) • mode (W.Y (D.Jhat t t)) 0 := by
  rw [Dρ, hρ, map_sum, mode_finset_sum]
  simp only [map_smul, mode_smul]

theorem Dρ_vacuum : D.Dρ W.vacuum = 0 := (W.creation _).2 0 le_rfl

theorem sum_weight_sub (a b : Fin N) :
    ∑ t : Fin N, (t.val : ℂ) * ((if t = a then (1 : ℂ) else 0) - (if t = b then 1 else 0)) =
      (a.val : ℂ) - b.val := by
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- A vector, weighted by the differences of two Kronecker deltas. -/
theorem sum_weight_smul (a b : Fin N) (y : M) :
    ∑ t : Fin N, (t.val : ℂ) • ((if t = a then y else 0) - (if t = b then y else 0)) =
      ((a.val : ℂ) - b.val) • y := by
  have e : ∀ (P : Prop) [Decidable P], (if P then y else 0) = (if P then (1 : ℂ) else 0) • y :=
    fun P _ => by split_ifs <;> simp
  rw [← sum_weight_sub a b, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [e, e, ← sub_smul, smul_smul]

/-- **The grading shifts the modes of a hatted current of `𝔟₋` by `r − s`.** -/
theorem shift_Jhat {r s : Fin N} (hsr : s ≤ r) (m : ℤ) :
    Shift D.Dρ (mode (W.Y (D.Jhat r s)) m) ((r.val : ℂ) - s.val) := fun x => by
  have h : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.Jhat r s)) m x) =
      mode (W.Y (D.Jhat r s)) m (mode (W.Y (D.Jhat t t)) 0 x) +
        ((if t = r then mode (W.Y (D.Jhat r s)) m x else 0) -
          (if t = s then mode (W.Y (D.Jhat r s)) m x else 0)) := by
    intro t
    rw [D.comm_Jhat_Jhat le_rfl hsr 0 m x, zero_add, Int.cast_zero, zero_mul, ite_self,
      zero_smul, add_zero, map_sub, mode_sub, LinearMap.sub_apply]
    congr 2
    · by_cases ht : t = r
      · subst ht
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right ht, ite_eq_right ht, map_zero, mode_zero, LinearMap.zero_apply]
    · by_cases ht : s = t
      · subst ht
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right ht, ite_eq_right (Ne.symm ht), map_zero, mode_zero,
          LinearMap.zero_apply]
  rw [Dρ_eq, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, h, smul_add, Finset.sum_add_distrib, map_smul]
  rw [sum_weight_smul]

/-- The grading shifts the modes of a ghost `c^ab` by `b − a`. -/
theorem shift_c (a b : Fin N) (m : ℤ) :
    Shift D.Dρ (mode (W.Y (D.c a b)) m) ((b.val : ℂ) - a.val) := by
  by_cases hab : a < b
  · intro x
    have h : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.c a b)) m x) =
        mode (W.Y (D.c a b)) m (mode (W.Y (D.Jhat t t)) 0 x) +
          ((if t = b then mode (W.Y (D.c a b)) m x else 0) -
            (if t = a then mode (W.Y (D.c a b)) m x else 0)) := by
      intro t
      rw [D.comm_Jhat_c t t a b 0 m x, zero_add, ite_eq_left hab, map_sub, mode_sub,
        LinearMap.sub_apply]
      congr 2
      · by_cases ht : t = b
        · subst ht
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right ht, ite_eq_right ht, map_zero, mode_zero, LinearMap.zero_apply]
      · by_cases ht : t = a
        · subst ht
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right ht, ite_eq_right ht, map_zero, mode_zero, LinearMap.zero_apply]
    rw [Dρ_eq, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smul_apply, h, smul_add, Finset.sum_add_distrib, map_smul]
    rw [sum_weight_smul]
  · rw [D.c_of_not_lt hab, map_zero, mode_zero]
    exact Shift.zero _

/-- The grading shifts the modes of a ghost `b_ab` by `a − b`. -/
theorem shift_b (a b : Fin N) (m : ℤ) :
    Shift D.Dρ (mode (W.Y (D.b a b)) m) ((a.val : ℂ) - b.val) := by
  by_cases hab : a < b
  · intro x
    have h : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.b a b)) m x) =
        mode (W.Y (D.b a b)) m (mode (W.Y (D.Jhat t t)) 0 x) +
          ((if t = a then mode (W.Y (D.b a b)) m x else 0) -
            (if t = b then mode (W.Y (D.b a b)) m x else 0)) := by
      intro t
      rw [D.comm_Jhat_b t t a b 0 m x, zero_add, ite_eq_left hab, map_sub, mode_sub,
        LinearMap.sub_apply]
      congr 2
      · by_cases ht : t = a
        · subst ht
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right ht, ite_eq_right ht, map_zero, mode_zero, LinearMap.zero_apply]
      · by_cases ht : t = b
        · subst ht
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right ht, ite_eq_right ht, map_zero, mode_zero, LinearMap.zero_apply]
    rw [Dρ_eq, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smul_apply, h, smul_add, Finset.sum_add_distrib, map_smul]
    rw [sum_weight_smul]
  · rw [D.b_of_not_lt hab, map_zero, mode_zero]
    exact Shift.zero _

/-- The grading on a state with a shifting mode of index `−1`. -/
theorem Dρ_state {u : M} {δ : ℂ} (h : Shift D.Dρ (mode (W.Y u) (-1)) δ) : D.Dρ u = δ • u := by
  have e := h.apply_eigen (x := W.vacuum) (μ := 0) (by rw [D.Dρ_vacuum, zero_smul])
  rwa [zero_add, (W.creation u).1] at e

/-- The grading shifts the modes of a current `J_rs` by `r − s`. -/
theorem shift_J (r s : Fin N) (m : ℤ) :
    Shift D.Dρ (mode (W.Y (D.J r s)) m) ((r.val : ℂ) - s.val) := fun x => by
  have h0 : mode (W.Y D.hρ) 0 (D.J r s) = ((r.val : ℂ) - s.val) • D.J r s := by
    have e : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) 0 (D.J r s) =
        (if t = r then D.J r s else 0) - (if t = s then D.J r s else 0) := by
      intro t
      have h1 := D.J_J t t r s 0
      have h2 := D.Gam_mode_J t t r s 0
      rw [Nat.cast_zero] at h1 h2
      rw [Jhat, map_add, mode_add, LinearMap.add_apply, h1, h2, add_zero, ite_eq_left rfl]
      congr 1
      · by_cases ht : t = r
        · subst ht
          rfl
        · rw [ite_eq_right ht, ite_eq_right ht]
      · by_cases ht : s = t
        · subst ht
          rfl
        · rw [ite_eq_right ht, ite_eq_right (Ne.symm ht)]
    have h3 := congrArg (fun A : End ℂ M => A (D.J r s)) D.Dρ_eq
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, e] at h3
    rw [← sum_weight_smul, ← h3]
    rfl
  have h := zero_mode_comm D.H D.hρ_even (D.J_even r s) m x
  rw [koszul_zero_left, one_smul, h0, map_smul, mode_smul, LinearMap.smul_apply] at h
  exact h

/-! ## §3  The monomials in the hatted generators are eigenvectors -/

/-- A sum along a diagonal of hatted currents shifts by the depth of the diagonal. -/
theorem shift_hd (p m' : ℕ) (n : ℤ) : Shift D.Dρ (mode (W.Y (hd D.Jhat p m')) n) (p : ℂ) := by
  rw [hd, map_sum, mode_finset_sum]
  refine Shift.sum _ fun r _ => ?_
  rw [map_sum, mode_finset_sum]
  refine Shift.sum _ fun s _ => ?_
  by_cases h : r.val = s.val + p ∧ s.val < m'
  · rw [ite_eq_left h]
    refine (D.shift_Jhat (Fin.le_def.mpr (by omega)) n).congr ?_
    rw [h.1]
    push_cast
    ring
  · rw [ite_eq_right h, map_zero, mode_zero]
    exact Shift.zero _

end Data

/-- The depth of a hatted generator. -/
def depthSp : Sp N → ℕ
  | Sp.e _ => 0
  | Sp.b _ => 0
  | Sp.x γ => γ.ht - 1
  | Sp.c γ => γ.ht
  | Sp.p d => d.val + 1

/-- The depth of a monomial in the hatted generators. -/
def hatDepth (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) : ℕ :=
  pairRank (rkX depthSp) (rkC depthSp) κ₂ + powRank (rkP depthSp) ω

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- **The grading shifts the modes of a hatted generator by its depth.** -/
theorem shift_gen₂ (u : Sp N) (n : ℤ) :
    Shift D.Dρ (mode (W.Y (D.gen₂ u)) n) (depthSp u : ℂ) := by
  cases u with
  | e γ =>
    change Shift D.Dρ (mode (W.Y 0) n) _
    rw [map_zero, mode_zero]
    exact Shift.zero _
  | b γ =>
    change Shift D.Dρ (mode (W.Y 0) n) _
    rw [map_zero, mode_zero]
    exact Shift.zero _
  | x γ => exact D.shift_hd _ _ n
  | c γ =>
    refine (D.shift_c γ.i γ.j n).congr ?_
    have h : γ.i.val < γ.j.val := γ.lt
    change (γ.j.val : ℂ) - γ.i.val = ((γ.j.val - γ.i.val : ℕ) : ℂ)
    rw [Nat.cast_sub h.le]
  | p d => exact D.shift_hd _ _ n

theorem shift_op (x : Sp N × ℕ) : Shift D.Dρ (op W D.gen₂ x) (depthSp x.1 : ℂ) :=
  D.shift_gen₂ x.1 _

theorem shift_pairOp (l : Slot N) (t : ℕ × Fin 2) :
    Shift D.Dρ (pairOp (slotX W D.gen₂) (slotC W D.gen₂) l t)
      ((t.1 * rkX depthSp l + t.2.val * rkC depthSp l : ℕ) : ℂ) := by
  have h := ((D.shift_op (Sp.x (ofLex l).1, (ofLex l).2)).pow t.1).mul
    ((D.shift_op (Sp.c (ofLex l).1, (ofLex l).2)).pow t.2.val)
  refine h.congr ?_
  push_cast
  rfl

theorem shift_powOp (ν : Slot3 N) (k : ℕ) :
    Shift D.Dρ (powOp (slotP W D.gen₂) ν k) ((k * rkP depthSp ν : ℕ) : ℂ) := by
  refine ((D.shift_op (Sp.p (ofLex ν).1, (ofLex ν).2)).pow k).congr ?_
  push_cast
  rfl

/-- **The monomials in the hatted generators are eigenvectors of the grading**, with
eigenvalue their depth. -/
theorem Dρ_hatState (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.Dρ (D.hatState κ₂ ω) = (hatDepth κ₂ ω : ℂ) • D.hatState κ₂ ω := by
  have h3 := (Shift.sprod (fun ν k => k * rkP depthSp ν) D.shift_powOp ω).apply_eigen
    (x := W.vacuum) (μ := 0) (by rw [D.Dρ_vacuum, zero_smul])
  have h2 := (Shift.sprod (fun l (t : ℕ × Fin 2) => t.1 * rkX depthSp l + t.2.val * rkC depthSp l)
    D.shift_pairOp κ₂).apply_eigen h3
  rw [hatState, h2, hatDepth, pairRank, powRank]
  congr 1
  push_cast
  ring

/-! ## §4  The two parts of the differential -/

theorem chi_zero (r s : Fin N) : chi (0 : ℂ) r s = 0 := by
  unfold chi
  split_ifs <;> rfl

theorem q_eq (χ : ℂ) : D.q χ = D.q 0 + ∑ r, ∑ s, chi χ r s • D.c r s := by
  have h : ∀ (χ' : ℂ) (r s : Fin N), mode (W.Y (D.Jchi χ' r s)) (-1) (D.c r s) =
      mode (W.Y (D.J r s)) (-1) (D.c r s) + chi χ' r s • D.c r s := by
    intro χ' r s
    rw [D.Jchi_mode, ite_eq_left rfl]
  simp only [q, h, Finset.sum_add_distrib, chi_zero, zero_smul, add_zero]
  abel

/-- The part of the differential of the character: the zero modes of the ghosts `c` of the
simple roots. -/
noncomputable def Qc : End ℂ M := mode (W.Y (∑ r, ∑ s, chi (1 : ℂ) r s • D.c r s)) 0

/-- **The differential of the principal character** is that of the zero character plus the
zero modes of the ghosts of the simple roots. -/
theorem Q_one_eq : D.Q 1 = D.Q 0 + D.Qc := by
  rw [Q, Q, D.q_eq 1, map_add, mode_add]
  rfl

theorem shift_Qc : Shift D.Dρ D.Qc 1 := by
  rw [Qc, map_sum, mode_finset_sum]
  refine Shift.sum _ fun r _ => ?_
  rw [map_sum, mode_finset_sum]
  refine Shift.sum _ fun s _ => ?_
  rw [map_smul, mode_smul]
  by_cases h : s.val = r.val + 1
  · refine Shift.smul _ ((D.shift_c r s 0).congr ?_)
    rw [h]
    push_cast
    ring
  · rw [chi, ite_eq_right h, zero_smul]
    exact Shift.zero _

theorem Dρ_c (a b : Fin N) : D.Dρ (D.c a b) = ((b.val : ℂ) - a.val) • D.c a b :=
  D.Dρ_state (D.shift_c a b (-1))

theorem Dρ_b (a b : Fin N) : D.Dρ (D.b a b) = ((a.val : ℂ) - b.val) • D.b a b :=
  D.Dρ_state (D.shift_b a b (-1))

/-- The differential of the zero character has depth zero. -/
theorem Dρ_q_zero : D.Dρ (D.q 0) = 0 := by
  have h1 : ∀ r s : Fin N, D.Dρ (mode (W.Y (D.Jchi 0 r s)) (-1) (D.c r s)) = 0 := by
    intro r s
    rw [D.Jchi_mode, chi_zero, zero_smul, add_zero,
      (D.shift_J r s (-1)).apply_eigen (D.Dρ_c r s)]
    have e : (((s.val : ℂ) - r.val) + ((r.val : ℂ) - s.val)) = 0 := by ring
    rw [e, zero_smul]
  have h2 : ∀ i j k : Fin N, D.Dρ (D.C i j (D.C j k (D.b i k))) = 0 := by
    intro i j k
    rw [(D.shift_c i j (-1)).apply_eigen ((D.shift_c j k (-1)).apply_eigen (D.Dρ_b i k))]
    have e : ((i.val : ℂ) - k.val + ((k.val : ℂ) - j.val)) + ((j.val : ℂ) - i.val) = 0 := by ring
    rw [e, zero_smul]
  rw [q, map_sub, map_sum, cub, map_sum]
  simp only [map_sum, h1, h2, Finset.sum_const_zero, sub_zero]

/-- The differential of the zero character commutes with the grading. -/
theorem shift_Q_zero : Shift D.Dρ (D.Q 0) 0 := fun x => by
  have h := zero_mode_comm D.H D.hρ_even (D.q_odd 0) 0 x
  rw [koszul_zero_left, one_smul] at h
  have e : mode (W.Y D.hρ) 0 (D.q 0) = 0 := D.Dρ_q_zero
  rw [e, map_zero, mode_zero, LinearMap.zero_apply, add_zero] at h
  rw [zero_smul, add_zero]
  exact h

/-- The differential of the zero character kills the diagonal hatted currents. -/
theorem Q_zero_Jhat_diag (t : Fin N) : D.Q 0 (D.Jhat t t) = 0 := by
  rw [D.Q_Jhat_diag 0 t]
  simp only [chi_zero, zero_smul, Finset.sum_const_zero, sub_zero]

/-- **The differential of the zero character commutes with the modes of the diagonal hatted
currents.** -/
theorem Q_zero_comm_diag (t : Fin N) (n : ℤ) (x : M) :
    D.Q 0 (mode (W.Y (D.Jhat t t)) n x) = mode (W.Y (D.Jhat t t)) n (D.Q 0 x) := by
  have h := zero_mode_comm D.H (D.q_odd 0) (D.Jhat_even t t) n x
  rw [koszul_zero_right, one_smul] at h
  change D.Q 0 _ = _ + mode (W.Y (D.Q 0 (D.Jhat t t))) n x at h
  rw [h, D.Q_zero_Jhat_diag, map_zero, mode_zero, LinearMap.zero_apply, add_zero]
  rfl

theorem Q_zero_vacuum : D.Q 0 W.vacuum = 0 := (W.creation _).2 0 le_rfl

end Data

end VOA.DSSln
