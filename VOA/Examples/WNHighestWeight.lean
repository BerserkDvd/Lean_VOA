/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Algebra.Polynomial.Sequence
import VOA.Examples.WNConformalWeight
import VOA.Examples.WNGeneric
import VOA.Modules.ThreePoint

/-!
# The highest weights of the Fock modules of `W_N`

Let `N = n + 2` and let `κ = α + 1 ≠ 0` be the level of the bosons.  On the vector `1` of the Fock
module of momentum `p` the zero mode of a homogeneous state `u` of `W_N` is a scalar `χ_p(u)`, and
the modes of `u` that lower the degree are zero.  The function `χ_p : W_N → ℂ` (`Miura.hwChar`) is
the *highest weight* of the Fock module.

* It depends only on the numbers `p_a − aα` with their multiplicities, up to a common shift
  (`Miura.hwChar_dot`, `Miura.hwChar_congr`).  Its values `c_j` on the generators of `W_N` are given
  by `∑_j c_j x (x − α) ⋯ (x − (j − 1)α) = ∏_a (x + p'_a − aα)`, where `p'_a = p_a − (∑_b p_b)/N`
  (`Miura.hwChar_gen`, `Miura.sum_hwCoeff`).  A highest weight is determined by its values on the
  generators, because it is a three-point function of the adjoint module, and `W_N` is spanned by
  the vacuum and the products `u₍₋ₖ₎b` with the generators `u` (`Miura.c1Span_adjoint`).
* It determines these numbers, up to a permutation and a common shift (`Miura.hwChar_eq_iff`).

## Main declarations

* `Miura.ct` — the constant term.
* `Miura.WState`, `Miura.wPoly`, `Miura.wFock_congr`.
* **`Miura.hwChar`**, `hwChar_mode_one`, `ct_mode_zero`, `ct_mode_of_lt`.
* `Miura.wGen`, `Miura.c1Span_adjoint`, `Miura.hwChar_eq_of_gen`.
* `Miura.hwChar_dot`, `Miura.exists_dot_of_hwChar`, **`Miura.hwChar_eq_iff`**.
-/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  The constant term -/

section Const

variable {N : ℕ}

variable (N) in
/-- **The constant term** of a polynomial in the creation modes. -/
def ct : FockN N →ₗ[ℂ] ℂ := (MvPolynomial.aeval fun _ => (0 : ℂ)).toLinearMap

theorem ct_one : ct N 1 = 1 := map_one (MvPolynomial.aeval fun _ => (0 : ℂ))

theorem ct_eq_coeff (x : FockN N) : ct N x = x.coeff 0 := by
  change MvPolynomial.aeval (fun _ => (0 : ℂ)) x = _
  rw [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq]
  rfl

/-- The constant term vanishes on the polynomials of degree different from zero. -/
theorem ct_of_mem {d : ℤ} (hd : d ≠ 0) {x : FockN N} (hx : x ∈ gradingZN N d) : ct N x = 0 := by
  rcases lt_or_ge d 0 with h | h
  · rw [gradingZN_of_neg h, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  · rw [gradingZN_of_nonneg h, mem_gradingWN] at hx
    rw [ct_eq_coeff]
    by_contra h2
    have h3 := hx h2
    rw [map_zero] at h3
    omega

/-- A polynomial of degree zero is its constant term. -/
theorem eq_ct_smul {x : FockN N} (hx : x ∈ gradingZN N 0) : x = ct N x • 1 := by
  rw [gradingZN_zero_eq_span_vacuum, Submodule.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  have h : ct N (vacuumN N) = 1 := ct_one
  rw [map_smul, h, smul_eq_mul, mul_one]
  rfl

theorem one_mem_gradingZN : (1 : FockN N) ∈ gradingZN N 0 :=
  mem_gradingZN_of_gradingWN (w := 0) (vacuumN_mem_gradingWN N)

end Const

variable (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ)

/-! ## §2  The states of `W_N` and their modes -/

/-- The states of `W_N`, `N = n + 2`. -/
abbrev WState : Type := ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1}

/-- The states of `W_N` as polynomials in the bosons. -/
def wPoly : WState α hα n →ₗ[ℂ] FockN (n + 2) :=
  (subalgebra α hα (n + 2)).carrier.subtype ∘ₗ
    (ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1}).subtype

/-- The vertex operator algebra `W_N`, `N = n + 2`. -/
abbrev wN : VertexOperatorAlgebra (WState α hα n) := wAlgebra α hα (n + 2) (by omega)

variable {α hα n}

theorem wPoly_injective : Function.Injective (wPoly α hα n) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

theorem wPoly_mem (u : WState α hα n) : wPoly α hα n u ∈ wSubmodule α hα (n + 2) :=
  coe_mem_wSubmodule α hα n u

theorem exists_wPoly {P : FockN (n + 2)} (hP : P ∈ wSubmodule α hα (n + 2)) :
    ∃ u : WState α hα n, wPoly α hα n u = P := by
  obtain ⟨x, hx, rfl⟩ := hP
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Every polynomial of `W_N` is the polynomial of exactly one state. -/
theorem existsUnique_wPoly {P : FockN (n + 2)} (hP : P ∈ wSubmodule α hα (n + 2)) :
    ∃! u : WState α hα n, wPoly α hα n u = P := by
  obtain ⟨u, rfl⟩ := exists_wPoly hP
  exact ⟨u, rfl, fun _ h => wPoly_injective h⟩

theorem mem_wN_grading {u : WState α hα n} {s : ℤ} :
    u ∈ (wN α hα n).grading s ↔ wPoly α hα n u ∈ gradingZN (n + 2) s := Iff.rfl

theorem wFock_mode' (p : Fin (n + 2) → ℂ) (u : WState α hα n) (k : ℤ) :
    mode ((wFock α hα n p).YM u) k = mode ((fock α hα p).YM (wPoly α hα n u)) k := rfl

theorem wPoly_mode (u v : WState α hα n) (k : ℤ) : wPoly α hα n (mode ((wN α hα n).Y u) k v) =
    mode ((ambient α hα (n + 2)).Y (wPoly α hα n u)) k (wPoly α hα n v) := by
  have h1 := (wAlgebra_isVOAHom α hα (n + 2) (by omega)).map_smul u k v
  change (subalgebra α hα (n + 2)).carrier.subtype
    ((ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1}).subtype
      ((wN α hα n).smul u k v)) = _
  rw [h1]
  rfl

theorem wPoly_vacuum : wPoly α hα n (wN α hα n).vacuum = 1 :=
  congrArg Subtype.val (wAlgebra_isVOAHom α hα (n + 2) (by omega)).map_vacuum

/-- The modes of `W_N` on a Fock module have the expected degrees. -/
theorem wFock_mode_mem (p : Fin (n + 2) → ℂ) {s d : ℤ} {u : WState α hα n}
    (hu : u ∈ (wN α hα n).grading s) {x : FockN (n + 2)} (hx : x ∈ gradingZN (n + 2) d) (k : ℤ) :
    mode ((wFock α hα n p).YM u) k x ∈ gradingZN (n + 2) (s + d - k - 1) := by
  obtain ⟨K, hK⟩ := LiOp.exists_E_eq_zero (momState_mem α hα p) (wPoly α hα n u)
  rw [wFock_mode', fock_mode_eq_sum α hα p hK]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := (ambient α hα (n + 2)).grading_mode _
    (LiOp.E_mem_grading (momState_mem α hα p) j (mem_wN_grading.mp hu)) x hx (k - j)
  rwa [show s - (j : ℤ) + d - (k - j) - 1 = s + d - k - 1 by ring] at h

/-- **The modes of `W_N` do not change if a constant is added to the momentum.** -/
theorem wFock_congr {p p' : Fin (n + 2) → ℂ} {c : ℂ} (h : ∀ a, p' a = p a + c) (u : WState α hα n)
    (k : ℤ) : mode ((wFock α hα n p').YM u) k = mode ((wFock α hα n p).YM u) k := by
  refine LinearMap.ext fun x => ((wSubmodule_le_of_currents α hα n (vacuum_mem_intertwined _ _ _)
    (fun _ hu _ hv k => product_mem_intertwined hu hv k) ?_ : wSubmodule α hα (n + 2) ≤
      intertwined (fock α hα p') (fock α hα p) LinearMap.id) (wPoly_mem u) k x)
  intro θ hθ k x
  change mode ((fock α hα p').YM (currentStateN (n + 2) θ)) k x =
    mode ((fock α hα p).YM (currentStateN (n + 2) θ)) k x
  rw [fock_currentStateN, fock_currentStateN, fockCur_eq, fockCur_eq]
  have h1 : ∑ a, θ a * p' a = ∑ a, θ a * p a := by
    simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ, zero_mul, add_zero]
  rw [h1]

/-! ## §3  The highest weight -/

/-- The constant term sees only one mode of a homogeneous state on the vector `1`. -/
theorem hw_fin (p : Fin (n + 2) → ℂ) (u : WState α hα n) : (Function.support fun k : ℤ =>
    ct (n + 2) ((WeakIntertwiner.ofModule (wFock α hα n p)).act u k 1)).Finite :=
  WeakIntertwiner.finite_support _ _ _ (wN α hα n).isInternal.submodule_iSup_eq_top
    (fun s u hu => ⟨s - 1, fun k hk => ct_of_mem (d := s + 0 - k - 1) (by omega)
      (wFock_mode_mem p hu one_mem_gradingZN k)⟩) u

variable (α hα n) in
/-- **The highest weight** `χ_p` of the Fock module of momentum `p`. -/
def hwChar (p : Fin (n + 2) → ℂ) : WState α hα n →ₗ[ℂ] ℂ :=
  (WeakIntertwiner.ofModule (wFock α hα n p)).block (ct (n + 2)) 1 (hw_fin p)

theorem hwChar_of_mem (p : Fin (n + 2) → ℂ) {s : ℤ} {u : WState α hα n}
    (hu : u ∈ (wN α hα n).grading s) :
    hwChar α hα n p u = ct (n + 2) (mode ((wFock α hα n p).YM u) (s - 1) 1) :=
  WeakIntertwiner.block_of_unique _ (s - 1) fun k hk => ct_of_mem (d := s + 0 - k - 1) (by omega)
    (wFock_mode_mem p hu one_mem_gradingZN k)

/-- **The zero modes act on the vector `1` by the highest weight.** -/
theorem hwChar_mode_one (p : Fin (n + 2) → ℂ) {s : ℤ} {u : WState α hα n}
    (hu : u ∈ (wN α hα n).grading s) :
    mode ((wFock α hα n p).YM u) (s - 1) 1 = hwChar α hα n p u • 1 := by
  rw [hwChar_of_mem p hu]
  refine eq_ct_smul ?_
  have h := wFock_mode_mem p hu one_mem_gradingZN (s - 1)
  rwa [show s + 0 - (s - 1) - 1 = 0 by ring] at h

/-- The modes that lower the degree kill the vector `1`. -/
theorem mode_one_of_le (p : Fin (n + 2) → ℂ) {s : ℤ} {u : WState α hα n}
    (hu : u ∈ (wN α hα n).grading s) {j : ℤ} (hj : s ≤ j) :
    mode ((wFock α hα n p).YM u) j 1 = 0 := by
  have h := wFock_mode_mem p hu one_mem_gradingZN j
  rwa [gradingZN_of_neg (by omega), Submodule.mem_bot] at h

/-- A property of linear maps that holds on the homogeneous polynomials. -/
theorem linearMap_ext_of_grading {N : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X]
    {f g : FockN N →ₗ[ℂ] X} (h : ∀ d, ∀ y ∈ gradingZN N d, f y = g y) (y : FockN N) :
      f y = g y := by
  have hy : y ∈ ⨆ d, gradingZN N d := by
    rw [gradingZN_iSup_eq_top]
    exact Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | mem d y hy => exact h d y hy
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- The zero modes act on the constant term by the highest weight. -/
theorem ct_mode_zero (p : Fin (n + 2) → ℂ) {s : ℤ} {u : WState α hα n}
    (hu : u ∈ (wN α hα n).grading s) (y : FockN (n + 2)) :
    ct (n + 2) (mode ((wFock α hα n p).YM u) (s - 1) y) = hwChar α hα n p u * ct (n + 2) y := by
  refine linearMap_ext_of_grading (f := ct (n + 2) ∘ₗ mode ((wFock α hα n p).YM u) (s - 1))
    (g := hwChar α hα n p u • ct (n + 2)) (fun d y hy => ?_) y
  change ct (n + 2) (mode ((wFock α hα n p).YM u) (s - 1) y) = hwChar α hα n p u * ct (n + 2) y
  by_cases hd : d = 0
  · subst hd
    rw [eq_ct_smul hy, map_smul, hwChar_mode_one p hu, map_smul, map_smul, map_smul, ct_one]
    simp only [smul_eq_mul]
    ring
  · rw [ct_of_mem hd hy, ct_of_mem hd (d := d), mul_zero]
    have h := wFock_mode_mem p hu hy (s - 1)
    rwa [show s + d - (s - 1) - 1 = d by ring] at h

/-- The modes that raise the degree have no constant term. -/
theorem ct_mode_of_lt (p : Fin (n + 2) → ℂ) {s : ℤ} {u : WState α hα n}
    (hu : u ∈ (wN α hα n).grading s) {j : ℤ} (hj : j < s - 1) (y : FockN (n + 2)) :
    ct (n + 2) (mode ((wFock α hα n p).YM u) j y) = 0 := by
  refine linearMap_ext_of_grading (f := ct (n + 2) ∘ₗ mode ((wFock α hα n p).YM u) j)
    (g := 0) (fun d y hy => ?_) y
  change ct (n + 2) (mode ((wFock α hα n p).YM u) j y) = 0
  rcases lt_or_ge d 0 with h | h
  · rw [gradingZN_of_neg h, Submodule.mem_bot] at hy
    rw [hy, map_zero, map_zero]
  · exact ct_of_mem (by omega) (wFock_mode_mem p hu hy j)

/-- The highest weight does not change if a constant is added to the momentum. -/
theorem hwChar_congr {p p' : Fin (n + 2) → ℂ} {c : ℂ} (h : ∀ a, p' a = p a + c) :
    hwChar α hα n p' = hwChar α hα n p := by
  refine LinearMap.ext fun u => finsum_congr fun k => ?_
  change ct (n + 2) (mode ((wFock α hα n p').YM u) k 1) =
    ct (n + 2) (mode ((wFock α hα n p).YM u) k 1)
  rw [wFock_congr h]

theorem hwChar_vacuum (p : Fin (n + 2) → ℂ) : hwChar α hα n p (wN α hα n).vacuum = 1 := by
  rw [hwChar_of_mem p (wN α hα n).vacuum_mem]
  have h := (wFock α hα n p).act_vacuum (0 - 1) 1
  rw [ite_eq_left (by norm_num)] at h
  rw [show mode ((wFock α hα n p).YM (wN α hα n).vacuum) (0 - 1) 1 = 1 from h, ct_one]

/-! ## §4  The generators -/

variable (α hα n) in
/-- The generator of weight `d + 2` of `W_N`, as a state. -/
def wGen (d : Fin (n + 1)) : WState α hα n :=
  (exists_wPoly (genW_mem_wSubmodule n ⟨α, hα⟩ d)).choose

theorem wPoly_wGen (d : Fin (n + 1)) : wPoly α hα n (wGen α hα n d) = genW n ⟨α, hα⟩ d :=
  (exists_wPoly (genW_mem_wSubmodule n ⟨α, hα⟩ d)).choose_spec

theorem wGen_mem (d : Fin (n + 1)) :
    wGen α hα n d ∈ (wN α hα n).grading ((d.val + 2 : ℕ) : ℤ) := by
  rw [mem_wN_grading, wPoly_wGen]
  have h := DSSln.tseq_ybos_mem_gradingWN (N := n + 2) α (n + 2) (n - d.val) (by omega)
  rw [show n + 2 - (n - d.val) = d.val + 2 by omega] at h
  exact mem_gradingZN_of_gradingWN h

variable (α hα n) in
/-- The words in the generators, as states. -/
def wWord : List (Fin (n + 1) × ℕ) → WState α hα n
  | [] => (wN α hα n).vacuum
  | c :: w => mode ((wN α hα n).Y (wGen α hα n c.1)) (-(c.2 : ℤ) - 1) (wWord w)

theorem wPoly_wWord (w : List (Fin (n + 1) × ℕ)) :
    wPoly α hα n (wWord α hα n w) = word n ⟨α, hα⟩ w := by
  induction w with
  | nil => exact wPoly_vacuum
  | cons c w ih =>
    rw [wWord, wPoly_mode, ih, wPoly_wGen]
    rfl

theorem wWord_mem (w : List (Fin (n + 1) × ℕ)) :
    wWord α hα n w ∈ (wN α hα n).grading (wordWt w : ℤ) := by
  induction w with
  | nil => exact (wN α hα n).vacuum_mem
  | cons c w ih =>
    have h := (wN α hα n).grading_mode _ (wGen_mem c.1) _ ih (-(c.2 : ℤ) - 1)
    have h2 : ((c.1.val + 2 : ℕ) : ℤ) + wordWt w - (-(c.2 : ℤ) - 1) - 1 =
      (wordWt (c :: w) : ℤ) := by
      simp only [wordWt, List.map_cons, List.sum_cons]
      push_cast
      ring
    rwa [h2] at h

/-- **`W_N` is spanned by the vacuum and the products** `u₍₋ₖ₎b` with the generators `u`,
`k ≥ 1`. -/
theorem c1Span_adjoint : (adjointWeakModule (wN α hα n)).C1Span (Set.range (wGen α hα n))
    (wN α hα n).grading (fun _ : Unit => (wN α hα n).vacuum) where
  shift s u hu k d b hb := by
    have h := (wN α hα n).grading_mode u hu b hb k
    rwa [show s + d - k - 1 = d + s - k - 1 by ring] at h
  neg := (wN α hα n).positivity
  top := (wN α hα n).isInternal.submodule_iSup_eq_top
  span d x hx := by
    -- the state is a combination of words of its weight
    have h1 : wPoly α hα n x ∈ Submodule.span ℂ (word n ⟨α, hα⟩ '' {w | (wordWt w : ℤ) = d}) :=
      mem_span_of_homogeneous (fun w => by
        rw [← wPoly_wWord]
        exact wWord_mem w) hx (wSubmodule_le_span_word n ⟨α, hα⟩ (wPoly_mem x))
    have h2 : word n ⟨α, hα⟩ '' {w | (wordWt w : ℤ) = d} =
        wPoly α hα n '' (wWord α hα n '' {w | (wordWt w : ℤ) = d}) := by
      rw [Set.image_image]
      exact Set.image_congr fun w _ => (wPoly_wWord w).symm
    rw [h2, ← Submodule.map_span] at h1
    obtain ⟨y, hy, hxy⟩ := h1
    obtain rfl := wPoly_injective hxy
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ _ ≤ _) hy
    rintro _ ⟨w, hw, rfl⟩
    rcases w with _ | ⟨c, w⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(), rfl⟩)
    · refine Submodule.mem_sup_right (Submodule.subset_span ⟨c.1.val + 2, by omega,
        wGen α hα n c.1, wGen_mem c.1, ⟨c.1, rfl⟩, c.2 + 1, by omega, wordWt w, ?_,
        wWord α hα n w, wWord_mem w, ?_⟩)
      · rw [← show (wordWt (c :: w) : ℤ) = d from hw]
        simp only [wordWt, List.map_cons, List.sum_cons]
        push_cast
        ring
      · rw [wWord, show -((c.2 + 1 : ℕ) : ℤ) = -(c.2 : ℤ) - 1 by push_cast; ring]
        rfl

/-- The highest weight satisfies the relations of a three-point function. -/
theorem hwChar_rel (G : Set (WState α hα n)) (p : Fin (n + 2) → ℂ) :
    (adjointWeakModule (wN α hα n)).Rel G rightRule (hwChar α hα n p) (hwChar α hα n p) :=
  fun s hs u hu _ k hk b => WeakIntertwiner.block_right (hw_fin p)
    (fun j hj b n => ct_mode_of_lt p hu hj _)
    (fun j hj b n => by rw [mode_one_of_le p hu hj, map_zero, map_zero]) hs
    (fun b n => by rw [hwChar_mode_one p hu, map_smul, map_smul, smul_eq_mul]) k hk b

/-- **A highest weight is determined by its values on the generators.** -/
theorem hwChar_eq_of_gen {p p' : Fin (n + 2) → ℂ}
    (h : ∀ d, hwChar α hα n p (wGen α hα n d) = hwChar α hα n p' (wGen α hα n d)) :
    hwChar α hα n p = hwChar α hα n p' := by
  have h1 : (adjointWeakModule (wN α hα n)).Rel (Set.range (wGen α hα n)) rightRule
      (hwChar α hα n p) (hwChar α hα n p') := by
    rintro s hs _ hu ⟨d, rfl⟩ k hk b
    rw [h d]
    exact hwChar_rel (Set.range (wGen α hα n)) p' s hs _ hu ⟨d, rfl⟩ k hk b
  have h2 := ((adjointWeakModule (wN α hα n)).relSpace (Set.range (wGen α hα n)) rightRule
    (hwChar α hα n p)).sub_mem (hwChar_rel _ p) h1
  exact sub_eq_zero.mp (c1Span_adjoint.eq_zero h2 fun _ => by
    rw [LinearMap.sub_apply, hwChar_vacuum, hwChar_vacuum, sub_self])

/-! ## §5  The dependence on the momentum -/

/-- The momentum without its mean, as a sequence. -/
def meanFree (p : Fin (n + 2) → ℂ) (a : ℕ) : ℂ :=
  if h : a < n + 2 then p ⟨a, h⟩ - (∑ b, p b) / ((n + 2 : ℕ) : ℂ) else 0

theorem sum_meanFree (p : Fin (n + 2) → ℂ) : ∑ a ∈ range (n + 2), meanFree p a = 0 := by
  have hN : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_range]
  simp only [meanFree, Fin.is_lt, dite_true, Fin.eta, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN, sub_self]

/-- The values of the highest weight on the generators. -/
theorem hwChar_gen (p : Fin (n + 2) → ℂ) (d : Fin (n + 1)) :
    hwChar α hα n p (wGen α hα n d) = hwCoeff α (meanFree p) (n + 2) (n - d.val) := by
  have h := (tseq_mode_one α hα p DSSln.ybos (meanFree p) (mode_ybos_neg_one α hα)
    (fun a i => by
      by_cases ha : a < n + 2
      · have h1 : (DSSln.ybos a : FockN (n + 2)) =
            currentStateN (n + 2) (DSSln.theta (Fin.rev ⟨a, ha⟩)) := by
          rw [DSSln.ybos, dite_eq_left ha]
          rfl
        have h2 : ∑ b, DSSln.theta (Fin.rev ⟨a, ha⟩) b * p b = meanFree p a := by
          simp only [DSSln.theta, Fin.rev_rev, sub_mul, ite_mul, one_mul, zero_mul,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            ← Finset.mul_sum]
          rw [meanFree, dite_eq_left ha]
          ring
        rw [h1, fock_currentStateN, fockCur_eq, h2, ← map_one MvPolynomial.C,
          oscQ_C _ _ (Int.natCast_nonneg i), zero_add]
        by_cases hi : i = 0
        · rw [ite_eq_left (by exact_mod_cast hi), ite_eq_left hi]
        · rw [ite_eq_right (by exact_mod_cast hi), ite_eq_right hi]
      · rw [DSSln.ybos, dite_eq_right ha, meanFree, dite_eq_right ha, map_zero, mode_zero,
          LinearMap.zero_apply, zero_smul, ite_self]) (n + 2) (n - d.val) (by omega)).2
  rw [hwChar_of_mem p (wGen_mem d), wFock_mode', wPoly_wGen, genW]
  rw [show ((n + 2 : ℕ) : ℤ) - ((n - d.val : ℕ) : ℤ) - 1 = ((d.val + 2 : ℕ) : ℤ) - 1 by
    have := d.isLt
    omega] at h
  rw [h, map_smul, ct_one, smul_eq_mul, mul_one]

/-- The polynomials `x (x − α) ⋯ (x − (j − 1)α)`. -/
def fallSeq (α : ℂ) : Polynomial.Sequence ℂ where
  elems' j := ∏ i ∈ range j, (Polynomial.X - Polynomial.C ((i : ℂ) * α))
  degree_eq' j := by
    rw [Polynomial.degree_prod, Finset.sum_congr rfl fun i _ => Polynomial.degree_X_sub_C _]
    simp

/-- **The generating function determines the coefficients of the highest weight.** -/
theorem hwCoeff_unique {π π' : ℕ → ℂ} {L : ℕ} (h : ∀ x : ℂ,
    ∏ a ∈ range L, (x + π a - a * α) = ∏ a ∈ range L, (x + π' a - a * α)) {j : ℕ} (hj : j ≤ L) :
    hwCoeff α π L j = hwCoeff α π' L j := by
  have h1 : ∑ j ∈ range (L + 1), (hwCoeff α π L j - hwCoeff α π' L j) • (fallSeq α) j = 0 := by
    refine Polynomial.funext fun x => ?_
    have h2 := h x
    rw [← sum_hwCoeff, ← sum_hwCoeff, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Polynomial.eval x (_ • ∏ i ∈ range j, (Polynomial.X - Polynomial.C ((i : ℂ) * α))) = _
    rw [Polynomial.eval_smul, Polynomial.eval_prod, smul_eq_mul, sub_mul]
    simp
  exact sub_eq_zero.mp (linearIndependent_iff'.mp (fallSeq α).linearIndependent _ _ h1 j
    (Finset.mem_range.mpr (by omega)))

/-- The numbers `p_a − aα`, permuted: the momentum `p'` with `p'_a − aα = p_{σ(a)} − σ(a)α`. -/
def dot (α : ℂ) (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 2) → ℂ) (a : Fin (n + 2)) : ℂ :=
  p (σ a) - ((σ a).val : ℂ) * α + (a.val : ℂ) * α

theorem sum_dot (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 2) → ℂ) :
    ∑ a, dot α σ p a = ∑ a, p a := by
  simp only [dot, Finset.sum_add_distrib]
  rw [Equiv.sum_comp σ fun b => p b - (b.val : ℂ) * α, Finset.sum_sub_distrib, sub_add_cancel]

theorem prod_meanFree (p : Fin (n + 2) → ℂ) (x : ℂ) :
    ∏ a ∈ range (n + 2), (x + meanFree p a - a * α) =
      ∏ a : Fin (n + 2), (x - (∑ b, p b) / ((n + 2 : ℕ) : ℂ) + (p a - (a.val : ℂ) * α)) := by
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [meanFree, Fin.is_lt, dite_true, Fin.eta]
  ring

/-- **The highest weight depends only on the numbers** `p_a − aα` with their multiplicities. -/
theorem hwChar_dot (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 2) → ℂ) :
    hwChar α hα n (dot α σ p) = hwChar α hα n p := by
  refine hwChar_eq_of_gen fun d => ?_
  rw [hwChar_gen, hwChar_gen]
  refine hwCoeff_unique (fun x => ?_) (by omega)
  rw [prod_meanFree, prod_meanFree, sum_dot]
  refine Eq.trans (Finset.prod_congr rfl fun a _ => ?_)
    (Equiv.prod_comp σ fun b => x - (∑ b, p b) / ((n + 2 : ℕ) : ℂ) + (p b - (b.val : ℂ) * α))
  rw [dot]
  ring

/-- Two families of numbers with the same product `∏_a (x + u_a)`, for all `x`, differ by a
permutation. -/
theorem exists_perm_of_prod_eq {N : ℕ} {u v : Fin N → ℂ}
    (h : ∀ x : ℂ, ∏ a, (x + u a) = ∏ a, (x + v a)) :
    ∃ σ : Equiv.Perm (Fin N), ∀ a, v a = u (σ a) := by
  classical
  have hr : ∀ w : Fin N → ℂ, (∏ a, (Polynomial.X - Polynomial.C (-w a))).roots =
      Finset.univ.val.map fun a => -w a := fun w => by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun a => -w a),
      Multiset.map_map]
    rfl
  have h1 : Finset.univ.val.map (fun a => -u a) = Finset.univ.val.map fun a => -v a := by
    rw [← hr, ← hr]
    refine congrArg Polynomial.roots (Polynomial.funext fun x => ?_)
    simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_neg_eq_add] using h x
  have h2 : ∀ c : ℂ, Fintype.card {a // v a = c} = Fintype.card {a // u a = c} := fun c => by
    have h3 := congrArg (Multiset.count (-c)) h1
    rw [Multiset.count_map, Multiset.count_map] at h3
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, Finset.filter_val, eq_comm] using h3.symm
  exact ⟨Equiv.ofFiberEquiv (f := v) (g := u) fun c => Fintype.equivOfCardEq (h2 c), fun a =>
    (Equiv.ofFiberEquiv_map _ a).symm⟩

/-- For momenta with the same sum, the highest weight determines the numbers `p_a − aα` with their
multiplicities. -/
theorem exists_dot_of_hwChar {p p' : Fin (n + 2) → ℂ}
    (h : ∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s, hwChar α hα n p u = hwChar α hα n p' u)
    (hsum : ∑ a, p a = ∑ a, p' a) : ∃ σ : Equiv.Perm (Fin (n + 2)), p' = dot α σ p := by
  -- all coefficients agree
  have h1 : ∀ j ∈ range (n + 2 + 1), hwCoeff α (meanFree p) (n + 2) j =
      hwCoeff α (meanFree p') (n + 2) j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases Nat.lt_or_ge j (n + 1) with h2 | h2
    · have h3 := h (n - j + 2) (by omega) _ (wGen_mem ⟨n - j, by omega⟩)
      rw [hwChar_gen, hwChar_gen, show n - (n - j) = j by omega] at h3
      exact h3
    · rcases (show j = n + 1 ∨ j = n + 2 by omega) with rfl | rfl
      · rw [hwCoeff_pred α _ (n + 1), hwCoeff_pred α _ (n + 1), sum_meanFree, sum_meanFree]
      · rw [hwCoeff_self, hwCoeff_self]
  have h2 : ∀ x : ℂ, ∏ a ∈ range (n + 2), (x + meanFree p a - a * α) =
      ∏ a ∈ range (n + 2), (x + meanFree p' a - a * α) := fun x => by
    rw [← sum_hwCoeff, ← sum_hwCoeff]
    exact Finset.sum_congr rfl fun j hj => by rw [h1 j hj]
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_eq (u := fun a : Fin (n + 2) => p a - (a.val : ℂ) * α)
    (v := fun a : Fin (n + 2) => p' a - (a.val : ℂ) * α) fun x => by
      have h3 := h2 (x + (∑ b, p b) / ((n + 2 : ℕ) : ℂ))
      rw [prod_meanFree, prod_meanFree, ← hsum, add_sub_cancel_right] at h3
      exact h3
  exact ⟨σ, funext fun a => by rw [dot]; linear_combination hσ a⟩

/-- **Two Fock modules have the same highest weight if and only if** the numbers `p_a − aα` of the
two momenta agree up to a permutation and a common shift. -/
theorem hwChar_eq_iff {p p' : Fin (n + 2) → ℂ} : hwChar α hα n p' = hwChar α hα n p ↔
    ∃ (σ : Equiv.Perm (Fin (n + 2))) (c : ℂ), ∀ a, p' a = dot α σ p a + c := by
  refine ⟨fun h => ?_, fun ⟨σ, c, h⟩ => (hwChar_congr h).trans (hwChar_dot σ p)⟩
  have hn : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c := (∑ a, p' a - ∑ a, p a) / ((n + 2 : ℕ) : ℂ) with hc
  have h1 : hwChar α hα n p' = hwChar α hα n fun a => p' a - c :=
    hwChar_congr fun a => (sub_add_cancel _ _).symm
  obtain ⟨σ, hσ⟩ := exists_dot_of_hwChar (p := p) (p' := fun a => p' a - c)
    (fun s _ u _ => by rw [← h1, h]) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hc, mul_div_cancel₀ _ hn]
      ring)
  exact ⟨σ, c, fun a => by rw [← hσ]; ring⟩

end

end VOA.Miura
