/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.FockShift
import VOA.Examples.LiProducts
import VOA.Examples.WNGeneric
import VOA.Modules.WeakIntertwiner
import VOA.Modules.SquareZero

/-!
# Intertwining operators between the Fock modules of the bosons

For all momenta `p`, `q ∈ ℂ^N` there is an intertwining operator of type `(F_{p+q}; F_q, F_p)` of
the algebra of `N` free bosons (`Miura.fockInt`): the vectors of the Fock module `F_q` act by fields
from `F_p` to `F_{p+q}`.  The vector `1` of `F_q` acts by the vertex operator of charge `q`
(`Miura.fockInt_one`).

In the square-zero extension of the algebra by the module `F_q` the products `b₍ₙ₎a` of `b ∈ F_q`
with the states `a` are such an operator for `p = 0`.  For a general momentum `p` they are replaced
by the products twisted by the current of `p` (`Examples.LiProducts`).  The Jacobi identity for the
twisted products holds without a condition on the charge of `b`, which here is `(p, q)/κ`, a complex
number.

## Main declarations

* `LiOp.exists_E_eq_zero_of_grading`, `LiOp.tw_truncation`.
* `Miura.fock_mode_mem`, `Miura.fockGraded` — the Fock modules are graded by the degree.
* `Miura.fockExt` — the square-zero extension.
* **`Miura.fockInt`**, `Miura.fockInt_mem`, `Miura.fockOsc_fockInt_one`, **`Miura.fockInt_one`**.
-/

namespace VOA

open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  Li's operators in a graded algebra -/

namespace LiOp

open Sl2SemiInfinite

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- Li's operators of a state of weight one lower the weight. -/
theorem E_mem_of_grading (V : PreVertexAlgebra 𝒱) {h : 𝒱} (h1 : h ∈ V.grading 1) (k : ℕ) :
    ∀ {d : ℤ} {v : 𝒱}, v ∈ V.grading d → E V.toSuper h k v ∈ V.grading (d - k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro d v hv
  rcases k with _ | k
  · simpa using hv
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← Submodule.smul_mem_iff _ hne, E_succ]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h2 := ih (k - m) (by omega) (V.grading_mode h h1 v hv ((m : ℤ) + 1))
  rwa [show 1 + d - ((m : ℤ) + 1) - 1 - ((k - m : ℕ) : ℤ) = d - ((k + 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hm']; ring] at h2

/-- If the weights are bounded below, Li's operators of a state of weight one act locally
nilpotently. -/
theorem exists_E_eq_zero_of_grading (V : PreVertexAlgebra 𝒱) (hneg : ∀ d < 0, V.grading d = ⊥)
    {h : 𝒱} (h1 : h ∈ V.grading 1) (v : 𝒱) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → E V.toSuper h k v = 0 := by
  have hv : v ∈ ⨆ d, V.grading d := by
    rw [V.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem d v hv =>
    refine ⟨(d + 1).toNat, fun k hk => ?_⟩
    have h2 := E_mem_of_grading V h1 k hv
    rwa [hneg _ (by omega), Submodule.mem_bot] at h2
  | zero => exact ⟨0, fun k _ => map_zero _⟩
  | add u v _ _ hu hv =>
    obtain ⟨K, hK⟩ := hu
    obtain ⟨L, hL⟩ := hv
    exact ⟨max K L, fun k hk => by
      rw [map_add, hK k (le_trans (le_max_left _ _) hk), hL k (le_trans (le_max_right _ _) hk),
        add_zero]⟩

theorem tw_truncation {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {h b : M}
    (hb : ∃ K, ∀ k : ℕ, K ≤ k → E W h k b = 0) (x : M) :
    ∃ L : ℕ, ∀ n : ℤ, (L : ℤ) ≤ n → tw W h n b x = 0 := by
  obtain ⟨K, hK⟩ := hb
  choose N hN using fun k : ℕ => W.regularity (E W h k b) x
  refine ⟨(range K).sup fun k => (N k + k).toNat, fun n hn => ?_⟩
  rw [tw_eq_sum hK]
  refine Finset.sum_eq_zero fun k hk => hN k _ ?_
  have h2 : (N k + k).toNat ≤ (range K).sup fun k => (N k + k).toNat :=
    Finset.le_sup (f := fun k => (N k + k).toNat) hk
  omega

end LiOp

namespace Miura

open MvPolynomial HeisenbergN WeakModule Sl2SemiInfinite

variable {N : ℕ} (α : ℂ) (hα : α + 1 ≠ 0)

/-! ## §2  The extension of the algebra by a Fock module -/

/-- **The modes on a Fock module respect the degrees.** -/
theorem fock_mode_mem (p : Fin N → ℂ) {k l : ℤ} {u x : FockN N} (hu : u ∈ gradingZN N k)
    (hx : x ∈ gradingZN N l) (n : ℤ) :
    mode ((fock α hα p).YM u) n x ∈ gradingZN N (k + l - n - 1) := by
  obtain ⟨K, hK⟩ := LiOp.exists_E_eq_zero (momState_mem α hα p) u
  rw [fock_mode_eq_sum α hα p hK]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := (ambient α hα N).grading_mode _ (LiOp.E_mem_grading (momState_mem α hα p) j hu) x hx
    (n - j)
  rwa [show k - (j : ℤ) + l - (n - j) - 1 = k + l - n - 1 by ring] at h

/-- The Fock modules are graded by the degree. -/
def fockGraded (q : Fin N → ℂ) : (fock α hα q).Graded where
  piece := gradingZN N
  isInternal := gradingZN_isInternal N
  finite := gradingZN_finrank N
  mode_mem hu _ hx n := fock_mode_mem α hα q hu hx n

/-- **The square-zero extension** of the algebra of the bosons by the Fock module of momentum
`q`. -/
abbrev fockExt (q : Fin N → ℂ) : SuperVertexAlgebra (FockN N × FockN N) :=
  (fockGraded α hα q).extension.toSuper

/-- The current of the momentum `p` in the extension. -/
abbrev extCur (p : Fin N → ℂ) : FockN N × FockN N := (momState α p, 0)

variable (p q : Fin N → ℂ)

theorem extCur_mem : extCur α p ∈ (fockGraded α hα q).extension.grading 1 :=
  ⟨momState_mem α hα p, Submodule.zero_mem _⟩

theorem extCur_isCurrent : ∃ c, LiOp.IsCurrent (fockExt α hα q) (extCur α p) c := by
  obtain ⟨c, hc⟩ := LiOp.exists_isCurrent (momState_mem α hα p)
    (by rw [mode_momState_zero α hα p, LinearMap.zero_apply])
  refine ⟨c, DSMor.mem_parity_zero_toSuper _ _, ?_, fun j hj => ?_⟩
  · refine (Graded.extension_mode_inl (fockGraded α hα q) _ _ _).trans (Prod.ext hc.one ?_)
    change mode ((fock α hα q).YM _) 1 0 = c • 0
    rw [map_zero, smul_zero]
  · refine (Graded.extension_mode_inl (fockGraded α hα q) _ _ _).trans (Prod.ext (hc.other j hj) ?_)
    exact map_zero _

theorem ext_nilpotent (v : FockN N × FockN N) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    LiOp.E (fockExt α hα q) (extCur α p) k v = 0 :=
  LiOp.exists_E_eq_zero_of_grading _ (fun d hd => by
    change ((ambient α hα N).grading d).prod (gradingZN N d) = ⊥
    rw [(ambient α hα N).positivity d hd, gradingZN_of_neg hd, Submodule.prod_bot])
    (extCur_mem α hα p q) v

/-- Li's operators on the states of the algebra. -/
theorem ext_E_inl (k : ℕ) (u : FockN N) : LiOp.E (fockExt α hα q) (extCur α p) k (u, 0) =
    (LiOp.E (ambient α hα N).toPreVertexAlgebra.toSuper (momState α p) k u, 0) := by
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  rcases k with _ | k
  · rw [LiOp.E_zero, LiOp.E_zero]; rfl
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  refine smul_right_injective _ hne ?_
  change ((k : ℂ) + 1) • _ = ((k : ℂ) + 1) • (_, (0 : FockN N))
  rw [LiOp.E_succ, Prod.smul_mk, LiOp.E_succ, smul_zero]
  have h1 : ∀ m ∈ range (k + 1), (-1 : ℂ) ^ m • LiOp.E (fockExt α hα q) (extCur α p) (k - m)
      (mode ((fockExt α hα q).Y (extCur α p)) ((m : ℤ) + 1) (u, 0)) =
      ((-1 : ℂ) ^ m • LiOp.E (ambient α hα N).toPreVertexAlgebra.toSuper (momState α p) (k - m)
        (mode ((ambient α hα N).toPreVertexAlgebra.toSuper.Y (momState α p)) ((m : ℤ) + 1) u),
          (0 : FockN N)) := fun m _ => by
    have h2 : mode ((fockExt α hα q).Y (extCur α p)) ((m : ℤ) + 1) (u, 0) =
        (mode ((ambient α hα N).toPreVertexAlgebra.toSuper.Y (momState α p)) ((m : ℤ) + 1) u, 0) :=
      (Graded.extension_mode_inl (fockGraded α hα q) _ _ _).trans (Prod.ext rfl (map_zero _))
    rw [h2, ih (k - m) (by omega), Prod.smul_mk, smul_zero]
  rw [Finset.sum_congr rfl h1]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum]
    exact Finset.sum_const_zero

/-- Li's operators preserve the vectors of the module. -/
theorem ext_E_inr (k : ℕ) (b : FockN N) :
    (LiOp.E (fockExt α hα q) (extCur α p) k (0, b)).1 = 0 := by
  induction k using Nat.strong_induction_on generalizing b with
  | _ k ih =>
  rcases k with _ | k
  · rw [LiOp.E_zero]; rfl
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h1 := congrArg Prod.fst (LiOp.E_succ (fockExt α hα q) (extCur α p) k (0, b))
  rw [Prod.smul_fst, Prod.fst_sum, Finset.sum_eq_zero fun m _ => ?_] at h1
  · exact (smul_eq_zero.mp h1).resolve_left hne
  · have h2 : mode ((fockExt α hα q).Y (extCur α p)) ((m : ℤ) + 1) (0, b) =
        (0, mode ((fock α hα q).YM (momState α p)) ((m : ℤ) + 1) b) :=
      (Graded.extension_mode_inl (fockGraded α hα q) _ _ _).trans (Prod.ext (map_zero _) rfl)
    rw [h2, Prod.smul_fst, ih (k - m) (by omega), smul_zero]

/-! ## §3  The twisted products -/

/-- The states of the algebra act on the algebra as on the Fock module of momentum `p`. -/
theorem ext_tw_inl_inl (n : ℤ) (u a : FockN N) :
    LiOp.tw (fockExt α hα q) (extCur α p) n (u, 0) (a, 0) =
      (mode ((fock α hα p).YM u) n a, 0) := by
  obtain ⟨K, hK⟩ := LiOp.exists_E_eq_zero (momState_mem α hα p) u
  rw [LiOp.tw_eq_sum (K := K) (fun k hk => by rw [ext_E_inl, hK k hk]; rfl),
    fock_mode_eq_sum α hα p hK]
  have h1 : ∀ k ∈ range K, mode ((fockExt α hα q).Y (LiOp.E (fockExt α hα q) (extCur α p) k (u, 0)))
      (n - k) (a, 0) = (mode ((ambient α hα N).Y (LiOp.E
        (ambient α hα N).toPreVertexAlgebra.toSuper (momState α p) k u)) (n - k) a,
          (0 : FockN N)) := fun k _ => by
    rw [ext_E_inl]
    exact (Graded.extension_mode_inl (fockGraded α hα q) _ _ _).trans (Prod.ext rfl (map_zero _))
  rw [Finset.sum_congr rfl h1]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum]
    exact Finset.sum_const_zero

/-- They act on the module as on the Fock module of momentum `p + q`. -/
theorem ext_tw_inl_inr (n : ℤ) (u b : FockN N) :
    LiOp.tw (fockExt α hα q) (extCur α p) n (u, 0) (0, b) =
      (0, mode ((fock α hα (p + q)).YM u) n b) := by
  obtain ⟨K, hK⟩ := LiOp.exists_E_eq_zero (momState_mem α hα p) u
  rw [LiOp.tw_eq_sum (K := K) (fun k hk => by rw [ext_E_inl, hK k hk]; rfl), add_comm p q,
    fock_add_mode α hα q p hK]
  have h1 : ∀ k ∈ range K, mode ((fockExt α hα q).Y (LiOp.E (fockExt α hα q) (extCur α p) k (u, 0)))
      (n - k) (0, b) = ((0 : FockN N), mode ((fock α hα q).YM (LiOp.E
        (ambient α hα N).toPreVertexAlgebra.toSuper (momState α p) k u)) (n - k) b) := fun k _ => by
    rw [ext_E_inl]
    exact (Graded.extension_mode_inl (fockGraded α hα q) _ _ _).trans (Prod.ext (map_zero _) rfl)
  rw [Finset.sum_congr rfl h1]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact Finset.sum_const_zero
  · rw [Prod.snd_sum]

/-- The vectors of the module take the algebra to the module. -/
theorem ext_tw_inr_inl (n : ℤ) (b a : FockN N) :
    (LiOp.tw (fockExt α hα q) (extCur α p) n (0, b) (a, 0)).1 = 0 := by
  obtain ⟨K, hK⟩ := ext_nilpotent α hα p q (0, b)
  rw [LiOp.tw_eq_sum hK, Prod.fst_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine (congrArg Prod.fst (Graded.extension_mode (fockGraded α hα q) _ _ _)).trans ?_
  change mode ((ambient α hα N).Y (LiOp.E (fockExt α hα q) (extCur α p) k (0, b)).1) (n - k) a = 0
  rw [ext_E_inr, map_zero, mode_zero, LinearMap.zero_apply]

/-! ## §4  The intertwining operator -/

/-- The modes of the vectors of `F_q`, from `F_p` to `F_{p+q}`. -/
def fockIntAct : FockN N →ₗ[ℂ] ℤ → (FockN N →ₗ[ℂ] FockN N) where
  toFun b n :=
    { toFun := fun a => (LiOp.tw (fockExt α hα q) (extCur α p) n (0, b) (a, 0)).2
      map_add' := fun a a' => by
        rw [show ((a + a', 0) : FockN N × FockN N) = (a, 0) + (a', 0) by simp,
          LiOp.tw_add_right (ext_nilpotent α hα p q _), Prod.snd_add]
      map_smul' := fun c a => by
        rw [show ((c • a, 0) : FockN N × FockN N) = c • (a, 0) by simp,
          LiOp.tw_smul_right c (ext_nilpotent α hα p q _), Prod.smul_snd, RingHom.id_apply] }
  map_add' b b' := by
    funext n
    refine LinearMap.ext fun a => ?_
    change (LiOp.tw _ _ n (0, b + b') (a, 0)).2 = _
    rw [show ((0, b + b') : FockN N × FockN N) = (0, b) + (0, b') by simp,
      LiOp.tw_add_left (ext_nilpotent α hα p q _) (ext_nilpotent α hα p q _), Prod.snd_add]
    rfl
  map_smul' c b := by
    funext n
    refine LinearMap.ext fun a => ?_
    change (LiOp.tw _ _ n (0, c • b) (a, 0)).2 = _
    rw [show ((0, c • b) : FockN N × FockN N) = c • (0, b) by simp,
      LiOp.tw_smul_left c (ext_nilpotent α hα p q _), Prod.smul_snd]
    rfl

theorem fockIntAct_apply (b : FockN N) (n : ℤ) (a : FockN N) : fockIntAct α hα p q b n a =
    (LiOp.tw (fockExt α hα q) (extCur α p) n (0, b) (a, 0)).2 := rfl

theorem ext_tw_inr (n : ℤ) (b a : FockN N) :
    LiOp.tw (fockExt α hα q) (extCur α p) n (0, b) (a, 0) = (0, fockIntAct α hα p q b n a) :=
  Prod.ext (ext_tw_inr_inl α hα p q _ _ _) rfl

theorem ext_mode_inl_inr (u b : FockN N) (n : ℤ) : mode ((fockExt α hα q).Y (u, 0)) n (0, b) =
    (0, mode ((fock α hα q).YM u) n b) :=
  (Graded.extension_mode_inl (fockGraded α hα q) _ _ _).trans (Prod.ext (map_zero _) rfl)

theorem extCur_charge (u : FockN N) :
    mode ((fockExt α hα q).Y (extCur α p)) 0 (u, 0) = 0 := by
  refine (Graded.extension_mode_inl (fockGraded α hα q) _ _ _).trans (Prod.ext ?_ (map_zero _))
  change mode ((ambient α hα N).Y (momState α p)) 0 u = 0
  rw [mode_momState_zero, LinearMap.zero_apply]

theorem fockIntAct_jacobi (u b a : FockN N) (ℓ m n : ℤ) :
    ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
        (mode ((fock α hα (p + q)).YM u) (ℓ + m - i) (fockIntAct α hα p q b (n + i) a) -
          negOnePow ℓ • fockIntAct α hα p q b (ℓ + n - i) (mode ((fock α hα p).YM u) (m + i) a)) =
      ∑ i ∈ range J, cbz m i •
        fockIntAct α hα p q (mode ((fock α hα q).YM u) (ℓ + i) b) (m + n - i) a := by
  obtain ⟨c, hc⟩ := extCur_isCurrent α hα p q
  obtain ⟨I₀, h⟩ := LiOp.tw_jacobi (fockGraded α hα q).extensionTranslation hc
    (ext_nilpotent α hα p q) (u := (u, 0)) (b := (0, b)) (extCur_charge α hα p q u)
    (DSMor.mem_parity_zero_toSuper _ _) (DSMor.mem_parity_zero_toSuper _ _) (a, 0) ℓ m n
  refine ⟨I₀, fun I hI J hJ => ?_⟩
  have h1 := congrArg Prod.snd (h I hI J hJ)
  rw [Prod.snd_sum, Prod.snd_sum] at h1
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h1.trans
    (Finset.sum_congr rfl fun i _ => ?_))
  · rw [Prod.smul_snd, Prod.snd_sub, Prod.smul_snd, ext_tw_inr, ext_tw_inl_inr, ext_tw_inl_inl,
      ext_tw_inr]
  · rw [Prod.smul_snd, ext_mode_inl_inr, ext_tw_inr]

/-- **The intertwining operator** of type `(F_{p+q}; F_q, F_p)`. -/
def fockInt : WeakIntertwiner (fock α hα q) (fock α hα p) (fock α hα (p + q)) where
  act := fockIntAct α hα p q
  truncation b a := by
    obtain ⟨L, hL⟩ := LiOp.tw_truncation (ext_nilpotent α hα p q (0, b)) (a, 0)
    exact ⟨L, fun n hn => congrArg Prod.snd (hL n hn)⟩
  jacobi := fockIntAct_jacobi α hα p q

/-! ## §5  The degrees, and the operator of the vector `1` -/

theorem fockInt_act (b : FockN N) (n : ℤ) (a : FockN N) :
    (fockInt α hα p q).act b n a = fockIntAct α hα p q b n a := rfl

/-- **The degree of the modes.** -/
theorem fockInt_mem {b a : FockN N} {e d : ℤ} (hb : b ∈ gradingZN N e) (ha : a ∈ gradingZN N d)
    (n : ℤ) : (fockInt α hα p q).act b n a ∈ gradingZN N (e + d - n - 1) := by
  obtain ⟨K, hK⟩ := ext_nilpotent α hα p q (0, b)
  rw [fockInt_act, fockIntAct_apply, LiOp.tw_eq_sum hK, Prod.snd_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h1 : ((0, b) : FockN N × FockN N) ∈ (fockGraded α hα q).extension.grading e :=
    ⟨Submodule.zero_mem _, hb⟩
  have h2 : ((a, 0) : FockN N × FockN N) ∈ (fockGraded α hα q).extension.grading d :=
    ⟨ha, Submodule.zero_mem _⟩
  have h3 := (fockGraded α hα q).extension.grading_mode _ (LiOp.E_mem_of_grading
    (fockGraded α hα q).extension (extCur_mem α hα p q) k h1) _ h2 (n - k)
  rw [show e - (k : ℤ) + d - (n - k) - 1 = e + d - n - 1 by ring] at h3
  exact h3.2

/-- **The commutators of the operator of `1` with the bosons.** -/
theorem fockOsc_fockInt_one (a : Fin N) (m n : ℤ) (x : FockN N) :
    fockOsc α (p + q) a m ((fockInt α hα p q).act 1 n x) =
      (fockInt α hα p q).act 1 n (fockOsc α p a m x) + q a • (fockInt α hα p q).act 1
        (n + m) x := by
  obtain ⟨J, hJ⟩ := (fockInt α hα p q).comm (X (0, a)) 1 m n x
  have h1 := hJ (J + 1) (Nat.le_succ _)
  rw [fock_X, fock_X, sub_eq_iff_eq_add', Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => ?_,
    zero_add, Nat.cast_zero, cbz_zero, one_smul, sub_zero, fock_X, fockOsc_zero, map_smul,
    Pi.smul_apply, LinearMap.smul_apply, add_comm m n] at h1
  · exact h1
  · have h2 : (oscN N (α + 1) a ((i + 1 : ℕ) : ℤ)) (1 : FockN N) = 0 := by
      rw [oscN_pos N (α + 1) a (by omega), LinearMap.smul_apply, LinearMap.smul_apply]
      change _ • _ • pderiv _ (1 : FockN N) = 0
      rw [pderiv_one, smul_zero, smul_zero]
    rw [fock_X, fockOsc_of_ne α q a (by omega), h2, map_zero, Pi.zero_apply, LinearMap.zero_apply,
      smul_zero]

/-- A polynomial with vanishing derivatives is a constant. -/
theorem eq_C_of_pderiv {P : FockN N} (h : ∀ i, pderiv i P = 0) :
    P = MvPolynomial.C (P.coeff 0) := by
  classical
  ext d
  rw [coeff_C]
  split_ifs with hd
  · rw [hd]
  · obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra! h'
      exact hd (Finsupp.ext fun i => (h' i).symm)
    have hc : (pderiv j P).coeff (d - Finsupp.single j 1) = 0 := by
      rw [h j]
      simp
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))] at hc
    exact (mul_eq_zero.mp hc).resolve_right (Nat.cast_add_one_ne_zero _)

/-- The operator of `1` on the vector `1` is the product in the extension with the vacuum. -/
theorem fockInt_one_vacuum (n : ℤ) : (fockInt α hα p q).act 1 n 1 =
    (mode ((fockGraded α hα q).extension.Y (0, 1)) n (fockGraded α hα q).extension.vacuum).2 := by
  rw [fockInt_act, fockIntAct_apply]
  refine congrArg Prod.snd (LiOp.tw_of_primary (fun m => ?_) n _)
  rw [ext_mode_inl_inr]
  refine Prod.ext rfl ?_
  change mode ((fock α hα q).YM (momState α p)) ((m : ℤ) + 1) (1 : FockN N) = 0
  rw [momState, fock_currentStateN, fockCur_eq, ite_eq_right (by omega), add_zero,
    ← map_one MvPolynomial.C, oscQ_C _ _ (by omega)]

/-- **The operator of the vector `1` is the vertex operator.** -/
theorem fockInt_one (n : ℤ) : (fockInt α hα p q).act 1 n = vop q (α + 1)⁻¹ n := by
  -- on the vector `1`
  have h0 : ∀ n : ℤ, 0 ≤ n → (fockInt α hα p q).act 1 n 1 = 0 := fun n hn => by
    rw [fockInt_one_vacuum, ((fockGraded α hα q).extension.creation _).2 n hn]
    rfl
  have key : ∀ m : ℕ, (fockInt α hα p q).act 1 (-(m : ℤ) - 1) 1 = gam q (α + 1)⁻¹ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [fockInt_one_vacuum, Nat.cast_zero, neg_zero, zero_sub,
        ((fockGraded α hα q).extension.creation _).1, gam_zero]
    rw [← sub_eq_zero]
    set w := (fockInt α hα p q).act 1 (-(m : ℤ) - 1) 1 - gam q (α + 1)⁻¹ m with hw
    -- the annihilation modes
    have h1 : ∀ i, pderiv i w = 0 := by
      rintro ⟨k, a⟩
      have h2 : fockOsc α p a ((k : ℤ) + 1) (1 : FockN N) = 0 := by
        rw [fockOsc_of_ne α p a (by omega), oscN_pos N (α + 1) a (by omega), LinearMap.smul_apply,
          LinearMap.smul_apply]
        change _ • _ • pderiv _ (1 : FockN N) = 0
        rw [pderiv_one, smul_zero, smul_zero]
      have h3 := fockOsc_fockInt_one α hα p q a ((k : ℤ) + 1) (-(m : ℤ) - 1) 1
      have h4 := fockOsc_vop α hα p q a ((k : ℤ) + 1) (-(m : ℤ) - 1) 1
      rw [h2, map_zero, zero_add] at h3 h4
      have h5 : (fockInt α hα p q).act 1 (-(m : ℤ) - 1 + ((k : ℤ) + 1)) 1 =
          vop q (α + 1)⁻¹ (-(m : ℤ) - 1 + ((k : ℤ) + 1)) 1 := by
        rcases lt_or_ge k m with hk | hk
        · have h6 := ih (m - k - 1) (by omega)
          rw [show -((m - k - 1 : ℕ) : ℤ) - 1 = -(m : ℤ) - 1 + ((k : ℤ) + 1) by omega] at h6
          rw [h6, show -(m : ℤ) - 1 + ((k : ℤ) + 1) = -((m - k - 1 : ℕ) : ℤ) - 1 by omega,
            vop_one_neg]
        · rw [h0 _ (by omega), vop_one_of_nonneg _ _ (by omega)]
      have h7 : fockOsc α (p + q) a ((k : ℤ) + 1) w = 0 := by
        rw [hw, map_sub, h3, ← vop_one_neg, h4, h5, sub_self]
      rw [fockOsc_of_ne α _ a (by omega), oscN_pos N (α + 1) a (by omega), LinearMap.smul_apply,
        LinearMap.smul_apply, show ((k : ℤ) + 1 - 1).toNat = k by omega] at h7
      have h8 : (((k : ℤ) + 1 : ℤ) : ℂ) ≠ 0 := by
        push_cast
        exact_mod_cast Nat.succ_ne_zero k
      exact (smul_eq_zero.mp ((smul_eq_zero.mp h7).resolve_left h8)).resolve_left hα
    -- the degree
    have h2 : w ∈ gradingZN N (m : ℤ) := by
      refine Submodule.sub_mem _ ?_ (gam_mem_gradingZN q _ m)
      have h3 := fockInt_mem α hα p q (e := 0) (d := 0) (b := 1) (a := 1)
        (mem_gradingZN_of_gradingWN (vacuumN_mem_gradingWN N))
        (mem_gradingZN_of_gradingWN (vacuumN_mem_gradingWN N)) (-(m : ℤ) - 1)
      rwa [show (0 : ℤ) + 0 - (-(m : ℤ) - 1) - 1 = m by ring] at h3
    have h3 := eq_C_of_pderiv h1
    rw [gradingZN_of_nonneg (by omega), Int.toNat_natCast, mem_gradingWN] at h2
    have h4 : w.coeff 0 = 0 := by
      by_contra h5
      have h6 := h2 h5
      rw [map_zero] at h6
      omega
    rw [h3, h4, map_zero]
  have base : ∀ n : ℤ, (fockInt α hα p q).act 1 n 1 = vop q (α + 1)⁻¹ n 1 := fun n => by
    rcases lt_or_ge n 0 with hn | hn
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
      obtain rfl : n = -(m : ℤ) - 1 := by omega
      rw [key, vop_one_neg]
    · rw [h0 n hn, vop_one_of_nonneg _ _ hn]
  -- the creation modes
  refine LinearMap.ext fun x => ?_
  induction x using MvPolynomial.induction_on generalizing n with
  | C c => rw [← mul_one (MvPolynomial.C c), ← smul_eq_C_mul, map_smul, map_smul, base]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul_X x i hx =>
    obtain ⟨k, a⟩ := i
    have h1 : ∀ (r : Fin N → ℂ) (y : FockN N), fockOsc α r a (-(k : ℤ) - 1) y = X (k, a) * y :=
      fun r y => by rw [fockOsc_of_ne α r a (by omega), oscN_neg_eq_mulXN]
    have h2 := fockOsc_fockInt_one α hα p q a (-(k : ℤ) - 1) n x
    rw [h1, h1, hx, hx] at h2
    rw [mul_comm x, vop_X_mul, h2, show n + (-(k : ℤ) - 1) = n - k - 1 by ring,
      add_sub_cancel_right]

end Miura

end

end VOA
