/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedCohomology
import VOA.Examples.DSSlnTwistedMiura

/-!
# The action of the reduction on the reduction of an induced module

Let `I` be an induced module of the complex of `𝔰𝔩_N`, and let `σ_r = μ_{r+1} − μ_r` for an integral
coweight `μ`.  The *twisted modes* of a state `a` of the complex of the algebra, of charge `q` for
the current `h = ∑_t μ_t Ĵ_tt`, act on the complex of the module by `∑_k (E_k a)₍ₙ₊q₋ₖ₎`, with Li's
operators `E_k` of `h`.  The commutator of the differential with the character shifted by the modes
`σ_r` with a twisted mode of `a` is the twisted mode of `Q a` (`Hom.twMode`, `Hom.Qt_twMode` in
`Examples.DSSlnTwistedAction`).

So the twisted modes of a closed state of ghost number zero preserve the closed and the exact
vectors of ghost number zero, those of an exact state take closed vectors to exact ones, and the
reduction of the algebra acts on the reduction of the module with the shifted character
(`Induced.twAct`).  This makes it a module of `W_N` (`Examples.DSSlnReductionModule`).  For `μ = 0`
the twisted modes are the modes (`Induced.twMode_zero`, `Induced.twAct_zero`).

## Main declarations

* `Induced.mode_mem_space` — the complex of the module is stable under the modes of the states of
  the complex of the algebra.
* `Induced.twMode_mem_hatX`, `Induced.twMode_mem_closedX`, `Induced.twMode_exact_left`,
  `Induced.twMode_exact_right`.
* **`Induced.twAct`**, `Induced.twAct_mk`, `Induced.twMode_mem_hatClosedX`.
* `Induced.twMode_zero`, `Induced.modeL`, **`Induced.twAct_zero`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)
open scoped TensorProduct
open Finset (range)

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §1  The states of the complex act on the complex of the module -/

theorem _root_.VOA.DSSln.mode_hd {V : SuperVertexAlgebra M} (X : Fin N → Fin N → M) (p m : ℕ)
    (k : ℤ) (y : M) : mode (V.Y (hd X p m)) k y = hd (fun r s => mode (V.Y (X r s)) k y) p m := by
  simp only [hd, mode_Y_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · rw [map_zero, mode_zero, LinearMap.zero_apply]

theorem R_op₁ (f : E) (x : Sp N × ℕ) (v : M₀) :
    I.R f (op W₀ D₀.gen₁ x v) = op W D.gen₁ x (I.R f v) := by
  obtain ⟨s, n⟩ := x
  have hhd : ∀ p m : ℕ, I.R f (mode (W₀.Y (hd D₀.J p m)) (-(n : ℤ) - 1) v) =
      mode (W.Y (hd D.J p m)) (-(n : ℤ) - 1) (I.R f v) := fun p m => by
    rw [mode_hd, mode_hd, map_hd]
    simp only [I.R_J]
  cases s with
  | e γ => exact I.R_J f _ _ n v
  | b γ => exact I.R_b f _ _ _ v
  | x γ => exact hhd _ _
  | c γ => exact I.R_c f _ _ _ v
  | p d => exact hhd _ _

theorem op₁_mem_space (x : Sp N × ℕ) {y : M} (hy : y ∈ I.space) : op W D.gen₁ x y ∈ I.space := by
  obtain ⟨t, rfl⟩ := hy
  induction t with
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | tmul f v => rw [TensorProduct.lift.tmul, ← I.R_op₁]; exact I.R_mem_space _ _

theorem gen₁_bot_mem (s : Sp N) (n : ℕ) (f : E) : mode (W.Y (D.gen₁ s)) n (I.bot f) ∈ I.space := by
  have hJ : ∀ r s, mode (W.Y (D.J r s)) n (I.bot f) ∈ I.space := fun r s => by
    rw [bot, I.bottom]
    split_ifs
    · exact I.R_mem_space _ _
    · exact Submodule.zero_mem _
  have hhd : ∀ p m : ℕ, mode (W.Y (hd D.J p m)) n (I.bot f) ∈ I.space := fun p m => by
    rw [mode_hd]
    exact hd_mem _ _ _ _ fun r s _ => hJ r s
  cases s with
  | e γ => exact hJ _ _
  | b γ =>
    change mode (W.Y (D.b _ _)) _ (I.R f _) ∈ _
    rw [← I.R_b]
    exact I.R_mem_space _ _
  | x γ => exact hhd _ _
  | c γ =>
    change mode (W.Y (D.c _ _)) _ (I.R f _) ∈ _
    rw [← I.R_c]
    exact I.R_mem_space _ _
  | p d => exact hhd _ _

/-- The states of the words in the generators span the complex of the algebra. -/
theorem _root_.VOA.DSSln.Data.Free.mem_span_st (hF : D₀.Free) (a : M₀) :
    a ∈ Submodule.span ℂ (Set.range (st W₀ D₀.gen₁)) := by
  set S := Submodule.span ℂ (Set.range (st W₀ D₀.gen₁)) with hS
  have hop : ∀ x, ∀ y ∈ S, op W₀ D₀.gen₁ x y ∈ S := fun x y hy => by
    refine Submodule.span_induction (p := fun y _ => op W₀ D₀.gen₁ x y ∈ S) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨w, rfl⟩
      exact Submodule.subset_span ⟨x :: w, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · exact fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb
    · exact fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hpair : ∀ (u u' : Slot N → Sp N × ℕ) (l : Slot N) (t : ℕ × Fin 2), ∀ y ∈ S,
      pairOp (fun l => op W₀ D₀.gen₁ (u l)) (fun l => op W₀ D₀.gen₁ (u' l)) l t y ∈ S :=
    fun u u' l t y hy => pow_mem_of_stable (hop _) _ (pow_mem_of_stable (hop _) _ hy)
  refine Submodule.span_le.mpr ?_ (hF.span a)
  rintro _ ⟨e, rfl⟩
  refine sprod_mem (hpair (fun l => (Sp.e (ofLex l).1, (ofLex l).2))
    fun l => (Sp.b (ofLex l).1, (ofLex l).2)) _ (sprod_mem (hpair (fun l =>
      (Sp.x (ofLex l).1, (ofLex l).2)) fun l => (Sp.c (ofLex l).1, (ofLex l).2)) _
        (sprod_mem (fun l k y hy => pow_mem_of_stable (hop (Sp.p (ofLex l).1, (ofLex l).2)) k hy) _
          (Submodule.subset_span ⟨[], rfl⟩)))

/-- **The modes of the states of the complex of the algebra preserve the complex of the
module.** -/
theorem mode_mem_space (hF : D₀.Free) (a : M₀) (n : ℤ) {y : M} (hy : y ∈ I.space) :
    mode (W.Y (I.ι a)) n y ∈ I.space := by
  have G := D₀.gens₁ hF.trace
  have hgen : ∀ (s : Sp N) (m : ℤ), ∀ y ∈ I.space, mode (W.Y (D.gen₁ s)) m y ∈ I.space := by
    rintro s m _ ⟨t, rfl⟩
    induction t with
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | tmul f v =>
      rw [TensorProduct.lift.tmul]
      refine Submodule.span_induction (p := fun v _ => mode (W.Y (D.gen₁ s)) m (I.R f v) ∈ I.space)
        ?_ ?_ ?_ ?_ (hF.mem_span_st v)
      · rintro _ ⟨w, rfl⟩
        exact I.mode_word_mem (D.gens₁ (I.trace hF.trace)) I.R_op₁ (fun f w => I.R_mem_space f _)
          (fun x y hy => I.op₁_mem_space x hy) I.gen₁_bot_mem f w s m
      · rw [map_zero, map_zero]; exact Submodule.zero_mem _
      · exact fun a b _ _ ha hb => by rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
      · exact fun c a _ ha => by rw [map_smul, map_smul]; exact Submodule.smul_mem _ c ha
  have hι : ∀ s, I.ι (D₀.gen₁ s) = D.gen₁ s := fun s => by
    have hhd : ∀ p m : ℕ, I.ι (hd D₀.J p m) = hd D.J p m := fun p m => by
      rw [map_hd]
      simp only [I.ι_J]
    cases s with
    | e γ => exact I.ι_J _ _
    | b γ => exact I.ι_b _ _
    | x γ => exact hhd _ _
    | c γ => exact I.ι_c _ _
    | p d => exact hhd _ _
  have key : ∀ w, st W₀ D₀.gen₁ w ∈
      ModeAction.Intertwined I.actW I.actW I.space (0 : M →ₗ[ℂ] M) := by
    intro w
    induction w with
    | nil =>
      refine ⟨Submodule.mem_top, fun n x hx => ⟨?_, by rw [LinearMap.zero_apply,
        LinearMap.zero_apply, map_zero]⟩⟩
      change mode (W.Y (I.ι W₀.vacuum)) n x ∈ I.space
      rw [I.ι_vacuum, vacuum_mode]
      split_ifs
      · exact hx
      · exact Submodule.zero_mem _
    | cons x w ih =>
      refine ModeAction.Intertwined.neg_mode ih (st_mem_parity G w)
        (fun _ _ _ _ => Submodule.mem_top) x.2 (a := D₀.gen₁ x.1) ⟨Submodule.mem_top, fun n y hy =>
          ⟨?_, by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]⟩⟩ (G.g_par x.1)
      change mode (W.Y (I.ι (D₀.gen₁ x.1))) n y ∈ I.space
      rw [hι]
      exact hgen x.1 n y hy
  have h1 : Submodule.span ℂ (Set.range (st W₀ D₀.gen₁)) ≤
      ModeAction.Intertwined I.actW I.actW I.space (0 : M →ₗ[ℂ] M) := Submodule.span_le.mpr (by
    rintro _ ⟨w, rfl⟩
    exact key w)
  exact ((h1 (hF.mem_span_st a)).2 n y hy).1

/-! ## §2  The action on the cohomology -/

section Twisted

variable {μ : Fin N → ℤ} (hn : D₀.LiNilpotent μ) (hF : D₀.Free)

/-- The twisted modes preserve the complex of the module. -/
theorem twMode_mem_space (a : M₀) (n : ℤ) {y : M} (hy : y ∈ I.space) :
    I.twMode hn hF n a y ∈ I.space := by
  refine charge_induction hF μ (P := fun a => I.twMode hn hF n a y ∈ I.space) ?_
    (fun a b h1 h2 => ?_) (fun q a hq => ?_) a
  · rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ h1 h2
  · obtain ⟨K, hK⟩ := hn a
    rw [I.twMode_of_mem hn hF hq n hK]
    exact Submodule.sum_mem _ fun k _ => I.mode_mem_space hF _ _ hy

/-- The twisted modes of the states in the span of the hatted monomials preserve the span of the
hatted monomials on the bottom. -/
theorem twMode_mem_hatX {a : M₀} (ha : a ∈ D₀.hatSpan) (n : ℤ) {y : M} (hy : y ∈ I.hatX) :
    I.twMode hn hF n a y ∈ I.hatX := by
  refine hat_charge_induction hF μ (P := fun a => I.twMode hn hF n a y ∈ I.hatX) ?_
    (fun a b h1 h2 => ?_) (fun q a ha hq => ?_) ha
  · rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ h1 h2
  · obtain ⟨K, hK⟩ := hn a
    rw [I.twMode_of_mem hn hF hq n hK]
    exact Submodule.sum_mem _ fun k _ => I.mode_mem_hatX hF (liE_mem_hatSpan μ hF k ha) _ hy

section Action

variable {σ : Fin N → ℕ} (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r)

include hσ

/-- The twisted modes of a closed state of ghost number zero preserve the closed vectors of ghost
number zero. -/
theorem twMode_mem_closedX {a : M₀} (ha : a ∈ D₀.closedZero 1 fun _ => 0) (n : ℤ) {v : M}
    (hv : v ∈ I.closedX σ) : I.twMode hn hF n a v ∈ I.closedX σ := by
  have h1 : D.Qt 1 σ v = 0 := hv.2.1
  have h2 : D.Gh v = 0 := hv.2.2
  have h3 : D₀.Q 1 a = 0 := by
    rw [← Qt_zero_shift]
    exact ha.1
  have h4 : D₀.Gh a = 0 := ha.2
  refine ⟨I.twMode_mem_space hn hF a n hv.1, LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
  · rw [I.Qt_twMode hn hF 1 hσ, h1, h3, map_zero, map_zero, LinearMap.zero_apply, add_zero]
  · rw [I.Gh_twMode, h2, h4, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- The twisted modes of an exact state take closed vectors to exact vectors. -/
theorem twMode_exact_left {a : M₀} (ha : a ∈ D₀.exactZero 1 fun _ => 0) (n : ℤ) {v : M}
    (hv : v ∈ I.closedX σ) : I.twMode hn hF n a v ∈ I.exactX σ := by
  obtain ⟨⟨y, rfl⟩, hg⟩ := ha
  have h1 : D.Qt 1 σ v = 0 := hv.2.1
  have h2 : D.Gh v = 0 := hv.2.2
  have h3 : D₀.Gh (D₀.Qt 1 (fun _ => 0) y) = 0 := hg
  refine ⟨⟨I.twMode hn hF n y v, I.twMode_mem_space hn hF y n hv.1, ?_⟩,
    LinearMap.mem_ker.mpr ?_⟩
  · rw [I.Qt_twMode hn hF 1 hσ, h1, map_zero, add_zero, Qt_zero_shift]
  · rw [I.Gh_twMode, h2, h3, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- The twisted modes of a closed state take exact vectors to exact vectors. -/
theorem twMode_exact_right {a : M₀} (ha : a ∈ D₀.closedZero 1 fun _ => 0) (n : ℤ) {v : M}
    (hv : v ∈ I.exactX σ) : I.twMode hn hF n a v ∈ I.exactX σ := by
  obtain ⟨⟨y, hy, rfl⟩, hg⟩ := hv
  have h1 : D₀.Q 1 a = 0 := by
    rw [← Qt_zero_shift]
    exact ha.1
  have h2 : D.Gh (D.Qt 1 σ y) = 0 := hg
  have h3 : D₀.Gh a = 0 := ha.2
  refine ⟨⟨I.twMode hn hF n (BRST.sgn W₀ a) y, I.twMode_mem_space hn hF _ n hy, ?_⟩,
    LinearMap.mem_ker.mpr ?_⟩
  · rw [I.Qt_twMode hn hF 1 hσ, Q_sgn_eq_zero h1, map_zero, LinearMap.zero_apply, zero_add,
      BRST.sgn_sgn]
  · rw [I.Gh_twMode, h2, h3, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- The operator of a twisted mode of a closed state on the reduction of the induced module. -/
def twActEnd (n : ℤ) (a : D₀.closedZero 1 fun _ => 0) : End ℂ (I.CohX σ) :=
  Submodule.mapQ ((I.exactX σ).comap (I.closedX σ).subtype)
    ((I.exactX σ).comap (I.closedX σ).subtype)
    ((I.twMode hn hF n (a : M₀)).restrict (p := I.closedX σ) (q := I.closedX σ)
      fun _ hv => I.twMode_mem_closedX hn hF hσ a.2 n hv)
    fun _ hv => I.twMode_exact_right hn hF hσ a.2 n hv

/-- **The action of the reduction of the algebra on the reduction of the induced module** with the
shifted character: the class of a closed state `a` acts on the class of a closed vector by the
twisted modes of `a`. -/
def twAct (n : ℤ) : D₀.CohZero 1 (fun _ => 0) →ₗ[ℂ] End ℂ (I.CohX σ) :=
  Submodule.liftQ ((D₀.exactZero 1 fun _ => 0).comap (D₀.closedZero 1 fun _ => 0).subtype)
    { toFun := I.twActEnd hn hF hσ n
      map_add' := fun a b => by
        refine LinearMap.ext fun x => ?_
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        refine congrArg (I.cohMk σ) (Subtype.ext ?_ :
          (⟨I.twMode hn hF n (a + b : D₀.closedZero 1 fun _ => 0) v, _⟩ : I.closedX σ) =
            ⟨I.twMode hn hF n a v, I.twMode_mem_closedX hn hF hσ a.2 n v.2⟩ +
              ⟨I.twMode hn hF n b v, I.twMode_mem_closedX hn hF hσ b.2 n v.2⟩)
        exact LinearMap.congr_fun (map_add (I.twMode hn hF n) (a : M₀) b) v
      map_smul' := fun c a => by
        refine LinearMap.ext fun x => ?_
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        refine congrArg (I.cohMk σ) (Subtype.ext ?_ :
          (⟨I.twMode hn hF n (c • a : D₀.closedZero 1 fun _ => 0) v, _⟩ : I.closedX σ) =
            c • ⟨I.twMode hn hF n a v, I.twMode_mem_closedX hn hF hσ a.2 n v.2⟩)
        exact LinearMap.congr_fun (map_smul (I.twMode hn hF n) c (a : M₀)) v }
    fun a ha => LinearMap.mem_ker.mpr (LinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (I.twMode_exact_left hn hF hσ ha n v.2))

/-- **The action of a class on a class.** -/
theorem twAct_mk (n : ℤ) (a : D₀.closedZero 1 fun _ => 0) (v : I.closedX σ) :
    I.twAct hn hF hσ n (D₀.cohZeroMk 1 _ a) (I.cohMk σ v) =
      I.cohMk σ ⟨I.twMode hn hF n a v, I.twMode_mem_closedX hn hF hσ a.2 n v.2⟩ := rfl

/-- The twisted modes of the closed states in the span of the hatted monomials preserve the closed
vectors in the span of the hatted monomials on the bottom. -/
theorem twMode_mem_hatClosedX {a : M₀} (ha : a ∈ D₀.hatClosed 1 fun _ => 0) (n : ℤ) {v : M}
    (hv : v ∈ I.hatClosedX σ) : I.twMode hn hF n a v ∈ I.hatClosedX σ :=
  ⟨I.twMode_mem_hatX hn hF ha.1 n hv.1,
    (I.twMode_mem_closedX hn hF hσ ha.2 n (I.hatClosedX_le σ hv)).2⟩

end Action

end Twisted

/-! ## §3  The action without a shift -/

theorem _root_.VOA.DSSln.Data.liNilpotent_zero (D₀ : Data W₀ N ℓ) :
    D₀.LiNilpotent (0 : Fin N → ℤ) := fun v => ⟨1, fun k hk => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine liE_succ_eq_zero 0 (fun m => ?_) k
  rw [hcur_mode]
  exact Finset.sum_eq_zero fun t _ => by rw [Pi.zero_apply, Int.cast_zero, zero_smul]⟩

section Untwisted

variable (hF : D₀.Free)

/-- **For the coweight zero the twisted modes are the modes.** -/
theorem twMode_zero (n : ℤ) (a : M₀) :
    I.twMode D₀.liNilpotent_zero hF n a = mode (W.Y (I.ι a)) n := by
  have ha : a ∈ End.eigenspace (mode (W₀.Y (D₀.hcur 0)) 0) ((0 : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, hcur_mode, Int.cast_zero, zero_smul]
    exact Finset.sum_eq_zero fun t _ => by rw [Pi.zero_apply, Int.cast_zero, zero_smul]
  refine LinearMap.ext fun v => ?_
  rw [I.twMode_of_mem _ hF ha n (K := 1) (fun k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine liE_succ_eq_zero 0 (fun m => ?_) k
    rw [hcur_mode]
    exact Finset.sum_eq_zero fun t _ => by rw [Pi.zero_apply, Int.cast_zero, zero_smul]),
    Finset.sum_range_one, liE, LiOp.E_zero, Module.End.one_apply]
  simp

/-- The modes of the states of the algebra on the complex of the module. -/
def modeL (n : ℤ) : M₀ →ₗ[ℂ] End ℂ M where
  toFun a := mode (W.Y (I.ι a)) n
  map_add' a b := by rw [map_add, map_add, mode_add]
  map_smul' c a := by rw [map_smul, map_smul, mode_smul, RingHom.id_apply]

/-- **For the weight zero the closed states act by their modes.** -/
theorem twAct_zero (hn : D₀.LiNilpotent fun t => (0 : Fin N → ℤ) (Fin.rev t)) {σ : Fin N → ℕ}
    (hσ : ∀ r s : Fin N, s.val = r.val + 1 →
      (σ r : ℤ) = (0 : Fin N → ℤ) (Fin.rev s) - (0 : Fin N → ℤ) (Fin.rev r)) (n : ℤ)
    (a : D₀.closedZero 1 fun _ => 0) (v : I.closedX σ) : ∃ h : I.modeL n a v ∈ I.closedX σ,
      I.twAct hn hF hσ n (D₀.cohZeroMk 1 _ a) (I.cohMk σ v) = I.cohMk σ ⟨I.modeL n a v, h⟩ := by
  have e : I.twMode hn hF n a = I.modeL n a := I.twMode_zero hF n a
  have h := I.twMode_mem_closedX hn hF hσ a.2 n v.2
  refine ⟨e ▸ h, (I.twAct_mk hn hF hσ n a v).trans (congrArg (I.cohMk σ) (Subtype.ext ?_))⟩
  exact LinearMap.congr_fun e v

end Untwisted

end Data.Induced

end

end VOA.DSSln
