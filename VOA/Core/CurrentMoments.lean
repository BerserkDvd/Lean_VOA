/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.VacuumMoments
import VOA.Core.ModeCommutant

/-!
# Comparing current moments by commuting modes

When the commutators of annihilation modes with creation modes are finite
linear combinations of modes and scalars, their coefficients determine all
vacuum moments. Pair the two vacua and close
under simultaneous creation modes and linear combinations. Commuting a
nonnegative mode through the creation modes preserves this relation.
This argument uses neither simplicity nor a spanning hypothesis.
-/

namespace VOA.VacuumMoments

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι V U : Type*}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
variable {W : VertexOperatorAlgebra V} {T : VertexOperatorAlgebra U}
variable {g : ι → V} {f : ι → U}

/-- A negative mode of a positive-weight state cannot produce a vacuum component. -/
theorem bra_creation (hv : W.vacuum ≠ 0) {a : V} {j : ℤ} (hj : 0 < j)
    (ha : a ∈ W.grading j) {n : ℤ} (hn : n < 0) (x : V) :
    bra W hv (W.smul a n x) = 0 := by
  apply (RigidBridge.vacCoeff_eq_iff hv _ _).mpr
  have hz := piHom_mem W (n + 1 - j) x
  rw [W.positivity _ (by omega), Submodule.mem_bot] at hz
  have h := ModeCommutant.mode_piHom ha n (n + 1 - j) x
  rw [hz, PreVertexAlgebra.smul_zero_right, show j + (n + 1 - j) - n - 1 = 0 by ring] at h
  rw [zero_smul]
  exact h.symm

/-- A finite sum of marked modes applied to `x`. A list allows repeated terms
and requires no finiteness assumption on the alphabet. -/
noncomputable def modeSum (W : VertexOperatorAlgebra V) (g : ι → V) (x : V) :
    List (ℂ × ι × ℤ) → V
  | [] => 0
  | (c, i, m) :: l => c • W.smul (g i) m x + modeSum W g x l

/-- Only commutators across the creation/annihilation split are needed. -/
def ModeCommutators (W : VertexOperatorAlgebra V) (g : ι → V)
    (B : ι → ι → ℤ → ℤ → ℂ) (A : ι → ι → ℤ → ℤ → List (ℂ × ι × ℤ)) : Prop :=
  ∀ i j m n, 0 ≤ m → n < 0 → ∀ x,
    W.smul (g i) m (W.smul (g j) n x) - W.smul (g j) n (W.smul (g i) m x) =
      modeSum W g x (A i j m n) + B i j m n • x

private inductive Paired (W : VertexOperatorAlgebra V) (g : ι → V)
    (T : VertexOperatorAlgebra U) (f : ι → U) : V → U → Prop
  | vacuum : Paired W g T f W.vacuum T.vacuum
  | add {x y u v} : Paired W g T f x u → Paired W g T f y v → Paired W g T f (x + y) (u + v)
  | scale (c : ℂ) {x u} : Paired W g T f x u → Paired W g T f (c • x) (c • u)
  | create (i : ι) {n : ℤ} (hn : n < 0) {x u} : Paired W g T f x u →
      Paired W g T f (W.smul (g i) n x) (T.smul (f i) n u)

/-- Matching positive-weight fields with the same linear commutators have
the same vacuum moments at every word, even on different carriers. -/
theorem moment_eq_of_mode_commutators (hv : W.vacuum ≠ 0) (ht : T.vacuum ≠ 0)
    (wg : ∀ i, ∃ j : ℤ, 0 < j ∧ g i ∈ W.grading j)
    (wf : ∀ i, ∃ j : ℤ, 0 < j ∧ f i ∈ T.grading j)
    {B : ι → ι → ℤ → ℤ → ℂ} {A : ι → ι → ℤ → ℤ → List (ℂ × ι × ℤ)}
    (hg : ModeCommutators W g B A) (hf : ModeCommutators T f B A)
    (w : Word ι) : moment W g hv w = moment T f ht w := by
  have hz : Paired W g T f 0 0 := by
    simpa only [zero_smul] using
      (Paired.scale 0 (.vacuum : Paired W g T f W.vacuum T.vacuum))
  have step (i : ι) (m : ℤ) {x u} (h : Paired W g T f x u) :
      Paired W g T f (W.smul (g i) m x) (T.smul (f i) m u) := by
    induction h generalizing i m with
    | vacuum =>
      rcases lt_or_ge m 0 with hm | hm
      · exact .create i hm .vacuum
      rw [W.smul_vacuum_nonneg _ hm, T.smul_vacuum_nonneg _ hm]
      exact hz
    | add _ _ ih ih' =>
      rw [PreVertexAlgebra.smul_add_right, PreVertexAlgebra.smul_add_right]
      exact .add (ih i m) (ih' i m)
    | scale c _ ih =>
      rw [PreVertexAlgebra.smul_smul_right, PreVertexAlgebra.smul_smul_right]
      exact .scale c (ih i m)
    | @create j n hn x u h ih =>
      rcases lt_or_ge m 0 with hm | hm
      · exact .create i hm (.create j hn h)
      rw [sub_eq_iff_eq_add.mp (hg i j m n hm hn x), sub_eq_iff_eq_add.mp (hf i j m n hm hn u)]
      have sums (l : List (ℂ × ι × ℤ)) : Paired W g T f (modeSum W g x l) (modeSum T f u l) := by
        induction l with
        | nil => exact hz
        | cons t _ ih' => exact .add (.scale t.1 (ih t.2.1 t.2.2)) ih'
      exact .add (.add (sums _) (.scale _ h)) (.create j hn (ih i m))
  have acts : Paired W g T f (act W g w W.vacuum) (act T f w T.vacuum) := by
    induction w with
    | nil => exact .vacuum
    | cons l _ ih => exact step l.1 l.2 ih
  have same {x u} (h : Paired W g T f x u) : bra W hv x = bra T ht u := by
    induction h with
    | vacuum => rw [bra_vacuum, bra_vacuum]
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
    | scale c _ ih => rw [map_smul, map_smul, ih]
    | create i hn _ _ =>
      obtain ⟨_, hj, ha⟩ := wg i
      obtain ⟨_, hl, hb⟩ := wf i
      rw [bra_creation hv hj ha hn, bra_creation ht hl hb hn]
  exact same acts

/-- The commutation data of the marked stress tensor depend only on the charge. -/
theorem virasoro_commutators (W : VertexOperatorAlgebra V) :
    ModeCommutators W (fun _ : Unit => W.conformalVector)
      (fun _ _ m n => if m - 1 + (n - 1) = 0 then
        ((((m - 1 : ℤ) : ℂ) ^ 3 - (m - 1 : ℤ)) / 12 * W.centralCharge) else 0)
      (fun _ _ m n => [(((m - 1 : ℤ) : ℂ) - (n - 1 : ℤ), (), m - 1 + (n - 1) + 1)]) := by
  intro _ _ m n _ _ x
  have e := DFunLike.congr_fun (W.L_virasoro (m - 1) (n - 1)) x
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, VertexOperatorAlgebra.L_def, sub_add_cancel] at e
  simp only [modeSum, add_zero, PreVertexAlgebra.smul_def]
  split_ifs at e ⊢ <;> simpa only [LinearMap.smul_apply, Module.End.one_apply,
    LinearMap.zero_apply, zero_smul] using e

/-- Vacuum moments of the stress tensor are universal at fixed central charge. -/
theorem stress_moments (hv : W.vacuum ≠ 0) (ht : T.vacuum ≠ 0)
    (hc : W.centralCharge = T.centralCharge) (w : Word Unit) :
    moment W (fun _ => W.conformalVector) hv w =
      moment T (fun _ => T.conformalVector) ht w := by
  have e := virasoro_commutators W
  rw [hc] at e
  exact moment_eq_of_mode_commutators hv ht (fun _ => ⟨2, by decide, W.conformal_mem⟩)
    (fun _ => ⟨2, by decide, T.conformal_mem⟩) e (virasoro_commutators T) w

end VOA.VacuumMoments
