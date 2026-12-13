/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.DiagonalProjection
import VOA.Core.CurrentMoments
import VOA.Core.DeformationLiftedModes
import VOA.Core.TensorVOA

/-!
# Vacuum projection for diagonal current actions

For currents whose span is closed under zero products and whose modes
generate a simple VOA, the vacuum functional separates subspaces stable
under nonnegative modes. Consequently the joint kernel for any diagonal
action embeds into the horizontal invariants on the other factor.
-/

namespace VOA.DiagonalProjection
open VacuumMoments Module
open scoped TensorProduct
noncomputable section

variable {ι V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
variable {W : VertexOperatorAlgebra V} {g : ι → V}

/-- The family of nonnegative modes of the marked states. -/
def nonnegModes (W : VertexOperatorAlgebra V) (g : ι → V) (p : ι × ℕ) : End ℂ V :=
  mode (W.Y (g p.1)) p.2

private inductive Desc (W : VertexOperatorAlgebra V) (g : ι → V)
    (S : Submodule ℂ V) : V → Prop
  | base {v} : v ∈ S → Desc W g S v
  | add {x y} : Desc W g S x → Desc W g S y → Desc W g S (x + y)
  | scale (c : ℂ) {x} : Desc W g S x → Desc W g S (c • x)
  | create (i : ι) {n : ℤ} (hn : n < 0) {x} : Desc W g S x → Desc W g S (W.smul (g i) n x)

private theorem desc_stable (hw : ∀ i, g i ∈ W.grading 1)
    (hc : ∀ i j, W.smul (g i) 0 (g j) ∈ Submodule.span ℂ (Set.range g))
    {S : Submodule ℂ V} (hs : ∀ p x, x ∈ S → nonnegModes W g p x ∈ S)
    {x : V} (hx : Desc W g S x) (i : ι) (m : ℤ) :
    Desc W g S (W.smul (g i) m x) := by
  induction hx generalizing i m with
  | @base x h =>
    rcases lt_or_ge m 0 with hm | hm
    · exact .create i hm (.base h)
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      exact .base (hs (i,n) x h)
  | add _ _ h k =>
    rw [PreVertexAlgebra.smul_add_right]
    exact .add (h i m) (k i m)
  | scale c _ h =>
    rw [PreVertexAlgebra.smul_smul_right]
    exact .scale c (h i m)
  | @create j n hn x hx ih =>
    have hb := W.smul_mem_grading (hw i) (hw j) 1
    rw [show (1 : ℤ) + 1 - 1 - 1 = 0 by decide, W.vacuum_grade] at hb
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hb
    have h0 : Desc W g S 0 := .base S.zero_mem
    have hbr : Desc W g S (W.smul (W.smul (g i) 0 (g j)) (m+n) x) := by
      refine Submodule.span_induction
        (p := fun a _ => Desc W g S (W.smul a (m+n) x)) ?_ ?_ ?_ ?_ (hc i j)
      · rintro _ ⟨k, rfl⟩
        exact ih k _
      · rwa [PreVertexAlgebra.smul_zero_left]
      · intro a b _ _ ha hb
        rw [PreVertexAlgebra.smul_add_left]
        exact .add ha hb
      · intro c a _ ha
        rw [PreVertexAlgebra.smul_smul_left]
        exact .scale c ha
    rw [sub_eq_iff_eq_add.mp (Deform.current_mode_commutator (hw i) (hw j) β hβ.symm x m n)]
    refine .add (.add hbr ?_) (.create j hn (ih i m))
    split
    · exact .scale _ hx
    · exact h0

/-- The vacuum coordinate detects every nonzero subspace stable under
nonnegative currents. No positivity of an invariant form is needed. -/
theorem separates_bra (hs : W.IsSimple) (hg : Cyclic W g)
    (hw : ∀ i, g i ∈ W.grading 1)
    (hc : ∀ i j, W.smul (g i) 0 (g j) ∈ Submodule.span ℂ (Set.range g)) :
    Separates (nonnegModes W g) (bra W hs.vacuum_ne_zero) := by
  intro S hS hk
  let D : Submodule ℂ V :=
    { carrier := {x | Desc W g S x}
      zero_mem' := .base S.zero_mem
      add_mem' := fun ha hb => .add ha hb
      smul_mem' := fun c _ ha => .scale c ha }
  have hi : W.IsIdeal D := hg.isIdeal D fun i m _ hx => desc_stable hw hc hS hx i m
  have hd (x : V) (hx : Desc W g S x) : bra W hs.vacuum_ne_zero x = 0 := by
    induction hx with
    | base h => exact hk h
    | add _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | scale c _ h => rw [map_smul, h, smul_zero]
    | create i hn _ _ => exact bra_creation _ (by decide : (0 : ℤ) < 1) (hw i) hn _
  have he : D = ⊥ := by
    refine (hs.2 D hi).resolve_right fun ht => ?_
    have hv : W.vacuum ∈ D := ht.symm ▸ Submodule.mem_top
    exact one_ne_zero ((bra_vacuum W hs.vacuum_ne_zero).symm.trans (hd _ hv))
  have hle : S ≤ D := fun _ h => Desc.base h
  exact bot_unique (hle.trans he.le)

/-- A zero mode of a current has zero vacuum component on every state. -/
theorem bra_zero_mode (hv : W.vacuum ≠ 0) {a : V} (ha : a ∈ W.grading 1) (x : V) :
    bra W hv (W.smul a 0 x) = 0 := by
  apply (RigidBridge.vacCoeff_eq_iff hv _ _).mpr
  have h := piHom_mem W 0 x
  rw [W.vacuum_grade] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have e := ModeCommutant.mode_piHom ha 0 0 x
  rw [← hc, PreVertexAlgebra.smul_smul_right, W.smul_vacuum_nonneg _ le_rfl, smul_zero,
    show (1 : ℤ) + 0 - 0 - 1 = 0 by decide] at e
  rw [zero_smul]
  exact e.symm

/-- The horizontal invariants for the degree-zero operators on the second factor. -/
def horizontal (B : ι × ℕ → End ℂ U) : Submodule ℂ U :=
  ⨅ i, LinearMap.ker (B (i,0))

theorem project_mem_horizontal (hv : W.vacuum ≠ 0) (hw : ∀ i, g i ∈ W.grading 1)
    {B : ι × ℕ → End ℂ U} {x : V ⊗[ℂ] U} (hx : x ∈ invariants (nonnegModes W g) B) :
    project (bra W hv) x ∈ horizontal B := by
  simp only [horizontal, Submodule.mem_iInf, LinearMap.mem_ker]
  intro i
  exact right_annihilates hx (i,0) (bra_zero_mode hv (hw i))

/-- Vacuum projection of the diagonal invariants with values in the horizontal invariants. -/
def vacuumProjection (hv : W.vacuum ≠ 0) (hw : ∀ i, g i ∈ W.grading 1)
    (B : ι × ℕ → End ℂ U) : invariants (nonnegModes W g) B →ₗ[ℂ] horizontal B :=
  ((project (bra W hv)).comp
    (invariants (nonnegModes W g) B).subtype).codRestrict _ fun x =>
      project_mem_horizontal _ hw x.property

theorem vacuumProjection_injective (hs : W.IsSimple) (hg : Cyclic W g)
    (hw : ∀ i, g i ∈ W.grading 1)
    (hc : ∀ i j, W.smul (g i) 0 (g j) ∈ Submodule.span ℂ (Set.range g))
    (B : ι × ℕ → End ℂ U) :
    Function.Injective (vacuumProjection hs.vacuum_ne_zero hw B) :=
  fun x y h => Subtype.ext (injOn (separates_bra hs hg hw hc) B
    x.property y.property (congrArg Subtype.val h))

/-- A negative diagonal mode projects to the corresponding mode on the second factor.
This identity holds even on tensors outside the joint kernel. -/
theorem project_creation (hv : W.vacuum ≠ 0) {a : V} {j n : ℤ} (hj : 0 < j)
    (ha : a ∈ W.grading j) (hn : n < 0) (b : End ℂ U) (x : V ⊗[ℂ] U) :
    project (bra W hv) (((mode (W.Y a) n).rTensor U + b.lTensor V) x) =
      b (project (bra W hv) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v u =>
    have h : bra W hv (mode (W.Y a) n v) = 0 := bra_creation hv hj ha hn v
    simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      map_add, project_tmul, h, zero_smul, zero_add, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Contraction respects the convolution grading used for tensor products of VOAs. -/
theorem project_grading (hv : W.vacuum ≠ 0) (T : SuperVertexAlgebra U)
    {h : ℂ} {x : V ⊗[ℂ] U}
    (hx : x ∈ TensorVA.tenGrading W.toPreVertexAlgebra.toSuper T h) :
    project (bra W hv) x ∈ T.grading h := by
  refine TensorVA.tenGrading_induction W.toPreVertexAlgebra.toSuper T
    (motive := fun z => project (bra W hv) z ∈ T.grading h) ?_ ?_ ?_ ?_ hx
  · simp
  · intro x y hx hy
    rw [map_add]
    exact (T.grading h).add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact (T.grading h).smul_mem c hx
  intro a v ha u hu
  rw [project_tmul]
  by_cases hz : a = 0
  · rw [hz, sub_zero] at hu
    exact (T.grading h).smul_mem _ hu
  change v ∈ W.toPreVertexAlgebra.gradingC a at ha
  by_cases hℤ : ∃ n : ℤ, (n : ℂ) = a
  · obtain ⟨n, rfl⟩ := hℤ
    rw [W.toPreVertexAlgebra.gradingC_intCast] at ha
    rw [bra_vanish W hv (by exact_mod_cast hz : n ≠ 0) ha, zero_smul]
    exact (T.grading h).zero_mem
  rw [W.toPreVertexAlgebra.gradingC_of_not_int hℤ, Submodule.mem_bot] at ha
  simp [ha]

/-- The dimension bound uses only the horizontal invariants at the same weight. -/
theorem current_finrank_le (hs : W.IsSimple) (hg : Cyclic W g)
    (hw : ∀ i, g i ∈ W.grading 1)
    (hc : ∀ i j, W.smul (g i) 0 (g j) ∈ Submodule.span ℂ (Set.range g))
    (T : SuperVertexAlgebra U) (B : ι × ℕ → End ℂ U) (h : ℂ) :
    finrank ℂ ↥(invariants (nonnegModes W g) B ⊓
      TensorVA.tenGrading W.toPreVertexAlgebra.toSuper T h) ≤
      finrank ℂ ↥(horizontal B ⊓ T.grading h) := by
  have := T.finrank h
  have : Module.Finite ℂ ↥(horizontal B ⊓ T.grading h) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective _)
  exact finrank_le (separates_bra hs hg hw hc) (B := B) inf_le_left fun x hx =>
    ⟨project_mem_horizontal _ hw hx.1, project_grading _ T hx.2⟩

end
end VOA.DiagonalProjection
