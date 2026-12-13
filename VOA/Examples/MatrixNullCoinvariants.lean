/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixGroundProbe
import VOA.Examples.MatrixCoinvariants
import VOA.Examples.MatrixEnergyQuotient

/-!
# A strict character bound from a relation in the first factor

Move the root power across the tensor product modulo the diagonal
energy. The invariant functional detects a nonzero horizontal singlet
in the kernel of the map to coinvariants.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl Sl2SemiInfinite Sl2CosetConcrete
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n]
  {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  {k : ℂ}
local notation "I" => Fin n
local notation "L" => sl (Fin n) ℂ
local notation "N" => (Fintype.card (Fin n) : ℂ)
variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
  (X : VacuumCurrents (form (Fin n)) k V.vacuum)
  (Y : VacuumCurrents (form (Fin n)) 1 W.vacuum)
local notation "T" => ambient V W
local notation "J" => X.tensor Y
variable {E : End ℂ (M ⊗[ℂ] P)}
  (h : CurrentEnergy (ambient V W) (X.tensor Y) E)
  (hg : NegativeGenerated X)
local notation "R" => LinearMap.range E
local notation "Q" => Submodule.mkQ R
local notation "ι" => TensorProduct.mk ℂ M P V.vacuum
local notation "G" => TensorVA.tenGrading V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
local notation "H" => W.toPreVertexAlgebra.toSuper.grading

variable (C : CartanModel W Y) (hi : (matrixAction Y).Integral)

include h in
theorem transfer_power (e : L) (q : ℕ) (y : P)
    (hz : Q (rootPower X e q ⊗ₜ[ℂ] y) = 0) :
    Q (ι (rootString W Y e y q)) = 0 := by
  have step (x : P) (r : ℕ) :
      rootString W Y e (Y.op (-1) e x) r = rootString W Y e x (r + 1) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [rootString.eq_2, ih, ← rootString.eq_2]
  induction q generalizing y with
  | zero => exact hz
  | succ q ih =>
    rw [rootPower, transfer V W X Y h (-1) (by decide), TensorProduct.tmul_neg,
      map_neg, neg_eq_zero] at hz
    rw [← step]
    exact ih _ hz

omit [NeZero n] in
private theorem strict_range {U Z : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ U] (f : U →ₗ[ℂ] Z)
    (u : U) (hne : u ≠ 0) (hu : f u = 0) :
    Module.finrank ℂ (LinearMap.range f) < Module.finrank ℂ U := by
  have hp : 0 < Module.finrank ℂ (LinearMap.ker f) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨u,hu⟩, fun e => hne (congrArg Subtype.val e)⟩
  have := f.finrank_range_add_finrank_ker
  omega

private theorem kill_casimir (y u : P)
    {U : Type*} [AddCommGroup U] [Module ℂ U] (g : P →ₗ[ℂ] U)
      (he : ∀ a v, g (Y.op 0 a v) = 0) : g (y + (matrixAction Y).cas u) = g y := by
    rw [map_add, add_eq_left, Action.cas_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => he (matrixRoot i j) _

include h hg C hi in
theorem strict_piece_bound {d : ℕ} {x : P} (hx : x ∈ H d)
    (f : P →ₗ[ℂ] ℂ) (hf : ∀ a y, f (Y.op 0 a y) = 0) (hne : f x ≠ 0)
    (hz : Q (ι x) = 0) :
    Module.finrank ℂ (piece T J d) < Module.finrank ℂ (horizontal W Y d) := by
  obtain ⟨y,hy,u,rfl⟩ := split_horizontal W Y C.real C.one hi hx
  rw [kill_casimir W Y y u f hf] at hne
  let F := ((Q).comp ι).comp (horizontal W Y d).subtype
  have hker : F ⟨y,hy⟩ = 0 :=
    (kill_casimir W Y y u ((Q).comp ι) (horizontal_zero V W X Y h)).symm.trans hz
  have hn : (⟨y,hy⟩ : horizontal W Y d) ≠ 0 := by
    intro e
    exact hne ((congrArg f (show y = 0 from congrArg Subtype.val e)).trans (map_zero f))
  have hr (z : piece T J d) : Q z.val ∈ LinearMap.range F := by
    obtain ⟨v,hv,e⟩ := singlet_representative V W X Y h hg C.real C.one hi d z.property.1
    exact ⟨⟨v,hv⟩,e.symm⟩
  let g := ((Q).comp (piece T J d).subtype).codRestrict (LinearMap.range F) hr
  refine lt_of_le_of_lt (LinearMap.finrank_le_finrank_of_injective (f := g) ?_)
    (strict_range F _ hn hker)
  intro a b e
  exact Subtype.ext (h.quotient_injOn a.property.2 b.property.2 (congrArg Subtype.val e))

include h hg C hi in
theorem strict_of_root_power (hc : ∀ m, Y.Covariant (W.L m) m)
    (hz : ∀ m a x, W.L m (Y.op 0 a x) = Y.op 0 a (W.L m x)) {i j : I} (hne : i ≠ j)
    {q : ℕ} (hp : rootPower X (matrixRoot i j) q = 0) :
    Module.finrank ℂ (piece T J ((q * (q + 1) : ℕ) : ℂ)) <
      Module.finrank ℂ (horizontal W Y (q * (q + 1))) := by
  refine strict_piece_bound V W X Y h hg C hi (ground_string_grade W Y C i j q)
    (evenProbe W C.nonzero q) (probe_zero W Y C hz q) ?_ ?_
  · rw [probe_string W Y C hc hz hne]
    exact_mod_cast Nat.factorial_ne_zero q
  apply transfer_power V W X Y h
  rw [hp, TensorProduct.zero_tmul, map_zero]

include h in
theorem vacuum_class {d : ℕ} (x : P) (hx : x ∈ H d) :
    ∃ z ∈ piece T J d, Q z = Q (ι x) := by
  have hv : ι x ∈ G d := by
    have e := tmul_mem_tenGrading_add V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      (k := d) V.toPreVertexAlgebra.toSuper.vacuum_mem hx
    rw [zero_add] at e
    exact e
  obtain ⟨z,hz,ha,u,hu⟩ := h.split_grade hv
  exact ⟨z,⟨hz,ha⟩, ((Submodule.Quotient.eq R).mpr
    ⟨u, eq_sub_of_add_eq' hu.symm⟩).symm⟩

section
open DiagonalProjection VacuumMoments
variable [Nontrivial (Fin n)] {U : Type*} [AddCommGroup U] [Module ℂ U]
  (Z : VertexOperatorAlgebra U) (X' : VacuumCurrents (form (Fin n)) k Z.vacuum)
  (p : M →ₗ[ℂ] U)
  (hv : V.vacuum ≠ 0) (hz : Z.vacuum ≠ 0)
  (h0 : p V.vacuum = Z.vacuum)
  (hc : ∀ m a x, p (X.op m a x) = X'.op m a (p x))
  (hgr : ∀ i x, x ∈ V.grading i → p x ∈ Z.grading i)
  (hm : ∀ x m y, p.rTensor P (mode ((ambient V W).Y x) m y) =
    mode ((ambient Z W).Y (p.rTensor P x)) m (p.rTensor P y))
local notation "E₁" => sugawaraEnergy T J
local notation "E₂" => sugawaraEnergy (ambient Z W) (X'.tensor Y)

include hz h0 hc hgr hm in
theorem class_null
    (ht : CurrentEnergy (ambient Z W) (X'.tensor Y)
      (sugawaraEnergy (ambient Z W) (X'.tensor Y)))
    {z : M ⊗[ℂ] P} (ha : z ∈ (J).invariants) (x : P)
    (he : (LinearMap.range E₁).mkQ z = (LinearMap.range E₁).mkQ (ι x))
    (hy : (LinearMap.range E₂).mkQ (Z.vacuum ⊗ₜ[ℂ] x) = 0) :
    project (bra V hv) z = 0 := by
  let t := p.rTensor P
  have ht0 : t (V.vacuum ⊗ₜ[ℂ] W.vacuum) = Z.vacuum ⊗ₜ[ℂ] W.vacuum := by
    rw [LinearMap.rTensor_tmul, h0]
  have tc := tensor_current_map V W X Y Z X' p hc
  have ha' : t z ∈ (X'.tensor Y).invariants := by
    intro m hn a
    rw [← tc, ha m hn a, map_zero]
  have hq : (LinearMap.range E₂).mkQ (t z) = (LinearMap.range E₂).mkQ 0 := by
    rw [map_zero, ← hy]
    obtain ⟨u,hu⟩ := (Submodule.Quotient.eq (LinearMap.range E₁)).mp he
    refine (Submodule.Quotient.eq (LinearMap.range E₂)).mpr ⟨t u, ?_⟩
    have e := energy_map T (ambient Z W) J (X'.tensor Y) t ht0 hm tc u
    rw [← e, hu, map_sub]
    change _ - t (V.vacuum ⊗ₜ[ℂ] x) = _
    rw [LinearMap.rTensor_tmul, h0]
  have he' := ht.quotient_injOn ha' (X'.tensor Y).invariants.zero_mem hq
  rw [← bra_tensor V Z p h0 hv hz hgr, he', map_zero]

end

include h hg C hi in
/-- The invariant representative of a detectable class is nonzero when
the horizontal upper bound is attained. -/
theorem nonzero_class {d : ℕ} (hfull :
    Module.finrank ℂ (horizontal W Y d) ≤ Module.finrank ℂ (piece T J d))
    {x : P} (hx : x ∈ H d) (f : P →ₗ[ℂ] ℂ) (hf : ∀ a y, f (Y.op 0 a y) = 0)
    (hne : f x ≠ 0) :
    ∃ z ∈ piece T J d, z ≠ 0 ∧ Q z = Q (ι x) := by
  obtain ⟨z,hz,he⟩ := vacuum_class V W X Y h x hx
  refine ⟨z,hz,fun hz' => ?_,he⟩
  exact hfull.not_gt (strict_piece_bound V W X Y h hg C hi hx f hf hne
    (he.symm.trans ((congrArg Q hz').trans (map_zero _))))

include h hg C hi in
/-- At equality in the horizontal bound every invariant functional
on a homogeneous component factors through the vacuum class there. -/
theorem probe_class {d : ℕ} (hfull :
    Module.finrank ℂ (horizontal W Y d) ≤ Module.finrank ℂ (piece T J d))
    (f : P →ₗ[ℂ] ℂ) (hf : ∀ a y, f (Y.op 0 a y) = 0)
    {x y : P} (hx : x ∈ H d) (hy : y ∈ H d)
    {c : ℂ} (he : c • Q (ι x) = Q (ι y)) : c • f x = f y := by
  by_contra hn
  have ht := strict_piece_bound V W X Y h hg C hi
    ((H d).sub_mem ((H d).smul_mem c hx) hy) f hf
    (by rw [map_sub, map_smul]; exact sub_ne_zero.mpr hn)
    (by rw [map_sub, map_smul, map_sub, map_smul, he, sub_self])
  exact hfull.not_gt ht

include h hg C hi in
theorem nonzero_string {q : ℕ} (hfull :
    Module.finrank ℂ (horizontal W Y (q * (q + 1))) ≤
      Module.finrank ℂ (piece T J (↑(q * (q + 1) : ℕ) : ℂ)))
    (hc : ∀ m, Y.Covariant (W.L m) m)
    (hz : ∀ m a x, W.L m (Y.op 0 a x) = Y.op 0 a (W.L m x)) {i j : I} (hne : i ≠ j) :
    ∃ z ∈ piece T J (↑(q * (q + 1) : ℕ) : ℂ), z ≠ 0 ∧
      Q z = Q (ι (rootString W Y (matrixRoot i j) (rootGround W Y i j q) q)) :=
  nonzero_class V W X Y h hg C hi hfull (ground_string_grade W Y C i j q)
    (evenProbe W C.nonzero q) (probe_zero W Y C hz q)
    (ne_of_eq_of_ne (probe_string W Y C hc hz hne q) (by exact_mod_cast Nat.factorial_ne_zero q))


end
end VOA.AffineGeneral.MatrixCurrent
