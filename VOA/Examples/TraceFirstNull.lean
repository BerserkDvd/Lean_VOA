/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixNullCoinvariants
import VOA.Examples.TraceNullBound

/-!
# The first null state of a diagonal type A coset at integral level

For each matrix root, take the invariant representative of the vacuum
tensored with an explicit root string at level one, modulo the image of
the diagonal energy. It is nonzero, dies in the simple quotient, and
attains the lower bound on the degree. Uniqueness here refers to this
specified class in the coinvariants.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection VacuumMoments QuotVOA
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "N" => (Fintype.card I : ℂ)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)

/-- The first homogeneous part of an ideal is annihilated by every
mode that lowers the grading. -/
theorem lowest_modes {M : Type*} [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra M) {P : Submodule ℂ M} (hp : V.IsIdeal P)
    {d : ℕ} (hmin : ∀ r : ℕ, ∀ z : V.grading r, z.val ∈ P → z ≠ 0 → d ≤ r)
    (x : V.grading d) (hx : x.val ∈ P)
    {m l : ℤ} {a : M} (ha : a ∈ V.grading l) (hm : l ≤ m) :
    V.smul a m x.val = 0 := by
  have he := V.smul_mem_grading ha x.property m
  rcases lt_or_ge (l + d - m - 1) 0 with h | h
  · rwa [V.positivity _ h, Submodule.mem_bot] at he
  obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le h
  rw [hr] at he
  by_contra hn
  have := hmin r ⟨_,he⟩ (hp a x.val m hx) (fun e => hn (congrArg Subtype.val e))
  omega

namespace TraceFactor
variable {k : TraceLevel n} {κ q : ℕ}

theorem natural_shift (hk : k.val = κ) : 0 < (k.val + 1 + N).re := by
  rw [hk]
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
  positivity

theorem simple_root_relation (hk : k.val = κ) {i j : I} (hne : i ≠ j) :
    rootPower (simpleFactor k).A (matrixRoot i j) (κ + 1) = 0 :=
  simple_power D card_ne (regular_shift k.property.1) hk (matrixRoot i j) (root_twice hne)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (C : TraceFactor n k V)

def Drops (d : ℕ) : Prop :=
  Module.finrank ℂ (C.algebra.grading d) < Nat.card (TraceParts n d)

theorem piece_ge (d : ℕ) :
    Module.finrank ℂ (C.algebra.grading d) ≤
      Module.finrank ℂ (piece (ambient C.Z W) (C.A.tensor B) d) :=
  let := piece_finite (ambient C.Z W) (C.A.tensor B) d
  LinearMap.finrank_le_finrank_of_injective (f := C.toPiece d) (C.toPiece_injective d)

theorem drop_of_power (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    {i j : I} (hne : i ≠ j) (he : rootPower C.A (matrixRoot i j) q = 0) :
    C.Drops (q * (q + 1)) :=
  lt_of_le_of_lt (C.piece_ge (q * (q + 1)))
    ((strict_of_root_power C.Z W C.A B (C.energy_control hg hp) hg simple_cartan_model
      (integral_of_generated B (simple_generated 1 (levelOne_shift I)))
      (simple_covariant D 1 (levelOne_shift I)) (simple_zero_L D 1 (levelOne_shift I))
      hne he).trans_eq
      (simple_singlet_count (n := n) (q * (q + 1))))

def rootState (i j : Fin (n + 2)) (q : ℕ) : H :=
  rootString W B (matrixRoot i j) (rootGround W B i j q) q

def classMap := (LinearMap.range (sugawaraEnergy (ambient C.Z W) (C.A.tensor B))).mkQ

def Represents (x : (C.A.tensor B).invariants) (y : H) : Prop :=
  C.classMap x.val = C.classMap (C.Z.vacuum ⊗ₜ[ℂ] y)

theorem representative_unique (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    {x x' : (C.A.tensor B).invariants} {y : H}
    (hx : C.Represents x y) (hx' : C.Represents x' y) : x = x' :=
  Subtype.ext ((C.energy_control hg hp).quotient_injOn x.property x'.property
    (Eq.trans hx (Eq.symm hx')))

private theorem grade_cast' {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U : SuperVertexAlgebra M) (d : ℕ) (x : M) (h : x ∈ U.grading d) :
    x ∈ U.grading (↑(d:ℤ)) := by rwa [Int.cast_natCast]

private theorem promote {M U : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup U] [Module ℂ U] (Z : SuperVertexAlgebra M) (S : Submodule ℂ M)
    (F : VertexOperatorAlgebra S) (p : M →ₗ[ℂ] U) (d : ℕ) (v : M)
    (hg : ∀ x : S, x.val ∈ Z.grading (↑(d : ℤ)) → x ∈ F.grading d)
    (h : ∃ z ∈ Z.grading d ⊓ S, z ≠ 0 ∧ p z = p v) :
    ∃ x : F.grading d, x ≠ 0 ∧ p x.val.val = p v := by
  obtain ⟨z,hz,hn,he⟩ := h
  exact ⟨⟨⟨z,hz.2⟩,hg _ (grade_cast' Z d z hz.1)⟩,
    fun e => hn (congrArg (fun a : F.grading d => a.val.val) e),he⟩

theorem root_representative (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    (hf : C.Free) {i j : I} (hne : i ≠ j) (q : ℕ) :
    ∃ x : C.algebra.grading (↑(q * (q + 1) : ℕ)), x ≠ 0 ∧
      C.Represents x.val (rootState i j q) := by
  have hc := ((simple_singlet_count (n := n) (q * (q + 1))).trans
    (hf.count (q * (q + 1))).symm).le.trans (C.piece_ge (q * (q + 1)))
  exact promote (ambient C.Z W) (C.A.tensor B).invariants C.algebra C.classMap (q * (q + 1))
    (C.Z.vacuum ⊗ₜ[ℂ] rootState i j q) (fun _ hx => hx)
    (nonzero_string (q := q) (i := i) (j := j) C.Z W C.A B (C.energy_control hg hp) hg
      simple_cartan_model (integral_of_generated B (simple_generated 1 (levelOne_shift I))) hc
      (simple_covariant D 1 (levelOne_shift I)) (simple_zero_L D 1 (levelOne_shift I)) hne)

end

theorem first_drop (hk : k.val = κ) :
    (simpleFactor k).Drops ((κ + 1) * (κ + 2)) :=
  drop_of_power (simpleFactor k) (simple_generated k.val (regular_shift k.property.1))
    (natural_shift hk) (show (0 : I) ≠ 1 from zero_ne_one) (simple_root_relation hk zero_ne_one)

section
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (C : TraceFactor n k V) (F : TraceFactor n k U)

private theorem zero_tmul {M U P : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P]
    (f : M ⊗[ℂ] P →ₗ[ℂ] U) {x : M} (hx : x = 0) (y : P) :
    f (x ⊗ₜ[ℂ] y) = 0 := by rw [hx, TensorProduct.zero_tmul, map_zero]

theorem power_class (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    {i j : I} (he : rootPower C.A (matrixRoot i j) q = 0) :
    C.classMap (C.Z.vacuum ⊗ₜ[ℂ] rootState i j q) = 0 :=
  transfer_power C.Z W C.A B (C.energy_control hg hp) (matrixRoot i j) q
    (rootGround W B i j q) (zero_tmul C.classMap he (rootGround W B i j q))

theorem killed_class (p : V →ₗ[ℂ] U) (h0 : p C.Z.vacuum = F.Z.vacuum)
    (hc : ∀ m a x, p (C.A.op m a x) = F.A.op m a (p x))
    (hgr : ∀ d x, x ∈ C.Z.grading d → p x ∈ F.Z.grading d)
    (hm : ∀ x m y, p.rTensor H (mode ((ambient C.Z W).Y x) m y) =
      mode ((ambient F.Z W).Y (p.rTensor H x)) m (p.rTensor H y))
    (hg : NegativeGenerated F.A) (hp : 0 < (k.val + 1 + N).re) (ht : C.NullTests)
    {x : (C.A.tensor B).invariants} {y : H} (hx : C.Represents x y)
    (hy : F.classMap (F.Z.vacuum ⊗ₜ[ℂ] y) = 0) : x ∈ maxGradedIdeal C.algebra :=
  ht.1.le (LinearMap.mem_ker.mpr (class_null C.Z W C.A B F.Z F.A p C.nonzero F.nonzero h0 hc
    hgr hm (F.energy_control hg hp) x.property y hx hy))

/-- There is exactly one invariant in this specified class. It is nonzero
and belongs to the maximal graded ideal. -/
def RootNull (i j : I) (q : ℕ) : Prop :=
  ∃! x : C.algebra.grading (↑(q * (q + 1) : ℕ)),
    C.Represents x.val (rootState i j q) ∧ x ≠ 0 ∧ x.val ∈ maxGradedIdeal C.algebra

theorem root_null (hg : NegativeGenerated C.A) (hp : 0 < (k.val + 1 + N).re)
    (hf : C.Free) {i j : I} (hne : i ≠ j)
    (ht : ∀ x, C.Represents x (rootState i j q) → x ∈ maxGradedIdeal C.algebra) :
    C.RootNull i j q := by
  obtain ⟨x,hx,he⟩ := C.root_representative hg hp hf hne q
  exact ⟨x, ⟨he,hx,ht x.val he⟩, fun _ hz =>
    Subtype.ext (C.representative_unique hg hp hz.1 he)⟩

end

theorem first_null (hk : k.val = κ) {i j : I} (hne : i ≠ j) :
    (universalFactor k).RootNull i j (κ + 1) :=
  root_null (universalFactor k) (universal_generated k.val) (natural_shift hk)
    (universal_basis k) hne (fun _ hx =>
      killed_class (universalFactor k) (simpleFactor k)
        (simpleProjection D k.val (regular_shift k.property.1)) rfl
        (fun m a x => (simple_modes D k.val (regular_shift k.property.1) m a x).symm)
        (fun _ _ hy => SimpleQuot.maxQuotientVOA_mkQ_grading
          (affineVOA D k.val (regular_shift k.property.1)) hy)
        (Sl2DiagonalQuotient.tensor_mode (affineVOA D k.val (regular_shift k.property.1)) W)
        (simple_generated k.val (regular_shift k.property.1)) (natural_shift hk)
        (universal_null_tests k (natural_shift hk)) hx
        (power_class (simpleFactor k) (simple_generated k.val (regular_shift k.property.1))
          (natural_shift hk) (simple_root_relation hk hne)))

theorem first_null_modes (hk : k.val = κ)
    (x : (universalFactor k).algebra.grading (↑((κ + 1) * (κ + 2) : ℕ)))
    (hx : x.val ∈ maxGradedIdeal (universalFactor k).algebra)
    {m l : ℤ} {a} (ha : a ∈ (universalFactor k).algebra.grading l) (hm : l ≤ m) :
    (universalFactor k).algebra.smul a m x.val = 0 :=
  lowest_modes _ (maxGradedIdeal_isIdeal (universalFactor k).algebra)
    (d := (κ + 1) * (κ + 2)) (fun _ _ => null_degree (universalFactor k)
      (universal_generated k.val) (universal_null_tests k (natural_shift hk)) hk)
    x hx ha hm

/-- The first failure of the free character, with an explicit class
of null states for each matrix root. -/
theorem integral_first_null (r κ : ℕ) (hk : 0 < κ) :
    let z := positiveLevel r κ (by simpa using hk)
    (∀ d < (κ + 1) * (κ + 2), Both z d) ∧
      (simpleFactor z).Drops ((κ + 1) * (κ + 2)) ∧
      ∀ i j : Fin (r + 2), i ≠ j → (universalFactor z).RootNull i j (κ + 1) :=
  ⟨fun _ hd => integral_basis r κ hk hd, first_drop (κ := κ) rfl,
    fun _ _ h => first_null (κ := κ) rfl h⟩

end TraceFactor

end
end VOA.AffineGeneral.MatrixCurrent
