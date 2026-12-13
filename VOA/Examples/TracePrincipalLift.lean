/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CurrentIdealLift
import VOA.Examples.CurrentProjectionZero
import VOA.Examples.TraceIdeal

/-!
# A finite coefficient test for a principal coset ideal

Project a pure tensor onto diagonal energy zero. If the original
affine generator can be read from a right coefficient of this
projection, the projected state generates the diagonal ideal.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents DiagonalProjection TypeAWeyl QuotVOA
open scoped TensorProduct
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)
local notation "H" => Vacuum D 1 ⧸ maxIdeal D 1 (levelOne_shift I)
local notation "N" => (Fintype.card I : ℂ)

namespace TraceFactor

open VacuumMoments
variable {k : TraceLevel n} {M U : Type}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
  (C : TraceFactor n k M) (F : TraceFactor n k U) (hg : NegativeGenerated C.A)
  (hp : 0 < (k.val + 1 + (Fintype.card (Fin (n + 2)) : ℂ)).re)
local notation "J" => VacuumCurrents.tensor (TraceFactor.A C) B
local notation "T" => ambient (TraceFactor.Z C) W

/-- The ground-state tensor projected along the range of diagonal energy. -/
def groundLift (s : M) (i j : I) (a : ℕ) (hg : NegativeGenerated C.A)
    (hp : 0 < (k.val + 1 + N).re) : (J).invariants :=
  ⟨(C.energy_control hg hp).zeroPart (s ⊗ₜ[ℂ] rootGround W B i j a),
    (C.energy_control hg hp).zeroPart_mem _⟩

variable {s : M} {a b : ℕ} {i j : Fin (n + 2)}

theorem groundLift_grade (hb : s ∈ C.Z.toPreVertexAlgebra.toSuper.grading b) :
    C.groundLift s i j a hg hp ∈ C.algebra.grading (↑(b + a^2 : ℕ)) := by
  exact (C.energy_control hg hp).zeroPart_grade
    (tensor_ground_grade C.Z W B hb simple_cartan_model i j a)

/-- A coefficient condition on a single finite grade of the tensor product. -/
def Recovers (s : M) (i j : I) (a : ℕ) (hg : NegativeGenerated C.A)
    (hp : 0 < (k.val + 1 + N).re) : Prop :=
  ∃ f : H →ₗ[ℂ] ℂ, contractRight f (C.groundLift s i j a hg hp).val = s

theorem groundLift_nonzero (hs : s ≠ 0) (ht : C.Recovers s i j a hg hp) :
    C.groundLift s i j a hg hp ≠ 0 := by
  obtain ⟨f,hf⟩ := ht
  intro e
  rw [e] at hf
  exact hs (hf.symm.trans (map_zero _))

theorem groundLift_null (p : M →ₗ[ℂ] U) (h0 : p C.Z.vacuum = F.Z.vacuum)
    (hc : ∀ m a x, p (C.A.op m a x) = F.A.op m a (p x))
    (hgr : ∀ d x, x ∈ C.Z.grading d → p x ∈ F.Z.grading d)
    (hm : ∀ x m y, p.rTensor H (mode ((T).Y x) m y) =
      mode ((ambient F.Z W).Y (p.rTensor H x)) m (p.rTensor H y))
    (hg' : NegativeGenerated F.A) (ht : C.NullTests) (hs : p s = 0) :
    C.groundLift s i j a hg hp ∈ maxGradedIdeal C.algebra := by
  exact ht.1.le (LinearMap.mem_ker.mpr
    (tensor_zeroPart C.Z W C.A B F.Z F.A p h0 hc hgr hm
      (C.energy_control hg hp) (F.energy_control hg' hp) C.nonzero F.nonzero hs
      (rootGround W B i j a)))

theorem groundLift_principal (p : M →ₗ[ℂ] U) (hsur : Function.Surjective p)
    (hker : ∀ y : (J).invariants, y ∈ maxGradedIdeal C.algebra → p.rTensor H y.val = 0)
    (hs : CurrentGenerator C.Z C.A (LinearMap.ker p) s)
    (ht : C.Recovers s i j a hg hp)
    (hn : C.groundLift s i j a hg hp ∈ maxGradedIdeal C.algebra) :
    FieldImage.span (C.algebra.Y (C.groundLift s i j a hg hp)) = maxGradedIdeal C.algebra := by
  obtain ⟨f,hf⟩ := ht
  let x := C.groundLift s i j a hg hp
  have hle := coefficient_image C.Z W C.A C.real (simpleVOA_isSimple D 1 (levelOne_shift I))
    p hsur hs f hf
  apply le_antisymm ((FieldImage.le_iff C.algebra (maxGradedIdeal_isIdeal _)).mpr hn)
  intro y hy
  exact invariant_from_image T J (ambient_translation C.Z W) (ambient_even C.Z W)
    (tensor_realized C.Z W C.A B C.real (simple_realized D 1 (levelOne_shift I)))
    (C.energy_control hg hp) C.algebra (fun _ _ _ => rfl) (x := x) (y := y)
    (hle (LinearMap.mem_ker.mpr (hker y hy))) _ (FieldImage.isIdeal C.algebra x)
    (FieldImage.self_mem C.algebra x)

end TraceFactor
end
end VOA.AffineGeneral.MatrixCurrent
