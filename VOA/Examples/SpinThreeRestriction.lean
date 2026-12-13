/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.SpinThreeProducts
import VOA.Filtered.IndependentCreationWords

/-!
# Restricting spin-three products and bases of ordered words

An injective map need only preserve products, translation and the
vacuum. The ambient stress tensor can differ from the image of the
stress tensor of the subalgebra.
-/

namespace VOA.SpinThree

open Sl2SemiInfinite Sl2CosetConcrete AffineGeneral.VacuumCurrents
noncomputable section
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The generator relations internal to an ordinary VOA. -/
structure Relations (V : VertexOperatorAlgebra M) (w : M) : Prop where
  primary : PrimaryThree V.toPreVertexAlgebra.toSuper V.conformalVector w
  products : Products (voaTranslation V) V.conformalVector w V.centralCharge

variable {V : VertexOperatorAlgebra M} {U : SuperVertexAlgebra N} {H : TranslationCovariant U}
  {f : M →ₗ[ℂ] N}

/-- Product-preserving inclusion, with compatibility of translations. -/
structure Inclusion (V : VertexOperatorAlgebra M) (H : TranslationCovariant U)
    (f : M →ₗ[ℂ] N) : Prop where
  inj : Function.Injective f
  vac : f V.vacuum = U.vacuum
  modes : ∀ x n y, f (mode (V.Y x) n y) = mode (U.Y (f x)) n (f y)
  trans : ∀ x, f ((voaTranslation V).T x) = H.T (f x)

namespace Inclusion
variable (E : Inclusion V H f)
include E

theorem quasi (x : M) :
    f (quasiPrimary (voaTranslation V) x) = quasiPrimary H (f x) := by
  change f (mode (V.Y x) (-1) x - _) = _
  rw [map_sub, E.modes, map_smul, E.trans, E.trans]
  rfl

theorem restrict (w : M)
    (hp : PrimaryThree U (f V.conformalVector) (f w))
    (hq : Products H (f V.conformalVector) (f w) V.centralCharge) :
    Relations V w := by
  have m (x : M) (n : ℤ) (y : M) :
      f (mode (V.toPreVertexAlgebra.toSuper.Y x) n y) = mode (U.Y (f x)) n (f y) :=
    E.modes x n y
  refine ⟨⟨?_, fun n hn => ?_⟩, ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply E.inj
    rw [m, map_smul, hp.1]
  · apply E.inj
    rw [m, map_zero, hp.2 n hn]
  · apply E.inj
    rw [m, map_zero, hq.high j hj]
  · apply E.inj
    rw [m, map_smul, hq.sixth]
    exact congrArg ((V.centralCharge / 3) • ·) E.vac.symm
  · apply E.inj
    rw [m, map_zero, hq.fifth]
  · apply E.inj
    rw [m, map_smul, hq.fourth]
  · apply E.inj
    rw [m, E.trans, hq.third]
  · apply E.inj
    rw [m, map_add, map_smul, map_smul, E.quasi, E.trans, E.trans, hq.second]
  · apply E.inj
    rw [m, map_add, map_smul, map_smul, E.trans, E.quasi, E.trans, E.trans, E.trans, hq.first]

/-- A change of normalization multiplies each word by a unit. -/
theorem words {I : Type*} (u : I → M) (v : I → N) (s : I → ℂˣ)
    (h : ∀ i, f (u i) = (s i : ℂ) • v i) (l : List (I × ℕ)) :
    f (CreationWord.state V.toPreVertexAlgebra.toSuper u l) =
      ((l.map fun a => s a.1).prod : ℂˣ) • CreationWord.state U v l := by
  induction l with
  | nil => simp only [CreationWord.state, List.map_nil, List.prod_nil, one_smul]; exact E.vac
  | cons a l ih =>
    rw [CreationWord.state, CreationWord.state, List.map_cons, List.prod_cons, mul_smul]
    have m (x : M) (n : ℤ) (y : M) :
        f (mode (V.toPreVertexAlgebra.toSuper.Y x) n y) = mode (U.Y (f x)) n (f y) :=
      E.modes x n y
    rw [m, ih, h, map_smul U.Y, mode_smul, LinearMap.smul_apply]
    exact congrArg ((s a.1 : ℂ) • ·) (map_smul _ ((_ : ℂˣ) : ℂ) _)

/-- Transport an ambient basis to the actual graded component, keeping
the precise creation words and allowing a separate scale per field. -/
theorem word_basis {I ι : Type*} (n : ℤ) {S : Submodule ℂ N}
    (e : V.grading n ≃ₗ[ℂ] S) (he : ∀ x, (e x).val = f x.val)
    (u : I → M) (v : I → N) (s : I → ℂˣ) (h : ∀ i, f (u i) = (s i : ℂ) • v i)
    (l : ι → List (I × ℕ)) (b : Module.Basis ι ℂ S)
    (hb : ∀ i, (b i).val = CreationWord.state U v (l i)) :
    ∃ a : Module.Basis ι ℂ (V.grading n), ∀ i,
      (a i).val = CreationWord.state V.toPreVertexAlgebra.toSuper u (l i) := by
  let r (i : ι) : ℂˣ := ((l i).map fun a => s a.1).prod
  refine ⟨(b.unitsSMul r).map e.symm, fun i => E.inj ?_⟩
  rw [← he, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.unitsSMul_apply, E.words u v s h]
  change (r i : ℂ) • (b i).val = _
  rw [hb]
  rfl

end Inclusion
end
end VOA.SpinThree
