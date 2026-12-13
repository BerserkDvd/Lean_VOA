/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl3WeightCasimir

/-!
# Weyl extraction of the trivial multiplicity for sl₃

The zero-weight cochains of the positive root algebra have four even and
four odd summands. The two maps below are the parity components of the
sum of the differential and the opposite-root codifferential. Their
composites act by the Casimir on each summand. This computes the invariant
dimension in every finite-dimensional complex sl₃ module.
-/

namespace VOA.AffineSl3.Weyl

open LieModule
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule Sl3 M] [LieModule ℂ Sl3 M]

variable (M) in
abbrev Even := wt M 0 0 × wt M 1 1 × wt M 2 1 × wt M 1 2

variable (M) in
abbrev Odd := wt M 1 0 × wt M 0 1 × wt M 1 1 × wt M 2 2

/-- Degree zero and degree two to degrees one and three. -/
def toOdd : Even M →ₗ[ℂ] Odd M where
  toFun x :=
    let t := x.1
    let u := x.2.1
    let v := x.2.2.1
    let w := x.2.2.2
    (⟨⁅e1, t.val⁆ - ⁅f2, u.val⁆ - ⁅f12, v.val⁆,
        Submodule.sub_mem _ (Submodule.sub_mem _ (e1_wt t.property) (f2_wt u.property))
          (f12_wt v.property)⟩,
     ⟨⁅e2, t.val⁆ + ⁅f1, u.val⁆ - ⁅f12, w.val⁆,
        Submodule.sub_mem _ (Submodule.add_mem _ (e2_wt t.property) (f1_wt u.property))
          (f12_wt w.property)⟩,
     ⟨⁅e12, t.val⁆ - u.val + ⁅f1, v.val⁆ + ⁅f2, w.val⁆,
        Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
          (e12_wt t.property) u.property) (f1_wt v.property)) (f2_wt w.property)⟩,
     ⟨⁅e12, u.val⁆ - ⁅e2, v.val⁆ + ⁅e1, w.val⁆,
        Submodule.add_mem _ (Submodule.sub_mem _ (e12_wt u.property) (e2_wt v.property))
          (e1_wt w.property)⟩)
  map_add' := by intros; ext <;> simp only [Prod.fst_add, Prod.snd_add,
    Submodule.coe_add, lie_add] <;> abel
  map_smul' := by intros; ext <;> simp [lie_smul, smul_add, smul_sub]

/-- Degree one and degree three to degrees zero and two. -/
def toEven : Odd M →ₗ[ℂ] Even M where
  toFun x :=
    let a := x.1
    let b := x.2.1
    let c := x.2.2.1
    let r := x.2.2.2
    (⟨⁅f1, a.val⁆ + ⁅f2, b.val⁆ + ⁅f12, c.val⁆,
        Submodule.add_mem _ (Submodule.add_mem _ (f1_wt a.property) (f2_wt b.property))
          (f12_wt c.property)⟩,
     ⟨⁅e1, b.val⁆ - ⁅e2, a.val⁆ - c.val + ⁅f12, r.val⁆,
        Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
          (e1_wt b.property) (e2_wt a.property)) c.property) (f12_wt r.property)⟩,
     ⟨⁅e1, c.val⁆ - ⁅e12, a.val⁆ - ⁅f2, r.val⁆,
        Submodule.sub_mem _ (Submodule.sub_mem _ (e1_wt c.property) (e12_wt a.property))
          (f2_wt r.property)⟩,
     ⟨⁅e2, c.val⁆ - ⁅e12, b.val⁆ + ⁅f1, r.val⁆,
        Submodule.add_mem _ (Submodule.sub_mem _ (e2_wt c.property) (e12_wt b.property))
          (f1_wt r.property)⟩)
  map_add' := by intros; ext <;> simp only [Prod.fst_add, Prod.snd_add,
    Submodule.coe_add, lie_add] <;> abel
  map_smul' := by intros; ext <;> simp [lie_smul, smul_add, smul_sub]


local macro "root_square" h:term : tactic =>
  `(tactic| (
    dsimp [toOdd, toEven, cas]
    simp only [lie_add, lie_sub, leibniz_lie e1 f1, leibniz_lie e2 f2,
      leibniz_lie e12 f12, leibniz_lie e1 f2, leibniz_lie e2 f1, leibniz_lie e1 f12,
      leibniz_lie e2 f12, leibniz_lie e12 f1, leibniz_lie e12 f2, leibniz_lie f2 f1,
      leibniz_lie e1 e2, leibniz_lie e1 e12, leibniz_lie e2 e12, leibniz_lie f1 f12,
      leibniz_lie f2 f12, e1_f1, e2_f2, e12_f12, e1_f2, e2_f1, e1_f12, e2_f12, e12_f1,
      e12_f2, f2_f1, e1_e2, e1_e12, e2_e12, f1_f12, f2_f12, add_lie, neg_lie, zero_lie,
      ($h).1, ($h).2, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    module))

theorem odd_square (x : Odd M) :
    (toOdd (toEven x)).1.val = cas 1 0 x.1.val ∧
    (toOdd (toEven x)).2.1.val = cas 0 1 x.2.1.val ∧
    (toOdd (toEven x)).2.2.1.val = cas 1 1 x.2.2.1.val ∧
    (toOdd (toEven x)).2.2.2.val = cas 2 2 x.2.2.2.val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · root_square x.1.property
  · root_square x.2.1.property
  · root_square x.2.2.1.property
  · root_square x.2.2.2.property

theorem even_square (x : Even M) :
    (toEven (toOdd x)).1.val = cas 0 0 x.1.val ∧
    (toEven (toOdd x)).2.1.val = cas 1 1 x.2.1.val ∧
    (toEven (toOdd x)).2.2.1.val = cas 2 1 x.2.2.1.val ∧
    (toEven (toOdd x)).2.2.2.val = cas 1 2 x.2.2.2.val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · root_square x.1.property
  · root_square x.2.1.property
  · root_square x.2.2.1.property
  · root_square x.2.2.2.property


variable [FiniteDimensional ℂ M]

theorem toOdd_surjective : Function.Surjective (toOdd (M := M)) := by
  have hi : Function.Injective ((toOdd (M := M)).comp toEven) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change toOdd (toEven x) = 0 at hx
    have e := odd_square x
    rw [hx] at e
    obtain ⟨a, b, c, r⟩ := e
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
      (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · exact cas_kernel_pos x.1.property (by decide) a.symm
    · exact cas_kernel_pos x.2.1.property (by decide) b.symm
    · exact cas_kernel_pos x.2.2.1.property (by decide) c.symm
    · exact cas_kernel_pos x.2.2.2.property (by decide) r.symm
  intro y
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hi y
  exact ⟨toEven x, hx⟩

omit [FiniteDimensional ℂ M] in
/-- Insert an invariant as a degree-zero cochain. -/
def insertInvariant : maxTrivSubmodule ℂ Sl3 M →ₗ[ℂ] Even M where
  toFun x := (⟨x.val, by
    have h := (mem_maxTrivSubmodule ℂ Sl3 M x.val).mp x.property
    constructor <;> simp [h]⟩, 0, 0, 0)
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp

omit [FiniteDimensional ℂ M] in
theorem insertInvariant_injective : Function.Injective (insertInvariant (M := M)) :=
  fun _ _ e => Subtype.ext (congrArg (fun x : Even M => x.1.val) e)

theorem ker_toOdd : LinearMap.ker (toOdd (M := M)) = LinearMap.range insertInvariant := by
  ext x
  constructor
  · intro hx
    have e := even_square x
    rw [LinearMap.mem_ker.mp hx, map_zero] at e
    obtain ⟨t, u, v, w⟩ := e
    have h := cas_kernel_zero x.1.property t.symm
    refine ⟨⟨x.1.val, (mem_maxTrivSubmodule ℂ Sl3 M _).mpr h⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_)
      (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · exact (cas_kernel_pos x.2.1.property (by decide) u.symm).symm
    · exact (cas_kernel_pos x.2.2.1.property (by decide) v.symm).symm
    · exact (cas_kernel_pos x.2.2.2.property (by decide) w.symm).symm
  · rintro ⟨y, rfl⟩
    have h := (mem_maxTrivSubmodule ℂ Sl3 M y.val).mp y.property
    rw [LinearMap.mem_ker]
    ext <;> simp [toOdd, insertInvariant, h]

variable (M) in
/-- The six-term Weyl formula for the multiplicity of the trivial representation,
in simple-root coordinates. It uses no irreducible decomposition. -/
theorem multiplicity :
    (Module.finrank ℂ (maxTrivSubmodule ℂ Sl3 M) : ℤ) =
      (Module.finrank ℂ (wt M 0 0) : ℤ) - Module.finrank ℂ (wt M 1 0) -
      Module.finrank ℂ (wt M 0 1) + Module.finrank ℂ (wt M 2 1) +
      Module.finrank ℂ (wt M 1 2) - Module.finrank ℂ (wt M 2 2) := by
  have h := (toOdd (M := M)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr toOdd_surjective, finrank_top, ker_toOdd,
    LinearMap.finrank_range_of_inj insertInvariant_injective] at h
  simp only [Even, Odd, Module.finrank_prod] at h
  omega

end
end VOA.AffineSl3.Weyl
