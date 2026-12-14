<!--
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Relative BRST comparison for affine sl₂

Let $V$ carry even weight-one currents at level $k$, with translation covariance, parity compatible with the ambient grading and support in the natural numbers. The homogeneous pieces are finite dimensional. Write $C(V)$ for the joint kernel of their nonnegative modes. Assume $k+2$ is outside the nonpositive rationals.

`VOA.RelativeEnergy.universal_comparison` identifies the existing map

$$C(V)\longrightarrow H^0_{\mathrm{rel}}(V\otimes V^{-k-4}(\mathfrak{sl}_2)\otimes bc),
\quad x\longmapsto [x\otimes\mathbf1\otimes\mathbf1].$$

The same map to the ungraded relative quotient is bijective. Every other relative cohomology group vanishes. The products and translation on representatives are described in [RelativeProducts](RelativeProducts.md). The proof uses the action on $V$ and allows a kernel in the universal affine map.

## Proof and scope

1. `Sl2RelativeBridge` puts the ghost grading of Fedor K. Popov's relative complex into cochain form. `Sl2DualCurrent` and `Sl2Transgression` construct a primitive of degree $-1$ which preserves both relative constraints. The anticommutator with $Q$ is the sum of the matter Sugawara, auxiliary and ghost energies.
2. The matter Sugawara operator can differ from the ambient grading. The root-string argument in `Sl2CasimirKernel` and induction on ambient weight in `Sl2SugawaraKernel` identify its zero space, exclude nilpotent chains there and exclude negative integral eigenvalues. After tensoring, the weight-zero ghost calculation uses the antighost equations to remove the extra zero modes.
3. The field-linear lemmas in `VOA.RelativeCochain` invert the energy off its zero space on finite invariant subspaces. Uniqueness makes the inverse compatible on overlaps. This gives an algebraic retraction and a unique coset representative modulo relative boundaries. The complex uses a single differential on the full space so the comparison with the ungraded quotient is explicit.

`RelativeEnergy.comparison` allows an auxiliary VOA with nonzero vacuum and the stated Sugawara conformal vector. `conformal_difference` gives the relative boundary already at noncritical level. The excluded arithmetic locus remains open under these hypotheses.

The spectral arguments incorporate work of Astra 6.3, Fable 5.2 and Davide Gaiotto. See the retained notices and the reference in `Sl2SugawaraKernel`. Build `VOA.Examples.Sl2VacuumReduction` and run `lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false scripts/audit/RelativeComparisonAxiomAudit.lean`. The probe specializes to simple matter at level one with universal auxiliary at level $-5$ and proves the vacuum class is nonzero.

## Lean statement and conventions

Here `A` is the translated matter action. `B₀` is the constructed universal action at level $-k-4$. The symbols `hv`, `hp`, `ten`, `pg` and `hg` carry parity and tensor grading data, obtained from the stated support and compatibility assumptions. `HMap 0` is the degree-zero map. Compare [Hwang–Rhedin (2.14) and Arakawa–Creutzig–Linshaw, Lemma 2.1](BRSTReferences.md).

Verbatim excerpts from [`Sl2VacuumReduction.lean`](../VOA/Examples/Sl2VacuumReduction.lean) in their local Lean context.

```lean
theorem universal_comparison :
    Function.Bijective (auxiliaryCosetToRelativeCohomology A B₀ hv hp ten (sum_complement k) hg) ∧
    Function.Bijective (fun x : cosetSubspace A.toAffineSl2Action =>
      (vacuumInclusion A B₀ hv hp ten (sum_complement k) hg).HMap 0 (classOf x)) ∧
    (∀ j : ℤ, j ≠ 0 → Subsingleton ((rel D pg hg).Cohomology j)) :=
  let h := comparison A (universal l₀ hl₀) B₀ hv hn (universalVacuum_ne_zero l₀ hl₀)
    (sum_complement k) (universalAction_sugawara l₀ hl₀) hk
  ⟨h.1, h.2.1, h.2.2.1⟩
```

[Check the declarations and the module audit](../scripts/audit/RelativeComparisonAxiomAudit.lean).
