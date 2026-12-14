<!--
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Products on relative BRST cohomology

For a super vertex algebra with differential $Q$, fix a linear subspace $R$ stable under $Q$, the parity sign and every product of two elements of $R$. The quotient in `VOA.RelativeProducts.Stable.H` is

$$\ker(Q|_R) / Q(R).$$

`Stable.prod_mk` gives the product on representatives. If $y=Qz$ with $z\in R$ and $Qx=0$, a primitive for $x_{(n)}y$ is $(\operatorname{sgn} x)_{(n)}z$. In the other slot use $z_{(n)}y$ for $(Qz)_{(n)}y$. Both primitives belong to $R$. This distinction matters because a primitive in the ambient complex may violate the relative conditions.

For the diagonal $\mathfrak{sl}_2$ action at total matter level $-4$, `VOA.RelativeEnergy.stable` verifies the hypotheses on the intersection of the three antighost and three total-current kernels. With the auxiliary vacuum insertion, `map_mode` and `map_translation` show that the canonical map preserves every mode and $x_{(-2)}\mathbf 1$. These statements need no spectrum or simplicity hypothesis. They give operations on the quotient without requiring bijectivity.

This uses Fedor K. Popov's BRST and affine coset constructions, in particular `VOA.Core.BRSTCohomology` and `VOA.Examples.Sl2CosetRelativeAuxiliary`. Build `VOA.Examples.Sl2RelativeProducts` and run `lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false scripts/audit/RelativeProductsAxiomAudit.lean` to check both modules.

## Lean statement and conventions

Here `B.Q` is the BRST differential, `sgn` acts by parity and `R` is the relative subspace. For `h : Stable B R`, `h.Z` consists of relative cycles and `h.I.mkQ` takes the class modulo relative boundaries. See [Beem–Garner (3.2)](BRSTReferences.md) for the relative convention.

Verbatim excerpts from [`RelativeProducts.lean`](../VOA/Core/RelativeProducts.lean) in their local Lean context.

```lean
structure Stable (B : BRSTComplex V) (R : Submodule ℂ M) : Prop where
  differential : ∀ x ∈ R, B.Q x ∈ R
  parity : ∀ x ∈ R, sgn V x ∈ R
  product : ∀ x ∈ R, ∀ y ∈ R, ∀ n : ℤ, mode (V.Y x) n y ∈ R

theorem prod_mk (n : ℤ) (x y : h.Z) :
    h.prod n (h.I.mkQ x) (h.I.mkQ y) = h.I.mkQ (h.productZ n x y) := rfl
```

[Check the declarations and the module audit](../scripts/audit/RelativeProductsAxiomAudit.lean).
