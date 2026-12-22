<!--
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Relative BRST comparison for affine commutants

The main theorem identifies the current commutant in $V$ with relative cohomology by the map $v\mapsto[v\otimes\mathbf 1\otimes\mathbf 1]$. For a simple complex Lie algebra, the arithmetic test is $(k+h)/h\notin\mathbb Q_{\le0}$, with $2h$ the adjoint Casimir in the chosen normalization. Start with [the theorem and proof](SimpleBRST.md), then [the conventions and sources](BRSTReferences.md).

## Where to look

| Question | Module | Result |
| --- | --- | --- |
| How are products on relative cohomology defined? | [RelativeProducts](RelativeProducts.md) | `VOA.RelativeProducts.Stable.prod_mk` computes a product on representatives. Both boundary witnesses stay relative. |
| Is this the existing rank-one map? | [RelativeComparison](RelativeComparison.md) | `VOA.RelativeEnergy.universal_comparison` uses the existing $\mathfrak{sl}_2$ complex. |
| Which hypotheses suffice for finite Lie data? | [AffineGauging](AffineGauging.md) | `Gauging.universal_comparison` and `Gauging.simple_comparison` take explicit spectral hypotheses. |
| How does simplicity discharge them? | [SimpleBRST](SimpleBRST.md) | `Gauging.Simple.comparison` and `comparison_simple` package the cohomology and product laws. |
| What if the matter has other currents? | [GaugedBetaGamma](GaugedBetaGamma.md) | `Gauging.Currents.gauge` takes any matter algebra with currents of level minus the Killing form. `Gauging.GaugedBetaGamma.cohomology` is the vertex superalgebra of a gauged beta-gamma system. |
| What are the correlation functions of BRST classes? | [GaugedBetaGamma](GaugedBetaGamma.md#correlation-functions) | `VOA.AffineGeneral.Gauge.Conformal.sphereCorr_cls` computes them on representatives. |
| How can I test an exceptional type? | [G₂ example](../scripts/audit/SimpleBRSTAxiomAudit.lean) | Both auxiliary choices give a nonzero vacuum class for $L_{-5/3}(\mathfrak g_2)$. |

The namespaces that begin with `Gauging` are relative to `VOA.AffineGeneral`. The rank-one and finite-basis constructions have separate carriers. The comparison in rank one preserves the existing map.

## Reading the code

1. [Space](../VOA/Gauging/Space.lean) and [GaugeTensor](../VOA/Examples/GaugeTensor.lean) define `Space` and `Action`. Supply a translated super vertex algebra with weights of nonnegative real part, finitely many below any bound, parity compatibility and a realized system of even weight-one currents.
2. [SimpleSpectrum](../VOA/AffineGeneral/SimpleSpectrum.lean) expresses the arithmetic test as `Nonresonant`. Use `nonresonant_iff` for the rational statement or `nonresonant_of_pos` for a sufficient half-plane test.
3. [SimpleComparison](../VOA/AffineGeneral/SimpleComparison.lean) constructs one ghost pair per basis vector. The field `computes` contains the two bijections, higher vanishing and the uniqueness statement. Use `map_mode`, `map_vacuum` and `map_translation` on the same insertion.
4. For the homotopy, start with [SpectralRetract](../VOA/RelativeCochain/SpectralRetract.lean) and [VacuumComparison](../VOA/RelativeCochain/VacuumComparison.lean). The local inverse on finite stable subspaces agrees on overlaps by uniqueness. No analytic completion enters.

## Credits

The construction extends Fedor K. Popov's relative complex, auxiliary insertion and tensor algebra, and uses LeanVOA's general affine and simple Lie algebra libraries. The development includes contributions by Davide Gaiotto, Astra 6.3 and Fable 5.2. Individual files retain their attribution. See [the bibliography](BRSTReferences.md) for the mathematical precedents.
