<!--
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Relative BRST cohomology and affine cosets

## Which cohomology?

For a differential $Q$ on a space $C$ with a ghost grading, write $R$ for its relative subcomplex. Degrees refer to **ghost number**. The ungraded relative quotient is $\ker(Q|_R)/Q(R)$. In particular a relative boundary must have a primitive in $R$. A primitive in $C$ alone is insufficient.

For a Lie algebra $\mathfrak g$, impose **both** the antighost and total-current zero-mode constraints for **every** $a\in\mathfrak g$. The total current includes the adjoint ghost current. These conditions remove the extra weight-zero ghost states. The theorem about the full relative quotient does not assert a result about absolute cohomology.

## Sources and scope

| Reference | Precise point of contact | Scope of the Lean calculation |
| --- | --- | --- |
| P. Goddard, A. Kent and D. Olive, [*Virasoro algebras and coset space models*](https://doi.org/10.1016/0370-2693%2885%2991145-1), Physics Letters B **152** (1985), 88–92 | The coset stress tensor is the difference of the ambient and gauged stress tensors. | The relative boundary identity compares this difference with the total stress state when the conformal data are supplied. This alone does not identify the full commutant. |
| I. B. Frenkel, H. Garland and G. J. Zuckerman, [*Semi-infinite cohomology and string theory*](https://doi.org/10.1073/pnas.83.22.8442), PNAS **83** (1986), 8442–8446 | Background on semi-infinite complexes, ghosts and BRST cohomology. | The calculations here use the concrete vertex-algebra differential and the induced differential on a subspace. |
| C. Beem and N. Garner, [*On the semi-infinite cohomology of graded-unitary vertex algebras*](https://arxiv.org/abs/2509.10364v1), equation (3.2) and Definition 3.4 | The two families of zero-mode constraints for the full finite Lie algebra. | This is the relative convention used here. The algebraic comparison does not assume the graded-unitary structure used in their Hodge-theoretic results. |
| S. Hwang and H. Rhedin, [*The BRST formulation of G/H WZNW models*](https://arxiv.org/abs/hep-th/9305174v3), equations (2.14) and (3.7) | The sum of the two gauged stress tensors and the ghost stress is BRST exact. Their relative condition in (3.7) uses the Cartan antighost zero modes. | The stress identity motivates the primitive. One must also check that the primitive obeys **all** relative constraints above. Their cohomology statement uses different hypotheses and a different relative space. |
| C. Beem, M. Lemos, P. Liendo, W. Peelaers, L. Rastelli and B. C. van Rees, [*Infinite chiral symmetry in four dimensions*](https://arxiv.org/abs/1312.5344v3), Communications in Mathematical Physics **336** (2015), 1359–1433, Sections 3.4 and 5.1–5.3 | Matter with currents of level $-2h^\vee$ is gauged by relative BRST cohomology. The matter of the examples consists of symplectic bosons. | [GaugedBetaGamma](GaugedBetaGamma.md) constructs the cohomology as a vertex superalgebra and computes its central charge and the levels of its flavour currents. Their conjectures on generators of the cohomology are not formalized. |
| T. Arakawa, [*Chiral algebras of class S and Moore–Tachikawa symplectic varieties*](https://arxiv.org/abs/1811.01577v2), Propositions 3.2 and 3.4 | Proposition 3.2 gives the extra $H^\bullet(\mathfrak g,\mathbb C)$ factor in absolute cohomology for objects of the indicated Kazhdan–Lusztig category. Proposition 3.4 proves higher relative vanishing with loop freeness and cofreeness assumptions. | The comparison here proceeds by contracting nonzero energy on finite stable spaces. It does not formalize the absolute splitting or assume those freeness conditions. |
| T. Arakawa, T. Creutzig and A. R. Linshaw, [*W-algebras as coset vertex algebras*](https://arxiv.org/abs/1801.03822v4), Lemma 2.1 and equation (3) | At $k+h^\vee\notin\mathbb Q_{\le0}$, maps from the vacuum module identify with the generalized zero space of the Sugawara operator for $M\in\mathrm{KL}_k$. Equation (3) introduces the diagonal commutant. | The analogue here is stated for an actual graded current action. Ambient weight induction and Casimir traces give the needed spectral facts. No identification with a principal W-algebra follows from this comparison alone. |
| D. I. Panyushev, [*On the Dynkin index of a principal $\mathfrak{sl}_2$-subalgebra*](https://arxiv.org/abs/0903.0398v1), Definitions 1 and 2 | Definition 2 gives the Andreev–Vinberg–Elashvili index as a quotient of trace forms. See also E. M. Andreev, E. B. Vinberg and A. G. Elashvili, *Orbits of greatest dimension in semisimple linear Lie groups*, Functional Analysis and Its Applications **1** (1967), 257–261. | One nonzero $\mathfrak{sl}_2$ triple suffices to compute the sign and rationality needed here. The triple need not be principal. |

## Conventions for comparison

* **Modes.** The coefficient of $z^{-r-1}$ is the vertex product $u_{(r)}$. For weight-one currents this is the current mode of index $r$. For a stress tensor $\omega$ the conformal mode $L_n$ is $\omega_{(n+1)}$.
* **Levels.** Fix a symmetric invariant form $\kappa$. The adjoint Casimir acts by $2h$ for the corresponding dual basis. For complex simple $\mathfrak g$, the Killing form is $2h\kappa$. In the long-root normalization $h=h^\vee$. Matter at level $k$ and auxiliary at $-k-2h$ cancel the ghost level $2h$. For any finite-dimensional $\mathfrak g$ the level of the ghosts, as a bilinear form, is the Killing form, and the level of the matter must be its negative.
* **Grading.** The ambient grading has finite-dimensional pieces. Its weights have nonnegative real part, with finitely many below any bound. The matter Sugawara energy can differ from the ambient grading operator. The argument does not assume it diagonalizable on all of $V$.
* **Precedent.** The references above identify the relevant definitions and results under their own hypotheses. The explicit choice of representatives, trace argument, contraction and checks on actual quotient products describe this implementation. No claim of mathematical priority is intended.
