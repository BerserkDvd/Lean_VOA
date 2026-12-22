<!--
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
-->

# Relative BRST comparison for a simple Lie algebra

Let $\mathfrak g$ be a finite-dimensional complex simple Lie algebra with a nondegenerate symmetric invariant form $\kappa$. Write $K=2h\kappa$ for the Killing form. The number $h$ depends on the form and is nonzero. For the standard long-root normalization it is $h^\vee$.

Let $V$ be a translated super vertex algebra with finite-dimensional weight spaces and compatible parity. Its weights have nonnegative real part, with finitely many below any bound. Suppose its even weight-one currents realize an affine action of $\mathfrak g$ at level $k$. Let $C(V)$ denote the common kernel of all current modes with index at least zero. Assume
$$
  \frac{k+h}{h}\notin\mathbb Q_{\le 0}.
$$

In `VOA.AffineGeneral.Gauging.Simple`, `comparison` proves that vacuum insertion induces an isomorphism
$$
 C(V) \longrightarrow H^0_{\rm rel}
 \bigl(V\otimes V^{-k-2h}(\mathfrak g)\otimes bc(\mathfrak g)\bigr),
 \quad v\longmapsto [v\otimes\mathbf1\otimes\mathbf1].
$$
The other relative degrees vanish. The same insertion gives a linear bijection onto the full relative quotient and preserves all integer products, the vacuum and translation there. Every cycle is cohomologous to the insertion of a unique invariant. The theorem constructs the ghost pairs and requires no spectral input from the caller.

`comparison_simple` gives the separate calculation for $L_{-k-2h}(\mathfrak g)$ as auxiliary. The matter action can factor through an affine quotient in either case. The two calculations do not require a comparison of the two auxiliary complexes. The level condition is sufficient. The result leaves resonant levels and absolute cohomology open.

## Why one triple suffices

1. `SimpleTrace.exists_triple` uses a Cartan subalgebra and a nonzero root to obtain a triple $(H,e,f)$. If all roots vanished, the Cartan subalgebra would be the whole algebra, contradicting non-abelianity.
2. For a finite-dimensional representation $R$ on $P$, the form $B(x,y)=\operatorname{Tr}_P(R(x)R(y))$ is invariant. Use the dual basis to write $B(x,y)=\kappa(Tx,y)$. For an eigenvalue $s$ of $T$, the vectors satisfying $B(x,-)=s\kappa(x,-)$ form a nonzero ideal. Simplicity makes $B=s\kappa$, including the case $s=0$.
3. Apply the finite $\mathfrak{sl}_2$ string calculation in `RootTrace.square` to the same $H$ in $R$ and in the adjoint representation. Then $p=B(H,H)$ and $q=K(H,H)$ are natural numbers. If $p=0$, the kernel of $R$ contains $H\ne0$ and is the whole algebra. In particular $q\ne0$. Contracting with the dual tensor gives
$$
  q\operatorname{Tr}_P\Omega=2h\,p\dim\mathfrak g.
$$
4. `SimpleTrace.eigen` applies the formula to a Casimir eigenspace inside any finite stable subspace. Every eigenvalue divided by $2h$ is a nonnegative rational. The zero eigenspace consists of invariants. If $\Omega^2x=0$, then $\Omega x$ is invariant, hence every $R(a)x$ is in the kernel and is invariant too. Expanding $\Omega x$ now gives zero. This proves `SimpleTrace.square_iff`.
5. Let $E=L_0^{\rm Sug}$. A positive mode of index $m$ lowers the ambient weight and shifts the $E$-eigenvalue by $-m$. Induction on weight reduces a nonpositive integral eigenvalue to the primary case, where $2(k+h)E=\Omega$. The arithmetic condition excludes negative integers. Applying the same argument to a vector with $E^2x=0$ and using `square_iff` gives
$$
 \ker E^2=\ker E=C(V),\qquad
 \ker(E+r)=0\quad(r=1,2,\dots).
$$
These are precisely the inputs to the relative comparison. No complete reducibility theorem or classification by Dynkin type is used.

## Dictionary for the Lean statement

| Lean expression | Mathematical meaning |
| --- | --- |
| `D : LieData κ (Fin n)` | A basis indexed by $n=\dim\mathfrak g$, its $\kappa$-dual and the adjoint Casimir identity. The scalar `D.h` is $h$. |
| `[FiniteDimensional ℂ 𝔤]` and `[LieAlgebra.IsSimple ℂ 𝔤]` | The finite-dimensional complex Lie algebra is simple. The proof constructs its own $\mathfrak{sl}_2$ triple. |
| `U : Space M` and `X : Action U κ k` | The ambient space, its grading and translation, and the actual action at level $k$. The matter image may be a quotient. |
| `X.C.invariants` | The subspace killed by every $J_r(a)$ for $r\ge 0$. Invariance under the horizontal Lie algebra alone would be weaker. |
| `h : Nonresonant D.h k` | Here `h` is a proof. The scalar in the formula is `D.h`. For natural $p,q$ with $q\ne0$, $p\,h+q(k+h)\ne0$. The equivalence with the rational exclusion uses `SimpleTrace.h_ne`. |
| `h.ne` and `pairs D` | Derived noncriticality of the matter level and the constructed system of $n$ charged ghost pairs. The complementary level is $-k-2h$. |
| `computes` | Bijections with the ungraded relative quotient and relative $H^0$, vanishing in every other degree and a unique invariant representative for each cycle modulo boundaries. Its primitive need not be unique. |
| `map_mode`, `map_vacuum` and `map_translation` | The same map to the full quotient preserves every integer product, the vacuum and translation expressed by the $(-2)$-product with the vacuum. |

For $G_2$ with normalized form $K/8$, one has $h=4$ and $n=14$. At matter level $-5/3$ the shifted ratio is $7/12$ and the auxiliary level is $-19/3$. The [Lean test](../scripts/audit/SimpleBRSTAxiomAudit.lean) constructs this action and verifies the two comparisons and a nonzero vacuum image in each case. It uses the explicit Lie algebra and its simplicity proof. No character formula is an input.

For the spectral result compare **Arakawa–Creutzig–Linshaw, Lemma 2.1**. The quotient of trace forms in the proof is the **Andreev–Vinberg–Elashvili index**. See [Sources and scope](BRSTReferences.md) for the formulas and the differences in hypotheses.

## Lean statement and conventions

The section variables are decoded above. In the last two declarations `X` is the same matter action and only the auxiliary vacuum changes.

Verbatim excerpts from [`SimpleComparison.lean`](../VOA/AffineGeneral/SimpleComparison.lean) in their local Lean context.

```lean
structure ComputesWithProducts {N : Type*} [AddCommGroup N] [Module ℂ N]
    {V : SuperVertexAlgebra N} {F : Family (Fin n) V} {D : LieData κ (Fin n)}
    {A : Gauge D.basis F} (I : Gauge.Insertion A X.C.invariants) : Prop where
  computes : Computes I
  map_mode : ∀ x y m, I.mapH (X.product m x y) = A.stable.prod m (I.mapH x) (I.mapH y)
  map_vacuum : I.mapH X.vacuum = Gauge.Insertion.vacuumClass («A» := A)
  map_translation : ∀ x, I.mapH (X.product (-2) x X.vacuum) =
    A.stable.prod (-2) (I.mapH x) (Gauge.Insertion.vacuumClass («A» := A))

theorem comparison : ComputesWithProducts X (universalMap D X (pairs D) h.ne) :=
  comparison_auxiliary D X h (universalAction D _ (shifted D h.ne)) (pairs D)
    (levels D k) (universalAux D _ (shifted D h.ne))

theorem comparison_simple : ComputesWithProducts X (simpleMap D X (pairs D) h.ne) :=
  comparison_auxiliary D X h (simpleAction D _ (shifted D h.ne)) (pairs D)
    (levels D k) (simpleAux D _ (shifted D h.ne))
```

[Check the declarations and the module audit](../scripts/audit/SimpleBRSTAxiomAudit.lean).
