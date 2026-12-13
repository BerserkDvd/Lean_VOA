# Commutants and diagonal cosets

Copyright © 2026 Davide Gaiotto. Licensed under the [Apache License, Version 2.0](../LICENSE).

This guide pairs the main Lean declarations with their mathematical
antecedents. **Reference** identifies earlier results or methods.
**Proof in Lean** describes the argument implemented here. The
comparisons identify specific proof steps for further review. They
make no claim of priority.

## 1. Commutants and conformal restriction

**Reference.** Goddard, Kent and Olive,
[Virasoro algebras and coset space models](https://doi.org/10.1016/0370-2693(85)91145-1)
(1985), give the difference of stress tensors. Frenkel and Zhu,
*Vertex operator algebras associated to representations of affine and
Virasoro algebras*, Duke Math. J. 66 (1992), 123–168, give the VOA
commutant construction. See also Creutzig and Linshaw,
[Cosets of affine vertex algebras inside larger structures](https://arxiv.org/abs/1407.8512),
sections 1–2.

**Proof in Lean.** Start with a set of states `S`.
[ModeCommutant](../VOA/Core/ModeCommutant.lean) identifies vanishing of
nonnegative products with commutation of all modes.
`commutant_iterProdSpan` allows testing on generators alone.
[CosetVOA](../VOA/Core/CosetVOA.lean) separates this vertex subalgebra
from the choice of conformal vector. Given a Virasoro vector in the
bicommutant whose difference from the ambient stress tensor lies in the
commutant, `Denominator.coset` constructs the VOA and computes its
charge. The inclusion preserves the vertex products. Its source uses
the difference stress tensor.

For example, equality of singular products on the test set suffices
to obtain a coset of the expected charge.

~~~lean
import VOA.Core.CosetVOA

open VOA VOA.ModeCommutant

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {W : VertexOperatorAlgebra V} {S : Set V} {d : V} {c : ℂ}

example (hd : d ∈ iterProdSpan W S) (hv : IsVirasoroVector W d c)
    (h : ∀ a ∈ S, ∀ n : ℤ, 0 ≤ n →
      W.smul d n a = W.smul W.conformalVector n a) :
    ∃ C : VertexOperatorAlgebra (commutant W S),
      C.centralCharge = W.centralCharge - c ∧
      IsVOAHom C W (commutant W S).subtype := by
  have D := Denominator.of_generators hd hv h
  exact ⟨D.coset, D.centralCharge, D.isVOAHom_subtype⟩
~~~

For a concrete test, [HeisenbergCoset](../VOA/Examples/HeisenbergCoset.lean)
removes one boson and calculates the products of the surviving currents.
The [classification comparison](../VOA/Classification/COne/HeisenbergCoset.lean)
and [subalgebra comparison](../VOA/Modularity/SubalgebraRestriction.lean)
connect this construction to the existing definitions.
