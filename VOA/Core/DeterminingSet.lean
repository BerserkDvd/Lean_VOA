/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.Data.Set.Function

/-!
# Determining sets of functions
-/

namespace VOA

variable {X : Type*}

/-- Restriction to the sample set is injective on this class of functions. -/
def Determines {K : Type*} (A : Set (X → K)) (s : Set X) : Prop :=
  ∀ f ∈ A, ∀ g ∈ A, Set.EqOn f g s → f = g

theorem determines_univ {K : Type*} (A : Set (X → K)) : Determines A Set.univ :=
  fun _ _ _ _ he => funext fun x => he (Set.mem_univ x)

theorem Determines.mono {K : Type*} {A B : Set (X → K)} {s t : Set X}
    (h : Determines A s) (hB : B ⊆ A) (ht : s ⊆ t) : Determines B t :=
  fun f hf g hg he => h f (hB hf) g (hB hg) (he.mono ht)

end VOA
