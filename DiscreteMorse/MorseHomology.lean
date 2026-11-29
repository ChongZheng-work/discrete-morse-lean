/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.MorseComplex
public import DiscreteMorse.Algebra.ChainHomotopy

/-!
# Forman's theorem: the Morse complex is chain homotopy equivalent to the simplicial complex

## Main results

* `DiscreteMorse.IsElementaryBirthDeath.homotopyEquiv` : across an elementary birth–death
  transition, the Morse complexes are chain homotopy equivalent over `ℤ`, via the corrected death
  and birth maps.
* `DiscreteMorse.morse_homotopyEquiv` (**Forman**): for every gradient vector field `V` on `K`,
  the simplicial chain complex `C_*(K)` and the Morse complex `C^V_*` are chain homotopy
  equivalent over `ℤ`.
* `DiscreteMorse.morse_homotopyEquiv_of_gradient` : the Morse complexes of any two gradient
  vector fields on `K` are chain homotopy equivalent over `ℤ`.

The proof composes the equivalences of the elementary deaths `∅ ⋖ ⋯ ⋖ V` that build `V` from the
empty field, whose Morse complex is `C_*(K)`. In particular `C^V_*` and `C_*(K)` have isomorphic
homology over `ℤ`; the homology groups themselves are not formalized here.
-/

@[expose] public section

namespace DiscreteMorse

open Cancellation Cancellation.BasedComplex

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- The simplicial chain complex `C_*(K)` over `ℤ`, with the simplices as basis. -/
def simplicialChains (K : AbstractSimplicialComplex ι) : BasedComplex ℤ (Finset ι) :=
  ⟨K.faces, incidence⟩

/-- The Morse complex `C^V_*` over `ℤ`, with the critical simplices as basis. -/
def morseComplex (K : AbstractSimplicialComplex ι) (V : Finset (SimplexPair ι)) :
    BasedComplex ℤ (Finset ι) :=
  ⟨crit K V, morseCoeff V⟩

/-- The Morse complex of the empty field is the simplicial chain complex. -/
theorem morseComplex_empty : morseComplex K ∅ = simplicialChains K := by
  unfold morseComplex simplicialChains
  rw [crit_empty]
  congr 1
  funext x y
  exact morseCoeff_empty x y

/-- **An elementary birth–death transition is a chain homotopy equivalence over `ℤ`**, realised by
the corrected death map `g` and birth map `h`: `g ∘ h = id` and `h ∘ g ≃ id`. -/
theorem IsElementaryBirthDeath.homotopyEquiv {V W : Finset (SimplexPair ι)} {α σ : Finset ι}
    (h : IsElementaryBirthDeath K V W α σ) :
    HomotopyEquiv (morseComplex K V) (morseComplex K W) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.birth_death_equivalence
  refine ⟨h.pivot.death, h.pivot.birth, h1, h2, ⟨h.pivot.homotopy, h4⟩,
    ⟨fun _ _ => 0, fun x hx z _ => ?_⟩⟩
  have e : BasedComplex.comp (crit K V) h.pivot.birth h.pivot.death x z = idMat x z := h3 x hx z
  simp only [morseComplex, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rw [e, sub_self]

/-- **Forman's theorem (integral, chain level).** For every gradient vector field `V` on `K`, the
simplicial chain complex and the Morse complex are chain homotopy equivalent over `ℤ`. -/
theorem morse_homotopyEquiv {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) :
    HomotopyEquiv (simplicialChains K) (morseComplex K V) := by
  induction V using Finset.induction_on with
  | empty =>
    rw [morseComplex_empty]
    exact HomotopyEquiv.refl _
  | insert q s hq ih =>
    have hs : IsGradientField K s := hV.mono (Finset.subset_insert q s)
    have h : IsElementaryBirthDeath K s (insert q s) q.1 q.2 := ⟨hs, hV, hq, rfl⟩
    exact (ih hs).trans h.homotopyEquiv

/-- The Morse complexes of any two gradient vector fields on `K` are chain homotopy equivalent
over `ℤ`. -/
theorem morse_homotopyEquiv_of_gradient {V W : Finset (SimplexPair ι)}
    (hV : IsGradientField K V) (hW : IsGradientField K W) :
    HomotopyEquiv (morseComplex K V) (morseComplex K W) :=
  (morse_homotopyEquiv hV).symm.trans (morse_homotopyEquiv hW)

end DiscreteMorse
