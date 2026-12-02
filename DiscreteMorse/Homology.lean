/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.MorseHomology
public import DiscreteMorse.Algebra.ChainComplex

/-!
# Morse homology in mathlib

We realise the simplicial chain complex `C_*(K)` and the Morse complex `C^V_*` as `ℤ`-indexed chain
complexes of free abelian groups in mathlib's sense (`ChainComplex (ModuleCat ℤ) ℤ`), graded by
dimension, and transport Forman's theorem to them:

* `DiscreteMorse.morseHomotopyEquiv` : a `HomotopyEquiv` between the two chain complexes, whose
  forward map is the canonical projection `π_V`.
* `DiscreteMorse.morseHomologyIso` : `H_n(K; ℤ) ≅ H_n(C^V_*)` for every `n : ℤ`.
* `DiscreteMorse.isZero_homology_of_no_critical` : if `V` has no critical simplex of dimension
  `n`, then `H_n(K; ℤ) = 0`.

Here `H_n(K; ℤ)` is the homology of the simplicial chain complex, in mathlib's sense
(`HomologicalComplex.homology`). The input is the chain-level statement
`proj_isHomotopyEquivMap`, together with the passage to degree-zero inverses and degree-one
homotopies in `Algebra/Graded.lean`.
-/

@[expose] public section

namespace DiscreteMorse

open CategoryTheory Cancellation Cancellation.BasedComplex

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- The dimension of a simplex, as an integer (`sdim ∅ = -1`). -/
def sdim (s : Finset ι) : ℤ := (s.card : ℤ) - 1

/-- The simplicial chain complex is graded by dimension. -/
theorem simplicialChains_isGradedComplex (K : AbstractSimplicialComplex ι) :
    IsGradedComplex sdim (simplicialChains K) where
  graded x y h := by
    have := (incidence_ne_zero_iff.mp h).2
    unfold sdim
    omega
  differential x hx z _ := K.sum_incidence_mul_incidence hx z

/-- The Morse complex of a gradient field is graded by dimension. -/
theorem morseComplex_isGradedComplex {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) :
    IsGradedComplex sdim (morseComplex K V) where
  graded x y h := by
    have := card_eq_of_morseCoeffN_ne_zero hV.1 h
    unfold sdim
    omega
  differential := morse_isDifferential hV

/-- The canonical projection `π_V` preserves dimension. -/
theorem proj_degZero {V : Finset (SimplexPair ι)} (hV : IsVectorField K V) :
    DegZero sdim (proj V) := fun x y h => by
  unfold sdim
  rw [card_eq_of_pathWeight_ne_zero hV h]

/-- The simplicial chain complex `C_*(K; ℤ)` as a chain complex in mathlib, graded by dimension. -/
noncomputable def simplicialChainComplex (K : AbstractSimplicialComplex ι) :
    ChainComplex (ModuleCat ℤ) ℤ :=
  toChainComplex sdim (simplicialChains K) (simplicialChains_isGradedComplex K)

/-- The Morse complex `C^V_*` as a chain complex in mathlib, graded by dimension. -/
noncomputable def morseChainComplex (K : AbstractSimplicialComplex ι)
    {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) : ChainComplex (ModuleCat ℤ) ℤ :=
  toChainComplex sdim (morseComplex K V) (morseComplex_isGradedComplex hV)

/-- In degree `n`, the Morse chain group is free on the critical `n`-simplices. -/
theorem morseChainComplex_X {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) (n : ℤ) :
    (morseChainComplex K hV).X n = ModuleCat.of ℤ (cells sdim (crit K V) n → ℤ) :=
  rfl

/-- **Forman's theorem in mathlib.** For every gradient vector field `V` on `K`, the simplicial
chain complex and the Morse complex are homotopy equivalent as chain complexes of abelian groups.
-/
noncomputable def morseHomotopyEquiv {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) :
    HomotopyEquiv (simplicialChainComplex K) (morseChainComplex K hV) :=
  toHomotopyEquiv sdim (simplicialChains_isGradedComplex K) (morseComplex_isGradedComplex hV)
    (proj_isHomotopyEquivMap hV) (proj_degZero hV.1)

/-- The forward map of `morseHomotopyEquiv` is the canonical projection `π_V`. -/
theorem morseHomotopyEquiv_hom {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) :
    (morseHomotopyEquiv hV).hom =
      toChainMap sdim (simplicialChains_isGradedComplex K) (morseComplex_isGradedComplex hV)
        (proj V) (proj_isHomotopyEquivMap hV).1 :=
  rfl

/-- **Morse homology computes simplicial homology**: `H_n(K; ℤ) ≅ H_n(C^V_*)` for all `n`. -/
noncomputable def morseHomologyIso {V : Finset (SimplexPair ι)} (hV : IsGradientField K V)
    (n : ℤ) : (simplicialChainComplex K).homology n ≅ (morseChainComplex K hV).homology n :=
  (morseHomotopyEquiv hV).toHomologyIso n

/-- The Morse homology does not depend on the gradient vector field. -/
noncomputable def morseHomologyIsoOfGradient {V W : Finset (SimplexPair ι)}
    (hV : IsGradientField K V) (hW : IsGradientField K W) (n : ℤ) :
    (morseChainComplex K hV).homology n ≅ (morseChainComplex K hW).homology n :=
  (morseHomologyIso hV n).symm ≪≫ morseHomologyIso hW n

/-- **Vanishing.** If a gradient vector field `V` has no critical simplex of dimension `n`, then
`H_n(K; ℤ) = 0`. -/
theorem isZero_homology_of_no_critical {V : Finset (SimplexPair ι)} (hV : IsGradientField K V)
    {n : ℤ} (h : ∀ s ∈ crit K V, sdim s ≠ n) :
    Limits.IsZero ((simplicialChainComplex K).homology n) := by
  have hcells : cells sdim (crit K V) n = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun s hs => h s hs
  exact (isZero_homology_of_cells_eq_empty (morseComplex_isGradedComplex hV) hcells).of_iso
    (morseHomologyIso hV n)

end DiscreteMorse
