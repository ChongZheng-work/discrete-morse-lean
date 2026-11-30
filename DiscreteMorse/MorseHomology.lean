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
* `DiscreteMorse.IsElementaryBirthDeath.proj_coherence` (**coherence**): the canonical projection
  `π_V(c) = ∑_α P_V(c, α) α` satisfies `g ∘ π_V = π_{V ∪ p}` strictly for every elementary death.
* `DiscreteMorse.proj_isHomotopyEquivMap` : `π_V` itself is a chain homotopy equivalence.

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

/-- **An elementary death map is a chain homotopy equivalence over `ℤ`**, with homotopy inverse
the birth map: `g ∘ h = id` and `h ∘ g ≃ id`. -/
theorem IsElementaryBirthDeath.isHomotopyEquivMap_death {V W : Finset (SimplexPair ι)}
    {α σ : Finset ι} (h : IsElementaryBirthDeath K V W α σ) :
    IsHomotopyEquivMap (morseComplex K V) (morseComplex K W) h.pivot.death := by
  obtain ⟨h1, h2, h3, h4⟩ := h.birth_death_equivalence
  refine ⟨h1, h.pivot.birth, h2, ⟨h.pivot.homotopy, h4⟩, ⟨fun _ _ => 0, fun x hx z _ => ?_⟩⟩
  have e : BasedComplex.comp (crit K V) h.pivot.birth h.pivot.death x z = idMat x z := h3 x hx z
  simp only [morseComplex, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  rw [e, sub_self]

/-- **An elementary birth–death transition is a chain homotopy equivalence over `ℤ`.** -/
theorem IsElementaryBirthDeath.homotopyEquiv {V W : Finset (SimplexPair ι)} {α σ : Finset ι}
    (h : IsElementaryBirthDeath K V W α σ) :
    HomotopyEquiv (morseComplex K V) (morseComplex K W) :=
  h.isHomotopyEquivMap_death.homotopyEquiv

/-! ### The canonical projection and coherence -/

/-- The canonical projection `π_V : C_*(K) → C^V_*`, `π_V(c) = ∑_α P_V(c, α) α`, where `P_V` are the
stable gradient-path weights. It is the identity on critical simplices, kills the upper cells of
pairs, and sends the lower cell `β` of a pair `(β, τ)` to `-[τ : β] π_V(∂τ - [τ : β] β)`. -/
def proj (V : Finset (SimplexPair ι)) (c α : Finset ι) : ℤ := pathWeight V V.card c α

theorem IsElementaryBirthDeath.pivot_σ {V W : Finset (SimplexPair ι)} {α σ : Finset ι}
    (h : IsElementaryBirthDeath K V W α σ) : h.pivot.σ = σ := rfl

theorem IsElementaryBirthDeath.pivot_α {V W : Finset (SimplexPair ι)} {α σ : Finset ι}
    (h : IsElementaryBirthDeath K V W α σ) : h.pivot.α = α := rfl

/-- **Coherence.** For an elementary death `V ⋖ W = V ∪ {(α̃, σ̃)}`, the canonical projection of
`V` followed by the death map is the canonical projection of `W`: `g ∘ π_V = π_W`, strictly. -/
theorem IsElementaryBirthDeath.proj_coherence {V W : Finset (SimplexPair ι)} {α σ : Finset ι}
    (h : IsElementaryBirthDeath K V W α σ) (c : Finset ι) {z : Finset ι} (hz : z ∈ crit K W) :
    BasedComplex.comp (crit K V) (proj V) h.pivot.death c z = proj W c z := by
  have hzS : z ∈ h.pivot.survivors := by rw [h.survivors_eq]; exact hz
  have hzα : z ≠ α := (h.pivot.mem_survivors.mp hzS).1
  unfold BasedComplex.comp
  rw [h.pivot.sum_split, h.pivot.death_σ, h.pivot.death_α, h.pivot_kinv,
    Finset.sum_congr rfl fun y hy => by rw [h.pivot.death_of_mem hy z],
    h.pivot.sum_delta_right hzS]
  unfold proj
  rw [h.pathWeight_upper z c, h.flowSum_upper_α_of_ne hzα, h.pivot_α, h.pivot_σ]
  ring

/-- **The canonical projection is a chain homotopy equivalence** `C_*(K) → C^V_*` over `ℤ`. By
coherence it is the composite of the death maps along any chain `∅ ⋖ ⋯ ⋖ V`. -/
theorem proj_isHomotopyEquivMap {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) :
    IsHomotopyEquivMap (simplicialChains K) (morseComplex K V) (proj V) := by
  induction V using Finset.induction_on with
  | empty =>
    rw [morseComplex_empty]
    refine (isHomotopyEquivMap_idMat _).congr fun x _ z _ => ?_
    simp [proj, idMat]
  | insert q s hq ih =>
    have hs : IsGradientField K s := hV.mono (Finset.subset_insert q s)
    have h : IsElementaryBirthDeath K s (insert q s) q.1 q.2 := ⟨hs, hV, hq, rfl⟩
    exact ((ih hs).comp h.isHomotopyEquivMap_death).congr fun x _ z hz =>
      (h.proj_coherence x hz).symm

/-- **Forman's theorem (integral, chain level).** For every gradient vector field `V` on `K`, the
simplicial chain complex and the Morse complex are chain homotopy equivalent over `ℤ`; the
canonical projection `π_V` is such an equivalence. -/
theorem morse_homotopyEquiv {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) :
    HomotopyEquiv (simplicialChains K) (morseComplex K V) :=
  (proj_isHomotopyEquivMap hV).homotopyEquiv

/-- The Morse complexes of any two gradient vector fields on `K` are chain homotopy equivalent
over `ℤ`. -/
theorem morse_homotopyEquiv_of_gradient {V W : Finset (SimplexPair ι)}
    (hV : IsGradientField K V) (hW : IsGradientField K W) :
    HomotopyEquiv (morseComplex K V) (morseComplex K W) :=
  (morse_homotopyEquiv hV).symm.trans (morse_homotopyEquiv hW)

end DiscreteMorse
