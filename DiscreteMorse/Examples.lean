/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.BirthDeath
public import DiscreteMorse.MorseComplex
public import DiscreteMorse.Monodromy
public import DiscreteMorse.MorseEnsemble
public import DiscreteMorse.Homology

/-!
# Examples

All facts about concrete complexes below are checked by `decide` (kernel evaluation), without
`native_decide`.

1. **The edge `[0, 1]`.** Adding the pair `({0}, {0,1})` to the empty field is an elementary death
   with pivot `-1`; adding `({1}, {0,1})` has pivot `+1`. So the pivot is a unit but its sign
   depends on the pair: the invariant statement is `|k| = 1`.

   For the elementary death `∅ ⋖ {({0}, [0,1])}` (so `σ̃ = [0,1]`, `α̃ = {0}`, `k = -1`,
   `r = {1}`), the corrected death map sends `α̃ = {0}` to `-k⁻¹ r = {1}`: `g(v₀) = v₁`. Hence
   `h ∘ g ≠ id` strictly, although `h ∘ g ≃ id` (the minimal strict-monodromy example):
   the backtracking loop `edgeLoop` has path map `≠ id` but `≃ id`.

2. **The boundary of a triangle (the 3-cycle).** For `V = {({1},{1,2}), ({2},{0,2})}` the Morse
   incidence `n^V({0,1}, {0})` is `0`, because the gradient path
   `{1} ↦ {1,2} ↘ {2} ↦ {0,2} ↘ {0}` cancels the direct incidence. Consequently, by the unit pivot
   theorem, `V ∪ {({0}, {0,1})}` is *not* acyclic: the hypothesis that `V'` is a gradient field
   cannot be dropped, and the theorem detects the closed path
   `{0} ↦ {0,1} ↘ {1} ↦ {1,2} ↘ {2} ↦ {0,2} ↘ {0}`.

3. **Homology of the edge.** The field `{({0}, [0,1])}` has a single critical simplex, the vertex
   `{1}`, so `H_n([0,1]; ℤ) = 0` for all `n ≠ 0` (`edge_homology_eq_zero`).

4. **The Morse ensemble of the edge.** Attaching `[0,1]` to two points, the recurrence gives
   `ME = z₀² z₁ + 2 z₀`: the empty field, and the two pairings of the edge with a vertex
   (`morseEnsemble_edgeAttach`).
-/

@[expose] public section

namespace DiscreteMorse.Examples

open DiscreteMorse Cancellation Cancellation.BasedComplex

/-! ### The edge -/

/-- The 1-simplex `[0, 1]` with its two vertices. -/
def edge : AbstractSimplicialComplex ℕ :=
  .ofDecidable {{0}, {1}, {0, 1}} (by decide) (by decide)

/-- `∂[0,1] = [1] - [0]`. -/
example : incidence ({0, 1} : Finset ℕ) {0} = -1 := by decide
example : incidence ({0, 1} : Finset ℕ) {1} = 1 := by decide

/-- `∅ ⋖ {({0}, {0,1})}` is an elementary birth–death transition on the edge. -/
theorem edge_transition₀ :
    IsElementaryBirthDeath edge ∅ {({0}, {0, 1})} {0} {0, 1} where
  gradient_lower := isGradientField_empty
  gradient_upper :=
    ⟨by decide, isAcyclic_of_potential (fun s => if s = {0} then 1 else 0) (by decide)⟩
  not_mem := by decide
  eq_insert := rfl

/-- `∅ ⋖ {({1}, {0,1})}` is an elementary birth–death transition on the edge. -/
theorem edge_transition₁ :
    IsElementaryBirthDeath edge ∅ {({1}, {0, 1})} {1} {0, 1} where
  gradient_lower := isGradientField_empty
  gradient_upper :=
    ⟨by decide, isAcyclic_of_potential (fun s => if s = {1} then 1 else 0) (by decide)⟩
  not_mem := by decide
  eq_insert := rfl

/-- The pivot of `({0}, [0,1])` is `-1`. -/
theorem edge_pivot₀ : morseCoeff (∅ : Finset (SimplexPair ℕ)) {0, 1} {0} = -1 := by
  rw [edge_transition₀.morseCoeff_eq_incidence]
  decide

/-- The pivot of `({1}, [0,1])` is `+1`. -/
theorem edge_pivot₁ : morseCoeff (∅ : Finset (SimplexPair ℕ)) {0, 1} {1} = 1 := by
  rw [edge_transition₁.morseCoeff_eq_incidence]
  decide

/-- The corrected death map of `∅ ⋖ {({0}, [0,1])}` sends `v₀` to `v₁`: `g(v₀) = v₁`. -/
theorem edge_death_v₀ : edge_transition₀.pivot.death {0} {1} = 1 := by
  rw [edge_transition₀.death_α_apply]
  decide

/-! ### Strict monodromy on the edge -/

/-- The backtracking loop `∅ → {({0}, [0,1])} → ∅`: an elementary death followed by the reverse
elementary birth. -/
def edgeLoop : Walk edge ∅ ∅ := .birth (.death (.nil ∅) edge_transition₀) edge_transition₀

theorem crit_edge_upper : crit edge {({0}, {0, 1})} = {{1}} := by decide

/-- The path map of the loop sends `v₀` to `v₁`: its `(v₀, v₁)` entry is `1`. -/
theorem edgeLoop_map : edgeLoop.map {0} {1} = 1 := by
  rw [edgeLoop, Walk.map_birth, Walk.map_death, Walk.map_nil, crit_edge_upper,
    BasedComplex.comp, Finset.sum_singleton,
    comp_idMat_left (by decide : ({0} : Finset ℕ) ∈ crit edge ∅), edge_death_v₀,
    edge_transition₀.birth_apply]
  decide

/-- **Strict monodromy is nontrivial**: the loop's path map is not the identity... -/
theorem edgeLoop_map_ne_idMat : edgeLoop.map ≠ idMat := by
  intro h
  have h01 := congrFun (congrFun h {0}) {1}
  rw [edgeLoop_map] at h01
  exact absurd h01 (by decide)

/-- **... but it is chain homotopic to the identity over `ℤ`.** -/
theorem edgeLoop_homotopic :
    Homotopic (morseComplex edge ∅) (morseComplex edge ∅) edgeLoop.map idMat :=
  edgeLoop.monodromy_homotopic isGradientField_empty

/-! ### The boundary of a triangle -/

/-- The boundary of the triangle `[0,1,2]`: a 3-cycle. -/
def triangleBoundary : AbstractSimplicialComplex ℕ :=
  .ofDecidable {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}} (by decide) (by decide)

/-- The gradient field `{({1},{1,2}), ({2},{0,2})}`. -/
def V₃ : Finset (SimplexPair ℕ) := {({1}, {1, 2}), ({2}, {0, 2})}

theorem V₃_isGradientField : IsGradientField triangleBoundary V₃ :=
  ⟨by decide,
    isAcyclic_of_potential (fun s => if s = {1} then 2 else if s = {2} then 1 else 0) (by decide)⟩

/-- The critical simplices of `V₃` include `{0}` and `{0,1}`. -/
example : IsCritical triangleBoundary V₃ {0} ∧ IsCritical triangleBoundary V₃ {0, 1} := by
  decide

/-- The gradient path through `{1,2}` and `{0,2}` cancels the direct incidence:
`n^V({0,1},{0}) = 0`.
-/
theorem V₃_morseCoeff : morseCoeff V₃ {0, 1} {0} = 0 := by decide

/-- `V₃ ∪ {({0},{0,1})}` is still a discrete vector field (a matching of codimension-one
pairs)... -/
theorem V₃_insert_isVectorField :
    IsVectorField triangleBoundary (insert ({0}, {0, 1}) V₃) := by
  decide

/-- ... but it is not acyclic. This is derived from the unit pivot theorem: acyclicity would force
`n^V({0,1},{0}) = ±1`, whereas it equals `0`. -/
theorem V₃_insert_not_acyclic : ¬ IsAcyclic (insert ({0}, {0, 1}) V₃) := by
  intro hacyc
  have h : IsElementaryBirthDeath triangleBoundary V₃ (insert ({0}, {0, 1}) V₃) {0} {0, 1} :=
    ⟨V₃_isGradientField, ⟨V₃_insert_isVectorField, hacyc⟩, by decide, rfl⟩
  exact h.pivot_ne_zero V₃_morseCoeff

/-! ### Homology of the edge -/

/-- `H_n([0,1]; ℤ) = 0` for `n ≠ 0`, because `{({0}, [0,1])}` has only the critical vertex `{1}`. -/
theorem edge_homology_eq_zero {n : ℤ} (hn : n ≠ 0) :
    CategoryTheory.Limits.IsZero ((simplicialChainComplex edge).homology n) :=
  isZero_homology_of_no_critical edge_transition₀.gradient_upper fun s hs => by
    rw [crit_edge_upper, Finset.mem_singleton] at hs
    rw [hs, show sdim ({1} : Finset ℕ) = 0 by decide]
    exact Ne.symm hn

/-! ### The Morse ensemble of the edge -/

open MvPolynomial

/-- Two points. -/
def twoPoints : AbstractSimplicialComplex ℕ :=
  .ofDecidable {{0}, {1}} (by decide) (by decide)

theorem twoPoints_faces : ∀ t ⊂ ({0, 1} : Finset ℕ), t.Nonempty → t ∈ twoPoints.faces := by
  have key : ∀ t ∈ ({0, 1} : Finset ℕ).ssubsets, t.Nonempty → t ∈ twoPoints.faces := by decide
  exact fun t ht => key t (Finset.mem_ssubsets.mpr ht)

/-- The edge, obtained by attaching `[0,1]` to two points. -/
def edgeAttach : AbstractSimplicialComplex ℕ :=
  twoPoints.attach {0, 1} (Finset.insert_nonempty _ _) twoPoints_faces

theorem gradientFields_twoPoints : gradientFields twoPoints = {∅} := by
  ext V
  rw [mem_gradientFields, Finset.mem_singleton]
  refine ⟨fun hV => Finset.subset_empty.mp ?_, fun h => h ▸ isGradientField_empty⟩
  have h : candidatePairs twoPoints = ∅ := by decide
  exact h ▸ subset_candidatePairs hV.1

theorem crit_twoPoints : crit twoPoints ∅ = {{0}, {1}} := by
  rw [crit_empty]
  rfl

theorem morseEnsemble_twoPoints : morseEnsemble twoPoints = X 0 ^ 2 := by
  rw [morseEnsemble, gradientFields_twoPoints, Finset.sum_singleton, fieldWeight, crit_twoPoints,
    Finset.prod_pair (by decide), sq]
  rfl

theorem successfulDeaths_twoPoints₀ : successfulDeaths twoPoints {0, 1} {0} = X 0 := by
  have hc : ({0} : Finset ℕ) ∈ crit twoPoints ∅ ∧
      IsAcyclic (insert (({0} : Finset ℕ), ({0, 1} : Finset ℕ)) ∅) :=
    ⟨by rw [crit_twoPoints]; decide,
      by rw [Finset.insert_empty]; exact edge_transition₀.gradient_upper.2⟩
  rw [successfulDeaths, gradientFields_twoPoints, Finset.filter_singleton, ite_eq_left hc,
    Finset.sum_singleton, crit_twoPoints,
    show ({{0}, {1}} : Finset (Finset ℕ)).erase {0} = {{1}} by decide, Finset.prod_singleton]
  rfl

theorem successfulDeaths_twoPoints₁ : successfulDeaths twoPoints {0, 1} {1} = X 0 := by
  have hc : ({1} : Finset ℕ) ∈ crit twoPoints ∅ ∧
      IsAcyclic (insert (({1} : Finset ℕ), ({0, 1} : Finset ℕ)) ∅) :=
    ⟨by rw [crit_twoPoints]; decide,
      by rw [Finset.insert_empty]; exact edge_transition₁.gradient_upper.2⟩
  rw [successfulDeaths, gradientFields_twoPoints, Finset.filter_singleton, ite_eq_left hc,
    Finset.sum_singleton, crit_twoPoints,
    show ({{0}, {1}} : Finset (Finset ℕ)).erase {1} = {{0}} by decide, Finset.prod_singleton]
  rfl

/-- **`ME_{[0,1]} = z₀² z₁ + 2 z₀`**, computed with the attachment recurrence. -/
theorem morseEnsemble_edgeAttach : morseEnsemble edgeAttach = X 1 * X 0 ^ 2 + 2 * X 0 := by
  rw [edgeAttach, attach_fieldwise (by decide), morseEnsemble_twoPoints,
    Finset.sum_pair (by decide), show ({0, 1} : Finset ℕ).erase 0 = {1} by decide,
    show ({0, 1} : Finset ℕ).erase 1 = {0} by decide, successfulDeaths_twoPoints₀,
    successfulDeaths_twoPoints₁, show dim ({0, 1} : Finset ℕ) = 1 by decide]
  ring

end DiscreteMorse.Examples
