/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.SimplicialComplex
public import Mathlib.Logic.Relation

/-!
# Discrete gradient vector fields (acyclic matchings)

Following Forman, a *discrete vector field* on a simplicial complex `K` is a set `V` of pairs
`(α, σ)` with `α ⋖ σ` (codimension-one faces) such that every simplex lies in at most one pair.
A *`V`-path* is a sequence
`β₀, τ₀, β₁, τ₁, …, τ_{r-1}, β_r` with `(βᵢ, τᵢ) ∈ V`, `βᵢ₊₁ ⋖ τᵢ` and `βᵢ₊₁ ≠ βᵢ`.
It is *closed* if `β_r = β₀` and *nontrivial* if `r ≥ 1`. The field `V` is a *gradient vector
field* (equivalently, an acyclic matching on the Hasse diagram, Chari 2000) if it has no nontrivial
closed `V`-path.

We encode a `V`-path by the one-step relation `Step V β β'` ("`β ↦ τ ↘ β'`") on simplices of a
fixed dimension, so that nontrivial closed `V`-paths are exactly `Relation.TransGen (Step V) β β`.

## Main definitions

* `DiscreteMorse.IsMatching V`, `DiscreteMorse.IsVectorField K V`
* `DiscreteMorse.Step V β β'` : one step of a `V`-path.
* `DiscreteMorse.IsAcyclic V` : there is no nontrivial closed `V`-path.
* `DiscreteMorse.IsGradientField K V` : `V` is an acyclic discrete vector field on `K`.
* `DiscreteMorse.IsCritical K V s` : `s` is a simplex of `K` not contained in any pair of `V`.

## Main results

* `DiscreteMorse.IsGradientField.mono` : a subset of a gradient vector field is a gradient vector
  field. (So gradient vector fields form a simplicial complex, the Chari–Joswig complex `𝓜(K)`.)
* `DiscreteMorse.isAcyclic_of_potential` : a function on simplices that strictly decreases along
  every `V`-step certifies acyclicity (this is how a discrete Morse function certifies its
  gradient).
-/

@[expose] public section

namespace DiscreteMorse

/-! ### Vector fields and critical simplices -/

section VectorField

variable {ι : Type*}

/-- A pair `(α, σ)` of simplices; in a vector field `α` is a facet of `σ` (an arrow `α ↗ σ`). -/
abbrev SimplexPair (ι : Type*) := Finset ι × Finset ι

/-- Matching condition: no simplex lies in two different pairs. Since the condition is quantified
over all ordered pairs `(p, q)`, the missing case `p.2 = q.1` is the case `q.1 = p.2` with the roles
of `p` and `q` exchanged. -/
def IsMatching (V : Finset (SimplexPair ι)) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, (p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 = q.2) → p = q

/-- A discrete vector field on `K`: a matching consisting of codimension-one pairs of simplices of
`K`. -/
def IsVectorField (K : AbstractSimplicialComplex ι) (V : Finset (SimplexPair ι)) : Prop :=
  (∀ p ∈ V, p.1 ∈ K.faces ∧ p.2 ∈ K.faces ∧ IsFacet p.1 p.2) ∧ IsMatching V

/-- A simplex `s` of `K` is critical for `V` if it lies in no pair of `V`. -/
def IsCritical (K : AbstractSimplicialComplex ι) (V : Finset (SimplexPair ι)) (s : Finset ι) :
    Prop :=
  s ∈ K.faces ∧ ∀ p ∈ V, p.1 ≠ s ∧ p.2 ≠ s

variable {K : AbstractSimplicialComplex ι} {V W : Finset (SimplexPair ι)}

theorem IsMatching.mono (hVW : V ⊆ W) (hW : IsMatching W) : IsMatching V :=
  fun p hp q hq h => hW p (hVW hp) q (hVW hq) h

theorem IsVectorField.mono (hVW : V ⊆ W) (hW : IsVectorField K W) : IsVectorField K V :=
  ⟨fun p hp => hW.1 p (hVW hp), hW.2.mono hVW⟩

theorem IsVectorField.isFacet (hV : IsVectorField K V) {p : SimplexPair ι} (hp : p ∈ V) :
    IsFacet p.1 p.2 :=
  (hV.1 p hp).2.2

theorem IsVectorField.fst_mem (hV : IsVectorField K V) {p : SimplexPair ι} (hp : p ∈ V) :
    p.1 ∈ K.faces :=
  (hV.1 p hp).1

theorem IsVectorField.snd_mem (hV : IsVectorField K V) {p : SimplexPair ι} (hp : p ∈ V) :
    p.2 ∈ K.faces :=
  (hV.1 p hp).2.1

/-- In a matching, the pair containing a given lower cell is unique. -/
theorem IsMatching.eq_of_fst_eq (hV : IsMatching V) {p q : SimplexPair ι} (hp : p ∈ V)
    (hq : q ∈ V) (h : p.1 = q.1) : p = q :=
  hV p hp q hq (Or.inl h)

/-- In a matching, the pair containing a given upper cell is unique. -/
theorem IsMatching.eq_of_snd_eq (hV : IsMatching V) {p q : SimplexPair ι} (hp : p ∈ V)
    (hq : q ∈ V) (h : p.2 = q.2) : p = q :=
  hV p hp q hq (Or.inr (Or.inl h))

/-- In a matching, no simplex is both a lower cell and an upper cell. -/
theorem IsMatching.eq_of_fst_eq_snd (hV : IsMatching V) {p q : SimplexPair ι} (hp : p ∈ V)
    (hq : q ∈ V) (h : p.1 = q.2) : p = q :=
  hV p hp q hq (Or.inr (Or.inr h))

end VectorField

/-! ### Gradient paths and acyclicity -/

section Gradient

variable {ι : Type*} [DecidableEq ι]

instance (V : Finset (SimplexPair ι)) : Decidable (IsMatching V) :=
  inferInstanceAs
    (Decidable (∀ p ∈ V, ∀ q ∈ V, (p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 = q.2) → p = q))

instance (K : AbstractSimplicialComplex ι) (V : Finset (SimplexPair ι)) :
    Decidable (IsVectorField K V) :=
  inferInstanceAs
    (Decidable ((∀ p ∈ V, p.1 ∈ K.faces ∧ p.2 ∈ K.faces ∧ IsFacet p.1 p.2) ∧ IsMatching V))

instance (K : AbstractSimplicialComplex ι) (V : Finset (SimplexPair ι)) (s : Finset ι) :
    Decidable (IsCritical K V s) :=
  inferInstanceAs (Decidable (s ∈ K.faces ∧ ∀ p ∈ V, p.1 ≠ s ∧ p.2 ≠ s))

/-- One step `β ↦ τ ↘ β'` of a `V`-path: `(β, τ) ∈ V`, `β'` is the facet of `τ` obtained by deleting
a vertex `v`, and `β' ≠ β`. -/
def Step (V : Finset (SimplexPair ι)) (β β' : Finset ι) : Prop :=
  ∃ τ, (β, τ) ∈ V ∧ ∃ v ∈ τ, τ.erase v = β' ∧ β' ≠ β

/-- `V` is acyclic: there is no nontrivial closed `V`-path. -/
def IsAcyclic (V : Finset (SimplexPair ι)) : Prop :=
  ∀ β, ¬ Relation.TransGen (Step V) β β

/-- A discrete gradient vector field on `K`: an acyclic discrete vector field. -/
def IsGradientField (K : AbstractSimplicialComplex ι) (V : Finset (SimplexPair ι)) : Prop :=
  IsVectorField K V ∧ IsAcyclic V

variable {K : AbstractSimplicialComplex ι} {V W : Finset (SimplexPair ι)}

theorem Step.isFacet {β β' : Finset ι} (h : Step V β β') :
    ∃ τ, (β, τ) ∈ V ∧ IsFacet β' τ ∧ β' ≠ β := by
  obtain ⟨τ, hτ, v, hv, rfl, hne⟩ := h
  exact ⟨τ, hτ, isFacet_erase hv, hne⟩

theorem step_iff {β β' : Finset ι} : Step V β β' ↔ ∃ τ, (β, τ) ∈ V ∧ IsFacet β' τ ∧ β' ≠ β := by
  refine ⟨Step.isFacet, ?_⟩
  rintro ⟨τ, hτ, hf, hne⟩
  obtain ⟨v, hv, he⟩ := hf.exists_erase
  exact ⟨τ, hτ, v, hv, he, hne⟩

/-- A step starts at a simplex that is the lower cell of a pair. -/
theorem Step.exists_pair {β β' : Finset ι} (h : Step V β β') : ∃ p ∈ V, p.1 = β := by
  obtain ⟨τ, hτ, -⟩ := h
  exact ⟨(β, τ), hτ, rfl⟩

theorem Step.mono (hVW : V ⊆ W) {β β' : Finset ι} (h : Step V β β') : Step W β β' := by
  obtain ⟨τ, hτ, v, hv, he, hne⟩ := h
  exact ⟨τ, hVW hτ, v, hv, he, hne⟩

theorem IsAcyclic.mono (hVW : V ⊆ W) (hW : IsAcyclic W) : IsAcyclic V := fun β hβ =>
  hW β (Relation.TransGen.mono (fun _ _ hs => Step.mono hVW hs) _ _ hβ)

/-- **Gradient vector fields are closed under taking subsets.** In particular, the gradient vector
fields on `K` are the simplices of a simplicial complex (the Chari–Joswig complex `𝓜(K)`), whose
vertices are the single pairs `(α, σ)` with `α ⋖ σ`. -/
theorem IsGradientField.mono (hVW : V ⊆ W) (hW : IsGradientField K W) : IsGradientField K V :=
  ⟨hW.1.mono hVW, hW.2.mono hVW⟩

/-- If `f` strictly decreases along every `V`-step, then `f` strictly decreases along every
nontrivial `V`-path. -/
theorem lt_of_transGen_of_potential (f : Finset ι → ℕ)
    (hf : ∀ p ∈ V, ∀ v ∈ p.2, p.2.erase v ≠ p.1 → f (p.2.erase v) < f p.1)
    {β β' : Finset ι} (h : Relation.TransGen (Step V) β β') : f β' < f β := by
  induction h with
  | single hs =>
      obtain ⟨τ, hτ, v, hv, rfl, hne⟩ := hs
      exact hf _ hτ v hv hne
  | tail _ hs ih =>
      obtain ⟨τ, hτ, v, hv, rfl, hne⟩ := hs
      exact lt_trans (hf _ hτ v hv hne) ih

/-- **Acyclicity criterion.** A function on simplices which strictly decreases along every `V`-step
certifies that `V` has no nontrivial closed `V`-path. The hypothesis quantifies only over the
finite set `V`, so it is decidable for concrete examples. -/
theorem isAcyclic_of_potential (f : Finset ι → ℕ)
    (hf : ∀ p ∈ V, ∀ v ∈ p.2, p.2.erase v ≠ p.1 → f (p.2.erase v) < f p.1) : IsAcyclic V :=
  fun _ h => lt_irrefl _ (lt_of_transGen_of_potential f hf h)

theorem isAcyclic_empty : IsAcyclic (∅ : Finset (SimplexPair ι)) :=
  isAcyclic_of_potential (fun _ => 0) fun p hp => absurd hp (Finset.notMem_empty p)

theorem isGradientField_empty : IsGradientField K ∅ :=
  ⟨⟨fun p hp => absurd hp (Finset.notMem_empty p), fun p hp => absurd hp (Finset.notMem_empty p)⟩,
    isAcyclic_empty⟩

end Gradient

end DiscreteMorse
