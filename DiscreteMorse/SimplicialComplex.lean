/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

/-!
# Finite abstract simplicial complexes and oriented incidence numbers

We work with finite abstract simplicial complexes whose simplices are `Finset`s of vertices.

## Main definitions

* `DiscreteMorse.AbstractSimplicialComplex ι` : a finite family of nonempty finite subsets of `ι`,
  closed under passing to nonempty subsets.
* `DiscreteMorse.IsFacet α σ` : `α` is a codimension-one face of `σ`, i.e. `α ⋖ σ` in the face
  poset. This is the only cover relation used by discrete Morse theory.
* `DiscreteMorse.orientationSign σ v` : the sign `(-1)^i`, where `i` is the position of the vertex
  `v` in `σ` with respect to a fixed linear order on the vertices.
* `DiscreteMorse.incidence σ α` : the oriented incidence number `[σ : α] ∈ ℤ` of the simplicial
  chain complex, so that `∂σ = ∑_α [σ : α] α`.

## Main results

* `DiscreteMorse.IsFacet.exists_erase` : every facet is obtained by deleting one vertex.
* `DiscreteMorse.incidence_erase` : `[σ : σ \ {v}] = (-1)^(position of v)`.
* `DiscreteMorse.incidence_eq_one_or_neg_one` : `[σ : α] = ±1` whenever `α` is a facet of `σ`.
* `DiscreteMorse.incidence_eq_zero_of_not_isFacet` : `[σ : α] = 0` otherwise.

## Conventions

With vertices `v₀ < v₁ < ⋯ < v_d` of `σ`, we use the standard boundary
`∂[v₀, …, v_d] = ∑ᵢ (-1)ⁱ [v₀, …, v̂ᵢ, …, v_d]`. For an edge `e = [v₀, v₁]` this gives
`∂e = v₁ - v₀`, so `[e : v₀] = -1` and `[e : v₁] = +1`.
-/

@[expose] public section

namespace DiscreteMorse

section Faces

variable {ι : Type*}

/-- A finite abstract simplicial complex on the vertex type `ι`: a finite family of nonempty finite
sets of vertices (the *simplices*) that is closed under passing to nonempty subsets. -/
structure AbstractSimplicialComplex (ι : Type*) where
  /-- The simplices of the complex. -/
  faces : Finset (Finset ι)
  /-- Simplices are nonempty (we do not include the empty simplex). -/
  nonempty_of_mem : ∀ {s}, s ∈ faces → s.Nonempty
  /-- Every nonempty subset of a simplex is a simplex. -/
  down_closed : ∀ {s t}, s ∈ faces → t ⊆ s → t.Nonempty → t ∈ faces

/-- Build a complex from a finite family of simplices, with the closure condition stated in a
decidable form (quantifying over the finite powerset), so that concrete complexes can be checked
by `decide`. -/
def AbstractSimplicialComplex.ofDecidable (F : Finset (Finset ι))
    (hne : ∀ s ∈ F, s.Nonempty) (hdown : ∀ s ∈ F, ∀ t ∈ s.powerset, t.Nonempty → t ∈ F) :
    AbstractSimplicialComplex ι where
  faces := F
  nonempty_of_mem hs := hne _ hs
  down_closed hs hts ht := hdown _ hs _ (Finset.mem_powerset.mpr hts) ht

/-- The dimension of a simplex: one less than its number of vertices. -/
def dim (s : Finset ι) : ℕ := s.card - 1

/-- `IsFacet α σ` means that `α` is a codimension-one face of `σ`: `α ⊆ σ` and `σ` has exactly one
more vertex. This is the cover relation `α ⋖ σ` of the face poset. -/
def IsFacet (α σ : Finset ι) : Prop := α ⊆ σ ∧ σ.card = α.card + 1

theorem IsFacet.card_eq {α σ : Finset ι} (h : IsFacet α σ) : σ.card = α.card + 1 := h.2

theorem IsFacet.subset {α σ : Finset ι} (h : IsFacet α σ) : α ⊆ σ := h.1

theorem IsFacet.ne {α σ : Finset ι} (h : IsFacet α σ) : α ≠ σ := by
  rintro rfl
  have := h.2
  omega

/-- A facet of a simplex of a complex is again a simplex of the complex, provided it is
nonempty. -/
theorem AbstractSimplicialComplex.mem_of_isFacet (K : AbstractSimplicialComplex ι)
    {α σ : Finset ι} (hσ : σ ∈ K.faces) (h : IsFacet α σ) (hα : α.Nonempty) : α ∈ K.faces :=
  K.down_closed hσ h.subset hα

/-- Facets have dimension one less. -/
theorem IsFacet.dim_eq {α σ : Finset ι} (h : IsFacet α σ) (hα : α.Nonempty) :
    dim σ = dim α + 1 := by
  unfold dim
  have := h.card_eq
  have := Finset.card_pos.mpr hα
  omega

end Faces

section Combinatorics

variable {ι : Type*} [DecidableEq ι]

instance (α σ : Finset ι) : Decidable (IsFacet α σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Deleting a vertex of `σ` produces a facet of `σ`. -/
theorem isFacet_erase {σ : Finset ι} {v : ι} (hv : v ∈ σ) : IsFacet (σ.erase v) σ := by
  refine ⟨Finset.erase_subset v σ, ?_⟩
  have hpos : 0 < σ.card := Finset.card_pos.mpr ⟨v, hv⟩
  rw [Finset.card_erase_of_mem hv]
  omega

/-- Every facet of `σ` is obtained by deleting exactly one vertex of `σ`. -/
theorem IsFacet.exists_erase {α σ : Finset ι} (h : IsFacet α σ) : ∃ v ∈ σ, σ.erase v = α := by
  obtain ⟨hsub, hcard⟩ := h
  have hsd : (σ \ α).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hsd
  have hvσα : v ∈ σ \ α := by
    rw [hv]
    exact Finset.mem_singleton_self v
  rw [Finset.mem_sdiff] at hvσα
  refine ⟨v, hvσα.1, ?_⟩
  ext x
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨hxv, hxσ⟩
    by_contra hxα
    have hx : x ∈ σ \ α := Finset.mem_sdiff.mpr ⟨hxσ, hxα⟩
    rw [hv, Finset.mem_singleton] at hx
    exact hxv hx
  · intro hxα
    refine ⟨?_, hsub hxα⟩
    rintro rfl
    exact hvσα.2 hxα

/-- `IsFacet α σ` holds iff `α` is obtained from `σ` by deleting one of its vertices. -/
theorem isFacet_iff_exists_erase {α σ : Finset ι} : IsFacet α σ ↔ ∃ v ∈ σ, σ.erase v = α :=
  ⟨IsFacet.exists_erase, fun ⟨_, hv, he⟩ => he ▸ isFacet_erase hv⟩

/-- Deleting two different vertices of `σ` produces two different facets. -/
theorem eq_of_erase_eq {σ : Finset ι} {u v : ι} (hu : u ∈ σ) (h : σ.erase u = σ.erase v) :
    u = v := by
  by_contra huv
  have hmem : u ∈ σ.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
  rw [← h] at hmem
  exact Finset.notMem_erase u σ hmem

end Combinatorics

section Orientation

variable {ι : Type*} [LinearOrder ι]

/-- The orientation sign of a vertex `v` in a simplex `σ`: `(-1)^i`, where `i` is the number of
vertices of `σ` strictly smaller than `v` (the position of `v` when `v ∈ σ`). -/
def orientationSign (σ : Finset ι) (v : ι) : ℤ :=
  (-1) ^ (σ.filter (· < v)).card

theorem orientationSign_eq_one_or_neg_one (σ : Finset ι) (v : ι) :
    orientationSign σ v = 1 ∨ orientationSign σ v = -1 :=
  neg_one_pow_eq_or ℤ _

/-- The oriented incidence number `[σ : α]` of the simplicial chain complex:
`[σ : σ \ {v}] = orientationSign σ v` for `v ∈ σ`, and `[σ : α] = 0` if `α` is not a facet of `σ`.
It is defined as a finite sum, which makes it computable and avoids choice. -/
def incidence (σ α : Finset ι) : ℤ :=
  ∑ v ∈ σ, if σ.erase v = α then orientationSign σ v else 0

theorem incidence_erase {σ : Finset ι} {v : ι} (hv : v ∈ σ) :
    incidence σ (σ.erase v) = orientationSign σ v := by
  unfold incidence
  rw [Finset.sum_eq_single v]
  · rw [ite_eq_left rfl]
  · intro u hu huv
    rw [ite_eq_right]
    intro h
    exact huv (eq_of_erase_eq hu h)
  · intro h
    exact absurd hv h

/-- **The simplicial incidence number of a facet is a unit.** -/
theorem incidence_eq_one_or_neg_one {α σ : Finset ι} (h : IsFacet α σ) :
    incidence σ α = 1 ∨ incidence σ α = -1 := by
  obtain ⟨v, hv, rfl⟩ := h.exists_erase
  rw [incidence_erase hv]
  exact orientationSign_eq_one_or_neg_one σ v

theorem incidence_ne_zero {α σ : Finset ι} (h : IsFacet α σ) : incidence σ α ≠ 0 := by
  rcases incidence_eq_one_or_neg_one h with h1 | h1 <;> rw [h1] <;> decide

theorem incidence_eq_zero_of_not_isFacet {α σ : Finset ι} (h : ¬ IsFacet α σ) :
    incidence σ α = 0 := by
  unfold incidence
  apply Finset.sum_eq_zero
  intro v hv
  rw [ite_eq_right]
  rintro rfl
  exact h (isFacet_erase hv)

/-- `[σ : α] ≠ 0` iff `α` is a facet of `σ`. -/
theorem incidence_ne_zero_iff {α σ : Finset ι} : incidence σ α ≠ 0 ↔ IsFacet α σ :=
  ⟨fun h => by_contra fun hf => h (incidence_eq_zero_of_not_isFacet hf), incidence_ne_zero⟩

end Orientation

end DiscreteMorse
