/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.BirthDeath

/-!
# Connectivity by elementary birth–death transitions

Two gradient vector fields are *elementarily adjacent* if they differ by an elementary birth–death
transition, in either direction; these are the edges of the Hasse diagram of the Chari–Joswig
complex `𝓜(K)` (including the empty field).

## Main results

* `DiscreteMorse.reflTransGen_empty` : every gradient vector field `V` is reached from the empty
  field by `#V` elementary deaths (adding its pairs one at a time).
* `DiscreteMorse.connected_by_elementary_transitions` : any two gradient vector fields on `K` are
  joined by a finite sequence of elementary birth–death transitions, passing through the empty
  field. Since every elementary transition is a birth–death transition
  (`DiscreteMorse.IsElementaryBirthDeath.isBirthDeath`), this is the gradient-field form of the
  connectivity theorem of [Zheng 2025, Thm. 4.6], with the empty matching as hub.
-/

@[expose] public section

namespace DiscreteMorse

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}

/-- `V` and `W` differ by one elementary birth–death transition (in either direction). -/
def ElementaryAdjacent (K : AbstractSimplicialComplex ι) (V W : Finset (SimplexPair ι)) : Prop :=
  ∃ α σ, IsElementaryBirthDeath K V W α σ ∨ IsElementaryBirthDeath K W V α σ

theorem ElementaryAdjacent.symm {V W : Finset (SimplexPair ι)} (h : ElementaryAdjacent K V W) :
    ElementaryAdjacent K W V := by
  obtain ⟨α, σ, h | h⟩ := h
  · exact ⟨α, σ, Or.inr h⟩
  · exact ⟨α, σ, Or.inl h⟩

theorem ElementaryAdjacent.reflTransGen_symm {V W : Finset (SimplexPair ι)}
    (h : Relation.ReflTransGen (ElementaryAdjacent K) V W) :
    Relation.ReflTransGen (ElementaryAdjacent K) W V := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Every gradient vector field is reached from the empty field by adding its pairs one at a time;
each intermediate field is a subset of `V`, hence again a gradient vector field. -/
theorem reflTransGen_empty {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) :
    Relation.ReflTransGen (ElementaryAdjacent K) ∅ V := by
  induction V using Finset.induction_on with
  | empty => exact Relation.ReflTransGen.refl
  | insert q s hq ih =>
      have hs : IsGradientField K s := hV.mono (Finset.subset_insert q s)
      exact (ih hs).tail ⟨q.1, q.2, Or.inl ⟨hs, hV, hq, rfl⟩⟩

/-- **Connectivity.** Any two gradient vector fields on `K` are joined by a finite sequence of
elementary birth–death transitions (through the empty field). -/
theorem connected_by_elementary_transitions {V W : Finset (SimplexPair ι)}
    (hV : IsGradientField K V) (hW : IsGradientField K W) :
    Relation.ReflTransGen (ElementaryAdjacent K) V W :=
  (ElementaryAdjacent.reflTransGen_symm (reflTransGen_empty hV)).trans (reflTransGen_empty hW)

end DiscreteMorse
