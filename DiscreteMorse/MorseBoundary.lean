/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.GradientField

/-!
# Gradient-path weights and Morse incidence numbers

For a discrete vector field `V`, Forman's Morse boundary is
`∂^V σ = ∑_{α critical} n^V(σ, α) α`, where `n^V(σ, α)` is the signed count of `V`-paths from the
facets of `σ` to `α`:
```
n^V(σ, α) = ∑_{β ⋖ σ} [σ : β] · ∑_{γ : β ⇝ α} w(γ),
w(β₀ ↦ τ₀ ↘ β₁ ↦ ⋯ ↘ β_r) = ∏ᵢ (-[τᵢ : βᵢ] · [τᵢ : βᵢ₊₁]).
```

We define the inner sum by the *flow recursion*
```
pathWeight V (n+1) β α = δ_{βα} + ∑_{(β, τ) ∈ V} ∑_{β' ⋖ τ, β' ≠ β} (-[τ : β][τ : β']) ·
                                   pathWeight V n β' α,
```
so `pathWeight V n β α` is the weighted count of `V`-paths from `β` to `α` with at most `n` steps.
For an acyclic `V` a `V`-path uses each pair at most once, so the count stabilises for
`n ≥ #V`; accordingly `morseCoeff V σ α` uses `n = #V`. The results proved in this project hold
for *every* truncation level `n`, so they do not depend on this choice.

## Main definitions

* `DiscreteMorse.pathWeight V n β α`
* `DiscreteMorse.morseCoeffN V n σ α`, `DiscreteMorse.morseCoeff V σ α = n^V(σ, α)`

## Main results

* `DiscreteMorse.reflTransGen_of_pathWeight_ne_zero` : a nonzero path weight from `β` to `α`
  forces the existence of a `V`-path from `β` to `α`.
* `DiscreteMorse.pathWeight_self_of_forall_fst_ne` : if `α` is not the lower cell of any pair,
  then the weight from `α` to itself is `1` (only the trivial path).
-/

@[expose] public section

namespace DiscreteMorse

variable {ι : Type*} [LinearOrder ι]

/-- Weighted count of `V`-paths from `β` to `α` with at most `n` steps. A step `β ↦ τ ↘ β'` with
`β' = τ \ {v}` has weight `-[τ : β] · [τ : β'] = -[τ : β] · orientationSign τ v`. -/
def pathWeight (V : Finset (SimplexPair ι)) : ℕ → Finset ι → Finset ι → ℤ
  | 0, β, α => if β = α then 1 else 0
  | n + 1, β, α =>
      (if β = α then 1 else 0) +
        ∑ p ∈ V.filter (fun p => p.1 = β), ∑ v ∈ p.2,
          if p.2.erase v = β then 0
          else -(incidence p.2 β * orientationSign p.2 v) * pathWeight V n (p.2.erase v) α

/-- Morse incidence number truncated at paths with at most `n` steps:
`∑_{v ∈ σ} [σ : σ \ {v}] · pathWeight V n (σ \ {v}) α`. -/
def morseCoeffN (V : Finset (SimplexPair ι)) (n : ℕ) (σ α : Finset ι) : ℤ :=
  ∑ v ∈ σ, orientationSign σ v * pathWeight V n (σ.erase v) α

/-- The Morse incidence number `n^V(σ, α)`: the coefficient of the critical simplex `α` in the
Morse boundary `∂^V σ`. Paths of an acyclic `V` have at most `#V` steps. -/
def morseCoeff (V : Finset (SimplexPair ι)) (σ α : Finset ι) : ℤ :=
  morseCoeffN V V.card σ α

variable {V : Finset (SimplexPair ι)}

@[simp] theorem pathWeight_zero (β α : Finset ι) :
    pathWeight V 0 β α = if β = α then 1 else 0 := rfl

theorem pathWeight_succ (n : ℕ) (β α : Finset ι) :
    pathWeight V (n + 1) β α =
      (if β = α then 1 else 0) +
        ∑ p ∈ V.filter (fun p => p.1 = β), ∑ v ∈ p.2,
          if p.2.erase v = β then 0
          else -(incidence p.2 β * orientationSign p.2 v) * pathWeight V n (p.2.erase v) α :=
  rfl

/-- **Path extraction.** If the weighted count of `V`-paths from `β` to `α` is nonzero, then there
is a `V`-path from `β` to `α`. -/
theorem reflTransGen_of_pathWeight_ne_zero :
    ∀ {n : ℕ} {β α : Finset ι}, pathWeight V n β α ≠ 0 → Relation.ReflTransGen (Step V) β α
  | 0, β, α, h => by
      by_cases hβ : β = α
      · subst hβ
        exact Relation.ReflTransGen.refl
      · simp [hβ] at h
  | n + 1, β, α, h => by
      by_cases hβ : β = α
      · subst hβ
        exact Relation.ReflTransGen.refl
      · rw [pathWeight_succ, ite_eq_right hβ, zero_add] at h
        obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨v, hv, hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
        rw [Finset.mem_filter] at hp
        by_cases he : p.2.erase v = β
        · rw [ite_eq_left he] at hv'
          exact absurd rfl hv'
        · rw [ite_eq_right he] at hv'
          have hrest := right_ne_zero_of_mul hv'
          have hpair : (β, p.2) ∈ V := by
            rw [← hp.2]
            exact hp.1
          have hstep : Step V β (p.2.erase v) := ⟨p.2, hpair, v, hv, rfl, he⟩
          exact Relation.ReflTransGen.head hstep (reflTransGen_of_pathWeight_ne_zero hrest)

/-- If there is no `V`-path from `β` to `α`, the weighted path count vanishes at every level. -/
theorem pathWeight_eq_zero_of_not_reflTransGen {n : ℕ} {β α : Finset ι}
    (h : ¬ Relation.ReflTransGen (Step V) β α) : pathWeight V n β α = 0 := by
  by_contra hne
  exact h (reflTransGen_of_pathWeight_ne_zero hne)

/-- If `α` is not the lower cell of any pair of `V` (e.g. `α` is critical), then the only `V`-path
from `α` to `α` is the trivial one, so the weighted count is `1` at every level. -/
theorem pathWeight_self_of_forall_fst_ne {α : Finset ι} (hα : ∀ p ∈ V, p.1 ≠ α) :
    ∀ n, pathWeight V n α α = 1
  | 0 => by simp
  | n + 1 => by
      have hempty : V.filter (fun p => p.1 = α) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p hp => hα p hp
      rw [pathWeight_succ, ite_eq_left rfl, hempty, Finset.sum_empty, add_zero]

end DiscreteMorse
