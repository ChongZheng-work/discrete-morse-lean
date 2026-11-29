/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.BirthDeath
public import DiscreteMorse.Flow

/-!
# The death formula

Let `V ⋖ W = V ∪ {(α̃, σ̃)}` be an elementary birth–death transition. Every `W`-path either avoids
the new pair, or passes through it exactly once (acyclicity of `W`). Accordingly, for every target
`y`, the stable `W`-path weights are
```
Q(β, y) = P(β, y) + P(β, α̃) · T(y),     T(y) = ∑_{α̃ ↦ σ̃ ↘ β'} (-[σ̃ : α̃][σ̃ : β']) P(β', y),
```
where `P` are the stable `V`-path weights. We prove this by checking that the right-hand side solves
the `W`-flow equation and invoking uniqueness. At `β = α̃` this uses that no `V`-path joins another
facet of `σ̃` to `α̃` (`IsElementaryBirthDeath.not_reflTransGen`).

Summing over the facets of `x` gives the **death formula** (Schur complement): for `y ≠ α̃`,
```
n^W(x, y) = n^V(x, y) - n^V(x, α̃) · [σ̃ : α̃] · n^V(σ̃, y).
```
Since `[σ̃ : α̃] = n^V(σ̃, α̃) = k = ±1` (unit pivot) and `k⁻¹ = k`, this says that the Morse
complex
of `W` is obtained from that of `V` by algebraic cancellation of `σ̃, α̃`.

## Main results

* `DiscreteMorse.IsElementaryBirthDeath.pathWeight_upper`
* `DiscreteMorse.IsElementaryBirthDeath.morseCoeff_upper`
* `DiscreteMorse.IsElementaryBirthDeath.death_formula`
-/

@[expose] public section

namespace DiscreteMorse

variable {ι : Type*} [LinearOrder ι]
variable {K : AbstractSimplicialComplex ι} {V W : Finset (SimplexPair ι)} {α σ : Finset ι}

namespace IsElementaryBirthDeath

/-- Away from `α̃`, the flows of `V` and `W` agree. -/
theorem flowSum_upper_of_ne (h : IsElementaryBirthDeath K V W α σ) (F : Finset ι → ℤ)
    {β : Finset ι} (hβ : β ≠ α) : flowSum W F β = flowSum V F β := by
  unfold flowSum
  rw [h.eq_insert, Finset.filter_insert, ite_eq_right (Ne.symm hβ)]

/-- At `α̃`, the flow of `W` goes through the new pair only. -/
theorem flowSum_upper_α (h : IsElementaryBirthDeath K V W α σ) (F : Finset ι → ℤ) :
    flowSum W F α = ∑ v ∈ σ,
      if σ.erase v = α then 0 else -(incidence σ α * orientationSign σ v) * F (σ.erase v) := by
  unfold flowSum
  have hempty : V.filter (fun p => p.1 = α) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p hp => h.forall_fst_ne_α p hp
  rw [h.eq_insert, Finset.filter_insert, ite_eq_left rfl, hempty,
    Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]

/-- Stable `V`-path weights out of `α̃` are trivial, since `α̃` is critical for `V`. -/
theorem pathWeight_α (h : IsElementaryBirthDeath K V W α σ) (n : ℕ) (y : Finset ι) :
    pathWeight V n α y = if α = y then 1 else 0 :=
  pathWeight_of_forall_fst_ne h.forall_fst_ne_α n y

/-- No closed `W`-path through the new pair: the `W`-flow out of `α̃`, evaluated on the stable
`V`-weights towards `α̃`, vanishes. -/
theorem flowSum_upper_α_toward_α (h : IsElementaryBirthDeath K V W α σ) (n : ℕ) :
    flowSum W (fun b => pathWeight V n b α) α = 0 := by
  rw [h.flowSum_upper_α]
  refine Finset.sum_eq_zero fun v hv => ?_
  by_cases he : σ.erase v = α
  · rw [ite_eq_left he]
  · rw [ite_eq_right he, h.pathWeight_eq_zero n (isFacet_erase hv) he, mul_zero]

/-- **Path decomposition.** The stable `W`-path weights in terms of the stable `V`-path weights:
`Q(β, y) = P(β, y) + T(y) · P(β, α̃)` with `T(y) = flowSum W (P · y) α̃`. -/
theorem pathWeight_upper (h : IsElementaryBirthDeath K V W α σ) (y β : Finset ι) :
    pathWeight W W.card β y =
      pathWeight V V.card β y +
        flowSum W (fun b => pathWeight V V.card b y) α * pathWeight V V.card β α := by
  set P : Finset ι → Finset ι → ℤ := fun b t => pathWeight V V.card b t with hP
  set T : ℤ := flowSum W (fun b => P b y) α with hT
  have hVac : IsAcyclic V := h.gradient_lower.2
  refine pathWeight_card_eq_of_fixpoint h.gradient_upper.2 y (fun b => P b y + T * P b α)
    (fun b => ?_) β
  rw [flowSum_add_mul]
  by_cases hb : b = α
  · subst hb
    rw [← hT, h.flowSum_upper_α_toward_α]
    simp only [hP, h.pathWeight_α, ↓reduceIte]
    ring
  · rw [h.flowSum_upper_of_ne _ hb, h.flowSum_upper_of_ne _ hb]
    have h1 := pathWeight_card_fixpoint hVac b y
    have h2 := pathWeight_card_fixpoint hVac b α
    rw [ite_eq_right hb] at h2
    simp only [hP]
    rw [h1, h2]
    ring

/-- The death formula in raw form: `n^W(x, y) = n^V(x, y) + n^V(x, α̃) · T(y)`. -/
theorem morseCoeff_upper (h : IsElementaryBirthDeath K V W α σ) (x y : Finset ι) :
    morseCoeff W x y =
      morseCoeff V x y + morseCoeff V x α * flowSum W (fun b => pathWeight V V.card b y) α := by
  unfold morseCoeff morseCoeffN
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h.pathWeight_upper]
  ring

/-- For a target `y ≠ α̃`: `T(y) = -[σ̃ : α̃] · n^V(σ̃, y)`. -/
theorem flowSum_upper_α_of_ne (h : IsElementaryBirthDeath K V W α σ) {y : Finset ι}
    (hy : y ≠ α) :
    flowSum W (fun b => pathWeight V V.card b y) α = -(incidence σ α * morseCoeff V σ y) := by
  rw [h.flowSum_upper_α]
  unfold morseCoeff morseCoeffN
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases he : σ.erase v = α
  · rw [ite_eq_left he, he, h.pathWeight_α, ite_eq_right (Ne.symm hy)]
    ring
  · rw [ite_eq_right he]
    ring

/-- **The death formula.** For an elementary birth–death transition `V ⋖ V ∪ {(α̃, σ̃)}` and any
target `y ≠ α̃`,
`n^{V ∪ {(α̃,σ̃)}}(x, y) = n^V(x, y) - n^V(x, α̃) · [σ̃ : α̃] · n^V(σ̃, y)`. -/
theorem death_formula (h : IsElementaryBirthDeath K V W α σ) (x : Finset ι) {y : Finset ι}
    (hy : y ≠ α) :
    morseCoeff W x y = morseCoeff V x y - morseCoeff V x α * incidence σ α * morseCoeff V σ y := by
  rw [h.morseCoeff_upper, h.flowSum_upper_α_of_ne hy]
  ring

end IsElementaryBirthDeath

end DiscreteMorse
