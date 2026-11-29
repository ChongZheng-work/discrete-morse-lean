/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.MorseBoundary

/-!
# Birth–death transitions of discrete gradient vector fields

## Elementary birth–death transitions

Let `V` be a gradient vector field and `(α, σ)` a codimension-one pair disjoint from `V` such that
`W := V ∪ {(α, σ)}` is again a gradient vector field. Then `V ⋖ W` is a cover relation in the face
poset of the Chari–Joswig complex `𝓜(K)`, i.e. an edge of its Hasse diagram. We call it an
*elementary birth–death transition*:

* `V → W` is an *elementary death*: the critical simplices `α` and `σ` disappear;
* `W → V` is an *elementary birth*: the critical simplices `α` and `σ` are created.

## (General) birth–death transitions

Following [Zheng 2024, 2025], two gradient vector fields `V₁, V₂` form a *birth–death transition*
with respect to `σ, α` if their critical sets differ by exactly this pair:
`Crit(V₂) = Crit(V₁) ⊔ {σ, α}` with `dim σ = dim α + 1`. The *pivot* of the transition is the
Morse incidence number `k = n^{V₂}(σ, α)`. In general `k` can be any integer, which is why the
birth and death maps of [Zheng 2024, 2025] involve `1/k`.

## Main results

* `DiscreteMorse.IsElementaryBirthDeath.isBirthDeath` : an elementary transition is a
  birth–death transition (with `V₁ = W`, `V₂ = V`).
* `DiscreteMorse.isElementaryBirthDeath_erase` : removing any pair from a gradient vector field is
  an elementary birth.
* `DiscreteMorse.IsElementaryBirthDeath.not_reflTransGen` : no `V`-path joins another facet of `σ`
  to `α` (it would close up, through the new pair `(α, σ)`, to a nontrivial closed `W`-path).
* `DiscreteMorse.IsElementaryBirthDeath.morseCoeffN_eq_incidence` and
  `DiscreteMorse.IsElementaryBirthDeath.pivot_eq_one_or_neg_one` : **unit pivot**. For an elementary
  transition, `n^V(σ, α) = [σ : α] = ±1`.

## References

* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998).
* M. K. Chari, *On discrete Morse functions and combinatorial decompositions*, Discrete Math. 217
  (2000).
* M. K. Chari, M. Joswig, *Complexes of discrete Morse functions*, Discrete Math. 302 (2005).
* C. Zheng, *The connectedness homomorphism between discrete Morse complexes*, Topology Appl. 355
  (2024), 109022.
* C. Zheng, *Connecting discrete Morse functions via birth–death transitions*, Topology Appl. 375
  (2025), 109594.
-/

@[expose] public section

namespace DiscreteMorse

section Combinatorics

variable {ι : Type*} [DecidableEq ι]

/-- An *elementary birth–death transition* `V ⋖ W`: `V` and `W = V ∪ {(α, σ)}` are both gradient
vector fields on `K`, and `(α, σ) ∉ V`. The direction `V → W` is an elementary death and `W → V` an
elementary birth. -/
structure IsElementaryBirthDeath (K : AbstractSimplicialComplex ι)
    (V W : Finset (SimplexPair ι)) (α σ : Finset ι) : Prop where
  /-- The field with the extra critical pair `α, σ`. -/
  gradient_lower : IsGradientField K V
  /-- The field in which `α` and `σ` are matched to each other. -/
  gradient_upper : IsGradientField K W
  /-- The new pair is not already in `V`. -/
  not_mem : (α, σ) ∉ V
  /-- `W` is obtained from `V` by adding the single pair `(α, σ)`. -/
  eq_insert : W = insert (α, σ) V

/-- A (general) *birth–death transition*: two gradient vector fields `V₁, V₂` on `K` whose critical
sets satisfy `Crit(V₂) = Crit(V₁) ⊔ {σ, α}` with `dim σ = dim α + 1`. Here `V₁` has fewer critical
simplices; the birth map goes `C^{V₁}_* → C^{V₂}_*` and the death map `C^{V₂}_* → C^{V₁}_*`. -/
structure IsBirthDeath (K : AbstractSimplicialComplex ι) (V₁ V₂ : Finset (SimplexPair ι))
    (σ α : Finset ι) : Prop where
  gradient₁ : IsGradientField K V₁
  gradient₂ : IsGradientField K V₂
  card_eq : σ.card = α.card + 1
  critical₂_σ : IsCritical K V₂ σ
  critical₂_α : IsCritical K V₂ α
  not_critical₁_σ : ¬ IsCritical K V₁ σ
  not_critical₁_α : ¬ IsCritical K V₁ α
  critical_iff : ∀ τ, τ ≠ σ → τ ≠ α → (IsCritical K V₁ τ ↔ IsCritical K V₂ τ)

namespace IsElementaryBirthDeath

variable {K : AbstractSimplicialComplex ι} {V W : Finset (SimplexPair ι)} {α σ : Finset ι}

theorem mem_upper (h : IsElementaryBirthDeath K V W α σ) : (α, σ) ∈ W := by
  rw [h.eq_insert]
  exact Finset.mem_insert_self _ _

theorem subset (h : IsElementaryBirthDeath K V W α σ) : V ⊆ W := by
  rw [h.eq_insert]
  exact Finset.subset_insert _ _

theorem card_upper (h : IsElementaryBirthDeath K V W α σ) : W.card = V.card + 1 := by
  rw [h.eq_insert]
  exact Finset.card_insert_of_notMem h.not_mem

theorem isFacet (h : IsElementaryBirthDeath K V W α σ) : IsFacet α σ :=
  h.gradient_upper.1.isFacet h.mem_upper

theorem α_mem (h : IsElementaryBirthDeath K V W α σ) : α ∈ K.faces :=
  h.gradient_upper.1.fst_mem h.mem_upper

theorem σ_mem (h : IsElementaryBirthDeath K V W α σ) : σ ∈ K.faces :=
  h.gradient_upper.1.snd_mem h.mem_upper

theorem α_ne_σ (h : IsElementaryBirthDeath K V W α σ) : α ≠ σ := h.isFacet.ne

/-- In `V`, the simplex `α` is not the lower cell of any pair. -/
theorem forall_fst_ne_α (h : IsElementaryBirthDeath K V W α σ) : ∀ p ∈ V, p.1 ≠ α := by
  intro p hp hpα
  have := h.gradient_upper.1.2.eq_of_fst_eq (h.subset hp) h.mem_upper hpα
  exact h.not_mem (this ▸ hp)

/-- `α` is critical for `V`. -/
theorem isCritical_α (h : IsElementaryBirthDeath K V W α σ) : IsCritical K V α := by
  refine ⟨h.α_mem, fun p hp => ⟨h.forall_fst_ne_α p hp, fun hpα => ?_⟩⟩
  have := h.gradient_upper.1.2.eq_of_fst_eq_snd h.mem_upper (h.subset hp) hpα.symm
  exact h.not_mem (this ▸ hp)

/-- `σ` is critical for `V`. -/
theorem isCritical_σ (h : IsElementaryBirthDeath K V W α σ) : IsCritical K V σ := by
  refine ⟨h.σ_mem, fun p hp => ⟨fun hpσ => ?_, fun hpσ => ?_⟩⟩
  · have := h.gradient_upper.1.2.eq_of_fst_eq_snd (h.subset hp) h.mem_upper hpσ
    exact h.not_mem (this ▸ hp)
  · have := h.gradient_upper.1.2.eq_of_snd_eq (h.subset hp) h.mem_upper hpσ
    exact h.not_mem (this ▸ hp)

/-- `α` is not critical for `W`. -/
theorem not_isCritical_α (h : IsElementaryBirthDeath K V W α σ) : ¬ IsCritical K W α :=
  fun hc => (hc.2 _ h.mem_upper).1 rfl

/-- `σ` is not critical for `W`. -/
theorem not_isCritical_σ (h : IsElementaryBirthDeath K V W α σ) : ¬ IsCritical K W σ :=
  fun hc => (hc.2 _ h.mem_upper).2 rfl

/-- Away from `α` and `σ`, the critical simplices of `V` and of `W` coincide. -/
theorem isCritical_iff (h : IsElementaryBirthDeath K V W α σ) {τ : Finset ι} (hτσ : τ ≠ σ)
    (hτα : τ ≠ α) : IsCritical K W τ ↔ IsCritical K V τ := by
  unfold IsCritical
  rw [h.eq_insert]
  constructor
  · rintro ⟨hτ, hall⟩
    exact ⟨hτ, fun p hp => hall p (Finset.mem_insert_of_mem hp)⟩
  · rintro ⟨hτ, hall⟩
    refine ⟨hτ, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨Ne.symm hτα, Ne.symm hτσ⟩
    · exact hall p hp

/-- **An elementary transition is a birth–death transition**: `Crit(V) = Crit(W) ⊔ {σ, α}`. -/
theorem isBirthDeath (h : IsElementaryBirthDeath K V W α σ) : IsBirthDeath K W V σ α where
  gradient₁ := h.gradient_upper
  gradient₂ := h.gradient_lower
  card_eq := h.isFacet.card_eq
  critical₂_σ := h.isCritical_σ
  critical₂_α := h.isCritical_α
  not_critical₁_σ := h.not_isCritical_σ
  not_critical₁_α := h.not_isCritical_α
  critical_iff _ hτσ hτα := h.isCritical_iff hτσ hτα

/-- **Key lemma.** There is no `V`-path from a facet `β ≠ α` of `σ` to `α`: such a path, preceded
by the step `α ↦ σ ↘ β` through the new pair, would be a nontrivial closed `W`-path. -/
theorem not_reflTransGen (h : IsElementaryBirthDeath K V W α σ) {β : Finset ι}
    (hβ : IsFacet β σ) (hβα : β ≠ α) : ¬ Relation.ReflTransGen (Step V) β α := by
  intro hpath
  obtain ⟨v, hv, he⟩ := hβ.exists_erase
  have hstep : Step W α β := ⟨σ, h.mem_upper, v, hv, he, hβα⟩
  have hpathW : Relation.ReflTransGen (Step W) β α :=
    Relation.ReflTransGen.mono (fun _ _ hs => Step.mono h.subset hs) _ _ hpath
  exact h.gradient_upper.2 α (Relation.TransGen.head' hstep hpathW)

end IsElementaryBirthDeath

/-- **Elementary births always exist**: removing any pair `q` from a gradient vector field `W`
yields an elementary transition `W \ {q} ⋖ W`. -/
theorem isElementaryBirthDeath_erase {K : AbstractSimplicialComplex ι}
    {W : Finset (SimplexPair ι)} (hW : IsGradientField K W) {q : SimplexPair ι} (hq : q ∈ W) :
    IsElementaryBirthDeath K (W.erase q) W q.1 q.2 where
  gradient_lower := hW.mono (Finset.erase_subset q W)
  gradient_upper := hW
  not_mem := Finset.notMem_erase q W
  eq_insert := (Finset.insert_erase hq).symm

end Combinatorics

section UnitPivot

variable {ι : Type*} [LinearOrder ι]
variable {K : AbstractSimplicialComplex ι} {V W : Finset (SimplexPair ι)} {α σ : Finset ι}

namespace IsElementaryBirthDeath

/-- For every facet `β ≠ α` of `σ`, the weighted count of `V`-paths from `β` to `α` vanishes. -/
theorem pathWeight_eq_zero (h : IsElementaryBirthDeath K V W α σ) (n : ℕ) {β : Finset ι}
    (hβ : IsFacet β σ) (hβα : β ≠ α) : pathWeight V n β α = 0 :=
  pathWeight_eq_zero_of_not_reflTransGen (h.not_reflTransGen hβ hβα)

/-- **Unit pivot, exact form.** For an elementary birth–death transition `V ⋖ V ∪ {(α, σ)}`, the
only gradient path from `∂σ` to `α` is the direct incidence `α ⋖ σ`; hence
`n^V(σ, α) = [σ : α]`, at every truncation level. -/
theorem morseCoeffN_eq_incidence (h : IsElementaryBirthDeath K V W α σ) (n : ℕ) :
    morseCoeffN V n σ α = incidence σ α := by
  unfold morseCoeffN incidence
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases he : σ.erase v = α
  · rw [ite_eq_left he, he, pathWeight_self_of_forall_fst_ne h.forall_fst_ne_α n, mul_one]
  · rw [ite_eq_right he, h.pathWeight_eq_zero n (isFacet_erase hv) he, mul_zero]

theorem morseCoeff_eq_incidence (h : IsElementaryBirthDeath K V W α σ) :
    morseCoeff V σ α = incidence σ α :=
  h.morseCoeffN_eq_incidence V.card

/-- **Unit pivot.** For an elementary birth–death transition `V ⋖ V ∪ {(α, σ)}`,
`n^V(σ, α) = [σ : α] = ±1`. In particular the birth and death maps are defined over `ℤ`. -/
theorem pivot_eq_one_or_neg_one (h : IsElementaryBirthDeath K V W α σ) :
    morseCoeff V σ α = 1 ∨ morseCoeff V σ α = -1 := by
  rw [h.morseCoeff_eq_incidence]
  exact incidence_eq_one_or_neg_one h.isFacet

theorem pivot_ne_zero (h : IsElementaryBirthDeath K V W α σ) : morseCoeff V σ α ≠ 0 := by
  rcases h.pivot_eq_one_or_neg_one with h1 | h1 <;> rw [h1] <;> decide

end IsElementaryBirthDeath

/-- **Proposition (unit pivot), as stated in the paper.** If `V` and `V' = V ∪ {(α, σ)}` are both
gradient vector fields on `K` and `(α, σ) ∉ V`, then `n^V(σ, α) = [σ : α] = ±1`. -/
theorem unit_pivot (hV : IsGradientField K V) (hV' : IsGradientField K (insert (α, σ) V))
    (hnot : (α, σ) ∉ V) :
    morseCoeff V σ α = incidence σ α ∧ (incidence σ α = 1 ∨ incidence σ α = -1) := by
  have h : IsElementaryBirthDeath K V (insert (α, σ) V) α σ := ⟨hV, hV', hnot, rfl⟩
  exact ⟨h.morseCoeff_eq_incidence, incidence_eq_one_or_neg_one h.isFacet⟩

end UnitPivot

end DiscreteMorse
