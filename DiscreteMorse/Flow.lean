/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.MorseBoundary
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# The flow equation: stabilisation and uniqueness

`pathWeight V n β α` is defined by the recursion
`pathWeight V (n+1) β α = δ_{βα} + flowSum V (pathWeight V n · α) β`, where `flowSum V F β` sums
`F` over the one-step successors of `β`, with the gradient-path weights.

For an acyclic `V`, the number of pairs of `V` whose lower cell is reachable from `β`
(`DiscreteMorse.potential`) strictly decreases along every `V`-step and is at most `#V`. This
gives:

* `DiscreteMorse.pathWeight_stable` : the path weights stabilise once `n ≥ #V`;
* `DiscreteMorse.pathWeight_card_fixpoint` : the stable weights satisfy the flow equation
  `P β α = δ_{βα} + flowSum V (P · α) β`;
* `DiscreteMorse.pathWeight_card_eq_of_fixpoint` : and they are its **unique** solution.

We also record the grading: `n^V(x, y) ≠ 0` forces `dim x = dim y + 1`.
-/

@[expose] public section

namespace DiscreteMorse

variable {ι : Type*} [LinearOrder ι]

/-- The flow operator: `flowSum V F β = ∑_{β ↦ τ ↘ β'} (-[τ : β][τ : β']) F β'`. -/
def flowSum (V : Finset (SimplexPair ι)) (F : Finset ι → ℤ) (β : Finset ι) : ℤ :=
  ∑ p ∈ V.filter (fun p => p.1 = β), ∑ v ∈ p.2,
    if p.2.erase v = β then 0 else -(incidence p.2 β * orientationSign p.2 v) * F (p.2.erase v)

variable {V : Finset (SimplexPair ι)}

theorem pathWeight_succ_flowSum (n : ℕ) (β α : Finset ι) :
    pathWeight V (n + 1) β α =
      (if β = α then 1 else 0) + flowSum V (fun b => pathWeight V n b α) β :=
  rfl

/-- `flowSum V F β` only depends on the values of `F` at the one-step successors of `β`. -/
theorem flowSum_congr {F G : Finset ι → ℤ} {β : Finset ι}
    (h : ∀ β', Step V β β' → F β' = G β') : flowSum V F β = flowSum V G β := by
  unfold flowSum
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hpV, hpβ⟩ := Finset.mem_filter.mp hp
  by_cases he : p.2.erase v = β
  · rw [ite_eq_left he, ite_eq_left he]
  · rw [ite_eq_right he, ite_eq_right he, h _ ⟨p.2, by rw [← hpβ]; exact hpV, v, hv, rfl, he⟩]

theorem flowSum_zero (β : Finset ι) : flowSum V (fun _ => 0) β = 0 := by
  simp [flowSum]

/-- Without any step out of `β`, the flow out of `β` vanishes. -/
theorem flowSum_eq_zero_of_forall_not_step {F : Finset ι → ℤ} {β : Finset ι}
    (h : ∀ β', ¬ Step V β β') : flowSum V F β = 0 := by
  rw [flowSum_congr (G := fun _ => 0) fun β' hs => absurd hs (h β'), flowSum_zero]

/-- If `β` is not the lower cell of a pair, the flow out of `β` vanishes. -/
theorem flowSum_eq_zero_of_forall_fst_ne {F : Finset ι → ℤ} {β : Finset ι}
    (h : ∀ p ∈ V, p.1 ≠ β) : flowSum V F β = 0 :=
  flowSum_eq_zero_of_forall_not_step fun β' hs => by
    obtain ⟨p, hp, hpβ⟩ := hs.exists_pair
    exact h p hp hpβ

/-- `flowSum` is linear. -/
theorem flowSum_add_mul (F G : Finset ι → ℤ) (c : ℤ) (β : Finset ι) :
    flowSum V (fun b => F b + c * G b) β = flowSum V F β + c * flowSum V G β := by
  unfold flowSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- Path weights out of a simplex that is not the lower cell of a pair are trivial. -/
theorem pathWeight_of_forall_fst_ne {β : Finset ι} (h : ∀ p ∈ V, p.1 ≠ β) (n : ℕ)
    (α : Finset ι) : pathWeight V n β α = if β = α then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [pathWeight_succ_flowSum, flowSum_eq_zero_of_forall_fst_ne h, add_zero]

/-- For the empty field, path weights are Kronecker deltas. -/
theorem pathWeight_empty (n : ℕ) (β α : Finset ι) :
    pathWeight (∅ : Finset (SimplexPair ι)) n β α = if β = α then 1 else 0 :=
  pathWeight_of_forall_fst_ne (fun p hp => absurd hp (Finset.notMem_empty p)) n α

/-- For the empty field, Morse incidence numbers are simplicial incidence numbers. -/
theorem morseCoeff_empty (x y : Finset ι) :
    morseCoeff (∅ : Finset (SimplexPair ι)) x y = incidence x y := by
  unfold morseCoeff morseCoeffN incidence
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pathWeight_empty]
  split_ifs <;> ring

/-! ### Potentials -/

/-- If `f` strictly decreases along `V`-steps, then path weights from `β` agree at all truncation
levels `≥ f β`. -/
theorem pathWeight_eq_of_potential (f : Finset ι → ℕ) (hf : ∀ β β', Step V β β' → f β' < f β) :
    ∀ (n m : ℕ) (β α : Finset ι), f β ≤ n → f β ≤ m →
      pathWeight V n β α = pathWeight V m β α := by
  intro n
  induction n with
  | zero =>
    intro m β α hn _
    have h0 : ∀ β', ¬ Step V β β' := fun β' hs => by have := hf β β' hs; omega
    cases m with
    | zero => rfl
    | succ m => rw [pathWeight_succ_flowSum, flowSum_eq_zero_of_forall_not_step h0, add_zero]; rfl
  | succ n ih =>
    intro m β α hn hm
    cases m with
    | zero =>
      have h0 : ∀ β', ¬ Step V β β' := fun β' hs => by have := hf β β' hs; omega
      rw [pathWeight_succ_flowSum, flowSum_eq_zero_of_forall_not_step h0, add_zero]; rfl
    | succ m =>
      rw [pathWeight_succ_flowSum, pathWeight_succ_flowSum]
      congr 1
      refine flowSum_congr fun β' hs => ?_
      have := hf β β' hs
      exact ih m β' α (by omega) (by omega)

/-- If `f` strictly decreases along `V`-steps and `X` solves the flow equation for the target
`α`, then the path weights from `β` equal `X β` at every truncation level `≥ f β`. -/
theorem pathWeight_eq_of_fixpoint (f : Finset ι → ℕ) (hf : ∀ β β', Step V β β' → f β' < f β)
    (α : Finset ι) (X : Finset ι → ℤ)
    (hX : ∀ β, X β = (if β = α then 1 else 0) + flowSum V X β) :
    ∀ (n : ℕ) (β : Finset ι), f β ≤ n → pathWeight V n β α = X β := by
  intro n
  induction n with
  | zero =>
    intro β hβ
    have h0 : ∀ β', ¬ Step V β β' := fun β' hs => by have := hf β β' hs; omega
    rw [hX β, flowSum_eq_zero_of_forall_not_step h0, add_zero]; rfl
  | succ n ih =>
    intro β hβ
    rw [pathWeight_succ_flowSum, hX β]
    congr 1
    refine flowSum_congr fun β' hs => ?_
    have := hf β β' hs
    exact ih β' (by omega)

/-- The number of pairs of `V` whose lower cell can be reached from `β` by a `V`-path. -/
noncomputable def potential (V : Finset (SimplexPair ι)) (β : Finset ι) : ℕ := by
  classical
  exact (V.filter fun p => Relation.ReflTransGen (Step V) β p.1).card

theorem potential_le (β : Finset ι) : potential V β ≤ V.card := by
  classical
  unfold potential
  exact Finset.card_filter_le _ _

/-- **The potential strictly decreases along steps of an acyclic field.** -/
theorem potential_lt (hV : IsAcyclic V) {β β' : Finset ι} (h : Step V β β') :
    potential V β' < potential V β := by
  classical
  unfold potential
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨τ, hτ, -⟩ := id h
    refine ⟨(β, τ), Finset.mem_filter.mpr ⟨hτ, Relation.ReflTransGen.refl⟩, fun hmem => ?_⟩
    exact hV β (Relation.TransGen.head' h (Finset.mem_filter.mp hmem).2)
  · intro p hp
    obtain ⟨hpV, hreach⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpV, Relation.ReflTransGen.head h hreach⟩

/-- **Stabilisation.** For an acyclic field, path weights are constant for `n ≥ #V`. -/
theorem pathWeight_stable (hV : IsAcyclic V) {n : ℕ} (hn : V.card ≤ n) (β α : Finset ι) :
    pathWeight V n β α = pathWeight V V.card β α :=
  pathWeight_eq_of_potential (potential V) (fun _ _ => potential_lt hV) n V.card β α
    ((potential_le β).trans hn) (potential_le β)

/-- The stable path weights satisfy the flow equation. -/
theorem pathWeight_card_fixpoint (hV : IsAcyclic V) (β α : Finset ι) :
    pathWeight V V.card β α =
      (if β = α then 1 else 0) + flowSum V (fun b => pathWeight V V.card b α) β := by
  rw [← pathWeight_stable hV (Nat.le_succ V.card) β α, pathWeight_succ_flowSum]

/-- **Uniqueness.** The stable path weights are the unique solution of the flow equation. -/
theorem pathWeight_card_eq_of_fixpoint (hV : IsAcyclic V) (α : Finset ι) (X : Finset ι → ℤ)
    (hX : ∀ β, X β = (if β = α then 1 else 0) + flowSum V X β) (β : Finset ι) :
    pathWeight V V.card β α = X β :=
  pathWeight_eq_of_fixpoint (potential V) (fun _ _ => potential_lt hV) α X hX V.card β
    (potential_le β)

/-- Morse incidence numbers are stable as well. -/
theorem morseCoeffN_stable (hV : IsAcyclic V) {n : ℕ} (hn : V.card ≤ n) (x y : Finset ι) :
    morseCoeffN V n x y = morseCoeff V x y := by
  unfold morseCoeffN morseCoeff morseCoeffN
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pathWeight_stable hV hn]

/-! ### Grading -/

/-- Steps of a vector field preserve the number of vertices. -/
theorem Step.card_eq {K : AbstractSimplicialComplex ι} (hV : IsVectorField K V)
    {β β' : Finset ι} (h : Step V β β') : β'.card = β.card := by
  obtain ⟨τ, hτ, v, hv, rfl, -⟩ := h
  have hf : IsFacet β τ := hV.isFacet hτ
  rw [Finset.card_erase_of_mem hv, hf.card_eq]
  omega

theorem card_eq_of_reflTransGen {K : AbstractSimplicialComplex ι} (hV : IsVectorField K V)
    {β α : Finset ι} (h : Relation.ReflTransGen (Step V) β α) : β.card = α.card := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [ih, hs.card_eq hV]

theorem card_eq_of_pathWeight_ne_zero {K : AbstractSimplicialComplex ι} (hV : IsVectorField K V)
    {n : ℕ} {β α : Finset ι} (h : pathWeight V n β α ≠ 0) : β.card = α.card :=
  card_eq_of_reflTransGen hV (reflTransGen_of_pathWeight_ne_zero h)

/-- **Grading.** `n^V(x, y) ≠ 0` forces `x` to have one more vertex than `y`. -/
theorem card_eq_of_morseCoeffN_ne_zero {K : AbstractSimplicialComplex ι}
    (hV : IsVectorField K V) {n : ℕ} {x y : Finset ι} (h : morseCoeffN V n x y ≠ 0) :
    x.card = y.card + 1 := by
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hcard := card_eq_of_pathWeight_ne_zero hV (right_ne_zero_of_mul hne)
  rw [Finset.card_erase_of_mem hv] at hcard
  have := Finset.card_pos.mpr ⟨v, hv⟩
  omega

theorem morseCoeff_self {K : AbstractSimplicialComplex ι} (hV : IsVectorField K V)
    (x : Finset ι) : morseCoeff V x x = 0 := by
  by_contra h
  have := card_eq_of_morseCoeffN_ne_zero hV h
  omega

end DiscreteMorse
