/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.OddTheta
public import Mathlib.Data.Fintype.List

/-!
# The cycle-deletion recurrence for Morse ensembles

We formalize the main theorem of [Zheng, *On the Morse ensemble recurrences of a simplicial
complex*, Thm. 2.4]. Let `H = P(K) \ S` be a vertex-deleted Hasse diagram. Its acyclic matchings
are the gradient fields of `K` that use no face of `S` (`Avoids S`): a face that lies in no pair
cannot lie on a closed gradient path. So the Morse ensemble of `H` is
```
ME_H = ∑_{V gradient field of K avoiding S} ∏_{s critical, s ∉ S} z_{dim s}
```
(`restrictedEnsemble K S`). For an incidence `e = (τ, σ)` of `Γ_d(H)` let `F_H(e)` count the
acyclic matchings of `H \ {σ, τ}` that become cyclic when `e` is restored (`failedEnsemble`).

A simple cycle of `Γ_d(H)` through `e` is recorded as the list `L = [(t₁, s₁), …, (t_k, s_k)]` of
its pairs other than `e` in the alternating perfect matching `D_C` containing `e`: the cycle is
`σ — t₁ — s₁ — ⋯ — t_k — s_k — τ — σ` (`IsCyclePath`). Fixing the direction away from `σ` along a
facet other than `τ`, each unoriented simple cycle through `e` corresponds to exactly one such list.

**Theorem 2.4.** If `Γ_d(H)` has no odd theta, then
```
F_H(e) = ∑_{C ∋ e} ME_{H \ V(C)}
```
(`failedEnsemble_eq_sum_cycles`). The proof is the bijection `(C, A) ↦ A ∪ (D_C \ {e})`: it lands in
the acyclic matchings because a second closed path would leave and re-enter the cycle `C`, which
gives an odd theta (`isAcyclic_union`), and every failed matching arises exactly once because the
closed path created by `e` is unique, for the same reason (`cyclePath_unique`).

Classifying the matchings of `H` by the status of a top-rank vertex `σ` gives Prop. 2.1 for `H`
(`restrictedEnsemble_eq_attach`); substituting the cycle correction gives the cycle-deletion
recurrence (3) (`cycle_deletion_recurrence`). For `H = P(K)` one has `ME_H = ME_K`
(`restrictedEnsemble_empty`). The hypothesis holds whenever every facet lies in at most two top
simplices, e.g. for pseudomanifolds (`not_hasOddTheta_of_cofaces`), and always for graphs
(`cycle_deletion_recurrence_one`).

## Main results

* `DiscreteMorse.failedEnsemble_eq_sum_cycles` : the cycle correction, eq. (2).
* `DiscreteMorse.cycle_deletion_recurrence` : the cycle-deletion recurrence, eq. (3).
* `DiscreteMorse.restrictedEnsemble_eq_attach` : Prop. 2.1 for vertex-deleted diagrams.
-/

@[expose] public section

namespace DiscreteMorse

open MvPolynomial

variable {ι : Type*}

/-! ### Vertex-deleted diagrams and cycles -/

/-- `V` uses no face of `S`, i.e. it is a matching of the vertex-deleted diagram `P(K) \ S`. -/
def Avoids (S : Finset (Finset ι)) (V : Finset (SimplexPair ι)) : Prop :=
  ∀ p ∈ V, p.1 ∉ S ∧ p.2 ∉ S

/-- `L = [(t₁, s₁), …, (t_k, s_k)]` describes a simple cycle
`σ — t₁ — s₁ — ⋯ — t_k — s_k — τ — σ` of `Γ_d(P(K) \ S)` through `e = (τ, σ)`: the pairs are
incidences of `Γ_d`, consecutive pairs (cyclically, starting and ending with `e`) are related by
`PairStep`, and the facets and the top simplices are distinct. -/
structure IsCyclePath (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) (d : ℕ)
    (σ τ : Finset ι) (L : List (SimplexPair ι)) : Prop where
  good : ∀ p ∈ L, IsTopPair K S d p
  chain : ((τ, σ) :: (L ++ [(τ, σ)])).IsChain PairStep
  nodup_fst : (((τ, σ) :: L).map Prod.fst).Nodup
  nodup_snd : (((τ, σ) :: L).map Prod.snd).Nodup

variable {K : AbstractSimplicialComplex ι} {S : Finset (Finset ι)} {d : ℕ} {σ τ : Finset ι}

namespace IsCyclePath

variable {L : List (SimplexPair ι)}

theorem nodup (hL : IsCyclePath K S d σ τ L) : L.Nodup := by
  have h := hL.nodup_fst
  rw [List.map_cons, List.nodup_cons] at h
  exact h.2.of_map _

theorem fst_ne_tau (hL : IsCyclePath K S d σ τ L) {p : SimplexPair ι} (hp : p ∈ L) : p.1 ≠ τ := by
  have h := hL.nodup_fst
  rw [List.map_cons, List.nodup_cons] at h
  exact fun hpτ => h.1 (List.mem_map.mpr ⟨p, hp, hpτ⟩)

theorem snd_ne_sigma (hL : IsCyclePath K S d σ τ L) {p : SimplexPair ι} (hp : p ∈ L) :
    p.2 ≠ σ := by
  have h := hL.nodup_snd
  rw [List.map_cons, List.nodup_cons] at h
  exact fun hpσ => h.1 (List.mem_map.mpr ⟨p, hp, hpσ⟩)

theorem fst_ne_sigma (hL : IsCyclePath K S d σ τ L) (he : IsTopPair K S d (τ, σ))
    {p : SimplexPair ι} (hp : p ∈ L) : p.1 ≠ σ :=
  (hL.good p hp).fst_ne_snd he

theorem snd_ne_tau (hL : IsCyclePath K S d σ τ L) (he : IsTopPair K S d (τ, σ))
    {p : SimplexPair ι} (hp : p ∈ L) : p.2 ≠ τ :=
  fun h => he.fst_ne_snd (hL.good p hp) h.symm

theorem tau_sigma_not_mem (hL : IsCyclePath K S d σ τ L) : (τ, σ) ∉ L :=
  fun h => hL.fst_ne_tau h rfl

end IsCyclePath

/-- Along a chain of codimension-one pairs, the lower cells all have the same size. -/
theorem card_fst_of_isChain {p : SimplexPair ι} :
    ∀ {L : List (SimplexPair ι)}, (p :: L).IsChain PairStep →
      (∀ x ∈ p :: L, IsFacet x.1 x.2) → ∀ x ∈ L, x.1.card = p.1.card
  | [], _, _ => by simp
  | c :: L, hchain, hfac => by
    rw [List.isChain_cons_cons] at hchain
    have hc : c.1.card = p.1.card := by
      have h1 := hchain.1.1.2
      have h2 := (hfac p List.mem_cons_self).2
      omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · rw [card_fst_of_isChain hchain.2 (fun y hy => hfac y (List.mem_cons_of_mem _ hy)) x hx, hc]

theorem eq_of_prefix_concat {α : Type*} {a : α} {l l' : List α} (ha : a ∉ l)
    (h : List.IsPrefix (l' ++ [a]) (l ++ [a])) : l' = l := by
  obtain ⟨r, hr⟩ := h
  rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
  · simpa using hr
  · have h' : (l' ++ [a] ++ r') ++ [x] = l ++ [a] := by simpa using hr
    have := (List.append_inj' h' rfl).1
    exact absurd (this ▸ (by simp : a ∈ l' ++ [a] ++ r')) ha

section DecEq

variable [DecidableEq ι]

/-- The vertex set `V(C) = {σ, τ, t₁, s₁, …, t_k, s_k}` of the cycle described by `L`. -/
def cycleVertices (σ τ : Finset ι) (L : List (SimplexPair ι)) : Finset (Finset ι) :=
  insert σ (insert τ (flatPairs L).toFinset)

theorem mem_cycleVertices {x : Finset ι} {L : List (SimplexPair ι)} :
    x ∈ cycleVertices σ τ L ↔ x = σ ∨ x = τ ∨ ∃ p ∈ L, x = p.1 ∨ x = p.2 := by
  simp [cycleVertices, mem_flatPairs]

namespace IsCyclePath

variable {L : List (SimplexPair ι)}

theorem isMatching (hL : IsCyclePath K S d σ τ L) : IsMatching L.toFinset := by
  have hfst := hL.nodup_fst
  have hsnd := hL.nodup_snd
  rw [List.map_cons, List.nodup_cons] at hfst hsnd
  intro p hp q hq h
  rw [List.mem_toFinset] at hp hq
  rcases h with h | h | h
  · exact List.inj_on_of_nodup_map hfst.2 hp hq h
  · exact List.inj_on_of_nodup_map hsnd.2 hp hq h
  · exact absurd h ((hL.good p hp).fst_ne_snd (hL.good q hq))

theorem mem_cycleVertices_fst (_hL : IsCyclePath K S d σ τ L) {p : SimplexPair ι} (hp : p ∈ L) :
    p.1 ∈ cycleVertices σ τ L :=
  mem_cycleVertices.mpr (Or.inr (Or.inr ⟨p, hp, Or.inl rfl⟩))

theorem mem_cycleVertices_snd (_hL : IsCyclePath K S d σ τ L) {p : SimplexPair ι} (hp : p ∈ L) :
    p.2 ∈ cycleVertices σ τ L :=
  mem_cycleVertices.mpr (Or.inr (Or.inr ⟨p, hp, Or.inr rfl⟩))

end IsCyclePath

/-! ### Paths as chains of pairs -/

section Chains

/-- A `V`-path from `x` to `y`, as a chain of pairs of `V`, entered from any `p₀` with `x ⋖ p₀.2`
and left towards any `q` with `q.1 = y`. -/
theorem exists_pairChain {V : Finset (SimplexPair ι)} {x y : Finset ι}
    (h : Relation.ReflTransGen (Step V) x y) :
    ∃ P : List (SimplexPair ι), (∀ q ∈ P, q ∈ V) ∧ ∀ p₀ q : SimplexPair ι, q.1 = y →
      IsFacet x p₀.2 → x ≠ p₀.1 → (p₀ :: (P ++ [q])).IsChain PairStep := by
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · refine ⟨[], by simp, fun p₀ q hq hx hne => ?_⟩
    rw [List.nil_append, List.isChain_pair]
    exact ⟨hq ▸ hx, hq ▸ hne⟩
  · intro a c hstep _ ih
    obtain ⟨P, hPV, hP⟩ := ih
    obtain ⟨ρ, hρ, v, hv, hve, hne⟩ := hstep
    refine ⟨(a, ρ) :: P, ?_, fun p₀ q hq hx hxne => ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hρ, hPV⟩
    · rw [List.cons_append, List.isChain_cons_cons]
      exact ⟨⟨hx, hxne⟩, hP (a, ρ) q hq (hve ▸ isFacet_erase hv) hne⟩

theorem transGen_of_cycle {V : Finset (SimplexPair ι)} {p₀ : SimplexPair ι}
    {P : List (SimplexPair ι)} (hchain : (p₀ :: (P ++ [p₀])).IsChain PairStep)
    (hV : ∀ x ∈ p₀ :: P, x ∈ V) : Relation.TransGen (Step V) p₀.1 p₀.1 := by
  cases P with
  | nil =>
    simp [PairStep] at hchain
  | cons c P =>
    rw [List.cons_append, List.isChain_cons_cons] at hchain
    have hV' : ∀ x ∈ c :: (P ++ [p₀]), x ∈ V := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact hV _ (by simp)
      · exact hV x (by simp [hx])
      · exact hV _ List.mem_cons_self
    exact Relation.TransGen.head' (step_of_pairStep (hV p₀ List.mem_cons_self) hchain.1)
      (reflTransGen_of_isChain hchain.2 hV' (by simp))

end Chains

/-! ### The two halves of the bijection -/

section Bijection

variable {L : List (SimplexPair ι)}

/-- The matching `D_C \ {e}` of a cycle, added to a matching of `H \ V(C)`, is a vector field. -/
theorem isVectorField_union (hL : IsCyclePath K S d σ τ L) {A : Finset (SimplexPair ι)}
    (hA : IsVectorField K A) (hAv : Avoids (S ∪ cycleVertices σ τ L) A) :
    IsVectorField K (A ∪ L.toFinset) := by
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_⟩
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact hA.1 p hp
    · have := hL.good p (List.mem_toFinset.mp hp)
      exact ⟨this.1, this.2.1, this.2.2.2.2.1⟩
  · have hv : ∀ r ∈ A, r.1 ∉ cycleVertices σ τ L ∧ r.2 ∉ cycleVertices σ τ L := fun r hr =>
      ⟨fun h => (hAv r hr).1 (Finset.mem_union_right _ h),
        fun h => (hAv r hr).2 (Finset.mem_union_right _ h)⟩
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact hA.2 p hp q hq h
    · rw [List.mem_toFinset] at hq
      exfalso
      rcases h with h | h | h
      · exact (hv p hp).1 (h ▸ hL.mem_cycleVertices_fst hq)
      · exact (hv p hp).2 (h ▸ hL.mem_cycleVertices_snd hq)
      · exact (hv p hp).1 (h ▸ hL.mem_cycleVertices_snd hq)
    · rw [List.mem_toFinset] at hp
      exfalso
      rcases h with h | h | h
      · exact (hv q hq).1 (h ▸ hL.mem_cycleVertices_fst hp)
      · exact (hv q hq).2 (h ▸ hL.mem_cycleVertices_snd hp)
      · exact (hv q hq).2 (h ▸ hL.mem_cycleVertices_fst hp)
    · exact hL.isMatching p hp q hq h

/-- Restoring `e = (τ, σ)` keeps a matching a matching when `σ` and `τ` are unmatched. -/
theorem isMatching_insert_of_avoids {M : Finset (SimplexPair ι)} (hM : IsMatching M)
    (hMv : ∀ p ∈ M, p.1 ≠ σ ∧ p.1 ≠ τ ∧ p.2 ≠ σ ∧ p.2 ≠ τ) : IsMatching (insert (τ, σ) M) := by
  intro p hp r hr h
  rcases Finset.mem_insert.mp hp with rfl | hpM <;> rcases Finset.mem_insert.mp hr with rfl | hrM
  · rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hMv r hrM
    rcases h with h | h | h
    · exact absurd h.symm h2
    · exact absurd h.symm h3
    · exact absurd h.symm h4
  · obtain ⟨h1, h2, h3, h4⟩ := hMv p hpM
    rcases h with h | h | h
    · exact absurd h h2
    · exact absurd h h3
    · exact absurd h h1
  · exact hM p hpM r hrM h

/-- **The second half of Lemma 2.3 at work: `A ∪ (D_C \ {e})` is acyclic.** A closed path would
have to use a pair of `C`, hence leave the cycle `C` at a top simplex and return at a facet. -/
theorem isAcyclic_union (hT : ¬ HasOddTheta K S d) (he : IsTopPair K S d (τ, σ))
    (hL : IsCyclePath K S d σ τ L) {A : Finset (SimplexPair ι)} (hA : IsGradientField K A)
    (hAv : Avoids (S ∪ cycleVertices σ τ L) A) : IsAcyclic (A ∪ L.toFinset) := by
  intro β hβ
  have hvf := isVectorField_union hL hA.1 hAv
  have hAσ : ∀ r ∈ A, r.1 ≠ σ ∧ r.1 ≠ τ ∧ r.2 ≠ σ ∧ r.2 ≠ τ := by
    intro r hr
    have h1 := (hAv r hr).1
    have h2 := (hAv r hr).2
    simp only [Finset.mem_union, mem_cycleVertices, not_or] at h1 h2
    exact ⟨h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1⟩
  have hN : IsMatching (insert (τ, σ) (A ∪ L.toFinset)) := by
    refine isMatching_insert_of_avoids hvf.2 fun p hp => ?_
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hAσ p hp
    · rw [List.mem_toFinset] at hp
      exact ⟨hL.fst_ne_sigma he hp, hL.fst_ne_tau hp, hL.snd_ne_sigma hp, hL.snd_ne_tau he hp⟩
  -- the closed walk as a cyclic chain of pairs
  obtain ⟨c, hstep, hrest⟩ := Relation.TransGen.head'_iff.mp hβ
  obtain ⟨ρ, hρ, v, hv, hve, hne⟩ := hstep
  obtain ⟨P, hPV, hP⟩ := exists_pairChain hrest
  have hcyc : ((β, ρ) :: (P ++ [(β, ρ)])).IsChain PairStep :=
    hP (β, ρ) (β, ρ) rfl (hve ▸ isFacet_erase hv) hne
  have hall : ∀ x ∈ (β, ρ) :: P, x ∈ A ∪ L.toFinset := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hρ
    · exact hPV x hx
  -- some pair of the walk lies on the cycle
  obtain ⟨u, hu, huL⟩ : ∃ u ∈ (β, ρ) :: P, u ∈ L := by
    by_contra hnone
    push Not at hnone
    have hallA : ∀ x ∈ (β, ρ) :: P, x ∈ A := fun x hx =>
      (Finset.mem_union.mp (hall x hx)).resolve_right fun h => hnone x hx (List.mem_toFinset.mp h)
    exact hA.2 _ (transGen_of_cycle hcyc hallA)
  -- rotate the walk so that it starts at `u`
  obtain ⟨s₁, c₁, hsplit⟩ := List.append_of_mem hu
  have hWchain := isChain_rotate hcyc hsplit
  have hWsub : ∀ x ∈ c₁ ++ s₁ ++ [u], x ∈ A ∪ L.toFinset := by
    intro x hx
    apply hall
    rw [hsplit]
    simp only [List.mem_append, List.mem_singleton] at hx
    simp only [List.mem_append, List.mem_cons]
    tauto
  -- the position of `u` on the cycle `(τ, σ), L`
  obtain ⟨s, c', hQsplit⟩ := List.append_of_mem (List.mem_cons_of_mem (τ, σ) huL)
  have hgoodQ : ∀ q ∈ (τ, σ) :: L, IsTopPair K S d q :=
    List.forall_mem_cons.mpr ⟨he, hL.good⟩
  have hu' := hL.good u huL
  have hfacW : ∀ x ∈ u :: (c₁ ++ s₁ ++ [u]), IsFacet x.1 x.2 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu'.2.2.2.2.1
    · exact hvf.isFacet (hWsub x hx)
  have hcardW := card_fst_of_isChain hWchain hfacW
  apply hT
  refine hasOddTheta_of_exit (B := A) hA.2 hgoodQ hL.chain hL.nodup_fst hL.nodup_snd
    (c₁ ++ s₁ ++ [u]) s c' u hQsplit ?_ hWchain ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_union.mp (hWsub x hx) with hxA | hxL
    · have h1 := hcardW x hx
      have hfac := hvf.isFacet (hWsub x hx)
      refine ⟨hA.1.fst_mem hxA, hA.1.snd_mem hxA,
        fun h => (hAv x hxA).1 (Finset.mem_union_left _ h),
        fun h => (hAv x hxA).2 (Finset.mem_union_left _ h), hfac, ?_⟩
      rw [hfac.2, h1, hu'.card_fst]
    · exact hL.good x (List.mem_toFinset.mp hxL)
  · exact ⟨u, by simp, List.mem_cons_of_mem _ huL⟩
  · intro hmem
    have hmem' := List.dropLast_subset _ hmem
    rcases Finset.mem_union.mp (hWsub _ hmem') with h | h
    · exact (hAσ _ h).2.2.1 rfl
    · exact hL.tau_sigma_not_mem (List.mem_toFinset.mp h)
  · intro hpre
    have huc : u ∈ c' ++ [(τ, σ)] := hpre.subset (by simp)
    have hQnd : ((τ, σ) :: L).Nodup := hL.nodup_fst.of_map _
    rw [hQsplit, List.nodup_append] at hQnd
    simp only [List.mem_append, List.mem_singleton] at huc
    rcases huc with huc | huc
    · exact (List.nodup_cons.mp hQnd.2.1).1 huc
    · exact hL.tau_sigma_not_mem (huc ▸ huL)
  · intro x hx hxQ
    rcases Finset.mem_union.mp (hWsub x hx) with h | h
    · exact h
    · exact absurd (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)) hxQ
  · intro x hx x' hx' hxx'
    have hmemN : ∀ y ∈ (c₁ ++ s₁ ++ [u]) ++ (τ, σ) :: L, y ∈ insert (τ, σ) (A ∪ L.toFinset) := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Finset.mem_insert_of_mem (hWsub y hy)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hy))
    rcases hxx' with h | h
    · exact hN.eq_of_fst_eq (hmemN x hx) (hmemN x' hx') h
    · exact hN.eq_of_snd_eq (hmemN x hx) (hmemN x' hx') h

/-- **The first half of Lemma 2.3 at work: the closed path created by `e` is unique.** Two cycles
through `e` supported by the same matching would give a walk that starts on one of them and does not
follow it. -/
theorem cyclePath_unique (hT : ¬ HasOddTheta K S d) (he : IsTopPair K S d (τ, σ))
    {M : Finset (SimplexPair ι)} (hM : IsGradientField K M)
    (hMv : Avoids (insert σ (insert τ S)) M) {L L' : List (SimplexPair ι)}
    (hL : IsCyclePath K S d σ τ L) (hL' : IsCyclePath K S d σ τ L')
    (hLM : ∀ p ∈ L, p ∈ M) (hL'M : ∀ p ∈ L', p ∈ M) : L' = L := by
  by_contra hne
  have hMσ : ∀ r ∈ M, r.1 ≠ σ ∧ r.1 ≠ τ ∧ r.2 ≠ σ ∧ r.2 ≠ τ := by
    intro r hr
    have h1 := (hMv r hr).1
    have h2 := (hMv r hr).2
    simp only [Finset.mem_insert, not_or] at h1 h2
    exact ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩
  have hN := isMatching_insert_of_avoids hM.1.2 hMσ
  have hgoodQ : ∀ q ∈ (τ, σ) :: L, IsTopPair K S d q :=
    List.forall_mem_cons.mpr ⟨he, hL.good⟩
  apply hT
  refine hasOddTheta_of_exit (B := M) hM.2 hgoodQ hL.chain hL.nodup_fst hL.nodup_snd
    (L' ++ [(τ, σ)]) [] L (τ, σ) rfl ?_ hL'.chain ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hL'.good x hx
    · rw [List.mem_singleton.mp hx]
      exact he
  · exact ⟨(τ, σ), by simp, List.mem_cons_self⟩
  · rw [List.dropLast_concat]
    exact hL'.tau_sigma_not_mem
  · intro hpre
    exact hne (eq_of_prefix_concat hL.tau_sigma_not_mem hpre)
  · intro x hx hxQ
    rcases List.mem_append.mp hx with hx | hx
    · exact hL'M x hx
    · exact absurd (List.mem_singleton.mp hx ▸ List.mem_cons_self) hxQ
  · intro x hx x' hx' hxx'
    have hmemN : ∀ y ∈ (L' ++ [(τ, σ)]) ++ (τ, σ) :: L, y ∈ insert (τ, σ) M := by
      intro y hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (hy | rfl) | rfl | hy
      · exact Finset.mem_insert_of_mem (hL'M y hy)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hLM y hy)
    rcases hxx' with h | h
    · exact hN.eq_of_fst_eq (hmemN x hx) (hmemN x' hx') h
    · exact hN.eq_of_snd_eq (hmemN x hx) (hmemN x' hx') h

/-- The image of `(C, A)` under the bijection is a failed matching of `H \ {σ, τ}`. -/
theorem union_mem_failed (hT : ¬ HasOddTheta K S d) (he : IsTopPair K S d (τ, σ))
    (hL : IsCyclePath K S d σ τ L) {A : Finset (SimplexPair ι)} (hA : IsGradientField K A)
    (hAv : Avoids (S ∪ cycleVertices σ τ L) A) :
    IsGradientField K (A ∪ L.toFinset) ∧ Avoids (insert σ (insert τ S)) (A ∪ L.toFinset) ∧
      ¬ IsAcyclic (insert (τ, σ) (A ∪ L.toFinset)) := by
  refine ⟨⟨isVectorField_union hL hA.1 hAv, isAcyclic_union hT he hL hA hAv⟩, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, not_or]
    rcases Finset.mem_union.mp hp with hp | hp
    · have h1 := (hAv p hp).1
      have h2 := (hAv p hp).2
      simp only [Finset.mem_union, mem_cycleVertices, not_or] at h1 h2
      exact ⟨⟨h1.2.1, h1.2.2.1, h1.1⟩, h2.2.1, h2.2.2.1, h2.1⟩
    · have hp' := List.mem_toFinset.mp hp
      have hg := hL.good p hp'
      exact ⟨⟨hL.fst_ne_sigma he hp', hL.fst_ne_tau hp', hg.2.2.1⟩, hL.snd_ne_sigma hp',
        hL.snd_ne_tau he hp', hg.2.2.2.1⟩
  · intro hac
    refine hac _ (transGen_of_cycle hL.chain fun y hy => ?_)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hy))

theorem union_sdiff_of_avoids (hL : IsCyclePath K S d σ τ L) {A : Finset (SimplexPair ι)}
    (hAv : Avoids (S ∪ cycleVertices σ τ L) A) : (A ∪ L.toFinset) \ L.toFinset = A := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨hp | hp, hpL⟩
    · exact hp
    · exact absurd hp hpL
  · intro hp
    exact ⟨Or.inl hp, fun hpL =>
      (hAv p hp).1 (Finset.mem_union_right _ (hL.mem_cycleVertices_fst hpL))⟩

end Bijection

end DecEq

/-! ### Morse ensembles of vertex-deleted diagrams -/

section Ensembles

variable [LinearOrder ι]

open Classical in
/-- The Morse ensemble `ME_{P(K) \ S}` of a vertex-deleted Hasse diagram: gradient fields of `K`
avoiding `S`, weighted by their critical faces outside `S`. -/
noncomputable def restrictedEnsemble (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) :
    MvPolynomial ℕ ℤ :=
  ∑ V ∈ (gradientFields K).filter (Avoids S), ∏ s ∈ crit K V \ S, X (dim s)

open Classical in
/-- The correction `F_H(e)` for `H = P(K) \ S` and `e = (τ, σ)`: the acyclic matchings of
`H \ {σ, τ}` that become cyclic when `e` is restored. -/
noncomputable def failedEnsemble (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι))
    (σ τ : Finset ι) : MvPolynomial ℕ ℤ :=
  ∑ V ∈ (gradientFields K).filter
      (fun V => Avoids (insert σ (insert τ S)) V ∧ ¬ IsAcyclic (insert (τ, σ) V)),
    ∏ s ∈ crit K V \ insert σ (insert τ S), X (dim s)

open Classical in
/-- The finite set of lists describing the simple cycles of `Γ_d(P(K) \ S)` through `(τ, σ)`. -/
noncomputable def cyclePaths (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) (d : ℕ)
    (σ τ : Finset ι) : Finset (List (SimplexPair ι)) :=
  ((candidatePairs K).powerset.biUnion fun P => (Multiset.lists P.val).toFinset).filter
    (IsCyclePath K S d σ τ)

theorem mem_cyclePaths {L : List (SimplexPair ι)} :
    L ∈ cyclePaths K S d σ τ ↔ IsCyclePath K S d σ τ L := by
  classical
  unfold cyclePaths
  rw [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨fun h => h.2, fun hL => ⟨⟨L.toFinset, ?_, ?_⟩, hL⟩⟩
  · rw [Finset.mem_powerset]
    intro p hp
    have hp' := hL.good p (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp'.1, hp'.2.1⟩, hp'.2.2.2.2.1⟩
  · rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, List.toFinset_val, hL.nodup.dedup]
    rfl

/-- Every failed restoration closes a cycle of `Γ_d` through `e` supported by the matching. -/
theorem exists_cyclePath (he : IsTopPair K S d (τ, σ)) {M : Finset (SimplexPair ι)}
    (hM : IsGradientField K M) (hMv : Avoids (insert σ (insert τ S)) M)
    (hfail : ¬ IsAcyclic (insert (τ, σ) M)) :
    ∃ L, IsCyclePath K S d σ τ L ∧ ∀ p ∈ L, p ∈ M := by
  obtain ⟨β, hβ, hβτ, hpath⟩ := (not_isAcyclic_insert_iff hM.2).mp hfail
  obtain ⟨P, hPM, hP⟩ := exists_pairChain hpath
  have hchain : ((τ, σ) :: (P ++ [(τ, σ)])).IsChain PairStep := hP (τ, σ) (τ, σ) rfl hβ hβτ
  have hfac : ∀ x ∈ (τ, σ) :: (P ++ [(τ, σ)]), IsFacet x.1 x.2 := by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact he.2.2.2.2.1
    · exact hM.1.isFacet (hPM x hx)
    · exact he.2.2.2.2.1
  have hcard := card_fst_of_isChain hchain hfac
  have hPchain : P.IsChain PairStep := (List.IsChain.tail hchain).left_of_append
  have hPfst : (P.map Prod.fst).Nodup := nodup_of_isChain hM.2 hPchain hPM
  have hMv' : ∀ p ∈ M, p.1 ≠ σ ∧ p.1 ≠ τ ∧ p.1 ∉ S ∧ p.2 ≠ σ ∧ p.2 ≠ τ ∧ p.2 ∉ S := by
    intro p hp
    have h1 := (hMv p hp).1
    have h2 := (hMv p hp).2
    simp only [Finset.mem_insert, not_or] at h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩
  refine ⟨P, ⟨fun p hp => ?_, hchain, ?_, ?_⟩, hPM⟩
  · have hpM := hPM p hp
    have hfp := hM.1.isFacet hpM
    refine ⟨hM.1.fst_mem hpM, hM.1.snd_mem hpM, (hMv' p hpM).2.2.1, (hMv' p hpM).2.2.2.2.2, hfp, ?_⟩
    rw [hfp.2, hcard p (by simp [hp]), he.card_fst]
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨p, hp, hpτ⟩ := List.mem_map.mp h
      exact (hMv' p (hPM p hp)).2.1 hpτ, hPfst⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, List.Nodup.map_on (fun a ha b hb hab =>
      hM.1.2.eq_of_snd_eq (hPM a ha) (hPM b hb) hab) (hPfst.of_map _)⟩
    obtain ⟨p, hp, hpσ⟩ := List.mem_map.mp h
    exact (hMv' p (hPM p hp)).2.2.2.1 hpσ

theorem crit_sdiff_union {L : List (SimplexPair ι)} (hL : IsCyclePath K S d σ τ L)
    {A : Finset (SimplexPair ι)} :
    crit K A \ (S ∪ cycleVertices σ τ L) = crit K (A ∪ L.toFinset) \ insert σ (insert τ S) := by
  ext s
  rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_crit, mem_crit]
  constructor
  · rintro ⟨⟨hsK, hsA⟩, hsV⟩
    have hsσ : s ≠ σ := fun h =>
      hsV (Finset.mem_union_right _ (mem_cycleVertices.mpr (Or.inl h)))
    have hsτ : s ≠ τ := fun h =>
      hsV (Finset.mem_union_right _ (mem_cycleVertices.mpr (Or.inr (Or.inl h))))
    have hsS : s ∉ S := fun h => hsV (Finset.mem_union_left _ h)
    refine ⟨⟨hsK, fun p hp => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hsA p hp
      · have hp' := List.mem_toFinset.mp hp
        exact ⟨fun h => hsV (Finset.mem_union_right _ (h ▸ hL.mem_cycleVertices_fst hp')),
          fun h => hsV (Finset.mem_union_right _ (h ▸ hL.mem_cycleVertices_snd hp'))⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨hsσ, hsτ, hsS⟩
  · rintro ⟨⟨hsK, hsAL⟩, hsS'⟩
    simp only [Finset.mem_insert, not_or] at hsS'
    refine ⟨⟨hsK, fun p hp => hsAL p (Finset.mem_union_left _ hp)⟩, fun h => ?_⟩
    rcases Finset.mem_union.mp h with h | h
    · exact hsS'.2.2 h
    · rcases mem_cycleVertices.mp h with h | h | ⟨p, hp, h⟩
      · exact hsS'.1 h
      · exact hsS'.2.1 h
      · have := hsAL p (Finset.mem_union_right _ (List.mem_toFinset.mpr hp))
        rcases h with h | h
        · exact this.1 h.symm
        · exact this.2 h.symm

/-- **Theorem 2.4, the cycle correction** [Zheng, *On the Morse ensemble recurrences of a simplicial
complex*, eq. (2)]. If the incidence graph `Γ_d(H)` of `H = P(K) \ S` contains no odd
theta, then for every incidence `e = (τ, σ)` of `Γ_d(H)`
```
F_H(e) = ∑_{C ∋ e} ME_{H \ V(C)},
```
the sum running over the simple cycles of `Γ_d(H)` through `e`, each counted once. -/
theorem failedEnsemble_eq_sum_cycles (hT : ¬ HasOddTheta K S d) (he : IsTopPair K S d (τ, σ)) :
    failedEnsemble K S σ τ =
      ∑ L ∈ cyclePaths K S d σ τ, restrictedEnsemble K (S ∪ cycleVertices σ τ L) := by
  classical
  unfold failedEnsemble restrictedEnsemble
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.2 ∪ x.1.toFinset) ?_ ?_ ?_ ?_
  · -- lands in the failed matchings
    intro x hx
    obtain ⟨hL, hA⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hAg, hAv⟩ := Finset.mem_filter.mp hA
    obtain ⟨h1, h2, h3⟩ := union_mem_failed hT he (mem_cyclePaths.mp hL)
      (mem_gradientFields.mp hAg) hAv
    exact Finset.mem_filter.mpr ⟨mem_gradientFields.mpr h1, h2, h3⟩
  · -- injective: the cycle is unique, and then so is the rest
    intro x hx y hy hxy
    obtain ⟨hxL, hxA⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hyL, hyA⟩ := Finset.mem_sigma.mp hy
    have hxL' := mem_cyclePaths.mp hxL
    have hyL' := mem_cyclePaths.mp hyL
    obtain ⟨hxAg, hxAv⟩ := Finset.mem_filter.mp hxA
    obtain ⟨hyAg, hyAv⟩ := Finset.mem_filter.mp hyA
    obtain ⟨hM, hMv, -⟩ := union_mem_failed hT he hxL' (mem_gradientFields.mp hxAg) hxAv
    have hxM : ∀ p ∈ x.1, p ∈ x.2 ∪ x.1.toFinset := fun p hp =>
      Finset.mem_union_right _ (List.mem_toFinset.mpr hp)
    have hyM : ∀ p ∈ y.1, p ∈ x.2 ∪ x.1.toFinset := fun p hp => by
      rw [hxy]
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr hp)
    have h1 : y.1 = x.1 := cyclePath_unique hT he hM hMv hxL' hyL' hxM hyM
    have h2 : x.2 = y.2 := by
      rw [← union_sdiff_of_avoids hxL' hxAv, ← union_sdiff_of_avoids hyL' hyAv]
      rw [hxy, h1]
    exact Sigma.ext h1.symm (heq_of_eq h2)
  · -- surjective: every failed matching closes a cycle through `e`
    intro M hM
    obtain ⟨hMg, hMv, hfail⟩ := Finset.mem_filter.mp hM
    have hMg' := mem_gradientFields.mp hMg
    obtain ⟨L, hL, hLM⟩ := exists_cyclePath he hMg' hMv hfail
    have hLsub : L.toFinset ⊆ M := fun p hp => hLM p (List.mem_toFinset.mp hp)
    have hAv : Avoids (S ∪ cycleVertices σ τ L) (M \ L.toFinset) := by
      intro p hp
      obtain ⟨hpM, hpL⟩ := Finset.mem_sdiff.mp hp
      rw [List.mem_toFinset] at hpL
      have h1 := (hMv p hpM).1
      have h2 := (hMv p hpM).2
      simp only [Finset.mem_insert, not_or] at h1 h2
      simp only [Finset.mem_union, mem_cycleVertices, not_or, not_exists, not_and]
      refine ⟨⟨h1.2.2, h1.1, h1.2.1, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩,
        ⟨h2.2.2, h2.1, h2.2.1, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
      · exact hpL (hMg'.1.2.eq_of_fst_eq hpM (hLM q hq) h ▸ hq)
      · exact hpL (hMg'.1.2.eq_of_fst_eq_snd hpM (hLM q hq) h ▸ hq)
      · exact hpL ((hMg'.1.2.eq_of_fst_eq_snd (hLM q hq) hpM h.symm).symm ▸ hq)
      · exact hpL (hMg'.1.2.eq_of_snd_eq hpM (hLM q hq) h ▸ hq)
    refine ⟨⟨L, M \ L.toFinset⟩, Finset.mem_sigma.mpr ⟨mem_cyclePaths.mpr hL,
      Finset.mem_filter.mpr ⟨mem_gradientFields.mpr (hMg'.mono Finset.sdiff_subset), hAv⟩⟩, ?_⟩
    exact Finset.sdiff_union_of_subset hLsub
  · -- weights
    intro x hx
    rw [crit_sdiff_union (mem_cyclePaths.mp (Finset.mem_sigma.mp hx).1)]

/-! ### The cycle-deletion recurrence -/

theorem restrictedEnsemble_empty (K : AbstractSimplicialComplex ι) :
    restrictedEnsemble K ∅ = morseEnsemble K := by
  classical
  unfold restrictedEnsemble morseEnsemble fieldWeight
  rw [Finset.filter_true_of_mem fun V _ p _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩]
  simp

/-- The facets of `σ` that are vertices of `H = P(K) \ S`. -/
def topFacets (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) (σ : Finset ι) :
    Finset (Finset ι) :=
  (σ.image fun v => σ.erase v).filter fun τ => τ ∈ K.faces ∧ τ ∉ S

theorem mem_topFacets {τ : Finset ι} :
    τ ∈ topFacets K S σ ↔ IsFacet τ σ ∧ τ ∈ K.faces ∧ τ ∉ S := by
  unfold topFacets
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, h⟩
    exact ⟨isFacet_erase hv, h⟩
  · rintro ⟨hf, h⟩
    obtain ⟨v, hv, rfl⟩ := hf.exists_erase
    exact ⟨⟨v, hv, rfl⟩, h⟩

open Classical in
/-- The successful restorations: matchings of `H \ {σ, τ}` that stay acyclic when `(τ, σ)` is
restored. -/
noncomputable def successfulEnsemble (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι))
    (σ τ : Finset ι) : MvPolynomial ℕ ℤ :=
  ∑ V ∈ (gradientFields K).filter
      (fun V => Avoids (insert σ (insert τ S)) V ∧ IsAcyclic (insert (τ, σ) V)),
    ∏ s ∈ crit K V \ insert σ (insert τ S), X (dim s)

theorem restrictedEnsemble_eq_successful_add_failed (σ τ : Finset ι) :
    restrictedEnsemble K (insert σ (insert τ S)) =
      successfulEnsemble K S σ τ + failedEnsemble K S σ τ := by
  classical
  unfold restrictedEnsemble successfulEnsemble failedEnsemble
  rw [← Finset.sum_filter_add_sum_filter_not ((gradientFields K).filter _)
    (fun V => IsAcyclic (insert (τ, σ) V)), Finset.filter_filter, Finset.filter_filter]

/-- **Prop. 2.1 for a vertex-deleted diagram.** Let `σ` be a vertex of `H = P(K) \ S` of top rank
(no face of `H` is larger). Classifying the matchings of `H` by whether `σ` is unmatched or paired
with a facet `τ` gives
```
ME_H = z_d ME_{H \ {σ}} + ∑_{τ ∼ σ} (ME_{H \ {σ, τ}} - F_H(τ, σ)).
```
-/
theorem restrictedEnsemble_eq_attach (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (htop : ∀ s ∈ K.faces, s ∉ S → s.card ≤ σ.card) :
    restrictedEnsemble K S = X (dim σ) * restrictedEnsemble K (insert σ S) +
      ∑ τ ∈ topFacets K S σ,
        (restrictedEnsemble K (insert σ (insert τ S)) - failedEnsemble K S σ τ) := by
  classical
  simp_rw [restrictedEnsemble_eq_successful_add_failed, add_sub_cancel_right]
  unfold restrictedEnsemble successfulEnsemble
  rw [← Finset.sum_filter_add_sum_filter_not ((gradientFields K).filter (Avoids S))
    (fun V => IsCritical K V σ)]
  congr 1
  · -- `σ` unmatched: the matchings of `H \ {σ}`
    have hset : ((gradientFields K).filter (Avoids S)).filter (fun V => IsCritical K V σ) =
        (gradientFields K).filter (Avoids (insert σ S)) := by
      ext V
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [Avoids, IsCritical, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨⟨hV, hS⟩, -, hσ⟩
        exact ⟨hV, fun p hp => ⟨⟨(hσ p hp).1, (hS p hp).1⟩, (hσ p hp).2, (hS p hp).2⟩⟩
      · rintro ⟨hV, h⟩
        exact ⟨⟨hV, fun p hp => ⟨(h p hp).1.2, (h p hp).2.2⟩⟩, hσK,
          fun p hp => ⟨(h p hp).1.1, (h p hp).2.1⟩⟩
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    obtain ⟨hVg, hVa⟩ := Finset.mem_filter.mp hV
    have hσc : σ ∈ crit K V := mem_crit.mpr ⟨hσK, fun p hp => by
      have h1 := (hVa p hp).1
      have h2 := (hVa p hp).2
      simp only [Finset.mem_insert, not_or] at h1 h2
      exact ⟨h1.1, h2.1⟩⟩
    have hins : crit K V \ S = insert σ (crit K V \ insert σ S) := by
      ext s
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨hs, hsS⟩
        by_cases hsσ : s = σ
        · exact Or.inl hsσ
        · exact Or.inr ⟨hs, hsσ, hsS⟩
      · rintro (rfl | ⟨hs, -, hsS⟩)
        · exact ⟨hσc, hσS⟩
        · exact ⟨hs, hsS⟩
    rw [hins, Finset.prod_insert (by simp)]
  · -- `σ` paired with a facet `τ`
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun x _ => insert (x.1, σ) x.2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hτ, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hVg, hVa, hac⟩ := Finset.mem_filter.mp hx2
      obtain ⟨hτf, hτK, hτS⟩ := mem_topFacets.mp hτ
      have hVg' := mem_gradientFields.mp hVg
      have hVσ : ∀ p ∈ x.2, p.1 ≠ σ ∧ p.1 ≠ x.1 ∧ p.2 ≠ σ ∧ p.2 ≠ x.1 := by
        intro p hp
        have h1 := (hVa p hp).1
        have h2 := (hVa p hp).2
        simp only [Finset.mem_insert, not_or] at h1 h2
        exact ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_gradientFields.mpr
        ⟨⟨fun p hp => ?_, isMatching_insert_of_avoids hVg'.1.2 hVσ⟩, hac⟩, fun p hp => ?_⟩, ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨hτK, hσK, hτf⟩
        · exact hVg'.1.1 p hp
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨hτS, hσS⟩
        · have h1 := (hVa p hp).1
          have h2 := (hVa p hp).2
          simp only [Finset.mem_insert, not_or] at h1 h2
          exact ⟨h1.2.2, h2.2.2⟩
      · exact fun h => (h.2 _ (Finset.mem_insert_self _ _)).2 rfl
    · intro x hx y hy hxy
      obtain ⟨-, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨-, hy2⟩ := Finset.mem_sigma.mp hy
      have hxa := (Finset.mem_filter.mp hx2).2.1
      have hya := (Finset.mem_filter.mp hy2).2.1
      have hnx : (x.1, σ) ∉ x.2 := fun h => by
        have := (hxa _ h).2
        simp at this
      have hny : (y.1, σ) ∉ y.2 := fun h => by
        have := (hya _ h).2
        simp at this
      have hmem : (x.1, σ) ∈ insert (y.1, σ) y.2 := by
        rw [← hxy]
        exact Finset.mem_insert_self _ _
      have h1 : x.1 = y.1 := by
        rcases Finset.mem_insert.mp hmem with h | h
        · exact (Prod.mk.inj h).1
        · have := (hya _ h).2
          simp at this
      have h2 : x.2 = y.2 := by
        rw [← Finset.erase_insert hnx, ← Finset.erase_insert hny, hxy, h1]
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro V hV
      obtain ⟨hVS, hVc⟩ := Finset.mem_filter.mp hV
      obtain ⟨hVg, hVa⟩ := Finset.mem_filter.mp hVS
      have hVg' := mem_gradientFields.mp hVg
      -- some pair contains `σ`, necessarily as its upper cell
      obtain ⟨p, hp, hpσ⟩ : ∃ p ∈ V, p.2 = σ := by
        by_contra hnone
        push Not at hnone
        refine hVc ⟨hσK, fun p hp => ⟨fun h1 => ?_, hnone p hp⟩⟩
        have hf := hVg'.1.isFacet hp
        have hle := htop p.2 (hVg'.1.snd_mem hp) (hVa p hp).2
        have := hf.2
        rw [h1] at this
        omega
      have hfac := hVg'.1.isFacet hp
      rw [hpσ] at hfac
      have hτ : p.1 ∈ topFacets K S σ :=
        mem_topFacets.mpr ⟨hfac, hVg'.1.fst_mem hp, (hVa p hp).1⟩
      have hpeq : p = (p.1, σ) := by rw [← hpσ]
      refine ⟨⟨p.1, V.erase p⟩, Finset.mem_sigma.mpr ⟨hτ, Finset.mem_filter.mpr
        ⟨mem_gradientFields.mpr (hVg'.mono (Finset.erase_subset _ _)), fun r hr => ?_, ?_⟩⟩, ?_⟩
      · obtain ⟨hrp, hrV⟩ := Finset.mem_erase.mp hr
        simp only [Finset.mem_insert, not_or]
        refine ⟨⟨fun h => hrp ?_, fun h => hrp ?_, (hVa r hrV).1⟩,
          ⟨fun h => hrp ?_, fun h => hrp ?_, (hVa r hrV).2⟩⟩
        · exact hVg'.1.2.eq_of_fst_eq_snd hrV hp (h.trans hpσ.symm)
        · exact hVg'.1.2.eq_of_fst_eq hrV hp h
        · exact hVg'.1.2.eq_of_snd_eq hrV hp (h.trans hpσ.symm)
        · exact (hVg'.1.2.eq_of_fst_eq_snd hp hrV h.symm).symm
      · rw [← hpeq, Finset.insert_erase hp]
        exact hVg'.2
      · show insert (p.1, σ) (V.erase p) = V
        rw [← hpeq, Finset.insert_erase hp]
    · intro x hx
      obtain ⟨-, hx2⟩ := Finset.mem_sigma.mp hx
      have hset : crit K (insert (x.1, σ) x.2) \ S = crit K x.2 \ insert σ (insert x.1 S) := by
        ext s
        rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_crit, mem_crit]
        constructor
        · rintro ⟨⟨hsK, hs⟩, hsS⟩
          have h0 := hs _ (Finset.mem_insert_self _ _)
          refine ⟨⟨hsK, fun p hp => hs p (Finset.mem_insert_of_mem hp)⟩, ?_⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨Ne.symm h0.2, Ne.symm h0.1, hsS⟩
        · rintro ⟨⟨hsK, hs⟩, hsS'⟩
          simp only [Finset.mem_insert, not_or] at hsS'
          refine ⟨⟨hsK, fun p hp => ?_⟩, hsS'.2.2⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact ⟨Ne.symm hsS'.2.1, Ne.symm hsS'.1⟩
          · exact hs p hp
      rw [hset]

theorem isTopPair_of_mem_topFacets (hσK : σ ∈ K.faces) (hσS : σ ∉ S) {τ : Finset ι}
    (hτ : τ ∈ topFacets K S σ) : IsTopPair K S (dim σ) (τ, σ) := by
  obtain ⟨hf, hτK, hτS⟩ := mem_topFacets.mp hτ
  have := (K.nonempty_of_mem hσK).card_pos
  exact ⟨hτK, hσK, hτS, hσS, hf, show σ.card = dim σ + 1 by unfold dim; omega⟩

/-- **Theorem 2.4, the cycle-deletion recurrence** [Zheng, *On the Morse ensemble recurrences of
a simplicial complex*, eq. (3)]. Let `σ` be a vertex of top rank of
`H = P(K) \ S`, and suppose `Γ_d(H)`, `d = dim σ`, has no odd theta. Then
```
ME_H = z_d ME_{H \ {σ}} + ∑_{τ ∼ σ} ME_{H \ {σ, τ}} - ∑_{τ ∼ σ} ∑_{C ∋ (τ, σ)} ME_{H \ V(C)}.
```
A simple cycle through `σ` contains exactly two incidences at `σ`, so the double sum counts every
simple cycle through `σ` twice; this is the term `-2 ∑_{C ∋ σ} ME_{H \ V(C)}` of the paper. -/
theorem cycle_deletion_recurrence (hT : ¬ HasOddTheta K S (dim σ)) (hσK : σ ∈ K.faces)
    (hσS : σ ∉ S) (htop : ∀ s ∈ K.faces, s ∉ S → s.card ≤ σ.card) :
    restrictedEnsemble K S = X (dim σ) * restrictedEnsemble K (insert σ S) +
      ∑ τ ∈ topFacets K S σ, restrictedEnsemble K (insert σ (insert τ S)) -
      ∑ τ ∈ topFacets K S σ, ∑ L ∈ cyclePaths K S (dim σ) σ τ,
        restrictedEnsemble K (S ∪ cycleVertices σ τ L) := by
  rw [restrictedEnsemble_eq_attach hσK hσS htop, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [failedEnsemble_eq_sum_cycles hT (isTopPair_of_mem_topFacets hσK hσS hτ)]

/-- **Graphs.** For `d = 1`, the incidence graph never has an odd theta, so the cycle-deletion
recurrence holds for every vertex-deleted diagram. -/
theorem cycle_deletion_recurrence_one (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (htop : ∀ s ∈ K.faces, s ∉ S → s.card ≤ σ.card) (hd : dim σ = 1) :
    restrictedEnsemble K S = X (dim σ) * restrictedEnsemble K (insert σ S) +
      ∑ τ ∈ topFacets K S σ, restrictedEnsemble K (insert σ (insert τ S)) -
      ∑ τ ∈ topFacets K S σ, ∑ L ∈ cyclePaths K S (dim σ) σ τ,
        restrictedEnsemble K (S ∪ cycleVertices σ τ L) :=
  cycle_deletion_recurrence (by rw [hd]; exact not_hasOddTheta_one) hσK hσS htop

end Ensembles

end DiscreteMorse
