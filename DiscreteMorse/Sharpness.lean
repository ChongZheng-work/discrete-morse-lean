/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.CycleDeletion
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Sharpness of the cycle correction

We prove the converse of the cycle correction [Zheng, *On the Morse ensemble recurrences of a
simplicial complex*, Prop. 2.7]: if `F_H(e) = ∑_{C ∋ e} ME_{H \ V(C)}` holds for every incidence
`e` of `Γ_d(H)`, then `Γ_d(H)` contains no odd theta. Together with Theorem 2.4 this gives
`cycleCorrection_iff`.

The proof compares the two sides at `z = 1`, where they count failed matchings and pairs `(C, A)`.
Choosing, for every failed matching `M`, a cycle `C` that `e` closes gives an injection
`M ↦ (C, M \ D_C)` from failed matchings into pairs (`chooseCycle`), with no hypothesis. An odd
theta with arms `P₁, P₂, P₃` from a `d`-simplex `σ` to a facet gives two cycles `C₂ = P₁ ∪ P₂` and
`C₃ = P₁ ∪ P₃` through the first edge `e = (τ, σ)` of `P₁` (`exists_two_cycles`). Their matchings
agree on `P₁`, and a pair outside the image always exists:

* if `D_{C₃} \ {e}` is cyclic, the pair `(C₃, ∅)` does not come from an acyclic matching;
* otherwise `A₃ = D_{C₃}` restricted to the interior of `P₃` is acyclic and `(C₂, A₃)` is a pair. If
  `M = A₃ ∪ (D_{C₂} \ {e})` is cyclic it is not in the image; if `M` is acyclic, then restoring `e`
  closes both `C₂` and `C₃`, so `(C₂, A₃)` and `(C₃, A₂)` both give `M`, and only one of them is its
  image.

Hence the count of failed matchings is strictly smaller.
-/

@[expose] public section

namespace DiscreteMorse

open MvPolynomial

/-! ### Pairing consecutive entries -/

/-- `[x₁, x₂, x₃, x₄, …] ↦ [(x₁, x₂), (x₃, x₄), …]`. -/
def pairUp {α : Type*} : List α → List (α × α)
  | x :: y :: l => (x, y) :: pairUp l
  | _ => []

section PairUp

variable {α : Type*}

@[simp] theorem pairUp_nil : pairUp ([] : List α) = [] := rfl

@[simp] theorem pairUp_singleton (x : α) : pairUp [x] = [] := rfl

@[simp] theorem pairUp_cons_cons (x y : α) (l : List α) :
    pairUp (x :: y :: l) = (x, y) :: pairUp l := rfl

theorem pairUp_append : ∀ {l : List α} (m : List α), l.length % 2 = 0 →
    pairUp (l ++ m) = pairUp l ++ pairUp m
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: l, m, h => by
    simp only [List.cons_append, pairUp_cons_cons]
    rw [pairUp_append m (by simp at h; omega)]

theorem mem_pairUp : ∀ {l : List α} {r : α × α}, r ∈ pairUp l → r.1 ∈ l ∧ r.2 ∈ l
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: l, r, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := mem_pairUp h
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.2)⟩

theorem map_fst_pairUp_sublist : ∀ l : List α, ((pairUp l).map Prod.fst).Sublist l
  | [] => by simp
  | [_] => by simp
  | x :: y :: l => by
    simp only [pairUp_cons_cons, List.map_cons]
    exact ((map_fst_pairUp_sublist l).cons y).cons_cons x

theorem map_snd_pairUp_sublist : ∀ l : List α, ((pairUp l).map Prod.snd).Sublist l
  | [] => by simp
  | [_] => by simp
  | x :: y :: l => by
    simp only [pairUp_cons_cons, List.map_cons]
    exact ((map_snd_pairUp_sublist l).cons_cons y).cons x

end PairUp

variable {ι : Type*}

theorem flatPairs_pairUp : ∀ {l : List (Finset ι)}, l.length % 2 = 0 → flatPairs (pairUp l) = l
  | [], _ => rfl
  | [_], h => by simp at h
  | x :: y :: l, h => by
    simp only [pairUp_cons_cons, flatPairs_cons]
    rw [flatPairs_pairUp (by simp at h; omega)]

/-! ### Cycles from alternating walks -/

section Walks

variable {K : AbstractSimplicialComplex ι} {S : Finset (Finset ι)} {d : ℕ}

theorem TopAdj.facet_of_top {x y : Finset ι} (h : TopAdj K S d x y) (hx : x.card = d + 1) :
    IsFacet y x ∧ y.card = d := by
  rcases h.2.2.2.2 with h' | h'
  · have := h'.1.2
    omega
  · exact ⟨h'.1, by have := h'.1.2; omega⟩

theorem TopAdj.top_of_facet {x y : Finset ι} (h : TopAdj K S d x y) (hx : x.card = d) :
    IsFacet x y ∧ y.card = d + 1 := by
  rcases h.2.2.2.2 with h' | h'
  · exact h'
  · omega

/-- An arm of an odd theta, from a `d`-simplex to a `(d - 1)`-simplex, has an even interior. -/
theorem arm_length_even {b : Finset ι} : ∀ {a : Finset ι} {I : List (Finset ι)},
    (a :: (I ++ [b])).IsChain (TopAdj K S d) → a.card = d + 1 → b.card = d → I.length % 2 = 0
  | _, [], _, _, _ => rfl
  | a, [u], hc, ha, hb => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true] at hc
    have hu := (hc.1.facet_of_top ha).2
    have := (hc.2.top_of_facet hu).2
    omega
  | a, u :: v :: I, hc, ha, hb => by
    simp only [List.cons_append, List.isChain_cons_cons] at hc
    have hu := (hc.1.facet_of_top ha).2
    have hv := (hc.2.1.top_of_facet hu).2
    have := arm_length_even (a := v) (I := I) (by simpa using hc.2.2) hv hb
    simp only [List.length_cons]
    omega

/-- An alternating walk `p.2, J, q.1` of `Γ_d`, starting at a top simplex, gives a chain of pairs
`p, pairUp J, q`. -/
theorem isChain_pairUp {q : SimplexPair ι} : ∀ (J : List (Finset ι)) (p : SimplexPair ι),
    J.length % 2 = 0 → p.2.card = d + 1 → (p.2 :: (J ++ [q.1])).IsChain (TopAdj K S d) →
    p.1 ∉ J → q.1 ∉ J → J.Nodup → (J = [] → q.1 ≠ p.1) →
    (p :: (pairUp J ++ [q])).IsChain PairStep ∧ ∀ r ∈ pairUp J, IsTopPair K S d r
  | [], p, _, hp, hc, _, _, _, hne => by
    simp only [List.nil_append, List.isChain_pair] at hc
    refine ⟨?_, by simp⟩
    simp only [pairUp_nil, List.nil_append, List.isChain_pair]
    exact ⟨(hc.facet_of_top hp).1, hne rfl⟩
  | [_], _, h, _, _, _, _, _, _ => by simp at h
  | x :: y :: J, p, h, hp, hc, hp1, hq1, hnd, _ => by
    simp only [List.cons_append, List.isChain_cons_cons] at hc
    obtain ⟨hpx, hxy, hrest⟩ := hc
    have h1 := hpx.facet_of_top hp
    have h2 := hxy.top_of_facet h1.2
    simp only [List.mem_cons, not_or] at hp1 hq1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨ih1, ih2⟩ := isChain_pairUp J (x, y) (by simp at h; omega) h2.2 hrest hnd.1.2
      hq1.2.2 hnd.2.2 (fun _ => hq1.1)
    refine ⟨?_, ?_⟩
    · simp only [pairUp_cons_cons, List.cons_append, List.isChain_cons_cons]
      exact ⟨⟨h1.1, fun h => hp1.1 h.symm⟩, ih1⟩
    · simp only [pairUp_cons_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2.1, h2.1, h2.2⟩, ih2⟩

/-- A simple cycle `σ, J, τ` of `Γ_d` through the incidence `(τ, σ)` is described by
`pairUp J`. -/
theorem isCyclePath_pairUp {σ τ : Finset ι} {J : List (Finset ι)}
    (he : IsTopPair K S d (τ, σ)) (hlen : J.length % 2 = 0) (hne : J ≠ [])
    (hc : (σ :: (J ++ [τ])).IsChain (TopAdj K S d)) (hnd : (τ :: σ :: J).Nodup) :
    IsCyclePath K S d σ τ (pairUp J) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨-, hτJ⟩, hσJ, hJ⟩ := hnd
  obtain ⟨hchain, hgood⟩ := isChain_pairUp (q := (τ, σ)) J (τ, σ) hlen he.card_snd hc hτJ hτJ hJ
    (fun h => absurd h hne)
  refine ⟨hgood, hchain, ?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun h => hτJ ((map_fst_pairUp_sublist J).subset h),
      hJ.sublist (map_fst_pairUp_sublist J)⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun h => hσJ ((map_snd_pairUp_sublist J).subset h),
      hJ.sublist (map_snd_pairUp_sublist J)⟩

end Walks

/-! ### Two cycles in an odd theta -/

section Theta

variable [DecidableEq ι] {K : AbstractSimplicialComplex ι} {S : Finset (Finset ι)} {d : ℕ}

/-- An odd theta with arms `P₁, P₂, P₃` from `σ` gives two simple cycles `C₂ = P₁ ∪ P₂` and
`C₃ = P₁ ∪ P₃` through the first incidence `(τ, σ)` of `P₁`. Their pairs are `P₂ ++ R` and
`P₃ ++ R`, where `R` comes from `P₁`, and the interior pairs of each cycle avoid the vertices of
the other. -/
theorem exists_two_cycles (hT : HasOddTheta K S d) :
    ∃ σ τ : Finset ι, IsTopPair K S d (τ, σ) ∧ ∃ P₂ P₃ R : List (SimplexPair ι),
      IsCyclePath K S d σ τ (P₂ ++ R) ∧ IsCyclePath K S d σ τ (P₃ ++ R) ∧ P₂ ≠ P₃ ∧
      (∀ r ∈ P₃, r.1 ∉ cycleVertices σ τ (P₂ ++ R) ∧ r.2 ∉ cycleVertices σ τ (P₂ ++ R)) ∧
      (∀ r ∈ P₂, r.1 ∉ cycleVertices σ τ (P₃ ++ R) ∧ r.2 ∉ cycleVertices σ τ (P₃ ++ R)) := by
  obtain ⟨a, b, I₁, I₂, I₃, ha, hb, h₁, h₂, h₃, d12, d13, d23, n12, n13, n23⟩ := hT
  -- the first arm, walked back from `b` to the neighbour `τ` of `a`
  obtain ⟨Rr, τ, hBeq⟩ : ∃ Rr τ, b :: I₁.reverse = Rr ++ [τ] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
  have hrev : (b :: (I₁.reverse ++ [a])).IsChain (TopAdj K S d) := by
    simpa using isChain_topAdj_reverse h₁.1
  have hBchain : (b :: I₁.reverse).IsChain (TopAdj K S d) := by
    have : ((b :: I₁.reverse) ++ [a]).IsChain (TopAdj K S d) := by simpa using hrev
    exact this.left_of_append
  have hτa : TopAdj K S d τ a := by
    have : (Rr ++ τ :: [a]).IsChain (TopAdj K S d) := by
      have h' : ((b :: I₁.reverse) ++ [a]).IsChain (TopAdj K S d) := by simpa using hrev
      rw [hBeq] at h'
      simpa using h'
    simpa using (List.isChain_split.mp this).2
  have hfa := hτa.symm.facet_of_top ha
  have he : IsTopPair K S d (τ, a) := ⟨hτa.1, hτa.2.1, hτa.2.2.1, hτa.2.2.2.1, hfa.1, ha⟩
  have hRlen : Rr.length = I₁.length := by
    have := congrArg List.length hBeq
    simp at this
    omega
  have hev₁ := arm_length_even h₁.1 ha hb
  have hRsub : ∀ x ∈ Rr, x = b ∨ x ∈ I₁ := by
    intro x hx
    have : x ∈ b :: I₁.reverse := by rw [hBeq]; exact List.mem_append_left _ hx
    simpa using this
  have hτmem : τ = b ∨ τ ∈ I₁ := by
    have : τ ∈ b :: I₁.reverse := by rw [hBeq]; simp
    simpa using this
  have hn₁ := h₁.not_mem
  have hab : a ≠ b := fun h => by
    have := h₁.2
    rw [List.nodup_cons] at this
    exact this.1 (by simp [h])
  have hnd₁ : I₁.Nodup := by
    have := h₁.2
    simp only [List.nodup_cons, List.nodup_append] at this
    exact this.2.1
  -- the cycle through the arm `I`
  have key : ∀ {I : List (Finset ι)}, IsArm K S d a b I → I₁.Disjoint I → I₁ ≠ I →
      IsCyclePath K S d a τ (pairUp I ++ pairUp Rr) ∧ I.length % 2 = 0 := by
    intro I hI hd hn
    have hev := arm_length_even hI.1 ha hb
    have hnI := hI.not_mem
    have hndI : I.Nodup := by
      have := hI.2
      simp only [List.nodup_cons, List.nodup_append] at this
      exact this.2.1
    rw [← pairUp_append _ hev]
    refine ⟨isCyclePath_pairUp he (by simp [hRlen]; omega) ?_ ?_ ?_, hev⟩
    · intro h
      rw [List.append_eq_nil_iff] at h
      have hR : Rr = [] := h.2
      rw [hR, List.nil_append] at hBeq
      have hI1 : I₁ = [] := by
        have := congrArg List.length hBeq
        simpa using this
      exact hn (hI1.trans h.1.symm)
    · have : (a :: (I ++ b :: I₁.reverse)).IsChain (TopAdj K S d) := by
        have := List.isChain_split.mpr ⟨(by simpa using hI.1 :
          ((a :: I) ++ [b]).IsChain (TopAdj K S d)), hBchain⟩
        simpa using this
      rw [hBeq] at this
      simpa using this
    · -- the vertices `τ, a, I, Rr` are distinct
      have hall : (a :: (I ++ b :: I₁.reverse)).Nodup := by
        rw [List.nodup_cons, List.nodup_append, List.nodup_cons, List.nodup_reverse]
        refine ⟨?_, hndI, ⟨fun h => hn₁.2 (List.mem_reverse.mp h), hnd₁⟩, ?_⟩
        · rw [List.mem_append, List.mem_cons, List.mem_reverse]
          rintro (h | h | h)
          · exact hnI.1 h
          · exact hab h
          · exact hn₁.1 h
        · intro x hx y hy hxy
          subst hxy
          rcases List.mem_cons.mp hy with h | h
          · exact hnI.2 (h ▸ hx)
          · exact hd (List.mem_reverse.mp h) hx
      rw [hBeq] at hall
      have hperm : (τ :: a :: (I ++ Rr)).Perm (a :: (I ++ (Rr ++ [τ]))) := by
        have : (a :: (I ++ (Rr ++ [τ]))) = (a :: (I ++ Rr)) ++ [τ] := by simp
        rw [this]
        exact (List.perm_append_singleton τ (a :: (I ++ Rr))).symm
      exact hperm.nodup_iff.mpr hall
  obtain ⟨hL₂, hev₂⟩ := key h₂ d12 n12
  obtain ⟨hL₃, hev₃⟩ := key h₃ d13 n13
  -- vertices of the pairs of the arms
  have hmem : ∀ {I : List (Finset ι)} {x : Finset ι}, I.length % 2 = 0 →
      (∃ p ∈ pairUp I ++ pairUp Rr, x = p.1 ∨ x = p.2) → x ∈ I ∨ x ∈ Rr := by
    intro I x hev ⟨p, hp, hx⟩
    rw [← pairUp_append _ hev] at hp
    have := mem_pairUp hp
    rcases hx with rfl | rfl
    · simpa using this.1
    · simpa using this.2
  have hdisj : ∀ {I J : List (Finset ι)}, IsArm K S d a b I →
      I₁.Disjoint I → I.Disjoint J → J.length % 2 = 0 →
      ∀ r ∈ pairUp I, r.1 ∉ cycleVertices a τ (pairUp J ++ pairUp Rr) ∧
        r.2 ∉ cycleVertices a τ (pairUp J ++ pairUp Rr) := by
    intro I J hI hd1 hd hevJ r hr
    have hrI := mem_pairUp hr
    have hnI := hI.not_mem
    have hv : ∀ x ∈ I, x ∉ cycleVertices a τ (pairUp J ++ pairUp Rr) := by
      intro x hx hxV
      rcases mem_cycleVertices.mp hxV with hxa | hxτ | hp
      · exact hnI.1 (hxa ▸ hx)
      · rw [hxτ] at hx
        rcases hτmem with h | h
        · exact hnI.2 (h ▸ hx)
        · exact hd1 h hx
      · rcases hmem hevJ hp with h | h
        · exact hd hx h
        · rcases hRsub x h with h' | h'
          · exact hnI.2 (h' ▸ hx)
          · exact hd1 h' hx
    exact ⟨hv _ hrI.1, hv _ hrI.2⟩
  refine ⟨a, τ, he, pairUp I₂, pairUp I₃, pairUp Rr, hL₂, hL₃, ?_, ?_, ?_⟩
  · intro h
    have := congrArg flatPairs h
    rw [flatPairs_pairUp hev₂, flatPairs_pairUp hev₃] at this
    exact n23 this
  · exact hdisj h₃ d13 d23.symm hev₂
  · exact hdisj h₂ d12 d23 hev₃

end Theta

/-! ### Counting -/

section Counting

variable [LinearOrder ι] {K : AbstractSimplicialComplex ι} {S : Finset (Finset ι)} {d : ℕ}
  {σ τ : Finset ι}

theorem avoids_sdiff {M : Finset (SimplexPair ι)} (hM : IsGradientField K M)
    (hMv : Avoids (insert σ (insert τ S)) M) {L : List (SimplexPair ι)}
    (hLM : ∀ p ∈ L, p ∈ M) : Avoids (S ∪ cycleVertices σ τ L) (M \ L.toFinset) := by
  intro p hp
  obtain ⟨hpM, hpL⟩ := Finset.mem_sdiff.mp hp
  rw [List.mem_toFinset] at hpL
  have h1 := (hMv p hpM).1
  have h2 := (hMv p hpM).2
  simp only [Finset.mem_insert, not_or] at h1 h2
  simp only [Finset.mem_union, mem_cycleVertices, not_or, not_exists, not_and]
  refine ⟨⟨h1.2.2, h1.1, h1.2.1, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩,
    ⟨h2.2.2, h2.1, h2.2.1, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · exact hpL (hM.1.2.eq_of_fst_eq hpM (hLM q hq) h ▸ hq)
  · exact hpL (hM.1.2.eq_of_fst_eq_snd hpM (hLM q hq) h ▸ hq)
  · exact hpL ((hM.1.2.eq_of_fst_eq_snd (hLM q hq) hpM h.symm).symm ▸ hq)
  · exact hpL (hM.1.2.eq_of_snd_eq hpM (hLM q hq) h ▸ hq)

open Classical in
/-- A cycle through `(τ, σ)` closed in `M`, chosen once and for all, and the rest of `M`. -/
noncomputable def chooseCycle (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) (d : ℕ)
    (σ τ : Finset ι) (M : Finset (SimplexPair ι)) :
    Σ _ : List (SimplexPair ι), Finset (SimplexPair ι) :=
  if h : ∃ L, IsCyclePath K S d σ τ L ∧ ∀ p ∈ L, p ∈ M then
    ⟨h.choose, M \ h.choose.toFinset⟩
  else ⟨[], M⟩

theorem chooseCycle_spec (he : IsTopPair K S d (τ, σ)) {M : Finset (SimplexPair ι)}
    (hM : IsGradientField K M) (hMv : Avoids (insert σ (insert τ S)) M)
    (hfail : ¬ IsAcyclic (insert (τ, σ) M)) :
    IsCyclePath K S d σ τ (chooseCycle K S d σ τ M).1 ∧
      (∀ p ∈ (chooseCycle K S d σ τ M).1, p ∈ M) ∧
      (chooseCycle K S d σ τ M).2 = M \ (chooseCycle K S d σ τ M).1.toFinset := by
  have hex := exists_cyclePath he hM hMv hfail
  unfold chooseCycle
  split
  · next h => exact ⟨h.choose_spec.1, h.choose_spec.2, rfl⟩
  · next h => exact absurd hex h

open Classical in
/-- **Prop. 2.7 (sharpness)** [Zheng, *On the Morse ensemble recurrences of a simplicial complex*].
If the cycle correction `F_H(e) = ∑_{C ∋ e} ME_{H \ V(C)}` holds for every incidence `e` of
`Γ_d(H)`, then `Γ_d(H)` contains no odd theta. -/
theorem not_hasOddTheta_of_cycleCorrection
    (h : ∀ σ τ : Finset ι, IsTopPair K S d (τ, σ) → failedEnsemble K S σ τ =
      ∑ L ∈ cyclePaths K S d σ τ, restrictedEnsemble K (S ∪ cycleVertices σ τ L)) :
    ¬ HasOddTheta K S d := by
  intro hT
  obtain ⟨σ, τ, he, P₂, P₃, R, hL₂, hL₃, hP, hd3, hd2⟩ := exists_two_cycles hT
  -- at `z = 1` both sides are counts
  have hcard : ((gradientFields K).filter (fun V => Avoids (insert σ (insert τ S)) V ∧
      ¬ IsAcyclic (insert (τ, σ) V))).card =
      ((cyclePaths K S d σ τ).sigma fun L =>
        (gradientFields K).filter (Avoids (S ∪ cycleVertices σ τ L))).card := by
    have := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) (h σ τ he)
    unfold failedEnsemble restrictedEnsemble at this
    simp only [map_sum, map_prod, MvPolynomial.eval_X, Finset.prod_const_one, Finset.sum_const,
      nsmul_eq_mul, mul_one] at this
    rw [Finset.card_sigma]
    exact_mod_cast this
  set F := (gradientFields K).filter (fun V => Avoids (insert σ (insert τ S)) V ∧
      ¬ IsAcyclic (insert (τ, σ) V)) with hF
  set Sg := (cyclePaths K S d σ τ).sigma fun L =>
    (gradientFields K).filter (Avoids (S ∪ cycleVertices σ τ L)) with hSg
  set ψ := chooseCycle K S d σ τ with hψ
  -- the injection `M ↦ (C, M \ D_C)`
  have hspec : ∀ M ∈ F, IsCyclePath K S d σ τ (ψ M).1 ∧ (∀ p ∈ (ψ M).1, p ∈ M) ∧
      (ψ M).2 = M \ (ψ M).1.toFinset := fun M hM => by
    obtain ⟨hMg, hMv, hfail⟩ := Finset.mem_filter.mp hM
    exact chooseCycle_spec he (mem_gradientFields.mp hMg) hMv hfail
  have hunion : ∀ M ∈ F, (ψ M).2 ∪ (ψ M).1.toFinset = M := fun M hM => by
    obtain ⟨-, hLM, h2⟩ := hspec M hM
    rw [h2]
    exact Finset.sdiff_union_of_subset fun p hp => hLM p (List.mem_toFinset.mp hp)
  have hmemS : ∀ M ∈ F, ψ M ∈ Sg := fun M hM => by
    obtain ⟨hL, hLM, h2⟩ := hspec M hM
    obtain ⟨hMg, hMv, -⟩ := Finset.mem_filter.mp hM
    have hMg' := mem_gradientFields.mp hMg
    refine Finset.mem_sigma.mpr ⟨mem_cyclePaths.mpr hL, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [h2]
      exact mem_gradientFields.mpr (hMg'.mono Finset.sdiff_subset)
    · rw [h2]
      exact avoids_sdiff hMg' hMv hLM
  have hinj : Set.InjOn ψ F := fun M₁ h₁ M₂ h₂ hψ12 => by
    rw [← hunion M₁ h₁, ← hunion M₂ h₂, hψ12]
  -- a criterion for a pair to lie outside the image
  have hout : ∀ x : Σ _ : List (SimplexPair ι), Finset (SimplexPair ι),
      (¬ IsAcyclic (x.2 ∪ x.1.toFinset) ∨ ∃ M ∈ F, x.2 ∪ x.1.toFinset = M ∧ ψ M ≠ x) →
      x ∉ F.image ψ := by
    intro x hx himg
    obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp himg
    rcases hx with hcyc | ⟨M, _, hxM, hne⟩
    · rw [hunion N hN] at hcyc
      exact hcyc (mem_gradientFields.mp (Finset.mem_filter.mp hN).1).2
    · rw [hunion N hN] at hxM
      exact hne (by rw [hxM])
  have hvf : ∀ {L : List (SimplexPair ι)}, IsCyclePath K S d σ τ L →
      IsVectorField K L.toFinset := fun hL => ⟨fun p hp => by
        have := hL.good p (List.mem_toFinset.mp hp)
        exact ⟨this.1, this.2.1, this.2.2.2.2.1⟩, hL.isMatching⟩
  have hav : ∀ {L L' P : List (SimplexPair ι)}, IsCyclePath K S d σ τ L' → (∀ p ∈ P, p ∈ L') →
      (∀ r ∈ P, r.1 ∉ cycleVertices σ τ L ∧ r.2 ∉ cycleVertices σ τ L) →
      Avoids (S ∪ cycleVertices σ τ L) P.toFinset := by
    intro L L' P hL' hPL hd p hp
    rw [List.mem_toFinset] at hp
    have hg := hL'.good p (hPL p hp)
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨hg.2.2.1, (hd p hp).1⟩, ⟨hg.2.2.2.1, (hd p hp).2⟩⟩
  obtain ⟨x, hx, hxout⟩ : ∃ x ∈ Sg, x ∉ F.image ψ := by
    by_cases hac3 : IsAcyclic (P₃ ++ R).toFinset
    · have hL3g : IsGradientField K (P₃ ++ R).toFinset := ⟨hvf hL₃, hac3⟩
      have hA3g : IsGradientField K P₃.toFinset := hL3g.mono fun p hp => by
        simp only [List.mem_toFinset, List.mem_append] at hp ⊢
        exact Or.inl hp
      have hA3v := hav (L := P₂ ++ R) hL₃ (fun p hp => List.mem_append_left _ hp) hd3
      have hx2 : (⟨P₂ ++ R, P₃.toFinset⟩ : Σ _ : List (SimplexPair ι), Finset (SimplexPair ι))
          ∈ Sg := Finset.mem_sigma.mpr ⟨mem_cyclePaths.mpr hL₂,
            Finset.mem_filter.mpr ⟨mem_gradientFields.mpr hA3g, hA3v⟩⟩
      set M := (P₂ ++ R).toFinset ∪ (P₃ ++ R).toFinset with hMdef
      have hu2 : P₃.toFinset ∪ (P₂ ++ R).toFinset = M := by
        ext p
        simp only [hMdef, Finset.mem_union, List.mem_toFinset, List.mem_append]
        tauto
      have hu3 : P₂.toFinset ∪ (P₃ ++ R).toFinset = M := by
        ext p
        simp only [hMdef, Finset.mem_union, List.mem_toFinset, List.mem_append]
        tauto
      by_cases hacM : IsAcyclic M
      · -- `M` is a failed matching, and restoring `e` closes both cycles
        have hMg : IsGradientField K M := ⟨hu2 ▸ isVectorField_union hL₂ hA3g.1 hA3v, hacM⟩
        have hMF : M ∈ F := by
          refine Finset.mem_filter.mpr ⟨mem_gradientFields.mpr hMg, fun p hp => ?_, fun hac => ?_⟩
          · simp only [Finset.mem_insert, not_or]
            have hp' : p ∈ P₂ ++ R ∨ p ∈ P₃ ++ R := by
              simpa only [hMdef, Finset.mem_union, List.mem_toFinset] using hp
            rcases hp' with hp' | hp'
            · have hg := hL₂.good p hp'
              exact ⟨⟨hL₂.fst_ne_sigma he hp', hL₂.fst_ne_tau hp', hg.2.2.1⟩,
                hL₂.snd_ne_sigma hp', hL₂.snd_ne_tau he hp', hg.2.2.2.1⟩
            · have hg := hL₃.good p hp'
              exact ⟨⟨hL₃.fst_ne_sigma he hp', hL₃.fst_ne_tau hp', hg.2.2.1⟩,
                hL₃.snd_ne_sigma hp', hL₃.snd_ne_tau he hp', hg.2.2.2.1⟩
          · refine hac _ (transGen_of_cycle hL₂.chain fun y hy => ?_)
            rcases List.mem_cons.mp hy with rfl | hy
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (List.mem_toFinset.mpr hy))
        have hA2g : IsGradientField K P₂.toFinset := hMg.mono fun p hp => by
          simp only [List.mem_toFinset] at hp
          exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_append_left _ hp))
        have hA2v := hav (L := P₃ ++ R) hL₂ (fun p hp => List.mem_append_left _ hp) hd2
        have hx3 : (⟨P₃ ++ R, P₂.toFinset⟩ : Σ _ : List (SimplexPair ι), Finset (SimplexPair ι))
            ∈ Sg := Finset.mem_sigma.mpr ⟨mem_cyclePaths.mpr hL₃,
              Finset.mem_filter.mpr ⟨mem_gradientFields.mpr hA2g, hA2v⟩⟩
        have hne23 : (⟨P₂ ++ R, P₃.toFinset⟩ : Σ _ : List (SimplexPair ι),
            Finset (SimplexPair ι)) ≠ ⟨P₃ ++ R, P₂.toFinset⟩ := fun h =>
          hP (List.append_cancel_right (congrArg Sigma.fst h))
        by_cases hψM : ψ M = ⟨P₂ ++ R, P₃.toFinset⟩
        · exact ⟨_, hx3, hout _ (Or.inr ⟨M, hMF, hu3, fun h => hne23 (hψM.symm.trans h)⟩)⟩
        · exact ⟨_, hx2, hout _ (Or.inr ⟨M, hMF, hu2, hψM⟩)⟩
      · have hcyc : ¬ IsAcyclic (P₃.toFinset ∪ (P₂ ++ R).toFinset) := by
          rw [hu2]
          exact hacM
        exact ⟨_, hx2, hout _ (Or.inl hcyc)⟩
    · have hempty : (∅ : Finset (SimplexPair ι)) ∈
          (gradientFields K).filter (Avoids (S ∪ cycleVertices σ τ (P₃ ++ R))) :=
        Finset.mem_filter.mpr ⟨mem_gradientFields.mpr isGradientField_empty,
          fun p hp => absurd hp (Finset.notMem_empty _)⟩
      refine ⟨⟨P₃ ++ R, ∅⟩, Finset.mem_sigma.mpr ⟨mem_cyclePaths.mpr hL₃, hempty⟩,
        hout _ (Or.inl ?_)⟩
      show ¬ IsAcyclic (∅ ∪ (P₃ ++ R).toFinset)
      rwa [Finset.empty_union]
  have hsub : F.image ψ ⊂ Sg := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun y hy => by
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hy
      exact hmemS M hM, fun heq => hxout (heq ▸ hx)⟩
  have hlt := Finset.card_lt_card hsub
  rw [Finset.card_image_of_injOn hinj] at hlt
  omega

/-- **The main theorem of the ME paper** (Theorem 2.4 and Proposition 2.7). The cycle correction
`F_H(e) = ∑_{C ∋ e} ME_{H \ V(C)}` holds at every incidence `e` of `Γ_d(H)` if and only if
`Γ_d(H)` contains no odd theta. -/
theorem cycleCorrection_iff :
    (∀ σ τ : Finset ι, IsTopPair K S d (τ, σ) → failedEnsemble K S σ τ =
      ∑ L ∈ cyclePaths K S d σ τ, restrictedEnsemble K (S ∪ cycleVertices σ τ L)) ↔
      ¬ HasOddTheta K S d :=
  ⟨not_hasOddTheta_of_cycleCorrection, fun hT _ _ he => failedEnsemble_eq_sum_cycles hT he⟩

end Counting

end DiscreteMorse
