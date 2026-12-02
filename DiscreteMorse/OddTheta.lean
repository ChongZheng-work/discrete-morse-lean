/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.MorseEnsemble

/-!
# Odd thetas in top incidence graphs

Let `H = P(K) \ S` be the Hasse diagram of `K` with the faces in `S` deleted. Its incidence graph
`Γ_d(H)` on ranks `d - 1, d` has the faces of `K` outside `S` with `d` and `d + 1` vertices, and
an edge between `ρ` and `η` whenever `ρ ⋖ η`. An **odd theta** in `Γ_d(H)` is a `d`-simplex and a
`(d - 1)`-simplex joined by three distinct paths with pairwise disjoint interiors.

A vector field `V` orients `Γ_d(H)`: matched incidences point up, all others down. The directed
cycles are the closed `V`-paths in dimensions `d - 1, d`. We record such a cycle as the list of its
pairs `[(t₀, s₀), …, (tₙ, sₙ)]`, consecutive pairs being related by `PairStep`
(`tᵢ₊₁ ⋖ sᵢ`, `tᵢ₊₁ ≠ tᵢ`), cyclically.

The key fact, [Zheng, *On the Morse ensemble recurrences of a simplicial complex*,
Lemma 2.3], is that a directed walk which leaves a directed cycle and later returns to it produces
an odd theta: it leaves at a top simplex, returns at a facet, and together with the two arcs of
the cycle between these points gives three internally disjoint paths
(`hasOddTheta_of_departure`). We also derive the version used for counting: a directed walk that
starts on the cycle and does not simply follow it produces an odd theta (`hasOddTheta_of_exit`).

## Main definitions

* `DiscreteMorse.TopAdj K S d` : adjacency in `Γ_d(P(K) \ S)`.
* `DiscreteMorse.HasOddTheta K S d` : `Γ_d(P(K) \ S)` contains an odd theta.
* `DiscreteMorse.IsTopPair K S d p` : an incidence of `Γ_d`, viewed as a possible pair.
* `DiscreteMorse.PairStep p q` : `q` can follow `p` on a `V`-path.

## Main results

* `DiscreteMorse.hasOddTheta_of_departure` : leaving a directed cycle and returning gives an odd
  theta.
* `DiscreteMorse.hasOddTheta_of_exit` : the walk version.
-/

@[expose] public section

namespace DiscreteMorse

variable {ι : Type*}

/-! ### The top incidence graph and odd thetas -/

/-- Adjacency in the incidence graph `Γ_d(H)` of `H = P(K) \ S` on ranks `d - 1, d`: `x` and `y`
are faces of `K` outside `S`, one is a facet of the other, and the larger one has `d + 1`
vertices. -/
def TopAdj (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) (d : ℕ) (x y : Finset ι) :
    Prop :=
  x ∈ K.faces ∧ y ∈ K.faces ∧ x ∉ S ∧ y ∉ S ∧
    ((IsFacet x y ∧ y.card = d + 1) ∨ (IsFacet y x ∧ x.card = d + 1))

/-- `a = v₀ — v₁ — ⋯ — vₙ = b` is a simple path of `Γ_d(H)` with interior `I = [v₁, …, vₙ₋₁]`. -/
def IsArm (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) (d : ℕ) (a b : Finset ι)
    (I : List (Finset ι)) : Prop :=
  (a :: (I ++ [b])).IsChain (TopAdj K S d) ∧ (a :: (I ++ [b])).Nodup

/-- `Γ_d(P(K) \ S)` contains an **odd theta**: a `d`-simplex `a` and a `(d - 1)`-simplex `b`
joined by three distinct simple paths whose interiors are pairwise disjoint. -/
def HasOddTheta (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) (d : ℕ) : Prop :=
  ∃ (a b : Finset ι) (I₁ I₂ I₃ : List (Finset ι)), a.card = d + 1 ∧ b.card = d ∧
    IsArm K S d a b I₁ ∧ IsArm K S d a b I₂ ∧ IsArm K S d a b I₃ ∧
    I₁.Disjoint I₂ ∧ I₁.Disjoint I₃ ∧ I₂.Disjoint I₃ ∧ I₁ ≠ I₂ ∧ I₁ ≠ I₃ ∧ I₂ ≠ I₃

/-- An incidence `p.1 ⋖ p.2` of `Γ_d(H)`, viewed as a possible pair of a vector field. -/
def IsTopPair (K : AbstractSimplicialComplex ι) (S : Finset (Finset ι)) (d : ℕ)
    (p : SimplexPair ι) : Prop :=
  p.1 ∈ K.faces ∧ p.2 ∈ K.faces ∧ p.1 ∉ S ∧ p.2 ∉ S ∧ IsFacet p.1 p.2 ∧ p.2.card = d + 1

/-- `q` can follow `p` on a `V`-path: `q.1` is a facet of `p.2` other than `p.1`. -/
def PairStep (p q : SimplexPair ι) : Prop :=
  IsFacet q.1 p.2 ∧ q.1 ≠ p.1

variable {K : AbstractSimplicialComplex ι} {S : Finset (Finset ι)} {d : ℕ}

theorem TopAdj.symm {x y : Finset ι} (h : TopAdj K S d x y) : TopAdj K S d y x :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩

theorem isChain_topAdj_reverse {l : List (Finset ι)} (h : l.IsChain (TopAdj K S d)) :
    l.reverse.IsChain (TopAdj K S d) :=
  List.isChain_reverse.mpr (h.imp fun _ _ hab => hab.symm)

namespace IsTopPair

variable {p q : SimplexPair ι}

theorem card_snd (hp : IsTopPair K S d p) : p.2.card = d + 1 :=
  hp.2.2.2.2.2

theorem card_fst (hp : IsTopPair K S d p) : p.1.card = d := by
  have h1 := hp.2.2.2.2.1.2
  have h2 := hp.card_snd
  omega

theorem adj (hp : IsTopPair K S d p) : TopAdj K S d p.1 p.2 :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, Or.inl ⟨hp.2.2.2.2.1, hp.card_snd⟩⟩

theorem fst_ne_snd (hp : IsTopPair K S d p) (hq : IsTopPair K S d q) : p.1 ≠ q.2 := by
  intro h
  have h1 := hp.card_fst
  have h2 := hq.card_snd
  rw [h] at h1
  omega

end IsTopPair

theorem PairStep.adj {p q : SimplexPair ι} (hp : IsTopPair K S d p) (hq : IsTopPair K S d q)
    (h : PairStep p q) : TopAdj K S d p.2 q.1 :=
  ⟨hp.2.1, hq.1, hp.2.2.2.1, hq.2.2.1, Or.inr ⟨h.1, hp.card_snd⟩⟩

/-! ### Paths through a list of pairs -/

/-- The vertices `t₀, s₀, t₁, s₁, …` of a list of pairs `[(t₀, s₀), (t₁, s₁), …]`. -/
def flatPairs (L : List (SimplexPair ι)) : List (Finset ι) :=
  L.flatMap fun p => [p.1, p.2]

@[simp] theorem flatPairs_nil : flatPairs ([] : List (SimplexPair ι)) = [] := rfl

@[simp] theorem flatPairs_cons (p : SimplexPair ι) (L : List (SimplexPair ι)) :
    flatPairs (p :: L) = p.1 :: p.2 :: flatPairs L := rfl

theorem mem_flatPairs {x : Finset ι} {L : List (SimplexPair ι)} :
    x ∈ flatPairs L ↔ ∃ p ∈ L, x = p.1 ∨ x = p.2 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [flatPairs_cons, List.mem_cons, ih, exists_eq_or_imp]
    rw [or_assoc]

theorem flatPairs_eq_nil {L : List (SimplexPair ι)} : flatPairs L = [] ↔ L = [] := by
  cases L <;> simp

/-- A `V`-path through the pairs of `L`, entered from `p` and left towards `q`, is a path
`p.2 — t₀ — s₀ — ⋯ — sₙ — q.1` of `Γ_d`. -/
theorem isChain_flatPairs {p q : SimplexPair ι} {L : List (SimplexPair ι)}
    (hp : IsTopPair K S d p) (hL : ∀ x ∈ L, IsTopPair K S d x) (hq : IsTopPair K S d q)
    (h : (p :: (L ++ [q])).IsChain PairStep) :
    (p.2 :: (flatPairs L ++ [q.1])).IsChain (TopAdj K S d) := by
  induction L generalizing p with
  | nil =>
    simp only [List.nil_append, List.isChain_pair] at h
    simpa using h.adj hp hq
  | cons x L ih =>
    rw [List.cons_append, List.isChain_cons_cons] at h
    have hx := hL x List.mem_cons_self
    simp only [flatPairs_cons, List.cons_append, List.isChain_cons_cons]
    exact ⟨h.1.adj hp hx, hx.adj, ih hx (fun y hy => hL y (List.mem_cons_of_mem _ hy)) h.2⟩

theorem nodup_flatPairs {L : List (SimplexPair ι)} (hL : ∀ x ∈ L, IsTopPair K S d x)
    (hfst : (L.map Prod.fst).Nodup) (hsnd : (L.map Prod.snd).Nodup) : (flatPairs L).Nodup := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ∀ x ∈ L, IsTopPair K S d x := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hfst hsnd
    simp only [flatPairs_cons, List.nodup_cons, List.mem_cons, mem_flatPairs, not_or,
      not_exists, not_and]
    refine ⟨⟨hp.fst_ne_snd hp, fun q hq => ⟨fun h => hfst.1 ⟨q, hq, h.symm⟩,
      fun h => hp.fst_ne_snd (hL' q hq) h⟩⟩, fun q hq => ⟨fun h => (hL' q hq).fst_ne_snd hp h.symm,
      fun h => hsnd.1 ⟨q, hq, h.symm⟩⟩, ih hL' hfst.2 hsnd.2⟩

/-- If every vertex of `I` belongs to a pair of `Q`, and the pairs of `Z` share no vertex with the
pairs of `Q`, then the path through `Z` misses `I`. -/
theorem disjoint_flatPairs_of_mem {Z Q : List (SimplexPair ι)} {I : List (Finset ι)}
    (hZ : ∀ z ∈ Z, IsTopPair K S d z) (hQ : ∀ q ∈ Q, IsTopPair K S d q)
    (hZQ : ∀ z ∈ Z, ∀ q ∈ Q, z.1 ≠ q.1 ∧ z.2 ≠ q.2)
    (hI : ∀ x ∈ I, ∃ q ∈ Q, x = q.1 ∨ x = q.2) : (flatPairs Z).Disjoint I := by
  intro x hxZ hxI
  obtain ⟨z, hz, hzx⟩ := mem_flatPairs.mp hxZ
  obtain ⟨q, hq, hqx⟩ := hI x hxI
  rcases hzx with rfl | rfl <;> rcases hqx with h | h
  · exact (hZQ z hz q hq).1 h
  · exact (hZ z hz).fst_ne_snd (hQ q hq) h
  · exact (hQ q hq).fst_ne_snd (hZ z hz) h.symm
  · exact (hZQ z hz q hq).2 h

theorem mem_flatPairs_of_mem {x : Finset ι} {L : List (SimplexPair ι)} (h : x ∈ flatPairs L) :
    ∃ q ∈ L, x = q.1 ∨ x = q.2 :=
  mem_flatPairs.mp h

theorem eq_nil_of_disjoint_self {l : List (Finset ι)} (h : l.Disjoint l) : l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hx => h hx hx

theorem isArm_of {a b : Finset ι} {I : List (Finset ι)}
    (hchain : (a :: (I ++ [b])).IsChain (TopAdj K S d)) (ha : a ∉ I) (hb : b ∉ I) (hab : a ≠ b)
    (hI : I.Nodup) : IsArm K S d a b I := by
  refine ⟨hchain, ?_⟩
  simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
  exact ⟨⟨ha, hab⟩, List.nodup_append.mpr ⟨hI, List.nodup_singleton _, by
    intro x hx y hy; rw [List.mem_singleton] at hy; rintro rfl; exact hb (hy ▸ hx)⟩⟩

/-! ### Leaving a directed cycle and returning -/

section Departure

variable {p y : SimplexPair ι} {T U W Z : List (SimplexPair ι)}

theorem ne_of_nodup_map {Q : List (SimplexPair ι)} {f : SimplexPair ι → Finset ι}
    (h : (Q.map f).Nodup) {a b : SimplexPair ι} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) :
    f a ≠ f b :=
  fun hf => hab (List.inj_on_of_nodup_map h ha hb hf)

/-- **Return to the departure pair.** The cycle `p, T` (`p.2 ↘ T ↘ p.1`) and a walk `Z` from `p.2`
back to `p.1` outside the cycle give an odd theta between `p.2` and `p.1`; the third path is the
edge `p.1 ⋖ p.2`. -/
theorem hasOddTheta_of_return_self
    (hgood : ∀ q ∈ p :: T, IsTopPair K S d q) (hchain : (p :: (T ++ [p])).IsChain PairStep)
    (hfst : ((p :: T).map Prod.fst).Nodup) (hsnd : ((p :: T).map Prod.snd).Nodup)
    (hZgood : ∀ z ∈ Z, IsTopPair K S d z) (hZchain : (p :: (Z ++ [p])).IsChain PairStep)
    (hZfst : (Z.map Prod.fst).Nodup) (hZsnd : (Z.map Prod.snd).Nodup)
    (hZQ : ∀ z ∈ Z, ∀ q ∈ p :: T, z.1 ≠ q.1 ∧ z.2 ≠ q.2) : HasOddTheta K S d := by
  have hp := hgood p List.mem_cons_self
  have hT : ∀ q ∈ T, IsTopPair K S d q := fun q hq => hgood q (List.mem_cons_of_mem _ hq)
  simp only [List.map_cons, List.nodup_cons, List.mem_map] at hfst hsnd
  have hTne : T ≠ [] := by
    rintro rfl
    simp [PairStep] at hchain
  have hZne : Z ≠ [] := by
    rintro rfl
    simp [PairStep] at hZchain
  have h12 : (flatPairs Z).Disjoint (flatPairs T) :=
    disjoint_flatPairs_of_mem hZgood hT (fun z hz q hq => hZQ z hz q (List.mem_cons_of_mem _ hq))
      (fun _ hx => mem_flatPairs.mp hx)
  refine ⟨p.2, p.1, flatPairs Z, flatPairs T, [], hp.card_snd, hp.card_fst, ?_, ?_, ?_, h12,
    fun _ _ h => by simp at h, fun _ _ h => by simp at h, ?_, ?_, ?_⟩
  · refine isArm_of (isChain_flatPairs hp hZgood hp hZchain) ?_ ?_ (hp.fst_ne_snd hp).symm
      (nodup_flatPairs hZgood hZfst hZsnd)
    · intro h
      obtain ⟨z, hz, hzp⟩ := mem_flatPairs.mp h
      rcases hzp with h | h
      · exact (hZgood z hz).fst_ne_snd hp h.symm
      · exact (hZQ z hz p List.mem_cons_self).2 h.symm
    · intro h
      obtain ⟨z, hz, hzp⟩ := mem_flatPairs.mp h
      rcases hzp with h | h
      · exact (hZQ z hz p List.mem_cons_self).1 h.symm
      · exact hp.fst_ne_snd (hZgood z hz) h
  · refine isArm_of (isChain_flatPairs hp hT hp hchain) ?_ ?_ (hp.fst_ne_snd hp).symm
      (nodup_flatPairs hT hfst.2 hsnd.2)
    · intro h
      obtain ⟨q, hq, hqp⟩ := mem_flatPairs.mp h
      rcases hqp with h | h
      · exact (hT q hq).fst_ne_snd hp h.symm
      · exact hsnd.1 ⟨q, hq, h.symm⟩
    · intro h
      obtain ⟨q, hq, hqp⟩ := mem_flatPairs.mp h
      rcases hqp with h | h
      · exact hfst.1 ⟨q, hq, h.symm⟩
      · exact hp.fst_ne_snd (hT q hq) h
  · refine isArm_of ?_ (by simp) (by simp) (hp.fst_ne_snd hp).symm List.nodup_nil
    simpa using hp.adj.symm
  · intro h
    rw [← h] at h12
    exact hZne (flatPairs_eq_nil.mp (eq_nil_of_disjoint_self h12))
  · exact fun h => hZne (flatPairs_eq_nil.mp h)
  · exact fun h => hTne (flatPairs_eq_nil.mp h)

/-- **Return to another pair of the cycle.** The cycle `p, U, y, W` and a walk `Z` from `p.2` to
`y.1` outside the cycle give an odd theta between `p.2` and `y.1`, whose other two paths are the
arcs `p.2 ↘ U ↘ y.1` and `p.2 — p.1 — W — y.2 — y.1` of the cycle. -/
theorem hasOddTheta_of_return_other
    (hgood : ∀ q ∈ p :: (U ++ y :: W), IsTopPair K S d q)
    (hchain : (p :: (U ++ y :: (W ++ [p]))).IsChain PairStep)
    (hfst : ((p :: (U ++ y :: W)).map Prod.fst).Nodup)
    (hsnd : ((p :: (U ++ y :: W)).map Prod.snd).Nodup)
    (hZgood : ∀ z ∈ Z, IsTopPair K S d z) (hZchain : (p :: (Z ++ [y])).IsChain PairStep)
    (hdep : Z = [] → U ≠ [])
    (hZfst : (Z.map Prod.fst).Nodup) (hZsnd : (Z.map Prod.snd).Nodup)
    (hZQ : ∀ z ∈ Z, ∀ q ∈ p :: (U ++ y :: W), z.1 ≠ q.1 ∧ z.2 ≠ q.2) : HasOddTheta K S d := by
  have hUsub : List.Sublist U (p :: (U ++ y :: W)) :=
    List.Sublist.cons p (List.sublist_append_left U (y :: W))
  have hWsub : List.Sublist W (p :: (U ++ y :: W)) :=
    List.Sublist.cons p ((List.sublist_cons_self y W).trans (List.sublist_append_right U _))
  have hQ : (p :: (U ++ y :: W)).Nodup := hfst.of_map _
  have hpQ : p ∈ p :: (U ++ y :: W) := List.mem_cons_self
  have hyQ : y ∈ p :: (U ++ y :: W) := by simp
  have hUQ : ∀ u ∈ U, u ∈ p :: (U ++ y :: W) := fun u hu => hUsub.subset hu
  have hWQ : ∀ w ∈ W, w ∈ p :: (U ++ y :: W) := fun w hw => hWsub.subset hw
  have hp := hgood p hpQ
  have hy := hgood y hyQ
  have hU : ∀ u ∈ U, IsTopPair K S d u := fun u hu => hgood u (hUQ u hu)
  have hW : ∀ w ∈ W, IsTopPair K S d w := fun w hw => hgood w (hWQ w hw)
  -- distinctness of the pairs of the cycle
  rw [List.nodup_cons, List.nodup_append] at hQ
  obtain ⟨hpnot, -, hyWnd, hUyW⟩ := hQ
  simp only [List.mem_append, List.mem_cons, not_or] at hpnot
  have hpy : p ≠ y := hpnot.2.1
  have hpU : ∀ u ∈ U, p ≠ u := fun u hu h => hpnot.1 (h ▸ hu)
  have hpW : ∀ w ∈ W, p ≠ w := fun w hw h => hpnot.2.2 (h ▸ hw)
  have hyW : ∀ w ∈ W, y ≠ w := fun w hw h => (List.nodup_cons.mp hyWnd).1 (h ▸ hw)
  have hUy : ∀ u ∈ U, u ≠ y := fun u hu => hUyW u hu y List.mem_cons_self
  have hUW : ∀ u ∈ U, ∀ w ∈ W, u ≠ w := fun u hu w hw => hUyW u hu w (List.mem_cons_of_mem _ hw)
  have fne : ∀ {a b : SimplexPair ι}, a ∈ p :: (U ++ y :: W) → b ∈ p :: (U ++ y :: W) →
      a ≠ b → a.1 ≠ b.1 := fun ha hb hab => ne_of_nodup_map hfst ha hb hab
  have sne : ∀ {a b : SimplexPair ι}, a ∈ p :: (U ++ y :: W) → b ∈ p :: (U ++ y :: W) →
      a ≠ b → a.2 ≠ b.2 := fun ha hb hab => ne_of_nodup_map hsnd ha hb hab
  -- the chains of the two arcs
  obtain ⟨hchainU, hchainW⟩ := List.isChain_cons_split.mp hchain
  -- the third arc `y.1 — y.2 — W — p.1 — p.2`, written forwards; `m` is its interior
  set m := y.2 :: (flatPairs W ++ [p.1]) with hm
  have hmem : ∀ x, x ∈ m ↔ x = y.2 ∨ x ∈ flatPairs W ∨ x = p.1 := fun x => by simp [hm]
  have hmem_m : ∀ x ∈ m, ∃ q ∈ p :: (U ++ y :: W), x = q.1 ∨ x = q.2 := by
    intro x hx
    rcases (hmem x).mp hx with rfl | hx | rfl
    · exact ⟨y, hyQ, Or.inr rfl⟩
    · obtain ⟨w, hw, hwx⟩ := mem_flatPairs.mp hx
      exact ⟨w, hWQ w hw, hwx⟩
    · exact ⟨p, hpQ, Or.inl rfl⟩
  have hmne : m.reverse ≠ [] := by simp [hm]
  have h12 : (flatPairs Z).Disjoint (flatPairs U) :=
    disjoint_flatPairs_of_mem hZgood hgood hZQ fun x hx => by
      obtain ⟨u, hu, hux⟩ := mem_flatPairs.mp hx
      exact ⟨u, hUQ u hu, hux⟩
  have h13 : (flatPairs Z).Disjoint m.reverse :=
    disjoint_flatPairs_of_mem hZgood hgood hZQ fun x hx => hmem_m x (List.mem_reverse.mp hx)
  have h23 : (flatPairs U).Disjoint m.reverse := by
    refine disjoint_flatPairs_of_mem (Q := p :: y :: W) hU ?_ ?_ ?_
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      exacts [hp, hy, hW q hq]
    · intro u hu q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact ⟨fne (hUQ u hu) hpQ (hpU u hu).symm, sne (hUQ u hu) hpQ (hpU u hu).symm⟩
      · exact ⟨fne (hUQ u hu) hyQ (hUy u hu), sne (hUQ u hu) hyQ (hUy u hu)⟩
      · exact ⟨fne (hUQ u hu) (hWQ q hq) (hUW u hu q hq),
          sne (hUQ u hu) (hWQ q hq) (hUW u hu q hq)⟩
    · intro x hx
      rcases (hmem x).mp (List.mem_reverse.mp hx) with rfl | hx | rfl
      · exact ⟨y, by simp, Or.inr rfl⟩
      · obtain ⟨w, hw, hwx⟩ := mem_flatPairs.mp hx
        exact ⟨w, by simp [hw], hwx⟩
      · exact ⟨p, by simp, Or.inl rfl⟩
  refine ⟨p.2, y.1, flatPairs Z, flatPairs U, m.reverse, hp.card_snd, hy.card_fst, ?_, ?_, ?_,
    h12, h13, h23, ?_, ?_, ?_⟩
  · refine isArm_of (isChain_flatPairs hp hZgood hy hZchain) ?_ ?_ (hy.fst_ne_snd hp).symm
      (nodup_flatPairs hZgood hZfst hZsnd)
    · intro h
      obtain ⟨z, hz, hzp⟩ := mem_flatPairs.mp h
      rcases hzp with h | h
      · exact (hZgood z hz).fst_ne_snd hp h.symm
      · exact (hZQ z hz p hpQ).2 h.symm
    · intro h
      obtain ⟨z, hz, hzp⟩ := mem_flatPairs.mp h
      rcases hzp with h | h
      · exact (hZQ z hz y hyQ).1 h.symm
      · exact hy.fst_ne_snd (hZgood z hz) h
  · refine isArm_of (isChain_flatPairs hp hU hy hchainU) ?_ ?_ (hy.fst_ne_snd hp).symm
      (nodup_flatPairs hU (hfst.sublist (hUsub.map _)) (hsnd.sublist (hUsub.map _)))
    · intro h
      obtain ⟨u, hu, hup⟩ := mem_flatPairs.mp h
      rcases hup with h | h
      · exact (hU u hu).fst_ne_snd hp h.symm
      · exact sne hpQ (hUQ u hu) (hpU u hu) h
    · intro h
      obtain ⟨u, hu, hup⟩ := mem_flatPairs.mp h
      rcases hup with h | h
      · exact fne hyQ (hUQ u hu) (hUy u hu).symm h
      · exact hy.fst_ne_snd (hU u hu) h
  · -- the third arc, as the reverse of `y.1 — m — p.2`
    have h1 : m.IsChain (TopAdj K S d) := isChain_flatPairs hy hW hp hchainW
    have h2 : ((y.2 :: flatPairs W) ++ p.1 :: [p.2]).IsChain (TopAdj K S d) :=
      List.isChain_split.mpr ⟨by simpa [hm] using h1, by simpa using hp.adj⟩
    have hfwd : (y.1 :: y.2 :: (flatPairs W ++ [p.1, p.2])).IsChain (TopAdj K S d) :=
      List.isChain_cons_cons.mpr ⟨hy.adj, by simpa using h2⟩
    have heq : p.2 :: (m.reverse ++ [y.1]) =
        (y.1 :: y.2 :: (flatPairs W ++ [p.1, p.2])).reverse := by
      simp [hm]
    refine isArm_of (heq ▸ isChain_topAdj_reverse hfwd) ?_ ?_ (hy.fst_ne_snd hp).symm ?_
    · intro h
      rcases (hmem _).mp (List.mem_reverse.mp h) with h | h | h
      · exact sne hpQ hyQ hpy h
      · obtain ⟨w, hw, hwp⟩ := mem_flatPairs.mp h
        rcases hwp with h | h
        · exact (hW w hw).fst_ne_snd hp h.symm
        · exact sne hpQ (hWQ w hw) (hpW w hw) h
      · exact hp.fst_ne_snd hp h.symm
    · intro h
      rcases (hmem _).mp (List.mem_reverse.mp h) with h | h | h
      · exact hy.fst_ne_snd hy h
      · obtain ⟨w, hw, hwp⟩ := mem_flatPairs.mp h
        rcases hwp with h | h
        · exact fne hyQ (hWQ w hw) (hyW w hw) h
        · exact hy.fst_ne_snd (hW w hw) h
      · exact fne hyQ hpQ hpy.symm h
    · rw [List.nodup_reverse, hm, List.nodup_cons, List.nodup_append]
      refine ⟨?_, nodup_flatPairs hW (hfst.sublist (hWsub.map _)) (hsnd.sublist (hWsub.map _)),
        List.nodup_singleton _, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => hp.fst_ne_snd hy h.symm⟩
        obtain ⟨w, hw, hwp⟩ := mem_flatPairs.mp h
        rcases hwp with h | h
        · exact (hW w hw).fst_ne_snd hy h.symm
        · exact sne hyQ (hWQ w hw) (hyW w hw) h
      · intro x hx x' hx' hxx'
        rw [List.mem_singleton] at hx'
        subst hx' hxx'
        obtain ⟨w, hw, hwp⟩ := mem_flatPairs.mp hx
        rcases hwp with h | h
        · exact fne hpQ (hWQ w hw) (hpW w hw) h
        · exact hp.fst_ne_snd (hW w hw) h
  · intro h
    rw [← h] at h12
    have hZ := flatPairs_eq_nil.mp (eq_nil_of_disjoint_self h12)
    refine hdep hZ (flatPairs_eq_nil.mp ?_)
    rw [← h, hZ, flatPairs_nil]
  · intro h
    rw [h] at h13
    exact hmne (eq_nil_of_disjoint_self h13)
  · intro h
    rw [h] at h23
    exact hmne (eq_nil_of_disjoint_self h23)

/-- **Lemma 2.3 (departure form).** Let `p, T` be a directed cycle of `Γ_d` (cyclically consecutive
pairs related by `PairStep`, with distinct facets and distinct top simplices), and let `Z` be a
walk that leaves the cycle at `p.2`, towards a facet other than the next facet of the cycle,
avoids the cycle, and returns to it at the facet of a pair `y`. Then `Γ_d` has an odd theta. -/
theorem hasOddTheta_of_departure
    (hgood : ∀ q ∈ p :: T, IsTopPair K S d q) (hchain : (p :: (T ++ [p])).IsChain PairStep)
    (hfst : ((p :: T).map Prod.fst).Nodup) (hsnd : ((p :: T).map Prod.snd).Nodup)
    (hZgood : ∀ z ∈ Z, IsTopPair K S d z) (hy : y ∈ p :: T)
    (hZchain : (p :: (Z ++ [y])).IsChain PairStep)
    (hdep : ∀ z ∈ (Z ++ [y]).head?, ∀ q ∈ (T ++ [p]).head?, z.1 ≠ q.1)
    (hZfst : (Z.map Prod.fst).Nodup) (hZsnd : (Z.map Prod.snd).Nodup)
    (hZQ : ∀ z ∈ Z, ∀ q ∈ p :: T, z.1 ≠ q.1 ∧ z.2 ≠ q.2) : HasOddTheta K S d := by
  rcases List.mem_cons.mp hy with rfl | hyT
  · exact hasOddTheta_of_return_self hgood hchain hfst hsnd hZgood hZchain hZfst hZsnd hZQ
  · obtain ⟨U, W, rfl⟩ := List.append_of_mem hyT
    refine hasOddTheta_of_return_other hgood ?_ hfst hsnd hZgood hZchain ?_ hZfst hZsnd hZQ
    · simpa only [List.append_assoc, List.cons_append] using hchain
    · rintro rfl rfl
      simp at hdep

end Departure

/-! ### Walks starting on a directed cycle -/

section Exit

theorem isChain_rotate {α : Type*} {R : α → α → Prop} {h p : α} {t s c : List α}
    (hchain : (h :: (t ++ [h])).IsChain R) (heq : h :: t = s ++ p :: c) :
    (p :: (c ++ s ++ [p])).IsChain R := by
  cases s with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simpa using hchain
  | cons h' s' =>
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hc : (h :: (s' ++ p :: (c ++ [h]))).IsChain R := by simpa using hchain
    obtain ⟨h1, h2⟩ := List.isChain_cons_split.mp hc
    have : (p :: (c ++ h :: (s' ++ [p]))).IsChain R := List.isChain_cons_split.mpr ⟨h2, h1⟩
    simpa using this

theorem exists_first_mem {α : Type*} (P : α → Prop) :
    ∀ l : List α, (∃ x ∈ l, P x) → ∃ Z y R, l = Z ++ y :: R ∧ P y ∧ ∀ z ∈ Z, ¬ P z := by
  classical
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro hex
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨x, hx, hPx⟩ := hex
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hPx ha
      · obtain ⟨Z, y, R, rfl, hy, hZ⟩ := ih ⟨x, hx, hPx⟩
        refine ⟨a :: Z, y, R, rfl, hy, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨ha, hZ⟩

variable [DecidableEq ι]

/-- A pair `p ∈ B` followed by a pair `q` gives a step of a `B`-path. -/
theorem step_of_pairStep {B : Finset (SimplexPair ι)} {p q : SimplexPair ι} (hp : p ∈ B)
    (h : PairStep p q) : Step B p.1 q.1 := by
  obtain ⟨v, hv, he⟩ := h.1.exists_erase
  exact ⟨p.2, hp, v, hv, he, h.2⟩

theorem reflTransGen_of_isChain {B : Finset (SimplexPair ι)} {a b : SimplexPair ι} :
    ∀ {L : List (SimplexPair ι)}, (a :: L).IsChain PairStep → (∀ x ∈ a :: L, x ∈ B) →
      b ∈ a :: L → Relation.ReflTransGen (Step B) a.1 b.1
  | [], _, _, hb => by
    rw [List.mem_singleton.mp hb]
  | c :: L, hchain, hB, hb => by
    rw [List.isChain_cons_cons] at hchain
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (step_of_pairStep (hB a List.mem_cons_self) hchain.1)
        (reflTransGen_of_isChain hchain.2 (fun x hx => hB x (List.mem_cons_of_mem _ hx)) hb)

/-- The facets along a chain of pairs of an acyclic field are distinct. -/
theorem nodup_of_isChain {B : Finset (SimplexPair ι)} (hB : IsAcyclic B) :
    ∀ {L : List (SimplexPair ι)}, L.IsChain PairStep → (∀ x ∈ L, x ∈ B) → (L.map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | [a], _, _ => List.nodup_singleton _
  | a :: c :: L, hchain, hLB => by
    have hc := List.isChain_cons_cons.mp hchain
    have hrest : ((c :: L).map Prod.fst).Nodup :=
      nodup_of_isChain hB hc.2 (fun x hx => hLB x (List.mem_cons_of_mem _ hx))
    refine List.nodup_cons.mpr ⟨fun ha => ?_, hrest⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha
    have h1 := step_of_pairStep (hLB a List.mem_cons_self) hc.1
    have h2 := reflTransGen_of_isChain hc.2 (fun x hx => hLB x (List.mem_cons_of_mem _ hx)) hb
    rw [hba] at h2
    exact hB _ (Relation.TransGen.head' h1 h2)

variable {B : Finset (SimplexPair ι)} {h : SimplexPair ι} {t : List (SimplexPair ι)}

/-- One step of `hasOddTheta_of_exit`: the walk leaves the cycle immediately. -/
theorem hasOddTheta_of_exit_step (hB : IsAcyclic B)
    (hgood : ∀ q ∈ h :: t, IsTopPair K S d q) (hchain : (h :: (t ++ [h])).IsChain PairStep)
    (hfst : ((h :: t).map Prod.fst).Nodup) (hsnd : ((h :: t).map Prod.snd).Nodup)
    {s c W : List (SimplexPair ι)} {p w : SimplexPair ι} (heq : h :: t = s ++ p :: c)
    (hWgood : ∀ x ∈ w :: W, IsTopPair K S d x) (hWchain : (p :: w :: W).IsChain PairStep)
    (hlast : ∃ x ∈ w :: W, x ∈ h :: t) (hWB : ∀ x ∈ w :: W, x ∉ h :: t → x ∈ B)
    (hmatch : ∀ x ∈ (w :: W) ++ h :: t, ∀ x' ∈ (w :: W) ++ h :: t,
      (x.1 = x'.1 ∨ x.2 = x'.2) → x = x')
    (hdep : ∀ q ∈ (c ++ s ++ [p]).head?, w ≠ q) : HasOddTheta K S d := by
  -- rotate the cycle so that it starts at `p`
  have hperm : (p :: (c ++ s)).Perm (h :: t) := by
    rw [heq]
    exact (List.perm_append_comm.cons p).trans List.perm_middle.symm
  have hmemQ : ∀ q, q ∈ p :: (c ++ s) ↔ q ∈ h :: t := fun q => hperm.mem_iff
  have hgood' : ∀ q ∈ p :: (c ++ s), IsTopPair K S d q := fun q hq => hgood q ((hmemQ q).mp hq)
  have hchain' := isChain_rotate hchain heq
  have hfst' : ((p :: (c ++ s)).map Prod.fst).Nodup := (hperm.map _).nodup_iff.mpr hfst
  have hsnd' : ((p :: (c ++ s)).map Prod.snd).Nodup := (hperm.map _).nodup_iff.mpr hsnd
  -- the first return of the walk to the cycle
  obtain ⟨Z, y, R, hWeq, hyQ, hZQ⟩ := exists_first_mem (· ∈ h :: t) (w :: W) hlast
  have hZsub : ∀ z ∈ Z, z ∈ w :: W := fun z hz => by rw [hWeq]; simp [hz]
  have hZgood : ∀ z ∈ Z, IsTopPair K S d z := fun z hz => hWgood z (hZsub z hz)
  have hZB : ∀ z ∈ Z, z ∈ B := fun z hz => hWB z (hZsub z hz) (hZQ z hz)
  have hZchain : (p :: (Z ++ [y])).IsChain PairStep := by
    rw [hWeq] at hWchain
    exact (List.isChain_cons_split.mp hWchain).1
  have hZchain' : Z.IsChain PairStep :=
    (List.IsChain.tail hZchain).left_of_append
  have hZfst : (Z.map Prod.fst).Nodup := nodup_of_isChain hB hZchain' hZB
  have hmem : ∀ x ∈ w :: W, x ∈ (w :: W) ++ h :: t := fun x hx => List.mem_append_left _ hx
  have hmemQ' : ∀ x ∈ h :: t, x ∈ (w :: W) ++ h :: t := fun x hx => List.mem_append_right _ hx
  have hZsnd : (Z.map Prod.snd).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) (hZfst.of_map _)
    exact hmatch a (hmem a (hZsub a ha)) b (hmem b (hZsub b hb)) (Or.inr hab)
  have hZQ' : ∀ z ∈ Z, ∀ q ∈ p :: (c ++ s), z.1 ≠ q.1 ∧ z.2 ≠ q.2 := by
    intro z hz q hq
    have hq' := (hmemQ q).mp hq
    have hne : z ≠ q := fun hzq => hZQ z hz (hzq ▸ hq')
    exact ⟨fun h1 => hne (hmatch z (hmem z (hZsub z hz)) q (hmemQ' q hq') (Or.inl h1)),
      fun h2 => hne (hmatch z (hmem z (hZsub z hz)) q (hmemQ' q hq') (Or.inr h2))⟩
  refine hasOddTheta_of_departure hgood' hchain' hfst' hsnd' hZgood ((hmemQ y).mpr hyQ) hZchain
    ?_ hZfst hZsnd hZQ'
  intro z hz q hq hzq
  -- the first pair of `Z ++ [y]` is `w`
  have hz' : z = w := by
    have : (Z ++ [y]).head? = (w :: W).head? := by
      rw [hWeq]; cases Z <;> simp
    rw [this] at hz
    simpa using hz.symm
  subst hz'
  have hqQ : q ∈ h :: t := by
    rw [← hmemQ]
    have : q ∈ c ++ s ++ [p] := List.mem_of_mem_head? hq
    simp only [List.mem_append, List.mem_singleton] at this
    simp only [List.mem_cons, List.mem_append]
    tauto
  exact hdep q hq (hmatch z (hmem z List.mem_cons_self) q (hmemQ' q hqQ) (Or.inl hzq))

/-- **A walk starting on a directed cycle that does not just follow it gives an odd theta.**
Let `h, t` be a directed cycle of `Γ_d`, written from `h`, and `p` one of its pairs, followed on the
cycle by `c` and then `h`. Let `W` be a walk from `p` that ends on the cycle, does not use `h`
before its last step and is not an initial segment of `c, h`. If the walk and the cycle together
form a matching, and the pairs of the walk off the cycle lie in an acyclic field, then `Γ_d`
contains an odd theta. -/
theorem hasOddTheta_of_exit (hB : IsAcyclic B)
    (hgood : ∀ q ∈ h :: t, IsTopPair K S d q) (hchain : (h :: (t ++ [h])).IsChain PairStep)
    (hfst : ((h :: t).map Prod.fst).Nodup) (hsnd : ((h :: t).map Prod.snd).Nodup) :
    ∀ (W s c : List (SimplexPair ι)) (p : SimplexPair ι), h :: t = s ++ p :: c →
      (∀ x ∈ W, IsTopPair K S d x) → (p :: W).IsChain PairStep →
      (∃ x ∈ W.getLast?, x ∈ h :: t) → h ∉ W.dropLast → ¬ List.IsPrefix W (c ++ [h]) →
      (∀ x ∈ W, x ∉ h :: t → x ∈ B) →
      (∀ x ∈ W ++ h :: t, ∀ x' ∈ W ++ h :: t, (x.1 = x'.1 ∨ x.2 = x'.2) → x = x') →
      HasOddTheta K S d := by
  intro W
  induction W with
  | nil => intro s c p _ _ _ _ _ hpre; exact absurd List.nil_prefix hpre
  | cons w W ih =>
    intro s c p heq hWgood hWchain hlast hdrop hpre hWB hmatch
    have hlast' : ∃ x ∈ w :: W, x ∈ h :: t := by
      obtain ⟨x, hx, hxQ⟩ := hlast
      exact ⟨x, List.mem_of_getLast? hx, hxQ⟩
    have hstep := fun (hdep : ∀ q ∈ (c ++ s ++ [p]).head?, w ≠ q) =>
      hasOddTheta_of_exit_step hB hgood hchain hfst hsnd heq hWgood hWchain hlast' hWB hmatch hdep
    cases c with
    | nil =>
      by_cases hw : w = h
      · exfalso
        cases W with
        | nil => exact hpre (by simp [hw])
        | cons w' W' => exact hdrop (by simp [hw])
      · refine hstep fun q hq => ?_
        cases s with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          simp [PairStep] at hchain
        | cons s₀ s' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          simp only [List.nil_append, List.cons_append, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hq
          exact hq ▸ hw
    | cons a c =>
      by_cases hw : w = a
      · subst hw
        have hWne : W ≠ [] := by
          rintro rfl
          exact hpre (by simp)
        refine ih (s ++ [p]) c w (by simp [heq]) (fun x hx => hWgood x (List.mem_cons_of_mem _ hx))
          (List.isChain_cons_cons.mp hWchain).2 ?_ ?_ ?_
          (fun x hx => hWB x (List.mem_cons_of_mem _ hx))
          (fun x hx x' hx' => hmatch x (by simp at hx ⊢; tauto) x' (by simp at hx' ⊢; tauto))
        · obtain ⟨x, hx, hxQ⟩ := hlast
          refine ⟨x, ?_, hxQ⟩
          rwa [List.getLast?_cons_of_ne_nil hWne] at hx
        · intro hh
          apply hdrop
          rw [List.dropLast_cons_of_ne_nil hWne]
          exact List.mem_cons_of_mem _ hh
        · intro hpre'
          apply hpre
          simpa using hpre'
      · exact hstep fun q hq => by simp at hq; exact hq ▸ hw

end Exit

/-! ### Sufficient conditions -/

section Degree

/-- The predecessor of `b` on the arm `a — I — b`. -/
theorem IsArm.exists_pred {a b : Finset ι} {I : List (Finset ι)} (h : IsArm K S d a b I) :
    ∃ x, TopAdj K S d x b ∧ (I = [] → x = a) ∧ (I ≠ [] → x ∈ I) := by
  have hc : ((a :: I) ++ [b]).IsChain (TopAdj K S d) := by simpa using h.1
  refine ⟨(a :: I).getLast (by simp), ?_, fun hI => by simp [hI], fun hI => ?_⟩
  · have := (List.isChain_append.mp hc).2.2
    exact this _ (by simp [List.getLast?_eq_some_getLast]) b (by simp)
  · rw [List.getLast_cons hI]
    exact List.getLast_mem hI

/-- The successor of `a` on the arm `a — I — b`. -/
theorem IsArm.exists_succ {a b : Finset ι} {I : List (Finset ι)} (h : IsArm K S d a b I) :
    ∃ x, TopAdj K S d a x ∧ (I = [] → x = b) ∧ (I ≠ [] → x ∈ I) := by
  refine ⟨(I ++ [b]).head (by simp), ?_, fun hI => by simp [hI], fun hI => ?_⟩
  · have := h.1
    rw [List.isChain_cons] at this
    exact this.1 _ (by simp [List.head?_eq_some_head])
  · obtain ⟨x, I', rfl⟩ := List.exists_cons_of_ne_nil hI
    simp

/-- Three arms of an odd theta give three distinct vertices `x₁, x₂, x₃` (one on each arm, or
the other endpoint for an arm without interior). -/
theorem distinct_of_arms {a b : Finset ι} {I₁ I₂ I₃ : List (Finset ι)} {x₁ x₂ x₃ : Finset ι}
    (hab : ∀ i ∈ [I₁, I₂, I₃], a ∉ i ∧ b ∉ i) (c : Finset ι) (hc : c = a ∨ c = b)
    (h₁ : (I₁ = [] → x₁ = c) ∧ (I₁ ≠ [] → x₁ ∈ I₁)) (h₂ : (I₂ = [] → x₂ = c) ∧ (I₂ ≠ [] → x₂ ∈ I₂))
    (h₃ : (I₃ = [] → x₃ = c) ∧ (I₃ ≠ [] → x₃ ∈ I₃))
    (d12 : I₁.Disjoint I₂) (d13 : I₁.Disjoint I₃) (d23 : I₂.Disjoint I₃)
    (n12 : I₁ ≠ I₂) (n13 : I₁ ≠ I₃) (n23 : I₂ ≠ I₃) : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  have hcI : ∀ i ∈ [I₁, I₂, I₃], c ∉ i := fun i hi => by
    rcases hc with rfl | rfl
    exacts [(hab i hi).1, (hab i hi).2]
  have key : ∀ {I J : List (Finset ι)} {x y : Finset ι}, I ∈ [I₁, I₂, I₃] → J ∈ [I₁, I₂, I₃] →
      I.Disjoint J → I ≠ J → ((I = [] → x = c) ∧ (I ≠ [] → x ∈ I)) →
      ((J = [] → y = c) ∧ (J ≠ [] → y ∈ J)) → x ≠ y := by
    intro I J x y hI hJ hd hne hx hy hxy
    by_cases hI0 : I = []
    · by_cases hJ0 : J = []
      · exact hne (hI0.trans hJ0.symm)
      · exact hcI J hJ (hx.1 hI0 ▸ hxy ▸ hy.2 hJ0)
    · by_cases hJ0 : J = []
      · exact hcI I hI (hy.1 hJ0 ▸ hxy.symm ▸ hx.2 hI0)
      · exact hd (hx.2 hI0) (hxy ▸ hy.2 hJ0)
  exact ⟨key (by simp) (by simp) d12 n12 h₁ h₂, key (by simp) (by simp) d13 n13 h₁ h₃,
    key (by simp) (by simp) d23 n23 h₂ h₃⟩

theorem IsArm.not_mem {a b : Finset ι} {I : List (Finset ι)} (h : IsArm K S d a b I) :
    a ∉ I ∧ b ∉ I := by
  have h2 := h.2
  simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or] at h2
  refine ⟨h2.1.1, fun hb => ?_⟩
  have := (List.nodup_append.mp h2.2).2.2 b hb b (by simp)
  exact this rfl

variable [DecidableEq ι]

open Classical in
/-- **Condition (B), facet form.** If every facet of `H = P(K) \ S` lies in at most two top
simplices of `H`, then `Γ_d(H)` has no odd theta. This covers all pseudomanifolds and their
subcomplexes of the same dimension. -/
theorem not_hasOddTheta_of_cofaces
    (h : ∀ b ∈ K.faces, b ∉ S → b.card = d →
      (K.faces.filter fun s => s ∉ S ∧ IsFacet b s).card ≤ 2) : ¬ HasOddTheta K S d := by
  rintro ⟨a, b, I₁, I₂, I₃, ha, hb, h₁, h₂, h₃, d12, d13, d23, n12, n13, n23⟩
  obtain ⟨x₁, hx₁, hx₁'⟩ := h₁.exists_pred
  obtain ⟨x₂, hx₂, hx₂'⟩ := h₂.exists_pred
  obtain ⟨x₃, hx₃, hx₃'⟩ := h₃.exists_pred
  have hab : ∀ i ∈ [I₁, I₂, I₃], a ∉ i ∧ b ∉ i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h₁.not_mem, h₂.not_mem, h₃.not_mem]
  obtain ⟨n₁₂, n₁₃, n₂₃⟩ := distinct_of_arms hab a (Or.inl rfl) hx₁' hx₂' hx₃' d12 d13 d23
    n12 n13 n23
  have hmem : ∀ x, TopAdj K S d x b → x ∈ K.faces.filter fun s => s ∉ S ∧ IsFacet b s := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨hx.1, hx.2.2.1, ?_⟩
    rcases hx.2.2.2.2 with h' | h'
    · omega
    · exact h'.1
  have hlt : 2 < (K.faces.filter fun s => s ∉ S ∧ IsFacet b s).card :=
    Finset.two_lt_card.mpr ⟨x₁, hmem x₁ hx₁, x₂, hmem x₂ hx₂, x₃, hmem x₃ hx₃, n₁₂, n₁₃, n₂₃⟩
  have hbK := hx₁.2.1
  have hbS := hx₁.2.2.2.1
  have := h b hbK hbS hb
  omega

open Classical in
/-- **Condition (B), top form.** If every top simplex of `H = P(K) \ S` has at most two facets in
`H`, then `Γ_d(H)` has no odd theta. -/
theorem not_hasOddTheta_of_facets
    (h : ∀ a ∈ K.faces, a ∉ S → a.card = d + 1 →
      (K.faces.filter fun s => s ∉ S ∧ IsFacet s a).card ≤ 2) : ¬ HasOddTheta K S d := by
  rintro ⟨a, b, I₁, I₂, I₃, ha, hb, h₁, h₂, h₃, d12, d13, d23, n12, n13, n23⟩
  obtain ⟨x₁, hx₁, hx₁'⟩ := h₁.exists_succ
  obtain ⟨x₂, hx₂, hx₂'⟩ := h₂.exists_succ
  obtain ⟨x₃, hx₃, hx₃'⟩ := h₃.exists_succ
  have hab : ∀ i ∈ [I₁, I₂, I₃], a ∉ i ∧ b ∉ i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h₁.not_mem, h₂.not_mem, h₃.not_mem]
  obtain ⟨n₁₂, n₁₃, n₂₃⟩ := distinct_of_arms hab b (Or.inr rfl) hx₁' hx₂' hx₃' d12 d13 d23
    n12 n13 n23
  have hmem : ∀ x, TopAdj K S d a x → x ∈ K.faces.filter fun s => s ∉ S ∧ IsFacet s a := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨hx.2.1, hx.2.2.2.1, ?_⟩
    rcases hx.2.2.2.2 with h' | h'
    · have := h'.1.2
      omega
    · exact h'.1
  have hlt : 2 < (K.faces.filter fun s => s ∉ S ∧ IsFacet s a).card :=
    Finset.two_lt_card.mpr ⟨x₁, hmem x₁ hx₁, x₂, hmem x₂ hx₂, x₃, hmem x₃ hx₃, n₁₂, n₁₃, n₂₃⟩
  have := h a hx₁.1 hx₁.2.2.1 ha
  omega

/-- **Graphs.** The vertex–edge incidence graph `Γ₁` never contains an odd theta: an edge has only
two vertices. -/
theorem not_hasOddTheta_one : ¬ HasOddTheta K S 1 := by
  classical
  refine not_hasOddTheta_of_facets fun a _ _ ha => ?_
  calc (K.faces.filter fun s => s ∉ S ∧ IsFacet s a).card
      ≤ (a.image fun v => a.erase v).card := by
        refine Finset.card_le_card fun s hs => ?_
        obtain ⟨v, hv, rfl⟩ := (Finset.mem_filter.mp hs).2.2.exists_erase
        exact Finset.mem_image_of_mem _ hv
    _ ≤ a.card := Finset.card_image_le
    _ = 2 := ha

end Degree

end DiscreteMorse
