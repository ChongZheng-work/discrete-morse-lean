/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.MorseComplex
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The Morse ensemble polynomial and simplex attachment

For a finite simplicial complex `K`, let `𝒜(K)` be the finite set of discrete gradient vector
fields on `K`. The **Morse ensemble polynomial** is
```
ME_K(z) = ∑_{V ∈ 𝒜(K)} ∏_{s critical} z_{dim s}  ∈ ℤ[z₀, z₁, …].
```
Let `K' = K ∪ {σ}` be obtained by attaching a simplex `σ ∉ K` all of whose proper faces lie in
`K`. A gradient field on `K'` either leaves `σ` critical, or pairs `σ` with a facet `τ`; in the
second case it is `V ∪ {(τ, σ)}` for a gradient field `V` on `K` in which `τ` is critical, i.e. it
arises from `V` by an **elementary death**. Classifying the fields of `K'` accordingly gives the
attachment recurrence of [Zheng, *Morse ensemble recurrences and incidence graphs without odd
thetas*, Prop. 2.1]:
```
ME_{K'} = z_d ME_K + ∑_{τ ⋖ σ} (ME_{Q_{σ,τ}} - F(K, σ, τ)).
```
Here, as in the paper, `𝒜(Q_{σ,τ})` is identified with the gradient fields of `K` in which `τ` is
critical, weighted without the factor `z_{d-1}` of `τ` (`residualEnsemble`), and `F(K, σ, τ)`
counts those for which the death `(τ, σ)` fails, i.e. adding the pair creates a closed `V`-path
(`failedDeaths`).

## Main results

* `DiscreteMorse.attach_fieldwise` : the fieldwise classification identity.
* `DiscreteMorse.attach_recurrence` : the attachment recurrence.
* `DiscreteMorse.isElementaryBirthDeath_of_attach` : a successful insertion is an elementary death.
* `DiscreteMorse.not_isAcyclic_insert_iff` : a death `(α, σ)` fails iff a facet `β ≠ α` of `σ`
  has a gradient path to `α`.
* `DiscreteMorse.failedDeaths_eq_zero_of_isTopBridge` : if `(τ, σ)` is a bridge of the top
  incidence graph `Γ_d(K')`, then `F(K, σ, τ) = 0` (one direction of the bridge criterion of
  Prop. 2.1).
-/

@[expose] public section

namespace DiscreteMorse

open MvPolynomial

variable {ι : Type*} [LinearOrder ι]

/-! ### Gradient fields as a finite set -/

/-- All codimension-one pairs of simplices of `K`: the possible arrows of a vector field. -/
def candidatePairs (K : AbstractSimplicialComplex ι) : Finset (SimplexPair ι) :=
  (K.faces ×ˢ K.faces).filter fun p => IsFacet p.1 p.2

theorem subset_candidatePairs {K : AbstractSimplicialComplex ι} {V : Finset (SimplexPair ι)}
    (hV : IsVectorField K V) : V ⊆ candidatePairs K := fun _ hp =>
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hV.fst_mem hp, hV.snd_mem hp⟩, hV.isFacet hp⟩

open Classical in
/-- The finite set `𝒜(K)` of discrete gradient vector fields on `K`. -/
noncomputable def gradientFields (K : AbstractSimplicialComplex ι) :
    Finset (Finset (SimplexPair ι)) :=
  (candidatePairs K).powerset.filter (IsGradientField K)

theorem mem_gradientFields {K : AbstractSimplicialComplex ι} {V : Finset (SimplexPair ι)} :
    V ∈ gradientFields K ↔ IsGradientField K V := by
  classical
  unfold gradientFields
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨subset_candidatePairs h.1, h⟩⟩

/-- The weight `∏_{s critical} z_{dim s}` of a gradient field. -/
noncomputable def fieldWeight (K : AbstractSimplicialComplex ι) (V : Finset (SimplexPair ι)) :
    MvPolynomial ℕ ℤ :=
  ∏ s ∈ crit K V, X (dim s)

/-- **The Morse ensemble polynomial** `ME_K = ∑_{V ∈ 𝒜(K)} ∏_{s critical} z_{dim s}`. -/
noncomputable def morseEnsemble (K : AbstractSimplicialComplex ι) : MvPolynomial ℕ ℤ :=
  ∑ V ∈ gradientFields K, fieldWeight K V

/-! ### Simplex attachment -/

/-- Attach a simplex `σ` to `K`, given that all proper nonempty faces of `σ` lie in `K`. -/
def AbstractSimplicialComplex.attach (K : AbstractSimplicialComplex ι) (σ : Finset ι)
    (hσ : σ.Nonempty) (hfaces : ∀ t ⊂ σ, t.Nonempty → t ∈ K.faces) :
    AbstractSimplicialComplex ι where
  faces := insert σ K.faces
  nonempty_of_mem {s} hs := by
    rcases Finset.mem_insert.mp hs with rfl | h
    · exact hσ
    · exact K.nonempty_of_mem h
  down_closed {s t} hs hts ht := by
    rcases Finset.mem_insert.mp hs with rfl | h
    · by_cases hts' : t = s
      · rw [hts']
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hfaces t (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hts'⟩) ht)
    · exact Finset.mem_insert_of_mem (K.down_closed h hts ht)

/-- The residual ensemble `ME_{Q_{σ,τ}}`: gradient fields of `K` with `τ` critical, weighted
without the factor of `τ`. -/
noncomputable def residualEnsemble (K : AbstractSimplicialComplex ι) (τ : Finset ι) :
    MvPolynomial ℕ ℤ :=
  ∑ V ∈ (gradientFields K).filter (fun V => τ ∈ crit K V), ∏ s ∈ (crit K V).erase τ, X (dim s)

open Classical in
/-- The correction `F(K, σ, τ)`: the fields counted by `residualEnsemble K τ` for which the death
`(τ, σ)` fails, i.e. `V ∪ {(τ, σ)}` has a closed gradient path. -/
noncomputable def failedDeaths (K : AbstractSimplicialComplex ι) (σ τ : Finset ι) :
    MvPolynomial ℕ ℤ :=
  ∑ V ∈ (gradientFields K).filter (fun V => τ ∈ crit K V ∧ ¬ IsAcyclic (insert (τ, σ) V)),
    ∏ s ∈ (crit K V).erase τ, X (dim s)

open Classical in
/-- The successful deaths: fields with `τ` critical to which `(τ, σ)` can be added. -/
noncomputable def successfulDeaths (K : AbstractSimplicialComplex ι) (σ τ : Finset ι) :
    MvPolynomial ℕ ℤ :=
  ∑ V ∈ (gradientFields K).filter (fun V => τ ∈ crit K V ∧ IsAcyclic (insert (τ, σ) V)),
    ∏ s ∈ (crit K V).erase τ, X (dim s)

theorem residualEnsemble_eq (K : AbstractSimplicialComplex ι) (σ τ : Finset ι) :
    residualEnsemble K τ = successfulDeaths K σ τ + failedDeaths K σ τ := by
  classical
  unfold residualEnsemble successfulDeaths failedDeaths
  rw [← Finset.sum_filter_add_sum_filter_not ((gradientFields K).filter (fun V => τ ∈ crit K V))
    (fun V => IsAcyclic (insert (τ, σ) V)), Finset.filter_filter, Finset.filter_filter]

/-! ### When does an elementary death fail? -/

section Paths

variable {V : Finset (SimplexPair ι)} {α σ : Finset ι}

/-- A step of `V ∪ {(α, σ)}` is a step of `V`, or the new step `α ↦ σ ↘ β`. -/
theorem step_insert {x y : Finset ι} (h : Step (insert (α, σ) V) x y) :
    Step V x y ∨ (x = α ∧ IsFacet y σ ∧ y ≠ α) := by
  obtain ⟨ρ, hρ, v, hv, he, hne⟩ := h
  rcases Finset.mem_insert.mp hρ with hq | hρ
  · rw [Prod.mk.injEq] at hq
    obtain ⟨hx, hρσ⟩ := hq
    have hfac : IsFacet y σ := by
      rw [← he, ← hρσ]
      exact isFacet_erase hv
    exact Or.inr ⟨hx, hfac, hx ▸ hne⟩
  · exact Or.inl ⟨ρ, hρ, v, hv, he, hne⟩

/-- A nontrivial path of `V ∪ {(α, σ)}` either avoids the new pair, or reaches `α` by a `V`-path
before its first use and leaves from a facet `β ≠ α` of `σ` after its last use. -/
theorem transGen_insert {x y : Finset ι} (h : Relation.TransGen (Step (insert (α, σ) V)) x y) :
    Relation.TransGen (Step V) x y ∨
      (Relation.ReflTransGen (Step V) x α ∧
        ∃ β, IsFacet β σ ∧ β ≠ α ∧ Relation.ReflTransGen (Step V) β y) := by
  induction h with
  | single hs =>
    rcases step_insert hs with hs | ⟨rfl, hβ, hβα⟩
    · exact Or.inl (Relation.TransGen.single hs)
    · exact Or.inr ⟨Relation.ReflTransGen.refl, _, hβ, hβα, Relation.ReflTransGen.refl⟩
  | tail _ hs ih =>
    rcases step_insert hs with hs | ⟨rfl, hβ, hβα⟩
    · rcases ih with ih | ⟨hxα, β, hβ, hβα, hβy⟩
      · exact Or.inl (ih.tail hs)
      · exact Or.inr ⟨hxα, β, hβ, hβα, hβy.tail hs⟩
    · rcases ih with ih | ⟨hxα, -⟩
      · exact Or.inr ⟨ih.to_reflTransGen, _, hβ, hβα, Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨hxα, _, hβ, hβα, Relation.ReflTransGen.refl⟩

/-- **Failure criterion for an elementary death.** For acyclic `V`, the pair `(α, σ)` closes a
gradient path iff some facet `β ≠ α` of `σ` has a `V`-path to `α`. -/
theorem not_isAcyclic_insert_iff (hV : IsAcyclic V) :
    ¬ IsAcyclic (insert (α, σ) V) ↔
      ∃ β, IsFacet β σ ∧ β ≠ α ∧ Relation.ReflTransGen (Step V) β α := by
  constructor
  · intro h
    unfold IsAcyclic at h
    push Not at h
    obtain ⟨γ, hγ⟩ := h
    rcases transGen_insert hγ with hγ | ⟨hγα, β, hβ, hβα, hβγ⟩
    · exact absurd hγ (hV γ)
    · exact ⟨β, hβ, hβα, hβγ.trans hγα⟩
  · rintro ⟨β, hβ, hβα, hpath⟩ hW
    obtain ⟨v, hv, he⟩ := hβ.exists_erase
    have hstep : Step (insert (α, σ) V) α β := ⟨σ, Finset.mem_insert_self _ _, v, hv, he, hβα⟩
    exact hW α (Relation.TransGen.head' hstep
      (Relation.ReflTransGen.mono (fun _ _ hs => Step.mono (Finset.subset_insert _ _) hs) _ _
        hpath))

end Paths

/-! ### The top incidence graph -/

/-- Adjacency in the top incidence graph `Γ_d(K)` with the edge `{τ, σ}` deleted: `x` and `y` are
simplices of `K`, one a facet of the other, the larger one with `d + 1` vertices, and
`{x, y} ≠ {τ, σ}`. -/
def TopIncidenceAvoiding (K : AbstractSimplicialComplex ι) (d : ℕ) (τ σ x y : Finset ι) : Prop :=
  x ∈ K.faces ∧ y ∈ K.faces ∧
    ((IsFacet x y ∧ y.card = d + 1) ∨ (IsFacet y x ∧ x.card = d + 1)) ∧
    ¬ ((x = τ ∧ y = σ) ∨ (x = σ ∧ y = τ))

/-- The incidence `(τ, σ)` is a **bridge** of the top incidence graph `Γ_d(K)`: deleting it
disconnects `σ` from `τ`. -/
def IsTopBridge (K : AbstractSimplicialComplex ι) (d : ℕ) (τ σ : Finset ι) : Prop :=
  ¬ Relation.ReflTransGen (TopIncidenceAvoiding K d τ σ) σ τ

section Attach

variable {K : AbstractSimplicialComplex ι} {σ : Finset ι} {hσ : σ.Nonempty}
  {hfaces : ∀ t ⊂ σ, t.Nonempty → t ∈ K.faces}

local notation "K'" => K.attach σ hσ hfaces

theorem mem_attach_faces {s : Finset ι} : s ∈ (K').faces ↔ s = σ ∨ s ∈ K.faces :=
  Finset.mem_insert

omit [LinearOrder ι] in
/-- No simplex of `K` contains `σ`. -/
theorem not_subset_of_mem (hσ : σ.Nonempty) (hσK : σ ∉ K.faces) {s : Finset ι}
    (hs : s ∈ K.faces) : ¬ σ ⊆ s :=
  fun h => hσK (K.down_closed hs h hσ)

/-- A gradient field on `K` is a gradient field on `K'`, in which `σ` is critical. -/
theorem isGradientField_attach_of (hσK : σ ∉ K.faces) {V : Finset (SimplexPair ι)}
    (hV : IsGradientField K V) : IsGradientField (K') V ∧ IsCritical (K') V σ := by
  refine ⟨⟨⟨fun p hp => ⟨Finset.mem_insert_of_mem (hV.1.fst_mem hp),
    Finset.mem_insert_of_mem (hV.1.snd_mem hp), hV.1.isFacet hp⟩, hV.1.2⟩, hV.2⟩,
    Finset.mem_insert_self _ _, fun p hp => ⟨fun h => hσK (h ▸ hV.1.fst_mem hp),
    fun h => hσK (h ▸ hV.1.snd_mem hp)⟩⟩

/-- A gradient field on `K'` in which `σ` is critical is a gradient field on `K`. -/
theorem isGradientField_of_attach {V : Finset (SimplexPair ι)} (hV : IsGradientField (K') V)
    (hc : IsCritical (K') V σ) : IsGradientField K V := by
  have hmem : ∀ s, s ∈ (K').faces → s ≠ σ → s ∈ K.faces := fun s hs hne =>
    (mem_attach_faces.mp hs).resolve_left hne
  refine ⟨⟨fun p hp => ⟨hmem _ (hV.1.fst_mem hp) (hc.2 p hp).1,
    hmem _ (hV.1.snd_mem hp) (hc.2 p hp).2, hV.1.isFacet hp⟩, hV.1.2⟩, hV.2⟩

/-- When `σ` is critical, `crit K' V = crit K V ∪ {σ}`. -/
theorem crit_attach_of_critical (hσK : σ ∉ K.faces) {V : Finset (SimplexPair ι)}
    (hV : IsGradientField K V) : crit (K') V = insert σ (crit K V) := by
  ext s
  rw [mem_crit, Finset.mem_insert, mem_crit]
  constructor
  · rintro ⟨hs, hall⟩
    rcases mem_attach_faces.mp hs with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨hs, hall⟩
  · rintro (rfl | ⟨hs, hall⟩)
    · exact (isGradientField_attach_of hσK hV).2
    · exact ⟨Finset.mem_insert_of_mem hs, hall⟩

/-- In a vector field on `K'`, `σ` is never the lower cell of a pair. -/
theorem fst_ne_of_attach (hσK : σ ∉ K.faces) {V : Finset (SimplexPair ι)}
    (hV : IsVectorField (K') V) {p : SimplexPair ι} (hp : p ∈ V) : p.1 ≠ σ := by
  intro h
  have hf := hV.isFacet hp
  rw [h] at hf
  rcases mem_attach_faces.mp (hV.snd_mem hp) with h2 | h2
  · exact hf.ne h2.symm
  · exact not_subset_of_mem hσ hσK h2 hf.subset

/-- The matching condition is preserved by adding a pair disjoint from all existing pairs. -/
theorem IsMatching.insert_of_disjoint {V : Finset (SimplexPair ι)} {q : SimplexPair ι}
    (hV : IsMatching V) (hq : ∀ p ∈ V, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    IsMatching (insert q V) := by
  intro p hp r hr h
  rcases Finset.mem_insert.mp hp with hpq | hpV <;> rcases Finset.mem_insert.mp hr with hrq | hrV
  · rw [hpq, hrq]
  · obtain ⟨h1, -, h3, h4⟩ := hq r hrV
    rw [hpq] at h
    rcases h with h | h | h
    · exact absurd h.symm h1
    · exact absurd h.symm h4
    · exact absurd h.symm h3
  · obtain ⟨h1, h2, -, h4⟩ := hq p hpV
    rw [hrq] at h
    rcases h with h | h | h
    · exact absurd h h1
    · exact absurd h h4
    · exact absurd h h2
  · exact hV p hpV r hrV h

/-- **A successful insertion is an elementary death** in `K'`. -/
theorem isElementaryBirthDeath_of_attach (hσK : σ ∉ K.faces) {V : Finset (SimplexPair ι)}
    (hV : IsGradientField K V) {v : ι} (hv : v ∈ σ) (hτ : σ.erase v ∈ crit K V)
    (hac : IsAcyclic (insert (σ.erase v, σ) V)) :
    IsElementaryBirthDeath (K') V (insert (σ.erase v, σ) V) (σ.erase v) σ := by
  have hτK : σ.erase v ∈ K.faces := (mem_crit.mp hτ).1
  have hVK' := (isGradientField_attach_of (hσ := hσ) (hfaces := hfaces) hσK hV).1
  have hnot : (σ.erase v, σ) ∉ V := fun h => hσK (hV.1.snd_mem h)
  refine ⟨hVK', ⟨⟨fun p hp => ?_, hV.1.2.insert_of_disjoint fun p hp => ?_⟩, hac⟩, hnot, rfl⟩
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨Finset.mem_insert_of_mem hτK, Finset.mem_insert_self _ _, isFacet_erase hv⟩
    · exact hVK'.1.1 p hp
  · have h1 := (mem_crit.mp hτ).2 p hp
    exact ⟨h1.1, fun h => hσK ((show p.1 = σ from h) ▸ hV.1.fst_mem hp), h1.2,
      fun h => hσK ((show p.2 = σ from h) ▸ hV.1.snd_mem hp)⟩

/-- After a successful insertion, `crit K' (V ∪ {(τ, σ)}) = crit K V \ {τ}`. -/
theorem crit_attach_insert (hσK : σ ∉ K.faces) (V : Finset (SimplexPair ι)) (τ : Finset ι) :
    crit (K') (insert (τ, σ) V) = (crit K V).erase τ := by
  ext s
  rw [mem_crit, Finset.mem_erase, mem_crit]
  constructor
  · rintro ⟨hs, hall⟩
    have hsτ := (hall _ (Finset.mem_insert_self _ _)).1
    have hsσ := (hall _ (Finset.mem_insert_self _ _)).2
    refine ⟨Ne.symm hsτ, (mem_attach_faces.mp hs).resolve_left (Ne.symm hsσ), fun p hp =>
      hall p (Finset.mem_insert_of_mem hp)⟩
  · rintro ⟨hsτ, hs, hall⟩
    refine ⟨Finset.mem_insert_of_mem hs, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨Ne.symm hsτ, fun h => hσK ((show σ = s from h) ▸ hs)⟩
    · exact hall p hp

/-- **Fieldwise classification identity.** Every gradient field on `K' = K ∪ {σ}` either leaves
`σ` critical or arises from a gradient field `V` on `K` with `τ = σ \ {v}` critical by the
elementary death `(τ, σ)`:
```
ME_{K'} = z_d ME_K + ∑_{v ∈ σ} ∑_{V} ∏_{s ∈ crit V \ {τ}} z_{dim s},
```
where `τ = σ \ {v}` and `V` runs over the fields with `τ` critical and `V ∪ {(τ,σ)}` acyclic.
-/
theorem attach_fieldwise (hσK : σ ∉ K.faces) :
    morseEnsemble (K') =
      X (dim σ) * morseEnsemble K + ∑ v ∈ σ, successfulDeaths K σ (σ.erase v) := by
  classical
  unfold morseEnsemble
  rw [← Finset.sum_filter_add_sum_filter_not (gradientFields (K'))
    (fun V => IsCritical (K') V σ)]
  congr 1
  · -- `σ` critical: these are exactly the gradient fields on `K`
    have hset : (gradientFields (K')).filter (fun V => IsCritical (K') V σ) = gradientFields K := by
      ext V
      rw [Finset.mem_filter, mem_gradientFields, mem_gradientFields]
      exact ⟨fun h => isGradientField_of_attach h.1 h.2,
        fun h => isGradientField_attach_of hσK h⟩
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hV' := mem_gradientFields.mp hV
    unfold fieldWeight
    rw [crit_attach_of_critical hσK hV', Finset.prod_insert]
    exact fun h => hσK (mem_crit.mp h).1
  · -- `σ` paired with a facet `σ \ {v}`
    unfold successfulDeaths
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun x _ => insert (σ.erase x.1, σ) x.2) ?_ ?_ ?_ ?_
    · -- lands in the fields with `σ` matched
      intro x hx
      obtain ⟨hv, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hV, hτ, hac⟩ := Finset.mem_filter.mp hx2
      have hV' := mem_gradientFields.mp hV
      have h := isElementaryBirthDeath_of_attach (hσ := hσ) (hfaces := hfaces) hσK hV' hv hτ hac
      rw [Finset.mem_filter, mem_gradientFields]
      exact ⟨h.gradient_upper, h.not_isCritical_σ⟩
    · -- injective
      intro x hx y hy hxy
      obtain ⟨hvx, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hvy, hy2⟩ := Finset.mem_sigma.mp hy
      have hVx := mem_gradientFields.mp (Finset.mem_filter.mp hx2).1
      have hVy := mem_gradientFields.mp (Finset.mem_filter.mp hy2).1
      have hmem : (σ.erase x.1, σ) ∈ insert (σ.erase y.1, σ) y.2 := by
        rw [← hxy]
        exact Finset.mem_insert_self _ _
      have hpair : (σ.erase x.1, σ) = (σ.erase y.1, σ) := by
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact absurd (hVy.1.snd_mem h) hσK
      have hv : x.1 = y.1 := eq_of_erase_eq hvx (Prod.mk.inj hpair).1
      have hnx : (σ.erase x.1, σ) ∉ x.2 := fun h => hσK (hVx.1.snd_mem h)
      have hny : (σ.erase y.1, σ) ∉ y.2 := fun h => hσK (hVy.1.snd_mem h)
      have h2 : x.2 = y.2 := by
        rw [← Finset.erase_insert hnx, ← Finset.erase_insert hny, hxy, hpair]
      exact Sigma.ext hv (heq_of_eq h2)
    · -- surjective
      intro W hW
      obtain ⟨hWg, hWc⟩ := Finset.mem_filter.mp hW
      have hW' := mem_gradientFields.mp hWg
      have hσmem : σ ∈ (K').faces := Finset.mem_insert_self _ _
      -- some pair contains `σ`, necessarily as its upper cell
      obtain ⟨p, hp, hpσ⟩ : ∃ p ∈ W, p.2 = σ := by
        by_contra hnone
        push Not at hnone
        exact hWc ⟨hσmem, fun p hp =>
          ⟨fst_ne_of_attach (hσ := hσ) hσK hW'.1 hp, hnone p hp⟩⟩
      obtain ⟨v, hv, hve⟩ := (hW'.1.isFacet hp).exists_erase
      rw [hpσ] at hve hv
      have hpeq : p = (σ.erase v, σ) := by rw [Prod.ext_iff]; exact ⟨hve.symm, hpσ⟩
      set V := W.erase p with hVdef
      have hVW : V ⊆ W := Finset.erase_subset p W
      have hVg' : IsGradientField (K') V := hW'.mono hVW
      -- `σ` is critical in `V`
      have hσc : IsCritical (K') V σ := by
        refine ⟨hσmem, fun r hr => ⟨fst_ne_of_attach (hσ := hσ) hσK hVg'.1 hr, fun hr2 => ?_⟩⟩
        have := hW'.1.2.eq_of_snd_eq (hVW hr) hp (hr2.trans hpσ.symm)
        exact (Finset.mem_erase.mp hr).1 this
      have hVg : IsGradientField K V := isGradientField_of_attach hVg' hσc
      have hτmem : σ.erase v ∈ K.faces := by
        have h1 : σ.erase v ∈ (K').faces := hve ▸ hW'.1.fst_mem hp
        exact (mem_attach_faces.mp h1).resolve_left (isFacet_erase hv).ne
      have hτc : σ.erase v ∈ crit K V := by
        refine mem_crit.mpr ⟨hτmem, fun r hr => ⟨fun h => ?_, fun h => ?_⟩⟩
        · have := hW'.1.2.eq_of_fst_eq (hVW hr) hp (h.trans hve)
          exact (Finset.mem_erase.mp hr).1 this
        · have := hW'.1.2.eq_of_fst_eq_snd hp (hVW hr) (hve.symm.trans h.symm)
          exact (Finset.mem_erase.mp hr).1 this.symm
      have hins : insert (σ.erase v, σ) V = W := by
        rw [← hpeq, hVdef, Finset.insert_erase hp]
      refine ⟨⟨v, V⟩, Finset.mem_sigma.mpr ⟨hv, Finset.mem_filter.mpr
        ⟨mem_gradientFields.mpr hVg, hτc, hins ▸ hW'.2⟩⟩, hins⟩
    · -- weights
      intro x _
      unfold fieldWeight
      rw [crit_attach_insert hσK]

/-- **Simplex attachment recurrence** [Zheng, Prop. 2.1]. For `K' = K ∪ {σ}` with `σ ∉ K` and all
proper faces of `σ` in `K`,
`ME_{K'} = z_d ME_K + ∑_{τ ⋖ σ} (ME_{Q_{σ,τ}} - F(K, σ, τ))`, the sum running over the facets
`τ = σ \ {v}` of `σ`. -/
theorem attach_recurrence (hσK : σ ∉ K.faces) :
    morseEnsemble (K') = X (dim σ) * morseEnsemble K +
      ∑ v ∈ σ, (residualEnsemble K (σ.erase v) - failedDeaths K σ (σ.erase v)) := by
  rw [attach_fieldwise hσK]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [residualEnsemble_eq K σ (σ.erase v)]
  ring

/-- A gradient path of `V` through `(d - 1)`-simplices of `K` is a walk in the top incidence
graph `Γ_d(K')` that avoids the new incidence `(τ, σ)`. -/
theorem reflTransGen_avoiding (hσK : σ ∉ K.faces) {V : Finset (SimplexPair ι)}
    (hV : IsVectorField K V) {d : ℕ} (τ : Finset ι) {x y : Finset ι} (hxd : x.card = d)
    (h : Relation.ReflTransGen (Step V) x y) :
    Relation.ReflTransGen (TopIncidenceAvoiding (K') d τ σ) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hxy hs ih =>
    obtain ⟨ρ, hρ, v, hv, he, -⟩ := hs
    have hyd : y.card = d := (card_eq_of_reflTransGen hV hxy).symm.trans hxd
    have hy : y ∈ K.faces := hV.fst_mem hρ
    have hρK : ρ ∈ K.faces := hV.snd_mem hρ
    have hfac : IsFacet y ρ := hV.isFacet hρ
    have hρd : ρ.card = d + 1 := by rw [hfac.2, hyd]
    have hzfac : IsFacet z ρ := by
      rw [← he]
      exact isFacet_erase hv
    have hypos := (K.nonempty_of_mem hy).card_pos
    have hz : z ∈ K.faces :=
      K.down_closed hρK hzfac.1 (Finset.card_pos.mp (by have := hzfac.2; omega))
    have hne : ∀ w ∈ K.faces, w ≠ σ := fun w hw h => hσK (h ▸ hw)
    refine (ih.tail ⟨Finset.mem_insert_of_mem hy, Finset.mem_insert_of_mem hρK,
      Or.inl ⟨hfac, hρd⟩, ?_⟩).tail ⟨Finset.mem_insert_of_mem hρK, Finset.mem_insert_of_mem hz,
      Or.inr ⟨hzfac, hρd⟩, ?_⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hne ρ hρK h
      · exact hne y hy h
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hne z hz h
      · exact hne ρ hρK h

/-- **Bridges never fail** [Zheng, Prop. 2.1, the "if" direction]. If the incidence `(τ, σ)` is a
bridge of the top incidence graph `Γ_d(K')`, `d = dim σ`, then the death `(τ, σ)` succeeds for
every gradient field of `K` with `τ` critical: `F(K, σ, τ) = 0`. -/
theorem failedDeaths_eq_zero_of_isTopBridge (hσK : σ ∉ K.faces) {τ : Finset ι}
    (hτ : IsFacet τ σ) (hbr : IsTopBridge (K') (dim σ) τ σ) : failedDeaths K σ τ = 0 := by
  classical
  unfold failedDeaths
  refine Finset.sum_eq_zero fun V hV => (hbr ?_).elim
  obtain ⟨hVg, hτc, hfail⟩ := Finset.mem_filter.mp hV
  have hV' := mem_gradientFields.mp hVg
  obtain ⟨β, hβ, hβτ, hpath⟩ := (not_isAcyclic_insert_iff hV'.2).mp hfail
  have hτpos := (K.nonempty_of_mem (mem_crit.mp hτc).1).card_pos
  have hτσ := hτ.2
  have hσcard : σ.card = dim σ + 1 := by
    unfold dim
    omega
  have hβcard : β.card = dim σ := by
    have := hβ.2
    omega
  have hβK : β ∈ K.faces := hfaces β (Finset.ssubset_iff_subset_ne.mpr ⟨hβ.1, hβ.ne⟩)
    (Finset.card_pos.mp (by omega))
  refine Relation.ReflTransGen.head ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hβK,
    Or.inr ⟨hβ, hσcard⟩, ?_⟩ (reflTransGen_avoiding hσK hV'.1 τ hβcard hpath)
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact hσK (h ▸ (mem_crit.mp hτc).1)
  · exact hβτ h

end Attach

end DiscreteMorse
