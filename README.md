# DiscreteMorse: discrete Morse theory and birth–death transitions in Lean 4

A Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of
discrete gradient vector fields on finite simplicial complexes, of **birth–death
transitions** between them, of **Morse homology** (as mathlib chain complexes), and of the
**Morse ensemble** attachment recurrence, following

* C. Zheng, *The connectedness homomorphism between discrete Morse complexes*,
  Topology Appl. **355** (2024), 109022. [doi:10.1016/j.topol.2024.109022](https://doi.org/10.1016/j.topol.2024.109022), [arXiv:2405.08653](https://arxiv.org/abs/2405.08653)
* C. Zheng, *Connecting discrete Morse functions via birth–death transitions*,
  Topology Appl. **375** (2025), 109594. [doi:10.1016/j.topol.2025.109594](https://doi.org/10.1016/j.topol.2025.109594), [arXiv:2508.15736](https://arxiv.org/abs/2508.15736)
* C. Zheng, *On the Morse ensemble recurrences of a simplicial complex*,
  (revised version of [arXiv:2605.24689](https://arxiv.org/abs/2605.24689))

Everything compiles with **no `sorry`, no `native_decide`, and no warnings**; all theorems
depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

**Morse homology computes simplicial homology, in mathlib.** The simplicial chain complex and
the Morse complex of a gradient vector field `V` are realised as `ℤ`-graded chain complexes of
free abelian groups in mathlib's sense, `ChainComplex (ModuleCat ℤ) ℤ`, graded by dimension. They
are homotopy equivalent (`DiscreteMorse.morseHomotopyEquiv`, a mathlib `HomotopyEquiv` whose
forward map is the canonical projection `π_V`), so their homology modules
(`HomologicalComplex.homology`) are isomorphic in every degree:

```lean
noncomputable def DiscreteMorse.morseHomologyIso (hV : IsGradientField K V) (n : ℤ) :
    (simplicialChainComplex K).homology n ≅ (morseChainComplex K hV).homology n

theorem DiscreteMorse.isZero_homology_of_no_critical (hV : IsGradientField K V)
    (h : ∀ s ∈ crit K V, sdim s ≠ n) :
    Limits.IsZero ((simplicialChainComplex K).homology n)
```

In particular, if `V` has no critical `n`-simplex then `H_n(K; ℤ) = 0`; for the edge this gives
`H_n([0,1]; ℤ) = 0` for `n ≠ 0` (`Examples.edge_homology_eq_zero`). The passage from the
chain-level theorem below is general (`Algebra/ChainComplex.lean`): a graded based complex
defines a mathlib chain complex (`BasedComplex.toChainComplex`), and a degree-zero homotopy
equivalence of based complexes defines a `HomotopyEquiv` (`BasedComplex.toHomotopyEquiv`). The
homotopy inverse and the homotopies are first replaced by their degree-zero and degree-one parts
(`BasedComplex.IsHomotopyEquivMap.graded`).

**The Morse ensemble attachment recurrence.** The Morse ensemble polynomial
`ME_K = ∑_V ∏_{s critical} z_{dim s} ∈ ℤ[z₀, z₁, …]` counts the gradient fields of `K` by their
critical simplices (`morseEnsemble`). Attach a simplex `σ ∉ K` whose proper faces lie in `K`. A
gradient field on `K' = K ∪ {σ}` leaves `σ` critical, or arises from a field of `K` with a facet
`τ` of `σ` critical by the elementary death `(τ, σ)`. This gives [Zheng, ME paper, Prop. 2.1]

$$\mathrm{ME}_{K'} = z_d\,\mathrm{ME}_K + \sum_{\tau \prec \sigma} \bigl(\mathrm{ME}_{Q_{\sigma,\tau}} - F(K, \sigma, \tau)\bigr)$$

(`DiscreteMorse.attach_recurrence`, with the fieldwise form `attach_fieldwise`), where
`ME_{Q_{σ,τ}}` counts the fields of `K` with `τ` critical, without the factor of `τ`
(`residualEnsemble`), and `F` counts those for which the death fails (`failedDeaths`).

* **Failure criterion.** For acyclic `V`, the death `(α, σ)` fails iff some facet `β ≠ α` of `σ`
  has a gradient path to `α` (`not_isAcyclic_insert_iff`).
* **Bridges never fail.** If `(τ, σ)` is a bridge of the top incidence graph `Γ_d(K')`, then
  `F(K, σ, τ) = 0` (`failedDeaths_eq_zero_of_isTopBridge`): a failed death gives a walk from
  `σ` to `τ` in `Γ_d(K')` avoiding `(τ, σ)`. This is one direction of the bridge criterion of
  Prop. 2.1.
* **Example.** Attaching `[0,1]` to two points gives `ME = z₀² z₁ + 2 z₀`
  (`Examples.morseEnsemble_edgeAttach`).

**The cycle-deletion recurrence** (main theorem of the ME paper, Thm. 2.4 and Prop. 2.7). Let `H = P(K) \ S`
be a vertex-deleted Hasse diagram; its acyclic matchings are the gradient fields of `K` avoiding
`S`, so `ME_H` is `restrictedEnsemble K S`. For an incidence `e = (τ, σ)` of the incidence graph
`Γ_d(H)` on ranks `d - 1, d`, let `F_H(e)` count the acyclic matchings of `H \ {σ, τ}` that become
cyclic when `e` is restored (`failedEnsemble`). If `Γ_d(H)` contains **no odd theta** (two vertices
joined by three internally disjoint paths, `HasOddTheta`), then

$$F_H(e) = \sum_{C \ni e} \mathrm{ME}_{H \setminus V(C)},$$

the sum running over the simple cycles of `Γ_d(H)` through `e` (`failedEnsemble_eq_sum_cycles`),
and for a top-rank vertex `σ`

$$\mathrm{ME}_H = z_d\,\mathrm{ME}_{H\setminus\sigma} + \sum_{\tau\sim\sigma}\mathrm{ME}_{H\setminus\{\sigma,\tau\}} - \sum_{\tau\sim\sigma}\sum_{C\ni(\tau,\sigma)}\mathrm{ME}_{H\setminus V(C)}$$

(`cycle_deletion_recurrence`; the double sum counts each cycle through `σ` twice, once for each of
its two edges at `σ`, which is the term `-2 ∑_{C ∋ σ}` of the paper).

```lean
theorem DiscreteMorse.failedEnsemble_eq_sum_cycles (hT : ¬ HasOddTheta K S d)
    (he : IsTopPair K S d (τ, σ)) :
    failedEnsemble K S σ τ =
      ∑ L ∈ cyclePaths K S d σ τ, restrictedEnsemble K (S ∪ cycleVertices σ τ L)
```

*Proof.* The map `(C, A) ↦ A ∪ (D_C \ {e})` is a weight-preserving bijection onto the failed
matchings; `D_C` is the alternating perfect matching of `C` containing `e`. Both halves come down to
the formal version of the paper's Lemma 2.3 (`hasOddTheta_of_departure`). If a directed walk leaves
a directed cycle at a top simplex and returns at a facet, then the walk segment and the two arcs of
the cycle form an odd theta. That gives `A ∪ (D_C \ {e})` acyclic (`isAcyclic_union`), and it gives
uniqueness of the cycle closed by `e` (`cyclePath_unique`).

The hypothesis holds whenever every facet lies in at most two top simplices, e.g. for pseudomanifolds
(`not_hasOddTheta_of_cofaces`), and always for graphs (`not_hasOddTheta_one`,
`cycle_deletion_recurrence_one`). Prop. 2.1 is also proved for vertex-deleted diagrams
(`restrictedEnsemble_eq_attach`).

The hypothesis is also necessary (Prop. 2.7, `not_hasOddTheta_of_cycleCorrection`), so the
cycle correction holds at every incidence **if and only if** `Γ_d(H)` has no odd theta:

```lean
theorem DiscreteMorse.cycleCorrection_iff :
    (∀ σ τ, IsTopPair K S d (τ, σ) → failedEnsemble K S σ τ =
      ∑ L ∈ cyclePaths K S d σ τ, restrictedEnsemble K (S ∪ cycleVertices σ τ L)) ↔
      ¬ HasOddTheta K S d
```

*Proof of necessity.* At `z = 1` the two sides count failed matchings and pairs `(C, A)`. Choosing
a cycle closed by `e` in each failed matching gives an injection from the first set into the second
(`chooseCycle`). An odd theta gives two cycles through the same incidence that share one arm
(`exists_two_cycles`). From them we get a pair `(C, A)` outside the image: either `A ∪ (D_C \ {e})`
is cyclic, or it is a failed matching that both cycles close. This argument needs no minimal
theta.

**Forman's theorem at the chain level, over ℤ.** For every gradient vector field `V` on `K`,
the simplicial chain complex `C_*(K)` and the Morse complex `C^V_*` are chain homotopy
equivalent over `ℤ` (`DiscreteMorse.morse_homotopyEquiv`); hence so are the Morse complexes of
any two gradient vector fields (`morse_homotopyEquiv_of_gradient`).

```lean
theorem DiscreteMorse.morse_homotopyEquiv (hV : IsGradientField K V) :
    (simplicialChains K).HomotopyEquiv (morseComplex K V)
```

*Proof.* Build `V` from the empty field by elementary deaths `∅ ⋖ ⋯ ⋖ V`. Each one is a chain
homotopy equivalence over `ℤ`, realised by the corrected death and birth maps (integral
birth–death theorem below), and chain homotopy equivalences compose
(`BasedComplex.HomotopyEquiv.trans`). The homology statement above is deduced from this.

**Monodromy of birth–death transitions.** A walk `U ⇝ V` in the transition graph of the
Chari–Joswig complex `𝓜(K)` composes the corrected death maps `g` and birth maps `h` into a path
map `C^U_* → C^V_*`. Path maps only depend on the endpoints up to chain homotopy over `ℤ`
(`Walk.map_homotopic`); in particular **every loop has monodromy chain homotopic to the
identity** (`Walk.monodromy_homotopic`). Strictly, monodromy can be nontrivial: the backtracking
loop `∅ → {(v₀, e)} → ∅` on an edge sends `v₀ ↦ v₁` (`Examples.edgeLoop_map_ne_idMat`,
`Examples.edgeLoop_homotopic`).

```lean
theorem DiscreteMorse.Walk.monodromy_homotopic (w : Walk K V V) (hV : IsGradientField K V) :
    (morseComplex K V).Homotopic (morseComplex K V) w.map idMat
```

*Proof.* The canonical projection `π_V : C_*(K) → C^V_*`, `π_V(c) = ∑_α P_V(c, α) α` (stable
gradient-path weights), satisfies the strict **coherence** `g ∘ π_V = π_{V ∪ p}` for every
elementary death (`IsElementaryBirthDeath.proj_coherence`); this is the path decomposition behind
the death formula. Hence `π_V` is a chain homotopy equivalence (`proj_isHomotopyEquivMap`), and
for every walk `(path map) ∘ π_U ≃ π_V` (`Walk.coherent`): deaths use coherence, births use
`h ∘ g ≃ id`. Composing with a homotopy inverse of `π_U` gives the result.

**`∂^V ∘ ∂^V = 0`, proved through birth–death transitions.** For every gradient vector field
`V` on `K`, the Morse complex is a chain complex: `∂^V ∘ ∂^V = 0`
(`DiscreteMorse.morse_isDifferential`).

```lean
theorem DiscreteMorse.morse_isDifferential (hV : IsGradientField K V) :
    Cancellation.IsDifferential (crit K V) (morseCoeff V)
```

*Proof.* Build `V` from the empty field by adding its pairs one at a time; every step is an
elementary death. For the empty field the Morse complex is the simplicial chain complex, and
`∂² = 0` by the sign rule. At each step the **unit pivot** makes the new pair cancellable over
`ℤ`, and the **death formula** identifies the new Morse complex with the algebraic cancellation
(Schur complement) of the old one, which is again a chain complex.

**Death formula.** For an elementary transition `V ⋖ W = V ∪ {(α̃, σ̃)}` and every `y ≠ α̃`,

$$n^{W}(x, y) = n^V(x, y) - n^V(x, \tilde\alpha)\,[\tilde\sigma : \tilde\alpha]\, n^V(\tilde\sigma, y)$$

(`IsElementaryBirthDeath.death_formula`). It is proved by showing that
`P(β, y) + T(y) · P(β, α̃)` solves the flow equation of `W` (every `W`-path meets the new pair at
most once) and using uniqueness of solutions for acyclic fields.

**Integral birth–death theorem.** For every elementary transition, the corrected maps

$$g(\tilde\sigma) = 0,\quad g(\tilde\alpha) = -k^{-1} r,\qquad h(\delta) = \delta - k^{-1} a_\delta\,\tilde\sigma,\qquad s(\tilde\alpha) = -k^{-1}\tilde\sigma,$$

with `k = n^V(σ̃, α̃) = ±1`, `∂^V σ̃ = k α̃ + r`, `a_δ = n^V(δ, α̃)`, are chain maps over `ℤ` with
`g ∘ h = id` and `h ∘ g - id = ∂s + s∂` (`IsElementaryBirthDeath.birth_death_equivalence`).
The algebra is the cancellation lemma `Cancellation.Pivot` (any commutative ring, unit pivot).
On the edge `[v₀, v₁]` with the pair `(v₀, e)` one gets `g(v₀) = v₁`, so `h ∘ g ≠ id` strictly
(`Examples.edge_death_v₀`).

**Unit pivot.** Let `V` be a gradient vector field on `K` and `(α, σ)` a codimension-one pair
with `(α, σ) ∉ V` such that `V' = V ∪ {(α, σ)}` is again a gradient vector field. Then the Morse
incidence number equals the simplicial incidence number, and it is a unit:

$$n^V(\sigma, \alpha) = [\sigma : \alpha] = \pm 1 .$$

*Proof idea.* The direct incidence `α ⋖ σ` is a length-zero gradient path. Any other `V`-path
from a facet `β ≠ α` of `σ` to `α`, preceded by the step `α ↦ σ ↘ β` through the new pair,
would be a nontrivial closed `V'`-path.

```lean
theorem DiscreteMorse.unit_pivot
    (hV : IsGradientField K V) (hV' : IsGradientField K (insert (α, σ) V))
    (hnot : (α, σ) ∉ V) :
    morseCoeff V σ α = incidence σ α ∧ (incidence σ α = 1 ∨ incidence σ α = -1)
```

**Connectivity.** Any two gradient vector fields on `K` are joined by a finite sequence of
elementary birth–death transitions passing through the empty field
(`DiscreteMorse.connected_by_elementary_transitions`). Because every elementary transition is a
birth–death transition in the sense of the papers, this is the gradient-field form of
[Zheng 2025, Thm. 4.6].

**The acyclicity hypothesis is needed.** On the boundary of a triangle, for
`V = {({1},{1,2}), ({2},{0,2})}` the gradient path `{1} ↦ {1,2} ↘ {2} ↦ {0,2} ↘ {0}` cancels
the direct incidence, so `n^V({0,1},{0}) = 0`. The unit pivot theorem then *proves* that
`V ∪ {({0},{0,1})}` is not acyclic (`DiscreteMorse.Examples.V₃_insert_not_acyclic`).

## Definitions

| Mathematics | Lean |
|---|---|
| finite abstract simplicial complex `K` | `AbstractSimplicialComplex ι` |
| `α ⋖ σ` (codimension-one face) | `IsFacet α σ` |
| oriented incidence `[σ : α]` | `incidence σ α` |
| discrete vector field (matching of codim-1 pairs) | `IsVectorField K V` |
| one step `β ↦ τ ↘ β'` of a `V`-path | `Step V β β'` |
| no nontrivial closed `V`-path | `IsAcyclic V` |
| gradient vector field (acyclic matching) | `IsGradientField K V` |
| critical simplex | `IsCritical K V s` |
| weighted count of `V`-paths `β ⇝ α` | `pathWeight V n β α` |
| Morse incidence `n^V(σ, α)` | `morseCoeff V σ α` |
| critical simplices (basis of `C^V_*`) | `crit K V` |
| `∂ ∘ ∂ = 0` on a based free complex | `Cancellation.IsDifferential B d` |
| cancellable pair with unit pivot; `d⁻`, `g`, `h`, `s` | `Cancellation.Pivot`, `.reducedDiff`, `.death`, `.birth`, `.homotopy` |
| based complex; chain map; homotopy; homotopy equivalence | `BasedComplex`, `.IsChainMap`, `.Homotopic`, `.HomotopyEquiv` |
| `C_*(K)` and `C^V_*` over `ℤ` | `simplicialChains K`, `morseComplex K V` |
| canonical projection `π_V : C_*(K) → C^V_*` | `proj V` |
| walk of elementary transitions in `𝓜(K)`; its path map | `Walk K U V`, `Walk.map` |
| elementary birth–death transition `V ⋖ V ∪ {(α,σ)}` | `IsElementaryBirthDeath K V W α σ` |
| birth–death transition: `Crit(V₂) = Crit(V₁) ⊔ {σ, α}` | `IsBirthDeath K V₁ V₂ σ α` |
| `C_*(K)`, `C^V_*` as mathlib chain complexes, graded by `dim` | `simplicialChainComplex K`, `morseChainComplex K hV` |
| graded based complex → `ChainComplex (ModuleCat R) ℤ` | `BasedComplex.toChainComplex` |
| finite set `𝒜(K)` of gradient fields | `gradientFields K` |
| Morse ensemble polynomial `ME_K` | `morseEnsemble K` |
| `K' = K ∪ {σ}` | `K.attach σ hσ hfaces` |
| `ME_{Q_{σ,τ}}`, `F(K, σ, τ)` | `residualEnsemble K τ`, `failedDeaths K σ τ` |
| `(τ, σ)` is a bridge of `Γ_d(K)` | `IsTopBridge K d τ σ` |
| `ME_H` for `H = P(K) \ S`; `F_H(e)` | `restrictedEnsemble K S`, `failedEnsemble K S σ τ` |
| adjacency in `Γ_d(P(K) \ S)`; odd theta | `TopAdj K S d`, `HasOddTheta K S d` |
| simple cycle of `Γ_d` through `e`, as its pairs `D_C \ {e}`; `V(C)` | `IsCyclePath K S d σ τ L`, `cycleVertices σ τ L` |

Elementary vs. general transitions:

* An **elementary birth–death transition** is a cover relation `V ⋖ V ∪ {(α, σ)}` in the face
  poset of the Chari–Joswig complex `𝓜(K)`: `V → V ∪ {(α,σ)}` is an elementary death and the
  reverse is an elementary birth.
* A **birth–death transition** (as in the 2024/2025 papers) only asks that the critical sets differ
  by one pair, `Crit(V₂) = Crit(V₁) ⊔ {σ, α}` with `dim σ = dim α + 1`. Its pivot
  `k = n^{V₂}(σ, α)` can then be any integer, which is where `1/k` (and `ℚ`) enters.
  `IsElementaryBirthDeath.isBirthDeath` shows that elementary transitions are birth–death
  transitions; for them `k = ±1` (unit pivot), so everything is defined over `ℤ`.

## Design notes

* **Simplices are `Finset`s of vertices.** Orientation signs use a linear order on the vertex
  type: `[σ : σ \ {v}] = (-1)^i` where `i` is the position of `v`, so `∂[v₀,v₁] = v₁ - v₀`.
  `incidence` is a finite sum, so it is computable and needs no choice.
* **Gradient paths as a relation.** Nontrivial closed `V`-paths are exactly
  `Relation.TransGen (Step V) β β`, which keeps Forman's definition of acyclicity and lets us use
  mathlib's API for transitive closures.
* **Morse incidence numbers by the flow recursion.** `pathWeight V n β α` counts weighted
  `V`-paths with at most `n` steps (recursion on `n`); `morseCoeff` uses `n = #V`. For acyclic `V`
  the number of pairs reachable from `β` is a potential that drops along every step, which proves
  that the weights are constant for `n ≥ #V` (`pathWeight_stable`) and are the unique solution of
  the flow equation (`pathWeight_card_eq_of_fixpoint`).
* **Decidable certificates for examples.** `AbstractSimplicialComplex.ofDecidable` and
  `isAcyclic_of_potential` (a function that decreases along every step certifies acyclicity)
  reduce concrete checks to finite statements proved by `decide`.

## Layout

```
DiscreteMorse/
  SimplicialComplex.lean    -- complexes, facets, orientation signs, incidence numbers
  SimplicialBoundary.lean   -- the sign rule and ∂² = 0 for simplicial chains
  GradientField.lean        -- vector fields, V-paths, acyclicity, critical simplices
  MorseBoundary.lean        -- path weights, Morse incidence numbers, path extraction
  Flow.lean                 -- flow equation, potentials, stabilisation, uniqueness, grading
  BirthDeath.lean           -- elementary / general birth–death transitions, unit pivot
  DeathFormula.lean         -- Morse boundary after an elementary death (Schur complement)
  Algebra/Cancellation.lean -- algebraic cancellation with a unit pivot: d⁻, g, h, s
  Algebra/ChainHomotopy.lean -- based complexes, chain homotopy equivalence (refl/symm/trans)
  Algebra/Graded.lean       -- degree-zero inverses and degree-one homotopies
  Algebra/ChainComplex.lean -- graded based complexes as mathlib chain complexes; HomotopyEquiv
  MorseComplex.lean         -- Forman's ∂^V ∘ ∂^V = 0; integral birth–death theorem
  MorseHomology.lean        -- Forman's theorem: C_*(K) ≃ C^V_* over ℤ; π_V and coherence
  Homology.lean             -- H_n(K; ℤ) ≅ H_n(C^V_*) in mathlib; vanishing
  MorseEnsemble.lean        -- ME_K, simplex attachment recurrence, failed deaths and bridges
  OddTheta.lean             -- odd thetas in Γ_d; leaving and re-entering a directed cycle (Lemma 2.3)
  CycleDeletion.lean        -- the cycle correction F_H(e) = ∑ ME_{H∖V(C)} and recurrence (3)
  Sharpness.lean            -- the converse (Prop. 2.7): the correction forces no odd theta
  Monodromy.lean            -- walks in 𝓜(K), path maps, homotopy triviality of monodromy
  Connectivity.lean         -- connectivity through the empty field
  Examples.lean             -- the edge and the triangle boundary; ME and homology of the edge
```

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean `v4.36.0`) and the mathlib
version are pinned in `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get   # download prebuilt mathlib (recommended)
lake build
```

## Roadmap

1. General birth–death transitions with pivot `|k| > 1` over `ℚ` (the cancellation lemma already
   allows any unit pivot).
2. The converse of the bridge criterion of Prop. 2.1 (a non-bridge incidence has a failed death).
3. The monodromy monoid: noncommuting and non-idempotent strict monodromies.

## References

* R. Forman, *Morse theory for cell complexes*, Adv. Math. **134** (1998), 90–145.
* M. K. Chari, *On discrete Morse functions and combinatorial decompositions*, Discrete Math.
  **217** (2000), 101–113.
* M. K. Chari, M. Joswig, *Complexes of discrete Morse functions*, Discrete Math. **302** (2005),
  39–51.

## Author

Chong Zheng.

## License

Apache 2.0 (the same license as mathlib). See `LICENSE`.
