# DiscreteMorse: birth–death transitions in Lean 4

A Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of
discrete gradient vector fields on finite simplicial complexes and of **birth–death
transitions** between them, following

* C. Zheng, *The connectedness homomorphism between discrete Morse complexes*,
  Topology Appl. **355** (2024), 109022. [doi:10.1016/j.topol.2024.109022](https://doi.org/10.1016/j.topol.2024.109022), [arXiv:2405.08653](https://arxiv.org/abs/2405.08653)
* C. Zheng, *Connecting discrete Morse functions via birth–death transitions*,
  Topology Appl. **375** (2025), 109594. [doi:10.1016/j.topol.2025.109594](https://doi.org/10.1016/j.topol.2025.109594), [arXiv:2508.15736](https://arxiv.org/abs/2508.15736)

Everything compiles with **no `sorry`, no `native_decide`, and no warnings**; all theorems
depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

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
| elementary birth–death transition `V ⋖ V ∪ {(α,σ)}` | `IsElementaryBirthDeath K V W α σ` |
| birth–death transition: `Crit(V₂) = Crit(V₁) ⊔ {σ, α}` | `IsBirthDeath K V₁ V₂ σ α` |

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
  `V`-paths with at most `n` steps (recursion on `n`). For acyclic `V` a path uses each pair at
  most once, so `morseCoeff` uses `n = #V`. The theorems here hold for **every** `n`, so they do
  not depend on this choice. (Proving that the count is stable for `n ≥ #V` is on the roadmap.)
* **Decidable certificates for examples.** `AbstractSimplicialComplex.ofDecidable` and
  `isAcyclic_of_potential` (a function that decreases along every step certifies acyclicity)
  reduce concrete checks to finite statements proved by `decide`.

## Layout

```
DiscreteMorse/
  SimplicialComplex.lean  -- complexes, facets, orientation signs, incidence numbers
  GradientField.lean      -- vector fields, V-paths, acyclicity, critical simplices
  MorseBoundary.lean      -- path weights, Morse incidence numbers, path extraction
  BirthDeath.lean         -- elementary / general birth–death transitions, unit pivot
  Connectivity.lean       -- connectivity through the empty field
  Examples.lean           -- the edge and the triangle boundary, checked by `decide`
```

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean `v4.36.0`) and the mathlib
version are pinned in `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get   # download prebuilt mathlib (recommended)
lake build
```

## Roadmap

1. Stabilisation of `pathWeight` for acyclic `V` and equivalence with the explicit sum over
   gradient paths.
2. The Morse chain complex: `∂^V ∘ ∂^V = 0` and the corrected birth/death maps
   `g(α̃) = -r/k`, `h(δ) = δ - (a_δ/k) σ̃` with chain homotopy `s(α̃) = -σ̃/k`
   (`gh = id`, `hg - id = ∂s + s∂`), first as an algebraic cancellation lemma for based chain
   complexes, then for elementary transitions over `ℤ`.
3. Strict monodromy of loops of elementary transitions in `𝓜(K)`.

## References

* R. Forman, *Morse theory for cell complexes*, Adv. Math. **134** (1998), 90–145.
* M. K. Chari, *On discrete Morse functions and combinatorial decompositions*, Discrete Math.
  **217** (2000), 101–113.
* M. K. Chari, M. Joswig, *Complexes of discrete Morse functions*, Discrete Math. **302** (2005),
  39–51.

## Author

Chong Zheng (Shibaura Institute of Technology).

## License

Apache 2.0 (the same license as mathlib). See `LICENSE`.
