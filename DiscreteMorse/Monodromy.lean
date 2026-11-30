/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.MorseHomology

/-!
# Monodromy of birth–death transitions

A *walk* `U ⇝ V` in the transition graph of the Chari–Joswig complex `𝓜(K)` is a sequence of
elementary birth–death transitions, each traversed in either direction. Its *path map*
`C^U_* → C^V_*` composes the corrected death maps `g` (for deaths) and birth maps `h` (for births).

## Main results

* `DiscreteMorse.Walk.coherent` : for every walk `w : U ⇝ V`, the path map is a chain map and
  `π_V ≃ (path map) ∘ π_U` as maps `C_*(K) → C^V_*`, where `π` is the canonical projection.
  Deaths are handled by the strict coherence `g ∘ π_V = π_{V ∪ p}`; births by `h ∘ g ≃ id`.
* `DiscreteMorse.Walk.map_homotopic` : path maps only depend on the endpoints, up to chain
  homotopy over `ℤ`.
* `DiscreteMorse.Walk.monodromy_homotopic` : **every loop has monodromy chain homotopic to the
  identity over `ℤ`.**

At the strict chain level monodromy can be nontrivial: see `Examples.edgeLoop_map`, where the
backtracking loop `∅ → {({0}, [0,1])} → ∅` on an edge sends `v₀ ↦ v₁`.
-/

@[expose] public section

namespace DiscreteMorse

open Cancellation Cancellation.BasedComplex

universe u

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- A walk in the transition graph of `𝓜(K)`: elementary deaths `V → V ∪ {p}` and elementary
births `V ∪ {p} → V`. -/
inductive Walk (K : AbstractSimplicialComplex ι) :
    Finset (SimplexPair ι) → Finset (SimplexPair ι) → Type u
  /-- The empty walk at `V`. -/
  | nil (V : Finset (SimplexPair ι)) : Walk K V V
  /-- Extend a walk by an elementary death `V ⋖ W`. -/
  | death {U V W : Finset (SimplexPair ι)} {α σ : Finset ι} (w : Walk K U V)
      (h : IsElementaryBirthDeath K V W α σ) : Walk K U W
  /-- Extend a walk by an elementary birth `W → V` (the reverse of `V ⋖ W`). -/
  | birth {U V W : Finset (SimplexPair ι)} {α σ : Finset ι} (w : Walk K U W)
      (h : IsElementaryBirthDeath K V W α σ) : Walk K U V

/-- The path map `C^U_* → C^V_*` of a walk: the composite of the corrected death and birth maps
along it. -/
noncomputable def Walk.map : {U V : Finset (SimplexPair ι)} → Walk K U V → Finset ι → Finset ι → ℤ
  | _, _, .nil _ => idMat
  | _, _, .death (V := V) w h => BasedComplex.comp (crit K V) w.map h.pivot.death
  | _, _, .birth (W := W) w h => BasedComplex.comp (crit K W) w.map h.pivot.birth

theorem Walk.map_nil (V : Finset (SimplexPair ι)) : (Walk.nil (K := K) V).map = idMat := by
  rw [Walk.map]

theorem Walk.map_death {U V W : Finset (SimplexPair ι)} {α σ : Finset ι} (w : Walk K U V)
    (h : IsElementaryBirthDeath K V W α σ) :
    (w.death h).map = BasedComplex.comp (crit K V) w.map h.pivot.death := by
  rw [Walk.map]

theorem Walk.map_birth {U V W : Finset (SimplexPair ι)} {α σ : Finset ι} (w : Walk K U W)
    (h : IsElementaryBirthDeath K V W α σ) :
    (w.birth h).map = BasedComplex.comp (crit K W) w.map h.pivot.birth := by
  rw [Walk.map]

/-- **Coherence of path maps.** The path map of a walk `U ⇝ V` is a chain map, and composing the
canonical projection `π_U` with it gives `π_V` up to chain homotopy over `ℤ`. -/
theorem Walk.coherent : ∀ {U V : Finset (SimplexPair ι)} (w : Walk K U V),
    IsGradientField K U →
      IsChainMap (morseComplex K U) (morseComplex K V) w.map ∧
        Homotopic (simplicialChains K) (morseComplex K V)
          (BasedComplex.comp (crit K U) (proj U) w.map) (proj V)
  | _, _, .nil V, _ => by
    rw [Walk.map_nil]
    exact ⟨isChainMap_idMat _,
      (Homotopic.refl _).congr (fun x _ z hz => comp_idMat_right hz _ x) (fun _ _ _ _ => rfl)⟩
  | _, _, .death (V := V) (W := W) w h, hU => by
    rw [Walk.map_death]
    obtain ⟨hw, hcoh⟩ := w.coherent hU
    obtain ⟨hg, -⟩ := h.isHomotopyEquivMap_death
    exact ⟨hw.comp hg, (hcoh.comp_right hg).congr
      (fun x _ z _ => (comp_assoc _ _ _ _ _ x z).symm)
      (fun x _ z hz => (h.proj_coherence x hz).symm)⟩
  | _, _, .birth (V := V) (W := W) w h, hU => by
    rw [Walk.map_birth]
    obtain ⟨hw, hcoh⟩ := w.coherent hU
    obtain ⟨-, hb, -, h4⟩ := h.birth_death_equivalence
    have hb' : IsChainMap (morseComplex K W) (morseComplex K V) h.pivot.birth := hb
    have hgh : Homotopic (morseComplex K V) (morseComplex K V)
        (BasedComplex.comp (crit K W) h.pivot.death h.pivot.birth) idMat := ⟨h.pivot.homotopy, h4⟩
    have hπ : IsChainMap (simplicialChains K) (morseComplex K V) (proj V) :=
      (proj_isHomotopyEquivMap h.gradient_lower).1
    refine ⟨hw.comp hb', ?_⟩
    -- `π_U ≫ w ≫ h ≃ π_W ≫ h = π_V ≫ g ≫ h ≃ π_V`
    have A := hcoh.comp_right hb'
    have B := hgh.comp_left hπ
    refine (A.congr (fun x _ z _ => (comp_assoc _ _ _ _ _ x z).symm) (fun x _ z _ => ?_)).trans
      (B.congr (fun _ _ _ _ => rfl) (fun x _ z hz => (comp_idMat_right hz _ x).symm))
    show BasedComplex.comp (crit K V) (proj V)
        (BasedComplex.comp (crit K W) h.pivot.death h.pivot.birth) x z =
      BasedComplex.comp (crit K W) (proj W) h.pivot.birth x z
    rw [← comp_assoc (crit K V) (crit K W) (proj V) h.pivot.death h.pivot.birth x z]
    exact Finset.sum_congr rfl fun y hy => by rw [h.proj_coherence x hy]

/-- **Path maps only depend on the endpoints**, up to chain homotopy over `ℤ`. -/
theorem Walk.map_homotopic {U V : Finset (SimplexPair ι)} (w₁ w₂ : Walk K U V)
    (hU : IsGradientField K U) :
    Homotopic (morseComplex K U) (morseComplex K V) w₁.map w₂.map := by
  obtain ⟨-, G, hG, -, hGπ⟩ := proj_isHomotopyEquivMap hU
  -- every path map is homotopic to `G ≫ π_V`, where `G` is a homotopy inverse of `π_U`
  have key : ∀ w : Walk K U V, Homotopic (morseComplex K U) (morseComplex K V) w.map
      (BasedComplex.comp K.faces G (proj V)) := by
    intro w
    obtain ⟨hw, hcoh⟩ := w.coherent hU
    have s1 := ((hGπ.comp_right hw).symm).congr
      (fun x hx z _ => (comp_idMat_left hx w.map z).symm) (fun _ _ _ _ => rfl)
    have s2 := (hcoh.comp_left hG).congr
      (fun x _ z _ => comp_assoc K.faces (crit K U) G (proj U) w.map x z) (fun _ _ _ _ => rfl)
    exact s1.trans s2
  exact (key w₁).trans (key w₂).symm

/-- **Monodromy is homotopically trivial.** The path map of every loop of elementary birth–death
transitions is chain homotopic to the identity over `ℤ`. -/
theorem Walk.monodromy_homotopic {V : Finset (SimplexPair ι)} (w : Walk K V V)
    (hV : IsGradientField K V) :
    Homotopic (morseComplex K V) (morseComplex K V) w.map idMat := by
  have h := w.map_homotopic (.nil V) hV
  rwa [Walk.map_nil] at h

end DiscreteMorse
