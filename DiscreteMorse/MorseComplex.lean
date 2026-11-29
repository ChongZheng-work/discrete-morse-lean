/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.Algebra.Cancellation
public import DiscreteMorse.DeathFormula
public import DiscreteMorse.SimplicialBoundary
public import Mathlib.Algebra.Group.Int.Units

/-!
# The Morse complex and the integral birth–death theorem

The Morse complex `C^V_*` of a gradient vector field `V` has the critical simplices as basis and
the Morse incidence numbers `n^V(x, y)` as differential.

## Main results

* `DiscreteMorse.morse_isDifferential` (**Forman**): `∂^V ∘ ∂^V = 0` for every gradient vector
  field `V`.

  *Proof via birth–death transitions.* Build `V` from the empty field by adding its pairs one at a
  time; each step is an elementary death. For `V = ∅` the Morse complex is the simplicial chain
  complex (`∂² = 0` by the sign rule). At each step the unit pivot theorem makes the new pair
  cancellable over `ℤ`, and the death formula identifies the new Morse complex with the algebraic
  cancellation of the old one, which is again a chain complex.

* `DiscreteMorse.IsElementaryBirthDeath.birth_death_equivalence` (**integral birth–death
  theorem**): for every elementary transition `V ⋖ V ∪ {(α̃, σ̃)}`, the corrected death and birth
  maps
  ```
  g(σ̃) = 0,  g(α̃) = -k⁻¹ r,  g = id otherwise;   h(δ) = δ - k⁻¹ a_δ σ̃;   s(α̃) = -k⁻¹ σ̃,
  ```
  with `k = n^V(σ̃, α̃) = [σ̃ : α̃] = ±1`, `r = ∂^V σ̃ - k α̃`, `a_δ = n^V(δ, α̃)`, are integral
  chain maps with `g ∘ h = id` and `h ∘ g - id = ∂s + s∂`.
-/

@[expose] public section

namespace DiscreteMorse

open Cancellation

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- The critical simplices of `V`: the basis of the Morse complex `C^V_*`. -/
def crit (K : AbstractSimplicialComplex ι) (V : Finset (SimplexPair ι)) : Finset (Finset ι) :=
  K.faces.filter (IsCritical K V)

theorem mem_crit {V : Finset (SimplexPair ι)} {s : Finset ι} : s ∈ crit K V ↔ IsCritical K V s := by
  unfold crit
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- For the empty field every simplex is critical. -/
theorem crit_empty : crit K ∅ = K.faces := by
  unfold crit
  exact Finset.filter_true_of_mem fun s hs => ⟨hs, fun p hp => absurd hp (Finset.notMem_empty p)⟩

namespace IsElementaryBirthDeath

variable {V W : Finset (SimplexPair ι)} {α σ : Finset ι}

/-- The cancelled pair `σ̃, α̃` of an elementary transition, as a pivot of the Morse complex of `V`:
its pivot is the unit `k = n^V(σ̃, α̃) = ±1`. -/
noncomputable def pivot (h : IsElementaryBirthDeath K V W α σ) :
    Pivot (crit K V) (morseCoeff V) where
  σ := σ
  α := α
  σ_mem := mem_crit.mpr h.isCritical_σ
  α_mem := mem_crit.mpr h.isCritical_α
  σ_ne_α := h.α_ne_σ.symm
  k := (Int.isUnit_iff.mpr h.pivot_eq_one_or_neg_one).unit
  d_σα := (Int.isUnit_iff.mpr h.pivot_eq_one_or_neg_one).unit_spec.symm
  d_σσ := morseCoeff_self h.gradient_lower.1 σ
  d_αα := morseCoeff_self h.gradient_lower.1 α

theorem pivot_k (h : IsElementaryBirthDeath K V W α σ) :
    (↑h.pivot.k : ℤ) = incidence σ α :=
  h.pivot.d_σα.symm.trans h.morseCoeff_eq_incidence

/-- Over `ℤ` the pivot is its own inverse: `k⁻¹ = k = [σ̃ : α̃]`. -/
theorem pivot_kinv (h : IsElementaryBirthDeath K V W α σ) :
    (↑h.pivot.k⁻¹ : ℤ) = incidence σ α := by
  have h1 := h.pivot.kinv_mul_k
  rw [h.pivot_k] at h1
  have h2 : incidence σ α * incidence σ α = 1 := by
    rcases incidence_eq_one_or_neg_one h.isFacet with e | e <;> rw [e] <;> rfl
  linear_combination (incidence σ α) * h1 - (↑h.pivot.k⁻¹ : ℤ) * h2

/-- The survivors of the cancellation are exactly the critical simplices of `W`. -/
theorem survivors_eq (h : IsElementaryBirthDeath K V W α σ) : h.pivot.survivors = crit K W := by
  ext τ
  rw [Pivot.mem_survivors, mem_crit, mem_crit]
  constructor
  · rintro ⟨hα, hσ, hc⟩
    exact (h.isCritical_iff hσ hα).mpr hc
  · intro hc
    have hα : τ ≠ α := fun e => h.not_isCritical_α (e ▸ hc)
    have hσ : τ ≠ σ := fun e => h.not_isCritical_σ (e ▸ hc)
    exact ⟨hα, hσ, (h.isCritical_iff hσ hα).mp hc⟩

/-- **The Morse complex of `W` is the cancellation of the Morse complex of `V`.** -/
theorem reducedDiff_eq (h : IsElementaryBirthDeath K V W α σ) (x : Finset ι) {y : Finset ι}
    (hy : y ∈ crit K W) : h.pivot.reducedDiff x y = morseCoeff W x y := by
  have hyα : y ≠ α := fun e => h.not_isCritical_α (e ▸ mem_crit.mp hy)
  unfold Pivot.reducedDiff
  rw [h.pivot_kinv, h.death_formula x hyα]
  rfl

end IsElementaryBirthDeath

/-- **Forman's theorem: the Morse complex is a chain complex.** For every gradient vector field
`V` on `K`, `∑_{y critical} n^V(x, y) n^V(y, z) = 0` for all critical `x, z`. The proof builds `V`
from the empty field by elementary deaths. -/
theorem morse_isDifferential {V : Finset (SimplexPair ι)} (hV : IsGradientField K V) :
    IsDifferential (crit K V) (morseCoeff V) := by
  induction V using Finset.induction_on with
  | empty =>
    intro x hx z _
    rw [crit_empty] at hx ⊢
    simp only [morseCoeff_empty]
    exact K.sum_incidence_mul_incidence hx z
  | insert q s hq ih =>
    have hs : IsGradientField K s := hV.mono (Finset.subset_insert q s)
    have h : IsElementaryBirthDeath K s (insert q s) q.1 q.2 := ⟨hs, hV, hq, rfl⟩
    have hred := h.pivot.reduced_isDifferential (ih hs)
    rw [h.survivors_eq] at hred
    intro x hx z hz
    refine Eq.trans (Finset.sum_congr rfl fun y hy => ?_) (hred x hx z hz)
    rw [h.reducedDiff_eq x hy, h.reducedDiff_eq y hz]

namespace IsElementaryBirthDeath

variable {V W : Finset (SimplexPair ι)} {α σ : Finset ι}

/-- The death map on `α̃`: `g(α̃) = -k⁻¹ r = -[σ̃ : α̃] ∑_y n^V(σ̃, y) y`. -/
theorem death_α_apply (h : IsElementaryBirthDeath K V W α σ) (y : Finset ι) :
    h.pivot.death α y = -(incidence σ α * morseCoeff V σ y) := by
  have := h.pivot.death_α y
  rw [h.pivot_kinv] at this
  exact this

/-- The birth map: `h(δ) = δ - k⁻¹ a_δ σ̃` with `a_δ = n^V(δ, α̃)` and `k⁻¹ = [σ̃ : α̃]`. -/
theorem birth_apply (h : IsElementaryBirthDeath K V W α σ) (x y : Finset ι) :
    h.pivot.birth x y =
      (if x = y then 1 else 0) - (if y = σ then morseCoeff V x α * incidence σ α else 0) := by
  unfold Pivot.birth
  rw [h.pivot_kinv]
  rfl

/-- The chain homotopy: `s(α̃) = -k⁻¹ σ̃ = -[σ̃ : α̃] σ̃`. -/
theorem homotopy_apply (h : IsElementaryBirthDeath K V W α σ) (x y : Finset ι) :
    h.pivot.homotopy x y = if x = α ∧ y = σ then -incidence σ α else 0 := by
  unfold Pivot.homotopy
  rw [h.pivot_kinv]
  rfl

/-- **Integral birth–death theorem.** For an elementary birth–death transition
`V ⋖ W = V ∪ {(α̃, σ̃)}`, the death map `g : C^V_* → C^W_*` and the birth map `h : C^W_* → C^V_*`
are chain maps over `ℤ`, `g ∘ h = id`, and `h ∘ g - id = ∂s + s∂`. In particular they are mutually
inverse chain homotopy equivalences and `C^W_*` is a strong deformation retract of `C^V_*`. -/
theorem birth_death_equivalence (h : IsElementaryBirthDeath K V W α σ) :
    -- `g` is a chain map
    (∀ x ∈ crit K V, ∀ z ∈ crit K W,
      ∑ y ∈ crit K V, morseCoeff V x y * h.pivot.death y z =
        ∑ y ∈ crit K W, h.pivot.death x y * morseCoeff W y z) ∧
    -- `h` is a chain map
    (∀ x ∈ crit K W, ∀ z ∈ crit K V,
      ∑ y ∈ crit K W, morseCoeff W x y * h.pivot.birth y z =
        ∑ y ∈ crit K V, h.pivot.birth x y * morseCoeff V y z) ∧
    -- `g ∘ h = id`
    (∀ x ∈ crit K W, ∀ z : Finset ι,
      ∑ y ∈ crit K V, h.pivot.birth x y * h.pivot.death y z = if x = z then 1 else 0) ∧
    -- `h ∘ g - id = ∂s + s∂`
    (∀ x ∈ crit K V, ∀ z ∈ crit K V,
      ∑ y ∈ crit K W, h.pivot.death x y * h.pivot.birth y z - (if x = z then 1 else 0) =
        ∑ y ∈ crit K V, h.pivot.homotopy x y * morseCoeff V y z +
          ∑ y ∈ crit K V, morseCoeff V x y * h.pivot.homotopy y z) := by
  have hd := morse_isDifferential h.gradient_lower
  have hS := h.survivors_eq
  refine ⟨fun x hx z hz => ?_, fun x hx z hz => ?_, fun x hx z => ?_, fun x hx z hz => ?_⟩
  · rw [← hS] at hz
    rw [h.pivot.death_chainMap hd hx hz, hS]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h.reducedDiff_eq y (hS ▸ hz)]
  · rw [← hS] at hx
    rw [← h.pivot.birth_chainMap hd hx hz, hS]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [h.reducedDiff_eq x hy]
  · rw [← hS] at hx
    exact h.pivot.death_comp_birth hx z
  · rw [← hS]
    exact h.pivot.birth_comp_death hd hx hz

end IsElementaryBirthDeath

end DiscreteMorse
