/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.SimplicialComplex
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

/-!
# The simplicial boundary squares to zero

For a simplex `x` and vertices `v ≠ w` of `x`, deleting `v` then `w` and deleting `w` then `v`
give the same codimension-two face with opposite signs:
`ε(x, v) · ε(x \ v, w) = -ε(x, w) · ε(x \ w, v)`. Summing over ordered pairs gives `∂ ∘ ∂ = 0`.

## Main results

* `DiscreteMorse.orientationSign_mul_erase` : the sign identity above.
* `DiscreteMorse.sum_orientationSign_mul_incidence_erase` : `∑_{v ∈ x} ε(x,v) [x \ v : z] = 0`.
* `DiscreteMorse.AbstractSimplicialComplex.sum_incidence_mul_incidence` :
  `∑_{y ∈ K} [x : y] [y : z] = 0` for every simplex `x` of `K`.
-/

@[expose] public section

namespace DiscreteMorse

variable {ι : Type*} [LinearOrder ι]

/-- Deleting `v` from `x` lowers the number of vertices below `w` by one exactly when `v < w`. -/
theorem card_filter_lt_erase (x : Finset ι) {v : ι} (w : ι) (hv : v ∈ x) :
    ((x.erase v).filter (· < w)).card + (if v < w then 1 else 0) =
      (x.filter (· < w)).card := by
  rw [Finset.filter_erase]
  by_cases hvw : v < w
  · have hmem : v ∈ x.filter (· < w) := Finset.mem_filter.mpr ⟨hv, hvw⟩
    have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
    rw [Finset.card_erase_of_mem hmem, ite_eq_left hvw]
    omega
  · have hmem : v ∉ x.filter (· < w) := fun h => hvw (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hmem, ite_eq_right hvw, add_zero]

/-- **Sign rule.** The two ways of deleting the vertices `v ≠ w` carry opposite signs. -/
theorem orientationSign_mul_erase {x : Finset ι} {v w : ι} (hv : v ∈ x) (hw : w ∈ x)
    (hvw : v ≠ w) :
    orientationSign x v * orientationSign (x.erase v) w =
      -(orientationSign x w * orientationSign (x.erase w) v) := by
  unfold orientationSign
  have h1 := card_filter_lt_erase x w hv
  have h2 := card_filter_lt_erase x v hw
  rcases lt_or_gt_of_ne hvw with hlt | hgt
  · rw [ite_eq_left hlt] at h1
    rw [ite_eq_right (not_lt.mpr hlt.le)] at h2
    rw [← h1, ← h2]
    ring
  · rw [ite_eq_right (not_lt.mpr hgt.le)] at h1
    rw [ite_eq_left hgt] at h2
    rw [← h1, ← h2]
    ring

/-- A double sum of an antisymmetric integer-valued function vanishes. -/
theorem sum_sum_eq_zero_of_antisymm {α : Type*} {s : Finset α} (F : α → α → ℤ)
    (h : ∀ v ∈ s, ∀ w ∈ s, F v w = -F w v) : ∑ v ∈ s, ∑ w ∈ s, F v w = 0 := by
  have h1 : ∑ v ∈ s, ∑ w ∈ s, F v w = -∑ v ∈ s, ∑ w ∈ s, F v w := by
    calc ∑ v ∈ s, ∑ w ∈ s, F v w = ∑ v ∈ s, ∑ w ∈ s, -F w v :=
          Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => h v hv w hw
      _ = -∑ v ∈ s, ∑ w ∈ s, F w v := by simp only [Finset.sum_neg_distrib]
      _ = -∑ v ∈ s, ∑ w ∈ s, F v w := by rw [Finset.sum_comm]
  omega

theorem incidence_empty_left (z : Finset ι) : incidence (∅ : Finset ι) z = 0 := by
  simp [incidence]

theorem incidence_eq_sum (x y : Finset ι) :
    incidence x y = ∑ v ∈ x, if x.erase v = y then orientationSign x v else 0 := rfl

/-- **`∂ ∘ ∂ = 0` on a single simplex**: `∑_{v ∈ x} ε(x,v) [x \ v : z] = 0`. -/
theorem sum_orientationSign_mul_incidence_erase (x z : Finset ι) :
    ∑ v ∈ x, orientationSign x v * incidence (x.erase v) z = 0 := by
  set F : ι → ι → ℤ := fun v w => if w = v then 0 else
    orientationSign x v * (if (x.erase v).erase w = z then orientationSign (x.erase v) w else 0)
    with hF
  have hrw : ∀ v ∈ x, orientationSign x v * incidence (x.erase v) z = ∑ w ∈ x, F v w := by
    intro v hv
    rw [← Finset.add_sum_erase x (F v) hv, incidence_eq_sum, Finset.mul_sum]
    have hFvv : F v v = 0 := by simp [hF]
    rw [hFvv, zero_add]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    simp only [hF, ite_eq_right hwv]
  rw [Finset.sum_congr rfl hrw]
  apply sum_sum_eq_zero_of_antisymm
  intro v hv w hw
  by_cases hwv : w = v
  · subst hwv
    simp [hF]
  · have hvw : v ≠ w := Ne.symm hwv
    simp only [hF, ite_eq_right hwv, ite_eq_right hvw]
    rw [Finset.erase_right_comm (s := x) (a := w) (b := v)]
    by_cases hz : (x.erase v).erase w = z
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact orientationSign_mul_erase hv hw hvw
    · rw [ite_eq_right hz, ite_eq_right hz]
      ring

/-- **The simplicial boundary squares to zero**: `∑_{y ∈ K} [x : y] [y : z] = 0` for every simplex
`x` of `K`. (Faces `y` outside `K` contribute nothing: the only facet of `x` not in `K` is `∅`.) -/
theorem AbstractSimplicialComplex.sum_incidence_mul_incidence (K : AbstractSimplicialComplex ι)
    {x : Finset ι} (hx : x ∈ K.faces) (z : Finset ι) :
    ∑ y ∈ K.faces, incidence x y * incidence y z = 0 := by
  have h : ∑ y ∈ K.faces, incidence x y * incidence y z =
      ∑ v ∈ x, if x.erase v ∈ K.faces then orientationSign x v * incidence (x.erase v) z
        else 0 := by
    simp only [incidence_eq_sum x, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq]
  rw [h]
  refine Eq.trans (Finset.sum_congr rfl fun v hv => ?_)
    (sum_orientationSign_mul_incidence_erase x z)
  by_cases hmem : x.erase v ∈ K.faces
  · rw [ite_eq_left hmem]
  · rw [ite_eq_right hmem]
    have hempty : x.erase v = ∅ := by
      by_contra hne
      exact hmem (K.down_closed hx (Finset.erase_subset v x)
        (Finset.nonempty_iff_ne_empty.mpr hne))
    rw [hempty, incidence_empty_left, mul_zero]

end DiscreteMorse
