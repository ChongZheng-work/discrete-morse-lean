/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Algebraic cancellation of a pair with a unit pivot

Let `C_*` be a free chain complex over a commutative ring `R` with a finite basis `B`, written as
a matrix `d : C → C → R`, `∂x = ∑_{y ∈ B} d x y • y`. Let `σ̃, α̃ ∈ B` with
`d σ̃ α̃ = k` a unit and `d σ̃ σ̃ = d α̃ α̃ = 0` (automatic for a graded complex). Write
`∂σ̃ = k α̃ + r` and, for a basis element `δ`, `a_δ = d δ α̃`.

The *reduced complex* `C⁻` has basis `B⁻ = B \ {σ̃, α̃}` and the Schur-complement differential
`d⁻ x y = d x y - d x α̃ · k⁻¹ · d σ̃ y`. The corrected *death*, *birth* and *homotopy* maps are
```
g(σ̃) = 0,   g(α̃) = -k⁻¹ r,        g(x) = x        (death,  C → C⁻)
h(δ) = δ - k⁻¹ a_δ σ̃                               (birth,  C⁻ → C)
s(α̃) = -k⁻¹ σ̃,  s(x) = 0 otherwise                 (homotopy, C → C)
```
## Main results

* `Pivot.reduced_isDifferential` : `d⁻ ∘ d⁻ = 0`.
* `Pivot.death_chainMap`, `Pivot.birth_chainMap` : `g` and `h` are chain maps.
* `Pivot.death_comp_birth` : `g ∘ h = id`.
* `Pivot.birth_comp_death` : `h ∘ g - id = ∂s + s∂`.

So `g` and `h` are mutually inverse chain homotopy equivalences, and `C⁻` is a strong deformation
retract of `C`. Over `ℤ` the hypothesis is `k = ±1`; over a field it is `k ≠ 0`.

## Matrix conventions

A map `f` is stored as a matrix `F` with `f x = ∑_y F x y • y` (rows are sources), so the
composite "first `f`, then `f'`" has matrix `F * F'` (`∑_y F x y * F' y z`).
-/

@[expose] public section

namespace DiscreteMorse.Cancellation

variable {R : Type*} [CommRing R] {C : Type*} [DecidableEq C]

/-- `d` is a differential on the free module with basis `B`: `∂ ∘ ∂ = 0`. -/
def IsDifferential (B : Finset C) (d : C → C → R) : Prop :=
  ∀ x ∈ B, ∀ z ∈ B, ∑ y ∈ B, d x y * d y z = 0

/-- A pair `σ̃, α̃` of basis elements whose incidence `d σ̃ α̃` is a unit (the *pivot*). -/
structure Pivot (B : Finset C) (d : C → C → R) where
  /-- The upper cell of the cancelled pair. -/
  σ : C
  /-- The lower cell of the cancelled pair. -/
  α : C
  σ_mem : σ ∈ B
  α_mem : α ∈ B
  σ_ne_α : σ ≠ α
  /-- The pivot. -/
  k : Rˣ
  d_σα : d σ α = k
  d_σσ : d σ σ = 0
  d_αα : d α α = 0

namespace Pivot

variable {B : Finset C} {d : C → C → R} (P : Pivot B d)

/-- The surviving basis `B \ {σ̃, α̃}`. -/
def survivors : Finset C := (B.erase P.σ).erase P.α

/-- The reduced (Schur-complement) differential `d⁻ x y = d x y - d x α̃ · k⁻¹ · d σ̃ y`. -/
def reducedDiff (x y : C) : R := d x y - d x P.α * ↑P.k⁻¹ * d P.σ y

/-- The death map `g : C → C⁻`: `g(σ̃) = 0`, `g(α̃) = -k⁻¹ r`, identity on survivors. -/
def death (x y : C) : R :=
  if x = P.σ then 0 else if x = P.α then -(↑P.k⁻¹ * d P.σ y) else if x = y then 1 else 0

/-- The birth map `h : C⁻ → C`: `h(δ) = δ - k⁻¹ a_δ σ̃`. -/
def birth (x y : C) : R :=
  (if x = y then 1 else 0) - (if y = P.σ then d x P.α * ↑P.k⁻¹ else 0)

/-- The chain homotopy `s : C → C`: `s(α̃) = -k⁻¹ σ̃`, zero on the other basis elements. -/
def homotopy (x y : C) : R :=
  if x = P.α ∧ y = P.σ then -(↑P.k⁻¹ : R) else 0

/-! ### Bookkeeping -/

theorem mem_survivors {y : C} : y ∈ P.survivors ↔ y ≠ P.α ∧ y ≠ P.σ ∧ y ∈ B := by
  simp [survivors, Finset.mem_erase]

theorem survivors_subset : P.survivors ⊆ B := fun _ hy => ((P.mem_survivors).mp hy).2.2

omit [DecidableEq C] in
theorem kinv_mul_k : (↑P.k⁻¹ : R) * ↑P.k = 1 := P.k.inv_mul

/-- Split a sum over `B` into the two cancelled cells and the survivors. -/
theorem sum_split (f : C → R) : ∑ y ∈ B, f y = f P.σ + f P.α + ∑ y ∈ P.survivors, f y := by
  have hα : P.α ∈ B.erase P.σ := Finset.mem_erase.mpr ⟨P.σ_ne_α.symm, P.α_mem⟩
  rw [← Finset.add_sum_erase B f P.σ_mem, ← Finset.add_sum_erase (B.erase P.σ) f hα, add_assoc]
  rfl

variable {P}

/-- `∂² = 0`, rewritten as a sum over the survivors. -/
theorem sum_survivors_sq (hd : IsDifferential B d) {x z : C} (hx : x ∈ B) (hz : z ∈ B) :
    ∑ y ∈ P.survivors, d x y * d y z = -(d x P.σ * d P.σ z) - d x P.α * d P.α z := by
  have h := hd x hx z hz
  rw [P.sum_split] at h
  linear_combination h

theorem sum_survivors_sq_α (hd : IsDifferential B d) {x : C} (hx : x ∈ B) :
    ∑ y ∈ P.survivors, d x y * d y P.α = -(d x P.σ * ↑P.k) := by
  rw [sum_survivors_sq hd hx P.α_mem, P.d_σα, P.d_αα]
  ring

theorem sum_survivors_sq_σ (hd : IsDifferential B d) {z : C} (hz : z ∈ B) :
    ∑ y ∈ P.survivors, d P.σ y * d y z = -(↑P.k * d P.α z) := by
  rw [sum_survivors_sq hd P.σ_mem hz, P.d_σα, P.d_σσ]
  ring

theorem sum_survivors_sq_σα (hd : IsDifferential B d) :
    ∑ y ∈ P.survivors, d P.σ y * d y P.α = 0 := by
  rw [sum_survivors_sq_α hd P.σ_mem, P.d_σσ]
  ring

variable (P)

theorem death_σ (y : C) : P.death P.σ y = 0 := by simp [death]

theorem death_α (y : C) : P.death P.α y = -(↑P.k⁻¹ * d P.σ y) := by
  simp [death, P.σ_ne_α.symm]

theorem death_of_mem {x : C} (hx : x ∈ P.survivors) (y : C) :
    P.death x y = if x = y then 1 else 0 := by
  obtain ⟨hxα, hxσ, -⟩ := P.mem_survivors.mp hx
  simp [death, hxα, hxσ]

theorem birth_of_ne {y : C} (hy : y ≠ P.σ) (x : C) : P.birth x y = if x = y then 1 else 0 := by
  simp [birth, hy]

theorem birth_σ {x : C} (hx : x ≠ P.σ) : P.birth x P.σ = -(d x P.α * ↑P.k⁻¹) := by
  simp [birth, hx]

theorem homotopy_σ_left (y : C) : P.homotopy P.σ y = 0 := by
  simp [homotopy, P.σ_ne_α]

theorem homotopy_α_left (y : C) : P.homotopy P.α y = if y = P.σ then -(↑P.k⁻¹ : R) else 0 := by
  simp [homotopy]

theorem homotopy_of_mem_left {x : C} (hx : x ∈ P.survivors) (y : C) : P.homotopy x y = 0 := by
  simp [homotopy, (P.mem_survivors.mp hx).1]

theorem homotopy_α_right (x : C) : P.homotopy x P.α = 0 := by
  simp [homotopy, P.σ_ne_α.symm]

theorem homotopy_of_mem_right {y : C} (hy : y ∈ P.survivors) (x : C) : P.homotopy x y = 0 := by
  simp [homotopy, (P.mem_survivors.mp hy).2.1]

/-- A basis element is `σ̃`, `α̃`, or a survivor. -/
theorem trichotomy {x : C} (hx : x ∈ B) : x = P.σ ∨ x = P.α ∨ x ∈ P.survivors := by
  by_cases hσ : x = P.σ
  · exact Or.inl hσ
  by_cases hα : x = P.α
  · exact Or.inr (Or.inl hα)
  exact Or.inr (Or.inr (P.mem_survivors.mpr ⟨hα, hσ, hx⟩))

/-- Sums against a Kronecker delta over the survivors. -/
theorem sum_delta_left {x : C} (hx : x ∈ P.survivors) (f : C → R) :
    ∑ y ∈ P.survivors, (if x = y then 1 else 0) * f y = f x := by
  simp [hx]

theorem sum_delta_right {z : C} (hz : z ∈ P.survivors) (f : C → R) :
    ∑ y ∈ P.survivors, f y * (if y = z then 1 else 0) = f z := by
  simp [hz]

/-! ### The identities -/

/-- **The reduced complex is a chain complex**: `d⁻ ∘ d⁻ = 0`. -/
theorem reduced_isDifferential (hd : IsDifferential B d) :
    IsDifferential P.survivors P.reducedDiff := by
  intro x hx z hz
  have hxB := P.survivors_subset hx
  have hzB := P.survivors_subset hz
  have expand : ∀ y, P.reducedDiff x y * P.reducedDiff y z =
      d x y * d y z - (↑P.k⁻¹ * d P.σ z) * (d x y * d y P.α)
        - (d x P.α * ↑P.k⁻¹) * (d P.σ y * d y z)
        + (d x P.α * ↑P.k⁻¹ * ↑P.k⁻¹ * d P.σ z) * (d P.σ y * d y P.α) := by
    intro y
    unfold reducedDiff
    ring
  rw [Finset.sum_congr rfl fun y _ => expand y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_survivors_sq hd hxB hzB, sum_survivors_sq_α hd hxB, sum_survivors_sq_σ hd hzB,
    sum_survivors_sq_σα hd]
  linear_combination (d P.σ z * d x P.σ + d x P.α * d P.α z) * P.kinv_mul_k

/-- **The death map is a chain map**: `g ∘ ∂ = ∂⁻ ∘ g`. -/
theorem death_chainMap (hd : IsDifferential B d) {x z : C} (hx : x ∈ B)
    (hz : z ∈ P.survivors) :
    ∑ y ∈ B, d x y * P.death y z = ∑ y ∈ P.survivors, P.death x y * P.reducedDiff y z := by
  have hzB := P.survivors_subset hz
  have hL : ∑ y ∈ B, d x y * P.death y z = d x z - d x P.α * ↑P.k⁻¹ * d P.σ z := by
    rw [P.sum_split, P.death_σ, P.death_α,
      Finset.sum_congr rfl fun y hy => by rw [P.death_of_mem hy z], sum_delta_right P hz]
    ring
  rw [hL]
  rcases P.trichotomy hx with rfl | rfl | hxS
  · simp only [P.death_σ, zero_mul, Finset.sum_const_zero, P.d_σα]
    linear_combination (-(d P.σ z)) * P.kinv_mul_k
  · simp only [P.death_α, reducedDiff]
    have expand : ∀ y, -(↑P.k⁻¹ * d P.σ y) * (d y z - d y P.α * ↑P.k⁻¹ * d P.σ z) =
        -↑P.k⁻¹ * (d P.σ y * d y z) + (↑P.k⁻¹ * ↑P.k⁻¹ * d P.σ z) * (d P.σ y * d y P.α) := by
      intro y; ring
    rw [Finset.sum_congr rfl fun y _ => expand y, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_survivors_sq_σ hd hzB, sum_survivors_sq_σα hd, P.d_αα]
    linear_combination (-(d P.α z)) * P.kinv_mul_k
  · rw [Finset.sum_congr rfl fun y _ => by rw [P.death_of_mem hxS y], sum_delta_left P hxS]
    rfl

/-- **The birth map is a chain map**: `h ∘ ∂⁻ = ∂ ∘ h`. -/
theorem birth_chainMap (hd : IsDifferential B d) {x z : C} (hx : x ∈ P.survivors)
    (hz : z ∈ B) :
    ∑ y ∈ P.survivors, P.reducedDiff x y * P.birth y z = ∑ y ∈ B, P.birth x y * d y z := by
  have hxB := P.survivors_subset hx
  obtain ⟨hxα, hxσ, -⟩ := P.mem_survivors.mp hx
  have hR : ∑ y ∈ B, P.birth x y * d y z = d x z - d x P.α * ↑P.k⁻¹ * d P.σ z := by
    rw [P.sum_split, P.birth_σ hxσ, P.birth_of_ne P.σ_ne_α.symm, ite_eq_right hxα,
      Finset.sum_congr rfl fun y hy => by
        rw [P.birth_of_ne ((P.mem_survivors.mp hy).2.1)], sum_delta_left P hx]
    ring
  rw [hR]
  rcases P.trichotomy hz with rfl | rfl | hzS
  · have expand : ∀ y ∈ P.survivors, P.reducedDiff x y * P.birth y P.σ =
        -↑P.k⁻¹ * (d x y * d y P.α) + (d x P.α * ↑P.k⁻¹ * ↑P.k⁻¹) * (d P.σ y * d y P.α) := by
      intro y hy
      rw [P.birth_σ ((P.mem_survivors.mp hy).2.1)]
      unfold reducedDiff
      ring
    rw [Finset.sum_congr rfl expand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_survivors_sq_α hd hxB, sum_survivors_sq_σα hd, P.d_σσ]
    linear_combination (d x P.σ) * P.kinv_mul_k
  · have hzero : ∀ y ∈ P.survivors, P.reducedDiff x y * P.birth y P.α = 0 := by
      intro y hy
      rw [P.birth_of_ne P.σ_ne_α.symm, ite_eq_right (P.mem_survivors.mp hy).1, mul_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, P.d_σα]
    linear_combination (d x P.α) * P.kinv_mul_k
  · rw [Finset.sum_congr rfl fun y _ => by rw [P.birth_of_ne (P.mem_survivors.mp hzS).2.1],
      sum_delta_right P hzS]
    rfl

/-- **Retraction**: `g ∘ h = id` on `C⁻`. -/
theorem death_comp_birth {x : C} (hx : x ∈ P.survivors) (z : C) :
    ∑ y ∈ B, P.birth x y * P.death y z = if x = z then 1 else 0 := by
  obtain ⟨hxα, -, -⟩ := P.mem_survivors.mp hx
  rw [P.sum_split, P.death_σ, P.birth_of_ne P.σ_ne_α.symm, ite_eq_right hxα,
    Finset.sum_congr rfl fun y hy => by
      rw [P.birth_of_ne (P.mem_survivors.mp hy).2.1, P.death_of_mem hy z],
    sum_delta_left P hx]
  ring

/-- **Homotopy**: `h ∘ g - id = ∂ s + s ∂` on `C`. -/
theorem birth_comp_death (hd : IsDifferential B d) {x z : C} (hx : x ∈ B) (hz : z ∈ B) :
    ∑ y ∈ P.survivors, P.death x y * P.birth y z - (if x = z then 1 else 0) =
      ∑ y ∈ B, P.homotopy x y * d y z + ∑ y ∈ B, d x y * P.homotopy y z := by
  have hS1 : ∑ y ∈ B, P.homotopy x y * d y z =
      if x = P.α then -(↑P.k⁻¹ * d P.σ z) else 0 := by
    rw [P.sum_split, P.homotopy_α_right, Finset.sum_congr rfl fun y hy => by
      rw [P.homotopy_of_mem_right hy]]
    by_cases hxα : x = P.α
    · subst hxα; simp [homotopy]
    · simp [homotopy, hxα]
  have hS2 : ∑ y ∈ B, d x y * P.homotopy y z =
      if z = P.σ then -(d x P.α * ↑P.k⁻¹) else 0 := by
    rw [P.sum_split, P.homotopy_σ_left, P.homotopy_α_left, Finset.sum_congr rfl fun y hy => by
      rw [P.homotopy_of_mem_left hy]]
    by_cases hzσ : z = P.σ
    · simp [hzσ]
    · simp [hzσ]
  rw [hS1, hS2]
  have hne : P.α ≠ P.σ := P.σ_ne_α.symm
  rcases P.trichotomy hx with rfl | rfl | hxS
  · -- x = σ̃
    have h0 : ∑ y ∈ P.survivors, P.death P.σ y * P.birth y z = 0 := by simp [P.death_σ]
    rw [h0]
    by_cases hzσ : z = P.σ
    · subst hzσ
      simp only [↓reduceIte, P.σ_ne_α, P.d_σα]
      linear_combination P.kinv_mul_k
    · simp [hzσ, Ne.symm hzσ, P.σ_ne_α]
  · -- x = α̃
    rcases P.trichotomy hz with rfl | rfl | hzS
    · have h0 : ∑ y ∈ P.survivors, P.death P.α y * P.birth y P.σ = 0 := by
        have expand : ∀ y ∈ P.survivors, P.death P.α y * P.birth y P.σ =
            (↑P.k⁻¹ * ↑P.k⁻¹) * (d P.σ y * d y P.α) := by
          intro y hy
          rw [P.death_α, P.birth_σ (P.mem_survivors.mp hy).2.1]
          ring
        rw [Finset.sum_congr rfl expand, ← Finset.mul_sum, sum_survivors_sq_σα hd, mul_zero]
      rw [h0]
      simp only [↓reduceIte, hne, P.d_σσ, P.d_αα]
      ring
    · have h0 : ∑ y ∈ P.survivors, P.death P.α y * P.birth y P.α = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [P.birth_of_ne hne, ite_eq_right (P.mem_survivors.mp hy).1, mul_zero]
      rw [h0]
      simp only [↓reduceIte, hne, P.d_σα]
      linear_combination P.kinv_mul_k
    · obtain ⟨hzα, hzσ, -⟩ := P.mem_survivors.mp hzS
      have h0 : ∑ y ∈ P.survivors, P.death P.α y * P.birth y z = -(↑P.k⁻¹ * d P.σ z) := by
        rw [Finset.sum_congr rfl fun y _ => by rw [P.birth_of_ne hzσ], sum_delta_right P hzS,
          P.death_α]
      rw [h0]
      simp only [↓reduceIte, Ne.symm hzα, hzσ]
      ring
  · -- x a survivor
    obtain ⟨hxα, hxσ, -⟩ := P.mem_survivors.mp hxS
    rw [Finset.sum_congr rfl fun y _ => by rw [P.death_of_mem hxS y], sum_delta_left P hxS,
      ite_eq_right hxα]
    unfold birth
    by_cases hzσ : z = P.σ
    · simp [hzσ, hxσ]
    · simp [hzσ]

end Pivot

end DiscreteMorse.Cancellation
