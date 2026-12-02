/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.Algebra.ChainHomotopy

/-!
# Graded based complexes and degree projections

A based complex is *graded* by `deg : C → ℤ` if its differential lowers the degree by one. A map
has degree zero if it preserves degrees, and a homotopy has degree one if it raises them by one.

The chain homotopy equivalences of `ChainHomotopy.lean` are ungraded. Taking degree-zero parts of
maps and degree-one parts of homotopies preserves the chain map and homotopy identities between
graded complexes, and commutes with composition by a degree-zero map. Hence:

* `BasedComplex.IsHomotopyEquivMap.graded` : if `F : X → Y` is a degree-zero homotopy
  equivalence between graded complexes, then it has a degree-zero homotopy inverse, with
  degree-one homotopies on both sides.

This is what is needed to pass to graded chain complexes in mathlib (`DiscreteMorse.Homology`).
-/

@[expose] public section

namespace DiscreteMorse.Cancellation

variable {R : Type*} [CommRing R] {C : Type*}

namespace BasedComplex

/-- The differential of `X` lowers `deg` by one. -/
def IsGraded (deg : C → ℤ) (X : BasedComplex R C) : Prop :=
  ∀ x y, X.d x y ≠ 0 → deg x = deg y + 1

/-- The matrix `F` preserves `deg`. -/
def DegZero (deg : C → ℤ) (F : C → C → R) : Prop :=
  ∀ x y, F x y ≠ 0 → deg x = deg y

/-- The matrix `S` raises `deg` by one. -/
def DegOne (deg : C → ℤ) (S : C → C → R) : Prop :=
  ∀ x y, S x y ≠ 0 → deg y = deg x + 1

/-- The degree-zero part of a matrix. -/
def degZeroPart (deg : C → ℤ) (F : C → C → R) (x y : C) : R :=
  if deg x = deg y then F x y else 0

/-- The degree-one part of a matrix. -/
def degOnePart (deg : C → ℤ) (S : C → C → R) (x y : C) : R :=
  if deg y = deg x + 1 then S x y else 0

variable {deg : C → ℤ} {X Y : BasedComplex R C}

theorem degZero_degZeroPart (F : C → C → R) : DegZero deg (degZeroPart deg F) := by
  intro x y h
  by_contra hne
  exact h (by simp [degZeroPart, hne])

theorem degOne_degOnePart (S : C → C → R) : DegOne deg (degOnePart deg S) := by
  intro x y h
  by_contra hne
  exact h (by simp [degOnePart, hne])

theorem DegZero.degZeroPart_eq {F : C → C → R} (h : DegZero deg F) (x y : C) :
    degZeroPart deg F x y = F x y := by
  unfold degZeroPart
  by_cases hxy : deg x = deg y
  · rw [ite_eq_left hxy]
  · rw [ite_eq_right hxy]
    by_contra hF
    exact hxy (h x y (Ne.symm hF))

theorem degZero_idMat [DecidableEq C] : DegZero deg (idMat : C → C → R) := by
  intro x y h
  by_cases hxy : x = y
  · rw [hxy]
  · exact absurd (by simp [idMat, hxy]) h

/-- The degree-zero part of a chain map between graded complexes is a chain map. -/
theorem IsChainMap.degZeroPart {F : C → C → R} (hX : IsGraded deg X) (hY : IsGraded deg Y)
    (hF : IsChainMap X Y F) : IsChainMap X Y (BasedComplex.degZeroPart deg F) := by
  intro x hx z hz
  have hL : ∀ y, X.d x y * BasedComplex.degZeroPart deg F y z =
      if deg x = deg z + 1 then X.d x y * F y z else 0 := by
    intro y
    by_cases hd : X.d x y = 0
    · simp [hd]
    · have := hX x y hd
      by_cases hc : deg y = deg z
      · rw [ite_eq_left (by omega), BasedComplex.degZeroPart, ite_eq_left hc]
      · rw [ite_eq_right (by omega), BasedComplex.degZeroPart, ite_eq_right hc, mul_zero]
  have hR : ∀ y, BasedComplex.degZeroPart deg F x y * Y.d y z =
      if deg x = deg z + 1 then F x y * Y.d y z else 0 := by
    intro y
    by_cases hd : Y.d y z = 0
    · simp [hd]
    · have := hY y z hd
      by_cases hc : deg x = deg y
      · rw [ite_eq_left (by omega), BasedComplex.degZeroPart, ite_eq_left hc]
      · rw [ite_eq_right (by omega), BasedComplex.degZeroPart, ite_eq_right hc, zero_mul]
  rw [Finset.sum_congr rfl fun y _ => hL y, Finset.sum_congr rfl fun y _ => hR y]
  by_cases hc : deg x = deg z + 1
  · simp only [ite_eq_left hc]
    exact hF x hx z hz
  · simp only [ite_eq_right hc, Finset.sum_const_zero]

/-- Degree projections of a homotopy between maps of graded complexes. -/
theorem Homotopic.degZeroPart {F F' : C → C → R} (hX : IsGraded deg X) (hY : IsGraded deg Y)
    (h : Homotopic X Y F F') :
    ∃ S : C → C → R, DegOne deg S ∧ ∀ x ∈ X.basis, ∀ z ∈ Y.basis,
      BasedComplex.degZeroPart deg F x z - BasedComplex.degZeroPart deg F' x z =
        ∑ y ∈ Y.basis, S x y * Y.d y z + ∑ y ∈ X.basis, X.d x y * S y z := by
  obtain ⟨S, hS⟩ := h
  refine ⟨degOnePart deg S, degOne_degOnePart S, fun x hx z hz => ?_⟩
  have h1 : ∀ y, degOnePart deg S x y * Y.d y z =
      if deg x = deg z then S x y * Y.d y z else 0 := by
    intro y
    by_cases hd : Y.d y z = 0
    · simp [hd]
    · have := hY y z hd
      by_cases hc : deg y = deg x + 1
      · rw [ite_eq_left (by omega), degOnePart, ite_eq_left hc]
      · rw [ite_eq_right (by omega), degOnePart, ite_eq_right hc, zero_mul]
  have h2 : ∀ y, X.d x y * degOnePart deg S y z =
      if deg x = deg z then X.d x y * S y z else 0 := by
    intro y
    by_cases hd : X.d x y = 0
    · simp [hd]
    · have := hX x y hd
      by_cases hc : deg z = deg y + 1
      · rw [ite_eq_left (by omega), degOnePart, ite_eq_left hc]
      · rw [ite_eq_right (by omega), degOnePart, ite_eq_right hc, mul_zero]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_congr rfl fun y _ => h2 y]
  unfold BasedComplex.degZeroPart
  by_cases hc : deg x = deg z
  · simp only [ite_eq_left hc]
    exact hS x hx z hz
  · simp only [ite_eq_right hc, Finset.sum_const_zero, sub_zero, add_zero]

/-- Composing with a degree-zero map commutes with taking degree-zero parts (on the right). -/
theorem comp_degZeroPart_right {F : C → C → R} (hF : DegZero deg F) (B : Finset C)
    (G : C → C → R) (x z : C) :
    comp B F (degZeroPart deg G) x z = degZeroPart deg (comp B F G) x z := by
  unfold BasedComplex.comp BasedComplex.degZeroPart
  by_cases hc : deg x = deg z
  · rw [ite_eq_left hc]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hF0 : F x y = 0
    · simp [hF0]
    · rw [ite_eq_left (by rw [← hc, hF x y hF0])]
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hF0 : F x y = 0
    · simp [hF0]
    · rw [ite_eq_right (by rw [← hF x y hF0]; exact hc), mul_zero]

/-- Composing with a degree-zero map commutes with taking degree-zero parts (on the left). -/
theorem comp_degZeroPart_left {F : C → C → R} (hF : DegZero deg F) (B : Finset C)
    (G : C → C → R) (x z : C) :
    comp B (degZeroPart deg G) F x z = degZeroPart deg (comp B G F) x z := by
  unfold BasedComplex.comp BasedComplex.degZeroPart
  by_cases hc : deg x = deg z
  · rw [ite_eq_left hc]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hF0 : F y z = 0
    · simp [hF0]
    · rw [ite_eq_left (by rw [hc, hF y z hF0])]
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hF0 : F y z = 0
    · simp [hF0]
    · rw [ite_eq_right (by rw [hF y z hF0]; exact hc), zero_mul]

/-- A homotopy realised by a degree-one matrix. -/
def GradedHomotopic (deg : C → ℤ) (X Y : BasedComplex R C) (F F' : C → C → R) : Prop :=
  ∃ S : C → C → R, DegOne deg S ∧ ∀ x ∈ X.basis, ∀ z ∈ Y.basis,
    F x z - F' x z = ∑ y ∈ Y.basis, S x y * Y.d y z + ∑ y ∈ X.basis, X.d x y * S y z

/-- **Graded homotopy inverses.** A degree-zero homotopy equivalence between graded complexes has a
degree-zero homotopy inverse, with degree-one homotopies on both sides. -/
theorem IsHomotopyEquivMap.graded [DecidableEq C] {F : C → C → R} (hX : IsGraded deg X)
    (hY : IsGraded deg Y) (hFdeg : DegZero deg F) (h : IsHomotopyEquivMap X Y F) :
    ∃ G : C → C → R, DegZero deg G ∧ IsChainMap Y X G ∧
      GradedHomotopic deg X X (BasedComplex.comp Y.basis F G) idMat ∧
      GradedHomotopic deg Y Y (BasedComplex.comp X.basis G F) idMat := by
  obtain ⟨-, G, hG, hFG, hGF⟩ := h
  obtain ⟨S₁, hS₁, e₁⟩ := hFG.degZeroPart hX hX
  obtain ⟨S₂, hS₂, e₂⟩ := hGF.degZeroPart hY hY
  refine ⟨degZeroPart deg G, degZero_degZeroPart G, hG.degZeroPart hY hX,
    ⟨S₁, hS₁, fun x hx z hz => ?_⟩, ⟨S₂, hS₂, fun x hx z hz => ?_⟩⟩
  · rw [comp_degZeroPart_right hFdeg, ← e₁ x hx z hz, degZero_idMat.degZeroPart_eq]
  · rw [comp_degZeroPart_left hFdeg, ← e₂ x hx z hz, degZero_idMat.degZeroPart_eq]

end BasedComplex

end DiscreteMorse.Cancellation
