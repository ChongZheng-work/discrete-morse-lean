/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.Algebra.Cancellation
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Chain homotopy equivalences of based free complexes

A *based complex* is a finite basis `B` together with a differential matrix `d`
(`∂x = ∑_{y ∈ B} d x y • y`). Maps are matrices, composed through the basis of the middle complex.

## Main definitions

* `BasedComplex.IsChainMap X Y F`, `BasedComplex.Homotopic X Y F F'`
* `BasedComplex.HomotopyEquiv X Y` : there are chain maps `F : X → Y`, `G : Y → X` with
  `F ≫ G ≃ id` and `G ≫ F ≃ id`.

## Main results

* chain maps compose; homotopy is an equivalence relation compatible with composition by chain
  maps on either side;
* `BasedComplex.IsHomotopyEquivMap.comp` : homotopy equivalences compose;
* `BasedComplex.HomotopyEquiv.refl`, `.symm`, `.trans` : chain homotopy equivalence is an
  equivalence relation.

Only the entries of the matrices on the relevant bases matter; nothing here uses `∂² = 0`.
-/

@[expose] public section

namespace DiscreteMorse.Cancellation

variable {R : Type*} [CommRing R] {C : Type*}

/-- A based free chain complex: a finite basis and a differential matrix. -/
structure BasedComplex (R : Type*) (C : Type*) where
  /-- The basis. -/
  basis : Finset C
  /-- The differential, `∂x = ∑_{y ∈ basis} d x y • y`. -/
  d : C → C → R

namespace BasedComplex

/-- Composition of matrices through the basis `B` of the middle complex ("first `F`, then `G`"). -/
def comp (B : Finset C) (F G : C → C → R) (x z : C) : R := ∑ y ∈ B, F x y * G y z

/-- `F : X → Y` is a chain map: `F ∘ ∂_X = ∂_Y ∘ F`. -/
def IsChainMap (X Y : BasedComplex R C) (F : C → C → R) : Prop :=
  ∀ x ∈ X.basis, ∀ z ∈ Y.basis,
    ∑ y ∈ X.basis, X.d x y * F y z = ∑ y ∈ Y.basis, F x y * Y.d y z

/-- `F, F' : X → Y` are chain homotopic: `F - F' = ∂S + S∂` for some `S : X → Y` of degree one. -/
def Homotopic (X Y : BasedComplex R C) (F F' : C → C → R) : Prop :=
  ∃ S : C → C → R, ∀ x ∈ X.basis, ∀ z ∈ Y.basis,
    F x z - F' x z = ∑ y ∈ Y.basis, S x y * Y.d y z + ∑ y ∈ X.basis, X.d x y * S y z

/-- The identity matrix. -/
def idMat [DecidableEq C] (x y : C) : R := if x = y then 1 else 0

/-- `X` and `Y` are chain homotopy equivalent. -/
def HomotopyEquiv [DecidableEq C] (X Y : BasedComplex R C) : Prop :=
  ∃ F G : C → C → R, IsChainMap X Y F ∧ IsChainMap Y X G ∧
    Homotopic X X (comp Y.basis F G) idMat ∧ Homotopic Y Y (comp X.basis G F) idMat

variable {X Y Z W : BasedComplex R C}

/-! ### Matrix algebra -/

theorem comp_idMat_left [DecidableEq C] {B : Finset C} {x : C} (hx : x ∈ B)
    (F : C → C → R) (z : C) :
    comp B idMat F x z = F x z := by
  simp [comp, idMat, hx]

theorem comp_idMat_right [DecidableEq C] {B : Finset C} {z : C} (hz : z ∈ B)
    (F : C → C → R) (x : C) :
    comp B F idMat x z = F x z := by
  simp [comp, idMat, hz]

theorem comp_assoc (B₁ B₂ : Finset C) (F G H : C → C → R) (x z : C) :
    comp B₂ (comp B₁ F G) H x z = comp B₁ F (comp B₂ G H) x z := by
  simp only [comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem comp_assoc_fun (B₁ B₂ : Finset C) (F G H : C → C → R) :
    comp B₂ (comp B₁ F G) H = comp B₁ F (comp B₂ G H) := by
  funext x z
  exact comp_assoc B₁ B₂ F G H x z

/-! ### Chain maps -/

theorem isChainMap_idMat [DecidableEq C] (X : BasedComplex R C) : IsChainMap X X idMat := by
  intro x hx z hz
  simp [idMat, hx, hz]

/-- Chain maps compose. -/
theorem IsChainMap.comp {F G : C → C → R} (hF : IsChainMap X Y F) (hG : IsChainMap Y Z G) :
    IsChainMap X Z (BasedComplex.comp Y.basis F G) := by
  intro x hx z hz
  calc ∑ y ∈ X.basis, X.d x y * BasedComplex.comp Y.basis F G y z
      = ∑ u ∈ Y.basis, (∑ y ∈ X.basis, X.d x y * F y u) * G u z := by
        simp only [BasedComplex.comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ u ∈ Y.basis, (∑ v ∈ Y.basis, F x v * Y.d v u) * G u z :=
        Finset.sum_congr rfl fun u hu => by rw [hF x hx u hu]
    _ = ∑ v ∈ Y.basis, F x v * ∑ u ∈ Y.basis, Y.d v u * G u z := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ v ∈ Y.basis, F x v * ∑ w ∈ Z.basis, G v w * Z.d w z :=
        Finset.sum_congr rfl fun v hv => by rw [hG v hv z hz]
    _ = ∑ w ∈ Z.basis, BasedComplex.comp Y.basis F G x w * Z.d w z := by
        simp only [BasedComplex.comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm

/-! ### Homotopies -/

theorem Homotopic.refl (F : C → C → R) : Homotopic X Y F F :=
  ⟨fun _ _ => 0, fun x _ z _ => by simp⟩

theorem Homotopic.symm {F F' : C → C → R} (h : Homotopic X Y F F') : Homotopic X Y F' F := by
  obtain ⟨S, hS⟩ := h
  refine ⟨fun x y => -S x y, fun x hx z hz => ?_⟩
  have := hS x hx z hz
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
  linear_combination -this

theorem Homotopic.trans {F F' F'' : C → C → R} (h₁ : Homotopic X Y F F')
    (h₂ : Homotopic X Y F' F'') : Homotopic X Y F F'' := by
  obtain ⟨S, hS⟩ := h₁
  obtain ⟨S', hS'⟩ := h₂
  refine ⟨fun x y => S x y + S' x y, fun x hx z hz => ?_⟩
  have e1 := hS x hx z hz
  have e2 := hS' x hx z hz
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  linear_combination e1 + e2

/-- Homotopy only depends on the matrix entries on the bases. -/
theorem Homotopic.congr {F F' F₁ F₁' : C → C → R}
    (e : ∀ x ∈ X.basis, ∀ z ∈ Y.basis, F₁ x z = F x z)
    (e' : ∀ x ∈ X.basis, ∀ z ∈ Y.basis, F₁' x z = F' x z) (h : Homotopic X Y F F') :
    Homotopic X Y F₁ F₁' := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun x hx z hz => by rw [e x hx z hz, e' x hx z hz]; exact hS x hx z hz⟩

/-- Precomposing a homotopy with a chain map. -/
theorem Homotopic.comp_left {A F F' : C → C → R} (hA : IsChainMap W X A)
    (h : Homotopic X Y F F') : Homotopic W Y (comp X.basis A F) (comp X.basis A F') := by
  obtain ⟨S, hS⟩ := h
  refine ⟨comp X.basis A S, fun x hx z hz => ?_⟩
  have e1 : comp X.basis A F x z - comp X.basis A F' x z =
      ∑ u ∈ X.basis, A x u * ∑ y ∈ Y.basis, S u y * Y.d y z +
        ∑ u ∈ X.basis, A x u * ∑ y ∈ X.basis, X.d u y * S y z := by
    unfold BasedComplex.comp
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← mul_sub, hS u hu z hz, mul_add]
  rw [e1]
  congr 1
  · simp only [BasedComplex.comp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · calc ∑ u ∈ X.basis, A x u * ∑ y ∈ X.basis, X.d u y * S y z
        = ∑ y ∈ X.basis, (∑ u ∈ X.basis, A x u * X.d u y) * S y z := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ y ∈ X.basis, (∑ v ∈ W.basis, W.d x v * A v y) * S y z :=
          Finset.sum_congr rfl fun y hy => by rw [hA x hx y hy]
      _ = ∑ v ∈ W.basis, W.d x v * comp X.basis A S v z := by
          simp only [BasedComplex.comp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm

/-- Postcomposing a homotopy with a chain map. -/
theorem Homotopic.comp_right {B F F' : C → C → R} (hB : IsChainMap Y Z B)
    (h : Homotopic X Y F F') : Homotopic X Z (comp Y.basis F B) (comp Y.basis F' B) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨comp Y.basis S B, fun x hx z hz => ?_⟩
  have e1 : comp Y.basis F B x z - comp Y.basis F' B x z =
      ∑ u ∈ Y.basis, S x u * ∑ y ∈ Y.basis, Y.d u y * B y z +
        ∑ u ∈ X.basis, X.d x u * ∑ y ∈ Y.basis, S u y * B y z := by
    unfold BasedComplex.comp
    rw [← Finset.sum_sub_distrib]
    calc ∑ y ∈ Y.basis, (F x y * B y z - F' x y * B y z)
        = ∑ y ∈ Y.basis, (∑ u ∈ Y.basis, S x u * Y.d u y + ∑ u ∈ X.basis, X.d x u * S u y) *
            B y z :=
          Finset.sum_congr rfl fun y hy => by rw [← sub_mul, hS x hx y hy]
      _ = _ := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          congr 1 <;> exact Finset.sum_comm
  rw [e1]
  congr 1
  calc ∑ u ∈ Y.basis, S x u * ∑ y ∈ Y.basis, Y.d u y * B y z
      = ∑ u ∈ Y.basis, S x u * ∑ w ∈ Z.basis, B u w * Z.d w z :=
        Finset.sum_congr rfl fun u hu => by rw [hB u hu z hz]
    _ = ∑ w ∈ Z.basis, comp Y.basis S B x w * Z.d w z := by
        simp only [BasedComplex.comp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm

/-- Being a chain map only depends on the matrix entries on the bases. -/
theorem IsChainMap.congr {F F' : C → C → R} (e : ∀ x ∈ X.basis, ∀ z ∈ Y.basis, F' x z = F x z)
    (h : IsChainMap X Y F) : IsChainMap X Y F' := by
  intro x hx z hz
  have h1 : ∑ y ∈ X.basis, X.d x y * F' y z = ∑ y ∈ X.basis, X.d x y * F y z :=
    Finset.sum_congr rfl fun y hy => by rw [e y hy z hz]
  have h2 : ∑ y ∈ Y.basis, F' x y * Y.d y z = ∑ y ∈ Y.basis, F x y * Y.d y z :=
    Finset.sum_congr rfl fun y hy => by rw [e x hx y hy]
  rw [h1, h2]
  exact h x hx z hz

/-! ### Homotopy equivalences -/

variable [DecidableEq C]

/-- `F : X → Y` is a chain homotopy equivalence: a chain map with a homotopy inverse. -/
def IsHomotopyEquivMap (X Y : BasedComplex R C) (F : C → C → R) : Prop :=
  IsChainMap X Y F ∧ ∃ G : C → C → R, IsChainMap Y X G ∧
    Homotopic X X (comp Y.basis F G) idMat ∧ Homotopic Y Y (comp X.basis G F) idMat

theorem IsHomotopyEquivMap.homotopyEquiv {F : C → C → R} (h : IsHomotopyEquivMap X Y F) :
    HomotopyEquiv X Y := by
  obtain ⟨hF, G, hG, hFG, hGF⟩ := h
  exact ⟨F, G, hF, hG, hFG, hGF⟩

theorem isHomotopyEquivMap_idMat (X : BasedComplex R C) : IsHomotopyEquivMap X X idMat := by
  have h : Homotopic X X (comp X.basis idMat idMat) idMat :=
    Homotopic.congr (fun x hx z _ => comp_idMat_left hx idMat z) (fun _ _ _ _ => rfl)
      (Homotopic.refl _)
  exact ⟨isChainMap_idMat X, idMat, isChainMap_idMat X, h, h⟩

/-- Being a homotopy equivalence only depends on the matrix entries on the bases. -/
theorem IsHomotopyEquivMap.congr {F F' : C → C → R}
    (e : ∀ x ∈ X.basis, ∀ z ∈ Y.basis, F' x z = F x z) (h : IsHomotopyEquivMap X Y F) :
    IsHomotopyEquivMap X Y F' := by
  obtain ⟨hF, G, hG, hFG, hGF⟩ := h
  refine ⟨hF.congr e, G, hG, hFG.congr (fun x hx z _ => ?_) (fun _ _ _ _ => rfl),
    hGF.congr (fun x _ z hz => ?_) (fun _ _ _ _ => rfl)⟩
  · exact Finset.sum_congr rfl fun y hy => by rw [e x hx y hy]
  · exact Finset.sum_congr rfl fun y hy => by rw [e y hy z hz]

/-- Homotopy equivalences compose: `(F₁ ≫ F₂) ≫ (G₂ ≫ G₁) = F₁ ≫ (F₂ ≫ G₂) ≫ G₁ ≃ F₁ ≫ G₁ ≃ id`. -/
theorem IsHomotopyEquivMap.comp {F₁ F₂ : C → C → R} (h₁ : IsHomotopyEquivMap X Y F₁)
    (h₂ : IsHomotopyEquivMap Y Z F₂) :
    IsHomotopyEquivMap X Z (BasedComplex.comp Y.basis F₁ F₂) := by
  obtain ⟨hF₁, G₁, hG₁, hFG₁, hGF₁⟩ := h₁
  obtain ⟨hF₂, G₂, hG₂, hFG₂, hGF₂⟩ := h₂
  refine ⟨hF₁.comp hF₂, BasedComplex.comp Y.basis G₂ G₁, hG₂.comp hG₁, ?_, ?_⟩
  · have step := (hFG₂.comp_right hG₁).comp_left hF₁
    refine (Homotopic.congr (fun x _ z _ => ?_) (fun x _ z _ => ?_) step).trans hFG₁
    · rw [comp_assoc, comp_assoc_fun Z.basis Y.basis F₂ G₂ G₁]
    · exact Finset.sum_congr rfl fun y hy => by rw [comp_idMat_left hy]
  · have step := (hGF₁.comp_right hF₂).comp_left hG₂
    refine (Homotopic.congr (fun x _ z _ => ?_) (fun x _ z _ => ?_) step).trans hGF₂
    · rw [comp_assoc, comp_assoc_fun X.basis Y.basis G₁ F₁ F₂]
    · exact Finset.sum_congr rfl fun y hy => by rw [comp_idMat_left hy]

/-! ### Homotopy equivalence is an equivalence relation -/

theorem HomotopyEquiv.refl (X : BasedComplex R C) : HomotopyEquiv X X :=
  (isHomotopyEquivMap_idMat X).homotopyEquiv

theorem HomotopyEquiv.symm (h : HomotopyEquiv X Y) : HomotopyEquiv Y X := by
  obtain ⟨F, G, hF, hG, hFG, hGF⟩ := h
  exact ⟨G, F, hG, hF, hGF, hFG⟩

theorem HomotopyEquiv.trans (h₁ : HomotopyEquiv X Y) (h₂ : HomotopyEquiv Y Z) :
    HomotopyEquiv X Z := by
  obtain ⟨F₁, G₁, hF₁, hG₁, hFG₁, hGF₁⟩ := h₁
  obtain ⟨F₂, G₂, hF₂, hG₂, hFG₂, hGF₂⟩ := h₂
  exact (IsHomotopyEquivMap.comp ⟨hF₁, G₁, hG₁, hFG₁, hGF₁⟩
    ⟨hF₂, G₂, hG₂, hFG₂, hGF₂⟩).homotopyEquiv

end BasedComplex

end DiscreteMorse.Cancellation
