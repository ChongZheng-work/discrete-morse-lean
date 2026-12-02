/-
Copyright (c) 2026 Chong Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chong Zheng
-/
module

public import DiscreteMorse.Algebra.Graded
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# From graded based complexes to mathlib chain complexes

A based complex `X` over `R` that is graded by `deg : C → ℤ` and satisfies `∂ ∘ ∂ = 0` defines a
`ℤ`-indexed chain complex of free `R`-modules in mathlib's sense,
```
toChainComplex deg X : ChainComplex (ModuleCat R) ℤ,
(toChainComplex deg X).X n = R^{basis elements of degree n},
```
whose differentials are the blocks of the incidence matrix acting on row vectors.

* A chain map of based complexes gives a morphism of chain complexes (`toChainMap`); this is
  functorial on degree-zero maps (`toChainMap_comp`, `toChainMap_idMat`).
* A degree-one homotopy gives a `Homotopy` (`toHomotopy`).
* A degree-zero homotopy equivalence gives a `HomotopyEquiv` (`toHomotopyEquiv`), and hence
  isomorphisms of all homology modules (`toHomologyIso`).

The degree-zero inverse and degree-one homotopies needed for the last step come from
`BasedComplex.IsHomotopyEquivMap.graded`.
-/

@[expose] public section

namespace DiscreteMorse.Cancellation

open CategoryTheory

variable {R : Type*} [CommRing R] {C : Type*}

namespace BasedComplex

/-- `X` is a chain complex graded by `deg`: `∂` lowers `deg` by one and `∂ ∘ ∂ = 0`. -/
structure IsGradedComplex (deg : C → ℤ) (X : BasedComplex R C) : Prop where
  graded : IsGraded deg X
  differential : IsDifferential X.basis X.d

variable (deg : C → ℤ)

/-- The basis elements of degree `n`. -/
def cells (B : Finset C) (n : ℤ) : Finset C :=
  B.filter fun x => deg x = n

variable {deg} in
theorem mem_cells {B : Finset C} {n : ℤ} {x : C} : x ∈ cells deg B n ↔ x ∈ B ∧ deg x = n :=
  Finset.mem_filter

variable (R) in
/-- The free `R`-module on the basis elements of degree `n`. -/
abbrev chainGroup (B : Finset C) (n : ℤ) : ModuleCat R :=
  ModuleCat.of R (cells deg B n → R)

/-- The block of a matrix `F` from degree `m` to degree `n`. -/
def block (B₁ B₂ : Finset C) (F : C → C → R) (m n : ℤ) :
    Matrix (cells deg B₁ m) (cells deg B₂ n) R :=
  fun x y => F x y

variable [DecidableEq C]

/-- A matrix acting on row vectors, `x ↦ x ⬝ M`, as a morphism of free modules. -/
noncomputable def matHom {B₁ B₂ : Finset C} {m n : ℤ}
    (M : Matrix (cells deg B₁ m) (cells deg B₂ n) R) :
    chainGroup R deg B₁ m ⟶ chainGroup R deg B₂ n :=
  ModuleCat.ofHom M.toLinearMapRight'

variable {deg}

/-! ### Matrices and morphisms -/

theorem matHom_comp {B₁ B₂ B₃ : Finset C} {m k n : ℤ}
    (M : Matrix (cells deg B₁ m) (cells deg B₂ k) R)
    (N : Matrix (cells deg B₂ k) (cells deg B₃ n) R) :
    matHom deg M ≫ matHom deg N = matHom deg (M * N) := by
  rw [matHom, matHom, matHom, Matrix.toLinearMapRight'_mul, ModuleCat.ofHom_comp]

theorem matHom_add {B₁ B₂ : Finset C} {m n : ℤ}
    (M N : Matrix (cells deg B₁ m) (cells deg B₂ n) R) :
    matHom deg M + matHom deg N = matHom deg (M + N) := by
  rw [matHom, matHom, matHom, map_add, ModuleCat.ofHom_add]

theorem matHom_zero {B₁ B₂ : Finset C} {m n : ℤ} :
    matHom deg (0 : Matrix (cells deg B₁ m) (cells deg B₂ n) R) = 0 := by
  rw [matHom, map_zero, ModuleCat.ofHom_zero]

theorem matHom_one {B : Finset C} {n : ℤ} :
    matHom deg (1 : Matrix (cells deg B n) (cells deg B n) R) = 𝟙 _ := by
  rw [matHom, Matrix.toLinearMapRight'_one, ModuleCat.ofHom_id]

omit [DecidableEq C] in
/-- Multiplying blocks computes the block of the composite, provided only the middle degree `k`
contributes. -/
theorem block_mul {B₁ B₂ B₃ : Finset C} {F G : C → C → R} {m k n : ℤ}
    (h : ∀ x ∈ cells deg B₁ m, ∀ y ∈ B₂, ∀ z ∈ cells deg B₃ n, F x y * G y z ≠ 0 → deg y = k) :
    block deg B₁ B₂ F m k * block deg B₂ B₃ G k n = block deg B₁ B₃ (comp B₂ F G) m n := by
  ext x z
  simp only [Matrix.mul_apply, block, comp]
  rw [Finset.sum_coe_sort (cells deg B₂ k) fun y => F x y * G y z, cells, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hd : deg y = k
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd]
    by_contra hne
    exact hd (h x x.2 y hy z z.2 (Ne.symm hne))

omit [DecidableEq C] in
theorem block_eq_zero {B₁ B₂ : Finset C} {F : C → C → R} {m n : ℤ}
    (h : ∀ x ∈ cells deg B₁ m, ∀ y ∈ cells deg B₂ n, F x y = 0) :
    block deg B₁ B₂ F m n = 0 := by
  ext x y
  exact h x x.2 y y.2

theorem block_idMat {B : Finset C} {n : ℤ} : block deg B B (idMat : C → C → R) n n = 1 := by
  ext x y
  rw [Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [block, idMat]
  · rw [ite_eq_right hxy]
    simp only [block, idMat]
    rw [ite_eq_right fun h => hxy (Subtype.ext h)]

variable {X Y : BasedComplex R C}

omit [DecidableEq C] in
theorem block_mul_d_left (hX : IsGraded deg X) (G : C → C → R) (m k : ℤ) (hmk : m = k + 1)
    {B : Finset C} {n : ℤ} :
    block deg X.basis X.basis X.d m k * block deg X.basis B G k n =
      block deg X.basis B (comp X.basis X.d G) m n :=
  block_mul fun x hx y _ _ _ hne => by
    have := hX x y (left_ne_zero_of_mul hne)
    rw [(mem_cells.mp hx).2] at this
    omega

omit [DecidableEq C] in
theorem block_mul_d_right (hY : IsGraded deg Y) (F : C → C → R) (k n : ℤ) (hkn : k = n + 1)
    {B : Finset C} {m : ℤ} :
    block deg B Y.basis F m k * block deg Y.basis Y.basis Y.d k n =
      block deg B Y.basis (comp Y.basis F Y.d) m n :=
  block_mul fun _ _ y _ z hz hne => by
    have := hY y z (right_ne_zero_of_mul hne)
    rw [(mem_cells.mp hz).2] at this
    omega

omit [DecidableEq C] in
theorem block_mul_degZero {F : C → C → R} (hF : DegZero deg F) (G : C → C → R)
    {B₁ B₂ B₃ : Finset C} {m n : ℤ} :
    block deg B₁ B₂ F m m * block deg B₂ B₃ G m n = block deg B₁ B₃ (comp B₂ F G) m n :=
  block_mul fun x hx y _ _ _ hne => by
    have := hF x y (left_ne_zero_of_mul hne)
    rw [(mem_cells.mp hx).2] at this
    omega

omit [DecidableEq C] in
theorem block_mul_degOne {S : C → C → R} (hS : DegOne deg S) (G : C → C → R) (m k : ℤ)
    (hk : k = m + 1) {B₁ B₂ B₃ : Finset C} {n : ℤ} :
    block deg B₁ B₂ S m k * block deg B₂ B₃ G k n = block deg B₁ B₃ (comp B₂ S G) m n :=
  block_mul fun x hx y _ _ _ hne => by
    have := hS x y (left_ne_zero_of_mul hne)
    rw [(mem_cells.mp hx).2] at this
    omega

/-! ### Chain complexes -/

variable (deg) in
/-- The `ℤ`-indexed chain complex of free `R`-modules defined by a graded based complex. In
degree `n` it is free on the basis elements of degree `n`. -/
noncomputable abbrev toChainComplex (X : BasedComplex R C) (hX : IsGradedComplex deg X) :
    ChainComplex (ModuleCat R) ℤ :=
  ChainComplex.of (chainGroup R deg X.basis)
    (fun n => matHom deg (block deg X.basis X.basis X.d (n + 1) n)) fun n => by
      rw [matHom_comp, block_mul_d_left hX.graded X.d (n + 1 + 1) (n + 1) rfl,
        block_eq_zero (F := comp X.basis X.d X.d) (fun x hx z hz =>
          hX.differential x (mem_cells.mp hx).1 z (mem_cells.mp hz).1), matHom_zero]

theorem toChainComplex_X (hX : IsGradedComplex deg X) (n : ℤ) :
    (toChainComplex deg X hX).X n = chainGroup R deg X.basis n :=
  rfl

/-- The differential of `toChainComplex` is the corresponding block of `∂`, in all degrees. -/
theorem toChainComplex_d (hX : IsGradedComplex deg X) (i j : ℤ) :
    (toChainComplex deg X hX).d i j = matHom deg (block deg X.basis X.basis X.d i j) := by
  by_cases h : i = j + 1
  · subst h
    exact ChainComplex.of_d (V := ModuleCat R) (chainGroup R deg X.basis)
      (fun n => matHom deg (block deg X.basis X.basis X.d (n + 1) n)) j
  · have hb : block deg X.basis X.basis X.d i j = 0 := block_eq_zero fun x hx y hy => by
      by_contra hne
      have := hX.graded x y hne
      rw [(mem_cells.mp hx).2, (mem_cells.mp hy).2] at this
      exact h this
    rw [hb, matHom_zero]
    exact ChainComplex.of_d_ne (V := ModuleCat R) (chainGroup R deg X.basis)
      (fun n => matHom deg (block deg X.basis X.basis X.d (n + 1) n)) h

variable (deg) in
/-- A chain map of based complexes as a morphism of chain complexes. -/
noncomputable def toChainMap (hX : IsGradedComplex deg X) (hY : IsGradedComplex deg Y)
    (F : C → C → R) (hF : IsChainMap X Y F) :
    toChainComplex deg X hX ⟶ toChainComplex deg Y hY :=
  ChainComplex.ofHom (fun n => matHom deg (block deg X.basis Y.basis F n n)) fun n => by
    rw [toChainComplex_d, toChainComplex_d, matHom_comp, matHom_comp,
      block_mul_d_right hY.graded F (n + 1) n rfl, block_mul_d_left hX.graded F (n + 1) n rfl]
    congr 1
    ext x z
    exact (hF x (mem_cells.mp x.2).1 z (mem_cells.mp z.2).1).symm

theorem toChainMap_f (hX : IsGradedComplex deg X) (hY : IsGradedComplex deg Y)
    (F : C → C → R) (hF : IsChainMap X Y F) (n : ℤ) :
    (toChainMap deg hX hY F hF).f n = matHom deg (block deg X.basis Y.basis F n n) :=
  rfl

/-- `toChainMap` is functorial on degree-zero maps. -/
theorem toChainMap_comp {Z : BasedComplex R C} (hX : IsGradedComplex deg X)
    (hY : IsGradedComplex deg Y) (hZ : IsGradedComplex deg Z) {F G : C → C → R}
    (hF : IsChainMap X Y F) (hG : IsChainMap Y Z G) (hFdeg : DegZero deg F) :
    toChainMap deg hX hY F hF ≫ toChainMap deg hY hZ G hG =
      toChainMap deg hX hZ (comp Y.basis F G) (hF.comp hG) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.comp_f, toChainMap_f, toChainMap_f, toChainMap_f, matHom_comp,
    block_mul_degZero hFdeg]

theorem toChainMap_idMat (hX : IsGradedComplex deg X) :
    toChainMap deg hX hX idMat (isChainMap_idMat X) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.id_f, toChainMap_f, block_idMat, matHom_one]

variable (deg) in
/-- A degree-one homotopy between chain maps of based complexes as a `Homotopy` of morphisms of
chain complexes. -/
noncomputable def toHomotopy (hX : IsGradedComplex deg X) (hY : IsGradedComplex deg Y)
    {F F' : C → C → R} (hF : IsChainMap X Y F) (hF' : IsChainMap X Y F')
    (h : GradedHomotopic deg X Y F F') :
    Homotopy (toChainMap deg hX hY F hF) (toChainMap deg hX hY F' hF') where
  hom i j := matHom deg (block deg X.basis Y.basis (Classical.choose h) i j)
  zero i j hij := by
    have hb : block deg X.basis Y.basis (Classical.choose h) i j = 0 :=
      block_eq_zero fun x hx y hy => by
        by_contra hne
        have := (Classical.choose_spec h).1 x y hne
        rw [(mem_cells.mp hx).2, (mem_cells.mp hy).2] at this
        exact hij (by simp only [ComplexShape.down_Rel]; omega)
    show matHom deg (block deg X.basis Y.basis (Classical.choose h) i j) = 0
    rw [hb, matHom_zero]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    rw [toChainComplex_d, toChainComplex_d, toChainMap_f, toChainMap_f, matHom_comp, matHom_comp,
      block_mul_d_left hX.graded _ i (i - 1) (by ring),
      block_mul_d_right hY.graded _ (i + 1) i rfl, matHom_add, matHom_add]
    congr 1
    ext x z
    have := (Classical.choose_spec h).2 x (mem_cells.mp x.2).1 z (mem_cells.mp z.2).1
    simp only [Matrix.add_apply, block, comp]
    linear_combination this

variable (deg) in
/-- **A degree-zero homotopy equivalence of graded based complexes is a homotopy equivalence of
chain complexes in mathlib's sense.** The forward map is `toChainMap F`. -/
noncomputable def toHomotopyEquiv (hX : IsGradedComplex deg X) (hY : IsGradedComplex deg Y)
    {F : C → C → R} (hF : IsHomotopyEquivMap X Y F) (hFdeg : DegZero deg F) :
    _root_.HomotopyEquiv (toChainComplex deg X hX) (toChainComplex deg Y hY) :=
  have e := hF.graded hX.graded hY.graded hFdeg
  { hom := toChainMap deg hX hY F hF.1
    inv := toChainMap deg hY hX (Classical.choose e) (Classical.choose_spec e).2.1
    homotopyHomInvId :=
      (Homotopy.ofEq (toChainMap_comp hX hY hX hF.1 _ hFdeg)).trans
        ((toHomotopy deg hX hX _ _ (Classical.choose_spec e).2.2.1).trans
          (Homotopy.ofEq (toChainMap_idMat hX)))
    homotopyInvHomId :=
      (Homotopy.ofEq (toChainMap_comp hY hX hY _ hF.1 (Classical.choose_spec e).1)).trans
        ((toHomotopy deg hY hY _ _ (Classical.choose_spec e).2.2.2).trans
          (Homotopy.ofEq (toChainMap_idMat hY))) }

theorem toHomotopyEquiv_hom (hX : IsGradedComplex deg X) (hY : IsGradedComplex deg Y)
    {F : C → C → R} (hF : IsHomotopyEquivMap X Y F) (hFdeg : DegZero deg F) :
    (toHomotopyEquiv deg hX hY hF hFdeg).hom = toChainMap deg hX hY F hF.1 :=
  rfl

variable (deg) in
/-- The isomorphisms of homology modules induced by a degree-zero homotopy equivalence. -/
noncomputable def toHomologyIso (hX : IsGradedComplex deg X) (hY : IsGradedComplex deg Y)
    {F : C → C → R} (hF : IsHomotopyEquivMap X Y F) (hFdeg : DegZero deg F) (n : ℤ) :
    (toChainComplex deg X hX).homology n ≅ (toChainComplex deg Y hY).homology n :=
  (toHomotopyEquiv deg hX hY hF hFdeg).toHomologyIso n

/-- The homology of `toChainComplex` vanishes in every degree without basis elements. -/
theorem isZero_homology_of_cells_eq_empty (hX : IsGradedComplex deg X) {n : ℤ}
    (h : cells deg X.basis n = ∅) : Limits.IsZero ((toChainComplex deg X hX).homology n) := by
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  have : Subsingleton (cells deg X.basis n → R) := ⟨fun _ _ => funext fun x =>
    absurd x.2 (Finset.eq_empty_iff_forall_notMem.mp h _)⟩
  exact ModuleCat.isZero_of_subsingleton (chainGroup R deg X.basis n)

end BasedComplex

end DiscreteMorse.Cancellation
