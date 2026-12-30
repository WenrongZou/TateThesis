/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import TateThesis.ForMathlib.Topology.Algebra.PontryaginDual
public import TateThesis.LocalTheory.AdditiveCharacter

import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TateThesis.ForMathlib.Topology.Algebra.Group.LocallyCompactSubgroup

/-!
# Self-duality of nonarchimedean local fields

Let `F` be a nonarchimedean local field and `ψ` a nontrivial continuous character of `F`. We show
that `a ↦ (x ↦ ψ (a * x))` is an isomorphism of topological groups from `F` to its Pontryagin dual.
In particular every continuous character of `F` is of the form `x ↦ ψ (a * x)` for a unique `a`.

The image is dense by Pontryagin duality, which is stated without proof in
`TateThesis.ForMathlib.Topology.Algebra.PontryaginDual`, and it is closed because `F` is locally
compact.

## Main definitions

* `AddChar.mulShiftDual ψ hψ`: the continuous homomorphism `a ↦ (x ↦ ψ (a * x))` from `R` to its
  Pontryagin dual.
* `AddChar.pontryaginDualEquiv hψ h1`: the isomorphism of `F` with its Pontryagin dual given by `ψ`.

## Main results

* `AddChar.denseRange_mulShiftDual`: the image of `F` in its Pontryagin dual is dense, for every
  locally compact Hausdorff field `F`.
* `AddChar.isInducing_mulShiftDual`: `F` has the topology induced from its Pontryagin dual.
* `AddChar.exists_eq_mulShift`: every continuous character of `F` is of the form `x ↦ ψ (a * x)`.
-/

@[expose] public section

open ValuativeRel Topology

namespace AddChar

section Dual

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- For a continuous character `ψ` of `R`, the homomorphism `a ↦ (x ↦ ψ (a * x))` from the additive
group of `R` to its Pontryagin dual. -/
noncomputable def mulShiftDual (ψ : AddChar R Circle) (hψ : Continuous ψ) :
    Multiplicative R →ₜ* PontryaginDual (Multiplicative R) where
  toFun a := ⟨(mulShift ψ a.toAdd).toMonoidHom, hψ.comp (continuous_const_mul a.toAdd)⟩
  map_one' := PontryaginDual.ext fun _ ↦
    (congrArg ψ (zero_mul _)).trans ψ.map_zero_eq_one
  map_mul' _ _ := PontryaginDual.ext fun _ ↦
    (congrArg ψ (add_mul _ _ _)).trans (ψ.map_add_eq_mul _ _)
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _
    (hψ.comp (continuous_mul (M := R)))

@[simp]
lemma mulShiftDual_apply (ψ : AddChar R Circle) (hψ : Continuous ψ) (a x : Multiplicative R) :
    mulShiftDual ψ hψ a x = ψ (a.toAdd * x.toAdd) := rfl

end Dual

section Field

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {ψ : AddChar F Circle}
  (hψ : Continuous ψ) (h1 : ψ ≠ 1)

include h1 in
theorem injective_mulShiftDual : Function.Injective (mulShiftDual ψ hψ) := by
  refine fun a b h ↦ to_mulShift_inj_of_isPrimitive (IsPrimitive.of_ne_one h1) ?_
  exact DFunLike.ext _ _ fun x ↦ congr($h (.ofAdd x))

include h1 in
theorem denseRange_mulShiftDual [LocallyCompactSpace F] [T2Space F] :
    DenseRange (mulShiftDual ψ hψ) := by
  have : T2Space (Multiplicative F) := ‹T2Space F›
  by_contra h
  obtain ⟨χ, hχ⟩ := not_forall.mp h
  let H := (mulShiftDual ψ hψ).toMonoidHom.range.topologicalClosure
  obtain ⟨ξ, hξ, hξχ⟩ := PontryaginDual.exists_apply_ne_one_of_notMem (K := H)
    (Subgroup.isClosed_topologicalClosure _) hχ
  obtain ⟨b, rfl⟩ := (PontryaginDual.doubleDualEmb_bijective (Multiplicative F)).surjective ξ
  obtain rfl : b = 1 := injective_mulShiftDual hψ h1 <| PontryaginDual.ext fun a ↦ by
    simpa [mul_comm] using hξ _ (Subgroup.le_topologicalClosure _ ⟨a, rfl⟩)
  exact hξχ (map_one χ)

end Field

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ψ χ : AddChar F Circle}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma valuation_lt_of_forall_mul_ne {a t : F} {γ : ValueGroupWithZero F} (hγ : γ ≠ 0)
    (h : ∀ y, valuation F y ≤ valuation F t / γ → ψ (a * y) ≠ ψ t) : valuation F a < γ := by
  by_contra! hle
  have ha : a ≠ 0 := by rintro rfl; simp [hγ] at hle
  refine h (t / a) ?_ (by rw [mul_div_cancel₀ t ha])
  rw [map_div₀]
  exact div_le_div_of_nonneg_left zero_le (pos_iff_ne_zero.mpr hγ) hle

variable (hψ : Continuous ψ) (h1 : ψ ≠ 1)

include h1 in
theorem isInducing_mulShiftDual : IsInducing (mulShiftDual ψ hψ) := by
  refine IsTopologicalGroup.isInducing_iff_nhds_one.mpr (le_antisymm ?_ fun U hU ↦ ?_)
  · exact ((mulShiftDual ψ hψ).continuous_toFun.tendsto' 1 1 (map_one (mulShiftDual ψ hψ))).le_comap
  obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp h1
  obtain ⟨γ, hγ0, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp hU
  let C : Set (Multiplicative F) := {y | valuation F y.toAdd ≤ valuation F t / γ}
  let W : Set (PontryaginDual (Multiplicative F)) := {χ | Set.MapsTo χ C {ψ t}ᶜ}
  have hC : IsCompact C := IsNonarchimedeanLocalField.isCompact_closedBall F _
  have hW : IsOpen W :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hC isOpen_compl_singleton)
  refine Filter.mem_comap.mpr ⟨W, hW.mem_nhds fun y _ ↦ Ne.symm ht, fun a ha ↦ hγ ?_⟩
  exact valuation_lt_of_forall_mul_ne (ψ := ψ) hγ0 fun y hy ↦ ha (x := .ofAdd y) hy

include h1 in
theorem isClosed_range_mulShiftDual : IsClosed (Set.range (mulShiftDual ψ hψ)) :=
  (mulShiftDual ψ hψ).toMonoidHom.isClosed_range_of_isEmbedding
    ⟨isInducing_mulShiftDual hψ h1, injective_mulShiftDual hψ h1⟩

include h1 in
theorem surjective_mulShiftDual : Function.Surjective (mulShiftDual ψ hψ) :=
  Set.range_eq_univ.mp <| (isClosed_range_mulShiftDual hψ h1).closure_eq.symm.trans
    (denseRange_mulShiftDual hψ h1).closure_range

include hψ h1 in
theorem exists_eq_mulShift (hχ : Continuous χ) : ∃ a, χ = mulShift ψ a := by
  obtain ⟨a, ha⟩ := surjective_mulShiftDual hψ h1 ⟨χ.toMonoidHom, hχ⟩
  exact ⟨a.toAdd, DFunLike.ext _ _ fun x ↦ congr($ha (.ofAdd x)).symm⟩

/-- A nontrivial continuous character `ψ` of a nonarchimedean local field `F` identifies `F` with
its Pontryagin dual, by `a ↦ (x ↦ ψ (a * x))`. -/
noncomputable def pontryaginDualEquiv (hψ : Continuous ψ) (h1 : ψ ≠ 1) :
    Multiplicative F ≃ₜ* PontryaginDual (Multiplicative F) :=
  let e := MulEquiv.ofBijective (mulShiftDual ψ hψ)
    ⟨injective_mulShiftDual hψ h1, surjective_mulShiftDual hψ h1⟩
  { e, e.toEquiv.toHomeomorphOfIsInducing (isInducing_mulShiftDual hψ h1) with }

@[simp]
lemma pontryaginDualEquiv_apply (hψ : Continuous ψ) (h1 : ψ ≠ 1) (a x : Multiplicative F) :
    pontryaginDualEquiv hψ h1 a x = ψ (a.toAdd * x.toAdd) := rfl

end AddChar
