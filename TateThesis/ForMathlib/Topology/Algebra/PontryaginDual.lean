/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Pontryagin duality

Let `G` be a locally compact Hausdorff abelian group. We state that the canonical map from `G` to
its double Pontryagin dual is an isomorphism of topological groups, and deduce that the characters
of `G` which are trivial on a closed subgroup `K` separate the points outside `K` from `K`.

The declarations have the same names and statements as in the project `PontryaginDuality`, branch
`Bourbaki`, files `Duality/Multiplicative.lean` and `Duality/Pairing.lean`. The duality theorem is
proved there; here `isInducing_doubleDualEmb` and `doubleDualEmb_bijective` are `sorry`.

## Main definitions

* `PontryaginDual.doubleDualEmb A`: the canonical continuous homomorphism from a locally compact
  monoid `A` to its double Pontryagin dual.
* `PontryaginDual.doubleDualEquiv G`: the canonical isomorphism of topological groups
  `G ≃ₜ* PontryaginDual (PontryaginDual G)`.
-/

@[expose] public section

open Topology

namespace PontryaginDual

section Monoid

variable (A : Type*) [Monoid A] [TopologicalSpace A]

instance : ContinuousEvalConst (PontryaginDual A) A Circle :=
  inferInstanceAs (ContinuousEvalConst (A →ₜ* Circle) A Circle)

instance [LocallyCompactSpace A] : ContinuousEval (PontryaginDual A) A Circle :=
  inferInstanceAs (ContinuousEval (A →ₜ* Circle) A Circle)

variable [LocallyCompactSpace A]

/-- The canonical continuous homomorphism from a locally compact monoid to its double Pontryagin
dual, sending `a` to the evaluation `χ ↦ χ a`. -/
noncomputable def doubleDualEmb : A →ₜ* PontryaginDual (PontryaginDual A) where
  toFun a :=
    ⟨{ toFun := fun χ ↦ χ a, map_one' := rfl, map_mul' := fun _ _ ↦ rfl },
      continuous_eval_const a⟩
  map_one' := PontryaginDual.ext fun χ ↦ _root_.map_one χ
  map_mul' a b := PontryaginDual.ext fun χ ↦ _root_.map_mul χ a b
  continuous_toFun :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry _
      (continuous_eval.comp continuous_swap)

variable {A}

@[simp]
theorem doubleDualEmb_apply (a : A) (χ : PontryaginDual A) : doubleDualEmb A a χ = χ a :=
  rfl

end Monoid

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

theorem isInducing_doubleDualEmb : IsInducing (doubleDualEmb G) := by
  sorry

variable [T2Space G]

theorem doubleDualEmb_bijective : Function.Bijective (doubleDualEmb G) := by
  sorry

/-- **Pontryagin duality**: a locally compact Hausdorff abelian group is canonically isomorphic,
as a topological group, to its double Pontryagin dual. -/
noncomputable def doubleDualEquiv : G ≃ₜ* PontryaginDual (PontryaginDual G) where
  __ := MulEquiv.ofBijective (doubleDualEmb G) (doubleDualEmb_bijective G)
  continuous_toFun := map_continuous (doubleDualEmb G)
  continuous_invFun :=
    ((Equiv.ofBijective _ (doubleDualEmb_bijective G)).toHomeomorphOfIsInducing
      (isInducing_doubleDualEmb G)).symm.continuous

variable {G}

@[simp]
theorem coe_doubleDualEquiv : ⇑(doubleDualEquiv G) = doubleDualEmb G :=
  rfl

theorem doubleDualEquiv_apply (x : G) (χ : PontryaginDual G) : doubleDualEquiv G x χ = χ x :=
  rfl

theorem exists_apply_ne_one {x : G} (hx : x ≠ 1) : ∃ χ : PontryaginDual G, χ x ≠ 1 := by
  by_contra! h
  exact hx ((doubleDualEmb_bijective G).injective (PontryaginDual.ext fun χ ↦
    (h χ).trans (_root_.map_one χ).symm))

omit [T2Space G] in
theorem exists_apply_ne_one_of_notMem {K : Subgroup G} (hK : IsClosed (K : Set G)) {x : G}
    (hx : x ∉ K) : ∃ χ : PontryaginDual G, (∀ y ∈ K, χ y = 1) ∧ χ x ≠ 1 := by
  have := hK
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one (mt (QuotientGroup.eq_one_iff (N := K) x).mp hx)
  refine ⟨map ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩ χ, fun y hy ↦ ?_, hχ⟩
  exact (congrArg χ ((QuotientGroup.eq_one_iff y).mpr hy)).trans (_root_.map_one χ)

end PontryaginDual
