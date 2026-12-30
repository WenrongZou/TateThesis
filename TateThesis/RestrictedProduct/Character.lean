/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

import Mathlib.Topology.Algebra.Monoid

/-!
# Additive characters of restricted products

Let `ψ i` be additive characters of `G i` such that `ψ i` is trivial on `B i` for all but finitely
many `i`. We define the character `x ↦ ∏ᶠ i, ψ i (x i)` of the restricted product
`Πʳ i, [G i, B i]`, and prove that it is continuous if all the `ψ i` are.

## Main definitions

* `RestrictedProduct.addChar ψ hψ`: the character `x ↦ ∏ᶠ i, ψ i (x i)`.
-/

@[expose] public section

open Filter
open scoped RestrictedProduct Topology

namespace RestrictedProduct

variable {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
  {S : ι → Type*} [∀ i, SetLike (S i) (G i)] [∀ i, AddSubgroupClass (S i) (G i)] {B : ∀ i, S i}
  {M : Type*} [CommMonoid M]

omit [∀ i, AddSubgroupClass (S i) (G i)] in
lemma hasFiniteMulSupport_addChar {ψ : ∀ i, AddChar (G i) M}
    (hψ : ∀ᶠ i in cofinite, ∀ x ∈ B i, ψ i x = 1) (x : Πʳ i, [G i, B i]) :
    (fun i ↦ ψ i (x i)).HasFiniteMulSupport :=
  (hψ.and x.eventually).mono fun _ hi ↦ hi.1 _ hi.2

/-- The character `x ↦ ∏ᶠ i, ψ i (x i)` of a restricted product, where `ψ i` is trivial on `B i`
for all but finitely many `i`. -/
noncomputable def addChar (ψ : ∀ i, AddChar (G i) M)
    (hψ : ∀ᶠ i in cofinite, ∀ x ∈ B i, ψ i x = 1) : AddChar (Πʳ i, [G i, B i]) M where
  toFun x := ∏ᶠ i, ψ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp_rw [add_apply, AddChar.map_add_eq_mul]
    exact finprod_mul_distrib (hasFiniteMulSupport_addChar hψ x) (hasFiniteMulSupport_addChar hψ y)

variable {ψ : ∀ i, AddChar (G i) M} (hψ : ∀ᶠ i in cofinite, ∀ x ∈ B i, ψ i x = 1)

lemma addChar_apply (x : Πʳ i, [G i, B i]) : addChar ψ hψ x = ∏ᶠ i, ψ i (x i) := rfl

lemma addChar_single [DecidableEq ι] (i : ι) (x : G i) :
    addChar ψ hψ (single B i x) = ψ i x := by
  rw [addChar_apply, finprod_eq_single _ i fun j hj ↦ ?_]
  · simp
  · simp [hj]

theorem continuous_addChar [∀ i, TopologicalSpace (G i)] [TopologicalSpace M] [ContinuousMul M]
    (h : ∀ i, Continuous (ψ i)) : Continuous (addChar ψ hψ) := by
  refine continuous_dom.mpr fun T hT ↦ ?_
  have hfin : ∀ᶠ i in cofinite, i ∈ T ∧ ∀ x ∈ B i, ψ i x = 1 :=
    Eventually.and (le_principal_iff.mp hT) hψ
  have key (x : Πʳ i, [G i, B i]_[𝓟 T]) :
      addChar ψ hψ (inclusion _ _ hT x) =
        ∏ i ∈ (eventually_cofinite.mp hfin).toFinset, ψ i (x i) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    exact fun ⟨hiT, hiB⟩ ↦ hi (hiB _ (eventually_principal.mp x.eventually i hiT))
  exact (continuous_finsetProd _ fun i _ ↦ (h i).comp (continuous_eval i)).congr
    fun x ↦ (key x).symm

end RestrictedProduct
