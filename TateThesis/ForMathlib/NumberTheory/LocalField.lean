/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# A criterion for nonarchimedean local fields

Let `K` be a field with a valuative topology. We show that `K` is a nonarchimedean local field if
and only if it is complete and its ring of integers is a discrete valuation ring with finite residue
field. Mathlib has the corresponding criterion for local compactness only in terms of `Valued`.

## Main results

* `Valuation.isCompact_integer`: the ring of integers is compact.
* `IsNonarchimedeanLocalField.of_valuation`: the criterion for a chosen compatible valuation.
-/

@[expose] public section

open ValuativeRel IsLocalRing Topology

lemma IsDiscreteValuationRing.finite_quotient {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)] {I : Ideal R} (hI : I ≠ ⊥) :
    Finite (R ⧸ I) := by
  obtain ⟨n, rfl⟩ := exists_maximalIdeal_pow_eq_of_principal R
    (IsPrincipalIdealRing.principal _) I hI
  infer_instance

variable {K Γ₀ : Type*} [Field K] [ValuativeRel K] [LinearOrderedCommGroupWithZero Γ₀]

theorem Valuation.exists_closedBall_subset_of_mem_nhds_zero [TopologicalSpace K]
    [IsValuativeTopology K] (v : Valuation K Γ₀) [v.Compatible] [IsDiscreteValuationRing v.integer]
    {U : Set K} (hU : U ∈ 𝓝 0) : ∃ c : v.integer, c ≠ 0 ∧ {x | v x ≤ v c} ⊆ U := by
  obtain ⟨γ, hγ, hU⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp hU
  obtain ⟨a, rfl⟩ := valuation_surjective γ
  have ha : a ≠ 0 := by simpa using hγ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible v.integer
  have hϖ1 : v ϖ < 1 := integer.v_irreducible_lt_one hϖ
  suffices ∃ c : v.integer, c ≠ 0 ∧ v c < v a from this.imp fun c hc ↦ ⟨hc.1, fun x hx ↦
    hU ((ValuativeRel.isEquiv (valuation K) v).lt_iff_lt.mpr (lt_of_le_of_lt hx hc.2))⟩
  obtain h | h := le_total (v a) 1
  · exact ⟨⟨a, h⟩ * ϖ, mul_ne_zero (by simpa [Subtype.ext_iff] using ha) hϖ.ne_zero,
      by simpa using mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr ha)) hϖ1⟩
  · exact ⟨ϖ, hϖ.ne_zero, hϖ1.trans_le h⟩

variable [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K]

namespace Valuation

variable (v : Valuation K Γ₀) [v.Compatible] [IsDiscreteValuationRing v.integer]
  [Finite (ResidueField v.integer)]

theorem totallyBounded_integer : TotallyBounded (v.integer : Set K) := by
  refine totallyBounded_iff_subset_finite_iUnion_nhds_zero.mpr fun U hU ↦ ?_
  obtain ⟨c, hc, hU⟩ := v.exists_closedBall_subset_of_mem_nhds_zero hU
  have := IsDiscreteValuationRing.finite_quotient (I := Ideal.span {c}) (by simpa)
  refine ⟨_, Set.finite_range fun q : v.integer ⧸ Ideal.span {c} ↦ (q.out : K), fun x hx ↦ ?_⟩
  let q := Ideal.Quotient.mk (Ideal.span {c}) ⟨x, hx⟩
  have h : q.out - ⟨x, hx⟩ ∈ Ideal.span {c} := Ideal.Quotient.eq.mp (Quotient.out_eq q)
  rw [← SetLike.mem_coe, integer.coe_span_singleton_eq_setOfPred_le_v_coe] at h
  refine Set.mem_iUnion₂.mpr ⟨_, ⟨q, rfl⟩, Set.mem_vadd_set_iff_neg_vadd_mem.mpr (hU ?_)⟩
  simpa [neg_add_eq_sub, v.map_sub_swap x] using h

theorem isCompact_integer [CompleteSpace K] : IsCompact (v.integer : Set K) :=
  v.totallyBounded_integer.isCompact_of_isClosed isClosed_integer

end Valuation

namespace IsNonarchimedeanLocalField

theorem of_valuation [CompleteSpace K] (v : Valuation K Γ₀) [v.Compatible]
    [h : IsDiscreteValuationRing v.integer] [Finite (ResidueField v.integer)] :
    IsNonarchimedeanLocalField K where
  toLocallyCompactSpace := v.isCompact_integer.locallyCompactSpace_of_mem_nhds_of_addGroup
    (Valuation.isOpen_integer.mem_nhds v.integer.zero_mem)
  toIsNontrivial := (isNontrivial_iff_isNontrivial v).mpr <|
    v.isNontrivial_iff_not_a_field.mpr h.not_a_field

variable (K) in
theorem iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField :
    IsNonarchimedeanLocalField K ↔
      CompleteSpace K ∧ IsDiscreteValuationRing 𝒪[K] ∧ Finite 𝓀[K] :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩,
    fun ⟨_, _, _⟩ ↦ of_valuation (valuation K)⟩

end IsNonarchimedeanLocalField
