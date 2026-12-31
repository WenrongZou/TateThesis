/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Trace.Basic
public import TateThesis.ForMathlib.NumberTheory.Padics.RingHom
public import TateThesis.ForMathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local fields of characteristic zero as `ℚ_[p]`-algebras

A nonarchimedean local field `F` of characteristic zero and residue characteristic `p` is, in a
unique way, a topological `ℚ_[p]`-algebra, and it is finite over `ℚ_[p]`.

## Main definitions

* `IsNonarchimedeanLocalField.residueChar F`: the residue characteristic of `F`.
* `IsNonarchimedeanLocalField.padicAlgebra F p`: the `ℚ_[p]`-algebra structure on `F`.

## Main results

* `IsNonarchimedeanLocalField.finiteDimensional_padic`: `F` is finite over `ℚ_[p]`.
* `IsNonarchimedeanLocalField.isIntegral_of_mem_integer`: `𝒪[F]` is integral over `ℤ_[p]`.
* `IsNonarchimedeanLocalField.norm_trace_le_one`: the trace maps `𝒪[F]` into `ℤ_[p]`.
-/

@[expose] public section

open ValuativeRel
open scoped Topology

namespace IsNonarchimedeanLocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {p : ℕ} [hp : Fact p.Prime]

section

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]

lemma valuation_intCast_le_one (n : ℤ) : valuation F n ≤ 1 :=
  intCast_mem (valuation F).integer n

end

omit hp in
lemma isTopologicallyNilpotent_natCast (h : valuation F p < 1) :
    IsTopologicallyNilpotent (p : F) := by
  refine (IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_right_iff.mpr fun γ hγ ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt₀ h (Units.mk0 γ hγ)
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  simpa using (pow_le_pow_right_of_le_one h.le hm).trans_lt hn

variable [CharZero F]

variable (F p) in
/-- The continuous embedding `ℚ_[p] → F` into a local field of characteristic zero and residue
characteristic `p`. -/
noncomputable def padicRingHom (h : valuation F p < 1) : ℚ_[p] →+* F :=
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  Padic.castRingHom (isTopologicallyNilpotent_natCast h)
    (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit

lemma continuous_padicRingHom (h : valuation F p < 1) : Continuous (padicRingHom F p h) :=
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  Padic.continuous_castRingHom _ _

variable (F p) in
/-- A local field of characteristic zero and residue characteristic `p` is a `ℚ_[p]`-algebra. -/
@[instance_reducible]
noncomputable def padicAlgebra (h : valuation F p < 1) : Algebra ℚ_[p] F :=
  (padicRingHom F p h).toAlgebra

lemma padicAlgebra_continuousSMul (h : valuation F p < 1) :
    letI := padicAlgebra F p h
    ContinuousSMul ℚ_[p] F :=
  letI := padicAlgebra F p h
  continuousSMul_of_algebraMap _ _ (continuous_padicRingHom h)

section Algebra

variable [Algebra ℚ_[p] F] [ContinuousSMul ℚ_[p] F]

variable (F p) in
include p in
omit [CharZero F] in
theorem finiteDimensional_padic : FiniteDimensional ℚ_[p] F :=
  .of_locallyCompactSpace ℚ_[p]

variable (F p) in
omit [CharZero F] in
theorem valuation_natCast_lt_one : valuation F p < 1 := by
  have h : Filter.Tendsto (fun n : ℕ ↦ algebraMap ℚ_[p] F (p ^ n)) Filter.atTop (𝓝 0) := by
    rw [← map_zero (algebraMap ℚ_[p] F)]
    exact (continuous_algebraMap ℚ_[p] F).continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)
  obtain ⟨n, hn⟩ := (((IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_right_iff.mp h) 1
    one_ne_zero).exists
  simp only [map_pow, map_natCast, Set.mem_ofPred_eq] at hn
  exact lt_of_not_ge fun h1 ↦ hn.not_ge (one_le_pow₀ h1)

theorem algebra_eq_padicAlgebra :
    ‹Algebra ℚ_[p] F› = padicAlgebra F p (valuation_natCast_lt_one F p) := by
  refine Algebra.algebra_ext _ _ (congrFun ?_)
  refine (Padic.denseRange_ratCast p).equalizer (continuous_algebraMap ℚ_[p] F)
    (continuous_padicRingHom _) (funext fun q ↦ ?_)
  simp only [Function.comp_apply, map_ratCast]

omit [CharZero F] in
lemma valuation_algebraMap_le_one (a : ℤ_[p]) : valuation F (algebraMap ℚ_[p] F a) ≤ 1 := by
  refine PadicInt.denseRange_intCast.induction_on a ?_ fun n ↦ ?_
  · exact ((valuation F).isClosed_integer).preimage
      ((continuous_algebraMap ℚ_[p] F).comp continuous_subtypeVal)
  · simpa using valuation_intCast_le_one n

section Integer

omit [CharZero F]

lemma exists_norm_repr_le {ι : Type*} [Finite ι] (b : Module.Basis ι ℚ_[p] F) :
    ∃ n : ℕ, ∀ x ∈ 𝒪[F], ∀ i, ‖(p : ℚ_[p]) ^ n * b.repr x i‖ ≤ 1 := by
  have := Fintype.ofFinite ι
  have hO : IsCompact (𝒪[F] : Set F) := isCompact_closedBall F 1
  obtain ⟨C, hC⟩ := hO.exists_bound_of_continuousOn (continuous_equivFun_basis b).continuousOn
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (Nat.one_lt_cast (α := ℝ).mpr hp.out.one_lt)
  refine ⟨n, fun x hx i ↦ ?_⟩
  have : (0 : ℝ) < p := mod_cast hp.out.pos
  rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast, inv_mul_le_one₀ (by positivity)]
  exact ((norm_le_pi_norm _ i).trans (hC x hx)).trans hn.le

theorem isIntegral_of_mem_integer [Algebra ℤ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F] {x : F}
    (hx : x ∈ 𝒪[F]) : IsIntegral ℤ_[p] x := by
  have := finiteDimensional_padic F p
  let b := Module.finBasis ℚ_[p] F
  obtain ⟨n, hn⟩ := exists_norm_repr_le b
  let S : Subalgebra ℤ_[p] F :=
    { 𝒪[F] with
      algebraMap_mem' a := by
        rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] F]
        exact valuation_algebraMap_le_one a }
  refine .of_mem_of_fg S (Submodule.FG.of_le (Submodule.fg_span
    (Set.finite_range fun i ↦ ((p : ℚ_[p]) ^ n)⁻¹ • b i)) fun y hy ↦ ?_) x hx
  rw [← b.sum_repr y]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], (a : ℚ_[p]) = p ^ n * b.repr y i := ⟨⟨_, hn y hy i⟩, rfl⟩
  have : b.repr y i • b i = a • ((p : ℚ_[p]) ^ n)⁻¹ • b i := by
    rw [← algebraMap_smul ℚ_[p] a, PadicInt.algebraMap_apply, ha, smul_smul, mul_comm,
      inv_mul_cancel_left₀ (by simp [hp.out.ne_zero])]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem norm_trace_le_one {x : F} (hx : x ∈ 𝒪[F]) : ‖Algebra.trace ℚ_[p] F x‖ ≤ 1 := by
  let := Algebra.compHom F (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] F := .of_algebraMap_eq fun _ ↦ rfl
  have := finiteDimensional_padic F p
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ_[p]) (isIntegral_of_mem_integer (p := p) hx))
  exact hy ▸ y.property

end Integer

end Algebra

/-! ### The residue characteristic -/

section ResidueChar

omit [CharZero F]

variable (F) in
/-- The residue characteristic of `F`. -/
noncomputable def residueChar : ℕ := ringChar 𝓀[F]

instance : Fact (residueChar F).Prime :=
  ⟨CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])⟩

lemma valuation_natCast_lt_one_iff {n : ℕ} : valuation F n < 1 ↔ residueChar F ∣ n := by
  rw [residueChar, ← ringChar.spec, ← map_natCast (IsLocalRing.residue 𝒪[F]),
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.isIntegers (valuation F)).isUnit_iff_valuation_eq_one]
  have := valuation_intCast_le_one (F := F) n
  simp only [Int.cast_natCast] at this
  simpa using lt_iff_le_and_ne.trans (and_iff_right this)

variable (F) in
lemma valuation_residueChar_lt_one : valuation F (residueChar F) < 1 :=
  valuation_natCast_lt_one_iff.mpr dvd_rfl

lemma residueChar_eq (h : valuation F p < 1) : residueChar F = p :=
  (Nat.prime_dvd_prime_iff_eq Fact.out hp.out).mp (valuation_natCast_lt_one_iff.mp h)

end ResidueChar

end IsNonarchimedeanLocalField
