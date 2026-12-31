/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.Padics.RingHoms
public import TateThesis.LocalTheory.PadicAlgebra

import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Additive characters of local fields

We define the standard character `x ↦ e ^ (2πi {x})` of `ℚ_[p]`, where `{x}` is the `p`-adic
fractional part of `x`, and the standard character `ψ_p ∘ Tr` of a nonarchimedean local field of
characteristic zero with residue characteristic `p`. We prove that they are continuous and
nontrivial, and determine their conductors.

## Main definitions

* `Padic.stdAddChar`: the standard character of `ℚ_[p]`.
* `AddChar.compTrace B ψ`: the character `x ↦ ψ (Tr x)` of an algebra `B`.
* `IsNonarchimedeanLocalField.stdAddChar F`: the standard character of `F`.
* `AddCircle.ratToCircle`: the embedding `q ↦ e ^ (2πiq)` of `ℚ / ℤ` into the circle.
* `IsNonarchimedeanLocalField.liftAddChar φ`: the character of `F` given by a character `φ` of
  `F ⧸ 𝒪[F]`.

## Main results

* `Padic.forall_stdAddChar_mul_eq_one_iff`: the conductor of `Padic.stdAddChar` is `ℤ_[p]`.
* `IsNonarchimedeanLocalField.forall_stdAddChar_mul_eq_one_iff`: the conductor of
  `IsNonarchimedeanLocalField.stdAddChar F` is the inverse different.
* `IsNonarchimedeanLocalField.exists_addChar_ne_one`: every nonarchimedean local field, of any
  characteristic, has a nontrivial continuous character.
-/

@[expose] public section

open scoped FourierTransform Topology

lemma Real.fourierChar_eq_one_iff {x : ℝ} : 𝐞 x = 1 ↔ ∃ m : ℤ, x = m := by
  simp_rw [Real.fourierChar_apply', Circle.exp_eq_one, mul_comm _ (2 * Real.pi),
    mul_right_inj' Real.two_pi_pos.ne']

@[simp]
lemma Real.fourierChar_intCast (m : ℤ) : 𝐞 (m : ℝ) = 1 :=
  Real.fourierChar_eq_one_iff.mpr ⟨m, rfl⟩

lemma AddChar.continuous_of_eventually_eq_one {A M : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [Monoid M] [TopologicalSpace M] {ψ : AddChar A M}
    (h : ∀ᶠ x in 𝓝 0, ψ x = 1) : Continuous ψ := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ContinuousAt.congr (f := fun _ ↦ ψ a)
    continuousAt_const ?_
  have : Filter.Tendsto (· - a) (𝓝 a) (𝓝 0) := by
    simpa using (continuous_sub_right a).tendsto a
  filter_upwards [this.eventually h] with x hx
  rw [← sub_add_cancel x a, map_add_eq_mul, hx, one_mul]

namespace Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- The smallest `n : ℕ` such that `p ^ n * x` lies in `ℤ_[p]`. -/
noncomputable def poleOrder (x : ℚ_[p]) : ℕ := (-x.valuation).toNat

lemma norm_pow_poleOrder_mul_le_one (x : ℚ_[p]) : ‖(p : ℚ_[p]) ^ x.poleOrder * x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have : (1 : ℝ) < p := mod_cast hp.out.one_lt
  rw [norm_mul, norm_p_pow, norm_eq_zpow_neg_valuation hx, ← zpow_add₀ (by positivity)]
  exact zpow_le_one_of_nonpos₀ this.le (by simp [poleOrder]; lia)

/-- The element `p ^ n * x` of `ℤ_[p]`, where `n` is the order of the pole of `x`. -/
noncomputable def numerator (x : ℚ_[p]) : ℤ_[p] := ⟨_, x.norm_pow_poleOrder_mul_le_one⟩

lemma coe_numerator (x : ℚ_[p]) : (x.numerator : ℚ_[p]) = p ^ x.poleOrder * x := rfl

/-- The integer `0 ≤ r < p ^ n` such that `r ≡ p ^ n * x` modulo `p ^ n`, where `n` is the order
of the pole of `x`. -/
noncomputable def residue (x : ℚ_[p]) : ℤ := (PadicInt.toZModPow x.poleOrder x.numerator).val

lemma norm_sub_residue_div_le_one (x : ℚ_[p]) : ‖x - x.residue / p ^ x.poleOrder‖ ≤ 1 := by
  have h : ‖x.numerator - x.residue‖ ≤ (p : ℝ) ^ (-x.poleOrder : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp [residue]
  have h' : x - x.residue / p ^ x.poleOrder =
      ((x.numerator - x.residue : ℤ_[p]) : ℚ_[p]) / p ^ x.poleOrder := by
    rw [PadicInt.coe_sub, coe_numerator, PadicInt.coe_intCast, sub_div,
      mul_div_cancel_left₀ _ (by simp [hp.out.ne_zero])]
  rw [h', norm_div, norm_p_pow]
  exact div_le_one_of_le₀ h (by positivity)

lemma exists_intCast_eq_of_norm_le_one {a : ℤ} {n : ℕ}
    (h : ‖(a / p ^ n : ℚ_[p])‖ ≤ 1) : ∃ m : ℤ, (a / p ^ n : ℝ) = m := by
  have : (0 : ℝ) < p := mod_cast hp.out.pos
  rw [norm_div, norm_p_pow, div_le_one (by positivity), norm_int_le_pow_iff_dvd] at h
  obtain ⟨m, rfl⟩ := h
  exact ⟨m, by push_cast; field_simp⟩

lemma fourierChar_eq_of_norm_sub_le_one {a b : ℤ} {m n : ℕ}
    (h : ‖(a / p ^ m - b / p ^ n : ℚ_[p])‖ ≤ 1) : 𝐞 (a / p ^ m) = 𝐞 (b / p ^ n) := by
  have key (F : Type) [Field F] [CharZero F] : (a / p ^ m - b / p ^ n : F) =
      ((a * p ^ n - p ^ m * b : ℤ) : F) / p ^ (m + n) := by
    push_cast
    rw [pow_add, div_sub_div _ _ (by simp [hp.out.ne_zero]) (by simp [hp.out.ne_zero])]
  rw [key] at h
  obtain ⟨k, hk⟩ := exists_intCast_eq_of_norm_le_one h
  rw [← key, sub_eq_iff_eq_add] at hk
  rw [hk, AddChar.map_add_eq_mul, Real.fourierChar_intCast, one_mul]

lemma fourierChar_residue_eq {x : ℚ_[p]} {a : ℤ} {n : ℕ} (h : ‖x - a / p ^ n‖ ≤ 1) :
    𝐞 (x.residue / p ^ x.poleOrder) = 𝐞 (a / p ^ n) := by
  refine fourierChar_eq_of_norm_sub_le_one (p := p) ?_
  rw [← sub_sub_sub_cancel_left _ _ x]
  exact (PadicInt.subring p).sub_mem h x.norm_sub_residue_div_le_one

/-- The standard character `x ↦ e ^ (2πi r / p ^ n)` of `ℚ_[p]`, where `n : ℕ` is the smallest
integer such that `p ^ n * x ∈ ℤ_[p]`, and `r ≡ p ^ n * x` modulo `p ^ n`. -/
noncomputable def stdAddChar : AddChar ℚ_[p] Circle where
  toFun x := 𝐞 (x.residue / p ^ x.poleOrder)
  map_zero_eq_one' := by
    simpa using fourierChar_residue_eq (p := p) (x := 0) (a := 0) (n := 0) (by simp)
  map_add_eq_mul' x y := by
    have key (F : Type) [Field F] [CharZero F] :
        (x.residue / p ^ x.poleOrder + y.residue / p ^ y.poleOrder : F) =
        ((x.residue * p ^ y.poleOrder + p ^ x.poleOrder * y.residue : ℤ) : F) /
          p ^ (x.poleOrder + y.poleOrder) := by
      push_cast
      rw [pow_add, div_add_div _ _ (by simp [hp.out.ne_zero]) (by simp [hp.out.ne_zero])]
    rw [← AddChar.map_add_eq_mul, key]
    refine fourierChar_residue_eq ?_
    rw [← key, add_sub_add_comm]
    exact (PadicInt.subring p).add_mem x.norm_sub_residue_div_le_one y.norm_sub_residue_div_le_one

lemma stdAddChar_apply (x : ℚ_[p]) : stdAddChar x = 𝐞 (x.residue / p ^ x.poleOrder) := rfl

theorem stdAddChar_eq {x : ℚ_[p]} {a : ℤ} {n : ℕ} (h : ‖x - a / p ^ n‖ ≤ 1) :
    stdAddChar x = 𝐞 (a / p ^ n) :=
  fourierChar_residue_eq h

theorem stdAddChar_eq_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : stdAddChar x = 1 := by
  simpa using stdAddChar_eq (x := x) (a := 0) (n := 0) (by simpa)

theorem stdAddChar_inv_p_ne_one : stdAddChar (p : ℚ_[p])⁻¹ ≠ 1 := by
  rw [stdAddChar_eq (a := 1) (n := 1) (by simp), Ne, Real.fourierChar_eq_one_iff]
  rintro ⟨m, hm⟩
  have h : (m * p : ℝ) = 1 := by
    rw [← hm]
    simp [hp.out.ne_zero]
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp
    ⟨m, by rw [mul_comm]; exact_mod_cast h.symm⟩))

theorem stdAddChar_ne_one : stdAddChar (p := p) ≠ 1 :=
  AddChar.ne_one_iff.mpr ⟨_, stdAddChar_inv_p_ne_one⟩

theorem continuous_stdAddChar : Continuous (stdAddChar (p := p)) :=
  AddChar.continuous_of_eventually_eq_one <| by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℚ_[p]) one_pos] with x hx
    exact stdAddChar_eq_one (by simpa using hx)

theorem forall_stdAddChar_mul_eq_one_iff {x : ℚ_[p]} :
    (∀ y : ℚ_[p], ‖y‖ ≤ 1 → stdAddChar (x * y) = 1) ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hx y hy ↦ stdAddChar_eq_one ?_⟩
  · by_contra! hx
    have hpx : (p : ℝ) ≤ ‖x‖ := by
      rw [← not_lt, ← zpow_one (p : ℝ), ← zero_add (1 : ℤ), ← norm_le_pow_iff_norm_lt_pow_add_one]
      simpa using hx
    refine stdAddChar_inv_p_ne_one (p := p) ?_
    rw [← mul_div_cancel₀ (p : ℚ_[p])⁻¹ (norm_pos_iff.mp (one_pos.trans hx))]
    exact h _ (by simpa using div_le_one_of_le₀ hpx (norm_nonneg x))
  · exact (PadicInt.subring p).mul_mem hx hy

end Padic

/-! ### Local fields of characteristic zero -/

namespace AddChar

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [Monoid M]

variable (B) in
/-- The character `x ↦ ψ (Tr x)` of `B`. -/
noncomputable def compTrace (ψ : AddChar A M) : AddChar B M :=
  ψ.compAddMonoidHom (Algebra.trace A B).toAddMonoidHom

@[simp]
lemma compTrace_apply (ψ : AddChar A M) (x : B) : ψ.compTrace B x = ψ (Algebra.trace A B x) := rfl

theorem compTrace_ne_one {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] {ψ : AddChar K M} (hψ : ψ ≠ 1) : ψ.compTrace L ≠ 1 := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp hψ
  obtain ⟨y, rfl⟩ := Algebra.trace_surjective K L x
  exact AddChar.ne_one_iff.mpr ⟨y, hx⟩

end AddChar

namespace IsNonarchimedeanLocalField

open ValuativeRel

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F]

/-- The standard character `x ↦ ψₚ (Tr x)` of a local field `F` of characteristic zero, where `ψₚ`
is the standard character of `ℚ_[p]` and `Tr` is the trace from `F` to `ℚ_[p]`. -/
noncomputable def stdAddChar : AddChar F Circle :=
  letI := padicAlgebra F (residueChar F) (valuation_residueChar_lt_one F)
  (Padic.stdAddChar (p := residueChar F)).compTrace F

variable {F} {p : ℕ} [hp : Fact p.Prime] [Algebra ℚ_[p] F] [ContinuousSMul ℚ_[p] F]

variable (F p) in
theorem stdAddChar_eq_compTrace : stdAddChar F = (Padic.stdAddChar (p := p)).compTrace F := by
  obtain rfl := residueChar_eq (valuation_natCast_lt_one F p)
  rw [stdAddChar, algebra_eq_padicAlgebra (F := F) (p := residueChar F)]

variable (p) in
theorem stdAddChar_apply (x : F) : stdAddChar F x = Padic.stdAddChar (Algebra.trace ℚ_[p] F x) := by
  rw [stdAddChar_eq_compTrace F p, AddChar.compTrace_apply]

variable (F) in
theorem stdAddChar_ne_one : stdAddChar F ≠ 1 := by
  let := padicAlgebra F (residueChar F) (valuation_residueChar_lt_one F)
  have := padicAlgebra_continuousSMul (valuation_residueChar_lt_one F)
  have := finiteDimensional_padic F (residueChar F)
  exact AddChar.compTrace_ne_one Padic.stdAddChar_ne_one

variable (F) in
theorem continuous_stdAddChar : Continuous (stdAddChar F) := by
  let := padicAlgebra F (residueChar F) (valuation_residueChar_lt_one F)
  have := padicAlgebra_continuousSMul (valuation_residueChar_lt_one F)
  have := finiteDimensional_padic F (residueChar F)
  exact Padic.continuous_stdAddChar.comp
    (Algebra.trace ℚ_[residueChar F] F).continuous_of_finiteDimensional

theorem stdAddChar_eq_one {x : F} (hx : x ∈ 𝒪[F]) : stdAddChar F x = 1 := by
  let := padicAlgebra F (residueChar F) (valuation_residueChar_lt_one F)
  have := padicAlgebra_continuousSMul (valuation_residueChar_lt_one F)
  exact Padic.stdAddChar_eq_one (norm_trace_le_one hx)

variable (p) in
theorem forall_stdAddChar_mul_eq_one_iff {x : F} :
    (∀ y ∈ 𝒪[F], stdAddChar F (x * y) = 1) ↔
      ∀ y ∈ 𝒪[F], ‖Algebra.trace ℚ_[p] F (x * y)‖ ≤ 1 := by
  simp_rw [stdAddChar_apply p]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ Padic.stdAddChar_eq_one (h y hy)⟩
  refine Padic.forall_stdAddChar_mul_eq_one_iff.mp fun a ha ↦ ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_left_comm]
  exact h _ (mul_mem (valuation_algebraMap_le_one ⟨a, ha⟩) hy)

end IsNonarchimedeanLocalField

/-- The embedding `q ↦ e ^ (2πiq)` of `ℚ / ℤ` into the circle. -/
noncomputable def AddCircle.ratToCircle : AddChar (AddCircle (1 : ℚ)) Circle :=
  AddChar.toAddMonoidHomEquiv.symm <| QuotientAddGroup.lift _
    (Real.fourierChar.compAddMonoidHom (Rat.castHom ℝ).toAddMonoidHom).toAddMonoidHom <|
      (AddSubgroup.zmultiples_le_of_mem <| Real.fourierChar_eq_one_iff.mpr ⟨1, by simp⟩)

lemma AddCircle.ratToCircle_coe (q : ℚ) : ratToCircle q = 𝐞 (q : ℝ) := rfl

lemma AddCircle.ratToCircle_eq_one_iff {x : AddCircle (1 : ℚ)} : ratToCircle x = 1 ↔ x = 0 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, AddChar.map_zero_eq_one]⟩
  obtain ⟨m, hm⟩ := Real.fourierChar_eq_one_iff.mp (show 𝐞 (q : ℝ) = 1 from h)
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨m, by simpa using mod_cast hm.symm⟩

theorem AddChar.exists_apply_ne_one {A : Type*} [AddCommGroup A] {a : A} (ha : a ≠ 0) :
    ∃ ψ : AddChar A Circle, ψ a ≠ 1 :=
  have ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  ⟨AddCircle.ratToCircle.compAddMonoidHom c, mt AddCircle.ratToCircle_eq_one_iff.mp hc⟩

namespace IsNonarchimedeanLocalField

open ValuativeRel

variable {F : Type*} [Field F] [ValuativeRel F]

/-- The character `x ↦ φ (x mod 𝒪[F])` of `F` given by a character `φ` of `F ⧸ 𝒪[F]`. -/
noncomputable def liftAddChar (φ : AddChar (F ⧸ 𝒪[F].toAddSubgroup) Circle) : AddChar F Circle :=
  φ.compAddMonoidHom (QuotientAddGroup.mk' _)

variable (φ : AddChar (F ⧸ 𝒪[F].toAddSubgroup) Circle)

lemma liftAddChar_apply (x : F) : liftAddChar φ x = φ x := rfl

lemma liftAddChar_eq_one {x : F} (hx : x ∈ 𝒪[F]) : liftAddChar φ x = 1 := by
  rw [liftAddChar_apply, (QuotientAddGroup.eq_zero_iff x).mpr hx, φ.map_zero_eq_one]

variable {φ} in
lemma liftAddChar_ne_one (hφ : φ ≠ 1) : liftAddChar φ ≠ 1 :=
  (AddChar.compAddMonoidHom_injective_left _ (QuotientAddGroup.mk'_surjective _)).ne hφ

variable [TopologicalSpace F]

lemma continuous_liftAddChar [IsValuativeTopology F] : Continuous (liftAddChar φ) :=
  have := QuotientAddGroup.discreteTopology (N := 𝒪[F].toAddSubgroup) Valuation.isOpen_integer
  (continuous_of_discreteTopology (f := φ)).comp continuous_quotient_mk'

variable (F) in
theorem exists_addChar_ne_one [IsNonarchimedeanLocalField F] :
    ∃ ψ : AddChar F Circle, Continuous ψ ∧ ψ ≠ 1 ∧ ∀ x ∈ 𝒪[F], ψ x = 1 := by
  obtain ⟨x, hx⟩ := Valuation.IsNontrivial.exists_one_lt (v := valuation F)
  have hx : (x : F ⧸ 𝒪[F].toAddSubgroup) ≠ 0 := mt (QuotientAddGroup.eq_zero_iff x).mp hx.not_ge
  obtain ⟨φ, hφ⟩ := AddChar.exists_apply_ne_one hx
  exact ⟨liftAddChar φ, continuous_liftAddChar φ, liftAddChar_ne_one (ne_of_apply_ne (· x) hφ),
    fun _ ↦ liftAddChar_eq_one φ⟩

end IsNonarchimedeanLocalField
