/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TateThesis.LocalTheory.AdditiveCharacter
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Additive characters of the field of Laurent series

Let `k` be a field and `ψ₀` a nontrivial character of `k`. We consider the character of `k⸨X⸩` which
sends `f` to the value of `ψ₀` at the coefficient of `X ^ n` in `f`.

## Main definitions

* `LaurentSeries.coeffAddChar n ψ₀`: the character `∑ aₘ X ^ m ↦ ψ₀ (aₙ)`.
* `LaurentSeries.stdAddChar k p`: the character `∑ aₘ X ^ m ↦ e ^ (2πi Tr(a₋₁) / p)`, for `k` a
  finite extension of `𝔽_p`.

## Main results

* `LaurentSeries.forall_coeffAddChar_mul_eq_one_iff`: the conductor of `coeffAddChar n ψ₀` is
  `X ^ (n + 1) k⟦X⟧`.
-/

@[expose] public section

open scoped LaurentSeries

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- The character `f ↦ ψ₀ (aₙ)` of `k⸨X⸩`, where `aₙ` is the coefficient of `X ^ n` in `f`. -/
noncomputable def coeffAddChar (n : ℤ) (ψ₀ : AddChar k Circle) : AddChar k⸨X⸩ Circle where
  toFun f := ψ₀ (f.coeff n)
  map_zero_eq_one' := by simp
  map_add_eq_mul' f g := by simp [AddChar.map_add_eq_mul]

variable (n : ℤ) {ψ₀ : AddChar k Circle}

lemma coeffAddChar_apply (f : k⸨X⸩) : coeffAddChar n ψ₀ f = ψ₀ (f.coeff n) := rfl

lemma continuous_coeffAddChar : Continuous (coeffAddChar n ψ₀) := by
  let : UniformSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := ψ₀)).comp (uniformContinuous_coeff n).continuous

lemma coeffAddChar_ne_one (h : ψ₀ ≠ 1) : coeffAddChar n ψ₀ ≠ 1 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp h
  exact DFunLike.ne_iff.mpr ⟨HahnSeries.single n a, by simpa [coeffAddChar_apply] using ha⟩

lemma coeff_mul_coe_eq_zero {n : ℤ} {f : k⸨X⸩} (hf : ∀ m ≤ n, f.coeff m = 0)
    (g : PowerSeries k) : (f * (g : k⸨X⸩)).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  obtain ⟨-, -, h⟩ := Finset.mem_antidiagonal.mp hij
  rw [PowerSeries.coeff_coe]
  split_ifs with hj
  · rw [mul_zero]
  · rw [hf _ (by lia), zero_mul]

theorem forall_coeffAddChar_mul_eq_one_iff (h : ψ₀ ≠ 1) {f : k⸨X⸩} :
    (∀ g : PowerSeries k, coeffAddChar n ψ₀ (f * (g : k⸨X⸩)) = 1) ↔ ∀ m ≤ n, f.coeff m = 0 := by
  refine ⟨fun H m hm ↦ ?_, fun hf g ↦ ?_⟩
  · by_contra hne
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp h
    obtain ⟨i, rfl⟩ := Int.le.dest hm
    refine ha ?_
    have := H (.C ((f.coeff m)⁻¹ * a) * .X ^ i)
    rwa [coeffAddChar_apply, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow,
      PowerSeries.coe_X, ← RatFunc.single_one_eq_pow, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_mul_single_add,
      mul_inv_cancel_left₀ hne] at this
  · rw [coeffAddChar_apply, coeff_mul_coe_eq_zero hf, ψ₀.map_zero_eq_one]

section Finite

variable (p : ℕ) [Fact p.Prime] (k) [Algebra (ZMod p) k]

/-- The standard character of `k⸨X⸩`, for `k` a finite extension of `𝔽_p`, given by
`∑ aₙ X ^ n ↦ e ^ (2πi Tr(a₋₁) / p)`. -/
noncomputable def stdAddChar : AddChar k⸨X⸩ Circle :=
  coeffAddChar (-1) ((ZMod.toCircle (N := p)).compTrace k)

lemma stdAddChar_apply (f : k⸨X⸩) :
    stdAddChar k p f = ZMod.toCircle (Algebra.trace (ZMod p) k (f.coeff (-1))) := rfl

lemma continuous_stdAddChar : Continuous (stdAddChar k p) := continuous_coeffAddChar _

variable [Finite k]

lemma compTrace_toCircle_ne_one : (ZMod.toCircle (N := p)).compTrace k ≠ 1 :=
  AddChar.compTrace_ne_one <| DFunLike.ne_iff.mpr ⟨1, fun h ↦ one_ne_zero <|
    ZMod.injective_toCircle (h.trans (ZMod.toCircle (N := p)).map_zero_eq_one.symm)⟩

theorem stdAddChar_ne_one : stdAddChar k p ≠ 1 :=
  coeffAddChar_ne_one _ (compTrace_toCircle_ne_one k p)

theorem forall_stdAddChar_mul_eq_one_iff {f : k⸨X⸩} :
    (∀ g : PowerSeries k, stdAddChar k p (f * (g : k⸨X⸩)) = 1) ↔ ∀ m ≤ -1, f.coeff m = 0 :=
  forall_coeffAddChar_mul_eq_one_iff (-1) (compTrace_toCircle_ne_one k p)

end Finite

end LaurentSeries
