/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.WithZero
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.Algebra.Group.Units

import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Quasi-characters

A quasi-character of `G` is a continuous homomorphism `G → ℂˣ`. For `K` equal to `ℝ`, `ℂ` or a
nonarchimedean local field, the exponent of a quasi-character `χ` of `Kˣ` is the unique `σ : ℝ`
such that `‖χ x‖ = |x| ^ σ` for all `x`, where `|x|` is the normalized absolute value of `K`.

## Main definitions

* `QuasiCharacter G`: the group of quasi-characters of `G`.
* `QuasiCharacter.realExponent`, `QuasiCharacter.complexExponent`, `QuasiCharacter.exponent`: the
  exponent of a quasi-character, for `K` equal to `ℝ`, `ℂ` and a nonarchimedean local field.
* `IsNonarchimedeanLocalField.normalizedAbs K`: the normalized absolute value on `K`.
-/

@[expose] public section

open scoped NNReal WithZero

/-- A quasi-character of `G` is a continuous homomorphism `G → ℂˣ`. -/
def QuasiCharacter (G : Type*) [Monoid G] [TopologicalSpace G] := G →ₜ* ℂˣ

@[inherit_doc]
scoped[Group] notation "Χ(" G ")" => QuasiCharacter G

open scoped Group

namespace QuasiCharacter

section General

variable {G : Type*} [Monoid G] [TopologicalSpace G]

noncomputable instance : CommGroup Χ(G) := inferInstanceAs (CommGroup (G →ₜ* ℂˣ))

deriving noncomputable instance
  TopologicalSpace, T2Space, IsTopologicalGroup, Inhabited, FunLike, ContinuousMapClass,
  MonoidHomClass
for Χ(G)

@[ext]
theorem ext {χ ψ : Χ(G)} (h : ∀ x, χ x = ψ x) : χ = ψ :=
  DFunLike.ext _ _ h

@[simp]
theorem one_apply (x : G) : (1 : Χ(G)) x = 1 :=
  rfl

@[simp]
theorem mul_apply (χ ψ : Χ(G)) (x : G) : (χ * ψ) x = χ x * ψ x :=
  rfl

@[simp]
theorem inv_apply (χ : Χ(G)) (x : G) : χ⁻¹ x = (χ x)⁻¹ :=
  rfl

/-- Pullback of quasi-characters along a continuous homomorphism. -/
noncomputable def map {H : Type*} [Monoid H] [TopologicalSpace H] (f : G →ₜ* H) :
    Χ(H) →ₜ* Χ(G) :=
  f.compLeft ℂˣ

@[simp]
theorem map_apply {H : Type*} [Monoid H] [TopologicalSpace H] (f : G →ₜ* H) (χ : Χ(H)) (x : G) :
    map f χ x = χ (f x) :=
  rfl

variable (χ : Χ(G))

@[fun_prop]
lemma continuous_norm : Continuous fun x ↦ ‖(χ x : ℂ)‖ :=
  (Units.continuous_val.comp (map_continuous χ)).norm

theorem norm_eq_one_of_isCompact {G : Type*} [Group G] [TopologicalSpace G] (χ : Χ(G))
    {S : Subgroup G} (hS : IsCompact (S : Set G)) {u : G}
    (hu : u ∈ S) : ‖(χ u : ℂ)‖ = 1 := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn χ.continuous_norm.continuousOn
  have h_le : ∀ v ∈ S, ‖(χ v : ℂ)‖ ≤ 1 := by
    intro v hv
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    apply hn.not_ge
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← norm_norm, ← map_pow]
    exact hC _ (S.pow_mem hv n)
  have h_ge : ∀ v ∈ S, 1 ≤ ‖(χ v : ℂ)‖ := by
    intro v hv
    rw [← inv_le_one₀ (Units.norm_pos (χ v)), ← norm_inv, ← Units.val_inv_eq_inv_val, ← map_inv]
    exact h_le v⁻¹ (inv_mem hv)
  exact (h_le _ hu).antisymm <| h_ge _ hu

end General

/-! ### The archimedean case -/

section Archimedean

/-- `exp t` as a unit of `𝕜`. -/
noncomputable def expUnit (𝕜 : Type*) [RCLike 𝕜] (t : ℝ) : 𝕜ˣ :=
  Units.mk0 ((Real.exp t : ℝ) : 𝕜) (by simp [Real.exp_ne_zero])

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp]
lemma val_expUnit (t : ℝ) : (expUnit 𝕜 t : 𝕜) = (Real.exp t : ℝ) :=
  rfl

lemma norm_val_expUnit (t : ℝ) : ‖(expUnit 𝕜 t : 𝕜)‖ = Real.exp t := by
  simp

lemma expUnit_add (s t : ℝ) : expUnit 𝕜 (s + t) = expUnit 𝕜 s * expUnit 𝕜 t := by
  ext; simp [Real.exp_add]

variable (𝕜) in
lemma continuous_expUnit : Continuous (expUnit 𝕜) := by
  refine Units.continuous_iff.mpr ⟨by simp only [Function.comp_def, val_expUnit]; fun_prop, ?_⟩
  have : (fun t ↦ ((expUnit 𝕜 t)⁻¹ : 𝕜ˣ).val) = fun t ↦ ((Real.exp (-t) : ℝ) : 𝕜) := by
    ext t; simp [Real.exp_neg]
  rw [this]; fun_prop

theorem norm_apply_eq_norm_rpow (χ : Χ(𝕜ˣ)) (x : 𝕜ˣ) :
    ‖(χ x : ℂ)‖ = ‖(x : 𝕜)‖ ^ Real.log ‖(χ (expUnit 𝕜 1) : ℂ)‖ := by
  sorry

end RCLike

/-- The exponent `log ‖χ e‖` of a quasi-character of `ℝˣ`. -/
noncomputable def realExponent (χ : Χ(ℝˣ)) : ℝ :=
  Real.log ‖(χ (expUnit ℝ 1) : ℂ)‖

theorem norm_apply_real (χ : Χ(ℝˣ)) (x : ℝˣ) :
    ‖(χ x : ℂ)‖ = ‖(x : ℝ)‖ ^ χ.realExponent :=
  χ.norm_apply_eq_norm_rpow x

theorem realExponent_eq (χ : Χ(ℝˣ)) {σ : ℝ}
    (h : ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = ‖(x : ℝ)‖ ^ σ) : χ.realExponent = σ := by
  simp [realExponent, h]

theorem existsUnique_realExponent (χ : Χ(ℝˣ)) :
    ∃! σ : ℝ, ∀ x : ℝˣ, ‖(χ x : ℂ)‖ = ‖(x : ℝ)‖ ^ σ :=
  ⟨χ.realExponent, χ.norm_apply_real, fun _ h ↦ (χ.realExponent_eq h).symm⟩

theorem realExponent_mul (χ ψ : Χ(ℝˣ)) :
    realExponent (χ * ψ) = χ.realExponent + ψ.realExponent := by
  simp [realExponent, Real.log_mul]

/-- The exponent `log ‖χ e‖ / 2` of a quasi-character of `ℂˣ`. -/
noncomputable def complexExponent (χ : Χ(ℂˣ)) : ℝ :=
  Real.log ‖(χ (expUnit ℂ 1) : ℂ)‖ / 2

theorem norm_apply_complex (χ : Χ(ℂˣ)) (x : ℂˣ) :
    ‖(χ x : ℂ)‖ = (‖(x : ℂ)‖ ^ 2) ^ χ.complexExponent := by
  rw [χ.norm_apply_eq_norm_rpow x, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
    complexExponent, mul_div_cancel₀ _ two_ne_zero]

theorem complexExponent_eq (χ : Χ(ℂˣ)) {σ : ℝ}
    (h : ∀ x : ℂˣ, ‖(χ x : ℂ)‖ = (‖(x : ℂ)‖ ^ 2) ^ σ) : χ.complexExponent = σ := by
  rw [complexExponent, h, Real.log_rpow (by simp), Real.log_pow, norm_val_expUnit, Real.log_exp]
  simp

theorem existsUnique_complexExponent (χ : Χ(ℂˣ)) :
    ∃! σ : ℝ, ∀ x : ℂˣ, ‖(χ x : ℂ)‖ = (‖(x : ℂ)‖ ^ 2) ^ σ :=
  ⟨χ.complexExponent, χ.norm_apply_complex, fun _ h ↦ (χ.complexExponent_eq h).symm⟩

theorem complexExponent_mul (χ ψ : Χ(ℂˣ)) :
    complexExponent (χ * ψ) = χ.complexExponent + ψ.complexExponent := by
  simp [complexExponent, Real.log_mul, add_div]

end Archimedean

end QuasiCharacter

/-! ### The nonarchimedean case -/

namespace IsNonarchimedeanLocalField

open ValuativeRel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The normalized absolute value on `K`, sending a uniformizer to `q⁻¹`. -/
noncomputable def normalizedAbs : K →*₀ ℝ≥0 :=
  (WithZeroMulInt.toNNReal (e := (Nat.card 𝓀[K] : ℝ≥0))
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).comp
    ((valueGroupWithZeroIsoInt K : ValueGroupWithZero K →*₀ ℤᵐ⁰).comp (valuation K : K →*₀ _))

variable {K}

lemma coe_normalizedAbs_apply {x : K} (hx : x ≠ 0) : (normalizedAbs K x : ℝ) =
    (Nat.card 𝓀[K] : ℝ) ^ (WithZero.log (valueGroupWithZeroIsoInt K (valuation K x))) := by
  simp [normalizedAbs, WithZeroMulInt.toNNReal_neg_apply, hx]

lemma normalizedAbs_units_pos (x : Kˣ) : 0 < (normalizedAbs K x : ℝ) := by
  simp [pos_iff_ne_zero]

theorem normalizedAbs_of_irreducible {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    normalizedAbs K ϖ = (Nat.card 𝓀[K] : ℝ≥0)⁻¹ := by
  sorry

lemma normalizedAbs_eq_one_iff {x : K} : normalizedAbs K x = 1 ↔ valuation K x = 1 := by
  sorry

variable (K) in
/-- A choice of a uniformizer of `K`, as a unit of `K`. -/
noncomputable def uniformizerUnit : Kˣ :=
  Units.mk0 ((IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose : K) <| by
    simpa using (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec.ne_zero

variable (K) in
lemma normalizedAbs_uniformizerUnit :
    normalizedAbs K (uniformizerUnit K) = (Nat.card 𝓀[K] : ℝ≥0)⁻¹ :=
  normalizedAbs_of_irreducible (IsDiscreteValuationRing.exists_irreducible 𝒪[K]).choose_spec

variable (K) in
lemma isCompact_range_units_map :
    IsCompact ((Units.map 𝒪[K].subtype.toMonoidHom).range : Set Kˣ) := by
  rw [MonoidHom.coe_range]
  exact isCompact_range (Continuous.units_map _ continuous_subtypeVal)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
lemma mem_range_units_map {x : Kˣ} (hx : valuation K x = 1) :
    x ∈ (Units.map 𝒪[K].subtype.toMonoidHom).range := by
  refine ⟨⟨⟨x, hx.le⟩, ⟨((x⁻¹ : Kˣ) : K), ?_⟩, ?_, ?_⟩, ?_⟩
  · change valuation K _ ≤ 1
    simp [hx]
  all_goals ext; simp

end IsNonarchimedeanLocalField

namespace QuasiCharacter

open ValuativeRel IsNonarchimedeanLocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The exponent `-log ‖χ ϖ‖ / log q` of a quasi-character of `Kˣ`. -/
noncomputable def exponent (χ : Χ(Kˣ)) : ℝ :=
  -Real.logb (Nat.card 𝓀[K]) ‖(χ (uniformizerUnit K) : ℂ)‖

theorem norm_apply (χ : Χ(Kˣ)) (x : Kˣ) :
    ‖(χ x : ℂ)‖ = (normalizedAbs K x : ℝ) ^ χ.exponent := by
  sorry

theorem exponent_eq (χ : Χ(Kˣ)) {σ : ℝ}
    (h : ∀ x : Kˣ, ‖(χ x : ℂ)‖ = (normalizedAbs K x : ℝ) ^ σ) : χ.exponent = σ := by
  have hq : 1 < (Nat.card 𝓀[K] : ℝ) := by exact_mod_cast Finite.one_lt_card
  rw [exponent, h, normalizedAbs_uniformizerUnit, NNReal.coe_inv, NNReal.coe_natCast,
    Real.inv_rpow (by positivity), Real.logb_inv, Real.logb_rpow (by positivity) hq.ne', neg_neg]

theorem existsUnique_exponent (χ : Χ(Kˣ)) :
    ∃! σ : ℝ, ∀ x : Kˣ, ‖(χ x : ℂ)‖ = (normalizedAbs K x : ℝ) ^ σ :=
  ⟨χ.exponent, χ.norm_apply, fun _ h ↦ (χ.exponent_eq h).symm⟩

theorem exponent_eq_neg_logb (χ : Χ(Kˣ)) {ϖ : Kˣ}
    (hϖ : normalizedAbs K ϖ = (Nat.card 𝓀[K] : ℝ≥0)⁻¹) :
    χ.exponent = -Real.logb (Nat.card 𝓀[K]) ‖(χ ϖ : ℂ)‖ := by
  rw [exponent, χ.norm_apply ϖ, χ.norm_apply (uniformizerUnit K), hϖ, normalizedAbs_uniformizerUnit]

theorem exponent_mul (χ ψ : Χ(Kˣ)) :
    exponent (χ * ψ) = χ.exponent + ψ.exponent := by
  simp [exponent, Real.logb_mul, add_comm]

theorem exponent_one : exponent (1 : Χ(Kˣ)) = 0 := by
  simp [exponent]

theorem exponent_inv (χ : Χ(Kˣ)) : exponent χ⁻¹ = -χ.exponent := by
  simp [exponent]

theorem exponent_eq_zero_iff (χ : Χ(Kˣ)) : χ.exponent = 0 ↔ ∀ x : Kˣ, ‖(χ x : ℂ)‖ = 1 :=
  ⟨fun h x ↦ by rw [χ.norm_apply, h, Real.rpow_zero], fun h ↦ χ.exponent_eq (by simpa using h)⟩

end QuasiCharacter
