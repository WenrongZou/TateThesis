/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Algebra.UniformRing

/-!
# Continuous ring homomorphisms out of `ℤ_[p]` and `ℚ_[p]`

Let `R` be a complete Hausdorff nonarchimedean commutative ring in which `p` is topologically
nilpotent. Then `ℤ → R` extends to a continuous ring homomorphism `ℤ_[p] →+* R`, and if `p` is
moreover invertible in `R`, to `ℚ_[p] →+* R`.

## Main definitions

* `PadicInt.castRingHom`: the continuous ring homomorphism `ℤ_[p] →+* R`.
* `Padic.castRingHom`: the continuous ring homomorphism `ℚ_[p] →+* R`.
-/

@[expose] public section

open Filter
open scoped Topology Uniformity nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

namespace PadicInt

lemma tendsto_intCast [TopologicalSpace R] [NonarchimedeanRing R]
    (h : IsTopologicallyNilpotent (p : R)) :
    Tendsto ((↑) : ℤ → R) (comap ((↑) : ℤ → ℤ_[p]) (𝓝 0)) (𝓝 0) := by
  refine tendsto_def.mpr fun U hU ↦ ?_
  obtain ⟨V, hV⟩ := NonarchimedeanRing.is_nonarchimedean U hU
  obtain ⟨n, hn⟩ := h.exists_pow_mem_of_mem_nhds V.mem_nhds_zero
  have hball := Metric.closedBall_mem_nhds (0 : ℤ_[p])
    (zpow_pos (Nat.cast_pos.mpr hp.out.pos) (-n : ℤ))
  filter_upwards [preimage_mem_comap hball] with a ha
  obtain ⟨b, rfl⟩ := norm_int_le_pow_iff_dvd.mp (mem_closedBall_zero_iff.mp ha)
  exact hV (by simpa [mul_comm] using zsmul_mem hn b)

variable [UniformSpace R] [IsUniformAddGroup R] [NonarchimedeanRing R]

lemma uniformContinuous_intCast (h : IsTopologicallyNilpotent (p : R)) :
    @UniformContinuous ℤ R (.comap (Int.castRingHom ℤ_[p]) inferInstance) _
      (Int.castRingHom R) := by
  change Tendsto _ (comap _ (𝓤 ℤ_[p])) (𝓤 R)
  rw [uniformity_eq_comap_nhds_zero R, uniformity_eq_comap_nhds_zero ℤ_[p], comap_comap,
    tendsto_comap_iff]
  have := (tendsto_intCast h).comp (tendsto_comap_iff (f := fun x : ℤ × ℤ ↦ x.2 - x.1).mpr
    (by simpa [Function.comp_def] using tendsto_comap))
  simpa [Function.comp_def] using this

variable [T2Space R] [CompleteSpace R]

/-- The continuous ring homomorphism from `ℤ_[p]` to a complete nonarchimedean ring in which `p` is
topologically nilpotent. -/
noncomputable def castRingHom (h : IsTopologicallyNilpotent (p : R)) : ℤ_[p] →+* R :=
  letI : UniformSpace ℤ := .comap (Int.castRingHom ℤ_[p]) inferInstance
  IsDenseInducing.extendRingHom (i := Int.castRingHom ℤ_[p]) ⟨rfl⟩ denseRange_intCast
    (uniformContinuous_intCast h)

lemma continuous_castRingHom (h : IsTopologicallyNilpotent (p : R)) :
    Continuous (castRingHom h) :=
  letI : UniformSpace ℤ := .comap (Int.castRingHom ℤ_[p]) inferInstance
  IsDenseInducing.continuous_extendRingHom _ _ _

lemma isUnit_castRingHom (h : IsTopologicallyNilpotent (p : R)) (hu : IsUnit (p : R))
    (x : ℤ_[p]⁰) : IsUnit (castRingHom h x) := by
  rw [unitCoeff_spec (nonZeroDivisors.ne_zero x.property), map_mul, map_pow, map_natCast]
  exact ((Units.isUnit _).map _).mul (hu.pow _)

end PadicInt

namespace Padic

variable [UniformSpace R] [IsUniformAddGroup R] [NonarchimedeanRing R] [T2Space R] [CompleteSpace R]

/-- The continuous ring homomorphism from `ℚ_[p]` to a complete nonarchimedean ring in which `p` is
topologically nilpotent and invertible. -/
noncomputable def castRingHom (h : IsTopologicallyNilpotent (p : R)) (hu : IsUnit (p : R)) :
    ℚ_[p] →+* R :=
  IsLocalization.lift (PadicInt.isUnit_castRingHom h hu)

@[simp]
lemma castRingHom_coe (h : IsTopologicallyNilpotent (p : R)) (hu : IsUnit (p : R)) (x : ℤ_[p]) :
    castRingHom h hu x = PadicInt.castRingHom h x :=
  IsLocalization.lift_eq _ x

lemma continuous_castRingHom (h : IsTopologicallyNilpotent (p : R)) (hu : IsUnit (p : R)) :
    Continuous (castRingHom h hu) := by
  refine continuous_of_continuousAt_zero _
    (PadicInt.isOpenEmbedding_coe.continuousAt_iff (x := 0).mp ?_)
  exact (PadicInt.continuous_castRingHom h).continuousAt.congr
    (.of_forall fun x ↦ (castRingHom_coe h hu x).symm)

end Padic
