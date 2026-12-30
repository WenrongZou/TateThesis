/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.RingTheory.Trace.Basic

/-!
# Complements on the trace

The trace of a finite product of algebras, and the trace of the image of an element of `K` in an
`E`-algebra that has a basis coming from `K`.
-/

public section

theorem Algebra.trace_pi_apply {k ι : Type*} [Field k] [Fintype ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, FiniteDimensional k (A i)]
    (x : ∀ i, A i) : Algebra.trace k (∀ i, A i) x = ∑ i, Algebra.trace k (A i) (x i) := by
  classical
  let b i := Module.finBasis k (A i)
  simp_rw [Algebra.trace_eq_matrix_trace (Pi.basis b), fun i ↦ Algebra.trace_eq_matrix_trace (b i),
    Matrix.trace, Fintype.sum_sigma, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  simp [Pi.basis_repr, Pi.basis_apply]

theorem Algebra.trace_algebraMap_eq_of_basis {k K E A ι : Type*} [Field k] [Field K] [Field E]
    [CommRing A] [Algebra k K] [Algebra k E] [Algebra k A] [Algebra K A] [Algebra E A]
    [IsScalarTower k K A] [IsScalarTower k E A] [Finite ι] (b : Module.Basis ι k K)
    (b' : Module.Basis ι E A) (h : ∀ i, b' i = algebraMap K A (b i)) (x : K) :
    Algebra.trace E A (algebraMap K A x) = algebraMap k E (Algebra.trace k K x) := by
  classical
  have := Fintype.ofFinite ι
  have key (y : K) (i : ι) : b'.repr (algebraMap K A y) i = algebraMap k E (b.repr y i) := by
    have : algebraMap K A y = ∑ j, algebraMap k E (b.repr y j) • b' j := by
      simp_rw [algebraMap_smul, h, ← IsScalarTower.coe_toAlgHom' k K A, ← map_smul, ← map_sum,
        b.sum_repr]
    rw [this, b'.repr_sum_self]
  simp [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace,
    Algebra.leftMulMatrix_eq_repr_mul, h, ← map_mul, key]
