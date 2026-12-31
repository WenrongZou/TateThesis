/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

/-!
# Valuative topologies are nonarchimedean
-/

public section

open ValuativeRel

instance (priority := low) IsValuativeTopology.nonarchimedeanRing {R : Type*} [Ring R]
    [ValuativeRel R] [TopologicalSpace R] [IsValuativeTopology R] : NonarchimedeanRing R := by
  convert ValuativeRel.nonarchimedeanRing R
  exact (valuation R).toTopologicalSpace_eq
