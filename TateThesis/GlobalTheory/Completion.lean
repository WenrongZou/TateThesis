/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TateThesis.ForMathlib.NumberTheory.LocalField
public import TateThesis.ForMathlib.RingTheory.Trace
public import TateThesis.LocalTheory.PadicAlgebra

/-!
# Completions of a number field at the finite places

Let `K` be a number field. We show that the completion `K_w` of `K` at a finite place `w` is a
nonarchimedean local field, and that an integral basis of `K` is a `ℚ_[p]`-basis of `∏ w ∣ p, K_w`.
It follows that the trace of `K` over `ℚ` is the sum of the local traces.

## Main definitions

* `NumberField.PlacesOver K p`: the finite places of `K` above `p`.
* `NumberField.padicBasis K p`: the `ℚ_[p]`-basis of `∏ w ∣ p, K_w` given by an integral basis.

## Main results

* `NumberField.denseRange_algebraMap_pi_adicCompletion`: weak approximation at finitely many finite
  places.
* `NumberField.sum_trace_adicCompletion`: the trace of `K` over `ℚ` is the sum of the local traces.
-/

@[expose] public section

open IsDedekindDomain NumberField ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (w : HeightOneSpectrum R)

lemma adicCompletion.valuation_algebraMap (k : K) :
    adicCompletion.valuation K w (algebraMap K _ k) = w.valuation K k :=
  (WithVal.valuation (w.valuation K)).extension_apply_coe _

lemma adicCompletion.valuation_algebraMap' (r : R) :
    adicCompletion.valuation K w (algebraMap R _ r) = w.valuation K (algebraMap R K r) := by
  rw [IsScalarTower.algebraMap_apply R K, valuation_algebraMap]

theorem exists_valuation_sub_algebraMap_lt_one {x : w.adicCompletion K}
    (hx : adicCompletion.valuation K w x ≤ 1) :
    ∃ r : R, adicCompletion.valuation K w (x - algebraMap R _ r) < 1 := by
  have hU : ∀ᶠ y in nhds x, adicCompletion.valuation K w (x - y) < 1 := by
    have : Filter.Tendsto (x - ·) (nhds x) (nhds 0) := by
      simpa using (continuous_sub_left x).tendsto x
    simpa using this.eventually (IsValuativeTopology.eventually_lt_nhds_zero
      (adicCompletion.valuation K w) (y := 1) (by simp))
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (w.denseRange_algebraMap K).inter_nhds_nonempty hU
  have hk1 : w.valuation K k ≤ 1 := by
    rw [← adicCompletion.valuation_algebraMap, ← sub_sub_cancel x (algebraMap K _ k)]
    exact Valuation.map_sub_le _ hx (le_of_lt hk)
  obtain ⟨r, hr⟩ := exists_valuation_sub_lt_of_integer w hk1 1
  refine ⟨r, ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (algebraMap K _ k)]
  refine Valuation.map_sub_lt _ hk ?_
  rwa [IsScalarTower.algebraMap_apply R K, ← map_sub, adicCompletion.valuation_algebraMap]

lemma residue_eq_zero_iff_valuation_lt_one {x : w.adicCompletionIntegers K} :
    IsLocalRing.residue _ x = 0 ↔ adicCompletion.valuation K w x < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (adicCompletionIntegers.isIntegers K w).isUnit_iff_valuation_eq_one]
  exact (lt_iff_le_and_ne.trans (and_iff_right x.property)).symm

instance [Finite (R ⧸ w.asIdeal)] :
    Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers K)) := by
  let f := (IsLocalRing.residue _).comp (algebraMap R (w.adicCompletionIntegers K))
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨r, hr⟩ := w.exists_valuation_sub_algebraMap_lt_one x.property
    refine ⟨r, (sub_eq_zero.mp ?_).symm⟩
    rw [RingHom.comp_apply, ← map_sub, residue_eq_zero_iff_valuation_lt_one]
    exact hr
  have hw : ∀ r ∈ w.asIdeal, f r = 0 := fun r hr ↦
    w.residue_eq_zero_iff_valuation_lt_one.mpr <|
      (adicCompletion.valuation_algebraMap' w r).trans_lt ((valuation_lt_one_iff_mem w r).mpr hr)
  exact .of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ hw hf)

variable [Ring.HasFiniteQuotients R]

instance : IsNonarchimedeanLocalField (w.adicCompletion K) :=
  have : Finite (R ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let v := adicCompletion.valuation K w
  have : IsDiscreteValuationRing v.integer :=
    inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers K))
  have : Finite (IsLocalRing.ResidueField v.integer) :=
    inferInstanceAs (Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers K)))
  .of_valuation v

instance [CharZero K] : CharZero (w.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective

omit [Ring.HasFiniteQuotients R] in
lemma mem_integer_adicCompletion_iff {x : w.adicCompletion K} :
    x ∈ 𝒪[w.adicCompletion K] ↔ x ∈ w.adicCompletionIntegers K :=
  (ValuativeRel.isEquiv (ValuativeRel.valuation _) (adicCompletion.valuation K w)).le_one_iff_le_one

end IsDedekindDomain.HeightOneSpectrum

open IsDedekindDomain HeightOneSpectrum

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]

section Dense

lemma isNontrivial_adicAbv (v : HeightOneSpectrum (𝓞 K)) :
    (HeightOneSpectrum.adicAbv K v).IsNontrivial := by
  obtain ⟨x, hx, hx0⟩ := v.asIdeal.ne_bot_iff.mp v.ne_bot
  exact ⟨x, by simpa using hx0, ((v.adicAbv_coe_lt_one_iff _ x).mpr hx).ne⟩

lemma not_isEquiv_adicAbv {v w : HeightOneSpectrum (𝓞 K)} (h : v ≠ w) :
    ¬ (HeightOneSpectrum.adicAbv K v).IsEquiv (HeightOneSpectrum.adicAbv K w) := by
  intro hvw
  refine h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top fun x hx ↦ ?_))
  exact (w.adicAbv_coe_lt_one_iff _ x).mp
    (hvw.lt_one_iff.mp ((v.adicAbv_coe_lt_one_iff _ x).mpr hx))

lemma isometry_embedding (v : HeightOneSpectrum (𝓞 K)) :
    Isometry ((FinitePlace.embedding v).comp
      (WithAbs.equiv (HeightOneSpectrum.adicAbv K v)).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ fun _ ↦ FinitePlace.norm_embedding _ _

theorem denseRange_algebraMap_pi_adicCompletion {ι : Type*} [Finite ι]
    {w : ι → HeightOneSpectrum (𝓞 K)} (hw : Function.Injective w) :
    DenseRange (algebraMap K (∀ i, (w i).adicCompletion K)) := by
  have h : ⇑(algebraMap K (∀ i, (w i).adicCompletion K)) =
      (Pi.map fun i ↦ (FinitePlace.embedding (w i)).comp
        (WithAbs.equiv (HeightOneSpectrum.adicAbv K (w i))).toRingHom) ∘
      algebraMap K (∀ i, WithAbs (HeightOneSpectrum.adicAbv K (w i))) := rfl
  rw [h]
  refine (DenseRange.piMap fun i ↦ ?_).comp
    (AbsoluteValue.denseRange_algebraMap_pi (fun i ↦ isNontrivial_adicAbv (w i))
      fun i j hij ↦ not_isEquiv_adicAbv (hw.ne hij)) (.piMap fun i ↦ ?_)
  · have := (w i).denseRange_algebraMap K
    rwa [DenseRange, ← (WithAbs.equiv (HeightOneSpectrum.adicAbv K (w i))).surjective.range_comp]
      at this
  · exact (isometry_embedding (w i)).continuous

end Dense

section Integral

variable {p}

lemma dvd_of_forall_valuation_le {y : 𝓞 K} (h : ∀ w : HeightOneSpectrum (𝓞 K),
    (p : 𝓞 K) ∈ w.asIdeal → w.valuation K (y / p) ≤ 1) : (p : 𝓞 K) ∣ y := by
  obtain ⟨z, hz⟩ := mem_integers_of_valuation_le_one K (y / p : K) fun w ↦ by
    by_cases hw : (p : 𝓞 K) ∈ w.asIdeal
    · exact h w hw
    · have := (w.valuation_eq_one_iff_notMem (K := K)).mpr hw
      rw [map_natCast] at this
      rw [map_div₀, this, div_one]
      exact w.valuation_le_one y
  refine ⟨z, RingOfIntegers.ext ?_⟩
  rw [eq_div_iff (by simp [hp.out.ne_zero])] at hz
  simpa [mul_comm] using hz.symm

lemma sum_mem_adicCompletionIntegers (w : HeightOneSpectrum (𝓞 K))
    [Algebra ℚ_[p] (w.adicCompletion K)] [ContinuousSMul ℚ_[p] (w.adicCompletion K)]
    {ι : Type*} [Fintype ι] (a : ι → ℤ_[p]) (x : ι → 𝓞 K) :
    ∑ i, algebraMap ℚ_[p] (w.adicCompletion K) (a i) * algebraMap K _ (x i) ∈
      w.adicCompletionIntegers K :=
  sum_mem fun i _ ↦ mul_mem (w.mem_integer_adicCompletion_iff.mp
    (IsNonarchimedeanLocalField.valuation_algebraMap_le_one (F := w.adicCompletion K) (a i)))
    (w.coe_algebraMap_mem (𝓞 K) K (x i))

variable (K p) in
/-- The finite places of `K` above `p`. -/
abbrev PlacesOver : Type _ := {w : HeightOneSpectrum (𝓞 K) // (p : 𝓞 K) ∈ w.asIdeal}

variable [∀ w : PlacesOver K p, Algebra ℚ_[p] (w.val.adicCompletion K)]
  [∀ w : PlacesOver K p, ContinuousSMul ℚ_[p] (w.val.adicCompletion K)]

lemma norm_lt_one_of_sum_eq_zero {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
    {c : ι → ℤ_[p]} (h : ∀ w : PlacesOver K p,
      ∑ i, algebraMap ℚ_[p] (w.val.adicCompletion K) (c i) * algebraMap K _ (b i) = 0) (i : ι) :
    ‖c i‖ < 1 := by
  have hc (i) : ∃ (m : ℤ) (a : ℤ_[p]), c i = m + p * a := by
    obtain ⟨a, ha⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.norm_sub_zmodRepr_lt_one (c i))
    exact ⟨(c i).zmodRepr, a, by rw [← ha]; push_cast; ring⟩
  choose m a hma using hc
  have hy (w : PlacesOver K p) :
      algebraMap K (w.val.adicCompletion K) ((∑ i, m i • b i : 𝓞 K) / p) ∈
        w.val.adicCompletionIntegers K := by
    have hp0 : (p : w.val.adicCompletion K) ≠ 0 := by simp [hp.out.ne_zero]
    have := h w
    simp only [hma, PadicInt.coe_add, PadicInt.coe_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, PadicInt.coe_natCast, PadicInt.coe_intCast, map_natCast, map_intCast,
      mul_assoc, ← Finset.mul_sum] at this
    convert neg_mem (sum_mem_adicCompletionIntegers w.val a fun i ↦ b i) using 1
    rw [map_div₀, map_natCast, div_eq_iff hp0, neg_mul, eq_neg_iff_add_eq_zero, mul_comm, ← this]
    simp
  obtain ⟨z, hz⟩ : (p : 𝓞 K) ∣ ∑ i, m i • b i := dvd_of_forall_valuation_le fun w hw ↦ by
    rw [← adicCompletion.valuation_algebraMap]
    exact hy ⟨w, hw⟩
  have hm : (p : ℤ) ∣ m i := ⟨b.repr z i, by
    have := congr(b.repr $hz i)
    rw [b.repr_sum_self] at this
    rw [this, ← nsmul_eq_mul, map_nsmul]
    simp⟩
  rw [PadicInt.norm_lt_one_iff_dvd, hma]
  exact dvd_add (by simpa using map_dvd (Int.castRingHom ℤ_[p]) hm) (dvd_mul_right _ _)

variable (K p) in
/-- The diagonal images in `∏ w ∣ p, K_w` of the elements of an integral basis of `K`. -/
noncomputable def diagIntegralBasis (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    ∀ w : PlacesOver K p, w.val.adicCompletion K :=
  algebraMap K _ (integralBasis K i)

variable (K p) in
theorem linearIndependent_diagIntegralBasis :
    LinearIndependent ℚ_[p] (diagIntegralBasis K p) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  by_contra! hne
  obtain ⟨i₁, hi₁⟩ := hne
  have : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := ⟨i₁⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i ↦ ‖c i‖
  have h0 : 0 < ‖c i₀‖ := (norm_pos_iff.mpr hi₁).trans_le (hi₀ i₁)
  have hle (i) : ‖(c i₀)⁻¹ * c i‖ ≤ 1 := by
    rw [norm_mul, norm_inv, inv_mul_le_one₀ h0]
    exact hi₀ i
  refine (norm_lt_one_of_sum_eq_zero (RingOfIntegers.basis K) (c := fun i ↦ ⟨_, hle i⟩)
    (fun w ↦ ?_) i₀).ne ?_
  · have := congr(algebraMap ℚ_[p] (w.val.adicCompletion K) (c i₀)⁻¹ * $hc w)
    simpa [Finset.mul_sum, diagIntegralBasis, Algebra.smul_def, mul_assoc] using this
  · exact (congrArg norm (inv_mul_cancel₀ (norm_pos_iff.mp h0))).trans norm_one

instance : Finite (PlacesOver K p) := by
  have h : (Ideal.span {(p : 𝓞 K)}) ≠ 0 := by simp [hp.out.ne_zero]
  have := (Ideal.finite_factors h).to_subtype
  simp only [Ideal.dvd_span_singleton] at this
  exact this

variable (K p) in
theorem span_diagIntegralBasis :
    Submodule.span ℚ_[p] (Set.range (diagIntegralBasis K p)) = ⊤ := by
  set V := Submodule.span ℚ_[p] (Set.range (diagIntegralBasis K p))
  have hV : FiniteDimensional ℚ_[p] V := .span_of_finite _ (Set.finite_range _)
  have hcl : IsClosed (V : Set (∀ w : PlacesOver K p, w.val.adicCompletion K)) :=
    V.isClosed_of_finiteDimensional
  have hd : Dense (V : Set (∀ w : PlacesOver K p, w.val.adicCompletion K)) := by
    refine (denseRange_algebraMap_pi_adicCompletion Subtype.val_injective).mono ?_
    rintro _ ⟨x, rfl⟩
    rw [← (integralBasis K).sum_repr x, map_sum]
    refine V.sum_mem fun i _ ↦ ?_
    convert V.smul_mem ((integralBasis K).repr x i : ℚ_[p]) (Submodule.subset_span ⟨i, rfl⟩) using 1
    ext w : 1
    simp [diagIntegralBasis, Algebra.smul_def]
  exact SetLike.coe_injective (hcl.closure_eq.symm.trans hd.closure_eq)

variable (K p) in
/-- The `ℚ_[p]`-basis of `∏ w ∣ p, K_w` given by the diagonal images of an integral basis of `K`. -/
noncomputable def padicBasis : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ_[p]
    (∀ w : PlacesOver K p, w.val.adicCompletion K) :=
  .mk (linearIndependent_diagIntegralBasis K p) (span_diagIntegralBasis K p).ge

theorem sum_trace_adicCompletion [Fintype (PlacesOver K p)] (x : K) :
    ∑ w : PlacesOver K p, Algebra.trace ℚ_[p] (w.val.adicCompletion K) (algebraMap K _ x) =
      Algebra.trace ℚ K x := by
  have (w : PlacesOver K p) : FiniteDimensional ℚ_[p] (w.val.adicCompletion K) :=
    IsNonarchimedeanLocalField.finiteDimensional_padic _ p
  rw [← eq_ratCast (algebraMap ℚ ℚ_[p]), ← Algebra.trace_algebraMap_eq_of_basis (integralBasis K)
    (padicBasis K p) (fun i ↦ by simp [padicBasis, diagIntegralBasis]), Algebra.trace_pi_apply]
  rfl

end Integral

end NumberField
