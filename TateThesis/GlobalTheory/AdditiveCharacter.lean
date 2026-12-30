/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TateThesis.GlobalTheory.Completion
public import TateThesis.LocalTheory.AdditiveCharacter
public import TateThesis.RestrictedProduct.Character

import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Trace.Basic

/-!
# Additive characters of the adele ring of a number field

Let `K` be a number field. We define the standard character `ψ_K = ∏ v, ψ_v` of the adele ring of
`K`, where `ψ_v` is `x ↦ e ^ (-2πi Tr x)` at the infinite places and `Padic.stdAddChar ∘ Tr` at the
finite places above `p`, and prove that it is continuous, nontrivial, and trivial on `K`.

## Main definitions

* `NumberField.InfinitePlace.Completion.stdAddChar v`: the character `x ↦ e ^ (-2πi Tr x)` of `K_v`.
* `NumberField.InfiniteAdeleRing.stdAddChar K`, `NumberField.FiniteAdeleRing.stdAddChar K`: the
  products of the local characters over the infinite and the finite places.
* `NumberField.AdeleRing.stdAddChar K`: the standard character `ψ_K` of the adele ring of `K`.
* `Rat.AdeleRing`, `Rat.AdeleRing.stdAddChar`: the adele ring of `ℚ`, written as
  `ℝ × Πʳ p, [ℚ_[p], ℤ_[p]]`, and its standard character `ψ_ℚ`.
* `NumberField.AdeleRing.trace K`: the trace `𝔸_K → 𝔸_ℚ`.

## Main results

* `Rat.finprod_stdAddChar`: the product over all `p` of the standard characters of `ℚ_[p]` is
  `q ↦ e ^ (2πi q)` on `ℚ`.
* `NumberField.AdeleRing.continuous_stdAddChar`, `NumberField.AdeleRing.stdAddChar_ne_one`.
* `NumberField.AdeleRing.stdAddChar_eq_trace`: `ψ_K = ψ_ℚ ∘ Tr`.
* `NumberField.AdeleRing.stdAddChar_algebraMap`: the character `ψ_K` is trivial on `K`.
-/

@[expose] public section

open NumberField IsDedekindDomain HeightOneSpectrum ValuativeRel
open scoped FourierTransform RestrictedProduct

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

theorem AddChar.map_sum_eq_prod {A M ι : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]

theorem finprod_fiberwise {α β M : Type*} [CommMonoid M] (f : α → β) {g : α → M}
    (hg : g.HasFiniteMulSupport) : ∏ᶠ b, ∏ᶠ (a) (_ : f a = b), g a = ∏ᶠ a, g a := by
  classical
  rw [finprod_eq_prod g hg, ← finprod_prod_filter f]
  exact finprod_congr fun b ↦ finprod_cond_eq_prod_of_cond_iff _ fun {a} ha ↦ by
    simpa using fun _ ↦ hg.mem_toFinset.mpr ha

namespace Rat

lemma norm_le_one_iff_not_dvd_den (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ‖(q : ℚ_[p])‖ ≤ 1 ↔ ¬ p ∣ q.den := by
  rw [Padic.norm_rat_le_one_iff_padicValuation_le_one, Rat.padicValuation_le_one_iff]

lemma exists_intCast_eq_of_forall_norm_le_one {q : ℚ}
    (h : ∀ p : Nat.Primes, ‖(q : ℚ_[p])‖ ≤ 1) : ∃ m : ℤ, q = m := by
  refine ⟨q.num, (Rat.den_eq_one_iff q).mp ?_ |>.symm⟩
  refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  exact (norm_le_one_iff_not_dvd_den p q).mp (h ⟨p, hp⟩)

lemma finite_one_lt_norm (q : ℚ) : {p : Nat.Primes | ¬ ‖(q : ℚ_[p])‖ ≤ 1}.Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val) (q.den.primeFactors.finite_toSet.subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨p, hp, rfl⟩
  rw [Set.mem_ofPred_eq, norm_le_one_iff_not_dvd_den, not_not] at hp
  simp [p.property, hp]

lemma norm_intCast_div_pow_le_one {p l : Nat.Primes} (h : p ≠ l) (a : ℤ) (n : ℕ) :
    ‖((a / (l : ℕ) ^ n : ℚ) : ℚ_[p])‖ ≤ 1 := by
  have hl : ‖((l : ℕ) : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff, Nat.coprime_primes p.property l.property]
    exact fun h' ↦ h (Subtype.ext h')
  push_cast
  rw [norm_div, norm_pow, hl, one_pow, div_one]
  exact Padic.norm_int_le_one a

lemma hasFiniteMulSupport_stdAddChar (q : ℚ) :
    (fun p : Nat.Primes ↦ Padic.stdAddChar (q : ℚ_[p])).HasFiniteMulSupport :=
  (finite_one_lt_norm q).subset fun _ hp h ↦ hp (Padic.stdAddChar_eq_one h)

theorem finprod_stdAddChar (q : ℚ) :
    ∏ᶠ p : Nat.Primes, Padic.stdAddChar (q : ℚ_[p]) = 𝐞 (q : ℝ) := by
  classical
  let r (p : Nat.Primes) : ℚ := (q : ℚ_[p]).residue / (p : ℕ) ^ (q : ℚ_[p]).poleOrder
  let T := (finite_one_lt_norm q).toFinset
  obtain ⟨m, hm⟩ : ∃ m : ℤ, q - ∑ p ∈ T, r p = m := by
    refine exists_intCast_eq_of_forall_norm_le_one fun p ↦ ?_
    change _ ∈ PadicInt.subring p
    have hr (l) (hl : p ≠ l) : (r l : ℚ_[p]) ∈ PadicInt.subring p :=
      norm_intCast_div_pow_le_one hl _ _
    push_cast
    by_cases hp : p ∈ T
    · rw [← Finset.add_sum_erase _ _ hp, ← sub_sub]
      refine sub_mem ?_ (sum_mem fun l hl ↦ hr l (Finset.ne_of_mem_erase hl).symm)
      simpa [r] using (q : ℚ_[p]).norm_sub_residue_div_le_one
    · exact sub_mem (by simpa [T] using hp) (sum_mem fun l hl ↦ hr l fun h ↦ hp (h ▸ hl))
  have hT : Function.mulSupport (fun p : Nat.Primes ↦ Padic.stdAddChar (q : ℚ_[p])) ⊆ T :=
    fun p hp ↦ by simpa [T] using fun h ↦ hp (Padic.stdAddChar_eq_one h)
  have hq : (q : ℝ) = m + ∑ p ∈ T, (r p : ℝ) := by exact_mod_cast eq_add_of_sub_eq hm
  rw [finprod_eq_prod_of_mulSupport_subset _ hT, hq, AddChar.map_add_eq_mul,
    Real.fourierChar_intCast, one_mul, AddChar.map_sum_eq_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by simp [Padic.stdAddChar_apply, r]

/-- The adele ring of `ℚ`, written as `ℝ × Πʳ p, [ℚ_[p], ℤ_[p]]`. -/
abbrev AdeleRing : Type := ℝ × Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p]

namespace AdeleRing

lemma stdAddChar_aux : ∀ᶠ p : Nat.Primes in Filter.cofinite,
    ∀ x ∈ PadicInt.subring p, Padic.stdAddChar x = 1 :=
  .of_forall fun _ _ hx ↦ Padic.stdAddChar_eq_one hx

/-- The standard character `(x, y) ↦ e ^ (-2πi x) * ∏ᶠ p, ψ_p (y p)` of the adele ring of `ℚ`. -/
noncomputable def stdAddChar : AddChar AdeleRing Circle :=
  Real.fourierChar.compAddMonoidHom (-.fst _ _) *
    (RestrictedProduct.addChar (fun p : Nat.Primes ↦ Padic.stdAddChar (p := p))
      stdAddChar_aux).compAddMonoidHom (.snd _ _)

lemma stdAddChar_apply (x : AdeleRing) :
    stdAddChar x = 𝐞 (-x.1) * ∏ᶠ p, Padic.stdAddChar (x.2 p) := rfl

theorem continuous_stdAddChar : Continuous stdAddChar :=
  (Real.continuous_fourierChar.comp continuous_fst.neg).mul
    ((RestrictedProduct.continuous_addChar stdAddChar_aux fun _ ↦ Padic.continuous_stdAddChar).comp
      continuous_snd)

theorem stdAddChar_ne_one : stdAddChar ≠ 1 := by
  refine DFunLike.ne_iff.mpr ⟨(1 / 2, 0), ?_⟩
  rw [stdAddChar_apply, one_apply]
  simp only [RestrictedProduct.zero_apply, AddChar.map_zero_eq_one, finprod_one, mul_one, Ne,
    Real.fourierChar_eq_one_iff]
  rintro ⟨n, hn⟩
  have : (2 * n : ℝ) = -1 := by linarith
  exact (by lia : (2 * n : ℤ) ≠ -1) (by exact_mod_cast this)

/-- The diagonal embedding of `ℚ` in its adele ring. -/
noncomputable def diag (q : ℚ) : AdeleRing :=
  (q, ⟨fun _ ↦ q, finite_one_lt_norm q⟩)

theorem stdAddChar_diag (q : ℚ) : stdAddChar (diag q) = 1 := by
  refine (congrArg (𝐞 (-q : ℝ) * ·) (finprod_stdAddChar q)).trans ?_
  rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

end AdeleRing

end Rat

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] (v : InfinitePlace K)

/-- The trace `Tr_{K_v / ℝ}` of the completion of `K` at an infinite place `v`: the identity if
`K_v ≅ ℝ`, and `z ↦ 2 * re z` if `K_v ≅ ℂ`. -/
noncomputable def realTrace : v.Completion →+ ℝ where
  toFun x := v.mult * (extensionEmbedding v x).re
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

lemma realTrace_apply (x : v.Completion) :
    realTrace v x = v.mult * (extensionEmbedding v x).re := rfl

variable {v} in
lemma realTrace_of_isReal (hv : v.IsReal) (x : v.Completion) :
    realTrace v x = extensionEmbeddingOfIsReal hv x := by
  rw [realTrace_apply, ← extensionEmbeddingOfIsReal_apply hv, Complex.ofReal_re, mult,
    ite_eq_left hv, Nat.cast_one, one_mul]

variable {v} in
lemma realTrace_of_isComplex (hv : v.IsComplex) (x : v.Completion) :
    realTrace v x = Algebra.trace ℝ ℂ (extensionEmbedding v x) := by
  simp [realTrace_apply, mult, not_isReal_iff_isComplex.mpr hv, Algebra.trace_complex_apply]

@[fun_prop]
lemma continuous_realTrace : Continuous (realTrace v) :=
  continuous_const.mul (Complex.continuous_re.comp (isometry_extensionEmbedding v).continuous)

lemma realTrace_algebraMap (x : K) :
    realTrace v (algebraMap K _ x) = v.mult * (v.embedding x).re := by
  rw [realTrace_apply, AbsoluteValue.Completion.algebraMap_def, extensionEmbedding_coe]
  rfl

/-- The standard character `x ↦ e ^ (-2πi Tr x)` of the completion of `K` at an infinite place. -/
noncomputable def stdAddChar : AddChar v.Completion Circle :=
  Real.fourierChar.compAddMonoidHom (-realTrace v)

lemma stdAddChar_apply (x : v.Completion) : stdAddChar v x = 𝐞 (-realTrace v x) := rfl

lemma continuous_stdAddChar : Continuous (stdAddChar v) :=
  Real.continuous_fourierChar.comp (continuous_realTrace v).neg

theorem sum_realTrace [NumberField K] (x : K) :
    ∑ v : InfinitePlace K, realTrace v (algebraMap K _ x) = Algebra.trace ℚ K x := by
  classical
  have key : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ x := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ fun _ ↦ rfl
  rw [← Complex.ratCast_re, key, Complex.re_sum, ← Finset.sum_fiberwise _ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [realTrace_algebraMap, ← card_filter_mk_eq, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun φ hφ ↦ ?_
  rw [Finset.mem_filter_univ, ← mk_embedding v, mk_eq_iff] at hφ
  obtain rfl | hφ := hφ
  · rfl
  · simp [← hφ]

end NumberField.InfinitePlace.Completion


namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The standard character of `K_∞ = ∏ v ∣ ∞, K_v`, given by `x ↦ ∏ v, e ^ (-2πi Tr (x v))`. -/
noncomputable def InfiniteAdeleRing.stdAddChar : AddChar (InfiniteAdeleRing K) Circle where
  toFun x := ∏ v, InfinitePlace.Completion.stdAddChar v (x v)
  map_zero_eq_one' := Finset.prod_eq_one fun v _ ↦ AddChar.map_zero_eq_one _
  map_add_eq_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ AddChar.map_add_eq_mul _ _ _

lemma FiniteAdeleRing.stdAddChar_aux : ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
    ∀ x ∈ w.adicCompletionIntegers K,
      IsNonarchimedeanLocalField.stdAddChar (w.adicCompletion K) x = 1 :=
  .of_forall fun w _ hx ↦
    IsNonarchimedeanLocalField.stdAddChar_eq_one ((mem_integer_adicCompletion_iff w).mpr hx)

/-- The standard character of the finite adeles, given by `x ↦ ∏ᶠ w, ψ_w (x w)`. -/
noncomputable def FiniteAdeleRing.stdAddChar : AddChar (FiniteAdeleRing (𝓞 K) K) Circle :=
  RestrictedProduct.addChar
    (fun w ↦ IsNonarchimedeanLocalField.stdAddChar (w.adicCompletion K)) (stdAddChar_aux K)

lemma FiniteAdeleRing.stdAddChar_apply (x : FiniteAdeleRing (𝓞 K) K) : stdAddChar K x =
    ∏ᶠ w, IsNonarchimedeanLocalField.stdAddChar (w.adicCompletion K) (x w) := rfl

lemma FiniteAdeleRing.hasFiniteMulSupport_stdAddChar (x : FiniteAdeleRing (𝓞 K) K) :
    (fun w ↦
      IsNonarchimedeanLocalField.stdAddChar (w.adicCompletion K) (x w)).HasFiniteMulSupport :=
  RestrictedProduct.hasFiniteMulSupport_addChar (stdAddChar_aux K) x

/-- The standard character `ψ_K = ∏ v, ψ_v` of the adele ring of a number field `K`. -/
noncomputable def AdeleRing.stdAddChar : AddChar (AdeleRing (𝓞 K) K) Circle :=
  (InfiniteAdeleRing.stdAddChar K).compAddMonoidHom (.fst _ _) *
    (FiniteAdeleRing.stdAddChar K).compAddMonoidHom (.snd _ _)

lemma AdeleRing.stdAddChar_apply (x : AdeleRing (𝓞 K) K) : AdeleRing.stdAddChar K x =
    InfiniteAdeleRing.stdAddChar K x.1 * FiniteAdeleRing.stdAddChar K x.2 := rfl

lemma InfiniteAdeleRing.continuous_stdAddChar : Continuous (InfiniteAdeleRing.stdAddChar K) :=
  continuous_finsetProd _ fun v _ ↦
    (InfinitePlace.Completion.continuous_stdAddChar v).comp (continuous_apply v)

lemma FiniteAdeleRing.continuous_stdAddChar : Continuous (FiniteAdeleRing.stdAddChar K) :=
  RestrictedProduct.continuous_addChar _ fun _ ↦
    IsNonarchimedeanLocalField.continuous_stdAddChar _

theorem AdeleRing.continuous_stdAddChar : Continuous (AdeleRing.stdAddChar K) :=
  ((InfiniteAdeleRing.continuous_stdAddChar K).comp continuous_fst).mul
    ((FiniteAdeleRing.continuous_stdAddChar K).comp continuous_snd)

variable {K}

variable (K) in
/-- The trace `K_∞ → ℝ`, given by `x ↦ ∑ v, Tr (x v)`. -/
noncomputable def InfiniteAdeleRing.trace : InfiniteAdeleRing K →+ ℝ :=
  ∑ v, (InfinitePlace.Completion.realTrace v).comp (Pi.evalAddMonoidHom _ v)

lemma InfiniteAdeleRing.trace_apply (x : InfiniteAdeleRing K) :
    InfiniteAdeleRing.trace K x = ∑ v, InfinitePlace.Completion.realTrace v (x v) :=
  sum_apply _ _ _

lemma InfiniteAdeleRing.trace_algebraMap (x : K) :
    InfiniteAdeleRing.trace K (algebraMap K _ x) = Algebra.trace ℚ K x :=
  (trace_apply _).trans (InfinitePlace.Completion.sum_realTrace x)

lemma InfiniteAdeleRing.stdAddChar_eq_trace (x : InfiniteAdeleRing K) :
    InfiniteAdeleRing.stdAddChar K x = 𝐞 (-InfiniteAdeleRing.trace K x) := by
  rw [trace_apply, ← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod]
  rfl

lemma residueChar_adicCompletion_eq_iff {w : HeightOneSpectrum (𝓞 K)} {p : ℕ} [Fact p.Prime] :
    IsNonarchimedeanLocalField.residueChar (w.adicCompletion K) = p ↔ (p : 𝓞 K) ∈ w.asIdeal := by
  have h : adicCompletion.valuation K w p = w.valuation K (algebraMap (𝓞 K) K p) := by
    rw [← adicCompletion.valuation_algebraMap', map_natCast (algebraMap (𝓞 K) _)]
  rw [← valuation_lt_one_iff_mem (K := K), ← h, ← Nat.prime_dvd_prime_iff_eq Fact.out Fact.out,
    ← IsNonarchimedeanLocalField.valuation_natCast_lt_one_iff]
  exact (ValuativeRel.isEquiv (valuation _) (adicCompletion.valuation K w)).lt_one_iff_lt_one

lemma PlacesOver.valuation_lt_one {p : ℕ} [Fact p.Prime] (w : PlacesOver K p) :
    valuation (w.val.adicCompletion K) p < 1 := by
  rw [IsNonarchimedeanLocalField.valuation_natCast_lt_one_iff,
    residueChar_adicCompletion_eq_iff.mpr w.property]

/-- The rational prime below a finite place of `K`. -/
noncomputable def primeBelow (w : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  ⟨IsNonarchimedeanLocalField.residueChar (w.adicCompletion K), Fact.out⟩

lemma primeBelow_eq_iff {w : HeightOneSpectrum (𝓞 K)} {p : Nat.Primes} :
    primeBelow w = p ↔ ((p : ℕ) : 𝓞 K) ∈ w.asIdeal :=
  Subtype.ext_iff.trans residueChar_adicCompletion_eq_iff

section Trace

variable (p : ℕ) [Fact p.Prime]

noncomputable instance : Fintype (PlacesOver K p) := .ofFinite _

/-- The trace of `∏ w ∣ p, K_w` over `ℚ_[p]`, given by `x ↦ ∑ w ∣ p, Tr (x w)`. -/
noncomputable def padicTrace : (∀ w : PlacesOver K p, w.val.adicCompletion K) →+ ℚ_[p] :=
  letI (w : PlacesOver K p) : Algebra ℚ_[p] (w.val.adicCompletion K) :=
    IsNonarchimedeanLocalField.padicAlgebra _ p w.valuation_lt_one
  ∑ w : PlacesOver K p, (Algebra.trace ℚ_[p] (w.val.adicCompletion K)).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom _ w)

variable {p}

lemma padicTrace_mem {x : ∀ w : PlacesOver K p, w.val.adicCompletion K}
    (hx : ∀ w, x w ∈ w.val.adicCompletionIntegers K) : padicTrace p x ∈ PadicInt.subring p := by
  let (w : PlacesOver K p) : Algebra ℚ_[p] (w.val.adicCompletion K) :=
    IsNonarchimedeanLocalField.padicAlgebra _ p w.valuation_lt_one
  have (w : PlacesOver K p) : ContinuousSMul ℚ_[p] (w.val.adicCompletion K) :=
    IsNonarchimedeanLocalField.padicAlgebra_continuousSMul w.valuation_lt_one
  simp only [padicTrace, sum_apply]
  exact sum_mem fun w _ ↦ IsNonarchimedeanLocalField.norm_trace_le_one
    ((mem_integer_adicCompletion_iff _).mpr (hx w))

lemma padicTrace_algebraMap (x : K) :
    padicTrace p (fun _ : PlacesOver K p ↦ algebraMap K _ x) = Algebra.trace ℚ K x := by
  let (w : PlacesOver K p) : Algebra ℚ_[p] (w.val.adicCompletion K) :=
    IsNonarchimedeanLocalField.padicAlgebra _ p w.valuation_lt_one
  have (w : PlacesOver K p) : ContinuousSMul ℚ_[p] (w.val.adicCompletion K) :=
    IsNonarchimedeanLocalField.padicAlgebra_continuousSMul w.valuation_lt_one
  rw [← sum_trace_adicCompletion, padicTrace, sum_apply]
  rfl

lemma stdAddChar_padicTrace (x : ∀ w : PlacesOver K p, w.val.adicCompletion K) :
    Padic.stdAddChar (padicTrace p x) =
      ∏ w, IsNonarchimedeanLocalField.stdAddChar (w.val.adicCompletion K) (x w) := by
  let (w : PlacesOver K p) : Algebra ℚ_[p] (w.val.adicCompletion K) :=
    IsNonarchimedeanLocalField.padicAlgebra _ p w.valuation_lt_one
  have (w : PlacesOver K p) : ContinuousSMul ℚ_[p] (w.val.adicCompletion K) :=
    IsNonarchimedeanLocalField.padicAlgebra_continuousSMul w.valuation_lt_one
  simp_rw [IsNonarchimedeanLocalField.stdAddChar_apply p]
  rw [← AddChar.map_sum_eq_prod, padicTrace, sum_apply]
  rfl

variable (K) in
/-- The trace `𝔸_K → 𝔸_ℚ` on the finite adeles, given by `(x w) ↦ (∑ w ∣ p, Tr (x w))`. -/
noncomputable def FiniteAdeleRing.trace :
    FiniteAdeleRing (𝓞 K) K →+ Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p] where
  toFun x := ⟨fun p ↦ padicTrace p fun w ↦ x w.val, by
    refine (x.cofinite_mem_adicCompletionIntegers.image primeBelow).subset fun p hp ↦ ?_
    by_contra! h
    refine hp (padicTrace_mem fun w ↦ ?_)
    by_contra hw
    exact h ⟨w.val, hw, primeBelow_eq_iff.mpr w.property⟩⟩
  map_zero' := by
    ext p
    exact map_zero (padicTrace _)
  map_add' x y := by
    ext p
    exact map_add (padicTrace _) _ _

lemma FiniteAdeleRing.trace_apply (x : FiniteAdeleRing (𝓞 K) K) (p : Nat.Primes) :
    FiniteAdeleRing.trace K x p = padicTrace p fun w ↦ x w.val := rfl

variable (K) in
/-- The trace `𝔸_K → 𝔸_ℚ`. -/
noncomputable def AdeleRing.trace : AdeleRing (𝓞 K) K →+ Rat.AdeleRing :=
  .prodMap (InfiniteAdeleRing.trace K) (FiniteAdeleRing.trace K)

lemma AdeleRing.trace_algebraMap (x : K) :
    AdeleRing.trace K (algebraMap K _ x) = Rat.AdeleRing.diag (Algebra.trace ℚ K x) :=
  Prod.ext (InfiniteAdeleRing.trace_algebraMap x)
    (RestrictedProduct.ext _ _ fun _ ↦ padicTrace_algebraMap x)

theorem FiniteAdeleRing.stdAddChar_eq_trace (x : FiniteAdeleRing (𝓞 K) K) :
    FiniteAdeleRing.stdAddChar K x =
      ∏ᶠ p : Nat.Primes, Padic.stdAddChar (FiniteAdeleRing.trace K x p) := by
  rw [stdAddChar_apply, ← finprod_fiberwise primeBelow (hasFiniteMulSupport_stdAddChar K _)]
  refine finprod_congr fun p ↦ ?_
  simp_rw [trace_apply, stdAddChar_padicTrace, ← finprod_eq_prod_of_fintype, primeBelow_eq_iff]
  exact (finprod_subtype_eq_finprod_cond _).symm

theorem AdeleRing.stdAddChar_eq_trace (x : AdeleRing (𝓞 K) K) :
    AdeleRing.stdAddChar K x = Rat.AdeleRing.stdAddChar (AdeleRing.trace K x) := by
  rw [stdAddChar_apply, FiniteAdeleRing.stdAddChar_eq_trace, Rat.AdeleRing.stdAddChar_apply,
    InfiniteAdeleRing.stdAddChar_eq_trace]
  rfl

end Trace

@[simp]
theorem AdeleRing.stdAddChar_algebraMap (x : K) :
    AdeleRing.stdAddChar K (algebraMap K _ x) = 1 := by
  rw [stdAddChar_eq_trace, trace_algebraMap, Rat.AdeleRing.stdAddChar_diag]

variable (K) in
theorem InfiniteAdeleRing.stdAddChar_ne_one : InfiniteAdeleRing.stdAddChar K ≠ 1 := by
  refine DFunLike.ne_iff.mpr ⟨algebraMap K _ (algebraMap ℚ K (2 * Module.finrank ℚ K)⁻¹), ?_⟩
  have h : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [stdAddChar_eq_trace, trace_algebraMap, Algebra.trace_algebraMap, one_apply, Ne,
    Real.fourierChar_eq_one_iff]
  rintro ⟨n, hn⟩
  have : (2 * n : ℝ) = -1 := by
    rw [← hn, nsmul_eq_mul]
    push_cast
    field_simp
  exact (by lia : (2 * n : ℤ) ≠ -1) (by exact_mod_cast this)

variable (K) in
theorem AdeleRing.stdAddChar_ne_one : AdeleRing.stdAddChar K ≠ 1 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp (InfiniteAdeleRing.stdAddChar_ne_one K)
  refine DFunLike.ne_iff.mpr ⟨(x, 0), ?_⟩
  rwa [stdAddChar_apply, AddChar.map_zero_eq_one, mul_one]

end NumberField
