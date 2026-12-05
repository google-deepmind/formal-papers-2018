module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.RandomModelBase
public import Papers.arxiv_1804_09847.RandomModelEuler
public import Papers.arxiv_1804_09847.RandomModelMoments

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Probabilistic Random Model: Dirichlet Series, Tail Bounds, and Non-Vacuity

This module re-exports `RandomModelBase`, `RandomModelEuler`, and `RandomModelMoments` and
formalizes:
* absolute convergence of the random-model Dirichlet series
  $\sum_{f\text{ monic}} d_z(f)\mathbb{E}[\mathbb{X}(f)]|f|^{-1}$ (`summable_norm_dirichletTerm`);
* the identity $\prod_P E_P(z) = \sum_{f\text{ monic}} d_z(f)\mathbb{E}[\mathbb{X}(f)]|f|^{-1}$
  (`tprod_EP_eq_tsum_dirichlet`) and hence
  $\mathbb{E}[L(1, \mathbb{X})^z] = \sum_{f\text{ monic}} d_z(f)\mathbb{E}[\mathbb{X}(f)]|f|^{-1}$
  (`integral_L1Model_cpow_eq_tsum_dirichlet`);
* Markov moment bounds for the tail distribution functions $\Phi_{\mathbb{X}}$ and
  $\Psi_{\mathbb{X}}$;
* concrete non-vacuity checks over $\mathbb{F}_5$.

## Main declarations

* `Papers.arxiv_1804_09847.summable_norm_dirichletTerm`: global absolute summability of the
  Dirichlet series.
* `Papers.arxiv_1804_09847.tprod_EP_eq_tsum_dirichlet`: Euler product equals Dirichlet series.
* `Papers.arxiv_1804_09847.integral_L1Model_cpow_eq_tsum_dirichlet`: complex moments equal
  Dirichlet series.
* `Papers.arxiv_1804_09847.PhiX_mul_rpow_le_integral_rpow`,
  `Papers.arxiv_1804_09847.PsiX_mul_rpow_le_integral_neg_rpow`: Markov moment bounds.
* `Papers.arxiv_1804_09847.witness_F5_randomModel`: concrete non-vacuity check over
  $\mathbb{F}_5$.

## Source correspondence

* Section 3.2: `summable_norm_dirichletTerm`, `tprod_EP_eq_tsum_dirichlet`,
  `integral_L1Model_cpow_eq_tsum_dirichlet`, `PhiX_mul_rpow_le_integral_rpow`,
  `PsiX_mul_rpow_le_integral_neg_rpow`.

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

section DirichletSeries

variable {Fq : Type*} [Field Fq]

private noncomputable def dirichletTerm (z : ℂ) (f : {f : Fq[X] // f.Monic}) : ℂ :=
  divPowPoly z f.1 * Complex.ofReal (∫ ω, randPolyVar f.1 ω ∂(randSpaceMeasure Fq)) *
    (polyNorm f.1 : ℂ)⁻¹

private lemma dirichletTerm_one (z : ℂ) :
    dirichletTerm (Fq := Fq) z ⟨1, monic_one⟩ = 1 := by
  simp [dirichletTerm, integral_const, probReal_univ]

private noncomputable def factoredMonics [DecidableEq Fq]
    (s : Finset (MonicIrred Fq)) : Set {f : Fq[X] // f.Monic} :=
  {f | ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors f.1).toFinset,
    ∃ hP : P.Monic ∧ Irreducible P, ⟨P, hP⟩ ∈ s}

private lemma factoredMonics_empty [DecidableEq Fq] :
    factoredMonics (Fq := Fq) ∅ = {⟨1, monic_one⟩} := by
  ext ⟨f, hf⟩
  simp only [factoredMonics, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq,
    Finset.notMem_empty, exists_false, imp_false]
  constructor
  · intro h
    have hnf : UniqueFactorizationMonoid.normalizedFactors f = 0 := by
      by_contra hne
      obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hne
      exact h P (Multiset.mem_toFinset.mpr hP)
    have hassoc : Associated (1 : Fq[X]) f := by
      have hp := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
      rw [hnf, Multiset.prod_zero] at hp
      exact hp
    exact (eq_of_monic_of_associated monic_one hf hassoc).symm
  · rintro rfl P hP
    simp at hP

private noncomputable def factoredMonicsEquiv [DecidableEq Fq]
    {P : MonicIrred Fq} {s : Finset (MonicIrred Fq)} (hPs : P ∉ s) :
    ℕ × factoredMonics (Fq := Fq) s ≃ factoredMonics (Fq := Fq) (insert P s) := by
  let toFun : ℕ × factoredMonics (Fq := Fq) s → factoredMonics (Fq := Fq) (insert P s) :=
    fun ⟨k, ⟨g, hg⟩⟩ =>
      ⟨⟨P.1 ^ k * g.1, (P.2.1.pow k).mul g.2⟩, fun Q hQ => by
        rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero g.2.ne_zero,
          Multiset.toFinset_add, Finset.mem_union] at hQ
        rcases hQ with hQk | hQg
        · cases k with
          | zero => simp at hQk
          | succ k =>
            have hnf : UniqueFactorizationMonoid.normalizedFactors (P.1 ^ (k + 1)) =
                (k + 1) • ({P.1} : Multiset Fq[X]) := by
              rw [UniqueFactorizationMonoid.normalizedFactors_pow,
                UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2,
                P.2.1.normalize_eq_self]
            rw [hnf, Multiset.toFinset_nsmul _ (k + 1) (Nat.succ_ne_zero k),
              Multiset.toFinset_singleton, Finset.mem_singleton] at hQk
            subst hQk
            exact ⟨P.2, Finset.mem_insert_self P s⟩
        · obtain ⟨hQ, hQs⟩ := hg Q hQg
          exact ⟨hQ, Finset.mem_insert_of_mem hQs⟩⟩
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · rintro ⟨k₁, ⟨g₁, hg₁⟩⟩ ⟨k₂, ⟨g₂, hg₂⟩⟩ heq
    have hmul : P.1 ^ k₁ * g₁.1 = P.1 ^ k₂ * g₂.1 := congrArg (fun x => x.1.1) heq
    have hP_not_mem : ∀ {g : {f : Fq[X] // f.Monic}}, g ∈ factoredMonics (Fq := Fq) s →
        P.1 ∉ UniqueFactorizationMonoid.normalizedFactors g.1 := fun {g} hg hPg => by
      obtain ⟨hP', hPs'⟩ := hg P.1 (Multiset.mem_toFinset.mpr hPg)
      have : (⟨P.1, hP'⟩ : MonicIrred Fq) = P := Subtype.ext rfl
      rw [this] at hPs'
      exact hPs hPs'
    have hcnt : ∀ k (g : {f : Fq[X] // f.Monic}), g ∈ factoredMonics (Fq := Fq) s →
        (UniqueFactorizationMonoid.normalizedFactors (P.1 ^ k * g.1)).count P.1 = k :=
      fun k g hg => by
        rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero g.2.ne_zero,
          Multiset.count_add, Multiset.count_eq_zero.mpr (hP_not_mem hg), add_zero,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2,
          P.2.1.normalize_eq_self, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
    have hk : k₁ = k₂ := by
      have hc := congrArg (fun p : Fq[X] =>
        (UniqueFactorizationMonoid.normalizedFactors p).count P.1) hmul
      rwa [hcnt k₁ g₁ hg₁, hcnt k₂ g₂ hg₂] at hc
    subst hk
    have hg_eq : g₁ = g₂ := Subtype.ext (mul_left_cancel₀ (P.2.1.pow k₁).ne_zero hmul)
    subst hg_eq
    rfl
  · rintro ⟨⟨f, hf⟩, hf_mem⟩
    let k := (UniqueFactorizationMonoid.normalizedFactors f).count P.1
    have hdvd : P.1 ^ k ∣ f := by
      have h1 : P.1 ^ k ∣ (UniqueFactorizationMonoid.normalizedFactors f).prod := by
        rw [← Multiset.prod_replicate]
        exact Multiset.prod_dvd_prod_of_le (Multiset.le_iff_count.mpr fun a => by
          rw [Multiset.count_replicate]
          split_ifs with h
          · subst h; exact le_rfl
          · exact Nat.zero_le _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero).dvd
    obtain ⟨g, hfg⟩ := hdvd
    have hg_mon : g.Monic := (P.2.1.pow k).of_mul_monic_left (hfg ▸ hf)
    have hg_mem : (⟨g, hg_mon⟩ : {f : Fq[X] // f.Monic}) ∈ factoredMonics (Fq := Fq) s := by
      intro Q hQ
      have hQf : Q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
        rw [hfg, UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero
          hg_mon.ne_zero, Multiset.toFinset_add, Finset.mem_union]
        exact Or.inr hQ
      obtain ⟨hQ', hQ_ins⟩ := hf_mem Q hQf
      rcases Finset.mem_insert.mp hQ_ins with hQP | hQs
      · have hQP1 : Q = P.1 := congrArg Subtype.val hQP
        subst hQP1
        have hc : (UniqueFactorizationMonoid.normalizedFactors f).count P.1 =
            k + (UniqueFactorizationMonoid.normalizedFactors g).count P.1 := by
          nth_rw 1 [hfg]
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero
            hg_mon.ne_zero, Multiset.count_add,
            UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2,
            P.2.1.normalize_eq_self, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
        have hzero : (UniqueFactorizationMonoid.normalizedFactors g).count P.1 = 0 := by omega
        exact absurd (Multiset.mem_toFinset.mp hQ) (Multiset.count_eq_zero.mp hzero)
      · exact ⟨hQ', hQs⟩
    refine ⟨⟨k, ⟨⟨g, hg_mon⟩, hg_mem⟩⟩, Subtype.ext (Subtype.ext hfg.symm)⟩

private lemma mem_factoredMonics_empty [DecidableEq Fq]
    {f : {f : Fq[X] // f.Monic}} (hf : f ∈ factoredMonics (Fq := Fq) ∅) :
    f = ⟨1, monic_one⟩ := by
  simpa [factoredMonics_empty] using hf

private noncomputable def factoredMonicsEmptyEquiv [DecidableEq Fq] :
    factoredMonics (Fq := Fq) ∅ ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨⟨1, monic_one⟩, by rw [factoredMonics_empty]; rfl⟩
  left_inv x := Subtype.ext (mem_factoredMonics_empty x.2).symm
  right_inv _ := rfl

private lemma dirichletTerm_prime_pow (z : ℂ) (P : MonicIrred Fq) (k : ℕ) :
    dirichletTerm (Fq := Fq) z ⟨P.1 ^ k, P.2.1.pow k⟩ = epTerm z P k := by
  dsimp only [dirichletTerm, epTerm_def]
  have hrp : (fun ω => randPolyVar (P.1 ^ k) ω) = fun ω => randPrimeVar P ω ^ k :=
    funext fun ω => by rw [randPolyVar_pow P.2.1 k, randPolyVar_monicIrred]
  have hnorm : (polyNorm (P.1 ^ k) : ℂ)⁻¹ = (polyNorm P.1 : ℂ)⁻¹ ^ k := by
    rw [polyNorm_pow, Nat.cast_pow, inv_pow]
  rw [hrp, hnorm]

variable [Finite Fq]

private lemma dirichletTerm_mul_of_disjoint [DecidableEq Fq] (z : ℂ)
    {f g : {f : Fq[X] // f.Monic}}
    (hdisj : Disjoint (UniqueFactorizationMonoid.normalizedFactors f.1).toFinset
      (UniqueFactorizationMonoid.normalizedFactors g.1).toFinset) :
    dirichletTerm (Fq := Fq) z ⟨f.1 * g.1, f.2.mul g.2⟩ =
      dirichletTerm (Fq := Fq) z f * dirichletTerm (Fq := Fq) z g := by
  classical
  have hd : divPowPoly z (f.1 * g.1) = divPowPoly z f.1 * divPowPoly z g.1 :=
    divPowPoly_mul_of_disjoint z f.2 g.2 hdisj
  have hnorm : (polyNorm (f.1 * g.1) : ℂ)⁻¹ =
      (polyNorm f.1 : ℂ)⁻¹ * (polyNorm g.1 : ℂ)⁻¹ := by
    rw [polyNorm_mul, Nat.cast_mul, mul_inv]
  have hexp : ∫ ω, randPolyVar (f.1 * g.1) ω ∂(randSpaceMeasure Fq) =
      (∫ ω, randPolyVar f.1 ω ∂(randSpaceMeasure Fq)) *
        ∫ ω, randPolyVar g.1 ω ∂(randSpaceMeasure Fq) := by
    rw [integral_randPolyVar (f.2.mul g.2), integral_randPolyVar f.2, integral_randPolyVar g.2]
    set Mf := UniqueFactorizationMonoid.normalizedFactors f.1
    set Mg := UniqueFactorizationMonoid.normalizedFactors g.1
    have hM : UniqueFactorizationMonoid.normalizedFactors (f.1 * g.1) = Mf + Mg :=
      UniqueFactorizationMonoid.normalizedFactors_mul f.2.ne_zero g.2.ne_zero
    have hsq : IsSquare (f.1 * g.1) ↔ IsSquare f.1 ∧ IsSquare g.1 := by
      rw [isSquare_iff_forall_even_count_normalizedFactors (f.2.mul g.2),
        isSquare_iff_forall_even_count_normalizedFactors f.2,
        isSquare_iff_forall_even_count_normalizedFactors g.2, hM, Multiset.toFinset_add]
      constructor
      · intro h
        refine ⟨fun P hP => ?_, fun P hP => ?_⟩
        · have hPn : P ∉ Mg := by
            rw [← Multiset.mem_toFinset]
            exact Finset.disjoint_left.mp hdisj hP
          simpa [Multiset.count_add, Multiset.count_eq_zero.mpr hPn] using
            h P (Finset.mem_union_left _ hP)
        · have hPn : P ∉ Mf := by
            rw [← Multiset.mem_toFinset]
            exact Finset.disjoint_right.mp hdisj hP
          simpa [Multiset.count_add, Multiset.count_eq_zero.mpr hPn] using
            h P (Finset.mem_union_right _ hP)
      · rintro ⟨hf_sq, hg_sq⟩ P hP
        rcases Finset.mem_union.mp hP with hP | hP
        · have hPn : P ∉ Mg := by
            rw [← Multiset.mem_toFinset]
            exact Finset.disjoint_left.mp hdisj hP
          simpa [Multiset.count_add, Multiset.count_eq_zero.mpr hPn] using hf_sq P hP
        · have hPn : P ∉ Mf := by
            rw [← Multiset.mem_toFinset]
            exact Finset.disjoint_right.mp hdisj hP
          simpa [Multiset.count_add, Multiset.count_eq_zero.mpr hPn] using hg_sq P hP
    by_cases hfg : IsSquare (f.1 * g.1)
    · obtain ⟨hf_sq, hg_sq⟩ := hsq.mp hfg
      rw [ite_eq_left hfg, ite_eq_left hf_sq, ite_eq_left hg_sq, hM,
        Multiset.toFinset_add, Finset.prod_union hdisj]
    · rw [ite_eq_right hfg]
      by_cases hf_sq : IsSquare f.1
      · have hg_nsq : ¬ IsSquare g.1 := fun hg_sq => hfg (hsq.mpr ⟨hf_sq, hg_sq⟩)
        rw [ite_eq_right hg_nsq, mul_zero]
      · rw [ite_eq_right hf_sq, zero_mul]
  dsimp only [dirichletTerm]
  rw [hd, hnorm, hexp, Complex.ofReal_mul]
  ring

private lemma summable_and_hasSum_factoredMonics [DecidableEq Fq]
    (z : ℂ) (s : Finset (MonicIrred Fq)) :
    Summable (fun f : factoredMonics (Fq := Fq) s => ‖dirichletTerm z f.1‖) ∧
      HasSum (fun f : factoredMonics (Fq := Fq) s => dirichletTerm z f.1)
        (∏ P ∈ s, EP Fq z P) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let e := factoredMonicsEmptyEquiv (Fq := Fq)
    have hsum0 :
        Summable (fun x : factoredMonics (Fq := Fq) ∅ => ‖dirichletTerm (Fq := Fq) z x.1‖) := by
      have hfun0 :
          (fun x : factoredMonics (Fq := Fq) ∅ => ‖dirichletTerm (Fq := Fq) z x.1‖) =
            (fun _ : PUnit => (1 : ℝ)) ∘ e :=
        funext fun x => by
          dsimp only [Function.comp_apply]
          rw [mem_factoredMonics_empty x.2, dirichletTerm_one, norm_one]
      rw [hfun0, e.summable_iff]
      exact (hasSum_fintype (fun _ : PUnit => (1 : ℝ))).summable
    refine ⟨hsum0, ?_⟩
    have h1 : HasSum (fun _ : PUnit => (1 : ℂ)) 1 := by
      have h0 := hasSum_fintype (fun _ : PUnit => (1 : ℂ))
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
      exact h0
    have h2 : HasSum ((fun _ : PUnit => (1 : ℂ)) ∘ e) 1 := e.hasSum_iff.mpr h1
    have hfun : (fun x : factoredMonics (Fq := Fq) ∅ => dirichletTerm (Fq := Fq) z x.1) =
        (fun _ : PUnit => (1 : ℂ)) ∘ e :=
      funext fun x => by
        dsimp only [Function.comp_apply]
        rw [mem_factoredMonics_empty x.2, dirichletTerm_one]
    rw [hfun]
    exact h2
  | @insert P s hPs ih =>
    let e := factoredMonicsEquiv (Fq := Fq) hPs
    have hdisj : ∀ (k : ℕ) (g : factoredMonics (Fq := Fq) s),
        Disjoint (UniqueFactorizationMonoid.normalizedFactors (P.1 ^ k)).toFinset
          (UniqueFactorizationMonoid.normalizedFactors g.1.1).toFinset := fun k g => by
      cases k with
      | zero => simp
      | succ k =>
        have hnf : UniqueFactorizationMonoid.normalizedFactors (P.1 ^ (k + 1)) =
            (k + 1) • ({P.1} : Multiset Fq[X]) := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2,
            P.2.1.normalize_eq_self]
        rw [hnf, Multiset.toFinset_nsmul _ (k + 1) (Nat.succ_ne_zero k),
          Multiset.toFinset_singleton, Finset.disjoint_singleton_left]
        intro hPg
        obtain ⟨hP', hPs'⟩ := g.2 P.1 hPg
        have : (⟨P.1, hP'⟩ : MonicIrred Fq) = P := Subtype.ext rfl
        rw [this] at hPs'
        exact hPs hPs'
    have hmul : ∀ p : ℕ × factoredMonics (Fq := Fq) s,
        dirichletTerm (Fq := Fq) z (e p).1 =
          epTerm z P p.1 * dirichletTerm (Fq := Fq) z p.2.1 := fun ⟨k, g⟩ => by
      have h1 : (e (k, g)).1 = ⟨P.1 ^ k * g.1.1, (P.2.1.pow k).mul g.1.2⟩ := rfl
      rw [h1, dirichletTerm_mul_of_disjoint z (f := ⟨P.1 ^ k, P.2.1.pow k⟩) (g := g.1)
        (hdisj k g), dirichletTerm_prime_pow]
    have hnorm_sumP : Summable (fun k : ℕ => ‖epTerm z P k‖) := summable_norm_epTerm z P
    have hsum_prod := Summable.mul_of_nonneg hnorm_sumP ih.1
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    constructor
    · rw [← e.summable_iff]
      refine hsum_prod.congr fun ⟨k, g⟩ => ?_
      dsimp only [Function.comp_apply]
      rw [hmul, norm_mul]
    · rw [Finset.prod_insert hPs, ← e.hasSum_iff]
      have hEP : HasSum (epTerm z P) (EP Fq z P) := EP_hasSum z P
      have hprod_has : HasSum (fun p : ℕ × factoredMonics (Fq := Fq) s =>
          epTerm z P p.1 * dirichletTerm (Fq := Fq) z p.2.1)
          (EP Fq z P * ∏ Q ∈ s, EP Fq z Q) :=
        hEP.mul ih.2 (summable_mul_of_summable_norm hnorm_sumP ih.1)
      have hfun : (fun p : ℕ × factoredMonics (Fq := Fq) s => dirichletTerm z (e p).1) =
          fun p => epTerm z P p.1 * dirichletTerm (Fq := Fq) z p.2.1 := funext hmul
      dsimp only [Function.comp_def]
      rw [hfun]
      exact hprod_has

/-- Global absolute summability of the Dirichlet series
`∑ f : {f : Fq[X] // f.Monic}, divPowPoly z f * E[\mathbb{X}(f)] * |f|⁻¹`. -/
theorem summable_norm_dirichletTerm (z : ℂ) :
    Summable (fun f : {f : Fq[X] // f.Monic} =>
      ‖divPowPoly z f.1 * Complex.ofReal (∫ ω, randPolyVar f.1 ω ∂(randSpaceMeasure Fq)) *
        (polyNorm f.1 : ℂ)⁻¹‖) := by
  classical
  let C : ℝ := (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2)
  let B : ℝ := Real.exp (9 * C * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2)
  refine summable_of_sum_le (c := B) (fun _ => norm_nonneg _) fun t => ?_
  let M : ℕ := t.sup (fun f => f.1.natDegree)
  let s : Finset (MonicIrred Fq) := monicIrredUpTo Fq M
  have ht_sub : ∀ f ∈ t, f ∈ factoredMonics (Fq := Fq) s := fun ⟨f, hf⟩ hft P hP => by
    have hP_ir := mem_normalizedFactors_monic_irred (Multiset.mem_toFinset.mp hP)
    have hPdvd : P ∣ f :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
    have hdeg : P.natDegree ≤ M :=
      (Polynomial.natDegree_le_of_dvd hPdvd hf.ne_zero).trans
        (Finset.le_sup (f := fun g : {g : Fq[X] // g.Monic} => g.1.natDegree) hft)
    exact ⟨hP_ir, (mem_monicIrredUpTo M).mpr hdeg⟩
  have hsum_s : Summable (fun f : factoredMonics (Fq := Fq) s => ‖dirichletTerm z f.1‖) :=
    (summable_and_hasSum_factoredMonics z s).1
  have hprod_le : ∀ (u : Finset (MonicIrred Fq)),
      ∑' f : factoredMonics (Fq := Fq) u, ‖dirichletTerm z f.1‖ ≤
        ∏ P ∈ u, ∑' k : ℕ, ‖epTerm z P k‖ := fun u => by
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      let e0 := factoredMonicsEmptyEquiv (Fq := Fq)
      have hts : (∑' f : factoredMonics (Fq := Fq) ∅, ‖dirichletTerm z f.1‖) =
          ∑' _ : PUnit, (1 : ℝ) := by
        rw [← e0.symm.tsum_eq]
        refine tsum_congr fun _ => ?_
        dsimp only [e0, factoredMonicsEmptyEquiv]
        simp [dirichletTerm_one]
      rw [hts]
      simp
    | @insert P u hPu ih =>
      let e := factoredMonicsEquiv (Fq := Fq) hPu
      have hdisj : ∀ (k : ℕ) (g : factoredMonics (Fq := Fq) u),
          Disjoint (UniqueFactorizationMonoid.normalizedFactors (P.1 ^ k)).toFinset
            (UniqueFactorizationMonoid.normalizedFactors g.1.1).toFinset := fun k g => by
        cases k with
        | zero => simp
        | succ k =>
          have hnf : UniqueFactorizationMonoid.normalizedFactors (P.1 ^ (k + 1)) =
              (k + 1) • ({P.1} : Multiset Fq[X]) := by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2,
              P.2.1.normalize_eq_self]
          rw [hnf, Multiset.toFinset_nsmul _ (k + 1) (Nat.succ_ne_zero k),
            Multiset.toFinset_singleton, Finset.disjoint_singleton_left]
          intro hPg
          obtain ⟨hP', hPu'⟩ := g.2 P.1 hPg
          have : (⟨P.1, hP'⟩ : MonicIrred Fq) = P := Subtype.ext rfl
          rw [this] at hPu'
          exact hPu hPu'
      have hmul : ∀ p : ℕ × factoredMonics (Fq := Fq) u,
          ‖dirichletTerm (Fq := Fq) z (e p).1‖ =
            ‖epTerm z P p.1‖ * ‖dirichletTerm (Fq := Fq) z p.2.1‖ := fun ⟨k, g⟩ => by
        have h1 : (e (k, g)).1 = ⟨P.1 ^ k * g.1.1, (P.2.1.pow k).mul g.1.2⟩ := rfl
        rw [h1, dirichletTerm_mul_of_disjoint z (f := ⟨P.1 ^ k, P.2.1.pow k⟩) (g := g.1)
          (hdisj k g), dirichletTerm_prime_pow, norm_mul]
      have hsumP : Summable (fun k : ℕ => ‖epTerm z P k‖) := summable_norm_epTerm (Fq := Fq) z P
      have hsumu := (summable_and_hasSum_factoredMonics (Fq := Fq) z u).1
      have htsum_e : ∑' g : factoredMonics (Fq := Fq) (insert P u), ‖dirichletTerm z g.1‖ =
          ∑' p : ℕ × factoredMonics (Fq := Fq) u,
            ‖epTerm z P p.1‖ * ‖dirichletTerm (Fq := Fq) z p.2.1‖ := by
        rw [← e.tsum_eq]
        exact tsum_congr fun p => hmul p
      have hmul_sum : Summable (fun p : ℕ × factoredMonics (Fq := Fq) u =>
            ‖epTerm z P p.1‖ * ‖dirichletTerm (Fq := Fq) z p.2.1‖) :=
        Summable.mul_of_nonneg hsumP hsumu (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have htsum_prod : ∑' p : ℕ × factoredMonics (Fq := Fq) u,
            ‖epTerm z P p.1‖ * ‖dirichletTerm (Fq := Fq) z p.2.1‖ =
          (∑' k : ℕ, ‖epTerm z P k‖) * ∑' g : factoredMonics (Fq := Fq) u, ‖dirichletTerm z g.1‖ :=
        (hsumP.hasSum.mul hsumu.hasSum hmul_sum).tsum_eq
      rw [Finset.prod_insert hPu, htsum_e, htsum_prod]
      exact mul_le_mul_of_nonneg_left ih (tsum_nonneg fun _ => norm_nonneg _)
  have hEP_norm : ∀ P : MonicIrred Fq,
      ∑' k : ℕ, ‖epTerm z P k‖ ≤ Real.exp (9 * C * (polyNorm P.1 : ℝ)⁻¹ ^ 2) := fun P => by
    have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
    have hinv_le : (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 2 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hP2
    have hr_lt : (3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹ < 1 := by linarith
    have hsumP : Summable (fun k : ℕ => ‖epTerm z P k‖) := summable_norm_epTerm (Fq := Fq) z P
    have ht0 : ‖epTerm z P 0‖ = 1 := by simp [epTerm_def]
    have ht1 : ‖epTerm z P 1‖ = 0 := by simp [epTerm_def, integral_randPrimeVar]
    have hsplit : ∑' k : ℕ, ‖epTerm z P k‖ =
        ‖epTerm z P 0‖ + ‖epTerm z P 1‖ + ∑' k : ℕ, ‖epTerm z P (k + 2)‖ := by
      have h2 := hsumP.sum_add_tsum_nat_add 2
      simpa [Finset.sum_range_succ, epTerm_def] using h2.symm
    rw [hsplit, ht0, ht1, add_zero]
    have hgeom : HasSum (fun k : ℕ =>
        C * ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
          ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ k)
        (C * ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
          (1 - (3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hr_lt).mul_left _
    have hle : ∀ k : ℕ, ‖epTerm z P (k + 2)‖ ≤
        C * ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
          ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ k := fun k => by
      refine (norm_epTerm_le z P (k + 2)).trans_eq ?_
      rw [pow_add, mul_assoc]; ring
    have hsum2 : Summable (fun k : ℕ => ‖epTerm z P (k + 2)‖) :=
      hsumP.comp_injective fun _ _ h => by omega
    have htail : ∑' k : ℕ, ‖epTerm z P (k + 2)‖ ≤ 9 * C * (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
      calc ∑' k : ℕ, ‖epTerm z P (k + 2)‖
          ≤ C * ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
              (1 - (3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹)⁻¹ :=
            (hsum2.tsum_le_tsum hle hgeom.summable).trans_eq hgeom.tsum_eq
        _ ≤ C * ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 * 4 := by
            gcongr
            rw [inv_le_comm₀ (by linarith) (by norm_num)]
            linarith
        _ = 9 * C * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by ring
    calc 1 + ∑' k : ℕ, ‖epTerm z P (k + 2)‖
        ≤ 1 + 9 * C * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by linarith
      _ ≤ Real.exp (9 * C * (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
          linarith [Real.add_one_le_exp (9 * C * (polyNorm P.1 : ℝ)⁻¹ ^ 2)]
  let emb : {f : {f : Fq[X] // f.Monic} // f ∈ t} ↪ factoredMonics (Fq := Fq) s :=
    ⟨fun f => ⟨f.1, ht_sub f.1 f.2⟩, fun ⟨a, _⟩ ⟨b, _⟩ h => by cases h; rfl⟩
  let t' : Finset (factoredMonics (Fq := Fq) s) := t.attach.map emb
  have hsum_map : ∑ f ∈ t', ‖dirichletTerm z f.1‖ = ∑ f ∈ t.attach, ‖dirichletTerm z f.1‖ :=
    Finset.sum_map t.attach emb (fun f => ‖dirichletTerm z f.1‖)
  calc ∑ f ∈ t, ‖dirichletTerm z f‖
      = ∑ f ∈ t.attach, ‖dirichletTerm z f.1‖ :=
        (Finset.sum_attach t (fun f => ‖dirichletTerm z f‖)).symm
    _ = ∑ f ∈ t', ‖dirichletTerm z f.1‖ := hsum_map.symm
    _ ≤ ∑' f : factoredMonics (Fq := Fq) s, ‖dirichletTerm z f.1‖ :=
        hsum_s.sum_le_tsum t' fun _ _ => norm_nonneg _
    _ ≤ ∏ P ∈ s, ∑' k : ℕ, ‖epTerm z P k‖ := hprod_le s
    _ ≤ ∏ P ∈ s, Real.exp (9 * C * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
        Finset.prod_le_prod₀ (fun P _ => tsum_nonneg fun _ => norm_nonneg _) fun P _ => hEP_norm P
    _ = Real.exp (∑ P ∈ s, 9 * C * (polyNorm P.1 : ℝ)⁻¹ ^ 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (9 * C * ∑ P ∈ s, (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by rw [Finset.mul_sum]
    _ ≤ B := by
        dsimp only [B]
        gcongr
        exact (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).sum_le_tsum s
          fun _ _ => by positivity

/-- **Euler product equals Dirichlet series**: for every `z : ℂ`,
`∏' P : MonicIrred Fq, EP Fq z P = ∑' f : {f : Fq[X] // f.Monic}, dirichletTerm z f`. -/
theorem tprod_EP_eq_tsum_dirichlet (z : ℂ) :
    ∏' P : MonicIrred Fq, EP Fq z P =
      ∑' f : {f : Fq[X] // f.Monic},
        divPowPoly z f.1 * Complex.ofReal (∫ ω, randPolyVar f.1 ω ∂(randSpaceMeasure Fq)) *
          (polyNorm f.1 : ℂ)⁻¹ := by
  classical
  have hsum_norm : Summable (fun f : {f : Fq[X] // f.Monic} => ‖dirichletTerm z f‖) :=
    summable_norm_dirichletTerm z
  have hsum : Summable (dirichletTerm (Fq := Fq) z) := hsum_norm.of_norm
  have ht1 : Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, EP Fq z P) atTop
      (𝓝 (∏' P : MonicIrred Fq, EP Fq z P)) := tendsto_prod_monicIrredUpTo_EP z
  have hprod_eq : ∀ M, ∏ P ∈ monicIrredUpTo Fq M, EP Fq z P =
      ∑' f : factoredMonics (Fq := Fq) (monicIrredUpTo Fq M), dirichletTerm z f.1 := fun M =>
    (summable_and_hasSum_factoredMonics z (monicIrredUpTo Fq M)).2.tsum_eq.symm
  have ht2 : Tendsto (fun M =>
      ∑' f : factoredMonics (Fq := Fq) (monicIrredUpTo Fq M), dirichletTerm z f.1) atTop
      (𝓝 (∑' f : {f : Fq[X] // f.Monic}, dirichletTerm z f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.mp hsum_norm (ε / 2) (by linarith)
    let M₀ : ℕ := u.sup (fun f => f.1.natDegree)
    refine ⟨M₀, fun M hM => ?_⟩
    let S := factoredMonics (Fq := Fq) (monicIrredUpTo Fq M)
    have hu_sub : ∀ f ∈ u, f ∈ S := fun ⟨f, hf⟩ hfu P hP => by
      have hP_ir := mem_normalizedFactors_monic_irred (Multiset.mem_toFinset.mp hP)
      have hPdvd : P ∣ f :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
      have hdeg : P.natDegree ≤ M :=
        (Polynomial.natDegree_le_of_dvd hPdvd hf.ne_zero).trans
          ((Finset.le_sup (f := fun g : {g : Fq[X] // g.Monic} => g.1.natDegree) hfu).trans hM)
      exact ⟨hP_ir, (mem_monicIrredUpTo M).mpr hdeg⟩
    have hsplit : (∑' f : {f : Fq[X] // f.Monic}, dirichletTerm (Fq := Fq) z f) =
        (∑' f : S, dirichletTerm (Fq := Fq) z f.1) +
          ∑' f : (Sᶜ : Set {f : Fq[X] // f.Monic}), dirichletTerm (Fq := Fq) z f.1 :=
      (hsum.tsum_subtype_add_tsum_subtype_compl S).symm
    have hdiff : (∑' f : S, dirichletTerm (Fq := Fq) z f.1) -
          (∑' f : {f : Fq[X] // f.Monic}, dirichletTerm (Fq := Fq) z f) =
        -(∑' f : (Sᶜ : Set {f : Fq[X] // f.Monic}), dirichletTerm (Fq := Fq) z f.1) := by
      rw [hsplit]; ring
    rw [dist_eq_norm, hdiff, norm_neg]
    have hnorm_sc : ‖∑' f : (Sᶜ : Set {f : Fq[X] // f.Monic}), dirichletTerm (Fq := Fq) z f.1‖ ≤
        ∑' f : (Sᶜ : Set {f : Fq[X] // f.Monic}), ‖dirichletTerm (Fq := Fq) z f.1‖ :=
      norm_tsum_le_tsum_norm (hsum_norm.subtype _)
    have hle_ε :
        ∑' f : (Sᶜ : Set {f : Fq[X] // f.Monic}), ‖dirichletTerm (Fq := Fq) z f.1‖ ≤ ε / 2 := by
      refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun t => ?_
      let t' : Finset {f : Fq[X] // f.Monic} := t.map ⟨Subtype.val, Subtype.val_injective⟩
      have hdisj : Disjoint t' u := by
        rw [Finset.disjoint_left]
        intro f hft hfu
        rcases Finset.mem_map.mp hft with ⟨⟨f', hf'⟩, _, rfl⟩
        exact hf' (hu_sub f' hfu)
      have hsum_t' : ∑ f ∈ t, ‖dirichletTerm (Fq := Fq) z f.1‖ =
          ∑ f ∈ t', ‖dirichletTerm (Fq := Fq) z f‖ := by
        rw [Finset.sum_map]; rfl
      rw [hsum_t']
      have hvan := hu t' hdisj
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hvan
      exact hvan.le
    exact (hnorm_sc.trans hle_ε).trans_lt (by linarith)
  have ht1' := ht1.congr hprod_eq
  exact tendsto_nhds_unique ht1' ht2

/-- **Complex moment Dirichlet series identity**: for every `z : ℂ`,
`E[L(1, \mathbb{X})^z] = ∑' f : {f : Fq[X] // f.Monic}, divPowPoly z f * E[\mathbb{X}(f)] * |f|⁻¹`.
-/
theorem integral_L1Model_cpow_eq_tsum_dirichlet (z : ℂ) :
    ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq) =
      ∑' f : {f : Fq[X] // f.Monic},
        divPowPoly z f.1 * Complex.ofReal (∫ ω, randPolyVar f.1 ω ∂(randSpaceMeasure Fq)) *
          (polyNorm f.1 : ℂ)⁻¹ :=
  (integral_L1Model_cpow_eq_tprod z).trans (tprod_EP_eq_tsum_dirichlet z)

end DirichletSeries

section TailMarkovBounds

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Markov upper bound for `PhiX`: for `τ > 0` and `r ≥ 0`,
`(exp γ * τ) ^ r * PhiX Fq τ ≤ ∫ ω, L1Model ω ^ r ∂(randSpaceMeasure Fq)`. -/
theorem PhiX_mul_rpow_le_integral_rpow {τ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) :
    (Real.exp Real.eulerMascheroniConstant * τ) ^ r * PhiX Fq τ ≤
      ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) := by
  let S : Set (RandOmega Fq) :=
    {ω | Real.exp Real.eulerMascheroniConstant * τ < L1Model ω}
  have hS_meas : MeasurableSet S := measurableSet_PhiX τ
  have hpos : 0 < Real.exp Real.eulerMascheroniConstant * τ :=
    mul_pos (Real.exp_pos _) hτ
  have hint := integrable_L1Model_rpow (Fq := Fq) r
  have hset : (Real.exp Real.eulerMascheroniConstant * τ) ^ r * PhiX Fq τ ≤
      ∫ ω in S, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) := by
    have hconst : ∫ _ in S, (Real.exp Real.eulerMascheroniConstant * τ) ^ r
        ∂(randSpaceMeasure Fq) =
        (Real.exp Real.eulerMascheroniConstant * τ) ^ r * PhiX Fq τ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, PhiX_def]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hint.integrableOn hS_meas fun ω hω => ?_
    exact Real.rpow_le_rpow hpos.le (le_of_lt hω) hr
  have hle_univ : ∫ ω in S, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) ≤
      ∫ ω, L1Model (Fq := Fq) ω ^ r ∂(randSpaceMeasure Fq) :=
    setIntegral_le_integral hint (ae_of_all _ fun ω => Real.rpow_nonneg (L1Model_pos ω).le r)
  exact hset.trans hle_univ

/-- Markov upper bound for `PsiX`: for `τ > 0` and `r ≥ 0`,
`(exp γ * τ / ζ_q(2)) ^ r * PsiX Fq τ ≤ ∫ ω, L1Model ω ^ (-r) ∂(randSpaceMeasure Fq)`. -/
theorem PsiX_mul_rpow_le_integral_neg_rpow {τ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) :
    ((Real.exp Real.eulerMascheroniConstant * τ) / zetaPolyAtTwo Fq) ^ r * PsiX Fq τ ≤
      ∫ ω, L1Model (Fq := Fq) ω ^ (-r) ∂(randSpaceMeasure Fq) := by
  let S : Set (RandOmega Fq) :=
    {ω | L1Model ω < zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)}
  have hS_meas : MeasurableSet S := measurableSet_PsiX τ
  have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
  have hq : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (by omega : 2 ≤ Nat.card Fq)
  have hq_inv : (Nat.card Fq : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hz_pos : 0 < zetaPolyAtTwo Fq := by
    rw [zetaPolyAtTwo_def]
    exact inv_pos.mpr (sub_pos.mpr hq_inv)
  have hden : 0 < Real.exp Real.eulerMascheroniConstant * τ :=
    mul_pos (Real.exp_pos _) hτ
  have hint := integrable_L1Model_rpow (Fq := Fq) (-r)
  have hset : ((Real.exp Real.eulerMascheroniConstant * τ) / zetaPolyAtTwo Fq) ^ r * PsiX Fq τ ≤
      ∫ ω in S, L1Model (Fq := Fq) ω ^ (-r) ∂(randSpaceMeasure Fq) := by
    have hconst : ∫ _ in S, ((Real.exp Real.eulerMascheroniConstant * τ) / zetaPolyAtTwo Fq) ^ r
        ∂(randSpaceMeasure Fq) =
        ((Real.exp Real.eulerMascheroniConstant * τ) / zetaPolyAtTwo Fq) ^ r * PsiX Fq τ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, PsiX_def]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hint.integrableOn hS_meas fun ω hω => ?_
    have hinv_le : (Real.exp Real.eulerMascheroniConstant * τ) / zetaPolyAtTwo Fq ≤
        (L1Model ω)⁻¹ := by
      rw [← inv_div]
      exact inv_anti₀ (L1Model_pos ω) hω.le
    rw [Real.rpow_neg (L1Model_pos ω).le, ← Real.inv_rpow (L1Model_pos ω).le]
    exact Real.rpow_le_rpow (div_pos hden hz_pos).le hinv_le hr
  have hle_univ : ∫ ω in S, L1Model (Fq := Fq) ω ^ (-r) ∂(randSpaceMeasure Fq) ≤
      ∫ ω, L1Model (Fq := Fq) ω ^ (-r) ∂(randSpaceMeasure Fq) :=
    setIntegral_le_integral hint (ae_of_all _ fun ω => Real.rpow_nonneg (L1Model_pos ω).le (-r))
  exact hset.trans hle_univ

end TailMarkovBounds

/-! ### 5. Non-Vacuity Witnesses over `F_5` -/

section ConcreteWitnessF5

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def primeXF5 : MonicIrred (ZMod 5) :=
  ⟨Polynomial.X, Polynomial.monic_X, Polynomial.irreducible_X⟩

private lemma polyNorm_primeXF5 : polyNorm (primeXF5.1) = 5 := by
  rw [polyNorm_of_ne_zero primeXF5.2.1.ne_zero]
  simp [primeXF5]

/-- Non-vacuity check on `F_5`: for `P = X ∈ (ZMod 5)[X]`, `divPowPoly z X = z`,
`E[\mathbb{X}(X)] = 0`, `E[\mathbb{X}(X^2)] = 5 / 6`, `PhiX (ZMod 5) 1 ∈ [0, 1]`, and the
complex moment Euler product identity holds unconditionally on `ZMod 5`. -/
theorem witness_F5_randomModel (z : ℂ) :
    divPowPoly z (Polynomial.X : (ZMod 5)[X]) = z ∧
      ∫ ω, randPolyVar (Polynomial.X : (ZMod 5)[X]) ω ∂(randSpaceMeasure (ZMod 5)) = 0 ∧
      ∫ ω, randPolyVar ((Polynomial.X : (ZMod 5)[X]) ^ 2) ω ∂(randSpaceMeasure (ZMod 5)) =
        (5 : ℝ) / 6 ∧
      (0 ≤ PhiX (ZMod 5) 1 ∧ PhiX (ZMod 5) 1 ≤ 1) ∧
      ∫ ω, (L1Model (Fq := ZMod 5) ω : ℂ) ^ z ∂(randSpaceMeasure (ZMod 5)) =
        ∏' P : MonicIrred (ZMod 5), EP (ZMod 5) z P := by
  have hX : (Polynomial.X : (ZMod 5)[X]) = primeXF5.1 := rfl
  refine ⟨divPowPoly_monicIrred z primeXF5, ?_, ?_, ⟨PhiX_nonneg 1, PhiX_le_one 1⟩,
    integral_L1Model_cpow_eq_tprod z⟩
  · simpa [hX, randPolyVar_monicIrred] using integral_randPrimeVar primeXF5
  · rw [hX, integral_randPolyVar_sq primeXF5.2.1]
    have hnf : UniqueFactorizationMonoid.normalizedFactors primeXF5.1 = {primeXF5.1} := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible primeXF5.2.2,
        primeXF5.2.1.normalize_eq_self]
    rw [hnf, Multiset.toFinset_singleton, Finset.prod_singleton, polyNorm_primeXF5]
    norm_num

end ConcreteWitnessF5

end Papers.arxiv_1804_09847
