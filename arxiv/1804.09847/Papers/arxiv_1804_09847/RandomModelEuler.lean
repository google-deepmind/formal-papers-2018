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
public import PaperLib.Probability.Independence.InfiniteConvolution.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Random Euler Product and Distribution Functions

This module establishes the almost-sure convergence of the random Euler product
$L(1, \mathbb{X}) = \prod_P (1 - \mathbb{X}(P)/|P|)^{-1}$ via degree-shell decomposition and
Kolmogorov's one-series theorem, identifies the law of $\log L(1, \mathbb{X})$ as an infinite
convolution of degree-shell laws, and defines the upper and lower tail distribution functions
$\Phi_{\mathbb{X}}(\tau)$ and $\Psi_{\mathbb{X}}(\tau)$.

## Main declarations

* `Papers.arxiv_1804_09847.logShellVar`, `Papers.arxiv_1804_09847.logL1ModelPartial`,
  `Papers.arxiv_1804_09847.L1ModelPartial`: degree-shell sums and partial Euler products.
* `Papers.arxiv_1804_09847.ae_exists_tendsto_logL1ModelPartial`,
  `Papers.arxiv_1804_09847.logL1Model`, `Papers.arxiv_1804_09847.L1Model`,
  `Papers.arxiv_1804_09847.ae_tendsto_L1ModelPartial`: almost-sure convergence of the random
  Euler product.
* `Papers.arxiv_1804_09847.hasInfiniteConv_logShellVar`,
  `Papers.arxiv_1804_09847.infiniteConvExists_logShellVar`: infinite-convolution representation.
* `Papers.arxiv_1804_09847.PhiX`, `Papers.arxiv_1804_09847.PsiX`: upper and lower tail
  distribution functions.

## Source correspondence

* Section 1 (`Eq. (1.9)`): `L1Model`, `PhiX`, `PsiX`.

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 3. Random Euler Product, Almost-Sure Convergence, and Distribution Functions -/

section RandomEulerProduct

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Degree-`d` shell sum `∑_{deg P = d} -log(1 - \mathbb{X}(P)/|P|)` for the random Euler
product. -/
@[expose] noncomputable def logShellVar (d : ℕ) (ω : RandOmega Fq) : ℝ :=
  ∑ P ∈ monicIrredOfNatDegree Fq d,
    -Real.log (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ))

/-- Definitional unfolding of `logShellVar`. -/
theorem logShellVar_def (d : ℕ) (ω : RandOmega Fq) :
    logShellVar d ω =
      ∑ P ∈ monicIrredOfNatDegree Fq d,
        -Real.log (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ)) := rfl

/-- At degree `0`, `logShellVar 0 ω = 0`. -/
@[simp, grind =]
theorem logShellVar_zero (ω : RandOmega Fq) : logShellVar (Fq := Fq) 0 ω = 0 := by
  simp [logShellVar_def]

/-- Partial sum `∑_{deg P ≤ M} -log(1 - \mathbb{X}(P)/|P|)` of the random Euler product. -/
@[expose] noncomputable def logL1ModelPartial (M : ℕ) (ω : RandOmega Fq) : ℝ :=
  ∑ P ∈ monicIrredUpTo Fq M, -Real.log (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ))

/-- Definitional unfolding of `logL1ModelPartial`. -/
theorem logL1ModelPartial_def (M : ℕ) (ω : RandOmega Fq) :
    logL1ModelPartial M ω =
      ∑ P ∈ monicIrredUpTo Fq M, -Real.log (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ)) := rfl

/-- Partial Euler product `∏_{deg P ≤ M} (1 - \mathbb{X}(P)/|P|)⁻¹`. -/
@[expose] noncomputable def L1ModelPartial (M : ℕ) (ω : RandOmega Fq) : ℝ :=
  ∏ P ∈ monicIrredUpTo Fq M, (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ))⁻¹

/-- Definitional unfolding of `L1ModelPartial`. -/
theorem L1ModelPartial_def (M : ℕ) (ω : RandOmega Fq) :
    L1ModelPartial M ω =
      ∏ P ∈ monicIrredUpTo Fq M, (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ))⁻¹ := rfl

/-- Decomposition of `logL1ModelPartial M` as the sum of degree shells `0, ..., M`. -/
theorem logL1ModelPartial_eq_sum_range (M : ℕ) (ω : RandOmega Fq) :
    logL1ModelPartial M ω = ∑ d ∈ Finset.range (M + 1), logShellVar d ω := by
  classical
  have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (monicIrredOfNatDegree Fq) :=
    pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _)
  have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [logL1ModelPartial_def, monicIrredUpTo_def, Finset.sum_biUnion hdisj, hrange,
    Finset.sum_insert (by simp), logShellVar_zero, zero_add]
  rfl

/-- `logShellVar d` is measurable. -/
theorem measurable_logShellVar (d : ℕ) : Measurable (logShellVar (Fq := Fq) d) := by
  change Measurable (fun ω => logShellVar d ω)
  simp_rw [logShellVar_def]
  exact Finset.measurable_sum _ fun P _ =>
    (Real.measurable_log.comp (measurable_const.sub ((measurable_randPrimeVar P).div_const _))).neg

/-- `logL1ModelPartial M` is measurable. -/
theorem measurable_logL1ModelPartial (M : ℕ) :
    Measurable (logL1ModelPartial (Fq := Fq) M) := by
  change Measurable (fun ω => logL1ModelPartial M ω)
  simp_rw [logL1ModelPartial_def]
  exact Finset.measurable_sum _ fun P _ =>
    (Real.measurable_log.comp (measurable_const.sub ((measurable_randPrimeVar P).div_const _))).neg

/-- `L1ModelPartial M` is measurable. -/
theorem measurable_L1ModelPartial (M : ℕ) : Measurable (L1ModelPartial (Fq := Fq) M) := by
  change Measurable (fun ω => L1ModelPartial M ω)
  simp_rw [L1ModelPartial_def]
  exact Finset.measurable_prod _ fun P _ =>
    (measurable_const.sub ((measurable_randPrimeVar P).div_const _)).inv

private lemma measurable_blockSigma_logShellVar (d : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (randPrimeVar (Fq := Fq))
      (monicIrredOfNatDegree Fq d : Set (MonicIrred Fq))]
      (logShellVar (Fq := Fq) d) := by
  let m : MeasurableSpace (RandOmega Fq) :=
    TauCeti.Probability.blockSigma (randPrimeVar (Fq := Fq))
      (monicIrredOfNatDegree Fq d : Set (MonicIrred Fq))
  change Measurable[m] (fun ω => logShellVar d ω)
  simp_rw [logShellVar_def]
  refine Finset.measurable_sum _ fun P hP => ?_
  have hmP : Measurable[m] (randPrimeVar (Fq := Fq) P) :=
    TauCeti.Probability.measurable_blockSigma_of_mem hP
  exact (Real.measurable_log.comp (measurable_const.sub (hmP.div_const _))).neg

/-- The degree-shell sums `logShellVar d` are mutually independent across `d : ℕ`. -/
theorem iIndepFun_logShellVar :
    iIndepFun (fun d : ℕ => logShellVar (Fq := Fq) d) (randSpaceMeasure Fq) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty =>
    have h1 : (⋂ i ∈ (∅ : Finset ℕ), logShellVar (Fq := Fq) i ⁻¹' sets i) = Set.univ := by
      ext; simp
    rw [h1, measure_univ, Finset.prod_empty]
  | @insert d s hd ih =>
    have hdisj : Disjoint (monicIrredOfNatDegree Fq d : Set (MonicIrred Fq))
        (⋃ k ∈ s, (monicIrredOfNatDegree Fq k : Set (MonicIrred Fq))) := by
      rw [Set.disjoint_iUnion₂_right]
      intro k hk
      exact Finset.disjoint_coe.mpr
        (pairwiseDisjoint_monicIrredOfNatDegree (Fq := Fq) (Set.mem_univ d) (Set.mem_univ k)
          (fun hdk => hd (hdk ▸ hk)))
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
      (iIndepFun_randPrimeVar (Fq := Fq)) measurable_randPrimeVar hdisj
    have hm1 : MeasurableSet[TauCeti.Probability.blockSigma (randPrimeVar (Fq := Fq))
        (monicIrredOfNatDegree Fq d : Set (MonicIrred Fq))]
        (logShellVar d ⁻¹' sets d) :=
      (measurable_blockSigma_logShellVar d) (hsets d (Finset.mem_insert_self d s))
    have hm2 : MeasurableSet[TauCeti.Probability.blockSigma (randPrimeVar (Fq := Fq))
        (⋃ k ∈ s, (monicIrredOfNatDegree Fq k : Set (MonicIrred Fq)))]
        (⋂ k ∈ s, logShellVar k ⁻¹' sets k) := by
      refine Finset.measurableSet_biInter s fun k hk => ?_
      have hle : TauCeti.Probability.blockSigma (randPrimeVar (Fq := Fq))
            (monicIrredOfNatDegree Fq k : Set (MonicIrred Fq)) ≤
          TauCeti.Probability.blockSigma (randPrimeVar (Fq := Fq))
            (⋃ j ∈ s, (monicIrredOfNatDegree Fq j : Set (MonicIrred Fq))) :=
        TauCeti.Probability.blockSigma_mono
          (Set.subset_biUnion_of_mem (u := fun j : ℕ =>
            (monicIrredOfNatDegree Fq j : Set (MonicIrred Fq))) hk)
      exact hle _ ((measurable_blockSigma_logShellVar k)
        (hsets k (Finset.mem_insert_of_mem hk)))
    have hinter : (⋂ k ∈ insert d s, logShellVar (Fq := Fq) k ⁻¹' sets k) =
        logShellVar d ⁻¹' sets d ∩ ⋂ k ∈ s, logShellVar k ⁻¹' sets k := by
      ext ω; simp [Finset.mem_insert]
    rw [hinter, (hind.indepSet_of_measurableSet hm1 hm2).measure_inter_eq_mul,
      ih (fun k hk => hsets k (Finset.mem_insert_of_mem hk)), Finset.prod_insert hd]

private lemma abs_log_one_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 - t)| ≤ 2 * |t| := by
  have ht1 : -1 / 2 ≤ t := by linarith [neg_abs_le t]
  have ht2 : t ≤ 1 / 2 := le_trans (le_abs_self t) ht
  have hpos : 0 < 1 - t := by linarith
  have h1 : Real.log (1 - t) ≤ 2 * |t| := by
    calc Real.log (1 - t) ≤ (1 - t) - 1 := Real.log_le_sub_one_of_pos hpos
      _ = -t := by ring
      _ ≤ |t| := neg_le_abs t
      _ ≤ 2 * |t| := by linarith [abs_nonneg t]
  have h2 : -(2 * |t|) ≤ Real.log (1 - t) := by
    have hinv : -Real.log (1 - t) ≤ 2 * |t| := by
      rw [← Real.log_inv]
      calc Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        _ = t / (1 - t) := by field_simp [hpos.ne']; ring
        _ ≤ |t| / (1 - t) := by gcongr; exact le_abs_self t
        _ ≤ |t| / (1 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num) (by linarith)
        _ = 2 * |t| := by ring
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

private noncomputable def primeLogTerm (P : MonicIrred Fq) (ω : RandOmega Fq) : ℝ :=
  -Real.log (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ))

omit [Finite Fq] in
private lemma measurable_primeLogTerm (P : MonicIrred Fq) :
    Measurable (primeLogTerm (Fq := Fq) P) :=
  (Real.measurable_log.comp (measurable_const.sub ((measurable_randPrimeVar P).div_const _))).neg

private lemma ae_abs_primeLogTerm_le (P : MonicIrred Fq) :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), |primeLogTerm P ω| ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith
  filter_upwards [ae_abs_randPrimeVar_le_one P] with ω hω
  have ht : |randPrimeVar P ω / (polyNorm P.1 : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hPpos]
    calc |randPrimeVar P ω| / (polyNorm P.1 : ℝ) ≤ 1 / (polyNorm P.1 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by gcongr
  calc |primeLogTerm P ω|
      = |Real.log (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ))| := by rw [primeLogTerm, abs_neg]
    _ ≤ 2 * |randPrimeVar P ω / (polyNorm P.1 : ℝ)| := abs_log_one_sub_le ht
    _ = 2 * (|randPrimeVar P ω| * (polyNorm P.1 : ℝ)⁻¹) := by
          rw [abs_div, abs_of_pos hPpos, div_eq_mul_inv]
    _ ≤ 2 * (1 * (polyNorm P.1 : ℝ)⁻¹) := by gcongr
    _ = 2 * (polyNorm P.1 : ℝ)⁻¹ := by ring

private lemma memLp_primeLogTerm (P : MonicIrred Fq) (p : ℝ≥0∞) :
    MemLp (primeLogTerm (Fq := Fq) P) p (randSpaceMeasure Fq) :=
  MemLp.of_bound (measurable_primeLogTerm P).aestronglyMeasurable
    (2 * (polyNorm P.1 : ℝ)⁻¹) (ae_abs_primeLogTerm_le P)

private lemma integral_primeLogTerm_nonneg_and_le (P : MonicIrred Fq) :
    0 ≤ ∫ ω, primeLogTerm P ω ∂(randSpaceMeasure Fq) ∧
      ∫ ω, primeLogTerm P ω ∂(randSpaceMeasure Fq) ≤ (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hPpos : (0 : ℝ) < (polyNorm P.1 : ℝ) := by linarith
  have hm : AEStronglyMeasurable (fun x : ℝ => -Real.log (1 - x / (polyNorm P.1 : ℝ)))
      ((randSpaceMeasure Fq).map (randPrimeVar P)) :=
    ((Real.measurable_log.comp
      (measurable_const.sub (measurable_id.div_const _))).neg).aestronglyMeasurable
  have hmap := integral_map (aemeasurable_randPrimeVar P) hm
  rw [randSpaceMeasure_map_randPrimeVar, integral_randPrimeMeasure] at hmap
  have heq : ∫ ω, primeLogTerm P ω ∂(randSpaceMeasure Fq) =
      ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
        (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)) := by
    change ∫ ω, -Real.log (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ))
        ∂(randSpaceMeasure Fq) = _
    rw [← hmap]
    simp only [zero_div, sub_zero, Real.log_one, neg_zero, smul_eq_mul, mul_zero, zero_add,
      one_div, neg_div]
    have h1m : 0 < 1 - (polyNorm P.1 : ℝ)⁻¹ := by
      have : (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have h1p : 0 < 1 + (polyNorm P.1 : ℝ)⁻¹ := by positivity
    have hprod : (1 - (polyNorm P.1 : ℝ)⁻¹) * (1 + (polyNorm P.1 : ℝ)⁻¹) =
        1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by ring
    have hlog : Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) + Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) =
        Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
      rw [← Real.log_mul h1m.ne' h1p.ne', hprod]
    rw [show 1 - -((polyNorm P.1 : ℝ)⁻¹) = 1 + (polyNorm P.1 : ℝ)⁻¹ by ring, ← mul_add,
      show -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) + -Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) =
        -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) by linarith [hlog]]
  rw [heq]
  have hsq : (polyNorm P.1 : ℝ)⁻¹ ^ 2 ≤ 1 / 2 := by
    have : (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    nlinarith [inv_nonneg.mpr hPpos.le]
  have h1m2 : 0 < 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by linarith
  have h1m2_le : 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 ≤ 1 := by linarith [sq_nonneg ((polyNorm P.1 : ℝ)⁻¹)]
  have hlog_nonneg : 0 ≤ -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
    neg_nonneg.mpr (Real.log_nonpos h1m2.le h1m2_le)
  have hlog_le : -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
    calc -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)
        ≤ |-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)| := le_abs_self _
      _ = |Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)| := abs_neg _
      _ ≤ 2 * |(polyNorm P.1 : ℝ)⁻¹ ^ 2| :=
          abs_log_one_sub_le (by rwa [abs_of_nonneg (by positivity)])
      _ = 2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by rw [abs_of_nonneg (by positivity)]
  constructor
  · positivity
  · calc ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
          (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2))
        ≤ ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) * (2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
          field_simp
      _ ≤ 1 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by linarith)]
          linarith
      _ = (polyNorm P.1 : ℝ)⁻¹ ^ 2 := one_mul _

private lemma integral_logShellVar_nonneg_and_le (d : ℕ) :
    0 ≤ ∫ ω, logShellVar d ω ∂(randSpaceMeasure Fq) ∧
      ∫ ω, logShellVar d ω ∂(randSpaceMeasure Fq) ≤
        ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  have hint : ∫ ω, logShellVar d ω ∂(randSpaceMeasure Fq) =
      ∑ P ∈ monicIrredOfNatDegree Fq d, ∫ ω, primeLogTerm P ω ∂(randSpaceMeasure Fq) := by
    simp_rw [logShellVar_def]
    exact integral_finsetSum _ fun P _ => (memLp_primeLogTerm P 1).integrable le_rfl
  rw [hint]
  exact ⟨Finset.sum_nonneg fun P _ => (integral_primeLogTerm_nonneg_and_le P).1,
    Finset.sum_le_sum fun P _ => (integral_primeLogTerm_nonneg_and_le P).2⟩

private lemma summable_integral_logShellVar :
    Summable (fun d : ℕ => ∫ ω, logShellVar d ω ∂(randSpaceMeasure Fq)) := by
  classical
  have hpos : ∀ d : ℕ, 0 ≤ ∫ ω, logShellVar d ω ∂(randSpaceMeasure Fq) := fun d =>
    (integral_logShellVar_nonneg_and_le d).1
  have hsumP := summable_polyNorm_inv_sq_monicIrred (Fq := Fq)
  refine summable_of_sum_le (c := ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2) hpos fun s => ?_
  have hdisj : (s : Set ℕ).PairwiseDisjoint (monicIrredOfNatDegree Fq) :=
    pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _)
  calc ∑ d ∈ s, ∫ ω, logShellVar d ω ∂(randSpaceMeasure Fq)
      ≤ ∑ d ∈ s, ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
        Finset.sum_le_sum fun d _ => (integral_logShellVar_nonneg_and_le d).2
    _ = ∑ P ∈ s.biUnion (monicIrredOfNatDegree Fq), (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
        hsumP.sum_le_tsum _ fun _ _ => by positivity

private lemma variance_logShellVar_le (d : ℕ) :
    ∫ ω, (logShellVar d ω - ∫ ω', logShellVar d ω' ∂(randSpaceMeasure Fq)) ^ 2
        ∂(randSpaceMeasure Fq) ≤
      4 * ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  let μ := randSpaceMeasure Fq
  let S := monicIrredOfNatDegree Fq d
  let c : MonicIrred Fq → RandOmega Fq → ℝ := fun P ω =>
    primeLogTerm P ω - ∫ ω', primeLogTerm P ω' ∂μ
  have hint_P : ∀ P : MonicIrred Fq, Integrable (primeLogTerm P) μ := fun P =>
    (memLp_primeLogTerm P 1).integrable le_rfl
  have hc_mean : ∀ P : MonicIrred Fq, ∫ ω, c P ω ∂μ = 0 := fun P => by
    change ∫ ω, primeLogTerm P ω - ∫ ω', primeLogTerm P ω' ∂μ ∂μ = 0
    rw [integral_sub (hint_P P) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hc_Lp : ∀ P : MonicIrred Fq, MemLp (c P) 2 μ := fun P =>
    (memLp_primeLogTerm P 2).sub (memLp_const _)
  have hc_ind : iIndepFun c μ := by
    refine (iIndepFun_randPrimeVar (Fq := Fq)).comp
      (fun P x => -Real.log (1 - x / (polyNorm P.1 : ℝ)) - ∫ ω', primeLogTerm P ω' ∂μ)
      fun P => ?_
    exact (Real.measurable_log.comp
      (measurable_const.sub (measurable_id.div_const _))).neg.sub_const _
  have hshell_eq :
      ∀ ω, logShellVar d ω - ∫ ω', logShellVar d ω' ∂μ = ∑ P ∈ S, c P ω := fun ω => by
    have hmean_sum : ∫ ω', logShellVar d ω' ∂μ = ∑ P ∈ S, ∫ ω', primeLogTerm P ω' ∂μ := by
      simp_rw [logShellVar_def]
      exact integral_finsetSum S fun P _ => hint_P P
    rw [logShellVar_def, hmean_sum, ← Finset.sum_sub_distrib]
    rfl
  change ∫ ω, (logShellVar d ω - ∫ ω', logShellVar d ω' ∂μ) ^ 2 ∂μ ≤ _
  simp_rw [hshell_eq]
  have hsq_eq : ∀ ω, (∑ P ∈ S, c P ω) ^ 2 = ∑ P ∈ S, ∑ Q ∈ S, c P ω * c Q ω := fun ω => by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun P _ => Finset.mul_sum _ _ _
  simp_rw [hsq_eq]
  have hint_mul : ∀ P Q : MonicIrred Fq, Integrable (fun ω => c P ω * c Q ω) μ := fun P Q =>
    (hc_Lp P).integrable_mul (hc_Lp Q)
  rw [integral_finsetSum S fun P _ => integrable_finsetSum S fun Q _ => hint_mul P Q]
  have hdiag : ∀ P ∈ S,
      (∑ Q ∈ S, ∫ ω, c P ω * c Q ω ∂μ) = ∫ ω, c P ω ^ 2 ∂μ := fun P hP => by
    rw [Finset.sum_eq_single P]
    · simp_rw [← sq]
    · intro Q _ hQP
      have hindPQ := (hc_ind.indepFun hQP.symm)
      rw [hindPQ.integral_fun_mul_eq_mul_integral
        ((hc_Lp P).aestronglyMeasurable) ((hc_Lp Q).aestronglyMeasurable),
        hc_mean P, hc_mean Q, mul_zero]
    · intro hPn; exact absurd hP hPn
  have hint_inner : ∀ P ∈ S,
      (∫ ω, ∑ Q ∈ S, c P ω * c Q ω ∂μ) = ∫ ω, c P ω ^ 2 ∂μ := fun P hP => by
    rw [integral_finsetSum S fun Q _ => hint_mul P Q]
    exact hdiag P hP
  rw [Finset.sum_congr rfl hint_inner, Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ => ?_
  have hc_sq_le : ∫ ω, c P ω ^ 2 ∂μ ≤ ∫ ω, primeLogTerm P ω ^ 2 ∂μ := by
    have hconst : ∫ ω, (∫ ω', primeLogTerm P ω' ∂μ) ^ 2 ∂μ =
        (∫ ω', primeLogTerm P ω' ∂μ) ^ 2 := by
      simp [integral_const]
    have hcross : ∫ ω, 2 * primeLogTerm P ω * (∫ ω', primeLogTerm P ω' ∂μ) ∂μ =
        2 * (∫ ω', primeLogTerm P ω' ∂μ) ^ 2 := by
      rw [integral_mul_const, integral_const_mul]
      ring
    have hexp : ∫ ω, c P ω ^ 2 ∂μ =
        (∫ ω, primeLogTerm P ω ^ 2 ∂μ) - (∫ ω', primeLogTerm P ω' ∂μ) ^ 2 := by
      have h1 : (fun ω => c P ω ^ 2) = fun ω => primeLogTerm P ω ^ 2 -
          2 * primeLogTerm P ω * (∫ ω', primeLogTerm P ω' ∂μ) +
          (∫ ω', primeLogTerm P ω' ∂μ) ^ 2 := funext fun ω => by dsimp only [c]; ring
      have hsub_int : Integrable (fun ω => primeLogTerm P ω ^ 2 -
          2 * primeLogTerm P ω * (∫ ω', primeLogTerm P ω' ∂μ)) μ :=
        (memLp_primeLogTerm P 2).integrable_sq.sub (((hint_P P).const_mul 2).mul_const _)
      have hadd_eq : ∫ ω, (primeLogTerm P ω ^ 2 -
            2 * primeLogTerm P ω * (∫ ω', primeLogTerm P ω' ∂μ)) +
            (∫ ω', primeLogTerm P ω' ∂μ) ^ 2 ∂μ =
          (∫ ω, primeLogTerm P ω ^ 2 -
            2 * primeLogTerm P ω * (∫ ω', primeLogTerm P ω' ∂μ) ∂μ) +
            ∫ _, (∫ ω', primeLogTerm P ω' ∂μ) ^ 2 ∂μ :=
        integral_add hsub_int (integrable_const _)
      have hsub_eq : ∫ ω, primeLogTerm P ω ^ 2 -
            2 * primeLogTerm P ω * (∫ ω', primeLogTerm P ω' ∂μ) ∂μ =
          (∫ ω, primeLogTerm P ω ^ 2 ∂μ) -
            ∫ ω, 2 * primeLogTerm P ω * (∫ ω', primeLogTerm P ω' ∂μ) ∂μ :=
        integral_sub (memLp_primeLogTerm P 2).integrable_sq (((hint_P P).const_mul 2).mul_const _)
      rw [h1, hadd_eq, hsub_eq, hcross, hconst]
      ring
    linarith [sq_nonneg (∫ ω', primeLogTerm P ω' ∂μ)]
  have hpt_sq_le : ∫ ω, primeLogTerm P ω ^ 2 ∂μ ≤ 4 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
    have hbound : ∀ᵐ ω ∂μ, primeLogTerm P ω ^ 2 ≤ 4 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
      filter_upwards [ae_abs_primeLogTerm_le P] with ω hω
      calc primeLogTerm P ω ^ 2 = |primeLogTerm P ω| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * (polyNorm P.1 : ℝ)⁻¹) ^ 2 := by gcongr
        _ = 4 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by ring
    calc ∫ ω, primeLogTerm P ω ^ 2 ∂μ
        ≤ ∫ _, 4 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 ∂μ :=
          integral_mono_ae (memLp_primeLogTerm P 2).integrable_sq (integrable_const _) hbound
      _ = 4 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by simp [integral_const]
  exact hc_sq_le.trans hpt_sq_le

private lemma summable_variance_logShellVar :
    Summable (fun d : ℕ =>
      ∫ ω, (logShellVar d ω - ∫ ω', logShellVar d ω' ∂(randSpaceMeasure Fq)) ^ 2
        ∂(randSpaceMeasure Fq)) := by
  classical
  have hsumP := summable_polyNorm_inv_sq_monicIrred (Fq := Fq)
  refine summable_of_sum_le
    (c := 4 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun s => ?_
  have hdisj : (s : Set ℕ).PairwiseDisjoint (monicIrredOfNatDegree Fq) :=
    pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _)
  calc ∑ d ∈ s, ∫ ω, (logShellVar d ω - ∫ ω', logShellVar d ω' ∂(randSpaceMeasure Fq)) ^ 2
          ∂(randSpaceMeasure Fq)
      ≤ ∑ d ∈ s, 4 * ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
        Finset.sum_le_sum fun d _ => variance_logShellVar_le d
    _ = 4 * ∑ d ∈ s, ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
        rw [Finset.mul_sum]
    _ = 4 * ∑ P ∈ s.biUnion (monicIrredOfNatDegree Fq), (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
        rw [Finset.sum_biUnion hdisj]
    _ ≤ 4 * ∑' P : MonicIrred Fq, (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
        gcongr
        exact hsumP.sum_le_tsum _ fun _ _ => by positivity

private lemma memLp_logShellVar (d : ℕ) (p : ℝ≥0∞) :
    MemLp (logShellVar (Fq := Fq) d) p (randSpaceMeasure Fq) := by
  change MemLp (fun ω => ∑ P ∈ monicIrredOfNatDegree Fq d, primeLogTerm P ω) p
    (randSpaceMeasure Fq)
  exact memLp_finsetSum _ fun P _ => memLp_primeLogTerm P p

/-- Almost sure convergence of the partial sums `logL1ModelPartial M ω` as `M → ∞`. -/
theorem ae_exists_tendsto_logL1ModelPartial :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), ∃ S : ℝ,
      Tendsto (fun M => logL1ModelPartial M ω) atTop (𝓝 S) := by
  let μ := randSpaceMeasure Fq
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let Z : ℕ → RandOmega Fq → ℝ := fun d ω => logShellVar d ω - ∫ ω', logShellVar d ω' ∂μ
  let X : ℕ → RandOmega Fq → EuclideanSpace ℝ (Fin 1) := fun d ω => e (Z d ω)
  have hX_ind : iIndepFun X μ :=
    (iIndepFun_logShellVar (Fq := Fq)).comp
      (fun d x => e (x - ∫ ω', logShellVar d ω' ∂μ))
      (fun _ => e.continuous.measurable.comp (measurable_id.sub_const _))
  have hnorm_sq : ∀ x : ℝ, ‖e x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 => ℝ) (e x), Fin.sum_univ_one]
    have h0 : e x 0 = x := rfl
    rw [h0]
  have hnorm_eq : ∀ x : ℝ, ‖e x‖ = ‖x‖ := fun x =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_sq x)
  have hX_Lp : ∀ d, MemLp (X d) 2 μ := fun d => by
    have hZ_Lp : MemLp (Z d) 2 μ := (memLp_logShellVar d 2).sub (memLp_const _)
    exact hZ_Lp.mono (e.continuous.comp_aestronglyMeasurable hZ_Lp.aestronglyMeasurable)
      (ae_of_all _ fun ω => (hnorm_eq (Z d ω)).le)
  have hX_mean : ∀ d, ∫ ω, X d ω ∂μ = 0 := fun d => by
    have hint_Z : Integrable (Z d) μ :=
      ((memLp_logShellVar d 1).integrable le_rfl).sub (integrable_const _)
    have hZ0 : ∫ ω, Z d ω ∂μ = 0 := by
      change ∫ ω, logShellVar d ω - ∫ ω', logShellVar d ω' ∂μ ∂μ = 0
      rw [integral_sub ((memLp_logShellVar d 1).integrable le_rfl) (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    rw [show X d = fun ω => (e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (Z d ω) from rfl,
      (e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).integral_comp_comm hint_Z, hZ0, map_zero]
  have hX_sum : Summable (fun d => ∫ ω, ‖X d ω‖ ^ 2 ∂μ) := by
    have hnorm : ∀ d ω, ‖X d ω‖ ^ 2 = Z d ω ^ 2 := fun d ω => by
      rw [show X d ω = e (Z d ω) from rfl, hnorm_sq, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    exact summable_variance_logShellVar
  have hae := ae_exists_tendsto_sum_range_of_summable_norm_sq hX_ind hX_Lp hX_mean hX_sum
  have hdet : Tendsto (fun N => ∑ d ∈ Finset.range N, ∫ ω', logShellVar d ω' ∂μ) atTop
      (𝓝 (∑' d : ℕ, ∫ ω', logShellVar d ω' ∂μ)) :=
    (summable_integral_logShellVar (Fq := Fq)).hasSum.tendsto_sum_nat
  filter_upwards [hae] with ω ⟨S₀, hS₀⟩
  have hf_cont : Continuous (e.symm : EuclideanSpace ℝ (Fin 1) → ℝ) := e.symm.continuous
  have hZ_tend : Tendsto (fun N => ∑ d ∈ Finset.range N, Z d ω) atTop (𝓝 (e.symm S₀)) := by
    have hcomp := (hf_cont.tendsto S₀).comp hS₀
    refine hcomp.congr fun N => ?_
    simp only [Function.comp_apply, map_sum, X, ContinuousLinearEquiv.symm_apply_apply]
  have hsum_tend : Tendsto (fun N => ∑ d ∈ Finset.range N, logShellVar d ω) atTop
      (𝓝 (e.symm S₀ + ∑' d : ℕ, ∫ ω', logShellVar d ω' ∂μ)) := by
    have hadd := hZ_tend.add hdet
    refine hadd.congr fun N => ?_
    simp only [Z, Finset.sum_sub_distrib, sub_add_cancel]
  refine ⟨e.symm S₀ + ∑' d : ℕ, ∫ ω', logShellVar d ω' ∂μ, ?_⟩
  have hshift := hsum_tend.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun M => ?_
  exact (logL1ModelPartial_eq_sum_range M ω).symm

/-- The almost-surely convergent logarithm `log L(1, \mathbb{X})` (set to `0` on the null
divergence event so it is everywhere measurable). -/
@[expose] noncomputable def logL1Model (ω : RandOmega Fq) : ℝ := by
  classical
  exact if CauchySeq (fun M => logL1ModelPartial M ω) then
    limUnder atTop (fun M => logL1ModelPartial M ω)
  else 0

/-- The random Euler product `L(1, \mathbb{X}) = \exp(\log L(1, \mathbb{X}))`. -/
@[expose] noncomputable def L1Model (ω : RandOmega Fq) : ℝ :=
  Real.exp (logL1Model ω)

/-- Definitional unfolding of `L1Model`. -/
theorem L1Model_def (ω : RandOmega Fq) : L1Model ω = Real.exp (logL1Model ω) := rfl

/-- `L1Model ω` is strictly positive everywhere. -/
theorem L1Model_pos (ω : RandOmega Fq) : 0 < L1Model ω := by
  rw [L1Model_def]; exact Real.exp_pos _

/-- Almost surely, `logL1ModelPartial M ω → logL1Model ω` as `M → ∞`. -/
theorem ae_tendsto_logL1ModelPartial :
    ∀ᵐ ω ∂(randSpaceMeasure Fq),
      Tendsto (fun M => logL1ModelPartial M ω) atTop (𝓝 (logL1Model ω)) := by
  classical
  filter_upwards [ae_exists_tendsto_logL1ModelPartial] with ω ⟨S, hS⟩
  have hC : CauchySeq (fun M => logL1ModelPartial M ω) := hS.cauchySeq
  have hlim : limUnder atTop (fun M => logL1ModelPartial M ω) = S := hS.limUnder_eq
  rw [logL1Model, ite_eq_left hC, hlim]
  exact hS

/-- `logL1Model` is measurable. -/
theorem measurable_logL1Model : Measurable (logL1Model (Fq := Fq)) := by
  classical
  let C : Set (RandOmega Fq) := {ω | CauchySeq (fun M => logL1ModelPartial M ω)}
  have hC_eq : C = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
      {ω : RandOmega Fq | |logL1ModelPartial m ω - logL1ModelPartial n ω| < ((k : ℝ) + 1)⁻¹} := by
    ext ω
    simp only [C, Set.mem_ofPred_eq, Metric.cauchySeq_iff, Set.mem_iInter, Set.mem_iUnion,
      Real.dist_eq]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h ((k : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨N, fun m hm n hn => hN m hm n hn⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun m hm n hn => (hN m hm n hn).trans ?_⟩
      simpa [one_div] using hk
  have hC_meas : MeasurableSet C := by
    rw [hC_eq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    have hm : Measurable (fun ω => |logL1ModelPartial (Fq := Fq) m ω - logL1ModelPartial n ω|) :=
      continuous_abs.measurable.comp
        ((measurable_logL1ModelPartial m).sub (measurable_logL1ModelPartial n))
    exact hm measurableSet_Iio
  let g : ℕ → RandOmega Fq → ℝ := fun M ω => if ω ∈ C then logL1ModelPartial M ω else 0
  have hg_meas : ∀ M, Measurable (g M) := fun M =>
    (measurable_logL1ModelPartial M).ite hC_meas measurable_const
  have hg_tend : ∀ ω, Tendsto (fun M => g M ω) atTop (𝓝 (logL1Model ω)) := fun ω => by
    by_cases hω : ω ∈ C
    · have hCω : CauchySeq (fun M => logL1ModelPartial M ω) := hω
      obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hCω
      have hlim : logL1Model ω = S := by
        rw [logL1Model, ite_eq_left hCω, hS.limUnder_eq]
      simp only [g, ite_eq_left hω, hlim]
      exact hS
    · have hCω : ¬ CauchySeq (fun M => logL1ModelPartial M ω) := hω
      have h0 : logL1Model ω = 0 := by rw [logL1Model, ite_eq_right hCω]
      simp only [g, ite_eq_right hω, h0]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr hg_tend)

/-- `L1Model` is measurable. -/
theorem measurable_L1Model : Measurable (L1Model (Fq := Fq)) :=
  Real.measurable_exp.comp measurable_logL1Model

/-- `L1Model` agrees almost surely with `exp (limUnder atTop (logL1ModelPartial · ω))`. -/
theorem L1Model_ae_eq_exp_limUnder :
    L1Model =ᵐ[randSpaceMeasure Fq]
      fun ω => Real.exp (limUnder atTop (fun M => logL1ModelPartial M ω)) := by
  classical
  filter_upwards [ae_exists_tendsto_logL1ModelPartial] with ω ⟨S, hS⟩
  rw [L1Model_def, logL1Model, ite_eq_left hS.cauchySeq]

/-- Almost surely, the partial Euler products `L1ModelPartial M ω` converge to `L1Model ω`. -/
theorem ae_tendsto_L1ModelPartial :
    ∀ᵐ ω ∂(randSpaceMeasure Fq),
      Tendsto (fun M => L1ModelPartial M ω) atTop (𝓝 (L1Model ω)) := by
  filter_upwards [ae_tendsto_logL1ModelPartial, ae_forall_abs_randPrimeVar_le_one] with
    ω hlog hbd
  have hexp : ∀ M, Real.exp (logL1ModelPartial M ω) = L1ModelPartial M ω := fun M => by
    rw [logL1ModelPartial_def, L1ModelPartial_def, Real.exp_sum]
    refine Finset.prod_congr rfl fun P _ => ?_
    have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
    have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith
    have hpos : 0 < 1 - randPrimeVar P ω / (polyNorm P.1 : ℝ) := by
      have habs : |randPrimeVar P ω / (polyNorm P.1 : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hPpos]
        calc |randPrimeVar P ω| / (polyNorm P.1 : ℝ) ≤ 1 / (polyNorm P.1 : ℝ) := by
              gcongr; exact hbd P
          _ ≤ 1 / 2 := by gcongr
      linarith [le_abs_self (randPrimeVar P ω / (polyNorm P.1 : ℝ))]
    rw [Real.exp_neg, Real.exp_log hpos]
  have ht := (Real.continuous_exp.tendsto _).comp hlog
  refine ht.congr fun M => ?_
  exact hexp M

/-- The law of `logL1Model` is the infinite convolution of the laws of the degree-shell sums
`logShellVar d`. -/
theorem hasInfiniteConv_logShellVar :
    HasInfiniteConv (fun d => (randSpaceMeasure Fq).map (logShellVar d))
      ((randSpaceMeasure Fq).map (logL1Model (Fq := Fq))) := by
  have hae : ∀ᵐ ω ∂(randSpaceMeasure Fq),
      ∃ s : ℝ, Tendsto (fun N => ∑ d ∈ Finset.range N, logShellVar d ω) atTop (𝓝 s) := by
    filter_upwards [ae_tendsto_logL1ModelPartial] with ω hω
    refine ⟨logL1Model ω, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
    exact hω.congr fun N => (logL1ModelPartial_eq_sum_range N ω)
  have hconv := hasInfiniteConv_of_ae_exists_tendsto
    (fun d => (measurable_logShellVar (Fq := Fq) d).aemeasurable)
    (iIndepFun_logShellVar (Fq := Fq)) (fun _ => rfl) hae
  have hae_eq :
      (fun ω => limUnder atTop (fun n => ∑ d ∈ Finset.range n, logShellVar (Fq := Fq) d ω))
        =ᵐ[randSpaceMeasure Fq] logL1Model := by
    filter_upwards [ae_tendsto_logL1ModelPartial] with ω hω
    have ht : Tendsto (fun n => ∑ d ∈ Finset.range n, logShellVar (Fq := Fq) d ω) atTop
        (𝓝 (logL1Model ω)) :=
      (tendsto_add_atTop_iff_nat 1).mp (hω.congr fun N => logL1ModelPartial_eq_sum_range N ω)
    exact ht.limUnder_eq
  rwa [← Measure.map_congr hae_eq]

/-- Existence of the infinite convolution of the degree-shell distributions of
`log L(1, \mathbb{X})`. -/
theorem infiniteConvExists_logShellVar :
    InfiniteConvExists (fun d => (randSpaceMeasure Fq).map (logShellVar d)) :=
  infiniteConvExists_iff.mpr ⟨_, hasInfiniteConv_logShellVar⟩

section DistributionFunctions

variable (Fq)

/-- Upper-tail distribution function
`\Phi_{\mathbb{X}}(\tau) = \mathbb{P}(L(1, \mathbb{X}) > e^\gamma \tau)`. -/
@[expose] noncomputable def PhiX (τ : ℝ) : ℝ :=
  (randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < L1Model ω}

/-- Lower-tail distribution function
`\Psi_{\mathbb{X}}(\tau) = \mathbb{P}(L(1, \mathbb{X}) < \zeta_q(2) / (e^\gamma \tau))`. -/
@[expose] noncomputable def PsiX (τ : ℝ) : ℝ :=
  (randSpaceMeasure Fq).real
    {ω | L1Model ω < zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)}

variable {Fq}

/-- Definitional unfolding of `PhiX`. -/
theorem PhiX_def (τ : ℝ) :
    PhiX Fq τ =
      (randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < L1Model ω} :=
  rfl

/-- Definitional unfolding of `PsiX`. -/
theorem PsiX_def (τ : ℝ) :
    PsiX Fq τ =
      (randSpaceMeasure Fq).real
        {ω | L1Model ω < zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)} :=
  rfl

/-- Measurability of the upper-tail event defining `PhiX`. -/
theorem measurableSet_PhiX (τ : ℝ) :
    MeasurableSet {ω : RandOmega Fq | Real.exp Real.eulerMascheroniConstant * τ < L1Model ω} :=
  measurableSet_lt measurable_const measurable_L1Model

/-- Measurability of the lower-tail event defining `PsiX`. -/
theorem measurableSet_PsiX (τ : ℝ) :
    MeasurableSet
      {ω : RandOmega Fq |
        L1Model ω < zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)} :=
  measurableSet_lt measurable_L1Model measurable_const

theorem PhiX_nonneg (τ : ℝ) : 0 ≤ PhiX Fq τ := measureReal_nonneg

theorem PhiX_le_one (τ : ℝ) : PhiX Fq τ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem PsiX_nonneg (τ : ℝ) : 0 ≤ PsiX Fq τ := measureReal_nonneg

theorem PsiX_le_one (τ : ℝ) : PsiX Fq τ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- `PhiX` is antitone on `ℝ`. -/
theorem PhiX_antitone : Antitone (PhiX Fq) := by
  intro τ₁ τ₂ hτ
  refine measureReal_mono fun ω hω => ?_
  have hexp : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hmul : Real.exp Real.eulerMascheroniConstant * τ₁ ≤
      Real.exp Real.eulerMascheroniConstant * τ₂ := by gcongr
  exact lt_of_le_of_lt hmul hω

/-- `PsiX` is antitone on `(0, ∞)`. -/
theorem PsiX_antitoneOn : AntitoneOn (PsiX Fq) (Set.Ioi 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hτ
  refine measureReal_mono fun ω hω => ?_
  have hz : 0 ≤ zetaPolyAtTwo Fq := by
    have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
    have hq : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (by omega : 2 ≤ Nat.card Fq)
    have hq_inv : (Nat.card Fq : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [zetaPolyAtTwo_def]
    positivity
  have hd1 : 0 < Real.exp Real.eulerMascheroniConstant * τ₁ :=
    mul_pos (Real.exp_pos _) hτ₁
  have hdiv : zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ₂) ≤
      zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ₁) :=
    div_le_div_of_nonneg_left hz hd1 (by gcongr)
  exact lt_of_lt_of_le hω hdiv

/-- For `τ ≤ 0`, `PhiX Fq τ = 1` since `L1Model ω > 0` everywhere. -/
theorem PhiX_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : PhiX Fq τ = 1 := by
  have huniv : {ω : RandOmega Fq | Real.exp Real.eulerMascheroniConstant * τ < L1Model ω} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hle : Real.exp Real.eulerMascheroniConstant * τ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hτ
    exact lt_of_le_of_lt hle (L1Model_pos ω)
  rw [PhiX_def, huniv, probReal_univ]

/-- For `τ ≤ 0`, `PsiX Fq τ = 0` since `L1Model ω > 0` everywhere. -/
theorem PsiX_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : PsiX Fq τ = 0 := by
  have hempty :
      {ω : RandOmega Fq |
        L1Model ω < zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
    have hq : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (by omega : 2 ≤ Nat.card Fq)
    have hq_inv : (Nat.card Fq : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hz : 0 ≤ zetaPolyAtTwo Fq := by rw [zetaPolyAtTwo_def]; positivity
    have hden : Real.exp Real.eulerMascheroniConstant * τ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hτ
    have hdiv : zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hz hden
    exact le_trans hdiv (L1Model_pos ω).le
  rw [PsiX_def, hempty, measureReal_empty]

end DistributionFunctions

end RandomEulerProduct

end Papers.arxiv_1804_09847
