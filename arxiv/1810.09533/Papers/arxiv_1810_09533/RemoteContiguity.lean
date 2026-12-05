module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. J. K. Kleijn, J. van Waaij, "Asymptotic uncertainty quantification for communities in sparse
planted bi-section models", arXiv:1810.09533 (v3), https://arxiv.org/abs/1810.09533. Original paper
copyright (c) 2018 B. J. K. Kleijn, J. van Waaij, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Asymptotic.Contiguity.Remote
public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1810_09533.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Planted Bisection Model: Remote Contiguity and Sparse Confidence Sets

Formalization of Section 4.2 and Appendix B of Kleijn–van Waaij (`arXiv:1810.09533v3`,
`pbm-jspi2.tex`):
1. **Log-odds, contiguity base, and rates**: `pbmLogOdds` ($\lambda_n$), `pbmContigBase` ($\rho_n$),
   `pbmBallMeanExchange` ($\alpha_n$), and `pbmContigRate` ($d_n$, Eq. (30)).
2. **Pair-type edge statistics and shell symmetry**: `pbmWithinEdges` ($S_n$), `pbmBetweenEdges`
   ($T_n$), disagreement edge counts `pbmSwitchedWithinEdges` and `pbmSwitchedBetweenEdges`,
   the exact likelihood ratio formula (Eq. (10)), and shell-average symmetry identities.
3. **Radon–Nikodym lower bound and moments**: Jensen's inequality lower bound on
   `d P_n^{\Pi | B_n} / d P_{\theta_0, n}`, first and second moments of $S_n$ and $T_n$, and
   Chebyshev concentration bounds.
4. **General remote-contiguity coverage, Lemma 4.4, and Theorem 4.5**: general Bayesian
   credible-to-confidence coverage under remote contiguity
   (`tendsto_associated_coverage_of_isRemotelyContiguous`, Appendix B, Theorem B.3, Eq. (34)),
   sequential tightness (`HasTightRescaledInvRnDerivSubseq`, Lemma B.5) and remote contiguity
   (`IsRemotelyContiguous`, Lemma 4.4) of $P_{\theta_0, n}$ with respect to $P_n^{\Pi | B_n}$ at
   rate $d_n$, asymptotic coverage of associated confidence sets
   (`pbm_sparse_confidence_set_coverage`, Theorem 4.5), and linear-radius prior-mass and
   sub-exponential rate bounds.

## Main declarations
- Log-odds & rates: `Papers.arxiv_1810_09533.pbmLogOdds`, `pbmContigBase`,
  `pbmContigBase_eq_exp_neg_abs_logOdds`, `pbmContigBase_mem_Ioc`, `pbmBallMeanExchange`,
  `pbmContigRate`.
- Edge statistics & symmetry: `pbmWithinPairs`, `pbmBetweenPairs`, `pbmWithinEdges`,
  `pbmBetweenEdges`, `pbmSwitchedWithinEdges`, `pbmSwitchedBetweenEdges`,
  `pbmLikelihood_div_eq_exp`, `sum_bisectionShell_pbmSwitchedWithinEdges`,
  `sum_bisectionShell_pbmSwitchedBetweenEdges`.
- Radon–Nikodym bound & moments: `rnDeriv_pbmLocalPriorPredictive_ge`,
  `integral_pbmWithinEdges`, `integral_pbmBetweenEdges`, `variance_pbmWithinEdges`,
  `variance_pbmBetweenEdges`, `chebyshev_pbmWithinEdges`, `chebyshev_pbmBetweenEdges`.
- Remote contiguity & confidence sets: `tendsto_associated_coverage_of_isRemotelyContiguous`,
  `hasTightRescaledInvRnDerivSubseq_pbmLocalPriorPredictive`,
  `isRemotelyContiguous_pbmLocalPriorPredictive`, `pbm_sparse_confidence_set_coverage`,
  `pbmUniformPrior_bisectionBall_div_singleton_ge_choose_sq`, `pbmContigRate_ge_exp_neg_sq`.

## Source correspondence
`pbm-jspi2.tex` (`arXiv:1810.09533v3`):
- Section 2.3 (Eq. (10)): `pbmLikelihood_div_eq_exp`.
- Section 4.2 (Eqs. (27)–(30), Lemma 4.4, Theorem 4.5, and linear-radius rate discussion):
  `pbmLogOdds`, `pbmContigBase`, `pbmBallMeanExchange`, `pbmContigRate`,
  `sum_bisectionShell_pbmSwitchedWithinEdges`, `sum_bisectionShell_pbmSwitchedBetweenEdges`,
  `rnDeriv_pbmLocalPriorPredictive_ge`, `hasTightRescaledInvRnDerivSubseq_pbmLocalPriorPredictive`,
  `isRemotelyContiguous_pbmLocalPriorPredictive`, `pbmBallMeanExchange_mul_abs_sub_isLittleO`,
  `pbm_sparse_confidence_set_coverage`, `pbmUniformPrior_bisectionBall_div_singleton_ge_choose_sq`,
  `pbmContigRate_ge_exp_neg_sq`.
- Appendix B (Definitions B.1–B.2, Theorem B.3, Eq. (34), Definition B.4, Eq. (35), Lemma B.5):
  `tendsto_associated_coverage_of_isRemotelyContiguous` (building on
  `PaperLib.Statistics.Bayesian.CredibleConfidence` and
  `PaperLib.Statistics.Asymptotic.Contiguity.Remote`).
-/

@[expose] public section

namespace Papers.arxiv_1810_09533

open Asymptotics Filter MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal Finset NNReal SimpleGraph Topology

/-! ### 1. Log-odds, remote contiguity base, and rates -/

section Rates

/-- Log-odds ratio $\lambda(p, q) = \log(1 - p) - \log p + \log q - \log(1 - q)$. -/
noncomputable def pbmLogOdds (p q : unitInterval) : ℝ :=
  Real.log (1 - (p : ℝ)) - Real.log (p : ℝ) + Real.log (q : ℝ) - Real.log (1 - (q : ℝ))

theorem pbmLogOdds_def (p q : unitInterval) :
    pbmLogOdds p q =
      Real.log (1 - (p : ℝ)) - Real.log (p : ℝ) + Real.log (q : ℝ) - Real.log (1 - (q : ℝ)) := rfl

@[simp] theorem pbmLogOdds_self (p : unitInterval) : pbmLogOdds p p = 0 := by simp [pbmLogOdds_def]

theorem pbmLogOdds_comm_neg (p q : unitInterval) : pbmLogOdds q p = -pbmLogOdds p q := by
  simp only [pbmLogOdds_def]; ring

theorem exp_pbmLogOdds {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Real.exp (pbmLogOdds p q) = ((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ))) := by
  rw [pbmLogOdds_def, Real.exp_sub, Real.exp_add, Real.exp_sub,
    Real.exp_log (sub_pos.mpr hp1), Real.exp_log hp0, Real.exp_log hq0,
    Real.exp_log (sub_pos.mpr hq1), mul_div_assoc]

theorem exp_neg_pbmLogOdds {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Real.exp (-pbmLogOdds p q) = ((p : ℝ) / (1 - (p : ℝ))) * ((1 - (q : ℝ)) / (q : ℝ)) := by
  rw [← pbmLogOdds_comm_neg, exp_pbmLogOdds hq0 hq1 hp0 hp1, mul_comm]

/-- Remote contiguity base
$\rho(p, q) = \min\left\{\frac{1-p}{p}\frac{q}{1-q},\; \frac{p}{1-p}\frac{1-q}{q}\right\}$. -/
noncomputable def pbmContigBase (p q : unitInterval) : ℝ :=
  min (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ))))
    (((p : ℝ) / (1 - (p : ℝ))) * ((1 - (q : ℝ)) / (q : ℝ)))

theorem pbmContigBase_def (p q : unitInterval) :
    pbmContigBase p q =
      min (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ))))
        (((p : ℝ) / (1 - (p : ℝ))) * ((1 - (q : ℝ)) / (q : ℝ))) := rfl

/-- Exponential representation $\rho(p, q) = e^{-|\lambda(p, q)|}$ for $p, q \in (0, 1)$. -/
theorem pbmContigBase_eq_exp_neg_abs_logOdds {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    pbmContigBase p q = Real.exp (-|pbmLogOdds p q|) := by
  rw [pbmContigBase_def, ← exp_pbmLogOdds hp0 hp1 hq0 hq1, ← exp_neg_pbmLogOdds hp0 hp1 hq0 hq1]
  rcases le_total (pbmLogOdds p q) 0 with h | h
  · rw [abs_of_nonpos h, neg_neg, min_eq_left (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonneg h, min_eq_right (Real.exp_le_exp.mpr (by linarith))]

theorem pbmContigBase_mem_Ioc {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    pbmContigBase p q ∈ Set.Ioc 0 1 := by
  rw [pbmContigBase_eq_exp_neg_abs_logOdds hp0 hp1 hq0 hq1]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩

theorem bisectionShell_eq_empty_of_div_two_lt {n : ℕ} {θ₀ : BisectionClass n} {k : ℕ}
    (hk : n / 2 < k) : bisectionShell θ₀ k = ∅ := by
  ext θ; simp only [mem_bisectionShell_iff, Finset.notMem_empty, iff_false]
  have hle := bisectionDist_le_div_two θ θ₀; omega

theorem bisectionBall_nonempty {n : ℕ} (θ₀ : BisectionClass n) (k₀ : ℕ) :
    (bisectionBall θ₀ k₀).Nonempty := ⟨θ₀, mem_bisectionBall_iff.mpr (by simp)⟩

/-- Mean exchange count $\alpha_n(\theta_0, k_0) =
\frac{1}{|B_n(\theta_0, k_0)|} \sum_{k=0}^{k_0} |V_{n,k}(\theta_0)| \, 2k(n - k)$. -/
noncomputable def pbmBallMeanExchange (n k₀ : ℕ) (θ₀ : BisectionClass n) : ℝ :=
  ((bisectionBall θ₀ k₀).card : ℝ)⁻¹ *
    ∑ k ∈ Finset.Icc 0 k₀, ((bisectionShell θ₀ k).card : ℝ) * (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))

theorem pbmBallMeanExchange_def (n k₀ : ℕ) (θ₀ : BisectionClass n) :
    pbmBallMeanExchange n k₀ θ₀ =
      ((bisectionBall θ₀ k₀).card : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc 0 k₀,
          ((bisectionShell θ₀ k).card : ℝ) * (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) := rfl

theorem pbmBallMeanExchange_nonneg (n k₀ : ℕ) (θ₀ : BisectionClass n) :
    0 ≤ pbmBallMeanExchange n k₀ θ₀ := by
  rw [pbmBallMeanExchange_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
  by_cases hk : k ≤ n / 2
  · have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hk.trans (Nat.div_le_self n 2))
    have hsub : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr hkn
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) hsub)
  · simp [bisectionShell_eq_empty_of_div_two_lt (Nat.lt_of_not_ge hk)]

theorem pbmBallMeanExchange_le_sq_div_two (n k₀ : ℕ) (θ₀ : BisectionClass n) :
    pbmBallMeanExchange n k₀ θ₀ ≤ (n : ℝ) ^ 2 / 2 := by
  rw [pbmBallMeanExchange_def, inv_mul_le_iff₀
    (Nat.cast_pos.mpr (bisectionBall_nonempty θ₀ k₀).card_pos)]
  have hball : ((bisectionBall θ₀ k₀).card : ℝ) =
      ∑ k ∈ Finset.Icc 0 k₀, ((bisectionShell θ₀ k).card : ℝ) := by
    exact_mod_cast card_bisectionBall θ₀ k₀
  rw [hball, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : k ≤ n / 2
  · have h2k : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  · simp [bisectionShell_eq_empty_of_div_two_lt (Nat.lt_of_not_ge hk)]

/-- Remote contiguity rate $d_n = \rho(p, q)^{C \, \alpha_n(\theta_0, k_0) \, |p - q|}$. -/
noncomputable def pbmContigRate (C : ℝ) (n k₀ : ℕ) (p q : unitInterval) (θ₀ : BisectionClass n) :
    ℝ :=
  (pbmContigBase p q) ^ (C * pbmBallMeanExchange n k₀ θ₀ * |(p : ℝ) - (q : ℝ)|)

theorem pbmContigRate_def (C : ℝ) (n k₀ : ℕ) (p q : unitInterval) (θ₀ : BisectionClass n) :
    pbmContigRate C n k₀ p q θ₀ =
      (pbmContigBase p q) ^ (C * pbmBallMeanExchange n k₀ θ₀ * |(p : ℝ) - (q : ℝ)|) := rfl

theorem pbmContigRate_pos {C : ℝ} {n k₀ : ℕ} {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (θ₀ : BisectionClass n) : 0 < pbmContigRate C n k₀ p q θ₀ :=
  Real.rpow_pos_of_pos (pbmContigBase_mem_Ioc hp0 hp1 hq0 hq1).1 _

theorem pbmContigRate_le_one {C : ℝ} (hC : 0 ≤ C) {n k₀ : ℕ} {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (θ₀ : BisectionClass n) : pbmContigRate C n k₀ p q θ₀ ≤ 1 := by
  have hmem := pbmContigBase_mem_Ioc hp0 hp1 hq0 hq1
  rw [pbmContigRate_def]
  exact Real.rpow_le_one hmem.1.le hmem.2
    (by have := pbmBallMeanExchange_nonneg n k₀ θ₀; positivity)

end Rates

/-! ### 2. Pair-type edge statistics, likelihood ratio, and shell symmetry -/

section EdgeStatisticsAndSymmetry

/-- Boolean predicate on `Sym2 (Fin (2 * n))` testing community equality under `θ`. -/
def pbmSameClassSym2 {n : ℕ} (θ : BisectionClass n) (e : Sym2 (Fin (2 * n))) : Bool :=
  Sym2.lift ⟨fun i j ↦ decide (θ.SameClass i j), fun _ _ ↦
    decide_eq_decide.mpr BisectionClass.sameClass_comm⟩ e

@[simp] theorem pbmSameClassSym2_mk {n : ℕ} (θ : BisectionClass n) (i j : Fin (2 * n)) :
    pbmSameClassSym2 θ s(i, j) = decide (θ.SameClass i j) := rfl

/-- Non-diagonal unordered vertex pairs in the same community under `θ`. -/
def pbmWithinPairs {n : ℕ} (θ : BisectionClass n) : Finset (Sym2 (Fin (2 * n))) :=
  (SimpleGraph.nonDiagSym2Finset (Fin (2 * n))).filter (fun e ↦ pbmSameClassSym2 θ e = true)

/-- Non-diagonal unordered vertex pairs in opposite communities under `θ`. -/
def pbmBetweenPairs {n : ℕ} (θ : BisectionClass n) : Finset (Sym2 (Fin (2 * n))) :=
  (SimpleGraph.nonDiagSym2Finset (Fin (2 * n))).filter (fun e ↦ pbmSameClassSym2 θ e = false)

/-- Non-diagonal pairs within-community under `θ₀` and between-community under `θ`. -/
def pbmSwitchedWithinPairs {n : ℕ} (θ₀ θ : BisectionClass n) : Finset (Sym2 (Fin (2 * n))) :=
  pbmWithinPairs θ₀ ∩ pbmBetweenPairs θ

/-- Non-diagonal pairs between-community under `θ₀` and within-community under `θ`. -/
def pbmSwitchedBetweenPairs {n : ℕ} (θ₀ θ : BisectionClass n) : Finset (Sym2 (Fin (2 * n))) :=
  pbmBetweenPairs θ₀ ∩ pbmWithinPairs θ

@[simp] theorem mem_pbmWithinPairs_iff {n : ℕ} {θ : BisectionClass n} {e : Sym2 (Fin (2 * n))} :
    e ∈ pbmWithinPairs θ ↔ ¬ e.IsDiag ∧ pbmSameClassSym2 θ e = true := by simp [pbmWithinPairs]

@[simp] theorem mem_pbmBetweenPairs_iff {n : ℕ} {θ : BisectionClass n} {e : Sym2 (Fin (2 * n))} :
    e ∈ pbmBetweenPairs θ ↔ ¬ e.IsDiag ∧ pbmSameClassSym2 θ e = false := by simp [pbmBetweenPairs]

theorem pbmWithinPairs_subset_nonDiag {n : ℕ} (θ : BisectionClass n) :
    pbmWithinPairs θ ⊆ SimpleGraph.nonDiagSym2Finset (Fin (2 * n)) := Finset.filter_subset _ _

theorem pbmBetweenPairs_subset_nonDiag {n : ℕ} (θ : BisectionClass n) :
    pbmBetweenPairs θ ⊆ SimpleGraph.nonDiagSym2Finset (Fin (2 * n)) := Finset.filter_subset _ _

theorem disjoint_pbmWithinPairs_pbmBetweenPairs {n : ℕ} (θ : BisectionClass n) :
    Disjoint (pbmWithinPairs θ) (pbmBetweenPairs θ) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have h1' := (mem_pbmWithinPairs_iff.mp h1).2
    have h2' := (mem_pbmBetweenPairs_iff.mp h2).2
    rw [h1'] at h2'; exact Bool.noConfusion h2'

theorem pbmWithinPairs_union_pbmBetweenPairs {n : ℕ} (θ : BisectionClass n) :
    pbmWithinPairs θ ∪ pbmBetweenPairs θ = SimpleGraph.nonDiagSym2Finset (Fin (2 * n)) := by
  ext e; simp only [Finset.mem_union, mem_pbmWithinPairs_iff, mem_pbmBetweenPairs_iff,
    SimpleGraph.mem_nonDiagSym2Finset_iff]
  cases pbmSameClassSym2 θ e <;> simp

private def crossSym2Pairs {n : ℕ} (A B : Finset (Fin (2 * n))) :
    Finset (Sym2 (Fin (2 * n))) := (A ×ˢ B).image fun p ↦ s(p.1, p.2)

private lemma mem_crossSym2Pairs_mk {n : ℕ} {A B : Finset (Fin (2 * n))} {i j : Fin (2 * n)} :
    s(i, j) ∈ crossSym2Pairs A B ↔ (i ∈ A ∧ j ∈ B) ∨ (i ∈ B ∧ j ∈ A) := by
  simp only [crossSym2Pairs, Finset.mem_image, Finset.mem_product, Sym2.eq_iff]
  exact ⟨fun ⟨⟨_, _⟩, ⟨ha, hb⟩, h⟩ ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ Or.inl ⟨ha, hb⟩)
    (fun ⟨rfl, rfl⟩ ↦ Or.inr ⟨hb, ha⟩),
    fun h ↦ h.elim (fun ⟨hi, hj⟩ ↦ ⟨(i, j), ⟨hi, hj⟩, Or.inl ⟨rfl, rfl⟩⟩)
      (fun ⟨hi, hj⟩ ↦ ⟨(j, i), ⟨hj, hi⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩

private lemma card_crossSym2Pairs {n : ℕ} {A B : Finset (Fin (2 * n))} (hAB : Disjoint A B) :
    (crossSym2Pairs A B).card = A.card * B.card := by
  rw [crossSym2Pairs, Finset.card_image_of_injOn, Finset.card_product]
  intro p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exact False.elim (Finset.disjoint_left.mp hAB hp₁.1 (h1 ▸ hp₂.2))

private lemma disjoint_crossSym2Pairs {n : ℕ} {A₁ B₁ A₂ B₂ : Finset (Fin (2 * n))}
    (hdisj : Disjoint (A₁ ∪ B₁) (A₂ ∪ B₂)) :
    Disjoint (crossSym2Pairs A₁ B₁) (crossSym2Pairs A₂ B₂) := by
  rw [Finset.disjoint_left]; intro e he₁ he₂
  induction e using Sym2.ind with | _ i j =>
  rw [mem_crossSym2Pairs_mk] at he₁ he₂
  exact Finset.disjoint_left.mp hdisj
    (he₁.elim (fun h ↦ Finset.mem_union_left _ h.1) (fun h ↦ Finset.mem_union_right _ h.1))
    (he₂.elim (fun h ↦ Finset.mem_union_left _ h.1) (fun h ↦ Finset.mem_union_right _ h.1))

private lemma pbmBetweenPairs_mk_eq_crossSym2Pairs {n : ℕ} (θ' : BalancedBisectionVec n) :
    pbmBetweenPairs (⟦θ'⟧ : BisectionClass n) =
      crossSym2Pairs θ'.classZeroFinset θ'.classOneFinset := by
  ext e; induction e using Sym2.ind with | _ i j =>
  simp only [mem_pbmBetweenPairs_iff, mem_crossSym2Pairs_mk, Sym2.mk_isDiag_iff,
    pbmSameClassSym2_mk, decide_eq_false_iff_not, BisectionClass.sameClass_mk,
    BalancedBisectionVec.mem_classZeroFinset_iff, BalancedBisectionVec.mem_classOneFinset_iff]
  by_cases hij : i = j
  · subst hij; simp
  · cases θ' i <;> cases θ' j <;> simp [hij]

/-- Exact count of non-diagonal between-class vertex pairs: `n ^ 2`. -/
@[simp] theorem card_pbmBetweenPairs {n : ℕ} (θ : BisectionClass n) :
    (pbmBetweenPairs θ).card = n ^ 2 := by
  induction θ using BisectionClass.ind with | _ θ' =>
  rw [pbmBetweenPairs_mk_eq_crossSym2Pairs,
    card_crossSym2Pairs θ'.disjoint_classZeroFinset_classOneFinset,
    θ'.card_classZeroFinset, θ'.card_classOneFinset, sq]

/-- Exact count of non-diagonal within-class vertex pairs: `n * (n - 1)`. -/
@[simp] theorem card_pbmWithinPairs {n : ℕ} (θ : BisectionClass n) :
    (pbmWithinPairs θ).card = n * (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pbmWithinPairs]
  · have hunion := congrArg Finset.card (pbmWithinPairs_union_pbmBetweenPairs θ)
    rw [Finset.card_union_of_disjoint (disjoint_pbmWithinPairs_pbmBetweenPairs θ),
      card_pbmBetweenPairs, SimpleGraph.card_nonDiagSym2Finset, Fintype.card_fin,
      Nat.choose_two_right] at hunion
    have h2 : 2 * ((2 * n) * (2 * n - 1) / 2) = (2 * n) * (2 * n - 1) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_left (even_two_mul n).two_dvd _)
    have hmul : 2 * (pbmWithinPairs θ).card + 2 * n ^ 2 = (2 * n) * (2 * n - 1) := by omega
    have hsub : (2 * n) * (2 * n - 1) = 2 * (n * (n - 1)) + 2 * n ^ 2 := by
      cases n with
      | zero => omega
      | succ m =>
        have hodd : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [Nat.succ_sub_one, hodd]; ring
    omega

private lemma pbmSwitchedWithinPairs_mk_eq {n : ℕ} (θ₀' θ' : BalancedBisectionVec n) :
    pbmSwitchedWithinPairs (⟦θ₀'⟧ : BisectionClass n) ⟦θ'⟧ =
      crossSym2Pairs (θ₀'.classZeroFinset \ θ'.classZeroFinset)
        (θ₀'.classZeroFinset ∩ θ'.classZeroFinset) ∪
      crossSym2Pairs (θ₀'.classOneFinset \ θ'.classOneFinset)
        (θ₀'.classOneFinset ∩ θ'.classOneFinset) := by
  ext e; induction e using Sym2.ind with | _ i j =>
  simp only [pbmSwitchedWithinPairs, Finset.mem_inter, Finset.mem_union, mem_pbmWithinPairs_iff,
    mem_pbmBetweenPairs_iff, mem_crossSym2Pairs_mk, Sym2.mk_isDiag_iff, pbmSameClassSym2_mk,
    decide_eq_true_eq, decide_eq_false_iff_not, BisectionClass.sameClass_mk, Finset.mem_sdiff,
    BalancedBisectionVec.mem_classZeroFinset_iff, BalancedBisectionVec.mem_classOneFinset_iff]
  by_cases hij : i = j
  · subst hij; cases θ₀' i <;> cases θ' i <;> simp
  · cases θ₀' i <;> cases θ₀' j <;> cases θ' i <;> cases θ' j <;> simp [hij]

private lemma pbmSwitchedBetweenPairs_mk_eq {n : ℕ} (θ₀' θ' : BalancedBisectionVec n) :
    pbmSwitchedBetweenPairs (⟦θ₀'⟧ : BisectionClass n) ⟦θ'⟧ =
      crossSym2Pairs (θ₀'.classZeroFinset \ θ'.classZeroFinset)
        (θ₀'.classOneFinset ∩ θ'.classOneFinset) ∪
      crossSym2Pairs (θ₀'.classZeroFinset ∩ θ'.classZeroFinset)
        (θ₀'.classOneFinset \ θ'.classOneFinset) := by
  ext e; induction e using Sym2.ind with | _ i j =>
  simp only [pbmSwitchedBetweenPairs, Finset.mem_inter, Finset.mem_union, mem_pbmWithinPairs_iff,
    mem_pbmBetweenPairs_iff, mem_crossSym2Pairs_mk, Sym2.mk_isDiag_iff, pbmSameClassSym2_mk,
    decide_eq_true_eq, decide_eq_false_iff_not, BisectionClass.sameClass_mk, Finset.mem_sdiff,
    BalancedBisectionVec.mem_classZeroFinset_iff, BalancedBisectionVec.mem_classOneFinset_iff]
  by_cases hij : i = j
  · subst hij; cases θ₀' i <;> cases θ' i <;> simp
  · cases θ₀' i <;> cases θ₀' j <;> cases θ' i <;> cases θ' j <;> simp [hij]

/-- Exact count of within-to-between switched vertex pairs: `2 * k * (n - k)`. -/
@[simp] theorem card_pbmSwitchedWithinPairs {n : ℕ} (θ₀ θ : BisectionClass n) :
    (pbmSwitchedWithinPairs θ₀ θ).card = 2 * bisectionDist θ₀ θ * (n - bisectionDist θ₀ θ) := by
  induction θ₀ using BisectionClass.ind with | _ θ₀' =>
  obtain ⟨θ', rfl, hr⟩ := exists_rep_pairExchangeVecDist_eq θ₀' θ
  have hd0 : Disjoint (θ₀'.classZeroFinset \ θ'.classZeroFinset)
      (θ₀'.classZeroFinset ∩ θ'.classZeroFinset) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd1 : Disjoint (θ₀'.classOneFinset \ θ'.classOneFinset)
      (θ₀'.classOneFinset ∩ θ'.classOneFinset) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdisj : Disjoint (crossSym2Pairs (θ₀'.classZeroFinset \ θ'.classZeroFinset)
        (θ₀'.classZeroFinset ∩ θ'.classZeroFinset))
      (crossSym2Pairs (θ₀'.classOneFinset \ θ'.classOneFinset)
        (θ₀'.classOneFinset ∩ θ'.classOneFinset)) := by
    refine disjoint_crossSym2Pairs (Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_)
    exact Finset.disjoint_left.mp θ₀'.disjoint_classZeroFinset_classOneFinset
      ((Finset.mem_union.mp h1).elim
        (fun h ↦ (Finset.mem_sdiff.mp h).1) (fun h ↦ (Finset.mem_inter.mp h).1))
      ((Finset.mem_union.mp h2).elim
        (fun h ↦ (Finset.mem_sdiff.mp h).1) (fun h ↦ (Finset.mem_inter.mp h).1))
  rw [pbmSwitchedWithinPairs_mk_eq, Finset.card_union_of_disjoint hdisj,
    card_crossSym2Pairs hd0, card_crossSym2Pairs hd1, ← pairExchangeVecDist_def,
    card_inter_classZeroFinset, card_sdiff_classOneFinset, card_inter_classOneFinset, ← hr]
  ring

/-- Exact count of between-to-within switched vertex pairs: `2 * k * (n - k)`. -/
@[simp] theorem card_pbmSwitchedBetweenPairs {n : ℕ} (θ₀ θ : BisectionClass n) :
    (pbmSwitchedBetweenPairs θ₀ θ).card = 2 * bisectionDist θ₀ θ * (n - bisectionDist θ₀ θ) := by
  induction θ₀ using BisectionClass.ind with | _ θ₀' =>
  obtain ⟨θ', rfl, hr⟩ := exists_rep_pairExchangeVecDist_eq θ₀' θ
  have hd0 : Disjoint (θ₀'.classZeroFinset \ θ'.classZeroFinset)
      (θ₀'.classOneFinset ∩ θ'.classOneFinset) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.disjoint_left.mp θ₀'.disjoint_classZeroFinset_classOneFinset
        (Finset.mem_sdiff.mp h1).1 (Finset.mem_inter.mp h2).1
  have hd1 : Disjoint (θ₀'.classZeroFinset ∩ θ'.classZeroFinset)
      (θ₀'.classOneFinset \ θ'.classOneFinset) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.disjoint_left.mp θ₀'.disjoint_classZeroFinset_classOneFinset
        (Finset.mem_inter.mp h1).1 (Finset.mem_sdiff.mp h2).1
  have hdisj : Disjoint (crossSym2Pairs (θ₀'.classZeroFinset \ θ'.classZeroFinset)
        (θ₀'.classOneFinset ∩ θ'.classOneFinset))
      (crossSym2Pairs (θ₀'.classZeroFinset ∩ θ'.classZeroFinset)
        (θ₀'.classOneFinset \ θ'.classOneFinset)) := by
    refine disjoint_crossSym2Pairs (Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_)
    have h01 := Finset.disjoint_left.mp θ₀'.disjoint_classZeroFinset_classOneFinset
    rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
    · exact (Finset.mem_sdiff.mp h1a).2 (Finset.mem_inter.mp h2a).2
    · exact h01 (Finset.mem_sdiff.mp h1a).1 (Finset.mem_sdiff.mp h2b).1
    · exact h01 (Finset.mem_inter.mp h2a).1 (Finset.mem_inter.mp h1b).1
    · exact (Finset.mem_sdiff.mp h2b).2 (Finset.mem_inter.mp h1b).2
  rw [pbmSwitchedBetweenPairs_mk_eq, Finset.card_union_of_disjoint hdisj,
    card_crossSym2Pairs hd0, card_crossSym2Pairs hd1, ← pairExchangeVecDist_def,
    card_inter_classZeroFinset, card_sdiff_classOneFinset, card_inter_classOneFinset, ← hr]
  ring

/-- Number of within-community edges $S_n(\theta_0)$ of `G` under `θ₀`. -/
noncomputable def pbmWithinEdges {n : ℕ} (θ₀ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : ℕ :=
  (G.edgeSet ∩ (pbmWithinPairs θ₀ : Set (Sym2 (Fin (2 * n))))).ncard

/-- Number of between-community edges $T_n(\theta_0)$ of `G` under `θ₀`. -/
noncomputable def pbmBetweenEdges {n : ℕ} (θ₀ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : ℕ :=
  (G.edgeSet ∩ (pbmBetweenPairs θ₀ : Set (Sym2 (Fin (2 * n))))).ncard

/-- Number of edges of `G` within-community under `θ₀` and between-community under `θ`. -/
noncomputable def pbmSwitchedWithinEdges {n : ℕ} (θ₀ θ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : ℕ :=
  (G.edgeSet ∩ (pbmSwitchedWithinPairs θ₀ θ : Set (Sym2 (Fin (2 * n))))).ncard

/-- Number of edges of `G` between-community under `θ₀` and within-community under `θ`. -/
noncomputable def pbmSwitchedBetweenEdges {n : ℕ} (θ₀ θ : BisectionClass n)
    (G : SimpleGraph (Fin (2 * n))) : ℕ :=
  (G.edgeSet ∩ (pbmSwitchedBetweenPairs θ₀ θ : Set (Sym2 (Fin (2 * n))))).ncard

private lemma ncard_edgeSet_inter_eq_sum_ite {n : ℕ} (S : Finset (Sym2 (Fin (2 * n))))
    (G : SimpleGraph (Fin (2 * n))) :
    ((G.edgeSet ∩ (S : Set (Sym2 (Fin (2 * n))))).ncard : ℝ) =
      ∑ e ∈ S, @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (1 : ℝ) 0 := by
  classical
  have hinter : G.edgeSet ∩ (S : Set (Sym2 (Fin (2 * n)))) =
      ((S.filter (· ∈ G.edgeSet) : Finset (Sym2 (Fin (2 * n)))) : Set (Sym2 (Fin (2 * n)))) := by
    ext e; simp [and_comm]
  rw [hinter, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- Exact likelihood ratio formula (Section 2.3, Eq. (10)):
$\frac{p_{\theta, n}(G)}{p_{\theta_0, n}(G)} = \exp(\lambda(p, q)(S_n(\theta) - T_n(\theta)))$. -/
theorem pbmLikelihood_div_eq_exp {n : ℕ} {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (θ₀ θ : BisectionClass n) (G : SimpleGraph (Fin (2 * n))) :
    pbmLikelihood p q θ G / pbmLikelihood p q θ₀ G =
      Real.exp (pbmLogOdds p q *
        ((pbmSwitchedWithinEdges θ₀ θ G : ℝ) - (pbmSwitchedBetweenEdges θ₀ θ G : ℝ))) := by
  classical
  have hp1' : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  rw [pbmLikelihood_def, pbmLikelihood_def, SimpleGraph.inhomogeneousWeight_def,
    SimpleGraph.inhomogeneousWeight_def, ← Finset.prod_div_distrib]
  set r₀ := Real.exp (pbmLogOdds p q)
  have hr₀_eq : r₀ = ((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ))) :=
    exp_pbmLogOdds hp0 hp1 hq0 hq1
  have hterm : ∀ e ∈ SimpleGraph.nonDiagSym2Finset (Fin (2 * n)),
      ((if e ∈ G.edgeSet then (pbmEdgeProb p q θ e : ℝ) else 1 - (pbmEdgeProb p q θ e : ℝ)) /
        if e ∈ G.edgeSet then (pbmEdgeProb p q θ₀ e : ℝ) else 1 - (pbmEdgeProb p q θ₀ e : ℝ)) =
      (if e ∈ pbmSwitchedWithinPairs θ₀ θ then
          ((1 - (q : ℝ)) / (1 - (p : ℝ))) * (if e ∈ G.edgeSet then r₀ else 1)
        else if e ∈ pbmSwitchedBetweenPairs θ₀ θ then
          ((1 - (p : ℝ)) / (1 - (q : ℝ))) * (if e ∈ G.edgeSet then r₀⁻¹ else 1)
        else 1) := by
    intro e he; induction e using Sym2.ind with | _ i j =>
    have hnd : ¬ (s(i, j)).IsDiag := SimpleGraph.mem_nonDiagSym2Finset_iff.mp he
    simp only [pbmSwitchedWithinPairs, pbmSwitchedBetweenPairs, Finset.mem_inter,
      mem_pbmWithinPairs_iff, mem_pbmBetweenPairs_iff, pbmSameClassSym2_mk, hnd,
      decide_eq_true_eq, decide_eq_false_iff_not, pbmEdgeProb_mk]
    by_cases h0 : θ₀.SameClass i j <;> by_cases h1 : θ.SameClass i j <;>
      by_cases heG : s(i, j) ∈ G.edgeSet <;>
      simp only [h0, h1, heG, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_false, and_true,
        hr₀_eq]
    all_goals field_simp [hp0.ne', hp1'.ne', hq0.ne', hq1'.ne']
  rw [Finset.prod_congr rfl hterm]
  have hdisj_sw : Disjoint (pbmSwitchedWithinPairs θ₀ θ) (pbmSwitchedBetweenPairs θ₀ θ) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.disjoint_left.mp (disjoint_pbmWithinPairs_pbmBetweenPairs θ₀)
        (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
  have hsub_sw : pbmSwitchedWithinPairs θ₀ θ ∪ pbmSwitchedBetweenPairs θ₀ θ ⊆
      SimpleGraph.nonDiagSym2Finset (Fin (2 * n)) :=
    Finset.union_subset ((Finset.inter_subset_left).trans (pbmWithinPairs_subset_nonDiag θ₀))
      ((Finset.inter_subset_left).trans (pbmBetweenPairs_subset_nonDiag θ₀))
  rw [← Finset.prod_subset hsub_sw]
  · rw [Finset.prod_union hdisj_sw]
    have hprod_w : (∏ e ∈ pbmSwitchedWithinPairs θ₀ θ,
        if e ∈ pbmSwitchedWithinPairs θ₀ θ then
          ((1 - (q : ℝ)) / (1 - (p : ℝ))) * (if e ∈ G.edgeSet then r₀ else 1)
        else if e ∈ pbmSwitchedBetweenPairs θ₀ θ then
          ((1 - (p : ℝ)) / (1 - (q : ℝ))) * (if e ∈ G.edgeSet then r₀⁻¹ else 1)
        else 1) =
        ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (pbmSwitchedWithinPairs θ₀ θ).card *
          r₀ ^ pbmSwitchedWithinEdges θ₀ θ G := by
      rw [Finset.prod_congr rfl (fun _ he ↦ ite_eq_left he), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2; rw [pbmSwitchedWithinEdges, ← Set.ncard_coe_finset]; congr 1; ext e; simp [and_comm]
    have hprod_b : (∏ e ∈ pbmSwitchedBetweenPairs θ₀ θ,
        if e ∈ pbmSwitchedWithinPairs θ₀ θ then
          ((1 - (q : ℝ)) / (1 - (p : ℝ))) * (if e ∈ G.edgeSet then r₀ else 1)
        else if e ∈ pbmSwitchedBetweenPairs θ₀ θ then
          ((1 - (p : ℝ)) / (1 - (q : ℝ))) * (if e ∈ G.edgeSet then r₀⁻¹ else 1)
        else 1) =
        ((1 - (p : ℝ)) / (1 - (q : ℝ))) ^ (pbmSwitchedBetweenPairs θ₀ θ).card *
          (r₀⁻¹) ^ pbmSwitchedBetweenEdges θ₀ θ G := by
      rw [Finset.prod_congr rfl (fun _ he ↦ by
          rw [ite_eq_right (Finset.disjoint_right.mp hdisj_sw he), ite_eq_left he]),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
      congr 2; rw [pbmSwitchedBetweenEdges, ← Set.ncard_coe_finset]; congr 1; ext e; simp [and_comm]
    rw [hprod_w, hprod_b, card_pbmSwitchedWithinPairs, card_pbmSwitchedBetweenPairs]
    set m := 2 * bisectionDist θ₀ θ * (n - bisectionDist θ₀ θ)
    have hcancel : ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ m *
        ((1 - (p : ℝ)) / (1 - (q : ℝ))) ^ m = 1 := by
      rw [← mul_pow]; field_simp [hp1'.ne', hq1'.ne']; simp
    calc (((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ m * r₀ ^ pbmSwitchedWithinEdges θ₀ θ G) *
          (((1 - (p : ℝ)) / (1 - (q : ℝ))) ^ m * (r₀⁻¹) ^ pbmSwitchedBetweenEdges θ₀ θ G)
      _ = (((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ m * ((1 - (p : ℝ)) / (1 - (q : ℝ))) ^ m) *
          (r₀ ^ pbmSwitchedWithinEdges θ₀ θ G * (r₀⁻¹) ^ pbmSwitchedBetweenEdges θ₀ θ G) := by ring
      _ = Real.exp (pbmLogOdds p q *
          ((pbmSwitchedWithinEdges θ₀ θ G : ℝ) - (pbmSwitchedBetweenEdges θ₀ θ G : ℝ))) := by
        rw [hcancel, one_mul]; dsimp only [r₀]
        rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  · intro e _ henot
    rw [ite_eq_right (fun h ↦ henot (Finset.mem_union_left _ h)),
      ite_eq_right (fun h ↦ henot (Finset.mem_union_right _ h))]

private def permActVec {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (θ' : BalancedBisectionVec n) :
    BalancedBisectionVec n where
  toFun i := θ' (σ.symm i)
  card_false_eq := by
    have hmap : Finset.univ.filter (fun i : Fin (2 * n) ↦ θ' (σ.symm i) = false) =
        θ'.classZeroFinset.map σ.toEmbedding := by
      ext i; simp [BalancedBisectionVec.mem_classZeroFinset_iff]
    rw [hmap, Finset.card_map, θ'.card_classZeroFinset]

private lemma permActVec_neg {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (θ' : BalancedBisectionVec n) :
    permActVec σ θ'.neg = (permActVec σ θ').neg := by ext i; rfl

private lemma pairExchangeVecDist_permActVec {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (θ₁' θ₂' : BalancedBisectionVec n) :
    pairExchangeVecDist (permActVec σ θ₁') (permActVec σ θ₂') = pairExchangeVecDist θ₁' θ₂' := by
  have hmap : (permActVec σ θ₁').classZeroFinset \ (permActVec σ θ₂').classZeroFinset =
      (θ₁'.classZeroFinset \ θ₂'.classZeroFinset).map σ.toEmbedding := by
    ext i; simp [permActVec, BalancedBisectionVec.mem_classZeroFinset_iff]
  rw [pairExchangeVecDist_def, hmap, Finset.card_map, ← pairExchangeVecDist_def]

private def permActClass {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    BisectionClass n ≃ BisectionClass n where
  toFun θ := Quotient.liftOn θ (fun θ' ↦ (⟦permActVec σ θ'⟧ : BisectionClass n)) fun _ _ h ↦ by
    rcases h with rfl | rfl; exacts [rfl, by rw [permActVec_neg, BisectionClass.mk_neg]]
  invFun θ := Quotient.liftOn θ (fun θ' ↦ (⟦permActVec σ.symm θ'⟧ : BisectionClass n))
    fun _ _ h ↦ by
      rcases h with rfl | rfl; exacts [rfl, by rw [permActVec_neg, BisectionClass.mk_neg]]
  left_inv θ := by
    induction θ using BisectionClass.ind with | _ θ' =>
    exact congrArg (Quotient.mk (bisectionSetoid n)) (by ext i; simp [permActVec])
  right_inv θ := by
    induction θ using BisectionClass.ind with | _ θ' =>
    exact congrArg (Quotient.mk (bisectionSetoid n)) (by ext i; simp [permActVec])

private lemma bisectionDist_permActClass {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (θ₁ θ₂ : BisectionClass n) :
    bisectionDist (permActClass σ θ₁) (permActClass σ θ₂) = bisectionDist θ₁ θ₂ := by
  induction θ₁ using BisectionClass.ind with | _ θ₁' =>
  induction θ₂ using BisectionClass.ind with | _ θ₂' =>
  change min (pairExchangeVecDist (permActVec σ θ₁') (permActVec σ θ₂'))
    (pairExchangeVecDist (permActVec σ θ₁') (permActVec σ θ₂').neg) =
    min (pairExchangeVecDist θ₁' θ₂') (pairExchangeVecDist θ₁' θ₂'.neg)
  rw [← permActVec_neg, pairExchangeVecDist_permActVec, pairExchangeVecDist_permActVec]

private lemma pbmSameClassSym2_permActClass_map {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (θ : BisectionClass n) (e : Sym2 (Fin (2 * n))) :
    pbmSameClassSym2 (permActClass σ θ) (Sym2.map σ e) = pbmSameClassSym2 θ e := by
  induction θ using BisectionClass.ind with | _ θ' =>
  induction e using Sym2.ind with | _ i j => simp [permActClass, permActVec]

private lemma exists_perm_align {n : ℕ} (θ₀' : BalancedBisectionVec n)
    {a₁ b₁ a₂ b₂ : Fin (2 * n)} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (ha : θ₀' a₁ = θ₀' a₂) (hb : θ₀' b₁ = θ₀' b₂) :
    ∃ τ : Equiv.Perm (Fin (2 * n)), (∀ x, θ₀' (τ x) = θ₀' x) ∧ τ a₁ = a₂ ∧ τ b₁ = b₂ := by
  let τ₁ := Equiv.swap a₁ a₂
  have hτ₁ : ∀ x, θ₀' (τ₁ x) = θ₀' x := fun x ↦ by
    dsimp only [τ₁]; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all
  let b₁' := τ₁ b₁
  have hb₁'a₂ : b₁' ≠ a₂ := fun h ↦
    hab₁ (τ₁.injective (h.trans (Equiv.swap_apply_left a₁ a₂).symm)).symm
  let τ₂ := Equiv.swap b₁' b₂
  have hτ₂ : ∀ x, θ₀' (τ₂ x) = θ₀' x := fun x ↦ by
    have hb₁' : θ₀' b₁' = θ₀' b₂ := (hτ₁ b₁).trans hb
    dsimp only [τ₂]; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all
  exact ⟨τ₁.trans τ₂, fun x ↦ (hτ₂ (τ₁ x)).trans (hτ₁ x),
    by simp [τ₁, τ₂, Equiv.swap_apply_of_ne_of_ne hb₁'a₂.symm hab₂], by simp [τ₂, b₁']⟩

private lemma permActClass_mk_of_fix {n : ℕ} (σ : Equiv.Perm (Fin (2 * n)))
    (θ₀' : BalancedBisectionVec n) (hσθ : ∀ x, θ₀' (σ x) = θ₀' x) :
    permActClass σ (⟦θ₀'⟧ : BisectionClass n) = ⟦θ₀'⟧ :=
  congrArg (Quotient.mk (bisectionSetoid n)) (by
    ext x; change θ₀' (σ.symm x) = θ₀' x
    exact (hσθ (σ.symm x)).symm.trans (congrArg θ₀' (σ.apply_symm_apply x)))

private lemma exists_perm_fix_within {n : ℕ} (θ₀ : BisectionClass n)
    {e₁ e₂ : Sym2 (Fin (2 * n))} (he₁ : e₁ ∈ pbmWithinPairs θ₀) (he₂ : e₂ ∈ pbmWithinPairs θ₀) :
    ∃ σ : Equiv.Perm (Fin (2 * n)), permActClass σ θ₀ = θ₀ ∧ Sym2.map σ e₁ = e₂ := by
  induction θ₀ using BisectionClass.ind with | _ θ₀' =>
  induction e₁ using Sym2.ind with | _ i₁ j₁ =>
  induction e₂ using Sym2.ind with | _ i₂ j₂ =>
  rw [mem_pbmWithinPairs_iff, Sym2.mk_isDiag_iff, pbmSameClassSym2_mk,
    decide_eq_true_eq, BisectionClass.sameClass_mk] at he₁ he₂
  by_cases hsame : θ₀' i₁ = θ₀' i₂
  · obtain ⟨σ, hσθ, hi, hj⟩ := exists_perm_align θ₀' he₁.1 he₂.1 hsame
      (he₁.2.symm.trans (hsame.trans he₂.2))
    exact ⟨σ, permActClass_mk_of_fix σ θ₀' hσθ, by simp [hi, hj]⟩
  · let e01 : θ₀'.classZeroFinset ≃ θ₀'.classOneFinset :=
      (θ₀'.classZeroFinset.equivFin.trans (Fin.castOrderIso
        (θ₀'.card_classZeroFinset.trans θ₀'.card_classOneFinset.symm)).toEquiv).trans
        θ₀'.classOneFinset.equivFin.symm
    have hnot0 : ∀ x (hx : x ∈ θ₀'.classZeroFinset),
        (e01 ⟨x, hx⟩).1 ∉ θ₀'.classZeroFinset := fun x hx ↦
      Finset.disjoint_right.mp θ₀'.disjoint_classZeroFinset_classOneFinset (e01 ⟨x, hx⟩).2
    have hmem0 : ∀ x (hx : x ∉ θ₀'.classZeroFinset),
        (e01.symm ⟨x, by simpa using hx⟩).1 ∈ θ₀'.classZeroFinset :=
      fun x hx ↦ (e01.symm ⟨x, by simpa using hx⟩).2
    let f₀ : Fin (2 * n) → Fin (2 * n) := fun x ↦
      if hx : x ∈ θ₀'.classZeroFinset then (e01 ⟨x, hx⟩).1
      else (e01.symm ⟨x, by simpa using hx⟩).1
    have hf₀_inv : ∀ x, f₀ (f₀ x) = x := fun x ↦ by
      by_cases hx : x ∈ θ₀'.classZeroFinset
      · have h1 : f₀ x = (e01 ⟨x, hx⟩).1 := by simp only [f₀, hx, ↓reduceDIte]
        have hnot := hnot0 x hx
        rw [h1]; simp only [f₀, hnot, ↓reduceDIte]
        exact congrArg Subtype.val (e01.symm_apply_apply ⟨x, hx⟩)
      · have h1 : f₀ x = (e01.symm ⟨x, by simpa using hx⟩).1 := by simp only [f₀, hx, ↓reduceDIte]
        have hmem := hmem0 x hx
        rw [h1]; simp only [f₀, hmem, ↓reduceDIte]
        exact congrArg Subtype.val (e01.apply_symm_apply ⟨x, by simpa using hx⟩)
    let τ₀ : Equiv.Perm (Fin (2 * n)) :=
      { toFun := f₀, invFun := f₀, left_inv := hf₀_inv, right_inv := hf₀_inv }
    have hτ₀_neg : ∀ x, θ₀' (τ₀ x) = !(θ₀' x) := fun x ↦ by
      change θ₀' (f₀ x) = !(θ₀' x); by_cases hx : x ∈ θ₀'.classZeroFinset
      · simp only [f₀, hx, ↓reduceDIte]
        rw [BalancedBisectionVec.mem_classOneFinset_iff.mp (e01 ⟨x, hx⟩).2,
          BalancedBisectionVec.mem_classZeroFinset_iff.mp hx]; rfl
      · simp only [f₀, hx, ↓reduceDIte]
        rw [BalancedBisectionVec.mem_classZeroFinset_iff.mp (hmem0 x hx)]
        rw [BalancedBisectionVec.mem_classZeroFinset_iff] at hx
        cases h : θ₀' x with | false => exact absurd h hx | true => rfl
    have halign_i : θ₀' (τ₀ i₁) = θ₀' i₂ := by
      rw [hτ₀_neg]; cases h1 : θ₀' i₁ <;> cases h2 : θ₀' i₂ <;> simp_all
    have halign_j : θ₀' (τ₀ j₁) = θ₀' j₂ := by
      rw [hτ₀_neg, ← he₁.2, ← he₂.2]; cases h1 : θ₀' i₁ <;> cases h2 : θ₀' i₂ <;> simp_all
    obtain ⟨σ', hσ'θ, hi, hj⟩ := exists_perm_align θ₀'
      (fun h ↦ he₁.1 (τ₀.injective h)) he₂.1 halign_i halign_j
    refine ⟨τ₀.trans σ', ?_, by simp [hi, hj]⟩
    have hvec : permActVec (τ₀.trans σ') θ₀' = θ₀'.neg := by
      ext x; change θ₀' (τ₀.symm (σ'.symm x)) = !(θ₀' x)
      have h1 : θ₀' (σ'.symm x) = θ₀' x :=
        (hσ'θ (σ'.symm x)).symm.trans (congrArg θ₀' (σ'.apply_symm_apply x))
      have h2 := hτ₀_neg (τ₀.symm (σ'.symm x))
      rw [τ₀.apply_symm_apply, h1] at h2
      cases h3 : θ₀' (τ₀.symm (σ'.symm x)) <;> cases h4 : θ₀' x <;> simp_all
    change (⟦permActVec (τ₀.trans σ') θ₀'⟧ : BisectionClass n) = ⟦θ₀'⟧
    rw [hvec, BisectionClass.mk_neg]

private lemma exists_perm_fix_between {n : ℕ} (θ₀ : BisectionClass n)
    {e₁ e₂ : Sym2 (Fin (2 * n))} (he₁ : e₁ ∈ pbmBetweenPairs θ₀) (he₂ : e₂ ∈ pbmBetweenPairs θ₀) :
    ∃ σ : Equiv.Perm (Fin (2 * n)), permActClass σ θ₀ = θ₀ ∧ Sym2.map σ e₁ = e₂ := by
  induction θ₀ using BisectionClass.ind with | _ θ₀' =>
  induction e₁ using Sym2.ind with | _ i₁ j₁ =>
  induction e₂ using Sym2.ind with | _ i₂ j₂ =>
  rw [mem_pbmBetweenPairs_iff, Sym2.mk_isDiag_iff, pbmSameClassSym2_mk,
    decide_eq_false_iff_not, BisectionClass.sameClass_mk] at he₁ he₂
  by_cases hsame : θ₀' i₁ = θ₀' i₂
  · have hjb : θ₀' j₁ = θ₀' j₂ := by
      cases h1 : θ₀' i₁ <;> cases h2 : θ₀' j₁ <;> cases h3 : θ₀' i₂ <;> cases h4 : θ₀' j₂ <;>
        simp_all
    obtain ⟨σ, hσθ, hi, hj⟩ := exists_perm_align θ₀' he₁.1 he₂.1 hsame hjb
    exact ⟨σ, permActClass_mk_of_fix σ θ₀' hσθ, by simp [hi, hj]⟩
  · have hja : θ₀' j₁ = θ₀' i₂ := by
      cases h1 : θ₀' i₁ <;> cases h2 : θ₀' j₁ <;> cases h3 : θ₀' i₂ <;> simp_all
    have hib : θ₀' i₁ = θ₀' j₂ := by
      cases h1 : θ₀' i₁ <;> cases h2 : θ₀' j₁ <;> cases h3 : θ₀' i₂ <;> cases h4 : θ₀' j₂ <;>
        simp_all
    obtain ⟨σ, hσθ, hj, hi⟩ := exists_perm_align θ₀' (Ne.symm he₁.1) he₂.1 hja hib
    exact ⟨σ, permActClass_mk_of_fix σ θ₀' hσθ, by simp [hi, hj, Sym2.eq_swap]⟩

private lemma card_filter_bisectionShell_sameClass_const {n : ℕ} (θ₀ : BisectionClass n)
    (k : ℕ) (b : Bool) {e₁ e₂ : Sym2 (Fin (2 * n))}
    (σ : Equiv.Perm (Fin (2 * n))) (hσθ₀ : permActClass σ θ₀ = θ₀)
    (hσe : Sym2.map σ e₁ = e₂) :
    #((bisectionShell θ₀ k).filter (fun θ ↦ pbmSameClassSym2 θ e₁ = b)) =
      #((bisectionShell θ₀ k).filter (fun θ ↦ pbmSameClassSym2 θ e₂ = b)) := by
  refine Finset.card_nbij' (permActClass σ) (permActClass σ).symm
    (fun θ hθ ↦ ?_) (fun θ' hθ' ↦ ?_)
    (fun θ _ ↦ (permActClass σ).symm_apply_apply θ)
    (fun θ' _ ↦ (permActClass σ).apply_symm_apply θ')
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_bisectionShell_iff] at hθ ⊢
    exact ⟨by rw [← hσθ₀, bisectionDist_permActClass]; exact hθ.1,
      by rw [← hσe, pbmSameClassSym2_permActClass_map]; exact hθ.2⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_bisectionShell_iff] at hθ' ⊢
    have hinv : permActClass σ.symm θ₀ = θ₀ := Equiv.injective (permActClass σ) (by
      change permActClass σ ((permActClass σ).symm θ₀) = permActClass σ θ₀
      rw [(permActClass σ).apply_symm_apply, hσθ₀])
    have hmap := pbmSameClassSym2_permActClass_map σ ((permActClass σ).symm θ') e₁
    rw [(permActClass σ).apply_symm_apply, hσe] at hmap
    refine ⟨?_, by rw [← hmap]; exact hθ'.2⟩
    change bisectionDist (permActClass σ.symm θ') θ₀ = k
    rw [← hinv, bisectionDist_permActClass]; exact hθ'.1

private lemma sum_bisectionShell_inter_edgeSet_eq {n : ℕ} (θ₀ : BisectionClass n) (k : ℕ)
    (P₀ : Finset (Sym2 (Fin (2 * n)))) (Q : BisectionClass n → Finset (Sym2 (Fin (2 * n))))
    (hP₀_pos : 0 < P₀.card)
    (hcard_inter : ∀ θ ∈ bisectionShell θ₀ k, (P₀ ∩ Q θ).card = 2 * k * (n - k))
    (hkn : k ≤ n)
    (hconst : ∀ e₁ ∈ P₀, ∀ e₂ ∈ P₀,
      #((bisectionShell θ₀ k).filter (fun θ ↦ e₁ ∈ Q θ)) =
        #((bisectionShell θ₀ k).filter (fun θ ↦ e₂ ∈ Q θ)))
    (G : SimpleGraph (Fin (2 * n))) :
    ∑ θ ∈ bisectionShell θ₀ k,
        ((G.edgeSet ∩ ((P₀ ∩ Q θ : Finset (Sym2 (Fin (2 * n)))) :
          Set (Sym2 (Fin (2 * n))))).ncard : ℝ) =
      ((2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) / (P₀.card : ℝ)) *
        ((bisectionShell θ₀ k).card : ℝ) *
        ((G.edgeSet ∩ (P₀ : Set (Sym2 (Fin (2 * n))))).ncard : ℝ) := by
  have hsum_swap : ∀ f : Sym2 (Fin (2 * n)) → ℝ,
      ∑ θ ∈ bisectionShell θ₀ k, ∑ e ∈ P₀ ∩ Q θ, f e =
        ∑ e ∈ P₀, (#((bisectionShell θ₀ k).filter (fun θ ↦ e ∈ Q θ)) : ℝ) * f e := by
    intro f
    calc ∑ θ ∈ bisectionShell θ₀ k, ∑ e ∈ P₀ ∩ Q θ, f e
      _ = ∑ θ ∈ bisectionShell θ₀ k, ∑ e ∈ P₀, if e ∈ Q θ then f e else 0 := by
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        have hflt : P₀ ∩ Q θ = P₀.filter (fun e ↦ e ∈ Q θ) := by ext e; simp
        rw [hflt, Finset.sum_filter]
      _ = ∑ e ∈ P₀, ∑ θ ∈ bisectionShell θ₀ k, if e ∈ Q θ then f e else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ ↦ by
        simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hP₀_pos
  have hcount_lhs : ∑ θ ∈ bisectionShell θ₀ k, ∑ _e ∈ P₀ ∩ Q θ, (1 : ℝ) =
      ((bisectionShell θ₀ k).card : ℝ) * (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
    have hterm : ∀ θ ∈ bisectionShell θ₀ k, ∑ _e ∈ P₀ ∩ Q θ, (1 : ℝ) =
        2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := fun θ hθ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_inter θ hθ, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_sub hkn]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcount_rhs : ∑ θ ∈ bisectionShell θ₀ k, ∑ _e ∈ P₀ ∩ Q θ, (1 : ℝ) =
      (P₀.card : ℝ) * (#((bisectionShell θ₀ k).filter (fun θ ↦ e₀ ∈ Q θ)) : ℝ) := by
    rw [hsum_swap (fun _ ↦ (1 : ℝ))]
    have hterm : ∀ e ∈ P₀, (#((bisectionShell θ₀ k).filter (fun θ ↦ e ∈ Q θ)) : ℝ) * 1 =
        (#((bisectionShell θ₀ k).filter (fun θ ↦ e₀ ∈ Q θ)) : ℝ) := fun e he ↦ by
      rw [mul_one]; exact_mod_cast hconst e he e₀ he₀
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hP₀_ne : (P₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP₀_pos.ne'
  have hfiber : (#((bisectionShell θ₀ k).filter (fun θ ↦ e₀ ∈ Q θ)) : ℝ) =
      ((2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) / (P₀.card : ℝ)) * ((bisectionShell θ₀ k).card : ℝ) := by
    have hlin := hcount_rhs.symm.trans hcount_lhs
    field_simp [hP₀_ne]; linarith [hlin]
  simp_rw [ncard_edgeSet_inter_eq_sum_ite]
  rw [hsum_swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heq : (#((bisectionShell θ₀ k).filter (fun θ ↦ e ∈ Q θ)) : ℝ) =
      (#((bisectionShell θ₀ k).filter (fun θ ↦ e₀ ∈ Q θ)) : ℝ) := by
    exact_mod_cast hconst e he e₀ he₀
  rw [heq, hfiber]

/-- Shell-average symmetry identity for within-to-between switched edges (proof of Lemma 4.4):
$\sum_{\theta \in V_{n,k}(\theta_0)} S_n(\theta) =
\frac{2k(n - k)}{n(n - 1)} |V_{n,k}(\theta_0)| S_n(\theta_0)$. -/
theorem sum_bisectionShell_pbmSwitchedWithinEdges {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (θ₀ : BisectionClass n) (G : SimpleGraph (Fin (2 * n))) :
    ∑ θ ∈ bisectionShell θ₀ k, (pbmSwitchedWithinEdges θ₀ θ G : ℝ) =
      ((2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((bisectionShell θ₀ k).card : ℝ) * (pbmWithinEdges θ₀ G : ℝ) := by
  by_cases hkn : k ≤ n
  · have h := sum_bisectionShell_inter_edgeSet_eq θ₀ k (pbmWithinPairs θ₀) pbmBetweenPairs
      (by rw [card_pbmWithinPairs]
          exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (by omega : 1 < n)))
      (fun θ hθ ↦ by
        change (pbmSwitchedWithinPairs θ₀ θ).card = _
        rw [card_pbmSwitchedWithinPairs, bisectionDist_comm θ₀ θ, mem_bisectionShell_iff.mp hθ])
      hkn
      (fun e₁ he₁ e₂ he₂ ↦ by
        obtain ⟨σ, hσθ₀, hσe⟩ := exists_perm_fix_within θ₀ he₁ he₂
        have h1 := mem_pbmWithinPairs_iff.mp he₁
        have h2 := mem_pbmWithinPairs_iff.mp he₂
        have hc := card_filter_bisectionShell_sameClass_const θ₀ k false σ hσθ₀ hσe
        simpa only [mem_pbmBetweenPairs_iff, h1.1, h2.1, not_false_eq_true, true_and] using hc)
      G
    rw [card_pbmWithinPairs, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    exact h
  · have hlt : n / 2 < k := by omega
    simp [bisectionShell_eq_empty_of_div_two_lt hlt]

/-- Shell-average symmetry identity for between-to-within switched edges (proof of Lemma 4.4):
$\sum_{\theta \in V_{n,k}(\theta_0)} T_n(\theta) =
\frac{2k(n - k)}{n^2} |V_{n,k}(\theta_0)| T_n(\theta_0)$. -/
theorem sum_bisectionShell_pbmSwitchedBetweenEdges {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (θ₀ : BisectionClass n) (G : SimpleGraph (Fin (2 * n))) :
    ∑ θ ∈ bisectionShell θ₀ k, (pbmSwitchedBetweenEdges θ₀ θ G : ℝ) =
      ((2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) ^ 2)) *
        ((bisectionShell θ₀ k).card : ℝ) * (pbmBetweenEdges θ₀ G : ℝ) := by
  by_cases hkn : k ≤ n
  · have h := sum_bisectionShell_inter_edgeSet_eq θ₀ k (pbmBetweenPairs θ₀) pbmWithinPairs
      (by rw [card_pbmBetweenPairs]; positivity)
      (fun θ hθ ↦ by
        change (pbmSwitchedBetweenPairs θ₀ θ).card = _
        rw [card_pbmSwitchedBetweenPairs, bisectionDist_comm θ₀ θ, mem_bisectionShell_iff.mp hθ])
      hkn
      (fun e₁ he₁ e₂ he₂ ↦ by
        obtain ⟨σ, hσθ₀, hσe⟩ := exists_perm_fix_between θ₀ he₁ he₂
        have h1 := mem_pbmBetweenPairs_iff.mp he₁
        have h2 := mem_pbmBetweenPairs_iff.mp he₂
        have hc := card_filter_bisectionShell_sameClass_const θ₀ k true σ hσθ₀ hσe
        simpa only [mem_pbmWithinPairs_iff, h1.1, h2.1, not_false_eq_true, true_and] using hc)
      G
    rw [card_pbmBetweenPairs, Nat.cast_pow] at h
    exact h
  · have hlt : n / 2 < k := by omega
    simp [bisectionShell_eq_empty_of_div_two_lt hlt]

end EdgeStatisticsAndSymmetry

/-! ### 3. Radon–Nikodym lower bound via Jensen's inequality and Chebyshev moments -/

section RnDerivAndMoments

private lemma rnDeriv_pbmLocalPriorPredictive_eq_div {n : ℕ} {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (k₀ : ℕ) (θ₀ : BisectionClass n) (G : SimpleGraph (Fin (2 * n))) :
    ((pbmLocalPriorPredictive p q (bisectionBall θ₀ k₀)).rnDeriv (pbmMeasure p q θ₀) G).toReal =
      ((bisectionBall θ₀ k₀).card : ℝ)⁻¹ *
        ∑ θ ∈ bisectionBall θ₀ k₀, pbmLikelihood p q θ G / pbmLikelihood p q θ₀ G := by
  have hP_inst : IsProbabilityMeasure
      (pbmLocalPriorPredictive p q (bisectionBall θ₀ k₀ : Set (BisectionClass n))) :=
    isProbabilityMeasure_pbmLocalPriorPredictive
      (B := (bisectionBall θ₀ k₀ : Set (BisectionClass n))) p q
      ⟨θ₀, Finset.mem_coe.mpr (mem_bisectionBall_iff.mpr (by simp))⟩
  set P := pbmLocalPriorPredictive p q (bisectionBall θ₀ k₀ : Set (BisectionClass n))
  set Q := pbmMeasure p q θ₀
  have hQ_pos : 0 < pbmLikelihood p q θ₀ G := pbmLikelihood_pos hp0 hp1 hq0 hq1 θ₀ G
  have hac : P ≪ Q := fun A hA ↦ by
    have hemp : A = ∅ := Set.eq_empty_of_forall_notMem fun G' hG' ↦ by
      have h0 : Q {G'} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hG') hA
      rw [pbmMeasure_singleton, ENNReal.ofReal_eq_zero] at h0
      exact not_le.mpr (pbmLikelihood_pos hp0 hp1 hq0 hq1 θ₀ G') h0
    simp [hemp]
  have hsing := congrArg (fun μ : Measure (SimpleGraph (Fin (2 * n))) ↦ μ {G})
    (Measure.withDensity_rnDeriv_eq P Q hac)
  rw [withDensity_apply _ (measurableSet_singleton G), lintegral_singleton] at hsing
  have hreal_sing : P.real {G} = pbmLikelihood p q θ₀ G * (P.rnDeriv Q G).toReal := by
    have h1 := congrArg ENNReal.toReal hsing
    rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, pbmMeasure_real_singleton,
      mul_comm] at h1
    exact h1.symm
  have hP_real : P.real {G} =
      ((bisectionBall θ₀ k₀).card : ℝ)⁻¹ * ∑ θ ∈ bisectionBall θ₀ k₀, pbmLikelihood p q θ G := by
    dsimp only [P]
    rw [Measure.real, pbmLocalPriorPredictive_apply, pbmUniformPrior_apply_finset,
      ← lintegral_indicator (bisectionBall θ₀ k₀).measurableSet, lintegral_fintype]
    have ht : ∀ θ : BisectionClass n,
        ((bisectionBall θ₀ k₀ : Set (BisectionClass n)).indicator
          (fun θ' ↦ pbmMeasure p q θ' {G}) θ) * pbmUniformPrior n {θ} =
        if θ ∈ bisectionBall θ₀ k₀ then
          (Fintype.card (BisectionClass n) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (pbmLikelihood p q θ G)
        else 0 := fun θ ↦ by
      by_cases hθ : θ ∈ bisectionBall θ₀ k₀ <;>
        simp [hθ, pbmUniformPrior_singleton, pbmMeasure_singleton, mul_comm]
    simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.mul_sum]
    have hc_ne0 : (Fintype.card (BisectionClass n) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_bisectionClass_pos n).ne'
    have hc_ne_top : (Fintype.card (BisectionClass n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.inv_div (Or.inl hc_ne_top) (Or.inl hc_ne0), div_eq_mul_inv,
      mul_comm (Fintype.card (BisectionClass n) : ℝ≥0∞), mul_assoc,
      ← mul_assoc (Fintype.card (BisectionClass n) : ℝ≥0∞),
      ENNReal.mul_inv_cancel hc_ne0 hc_ne_top, one_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ pbmLikelihood_nonneg p q θ G),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun θ _ ↦ pbmLikelihood_nonneg p q θ G)]
  rw [hP_real, Finset.mul_sum, mul_comm (pbmLikelihood p q θ₀ G)] at hreal_sing
  rw [eq_div_of_mul_eq hQ_pos.ne' hreal_sing.symm, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ ↦ by ring

/-- Jensen Radon–Nikodym ratio lower bound (proof of Lemma 4.4):
$\frac{dP_n^{\Pi | B_n}}{dP_{\theta_0, n}}(G) \ge
\rho(p, q)^{\alpha_n(\theta_0, k_0) |\bar{S}_n(G) - \bar{T}_n(G)|}$. -/
theorem rnDeriv_pbmLocalPriorPredictive_ge {n : ℕ} (hn : 2 ≤ n) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (k₀ : ℕ) (θ₀ : BisectionClass n) (G : SimpleGraph (Fin (2 * n))) :
    (pbmContigBase p q) ^
        (pbmBallMeanExchange n k₀ θ₀ *
          |(pbmWithinEdges θ₀ G : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) -
            (pbmBetweenEdges θ₀ G : ℝ) / ((n : ℝ) ^ 2)|) ≤
      ((pbmLocalPriorPredictive p q (bisectionBall θ₀ k₀)).rnDeriv
        (pbmMeasure p q θ₀) G).toReal := by
  rw [rnDeriv_pbmLocalPriorPredictive_eq_div hp0 hp1 hq0 hq1 k₀ θ₀ G]
  simp_rw [pbmLikelihood_div_eq_exp hp0 hp1 hq0 hq1 θ₀ _ G]
  have hcard_pos : (0 : ℝ) < (bisectionBall θ₀ k₀).card :=
    Nat.cast_pos.mpr (bisectionBall_nonempty θ₀ k₀).card_pos
  have hjensen := convexOn_exp.map_sum_le
    (t := bisectionBall θ₀ k₀) (w := fun _ ↦ ((bisectionBall θ₀ k₀).card : ℝ)⁻¹)
    (p := fun θ ↦ pbmLogOdds p q *
      ((pbmSwitchedWithinEdges θ₀ θ G : ℝ) - (pbmSwitchedBetweenEdges θ₀ θ G : ℝ)))
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hdecomp : ∀ f : BisectionClass n → ℝ,
      ∑ θ ∈ bisectionBall θ₀ k₀, f θ =
        ∑ k ∈ Finset.Icc 0 k₀, ∑ θ ∈ bisectionShell θ₀ k, f θ := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun θ ↦ bisectionDist θ θ₀)
      (t := Finset.Icc 0 k₀)
      (fun θ hθ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, mem_bisectionBall_iff.mp hθ⟩)]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext θ; simp only [Finset.mem_filter, mem_bisectionBall_iff, mem_bisectionShell_iff,
      Finset.mem_Icc] at hk ⊢
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk.2, h⟩⟩
  have hexp_eval : (((bisectionBall θ₀ k₀).card : ℝ)⁻¹ * (pbmLogOdds p q *
        ∑ θ ∈ bisectionBall θ₀ k₀,
          ((pbmSwitchedWithinEdges θ₀ θ G : ℝ) - (pbmSwitchedBetweenEdges θ₀ θ G : ℝ)))) =
      pbmLogOdds p q * pbmBallMeanExchange n k₀ θ₀ *
        ((pbmWithinEdges θ₀ G : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) -
          (pbmBetweenEdges θ₀ G : ℝ) / ((n : ℝ) ^ 2)) := by
    rw [Finset.sum_sub_distrib, hdecomp, hdecomp]
    simp_rw [sum_bisectionShell_pbmSwitchedWithinEdges hn _ θ₀ G,
      sum_bisectionShell_pbmSwitchedBetweenEdges hn _ θ₀ G, div_mul_eq_mul_div,
      ← Finset.sum_div, ← Finset.sum_mul, pbmBallMeanExchange_def]
    have hsum_eq :
        (∑ k ∈ Finset.Icc 0 k₀,
          2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * ((bisectionShell θ₀ k).card : ℝ)) =
        ∑ k ∈ Finset.Icc 0 k₀,
          ((bisectionShell θ₀ k).card : ℝ) * (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]; ring
  rw [hexp_eval] at hjensen
  have hbase := pbmContigBase_mem_Ioc hp0 hp1 hq0 hq1
  rw [Real.rpow_def_of_pos hbase.1, pbmContigBase_eq_exp_neg_abs_logOdds hp0 hp1 hq0 hq1,
    Real.log_exp]
  refine le_trans (Real.exp_le_exp.mpr ?_) hjensen
  have hα : 0 ≤ pbmBallMeanExchange n k₀ θ₀ := pbmBallMeanExchange_nonneg n k₀ θ₀
  set Δ := (pbmWithinEdges θ₀ G : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) -
    (pbmBetweenEdges θ₀ G : ℝ) / ((n : ℝ) ^ 2)
  have habs : -|pbmLogOdds p q| * (pbmBallMeanExchange n k₀ θ₀ * |Δ|) =
      -|pbmLogOdds p q * pbmBallMeanExchange n k₀ θ₀ * Δ| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hα]; ring
  rw [habs]; exact neg_abs_le _

private lemma integral_ncard_edgeSet_inter_sq_sub_mean {n : ℕ}
    (r : Sym2 (Fin (2 * n)) → unitInterval) {S : Finset (Sym2 (Fin (2 * n)))}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∫ G, (((G.edgeSet ∩ (S : Set (Sym2 (Fin (2 * n))))).ncard : ℝ) - ∑ e ∈ S, (r e : ℝ)) ^ 2
      ∂(SimpleGraph.inhomogeneousRandomMeasure (Fin (2 * n)) r) =
      ∑ e ∈ S, (r e : ℝ) * (1 - (r e : ℝ)) := by
  let μ := SimpleGraph.inhomogeneousRandomMeasure (Fin (2 * n)) r
  let ind : Sym2 (Fin (2 * n)) → SimpleGraph (Fin (2 * n)) → ℝ := fun e G ↦
    ({G' : SimpleGraph (Fin (2 * n)) | e ∈ G'.edgeSet}).indicator
      (1 : SimpleGraph (Fin (2 * n)) → ℝ) G
  have hind_int (e : Sym2 (Fin (2 * n))) (he : e ∈ S) : ∫ G, ind e G ∂μ = (r e : ℝ) := by
    rw [integral_indicator_one (Set.toFinite _).measurableSet,
      SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem r (hS e he)]
  have hdiff : ∀ G : SimpleGraph (Fin (2 * n)),
      ((G.edgeSet ∩ (S : Set (Sym2 (Fin (2 * n))))).ncard : ℝ) - ∑ e ∈ S, (r e : ℝ) =
        ∑ e ∈ S, (ind e G - (r e : ℝ)) := fun G ↦ by
    have hnc : ((G.edgeSet ∩ (S : Set (Sym2 (Fin (2 * n))))).ncard : ℝ) = ∑ e ∈ S, ind e G := by
      rw [ncard_edgeSet_inter_eq_sum_ite]
      exact Finset.sum_congr rfl fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [ind, he]
    rw [hnc, Finset.sum_sub_distrib]
  simp_rw [hdiff, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hdiag : ∫ G, (ind e₁ G - (r e₁ : ℝ)) * (ind e₁ G - (r e₁ : ℝ)) ∂μ =
      (r e₁ : ℝ) * (1 - (r e₁ : ℝ)) := by
    have hpt : ∀ G : SimpleGraph (Fin (2 * n)),
        (ind e₁ G - (r e₁ : ℝ)) * (ind e₁ G - (r e₁ : ℝ)) =
          (1 - 2 * (r e₁ : ℝ)) * ind e₁ G + (r e₁ : ℝ) ^ 2 := fun G ↦ by
      by_cases he : e₁ ∈ G.edgeSet <;> simp [ind, he] <;> ring
    simp_rw [hpt]
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
      hind_int e₁ he₁, integral_const, probReal_univ, one_smul]; ring
  rw [← Finset.add_sum_erase S _ he₁, hdiag]
  suffices hzero : ∑ e₂ ∈ S.erase e₁,
      ∫ G, (ind e₁ G - (r e₁ : ℝ)) * (ind e₂ G - (r e₂ : ℝ)) ∂μ = 0 by linarith
  refine Finset.sum_eq_zero fun e₂ he₂ ↦ ?_
  have hne : e₁ ≠ e₂ := (Finset.ne_of_mem_erase he₂).symm
  have he₂S : e₂ ∈ S := Finset.mem_of_mem_erase he₂
  have hprod_ind : ∫ G, ind e₁ G * ind e₂ G ∂μ = (r e₁ : ℝ) * (r e₂ : ℝ) := by
    have hpt : ∀ G : SimpleGraph (Fin (2 * n)), ind e₁ G * ind e₂ G =
        ({G' : SimpleGraph (Fin (2 * n)) | e₁ ∈ G'.edgeSet ∧ e₂ ∈ G'.edgeSet}).indicator
          (1 : SimpleGraph (Fin (2 * n)) → ℝ) G := fun G ↦ by
      by_cases h1 : e₁ ∈ G.edgeSet <;> by_cases h2 : e₂ ∈ G.edgeSet <;> simp [ind, h1, h2]
    simp_rw [hpt, integral_indicator_one (Set.toFinite _).measurableSet]
    have hcyl := SimpleGraph.inhomogeneousRandomMeasure_cylinder r (A := {e₁, e₂}) (B := ∅)
      (fun e he ↦ by
        rcases Finset.mem_insert.mp he with he1 | he2
        · rw [he1]; exact hS e₁ he₁
        · rw [Finset.mem_singleton.mp he2]; exact hS e₂ he₂S)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right _)
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true, Finset.prod_pair hne, Finset.prod_empty,
      mul_one] at hcyl
    change (SimpleGraph.inhomogeneousRandomMeasure (Fin (2 * n)) r
      {G' | e₁ ∈ G'.edgeSet ∧ e₂ ∈ G'.edgeSet}).toReal = _
    rw [hcyl, ENNReal.toReal_ofReal (mul_nonneg (r e₁).2.1 (r e₂).2.1)]
  have hexp : ∀ G : SimpleGraph (Fin (2 * n)),
      (ind e₁ G - (r e₁ : ℝ)) * (ind e₂ G - (r e₂ : ℝ)) =
        ind e₁ G * ind e₂ G - (r e₂ : ℝ) * ind e₁ G - (r e₁ : ℝ) * ind e₂ G +
          (r e₁ : ℝ) * (r e₂ : ℝ) := fun _ ↦ by ring
  simp_rw [hexp]
  rw [integral_add Integrable.of_finite (integrable_const _),
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, hprod_ind, hind_int e₁ he₁, hind_int e₂ he₂S,
    integral_const, probReal_univ, one_smul]; ring

private lemma integral_edge_count_const {n : ℕ} (p q : unitInterval) (θ₀ : BisectionClass n)
    {S : Finset (Sym2 (Fin (2 * n)))} (hS : S ⊆ SimpleGraph.nonDiagSym2Finset (Fin (2 * n)))
    {v : ℝ} (hv : ∀ e ∈ S, (pbmEdgeProb p q θ₀ e : ℝ) = v) :
    ∫ G, ((G.edgeSet ∩ (S : Set (Sym2 (Fin (2 * n))))).ncard : ℝ) ∂(pbmMeasure p q θ₀) =
      (S.card : ℝ) * v := by
  rw [pbmMeasure_def, SimpleGraph.integral_ncard_edgeSet_inter_inhomogeneousRandomMeasure _
    (fun _ he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mp (hS he)),
    Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]

private lemma variance_edge_count_const {n : ℕ} (p q : unitInterval) (θ₀ : BisectionClass n)
    {S : Finset (Sym2 (Fin (2 * n)))} (hS : S ⊆ SimpleGraph.nonDiagSym2Finset (Fin (2 * n)))
    {v : ℝ} (hv : ∀ e ∈ S, (pbmEdgeProb p q θ₀ e : ℝ) = v) :
    ∫ G, (((G.edgeSet ∩ (S : Set (Sym2 (Fin (2 * n))))).ncard : ℝ) - (S.card : ℝ) * v) ^ 2
      ∂(pbmMeasure p q θ₀) = (S.card : ℝ) * v * (1 - v) := by
  have hsum : ∑ e ∈ S, (pbmEdgeProb p q θ₀ e : ℝ) = (S.card : ℝ) * v := by
    rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]
  rw [pbmMeasure_def]; conv_lhs => arg 2; ext G; rw [← hsum]
  rw [integral_ncard_edgeSet_inter_sq_sub_mean _
    (fun _ he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mp (hS he)),
    Finset.sum_congr rfl (fun e he ↦ by rw [hv e he]), Finset.sum_const, nsmul_eq_mul]; ring

/-- Expected within-community edge count under `pbmMeasure p q θ₀`: `n * (n - 1) * p`. -/
theorem integral_pbmWithinEdges {n : ℕ} (hn : 1 ≤ n) (p q : unitInterval) (θ₀ : BisectionClass n) :
    ∫ G, (pbmWithinEdges θ₀ G : ℝ) ∂(pbmMeasure p q θ₀) = (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) := by
  have h := integral_edge_count_const p q θ₀ (pbmWithinPairs_subset_nonDiag θ₀) (v := (p : ℝ))
    (fun e he ↦ by
      induction e using Sym2.ind with | _ i j =>
      rw [mem_pbmWithinPairs_iff, pbmSameClassSym2_mk, decide_eq_true_eq] at he; simp [he.2])
  rw [card_pbmWithinPairs, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at h; exact h

/-- Expected between-community edge count under `pbmMeasure p q θ₀`: `n ^ 2 * q`. -/
theorem integral_pbmBetweenEdges {n : ℕ} (p q : unitInterval) (θ₀ : BisectionClass n) :
    ∫ G, (pbmBetweenEdges θ₀ G : ℝ) ∂(pbmMeasure p q θ₀) = (n : ℝ) ^ 2 * (q : ℝ) := by
  have h := integral_edge_count_const p q θ₀ (pbmBetweenPairs_subset_nonDiag θ₀) (v := (q : ℝ))
    (fun e he ↦ by
      induction e using Sym2.ind with | _ i j =>
      rw [mem_pbmBetweenPairs_iff, pbmSameClassSym2_mk, decide_eq_false_iff_not] at he; simp [he.2])
  rw [card_pbmBetweenPairs, Nat.cast_pow] at h; exact h

/-- Second central moment of `pbmWithinEdges θ₀ G`: `n * (n - 1) * p * (1 - p)`. -/
theorem variance_pbmWithinEdges {n : ℕ} (hn : 1 ≤ n) (p q : unitInterval) (θ₀ : BisectionClass n) :
    ∫ G, ((pbmWithinEdges θ₀ G : ℝ) - (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ)) ^ 2
      ∂(pbmMeasure p q θ₀) = (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)) := by
  have h := variance_edge_count_const p q θ₀ (pbmWithinPairs_subset_nonDiag θ₀) (v := (p : ℝ))
    (fun e he ↦ by
      induction e using Sym2.ind with | _ i j =>
      rw [mem_pbmWithinPairs_iff, pbmSameClassSym2_mk, decide_eq_true_eq] at he; simp [he.2])
  rw [card_pbmWithinPairs, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at h; exact h

/-- Second central moment of `pbmBetweenEdges θ₀ G`: `n ^ 2 * q * (1 - q)`. -/
theorem variance_pbmBetweenEdges {n : ℕ} (p q : unitInterval) (θ₀ : BisectionClass n) :
    ∫ G, ((pbmBetweenEdges θ₀ G : ℝ) - (n : ℝ) ^ 2 * (q : ℝ)) ^ 2
      ∂(pbmMeasure p q θ₀) = (n : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)) := by
  have h := variance_edge_count_const p q θ₀ (pbmBetweenPairs_subset_nonDiag θ₀) (v := (q : ℝ))
    (fun e he ↦ by
      induction e using Sym2.ind with | _ i j =>
      rw [mem_pbmBetweenPairs_iff, pbmSameClassSym2_mk, decide_eq_false_iff_not] at he; simp [he.2])
  rw [card_pbmBetweenPairs, Nat.cast_pow] at h; exact h

private lemma chebyshev_edge_density {n : ℕ} (p q : unitInterval) (θ₀ : BisectionClass n)
    (X : SimpleGraph (Fin (2 * n)) → ℝ) {den v t : ℝ} (hden : 0 < den) (ht : 0 < t)
    (hvar : ∫ G, (X G - den * v) ^ 2 ∂(pbmMeasure p q θ₀) = den * v * (1 - v)) :
    (pbmMeasure p q θ₀).real {G | t ≤ |X G / den - v|} ≤ (v * (1 - v)) / (den * t ^ 2) := by
  let f : SimpleGraph (Fin (2 * n)) → ℝ := fun G ↦ (X G - den * v) ^ 2
  have hsub : {G | t ≤ |X G / den - v|} ⊆ {G | (den * t) ^ 2 ≤ f G} := by
    intro G hG; change t ≤ |X G / den - v| at hG; change (den * t) ^ 2 ≤ (X G - den * v) ^ 2
    have hmul := mul_le_mul_of_nonneg_left hG hden.le
    have h1 : X G - den * v = den * (X G / den - v) := by field_simp [hden.ne']
    have habs : den * |X G / den - v| = |X G - den * v| := by rw [h1, abs_mul, abs_of_pos hden]
    rw [habs] at hmul; nlinarith [sq_abs (X G - den * v), mul_nonneg hden.le ht.le]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (f := f) (μ := pbmMeasure p q θ₀)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) Integrable.of_finite ((den * t) ^ 2)
  change (den * t) ^ 2 * (pbmMeasure p q θ₀).real {G | (den * t) ^ 2 ≤ f G} ≤
    ∫ G, (X G - den * v) ^ 2 ∂(pbmMeasure p q θ₀) at hmarkov
  rw [hvar] at hmarkov
  have hpos_sq : 0 < (den * t) ^ 2 := by positivity
  calc (pbmMeasure p q θ₀).real {G | t ≤ |X G / den - v|}
    _ ≤ (pbmMeasure p q θ₀).real {G | (den * t) ^ 2 ≤ f G} := measureReal_mono hsub
    _ ≤ (den * v * (1 - v)) / (den * t) ^ 2 := (le_div_iff₀' hpos_sq).mpr hmarkov
    _ = (v * (1 - v)) / (den * t ^ 2) := by field_simp [hden.ne', ht.ne']

/-- Chebyshev concentration bound for the empirical within-class edge density
$\bar{S}_n = S_n / (n(n - 1))$. -/
theorem chebyshev_pbmWithinEdges {n : ℕ} (hn : 2 ≤ n) (p q : unitInterval)
    (θ₀ : BisectionClass n) {t : ℝ} (ht : 0 < t) :
    (pbmMeasure p q θ₀).real
        {G | t ≤ |(pbmWithinEdges θ₀ G : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) - (p : ℝ)|} ≤
      ((p : ℝ) * (1 - (p : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1) * t ^ 2) := by
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    positivity
  exact chebyshev_edge_density p q θ₀ (fun G ↦ (pbmWithinEdges θ₀ G : ℝ)) hden ht
    (variance_pbmWithinEdges (by omega) p q θ₀)

/-- Chebyshev concentration bound for the empirical between-class edge density
$\bar{T}_n = T_n / n^2$. -/
theorem chebyshev_pbmBetweenEdges {n : ℕ} (hn : 1 ≤ n) (p q : unitInterval)
    (θ₀ : BisectionClass n) {t : ℝ} (ht : 0 < t) :
    (pbmMeasure p q θ₀).real
        {G | t ≤ |(pbmBetweenEdges θ₀ G : ℝ) / ((n : ℝ) ^ 2) - (q : ℝ)|} ≤
      ((q : ℝ) * (1 - (q : ℝ))) / ((n : ℝ) ^ 2 * t ^ 2) := by
  have hden : 0 < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  exact chebyshev_edge_density p q θ₀ (fun G ↦ (pbmBetweenEdges θ₀ G : ℝ)) hden ht
    (variance_pbmBetweenEdges p q θ₀)

end RnDerivAndMoments

/-! ### 4. Remote contiguity, sparse confidence sets, and linear-radius rate bounds -/

section RemoteContiguityAndConfidenceSets

private lemma eventually_rnDeriv_lt_pbmContigRate {p q : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) ∈ Set.Ioo 0 1)
    (hq : ∀ᶠ n in atTop, (q n : ℝ) ∈ Set.Ioo 0 1)
    (hphase2 : (fun n ↦ Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))) +
        Real.sqrt ((q n : ℝ) * (1 - (q n : ℝ)))) =o[atTop]
      fun n ↦ (n : ℝ) * |(p n : ℝ) - (q n : ℝ)|)
    (k : ℕ → ℕ) (θ₀ : ∀ n, BisectionClass n) {C : ℝ} (hC : 1 < C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | ((pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n))).rnDeriv
          (pbmMeasure (p n) (q n) (θ₀ n)) G).toReal <
          pbmContigRate C n (k n) (p n) (q n) (θ₀ n)} < ε := by
  let M : ℝ := Real.sqrt (2 / ε) + 1
  have hM_pos : 0 < M := by positivity
  have hM_sq : 2 / M ^ 2 < ε := by
    have hsq : 2 / ε < M ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 / ε)]
      exact sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hM_pos]; linarith)
    exact (div_lt_iff₀ (sq_pos_of_pos hM_pos)).mpr (by linarith [(div_lt_iff₀ hε).mp hsq])
  have hc_pos : 0 < (C - 1) / (M * Real.sqrt 2) :=
    div_pos (sub_pos.mpr hC) (mul_pos hM_pos (Real.sqrt_pos.mpr zero_lt_two))
  filter_upwards [hp, hq, Ici_mem_atTop 2, isLittleO_iff.mp hphase2 hc_pos] with n hpn hqn hn2 ho
  rw [mem_Ici] at hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hn1_pos
  have hp1_ne : 1 - (p n : ℝ) ≠ 0 := (sub_pos.mpr hpn.2).ne'
  have hq1_ne : 1 - (q n : ℝ) ≠ 0 := (sub_pos.mpr hqn.2).ne'
  have hsp : 0 < Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hpn.1 (sub_pos.mpr hpn.2))
  have hsq_pos : 0 < Real.sqrt ((q n : ℝ) * (1 - (q n : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hqn.1 (sub_pos.mpr hqn.2))
  let t₁ : ℝ := M * Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))
  let t₂ : ℝ := M * Real.sqrt ((q n : ℝ) * (1 - (q n : ℝ))) / (n : ℝ)
  let E₁ : Set (SimpleGraph (Fin (2 * n))) :=
    {G | t₁ ≤ |(pbmWithinEdges (θ₀ n) G : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) - (p n : ℝ)|}
  let E₂ : Set (SimpleGraph (Fin (2 * n))) :=
    {G | t₂ ≤ |(pbmBetweenEdges (θ₀ n) G : ℝ) / ((n : ℝ) ^ 2) - (q n : ℝ)|}
  have hE₁_le : (pbmMeasure (p n) (q n) (θ₀ n)).real E₁ ≤ 1 / M ^ 2 := by
    refine (chebyshev_pbmWithinEdges hn2 (p n) (q n) (θ₀ n)
      (div_pos (mul_pos hM_pos hsp) (Real.sqrt_pos.mpr hden_pos))).trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hpn.1.le (sub_nonneg.mpr hpn.2.le)),
      Real.sq_sqrt hden_pos.le]
    field_simp [hden_pos.ne', hM_pos.ne', hpn.1.ne', hp1_ne]
  have hE₂_le : (pbmMeasure (p n) (q n) (θ₀ n)).real E₂ ≤ 1 / M ^ 2 := by
    refine (chebyshev_pbmBetweenEdges (by omega) (p n) (q n) (θ₀ n)
      (div_pos (mul_pos hM_pos hsq_pos) hn_pos)).trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hqn.1.le (sub_nonneg.mpr hqn.2.le))]
    field_simp [hn_pos.ne', hM_pos.ne', hqn.1.ne', hq1_ne]
  have hsub_bad :
      {G | ((pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n))).rnDeriv
        (pbmMeasure (p n) (q n) (θ₀ n)) G).toReal <
        pbmContigRate C n (k n) (p n) (q n) (θ₀ n)} ⊆ E₁ ∪ E₂ := by
    intro G hG; by_contra hnot; rw [Set.mem_union, not_or] at hnot
    have hG₁ : |(pbmWithinEdges (θ₀ n) G : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) - (p n : ℝ)| < t₁ :=
      not_le.mp hnot.1
    have hG₂ : |(pbmBetweenEdges (θ₀ n) G : ℝ) / ((n : ℝ) ^ 2) - (q n : ℝ)| < t₂ :=
      not_le.mp hnot.2
    have hhalf_le : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hsq2 : (n : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [← Real.sqrt_mul zero_le_two, Real.le_sqrt hn_pos.le (by positivity)]; linarith
    have ht₁_le : t₁ ≤ (M * Real.sqrt 2 / (n : ℝ)) * Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))) := by
      dsimp only [t₁]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hden_pos) hn_pos]
      nlinarith [mul_pos hM_pos hsp]
    have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
    have ht₂_le : t₂ ≤ (M * Real.sqrt 2 / (n : ℝ)) * Real.sqrt ((q n : ℝ) * (1 - (q n : ℝ))) := by
      dsimp only [t₂]; rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_pos hM_pos hsq_pos]) hn_pos.le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at ho
    have hdom : (M * Real.sqrt 2 / (n : ℝ)) *
        (Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))) + Real.sqrt ((q n : ℝ) * (1 - (q n : ℝ)))) ≤
        (C - 1) * |(p n : ℝ) - (q n : ℝ)| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      have hmul := mul_le_mul_of_nonneg_left ho (mul_pos hM_pos (Real.sqrt_pos.mpr zero_lt_two)).le
      have hcancel : (M * Real.sqrt 2) * ((C - 1) / (M * Real.sqrt 2)) = C - 1 := by
        field_simp [hM_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      linarith [show (M * Real.sqrt 2) * (((C - 1) / (M * Real.sqrt 2)) *
          ((n : ℝ) * |(p n : ℝ) - (q n : ℝ)|)) =
        (C - 1) * |(p n : ℝ) - (q n : ℝ)| * (n : ℝ) by rw [← mul_assoc, hcancel]; ring]
    set A := (pbmWithinEdges (θ₀ n) G : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) - (p n : ℝ)
    set B := (p n : ℝ) - (q n : ℝ)
    set D := (pbmBetweenEdges (θ₀ n) G : ℝ) / ((n : ℝ) ^ 2) - (q n : ℝ)
    set Δ := (pbmWithinEdges (θ₀ n) G : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) -
      (pbmBetweenEdges (θ₀ n) G : ℝ) / ((n : ℝ) ^ 2)
    have hΔ_eq : Δ = (A + B) - D := by dsimp only [Δ, A, B, D]; ring
    have hΔ_le : |Δ| ≤ C * |(p n : ℝ) - (q n : ℝ)| := by
      have htri1 := abs_sub (A + B) D; have htri2 := abs_add_le A B; rw [hΔ_eq]; linarith
    have hbase := pbmContigBase_mem_Ioc hpn.1 hpn.2 hqn.1 hqn.2
    have hα := pbmBallMeanExchange_nonneg n (k n) (θ₀ n)
    have hrpow_le : pbmContigRate C n (k n) (p n) (q n) (θ₀ n) ≤
        (pbmContigBase (p n) (q n)) ^ (pbmBallMeanExchange n (k n) (θ₀ n) * |Δ|) := by
      rw [pbmContigRate_def]
      exact Real.rpow_le_rpow_of_exponent_ge hbase.1 hbase.2
        (by nlinarith [mul_nonneg hα (abs_nonneg Δ)])
    have hrn := rnDeriv_pbmLocalPriorPredictive_ge hn2 hpn.1 hpn.2 hqn.1 hqn.2 (k n) (θ₀ n) G
    change ((pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n))).rnDeriv
      (pbmMeasure (p n) (q n) (θ₀ n)) G).toReal <
      pbmContigRate C n (k n) (p n) (q n) (θ₀ n) at hG
    linarith
  calc (pbmMeasure (p n) (q n) (θ₀ n)).real
        {G | ((pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n))).rnDeriv
          (pbmMeasure (p n) (q n) (θ₀ n)) G).toReal <
          pbmContigRate C n (k n) (p n) (q n) (θ₀ n)}
    _ ≤ (pbmMeasure (p n) (q n) (θ₀ n)).real (E₁ ∪ E₂) := measureReal_mono hsub_bad
    _ ≤ (pbmMeasure (p n) (q n) (θ₀ n)).real E₁ + (pbmMeasure (p n) (q n) (θ₀ n)).real E₂ :=
      measureReal_union_le E₁ E₂
    _ ≤ 1 / M ^ 2 + 1 / M ^ 2 := add_le_add hE₁_le hE₂_le
    _ = 2 / M ^ 2 := by ring
    _ < ε := hM_sq

/-- General Bayesian credible-to-confidence coverage under remote contiguity (Appendix B,
Theorem B.3, Eq. (34)): if `η n` is a Bayes posterior for `(π n, κ n)`, `D n` are
`(1 - a n)`-credible sets with `0 ≤ a n`, `C n` are associated with `D n` under `B n`,
`0 < b n ≤ (π n).real (B n (θ₀ n))`, and `κ n (θ₀ n)` is `d n`-remotely contiguous with respect
to `localPriorPredictive (π n) (κ n) (B n (θ₀ n))` with `(b n)⁻¹ * a n = o(d n)`, then
`(κ n (θ₀ n)).real {x | θ₀ n ∈ C n x} → 1`. -/
theorem tendsto_associated_coverage_of_isRemotelyContiguous
    {Θ 𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (𝒳 n)]
    {π : ∀ n, Measure (Θ n)} [∀ n, IsProbabilityMeasure (π n)]
    {κ : ∀ n, Kernel (Θ n) (𝒳 n)} [∀ n, IsMarkovKernel (κ n)]
    {η : ∀ n, Kernel (𝒳 n) (Θ n)} [∀ n, IsMarkovKernel (η n)]
    (hη : ∀ n, IsBayesPosterior (π n) (κ n) (η n))
    (θ₀ : ∀ n, Θ n) {B : ∀ n, Θ n → Set (Θ n)} {D C : ∀ n, 𝒳 n → Set (Θ n)}
    (hB_meas : ∀ n, MeasurableSet (B n (θ₀ n)))
    (hD_meas : ∀ n x, MeasurableSet (D n x))
    (hC_meas : ∀ n, MeasurableSet {x | θ₀ n ∉ C n x})
    (hDC : ∀ n x, IsAssociatedUnder (B n) (D n x) (C n x))
    {a b d : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb_pos : ∀ n, 0 < b n)
    (hb_le : ∀ n, b n ≤ (π n).real (B n (θ₀ n)))
    (hD_cred : ∀ n, IsCredibleSet (priorPredictive (π n) (κ n)) (η n) (1 - a n) (D n))
    (hrc : IsRemotelyContiguous atTop d (fun n ↦ κ n (θ₀ n))
      (fun n ↦ localPriorPredictive (π n) (κ n) (B n (θ₀ n))))
    (ha_rate : (fun n ↦ (b n)⁻¹ * a n) =o[atTop] d) :
    Tendsto (fun n ↦ (κ n (θ₀ n)).real {x | θ₀ n ∈ C n x}) atTop (nhds 1) := by
  have hloc_le : ∀ n,
      (localPriorPredictive (π n) (κ n) (B n (θ₀ n))).real {x | θ₀ n ∉ C n x} ≤
        (b n)⁻¹ * a n := fun n ↦ by
    have hπB_pos : 0 < (π n).real (B n (θ₀ n)) := lt_of_lt_of_le (hb_pos n) (hb_le n)
    have hloc := localPriorPredictive_noncoverage_le (hη n) (hD_meas n) (hDC n)
      (hB_meas n) (hC_meas n) hπB_pos (ha n) (isCredibleSet_one_sub_iff.mp (hD_cred n)).2
    exact hloc.trans (by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (hb_pos n) (hb_le n)) (ha n))
  have hloc_o :
      (fun n ↦ (localPriorPredictive (π n) (κ n) (B n (θ₀ n))).real {x | θ₀ n ∉ C n x})
        =o[atTop] d :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hb_pos n).le) (ha n)), one_mul]
      exact hloc_le n)).trans_isLittleO ha_rate
  have hnoncov_zero := hrc.tendsto_measureReal hC_meas hloc_o
  have hcompl_eq : (fun n ↦ (κ n (θ₀ n)).real {x | θ₀ n ∈ C n x}) =
      fun n ↦ 1 - (κ n (θ₀ n)).real {x | θ₀ n ∉ C n x} := funext fun n ↦ by
    have hsub := probReal_add_probReal_compl (μ := κ n (θ₀ n)) (hC_meas n)
    have hcc : ({x | θ₀ n ∉ C n x} : Set (𝒳 n))ᶜ = {x | θ₀ n ∈ C n x} := by
      ext x; simp
    rw [hcc] at hsub
    linarith
  rw [hcompl_eq]; simpa using tendsto_const_nhds.sub hnoncov_zero

/-- Subsequential weak tightness of rescaled inverse Radon–Nikodym ratios under the sparse phase
condition (Lemma 4.4 and Appendix B, Lemma B.5). -/
theorem hasTightRescaledInvRnDerivSubseq_pbmLocalPriorPredictive {p q : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) ∈ Set.Ioo 0 1)
    (hq : ∀ᶠ n in atTop, (q n : ℝ) ∈ Set.Ioo 0 1)
    (hphase2 : (fun n ↦ Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))) +
        Real.sqrt ((q n : ℝ) * (1 - (q n : ℝ)))) =o[atTop]
      fun n ↦ (n : ℝ) * |(p n : ℝ) - (q n : ℝ)|)
    (k : ℕ → ℕ) (θ₀ : ∀ n, BisectionClass n) {C : ℝ} (hC : 1 < C) :
    HasTightRescaledInvRnDerivSubseq
      (fun n ↦ pbmContigRate C n (k n) (p n) (q n) (θ₀ n))
      (fun n ↦ pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n)))
      (fun n ↦ pbmMeasure (p n) (q n) (θ₀ n)) := by
  rw [hasTightRescaledInvRnDerivSubseq_iff_eventually_tail_lt]
  intro ε hε; refine ⟨1, ?_⟩
  filter_upwards [hp, hq,
    eventually_rnDeriv_lt_pbmContigRate hp hq hphase2 k θ₀ hC hε] with n hpn hqn htail
  refine (measureReal_mono fun G hG ↦ ?_).trans_lt htail
  change ((1 : ℝ≥0) : ℝ≥0∞) < rescaledInvRnDeriv
    (pbmContigRate C n (k n) (p n) (q n) (θ₀ n))
    (pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n)))
    (pbmMeasure (p n) (q n) (θ₀ n)) G at hG
  rw [rescaledInvRnDeriv_apply] at hG
  change ((pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n))).rnDeriv
    (pbmMeasure (p n) (q n) (θ₀ n)) G).toReal <
    pbmContigRate C n (k n) (p n) (q n) (θ₀ n)
  set r := (pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n))).rnDeriv
    (pbmMeasure (p n) (q n) (θ₀ n)) G
  set d := pbmContigRate C n (k n) (p n) (q n) (θ₀ n)
  have hd_pos : 0 < d := pbmContigRate_pos hpn.1 hpn.2 hqn.1 hqn.2 (θ₀ n)
  rcases eq_or_ne r 0 with hr0 | hr0
  · rw [hr0, ENNReal.toReal_zero]; exact hd_pos
  · rcases eq_or_ne r ⊤ with hrt | hrt
    · simp [hrt] at hG
    · have hlt : r < ENNReal.ofReal d := by
        have hm := ENNReal.mul_lt_mul_right hr0 hrt hG
        rw [ENNReal.coe_one, mul_one] at hm
        conv_rhs at hm => rw [mul_comm (ENNReal.ofReal d), ← mul_assoc,
          ENNReal.mul_inv_cancel hr0 hrt, one_mul]
        exact hm
      have hreal := (ENNReal.toReal_lt_toReal hrt ENNReal.ofReal_ne_top).mpr hlt
      rwa [ENNReal.toReal_ofReal hd_pos.le] at hreal

/-- Section 4.2, Lemma 4.4 (Eqs. (28) and (30)): under the sparse phase condition
$\sqrt{p_n(1-p_n)} + \sqrt{q_n(1-q_n)} = o(n |p_n - q_n|)$, the planted bisection laws
$P_{\theta_{0,n}, n}$ are remotely contiguous with respect to $P_n^{\Pi | B_n(\theta_{0,n}, k_n)}$
at rate $d_n = \rho_n^{C \alpha_n |p_n - q_n|}$ for every $C > 1$. -/
theorem isRemotelyContiguous_pbmLocalPriorPredictive {p q : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) ∈ Set.Ioo 0 1)
    (hq : ∀ᶠ n in atTop, (q n : ℝ) ∈ Set.Ioo 0 1)
    (hphase2 : (fun n ↦ Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))) +
        Real.sqrt ((q n : ℝ) * (1 - (q n : ℝ)))) =o[atTop]
      fun n ↦ (n : ℝ) * |(p n : ℝ) - (q n : ℝ)|)
    (k : ℕ → ℕ) (θ₀ : ∀ n, BisectionClass n) {C : ℝ} (hC : 1 < C) :
    IsRemotelyContiguous atTop
      (fun n ↦ pbmContigRate C n (k n) (p n) (q n) (θ₀ n))
      (fun n ↦ pbmMeasure (p n) (q n) (θ₀ n))
      (fun n ↦ pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n))) :=
  @isRemotelyContiguous_atTop_of_hasTightRescaledInvRnDerivSubseq
    (fun n ↦ SimpleGraph (Fin (2 * n))) (fun _ ↦ inferInstance)
    (fun n ↦ pbmContigRate C n (k n) (p n) (q n) (θ₀ n))
    (fun n ↦ pbmLocalPriorPredictive (p n) (q n) (bisectionBall (θ₀ n) (k n)))
    (fun n ↦ pbmMeasure (p n) (q n) (θ₀ n))
    (fun n ↦ ⟨by
      rw [(isProbabilityMeasure_pbmLocalPriorPredictive
        (B := (bisectionBall (θ₀ n) (k n) : Set (BisectionClass n))) _ _
        ⟨θ₀ n, Finset.mem_coe.mpr (mem_bisectionBall_iff.mpr (by simp))⟩).measure_univ]
      exact ENNReal.one_lt_top⟩)
    (fun _ ↦ inferInstance)
    (by
      filter_upwards [hp, hq] with n hpn hqn
      exact pbmContigRate_pos hpn.1 hpn.2 hqn.1 hqn.2 (θ₀ n))
    (hasTightRescaledInvRnDerivSubseq_pbmLocalPriorPredictive hp hq hphase2 k θ₀ hC)

private lemma pbmLocalPriorPredictive_eq_localPriorPredictive {n : ℕ} (p q : unitInterval)
    (B : Set (BisectionClass n)) :
    pbmLocalPriorPredictive p q B =
      localPriorPredictive (pbmUniformPrior n) (pbmKernel p q) B := by
  ext A _
  rw [pbmLocalPriorPredictive_apply,
    localPriorPredictive_apply _ _ _ (Set.toFinite _).measurableSet]
  rfl

/-- Under $p_n - q_n = o(n^{-1})$ (Eq. (27)), the rate exponent factor
$\alpha_n(\theta_{0,n}, k_n) |p_n - q_n|$ is $o(n)$, making $d_n$ sub-exponential when
$\lambda_n = O(1)$. -/
theorem pbmBallMeanExchange_mul_abs_sub_isLittleO {p q : ℕ → unitInterval}
    (hphase1 : (fun n ↦ (p n : ℝ) - (q n : ℝ)) =o[atTop] fun n ↦ ((n : ℝ))⁻¹)
    (k : ℕ → ℕ) (θ₀ : ∀ n, BisectionClass n) :
    (fun n ↦ pbmBallMeanExchange n (k n) (θ₀ n) * |(p n : ℝ) - (q n : ℝ)|) =o[atTop]
      fun n ↦ (n : ℝ) := by
  rw [isLittleO_iff] at hphase1 ⊢
  intro c hc
  filter_upwards [Ici_mem_atTop 1, hphase1 (by positivity : 0 < 2 * c)] with n hn1 hpq
  rw [mem_Ici] at hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.norm_of_nonneg (mul_nonneg (pbmBallMeanExchange_nonneg n (k n) (θ₀ n)) (abs_nonneg _)),
    Real.norm_of_nonneg hn_pos.le]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hpq
  calc pbmBallMeanExchange n (k n) (θ₀ n) * |(p n : ℝ) - (q n : ℝ)|
    _ ≤ ((n : ℝ) ^ 2 / 2) * ((2 * c) * (n : ℝ)⁻¹) :=
      mul_le_mul (pbmBallMeanExchange_le_sq_div_two n (k n) (θ₀ n)) hpq (abs_nonneg _)
        (by positivity)
    _ = c * (n : ℝ) := by field_simp [hn_pos.ne']

/-- Sparse confidence-set coverage (Section 4.2, Theorem 4.5): under the sparse phase
condition $\sqrt{p_n(1-p_n)} + \sqrt{q_n(1-q_n)} = o(n |p_n - q_n|)$ (Eq. (28)), if
$D_n(G)$ are $(1 - a_n)$-credible sets satisfying $\Pi_n(B_n(\theta_{0,n}, k_n))^{-1} a_n = o(d_n)$,
then any confidence sets $C_n(G)$ associated with $D_n(G)$ under $B_n(\cdot, k_n)$ (Eq. (26))
are asymptotically consistent frequentist confidence sets covering $\theta_{0,n}$. -/
theorem pbm_sparse_confidence_set_coverage {p q : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) ∈ Set.Ioo 0 1)
    (hq : ∀ᶠ n in atTop, (q n : ℝ) ∈ Set.Ioo 0 1)
    (hphase2 : (fun n ↦ Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))) +
        Real.sqrt ((q n : ℝ) * (1 - (q n : ℝ)))) =o[atTop]
      fun n ↦ (n : ℝ) * |(p n : ℝ) - (q n : ℝ)|)
    (k : ℕ → ℕ) (θ₀ : ∀ n, BisectionClass n) {C : ℝ} (hC : 1 < C)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {D C_set : ∀ n, SimpleGraph (Fin (2 * n)) → Set (BisectionClass n)}
    (hDC : ∀ n G, IsAssociatedUnder (fun θ ↦ (bisectionBall θ (k n) : Set (BisectionClass n)))
      (D n G) (C_set n G))
    (hD_cred : ∀ n, IsCredibleSet (pbmPriorPredictive (p n) (q n))
      (pbmPosteriorKernel (p n) (q n)) (1 - a n) (D n))
    (ha_rate : (fun n ↦ ((pbmUniformPrior n).real (bisectionBall (θ₀ n) (k n)))⁻¹ * a n) =o[atTop]
      fun n ↦ pbmContigRate C n (k n) (p n) (q n) (θ₀ n)) :
    Tendsto
      (fun n ↦ (pbmMeasure (p n) (q n) (θ₀ n)).real {G | θ₀ n ∈ C_set n G})
      atTop (nhds 1) := by
  have hrc := isRemotelyContiguous_pbmLocalPriorPredictive hp hq hphase2 k θ₀ hC
  have hrc' : IsRemotelyContiguous atTop
      (fun n ↦ pbmContigRate C n (k n) (p n) (q n) (θ₀ n))
      (fun n ↦ pbmKernel (p n) (q n) (θ₀ n))
      (fun n ↦ localPriorPredictive (pbmUniformPrior n) (pbmKernel (p n) (q n))
        (bisectionBall (θ₀ n) (k n))) := by
    simpa only [pbmKernel_apply, pbmLocalPriorPredictive_eq_localPriorPredictive] using hrc
  exact tendsto_associated_coverage_of_isRemotelyContiguous
    (fun n ↦ isBayesPosterior_of_compProd_eq
      (map_swap_compProd_pbmKernel (n := n) (p n) (q n)).symm)
    θ₀ (fun _ ↦ (Set.toFinite _).measurableSet) (fun _ _ ↦ (Set.toFinite _).measurableSet)
    (fun _ ↦ (Set.toFinite _).measurableSet) hDC ha
    (fun n ↦ by
      rw [Measure.real, pbmUniformPrior_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
      exact div_pos (Nat.cast_pos.mpr (bisectionBall_nonempty (θ₀ n) (k n)).card_pos)
        (Nat.cast_pos.mpr (card_bisectionClass_pos n)))
    (fun _ ↦ le_rfl) hD_cred hrc' ha_rate

/-- Linear-radius prior-mass ratio lower bound (Section 4.2 discussion): for
$k_n = \lfloor \beta n \rfloor$ with $0 < \beta < 1 / 2$ and $1 \le n$,
$\Pi_n(B_n(\theta_{0,n}, k_n)) / \Pi_n(\{\theta_{0,n}\}) \ge \binom{n}{k_n}^2$. -/
theorem pbmUniformPrior_bisectionBall_div_singleton_ge_choose_sq {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (θ₀ : BisectionClass n) :
    ((n.choose ⌊β * (n : ℝ)⌋₊ : ℝ) ^ 2) ≤
      (pbmUniformPrior n).real (bisectionBall θ₀ ⌊β * (n : ℝ)⌋₊) /
        (pbmUniformPrior n).real {θ₀} := by
  let k := ⌊β * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_real : (k : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (by positivity)
  have h2k_lt : 2 * k < n := by exact_mod_cast (show (2 : ℝ) * (k : ℝ) < (n : ℝ) by nlinarith)
  have hcard_ge : ((n.choose k : ℝ) ^ 2) ≤ ((bisectionBall θ₀ k).card : ℝ) := by
    exact_mod_cast (by
      rw [← card_bisectionShell_of_two_mul_lt h2k_lt]
      exact Finset.card_le_card fun θ hθ ↦
        mem_bisectionBall_iff.mpr (by rw [mem_bisectionShell_iff.mp hθ]) :
      (n.choose k) ^ 2 ≤ (bisectionBall θ₀ k).card)
  rw [Measure.real, pbmUniformPrior_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, pbmUniformPrior_real_singleton, div_eq_mul_inv, inv_inv,
    div_eq_mul_inv, mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (card_bisectionClass_pos n).ne'), mul_one]
  exact hcard_ge

/-- Sub-exponential lower bound on the remote contiguity rate (Section 4.2 discussion):
$d_n \ge \exp(-|\lambda(p_n, q_n)| \, (C / 2) \, n^2 \, |p_n - q_n|)$. -/
theorem pbmContigRate_ge_exp_neg_sq {C : ℝ} (hC : 0 ≤ C) (n k : ℕ) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (θ₀ : BisectionClass n) :
    Real.exp (-|pbmLogOdds p q| * (C / 2) * (n : ℝ) ^ 2 * |(p : ℝ) - (q : ℝ)|) ≤
      pbmContigRate C n k p q θ₀ := by
  have hbase := pbmContigBase_mem_Ioc hp0 hp1 hq0 hq1
  rw [pbmContigRate_def, Real.rpow_def_of_pos hbase.1,
    pbmContigBase_eq_exp_neg_abs_logOdds hp0 hp1 hq0 hq1, Real.log_exp]
  refine Real.exp_le_exp.mpr ?_
  have h1 : C * pbmBallMeanExchange n k θ₀ * |(p : ℝ) - (q : ℝ)| ≤
      (C / 2) * (n : ℝ) ^ 2 * |(p : ℝ) - (q : ℝ)| := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pbmBallMeanExchange_le_sq_div_two n k θ₀) hC)
      (abs_nonneg ((p : ℝ) - (q : ℝ)))
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (pbmLogOdds p q))
  nlinarith
end RemoteContiguityAndConfidenceSets
end Papers.arxiv_1810_09533
