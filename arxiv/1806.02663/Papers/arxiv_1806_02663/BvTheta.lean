module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ibrahim Karahan, Irfan Isik, "Partial b_{v}(s) and b_{v}({\theta}) metric spaces and related
fixed point theorems", arXiv:1806.02663 (v1), https://arxiv.org/abs/1806.02663v1 (DOI:
10.22190/FUMI2003621K). Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1806_02663.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed Point Theorems in $b_v(\theta)$ Metric Spaces

This module formalizes the lemmas, fixed point theorems, specialization remarks, discrepancy
counterexamples, and intended-domain witnesses from Section 2.2 (lines 931–1437) of Ibrahim Karahan
and Irfan Isik, *Partial $b_v(s)$ and $b_v(\theta)$ metric spaces and related fixed point theorems*
(`arXiv:1806.02663v1`).

## Main declarations

- **Chain-sum & completeness bridges**: `Papers.arxiv_1806_02663.chainSum_succ_eq_sum`,
  `bvThetaConvergesTo_iff_bMetric`, `isBvThetaCauchy_iff_bMetric`,
  `isBvThetaComplete_iff_bMetric`, `bvThetaConvergesTo_iff_rectangularMetric`,
  `isBvThetaCauchy_iff_rectangularMetric`, `isBvThetaComplete_iff_rectangularMetric`,
  `bvThetaConvergesTo_dist_iff`, `isBvThetaCauchy_dist_iff`, `isBvThetaComplete_dist_iff`.
- **Lemmas 1 and 2**: `orbit_injective_of_step_contraction`, `isBvThetaCauchy_of_recurrence`.
- **Theorem 4 & Remark 5 (Banach contractions)**: `existsUnique_fixedPt_banach_bvTheta`,
  `existsUnique_fixedPt_banach_metric`, `existsUnique_fixedPt_banach_bvS`,
  `existsUnique_fixedPt_banach_bMetric`, `existsUnique_fixedPt_banach_rectangularBMetric`,
  `existsUnique_fixedPt_banach_vGeneralizedMetric`.
- **Theorem 5 & Remark 6 (Weakly contractive mappings, counterexamples, and repair)**:
  `boolDiscreteDist`, `counterexample_weakContractive_missing_pos`, `unboundedTheta`,
  `unboundedDist`, `isBvThetaMetric_unboundedDist`, `isBvThetaComplete_unboundedDist`,
  `not_isThetaBounded_unboundedTheta`, `counterexample_weakContractive_unbounded_theta`,
  `existsUnique_fixedPt_weakContractive_bvTheta`, `existsUnique_fixedPt_weakContractive_bMetric`,
  `existsUnique_fixedPt_weakContractive_metric`.
- **Theorem 6 & Remark 7 (Reich contractions)**: `existsUnique_fixedPt_reich_bvTheta`,
  `existsUnique_fixedPt_reich_bvS`.
- **Theorem 7 & Remark 8 (Generalized Kannan contractions)**: `existsUnique_fixedPt_kannan_bvTheta`,
  `existsUnique_fixedPt_kannan_metric`, `existsUnique_fixedPt_kannan_rectangularBMetric`,
  `existsUnique_fixedPt_kannan_rectangularMetric`.
- **Intended-domain witnesses**: `witnessTheta`, `isBvThetaMetric_one_witnessTheta_sqDist`,
  `isThetaBounded_witnessTheta`, `witnessTheta_nonconstant`, `intended_domain_witness_bvTheta`.

## Source correspondence

- `arXiv:1806.02663v1` (`main.tex`), Section 2.2:
  - Lemma 1 (lines 935–960): `orbit_injective_of_step_contraction`.
  - Lemma 2 (lines 962–1063): `isBvThetaCauchy_of_recurrence`.
  - Theorem 4 (lines 1068–1122) & Remark 5 (lines 1124–1146):
    `existsUnique_fixedPt_banach_bvTheta` and five specializations.
  - Theorem 5 (lines 1150–1253) & Remark 6 (lines 1255–1273):
    `counterexample_weakContractive_missing_pos`, `counterexample_weakContractive_unbounded_theta`,
    `existsUnique_fixedPt_weakContractive_bvTheta`, and specializations.
  - Theorem 6 (lines 1277–1396) & Remark 7 (lines 1398–1401):
    `existsUnique_fixedPt_reich_bvTheta`, `existsUnique_fixedPt_reich_bvS`.
  - Theorem 7 (lines 1407–1419) & Remark 8 (lines 1421–1436):
    `existsUnique_fixedPt_kannan_bvTheta` and three specializations.

## Formalization notes

1. In `arXiv:1806.02663v1`, Section 2.2, Theorem 5 (lines 1150–1172) asserts that
   every weakly contractive mapping $S$ on a complete $b_v(\theta)$ metric space $E$—defined via a
   continuous nondecreasing surjection $\psi : [0, \infty) \to [0, \infty)$ with $\psi(0) = 0$,
   $\lim_{t \to \infty} \psi(t) = \infty$, and $\rho_\theta(Su, Sw) \le \rho_\theta(u, w) -
   \psi(\rho_\theta(u, w))$—has a unique fixed point. Two independent hypotheses are missing from
   this statement:
   - Positivity $\psi(t) > 0$ for all $t > 0$ (used without assumption at line 1212): without it,
     `Bool` with discrete metric ($v = 1$, $\theta \equiv 1$), $S = \mathrm{Bool.not}$, and
     $\psi(t) = \max(0, t - 1)$ satisfies all stated hypotheses yet has no fixed point
     (`counterexample_weakContractive_missing_pos`).
   - Boundedness of $\theta$ (furthermore, line 1220 conflates fixed-lag decay
     $\forall p > 0, \lim_{n \to \infty} \rho_\theta(u_n, u_{n+p}) = 0$ with Cauchyness): even with
     $\psi(t) = t / 2 > 0$ on $(0, \infty)$, `ℕ` equipped with $\theta(u, w) = 4^{\max(u, w)}$ and
     $\rho_\theta(u, w) = 4^{\max(u, w)} / 8^{\min(u, w)}$ ($u \ne w$) is a complete $b_v(\theta)$
     metric space for every $v \ge 1$ on which $S(n) = n + 1$ has no fixed point
     (`counterexample_weakContractive_unbounded_theta`).
   Adding both $\psi(t) > 0$ ($t > 0$) and `IsThetaBounded θ` restores Theorem 5 for all $v \ge 1$
   (`existsUnique_fixedPt_weakContractive_bvTheta`).
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_1806_02663

/-! ### Chain-Sum Expansion and Completeness Bridges -/

section Bridges

variable {E : Type*}

/-- Explicit finite-sum expansion of `chainSum` at $k + 1$ intermediate points: first edge
$\rho(x, z_0)$, middle sum $\sum_{i < k} \rho(z_i, z_{i+1})$, and final edge $\rho(z_k, y)$. -/
theorem chainSum_succ_eq_sum (ρ : E → E → ℝ) (k : ℕ) (x y : E) (z : Fin (k + 1) → E) :
    chainSum ρ (k + 1) x y z =
      ρ x (z 0) + (∑ i : Fin k, ρ (z i.castSucc) (z i.succ)) + ρ (z (Fin.last k)) y := by
  induction k generalizing y with
  | zero =>
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    simp [hlast]
  | succ k ih =>
    rw [chainSum_snoc, ih (z (Fin.last (k + 1))) (fun i ↦ z i.castSucc), Fin.sum_univ_castSucc]
    have h0 : ((0 : Fin (k + 1)).castSucc : Fin (k + 2)) = 0 := Fin.castSucc_zero
    have hlast : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := rfl
    rw [h0, hlast]
    simp_rw [Fin.succ_castSucc]
    ring

/-- Equivalence between `BvThetaConvergesTo` and `BMetric.ConvergesTo` under nonnegativity of
$\rho$. -/
theorem bvThetaConvergesTo_iff_bMetric {ρ : E → E → ℝ} (hnonneg : ∀ u w, 0 ≤ ρ u w)
    {u : ℕ → E} {x : E} :
    BvThetaConvergesTo ρ u x ↔ BMetric.ConvergesTo ρ u x :=
  (bvThetaConvergesTo_iff_tendsto hnonneg).trans BMetric.convergesTo_iff.symm

/-- Equivalence between `IsBvThetaCauchy` and `BMetric.IsCauchySeq` in any $b_v(\theta)$ metric
space. -/
theorem isBvThetaCauchy_iff_bMetric {v : ℕ} {θ ρ : E → E → ℝ} (hρ : IsBvThetaMetric v θ ρ)
    {u : ℕ → E} :
    IsBvThetaCauchy ρ u ↔ BMetric.IsCauchySeq ρ u :=
  (isBvThetaCauchy_iff_forall_pair hρ).trans BMetric.isCauchySeq_iff.symm

/-- Equivalence between `IsBvThetaComplete` and `BMetric.IsComplete` in any $b_v(\theta)$ metric
space. -/
theorem isBvThetaComplete_iff_bMetric {v : ℕ} {θ ρ : E → E → ℝ} (hρ : IsBvThetaMetric v θ ρ) :
    IsBvThetaComplete ρ ↔ BMetric.IsComplete ρ := by
  rw [isBvThetaComplete_iff, BMetric.isComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rcases h u ((isBvThetaCauchy_iff_bMetric hρ).mpr hu) with ⟨x, hx⟩
    exact ⟨x, (bvThetaConvergesTo_iff_bMetric hρ.nonneg).mp hx⟩
  · rcases h u ((isBvThetaCauchy_iff_bMetric hρ).mp hu) with ⟨x, hx⟩
    exact ⟨x, (bvThetaConvergesTo_iff_bMetric hρ.nonneg).mpr hx⟩

/-- Equivalence between `BvThetaConvergesTo` and `RectangularMetric.ConvergesTo` in any
rectangular metric space. -/
theorem bvThetaConvergesTo_iff_rectangularMetric {ρ : E → E → ℝ}
    (hρ : RectangularMetric.IsRectangularMetric ρ) {u : ℕ → E} {x : E} :
    BvThetaConvergesTo ρ u x ↔ RectangularMetric.ConvergesTo ρ u x := by
  rw [bvThetaConvergesTo_iff, hρ.convergesTo_iff_eps]

/-- Equivalence between `IsBvThetaCauchy` and `RectangularMetric.IsCauchySeq` in any rectangular
metric space. -/
theorem isBvThetaCauchy_iff_rectangularMetric {ρ : E → E → ℝ}
    (hρ : RectangularMetric.IsRectangularMetric ρ) {u : ℕ → E} :
    IsBvThetaCauchy ρ u ↔ RectangularMetric.IsCauchySeq ρ u := by
  rw [isBvThetaCauchy_iff_forall_pair (isBvThetaMetric_two_one_iff.mpr hρ),
    RectangularMetric.isCauchySeq_def]

/-- Equivalence between `IsBvThetaComplete` and `RectangularMetric.IsComplete` in any rectangular
metric space. -/
theorem isBvThetaComplete_iff_rectangularMetric {ρ : E → E → ℝ}
    (hρ : RectangularMetric.IsRectangularMetric ρ) :
    IsBvThetaComplete ρ ↔ RectangularMetric.IsComplete ρ := by
  rw [isBvThetaComplete_iff, RectangularMetric.isComplete_def]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rcases h u ((isBvThetaCauchy_iff_rectangularMetric hρ).mpr hu) with ⟨x, hx⟩
    exact ⟨x, (bvThetaConvergesTo_iff_rectangularMetric hρ).mp hx⟩
  · rcases h u ((isBvThetaCauchy_iff_rectangularMetric hρ).mp hu) with ⟨x, hx⟩
    exact ⟨x, (bvThetaConvergesTo_iff_rectangularMetric hρ).mpr hx⟩

/-- On a metric space, `BvThetaConvergesTo dist u x` agrees with `Tendsto u atTop (nhds x)`. -/
theorem bvThetaConvergesTo_dist_iff [MetricSpace E] {u : ℕ → E} {x : E} :
    BvThetaConvergesTo (dist : E → E → ℝ) u x ↔ Tendsto u atTop (nhds x) :=
  (bvThetaConvergesTo_iff_bMetric (fun _ _ ↦ dist_nonneg)).trans BMetric.convergesTo_dist_iff

/-- On a metric space, `IsBvThetaCauchy dist u` agrees with `CauchySeq u`. -/
theorem isBvThetaCauchy_dist_iff [MetricSpace E] {u : ℕ → E} :
    IsBvThetaCauchy (dist : E → E → ℝ) u ↔ CauchySeq u :=
  (isBvThetaCauchy_iff_bMetric isBvThetaMetric_one_one_dist).trans BMetric.isCauchySeq_dist_iff

/-- On a metric space, `IsBvThetaComplete dist` agrees with `CompleteSpace E`. -/
theorem isBvThetaComplete_dist_iff [MetricSpace E] :
    IsBvThetaComplete (dist : E → E → ℝ) ↔ CompleteSpace E :=
  (isBvThetaComplete_iff_bMetric isBvThetaMetric_one_one_dist).trans BMetric.isComplete_dist_iff

end Bridges

/-! ### Lemmas 1 and 2 and Shared Orbit-Limit Helpers -/

section CoreLemmas

variable {E : Type*}

private lemma exists_lt_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0))
    (hnn : ∀ n, 0 ≤ f n) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, f n < ε := by
  rcases (_root_.Metric.tendsto_atTop.mp hf) ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)] at h

private lemma tendsto_step_of_cauchy {v : ℕ} {θ ρ : E → E → ℝ} {u : ℕ → E}
    (hρ : IsBvThetaMetric v θ ρ) (hcauchy : IsBvThetaCauchy ρ u) :
    Tendsto (fun n ↦ ρ (u n) (u (n + 1))) atTop (nhds 0) := by
  rw [_root_.Metric.tendsto_atTop]
  intro ε hε
  rcases (isBvThetaCauchy_iff.mp hcauchy) ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ.nonneg _ _)]
  exact hN n hn 1 zero_lt_one

private lemma step_contraction_pow {ρ : E → E → ℝ} {S : E → E} {u₀ : E} {c : ℝ} (hc0 : 0 ≤ c)
    (hstep : ∀ n : ℕ, ρ (S^[n + 2] u₀) (S^[n + 1] u₀) ≤ c * ρ (S^[n + 1] u₀) (S^[n] u₀))
    (n k : ℕ) :
    ρ (S^[n + k + 1] u₀) (S^[n + k] u₀) ≤ c ^ k * ρ (S^[n + 1] u₀) (S^[n] u₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : n + (k + 1) + 1 = (n + k) + 2 := by omega
    have h2 : n + (k + 1) = (n + k) + 1 := by omega
    rw [h1, h2, pow_succ', mul_assoc]
    exact (hstep (n + k)).trans (mul_le_mul_of_nonneg_left ih hc0)

/-- **Lemma 1** (`arXiv:1806.02663v1`): if a Picard orbit $u_n = S^n u_0$ in a
$b_v(\theta)$ metric space satisfies $u_n \ne u_{n+1}$ and
$\rho(u_{n+2}, u_{n+1}) \le c \rho(u_{n+1}, u_n)$ for all $n \in \mathbb{N}$ with $c \in [0, 1)$,
then all iterates $u_n$ are pairwise distinct. -/
theorem orbit_injective_of_step_contraction {v : ℕ} {θ ρ : E → E → ℝ} {S : E → E} {u₀ : E}
    {c : ℝ} (hρ : IsBvThetaMetric v θ ρ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hne : ∀ n : ℕ, S^[n] u₀ ≠ S^[n + 1] u₀)
    (hstep : ∀ n : ℕ, ρ (S^[n + 2] u₀) (S^[n + 1] u₀) ≤ c * ρ (S^[n + 1] u₀) (S^[n] u₀)) :
    Function.Injective (fun n : ℕ ↦ S^[n] u₀) := by
  have hlt : ∀ {n m : ℕ}, n < m → S^[n] u₀ ≠ S^[m] u₀ := by
    intro n m hnm heq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
    have hnext : S^[n + 1] u₀ = S^[n + k + 1] u₀ := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
    have hle := step_contraction_pow hc0 hstep n k
    rw [← hnext, ← heq] at hle
    have hstrict := mul_lt_mul_of_pos_right (pow_lt_one₀ hc0 hc1 (by omega : k ≠ 0))
      (hρ.pos_of_ne (hne n).symm)
    linarith
  intro n m heq
  rcases lt_trichotomy n m with h | rfl | h
  · exact absurd heq (hlt h)
  · rfl
  · exact absurd heq.symm (hlt h)

private lemma recurrence_iterate {ρ : E → E → ℝ} {u : ℕ → E} {c k₁ k₂ : ℝ} (hc0 : 0 ≤ c)
    (hrec : ∀ m n : ℕ,
      ρ (u (m + 1)) (u (n + 1)) ≤ c * ρ (u m) (u n) + k₁ * c ^ (m + 1) + k₂ * c ^ (n + 1))
    (m n k : ℕ) :
    ρ (u (m + k)) (u (n + k)) ≤
      c ^ k * ρ (u m) (u n) + (k : ℝ) * (k₁ * c ^ (m + k) + k₂ * c ^ (n + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hrec (m + k) (n + k)
    have hmul := mul_le_mul_of_nonneg_left ih hc0
    have hm : m + (k + 1) = (m + k) + 1 := by omega
    have hn : n + (k + 1) = (n + k) + 1 := by omega
    rw [hm, hn, pow_succ' c k, pow_succ' c (m + k), pow_succ' c (n + k), Nat.cast_add,
      Nat.cast_one]
    have hring : c * (c ^ k * ρ (u m) (u n) + (k : ℝ) * (k₁ * c ^ (m + k) + k₂ * c ^ (n + k))) +
        k₁ * c ^ (m + k + 1) + k₂ * c ^ (n + k + 1) =
        c * c ^ k * ρ (u m) (u n) +
          ((k : ℝ) + 1) * (k₁ * (c * c ^ (m + k)) + k₂ * (c * c ^ (n + k))) := by
      rw [pow_succ' c (m + k), pow_succ' c (n + k)]; ring
    linarith

private lemma pow_le_of_le_of_lt_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {a b : ℕ} (hab : a ≤ b) :
    c ^ b ≤ c ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hc0 a) (pow_le_one₀ hc0 hc1.le)

private lemma recurrence_lag_bound {ρ : E → E → ℝ} {u : ℕ → E} {c k₁ k₂ : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hk₂ : 0 ≤ k₂)
    (hrec : ∀ m n : ℕ,
      ρ (u (m + 1)) (u (n + 1)) ≤ c * ρ (u m) (u n) + k₁ * c ^ (m + 1) + k₂ * c ^ (n + 1))
    (n p : ℕ) :
    ρ (u n) (u (n + p)) ≤ c ^ n * ρ (u 0) (u p) + (k₁ + k₂) * ((n : ℝ) * c ^ n) := by
  have hiter := recurrence_iterate hc0 hrec 0 p n
  rw [zero_add, add_comm p n] at hiter
  have hmul : (n : ℝ) * (k₂ * c ^ (n + p)) ≤ (n : ℝ) * (k₂ * c ^ n) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_of_le_of_lt_one hc0 hc1 (Nat.le_add_right n p)) hk₂)
      (Nat.cast_nonneg n)
  have hdist : (n : ℝ) * (k₁ * c ^ n + k₂ * c ^ n) = (k₁ + k₂) * ((n : ℝ) * c ^ n) := by ring
  linarith

private lemma tendsto_mul_pow_of_lt_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * c ^ n) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    simp [zero_pow (by omega : n ≠ 0)]
  · let r : ℝ := (1 + c) / 2
    have hr_pos : 0 < r := by positivity
    have hr1 : r < 1 := by dsimp only [r]; linarith
    let q : ℝ := c / r
    have hq_pos : 0 < q := div_pos hc_pos hr_pos
    have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by dsimp only [r]; linarith)
    let δ : ℝ := 1 / q - 1
    have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hq_pos).mpr hq1)
    refine squeeze_zero (fun n ↦ by positivity) (g := fun n : ℕ ↦ (1 / δ) * r ^ n) (fun n ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr1).const_mul (1 / δ))
    rcases Nat.eq_zero_or_pos n with rfl | _
    · simp [hδ.le]
    · have hbern : 1 + (n : ℝ) * δ ≤ (1 / q) ^ n := by
        have h := one_add_mul_le_pow (a := δ) (by linarith) n
        have h1δ : 1 + δ = 1 / q := by dsimp only [δ]; ring
        rwa [h1δ] at h
      have hmul1 : (1 + (n : ℝ) * δ) * q ^ n ≤ 1 := by
        calc (1 + (n : ℝ) * δ) * q ^ n
            ≤ (1 / q) ^ n * q ^ n := mul_le_mul_of_nonneg_right hbern (pow_nonneg hq_pos.le n)
          _ = (1 / q * q) ^ n := (mul_pow _ _ _).symm
          _ = 1 := by rw [one_div_mul_cancel hq_pos.ne', one_pow]
      have hnq_le : (n : ℝ) * q ^ n ≤ 1 / δ :=
        (le_div_iff₀ hδ).mpr (by linarith [pow_pos hq_pos n])
      have hcr : c ^ n = q ^ n * r ^ n := by
        rw [← mul_pow]; congr 1; exact (div_mul_cancel₀ c hr_pos.ne').symm
      rw [hcr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnq_le (pow_nonneg hr_pos.le n)

/-- **Lemma 2** (`arXiv:1806.02663v1`): if an injective sequence $(u_n)$ in a
$b_v(\theta)$ metric space with bounded $\theta$ satisfies
$\rho(u_{m+1}, u_{n+1}) \le c \rho(u_m, u_n) + k_1 c^{m+1} + k_2 c^{n+1}$ for all $m, n \in
\mathbb{N}$ with $c \in [0, 1)$ and $k_1, k_2 \ge 0$, then $(u_n)$ is Cauchy.
(The symmetric $c^{m+1}, c^{n+1}$ inhomogeneous term matches lines 1004, 1016, 1039, and 1348 of
the source proof and also subsumes the printed $k_1 c^{m+1} + k_2 c^{m+1}$ of eq. `(2.1)` via
$k_1' = k_1 + k_2, k_2' = 0$.) -/
theorem isBvThetaCauchy_of_recurrence {v : ℕ} {θ ρ : E → E → ℝ} {u : ℕ → E} {c k₁ k₂ : ℝ}
    (hρ : IsBvThetaMetric v θ ρ) (hb : IsThetaBounded θ) (hinj : Function.Injective u)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hrec : ∀ m n : ℕ,
      ρ (u (m + 1)) (u (n + 1)) ≤ c * ρ (u m) (u n) + k₁ * c ^ (m + 1) + k₂ * c ^ (n + 1)) :
    IsBvThetaCauchy ρ u := by
  have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  have hnpow0 := tendsto_mul_pow_of_lt_one hc0 hc1
  rcases isThetaBounded_iff.mp hb with ⟨M₀, hM₀⟩
  let M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hM : ∀ x y, θ x y ≤ M := fun x y ↦ (hM₀ x y).trans (le_max_right 1 M₀)
  rcases eq_or_lt_of_le hρ.one_le_v with rfl | hv2
  · -- Case `v = 1`
    have hext : IsExtendedBMetric θ ρ := isBvThetaMetric_one_iff.mp hρ
    rcases exists_lt_of_tendsto_zero (by simpa using hpow0.const_mul (M ^ 2))
      (fun k ↦ by positivity) (by norm_num : (0 : ℝ) < 1 / 2) with ⟨k₀, hk₀⟩
    let n₀ : ℕ := max 1 k₀
    have hn₀_lt : M ^ 2 * c ^ n₀ < 1 / 2 := hk₀ n₀ (le_max_right 1 k₀)
    let f : ℕ → ℝ := fun j ↦ c ^ j * ρ (u 0) (u n₀) + (k₁ + k₂) * ((j : ℝ) * c ^ j)
    have hf_le : ∀ j, ρ (u j) (u (j + n₀)) ≤ f j :=
      fun j ↦ recurrence_lag_bound hc0 hc1 hk₂ hrec j n₀
    have hf0 : Tendsto f atTop (nhds 0) := by
      simpa [f] using (hpow0.mul_const (ρ (u 0) (u n₀))).add (hnpow0.const_mul (k₁ + k₂))
    have hrem0 : Tendsto (fun j : ℕ ↦ M ^ 2 * (n₀ : ℝ) * (k₁ + k₂) * c ^ j) atTop (nhds 0) := by
      simpa using hpow0.const_mul (M ^ 2 * (n₀ : ℝ) * (k₁ + k₂))
    rw [isBvThetaCauchy_iff]
    intro ε hε
    rcases exists_lt_of_tendsto_zero hf0 (fun j ↦ (hρ.nonneg _ _).trans (hf_le j))
      (div_pos hε (by positivity : (0 : ℝ) < 8 * M ^ 2)) with ⟨N₁, hN₁⟩
    rcases exists_lt_of_tendsto_zero hrem0 (fun j ↦ by positivity)
      (by linarith : 0 < ε / 8) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn p _ ↦ ?_⟩
    let m := n + p
    have hfn := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hfm := hN₁ m ((le_max_left N₁ N₂).trans (hn.trans (Nat.le_add_right n p)))
    have hrem_n := hN₂ n ((le_max_right N₁ N₂).trans hn)
    have htri1 : ρ (u n) (u m) ≤ M * (ρ (u n) (u (n + n₀)) + ρ (u (n + n₀)) (u m)) :=
      (hext.triangle (u n) (u (n + n₀)) (u m)).trans
        (mul_le_mul_of_nonneg_right (hM _ _) (add_nonneg (hρ.nonneg _ _) (hρ.nonneg _ _)))
    have htri2 : ρ (u (n + n₀)) (u m) ≤
        M * (ρ (u (n + n₀)) (u (m + n₀)) + ρ (u m) (u (m + n₀))) := by
      rw [← hρ.symm (u (m + n₀)) (u m)]
      exact (hext.triangle (u (n + n₀)) (u (m + n₀)) (u m)).trans
        (mul_le_mul_of_nonneg_right (hM _ _) (add_nonneg (hρ.nonneg _ _) (hρ.nonneg _ _)))
    have hmid : ρ (u (n + n₀)) (u (m + n₀)) ≤
        c ^ n₀ * ρ (u n) (u m) + (n₀ : ℝ) * (k₁ + k₂) * c ^ n := by
      have hiter := recurrence_iterate hc0 hrec n m n₀
      have h1 : k₁ * c ^ (n + n₀) + k₂ * c ^ (m + n₀) ≤ (k₁ + k₂) * c ^ n := by
        rw [add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_of_le_of_lt_one hc0 hc1 (Nat.le_add_right n n₀)) hk₁)
          (mul_le_mul_of_nonneg_left (pow_le_of_le_of_lt_one hc0 hc1 (by omega : n ≤ m + n₀)) hk₂)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n₀)
      have h3 : (n₀ : ℝ) * ((k₁ + k₂) * c ^ n) = (n₀ : ℝ) * (k₁ + k₂) * c ^ n :=
        (mul_assoc _ _ _).symm
      linarith
    have hcomb : ρ (u n) (u m) ≤ M * f n + (M ^ 2 * c ^ n₀) * ρ (u n) (u m) +
        (M ^ 2 * (n₀ : ℝ) * (k₁ + k₂) * c ^ n) + M ^ 2 * f m := by
      linarith [mul_le_mul_of_nonneg_left (hf_le n) hMpos.le,
        mul_le_mul_of_nonneg_left (hf_le m) (sq_nonneg M),
        mul_le_mul_of_nonneg_left htri2 hMpos.le,
        mul_le_mul_of_nonneg_left hmid (sq_nonneg M)]
    have hhalf := mul_le_mul_of_nonneg_right hn₀_lt.le (hρ.nonneg (u n) (u m))
    have hcancel : M ^ 2 * (ε / (8 * M ^ 2)) = ε / 8 := by field_simp [hMpos.ne']
    have hM_le_M2 : M ≤ M ^ 2 := by nlinarith
    have hMfn : M * f n < ε / 8 := by
      have hle := mul_le_mul_of_nonneg_right hM_le_M2 ((hρ.nonneg _ _).trans (hf_le n))
      linarith [mul_lt_mul_of_pos_left hfn (sq_pos_of_pos hMpos)]
    have hM2fm : M ^ 2 * f m < ε / 8 := by
      linarith [mul_lt_mul_of_pos_left hfm (sq_pos_of_pos hMpos)]
    linarith
  · -- Case `v ≥ 2`: write `v = k + 2` and use strictly increasing indices when `p > n₀`
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hv2)
    rcases exists_lt_of_tendsto_zero (by simpa using hpow0.const_mul M)
      (fun r ↦ by positivity) (by norm_num : (0 : ℝ) < 1 / 2) with ⟨r₀, hr₀⟩
    let n₀ : ℕ := max (k + 2) r₀
    have hn₀_ge : k + 2 ≤ n₀ := le_max_left _ _
    have hn₀_lt : M * c ^ n₀ < 1 / 2 := hr₀ n₀ (le_max_right _ _)
    let C₀ : ℝ := ∑ q ∈ Finset.range (n₀ + 1), ρ (u 0) (u q)
    let g : ℕ → ℝ := fun j ↦ c ^ j * C₀ + (k₁ + k₂) * ((j : ℝ) * c ^ j)
    have hg_le : ∀ j q, q ≤ n₀ → ρ (u j) (u (j + q)) ≤ g j := fun j q hq ↦ by
      have h0q : ρ (u 0) (u q) ≤ C₀ := Finset.single_le_sum (fun x _ ↦ hρ.nonneg (u 0) (u x))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
      dsimp only [g]
      linarith [recurrence_lag_bound hc0 hc1 hk₂ hrec j q,
        mul_le_mul_of_nonneg_left h0q (pow_nonneg hc0 j)]
    have hg0 : Tendsto g atTop (nhds 0) := by
      simpa [g] using (hpow0.mul_const C₀).add (hnpow0.const_mul (k₁ + k₂))
    have hrem0 : Tendsto (fun j : ℕ ↦ (n₀ : ℝ) * (k₁ + k₂) * c ^ j) atTop (nhds 0) := by
      simpa using hpow0.const_mul ((n₀ : ℝ) * (k₁ + k₂))
    rw [isBvThetaCauchy_iff]
    intro ε hε
    let δ : ℝ := min ε (ε / (4 * M * ((k : ℝ) + 3)))
    have hδ : 0 < δ := lt_min hε (div_pos hε (by positivity))
    rcases exists_lt_of_tendsto_zero hg0 (fun j ↦ (hρ.nonneg _ _).trans (hg_le j 0 (by omega)))
      hδ with ⟨N₁, hN₁⟩
    rcases exists_lt_of_tendsto_zero hrem0 (fun j ↦ by positivity) hδ with ⟨N₂, hN₂⟩
    have hg_lt : ∀ j ≥ max N₁ N₂, g j < δ := fun j hj ↦ hN₁ j ((le_max_left _ _).trans hj)
    have hrem_lt : ∀ j ≥ max N₁ N₂, (n₀ : ℝ) * (k₁ + k₂) * c ^ j < δ :=
      fun j hj ↦ hN₂ j ((le_max_right _ _).trans hj)
    refine ⟨max N₁ N₂, fun n hn p _ ↦ ?_⟩
    by_cases hp_le : p ≤ n₀
    · exact (hg_le n p hp_le).trans_lt ((hg_lt n hn).trans_le (min_le_left _ _))
    · push Not at hp_le
      let m := n + p
      let idx : Fin (k + 2) → ℕ := fun i ↦
        if i.val < k then n + i.val + 1 else if i.val = k then n + n₀ else m + n₀
      have hstrict : StrictMono idx := fun i j hij ↦ by
        have := i.isLt; have := j.isLt; have : i.val < j.val := hij
        dsimp only [idx]; split_ifs <;> omega
      let z : Fin (k + 2) → E := fun i ↦ u (idx i)
      have hpoly := hρ.polygon (u := u n) (w := u m) (z := z) (hinj.comp hstrict.injective)
        (fun i ↦ hinj.ne (by have := i.isLt; dsimp only [idx]; split_ifs <;> omega))
        (fun i ↦ hinj.ne (by have := i.isLt; dsimp only [idx]; split_ifs <;> omega))
      have hfirst : ρ (u n) (z 0) < δ := by
        by_cases h0 : 0 < k
        · have hz0 : z 0 = u (n + 1) := by simp [z, idx, h0]
          rw [hz0]; exact (hg_le n 1 (by omega)).trans_lt (hg_lt n hn)
        · have hk0 : k = 0 := by omega
          have hz0 : z 0 = u (n + n₀) := by simp [z, idx, hk0]
          rw [hz0]; exact (hg_le n n₀ le_rfl).trans_lt (hg_lt n hn)
      have hlast : ρ (z (Fin.last (k + 1))) (u m) < δ := by
        have hidx_last : idx (Fin.last (k + 1)) = m + n₀ := by
          dsimp only [idx, Fin.val_last]; split_ifs <;> omega
        dsimp only [z]
        rw [hidx_last, hρ.symm (u (m + n₀)) (u m)]
        exact (hg_le m n₀ le_rfl).trans_lt (hg_lt m (hn.trans (Nat.le_add_right n p)))
      have hmid_sum : ∑ j : Fin k, ρ (z j.castSucc.castSucc) (z j.castSucc.succ) ≤
          (k : ℝ) * δ := by
        calc ∑ j : Fin k, ρ (z j.castSucc.castSucc) (z j.castSucc.succ)
            ≤ ∑ _ : Fin k, δ := Finset.sum_le_sum fun j _ ↦ by
              have hj := j.isLt
              have h1 : idx j.castSucc.castSucc = n + j.val + 1 := by simp [idx, hj]
              have h2 : idx j.castSucc.succ = (n + j.val + 1) +
                  (if j.val + 1 < k then 1 else n₀ - j.val - 1) := by
                dsimp only [idx, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
              dsimp only [z]; rw [h1, h2]
              exact ((hg_le _ _ (by split_ifs <;> omega)).trans_lt (hg_lt _ (by omega))).le
          _ = (k : ℝ) * δ := by simp
      have hbridge : ρ (z (Fin.last k).castSucc) (z (Fin.last k).succ) <
          c ^ n₀ * ρ (u n) (u m) + δ := by
        have h1 : idx (Fin.last k).castSucc = n + n₀ := by
          dsimp only [idx, Fin.val_castSucc, Fin.val_last]; split_ifs <;> omega
        have h2 : idx (Fin.last k).succ = m + n₀ := by
          dsimp only [idx, Fin.val_succ, Fin.val_last]; split_ifs <;> omega
        dsimp only [z]; rw [h1, h2]
        have hiter := recurrence_iterate hc0 hrec n m n₀
        have hk_le : k₁ * c ^ (n + n₀) + k₂ * c ^ (m + n₀) ≤ (k₁ + k₂) * c ^ n := by
          rw [add_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_of_le_of_lt_one hc0 hc1 (Nat.le_add_right n n₀)) hk₁)
            (mul_le_mul_of_nonneg_left
              (pow_le_of_le_of_lt_one hc0 hc1 (by omega : n ≤ m + n₀)) hk₂)
        have hmul := mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg n₀)
        have h3 : (n₀ : ℝ) * ((k₁ + k₂) * c ^ n) = (n₀ : ℝ) * (k₁ + k₂) * c ^ n :=
          (mul_assoc _ _ _).symm
        linarith [hrem_lt n hn]
      have hchain : chainSum ρ (k + 2) (u n) (u m) z <
          ((k : ℝ) + 3) * δ + c ^ n₀ * ρ (u n) (u m) := by
        rw [chainSum_succ_eq_sum ρ (k + 1) (u n) (u m) z, Fin.sum_univ_castSucc]
        linarith
      have hpoly' : ρ (u n) (u m) <
          M * ((k : ℝ) + 3) * δ + (M * c ^ n₀) * ρ (u n) (u m) := by
        calc ρ (u n) (u m) ≤ θ (u n) (u m) * chainSum ρ (k + 2) (u n) (u m) z := hpoly
          _ ≤ M * chainSum ρ (k + 2) (u n) (u m) z :=
              mul_le_mul_of_nonneg_right (hM _ _) (chainSum_nonneg hρ.nonneg _ _ _ _)
          _ < M * (((k : ℝ) + 3) * δ + c ^ n₀ * ρ (u n) (u m)) :=
              mul_lt_mul_of_pos_left hchain hMpos
          _ = M * ((k : ℝ) + 3) * δ + (M * c ^ n₀) * ρ (u n) (u m) := by ring
      have hhalf := mul_le_mul_of_nonneg_right hn₀_lt.le (hρ.nonneg (u n) (u m))
      have hδ_bound : 2 * M * ((k : ℝ) + 3) * δ ≤ ε / 2 := by
        calc 2 * M * ((k : ℝ) + 3) * δ
            ≤ 2 * M * ((k : ℝ) + 3) * (ε / (4 * M * ((k : ℝ) + 3))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε / 2 := by
              have hne : M * ((k : ℝ) + 3) ≠ 0 := by positivity
              field_simp [hne]; ring
      linarith

private lemma eventually_ne_of_injective {u : ℕ → E} (hinj : Function.Injective u) (x : E) :
    ∃ N : ℕ, ∀ n ≥ N, u n ≠ x := by
  by_cases hex : ∃ i, u i = x
  · rcases hex with ⟨i, rfl⟩
    exact ⟨i + 1, fun n hn heq ↦ by have := hinj heq; omega⟩
  · push Not at hex
    exact ⟨0, fun n _ ↦ hex n⟩

private lemma isFixedPt_of_orbit_tendsto {v : ℕ} {θ ρ : E → E → ℝ} {S : E → E} {u : ℕ → E}
    {x : E} {c_self : ℝ} {a : ℕ → ℝ} (hρ : IsBvThetaMetric v θ ρ)
    (horbit : ∀ n, u (n + 1) = S (u n)) (hinj : Function.Injective u)
    (hconv : BvThetaConvergesTo ρ u x)
    (hstep0 : Tendsto (fun n ↦ ρ (u n) (u (n + 1))) atTop (nhds 0))
    (hc_lt : c_self * θ x (S x) < 1) (ha0 : Tendsto a atTop (nhds 0))
    (hS_bound : ∀ n, ρ (S (u n)) (S x) ≤ a n + c_self * ρ x (S x)) :
    Function.IsFixedPt S x := by
  by_contra hne
  have hxS : x ≠ S x := Ne.symm hne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ.one_le_v
  rcases eventually_ne_of_injective hinj x with ⟨N₁, hN₁⟩
  rcases eventually_ne_of_injective hinj (S x) with ⟨N₂, hN₂⟩
  have hconv0 := (bvThetaConvergesTo_iff_tendsto hρ.nonneg).mp hconv
  let tail : ℕ → ℝ := fun n ↦
    θ x (S x) * (ρ (u (n + 1)) x +
      (∑ i : Fin k, ρ (u (n + 1 + i.val)) (u (n + 1 + i.val + 1))) + a (n + k))
  have htail0 : Tendsto tail atTop (nhds 0) := by
    have h1 := hconv0.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n ↦ ∑ i : Fin k, ρ (u (n + 1 + i.val)) (u (n + 1 + i.val + 1)))
        atTop (nhds 0) := by
      suffices ∀ s : Finset (Fin k),
          Tendsto (fun n ↦ ∑ i ∈ s, ρ (u (n + 1 + i.val)) (u (n + 1 + i.val + 1)))
            atTop (nhds 0) from this Finset.univ
      intro s
      refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
      have hi_step : Tendsto (fun n ↦ ρ (u (n + 1 + i.val)) (u (n + 1 + i.val + 1)))
          atTop (nhds 0) := by
        simpa only [Function.comp_def, add_assoc] using
          hstep0.comp (tendsto_add_atTop_nat (1 + i.val))
      simpa [Finset.sum_insert hi] using hi_step.add ih
    have h3 := ha0.comp (tendsto_add_atTop_nat k)
    simpa [tail] using ((h1.add h2).add h3).const_mul (θ x (S x))
  have hle_ev : ∀ᶠ n in atTop, (1 - c_self * θ x (S x)) * ρ x (S x) ≤ tail n := by
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    let z : Fin (k + 1) → E := fun i ↦ u (n + 1 + i.val)
    have hpoly := hρ.polygon_ne hxS (fun i j hij ↦ Fin.ext (by have := hinj hij; omega))
      (fun i ↦ hN₁ _ (by omega)) (fun i ↦ hN₂ _ (by omega)) (z := z)
    rw [chainSum_succ_eq_sum ρ k x (S x) z] at hpoly
    have hz0 : ρ x (z 0) = ρ (u (n + 1)) x := by
      dsimp only [z, Fin.val_zero]; rw [add_zero, hρ.symm]
    have hz_mid : (∑ i : Fin k, ρ (z i.castSucc) (z i.succ)) =
        ∑ i : Fin k, ρ (u (n + 1 + i.val)) (u (n + 1 + i.val + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [z, Fin.val_castSucc, Fin.val_succ]
        rw [show n + 1 + (i.val + 1) = n + 1 + i.val + 1 by omega]
    have hz_last : ρ (z (Fin.last k)) (S x) ≤ a (n + k) + c_self * ρ x (S x) := by
      dsimp only [z, Fin.val_last]
      rw [show n + 1 + k = (n + k) + 1 by omega, horbit (n + k)]
      exact hS_bound (n + k)
    rw [hz0, hz_mid] at hpoly
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add_left hz_last
        (ρ (u (n + 1)) x + ∑ i : Fin k, ρ (u (n + 1 + i.val)) (u (n + 1 + i.val + 1))))
      (hρ.theta_pos x (S x)).le
    dsimp only [tail]
    linarith
  have hle0 : (1 - c_self * θ x (S x)) * ρ x (S x) ≤ 0 := ge_of_tendsto htail0 hle_ev
  have hpos : 0 < (1 - c_self * θ x (S x)) * ρ x (S x) :=
    mul_pos (by linarith) (hρ.pos_of_ne hxS)
  linarith

private lemma orbit_eventually_const_of_eq_succ {S : E → E} {u₀ : E} {n₀ : ℕ}
    (heq : S^[n₀] u₀ = S^[n₀ + 1] u₀) :
    Function.IsFixedPt S (S^[n₀] u₀) ∧ ∀ d : ℕ, S^[n₀ + d] u₀ = S^[n₀] u₀ := by
  have hfp : Function.IsFixedPt S (S^[n₀] u₀) := by
    rw [Function.IsFixedPt, ← Function.iterate_succ_apply' S n₀ u₀, ← heq]
  refine ⟨hfp, fun d ↦ ?_⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n₀ + (d + 1) = (n₀ + d) + 1 by omega, Function.iterate_succ_apply', ih, hfp.eq]

end CoreLemmas

/-! ### Theorem 4 and Remark 5: Banach Contractions -/

section BanachBvTheta

variable {E : Type*}

/-- **Theorem 4** (`arXiv:1806.02663v1`): every Banach contraction $S : E \to E$
with constant $c \in [0, 1)$ on a nonempty complete $b_v(\theta)$ metric space with bounded
control function $\theta$ admits a unique fixed point. -/
theorem existsUnique_fixedPt_banach_bvTheta [Nonempty E] {v : ℕ} {θ ρ : E → E → ℝ} {S : E → E}
    {c : ℝ} (hρ : IsBvThetaMetric v θ ρ) (hb : IsThetaBounded θ) (hc : IsBvThetaComplete ρ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hS : ∀ u w, ρ (S u) (S w) ≤ c * ρ u w) :
    ∃! u : E, Function.IsFixedPt S u := by
  have huniq : ∀ x y : E, Function.IsFixedPt S x → Function.IsFixedPt S y → x = y := by
    intro x y hx hy
    by_contra hxy
    have hle : ρ x y ≤ c * ρ x y :=
      calc ρ x y = ρ (S x) (S y) := by rw [hx.eq, hy.eq]
        _ ≤ c * ρ x y := hS x y
    linarith [mul_lt_mul_of_pos_right hc1 (hρ.pos_of_ne hxy)]
  obtain ⟨u₀⟩ := ‹Nonempty E›
  let u : ℕ → E := fun n ↦ S^[n] u₀
  by_cases hex : ∃ n, u n = u (n + 1)
  · rcases hex with ⟨n₀, hn₀⟩
    have hfp := (orbit_eventually_const_of_eq_succ hn₀).1
    exact ⟨u n₀, hfp, fun y hy ↦ huniq y (u n₀) hy hfp⟩
  · push Not at hex
    have hinj : Function.Injective u := orbit_injective_of_step_contraction hρ hc0 hc1 hex
      fun n ↦ by
        rw [Function.iterate_succ_apply' S (n + 1) u₀, Function.iterate_succ_apply' S n u₀]
        exact hS _ _
    have hcauchy : IsBvThetaCauchy ρ u :=
      isBvThetaCauchy_of_recurrence hρ hb hinj hc0 hc1 le_rfl le_rfl fun m n ↦ by
        dsimp only [u]
        rw [Function.iterate_succ_apply' S m u₀, Function.iterate_succ_apply' S n u₀]
        simpa using hS (S^[m] u₀) (S^[n] u₀)
    rcases (isBvThetaComplete_iff.mp hc) u hcauchy with ⟨x, hx⟩
    have hconv0 := (bvThetaConvergesTo_iff_tendsto hρ.nonneg).mp hx
    have hfp : Function.IsFixedPt S x :=
      isFixedPt_of_orbit_tendsto hρ (fun n ↦ Function.iterate_succ_apply' S n u₀) hinj hx
        (tendsto_step_of_cauchy hρ hcauchy) (c_self := 0) (a := fun n ↦ c * ρ (u n) x) (by simp)
        (by simpa using hconv0.const_mul c) (fun n ↦ by simp [hS (u n) x])
    exact ⟨x, hfp, fun y hy ↦ huniq y x hy hfp⟩

/-- Remark 5(1): specialization of Theorem 4 at $v = 1$ and $\theta \equiv 1$, recovering the
classical Banach fixed point theorem in complete metric spaces. -/
theorem existsUnique_fixedPt_banach_metric [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {S : E → E} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hS : ∀ u w, dist (S u) (S w) ≤ c * dist u w) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_banach_bvTheta isBvThetaMetric_one_one_dist ⟨1, fun _ _ ↦ le_rfl⟩
    (isBvThetaComplete_dist_iff.mpr ‹CompleteSpace E›) hc0 hc1 hS

/-- Remark 5(2): specialization of Theorem 4 at constant $\theta \equiv s$ ($s \ge 1$), recovering
the Banach contraction principle in complete $b_v(s)$ metric spaces (Mitrović–Radenović,
Theorem 2.1). -/
theorem existsUnique_fixedPt_banach_bvS [Nonempty E] {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    {S : E → E} {c : ℝ} (hρ : IsBvSMetric v s ρ) (hc : IsBvThetaComplete ρ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hS : ∀ u w, ρ (S u) (S w) ≤ c * ρ u w) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_banach_bvTheta (isBvThetaMetric_const_of_isBvSMetric hρ)
    ⟨s, fun _ _ ↦ le_rfl⟩ hc hc0 hc1 hS

/-- Remark 5(3): specialization of Theorem 4 at $v = 1$ and $\theta \equiv s$, recovering the
Banach contraction principle in complete $b$-metric spaces. -/
theorem existsUnique_fixedPt_banach_bMetric [Nonempty E] {s : ℝ} {ρ : E → E → ℝ} {S : E → E}
    {c : ℝ} (hρ : BMetric.IsBMetric s ρ) (hc : BMetric.IsComplete ρ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hS : ∀ u w, ρ (S u) (S w) ≤ c * ρ u w) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_banach_bvTheta (isBvThetaMetric_one_const_of_isBMetric hρ)
    ⟨s, fun _ _ ↦ le_rfl⟩
    ((isBvThetaComplete_iff_bMetric (isBvThetaMetric_one_const_of_isBMetric hρ)).mpr hc)
    hc0 hc1 hS

/-- Remark 5(4): specialization of Theorem 4 at $v = 2$ and $\theta \equiv s$, recovering the
Banach contraction principle in complete rectangular $b$-metric spaces (Mitrović, Theorem 2.1;
George et al.). -/
theorem existsUnique_fixedPt_banach_rectangularBMetric [Nonempty E] {s : ℝ} {ρ : E → E → ℝ}
    {S : E → E} {c : ℝ} (hρ : IsRectangularBMetric s ρ) (hc : IsBvThetaComplete ρ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hS : ∀ u w, ρ (S u) (S w) ≤ c * ρ u w) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_banach_bvS (isBvSMetric_two_iff.mpr hρ) hc hc0 hc1 hS

/-- Remark 5(5): specialization of Theorem 4 at $\theta \equiv 1$, recovering Branciari's fixed
point theorem in complete $v$-generalized metric spaces. -/
theorem existsUnique_fixedPt_banach_vGeneralizedMetric [Nonempty E] {v : ℕ} {ρ : E → E → ℝ}
    {S : E → E} {c : ℝ} (hρ : IsVGeneralizedMetric v ρ) (hc : IsBvThetaComplete ρ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hS : ∀ u w, ρ (S u) (S w) ≤ c * ρ u w) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_banach_bvS (isBvSMetric_one_right_iff.mpr hρ) hc hc0 hc1 hS

end BanachBvTheta

/-! ### Theorem 5: Counterexamples, Repaired Theorem, and Remark 6 -/

section WeakContractiveBvTheta

/-- Discrete `{0, 1}`-valued distance on `Bool`, forming a complete $b_v(1)$ metric space for
every $v \ge 1$. -/
def boolDiscreteDist (a b : Bool) : ℝ := if a = b then 0 else 1

lemma boolDiscreteDist_def (a b : Bool) :
    boolDiscreteDist a b = if a = b then 0 else 1 := rfl
@[simp, grind =] lemma boolDiscreteDist_apply (a b : Bool) :
    boolDiscreteDist a b = if a = b then 0 else 1 := rfl

/-- Counterexample 5A to the literal statement of Theorem 5 (lines 1150–1172):
for every $v \ge 1$, `(Bool, boolDiscreteDist)` with $\theta \equiv 1$ (bounded!),
$S = \mathrm{Bool.not}$, and $\psi(t) = \max(0, t - 1)$ satisfies all stated hypotheses of
Theorem 5 (continuous, nondecreasing, maps $[0, \infty)$ onto $[0, \infty)$, $\psi(0) = 0$,
$\lim_{t \to \infty} \psi(t) = \infty$, and weak contractivity), yet $S$ has no fixed point
because $\psi(1) = 0$ fails $\psi(t) > 0$ for $t > 0$. -/
theorem counterexample_weakContractive_missing_pos {v : ℕ} (hv : 1 ≤ v) :
    let θ : Bool → Bool → ℝ := fun _ _ ↦ 1
    let ψ : ℝ → ℝ := fun t ↦ max 0 (t - 1)
    IsBvThetaMetric v θ boolDiscreteDist ∧
      IsThetaBounded θ ∧
      IsBvThetaComplete boolDiscreteDist ∧
      MapsTo ψ (Ici 0) (Ici 0) ∧
      SurjOn ψ (Ici 0) (Ici 0) ∧
      ContinuousOn ψ (Ici 0) ∧
      MonotoneOn ψ (Ici 0) ∧
      ψ 0 = 0 ∧
      Tendsto ψ atTop atTop ∧
      (∀ u w : Bool,
        boolDiscreteDist (!u) (!w) ≤ boolDiscreteDist u w - ψ (boolDiscreteDist u w)) ∧
      ∀ u : Bool, ¬ Function.IsFixedPt Bool.not u := by
  dsimp only
  refine ⟨?_, ⟨1, fun _ _ ↦ le_rfl⟩, ?_, fun t _ ↦ le_max_left 0 (t - 1), ?_,
    (continuous_const.max (continuous_id.sub continuous_const)).continuousOn,
    fun a _ b _ hab ↦ max_le_max le_rfl (sub_le_sub_right hab 1), by norm_num, ?_,
    fun u w ↦ by cases u <;> cases w <;> norm_num [boolDiscreteDist_apply],
    fun u ↦ by cases u <;> decide⟩
  · refine ⟨hv, fun _ _ ↦ le_rfl, fun a b ↦ by cases a <;> cases b <;> norm_num,
      fun a b ↦ by cases a <;> cases b <;> simp,
      fun a b ↦ by cases a <;> cases b <;> rfl, fun u w z huw _ hzu hzw ↦ ?_⟩
    have h0 := hzu ⟨0, hv⟩
    have h1 := hzw ⟨0, hv⟩
    cases u <;> cases w <;> cases z ⟨0, hv⟩ <;> simp_all
  · rw [isBvThetaComplete_iff]
    intro u hu
    rcases (isBvThetaCauchy_iff.mp hu) 1 zero_lt_one with ⟨n₀, hn₀⟩
    refine ⟨u n₀, bvThetaConvergesTo_iff.mpr fun ε hε ↦ ⟨n₀, fun n hn ↦ ?_⟩⟩
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simpa [boolDiscreteDist_apply] using hε
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      have hlt1 := hn₀ n₀ le_rfl p (by omega)
      have heq : u (n₀ + p) = u n₀ := by
        cases hA : u n₀ <;> cases hB : u (n₀ + p) <;> simp_all [boolDiscreteDist_apply]
      simpa [heq, boolDiscreteDist_apply] using hε
  · refine fun y hy ↦ ⟨y + 1, ?_, by simp [max_eq_right (mem_Ici.mp hy)]⟩
    have hy0 : 0 ≤ y := hy
    exact mem_Ici.mpr (by linarith)
  · exact tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B + 1, fun t ht ↦
      le_trans (by linarith) (le_max_right 0 (t - 1))⟩

/-- Unbounded control function $\theta(u, w) = 4^{\max(u, w)}$ on $\mathbb{N}$ witnessing that
boundedness of $\theta$ is indispensable in Theorems 4 and 5 for every $v \ge 1$. -/
noncomputable def unboundedTheta (u w : ℕ) : ℝ := (4 : ℝ) ^ max u w

lemma unboundedTheta_def (u w : ℕ) : unboundedTheta u w = (4 : ℝ) ^ max u w := rfl
@[simp, grind =] lemma unboundedTheta_apply (u w : ℕ) :
    unboundedTheta u w = (4 : ℝ) ^ max u w := rfl

/-- Complete $b_v(\theta)$ distance $\rho(u, w) = 4^{\max(u, w)} / 8^{\min(u, w)}$ ($u \ne w$) on
$\mathbb{N}$ under which the fixed-point-free shift $S(n) = n + 1$ satisfies
$\rho(n + 1, m + 1) = \frac{1}{2} \rho(n, m)$. -/
noncomputable def unboundedDist (u w : ℕ) : ℝ :=
  if u = w then 0 else (4 : ℝ) ^ max u w / (8 : ℝ) ^ min u w

lemma unboundedDist_def (u w : ℕ) :
    unboundedDist u w = if u = w then 0 else (4 : ℝ) ^ max u w / (8 : ℝ) ^ min u w := rfl
@[simp, grind =] lemma unboundedDist_apply (u w : ℕ) :
    unboundedDist u w = if u = w then 0 else (4 : ℝ) ^ max u w / (8 : ℝ) ^ min u w := rfl

private lemma inv_pow_le_unboundedDist_left {a b : ℕ} (hab : a ≠ b) :
    1 / (8 : ℝ) ^ a ≤ unboundedDist a b := by
  simp only [unboundedDist_apply, hab, ↓reduceIte]
  exact div_le_div₀ (by positivity) (one_le_pow₀ (by norm_num)) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (min_le_left a b))

/-- For every $v \ge 1$, `(ℕ, unboundedDist)` is a $b_v(\theta)$ metric space with control function
`unboundedTheta`. -/
theorem isBvThetaMetric_unboundedDist {v : ℕ} (hv : 1 ≤ v) :
    IsBvThetaMetric v unboundedTheta unboundedDist := by
  have hnonneg : ∀ a b, 0 ≤ unboundedDist a b := fun a b ↦ by
    simp only [unboundedDist_apply]; split_ifs <;> positivity
  have hsymm : ∀ a b, unboundedDist a b = unboundedDist b a := fun a b ↦ by
    simp only [unboundedDist_apply, max_comm a b, min_comm a b, eq_comm]
  refine ⟨hv, fun u w ↦ by simp only [unboundedTheta_apply]; exact one_le_pow₀ (by norm_num),
    hnonneg, fun u w ↦ by
      simp only [unboundedDist_apply]
      split_ifs with h
      · simp [h]
      · exact ⟨fun h0 ↦ absurd h0 (by positivity), fun h' ↦ absurd h' h⟩,
    hsymm, fun u w z huw _ hzu hzw ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hv
  have hchain_min : 1 / (8 : ℝ) ^ min u w ≤ chainSum unboundedDist (k + 1) u w z := by
    rcases min_choice u w with hmin | hmin
    · rw [hmin, chainSum_succ]
      linarith [inv_pow_le_unboundedDist_left (hzu 0).symm,
        chainSum_nonneg hnonneg k (z 0) w (fun i ↦ z i.succ)]
    · rw [hmin, chainSum_snoc]
      have hlast : 1 / (8 : ℝ) ^ w ≤ unboundedDist (z (Fin.last k)) w := by
        rw [hsymm]; exact inv_pow_le_unboundedDist_left (hzw (Fin.last k)).symm
      linarith [chainSum_nonneg hnonneg k u (z (Fin.last k)) (fun i ↦ z i.castSucc)]
  have hmul := mul_le_mul_of_nonneg_left hchain_min
    (by simp only [unboundedTheta_apply]; positivity : 0 ≤ unboundedTheta u w)
  simp only [unboundedTheta_apply, unboundedDist_apply, huw, ↓reduceIte] at hmul ⊢
  rwa [div_eq_mul_one_div]

/-- `(ℕ, unboundedDist)` is $b_v(\theta)$-complete (every Cauchy sequence in `(ℕ, unboundedDist)`
is bounded and therefore eventually constant). -/
theorem isBvThetaComplete_unboundedDist : IsBvThetaComplete unboundedDist := by
  rw [isBvThetaComplete_iff]
  intro x hx
  rcases (isBvThetaCauchy_iff.mp hx) 1 zero_lt_one with ⟨N, hN⟩
  have hbdd : ∀ m ≥ N, x m ≤ 2 * x N := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · omega
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      by_contra hgt
      push Not at hgt
      have hne : x N ≠ x (N + p) := by omega
      have hlt1 := hN N le_rfl p (by omega)
      simp only [unboundedDist_apply, hne, ↓reduceIte, min_eq_left (by omega : x N ≤ x (N + p)),
        max_eq_right (by omega : x N ≤ x (N + p))] at hlt1
      have hpow4 : 4 * (4 : ℝ) ^ (2 * x N) ≤ (4 : ℝ) ^ x (N + p) := by
        simpa [pow_succ'] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hgt
      have hpow16 : (8 : ℝ) ^ x N ≤ (4 : ℝ) ^ (2 * x N) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      have hdiv : 1 < (4 : ℝ) ^ x (N + p) / (8 : ℝ) ^ x N :=
        (one_lt_div (by positivity)).mpr (by linarith [show (0 : ℝ) < (8 : ℝ) ^ x N by positivity])
      linarith
  rcases (isBvThetaCauchy_iff.mp hx) (1 / (8 : ℝ) ^ (2 * x N)) (by positivity) with ⟨M, hM⟩
  let K := max N M
  have hev_const : ∀ n ≥ K, x n = x K := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rfl
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      by_contra hne
      have hlt_eps := hM K (le_max_right N M) p (by omega)
      have hge := inv_pow_le_unboundedDist_left (Ne.symm hne)
      have hge' : 1 / (8 : ℝ) ^ (2 * x N) ≤ 1 / (8 : ℝ) ^ x K :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (hbdd K (le_max_left N M)))
      linarith
  refine ⟨x K, bvThetaConvergesTo_iff.mpr fun ε hε ↦ ⟨K, fun n hn ↦ ?_⟩⟩
  simpa [hev_const n hn, unboundedDist_apply] using hε

/-- `unboundedTheta` is unbounded on $\mathbb{N}$. -/
theorem not_isThetaBounded_unboundedTheta : ¬ IsThetaBounded unboundedTheta := by
  have h4 : ∀ n : ℕ, (n : ℝ) ≤ (4 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ', Nat.cast_add, Nat.cast_one]
      linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 4)]
  rintro ⟨M, hM⟩
  rcases exists_nat_gt M with ⟨n, hn⟩
  have hle := hM n 0
  simp only [unboundedTheta_apply, max_eq_left (Nat.zero_le n)] at hle
  linarith [h4 n]

/-- Counterexample 5B to the literal statement of Theorem 5 (lines 1150–1172) and
indispensability of bounded $\theta$ in Theorem 4: for every $v \ge 1$, `(ℕ, unboundedDist)` with
`unboundedTheta` is a complete $b_v(\theta)$ metric space on which $S(n) = n + 1$ satisfies
$\rho(Su, Sw) = \frac{1}{2} \rho(u, w) = \rho(u, w) - \psi(\rho(u, w))$ for $\psi(t) = t / 2$
(continuous, strictly increasing, $\psi(0) = 0$, $\psi(t) > 0$ on $(0, \infty)$, onto $[0, \infty)$,
$\lim_{t \to \infty} \psi(t) = \infty$), yet $S$ has no fixed point. -/
theorem counterexample_weakContractive_unbounded_theta {v : ℕ} (hv : 1 ≤ v) :
    let ψ : ℝ → ℝ := fun t ↦ t / 2
    IsBvThetaMetric v unboundedTheta unboundedDist ∧
      ¬ IsThetaBounded unboundedTheta ∧
      IsBvThetaComplete unboundedDist ∧
      MapsTo ψ (Ici 0) (Ici 0) ∧
      SurjOn ψ (Ici 0) (Ici 0) ∧
      ContinuousOn ψ (Ici 0) ∧
      MonotoneOn ψ (Ici 0) ∧
      ψ 0 = 0 ∧
      (∀ t > 0, 0 < ψ t) ∧
      Tendsto ψ atTop atTop ∧
      (∀ u w : ℕ, unboundedDist (u + 1) (w + 1) = (1 / 2) * unboundedDist u w) ∧
      (∀ u w : ℕ,
        unboundedDist (u + 1) (w + 1) ≤ unboundedDist u w - ψ (unboundedDist u w)) ∧
      ∀ u : ℕ, ¬ Function.IsFixedPt Nat.succ u := by
  dsimp only
  have hhalf : ∀ u w : ℕ, unboundedDist (u + 1) (w + 1) = (1 / 2) * unboundedDist u w := by
    intro u w
    by_cases huw : u = w
    · subst huw; simp [unboundedDist_apply]
    · have huw1 : u + 1 ≠ w + 1 := by omega
      have hmax : max (u + 1) (w + 1) = max u w + 1 := by omega
      have hmin : min (u + 1) (w + 1) = min u w + 1 := by omega
      simp only [unboundedDist_apply, huw, huw1, ↓reduceIte, hmax, hmin, pow_succ']
      ring
  refine ⟨isBvThetaMetric_unboundedDist hv, not_isThetaBounded_unboundedTheta,
    isBvThetaComplete_unboundedDist, fun t ht ↦ div_nonneg (mem_Ici.mp ht) (by norm_num),
    fun y hy ↦ ⟨2 * y, mul_nonneg (by norm_num) (mem_Ici.mp hy), by ring⟩,
    (continuous_id.div_const 2).continuousOn,
    fun a _ b _ hab ↦ div_le_div_of_nonneg_right hab (by norm_num), by norm_num,
    fun t ht ↦ half_pos ht,
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨2 * B, fun t ht ↦ by linarith⟩,
    hhalf, fun u w ↦ by linarith [hhalf u w], fun u hu ↦ Nat.succ_ne_self u hu⟩

private lemma exists_min_pos_ge (P : ℕ → Prop) :
    ∀ p₀, 0 < p₀ → P p₀ → ∃ p, 0 < p ∧ P p ∧ ∀ q, 0 < q → q < p → ¬ P q := fun p₀ ↦
  Nat.strong_induction_on p₀ fun p ih hp hPp ↦ by
    by_cases hall : ∀ q, 0 < q → q < p → ¬ P q
    · exact ⟨p, hp, hPp, hall⟩
    · push Not at hall
      rcases hall with ⟨q, hq_pos, hq_lt, hPq⟩
      exact ih q hq_lt hq_pos hPq

/-- **Repaired Theorem 5** (`arXiv:1806.02663v1`): let $(E, \rho)$ be a nonempty
complete $b_v(\theta)$ metric space with bounded control function $\theta$, and let $S : E \to E$
satisfy $\rho(Su, Sw) \le \rho(u, w) - \psi(\rho(u, w))$ for a function $\psi : \mathbb{R} \to
\mathbb{R}$ that is nondecreasing on $[0, \infty)$ with $\psi(0) = 0$ and $\psi(t) > 0$ for all
$t > 0$. Then $S$ admits a unique fixed point. -/
theorem existsUnique_fixedPt_weakContractive_bvTheta {E : Type*} [Nonempty E] {v : ℕ}
    {θ ρ : E → E → ℝ} {S : E → E} {ψ : ℝ → ℝ} (hρ : IsBvThetaMetric v θ ρ)
    (hb : IsThetaBounded θ) (hc : IsBvThetaComplete ρ) (hmono : MonotoneOn ψ (Ici 0))
    (hψ0 : ψ 0 = 0) (hψpos : ∀ t > 0, 0 < ψ t)
    (hS : ∀ u w, ρ (S u) (S w) ≤ ρ u w - ψ (ρ u w)) :
    ∃! u : E, Function.IsFixedPt S u := by
  have hψ_nonneg : ∀ t ≥ 0, 0 ≤ ψ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hψ0]
    · exact (hψpos t hpos).le
  have huniq : ∀ x y : E, Function.IsFixedPt S x → Function.IsFixedPt S y → x = y := by
    intro x y hx hy
    by_contra hxy
    have hle : ρ x y ≤ ρ x y - ψ (ρ x y) :=
      calc ρ x y = ρ (S x) (S y) := by rw [hx.eq, hy.eq]
        _ ≤ ρ x y - ψ (ρ x y) := hS x y
    linarith [hψpos _ (hρ.pos_of_ne hxy)]
  obtain ⟨u₀⟩ := ‹Nonempty E›
  let u : ℕ → E := fun n ↦ S^[n] u₀
  have horbit : ∀ n, u (n + 1) = S (u n) := fun n ↦ Function.iterate_succ_apply' S n u₀
  by_cases hex : ∃ n, u n = u (n + 1)
  · rcases hex with ⟨n₀, hn₀⟩
    have hfp := (orbit_eventually_const_of_eq_succ hn₀).1
    exact ⟨u n₀, hfp, fun y hy ↦ huniq y (u n₀) hy hfp⟩
  · push Not at hex
    have hanti : StrictAnti (fun n ↦ ρ (u n) (u (n + 1))) :=
      strictAnti_nat_of_succ_lt fun n ↦ by
        have hle : ρ (u (n + 1)) (u (n + 2)) ≤ ρ (u n) (u (n + 1)) - ψ (ρ (u n) (u (n + 1))) :=
          calc ρ (u (n + 1)) (u (n + 2)) = ρ (S (u n)) (S (u (n + 1))) := by
                rw [horbit (n + 1), horbit n]
            _ ≤ ρ (u n) (u (n + 1)) - ψ (ρ (u n) (u (n + 1))) := hS (u n) (u (n + 1))
        linarith [hψpos _ (hρ.pos_of_ne (hex n))]
    have hinj : Function.Injective u := by
      intro n m heq
      have hnext : u (n + 1) = u (m + 1) := by rw [horbit, horbit, heq]
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · have hstrict : ρ (u m) (u (m + 1)) < ρ (u n) (u (n + 1)) := hanti hlt
        rw [heq, hnext] at hstrict; exact absurd hstrict (lt_irrefl _)
      · rfl
      · have hstrict : ρ (u n) (u (n + 1)) < ρ (u m) (u (m + 1)) := hanti hgt
        rw [heq, hnext] at hstrict; exact absurd hstrict (lt_irrefl _)
    have hlag0 : ∀ q : ℕ, Tendsto (fun n ↦ ρ (u n) (u (n + q))) atTop (nhds 0) := by
      intro q
      let α : ℕ → ℝ := fun n ↦ ρ (u n) (u (n + q))
      have hα_step : ∀ n, α (n + 1) ≤ α n - ψ (α n) := fun n ↦ by
        dsimp only [α]
        rw [show n + 1 + q = (n + q) + 1 by omega, horbit n, horbit (n + q)]
        exact hS (u n) (u (n + q))
      have hα_anti : Antitone α := antitone_nat_of_succ_le fun n ↦ by
        linarith [hα_step n, hψ_nonneg (α n) (hρ.nonneg _ _)]
      have hbdd : BddBelow (range α) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hρ.nonneg _ _⟩
      have hlim := tendsto_atTop_ciInf hα_anti hbdd
      set L := ⨅ n, α n
      have hL_nonneg : 0 ≤ L := le_ciInf fun n ↦ hρ.nonneg _ _
      have hL_eq0 : L = 0 := by
        by_contra hL_ne
        have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
        have hψL_pos : 0 < ψ L := hψpos L hL_pos
        have hiter : ∀ N : ℕ, α N ≤ α 0 - (N : ℝ) * ψ L := fun N ↦ by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Nat.cast_add, Nat.cast_one]
            linarith [hα_step N, hmono hL_nonneg (hρ.nonneg _ _) (ciInf_le hbdd N)]
        rcases exists_nat_gt (α 0 / ψ L) with ⟨N, hN⟩
        linarith [(div_lt_iff₀ hψL_pos).mp hN, hiter N, hρ.nonneg (u N) (u (N + q))]
      rwa [hL_eq0] at hlim
    have hunif_lag : ∀ (Q : ℕ) {δ : ℝ}, 0 < δ → ∃ K : ℕ, ∀ j ≥ K, ∀ q ≤ Q,
        ρ (u j) (u (j + q)) < δ := by
      intro Q δ hδ
      have hall : ∀ q : Fin (Q + 1), ∀ᶠ j in atTop, ρ (u j) (u (j + q.val)) < δ := fun q ↦ by
        rcases exists_lt_of_tendsto_zero (hlag0 q.val) (fun _ ↦ hρ.nonneg _ _) hδ with ⟨K, hK⟩
        exact eventually_atTop.mpr ⟨K, hK⟩
      rcases eventually_atTop.mp (eventually_all.mpr hall) with ⟨K, hK⟩
      exact ⟨K, fun j hj q hq ↦ hK j hj ⟨q, Nat.lt_succ_of_le hq⟩⟩
    have hback : ∀ {ε : ℝ}, 0 < ε → ∀ N a b : ℕ, ε ≤ ρ (u (a + N)) (u (b + N)) →
        ε + (N : ℝ) * ψ ε ≤ ρ (u a) (u b) := by
      intro ε hε N
      induction N with
      | zero => intro a b hab; simpa using hab
      | succ N ih =>
        intro a b hab
        rw [show a + (N + 1) = (a + 1) + N by omega,
          show b + (N + 1) = (b + 1) + N by omega] at hab
        have hprev := ih (a + 1) (b + 1) hab
        have hstep : ρ (u (a + 1)) (u (b + 1)) ≤ ρ (u a) (u b) - ψ (ρ (u a) (u b)) := by
          rw [horbit a, horbit b]; exact hS (u a) (u b)
        have hge_eps : ε ≤ ρ (u a) (u b) := by
          linarith [mul_nonneg (Nat.cast_nonneg N) (hψpos ε hε).le,
            hψ_nonneg (ρ (u a) (u b)) (hρ.nonneg _ _)]
        rw [Nat.cast_add, Nat.cast_one]
        linarith [hmono hε.le (hρ.nonneg _ _) hge_eps]
    have hcauchy : IsBvThetaCauchy ρ u := by
      by_contra hnot
      rw [isBvThetaCauchy_iff] at hnot
      push Not at hnot
      rcases hnot with ⟨ε, hε, hbad⟩
      rcases isThetaBounded_iff.mp hb with ⟨M₀, hM₀⟩
      let M : ℝ := max 1 M₀
      have hM1 : 1 ≤ M := le_max_left 1 M₀
      have hMpos : 0 < M := zero_lt_one.trans_le hM1
      have hM : ∀ x y, θ x y ≤ M := fun x y ↦ (hM₀ x y).trans (le_max_right 1 M₀)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ.one_le_v
      have hψε : 0 < ψ ε := hψpos ε hε
      rcases exists_nat_gt ((M ^ 2 * ε + 1) / ψ ε) with ⟨N₀, hN₀⟩
      let N : ℕ := max N₀ (k + 2)
      have hN_ge : k + 2 ≤ N := le_max_right _ _
      have hN_big : M ^ 2 * ε + 1 < (N : ℝ) * ψ ε := by
        linarith [(div_lt_iff₀ hψε).mp hN₀,
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left N₀ (k + 2))) hψε.le]
      let Q : ℕ := N + k + 2
      let δ : ℝ := min ε (1 / (4 * M ^ 2 * ((k : ℝ) + 2)))
      have hδ_pos : 0 < δ := lt_min hε (div_pos zero_lt_one (by positivity))
      rcases hunif_lag Q hδ_pos with ⟨K, hK⟩
      rcases hbad (K + N) with ⟨n, hn, p₀, hp₀_pos, hp₀_ge⟩
      rcases exists_min_pos_ge (fun p ↦ ε ≤ ρ (u n) (u (n + p))) p₀ hp₀_pos hp₀_ge with
        ⟨p, hp_pos, hp_ge, hp_min⟩
      have hp_gt_Q : Q < p := by
        by_contra hle; push Not at hle
        linarith [(hK n (by omega) p hle).trans_le (min_le_left _ _)]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp_pos
      have hr_lt_eps : ρ (u n) (u (n + r)) < ε := by
        linarith [hp_min r (by omega) (by omega)]
      let a : ℕ := n - N
      have ha_eq : a + N = n := Nat.sub_add_cancel (by omega)
      have hlow : M ^ 2 * ε + 1 < ρ (u a) (u (a + r + 1)) := by
        have hnp : (a + r + 1) + N = n + (r + 1) := by omega
        linarith [hback hε N a (a + r + 1) (by rwa [ha_eq, hnp])]
      let idx₁ : Fin (k + 1) → ℕ := fun i ↦ if i.val < k then a + i.val + 1 else a + N
      have hstrict₁ : StrictMono idx₁ := fun i j hij ↦ by
        have := i.isLt; have := j.isLt; have : i.val < j.val := hij
        dsimp only [idx₁]; split_ifs <;> omega
      let z₁ : Fin (k + 1) → E := fun i ↦ u (idx₁ i)
      have hpoly₁ := hρ.polygon (u := u a) (w := u (a + r + 1)) (z := z₁)
        (hinj.comp hstrict₁.injective)
        (fun i ↦ hinj.ne (by have := i.isLt; dsimp only [idx₁]; split_ifs <;> omega))
        (fun i ↦ hinj.ne (by have := i.isLt; dsimp only [idx₁]; split_ifs <;> omega))
      have hz₁_first : ρ (u a) (z₁ 0) < δ := by
        by_cases h0 : 0 < k
        · have hz0 : z₁ 0 = u (a + 1) := by simp [z₁, idx₁, h0]
          rw [hz0]; exact hK a (by omega) 1 (by omega)
        · have hz0 : z₁ 0 = u (a + N) := by simp [z₁, idx₁, h0]
          rw [hz0]; exact hK a (by omega) N (by omega)
      have hz₁_mid : ∑ i : Fin k, ρ (z₁ i.castSucc) (z₁ i.succ) ≤ (k : ℝ) * δ := by
        calc ∑ i : Fin k, ρ (z₁ i.castSucc) (z₁ i.succ)
            ≤ ∑ _ : Fin k, δ := Finset.sum_le_sum fun i _ ↦ by
              have hi := i.isLt
              let q_lag : ℕ := if i.val + 1 < k then 1 else N - i.val - 1
              have h1 : idx₁ i.castSucc = a + i.val + 1 := by simp [idx₁, hi]
              have h2 : idx₁ i.succ = (a + i.val + 1) + q_lag := by
                dsimp only [idx₁, q_lag, Fin.val_succ]; split_ifs <;> omega
              have hq_le : q_lag ≤ Q := by dsimp only [q_lag]; split_ifs <;> omega
              dsimp only [z₁]; rw [h1, h2]
              exact (hK (a + i.val + 1) (by omega) q_lag hq_le).le
          _ = (k : ℝ) * δ := by simp
      have hbound₁ : ρ (u a) (u (a + r + 1)) ≤
          M * (((k : ℝ) + 1) * δ + ρ (u (a + N)) (u (a + r + 1))) := by
        have hz₁_last : z₁ (Fin.last k) = u (a + N) := by simp [z₁, idx₁]
        rw [chainSum_succ_eq_sum ρ k (u a) (u (a + r + 1)) z₁, hz₁_last] at hpoly₁
        exact hpoly₁.trans <| (mul_le_mul_of_nonneg_right (hM _ _)
          (add_nonneg (add_nonneg (hρ.nonneg _ _) (Finset.sum_nonneg fun _ _ ↦ hρ.nonneg _ _))
            (hρ.nonneg _ _))).trans (mul_le_mul_of_nonneg_left (by linarith) hMpos.le)
      let z₂ : Fin (k + 1) → E := fun i ↦ u (a + N + r + i.val)
      have hpoly₂ := hρ.polygon (u := u (a + N)) (w := u (a + r + 1)) (z := z₂)
        (fun i j hij ↦ Fin.ext (by have := hinj hij; omega))
        (fun i ↦ hinj.ne (by omega)) (fun i ↦ hinj.ne (by omega))
      have hz₂_first : ρ (u (a + N)) (z₂ 0) < ε := by
        have hz0 : z₂ 0 = u (n + r) := congrArg u (by dsimp only [Fin.val_zero]; omega)
        rwa [ha_eq, hz0]
      have hz₂_mid : ∑ i : Fin k, ρ (z₂ i.castSucc) (z₂ i.succ) ≤ (k : ℝ) * δ := by
        calc ∑ i : Fin k, ρ (z₂ i.castSucc) (z₂ i.succ)
            ≤ ∑ _ : Fin k, δ := Finset.sum_le_sum fun i _ ↦ by
              dsimp only [z₂, Fin.val_castSucc, Fin.val_succ]
              rw [show a + N + r + (i.val + 1) = (a + N + r + i.val) + 1 by omega]
              exact (hK (a + N + r + i.val) (by omega) 1 (by omega)).le
          _ = (k : ℝ) * δ := by simp
      have hz₂_last : ρ (z₂ (Fin.last k)) (u (a + r + 1)) < δ := by
        dsimp only [z₂, Fin.val_last]
        rw [hρ.symm, show a + N + r + k = (a + r + 1) + (N + k - 1) by omega]
        exact hK (a + r + 1) (by omega) (N + k - 1) (by omega)
      have hbound₂ : ρ (u (a + N)) (u (a + r + 1)) ≤ M * (ε + ((k : ℝ) + 1) * δ) := by
        rw [chainSum_succ_eq_sum ρ k (u (a + N)) (u (a + r + 1)) z₂] at hpoly₂
        exact hpoly₂.trans <| (mul_le_mul_of_nonneg_right (hM _ _)
          (add_nonneg (add_nonneg (hρ.nonneg _ _) (Finset.sum_nonneg fun _ _ ↦ hρ.nonneg _ _))
            (hρ.nonneg _ _))).trans (mul_le_mul_of_nonneg_left (by linarith) hMpos.le)
      have hM_le_M2 : M ≤ M ^ 2 := by nlinarith
      have hcomb : ρ (u a) (u (a + r + 1)) ≤ M ^ 2 * ε + 2 * M ^ 2 * ((k : ℝ) + 1) * δ := by
        linarith [mul_le_mul_of_nonneg_left hbound₂ hMpos.le,
          mul_le_mul_of_nonneg_right hM_le_M2 (show 0 ≤ ((k : ℝ) + 1) * δ by positivity)]
      have hsmall : 2 * M ^ 2 * ((k : ℝ) + 1) * δ < 1 := by
        have hle1 := mul_le_mul_of_nonneg_left
          (min_le_right ε (1 / (4 * M ^ 2 * ((k : ℝ) + 2))))
          (show 0 ≤ 2 * M ^ 2 * ((k : ℝ) + 1) by positivity)
        have hle2 : 2 * M ^ 2 * ((k : ℝ) + 1) * (1 / (4 * M ^ 2 * ((k : ℝ) + 2))) ≤
            2 * M ^ 2 * ((k : ℝ) + 2) * (1 / (4 * M ^ 2 * ((k : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_pos_of_pos hMpos]) (by positivity)
        have heq : 2 * M ^ 2 * ((k : ℝ) + 2) * (1 / (4 * M ^ 2 * ((k : ℝ) + 2))) = 1 / 2 := by
          have hne : M ^ 2 * ((k : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hne]; ring
        linarith
      linarith
    rcases (isBvThetaComplete_iff.mp hc) u hcauchy with ⟨x, hx⟩
    have hfp : Function.IsFixedPt S x :=
      isFixedPt_of_orbit_tendsto hρ horbit hinj hx (hlag0 1) (c_self := 0)
        (a := fun n ↦ ρ (u n) x) (by simp) ((bvThetaConvergesTo_iff_tendsto hρ.nonneg).mp hx)
        fun n ↦ by
          simp only [zero_mul, add_zero]
          linarith [hS (u n) x, hψ_nonneg (ρ (u n) x) (hρ.nonneg _ _)]
    exact ⟨x, hfp, fun y hy ↦ huniq y x hy hfp⟩

/-- Remark 6(5): specialization of repaired Theorem 5 at $v = 1$ and $\theta \equiv s$, giving the
weak contraction fixed point theorem in complete $b$-metric spaces. -/
theorem existsUnique_fixedPt_weakContractive_bMetric {E : Type*} [Nonempty E] {s : ℝ}
    {ρ : E → E → ℝ} {S : E → E} {ψ : ℝ → ℝ} (hρ : BMetric.IsBMetric s ρ)
    (hc : BMetric.IsComplete ρ) (hmono : MonotoneOn ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hψpos : ∀ t > 0, 0 < ψ t) (hS : ∀ u w, ρ (S u) (S w) ≤ ρ u w - ψ (ρ u w)) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_weakContractive_bvTheta (isBvThetaMetric_one_const_of_isBMetric hρ)
    ⟨s, fun _ _ ↦ le_rfl⟩
    ((isBvThetaComplete_iff_bMetric (isBvThetaMetric_one_const_of_isBMetric hρ)).mpr hc)
    hmono hψ0 hψpos hS

/-- Remark 6(5) at $s = 1$: Rhoades's weak contraction fixed point theorem in complete metric
spaces. -/
theorem existsUnique_fixedPt_weakContractive_metric {E : Type*} [MetricSpace E] [CompleteSpace E]
    [Nonempty E] {S : E → E} {ψ : ℝ → ℝ} (hmono : MonotoneOn ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hψpos : ∀ t > 0, 0 < ψ t) (hS : ∀ u w, dist (S u) (S w) ≤ dist u w - ψ (dist u w)) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_weakContractive_bMetric isBMetric_one_dist
    (BMetric.isComplete_dist_iff.mpr ‹CompleteSpace E›) hmono hψ0 hψpos hS

end WeakContractiveBvTheta

/-! ### Theorem 6 and Remark 7: Reich Fixed Point Theorem -/

section ReichBvTheta

variable {E : Type*}

private lemma reich_symm_bound {v : ℕ} {θ ρ : E → E → ℝ} {S : E → E} {α β γ : ℝ}
    (hρ : IsBvThetaMetric v θ ρ)
    (hS : ∀ u w, ρ (S u) (S w) ≤ α * ρ u w + β * ρ u (S u) + γ * ρ w (S w)) (y x : E) :
    ρ (S y) (S x) ≤ α * ρ y x + max β γ * ρ y (S y) + min β γ * ρ x (S x) := by
  by_cases hβγ : β ≤ γ
  · rw [min_eq_left hβγ, max_eq_right hβγ, hρ.symm (S y) (S x), ← hρ.symm x y]
    linarith [hS x y]
  · push Not at hβγ
    rw [min_eq_right hβγ.le, max_eq_left hβγ.le]
    exact hS y x

private lemma min_mul_theta_lt_one {v : ℕ} {θ ρ : E → E → ℝ} {S : E → E} {β γ : ℝ}
    (hρ : IsBvThetaMetric v θ ρ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hΓ : ∀ u : E, min β γ < 1 / max (θ u (S u)) (θ (S u) u)) (x : E) :
    min β γ * θ x (S x) < 1 :=
  (mul_le_mul_of_nonneg_left (le_max_left (θ x (S x)) (θ (S x) x)) (le_min hβ hγ)).trans_lt
    ((lt_div_iff₀ ((hρ.theta_pos x (S x)).trans_le (le_max_left _ _))).mp (hΓ x))

/-- **Theorem 6** (`arXiv:1806.02663v1`): Reich's fixed point theorem on a
nonempty complete $b_v(\theta)$ metric space with bounded $\theta$. Under
$\rho(Su, Sw) \le \alpha \rho(u, w) + \beta \rho(u, Su) + \gamma \rho(w, Sw)$ with
$\alpha, \beta, \gamma \ge 0$, $\alpha + \beta + \gamma < 1$, and
$\min\{\beta, \gamma\} < 1 / \max\{\theta(u, Su), \theta(Su, u)\}$ for all $u \in E$, $S$ has a
unique fixed point $u^*$ and every Picard sequence $u_n = S^n u_0$ converges to $u^*$. -/
theorem existsUnique_fixedPt_reich_bvTheta [Nonempty E] {v : ℕ} {θ ρ : E → E → ℝ} {S : E → E}
    {α β γ : ℝ} (hρ : IsBvThetaMetric v θ ρ) (hb : IsThetaBounded θ) (hc : IsBvThetaComplete ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hΓ : ∀ u : E, min β γ < 1 / max (θ u (S u)) (θ (S u) u))
    (hS : ∀ u w, ρ (S u) (S w) ≤ α * ρ u w + β * ρ u (S u) + γ * ρ w (S w)) :
    ∃ u : E, Function.IsFixedPt S u ∧ (∀ w : E, Function.IsFixedPt S w → w = u) ∧
      ∀ u₀ : E, BvThetaConvergesTo ρ (fun n ↦ S^[n] u₀) u := by
  have huniq : ∀ x y : E, Function.IsFixedPt S x → Function.IsFixedPt S y → x = y := by
    intro x y hx hy
    by_contra hxy
    have hle : ρ x y ≤ α * ρ x y := by
      have h := hS x y
      rw [hx.eq, hy.eq, hρ.self x, hρ.self y] at h
      linarith
    linarith [mul_lt_mul_of_pos_right (by linarith : α < 1) (hρ.pos_of_ne hxy)]
  have horbit_lim : ∀ u₀ : E, ∃ x : E, Function.IsFixedPt S x ∧
      BvThetaConvergesTo ρ (fun n ↦ S^[n] u₀) x := by
    intro u₀
    let u : ℕ → E := fun n ↦ S^[n] u₀
    have horbit : ∀ n, u (n + 1) = S (u n) := fun n ↦ Function.iterate_succ_apply' S n u₀
    by_cases hex : ∃ n, u n = u (n + 1)
    · rcases hex with ⟨n₀, hn₀⟩
      rcases orbit_eventually_const_of_eq_succ hn₀ with ⟨hfp, hconst⟩
      refine ⟨u n₀, hfp, bvThetaConvergesTo_iff.mpr fun ε hε ↦ ⟨n₀, fun n hn ↦ ?_⟩⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      simpa [u, hconst d, hρ.self] using hε
    · push Not at hex
      let r : ℝ := (α + γ) / (1 - β)
      have h1β : 0 < 1 - β := by linarith
      have hr0 : 0 ≤ r := div_nonneg (by linarith) h1β.le
      have hr1 : r < 1 := (div_lt_one h1β).mpr (by linarith)
      have hstep : ∀ n : ℕ, ρ (u (n + 2)) (u (n + 1)) ≤ r * ρ (u (n + 1)) (u n) := by
        intro n
        have h := hS (u (n + 1)) (u n)
        rw [← horbit (n + 1), ← horbit n, hρ.symm (u (n + 1)) (u (n + 2)),
          hρ.symm (u n) (u (n + 1))] at h
        dsimp only [r]
        rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
        linarith
      have hinj : Function.Injective u :=
        orbit_injective_of_step_contraction hρ hr0 hr1 hex hstep
      have hstep_pow : ∀ n : ℕ, ρ (u n) (u (n + 1)) ≤ r ^ n * ρ (u 0) (u 1) := fun n ↦ by
        simpa [u, zero_add, hρ.symm] using step_contraction_pow hr0 hstep 0 n
      let c : ℝ := max α r
      have hc0 : 0 ≤ c := le_max_of_le_left hα
      have hc1 : c < 1 := max_lt (by linarith) hr1
      by_cases hc_zero : c = 0
      · have hr_zero : r = 0 := le_antisymm ((le_max_right α r).trans_eq hc_zero) hr0
        have hstep0 := hstep 0
        rw [hr_zero, zero_mul] at hstep0
        exact absurd (hρ.eq_zero_iff.mp (le_antisymm hstep0 (hρ.nonneg _ _))).symm (hex 1)
      · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
        have hscale : ∀ {d : ℝ}, 0 ≤ d → ∀ j : ℕ,
            d * ρ (u j) (u (j + 1)) ≤ (d * ρ (u 0) (u 1) / c) * c ^ (j + 1) := fun {d} hd j ↦ by
          calc d * ρ (u j) (u (j + 1)) ≤ d * (r ^ j * ρ (u 0) (u 1)) :=
                mul_le_mul_of_nonneg_left (hstep_pow j) hd
            _ ≤ d * (c ^ j * ρ (u 0) (u 1)) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 (le_max_right α r) j)
                  (hρ.nonneg _ _)) hd
            _ = (d * ρ (u 0) (u 1) / c) * c ^ (j + 1) := by
                rw [pow_succ']; field_simp [hc_pos.ne']
        have hcauchy : IsBvThetaCauchy ρ u :=
          isBvThetaCauchy_of_recurrence hρ hb hinj hc0 hc1
            (div_nonneg (mul_nonneg hβ (hρ.nonneg _ _)) hc_pos.le)
            (div_nonneg (mul_nonneg hγ (hρ.nonneg _ _)) hc_pos.le) fun m n ↦ by
              have h1 := hS (u m) (u n)
              rw [← horbit m, ← horbit n] at h1
              exact h1.trans (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_right (le_max_left α r) (hρ.nonneg _ _))
                  (hscale hβ m)) (hscale hγ n))
        rcases (isBvThetaComplete_iff.mp hc) u hcauchy with ⟨x, hx⟩
        have hstep0 := tendsto_step_of_cauchy hρ hcauchy
        have hconv0 := (bvThetaConvergesTo_iff_tendsto hρ.nonneg).mp hx
        have ha0 : Tendsto (fun n ↦ α * ρ (u n) x + max β γ * ρ (u n) (u (n + 1)))
            atTop (nhds 0) := by
          simpa using (hconv0.const_mul α).add (hstep0.const_mul (max β γ))
        have hfp : Function.IsFixedPt S x :=
          isFixedPt_of_orbit_tendsto hρ horbit hinj hx hstep0
            (min_mul_theta_lt_one hρ hβ hγ hΓ x) ha0 fun n ↦ by
              rw [horbit n]; exact reich_symm_bound hρ hS (u n) x
        exact ⟨x, hfp, hx⟩
  obtain ⟨u₀⟩ := ‹Nonempty E›
  rcases horbit_lim u₀ with ⟨u_star, hfp_star, _⟩
  refine ⟨u_star, hfp_star, fun w hw ↦ huniq w u_star hw hfp_star, fun y₀ ↦ ?_⟩
  rcases horbit_lim y₀ with ⟨x, hfp_x, hx⟩
  rwa [huniq x u_star hfp_x hfp_star] at hx

/-- Remark 7: specialization of Theorem 6 at constant $\theta \equiv s$ ($s \ge 1$), recovering
Reich's fixed point theorem in complete $b_v(s)$ metric spaces (Mitrović–Radenović, Theorem 2.4). -/
theorem existsUnique_fixedPt_reich_bvS [Nonempty E] {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} {S : E → E}
    {α β γ : ℝ} (hρ : IsBvSMetric v s ρ) (hc : IsBvThetaComplete ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1) (hΓ : min β γ < 1 / s)
    (hS : ∀ u w, ρ (S u) (S w) ≤ α * ρ u w + β * ρ u (S u) + γ * ρ w (S w)) :
    ∃ u : E, Function.IsFixedPt S u ∧ (∀ w : E, Function.IsFixedPt S w → w = u) ∧
      ∀ u₀ : E, BvThetaConvergesTo ρ (fun n ↦ S^[n] u₀) u :=
  existsUnique_fixedPt_reich_bvTheta (isBvThetaMetric_const_of_isBvSMetric hρ)
    ⟨s, fun _ _ ↦ le_rfl⟩ hc hα hβ hγ hsum (fun _ ↦ by simpa using hΓ) hS

end ReichBvTheta

/-! ### Theorem 7 and Remark 8: Generalized Kannan Fixed Point Theorem -/

section KannanBvTheta

variable {E : Type*}

/-- **Theorem 7** (`arXiv:1806.02663v1`): generalized Kannan fixed point theorem on
a nonempty complete $b_v(\theta)$ metric space (without requiring boundedness of $\theta$). Under
$\rho(Su, Sw) \le \beta \rho(u, Su) + \gamma \rho(w, Sw)$ with $\beta, \gamma \ge 0$,
$\beta + \gamma < 1$, and $\min\{\beta, \gamma\} < 1 / \max\{\theta(u, Su), \theta(Su, u)\}$ for
all $u \in E$, $S$ admits a unique fixed point. -/
theorem existsUnique_fixedPt_kannan_bvTheta [Nonempty E] {v : ℕ} {θ ρ : E → E → ℝ} {S : E → E}
    {β γ : ℝ} (hρ : IsBvThetaMetric v θ ρ) (hc : IsBvThetaComplete ρ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : β + γ < 1)
    (hΓ : ∀ u : E, min β γ < 1 / max (θ u (S u)) (θ (S u) u))
    (hS : ∀ u w, ρ (S u) (S w) ≤ β * ρ u (S u) + γ * ρ w (S w)) :
    ∃! u : E, Function.IsFixedPt S u := by
  have huniq : ∀ x y : E, Function.IsFixedPt S x → Function.IsFixedPt S y → x = y := by
    intro x y hx hy
    have h := hS x y
    rw [hx.eq, hy.eq, hρ.self x, hρ.self y] at h
    exact hρ.eq_zero_iff.mp (le_antisymm (by linarith) (hρ.nonneg x y))
  obtain ⟨u₀⟩ := ‹Nonempty E›
  let u : ℕ → E := fun n ↦ S^[n] u₀
  have horbit : ∀ n, u (n + 1) = S (u n) := fun n ↦ Function.iterate_succ_apply' S n u₀
  by_cases hex : ∃ n, u n = u (n + 1)
  · rcases hex with ⟨n₀, hn₀⟩
    have hfp := (orbit_eventually_const_of_eq_succ hn₀).1
    exact ⟨u n₀, hfp, fun y hy ↦ huniq y (u n₀) hy hfp⟩
  · push Not at hex
    let r : ℝ := γ / (1 - β)
    have h1β : 0 < 1 - β := by linarith
    have hr0 : 0 ≤ r := div_nonneg hγ h1β.le
    have hr1 : r < 1 := (div_lt_one h1β).mpr (by linarith)
    have hstep : ∀ n : ℕ, ρ (u (n + 2)) (u (n + 1)) ≤ r * ρ (u (n + 1)) (u n) := by
      intro n
      have h := hS (u (n + 1)) (u n)
      rw [← horbit (n + 1), ← horbit n, hρ.symm (u (n + 1)) (u (n + 2)),
        hρ.symm (u n) (u (n + 1))] at h
      dsimp only [r]
      rw [div_mul_eq_mul_div, le_div_iff₀ h1β]
      linarith
    have hinj : Function.Injective u :=
      orbit_injective_of_step_contraction hρ hr0 hr1 hex hstep
    have hstep_pow : ∀ n : ℕ, ρ (u n) (u (n + 1)) ≤ r ^ n * ρ (u 0) (u 1) := fun n ↦ by
      simpa [u, zero_add, hρ.symm] using step_contraction_pow hr0 hstep 0 n
    have hstep0 : Tendsto (fun n ↦ ρ (u n) (u (n + 1))) atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ hρ.nonneg _ _) hstep_pow <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (ρ (u 0) (u 1))
    have hcauchy : IsBvThetaCauchy ρ u := by
      rw [isBvThetaCauchy_iff_forall_pair hρ]
      intro ε hε
      have hδ : 0 < ε / (2 * (β + γ + 1)) := div_pos hε (by positivity)
      rcases exists_lt_of_tendsto_zero hstep0 (fun _ ↦ hρ.nonneg _ _) hδ with ⟨N, hN⟩
      refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have hbound : ρ (u (m' + 1)) (u (n' + 1)) ≤
          β * ρ (u m') (u (m' + 1)) + γ * ρ (u n') (u (n' + 1)) := by
        rw [horbit m', horbit n']; exact hS (u m') (u n')
      have hmul : β * ρ (u m') (u (m' + 1)) + γ * ρ (u n') (u (n' + 1)) ≤
          (β + γ) * (ε / (2 * (β + γ + 1))) := by
        linarith [mul_le_mul_of_nonneg_left (hN m' (by omega)).le hβ,
          mul_le_mul_of_nonneg_left (hN n' (by omega)).le hγ]
      have h2 : 2 * (β + γ + 1) * (ε / (2 * (β + γ + 1))) = ε := by
        have hne : β + γ + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith [mul_lt_mul_of_pos_right (by linarith : β + γ < 2 * (β + γ + 1)) hδ]
    rcases (isBvThetaComplete_iff.mp hc) u hcauchy with ⟨x, hx⟩
    have ha0 : Tendsto (fun n ↦ max β γ * ρ (u n) (u (n + 1))) atTop (nhds 0) := by
      simpa using hstep0.const_mul (max β γ)
    have hS0 : ∀ y z, ρ (S y) (S z) ≤ 0 * ρ y z + β * ρ y (S y) + γ * ρ z (S z) :=
      fun y z ↦ by simpa using hS y z
    have hfp : Function.IsFixedPt S x :=
      isFixedPt_of_orbit_tendsto hρ horbit hinj hx hstep0 (min_mul_theta_lt_one hρ hβ hγ hΓ x)
        ha0 fun n ↦ by
          have hb' := reich_symm_bound hρ hS0 (u n) x
          rw [zero_mul, zero_add] at hb'
          rwa [horbit n]
    exact ⟨x, hfp, fun y hy ↦ huniq y x hy hfp⟩

/-- Remark 8(1): specialization of Theorem 7 at $v = 1$ and $\theta \equiv 1$, recovering Kannan's
fixed point theorem in complete metric spaces (since $\beta + \gamma < 1$ automatically yields
$\min\{\beta, \gamma\} < 1$). -/
theorem existsUnique_fixedPt_kannan_metric [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {S : E → E} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : β + γ < 1)
    (hS : ∀ u w, dist (S u) (S w) ≤ β * dist u (S u) + γ * dist w (S w)) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_kannan_bvTheta isBvThetaMetric_one_one_dist
    (isBvThetaComplete_dist_iff.mpr ‹CompleteSpace E›) hβ hγ hsum
    (fun _ ↦ by simp only [max_self, div_one]; linarith [min_le_left β γ, min_le_right β γ]) hS

/-- Remark 8(2): specialization of Theorem 7 at $v = 2$ and $\theta \equiv s$ ($s \ge 1$),
recovering the Kannan fixed point theorem in complete rectangular $b$-metric spaces (George et al.,
Theorem 2.4). -/
theorem existsUnique_fixedPt_kannan_rectangularBMetric [Nonempty E] {s : ℝ} {ρ : E → E → ℝ}
    {S : E → E} {β γ : ℝ} (hρ : IsRectangularBMetric s ρ) (hc : IsBvThetaComplete ρ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : β + γ < 1) (hΓ : min β γ < 1 / s)
    (hS : ∀ u w, ρ (S u) (S w) ≤ β * ρ u (S u) + γ * ρ w (S w)) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_kannan_bvTheta (isBvThetaMetric_two_const_of_isRectangularBMetric hρ) hc
    hβ hγ hsum (fun _ ↦ by simpa using hΓ) hS

/-- Remark 8(3): specialization of Theorem 7 at $v = 2$ and $\theta \equiv 1$, recovering the
Kannan fixed point theorem in complete Branciari rectangular metric spaces (Das; Azam–Arshad)
without orbital completeness. -/
theorem existsUnique_fixedPt_kannan_rectangularMetric [Nonempty E] {ρ : E → E → ℝ} {S : E → E}
    {β γ : ℝ} (hρ : RectangularMetric.IsRectangularMetric ρ) (hc : RectangularMetric.IsComplete ρ)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : β + γ < 1)
    (hS : ∀ u w, ρ (S u) (S w) ≤ β * ρ u (S u) + γ * ρ w (S w)) :
    ∃! u : E, Function.IsFixedPt S u :=
  existsUnique_fixedPt_kannan_bvTheta (isBvThetaMetric_two_one_iff.mpr hρ)
    ((isBvThetaComplete_iff_rectangularMetric hρ).mpr hc) hβ hγ hsum
    (fun _ ↦ by simp only [max_self, div_one]; linarith [min_le_left β γ, min_le_right β γ]) hS

end KannanBvTheta

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-constant bounded control function $\theta(x, y) = 2 + \frac{1}{1 + |x| + |y|}$ on
$\mathbb{R}$, taking values in $(2, 3]$. -/
noncomputable def witnessTheta (x y : ℝ) : ℝ := 2 + 1 / (1 + |x| + |y|)

lemma witnessTheta_def (x y : ℝ) : witnessTheta x y = 2 + 1 / (1 + |x| + |y|) := rfl
@[simp, grind =] lemma witnessTheta_apply (x y : ℝ) :
    witnessTheta x y = 2 + 1 / (1 + |x| + |y|) := rfl

private lemma witnessTheta_bounds (x y : ℝ) : 2 < witnessTheta x y ∧ witnessTheta x y ≤ 3 := by
  simp only [witnessTheta_apply]
  have hden : 1 ≤ 1 + |x| + |y| := by linarith [abs_nonneg x, abs_nonneg y]
  have hdiv : 1 / (1 + |x| + |y|) ≤ 1 := div_le_one_of_le₀ hden (by positivity)
  refine ⟨lt_add_of_pos_right 2 (by positivity), ?_⟩
  calc (2 : ℝ) + 1 / (1 + |x| + |y|) ≤ 2 + 1 := add_le_add le_rfl hdiv
    _ = 3 := by norm_num

/-- `BMetric.sqDist` on $\mathbb{R}$ is a $b_1(\theta)$ metric with non-constant control function
`witnessTheta`. -/
theorem isBvThetaMetric_one_witnessTheta_sqDist :
    IsBvThetaMetric 1 witnessTheta BMetric.sqDist := by
  rw [isBvThetaMetric_one_iff, isExtendedBMetric_iff]
  have hb := BMetric.isBMetric_two_sqDist
  refine ⟨fun x y ↦ by linarith [(witnessTheta_bounds x y).1], hb.nonneg,
    fun _ _ ↦ hb.eq_zero_iff, hb.symm, fun x z y ↦ (hb.triangle x y z).trans <|
      mul_le_mul_of_nonneg_right (witnessTheta_bounds x y).1.le
        (add_nonneg (hb.nonneg x z) (hb.nonneg z y))⟩

/-- `witnessTheta` is bounded above by $3$. -/
theorem isThetaBounded_witnessTheta : IsThetaBounded witnessTheta :=
  ⟨3, fun x y ↦ (witnessTheta_bounds x y).2⟩

/-- `witnessTheta` is genuinely non-constant on $\mathbb{R}$. -/
theorem witnessTheta_nonconstant : witnessTheta 0 0 ≠ witnessTheta 1 0 := by
  norm_num [witnessTheta_apply]

/-- Joint intended-domain witness: `(ℝ, witnessTheta, BMetric.sqDist)` is a complete non-metric
$b_1(\theta)$ space with non-constant bounded $\theta$, on which $S(x) = x / 10$ simultaneously
satisfies all hypotheses of Theorem 4 ($c = 1/100$), repaired Theorem 5 ($\psi(t) = \frac{99}{100}
t$), Theorem 6 ($\alpha = 1/200$, $\beta = \gamma = 2/81$), and Theorem 7 ($\beta = \gamma =
2/81$). -/
theorem intended_domain_witness_bvTheta :
    let S : ℝ → ℝ := fun x ↦ x / 10
    let ψ : ℝ → ℝ := fun t ↦ (99 / 100 : ℝ) * t
    IsBvThetaMetric 1 witnessTheta BMetric.sqDist ∧
      ¬ BMetric.IsBMetric 1 BMetric.sqDist ∧
      IsThetaBounded witnessTheta ∧
      (∃ x y, witnessTheta x y ≠ witnessTheta 0 0) ∧
      IsBvThetaComplete BMetric.sqDist ∧
      (∀ u w, BMetric.sqDist (S u) (S w) ≤ (1 / 100 : ℝ) * BMetric.sqDist u w) ∧
      (∀ u w, BMetric.sqDist (S u) (S w) ≤ BMetric.sqDist u w - ψ (BMetric.sqDist u w)) ∧
      (∀ u, min (2 / 81 : ℝ) (2 / 81 : ℝ) <
        1 / max (witnessTheta u (S u)) (witnessTheta (S u) u)) ∧
      (∀ u w, BMetric.sqDist (S u) (S w) ≤
        (2 / 81 : ℝ) * BMetric.sqDist u (S u) + (2 / 81 : ℝ) * BMetric.sqDist w (S w)) ∧
      ∃! u : ℝ, Function.IsFixedPt S u := by
  dsimp only
  have hcomp : IsBvThetaComplete BMetric.sqDist :=
    (isBvThetaComplete_iff_bMetric isBvThetaMetric_one_witnessTheta_sqDist).mpr
      BMetric.isComplete_sqDist
  have hbanach : ∀ u w : ℝ, BMetric.sqDist (u / 10) (w / 10) ≤ (1 / 100 : ℝ) * BMetric.sqDist u w :=
    fun u w ↦ by simp only [BMetric.sqDist_apply]; linarith
  have hkannan : ∀ u w : ℝ, BMetric.sqDist (u / 10) (w / 10) ≤
      (2 / 81 : ℝ) * BMetric.sqDist u (u / 10) + (2 / 81 : ℝ) * BMetric.sqDist w (w / 10) :=
    fun u w ↦ by simp only [BMetric.sqDist_apply]; linarith [sq_nonneg (u + w)]
  have hΓ : ∀ u : ℝ, min (2 / 81 : ℝ) (2 / 81 : ℝ) <
      1 / max (witnessTheta u (u / 10)) (witnessTheta (u / 10) u) := fun u ↦ by
    have hmax_le : max (witnessTheta u (u / 10)) (witnessTheta (u / 10) u) ≤ 3 :=
      max_le (witnessTheta_bounds u (u / 10)).2 (witnessTheta_bounds (u / 10) u).2
    have hmax_pos : 0 < max (witnessTheta u (u / 10)) (witnessTheta (u / 10) u) :=
      (isBvThetaMetric_one_witnessTheta_sqDist.theta_pos u (u / 10)).trans_le (le_max_left _ _)
    simp only [min_self]
    exact lt_of_lt_of_le (by norm_num : (2 / 81 : ℝ) < 1 / 3)
      (one_div_le_one_div_of_le hmax_pos hmax_le)
  exact ⟨isBvThetaMetric_one_witnessTheta_sqDist, BMetric.not_isBMetric_one_sqDist,
    isThetaBounded_witnessTheta, ⟨1, 0, witnessTheta_nonconstant.symm⟩, hcomp, hbanach,
    fun u w ↦ by linarith [hbanach u w], hΓ, hkannan,
    existsUnique_fixedPt_kannan_bvTheta isBvThetaMetric_one_witnessTheta_sqDist hcomp
      (by norm_num) (by norm_num) (by norm_num) hΓ hkannan⟩

end NonVacuity

end Papers.arxiv_1806_02663
