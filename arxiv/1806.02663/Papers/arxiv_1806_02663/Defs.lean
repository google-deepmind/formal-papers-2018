module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ibrahim Karahan, Irfan Isik, "Partial b_{v}(s) and b_{v}({\theta}) metric spaces and related
fixed point theorems", arXiv:1806.02663 (v1), https://arxiv.org/abs/1806.02663v1 (DOI:
10.22190/FUMI2003621K). Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricLike.PartialMetric
public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Basic

import Mathlib.Tactic

/-!
# Definitions, Reductions, Examples, and Discrepancy Analysis

This module formalizes the foundational definitions, specialization hierarchies, concrete examples,
convergence/Cauchy/completeness notions, and statement-discrepancy counterexamples and repairs from
Sections 1 and 2 of Ibrahim Karahan and Irfan Isik, *Partial $b_v(s)$ and $b_v(\theta)$ metric
spaces and related fixed point theorems* (`arXiv:1806.02663v1`).

## Main declarations

- **Polygon chain sum**: `Papers.arxiv_1806_02663.chainSum`, `chainSum_zero`, `chainSum_succ`,
  `chainSum_one`, `chainSum_two`, `chainSum_snoc`, `chainSum_nonneg`, `chainSum_add`,
  `chainSum_le_chainSum`, `chainSum_comp`.
- **Section 1 preliminaries**: `Papers.arxiv_1806_02663.isBMetric_one_dist`,
  `IsPartialBMetric`, `isPartialBMetric_one_iff`, `isPartialBMetric_of_isBMetric`,
  `partialBMetricEx`, `isPartialBMetric_two_partialBMetricEx`,
  `not_isPartialMetric_partialBMetricEx`, `not_isBMetric_partialBMetricEx`, `IsBvSMetric`,
  `IsVGeneralizedMetric`, `IsRectangularBMetric`, `isBvSMetric_one_right_iff`,
  `isBvSMetric_two_one_iff`, `isBvSMetric_two_iff`, `isBvSMetric_one_left_iff`,
  `isBvSMetric_one_one_dist`, `isBvSMetric_one_one_iff`.
- **Subsection 2.1**: `IsPartialBvSMetric`, `IsDistinctPartialBvSMetric`,
  `isPartialBvSMetric_one_left_iff`, `isPartialBvSMetric_one_one_iff`,
  `IsPartialBvSMetric.isDistinctPartialBvSMetric`, `IsPartialBvSMetric.self_eq_zero_of_eq_zero`,
  `IsPartialBvSMetric.eq_of_eq_zero`, `IsUnrestrictedBvSMetric`,
  `isUnrestrictedBvSMetric_of_isBMetric`, `isBvSMetric_two_one_finThreeDist`,
  `not_isPartialBvSMetric_finThreeDist`, `isDistinctPartialBvSMetric_finThreeDist`,
  `prop1CounterPartial`, `isPartialMetric_prop1CounterPartial`, `prop1CounterPartial_self_pos`,
  `not_isPartialBvSMetric_prop1Counter`,
  `isPartialBvSMetric_add_of_isPartialMetric_of_isUnrestrictedBvSMetric`,
  `isPartialBvSMetric_add_of_isPartialMetric_of_isBMetric`,
  `isDistinctPartialBvSMetric_add_of_isPartialMetric_of_isBvSMetric`,
  `exists_limit_zero_of_tendsto_prod_zero`, `exists_nonunique_limit_partialBvSMetric`,
  `IsPartialVGeneralizedMetric`, `isPartialVGeneralizedMetric_iff_isPartialBvSMetric_one`.
- **Subsection 2.2**: `IsExtendedBMetric`, `isExtendedBMetric_const_iff`, `IsBvThetaMetric`,
  `IsBvThetaMetric.polygon`, `IsThetaBounded`, `isBvThetaMetric_const_iff`,
  `isBvThetaMetric_one_iff`, `isBvThetaMetric_one_const_iff`, `isBvThetaMetric_two_const_iff`,
  `isBvThetaMetric_two_one_iff`, `isBvThetaMetric_one_right_iff`, `isBvThetaMetric_one_one_iff`,
  `isBvThetaMetric_one_one_dist`, `example1Theta`, `example1Dist`,
  `isBvThetaMetric_example1Dist`, `isBvThetaMetric_example1Dist_posNat`,
  `example1Dist_triangle_failure`, `not_isThetaBounded_example1Theta`, `BvThetaConvergesTo`,
  `IsBvThetaCauchy`, `IsBvThetaComplete`, `bvThetaConvergesTo_iff_tendsto`,
  `isBvThetaCauchy_iff_forall_pair`, `isBvThetaCauchy_iff_tendsto_prod`.

## Source correspondence

- `arXiv:1806.02663v1` (`main.tex`):
  - Section 1, Definitions 1–5 & Remark 1: `BMetric.IsBMetric`, `isBMetric_one_dist`,
    `Metric.IsPartialMetric`, `RectangularMetric.IsRectangularMetric`, `IsPartialBMetric`,
    `isPartialBMetric_one_iff`, `isPartialBMetric_of_isBMetric`, `partialBMetricEx`,
    `IsBvSMetric`, `IsVGeneralizedMetric`, `IsRectangularBMetric`, and five reductions.
  - Section 2.1, Definition 6, Remarks 2–3, Proposition 1, Definitions 7–8:
    `IsPartialBvSMetric`, `IsDistinctPartialBvSMetric`, `IsUnrestrictedBvSMetric`,
    `prop1CounterPartial`, `exists_limit_zero_of_tendsto_prod_zero`,
    `exists_nonunique_limit_partialBvSMetric`, `IsPartialVGeneralizedMetric`.
  - Section 2.2, Definitions 9–11, Remark 4, Example 1: `IsExtendedBMetric`, `IsBvThetaMetric`,
    `IsThetaBounded`, seven specializations, `example1Theta`, `example1Dist`,
    `BvThetaConvergesTo`, `IsBvThetaCauchy`, `IsBvThetaComplete`.

## Formalization notes

1. In `arXiv:1806.02663v1`, Section 2.1 (following Definition 6) asserts that every
   $b_v(s)$ metric space is a partial $b_v(s)$ metric space, and Proposition 1 asserts that the
   sum $d_1 + d_2$ of a partial metric $d_1$ and a $b_v(s)$ metric $d_2$ is a partial $b_v(s)$
   metric. Because Definition 6 omits distinctness on intermediate points $z_1, \dots,
   z_v$, both claims fail at $v = 2, s = 1$ on `Fin 3` (`not_isPartialBvSMetric_finThreeDist`,
   `not_isPartialBvSMetric_prop1Counter`). Both hold under `IsUnrestrictedBvSMetric` or
   `IsDistinctPartialBvSMetric`.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_1806_02663

/-! ### Polygon Chain Sum Helper -/

section ChainSum

variable {E : Type*}

/-- Recursive polygon chain sum
$\rho(u, z_0) + \rho(z_0, z_1) + \dots + \rho(z_{v-1}, w)$ along $v$ intermediate points
$z : \mathrm{Fin}\,v \to E$, reducing to $\rho(u, w)$ at $v = 0$. -/
def chainSum (ρ : E → E → ℝ) : (v : ℕ) → E → E → (Fin v → E) → ℝ
  | 0, u, w, _ => ρ u w
  | v + 1, u, w, z => ρ u (z 0) + chainSum ρ v (z 0) w (fun i ↦ z i.succ)

@[simp, grind =] lemma chainSum_zero (ρ : E → E → ℝ) (u w : E) (z : Fin 0 → E) :
    chainSum ρ 0 u w z = ρ u w := rfl

@[simp, grind =] lemma chainSum_succ (ρ : E → E → ℝ) (v : ℕ) (u w : E) (z : Fin (v + 1) → E) :
    chainSum ρ (v + 1) u w z = ρ u (z 0) + chainSum ρ v (z 0) w (fun i ↦ z i.succ) := rfl

@[simp] lemma chainSum_one (ρ : E → E → ℝ) (u w : E) (z : Fin 1 → E) :
    chainSum ρ 1 u w z = ρ u (z 0) + ρ (z 0) w := rfl

/-- Explicit expansion of `chainSum` at $v = 2$. -/
lemma chainSum_two (ρ : E → E → ℝ) (u w : E) (z : Fin 2 → E) :
    chainSum ρ 2 u w z = ρ u (z 0) + ρ (z 0) (z 1) + ρ (z 1) w := by
  change ρ u (z 0) + chainSum ρ 1 (z 0) w (fun i ↦ z i.succ) = _
  rw [chainSum_one]
  have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  rw [hsucc]
  ring

/-- Right-splitting (snoc) expansion of `chainSum` at $v + 1$. -/
theorem chainSum_snoc (ρ : E → E → ℝ) (v : ℕ) (u w : E) (z : Fin (v + 1) → E) :
    chainSum ρ (v + 1) u w z =
      chainSum ρ v u (z (Fin.last v)) (fun i ↦ z i.castSucc) + ρ (z (Fin.last v)) w := by
  induction v generalizing u with
  | zero =>
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    simp [hlast]
  | succ v ih =>
    rw [chainSum_succ, ih (z 0) (fun i ↦ z i.succ), chainSum_succ]
    have h0 : ((0 : Fin (v + 1)).castSucc : Fin (v + 2)) = 0 := Fin.castSucc_zero
    have hlast : (Fin.last (v + 1) : Fin (v + 2)) = (Fin.last v).succ := rfl
    have hstep : (fun i : Fin v ↦ (fun j : Fin (v + 1) ↦ z j.succ) i.castSucc) =
        (fun i : Fin v ↦ (fun j : Fin (v + 1) ↦ z j.castSucc) i.succ) := rfl
    rw [h0, hlast, hstep]
    ring

/-- Nonnegativity of `chainSum` when $\rho$ is everywhere nonnegative. -/
theorem chainSum_nonneg {ρ : E → E → ℝ} (hρ : ∀ x y, 0 ≤ ρ x y) (v : ℕ) (u w : E)
    (z : Fin v → E) : 0 ≤ chainSum ρ v u w z := by
  induction v generalizing u with
  | zero => exact hρ u w
  | succ v ih => exact add_nonneg (hρ u (z 0)) (ih (z 0) (fun i ↦ z i.succ))

/-- Additivity of `chainSum` with respect to pointwise sums of distance functions. -/
theorem chainSum_add (ρ₁ ρ₂ : E → E → ℝ) (v : ℕ) (u w : E) (z : Fin v → E) :
    chainSum (fun a b ↦ ρ₁ a b + ρ₂ a b) v u w z =
      chainSum ρ₁ v u w z + chainSum ρ₂ v u w z := by
  induction v generalizing u with
  | zero => rfl
  | succ v ih =>
    rw [chainSum_succ, ih (z 0) (fun i ↦ z i.succ), chainSum_succ, chainSum_succ]
    ring

/-- Monotonicity of `chainSum` under pointwise inequalities. -/
theorem chainSum_le_chainSum {ρ₁ ρ₂ : E → E → ℝ} (h : ∀ x y, ρ₁ x y ≤ ρ₂ x y) (v : ℕ)
    (u w : E) (z : Fin v → E) : chainSum ρ₁ v u w z ≤ chainSum ρ₂ v u w z := by
  induction v generalizing u with
  | zero => exact h u w
  | succ v ih => exact add_le_add (h u (z 0)) (ih (z 0) (fun i ↦ z i.succ))

/-- Pullback identity for `chainSum` along any function $f : Y \to E$. -/
theorem chainSum_comp {Y : Type*} (ρ : E → E → ℝ) (f : Y → E) (v : ℕ) (u w : Y)
    (z : Fin v → Y) :
    chainSum (fun a b ↦ ρ (f a) (f b)) v u w z = chainSum ρ v (f u) (f w) (f ∘ z) := by
  induction v generalizing u with
  | zero => rfl
  | succ v ih =>
    rw [chainSum_succ, ih (z 0) (fun i ↦ z i.succ), chainSum_succ]
    rfl

end ChainSum

/-! ### Section 1 Preliminaries: $b$-Metrics, Partial $b$-Metrics, and $b_v(s)$ Metrics -/

section SectionOnePreliminaries

variable {E : Type*}

/-- Every metric space $(E, \mathrm{dist})$ is a $b$-metric space with constant $s = 1$. -/
theorem isBMetric_one_dist [MetricSpace E] : BMetric.IsBMetric 1 (dist : E → E → ℝ) :=
  BMetric.isBMetric_dist

/-- A function $\rho : E \times E \to \mathbb{R}$ is a *partial $b$-metric* with constant $s \ge 1$
(Shukla) if $\rho$ is nonnegative, $u = w \iff \rho(u, u) = \rho(u, w) = \rho(w, w)$,
$\rho(u, u) \le \rho(u, w)$, $\rho$ is symmetric, and
$\rho(u, w) \le s (\rho(u, v) + \rho(v, w)) - \rho(v, v)$ for all $u, w, v \in E$. -/
def IsPartialBMetric (s : ℝ) (ρ : E → E → ℝ) : Prop :=
  1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧
    (∀ u w, ρ u u ≤ ρ u w) ∧ (∀ u w, ρ u w = ρ w u) ∧
    ∀ u w v, ρ u w ≤ s * (ρ u v + ρ v w) - ρ v v

lemma isPartialBMetric_def (s : ℝ) (ρ : E → E → ℝ) :
    IsPartialBMetric s ρ = (1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧ (∀ u w, ρ u u ≤ ρ u w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w v, ρ u w ≤ s * (ρ u v + ρ v w) - ρ v v) := rfl

@[simp, grind =] lemma isPartialBMetric_iff {s : ℝ} {ρ : E → E → ℝ} :
    IsPartialBMetric s ρ ↔ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧ (∀ u w, ρ u u ≤ ρ u w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w v, ρ u w ≤ s * (ρ u v + ρ v w) - ρ v v := Iff.rfl

lemma IsPartialBMetric.one_le_s {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ) :
    1 ≤ s := h.1
lemma IsPartialBMetric.s_pos {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ) :
    0 < s := zero_lt_one.trans_le h.one_le_s
lemma IsPartialBMetric.nonneg {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ) (u w : E) :
    0 ≤ ρ u w := h.2.1 u w
lemma IsPartialBMetric.eq_iff {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ) (u w : E) :
    u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w := h.2.2.1 u w
lemma IsPartialBMetric.eq_of_self_eq {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ)
    {u w : E} (hu : ρ u u = ρ u w) (hw : ρ u w = ρ w w) : u = w := (h.eq_iff u w).mpr ⟨hu, hw⟩
lemma IsPartialBMetric.self_le {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ) (u w : E) :
    ρ u u ≤ ρ u w := h.2.2.2.1 u w
lemma IsPartialBMetric.symm {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ) (u w : E) :
    ρ u w = ρ w u := h.2.2.2.2.1 u w
lemma IsPartialBMetric.self_le_right {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ)
    (u w : E) : ρ w w ≤ ρ u w := by rw [h.symm u w]; exact h.self_le w u
lemma IsPartialBMetric.triangle {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ)
    (u w v : E) : ρ u w ≤ s * (ρ u v + ρ v w) - ρ v v := h.2.2.2.2.2 u w v
lemma IsPartialBMetric.self_eq_zero_of_eq_zero {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBMetric s ρ) {u w : E} (huw : ρ u w = 0) : ρ u u = 0 :=
  le_antisymm ((h.self_le u w).trans_eq huw) (h.nonneg u u)
lemma IsPartialBMetric.eq_of_eq_zero {s : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ)
    {u w : E} (huw : ρ u w = 0) : u = w :=
  h.eq_of_self_eq ((h.self_eq_zero_of_eq_zero huw).trans huw.symm)
    (huw.trans (h.self_eq_zero_of_eq_zero (by rw [h.symm w u, huw])).symm)

/-- Monotonicity of `IsPartialBMetric` in the constant $s$. -/
theorem IsPartialBMetric.mono_const {s s' : ℝ} {ρ : E → E → ℝ} (h : IsPartialBMetric s ρ)
    (hss' : s ≤ s') : IsPartialBMetric s' ρ := by
  refine ⟨h.one_le_s.trans hss', h.nonneg, h.eq_iff, h.self_le, h.symm, fun u w v ↦ ?_⟩
  have hmul : s * (ρ u v + ρ v w) ≤ s' * (ρ u v + ρ v w) :=
    mul_le_mul_of_nonneg_right hss' (add_nonneg (h.nonneg u v) (h.nonneg v w))
  linarith [h.triangle u w v]

/-- A function $\rho : E \times E \to \mathbb{R}$ is a partial $b$-metric with constant $s = 1$
if and only if it is a Matthews partial metric. -/
theorem isPartialBMetric_one_iff {ρ : E → E → ℝ} :
    IsPartialBMetric 1 ρ ↔ Metric.IsPartialMetric ρ := by
  rw [isPartialBMetric_iff, Metric.isPartialMetric_iff]
  constructor
  · rintro ⟨_, hnonneg, heq, hself, hsymm, htri⟩
    refine ⟨hnonneg, fun u w ↦ ⟨fun h ↦ by subst h; simp, fun ⟨h1, h2⟩ ↦
      (heq u w).mpr ⟨h1.trans h2, h2.symm⟩⟩, hself, hsymm, fun u v w ↦ by simpa using htri u w v⟩
  · rintro ⟨hnonneg, heq, hself, hsymm, htri⟩
    refine ⟨le_rfl, hnonneg, fun u w ↦ ⟨fun h ↦ by subst h; simp, fun ⟨h1, h2⟩ ↦
      (heq u w).mpr ⟨h1.trans h2, h2.symm⟩⟩, hself, hsymm, fun u w v ↦ by simpa using htri u v w⟩

/-- Every $b$-metric space with constant $s$ is a partial $b$-metric space with the same constant
$s$ (and vanishing self-distances). -/
theorem isPartialBMetric_of_isBMetric {s : ℝ} {ρ : E → E → ℝ} (h : BMetric.IsBMetric s ρ) :
    IsPartialBMetric s ρ := by
  refine ⟨h.one_le, h.nonneg, fun u w ↦ ⟨fun huw ↦ by subst huw; simp, fun ⟨h1, _⟩ ↦ ?_⟩,
    fun u w ↦ ?_, h.symm, fun u w v ↦ ?_⟩
  · rw [h.self u] at h1; exact h.eq_zero_iff.mp h1.symm
  · rw [h.self u]; exact h.nonneg u w
  · rw [h.self v, sub_zero]; exact h.triangle u w v

end SectionOnePreliminaries

section PartialBMetricWitness

/-- Explicit partial $b$-metric on $\mathbb{R}$ with constant $s = 2$, defined by
$\rho(x, y) = (x - y)^2 + \max\{|x|, |y|\}$, witnessing that partial $b$-metric spaces strictly
generalize both partial metric spaces and $b$-metric spaces. -/
def partialBMetricEx (x y : ℝ) : ℝ := (x - y) ^ 2 + max |x| |y|

lemma partialBMetricEx_def (x y : ℝ) :
    partialBMetricEx x y = (x - y) ^ 2 + max |x| |y| := rfl
@[simp, grind =] lemma partialBMetricEx_apply (x y : ℝ) :
    partialBMetricEx x y = (x - y) ^ 2 + max |x| |y| := rfl

/-- `partialBMetricEx` is a partial $b$-metric on $\mathbb{R}$ with constant $s = 2$. -/
theorem isPartialBMetric_two_partialBMetricEx : IsPartialBMetric 2 partialBMetricEx := by
  refine ⟨by norm_num, fun x y ↦ add_nonneg (sq_nonneg _)
    (le_trans (abs_nonneg x) (le_max_left _ _)), fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y z ↦ ?_⟩
  · refine ⟨fun h ↦ by subst h; simp, fun ⟨hx, _⟩ ↦ ?_⟩
    simp only [partialBMetricEx_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, max_self, zero_add] at hx
    have hle : |x| ≤ max |x| |y| := le_max_left _ _
    have hsq : (x - y) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · simp only [partialBMetricEx_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, max_self]
    linarith [sq_nonneg (x - y), le_max_left |x| |y|]
  · simp only [partialBMetricEx_apply, max_comm |x| |y|]; ring_nf
  · simp only [partialBMetricEx_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, max_self]
    have hsq : (x - y) ^ 2 ≤ 2 * ((x - z) ^ 2 + (z - y) ^ 2) := by
      have h0 : 0 ≤ ((x - z) - (z - y)) ^ 2 := sq_nonneg _; linarith
    have hxz : |z| ≤ max |x| |z| := le_max_right _ _
    have hzy : |z| ≤ max |z| |y| := le_max_left _ _
    have hmax : max |x| |y| ≤ max |x| |z| + max |z| |y| := max_le
      (le_add_of_le_of_nonneg (le_max_left _ _) (le_trans (abs_nonneg z) hzy))
      (le_add_of_nonneg_of_le (le_trans (abs_nonneg x) (le_max_left _ _)) (le_max_right _ _))
    linarith [abs_nonneg z]

/-- `partialBMetricEx` fails the Matthews partial metric triangle inequality ($s = 1$). -/
theorem not_isPartialMetric_partialBMetricEx : ¬ Metric.IsPartialMetric partialBMetricEx := by
  intro hp; have htri := hp.triangle 0 1 2; norm_num [partialBMetricEx_apply] at htri

/-- `partialBMetricEx` fails the $b$-metric zero self-distance axiom for every constant $s$. -/
theorem not_isBMetric_partialBMetricEx (s : ℝ) : ¬ BMetric.IsBMetric s partialBMetricEx := by
  intro hb; have h1 := hb.self 1; norm_num [partialBMetricEx_apply] at h1

end PartialBMetricWitness

section BvSMetric

variable {E : Type*}

/-- A function $\rho : E \times E \to \mathbb{R}$ is a *$b_v(s)$ metric* (Mitrović–Radenović)
for $v \ge 1$ and $s \ge 1$ if $\rho$ is nonnegative, $\rho(u, w) = 0 \iff u = w$, $\rho$ is
symmetric, and $\rho(u, w) \le s \cdot \mathrm{chainSum}\,\rho\,v\,u\,w\,z$ for all injective
$z : \mathrm{Fin}\,v \to E$ avoiding $u$ and $w$. -/
def IsBvSMetric (v : ℕ) (s : ℝ) (ρ : E → E → ℝ) : Prop :=
  1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, ρ u w = 0 ↔ u = w) ∧
    (∀ u w, ρ u w = ρ w u) ∧
    ∀ u w (z : Fin v → E), Function.Injective z → (∀ i, z i ≠ u) → (∀ i, z i ≠ w) →
      ρ u w ≤ s * chainSum ρ v u w z

lemma isBvSMetric_def (v : ℕ) (s : ℝ) (ρ : E → E → ℝ) :
    IsBvSMetric v s ρ = (1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, ρ u w = 0 ↔ u = w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E), Function.Injective z →
        (∀ i, z i ≠ u) → (∀ i, z i ≠ w) → ρ u w ≤ s * chainSum ρ v u w z) := rfl

@[simp, grind =] lemma isBvSMetric_iff {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} :
    IsBvSMetric v s ρ ↔ 1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, ρ u w = 0 ↔ u = w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E), Function.Injective z →
        (∀ i, z i ≠ u) → (∀ i, z i ≠ w) → ρ u w ≤ s * chainSum ρ v u w z := Iff.rfl

lemma IsBvSMetric.one_le_v {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ) :
    1 ≤ v := h.1
lemma IsBvSMetric.one_le_s {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ) :
    1 ≤ s := h.2.1
lemma IsBvSMetric.s_pos {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ) :
    0 < s := zero_lt_one.trans_le h.one_le_s
lemma IsBvSMetric.nonneg {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ) (u w : E) :
    0 ≤ ρ u w := h.2.2.1 u w
lemma IsBvSMetric.eq_zero_iff {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ)
    {u w : E} : ρ u w = 0 ↔ u = w := h.2.2.2.1 u w
lemma IsBvSMetric.self {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ) (u : E) :
    ρ u u = 0 := h.eq_zero_iff.mpr rfl
lemma IsBvSMetric.pos_of_ne {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ)
    {u w : E} (huw : u ≠ w) : 0 < ρ u w :=
  lt_of_le_of_ne (h.nonneg u w) (Ne.symm (mt h.eq_zero_iff.mp huw))
lemma IsBvSMetric.symm {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ) (u w : E) :
    ρ u w = ρ w u := h.2.2.2.2.1 u w
lemma IsBvSMetric.polygon {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ)
    {u w : E} {z : Fin v → E} (hinj : Function.Injective z) (hzu : ∀ i, z i ≠ u)
    (hzw : ∀ i, z i ≠ w) : ρ u w ≤ s * chainSum ρ v u w z := h.2.2.2.2.2 u w z hinj hzu hzw

/-- Monotonicity of `IsBvSMetric` in the constant $s$. -/
theorem IsBvSMetric.mono_const {v : ℕ} {s s' : ℝ} {ρ : E → E → ℝ} (h : IsBvSMetric v s ρ)
    (hss' : s ≤ s') : IsBvSMetric v s' ρ :=
  ⟨h.one_le_v, h.one_le_s.trans hss', h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm,
    fun u w z hinj hzu hzw ↦ (h.polygon hinj hzu hzw).trans
      (mul_le_mul_of_nonneg_right hss' (chainSum_nonneg h.nonneg v u w z))⟩

/-- A $v$-generalized metric (Branciari) is a $b_v(s)$ metric with $s = 1$. -/
def IsVGeneralizedMetric (v : ℕ) (ρ : E → E → ℝ) : Prop := IsBvSMetric v 1 ρ
lemma isVGeneralizedMetric_def (v : ℕ) (ρ : E → E → ℝ) :
    IsVGeneralizedMetric v ρ = IsBvSMetric v 1 ρ := rfl
@[simp, grind =] lemma isVGeneralizedMetric_iff {v : ℕ} {ρ : E → E → ℝ} :
    IsVGeneralizedMetric v ρ ↔ IsBvSMetric v 1 ρ := Iff.rfl

/-- A rectangular $b$-metric is a $b_v(s)$ metric with $v = 2$. -/
def IsRectangularBMetric (s : ℝ) (ρ : E → E → ℝ) : Prop := IsBvSMetric 2 s ρ
lemma isRectangularBMetric_def (s : ℝ) (ρ : E → E → ℝ) :
    IsRectangularBMetric s ρ = IsBvSMetric 2 s ρ := rfl
@[simp, grind =] lemma isRectangularBMetric_iff {s : ℝ} {ρ : E → E → ℝ} :
    IsRectangularBMetric s ρ ↔ IsBvSMetric 2 s ρ := Iff.rfl

/-- Reduction of $b_v(s)$ metrics at $s = 1$ to $v$-generalized metrics. -/
theorem isBvSMetric_one_right_iff {v : ℕ} {ρ : E → E → ℝ} :
    IsBvSMetric v 1 ρ ↔ IsVGeneralizedMetric v ρ := isVGeneralizedMetric_iff.symm

/-- Reduction of $b_v(s)$ metrics at $v = 2, s = 1$ to Branciari rectangular metrics. -/
theorem isBvSMetric_two_one_iff {ρ : E → E → ℝ} :
    IsBvSMetric 2 1 ρ ↔ RectangularMetric.IsRectangularMetric ρ := by
  rw [isBvSMetric_iff, RectangularMetric.isRectangularMetric_def]
  constructor
  · rintro ⟨_, _, hnonneg, heq, hsymm, hpoly⟩
    refine ⟨hnonneg, heq, hsymm, fun u w c d hcu hcw hdu hdw hcd ↦ ?_⟩
    let z : Fin 2 → E := fun i ↦ if i = 0 then c else d
    have hinj : Function.Injective z := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [z]
    have hle := hpoly u w z hinj (fun i ↦ by fin_cases i <;> simp [z, hcu, hdu])
      (fun i ↦ by fin_cases i <;> simp [z, hcw, hdw])
    rw [one_mul, chainSum_two] at hle
    simpa [z] using hle
  · rintro ⟨hnonneg, heq, hsymm, hrect⟩
    refine ⟨by omega, le_rfl, hnonneg, heq, hsymm, fun u w z hinj hzu hzw ↦ ?_⟩
    rw [one_mul, chainSum_two]
    exact hrect u w (z 0) (z 1) (hzu 0) (hzw 0) (hzu 1) (hzw 1)
      (fun h ↦ absurd (hinj h) (by decide))

/-- Reduction of $b_v(s)$ metrics at $v = 2$ to rectangular $b$-metrics. -/
theorem isBvSMetric_two_iff {s : ℝ} {ρ : E → E → ℝ} :
    IsBvSMetric 2 s ρ ↔ IsRectangularBMetric s ρ := isRectangularBMetric_iff.symm

/-- Reduction of $b_v(s)$ metrics at $v = 1$ to $b$-metrics. -/
theorem isBvSMetric_one_left_iff {s : ℝ} {ρ : E → E → ℝ} :
    IsBvSMetric 1 s ρ ↔ BMetric.IsBMetric s ρ := by
  rw [isBvSMetric_iff, BMetric.isBMetric_iff]
  constructor
  · rintro ⟨_, hs, hnonneg, heq, hsymm, hpoly⟩
    refine ⟨hs, hnonneg, heq, hsymm, fun u w c ↦ ?_⟩
    by_cases hcu : c = u
    · subst hcu; rw [(heq c c).mpr rfl, zero_add]; exact le_mul_of_one_le_left (hnonneg c w) hs
    · by_cases hcw : c = w
      · subst hcw; rw [(heq c c).mpr rfl, add_zero]; exact le_mul_of_one_le_left (hnonneg u c) hs
      · simpa using hpoly u w (fun _ ↦ c) (fun _ _ _ ↦ Subsingleton.elim _ _)
          (fun _ ↦ hcu) (fun _ ↦ hcw)
  · rintro ⟨hs, hnonneg, heq, hsymm, htri⟩
    exact ⟨le_rfl, hs, hnonneg, heq, hsymm, fun u w z _ _ _ ↦ by
      rw [chainSum_one]; exact htri u w (z 0)⟩

/-- Every metric space distance `dist` is a $b_1(1)$ metric. -/
theorem isBvSMetric_one_one_dist [MetricSpace E] : IsBvSMetric 1 1 (dist : E → E → ℝ) :=
  isBvSMetric_one_left_iff.mpr isBMetric_one_dist

/-- Equivalence between $b_1(1)$ metrics and the ordinary metric space axioms. -/
theorem isBvSMetric_one_one_iff {ρ : E → E → ℝ} :
    IsBvSMetric 1 1 ρ ↔ (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, ρ u w = 0 ↔ u = w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w c, ρ u w ≤ ρ u c + ρ c w :=
  isBvSMetric_one_left_iff.trans BMetric.isBMetric_one_iff

end BvSMetric

/-! ### Subsection 2.1: Partial $b_v(s)$ Metrics, Discrepancy Witnesses, and Repairs -/

section PartialBvSMetric

variable {E : Type*}

/-- A function $\rho : E \times E \to \mathbb{R}$ is a *partial $b_v(s)$ metric*
(Definition 6 of `arXiv:1806.02663v1`) for $v \ge 1$ and $s \ge 1$ if $\rho$ is
nonnegative, $u = w \iff \rho(u, u) = \rho(u, w) = \rho(w, w)$, $\rho(u, u) \le \rho(u, w)$,
$\rho$ is symmetric, and
$\rho(u, w) \le s \cdot \mathrm{chainSum}\,\rho\,v\,u\,w\,z - \sum_{i} \rho(z_i, z_i)$
for all (not necessarily distinct) intermediate points $z : \mathrm{Fin}\,v \to E$. -/
def IsPartialBvSMetric (v : ℕ) (s : ℝ) (ρ : E → E → ℝ) : Prop :=
  1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧
    (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧
    (∀ u w, ρ u u ≤ ρ u w) ∧ (∀ u w, ρ u w = ρ w u) ∧
    ∀ u w (z : Fin v → E), ρ u w ≤ s * chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i)

lemma isPartialBvSMetric_def (v : ℕ) (s : ℝ) (ρ : E → E → ℝ) :
    IsPartialBvSMetric v s ρ = (1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧ (∀ u w, ρ u u ≤ ρ u w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E),
        ρ u w ≤ s * chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i)) := rfl

@[simp, grind =] lemma isPartialBvSMetric_iff {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} :
    IsPartialBvSMetric v s ρ ↔ 1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧ (∀ u w, ρ u u ≤ ρ u w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E),
        ρ u w ≤ s * chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i) := Iff.rfl

lemma IsPartialBvSMetric.one_le_v {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) : 1 ≤ v := h.1
lemma IsPartialBvSMetric.one_le_s {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) : 1 ≤ s := h.2.1
lemma IsPartialBvSMetric.s_pos {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) : 0 < s := zero_lt_one.trans_le h.one_le_s
lemma IsPartialBvSMetric.nonneg {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) (u w : E) : 0 ≤ ρ u w := h.2.2.1 u w
lemma IsPartialBvSMetric.eq_iff {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) (u w : E) :
    u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w := h.2.2.2.1 u w
lemma IsPartialBvSMetric.eq_of_self_eq {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) {u w : E} (hu : ρ u u = ρ u w) (hw : ρ u w = ρ w w) :
    u = w := (h.eq_iff u w).mpr ⟨hu, hw⟩
lemma IsPartialBvSMetric.self_le {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) (u w : E) : ρ u u ≤ ρ u w := h.2.2.2.2.1 u w
lemma IsPartialBvSMetric.symm {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) (u w : E) : ρ u w = ρ w u := h.2.2.2.2.2.1 u w
lemma IsPartialBvSMetric.self_le_right {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) (u w : E) : ρ w w ≤ ρ u w := by
  rw [h.symm u w]; exact h.self_le w u
lemma IsPartialBvSMetric.polygon {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) (u w : E) (z : Fin v → E) :
    ρ u w ≤ s * chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i) := h.2.2.2.2.2.2 u w z

/-- Weakened polygon inequality for a partial $b_v(s)$ metric obtained by dropping the subtracted
sum of self-distances. -/
lemma IsPartialBvSMetric.polygon_le {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) (u w : E) (z : Fin v → E) :
    ρ u w ≤ s * chainSum ρ v u w z := by
  have hsum : 0 ≤ ∑ i : Fin v, ρ (z i) (z i) := Finset.sum_nonneg fun i _ ↦ h.nonneg (z i) (z i)
  linarith [h.polygon u w z]

/-- Monotonicity of `IsPartialBvSMetric` in the constant $s$. -/
theorem IsPartialBvSMetric.mono_const {v : ℕ} {s s' : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) (hss' : s ≤ s') : IsPartialBvSMetric v s' ρ := by
  refine ⟨h.one_le_v, h.one_le_s.trans hss', h.nonneg, h.eq_iff, h.self_le, h.symm, fun u w z ↦ ?_⟩
  have hmul : s * chainSum ρ v u w z ≤ s' * chainSum ρ v u w z :=
    mul_le_mul_of_nonneg_right hss' (chainSum_nonneg h.nonneg v u w z)
  linarith [h.polygon u w z]

/-- Remark 3 (first step): if $\rho(u, w) = 0$ in a partial $b_v(s)$ metric space, then
$\rho(u, u) = 0$. -/
theorem IsPartialBvSMetric.self_eq_zero_of_eq_zero {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) {u w : E} (huw : ρ u w = 0) : ρ u u = 0 :=
  le_antisymm ((h.self_le u w).trans_eq huw) (h.nonneg u u)

/-- Remark 3: if $\rho(u, w) = 0$ in a partial $b_v(s)$ metric space, then $u = w$. -/
theorem IsPartialBvSMetric.eq_of_eq_zero {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) {u w : E} (huw : ρ u w = 0) : u = w :=
  h.eq_of_self_eq ((h.self_eq_zero_of_eq_zero huw).trans huw.symm)
    (huw.trans (h.self_eq_zero_of_eq_zero (by rw [h.symm w u, huw])).symm)

/-- Distinct-intermediary variant of a partial $b_v(s)$ metric (matching Shukla's partial
rectangular $b$-metric at $v = 2$), requiring the polygon inequality only for injective
$z : \mathrm{Fin}\,v \to E$ avoiding $u$ and $w$. -/
def IsDistinctPartialBvSMetric (v : ℕ) (s : ℝ) (ρ : E → E → ℝ) : Prop :=
  1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧
    (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧
    (∀ u w, ρ u u ≤ ρ u w) ∧ (∀ u w, ρ u w = ρ w u) ∧
    ∀ u w (z : Fin v → E), Function.Injective z → (∀ i, z i ≠ u) → (∀ i, z i ≠ w) →
      ρ u w ≤ s * chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i)

lemma isDistinctPartialBvSMetric_def (v : ℕ) (s : ℝ) (ρ : E → E → ℝ) :
    IsDistinctPartialBvSMetric v s ρ = (1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧ (∀ u w, ρ u u ≤ ρ u w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E), Function.Injective z →
        (∀ i, z i ≠ u) → (∀ i, z i ≠ w) →
        ρ u w ≤ s * chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i)) := rfl

@[simp, grind =] lemma isDistinctPartialBvSMetric_iff {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} :
    IsDistinctPartialBvSMetric v s ρ ↔ 1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧ (∀ u w, ρ u u ≤ ρ u w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E), Function.Injective z →
        (∀ i, z i ≠ u) → (∀ i, z i ≠ w) →
        ρ u w ≤ s * chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i) := Iff.rfl

lemma IsDistinctPartialBvSMetric.one_le_v {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsDistinctPartialBvSMetric v s ρ) : 1 ≤ v := h.1
lemma IsDistinctPartialBvSMetric.one_le_s {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsDistinctPartialBvSMetric v s ρ) : 1 ≤ s := h.2.1
lemma IsDistinctPartialBvSMetric.nonneg {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsDistinctPartialBvSMetric v s ρ) (u w : E) : 0 ≤ ρ u w := h.2.2.1 u w
lemma IsDistinctPartialBvSMetric.eq_iff {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsDistinctPartialBvSMetric v s ρ) (u w : E) :
    u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w := h.2.2.2.1 u w
lemma IsDistinctPartialBvSMetric.self_le {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsDistinctPartialBvSMetric v s ρ) (u w : E) : ρ u u ≤ ρ u w := h.2.2.2.2.1 u w
lemma IsDistinctPartialBvSMetric.symm {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsDistinctPartialBvSMetric v s ρ) (u w : E) : ρ u w = ρ w u := h.2.2.2.2.2.1 u w
lemma IsDistinctPartialBvSMetric.polygon {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsDistinctPartialBvSMetric v s ρ) {u w : E} {z : Fin v → E}
    (hinj : Function.Injective z) (hzu : ∀ i, z i ≠ u) (hzw : ∀ i, z i ≠ w) :
    ρ u w ≤ s * chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i) :=
  h.2.2.2.2.2.2 u w z hinj hzu hzw

/-- Dropping the subtracted self-distance sum in `IsDistinctPartialBvSMetric`. -/
lemma IsDistinctPartialBvSMetric.polygon_le {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsDistinctPartialBvSMetric v s ρ) {u w : E} {z : Fin v → E}
    (hinj : Function.Injective z) (hzu : ∀ i, z i ≠ u) (hzw : ∀ i, z i ≠ w) :
    ρ u w ≤ s * chainSum ρ v u w z := by
  have hsum : 0 ≤ ∑ i : Fin v, ρ (z i) (z i) := Finset.sum_nonneg fun i _ ↦ h.nonneg (z i) (z i)
  linarith [h.polygon hinj hzu hzw]

/-- Remark 2(2): a partial $b_1(s)$ metric is the same as a Shukla partial $b$-metric. -/
theorem isPartialBvSMetric_one_left_iff {s : ℝ} {ρ : E → E → ℝ} :
    IsPartialBvSMetric 1 s ρ ↔ IsPartialBMetric s ρ := by
  rw [isPartialBvSMetric_iff, isPartialBMetric_iff]
  refine ⟨fun ⟨_, hs, hnonneg, heq, hself, hsymm, hpoly⟩ ↦
      ⟨hs, hnonneg, heq, hself, hsymm, fun u w c ↦ by simpa using hpoly u w (fun _ ↦ c)⟩,
    fun ⟨hs, hnonneg, heq, hself, hsymm, htri⟩ ↦
      ⟨le_rfl, hs, hnonneg, heq, hself, hsymm, fun u w z ↦ by simpa using htri u w (z 0)⟩⟩

/-- Remark 2(3): a partial $b_1(1)$ metric is the same as a Matthews partial metric. -/
theorem isPartialBvSMetric_one_one_iff {ρ : E → E → ℝ} :
    IsPartialBvSMetric 1 1 ρ ↔ Metric.IsPartialMetric ρ :=
  isPartialBvSMetric_one_left_iff.trans isPartialBMetric_one_iff

/-- Every partial $b_v(s)$ metric is a distinct-intermediary partial $b_v(s)$ metric. -/
theorem IsPartialBvSMetric.isDistinctPartialBvSMetric {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsPartialBvSMetric v s ρ) : IsDistinctPartialBvSMetric v s ρ :=
  ⟨h.one_le_v, h.one_le_s, h.nonneg, h.eq_iff, h.self_le, h.symm, fun u w z _ _ _ ↦ h.polygon u w z⟩

/-- Distinctness is vacuous at $v = 1$ for partial $b_1(s)$ metrics as well. -/
theorem isDistinctPartialBvSMetric_one_left_iff {s : ℝ} {ρ : E → E → ℝ} :
    IsDistinctPartialBvSMetric 1 s ρ ↔ IsPartialBMetric s ρ := by
  rw [isDistinctPartialBvSMetric_iff, isPartialBMetric_iff]
  constructor
  · rintro ⟨_, hs, hnonneg, heq, hself, hsymm, hpoly⟩
    refine ⟨hs, hnonneg, heq, hself, hsymm, fun u w c ↦ ?_⟩
    by_cases hcu : c = u
    · subst hcu
      have h0 : 0 ≤ (s - 1) * ρ c c := mul_nonneg (sub_nonneg.mpr hs) (hnonneg c c)
      linarith [le_mul_of_one_le_left (hnonneg c w) hs]
    · by_cases hcw : c = w
      · subst hcw
        have h0 : 0 ≤ (s - 1) * ρ c c := mul_nonneg (sub_nonneg.mpr hs) (hnonneg c c)
        linarith [le_mul_of_one_le_left (hnonneg u c) hs]
      · simpa using hpoly u w (fun _ ↦ c) (fun _ _ _ ↦ Subsingleton.elim _ _)
          (fun _ ↦ hcu) (fun _ ↦ hcw)
  · rintro ⟨hs, hnonneg, heq, hself, hsymm, htri⟩
    exact ⟨le_rfl, hs, hnonneg, heq, hself, hsymm, fun u w z _ _ _ ↦ by simpa using htri u w (z 0)⟩

/-! #### Unrestricted $b_v(s)$ Metrics, Discrepancy Counterexamples, and Sharp Repairs -/

/-- Strengthened $b_v(s)$ metric condition requiring the polygon inequality for *all*
(not necessarily distinct) intermediate point tuples $z : \mathrm{Fin}\,v \to E$. -/
def IsUnrestrictedBvSMetric (v : ℕ) (s : ℝ) (d : E → E → ℝ) : Prop :=
  1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ d u w) ∧ (∀ u w, d u w = 0 ↔ u = w) ∧
    (∀ u w, d u w = d w u) ∧ ∀ u w (z : Fin v → E), d u w ≤ s * chainSum d v u w z

lemma isUnrestrictedBvSMetric_def (v : ℕ) (s : ℝ) (d : E → E → ℝ) :
    IsUnrestrictedBvSMetric v s d = (1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ d u w) ∧
      (∀ u w, d u w = 0 ↔ u = w) ∧ (∀ u w, d u w = d w u) ∧
      ∀ u w (z : Fin v → E), d u w ≤ s * chainSum d v u w z) := rfl

@[simp, grind =] lemma isUnrestrictedBvSMetric_iff {v : ℕ} {s : ℝ} {d : E → E → ℝ} :
    IsUnrestrictedBvSMetric v s d ↔ 1 ≤ v ∧ 1 ≤ s ∧ (∀ u w, 0 ≤ d u w) ∧
      (∀ u w, d u w = 0 ↔ u = w) ∧ (∀ u w, d u w = d w u) ∧
      ∀ u w (z : Fin v → E), d u w ≤ s * chainSum d v u w z := Iff.rfl

lemma IsUnrestrictedBvSMetric.one_le_v {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) : 1 ≤ v := h.1
lemma IsUnrestrictedBvSMetric.one_le_s {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) : 1 ≤ s := h.2.1
lemma IsUnrestrictedBvSMetric.nonneg {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) (u w : E) : 0 ≤ d u w := h.2.2.1 u w
lemma IsUnrestrictedBvSMetric.eq_zero_iff {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) {u w : E} : d u w = 0 ↔ u = w := h.2.2.2.1 u w
lemma IsUnrestrictedBvSMetric.self {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) (u : E) : d u u = 0 := h.eq_zero_iff.mpr rfl
lemma IsUnrestrictedBvSMetric.symm {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) (u w : E) : d u w = d w u := h.2.2.2.2.1 u w
lemma IsUnrestrictedBvSMetric.polygon {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) (u w : E) (z : Fin v → E) :
    d u w ≤ s * chainSum d v u w z := h.2.2.2.2.2 u w z

/-- Every unrestricted $b_v(s)$ metric is a $b_v(s)$ metric. -/
theorem IsUnrestrictedBvSMetric.isBvSMetric {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) : IsBvSMetric v s d :=
  ⟨h.one_le_v, h.one_le_s, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm,
    fun u w z _ _ _ ↦ h.polygon u w z⟩

private lemma zero_self_eq_iff_helper {d : E → E → ℝ} (hself : ∀ u, d u u = 0)
    (heq0 : ∀ {u w}, d u w = 0 → u = w) (u w : E) :
    u = w ↔ d u u = d u w ∧ d u w = d w w := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h1, _⟩ ↦ ?_⟩
  rw [hself u] at h1; exact heq0 h1.symm

/-- Sharp repair of line 239: every unrestricted $b_v(s)$ metric is a partial $b_v(s)$ metric. -/
theorem IsUnrestrictedBvSMetric.isPartialBvSMetric {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsUnrestrictedBvSMetric v s d) : IsPartialBvSMetric v s d := by
  refine ⟨h.one_le_v, h.one_le_s, h.nonneg, zero_self_eq_iff_helper h.self h.eq_zero_iff.mp,
    fun u w ↦ by rw [h.self u]; exact h.nonneg u w, h.symm, fun u w z ↦ ?_⟩
  have hsum : ∑ i : Fin v, d (z i) (z i) = 0 := Finset.sum_eq_zero fun i _ ↦ h.self (z i)
  rw [hsum, sub_zero]; exact h.polygon u w z

/-- Every $b_v(s)$ metric is a distinct-intermediary partial $b_v(s)$ metric. -/
theorem IsBvSMetric.isDistinctPartialBvSMetric {v : ℕ} {s : ℝ} {d : E → E → ℝ}
    (h : IsBvSMetric v s d) : IsDistinctPartialBvSMetric v s d := by
  refine ⟨h.one_le_v, h.one_le_s, h.nonneg, zero_self_eq_iff_helper h.self h.eq_zero_iff.mp,
    fun u w ↦ by rw [h.self u]; exact h.nonneg u w, h.symm, fun u w z hinj hzu hzw ↦ ?_⟩
  have hsum : ∑ i : Fin v, d (z i) (z i) = 0 := Finset.sum_eq_zero fun i _ ↦ h.self (z i)
  rw [hsum, sub_zero]; exact h.polygon hinj hzu hzw

private lemma isBMetric_chainSum_pow {s : ℝ} {d : E → E → ℝ} (hd : BMetric.IsBMetric s d) :
    ∀ (v : ℕ) (u w : E) (z : Fin v → E), d u w ≤ s ^ v * chainSum d v u w z
  | 0, u, w, _ => by simp
  | v + 1, u, w, z => by
    have htri : d u w ≤ s * (d u (z 0) + d (z 0) w) := hd.triangle u w (z 0)
    have hfirst : d u (z 0) ≤ s ^ v * d u (z 0) :=
      le_mul_of_one_le_left (hd.nonneg u (z 0)) (one_le_pow₀ hd.one_le)
    have hrest : d (z 0) w ≤ s ^ v * chainSum d v (z 0) w (fun i ↦ z i.succ) :=
      isBMetric_chainSum_pow hd v (z 0) w (fun i ↦ z i.succ)
    rw [chainSum_succ]
    calc d u w ≤ s * (d u (z 0) + d (z 0) w) := htri
      _ ≤ s * (s ^ v * d u (z 0) + s ^ v * chainSum d v (z 0) w (fun i ↦ z i.succ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hrest) hd.s_nonneg
      _ = s ^ (v + 1) * (d u (z 0) + chainSum d v (z 0) w (fun i ↦ z i.succ)) := by
        rw [pow_succ']; ring

/-- Every $b$-metric with constant $s$ satisfies `IsUnrestrictedBvSMetric v (s ^ v)` for every
$v \ge 1$ (in particular `IsUnrestrictedBvSMetric 1 s` when $v = 1$, and
`IsUnrestrictedBvSMetric v 1` when $s = 1$). -/
theorem isUnrestrictedBvSMetric_of_isBMetric {v : ℕ} (hv : 1 ≤ v) {s : ℝ}
    {d : E → E → ℝ} (hd : BMetric.IsBMetric s d) : IsUnrestrictedBvSMetric v (s ^ v) d :=
  ⟨hv, one_le_pow₀ hd.one_le, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm,
    isBMetric_chainSum_pow hd v⟩

/-- A $b_1(s)$ metric automatically satisfies `IsUnrestrictedBvSMetric 1 s`. -/
theorem isUnrestrictedBvSMetric_one_of_isBvSMetric {s : ℝ} {d : E → E → ℝ}
    (hd : IsBvSMetric 1 s d) : IsUnrestrictedBvSMetric 1 s d := by
  simpa using isUnrestrictedBvSMetric_of_isBMetric le_rfl (isBvSMetric_one_left_iff.mp hd)

private lemma isPartialMetric_chainSum_sub {p : E → E → ℝ} (hp : Metric.IsPartialMetric p) :
    ∀ (v : ℕ) (u w : E) (z : Fin v → E),
      p u w ≤ chainSum p v u w z - ∑ i : Fin v, p (z i) (z i)
  | 0, u, w, _ => by simp
  | v + 1, u, w, z => by
    have htri : p u w ≤ p u (z 0) + p (z 0) w - p (z 0) (z 0) := hp.triangle u (z 0) w
    have hrest := isPartialMetric_chainSum_sub hp v (z 0) w (fun i ↦ z i.succ)
    rw [chainSum_succ, Fin.sum_univ_succ]; linarith

/-- Every Matthews partial metric is a partial $b_v(s)$ metric for all $v \ge 1$ and $s \ge 1$. -/
theorem isPartialBvSMetric_of_isPartialMetric {v : ℕ} (hv : 1 ≤ v) {s : ℝ} (hs : 1 ≤ s)
    {p : E → E → ℝ} (hp : Metric.IsPartialMetric p) : IsPartialBvSMetric v s p := by
  refine ⟨hv, hs, hp.nonneg, fun u w ↦ ⟨fun h ↦ by subst h; simp, fun ⟨h1, h2⟩ ↦
      (hp.eq_iff u w).mpr ⟨h1.trans h2, h2.symm⟩⟩, hp.self_le, hp.symm, fun u w z ↦ ?_⟩
  have hle := isPartialMetric_chainSum_sub hp v u w z
  have hmul : 1 * chainSum p v u w z ≤ s * chainSum p v u w z :=
    mul_le_mul_of_nonneg_right hs (chainSum_nonneg hp.nonneg v u w z)
  linarith

private lemma partialMetric_add_eq_iff {d₁ d₂ : E → E → ℝ} (hp : Metric.IsPartialMetric d₁)
    (h0 : ∀ u, d₂ u u = 0) (hnonneg : ∀ u w, 0 ≤ d₂ u w) (heq0 : ∀ {u w}, d₂ u w = 0 → u = w)
    (u w : E) : u = w ↔ d₁ u u + d₂ u u = d₁ u w + d₂ u w ∧ d₁ u w + d₂ u w = d₁ w w + d₂ w w := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h1, _⟩ ↦ ?_⟩
  rw [h0 u] at h1
  have hle₁ : d₁ u u ≤ d₁ u w := hp.self_le u w
  have hle₂ : 0 ≤ d₂ u w := hnonneg u w
  exact heq0 (by linarith)

private lemma partialMetric_add_polygon {v : ℕ} {s : ℝ} {d₁ d₂ : E → E → ℝ}
    (hp : Metric.IsPartialMetric d₁) (hs : 1 ≤ s) (h0 : ∀ u, d₂ u u = 0) (u w : E)
    (z : Fin v → E) (hpoly₂ : d₂ u w ≤ s * chainSum d₂ v u w z) :
    d₁ u w + d₂ u w ≤ s * chainSum (fun a b ↦ d₁ a b + d₂ a b) v u w z -
      ∑ i : Fin v, (d₁ (z i) (z i) + d₂ (z i) (z i)) := by
  have h1 := isPartialMetric_chainSum_sub hp v u w z
  have hs1 := le_mul_of_one_le_left ((hp.nonneg u w).trans h1) hs
  have hsum_mul : ∑ i : Fin v, d₁ (z i) (z i) ≤ s * ∑ i : Fin v, d₁ (z i) (z i) :=
    le_mul_of_one_le_left (Finset.sum_nonneg fun i _ ↦ hp.nonneg (z i) (z i)) hs
  have hsum_eq : ∑ i : Fin v, (d₁ (z i) (z i) + d₂ (z i) (z i)) = ∑ i : Fin v, d₁ (z i) (z i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [h0 (z i), add_zero]
  rw [chainSum_add, hsum_eq]; linarith

/-- Sharp repair of Proposition 1 under `IsPartialBvSMetric`: the sum $d_1 + d_2$ of a partial
metric $d_1$ and an unrestricted $b_v(s)$ metric $d_2$ is a partial $b_v(s)$ metric. -/
theorem isPartialBvSMetric_add_of_isPartialMetric_of_isUnrestrictedBvSMetric {v : ℕ} {s : ℝ}
    {d₁ d₂ : E → E → ℝ} (hp : Metric.IsPartialMetric d₁)
    (hd : IsUnrestrictedBvSMetric v s d₂) :
    IsPartialBvSMetric v s (fun u w ↦ d₁ u w + d₂ u w) :=
  ⟨hd.one_le_v, hd.one_le_s, fun u w ↦ add_nonneg (hp.nonneg u w) (hd.nonneg u w),
    partialMetric_add_eq_iff hp hd.self hd.nonneg hd.eq_zero_iff.mp,
    fun u w ↦ by
      dsimp only
      rw [hd.self u, add_zero]
      exact le_add_of_le_of_nonneg (hp.self_le u w) (hd.nonneg u w),
    fun u w ↦ congrArg₂ (· + ·) (hp.symm u w) (hd.symm u w),
    fun u w z ↦ partialMetric_add_polygon hp hd.one_le_s hd.self u w z (hd.polygon u w z)⟩

/-- Sum of a partial metric $d_1$ and a $b$-metric $d_2$ with constant $s$ is a partial $b_v(s^v)$
metric for every $v \ge 1$. -/
theorem isPartialBvSMetric_add_of_isPartialMetric_of_isBMetric {v : ℕ} (hv : 1 ≤ v) {s : ℝ}
    {d₁ d₂ : E → E → ℝ} (hp : Metric.IsPartialMetric d₁) (hd : BMetric.IsBMetric s d₂) :
    IsPartialBvSMetric v (s ^ v) (fun u w ↦ d₁ u w + d₂ u w) :=
  isPartialBvSMetric_add_of_isPartialMetric_of_isUnrestrictedBvSMetric hp
    (isUnrestrictedBvSMetric_of_isBMetric hv hd)

/-- Sharp repair of Proposition 1 under `IsDistinctPartialBvSMetric`: the sum $d_1 + d_2$ of any
partial metric $d_1$ and any $b_v(s)$ metric $d_2$ is a distinct-intermediary partial $b_v(s)$
metric. -/
theorem isDistinctPartialBvSMetric_add_of_isPartialMetric_of_isBvSMetric {v : ℕ} {s : ℝ}
    {d₁ d₂ : E → E → ℝ} (hp : Metric.IsPartialMetric d₁) (hd : IsBvSMetric v s d₂) :
    IsDistinctPartialBvSMetric v s (fun u w ↦ d₁ u w + d₂ u w) :=
  ⟨hd.one_le_v, hd.one_le_s, fun u w ↦ add_nonneg (hp.nonneg u w) (hd.nonneg u w),
    partialMetric_add_eq_iff hp hd.self hd.nonneg hd.eq_zero_iff.mp,
    fun u w ↦ by
      dsimp only
      rw [hd.self u, add_zero]
      exact le_add_of_le_of_nonneg (hp.self_le u w) (hd.nonneg u w),
    fun u w ↦ congrArg₂ (· + ·) (hp.symm u w) (hd.symm u w),
    fun u w z hinj hzu hzw ↦
      partialMetric_add_polygon hp hd.one_le_s hd.self u w z (hd.polygon hinj hzu hzw)⟩

/-- `RectangularMetric.finThreeDist` is a $b_2(1)$ metric on `Fin 3`. -/
theorem isBvSMetric_two_one_finThreeDist : IsBvSMetric 2 1 RectangularMetric.finThreeDist :=
  isBvSMetric_two_one_iff.mpr RectangularMetric.isRectangularMetric_finThreeDist

/-- Counterexample to the claim on line 239 of `arXiv:1806.02663v1`: `finThreeDist` is a
$b_2(1)$ metric on `Fin 3`, yet fails `IsPartialBvSMetric 2 1` at $(u, w) = (0, 2)$ with repeated
intermediate point $z_0 = z_1 = 1$. -/
theorem not_isPartialBvSMetric_finThreeDist :
    ¬ IsPartialBvSMetric 2 1 RectangularMetric.finThreeDist := by
  intro hp
  have hpoly := hp.polygon 0 2 (fun _ ↦ 1)
  rw [one_mul, chainSum_two, Fin.sum_univ_two] at hpoly
  norm_num [RectangularMetric.finThreeDist_def, Fin.ext_iff] at hpoly

/-- `RectangularMetric.finThreeDist` satisfies `IsDistinctPartialBvSMetric 2 1`, witnessing that
`IsPartialBvSMetric 2 1` is strictly stronger than `IsDistinctPartialBvSMetric 2 1`. -/
theorem isDistinctPartialBvSMetric_finThreeDist :
    IsDistinctPartialBvSMetric 2 1 RectangularMetric.finThreeDist :=
  isBvSMetric_two_one_finThreeDist.isDistinctPartialBvSMetric

/-- Concrete Matthews partial metric on `Fin 3` with strictly positive self-distances,
$d_1(a, b) = \frac{1}{10}(\max\{a, b\} + 1)$. -/
noncomputable def prop1CounterPartial (a b : Fin 3) : ℝ :=
  (1 / 10 : ℝ) * (max (a.val : ℝ) (b.val : ℝ) + 1)

lemma prop1CounterPartial_def (a b : Fin 3) :
    prop1CounterPartial a b = (1 / 10 : ℝ) * (max (a.val : ℝ) (b.val : ℝ) + 1) := rfl
@[simp, grind =] lemma prop1CounterPartial_apply (a b : Fin 3) :
    prop1CounterPartial a b = (1 / 10 : ℝ) * (max (a.val : ℝ) (b.val : ℝ) + 1) := rfl

/-- `prop1CounterPartial` is a genuine Matthews partial metric on `Fin 3`. -/
theorem isPartialMetric_prop1CounterPartial : Metric.IsPartialMetric prop1CounterPartial := by
  rw [Metric.isPartialMetric_iff]
  refine ⟨fun a b ↦ by simp only [prop1CounterPartial_apply]; positivity,
    fun a b ↦ ⟨fun h ↦ by subst h; simp, fun ⟨haa, _⟩ ↦ ?_⟩,
    fun a b ↦ by
      simp only [prop1CounterPartial_apply, max_self]
      linarith [le_max_left (a.val : ℝ) (b.val : ℝ)],
    fun a b ↦ by simp only [prop1CounterPartial_apply, max_comm],
    fun a b c ↦ by
      simp only [prop1CounterPartial_apply, max_self]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num⟩
  simp only [prop1CounterPartial_apply, max_self] at haa
  exact Fin.ext (Nat.cast_injective (by linarith : (a.val : ℝ) = (b.val : ℝ)))

/-- Every point has strictly positive self-distance under `prop1CounterPartial`. -/
theorem prop1CounterPartial_self_pos (a : Fin 3) : 0 < prop1CounterPartial a a := by
  simp only [prop1CounterPartial_apply, max_self]; positivity

/-- Counterexample to Proposition 1 of `arXiv:1806.02663v1`: `prop1CounterPartial` is a partial
metric and `finThreeDist` is a $b_2(1)$ metric on `Fin 3`, yet their sum fails `IsPartialBvSMetric
2 1`. -/
theorem not_isPartialBvSMetric_prop1Counter :
    ¬ IsPartialBvSMetric 2 1
      (fun a b : Fin 3 ↦ prop1CounterPartial a b + RectangularMetric.finThreeDist a b) := by
  intro hp
  have hpoly := hp.polygon 0 2 (fun _ ↦ 1)
  rw [one_mul, chainSum_two, Fin.sum_univ_two] at hpoly
  norm_num [prop1CounterPartial_apply, RectangularMetric.finThreeDist_def, Fin.ext_iff] at hpoly

/-- Non-converse witness for Section 2.1 (line 240): for every $v \ge 1$ and $s \ge 1$,
`prop1CounterPartial` is a partial $b_v(s)$ metric on `Fin 3` that is not a $b_v(t)$ metric for
any $t \in \mathbb{R}$. -/
theorem isPartialBvSMetric_and_not_isBvSMetric_prop1Counter {v : ℕ} (hv : 1 ≤ v) {s : ℝ}
    (hs : 1 ≤ s) (t : ℝ) :
    IsPartialBvSMetric v s prop1CounterPartial ∧ ¬ IsBvSMetric v t prop1CounterPartial := by
  refine ⟨isPartialBvSMetric_of_isPartialMetric hv hs isPartialMetric_prop1CounterPartial, ?_⟩
  intro hb; linarith [hb.self 0, prop1CounterPartial_self_pos 0]

/-! #### Definition 7 (Convergence, Cauchyness, Completeness) and Definition 8 -/

/-- Completeness helper for partial $b_v(s)$ metric spaces (Definition 7): if $(E, \rho)$ is
metric-like complete (`Metric.IsMetricLikeComplete`) and $\rho(u_m, u_n) \to 0$ as
$m, n \to \infty$, then $(u_n)$ is metric-like Cauchy and admits $b \in E$ with
`Metric.MetricLikeConvergesTo ρ u b`, $\rho(b, b) = 0$, and $\rho(u_n, b) \to 0$. -/
theorem exists_limit_zero_of_tendsto_prod_zero {ρ : E → E → ℝ} {u : ℕ → E}
    (hcomp : Metric.IsMetricLikeComplete ρ)
    (hlim : Tendsto (fun p : ℕ × ℕ ↦ ρ (u p.1) (u p.2)) (atTop ×ˢ atTop) (nhds 0)) :
    Metric.IsMetricLikeCauchy ρ u ∧
      ∃ b : E, Metric.MetricLikeConvergesTo ρ u b ∧ ρ b b = 0 ∧
        Tendsto (fun n ↦ ρ (u n) b) atTop (nhds 0) := by
  have hcauchy : Metric.IsMetricLikeCauchy ρ u := Metric.isMetricLikeCauchy_iff.mpr ⟨0, hlim⟩
  rcases (Metric.isMetricLikeComplete_iff.mp hcomp) u hcauchy with ⟨b, hb_conv, hb_prod⟩
  have hbb : ρ b b = 0 := tendsto_nhds_unique hb_prod hlim
  exact ⟨hcauchy, b, Metric.metricLikeConvergesTo_iff.mpr hb_conv, hbb, by rwa [hbb] at hb_conv⟩

/-- Non-uniqueness of limits in partial $b_v(s)$ metric spaces (note following Definition 7):
for all $v \ge 1$ and $s \ge 1$, the constant sequence $u_n = 0$ in `(Fin 3, prop1CounterPartial)`
converges to both $1$ and $2$ under `Metric.MetricLikeConvergesTo`. -/
theorem exists_nonunique_limit_partialBvSMetric {v : ℕ} (hv : 1 ≤ v) {s : ℝ} (hs : 1 ≤ s) :
    ∃ (ρ : Fin 3 → Fin 3 → ℝ) (u : ℕ → Fin 3) (a b : Fin 3),
      IsPartialBvSMetric v s ρ ∧ a ≠ b ∧
        Metric.MetricLikeConvergesTo ρ u a ∧ Metric.MetricLikeConvergesTo ρ u b := by
  refine ⟨prop1CounterPartial, fun _ ↦ 0, 1, 2,
    isPartialBvSMetric_of_isPartialMetric hv hs isPartialMetric_prop1CounterPartial,
    by decide, ?_, ?_⟩
  · rw [Metric.metricLikeConvergesTo_iff]
    have hval : (fun _ : ℕ ↦ prop1CounterPartial 0 1) = fun _ ↦ prop1CounterPartial 1 1 :=
      funext fun _ ↦ by norm_num [prop1CounterPartial_apply]
    rw [hval]; exact tendsto_const_nhds
  · rw [Metric.metricLikeConvergesTo_iff]
    have hval : (fun _ : ℕ ↦ prop1CounterPartial 0 2) = fun _ ↦ prop1CounterPartial 2 2 :=
      funext fun _ ↦ by norm_num [prop1CounterPartial_apply]
    rw [hval]; exact tendsto_const_nhds

/-- A function $\rho : E \times E \to \mathbb{R}$ is a *partial $v$-generalized metric*
(Definition 8 of `arXiv:1806.02663v1`) for $v \ge 1$ if it satisfies the axioms of a partial
$b_v(s)$ metric with $s = 1$. -/
def IsPartialVGeneralizedMetric (v : ℕ) (ρ : E → E → ℝ) : Prop :=
  1 ≤ v ∧ (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧
    (∀ u w, ρ u u ≤ ρ u w) ∧ (∀ u w, ρ u w = ρ w u) ∧
    ∀ u w (z : Fin v → E), ρ u w ≤ chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i)

lemma isPartialVGeneralizedMetric_def (v : ℕ) (ρ : E → E → ℝ) :
    IsPartialVGeneralizedMetric v ρ = (1 ≤ v ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧ (∀ u w, ρ u u ≤ ρ u w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E),
        ρ u w ≤ chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i)) := rfl

@[grind =] lemma isPartialVGeneralizedMetric_iff {v : ℕ} {ρ : E → E → ℝ} :
    IsPartialVGeneralizedMetric v ρ ↔ 1 ≤ v ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, u = w ↔ ρ u u = ρ u w ∧ ρ u w = ρ w w) ∧ (∀ u w, ρ u u ≤ ρ u w) ∧
      (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E),
        ρ u w ≤ chainSum ρ v u w z - ∑ i : Fin v, ρ (z i) (z i) := Iff.rfl

/-- Equivalence between partial $v$-generalized metrics (Definition 8) and partial $b_v(1)$
metrics. -/
@[simp, grind =]
theorem isPartialVGeneralizedMetric_iff_isPartialBvSMetric_one {v : ℕ} {ρ : E → E → ℝ} :
    IsPartialVGeneralizedMetric v ρ ↔ IsPartialBvSMetric v 1 ρ := by
  rw [isPartialVGeneralizedMetric_iff, isPartialBvSMetric_iff]; simp

lemma IsPartialVGeneralizedMetric.isPartialBvSMetric {v : ℕ} {ρ : E → E → ℝ}
    (h : IsPartialVGeneralizedMetric v ρ) : IsPartialBvSMetric v 1 ρ :=
  isPartialVGeneralizedMetric_iff_isPartialBvSMetric_one.mp h

end PartialBvSMetric

/-! ### Subsection 2.2: Extended $b$-Metrics, $b_v(\theta)$ Metrics, Example 1, and Def 11 -/

section BvThetaMetric

variable {E : Type*}

/-- A function $\rho : E \times E \to \mathbb{R}$ is an *extended $b$-metric* with control function
$\theta : E \times E \to [1, \infty)$ (Kamran et al., Definition 9) if $\theta(u, w) \ge 1$,
$\rho$ is nonnegative, $\rho(u, w) = 0 \iff u = w$, $\rho$ is symmetric, and
$\rho(u, w) \le \theta(u, w) (\rho(u, v) + \rho(v, w))$ for all $u, v, w \in E$. -/
def IsExtendedBMetric (θ : E → E → ℝ) (ρ : E → E → ℝ) : Prop :=
  (∀ u w, 1 ≤ θ u w) ∧ (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, ρ u w = 0 ↔ u = w) ∧
    (∀ u w, ρ u w = ρ w u) ∧ ∀ u v w, ρ u w ≤ θ u w * (ρ u v + ρ v w)

lemma isExtendedBMetric_def (θ : E → E → ℝ) (ρ : E → E → ℝ) :
    IsExtendedBMetric θ ρ = ((∀ u w, 1 ≤ θ u w) ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, ρ u w = 0 ↔ u = w) ∧ (∀ u w, ρ u w = ρ w u) ∧
      ∀ u v w, ρ u w ≤ θ u w * (ρ u v + ρ v w)) := rfl

@[simp, grind =] lemma isExtendedBMetric_iff {θ : E → E → ℝ} {ρ : E → E → ℝ} :
    IsExtendedBMetric θ ρ ↔ (∀ u w, 1 ≤ θ u w) ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, ρ u w = 0 ↔ u = w) ∧ (∀ u w, ρ u w = ρ w u) ∧
      ∀ u v w, ρ u w ≤ θ u w * (ρ u v + ρ v w) := Iff.rfl

lemma IsExtendedBMetric.one_le_theta {θ ρ : E → E → ℝ} (h : IsExtendedBMetric θ ρ) (u w : E) :
    1 ≤ θ u w := h.1 u w
lemma IsExtendedBMetric.theta_pos {θ ρ : E → E → ℝ} (h : IsExtendedBMetric θ ρ) (u w : E) :
    0 < θ u w := zero_lt_one.trans_le (h.one_le_theta u w)
lemma IsExtendedBMetric.nonneg {θ ρ : E → E → ℝ} (h : IsExtendedBMetric θ ρ) (u w : E) :
    0 ≤ ρ u w := h.2.1 u w
lemma IsExtendedBMetric.eq_zero_iff {θ ρ : E → E → ℝ} (h : IsExtendedBMetric θ ρ) {u w : E} :
    ρ u w = 0 ↔ u = w := h.2.2.1 u w
lemma IsExtendedBMetric.self {θ ρ : E → E → ℝ} (h : IsExtendedBMetric θ ρ) (u : E) :
    ρ u u = 0 := h.eq_zero_iff.mpr rfl
lemma IsExtendedBMetric.pos_of_ne {θ ρ : E → E → ℝ} (h : IsExtendedBMetric θ ρ) {u w : E}
    (huw : u ≠ w) : 0 < ρ u w :=
  lt_of_le_of_ne (h.nonneg u w) (Ne.symm (mt h.eq_zero_iff.mp huw))
lemma IsExtendedBMetric.symm {θ ρ : E → E → ℝ} (h : IsExtendedBMetric θ ρ) (u w : E) :
    ρ u w = ρ w u := h.2.2.2.1 u w
lemma IsExtendedBMetric.triangle {θ ρ : E → E → ℝ} (h : IsExtendedBMetric θ ρ) (u v w : E) :
    ρ u w ≤ θ u w * (ρ u v + ρ v w) := h.2.2.2.2 u v w

/-- Every $b$-metric with constant $s$ is an extended $b$-metric with constant control function
$\theta(u, w) = s$. -/
theorem isExtendedBMetric_const_of_isBMetric {s : ℝ} {ρ : E → E → ℝ} (h : BMetric.IsBMetric s ρ) :
    IsExtendedBMetric (fun _ _ ↦ s) ρ :=
  ⟨fun _ _ ↦ h.one_le, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm, fun u v w ↦ h.triangle u w v⟩

/-- On a nonempty set, an extended $b$-metric with constant control function $\theta(u, w) = s$
is equivalent to a $b$-metric with constant $s$. -/
theorem isExtendedBMetric_const_iff [Nonempty E] {s : ℝ} {ρ : E → E → ℝ} :
    IsExtendedBMetric (fun _ _ ↦ s) ρ ↔ BMetric.IsBMetric s ρ := by
  rw [isExtendedBMetric_iff, BMetric.isBMetric_iff]
  refine ⟨fun ⟨ht, hn, he, hs, htr⟩ ↦ ?_,
    fun ⟨hs, hn, he, hsy, htr⟩ ↦ ⟨fun _ _ ↦ hs, hn, he, hsy, fun u v w ↦ htr u w v⟩⟩
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ⟨ht x₀ x₀, hn, he, hs, fun u w v ↦ htr u v w⟩

/-- A function $\rho : E \times E \to \mathbb{R}$ is a *$b_v(\theta)$ metric* (Definition 10) for
$v \ge 1$ and $\theta : E \times E \to [1, \infty)$ if $\rho$ is nonnegative,
$\rho(u, w) = 0 \iff u = w$, $\rho$ is symmetric, and
$\rho(u, w) \le \theta(u, w) \cdot \mathrm{chainSum}\,\rho\,v\,u\,w\,z$ whenever $u, z_0, \dots,
z_{v-1}, w$ are pairwise distinct. -/
def IsBvThetaMetric (v : ℕ) (θ : E → E → ℝ) (ρ : E → E → ℝ) : Prop :=
  1 ≤ v ∧ (∀ u w, 1 ≤ θ u w) ∧ (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, ρ u w = 0 ↔ u = w) ∧
    (∀ u w, ρ u w = ρ w u) ∧
    ∀ u w (z : Fin v → E), u ≠ w → Function.Injective z → (∀ i, z i ≠ u) → (∀ i, z i ≠ w) →
      ρ u w ≤ θ u w * chainSum ρ v u w z

lemma isBvThetaMetric_def (v : ℕ) (θ : E → E → ℝ) (ρ : E → E → ℝ) :
    IsBvThetaMetric v θ ρ = (1 ≤ v ∧ (∀ u w, 1 ≤ θ u w) ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, ρ u w = 0 ↔ u = w) ∧ (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E),
        u ≠ w → Function.Injective z → (∀ i, z i ≠ u) → (∀ i, z i ≠ w) →
        ρ u w ≤ θ u w * chainSum ρ v u w z) := rfl

@[simp, grind =] lemma isBvThetaMetric_iff {v : ℕ} {θ : E → E → ℝ} {ρ : E → E → ℝ} :
    IsBvThetaMetric v θ ρ ↔ 1 ≤ v ∧ (∀ u w, 1 ≤ θ u w) ∧ (∀ u w, 0 ≤ ρ u w) ∧
      (∀ u w, ρ u w = 0 ↔ u = w) ∧ (∀ u w, ρ u w = ρ w u) ∧ ∀ u w (z : Fin v → E),
        u ≠ w → Function.Injective z → (∀ i, z i ≠ u) → (∀ i, z i ≠ w) →
        ρ u w ≤ θ u w * chainSum ρ v u w z := Iff.rfl

lemma IsBvThetaMetric.one_le_v {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ) :
    1 ≤ v := h.1
lemma IsBvThetaMetric.one_le_theta {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ)
    (u w : E) : 1 ≤ θ u w := h.2.1 u w
lemma IsBvThetaMetric.theta_pos {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ)
    (u w : E) : 0 < θ u w := zero_lt_one.trans_le (h.one_le_theta u w)
lemma IsBvThetaMetric.nonneg {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ)
    (u w : E) : 0 ≤ ρ u w := h.2.2.1 u w
lemma IsBvThetaMetric.eq_zero_iff {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ)
    {u w : E} : ρ u w = 0 ↔ u = w := h.2.2.2.1 u w
lemma IsBvThetaMetric.self {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ) (u : E) :
    ρ u u = 0 := h.eq_zero_iff.mpr rfl
lemma IsBvThetaMetric.pos_of_ne {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ)
    {u w : E} (huw : u ≠ w) : 0 < ρ u w :=
  lt_of_le_of_ne (h.nonneg u w) (Ne.symm (mt h.eq_zero_iff.mp huw))
lemma IsBvThetaMetric.symm {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ)
    (u w : E) : ρ u w = ρ w u := h.2.2.2.2.1 u w
lemma IsBvThetaMetric.polygon_ne {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ)
    {u w : E} {z : Fin v → E} (huw : u ≠ w) (hinj : Function.Injective z) (hzu : ∀ i, z i ≠ u)
    (hzw : ∀ i, z i ≠ w) : ρ u w ≤ θ u w * chainSum ρ v u w z :=
  h.2.2.2.2.2 u w z huw hinj hzu hzw

/-- Polygon inequality for a $b_v(\theta)$ metric without requiring $u \ne w$ (when $u = w$,
$\rho(u, u) = 0 \le \theta(u, u) \cdot \mathrm{chainSum}\,\rho\,v\,u\,u\,z$). -/
theorem IsBvThetaMetric.polygon {v : ℕ} {θ ρ : E → E → ℝ} (h : IsBvThetaMetric v θ ρ)
    {u w : E} {z : Fin v → E} (hinj : Function.Injective z) (hzu : ∀ i, z i ≠ u)
    (hzw : ∀ i, z i ≠ w) : ρ u w ≤ θ u w * chainSum ρ v u w z := by
  by_cases huw : u = w
  · subst huw
    rw [h.self u]
    exact mul_nonneg (h.theta_pos u u).le (chainSum_nonneg h.nonneg v u u z)
  · exact h.polygon_ne huw hinj hzu hzw

/-- Pulling back a $b_v(\theta)$ metric along an injective map $f : Y \to E$ yields a
$b_v(\theta \circ (f \times f))$ metric on $Y$. -/
theorem IsBvThetaMetric.comp_injective {Y : Type*} {v : ℕ} {θ ρ : E → E → ℝ}
    (h : IsBvThetaMetric v θ ρ) {f : Y → E} (hf : Function.Injective f) :
    IsBvThetaMetric v (fun a b ↦ θ (f a) (f b)) (fun a b ↦ ρ (f a) (f b)) := by
  refine ⟨h.one_le_v, fun a b ↦ h.one_le_theta (f a) (f b), fun a b ↦ h.nonneg (f a) (f b),
    fun a b ↦ h.eq_zero_iff.trans hf.eq_iff, fun a b ↦ h.symm (f a) (f b),
    fun a b z hab hinj hza hzb ↦ ?_⟩
  rw [chainSum_comp]
  exact h.polygon_ne (hf.ne hab) (hf.comp hinj) (fun i ↦ hf.ne (hza i)) (fun i ↦ hf.ne (hzb i))

/-- Boundedness condition on the control function $\theta : E \times E \to \mathbb{R}$: there exists
$M \in \mathbb{R}$ with $\theta(u, w) \le M$ for all $u, w \in E$. -/
def IsThetaBounded (θ : E → E → ℝ) : Prop := ∃ M : ℝ, ∀ u w, θ u w ≤ M
lemma isThetaBounded_def (θ : E → E → ℝ) :
    IsThetaBounded θ = (∃ M : ℝ, ∀ u w, θ u w ≤ M) := rfl
@[simp, grind =] lemma isThetaBounded_iff {θ : E → E → ℝ} :
    IsThetaBounded θ ↔ ∃ M : ℝ, ∀ u w, θ u w ≤ M := Iff.rfl

/-! #### Remark 4: Seven Specializations of $b_v(\theta)$ Metric Spaces -/

/-- Every $b_v(s)$ metric is a $b_v(\theta)$ metric with constant $\theta(u, w) = s$. -/
theorem isBvThetaMetric_const_of_isBvSMetric {v : ℕ} {s : ℝ} {ρ : E → E → ℝ}
    (h : IsBvSMetric v s ρ) : IsBvThetaMetric v (fun _ _ ↦ s) ρ :=
  ⟨h.one_le_v, fun _ _ ↦ h.one_le_s, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm,
    fun _ _ _ _ hinj hzu hzw ↦ h.polygon hinj hzu hzw⟩

/-- Remark 4(1): on a nonempty set, $b_v(\theta)$ with $\theta(u, w) = s$ coincides with a
$b_v(s)$ metric. -/
theorem isBvThetaMetric_const_iff [Nonempty E] {v : ℕ} {s : ℝ} {ρ : E → E → ℝ} :
    IsBvThetaMetric v (fun _ _ ↦ s) ρ ↔ IsBvSMetric v s ρ := by
  refine ⟨fun h ↦ ?_, isBvThetaMetric_const_of_isBvSMetric⟩
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ⟨h.one_le_v, h.one_le_theta x₀ x₀, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm,
    fun _ _ _ hinj hzu hzw ↦ h.polygon hinj hzu hzw⟩

/-- Remark 4(2): a $b_1(\theta)$ metric is the same as an extended $b$-metric. -/
theorem isBvThetaMetric_one_iff {θ : E → E → ℝ} {ρ : E → E → ℝ} :
    IsBvThetaMetric 1 θ ρ ↔ IsExtendedBMetric θ ρ := by
  constructor
  · intro h
    refine ⟨h.one_le_theta, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm, fun u v w ↦ ?_⟩
    by_cases hvu : v = u
    · subst hvu; rw [h.self v, zero_add]
      exact le_mul_of_one_le_left (h.nonneg v w) (h.one_le_theta v w)
    · by_cases hvw : v = w
      · subst hvw; rw [h.self v, add_zero]
        exact le_mul_of_one_le_left (h.nonneg u v) (h.one_le_theta u v)
      · simpa using h.polygon (u := u) (w := w) (z := fun _ ↦ v)
          (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ hvu) (fun _ ↦ hvw)
  · intro h
    exact ⟨le_rfl, h.one_le_theta, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm,
      fun u w z _ _ _ _ ↦ by rw [chainSum_one]; exact h.triangle u (z 0) w⟩

/-- Every $b$-metric with constant $s$ is a $b_1(\theta)$ metric with $\theta(u, w) = s$. -/
theorem isBvThetaMetric_one_const_of_isBMetric {s : ℝ} {ρ : E → E → ℝ}
    (h : BMetric.IsBMetric s ρ) : IsBvThetaMetric 1 (fun _ _ ↦ s) ρ :=
  isBvThetaMetric_one_iff.mpr (isExtendedBMetric_const_of_isBMetric h)

/-- Remark 4(3): on a nonempty set, $b_1(\theta)$ with $\theta(u, w) = s$ coincides with a
$b$-metric with constant $s$. -/
theorem isBvThetaMetric_one_const_iff [Nonempty E] {s : ℝ} {ρ : E → E → ℝ} :
    IsBvThetaMetric 1 (fun _ _ ↦ s) ρ ↔ BMetric.IsBMetric s ρ :=
  isBvThetaMetric_const_iff.trans isBvSMetric_one_left_iff

/-- Every rectangular $b$-metric with constant $s$ is a $b_2(\theta)$ metric with
$\theta(u, w) = s$. -/
theorem isBvThetaMetric_two_const_of_isRectangularBMetric {s : ℝ} {ρ : E → E → ℝ}
    (h : IsRectangularBMetric s ρ) : IsBvThetaMetric 2 (fun _ _ ↦ s) ρ :=
  isBvThetaMetric_const_of_isBvSMetric (isBvSMetric_two_iff.mpr h)

/-- Remark 4(4): on a nonempty set, $b_2(\theta)$ with $\theta(u, w) = s$ coincides with a
rectangular $b$-metric with constant $s$. -/
theorem isBvThetaMetric_two_const_iff [Nonempty E] {s : ℝ} {ρ : E → E → ℝ} :
    IsBvThetaMetric 2 (fun _ _ ↦ s) ρ ↔ IsRectangularBMetric s ρ :=
  isBvThetaMetric_const_iff.trans isBvSMetric_two_iff

/-- Remark 4(6): a $b_v(\theta)$ metric with $\theta(u, w) = 1$ coincides unconditionally with a
$v$-generalized metric. -/
theorem isBvThetaMetric_one_right_iff {v : ℕ} {ρ : E → E → ℝ} :
    IsBvThetaMetric v (fun _ _ ↦ 1) ρ ↔ IsVGeneralizedMetric v ρ := by
  rw [isVGeneralizedMetric_iff, isBvThetaMetric_iff, isBvSMetric_iff]
  constructor
  · rintro ⟨hv, _, hnonneg, heq, hsymm, hpoly⟩
    refine ⟨hv, le_rfl, hnonneg, heq, hsymm, fun u w z hinj hzu hzw ↦ ?_⟩
    by_cases huw : u = w
    · subst huw; rw [(heq u u).mpr rfl, one_mul]; exact chainSum_nonneg hnonneg v u u z
    · exact hpoly u w z huw hinj hzu hzw
  · rintro ⟨hv, _, hnonneg, heq, hsymm, hpoly⟩
    exact ⟨hv, fun _ _ ↦ le_rfl, hnonneg, heq, hsymm,
      fun u w z _ hinj hzu hzw ↦ hpoly u w z hinj hzu hzw⟩

/-- Remark 4(5): a $b_2(\theta)$ metric with $\theta(u, w) = 1$ coincides unconditionally with a
Branciari rectangular metric. -/
theorem isBvThetaMetric_two_one_iff {ρ : E → E → ℝ} :
    IsBvThetaMetric 2 (fun _ _ ↦ 1) ρ ↔ RectangularMetric.IsRectangularMetric ρ :=
  isBvThetaMetric_one_right_iff.trans (isBvSMetric_one_right_iff.symm.trans isBvSMetric_two_one_iff)

/-- Remark 4(7): a $b_1(\theta)$ metric with $\theta(u, w) = 1$ coincides unconditionally with the
ordinary metric axioms. -/
theorem isBvThetaMetric_one_one_iff {ρ : E → E → ℝ} :
    IsBvThetaMetric 1 (fun _ _ ↦ 1) ρ ↔
      (∀ u w, 0 ≤ ρ u w) ∧ (∀ u w, ρ u w = 0 ↔ u = w) ∧
        (∀ u w, ρ u w = ρ w u) ∧ ∀ u w c, ρ u w ≤ ρ u c + ρ c w :=
  isBvThetaMetric_one_right_iff.trans (isBvSMetric_one_right_iff.symm.trans isBvSMetric_one_one_iff)

/-- Every metric space distance `dist` is a $b_1(\theta)$ metric with $\theta(u, w) = 1$. -/
theorem isBvThetaMetric_one_one_dist [MetricSpace E] :
    IsBvThetaMetric 1 (fun _ _ ↦ 1) (dist : E → E → ℝ) :=
  isBvThetaMetric_one_right_iff.mpr (isBvSMetric_one_right_iff.mp isBvSMetric_one_one_dist)

end BvThetaMetric

/-! #### Example 1 (`arXiv:1806.02663v1` Section 2.2) -/

section ExampleOne

/-- Control function $\theta(u, w) = 3 + u + w$ on $\mathbb{N}$ from Example 1 of
`arXiv:1806.02663v1`. -/
def example1Theta (u w : ℕ) : ℝ := 3 + (u : ℝ) + (w : ℝ)

lemma example1Theta_def (u w : ℕ) : example1Theta u w = 3 + (u : ℝ) + (w : ℝ) := rfl
@[simp, grind =] lemma example1Theta_apply (u w : ℕ) :
    example1Theta u w = 3 + (u : ℝ) + (w : ℝ) := rfl

/-- Distance function $\rho_\theta$ on $\mathbb{N}$ from Example 1 of `arXiv:1806.02663v1`,
setting $\rho_\theta(u, w) = 6$ for distinct $u, w \in \{1, 2\}$, $1$ for other distinct pairs,
and $0$ on the diagonal. -/
def example1Dist (u w : ℕ) : ℝ :=
  if u = w then 0
  else if (u = 1 ∨ u = 2) ∧ (w = 1 ∨ w = 2) then 6 else 1

lemma example1Dist_def (u w : ℕ) : example1Dist u w =
    if u = w then 0 else if (u = 1 ∨ u = 2) ∧ (w = 1 ∨ w = 2) then 6 else 1 := rfl
@[simp, grind =] lemma example1Dist_apply (u w : ℕ) : example1Dist u w =
    if u = w then 0 else if (u = 1 ∨ u = 2) ∧ (w = 1 ∨ w = 2) then 6 else 1 := rfl

private lemma one_le_example1Dist_of_ne {u w : ℕ} (huw : u ≠ w) : 1 ≤ example1Dist u w := by
  rw [example1Dist_def]
  split_ifs with h
  · exact absurd h huw
  · norm_num
  · norm_num

/-- Example 1: `(ℕ, example1Dist)` is a $b_5(\theta)$ metric space with control function
`example1Theta`. -/
theorem isBvThetaMetric_example1Dist : IsBvThetaMetric 5 example1Theta example1Dist := by
  refine ⟨by omega, fun u w ↦ by
      simp only [example1Theta_apply]
      linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) w],
    fun u w ↦ by rw [example1Dist_def]; split_ifs <;> norm_num,
    fun u w ↦ by rw [example1Dist_def]; split_ifs with h1 <;> simp [h1],
    fun u w ↦ by
      rw [example1Dist_def, example1Dist_def]
      split_ifs <;> simp_all [eq_comm, and_comm],
    fun u w z huw _ hzu _ ↦ ?_⟩
  have hchain_ge : 1 ≤ chainSum example1Dist 5 u w z := by
    rw [chainSum_succ]
    have h0 : 1 ≤ example1Dist u (z 0) := one_le_example1Dist_of_ne (hzu 0).symm
    have hrest : 0 ≤ chainSum example1Dist 4 (z 0) w (fun i ↦ z i.succ) :=
      chainSum_nonneg (fun a b ↦ by rw [example1Dist_def]; split_ifs <;> norm_num) _ _ _ _
    linarith
  have htheta_ge3 : 3 ≤ example1Theta u w := by
    simp only [example1Theta_apply]
    linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) w]
  rw [example1Dist_def]
  split_ifs with h1 h2
  · exact absurd h1 huw
  · have huw_sum : 3 ≤ (u : ℝ) + (w : ℝ) := by
      rcases h2 with ⟨rfl | rfl, rfl | rfl⟩
      · exact absurd rfl huw
      · norm_num
      · norm_num
      · exact absurd rfl huw
    have h6 : 6 ≤ example1Theta u w := by simp only [example1Theta_apply]; linarith
    nlinarith
  · nlinarith

/-- Restriction of Example 1 to the positive integers $\{n : \mathbb{N} \mid 1 \le n\}$ is a
$b_5(\theta)$ metric space. -/
theorem isBvThetaMetric_example1Dist_posNat :
    IsBvThetaMetric 5 (fun u w : {n : ℕ // 1 ≤ n} ↦ example1Theta u.1 w.1)
      (fun u w : {n : ℕ // 1 ≤ n} ↦ example1Dist u.1 w.1) :=
  isBvThetaMetric_example1Dist.comp_injective Subtype.val_injective

/-- `example1Dist` violates the ordinary triangle inequality at $(1, 2, 3)$. -/
theorem example1Dist_triangle_failure :
    example1Dist 1 2 > example1Dist 1 3 + example1Dist 3 2 := by
  norm_num [example1Dist_apply]

/-- The control function `example1Theta` in Example 1 is unbounded. -/
theorem not_isThetaBounded_example1Theta : ¬ IsThetaBounded example1Theta := by
  rintro ⟨M, hM⟩
  rcases exists_nat_gt M with ⟨N, hN⟩
  have hle := hM N 0
  simp only [example1Theta_apply, Nat.cast_zero, add_zero] at hle
  linarith

end ExampleOne

/-! #### Definition 11: Convergence, Cauchy Sequences, and Completeness in $b_v(\theta)$ Spaces -/

section BvThetaSequences

variable {E : Type*}

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ *converges* to $x \in E$ with respect to $\rho$
(Definition 11(a)) if $\forall \varepsilon > 0, \exists n_0, \forall n \ge n_0, \rho(u_n, x) <
\varepsilon$. -/
def BvThetaConvergesTo (ρ : E → E → ℝ) (u : ℕ → E) (x : E) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ρ (u n) x < ε

lemma bvThetaConvergesTo_def (ρ : E → E → ℝ) (u : ℕ → E) (x : E) :
    BvThetaConvergesTo ρ u x = (∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ρ (u n) x < ε) := rfl
@[simp, grind =] lemma bvThetaConvergesTo_iff {ρ : E → E → ℝ} {u : ℕ → E} {x : E} :
    BvThetaConvergesTo ρ u x ↔ ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ρ (u n) x < ε := Iff.rfl

/-- A sequence $(u_n)_{n \in \mathbb{N}}$ is *Cauchy* with respect to $\rho$ (Definition 11(b))
if $\forall \varepsilon > 0, \exists n_0, \forall n \ge n_0, \forall p > 0, \rho(u_n, u_{n+p}) <
\varepsilon$. -/
def IsBvThetaCauchy (ρ : E → E → ℝ) (u : ℕ → E) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p > 0, ρ (u n) (u (n + p)) < ε

lemma isBvThetaCauchy_def (ρ : E → E → ℝ) (u : ℕ → E) :
    IsBvThetaCauchy ρ u = (∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p > 0, ρ (u n) (u (n + p)) < ε) := rfl
@[simp, grind =] lemma isBvThetaCauchy_iff {ρ : E → E → ℝ} {u : ℕ → E} :
    IsBvThetaCauchy ρ u ↔ ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p > 0, ρ (u n) (u (n + p)) < ε := Iff.rfl

/-- A space $(E, \rho)$ is *$b_v(\theta)$-complete* (Definition 11(c)) if every Cauchy sequence
converges in $E$. -/
def IsBvThetaComplete (ρ : E → E → ℝ) : Prop :=
  ∀ u : ℕ → E, IsBvThetaCauchy ρ u → ∃ x : E, BvThetaConvergesTo ρ u x

lemma isBvThetaComplete_def (ρ : E → E → ℝ) :
    IsBvThetaComplete ρ =
      (∀ u : ℕ → E, IsBvThetaCauchy ρ u → ∃ x : E, BvThetaConvergesTo ρ u x) := rfl
@[simp, grind =] lemma isBvThetaComplete_iff {ρ : E → E → ℝ} :
    IsBvThetaComplete ρ ↔
      ∀ u : ℕ → E, IsBvThetaCauchy ρ u → ∃ x : E, BvThetaConvergesTo ρ u x := Iff.rfl

/-- Under nonnegativity of $\rho$, `BvThetaConvergesTo ρ u x` is equivalent to
`Tendsto (fun n ↦ ρ (u n) x) atTop (nhds 0)`. -/
theorem bvThetaConvergesTo_iff_tendsto {ρ : E → E → ℝ} (hnonneg : ∀ a b, 0 ≤ ρ a b)
    {u : ℕ → E} {x : E} :
    BvThetaConvergesTo ρ u x ↔ Tendsto (fun n ↦ ρ (u n) x) atTop (nhds 0) := by
  rw [bvThetaConvergesTo_iff, _root_.Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (u n) x)]
    exact hn₀ n hn
  · rcases h ε hε with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hdist := hn₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (u n) x)] at hdist

/-- In any $b_v(\theta)$ metric space, `IsBvThetaCauchy ρ u` is equivalent to the symmetric
two-index condition $\forall \varepsilon > 0, \exists n_0, \forall m, n \ge n_0, \rho(u_m, u_n) <
\varepsilon$. -/
theorem isBvThetaCauchy_iff_forall_pair {v : ℕ} {θ ρ : E → E → ℝ}
    (hρ : IsBvThetaMetric v θ ρ) {u : ℕ → E} :
    IsBvThetaCauchy ρ u ↔ ∀ ε > 0, ∃ n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ n₀, ρ (u m) (u n) < ε := by
  rw [isBvThetaCauchy_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun m hm n hn ↦ ?_⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simpa [Nat.add_sub_of_le hlt.le] using hn₀ m hm (n - m) (Nat.sub_pos_of_lt hlt)
    · simpa [hρ.self (u m)] using hε
    · rw [hρ.symm (u m) (u n)]
      simpa [Nat.add_sub_of_le hgt.le] using hn₀ n hn (m - n) (Nat.sub_pos_of_lt hgt)
  · intro h ε hε
    rcases h ε hε with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hn p _ ↦ hn₀ n hn (n + p) (hn.trans (Nat.le_add_right n p))⟩

/-- In any $b_v(\theta)$ metric space, `IsBvThetaCauchy ρ u` is equivalent to product-filter
convergence $\rho(u_m, u_n) \to 0$ along `atTop ×ˢ atTop`. -/
theorem isBvThetaCauchy_iff_tendsto_prod {v : ℕ} {θ ρ : E → E → ℝ}
    (hρ : IsBvThetaMetric v θ ρ) {u : ℕ → E} :
    IsBvThetaCauchy ρ u ↔
      Tendsto (fun p : ℕ × ℕ ↦ ρ (u p.1) (u p.2)) (atTop ×ˢ atTop) (nhds 0) := by
  rw [isBvThetaCauchy_iff_forall_pair hρ]
  constructor
  · intro h
    rw [_root_.Metric.tendsto_nhds]
    intro ε hε
    rcases h ε hε with ⟨n₀, hn₀⟩
    refine Filter.mem_prod_iff.mpr ⟨Set.Ici n₀, Filter.Ici_mem_atTop n₀,
      Set.Ici n₀, Filter.Ici_mem_atTop n₀, fun p hp ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (hρ.nonneg _ _)] using hn₀ p.1 hp.1 p.2 hp.2
  · intro h ε hε
    have hmem : {p : ℕ × ℕ | ρ (u p.1) (u p.2) < ε} ∈ atTop ×ˢ atTop := by
      filter_upwards [h (_root_.Metric.ball_mem_nhds 0 hε)] with p hp
      have hp' : dist (ρ (u p.1) (u p.2)) 0 < ε := hp
      simpa [Real.dist_eq, abs_of_nonneg (hρ.nonneg (u p.1) (u p.2))] using hp'
    rcases Filter.mem_prod_iff.mp hmem with ⟨A, hA, B, hB, hAB⟩
    rcases mem_atTop_sets.mp hA with ⟨N₁, hN₁⟩
    rcases mem_atTop_sets.mp hB with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun m hm n hn ↦ hAB (Set.mk_mem_prod
      (hN₁ m ((le_max_left N₁ N₂).trans hm)) (hN₂ n ((le_max_right N₁ N₂).trans hn)))⟩

end BvThetaSequences

end Papers.arxiv_1806_02663
