module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Aqeel Ahmad Khan and Hafiza Arham
   Maqbool, "A multi-step approximant for fixed point problem and convex optimization problem in
   Hadamard spaces", arXiv:1802.09717 (v1), https://arxiv.org/abs/1802.09717. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Geometry.Metric.HadamardProximal.AsymptoticCenter
public import PaperLib.Geometry.Metric.HadamardProximal.Demiclosed
public import PaperLib.Geometry.Metric.HadamardProximal.Resolvent
public import PaperLib.Geometry.Metric.HadamardProximal.UniformConvexBicombing

/-!
# Definitions and Preliminaries for Multi-Step Proximal-Fixed-Point Iteration in Hadamard Spaces

This module formalizes the nonlinear operator classes, regularity hypotheses, solution sets, and
multi-step proximal-fixed-point iteration from `arXiv:1802.09717v1` (Muhammad Aqeel Ahmad Khan and
Hafiza Arham Maqbool, *"A multi-step approximant for fixed point problem and convex optimization
problem in Hadamard spaces"*):

- **Total asymptotically nonexpansive and quasi-nonexpansive mappings**
  (`Papers.arxiv_1802_09717.IsTotalAsymptoticallyNonexpansiveOn`,
  `Papers.arxiv_1802_09717.IsTotalAsymptoticallyQuasiNonexpansiveOn`), inclusion of nonexpansive
  self-mappings
  (`Papers.arxiv_1802_09717.isTotalAsymptoticallyNonexpansiveOn_of_dist_le`,
  `Papers.arxiv_1802_09717.isTotalAsymptoticallyNonexpansiveOn_zero_id_of_dist_le`), and the
  asymptotic linear growth condition `(C2)` (`Papers.arxiv_1802_09717.HasLinearGrowthFrom`,
  `Papers.arxiv_1802_09717.HasLinearGrowthFrom.apply_le_add_mul`).
- **Semi-compactness, Condition `(I)`, and common solution sets**
  (`Papers.arxiv_1802_09717.IsSemiCompactOn`,
  `Papers.arxiv_1802_09717.isSemiCompactOn_of_isCompact`,
  `Papers.arxiv_1802_09717.not_isSemiCompactOn_closedBall_lp_two`,
  `Papers.arxiv_1802_09717.IsConditionIGauge`,
  `Papers.arxiv_1802_09717.SatisfiesFamilyConditionIOn`,
  `Papers.arxiv_1802_09717.commonSolutionSet`,
  `Papers.arxiv_1802_09717.augmentedFamily`,
  `Papers.arxiv_1802_09717.fixedPoints_augmentedFamily_eq_commonSolutionSet`).
- **The $m$-stage proximal-fixed-point iteration `(3.1)`**
  (`Papers.arxiv_1802_09717.multiStepChain`,
  `Papers.arxiv_1802_09717.multiStepProxZ`, `Papers.arxiv_1802_09717.multiStepStage`,
  `Papers.arxiv_1802_09717.multiStepProxStep`,
  `Papers.arxiv_1802_09717.multiStepProxSeq`) together with closedness and geodesic-convexity
  invariance on $C$.

## Main declarations

- `Papers.arxiv_1802_09717.IsTotalAsymptoticallyNonexpansiveOn`,
  `Papers.arxiv_1802_09717.IsTotalAsymptoticallyQuasiNonexpansiveOn`,
  `Papers.arxiv_1802_09717.HasLinearGrowthFrom`: operator and growth hypotheses on subsets of
  pseudometric spaces.
- `Papers.arxiv_1802_09717.IsSemiCompactOn`, `Papers.arxiv_1802_09717.IsConditionIGauge`,
  `Papers.arxiv_1802_09717.SatisfiesFamilyConditionIOn`: compactness and metric regularity
  conditions for strong convergence.
- `Papers.arxiv_1802_09717.commonSolutionSet`, `Papers.arxiv_1802_09717.augmentedFamily`,
  `Papers.arxiv_1802_09717.fixedPoints_augmentedFamily_eq_commonSolutionSet`: joint fixed-point
  and constrained minimizer locus $\mathbb{F}$ and its augmented resolvent-operator
  characterization.
- `Papers.arxiv_1802_09717.multiStepChain`, `Papers.arxiv_1802_09717.multiStepProxZ`,
  `Papers.arxiv_1802_09717.multiStepStage`, `Papers.arxiv_1802_09717.multiStepProxStep`,
  `Papers.arxiv_1802_09717.multiStepProxSeq`: the multi-step proximal-fixed-point scheme `(3.1)`
  and its $C$-invariance properties.

## Source correspondence

In `arXiv:1802.09717v1`:
- Section 2 (Preliminaries): `Papers.arxiv_1802_09717.IsTotalAsymptoticallyNonexpansiveOn`,
  `Papers.arxiv_1802_09717.IsTotalAsymptoticallyQuasiNonexpansiveOn`,
  `Papers.arxiv_1802_09717.IsSemiCompactOn`, `Papers.arxiv_1802_09717.IsConditionIGauge`,
  `Papers.arxiv_1802_09717.SatisfiesFamilyConditionIOn`.
- Section 3, condition `(C2)` and equation `(3.1)`: `Papers.arxiv_1802_09717.HasLinearGrowthFrom`,
  `Papers.arxiv_1802_09717.commonSolutionSet`, `Papers.arxiv_1802_09717.augmentedFamily`,
  `Papers.arxiv_1802_09717.multiStepChain`, `Papers.arxiv_1802_09717.multiStepProxZ`,
  `Papers.arxiv_1802_09717.multiStepStage`, `Papers.arxiv_1802_09717.multiStepProxStep`,
  `Papers.arxiv_1802_09717.multiStepProxSeq`.

## Formalization notes

Formalization notes regarding minor typographical slips in `arXiv:1802.09717v1` (see also
`README.md`, `## Formalization Notes`):
- In equation `(3.1)`, the intermediate stage written $y_{in} = (1 - \alpha_n) y_{(i+n)n} \oplus
  \alpha_n T_{i+1}^n y_{(i+1)n}$ has subscript $(i + n)n$ in the first argument where $(i + 1)n$ is
  intended; `Papers.arxiv_1802_09717.multiStepChain` and `Papers.arxiv_1802_09717.multiStepStage`
  use stage $i + 1$ consistently.
- In Section 3, condition `(C2)` is first stated with dummy variable $\theta_i \ge M_i$ and later
  restated with $\lambda_i \ge M_i$ (reusing the symbol of the control sequence $\lambda_{in}$);
  `Papers.arxiv_1802_09717.HasLinearGrowthFrom` quantifies cleanly over a fresh real variable
  $\theta \ge M$.
- In Section 3, Condition `(I)` for the augmented family $\{T_i, J_k\}$ is applied pointwise along
  $x_n \in C$ so that at each point either one of the $T_i$ or $J_{k_0}$ bounds
  $g(d(x, \mathbb{F}))$; `Papers.arxiv_1802_09717.SatisfiesFamilyConditionIOn` models this
  pointwise family condition and
  `Papers.arxiv_1802_09717.satisfiesFamilyConditionIOn_of_exists_member` records the uniform
  single-member specialization from Section 2.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_1802_09717

open Metric

/-! ### Total asymptotically nonexpansive mappings and linear growth `(C2)` -/

section TotalAsymptoticallyNonexpansive

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping `T : X → X` is *total asymptotically nonexpansive* on `C ⊆ X` with nonnegative null
control sequences `lam, mu : ℕ → ℝ` and strictly increasing continuous modulus `ξ : ℝ → ℝ` on
`[0, ∞)` satisfying `ξ 0 = 0` if every `x, y ∈ C` and `n : ℕ` satisfy
`dist (T^[n + 1] x) (T^[n + 1] y) ≤ dist x y + lam n * ξ (dist x y) + mu n`. -/
def IsTotalAsymptoticallyNonexpansiveOn (C : Set X) (lam mu : ℕ → ℝ) (ξ : ℝ → ℝ)
    (T : X → X) : Prop :=
  (∀ n, 0 ≤ lam n) ∧ (∀ n, 0 ≤ mu n) ∧
    Filter.Tendsto lam Filter.atTop (nhds 0) ∧
    Filter.Tendsto mu Filter.atTop (nhds 0) ∧
    StrictMonoOn ξ (Set.Ici 0) ∧ ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ n,
      dist (T^[n + 1] x) (T^[n + 1] y) ≤ dist x y + lam n * ξ (dist x y) + mu n

/-- Definitional equality for `Papers.arxiv_1802_09717.IsTotalAsymptoticallyNonexpansiveOn`. -/
theorem isTotalAsymptoticallyNonexpansiveOn_def (C : Set X) (lam mu : ℕ → ℝ) (ξ : ℝ → ℝ)
    (T : X → X) :
    IsTotalAsymptoticallyNonexpansiveOn C lam mu ξ T =
      ((∀ n, 0 ≤ lam n) ∧ (∀ n, 0 ≤ mu n) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        Filter.Tendsto mu Filter.atTop (nhds 0) ∧
        StrictMonoOn ξ (Set.Ici 0) ∧ ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ n,
          dist (T^[n + 1] x) (T^[n + 1] y) ≤ dist x y + lam n * ξ (dist x y) + mu n) :=
  (rfl)

@[simp, grind =]
theorem isTotalAsymptoticallyNonexpansiveOn_iff {C : Set X} {lam mu : ℕ → ℝ} {ξ : ℝ → ℝ}
    {T : X → X} :
    IsTotalAsymptoticallyNonexpansiveOn C lam mu ξ T ↔
      (∀ n, 0 ≤ lam n) ∧ (∀ n, 0 ≤ mu n) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        Filter.Tendsto mu Filter.atTop (nhds 0) ∧
        StrictMonoOn ξ (Set.Ici 0) ∧ ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ n,
          dist (T^[n + 1] x) (T^[n + 1] y) ≤ dist x y + lam n * ξ (dist x y) + mu n :=
  Iff.rfl

/-- A mapping `T : X → X` is *total asymptotically quasi-nonexpansive* on `C ⊆ X` with parameters
`(lam, mu, ξ)` if `fixedPointsOn C T` is nonempty, `lam` and `mu` are nonnegative null sequences,
`ξ` is strictly increasing and continuous on `[0, ∞)` with `ξ 0 = 0`, and every `x ∈ C`,
`p ∈ fixedPointsOn C T`, and `n : ℕ` satisfy
`dist (T^[n + 1] x) p ≤ dist x p + lam n * ξ (dist x p) + mu n`. -/
def IsTotalAsymptoticallyQuasiNonexpansiveOn (C : Set X) (lam mu : ℕ → ℝ) (ξ : ℝ → ℝ)
    (T : X → X) : Prop :=
  (fixedPointsOn C T).Nonempty ∧
    (∀ n, 0 ≤ lam n) ∧ (∀ n, 0 ≤ mu n) ∧
    Filter.Tendsto lam Filter.atTop (nhds 0) ∧
    Filter.Tendsto mu Filter.atTop (nhds 0) ∧
    StrictMonoOn ξ (Set.Ici 0) ∧ ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T → ∀ n,
      dist (T^[n + 1] x) p ≤ dist x p + lam n * ξ (dist x p) + mu n

/-- Definitional equality for `Papers.arxiv_1802_09717.IsTotalAsymptoticallyQuasiNonexpansiveOn`.
-/
theorem isTotalAsymptoticallyQuasiNonexpansiveOn_def (C : Set X) (lam mu : ℕ → ℝ) (ξ : ℝ → ℝ)
    (T : X → X) :
    IsTotalAsymptoticallyQuasiNonexpansiveOn C lam mu ξ T =
      ((fixedPointsOn C T).Nonempty ∧
        (∀ n, 0 ≤ lam n) ∧ (∀ n, 0 ≤ mu n) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        Filter.Tendsto mu Filter.atTop (nhds 0) ∧
        StrictMonoOn ξ (Set.Ici 0) ∧ ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T → ∀ n,
          dist (T^[n + 1] x) p ≤ dist x p + lam n * ξ (dist x p) + mu n) :=
  (rfl)

@[simp, grind =]
theorem isTotalAsymptoticallyQuasiNonexpansiveOn_iff {C : Set X} {lam mu : ℕ → ℝ} {ξ : ℝ → ℝ}
    {T : X → X} :
    IsTotalAsymptoticallyQuasiNonexpansiveOn C lam mu ξ T ↔
      (fixedPointsOn C T).Nonempty ∧
        (∀ n, 0 ≤ lam n) ∧ (∀ n, 0 ≤ mu n) ∧
        Filter.Tendsto lam Filter.atTop (nhds 0) ∧
        Filter.Tendsto mu Filter.atTop (nhds 0) ∧
        StrictMonoOn ξ (Set.Ici 0) ∧ ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃p⦄, p ∈ fixedPointsOn C T → ∀ n,
          dist (T^[n + 1] x) p ≤ dist x p + lam n * ξ (dist x p) + mu n :=
  Iff.rfl

/-- Every total asymptotically nonexpansive mapping on `C` with at least one fixed point in `C` is
total asymptotically quasi-nonexpansive on `C` with the same parameters. -/
theorem IsTotalAsymptoticallyNonexpansiveOn.isTotalAsymptoticallyQuasiNonexpansiveOn
    {C : Set X} {lam mu : ℕ → ℝ} {ξ : ℝ → ℝ} {T : X → X}
    (hT : IsTotalAsymptoticallyNonexpansiveOn C lam mu ξ T)
    (hfix : (fixedPointsOn C T).Nonempty) :
    IsTotalAsymptoticallyQuasiNonexpansiveOn C lam mu ξ T := by
  obtain ⟨hlam, hmu, hlam0, hmu0, hξm, hξc, hξ0, hdist⟩ := hT
  refine ⟨hfix, hlam, hmu, hlam0, hmu0, hξm, hξc, hξ0, fun x hx p hp n ↦ ?_⟩
  obtain ⟨hpC, hp_fix⟩ := mem_fixedPointsOn_iff.1 hp
  simpa only [(hp_fix.iterate (n + 1)).eq] using hdist hx hpC n

/-- Every nonexpansive self-mapping of `C` is total asymptotically nonexpansive on `C` for any
admissible nonnegative null sequences `lam, mu` and modulus `ξ`. -/
theorem isTotalAsymptoticallyNonexpansiveOn_of_dist_le {C : Set X} {lam mu : ℕ → ℝ} {ξ : ℝ → ℝ}
    {T : X → X} (hMaps : Set.MapsTo T C C)
    (hdist : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → dist (T x) (T y) ≤ dist x y)
    (hlam : ∀ n, 0 ≤ lam n) (hmu : ∀ n, 0 ≤ mu n)
    (hlam0 : Filter.Tendsto lam Filter.atTop (nhds 0))
    (hmu0 : Filter.Tendsto mu Filter.atTop (nhds 0))
    (hξ_mono : StrictMonoOn ξ (Set.Ici 0)) (hξ_cont : ContinuousOn ξ (Set.Ici 0))
    (hξ0 : ξ 0 = 0) :
    IsTotalAsymptoticallyNonexpansiveOn C lam mu ξ T := by
  have hiter : ∀ k ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → dist (T^[k] x) (T^[k] y) ≤ dist x y := by
    intro k; induction k with
    | zero => intro _ _ _ _; exact le_rfl
    | succ k ih =>
      intro x hx y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hdist (hMaps.iterate k hx) (hMaps.iterate k hy)).trans (ih hx hy)
  refine ⟨hlam, hmu, hlam0, hmu0, hξ_mono, hξ_cont, hξ0, fun x hx y hy n ↦ ?_⟩
  have hξ_nonneg : 0 ≤ ξ (dist x y) := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
    · rw [← h0, hξ0]
    · exact hξ0 ▸ (hξ_mono (mem_Ici.2 le_rfl) (mem_Ici.2 dist_nonneg) hpos).le
  have hpert : 0 ≤ lam n * ξ (dist x y) + mu n :=
    add_nonneg (mul_nonneg (hlam n) hξ_nonneg) (hmu n)
  linarith [hiter (n + 1) hx hy]

/-- Every nonexpansive self-mapping of `C` is total asymptotically nonexpansive on `C` with zero
error sequences and identity modulus `id`. -/
theorem isTotalAsymptoticallyNonexpansiveOn_zero_id_of_dist_le {C : Set X} {T : X → X}
    (hMaps : Set.MapsTo T C C)
    (hdist : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → dist (T x) (T y) ≤ dist x y) :
    IsTotalAsymptoticallyNonexpansiveOn C (fun _ ↦ 0) (fun _ ↦ 0) id T :=
  isTotalAsymptoticallyNonexpansiveOn_of_dist_le hMaps hdist (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    tendsto_const_nhds tendsto_const_nhds (strictMono_id.strictMonoOn _) continuous_id.continuousOn
    rfl

end TotalAsymptoticallyNonexpansive

section LinearGrowth

/-- Asymptotic linear growth condition `(C2)` on `ξ : ℝ → ℝ`: `0 < M`, `0 < M_star`, and
`ξ θ ≤ M_star * θ` for all `θ ≥ M`. -/
def HasLinearGrowthFrom (M M_star : ℝ) (ξ : ℝ → ℝ) : Prop :=
  0 < M ∧ 0 < M_star ∧ ∀ ⦃θ : ℝ⦄, M ≤ θ → ξ θ ≤ M_star * θ

/-- Definitional equality for `Papers.arxiv_1802_09717.HasLinearGrowthFrom`. -/
theorem hasLinearGrowthFrom_def (M M_star : ℝ) (ξ : ℝ → ℝ) :
    HasLinearGrowthFrom M M_star ξ =
      (0 < M ∧ 0 < M_star ∧ ∀ ⦃θ : ℝ⦄, M ≤ θ → ξ θ ≤ M_star * θ) :=
  (rfl)

@[simp, grind =]
theorem hasLinearGrowthFrom_iff {M M_star : ℝ} {ξ : ℝ → ℝ} :
    HasLinearGrowthFrom M M_star ξ ↔
      0 < M ∧ 0 < M_star ∧ ∀ ⦃θ : ℝ⦄, M ≤ θ → ξ θ ≤ M_star * θ :=
  Iff.rfl

/-- Global affine bound from `HasLinearGrowthFrom`: if `ξ` is strictly increasing on `[0, ∞)` with
`ξ 0 = 0` and satisfies `HasLinearGrowthFrom M M_star ξ`, then `0 ≤ ξ M` and
`ξ θ ≤ ξ M + M_star * θ` for every `θ ≥ 0`. -/
theorem HasLinearGrowthFrom.apply_le_add_mul {M M_star : ℝ} {ξ : ℝ → ℝ}
    (h : HasLinearGrowthFrom M M_star ξ) (hξ_mono : StrictMonoOn ξ (Set.Ici 0)) (hξ0 : ξ 0 = 0) :
    0 ≤ ξ M ∧ ∀ ⦃θ : ℝ⦄, 0 ≤ θ → ξ θ ≤ ξ M + M_star * θ := by
  obtain ⟨hM, hM_star, hlin⟩ := h
  have hξM : 0 ≤ ξ M := hξ0 ▸ (hξ_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hM.le) hM).le
  refine ⟨hξM, fun θ hθ ↦ ?_⟩
  rcases lt_or_ge θ M with hlt | hge
  · have hle : ξ θ ≤ ξ M := (hξ_mono (mem_Ici.2 hθ) (mem_Ici.2 hM.le) hlt).le
    linarith [mul_nonneg hM_star.le hθ]
  · linarith [hlin hge]

end LinearGrowth

/-! ### Semi-compactness, Condition `(I)`, and common solution sets -/

section SemiCompactAndConditionI

/-- A mapping `T : X → X` is *semi-compact* on `C ⊆ X` if every bounded sequence `x : ℕ → X` in `C`
satisfying `dist (x n) (T (x n)) → 0` admits a convergent subsequence. -/
def IsSemiCompactOn {X : Type*} [PseudoMetricSpace X] (C : Set X) (T : X → X) : Prop :=
  ∀ ⦃x : ℕ → X⦄, (∀ n, x n ∈ C) → Bornology.IsBounded (Set.range x) →
    Filter.Tendsto (fun n ↦ dist (x n) (T (x n))) Filter.atTop (nhds 0) →
    ∃ p : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds p)

/-- Definitional equality for `Papers.arxiv_1802_09717.IsSemiCompactOn`. -/
theorem isSemiCompactOn_def {X : Type*} [PseudoMetricSpace X] (C : Set X) (T : X → X) :
    IsSemiCompactOn C T =
      (∀ ⦃x : ℕ → X⦄, (∀ n, x n ∈ C) → Bornology.IsBounded (Set.range x) →
        Filter.Tendsto (fun n ↦ dist (x n) (T (x n))) Filter.atTop (nhds 0) →
        ∃ p : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds p)) :=
  (rfl)

@[simp, grind =]
theorem isSemiCompactOn_iff {X : Type*} [PseudoMetricSpace X] {C : Set X} {T : X → X} :
    IsSemiCompactOn C T ↔
      ∀ ⦃x : ℕ → X⦄, (∀ n, x n ∈ C) → Bornology.IsBounded (Set.range x) →
        Filter.Tendsto (fun n ↦ dist (x n) (T (x n))) Filter.atTop (nhds 0) →
        ∃ p : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds p) :=
  Iff.rfl

/-- Every mapping on a compact subset `C` of a pseudometric space is semi-compact on `C`. -/
theorem isSemiCompactOn_of_isCompact {X : Type*} [PseudoMetricSpace X] {C : Set X}
    (hC : IsCompact C) (T : X → X) : IsSemiCompactOn C T := by
  intro x hxC _ _
  obtain ⟨p, _, φ, hφ, hp⟩ := hC.isSeqCompact hxC
  exact ⟨p, φ, hφ, hp⟩

/-- Negative benchmark on $\ell^2(\mathbb{N})$: on the closed unit ball of `lp (fun _ : ℕ ↦ ℝ) 2`,
the identity map is not semi-compact, witnessed by the standard basis `n ↦ lp.single 2 n 1`. -/
theorem not_isSemiCompactOn_closedBall_lp_two :
    ¬ IsSemiCompactOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) id := by
  intro hsc
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by
    dsimp [e]; rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  have he_mem (n : ℕ) : e n ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [mem_closedBall_zero_iff, he_norm]
  have he_bdd : Bornology.IsBounded (Set.range e) :=
    Metric.isBounded_closedBall.subset (range_subset_iff.2 he_mem)
  have he_disp : Tendsto (fun n ↦ dist (e n) (id (e n))) atTop (𝓝 0) := by
    simp only [id_eq, dist_self]; exact tendsto_const_nhds
  obtain ⟨p, φ, hφ, hp⟩ := hsc he_mem he_bdd he_disp
  have hΔ_sub : DeltaConverges (e ∘ φ) 0 :=
    deltaConverges_iff.2 ⟨he_bdd.subset (range_comp_subset_range φ e), fun ψ hψ ↦
      (deltaConverges_iff.1 deltaConverges_lp_single_two).2 (φ ∘ ψ) (hφ.comp hψ)⟩
  have hp0 : p = 0 := (DeltaConverges.of_tendsto hp).unique hΔ_sub
  subst hp0
  have hnorm : Tendsto (fun n ↦ ‖e (φ n)‖) atTop (𝓝 ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖) := hp.norm
  simp_rw [he_norm, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

/-- A function `g : ℝ → ℝ` is a *Condition `(I)` gauge* if it is nondecreasing on `[0, ∞)`,
vanishes at `0`, and is strictly positive on `(0, ∞)`. -/
def IsConditionIGauge (g : ℝ → ℝ) : Prop :=
  MonotoneOn g (Set.Ici 0) ∧ g 0 = 0 ∧ ∀ ⦃t : ℝ⦄, 0 < t → 0 < g t

/-- Definitional equality for `Papers.arxiv_1802_09717.IsConditionIGauge`. -/
theorem isConditionIGauge_def (g : ℝ → ℝ) :
    IsConditionIGauge g = (MonotoneOn g (Set.Ici 0) ∧ g 0 = 0 ∧ ∀ ⦃t : ℝ⦄, 0 < t → 0 < g t) :=
  (rfl)

@[simp, grind =]
theorem isConditionIGauge_iff {g : ℝ → ℝ} :
    IsConditionIGauge g ↔ MonotoneOn g (Set.Ici 0) ∧ g 0 = 0 ∧ ∀ ⦃t : ℝ⦄, 0 < t → 0 < g t :=
  Iff.rfl

/-- If `g` is a Condition `(I)` gauge and a nonnegative sequence `d : ℕ → ℝ` satisfies
`g (d n) → 0`, then `d n → 0`. -/
theorem IsConditionIGauge.tendsto_zero_of_tendsto_comp {g : ℝ → ℝ} (hg : IsConditionIGauge g)
    {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (hlim : Filter.Tendsto (fun n ↦ g (d n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds (hg.2.2 hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd n)]
  by_contra! hge
  exact (hN n hn).not_ge (hg.1 (mem_Ici.2 hε.le) (mem_Ici.2 (hd n)) hge)

/-- An indexed family `S : ι → X → X` satisfies *Condition `(I)`* on `C ⊆ X` if the common
fixed-point set `F = C ∩ ⋂ i, fixedPoints (S i)` is nonempty and there exists a Condition `(I)`
gauge `g` such that for every `x ∈ C`, at least one member `S i` satisfies
`g (infDist x F) ≤ dist x (S i x)`. -/
def SatisfiesFamilyConditionIOn {X : Type*} [PseudoMetricSpace X] {ι : Type*} (C : Set X)
    (S : ι → X → X) : Prop :=
  (C ∩ ⋂ i, Function.fixedPoints (S i)).Nonempty ∧
    ∃ g : ℝ → ℝ, IsConditionIGauge g ∧
      ∀ x ∈ C, ∃ i : ι,
        g (Metric.infDist x (C ∩ ⋂ j, Function.fixedPoints (S j))) ≤ dist x (S i x)

/-- Definitional equality for `Papers.arxiv_1802_09717.SatisfiesFamilyConditionIOn`. -/
theorem satisfiesFamilyConditionIOn_def {X : Type*} [PseudoMetricSpace X] {ι : Type*} (C : Set X)
    (S : ι → X → X) :
    SatisfiesFamilyConditionIOn C S =
      ((C ∩ ⋂ i, Function.fixedPoints (S i)).Nonempty ∧
        ∃ g : ℝ → ℝ, IsConditionIGauge g ∧
          ∀ x ∈ C, ∃ i : ι,
            g (Metric.infDist x (C ∩ ⋂ j, Function.fixedPoints (S j))) ≤ dist x (S i x)) :=
  (rfl)

@[simp, grind =]
theorem satisfiesFamilyConditionIOn_iff {X : Type*} [PseudoMetricSpace X] {ι : Type*} {C : Set X}
    {S : ι → X → X} :
    SatisfiesFamilyConditionIOn C S ↔
      (C ∩ ⋂ i, Function.fixedPoints (S i)).Nonempty ∧
        ∃ g : ℝ → ℝ, IsConditionIGauge g ∧
          ∀ x ∈ C, ∃ i : ι,
            g (Metric.infDist x (C ∩ ⋂ j, Function.fixedPoints (S j))) ≤ dist x (S i x) :=
  Iff.rfl

/-- Uniform single-member Condition `(I)` implies `SatisfiesFamilyConditionIOn`. -/
theorem satisfiesFamilyConditionIOn_of_exists_member {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} {C : Set X} {S : ι → X → X}
    (hne : (C ∩ ⋂ i, Function.fixedPoints (S i)).Nonempty) {g : ℝ → ℝ} (hg : IsConditionIGauge g)
    (hmem : ∃ i : ι, ∀ x ∈ C,
      g (Metric.infDist x (C ∩ ⋂ j, Function.fixedPoints (S j))) ≤ dist x (S i x)) :
    SatisfiesFamilyConditionIOn C S :=
  let ⟨i, hi⟩ := hmem
  ⟨hne, g, hg, fun x hx ↦ ⟨i, hi x hx⟩⟩

end SemiCompactAndConditionI

section CommonSolutionSet

/-- The common solution set `𝔽 = (C ∩ ⋂_{i < m} Fix(T_i)) ∩ arg min_{y ∈ C} f(y)` of the joint
common-fixed-point and constrained convex minimization problem on `C`. -/
def commonSolutionSet {X : Type*} {m : ℕ} (C : Set X) (f : X → EReal)
    (T : Fin m → X → X) : Set X :=
  (C ∩ ⋂ i, Function.fixedPoints (T i)) ∩ Metric.minimizersOn C f

/-- Definitional equality for `Papers.arxiv_1802_09717.commonSolutionSet`. -/
theorem commonSolutionSet_def {X : Type*} {m : ℕ} (C : Set X) (f : X → EReal)
    (T : Fin m → X → X) :
    commonSolutionSet C f T =
      (C ∩ ⋂ i, Function.fixedPoints (T i)) ∩ Metric.minimizersOn C f :=
  (rfl)

@[simp, grind =]
theorem mem_commonSolutionSet_iff {X : Type*} {m : ℕ} {C : Set X} {f : X → EReal}
    {T : Fin m → X → X} {p : X} :
    p ∈ commonSolutionSet C f T ↔
      p ∈ C ∧ (∀ i, Function.IsFixedPt (T i) p) ∧ p ∈ Metric.minimizersOn C f := by
  simp [commonSolutionSet_def, Function.mem_fixedPoints, and_assoc]

/-- Identification of `commonSolutionSet C f T` with
`(⋂ i, fixedPointsOn C (T i)) ∩ minimizersOn C f`. -/
theorem commonSolutionSet_eq_iInter_fixedPointsOn {X : Type*} {m : ℕ} (C : Set X) (f : X → EReal)
    (T : Fin m → X → X) :
    commonSolutionSet C f T = (⋂ i, fixedPointsOn C (T i)) ∩ Metric.minimizersOn C f := by
  ext p
  simp only [mem_commonSolutionSet_iff, mem_inter_iff, mem_iInter, mem_fixedPointsOn_iff]
  exact ⟨fun ⟨hpC, hfix, hmin⟩ ↦ ⟨fun i ↦ ⟨hpC, hfix i⟩, hmin⟩,
    fun ⟨hfix, hmin⟩ ↦ ⟨Metric.minimizersOn_subset C f hmin, fun i ↦ (hfix i).2, hmin⟩⟩

/-- Every element of `commonSolutionSet C f T` belongs to `C`. -/
theorem commonSolutionSet_subset {X : Type*} {m : ℕ} (C : Set X) (f : X → EReal)
    (T : Fin m → X → X) : commonSolutionSet C f T ⊆ C :=
  fun _ hp ↦ (mem_commonSolutionSet_iff.1 hp).1

/-- A nonempty common solution set `commonSolutionSet C f T` witnesses that `f` is finite at some
point of `C`. -/
theorem exists_mem_ne_top_of_commonSolutionSet {X : Type*} {m : ℕ} {C : Set X}
    {f : X → EReal} {T : Fin m → X → X} (hF : (commonSolutionSet C f T).Nonempty) :
    ∃ y ∈ C, f y ≠ ⊤ := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨hpC, _, hpmin⟩ := mem_commonSolutionSet_iff.1 hp
  exact ⟨p, hpC, (Metric.mem_minimizersOn_iff.1 hpmin).2.1⟩

private lemma isClosed_fixedPoints_on_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (hC : IsClosed C) {S : X → X} (hS : ContinuousOn S C) :
    IsClosed {x ∈ C | Function.IsFixedPt S x} := by
  rw [isClosed_iff_clusterPt]
  intro x hx
  have hsub : {y ∈ C | Function.IsFixedPt S y} ⊆ C := fun _ hy ↦ hy.1
  have hxC : x ∈ C :=
    hC.closure_subset (mem_closure_iff_clusterPt.2 (hx.mono (principal_mono.2 hsub)))
  have hl_le : 𝓝 x ⊓ 𝓟 {y ∈ C | Function.IsFixedPt S y} ≤ 𝓝[C] x :=
    inf_le_inf_left (𝓝 x) (principal_mono.2 hsub)
  have h1 : Tendsto S (𝓝 x ⊓ 𝓟 {y ∈ C | Function.IsFixedPt S y}) (𝓝 (S x)) :=
    (hS x hxC).mono_left hl_le
  have h2 : Tendsto S (𝓝 x ⊓ 𝓟 {y ∈ C | Function.IsFixedPt S y}) (𝓝 x) :=
    (tendsto_id.mono_left inf_le_left).congr'
      (eventually_of_mem (mem_inf_of_right (mem_principal_self _)) fun _ hy ↦ hy.2.symm)
  have : (𝓝 x ⊓ 𝓟 {y ∈ C | Function.IsFixedPt S y}).NeBot := hx
  exact ⟨hxC, tendsto_nhds_unique h1 h2⟩

/-- On any Hausdorff topological space (in particular, any metric space), if `C` is closed, `f` is
lower semicontinuous, and each `T i` is continuous on `C`, then `commonSolutionSet C f T` is
closed. -/
theorem isClosed_commonSolutionSet {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}
    {C : Set X} {f : X → EReal} {T : Fin m → X → X} (hC : IsClosed C)
    (hf : LowerSemicontinuous f) (hT : ∀ i, ContinuousOn (T i) C) :
    IsClosed (commonSolutionSet C f T) := by
  have heq : commonSolutionSet C f T =
      (C ∩ ⋂ i, {x ∈ C | Function.IsFixedPt (T i) x}) ∩ Metric.minimizersOn C f := by
    ext x; simp only [mem_commonSolutionSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨hxC, hfix, hmin⟩ ↦ ⟨⟨hxC, fun i ↦ ⟨hxC, hfix i⟩⟩, hmin⟩,
      fun ⟨⟨hxC, hfix⟩, hmin⟩ ↦ ⟨hxC, fun i ↦ (hfix i).2, hmin⟩⟩
  rw [heq]
  exact (hC.inter (isClosed_iInter fun i ↦ isClosed_fixedPoints_on_closed hC (hT i))).inter
    (Metric.isClosed_minimizersOn hC hf)

/-- The augmented `(m + 1)`-operator family `{J_{C, k₀}^f} ∪ {T_i}_{i < m}` indexed by
`Option (Fin m)`, mapping `none` to `hadamardResolventOn C f k₀` and `some i` to `T i`. -/
def augmentedFamily {X : Type*} [MetricSpace X] {m : ℕ} (C : Set X) (f : X → EReal)
    (T : Fin m → X → X) (k₀ : ℝ) : Option (Fin m) → X → X
  | none => Metric.hadamardResolventOn C f k₀
  | some i => T i

@[simp, grind =]
theorem augmentedFamily_none {X : Type*} [MetricSpace X] {m : ℕ} (C : Set X) (f : X → EReal)
    (T : Fin m → X → X) (k₀ : ℝ) :
    augmentedFamily C f T k₀ none = Metric.hadamardResolventOn C f k₀ :=
  (rfl)

@[simp, grind =]
theorem augmentedFamily_some {X : Type*} [MetricSpace X] {m : ℕ} (C : Set X) (f : X → EReal)
    (T : Fin m → X → X) (k₀ : ℝ) (i : Fin m) :
    augmentedFamily C f T k₀ (some i) = T i :=
  (rfl)

/-- On a Hadamard space with `k₀ > 0`, the common fixed-point set on `C` of
`augmentedFamily C f T k₀` coincides with `commonSolutionSet C f T`. -/
theorem fixedPoints_augmentedFamily_eq_commonSolutionSet {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ} {C : Set X} {f : X → EReal}
    {T : Fin m → X → X} {k₀ : ℝ} (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf : TauCeti.IsProper f) (hdom : ∃ y ∈ C, f y ≠ ⊤)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f) (hk₀ : 0 < k₀) :
    (C ∩ ⋂ o : Option (Fin m), Function.fixedPoints (augmentedFamily C f T k₀ o)) =
      commonSolutionSet C f T := by
  ext p
  simp only [mem_inter_iff, mem_iInter, Option.forall, augmentedFamily_none, augmentedFamily_some,
    Function.mem_fixedPoints,
    Metric.isFixedPt_hadamardResolventOn_iff hCcl hCconv hf hdom hconv hlsc hk₀,
    mem_commonSolutionSet_iff]
  tauto

end CommonSolutionSet

/-! ### Multi-step proximal-fixed-point iteration `(3.1)` -/

section MultiStepIteration

/-- Backward `m`-stage geodesic Mann-type chain on a `CAT(0)` metric space: starting from terminal
anchor `z` at index `Fin.last m`, each stage `i.castSucc` combines `stage i.succ` with
`(T i)^[iter] (stage i.succ)` along `catZeroGeodesic` at weight `α_n`. -/
noncomputable def multiStepChain {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    {m : ℕ} → (Fin m → X → X) → ℝ → ℕ → X → Fin (m + 1) → X
  | 0, _, _, _, z => fun _ ↦ z
  | _ + 1, T, α_n, iter, z =>
      let rest := multiStepChain (T ∘ Fin.succ) α_n iter z
      Fin.cons (TauCeti.catZeroGeodesic (rest 0) ((T 0)^[iter] (rest 0)) α_n) rest

@[simp, grind =]
theorem multiStepChain_zero {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (T : Fin 0 → X → X) (α_n : ℝ) (iter : ℕ) (z : X) (j : Fin 1) :
    multiStepChain T α_n iter z j = z :=
  (rfl)

/-- Head step of `multiStepChain` for a `(m + 1)`-operator family. -/
theorem multiStepChain_succ_zero {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (T : Fin (m + 1) → X → X) (α_n : ℝ) (iter : ℕ) (z : X) :
    multiStepChain T α_n iter z 0 =
      TauCeti.catZeroGeodesic (multiStepChain (T ∘ Fin.succ) α_n iter z 0)
        ((T 0)^[iter] (multiStepChain (T ∘ Fin.succ) α_n iter z 0)) α_n :=
  (rfl)

/-- Tail shift of `multiStepChain` along `Fin.succ`. -/
theorem multiStepChain_succ_succ {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (T : Fin (m + 1) → X → X) (α_n : ℝ) (iter : ℕ) (z : X) (j : Fin (m + 1)) :
    multiStepChain T α_n iter z j.succ = multiStepChain (T ∘ Fin.succ) α_n iter z j :=
  (rfl)

@[simp, grind =]
theorem multiStepChain_last {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (T : Fin m → X → X) (α_n : ℝ) (iter : ℕ) (z : X) :
    multiStepChain T α_n iter z (Fin.last m) = z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Fin.succ_last, multiStepChain_succ_succ]
    exact ih (T ∘ Fin.succ)

@[simp, grind =]
theorem multiStepChain_castSucc {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (T : Fin m → X → X) (α_n : ℝ) (iter : ℕ) (z : X) (i : Fin m) :
    multiStepChain T α_n iter z i.castSucc =
      TauCeti.catZeroGeodesic (multiStepChain T α_n iter z i.succ)
        ((T i)^[iter] (multiStepChain T α_n iter z i.succ)) α_n := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.castSucc_zero, multiStepChain_succ_zero, multiStepChain_succ_succ]
    · rw [← Fin.succ_castSucc, multiStepChain_succ_succ, multiStepChain_succ_succ]
      exact ih (T ∘ Fin.succ) j

/-- Geodesic-convexity invariance of `multiStepChain`: if `C` is geodesically convex, each `T i`
maps `C` to `C`, `α_n ∈ [0, 1]`, and `z ∈ C`, then every stage of `multiStepChain` lies in `C`. -/
theorem multiStepChain_mem {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    {C : Set X} (hCconv : IsGeodesicallyConvex C) {T : Fin m → X → X}
    (hMaps : ∀ i, Set.MapsTo (T i) C C) {α_n : ℝ} (hα : α_n ∈ Set.Icc 0 1) (iter : ℕ) {z : X}
    (hz : z ∈ C) (j : Fin (m + 1)) :
    multiStepChain T α_n iter z j ∈ C := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    have hrest : ∀ r, multiStepChain (T ∘ Fin.succ) α_n iter z r ∈ C :=
      ih (fun r ↦ hMaps r.succ)
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · rw [multiStepChain_succ_zero]
      exact isGeodesicallyConvex_iff.1 hCconv
        (TauCeti.isGeodesicSegment_catZeroGeodesic _ _)
        (hrest 0) ((hMaps 0).iterate iter (hrest 0)) α_n hα
    · rw [multiStepChain_succ_succ]
      exact hrest r

/-- The proximal stage `z_n = J_{C, k_n}^f(x)` of the multi-step scheme `(3.1)`. -/
noncomputable def multiStepProxZ {X : Type*} [MetricSpace X] (C : Set X) (f : X → EReal)
    (k : ℕ → ℝ) (n : ℕ) (x : X) : X :=
  Metric.hadamardResolventOn C f (k n) x

/-- Definitional equality for `Papers.arxiv_1802_09717.multiStepProxZ`. -/
theorem multiStepProxZ_def {X : Type*} [MetricSpace X] (C : Set X) (f : X → EReal) (k : ℕ → ℝ)
    (n : ℕ) :
    multiStepProxZ C f k n = Metric.hadamardResolventOn C f (k n) :=
  (rfl)

@[simp, grind =]
theorem multiStepProxZ_apply {X : Type*} [MetricSpace X] (C : Set X) (f : X → EReal) (k : ℕ → ℝ)
    (n : ℕ) (x : X) :
    multiStepProxZ C f k n x = Metric.hadamardResolventOn C f (k n) x :=
  (rfl)

/-- Stage `j ∈ Fin (m + 1)` of step `n` of the multi-step proximal-fixed-point scheme `(3.1)` from
current point `x`, anchored at `multiStepProxZ C f k n x` with iterate exponent `n + 1`. -/
noncomputable def multiStepStage {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (n : ℕ) (x : X)
    (j : Fin (m + 1)) : X :=
  multiStepChain T (α n) (n + 1) (multiStepProxZ C f k n x) j

/-- Definitional equality for `Papers.arxiv_1802_09717.multiStepStage`. -/
theorem multiStepStage_def {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (n : ℕ) (x : X)
    (j : Fin (m + 1)) :
    multiStepStage C f T α k n x j =
      multiStepChain T (α n) (n + 1) (multiStepProxZ C f k n x) j :=
  (rfl)

@[simp, grind =]
theorem multiStepStage_last {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (n : ℕ) (x : X) :
    multiStepStage C f T α k n x (Fin.last m) = Metric.hadamardResolventOn C f (k n) x := by
  rw [multiStepStage_def, multiStepChain_last, multiStepProxZ_apply]

@[simp, grind =]
theorem multiStepStage_castSucc {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (n : ℕ) (x : X) (i : Fin m) :
    multiStepStage C f T α k n x i.castSucc =
      TauCeti.catZeroGeodesic (multiStepStage C f T α k n x i.succ)
        ((T i)^[n + 1] (multiStepStage C f T α k n x i.succ)) (α n) :=
  multiStepChain_castSucc T (α n) (n + 1) (multiStepProxZ C f k n x) i

/-- Full one-step transition map `x ↦ x_{n+1}` of `(3.1)`, equal to stage `0` of
`multiStepStage`. -/
noncomputable def multiStepProxStep {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {m : ℕ} (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (n : ℕ) (x : X) : X :=
  multiStepStage C f T α k n x 0

/-- Definitional equality for `Papers.arxiv_1802_09717.multiStepProxStep`. -/
theorem multiStepProxStep_def {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (n : ℕ) (x : X) :
    multiStepProxStep C f T α k n x = multiStepStage C f T α k n x 0 :=
  (rfl)

/-- For an empty operator family (`m = 0`), `multiStepProxStep` reduces to the pure constrained
Moreau–Yosida resolvent step `hadamardResolventOn C f (k n) x`. -/
theorem multiStepProxStep_fin_zero {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (C : Set X) (f : X → EReal) (T : Fin 0 → X → X) (α k : ℕ → ℝ) (n : ℕ) (x : X) :
    multiStepProxStep C f T α k n x = Metric.hadamardResolventOn C f (k n) x := by
  rw [multiStepProxStep_def, show (0 : Fin 1) = Fin.last 0 from rfl, multiStepStage_last]

/-- For a single operator (`m = 1`), `multiStepProxStep` reduces to the one-step proximal-Mann
update `[J_{C, k_n}^f(x), (T 0)^{n+1}(J_{C, k_n}^f(x))](α_n)`. -/
theorem multiStepProxStep_fin_one {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    (C : Set X) (f : X → EReal) (T : Fin 1 → X → X) (α k : ℕ → ℝ) (n : ℕ) (x : X) :
    multiStepProxStep C f T α k n x =
      TauCeti.catZeroGeodesic (Metric.hadamardResolventOn C f (k n) x)
        ((T 0)^[n + 1] (Metric.hadamardResolventOn C f (k n) x)) (α n) := by
  rw [multiStepProxStep_def, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    multiStepStage_castSucc, show (0 : Fin 1).succ = Fin.last 1 from rfl, multiStepStage_last]

/-- The sequence `(x_n)_{n ≥ 0}` generated by the multi-step proximal-fixed-point algorithm `(3.1)`
starting from `x₁`. -/
noncomputable def multiStepProxSeq {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (x₁ : X) : ℕ → X
  | 0 => x₁
  | n + 1 => multiStepProxStep C f T α k n (multiStepProxSeq C f T α k x₁ n)

@[simp, grind =]
theorem multiStepProxSeq_zero {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (x₁ : X) :
    multiStepProxSeq C f T α k x₁ 0 = x₁ :=
  (rfl)

@[simp, grind =]
theorem multiStepProxSeq_succ {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
    (C : Set X) (f : X → EReal) (T : Fin m → X → X) (α k : ℕ → ℝ) (x₁ : X) (n : ℕ) :
    multiStepProxSeq C f T α k x₁ (n + 1) =
      multiStepProxStep C f T α k n (multiStepProxSeq C f T α k x₁ n) :=
  (rfl)

section Invariance

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X] {m : ℕ}
  {C : Set X} {f : X → EReal} {T : Fin m → X → X}

/-- On a Hadamard space, every stage `multiStepStage C f T α k n x j` lies in `C` whenever `k n > 0`
and `α n ∈ [0, 1]`. -/
theorem multiStepStage_mem (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf : TauCeti.IsProper f) (hdom : ∃ y ∈ C, f y ≠ ⊤)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    (hMaps : ∀ i, Set.MapsTo (T i) C C) {α k : ℕ → ℝ} {n : ℕ} (hα : α n ∈ Set.Icc 0 1)
    (hk : 0 < k n) (x : X) (j : Fin (m + 1)) :
    multiStepStage C f T α k n x j ∈ C :=
  multiStepChain_mem hCconv hMaps hα (n + 1)
    (Metric.hadamardResolventOn_mem hCcl hCconv hf hdom hconv hlsc hk x) j

/-- On a Hadamard space, `multiStepProxStep C f T α k n x` lies in `C` whenever `k n > 0` and
`α n ∈ [0, 1]`. -/
theorem multiStepProxStep_mem (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf : TauCeti.IsProper f) (hdom : ∃ y ∈ C, f y ≠ ⊤)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    (hMaps : ∀ i, Set.MapsTo (T i) C C) {α k : ℕ → ℝ} {n : ℕ} (hα : α n ∈ Set.Icc 0 1)
    (hk : 0 < k n) (x : X) :
    multiStepProxStep C f T α k n x ∈ C :=
  multiStepStage_mem hCcl hCconv hf hdom hconv hlsc hMaps hα hk x 0

/-- Every iterate of `multiStepProxSeq C f T α k x₁` belongs to `C` when `x₁ ∈ C`, `α n ∈ [0, 1]`,
and `k n > 0` for all `n`. -/
theorem multiStepProxSeq_mem (hCcl : IsClosed C) (hCconv : IsGeodesicallyConvex C)
    (hf : TauCeti.IsProper f) (hdom : ∃ y ∈ C, f y ≠ ⊤)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    (hMaps : ∀ i, Set.MapsTo (T i) C C) {α k : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc 0 1)
    (hk : ∀ n, 0 < k n) {x₁ : X} (hx₁ : x₁ ∈ C) (n : ℕ) :
    multiStepProxSeq C f T α k x₁ n ∈ C := by
  cases n with
  | zero => exact hx₁
  | succ n =>
    exact multiStepProxStep_mem hCcl hCconv hf hdom hconv hlsc hMaps (hα n) (hk n) _

end Invariance

end MultiStepIteration

end Papers.arxiv_1802_09717

end

end
