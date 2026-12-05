module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On a new
   generalization of metric spaces", arXiv:1803.00240v1, https://arxiv.org/abs/1803.00240. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.MetricSpace.FMetricSpace.Basic

import Mathlib.Tactic

/-!
# Characterization of $\mathcal{F}$-Metrics via $\mathcal{F}$-Metric Boundedness

This module formalizes Section 3 of Mohamed Jleli and Bessem Samet, *On a new
generalization of metric spaces* (`arXiv:1803.00240v1`), connecting the paper's characterization of
$\mathcal{F}$-metrics to the canonical predicates in `PaperLib.Topology.FMetricSpace.Basic` and
documenting the strict-monotonicity gap in the converse implication:

1. **$\mathcal{F}$-metric boundedness**: equivalence of `FMetric.IsFMetricBounded` with both
   `Metric.IsMetricType 1` (`isFMetricBounded_iff_metric_dist`) and the explicit standard metric
   axioms (`isFMetricBounded_iff_metric`).
2. **Chain-infimal metric construction**: identification of `QuasiUniformity.chainInfDist D` with
   the paper's infimum over finite polygonal chains (`chainInfDist_eq_sInf_polygonalChain`),
   explicit verification of all metric axioms (`chainInfDist_nonneg`, `chainInfDist_le`,
   `chainInfDist_self`, `chainInfDist_pos_of_pos`, `chainInfDist_eq_zero_iff`,
   `chainInfDist_symm`, `chainInfDist_triangle`), and the induced `Metric.IsMetricType 1` and
   `MetricSpace` structure `chainInfDistMetricSpace`.
3. **Characterization theorem and repaired converse**: the forward implication (`thm31_forward`)
   assuming right-continuity of $f$ on $(0, +\infty)$, the repaired converse
   (`remark31_converse_of_strictMonoOn`) assuming `StrictMonoOn f (Ioi 0)` without needing
   right-continuity, and the combined equivalence (`thm31_equiv_of_strictMonoOn`).
4. **Counterexample to the unamended converse**: an explicit `Fin 3` distance
   `thm31CounterDist`, a continuous control function `thm31CounterControl` with a flat plateau on
   $[1/2, 5/4]$, and an explicit metric `thm31CounterMetric` witnessing
   `erratum_thm31_counterexample` and `not_thm31_unamended` for $\alpha = 0$.

## Main declarations

- `Papers.arxiv_1803_00240.isFMetricBounded_iff_metric_dist`,
  `Papers.arxiv_1803_00240.isFMetricBounded_iff_metric`.
- `Papers.arxiv_1803_00240.chainInfDist_eq_sInf_polygonalChain`,
  `Papers.arxiv_1803_00240.chainInfDist_nonneg`,
  `Papers.arxiv_1803_00240.chainInfDist_le`,
  `Papers.arxiv_1803_00240.chainInfDist_self`,
  `Papers.arxiv_1803_00240.chainInfDist_pos_of_pos`,
  `Papers.arxiv_1803_00240.chainInfDist_eq_zero_iff`,
  `Papers.arxiv_1803_00240.chainInfDist_symm`,
  `Papers.arxiv_1803_00240.chainInfDist_triangle`,
  `Papers.arxiv_1803_00240.chainInfDist_isMetricType`,
  `Papers.arxiv_1803_00240.chainInfDistMetricSpace`,
  `Papers.arxiv_1803_00240.chainInfDistMetricSpace_dist`.
- `Papers.arxiv_1803_00240.chainInfDist_f_bounds_of_isFMetricWith`,
  `Papers.arxiv_1803_00240.thm31_forward`,
  `Papers.arxiv_1803_00240.remark31_converse_of_strictMonoOn`,
  `Papers.arxiv_1803_00240.thm31_equiv_of_strictMonoOn`.
- `Papers.arxiv_1803_00240.thm31CounterControl`,
  `Papers.arxiv_1803_00240.thm31CounterDist`,
  `Papers.arxiv_1803_00240.thm31CounterMetricDist`,
  `Papers.arxiv_1803_00240.thm31CounterMetric`,
  `Papers.arxiv_1803_00240.erratum_thm31_counterexample`,
  `Papers.arxiv_1803_00240.not_thm31_unamended`.

## Source correspondence

- `main.tex` (`arXiv:1803.00240v1`, Section 3, lines 313–456):
  - Definition 3.1 (Eq. (3.1), `main.tex:320-325`): `isFMetricBounded_iff_metric_dist`,
    `isFMetricBounded_iff_metric`.
  - Proof of Theorem 3.1, chain-infimum metric (`main.tex:348-392`):
    `chainInfDist_eq_sInf_polygonalChain`, `chainInfDist_nonneg`, `chainInfDist_le`,
    `chainInfDist_self`, `chainInfDist_pos_of_pos`, `chainInfDist_eq_zero_iff`,
    `chainInfDist_symm`, `chainInfDist_triangle`, `chainInfDist_isMetricType`,
    `chainInfDistMetricSpace`.
  - Theorem 3.1 (`main.tex:329-335`) forward implication (`main.tex:393-421`):
    `chainInfDist_f_bounds_of_isFMetricWith`, `thm31_forward`.
  - Theorem 3.1 `(ii) → (i)` (`main.tex:422-450`) and Remark 3.1 (`main.tex:453-455`) repaired
    under `StrictMonoOn f (Ioi 0)`: `remark31_converse_of_strictMonoOn`,
    `thm31_equiv_of_strictMonoOn`.

## Formalization notes

- In Theorem 3.1 `(ii) → (i)` (`main.tex:329-335`, proof `main.tex:426-433`) and Remark 3.1
  (`main.tex:453-455`), the deduction $f(d(u, v)) \le f(D(u, v)) \implies d(u, v) \le D(u, v)$
  fails when $f \in \mathcal{F}$ is merely nondecreasing (`MonotoneOn`), even when $f$ is
  continuous on $(0, +\infty)$ and $\alpha = 0$. Formalized by `erratum_thm31_counterexample` and
  `not_thm31_unamended` on `Fin 3`, and repaired under `StrictMonoOn f (Ioi 0)` in
  `remark31_converse_of_strictMonoOn` and `thm31_equiv_of_strictMonoOn`.
-/

public section

namespace Papers.arxiv_1803_00240

open Filter Set PaperLib
open scoped Topology

/-! ### $\mathcal{F}$-Metric Boundedness -/

section FMetricBounded

variable {X : Type*}

/-- Equivalence between `FMetric.IsFMetricBounded` and the existence of a `Metric.IsMetricType 1`
distance satisfying the two-sided $f$-comparison. -/
theorem isFMetricBounded_iff_metric_dist {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ} :
    FMetric.IsFMetricBounded f α D ↔
      ∃ d : X → X → ℝ, Metric.IsMetricType 1 d ∧
        ∀ x y, 0 < D x y → f (d x y) ≤ f (D x y) ∧ f (D x y) ≤ f (d x y) + α :=
  FMetric.isFMetricBounded_iff_exists_dist

/-- Equivalence between `FMetric.IsFMetricBounded` and the existence of a function
$d : X \times X \to [0, +\infty)$ satisfying the standard metric axioms (nonnegativity, point
separation, symmetry, and triangle inequality) together with the two-sided $f$-comparison
$f(d(x, y)) \le f(D(x, y)) \le f(d(x, y)) + \alpha$ whenever $D(x, y) > 0$. -/
theorem isFMetricBounded_iff_metric {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ} :
    FMetric.IsFMetricBounded f α D ↔
      ∃ d : X → X → ℝ,
        (∀ x y, 0 ≤ d x y) ∧
        (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        (∀ x y z, d x z ≤ d x y + d y z) ∧
        ∀ x y, 0 < D x y → f (d x y) ≤ f (D x y) ∧ f (D x y) ≤ f (d x y) + α := by
  rw [FMetric.isFMetricBounded_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨@dist X m.toPseudoMetricSpace.toDist,
    fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun _ _ ↦ dist_comm _ _,
    fun _ _ _ ↦ dist_triangle _ _ _, hm⟩,
    fun ⟨d, _, hzero, hsymm, htri, hm⟩ ↦ ?_⟩
  let m : MetricSpace X :=
    { dist := d
      dist_self := fun x ↦ (hzero x x).mpr rfl
      dist_comm := hsymm
      dist_triangle := htri
      eq_of_dist_eq_zero := fun {x y} h ↦ (hzero x y).mp h }
  exact ⟨m, hm⟩

end FMetricBounded

/-! ### Chain-Infimal Metric Construction -/

section ChainInfMetric

variable {X : Type*}

private lemma exists_fin_chain_of_list (D : X → X → ℝ) (y : X) :
    ∀ (zs : List X) (x : X),
      ∃ (N : ℕ) (_ : 2 ≤ N) (u : Fin N → X),
        u ⟨0, by omega⟩ = x ∧ u ⟨N - 1, by omega⟩ = y ∧
          (∑ i : Fin (N - 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) =
            QuasiUniformity.chainSum D x zs y
  | [], x => by
    refine ⟨2, le_rfl, fun i ↦ if i.1 = 0 then x else y, rfl, rfl, ?_⟩
    rw [Fin.sum_univ_one, QuasiUniformity.chainSum_nil]
    rfl
  | z :: zs, x => by
    obtain ⟨N', hN', u', hx', hy', hsum'⟩ := exists_fin_chain_of_list D y zs z
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN'
    let u : Fin (m + 3) → X := fun i ↦ if i.1 = 0 then x else u' ⟨i.1 - 1, by omega⟩
    refine ⟨m + 3, by omega, u, rfl, ?_, ?_⟩
    · change u' ⟨m + 1, by omega⟩ = y
      exact hy'
    · rw [QuasiUniformity.chainSum_cons, ← hsum']
      change (∑ i : Fin (m + 2), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) =
        D x z + ∑ i : Fin (m + 1), D (u' ⟨i.1, by omega⟩) (u' ⟨i.1 + 1, by omega⟩)
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_add]
      have h0 : u ⟨0, by omega⟩ = x := rfl
      have h1 : u ⟨1, by omega⟩ = z := hx'
      rw [h0, h1]
      congr 1

private lemma exists_list_chain_of_fin (D : X → X → ℝ) :
    ∀ (m : ℕ) (u : Fin (m + 2) → X),
      ∃ zs : List X,
        QuasiUniformity.chainSum D (u ⟨0, by omega⟩) zs (u ⟨m + 1, by omega⟩) =
          ∑ i : Fin (m + 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)
  | 0, u => by
    refine ⟨[], ?_⟩
    rw [QuasiUniformity.chainSum_nil, Fin.sum_univ_one]
    rfl
  | m + 1, u => by
    obtain ⟨zs, hzs⟩ := exists_list_chain_of_fin D m (fun j ↦ u ⟨j.1 + 1, by omega⟩)
    refine ⟨u ⟨1, by omega⟩ :: zs, ?_⟩
    rw [QuasiUniformity.chainSum_cons, hzs]
    symm
    rw [Fin.sum_univ_succ]
    rfl

/-- Identification of `QuasiUniformity.chainInfDist D x y` with the infimum of chain sums over
all finite sequences $(u_i)_{i=1}^N$ with $N \ge 2$ and $(u_1, u_N) = (x, y)$. -/
theorem chainInfDist_eq_sInf_polygonalChain (D : X → X → ℝ) (x y : X) :
    QuasiUniformity.chainInfDist D x y =
      sInf {r : ℝ | ∃ (N : ℕ) (_ : 2 ≤ N) (u : Fin N → X),
        u ⟨0, by omega⟩ = x ∧ u ⟨N - 1, by omega⟩ = y ∧
          r = ∑ i : Fin (N - 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)} := by
  rw [QuasiUniformity.chainInfDist_def]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨zs, rfl⟩
    obtain ⟨N, hN, u, hx, hy, hsum⟩ := exists_fin_chain_of_list D y zs x
    exact ⟨N, hN, u, hx, hy, hsum.symm⟩
  · rintro ⟨N, hN, u, hx, hy, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    obtain ⟨zs, hzs⟩ := exists_list_chain_of_fin D m u
    refine ⟨zs, ?_⟩
    have h0 : u ⟨0, by omega⟩ = x := hx
    have h1 : u ⟨m + 1, by omega⟩ = y := hy
    rw [← h0, ← h1, hzs]
    rfl

private lemma bddBelow_range_chainSum {D : X → X → ℝ} (hnonneg : ∀ a b, 0 ≤ D a b) (x y : X) :
    BddBelow (Set.range fun zs : List X ↦ QuasiUniformity.chainSum D x zs y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨zs, rfl⟩
  exact QuasiUniformity.chainSum_nonneg hnonneg x zs y

/-- Nonnegativity of the chain-infimum distance for any nonnegative binary function. -/
theorem chainInfDist_nonneg {D : X → X → ℝ} (hnonneg : ∀ a b, 0 ≤ D a b) (x y : X) :
    0 ≤ QuasiUniformity.chainInfDist D x y := by
  rw [QuasiUniformity.chainInfDist_def]
  exact le_csInf (Set.range_nonempty _) fun _ ⟨zs, hEq⟩ ↦
    hEq ▸ QuasiUniformity.chainSum_nonneg hnonneg x zs y

/-- Upper bound `QuasiUniformity.chainInfDist D x y ≤ D x y` via the trivial chain. -/
theorem chainInfDist_le {D : X → X → ℝ} (hnonneg : ∀ a b, 0 ≤ D a b) (x y : X) :
    QuasiUniformity.chainInfDist D x y ≤ D x y := by
  rw [QuasiUniformity.chainInfDist_def]
  exact csInf_le (bddBelow_range_chainSum hnonneg x y)
    ⟨[], QuasiUniformity.chainSum_nil D x y⟩

/-- Diagonal vanishing `QuasiUniformity.chainInfDist D x x = 0`. -/
theorem chainInfDist_self {D : X → X → ℝ} (hnonneg : ∀ a b, 0 ≤ D a b)
    (hself : ∀ a, D a a = 0) (x : X) :
    QuasiUniformity.chainInfDist D x x = 0 :=
  le_antisymm ((chainInfDist_le hnonneg x x).trans_eq (hself x))
    (chainInfDist_nonneg hnonneg x x)

/-- Positivity of `QuasiUniformity.chainInfDist D x y` when $D(x, y) > 0$ under an
$\mathcal{F}$-metric witness, proved by taking $\varepsilon \to 0^+$ along chain approximations.
-/
theorem chainInfDist_pos_of_pos {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : FMetric.IsFMetricWith f α D) {x y : X} (hxy : 0 < D x y) :
    0 < QuasiUniformity.chainInfDist D x y := by
  by_contra hle
  push Not at hle
  have hzero : QuasiUniformity.chainInfDist D x y = 0 :=
    le_antisymm hle (chainInfDist_nonneg hD.nonneg x y)
  have hbound : ∀ ε : ℝ, 0 < ε → f (D x y) - α ≤ f ε := by
    intro ε hε
    have hlt_inf : QuasiUniformity.chainInfDist D x y < ε := hzero.symm ▸ hε
    rw [QuasiUniformity.chainInfDist_def] at hlt_inf
    obtain ⟨_, ⟨zs, rfl⟩, hzs⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt_inf
    dsimp only at hzs
    have hpos : 0 < QuasiUniformity.chainSum D x zs y :=
      FMetric.chainSum_pos_of_pos hD.nonneg (fun _ _ ↦ hD.eq_zero_iff) zs hxy
    have hmono : f (QuasiUniformity.chainSum D x zs y) ≤ f ε :=
      hD.isControlFunction.le_of_le hpos hzs.le
    linarith [hD.chain_le x y zs hxy]
  have hbot : Tendsto f (nhdsWithin 0 (Ioi 0)) atBot :=
    hD.isControlFunction.tendsto_nhdsWithin_Ioi_atBot
  obtain ⟨ε, hε_lt, hε_pos⟩ :=
    ((hbot.eventually (eventually_lt_atBot (f (D x y) - α))).and self_mem_nhdsWithin).exists
  linarith [hbound ε hε_pos]

/-- Point separation `QuasiUniformity.chainInfDist D x y = 0 ↔ x = y` under an
$\mathcal{F}$-metric witness. -/
theorem chainInfDist_eq_zero_iff {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : FMetric.IsFMetricWith f α D) {x y : X} :
    QuasiUniformity.chainInfDist D x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    linarith [chainInfDist_pos_of_pos hD (hD.pos_of_ne hne)]
  · subst h
    exact chainInfDist_self hD.nonneg hD.self x

/-- Symmetry of `QuasiUniformity.chainInfDist D` when $D$ is symmetric. -/
theorem chainInfDist_symm {D : X → X → ℝ} (hsymm : ∀ a b, D a b = D b a) (x y : X) :
    QuasiUniformity.chainInfDist D x y = QuasiUniformity.chainInfDist D y x :=
  QuasiUniformity.chainInfDist_symm hsymm x y

/-- Triangle inequality for `QuasiUniformity.chainInfDist D`, proved via concatenation of
$\rho$-near-optimal chains and letting $\rho \to 0^+$. -/
theorem chainInfDist_triangle {D : X → X → ℝ} (hnonneg : ∀ a b, 0 ≤ D a b) (x y z : X) :
    QuasiUniformity.chainInfDist D x z ≤
      QuasiUniformity.chainInfDist D x y + QuasiUniformity.chainInfDist D y z := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set ρ : ℝ := δ / 3
  have hρ : 0 < ρ := by positivity
  have hlt1 : QuasiUniformity.chainInfDist D x y < QuasiUniformity.chainInfDist D x y + ρ := by
    linarith
  have hlt2 : QuasiUniformity.chainInfDist D y z < QuasiUniformity.chainInfDist D y z + ρ := by
    linarith
  rw [QuasiUniformity.chainInfDist_def] at hlt1 hlt2
  obtain ⟨_, ⟨zs₁, rfl⟩, hzs₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt1
  obtain ⟨_, ⟨zs₂, rfl⟩, hzs₂⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt2
  dsimp only at hzs₁ hzs₂
  rw [← QuasiUniformity.chainInfDist_def] at hzs₁ hzs₂
  have hconcat : QuasiUniformity.chainInfDist D x z ≤
      QuasiUniformity.chainSum D x zs₁ y + QuasiUniformity.chainSum D y zs₂ z := by
    rw [QuasiUniformity.chainInfDist_def, ← QuasiUniformity.chainSum_append]
    exact csInf_le (bddBelow_range_chainSum hnonneg x z) ⟨zs₁ ++ y :: zs₂, rfl⟩
  have h2ρ : ρ + ρ < δ := by
    change δ / 3 + δ / 3 < δ
    linarith
  linarith

/-- Under an $\mathcal{F}$-metric witness, `QuasiUniformity.chainInfDist D` is a
`Metric.IsMetricType 1` distance function. -/
theorem chainInfDist_isMetricType {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : FMetric.IsFMetricWith f α D) :
    Metric.IsMetricType 1 (QuasiUniformity.chainInfDist D) := by
  rw [Metric.isMetricType_iff_axioms]
  refine ⟨zero_lt_one, chainInfDist_nonneg hD.nonneg,
    fun _ _ ↦ chainInfDist_eq_zero_iff hD, chainInfDist_symm hD.symm, fun x y zs ↦ ?_⟩
  rw [one_mul]
  induction zs generalizing x with
  | nil => rw [QuasiUniformity.chainSum_nil]
  | cons z zs ih =>
    rw [QuasiUniformity.chainSum_cons]
    exact (chainInfDist_triangle hD.nonneg x z y).trans (add_le_add le_rfl (ih z))

/-- Canonical `MetricSpace X` induced by the chain-infimal metric `QuasiUniformity.chainInfDist D`
associated with an $\mathcal{F}$-metric witness. -/
@[expose, instance_reducible] noncomputable def chainInfDistMetricSpace {f : ℝ → ℝ}
    {α : ℝ} {D : X → X → ℝ} (hD : FMetric.IsFMetricWith f α D) : MetricSpace X where
  dist := QuasiUniformity.chainInfDist D
  dist_self := chainInfDist_self hD.nonneg hD.self
  dist_comm := chainInfDist_symm hD.symm
  dist_triangle x y z := chainInfDist_triangle hD.nonneg x y z
  eq_of_dist_eq_zero h := (chainInfDist_eq_zero_iff hD).mp h

/-- Distance function of `chainInfDistMetricSpace`. -/
@[simp]
lemma chainInfDistMetricSpace_dist {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : FMetric.IsFMetricWith f α D) (x y : X) :
    @dist X (chainInfDistMetricSpace hD).toDist x y = QuasiUniformity.chainInfDist D x y :=
  rfl

end ChainInfMetric

/-! ### Characterization Theorem and Repaired Equivalence -/

section CharacterizationTheorem

variable {X : Type*}

/-- Two-sided $f$-comparison for `QuasiUniformity.chainInfDist D` under right-continuity of $f$ on
$(0, +\infty)$, obtained by letting $\varepsilon \to 0^+$ along chains of sum
$< d(x, y) + \varepsilon$. -/
theorem chainInfDist_f_bounds_of_isFMetricWith {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : FMetric.IsFMetricWith f α D)
    (hf_rc : ∀ t > 0, ContinuousWithinAt f (Ici t) t)
    {x y : X} (hxy : 0 < D x y) :
    f (QuasiUniformity.chainInfDist D x y) ≤ f (D x y) ∧
      f (D x y) ≤ f (QuasiUniformity.chainInfDist D x y) + α := by
  set d := QuasiUniformity.chainInfDist D x y
  have hd_pos : 0 < d := chainInfDist_pos_of_pos hD hxy
  have hd_le : d ≤ D x y := chainInfDist_le hD.nonneg x y
  refine ⟨hD.isControlFunction.le_of_le hd_pos hd_le, ?_⟩
  have h_eps : ∀ ε : ℝ, 0 < ε → f (D x y) ≤ f (d + ε) + α := by
    intro ε hε
    have hlt_inf : QuasiUniformity.chainInfDist D x y < d + ε := by
      change d < d + ε
      linarith
    rw [QuasiUniformity.chainInfDist_def] at hlt_inf
    obtain ⟨_, ⟨zs, rfl⟩, hzs⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt_inf
    dsimp only at hzs
    have hsum_pos : 0 < QuasiUniformity.chainSum D x zs y :=
      FMetric.chainSum_pos_of_pos hD.nonneg (fun _ _ ↦ hD.eq_zero_iff) zs hxy
    have hmono : f (QuasiUniformity.chainSum D x zs y) ≤ f (d + ε) :=
      hD.isControlFunction.le_of_le hsum_pos hzs.le
    linarith [hD.chain_le x y zs hxy]
  have hadd : Tendsto (fun ε : ℝ ↦ d + ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin d (Ici d)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using tendsto_const_nhds.add hid
    · exact eventually_nhdsWithin_of_forall fun ε hε ↦ by
        change d ≤ d + ε
        linarith [Set.mem_Ioi.mp hε]
  have hlim : Tendsto (fun ε : ℝ ↦ f (d + ε) + α) (nhdsWithin 0 (Ioi 0)) (nhds (f d + α)) :=
    ((hf_rc d hd_pos).tendsto.comp hadd).add tendsto_const_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)

/-- Forward characterization implication: if $D$ is an $\mathcal{F}$-metric with witness
$(f, \alpha)$ and $f$ is right-continuous on $(0, +\infty)$, then $(X, D)$ is $\mathcal{F}$-metric
bounded with respect to $(f, \alpha)$, witnessed by `chainInfDistMetricSpace`. -/
theorem thm31_forward {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : FMetric.IsFMetricWith f α D)
    (hf_rc : ∀ t > 0, ContinuousWithinAt f (Ici t) t) :
    FMetric.IsFMetricBounded f α D :=
  ⟨chainInfDistMetricSpace hD, fun _ _ hxy ↦
    chainInfDist_f_bounds_of_isFMetricWith hD hf_rc hxy⟩

/-- Repaired converse implication: without requiring right-continuity of $f$, if $f$ is strictly
increasing on $(0, +\infty)$ and $(X, D)$ satisfies `(D1)`, `(D2)`, nonnegativity, and
$\mathcal{F}$-metric boundedness with respect to $(f, \alpha)$, then $D$ is an
$\mathcal{F}$-metric with witness $(f, \alpha)$. -/
theorem remark31_converse_of_strictMonoOn {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hf : FMetric.IsControlFunction f) (hf_strict : StrictMonoOn f (Ioi 0))
    (hα : 0 ≤ α) (hnonneg : ∀ x y, 0 ≤ D x y) (hzero : ∀ x y, D x y = 0 ↔ x = y)
    (hsymm : ∀ x y, D x y = D y x) (hbdd : FMetric.IsFMetricBounded f α D) :
    FMetric.IsFMetricWith f α D := by
  obtain ⟨m, hm⟩ := hbdd
  let d : X → X → ℝ := @dist X m.toPseudoMetricSpace.toDist
  have hd_le_D : ∀ u v : X, d u v ≤ D u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hdd : d u u = 0 := @dist_self X m.toPseudoMetricSpace u
      rw [hdd]
      exact hnonneg u u
    · have hd_pos : 0 < d u v := @dist_pos X m u v |>.mpr huv
      have hD_pos : 0 < D u v :=
        lt_of_le_of_ne (hnonneg u v) (Ne.symm (mt (hzero u v).mp huv))
      by_contra hlt
      push Not at hlt
      exact (hf_strict hD_pos hd_pos hlt).not_ge (hm u v hD_pos).1
  have hchain_d : ∀ (x y : X) (zs : List X),
      d x y ≤ QuasiUniformity.chainSum d x zs y := by
    intro x y zs
    induction zs generalizing x with
    | nil => rw [QuasiUniformity.chainSum_nil]
    | cons z zs ih =>
      rw [QuasiUniformity.chainSum_cons]
      exact (@dist_triangle X m.toPseudoMetricSpace x z y).trans
        (add_le_add le_rfl (ih z))
  refine ⟨hf, hα, hnonneg, hzero, hsymm, fun x y zs hxy ↦ ?_⟩
  have hne : x ≠ y := fun h ↦ by subst h; linarith [(hzero x x).mpr rfl]
  have hd_pos : 0 < d x y := @dist_pos X m x y |>.mpr hne
  have hchain_D : QuasiUniformity.chainSum d x zs y ≤ QuasiUniformity.chainSum D x zs y :=
    QuasiUniformity.chainSum_le_of_le hd_le_D x zs y
  have hf_le : f (d x y) ≤ f (QuasiUniformity.chainSum D x zs y) :=
    hf.le_of_le hd_pos ((hchain_d x y zs).trans hchain_D)
  linarith [(hm x y hxy).2]

/-- Repaired characterization equivalence: when $f \in \mathcal{F}$ is strictly increasing and
right-continuous on $(0, +\infty)$, a nonnegative symmetric function $D$ satisfying `(D1)` and
`(D2)` is an $\mathcal{F}$-metric with witness $(f, \alpha)$ if and only if $(X, D)$ is
$\mathcal{F}$-metric bounded with respect to $(f, \alpha)$. -/
theorem thm31_equiv_of_strictMonoOn {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hf : FMetric.IsControlFunction f) (hf_strict : StrictMonoOn f (Ioi 0))
    (hf_rc : ∀ t > 0, ContinuousWithinAt f (Ici t) t) (hα : 0 ≤ α)
    (hnonneg : ∀ x y, 0 ≤ D x y) (hzero : ∀ x y, D x y = 0 ↔ x = y)
    (hsymm : ∀ x y, D x y = D y x) :
    FMetric.IsFMetricWith f α D ↔ FMetric.IsFMetricBounded f α D :=
  ⟨fun hD ↦ thm31_forward hD hf_rc,
    remark31_converse_of_strictMonoOn hf hf_strict hα hnonneg hzero hsymm⟩

end CharacterizationTheorem

/-! ### Counterexample to the Unamended Converse -/

section Counterexample

/-- Continuous nondecreasing control function $f(t) = \min(1 - 1/(2t), 0) + \max(t - 5/4, 0)$,
vanishing identically on the plateau $[1/2, 5/4]$. -/
@[expose] noncomputable def thm31CounterControl (t : ℝ) : ℝ :=
  min (1 - 1 / (2 * t)) 0 + max (t - 5 / 4) 0

/-- Definitional unfolding of `thm31CounterControl`. -/
lemma thm31CounterControl_def (t : ℝ) :
    thm31CounterControl t = min (1 - 1 / (2 * t)) 0 + max (t - 5 / 4) 0 := rfl

/-- Pointwise evaluation of `thm31CounterControl`. -/
@[simp, grind =]
lemma thm31CounterControl_apply (t : ℝ) :
    thm31CounterControl t = min (1 - 1 / (2 * t)) 0 + max (t - 5 / 4) 0 := rfl

/-- Three-point premetric on `Fin 3` with $D(0, 1) = D(1, 2) = 1/2$ and $D(0, 2) = 3/2$. -/
@[expose] noncomputable def thm31CounterDist (x y : Fin 3) : ℝ :=
  match x.1, y.1 with
  | 0, 1 => 1 / 2
  | 1, 0 => 1 / 2
  | 1, 2 => 1 / 2
  | 2, 1 => 1 / 2
  | 0, 2 => 3 / 2
  | 2, 0 => 3 / 2
  | _, _ => 0

/-- Definitional unfolding of `thm31CounterDist`. -/
lemma thm31CounterDist_def (x y : Fin 3) :
    thm31CounterDist x y =
      match x.1, y.1 with
      | 0, 1 => 1 / 2
      | 1, 0 => 1 / 2
      | 1, 2 => 1 / 2
      | 2, 1 => 1 / 2
      | 0, 2 => 3 / 2
      | 2, 0 => 3 / 2
      | _, _ => 0 := rfl

/-- Pointwise evaluation of `thm31CounterDist`. -/
@[simp, grind =]
lemma thm31CounterDist_apply (x y : Fin 3) :
    thm31CounterDist x y =
      match x.1, y.1 with
      | 0, 1 => 1 / 2
      | 1, 0 => 1 / 2
      | 1, 2 => 1 / 2
      | 2, 1 => 1 / 2
      | 0, 2 => 3 / 2
      | 2, 0 => 3 / 2
      | _, _ => 0 := rfl

/-- Companion metric distance on `Fin 3` with $d(0, 1) = d(1, 2) = 3/4$ and $d(0, 2) = 3/2$. -/
@[expose] noncomputable def thm31CounterMetricDist (x y : Fin 3) : ℝ :=
  match x.1, y.1 with
  | 0, 1 => 3 / 4
  | 1, 0 => 3 / 4
  | 1, 2 => 3 / 4
  | 2, 1 => 3 / 4
  | 0, 2 => 3 / 2
  | 2, 0 => 3 / 2
  | _, _ => 0

/-- Definitional unfolding of `thm31CounterMetricDist`. -/
lemma thm31CounterMetricDist_def (x y : Fin 3) :
    thm31CounterMetricDist x y =
      match x.1, y.1 with
      | 0, 1 => 3 / 4
      | 1, 0 => 3 / 4
      | 1, 2 => 3 / 4
      | 2, 1 => 3 / 4
      | 0, 2 => 3 / 2
      | 2, 0 => 3 / 2
      | _, _ => 0 := rfl

/-- Pointwise evaluation of `thm31CounterMetricDist`. -/
@[simp, grind =]
lemma thm31CounterMetricDist_apply (x y : Fin 3) :
    thm31CounterMetricDist x y =
      match x.1, y.1 with
      | 0, 1 => 3 / 4
      | 1, 0 => 3 / 4
      | 1, 2 => 3 / 4
      | 2, 1 => 3 / 4
      | 0, 2 => 3 / 2
      | 2, 0 => 3 / 2
      | _, _ => 0 := rfl

/-- Triangle inequality for `thm31CounterMetricDist`. -/
lemma thm31CounterMetricDist_triangle (x y z : Fin 3) :
    thm31CounterMetricDist x z ≤
      thm31CounterMetricDist x y + thm31CounterMetricDist y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [thm31CounterMetricDist_apply] <;> norm_num

/-- Metric space on `Fin 3` induced by `thm31CounterMetricDist`. -/
@[expose, instance_reducible] noncomputable def thm31CounterMetric : MetricSpace (Fin 3) where
  dist := thm31CounterMetricDist
  dist_self x := by fin_cases x <;> simp [thm31CounterMetricDist_apply]
  dist_comm x y := by fin_cases x <;> fin_cases y <;> rfl
  dist_triangle := thm31CounterMetricDist_triangle
  eq_of_dist_eq_zero {x y} h := by
    fin_cases x <;> fin_cases y <;>
      simp only [thm31CounterMetricDist_apply] at h <;> norm_num at h <;> rfl

/-- Distance evaluation for `thm31CounterMetric`. -/
@[simp]
lemma thm31CounterMetric_dist (x y : Fin 3) :
    @dist (Fin 3) thm31CounterMetric.toDist x y = thm31CounterMetricDist x y := rfl

/-- `thm31CounterControl` satisfies the control function axioms. -/
theorem thm31CounterControl_isControlFunction :
    FMetric.IsControlFunction thm31CounterControl := by
  refine FMetric.isControlFunction_iff_tendsto_nhdsWithin.mpr ⟨?_, ?_⟩
  · intro a ha b _ hab
    have h1 : 1 - 1 / (2 * a) ≤ 1 - 1 / (2 * b) := by
      have hdiv : 1 / (2 * b) ≤ 1 / (2 * a) :=
        one_div_le_one_div_of_le (mul_pos two_pos ha) (by linarith)
      linarith
    simp only [thm31CounterControl_apply]
    exact add_le_add (min_le_min_right 0 h1) (max_le_max_right 0 (by linarith))
  · rw [tendsto_atBot]
    intro C
    have hCpos : (0 : ℝ) < |C| + 2 := add_pos_of_nonneg_of_pos (abs_nonneg C) (by norm_num)
    have h2C : (0 : ℝ) < 2 * (|C| + 2) := mul_pos (by norm_num) hCpos
    let δ : ℝ := min 1 (1 / (2 * (|C| + 2)))
    have hδ : 0 < δ := lt_min zero_lt_one (one_div_pos.mpr h2C)
    have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
      rw [← Ioi_inter_Iio]
      exact inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)
    refine Filter.mem_of_superset hmem fun t ⟨ht0, htδ⟩ ↦ ?_
    have ht1 : t < 1 := lt_of_lt_of_le htδ (min_le_left _ _)
    have ht2 : t < 1 / (2 * (|C| + 2)) := lt_of_lt_of_le htδ (min_le_right _ _)
    have hmax : max (t - 5 / 4) 0 = 0 := max_eq_right (by linarith)
    have hmul : 2 * t * (|C| + 2) < 1 := by
      have h := (lt_div_iff₀ h2C).mp ht2
      linarith
    have h2t : (0 : ℝ) < 2 * t := by positivity
    have hrecip : |C| + 2 < 1 / (2 * t) := (lt_div_iff₀ h2t).mpr (by linarith)
    have hC : -C ≤ |C| := neg_le_abs C
    have hmin : min (1 - 1 / (2 * t)) 0 ≤ 1 - 1 / (2 * t) := min_le_left _ _
    change thm31CounterControl t ≤ C
    rw [thm31CounterControl_apply]
    linarith

/-- `thm31CounterControl` is continuous on $(0, +\infty)$. -/
theorem thm31CounterControl_continuousOn :
    ContinuousOn thm31CounterControl (Ioi 0) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ 1 - 1 / (2 * t)) (Ioi 0) :=
    continuousOn_const.sub
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ mul_ne_zero two_ne_zero (ne_of_gt ht))
  have heq : thm31CounterControl =
      fun t : ℝ ↦ min (1 - 1 / (2 * t)) 0 + max (t - 5 / 4) 0 :=
    funext thm31CounterControl_apply
  rw [heq]
  exact (continuous_min.comp_continuousOn (h1.prodMk continuousOn_const)).add
    (continuous_max.comp_continuousOn
      ((continuousOn_id.sub continuousOn_const).prodMk continuousOn_const))

/-- `thm31CounterControl` is right-continuous at every $t > 0$. -/
theorem thm31CounterControl_rightContinuous :
    ∀ t > 0, ContinuousWithinAt thm31CounterControl (Ici t) t := fun t ht ↦
  ((thm31CounterControl_continuousOn t ht).continuousAt
    (isOpen_Ioi.mem_nhds ht)).continuousWithinAt

/-- Nonnegativity of `thm31CounterDist`. -/
lemma thm31CounterDist_nonneg (x y : Fin 3) : 0 ≤ thm31CounterDist x y := by
  fin_cases x <;> fin_cases y <;> simp only [thm31CounterDist_apply] <;> norm_num

/-- Point separation `(D1)` for `thm31CounterDist`. -/
lemma thm31CounterDist_eq_zero_iff (x y : Fin 3) : thm31CounterDist x y = 0 ↔ x = y := by
  fin_cases x <;> fin_cases y <;> simp only [thm31CounterDist_apply] <;> norm_num

/-- Symmetry `(D2)` for `thm31CounterDist`. -/
lemma thm31CounterDist_symm (x y : Fin 3) : thm31CounterDist x y = thm31CounterDist y x := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Explicit violation of $d(u, v) \le D(u, v)$ at $(0, 1)$ for `thm31CounterMetricDist` and
`thm31CounterDist`. -/
theorem thm31Counter_lt_dist :
    thm31CounterDist 0 1 < thm31CounterMetricDist 0 1 := by
  simp only [thm31CounterDist_apply, thm31CounterMetricDist_apply]
  norm_num

/-- `(Fin 3, thm31CounterDist)` is $\mathcal{F}$-metric bounded with respect to
`(thm31CounterControl, 0)`, witnessed by `thm31CounterMetric`. -/
theorem thm31CounterDist_isFMetricBounded :
    FMetric.IsFMetricBounded thm31CounterControl 0 thm31CounterDist := by
  refine ⟨thm31CounterMetric, fun x y hxy ↦ ?_⟩
  rw [thm31CounterMetric_dist]
  fin_cases x <;> fin_cases y <;>
    simp only [thm31CounterDist_apply, thm31CounterMetricDist_apply,
      thm31CounterControl_apply] at hxy ⊢
  · exact False.elim (lt_irrefl 0 hxy)
  · norm_num
  · norm_num
  · norm_num
  · exact False.elim (lt_irrefl 0 hxy)
  · norm_num
  · norm_num
  · norm_num
  · exact False.elim (lt_irrefl 0 hxy)

/-- `thm31CounterDist` fails `(D3)` for `(thm31CounterControl, 0)` along the chain `0 → 1 → 2`. -/
theorem thm31CounterDist_not_isFMetricWith :
    ¬ FMetric.IsFMetricWith thm31CounterControl 0 thm31CounterDist := by
  intro h
  have hchain := h.chain_le 0 2 [1] (by simp [thm31CounterDist_apply])
  rw [QuasiUniformity.chainSum_singleton] at hchain
  simp only [thm31CounterDist_apply, thm31CounterControl_apply] at hchain
  norm_num at hchain

/-- Counterexample on `Fin 3` showing that without strict monotonicity of $f$ on $(0, +\infty)$,
$\mathcal{F}$-metric boundedness with respect to a continuous control function $f$ and
$\alpha = 0$ does not imply `(D3)` with $(f, \alpha)$. -/
theorem erratum_thm31_counterexample :
    Nonempty (Fin 3) ∧
    ∃ (f : ℝ → ℝ) (α : ℝ) (D : Fin 3 → Fin 3 → ℝ),
      FMetric.IsControlFunction f ∧
      ContinuousOn f (Ioi 0) ∧
      (∀ t > 0, ContinuousWithinAt f (Ici t) t) ∧
      0 ≤ α ∧
      (∀ x y, 0 ≤ D x y) ∧
      (∀ x y, D x y = 0 ↔ x = y) ∧
      (∀ x y, D x y = D y x) ∧
      FMetric.IsFMetricBounded f α D ∧
      ¬ FMetric.IsFMetricWith f α D :=
  ⟨inferInstance, thm31CounterControl, 0, thm31CounterDist,
    thm31CounterControl_isControlFunction, thm31CounterControl_continuousOn,
    thm31CounterControl_rightContinuous, le_rfl, thm31CounterDist_nonneg,
    thm31CounterDist_eq_zero_iff, thm31CounterDist_symm,
    thm31CounterDist_isFMetricBounded, thm31CounterDist_not_isFMetricWith⟩

/-- Direct refutation of the unamended `(ii) → (i)` implication when $f$ is only assumed
nondecreasing and right-continuous on $(0, +\infty)$. -/
theorem not_thm31_unamended :
    ¬ (∀ (X : Type) [Nonempty X] (f : ℝ → ℝ) (α : ℝ) (D : X → X → ℝ),
      FMetric.IsControlFunction f →
      (∀ t > 0, ContinuousWithinAt f (Ici t) t) →
      0 ≤ α →
      (∀ x y, 0 ≤ D x y) →
      (∀ x y, D x y = 0 ↔ x = y) →
      (∀ x y, D x y = D y x) →
      FMetric.IsFMetricBounded f α D →
      FMetric.IsFMetricWith f α D) := by
  intro h
  obtain ⟨_, f, α, D, hf, _, hf_rc, hα, hnn, hzero, hsymm, hbdd, hnot⟩ :=
    erratum_thm31_counterexample
  exact hnot (h (Fin 3) f α D hf hf_rc hα hnn hzero hsymm hbdd)

end Counterexample

end Papers.arxiv_1803_00240
