module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golibjon Botirov, Benedikt Jahnel, "Phase
   transitions for a model with uncountable spin space on the Cayley tree: the general case",
   arXiv:1803.02867v1, https://arxiv.org/abs/1803.02867v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_02867.FixedPointClassification
public import Papers.arxiv_1803_02867.SplittingGibbsBijection

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Phase-Transition Theorem, Potential Bounds, Table 1 Refinements, and Non-Vacuity

Completion of Golibjon Botirov and Benedikt Jahnel, *Phase transitions for a model with uncountable
spin space on the Cayley tree: the general case* (`arXiv:1803.02867v1`), under standard Lean axioms:

- Symmetry, range $[\log(1-\theta), \log(1+\theta)]$, and all-0 / all-1 ground states of the
  interaction potential Eq. (1.1).
- Automatic strict positivity of nontrivial nonnegative Hammerstein fixed points in $C^+[0,1]$
  (Eq. (2.3)).
- Explicit Table 1 fixed-point reformulations (`proposition2_table1_even`,
  `proposition2_table1_odd`) with positivity/distinctness witnesses and the odd-$k$ $x = 0$
  discrepancy check (Proposition 3.3, Table 1).
- Main Theorem 3.1: uniqueness of translation-invariant splitting Gibbs measures for
  $0 \le \theta \le \theta_{\rm c}$ and exact phase transition with three translation-invariant
  splitting Gibbs measures for $\theta_{\rm c} < \theta < 1$.
- Concrete joint non-vacuity witnesses for uniqueness and phase-transition regimes across even $k$,
  odd $k$, and $k = 2$.

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `interactionPotential_symm`, `interactionPotential_mem_Icc`, `interactionPotential_ground_states`
- `isPositiveHammersteinFixedPoint_of_nonneg_ne_zero`
- `proposition2_table1_even`, `proposition2_table1_odd`,
  `erratum_table1_odd_literal_counterexample`, `erratum_odd_k_branch_not_in_table1`
- `theorem1_splittingGibbs_uniqueness`, `theorem1_splittingGibbs_phaseTransition`,
  `theorem1_splittingGibbs`
- `nonvacuity_uniqueness_regime`, `nonvacuity_phaseTransition_even`,
  `nonvacuity_phaseTransition_odd`, `nonvacuity_phaseTransition_binary`,
  `prior_literature_phaseTransition_nonempty`

## Source correspondence

In `main.tex` (`arXiv:1803.02867v1`):
- Eq. (1.1) (Section 1): `interactionPotential_symm`, `interactionPotential_mem_Icc`,
  `interactionPotential_ground_states`.
- Eq. (2.3) (Section 2.2): `isPositiveHammersteinFixedPoint_of_nonneg_ne_zero`.
- Proposition 3.3, Table 1: `proposition2_table1_even`,
  `proposition2_table1_odd`, `erratum_table1_odd_literal_counterexample`,
  `erratum_odd_k_branch_not_in_table1`.
- Theorem 3.1: `theorem1_splittingGibbs_uniqueness`,
  `theorem1_splittingGibbs_phaseTransition`, `theorem1_splittingGibbs`.
- See `README.md#formalization-notes` for the omitted $x = 0$ branch $(0, \pm y_*)$ in Table 1
  when $k \ge 3$ is odd and $0 < \theta < 1$.
-/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1803_02867

/-! ### 1. Potential Range, Ground States, and Cone Positivity -/

section PotentialAndCone

/-- Symmetry of the nearest-neighbor interaction potential: $\xi_{u,v} = \xi_{v,u}$. -/
theorem interactionPotential_symm (n : ℕ) (θ : ℝ) (u v : Spin) :
    interactionPotential n θ u v = interactionPotential n θ v u := by
  rw [interactionPotential_def, interactionPotential_def]
  ring_nf

/-- For $0 \le \theta < 1$ and $u, v \in [0, 1]$,
$\xi_{u,v} \in [\log(1 - \theta), \log(1 + \theta)]$. -/
theorem interactionPotential_mem_Icc (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (u v : Spin) :
    interactionPotential n θ u v ∈ Set.Icc (Real.log (1 - θ)) (Real.log (1 + θ)) := by
  have hb := hammersteinKernel_bounds n hθ0 u.2 v.2
  have hpos := hammersteinKernel_pos n hθ0 hθ1 u.2 v.2
  have hlo : 0 < 1 - θ := by linarith
  have h_eq : interactionPotential n θ u v = Real.log (hammersteinKernel n θ u.1 v.1) := by
    rw [interactionPotential_def, ← hammersteinKernel_def]
  rw [h_eq]
  exact ⟨Real.log_le_log hlo hb.1, Real.log_le_log hpos hb.2⟩

private lemma prod_centered_eq_quarter_iff {u v : Spin} :
    ((u : ℝ) - 1 / 2) * ((v : ℝ) - 1 / 2) = 1 / 4 ↔
      (u = ⟨0, by norm_num⟩ ∧ v = ⟨0, by norm_num⟩) ∨
      (u = ⟨1, by norm_num⟩ ∧ v = ⟨1, by norm_num⟩) := by
  constructor
  · intro huv
    have hu : |(u : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    have hv : |(v : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
    have habs : |(u : ℝ) - 1 / 2| * |(v : ℝ) - 1 / 2| = 1 / 4 := by
      rw [← abs_mul, huv, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hu_eq : |(u : ℝ) - 1 / 2| = 1 / 2 := by
      by_contra hne
      have hlt : |(u : ℝ) - 1 / 2| < 1 / 2 := lt_of_le_of_ne hu hne
      have hprod : |(u : ℝ) - 1 / 2| * |(v : ℝ) - 1 / 2| < 1 / 4 := by
        calc |(u : ℝ) - 1 / 2| * |(v : ℝ) - 1 / 2|
          _ ≤ |(u : ℝ) - 1 / 2| * (1 / 2) := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
          _ < (1 / 2) * (1 / 2) := mul_lt_mul_of_pos_right hlt (by norm_num)
          _ = 1 / 4 := by norm_num
      linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hu_eq with hu1 | hu0
    · right
      have hu_val : (u : ℝ) = 1 := by linarith
      have hv_val : (v : ℝ) = 1 := by nlinarith
      exact ⟨Subtype.ext hu_val, Subtype.ext hv_val⟩
    · left
      have hu_val : (u : ℝ) = 0 := by linarith
      have hv_val : (v : ℝ) = 0 := by nlinarith
      exact ⟨Subtype.ext hu_val, Subtype.ext hv_val⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Pair-interaction maximum characterization: for $0 < \theta < 1$, $\xi_{u,v} = \log(1 + \theta)$
if and only if $(u, v) = (0, 0)$ or $(u, v) = (1, 1)$. -/
theorem interactionPotential_eq_log_one_add_iff (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (u v : Spin) :
    interactionPotential n θ u v = Real.log (1 + θ) ↔
      (u = ⟨0, by norm_num⟩ ∧ v = ⟨0, by norm_num⟩) ∨
      (u = ⟨1, by norm_num⟩ ∧ v = ⟨1, by norm_num⟩) := by
  have hposK : 0 < hammersteinKernel n θ u.1 v.1 :=
    hammersteinKernel_pos n hθ0.le hθ1 u.2 v.2
  have hpos1 : 0 < 1 + θ := by linarith
  have h_eq : interactionPotential n θ u v = Real.log (hammersteinKernel n θ u.1 v.1) := by
    rw [interactionPotential_def, ← hammersteinKernel_def]
  rw [h_eq, Real.log_injOn_pos.eq_iff hposK hpos1, hammersteinKernel_def]
  constructor
  · intro h
    have hmul : θ * oddRoot n (4 * ((u : ℝ) - 1 / 2) * ((v : ℝ) - 1 / 2)) = θ * 1 := by linarith
    have hroot : oddRoot n (4 * ((u : ℝ) - 1 / 2) * ((v : ℝ) - 1 / 2)) = 1 :=
      mul_left_cancel₀ hθ0.ne' hmul
    have harg : 4 * ((u : ℝ) - 1 / 2) * ((v : ℝ) - 1 / 2) = 1 := by
      have hp := congrArg (fun r : ℝ ↦ r ^ (2 * n + 1)) hroot
      simpa [oddRoot_pow] using hp
    exact prod_centered_eq_quarter_iff.mp (by linarith)
  · intro h
    have h4 : 4 * ((u : ℝ) - 1 / 2) * ((v : ℝ) - 1 / 2) = 1 := by
      have := prod_centered_eq_quarter_iff.mpr h
      linarith
    rw [h4, oddRoot_one, mul_one]

/-- Ground states of the pair potential on $\Gamma^k$: for $0 < \theta < 1$,
a configuration $\sigma \in [0,1]^V$ achieves the maximum pair interaction $\log(1 + \theta)$
(equivalently, minimizes the pair energy $-\xi_{\sigma(x),\sigma(y)}$) on every edge $x \sim y$ of
$\Gamma^k$ if and only if $\sigma$ is the all-$0$ or all-$1$ configuration. -/
theorem interactionPotential_ground_states (k n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (σ : Config k) :
    (∀ x y : CayleyVertex k, (cayleyTree k).Adj x y →
      interactionPotential n θ (σ x) (σ y) = Real.log (1 + θ)) ↔
      (∀ x : CayleyVertex k, σ x = ⟨0, by norm_num⟩) ∨
      (∀ x : CayleyVertex k, σ x = ⟨1, by norm_num⟩) := by
  constructor
  · intro hedge
    have hstep : ∀ {a b : CayleyVertex k}, (cayleyTree k).Adj a b →
        ((σ a = ⟨0, by norm_num⟩ → σ b = ⟨0, by norm_num⟩) ∧
         (σ a = ⟨1, by norm_num⟩ → σ b = ⟨1, by norm_num⟩)) := by
      intro a b hab
      have heq := (interactionPotential_eq_log_one_add_iff n hθ0 hθ1 (σ a) (σ b)).mp
        (hedge a b hab)
      refine ⟨fun ha0 ↦ ?_, fun ha1 ↦ ?_⟩
      · rcases heq with ⟨_, hb0⟩ | ⟨ha1, _⟩
        · exact hb0
        · rw [ha0] at ha1
          norm_num [Subtype.ext_iff] at ha1
      · rcases heq with ⟨ha0, _⟩ | ⟨_, hb1⟩
        · rw [ha1] at ha0
          norm_num [Subtype.ext_iff] at ha0
        · exact hb1
    have hwalk : ∀ {a b : CayleyVertex k} (w : (cayleyTree k).Walk a b),
        (σ a = ⟨0, by norm_num⟩ → σ b = ⟨0, by norm_num⟩) ∧
        (σ a = ⟨1, by norm_num⟩ → σ b = ⟨1, by norm_num⟩) := by
      intro a b w
      induction w with
      | nil => exact ⟨id, id⟩
      | @cons a c b hadj rest ih =>
        have hs := hstep hadj
        exact ⟨fun ha0 ↦ ih.1 (hs.1 ha0), fun ha1 ↦ ih.2 (hs.2 ha1)⟩
    have hdeg_pos : 0 < (cayleyTree k).degree (rootVertex k) := by
      rw [degree_cayleyTree]
      omega
    have hcard : 0 < ((cayleyTree k).neighborFinset (rootVertex k)).card := by
      rw [card_neighborFinset_eq_degree]
      exact hdeg_pos
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hcard
    have hadj₀ : (cayleyTree k).Adj (rootVertex k) y₀ := (mem_neighborFinset _ _ _).mp hy₀
    rcases (interactionPotential_eq_log_one_add_iff n hθ0 hθ1 (σ (rootVertex k)) (σ y₀)).mp
        (hedge _ _ hadj₀) with ⟨hr0, _⟩ | ⟨hr1, _⟩
    · left
      intro x
      obtain ⟨w⟩ := (isTree_cayleyTree k).connected (rootVertex k) x
      exact (hwalk w).1 hr0
    · right
      intro x
      obtain ⟨w⟩ := (isTree_cayleyTree k).connected (rootVertex k) x
      exact (hwalk w).2 hr1
  · rintro (h0 | h1) x y _
    · rw [h0 x, h0 y]
      exact (interactionPotential_eq_log_one_add_iff n hθ0 hθ1 _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · rw [h1 x, h1 y]
      exact (interactionPotential_eq_log_one_add_iff n hθ0 hθ1 _ _).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Every nonzero nonnegative fixed point $\varphi \in C^+[0,1] \setminus \{0\}$ of $H_k$
is automatically strictly positive everywhere on $[0, 1]$ whenever $0 \le \theta < 1$. -/
theorem isPositiveHammersteinFixedPoint_of_nonneg_ne_zero {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ_nonneg : ∀ t : Spin, 0 ≤ φ t) (hφ_ne : φ ≠ 0)
    (hφ_fix : hammersteinOp k n θ φ = φ) :
    IsPositiveHammersteinFixedPoint k n θ φ := by
  rw [isPositiveHammersteinFixedPoint_iff]
  refine ⟨fun t ↦ ?_, hφ_fix⟩
  have hex : ∃ u₀ : Spin, 0 < φ u₀ := by
    by_contra hle
    push Not at hle
    apply hφ_ne
    ext u
    exact le_antisymm (hle u) (hφ_nonneg u)
  obtain ⟨u₀, hu₀⟩ := hex
  let g : ℝ → ℝ := fun u ↦
    hammersteinKernel n θ t.1 u * (φ (Set.projIcc (0 : ℝ) 1 zero_le_one u)) ^ k
  have h_eq : hammersteinOp k n θ φ t = ∫ u in (0 : ℝ)..1, g u := by
    rw [hammersteinOp_apply, ← integral_spinPrior_eq_intervalIntegral g]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [g]
    rw [Set.projIcc_of_mem zero_le_one u.2]
  have hg_cont : Continuous g := by
    have h1 : Continuous fun u : ℝ ↦ (4 : ℝ) * ((t : ℝ) - 1 / 2) * (u - 1 / 2) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have hk_cont : Continuous fun u : ℝ ↦ hammersteinKernel n θ t.1 u :=
      continuous_const.add (continuous_const.mul ((continuous_oddRoot n).comp h1))
    exact hk_cont.mul ((φ.continuous.comp continuous_projIcc).pow k)
  have hg_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u := by
    intro u hu
    exact mul_nonneg (hammersteinKernel_pos n hθ0 hθ1 t.2 ⟨hu.1.le, hu.2⟩).le
      (pow_nonneg (hφ_nonneg _) k)
  have hg_pos : 0 < g u₀.1 := by
    dsimp only [g]
    rw [Set.projIcc_of_mem zero_le_one u₀.2]
    exact mul_pos (hammersteinKernel_pos n hθ0 hθ1 t.2 u₀.2) (pow_pos hu₀ k)
  have hpos : 0 < hammersteinOp k n θ φ t := by
    rw [h_eq]
    exact intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn hg_nonneg
      ⟨u₀.1, u₀.2, hg_pos⟩
  rwa [hφ_fix] at hpos

end PotentialAndCone

/-! ### 2. Table 1 Refinements and Odd-$k$ Discrepancy Verification (Proposition 3.3) -/

section Table1Refinements

/-- **Coordinate fixed-point form (even $k$)**: Explicit coordinate representation of all fixed
points of $V_{k,n}$ on $\mathbb{R}^2$ for even $k \ge 2$ and $0 \le \theta < 1$, exposing
$x_0, y_0 \in (0, \infty)$ together with pairwise distinctness. -/
theorem proposition2_table1_even {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (θ ≤ criticalTheta k n →
      (0, 0) ≠ ((1, 0) : ℝ × ℝ) ∧
      ∀ p : ℝ × ℝ, reducedOp k n θ p = p ↔ p = (0, 0) ∨ p = (1, 0)) ∧
    (criticalTheta k n < θ →
      ∃ x₀ y₀ : ℝ, 0 < x₀ ∧ 0 < y₀ ∧
        ({(0, 0), (1, 0), (x₀, y₀), (x₀, -y₀)} : Finset (ℝ × ℝ)).card = 4 ∧
        ∀ p : ℝ × ℝ, reducedOp k n θ p = p ↔
          p = (0, 0) ∨ p = (1, 0) ∨ p = (x₀, y₀) ∨ p = (x₀, -y₀)) := by
  have hcls := proposition2_fixedPoints_even hk hk_even n hθ0 hθ1
  refine ⟨fun hθc ↦ ⟨by intro h; norm_num [Prod.ext_iff] at h, hcls.1 hθc⟩, fun hθc ↦ ?_⟩
  obtain ⟨z₀, hz₀_pos, hz₀_eval, hfp⟩ := hcls.2 hθc
  have hθ_pos : 0 < θ := lt_trans (criticalTheta_pos (by omega) n) hθc
  have hx0_pos : 0 < branchX0 k n z₀ := branchX0_pos k n z₀
  have hy0_pos : 0 < branchY0 k n z₀ := branchY0_pos k n hθ_pos hz₀_pos hz₀_eval
  refine ⟨branchX0 k n z₀, branchY0 k n z₀, hx0_pos, hy0_pos, ?_, hfp⟩
  classical
  have hne01 : ((0, 0) : ℝ × ℝ) ≠ (1, 0) := by intro h; norm_num [Prod.ext_iff] at h
  have hne0p : ((0, 0) : ℝ × ℝ) ≠ (branchX0 k n z₀, branchY0 k n z₀) := by
    intro h; linarith [congrArg Prod.fst h]
  have hne0m : ((0, 0) : ℝ × ℝ) ≠ (branchX0 k n z₀, -branchY0 k n z₀) := by
    intro h; linarith [congrArg Prod.fst h]
  have hne1p : ((1, 0) : ℝ × ℝ) ≠ (branchX0 k n z₀, branchY0 k n z₀) := by
    intro h; linarith [congrArg Prod.snd h]
  have hne1m : ((1, 0) : ℝ × ℝ) ≠ (branchX0 k n z₀, -branchY0 k n z₀) := by
    intro h; linarith [congrArg Prod.snd h]
  have hnepm : (branchX0 k n z₀, branchY0 k n z₀) ≠ (branchX0 k n z₀, -branchY0 k n z₀) := by
    intro h; linarith [congrArg Prod.snd h]
  rw [Finset.card_insert_of_notMem (by simp [hne01, hne0p, hne0m]),
    Finset.card_insert_of_notMem (by simp [hne1p, hne1m]),
    Finset.card_insert_of_notMem (by simp [hnepm]), Finset.card_singleton]

/-- **Coordinate fixed-point form (odd $k$, with $x = 0$ axis branch)**: Explicit coordinate
representation of all fixed points of $V_{k,n}$ on $\mathbb{R}^2$ for odd $k \ge 3$ and
$0 \le \theta < 1$, exposing the positive $x = 0$ axis ordinate $y_* > 0$ and pairwise
distinctness of all $3$, $5$, or $9$ fixed points. -/
theorem proposition2_table1_odd {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k)
    (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (θ = 0 →
      ({(0, 0), (1, 0), (-1, 0)} : Finset (ℝ × ℝ)).card = 3 ∧
      ∀ p : ℝ × ℝ, reducedOp k n 0 p = p ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (-1, 0)) ∧
    (0 < θ → θ ≤ criticalTheta k n →
      ∃ y_star : ℝ, 0 < y_star ∧
        ({(0, 0), (1, 0), (-1, 0), (0, y_star), (0, -y_star)} : Finset (ℝ × ℝ)).card = 5 ∧
        ∀ p : ℝ × ℝ, reducedOp k n θ p = p ↔
          p = (0, 0) ∨ p = (1, 0) ∨ p = (-1, 0) ∨ p = (0, y_star) ∨ p = (0, -y_star)) ∧
    (criticalTheta k n < θ →
      ∃ x₀ y₀ y_star : ℝ, 0 < x₀ ∧ 0 < y₀ ∧ 0 < y_star ∧
        ({(0, 0), (1, 0), (-1, 0), (0, y_star), (0, -y_star),
          (x₀, y₀), (-x₀, -y₀), (x₀, -y₀), (-x₀, y₀)} : Finset (ℝ × ℝ)).card = 9 ∧
        ∀ p : ℝ × ℝ, reducedOp k n θ p = p ↔
          p = (0, 0) ∨ p = (1, 0) ∨ p = (-1, 0) ∨
          p = (0, y_star) ∨ p = (0, -y_star) ∨
          p = (x₀, y₀) ∨ p = (-x₀, -y₀) ∨ p = (x₀, -y₀) ∨ p = (-x₀, y₀)) := by
  have hcls := proposition2_fixedPoints_odd hk hk_odd n hθ0 hθ1
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    subst h0
    refine ⟨?_, hcls.1 rfl⟩
    classical
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.ext_iff]; rintro ⟨h, _⟩; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
  · intro hθ_pos hθc
    have hy_pos : 0 < oddAxisY k n θ := oddAxisY_pos k n hθ_pos
    refine ⟨oddAxisY k n θ, hy_pos, ?_, hcls.2.1 hθ_pos hθc⟩
    classical
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.ext_iff]; rintro ⟨_, h⟩; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> linarith
  · intro hθc
    obtain ⟨z₀, hz₀_pos, hz₀_eval, hfp⟩ := hcls.2.2 hθc
    have hθ_pos : 0 < θ := lt_trans (criticalTheta_pos (by omega) n) hθc
    have hx0_pos : 0 < branchX0 k n z₀ := branchX0_pos k n z₀
    have hy0_pos : 0 < branchY0 k n z₀ := branchY0_pos k n hθ_pos hz₀_pos hz₀_eval
    have hys_pos : 0 < oddAxisY k n θ := oddAxisY_pos k n hθ_pos
    refine ⟨branchX0 k n z₀, branchY0 k n z₀, oddAxisY k n θ, hx0_pos, hy0_pos, hys_pos, ?_, hfp⟩
    classical
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.ext_iff]; rintro ⟨h, _⟩; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
        linarith

/-- Concrete counterexample to the 3-point fixed-point list for odd $k$ in
$0 \le \theta \le \theta_{\rm c}$: at $(k, n, \theta) = (3, 0, \tfrac{1}{2})$, $k = 3$ is odd,
$0 < \theta \le \theta_{\rm c}(3, 0) = 1$, and $(0, \sqrt{10})$ is a fixed point of $V_{3,0}$ not
in $\{(0,0), (1,0), (-1,0)\}$, though it does not generate a positive Hammerstein solution. -/
theorem erratum_table1_odd_literal_counterexample :
    Odd 3 ∧ (2 ≤ 3) ∧ (0 ≤ (1 / 2 : ℝ)) ∧ ((1 / 2 : ℝ) ≤ criticalTheta 3 0) ∧
      reducedOp 3 0 (1 / 2) (0, Real.sqrt 10) = (0, Real.sqrt 10) ∧
      ((0, Real.sqrt 10) : ℝ × ℝ) ∉ ({(0, 0), (1, 0), (-1, 0)} : Set (ℝ × ℝ)) ∧
      ¬ IsPositiveHammersteinFixedPoint 3 0 (1 / 2) (ansatzFun 0 (1 / 2) 0 (Real.sqrt 10)) := by
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hcrit : criticalTheta 3 0 = 1 := by
    rw [criticalTheta_def]
    norm_num
  have hce := erratum_odd_k_zero_x_counterexample
  refine ⟨hodd3, by omega, by norm_num, by linarith, hce.1, ?_, hce.2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  have hsq : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact hsq h
  · norm_num at h
  · norm_num at h

/-- General odd-$k$ $x = 0$ branch verification: for every odd $k \ge 3$, $n \in \mathbb{N}$, and
$\theta > 0$, $(0, \pm y_*)$ are fixed points of $V_{k,n}$ outside the 7-point nonzero-$x$ set
$\{(0,0), (\pm 1, 0), (\pm x_0, \pm y_0)\}$ for any $x_0, y_0 > 0$, yet $\varphi_{0, \pm y_*}$
vanishes at $t = \tfrac{1}{2}$ so is not a positive Hammerstein fixed point. -/
theorem erratum_odd_k_branch_not_in_table1 {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k) (n : ℕ)
    {θ : ℝ} (hθ0 : 0 < θ) :
    reducedOp k n θ (0, oddAxisY k n θ) = (0, oddAxisY k n θ) ∧
      reducedOp k n θ (0, -oddAxisY k n θ) = (0, -oddAxisY k n θ) ∧
      (∀ x₀ y₀ : ℝ, 0 < x₀ → 0 < y₀ →
        ((0, oddAxisY k n θ) : ℝ × ℝ) ∉
          ({(0, 0), (1, 0), (-1, 0), (x₀, y₀), (-x₀, -y₀), (x₀, -y₀), (-x₀, y₀)} :
            Set (ℝ × ℝ))) ∧
      ¬ IsPositiveHammersteinFixedPoint k n θ (ansatzFun n θ 0 (oddAxisY k n θ)) ∧
      ¬ IsPositiveHammersteinFixedPoint k n θ (ansatzFun n θ 0 (-oddAxisY k n θ)) := by
  have hy_pos : 0 < oddAxisY k n θ := oddAxisY_pos k n hθ0
  have hfix_pos := (reducedOp_zero_fst_iff_of_odd_pos hk hk_odd n hθ0 (oddAxisY k n θ)).mpr
    (Or.inr (Or.inl rfl))
  have hfix_neg := (reducedOp_zero_fst_iff_of_odd_pos hk hk_odd n hθ0 (-oddAxisY k n θ)).mpr
    (Or.inr (Or.inr rfl))
  refine ⟨hfix_pos, hfix_neg, ?_, ?_, ?_⟩
  · intro x₀ y₀ hx₀ _ hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy_pos.ne' h
    · norm_num at h
    · norm_num at h
    · exact hx₀.ne h
    · exact (neg_lt_zero.mpr hx₀).ne' h
    · exact hx₀.ne h
    · exact (neg_lt_zero.mpr hx₀).ne' h
  · intro hpos
    have hhalf := (isPositiveHammersteinFixedPoint_iff k n θ _).mp hpos |>.1 ⟨1 / 2, by norm_num⟩
    simp only [ansatzFun_apply] at hhalf
    norm_num at hhalf
  · intro hpos
    have hhalf := (isPositiveHammersteinFixedPoint_iff k n θ _).mp hpos |>.1 ⟨1 / 2, by norm_num⟩
    simp only [ansatzFun_apply] at hhalf
    norm_num at hhalf

end Table1Refinements

/-! ### 3. Main Theorem 3.1: Uniqueness and Exact Three-Measure Phase Transition -/

section MainTheorem

/-- **Uniqueness regime**: For all $k \ge 2$, $n \in \mathbb{N}$, and
$0 \le \theta \le \theta_{\rm c} = \frac{2n+3}{k(2n+1)}$ with $\theta < 1$, the nearest-neighbor
model has a unique translation-invariant splitting Gibbs measure on $\Gamma^k$. -/
theorem theorem1_splittingGibbs_uniqueness {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hθc : θ ≤ criticalTheta k n) :
    ∃! μ : Measure (Config k), IsTranslationInvariantSplittingGibbsMeasure k n θ μ := by
  obtain ⟨⟨φ₀, hφ₀, hφ₀_uniq⟩, _⟩ :=
    (proposition2_positive_fixedPoints hk n hθ0 hθ1).1 hθc
  refine ⟨splittingGibbsMeasureOfBoundaryLaw k n θ φ₀,
    isTranslationInvariantSplittingGibbsMeasure_of_positiveFixedPoint hθ0 hθ1 hφ₀, ?_⟩
  intro μ hμ
  obtain ⟨φ, hφ, rfl⟩ :=
    exists_positiveFixedPoint_of_isTranslationInvariantSplittingGibbsMeasure hk hθ0 hθ1 hμ
  rw [hφ₀_uniq φ hφ]

/-- **Phase-transition regime**: For all $k \ge 2$, $n \in \mathbb{N}$, and
$\theta_{\rm c} < \theta < 1$, the nearest-neighbor model exhibits a phase transition with exactly
three distinct translation-invariant splitting Gibbs measures on $\Gamma^k$. -/
theorem theorem1_splittingGibbs_phaseTransition {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : criticalTheta k n < θ) (hθ1 : θ < 1) :
    ∃ μ₁ μ₂ μ₃ : Measure (Config k),
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
      ∀ μ : Measure (Config k),
        IsTranslationInvariantSplittingGibbsMeasure k n θ μ ↔
          μ = μ₁ ∨ μ = μ₂ ∨ μ = μ₃ := by
  have hθ0 : 0 ≤ θ := (lt_trans (criticalTheta_pos (by omega : 1 ≤ k) n) hθc).le
  obtain ⟨φ₁, φ₂, φ₃, h12, h13, h23, _, hφ_iff⟩ :=
    (proposition2_positive_fixedPoints hk n hθ0 hθ1).2 hθc
  have hφ₁ : IsPositiveHammersteinFixedPoint k n θ φ₁ := (hφ_iff φ₁).mpr (Or.inl rfl)
  have hφ₂ : IsPositiveHammersteinFixedPoint k n θ φ₂ :=
    (hφ_iff φ₂).mpr (Or.inr (Or.inl rfl))
  have hφ₃ : IsPositiveHammersteinFixedPoint k n θ φ₃ :=
    (hφ_iff φ₃).mpr (Or.inr (Or.inr rfl))
  refine ⟨splittingGibbsMeasureOfBoundaryLaw k n θ φ₁,
    splittingGibbsMeasureOfBoundaryLaw k n θ φ₂,
    splittingGibbsMeasureOfBoundaryLaw k n θ φ₃,
    ?_, ?_, ?_, ?_⟩
  · intro heq
    exact h12 (splittingGibbsMeasureOfBoundaryLaw_injective hk hθ0 hθ1 hφ₁ hφ₂ heq)
  · intro heq
    exact h13 (splittingGibbsMeasureOfBoundaryLaw_injective hk hθ0 hθ1 hφ₁ hφ₃ heq)
  · intro heq
    exact h23 (splittingGibbsMeasureOfBoundaryLaw_injective hk hθ0 hθ1 hφ₂ hφ₃ heq)
  · intro μ
    constructor
    · intro hμ
      obtain ⟨φ, hφ, rfl⟩ :=
        exists_positiveFixedPoint_of_isTranslationInvariantSplittingGibbsMeasure hk hθ0 hθ1 hμ
      rcases (hφ_iff φ).mp hφ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact isTranslationInvariantSplittingGibbsMeasure_of_positiveFixedPoint hθ0 hθ1 hφ₁
      · exact isTranslationInvariantSplittingGibbsMeasure_of_positiveFixedPoint hθ0 hθ1 hφ₂
      · exact isTranslationInvariantSplittingGibbsMeasure_of_positiveFixedPoint hθ0 hθ1 hφ₃

/-- **Splitting Gibbs phase transition**: Complete characterization of translation-invariant
splitting Gibbs measures for the nearest-neighbor model on the Cayley tree $\Gamma^k$
($k \ge 2$, $n \in \mathbb{N}$, $0 \le \theta < 1$, $\beta = 1$):
1. If $0 \le \theta \le \theta_{\rm c}$, there is a unique translation-invariant splitting Gibbs
   measure.
2. If $\theta_{\rm c} < \theta < 1$, there are exactly three distinct translation-invariant
   splitting Gibbs measures. -/
theorem theorem1_splittingGibbs {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (θ ≤ criticalTheta k n →
      ∃! μ : Measure (Config k), IsTranslationInvariantSplittingGibbsMeasure k n θ μ) ∧
    (criticalTheta k n < θ →
      ∃ μ₁ μ₂ μ₃ : Measure (Config k),
        μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
        ∀ μ : Measure (Config k),
          IsTranslationInvariantSplittingGibbsMeasure k n θ μ ↔
            μ = μ₁ ∨ μ = μ₂ ∨ μ = μ₃) :=
  ⟨theorem1_splittingGibbs_uniqueness hk n hθ0 hθ1,
   fun hθc ↦ theorem1_splittingGibbs_phaseTransition hk n hθc hθ1⟩

end MainTheorem

/-! ### 4. Joint Non-Vacuity Witnesses and Prior-Literature Regimes -/

section NonVacuity

/-- Joint non-vacuity witness for the uniqueness regime ($k = 2$, $n = 0$, $\theta = \tfrac{1}{2}
\le \theta_{\rm c} = \tfrac{3}{2}$): $\Gamma^2$ is a 3-regular tree and admits a unique
translation-invariant splitting Gibbs measure. -/
theorem nonvacuity_uniqueness_regime :
    (cayleyTree 2).IsTree ∧ (∀ x : CayleyVertex 2, (cayleyTree 2).degree x = 3) ∧
      (0 ≤ (1 / 2 : ℝ)) ∧ ((1 / 2 : ℝ) < 1) ∧ ((1 / 2 : ℝ) ≤ criticalTheta 2 0) ∧
      ∃! μ : Measure (Config 2), IsTranslationInvariantSplittingGibbsMeasure 2 0 (1 / 2) μ := by
  have hcrit : criticalTheta 2 0 = 3 / 2 := by
    rw [criticalTheta_def]
    norm_num
  refine ⟨isTree_cayleyTree 2, degree_cayleyTree 2, by norm_num, by norm_num, by linarith, ?_⟩
  exact theorem1_splittingGibbs_uniqueness (by omega) 0 (by norm_num) (by norm_num) (by linarith)

/-- Joint non-vacuity witness for the phase-transition regime with even $k$ and $n = 0$
($k = 4$, $n = 0$, $\theta = \tfrac{7}{8} > \theta_{\rm c} = \tfrac{3}{4}$): there exist three
pairwise distinct translation-invariant splitting Gibbs measures on $\Gamma^4$. -/
theorem nonvacuity_phaseTransition_even :
    Even 4 ∧ (2 ≤ 4) ∧ criticalTheta 4 0 < (7 / 8 : ℝ) ∧ ((7 / 8 : ℝ) < 1) ∧
      ∃ μ₁ μ₂ μ₃ : Measure (Config 4),
        μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
        IsTranslationInvariantSplittingGibbsMeasure 4 0 (7 / 8) μ₁ ∧
        IsTranslationInvariantSplittingGibbsMeasure 4 0 (7 / 8) μ₂ ∧
        IsTranslationInvariantSplittingGibbsMeasure 4 0 (7 / 8) μ₃ := by
  have hcrit : criticalTheta 4 0 = 3 / 4 := by
    rw [criticalTheta_def]
    norm_num
  have hθc : criticalTheta 4 0 < (7 / 8 : ℝ) := by linarith
  obtain ⟨μ₁, μ₂, μ₃, h12, h13, h23, hiff⟩ :=
    theorem1_splittingGibbs_phaseTransition (by omega) 0 hθc (by norm_num)
  exact ⟨⟨2, rfl⟩, by omega, hθc, by norm_num, μ₁, μ₂, μ₃, h12, h13, h23,
    (hiff μ₁).mpr (Or.inl rfl), (hiff μ₂).mpr (Or.inr (Or.inl rfl)),
    (hiff μ₃).mpr (Or.inr (Or.inr rfl))⟩

/-- Joint non-vacuity witness for the phase-transition regime with odd $k$
($k = 3$, $n = 1$, $\theta = \tfrac{4}{5} > \theta_{\rm c} = \tfrac{5}{9}$): there exist three
pairwise distinct translation-invariant splitting Gibbs measures on $\Gamma^3$. -/
theorem nonvacuity_phaseTransition_odd :
    Odd 3 ∧ (2 ≤ 3) ∧ criticalTheta 3 1 < (4 / 5 : ℝ) ∧ ((4 / 5 : ℝ) < 1) ∧
      ∃ μ₁ μ₂ μ₃ : Measure (Config 3),
        μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
        IsTranslationInvariantSplittingGibbsMeasure 3 1 (4 / 5) μ₁ ∧
        IsTranslationInvariantSplittingGibbsMeasure 3 1 (4 / 5) μ₂ ∧
        IsTranslationInvariantSplittingGibbsMeasure 3 1 (4 / 5) μ₃ := by
  have hcrit : criticalTheta 3 1 = 5 / 9 := by
    rw [criticalTheta_def]
    norm_num
  have hθc : criticalTheta 3 1 < (4 / 5 : ℝ) := by linarith
  obtain ⟨μ₁, μ₂, μ₃, h12, h13, h23, hiff⟩ :=
    theorem1_splittingGibbs_phaseTransition (by omega) 1 hθc (by norm_num)
  exact ⟨⟨1, rfl⟩, by omega, hθc, by norm_num, μ₁, μ₂, μ₃, h12, h13, h23,
    (hiff μ₁).mpr (Or.inl rfl), (hiff μ₂).mpr (Or.inr (Or.inl rfl)),
    (hiff μ₃).mpr (Or.inr (Or.inr rfl))⟩

/-- Joint non-vacuity witness for the binary Cayley tree with $n = 1$
($k = 2$, $n = 1$, $\theta = \tfrac{9}{10} > \theta_{\rm c} = \tfrac{5}{6}$): there exist three
pairwise distinct translation-invariant splitting Gibbs measures on $\Gamma^2$. -/
theorem nonvacuity_phaseTransition_binary :
    criticalTheta 2 1 < (9 / 10 : ℝ) ∧ ((9 / 10 : ℝ) < 1) ∧
      ∃ μ₁ μ₂ μ₃ : Measure (Config 2),
        μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
        IsTranslationInvariantSplittingGibbsMeasure 2 1 (9 / 10) μ₁ ∧
        IsTranslationInvariantSplittingGibbsMeasure 2 1 (9 / 10) μ₂ ∧
        IsTranslationInvariantSplittingGibbsMeasure 2 1 (9 / 10) μ₃ := by
  have hcrit : criticalTheta 2 1 = 5 / 6 := by
    rw [criticalTheta_def]
    norm_num
  have hθc : criticalTheta 2 1 < (9 / 10 : ℝ) := by linarith
  obtain ⟨μ₁, μ₂, μ₃, h12, h13, h23, hiff⟩ :=
    theorem1_splittingGibbs_phaseTransition (by omega) 1 hθc (by norm_num)
  exact ⟨hθc, by norm_num, μ₁, μ₂, μ₃, h12, h13, h23,
    (hiff μ₁).mpr (Or.inl rfl), (hiff μ₂).mpr (Or.inr (Or.inl rfl)),
    (hiff μ₃).mpr (Or.inr (Or.inr rfl))⟩

/-- Nonemptiness of the phase-transition parameter interval $(\theta_{\rm c}, 1)$ across the
parameter regimes ($k \ge 2, n = 1$; $k = 2, n \ge 1$; and general $k \ge 4$). -/
theorem prior_literature_phaseTransition_nonempty {k n : ℕ}
    (hcase : (2 ≤ k ∧ n = 1) ∨ (k = 2 ∧ 1 ≤ n) ∨ 4 ≤ k) :
    ∃ θ : ℝ, criticalTheta k n < θ ∧ θ < 1 ∧
      ∃ μ₁ μ₂ μ₃ : Measure (Config k),
        μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
        ∀ μ : Measure (Config k),
          IsTranslationInvariantSplittingGibbsMeasure k n θ μ ↔
            μ = μ₁ ∨ μ = μ₂ ∨ μ = μ₃ := by
  have hk : 2 ≤ k := by rcases hcase with ⟨hk, _⟩ | ⟨rfl, _⟩ | hk <;> omega
  have hlt : criticalTheta k n < 1 := by
    rcases hcase with ⟨hk', rfl⟩ | ⟨rfl, hn⟩ | hk'
    · exact criticalTheta_lt_one_of_one_le hk' le_rfl
    · exact criticalTheta_lt_one_of_one_le (by omega) hn
    · exact criticalTheta_lt_one_of_four_le hk' n
  refine ⟨(criticalTheta k n + 1) / 2, by linarith, by linarith, ?_⟩
  exact theorem1_splittingGibbs_phaseTransition hk n (by linarith) (by linarith)

end NonVacuity

end Papers.arxiv_1803_02867
