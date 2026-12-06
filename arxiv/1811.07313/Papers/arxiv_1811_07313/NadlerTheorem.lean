module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain,
"Weak partial $b$-metric space and Nadler's theorem", arXiv:1811.07313 (v1),
https://arxiv.org/abs/1811.07313. Original paper copyright (c) 2018 Tanzeela Kanwal,
Azhar Hussain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_07313.Hyperspace

import Mathlib.Tactic

/-!
# Nadler's Multivalued Fixed-Point Theorem on Weak Partial $b$-Metric Spaces

This module formalizes the unconditional multi-block geometric-ratio Cauchy criterion for weak
partial $b$-metric spaces and Nadler's fixed-point theorem for $\mathcal{H}_{\sigma_b}^+$-type
multivalued contractions from Sections 2 and 4 of Tanzeela Kanwal and Azhar Hussain, *"Weak partial
$b$-metric space and Nadler's theorem"* (`arXiv:1811.07313v1`), proved under standard Lean axioms:

1. **Unconditional multi-block geometric-ratio Cauchy criterion**: adjacent-step geometric decay
   `IsWeakPartialBMetric.dist_succ_le_pow_mul`, vanishing self-distances along contracting orbits
   `IsWeakPartialBMetric.tendsto_self_zero_of_ratio_lt_one`, uniform pairwise tail decay
   `IsWeakPartialBMetric.forall_eps_dist_lt_of_ratio_lt_one` for *all* $s \ge 1$ and *all*
   $\gamma \in [0, 1)$ (including the supercritical regime $s \gamma \ge 1$), and Cauchyness
   `IsWeakPartialBMetric.isWeakPartialBCauchy_of_ratio_lt_one`.
2. **Nadler's theorem on complete weak partial $b$-metric spaces**:
   `IsHausdorffPlusContractionWith.exists_fixedPt`, `IsHausdorffPlusContraction.exists_fixedPt`,
   and the bundled hyperspace formulation
   `WPBClosedBoundeds.exists_fixedPt_of_isHausdorffPlusContraction`.
3. **Specializations**: the Beg–Pathak multivalued fixed-point theorem on complete weak partial
   metric spaces (`IsHausdorffPlusContractionWith.exists_fixedPt_of_isWeakPartialMetric`,
   `IsHausdorffPlusContraction.exists_fixedPt_of_isWeakPartialMetric`) as the $s = 1$ case, and
   the single-valued contraction corollary `IsWeakPartialBMetric.exists_fixedPt_of_contraction`.

## Main declarations

- `Papers.arxiv_1811_07313.IsWeakPartialBMetric.dist_succ_le_pow_mul`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.tendsto_self_zero_of_ratio_lt_one`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.forall_eps_dist_lt_of_ratio_lt_one`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.isWeakPartialBCauchy_of_ratio_lt_one`.
- `Papers.arxiv_1811_07313.IsHausdorffPlusContractionWith.exists_fixedPt`,
  `Papers.arxiv_1811_07313.IsHausdorffPlusContraction.exists_fixedPt`,
  `Papers.arxiv_1811_07313.WPBClosedBoundeds.exists_fixedPt_of_isHausdorffPlusContraction`.
- `Papers.arxiv_1811_07313.IsHausdorffPlusContractionWith.exists_fixedPt_of_isWeakPartialMetric`,
  `Papers.arxiv_1811_07313.IsHausdorffPlusContraction.exists_fixedPt_of_isWeakPartialMetric`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.exists_fixedPt_of_contraction`.

## Source correspondence

- `arXiv:1811.07313v1`, Section 4 (lines 258–278, Theorem 4.1 Cauchy step):
  `IsWeakPartialBMetric.dist_succ_le_pow_mul`,
  `IsWeakPartialBMetric.tendsto_self_zero_of_ratio_lt_one`,
  `IsWeakPartialBMetric.forall_eps_dist_lt_of_ratio_lt_one`,
  `IsWeakPartialBMetric.isWeakPartialBCauchy_of_ratio_lt_one`.
- `arXiv:1811.07313v1`, Section 4 (Theorem 4.1 and Eq. (2), lines 241–305):
  `IsHausdorffPlusContractionWith.exists_fixedPt`, `IsHausdorffPlusContraction.exists_fixedPt`,
  `WPBClosedBoundeds.exists_fixedPt_of_isHausdorffPlusContraction`,
  `IsWeakPartialBMetric.exists_fixedPt_of_contraction`.
- `arXiv:1811.07313v1`, Section 2 (Theorem 2.1, lines 125–128):
  `IsHausdorffPlusContractionWith.exists_fixedPt_of_isWeakPartialMetric`,
  `IsHausdorffPlusContraction.exists_fixedPt_of_isWeakPartialMetric`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for details on the unconditional multi-block Cauchy
estimate for Theorem 4.1 across all $s \ge 1$ and $k \in (0, 1)$, strict positivity of the
$\varepsilon$-step, and the $b$-metric factor $s$ in the final point-to-set estimate.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1811_07313

/-! ### Unconditional Multi-Block Geometric-Ratio Cauchy Criterion -/

section RatioCauchy

/-- Adjacent-step geometric bound in a weak partial $b$-metric space: if $0 \le \gamma$ and
$\sigma(u_{n+1}, u_{n+2}) \le \gamma \sigma(u_n, u_{n+1})$ for every $n \in \mathbb{N}$, then
$\sigma(u_n, u_{n+1}) \le \gamma^n \sigma(u_0, u_1)$ for every $n \in \mathbb{N}$. -/
theorem IsWeakPartialBMetric.dist_succ_le_pow_mul {X : Type*} {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {γ : ℝ} (hγ0 : 0 ≤ γ) {u : ℕ → X}
    (hratio : ∀ n : ℕ, σ (u (n + 1)) (u (n + 2)) ≤ γ * σ (u n) (u (n + 1))) (n : ℕ) :
    σ (u n) (u (n + 1)) ≤ γ ^ n * σ (u 0) (u 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      σ (u (n + 1)) (u (n + 2)) ≤ γ * σ (u n) (u (n + 1)) := hratio n
      _ ≤ γ * (γ ^ n * σ (u 0) (u 1)) :=
        mul_le_mul le_rfl ih (hσ.nonneg (u n) (u (n + 1))) hγ0
      _ = γ ^ (n + 1) * σ (u 0) (u 1) := by ring

/-- Along any sequence in a weak partial $b$-metric space whose consecutive distances contract by a
ratio $\gamma \in [0, 1)$, the self-distances $\sigma(u_n, u_n)$ converge to $0$. -/
theorem IsWeakPartialBMetric.tendsto_self_zero_of_ratio_lt_one {X : Type*} {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {u : ℕ → X} (hratio : ∀ n : ℕ, σ (u (n + 1)) (u (n + 2)) ≤ γ * σ (u n) (u (n + 1))) :
    Tendsto (fun n ↦ σ (u n) (u n)) atTop (nhds 0) := by
  have hupper : Tendsto (fun n ↦ γ ^ n * σ (u 0) (u 1)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (σ (u 0) (u 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ hσ.nonneg (u n) (u n)) (fun n ↦ ?_)
  exact (hσ.self_le (u n) (u (n + 1))).trans (hσ.dist_succ_le_pow_mul hγ0 hratio n)

private lemma dist_add_le_pow_mul {X : Type*} {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {u : ℕ → X}
    (hratio : ∀ n : ℕ, σ (u (n + 1)) (u (n + 2)) ≤ γ * σ (u n) (u (n + 1))) :
    ∀ r n : ℕ, σ (u n) (u (n + r)) ≤ (2 * s) ^ r * σ (u 0) (u 1) * γ ^ n
  | 0, n => by
      have hself : σ (u n) (u n) ≤ γ ^ n * σ (u 0) (u 1) :=
        (hσ.self_le (u n) (u (n + 1))).trans (hσ.dist_succ_le_pow_mul hγ0 hratio n)
      simpa [mul_comm] using hself
  | r + 1, n => by
      have h2s : 1 ≤ 2 * s := by linarith [hσ.one_le]
      have hpow1 : 1 ≤ (2 * s) ^ r := one_le_pow₀ h2s
      have hD : 0 ≤ σ (u 0) (u 1) := hσ.nonneg (u 0) (u 1)
      have hstep : σ (u n) (u (n + 1)) ≤ (2 * s) ^ r * σ (u 0) (u 1) * γ ^ n := by
        calc
          σ (u n) (u (n + 1)) ≤ 1 * (σ (u 0) (u 1) * γ ^ n) := by
            simpa [mul_comm] using hσ.dist_succ_le_pow_mul hγ0 hratio n
          _ ≤ (2 * s) ^ r * (σ (u 0) (u 1) * γ ^ n) :=
            mul_le_mul_of_nonneg_right hpow1 (mul_nonneg hD (pow_nonneg hγ0 n))
          _ = (2 * s) ^ r * σ (u 0) (u 1) * γ ^ n := by ring
      have ih := dist_add_le_pow_mul hσ hγ0 hγ1 hratio r (n + 1)
      have hγpow : γ ^ (n + 1) ≤ γ ^ n := pow_le_pow_of_le_one hγ0 hγ1.le (Nat.le_succ n)
      have htail : σ (u (n + 1)) (u (n + 1 + r)) ≤ (2 * s) ^ r * σ (u 0) (u 1) * γ ^ n :=
        ih.trans (mul_le_mul_of_nonneg_left hγpow
          (mul_nonneg (pow_nonneg (by positivity [hσ.s_nonneg]) r) hD))
      have hidx : n + (r + 1) = n + 1 + r := by omega
      rw [hidx]
      calc
        σ (u n) (u (n + 1 + r))
          ≤ s * (σ (u n) (u (n + 1)) + σ (u (n + 1)) (u (n + 1 + r))) :=
            hσ.triangle (u n) (u (n + 1 + r)) (u (n + 1))
        _ ≤ s * ((2 * s) ^ r * σ (u 0) (u 1) * γ ^ n + (2 * s) ^ r * σ (u 0) (u 1) * γ ^ n) :=
            mul_le_mul_of_nonneg_left (add_le_add hstep htail) hσ.s_nonneg
        _ = (2 * s) ^ (r + 1) * σ (u 0) (u 1) * γ ^ n := by ring

private lemma dist_block_le {X : Type*} {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {u : ℕ → X}
    (hratio : ∀ n : ℕ, σ (u (n + 1)) (u (n + 2)) ≤ γ * σ (u n) (u (n + 1)))
    (K n : ℕ) {r : ℕ} (hr : r ≤ K) :
    σ (u n) (u (n + r)) ≤ ((2 * s) ^ K * σ (u 0) (u 1)) * γ ^ n := by
  have h2s : 1 ≤ 2 * s := by linarith [hσ.one_le]
  have hpow : (2 * s) ^ r ≤ (2 * s) ^ K := pow_le_pow_right₀ h2s hr
  have hnonneg : 0 ≤ σ (u 0) (u 1) * γ ^ n :=
    mul_nonneg (hσ.nonneg (u 0) (u 1)) (pow_nonneg hγ0 n)
  calc
    σ (u n) (u (n + r)) ≤ (2 * s) ^ r * σ (u 0) (u 1) * γ ^ n :=
      dist_add_le_pow_mul hσ hγ0 hγ1 hratio r n
    _ = (2 * s) ^ r * (σ (u 0) (u 1) * γ ^ n) := by ring
    _ ≤ (2 * s) ^ K * (σ (u 0) (u 1) * γ ^ n) := mul_le_mul_of_nonneg_right hpow hnonneg
    _ = ((2 * s) ^ K * σ (u 0) (u 1)) * γ ^ n := by ring

private lemma dist_multiblock_le {X : Type*} {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {u : ℕ → X}
    (hratio : ∀ n : ℕ, σ (u (n + 1)) (u (n + 2)) ≤ γ * σ (u n) (u (n + 1)))
    {K : ℕ} (hK : s * γ ^ K ≤ 1 / 2) :
    ∀ (q n : ℕ) {r : ℕ}, r ≤ K →
      σ (u n) (u (n + q * K + r)) ≤ 2 * s * ((2 * s) ^ K * σ (u 0) (u 1)) * γ ^ n
  | 0, n, r, hr => by
      let C := (2 * s) ^ K * σ (u 0) (u 1)
      have hC : 0 ≤ C :=
        mul_nonneg (pow_nonneg (by positivity [hσ.s_nonneg]) K) (hσ.nonneg (u 0) (u 1))
      have h2s : 1 ≤ 2 * s := by linarith [hσ.one_le]
      simp only [Nat.zero_mul, Nat.add_zero]
      calc
        σ (u n) (u (n + r)) ≤ C * γ ^ n := dist_block_le hσ hγ0 hγ1 hratio K n hr
        _ = 1 * (C * γ ^ n) := (one_mul _).symm
        _ ≤ (2 * s) * (C * γ ^ n) :=
          mul_le_mul_of_nonneg_right h2s (mul_nonneg hC (pow_nonneg hγ0 n))
        _ = 2 * s * C * γ ^ n := by ring
  | q + 1, n, r, hr => by
      let C := (2 * s) ^ K * σ (u 0) (u 1)
      have hC : 0 ≤ C :=
        mul_nonneg (pow_nonneg (by positivity [hσ.s_nonneg]) K) (hσ.nonneg (u 0) (u 1))
      have hidx : n + (q + 1) * K + r = (n + K) + q * K + r := by ring
      rw [hidx]
      have hfirst : σ (u n) (u (n + K)) ≤ C * γ ^ n :=
        dist_block_le hσ hγ0 hγ1 hratio K n le_rfl
      have ih : σ (u (n + K)) (u ((n + K) + q * K + r)) ≤ 2 * s * C * γ ^ (n + K) :=
        dist_multiblock_le hσ hγ0 hγ1 hratio hK q (n + K) hr
      have htail : 2 * s * C * γ ^ (n + K) ≤ C * γ ^ n := by
        calc
          2 * s * C * γ ^ (n + K) = (2 * C * γ ^ n) * (s * γ ^ K) := by
            rw [pow_add]
            ring
          _ ≤ (2 * C * γ ^ n) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hK (by positivity)
          _ = C * γ ^ n := by ring
      calc
        σ (u n) (u ((n + K) + q * K + r))
          ≤ s * (σ (u n) (u (n + K)) + σ (u (n + K)) (u ((n + K) + q * K + r))) :=
            hσ.triangle (u n) (u ((n + K) + q * K + r)) (u (n + K))
        _ ≤ s * (C * γ ^ n + C * γ ^ n) :=
            mul_le_mul_of_nonneg_left (add_le_add hfirst (ih.trans htail)) hσ.s_nonneg
        _ = 2 * s * C * γ ^ n := by ring

/-- Unconditional pairwise tail decay in a weak partial $b$-metric space: for *every* $s \ge 1$ and
*every* contraction ratio $\gamma \in [0, 1)$ (even when $s \gamma \ge 1$), any sequence satisfying
$\sigma(u_{n+1}, u_{n+2}) \le \gamma \sigma(u_n, u_{n+1})$ for all $n \in \mathbb{N}$ satisfies
$\sigma(u_m, u_n) \to 0$ uniformly as $m, n \to \infty$. -/
theorem IsWeakPartialBMetric.forall_eps_dist_lt_of_ratio_lt_one {X : Type*} {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {u : ℕ → X} (hratio : ∀ n : ℕ, σ (u (n + 1)) (u (n + 2)) ≤ γ * σ (u n) (u (n + 1))) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, σ (u m) (u n) < ε := by
  rcases exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hσ.pos) hγ1 with
    ⟨K₀, hK₀⟩
  let K : ℕ := K₀ + 1
  have hK_pos : 0 < K := Nat.succ_pos K₀
  have hK_bound : s * γ ^ K ≤ 1 / 2 := by
    have hpow_le : γ ^ K ≤ γ ^ K₀ := pow_le_pow_of_le_one hγ0 hγ1.le (Nat.le_succ K₀)
    have hlt : γ ^ K < (1 / 2) / s := lt_of_le_of_lt hpow_le hK₀
    have hmul := (lt_div_iff₀ hσ.pos).mp hlt
    linarith
  let C : ℝ := (2 * s) ^ K * σ (u 0) (u 1)
  have hC : 0 ≤ C :=
    mul_nonneg (pow_nonneg (by positivity [hσ.s_nonneg]) K) (hσ.nonneg (u 0) (u 1))
  have hpair : ∀ {m n : ℕ}, m ≤ n → σ (u m) (u n) ≤ 2 * s * C * γ ^ m := by
    intro m n hmn
    let d := n - m
    let q := d / K
    let r := d % K
    have hr_le : r ≤ K := (Nat.mod_lt d hK_pos).le
    have hn_eq : n = m + q * K + r := by
      have hd_eq : q * K + r = d := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod d K
      omega
    rw [hn_eq]
    exact dist_multiblock_le hσ hγ0 hγ1 hratio hK_bound q m hr_le
  intro ε hε
  let M : ℝ := 2 * s * C + 1
  have hM_pos : 0 < M := by
    have hsc : 0 ≤ 2 * s * C := mul_nonneg (mul_nonneg (by norm_num) hσ.s_nonneg) hC
    linarith
  rcases exists_pow_lt_of_lt_one (div_pos hε hM_pos) hγ1 with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have htail_lt : ∀ {a b : ℕ}, N ≤ a → a ≤ b → σ (u a) (u b) < ε := by
    intro a b ha hab
    have h1 := hpair hab
    have hpow : γ ^ a ≤ γ ^ N := pow_le_pow_of_le_one hγ0 hγ1.le ha
    have h2 : 2 * s * C * γ ^ a ≤ M * γ ^ N := by
      calc
        2 * s * C * γ ^ a ≤ M * γ ^ a :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγ0 a)
        _ ≤ M * γ ^ N := mul_le_mul_of_nonneg_left hpow hM_pos.le
    have h3 : M * γ ^ N < ε := by
      have hmul := (lt_div_iff₀ hM_pos).mp hN
      linarith
    linarith
  rcases le_total m n with hmn | hnm
  · exact htail_lt hm hmn
  · rw [hσ.symm (u m) (u n)]
    exact htail_lt hn hnm

/-- Unconditional geometric-ratio Cauchy criterion in a weak partial $b$-metric space: for *every*
$s \ge 1$ and *every* $\gamma \in [0, 1)$, any sequence satisfying
$\sigma(u_{n+1}, u_{n+2}) \le \gamma \sigma(u_n, u_{n+1})$ for all $n \in \mathbb{N}$ is Cauchy in
$(X, \sigma)$. -/
theorem IsWeakPartialBMetric.isWeakPartialBCauchy_of_ratio_lt_one {X : Type*} {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {u : ℕ → X} (hratio : ∀ n : ℕ, σ (u (n + 1)) (u (n + 2)) ≤ γ * σ (u n) (u (n + 1))) :
    IsWeakPartialBCauchy σ u :=
  hσ.isWeakPartialBCauchy_of_forall_eps (hσ.forall_eps_dist_lt_of_ratio_lt_one hγ0 hγ1 hratio)

end RatioCauchy

/-! ### Nadler's Multivalued Fixed-Point Theorem and Specializations -/

section FixedPoint

private lemma exists_next_mem_dist_le_sqrt_mul {X : Type*} {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {k : ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContractionWith σ k T) (hnotMem : ∀ w : X, w ∉ T w)
    {x y : X} (hy : y ∈ T x) :
    ∃ z ∈ T y, σ y z ≤ √k * σ x y := by
  have hne : T x ≠ T y := fun heq ↦ hnotMem y (heq ▸ hy)
  have hH_pos : 0 < hausdorffPlusDist σ (T x) (T y) :=
    hσ.hausdorffPlusDist_pos_of_ne (hT.isWPBClosedBoundedMap x) (hT.isWPBClosedBoundedMap y) hne
  have hγ_pos : 0 < √k := Real.sqrt_pos.mpr hT.k_pos
  have hγ_lt_one : √k < 1 := by
    calc
      √k < √1 := Real.sqrt_lt_sqrt hT.k_nonneg hT.k_lt_one
      _ = 1 := Real.sqrt_one
  have hinv_gt : 1 < 1 / √k := (one_lt_div hγ_pos).mpr hγ_lt_one
  have hε_pos : 0 < (1 / √k - 1) * hausdorffPlusDist σ (T x) (T y) :=
    mul_pos (sub_pos.mpr hinv_gt) hH_pos
  rcases hT.exists_dist_le_add hy hε_pos with ⟨z, hz, hyz⟩
  refine ⟨z, hz, ?_⟩
  have hH_le : hausdorffPlusDist σ (T x) (T y) ≤ k * σ x y :=
    hT.hausdorffPlusDist_le_of_notMem (hnotMem x) (hnotMem y)
  have hmul_H : √k * σ y z ≤ hausdorffPlusDist σ (T x) (T y) := by
    have hsum :
        hausdorffPlusDist σ (T x) (T y) + (1 / √k - 1) * hausdorffPlusDist σ (T x) (T y) =
          (1 / √k) * hausdorffPlusDist σ (T x) (T y) := by ring
    have hyz' : σ y z ≤ (1 / √k) * hausdorffPlusDist σ (T x) (T y) := hyz.trans_eq hsum
    have hmul := mul_le_mul_of_nonneg_left hyz' hγ_pos.le
    have hcancel : √k * ((1 / √k) * hausdorffPlusDist σ (T x) (T y)) =
        hausdorffPlusDist σ (T x) (T y) := by
      field_simp [hγ_pos.ne']
    rwa [hcancel] at hmul
  have hmul_k : √k * σ y z ≤ √k * (√k * σ x y) := by
    calc
      √k * σ y z ≤ k * σ x y := hmul_H.trans hH_le
      _ = (√k * √k) * σ x y := by rw [Real.mul_self_sqrt hT.k_nonneg]
      _ = √k * (√k * σ x y) := by ring
  exact le_of_mul_le_mul_left hmul_k hγ_pos

private lemma ptSetDist_eq_zero_of_orbit_tendsto_zero {X : Type*} {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {k : ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContractionWith σ k T) (hnotMem : ∀ w : X, w ∉ T w)
    {u : ℕ → X} (hu_mem : ∀ n : ℕ, u (n + 1) ∈ T (u n)) {uStar : X}
    (hu_zero : Tendsto (fun n ↦ σ (u n) uStar) atTop (nhds 0)) :
    ptSetDist σ uStar (T uStar) = 0 := by
  have hu_succ_zero : Tendsto (fun n ↦ σ (u (n + 1)) uStar) atTop (nhds 0) :=
    hu_zero.comp (tendsto_add_atTop_nat 1)
  have hbound : ∀ n : ℕ,
      ptSetDist σ uStar (T uStar) ≤ s * (σ (u (n + 1)) uStar + 2 * k * σ (u n) uStar) := by
    intro n
    have hexcess : excessDist σ (T (u n)) (T uStar) ≤ 2 * k * σ (u n) uStar := by
      calc
        excessDist σ (T (u n)) (T uStar)
          ≤ 2 * hausdorffPlusDist σ (T (u n)) (T uStar) :=
            hσ.excessDist_le_two_mul_hausdorffPlusDist (T (u n)) (T uStar)
        _ ≤ 2 * (k * σ (u n) uStar) :=
            mul_le_mul_of_nonneg_left
              (hT.hausdorffPlusDist_le_of_notMem (hnotMem (u n)) (hnotMem uStar)) (by norm_num)
        _ = 2 * k * σ (u n) uStar := by ring
    calc
      ptSetDist σ uStar (T uStar)
        ≤ s * (σ uStar (u (n + 1)) + excessDist σ (T (u n)) (T uStar)) :=
          hσ.ptSetDist_le_mul_add_excessDist (hT.isWPBClosedBoundedMap.isBoundedSet (u n))
            (hT.isWPBClosedBoundedMap.nonempty uStar) uStar (hu_mem n)
      _ = s * (σ (u (n + 1)) uStar + excessDist σ (T (u n)) (T uStar)) := by
          rw [hσ.symm uStar (u (n + 1))]
      _ ≤ s * (σ (u (n + 1)) uStar + 2 * k * σ (u n) uStar) :=
          mul_le_mul_of_nonneg_left (by linarith) hσ.s_nonneg
  have hrhs_zero :
      Tendsto (fun n ↦ s * (σ (u (n + 1)) uStar + 2 * k * σ (u n) uStar)) atTop (nhds 0) := by
    have hinner : Tendsto (fun n ↦ σ (u (n + 1)) uStar + 2 * k * σ (u n) uStar) atTop (nhds 0) := by
      simpa using hu_succ_zero.add (hu_zero.const_mul (2 * k))
    simpa using hinner.const_mul s
  exact le_antisymm (ge_of_tendsto hrhs_zero (Eventually.of_forall hbound))
    (hσ.ptSetDist_nonneg_wpb (hT.isWPBClosedBoundedMap.nonempty uStar) uStar)

/-- **Nadler's Fixed-Point Theorem on Weak Partial $b$-Metric Spaces** (explicit constant form;
Section 4, Theorem 4.1, label: `TH1`, `main.tex:241-305`): every
$\mathcal{H}_{\sigma_b}^+$-contraction $T : X \to \mathcal{P}(X)$ with constant $k \in (0, 1)$
on a nonempty complete weak partial $b$-metric space $(X, \sigma)$ admits a fixed point
$u \in T(u)$. -/
theorem IsHausdorffPlusContractionWith.exists_fixedPt {X : Type*} [Nonempty X] {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) (hcomp : IsWeakPartialBComplete σ) {k : ℝ}
    {T : X → Set X} (hT : IsHausdorffPlusContractionWith σ k T) :
    ∃ u : X, IsMultivaluedFixedPt T u := by
  classical
  by_contra hno
  push Not at hno
  have hnotMem : ∀ w : X, w ∉ T w := fun w hw ↦ hno w (isMultivaluedFixedPt_iff.mpr hw)
  let u₀ : X := Classical.arbitrary X
  obtain ⟨u₁, hu₁⟩ := hT.isWPBClosedBoundedMap.nonempty u₀
  have hnext : ∀ p : {p : X × X // p.2 ∈ T p.1}, ∃ z ∈ T p.1.2, σ p.1.2 z ≤ √k * σ p.1.1 p.1.2 :=
    fun p ↦ exists_next_mem_dist_le_sqrt_mul hσ hT hnotMem p.2
  let seq : ℕ → {p : X × X // p.2 ∈ T p.1} :=
    Nat.rec ⟨(u₀, u₁), hu₁⟩ fun _ p ↦ ⟨(p.1.2, (hnext p).choose), (hnext p).choose_spec.1⟩
  let u : ℕ → X := fun n ↦ (seq n).1.1
  have hu_mem : ∀ n : ℕ, u (n + 1) ∈ T (u n) := fun n ↦ (seq n).2
  have hratio : ∀ n : ℕ, σ (u (n + 1)) (u (n + 2)) ≤ √k * σ (u n) (u (n + 1)) :=
    fun n ↦ (hnext (seq n)).choose_spec.2
  have hγ0 : 0 ≤ √k := Real.sqrt_nonneg k
  have hγ1 : √k < 1 := by
    calc
      √k < √1 := Real.sqrt_lt_sqrt hT.k_nonneg hT.k_lt_one
      _ = 1 := Real.sqrt_one
  have hcauchy : IsWeakPartialBCauchy σ u :=
    hσ.isWeakPartialBCauchy_of_ratio_lt_one hγ0 hγ1 hratio
  rcases isComplete_iff.mp (isWeakPartialBComplete_iff.mp hcomp) u
    (isWeakPartialBCauchy_iff.mp hcauchy) with ⟨uStar, huStar⟩
  obtain ⟨hu_lim, hu_self_lim⟩ := hσ.convergesTo_symmDist_iff.mp huStar
  have hu_self_zero : Tendsto (fun n ↦ σ (u n) (u n)) atTop (nhds 0) :=
    hσ.tendsto_self_zero_of_ratio_lt_one hγ0 hγ1 hratio
  have huStar_self : σ uStar uStar = 0 := tendsto_nhds_unique hu_self_lim hu_self_zero
  have hu_zero : Tendsto (fun n ↦ σ (u n) uStar) atTop (nhds 0) := by
    rwa [huStar_self] at hu_lim
  have hpt_zero : ptSetDist σ uStar (T uStar) = 0 :=
    ptSetDist_eq_zero_of_orbit_tendsto_zero hσ hT hnotMem hu_mem hu_zero
  have hmem : uStar ∈ T uStar :=
    ((hT.isWPBClosedBoundedMap uStar).mem_iff_ptSetDist_eq_self hσ).mpr
      (hpt_zero.trans huStar_self.symm)
  exact hnotMem uStar hmem

/-- **Nadler's Fixed-Point Theorem on Weak Partial $b$-Metric Spaces** (Section 4, Theorem 4.1,
label: `TH1`, `main.tex:241-305`): every $\mathcal{H}_{\sigma_b}^+$-contraction
$T : X \to \mathcal{P}(X)$ on a nonempty complete weak partial $b$-metric space $(X, \sigma)$
admits a fixed point $u \in T(u)$. -/
theorem IsHausdorffPlusContraction.exists_fixedPt {X : Type*} [Nonempty X] {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) (hcomp : IsWeakPartialBComplete σ)
    {T : X → Set X} (hT : IsHausdorffPlusContraction σ T) :
    ∃ u : X, IsMultivaluedFixedPt T u := by
  rcases isHausdorffPlusContraction_iff.mp hT with ⟨_, _, hkT⟩
  exact hkT.exists_fixedPt hσ hcomp

/-- Bundled hyperspace formulation of Nadler's fixed-point theorem (Section 4, Theorem 4.1,
label: `TH1`): every map $T : X \to CB^\sigma(X)$ whose carrier correspondence is an
$\mathcal{H}_{\sigma_b}^+$-contraction on a nonempty complete weak partial $b$-metric space admits
some $u \in X$ with $u \in T(u)$. -/
theorem WPBClosedBoundeds.exists_fixedPt_of_isHausdorffPlusContraction {X : Type*} [Nonempty X]
    {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) (hcomp : IsWeakPartialBComplete σ)
    {T : X → WPBClosedBoundeds σ} (hT : IsHausdorffPlusContraction σ (fun x ↦ (T x : Set X))) :
    ∃ u : X, u ∈ T u := by
  rcases hT.exists_fixedPt hσ hcomp with ⟨u, hu⟩
  exact ⟨u, isMultivaluedFixedPt_iff.mp hu⟩

/-- **Beg–Pathak Multivalued Fixed-Point Theorem** (explicit constant form; Section 2,
Theorem 2.1, `main.tex:125-128`): every $\mathcal{H}_q^+$-contraction $T : X \to \mathcal{P}(X)$
with constant $k \in (0, 1)$ on a nonempty complete weak partial metric space $(X, q)$ admits a
fixed point $u \in T(u)$. -/
theorem IsHausdorffPlusContractionWith.exists_fixedPt_of_isWeakPartialMetric {X : Type*}
    [Nonempty X] {q : X → X → ℝ} (hq : IsWeakPartialMetric q) (hcomp : IsWeakPartialBComplete q)
    {k : ℝ} {T : X → Set X} (hT : IsHausdorffPlusContractionWith q k T) :
    ∃ u : X, IsMultivaluedFixedPt T u :=
  hT.exists_fixedPt hq.isWeakPartialBMetric hcomp

/-- **Beg–Pathak Multivalued Fixed-Point Theorem** (Section 2, Theorem 2.1, `main.tex:125-128`):
every $\mathcal{H}_q^+$-contraction on a nonempty complete weak partial metric space $(X, q)$
admits a fixed point $u \in T(u)$. -/
theorem IsHausdorffPlusContraction.exists_fixedPt_of_isWeakPartialMetric {X : Type*} [Nonempty X]
    {q : X → X → ℝ} (hq : IsWeakPartialMetric q) (hcomp : IsWeakPartialBComplete q)
    {T : X → Set X} (hT : IsHausdorffPlusContraction q T) :
    ∃ u : X, IsMultivaluedFixedPt T u :=
  hT.exists_fixedPt hq.isWeakPartialBMetric hcomp

/-- Single-valued contraction fixed-point corollary on a nonempty complete weak partial $b$-metric
space: if $k \in (0, 1)$ and $f : X \to X$ satisfies $\sigma(f(x), f(y)) \le k \sigma(x, y)$
whenever $f(x) \ne x$ and $f(y) \ne y$, then $f$ admits a fixed point $f(u) = u$. -/
theorem IsWeakPartialBMetric.exists_fixedPt_of_contraction {X : Type*} [Nonempty X] {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) (hcomp : IsWeakPartialBComplete σ) {k : ℝ}
    (hk : k ∈ Set.Ioo 0 1) {f : X → X}
    (hf : ∀ x y : X, f x ≠ x → f y ≠ y → σ (f x) (f y) ≤ k * σ x y) :
    ∃ u : X, Function.IsFixedPt f u := by
  rcases (hσ.isHausdorffPlusContractionWith_singleton hk hf).exists_fixedPt hσ hcomp with ⟨u, hu⟩
  exact ⟨u, isMultivaluedFixedPt_singleton_iff.mp hu⟩

end FixedPoint

end Papers.arxiv_1811_07313
