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

public import Papers.arxiv_1802_09717.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Statement-Discrepancy Counterexamples for `arXiv:1802.09717v1`

This module provides machine-checked counterexamples on genuine Hadamard spaces for the three
statement discrepancies documented in `README.md` (`## Formalization Notes`), all formalized under
standard Lean axioms:

1. **Unbound parameter $\mu$ in the resolvent identity**
   (`Papers.arxiv_1802_09717.lemma_2_2_unbound_mu_counterexample`): on $\mathbb{R}$ with
   $f(y) = y^2 / 2$, $x = 1$, $k = 2 > \eta = 1 > 0$, and $\mu = 3 \ne \eta$, one has
   $J_2(1) = 1 / 3$ whereas
   $J_3\bigl(\frac{2 - 1}{2} J_2(1) \oplus \frac{1}{2} \cdot 1\bigr) = 1 / 6 \ne 1 / 3$, while
   equality holds at $\mu = \eta = 1$.
2. **Omitted uniform positive lower bound $k_n \ge k_{\min} > 0$ on proximal step sizes**
   (`Papers.arxiv_1802_09717.vanishing_step_counterexample_thm_3_2_and_3_5`): on $\mathbb{R}$ with
   $C = \mathbb{R}$, $f(y) = y^2 / 2$, $T_0 = \mathrm{id}$, $\alpha_n = 1 / 2$, 0-indexed initial
   iterate $x_0 = 1$, and positive vanishing step sizes
   $k_n = \bigl((n + 2)^2 - 1\bigr)^{-1} > 0$ for $n \ge 0$ (equivalently $x_1 = 1$,
   $k_n = \bigl((n + 1)^2 - 1\bigr)^{-1}$, and $x_n = \frac{n + 1}{2n}$ for $n \ge 1$ in the
   paper's 1-indexed notation), every hypothesis of the $\Delta$- and strong-convergence theorems
   holds (including Condition `(I)` at $k_0 = 1$), yet the exact iterates
   $x_n = \frac{n + 2}{2(n + 1)}$ ($n \ge 0$) converge strongly and $\Delta$-converge to
   $1 / 2 \notin \{0\} = \mathbb{F}$.
3. **Quasi-nonexpansiveness vs. two-point total asymptotic nonexpansiveness**
   (`Papers.arxiv_1802_09717.quasi_nonexpansive_counterexample_lem_3_1_iii_thm_3_2_and_3_5`): on
   the compact unit disk $C = \overline{B}(0, 1) \subseteq \mathbb{R}^2$ with $f \equiv 0$,
   constant proximal step $k_n = 1$, $\alpha_n = 1 / 2$, 0-indexed initial iterate $x_0 = (1, 0)$,
   and a continuous (hence uniformly continuous on $C$) norm-radial polar rotation
   $T_0 : \mathbb{R}^2 \to \mathbb{R}^2$ with $\mathrm{Fix}_C(T_0) = \{0\}$, $T_0$ is total
   asymptotically quasi-nonexpansive with zero error sequences and satisfies Condition `(I)`, yet
   $\|x_n\| = \frac{n + 2}{2(n + 1)} \to 1 / 2$ for $n \ge 0$ (starting at $\|x_0\| = 1$,
   equivalently $\|x_n\| = \frac{n + 1}{2n}$ for $n \ge 1$ from $x_1 = (1, 0)$),
   $\|T_0 x_n - x_n\| \not\to 0$, and $(x_n)$ neither $\Delta$-converges nor converges strongly to
   any point of $\mathbb{F} = \{0\}$.

## Main declarations

- `Papers.arxiv_1802_09717.lemma_2_2_unbound_mu_counterexample`: counterexample to the resolvent
  identity when $\mu \ne \eta$.
- `Papers.arxiv_1802_09717.vanishing_step_counterexample_thm_3_2_and_3_5`: counterexample to
  $\Delta$-convergence and Condition `(I)` strong convergence under vanishing positive proximal
  step sizes $k_n \to 0$.
- `Papers.arxiv_1802_09717.quasi_nonexpansive_counterexample_lem_3_1_iii_thm_3_2_and_3_5`:
  counterexample to asymptotic regularity, $\Delta$-convergence, and strong convergence when
  two-point total asymptotic nonexpansiveness is weakened to quasi-nonexpansiveness.

## Source correspondence

In `arXiv:1802.09717v1`:
- Section 2 (resolvent identity): `Papers.arxiv_1802_09717.lemma_2_2_unbound_mu_counterexample`.
- Section 3 (asymptotic regularity, $\Delta$-convergence, and Condition `(I)` strong convergence of
  `(3.1)`): `Papers.arxiv_1802_09717.vanishing_step_counterexample_thm_3_2_and_3_5`,
  `Papers.arxiv_1802_09717.quasi_nonexpansive_counterexample_lem_3_1_iii_thm_3_2_and_3_5`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full mathematical discussion of the three statement
discrepancies witnessed here.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_1802_09717

open Metric

/-! ### Part 1A. Unbound $\mu$ vs. $\eta$ in the resolvent identity -/

section Lemma22Counterexample

private lemma catZeroGeodesic_real {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.catZeroGeodesic a b t = (1 - t) * a + t * b := by
  rw [← (TauCeti.isGeodesicSegment_lineMap a b).eq_catZeroGeodesic ht,
    AffineMap.lineMap_apply_ring']; ring

private lemma half_sq_real_props :
    let f : ℝ → EReal := fun y ↦ ((y ^ 2 / 2 : ℝ) : EReal)
    TauCeti.IsProper f ∧ TauCeti.GeodesicallyConvex 0 f ∧ LowerSemicontinuous f := by
  dsimp only
  refine ⟨TauCeti.isProper_coe _, ?_,
    (continuous_coe_real_ereal.comp ((continuous_id.pow 2).div_const 2)).lowerSemicontinuous⟩
  have hdist := (TauCeti.convexAlongGeodesics_dist_sq (0 : ℝ)).const_mul (c := 1 / 2) (by norm_num)
  have hfun : (fun x : ℝ ↦ ((1 / 2 : ℝ) : EReal) * ((dist x 0 ^ 2 : ℝ) : EReal)) =
      fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal) := by
    ext y; rw [← EReal.coe_mul, Real.dist_eq, sub_zero, sq_abs]; ring_nf
  rw [hfun, show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hdist
  exact hdist.geodesicallyConvex.mono zero_le_one

/-- **Counterexample to the resolvent identity with unbound parameter `μ ≠ η`.** On the Hadamard
space `ℝ` with `f y = y² / 2`, at `x = 1`, `k = 2 > η = 1 > 0`, and `μ = 3 > 0`, `J_2(1) = 1 / 3`
whereas `J_3([J_2(1), 1](1 / 2)) = 1 / 6 ≠ 1 / 3`; with `μ = η = 1`, equality holds. -/
theorem lemma_2_2_unbound_mu_counterexample :
    let f : ℝ → EReal := fun y ↦ ((y ^ 2 / 2 : ℝ) : EReal)
    TauCeti.IsProper f ∧ TauCeti.GeodesicallyConvex 0 f ∧ LowerSemicontinuous f ∧
      Metric.hadamardResolvent f 2 1 = 1 / 3 ∧
      Metric.hadamardResolvent f 3
        (TauCeti.catZeroGeodesic (Metric.hadamardResolvent f 2 1) 1 (1 / 2)) = 1 / 6 ∧
      Metric.hadamardResolvent f 2 1 ≠
        Metric.hadamardResolvent f 3
          (TauCeti.catZeroGeodesic (Metric.hadamardResolvent f 2 1) 1 (1 / 2)) ∧
      Metric.hadamardResolvent f 2 1 =
        Metric.hadamardResolvent f 1
          (TauCeti.catZeroGeodesic (Metric.hadamardResolvent f 2 1) 1 (1 / 2)) := by
  obtain ⟨hp, hc, hl⟩ := half_sq_real_props
  have h2 : Metric.hadamardResolvent (fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal)) 2 1 = 1 / 3 := by
    rw [Metric.hadamardResolvent_half_sq_real (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hgeo : TauCeti.catZeroGeodesic (1 / 3 : ℝ) 1 (1 / 2) = 2 / 3 := by
    rw [catZeroGeodesic_real ⟨by norm_num, by norm_num⟩]; norm_num
  have h3 : Metric.hadamardResolvent (fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal)) 3 (2 / 3) =
      1 / 6 := by
    rw [Metric.hadamardResolvent_half_sq_real (by norm_num : (0 : ℝ) < 3)]; norm_num
  have h1 : Metric.hadamardResolvent (fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal)) 1 (2 / 3) =
      1 / 3 := by
    rw [Metric.hadamardResolvent_half_sq_real (by norm_num : (0 : ℝ) < 1)]; norm_num
  refine ⟨hp, hc, hl, h2, ?_, ?_, ?_⟩
  · rw [h2, hgeo, h3]
  · rw [h2, hgeo, h3]; norm_num
  · rw [h2, hgeo, h1]

end Lemma22Counterexample

/-! ### Part 1B. Omitted lower bound $k_n \ge k_{\min} > 0$ on proximal step sizes -/

section VanishingStepCounterexample

private lemma hadamardResolventOn_univ_half_sq_real {k : ℝ} (hk : 0 < k) (x : ℝ) :
    Metric.hadamardResolventOn univ (fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal)) k x = x / (1 + k) := by
  rw [Metric.hadamardResolventOn_def]
  have hadd : ((fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal)) + Metric.indicatorEnergy univ) =
      fun y : ℝ ↦ ((y ^ 2 / 2 : ℝ) : EReal) := by ext y; simp
  rw [hadd, Metric.hadamardResolvent_half_sq_real hk]

/-- **Counterexample to $\Delta$-convergence and Condition `(I)` strong convergence when
`k_n ≥ k_min > 0` is omitted.** On `ℝ` with `C = univ`, `f y = y² / 2`, `T 0 = id`, `α n = 1 / 2`,
0-indexed initial point `x₁ = 1` (so `multiStepProxSeq C f T α k x₁ 0 = 1`), and positive step
sizes `k n = 1 / ((n + 2)² - 1) → 0` (`n ≥ 0`), every stated hypothesis holds (including
`SatisfiesFamilyConditionIOn` for `augmentedFamily` at `k₀ = 1`), yet `multiStepProxSeq` equals
`(n + 2) / (2 * (n + 1))` for all `n ≥ 0` and converges to `1 / 2 ∉ {0} = 𝔽`. -/
theorem vanishing_step_counterexample_thm_3_2_and_3_5 :
    let C : Set ℝ := univ
    let f : ℝ → EReal := fun y ↦ ((y ^ 2 / 2 : ℝ) : EReal)
    let T : Fin 1 → ℝ → ℝ := fun _ ↦ id
    let lam : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
    let mu : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
    let ξ : Fin 1 → ℝ → ℝ := fun _ ↦ id
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let k : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 2) ^ 2 - 1)
    let x₁ : ℝ := 1
    C.Nonempty ∧ IsClosed C ∧ IsGeodesicallyConvex C ∧
      TauCeti.IsProper f ∧ TauCeti.GeodesicallyConvex 0 f ∧ LowerSemicontinuous f ∧
      (∀ i, MapsTo (T i) C C ∧ UniformContinuousOn (T i) C ∧
        IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) ∧
        Summable (lam i) ∧ Summable (mu i) ∧ HasLinearGrowthFrom 1 1 (ξ i)) ∧
      (∀ n, α n ∈ Ioc (1 / 4 : ℝ) (3 / 4) ∧ 0 < k n) ∧
      x₁ ∈ C ∧ commonSolutionSet C f T = {0} ∧
      SatisfiesFamilyConditionIOn C (augmentedFamily C f T 1) ∧
      (∀ n, multiStepProxSeq C f T α k x₁ n = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) ∧
      Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 (1 / 2 : ℝ)) ∧
      (¬ ∃ p ∈ commonSolutionSet C f T, DeltaConverges (multiStepProxSeq C f T α k x₁) p) ∧
      (¬ ∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p)) := by
  dsimp only
  obtain ⟨hfp, hfc, hfl⟩ := half_sq_real_props
  let f : ℝ → EReal := fun y ↦ ((y ^ 2 / 2 : ℝ) : EReal)
  let T : Fin 1 → ℝ → ℝ := fun _ ↦ id
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let k : ℕ → ℝ := fun n ↦ 1 / (((n : ℝ) + 2) ^ 2 - 1)
  have hk_pos (n : ℕ) : 0 < k n := by
    dsimp [k]; exact one_div_pos.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hsol : commonSolutionSet univ f T = {0} := by
    ext p; simp only [mem_commonSolutionSet_iff, mem_univ, Function.IsFixedPt, T, id_eq, true_and,
      forall_const, Metric.mem_minimizersOn_iff, f, EReal.coe_le_coe_iff, mem_singleton_iff]
    exact ⟨fun hp ↦ by nlinarith [hp.2 0, sq_nonneg p],
      fun hp ↦ ⟨EReal.coe_ne_top _, fun y ↦ by subst hp; nlinarith [sq_nonneg y]⟩⟩
  have haug_fix : (univ ∩ ⋂ o : Option (Fin 1),
      Function.fixedPoints (augmentedFamily univ f T 1 o)) = {0} := by
    rw [fixedPoints_augmentedFamily_eq_commonSolutionSet isClosed_univ isGeodesicallyConvex_univ
      hfp ⟨0, mem_univ 0, EReal.coe_ne_top _⟩ hfc hfl zero_lt_one, hsol]
  have hcondI : SatisfiesFamilyConditionIOn univ (augmentedFamily univ f T 1) := by
    refine satisfiesFamilyConditionIOn_of_exists_member (haug_fix ▸ singleton_nonempty 0)
      (g := fun t ↦ t / 2)
      (isConditionIGauge_iff.2 ⟨fun _ _ _ _ hab ↦ by linarith, by norm_num, fun _ ht ↦ by linarith⟩)
      ⟨none, fun x _ ↦ ?_⟩
    rw [haug_fix, infDist_singleton, augmentedFamily_none,
      hadamardResolventOn_univ_half_sq_real zero_lt_one, Real.dist_eq, Real.dist_eq, sub_zero]
    have hx : x - x / (1 + 1) = x / 2 := by ring
    rw [hx, abs_div]; norm_num
  have hseq (n : ℕ) :
      multiStepProxSeq univ f T α k 1 n = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
    induction n with
    | zero => simp [multiStepProxSeq_zero]
    | succ n ih =>
      rw [multiStepProxSeq_succ, multiStepProxStep_fin_one]
      have hid : (T 0)^[n + 1] = id := Function.iterate_id (n + 1)
      rw [hid, id_eq, TauCeti.catZeroGeodesic_self,
        hadamardResolventOn_univ_half_sq_real (hk_pos n), ih]
      dsimp [k]
      have h1 : (((n : ℝ) + 2) ^ 2 - 1) ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp [h1, h2, h3]; ring
  have hlim : Tendsto (multiStepProxSeq univ f T α k 1) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hlim' : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((1 / 2 : ℝ) + (1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [mul_zero, add_zero] at hlim'
    refine hlim'.congr fun n ↦ ?_
    rw [hseq n]; have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  refine ⟨⟨0, mem_univ 0⟩, isClosed_univ, isGeodesicallyConvex_univ, hfp, hfc, hfl, ?_, ?_,
    mem_univ 1, hsol, hcondI, hseq, hlim, ?_, ?_⟩
  · intro i
    refine ⟨mapsTo_id _, uniformContinuous_id.uniformContinuousOn, ?_, summable_zero,
      summable_zero, hasLinearGrowthFrom_iff.2 ⟨zero_lt_one, zero_lt_one, fun θ _ ↦ by simp⟩⟩
    exact (isTotalAsymptoticallyNonexpansiveOn_zero_id_of_dist_le (mapsTo_id _)
      fun _ _ _ _ ↦ le_rfl).isTotalAsymptoticallyQuasiNonexpansiveOn
        ⟨0, mem_fixedPointsOn_iff.2 ⟨mem_univ 0, rfl⟩⟩
  · exact fun n ↦ ⟨⟨by norm_num [α], by norm_num [α]⟩, hk_pos n⟩
  · rintro ⟨p, hp_mem, hpΔ⟩
    rw [hsol, mem_singleton_iff] at hp_mem; subst hp_mem
    have heq := (DeltaConverges.of_tendsto hlim).unique hpΔ
    norm_num at heq
  · rintro ⟨p, hp_mem, hp_lim⟩
    rw [hsol, mem_singleton_iff] at hp_mem; subst hp_mem
    have heq := tendsto_nhds_unique hlim hp_lim
    norm_num at heq

end VanishingStepCounterexample

/-! ### Part 1C. Total asymptotically quasi-nonexpansive polar-rotation counterexample -/

section QuasiNonexpansiveCounterexample

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def rSeq (n : ℕ) : ℝ := ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))

private lemma rSeq_zero : rSeq 0 = 1 := by norm_num [rSeq]

private lemma rSeq_gt_half (n : ℕ) : 1 / 2 < rSeq n := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [rSeq, div_lt_div_iff₀ zero_lt_two (by positivity)]; linarith

private lemma rSeq_le_one (n : ℕ) : rSeq n ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [rSeq, div_le_one (by positivity)]; linarith

private lemma rSeq_sub_succ (n : ℕ) :
    rSeq n - rSeq (n + 1) = 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [rSeq, Nat.cast_add, Nat.cast_one]; field_simp [h1, h2]; ring

private lemma rSeq_strictAnti : StrictAnti rSeq :=
  strictAnti_nat_of_succ_lt fun n ↦ sub_pos.1 (by rw [rSeq_sub_succ]; positivity)

private lemma rSeq_div_succ_eq (n : ℕ) :
    rSeq (n + 1) / rSeq n = 1 - 1 / ((n : ℝ) + 2) ^ 2 := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [rSeq, Nat.cast_add, Nat.cast_one]; field_simp [h1, h2]; ring

private lemma rSeq_ratio_bounds (n : ℕ) :
    3 / 4 ≤ rSeq (n + 1) / rSeq n ∧ rSeq (n + 1) / rSeq n < 1 := by
  rw [rSeq_div_succ_eq]
  have hsq : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
  have hpos : 0 < 1 / ((n : ℝ) + 2) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

private def δSeq (n : ℕ) : ℝ := Real.arccos (rSeq (n + 1) / rSeq n)

private lemma δSeq_bounds (n : ℕ) :
    0 < δSeq n ∧ δSeq n ≤ Real.pi / 3 ∧ Real.cos (δSeq n) = rSeq (n + 1) / rSeq n := by
  obtain ⟨hlow, hhigh⟩ := rSeq_ratio_bounds n
  have hpos : 0 < δSeq n := Real.arccos_pos.2 hhigh
  have hcos : Real.cos (δSeq n) = rSeq (n + 1) / rSeq n := Real.cos_arccos (by linarith) hhigh.le
  have hle : δSeq n ≤ Real.pi / 3 := by
    rw [δSeq, ← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi), Real.cos_pi_div_three]
    exact Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith, hhigh.le⟩ (by linarith)
  exact ⟨hpos, hle, hcos⟩

private def θSeq (n : ℕ) : ℝ :=
  (2 * (((n + 2) / 2 : ℕ) : ℝ) * Real.pi - 2 * δSeq n) / ((n : ℝ) + 1)

private lemma cos_mul_θSeq (n : ℕ) :
    Real.cos (((n + 1 : ℕ) : ℝ) * θSeq n) = 2 * (rSeq (n + 1) / rSeq n) ^ 2 - 1 := by
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul : ((n + 1 : ℕ) : ℝ) * θSeq n =
      -(2 * δSeq n) + (((n + 2) / 2 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [θSeq]; push_cast at hn1 ⊢; field_simp [hn1]; ring
  rw [hmul, Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_two_mul, (δSeq_bounds n).2.2]

private lemma θSeq_mem_Icc (n : ℕ) : θSeq n ∈ Icc (Real.pi / 2) (5 * Real.pi / 3) := by
  obtain ⟨hδ_pos, hδ_le, -⟩ := δSeq_bounds n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · dsimp [θSeq]; norm_num
    have hδ0_gt : Real.pi / 6 < δSeq 0 := by
      rw [δSeq, rSeq_div_succ_eq]
      push_cast; norm_num only
      rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 6) (by linarith),
        Real.cos_pi_div_six]
      refine Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
        ⟨by linarith [Real.sqrt_nonneg 3], ?_⟩ ?_
      · rw [div_le_iff₀ zero_lt_two]
        have : Real.sqrt 3 ≤ 2 := by
          rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      · have hsq : (3 / 4 : ℝ) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
          rw [div_pow (Real.sqrt 3), Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
    exact ⟨by linarith, by linarith⟩
  · have hk_ge_r : (n : ℝ) + 1 ≤ 2 * (((n + 2) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n + 1 ≤ 2 * ((n + 2) / 2) by omega)
    have hk_le_r : 2 * (((n + 2) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
      exact_mod_cast (show 2 * ((n + 2) / 2) ≤ n + 2 by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    rw [mem_Icc, θSeq, le_div_iff₀ hn1, div_le_iff₀ hn1]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma θSeq_le_three_pi_div_two {n : ℕ} (hn : 1 ≤ n) : θSeq n ≤ 3 * Real.pi / 2 := by
  obtain ⟨hδ_pos, -, -⟩ := δSeq_bounds n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk_le : 2 * (((n + 2) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
    exact_mod_cast (show 2 * ((n + 2) / 2) ≤ n + 2 by omega)
  have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [θSeq, div_le_iff₀ hn1]; nlinarith [Real.pi_pos]

private lemma tendsto_θSeq : Tendsto θSeq atTop (𝓝 Real.pi) := by
  have hlow_lim : Tendsto (fun n : ℕ ↦ Real.pi - 2 * Real.pi * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.pi - 2 * Real.pi * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  have hup_lim : Tendsto (fun n : ℕ ↦ Real.pi + Real.pi * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.pi + Real.pi * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  simp only [mul_zero, sub_zero, add_zero] at hlow_lim hup_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim (fun n ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨-, hδ_le, -⟩ := δSeq_bounds n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk_ge : (n : ℝ) + 1 ≤ 2 * (((n + 2) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n + 1 ≤ 2 * ((n + 2) / 2) by omega)
    rw [θSeq, show Real.pi - 2 * Real.pi * (1 / ((n : ℝ) + 1)) =
      (((n : ℝ) + 1) * Real.pi - 2 * Real.pi) / ((n : ℝ) + 1) by field_simp [hn1.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hn1.le
  · obtain ⟨hδ_pos, -, -⟩ := δSeq_bounds n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk_le : 2 * (((n + 2) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
      exact_mod_cast (show 2 * ((n + 2) / 2) ≤ n + 2 by omega)
    rw [θSeq, show Real.pi + Real.pi * (1 / ((n : ℝ) + 1)) =
      (((n : ℝ) + 2) * Real.pi) / ((n : ℝ) + 1) by field_simp [hn1.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hn1.le

private def interpSeg (k : ℕ) (r : ℝ) : ℝ :=
  ((r - rSeq (k + 1)) / (rSeq k - rSeq (k + 1))) * θSeq k +
    ((rSeq k - r) / (rSeq k - rSeq (k + 1))) * θSeq (k + 1)

private lemma interpSeg_left (k : ℕ) : interpSeg k (rSeq (k + 1)) = θSeq (k + 1) := by
  have hne : rSeq k - rSeq (k + 1) ≠ 0 := by rw [rSeq_sub_succ]; positivity
  simp [interpSeg, div_self hne]

private lemma interpSeg_right (k : ℕ) : interpSeg k (rSeq k) = θSeq k := by
  have hne : rSeq k - rSeq (k + 1) ≠ 0 := by rw [rSeq_sub_succ]; positivity
  simp [interpSeg, div_self hne]

private lemma interpSeg_mem_Icc {k : ℕ} {r a b : ℝ} (hr1 : rSeq (k + 1) ≤ r) (hr2 : r ≤ rSeq k)
    (hk : θSeq k ∈ Icc a b) (hk1 : θSeq (k + 1) ∈ Icc a b) : interpSeg k r ∈ Icc a b := by
  have hd : 0 < rSeq k - rSeq (k + 1) := by rw [rSeq_sub_succ]; positivity
  set w₁ := (r - rSeq (k + 1)) / (rSeq k - rSeq (k + 1))
  set w₂ := (rSeq k - r) / (rSeq k - rSeq (k + 1))
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.2 hr1) hd.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.2 hr2) hd.le
  have hsum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [← add_div, show r - rSeq (k + 1) + (rSeq k - r) = rSeq k - rSeq (k + 1) by ring,
      div_self hd.ne']
  rw [mem_Icc] at hk hk1 ⊢; change a ≤ w₁ * θSeq k + w₂ * θSeq (k + 1) ∧
    w₁ * θSeq k + w₂ * θSeq (k + 1) ≤ b
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hk.1 hw₁, mul_le_mul_of_nonneg_left hk1.1 hw₂,
      show w₁ * a + w₂ * a = a by rw [← add_mul, hsum, one_mul]],
    by linarith [mul_le_mul_of_nonneg_left hk.2 hw₁, mul_le_mul_of_nonneg_left hk1.2 hw₂,
      show w₁ * b + w₂ * b = b by rw [← add_mul, hsum, one_mul]]⟩

private lemma interpSeg_mem_Ioo {k : ℕ} {r a b : ℝ} (hr1 : rSeq (k + 1) ≤ r) (hr2 : r ≤ rSeq k)
    (hk : θSeq k ∈ Ioo a b) (hk1 : θSeq (k + 1) ∈ Ioo a b) : interpSeg k r ∈ Ioo a b := by
  have hd : 0 < rSeq k - rSeq (k + 1) := by rw [rSeq_sub_succ]; positivity
  set w₁ := (r - rSeq (k + 1)) / (rSeq k - rSeq (k + 1))
  set w₂ := (rSeq k - r) / (rSeq k - rSeq (k + 1))
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.2 hr1) hd.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.2 hr2) hd.le
  have hsum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [← add_div, show r - rSeq (k + 1) + (rSeq k - r) = rSeq k - rSeq (k + 1) by ring,
      div_self hd.ne']
  rw [mem_Ioo] at hk hk1 ⊢; change a < w₁ * θSeq k + w₂ * θSeq (k + 1) ∧
    w₁ * θSeq k + w₂ * θSeq (k + 1) < b
  rcases hw₁.eq_or_lt with h0 | hpos
  · have hw2 : w₂ = 1 := by linarith
    rw [← h0, hw2]; exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith [mul_lt_mul_of_pos_left hk.1 hpos,
        mul_le_mul_of_nonneg_left hk1.1.le hw₂,
        show w₁ * a + w₂ * a = a by rw [← add_mul, hsum, one_mul]],
      by linarith [mul_lt_mul_of_pos_left hk.2 hpos,
        mul_le_mul_of_nonneg_left hk1.2.le hw₂,
        show w₁ * b + w₂ * b = b by rw [← add_mul, hsum, one_mul]]⟩

private def idxOfRadius (r : ℝ) : ℕ := ⌊1 / (2 * r - 1) - 1⌋₊

private lemma idxOfRadius_eq_iff {r : ℝ} (hr_half : 1 / 2 < r) (hr_one : r ≤ 1) (k : ℕ) :
    idxOfRadius r = k ↔ r ∈ Ioc (rSeq (k + 1)) (rSeq k) := by
  have h2r : 0 < 2 * r - 1 := by linarith
  have harg_nonneg : 0 ≤ 1 / (2 * r - 1) - 1 := by rw [sub_nonneg, one_le_div h2r]; linarith
  rw [idxOfRadius, Nat.floor_eq_iff harg_nonneg, mem_Ioc]
  have hk1 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hk2 : (0 : ℝ) < 2 * (((k : ℝ) + 1) + 1) := by positivity
  have hleft : (k : ℝ) ≤ 1 / (2 * r - 1) - 1 ↔ r ≤ rSeq k := by
    rw [le_sub_iff_add_le, le_div_iff₀ h2r, rSeq, le_div_iff₀ hk1]
    constructor <;> intro h <;> nlinarith
  have hright : 1 / (2 * r - 1) - 1 < (k : ℝ) + 1 ↔ rSeq (k + 1) < r := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2r, rSeq, Nat.cast_add, Nat.cast_one, div_lt_iff₀ hk2]
    constructor <;> intro h <;> nlinarith
  rw [hleft, hright, and_comm]

private def θFun (r : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else if r ≤ 1 / 2 then 2 * Real.pi * r
  else if r ≤ 1 then interpSeg (idxOfRadius r) r
  else θSeq 0

private lemma θFun_of_nonpos {r : ℝ} (hr : r ≤ 0) : θFun r = 0 := by
  unfold θFun; split_ifs; rfl

private lemma θFun_of_Ioc_half {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    θFun r = 2 * Real.pi * r := by
  unfold θFun; split_ifs <;> linarith

private lemma θFun_of_Ioc_one {r : ℝ} (hrhalf : 1 / 2 < r) (hr1 : r ≤ 1) :
    θFun r = interpSeg (idxOfRadius r) r := by
  unfold θFun; split_ifs <;> linarith

private lemma θFun_of_gt_one {r : ℝ} (hr1 : 1 < r) : θFun r = θSeq 0 := by
  unfold θFun; split_ifs <;> linarith

private lemma θFun_rSeq (n : ℕ) : θFun (rSeq n) = θSeq n := by
  have hhalf : 1 / 2 < rSeq n := rSeq_gt_half n
  have hone : rSeq n ≤ 1 := rSeq_le_one n
  rw [θFun_of_Ioc_one hhalf hone,
    (idxOfRadius_eq_iff hhalf hone n).2 ⟨rSeq_strictAnti (Nat.lt_succ_self n), le_rfl⟩,
    interpSeg_right]

private lemma θFun_bounds_Ioc {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < θFun r ∧ θFun r ≤ 5 * Real.pi / 3 ∧ 1 / 2 * r ^ 2 ≤ 1 - Real.cos (θFun r) := by
  have hpi := Real.pi_pos
  by_cases hhalf : r ≤ 1 / 2
  · rw [θFun_of_Ioc_half hr0 hhalf]
    refine ⟨by positivity, by nlinarith, ?_⟩
    by_cases hq : r ≤ 1 / 4
    · have hsin_ge : 2 * r ≤ Real.sin (Real.pi * r) := by
        have hm := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * r) (by nlinarith)
        rwa [show 2 / Real.pi * (Real.pi * r) = 2 * r by field_simp [hpi.ne']] at hm
      have hcos_id : 1 - Real.cos (2 * Real.pi * r) = 2 * Real.sin (Real.pi * r) ^ 2 := by
        have h2 := Real.cos_two_mul (Real.pi * r)
        have hcs := Real.cos_sq_add_sin_sq (Real.pi * r)
        rw [show 2 * (Real.pi * r) = 2 * Real.pi * r by ring] at h2; linarith
      rw [hcos_id]; nlinarith
    · push Not at hq
      have hcos_nonpos : Real.cos (2 * Real.pi * r) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
      nlinarith
  · push Not at hhalf
    set k := idxOfRadius r
    have hmem : r ∈ Ioc (rSeq (k + 1)) (rSeq k) := (idxOfRadius_eq_iff hhalf hr1 k).1 rfl
    have hθ : θFun r = interpSeg k r := θFun_of_Ioc_one hhalf hr1
    have hIcc := interpSeg_mem_Icc hmem.1.le hmem.2 (θSeq_mem_Icc k) (θSeq_mem_Icc (k + 1))
    rw [← hθ, mem_Icc] at hIcc
    refine ⟨by linarith, hIcc.2, ?_⟩
    have hcos_le : Real.cos (θFun r) ≤ 1 / 2 := by
      by_cases h32 : θFun r ≤ 3 * Real.pi / 2
      · exact (Real.cos_nonpos_of_pi_div_two_le_of_le hIcc.1 (by linarith)).trans (by norm_num)
      · push Not at h32
        have hrev : Real.cos (θFun r) = Real.cos (2 * Real.pi - θFun r) := by
          rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg]
        rw [hrev, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    nlinarith [sq_nonneg (1 - r)]

private lemma continuous_θFun : Continuous θFun := by
  rw [continuous_iff_continuousAt]; intro r₀
  have hcont_seg (m : ℕ) : Continuous (interpSeg m) := by unfold interpSeg; fun_prop
  have hcont_lin : Continuous (fun r : ℝ ↦ 2 * Real.pi * r) := by fun_prop
  rcases lt_trichotomy r₀ 0 with hr_neg | rfl | hr_pos
  · exact continuousAt_const.congr (eventually_of_mem (Iio_mem_nhds hr_neg) fun r hr ↦
      (θFun_of_nonpos (le_of_lt hr)).symm)
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, θFun_of_nonpos le_rfl]
      exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦
        (θFun_of_nonpos (le_of_lt hr)).symm)
    · rw [ContinuousWithinAt, θFun_of_nonpos le_rfl]
      have hlin : Tendsto (fun r : ℝ ↦ 2 * Real.pi * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds
      refine hlin.congr' ?_
      filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with r ⟨hr_gt, hr_lt⟩
      exact (θFun_of_Ioc_half hr_gt (le_of_lt hr_lt)).symm
  · rcases lt_trichotomy r₀ (1 / 2) with hlt_half | rfl | hgt_half
    · refine hcont_lin.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hr_pos hlt_half] with r hr
      exact (θFun_of_Ioc_half hr.1 hr.2.le).symm
    · rw [continuousAt_iff_continuous_left'_right']
      have hval : θFun (1 / 2) = Real.pi := by
        rw [θFun_of_Ioc_half (by norm_num) le_rfl]; ring
      refine ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, hval]
        have hlin0 : Tendsto (fun r : ℝ ↦ 2 * Real.pi * r) (𝓝[<] (1 / 2))
            (𝓝 (2 * Real.pi * (1 / 2))) :=
          (hcont_lin.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds
        have hlin : Tendsto (fun r : ℝ ↦ 2 * Real.pi * r) (𝓝[<] (1 / 2)) (𝓝 Real.pi) := by
          rwa [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring] at hlin0
        refine hlin.congr' ?_
        filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
          with r ⟨hr_lt, hr_gt⟩
        exact (θFun_of_Ioc_half hr_gt (le_of_lt hr_lt)).symm
      · rw [ContinuousWithinAt, hval, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 tendsto_θSeq) ε hε
        refine ⟨rSeq N - 1 / 2, sub_pos.2 (rSeq_gt_half N), fun r hr_gt hr_dist ↦ ?_⟩
        rw [mem_Ioi] at hr_gt
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr_gt)] at hr_dist
        have hr_lt_N : r < rSeq N := by linarith
        have hr_le1 : r ≤ 1 := hr_lt_N.le.trans (rSeq_le_one N)
        set k := idxOfRadius r
        have hk_mem : r ∈ Ioc (rSeq (k + 1)) (rSeq k) := (idxOfRadius_eq_iff hr_gt hr_le1 k).1 rfl
        have hk_ge_N : N ≤ k := by
          by_contra! hlt
          linarith [rSeq_strictAnti.antitone (Nat.succ_le_of_lt hlt), hk_mem.1]
        have h1 := hN k hk_ge_N
        have h2 := hN (k + 1) (Nat.le_succ_of_le hk_ge_N)
        rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
        have hIoo := interpSeg_mem_Ioo (a := Real.pi - ε) (b := Real.pi + ε) hk_mem.1.le hk_mem.2
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        rw [θFun_of_Ioc_one hr_gt hr_le1]
        exact ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩
    · rcases lt_trichotomy r₀ 1 with hlt1 | rfl | hgt1
      · set k := idxOfRadius r₀
        have hk_mem : r₀ ∈ Ioc (rSeq (k + 1)) (rSeq k) :=
          (idxOfRadius_eq_iff hgt_half hlt1.le k).1 rfl
        rcases hk_mem.2.eq_or_lt with hr_eq | hr_lt
        · obtain ⟨m, hm⟩ : ∃ m, k = m + 1 :=
            Nat.exists_eq_succ_of_ne_zero fun hk0 ↦ by rw [hk0, rSeq_zero] at hr_eq; linarith
          rw [hr_eq, hm, continuousAt_iff_continuous_left'_right']
          refine ⟨?_, ?_⟩
          · rw [ContinuousWithinAt, θFun_rSeq, ← interpSeg_right (m + 1)]
            refine ((hcont_seg (m + 1)).tendsto _).mono_left nhdsWithin_le_nhds |>.congr' ?_
            filter_upwards [inter_mem_nhdsWithin _
              (Ioi_mem_nhds (rSeq_strictAnti (Nat.lt_succ_self (m + 1))))] with r ⟨hr_lt', hr_gt⟩
            rw [mem_Iio] at hr_lt'; rw [mem_Ioi] at hr_gt
            have hhalf' : 1 / 2 < r := (rSeq_gt_half (m + 2)).trans hr_gt
            have hone' : r ≤ 1 := hr_lt'.le.trans (rSeq_le_one (m + 1))
            rw [θFun_of_Ioc_one hhalf' hone',
              (idxOfRadius_eq_iff hhalf' hone' (m + 1)).2 ⟨hr_gt, hr_lt'.le⟩]
          · rw [ContinuousWithinAt, θFun_rSeq, ← interpSeg_left m]
            refine ((hcont_seg m).tendsto _).mono_left nhdsWithin_le_nhds |>.congr' ?_
            filter_upwards [inter_mem_nhdsWithin _
              (Iio_mem_nhds (rSeq_strictAnti (Nat.lt_succ_self m)))] with r ⟨hr_gt, hr_lt'⟩
            rw [mem_Ioi] at hr_gt; rw [mem_Iio] at hr_lt'
            have hhalf' : 1 / 2 < r := (rSeq_gt_half (m + 1)).trans hr_gt
            have hone' : r ≤ 1 := hr_lt'.le.trans (rSeq_le_one m)
            rw [θFun_of_Ioc_one hhalf' hone',
              (idxOfRadius_eq_iff hhalf' hone' m).2 ⟨hr_gt, hr_lt'.le⟩]
        · refine (hcont_seg k).continuousAt.congr ?_
          filter_upwards [Ioo_mem_nhds hk_mem.1 hr_lt] with r hr
          have hhalf' : 1 / 2 < r := (rSeq_gt_half (k + 1)).trans hr.1
          have hone' : r ≤ 1 := hr.2.le.trans (rSeq_le_one k)
          rw [θFun_of_Ioc_one hhalf' hone',
            (idxOfRadius_eq_iff hhalf' hone' k).2 ⟨hr.1, hr.2.le⟩]
      · rw [continuousAt_iff_continuous_left'_right']
        have hval : θFun 1 = θSeq 0 := by rw [← rSeq_zero, θFun_rSeq]
        refine ⟨?_, ?_⟩
        · rw [ContinuousWithinAt, hval, ← rSeq_zero, ← interpSeg_right 0, rSeq_zero]
          refine ((hcont_seg 0).tendsto 1).mono_left nhdsWithin_le_nhds |>.congr' ?_
          filter_upwards [inter_mem_nhdsWithin _
            (Ioi_mem_nhds (by rw [← rSeq_zero]; exact rSeq_strictAnti zero_lt_one))]
            with r ⟨hr_lt', hr_gt⟩
          rw [mem_Iio] at hr_lt'; rw [mem_Ioi] at hr_gt
          have hhalf' : 1 / 2 < r := (rSeq_gt_half 1).trans hr_gt
          rw [θFun_of_Ioc_one hhalf' hr_lt'.le,
            (idxOfRadius_eq_iff hhalf' hr_lt'.le 0).2 ⟨hr_gt, rSeq_zero.symm ▸ hr_lt'.le⟩]
        · rw [ContinuousWithinAt, hval]
          exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦
            (θFun_of_gt_one hr).symm)
      · exact continuousAt_const.congr (eventually_of_mem (Ioi_mem_nhds hgt1) fun r hr ↦
          (θFun_of_gt_one hr).symm)

private def rot2D (φ : ℝ) (x : E₂) : E₂ :=
  WithLp.toLp 2 ![Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1]

private lemma rot2D_zero (x : E₂) : rot2D 0 x = x := by
  ext i; fin_cases i <;> simp [rot2D]

private lemma rot2D_add (φ₁ φ₂ : ℝ) (x : E₂) : rot2D φ₁ (rot2D φ₂ x) = rot2D (φ₁ + φ₂) x := by
  ext i; fin_cases i <;> simp [rot2D, Real.cos_add, Real.sin_add] <;> ring

private lemma norm_rot2D (φ : ℝ) (x : E₂) : ‖rot2D φ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rot2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq φ

private lemma norm_sub_rot2D_sq (φ : ℝ) (x : E₂) :
    ‖x - rot2D φ x‖ ^ 2 = 2 * (1 - Real.cos φ) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, rot2D, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq φ

private lemma norm_midpoint_rot2D_sq (φ : ℝ) (x : E₂) :
    ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • rot2D φ x‖ ^ 2 = ((1 + Real.cos φ) / 2) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot2D, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  linear_combination ((x 0 ^ 2 + x 1 ^ 2) / 4) * Real.cos_sq_add_sin_sq φ

private def polarRotMap (x : E₂) : E₂ := rot2D (θFun ‖x‖) x

private lemma norm_polarRotMap (x : E₂) : ‖polarRotMap x‖ = ‖x‖ := norm_rot2D _ x

private lemma iterate_polarRotMap (k : ℕ) (x : E₂) :
    polarRotMap^[k] x = rot2D ((k : ℝ) * θFun ‖x‖) x := by
  induction k with
  | zero => simp [rot2D_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, polarRotMap, norm_rot2D, rot2D_add, Nat.cast_add,
      Nat.cast_one]
    congr 1; ring

private lemma continuous_polarRotMap : Continuous polarRotMap := by
  rw [continuous_iff_continuousAt]; intro x
  have hcθ : Continuous (fun y : E₂ ↦ θFun ‖y‖) := continuous_θFun.comp continuous_norm
  have hc0 : Continuous (fun y : E₂ ↦ y 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun y : E₂ ↦ y 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hcomp0 : Continuous (fun y : E₂ ↦ Real.cos (θFun ‖y‖) * y 0 - Real.sin (θFun ‖y‖) * y 1) :=
    ((Real.continuous_cos.comp hcθ).mul hc0).sub ((Real.continuous_sin.comp hcθ).mul hc1)
  have hcomp1 : Continuous (fun y : E₂ ↦ Real.sin (θFun ‖y‖) * y 0 + Real.cos (θFun ‖y‖) * y 1) :=
    ((Real.continuous_sin.comp hcθ).mul hc0).add ((Real.continuous_cos.comp hcθ).mul hc1)
  have hpi : Continuous (fun y : E₂ ↦
      ![Real.cos (θFun ‖y‖) * y 0 - Real.sin (θFun ‖y‖) * y 1,
        Real.sin (θFun ‖y‖) * y 0 + Real.cos (θFun ‖y‖) * y 1]) :=
    continuous_pi fun i ↦ by fin_cases i <;> simpa using ‹_›
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi).continuousAt

/-- **Simultaneous counterexample under `IsTotalAsymptoticallyQuasiNonexpansiveOn`.** On the
compact closed unit ball `C = closedBall 0 1` of `EuclideanSpace ℝ (Fin 2)` with `f ≡ 0`, constant
step `k n = 1`, `α n = 1 / 2`, and the uniformly continuous polar rotation `T 0`, every hypothesis
under `IsTotalAsymptoticallyQuasiNonexpansiveOn` (including `(C1)`, `(C2)`, and Condition `(I)`)
holds, yet `dist (T 0 (x n)) (x n) ↛ 0`, `x` does not `Δ`-converge to any point of `𝔽 = {0}`, and
`x` does not converge strongly to any point of `𝔽 = {0}`. -/
theorem quasi_nonexpansive_counterexample_lem_3_1_iii_thm_3_2_and_3_5 :
    ∃ (T : Fin 1 → E₂ → E₂) (x₁ : E₂),
      let C : Set E₂ := closedBall (0 : E₂) 1
      let f : E₂ → EReal := fun _ ↦ 0
      let lam : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
      let mu : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
      let ξ : Fin 1 → ℝ → ℝ := fun _ ↦ id
      let α : ℕ → ℝ := fun _ ↦ 1 / 2
      let k : ℕ → ℝ := fun _ ↦ 1
      C.Nonempty ∧ IsClosed C ∧ IsGeodesicallyConvex C ∧ IsCompact C ∧
        TauCeti.IsProper f ∧ TauCeti.GeodesicallyConvex 0 f ∧ LowerSemicontinuous f ∧
        (∀ i, MapsTo (T i) C C ∧ UniformContinuousOn (T i) C ∧
          IsTotalAsymptoticallyQuasiNonexpansiveOn C (lam i) (mu i) (ξ i) (T i) ∧
          Summable (lam i) ∧ Summable (mu i) ∧ HasLinearGrowthFrom 1 1 (ξ i)) ∧
        (∀ n, α n ∈ Ioc (1 / 4 : ℝ) (3 / 4) ∧ 1 ≤ k n) ∧
        x₁ ∈ C ∧ commonSolutionSet C f T = {0} ∧
        SatisfiesFamilyConditionIOn C (augmentedFamily C f T 1) ∧
        (¬ Tendsto (fun n ↦ dist (T 0 (multiStepProxSeq C f T α k x₁ n))
            (multiStepProxSeq C f T α k x₁ n)) atTop (𝓝 0)) ∧
        (¬ ∃ p ∈ commonSolutionSet C f T, DeltaConverges (multiStepProxSeq C f T α k x₁) p) ∧
        (¬ ∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p)) := by
  let C : Set E₂ := closedBall (0 : E₂) 1
  let f : E₂ → EReal := fun _ ↦ 0
  let T : Fin 1 → E₂ → E₂ := fun _ ↦ polarRotMap
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let k : ℕ → ℝ := fun _ ↦ 1
  let x₁ : E₂ := WithLp.toLp 2 ![1, 0]
  refine ⟨T, x₁, ?_⟩
  change C.Nonempty ∧ IsClosed C ∧ IsGeodesicallyConvex C ∧ IsCompact C ∧
    TauCeti.IsProper f ∧ TauCeti.GeodesicallyConvex 0 f ∧ LowerSemicontinuous f ∧
    (∀ i, MapsTo (T i) C C ∧ UniformContinuousOn (T i) C ∧
      IsTotalAsymptoticallyQuasiNonexpansiveOn C (fun _ ↦ 0) (fun _ ↦ 0) id (T i) ∧
      Summable (fun _ : ℕ ↦ (0 : ℝ)) ∧ Summable (fun _ : ℕ ↦ (0 : ℝ)) ∧
      HasLinearGrowthFrom 1 1 id) ∧
    (∀ n, α n ∈ Ioc (1 / 4 : ℝ) (3 / 4) ∧ 1 ≤ k n) ∧
    x₁ ∈ C ∧ commonSolutionSet C f T = {0} ∧
    SatisfiesFamilyConditionIOn C (augmentedFamily C f T 1) ∧
    (¬ Tendsto (fun n ↦ dist (T 0 (multiStepProxSeq C f T α k x₁ n))
        (multiStepProxSeq C f T α k x₁ n)) atTop (𝓝 0)) ∧
    (¬ ∃ p ∈ commonSolutionSet C f T, DeltaConverges (multiStepProxSeq C f T α k x₁) p) ∧
    (¬ ∃ p ∈ commonSolutionSet C f T, Tendsto (multiStepProxSeq C f T α k x₁) atTop (𝓝 p))
  have hCcl : IsClosed C := isClosed_closedBall
  have hCconv : IsGeodesicallyConvex C := isGeodesicallyConvex_closedBall 0 1
  have hCcpt : IsCompact C := isCompact_closedBall 0 1
  have hfp : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
  have hfc : TauCeti.GeodesicallyConvex 0 f := by
    refine (TauCeti.convexAlongGeodesics_def.2 fun _ _ _ _ γ hγ ↦ ?_).geodesicallyConvex
    rw [hγ.convexAlong_iff]; intro t _; simp [f]
  have hfl : LowerSemicontinuous f := continuous_const.lowerSemicontinuous
  have hmaps : MapsTo polarRotMap C C := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢; rwa [norm_polarRotMap]
  have hfix : fixedPointsOn C polarRotMap = {0} := by
    ext x; rw [mem_fixedPointsOn_iff, Function.IsFixedPt, mem_singleton_iff]
    constructor
    · rintro ⟨hxC, hfx⟩
      rw [mem_closedBall_zero_iff] at hxC
      by_contra hx0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      obtain ⟨-, -, hcos⟩ := θFun_bounds_Ioc hx_pos hxC
      have hsq : ‖x - polarRotMap x‖ ^ 2 = 2 * (1 - Real.cos (θFun ‖x‖)) * ‖x‖ ^ 2 :=
        norm_sub_rot2D_sq _ x
      rw [hfx, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
      nlinarith [sq_pos_of_pos hx_pos]
    · rintro rfl
      exact ⟨mem_closedBall_zero_iff.2 (by simp),
        by simp [polarRotMap, θFun_of_nonpos le_rfl, rot2D_zero]⟩
  have hmin_C : Metric.minimizersOn C f = C := by
    ext x; simp [Metric.mem_minimizersOn_iff, f]
  have hsol : commonSolutionSet C f T = {0} := by
    rw [commonSolutionSet_eq_iInter_fixedPointsOn, hmin_C]
    ext x; simp only [T, hfix, mem_inter_iff, mem_iInter, mem_singleton_iff, forall_const]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ mem_closedBall_zero_iff.2 (by simp)⟩⟩
  have hres_id {x : E₂} (hx : x ∈ C) : Metric.hadamardResolventOn C f 1 x = x := by
    symm
    refine Metric.eq_hadamardResolventOn_of_isMinOn hCcl hCconv hfp
      ⟨0, mem_closedBall_zero_iff.2 (by simp), EReal.coe_ne_top 0⟩ hfc hfl zero_lt_one hx ?_
    intro y _; simp only [f, zero_add, dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero]
    exact EReal.coe_nonneg.2 (by positivity)
  have haug_fix : (C ∩ ⋂ o : Option (Fin 1),
      Function.fixedPoints (augmentedFamily C f T 1 o)) = {0} := by
    rw [fixedPoints_augmentedFamily_eq_commonSolutionSet hCcl hCconv hfp
      ⟨0, mem_closedBall_zero_iff.2 (by simp), EReal.coe_ne_top 0⟩ hfc hfl zero_lt_one, hsol]
  have hcondI : SatisfiesFamilyConditionIOn C (augmentedFamily C f T 1) := by
    refine satisfiesFamilyConditionIOn_of_exists_member (haug_fix ▸ singleton_nonempty 0)
      (g := fun t ↦ max t 0 ^ 2)
      (isConditionIGauge_iff.2 ⟨fun a ha b hb hab ↦ by
          rw [mem_Ici] at ha hb; dsimp only
          rw [max_eq_left ha, max_eq_left hb]; exact pow_le_pow_left₀ ha hab 2,
        by simp, fun t ht ↦ by rw [max_eq_left ht.le]; exact sq_pos_of_pos ht⟩)
      ⟨some 0, fun x hxC ↦ ?_⟩
    rw [haug_fix, infDist_singleton, augmentedFamily_some, dist_zero_right,
      max_eq_left (norm_nonneg x), dist_eq_norm]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [mem_closedBall_zero_iff] at hxC
      obtain ⟨-, -, hcos⟩ := θFun_bounds_Ioc (norm_pos_iff.2 hx0) hxC
      have hsq : (‖x‖ ^ 2) ^ 2 ≤ ‖x - polarRotMap x‖ ^ 2 := by
        rw [polarRotMap, norm_sub_rot2D_sq]
        nlinarith [sq_nonneg ‖x‖]
      exact (pow_le_pow_iff_left₀ (sq_nonneg ‖x‖) (norm_nonneg _) two_ne_zero).1 hsq
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x₁]
  have hx₁_mem : x₁ ∈ C := mem_closedBall_zero_iff.2 hx₁_norm.le
  have hnorm_seq (n : ℕ) : ‖multiStepProxSeq C f T α k x₁ n‖ = rSeq n := by
    induction n with
    | zero => rw [multiStepProxSeq_zero, hx₁_norm, rSeq_zero]
    | succ n ih =>
      set xn := multiStepProxSeq C f T α k x₁ n
      have hxn_mem : xn ∈ C := mem_closedBall_zero_iff.2 (ih.trans_le (rSeq_le_one n))
      rw [multiStepProxSeq_succ, multiStepProxStep_fin_one]
      change ‖TauCeti.catZeroGeodesic (Metric.hadamardResolventOn C f 1 xn)
        (polarRotMap^[n + 1] (Metric.hadamardResolventOn C f 1 xn)) (1 / 2)‖ = rSeq (n + 1)
      rw [hres_id hxn_mem, iterate_polarRotMap, ih, θFun_rSeq,
        ← (TauCeti.isGeodesicSegment_lineMap xn
          (rot2D (((n + 1 : ℕ) : ℝ) * θSeq n) xn)).eq_catZeroGeodesic ⟨by norm_num, by norm_num⟩,
        AffineMap.lineMap_apply_module, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have hr_pos : 0 < rSeq (n + 1) := (by norm_num : (0 : ℝ) < 1 / 2).trans (rSeq_gt_half (n + 1))
      have hrn_pos : 0 < rSeq n := (by norm_num : (0 : ℝ) < 1 / 2).trans (rSeq_gt_half n)
      rw [← sq_eq_sq₀ (norm_nonneg _) hr_pos.le, norm_midpoint_rot2D_sq, cos_mul_θSeq, ih]
      field_simp [hrn_pos.ne']; ring
  refine ⟨⟨0, mem_closedBall_zero_iff.2 (by simp)⟩, hCcl, hCconv, hCcpt, hfp, hfc, hfl, ?_,
    fun _ ↦ ⟨⟨by norm_num [α], by norm_num [α]⟩, le_rfl⟩, hx₁_mem, hsol, hcondI, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hmaps, hCcpt.uniformContinuousOn_of_continuous continuous_polarRotMap.continuousOn, ?_,
      summable_zero, summable_zero,
      hasLinearGrowthFrom_iff.2 ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ by simp⟩⟩
    refine isTotalAsymptoticallyQuasiNonexpansiveOn_iff.2
      ⟨hfix ▸ singleton_nonempty 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, tendsto_const_nhds,
        tendsto_const_nhds, strictMono_id.strictMonoOn _, continuous_id.continuousOn, rfl,
        fun x _ p hp n ↦ ?_⟩
    rw [hfix, mem_singleton_iff] at hp; subst hp
    simp only [T, iterate_polarRotMap, dist_zero_right, norm_rot2D]; linarith
  · intro hdisp
    have hdisp_sq : Tendsto (fun n ↦ dist (T 0 (multiStepProxSeq C f T α k x₁ n))
        (multiStepProxSeq C f T α k x₁ n) ^ 2) atTop (𝓝 0) := by
      simpa using hdisp.pow 2
    have hge_half : ∀ᶠ n in atTop,
        (1 / 2 : ℝ) ≤ dist (T 0 (multiStepProxSeq C f T α k x₁ n))
          (multiStepProxSeq C f T α k x₁ n) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      set xn := multiStepProxSeq C f T α k x₁ n
      rw [dist_comm, dist_eq_norm]
      change (1 / 2 : ℝ) ≤ ‖xn - polarRotMap xn‖ ^ 2
      rw [polarRotMap, norm_sub_rot2D_sq, hnorm_seq n, θFun_rSeq]
      have hcos_nonpos : Real.cos (θSeq n) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (θSeq_mem_Icc n).1
          (by linarith [θSeq_le_three_pi_div_two hn])
      have hr_ge : (1 / 2 : ℝ) ≤ rSeq n := (rSeq_gt_half n).le
      nlinarith
    have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hdisp_sq hge_half
    norm_num at hle
  · rintro ⟨p, hp_mem, hpΔ⟩
    rw [hsol, mem_singleton_iff] at hp_mem; subst hp_mem
    have hseq_mem (n : ℕ) : multiStepProxSeq C f T α k x₁ n ∈ C :=
      mem_closedBall_zero_iff.2 ((hnorm_seq n).trans_le (rSeq_le_one n))
    obtain ⟨w, -, φ, hφ, hw_lim⟩ := hCcpt.isSeqCompact hseq_mem
    have hw_norm_lim : Tendsto (fun n ↦ ‖multiStepProxSeq C f T α k x₁ (φ n)‖) atTop (𝓝 ‖w‖) :=
      hw_lim.norm
    have hw_ge : (1 / 2 : ℝ) ≤ ‖w‖ :=
      ge_of_tendsto' hw_norm_lim fun n ↦ by rw [hnorm_seq]; exact (rSeq_gt_half _).le
    have hΔ_sub : DeltaConverges (multiStepProxSeq C f T α k x₁ ∘ φ) 0 :=
      deltaConverges_iff.2 ⟨(deltaConverges_iff.1 hpΔ).1.subset (range_comp_subset_range _ _),
        fun ψ hψ ↦ (deltaConverges_iff.1 hpΔ).2 (φ ∘ ψ) (hφ.comp hψ)⟩
    have hw0 : w = 0 := (DeltaConverges.of_tendsto hw_lim).unique hΔ_sub
    rw [hw0, norm_zero] at hw_ge
    norm_num at hw_ge
  · rintro ⟨p, hp_mem, hp_lim⟩
    rw [hsol, mem_singleton_iff] at hp_mem; subst hp_mem
    have hnorm_lim : Tendsto (fun n ↦ ‖multiStepProxSeq C f T α k x₁ n‖) atTop (𝓝 ‖(0 : E₂)‖) :=
      hp_lim.norm
    rw [norm_zero] at hnorm_lim
    have hge : (1 / 2 : ℝ) ≤ 0 :=
      ge_of_tendsto' hnorm_lim fun n ↦ by rw [hnorm_seq]; exact (rSeq_gt_half n).le
    norm_num at hge

end QuasiNonexpansiveCounterexample

end Papers.arxiv_1802_09717

end

end
