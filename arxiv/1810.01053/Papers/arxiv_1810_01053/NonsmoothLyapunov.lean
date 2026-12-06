module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Cong Fang, Wotao Yin, Zhouchen
   Lin, "Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters",
   arXiv:1810.01053 (updated 2020-08-18), https://arxiv.org/abs/1810.01053. Original paper
   copyright (c) 2018-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01053.NonsmoothOuter

/-!
# Outer Lyapunov Potential, Counterexamples, and Repaired Step Bound for APM

Formalizes the outer Lyapunov potential `ℓ_k` for the nonsmooth accelerated penalty method,
counterexamples to both the un-doubled subgradient-Lipschitz constant and the uncoupled inner
warm-start, and the sharp single-outer-step Lyapunov recursion along coupled subgradient-sliding
trajectories from `APM.tex` (Huan Li, Cong Fang, Wotao Yin, and Zhouchen Lin, *Decentralized
Accelerated Gradient Methods With Increasing Penalty Parameters*, arXiv:1810.01053).

## Main declarations

- **Outer Lyapunov potential**:
  `apmLyapunov` (`apmLyapunov_def`, `apmLyapunov_zero`, `apmLyapunov_succ`).
- **Counterexamples**:
  `apmLyapunov_lemma11_counterexample`, `apmLyapunov_raw_warmstart_counterexample`.
- **Repaired single-outer-step Lyapunov recursion**:
  `apmLyapunov_step_le`.

## Source correspondence

Read against `APM.tex`:
- Lemma 11 (Eqs. `(27)`, `(28)`, `(30)`, lines 1296–1312 and 1360–1434) and initial potential
  `ℓ_0` (Theorem 3 proof, line 1446):
  `apmLyapunov`, `apmLyapunov_lemma11_counterexample`, `apmLyapunov_raw_warmstart_counterexample`,
  `apmLyapunov_step_le`.

## Formalization notes

1. In Lemma 11 (Eq. `(28)`, lines 1310 and 1366–1415), applying the un-doubled
   subgradient-Lipschitz inequality yields `m M^2 η_k / (2 θ_k)` instead of the sharp
   additive term `2 m M^2 η_k / θ_k`, witnessed by `apmLyapunov_lemma11_counterexample` (at
   `k = 0, T_0 = 1`, where coupled and uncoupled warm-starts coincide) and repaired by
   `apmLyapunov_step_le`.
2. In Algorithm 2 (line 801) versus the proof of Lemma 11 (line 1430, step `\overset{e}{=}`),
   equating `‖z^{k,T_k} - (1 - θ_k) x^k - θ_k x^*‖_F^2` with `θ_k^2 ‖v^{k+1,0} - x^*‖_F^2`
   requires the local sliding anchor warm-start `v^{k+1,0} = v^{k,T_k}`
   (`z^{k+1,0} = (1 - θ_{k+1}) x^{k+1} + θ_{k+1} v^{k,T_k}`); under the uncoupled warm-start
   `z^{k+1,0} = z^{k,T_k}`, the recursion fails even when
   `β₀ = \max(M, L) / \sqrt{1 - σ₂(W)}`, witnessed by `apmLyapunov_raw_warmstart_counterexample`.
-/

public section

noncomputable section

open Filter Optimization Set Topology
open scoped NNReal Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

private lemma frobenius_inner_smul_left' {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪c • x, y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, inner_smul_left, conj_trivial, matrixPiLpEquiv_inner]

private lemma frobenius_inner_smul_right' {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪x, c • y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, inner_smul_right, matrixPiLpEquiv_inner]

/-! ### 1. Outer Lyapunov Potential -/

/-- Outer Lyapunov potential `ℓ_k` for the nonsmooth accelerated penalty method. -/
def apmLyapunov {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (L M β₀ σ₂ : ℝ) (θ ϑ : ℕ → ℝ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ) : ℕ → ℝ
  | 0 =>
      (1 / (2 * β₀)) * ‖lamStar‖ ^ 2 +
        ((L + β₀) / 2) * ‖x 0 - xStar‖ ^ 2 +
        (M / (2 * Real.sqrt (1 - σ₂))) * ‖x 0 - xStar‖ ^ 2
  | k + 1 =>
      nonsmoothLagGap f h W xStar lamStar (x (k + 1)) / θ k +
        (1 / (2 * β₀)) * ‖(β₀ / ϑ k) • (gossipSqrt W * x (k + 1)) - lamStar‖ ^ 2 +
        (L * θ (k + 1) / 2 + β₀ / 2) * ‖apmAnchor θ x (k + 1) - xStar‖ ^ 2 +
        (M / (2 * Real.sqrt (1 - σ₂))) * ‖apmAuxV θ x z (k + 1) 0 - xStar‖ ^ 2

theorem apmLyapunov_def {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (L M β₀ σ₂ : ℝ) (θ ϑ : ℕ → ℝ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar k =
      match k with
      | 0 =>
          (1 / (2 * β₀)) * ‖lamStar‖ ^ 2 +
            ((L + β₀) / 2) * ‖x 0 - xStar‖ ^ 2 +
            (M / (2 * Real.sqrt (1 - σ₂))) * ‖x 0 - xStar‖ ^ 2
      | k + 1 =>
          nonsmoothLagGap f h W xStar lamStar (x (k + 1)) / θ k +
            (1 / (2 * β₀)) * ‖(β₀ / ϑ k) • (gossipSqrt W * x (k + 1)) - lamStar‖ ^ 2 +
            (L * θ (k + 1) / 2 + β₀ / 2) * ‖apmAnchor θ x (k + 1) - xStar‖ ^ 2 +
            (M / (2 * Real.sqrt (1 - σ₂))) * ‖apmAuxV θ x z (k + 1) 0 - xStar‖ ^ 2 := by
  cases k <;> rfl

@[simp, grind =]
theorem apmLyapunov_zero {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (L M β₀ σ₂ : ℝ) (θ ϑ : ℕ → ℝ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ) :
    apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar 0 =
      (1 / (2 * β₀)) * ‖lamStar‖ ^ 2 +
        ((L + β₀) / 2) * ‖x 0 - xStar‖ ^ 2 +
        (M / (2 * Real.sqrt (1 - σ₂))) * ‖x 0 - xStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem apmLyapunov_succ {m n : ℕ} (f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (L M β₀ σ₂ : ℝ) (θ ϑ : ℕ → ℝ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar (k + 1) =
      nonsmoothLagGap f h W xStar lamStar (x (k + 1)) / θ k +
        (1 / (2 * β₀)) * ‖(β₀ / ϑ k) • (gossipSqrt W * x (k + 1)) - lamStar‖ ^ 2 +
        (L * θ (k + 1) / 2 + β₀ / 2) * ‖apmAnchor θ x (k + 1) - xStar‖ ^ 2 +
        (M / (2 * Real.sqrt (1 - σ₂))) * ‖apmAuxV θ x z (k + 1) 0 - xStar‖ ^ 2 := by rfl

/-! ### 2. Counterexamples to Un-Doubled Constant and Uncoupled Inner Warm-Start -/

private lemma hilbertSubdiff_mul_norm_fin1 {M : ℝ} {h₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hh₀ : ∀ v, h₀ v = M * ‖v‖) {u q : EuclideanSpace ℝ (Fin 1)}
    (hq : q ∈ hilbertSubdiff h₀ u) :
    (0 < u 0 → q = WithLp.toLp 2 ![M]) ∧ (u 0 < 0 → q = WithLp.toLp 2 ![-M]) := by
  rw [mem_hilbertSubdiff_iff] at hq
  have hn : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  have hi : ∀ v : EuclideanSpace ℝ (Fin 1), ⟪q, v - u⟫_ℝ = q 0 * (v 0 - u 0) := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp [mul_comm]
  have h0 := hq 0
  have h2 := hq ((2 : ℝ) • u)
  rw [hh₀, hh₀, hn, hn, hi] at h0 h2
  simp only [PiLp.zero_apply, abs_zero, mul_zero, zero_sub, PiLp.smul_apply, smul_eq_mul] at h0 h2
  constructor
  · intro hu
    have ha1 : |u 0| = u 0 := abs_of_pos hu
    have ha2 : |2 * u 0| = 2 * u 0 := abs_of_pos (by linarith)
    rw [ha1] at h0; rw [ha1, ha2] at h2
    ext j; fin_cases j; simp; nlinarith
  · intro hu
    have ha1 : |u 0| = -u 0 := abs_of_neg hu
    have ha2 : |2 * u 0| = -2 * u 0 := by
      have : 2 * u 0 < 0 := by linarith
      linarith [abs_of_neg this]
    rw [ha1] at h0; rw [ha1, ha2] at h2
    ext j; fin_cases j; simp; nlinarith

/-- Counterexample to the un-doubled `m M^2 η_k / (2 θ_k)` additive term in the single-outer-step
Lyapunov recursion: at `k = 0, T_0 = 1` (where coupled and raw warm-starts coincide), every valid
trajectory violates `ℓ_1 ≤ ℓ_0 + m M^2 η_0 / (2 θ_0)`. -/
theorem apmLyapunov_lemma11_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
    let L : ℝ := 1 / 10
    let M : ℝ := 1
    let β₀ : ℝ := 1 / 10
    let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
    let T : ℕ → ℕ := fun _ ↦ 1
    let η : ℕ → ℝ := θ
    let x₀ : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![1 / 100])
    ∃ hg : IsGossipWeightMatrix G W (by decide),
      let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 (by decide)
      IsSmoothStronglyConvexFamily 0 L f g ∧
      IsConvexLipschitzFamily M h ∧
      IsMatrixKKTPair (aggTotalObj f h) (gossipSqrt W) 0 0 ∧
      (∀ k, θ k / (η k * (T k : ℝ)) = M / Real.sqrt (1 - σ₂)) ∧
      (∃ x z gh, x 0 = x₀ ∧ IsAPMTrajectory g h W L β₀ θ θ η T x z gh) ∧
      (∃ x z gh, x 0 = x₀ ∧ IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh) ∧
      ∀ x z gh, x 0 = x₀ →
        (IsAPMTrajectory g h W L β₀ θ θ η T x z gh ∨
          IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh) →
        apmLyapunov f h W L M β₀ σ₂ θ θ x z 0 0 0 +
          (2 : ℝ) * M ^ 2 * η 0 / (2 * θ 0) <
        apmLyapunov f h W L M β₀ σ₂ θ θ x z 0 0 1 := by
  dsimp only
  obtain ⟨hg, hσ₂⟩ := isGossipWeightMatrix_two_agent_uniform
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
  let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
  let T : ℕ → ℕ := fun _ ↦ 1
  let x₀ : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![1 / 100])
  have hf : IsSmoothStronglyConvexFamily 0 (1 / 10) f g := by
    refine ⟨le_rfl, by norm_num, fun _ ↦ ?_,
      fun _ ↦ ⟨by norm_num, fun _ ↦ ?_, fun _ _ ↦ by simp [g]⟩⟩
    · rw [strongConvexOn_zero]; exact convexOn_const 0 convex_univ
    · simpa [f, g] using hasFDerivAt_const (0 : ℝ) _
  have hh : IsConvexLipschitzFamily 1 h :=
    ⟨zero_le_one, fun _ ↦ convexOn_norm convex_univ,
      fun _ u v ↦ by simpa [h] using abs_norm_sub_norm_le v u⟩
  have hkkt : IsMatrixKKTPair (aggTotalObj f h) (gossipSqrt W) 0 0 := by
    rw [isMatrixKKTPair_iff]
    refine ⟨Matrix.mul_zero _, fun x ↦ ?_⟩
    simp only [aggTotalObj_apply, aggSmoothObj_apply, aggNonsmoothObj_apply, f, h, inner_zero_left,
      add_zero, Finset.sum_const_zero, zero_add]
    have h0 : ∑ i : Fin 2, ‖agentRow (0 : Matrix (Fin 2) (Fin 1) ℝ) i‖ = 0 := by simp
    rw [h0]
    exact Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine ⟨hg, hf, hh, hkkt, fun k ↦ ?_,
    exists_isAPMTrajectory g hh W _ _ θ θ θ (fun _ ↦ le_rfl) x₀,
    exists_isAPMRawTrajectory g hh W _ _ θ θ θ (fun _ ↦ le_rfl) x₀, fun x z gh hx₀ htr ↦ ?_⟩
  · have hθk : ((k : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    rw [hσ₂]; simp; field_simp [hθk]
  · change x 0 = x₀ at hx₀
    have hstep : z 0 0 = x 0 ∧ (IsAggSubgrad h (z 0 0) (gh 0 0) ∧
        z 0 1 = apmInnerStep (1 / 10) (1 / 10) (θ 0) (θ 0) (apmExtrap θ x 0)
          (apmSmoothPenGrad (1 / 10) (θ 0) W g (apmExtrap θ x 0)) (z 0 0) (gh 0 0)) ∧
        x 1 = (T 0 : ℝ)⁻¹ • ∑ t ∈ Finset.range (T 0), z 0 (t + 1) := by
      rcases htr with h1 | h2
      · rw [isAPMTrajectory_iff] at h1
        exact ⟨h1.1, (h1.2 0).2.2.1 0 (by decide), (h1.2 0).2.2.2⟩
      · rw [isAPMRawTrajectory_iff] at h2
        exact ⟨h2.1, (h2.2 0).2.2.1 0 (by decide), (h2.2 0).2.2.2⟩
    rcases hstep with ⟨hz00, ⟨hsub0, hz01⟩, hx1⟩
    rw [isAggSubgrad_iff] at hsub0
    have hgh0 : gh 0 0 = consensusMat 2 (WithLp.toLp 2 ![1]) := by
      ext i j; fin_cases j
      have hri := (hilbertSubdiff_mul_norm_fin1 (M := 1) (fun v ↦ by simp [h]) (hsub0 i)).1
      rw [hz00, hx₀] at hri
      have hpos : 0 < agentRow x₀ i 0 := by simp [x₀]
      exact congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (hri hpos)
    have hs0 : apmSmoothPenGrad (1 / 10) (θ 0) W g (apmExtrap θ x 0) = 0 := by
      rw [apmExtrap_zero, hx₀, apmSmoothPenGrad_apply,
        gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix, Matrix.mul_zero, smul_zero, add_zero]
      ext i j; simp [aggSmoothGrad_def, g]
    have hx1_eq : x 1 = consensusMat 2 (WithLp.toLp 2 ![-247 / 300]) := by
      rw [hx1]
      simp only [T, Finset.range_one, Finset.sum_singleton, Nat.cast_one, inv_one, one_smul]
      rw [hz01, hs0, apmExtrap_zero, hz00, hx₀, hgh0, apmInnerStep_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [θ, x₀, consensusMat_apply] <;> norm_num
    have hn1d : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u 0| := fun u ↦ by
      rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
    have hx0_sq : ‖x 0 - (0 : Matrix (Fin 2) (Fin 1) ℝ)‖ ^ 2 = 1 / 5000 := by
      rw [sub_zero, hx₀, frobenius_norm_sq_eq_sum_agentRow]
      simp [x₀, hn1d]; norm_num
    have hlag1 : nonsmoothLagGap f h W 0 0 (x 1) / θ 0 = 247 / 150 := by
      rw [nonsmoothLagGap_apply, hx1_eq]
      simp [θ, aggTotalObj_apply, aggSmoothObj_apply, aggNonsmoothObj_apply, f, h, hn1d]
      norm_num
    change apmLyapunov f h W (1 / 10) 1 (1 / 10) _ θ θ x z 0 0 0 +
        (2 : ℝ) * 1 ^ 2 * θ 0 / (2 * θ 0) <
      apmLyapunov f h W (1 / 10) 1 (1 / 10) _ θ θ x z 0 0 1
    rw [apmLyapunov_zero, apmLyapunov_succ, hσ₂, hx0_sq, hlag1]
    have h0_norm : ‖(0 : Matrix (Fin 2) (Fin 1) ℝ)‖ ^ 2 = 0 := by simp
    rw [h0_norm]
    have hnn1 : 0 ≤ (1 / (2 * (1 / 10 : ℝ))) *
        ‖((1 / 10 : ℝ) / θ 0) • (gossipSqrt W * x 1) - 0‖ ^ 2 := by dsimp [θ]; positivity
    have hnn2 : 0 ≤ ((1 / 10 : ℝ) * θ 1 / 2 + (1 / 10) / 2) *
        ‖apmAnchor θ x 1 - 0‖ ^ 2 := by dsimp [θ]; positivity
    have hnn3 : 0 ≤ (1 / (2 * Real.sqrt (1 - 0))) * ‖apmAuxV θ x z 1 0 - 0‖ ^ 2 := by positivity
    have hlhs_val : (1 / (2 * (1 / 10 : ℝ))) * 0 + ((1 / 10 + 1 / 10) / 2) * (1 / 5000) +
        (1 / (2 * Real.sqrt (1 - 0))) * (1 / 5000) + (2 : ℝ) * 1 ^ 2 * θ 0 / (2 * θ 0) =
        25003 / 25000 := by simp [θ]; norm_num
    rw [hlhs_val]
    linarith

/-- Counterexample showing that under the uncoupled inner warm-start `IsAPMRawTrajectory`
(`z^{k+1,0} = z^{k,T_k}`), even the `2 m M^2 η_k / θ_k` Lyapunov recursion fails at `k = 0` with
`β₀ = max M L / √(1 - σ₂(W))`. -/
theorem apmLyapunov_raw_warmstart_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i u ↦ if i = 0 then -1000 * u 0 else 1000 * u 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i _ ↦ if i = 0 then WithLp.toLp 2 ![-1000] else WithLp.toLp 2 ![1000]
    let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ 10 * ‖u‖
    let L : ℝ := 1
    let M : ℝ := 10
    let β₀ : ℝ := 10
    let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
    let T : ℕ → ℕ := fun _ ↦ 3
    let η : ℕ → ℝ := fun k ↦ θ k / 30
    let xAnti : Matrix (Fin 2) (Fin 1) ℝ :=
      ofAgentRows fun i ↦ if i = 0 then WithLp.toLp 2 ![1] else WithLp.toLp 2 ![-1]
    let lamStar : Matrix (Fin 2) (Fin 1) ℝ := gossipSqrt W * ((1000 : ℝ) • xAnti)
    ∃ hg : IsGossipWeightMatrix G W (by decide),
      let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 (by decide)
      β₀ = max M L / Real.sqrt (1 - σ₂) ∧
      IsSmoothStronglyConvexFamily 0 L f g ∧
      IsConvexLipschitzFamily M h ∧
      IsMatrixKKTPair (aggTotalObj f h) (gossipSqrt W) 0 lamStar ∧
      (∀ k, θ k / (η k * (T k : ℝ)) = M / Real.sqrt (1 - σ₂)) ∧
      (∃ x z gh, x 0 = xAnti ∧ IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh) ∧
      ∀ x z gh, x 0 = xAnti → IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh →
        apmLyapunov f h W L M β₀ σ₂ θ θ x z 0 lamStar 0 +
          2 * (2 : ℝ) * M ^ 2 * η 0 / θ 0 <
        apmLyapunov f h W L M β₀ σ₂ θ θ x z 0 lamStar 1 := by
  dsimp only
  obtain ⟨hg, hσ₂⟩ := isGossipWeightMatrix_two_agent_uniform
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i u ↦ if i = 0 then -1000 * u 0 else 1000 * u 0
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i _ ↦ if i = 0 then WithLp.toLp 2 ![-1000] else WithLp.toLp 2 ![1000]
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ 10 * ‖u‖
  let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
  let T : ℕ → ℕ := fun _ ↦ 3
  let η : ℕ → ℝ := fun k ↦ θ k / 30
  let xAnti : Matrix (Fin 2) (Fin 1) ℝ :=
    ofAgentRows fun i ↦ if i = 0 then WithLp.toLp 2 ![1] else WithLp.toLp 2 ![-1]
  let lamStar : Matrix (Fin 2) (Fin 1) ℝ := gossipSqrt W * ((1000 : ℝ) • xAnti)
  have hf_eq : ∀ i u,
      f i u = ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (g i 0)) u := by
    intro i u
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    fin_cases i <;> simp [f, g, mul_comm]
  have hf : IsSmoothStronglyConvexFamily 0 1 f g := by
    refine ⟨le_rfl, zero_le_one, fun i ↦ ?_, fun i ↦ ⟨zero_le_one, fun u ↦ ?_, fun u v ↦ ?_⟩⟩
    · rw [strongConvexOn_zero, show f i = ⇑((InnerProductSpace.toDual ℝ _) (g i 0)) from
        funext (hf_eq i)]
      exact ((InnerProductSpace.toDual ℝ _) (g i 0)).toLinearMap.convexOn convex_univ
    · rw [show f i = ⇑((InnerProductSpace.toDual ℝ _) (g i 0)) from funext (hf_eq i),
        show g i u = g i 0 from rfl]
      exact ((InnerProductSpace.toDual ℝ _) (g i 0)).hasFDerivAt
    · simp [g]
  have hh : IsConvexLipschitzFamily 10 h := by
    refine ⟨by norm_num, fun _ ↦ (convexOn_norm convex_univ).smul (by norm_num), fun _ u v ↦ ?_⟩
    dsimp [h]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le v u) (by norm_num)
  have h1W_anti : (1 - W) * xAnti = xAnti := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, xAnti, ofAgentRows_apply, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hU2_anti : ∀ c : ℝ, gossipSqrt W * (gossipSqrt W * (c • xAnti)) = c • xAnti := fun c ↦ by
    rw [← Matrix.mul_assoc, gossipSqrt_mul_self hg.isNetworkWeightMatrix, Matrix.mul_smul, h1W_anti]
  have hU_norm_sq : ∀ c : ℝ, ‖gossipSqrt W * (c • xAnti)‖ ^ 2 = 2 * c ^ 2 := fun c ↦ by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, frobenius_inner_mul_matrix_left,
      (gossipSqrt_isSymm W).eq, hU2_anti, frobenius_inner_eq_sum_agentRow]
    simp [Fin.sum_univ_two, xAnti, PiLp.norm_sq_eq_of_L2]; ring
  have hanti_norm_sq : ∀ c : ℝ, ‖c • xAnti‖ ^ 2 = 2 * c ^ 2 := fun c ↦ by
    rw [frobenius_norm_sq_eq_sum_agentRow]
    simp [Fin.sum_univ_two, xAnti, PiLp.norm_sq_eq_of_L2]
    ring
  have hdual_inner : ∀ x : Matrix (Fin 2) (Fin 1) ℝ,
      ⟪lamStar, gossipSqrt W * x⟫_ℝ = 1000 * (x 0 0 - x 1 0) := fun x ↦ by
    dsimp [lamStar]
    rw [real_inner_comm, frobenius_inner_mul_matrix_left, (gossipSqrt_isSymm W).eq, hU2_anti 1000,
      frobenius_inner_eq_sum_agentRow]
    simp [Fin.sum_univ_two, xAnti, agentRow_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
    ring
  have hkkt : IsMatrixKKTPair (aggTotalObj f h) (gossipSqrt W) 0 lamStar := by
    rw [isMatrixKKTPair_iff]
    refine ⟨Matrix.mul_zero _, fun x ↦ ?_⟩
    have hf0 : aggTotalObj f h 0 = 0 := by
      simp [aggTotalObj_apply, aggSmoothObj_apply, aggNonsmoothObj_apply, f, h]
    have hnn0 : 0 ≤ ‖agentRow x 0‖ := norm_nonneg _
    have hnn1 : 0 ≤ ‖agentRow x 1‖ := norm_nonneg _
    rw [hf0, hdual_inner, aggTotalObj_apply, aggSmoothObj_apply, aggNonsmoothObj_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, f, h, ite_true, show (1 : Fin 2) ≠ 0 by decide,
      ite_false]
    have hx00 : agentRow x 0 0 = x 0 0 := rfl
    have hx10 : agentRow x 1 0 = x 1 0 := rfl
    rw [hx00, hx10]
    linarith
  refine ⟨hg, by rw [hσ₂]; norm_num, hf, hh, hkkt, fun k ↦ ?_,
    exists_isAPMRawTrajectory g hh W _ _ θ θ η (fun _ ↦ by decide) xAnti,
    fun x z gh hx₀ hraw ↦ ?_⟩
  · have hθk : ((k : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    rw [hσ₂]; simp; field_simp [hθk]; norm_num
  · change x 0 = xAnti at hx₀
    obtain ⟨hz00_raw, hraw_k⟩ := isAPMRawTrajectory_iff.mp hraw
    have hz00 : z 0 0 = (1 : ℝ) • xAnti := by rw [one_smul]; exact hz00_raw.trans hx₀
    have h0 := hraw_k 0
    have hs0 : apmSmoothPenGrad 10 (θ 0) W g (apmExtrap θ x 0) = (-990 : ℝ) • xAnti := by
      rw [apmExtrap_zero, hx₀, apmSmoothPenGrad_eq_one_sub hg.isNetworkWeightMatrix, h1W_anti]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [θ, aggSmoothGrad_def, g, xAnti, ofAgentRows_apply] <;> norm_num
    have hgh_of_pos : ∀ {t : ℕ} {c : ℝ}, t < 3 → 0 < c → z 0 t = c • xAnti →
        gh 0 t = (10 : ℝ) • xAnti := by
      intro t c ht hc hzt
      have hsub := isAggSubgrad_iff.mp (h0.2.2.1 t ht).1
      ext i j; fin_cases j
      fin_cases i
      · have hri := (hilbertSubdiff_mul_norm_fin1 (M := 10) (fun _ ↦ rfl) (hsub 0)).1
        rw [hzt] at hri
        have hpos : 0 < agentRow (c • xAnti) 0 0 := by simp [xAnti]; linarith
        have hq := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (hri hpos)
        simpa [xAnti, ofAgentRows_apply] using hq
      · have hri := (hilbertSubdiff_mul_norm_fin1 (M := 10) (fun _ ↦ rfl) (hsub 1)).2
        rw [hzt] at hri
        have hneg : agentRow (c • xAnti) 1 0 < 0 := by simp [xAnti]; linarith
        have hq := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (hri hneg)
        simpa [xAnti, ofAgentRows_apply] using hq
    have hstep_c : ∀ {t : ℕ} {c : ℝ}, t < 3 → 0 < c → z 0 t = c • xAnti →
        z 0 (t + 1) = ((991 + 30 * c) / 41 : ℝ) • xAnti := by
      intro t c ht hc hzt
      have hgh := hgh_of_pos ht hc hzt
      rw [(h0.2.2.1 t ht).2, hs0, apmExtrap_zero, hx₀, hzt, hgh, apmInnerStep_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [xAnti, ofAgentRows_apply] <;> ring
    have hz01 : z 0 1 = (1021 / 41 : ℝ) • xAnti := by
      have h := hstep_c (t := 0) (by decide) zero_lt_one hz00
      norm_num at h; exact h
    have hz02 : z 0 2 = (71261 / 1681 : ℝ) • xAnti := by
      have h := hstep_c (t := 1) (by decide) (by positivity) hz01
      norm_num at h; exact h
    have hz03 : z 0 3 = (3803701 / 68921 : ℝ) • xAnti := by
      have h := hstep_c (t := 2) (by decide) (by positivity) hz02
      norm_num at h; exact h
    let a : ℝ := 2813901 / 68921
    let b : ℝ := 4793501 / 68921
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hx1 : x 1 = a • xAnti := by
      rw [h0.2.2.2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hz01, hz02, hz03]
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, xAnti, ofAgentRows_apply] <;> norm_num
    have hz10 : z 1 0 = (3803701 / 68921 : ℝ) • xAnti := h0.2.1.trans hz03
    have hw1 : apmAnchor θ x 1 = a • xAnti := by
      rw [apmAnchor_succ, hx1, hx₀]
      ext i j; fin_cases i <;> fin_cases j <;> simp [θ, a, xAnti, ofAgentRows_apply]
    have hv10 : apmAuxV θ x z 1 0 = b • xAnti := by
      rw [apmAuxV_apply, hz10, hx1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [θ, a, b, xAnti, ofAgentRows_apply] <;>
        norm_num
    have hn1d : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u 0| := fun u ↦ by
      rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
    have hlag1 : nonsmoothLagGap f h W 0 lamStar (x 1) / θ 0 = 20 * a := by
      have hf0 : aggTotalObj f h 0 = 0 := by
        simp [aggTotalObj_apply, aggSmoothObj_apply, aggNonsmoothObj_apply, f, h]
      rw [nonsmoothLagGap_apply, hf0, hx1, hdual_inner]
      simp [θ, aggTotalObj_apply, aggSmoothObj_apply, aggNonsmoothObj_apply, f, h, Fin.sum_univ_two,
        hn1d, xAnti, ofAgentRows_apply, abs_of_pos ha_pos]
      ring
    have hdual_sq : ‖((10 : ℝ) / θ 0) • (gossipSqrt W * x 1) - lamStar‖ ^ 2 =
        2 * (10 * a - 1000) ^ 2 := by
      have hd : ((10 : ℝ) / θ 0) • (gossipSqrt W * x 1) - lamStar =
          gossipSqrt W * ((10 * a - 1000) • xAnti) := by
        dsimp [lamStar]
        rw [hx1, show (10 : ℝ) / θ 0 = 10 by simp [θ], ← Matrix.mul_smul, smul_smul,
          ← Matrix.mul_sub, sub_smul]
      rw [hd, hU_norm_sq]
    have hlam_sq : ‖lamStar‖ ^ 2 = 2000000 := by
      dsimp [lamStar]; rw [hU_norm_sq]; norm_num
    have hx0_sq : ‖x 0 - 0‖ ^ 2 = 2 := by
      rw [sub_zero, hx₀, ← one_smul ℝ xAnti, hanti_norm_sq]; norm_num
    change apmLyapunov f h W 1 10 10 _ θ θ x z 0 lamStar 0 +
        2 * (2 : ℝ) * 10 ^ 2 * η 0 / θ 0 <
      apmLyapunov f h W 1 10 10 _ θ θ x z 0 lamStar 1
    rw [apmLyapunov_zero, apmLyapunov_succ, hσ₂, hlam_sq, hx0_sq, hlag1, hdual_sq]
    rw [hw1, hv10]
    simp only [sub_zero]
    rw [hanti_norm_sq, hanti_norm_sq]
    simp only [θ, η]
    norm_num [a, b]

/-! ### 3. Repaired Single-Outer-Step Lyapunov Recursion -/

private lemma frobenius_norm_sq_avg_sub_le {m n N : ℕ} (hN : 1 ≤ N)
    (seq : ℕ → Matrix (Fin m) (Fin n) ℝ) (c : Matrix (Fin m) (Fin n) ℝ) :
    ‖((N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, seq t) - c‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ‖seq t - c‖ ^ 2 := by
  let avg : Matrix (Fin m) (Fin n) ℝ := (N : ℝ)⁻¹ • ∑ t ∈ Finset.range N, seq t
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum_zero : ∑ t ∈ Finset.range N, (seq t - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [avg]
    rw [smul_inv_smul₀ hN_pos.ne', sub_self]
  have hexp : ∑ t ∈ Finset.range N, ‖seq t - c‖ ^ 2 =
      (∑ t ∈ Finset.range N, ‖seq t - avg‖ ^ 2) + (N : ℝ) * ‖avg - c‖ ^ 2 := by
    have h1 : ∀ t, ‖seq t - c‖ ^ 2 =
        ‖seq t - avg‖ ^ 2 + 2 * ⟪seq t - avg, avg - c⟫_ℝ + ‖avg - c‖ ^ 2 := fun t ↦ by
      rw [show seq t - c = (seq t - avg) + (avg - c) by abel, norm_add_sq_real]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_zero, inner_zero_left,
      mul_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnn : 0 ≤ ∑ t ∈ Finset.range N, ‖seq t - avg‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul : (N : ℝ) * ‖avg - c‖ ^ 2 ≤ ∑ t ∈ Finset.range N, ‖seq t - c‖ ^ 2 := by linarith
  exact (le_inv_mul_iff₀ hN_pos).mpr hmul

/-- Lemma 11 (`APM.tex:1303–1312`), repaired single-outer-step Lyapunov recursion for the
nonsmooth accelerated penalty method: along any coupled subgradient-sliding trajectory
`IsAPMTrajectory` with `θ j = (j + 1 : ℝ)⁻¹`, `ϑ j = θ j`, `0 < η j`, and
`θ k / (η k * (T k : ℝ)) = M / √(1 - σ₂(W))`, the potential `apmLyapunov` increases by at most
`2 m M^2 η_k / θ_k`. -/
theorem apmLyapunov_step_le {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hgossip : IsGossipWeightMatrix G W hm)
    {L M β₀ : ℝ} (hβ₀ : 0 < β₀)
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    {xStar : Matrix (Fin m) (Fin n) ℝ} (hfeas : gossipSqrt W * xStar = 0)
    (lamStar : Matrix (Fin m) (Fin n) ℝ)
    {θ ϑ η : ℕ → ℝ} {T : ℕ → ℕ}
    (hθ : ∀ j, θ j = (j + 1 : ℝ)⁻¹) (hϑ : ∀ j, ϑ j = θ j) (hη : ∀ j, 0 < η j)
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ}
    (htraj : IsAPMTrajectory g h W L β₀ θ ϑ η T x z gh)
    (k : ℕ)
    (hsched : θ k / (η k * (T k : ℝ)) =
      M / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm)) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar (k + 1) ≤
      apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar k +
        2 * (m : ℝ) * M ^ 2 * η k / θ k := by
  dsimp only
  let hnet := hgossip.isNetworkWeightMatrix
  let σ₂ := secondSingularValue hnet.1 hm
  have hL_nn : 0 ≤ L := hf.2.1
  have hθ_rec := (apmTheta_recurrence_iff θ).mpr hθ
  have hθ0 : θ 0 = 1 := hθ_rec.1
  have hθ_pos : ∀ j, 0 < θ j := hθ_rec.2.1
  have hθ_ne : ∀ j, θ j ≠ 0 := fun j ↦ (hθ_pos j).ne'
  have hθk_pos : 0 < θ k := hθ_pos k
  have hθk_ne : θ k ≠ 0 := hθk_pos.ne'
  have hθk_le1 : θ k ≤ 1 := by
    rw [hθ k]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hθ_anti : θ (k + 1) ≤ θ k := by
    rw [hθ (k + 1), hθ k]
    exact inv_anti₀ (by positivity) (by push_cast; linarith)
  have hηk_pos : 0 < η k := hη k
  have hηk_ne : η k ≠ 0 := hηk_pos.ne'
  obtain ⟨hz00_init, htraj_k⟩ := isAPMTrajectory_iff.mp htraj
  obtain ⟨hTk_ge1, hz_next0, hinner, hx_avg⟩ := htraj_k k
  have hTk_pos : (0 : ℝ) < T k := Nat.cast_pos.mpr (by omega)
  have hTk_ne : (T k : ℝ) ≠ 0 := hTk_pos.ne'
  let xTilde : Matrix (Fin m) (Fin n) ℝ := (1 - θ k) • x k + θ k • xStar
  let yk : Matrix (Fin m) (Fin n) ℝ := apmExtrap θ x k
  let dPrev : Matrix (Fin m) (Fin n) ℝ := (β₀ * (1 - θ k) / θ k) • (gossipSqrt W * x k)
  let dY : Matrix (Fin m) (Fin n) ℝ := (β₀ / θ k) • (gossipSqrt W * yk)
  let dU : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ :=
    fun u ↦ (β₀ / θ k) • (gossipSqrt W * u)
  have hUxTilde : gossipSqrt W * xTilde = (1 - θ k) • (gossipSqrt W * x k) := by
    dsimp [xTilde]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hfeas, smul_zero, add_zero]
  have ht_bound : ∀ t < T k,
      ⟪aggSmoothGrad g yk, z k (t + 1) - xTilde⟫_ℝ + L / 2 * ‖z k (t + 1) - yk‖ ^ 2 +
          aggNonsmoothObj h (z k (t + 1)) - aggNonsmoothObj h xTilde +
          ⟪lamStar, gossipSqrt W * z k (t + 1) - gossipSqrt W * xTilde⟫_ℝ ≤
        (θ k / (2 * β₀)) * (‖dPrev - lamStar‖ ^ 2 - ‖dU (z k (t + 1)) - lamStar‖ ^ 2) +
          (L / 2 + β₀ / (2 * θ k)) * (‖yk - xTilde‖ ^ 2 - ‖z k (t + 1) - xTilde‖ ^ 2) +
          (1 / (2 * η k)) * (‖z k t - xTilde‖ ^ 2 - ‖z k (t + 1) - xTilde‖ ^ 2) +
          2 * (m : ℝ) * M ^ 2 * η k := by
    intro t ht
    obtain ⟨hsub_t, hz_step⟩ := hinner t ht
    rw [hϑ k] at hz_step
    let zNext := z k (t + 1)
    let zCurr := z k t
    have h_lip : aggNonsmoothObj h zNext - aggNonsmoothObj h xTilde ≤
        ⟪gh k t, zNext - xTilde⟫_ℝ + 2 * Real.sqrt m * M * ‖zNext - zCurr‖ := by
      have h1 := aggNonsmoothObj_le_add_inner_add_two_mul hh hsub_t zNext
      have h2 : aggNonsmoothObj h zCurr + ⟪gh k t, xTilde - zCurr⟫_ℝ ≤
          aggNonsmoothObj h xTilde := by
        rw [aggNonsmoothObj_apply, aggNonsmoothObj_apply, frobenius_inner_eq_sum_agentRow,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦
          mem_hilbertSubdiff_iff.mp (isAggSubgrad_iff.mp hsub_t i) (agentRow xTilde i)
      have hin : ⟪gh k t, zNext - zCurr⟫_ℝ - ⟪gh k t, xTilde - zCurr⟫_ℝ =
          ⟪gh k t, zNext - xTilde⟫_ℝ := by
        rw [← inner_sub_right, show (zNext - zCurr) - (xTilde - zCurr) = zNext - xTilde by abel]
      linarith
    have hden_pos : 0 < L + β₀ / θ k + (η k)⁻¹ := by positivity
    have hopt_mat : gh k t + apmSmoothPenGrad β₀ (θ k) W g yk +
        (L + β₀ / θ k) • (zNext - yk) + (η k)⁻¹ • (zNext - zCurr) = 0 := by
      dsimp [zNext]
      rw [hz_step]
      exact apmInnerStep_opt_eq hden_pos.ne' yk _ zCurr (gh k t)
    have hopt_in :
        ⟪gh k t + (aggSmoothGrad g yk + (β₀ / θ k) • (gossipSqrt W * (gossipSqrt W * yk))) +
          (L + β₀ / θ k) • (zNext - yk) + (η k)⁻¹ • (zNext - zCurr), zNext - xTilde⟫_ℝ = 0 := by
      rw [← apmSmoothPenGrad_apply, hopt_mat, inner_zero_left]
    simp only [inner_add_left, frobenius_inner_smul_left'] at hopt_in
    have hU2_in : (β₀ / θ k) * ⟪gossipSqrt W * (gossipSqrt W * yk), zNext - xTilde⟫_ℝ -
        ⟪lamStar, gossipSqrt W * zNext - gossipSqrt W * xTilde⟫_ℝ =
        (θ k / β₀) * ⟪dY - lamStar, dU zNext - dPrev⟫_ℝ := by
      have hsym_in : ⟪gossipSqrt W * (gossipSqrt W * yk), zNext - xTilde⟫_ℝ =
          ⟪gossipSqrt W * yk, gossipSqrt W * zNext - gossipSqrt W * xTilde⟫_ℝ := by
        rw [frobenius_inner_mul_matrix_left, (gossipSqrt_isSymm W).eq, Matrix.mul_sub]
      have hd_diff : gossipSqrt W * zNext - gossipSqrt W * xTilde =
          (θ k / β₀) • (dU zNext - dPrev) := by
        rw [hUxTilde]
        dsimp [dU, dPrev]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hβ₀.ne', hθk_ne]
      rw [hsym_in, ← frobenius_inner_smul_left', ← inner_sub_left, hd_diff,
        frobenius_inner_smul_right']
    have hdual_4pt : -(θ k / β₀) * ⟪dY - lamStar, dU zNext - dPrev⟫_ℝ ≤
        (θ k / (2 * β₀)) * (‖dPrev - lamStar‖ ^ 2 - ‖dU zNext - lamStar‖ ^ 2) +
          (β₀ / (2 * θ k)) * ‖zNext - yk‖ ^ 2 := by
      have h4 := two_mul_frobenius_inner_sub_four dY (dU zNext) lamStar dPrev
      have hdiff_norm : ‖dY - dU zNext‖ ^ 2 ≤ (β₀ / θ k) ^ 2 * ‖zNext - yk‖ ^ 2 := by
        have hd : dY - dU zNext = (β₀ / θ k) • (gossipSqrt W * (yk - zNext)) := by
          dsimp [dY, dU]; rw [← smul_sub, ← Matrix.mul_sub]
        have hn : ‖dY - dU zNext‖ ≤ (β₀ / θ k) * ‖zNext - yk‖ := by
          rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hβ₀ hθk_pos),
            norm_sub_rev zNext yk]
          exact mul_le_mul_of_nonneg_left (frobenius_norm_gossipSqrt_mul_le hnet _) (by positivity)
        exact sq_le_sq' (by linarith [norm_nonneg (dY - dU zNext)]) hn |>.trans_eq (mul_pow _ _ 2)
      have hnn_dp : 0 ≤ ‖dY - dPrev‖ ^ 2 := sq_nonneg _
      have hmul_le := mul_le_mul_of_nonneg_left hdiff_norm (show 0 ≤ θ k / (2 * β₀) by positivity)
      have hsimp_β : (θ k / (2 * β₀)) * ((β₀ / θ k) ^ 2 * ‖zNext - yk‖ ^ 2) =
          (β₀ / (2 * θ k)) * ‖zNext - yk‖ ^ 2 := by field_simp [hβ₀.ne', hθk_ne]
      rw [hsimp_β] at hmul_le
      have hid : -(θ k / β₀) * ⟪dY - lamStar, dU zNext - dPrev⟫_ℝ =
          (θ k / (2 * β₀)) * (-(2 * ⟪dY - lamStar, dU zNext - dPrev⟫_ℝ)) := by ring
      rw [hid, h4]
      have hdrop : (θ k / (2 * β₀)) *
          -(‖dU zNext - lamStar‖ ^ 2 - ‖dPrev - lamStar‖ ^ 2 +
            ‖dY - dPrev‖ ^ 2 - ‖dY - dU zNext‖ ^ 2) ≤
          (θ k / (2 * β₀)) * (‖dPrev - lamStar‖ ^ 2 - ‖dU zNext - lamStar‖ ^ 2) +
            (θ k / (2 * β₀)) * ‖dY - dU zNext‖ ^ 2 := by
        have : 0 ≤ (θ k / (2 * β₀)) * ‖dY - dPrev‖ ^ 2 := by positivity
        linarith
      linarith
    have hy_3pt : -(L + β₀ / θ k) * ⟪zNext - yk, zNext - xTilde⟫_ℝ +
        (L / 2 + β₀ / (2 * θ k)) * ‖zNext - yk‖ ^ 2 =
        (L / 2 + β₀ / (2 * θ k)) * (‖yk - xTilde‖ ^ 2 - ‖zNext - xTilde‖ ^ 2) := by
      have h3 := two_mul_frobenius_inner_sub_same yk xTilde zNext
      have hin_neg : ⟪yk - zNext, xTilde - zNext⟫_ℝ = ⟪zNext - yk, zNext - xTilde⟫_ℝ := by
        rw [← neg_sub zNext yk, ← neg_sub zNext xTilde, inner_neg_left, inner_neg_right, neg_neg]
      rw [hin_neg, norm_sub_rev yk zNext, norm_sub_rev xTilde zNext] at h3
      have hm1 : -(L + β₀ / θ k) * ⟪zNext - yk, zNext - xTilde⟫_ℝ =
          -(L / 2 + β₀ / (2 * θ k)) * (2 * ⟪zNext - yk, zNext - xTilde⟫_ℝ) := by ring
      rw [hm1, h3]; ring
    have hz_3pt : -(η k)⁻¹ * ⟪zNext - zCurr, zNext - xTilde⟫_ℝ =
        (1 / (2 * η k)) * (‖zCurr - xTilde‖ ^ 2 - ‖zNext - xTilde‖ ^ 2 - ‖zNext - zCurr‖ ^ 2) := by
      have h3 := two_mul_frobenius_inner_sub_same zCurr xTilde zNext
      have hin_neg : ⟪zCurr - zNext, xTilde - zNext⟫_ℝ = ⟪zNext - zCurr, zNext - xTilde⟫_ℝ := by
        rw [← neg_sub zNext zCurr, ← neg_sub zNext xTilde, inner_neg_left, inner_neg_right, neg_neg]
      rw [hin_neg, norm_sub_rev zCurr zNext, norm_sub_rev xTilde zNext] at h3
      have hm1 : -(η k)⁻¹ * ⟪zNext - zCurr, zNext - xTilde⟫_ℝ =
          -(1 / (2 * η k)) * (2 * ⟪zNext - zCurr, zNext - xTilde⟫_ℝ) := by
        field_simp [hηk_ne]
      rw [hm1, h3]; ring
    have hyoung : 2 * Real.sqrt m * M * ‖zNext - zCurr‖ -
        (1 / (2 * η k)) * ‖zNext - zCurr‖ ^ 2 ≤ 2 * (m : ℝ) * M ^ 2 * η k := by
      have hsq : 0 ≤ (1 / (2 * η k)) * (‖zNext - zCurr‖ - 2 * Real.sqrt m * M * η k) ^ 2 :=
        by positivity
      have hexp : (1 / (2 * η k)) * (‖zNext - zCurr‖ - 2 * Real.sqrt m * M * η k) ^ 2 =
          (1 / (2 * η k)) * ‖zNext - zCurr‖ ^ 2 - 2 * Real.sqrt m * M * ‖zNext - zCurr‖ +
            2 * (Real.sqrt m) ^ 2 * M ^ 2 * η k := by
        field_simp [hηk_ne]; ring
      rw [Real.sq_sqrt (Nat.cast_nonneg m)] at hexp
      linarith
    linarith
  have hsum_bound := Finset.sum_le_sum fun t ht ↦ ht_bound t (Finset.mem_range.mp ht)
  have havg_bound_lhs :
      ⟪aggSmoothGrad g yk, x (k + 1) - xTilde⟫_ℝ + L / 2 * ‖x (k + 1) - yk‖ ^ 2 +
        aggNonsmoothObj h (x (k + 1)) - aggNonsmoothObj h xTilde +
        ⟪lamStar, gossipSqrt W * x (k + 1) - gossipSqrt W * xTilde⟫_ℝ ≤
      (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k),
        (⟪aggSmoothGrad g yk, z k (t + 1) - xTilde⟫_ℝ + L / 2 * ‖z k (t + 1) - yk‖ ^ 2 +
          aggNonsmoothObj h (z k (t + 1)) - aggNonsmoothObj h xTilde +
          ⟪lamStar, gossipSqrt W * z k (t + 1) - gossipSqrt W * xTilde⟫_ℝ) := by
    have hsub_avg : x (k + 1) - xTilde =
        (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), (z k (t + 1) - xTilde) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, hx_avg, inv_smul_smul₀ hTk_ne]
    have hU_avg : gossipSqrt W * x (k + 1) - gossipSqrt W * xTilde =
        (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k),
          (gossipSqrt W * z k (t + 1) - gossipSqrt W * xTilde) := by
      rw [← Matrix.mul_sub, hsub_avg, Matrix.mul_smul, Matrix.mul_sum]
      simp_rw [Matrix.mul_sub]
    have hin1 : ⟪aggSmoothGrad g yk, x (k + 1) - xTilde⟫_ℝ =
        (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k), ⟪aggSmoothGrad g yk, z k (t + 1) - xTilde⟫_ℝ := by
      rw [hsub_avg, frobenius_inner_smul_right', inner_sum]
    have hin2 : ⟪lamStar, gossipSqrt W * x (k + 1) - gossipSqrt W * xTilde⟫_ℝ =
        (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k),
          ⟪lamStar, gossipSqrt W * z k (t + 1) - gossipSqrt W * xTilde⟫_ℝ := by
      rw [hU_avg, frobenius_inner_smul_right', inner_sum]
    have hnorm_y : L / 2 * ‖x (k + 1) - yk‖ ^ 2 ≤
        (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k), (L / 2 * ‖z k (t + 1) - yk‖ ^ 2) := by
      rw [hx_avg, ← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (frobenius_norm_sq_avg_sub_le hTk_ge1 (fun t ↦ z k (t + 1)) yk)
        (by positivity)
    have hjensen_h : aggNonsmoothObj h (x (k + 1)) ≤
        (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k), aggNonsmoothObj h (z k (t + 1)) := by
      have hmem : ∀ t ∈ Finset.range (T k), z k (t + 1) ∈ (Set.univ : Set _) :=
        fun _ _ ↦ mem_univ _
      have hw_nn : ∀ t ∈ Finset.range (T k), (0 : ℝ) ≤ (T k : ℝ)⁻¹ := fun _ _ ↦ by positivity
      have hw_sum : ∑ _ ∈ Finset.range (T k), (T k : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hTk_ne]
      have hj := (convexOn_aggNonsmoothObj hh).map_sum_le hw_nn hw_sum hmem
      rw [← Finset.smul_sum, ← hx_avg] at hj
      simpa only [smul_eq_mul, Finset.mul_sum] using hj
    have hconst_h : aggNonsmoothObj h xTilde =
        (T k : ℝ)⁻¹ * ∑ _ ∈ Finset.range (T k), aggNonsmoothObj h xTilde := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hTk_ne]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    linarith
  have havg_rhs :
      (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k),
        ((θ k / (2 * β₀)) * (‖dPrev - lamStar‖ ^ 2 - ‖dU (z k (t + 1)) - lamStar‖ ^ 2) +
          (L / 2 + β₀ / (2 * θ k)) * (‖yk - xTilde‖ ^ 2 - ‖z k (t + 1) - xTilde‖ ^ 2) +
          (1 / (2 * η k)) * (‖z k t - xTilde‖ ^ 2 - ‖z k (t + 1) - xTilde‖ ^ 2) +
          2 * (m : ℝ) * M ^ 2 * η k) ≤
      (θ k / (2 * β₀)) * (‖dPrev - lamStar‖ ^ 2 - ‖dU (x (k + 1)) - lamStar‖ ^ 2) +
        (L / 2 + β₀ / (2 * θ k)) * (‖yk - xTilde‖ ^ 2 - ‖x (k + 1) - xTilde‖ ^ 2) +
        (1 / (2 * η k * (T k : ℝ))) * (‖z k 0 - xTilde‖ ^ 2 - ‖z k (T k) - xTilde‖ ^ 2) +
        2 * (m : ℝ) * M ^ 2 * η k := by
    have hdU_avg : dU (x (k + 1)) = (T k : ℝ)⁻¹ • ∑ t ∈ Finset.range (T k), dU (z k (t + 1)) := by
      dsimp [dU]
      rw [hx_avg, Matrix.mul_smul, smul_comm, Matrix.mul_sum, Finset.smul_sum]
    have hj_dU : ‖dU (x (k + 1)) - lamStar‖ ^ 2 ≤
        (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k), ‖dU (z k (t + 1)) - lamStar‖ ^ 2 := by
      rw [hdU_avg]
      exact frobenius_norm_sq_avg_sub_le hTk_ge1 (fun t ↦ dU (z k (t + 1))) lamStar
    have hj_x : ‖x (k + 1) - xTilde‖ ^ 2 ≤
        (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k), ‖z k (t + 1) - xTilde‖ ^ 2 := by
      rw [hx_avg]
      exact frobenius_norm_sq_avg_sub_le hTk_ge1 (fun t ↦ z k (t + 1)) xTilde
    have htel : ∑ t ∈ Finset.range (T k), (‖z k t - xTilde‖ ^ 2 - ‖z k (t + 1) - xTilde‖ ^ 2) =
        ‖z k 0 - xTilde‖ ^ 2 - ‖z k (T k) - xTilde‖ ^ 2 :=
      Finset.sum_range_sub' (fun t ↦ ‖z k t - xTilde‖ ^ 2) (T k)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htel]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hc1 : (T k : ℝ)⁻¹ * ((θ k / (2 * β₀)) *
        ((T k : ℝ) * ‖dPrev - lamStar‖ ^ 2 - ∑ t ∈ Finset.range (T k),
          ‖dU (z k (t + 1)) - lamStar‖ ^ 2)) ≤
        (θ k / (2 * β₀)) * (‖dPrev - lamStar‖ ^ 2 - ‖dU (x (k + 1)) - lamStar‖ ^ 2) := by
      have h1 : (T k : ℝ)⁻¹ * ((θ k / (2 * β₀)) *
          ((T k : ℝ) * ‖dPrev - lamStar‖ ^ 2 - ∑ t ∈ Finset.range (T k),
            ‖dU (z k (t + 1)) - lamStar‖ ^ 2)) =
          (θ k / (2 * β₀)) * (‖dPrev - lamStar‖ ^ 2 -
            (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k), ‖dU (z k (t + 1)) - lamStar‖ ^ 2) := by
        field_simp [hTk_ne]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hc2 : (T k : ℝ)⁻¹ * ((L / 2 + β₀ / (2 * θ k)) *
        ((T k : ℝ) * ‖yk - xTilde‖ ^ 2 - ∑ t ∈ Finset.range (T k),
          ‖z k (t + 1) - xTilde‖ ^ 2)) ≤
        (L / 2 + β₀ / (2 * θ k)) * (‖yk - xTilde‖ ^ 2 - ‖x (k + 1) - xTilde‖ ^ 2) := by
      have h2 : (T k : ℝ)⁻¹ * ((L / 2 + β₀ / (2 * θ k)) *
          ((T k : ℝ) * ‖yk - xTilde‖ ^ 2 - ∑ t ∈ Finset.range (T k),
            ‖z k (t + 1) - xTilde‖ ^ 2)) =
          (L / 2 + β₀ / (2 * θ k)) * (‖yk - xTilde‖ ^ 2 -
            (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k), ‖z k (t + 1) - xTilde‖ ^ 2) := by
        field_simp [hTk_ne]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hc3 : (T k : ℝ)⁻¹ * ((1 / (2 * η k)) *
        (‖z k 0 - xTilde‖ ^ 2 - ‖z k (T k) - xTilde‖ ^ 2)) =
        (1 / (2 * η k * (T k : ℝ))) * (‖z k 0 - xTilde‖ ^ 2 - ‖z k (T k) - xTilde‖ ^ 2) := by
      field_simp [hTk_ne, hηk_ne]
    have hc4 : (T k : ℝ)⁻¹ * (2 * (m : ℝ) * M ^ 2 * ((T k : ℝ) * η k)) =
        2 * (m : ℝ) * M ^ 2 * η k := by field_simp [hTk_ne]
    rw [mul_add, mul_add, mul_add, hc3, hc4]
    linarith
  have hlag_step := nonsmoothLagGap_step_le hf hh hfeas lamStar hθk_pos.le hθk_le1 (x k)
    (x (k + 1)) yk
  have hcomb : nonsmoothLagGap f h W xStar lamStar (x (k + 1)) -
      (1 - θ k) * nonsmoothLagGap f h W xStar lamStar (x k) ≤
      (θ k / (2 * β₀)) * (‖dPrev - lamStar‖ ^ 2 - ‖dU (x (k + 1)) - lamStar‖ ^ 2) +
        (L / 2 + β₀ / (2 * θ k)) * (‖yk - xTilde‖ ^ 2 - ‖x (k + 1) - xTilde‖ ^ 2) +
        (1 / (2 * η k * (T k : ℝ))) * (‖z k 0 - xTilde‖ ^ 2 - ‖z k (T k) - xTilde‖ ^ 2) +
        2 * (m : ℝ) * M ^ 2 * η k := by
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hTk_pos.le)
    exact hlag_step.trans (havg_bound_lhs.trans (hmul_sum.trans havg_rhs))
  have hy_anch : ‖yk - xTilde‖ ^ 2 = θ k ^ 2 * ‖apmAnchor θ x k - xStar‖ ^ 2 := by
    have h1 : yk - xTilde = -(θ k • (xStar - apmAnchor θ x k)) := by
      have ha := apmExtrap_anchor_eq hθ_ne x xStar k
      dsimp [yk, xTilde]
      rw [← neg_sub, show (1 - θ k) • x k + θ k • xStar = θ k • xStar + (1 - θ k) • x k by abel,
        ha]
    rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
  have hx_anch : ‖x (k + 1) - xTilde‖ ^ 2 = θ k ^ 2 * ‖apmAnchor θ x (k + 1) - xStar‖ ^ 2 := by
    have h1 : x (k + 1) - xTilde = -(θ k • (xStar - apmAnchor θ x (k + 1))) := by
      have ha := apmAnchor_step_eq hθk_ne x xStar
      dsimp [xTilde]
      rw [← neg_sub, show (1 - θ k) • x k + θ k • xStar = θ k • xStar + (1 - θ k) • x k by abel,
        ha]
    rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
  have hz0_aux : ‖z k 0 - xTilde‖ ^ 2 = θ k ^ 2 * ‖apmAuxV θ x z k 0 - xStar‖ ^ 2 := by
    rw [apmAuxV_sub_eq hθk_ne, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hv_warm : apmAuxV θ x z (k + 1) 0 = apmAuxV θ x z k (T k) := by
    have hk1_ne := hθ_ne (k + 1)
    rw [apmAuxV_apply, hz_next0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hk1_ne]
    ring
  have hzT_aux : ‖z k (T k) - xTilde‖ ^ 2 = θ k ^ 2 * ‖apmAuxV θ x z (k + 1) 0 - xStar‖ ^ 2 := by
    rw [apmAuxV_sub_eq hθk_ne, hv_warm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hy_anch, hx_anch, hz0_aux, hzT_aux] at hcomb
  have hdiv := div_le_div_of_nonneg_right hcomb hθk_pos.le
  have hcoef_v : (1 / (2 * η k * (T k : ℝ))) * θ k ^ 2 / θ k =
      M / (2 * Real.sqrt (1 - σ₂)) := by
    have h1 : (1 / (2 * η k * (T k : ℝ))) * θ k ^ 2 / θ k =
        (1 / 2) * (θ k / (η k * (T k : ℝ))) := by field_simp [hθk_ne, hηk_ne, hTk_ne]
    rw [h1, hsched]
    ring
  have hcoef_w_drop : (L * θ (k + 1) / 2 + β₀ / 2) * ‖apmAnchor θ x (k + 1) - xStar‖ ^ 2 ≤
      (L * θ k / 2 + β₀ / 2) * ‖apmAnchor θ x (k + 1) - xStar‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hmul : L * θ (k + 1) ≤ L * θ k := mul_le_mul_of_nonneg_left hθ_anti hL_nn
    linarith
  have hdU_eq : dU (x (k + 1)) = (β₀ / ϑ k) • (gossipSqrt W * x (k + 1)) := by
    dsimp [dU]; rw [hϑ k]
  cases k with
  | zero =>
    rw [apmLyapunov_zero, apmLyapunov_succ]
    have hdPrev0 : dPrev = 0 := by dsimp [dPrev]; rw [hθ0, sub_self, mul_zero, zero_div, zero_smul]
    have hw0 : apmAnchor θ x 0 = x 0 := apmAnchor_zero θ x
    have hv00 : apmAuxV θ x z 0 0 = x 0 := by
      rw [apmAuxV_apply, hz00_init, hθ0]; simp
    rw [hdPrev0, zero_sub, norm_neg, hw0, hv00, hdU_eq] at hdiv
    have halg : ((θ 0 / (2 * β₀)) * (‖lamStar‖ ^ 2 -
          ‖(β₀ / ϑ 0) • (gossipSqrt W * x 1) - lamStar‖ ^ 2) +
        (L / 2 + β₀ / (2 * θ 0)) * (θ 0 ^ 2 * ‖x 0 - xStar‖ ^ 2 -
          θ 0 ^ 2 * ‖apmAnchor θ x 1 - xStar‖ ^ 2) +
        (1 / (2 * η 0 * (T 0 : ℝ))) * (θ 0 ^ 2 * ‖x 0 - xStar‖ ^ 2 -
          θ 0 ^ 2 * ‖apmAuxV θ x z 1 0 - xStar‖ ^ 2) +
        2 * (m : ℝ) * M ^ 2 * η 0) / θ 0 =
        (1 / (2 * β₀)) * (‖lamStar‖ ^ 2 -
          ‖(β₀ / ϑ 0) • (gossipSqrt W * x 1) - lamStar‖ ^ 2) +
        (L * θ 0 / 2 + β₀ / 2) * (‖x 0 - xStar‖ ^ 2 - ‖apmAnchor θ x 1 - xStar‖ ^ 2) +
        (M / (2 * Real.sqrt (1 - σ₂))) *
          (‖x 0 - xStar‖ ^ 2 - ‖apmAuxV θ x z 1 0 - xStar‖ ^ 2) +
        2 * (m : ℝ) * M ^ 2 * η 0 / θ 0 := by
      rw [← hcoef_v]
      field_simp [hθk_ne, hβ₀.ne', hηk_ne, hTk_ne]
    rw [halg] at hdiv
    rw [hθ0] at hdiv hcoef_w_drop ⊢
    simp only [sub_self, zero_mul, sub_zero, div_one, mul_one] at hdiv hcoef_w_drop ⊢
    linarith
  | succ k' =>
    rw [apmLyapunov_succ, apmLyapunov_succ]
    have hrec_k' : (1 - θ (k' + 1)) / θ (k' + 1) = 1 / θ k' := hθ_rec.2.2 k'
    have hdPrev_succ : dPrev = (β₀ / ϑ k') • (gossipSqrt W * x (k' + 1)) := by
      dsimp [dPrev]
      rw [show β₀ * (1 - θ (k' + 1)) / θ (k' + 1) = β₀ * ((1 - θ (k' + 1)) / θ (k' + 1)) by ring,
        hrec_k', hϑ k']
      ring_nf
    rw [hdPrev_succ, hdU_eq] at hdiv
    have hlag_div : (nonsmoothLagGap f h W xStar lamStar (x (k' + 2)) -
        (1 - θ (k' + 1)) * nonsmoothLagGap f h W xStar lamStar (x (k' + 1))) / θ (k' + 1) =
        nonsmoothLagGap f h W xStar lamStar (x (k' + 2)) / θ (k' + 1) -
          nonsmoothLagGap f h W xStar lamStar (x (k' + 1)) / θ k' := by
      rw [sub_div, mul_comm (1 - θ (k' + 1)), mul_div_assoc, hrec_k']
      ring
    have halg : ((θ (k' + 1) / (2 * β₀)) *
          (‖(β₀ / ϑ k') • (gossipSqrt W * x (k' + 1)) - lamStar‖ ^ 2 -
            ‖(β₀ / ϑ (k' + 1)) • (gossipSqrt W * x (k' + 2)) - lamStar‖ ^ 2) +
        (L / 2 + β₀ / (2 * θ (k' + 1))) *
          (θ (k' + 1) ^ 2 * ‖apmAnchor θ x (k' + 1) - xStar‖ ^ 2 -
            θ (k' + 1) ^ 2 * ‖apmAnchor θ x (k' + 2) - xStar‖ ^ 2) +
        (1 / (2 * η (k' + 1) * (T (k' + 1) : ℝ))) *
          (θ (k' + 1) ^ 2 * ‖apmAuxV θ x z (k' + 1) 0 - xStar‖ ^ 2 -
            θ (k' + 1) ^ 2 * ‖apmAuxV θ x z (k' + 2) 0 - xStar‖ ^ 2) +
        2 * (m : ℝ) * M ^ 2 * η (k' + 1)) / θ (k' + 1) =
        (1 / (2 * β₀)) *
          (‖(β₀ / ϑ k') • (gossipSqrt W * x (k' + 1)) - lamStar‖ ^ 2 -
            ‖(β₀ / ϑ (k' + 1)) • (gossipSqrt W * x (k' + 2)) - lamStar‖ ^ 2) +
        (L * θ (k' + 1) / 2 + β₀ / 2) *
          (‖apmAnchor θ x (k' + 1) - xStar‖ ^ 2 - ‖apmAnchor θ x (k' + 2) - xStar‖ ^ 2) +
        (M / (2 * Real.sqrt (1 - σ₂))) *
          (‖apmAuxV θ x z (k' + 1) 0 - xStar‖ ^ 2 - ‖apmAuxV θ x z (k' + 2) 0 - xStar‖ ^ 2) +
        2 * (m : ℝ) * M ^ 2 * η (k' + 1) / θ (k' + 1) := by
      rw [← hcoef_v]
      field_simp [hθk_ne, hβ₀.ne', hηk_ne, hTk_ne]
    rw [hlag_div, halg] at hdiv
    linarith

end Papers.arxiv_1810_01053
