module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Esrafilian, Rajeev Gangula, David
   Gesbert, "Learning to Communicate in UAV-aided Wireless Networks: Map-based Approaches",
   arXiv:1806.05165 (v1), https://arxiv.org/abs/1806.05165. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05165.Defs
public import Papers.arxiv_1806_05165.ConvexityLemmas
public import Papers.arxiv_1806_05165.ScpSubproblems
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Literal SCP Formulations and Counterexamples (Sections V-B, V-C, V-E)

Formalizes the literal optimization problems `(32)` (`eq:EqualOptProb`), `(34)`
(`eq:TrjOpt_Linear`), and `(35)` (`eq:AltOpt-Linear`) of Esrafilian, Gangula, and Gesbert
(`arXiv:1806.05165v1`, `TrajectoryDesign.tex`), together with formal counterexamples on genuine
instances demonstrating why:
1. Omitting the scheduling weight `q_k[n]` in literal `(32b)` (`eq:EqualOptProb_UserCap`) allows
   strictly inflated throughput `μ > min_k C_k^{up}` even under a valid binary TDMA schedule.
2. Relaxing all four auxiliary constraints in `TrjOpt_Linear` (`eq. (34)`) to first-order Taylor
   lower bounds `v ≥ ṽ` allows `μ_hp > μ(Q, X^j, z)` even at `X = X^j` with strictly positive
   auxiliary variables, falsifying Step `(c)` of Section V-E.
3. Relaxing all three auxiliary constraints in `AltOpt-Linear` (`eq. (35)`) to first-order Taylor
   lower bounds `v ≥ ṽ` yields a unique global optimum `z*` with `μ(z*) < μ(z^j) < μ_alt*`,
   falsifying both Step `(f)` and monotone improvement in Section V-E.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1806_05165

open scoped Real InnerProductSpace

/-! ### 1. Literal Reformulation `(32)` Omitting `q_k[n]` in `(32b)` -/

/-- Literal feasibility predicate for problem `(32)` (`eq:EqualOptProb`, `TrajectoryDesign.tex`
lines 933–945), whose constraint `(32b)` (`eq:EqualOptProb_UserCap`, line 938) omits the TDMA
scheduling weight `q_k[n]` from the per-user average throughput sum. -/
def IsFeasibleLiteralEqualOpt {K Nc : ℕ} (hNc : 0 < Nc) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (f w l theta : Fin K → Fin Nc → ℝ) (mu : ℝ) : Prop :=
  IsValidCommTrajectory hNc hMin hMax rhoMax X z ∧
  (∀ k n,
    0 ≤ f k n ∧ 0 ≤ w k n ∧ 0 ≤ l k n ∧ 0 ≤ theta k n ∧
    w k n = phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio (l k n) ∧
    f k n = phiF (c k).a (c k).b (theta k n) ∧
    l k n = horizDistSq (X n) (u k) ∧
    theta k n = elevationAngle z ‖X n - u k‖) ∧
  (∀ k : Fin K,
    (∑ n : Fin Nc, auxThroughput p P noiseVar z (f k n) (w k n) (l k n)) / (Nc : ℝ) ≥ mu)

/-- **Counterexample to literal constraint `(32b)` (`eq:EqualOptProb_UserCap`, line 938)**:
with `K = 2, N_c = 2`, distinct ground nodes `u_0 = (-2, 0)`, `u_1 = (2, 0)`, `X[n] = (0, 0)`
(`r_k[n] = 2 > 0`), and a valid binary TDMA schedule `Q` giving each user one slot, omitting
`q_k[n]` in `(32b)` admits `IsFeasibleLiteralEqualOpt` with `mu = 2 * minUserThroughputUp >
minUserThroughputUp > 0`. -/
theorem exists_counterexample_literal_equalOpt :
    ∃ (p : ChannelModelParams) (c : Fin 2 → LoSModelCoeffs)
      (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 2 → Fin 2 → ℝ)
      (X : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f w l theta : Fin 2 → Fin 2 → ℝ) (mu : ℝ),
      IsValidBinarySchedule Q ∧
      (∀ k n, 0 < ‖X n - u k‖) ∧
      (∀ k n, p.betaRatio <
        ((2 : ℝ) ^ 2 + horizDistSq (X n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)) ∧
      IsFeasibleLiteralEqualOpt (by norm_num : 0 < 2) p c 1 1 1 4 1 u X 2 f w l theta mu ∧
      0 < minUserThroughputUp (by norm_num : 0 < 2) p c 1 1 u Q X 2 ∧
      minUserThroughputUp (by norm_num : 0 < 2) p c 1 1 u Q X 2 < mu := by
  let segLos : SegmentChannelParams := ⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  let segNlos : SegmentChannelParams := ⟨4, 1 / 4, 1, by norm_num, by norm_num, by norm_num⟩
  let p : ChannelModelParams := ⟨segLos, segNlos, by norm_num, le_rfl⟩
  let ck : LoSModelCoeffs := ⟨4, Real.pi, by norm_num⟩
  let c : Fin 2 → LoSModelCoeffs := fun _ ↦ ck
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pos2D (-2) 0, pos2D 2 0]
  let Q : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k = n then 1 else 0
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pos2D 0 0
  let f : Fin 2 → Fin 2 → ℝ := fun k n ↦ phiF (c k).a (c k).b (elevationAngle 2 ‖X n - u k‖)
  let w : Fin 2 → Fin 2 → ℝ := fun k n ↦
    phiW 2 ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio (horizDistSq (X n) (u k))
  let l : Fin 2 → Fin 2 → ℝ := fun k n ↦ horizDistSq (X n) (u k)
  let theta : Fin 2 → Fin 2 → ℝ := fun k n ↦ elevationAngle 2 ‖X n - u k‖
  have hNorm : ∀ (k n : Fin 2), ‖X n - u k‖ = 2 := by
    intro k n; fin_cases k <;> fin_cases n <;>
    · rw [EuclideanSpace.norm_eq]
      simp [X, u, Fin.sum_univ_two, pos2D_apply_zero, pos2D_apply_one]
  have hL : ∀ (k n : Fin 2), l k n = 4 := by
    intro k n; dsimp [l]; rw [horizDistSq_def, hNorm k n]; norm_num
  have hTh : ∀ (k n : Fin 2), theta k n = Real.pi / 4 := by
    intro k n; dsimp [theta]
    rw [hNorm k n, elevationAngle_of_ne_zero 2 (by norm_num), div_self (by norm_num),
      Real.arctan_one]
  have hF : ∀ (k n : Fin 2), f k n = 1 := by
    intro k n; dsimp [f]; change phiF ck.a ck.b (theta k n) = 1
    rw [hTh k n, phiF_def]; dsimp [ck]; ring_nf; exact Real.exp_zero
  have hAlphaRatio : p.alphaRatio = 2 := by
    rw [ChannelModelParams.alphaRatio_def]; dsimp [p, segLos, segNlos]; norm_num
  have hBetaRatio : p.betaRatio = 1 / 4 := by
    rw [ChannelModelParams.betaRatio_def]; dsimp [p, segLos, segNlos]; norm_num
  have hW : ∀ (k n : Fin 2), w k n = 4 / 31 := by
    intro k n; dsimp [w]; change phiW 2 ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio (l k n)
      = 4 / 31
    rw [hL k n, phiW_def, hAlphaRatio, hBetaRatio]; dsimp [p, segLos]; norm_num
  set mu : ℝ := auxThroughput p 1 1 2 1 (4 / 31) 4
  have hMuPos : 0 < mu := by
    dsimp [mu]; rw [auxThroughput_def]
    refine Real.logb_pos one_lt_two ?_
    have hb1 : 0 < p.los.beta := p.los.beta_pos
    have hb2 : 0 ≤ p.betaRatio := p.betaRatio_pos.le
    have hd : 0 < (2 ^ 2 + (4 : ℝ)) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hterm : 0 < (1 / ((4 / 31) * (1 + 1)) + p.betaRatio) *
        (1 * p.los.beta / (1 * (2 ^ 2 + 4) ^ (p.nlos.alpha / 2))) := by positivity
    linarith
  have hSlot : ∀ (k n : Fin 2), nodeSlotThroughputUp p (c k) 1 1 (u k) (X n) 2 = mu := by
    intro k n
    have haux := auxThroughput_eq_nodeSlotThroughputUp p (c k) (P := 1) (noiseVar := 1)
      (by norm_num : (0 : ℝ) < 2) (u k) (X n)
    dsimp only at haux
    change auxThroughput p 1 1 2 (f k n) (w k n) (l k n) =
      nodeSlotThroughputUp p (c k) 1 1 (u k) (X n) 2 at haux
    rw [hF k n, hW k n, hL k n] at haux
    exact haux.symm
  have hMinEq : minUserThroughputUp (by norm_num : 0 < 2) p c 1 1 u Q X 2 = mu / 2 := by
    have hAvg : ∀ k : Fin 2, avgUserThroughputUp (Q k)
        (fun n ↦ nodeSlotThroughputUp p (c k) 1 1 (u k) (X n) 2) = mu / 2 := by
      intro k; simp_rw [hSlot k]; rw [avgUserThroughputUp_def, Fin.sum_univ_two]
      fin_cases k <;> simp [Q]
    rw [minUserThroughputUp_def]; simp_rw [hAvg]; simp
  refine ⟨p, c, u, Q, X, f, w, l, theta, mu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isValidBinarySchedule_def]
    refine ⟨fun k n ↦ by dsimp [Q]; split_ifs <;> simp, fun n ↦ ?_⟩
    fin_cases n <;> simp [Q]
  · intro k n; rw [hNorm k n]; norm_num
  · intro k n
    have hLk : horizDistSq (X n) (u k) = 4 := hL k n
    rw [hLk, hBetaRatio, hAlphaRatio]; dsimp [p, segLos]; norm_num
  · refine ⟨⟨by norm_num, by norm_num, rfl, fun n ↦ by simp [X]⟩, fun k n ↦ ?_, fun k ↦ ?_⟩
    · refine ⟨by rw [hF k n]; norm_num, by rw [hW k n]; norm_num, by rw [hL k n]; norm_num,
        by rw [hTh k n]; linarith [Real.pi_pos], rfl, rfl, rfl, rfl⟩
    · simp_rw [hF, hW, hL]; rw [Fin.sum_univ_two]; push_cast; dsimp [mu]; linarith
  · rw [hMinEq]; linarith
  · rw [hMinEq]; linarith

/-! ### 2. Literal `TrjOpt_Linear` `(34)` and Counterexample to Step `(c)` -/

/-- Feasibility of the **literal** Taylor-linearized horizontal subproblem `TrjOpt_Linear`
(eq. (34)) around local trajectory `Xj` and altitude `z`. -/
def IsFeasibleLiteralTrjOpt {K Nc : ℕ} (hNc : 0 < Nc) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2))
    (f w l theta : Fin K → Fin Nc → ℝ) (muHp : ℝ) : Prop :=
  IsValidCommTrajectory hNc hMin hMax rhoMax X z ∧
  (∀ k n,
    let l₀ := horizDistSq (Xj n) (u k)
    let θ₀ := elevationAngle z ‖Xj n - u k‖
    0 ≤ f k n ∧ 0 < w k n ∧ 0 ≤ l k n ∧ 0 ≤ theta k n ∧
    f k n ≥ phiFTaylor (c k).a (c k).b θ₀ (theta k n) ∧
    w k n ≥ phiWTaylor z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₀ (l k n) ∧
    l k n ≥ phiLTaylor (u k) (Xj n) (X n) ∧
    theta k n ≥ phiThetaTaylor z l₀ (l k n)) ∧
  (∀ k : Fin K,
    (∑ n : Fin Nc, Q k n *
      let l₀ := horizDistSq (Xj n) (u k)
      let θ₀ := elevationAngle z ‖Xj n - u k‖
      let f₀ := phiF (c k).a (c k).b θ₀
      let w₀ := phiW z ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₀
      auxThroughputTaylor p P noiseVar z f₀ w₀ l₀ (f k n) (w k n) (l k n)) / (Nc : ℝ) ≥ muHp)

/-- **Counterexample to Step `(c)` of Section V-E for `TrjOpt_Linear` (eq. (34))**:
even at `X = Xj` (`K = 2, N_c = 2, ρ_max = 1/10 > 0, z = 2`), because eq. (34f) only bounds
`θ ≥ θ̃` from below and eq. (34c) allows `f ≥ f̃(θ)` with strictly positive `f = 1/2` when
`θ = π/4 + 1/20 < π/2`, `TrjOpt_Linear` admits a feasible point with `μ_hp > μ(Q, Xj, z)`. -/
theorem exists_counterexample_literal_trjOpt_step_c :
    ∃ (p : ChannelModelParams) (c : Fin 2 → LoSModelCoeffs)
      (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 2 → Fin 2 → ℝ)
      (Xj : Fin 2 → EuclideanSpace ℝ (Fin 2)) (f w l theta : Fin 2 → Fin 2 → ℝ) (muHp : ℝ),
      IsValidRelaxedSchedule Q ∧
      (∀ k n, 0 < ‖Xj n - u k‖) ∧
      (∀ k n, p.betaRatio <
        ((2 : ℝ) ^ 2 + horizDistSq (Xj n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)) ∧
      (∀ k n, 0 < f k n ∧ 0 < w k n ∧ 0 < l k n ∧ 0 < theta k n) ∧
      IsFeasibleLiteralTrjOpt (by norm_num : 0 < 2) p c 1 1 1 3 (1 / 10) u Q Xj 2 Xj
        f w l theta muHp ∧
      minUserThroughputUp (by norm_num : 0 < 2) p c 1 1 u Q Xj 2 < muHp := by
  let segLos : SegmentChannelParams := ⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  let segNlos : SegmentChannelParams := ⟨4, 1 / 4, 1, by norm_num, by norm_num, by norm_num⟩
  let p : ChannelModelParams := ⟨segLos, segNlos, by norm_num, le_rfl⟩
  let ck : LoSModelCoeffs := ⟨10, 10 * (Real.pi / 4), by norm_num⟩
  let c : Fin 2 → LoSModelCoeffs := fun _ ↦ ck
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pos2D (-2) 0, pos2D 2 0]
  let Q : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let Xj : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pos2D 0 0
  let f : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 4 / 31
  let l : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 4
  let theta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ Real.pi / 4 + 1 / 20
  have hNorm : ∀ k : Fin 2, ‖Xj 0 - u k‖ = 2 := by
    intro k; fin_cases k <;>
    · rw [EuclideanSpace.norm_eq]
      simp [Xj, u, Fin.sum_univ_two, pos2D_apply_zero, pos2D_apply_one]
  have hNorm' : ∀ (k n : Fin 2), ‖Xj n - u k‖ = 2 := fun k n ↦ by fin_cases n <;> exact hNorm k
  have hTheta0 : ∀ (k n : Fin 2), elevationAngle 2 ‖Xj n - u k‖ = Real.pi / 4 := by
    intro k n
    rw [hNorm' k n, elevationAngle_of_ne_zero 2 (by norm_num), div_self (by norm_num),
      Real.arctan_one]
  have hF0 : ∀ (k n : Fin 2), phiF ck.a ck.b (elevationAngle 2 ‖Xj n - u k‖) = 1 := by
    intro k n; rw [hTheta0 k n, phiF_def]; dsimp [ck]; ring_nf; exact Real.exp_zero
  have hDerivF : deriv (phiF ck.a ck.b) (Real.pi / 4) = -10 := by
    rw [(hasDerivAt_phiF ck.a ck.b (Real.pi / 4)).deriv]
    dsimp [ck]; ring_nf; rw [Real.exp_zero]; norm_num
  have hAlphaRatio : p.alphaRatio = 2 := by
    rw [ChannelModelParams.alphaRatio_def]; dsimp [p, segLos, segNlos]; norm_num
  have hBetaRatio : p.betaRatio = 1 / 4 := by
    rw [ChannelModelParams.betaRatio_def]; dsimp [p, segLos, segNlos]; norm_num
  have hW0 : phiW 2 ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio 4 = 4 / 31 := by
    rw [phiW_def, hAlphaRatio, hBetaRatio]; dsimp [p, segLos]; norm_num
  have hL0 : ∀ (k n : Fin 2), horizDistSq (Xj n) (u k) = 4 := by
    intro k n; rw [horizDistSq_def, hNorm' k n]; norm_num
  have hDf_neg : deriv (fun f' ↦ auxThroughput p 1 1 2 f' (4 / 31) 4) 1 < 0 := by
    rw [(hasDerivAt_auxThroughput_f p zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).deriv]
    have hpow : (0 : ℝ) < (2 ^ 2 + 4) ^ (p.nlos.alpha / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hbr := p.betaRatio_pos.le; have hb := p.los.beta_pos; have hl2 := Real.log_pos one_lt_two
    have hden : 0 < (4 / 31) * (1 + 1) ^ 2 * Real.log 2 *
        (1 + (1 / ((4 / 31) * (1 + 1)) + p.betaRatio) *
          (1 * p.los.beta / (1 * (2 ^ 2 + 4) ^ (p.nlos.alpha / 2)))) := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hden
  set mu0 := auxThroughput p 1 1 2 1 (4 / 31) 4
  set muHp := (1 / 2) * (mu0 - (1 / 2) * deriv (fun f' ↦ auxThroughput p 1 1 2 f' (4 / 31) 4) 1)
  refine ⟨p, c, u, Q, Xj, f, w, l, theta, muHp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isValidRelaxedSchedule_def]
    exact ⟨fun _ _ ↦ by dsimp [Q]; norm_num, fun _ ↦ by simp [Q]⟩
  · intro k n; rw [hNorm' k n]; norm_num
  · intro k n; rw [hL0 k n, hBetaRatio, hAlphaRatio]; dsimp [p, segLos]; norm_num
  · intro k n
    exact ⟨by dsimp [f]; norm_num, by dsimp [w]; norm_num, by dsimp [l]; norm_num,
      by dsimp [theta]; linarith [Real.pi_pos]⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [isValidCommTrajectory_def]
      exact ⟨by norm_num, by norm_num, rfl, fun n ↦ by simp [Xj]⟩
    · intro k n
      dsimp only
      rw [hL0 k n, hTheta0 k n]
      refine ⟨by dsimp [f]; norm_num, by dsimp [w]; norm_num, by dsimp [l]; norm_num,
        by dsimp [theta]; linarith [Real.pi_pos], ?_, ?_, ?_, ?_⟩
      · rw [phiFTaylor_def, ← hTheta0 k n, hF0 k n, hTheta0 k n, hDerivF]
        dsimp [f, theta]; linarith
      · rw [phiWTaylor_def, hW0]; dsimp [w, l]; norm_num
      · rw [phiLTaylor_def, phiL_def, ← horizDistSq_def, hL0 k n]; dsimp [l]; simp
      · have hSqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [phiThetaTaylor_def, phiTheta_def, hSqrt4, div_self (by norm_num), Real.arctan_one]
        dsimp [theta, l]; linarith
    · intro k
      have hQval : ∀ i j, Q i j = 1 / 2 := fun _ _ ↦ rfl
      have hterm : ∀ n : Fin 2,
          (let l₀ := horizDistSq (Xj n) (u k)
           let θ₀ := elevationAngle 2 ‖Xj n - u k‖
           let f₀ := phiF (c k).a (c k).b θ₀
           let w₀ := phiW 2 ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio l₀
           auxThroughputTaylor p 1 1 2 f₀ w₀ l₀ (f k n) (w k n) (l k n)) =
          mu0 - (1 / 2) * deriv (fun f' ↦ auxThroughput p 1 1 2 f' (4 / 31) 4) 1 := by
        intro n; dsimp only
        rw [auxThroughputTaylor_def, hL0 k n, hF0 k n, hW0]
        dsimp [f, w, l, mu0]; ring
      simp_rw [hterm, hQval, Fin.sum_univ_two]; dsimp [muHp]; linarith
  · have hQval : ∀ i j, Q i j = 1 / 2 := fun _ _ ↦ rfl
    have hmin : minUserThroughputUp (by norm_num : 0 < 2) p c 1 1 u Q Xj 2 = (1 / 2) * mu0 := by
      have hslot : ∀ (k n : Fin 2), nodeSlotThroughputUp p (c k) 1 1 (u k) (Xj n) 2 = mu0 := by
        intro k n
        have haux := auxThroughput_eq_nodeSlotThroughputUp p (c k) (P := 1) (noiseVar := 1)
          (by norm_num : (0 : ℝ) < 2) (u k) (Xj n)
        dsimp only at haux
        rw [hL0 k n, hF0 k n, hW0] at haux; exact haux.symm
      have havg : ∀ k : Fin 2, avgUserThroughputUp (Q k)
          (fun n ↦ nodeSlotThroughputUp p (c k) 1 1 (u k) (Xj n) 2) = (1 / 2) * mu0 := by
        intro k; simp_rw [hslot k]; rw [avgUserThroughputUp_def, Fin.sum_univ_two]
        simp only [hQval]; push_cast; ring
      rw [minUserThroughputUp_def]; simp_rw [havg]; simp
    rw [hmin]; dsimp [muHp]; linarith

/-! ### 3. Literal `AltOpt-Linear` `(35)` and Counterexample to Step `(f)` & Monotonicity -/

/-- Feasibility of the **literal** Taylor-linearized altitude subproblem `AltOpt-Linear`
(eq. (35)) around local altitude `zj` for fixed `(Q, X)`. -/
def IsFeasibleLiteralAltOpt {K Nc : ℕ} (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) (Q : Fin K → Fin Nc → ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (zj : ℝ)
    (m o : Fin K → Fin Nc → ℝ) (h z muAlt : ℝ) : Prop :=
  hMin ≤ z ∧ z ≤ hMax ∧ 0 < h ∧ h ≥ phiHTaylor zj z ∧
  (∀ k n,
    let r := ‖X n - u k‖
    let h₀ := phiH zj
    0 < m k n ∧ 0 < o k n ∧
    m k n ≥ phiMTaylor (c k).a (c k).b r zj z ∧
    o k n ≥ phiOTaylor r ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio h₀ h) ∧
  (∀ k : Fin K,
    (∑ n : Fin Nc, Q k n *
      let r := ‖X n - u k‖
      let h₀ := phiH zj
      let m₀ := phiM (c k).a (c k).b r zj
      let o₀ := phiO r ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio h₀
      auxThroughputTaylor p P noiseVar r m₀ o₀ h₀ (m k n) (o k n) h) / (Nc : ℝ) ≥ muAlt)

/-- **Counterexample to Step `(f)` and monotonicity (Section V-E, line 1144) for `AltOpt-Linear`
(eq. (35))**: for `K = 1, N_c = 1, r = 2, z^j = 2, [h_min, h_max] = [2/√3, 5/2], a = 4, b = π,
B = 1/4, α_LoS = 2, α_NLoS = 4, P = β_LoS = σ² = 1`, the global optimum of `AltOpt-Linear`
occurs at `z* = 2/√3`, where `μ(z*) < μ(z^j) < μ_alt*`. -/
theorem exists_counterexample_literal_altOpt_step_f_and_monotone :
    ∃ (p : ChannelModelParams) (c : Fin 1 → LoSModelCoeffs)
      (u : Fin 1 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 1 → Fin 1 → ℝ)
      (X : Fin 1 → EuclideanSpace ℝ (Fin 2)) (hMin hMax zj zStar muAltStar : ℝ),
      0 < hMin ∧ hMin ≤ zj ∧ zj ≤ hMax ∧
      (∀ k n, 0 < ‖X n - u k‖) ∧
      (∀ z ∈ Set.Icc hMin hMax, ∀ k n, p.betaRatio <
        (z ^ 2 + horizDistSq (X n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)) ∧
      IsValidRelaxedSchedule Q ∧
      (∃ (mStar oStar : Fin 1 → Fin 1 → ℝ) (hStar : ℝ),
        IsFeasibleLiteralAltOpt p c 1 1 hMin hMax u Q X zj mStar oStar hStar zStar muAltStar) ∧
      (∀ (m o : Fin 1 → Fin 1 → ℝ) (h z muAlt : ℝ),
        IsFeasibleLiteralAltOpt p c 1 1 hMin hMax u Q X zj m o h z muAlt → muAlt ≤ muAltStar) ∧
      minUserThroughputUp (by norm_num : 0 < 1) p c 1 1 u Q X zStar <
        minUserThroughputUp (by norm_num : 0 < 1) p c 1 1 u Q X zj ∧
      minUserThroughputUp (by norm_num : 0 < 1) p c 1 1 u Q X zj < muAltStar := by
  let segLos : SegmentChannelParams := ⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  let segNlos : SegmentChannelParams := ⟨4, 1 / 4, 1, by norm_num, by norm_num, by norm_num⟩
  let p : ChannelModelParams := ⟨segLos, segNlos, by norm_num, le_rfl⟩
  let ck : LoSModelCoeffs := ⟨4, Real.pi, by norm_num⟩
  let c : Fin 1 → LoSModelCoeffs := fun _ ↦ ck
  let u : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pos2D 2 0
  let Q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pos2D 0 0
  let hMin : ℝ := 2 / Real.sqrt 3
  let hMax : ℝ := 5 / 2
  let zj : ℝ := 2
  let zStar : ℝ := hMin
  have hSqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1_lt_sqrt3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hSqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hzStar_gt1 : 1 < zStar := by
    dsimp [zStar, hMin]; rw [one_lt_div hSqrt3_pos]; exact hSqrt3_lt2
  have hzStar_lt2 : zStar < 2 := by dsimp [zStar, hMin]; rw [div_lt_iff₀ hSqrt3_pos]; linarith
  have hNorm : ‖X 0 - u 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [X, u, Fin.sum_univ_two, pos2D_apply_zero, pos2D_apply_one]
  have hAlphaRatio : p.alphaRatio = 2 := by
    rw [ChannelModelParams.alphaRatio_def]; dsimp [p, segLos, segNlos]; norm_num
  have hBetaRatio : p.betaRatio = 1 / 4 := by
    rw [ChannelModelParams.betaRatio_def]; dsimp [p, segLos, segNlos]; norm_num
  have hZeroPi : -(4 : ℝ) * (Real.pi / 4) + Real.pi = 0 := by ring
  have hM0 : phiM ck.a ck.b 2 2 = 1 := by
    rw [phiM_def]; dsimp [ck]; rw [div_self (by norm_num), Real.arctan_one, hZeroPi, Real.exp_zero]
  have hDerivM : deriv (phiM ck.a ck.b 2) 2 = -1 := by
    rw [(hasDerivAt_phiM ck.a ck.b (by norm_num : (2 : ℝ) ≠ 0) 2).deriv]
    dsimp [ck]; rw [div_self (by norm_num), Real.arctan_one, hZeroPi, Real.exp_zero]; norm_num
  have hH0 : phiH 2 = 4 := by rw [phiH_def]; norm_num
  have hDerivH : deriv phiH 2 = 4 := by rw [(hasDerivAt_phiH 2).deriv]; norm_num
  have hO0 : phiO 2 ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio 4 = 4 / 31 := by
    rw [phiO_def, hAlphaRatio, hBetaRatio]; dsimp [p, segLos]; norm_num
  have hDerivO :
      deriv (phiO 2 ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio) 4 = -16 / 961 := by
    rw [(hasDerivAt_phiO (by norm_num)
      (by rw [hAlphaRatio, hBetaRatio]; dsimp [p, segLos]; norm_num)).deriv]
    rw [hAlphaRatio, hBetaRatio]; dsimp [p, segLos]; norm_num
  let cm := deriv (fun m' ↦ auxThroughput p 1 1 2 m' (4 / 31) 4) 1
  let co := deriv (fun o' ↦ auxThroughput p 1 1 2 1 o' 4) (4 / 31)
  let ch := deriv (fun h' ↦ auxThroughput p 1 1 2 1 (4 / 31) h') 4
  have hLog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLog2 : Real.log 2 ≠ 0 := hLog2_pos.ne'
  have hcm_eq : cm = -(512 / (545 * Real.log 2)) * (31 / 1024) := by
    dsimp [cm]; rw [(hasDerivAt_auxThroughput_f p zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).deriv]
    rw [hBetaRatio]; dsimp [p, segLos]; norm_num; field_simp [hLog2]; ring
  have hco_eq : co = -(512 / (545 * Real.log 2)) * (961 / 2048) := by
    dsimp [co]; rw [(hasDerivAt_auxThroughput_w p zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).deriv]
    rw [hBetaRatio]; dsimp [p, segLos]; norm_num; field_simp [hLog2]; ring
  have hch_eq : ch = -(512 / (545 * Real.log 2)) * (33 / 2048) := by
    dsimp [ch]; rw [(hasDerivAt_auxThroughput_l p zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).deriv]
    rw [hBetaRatio]; dsimp [p, segLos]; norm_num; field_simp [hLog2]; ring
  have hcm_neg : cm < 0 := by
    rw [hcm_eq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by norm_num)
  have hco_neg : co < 0 := by
    rw [hco_eq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by norm_num)
  have hch_neg : ch < 0 := by
    rw [hch_eq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by norm_num)
  let mu0 := auxThroughput p 1 1 2 1 (4 / 31) 4
  let slope := cm * (-1) + co * ((-16 / 961) * 4) + ch * 4
  have hSlope_eq : slope = -(512 / (545 * Real.log 2)) * (3 / 1024) := by
    dsimp [slope]; rw [hcm_eq, hco_eq, hch_eq]; ring
  have hSlope_neg : slope < 0 := by
    rw [hSlope_eq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by norm_num)
  let hStar := 4 + 4 * (zStar - 2)
  let oStar := 4 / 31 + (-16 / 961) * (hStar - 4)
  let mStarVal := 1 + (-1) * (zStar - 2)
  let muAltStar := mu0 + slope * (zStar - 2)
  refine ⟨p, c, u, Q, X, hMin, hMax, zj, zStar, muAltStar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [hMin]; positivity
  · dsimp [zj]; linarith
  · dsimp [zj, hMax]; norm_num
  · intro k n; fin_cases k; fin_cases n; rw [hNorm]; norm_num
  · intro z _ k n; fin_cases k; fin_cases n
    rw [horizDistSq_def, hNorm, hBetaRatio, hAlphaRatio]
    have hexp : ((2 : ℝ) - 1) * p.los.alpha / 2 = 1 := by dsimp [p, segLos]; norm_num
    rw [hexp, Real.rpow_one]; nlinarith [sq_nonneg z]
  · rw [isValidRelaxedSchedule_def]
    exact ⟨fun _ _ ↦ by dsimp [Q]; norm_num, fun _ ↦ by simp [Q]⟩
  · refine ⟨fun _ _ ↦ mStarVal, fun _ _ ↦ oStar, hStar, ?_⟩
    refine ⟨le_rfl, by dsimp [zStar, hMax]; linarith, by dsimp [hStar]; linarith, ?_, ?_, ?_⟩
    · rw [phiHTaylor_def, hH0, hDerivH]
    · intro k n; fin_cases k; fin_cases n
      dsimp only
      refine ⟨by dsimp [mStarVal]; linarith, by dsimp [oStar, hStar]; linarith, ?_, ?_⟩
      · rw [phiMTaylor_def, hNorm]; dsimp [c, zj]; rw [hM0, hDerivM]
      · rw [phiOTaylor_def, hNorm]; dsimp [zj]; rw [hH0, hO0, hDerivO]
    · intro k; fin_cases k; simp only [Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Nat.cast_one, div_one, auxThroughputTaylor_def]
      rw [hNorm]; dsimp [Q, c, zj]; rw [hM0, hH0, hO0]
      dsimp [muAltStar, mu0, slope, cm, co, ch, mStarVal, oStar, hStar]; ring_nf; rfl
  · intro m o h z muAlt hFeas
    rcases hFeas with ⟨hzMin, _, _, hh_lb, hmo, hcap⟩
    have hcap0 := hcap 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      div_one, hNorm, auxThroughputTaylor_def] at hcap0
    dsimp [Q, c, zj] at hcap0
    rw [hM0, hH0, hO0] at hcap0
    have hmo0 := hmo 0 0; dsimp only at hmo0; rw [hNorm] at hmo0; dsimp [c, zj] at hmo0
    rw [hH0] at hmo0
    rw [phiHTaylor_def, hH0, hDerivH] at hh_lb
    rw [phiMTaylor_def, hM0, hDerivM] at hmo0
    rw [phiOTaylor_def, hO0, hDerivO] at hmo0
    have h_ge : hStar + 4 * (z - zStar) ≤ h := by dsimp [hStar, zj] at hh_lb ⊢; linarith
    have o_ge : oStar + (-16 / 961) * (h - hStar) ≤ o 0 0 := by
      rcases hmo0 with ⟨_, _, _, ho_lb⟩; dsimp [oStar] at ho_lb ⊢; linarith
    have m_ge : mStarVal + (-1) * (z - zStar) ≤ m 0 0 := by
      rcases hmo0 with ⟨_, _, hm_lb, _⟩; dsimp [mStarVal] at hm_lb ⊢; linarith
    have h1 : cm * (m 0 0 - 1) ≤ cm * (mStarVal + (-1) * (z - zStar) - 1) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right m_ge 1) hcm_neg.le
    have h2 : co * (o 0 0 - 4 / 31) ≤ co * (oStar + (-16 / 961) * (h - hStar) - 4 / 31) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right o_ge (4 / 31)) hco_neg.le
    have h3 : (co * (-16 / 961) + ch) * (h - 4) ≤
        (co * (-16 / 961) + ch) * (hStar + 4 * (z - zStar) - 4) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right h_ge 4) (by nlinarith)
    have h4 : slope * (z - zStar) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hSlope_neg.le (by linarith)
    dsimp [muAltStar, mu0, slope, cm, co, ch, mStarVal, oStar, hStar, zj] at hcap0 h1 h2 h3 h4 ⊢
    linarith
  · have hmin_zStar : minUserThroughputUp (by norm_num : 0 < 1) p c 1 1 u Q X zStar =
        nodeSlotThroughputUp p ck 1 1 (u 0) (X 0) zStar := by
      rw [minUserThroughputUp_def]; simp [avgUserThroughputUp_def, Q, c]
    have hmin_zj : minUserThroughputUp (by norm_num : 0 < 1) p c 1 1 u Q X zj =
        nodeSlotThroughputUp p ck 1 1 (u 0) (X 0) zj := by
      rw [minUserThroughputUp_def]; simp [avgUserThroughputUp_def, Q, c]
    rw [hmin_zStar, hmin_zj, nodeSlotThroughputUp_def, nodeSlotThroughputUp_def,
      slotThroughputUp_def, slotThroughputUp_def, nodeSlotAvgGain_def, nodeSlotAvgGain_def, hNorm]
    have hgain_zj :
        avgChannelGain p ck (dist3DFromHoriz zj 2) (elevationAngle zj 2) = 33 / 512 := by
      have hd : dist3DFromHoriz zj 2 = Real.sqrt 8 := by
        rw [dist3DFromHoriz_def]; dsimp [zj]; norm_num
      have hd_rpow : ∀ e : ℝ, dist3DFromHoriz zj 2 ^ e = (8 : ℝ) ^ (e / 2) := by
        intro e; rw [hd, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [avgChannelGain_def, hd_rpow, hd_rpow, hAlphaRatio, hBetaRatio]
      dsimp [p, segLos, ck, zj]
      rw [elevationAngle_of_ne_zero 2 (by norm_num), div_self (by norm_num), Real.arctan_one]
      have hexp : Real.exp (-4 * (Real.pi / 4) + Real.pi) = 1 := by ring_nf; exact Real.exp_zero
      rw [hexp]; norm_num
    have hd_zStar : dist3DFromHoriz zStar 2 = Real.sqrt (16 / 3) := by
      rw [dist3DFromHoriz_def]; congr 1
      have hsq : zStar ^ 2 = 4 / 3 := by
        dsimp [zStar, hMin]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hd_zStar_rpow : ∀ e : ℝ, dist3DFromHoriz zStar 2 ^ e = (16 / 3 : ℝ) ^ (e / 2) := by
      intro e; rw [hd_zStar, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have htheta_zStar : elevationAngle zStar 2 = Real.pi / 6 := by
      rw [elevationAngle_of_ne_zero zStar (by norm_num)]; dsimp [zStar, hMin]
      have hdiv : 2 / Real.sqrt 3 / 2 = Real.tan (Real.pi / 6) := by
        rw [Real.tan_pi_div_six]; field_simp [hSqrt3_pos.ne']
      rw [hdiv]; exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hexp_gt : (5 / 2 : ℝ) < Real.exp (-ck.a * elevationAngle zStar 2 + ck.b) := by
      rw [htheta_zStar]; dsimp [ck]
      have harg : -4 * (Real.pi / 6) + Real.pi = Real.pi / 3 := by ring
      rw [harg]
      have h1 : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
      calc (5 / 2 : ℝ) < 2.7182818283 := by norm_num
        _ < Real.exp 1 := Real.exp_one_gt_d9
        _ < Real.exp (Real.pi / 3) := Real.exp_lt_exp.mpr h1
    have hgain_zStar_pos : 0 < avgChannelGain p ck (dist3DFromHoriz zStar 2)
        (elevationAngle zStar 2) := by
      rw [avgChannelGain_def, hd_zStar_rpow, hd_zStar_rpow, hAlphaRatio, hBetaRatio]
      dsimp [p, segLos, segNlos]
      have hp1 : (16 / 3 : ℝ) ^ (((2 : ℝ) - 1) * 2 / 2) = 16 / 3 := by
        rw [show ((2 : ℝ) - 1) * 2 / 2 = 1 by norm_num, Real.rpow_one]
      have hp2 : (16 / 3 : ℝ) ^ ((4 : ℝ) / 2) = (16 / 3) ^ (2 : ℕ) := by
        rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hp1, hp2]; positivity
    have hgain_zStar : avgChannelGain p ck (dist3DFromHoriz zStar 2)
        (elevationAngle zStar 2) < 33 / 512 := by
      rw [avgChannelGain_def, hd_zStar_rpow, hd_zStar_rpow, hAlphaRatio, hBetaRatio]
      dsimp [p, segLos, segNlos]
      have hp1 : (16 / 3 : ℝ) ^ (((2 : ℝ) - 1) * 2 / 2) = 16 / 3 := by
        rw [show ((2 : ℝ) - 1) * 2 / 2 = 1 by norm_num, Real.rpow_one]
      have hp2 : (16 / 3 : ℝ) ^ ((4 : ℝ) / 2) = (16 / 3) ^ (2 : ℕ) := by
        rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hp1, hp2]
      have hdiv_lt : (16 / 3 - 1 / 4 : ℝ) /
          (1 + Real.exp (-ck.a * elevationAngle zStar 2 + ck.b)) < (16 / 3 - 1 / 4) / (7 / 2) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      nlinarith
    refine Real.logb_lt_logb one_lt_two (by positivity) ?_
    rw [hgain_zj]; linarith
  · dsimp [zj]
    have hmin_zj : minUserThroughputUp (by norm_num : 0 < 1) p c 1 1 u Q X 2 = mu0 := by
      rw [minUserThroughputUp_def]; simp only [Finset.univ_unique, Fin.default_eq_zero,
        Finset.inf'_singleton, avgUserThroughputUp_def, Finset.sum_singleton, Nat.cast_one,
        div_one, one_mul, Q, c]
      have haux := auxThroughput_eq_nodeSlotThroughputUp p ck (P := 1) (noiseVar := 1)
        (by norm_num : (0 : ℝ) < 2) (u 0) (X 0)
      dsimp only at haux
      have hF2 : phiF ck.a ck.b (elevationAngle 2 2) = 1 := by
        rw [phiF_def, elevationAngle_of_ne_zero 2 (by norm_num), div_self (by norm_num),
          Real.arctan_one]
        dsimp [ck]; ring_nf; exact Real.exp_zero
      have hW4 : phiW 2 ((p.alphaRatio - 1) * p.los.alpha / 2) p.betaRatio 4 = 4 / 31 := by
        rw [phiW_def, hAlphaRatio, hBetaRatio]; dsimp [p, segLos]; norm_num
      rw [horizDistSq_def, hNorm, hF2] at haux
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h4, hW4] at haux
      exact haux.symm
    rw [hmin_zj]; dsimp [muAltStar]; nlinarith

end Papers.arxiv_1806_05165
