module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Kilian Fatras, and
   Mattia Casotto, "Proximal Splitting Meets Variance Reduction", arXiv:1806.07294 (v2),
   https://arxiv.org/abs/1806.07294v2 (AISTATS 2019, PMLR Vol. 89).
   Original paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1806_07294.VariancePrelims

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Master Recurrence and Lyapunov Decrease Inequality for VR-TOS

Formalizes Appendix C.2: Lemma 11 and Lemma 12 of
Pedregosa–Fatras–Casotto (`arXiv:1806.07294v2`), together with shared analytical bridge lemmas
used across the linear and sublinear convergence proofs.

## Main declarations

* `isBlockSeparableSubdiff_of_isBlockSeparableEReal`: bridge from `IsBlockSeparableEReal` to
  `IsBlockSeparableSubdiff`.
* `isProperConvexLSC_of_real_smooth`, `hasLipschitzGrad_mono`, `q_le_n`,
  `maxEigenvalue_reweightMatrix_le`, `norm_scaledProx_sub_le_maxReweight`,
  `norm_blockProj_scaledProx_sub_sq_le_inner`, `avg_blockProj_norm_sq_eq_weightedNorm`,
  `stepExpect_const_mul`, `stepExpect_sub`: shared regularity, reweighting, expectation, and
  scaled-proximal bounds.
* `stepExpect_master_inequality`: Lemma 11, the single-step
  expected distance recurrence around a fixed point `yStar` of `tosMap` (under the
  support-projection hypothesis `hα`).
* `stepExpect_lyapunov_inequality`: Lemma 12, the single-step
  expected Lyapunov inequality for `lyapunovVal` (under `hα`).
* `exists_counterexample_master_and_lyapunov_unrestricted_mem`: `n = 4` SAGA counterexample
  refuting both Lemma 11 and Lemma 12 when initial/current memory `α` is unrestricted
  (`index.tex:354, 1325, 1418, 2182`).

## Source correspondence

Read against `index.tex` (`arXiv:1806.07294v2`):
Lemma 11 (`index.tex:1503–1621`) and Lemma 12 (`index.tex:1626–1664`).

## Formalization notes

* **Support restriction on memory (`index.tex:354, 1325, 1418, 1503–1513, 1626–1637, 2182`)**:
  Algorithm 2 (`index.tex:354`) and Appendices C/F.1 (`index.tex:1325, 2182`) allow arbitrary
  `α_0 ∈ ℝ^{n×p}`, whereas Lemma 9 (`index.tex:1418`), Lemma 11, and Lemma 12 require
  `P_{T_i} α_i = α_i` (`hα`). Without `hα`, off-support memory terms break both Lemma 11 and
  Lemma 12 as verified by `exists_counterexample_master_and_lyapunov_unrestricted_mem` (see also
  `VariancePrelims.lean`, `LinearConvergence.lean`, and `README.md`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1806_07294

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

section Helpers

/-- Any block-separable extended-real functional `IsBlockSeparableEReal blockOf g` satisfies
`IsBlockSeparableSubdiff blockOf g`. -/
theorem isBlockSeparableSubdiff_of_isBlockSeparableEReal {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] {blockOf : ι → β} {g : EuclideanSpace ℝ ι → EReal}
    (hg : IsBlockSeparableEReal blockOf g) : IsBlockSeparableSubdiff blockOf g := by
  obtain ⟨gB, hgB, hblk, hsum⟩ := hg
  refine isBlockSeparableSubdiff_of_sum blockOf (fun b x ↦ (hgB b).1.ne_bot x) fun x ↦ ?_
  rw [hsum x]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← hblk b x]; simp only [blockProj_def, Finset.mem_singleton]

/-- Lifting a convex `L`-smooth real-valued function to `EReal` satisfies `IsProperConvexLSC`. -/
theorem isProperConvexLSC_of_real_smooth {ι : Type*} [Fintype ι] {L : ℝ}
    {hReal : EuclideanSpace ℝ ι → ℝ} {dh : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hconv : ConvexOn ℝ Set.univ hReal) (hsmooth : TauCeti.HasLipschitzGrad L hReal dh) :
    IsProperConvexLSC (fun x ↦ (hReal x : EReal)) :=
  ⟨TauCeti.isProper_coe hReal, by simpa only [mem_univ, ↓reduceIte] using
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv,
    (EReal.continuous_coe_iff.2 hsmooth.continuous).lowerSemicontinuous⟩

/-- Monotonicity of `TauCeti.HasLipschitzGrad` in the smoothness constant `L₁ ≤ L₂`. -/
theorem hasLipschitzGrad_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) {f : E → ℝ} {df : E → E}
    (hs : TauCeti.HasLipschitzGrad L₁ f df) : TauCeti.HasLipschitzGrad L₂ f df :=
  ⟨hs.nonneg.trans hL, hs.hasFDerivAt, fun x y ↦
    (hs.lipschitz x y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

private lemma reweightMatrix_inv_isSymm {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) : (reweightMatrix blockOf T)⁻¹.IsSymm := by
  rw [reweightMatrix_inv blockOf hcov]; exact Matrix.diagonal_transpose _

private lemma avg_blockProj_inner_eq {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) (u v : EuclideanSpace ℝ ι) :
    stepExpect law.prob (fun draw ↦ ⟪(blockProj blockOf (T draw.1)).toEuclideanLin u, v⟫_ℝ) =
      ⟪u, (reweightMatrix blockOf T)⁻¹.toEuclideanLin v⟫_ℝ := by
  rw [stepExpect_fst_eq_avg law (fun i ↦ ⟪(blockProj blockOf (T i)).toEuclideanLin u, v⟫_ℝ),
    ← sum_inner, ← real_inner_smul_left]
  have hsum : (n : ℝ)⁻¹ • ∑ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin u =
      (reweightMatrix blockOf T)⁻¹.toEuclideanLin u := by
    have hL := congrArg (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin u)
      (avg_blockProj_eq_reweightMatrix_inv blockOf hcov)
    simpa only [Matrix.toEuclideanLin, map_smul, map_sum, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearEquiv.coe_coe] using hL
  rw [hsum, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    (reweightMatrix_inv_isSymm blockOf hcov).eq]

/-- Under `UniformQMemLaw`, the expected squared block-projected norm equals the squared
`D⁻¹`-weighted norm. -/
theorem avg_blockProj_norm_sq_eq_weightedNorm {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q) (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) (u : EuclideanSpace ℝ ι) :
    stepExpect law.prob (fun draw ↦ ‖(blockProj blockOf (T draw.1)).toEuclideanLin u‖ ^ 2) =
      Matrix.weightedNorm (reweightMatrix blockOf T)⁻¹ u ^ 2 := by
  simp_rw [norm_blockProj_toEuclideanLin_sq]
  rw [stepExpect_fst_eq_avg law (fun i ↦ ⟪u, (blockProj blockOf (T i)).toEuclideanLin u⟫_ℝ),
    ← inner_sum, ← real_inner_smul_right,
    Matrix.weightedNorm_sq_of_posSemidef (posDef_reweightMatrix_inv blockOf hcov).posSemidef,
    ← avg_blockProj_eq_reweightMatrix_inv blockOf hcov]
  congr 1; simp only [Matrix.toEuclideanLin, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]

private lemma two_mul_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (a b : E) : 2 * ⟪a, b⟫_ℝ ≤ s * ‖a‖ ^ 2 + s⁻¹ * ‖b‖ ^ 2 := by
  have h0 : 0 ≤ s * (s * ‖a‖ ^ 2 + s⁻¹ * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖) := by
    rw [mul_sub, mul_add, ← mul_assoc s s⁻¹ _, mul_inv_cancel₀ hs.ne', one_mul]
    nlinarith [sq_nonneg (s * ‖a‖ - ‖b‖)]
  have h1 : 2 * ‖a‖ * ‖b‖ ≤ s * ‖a‖ ^ 2 + s⁻¹ * ‖b‖ ^ 2 := by
    linarith [nonneg_of_mul_nonneg_right h0 hs]
  exact (mul_le_mul_of_nonneg_left (real_inner_le_norm a b) (by norm_num)).trans
    (by rwa [← mul_assoc])

/-- Any `UniformQMemLaw n q` satisfies `q ≤ n`. -/
theorem q_le_n (n : ℕ) {q : ℝ} (law : UniformQMemLaw n q) : q ≤ (n : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  let j0 : Fin n := ⟨0, law.n_pos⟩
  have hle : q / (n : ℝ) ≤ 1 := by
    rw [← law.sum_prob_mem_eq_div j0, ← law.sum_prob_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg fun s ↦ law.prob_nonneg s
  exact (div_le_one hn).1 hle

/-- The maximum eigenvalue of `reweightMatrix blockOf T` is bounded by `maxReweight T`. -/
theorem maxEigenvalue_reweightMatrix_le {ι β : Type*} [Nonempty ι] [Fintype ι]
    [DecidableEq ι] [Fintype β] [DecidableEq β] {n : ℕ} (blockOf : ι → β)
    {T : Fin n → Finset β} (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) :
    (posDef_reweightMatrix blockOf hcov).isHermitian.maxEigenvalue ≤ maxReweight T := by
  have hD := posDef_reweightMatrix blockOf hcov
  have hmax : 0 ≤ maxReweight T := zero_le_one.trans (one_le_maxReweight hcov)
  rw [← hD.posSemidef.l2_opNorm_eq_maxEigenvalue, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hmax fun x ↦
    le_of_sq_le_sq ?_ (mul_nonneg hmax (norm_nonneg x))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  simp only [Matrix.toEuclideanCLM_apply, reweightMatrix_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
    mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (blockInvFreq_pos hcov _).le (blockInvFreq_le_maxReweight T _) 2)
    (sq_nonneg _)

/-- Euclidean squared-norm bound on `scaledProx (reweightMatrix blockOf T)⁻¹ γ g`:
`‖z₁ - z₂‖ ^ 2 ≤ maxReweight T * ‖y₁ - y₂‖ ^ 2`. -/
theorem norm_scaledProx_sub_le_maxReweight {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ ι → EReal} (hg : IsProperConvexLSC g) (y₁ y₂ : EuclideanSpace ℝ ι) :
    ‖scaledProx (reweightMatrix blockOf T)⁻¹ γ g y₁ -
        scaledProx (reweightMatrix blockOf T)⁻¹ γ g y₂‖ ^ 2 ≤
      maxReweight T * ‖y₁ - y₂‖ ^ 2 := by
  let D := reweightMatrix blockOf T
  have hD := posDef_reweightMatrix blockOf hcov
  have hDinv := reweightMatrix_inv blockOf hcov
  have hmax_pos : 0 < maxReweight T := zero_lt_one.trans_le (one_le_maxReweight hcov)
  have hb_low := (weightedNorm_diagonal_sq_bounds
    (d := fun c ↦ (blockInvFreq T (blockOf c))⁻¹) (dMin := (maxReweight T)⁻¹) (dMax := 1)
    (inv_pos.2 hmax_pos).le
    (fun c ↦ inv_anti₀ (blockInvFreq_pos hcov _) (blockInvFreq_le_maxReweight T _))
    (fun c ↦ inv_le_one_of_one_le₀ (one_le_blockInvFreq hcov _))
    (scaledProx D⁻¹ γ g y₁ - scaledProx D⁻¹ γ g y₂)).1
  have hb_hi := (weightedNorm_diagonal_sq_bounds
    (d := fun c ↦ (blockInvFreq T (blockOf c))⁻¹) (dMin := (maxReweight T)⁻¹) (dMax := 1)
    (inv_pos.2 hmax_pos).le
    (fun c ↦ inv_anti₀ (blockInvFreq_pos hcov _) (blockInvFreq_le_maxReweight T _))
    (fun c ↦ inv_le_one_of_one_le₀ (one_le_blockInvFreq hcov _)) (y₁ - y₂)).2
  rw [← hDinv] at hb_low hb_hi
  have hfne := weightedNorm_inv_sub_variableMetricProx_le hD hγ hg.1 hg.2.1 hg.2.2 y₁ y₂
  have hfne_sq := pow_le_pow_left₀
    (Matrix.weightedNorm_nonneg (reweightMatrix blockOf T)⁻¹ _) hfne 2
  rw [scaledProx_def, scaledProx_def]
  have hchain : (maxReweight T)⁻¹ * ‖TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g y₁ -
      TauCeti.variableMetricProx (γ⁻¹ • D⁻¹) g y₂‖ ^ 2 ≤ 1 * ‖y₁ - y₂‖ ^ 2 :=
    hb_low.trans (hfne_sq.trans hb_hi)
  have hmul := mul_le_mul_of_nonneg_left hchain hmax_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hmax_pos.ne', one_mul, one_mul] at hmul

/-- Block firm nonexpansiveness for `scaledProx (reweightMatrix blockOf T)⁻¹ γ g`. -/
theorem norm_blockProj_scaledProx_sub_sq_le_inner {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {n : ℕ} (blockOf : ι → β) {T : Fin n → Finset β}
    (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i) {γ : ℝ} (hγ : 0 < γ)
    {g : EuclideanSpace ℝ ι → EReal} (hg : IsProperConvexLSC g)
    (hsep : IsBlockSeparableSubdiff blockOf g) (A : Finset β) (x xTilde : EuclideanSpace ℝ ι) :
    let D := reweightMatrix blockOf T
    let PA := blockProj blockOf A
    let z := scaledProx D⁻¹ γ g x
    let zTilde := scaledProx D⁻¹ γ g xTilde
    ‖PA.toEuclideanLin (z - zTilde)‖ ^ 2 ≤
      ⟪PA.toEuclideanLin (z - zTilde), PA.toEuclideanLin (x - xTilde)⟫_ℝ := by
  intro D PA z zTilde
  dsimp only [D, PA, z, zTilde]
  rw [scaledProx_def, scaledProx_def, reweightMatrix_def, blockProj_def]
  exact norm_blockProj_variableMetricProx_sub_sq_le_inner_blockDiag
    (blockOf := blockOf) (d := fun b ↦ blockInvFreq T b) (fun b ↦ blockInvFreq_pos hcov b)
    hγ hg.1 hg.2.1 hg.2.2 hsep A x xTilde

/-- Scaling linearity of `stepExpect`. -/
theorem stepExpect_const_mul {n : ℕ} (p : Fin n × Finset (Fin n) → ℝ) (c : ℝ)
    (φ : Fin n × Finset (Fin n) → ℝ) :
    stepExpect p (fun s ↦ c * φ s) = c * stepExpect p φ := by
  simp only [stepExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction linearity of `stepExpect`. -/
theorem stepExpect_sub {n : ℕ} (p φ₁ φ₂ : Fin n × Finset (Fin n) → ℝ) :
    stepExpect p (fun s ↦ φ₁ s - φ₂ s) = stepExpect p φ₁ - stepExpect p φ₂ := by
  simp only [stepExpect_def, mul_sub, Finset.sum_sub_distrib]

end Helpers

section MasterAndLyapunov

variable {ι β : Type*} [Nonempty ι] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

private lemma master_ineq_cross_pt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (Δy x xStar z y yStar v PiDStar : E) {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    (hΔ : Δy = P (x - z))
    (hPsymm : ∀ a b, ⟪P a, b⟫_ℝ = ⟪a, P b⟫_ℝ)
    (hPidem : ∀ a, P (P a) = P a)
    (hvP : P v = v) (hPiP : P PiDStar = PiDStar)
    (hg : ‖P (x - xStar)‖ ^ 2 ≤
      ⟪P (x - xStar), (2 : ℝ) • P (z - xStar) - P (y - yStar) - γ • (v - PiDStar)⟫_ℝ) :
    2 * ⟪Δy, y - yStar⟫_ℝ ≤
      ((s - 2) * ‖Δy‖ ^ 2 + (γ ^ 2 / s) * ‖v - PiDStar‖ ^ 2) +
      (-2 * γ * ⟪z - xStar, v - PiDStar⟫_ℝ -
        2 * (⟪z - xStar, P (y - yStar)⟫_ℝ - ‖P (z - xStar)‖ ^ 2)) := by
  have hg_fne : ⟪x - xStar, P (y - yStar)⟫_ℝ ≤
      2 * ⟪P (x - xStar), P (z - xStar)⟫_ℝ - ‖P (x - xStar)‖ ^ 2 -
        γ * ⟪P (x - xStar), v - PiDStar⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      hPsymm (x - xStar) (P (y - yStar)), hPidem (y - yStar)] at hg
    linarith only [hg]
  have hsplit_inner : ⟪Δy, y - yStar⟫_ℝ =
      ⟪x - xStar, P (y - yStar)⟫_ℝ - ⟪z - xStar, P (y - yStar)⟫_ℝ := by
    rw [hΔ, show x - z = (x - xStar) - (z - xStar) by abel, map_sub, inner_sub_left,
      hPsymm, hPsymm]
  have hsq_Δ : ‖Δy‖ ^ 2 =
      ‖P (x - xStar)‖ ^ 2 - 2 * ⟪P (x - xStar), P (z - xStar)⟫_ℝ + ‖P (z - xStar)‖ ^ 2 := by
    rw [hΔ, show x - z = (x - xStar) - (z - xStar) by abel, map_sub, norm_sub_sq_real]
  have hgrad_split : ⟪P (x - xStar), v - PiDStar⟫_ℝ =
      ⟪Δy, v - PiDStar⟫_ℝ + ⟪z - xStar, v - PiDStar⟫_ℝ := by
    have hPz : ⟪P (z - xStar), v - PiDStar⟫_ℝ = ⟪z - xStar, v - PiDStar⟫_ℝ := by
      rw [hPsymm, map_sub, hvP, hPiP]
    rw [show P (x - xStar) = Δy + P (z - xStar) by
      rw [hΔ, ← map_add]; congr 1; abel, inner_add_left, hPz]
  rw [hgrad_split, mul_add] at hg_fne
  have hyoung :
      -2 * (γ * ⟪Δy, v - PiDStar⟫_ℝ) ≤ s * ‖Δy‖ ^ 2 + (γ ^ 2 / s) * ‖v - PiDStar‖ ^ 2 := by
    have hy := two_mul_inner_le_young hs (-Δy) (γ • (v - PiDStar))
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, inner_neg_left,
      inner_smul_right] at hy
    rw [show (γ ^ 2 / s) * ‖v - PiDStar‖ ^ 2 = s⁻¹ * (γ ^ 2 * ‖v - PiDStar‖ ^ 2) by
      rw [div_eq_inv_mul]; ring]
    linarith only [hy]
  have hexp1 : 2 * ⟪Δy, y - yStar⟫_ℝ ≤
      -2 * ‖Δy‖ ^ 2 - 2 * (γ * ⟪Δy, v - PiDStar⟫_ℝ) - 2 * (γ * ⟪z - xStar, v - PiDStar⟫_ℝ) -
        (2 * ⟪z - xStar, P (y - yStar)⟫_ℝ - 2 * ‖P (z - xStar)‖ ^ 2) := by
    linarith only [hg_fne, hsplit_inner, hsq_Δ]
  have hexp3 : ((s - 2) * ‖Δy‖ ^ 2 + (γ ^ 2 / s) * ‖v - PiDStar‖ ^ 2) +
      (-2 * γ * ⟪z - xStar, v - PiDStar⟫_ℝ -
        2 * (⟪z - xStar, P (y - yStar)⟫_ℝ - ‖P (z - xStar)‖ ^ 2)) =
      (s * ‖Δy‖ ^ 2 + (γ ^ 2 / s) * ‖v - PiDStar‖ ^ 2) - 2 * ‖Δy‖ ^ 2 -
        2 * (γ * ⟪z - xStar, v - PiDStar⟫_ℝ) -
        (2 * ⟪z - xStar, P (y - yStar)⟫_ℝ - 2 * ‖P (z - xStar)‖ ^ 2) := by ring
  linarith only [hexp1, hyoung, hexp3]

omit [Nonempty ι] [Fintype β] [DecidableEq β] in
private lemma scaledProx_g_eq_of_tosMap_eq
    {D : Matrix ι ι ℝ} {γ : ℝ} {df : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {g h : EuclideanSpace ℝ ι → EReal} {yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap D γ df g h yStar = yStar) :
    scaledProx D⁻¹ γ h yStar = scaledProx D⁻¹ γ g
      ((2 : ℝ) • scaledProx D⁻¹ γ h yStar - yStar -
        γ • D.toEuclideanLin (df (scaledProx D⁻¹ γ h yStar))) := by
  have htos : yStar - scaledProx D⁻¹ γ h yStar + scaledProx D⁻¹ γ g
      ((2 : ℝ) • scaledProx D⁻¹ γ h yStar - yStar -
        γ • D.toEuclideanLin (df (scaledProx D⁻¹ γ h yStar))) = yStar := by
    simpa only [tosMap_def] using hyStar
  have hsub := eq_sub_of_add_eq' htos
  rw [sub_sub_cancel] at hsub
  exact hsub.symm

omit [Nonempty ι] [Fintype β] [DecidableEq β] in
private lemma master_ineq_cross_stepExpect {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Fin n → E →ₗ[ℝ] E) (Δy x v PiDStar : Fin n → E) (xStar z y yStar dfDiff : E)
    {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    (hΔ : ∀ i, Δy i = P i (x i - z))
    (hPsymm : ∀ i a b, ⟪P i a, b⟫_ℝ = ⟪a, P i b⟫_ℝ)
    (hPidem : ∀ i a, P i (P i a) = P i a)
    (hvP : ∀ i, P i (v i) = v i) (hPiP : ∀ i, P i (PiDStar i) = PiDStar i)
    (hh_fne : stepExpect law.prob (fun draw ↦ ‖P draw.1 (z - xStar)‖ ^ 2) ≤
      stepExpect law.prob (fun draw ↦ ⟪z - xStar, P draw.1 (y - yStar)⟫_ℝ))
    (hg_pt : ∀ i, ‖P i (x i - xStar)‖ ^ 2 ≤
      ⟪P i (x i - xStar), (2 : ℝ) • P i (z - xStar) - P i (y - yStar) -
        γ • (v i - PiDStar i)⟫_ℝ)
    (havg_grad : stepExpect law.prob (fun draw ↦ ⟪z - xStar, v draw.1 - PiDStar draw.1⟫_ℝ) =
      ⟪dfDiff, z - xStar⟫_ℝ) :
    2 * stepExpect law.prob (fun draw ↦ ⟪Δy draw.1, y - yStar⟫_ℝ) ≤
      (s - 2) * stepExpect law.prob (fun draw ↦ ‖Δy draw.1‖ ^ 2) +
        (γ ^ 2 / s) * stepExpect law.prob (fun draw ↦ ‖v draw.1 - PiDStar draw.1‖ ^ 2) -
        2 * γ * ⟪dfDiff, z - xStar⟫_ℝ := by
  have hpt (draw : Fin n × Finset (Fin n)) :
      2 * ⟪Δy draw.1, y - yStar⟫_ℝ ≤
        ((s - 2) * ‖Δy draw.1‖ ^ 2 + (γ ^ 2 / s) * ‖v draw.1 - PiDStar draw.1‖ ^ 2) +
        (-2 * γ * ⟪z - xStar, v draw.1 - PiDStar draw.1⟫_ℝ -
          2 * (⟪z - xStar, P draw.1 (y - yStar)⟫_ℝ - ‖P draw.1 (z - xStar)‖ ^ 2)) :=
    master_ineq_cross_pt (P draw.1) (Δy draw.1) (x draw.1) xStar z y yStar
      (v draw.1) (PiDStar draw.1) hγ hs (hΔ draw.1) (hPsymm draw.1) (hPidem draw.1)
      (hvP draw.1) (hPiP draw.1) (hg_pt draw.1)
  have hmono := stepExpect_mono law.prob_nonneg hpt
  rw [stepExpect_const_mul, stepExpect_add, stepExpect_add, stepExpect_sub,
    stepExpect_const_mul, stepExpect_const_mul, stepExpect_const_mul,
    stepExpect_const_mul, stepExpect_sub, havg_grad] at hmono
  have hr : 0 ≤ 2 * (stepExpect law.prob (fun d ↦ ⟪z - xStar, P d.1 (y - yStar)⟫_ℝ) -
      stepExpect law.prob (fun d ↦ ‖P d.1 (z - xStar)‖ ^ 2)) :=
    mul_nonneg zero_le_two (sub_nonneg.2 hh_fne)
  linarith only [hmono, hr]

omit [Nonempty ι] [Fintype β] in
private lemma master_ineq_hh_fne {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (blockOf : ι → β) (T : Fin n → Finset β) (hcov : ∀ b : β, ∃ i : Fin n, b ∈ T i)
    (h : EuclideanSpace ℝ ι → EReal) (hh : IsProperConvexLSC h) {γ : ℝ} (hγ : 0 < γ)
    (D : Matrix ι ι ℝ) (hD_eq : D = reweightMatrix blockOf T)
    (y yStar z xStar : EuclideanSpace ℝ ι)
    (hz : z = scaledProx D⁻¹ γ h y) (hxStar : xStar = scaledProx D⁻¹ γ h yStar) :
    stepExpect law.prob (fun draw ↦
        ‖(blockProj blockOf (T draw.1)).toEuclideanLin (z - xStar)‖ ^ 2) ≤
      stepExpect law.prob (fun draw ↦
        ⟪z - xStar, (blockProj blockOf (T draw.1)).toEuclideanLin (y - yStar)⟫_ℝ) := by
  subst hD_eq
  have hD := posDef_reweightMatrix blockOf hcov
  have hPsymm (i : Fin n) (a b : EuclideanSpace ℝ ι) :
      ⟪(blockProj blockOf (T i)).toEuclideanLin a, b⟫_ℝ =
        ⟪a, (blockProj blockOf (T i)).toEuclideanLin b⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, (isSymm_blockProj blockOf (T i)).eq]
  have hrhs : stepExpect law.prob (fun draw ↦
        ⟪z - xStar, (blockProj blockOf (T draw.1)).toEuclideanLin (y - yStar)⟫_ℝ) =
      ⟪z - xStar, (reweightMatrix blockOf T)⁻¹.toEuclideanLin (y - yStar)⟫_ℝ := by
    simp_rw [← hPsymm _ (z - xStar) (y - yStar)]
    exact avg_blockProj_inner_eq law blockOf hcov (z - xStar) (y - yStar)
  rw [avg_blockProj_norm_sq_eq_weightedNorm law blockOf hcov (z - xStar), hrhs, hz, hxStar,
    scaledProx_def, scaledProx_def]
  exact weightedNorm_inv_sub_variableMetricProx_sq_le_inner hD hγ hh.1 hh.2.1 hh.2.2 y yStar

omit [Nonempty ι] [Fintype β] in
private lemma master_ineq_hg_pt {n : ℕ} (blockOf : ι → β) (T : Fin n → Finset β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hg : IsProperConvexLSC g)
    (hg_sep : IsBlockSeparableSubdiff blockOf g) {γ : ℝ} (hγ : 0 < γ)
    (D : Matrix ι ι ℝ) (hD_eq : D = reweightMatrix blockOf T)
    (y yStar z xStar : EuclideanSpace ℝ ι) (hxStar_h : xStar = scaledProx D⁻¹ γ h yStar)
    (hyStar : tosMap D γ (smoothGrad dψ dω) g h yStar = yStar)
    {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i)
    (i : Fin n) (v x PiDStar : EuclideanSpace ℝ ι)
    (hv : v = vrtosGradEst blockOf T dψ dω z α i)
    (hx : x = scaledProx D⁻¹ γ g ((2 : ℝ) • z - y - γ • v))
    (hPi : PiDStar = (blockProj blockOf (T i) * D).toEuclideanLin (smoothGrad dψ dω xStar)) :
    ‖(blockProj blockOf (T i)).toEuclideanLin (x - xStar)‖ ^ 2 ≤
      ⟪(blockProj blockOf (T i)).toEuclideanLin (x - xStar),
        (2 : ℝ) • (blockProj blockOf (T i)).toEuclideanLin (z - xStar) -
          (blockProj blockOf (T i)).toEuclideanLin (y - yStar) - γ • (v - PiDStar)⟫_ℝ := by
  subst hD_eq
  have hxStar_eq :
      xStar = scaledProx (reweightMatrix blockOf T)⁻¹ γ g ((2 : ℝ) • xStar - yStar -
        γ • (reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω xStar)) := by
    rw [hxStar_h]; exact scaledProx_g_eq_of_tosMap_eq hyStar
  have hv_proj : (blockProj blockOf (T i)).toEuclideanLin v = v := by
    rw [hv]; exact blockProj_vrtosGradEst_eq blockOf T dψ dω z α i (hα i) (hcov.1 i z)
  have hPiDStar_eq : (blockProj blockOf (T i)).toEuclideanLin
      ((reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω xStar)) = PiDStar := by
    rw [hPi, Matrix.mul_toEuclideanLin_apply]
  have hbf := norm_blockProj_scaledProx_sub_sq_le_inner blockOf hcov.2 hγ hg hg_sep (T i)
    ((2 : ℝ) • z - y - γ • v)
    ((2 : ℝ) • xStar - yStar -
      γ • (reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω xStar))
  dsimp only at hbf
  rw [← hx, ← hxStar_eq] at hbf
  have hrhs_eq :
      (blockProj blockOf (T i)).toEuclideanLin (((2 : ℝ) • z - y - γ • v) -
          ((2 : ℝ) • xStar - yStar -
            γ • (reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω xStar))) =
        (2 : ℝ) • (blockProj blockOf (T i)).toEuclideanLin (z - xStar) -
          (blockProj blockOf (T i)).toEuclideanLin (y - yStar) - γ • (v - PiDStar) := by
    rw [show ((2 : ℝ) • z - y - γ • v) - ((2 : ℝ) • xStar - yStar -
        γ • (reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω xStar)) =
        (2 : ℝ) • (z - xStar) - (y - yStar) -
          γ • (v - (reweightMatrix blockOf T).toEuclideanLin (smoothGrad dψ dω xStar)) by
      simp only [smul_sub]; abel]
    simp only [map_sub, map_smul, hv_proj, hPiDStar_eq]
  exact hbf.trans_eq (by rw [hrhs_eq])

omit [Nonempty ι] [Fintype β] in
private lemma master_ineq_cross_expect {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (blockOf : ι → β) (T : Fin n → Finset β)
    (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hg_sep : IsBlockSeparableSubdiff blockOf g) {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    {y yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) γ (smoothGrad dψ dω) g h yStar = yStar)
    {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i) :
    let D := reweightMatrix blockOf T
    let z := scaledProx D⁻¹ γ h y
    let xStar := scaledProx D⁻¹ γ h yStar
    2 * stepExpect law.prob (fun draw ↦
        ⟪(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y, y - yStar⟫_ℝ) ≤
      (s - 2) * stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) +
        (γ ^ 2 / s) * stepExpect law.prob (fun draw ↦
          ‖vrtosGradEst blockOf T dψ dω z α draw.1 -
            (blockProj blockOf (T draw.1) * D).toEuclideanLin (smoothGrad dψ dω xStar)‖ ^ 2) -
        2 * γ * ⟪smoothGrad dψ dω z - smoothGrad dψ dω xStar, z - xStar⟫_ℝ := by
  intro D z xStar
  set D0 : Matrix ι ι ℝ := D
  set z0 : EuclideanSpace ℝ ι := z
  set xStar0 : EuclideanSpace ℝ ι := xStar
  have hz0 : z0 = scaledProx D0⁻¹ γ h y := rfl
  have hxS0 : xStar0 = scaledProx D0⁻¹ γ h yStar := rfl
  have hD0 : D0 = reweightMatrix blockOf T := rfl
  let P (i : Fin n) := (blockProj blockOf (T i)).toEuclideanLin
  let v (i : Fin n) := vrtosGradEst blockOf T dψ dω z0 α i
  let x (i : Fin n) := scaledProx D0⁻¹ γ g ((2 : ℝ) • z0 - y - γ • v i)
  let Δy (i : Fin n) := P i (x i - z0)
  let PiDStar (i : Fin n) :=
    (blockProj blockOf (T i) * D0).toEuclideanLin (smoothGrad dψ dω xStar0)
  have hP_symm (i : Fin n) (a b : EuclideanSpace ℝ ι) : ⟪P i a, b⟫_ℝ = ⟪a, P i b⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, (isSymm_blockProj blockOf (T i)).eq]
  have hP_idem (i : Fin n) (a : EuclideanSpace ℝ ι) : P i (P i a) = P i a := by
    simp only [P, ← Matrix.mul_toEuclideanLin_apply, blockProj_mul_self]
  have hstep_sub (draw : Fin n × Finset (Fin n)) :
      (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y = Δy draw.1 := by
    rw [vrtosSparseStep_def]; exact add_sub_cancel_left y _
  have hv_proj (i : Fin n) : P i (v i) = v i :=
    blockProj_vrtosGradEst_eq blockOf T dψ dω z0 α i (hα i) (hcov.1 i z0)
  have hPiDStar_proj (i : Fin n) : P i (PiDStar i) = PiDStar i := by
    simp only [P, PiDStar, ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
      blockProj_mul_self]
  have hh_fne : stepExpect law.prob (fun draw ↦ ‖P draw.1 (z0 - xStar0)‖ ^ 2) ≤
      stepExpect law.prob (fun draw ↦ ⟪z0 - xStar0, P draw.1 (y - yStar)⟫_ℝ) :=
    master_ineq_hh_fne law blockOf T hcov.2 h hh hγ D0 hD0 y yStar z0 xStar0 hz0 hxS0
  have hg_pt (i : Fin n) : ‖P i (x i - xStar0)‖ ^ 2 ≤
      ⟪P i (x i - xStar0), (2 : ℝ) • P i (z0 - xStar0) - P i (y - yStar) -
        γ • (v i - PiDStar i)⟫_ℝ :=
    master_ineq_hg_pt blockOf T dψ dω g h hcov hg hg_sep hγ D0 hD0 y yStar z0 xStar0 hxS0
      hyStar hα i (v i) (x i) (PiDStar i) rfl rfl rfl
  have havg_grad :
      stepExpect law.prob (fun draw ↦ ⟪z0 - xStar0, v draw.1 - PiDStar draw.1⟫_ℝ) =
        ⟪smoothGrad dψ dω z0 - smoothGrad dψ dω xStar0, z0 - xStar0⟫_ℝ := by
    have hmul : ((n : ℝ)⁻¹ • ∑ i : Fin n, blockProj blockOf (T i)) * D0 = 1 := by
      rw [hD0, avg_blockProj_eq_reweightMatrix_inv blockOf hcov.2]
      exact Matrix.nonsing_inv_mul _ (posDef_reweightMatrix blockOf hcov.2).det_pos.ne'.isUnit
    have hPiD_avg : (n : ℝ)⁻¹ • ∑ i : Fin n, PiDStar i = smoothGrad dψ dω xStar0 := by
      simpa only [PiDStar, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum,
        LinearMap.smul_apply, LinearMap.sum_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearEquiv.coe_coe, LinearMap.id_apply] using congrArg
        (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin (smoothGrad dψ dω xStar0)) hmul
    rw [stepExpect_fst_eq_avg law (fun i ↦ ⟪z0 - xStar0, v i - PiDStar i⟫_ℝ),
      ← inner_sum, ← real_inner_smul_right, Finset.sum_sub_distrib, smul_sub,
      avg_vrtosGradEst_eq blockOf hcov.2 dψ dω z0 α, hPiD_avg, real_inner_comm]
  have hgoal := master_ineq_cross_stepExpect law P Δy x v PiDStar xStar0 z0 y yStar
    (smoothGrad dψ dω z0 - smoothGrad dψ dω xStar0) hγ hs (fun _ ↦ rfl) hP_symm hP_idem
    hv_proj hPiDStar_proj hh_fne hg_pt havg_grad
  have hfun1 : (fun draw ↦ ⟪(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y,
      y - yStar⟫_ℝ) = fun draw ↦ ⟪Δy draw.1, y - yStar⟫_ℝ :=
    funext fun draw ↦ by rw [hstep_sub draw]
  have hfun2 : (fun draw ↦ ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) =
      fun draw ↦ ‖Δy draw.1‖ ^ 2 :=
    funext fun draw ↦ by rw [hstep_sub draw]
  rw [hfun1, hfun2]
  exact hgoal

private lemma master_ineq_scalar_combine {a yNorm b Ecv Ev hc hv S B hv_c
    s γ β' Lf μ dMax zn : ℝ}
    (hsq : a = yNorm + b + Ecv)
    (hcross : Ecv ≤ (s - 2) * b + Ev - hc)
    (hvar : Ev ≤ hv + (γ ^ 2 / s * (1 + β')) * S - hv_c)
    (hnes : (2 * (γ ^ 2 * β' / s) * μ) * B ≤ hv_c)
    (hsc : 2 * γ * ((Lf - μ) / Lf) * B + (γ / Lf) * S + (γ * μ / dMax) * zn ≤ hc) :
    a ≤ yNorm + (s - 1) * b + hv + (γ ^ 2 / s * (1 + β') - γ / Lf) * S +
      (-2 * (γ ^ 2 * β' / s) * μ - 2 * γ * ((Lf - μ) / Lf)) * B - (γ * μ / dMax) * zn := by
  linarith

/-- **Master recurrence inequality (Lemma 11, `index.tex:1503–1513`).**
Single-step expected distance recurrence for Sparse VR-TOS around any fixed point `yStar` of
`tosMap (reweightMatrix blockOf T) γ (smoothGrad dψ dω) g h`, valid for all `β' > 0` and
`s > 0`. -/
theorem stepExpect_master_inequality {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (blockOf : ι → β) (T : Fin n → Finset β) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
    (ω : EuclideanSpace ℝ ι → ℝ) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hg_sep : IsBlockSeparableSubdiff blockOf g)
    {μψ μω Lψ Lω γ β' s : ℝ} (hμψ : 0 ≤ μψ) (hμω : 0 ≤ μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hLf : 0 < Lψ + maxReweight T * Lω) (hγ : 0 < γ) (hβ : 0 < β') (hs : 0 < s)
    {y yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) γ (smoothGrad dψ dω) g h yStar = yStar)
    {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i)
    {m : Fin n → ℝ}
    (hm : ∀ i : Fin n,
      ‖α i - dψ i (scaledProx (reweightMatrix blockOf T)⁻¹ γ h yStar)‖ ^ 2 ≤
        2 * (Lψ + maxReweight T * Lω) * m i) :
    let D := reweightMatrix blockOf T
    let Lf := Lψ + maxReweight T * Lω
    let μ := μψ + μω
    let dMax := maxReweight T
    let z := scaledProx D⁻¹ γ h y
    let xStar := scaledProx D⁻¹ γ h yStar
    stepExpect law.prob (fun draw ↦
        ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) ≤
      ‖y - yStar‖ ^ 2 +
        (s - 1) * stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) +
        (γ ^ 2 / s) * (1 + β'⁻¹) * 2 * Lf * lyapunovH m +
        (γ ^ 2 / s * (1 + β') - γ / Lf) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖auxSmoothCompGrad blockOf T dψ dω i z -
            auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
        (-2 * (γ ^ 2 * β' / s) * μ - 2 * γ * ((Lf - μ) / Lf)) *
          bregmanDivergence (smoothObj ψ ω) z xStar -
        (γ * μ / dMax) * ‖z - xStar‖ ^ 2 := by
  intro D Lf μ dMax z xStar
  have hsq_exp :
      stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) =
        ‖y - yStar‖ ^ 2 +
          stepExpect law.prob (fun draw ↦
            ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) +
          2 * stepExpect law.prob (fun draw ↦
            ⟪(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y, y - yStar⟫_ℝ) := by
    have hpt (draw : Fin n × Finset (Fin n)) :
        ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2 =
          ‖y - yStar‖ ^ 2 +
            (‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2 +
              2 * ⟪(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y, y - yStar⟫_ℝ) := by
      set δy := (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y
      rw [show (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar = (y - yStar) + δy by
          dsimp only [δy]; abel,
        norm_add_sq_real, real_inner_comm]
      ring
    simp_rw [hpt, stepExpect_add]
    have hconst : stepExpect law.prob (fun _ ↦ ‖y - yStar‖ ^ 2) = ‖y - yStar‖ ^ 2 := by
      simp [stepExpect_def, ← Finset.sum_mul, law.sum_prob_eq_one]
    rw [hconst, stepExpect_const_mul]; ring
  have hcross := master_ineq_cross_expect law blockOf T dψ dω g h hcov hg hh hg_sep
    hγ hs (y := y) hyStar hα
  have hvar := mul_le_mul_of_nonneg_left
    (stepExpect_norm_vrtosGradEst_sub_le law blockOf dω hcov (z := z) hα hm hβ)
    (div_nonneg (sq_nonneg γ) hs.le)
  have hsc := mul_le_mul_of_nonneg_left
    (inner_smoothGrad_sub_ge_auxSmoothCompGrad law.n_pos blockOf hcov hω_sep hμψ hμω
      hψ_sc hω_sc hψ_smooth hω_smooth hLf z xStar)
    (by positivity : 0 ≤ 2 * γ)
  have hnes := mul_le_mul_of_nonneg_left
    (two_mul_bregmanDivergence_le_norm_grad_sub_sq (add_nonneg hμψ hμω)
      (strongConvexOn_smoothObj law.n_pos hψ_sc hω_sc)
      (hasLipschitzGrad_smoothObj law.n_pos hψ_smooth hω_smooth).hasFDerivAt z xStar)
    (mul_nonneg (div_nonneg (sq_nonneg γ) hs.le) hβ.le)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 law.n_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hLf_ne : Lf ≠ 0 := hLf.ne'
  have hlin1 : 2 * γ * (((Lf - μ) / Lf) * bregmanDivergence (smoothObj ψ ω) z xStar +
        (1 / (2 * (n : ℝ) * Lf)) * ∑ i : Fin n, ‖auxSmoothCompGrad blockOf T dψ dω i z -
          auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2 +
        (μ / (2 * dMax)) * ‖z - xStar‖ ^ 2) =
      2 * γ * ((Lf - μ) / Lf) * bregmanDivergence (smoothObj ψ ω) z xStar +
        (γ / Lf) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖auxSmoothCompGrad blockOf T dψ dω i z -
          auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
        (γ * μ / dMax) * ‖z - xStar‖ ^ 2 := by
    field_simp [hn_ne, hLf_ne]
  have hlin2 : (γ ^ 2 / s) * ((1 + β'⁻¹) * 2 * Lf * lyapunovH m +
        (1 + β') * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖auxSmoothCompGrad blockOf T dψ dω i z -
          auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) -
        β' * ‖smoothGrad dψ dω z - smoothGrad dψ dω xStar‖ ^ 2) =
      (γ ^ 2 / s) * (1 + β'⁻¹) * 2 * Lf * lyapunovH m +
        (γ ^ 2 / s * (1 + β')) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖auxSmoothCompGrad blockOf T dψ dω i z -
          auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) -
        (γ ^ 2 / s * β') * ‖smoothGrad dψ dω z - smoothGrad dψ dω xStar‖ ^ 2 := by ring
  have hlin3 : (γ ^ 2 / s * β') * (2 * μ * bregmanDivergence (smoothObj ψ ω) z xStar) =
      (2 * (γ ^ 2 * β' / s) * μ) * bregmanDivergence (smoothObj ψ ω) z xStar := by ring
  rw [hlin1] at hsc; rw [hlin2] at hvar; rw [hlin3] at hnes
  exact master_ineq_scalar_combine hsq_exp hcross hvar hnes hsc

/-- **Lyapunov decrease inequality (Lemma 12, `index.tex:1626–1637`).**
Combines `stepExpect_master_inequality` scaled by `c ≥ 0` with
`stepExpect_lyapunovH_memLyapunovStep_bregman`, valid for all `β' > 0`, `s > 0`, and `c ≥ 0`. -/
theorem stepExpect_lyapunov_inequality {n : ℕ} {q : ℝ} (law : UniformQMemLaw n q)
    (blockOf : ι → β) (T : Fin n → Finset β) (ψ : Fin n → EuclideanSpace ℝ ι → ℝ)
    (ω : EuclideanSpace ℝ ι → ℝ) (dψ : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (dω : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g h : EuclideanSpace ℝ ι → EReal)
    (hcov : IsBlockSupportCover blockOf dψ T) (hω_sep : IsBlockSeparableSmooth blockOf ω dω)
    (hg : IsProperConvexLSC g) (hh : IsProperConvexLSC h)
    (hg_sep : IsBlockSeparableSubdiff blockOf g)
    {μψ μω Lψ Lω γ β' s c : ℝ} (hμψ : 0 ≤ μψ) (hμω : 0 ≤ μω)
    (hψ_sc : ∀ i : Fin n, StrongConvexOn Set.univ μψ (ψ i))
    (hω_sc : StrongConvexOn Set.univ μω ω)
    (hψ_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i))
    (hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω)
    (hLf : 0 < Lψ + maxReweight T * Lω) (hγ : 0 < γ) (hβ : 0 < β') (hs : 0 < s) (hc : 0 ≤ c)
    {y yStar : EuclideanSpace ℝ ι}
    (hyStar : tosMap (reweightMatrix blockOf T) γ (smoothGrad dψ dω) g h yStar = yStar)
    {α : Fin n → EuclideanSpace ℝ ι}
    (hα : ∀ i : Fin n, (blockProj blockOf (T i)).toEuclideanLin (α i) = α i)
    {m : Fin n → ℝ}
    (hm : ∀ i : Fin n,
      ‖α i - dψ i (scaledProx (reweightMatrix blockOf T)⁻¹ γ h yStar)‖ ^ 2 ≤
        2 * (Lψ + maxReweight T * Lω) * m i) :
    let D := reweightMatrix blockOf T
    let Lf := Lψ + maxReweight T * Lω
    let μ := μψ + μω
    let dMax := maxReweight T
    let z := scaledProx D⁻¹ γ h y
    let xStar := scaledProx D⁻¹ γ h yStar
    stepExpect law.prob (fun draw ↦
        lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
          (memLyapunovStep ψ ω z xStar draw.2 m)) ≤
      lyapunovVal c y yStar m +
        c * (s - 1) * stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) +
        (2 * Lf * c * γ ^ 2 / s * (1 + β'⁻¹) - q / (n : ℝ)) * lyapunovH m +
        c * (γ ^ 2 / s * (1 + β') - γ / Lf) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖auxSmoothCompGrad blockOf T dψ dω i z -
            auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
        (-2 * (c * γ ^ 2 * β' / s) * μ - 2 * c * γ * ((Lf - μ) / Lf) + q / (n : ℝ)) *
          bregmanDivergence (smoothObj ψ ω) z xStar -
        c * (γ * μ / dMax) * ‖z - xStar‖ ^ 2 := by
  intro D Lf μ dMax z xStar
  have hmst := mul_le_mul_of_nonneg_left
    (stepExpect_master_inequality law blockOf T ψ ω dψ dω g h hcov hω_sep hg hh hg_sep
      hμψ hμω hψ_sc hω_sc hψ_smooth hω_smooth hLf hγ hβ hs (y := y) hyStar hα hm) hc
  have hH := stepExpect_lyapunovH_memLyapunovStep_bregman law z xStar
    (fun j ↦ ((hψ_smooth j).hasFDerivAt xStar).differentiableAt)
    (hω_smooth.hasFDerivAt xStar).differentiableAt m
  have hexp_eq :
      stepExpect law.prob (fun draw ↦
          lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
            (memLyapunovStep ψ ω z xStar draw.2 m)) =
        c * stepExpect law.prob (fun draw ↦
            ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) +
          stepExpect law.prob (fun draw ↦ lyapunovH (memLyapunovStep ψ ω z xStar draw.2 m)) := by
    simp_rw [lyapunovVal_def]
    rw [stepExpect_add]; congr 1
    simp only [stepExpect_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp_eq, hH, lyapunovVal_def]
  exact (add_le_add hmst le_rfl).trans_eq (by ring)

/-- **Counterexample to unrestricted-memory Lemma 11 (`index.tex:1503–1513`) and Lemma 12
(`index.tex:1626–1637`) without `hα`.**
On `EuclideanSpace ℝ (Fin 2)` with `n = 4`, `sagaMemLaw`, `T = ![{0}, {0}, {0}, {0, 1}]`
(`maxReweight T = 4`), `ψ_0..ψ_2(x) = (1 / 2) (x 0)^2`, `ψ_3(x) = (1 / 2) ‖x‖^2` (`μψ = 0`,
`Lψ = 1`), `ω(x) = (1 / 2) ‖x‖^2` (`μω = 1`, `Lω = 1`, `Lf = 5`), `g = h = 0`, `γ = 1 / 15`,
`s = 1`, `β' = 2`, `c = 1`, `y = yStar = 0`, and `α = ![e1, e1, e1, 0]` (`e1 = ![0, 1]`):
all hypotheses other than `hα` hold, Lemma 11 gives `RHS = 1 / 200 < 1 / 100 = LHS`, and
Lemma 12 gives `RHS = 49 / 800 < 53 / 800 = LHS`. -/
theorem exists_counterexample_master_and_lyapunov_unrestricted_mem :
    let blockOf : Fin 2 → Fin 2 := id
    let T : Fin 4 → Finset (Fin 2) := ![{0}, {0}, {0}, {0, 1}]
    let law := sagaMemLaw (n := 4) (by decide)
    let ψ : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i.val < 3 then (1 / 2 : ℝ) * (x 0) ^ 2 else (1 / 2 : ℝ) * ‖x‖ ^ 2
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let dψ : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i x ↦ if i.val < 3 then WithLp.toLp 2 ![x 0, 0] else x
    let dω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ 0
    let μψ : ℝ := 0; let μω : ℝ := 1; let Lψ : ℝ := 1; let Lω : ℝ := 1
    let Lf := Lψ + maxReweight T * Lω
    let μ := μψ + μω
    let γ : ℝ := 1 / (3 * Lf); let β' : ℝ := 2; let s : ℝ := 1; let c : ℝ := 1
    let y : EuclideanSpace ℝ (Fin 2) := 0; let yStar : EuclideanSpace ℝ (Fin 2) := 0
    let D := reweightMatrix blockOf T
    let z := scaledProx D⁻¹ γ h y; let xStar := scaledProx D⁻¹ γ h yStar
    let dMax := maxReweight T
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let α : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e1, e1, e1, 0]
    let m : Fin 4 → ℝ := fun i ↦ (1 / (2 * Lf)) * ‖α i - dψ i xStar‖ ^ 2
    maxReweight T = 4 ∧
      IsBlockSupportCover blockOf dψ T ∧
      IsBlockSeparableSmooth blockOf ω dω ∧
      IsProperConvexLSC g ∧
      IsProperConvexLSC h ∧
      HasRelintQualification g h ∧
      IsBlockSeparableSubdiff blockOf g ∧
      (∀ i : Fin 4, StrongConvexOn Set.univ μψ (ψ i)) ∧
      StrongConvexOn Set.univ μω ω ∧
      (∀ i : Fin 4, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i)) ∧
      TauCeti.HasLipschitzGrad Lω ω dω ∧
      tosMap D γ (smoothGrad dψ dω) g h yStar = yStar ∧
      (∀ i : Fin 4, ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i) ∧
      (‖y - yStar‖ ^ 2 +
        (s - 1) * stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) +
        (γ ^ 2 / s) * (1 + β'⁻¹) * 2 * Lf * lyapunovH m +
        (γ ^ 2 / s * (1 + β') - γ / Lf) * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
          ‖auxSmoothCompGrad blockOf T dψ dω i z -
            auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
        (-2 * (γ ^ 2 * β' / s) * μ - 2 * γ * ((Lf - μ) / Lf)) *
          bregmanDivergence (smoothObj ψ ω) z xStar -
        (γ * μ / dMax) * ‖z - xStar‖ ^ 2) <
        stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) ∧
      (lyapunovVal c y yStar m +
        c * (s - 1) * stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) +
        (2 * Lf * c * γ ^ 2 / s * (1 + β'⁻¹) - 1 / (4 : ℝ)) * lyapunovH m +
        c * (γ ^ 2 / s * (1 + β') - γ / Lf) * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
          ‖auxSmoothCompGrad blockOf T dψ dω i z -
            auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
        (-2 * (c * γ ^ 2 * β' / s) * μ - 2 * c * γ * ((Lf - μ) / Lf) + 1 / (4 : ℝ)) *
          bregmanDivergence (smoothObj ψ ω) z xStar -
        c * (γ * μ / dMax) * ‖z - xStar‖ ^ 2) <
        stepExpect law.prob (fun draw ↦
          lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
            (memLyapunovStep ψ ω z xStar draw.2 m)) := by
  intro blockOf T law ψ ω dψ dω g h μψ μω Lψ Lω Lf μ γ β' s c y yStar D z xStar dMax e1 α m
  have hd0 : blockInvFreq T 0 = 1 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 4 ↦ (0 : Fin 2) ∈ T i) =
      Finset.univ by ext i; fin_cases i <;> simp [T]]
    simp
  have hd1 : blockInvFreq T 1 = 4 := by
    rw [blockInvFreq_def, show Finset.univ.filter (fun i : Fin 4 ↦ (1 : Fin 2) ∈ T i) = {3} by
      ext i; fin_cases i <;> simp [T]]
    simp
  have hdMax : maxReweight T = 4 := by
    rw [maxReweight_def, dite_eq_left Finset.univ_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
    · fin_cases b
      · exact hd0.le.trans (by norm_num)
      · exact hd1.le
    · exact hd1.symm.le.trans (Finset.le_sup' (blockInvFreq T) (Finset.mem_univ (1 : Fin 2)))
  have hLf_eq : Lf = 5 := by dsimp only [Lf, Lψ, Lω]; rw [hdMax]; norm_num
  have hγ_eq : γ = 1 / 15 := by dsimp only [γ]; rw [hLf_eq]; norm_num
  have hγ_pos : 0 < γ := by rw [hγ_eq]; norm_num
  have hcov : IsBlockSupportCover blockOf dψ T := by
    refine ⟨fun i x ↦ ?_, fun b ↦ ⟨3, by fin_cases b <;> simp [T]⟩⟩
    fin_cases i <;>
      · ext c₀; rw [blockProj_toEuclideanLin_apply]; fin_cases c₀ <;> simp [T, blockOf, dψ]
  have hω_smooth : TauCeti.HasLipschitzGrad Lω ω dω := by
    simpa only [one_smul] using
      TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_conv : ConvexOn ℝ Set.univ ω := by
    simpa only [ω, one_div] using
      TauCeti.convexOn_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hω_sep : IsBlockSeparableSmooth blockOf ω dω := by
    refine ⟨hω_smooth.hasFDerivAt, fun b x ↦ (1 / 2 : ℝ) * (x b) ^ 2, fun b x ↦ ?_, fun x ↦ ?_⟩
    · fin_cases b <;> simp [blockOf]
    · simp only [ω, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
  have h0_smooth : TauCeti.HasLipschitzGrad (0 : ℝ) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
      fun _ ↦ 0 := ⟨le_rfl, fun x ↦ by simpa using hasFDerivAt_const (0 : ℝ) x, fun _ _ ↦ by simp⟩
  have hg : IsProperConvexLSC g :=
    isProperConvexLSC_of_real_smooth (convexOn_const (0 : ℝ) convex_univ) h0_smooth
  have hh : IsProperConvexLSC h := hg
  have hqual : HasRelintQualification g h := by
    rw [hasRelintQualification_iff,
      show {x : EuclideanSpace ℝ (Fin 2) | g x ≠ ⊤} = Set.univ from
        Set.eq_univ_iff_forall.2 (fun _ ↦ by simp [g])]
    exact ⟨0, interior_subset_intrinsicInterior (by simp),
      interior_subset_intrinsicInterior (by simp)⟩
  have hg_sep : IsBlockSeparableSubdiff blockOf g := by
    have hfd (x : EuclideanSpace ℝ (Fin 2)) :
        HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) (innerSL ℝ (0 : _)) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_fderiv (by ext v; simp)
    rw [isBlockSeparableSubdiff_iff]
    intro z0 zT u0 uT hu0 huT b
    have h1 : u0 = 0 := by
      rwa [show g = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
        TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
          (convexOn_const (0 : ℝ) convex_univ) (hfd z0)] at hu0
    have h2 : uT = 0 := by
      rwa [show g = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
        TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
          (convexOn_const (0 : ℝ) convex_univ) (hfd zT)] at huT
    simp [h1, h2]
  have hψ_sc : ∀ i : Fin 4, StrongConvexOn Set.univ μψ (ψ i) := by
    intro i; refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    dsimp only [μψ]; rw [zero_div, zero_mul, mul_zero, sub_zero]
    by_cases hi : i.val < 3
    · simp only [ψ, hi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]
    · simp only [ψ, hi, ↓reduceIte]
      have hc := hω_conv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb (by linarith)
      simpa only [smul_eq_mul] using hc
  have hω_sc : StrongConvexOn Set.univ μω ω := by
    simpa only [ω, μω, one_div] using
      TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
  have hψ_smooth : ∀ i : Fin 4, TauCeti.HasLipschitzGrad Lψ (ψ i) (dψ i) := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
    have hp0 (x : EuclideanSpace ℝ (Fin 2)) : p0 x = x 0 := by
      simp [p0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    intro i; by_cases hi : i.val < 3
    · refine ⟨by norm_num [Lψ], fun x ↦ ?_, fun x w ↦ ?_⟩
      · simp only [ψ, dψ, hi, ↓reduceIte]
        have hd := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
        simpa only [hp0] using hd.congr_fderiv
          (by ext v; simp [hp0, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring)
      · simp only [dψ, hi, ↓reduceIte, Lψ, one_mul]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp [PiLp.sub_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (x 1 - w 1)]
    · simpa only [ψ, dψ, hi, ↓reduceIte, Lψ] using hω_smooth
  have hdψ0 (i : Fin 4) : dψ i 0 = 0 := by
    ext c₀; by_cases hi : i.val < 3 <;> fin_cases c₀ <;> simp [dψ, hi]
  have hsg0 : smoothGrad dψ dω 0 = 0 := by
    ext c₀; fin_cases c₀ <;> simp [smoothGrad_def, TauCeti.finiteSumGrad_def, hdψ0, dω]
  have hDinv_pos : D⁻¹.PosDef := posDef_reweightMatrix_inv blockOf hcov.2
  have hprox_zero (w : EuclideanSpace ℝ (Fin 2)) :
      scaledProx D⁻¹ γ (fun _ ↦ (0 : EReal)) w = w := by
    symm
    rw [eq_scaledProx_iff_mem_subdifferential hDinv_pos hγ_pos hg.1 hg.2.1 hg.2.2]
    have hfd : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) (innerSL ℝ (0 : _)) w :=
      (hasFDerivAt_const (0 : ℝ) w).congr_fderiv (by ext v; simp)
    change _ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ ((0 : ℝ) : EReal)) w
    rw [TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ 0)
      (convexOn_const (0 : ℝ) convex_univ) hfd]
    simp
  have hz0 : z = 0 := by dsimp only [z]; rw [show h = fun _ ↦ (0 : EReal) from rfl, hprox_zero]
  have hxS0 : xStar = 0 := by
    dsimp only [xStar]; rw [show h = fun _ ↦ (0 : EReal) from rfl, hprox_zero]
  have htos : tosMap D γ (smoothGrad dψ dω) g h yStar = yStar := by
    rw [tosMap_def, show g = fun _ ↦ (0 : EReal) from rfl, show h = fun _ ↦ (0 : EReal) from rfl]
    dsimp only
    rw [hprox_zero yStar, show yStar = 0 from rfl, hsg0, map_zero, smul_zero, sub_self, smul_zero,
      sub_self, hprox_zero 0, add_zero]
  have hm_le (i : Fin 4) : ‖α i - dψ i xStar‖ ^ 2 ≤ 2 * Lf * m i := by
    dsimp only [m]; rw [← mul_assoc, mul_one_div_cancel (by rw [hLf_eq]; norm_num), one_mul]
  have hH : lyapunovH m = 3 / 40 := by
    have he1_sq : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e1]
    rw [lyapunovH_def, Fin.sum_univ_four]
    have hm_val (i : Fin 4) : m i = if i.val < 3 then 1 / 10 else 0 := by
      fin_cases i <;> simp [m, hxS0, hdψ0, α, he1_sq, hLf_eq] <;> norm_num
    rw [hm_val 0, hm_val 1, hm_val 2, hm_val 3]; norm_num
  have hD_diag : D = Matrix.diagonal (fun c₀ : Fin 2 ↦ if c₀ = 0 then (1 : ℝ) else 4) := by
    dsimp only [D]; rw [reweightMatrix_def]; ext a b
    fin_cases a <;> fin_cases b <;> simp [blockOf, hd0, hd1]
  have hmem : memAvg α = WithLp.toLp 2 ![0, 3 / 4] := by
    rw [memAvg_def, Fin.sum_univ_four]; ext c₀; fin_cases c₀
    · simp [α, e1]
    · simp [α, e1]; norm_num
  have hy_step (draw : Fin 4 × Finset (Fin 4)) :
      (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 =
        if draw.1.val < 3 then 0 else WithLp.toLp 2 ![0, -(1 / 5 : ℝ)] := by
    rw [vrtosSparseStep_def]; dsimp only
    rw [← show z = scaledProx (reweightMatrix blockOf T)⁻¹ γ h y from rfl, hz0,
      show g = fun _ ↦ (0 : EReal) from rfl, show reweightMatrix blockOf T = D from rfl,
      hprox_zero]
    have hv : vrtosGradEst blockOf T dψ dω 0 α draw.1 =
        if draw.1.val < 3 then -e1 else WithLp.toLp 2 ![0, 3] := by
      rw [vrtosGradEst_def, hdψ0, show dω 0 = 0 from rfl, add_zero,
        show reweightMatrix blockOf T = D from rfl, hD_diag, hmem]
      rcases draw with ⟨i, J⟩; dsimp only
      fin_cases i
      · ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
          blockProj_toEuclideanLin_apply]
        fin_cases c₀ <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      · ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
          blockProj_toEuclideanLin_apply]
        fin_cases c₀ <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      · ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
          blockProj_toEuclideanLin_apply]
        fin_cases c₀ <;> simp [T, blockOf, α, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
      · ext c₀; rw [zero_sub, PiLp.add_apply, PiLp.neg_apply, Matrix.mul_toEuclideanLin_apply,
          blockProj_toEuclideanLin_apply]
        fin_cases c₀
        · simp [T, blockOf, α, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        · simp [T, blockOf, α, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
          norm_num
    rw [hv, show y = 0 from rfl, smul_zero, sub_self, zero_sub, zero_add, sub_zero]
    split_ifs with hi
    · ext c₀; rw [map_neg, map_smul, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        blockProj_toEuclideanLin_apply]
      have hT : T draw.1 = {0} := by
        rcases draw with ⟨i, _⟩; fin_cases i <;> simp_all [T]
      fin_cases c₀ <;> simp [hT, blockOf, e1]
    · have hi3 : draw.1 = 3 := by rcases draw with ⟨i, _⟩; fin_cases i <;> simp_all
      ext c₀; rw [map_neg, map_smul, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        blockProj_toEuclideanLin_apply]
      fin_cases c₀
      · simp [hi3, T, blockOf]
      · simp [hi3, T, blockOf, hγ_eq]; norm_num
  have hEy_sq : stepExpect law.prob (fun draw ↦
      ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) = 1 / 100 := by
    simp_rw [hy_step]
    rw [stepExpect_fst_eq_avg law (fun i ↦
        ‖(if i.val < 3 then (0 : EuclideanSpace ℝ (Fin 2)) else WithLp.toLp 2 ![0, -(1 / 5 : ℝ)]) -
          yStar‖ ^ 2),
      Fin.sum_univ_four]
    have h012 (i : Fin 4) (hi : i.val < 3) :
        ‖(if i.val < 3 then (0 : EuclideanSpace ℝ (Fin 2)) else WithLp.toLp 2 ![0, -(1 / 5 : ℝ)]) -
          yStar‖ ^ 2 = 0 := by simp [hi, yStar]
    have h3 : ‖(if (3 : Fin 4).val < 3 then (0 : EuclideanSpace ℝ (Fin 2))
        else WithLp.toLp 2 ![0, -(1 / 5 : ℝ)]) - yStar‖ ^ 2 = 1 / 25 := by
      simp only [show ¬((3 : Fin 4).val < 3) by decide, ↓reduceIte, show yStar = 0 from rfl,
        sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    rw [h012 0 (by decide), h012 1 (by decide), h012 2 (by decide), h3]; norm_num
  have hRHS_master : (‖y - yStar‖ ^ 2 +
      (s - 1) * stepExpect law.prob (fun draw ↦
        ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) +
      (γ ^ 2 / s) * (1 + β'⁻¹) * 2 * Lf * lyapunovH m +
      (γ ^ 2 / s * (1 + β') - γ / Lf) * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
        ‖auxSmoothCompGrad blockOf T dψ dω i z -
          auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
      (-2 * (γ ^ 2 * β' / s) * μ - 2 * γ * ((Lf - μ) / Lf)) *
        bregmanDivergence (smoothObj ψ ω) z xStar -
      (γ * μ / dMax) * ‖z - xStar‖ ^ 2) = 1 / 200 := by
    rw [hz0, hxS0]
    simp only [show y = 0 from rfl, show yStar = 0 from rfl, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, Finset.sum_const_zero, add_zero,
      bregmanDivergence_self, hH, hLf_eq, hγ_eq]
    norm_num [s, β']
  have hLHS_lyap : stepExpect law.prob (fun draw ↦
      lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
        (memLyapunovStep ψ ω z xStar draw.2 m)) = 53 / 800 := by
    have hsum : stepExpect law.prob (fun draw ↦
        lyapunovVal c (vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 yStar
          (memLyapunovStep ψ ω z xStar draw.2 m)) =
        stepExpect law.prob (fun draw ↦
          ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - yStar‖ ^ 2) +
        stepExpect law.prob (fun draw ↦ lyapunovH (memLyapunovStep ψ ω z xStar draw.2 m)) := by
      simp_rw [lyapunovVal_def, c, one_mul]; rw [stepExpect_add]
    have hHstep : stepExpect law.prob (fun draw ↦
        lyapunovH (memLyapunovStep ψ ω z xStar draw.2 m)) = 9 / 160 := by
      rw [stepExpect_lyapunovH_memLyapunovStep_bregman law z xStar
          (fun j ↦ ((hψ_smooth j).hasFDerivAt xStar).differentiableAt)
          (hω_smooth.hasFDerivAt xStar).differentiableAt m,
        hz0, hxS0, bregmanDivergence_self, mul_zero, zero_add, hH]
      norm_num
    rw [hsum, hEy_sq, hHstep]; norm_num
  have hRHS_lyap : (lyapunovVal c y yStar m +
      c * (s - 1) * stepExpect law.prob (fun draw ↦
        ‖(vrtosSparseStep blockOf T dψ dω g h γ (y, α) draw).1 - y‖ ^ 2) +
      (2 * Lf * c * γ ^ 2 / s * (1 + β'⁻¹) - 1 / (4 : ℝ)) * lyapunovH m +
      c * (γ ^ 2 / s * (1 + β') - γ / Lf) * ((4 : ℝ)⁻¹ * ∑ i : Fin 4,
        ‖auxSmoothCompGrad blockOf T dψ dω i z -
          auxSmoothCompGrad blockOf T dψ dω i xStar‖ ^ 2) +
      (-2 * (c * γ ^ 2 * β' / s) * μ - 2 * c * γ * ((Lf - μ) / Lf) + 1 / (4 : ℝ)) *
        bregmanDivergence (smoothObj ψ ω) z xStar -
      c * (γ * μ / dMax) * ‖z - xStar‖ ^ 2) = 49 / 800 := by
    rw [hz0, hxS0, lyapunovVal_def]
    simp only [show y = 0 from rfl, show yStar = 0 from rfl, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, Finset.sum_const_zero, add_zero,
      bregmanDivergence_self, hH, hLf_eq, hγ_eq]
    norm_num [s, β', c]
  refine ⟨hdMax, hcov, hω_sep, hg, hh, hqual, hg_sep, hψ_sc, hω_sc, hψ_smooth, hω_smooth,
    htos, hm_le, ?_, ?_⟩
  · rw [hRHS_master, hEy_sq]; norm_num
  · rw [hRHS_lyap, hLHS_lyap]; norm_num

end MasterAndLyapunov

end Papers.arxiv_1806_07294

end

end
