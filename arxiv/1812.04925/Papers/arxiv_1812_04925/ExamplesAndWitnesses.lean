module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925 (v2), https://arxiv.org/abs/1812.04925. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04925.MontelCompleteness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexample to Constant in Eq. (10) (`main.tex:346`) and Non-Vacuity Witnesses

Formalization of:
1. A concrete counterexample (`counterexample_stau_constant`) and negated universal quantification
   (`not_forall_rieszMeanSupNorm_le_unrepaired`) showing that the unrepaired inequality in
   Proposition 3.4, Eq. (10) (`main.tex:346`),
   $$\sup_{x \ge 0} \|R_x^k(D)\|_\infty \le \frac{e}{\pi} \frac{\Gamma(k+1)}{k} \|D\|_\infty,$$
   fails at $k = 1$ (and for $k$ near $1$) on $\lambda_n = n$, $D(s) = 1$, where the left-hand side
   is $1$ and the right-hand side is $e/\pi < 1$ (missing the factor $k + 1$ from
   $\int_{-\infty}^\infty (\max(x^{-1}, |y|))^{-(1+k)}\,dy = 2\frac{k+1}{k} x^k$).
2. Unconditional non-degenerate witnesses confirming non-vacuity of the main definitions and
   theorems across the package:
   - `dirichletOne`, `dirichletGeom`, `dirichletGeomDInfty` in
     $\mathcal{D}_\infty^{ext}((n))$ and $\mathcal{D}_\infty((n))$
   - `witness_norm_partialSumOp_le_dirichletGeom` (Theorem 3.2)
   - `witness_hasBohrProperty_lamLog_via_keylemma` (Remark 3.3)
   - `dirichletOneHomogWitness` (`DInftyOneHomog`)
   - `witness_montel_theorem` (Theorem 4.10)
   - `abscissaUnifConv_natCast_one_nonneg`, `abscissaRieszUnif_natCast_one_nonneg` (witnesses for
     non-negativity hypotheses in the Bohr–Cahen equality theorems)

## Main declarations

- `isFrequency_natCast`, `dirichletOne`, `counterexample_stau_constant`,
  `not_forall_rieszMeanSupNorm_le_unrepaired`
- `dirichletGeom`, `dirichletGeom_norm_pos`, `dirichletGeomDInfty`, `dirichletGeomDInfty_norm_pos`
- `witness_norm_partialSumOp_le_dirichletGeom`, `witness_hasBohrProperty_lamLog_via_keylemma`
- `dirichletOneHomogWitness`, `dirichletOneHomogWitness_norm_pos`, `witness_montel_theorem`
- `abscissaUnifConv_natCast_one_nonneg`, `abscissaRieszUnif_natCast_one_nonneg`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v2`), Section 3 (Theorem 3.2, Remark 3.3, Proposition 3.4 /
  Eq. (10), lines 324–368).

## Formalization notes

- Proposition 3.4 / Eq. (10) (`main.tex:346`) and proof of Theorem 3.2 (`main.tex:366`): verified
  not to hold with factor $\frac{e}{\pi}$ instead of $\frac{e(k+1)}{\pi}$ by
  `counterexample_stau_constant` and `not_forall_rieszMeanSupNorm_le_unrepaired`.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology

/-- The natural frequency sequence $\lambda_n = n$ ($n \in \mathbb{N}$). -/
lemma isFrequency_natCast : IsFrequency (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨fun _ _ h ↦ Nat.cast_lt.mpr h, by simp, tendsto_natCast_atTop_atTop⟩

/-- The constant Dirichlet series $D(s) = 1 = 1 \cdot e^{-0 \cdot s}$ in
$\mathcal{D}_\infty^{ext}((n))$. -/
noncomputable def dirichletOne : DInftyExt (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨fun n ↦ if n ≤ 0 then 1 else 0,
    inDInftyExt_finset_trunc isFrequency_natCast (fun _ ↦ 1) 0⟩

lemma dirichletOne_extFun_eqOn :
    EqOn dirichletOne.extFun (fun _ ↦ 1) rightHalfPlane := by
  intro s hs
  have h1 := partialSumOp_extFun_eqOn isFrequency_natCast 0 dirichletOne hs
  have h2 : partialSumOp isFrequency_natCast 0 dirichletOne = dirichletOne := by
    apply Subtype.ext; ext n; rw [partialSumOp_def]; simp [dirichletOne]
  rw [h2] at h1
  simpa [dirichletOne, partialSum_def, dirichletTerm_def] using h1

lemma dirichletOne_norm_eq_one : dirichletOne.norm = 1 := by
  refine le_antisymm ?_ ?_
  · refine dirichletOne.norm_le_of_forall_norm_le zero_le_one fun s hs ↦ ?_
    rw [dirichletOne_extFun_eqOn hs]; simp
  · have h1 := dirichletOne.norm_extFun_apply_le (show (1 : ℂ) ∈ rightHalfPlane by simp)
    rw [dirichletOne_extFun_eqOn (by simp)] at h1
    simpa using h1

/-- **Counterexample to unrepaired Proposition 3.4 / Eq. (10) (`main.tex:346`)**: for
$\lambda_n = n$, $D(s) = 1 \in \mathcal{D}_\infty^{ext}((n))$, $k = 1$, and $x = 1$,
$$\|R_1^1(D)\|_\infty = 1 > \frac{e}{\pi} = \frac{e}{\pi} \frac{\Gamma(2)}{1} \|D\|_\infty.$$ -/
theorem counterexample_stau_constant :
    ¬ (rieszMeanSupNorm (fun n : ℕ ↦ (n : ℝ)) dirichletOne.1 1 1 ≤
      (Real.exp 1 / Real.pi) * (Real.Gamma (1 + 1) / 1) * dirichletOne.norm) := by
  have hmean_ge : 1 ≤ rieszMeanSupNorm (fun n : ℕ ↦ (n : ℝ)) dirichletOne.1 1 1 := by
    have h1 := norm_rieszMean_apply_le_supNorm isFrequency_natCast dirichletOne.1 zero_le_one 1
      (show (1 : ℂ) ∈ rightHalfPlane by simp)
    have hval : rieszMean (fun n : ℕ ↦ (n : ℝ)) dirichletOne.1 1 1 1 = 1 := by
      rw [rieszMean_of_pos _ _ _ zero_lt_one]
      have hfilt : (Finset.range (rieszIndexBound (fun n : ℕ ↦ (n : ℝ)) 1)).filter
          (fun n : ℕ ↦ (n : ℝ) < 1) = {0} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hn⟩; have : n < 1 := by exact_mod_cast hn
          omega
        · rintro rfl
          exact ⟨rieszIndexBound_spec isFrequency_natCast 1 (by norm_num), by norm_num⟩
      rw [hfilt]
      simp [dirichletOne, dirichletTerm_def]
    rw [hval, norm_one] at h1
    exact h1
  have hgam : Real.Gamma (1 + 1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  rw [hgam, dirichletOne_norm_eq_one, div_one, mul_one, mul_one]
  push Not
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hdiv_lt : Real.exp 1 / Real.pi < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Negated universal statement corresponding to Proposition 3.4 / Eq. (10) (`main.tex:346`)
without the missing $(k + 1)$ factor. -/
theorem not_forall_rieszMeanSupNorm_le_unrepaired :
    ¬ ∀ (lam : ℕ → ℝ) (_hlam : IsFrequency lam) (D : DInftyExt lam) {k : ℝ},
      0 < k → ∀ x : ℝ, 0 ≤ x →
      rieszMeanSupNorm lam D.1 k x ≤
        (Real.exp 1 / Real.pi) * (Real.Gamma (k + 1) / k) * D.norm := by
  intro h
  exact counterexample_stau_constant
    (h (fun n : ℕ ↦ (n : ℝ)) isFrequency_natCast dirichletOne zero_lt_one 1 zero_le_one)

/-- Non-trivial infinite geometric Dirichlet series $D_{\mathrm{geom}}(s) = \sum_{n=0}^\infty
2^{-n} e^{-n s} \in \mathcal{D}_\infty^{ext}((n))$ with extension
$(1 - \frac{1}{2} e^{-s})^{-1}$. -/
noncomputable def dirichletGeom : DInftyExt (fun n : ℕ ↦ (n : ℝ)) := by
  let a : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) ^ n
  let f : ℂ → ℂ := fun s ↦ (1 - (1 / 2 : ℂ) * Complex.exp (-s))⁻¹
  have h_norm_lt : ∀ s ∈ rightHalfPlane, ‖(1 / 2 : ℂ) * Complex.exp (-s)‖ ≤ 1 / 2 := by
    intro s hs
    rw [mem_rightHalfPlane] at hs
    rw [norm_mul, Complex.norm_exp]
    have hre : (-s).re = -s.re := by simp
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hre, hhalf]
    have hexp : Real.exp (-s.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hf_ext : HasBoundedHolomorphicExtOn (fun n : ℕ ↦ (n : ℝ)) a 0 f := by
    refine ⟨⟨?_, 2, by norm_num, fun s hs ↦ ?_⟩, 0, le_rfl, fun s hs ↦ ?_⟩
    · intro s hs
      have hne : 1 - (1 / 2 : ℂ) * Complex.exp (-s) ≠ 0 := by
        intro h0
        have heq : (1 / 2 : ℂ) * Complex.exp (-s) = 1 := sub_eq_zero.mp h0 |>.symm
        have h1 := h_norm_lt s hs
        rw [heq, norm_one] at h1
        linarith
      exact ((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const (1 / 2 : ℂ)).mul
          (Complex.differentiable_exp.comp differentiable_neg s))).inv hne |>.differentiableWithinAt
    · have h1 := h_norm_lt s hs
      have hsub : 1 / 2 ≤ ‖1 - (1 / 2 : ℂ) * Complex.exp (-s)‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) * Complex.exp (-s))
        rw [norm_one] at htri
        linarith
      dsimp [f]
      rw [norm_inv]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    · have hgeom : HasSum (fun n : ℕ ↦ ((1 / 2 : ℂ) * Complex.exp (-s)) ^ n) (f s) :=
        hasSum_geometric_of_norm_lt_one (lt_of_le_of_lt (h_norm_lt s hs) (by norm_num))
      have hterm : ∀ n : ℕ, dirichletTerm (fun k : ℕ ↦ (k : ℝ)) a n s =
          ((1 / 2 : ℂ) * Complex.exp (-s)) ^ n := by
        intro n
        dsimp [a]; rw [dirichletTerm_def]
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      have hlim := (hgeom.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      refine hlim.congr fun N ↦ ?_
      simp only [Function.comp_apply, partialSum_def]
      exact Finset.sum_congr rfl fun n _ ↦ (hterm n).symm
  exact DInftyExt.ofBoundedHolomorphicExtOn hf_ext

lemma dirichletGeom_norm_pos : 0 < dirichletGeom.norm := by
  have h1 := norm_coeff_le_norm isFrequency_natCast dirichletGeom 0
  have ha0 : ‖dirichletGeom.1 0‖ = 1 := by
    change ‖(1 / 2 : ℂ) ^ 0‖ = 1
    simp
  linarith

/-- The geometric Dirichlet series $D_{\mathrm{geom}}(s) = \sum_{n=0}^\infty 2^{-n} e^{-n s}$
viewed as an element of $\mathcal{D}_\infty((n))$. -/
noncomputable def dirichletGeomDInfty : DInfty (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨fun n ↦ (1 / 2 : ℂ) ^ n, inDInfty_of_summable_norm isFrequency_natCast (by
    have heq : (fun n : ℕ ↦ ‖(1 / 2 : ℂ) ^ n‖) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
      ext n; rw [norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    rw [heq]
    exact summable_geometric_two)⟩

lemma dirichletGeomDInfty_norm_pos :
    0 < DInfty.norm isFrequency_natCast dirichletGeomDInfty := by
  have h1 := norm_coeff_le_norm isFrequency_natCast
    (dirichletGeomDInfty.toDInftyExt isFrequency_natCast) 0
  have ha0 : ‖(dirichletGeomDInfty.toDInftyExt isFrequency_natCast).1 0‖ = 1 := by
    change ‖(1 / 2 : ℂ) ^ 0‖ = 1
    simp
  rw [DInfty.norm_def]
  linarith

/-- Non-degenerate instantiation of `norm_partialSumOp_le` (Theorem 3.2) on the infinite
series `dirichletGeom` with $N = 1$ and $k = 1/2$, confirming positive operator norm and bound. -/
theorem witness_norm_partialSumOp_le_dirichletGeom :
    0 < (partialSumOp isFrequency_natCast 1 dirichletGeom).norm ∧
    (partialSumOp isFrequency_natCast 1 dirichletGeom).norm ≤
      3 * ((Real.exp 1 * ((1 / 2 : ℝ) + 1) / Real.pi) *
        (Real.Gamma ((1 / 2 : ℝ) + 1) / (1 / 2 : ℝ))) *
        (((1 : ℕ) + 1 : ℝ) / (((1 : ℕ) + 1 : ℝ) - ((1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) *
          dirichletGeom.norm := by
  refine ⟨?_, ?_⟩
  · have h1 := norm_coeff_le_norm isFrequency_natCast
      (partialSumOp isFrequency_natCast 1 dirichletGeom) 0
    have ha0 : ‖(partialSumOp isFrequency_natCast 1 dirichletGeom).1 0‖ = 1 := by
      rw [partialSumOp_def]
      change ‖if (0 : ℕ) ≤ 1 then (1 / 2 : ℂ) ^ 0 else 0‖ = 1
      simp
    linarith
  · refine (norm_partialSumOp_le isFrequency_natCast dirichletGeom 1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq ?_
    norm_num

/-- Non-degenerate witness instantiating `hasBohrProperty_of_exists_exponent_seq`
(Remark 3.3) on the ordinary frequency $\lambda_n = \log(n + 1)$ with
$k_N = (\lambda_N + 1)^{-1}$. -/
theorem witness_hasBohrProperty_lamLog_via_keylemma : HasBohrProperty lamLog := by
  let k : ℕ → ℝ := fun N ↦ (lamLog N + 1)⁻¹
  have hk_pos : ∀ N, 0 < k N := fun N ↦
    inv_pos.mpr (by linarith [isFrequency_lamLog.nonneg N])
  have hk_le1 : ∀ N, k N ≤ 1 := fun N ↦
    (inv_le_one₀ (by linarith [isFrequency_lamLog.nonneg N])).mpr
      (by linarith [isFrequency_lamLog.nonneg N])
  refine hasBohrProperty_of_exists_exponent_seq isFrequency_lamLog k hk_pos hk_le1 ?_
  have hest : ∀ N : ℕ, 1 ≤ N → Real.exp 1 ≤ (N : ℝ) + 1 →
      Real.log ((k N)⁻¹ * (lamLog (N + 1) / (lamLog (N + 1) - lamLog N)) ^ (k N)) / lamLog N ≤
        (Real.log 2 + Real.log (4 * Real.exp 2)) / lamLog N +
          Real.log (lamLog N) / lamLog N := by
    intro N hN hNe
    have hlam_ge1 : 1 ≤ lamLog N := by
      rw [lamLog_def]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (Real.exp_pos 1) hNe
    have hlam_pos : 0 < lamLog N := by linarith
    have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hgap_pos : 0 < lamLog (N + 1) - lamLog N :=
      sub_pos.mpr (isFrequency_lamLog.strictMono (Nat.lt_succ_self N))
    have hdiff : lamLog (N + 1) - lamLog N = Real.log (((N : ℝ) + 2) / ((N : ℝ) + 1)) := by
      have h_eq : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
      rw [lamLog_def, lamLog_def, h_eq, ← Real.log_div hn2.ne' hn1.ne']
    have hgap_low : 1 / ((N : ℝ) + 2) ≤ lamLog (N + 1) - lamLog N := by
      rw [hdiff]
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn2 hn1)
      have h2 : 1 - (((N : ℝ) + 2) / ((N : ℝ) + 1))⁻¹ = 1 / ((N : ℝ) + 2) := by
        field_simp [hn1.ne', hn2.ne']; ring
      linarith
    have hlam_succ_le : lamLog (N + 1) ≤ (N : ℝ) + 2 := by
      have h_eq : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
      rw [lamLog_def, h_eq]
      linarith [Real.log_le_sub_one_of_pos hn2]
    have hratio_le : lamLog (N + 1) / (lamLog (N + 1) - lamLog N) ≤
        4 * Real.exp (2 * lamLog N) := by
      have h_div : lamLog (N + 1) / (lamLog (N + 1) - lamLog N) ≤ ((N : ℝ) + 2) ^ 2 := by
        calc lamLog (N + 1) / (lamLog (N + 1) - lamLog N)
            ≤ ((N : ℝ) + 2) / (1 / ((N : ℝ) + 2)) :=
              div_le_div₀ hn2.le hlam_succ_le (by positivity) hgap_low
          _ = ((N : ℝ) + 2) ^ 2 := by field_simp [hn2.ne']
      have h_exp : ((N : ℝ) + 1) ^ 2 = Real.exp (2 * lamLog N) := by
        rw [lamLog_def, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hn1]
        norm_num
      have h_n2 : ((N : ℝ) + 2) ^ 2 ≤ 4 * ((N : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      linarith
    have hrpow_le : (lamLog (N + 1) / (lamLog (N + 1) - lamLog N)) ^ (k N) ≤
        4 * Real.exp 2 := by
      calc (lamLog (N + 1) / (lamLog (N + 1) - lamLog N)) ^ (k N)
          ≤ (4 * Real.exp (2 * lamLog N)) ^ (k N) :=
            Real.rpow_le_rpow (div_nonneg (isFrequency_lamLog.nonneg _) hgap_pos.le)
              hratio_le (hk_pos N).le
        _ = (4 : ℝ) ^ (k N) * (Real.exp (2 * lamLog N)) ^ (k N) :=
            Real.mul_rpow (by norm_num) (Real.exp_pos _).le
        _ ≤ 4 * Real.exp 2 := by
            have h4 : (4 : ℝ) ^ (k N) ≤ 4 := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (hk_le1 N)
            have he : (Real.exp (2 * lamLog N)) ^ (k N) ≤ Real.exp 2 := by
              rw [← Real.exp_mul]
              refine Real.exp_le_exp.mpr ?_
              have hle1 : lamLog N * k N ≤ 1 := by
                dsimp [k]; rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
              linarith
            exact mul_le_mul h4 he (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num)
    have h_k_inv : (k N)⁻¹ = lamLog N + 1 := inv_inv _
    have hprod_pos : 0 < (k N)⁻¹ *
        (lamLog (N + 1) / (lamLog (N + 1) - lamLog N)) ^ (k N) := by
      have hratio_pos : 0 < lamLog (N + 1) / (lamLog (N + 1) - lamLog N) :=
        div_pos (isFrequency_lamLog.succ_pos N) hgap_pos
      exact mul_pos (inv_pos.mpr (hk_pos N)) (Real.rpow_pos_of_pos hratio_pos _)
    have hprod_le : (k N)⁻¹ * (lamLog (N + 1) / (lamLog (N + 1) - lamLog N)) ^ (k N) ≤
        (2 * lamLog N) * (4 * Real.exp 2) := by
      rw [h_k_inv]
      have h2lam : lamLog N + 1 ≤ 2 * lamLog N := by linarith
      exact mul_le_mul h2lam hrpow_le
        (Real.rpow_nonneg (div_nonneg (isFrequency_lamLog.nonneg _) hgap_pos.le) _)
        (by positivity)
    have hlog_le : Real.log ((k N)⁻¹ *
        (lamLog (N + 1) / (lamLog (N + 1) - lamLog N)) ^ (k N)) ≤
        Real.log 2 + Real.log (lamLog N) + Real.log (4 * Real.exp 2) := by
      calc Real.log ((k N)⁻¹ * (lamLog (N + 1) / (lamLog (N + 1) - lamLog N)) ^ (k N))
          ≤ Real.log ((2 * lamLog N) * (4 * Real.exp 2)) :=
            Real.log_le_log hprod_pos hprod_le
        _ = Real.log (2 * lamLog N) + Real.log (4 * Real.exp 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ = (Real.log 2 + Real.log (lamLog N)) + Real.log (4 * Real.exp 2) := by
            rw [Real.log_mul (by norm_num) hlam_pos.ne']
    calc Real.log ((k N)⁻¹ * (lamLog (N + 1) / (lamLog (N + 1) - lamLog N)) ^ (k N)) / lamLog N
        ≤ (Real.log 2 + Real.log (lamLog N) + Real.log (4 * Real.exp 2)) / lamLog N :=
          div_le_div_of_nonneg_right hlog_le hlam_pos.le
      _ = (Real.log 2 + Real.log (4 * Real.exp 2)) / lamLog N +
            Real.log (lamLog N) / lamLog N := by ring
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      (Real.log 2 + Real.log (4 * Real.exp 2)) / lamLog N + Real.log (lamLog N) / lamLog N)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (Real.log 2 + Real.log (4 * Real.exp 2)) / lamLog N)
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop isFrequency_lamLog.tendsto_atTop
    have h2 : Tendsto (fun N : ℕ ↦ Real.log (lamLog N) / lamLog N) atTop (𝓝 0) := by
      have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact hlog.comp isFrequency_lamLog.tendsto_atTop
    simpa using h1.add h2
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨ε, hε_pos, hε_lt⟩ := EReal.exists_between_coe_real hr
  have hev_lim := (tendsto_order.mp hlim_rhs).2 ε (EReal.coe_pos.mp hε_pos)
  refine (limsup_le_of_le (h := ?_)).trans hε_lt.le
  filter_upwards [hev_lim, eventually_ge_atTop (max 1 ⌈Real.exp 1⌉₊)] with N hN_lim hN_ge
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN_ge
  have hNe : Real.exp 1 ≤ (N : ℝ) + 1 := by
    have h1 : Real.exp 1 ≤ (⌈Real.exp 1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp 1⌉₊ : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr ((le_max_right 1 _).trans hN_ge)
    linarith
  have hlam_pos : 0 < lamLog N := isFrequency_lamLog.pos_of_pos hN1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos)]
  exact EReal.coe_le_coe_iff.mpr ((hest N hN1 hNe).trans hN_lim.le)

/-- Non-trivial witness $2^{-s} + \frac{1}{2} 3^{-s} \in \mathcal{D}_\infty^{(1)}((\log n))$. -/
noncomputable def dirichletOneHomogWitness : DInftyOneHomog := by
  let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 2 then (1 / 2 : ℂ) else 0
  have ha_supp : ∀ n : ℕ, a n ≠ 0 → Nat.Prime (n + 1) := by
    intro n hn
    by_cases h1 : n = 1
    · subst h1; exact Nat.prime_two
    · by_cases h2 : n = 2
      · subst h2; exact Nat.prime_three
      · simp [a, h1, h2] at hn
  have ha_l1 : Summable (fun n : ℕ ↦ ‖a n‖) := by
    refine summable_of_ne_finset_zero (s := {1, 2}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [a, hn.1, hn.2]
  exact ⟨⟨a, inDInfty_of_summable_norm isFrequency_lamLog ha_l1⟩, ha_supp⟩

lemma dirichletOneHomogWitness_norm_pos :
    let := dInftyOneHomogNormInst
    0 < ‖dirichletOneHomogWitness‖ := by
  have h1 := norm_coeff_le_norm isFrequency_lamLog
    (dirichletOneHomogWitness.1.toDInftyExt isFrequency_lamLog) 1
  have ha1 : ‖(dirichletOneHomogWitness.1.toDInftyExt isFrequency_lamLog).1 1‖ = 1 := by
    change ‖if (1 : ℕ) = 1 then (1 : ℂ) else if (1 : ℕ) = 2 then (1 / 2 : ℂ) else 0‖ = 1
    simp
  change 0 < DInfty.norm isFrequency_lamLog dirichletOneHomogWitness.1
  rw [DInfty.norm_def]
  linarith

/-- Non-degenerate witness instantiating `montel_theorem` on the sequence
$D_j = (1 + (j + 1)^{-1}) D_{\mathrm{geom}} \in \mathcal{D}_\infty((n))$. -/
theorem witness_montel_theorem :
    ∃ (φ : ℕ → ℕ) (D_lim : DInfty (fun n : ℕ ↦ (n : ℝ))),
      StrictMono φ ∧
      (∀ n : ℕ, Tendsto (fun k : ℕ ↦
        ((((1 : ℂ) + ((φ k : ℂ) + 1)⁻¹) • dirichletGeomDInfty).1 n)) atTop (𝓝 (D_lim.1 n))) ∧
      (∀ ε : ℝ, 0 < ε → TendstoUniformlyOn
        (fun k s ↦ (((((1 : ℂ) + ((φ k : ℂ) + 1)⁻¹) • dirichletGeomDInfty).toDInftyExt
          isFrequency_natCast)).extFun s)
        ((D_lim.toDInftyExt isFrequency_natCast).extFun) atTop (shiftedRightHalfPlane ε)) := by
  let := normedAddCommGroupDInfty isFrequency_natCast
  let := normedSpaceDInfty isFrequency_natCast
  let D_seq : ℕ → DInfty (fun n : ℕ ↦ (n : ℝ)) :=
    fun j ↦ ((1 : ℂ) + ((j : ℂ) + 1)⁻¹) • dirichletGeomDInfty
  have hbdd : ∃ C₁ : ℝ, ∀ j : ℕ, DInfty.norm isFrequency_natCast (D_seq j) ≤ C₁ := by
    refine ⟨2 * DInfty.norm isFrequency_natCast dirichletGeomDInfty, fun j ↦ ?_⟩
    rw [DInfty.norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (DInfty.norm_nonneg isFrequency_natCast _)
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hnorm_inv : ‖((j : ℂ) + 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv, show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hj_pos.le]
      exact (inv_le_one₀ hj_pos).mpr hj_ge1
    exact (norm_add_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  exact montel_theorem isFrequency_natCast (Or.inr (Or.inl bohrExponent_nat_eq_zero)) D_seq hbdd

/-- Non-negativity witness for `abscissaUnifConv_eq_bohrCahenUnifExponent_of_nonneg`:
for $\lambda_n = n$ and $a_n = 1$, $0 \le \sigma_u(D)$. -/
theorem abscissaUnifConv_natCast_one_nonneg :
    (0 : EReal) ≤ abscissaUnifConv (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) := by
  have hconv : abscissaConv (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [abscissaConv_one_eq_bohrExponent isFrequency_natCast, bohrExponent_nat_eq_zero]
  have hle : abscissaConv (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) ≤
      abscissaUnifConv (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) :=
    (abscissaConv_le_abscissaBounded _ _).trans
      (abscissaBounded_le_abscissaUnifConv isFrequency_natCast _)
  rw [← hconv]; exact hle

/-- Non-negativity witness for `abscissaRieszUnif_eq_limsup_of_nonneg`:
for $\lambda_n = n$, $a_n = 1$, and $k = 1$, $0 \le \sigma_u^1(D)$. -/
theorem abscissaRieszUnif_natCast_one_nonneg :
    (0 : EReal) ≤ abscissaRieszUnif (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) 1 := by
  rw [abscissaRieszUnif_def]
  refine le_sInf ?_
  rintro x ⟨σ, rfl, g, hunif⟩
  by_contra hlt
  have hσ_neg : σ < 0 := EReal.coe_lt_coe_iff.mp (lt_of_not_ge hlt)
  have h0_mem : (0 : ℂ) ∈ shiftedRightHalfPlane σ := by
    simpa [mem_shiftedRightHalfPlane] using hσ_neg
  have htend : Tendsto (fun y : ℝ ↦
      rieszMean (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) 1 y 0) atTop (𝓝 (g 0)) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).mono
      fun _ hy ↦ by rw [dist_comm]; exact hy 0 h0_mem
  obtain ⟨Y₀, hY₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (max Y₀ (2 * (‖g 0‖ + 1)))
  let x : ℝ := 2 * ((N : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hx_ge : Y₀ ≤ x := by
    have h1 : Y₀ ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
    dsimp [x]; linarith
  have hval : ‖rieszMean (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) 1 x 0‖ ≤ ‖g 0‖ + 1 := by
    have hd : ‖rieszMean (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) 1 x 0 - g 0‖ < 1 := by
      rw [← dist_eq_norm]; exact hY₀ x hx_ge
    have htri := norm_add_le (rieszMean (fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ (1 : ℂ)) 1 x 0 - g 0) (g 0)
    rw [sub_add_cancel] at htri
    linarith
  have hM : 2 * (‖g 0‖ + 1) < (N : ℝ) := (le_max_right _ _).trans_lt hN
  rw [rieszMean_of_pos _ _ _ hx_pos] at hval
  have hsum_eq : ∑ n ∈ (Finset.range (rieszIndexBound (fun k : ℕ ↦ (k : ℝ)) x)).filter
      (fun n : ℕ ↦ (n : ℝ) < x),
      (((1 - (n : ℝ) / x) ^ (1 : ℝ) : ℝ) : ℂ) *
        dirichletTerm (fun k : ℕ ↦ (k : ℝ)) (fun _ ↦ (1 : ℂ)) n 0 =
      ((∑ n ∈ (Finset.range (rieszIndexBound (fun k : ℕ ↦ (k : ℝ)) x)).filter
        (fun n : ℕ ↦ (n : ℝ) < x), (1 - (n : ℝ) / x) : ℝ) : ℂ) := by
    simp [dirichletTerm_def]
  rw [hsum_eq, Complex.norm_real] at hval
  have hsub : Finset.range (N + 1) ⊆
      (Finset.range (rieszIndexBound (fun k : ℕ ↦ (k : ℝ)) x)).filter
        (fun n : ℕ ↦ (n : ℝ) < x) := by
    intro n hn
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hn_lt_x : (n : ℝ) < x := by
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le
      dsimp [x]; linarith
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (rieszIndexBound_spec isFrequency_natCast x hn_lt_x), hn_lt_x⟩
  have hlow : ((N : ℝ) + 1) / 2 ≤
      ∑ n ∈ (Finset.range (rieszIndexBound (fun k : ℕ ↦ (k : ℝ)) x)).filter
        (fun n : ℕ ↦ (n : ℝ) < x), (1 - (n : ℝ) / x) := by
    have hnonneg : ∀ n ∈ (Finset.range (rieszIndexBound (fun k : ℕ ↦ (k : ℝ)) x)).filter
        (fun n : ℕ ↦ (n : ℝ) < x), 0 ≤ 1 - (n : ℝ) / x := fun n hn ↦ by
      have hn_lt := (Finset.mem_filter.mp hn).2
      have : (n : ℝ) / x < 1 := (div_lt_one hx_pos).mpr hn_lt
      linarith
    have hterm : ∀ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ≤ 1 - (n : ℝ) / x := fun n hn ↦ by
      have hn_le : (n : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans (Nat.le_succ N)
      have hdiv : (n : ℝ) / x ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hx_pos zero_lt_two]
        dsimp [x]; linarith
      linarith
    calc ((N : ℝ) + 1) / 2 = ∑ _n ∈ Finset.range (N + 1), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ n ∈ Finset.range (N + 1), (1 - (n : ℝ) / x) := Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ (Finset.range (rieszIndexBound (fun k : ℕ ↦ (k : ℝ)) x)).filter
            (fun n : ℕ ↦ (n : ℝ) < x), (1 - (n : ℝ) / x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ hnonneg n hn
  have hnonneg_sum : 0 ≤ ∑ n ∈ (Finset.range (rieszIndexBound (fun k : ℕ ↦ (k : ℝ)) x)).filter
      (fun n : ℕ ↦ (n : ℝ) < x), (1 - (n : ℝ) / x) :=
    (by positivity : 0 ≤ ((N : ℝ) + 1) / 2).trans hlow
  rw [Real.norm_of_nonneg hnonneg_sum] at hval
  linarith

end Papers.arxiv_1812_04925
