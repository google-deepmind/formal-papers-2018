module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04925.BohrConditions
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# $\mathbb{Q}$-Linearly Independent Frequencies and Isometric $\ell_1$ Identifications

Formalization of Section 4.3 (Eq. (27), Theorem 4.7, Corollary 4.9, `main.tex:654–705`) of
Ingo Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v2`):

- Kronecker's theorem on trigonometric polynomials
  (`verticalLineSupNorm_eq_sum_abs_of_linearIndependent`)
- $\ell_1$-summability, Bohr's theorem, and $\sup_N \|S_N(D)\|_\infty = \|D\|_\infty$ for
  $\mathbb{Q}$-linearly independent $\lambda$ (Theorem 4.7)
- Isometric Banach space equivalences
  $\mathcal{D}_\infty(\lambda) \simeq \mathcal{D}_\infty^{ext}(\lambda) \simeq \ell_1$
- Corollary 4.9 for prime logarithms: $\lambda_n = \log p_n$ is $\mathbb{Q}$-linearly
  independent, giving $\mathcal{D}_\infty^{(1)}((\log n)) \simeq \mathcal{D}_\infty((\log p_n))
  \simeq \ell_1$.

## Main declarations

- `verticalLineSupNorm_eq_sum_abs_of_linearIndependent`
- `summable_norm_of_linearIndependent`, `tsum_norm_eq_norm_of_linearIndependent`
- `hasBohrProperty_of_linearIndependent`, `iSup_partialSumOp_norm_eq_norm_of_linearIndependent`
- `inDInfty_of_linearIndependent`, `dInftyExtLinearIsometryEquivLpOne`,
  `dInftyLinearIsometryEquivDInftyExt`, `dInftyLinearIsometryEquivLpOne`
- `lamLog`, `isFrequency_lamLog`, `lamLogPrime`, `isFrequency_lamLogPrime`,
  `linearIndependent_log_nthPrime`
- `DInftyOneHomog`, `dInftyOneHomogLinearIsometryEquivDInftyLogPrime`,
  `dInftyOneHomogLinearIsometryEquivLpOne`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v2`), Section 4.3 (Eq. (27), Theorem 4.7, Corollary 4.9,
  lines 654–705).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology

private lemma norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) θ,
      HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    simpa [Function.comp_def, mul_comm] using
      (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t hlin
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ ?_).trans_eq ?_
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; simp
  · simp

/-- **Kronecker's theorem on trigonometric polynomials (Eq. (27), `main.tex:660–662`)**:
when $\lambda$ is $\mathbb{Q}$-linearly independent, for every choice of complex coefficients
$a_0, \ldots, a_N$,
$$\sup_{t \in \mathbb{R}} \left|\sum_{n=0}^N a_n e^{-\lambda_n i t}\right| = \sum_{n=0}^N |a_n|.$$
-/
theorem verticalLineSupNorm_eq_sum_abs_of_linearIndependent {lam : ℕ → ℝ}
    (hli : LinearIndependent ℚ lam) (a : ℕ → ℂ) (N : ℕ) :
    verticalLineSupNorm lam a N = ∑ n ∈ Finset.range (N + 1), ‖a n‖ := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun t ↦ ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [dirichletTerm_def, norm_mul, Complex.norm_exp]
    have hre : (-(lam n : ℂ) * ((t : ℂ) * Complex.I)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  · refine le_of_forall_sub_le fun ε hε ↦ ?_
    let M : ℝ := ∑ n ∈ Finset.range (N + 1), ‖a n‖ + 1
    have hM_pos : 0 < M := by positivity
    let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range fun i : Fin (N + 1) ↦ lam i.1)
    have hV_cnt : (V : Set ℝ).Countable := by
      refine (Set.countable_range fun c : Fin (N + 1) → ℚ ↦ ∑ i, (c i : ℝ) * lam i.1).mono ?_
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, Finset.sum_congr rfl fun i _ ↦ Rat.smul_def _ _⟩
    have hex_c : (Set.Ioi (0 : ℝ) \ (V : Set ℝ)).Nonempty := by
      refine Set.nonempty_iff_ne_empty.mpr fun heq ↦ ?_
      have hsub : Set.Ioi (0 : ℝ) ⊆ (V : Set ℝ) := Set.sdiff_eq_empty.mp heq
      have hvol : volume (Set.Ioi (0 : ℝ)) ≤ volume (V : Set ℝ) := measure_mono hsub
      rw [Real.volume_Ioi, hV_cnt.measure_zero volume] at hvol
      exact absurd hvol (by simp)
    obtain ⟨c, hc_pos, hc_not_V⟩ := hex_c
    have hc_pos' : 0 < c := hc_pos
    let α : Fin (N + 1) → ℝ := fun i ↦ lam i.1 / c
    have hα : ∀ x : ℤ × (Fin (N + 1) → ℤ),
        (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * α i = 0 → x = 0 := by
      rintro ⟨m, v⟩ hrel
      have hmul_c : (m : ℝ) * c + ∑ i : Fin (N + 1), (v i : ℝ) * lam i.1 = 0 := by
        have h1 := congr_arg (· * c) hrel
        dsimp only at h1
        rw [zero_mul, add_mul, Finset.sum_mul] at h1
        have h2 : ∑ i : Fin (N + 1), (v i : ℝ) * α i * c =
            ∑ i : Fin (N + 1), (v i : ℝ) * lam i.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [α]; field_simp [hc_pos'.ne']
        rw [h2] at h1; exact h1
      have hm0 : m = 0 := by
        by_contra hm_ne
        have hc_in : c ∈ V := by
          have hc_eq : c = ∑ i : Fin (N + 1), (-(v i : ℚ) / (m : ℚ)) • lam i.1 := by
            simp only [Rat.smul_def, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast]
            have h3 : (m : ℝ) * c = ∑ i : Fin (N + 1), -(v i : ℝ) * lam i.1 := by
              have : ∑ i : Fin (N + 1), -(v i : ℝ) * lam i.1 =
                  -(∑ i : Fin (N + 1), (v i : ℝ) * lam i.1) := by
                rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
              linarith
            calc c = ((m : ℝ) * c) / (m : ℝ) := by
                  field_simp [show (m : ℝ) ≠ 0 from Int.cast_ne_zero.mpr hm_ne]
              _ = (∑ i : Fin (N + 1), -(v i : ℝ) * lam i.1) / (m : ℝ) := by rw [h3]
              _ = ∑ i : Fin (N + 1), -(v i : ℝ) / (m : ℝ) * lam i.1 := by
                  rw [Finset.sum_div]; congr 1; ext i; ring
          rw [hc_eq]
          exact Submodule.sum_mem V fun i _ ↦
            Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
        exact hc_not_V hc_in
      subst hm0
      simp only [Int.cast_zero, zero_mul, zero_add] at hmul_c
      have hv0 : v = 0 := by
        have hli_fin : LinearIndependent ℚ (fun i : Fin (N + 1) ↦ lam i.1) :=
          hli.comp Fin.val Fin.val_injective
        have hsum_q : ∑ i : Fin (N + 1), (v i : ℚ) • lam i.1 = 0 := by
          simpa [Rat.smul_def] using hmul_c
        have hcoeff := Fintype.linearIndependent_iff.mp hli_fin (fun i ↦ (v i : ℚ)) hsum_q
        ext i; exact Int.cast_eq_zero.mp (hcoeff i)
      exact Prod.ext rfl hv0
    let θ : Fin (N + 1) → ℝ := fun i ↦ Complex.arg (a i.1) / (2 * Real.pi)
    let δ : ℝ := ε / (2 * Real.pi * M)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨p, hp⟩ := (TauCeti.kronecker_approximation hα θ hδ_pos).nonempty
    let t : ℝ := (2 * Real.pi / c) * (p.2 : ℝ)
    have h_term_close : ∀ i : Fin (N + 1),
        ‖a i.1 * Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I) - (‖a i.1‖ : ℂ)‖ ≤
          ‖a i.1‖ * (ε / M) := by
      intro i
      have harg := Complex.norm_mul_exp_arg_mul_I (a i.1)
      have hexp_eq : Complex.exp ((Complex.arg (a i.1) : ℂ) * Complex.I) *
          Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (θ i - α i * p.2 + p.1 i)) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        have h1 : Complex.exp ((2 * Real.pi * (p.1 i : ℝ) : ℝ) * Complex.I) = 1 := by
          have he := Complex.exp_int_mul_two_pi_mul_I (p.1 i)
          convert he using 2; push_cast; ring
        have h2 : ((2 * Real.pi * (θ i - α i * p.2 + p.1 i) : ℝ) : ℂ) * Complex.I =
            ((Complex.arg (a i.1) : ℂ) * Complex.I +
              -(lam i.1 : ℂ) * (t : ℂ) * Complex.I) +
              ((2 * Real.pi * (p.1 i : ℝ) : ℝ) : ℂ) * Complex.I := by
          dsimp [θ, α, t]; push_cast
          field_simp [hpi.ne', hc_pos'.ne']; ring
        conv_rhs => rw [h2, Complex.exp_add, h1, mul_one]
      calc ‖a i.1 * Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I) - (‖a i.1‖ : ℂ)‖
          = ‖(‖a i.1‖ : ℂ) * (Complex.exp ((Complex.arg (a i.1) : ℂ) * Complex.I) *
              Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I) - 1)‖ := by
            congr 1; conv_lhs => arg 1; arg 1; rw [← harg]
            ring
        _ = ‖a i.1‖ * ‖Complex.exp (((2 * Real.pi * (θ i - α i * p.2 + p.1 i)) : ℝ) * Complex.I) -
              1‖ := by
            rw [hexp_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        _ ≤ ‖a i.1‖ * |2 * Real.pi * (θ i - α i * p.2 + p.1 i)| :=
            mul_le_mul_of_nonneg_left (norm_cexp_ofReal_mul_I_sub_one_le _) (norm_nonneg _)
        _ ≤ ‖a i.1‖ * (ε / M) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            have habs : |θ i - α i * p.2 + p.1 i| ≤ δ := by
              have h_neg : -(α i * p.2 - p.1 i - θ i) = θ i - α i * p.2 + p.1 i := by ring
              rw [← h_neg, abs_neg]; exact hp i
            calc 2 * Real.pi * |θ i - α i * p.2 + p.1 i| ≤ 2 * Real.pi * δ :=
                  mul_le_mul_of_nonneg_left habs (by positivity)
              _ = ε / M := by dsimp [δ]; field_simp [hpi.ne', hM_pos.ne']
    have hsum_close : ‖∑ n ∈ Finset.range (N + 1),
          (a n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I) - (‖a n‖ : ℂ))‖ ≤ ε := by
      have hfin_eq : ∑ n ∈ Finset.range (N + 1),
            (a n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I) - (‖a n‖ : ℂ)) =
          ∑ i : Fin (N + 1),
            (a i.1 * Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I) - (‖a i.1‖ : ℂ)) :=
        (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
          a i * Complex.exp (-(lam i : ℂ) * (t : ℂ) * Complex.I) - (‖a i‖ : ℂ)) (N + 1)).symm
      rw [hfin_eq]
      calc ‖∑ i : Fin (N + 1),
              (a i.1 * Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I) - (‖a i.1‖ : ℂ))‖
          ≤ ∑ i : Fin (N + 1),
              ‖a i.1 * Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I) - (‖a i.1‖ : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i : Fin (N + 1), ‖a i.1‖ * (ε / M) := Finset.sum_le_sum fun i _ ↦ h_term_close i
        _ = (∑ n ∈ Finset.range (N + 1), ‖a n‖) * (ε / M) := by
            rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ‖a i‖) (N + 1)]
        _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    have htri : ∑ n ∈ Finset.range (N + 1), ‖a n‖ ≤
        ‖∑ n ∈ Finset.range (N + 1), a n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I)‖ + ε
          := by
      have h_id : (∑ n ∈ Finset.range (N + 1), (‖a n‖ : ℂ)) =
          (∑ n ∈ Finset.range (N + 1), a n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I)) -
            (∑ n ∈ Finset.range (N + 1),
              (a n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I) - (‖a n‖ : ℂ))) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      have h_norm_sum : ‖∑ n ∈ Finset.range (N + 1), (‖a n‖ : ℂ)‖ =
          ∑ n ∈ Finset.range (N + 1), ‖a n‖ := by
        rw [← Complex.ofReal_sum, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      rw [← h_norm_sum, h_id]
      exact (norm_sub_le _ _).trans (add_le_add_right hsum_close _)
    have hle_sup : ‖∑ n ∈ Finset.range (N + 1),
          a n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I)‖ ≤
        verticalLineSupNorm lam a N := by
      have heq : ∑ n ∈ Finset.range (N + 1),
            a n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I) =
          partialSum lam a N ((t : ℂ) * Complex.I) := by
        simp only [partialSum_def, mul_assoc]
      rw [heq]
      exact norm_partialSum_verticalLine_le lam a N t
    linarith

/-- **Theorem 4.7, Part 1 (`main.tex:664`)**: if $\lambda$ is $\mathbb{Q}$-linearly
independent and $D = \sum a_n e^{-\lambda_n s} \in \mathcal{D}_\infty^{ext}(\lambda)$, then
$(a_n) \in \ell_1$ with $\sum_{n=0}^\infty |a_n| \le \|D\|_\infty$. -/
theorem summable_norm_of_linearIndependent {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) (D : DInftyExt lam) :
    Summable (fun n : ℕ ↦ ‖D.1 n‖) ∧ ∑' n : ℕ, ‖D.1 n‖ ≤ D.norm := by
  have h_fin_le : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ ≤ D.norm := by
    intro N
    have h_sigma : ∀ σ : ℝ, 0 < σ →
        ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ * Real.exp (-lam n * σ) ≤ D.norm := by
      intro σ hσ
      have hunif := rieszMean_tendstoUniformlyOn hlam D zero_lt_one (half_pos hσ)
      refine le_of_forall_sub_le fun ε hε ↦ ?_
      obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2)
        (half_pos hε))
      let M_sum : ℝ := ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ + 1
      let x : ℝ := max (max X₀ (lam N + 1)) (2 * M_sum * lam N / ε + 1)
      have hx_ge : X₀ ≤ x := (le_max_left _ _).trans (le_max_left _ _)
      have hlamN_lt_x : lam N < x := by
        have : lam N + 1 ≤ x := (le_max_right _ _).trans (le_max_left _ _)
        linarith
      have hx_pos : 0 < x := lt_of_le_of_lt (hlam.nonneg N) hlamN_lt_x
      let M_x : ℕ := rieszIndexBound lam x
      let b : ℕ → ℂ := fun n ↦
        if lam n < x then D.1 n * (((1 - lam n / x) * Real.exp (-lam n * σ) : ℝ) : ℂ) else 0
      have h_kron := verticalLineSupNorm_eq_sum_abs_of_linearIndependent hli b M_x
      have h_line_le : verticalLineSupNorm lam b M_x ≤ D.norm + ε / 2 := by
        refine ciSup_le fun t ↦ ?_
        have h_sum_eq : partialSum lam b M_x ((t : ℂ) * Complex.I) =
            rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) := by
          rw [partialSum_def, rieszMean_of_pos _ _ _ hx_pos, Finset.sum_filter]
          have h_sub_mx : (Finset.range M_x).filter (fun n ↦ lam n < x) =
              (Finset.range (M_x + 1)).filter (fun n ↦ lam n < x) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hn, hlt⟩; exact ⟨by omega, hlt⟩
            · rintro ⟨hn, hlt⟩
              have hne : n ≠ M_x := by
                rintro rfl
                exact not_lt_of_ge le_rfl (rieszIndexBound_spec hlam x hlt)
              exact ⟨by omega, hlt⟩
          rw [← Finset.sum_filter, h_sub_mx, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [b]; split_ifs with hlt
          · rw [dirichletTerm_def, Real.rpow_one, mul_add, Complex.exp_add]
            push_cast; ring
          · simp
        rw [h_sum_eq]
        have hs : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ shiftedRightHalfPlane (σ / 2) :=
          mem_shiftedRightHalfPlane.mpr (by simp; linarith)
        have hs0 : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ rightHalfPlane :=
          mem_rightHalfPlane.mpr (by simp [hσ])
        have hd := hX₀ x hx_ge ((σ : ℂ) + (t : ℂ) * Complex.I) hs
        rw [dist_eq_norm] at hd
        have htri : ‖rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            ‖D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
              ‖D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
                rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
          calc ‖rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)‖
              = ‖D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
                  (D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
                    rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith [D.norm_extFun_apply_le hs0]
      have h_sub_sum : ∑ n ∈ Finset.range (N + 1),
            ‖D.1 n‖ * (1 - lam n / x) * Real.exp (-lam n * σ) ≤
          ∑ n ∈ Finset.range (M_x + 1), ‖b n‖ := by
        have hN_lt_Mx : N < M_x := rieszIndexBound_spec hlam x hlamN_lt_x
        calc ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ * (1 - lam n / x) * Real.exp (-lam n * σ)
            = ∑ n ∈ Finset.range (N + 1), ‖b n‖ := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
              have hlt : lam n < x := lt_of_le_of_lt (hlam.strictMono.monotone hnN) hlamN_lt_x
              have h01 : 0 ≤ 1 - lam n / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hlt.le)
              simp only [b, hlt, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg h01 (Real.exp_pos _).le)]
              ring
          _ ≤ ∑ n ∈ Finset.range (M_x + 1), ‖b n‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) fun _ _ _ ↦ norm_nonneg _
      have h_tail_small : ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ * Real.exp (-lam n * σ) -
          ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ * (1 - lam n / x) * Real.exp (-lam n * σ) ≤
          ε / 2 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ n ∈ Finset.range (N + 1),
              (‖D.1 n‖ * Real.exp (-lam n * σ) -
                ‖D.1 n‖ * (1 - lam n / x) * Real.exp (-lam n * σ))
            ≤ ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ * (lam N / x) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
              have heq : ‖D.1 n‖ * Real.exp (-lam n * σ) -
                  ‖D.1 n‖ * (1 - lam n / x) * Real.exp (-lam n * σ) =
                  ‖D.1 n‖ * (lam n / x) * Real.exp (-lam n * σ) := by ring
              rw [heq]
              have hexp1 : Real.exp (-lam n * σ) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n])
              have hdiv_le : lam n / x ≤ lam N / x :=
                div_le_div_of_nonneg_right (hlam.strictMono.monotone hnN) hx_pos.le
              calc ‖D.1 n‖ * (lam n / x) * Real.exp (-lam n * σ)
                  ≤ ‖D.1 n‖ * (lam n / x) * 1 :=
                    mul_le_mul_of_nonneg_left hexp1
                      (mul_nonneg (norm_nonneg _) (div_nonneg (hlam.nonneg n) hx_pos.le))
                _ ≤ ‖D.1 n‖ * (lam N / x) := by
                    rw [mul_one]; exact mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
          _ = (∑ n ∈ Finset.range (N + 1), ‖D.1 n‖) * (lam N / x) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ M_sum * (lam N / x) :=
              mul_le_mul_of_nonneg_right (by dsimp [M_sum]; linarith)
                (div_nonneg (hlam.nonneg N) hx_pos.le)
          _ ≤ ε / 2 := by
              have hx_big : 2 * M_sum * lam N / ε ≤ x := by
                have hmax := le_max_right (max X₀ (lam N + 1)) (2 * M_sum * lam N / ε + 1)
                dsimp [x]; linarith
              rw [mul_div_assoc', div_le_iff₀ hx_pos]
              have h1 := (div_le_iff₀ hε).mp hx_big
              nlinarith
      linarith
    have hcont : Continuous (fun σ : ℝ ↦
        ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ * Real.exp (-lam n * σ)) := by fun_prop
    have hlim0 : Tendsto (fun σ : ℝ ↦
        ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ * Real.exp (-lam n * σ)) (𝓝[>] 0)
        (𝓝 (∑ n ∈ Finset.range (N + 1), ‖D.1 n‖)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim0 (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall h_sigma))
  have hsum : Summable (fun n : ℕ ↦ ‖D.1 n‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := D.norm) fun N ↦ by
      cases N with
      | zero => simpa using D.norm_nonneg
      | succ M => exact h_fin_le M
  refine ⟨hsum, ?_⟩
  exact hsum.tsum_le_of_sum_le fun s ↦ by
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    calc ∑ n ∈ s, ‖D.1 n‖ ≤ ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (hN.trans (Finset.range_mono (Nat.le_succ N))) fun _ _ _ ↦ norm_nonneg _
      _ ≤ D.norm := h_fin_le N

/-- **Theorem 4.7, Part 2 (`main.tex:664–671`)**: when $\lambda$ is $\mathbb{Q}$-linearly
independent, $\|(a_n)\|_1 = \|D\|_\infty$. -/
theorem tsum_norm_eq_norm_of_linearIndependent {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) (D : DInftyExt lam) :
    ∑' n : ℕ, ‖D.1 n‖ = D.norm := by
  obtain ⟨hsum, hle⟩ := summable_norm_of_linearIndependent hlam hli D
  refine le_antisymm hle ?_
  refine D.norm_le_of_forall_norm_le (tsum_nonneg fun _ ↦ norm_nonneg _) fun s hs ↦ ?_
  rw [mem_rightHalfPlane] at hs
  have habs_s : Summable (fun n : ℕ ↦ dirichletTerm lam D.1 n s) := by
    refine Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [norm_dirichletTerm]
    have hexp1 : Real.exp (-lam n * s.re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n])
    calc ‖D.1 n‖ * Real.exp (-lam n * s.re) ≤ ‖D.1 n‖ * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
      _ = ‖D.1 n‖ := mul_one _
  have heq_tsum : D.extFun s = ∑' n : ℕ, dirichletTerm lam D.1 n s := by
    have hunif := abscissaUnifConv_le_abscissaAbsConv hlam D.1
    have habs_le0 : abscissaAbsConv lam D.1 ≤ 0 := by
      refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
      obtain ⟨σ, hσ_pos_e, hσ_lt_r⟩ := EReal.exists_between_coe_real hr
      have hσ : 0 < σ := EReal.coe_pos.mp hσ_pos_e
      refine (sInf_le (s := {x : EReal | ∃ σ' : ℝ, x = (σ' : EReal) ∧
        AbsConvergesOnRightHalfPlane lam D.1 σ'}) ⟨σ, rfl, fun z hz ↦ ?_⟩).trans hσ_lt_r.le
      refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [norm_dirichletTerm]
      have hexp1 : Real.exp (-lam n * z.re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n, show σ < z.re from hz])
      nlinarith [norm_nonneg (D.1 n)]
    have hunif_s : UniformlyConvergesOnRightHalfPlane lam D.1 (s.re / 2) := by
      obtain ⟨x, ⟨σ', rfl, g, hg⟩, hx_lt⟩ :=
        sInf_lt_iff.mp ((hunif.trans habs_le0).trans_lt (EReal.coe_pos.mpr (half_pos hs)))
      exact ⟨g, hg.mono fun w hw ↦ lt_of_le_of_lt (EReal.coe_lt_coe_iff.mp hx_lt).le hw⟩
    obtain ⟨g, hg⟩ := hunif_s
    have hlim_s : Tendsto (fun N ↦ partialSum lam D.1 N s) atTop (𝓝 (g s)) :=
      hg.tendsto_at (show s.re / 2 < s.re by linarith)
    have hlim_tsum : Tendsto (fun N ↦ partialSum lam D.1 N s) atTop
        (𝓝 (∑' n : ℕ, dirichletTerm lam D.1 n s)) :=
      (habs_s.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hg_eq_tsum : g s = ∑' n : ℕ, dirichletTerm lam D.1 n s :=
      tendsto_nhds_unique hlim_s hlim_tsum
    have hconv0 : ConvergesOnRightHalfPlane lam D.1 0 := fun w hw ↦
      convergesAt_of_summable (Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ by
          rw [norm_dirichletTerm]
          have : Real.exp (-lam n * w.re) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n, mem_rightHalfPlane.mp hw])
          nlinarith [norm_nonneg (D.1 n)]))
    have hgw_eq : ∀ w ∈ shiftedRightHalfPlane (s.re / 2), g w = seriesSum lam D.1 w := by
      intro w hw
      have hw_pos : 0 < w.re := lt_trans (half_pos hs) (mem_shiftedRightHalfPlane.mp hw)
      have hconv_w : Summable (fun n : ℕ ↦ dirichletTerm lam D.1 n w) :=
        Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [norm_dirichletTerm]
          have : Real.exp (-lam n * w.re) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n])
          nlinarith [norm_nonneg (D.1 n)])
      have h1 : g w = ∑' n : ℕ, dirichletTerm lam D.1 n w :=
        tendsto_nhds_unique (hg.tendsto_at hw)
          ((hconv_w.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
      rw [h1, seriesSum_eq_tsum_of_summable hconv_w]
    have h_bh : HasBoundedHolomorphicExtOn lam D.1 (s.re / 2) g := by
      refine ⟨⟨?_, ∑' n : ℕ, ‖D.1 n‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun w hw ↦ ?_⟩,
        s.re / 2, le_rfl, fun w hw ↦ hg.tendsto_at hw⟩
      · exact ((differentiableOn_seriesSum_of_convergesOnRightHalfPlane hlam hconv0).mono
          fun w hw ↦ lt_trans (half_pos hs) (mem_shiftedRightHalfPlane.mp hw)).congr
            (fun w hw ↦ hgw_eq w hw)
      · have hw_pos : 0 < w.re := lt_trans (half_pos hs) (mem_shiftedRightHalfPlane.mp hw)
        have habs_w : Summable (fun n : ℕ ↦ dirichletTerm lam D.1 n w) :=
          Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
            rw [norm_dirichletTerm]
            have : Real.exp (-lam n * w.re) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n])
            nlinarith [norm_nonneg (D.1 n)])
        have hgw : g w = ∑' n : ℕ, dirichletTerm lam D.1 n w := by
          rw [hgw_eq w hw, seriesSum_eq_tsum_of_summable habs_w]
        rw [hgw]
        calc ‖∑' n : ℕ, dirichletTerm lam D.1 n w‖ ≤ ∑' n : ℕ, ‖dirichletTerm lam D.1 n w‖ :=
              norm_tsum_le_tsum_norm habs_w.norm
          _ ≤ ∑' n : ℕ, ‖D.1 n‖ := by
              refine habs_w.norm.tsum_le_tsum (fun n ↦ ?_) hsum
              rw [norm_dirichletTerm]
              have : Real.exp (-lam n * w.re) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n])
              nlinarith [norm_nonneg (D.1 n)]
    obtain ⟨⟨hd_ext, _, _, _⟩, σ₀, _, hsum_ext⟩ := D.hasBoundedHolomorphicExtOn_extFun
    let σ_m : ℝ := max (s.re / 2) σ₀
    have h_eq_sub : EqOn g D.extFun (shiftedRightHalfPlane σ_m) := fun w hw ↦
      tendsto_nhds_unique
        (hg.tendsto_at (mem_shiftedRightHalfPlane.mpr
          (lt_of_le_of_lt (le_max_left _ _) (mem_shiftedRightHalfPlane.mp hw))))
        (hsum_ext w (mem_shiftedRightHalfPlane.mpr
          (lt_of_le_of_lt (le_max_right _ _) (mem_shiftedRightHalfPlane.mp hw))))
    have h_eq_all : EqOn g D.extFun (shiftedRightHalfPlane (s.re / 2)) := by
      let z₀ : ℂ := ((σ_m + 1 : ℝ) : ℂ)
      have hz₀_m : z₀ ∈ shiftedRightHalfPlane σ_m :=
        mem_shiftedRightHalfPlane.mpr (by simp only [z₀, ofReal_re]; linarith)
      have hz₀_s : z₀ ∈ shiftedRightHalfPlane (s.re / 2) :=
        mem_shiftedRightHalfPlane.mpr
          (lt_of_le_of_lt (le_max_left _ _) (mem_shiftedRightHalfPlane.mp hz₀_m))
      have hfreq : ∃ᶠ w in 𝓝[≠] z₀, g w = D.extFun w := by
        have h1 : ∀ᶠ w in 𝓝 z₀, w ∈ shiftedRightHalfPlane σ_m :=
          (isOpen_shiftedRightHalfPlane σ_m).mem_nhds hz₀_m
        exact (h1.filter_mono nhdsWithin_le_nhds).frequently.mono fun w hw ↦ h_eq_sub hw
      exact (h_bh.1.1.analyticOnNhd (isOpen_shiftedRightHalfPlane
        _)).eqOn_of_preconnected_of_frequently_eq
        ((hd_ext.mono fun w hw ↦ lt_trans (half_pos hs)
          (mem_shiftedRightHalfPlane.mp hw)).analyticOnNhd
          (isOpen_shiftedRightHalfPlane _))
        (isPreconnected_shiftedRightHalfPlane _) hz₀_s hfreq
    rw [← h_eq_all (mem_shiftedRightHalfPlane.mpr (by linarith)), hg_eq_tsum]
  rw [heq_tsum]
  calc ‖∑' n : ℕ, dirichletTerm lam D.1 n s‖ ≤ ∑' n : ℕ, ‖dirichletTerm lam D.1 n s‖ :=
        norm_tsum_le_tsum_norm habs_s.norm
    _ ≤ ∑' n : ℕ, ‖D.1 n‖ := by
        refine habs_s.norm.tsum_le_tsum (fun n ↦ ?_) hsum
        rw [norm_dirichletTerm]
        have : Real.exp (-lam n * s.re) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n])
        nlinarith [norm_nonneg (D.1 n)]

/-- **Theorem 4.7, Part 3 (`main.tex:668`)**: every $\mathbb{Q}$-linearly independent
frequency satisfies Bohr's theorem (`HasBohrProperty`). -/
theorem hasBohrProperty_of_linearIndependent {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) : HasBohrProperty lam := by
  intro a ha ε hε
  obtain ⟨hsum, _⟩ := summable_norm_of_linearIndependent hlam hli ⟨a, ha⟩
  have h_abs_le0 : abscissaAbsConv lam a ≤ 0 := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨σ, hσ_pos_e, hσ_lt_r⟩ := EReal.exists_between_coe_real hr
    have hσ : 0 < σ := EReal.coe_pos.mp hσ_pos_e
    refine (sInf_le (s := {x : EReal | ∃ σ' : ℝ, x = (σ' : EReal) ∧
      AbsConvergesOnRightHalfPlane lam a σ'}) ⟨σ, rfl, fun z hz ↦ ?_⟩).trans hσ_lt_r.le
    refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_dirichletTerm]
    have : Real.exp (-lam n * z.re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n, show σ < z.re from hz])
    nlinarith [norm_nonneg (a n)]
  obtain ⟨x, ⟨σ, rfl, g, hg⟩, hxε⟩ :=
    sInf_lt_iff.mp ((abscissaUnifConv_le_abscissaAbsConv hlam a).trans_lt
      (h_abs_le0.trans_lt (EReal.coe_pos.mpr hε)))
  exact ⟨g, hg.mono fun s hs ↦ lt_of_le_of_lt (EReal.coe_lt_coe_iff.mp hxε).le hs⟩

/-- **Theorem 4.7, Part 4 (`main.tex:670`)**: when $\lambda$ is $\mathbb{Q}$-linearly
independent, $\sup_{N \in \mathbb{N}} \|S_N(D)\|_\infty = \|D\|_\infty$. -/
theorem iSup_partialSumOp_norm_eq_norm_of_linearIndependent {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) (D : DInftyExt lam) :
    (⨆ N : ℕ, (partialSumOp hlam N D).norm) = D.norm := by
  obtain ⟨hsum, htsum⟩ : Summable (fun n : ℕ ↦ ‖D.1 n‖) ∧ ∑' n : ℕ, ‖D.1 n‖ = D.norm :=
    ⟨(summable_norm_of_linearIndependent hlam hli D).1,
      tsum_norm_eq_norm_of_linearIndependent hlam hli D⟩
  have hps_le : ∀ (N : ℕ) {s : ℂ}, s ∈ rightHalfPlane →
      ‖partialSum lam D.1 N s‖ ≤ ∑' n : ℕ, ‖D.1 n‖ := by
    intro N s hs
    calc ‖partialSum lam D.1 N s‖
        ≤ ∑ n ∈ Finset.range (N + 1), ‖dirichletTerm lam D.1 n s‖ := by
          rw [partialSum_def]; exact norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_dirichletTerm]
          have : Real.exp (-lam n * s.re) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n, show 0 < s.re from hs])
          nlinarith [norm_nonneg (D.1 n)]
      _ ≤ ∑' n : ℕ, ‖D.1 n‖ := hsum.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun N ↦ ?_
    refine (partialSumOp hlam N D).norm_le_of_forall_norm_le D.norm_nonneg fun s hs ↦ ?_
    rw [partialSumOp_extFun_eqOn hlam N D hs]
    exact (hps_le N hs).trans_eq htsum
  · rw [← htsum]
    have hbdd : BddAbove (Set.range fun N : ℕ ↦ (partialSumOp hlam N D).norm) := by
      refine ⟨D.norm, ?_⟩
      rintro _ ⟨N, rfl⟩
      refine (partialSumOp hlam N D).norm_le_of_forall_norm_le D.norm_nonneg fun s hs ↦ ?_
      rw [partialSumOp_extFun_eqOn hlam N D hs]
      exact (hps_le N hs).trans_eq htsum
    refine le_of_tendsto ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)) ?_
    refine Filter.Eventually.of_forall fun N ↦ ?_
    calc ∑ n ∈ Finset.range (N + 1), ‖D.1 n‖
        = verticalLineSupNorm lam D.1 N :=
          (verticalLineSupNorm_eq_sum_abs_of_linearIndependent hli D.1 N).symm
      _ ≤ (partialSumOp hlam N D).norm := verticalLineSupNorm_le_partialSumOp_norm hlam D N
      _ ≤ ⨆ M : ℕ, (partialSumOp hlam M D).norm := le_ciSup hbdd N

/-! ### Isometric equivalences $\mathcal{D}_\infty(\lambda) = \mathcal{D}_\infty^{ext}(\lambda) =
\ell_1$ (`main.tex:666`) -/

lemma inDInfty_of_summable_norm {lam : ℕ → ℝ} (hlam : IsFrequency lam) {a : ℕ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖a n‖)) : InDInfty lam a := by
  refine ⟨fun s hs ↦ convergesAt_of_summable (Summable.of_norm ?_),
    ∑' n : ℕ, ‖a n‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun s hs ↦ ?_⟩
  · refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_dirichletTerm]
    have : Real.exp (-lam n * s.re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n, show 0 < s.re from hs])
    nlinarith [norm_nonneg (a n)]
  · have hsumm_s : Summable (fun n : ℕ ↦ dirichletTerm lam a n s) :=
      Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_dirichletTerm]
        have : Real.exp (-lam n * s.re) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n, show 0 < s.re from hs])
        nlinarith [norm_nonneg (a n)])
    have hle_n : ∀ n : ℕ, ‖dirichletTerm lam a n s‖ ≤ ‖a n‖ := fun n ↦ by
      rw [norm_dirichletTerm]
      have : Real.exp (-lam n * s.re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n, show 0 < s.re from hs])
      nlinarith [norm_nonneg (a n)]
    rw [seriesSum_eq_tsum_of_summable hsumm_s]
    exact (norm_tsum_le_tsum_norm hsumm_s.norm).trans (hsumm_s.norm.tsum_le_tsum hle_n hsum)

/-- When $\lambda$ is $\mathbb{Q}$-linearly independent, every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$ already belongs to $\mathcal{D}_\infty(\lambda)$
(`main.tex:666`). -/
theorem inDInfty_of_linearIndependent {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) (D : DInftyExt lam) : InDInfty lam D.1 :=
  inDInfty_of_summable_norm hlam (summable_norm_of_linearIndependent hlam hli D).1

private lemma lp_one_norm_eq_tsum (x : lp (fun _ : ℕ ↦ ℂ) 1) :
    ‖x‖ = ∑' n : ℕ, ‖x n‖ := by
  have hp : (0 : ℝ) < ((1 : ENNReal)).toReal := by simp
  rw [lp.norm_eq_tsum_rpow hp x]
  simp

/-- **Theorem 4.7, Isometric Equivalence 1 (`main.tex:666`)**: for $\mathbb{Q}$-linearly
independent $\lambda$, $\mathcal{D}_\infty^{ext}(\lambda) \simeq \ell_1$ as complex Banach
spaces. -/
noncomputable def dInftyExtLinearIsometryEquivLpOne {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) :
    let := normedAddCommGroupDInftyExt hlam
    let := normedSpaceDInftyExt hlam
    DInftyExt lam ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  let := normedAddCommGroupDInftyExt hlam
  let := normedSpaceDInftyExt hlam
  { toFun := fun D ↦ ⟨D.1, memℓp_gen (by simpa using
      (summable_norm_of_linearIndependent hlam hli D).1)⟩
    invFun := fun x ↦
      let hsum : Summable (fun n ↦ ‖x n‖) := by simpa using (lp.memℓp x).summable (by simp)
      DInfty.toDInftyExt hlam ⟨x.1, inDInfty_of_summable_norm hlam hsum⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl
    norm_map' := fun D ↦ by
      rw [lp_one_norm_eq_tsum]
      exact tsum_norm_eq_norm_of_linearIndependent hlam hli D }

/-- **Theorem 4.7, Isometric Equivalence 2 (`main.tex:666`)**: for $\mathbb{Q}$-linearly
independent $\lambda$, the canonical embedding $\mathcal{D}_\infty(\lambda) \hookrightarrow
\mathcal{D}_\infty^{ext}(\lambda)$ is an isometric isomorphism. -/
noncomputable def dInftyLinearIsometryEquivDInftyExt {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) :
    let := normedAddCommGroupDInfty hlam
    let := normedSpaceDInfty hlam
    let := normedAddCommGroupDInftyExt hlam
    let := normedSpaceDInftyExt hlam
    DInfty lam ≃ₗᵢ[ℂ] DInftyExt lam :=
  let := normedAddCommGroupDInfty hlam
  let := normedSpaceDInfty hlam
  let := normedAddCommGroupDInftyExt hlam
  let := normedSpaceDInftyExt hlam
  { toFun := DInfty.toDInftyExt hlam
    invFun := fun D ↦ ⟨D.1, inDInfty_of_linearIndependent hlam hli D⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl
    norm_map' := fun D ↦ (DInfty.norm_def hlam D).symm }

/-- **Theorem 4.7, Isometric Equivalence 3 (`main.tex:666`)**: for $\mathbb{Q}$-linearly
independent $\lambda$, $\mathcal{D}_\infty(\lambda) \simeq \ell_1$ as complex Banach spaces. -/
noncomputable def dInftyLinearIsometryEquivLpOne {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hli : LinearIndependent ℚ lam) :
    let := normedAddCommGroupDInfty hlam
    let := normedSpaceDInfty hlam
    DInfty lam ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  let := normedAddCommGroupDInfty hlam
  let := normedSpaceDInfty hlam
  let := normedAddCommGroupDInftyExt hlam
  let := normedSpaceDInftyExt hlam
  (dInftyLinearIsometryEquivDInftyExt hlam hli).trans (dInftyExtLinearIsometryEquivLpOne hlam hli)

/-! ### Prime-logarithm frequency and $\mathcal{D}_\infty^{(1)}((\log n)) = \mathcal{D}_\infty((\log
p_n)) = \ell_1$ (`main.tex:696–705`) -/

/-- Ordinary Dirichlet frequency $\lambda_n = \log(n + 1)$ (0-indexed). -/
noncomputable def lamLog (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1)

lemma lamLog_def (n : ℕ) : lamLog n = Real.log ((n : ℝ) + 1) := rfl

lemma isFrequency_lamLog : IsFrequency lamLog := by
  refine ⟨fun i j hij ↦ Real.log_lt_log (by positivity) (by exact_mod_cast Nat.succ_lt_succ hij),
    by simp [lamLog], ?_⟩
  refine tendsto_atTop_atTop.mpr fun B ↦ ⟨⌈Real.exp B⌉₊ + 1, fun n hn ↦ ?_⟩
  have h1 : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈Real.exp B⌉₊ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast show ⌈Real.exp B⌉₊ + 1 ≤ n + 1 by omega
  calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
    _ ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (Real.exp_pos B) (by linarith)

/-- The prime logarithm frequency $\lambda_n = \log p_n$ (`main.tex:700`). -/
noncomputable def lamLogPrime (n : ℕ) : ℝ := Real.log (Nat.nth Nat.Prime n)

lemma isFrequency_lamLogPrime : IsFrequency lamLogPrime := by
  refine ⟨fun i j hij ↦ ?_, ?_, ?_⟩
  · have hpi_pos : (0 : ℝ) < (Nat.nth Nat.Prime i : ℝ) :=
      Nat.cast_pos.mpr (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
    exact Real.log_lt_log hpi_pos
      (Nat.cast_lt.mpr (Nat.nth_strictMono Nat.infinite_setOfPred_prime hij))
  · have hp0 : 2 ≤ Nat.nth Nat.Prime 0 :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime 0))
  · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨⌈Real.exp B⌉₊ + 1, fun n hn ↦ ?_⟩
    have h1 : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
    have hn_le : n ≤ Nat.nth Nat.Prime n :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
    have h2 : Real.exp B < (Nat.nth Nat.Prime n : ℝ) := by
      have h3 : (⌈Real.exp B⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have h4 : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast hn_le
      linarith
    calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
      _ ≤ Real.log (Nat.nth Nat.Prime n : ℝ) := Real.log_le_log (Real.exp_pos B) h2.le

/-- The prime logarithm sequence $(\log p_n)_{n \in \mathbb{N}}$ is $\mathbb{Q}$-linearly
independent (`main.tex:700`). -/
theorem linearIndependent_log_nthPrime :
    LinearIndependent ℚ lamLogPrime := by
  rw [linearIndependent_iff']
  intro s g hsum k hk
  let D : ℕ := ∏ n ∈ s, (g n).den
  have hD_pos : 0 < D := Finset.prod_pos fun n _ ↦ (g n).pos
  let c : ℕ → ℤ := fun n ↦ (g n).num * ((D / (g n).den : ℕ) : ℤ)
  have h_mul_den : ∀ n ∈ s, (D : ℚ) * g n = (c n : ℚ) := fun n hn ↦ by
    have hdvd : (g n).den ∣ D := Finset.dvd_prod_of_mem _ hn
    have hden_ne : ((g n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g n).den_nz
    apply mul_right_cancel₀ hden_ne
    calc ((D : ℚ) * g n) * ((g n).den : ℚ)
        = (D : ℚ) * (g n * ((g n).den : ℚ)) := mul_assoc _ _ _
      _ = (D : ℚ) * ((g n).num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (c n : ℚ) * ((g n).den : ℚ) := by
          dsimp [c]
          rw [Int.cast_mul, mul_assoc]
          norm_cast
          rw [Nat.div_mul_cancel hdvd, mul_comm]
  have hc_cast : ∀ n ∈ s, (c n : ℝ) = (D : ℝ) * (g n : ℝ) := fun n hn ↦ by
    exact_mod_cast (h_mul_den n hn).symm
  have hsum_z : ∑ n ∈ s, (c n : ℝ) * lamLogPrime n = 0 := by
    have h1 : ∑ n ∈ s, (D : ℝ) * ((g n : ℝ) * lamLogPrime n) = 0 := by
      rw [← Finset.mul_sum]; simpa [Rat.smul_def] using congr_arg ((D : ℝ) * ·) hsum
    rw [← h1]; refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [hc_cast n hn]; ring
  let s_pos := s.filter (fun n ↦ 0 < c n)
  let s_neg := s.filter (fun n ↦ c n < 0)
  have h_split_eq : ∑ n ∈ s_pos, ((c n).natAbs : ℝ) * lamLogPrime n =
      ∑ n ∈ s_neg, ((c n).natAbs : ℝ) * lamLogPrime n := by
    have h_part := (Finset.sum_filter_add_sum_filter_not s (fun n ↦ 0 < c n)
      (fun n ↦ (c n : ℝ) * lamLogPrime n)).symm
    have h_pos_eq : ∑ n ∈ s.filter (fun n ↦ 0 < c n), (c n : ℝ) * lamLogPrime n =
        ∑ n ∈ s_pos, ((c n).natAbs : ℝ) * lamLogPrime n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hp : 0 < c n := (Finset.mem_filter.mp hn).2
      rw [Nat.cast_natAbs, abs_of_pos hp]
    have h_neg_eq : ∑ n ∈ s.filter (fun n ↦ ¬ 0 < c n), (c n : ℝ) * lamLogPrime n =
        - ∑ n ∈ s_neg, ((c n).natAbs : ℝ) * lamLogPrime n := by
      rw [← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hpos : 0 < c n
      · simp [hpos, show ¬ c n < 0 by omega]
      · by_cases hzero : c n = 0
        · simp [hzero]
        · have hneg : c n < 0 := by omega
          simp [hpos, hneg, Nat.cast_natAbs, abs_of_neg hneg]
    linarith
  have h_prod_eq : (∏ n ∈ s_pos, (Nat.nth Nat.Prime n) ^ (c n).natAbs) =
      ∏ n ∈ s_neg, (Nat.nth Nat.Prime n) ^ (c n).natAbs := by
    have hexp := congr_arg Real.exp h_split_eq
    have h_exp_prod : ∀ T : Finset ℕ,
        Real.exp (∑ n ∈ T, ((c n).natAbs : ℝ) * lamLogPrime n) =
          ((∏ n ∈ T, (Nat.nth Nat.Prime n) ^ (c n).natAbs : ℕ) : ℝ) := by
      intro T
      rw [Real.exp_sum, Nat.cast_prod]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) :=
        Nat.cast_pos.mpr (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).pos
      rw [lamLogPrime, mul_comm, Real.exp_mul, Real.exp_log hp_pos, Real.rpow_natCast,
        Nat.cast_pow]
    rw [h_exp_prod s_pos, h_exp_prod s_neg] at hexp
    exact Nat.cast_injective hexp
  have hck0 : c k = 0 := by
    by_contra hck_ne
    let pk := Nat.nth Nat.Prime k
    have hpk_prime : Nat.Prime pk := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    have h_fac_val : ∀ T : Finset ℕ,
        (∏ n ∈ T, (Nat.nth Nat.Prime n) ^ (c n).natAbs).factorization pk =
          if k ∈ T then (c k).natAbs else 0 := by
      intro T
      rw [Nat.factorization_prod fun n _ ↦ pow_ne_zero _
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).ne_zero]
      have h_finsupp : ∀ (F : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ n ∈ F, f n) pk = ∑ n ∈ F, f n pk :=
        fun F f ↦ by simp
      rw [h_finsupp]
      have h_each : ∀ n ∈ T,
          ((Nat.nth Nat.Prime n) ^ (c n).natAbs).factorization pk =
            if n = k then (c k).natAbs else 0 := by
        intro n _
        have hpn : Nat.Prime (Nat.nth Nat.Prime n) :=
          Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
        rw [hpn.factorization_pow]
        by_cases hnk : n = k
        · subst hnk
          simp [pk]
        · have hne : Nat.nth Nat.Prime n ≠ pk :=
            (Nat.nth_injective Nat.infinite_setOfPred_prime).ne hnk
          simp [hnk, hne]
      rw [Finset.sum_congr rfl h_each, Finset.sum_ite_eq']
    have h_fac_eq := congr_arg (fun m : ℕ ↦ m.factorization pk) h_prod_eq
    rw [h_fac_val s_pos, h_fac_val s_neg] at h_fac_eq
    rcases lt_or_gt_of_ne hck_ne with hneg | hpos
    · have hk_neg : k ∈ s_neg := Finset.mem_filter.mpr ⟨hk, hneg⟩
      have hk_npos : k ∉ s_pos := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
      simp only [hk_npos, ↓reduceIte, hk_neg] at h_fac_eq
      exact hck_ne (Int.natAbs_eq_zero.mp h_fac_eq.symm)
    · have hk_pos : k ∈ s_pos := Finset.mem_filter.mpr ⟨hk, hpos⟩
      have hk_nneg : k ∉ s_neg := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
      simp only [hk_pos, ↓reduceIte, hk_nneg] at h_fac_eq
      exact hck_ne (Int.natAbs_eq_zero.mp h_fac_eq)
  have h_prod_zero : (D : ℚ) * g k = 0 := by
    rw [h_mul_den k hk, hck0, Int.cast_zero]
  exact (mul_eq_zero.mp h_prod_zero).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')

/-- The subspace $\mathcal{D}_\infty^{(1)}((\log n)) \subseteq \mathcal{D}_\infty((\log n))$ of
$1$-homogeneous ordinary Dirichlet series $\sum_{n=0}^\infty a_n (n+1)^{-s}$ whose coefficients
$a_n$ vanish unless $n + 1$ is prime (`main.tex:696–705`). -/
def DInftyOneHomog : Type :=
  {D : DInfty lamLog // ∀ n : ℕ, D.1 n ≠ 0 → Nat.Prime (n + 1)}

noncomputable instance instAddCommGroupDInftyOneHomog : AddCommGroup DInftyOneHomog where
  zero := ⟨0, fun _ h ↦ absurd (by simp) h⟩
  add x y := ⟨x.1 + y.1, fun n h ↦ by
    by_contra hp
    have hx0 : x.1.1 n = 0 := by_contra fun h0 ↦ hp (x.2 n h0)
    have hy0 : y.1.1 n = 0 := by_contra fun h0 ↦ hp (y.2 n h0)
    exact h (show x.1.1 n + y.1.1 n = 0 by rw [hx0, hy0, add_zero])⟩
  neg x := ⟨-x.1, fun n h ↦ by
    by_contra hp
    have hx0 : x.1.1 n = 0 := by_contra fun h0 ↦ hp (x.2 n h0)
    exact h (show -x.1.1 n = 0 by rw [hx0, neg_zero])⟩
  sub x y := ⟨x.1 - y.1, fun n h ↦ by
    by_contra hp
    have hx0 : x.1.1 n = 0 := by_contra fun h0 ↦ hp (x.2 n h0)
    have hy0 : y.1.1 n = 0 := by_contra fun h0 ↦ hp (y.2 n h0)
    exact h (show x.1.1 n - y.1.1 n = 0 by rw [hx0, hy0, sub_zero])⟩
  nsmul k x := ⟨k • x.1, fun n h ↦ by
    by_contra hp
    have hx0 : x.1.1 n = 0 := by_contra fun h0 ↦ hp (x.2 n h0)
    exact h (show k • x.1.1 n = 0 by rw [hx0, smul_zero])⟩
  zsmul k x := ⟨k • x.1, fun n h ↦ by
    by_contra hp
    have hx0 : x.1.1 n = 0 := by_contra fun h0 ↦ hp (x.2 n h0)
    exact h (show k • x.1.1 n = 0 by rw [hx0, smul_zero])⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)

noncomputable instance instModuleDInftyOneHomog : Module ℂ DInftyOneHomog where
  smul c x := ⟨c • x.1, fun n h ↦ by
    by_contra hp
    have hx0 : x.1.1 n = 0 := by_contra fun h0 ↦ hp (x.2 n h0)
    exact h (show c * x.1.1 n = 0 by rw [hx0, mul_zero])⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul _ _)

/-- Norm on the $1$-homogeneous subspace $\mathcal{D}_\infty^{(1)}((\log n))$ induced by
`DInfty.norm`. -/
@[instance_reducible]
noncomputable def dInftyOneHomogNormInst : Norm DInftyOneHomog :=
  ⟨fun D ↦ DInfty.norm isFrequency_lamLog D.1⟩

lemma dInftyOneHomogNormedSpaceCore :
    let := dInftyOneHomogNormInst
    NormedSpace.Core ℂ DInftyOneHomog :=
  let := dInftyOneHomogNormInst
  let := normedAddCommGroupDInfty isFrequency_lamLog
  let := normedSpaceDInfty isFrequency_lamLog
  { norm_eq_zero_iff := fun D ↦ by
      constructor
      · intro hD
        exact Subtype.ext (DInfty.eq_zero_of_norm_eq_zero isFrequency_lamLog hD)
      · rintro rfl
        exact DInfty.norm_zero isFrequency_lamLog
    norm_smul := fun c D ↦ DInfty.norm_smul isFrequency_lamLog c D.1
    norm_triangle := fun D₁ D₂ ↦ DInfty.norm_add_le isFrequency_lamLog D₁.1 D₂.1
    norm_nonneg := fun D ↦ DInfty.norm_nonneg isFrequency_lamLog D.1 }

/-- Normed $\mathbb{C}$-space structure on $\mathcal{D}_\infty^{(1)}((\log n))$. -/
@[instance_reducible]
noncomputable def normedAddCommGroupDInftyOneHomog : NormedAddCommGroup DInftyOneHomog :=
  let := dInftyOneHomogNormInst
  NormedAddCommGroup.ofCore dInftyOneHomogNormedSpaceCore

/-- Complex normed vector space structure on $\mathcal{D}_\infty^{(1)}((\log n))$. -/
@[instance_reducible]
noncomputable def normedSpaceDInftyOneHomog :
    let := normedAddCommGroupDInftyOneHomog
    NormedSpace ℂ DInftyOneHomog :=
  let := dInftyOneHomogNormInst
  let := normedAddCommGroupDInftyOneHomog
  NormedSpace.ofCore dInftyOneHomogNormedSpaceCore

private lemma partialSum_lamLog_eq_lamLogPrime (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, a n ≠ 0 → Nat.Prime (n + 1)) (M : ℕ) (s : ℂ) :
    partialSum lamLog a (Nat.nth Nat.Prime M - 1) s =
      partialSum lamLogPrime (fun k ↦ a (Nat.nth Nat.Prime k - 1)) M s := by
  have hp_pos : ∀ k, 0 < Nat.nth Nat.Prime k := fun k ↦
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
  have hpM : 1 ≤ Nat.nth Nat.Prime M := hp_pos M
  let f : ℕ → ℕ := fun k ↦ Nat.nth Nat.Prime k - 1
  rw [partialSum_def, partialSum_def]
  rw [← Finset.sum_filter_ne_zero (Finset.range (Nat.nth Nat.Prime M - 1 + 1))]
  symm
  rw [← Finset.sum_filter_ne_zero (Finset.range (M + 1))]
  have hlam_eq : ∀ k : ℕ, lamLog (f k) = lamLogPrime k := fun k ↦ by
    dsimp [lamLog, lamLogPrime, f]
    have hsub : ((Nat.nth Nat.Prime k - 1 : ℕ) : ℝ) + 1 = (Nat.nth Nat.Prime k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (hp_pos k)
    rw [hsub]
  refine Finset.sum_bij (fun k _ ↦ f k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
    (fun m hm ↦ ?_) (fun k _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, ne_eq] at hk ⊢
    refine ⟨?_, ?_⟩
    · have hk_le : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime M :=
        (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_iff.mp hk.1)
      dsimp [f]; omega
    · intro hzero
      apply hk.2
      rw [← hlam_eq k]
      exact hzero
  · have hk : Nat.nth Nat.Prime k₁ = Nat.nth Nat.Prime k₂ := by
      have h1 := hp_pos k₁; have h2 := hp_pos k₂; dsimp [f] at heq; omega
    exact Nat.nth_injective Nat.infinite_setOfPred_prime hk
  · simp only [Finset.mem_filter, Finset.mem_range, ne_eq] at hm
    have ham : a m ≠ 0 := fun h0 ↦ hm.2 (by simp [h0])
    have hm_prime : Nat.Prime (m + 1) := ha m ham
    let k : ℕ := Nat.count Nat.Prime (m + 1)
    have hfk : f k = m := by
      dsimp [f, k]; rw [Nat.nth_count hm_prime]; omega
    have hk_le : k ≤ M := by
      rw [← Nat.nth_le_nth Nat.infinite_setOfPred_prime]
      change Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime M
      have h_pk : Nat.nth Nat.Prime k = m + 1 := Nat.nth_count hm_prime
      have hm_lt : m < Nat.nth Nat.Prime M - 1 + 1 := hm.1
      have hk_pos := hp_pos k
      omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩, hfk⟩
    have hm_eq : f k = m := hfk
    change a (f k) * Complex.exp (-(lamLogPrime k : ℂ) * s) ≠ 0
    rw [hm_eq, ← hlam_eq k, hm_eq]
    exact hm.2
  · rw [hlam_eq k]

private lemma tendsto_partialSum_lamLogPrime_of_oneHomog {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, a n ≠ 0 → Nat.Prime (n + 1)) {s L : ℂ}
    (hL : Tendsto (fun N ↦ partialSum lamLog a N s) atTop (𝓝 L)) :
    Tendsto (fun M ↦ partialSum lamLogPrime (fun k ↦ a (Nat.nth Nat.Prime k - 1)) M s)
      atTop (𝓝 L) := by
  let idx : ℕ → ℕ := fun k ↦ Nat.nth Nat.Prime k - 1
  have hidx : Tendsto idx atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ ?_⟩
    have hle : k ≤ Nat.nth Nat.Prime k :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le k
    dsimp [idx]; omega
  exact (hL.comp hidx).congr fun M ↦ partialSum_lamLog_eq_lamLogPrime a ha M s

/-- Projection of a $1$-homogeneous ordinary Dirichlet series to a $(\log p_n)$-Dirichlet
series (`main.tex:701–705`). -/
noncomputable def DInftyOneHomog.toDInftyLogPrime (D : DInftyOneHomog) : DInfty lamLogPrime :=
  ⟨fun k ↦ D.1.1 (Nat.nth Nat.Prime k - 1), by
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · obtain ⟨L, hL⟩ := D.1.2.1 s hs
      exact ⟨L, tendsto_partialSum_lamLogPrime_of_oneHomog D.2 hL⟩
    · obtain ⟨C, hC0, hC⟩ := D.1.2.2
      refine ⟨C, hC0, fun s hs ↦ ?_⟩
      have hsum_eq : seriesSum lamLogPrime (fun k ↦ D.1.1 (Nat.nth Nat.Prime k - 1)) s =
          seriesSum lamLog D.1.1 s := by
        obtain ⟨L, hL⟩ := D.1.2.1 s hs
        have hL' := tendsto_partialSum_lamLogPrime_of_oneHomog D.2 hL
        rw [ConvergesAt.seriesSum_eq hL, ConvergesAt.seriesSum_eq hL']
      rw [hsum_eq]; exact hC s hs⟩

private lemma seriesSum_toDInftyLogPrime (D : DInftyOneHomog) {s : ℂ}
    (hs : s ∈ rightHalfPlane) :
    seriesSum lamLogPrime (D.toDInftyLogPrime).1 s = seriesSum lamLog D.1.1 s := by
  obtain ⟨L, hL⟩ := D.1.2.1 s hs
  have hL' := tendsto_partialSum_lamLogPrime_of_oneHomog D.2 hL
  exact (ConvergesAt.seriesSum_eq hL').trans (ConvergesAt.seriesSum_eq hL).symm

/-- **Corollary 4.9 (`main.tex:701–705`)**: $\mathcal{D}_\infty^{(1)}((\log n)) =
\mathcal{D}_\infty((\log p_n))$ isometrically. -/
noncomputable def dInftyOneHomogLinearIsometryEquivDInftyLogPrime :
    let := normedAddCommGroupDInftyOneHomog
    let := normedSpaceDInftyOneHomog
    let := normedAddCommGroupDInfty isFrequency_lamLogPrime
    let := normedSpaceDInfty isFrequency_lamLogPrime
    DInftyOneHomog ≃ₗᵢ[ℂ] DInfty lamLogPrime :=
  let := normedAddCommGroupDInftyOneHomog
  let := normedSpaceDInftyOneHomog
  let := normedAddCommGroupDInfty isFrequency_lamLogPrime
  let := normedSpaceDInfty isFrequency_lamLogPrime
  { toFun := DInftyOneHomog.toDInftyLogPrime
    invFun := fun b ↦
      let hsum_b : Summable (fun k ↦ ‖b.1 k‖) :=
        (summable_norm_of_linearIndependent isFrequency_lamLogPrime
          linearIndependent_log_nthPrime (DInfty.toDInftyExt isFrequency_lamLogPrime b)).1
      let a : ℕ → ℂ := fun n ↦ if Nat.Prime (n + 1) then b.1 (Nat.count Nat.Prime (n + 1)) else 0
      have ha_supp : ∀ n : ℕ, a n ≠ 0 → Nat.Prime (n + 1) := fun n hn ↦ by
        by_contra hp; simp [a, hp] at hn
      have ha_l1 : Summable (fun n : ℕ ↦ ‖a n‖) := by
        refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := ∑' k, ‖b.1 k‖) fun N ↦ ?_
        let f : ℕ → ℕ := fun n ↦ Nat.count Nat.Prime (n + 1)
        have h_bij : ∑ n ∈ (Finset.range N).filter (fun n ↦ Nat.Prime (n + 1)), ‖b.1 (f n)‖ ≤
            ∑ k ∈ ((Finset.range N).filter (fun n ↦ Nat.Prime (n + 1))).image f, ‖b.1 k‖ := by
          rw [Finset.sum_image]
          intro n₁ hn₁ n₂ hn₂ heq
          have hp₁ : Nat.Prime (n₁ + 1) := (Finset.mem_filter.mp hn₁).2
          have hp₂ : Nat.Prime (n₂ + 1) := (Finset.mem_filter.mp hn₂).2
          have h1 : n₁ + 1 = n₂ + 1 := by
            calc n₁ + 1 = Nat.nth Nat.Prime (f n₁) := (Nat.nth_count hp₁).symm
              _ = Nat.nth Nat.Prime (f n₂) := by rw [heq]
              _ = n₂ + 1 := Nat.nth_count hp₂
          omega
        calc ∑ n ∈ Finset.range N, ‖a n‖
            = ∑ n ∈ (Finset.range N).filter (fun n ↦ Nat.Prime (n + 1)), ‖b.1 (f n)‖ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              dsimp [a, f]; split_ifs <;> simp
          _ ≤ ∑ k ∈ ((Finset.range N).filter (fun n ↦ Nat.Prime (n + 1))).image f, ‖b.1 k‖ :=
              h_bij
          _ ≤ ∑' k, ‖b.1 k‖ := hsum_b.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
      ⟨⟨a, inDInfty_of_summable_norm isFrequency_lamLog ha_l1⟩, ha_supp⟩
    left_inv := fun D ↦ by
      apply Subtype.ext; apply Subtype.ext; ext n
      by_cases hp : Nat.Prime (n + 1)
      · simp [DInftyOneHomog.toDInftyLogPrime, hp]
      · have h0 : D.1.1 n = 0 := by_contra fun hne ↦ hp (D.2 n hne)
        simp [hp, h0]
    right_inv := fun b ↦ by
      apply Subtype.ext; ext k
      have hk_prime : Nat.Prime (Nat.nth Nat.Prime k) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
      have hk_pos : 1 ≤ Nat.nth Nat.Prime k := hk_prime.pos
      have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime k - 1 + 1) = k := by
        rw [Nat.sub_add_cancel hk_pos, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
      have hp' : Nat.Prime (Nat.nth Nat.Prime k - 1 + 1) := by
        rwa [Nat.sub_add_cancel hk_pos]
      simp [DInftyOneHomog.toDInftyLogPrime, hp', hcnt]
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl
    norm_map' := fun D ↦ by
      let D1 : DInfty lamLog := D.1
      let D2 : DInfty lamLogPrime := D.toDInftyLogPrime
      change (DInfty.toDInftyExt isFrequency_lamLogPrime D2).norm =
        (DInfty.toDInftyExt isFrequency_lamLog D1).norm
      refine le_antisymm ?_ ?_
      · refine DInftyExt.norm_le_of_forall_norm_le _
          (DInftyExt.norm_nonneg _) fun s hs ↦ ?_
        rw [DInfty.toDInftyExt_eqOn_seriesSum isFrequency_lamLogPrime D2 hs,
          seriesSum_toDInftyLogPrime D hs,
          ← DInfty.toDInftyExt_eqOn_seriesSum isFrequency_lamLog D1 hs]
        exact (DInfty.toDInftyExt isFrequency_lamLog D1).norm_extFun_apply_le hs
      · refine DInftyExt.norm_le_of_forall_norm_le _
          (DInftyExt.norm_nonneg _) fun s hs ↦ ?_
        rw [DInfty.toDInftyExt_eqOn_seriesSum isFrequency_lamLog D1 hs,
          ← seriesSum_toDInftyLogPrime D hs,
          ← DInfty.toDInftyExt_eqOn_seriesSum isFrequency_lamLogPrime D2 hs]
        exact (DInfty.toDInftyExt isFrequency_lamLogPrime D2).norm_extFun_apply_le hs }

/-- **Corollary 4.9 (`main.tex:701–705`)**: $\mathcal{D}_\infty^{(1)}((\log n)) =
\mathcal{D}_\infty((\log p_n)) = \ell_1$ isometrically. -/
noncomputable def dInftyOneHomogLinearIsometryEquivLpOne :
    let := normedAddCommGroupDInftyOneHomog
    let := normedSpaceDInftyOneHomog
    DInftyOneHomog ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  let := normedAddCommGroupDInftyOneHomog
  let := normedSpaceDInftyOneHomog
  let := normedAddCommGroupDInfty isFrequency_lamLogPrime
  let := normedSpaceDInfty isFrequency_lamLogPrime
  dInftyOneHomogLinearIsometryEquivDInftyLogPrime.trans
    (dInftyLinearIsometryEquivLpOne isFrequency_lamLogPrime linearIndependent_log_nthPrime)

end Papers.arxiv_1812_04925
