module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Hung Cuong, Yongdo Lim, Nguyen Dong
   Yen, "Convergence of a Solution Algorithm in Indefinite Quadratic Programming",
   arXiv:1810.02044, https://arxiv.org/abs/1810.02044. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02044.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Basic Properties of DCA Sequences, Quadratic Growth, and KKT Segments

Formalization of basic properties of DCA sequences, restart value finiteness, and foundational
KKT/strict-minimizer lemmas from Cuong, Lim, and Yen,
"Convergence of a Solution Algorithm in Indefinite Quadratic Programming" (`arXiv:1810.02044`):

1. **General DCA sequence properties (Theorem 2.2 & Remark 2.3)**:
   - Sufficient decrease `dcSeq_descent_of_pos` ($k \ge 1$) and `dcSeq_descent_of_mem`
     ($k \ge 0$ for feasible $x^0$).
   - Objective convergence in `EReal` (`dcSeq_obj_tendsto_ereal`) and in `ℝ` when bounded below
     (`dcSeq_obj_tendsto_of_bddBelow`).
   - Stationarity of every cluster point (`dcSeq_clusterPt_isStationaryPoint`) and objective upper
     bound `dcSeq_clusterPt_obj_le_of_mem` for feasible restarts.
   - Asymptotic step vanishing `‖x^{k+1} - x^k‖ → 0` under `BddBelow`
     (`dcSeq_step_diff_tendsto_zero_of_bddBelow`).
2. **Specializations to Algorithm A and Algorithm B**:
   - Exact identifications `algASeq_eq_dcSeq` and `algBSeq_eq_dcSeq`, decrease, convergence of
     objective values in `EReal` and `ℝ`, stationarity of cluster points, and step vanishing.
3. **Quadratic growth and KKT constancy lemmas**:
   - `exists_sq_growth_of_isLocallyUniqueSolution`: quadratic growth near a locally unique
     solution on a polyhedron.
   - `iqpObj_eqOn_segment_of_subset_iqpKKTSet`: constancy of `iqpObj Q q` along any segment inside
     `iqpKKTSet Q q A b`.
   - `convex_iqpKKTSet_inter_iqpPseudoFace`: convexity of `C^* ∩ F_α`.
   - `finite_iqpObj_image_iqpKKTSet` and `ncard_iqpObj_image_iqpKKTSet_le`: finiteness and
     $2^m$ upper bound on distinct objective values on `C^*` for DC restart termination.

## Main declarations

- `dcAuxStep_descent`, `dcSeq_descent_of_pos`, `dcSeq_descent_of_mem`,
  `dcSeq_obj_antitone_of_pos`, `dcSeq_obj_antitone_of_mem`, `dcSeq_obj_tendsto_ereal`,
  `dcSeq_obj_tendsto_of_bddBelow`, `dcSeq_step_diff_tendsto_zero_of_bddBelow`,
  `dcSeq_clusterPt_isStationaryPoint`, `dcSeq_clusterPt_obj_le_of_mem`.
- `algASeq_eq_dcSeq`, `algBSeq_eq_dcSeq`, `algBSeq_descent_of_pos`, `algBSeq_descent_of_mem`,
  `algBSeq_obj_tendsto_ereal`, `algBSeq_obj_tendsto_of_bddBelow`,
  `algBSeq_clusterPt_isStationaryPoint`, `algBSeq_clusterPt_obj_le_of_mem`,
  `algBSeq_step_diff_tendsto_zero_of_bddBelow`, `algASeq_obj_tendsto_ereal`,
  `algASeq_obj_tendsto_of_bddBelow`, `algASeq_basic_properties`.
- `iqpObj_eqOn_segment_of_subset_iqpKKTSet`, `convex_iqpKKTSet_inter_iqpPseudoFace`,
  `finite_iqpObj_image_iqpKKTSet`, `ncard_iqpObj_image_iqpKKTSet_le`,
  `exists_sq_growth_of_isLocallyUniqueSolution`.

## Source correspondence

- Theorem 2.2, Remark 2.3,
  and Section 2 restart finiteness bound (`2^m`).
- Lemma 4.2, Lemma 4.3, and convexity of `C^* ∩ F_α` (Section 4).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_1810_02044

/-! ### 1. General DCA Sequence Properties -/

section GeneralDCA

variable {m n : ℕ}

private lemma dc_eig_sum_pos [NeZero n] {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm) (hQ₂p : Q₂.PosSemidef) :
    0 < (isHermitian_of_isSymm hQ₁s).minEigenvalue +
      (isHermitian_of_isSymm hQ₂s).minEigenvalue := by
  have h1 : 0 < (isHermitian_of_isSymm hQ₁s).minEigenvalue :=
    (isHermitian_of_isSymm hQ₁s).posDef_iff_minEigenvalue_pos.mp hQ₁p
  have h2 : 0 ≤ (isHermitian_of_isSymm hQ₂s).minEigenvalue :=
    (isHermitian_of_isSymm hQ₂s).posSemidef_iff_minEigenvalue_nonneg.mp hQ₂p
  linarith

private lemma inner_toEuclideanLin_real_ge_minEigenvalue [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (v : EuclideanSpace ℝ (Fin n)) :
    (isHermitian_of_isSymm hM).minEigenvalue * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  simpa only [RCLike.re_to_real] using
    (isHermitian_of_isSymm hM).minEigenvalue_mul_norm_sq_le_re_inner v

/-- Single-step sufficient decrease for a DCA step starting at a feasible iterate `xk ∈ C`. -/
theorem dcAuxStep_descent [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : Q = Q₁ - Q₂)
    (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ iqpConstraintSet A b) :
    iqpObj Q q (dcAuxStep Q₁ Q₂ q A b xk) ≤
      iqpObj Q q xk - (1 / 2 : ℝ) *
        ((isHermitian_of_isSymm hQ₁s).minEigenvalue +
          (isHermitian_of_isSymm hQ₂s).minEigenvalue) *
        ‖dcAuxStep Q₁ Q₂ q A b xk - xk‖ ^ 2 := by
  set xkp1 := dcAuxStep Q₁ Q₂ q A b xk
  have hmin := isMinOn_dcAuxStep hQ₁p Q₂ q A b ⟨xk, hxk⟩ xk
  have hvi : 0 ≤ ⟪iqpGrad Q₁ (q - Q₂ *ᵥ xk.ofLp) xkp1, xk - xkp1⟫_ℝ :=
    VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
      hmin.1 (convex_iqpConstraintSet A b) hmin.2.isLocalMinOn
      (hasGradientAt_iqpObj hQ₁s (q - Q₂ *ᵥ xk.ofLp) xkp1) (xk - xkp1)
      (VariationalAnalysis.sub_mem_feasibleDirCone hxk)
  have hphi : dcPhi Q₁ q xk - dcPhi Q₁ q xkp1 =
      ⟪Q₁.toEuclideanLin xkp1 + WithLp.toLp 2 q, xk - xkp1⟫_ℝ +
        (1 / 2 : ℝ) * ⟪xk - xkp1, Q₁.toEuclideanLin (xk - xkp1)⟫_ℝ :=
    iqpObj_sub_eq hQ₁s q xkp1 xk
  have hpsi : dcPsi Q₂ xkp1 - dcPsi Q₂ xk =
      ⟪Q₂.toEuclideanLin xk, xkp1 - xk⟫_ℝ +
        (1 / 2 : ℝ) * ⟪xkp1 - xk, Q₂.toEuclideanLin (xkp1 - xk)⟫_ℝ := by
    have h0 := iqpObj_sub_eq hQ₂s 0 xk xkp1
    have hzero : WithLp.toLp 2 (0 : Fin n → ℝ) = 0 := rfl
    rw [hzero, add_zero] at h0
    exact h0
  have hgrad_split :
      ⟪Q₁.toEuclideanLin xkp1 + WithLp.toLp 2 q, xk - xkp1⟫_ℝ +
        ⟪Q₂.toEuclideanLin xk, xkp1 - xk⟫_ℝ =
        ⟪iqpGrad Q₁ (q - Q₂ *ᵥ xk.ofLp) xkp1, xk - xkp1⟫_ℝ := by
    have h1 : xkp1 - xk = -(xk - xkp1) := (neg_sub xk xkp1).symm
    have hvec : Q₁.toEuclideanLin xkp1 + WithLp.toLp 2 q - Q₂.toEuclideanLin xk =
        iqpGrad Q₁ (q - Q₂ *ᵥ xk.ofLp) xkp1 := by
      ext i; simp [iqpGrad_apply, sub_eq_add_neg]; ring
    rw [h1, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, hvec]
  have hq2_sym : ⟪xkp1 - xk, Q₂.toEuclideanLin (xkp1 - xk)⟫_ℝ =
      ⟪xk - xkp1, Q₂.toEuclideanLin (xk - xkp1)⟫_ℝ := by
    have h1 : xkp1 - xk = -(xk - xkp1) := (neg_sub xk xkp1).symm
    rw [h1, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hnorm_sym : ‖xk - xkp1‖ ^ 2 = ‖xkp1 - xk‖ ^ 2 := by rw [norm_sub_rev]
  have heig1 := inner_toEuclideanLin_real_ge_minEigenvalue hQ₁s (xk - xkp1)
  have heig2 := inner_toEuclideanLin_real_ge_minEigenvalue hQ₂s (xk - xkp1)
  have hf_diff : iqpObj Q q xk - iqpObj Q q xkp1 =
      (dcPhi Q₁ q xk - dcPhi Q₁ q xkp1) + (dcPsi Q₂ xkp1 - dcPsi Q₂ xk) := by
    rw [iqpObj_eq_dcPhi_sub_dcPsi hQ, iqpObj_eq_dcPhi_sub_dcPsi hQ]; ring
  have hcomb : (1 / 2 : ℝ) *
      ((isHermitian_of_isSymm hQ₁s).minEigenvalue +
        (isHermitian_of_isSymm hQ₂s).minEigenvalue) *
      ‖xkp1 - xk‖ ^ 2 ≤ iqpObj Q q xk - iqpObj Q q xkp1 := by
    calc (1 / 2 : ℝ) *
          ((isHermitian_of_isSymm hQ₁s).minEigenvalue +
            (isHermitian_of_isSymm hQ₂s).minEigenvalue) *
          ‖xkp1 - xk‖ ^ 2
        = (1 / 2 : ℝ) * ((isHermitian_of_isSymm hQ₁s).minEigenvalue * ‖xk - xkp1‖ ^ 2 +
            (isHermitian_of_isSymm hQ₂s).minEigenvalue * ‖xk - xkp1‖ ^ 2) := by
          rw [hnorm_sym]; ring
      _ ≤ ⟪iqpGrad Q₁ (q - Q₂ *ᵥ xk.ofLp) xkp1, xk - xkp1⟫_ℝ +
            (1 / 2 : ℝ) * ⟪xk - xkp1, Q₁.toEuclideanLin (xk - xkp1)⟫_ℝ +
            (1 / 2 : ℝ) * ⟪xk - xkp1, Q₂.toEuclideanLin (xk - xkp1)⟫_ℝ := by
          linarith
      _ = iqpObj Q q xk - iqpObj Q q xkp1 := by
          rw [hf_diff, hphi, hpsi, hq2_sym, ← hgrad_split]; ring
  linarith

/-- Sufficient decrease of a DCA sequence at steps `k ≥ 1`. -/
theorem dcSeq_descent_of_pos [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : Q = Q₁ - Q₂)
    (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 1)) ≤
      iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ k) - (1 / 2 : ℝ) *
        ((isHermitian_of_isSymm hQ₁s).minEigenvalue +
          (isHermitian_of_isSymm hQ₂s).minEigenvalue) *
        ‖dcSeq Q₁ Q₂ q A b x₀ (k + 1) - dcSeq Q₁ Q₂ q A b x₀ k‖ ^ 2 :=
  dcAuxStep_descent hQ hQ₁s hQ₁p hQ₂s q A b (dcSeq_mem_of_pos hQ₁p Q₂ q A b hne x₀ hk)

/-- When the initial point `x₀ ∈ C` is feasible, sufficient decrease holds for all `k ≥ 0`. -/
theorem dcSeq_descent_of_mem [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : Q = Q₁ - Q₂)
    (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpConstraintSet A b) (k : ℕ) :
    iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 1)) ≤
      iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ k) - (1 / 2 : ℝ) *
        ((isHermitian_of_isSymm hQ₁s).minEigenvalue +
          (isHermitian_of_isSymm hQ₂s).minEigenvalue) *
        ‖dcSeq Q₁ Q₂ q A b x₀ (k + 1) - dcSeq Q₁ Q₂ q A b x₀ k‖ ^ 2 := by
  have hmem : dcSeq Q₁ Q₂ q A b x₀ k ∈ iqpConstraintSet A b := by
    cases k with
    | zero => exact hx₀
    | succ j => exact dcSeq_mem_of_pos hQ₁p Q₂ q A b ⟨x₀, hx₀⟩ x₀ (Nat.succ_pos j)
  exact dcAuxStep_descent hQ hQ₁s hQ₁p hQ₂s q A b hmem

/-- Objective values along a DCA sequence are nonincreasing from `k = 1` onwards. -/
theorem dcSeq_obj_antitone_of_pos [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q = Q₁ - Q₂) (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm)
    (hQ₂p : Q₂.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k : ℕ ↦ iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 1))) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdesc := dcSeq_descent_of_pos hQ hQ₁s hQ₁p hQ₂s q A b hne x₀ (Nat.le_add_left 1 k)
  have hpos := dc_eig_sum_pos hQ₁s hQ₁p hQ₂s hQ₂p
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      ((isHermitian_of_isSymm hQ₁s).minEigenvalue +
        (isHermitian_of_isSymm hQ₂s).minEigenvalue) *
      ‖dcSeq Q₁ Q₂ q A b x₀ (k + 2) - dcSeq Q₁ Q₂ q A b x₀ (k + 1)‖ ^ 2 := by positivity
  linarith

/-- When `x₀ ∈ C` is feasible, objective values along a DCA sequence are nonincreasing from
`k = 0`. -/
theorem dcSeq_obj_antitone_of_mem [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q = Q₁ - Q₂) (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm)
    (hQ₂p : Q₂.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpConstraintSet A b) :
    Antitone (fun k : ℕ ↦ iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdesc := dcSeq_descent_of_mem hQ hQ₁s hQ₁p hQ₂s q A b hx₀ k
  have hpos := dc_eig_sum_pos hQ₁s hQ₁p hQ₂s hQ₂p
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      ((isHermitian_of_isSymm hQ₁s).minEigenvalue +
        (isHermitian_of_isSymm hQ₂s).minEigenvalue) *
      ‖dcSeq Q₁ Q₂ q A b x₀ (k + 1) - dcSeq Q₁ Q₂ q A b x₀ k‖ ^ 2 := by positivity
  linarith

/-- Unconditionally, `{f(x^k)}` converges in `EReal` to an upper bound `f_*` for the optimal
value on `C`. -/
theorem dcSeq_obj_tendsto_ereal [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q = Q₁ - Q₂) (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm)
    (hQ₂p : Q₂.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ fStar : EReal,
      Tendsto (fun k ↦ (iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ k) : EReal)) atTop (𝓝 fStar) ∧
      (⨅ y ∈ iqpConstraintSet A b, (iqpObj Q q y : EReal)) ≤ fStar ∧ fStar < ⊤ := by
  let g : ℕ → EReal := fun k ↦ (iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 1)) : EReal)
  have hg_anti : Antitone g := fun i j hij ↦
    EReal.coe_le_coe_iff.mpr (dcSeq_obj_antitone_of_pos hQ hQ₁s hQ₁p hQ₂s hQ₂p q A b hne x₀ hij)
  refine ⟨⨅ k, g k, ?_, ?_, ?_⟩
  · have ht : Tendsto g atTop (𝓝 (⨅ k, g k)) := tendsto_atTop_iInf hg_anti
    exact (tendsto_add_atTop_iff_nat 1).mp ht
  · refine le_iInf fun k ↦ ?_
    have hxk := dcSeq_mem_of_pos hQ₁p Q₂ q A b hne x₀ (Nat.succ_pos k)
    exact iInf₂_le (dcSeq Q₁ Q₂ q A b x₀ (k + 1)) hxk
  · exact (iInf_le g 0).trans_lt (EReal.coe_lt_top _)

/-- When `f` is bounded below on `C`, `{f(x^k)}` converges in `ℝ` to an upper bound
`f_* ≥ inf_{x ∈ C} f(x)`. -/
theorem dcSeq_obj_tendsto_of_bddBelow [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q = Q₁ - Q₂) (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm)
    (hQ₂p : Q₂.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty)
    (hbdd : BddBelow (iqpObj Q q '' iqpConstraintSet A b))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ fStar : ℝ,
      Tendsto (fun k ↦ iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ k)) atTop (𝓝 fStar) ∧
      sInf (iqpObj Q q '' iqpConstraintSet A b) ≤ fStar ∧
      ∀ k ≥ 1, fStar ≤ iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ k) := by
  let g : ℕ → ℝ := fun k ↦ iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 1))
  have hg_anti : Antitone g :=
    dcSeq_obj_antitone_of_pos hQ hQ₁s hQ₁p hQ₂s hQ₂p q A b hne x₀
  have ⟨m₀, hm₀⟩ := hbdd
  have hg_bdd : BddBelow (Set.range g) := by
    refine ⟨m₀, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hm₀ ⟨_, dcSeq_mem_of_pos hQ₁p Q₂ q A b hne x₀ (Nat.succ_pos k), rfl⟩
  refine ⟨⨅ k, g k, ?_, ?_, ?_⟩
  · exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf hg_anti hg_bdd)
  · refine le_ciInf fun k ↦ ?_
    exact csInf_le hbdd ⟨_, dcSeq_mem_of_pos hQ₁p Q₂ q A b hne x₀ (Nat.succ_pos k), rfl⟩
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ciInf_le hg_bdd j

/-- If `f` is bounded below on `C`, then `lim_{k → ∞} ‖x^{k+1} - x^k‖ = 0`. -/
theorem dcSeq_step_diff_tendsto_zero_of_bddBelow [NeZero n]
    {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : Q = Q₁ - Q₂) (hQ₁s : Q₁.IsSymm)
    (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm) (hQ₂p : Q₂.PosSemidef)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty)
    (hbdd : BddBelow (iqpObj Q q '' iqpConstraintSet A b))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ ‖dcSeq Q₁ Q₂ q A b x₀ (k + 1) - dcSeq Q₁ Q₂ q A b x₀ k‖)
      atTop (𝓝 0) := by
  obtain ⟨fStar, hf_lim, _⟩ :=
    dcSeq_obj_tendsto_of_bddBelow hQ hQ₁s hQ₁p hQ₂s hQ₂p q A b hne hbdd x₀
  set γ := (isHermitian_of_isSymm hQ₁s).minEigenvalue +
    (isHermitian_of_isSymm hQ₂s).minEigenvalue
  have hγ : 0 < γ := dc_eig_sum_pos hQ₁s hQ₁p hQ₂s hQ₂p
  have hdiff_lim : Tendsto (fun k ↦ (2 / γ) *
      (iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 1)) -
        iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 2)))) atTop (𝓝 0) := by
    have h1 := ((tendsto_add_atTop_iff_nat 1).2 hf_lim).sub
      ((tendsto_add_atTop_iff_nat 2).2 hf_lim)
    simpa [sub_self, mul_zero] using h1.const_mul (2 / γ)
  have hsq_lim : Tendsto
      (fun k ↦ ‖dcSeq Q₁ Q₂ q A b x₀ (k + 2) - dcSeq Q₁ Q₂ q A b x₀ (k + 1)‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hdiff_lim
    have hdesc := dcSeq_descent_of_pos hQ hQ₁s hQ₁p hQ₂s q A b hne x₀ (Nat.le_add_left 1 k)
    have hle : (1 / 2 : ℝ) * γ *
        ‖dcSeq Q₁ Q₂ q A b x₀ (k + 2) - dcSeq Q₁ Q₂ q A b x₀ (k + 1)‖ ^ 2 ≤
        iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 1)) -
          iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 2)) := by
      linarith
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / γ)
    calc ‖dcSeq Q₁ Q₂ q A b x₀ (k + 2) - dcSeq Q₁ Q₂ q A b x₀ (k + 1)‖ ^ 2
        = (2 / γ) * ((1 / 2 : ℝ) * γ *
            ‖dcSeq Q₁ Q₂ q A b x₀ (k + 2) - dcSeq Q₁ Q₂ q A b x₀ (k + 1)‖ ^ 2) := by
          field_simp [hγ.ne']
      _ ≤ (2 / γ) * (iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 1)) -
            iqpObj Q q (dcSeq Q₁ Q₂ q A b x₀ (k + 2))) := this
  have hnorm_shift : Tendsto
      (fun k ↦ ‖dcSeq Q₁ Q₂ q A b x₀ (k + 2) - dcSeq Q₁ Q₂ q A b x₀ (k + 1)‖)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  exact (tendsto_add_atTop_iff_nat 1).mp hnorm_shift

/-- Every cluster point `xStar` of a DCA sequence is a KKT point
(`IsStationaryPoint Q q A b xStar`). -/
theorem dcSeq_clusterPt_isStationaryPoint [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q = Q₁ - Q₂) (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm)
    (hQ₂p : Q₂.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hclust : MapClusterPt xStar atTop (dcSeq Q₁ Q₂ q A b x₀)) :
    IsStationaryPoint Q q A b xStar := by
  set x := dcSeq Q₁ Q₂ q A b x₀
  have hfreq : ∀ k : ℕ, ∃ᶠ m in atTop, x m ∈ Metric.ball xStar (1 / ((k : ℝ) + 1)) := fun k ↦
    hclust.frequently (Metric.ball_mem_nhds xStar (by positivity))
  have hex : ∀ k N : ℕ, ∃ m ≥ N, x m ∈ Metric.ball xStar (1 / ((k : ℝ) + 1)) := fun k N ↦
    frequently_atTop.mp (hfreq k) N
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 1))
    fun k prev ↦ Classical.choose (hex (k + 1) (prev + 1))
  have hφ_ge1 : ∀ k : ℕ, 1 ≤ φ k := fun k ↦ by
    induction k with
    | zero => exact (Classical.choose_spec (hex 0 1)).1
    | succ k _ =>
        exact Nat.le_trans (Nat.le_add_left 1 _)
          (Classical.choose_spec (hex (k + 1) (φ k + 1))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Classical.choose_spec (hex (k + 1) (φ k + 1))).1
  have hφ_ball : ∀ k : ℕ, dist (x (φ k)) xStar < 1 / ((k : ℝ) + 1) := fun k ↦ by
    induction k with
    | zero => exact (Classical.choose_spec (hex 0 1)).2
    | succ k _ => exact (Classical.choose_spec (hex (k + 1) (φ k + 1))).2
  have hφ_lim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hφ_ball k).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat)
  have hxStar_mem : xStar ∈ iqpConstraintSet A b :=
    (isClosed_iqpConstraintSet A b).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ dcSeq_mem_of_pos hQ₁p Q₂ q A b hne x₀ (hφ_ge1 k))
  have hf_sub : Tendsto (fun k ↦ iqpObj Q q (x (φ k))) atTop (𝓝 (iqpObj Q q xStar)) :=
    ((continuous_iqpObj Q q).tendsto xStar).comp hφ_lim
  have hf_ge : ∀ k ≥ 1, iqpObj Q q xStar ≤ iqpObj Q q (x k) := fun k hk ↦ by
    have hanti := dcSeq_obj_antitone_of_pos hQ hQ₁s hQ₁p hQ₂s hQ₂p q A b hne x₀
    have hle : ∀ j, φ j ≥ k → iqpObj Q q (x (φ j)) ≤ iqpObj Q q (x k) := fun j hj ↦ by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' (hφ_ge1 j)
      have hrs : r ≤ s := by omega
      have h1 := hanti hrs
      simpa [← hr, ← hs] using h1
    have hevt : ∀ᶠ j in atTop, iqpObj Q q (x (φ j)) ≤ iqpObj Q q (x k) :=
      (hφ_mono.tendsto_atTop.eventually_ge_atTop k).mono hle
    exact le_of_tendsto hf_sub hevt
  set γ := (isHermitian_of_isSymm hQ₁s).minEigenvalue +
    (isHermitian_of_isSymm hQ₂s).minEigenvalue
  have hγ : 0 < γ := dc_eig_sum_pos hQ₁s hQ₁p hQ₂s hQ₂p
  have hφ_sub1_top : Tendsto (fun j ↦ φ j - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop (b + 1)
    exact ⟨N, fun k hk ↦ by have := hN k hk; omega⟩
  have hf_all : Tendsto (fun k ↦ iqpObj Q q (x (k + 1))) atTop (𝓝 (iqpObj Q q xStar)) := by
    have hanti := dcSeq_obj_antitone_of_pos hQ hQ₁s hQ₁p hQ₂s hQ₂p q A b hne x₀
    have hbdd : BddBelow (Set.range fun k ↦ iqpObj Q q (x (k + 1))) :=
      ⟨iqpObj Q q xStar, by rintro _ ⟨k, rfl⟩; exact hf_ge (k + 1) (Nat.succ_pos k)⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    have hsub_lim : Tendsto (fun j ↦ iqpObj Q q (x ((φ j - 1) + 1))) atTop
        (𝓝 (⨅ k, iqpObj Q q (x (k + 1)))) :=
      hlim.comp hφ_sub1_top
    have hsub_eq : (fun j ↦ iqpObj Q q (x ((φ j - 1) + 1))) = fun j ↦ iqpObj Q q (x (φ j)) := by
      funext j; congr 2; have := hφ_ge1 j; omega
    rw [hsub_eq] at hsub_lim
    rwa [tendsto_nhds_unique hsub_lim hf_sub] at hlim
  have hdiff_lim : Tendsto (fun k ↦ ‖x (k + 2) - x (k + 1)‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (2 / γ) *
        (iqpObj Q q (x (k + 1)) - iqpObj Q q (x (k + 2)))) atTop (𝓝 0) := by
      have h1 := hf_all.sub ((tendsto_add_atTop_iff_nat 1).2 hf_all)
      simpa [sub_self, mul_zero] using h1.const_mul (2 / γ)
    have hsq : Tendsto (fun k ↦ ‖x (k + 2) - x (k + 1)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) h0
      have hdesc := dcSeq_descent_of_pos hQ hQ₁s hQ₁p hQ₂s q A b hne x₀ (Nat.le_add_left 1 k)
      have hle : (1 / 2 : ℝ) * γ * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤
          iqpObj Q q (x (k + 1)) - iqpObj Q q (x (k + 2)) := by linarith
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / γ)
      calc ‖x (k + 2) - x (k + 1)‖ ^ 2
          = (2 / γ) * ((1 / 2 : ℝ) * γ * ‖x (k + 2) - x (k + 1)‖ ^ 2) := by
            field_simp [hγ.ne']
        _ ≤ (2 / γ) * (iqpObj Q q (x (k + 1)) - iqpObj Q q (x (k + 2))) := this
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hdiff_sub : Tendsto (fun k ↦ x (φ k) - x (φ k - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hshift : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hdiff_lim
    have hcomp := hshift.comp hφ_sub1_top
    refine hcomp.congr' (Eventually.of_forall fun k ↦ ?_)
    have := hφ_ge1 k
    dsimp only [Function.comp_def]
    rw [show φ k - 1 + 1 = φ k by omega]
  have hprev_lim : Tendsto (fun k ↦ x (φ k - 1)) atTop (𝓝 xStar) := by
    have hsub : (fun k ↦ x (φ k - 1)) = fun k ↦ x (φ k) - (x (φ k) - x (φ k - 1)) := by
      funext k; abel
    rw [hsub]
    simpa using hφ_lim.sub hdiff_sub
  rw [isStationaryPoint_iff]
  refine ⟨hxStar_mem, fun y hy ↦ ?_⟩
  have hineq : ∀ k : ℕ, 0 ≤ ⟪iqpGrad Q₁ (q - Q₂ *ᵥ (x (φ k - 1)).ofLp) (x (φ k)),
      y - x (φ k)⟫_ℝ := fun k ↦ by
    have heq_step : x (φ k) = dcAuxStep Q₁ Q₂ q A b (x (φ k - 1)) := by
      have hpos := hφ_ge1 k
      have hsub : φ k = (φ k - 1) + 1 := by omega
      conv_lhs => rw [hsub]
      rfl
    have hmin := isMinOn_dcAuxStep hQ₁p Q₂ q A b hne (x (φ k - 1))
    rw [← heq_step] at hmin
    exact VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
      hmin.1 (convex_iqpConstraintSet A b) hmin.2.isLocalMinOn
      (hasGradientAt_iqpObj hQ₁s (q - Q₂ *ᵥ (x (φ k - 1)).ofLp) (x (φ k))) (y - x (φ k))
      (VariationalAnalysis.sub_mem_feasibleDirCone hy)
  have hgrad_lim : Tendsto
      (fun k ↦ iqpGrad Q₁ (q - Q₂ *ᵥ (x (φ k - 1)).ofLp) (x (φ k)))
      atTop (𝓝 (iqpGrad Q q xStar)) := by
    have hrew : (fun k ↦ iqpGrad Q₁ (q - Q₂ *ᵥ (x (φ k - 1)).ofLp) (x (φ k))) =
        fun k ↦ Q₁.toEuclideanLin (x (φ k)) - Q₂.toEuclideanLin (x (φ k - 1)) +
          WithLp.toLp 2 q := by
      funext k; ext i; simp [iqpGrad_apply, sub_eq_add_neg]; ring
    have hlim_rhs : iqpGrad Q q xStar =
        Q₁.toEuclideanLin xStar - Q₂.toEuclideanLin xStar + WithLp.toLp 2 q := by
      ext i; simp [hQ, iqpGrad_apply, sub_mulVec]
    rw [hrew, hlim_rhs]
    exact (((toEuclideanCLM (𝕜 := ℝ) Q₁).continuous.tendsto xStar).comp hφ_lim).sub
      (((toEuclideanCLM (𝕜 := ℝ) Q₂).continuous.tendsto xStar).comp hprev_lim) |>.add
      tendsto_const_nhds
  have hinner_lim : Tendsto
      (fun k ↦ ⟪iqpGrad Q₁ (q - Q₂ *ᵥ (x (φ k - 1)).ofLp) (x (φ k)), y - x (φ k)⟫_ℝ)
      atTop (𝓝 ⟪iqpGrad Q q xStar, y - xStar⟫_ℝ) :=
    hgrad_lim.inner (tendsto_const_nhds.sub hφ_lim)
  exact ge_of_tendsto hinner_lim (Eventually.of_forall hineq)

/-- For any feasible initial point `x₀ ∈ C`, every cluster point `xStar` of a DCA sequence
satisfies `f(xStar) ≤ f(x₀)`. -/
theorem dcSeq_clusterPt_obj_le_of_mem [NeZero n] {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q = Q₁ - Q₂) (hQ₁s : Q₁.IsSymm) (hQ₁p : Q₁.PosDef) (hQ₂s : Q₂.IsSymm)
    (hQ₂p : Q₂.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpConstraintSet A b)
    (hclust : MapClusterPt xStar atTop (dcSeq Q₁ Q₂ q A b x₀)) :
    iqpObj Q q xStar ≤ iqpObj Q q x₀ := by
  have hanti := dcSeq_obj_antitone_of_mem hQ hQ₁s hQ₁p hQ₂s hQ₂p q A b hx₀
  have hmem : ∀ k : ℕ, dcSeq Q₁ Q₂ q A b x₀ k ∈ (iqpObj Q q) ⁻¹' Set.Iic (iqpObj Q q x₀) :=
    fun k ↦ hanti (Nat.zero_le k)
  exact (isClosed_Iic.preimage (continuous_iqpObj Q q)).mem_of_mapClusterPt hclust
    (Eventually.of_forall hmem)

end GeneralDCA

/-! ### 2. Specializations to Algorithm A and Algorithm B -/

section AlgABProperties

variable {m n : ℕ}

/-- Identification of the Algorithm A iterate sequence with the general DCA sequence for
`Q₁ = ρ I` and `Q₂ = ρ I - Q`. -/
theorem algASeq_eq_dcSeq (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hne : (iqpConstraintSet A b).Nonempty) (x₀ : EuclideanSpace ℝ (Fin n)) :
    algASeq Q q A b ρ x₀ = dcSeq (algAQ1 n ρ) (algAQ2 Q ρ) q A b x₀ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [algASeq_succ, dcSeq_succ, ih, algAStep_eq_dcAuxStep Q q A b hρ hne]

/-- Identification of the Algorithm B iterate sequence with the general DCA sequence for
`Q₁ = Q + ρ I` and `Q₂ = ρ I`. -/
theorem algBSeq_eq_dcSeq (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    algBSeq Q q A b ρ x₀ = dcSeq (algBQ1 Q ρ) (algBQ2 n ρ) q A b x₀ := rfl

lemma algBQ1_isSymm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ρ : ℝ) :
    (algBQ1 Q ρ).IsSymm := by
  ext i j; simp [algBQ1_def, Matrix.one_apply, hQ.apply i j, eq_comm]

lemma algBQ2_isSymm (n : ℕ) (ρ : ℝ) : (algBQ2 n ρ).IsSymm := by
  ext i j; simp [algBQ2_def, Matrix.one_apply, eq_comm]

lemma algBQ2_posSemidef {ρ : ℝ} (hρ : 0 ≤ ρ) : (algBQ2 n ρ).PosSemidef := by
  rw [algBQ2_def]
  exact Matrix.PosSemidef.one.smul hρ

lemma algB_eig_sum_eq [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ρ : ℝ) :
    (isHermitian_of_isSymm (algBQ1_isSymm hQ ρ)).minEigenvalue +
      (isHermitian_of_isSymm (algBQ2_isSymm n ρ)).minEigenvalue =
      (isHermitian_of_isSymm hQ).minEigenvalue + 2 * ρ := by
  have h1 : (isHermitian_of_isSymm (algBQ1_isSymm hQ ρ)).minEigenvalue =
      (isHermitian_of_isSymm hQ).minEigenvalue + ρ := by
    have hcongr := Matrix.IsHermitian.minEigenvalue_congr
      (algBQ1_def Q ρ)
      (isHermitian_of_isSymm (algBQ1_isSymm hQ ρ))
      ((isHermitian_of_isSymm hQ).add_smul_one ρ)
    exact hcongr.trans ((isHermitian_of_isSymm hQ).minEigenvalue_add_smul_one ρ)
  have h2 : (isHermitian_of_isSymm (algBQ2_isSymm n ρ)).minEigenvalue = ρ := by
    have hzero : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := isHermitian_zero
    have hcongr := (isHermitian_of_isSymm (algBQ2_isSymm n ρ)).minEigenvalue_congr
      (by simp [algBQ2_def] : algBQ2 n ρ = 0 + ρ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (hzero.add_smul_one ρ)
    rw [hcongr, hzero.minEigenvalue_add_smul_one, Matrix.IsHermitian.minEigenvalue_zero,
      zero_add]
  rw [h1, h2]; ring

private lemma algAQ1_isSymm (n : ℕ) (ρ : ℝ) : (algAQ1 n ρ).IsSymm := by
  ext i j; simp [algAQ1_def, Matrix.one_apply, eq_comm]

private lemma algAQ2_isSymm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ρ : ℝ) :
    (algAQ2 Q ρ).IsSymm := by
  ext i j; simp [algAQ2_def, Matrix.one_apply, hQ.apply i j, eq_comm]

private lemma algA_eig_sum_eq [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ρ : ℝ) :
    (isHermitian_of_isSymm (algAQ1_isSymm n ρ)).minEigenvalue +
      (isHermitian_of_isSymm (algAQ2_isSymm hQ ρ)).minEigenvalue =
      2 * ρ - (isHermitian_of_isSymm hQ).maxEigenvalue := by
  have hzero : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := isHermitian_zero
  have h1 : (isHermitian_of_isSymm (algAQ1_isSymm n ρ)).minEigenvalue = ρ := by
    have hcongr := (isHermitian_of_isSymm (algAQ1_isSymm n ρ)).minEigenvalue_congr
      (by simp [algAQ1_def] : algAQ1 n ρ = 0 + ρ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (hzero.add_smul_one ρ)
    rw [hcongr, hzero.minEigenvalue_add_smul_one, Matrix.IsHermitian.minEigenvalue_zero, zero_add]
  have h2 : (isHermitian_of_isSymm (algAQ2_isSymm hQ ρ)).minEigenvalue =
      ρ - (isHermitian_of_isSymm hQ).maxEigenvalue := by
    have hcongr := (isHermitian_of_isSymm (algAQ2_isSymm hQ ρ)).minEigenvalue_congr
      (by simp [algAQ2_def, sub_eq_add_neg, add_comm] :
        algAQ2 Q ρ = -Q + ρ • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((isHermitian_of_isSymm hQ).neg.add_smul_one ρ)
    rw [hcongr, (isHermitian_of_isSymm hQ).neg.minEigenvalue_add_smul_one,
      (isHermitian_of_isSymm hQ).minEigenvalue_neg]
    ring
  rw [h1, h2]; ring

/-- Sufficient decrease for Algorithm B at steps `k ≥ 1`:
`f(x^{k+1}) ≤ f(x^k) - (1 / 2) * (λ₁(Q) + 2 ρ) * ‖x^{k+1} - x^k‖^2`. -/
theorem algBSeq_descent_of_pos [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ}
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    iqpObj Q q (algBSeq Q q A b ρ x₀ (k + 1)) ≤
      iqpObj Q q (algBSeq Q q A b ρ x₀ k) - (1 / 2 : ℝ) *
        ((isHermitian_of_isSymm hQ).minEigenvalue + 2 * ρ) *
        ‖algBSeq Q q A b ρ x₀ (k + 1) - algBSeq Q q A b ρ x₀ k‖ ^ 2 := by
  have hdesc := dcSeq_descent_of_pos (algBQ1_sub_algBQ2 Q ρ).symm
    (algBQ1_isSymm hQ ρ) (posDef_algBQ1 hQ hρ) (algBQ2_isSymm n ρ) q A b hne x₀ hk
  rwa [← algBSeq_eq_dcSeq, algB_eig_sum_eq hQ ρ] at hdesc

/-- Sufficient decrease for Algorithm B starting from a feasible initial point `x₀ ∈ C`: holds
for all `k ≥ 0`. -/
theorem algBSeq_descent_of_mem [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ iqpConstraintSet A b) (k : ℕ) :
    iqpObj Q q (algBSeq Q q A b ρ x₀ (k + 1)) ≤
      iqpObj Q q (algBSeq Q q A b ρ x₀ k) - (1 / 2 : ℝ) *
        ((isHermitian_of_isSymm hQ).minEigenvalue + 2 * ρ) *
        ‖algBSeq Q q A b ρ x₀ (k + 1) - algBSeq Q q A b ρ x₀ k‖ ^ 2 := by
  have hdesc := dcSeq_descent_of_mem (algBQ1_sub_algBQ2 Q ρ).symm
    (algBQ1_isSymm hQ ρ) (posDef_algBQ1 hQ hρ) (algBQ2_isSymm n ρ) q A b hx₀ k
  rwa [← algBSeq_eq_dcSeq, algB_eig_sum_eq hQ ρ] at hdesc

/-- Unconditionally, the objective values along Algorithm B converge in `EReal` to an upper
bound `fStar` for the optimal value on `C`. -/
theorem algBSeq_obj_tendsto_ereal [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ fStar : EReal,
      Tendsto (fun k ↦ (iqpObj Q q (algBSeq Q q A b ρ x₀ k) : EReal)) atTop (𝓝 fStar) ∧
      (⨅ y ∈ iqpConstraintSet A b, (iqpObj Q q y : EReal)) ≤ fStar ∧ fStar < ⊤ := by
  simpa only [← algBSeq_eq_dcSeq] using
    dcSeq_obj_tendsto_ereal (algBQ1_sub_algBQ2 Q ρ).symm (algBQ1_isSymm hQ ρ)
      (posDef_algBQ1 hQ hρ) (algBQ2_isSymm n ρ) (algBQ2_posSemidef hρ_pos.le) q A b hne x₀

/-- When `f` is bounded below on `C`, objective values along Algorithm B converge in `ℝ` to an
upper bound `fStar ≥ inf_{x ∈ C} f(x)`. -/
theorem algBSeq_obj_tendsto_of_bddBelow [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty)
    (hbdd : BddBelow (iqpObj Q q '' iqpConstraintSet A b))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ fStar : ℝ,
      Tendsto (fun k ↦ iqpObj Q q (algBSeq Q q A b ρ x₀ k)) atTop (𝓝 fStar) ∧
      sInf (iqpObj Q q '' iqpConstraintSet A b) ≤ fStar ∧
      ∀ k ≥ 1, fStar ≤ iqpObj Q q (algBSeq Q q A b ρ x₀ k) := by
  simpa only [← algBSeq_eq_dcSeq] using
    dcSeq_obj_tendsto_of_bddBelow (algBQ1_sub_algBQ2 Q ρ).symm (algBQ1_isSymm hQ ρ)
      (posDef_algBQ1 hQ hρ) (algBQ2_isSymm n ρ) (algBQ2_posSemidef hρ_pos.le)
      q A b hne hbdd x₀

/-- Every cluster point `xStar` of an Algorithm B sequence is a KKT point
(`IsStationaryPoint Q q A b xStar`). -/
theorem algBSeq_clusterPt_isStationaryPoint [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hclust : MapClusterPt xStar atTop (algBSeq Q q A b ρ x₀)) :
    IsStationaryPoint Q q A b xStar := by
  rw [algBSeq_eq_dcSeq] at hclust
  exact dcSeq_clusterPt_isStationaryPoint (algBQ1_sub_algBQ2 Q ρ).symm (algBQ1_isSymm hQ ρ)
    (posDef_algBQ1 hQ hρ) (algBQ2_isSymm n ρ) (algBQ2_posSemidef hρ_pos.le) q A b hne hclust

/-- For any feasible initial point `x₀ ∈ C`, every cluster point `xStar` of an Algorithm B
sequence satisfies `f(xStar) ≤ f(x₀)`. -/
theorem algBSeq_clusterPt_obj_le_of_mem [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpConstraintSet A b)
    (hclust : MapClusterPt xStar atTop (algBSeq Q q A b ρ x₀)) :
    iqpObj Q q xStar ≤ iqpObj Q q x₀ := by
  rw [algBSeq_eq_dcSeq] at hclust
  exact dcSeq_clusterPt_obj_le_of_mem (algBQ1_sub_algBQ2 Q ρ).symm (algBQ1_isSymm hQ ρ)
    (posDef_algBQ1 hQ hρ) (algBQ2_isSymm n ρ) (algBQ2_posSemidef hρ_pos.le) q A b hx₀ hclust

/-- If `f` is bounded below on `C`, then Algorithm B step differences vanish:
`lim_{k → ∞} ‖x^{k+1} - x^k‖ = 0`. -/
theorem algBSeq_step_diff_tendsto_zero_of_bddBelow [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty)
    (hbdd : BddBelow (iqpObj Q q '' iqpConstraintSet A b))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ ‖algBSeq Q q A b ρ x₀ (k + 1) - algBSeq Q q A b ρ x₀ k‖) atTop (𝓝 0) := by
  simpa only [← algBSeq_eq_dcSeq] using
    dcSeq_step_diff_tendsto_zero_of_bddBelow (algBQ1_sub_algBQ2 Q ρ).symm (algBQ1_isSymm hQ ρ)
      (posDef_algBQ1 hQ hρ) (algBQ2_isSymm n ρ) (algBQ2_posSemidef hρ_pos.le)
      q A b hne hbdd x₀

/-- Unconditionally, the objective values along Algorithm A converge in `EReal` to an upper
bound `fStar` for the optimal value on `C`. -/
theorem algASeq_obj_tendsto_ereal [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : (isHermitian_of_isSymm hQ).maxEigenvalue ≤ ρ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ fStar : EReal,
      Tendsto (fun k ↦ (iqpObj Q q (algASeq Q q A b ρ x₀ k) : EReal)) atTop (𝓝 fStar) ∧
      (⨅ y ∈ iqpConstraintSet A b, (iqpObj Q q y : EReal)) ≤ fStar ∧ fStar < ⊤ := by
  rw [algASeq_eq_dcSeq Q q A b hρ_pos hne x₀]
  exact dcSeq_obj_tendsto_ereal (algAQ1_sub_algAQ2 Q ρ).symm (algAQ1_isSymm n ρ)
    (posDef_algAQ1 (n := n) hρ_pos) (algAQ2_isSymm hQ ρ) (posSemidef_algAQ2 hQ hρ) q A b hne x₀

/-- When `f` is bounded below on `C`, objective values along Algorithm A converge in `ℝ` to an
upper bound `fStar ≥ inf_{x ∈ C} f(x)`. -/
theorem algASeq_obj_tendsto_of_bddBelow [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty)
    (hbdd : BddBelow (iqpObj Q q '' iqpConstraintSet A b))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : (isHermitian_of_isSymm hQ).maxEigenvalue ≤ ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ fStar : ℝ,
      Tendsto (fun k ↦ iqpObj Q q (algASeq Q q A b ρ x₀ k)) atTop (𝓝 fStar) ∧
      sInf (iqpObj Q q '' iqpConstraintSet A b) ≤ fStar ∧
      ∀ k ≥ 1, fStar ≤ iqpObj Q q (algASeq Q q A b ρ x₀ k) := by
  rw [algASeq_eq_dcSeq Q q A b hρ_pos hne x₀]
  exact dcSeq_obj_tendsto_of_bddBelow (algAQ1_sub_algAQ2 Q ρ).symm (algAQ1_isSymm n ρ)
    (posDef_algAQ1 (n := n) hρ_pos) (algAQ2_isSymm hQ ρ) (posSemidef_algAQ2 hQ hρ)
    q A b hne hbdd x₀

/-- Under `0 < ρ` and `λ_max(Q) ≤ ρ`, `algASeq` satisfies sufficient decrease for `k ≥ 1`,
objective convergence in `EReal` to an upper bound for the optimal value on `C`, KKT stationarity
of cluster points, and asymptotic step vanishing when bounded below on `C`. -/
theorem algASeq_basic_properties [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ : (isHermitian_of_isSymm hQ).maxEigenvalue ≤ ρ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ k ≥ 1, iqpObj Q q (algASeq Q q A b ρ x₀ (k + 1)) ≤
      iqpObj Q q (algASeq Q q A b ρ x₀ k) -
        (1 / 2 : ℝ) * (2 * ρ - (isHermitian_of_isSymm hQ).maxEigenvalue) *
          ‖algASeq Q q A b ρ x₀ (k + 1) - algASeq Q q A b ρ x₀ k‖ ^ 2) ∧
    (∃ fStar : EReal,
      Tendsto (fun k ↦ (iqpObj Q q (algASeq Q q A b ρ x₀ k) : EReal)) atTop (𝓝 fStar) ∧
      (⨅ y ∈ iqpConstraintSet A b, (iqpObj Q q y : EReal)) ≤ fStar ∧ fStar < ⊤) ∧
    (∀ xStar, MapClusterPt xStar atTop (algASeq Q q A b ρ x₀) →
      IsStationaryPoint Q q A b xStar) ∧
    (BddBelow (iqpObj Q q '' iqpConstraintSet A b) →
      Tendsto (fun k ↦ ‖algASeq Q q A b ρ x₀ (k + 1) - algASeq Q q A b ρ x₀ k‖)
        atTop (𝓝 0)) := by
  have hQ₁s := algAQ1_isSymm n ρ
  have hQ₂s := algAQ2_isSymm hQ ρ
  have hQ₁p := posDef_algAQ1 (n := n) hρ_pos
  have hQ₂p := posSemidef_algAQ2 hQ hρ
  have heig := algA_eig_sum_eq hQ ρ
  refine ⟨fun k hk ↦ ?_, algASeq_obj_tendsto_ereal hQ q A b hne hρ_pos hρ x₀,
      fun xStar hx ↦ ?_, fun hbdd ↦ ?_⟩
  · rw [algASeq_eq_dcSeq Q q A b hρ_pos hne x₀]
    have h := dcSeq_descent_of_pos (algAQ1_sub_algAQ2 Q ρ).symm hQ₁s hQ₁p hQ₂s q A b hne x₀ hk
    rwa [heig] at h
  · rw [algASeq_eq_dcSeq Q q A b hρ_pos hne x₀] at hx
    exact dcSeq_clusterPt_isStationaryPoint (algAQ1_sub_algAQ2 Q ρ).symm hQ₁s hQ₁p hQ₂s hQ₂p
      q A b hne hx
  · rw [algASeq_eq_dcSeq Q q A b hρ_pos hne x₀]
    exact dcSeq_step_diff_tendsto_zero_of_bddBelow (algAQ1_sub_algAQ2 Q ρ).symm hQ₁s hQ₁p hQ₂s
      hQ₂p q A b hne hbdd x₀

end AlgABProperties

/-! ### 3. Quadratic Growth Near Locally Unique Solutions and KKT Segment Constancy -/

section GrowthAndSegments

variable {m n : ℕ}

/-- If the KKT point set `C^*` contains a segment `[u, x]`, then the objective `iqpObj Q q` is
constant along that segment. -/
theorem iqpObj_eqOn_segment_of_subset_iqpKKTSet {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {u x : EuclideanSpace ℝ (Fin n)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • u + t • x ∈ iqpKKTSet Q q A b) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, iqpObj Q q ((1 - t) • u + t • x) = iqpObj Q q u := by
  have hu : u ∈ iqpConstraintSet A b := by simpa using (hseg 0 ⟨le_rfl, zero_le_one⟩).1
  have hx : x ∈ iqpConstraintSet A b := by simpa using (hseg 1 ⟨zero_le_one, le_rfl⟩).1
  have hmid : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ⟪iqpGrad Q q ((1 - t) • u + t • x), x - u⟫_ℝ = 0 := by
    intro t ht
    have hkt := hseg t ⟨ht.1.le, ht.2.le⟩
    have hzx : x - ((1 - t) • u + t • x) = (1 - t) • (x - u) := by module
    have hzu : u - ((1 - t) • u + t • x) = (-t) • (x - u) := by module
    have h1 := hkt.2 x hx
    have h2 := hkt.2 u hu
    rw [hzx, real_inner_smul_right] at h1
    rw [hzu, real_inner_smul_right] at h2
    have hpos1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hge : 0 ≤ ⟪iqpGrad Q q ((1 - t) • u + t • x), x - u⟫_ℝ :=
      nonneg_of_mul_nonneg_right h1 hpos1
    have hle : ⟪iqpGrad Q q ((1 - t) • u + t • x), x - u⟫_ℝ ≤ 0 := by
      have : 0 ≤ (-t) * ⟪iqpGrad Q q ((1 - t) • u + t • x), x - u⟫_ℝ := h2
      nlinarith [ht.1]
    linarith
  have hthird := hmid (1 / 3) (by constructor <;> norm_num)
  have htwo_thirds := hmid (2 / 3) (by constructor <;> norm_num)
  have hlin : ∀ t : ℝ, ⟪iqpGrad Q q ((1 - t) • u + t • x), x - u⟫_ℝ =
      ⟪iqpGrad Q q u, x - u⟫_ℝ + t * ⟪x - u, Q.toEuclideanLin (x - u)⟫_ℝ := fun t ↦ by
    have hpt : (1 - t) • u + t • x = u + t • (x - u) := by module
    have hge : iqpGrad Q q (u + t • (x - u)) =
        iqpGrad Q q u + t • Q.toEuclideanLin (x - u) := by
      ext i; simp [iqpGrad_apply, mulVec_add, mulVec_smul, mulVec_sub]; ring
    rw [hpt, hge, inner_add_left, real_inner_smul_left, real_inner_comm (Q.toEuclideanLin (x - u))]
  rw [hlin (1 / 3)] at hthird
  rw [hlin (2 / 3)] at htwo_thirds
  have hquad0 : ⟪x - u, Q.toEuclideanLin (x - u)⟫_ℝ = 0 := by linarith
  have hgrad0 : ⟪iqpGrad Q q u, x - u⟫_ℝ = 0 := by linarith
  intro t _
  have hpt : (1 - t) • u + t • x = u + t • (x - u) := by module
  rw [hpt, iqpObj_add hQ q u (t • (x - u)), ← iqpGrad_def, real_inner_smul_right, map_smul,
    real_inner_smul_left, real_inner_smul_right, hgrad0, hquad0]
  ring

/-- For any subset of active indices `α`, the intersection `C^* ∩ F_α` is convex. -/
theorem convex_iqpKKTSet_inter_iqpPseudoFace (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (α : Set (Fin m)) :
    Convex ℝ (iqpKKTSet Q q A b ∩ iqpPseudoFace A b α) := by
  intro x hx y hy s t hs ht hst
  have hz_face : s • x + t • y ∈ iqpPseudoFace A b α :=
    convex_iqpPseudoFace A b α hx.2 hy.2 hs ht hst
  refine ⟨?_, hz_face⟩
  have hz_mem : s • x + t • y ∈ iqpConstraintSet A b :=
    iqpPseudoFace_subset_iqpConstraintSet A b α hz_face
  have hact_eq : ∀ w ∈ iqpPseudoFace A b α, iqpActiveSet A b w = α := fun w hw ↦ by
    ext i
    rw [mem_iqpActiveSet_iff]
    refine ⟨fun heq ↦ by_contra fun hi ↦ (hw.2 i hi).ne' heq, fun hi ↦ hw.1 i hi⟩
  rw [mem_iqpKKTSet_iff, isStationaryPoint_iff_tangentCone]
  refine ⟨hz_mem, fun v hv ↦ ?_⟩
  rw [mem_iqpTangentCone_iff_active hz_mem, hact_eq _ hz_face] at hv
  have hvx : v ∈ iqpTangentCone A b x := by
    rw [mem_iqpTangentCone_iff_active hx.1.1, hact_eq _ hx.2]; exact hv
  have hvy : v ∈ iqpTangentCone A b y := by
    rw [mem_iqpTangentCone_iff_active hy.1.1, hact_eq _ hy.2]; exact hv
  have hgx := (isStationaryPoint_iff_tangentCone.mp hx.1).2 v hvx
  have hgy := (isStationaryPoint_iff_tangentCone.mp hy.1).2 v hvy
  have hgrad : iqpGrad Q q (s • x + t • y) = s • iqpGrad Q q x + t • iqpGrad Q q y := by
    ext i
    simp only [iqpGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin : (Q *ᵥ (s • x + t • y).ofLp) i = s * (Q *ᵥ x.ofLp) i + t * (Q *ᵥ y.ofLp) i := by
      simp [mulVec_add, mulVec_smul]
    rw [hlin]
    calc s * (Q *ᵥ x.ofLp) i + t * (Q *ᵥ y.ofLp) i + q i
        = s * (Q *ᵥ x.ofLp) i + t * (Q *ᵥ y.ofLp) i + (s + t) * q i := by rw [hst, one_mul]
      _ = s * ((Q *ᵥ x.ofLp) i + q i) + t * ((Q *ᵥ y.ofLp) i + q i) := by ring
  rw [hgrad, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg hs hgx) (mul_nonneg ht hgy)

/-- If `xStar` is a locally unique solution of the IQP, then there exist `μ > 0` and `η > 0`
such that `f(x) - f(x^*) ≥ η ‖x - x^*‖^2` for all `x ∈ C ∩ B(x^*, μ)`. -/
theorem exists_sq_growth_of_isLocallyUniqueSolution {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {q : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : IsLocallyUniqueSolution Q q A b xStar) :
    ∃ μ > 0, ∃ η > 0, ∀ x ∈ iqpConstraintSet A b ∩ Metric.ball xStar μ,
      η * ‖x - xStar‖ ^ 2 ≤ iqpObj Q q x - iqpObj Q q xStar := by
  obtain ⟨hx_mem, r, hr_pos, hr⟩ := isLocallyUniqueSolution_iff_ball.mp hx
  obtain ⟨rCone, hrCone_pos, hrCone⟩ :=
    VariationalAnalysis.exists_ball_inter_iff_mem_feasibleDirCone
      (isConvexPolyhedron_iqpConstraintSet A b) hx_mem
  have hstat := (hx.isLocalSolution.isStationaryPoint hQ)
  let K : Set (EuclideanSpace ℝ (Fin n)) := iqpTangentCone A b xStar
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hK_closed : IsClosed K := by
    have hK_eq : K = {v | ∀ i ∈ iqpActiveSet A b xStar, 0 ≤ (A *ᵥ v.ofLp) i} := by
      ext v; exact mem_iqpTangentCone_iff_active hx_mem
    rw [hK_eq]
    have : ({v | ∀ i ∈ iqpActiveSet A b xStar, 0 ≤ (A *ᵥ v.ofLp) i} :
        Set (EuclideanSpace ℝ (Fin n))) =
        ⋂ i : {i // i ∈ iqpActiveSet A b xStar},
          {v : EuclideanSpace ℝ (Fin n) | 0 ≤ (A *ᵥ v.ofLp) i.1} := by
      ext v; simp
    rw [this]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ v.ofLp) i.1) :=
      continuous_apply i.1 |>.comp ((A.mulVecLin.continuous_of_finiteDimensional).comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous)
    exact isClosed_le continuous_const hcont
  let K0 : Set (EuclideanSpace ℝ (Fin n)) :=
    K ∩ {u | ⟪iqpGrad Q q xStar, u⟫_ℝ = 0}
  have hK0_closed : IsClosed K0 :=
    hK_closed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hKS_comp : IsCompact (K ∩ S) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left hK_closed
  have hK0S_comp : IsCompact (K0 ∩ S) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left hK0_closed
  let qform : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪u, Q.toEuclideanLin u⟫_ℝ
  have hqform_cont : Continuous qform :=
    continuous_const.mul (continuous_id.inner (toEuclideanCLM (𝕜 := ℝ) Q).continuous)
  have hqform_pos : ∀ u ∈ K0 ∩ S, 0 < qform u := by
    rintro u ⟨⟨huK, hu0⟩, huS⟩
    have hu_norm : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using huS
    set t := min r rCone / 2
    have ht_pos : 0 < t := half_pos (lt_min hr_pos hrCone_pos)
    have htu_cone : t • u ∈ K :=
      VariationalAnalysis.smul_mem_feasibleDirCone ht_pos huK
    have hdist_cone : ‖(xStar + t • u) - xStar‖ < rCone := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      exact (half_lt_self (lt_min hr_pos hrCone_pos)).trans_le (min_le_right _ _)
    have hmem_C : xStar + t • u ∈ iqpConstraintSet A b :=
      (hrCone (xStar + t • u) hdist_cone).mpr
        (by change (xStar + t • u) - xStar ∈ K; simpa [add_sub_cancel_left] using htu_cone)
    have hdist_r : xStar + t • u ∈ Metric.ball xStar r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      exact (half_lt_self (lt_min hr_pos hrCone_pos)).trans_le (min_le_left _ _)
    have hne : xStar + t • u ≠ xStar := fun heq ↦ by
      have : t • u = 0 := by simpa using congrArg (· - xStar) heq
      have h0 : ‖t • u‖ = 0 := by rw [this, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one] at h0
      exact ht_pos.ne' h0
    have hlt := hr (xStar + t • u) ⟨hmem_C, hdist_r⟩ hne
    rw [iqpObj_add hQ q xStar (t • u), ← iqpGrad_def, real_inner_smul_right, hu0, mul_zero,
      add_zero, map_smul, real_inner_smul_left, real_inner_smul_right] at hlt
    have heq : (1 / 2 : ℝ) * (t * (t * ⟪u, Q.toEuclideanLin u⟫_ℝ)) = t ^ 2 * qform u := by
      dsimp [qform]; ring
    rw [heq] at hlt
    exact pos_of_mul_pos_right (by linarith : 0 < t ^ 2 * qform u) (sq_nonneg t)
  obtain ⟨η₀, hη₀_pos, hη₀⟩ : ∃ η₀ > 0, ∀ u ∈ K0 ∩ S, 2 * η₀ ≤ qform u := by
    rcases (K0 ∩ S).eq_empty_or_nonempty with h_emp | h_ne
    · exact ⟨1, one_pos, fun u hu ↦ by rw [h_emp] at hu; exact False.elim hu⟩
    · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hK0S_comp.exists_isMinOn h_ne hqform_cont.continuousOn
      have hmin_pos : 0 < qform u₀ := hqform_pos u₀ hu₀_mem
      refine ⟨qform u₀ / 2, half_pos hmin_pos, fun u hu ↦ ?_⟩
      have hle : qform u₀ ≤ qform u := hu₀_min hu
      linarith
  let U : Set (EuclideanSpace ℝ (Fin n)) := qform ⁻¹' Set.Ioi η₀
  have hU_open : IsOpen U := isOpen_Ioi.preimage hqform_cont
  have hK0S_sub : K0 ∩ S ⊆ U := fun u hu ↦ by
    change η₀ < qform u; linarith [hη₀ u hu]
  let K1 : Set (EuclideanSpace ℝ (Fin n)) := (K ∩ S) \ U
  have hK1_comp : IsCompact K1 := hKS_comp.diff hU_open
  have hgrad_pos : ∀ u ∈ K1, 0 < ⟪iqpGrad Q q xStar, u⟫_ℝ := by
    rintro u ⟨⟨huK, huS⟩, huU⟩
    have hge : 0 ≤ ⟪iqpGrad Q q xStar, u⟫_ℝ :=
      (isStationaryPoint_iff_tangentCone.mp hstat).2 u huK
    refine lt_of_le_of_ne hge fun h0 ↦ huU (hK0S_sub ⟨⟨huK, h0.symm⟩, huS⟩)
  let lin : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ⟪iqpGrad Q q xStar, u⟫_ℝ
  have hlin_cont : Continuous lin := continuous_const.inner continuous_id
  obtain ⟨c₁, hc₁_pos, hc₁⟩ : ∃ c₁ > 0, ∀ u ∈ K1, c₁ ≤ lin u := by
    rcases K1.eq_empty_or_nonempty with h_emp | h_ne
    · exact ⟨1, one_pos, fun u hu ↦ by rw [h_emp] at hu; exact False.elim hu⟩
    · obtain ⟨u₁, hu₁_mem, hu₁_min⟩ := hK1_comp.exists_isMinOn h_ne hlin_cont.continuousOn
      exact ⟨lin u₁, hgrad_pos u₁ hu₁_mem, fun u hu ↦ hu₁_min hu⟩
  let M : ℝ := ‖toEuclideanCLM (𝕜 := ℝ) Q‖ + 1
  have hM_pos : 0 < M := by positivity
  let μ : ℝ := min (min r rCone) (c₁ / M)
  have hμ_pos : 0 < μ := lt_min (lt_min hr_pos hrCone_pos) (div_pos hc₁_pos hM_pos)
  let η : ℝ := min η₀ (c₁ / (2 * μ))
  have hη_pos : 0 < η := lt_min hη₀_pos (div_pos hc₁_pos (mul_pos two_pos hμ_pos))
  refine ⟨μ, hμ_pos, η, hη_pos, fun x ⟨hxC, hxB⟩ ↦ ?_⟩
  rcases eq_or_ne x xStar with rfl | hne
  · simp
  · have hx_dist : ‖x - xStar‖ < μ := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
    have hx_cone : x - xStar ∈ K :=
      (hrCone x (hx_dist.trans_le (min_le_left _ _ |>.trans (min_le_right _ _)))).mp hxC
    set t := ‖x - xStar‖
    have ht_pos : 0 < t := norm_sub_pos_iff.mpr hne
    let u := t⁻¹ • (x - xStar)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht_pos.ne']
    have huS : u ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hu_norm
    have huK : u ∈ K := VariationalAnalysis.smul_mem_feasibleDirCone (inv_pos.mpr ht_pos) hx_cone
    have hx_eq : x = xStar + t • u := by
      dsimp [u]; rw [smul_inv_smul₀ ht_pos.ne', add_sub_cancel]
    have hdiff : iqpObj Q q x - iqpObj Q q xStar = t * lin u + t ^ 2 * qform u := by
      have h1 : ⟪iqpGrad Q q xStar, t • u⟫_ℝ = t * ⟪iqpGrad Q q xStar, u⟫_ℝ :=
        real_inner_smul_right _ _ _
      have h2 : ⟪t • u, Q.toEuclideanLin (t • u)⟫_ℝ = t * (t * ⟪u, Q.toEuclideanLin u⟫_ℝ) := by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      conv_lhs => rw [hx_eq]
      rw [iqpObj_add hQ q xStar (t • u), ← iqpGrad_def, h1, h2]
      dsimp [lin, qform]
      ring
    rw [hdiff]
    by_cases huU : u ∈ U
    · have hlin_nn : 0 ≤ lin u := (isStationaryPoint_iff_tangentCone.mp hstat).2 u huK
      have hq_ge : η ≤ qform u := (min_le_left _ _).trans (le_of_lt huU)
      calc η * t ^ 2 ≤ qform u * t ^ 2 := mul_le_mul_of_nonneg_right hq_ge (sq_nonneg t)
        _ = t ^ 2 * qform u := mul_comm _ _
        _ ≤ t * lin u + t ^ 2 * qform u := by
            linarith [mul_nonneg ht_pos.le hlin_nn]
    · have huK1 : u ∈ K1 := ⟨⟨huK, huS⟩, huU⟩
      have hlin_ge : c₁ ≤ lin u := hc₁ u huK1
      have hq_lb : -(1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ ≤ qform u := by
        have h1 : |⟪u, Q.toEuclideanLin u⟫_ℝ| ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
          calc |⟪u, Q.toEuclideanLin u⟫_ℝ|
              ≤ ‖u‖ * ‖Q.toEuclideanLin u‖ := abs_real_inner_le_norm u _
            _ ≤ ‖u‖ * (‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖u‖) :=
                mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm u) (norm_nonneg _)
            _ = ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by rw [hu_norm, mul_one, one_mul]
        have h2 := (abs_le.mp h1).1
        dsimp [qform]; linarith
      have ht_le_cM : t ≤ c₁ / M := hx_dist.le.trans (min_le_right _ _)
      have ht_M : M * t ≤ c₁ := by
        rwa [le_div_iff₀ hM_pos, mul_comm] at ht_le_cM
      have hstep1 : c₁ / 2 ≤ lin u + t * qform u := by
        have hmul : t * (-(1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) ≤ t * qform u :=
          mul_le_mul_of_nonneg_left hq_lb ht_pos.le
        have hqM : (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * t ≤ c₁ / 2 := by
          have : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * t ≤ M * t :=
            mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) ht_pos.le
          linarith
        linarith
      have hstep2 : η * t ≤ c₁ / 2 := by
        have h1 : η ≤ c₁ / (2 * μ) := min_le_right _ _
        have h2 : η * (2 * μ) ≤ c₁ := by rwa [le_div_iff₀ (mul_pos two_pos hμ_pos)] at h1
        have h3 : η * t ≤ η * μ := mul_le_mul_of_nonneg_left hx_dist.le hη_pos.le
        linarith
      calc η * t ^ 2 = t * (η * t) := by ring
        _ ≤ t * (c₁ / 2) := mul_le_mul_of_nonneg_left hstep2 ht_pos.le
        _ ≤ t * (lin u + t * qform u) := mul_le_mul_of_nonneg_left hstep1 ht_pos.le
        _ = t * lin u + t ^ 2 * qform u := by ring

private lemma exists_finset_iqpObj_image_iqpKKTSet {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃ s : Finset ℝ, s.card ≤ 2 ^ m ∧ iqpObj Q q '' iqpKKTSet Q q A b = (s : Set ℝ) := by
  classical
  let Idx := {α : Finset (Fin m) //
    (iqpKKTSet Q q A b ∩ iqpPseudoFace A b (α : Set (Fin m))).Nonempty}
  let s : Finset ℝ := Finset.univ.image fun α : Idx ↦ iqpObj Q q (Classical.choose α.2)
  refine ⟨s, ?_, ?_⟩
  · calc s.card
        ≤ (Finset.univ : Finset Idx).card := Finset.card_image_le
      _ = Fintype.card Idx := Finset.card_univ
      _ ≤ Fintype.card (Finset (Fin m)) := Fintype.card_subtype_le _
      _ = 2 ^ m := by rw [Fintype.card_finset, Fintype.card_fin]
  · ext y
    simp only [Finset.mem_coe, s, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      let α : Finset (Fin m) := Finset.univ.filter fun i ↦ (A *ᵥ x.ofLp) i = b i
      have hx_face : x ∈ iqpPseudoFace A b (α : Set (Fin m)) := by
        simpa [α, iqpActiveSet_def] using mem_iqpPseudoFace_iqpActiveSet hx.1
      let αSub : Idx := ⟨α, x, hx, hx_face⟩
      refine ⟨αSub, ?_⟩
      set u := Classical.choose αSub.2
      have hu : u ∈ iqpKKTSet Q q A b ∩ iqpPseudoFace A b (α : Set (Fin m)) :=
        Classical.choose_spec αSub.2
      have hconv := convex_iqpKKTSet_inter_iqpPseudoFace Q q A b (α : Set (Fin m))
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • u + t • x ∈ iqpKKTSet Q q A b := fun t ht ↦
        (hconv hu ⟨hx, hx_face⟩ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)).1
      simpa using (iqpObj_eqOn_segment_of_subset_iqpKKTSet hQ hseg 1 ⟨zero_le_one, le_rfl⟩).symm
    · rintro ⟨α, rfl⟩
      exact ⟨Classical.choose α.2, (Classical.choose_spec α.2).1, rfl⟩

/-- The set of objective values achieved on the KKT point set `iqpKKTSet Q q A b` is finite. -/
theorem finite_iqpObj_image_iqpKKTSet {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (iqpObj Q q '' iqpKKTSet Q q A b).Finite := by
  obtain ⟨s, _, hs⟩ := exists_finset_iqpObj_image_iqpKKTSet hQ q A b
  rw [hs]
  exact s.finite_toSet

/-- The number of distinct objective values of `iqpObj Q q` on `iqpKKTSet Q q A b` is at most
`2 ^ m`, bounding the number of finite restarts of any DC algorithm. -/
theorem ncard_iqpObj_image_iqpKKTSet_le {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (iqpObj Q q '' iqpKKTSet Q q A b).ncard ≤ 2 ^ m := by
  obtain ⟨s, hs_card, hs⟩ := exists_finset_iqpObj_image_iqpKKTSet hQ q A b
  rw [hs, Set.ncard_coe_finset]
  exact hs_card

end GrowthAndSegments

end Papers.arxiv_1810_02044
