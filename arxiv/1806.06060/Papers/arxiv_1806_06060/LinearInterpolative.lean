module

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_1806_06060.LipschitzSumming
public import Papers.arxiv_1806_06060.Procedures

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.TFAE
import TauCeti.Algebra.Order.Module.Field
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.ContinuousMap.Compact

/-!
# Linear Interpolative and `(p, θ)`-Summing Operator Ideals

Formalizes the linear Banach-space operator ideal results recalled in Section 1 (Remark 1,
`main.tex:100-102`) and Section 2 (`main.tex:105-148`) of `main.tex` (`arXiv:1806.06060v1`) over
a generic scalar field `𝕜` (`[RCLike 𝕜]`):

1. Normed and Banach linear operator ideals (`NormedOperatorIdeal`, `OperatorIdeal.withOpNorm`,
   `BanachOperatorIdeal`) and U. Matter's linear interpolative procedure
   $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$ (`NormedOperatorIdeal.interp`,
   `NormedOperatorIdeal.isInjective_interp`, `BanachOperatorIdeal.isComplete_interp`,
   `BanachOperatorIdeal.interp`), plus `not_isComplete_finiteRankLinearIdeal_interp_zero`.
2. The Banach ideal $[\Pi_p, \pi_p]$ of absolutely $p$-summing operators (`pSummingLinearIdeal`)
   and U. Matter's fundamental theorem for $[(\Pi_p)_\theta, (\pi_p)_\theta]$
   (`linearPThetaSumming_iff`, `linearPThetaSumming_norm_eq_sInf_measure`,
   `linearPThetaSumming_norm_eq_sInf_seq`).

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`):
  - Remark 1 (`main.tex:100-102`): `NormedOperatorIdeal`, `BanachOperatorIdeal`.
  - Eq. (2) (`main.tex:107-111`): `pSummingLinearIdeal`.
  - Proposition 1 (`main.tex:130-132`, Eqs. (3)–(4)):
    `IsLinearInterpFactor`, `linearInterpNorm`, `NormedOperatorIdeal.interp`,
    `NormedOperatorIdeal.isInjective_interp`, `BanachOperatorIdeal.isComplete_interp`,
    `BanachOperatorIdeal.interp`.
  - Theorem 1 (`main.tex:137-147`): `linearPThetaSumming_iff`,
    `linearPThetaSumming_norm_eq_sInf_measure`, `linearPThetaSumming_norm_eq_sInf_seq`.

## Formalization notes

- In Proposition 1 (`main.tex:130`, `arXiv:1806.06060v1`), completeness of
  $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$ requires $[\mathfrak{A}, \mathbf{A}]$ to be complete;
  `not_isComplete_finiteRankLinearIdeal_interp_zero` refutes completeness on
  $[\mathfrak{F}, \|\cdot\|]$ at $\theta = 0$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Normed and Banach linear operator ideals -/

/-- A normed linear operator ideal $[\mathfrak{A}, \mathbf{A}]$ between `𝕜`-Banach spaces
(Remark 1, `main.tex:100-102`). -/
structure NormedOperatorIdeal (𝕜 : Type) [RCLike 𝕜] extends OperatorIdeal 𝕜 where
  /-- Ideal norm $\mathbf{A} : \mathfrak{A}(E, F) \to [0, \infty)$. -/
  inorm : ∀ {E F : BanachSpace 𝕜}, (E →L[𝕜] F) → ℝ
  /-- Nonnegativity of $\mathbf{A}(T)$ on $\mathfrak{A}(E, F)$. -/
  inorm_nonneg : ∀ {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}, toOperatorIdeal.mem T → 0 ≤ inorm T
  /-- Norm of rank-one operators: $\mathbf{A}(a^* \otimes e) = \|a^*\| \|e\|$. -/
  inorm_rankOne : ∀ {E F : BanachSpace 𝕜} (a : StrongDual 𝕜 E) (e : F),
    inorm (a.smulRight e) = ‖a‖ * ‖e‖
  /-- Triangle inequality $\mathbf{A}(S + T) \le \mathbf{A}(S) + \mathbf{A}(T)$. -/
  inorm_add_le : ∀ {E F : BanachSpace 𝕜} {S T : E →L[𝕜] F},
    toOperatorIdeal.mem S → toOperatorIdeal.mem T → inorm (S + T) ≤ inorm S + inorm T
  /-- Ideal norm inequality $\mathbf{A}(B \circ T \circ A) \le \|B\| \mathbf{A}(T) \|A\|$. -/
  inorm_comp_le : ∀ {E₀ E F F₀ : BanachSpace 𝕜} (B : F →L[𝕜] F₀) {T : E →L[𝕜] F}
    (A : E₀ →L[𝕜] E), toOperatorIdeal.mem T → inorm (B.comp (T.comp A)) ≤ ‖B‖ * inorm T * ‖A‖

namespace NormedOperatorIdeal

variable {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜)

theorem inorm_compLeft_le {E F F₀ : BanachSpace 𝕜} (B : F →L[𝕜] F₀) {T : E →L[𝕜] F}
    (hT : A.mem T) : A.inorm (B.comp T) ≤ ‖B‖ * A.inorm T := by
  rw [show B.comp T = B.comp (T.comp (ContinuousLinearMap.id 𝕜 E)) from rfl]
  exact (A.inorm_comp_le B _ hT).trans (mul_le_of_le_one_right
    (mul_nonneg (norm_nonneg B) (A.inorm_nonneg hT)) ContinuousLinearMap.norm_id_le)

theorem compLeft_mem {E F F₀ : BanachSpace 𝕜} (B : F →L[𝕜] F₀) {T : E →L[𝕜] F}
    (hT : A.mem T) : A.mem (B.comp T) :=
  A.comp_mem B (ContinuousLinearMap.id 𝕜 E) hT

theorem inorm_compRight_le {E₀ E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (C : E₀ →L[𝕜] E)
    (hT : A.mem T) : A.inorm (T.comp C) ≤ A.inorm T * ‖C‖ := by
  rw [show T.comp C = (ContinuousLinearMap.id 𝕜 F).comp (T.comp C) from rfl]
  exact (A.inorm_comp_le _ C hT).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (A.inorm_nonneg hT) ContinuousLinearMap.norm_id_le) (norm_nonneg C))

theorem inorm_smul {E F : BanachSpace 𝕜} (c : 𝕜) {T : E →L[𝕜] F} (hT : A.mem T) :
    A.inorm (c • T) = ‖c‖ * A.inorm T := by
  have hle : ∀ (a : 𝕜) {U : E →L[𝕜] F}, A.mem U → A.inorm (a • U) ≤ ‖a‖ * A.inorm U :=
      fun a U hU ↦ by
    rw [show a • U = (a • ContinuousLinearMap.id 𝕜 F).comp U by ext x; simp]
    refine (A.inorm_compLeft_le _ hU).trans (mul_le_mul_of_nonneg_right ?_ (A.inorm_nonneg hU))
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg a) ContinuousLinearMap.norm_id_le
  rcases eq_or_ne c 0 with rfl | hc
  · exact le_antisymm (by simpa using hle 0 hT) (by simpa using A.inorm_nonneg (A.zero_mem E F))
  · refine le_antisymm (hle c hT) ?_
    have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hmul := mul_le_mul_of_nonneg_left (hle c⁻¹ (A.smul_mem c hT)) hpos.le
    rwa [inv_smul_smul₀ hc, norm_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

@[simp] theorem inorm_zero (E F : BanachSpace 𝕜) : A.inorm (0 : E →L[𝕜] F) = 0 := by
  simpa [show (0 : StrongDual 𝕜 E).smulRight (0 : F) = 0 by ext x; simp] using
    A.inorm_rankOne (0 : StrongDual 𝕜 E) (0 : F)

theorem inorm_neg {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : A.mem T) :
    A.inorm (-T) = A.inorm T := by simpa using A.inorm_smul (-1 : 𝕜) hT

theorem inorm_sum_le {E F : BanachSpace 𝕜} {ι : Type*} (s : Finset ι) {f : ι → E →L[𝕜] F}
    (hf : ∀ i ∈ s, A.mem (f i)) : A.inorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, A.inorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (A.inorm_add_le (hf a (Finset.mem_insert_self a s))
      (A.sum_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

/-- Every normed linear operator ideal norm dominates the operator norm: `‖T‖ ≤ A.inorm T`. -/
theorem norm_le_inorm {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : A.mem T) :
    ‖T‖ ≤ A.inorm T := by
  refine T.opNorm_le_bound (A.inorm_nonneg hT) fun x ↦ ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; exact mul_nonneg (A.inorm_nonneg hT) (norm_nonneg x)
  obtain ⟨b, hb_norm, hb_app⟩ := exists_dual_vector 𝕜 (T x) (norm_ne_zero_iff.2 hTx)
  have hrank : (b.comp T).smulRight (1 : scalarBanach 𝕜) = b.comp T := by
    ext y; change b (T y) • (1 : 𝕜) = b (T y); simp
  have hlin : ‖b.comp T‖ ≤ A.inorm T := by
    have hcomp := A.inorm_compLeft_le (F₀ := scalarBanach 𝕜) b hT
    rwa [← hrank, A.inorm_rankOne, norm_one, mul_one, hb_norm, one_mul] at hcomp
  exact (show ‖T x‖ = ‖b.comp T x‖ by
    rw [ContinuousLinearMap.comp_apply, hb_app, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]).le.trans
    (((b.comp T).le_opNorm x).trans (mul_le_mul_of_nonneg_right hlin (norm_nonneg x)))

/-- Completeness predicate for a normed linear operator ideal. -/
@[expose]
def IsComplete : Prop :=
  ∀ (E F : BanachSpace 𝕜) (u : ℕ → E →L[𝕜] F),
    (∀ n, A.mem (u n)) →
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, A.inorm (u m - u n) < ε) →
    ∃ T : E →L[𝕜] F, A.mem T ∧ Tendsto (fun n ↦ A.inorm (T - u n)) atTop (𝓝 0)

/-- Injectivity predicate for a normed linear operator ideal:
`J_F ∘ T ∈ A(E, F^{inj})` implies `T ∈ A(E, F)` with `A(T) = A(J_F ∘ T)`. -/
@[expose]
def IsInjective : Prop :=
  ∀ (E F : BanachSpace 𝕜) (T : E →L[𝕜] F),
    (A.mem ((injEmb F).toContinuousLinearMap.comp T) ↔ A.mem T) ∧
      A.inorm ((injEmb F).toContinuousLinearMap.comp T) = A.inorm T

end NormedOperatorIdeal

/-- Every linear operator ideal equipped with the ordinary operator norm is a normed linear
operator ideal. -/
@[expose]
def OperatorIdeal.withOpNorm {𝕜 : Type} [RCLike 𝕜] (A : OperatorIdeal 𝕜) :
    NormedOperatorIdeal 𝕜 where
  toOperatorIdeal := A
  inorm T := ‖T‖
  inorm_nonneg _ := norm_nonneg _
  inorm_rankOne a e := ContinuousLinearMap.norm_smulRight_apply a e
  inorm_add_le _ _ := norm_add_le _ _
  inorm_comp_le B T C _ :=
    (ContinuousLinearMap.opNorm_comp_le B (T.comp C)).trans
      ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le T C)
        (norm_nonneg B)).trans_eq (mul_assoc _ _ _).symm)

@[simp] theorem OperatorIdeal.withOpNorm_mem_iff {𝕜 : Type} [RCLike 𝕜] (A : OperatorIdeal 𝕜)
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : A.withOpNorm.mem T ↔ A.mem T := by rfl

@[simp] theorem OperatorIdeal.withOpNorm_inorm {𝕜 : Type} [RCLike 𝕜] (A : OperatorIdeal 𝕜)
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : A.withOpNorm.inorm T = ‖T‖ := rfl

/-- A Banach (complete normed) linear operator ideal $[\mathfrak{A}, \mathbf{A}]$
(Remark 1, `main.tex:100-102`). -/
structure BanachOperatorIdeal (𝕜 : Type) [RCLike 𝕜] extends NormedOperatorIdeal 𝕜 where
  /-- Every component $(\mathfrak{A}(E, F), \mathbf{A})$ is complete. -/
  isComplete : toNormedOperatorIdeal.IsComplete

/-- Absolute series convergence in a `BanachOperatorIdeal`. -/
theorem BanachOperatorIdeal.exists_hasSum_of_summable {𝕜 : Type} [RCLike 𝕜]
    (A : BanachOperatorIdeal 𝕜) {E F : BanachSpace 𝕜} (f : ℕ → E →L[𝕜] F)
    (hf_mem : ∀ n, A.mem (f n)) (hf_sum : Summable (fun n ↦ A.inorm (f n))) :
    ∃ T : E →L[𝕜] F, A.mem T ∧ HasSum f T ∧
      Tendsto (fun N ↦ A.inorm (T - ∑ n ∈ Finset.range N, f n)) atTop (𝓝 0) ∧
      A.inorm T ≤ ∑' n, A.inorm (f n) := by
  let part : ℕ → E →L[𝕜] F := fun N ↦ ∑ n ∈ Finset.range N, f n
  have hpart_mem : ∀ N, A.mem (part N) := fun N ↦ A.sum_mem _ fun n _ ↦ hf_mem n
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, A.inorm (part m - part n) < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_sum_nat_add (fun n ↦ A.inorm (f n)))) ε hε
    have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → A.inorm (part b - part a) < ε := fun a b ha hab ↦ by
      rw [show part b - part a = ∑ k ∈ Finset.Ico a b, f k from (Finset.sum_Ico_eq_sub _ hab).symm]
      have h1 := A.inorm_sum_le (Finset.Ico a b) fun k _ ↦ hf_mem k
      have heq : ∑ k ∈ Finset.Ico a b, A.inorm (f k) =
          ∑ j ∈ Finset.range (b - a), A.inorm (f (j + a)) :=
        Finset.sum_bij (fun k _ ↦ k - a)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
          (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨j + a, Finset.mem_Ico.2 ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
            by omega⟩)
          (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Ico.1 hk).1])
      have h2 : ∑ k ∈ Finset.Ico a b, A.inorm (f k) ≤ ∑' j, A.inorm (f (j + a)) :=
        heq ▸ Summable.sum_le_tsum _ (fun j _ ↦ A.inorm_nonneg (hf_mem (j + a)))
          ((summable_nat_add_iff a).2 hf_sum)
      have h3 := hN a ha
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun j ↦ A.inorm_nonneg (hf_mem (j + a)))] at h3
      exact (h1.trans h2).trans_lt h3
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · exact hbound n m hn hnm
    · rw [show part m - part n = -(part n - part m) by abel,
        A.inorm_neg (A.sub_mem (hpart_mem n) (hpart_mem m))]
      exact hbound m n hm hmn
  obtain ⟨T, hT_mem, hT_lim⟩ := A.isComplete E F part hpart_mem hcauchy
  have hnorm_sum : Summable (fun n ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ A.norm_le_inorm (hf_mem n)) hf_sum
  have hT_op_lim : Tendsto part atTop (𝓝 T) := Metric.tendsto_atTop.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hT_lim) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
    have h := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (A.inorm_nonneg (A.sub_mem hT_mem (hpart_mem n)))] at h
    exact (A.norm_le_inorm (A.sub_mem hT_mem (hpart_mem n))).trans_lt h
  have hhasSum : HasSum f T := (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).2 hT_op_lim
  refine ⟨T, hT_mem, hhasSum, hT_lim, ge_of_tendsto'
    (by simpa [zero_add] using hT_lim.add hf_sum.hasSum.tendsto_sum_nat :
      Tendsto (fun N ↦ A.inorm (T - part N) + ∑ n ∈ Finset.range N, A.inorm (f n))
        atTop (𝓝 (∑' n, A.inorm (f n)))) fun N ↦ ?_⟩
  calc A.inorm T = A.inorm ((T - part N) + part N) := by abel_nf
    _ ≤ A.inorm (T - part N) + A.inorm (part N) :=
      A.inorm_add_le (A.sub_mem hT_mem (hpart_mem N)) (hpart_mem N)
    _ ≤ A.inorm (T - part N) + ∑ n ∈ Finset.range N, A.inorm (f n) :=
      add_le_add_right (A.inorm_sum_le _ fun n _ ↦ hf_mem n) _

/-! ### 2. Matter's linear interpolative procedure $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$ -/

private lemma add_rpow_mul_rpow_le' {a₁ a₂ b₁ b₂ θ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    a₁ ^ (1 - θ) * b₁ ^ θ + a₂ ^ (1 - θ) * b₂ ^ θ ≤ (a₁ + a₂) ^ (1 - θ) * (b₁ + b₂) ^ θ := by
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · simp
  · have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
    have hR := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i : Fin 2 ↦ if i = 0 then a₁ ^ (1 - θ) else a₂ ^ (1 - θ))
      (fun i : Fin 2 ↦ if i = 0 then b₁ ^ θ else b₂ ^ θ)
      (Real.holderConjugate_one_div h1θ hθ_pos (sub_add_cancel 1 θ))
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simpa only [Fin.sum_univ_two, ↓reduceIte, h10, abs_of_nonneg (Real.rpow_nonneg ha₁ _),
      abs_of_nonneg (Real.rpow_nonneg ha₂ _), abs_of_nonneg (Real.rpow_nonneg hb₁ _),
      abs_of_nonneg (Real.rpow_nonneg hb₂ _), ← Real.rpow_mul ha₁, ← Real.rpow_mul ha₂,
      ← Real.rpow_mul hb₁, ← Real.rpow_mul hb₂, mul_one_div_cancel h1θ.ne',
      mul_one_div_cancel hθ_pos.ne', one_div_one_div, Real.rpow_one] using hR

private lemma tsum_rpow_mul_rpow_le' {a b : ℕ → ℝ} {θ : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (ha_sum : Summable a) (hb_sum : Summable b) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun n ↦ a n ^ (1 - θ) * b n ^ θ) ∧
      (∑' n, a n ^ (1 - θ) * b n ^ θ) ≤ (∑' n, a n) ^ (1 - θ) * (∑' n, b n) ^ θ := by
  have hfin (N : ℕ) : ∑ n ∈ Finset.range N, a n ^ (1 - θ) * b n ^ θ ≤
      (∑ n ∈ Finset.range N, a n) ^ (1 - θ) * (∑ n ∈ Finset.range N, b n) ^ θ := by
    induction N with
    | zero => simp [Real.zero_rpow (sub_pos.2 hθ1).ne']
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ a, Finset.sum_range_succ b]
      exact (add_le_add ih le_rfl).trans (add_rpow_mul_rpow_le'
        (Finset.sum_nonneg fun i _ ↦ ha i) (ha k) (Finset.sum_nonneg fun i _ ↦ hb i) (hb k)
        hθ0 hθ1)
  have hbound (N : ℕ) : ∑ n ∈ Finset.range N, a n ^ (1 - θ) * b n ^ θ ≤
      (∑' n, a n) ^ (1 - θ) * (∑' n, b n) ^ θ :=
    (hfin N).trans <| mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ ha i)
        (Summable.sum_le_tsum _ (fun i _ ↦ ha i) ha_sum) (sub_nonneg.2 hθ1.le))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hb i)
        (Summable.sum_le_tsum _ (fun i _ ↦ hb i) hb_sum) hθ0)
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ hb i) _) (Real.rpow_nonneg (tsum_nonneg ha) _)
  have hsum := summable_of_sum_range_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (ha n) _) (Real.rpow_nonneg (hb n) _)) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbound⟩

/-- Linear interpolative domination factor (Eq. (3) `main.tex:119-121`):
`S ∈ A(E, G)` dominates `T : E →L[𝕜] F` via `‖T x‖ ≤ ‖S x‖ ^ (1 - θ) * ‖x‖ ^ θ` for all `x ∈ E`. -/
@[expose]
def IsLinearInterpFactor {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜) (θ : ℝ)
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) (G : BanachSpace 𝕜) (S : E →L[𝕜] G) : Prop :=
  A.mem S ∧ ∀ x : E, ‖T x‖ ≤ ‖S x‖ ^ (1 - θ) * ‖x‖ ^ θ

/-- Membership predicate for Matter's linear interpolative ideal $\mathfrak{A}_\theta(E, F)$. -/
@[expose]
def linearInterpMem {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜) (θ : ℝ)
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : Prop :=
  ∃ (G : BanachSpace 𝕜) (S : E →L[𝕜] G), IsLinearInterpFactor A θ T G S

/-- Set of admissible factor values $\mathbf{A}(S)^{1-\theta}$ for `T`. -/
@[expose]
def linearInterpValueSet {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜) (θ : ℝ)
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : Set ℝ :=
  {v : ℝ | ∃ (G : BanachSpace 𝕜) (S : E →L[𝕜] G),
    IsLinearInterpFactor A θ T G S ∧ v = A.inorm S ^ (1 - θ)}

/-- Matter's linear interpolative ideal norm $\mathbf{A}_\theta(T) :=
\inf \mathbf{A}(S)^{1-\theta}$ (Eq. (4) `main.tex:124-126`). -/
@[expose]
def linearInterpNorm {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜) (θ : ℝ)
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : ℝ :=
  sInf (linearInterpValueSet A θ T)

private lemma linearInterpValueSet_bddBelow {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜)
    (θ : ℝ) {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : BddBelow (linearInterpValueSet A θ T) :=
  ⟨0, by rintro _ ⟨_, _, ⟨hS, -⟩, rfl⟩; exact Real.rpow_nonneg (A.inorm_nonneg hS) _⟩

private lemma linearInterpValueSet_nonempty {𝕜 : Type} [RCLike 𝕜] {A : NormedOperatorIdeal 𝕜}
    {θ : ℝ} {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : linearInterpMem A θ T) :
    (linearInterpValueSet A θ T).Nonempty :=
  let ⟨G, S, hGS⟩ := hT; ⟨A.inorm S ^ (1 - θ), G, S, hGS, rfl⟩

theorem linearInterpNorm_le_of_factor {𝕜 : Type} [RCLike 𝕜] {A : NormedOperatorIdeal 𝕜} {θ : ℝ}
    {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} {G : BanachSpace 𝕜} {S : E →L[𝕜] G}
    (h : IsLinearInterpFactor A θ T G S) :
    linearInterpNorm A θ T ≤ A.inorm S ^ (1 - θ) :=
  csInf_le (linearInterpValueSet_bddBelow A θ T) ⟨G, S, h, rfl⟩

theorem le_linearInterpNorm_iff {𝕜 : Type} [RCLike 𝕜] {A : NormedOperatorIdeal 𝕜} {θ : ℝ}
    {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : linearInterpMem A θ T) {c : ℝ} :
    c ≤ linearInterpNorm A θ T ↔ ∀ (G : BanachSpace 𝕜) (S : E →L[𝕜] G),
      IsLinearInterpFactor A θ T G S → c ≤ A.inorm S ^ (1 - θ) := by
  rw [linearInterpNorm, le_csInf_iff (linearInterpValueSet_bddBelow A θ T)
    (linearInterpValueSet_nonempty hT)]
  exact ⟨fun h G S hGS ↦ h _ ⟨G, S, hGS, rfl⟩, fun h _ ⟨G, S, hGS, hv⟩ ↦ hv ▸ h G S hGS⟩

theorem linearInterpNorm_nonneg {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜) (θ : ℝ)
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) : 0 ≤ linearInterpNorm A θ T := by
  by_cases hT : linearInterpMem A θ T
  · exact (le_linearInterpNorm_iff hT).2 fun _ _ hGS ↦ Real.rpow_nonneg (A.inorm_nonneg hGS.1) _
  · have hemp : linearInterpValueSet A θ T = ∅ := by
      ext v; simp only [linearInterpValueSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨G, S, hGS, -⟩; exact hT ⟨G, S, hGS⟩
    simp [linearInterpNorm, hemp]

theorem norm_le_linearInterpNorm {𝕜 : Type} [RCLike 𝕜] {A : NormedOperatorIdeal 𝕜} {θ : ℝ}
    (hθ1 : θ < 1) {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : linearInterpMem A θ T) :
    ‖T‖ ≤ linearInterpNorm A θ T := by
  refine (le_linearInterpNorm_iff hT).2 fun G S ⟨hS_mem, hdom⟩ ↦
    T.opNorm_le_bound (Real.rpow_nonneg (A.inorm_nonneg hS_mem) _) fun x ↦ ?_
  calc ‖T x‖ ≤ ‖S x‖ ^ (1 - θ) * ‖x‖ ^ θ := hdom x
    _ ≤ (A.inorm S * ‖x‖) ^ (1 - θ) * ‖x‖ ^ θ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
        ((S.le_opNorm x).trans (mul_le_mul_of_nonneg_right (A.norm_le_inorm hS_mem)
          (norm_nonneg x))) (sub_nonneg.2 hθ1.le)) (Real.rpow_nonneg (norm_nonneg x) _)
    _ = A.inorm S ^ (1 - θ) * (‖x‖ ^ (1 - θ) * ‖x‖ ^ θ) := by
      rw [Real.mul_rpow (A.inorm_nonneg hS_mem) (norm_nonneg x), mul_assoc]
    _ = A.inorm S ^ (1 - θ) * ‖x‖ := by
      congr 1; rcases (norm_nonneg x).eq_or_lt with hx0 | hxpos
      · rw [← hx0, Real.zero_rpow (sub_pos.2 hθ1).ne', zero_mul]
      · rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]

private lemma exists_linearInterpFactor_lt {𝕜 : Type} [RCLike 𝕜] {A : NormedOperatorIdeal 𝕜}
    {θ : ℝ} {E F : BanachSpace 𝕜} {T : E →L[𝕜] F} (hT : linearInterpMem A θ T) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (G : BanachSpace 𝕜) (S : E →L[𝕜] G),
      IsLinearInterpFactor A θ T G S ∧ A.inorm S ^ (1 - θ) < linearInterpNorm A θ T + ε := by
  obtain ⟨v, ⟨G, S, hGS, rfl⟩, hv⟩ := exists_lt_of_csInf_lt
    (linearInterpValueSet_nonempty hT) (lt_add_of_pos_right (linearInterpNorm A θ T) hε)
  exact ⟨G, S, hGS, hv⟩

private lemma eq_zero_of_linearFactor_zero {𝕜 : Type} [RCLike 𝕜] {A : NormedOperatorIdeal 𝕜}
    {θ : ℝ} (hθ1 : θ < 1) {E F G : BanachSpace 𝕜} {T : E →L[𝕜] F} {S : E →L[𝕜] G}
    (hf : IsLinearInterpFactor A θ T G S) (h0 : A.inorm S = 0) : T = 0 := by
  have hS0 : S = 0 := norm_le_zero_iff.1 (h0 ▸ A.norm_le_inorm hf.1)
  ext x; exact norm_le_zero_iff.1 (by simpa [hS0, Real.zero_rpow (sub_pos.2 hθ1).ne'] using hf.2 x)

private lemma isLinearInterpFactor_rankOne {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {E F : BanachSpace 𝕜} (a : StrongDual 𝕜 E) (e : F) :
    let c : ℝ := (‖a‖ * ‖e‖) ^ (θ / (1 - θ))
    IsLinearInterpFactor A θ (a.smulRight e) F ((RCLike.ofReal c : 𝕜) • a.smulRight e) ∧
      A.inorm ((RCLike.ofReal c : 𝕜) • a.smulRight e) ^ (1 - θ) = ‖a‖ * ‖e‖ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set c : ℝ := (‖a‖ * ‖e‖) ^ (θ / (1 - θ))
  have hc0 : 0 ≤ c := Real.rpow_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg e)) _
  refine ⟨⟨A.smul_mem (RCLike.ofReal c) (A.rankOne_mem a e), fun x ↦ ?_⟩, ?_⟩
  · rw [show ‖((RCLike.ofReal c : 𝕜) • a.smulRight e) x‖ = c * (‖a x‖ * ‖e‖) by
      simp [norm_smul, abs_of_nonneg hc0],
      show ‖a.smulRight e x‖ = ‖a x‖ * ‖e‖ by simp [norm_smul],
      Real.mul_rpow hc0 (by positivity),
      show c ^ (1 - θ) = (‖a‖ * ‖e‖) ^ θ by
        rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ θ h1θ.ne']]
    rcases (mul_nonneg (norm_nonneg (a x)) (norm_nonneg e)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow h1θ.ne', mul_zero, zero_mul]
    · have hle : ‖a x‖ * ‖e‖ ≤ (‖a‖ * ‖e‖) * ‖x‖ :=
        (mul_le_mul_of_nonneg_right (a.le_opNorm x) (norm_nonneg e)).trans_eq (by ring)
      have hpow := Real.rpow_le_rpow hpos.le hle hθ0
      rw [Real.mul_rpow (by positivity) (norm_nonneg x)] at hpow
      calc ‖a x‖ * ‖e‖ = (‖a x‖ * ‖e‖) ^ (1 - θ) * (‖a x‖ * ‖e‖) ^ θ := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (‖a x‖ * ‖e‖) ^ (1 - θ) * ((‖a‖ * ‖e‖) ^ θ * ‖x‖ ^ θ) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hpos.le _)
        _ = (‖a‖ * ‖e‖) ^ θ * (‖a x‖ * ‖e‖) ^ (1 - θ) * ‖x‖ ^ θ := by ring
  · rw [A.inorm_smul (RCLike.ofReal c) (A.rankOne_mem a e), RCLike.norm_ofReal,
      abs_of_nonneg hc0, A.inorm_rankOne]
    rcases (mul_nonneg (norm_nonneg a) (norm_nonneg e)).eq_or_lt with h0 | hpos
    · simp [c, ← h0, Real.zero_rpow h1θ.ne']
    · rw [Real.mul_rpow hc0 hpos.le, ← Real.rpow_mul hpos.le, div_mul_cancel₀ θ h1θ.ne',
        ← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

private lemma isLinearInterpFactor_add_of_pos {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {E F G₁ G₂ : BanachSpace 𝕜} {T₁ T₂ : E →L[𝕜] F}
    {S₁ : E →L[𝕜] G₁} {S₂ : E →L[𝕜] G₂}
    (hf₁ : IsLinearInterpFactor A θ T₁ G₁ S₁) (hf₂ : IsLinearInterpFactor A θ T₂ G₂ S₂)
    (hp₁ : 0 < A.inorm S₁) (hp₂ : 0 < A.inorm S₂) :
    ∃ (G : BanachSpace 𝕜) (S : E →L[𝕜] G),
      IsLinearInterpFactor A θ (T₁ + T₂) G S ∧
      A.inorm S ^ (1 - θ) ≤ A.inorm S₁ ^ (1 - θ) + A.inorm S₂ ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  let G := lpSum1Two G₁ G₂
  set csum : ℝ := A.inorm S₁ ^ (1 - θ) + A.inorm S₂ ^ (1 - θ)
  have hcsum_pos : 0 < csum := by positivity
  let S₀ : E →L[𝕜] G :=
    (RCLike.ofReal (A.inorm S₁ ^ (-θ)) : 𝕜) • ((lpSum1TwoInl G₁ G₂).toContinuousLinearMap.comp S₁) +
    (RCLike.ofReal (A.inorm S₂ ^ (-θ)) : 𝕜) • ((lpSum1TwoInr G₁ G₂).toContinuousLinearMap.comp S₂)
  let S : E →L[𝕜] G := (RCLike.ofReal (csum ^ (θ / (1 - θ))) : 𝕜) • S₀
  have hS₀_mem : A.mem S₀ :=
    A.add_mem (A.smul_mem _ (A.comp_mem _ (ContinuousLinearMap.id 𝕜 E) hf₁.1))
      (A.smul_mem _ (A.comp_mem _ (ContinuousLinearMap.id 𝕜 E) hf₂.1))
  have hterm (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
      s ^ (1 - θ) = (a ^ (-θ) * s) ^ (1 - θ) * (a ^ (1 - θ)) ^ θ := by
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) hs, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
      mul_right_comm, ← Real.rpow_add ha, show -θ * (1 - θ) + (1 - θ) * θ = 0 by ring,
      Real.rpow_zero, one_mul]
  have hfac : IsLinearInterpFactor A θ (T₁ + T₂) G S := by
    refine ⟨A.smul_mem _ hS₀_mem, fun x ↦ ?_⟩
    have hS₀_norm : ‖S₀ x‖ = A.inorm S₁ ^ (-θ) * ‖S₁ x‖ + A.inorm S₂ ^ (-θ) * ‖S₂ x‖ := by
      have hsub : S₀ x = lpSum1TwoInl G₁ G₂ ((RCLike.ofReal (A.inorm S₁ ^ (-θ)) : 𝕜) • S₁ x) +
          lpSum1TwoInr G₁ G₂ ((RCLike.ofReal (A.inorm S₂ ^ (-θ)) : 𝕜) • S₂ x) := by
        simp [S₀, map_smul]
      rw [hsub, norm_lpSum1Two_add, norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_pos (Real.rpow_pos_of_pos hp₁ _), abs_of_pos (Real.rpow_pos_of_pos hp₂ _)]
    calc ‖(T₁ + T₂) x‖ ≤ ‖T₁ x‖ + ‖T₂ x‖ := _root_.norm_add_le _ _
      _ ≤ (‖S₁ x‖ ^ (1 - θ) + ‖S₂ x‖ ^ (1 - θ)) * ‖x‖ ^ θ := by
        rw [add_mul]; exact add_le_add (hf₁.2 x) (hf₂.2 x)
      _ = ((A.inorm S₁ ^ (-θ) * ‖S₁ x‖) ^ (1 - θ) * (A.inorm S₁ ^ (1 - θ)) ^ θ +
           (A.inorm S₂ ^ (-θ) * ‖S₂ x‖) ^ (1 - θ) * (A.inorm S₂ ^ (1 - θ)) ^ θ) * ‖x‖ ^ θ := by
        rw [← hterm _ _ hp₁ (norm_nonneg _), ← hterm _ _ hp₂ (norm_nonneg _)]
      _ ≤ (‖S₀ x‖ ^ (1 - θ) * csum ^ θ) * ‖x‖ ^ θ := by
        gcongr; rw [hS₀_norm]
        exact add_rpow_mul_rpow_le' (by positivity) (by positivity) (by positivity) (by positivity)
          hθ0 hθ1
      _ = ‖S x‖ ^ (1 - θ) * ‖x‖ ^ θ := by
        rw [show ‖S x‖ = csum ^ (θ / (1 - θ)) * ‖S₀ x‖ by
          simp [S, norm_smul, abs_of_pos (Real.rpow_pos_of_pos hcsum_pos _)],
          Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hcsum_pos.le,
          div_mul_cancel₀ θ h1θ.ne']; ring
  have hS₀_inorm : A.inorm S₀ ≤ csum := by
    have hL₁ : A.inorm ((lpSum1TwoInl G₁ G₂).toContinuousLinearMap.comp S₁) ≤ A.inorm S₁ :=
      (A.inorm_compLeft_le _ hf₁.1).trans (mul_le_of_le_one_left (A.inorm_nonneg hf₁.1)
        (LinearIsometry.norm_toContinuousLinearMap_le _))
    have hL₂ : A.inorm ((lpSum1TwoInr G₁ G₂).toContinuousLinearMap.comp S₂) ≤ A.inorm S₂ :=
      (A.inorm_compLeft_le _ hf₂.1).trans (mul_le_of_le_one_left (A.inorm_nonneg hf₂.1)
        (LinearIsometry.norm_toContinuousLinearMap_le _))
    calc A.inorm S₀ ≤ A.inorm ((RCLike.ofReal (A.inorm S₁ ^ (-θ)) : 𝕜) •
              ((lpSum1TwoInl G₁ G₂).toContinuousLinearMap.comp S₁)) +
            A.inorm ((RCLike.ofReal (A.inorm S₂ ^ (-θ)) : 𝕜) •
              ((lpSum1TwoInr G₁ G₂).toContinuousLinearMap.comp S₂)) :=
        A.inorm_add_le (A.smul_mem _ (A.compLeft_mem _ hf₁.1))
          (A.smul_mem _ (A.compLeft_mem _ hf₂.1))
      _ ≤ A.inorm S₁ ^ (-θ) * A.inorm S₁ + A.inorm S₂ ^ (-θ) * A.inorm S₂ := by
        rw [A.inorm_smul _ (A.compLeft_mem _ hf₁.1), A.inorm_smul _ (A.compLeft_mem _ hf₂.1),
          RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_pos (Real.rpow_pos_of_pos hp₁ _), abs_of_pos (Real.rpow_pos_of_pos hp₂ _)]
        exact add_le_add (mul_le_mul_of_nonneg_left hL₁ (by positivity))
          (mul_le_mul_of_nonneg_left hL₂ (by positivity))
      _ = csum := by
        have h1 : A.inorm S₁ ^ (-θ) * A.inorm S₁ = A.inorm S₁ ^ (1 - θ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (A.inorm S₁)]
          rw [← Real.rpow_add hp₁]; congr 1; ring
        have h2 : A.inorm S₂ ^ (-θ) * A.inorm S₂ = A.inorm S₂ ^ (1 - θ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (A.inorm S₂)]
          rw [← Real.rpow_add hp₂]; congr 1; ring
        rw [h1, h2]
  have hS_inorm : A.inorm S ^ (1 - θ) ≤ csum := by
    rw [A.inorm_smul _ hS₀_mem, RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos hcsum_pos _),
      Real.mul_rpow (by positivity) (A.inorm_nonneg hS₀_mem), ← Real.rpow_mul hcsum_pos.le,
      div_mul_cancel₀ θ h1θ.ne']
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (A.inorm_nonneg hS₀_mem) hS₀_inorm h1θ.le)
      (by positivity)).trans_eq (by rw [← Real.rpow_add hcsum_pos, add_sub_cancel, Real.rpow_one])
  exact ⟨G, S, hfac, hS_inorm⟩

private lemma isLinearInterpFactor_comp {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {E₀ E F F₀ G : BanachSpace 𝕜}
    (B : F →L[𝕜] F₀) {T : E →L[𝕜] F} (C : E₀ →L[𝕜] E) {S : E →L[𝕜] G}
    (hf : IsLinearInterpFactor A θ T G S) :
    let c : ℝ := ‖B‖ ^ (1 / (1 - θ)) * ‖C‖ ^ (θ / (1 - θ))
    IsLinearInterpFactor A θ (B.comp (T.comp C)) G ((RCLike.ofReal c : 𝕜) • S.comp C) ∧
      A.inorm ((RCLike.ofReal c : 𝕜) • S.comp C) ^ (1 - θ) ≤
        (‖B‖ * ‖C‖ ^ θ) * (A.inorm S * ‖C‖) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set c : ℝ := ‖B‖ ^ (1 / (1 - θ)) * ‖C‖ ^ (θ / (1 - θ))
  have hc0 : 0 ≤ c := by positivity
  have hc_pow : c ^ (1 - θ) = ‖B‖ * ‖C‖ ^ θ := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg B),
      one_div_mul_cancel h1θ.ne', Real.rpow_one, ← Real.rpow_mul (norm_nonneg C),
      div_mul_cancel₀ θ h1θ.ne']
  have hSC : A.mem (S.comp C) := A.comp_mem (ContinuousLinearMap.id 𝕜 G) C hf.1
  refine ⟨⟨A.smul_mem (RCLike.ofReal c) hSC, fun x ↦ ?_⟩, ?_⟩
  · calc ‖B (T (C x))‖ ≤ ‖B‖ * ‖T (C x)‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (‖S (C x)‖ ^ (1 - θ) * ‖C x‖ ^ θ) :=
        mul_le_mul_of_nonneg_left (hf.2 (C x)) (norm_nonneg B)
      _ ≤ ‖B‖ * (‖S (C x)‖ ^ (1 - θ) * (‖C‖ * ‖x‖) ^ θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (C.le_opNorm x) hθ0) (by positivity)) (norm_nonneg B)
      _ = ‖((RCLike.ofReal c : 𝕜) • S.comp C) x‖ ^ (1 - θ) * ‖x‖ ^ θ := by
        rw [show ‖((RCLike.ofReal c : 𝕜) • S.comp C) x‖ = c * ‖S (C x)‖ by
          simp [norm_smul, abs_of_nonneg hc0],
          Real.mul_rpow hc0 (norm_nonneg _), hc_pow,
          Real.mul_rpow (norm_nonneg C) (norm_nonneg x)]; ring
  · rw [A.inorm_smul (RCLike.ofReal c) hSC, RCLike.norm_ofReal, abs_of_nonneg hc0,
      Real.mul_rpow hc0 (A.inorm_nonneg hSC), hc_pow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (A.inorm_nonneg hSC) (A.inorm_compRight_le C hf.1) h1θ.le) (by positivity)

/-- Matter's linear interpolative normed operator ideal $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$
for a normed linear operator ideal $[\mathfrak{A}, \mathbf{A}]$ and $0 \le \theta < 1$
(Proposition 1, `main.tex:130-132`). -/
@[expose]
def NormedOperatorIdeal.interp {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : NormedOperatorIdeal 𝕜 where
  memSet {E F} := {T | linearInterpMem A θ T}
  rankOne_mem {E F} a e := by exact ⟨F, _, (isLinearInterpFactor_rankOne A hθ0 hθ1 a e).1⟩
  add_mem {E F T₁ T₂} hT₁ hT₂ := by
    obtain ⟨G₁, S₁, hf₁⟩ := hT₁; obtain ⟨G₂, S₂, hf₂⟩ := hT₂
    by_cases h10 : A.inorm S₁ = 0
    · rw [eq_zero_of_linearFactor_zero hθ1 hf₁ h10, zero_add]; exact ⟨G₂, S₂, hf₂⟩
    by_cases h20 : A.inorm S₂ = 0
    · rw [eq_zero_of_linearFactor_zero hθ1 hf₂ h20, add_zero]; exact ⟨G₁, S₁, hf₁⟩
    obtain ⟨G, S, hf, -⟩ := isLinearInterpFactor_add_of_pos A hθ0 hθ1 hf₁ hf₂
      (lt_of_le_of_ne (A.inorm_nonneg hf₁.1) (Ne.symm h10))
      (lt_of_le_of_ne (A.inorm_nonneg hf₂.1) (Ne.symm h20))
    exact ⟨G, S, hf⟩
  comp_mem {E₀ E F F₀} B {T} C hT := by
    obtain ⟨G, S, hf⟩ := hT; exact ⟨G, _, (isLinearInterpFactor_comp A hθ0 hθ1 B C hf).1⟩
  inorm T := linearInterpNorm A θ T
  inorm_nonneg _ := linearInterpNorm_nonneg A θ _
  inorm_rankOne {E F} a e := by
    obtain ⟨hfac, hin⟩ := isLinearInterpFactor_rankOne A hθ0 hθ1 a e
    refine le_antisymm ((linearInterpNorm_le_of_factor hfac).trans_eq hin) ?_
    exact ContinuousLinearMap.norm_smulRight_apply a e ▸ norm_le_linearInterpNorm hθ1 ⟨F, _, hfac⟩
  inorm_add_le {E F T₁ T₂} hT₁ hT₂ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨G₁, S₁, hf₁, hlt₁⟩ := exists_linearInterpFactor_lt hT₁ (half_pos hε)
    obtain ⟨G₂, S₂, hf₂, hlt₂⟩ := exists_linearInterpFactor_lt hT₂ (half_pos hε)
    by_cases h10 : A.inorm S₁ = 0
    · rw [eq_zero_of_linearFactor_zero hθ1 hf₁ h10, zero_add]
      linarith [linearInterpNorm_nonneg A θ (0 : E →L[𝕜] F)]
    by_cases h20 : A.inorm S₂ = 0
    · rw [eq_zero_of_linearFactor_zero hθ1 hf₂ h20, add_zero]
      linarith [linearInterpNorm_nonneg A θ (0 : E →L[𝕜] F)]
    obtain ⟨G, S, hfac, hS_in⟩ := isLinearInterpFactor_add_of_pos A hθ0 hθ1 hf₁ hf₂
      (lt_of_le_of_ne (A.inorm_nonneg hf₁.1) (Ne.symm h10))
      (lt_of_le_of_ne (A.inorm_nonneg hf₂.1) (Ne.symm h20))
    exact ((linearInterpNorm_le_of_factor hfac).trans hS_in).trans_lt
      ((add_lt_add hlt₁ hlt₂).trans_eq (by ring))
  inorm_comp_le {E₀ E F F₀} B {T} C hT := by
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
    by_cases hBC : ‖B‖ * ‖C‖ = 0
    · have hzero : B.comp (T.comp C) = 0 := norm_le_zero_iff.1 <|
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg B)).trans_eq (by rw [mul_left_comm, hBC, mul_zero]))
      rw [hzero]
      exact ((linearInterpNorm_le_of_factor ⟨A.zero_mem E₀ (scalarBanach 𝕜), fun _ ↦ by
        simp [Real.zero_rpow h1θ.ne']⟩).trans_eq (by simp [Real.zero_rpow h1θ.ne'])).trans
        (mul_nonneg (mul_nonneg (norm_nonneg B) (linearInterpNorm_nonneg A θ T)) (norm_nonneg C))
    have hBC_pos : 0 < ‖B‖ * ‖C‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg B) (norm_nonneg C)) (Ne.symm hBC)
    have hC_pos : 0 < ‖C‖ := lt_of_le_of_ne (norm_nonneg C) fun h ↦ hBC (by rw [← h, mul_zero])
    rw [mul_right_comm, mul_comm (‖B‖ * ‖C‖), ← div_le_iff₀ hBC_pos]
    refine (le_linearInterpNorm_iff hT).2 fun G S hf ↦ ?_
    rw [div_le_iff₀ hBC_pos, mul_comm (A.inorm S ^ (1 - θ)), ← mul_right_comm]
    obtain ⟨hfac, hin⟩ := isLinearInterpFactor_comp A hθ0 hθ1 B C hf
    refine ((linearInterpNorm_le_of_factor hfac).trans hin).trans_eq ?_
    rw [Real.mul_rpow (A.inorm_nonneg hf.1) hC_pos.le,
      show ‖B‖ * ‖C‖ ^ θ * (A.inorm S ^ (1 - θ) * ‖C‖ ^ (1 - θ)) =
        ‖B‖ * A.inorm S ^ (1 - θ) * (‖C‖ ^ θ * ‖C‖ ^ (1 - θ)) by ring,
      ← Real.rpow_add hC_pos, add_sub_cancel, Real.rpow_one]

@[simp] theorem NormedOperatorIdeal.interp_mem_iff {𝕜 : Type} [RCLike 𝕜]
    (A : NormedOperatorIdeal 𝕜) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : (A.interp θ hθ0 hθ1).mem T ↔ linearInterpMem A θ T := by rfl

@[simp] theorem NormedOperatorIdeal.interp_inorm_eq {𝕜 : Type} [RCLike 𝕜]
    (A : NormedOperatorIdeal 𝕜) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {E F : BanachSpace 𝕜}
    (T : E →L[𝕜] F) : (A.interp θ hθ0 hθ1).inorm T = linearInterpNorm A θ T := rfl

/-- Matter's interpolative ideal $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$ is injective
(Proposition 1, `main.tex:130-132`). -/
theorem NormedOperatorIdeal.isInjective_interp {𝕜 : Type} [RCLike 𝕜] (A : NormedOperatorIdeal 𝕜)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : (A.interp θ hθ0 hθ1).IsInjective := fun _ F T ↦ by
  have heq : linearInterpValueSet A θ ((injEmb F).toContinuousLinearMap.comp T) =
      linearInterpValueSet A θ T := by
    ext v; simp [linearInterpValueSet, IsLinearInterpFactor, (injEmb F).norm_map]
  exact ⟨⟨fun ⟨G, S, hS, hd⟩ ↦ ⟨G, S, hS, fun x ↦ by simpa [(injEmb F).norm_map] using hd x⟩,
    fun ⟨G, S, hS, hd⟩ ↦ ⟨G, S, hS, fun x ↦ by simpa [(injEmb F).norm_map] using hd x⟩⟩,
    by simp [linearInterpNorm, heq]⟩

private lemma linearInterp_tail_bound {𝕜 : Type} [RCLike 𝕜] (A : BanachOperatorIdeal 𝕜) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {E F : BanachSpace 𝕜} {Δ : ℕ → E →L[𝕜] F} {T : E →L[𝕜] F}
    (hT_hasSum : HasSum Δ T) (hOp_sum : Summable (fun n ↦ ‖Δ n‖)) {Gn : ℕ → BanachSpace 𝕜}
    {Sn : ∀ n, E →L[𝕜] Gn n}
    (hSn_fac : ∀ n, IsLinearInterpFactor A.toNormedOperatorIdeal θ (Δ n) (Gn n) (Sn n))
    (hw_sum : Summable (fun n ↦ A.inorm (Sn n) ^ (1 - θ))) (N : ℕ) :
    (A.toNormedOperatorIdeal.interp θ hθ0 hθ1).mem (T - ∑ n ∈ Finset.range N, Δ n) ∧
      (A.toNormedOperatorIdeal.interp θ hθ0 hθ1).inorm (T - ∑ n ∈ Finset.range N, Δ n) ≤
        ∑' k, A.inorm (Sn (k + N)) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  let w : ℕ → ℝ := fun n ↦ A.inorm (Sn n)
  have hw_nonneg (n : ℕ) : 0 ≤ w n := A.inorm_nonneg (hSn_fac n).1
  let R := T - ∑ n ∈ Finset.range N, Δ n
  have hR_hasSum : HasSum (fun k ↦ Δ (k + N)) R :=
    (hasSum_nat_add_iff N).2 (by simpa [R] using hT_hasSum)
  let G := lpSum1 (fun k ↦ Gn (k + N))
  let f : ℕ → E →L[𝕜] G := fun k ↦
    if w (k + N) = 0 then 0
    else (RCLike.ofReal (w (k + N) ^ (-θ)) : 𝕜) •
      ((lpSum1In (fun j ↦ Gn (j + N)) k).toContinuousLinearMap.comp (Sn (k + N)))
  have hf_mem (k : ℕ) : A.mem (f k) := by
    dsimp [f]; split_ifs
    · exact A.zero_mem E G
    · exact A.smul_mem _ (A.compLeft_mem _ (hSn_fac (k + N)).1)
  have hf_le (k : ℕ) : A.inorm (f k) ≤ w (k + N) ^ (1 - θ) := by
    dsimp [f]; split_ifs with hk0
    · simp [hk0, Real.zero_rpow h1θ.ne']
    · have hpos : 0 < w (k + N) := lt_of_le_of_ne (hw_nonneg (k + N)) (Ne.symm hk0)
      rw [A.inorm_smul _ (A.compLeft_mem _ (hSn_fac (k + N)).1), RCLike.norm_ofReal,
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      have hL : A.inorm ((lpSum1In (fun j ↦ Gn (j + N)) k).toContinuousLinearMap.comp
          (Sn (k + N))) ≤ w (k + N) :=
        (A.inorm_compLeft_le _ (hSn_fac (k + N)).1).trans (mul_le_of_le_one_left
          (hw_nonneg (k + N)) (LinearIsometry.norm_toContinuousLinearMap_le _))
      exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by
        conv_lhs => rhs; rw [← Real.rpow_one (w (k + N))]
        rw [← Real.rpow_add hpos]; congr 1; ring)
  have hf_sum : Summable (fun k ↦ A.inorm (f k)) :=
    Summable.of_nonneg_of_le (fun k ↦ A.inorm_nonneg (hf_mem k)) hf_le
      ((summable_nat_add_iff N).2 hw_sum)
  have hf_norm_sum : Summable (fun k ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ A.norm_le_inorm (hf_mem k)) hf_sum
  obtain ⟨S₀, hS₀_mem, hS₀_hasSum, -, hS₀_inorm⟩ := A.exists_hasSum_of_summable f hf_mem hf_sum
  set W : ℝ := ∑' k, w (k + N) ^ (1 - θ)
  have hW_nonneg : 0 ≤ W := tsum_nonneg fun k ↦ Real.rpow_nonneg (hw_nonneg (k + N)) _
  let S : E →L[𝕜] G := (RCLike.ofReal (W ^ (θ / (1 - θ))) : 𝕜) • S₀
  have hS₀_proj (k : ℕ) (x : E) : lpSum1Proj (fun j ↦ Gn (j + N)) k (S₀ x) =
      if w (k + N) = 0 then 0 else (RCLike.ofReal (w (k + N) ^ (-θ)) : 𝕜) • Sn (k + N) x := by
    have hev : Continuous fun U : E →L[𝕜] G ↦ lpSum1Proj (fun j ↦ Gn (j + N)) k (U x) :=
      (lpSum1Proj _ k).continuous.comp (ContinuousLinearMap.apply 𝕜 G x).continuous
    have hproj_sum : HasSum (fun m ↦ lpSum1Proj (fun j ↦ Gn (j + N)) k (f m x))
        (lpSum1Proj (fun j ↦ Gn (j + N)) k (S₀ x)) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · simpa [Function.comp_def, FunLike.coe_sum, Finset.sum_apply, map_sum] using
          (hev.tendsto S₀).comp hS₀_hasSum.tendsto_sum_nat
      · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (hf_norm_sum.mul_right ‖x‖)
        exact ((lpSum1Proj _ k).le_opNorm (f m x)).trans
          ((mul_le_of_le_one_left (norm_nonneg _)
            (norm_lpSum1Proj_le _ k)).trans ((f m).le_opNorm x))
    have hsingle : ∀ m ≠ k, lpSum1Proj (fun j ↦ Gn (j + N)) k (f m x) = 0 := fun m hmk ↦ by
      dsimp [f]; split_ifs
      · exact map_zero _
      · simp [map_smul, lpSum1Proj_in_ne _ (Ne.symm hmk)]
    rw [hproj_sum.unique (hasSum_single k hsingle)]
    dsimp [f]; split_ifs
    · exact map_zero _
    · simp only [smul_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_smul]; rw [lpSum1Proj_in_self]
  have hfac : IsLinearInterpFactor A.toNormedOperatorIdeal θ R G S := by
    refine ⟨A.smul_mem _ hS₀_mem, fun x ↦ ?_⟩
    have hRx_sum : Summable (fun k ↦ ‖Δ (k + N) x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (Δ (k + N)).le_opNorm x)
        (((summable_nat_add_iff N).2 hOp_sum).mul_right ‖x‖)
    have hRx_le : ‖R x‖ ≤ ∑' k, ‖Δ (k + N) x‖ := by
      have hlim : Tendsto (fun M ↦ ‖∑ k ∈ Finset.range M, Δ (k + N) x‖) atTop (𝓝 ‖R x‖) := by
        simpa [Function.comp_def, FunLike.coe_sum, Finset.sum_apply] using
          (((ContinuousLinearMap.apply 𝕜 F x).continuous.tendsto R).comp
            hR_hasSum.tendsto_sum_nat).norm
      exact le_of_tendsto_of_tendsto' hlim hRx_sum.hasSum.tendsto_sum_nat
        fun M ↦ _root_.norm_sum_le _ _
    let a : ℕ → ℝ := fun k ↦ ‖lpSum1Proj (fun j ↦ Gn (j + N)) k (S₀ x)‖
    let b : ℕ → ℝ := fun k ↦ w (k + N) ^ (1 - θ)
    have hterm_le (k : ℕ) : ‖Δ (k + N) x‖ ≤ (a k ^ (1 - θ) * b k ^ θ) * ‖x‖ ^ θ := by
      refine ((hSn_fac (k + N)).2 x).trans_eq (congrArg (· * ‖x‖ ^ θ) ?_)
      dsimp [a, b]; rw [hS₀_proj k x]; split_ifs with hk0
      · have hSn0 : Sn (k + N) = 0 :=
          norm_le_zero_iff.1 (hk0 ▸ A.norm_le_inorm (hSn_fac (k + N)).1)
        simp [hSn0, Real.zero_rpow h1θ.ne']
      · have hpos : 0 < w (k + N) := lt_of_le_of_ne (hw_nonneg (k + N)) (Ne.symm hk0)
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos hpos _),
          Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hpos.le,
          ← Real.rpow_mul hpos.le, mul_right_comm, ← Real.rpow_add hpos,
          show -θ * (1 - θ) + (1 - θ) * θ = 0 by ring, Real.rpow_zero, one_mul]
    obtain ⟨hab_sum, hab_le⟩ := tsum_rpow_mul_rpow_le' (fun _ ↦ norm_nonneg _)
      (fun k ↦ Real.rpow_nonneg (hw_nonneg (k + N)) _)
      (summable_norm_lpSum1Proj _ (S₀ x)) ((summable_nat_add_iff N).2 hw_sum) hθ0 hθ1
    calc ‖R x‖ ≤ ∑' k, ‖Δ (k + N) x‖ := hRx_le
      _ ≤ ∑' k, (a k ^ (1 - θ) * b k ^ θ) * ‖x‖ ^ θ :=
        Summable.tsum_le_tsum hterm_le hRx_sum (hab_sum.mul_right _)
      _ = (∑' k, a k ^ (1 - θ) * b k ^ θ) * ‖x‖ ^ θ := tsum_mul_right
      _ ≤ ((∑' k, a k) ^ (1 - θ) * (∑' k, b k) ^ θ) * ‖x‖ ^ θ :=
        mul_le_mul_of_nonneg_right hab_le (Real.rpow_nonneg (norm_nonneg x) _)
      _ = ‖S x‖ ^ (1 - θ) * ‖x‖ ^ θ := by
        rw [show ∑' k, a k = ‖S₀ x‖ from (norm_lpSum1_eq_tsum _ (S₀ x)).symm,
          show ∑' k, b k = W from rfl,
          show ‖S x‖ = W ^ (θ / (1 - θ)) * ‖S₀ x‖ by
            simp [S, norm_smul, abs_of_nonneg (Real.rpow_nonneg hW_nonneg _)],
          Real.mul_rpow (Real.rpow_nonneg hW_nonneg _) (norm_nonneg _), ← Real.rpow_mul hW_nonneg,
          div_mul_cancel₀ θ h1θ.ne']; ring
  refine ⟨⟨G, S, hfac⟩, (linearInterpNorm_le_of_factor hfac).trans ?_⟩
  rw [A.inorm_smul _ hS₀_mem, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hW_nonneg _)]
  have hS₀_W : A.inorm S₀ ≤ W :=
    hS₀_inorm.trans (Summable.tsum_le_tsum hf_le hf_sum ((summable_nat_add_iff N).2 hw_sum))
  have hWpow_nn : 0 ≤ W ^ (θ / (1 - θ)) := Real.rpow_nonneg hW_nonneg _
  calc (W ^ (θ / (1 - θ)) * A.inorm S₀) ^ (1 - θ) ≤ (W ^ (θ / (1 - θ)) * W) ^ (1 - θ) :=
      Real.rpow_le_rpow (mul_nonneg hWpow_nn (A.inorm_nonneg hS₀_mem))
        (mul_le_mul_of_nonneg_left hS₀_W hWpow_nn) h1θ.le
    _ = W := by
      rcases hW_nonneg.eq_or_lt with h0 | hpos
      · simp [← h0, Real.zero_rpow h1θ.ne']
      · rw [Real.mul_rpow hWpow_nn hpos.le, ← Real.rpow_mul hpos.le,
          div_mul_cancel₀ θ h1θ.ne', ← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

/-- Completeness of Matter's linear interpolative ideal $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$
whenever $[\mathfrak{A}, \mathbf{A}]$ is a Banach operator ideal (Proposition 1,
`main.tex:130-132`). -/
theorem BanachOperatorIdeal.isComplete_interp {𝕜 : Type} [RCLike 𝕜] (A : BanachOperatorIdeal 𝕜)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (A.toNormedOperatorIdeal.interp θ hθ0 hθ1).IsComplete := by
  intro E F u hu hcauchy
  let Aθ := A.toNormedOperatorIdeal.interp θ hθ0 hθ1
  choose idx hidx using fun k : ℕ ↦ hcauchy ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (idx 0) (fun m prev ↦ max (prev + 1) (idx (m + 1))) k
  have hφ_ge (k : ℕ) : idx k ≤ φ k := by
    cases k with | zero => exact le_rfl | succ m => exact le_max_right _ _
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  let Δ : ℕ → E →L[𝕜] F := fun n ↦ match n with | 0 => u (φ 0) | k + 1 => u (φ (k + 1)) - u (φ k)
  have hΔ_mem (n : ℕ) : Aθ.mem (Δ n) := by
    cases n with | zero => exact hu (φ 0) | succ k => exact Aθ.sub_mem (hu (φ (k + 1))) (hu (φ k))
  have hΔ_partial (n : ℕ) : ∑ k ∈ Finset.range (n + 1), Δ k = u (φ n) := by
    induction n with
    | zero => simp [Δ]
    | succ m ih => rw [Finset.sum_range_succ, ih]; simp [Δ]
  have hΔ_sum : Summable (fun n ↦ Aθ.inorm (Δ n)) :=
    (summable_nat_add_iff 1).1 <| Summable.of_nonneg_of_le
      (fun k ↦ Aθ.inorm_nonneg (hΔ_mem (k + 1))) (fun k ↦ by
        have hlt := hidx k (φ (k + 1)) ((hφ_ge k).trans (hφ_mono (Nat.lt_succ_self k)).le)
          (φ k) (hφ_ge k)
        rw [show (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k by ring] at hlt
        exact hlt.le) (summable_geometric_two.mul_left (1 / 4 : ℝ))
  have hOp_sum : Summable (fun n ↦ ‖Δ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ Aθ.norm_le_inorm (hΔ_mem n)) hΔ_sum
  let T : E →L[𝕜] F := ∑' n, Δ n
  have hT_hasSum : HasSum Δ T := hOp_sum.of_norm.hasSum
  choose Gn Sn hSn_fac hSn_lt using fun n ↦ exists_linearInterpFactor_lt (hΔ_mem n)
    (show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) by positivity)
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    convert summable_geometric_two.mul_left (1 / 2 : ℝ) using 1; ext n; ring
  have hw_sum : Summable (fun n ↦ A.inorm (Sn n) ^ (1 - θ)) :=
    Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (A.inorm_nonneg (hSn_fac n).1) _)
      (fun n ↦ (hSn_lt n).le) (hΔ_sum.add hgeom)
  have htail := linearInterp_tail_bound A hθ0 hθ1 hT_hasSum hOp_sum hSn_fac hw_sum
  have hT_mem : Aθ.mem T := by simpa [Aθ] using (htail 0).1
  have hsubseq : Tendsto (fun k ↦ Aθ.inorm (T - u (φ k))) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ Aθ.inorm_nonneg (Aθ.sub_mem hT_mem (hu (φ k))))
      (fun k ↦ by rw [← hΔ_partial k]; exact (htail (k + 1)).2)
      ((tendsto_sum_nat_add (fun n ↦ A.inorm (Sn n) ^ (1 - θ))).comp (tendsto_add_atTop_nat 1))
  refine ⟨T, hT_mem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.1 hsubseq) (ε / 2) (half_pos hε)
  let K := max N₁ K₁
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Aθ.inorm_nonneg (Aθ.sub_mem hT_mem (hu n)))]
  have h1 : Aθ.inorm (T - u (φ K)) < ε / 2 := by
    have hK := hK₁ K (le_max_right N₁ K₁)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Aθ.inorm_nonneg (Aθ.sub_mem hT_mem (hu (φ K))))] at hK
  have h2 : Aθ.inorm (u (φ K) - u n) < ε / 2 :=
    hN₁ (φ K) ((le_max_left N₁ K₁).trans (hφ_mono.id_le K)) n hn
  calc Aθ.inorm (T - u n) = Aθ.inorm ((T - u (φ K)) + (u (φ K) - u n)) := by abel_nf
    _ ≤ Aθ.inorm (T - u (φ K)) + Aθ.inorm (u (φ K) - u n) :=
      Aθ.inorm_add_le (Aθ.sub_mem hT_mem (hu (φ K))) (Aθ.sub_mem (hu (φ K)) (hu n))
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Matter's linear interpolative Banach operator ideal $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$
for a Banach operator ideal $[\mathfrak{A}, \mathbf{A}]$ and $0 \le \theta < 1$
(Proposition 1, `main.tex:130-132`). -/
@[expose]
def BanachOperatorIdeal.interp {𝕜 : Type} [RCLike 𝕜] (A : BanachOperatorIdeal 𝕜) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : BanachOperatorIdeal 𝕜 where
  toNormedOperatorIdeal := A.toNormedOperatorIdeal.interp θ hθ0 hθ1
  isComplete := A.isComplete_interp hθ0 hθ1

/-! #### Completeness counterexample on $[\mathfrak{F}, \|\cdot\|]$ at $\theta = 0$ -/

private abbrev seqL2Lin : RealBanachSpace := RealBanachSpace.of (lp (fun _ : ℕ ↦ ℝ) 2)

private def coordDualLin (k : ℕ) : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun x ↦ by change ‖x k‖ ≤ 1 * ‖x‖; rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero x k

private lemma memℓp_diagHalfTailLin (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k : ℕ ↦ if k < N then 0 else (1 / 2 : ℝ) ^ k * x k) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp2]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((memℓp_gen_iff hp2).1 (lp.memℓp x))
  split_ifs
  · simp only [norm_zero, Real.zero_rpow hp2.ne']; positivity
  · have hc : |(1 / 2 : ℝ) ^ k| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by positivity) (by norm_num)
    exact Real.rpow_le_rpow (norm_nonneg _)
      (by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc) hp2.le

private def diagHalfTailLin (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ if k < N then 0 else (1 / 2 : ℝ) ^ k * x k, memℓp_diagHalfTailLin N x⟩

@[simp] private lemma diagHalfTailLin_apply (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    (diagHalfTailLin N x : ℕ → ℝ) k = if k < N then 0 else (1 / 2 : ℝ) ^ k * x k := rfl

private lemma norm_diagHalfTailLin_le (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖diagHalfTailLin N x‖ ≤ (1 / 2 : ℝ) ^ N * ‖x‖ := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp2 (diagHalfTailLin N x)
  have h2 := lp.norm_rpow_eq_tsum hp2 x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hterm (k : ℕ) : ‖diagHalfTailLin N x k‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 * ‖x k‖ ^ 2 := by
    rw [diagHalfTailLin_apply]; split_ifs with hk
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_of_not_lt hk)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k),
        mul_pow, Real.norm_eq_abs]; gcongr
  have hs1 : Summable fun k ↦ ‖diagHalfTailLin N x k‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff hp2).1 (lp.memℓp (diagHalfTailLin N x))
  have hs2 : Summable fun k ↦ ((1 / 2 : ℝ) ^ N) ^ 2 * ‖x k‖ ^ 2 :=
    ((by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff hp2).1 (lp.memℓp x) :
      Summable fun k ↦ ‖x k‖ ^ 2)).mul_left _
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg x))
  rw [h1]
  exact (Summable.tsum_le_tsum hterm hs1 hs2).trans_eq (by rw [tsum_mul_left, ← h2]; ring)

private def diagHalfCLM : seqL2Lin →L[ℝ] seqL2Lin :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ diagHalfTailLin 0 x
      map_add' := fun x y ↦ by ext k; simp [mul_add]
      map_smul' := fun c x ↦ by ext k; simp; ring }
    1 fun x ↦ by simpa using norm_diagHalfTailLin_le 0 x

private def diagHalfPartialCLM (N : ℕ) : seqL2Lin →L[ℝ] seqL2Lin :=
  ∑ k ∈ Finset.range N,
    (((1 / 2 : ℝ) ^ k) • coordDualLin k).smulRight (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ))

private lemma norm_diagHalfCLM_sub_partial_le (N : ℕ) :
    ‖diagHalfCLM - diagHalfPartialCLM N‖ ≤ (1 / 2 : ℝ) ^ N := by
  refine (diagHalfCLM - diagHalfPartialCLM N).opNorm_le_bound (by positivity) fun x ↦ ?_
  have heq : ((diagHalfCLM - diagHalfPartialCLM N) x : lp (fun _ : ℕ ↦ ℝ) 2) =
      diagHalfTailLin N x := by
    ext k
    have h1 : (diagHalfCLM x : lp (fun _ : ℕ ↦ ℝ) 2) k = (1 / 2 : ℝ) ^ k * (x : lp _ 2) k := by
      change (diagHalfTailLin 0 x : ℕ → ℝ) k = _; simp
    have h2 : (diagHalfPartialCLM N x : lp (fun _ : ℕ ↦ ℝ) 2) k =
        if k < N then (1 / 2 : ℝ) ^ k * (x : lp _ 2) k else 0 := by
      dsimp [diagHalfPartialCLM]
      rw [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum, Finset.sum_apply]
      have hterm : ∀ i ∈ Finset.range N,
          (((((1 / 2 : ℝ) ^ i) • coordDualLin i).smulRight
            (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) x : lp _ 2)) k =
            if i = k then (1 / 2 : ℝ) ^ k * (x : lp _ 2) k else 0 := fun i _ ↦ by
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
          lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single]
        rcases eq_or_ne i k with rfl | hik
        · have hc : coordDualLin i x = (x : lp _ 2) i := rfl; rw [hc]; simp
        · simp [hik, Ne.symm hik]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) k]; simp
    change (diagHalfCLM x : lp _ 2) k - (diagHalfPartialCLM N x : lp _ 2) k = _
    rw [diagHalfTailLin_apply, h1, h2]; split_ifs <;> ring
  change ‖((diagHalfCLM - diagHalfPartialCLM N) x : lp _ 2)‖ ≤ _
  rw [heq]; exact norm_diagHalfTailLin_le N x

private lemma not_mem_finiteRankLinearIdeal_interp_zero_diagHalfCLM :
    ¬ ((finiteRankLinearIdeal ℝ).withOpNorm.interp 0 le_rfl zero_lt_one).mem diagHalfCLM := by
  rintro ⟨G, S, ⟨m, a, e, rfl⟩, hdom⟩
  let emb : (Fin (m + 1) → ℝ) →ₗ[ℝ] seqL2Lin :=
    { toFun := fun c ↦ ∑ i : Fin (m + 1), c i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  let Φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun c j ↦ a j (emb c)
      map_add' := fun _ _ ↦ by ext j; simp [map_add]
      map_smul' := fun _ _ ↦ by ext j; simp [map_smul] }
  have hnot : ¬ ∀ c : Fin (m + 1) → ℝ, Φ c = 0 → c = 0 := fun h0 ↦ by
    have hinj : Function.Injective Φ := fun c₁ c₂ h ↦
      sub_eq_zero.1 (h0 _ (by rw [map_sub, h, sub_self]))
    have hle := LinearMap.finrank_le_finrank_of_injective hinj; simp at hle
  obtain ⟨c, hc_imp⟩ := Classical.not_forall.1 hnot
  obtain ⟨hΦc, hc_ne⟩ := Classical.not_imp.1 hc_imp
  have hS0 : (∑ j : Fin m, (a j).smulRight (e j)) (emb c) = 0 := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show a j (emb c) = 0 from congrFun hΦc j]
  have hdiag0 : diagHalfCLM (emb c) = 0 := norm_le_zero_iff.1 <| by
    simpa [hS0] using hdom (emb c)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hc_ne
  have hcoord : (diagHalfCLM (emb c) : lp (fun _ : ℕ ↦ ℝ) 2) i₀.1 =
      (1 / 2 : ℝ) ^ i₀.1 * c i₀ := by
    have h1 : (diagHalfCLM (emb c) : lp _ 2) i₀.1 =
        (1 / 2 : ℝ) ^ i₀.1 * (emb c : lp _ 2) i₀.1 := by
      change (diagHalfTailLin 0 (emb c) : ℕ → ℝ) i₀.1 = _; simp
    rw [h1]; congr 1; dsimp [emb]; rw [lp.coeFn_sum, Finset.sum_apply]
    have hterm (i : Fin (m + 1)) :
        (c i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ) : lp _ 2) i₀.1 =
          if i = i₀ then c i₀ else 0 := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
      rcases eq_or_ne i i₀ with rfl | hii₀
      · simp
      · simp [Pi.single_eq_of_ne (fun h ↦ hii₀ (Fin.ext h.symm)), hii₀]
    simp [hterm]
  rw [hdiag0, lp.coeFn_zero, Pi.zero_apply] at hcoord
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hi₀ hcoord.symm

/-- For the incomplete finite-rank normed operator ideal $[\mathfrak{F}, \|\cdot\|]$, Matter's
linear interpolative ideal $[\mathfrak{F}_0, \|\cdot\|_0]$ at $\theta = 0$ is not complete,
showing that completeness of $[\mathfrak{A}_\theta, \mathbf{A}_\theta]$ requires completeness of
the base normed operator ideal $[\mathfrak{A}, \mathbf{A}]$ (Proposition 1,
`main.tex:130-132`). -/
theorem not_isComplete_finiteRankLinearIdeal_interp_zero :
    ¬ ((finiteRankLinearIdeal ℝ).withOpNorm.interp 0 le_rfl zero_lt_one).IsComplete := by
  intro hcomp
  let A₀ := (finiteRankLinearIdeal ℝ).withOpNorm.interp 0 le_rfl zero_lt_one
  have hu_fin (n : ℕ) : (finiteRankLinearIdeal ℝ).mem (diagHalfPartialCLM n) :=
    (finiteRankLinearIdeal ℝ).sum_mem _ fun _ _ ↦ (finiteRankLinearIdeal ℝ).rankOne_mem _ _
  have hu_mem (n : ℕ) : A₀.mem (diagHalfPartialCLM n) :=
    ⟨seqL2Lin, diagHalfPartialCLM n, hu_fin n, fun x ↦ by simp⟩
  have hlim_half : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      A₀.inorm (diagHalfPartialCLM m - diagHalfPartialCLM n) < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim_half) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hpow {k : ℕ} (hk : N ≤ k) : (1 / 2 : ℝ) ^ k < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)] using
        hN k hk
    have hin : A₀.inorm (diagHalfPartialCLM m - diagHalfPartialCLM n) ≤
        ‖diagHalfPartialCLM m - diagHalfPartialCLM n‖ := by
      simpa [A₀] using linearInterpNorm_le_of_factor (⟨(finiteRankLinearIdeal ℝ).sub_mem (hu_fin m)
        (hu_fin n), fun _ ↦ by simp⟩ :
        IsLinearInterpFactor (finiteRankLinearIdeal ℝ).withOpNorm 0 _ _ _)
    calc A₀.inorm (diagHalfPartialCLM m - diagHalfPartialCLM n)
          ≤ ‖(diagHalfCLM - diagHalfPartialCLM n) - (diagHalfCLM - diagHalfPartialCLM m)‖ := by
            refine hin.trans_eq (congrArg norm ?_); abel
      _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ m := (norm_sub_le _ _).trans
          (add_le_add (norm_diagHalfCLM_sub_partial_le n) (norm_diagHalfCLM_sub_partial_le m))
      _ < ε / 2 + ε / 2 := add_lt_add (hpow hn) (hpow hm)
      _ = ε := add_halves ε
  obtain ⟨T, hT_mem, hT_lim⟩ := hcomp seqL2Lin seqL2Lin diagHalfPartialCLM hu_mem hcauchy
  have hT_op : Tendsto diagHalfPartialCLM atTop (𝓝 T) := Metric.tendsto_atTop.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hT_lim) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
    have h := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (A₀.inorm_nonneg (A₀.sub_mem hT_mem (hu_mem n)))] at h
    exact (A₀.norm_le_inorm (A₀.sub_mem hT_mem (hu_mem n))).trans_lt h
  have hdiag_op : Tendsto diagHalfPartialCLM atTop (𝓝 diagHalfCLM) :=
    Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim_half) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, norm_sub_rev]
      exact (norm_diagHalfCLM_sub_partial_le n).trans_lt <| by
        simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)] using
          hN n hn
  exact not_mem_finiteRankLinearIdeal_interp_zero_diagHalfCLM
    (tendsto_nhds_unique hT_op hdiag_op ▸ hT_mem)

/-! ### 3. Linear $p$-summing Banach ideal and Matter's fundamental theorem for $(\Pi_p)_\theta$ -/

private lemma opNorm_le_toReal_summingENorm {𝕜 : Type} [RCLike 𝕜] {E F : BanachSpace 𝕜}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[𝕜] F} (hT : T.summingENorm p ≠ ∞) :
    ‖T‖ ≤ (T.summingENorm p).toReal := by
  simpa [toReal_eNorm] using ENNReal.toReal_mono hT (T.enorm_le_summingENorm (p := p))

/-- The Banach linear operator ideal $[\Pi_p, \pi_p]$ of absolutely $p$-summing operators over `𝕜`
for $1 \le p \le \infty$ (Eq. (2) `main.tex:107-111`). -/
@[expose]
def pSummingLinearIdeal (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BanachOperatorIdeal 𝕜 where
  memSet := {T | T.summingENorm p ≠ ∞}
  rankOne_mem a e := by
    change (a.smulRight e).summingENorm p ≠ ∞
    rw [ContinuousLinearMap.summingENorm_smulRight]
    exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
  add_mem hS hT := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hS, hT⟩)
    (ContinuousLinearMap.summingENorm_add_le _ _)
  comp_mem B T A hT := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT) eNorm_ne_top)
    (ContinuousLinearMap.summingENorm_comp_comp_le B T A)
  inorm T := (T.summingENorm p).toReal
  inorm_nonneg _ := ENNReal.toReal_nonneg
  inorm_rankOne a e := by
    rw [ContinuousLinearMap.summingENorm_smulRight, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]
  inorm_add_le hS hT := by
    simpa [ENNReal.toReal_add hS hT] using ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS, hT⟩)
      (ContinuousLinearMap.summingENorm_add_le (p := p) _ _)
  inorm_comp_le B T A hT := by
    simpa [ENNReal.toReal_mul, toReal_eNorm] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hT) eNorm_ne_top)
      (ContinuousLinearMap.summingENorm_comp_comp_le (p := p) B T A)
  isComplete := fun E F u hu hcauchy ↦ by
    have hsub_ne (m n : ℕ) : (u m - u n).summingENorm p ≠ ∞ := by
      rw [sub_eq_add_neg]
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hu m, ?_⟩)
        (ContinuousLinearMap.summingENorm_add_le _ _)
      rw [ContinuousLinearMap.summingENorm_neg]; exact hu n
    have hcs : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun m hm n hn ↦ (dist_eq_norm _ _).trans_lt
        ((opNorm_le_toReal_summingENorm (hsub_ne m n)).trans_lt (hN m hm n hn))⟩
    obtain ⟨T, hT_lim⟩ := cauchySeq_tendsto_of_complete hcs
    have hdiff_le : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, (T - u n).summingENorm p ≤ ENNReal.ofReal ε := by
      intro ε hε; obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun n hn ↦ (ContinuousLinearMap.summingENorm_le_ofReal_iff hε.le).2 fun m x ↦ ?_⟩
      have hcont : Continuous fun S : E →L[𝕜] F ↦ ‖WithLp.toLp p (fun i : Fin m ↦ S (x i))‖ :=
        (((PiLp.continuousLinearEquiv p 𝕜 (fun _ : Fin m ↦ (F : Type))).symm.continuous.comp
          (continuous_pi fun i ↦ (ContinuousLinearMap.apply 𝕜 F (x i)).continuous))).norm
      refine le_of_tendsto ((hcont.tendsto (T - u n)).comp (hT_lim.sub_const (u n)))
        (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)
      exact ((u k - u n).norm_toLp_le_toReal_summingENorm_mul (hsub_ne k n) x).trans
        (mul_le_mul_of_nonneg_right (hN k hk n hn).le (apply_nonneg _ _))
    obtain ⟨N₀, hN₀⟩ := hdiff_le 1 one_pos
    have hT_mem : T.summingENorm p ≠ ∞ := by
      rw [show T = (T - u N₀) + u N₀ by abel]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN₀ N₀ le_rfl), hu N₀⟩)
        (ContinuousLinearMap.summingENorm_add_le _ _)
    refine ⟨T, hT_mem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hdiff_le (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
    rw [ENNReal.toReal_ofReal (half_pos hε).le] at hle
    exact hle.trans_lt (half_lt_self hε)

@[simp] theorem pSummingLinearIdeal_mem_iff {𝕜 : Type} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    (pSummingLinearIdeal 𝕜 p).mem T ↔ T.summingENorm p ≠ ∞ := Iff.rfl

@[simp] theorem pSummingLinearIdeal_inorm {𝕜 : Type} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    (pSummingLinearIdeal 𝕜 p).inorm T = (T.summingENorm p).toReal := rfl

private lemma continuousMap_integrable' {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (h : C(K, ℝ)) :
    Integrable h μ :=
  Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖ (ae_of_all _ h.norm_coe_le_norm)

/-- Continuous dual-ball integrand $\varphi \mapsto (\|\varphi(x)\|^{1-\theta} \|x\|^\theta)^q$ for
$q = p / (1 - \theta)$. -/
@[expose]
def evalDualDeltaRpowL {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (x : E) {p θ : ℝ} (hp : 0 ≤ p)
    (hθ : θ ≤ 1) : C(DualUnitBall E, ℝ) where
  toFun φ := (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ))
  continuous_toFun :=
    (((evalDualRpow x (sub_nonneg.2 hθ)).continuous).mul continuous_const).rpow_const
      fun _ ↦ Or.inr (div_nonneg hp (sub_nonneg.2 hθ))

@[simp] theorem evalDualDeltaRpowL_apply {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} (x : E)
    {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1) (φ : DualUnitBall E) :
    evalDualDeltaRpowL x hp hθ φ = (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) := rfl

theorem linearDeltaNorm_smul {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 0 < p) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {E : BanachSpace 𝕜} {m : ℕ} (c : 𝕜) (x : Fin m → E) :
    linearDeltaNorm p θ (fun j ↦ c • x j) = ‖c‖ * linearDeltaNorm p θ x := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hterm (ξ : DualUnitBall E) :
      (∑ j : Fin m, (‖ξ (c • x j)‖ ^ (1 - θ) * ‖c • x j‖ ^ θ) ^ (p / (1 - θ))) ^
        ((1 - θ) / p) =
      ‖c‖ * (∑ j : Fin m, (‖ξ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ (p / (1 - θ))) ^
        ((1 - θ) / p) := by
    have hsum : ∑ j : Fin m, (‖ξ (c • x j)‖ ^ (1 - θ) * ‖c • x j‖ ^ θ) ^ (p / (1 - θ)) =
        ‖c‖ ^ (p / (1 - θ)) *
          ∑ j : Fin m, (‖ξ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ (p / (1 - θ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ξ.map_smul, norm_mul, norm_smul,
        Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
        Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
        mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (norm_nonneg c) h1θ.le hθ0,
        sub_add_cancel, Real.rpow_one, Real.mul_rpow (norm_nonneg c) (by positivity)]
    rw [hsum, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
      ← Real.rpow_mul (norm_nonneg c), show (p / (1 - θ)) * ((1 - θ) / p) = 1 by field_simp,
      Real.rpow_one]
  refine le_antisymm ((linearDeltaNorm_le_iff hp.le hθ1.le _).2 fun ξ ↦ (hterm ξ).le.trans
    (mul_le_mul_of_nonneg_left (le_linearDeltaNorm hp.le hθ1.le x ξ) (norm_nonneg c))) ?_
  obtain ⟨ξ₀, hξ₀⟩ := exists_attaining_linearDeltaNorm hp.le hθ1.le x
  rw [hξ₀, ← hterm ξ₀]; exact le_linearDeltaNorm hp.le hθ1.le (fun j ↦ c • x j) ξ₀

/-- Constant-level equivalence between Matter's measure domination and the $\delta_{p,\theta}$
sequence inequality for a bounded linear operator `T : E →L[𝕜] F` ($1 \le p < \infty$,
$0 \le \theta < 1$, $C \ge 0$, Theorem 1 `main.tex:137-147`). -/
theorem linearPThetaSumming_seq_iff_measure {𝕜 : Type} [RCLike 𝕜] {p θ C : ℝ} (hp : 1 ≤ p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C) {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    (∀ (m : ℕ) (x : Fin m → E),
      (∑ j : Fin m, ‖T (x j)‖ ^ (p / (1 - θ))) ^ ((1 - θ) / p) ≤ C * linearDeltaNorm p θ x) ↔
      ∃ μ : Measure (DualUnitBall E), IsProbabilityMeasure μ ∧
        ∀ x : E, ‖T x‖ ≤ C *
          (∫ φ : DualUnitBall E, (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^
            ((1 - θ) / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set q := p / (1 - θ); have hq : 0 < q := div_pos hp0 h1θ
  have hq_inv : 1 / q = (1 - θ) / p := one_div_div p (1 - θ)
  constructor
  · intro hT
    have hsep : ∀ (w : E →₀ ℝ), (∀ x, 0 ≤ w x) → ∀ {δ : ℝ}, 0 < δ →
        ∃ φ : DualUnitBall E, ∑ x ∈ w.support, w x *
          (‖T x‖ ^ q - C ^ q * (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ q) < δ := by
      intro w hw δ hδ; by_contra! hge
      set s := w.support; set m := Fintype.card s; let e := Fintype.equivFin s
      let x : Fin m → E := fun j ↦
        (RCLike.ofReal (w (e.symm j).1 ^ ((1 - θ) / p)) : 𝕜) • (e.symm j).1
      set A := ∑ u ∈ s, w u * ‖T u‖ ^ q
      have hge' (φ : DualUnitBall E) :
          C ^ q * ∑ u ∈ s, w u * (‖φ u‖ ^ (1 - θ) * ‖u‖ ^ θ) ^ q ≤ A - δ := by
        have hf := hge φ; simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at hf ⊢
        simp only [mul_left_comm (C ^ q)]; linarith
      have hAδ : 0 ≤ A - δ := (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u) (by positivity))).trans (hge' 0)
      have hw_pow (u : E) : (w u ^ ((1 - θ) / p)) ^ q = w u := by
        rw [← Real.rpow_mul (hw u), show ((1 - θ) / p) * q = 1 by dsimp [q]; field_simp,
          Real.rpow_one]
      have hLHS : (∑ j : Fin m, ‖T (x j)‖ ^ q) ^ ((1 - θ) / p) = A ^ ((1 - θ) / p) := by
        congr 1
        calc ∑ j : Fin m, ‖T (x j)‖ ^ q
            = ∑ j : Fin m, w (e.symm j).1 * ‖T (e.symm j).1‖ ^ q :=
              Finset.sum_congr rfl fun j _ ↦ by
                dsimp [x]; rw [map_smul, norm_smul, RCLike.norm_ofReal,
                  abs_of_nonneg (Real.rpow_nonneg (hw _) _),
                  Real.mul_rpow (Real.rpow_nonneg (hw _) _) (norm_nonneg _), hw_pow]
          _ = ∑ u : s, w u.1 * ‖T u.1‖ ^ q :=
            Equiv.sum_comp e.symm fun u : s ↦ w u.1 * ‖T u.1‖ ^ q
          _ = A := Finset.sum_coe_sort s fun u ↦ w u * ‖T u‖ ^ q
      have hRHS : linearDeltaNorm p θ (fun j ↦ (RCLike.ofReal C : 𝕜) • x j) ≤
          (A - δ) ^ ((1 - θ) / p) := by
        rw [linearDeltaNorm_le_iff hp0.le hθ1.le]; intro φ
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (div_pos h1θ hp0).le
        calc ∑ j : Fin m,
              (‖φ ((RCLike.ofReal C : 𝕜) • x j)‖ ^ (1 - θ) *
                ‖(RCLike.ofReal C : 𝕜) • x j‖ ^ θ) ^ q
            = C ^ q * ∑ j : Fin m, w (e.symm j).1 *
                (‖φ (e.symm j).1‖ ^ (1 - θ) * ‖(e.symm j).1‖ ^ θ) ^ q := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hscalar : (RCLike.ofReal C : 𝕜) • x j =
                  (RCLike.ofReal (C * w (e.symm j).1 ^ ((1 - θ) / p)) : 𝕜) • (e.symm j).1 := by
                dsimp [x]; rw [smul_smul, ← RCLike.ofReal_mul]
              have hsc0 : 0 ≤ C * w (e.symm j).1 ^ ((1 - θ) / p) :=
                mul_nonneg hC (Real.rpow_nonneg (hw _) _)
              rw [hscalar, φ.map_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hsc0, norm_smul,
                RCLike.norm_ofReal, abs_of_nonneg hsc0, Real.mul_rpow hsc0 (norm_nonneg _),
                Real.mul_rpow hsc0 (norm_nonneg _), mul_mul_mul_comm,
                ← Real.rpow_add_of_nonneg hsc0 h1θ.le hθ0, sub_add_cancel, Real.rpow_one,
                Real.mul_rpow hsc0 (by positivity), Real.mul_rpow hC (Real.rpow_nonneg (hw _) _),
                hw_pow, mul_assoc]
          _ = C ^ q * ∑ u : s, w u.1 * (‖φ u.1‖ ^ (1 - θ) * ‖u.1‖ ^ θ) ^ q :=
            congrArg (C ^ q * ·) (Equiv.sum_comp e.symm fun u : s ↦
              w u.1 * (‖φ u.1‖ ^ (1 - θ) * ‖u.1‖ ^ θ) ^ q)
          _ = C ^ q * ∑ u ∈ s, w u * (‖φ u‖ ^ (1 - θ) * ‖u‖ ^ θ) ^ q := by
            rw [Finset.sum_coe_sort s fun u ↦ w u * (‖φ u‖ ^ (1 - θ) * ‖u‖ ^ θ) ^ q]
          _ ≤ A - δ := hge' φ
      have hmain : A ^ ((1 - θ) / p) ≤ (A - δ) ^ ((1 - θ) / p) := by
        rw [← hLHS]; refine (hT m x).trans ?_
        rw [← abs_of_nonneg hC, ← RCLike.norm_ofReal (K := 𝕜) C,
          ← linearDeltaNorm_smul hp0 hθ0 hθ1 (RCLike.ofReal C : 𝕜) x]
        exact hRHS
      rw [Real.rpow_le_rpow_iff (hAδ.trans (by linarith)) hAδ (div_pos h1θ hp0)] at hmain
      linarith
    let g : E → C(DualUnitBall E, ℝ) := fun x ↦
      ‖T x‖ ^ q • 1 - C ^ q • evalDualDeltaRpowL x hp0.le hθ1.le
    let Φ : (E →₀ ℝ) →ₗ[ℝ] C(DualUnitBall E, ℝ) := Finsupp.linearCombination ℝ g
    have hΦ (w : E →₀ ℝ) (φ : DualUnitBall E) : Φ w φ = ∑ x ∈ w.support,
        w x * (‖T x‖ ^ q - C ^ q * (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ q) := by
      simp only [Φ, g, q, Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, ContinuousMap.coe_sub, ContinuousMap.coe_one, Finset.sum_apply,
        Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one, evalDualDeltaRpowL_apply]
    have hdisj :
        Disjoint {h : C(DualUnitBall E, ℝ) | ∃ δ > 0, ∀ φ, δ ≤ h φ} (Φ '' Set.Ici 0) := by
      rw [Set.disjoint_left]; rintro h ⟨δ, hδ, hhδ⟩ ⟨w, hw, rfl⟩
      obtain ⟨φ, hφ⟩ := hsep w (Finsupp.le_def.1 hw) hδ
      exact (hhδ φ).not_gt (hΦ w φ ▸ hφ)
    obtain ⟨L, u, hLP, hLQ⟩ := geometric_hahn_banach_open ContinuousMap.convex_uniformlyPositive
      ContinuousMap.isOpen_uniformlyPositive ((convex_Ici 0).linear_image Φ) hdisj
    have hu : u ≤ 0 := (hLQ 0 ⟨0, Set.self_mem_Ici, map_zero Φ⟩).trans_eq (map_zero L)
    have hL1 : L 1 < 0 := (hLP 1 ⟨1, one_pos, fun _ ↦ le_rfl⟩).trans_le hu
    have hLpos : ∀ h, 0 ≤ h → L h ≤ 0 :=
      fun h hh ↦ L.toLinearMap.apply_nonpos_of_forall_uniformlyPositive_lt hLP hh
    obtain ⟨μ, hμ, _, hμL⟩ := (-L.toLinearMap).exists_isProbabilityMeasure_integral_eq_div
      (neg_pos.2 hL1) fun h hh ↦ neg_nonneg.2 (hLpos h hh)
    refine ⟨μ, hμ, fun x ↦ ?_⟩
    have hgx := LinearMap.apply_nonneg_of_forall_le (L.toLinearMap ∘ₗ Φ)
      (fun w hw ↦ hLQ _ ⟨w, hw, rfl⟩) (w := Finsupp.single x 1)
      (Finsupp.single_nonneg.2 zero_le_one)
    have hLx : C ^ q * L (evalDualDeltaRpowL x hp0.le hθ1.le) ≤ ‖T x‖ ^ q * L 1 := by
      have hgx' : 0 ≤ L (g x) := by simpa [Φ] using hgx
      simpa [g, sub_nonneg] using hgx'
    have hI : ∫ φ : DualUnitBall E, (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ q ∂μ =
        L (evalDualDeltaRpowL x hp0.le hθ1.le) / L 1 := by
      simpa [neg_div_neg_eq] using hμL (evalDualDeltaRpowL x hp0.le hθ1.le)
    rw [← hq_inv, Real.le_mul_rpow_one_div_iff (norm_nonneg _) hC
      (integral_nonneg fun _ ↦ by positivity) hq, hI, mul_div_assoc', le_div_iff_of_neg hL1]
    exact hLx
  · rintro ⟨μ, hμ, hT⟩ m x
    set W := linearDeltaNorm p θ x; have hW : 0 ≤ W := linearDeltaNorm_nonneg p θ x
    have hint (j : Fin m) :
        Integrable (fun φ : DualUnitBall E ↦ (‖φ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ q) μ :=
      continuousMap_integrable' μ (evalDualDeltaRpowL (x j) hp0.le hθ1.le)
    have hsum : ∑ j : Fin m, ‖T (x j)‖ ^ q ≤ (C * W) ^ q :=
      calc ∑ j : Fin m, ‖T (x j)‖ ^ q
          ≤ ∑ j : Fin m, C ^ q * ∫ φ : DualUnitBall E,
              (‖φ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ q ∂μ :=
            Finset.sum_le_sum fun j _ ↦ (Real.le_mul_rpow_one_div_iff (norm_nonneg _) hC
              (integral_nonneg fun _ ↦ by positivity) hq).1 (hq_inv ▸ hT (x j))
        _ = C ^ q * ∫ φ : DualUnitBall E,
              ∑ j : Fin m, (‖φ (x j)‖ ^ (1 - θ) * ‖x j‖ ^ θ) ^ q ∂μ := by
          rw [← Finset.mul_sum, integral_finsetSum Finset.univ fun j _ ↦ hint j]
        _ ≤ C ^ q * ∫ _ : DualUnitBall E, W ^ q ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono
            (integrable_finsetSum Finset.univ fun j _ ↦ hint j) (integrable_const _) fun φ ↦ by
              have hf := le_linearDeltaNorm hp0.le hθ1.le x φ
              rwa [← hq_inv, one_div, Real.rpow_inv_le_iff_of_pos
                (Finset.sum_nonneg fun _ _ ↦ by positivity) hW hq] at hf) (by positivity)
        _ = (C * W) ^ q := by simp [Real.mul_rpow hC hW]
    rw [← hq_inv, one_div, Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hC hW) hq]
    exact hsum

/-- Factoring $\|x\|^\theta$ out of the dual-ball integral in Matter's $(p, \theta)$-summing
domination formula. -/
theorem integral_evalDualDeltaRpow_eq {𝕜 : Type} [RCLike 𝕜] {E : BanachSpace 𝕜} {p θ : ℝ}
    (hp : 1 ≤ p) (hθ1 : θ < 1) (μ : Measure (DualUnitBall E)) (x : E) :
    (∫ φ : DualUnitBall E, (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^ ((1 - θ) / p) =
      (∫ φ : DualUnitBall E, ‖φ x‖ ^ p ∂μ) ^ ((1 - θ) / p) * ‖x‖ ^ θ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfun : (fun φ : DualUnitBall E ↦ (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ))) =
      fun φ : DualUnitBall E ↦ (‖x‖ ^ θ) ^ (p / (1 - θ)) * ‖φ x‖ ^ p := by
    ext φ; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ p h1θ.ne', mul_comm]
  rw [hfun, integral_const_mul,
    Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (Real.rpow_nonneg (norm_nonneg x) _),
    show (p / (1 - θ)) * ((1 - θ) / p) = 1 by field_simp, Real.rpow_one, mul_comm]

private lemma pThetaSumming_measure_of_factor {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 1 ≤ p)
    (hθ1 : θ < 1) {E F G : BanachSpace 𝕜} {T : E →L[𝕜] F} {S : E →L[𝕜] G}
    (hf : IsLinearInterpFactor (pSummingLinearIdeal 𝕜 (expOfReal p)).toNormedOperatorIdeal
      θ T G S) :
    ∃ μ : Measure (DualUnitBall E), IsProbabilityMeasure μ ∧
      ∀ x : E, ‖T x‖ ≤ (S.summingENorm (expOfReal p)).toReal ^ (1 - θ) *
        (∫ φ : DualUnitBall E, (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^
          ((1 - θ) / p) := by
  obtain ⟨μ, hμ, _, hSμ⟩ :=
    exists_dualUnitBall_measure_of_summingENorm_ne_top (expOfReal_ne_top p) hf.1
  refine ⟨μ, hμ, fun x ↦ ?_⟩
  rw [integral_evalDualDeltaRpow_eq hp hθ1 μ x, ← mul_assoc]
  have hSx := hSμ x; rw [toReal_expOfReal hp] at hSx
  exact (hf.2 x).trans <| (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) hSx (sub_pos.2 hθ1).le) (by positivity)).trans_eq <| by
      rw [Real.mul_rpow ENNReal.toReal_nonneg (by positivity),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_eq_div]

private lemma pThetaSumming_factor_of_measure {𝕜 : Type} [RCLike 𝕜] {p θ C : ℝ} (hp : 1 ≤ p)
    (hθ1 : θ < 1) (hC : 0 ≤ C) {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (μ : Measure (DualUnitBall E)) [IsProbabilityMeasure μ]
    (hdom : ∀ x : E, ‖T x‖ ≤ C *
      (∫ φ : DualUnitBall E, (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^ ((1 - θ) / p)) :
    let pE := expOfReal p
    let S : E →L[𝕜] BanachSpace.of 𝕜 (Lp 𝕜 pE μ) :=
      (RCLike.ofReal (C ^ (1 / (1 - θ))) : 𝕜) • evalDualLp E pE μ
    IsLinearInterpFactor (pSummingLinearIdeal 𝕜 pE).toNormedOperatorIdeal θ T
      (BanachSpace.of 𝕜 (Lp 𝕜 pE μ)) S ∧ (S.summingENorm pE).toReal ^ (1 - θ) ≤ C := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; set pE := expOfReal p
  let S : E →L[𝕜] BanachSpace.of 𝕜 (Lp 𝕜 pE μ) :=
    (RCLike.ofReal (C ^ (1 / (1 - θ))) : 𝕜) • evalDualLp E pE μ
  have hS_le : S.summingENorm pE ≤ ENNReal.ofReal (C ^ (1 / (1 - θ))) := by
    dsimp [S]; rw [ContinuousLinearMap.summingENorm_smul, ← ofReal_norm, RCLike.norm_ofReal,
      abs_of_nonneg (Real.rpow_nonneg hC _)]
    exact (mul_le_mul_right (summingENorm_evalDualLp_le_one E pE μ) _).trans_eq (mul_one _)
  have hS_inorm : (S.summingENorm pE).toReal ≤ C ^ (1 / (1 - θ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_le
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hC _)] at h
  refine ⟨⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS_le, fun x ↦ ?_⟩,
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hS_inorm h1θ.le).trans_eq
      (by rw [← Real.rpow_mul hC, one_div_mul_cancel h1θ.ne', Real.rpow_one])⟩
  have hx := hdom x; rw [integral_evalDualDeltaRpow_eq hp hθ1 μ x] at hx
  refine hx.trans_eq ?_
  rw [show ‖S x‖ = C ^ (1 / (1 - θ)) * (∫ φ : DualUnitBall E, ‖φ x‖ ^ p ∂μ) ^ (1 / p) by
    dsimp [S]; rw [smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hC _),
      norm_evalDualLp_apply (expOfReal_ne_top p) μ x, toReal_expOfReal hp],
    Real.mul_rpow (Real.rpow_nonneg hC _) (by positivity), ← Real.rpow_mul hC,
    one_div_mul_cancel h1θ.ne', Real.rpow_one,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_eq_div, mul_assoc]

/-- **Matter's fundamental theorem for linear $(p, \theta)$-summing operators** (Theorem 1,
`main.tex:137-147`, $1 \le p < \infty$, $0 \le \theta < 1$): equivalence of membership in
$(\Pi_p)_\theta(E, F)$, probability-measure domination on $B_{E^*}$, and the
$\delta_{p,\theta}$ finite-sequence inequality. -/
theorem linearPThetaSumming_iff {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 1 ≤ p) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {E F : BanachSpace 𝕜} (T : E →L[𝕜] F) :
    List.TFAE
      [ ((pSummingLinearIdeal 𝕜 (expOfReal p)).interp θ hθ0 hθ1).mem T,
        ∃ C ≥ 0, ∃ μ : Measure (DualUnitBall E), IsProbabilityMeasure μ ∧
          ∀ x : E, ‖T x‖ ≤ C *
            (∫ φ : DualUnitBall E, (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^
              ((1 - θ) / p),
        ∃ C ≥ 0, ∀ (m : ℕ) (x : Fin m → E),
          (∑ j : Fin m, ‖T (x j)‖ ^ (p / (1 - θ))) ^ ((1 - θ) / p) ≤
            C * linearDeltaNorm p θ x ] := by
  tfae_have 1 → 2 := fun ⟨G, S, hf⟩ ↦
    ⟨_, Real.rpow_nonneg ENNReal.toReal_nonneg _, pThetaSumming_measure_of_factor hp hθ1 hf⟩
  tfae_have 2 → 3 := fun ⟨C, hC, hmeas⟩ ↦
    ⟨C, hC, (linearPThetaSumming_seq_iff_measure hp hθ0 hθ1 hC T).2 hmeas⟩
  tfae_have 3 → 2 := fun ⟨C, hC, hseq⟩ ↦
    ⟨C, hC, (linearPThetaSumming_seq_iff_measure hp hθ0 hθ1 hC T).1 hseq⟩
  tfae_have 2 → 1 := fun ⟨C, hC, μ, _, hdom⟩ ↦
    let ⟨hfac, _⟩ := pThetaSumming_factor_of_measure hp hθ1 hC μ hdom; ⟨_, _, hfac⟩
  tfae_finish

/-- Exact norm equality between $(\pi_p)_\theta(T)$ and the infimum of Matter's probability-measure
domination constants (Theorem 1, `main.tex:146`). -/
theorem linearPThetaSumming_norm_eq_sInf_measure {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 1 ≤ p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (hT : ((pSummingLinearIdeal 𝕜 (expOfReal p)).interp θ hθ0 hθ1).mem T) :
    ((pSummingLinearIdeal 𝕜 (expOfReal p)).interp θ hθ0 hθ1).inorm T =
      sInf {C : ℝ | 0 ≤ C ∧ ∃ μ : Measure (DualUnitBall E), IsProbabilityMeasure μ ∧
        ∀ x : E, ‖T x‖ ≤ C *
          (∫ φ : DualUnitBall E, (‖φ x‖ ^ (1 - θ) * ‖x‖ ^ θ) ^ (p / (1 - θ)) ∂μ) ^
            ((1 - θ) / p)} := by
  obtain ⟨C₀, hC₀, hmeas₀⟩ := ((linearPThetaSumming_iff hp hθ0 hθ1 T).out 1 2).1 hT
  refine le_antisymm (le_csInf ⟨C₀, hC₀, hmeas₀⟩ ?_) ((le_linearInterpNorm_iff hT).2 fun _ _ hf ↦
    csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨Real.rpow_nonneg ENNReal.toReal_nonneg _,
      pThetaSumming_measure_of_factor hp hθ1 hf⟩)
  rintro C ⟨hC, μ, _, hdom⟩
  obtain ⟨hfac, hle⟩ := pThetaSumming_factor_of_measure hp hθ1 hC μ hdom
  exact (linearInterpNorm_le_of_factor hfac).trans hle

/-- Exact norm equality between $(\pi_p)_\theta(T)$ and the infimum of the $\delta_{p,\theta}$
sequence constants (Theorem 1, `main.tex:146`). -/
theorem linearPThetaSumming_norm_eq_sInf_seq {𝕜 : Type} [RCLike 𝕜] {p θ : ℝ} (hp : 1 ≤ p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {E F : BanachSpace 𝕜} {T : E →L[𝕜] F}
    (hT : ((pSummingLinearIdeal 𝕜 (expOfReal p)).interp θ hθ0 hθ1).mem T) :
    ((pSummingLinearIdeal 𝕜 (expOfReal p)).interp θ hθ0 hθ1).inorm T =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ (m : ℕ) (x : Fin m → E),
        (∑ j : Fin m, ‖T (x j)‖ ^ (p / (1 - θ))) ^ ((1 - θ) / p) ≤
          C * linearDeltaNorm p θ x} := by
  rw [linearPThetaSumming_norm_eq_sInf_measure hp hθ0 hθ1 hT]
  congr 1; ext C
  exact and_congr_right fun hC ↦ (linearPThetaSumming_seq_iff_measure hp hθ0 hθ1 hC T).symm

end Papers.arxiv_1806_06060
