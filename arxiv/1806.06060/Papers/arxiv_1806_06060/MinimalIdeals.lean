module

public import Papers.arxiv_1806_06060.Procedures

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Minimal Nonlinear Ideals and Approximable Factorization

Formalizes minimal nonlinear ideals $(\mathfrak{A})^L_{\mathrm{min}} := \mathfrak{G} \circ
\mathfrak{A} \circ \mathfrak{G}^L$, the finite-rank and approximable factorization identities
$\mathfrak{F} \circ \mathfrak{F}^L = \mathfrak{F}^L$ and
$\mathfrak{G} \circ \mathfrak{G}^L = \mathfrak{G}^L$, and the collapse
$(\mathfrak{A})^L_{\mathrm{min}} = \mathfrak{G}^L$ for every closed linear operator ideal
$\mathfrak{A}$.

## Main declarations

- `IdealProduct`, `idealProduct_def`: product
  $\mathfrak{A} \circ \mathfrak{B}^L$ of a linear operator ideal and a nonlinear operator ideal.
- `OperatorIdeal.min`, `OperatorIdeal.mem_min_iff`: minimal
  nonlinear ideal $(\mathfrak{A})^L_{\mathrm{min}} = \mathfrak{G} \circ \mathfrak{A} \circ
  \mathfrak{G}^L$.
- `isMonotoneSemiProcedure_min`,
  `min_le_approximableNonlinearIdeal`, `min_le_of_isClosed`:
  monotonicity of `min` and minimality of $(\mathfrak{A})^L_{\mathrm{min}}$ among closed
  nonlinear ideals.
- `exists_finiteRank_factorization_of_finiteRankLip`,
  `idealProduct_finiteRank_iff`,
  `idealProduct_approximable_iff`:
  the factorization identities $\mathfrak{F} \circ \mathfrak{F}^L = \mathfrak{F}^L$ (with exact
  norm preservation) and $\mathfrak{G} \circ \mathfrak{G}^L = \mathfrak{G}^L$.
- `exists_finiteRankLinear_factorization`, `exists_approximableLinear_factorization`,
  `min_eq_approximableNonlinearIdeal_of_isClosed`,
  `approximableLinearIdeal_min_eq`:
  linear finite-rank and approximable factorizations ($\mathfrak{F} \circ \mathfrak{F} =
  \mathfrak{F}$ and $\mathfrak{G} \circ \mathfrak{G} = \mathfrak{G}$) and
  $(\mathfrak{A})^L_{\mathrm{min}} = \mathfrak{G}^L$ for closed $\mathfrak{A}$.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Subsection 3.2
  (lines 655–719):
  - Proposition 15 (lines 658–669): `OperatorIdeal.min`,
    `OperatorIdeal.mem_min_iff`.
  - Proposition 16 (lines 671–674): `isMonotoneSemiProcedure_min`.
  - Remark 4 (lines 677–683): `min_le_approximableNonlinearIdeal`,
    `min_le_of_isClosed`.
  - Proposition 18 (lines 697–708):
    `exists_finiteRank_factorization_of_finiteRankLip`,
    `idealProduct_finiteRank_iff`, `idealProduct_approximable_iff`.
  - Eq. (9) (line 691): `exists_finiteRankLinear_factorization`,
    `exists_approximableLinear_factorization`.
  - Proposition 17 (lines 685–688):
    `min_eq_approximableNonlinearIdeal_of_isClosed`, `approximableLinearIdeal_min_eq`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Minimal nonlinear ideals -/

/-- Product $\mathfrak{A} \circ \mathfrak{B}^L$ of a linear operator ideal $\mathfrak{A}$ and a
nonlinear operator ideal $\mathfrak{B}^L$: operators $T : X \to F$ factoring as $T = V \circ U$
through some real Banach space $M$ with $V \in \mathfrak{A}(M, F)$ and
$U \in \mathfrak{B}^L(X, M)$. -/
@[expose]
def IdealProduct (A : OperatorIdeal ℝ) (B : NonlinearIdeal) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) : Prop :=
  ∃ (M : RealBanachSpace) (V : M →L[ℝ] F) (U : LipOp X M),
    A.mem V ∧ B.mem U ∧ T = U.compLeft V

/-- Definitional characterization of membership in the ideal product
$\mathfrak{A} \circ \mathfrak{B}^L$. -/
theorem idealProduct_def (A : OperatorIdeal ℝ) (B : NonlinearIdeal) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) :
    IdealProduct A B T ↔
      ∃ (M : RealBanachSpace) (V : M →L[ℝ] F) (U : LipOp X M),
        A.mem V ∧ B.mem U ∧ T = U.compLeft V := by rfl

/-- Proposition 15 (`main.tex:658-669`): the minimal nonlinear ideal
$(\mathfrak{A})^L_{\mathrm{min}} := \mathfrak{G} \circ \mathfrak{A} \circ \mathfrak{G}^L$
associated to a linear operator ideal $\mathfrak{A}$, consisting of operators factoring as
$B \circ T_0 \circ C$ with $C \in \mathfrak{G}^L(X, G_0)$, $T_0 \in \mathfrak{A}(G_0, F_0)$, and
$B \in \mathfrak{G}(F_0, F)$. -/
@[expose]
def OperatorIdeal.min (A : OperatorIdeal ℝ) : NonlinearIdeal where
  memSet {X F} := {T |
    ∃ (G₀ F₀ : RealBanachSpace) (B : F₀ →L[ℝ] F) (T₀ : G₀ →L[ℝ] F₀) (C : LipOp X G₀),
      (approximableLinearIdeal ℝ).mem B ∧ A.mem T₀ ∧ approximableNonlinearIdeal.mem C ∧
      T = C.compLeft (B.comp T₀)}
  rankOne_mem {X F} g e := by
    let B : realBanach →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight e
    let T₀ : realBanach →L[ℝ] realBanach :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℝ)
    have hB : (approximableLinearIdeal ℝ).mem B :=
      (approximableLinearIdeal ℝ).rankOne_mem (E := realBanach) (F := F)
        (ContinuousLinearMap.id ℝ ℝ) e
    have hT₀ : A.mem T₀ :=
      A.rankOne_mem (E := realBanach) (F := realBanach)
        (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)
    refine ⟨realBanach, realBanach, B, T₀, g, hB, hT₀,
      approximableNonlinearIdeal.mem_realBanach g, ?_⟩
    ext x
    simp [B, T₀]
  add_mem := by
    rintro X F T₁ T₂ ⟨G₁, F₁, B₁, S₁, C₁, hB₁, hS₁, hC₁, rfl⟩
      ⟨G₂, F₂, B₂, S₂, C₂, hB₂, hS₂, hC₂, rfl⟩
    let G₀ := lpSum1Two G₁ G₂
    let F₀ := lpSum1Two F₁ F₂
    let B : F₀ →L[ℝ] F := B₁.comp (lpSum1TwoFst F₁ F₂) + B₂.comp (lpSum1TwoSnd F₁ F₂)
    let T₀ : G₀ →L[ℝ] F₀ :=
      (lpSum1TwoInl F₁ F₂).toContinuousLinearMap.comp (S₁.comp (lpSum1TwoFst G₁ G₂)) +
      (lpSum1TwoInr F₁ F₂).toContinuousLinearMap.comp (S₂.comp (lpSum1TwoSnd G₁ G₂))
    let C : LipOp X G₀ :=
      C₁.compLeft (lpSum1TwoInl G₁ G₂).toContinuousLinearMap +
      C₂.compLeft (lpSum1TwoInr G₁ G₂).toContinuousLinearMap
    have hB₁' : (approximableLinearIdeal ℝ).mem (B₁.comp (lpSum1TwoFst F₁ F₂)) := by
      have h := (approximableLinearIdeal ℝ).comp_mem
        (ContinuousLinearMap.id ℝ F) (lpSum1TwoFst F₁ F₂) hB₁
      rwa [ContinuousLinearMap.id_comp] at h
    have hB₂' : (approximableLinearIdeal ℝ).mem (B₂.comp (lpSum1TwoSnd F₁ F₂)) := by
      have h := (approximableLinearIdeal ℝ).comp_mem
        (ContinuousLinearMap.id ℝ F) (lpSum1TwoSnd F₁ F₂) hB₂
      rwa [ContinuousLinearMap.id_comp] at h
    have hB : (approximableLinearIdeal ℝ).mem B :=
      (approximableLinearIdeal ℝ).add_mem hB₁' hB₂'
    have hT₀ : A.mem T₀ :=
      A.add_mem
        (A.comp_mem (lpSum1TwoInl F₁ F₂).toContinuousLinearMap (lpSum1TwoFst G₁ G₂) hS₁)
        (A.comp_mem (lpSum1TwoInr F₁ F₂).toContinuousLinearMap (lpSum1TwoSnd G₁ G₂) hS₂)
    have hC : approximableNonlinearIdeal.mem C :=
      approximableNonlinearIdeal.add_mem
        (approximableNonlinearIdeal.compLeft_mem (lpSum1TwoInl G₁ G₂).toContinuousLinearMap hC₁)
        (approximableNonlinearIdeal.compLeft_mem (lpSum1TwoInr G₁ G₂).toContinuousLinearMap hC₂)
    refine ⟨G₀, F₀, B, T₀, C, hB, hT₀, hC, ?_⟩
    ext x
    have hfG : ∀ y, lpSum1TwoFst G₁ G₂ ((lpSum1TwoInl G₁ G₂).toContinuousLinearMap y) = y :=
      fun _ ↦ rfl
    have hgG : ∀ y, lpSum1TwoFst G₁ G₂ ((lpSum1TwoInr G₁ G₂).toContinuousLinearMap y) = 0 :=
      fun _ ↦ rfl
    have sfG : ∀ y, lpSum1TwoSnd G₁ G₂ ((lpSum1TwoInl G₁ G₂).toContinuousLinearMap y) = 0 :=
      fun _ ↦ rfl
    have sgG : ∀ y, lpSum1TwoSnd G₁ G₂ ((lpSum1TwoInr G₁ G₂).toContinuousLinearMap y) = y :=
      fun _ ↦ rfl
    have hfF : ∀ y, lpSum1TwoFst F₁ F₂ ((lpSum1TwoInl F₁ F₂).toContinuousLinearMap y) = y :=
      fun _ ↦ rfl
    have hgF : ∀ y, lpSum1TwoFst F₁ F₂ ((lpSum1TwoInr F₁ F₂).toContinuousLinearMap y) = 0 :=
      fun _ ↦ rfl
    have sfF : ∀ y, lpSum1TwoSnd F₁ F₂ ((lpSum1TwoInl F₁ F₂).toContinuousLinearMap y) = 0 :=
      fun _ ↦ rfl
    have sgF : ∀ y, lpSum1TwoSnd F₁ F₂ ((lpSum1TwoInr F₁ F₂).toContinuousLinearMap y) = y :=
      fun _ ↦ rfl
    simp only [LipOp.add_apply, LipOp.compLeft_apply, add_apply,
      ContinuousLinearMap.comp_apply, B, T₀, C, map_add, map_zero, add_zero, zero_add,
      hfG, hgG, sfG, sgG, hfF, hgF, sfF, sgF]
  comp_mem := by
    rintro X₀ X F R₀ B T A₀ ⟨G₀, F₀, B', T₀, C', hB', hT₀, hC', rfl⟩
    refine ⟨G₀, F₀, B.comp B', T₀, C'.compRight A₀, ?_, hT₀,
      approximableNonlinearIdeal.compRight_mem A₀ hC', ?_⟩
    · have h := (approximableLinearIdeal ℝ).comp_mem B (ContinuousLinearMap.id ℝ F₀) hB'
      rwa [ContinuousLinearMap.comp_id] at h
    · ext x; rfl

/-- Characterization of membership in the minimal nonlinear ideal
$(\mathfrak{A})^L_{\mathrm{min}}$ (Proposition 15, `main.tex:658-669`). -/
@[simp]
theorem OperatorIdeal.mem_min_iff (A : OperatorIdeal ℝ) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) :
    A.min.mem T ↔
      ∃ (G₀ F₀ : RealBanachSpace) (B : F₀ →L[ℝ] F) (T₀ : G₀ →L[ℝ] F₀) (C : LipOp X G₀),
        (approximableLinearIdeal ℝ).mem B ∧ A.mem T₀ ∧ approximableNonlinearIdeal.mem C ∧
        T = C.compLeft (B.comp T₀) := by rfl

/-- Proposition 16 (`main.tex:671-674`): the minimal ideal construction
`OperatorIdeal.min` is a monotone Lipschitz semi-procedure. -/
theorem isMonotoneSemiProcedure_min : IsMonotoneSemiProcedure OperatorIdeal.min := by
  rintro A B hAB X F T ⟨G₀, F₀, B', T₀, C', hB', hT₀, hC', rfl⟩
  exact ⟨G₀, F₀, B', T₀, C', hB', hAB hT₀, hC', rfl⟩

/-- Remark 4 (1) (`main.tex:677-683`): every minimal nonlinear ideal
$(\mathfrak{A})^L_{\mathrm{min}}$ is contained in the approximable nonlinear ideal
$\mathfrak{G}^L$. -/
theorem min_le_approximableNonlinearIdeal (A : OperatorIdeal ℝ) :
    A.min ≤ approximableNonlinearIdeal := by
  rintro X F T ⟨G₀, F₀, B', T₀, C', -, -, hC', rfl⟩
  exact approximableNonlinearIdeal.compLeft_mem (B'.comp T₀) hC'

/-- Remark 4 (2) (`main.tex:677-683`): if $\mathfrak{B}^L$ is any closed
nonlinear ideal, then $(\mathfrak{A})^L_{\mathrm{min}} \subseteq \mathfrak{B}^L$. -/
theorem min_le_of_isClosed (A : OperatorIdeal ℝ) {B : NonlinearIdeal} (hB : B.IsClosed) :
    A.min ≤ B := fun {_ _ _} hT ↦
  approximableNonlinearIdeal_le_of_isClosed hB (min_le_approximableNonlinearIdeal A hT)

/-! ### 2. Helpers for $\ell_2$-direct-sum series assembly -/

private lemma sum_Ico_shift {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, f n = ∑ k ∈ Finset.range (b - a), f (k + a) := by
  refine Finset.sum_bij (fun n _ ↦ n - a) ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
  · intro n₁ hn₁ n₂ hn₂ hsub; rw [Finset.mem_Ico] at hn₁ hn₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + a, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  · intro n hn; rw [Finset.mem_Ico] at hn; congr 1; omega

private lemma tendsto_clm_apply_of_tendsto {E F : RealBanachSpace}
    {Vpart : ℕ → E →L[ℝ] F} {V : E →L[ℝ] F} {u : ℕ → E} {x : E}
    (hV : Tendsto Vpart atTop (𝓝 V)) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ Vpart n (u n)) atTop (𝓝 (V x)) := by
  rw [Metric.tendsto_atTop] at hV hu ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hV (ε / (2 * (‖x‖ + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hu (ε / (2 * (‖V‖ + 1))) (by positivity)
  obtain ⟨N₃, hN₃⟩ := hV 1 zero_lt_one
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  rw [dist_eq_norm]
  have htri : Vpart n (u n) - V x = Vpart n (u n - x) + (Vpart n - V) x := by
    simp [map_sub]
  rw [htri]
  have hVn_norm : ‖Vpart n‖ ≤ ‖V‖ + 1 := by
    have h := hN₃ n hn₃
    rw [dist_eq_norm] at h
    have hsub : ‖Vpart n‖ - ‖V‖ ≤ ‖Vpart n - V‖ := norm_sub_norm_le _ _
    linarith
  have h1 : ‖Vpart n (u n - x)‖ < ε / 2 := by
    have hun : ‖u n - x‖ < ε / (2 * (‖V‖ + 1)) := by simpa [dist_eq_norm] using hN₂ n hn₂
    calc
      ‖Vpart n (u n - x)‖ ≤ ‖Vpart n‖ * ‖u n - x‖ := (Vpart n).le_opNorm _
      _ ≤ (‖V‖ + 1) * ‖u n - x‖ := mul_le_mul_of_nonneg_right hVn_norm (norm_nonneg _)
      _ < (‖V‖ + 1) * (ε / (2 * (‖V‖ + 1))) := mul_lt_mul_of_pos_left hun (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : ‖(Vpart n - V) x‖ < ε / 2 := by
    have hvn : ‖Vpart n - V‖ < ε / (2 * (‖x‖ + 1)) := by simpa [dist_eq_norm] using hN₁ n hn₁
    calc
      ‖(Vpart n - V) x‖ ≤ ‖Vpart n - V‖ * ‖x‖ := (Vpart n - V).le_opNorm x
      _ ≤ ‖Vpart n - V‖ * (‖x‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) := mul_lt_mul_of_pos_right hvn (by positivity)
      _ = ε / 2 := by field_simp
  calc
    ‖Vpart n (u n - x) + (Vpart n - V) x‖ ≤ ‖Vpart n (u n - x)‖ + ‖(Vpart n - V) x‖ :=
      norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### 3. Finite-rank and approximable factorization and collapse of minimal ideals -/

/-- Proposition 18 (`main.tex:697-708`): every Lipschitz finite-rank
operator $T \in \mathfrak{F}^L(X, F)$ factors as $T = V \circ U$ through a real Banach space
$F_0$ with $V \in \mathfrak{F}(F_0, F)$, $U \in \mathfrak{F}^L(X, F_0)$, and exact norm
preservation $\|V\| \cdot \mathrm{Lip}(U) = \mathrm{Lip}(T)$. -/
theorem exists_finiteRank_factorization_of_finiteRankLip {X : PointedMetricSpace}
    {F : RealBanachSpace} {T : LipOp X F} (hT : finiteRankNonlinearIdeal.mem T) :
    ∃ (F₀ : RealBanachSpace) (V : F₀ →L[ℝ] F) (U : LipOp X F₀),
      (finiteRankLinearIdeal ℝ).mem V ∧ finiteRankNonlinearIdeal.mem U ∧
      T = U.compLeft V ∧ ‖V‖ * ‖U‖ = ‖T‖ := by
  obtain ⟨m, g, e, rfl⟩ := (mem_finiteRankNonlinearIdeal_iff T).1 hT
  by_cases hzero : ∑ j : Fin m, rankOne (g j) (e j) = 0
  · rw [hzero]
    refine ⟨realBanach, 0, 0, (finiteRankLinearIdeal ℝ).zero_mem realBanach F,
      finiteRankNonlinearIdeal.zero_mem X realBanach, ?_, by simp⟩
    ext x; simp
  let S : Submodule ℝ F := Submodule.span ℝ (Set.range e)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let F₀ : RealBanachSpace := ⟨S⟩
  let V : F₀ →L[ℝ] F := S.subtypeL
  let e₀ : Fin m → F₀ := fun j ↦ ⟨e j, Submodule.subset_span ⟨j, rfl⟩⟩
  let U : LipOp X F₀ := ∑ j : Fin m, rankOne (g j) (e₀ j)
  have hV_fin : (finiteRankLinearIdeal ℝ).mem V := by
    rw [mem_finiteRankLinearIdeal_iff, isFiniteRankLinear_iff_hasFiniteRange]
    exact LinearMap.HasFiniteRange.of_finite_dom
  have hU_fin : finiteRankNonlinearIdeal.mem U :=
    (mem_finiteRankNonlinearIdeal_iff U).2 ⟨m, g, e₀, rfl⟩
  have hfac : (∑ j : Fin m, rankOne (g j) (e j)) = U.compLeft V := by
    ext x
    simp only [U, LipOp.compLeft_apply, LipOp.finsetSum_apply, rankOne_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  have hU_norm : ‖U‖ = ‖∑ j : Fin m, rankOne (g j) (e j)‖ := by
    rw [hfac]
    refine le_antisymm ?_ ?_
    · refine (U.norm_le_iff (norm_nonneg _)).2 fun x y ↦ ?_
      have h := (U.compLeft V).norm_sub_le_norm_mul_dist x y
      rw [LipOp.compLeft_apply, LipOp.compLeft_apply, ← map_sub] at h
      exact h
    · refine ((U.compLeft V).norm_le_iff (norm_nonneg U)).2 fun x y ↦ ?_
      change ‖U x - U y‖ ≤ _
      exact U.norm_sub_le_norm_mul_dist x y
  have hS_nontriv : ∃ w : F₀, w ≠ 0 := by
    by_contra! hsub
    apply hzero
    rw [hfac]
    ext x
    have hUx : U x = 0 := hsub (U x)
    simp [hUx]
  have hV_norm : ‖V‖ = 1 := by
    refine le_antisymm S.norm_subtypeL_le ?_
    obtain ⟨w, hw⟩ := hS_nontriv
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h := V.le_opNorm w
    have hVw : ‖V w‖ = ‖w‖ := rfl
    rw [hVw] at h
    exact le_of_mul_le_mul_right (by simpa using h) hw_pos
  refine ⟨F₀, V, U, hV_fin, hU_fin, hfac, ?_⟩
  rw [hV_norm, one_mul, hU_norm]

/-- Finite-rank factorization identity: $\mathfrak{F} \circ \mathfrak{F}^L = \mathfrak{F}^L$
(Proposition 18, `main.tex:697-708`). -/
theorem idealProduct_finiteRank_iff {X : PointedMetricSpace} {F : RealBanachSpace}
    (T : LipOp X F) :
    IdealProduct (finiteRankLinearIdeal ℝ) finiteRankNonlinearIdeal T ↔
      finiteRankNonlinearIdeal.mem T := by
  constructor
  · rintro ⟨M, V, U, -, hU, rfl⟩
    exact finiteRankNonlinearIdeal.compLeft_mem V hU
  · intro hT
    obtain ⟨F₀, V, U, hV, hU, hfac, -⟩ := exists_finiteRank_factorization_of_finiteRankLip hT
    exact ⟨F₀, V, U, hV, hU, hfac⟩

/-- Approximable factorization identity:
$\mathfrak{G} \circ \mathfrak{G}^L = \mathfrak{G}^L$ (Proposition 18,
`main.tex:697-708`). -/
theorem idealProduct_approximable_iff {X : PointedMetricSpace} {F : RealBanachSpace}
    (T : LipOp X F) :
    IdealProduct (approximableLinearIdeal ℝ) approximableNonlinearIdeal T ↔
      approximableNonlinearIdeal.mem T := by
  constructor
  · rintro ⟨M, V, U, -, hU, rfl⟩
    exact approximableNonlinearIdeal.compLeft_mem V hU
  · intro hT
    obtain ⟨u, hu_fin, hut⟩ := (mem_approximableNonlinearIdeal_iff_seq T).1 hT
    rw [Metric.tendsto_atTop] at hut
    have hchoose : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖u n - T‖ < (1 / 2 : ℝ) ^ (k + 2) := by
      intro k
      obtain ⟨N, hN⟩ := hut ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
      exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using hN n hn⟩
    choose idx hidx using hchoose
    let φ : ℕ → ℕ := fun k ↦ Nat.rec (idx 0) (fun m prev ↦ max (prev + 1) (idx (m + 1))) k
    have hφ_dist : ∀ k, ‖u (φ k) - T‖ < (1 / 2 : ℝ) ^ (k + 2) := fun k ↦
      hidx k (φ k) (by cases k with | zero => exact le_rfl | succ m => exact le_max_right _ _)
    let Δ : ℕ → LipOp X F := fun n ↦
      match n with
      | 0 => u (φ 0)
      | k + 1 => u (φ (k + 1)) - u (φ k)
    have hΔ_fin : ∀ n, finiteRankNonlinearIdeal.mem (Δ n) := by
      intro n; cases n with
      | zero => exact hu_fin (φ 0)
      | succ k => exact finiteRankNonlinearIdeal.sub_mem (hu_fin (φ (k + 1))) (hu_fin (φ k))
    have hΔ_partial : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), Δ k = u (φ n) := by
      intro n; induction n with
      | zero => simp [Δ]
      | succ m ih => rw [Finset.sum_range_succ, ih]; simp [Δ]
    have hΔ_summable : Summable (fun n ↦ ‖Δ n‖) := by
      have htail : Summable (fun k : ℕ ↦ ‖Δ (k + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (summable_geometric_two.mul_left (1 / 2 : ℝ))
        have h1 := hφ_dist (k + 1)
        have h2 := hφ_dist k
        calc
          ‖u (φ (k + 1)) - u (φ k)‖ = ‖(u (φ (k + 1)) - T) - (u (φ k) - T)‖ := by abel_nf
          _ ≤ ‖u (φ (k + 1)) - T‖ + ‖u (φ k) - T‖ := norm_sub_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 2) := add_le_add h1.le h2.le
          _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
              ring_nf; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      exact (summable_nat_add_iff 1).1 htail
    have hT_hasSum : HasSum Δ T := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm hΔ_summable]
      have htend : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 T) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨K, fun n hn ↦ ?_⟩
        rw [dist_eq_norm]
        exact (hφ_dist n).trans
          ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hK)
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa [hΔ_partial] using htend
    have hfac_n : ∀ n : ℕ, ∃ (G : RealBanachSpace) (Vn : G →L[ℝ] F) (Un : LipOp X G),
        (finiteRankLinearIdeal ℝ).mem Vn ∧ finiteRankNonlinearIdeal.mem Un ∧
        Δ n = Un.compLeft Vn ∧ ‖Vn‖ ≤ Real.sqrt ‖Δ n‖ ∧ ‖Un‖ ≤ Real.sqrt ‖Δ n‖ := by
      intro n
      obtain ⟨G, V₀, U₀, hV₀, hU₀, hΔn, hprod⟩ :=
        exists_finiteRank_factorization_of_finiteRankLip (hΔ_fin n)
      by_cases h0 : ‖Δ n‖ = 0
      · refine ⟨G, 0, 0, (finiteRankLinearIdeal ℝ).zero_mem G F,
          finiteRankNonlinearIdeal.zero_mem X G, ?_, by simp [h0], by simp [h0]⟩
        rw [norm_eq_zero.1 h0]; ext x; simp
      · have hpos : 0 < ‖Δ n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hVpos : 0 < ‖V₀‖ := by
          by_contra! hle
          have hv0 : ‖V₀‖ = 0 := le_antisymm hle (norm_nonneg _)
          rw [hv0, zero_mul] at hprod; linarith
        have hUpos : 0 < ‖U₀‖ := by
          by_contra! hle
          have hu0 : ‖U₀‖ = 0 := le_antisymm hle (norm_nonneg _)
          rw [hu0, mul_zero] at hprod; linarith
        let cV : ℝ := Real.sqrt ‖Δ n‖ / ‖V₀‖
        let cU : ℝ := Real.sqrt ‖Δ n‖ / ‖U₀‖
        refine ⟨G, cV • V₀, cU • U₀,
          (finiteRankLinearIdeal ℝ).smul_mem cV hV₀,
          finiteRankNonlinearIdeal.smul_mem cU hU₀, ?_, ?_, ?_⟩
        · ext x
          change Δ n x = (cV • V₀) ((cU • U₀) x)
          rw [hΔn, LipOp.compLeft_apply, LipOp.smul_apply, map_smul,
            FunLike.coe_smul, Pi.smul_apply, smul_smul]
          have hc : cV * cU = 1 := by
            dsimp [cV, cU]
            rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le, hprod, div_self hpos.ne']
          rw [mul_comm, hc, one_smul]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (Real.sqrt_pos.2 hpos) hVpos),
            div_mul_cancel₀ _ hVpos.ne']
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (Real.sqrt_pos.2 hpos) hUpos),
            div_mul_cancel₀ _ hUpos.ne']
    choose G Vn Un hVn_fin hUn_fin hΔ_eq hVn_le hUn_le using hfac_n
    let M := lpSum2 G
    have hUn_sq : ∀ n, ‖Un n‖ ^ 2 ≤ ‖Δ n‖ := fun n ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hUn_le n) 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
    have hVn_sq : ∀ n, ‖Vn n‖ ^ 2 ≤ ‖Δ n‖ := fun n ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hVn_le n) 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
    let Uterm : ℕ → LipOp X M := fun n ↦ (Un n).compLeft (lpSum2In G n).toContinuousLinearMap
    let Upart : ℕ → LipOp X M := fun N ↦ ∑ n ∈ Finset.range N, Uterm n
    have hUpart_fin : ∀ N, finiteRankNonlinearIdeal.mem (Upart N) := fun N ↦
      finiteRankNonlinearIdeal.sum_mem (Finset.range N) fun n _ ↦
        finiteRankNonlinearIdeal.compLeft_mem (lpSum2In G n).toContinuousLinearMap (hUn_fin n)
    have hUpart_cauchy : CauchySeq Upart := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htail_zero : Tendsto (fun N ↦ ∑' k, ‖Δ (k + N)‖) atTop (𝓝 0) :=
        tendsto_sum_nat_add (fun n ↦ ‖Δ n‖)
      rw [Metric.tendsto_atTop] at htail_zero
      obtain ⟨N, hN⟩ := htail_zero (ε ^ 2) (sq_pos_of_pos hε)
      have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → ‖Upart b - Upart a‖ < ε := by
        intro a b ha hab
        have hle : ‖Upart b - Upart a‖ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) := by
          refine ((Upart b - Upart a).norm_le_iff (Real.sqrt_nonneg _)).2 fun x y ↦ ?_
          have hcoord : ∀ k : ℕ,
              lpSum2Proj G k ((Upart b - Upart a) x - (Upart b - Upart a) y) =
              if k ∈ Finset.Ico a b then Un k x - Un k y else 0 := by
            intro k
            have hdiff : Upart b - Upart a = ∑ n ∈ Finset.Ico a b, Uterm n :=
              (Finset.sum_Ico_eq_sub _ hab).symm
            rw [hdiff, LipOp.finsetSum_apply, LipOp.finsetSum_apply,
              map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
            have hsingle : ∀ n ∈ Finset.Ico a b,
                lpSum2Proj G k (Uterm n x) - lpSum2Proj G k (Uterm n y) =
                if k = n then Un k x - Un k y else 0 := by
              intro n _
              by_cases hkn : k = n
              · subst hkn
                change lpSum2Proj G k (lpSum2In G k (Un k x)) -
                  lpSum2Proj G k (lpSum2In G k (Un k y)) = _
                rw [lpSum2Proj_in_self, lpSum2Proj_in_self, ite_eq_left rfl]
              · change lpSum2Proj G k (lpSum2In G n (Un n x)) -
                  lpSum2Proj G k (lpSum2In G n (Un n y)) = _
                rw [lpSum2Proj_in_ne G hkn, lpSum2Proj_in_ne G hkn, sub_self, ite_eq_right hkn]
            rw [Finset.sum_congr rfl hsingle]
            by_cases hk : k ∈ Finset.Ico a b
            · simp [hk]
            · rw [ite_eq_right hk]
              refine Finset.sum_eq_zero fun n hn ↦ ?_
              have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
              simp [hkn]
          have hnorm_sq : ‖(Upart b - Upart a) x - (Upart b - Upart a) y‖ ^ 2 =
              ∑ k ∈ Finset.Ico a b, ‖Un k x - Un k y‖ ^ 2 := by
            rw [norm_sq_lpSum2_eq_tsum]
            have hsupp : ∀ k ∉ Finset.Ico a b,
                ‖lpSum2Proj G k ((Upart b - Upart a) x - (Upart b - Upart a) y)‖ ^ 2 = 0 := by
              intro k hk
              rw [hcoord k, ite_eq_right hk, norm_zero, sq, mul_zero]
            rw [tsum_eq_sum hsupp]
            exact Finset.sum_congr rfl fun k hk ↦ by
              rw [hcoord k, ite_eq_left hk]
          have hsum_le : ∑ k ∈ Finset.Ico a b, ‖Un k x - Un k y‖ ^ 2 ≤
              (∑ k ∈ Finset.Ico a b, ‖Δ k‖) * dist x y ^ 2 := by
            calc
              ∑ k ∈ Finset.Ico a b, ‖Un k x - Un k y‖ ^ 2
                ≤ ∑ k ∈ Finset.Ico a b, (‖Un k‖ * dist x y) ^ 2 :=
                  Finset.sum_le_sum fun k _ ↦
                    pow_le_pow_left₀ (norm_nonneg _) ((Un k).norm_sub_le_norm_mul_dist x y) 2
              _ = (∑ k ∈ Finset.Ico a b, ‖Un k‖ ^ 2) * dist x y ^ 2 := by
                  simp_rw [mul_pow, ← Finset.sum_mul]
              _ ≤ (∑ k ∈ Finset.Ico a b, ‖Δ k‖) * dist x y ^ 2 :=
                  mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hUn_sq k) (sq_nonneg _)
          have hsqrt := Real.sqrt_le_sqrt (hnorm_sq ▸ hsum_le)
          rwa [Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            Real.sqrt_sq dist_nonneg] at hsqrt
        have hIco_lt : ∑ n ∈ Finset.Ico a b, ‖Δ n‖ < ε ^ 2 := by
          have h1 : ∑ n ∈ Finset.Ico a b, ‖Δ n‖ ≤ ∑' k, ‖Δ (k + a)‖ := by
            rw [sum_Ico_shift hab]
            exact Summable.sum_le_tsum (Finset.range (b - a)) (fun _ _ ↦ norm_nonneg _)
              ((summable_nat_add_iff a).2 hΔ_summable)
          have h2 := hN a ha
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h2
          exact h1.trans_lt h2
        calc
          ‖Upart b - Upart a‖ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) := hle
          _ < Real.sqrt (ε ^ 2) :=
              Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hIco_lt
          _ = ε := Real.sqrt_sq hε.le
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      rcases le_total n m with hnm | hmn
      · exact hbound n m hn hnm
      · rw [norm_sub_rev]; exact hbound m n hm hmn
    obtain ⟨U, hU_lim⟩ := cauchySeq_tendsto_of_complete hUpart_cauchy
    have hU_approx : approximableNonlinearIdeal.mem U :=
      (mem_approximableNonlinearIdeal_iff_seq U).2 ⟨Upart, hUpart_fin, hU_lim⟩
    let Vterm : ℕ → M →L[ℝ] F := fun n ↦ (Vn n).comp (lpSum2Proj G n)
    let Vpart : ℕ → M →L[ℝ] F := fun N ↦ ∑ n ∈ Finset.range N, Vterm n
    have hVpart_fin : ∀ N, (finiteRankLinearIdeal ℝ).mem (Vpart N) := fun N ↦
      (finiteRankLinearIdeal ℝ).sum_mem (Finset.range N) fun n _ ↦ by
        have h := (finiteRankLinearIdeal ℝ).comp_mem (ContinuousLinearMap.id ℝ F) (lpSum2Proj G n)
          (hVn_fin n)
        rwa [ContinuousLinearMap.id_comp] at h
    have hVpart_cauchy : CauchySeq Vpart := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htail_zero : Tendsto (fun N ↦ ∑' k, ‖Δ (k + N)‖) atTop (𝓝 0) :=
        tendsto_sum_nat_add (fun n ↦ ‖Δ n‖)
      rw [Metric.tendsto_atTop] at htail_zero
      obtain ⟨N, hN⟩ := htail_zero (ε ^ 2) (sq_pos_of_pos hε)
      have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → ‖Vpart b - Vpart a‖ < ε := by
        intro a b ha hab
        have hle : ‖Vpart b - Vpart a‖ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) := by
          refine (Vpart b - Vpart a).opNorm_le_bound (Real.sqrt_nonneg _) fun z ↦ ?_
          have hdiff : Vpart b - Vpart a = ∑ n ∈ Finset.Ico a b, Vterm n :=
            (Finset.sum_Ico_eq_sub _ hab).symm
          rw [hdiff, FunLike.coe_sum, Finset.sum_apply]
          have hf1 : Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Vn n‖ ^ 2) ≤
              Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ ↦ hVn_sq n)
          have hf2 : Real.sqrt (∑ n ∈ Finset.Ico a b, ‖lpSum2Proj G n z‖ ^ 2) ≤ ‖z‖ := by
            have hsum_z : ∑ n ∈ Finset.Ico a b, ‖lpSum2Proj G n z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
              rw [norm_sq_lpSum2_eq_tsum]
              exact Summable.sum_le_tsum (Finset.Ico a b) (fun _ _ ↦ sq_nonneg _)
                (summable_norm_sq_lpSum2Proj G z)
            exact (Real.sqrt_le_sqrt hsum_z).trans_eq (Real.sqrt_sq (norm_nonneg z))
          calc
            ‖∑ n ∈ Finset.Ico a b, Vterm n z‖
              ≤ ∑ n ∈ Finset.Ico a b, ‖Vterm n z‖ := norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.Ico a b, ‖Vn n‖ * ‖lpSum2Proj G n z‖ :=
                Finset.sum_le_sum fun n _ ↦ (Vn n).le_opNorm _
            _ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Vn n‖ ^ 2) *
                  Real.sqrt (∑ n ∈ Finset.Ico a b, ‖lpSum2Proj G n z‖ ^ 2) :=
                Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico a b) _ _
            _ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) * ‖z‖ :=
                mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hIco_lt : ∑ n ∈ Finset.Ico a b, ‖Δ n‖ < ε ^ 2 := by
          have h1 : ∑ n ∈ Finset.Ico a b, ‖Δ n‖ ≤ ∑' k, ‖Δ (k + a)‖ := by
            rw [sum_Ico_shift hab]
            exact Summable.sum_le_tsum (Finset.range (b - a)) (fun _ _ ↦ norm_nonneg _)
              ((summable_nat_add_iff a).2 hΔ_summable)
          have h2 := hN a ha
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h2
          exact h1.trans_lt h2
        calc
          ‖Vpart b - Vpart a‖ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) := hle
          _ < Real.sqrt (ε ^ 2) :=
              Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hIco_lt
          _ = ε := Real.sqrt_sq hε.le
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      rcases le_total n m with hnm | hmn
      · exact hbound n m hn hnm
      · rw [norm_sub_rev]; exact hbound m n hm hmn
    obtain ⟨V, hV_lim⟩ := cauchySeq_tendsto_of_complete hVpart_cauchy
    have hV_approx : (approximableLinearIdeal ℝ).mem V :=
      (mem_approximableLinearIdeal_iff_seq V).2 ⟨Vpart, hVpart_fin, hV_lim⟩
    refine ⟨M, V, U, hV_approx, hU_approx, ?_⟩
    ext x
    have hdiag_eq : ∀ N : ℕ, Vpart N (Upart N x) = ∑ n ∈ Finset.range N, Δ n x := by
      intro N
      change (∑ n ∈ Finset.range N, Vterm n) ((∑ k ∈ Finset.range N, Uterm k) x) = _
      rw [FunLike.coe_sum, Finset.sum_apply, LipOp.finsetSum_apply]
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hinner : ∀ n ∈ Finset.range N, Vterm n (Uterm k x) =
          if n = k then Δ k x else 0 := by
        intro n _
        by_cases hnk : n = k
        · subst hnk
          rw [ite_eq_left rfl]
          change Vn n (lpSum2Proj G n (lpSum2In G n (Un n x))) = Δ n x
          rw [lpSum2Proj_in_self, hΔ_eq, LipOp.compLeft_apply]
        · rw [ite_eq_right hnk]
          change Vn n (lpSum2Proj G n (lpSum2In G k (Un k x))) = 0
          rw [lpSum2Proj_in_ne G hnk, map_zero]
      rw [Finset.sum_congr rfl hinner]
      simp [hk]
    have hUx : Tendsto (fun N ↦ Upart N x) atTop (𝓝 (U x)) := by
      rw [Metric.tendsto_atTop] at hU_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hU_lim (ε / (dist x X.basepoint + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      calc
        ‖Upart n x - U x‖ = ‖(Upart n - U) x‖ := rfl
        _ ≤ ‖Upart n - U‖ * dist x X.basepoint := (Upart n - U).norm_apply_le_norm_mul_dist x
        _ ≤ ‖Upart n - U‖ * (dist x X.basepoint + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (dist x X.basepoint + 1)) * (dist x X.basepoint + 1) :=
          mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hN n hn) (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hlim1 : Tendsto (fun N ↦ Vpart N (Upart N x)) atTop (𝓝 (V (U x))) :=
      tendsto_clm_apply_of_tendsto hV_lim hUx
    have hlim2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, Δ n x) atTop (𝓝 (T x)) := by
      have hev : Tendsto (fun S : LipOp X F ↦ S x) (𝓝 T) (𝓝 (T x)) := by
        rw [Metric.tendsto_nhds_nhds]
        intro ε hε
        refine ⟨ε / (dist x X.basepoint + 1), by positivity, fun S hS ↦ ?_⟩
        rw [dist_eq_norm] at hS ⊢
        calc
          ‖S x - T x‖ = ‖(S - T) x‖ := rfl
          _ ≤ ‖S - T‖ * dist x X.basepoint := (S - T).norm_apply_le_norm_mul_dist x
          _ ≤ ‖S - T‖ * (dist x X.basepoint + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < (ε / (dist x X.basepoint + 1)) * (dist x X.basepoint + 1) :=
            mul_lt_mul_of_pos_right hS (by positivity)
          _ = ε := div_mul_cancel₀ ε (by positivity)
      have hcomp := hev.comp hT_hasSum.tendsto_sum_nat
      have hfun : ((fun S : LipOp X F ↦ S x) ∘ fun N ↦ ∑ n ∈ Finset.range N, Δ n) =
          fun N ↦ ∑ n ∈ Finset.range N, Δ n x := by
        ext N; exact LipOp.finsetSum_apply (Finset.range N) Δ x
      rwa [hfun] at hcomp
    exact (tendsto_nhds_unique hlim1 (by simpa [hdiag_eq] using hlim2)).symm

/-- Linear finite-rank factorization (Eq. (9) `main.tex:691`,
$\mathfrak{F} \circ \mathfrak{F} = \mathfrak{F}$): every finite-rank bounded linear operator factors
as $S = V \circ U$ through a real Banach space $G$ with finite-rank linear factors $V, U$
satisfying $\|V\| \le \sqrt{\|S\|}$ and $\|U\| \le \sqrt{\|S\|}$. -/
theorem exists_finiteRankLinear_factorization {E F : RealBanachSpace} {S : E →L[ℝ] F}
    (hS : (finiteRankLinearIdeal ℝ).mem S) :
    ∃ (G : RealBanachSpace) (V : G →L[ℝ] F) (U : E →L[ℝ] G),
      (finiteRankLinearIdeal ℝ).mem V ∧ (finiteRankLinearIdeal ℝ).mem U ∧
      S = V.comp U ∧ ‖V‖ ≤ Real.sqrt ‖S‖ ∧ ‖U‖ ≤ Real.sqrt ‖S‖ := by
  by_cases h0 : ‖S‖ = 0
  · refine ⟨realBanach, 0, 0, (finiteRankLinearIdeal ℝ).zero_mem realBanach F,
      (finiteRankLinearIdeal ℝ).zero_mem E realBanach, ?_, by simp [h0], by simp [h0]⟩
    rw [norm_eq_zero.1 h0]; ext x; simp
  have hpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm h0)
  have hrange : S.toLinearMap.HasFiniteRange :=
    (isFiniteRankLinear_iff_hasFiniteRange S).1 ((mem_finiteRankLinearIdeal_iff S).1 hS)
  have : Module.Finite ℝ S.toLinearMap.range := Module.Finite.iff_fg.mpr hrange
  have : CompleteSpace S.toLinearMap.range := FiniteDimensional.completeSpace ℝ _
  let G : RealBanachSpace := ⟨S.toLinearMap.range⟩
  let V₀ : G →L[ℝ] F := S.toLinearMap.range.subtypeL
  let U₀ : E →L[ℝ] G := S.codRestrict S.toLinearMap.range fun x ↦ LinearMap.mem_range_self _ x
  have hV₀_fin : (finiteRankLinearIdeal ℝ).mem V₀ :=
    (mem_finiteRankLinearIdeal_iff V₀).2
      ((isFiniteRankLinear_iff_hasFiniteRange V₀).2 LinearMap.HasFiniteRange.of_finite_dom)
  have hU₀_fin : (finiteRankLinearIdeal ℝ).mem U₀ := by
    rw [mem_finiteRankLinearIdeal_iff, isFiniteRankLinear_iff_hasFiniteRange]
    exact Module.Finite.iff_fg.mp inferInstance
  have hfac : S = V₀.comp U₀ := by ext x; rfl
  have hU₀_norm : ‖U₀‖ = ‖S‖ :=
    le_antisymm (U₀.opNorm_le_bound (norm_nonneg S) fun x ↦ S.le_opNorm x)
      (S.opNorm_le_bound (norm_nonneg U₀) fun x ↦ U₀.le_opNorm x)
  let cV : ℝ := Real.sqrt ‖S‖
  let cU : ℝ := Real.sqrt ‖S‖ / ‖S‖
  refine ⟨G, cV • V₀, cU • U₀,
    (finiteRankLinearIdeal ℝ).smul_mem cV hV₀_fin,
    (finiteRankLinearIdeal ℝ).smul_mem cU hU₀_fin, ?_, ?_, ?_⟩
  · ext x
    change S x = (cV • V₀) ((cU • U₀) x)
    conv_lhs => rw [hfac]
    rw [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul]
    have hc : cV * cU = 1 := by
      dsimp [cV, cU]
      rw [mul_div_assoc', Real.mul_self_sqrt hpos.le, div_self hpos.ne']
    rw [hc, one_smul]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) S.toLinearMap.range.norm_subtypeL_le
  · rw [norm_smul, hU₀_norm, Real.norm_eq_abs,
      abs_of_pos (div_pos (Real.sqrt_pos.2 hpos) hpos), div_mul_cancel₀ _ hpos.ne']

/-- Linear approximable factorization (Eq. (9) `main.tex:691`,
$\mathfrak{G} \circ \mathfrak{G} = \mathfrak{G}$): every approximable linear operator factors as
the composition of two approximable linear operators. -/
theorem exists_approximableLinear_factorization {E F : RealBanachSpace} {T : E →L[ℝ] F}
    (hT : (approximableLinearIdeal ℝ).mem T) :
    ∃ (M : RealBanachSpace) (B : M →L[ℝ] F) (A : E →L[ℝ] M),
      (approximableLinearIdeal ℝ).mem B ∧ (approximableLinearIdeal ℝ).mem A ∧ T = B.comp A := by
  have hfin_fac : ∀ {S : E →L[ℝ] F}, (finiteRankLinearIdeal ℝ).mem S →
      ∃ (G : RealBanachSpace) (V : G →L[ℝ] F) (U : E →L[ℝ] G),
        (finiteRankLinearIdeal ℝ).mem V ∧ (finiteRankLinearIdeal ℝ).mem U ∧
        S = V.comp U ∧ ‖V‖ ≤ Real.sqrt ‖S‖ ∧ ‖U‖ ≤ Real.sqrt ‖S‖ :=
    fun hS ↦ exists_finiteRankLinear_factorization hS
  obtain ⟨u, hu_fin, hut⟩ := (mem_approximableLinearIdeal_iff_seq T).1 hT
  rw [Metric.tendsto_atTop] at hut
  have hchoose : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖u n - T‖ < (1 / 2 : ℝ) ^ (k + 2) := by
    intro k
    obtain ⟨N, hN⟩ := hut ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
    exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using hN n hn⟩
  choose idx hidx using hchoose
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (idx 0) (fun m prev ↦ max (prev + 1) (idx (m + 1))) k
  have hφ_dist : ∀ k, ‖u (φ k) - T‖ < (1 / 2 : ℝ) ^ (k + 2) := fun k ↦
    hidx k (φ k) (by cases k with | zero => exact le_rfl | succ m => exact le_max_right _ _)
  let Δ : ℕ → E →L[ℝ] F := fun n ↦
    match n with
    | 0 => u (φ 0)
    | k + 1 => u (φ (k + 1)) - u (φ k)
  have hΔ_fin : ∀ n, (finiteRankLinearIdeal ℝ).mem (Δ n) := by
    intro n; cases n with
    | zero => exact hu_fin (φ 0)
    | succ k => exact (finiteRankLinearIdeal ℝ).sub_mem (hu_fin (φ (k + 1))) (hu_fin (φ k))
  have hΔ_partial : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), Δ k = u (φ n) := by
    intro n; induction n with
    | zero => simp [Δ]
    | succ m ih => rw [Finset.sum_range_succ, ih]; simp [Δ]
  have hΔ_summable : Summable (fun n ↦ ‖Δ n‖) := by
    have htail : Summable (fun k : ℕ ↦ ‖Δ (k + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (summable_geometric_two.mul_left (1 / 2 : ℝ))
      have h1 := hφ_dist (k + 1)
      have h2 := hφ_dist k
      calc
        ‖u (φ (k + 1)) - u (φ k)‖ = ‖(u (φ (k + 1)) - T) - (u (φ k) - T)‖ := by abel_nf
        _ ≤ ‖u (φ (k + 1)) - T‖ + ‖u (φ k) - T‖ := norm_sub_le _ _
        _ ≤ (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 2) := add_le_add h1.le h2.le
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
            ring_nf; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    exact (summable_nat_add_iff 1).1 htail
  have hT_hasSum : HasSum Δ T := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hΔ_summable]
    have htend : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 T) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨K, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      exact (hφ_dist n).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hK)
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [hΔ_partial] using htend
  choose G Vn Un hVn_fin hUn_fin hΔ_eq hVn_le hUn_le using fun n ↦ hfin_fac (hΔ_fin n)
  let M := lpSum2 G
  have hUn_sq : ∀ n, ‖Un n‖ ^ 2 ≤ ‖Δ n‖ := fun n ↦
    (pow_le_pow_left₀ (norm_nonneg _) (hUn_le n) 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  have hVn_sq : ∀ n, ‖Vn n‖ ^ 2 ≤ ‖Δ n‖ := fun n ↦
    (pow_le_pow_left₀ (norm_nonneg _) (hVn_le n) 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  let Uterm : ℕ → E →L[ℝ] M := fun n ↦ (lpSum2In G n).toContinuousLinearMap.comp (Un n)
  let Upart : ℕ → E →L[ℝ] M := fun N ↦ ∑ n ∈ Finset.range N, Uterm n
  have hUpart_fin : ∀ N, (finiteRankLinearIdeal ℝ).mem (Upart N) := fun N ↦
    (finiteRankLinearIdeal ℝ).sum_mem (Finset.range N) fun n _ ↦ by
      have h := (finiteRankLinearIdeal ℝ).comp_mem (lpSum2In G n).toContinuousLinearMap
        (ContinuousLinearMap.id ℝ E) (hUn_fin n)
      rwa [ContinuousLinearMap.comp_id] at h
  have hUpart_cauchy : CauchySeq Upart := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail_zero : Tendsto (fun N ↦ ∑' k, ‖Δ (k + N)‖) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun n ↦ ‖Δ n‖)
    rw [Metric.tendsto_atTop] at htail_zero
    obtain ⟨N, hN⟩ := htail_zero (ε ^ 2) (sq_pos_of_pos hε)
    have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → ‖Upart b - Upart a‖ < ε := by
      intro a b ha hab
      have hle : ‖Upart b - Upart a‖ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) := by
        refine (Upart b - Upart a).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
        have hcoord : ∀ k : ℕ,
            lpSum2Proj G k ((Upart b - Upart a) x) =
            if k ∈ Finset.Ico a b then Un k x else 0 := by
          intro k
          have hdiff : Upart b - Upart a = ∑ n ∈ Finset.Ico a b, Uterm n :=
            (Finset.sum_Ico_eq_sub _ hab).symm
          rw [hdiff, FunLike.coe_sum, Finset.sum_apply, map_sum]
          have hsingle : ∀ n ∈ Finset.Ico a b, lpSum2Proj G k (Uterm n x) =
              if k = n then Un k x else 0 := by
            intro n _
            by_cases hkn : k = n
            · subst hkn
              change lpSum2Proj G k (lpSum2In G k (Un k x)) = _
              rw [lpSum2Proj_in_self, ite_eq_left rfl]
            · change lpSum2Proj G k (lpSum2In G n (Un n x)) = _
              rw [lpSum2Proj_in_ne G hkn, ite_eq_right hkn]
          rw [Finset.sum_congr rfl hsingle]
          by_cases hk : k ∈ Finset.Ico a b
          · simp [hk]
          · rw [ite_eq_right hk]
            refine Finset.sum_eq_zero fun n hn ↦ ?_
            have hkn : k ≠ n := fun h ↦ hk (h ▸ hn)
            simp [hkn]
        have hnorm_sq : ‖(Upart b - Upart a) x‖ ^ 2 = ∑ k ∈ Finset.Ico a b, ‖Un k x‖ ^ 2 := by
          rw [norm_sq_lpSum2_eq_tsum,
            tsum_eq_sum fun k hk ↦ by
              rw [hcoord k, ite_eq_right hk, norm_zero, sq, mul_zero]]
          exact Finset.sum_congr rfl fun k hk ↦ by
            rw [hcoord k, ite_eq_left hk]
        have hsum_le : ∑ k ∈ Finset.Ico a b, ‖Un k x‖ ^ 2 ≤
            (∑ k ∈ Finset.Ico a b, ‖Δ k‖) * ‖x‖ ^ 2 := by
          calc
            ∑ k ∈ Finset.Ico a b, ‖Un k x‖ ^ 2
              ≤ ∑ k ∈ Finset.Ico a b, (‖Un k‖ * ‖x‖) ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((Un k).le_opNorm x) 2
            _ = (∑ k ∈ Finset.Ico a b, ‖Un k‖ ^ 2) * ‖x‖ ^ 2 := by
              simp_rw [mul_pow, ← Finset.sum_mul]
            _ ≤ (∑ k ∈ Finset.Ico a b, ‖Δ k‖) * ‖x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hUn_sq k) (sq_nonneg _)
        have hsqrt := Real.sqrt_le_sqrt (hnorm_sq ▸ hsum_le)
        rwa [Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
          Real.sqrt_sq (norm_nonneg x)] at hsqrt
      have hIco_lt : ∑ n ∈ Finset.Ico a b, ‖Δ n‖ < ε ^ 2 := by
        have h1 : ∑ n ∈ Finset.Ico a b, ‖Δ n‖ ≤ ∑' k, ‖Δ (k + a)‖ := by
          rw [sum_Ico_shift hab]
          exact Summable.sum_le_tsum (Finset.range (b - a)) (fun _ _ ↦ norm_nonneg _)
            ((summable_nat_add_iff a).2 hΔ_summable)
        have h2 := hN a ha
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h2
        exact h1.trans_lt h2
      calc
        ‖Upart b - Upart a‖ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) := hle
        _ < Real.sqrt (ε ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hIco_lt
        _ = ε := Real.sqrt_sq hε.le
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total n m with hnm | hmn
    · exact hbound n m hn hnm
    · rw [norm_sub_rev]; exact hbound m n hm hmn
  obtain ⟨U, hU_lim⟩ := cauchySeq_tendsto_of_complete hUpart_cauchy
  let Vterm : ℕ → M →L[ℝ] F := fun n ↦ (Vn n).comp (lpSum2Proj G n)
  let Vpart : ℕ → M →L[ℝ] F := fun N ↦ ∑ n ∈ Finset.range N, Vterm n
  have hVpart_fin : ∀ N, (finiteRankLinearIdeal ℝ).mem (Vpart N) := fun N ↦
    (finiteRankLinearIdeal ℝ).sum_mem (Finset.range N) fun n _ ↦ by
      have h := (finiteRankLinearIdeal ℝ).comp_mem (ContinuousLinearMap.id ℝ F) (lpSum2Proj G n)
        (hVn_fin n)
      rwa [ContinuousLinearMap.id_comp] at h
  have hVpart_cauchy : CauchySeq Vpart := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail_zero : Tendsto (fun N ↦ ∑' k, ‖Δ (k + N)‖) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun n ↦ ‖Δ n‖)
    rw [Metric.tendsto_atTop] at htail_zero
    obtain ⟨N, hN⟩ := htail_zero (ε ^ 2) (sq_pos_of_pos hε)
    have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → ‖Vpart b - Vpart a‖ < ε := by
      intro a b ha hab
      have hle : ‖Vpart b - Vpart a‖ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) := by
        refine (Vpart b - Vpart a).opNorm_le_bound (Real.sqrt_nonneg _) fun z ↦ ?_
        have hdiff : Vpart b - Vpart a = ∑ n ∈ Finset.Ico a b, Vterm n :=
          (Finset.sum_Ico_eq_sub _ hab).symm
        rw [hdiff, FunLike.coe_sum, Finset.sum_apply]
        have hf1 : Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Vn n‖ ^ 2) ≤
            Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ ↦ hVn_sq n)
        have hf2 : Real.sqrt (∑ n ∈ Finset.Ico a b, ‖lpSum2Proj G n z‖ ^ 2) ≤ ‖z‖ := by
          have hsum_z : ∑ n ∈ Finset.Ico a b, ‖lpSum2Proj G n z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
            rw [norm_sq_lpSum2_eq_tsum]
            exact Summable.sum_le_tsum (Finset.Ico a b) (fun _ _ ↦ sq_nonneg _)
              (summable_norm_sq_lpSum2Proj G z)
          exact (Real.sqrt_le_sqrt hsum_z).trans_eq (Real.sqrt_sq (norm_nonneg z))
        calc
          ‖∑ n ∈ Finset.Ico a b, Vterm n z‖
            ≤ ∑ n ∈ Finset.Ico a b, ‖Vterm n z‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Ico a b, ‖Vn n‖ * ‖lpSum2Proj G n z‖ :=
              Finset.sum_le_sum fun n _ ↦ (Vn n).le_opNorm _
          _ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Vn n‖ ^ 2) *
                Real.sqrt (∑ n ∈ Finset.Ico a b, ‖lpSum2Proj G n z‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico a b) _ _
          _ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) * ‖z‖ :=
              mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hIco_lt : ∑ n ∈ Finset.Ico a b, ‖Δ n‖ < ε ^ 2 := by
        have h1 : ∑ n ∈ Finset.Ico a b, ‖Δ n‖ ≤ ∑' k, ‖Δ (k + a)‖ := by
          rw [sum_Ico_shift hab]
          exact Summable.sum_le_tsum (Finset.range (b - a)) (fun _ _ ↦ norm_nonneg _)
            ((summable_nat_add_iff a).2 hΔ_summable)
        have h2 := hN a ha
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h2
        exact h1.trans_lt h2
      calc
        ‖Vpart b - Vpart a‖ ≤ Real.sqrt (∑ n ∈ Finset.Ico a b, ‖Δ n‖) := hle
        _ < Real.sqrt (ε ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hIco_lt
        _ = ε := Real.sqrt_sq hε.le
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total n m with hnm | hmn
    · exact hbound n m hn hnm
    · rw [norm_sub_rev]; exact hbound m n hm hmn
  obtain ⟨V, hV_lim⟩ := cauchySeq_tendsto_of_complete hVpart_cauchy
  refine ⟨M, V, U,
    (mem_approximableLinearIdeal_iff_seq V).2 ⟨Vpart, hVpart_fin, hV_lim⟩,
    (mem_approximableLinearIdeal_iff_seq U).2 ⟨Upart, hUpart_fin, hU_lim⟩, ?_⟩
  ext x
  have hdiag_eq : ∀ N : ℕ, Vpart N (Upart N x) = ∑ n ∈ Finset.range N, Δ n x := by
    intro N
    change (∑ n ∈ Finset.range N, Vterm n) ((∑ k ∈ Finset.range N, Uterm k) x) = _
    rw [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hinner : ∀ n ∈ Finset.range N, Vterm n (Uterm k x) =
        if n = k then Δ k x else 0 := by
      intro n _
      by_cases hnk : n = k
      · subst hnk
        rw [ite_eq_left rfl]
        change Vn n (lpSum2Proj G n (lpSum2In G n (Un n x))) = Δ n x
        rw [lpSum2Proj_in_self, hΔ_eq, ContinuousLinearMap.comp_apply]
      · rw [ite_eq_right hnk]
        change Vn n (lpSum2Proj G n (lpSum2In G k (Un k x))) = 0
        rw [lpSum2Proj_in_ne G hnk, map_zero]
    rw [Finset.sum_congr rfl hinner]
    simp [hk]
  have hUx : Tendsto (fun N ↦ Upart N x) atTop (𝓝 (U x)) :=
    (((ContinuousLinearMap.apply ℝ M x).continuous.tendsto U).comp hU_lim)
  have hlim1 : Tendsto (fun N ↦ Vpart N (Upart N x)) atTop (𝓝 (V (U x))) :=
    tendsto_clm_apply_of_tendsto hV_lim hUx
  have hlim2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, Δ n x) atTop (𝓝 (T x)) := by
    have hcomp := (((ContinuousLinearMap.apply ℝ F x).continuous.tendsto T).comp
      hT_hasSum.tendsto_sum_nat)
    have hfun : ((ContinuousLinearMap.apply ℝ F x) ∘ fun N ↦ ∑ n ∈ Finset.range N, Δ n) =
        fun N ↦ ∑ n ∈ Finset.range N, Δ n x := by
      ext N; simp
    rwa [hfun] at hcomp
  exact (tendsto_nhds_unique hlim1 (by simpa [hdiag_eq] using hlim2)).symm

/-- Proposition 17 (`main.tex:685-688`): for every closed linear operator
ideal $\mathfrak{A}$, the associated minimal nonlinear ideal coincides with the approximable
nonlinear ideal: $(\mathfrak{A})^L_{\mathrm{min}} = \mathfrak{G}^L$. -/
theorem min_eq_approximableNonlinearIdeal_of_isClosed {A : OperatorIdeal ℝ}
    (hA : A.IsClosedIdeal) : A.min = approximableNonlinearIdeal := by
  refine le_antisymm (fun {_ _ _} h ↦ min_le_approximableNonlinearIdeal A h) ?_
  intro X F T hT
  have hGA : approximableLinearIdeal ℝ ≤ A := approximableLinearIdeal_le_of_isClosed hA
  obtain ⟨G₀, V, C, hV, hC, rfl⟩ := (idealProduct_approximable_iff T).2 hT
  obtain ⟨F₀, B, T₀, hB, hT₀, rfl⟩ := exists_approximableLinear_factorization hV
  exact isMonotoneSemiProcedure_min hGA ⟨G₀, F₀, B, T₀, C, hB, hT₀, hC, rfl⟩

/-- Proposition 17 (`main.tex:685-688`): the minimal nonlinear ideal generated
by $\mathfrak{G}$ equals $\mathfrak{G}^L$, i.e. $(\mathfrak{G})^L_{\mathrm{min}} =
\mathfrak{G}^L$. -/
theorem approximableLinearIdeal_min_eq :
    (approximableLinearIdeal ℝ).min = approximableNonlinearIdeal :=
  min_eq_approximableNonlinearIdeal_of_isClosed (isClosedIdeal_approximableLinearIdeal ℝ)

end Papers.arxiv_1806_06060
