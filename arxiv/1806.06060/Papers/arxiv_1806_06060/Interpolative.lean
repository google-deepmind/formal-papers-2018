module

public import Papers.arxiv_1806_06060.Procedures

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lipschitz Interpolative Nonlinear Ideal Procedure (Metric-to-Banach)

Formalizes U. Matter's interpolative ideal procedure extended to nonlinear Lipschitz operator
ideals between pointed metric spaces $X$ and real Banach spaces $F$. Further properties
(monotonicity in $\theta$, iteration, $\theta = 0$ comparison with the injective hull, the
two-ideal generalization, and completeness counterexamples) are proved in
`Papers.arxiv_1806_06060.InterpolativeProps`.

## Main declarations

- `IsInterpolativeFactor`, `interpMem`,
  `interpValueSet`, `interpNorm`,
  `interpNorm_le_of_factor`, `le_interpNorm_iff`,
  `interpNorm_nonneg`, `norm_le_interpNorm`,
  `NormedNonlinearIdeal.interp`:
  the interpolative normed nonlinear ideal $[\mathfrak{A}^L_\theta, \mathbf{A}^L_\theta]$ for
  $0 \le \theta < 1$.
- `NormedNonlinearIdeal.isInjective_interp`,
  `NormedNonlinearIdeal.inj_pnorm_interp_eq`:
  injectivity of $[\mathfrak{A}^L_\theta, \mathbf{A}^L_\theta]$ for any normed nonlinear ideal.
- `BanachNonlinearIdeal.isComplete_interp`,
  `BanachNonlinearIdeal.interp`:
  completeness of $[\mathfrak{A}^L_\theta, \mathbf{A}^L_\theta]$ whenever $[\mathfrak{A}^L,
  \mathbf{A}^L]$ is a Banach nonlinear ideal.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Subsection 3.3:
  - Definition 3 (lines 753–766, Eqs. (10)–(11)):
    `IsInterpolativeFactor`, `interpMem`, `interpValueSet`, `interpNorm`, `norm_le_interpNorm`.
  - Proposition 20 (lines 769–833): `NormedNonlinearIdeal.interp`,
    `NormedNonlinearIdeal.isInjective_interp`, `NormedNonlinearIdeal.inj_pnorm_interp_eq`,
    `BanachNonlinearIdeal.isComplete_interp`, `BanachNonlinearIdeal.interp`.

## Formalization notes

- In Proposition 20, the completeness step $(\widetilde{PNOI_3})$ requires the
  starting ideal $[\mathfrak{A}^L, \mathbf{A}^L]$ to be a Banach (complete) nonlinear ideal; a
  compiling counterexample on the incomplete normed nonlinear ideal $[\mathfrak{F}^L, \mathrm{Lip}]$
  is proved in `InterpolativeProps.lean` and documented in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Elementary weighted Hölder lemmas for $0 \le \theta < 1$ -/

/-- Weighted two-term Hölder inequality
$a_1^{1-\theta} b_1^\theta + a_2^{1-\theta} b_2^\theta \le
(a_1 + a_2)^{1-\theta} (b_1 + b_2)^\theta$ for $0 \le \theta < 1$ and $a_i, b_i \ge 0$. -/
private lemma add_rpow_mul_rpow_le {a₁ a₂ b₁ b₂ θ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    a₁ ^ (1 - θ) * b₁ ^ θ + a₂ ^ (1 - θ) * b₂ ^ θ ≤
      (a₁ + a₂) ^ (1 - θ) * (b₁ + b₂) ^ θ := by
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · simp
  · have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
    let p : ℝ := 1 / (1 - θ)
    let q : ℝ := 1 / θ
    have hpq : p.HolderConjugate q :=
      Real.holderConjugate_one_div h1θ hθ_pos (sub_add_cancel 1 θ)
    have hR := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i : Fin 2 ↦ if i = 0 then a₁ ^ (1 - θ) else a₂ ^ (1 - θ))
      (fun i : Fin 2 ↦ if i = 0 then b₁ ^ θ else b₂ ^ θ) hpq
    have hlhs : ∑ i : Fin 2,
        (if i = 0 then a₁ ^ (1 - θ) else a₂ ^ (1 - θ)) *
        (if i = 0 then b₁ ^ θ else b₂ ^ θ) =
        a₁ ^ (1 - θ) * b₁ ^ θ + a₂ ^ (1 - θ) * b₂ ^ θ := by
      rw [Fin.sum_univ_two]; simp
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hrhs1 : (∑ i : Fin 2,
        |if i = 0 then a₁ ^ (1 - θ) else a₂ ^ (1 - θ)| ^ p) ^ (1 / p) =
        (a₁ + a₂) ^ (1 - θ) := by
      rw [Fin.sum_univ_two]
      simp only [h10, ↓reduceIte]
      rw [abs_of_nonneg (Real.rpow_nonneg ha₁ _), abs_of_nonneg (Real.rpow_nonneg ha₂ _),
        ← Real.rpow_mul ha₁, ← Real.rpow_mul ha₂]
      have hm : (1 - θ) * p = 1 := mul_one_div_cancel h1θ.ne'
      have hd : 1 / p = 1 - θ := one_div_one_div (1 - θ)
      rw [hm, Real.rpow_one, Real.rpow_one, hd]
    have hrhs2 : (∑ i : Fin 2,
        |if i = 0 then b₁ ^ θ else b₂ ^ θ| ^ q) ^ (1 / q) =
        (b₁ + b₂) ^ θ := by
      rw [Fin.sum_univ_two]
      simp only [h10, ↓reduceIte]
      rw [abs_of_nonneg (Real.rpow_nonneg hb₁ _), abs_of_nonneg (Real.rpow_nonneg hb₂ _),
        ← Real.rpow_mul hb₁, ← Real.rpow_mul hb₂]
      have hm : θ * q = 1 := mul_one_div_cancel hθ_pos.ne'
      have hd : 1 / q = θ := one_div_one_div θ
      rw [hm, Real.rpow_one, Real.rpow_one, hd]
    rw [hlhs, hrhs1, hrhs2] at hR
    exact hR

/-- Infinite-series weighted Hölder inequality
$\sum_n a_n^{1-\theta} b_n^\theta \le (\sum_n a_n)^{1-\theta} (\sum_n b_n)^\theta$
for summable nonnegative sequences and $0 \le \theta < 1$. -/
private lemma tsum_rpow_mul_rpow_le {a b : ℕ → ℝ} {θ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (ha_sum : Summable a) (hb_sum : Summable b) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun n ↦ a n ^ (1 - θ) * b n ^ θ) ∧
      (∑' n, a n ^ (1 - θ) * b n ^ θ) ≤ (∑' n, a n) ^ (1 - θ) * (∑' n, b n) ^ θ := by
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ^ (1 - θ) * b n ^ θ ≤
      (∑ n ∈ Finset.range N, a n) ^ (1 - θ) * (∑ n ∈ Finset.range N, b n) ^ θ := by
    intro N
    induction N with
    | zero =>
      simp [Real.zero_rpow (sub_pos.2 hθ1).ne']
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ a, Finset.sum_range_succ b]
      calc
        (∑ x ∈ Finset.range k, a x ^ (1 - θ) * b x ^ θ) + a k ^ (1 - θ) * b k ^ θ
          ≤ (∑ x ∈ Finset.range k, a x) ^ (1 - θ) * (∑ x ∈ Finset.range k, b x) ^ θ +
              a k ^ (1 - θ) * b k ^ θ := add_le_add ih le_rfl
        _ ≤ (∑ x ∈ Finset.range k, a x + a k) ^ (1 - θ) *
              (∑ x ∈ Finset.range k, b x + b k) ^ θ :=
          add_rpow_mul_rpow_le (Finset.sum_nonneg fun i _ ↦ ha i) (ha k)
            (Finset.sum_nonneg fun i _ ↦ hb i) (hb k) hθ0 hθ1
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ^ (1 - θ) * b n ^ θ ≤
      (∑' n, a n) ^ (1 - θ) * (∑' n, b n) ^ θ := fun N ↦
    (hfin N).trans <| mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ ha i)
        (Summable.sum_le_tsum _ (fun i _ ↦ ha i) ha_sum) (sub_nonneg.2 hθ1.le))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ hb i)
        (Summable.sum_le_tsum _ (fun i _ ↦ hb i) hb_sum) hθ0)
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ hb i) _)
      (Real.rpow_nonneg (tsum_nonneg ha) _)
  have hsum : Summable (fun n ↦ a n ^ (1 - θ) * b n ^ θ) :=
    summable_of_sum_range_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (ha n) _)
      (Real.rpow_nonneg (hb n) _)) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbound⟩

/-! ### 2. Interpolative nonlinear ideal construction and properties -/

/-- Definition 3 (Eq. (10) `main.tex:753-758`):
interpolative domination witness $S \in \mathfrak{A}^L(X, G)$ into a real Banach space $G$
dominating $T : X \to F$ with exponent $\theta \in \mathbb{R}$ via
$\|T x' - T x''\|_F \le \|S x' - S x''\|_G^{1-\theta} \cdot d_X(x', x'')^\theta$ for all
$x', x'' \in X$. -/
@[expose]
def IsInterpolativeFactor (A : NormedNonlinearIdeal) (θ : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F)
    (G : RealBanachSpace) (S : LipOp X G) : Prop :=
  A.mem S ∧ ∀ x' x'' : X,
    ‖T x' - T x''‖ ≤ ‖S x' - S x''‖ ^ (1 - θ) * dist x' x'' ^ θ

/-- Membership predicate for the interpolative component $\mathfrak{A}^L_\theta(X, F)$
(Definition 3, `main.tex:753-758`): there exist a real Banach space $G$ and an
interpolative witness $S \in \mathfrak{A}^L(X, G)$ dominating $T$ with exponent $\theta$. -/
@[expose]
def interpMem (A : NormedNonlinearIdeal) (θ : ℝ) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) : Prop :=
  ∃ (G : RealBanachSpace) (S : LipOp X G), IsInterpolativeFactor A θ T G S

/-- Set of admissible witness values $\mathbf{A}^L(S)^{1-\theta}$ over all interpolative
witnesses $(G, S)$ for $T$ with exponent $\theta$ (Definition 3, Eq. (11)
`main.tex:758-763`). -/
@[expose]
def interpValueSet (A : NormedNonlinearIdeal) (θ : ℝ) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) : Set ℝ :=
  {v : ℝ | ∃ (G : RealBanachSpace) (S : LipOp X G),
    IsInterpolativeFactor A θ T G S ∧ v = A.pnorm S ^ (1 - θ)}

/-- Definition 3 (Eq. (11) `main.tex:758-763`): the
interpolative norm $\mathbf{A}^L_\theta(T) := \inf \mathbf{A}^L(S)^{1-\theta}$ taken over all
interpolative witnesses $(G, S)$ for $T$. -/
@[expose]
def interpNorm (A : NormedNonlinearIdeal) (θ : ℝ) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) : ℝ :=
  sInf (interpValueSet A θ T)

private lemma interpValueSet_bddBelow (A : NormedNonlinearIdeal) (θ : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    BddBelow (interpValueSet A θ T) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨G, S, ⟨hS, -⟩, rfl⟩
  exact Real.rpow_nonneg (A.pnorm_nonneg hS) _

private lemma interpValueSet_nonempty {A : NormedNonlinearIdeal} {θ : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : interpMem A θ T) : (interpValueSet A θ T).Nonempty := by
  obtain ⟨G, S, hGS⟩ := hT
  exact ⟨A.pnorm S ^ (1 - θ), G, S, hGS, rfl⟩

/-- Upper bound on $\mathbf{A}^L_\theta(T)$ from any interpolative witness $(G, S)$. -/
theorem interpNorm_le_of_factor {A : NormedNonlinearIdeal} {θ : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    {G : RealBanachSpace} {S : LipOp X G} (h : IsInterpolativeFactor A θ T G S) :
    interpNorm A θ T ≤ A.pnorm S ^ (1 - θ) :=
  csInf_le (interpValueSet_bddBelow A θ T) ⟨G, S, h, rfl⟩

/-- Lower bound characterization for $\mathbf{A}^L_\theta(T)$ when
$T \in \mathfrak{A}^L_\theta(X, F)$. -/
theorem le_interpNorm_iff {A : NormedNonlinearIdeal} {θ : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : interpMem A θ T) {c : ℝ} :
    c ≤ interpNorm A θ T ↔
      ∀ (G : RealBanachSpace) (S : LipOp X G),
        IsInterpolativeFactor A θ T G S → c ≤ A.pnorm S ^ (1 - θ) := by
  rw [interpNorm, le_csInf_iff (interpValueSet_bddBelow A θ T) (interpValueSet_nonempty hT)]
  constructor
  · intro h G S hGS; exact h _ ⟨G, S, hGS, rfl⟩
  · rintro h _ ⟨G, S, hGS, rfl⟩; exact h G S hGS

/-- Nonnegativity of $\mathbf{A}^L_\theta(T)$. -/
theorem interpNorm_nonneg (A : NormedNonlinearIdeal) (θ : ℝ) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) : 0 ≤ interpNorm A θ T := by
  by_cases hT : interpMem A θ T
  · exact (le_interpNorm_iff hT).2 fun G S hGS ↦ Real.rpow_nonneg (A.pnorm_nonneg hGS.1) _
  · have hemp : interpValueSet A θ T = ∅ := by
      ext v; simp only [interpValueSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨G, S, hGS, -⟩; exact hT ⟨G, S, hGS⟩
    simp [interpNorm, hemp]

/-- Every operator $T \in \mathfrak{A}^L_\theta(X, F)$ satisfies
$\mathrm{Lip}(T) \le \mathbf{A}^L_\theta(T)$ for $\theta < 1$ (Definition 3,
`main.tex:765`). -/
theorem norm_le_interpNorm {A : NormedNonlinearIdeal} {θ : ℝ} (hθ1 : θ < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F} (hT : interpMem A θ T) :
    ‖T‖ ≤ interpNorm A θ T := by
  refine (le_interpNorm_iff hT).2 fun G S ⟨hS_mem, hdom⟩ ↦ ?_
  refine (T.norm_le_iff (Real.rpow_nonneg (A.pnorm_nonneg hS_mem) _)).2 fun x' x'' ↦ ?_
  calc
    ‖T x' - T x''‖ ≤ ‖S x' - S x''‖ ^ (1 - θ) * dist x' x'' ^ θ := hdom x' x''
    _ ≤ (‖S‖ * dist x' x'') ^ (1 - θ) * dist x' x'' ^ θ :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (S.norm_sub_le_norm_mul_dist x' x'')
          (sub_nonneg.2 hθ1.le))
        (Real.rpow_nonneg dist_nonneg _)
    _ ≤ (A.pnorm S * dist x' x'') ^ (1 - θ) * dist x' x'' ^ θ :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg (norm_nonneg S) dist_nonneg)
          (mul_le_mul_of_nonneg_right (A.norm_le_pnorm hS_mem) dist_nonneg)
          (sub_nonneg.2 hθ1.le))
        (Real.rpow_nonneg dist_nonneg _)
    _ = A.pnorm S ^ (1 - θ) * (dist x' x'' ^ (1 - θ) * dist x' x'' ^ θ) := by
      rw [Real.mul_rpow (A.pnorm_nonneg hS_mem) dist_nonneg, mul_assoc]
    _ = A.pnorm S ^ (1 - θ) * dist x' x'' := by
      congr 1
      by_cases hd : dist x' x'' = 0
      · rw [hd, Real.zero_rpow (sub_pos.2 hθ1).ne', zero_mul]
      · have hdpos : 0 < dist x' x'' := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
        rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]

/-- Existence of near-optimal witnesses for $\mathbf{A}^L_\theta(T)$ without assuming $X$ is
nontrivial. -/
private lemma exists_factor_lt {A : NormedNonlinearIdeal} {θ : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace}
    {T : LipOp X F} (hT : interpMem A θ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : RealBanachSpace) (S : LipOp X G),
      IsInterpolativeFactor A θ T G S ∧
      A.pnorm S ^ (1 - θ) < interpNorm A θ T + ε := by
  obtain ⟨v, ⟨G, S, hGS, rfl⟩, hv⟩ :=
    exists_lt_of_csInf_lt (interpValueSet_nonempty hT) (lt_add_of_pos_right (interpNorm A θ T) hε)
  exact ⟨G, S, hGS, hv⟩

/-- Any operator dominated by a witness of ideal norm zero is identically zero. -/
private lemma eq_zero_of_factor_pnorm_zero {A : NormedNonlinearIdeal} {θ : ℝ} (hθ1 : θ < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F} {G : RealBanachSpace}
    {S : LipOp X G} (hw : IsInterpolativeFactor A θ T G S) (h0 : A.pnorm S = 0) :
    T = 0 := by
  have hS0 : S = 0 := norm_le_zero_iff.1 (h0 ▸ A.norm_le_pnorm hw.1)
  refine norm_le_zero_iff.1 ((T.norm_le_iff le_rfl).2 fun x' x'' ↦ ?_)
  have hd := hw.2 x' x''
  simpa [hS0, Real.zero_rpow (sub_pos.2 hθ1).ne'] using hd

/-- Explicit interpolative witness and norm evaluation for an elementary rank-one operator. -/
private lemma isInterpolativeFactor_rankOne (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    (g : LipDual X) (e : F) :
    let c : ℝ := (‖g‖ * ‖e‖) ^ (θ / (1 - θ))
    let S : LipOp X F := c • rankOne g e
    IsInterpolativeFactor A θ (rankOne g e) F S ∧ A.pnorm S ^ (1 - θ) = ‖g‖ * ‖e‖ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  let c : ℝ := (‖g‖ * ‖e‖) ^ (θ / (1 - θ))
  let S : LipOp X F := c • rankOne g e
  have hc0 : 0 ≤ c := Real.rpow_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg e)) _
  refine ⟨⟨A.smul_mem c (A.rankOne_mem g e), fun x' x'' ↦ ?_⟩, ?_⟩
  · have hS_diff : ‖S x' - S x''‖ = c * (|g x' - g x''| * ‖e‖) := by
      simp only [S, LipOp.smul_apply, rankOne_apply, ← smul_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hc0]
    rw [hS_diff, Real.mul_rpow hc0 (mul_nonneg (abs_nonneg _) (norm_nonneg e))]
    have hc_pow : c ^ (1 - θ) = (‖g‖ * ‖e‖) ^ θ := by
      dsimp [c]
      rw [← Real.rpow_mul (mul_nonneg (norm_nonneg g) (norm_nonneg e)),
        div_mul_cancel₀ θ h1θ.ne']
    rw [hc_pow]
    have hlhs : ‖rankOne g e x' - rankOne g e x''‖ = |g x' - g x''| * ‖e‖ := by
      simp only [rankOne_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [hlhs]
    by_cases hzero : |g x' - g x''| * ‖e‖ = 0
    · rw [hzero, Real.zero_rpow h1θ.ne', mul_zero, zero_mul]
    · have hpos : 0 < |g x' - g x''| * ‖e‖ :=
        lt_of_le_of_ne (mul_nonneg (abs_nonneg _) (norm_nonneg e)) (Ne.symm hzero)
      have hg_le : |g x' - g x''| * ‖e‖ ≤ (‖g‖ * ‖e‖) * dist x' x'' := by
        have hg1 : |g x' - g x''| ≤ ‖g‖ * dist x' x'' := by
          simpa [Real.norm_eq_abs] using g.norm_sub_le_norm_mul_dist x' x''
        calc
          |g x' - g x''| * ‖e‖ ≤ (‖g‖ * dist x' x'') * ‖e‖ :=
            mul_le_mul_of_nonneg_right hg1 (norm_nonneg e)
          _ = (‖g‖ * ‖e‖) * dist x' x'' := by ring
      have hpow := Real.rpow_le_rpow hpos.le hg_le hθ0
      rw [Real.mul_rpow (mul_nonneg (norm_nonneg g) (norm_nonneg e)) dist_nonneg] at hpow
      calc
        |g x' - g x''| * ‖e‖
          = (|g x' - g x''| * ‖e‖) ^ (1 - θ) * (|g x' - g x''| * ‖e‖) ^ θ := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (|g x' - g x''| * ‖e‖) ^ (1 - θ) * ((‖g‖ * ‖e‖) ^ θ * dist x' x'' ^ θ) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hpos.le _)
        _ = (‖g‖ * ‖e‖) ^ θ * (|g x' - g x''| * ‖e‖) ^ (1 - θ) * dist x' x'' ^ θ := by ring
  · rw [A.pnorm_smul c (A.rankOne_mem g e), abs_of_nonneg hc0, A.pnorm_rankOne]
    by_cases hge : ‖g‖ * ‖e‖ = 0
    · simp [c, hge, Real.zero_rpow h1θ.ne']
    · have hge_pos : 0 < ‖g‖ * ‖e‖ :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg g) (norm_nonneg e)) (Ne.symm hge)
      dsimp [c]
      rw [Real.mul_rpow hc0 hge_pos.le, ← Real.rpow_mul hge_pos.le,
        div_mul_cancel₀ θ h1θ.ne', ← Real.rpow_add hge_pos, add_sub_cancel, Real.rpow_one]

/-- Interpolative witness for the sum of two operators from positive-norm witnesses. -/
private lemma isInterpolativeFactor_add_of_pos (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    {T₁ T₂ : LipOp X F} {G₁ G₂ : RealBanachSpace} {S₁ : LipOp X G₁} {S₂ : LipOp X G₂}
    (hw₁ : IsInterpolativeFactor A θ T₁ G₁ S₁) (hw₂ : IsInterpolativeFactor A θ T₂ G₂ S₂)
    (hp₁ : 0 < A.pnorm S₁) (hp₂ : 0 < A.pnorm S₂) :
    ∃ (G : RealBanachSpace) (S : LipOp X G),
      IsInterpolativeFactor A θ (T₁ + T₂) G S ∧
      A.pnorm S ^ (1 - θ) ≤ A.pnorm S₁ ^ (1 - θ) + A.pnorm S₂ ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  obtain ⟨hS₁, hdom₁⟩ := hw₁
  obtain ⟨hS₂, hdom₂⟩ := hw₂
  let G := lpSum1Two G₁ G₂
  let csum : ℝ := A.pnorm S₁ ^ (1 - θ) + A.pnorm S₂ ^ (1 - θ)
  let S₀ : LipOp X G :=
    (A.pnorm S₁ ^ (-θ)) • (S₁.compLeft (lpSum1TwoInl G₁ G₂).toContinuousLinearMap) +
    (A.pnorm S₂ ^ (-θ)) • (S₂.compLeft (lpSum1TwoInr G₁ G₂).toContinuousLinearMap)
  let S : LipOp X G := (csum ^ (θ / (1 - θ))) • S₀
  have hS₀_mem : A.mem S₀ :=
    A.add_mem (A.smul_mem _ (A.compLeft_mem _ hS₁)) (A.smul_mem _ (A.compLeft_mem _ hS₂))
  have hwit : IsInterpolativeFactor A θ (T₁ + T₂) G S := by
    refine ⟨A.smul_mem _ hS₀_mem, fun x' x'' ↦ ?_⟩
    have hS₀_norm : ‖S₀ x' - S₀ x''‖ =
        A.pnorm S₁ ^ (-θ) * ‖S₁ x' - S₁ x''‖ + A.pnorm S₂ ^ (-θ) * ‖S₂ x' - S₂ x''‖ := by
      have hsub : S₀ x' - S₀ x'' =
          lpSum1TwoInl G₁ G₂ ((A.pnorm S₁ ^ (-θ)) • (S₁ x' - S₁ x'')) +
          lpSum1TwoInr G₁ G₂ ((A.pnorm S₂ ^ (-θ)) • (S₂ x' - S₂ x'')) := by
        simp only [S₀, LipOp.add_apply, LipOp.smul_apply, LipOp.compLeft_apply,
          LinearIsometry.coe_toContinuousLinearMap, map_smul, map_sub, smul_sub]
        abel
      rw [hsub, norm_lpSum1Two_add, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hp₁ _), abs_of_pos (Real.rpow_pos_of_pos hp₂ _)]
    have hterm (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
        s ^ (1 - θ) = (a ^ (-θ) * s) ^ (1 - θ) * (a ^ (1 - θ)) ^ θ := by
      rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) hs, ← Real.rpow_mul ha.le,
        ← Real.rpow_mul ha.le, mul_right_comm, ← Real.rpow_add ha]
      have hexp : -θ * (1 - θ) + (1 - θ) * θ = 0 := by ring
      rw [hexp, Real.rpow_zero, one_mul]
    calc
      ‖(T₁ + T₂) x' - (T₁ + T₂) x''‖
        = ‖(T₁ x' - T₁ x'') + (T₂ x' - T₂ x'')‖ := by simp only [LipOp.add_apply]; abel_nf
      _ ≤ ‖T₁ x' - T₁ x''‖ + ‖T₂ x' - T₂ x''‖ := _root_.norm_add_le _ _
      _ ≤ (‖S₁ x' - S₁ x''‖ ^ (1 - θ) + ‖S₂ x' - S₂ x''‖ ^ (1 - θ)) * dist x' x'' ^ θ := by
          rw [add_mul]; exact add_le_add (hdom₁ x' x'') (hdom₂ x' x'')
      _ = ((A.pnorm S₁ ^ (-θ) * ‖S₁ x' - S₁ x''‖) ^ (1 - θ) * (A.pnorm S₁ ^ (1 - θ)) ^ θ +
           (A.pnorm S₂ ^ (-θ) * ‖S₂ x' - S₂ x''‖) ^ (1 - θ) * (A.pnorm S₂ ^ (1 - θ)) ^ θ) *
           dist x' x'' ^ θ := by
          rw [← hterm _ _ hp₁ (norm_nonneg _), ← hterm _ _ hp₂ (norm_nonneg _)]
      _ ≤ (‖S₀ x' - S₀ x''‖ ^ (1 - θ) * csum ^ θ) * dist x' x'' ^ θ := by
          gcongr
          rw [hS₀_norm]
          exact add_rpow_mul_rpow_le (by positivity) (by positivity)
            (by positivity) (by positivity) hθ0 hθ1
      _ = ‖S x' - S x''‖ ^ (1 - θ) * dist x' x'' ^ θ := by
          have hcsum : 0 ≤ csum := by positivity
          have hS_diff : ‖S x' - S x''‖ = csum ^ (θ / (1 - θ)) * ‖S₀ x' - S₀ x''‖ := by
            simp only [S, LipOp.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg hcsum _)]
          rw [hS_diff, Real.mul_rpow (Real.rpow_nonneg hcsum _) (norm_nonneg _),
            ← Real.rpow_mul hcsum, div_mul_cancel₀ θ h1θ.ne']
          ring
  have hleft1 : A.pnorm (S₁.compLeft (lpSum1TwoInl G₁ G₂).toContinuousLinearMap) ≤ A.pnorm S₁ := by
    have h2 : ‖(lpSum1TwoInl G₁ G₂).toContinuousLinearMap‖ * A.pnorm S₁ ≤ 1 * A.pnorm S₁ :=
      mul_le_mul_of_nonneg_right
        (LinearIsometry.norm_toContinuousLinearMap_le (lpSum1TwoInl G₁ G₂))
        (A.pnorm_nonneg hS₁)
    rw [one_mul] at h2
    exact (A.pnorm_compLeft_le _ hS₁).trans h2
  have hleft2 : A.pnorm (S₂.compLeft (lpSum1TwoInr G₁ G₂).toContinuousLinearMap) ≤ A.pnorm S₂ := by
    have h2 : ‖(lpSum1TwoInr G₁ G₂).toContinuousLinearMap‖ * A.pnorm S₂ ≤ 1 * A.pnorm S₂ :=
      mul_le_mul_of_nonneg_right
        (LinearIsometry.norm_toContinuousLinearMap_le (lpSum1TwoInr G₁ G₂))
        (A.pnorm_nonneg hS₂)
    rw [one_mul] at h2
    exact (A.pnorm_compLeft_le _ hS₂).trans h2
  have hS₀_pnorm : A.pnorm S₀ ≤ csum := by
    calc
      A.pnorm S₀
        ≤ A.pnorm ((A.pnorm S₁ ^ (-θ)) •
              (S₁.compLeft (lpSum1TwoInl G₁ G₂).toContinuousLinearMap)) +
          A.pnorm ((A.pnorm S₂ ^ (-θ)) •
              (S₂.compLeft (lpSum1TwoInr G₁ G₂).toContinuousLinearMap)) :=
          A.norm_add_le (A.smul_mem _ (A.compLeft_mem _ hS₁))
            (A.smul_mem _ (A.compLeft_mem _ hS₂))
      _ ≤ A.pnorm S₁ ^ (-θ) * A.pnorm S₁ + A.pnorm S₂ ^ (-θ) * A.pnorm S₂ := by
          rw [A.pnorm_smul _ (A.compLeft_mem _ hS₁), A.pnorm_smul _ (A.compLeft_mem _ hS₂),
            abs_of_pos (Real.rpow_pos_of_pos hp₁ _), abs_of_pos (Real.rpow_pos_of_pos hp₂ _)]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hleft1 (by positivity))
            (mul_le_mul_of_nonneg_left hleft2 (by positivity))
      _ = csum := by
          have hpow1 : A.pnorm S₁ ^ (-θ) * A.pnorm S₁ = A.pnorm S₁ ^ (1 - θ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (A.pnorm S₁)]
            rw [← Real.rpow_add hp₁]; congr 1; ring
          have hpow2 : A.pnorm S₂ ^ (-θ) * A.pnorm S₂ = A.pnorm S₂ ^ (1 - θ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (A.pnorm S₂)]
            rw [← Real.rpow_add hp₂]; congr 1; ring
          rw [hpow1, hpow2]
  have hcsum_pos : 0 < csum := by positivity
  have hS_pnorm : A.pnorm S ^ (1 - θ) ≤ csum := by
    rw [A.pnorm_smul _ hS₀_mem, abs_of_pos (Real.rpow_pos_of_pos hcsum_pos _),
      Real.mul_rpow (by positivity) (A.pnorm_nonneg hS₀_mem), ← Real.rpow_mul hcsum_pos.le,
      div_mul_cancel₀ θ h1θ.ne']
    calc
      csum ^ θ * A.pnorm S₀ ^ (1 - θ) ≤ csum ^ θ * csum ^ (1 - θ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (A.pnorm_nonneg hS₀_mem) hS₀_pnorm h1θ.le)
          (by positivity)
      _ = csum := by rw [← Real.rpow_add hcsum_pos, add_sub_cancel, Real.rpow_one]
  exact ⟨G, S, hwit, hS_pnorm⟩

/-- Interpolative witness for two-sided ideal composition `LipOp.comp B T C`. -/
private lemma isInterpolativeFactor_comp (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X₀ X : PointedMetricSpace} {F F₀ : RealBanachSpace}
    (B : F →L[ℝ] F₀) {T : LipOp X F} (C : LipMap X₀ X) {G : RealBanachSpace}
    {S : LipOp X G} (hw : IsInterpolativeFactor A θ T G S) :
    let c : ℝ := ‖B‖ ^ (1 / (1 - θ)) * C.lipConst ^ (θ / (1 - θ))
    let S' : LipOp X₀ G := c • S.compRight C
    IsInterpolativeFactor A θ (LipOp.comp B T C) G S' ∧
      A.pnorm S' ^ (1 - θ) ≤ (‖B‖ * C.lipConst ^ θ) * (A.pnorm S * C.lipConst) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  obtain ⟨hS, hdom⟩ := hw
  let c : ℝ := ‖B‖ ^ (1 / (1 - θ)) * C.lipConst ^ (θ / (1 - θ))
  let S' : LipOp X₀ G := c • S.compRight C
  have hc0 : 0 ≤ c :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg B) _) (Real.rpow_nonneg C.lipConst_nonneg _)
  have hc_pow : c ^ (1 - θ) = ‖B‖ * C.lipConst ^ θ := by
    dsimp [c]
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg B) _)
      (Real.rpow_nonneg C.lipConst_nonneg _),
      ← Real.rpow_mul (norm_nonneg B), one_div_mul_cancel h1θ.ne', Real.rpow_one,
      ← Real.rpow_mul C.lipConst_nonneg, div_mul_cancel₀ θ h1θ.ne']
  refine ⟨⟨A.smul_mem c (A.compRight_mem C hS), fun x' x'' ↦ ?_⟩, ?_⟩
  · have hn : ‖S' x' - S' x''‖ = c * ‖S (C x') - S (C x'')‖ := by
      simp only [S', LipOp.smul_apply, LipOp.compRight_apply, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hc0]
    calc
      ‖LipOp.comp B T C x' - LipOp.comp B T C x''‖
        = ‖B (T (C x') - T (C x''))‖ := by simp [map_sub]
      _ ≤ ‖B‖ * ‖T (C x') - T (C x'')‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (‖S (C x') - S (C x'')‖ ^ (1 - θ) * dist (C x') (C x'') ^ θ) :=
        mul_le_mul_of_nonneg_left (hdom (C x') (C x'')) (norm_nonneg B)
      _ ≤ ‖B‖ * (‖S (C x') - S (C x'')‖ ^ (1 - θ) * (C.lipConst * dist x' x'') ^ θ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (C.dist_le_lipConst_mul_dist x' x'') hθ0)
            (Real.rpow_nonneg (norm_nonneg _) _))
          (norm_nonneg B)
      _ = ‖S' x' - S' x''‖ ^ (1 - θ) * dist x' x'' ^ θ := by
        rw [hn, Real.mul_rpow hc0 (norm_nonneg _), hc_pow,
          Real.mul_rpow C.lipConst_nonneg dist_nonneg]
        ring
  · rw [A.pnorm_smul c (A.compRight_mem C hS), abs_of_nonneg hc0,
      Real.mul_rpow hc0 (A.pnorm_nonneg (A.compRight_mem C hS)), hc_pow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (A.pnorm_nonneg (A.compRight_mem C hS))
        (A.pnorm_compRight_le C hS) h1θ.le)
      (mul_nonneg (norm_nonneg B) (Real.rpow_nonneg C.lipConst_nonneg θ))

/-- Proposition 20 (`main.tex:769-821`): the interpolative normed
nonlinear ideal $[\mathfrak{A}^L_\theta, \mathbf{A}^L_\theta]$ associated to a normed nonlinear
ideal $[\mathfrak{A}^L, \mathbf{A}^L]$ and parameter $0 \le \theta < 1$. -/
@[expose]
def NormedNonlinearIdeal.interp (A : NormedNonlinearIdeal) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : NormedNonlinearIdeal :=
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  NormedNonlinearIdeal.mkOfNorm
    { memSet := fun {X F} ↦ {T | interpMem A θ T}
      rankOne_mem := fun {X F} g e ↦ by
        exact ⟨F, _, (isInterpolativeFactor_rankOne A hθ0 hθ1 g e).1⟩
      add_mem := fun {X F T₁ T₂} hT₁ hT₂ ↦ by
        obtain ⟨G₁, S₁, hw₁⟩ := hT₁
        obtain ⟨G₂, S₂, hw₂⟩ := hT₂
        by_cases h10 : A.pnorm S₁ = 0
        · rw [eq_zero_of_factor_pnorm_zero hθ1 hw₁ h10, zero_add]
          exact ⟨G₂, S₂, hw₂⟩
        by_cases h20 : A.pnorm S₂ = 0
        · rw [eq_zero_of_factor_pnorm_zero hθ1 hw₂ h20, add_zero]
          exact ⟨G₁, S₁, hw₁⟩
        have hp₁ : 0 < A.pnorm S₁ := lt_of_le_of_ne (A.pnorm_nonneg hw₁.1) (Ne.symm h10)
        have hp₂ : 0 < A.pnorm S₂ := lt_of_le_of_ne (A.pnorm_nonneg hw₂.1) (Ne.symm h20)
        obtain ⟨G, S, hw, -⟩ := isInterpolativeFactor_add_of_pos A hθ0 hθ1 hw₁ hw₂ hp₁ hp₂
        exact ⟨G, S, hw⟩
      comp_mem := fun {X₀ X F F₀} B {T} C ⟨G, S, hw⟩ ↦ by
        exact ⟨G, _, (isInterpolativeFactor_comp A hθ0 hθ1 B C hw).1⟩ }
    (fun T ↦ interpNorm A θ T)
    (fun _ ↦ interpNorm_nonneg A θ _)
    (fun {X F} g e ↦ by
      obtain ⟨hwit, hpnorm⟩ := isInterpolativeFactor_rankOne A hθ0 hθ1 g e
      refine le_antisymm ((interpNorm_le_of_factor hwit).trans_eq hpnorm) ?_
      rw [← norm_rankOne]
      exact norm_le_interpNorm hθ1 ⟨F, _, hwit⟩)
    (fun {X F T₁ T₂} hT₁ hT₂ ↦ by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨G₁, S₁, hw₁, hlt₁⟩ := exists_factor_lt hT₁ (half_pos hε)
      obtain ⟨G₂, S₂, hw₂, hlt₂⟩ := exists_factor_lt hT₂ (half_pos hε)
      by_cases h10 : A.pnorm S₁ = 0
      · rw [eq_zero_of_factor_pnorm_zero hθ1 hw₁ h10, zero_add]
        have h0le : 0 ≤ interpNorm A θ (0 : LipOp X F) := interpNorm_nonneg A θ (0 : LipOp X F)
        linarith
      by_cases h20 : A.pnorm S₂ = 0
      · rw [eq_zero_of_factor_pnorm_zero hθ1 hw₂ h20, add_zero]
        have h0le : 0 ≤ interpNorm A θ (0 : LipOp X F) := interpNorm_nonneg A θ (0 : LipOp X F)
        linarith
      have hp₁ : 0 < A.pnorm S₁ := lt_of_le_of_ne (A.pnorm_nonneg hw₁.1) (Ne.symm h10)
      have hp₂ : 0 < A.pnorm S₂ := lt_of_le_of_ne (A.pnorm_nonneg hw₂.1) (Ne.symm h20)
      obtain ⟨G, S, hwit, hS_pnorm⟩ := isInterpolativeFactor_add_of_pos A hθ0 hθ1 hw₁ hw₂ hp₁ hp₂
      calc
        interpNorm A θ (T₁ + T₂) ≤ A.pnorm S ^ (1 - θ) := interpNorm_le_of_factor hwit
        _ ≤ A.pnorm S₁ ^ (1 - θ) + A.pnorm S₂ ^ (1 - θ) := hS_pnorm
        _ < (interpNorm A θ T₁ + ε / 2) + (interpNorm A θ T₂ + ε / 2) := add_lt_add hlt₁ hlt₂
        _ = interpNorm A θ T₁ + interpNorm A θ T₂ + ε := by ring)
    (fun {X₀ X F F₀} B {T} C hT ↦ by
      by_cases hBC : ‖B‖ * C.lipConst = 0
      · have hzero : LipOp.comp B T C = 0 := by
          refine norm_le_zero_iff.1 ?_
          have hle := LipOp.norm_comp_le B T C
          have h0 : ‖B‖ * ‖T‖ * C.lipConst = 0 := by
            calc
              ‖B‖ * ‖T‖ * C.lipConst = (‖B‖ * C.lipConst) * ‖T‖ := by ring
              _ = 0 := by rw [hBC, zero_mul]
          linarith
        rw [hzero]
        have h0_wit : IsInterpolativeFactor A θ (0 : LipOp X₀ F₀) realBanach 0 := by
          refine ⟨A.zero_mem X₀ realBanach, fun _ _ ↦ ?_⟩
          simp [Real.zero_rpow h1θ.ne']
        have h0_norm : interpNorm A θ (0 : LipOp X₀ F₀) ≤ 0 := by
          calc
            interpNorm A θ (0 : LipOp X₀ F₀) ≤ A.pnorm (0 : LipOp X₀ realBanach) ^ (1 - θ) :=
              interpNorm_le_of_factor h0_wit
            _ = 0 := by simp [Real.zero_rpow h1θ.ne']
        have hrhs : 0 ≤ ‖B‖ * interpNorm A θ T * C.lipConst :=
          mul_nonneg (mul_nonneg (norm_nonneg B) (interpNorm_nonneg A θ T)) C.lipConst_nonneg
        linarith
      have hBC_pos : 0 < ‖B‖ * C.lipConst :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg B) C.lipConst_nonneg) (Ne.symm hBC)
      have hC_pos : 0 < C.lipConst := by
        by_contra! hle
        have hc0 : C.lipConst = 0 := le_antisymm hle C.lipConst_nonneg
        rw [hc0, mul_zero] at hBC; exact hBC rfl
      rw [mul_right_comm, mul_comm (‖B‖ * C.lipConst), ← div_le_iff₀ hBC_pos]
      refine (le_interpNorm_iff hT).2 fun G S hw ↦ ?_
      rw [div_le_iff₀ hBC_pos, mul_comm (A.pnorm S ^ (1 - θ)), ← mul_right_comm]
      obtain ⟨hwit, hpnorm⟩ := isInterpolativeFactor_comp A hθ0 hθ1 B C hw
      calc
        interpNorm A θ (LipOp.comp B T C) ≤ A.pnorm _ ^ (1 - θ) := interpNorm_le_of_factor hwit
        _ ≤ (‖B‖ * C.lipConst ^ θ) * (A.pnorm S * C.lipConst) ^ (1 - θ) := hpnorm
        _ = ‖B‖ * A.pnorm S ^ (1 - θ) * C.lipConst := by
          rw [Real.mul_rpow (A.pnorm_nonneg hw.1) hC_pos.le]
          have hC1 : C.lipConst ^ θ * C.lipConst ^ (1 - θ) = C.lipConst := by
            rw [← Real.rpow_add hC_pos, add_sub_cancel, Real.rpow_one]
          calc
            ‖B‖ * C.lipConst ^ θ * (A.pnorm S ^ (1 - θ) * C.lipConst ^ (1 - θ))
              = ‖B‖ * A.pnorm S ^ (1 - θ) * (C.lipConst ^ θ * C.lipConst ^ (1 - θ)) := by ring
            _ = ‖B‖ * A.pnorm S ^ (1 - θ) * C.lipConst := by rw [hC1])

/-- Membership characterization for the interpolative normed nonlinear ideal. -/
@[simp]
theorem NormedNonlinearIdeal.interp_mem_iff (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    (A.interp θ hθ0 hθ1).mem T ↔ interpMem A θ T := Iff.rfl

/-- Norm evaluation on the interpolative normed nonlinear ideal. -/
@[simp]
theorem NormedNonlinearIdeal.interp_pnorm_eq (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    (A.interp θ hθ0 hθ1).pnorm T = interpNorm A θ T := rfl

/-- The interpolative ideal $\mathfrak{A}^L_\theta$ is injective
($(\mathfrak{A}^L_\theta)_{\mathrm{inj}} = \mathfrak{A}^L_\theta$) for every normed nonlinear
ideal $[\mathfrak{A}^L, \mathbf{A}^L]$ and $0 \le \theta < 1$ (Proposition 20,
`main.tex:769-821`). -/
theorem NormedNonlinearIdeal.isInjective_interp (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (A.interp θ hθ0 hθ1).toNonlinearIdeal.IsInjective := by
  refine le_antisymm (fun {X F T} hT ↦ isHullProcedure_inj.le_self _ hT) ?_
  intro X F T hT
  rw [NonlinearIdeal.mem_inj_iff, NormedNonlinearIdeal.interp_mem_iff] at hT
  rw [NormedNonlinearIdeal.interp_mem_iff]
  obtain ⟨G, S, hS, hdom⟩ := hT
  refine ⟨G, S, hS, fun x' x'' ↦ ?_⟩
  have h := hdom x' x''
  simpa [LipOp.compLeft_apply, ← map_sub, (injEmb F).norm_map] using h

/-- Norm equality $(\mathbf{A}^L_\theta)_{\mathrm{inj}}(T) = \mathbf{A}^L_\theta(T)$ on the
interpolative ideal $[\mathfrak{A}^L_\theta, \mathbf{A}^L_\theta]$ for $0 \le \theta < 1$
(Proposition 20, `main.tex:769-821`). -/
theorem NormedNonlinearIdeal.inj_pnorm_interp_eq (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    (T : LipOp X F) :
    (A.interp θ hθ0 hθ1).inj.pnorm T = (A.interp θ hθ0 hθ1).pnorm T := by
  rw [PNormedNonlinearIdeal.inj_pnorm_eq, NormedNonlinearIdeal.interp_pnorm_eq,
    NormedNonlinearIdeal.interp_pnorm_eq]
  have heq :
      interpValueSet A θ
          (T.compLeft (F₀ := banachInj F) (injEmb F).toContinuousLinearMap) =
        interpValueSet A θ T := by
    ext v
    simp only [interpValueSet, IsInterpolativeFactor, Set.mem_ofPred_eq]
    refine exists_congr fun G ↦ exists_congr fun S ↦ ?_
    simp [LipOp.compLeft_apply, ← map_sub, (injEmb F).norm_map]
  simp [interpNorm, heq]

/-- Pointwise evaluation `U ↦ U x` on `LipOp X F` is continuous for the Lipschitz norm. -/
private lemma continuous_eval_lipOp {X : PointedMetricSpace} {F : RealBanachSpace} (x : X) :
    Continuous (fun U : LipOp X F ↦ U x) :=
  continuous_iff_continuousAt.2 fun U₀ ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (dist x X.basepoint + 1), by positivity, fun U hU ↦ ?_⟩
    rw [dist_eq_norm] at hU ⊢
    calc
      ‖U x - U₀ x‖ = ‖(U - U₀) x‖ := rfl
      _ ≤ ‖U - U₀‖ * (dist x X.basepoint + 1) :=
        ((U - U₀).norm_apply_le_norm_mul_dist x).trans
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
      _ < (ε / (dist x X.basepoint + 1)) * (dist x X.basepoint + 1) :=
        mul_lt_mul_of_pos_right hU (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Coordinate projection of an infinite `HasSum` of weighted `lpSum1In` operators. -/
private lemma lpSum1Proj_hasSum_weighted_in {X : PointedMetricSpace}
    (Gn : ℕ → RealBanachSpace) (Sn : ∀ k, LipOp X (Gn k)) (w : ℕ → ℝ) (θ : ℝ)
    {S₀ : LipOp X (lpSum1 Gn)}
    (hf_norm_sum : Summable (fun m ↦
      ‖if w m = 0 then (0 : LipOp X (lpSum1 Gn))
       else (w m ^ (-θ)) • ((Sn m).compLeft (lpSum1In Gn m).toContinuousLinearMap)‖))
    (hS₀_hasSum : HasSum (fun m ↦
      if w m = 0 then (0 : LipOp X (lpSum1 Gn))
      else (w m ^ (-θ)) • ((Sn m).compLeft (lpSum1In Gn m).toContinuousLinearMap)) S₀)
    (k : ℕ) (x : X) :
    lpSum1Proj Gn k (S₀ x) = if w k = 0 then 0 else (w k ^ (-θ)) • Sn k x := by
  let f : ℕ → LipOp X (lpSum1 Gn) := fun m ↦
    if w m = 0 then 0
    else (w m ^ (-θ)) • ((Sn m).compLeft (lpSum1In Gn m).toContinuousLinearMap)
  have hev : Continuous fun U : LipOp X (lpSum1 Gn) ↦ lpSum1Proj Gn k (U x) :=
    (lpSum1Proj Gn k).continuous.comp (continuous_eval_lipOp x)
  have hproj_sum : HasSum (fun m ↦ lpSum1Proj Gn k (f m x)) (lpSum1Proj Gn k (S₀ x)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hlim := (hev.tendsto S₀).comp hS₀_hasSum.tendsto_sum_nat
      simpa [Function.comp_def, LipOp.finsetSum_apply, map_sum] using hlim
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hf_norm_sum.mul_right (dist x X.basepoint))
      calc
        ‖lpSum1Proj Gn k (f m x)‖
          ≤ 1 * ‖f m x‖ :=
            ((lpSum1Proj Gn k).le_opNorm (f m x)).trans
              (mul_le_mul_of_nonneg_right (norm_lpSum1Proj_le _ k) (norm_nonneg _))
        _ ≤ ‖f m‖ * dist x X.basepoint := by
            rw [one_mul]; exact (f m).norm_apply_le_norm_mul_dist x
  have hsingle : ∀ m ≠ k, lpSum1Proj Gn k (f m x) = 0 := by
    intro m hmk
    dsimp [f]
    split_ifs
    · exact map_zero _
    · simp only [LipOp.smul_apply, LipOp.compLeft_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_smul]
      rw [lpSum1Proj_in_ne _ (Ne.symm hmk), smul_zero]
  have hval := hproj_sum.unique (hasSum_single k hsingle)
  rw [hval]
  dsimp [f]
  split_ifs
  · exact map_zero _
  · simp only [LipOp.smul_apply, LipOp.compLeft_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_smul]
    rw [lpSum1Proj_in_self]

/-- Pointwise difference triangle inequality for a norm-summable series in `LipOp X F`. -/
private lemma norm_sub_le_tsum_of_hasSum {X : PointedMetricSpace} {F : RealBanachSpace}
    {g : ℕ → LipOp X F} {R : LipOp X F} (hR : HasSum g R)
    (hg_sum : Summable (fun k ↦ ‖g k‖)) (x' x'' : X) :
    Summable (fun k ↦ ‖g k x' - g k x''‖) ∧
      ‖R x' - R x''‖ ≤ ∑' k, ‖g k x' - g k x''‖ := by
  have hdiff_sum : Summable (fun k ↦ ‖g k x' - g k x''‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (g k).norm_sub_le_norm_mul_dist x' x'') (hg_sum.mul_right (dist x' x''))
  refine ⟨hdiff_sum, ?_⟩
  have hlim : Tendsto (fun M ↦ ‖∑ k ∈ Finset.range M, (g k x' - g k x'')‖)
      atTop (𝓝 ‖R x' - R x''‖) := by
    have h1 := ((continuous_eval_lipOp x').tendsto R).comp hR.tendsto_sum_nat
    have h2 := ((continuous_eval_lipOp x'').tendsto R).comp hR.tendsto_sum_nat
    have hsub := (h1.sub h2).norm
    simpa [LipOp.finsetSum_apply, Finset.sum_sub_distrib] using hsub
  exact le_of_tendsto_of_tendsto' hlim hdiff_sum.hasSum.tendsto_sum_nat
    fun M ↦ _root_.norm_sum_le _ _

/-- Tail membership and interpolative norm bound for remainders of an absolutely convergent
witness series in a Banach nonlinear ideal. -/
private lemma interp_tail_factor_bound (A : BanachNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    {Δ : ℕ → LipOp X F} {T : LipOp X F} (hT_hasSum : HasSum Δ T)
    (hLip_sum : Summable (fun n ↦ ‖Δ n‖))
    {Gn : ℕ → RealBanachSpace} {Sn : ∀ n, LipOp X (Gn n)}
    (hSn_wit : ∀ n, IsInterpolativeFactor A.toPNormedNonlinearIdeal θ (Δ n) (Gn n) (Sn n))
    (hw_rpow_sum : Summable (fun n ↦ A.pnorm (Sn n) ^ (1 - θ))) (N : ℕ) :
    (NormedNonlinearIdeal.interp A.toPNormedNonlinearIdeal θ hθ0 hθ1).mem
        (T - ∑ n ∈ Finset.range N, Δ n) ∧
      (NormedNonlinearIdeal.interp A.toPNormedNonlinearIdeal θ hθ0 hθ1).pnorm
          (T - ∑ n ∈ Finset.range N, Δ n) ≤
        ∑' k, A.pnorm (Sn (k + N)) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  let w : ℕ → ℝ := fun n ↦ A.pnorm (Sn n)
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ A.pnorm_nonneg (hSn_wit n).1
  let R := T - ∑ n ∈ Finset.range N, Δ n
  have hR_hasSum : HasSum (fun k ↦ Δ (k + N)) R :=
    (hasSum_nat_add_iff N).2 (by simpa [R] using hT_hasSum)
  let G := lpSum1 (fun k ↦ Gn (k + N))
  let f : ℕ → LipOp X G := fun k ↦
    if w (k + N) = 0 then 0
    else (w (k + N) ^ (-θ)) •
      ((Sn (k + N)).compLeft (lpSum1In (fun j ↦ Gn (j + N)) k).toContinuousLinearMap)
  have hf_mem : ∀ k, A.mem (f k) := fun k ↦ by
    dsimp [f]
    split_ifs
    · exact A.zero_mem X G
    · exact A.smul_mem _ (A.compLeft_mem _ (hSn_wit (k + N)).1)
  have hf_pnorm_le : ∀ k, A.pnorm (f k) ≤ w (k + N) ^ (1 - θ) := fun k ↦ by
    dsimp [f]
    split_ifs with hk0
    · simp [hk0, Real.zero_rpow h1θ.ne']
    · have hpos : 0 < w (k + N) := lt_of_le_of_ne (hw_nonneg (k + N)) (Ne.symm hk0)
      rw [A.pnorm_smul _ (A.compLeft_mem _ (hSn_wit (k + N)).1),
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      calc
        w (k + N) ^ (-θ) *
            A.pnorm ((Sn (k + N)).compLeft
              (lpSum1In (fun j ↦ Gn (j + N)) k).toContinuousLinearMap)
          ≤ w (k + N) ^ (-θ) * (1 * w (k + N)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (A.pnorm_compLeft_le _ (hSn_wit (k + N)).1).trans
              (mul_le_mul_of_nonneg_right
                (LinearIsometry.norm_toContinuousLinearMap_le _) (hw_nonneg (k + N)))
        _ = w (k + N) ^ (1 - θ) := by
            rw [one_mul]
            conv_lhs => rhs; rw [← Real.rpow_one (w (k + N))]
            rw [← Real.rpow_add hpos]; congr 1; ring
  have hf_sum : Summable (fun k ↦ A.pnorm (f k)) :=
    Summable.of_nonneg_of_le (fun k ↦ A.pnorm_nonneg (hf_mem k)) hf_pnorm_le
      ((summable_nat_add_iff N).2 hw_rpow_sum)
  have hf_norm_sum : Summable (fun k ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ A.norm_le_pnorm (hf_mem k)) hf_sum
  obtain ⟨S₀, hS₀_mem, hS₀_hasSum, -, hS₀_pnorm⟩ :=
    A.exists_hasSum_of_summable f hf_mem hf_sum
  let W : ℝ := ∑' k, w (k + N) ^ (1 - θ)
  have hW_nonneg : 0 ≤ W := tsum_nonneg fun k ↦ Real.rpow_nonneg (hw_nonneg (k + N)) _
  let S : LipOp X G := (W ^ (θ / (1 - θ))) • S₀
  have hS_mem : A.mem S := A.smul_mem _ hS₀_mem
  have hS₀_proj : ∀ (k : ℕ) (x : X),
      lpSum1Proj (fun j ↦ Gn (j + N)) k (S₀ x) =
        if w (k + N) = 0 then 0 else (w (k + N) ^ (-θ)) • Sn (k + N) x :=
    fun k x ↦ lpSum1Proj_hasSum_weighted_in (fun j ↦ Gn (j + N)) (fun j ↦ Sn (j + N))
      (fun j ↦ w (j + N)) θ hf_norm_sum hS₀_hasSum k x
  have hwit : IsInterpolativeFactor A.toPNormedNonlinearIdeal θ R G S := by
    refine ⟨hS_mem, fun x' x'' ↦ ?_⟩
    obtain ⟨hR_diff_sum, hR_diff_le⟩ :=
      norm_sub_le_tsum_of_hasSum hR_hasSum ((summable_nat_add_iff N).2 hLip_sum) x' x''
    let a : ℕ → ℝ := fun k ↦
      ‖lpSum1Proj (fun j ↦ Gn (j + N)) k (S₀ x' - S₀ x'')‖
    let b : ℕ → ℝ := fun k ↦ w (k + N) ^ (1 - θ)
    have ha_eq : ∀ k, a k =
        if w (k + N) = 0 then 0 else w (k + N) ^ (-θ) * ‖Sn (k + N) x' - Sn (k + N) x''‖ := by
      intro k
      dsimp [a]
      rw [map_sub, hS₀_proj k x', hS₀_proj k x'']
      split_ifs with hk0
      · simp
      · have hpos : 0 < w (k + N) := lt_of_le_of_ne (hw_nonneg (k + N)) (Ne.symm hk0)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    have hterm_le : ∀ k, ‖Δ (k + N) x' - Δ (k + N) x''‖ ≤
        (a k ^ (1 - θ) * b k ^ θ) * dist x' x'' ^ θ := by
      intro k
      calc
        ‖Δ (k + N) x' - Δ (k + N) x''‖
          ≤ ‖Sn (k + N) x' - Sn (k + N) x''‖ ^ (1 - θ) * dist x' x'' ^ θ :=
            (hSn_wit (k + N)).2 x' x''
        _ = (a k ^ (1 - θ) * b k ^ θ) * dist x' x'' ^ θ := by
            congr 1
            rw [ha_eq k]
            split_ifs with hk0
            · have hSn0 : Sn (k + N) = 0 :=
                norm_le_zero_iff.1 (hk0 ▸ A.norm_le_pnorm (hSn_wit (k + N)).1)
              simp [hSn0, Real.zero_rpow h1θ.ne']
            · have hpos : 0 < w (k + N) := lt_of_le_of_ne (hw_nonneg (k + N)) (Ne.symm hk0)
              dsimp [b]
              rw [Real.mul_rpow (by positivity) (norm_nonneg _),
                ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, mul_right_comm,
                ← Real.rpow_add hpos]
              have hexp : -θ * (1 - θ) + (1 - θ) * θ = 0 := by ring
              rw [hexp, Real.rpow_zero, one_mul]
    have ha_sum : Summable a := summable_norm_lpSum1Proj _ (S₀ x' - S₀ x'')
    have hb_sum : Summable b := (summable_nat_add_iff N).2 hw_rpow_sum
    obtain ⟨hab_sum, hab_le⟩ := tsum_rpow_mul_rpow_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ Real.rpow_nonneg (hw_nonneg (k + N)) _) ha_sum hb_sum hθ0 hθ1
    calc
      ‖R x' - R x''‖ ≤ ∑' k, ‖Δ (k + N) x' - Δ (k + N) x''‖ := hR_diff_le
      _ ≤ ∑' k, (a k ^ (1 - θ) * b k ^ θ) * dist x' x'' ^ θ :=
          Summable.tsum_le_tsum hterm_le hR_diff_sum (hab_sum.mul_right _)
      _ = (∑' k, a k ^ (1 - θ) * b k ^ θ) * dist x' x'' ^ θ := tsum_mul_right
      _ ≤ ((∑' k, a k) ^ (1 - θ) * (∑' k, b k) ^ θ) * dist x' x'' ^ θ :=
          mul_le_mul_of_nonneg_right hab_le (Real.rpow_nonneg dist_nonneg _)
      _ = ‖S x' - S x''‖ ^ (1 - θ) * dist x' x'' ^ θ := by
          have hS₀_tsum : ∑' k, a k = ‖S₀ x' - S₀ x''‖ :=
            (norm_lpSum1_eq_tsum _ (S₀ x' - S₀ x'')).symm
          have hb_tsum : ∑' k, b k = W := rfl
          rw [hS₀_tsum, hb_tsum]
          have hS_diff : ‖S x' - S x''‖ = W ^ (θ / (1 - θ)) * ‖S₀ x' - S₀ x''‖ := by
            simp only [S, LipOp.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg hW_nonneg _)]
          rw [hS_diff, Real.mul_rpow (Real.rpow_nonneg hW_nonneg _) (norm_nonneg _),
            ← Real.rpow_mul hW_nonneg, div_mul_cancel₀ θ h1θ.ne']
          ring
  refine ⟨(NormedNonlinearIdeal.interp_mem_iff _ hθ0 hθ1 R).2 ⟨G, S, hwit⟩, ?_⟩
  rw [NormedNonlinearIdeal.interp_pnorm_eq]
  calc
    interpNorm A.toPNormedNonlinearIdeal θ R ≤ A.pnorm S ^ (1 - θ) :=
      interpNorm_le_of_factor hwit
    _ = (W ^ (θ / (1 - θ)) * A.pnorm S₀) ^ (1 - θ) := by
        rw [A.pnorm_smul _ hS₀_mem, abs_of_nonneg (Real.rpow_nonneg hW_nonneg _)]
    _ ≤ (W ^ (θ / (1 - θ)) * W) ^ (1 - θ) := by
        have hS₀_W : A.pnorm S₀ ≤ W :=
          hS₀_pnorm.trans (Summable.tsum_le_tsum hf_pnorm_le hf_sum
            ((summable_nat_add_iff N).2 hw_rpow_sum))
        exact Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg hW_nonneg _) (A.pnorm_nonneg hS₀_mem))
          (mul_le_mul_of_nonneg_left hS₀_W (Real.rpow_nonneg hW_nonneg _)) h1θ.le
    _ = W := by
        by_cases hW0 : W = 0
        · simp [hW0, Real.zero_rpow h1θ.ne']
        · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
          rw [Real.mul_rpow (by positivity) hW_pos.le, ← Real.rpow_mul hW_pos.le,
            div_mul_cancel₀ θ h1θ.ne', ← Real.rpow_add hW_pos, add_sub_cancel, Real.rpow_one]

/-- Proposition 20 (`main.tex:769-771,822-832`): completeness of the
interpolative ideal $[\mathfrak{A}^L_\theta, \mathbf{A}^L_\theta]$ for $0 \le \theta < 1$
whenever the starting ideal $[\mathfrak{A}^L, \mathbf{A}^L]$ is a Banach nonlinear ideal. -/
theorem BanachNonlinearIdeal.isComplete_interp (A : BanachNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (NormedNonlinearIdeal.interp A.toPNormedNonlinearIdeal θ hθ0 hθ1).IsComplete := by
  let Aθ := NormedNonlinearIdeal.interp A.toPNormedNonlinearIdeal θ hθ0 hθ1
  intro X F u hu hcauchy
  have hchoose : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      Aθ.pnorm (u m - u n) < (1 / 2 : ℝ) ^ (k + 2) :=
    fun k ↦ hcauchy ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
  choose idx hidx using hchoose
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (idx 0) (fun m prev ↦ max (prev + 1) (idx (m + 1))) k
  have hφ_ge : ∀ k, idx k ≤ φ k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ m => exact le_max_right _ _
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  let Δ : ℕ → LipOp X F := fun n ↦
    match n with
    | 0 => u (φ 0)
    | k + 1 => u (φ (k + 1)) - u (φ k)
  have hΔ_mem : ∀ n, Aθ.mem (Δ n) := by
    intro n; cases n with
    | zero => exact hu (φ 0)
    | succ k => exact Aθ.sub_mem (hu (φ (k + 1))) (hu (φ k))
  have hΔ_partial : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), Δ k = u (φ n) := by
    intro n; induction n with
    | zero => simp [Δ]
    | succ m ih => rw [Finset.sum_range_succ, ih]; simp [Δ]
  have hΔ_sum : Summable (fun n ↦ Aθ.pnorm (Δ n)) := by
    have htail : Summable (fun k : ℕ ↦ Aθ.pnorm (Δ (k + 1))) := by
      refine Summable.of_nonneg_of_le (fun k ↦ Aθ.pnorm_nonneg (hΔ_mem (k + 1))) (fun k ↦ ?_)
        (summable_geometric_two.mul_left (1 / 4 : ℝ))
      have hlt := hidx k (φ (k + 1)) ((hφ_ge k).trans (hφ_mono (Nat.lt_succ_self k)).le)
        (φ k) (hφ_ge k)
      have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      rw [hpow] at hlt
      exact hlt.le
    exact (summable_nat_add_iff 1).1 htail
  have hLip_sum : Summable (fun n ↦ ‖Δ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ Aθ.norm_le_pnorm (hΔ_mem n)) hΔ_sum
  let T : LipOp X F := ∑' n, Δ n
  have hT_hasSum : HasSum Δ T := hLip_sum.of_norm.hasSum
  have hwit_n : ∀ n : ℕ, ∃ (Gn : RealBanachSpace) (Sn : LipOp X Gn),
      IsInterpolativeFactor A.toPNormedNonlinearIdeal θ (Δ n) Gn Sn ∧
      A.pnorm Sn ^ (1 - θ) < Aθ.pnorm (Δ n) + (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ exists_factor_lt (hΔ_mem n) (by positivity)
  choose Gn Sn hSn_wit hSn_lt using hwit_n
  let w : ℕ → ℝ := fun n ↦ A.pnorm (Sn n)
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ A.pnorm_nonneg (hSn_wit n).1
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    convert summable_geometric_two.mul_left (1 / 2 : ℝ) using 1
    ext n; ring
  have hw_rpow_sum : Summable (fun n ↦ w n ^ (1 - θ)) :=
    Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hw_nonneg n) _)
      (fun n ↦ (hSn_lt n).le) (hΔ_sum.add hgeom)
  have htail_bound : ∀ N : ℕ, Aθ.mem (T - ∑ n ∈ Finset.range N, Δ n) ∧
      Aθ.pnorm (T - ∑ n ∈ Finset.range N, Δ n) ≤ ∑' k, w (k + N) ^ (1 - θ) :=
    interp_tail_factor_bound A hθ0 hθ1 hT_hasSum hLip_sum hSn_wit hw_rpow_sum
  have hT_mem : Aθ.mem T := by
    have h0 := (htail_bound 0).1
    simpa using h0
  have hsubseq_lim : Tendsto (fun k ↦ Aθ.pnorm (T - u (φ k))) atTop (𝓝 0) := by
    have htail0 : Tendsto (fun N ↦ ∑' j, w (j + N) ^ (1 - θ)) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun n ↦ w n ^ (1 - θ))
    have hφ_lim : Tendsto (fun k ↦ ∑' j, w (j + (k + 1)) ^ (1 - θ)) atTop (𝓝 0) :=
      htail0.comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun k ↦ Aθ.pnorm_nonneg (Aθ.sub_mem hT_mem (hu (φ k)))) (fun k ↦ ?_)
      hφ_lim
    rw [← hΔ_partial k]
    exact (htail_bound (k + 1)).2
  refine ⟨T, hT_mem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
  rw [Metric.tendsto_atTop] at hsubseq_lim
  obtain ⟨K₁, hK₁⟩ := hsubseq_lim (ε / 2) (half_pos hε)
  let K := max N₁ K₁
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Aθ.pnorm_nonneg (Aθ.sub_mem hT_mem (hu n)))]
  have hφK_ge : N₁ ≤ φ K := (le_max_left N₁ K₁).trans (hφ_mono.id_le K)
  have h1 : Aθ.pnorm (T - u (φ K)) < ε / 2 := by
    have hK := hK₁ K (le_max_right N₁ K₁)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Aθ.pnorm_nonneg (Aθ.sub_mem hT_mem (hu (φ K))))]
      at hK
  have h2 : Aθ.pnorm (u (φ K) - u n) < ε / 2 := hN₁ (φ K) hφK_ge n hn
  calc
    Aθ.pnorm (T - u n) = Aθ.pnorm ((T - u (φ K)) + (u (φ K) - u n)) := by abel_nf
    _ ≤ Aθ.pnorm (T - u (φ K)) + Aθ.pnorm (u (φ K) - u n) :=
      Aθ.norm_add_le (Aθ.sub_mem hT_mem (hu (φ K))) (Aθ.sub_mem (hu (φ K)) (hu n))
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Proposition 20 (`main.tex:769-833`): bundled Banach nonlinear ideal
structure on $[\mathfrak{A}^L_\theta, \mathbf{A}^L_\theta]$ for any Banach nonlinear ideal
$[\mathfrak{A}^L, \mathbf{A}^L]$ and $0 \le \theta < 1$. -/
def BanachNonlinearIdeal.interp (A : BanachNonlinearIdeal) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : BanachNonlinearIdeal where
  toPNormedNonlinearIdeal := NormedNonlinearIdeal.interp A.toPNormedNonlinearIdeal θ hθ0 hθ1
  isComplete := A.isComplete_interp hθ0 hθ1

end Papers.arxiv_1806_06060
