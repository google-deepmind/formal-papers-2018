module

public import Papers.arxiv_1806_06060.LipschitzSumming
public import Papers.arxiv_1806_06060.Procedures

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Lipschitz `(p, θ, q, ν)`-Dominated Operators: Normed Ideal Structure

Definition and normed nonlinear ideal structure of Lipschitz $(p, \theta, q, \nu)$-dominated
operators $\mathcal{D}^L_{(p, \theta, q, \nu)}$ between pointed metric spaces and real Banach
spaces for $1 \le p, q < \infty$, $0 \le \theta, \nu < 1$, and $1 \le r < \infty$ satisfying
$\frac{1}{r} + \frac{1 - \theta}{p} + \frac{1 - \nu}{q} = 1$:
- definition via Lipschitz $p$-summing and linear $q$-summing factors and basic ideal properties;
- subadditivity and normed space structure on
  $(\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F), D^L_{(p, \theta, q, \nu)})$;
- specialization at $\theta = \nu = 0$ to Lipschitz $(p, q)$-dominated operators
  $\mathcal{D}^L_{(p, q)}(X, F)$.

The Pietsch-type two-measure and $\ell_{r'}$ sequence-norm characterizations, completeness, and
Banach nonlinear ideal structure are proved in
`Papers.arxiv_1806_06060.DominatedPietsch`.

## Main declarations

- `IsLipDominatedFactor`, `IsLipDominated`, `lipDominatedValueSet`, `lipDominatedNorm`,
  `lipDominatedNorm_le_of_factor`, `le_lipDominatedNorm_iff`, `lipDominatedNorm_nonneg`,
  `norm_le_lipDominatedNorm`, `isLipDominated_zero`, `lipDominatedNorm_zero`,
  `isLipDominated_comp`, `lipDominatedNorm_comp_le`, `isLipDominated_smul`,
  `lipDominatedNorm_smul`, `isLipDominated_rankOne`, `lipDominatedNorm_rankOne`.
- `isLipDominated_add`, `lipDominatedNorm_add_le`, `lipDominatedNormedIdeal`, `LipDominatedSpace`.
- `IsLipPQDominatedFactor`, `IsLipPQDominated`, `lipPQDominatedNorm`, `isLipDominated_zero_iff`,
  `lipDominatedNorm_zero_eq`.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Subsection 3.4
  (lines 895–993):
  - Definition 4 (lines 899–910, Eq. (18)):
    `IsLipDominatedFactor`, `IsLipDominated`, `lipDominatedValueSet`, `lipDominatedNorm`.
  - Proposition 22 (lines 914–987, Eqs. (19)–(21)):
    `isLipDominated_add`, `lipDominatedNorm_add_le`, `lipDominatedNormedIdeal`,
    `LipDominatedSpace`.
  - Remark 6 (lines 990–992):
    `IsLipPQDominatedFactor`, `IsLipPQDominated`, `lipPQDominatedNorm`,
    `isLipDominated_zero_iff`, `lipDominatedNorm_zero_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Elementary weighted Hölder and dual-norm helpers -/

private lemma rpow_mul_rpow_one_sub {d θ : ℝ} (hd : 0 ≤ d) (hθ1 : θ < 1) :
    d ^ θ * d ^ (1 - θ) = d := by
  rcases hd.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow (sub_pos.2 hθ1).ne']
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

private lemma sum_rpow_mul_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw : w₁ + w₂ + w₃ = 1) {A B D : ι → ℝ}
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i) (hD : ∀ i ∈ s, 0 ≤ D i) :
    ∑ i ∈ s, A i ^ w₁ * B i ^ w₂ * D i ^ w₃ ≤
      (∑ i ∈ s, A i) ^ w₁ * (∑ i ∈ s, B i) ^ w₂ * (∑ i ∈ s, D i) ^ w₃ := by
  set SA := ∑ i ∈ s, A i
  set SB := ∑ i ∈ s, B i
  set SD := ∑ i ∈ s, D i
  have hSA0 : 0 ≤ SA := Finset.sum_nonneg hA
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg hB
  have hSD0 : 0 ≤ SD := Finset.sum_nonneg hD
  rcases hSA0.eq_or_lt with hSA | hSA
  · have hzero : ∀ i ∈ s, A i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hA).1 hSA.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, Real.zero_rpow hw₁.ne', zero_mul, zero_mul]]
    positivity
  rcases hSB0.eq_or_lt with hSB | hSB
  · have hzero : ∀ i ∈ s, B i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hB).1 hSB.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, Real.zero_rpow hw₂.ne', mul_zero, zero_mul]]
    positivity
  rcases hSD0.eq_or_lt with hSD | hSD
  · have hzero : ∀ i ∈ s, D i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hD).1 hSD.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hw₃.ne', mul_zero]]
    positivity
  have hprod : 0 < SA ^ w₁ * SB ^ w₂ * SD ^ w₃ := by positivity
  rw [← div_le_one hprod, Finset.sum_div]
  have hbound : ∑ i ∈ s, A i ^ w₁ * B i ^ w₂ * D i ^ w₃ / (SA ^ w₁ * SB ^ w₂ * SD ^ w₃) ≤
      ∑ i ∈ s, (w₁ * (A i / SA) + w₂ * (B i / SB) + w₃ * (D i / SD)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hrewrite : A i ^ w₁ * B i ^ w₂ * D i ^ w₃ / (SA ^ w₁ * SB ^ w₂ * SD ^ w₃) =
        (A i / SA) ^ w₁ * (B i / SB) ^ w₂ * (D i / SD) ^ w₃ := by
      rw [Real.div_rpow (hA i hi) hSA.le, Real.div_rpow (hB i hi) hSB.le,
        Real.div_rpow (hD i hi) hSD.le, div_mul_div_comm, div_mul_div_comm]
    rw [hrewrite]
    exact Real.geom_mean_le_arith_mean3_weighted hw₁.le hw₂.le hw₃.le
      (div_nonneg (hA i hi) hSA.le) (div_nonneg (hB i hi) hSB.le) (div_nonneg (hD i hi) hSD.le) hw
  refine hbound.trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
    div_self hSA.ne', div_self hSB.ne', div_self hSD.ne', mul_one, mul_one, mul_one, hw]

private lemma opNorm_le_toReal_summingENorm {E H : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {R : E →L[ℝ] H} (hR : R.summingENorm q ≠ ∞) :
    ‖R‖ ≤ (R.summingENorm q).toReal := by
  have h := ENNReal.toReal_mono hR (R.enorm_le_summingENorm (p := q))
  rwa [toReal_eNorm] at h

/-- Dual-evaluation bound for the Lipschitz norm of a pointed Lipschitz operator `T : X → F`. -/
theorem norm_le_of_forall_dual_apply_le {X : PointedMetricSpace} {F : RealBanachSpace}
    {T : LipOp X F} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (x' x'' : X) (b : StrongDual ℝ F), |b (T x' - T x'')| ≤ K * dist x' x'' * ‖b‖) :
    ‖T‖ ≤ K := by
  rw [← norm_lipTranspose]
  refine (lipTranspose T).opNorm_le_bound hK fun b ↦ ?_
  refine ((lipTranspose T b).norm_le_iff (mul_nonneg hK (norm_nonneg b))).2 fun x' x'' ↦ ?_
  have h1 : ‖lipTranspose T b x' - lipTranspose T b x''‖ = |b (T x' - T x'')| := by
    rw [Real.norm_eq_abs, lipTranspose_apply, lipTranspose_apply, ← map_sub]
  rw [h1]
  exact (h x' x'' b).trans_eq (by ring)

/-! ### 2. Definition of Lipschitz `(p, θ, q, ν)`-dominated operators and basic properties -/

/-- Factorization predicate for a Lipschitz $(p, \theta, q, \nu)$-dominated operator $T : X \to F$
(Definition 4, Eq. (18) `main.tex:899-907`):
real Banach spaces $G, H$, a Lipschitz $p$-summing map $S \in \Pi_p^L(X, G)$, a linear $q$-summing
operator $R \in \Pi_q(F^*, H)$, and a positive constant $C > 0$ satisfying
$|\langle T x' - T x'', b^*\rangle| \le C d_X(x', x'')^\theta \|S x' - S x''\|^{1-\theta}
\|b^*\|^\nu \|R b^*\|^{1-\nu}$ for all $x', x'' \in X$ and $b^* \in F^*$. -/
@[expose]
def IsLipDominatedFactor (p θ q ν : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F)
    (G H : RealBanachSpace) (S : LipOp X G) (R : StrongDual ℝ F →L[ℝ] H) (C : ℝ) : Prop :=
  IsLipPSumming p S.toLipMap ∧ R.summingENorm (expOfReal q) ≠ ∞ ∧ 0 < C ∧
    ∀ (x' x'' : X) (b : StrongDual ℝ F),
      |b (T x' - T x'')| ≤
        C * dist x' x'' ^ θ * ‖S x' - S x''‖ ^ (1 - θ) * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν)

/-- Membership predicate for $\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$ (Definition 4,
`main.tex:899-910`): existence of real Banach spaces $G, H$, operators
$S \in \Pi_p^L(X, G)$ and $R \in \Pi_q(F^*, H)$, and $C > 0$ factoring Lipschitz
$(p, \theta, q, \nu)$-domination of $T$. -/
@[expose]
def IsLipDominated (p θ q ν : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) : Prop :=
  ∃ (G H : RealBanachSpace) (S : LipOp X G) (R : StrongDual ℝ F →L[ℝ] H) (C : ℝ),
    IsLipDominatedFactor p θ q ν T G H S R C

/-- Admissible factor values $C \cdot \pi_p^L(S)^{1-\theta} \cdot \pi_q(R)^{1-\nu}$ over all
admissible tuples $(G, H, S, R, C)$ for $T \in \mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$
(Definition 4, `main.tex:908-909`). -/
@[expose]
def lipDominatedValueSet (p θ q ν : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) : Set ℝ :=
  {v : ℝ | ∃ (G H : RealBanachSpace) (S : LipOp X G) (R : StrongDual ℝ F →L[ℝ] H) (C : ℝ),
    IsLipDominatedFactor p θ q ν T G H S R C ∧
      v = C * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
        (R.summingENorm (expOfReal q)).toReal ^ (1 - ν)}

/-- Definition 4 (`main.tex:908-909`): the Lipschitz
$(p, \theta, q, \nu)$-dominated norm
$D^L_{(p, \theta, q, \nu)}(T) := \inf \{C \cdot \pi_p^L(S)^{1-\theta} \cdot \pi_q(R)^{1-\nu}\}$. -/
@[expose]
def lipDominatedNorm (p θ q ν : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) : ℝ :=
  sInf (lipDominatedValueSet p θ q ν T)

private lemma lipDominatedValueSet_bddBelow (p θ q ν : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    BddBelow (lipDominatedValueSet p θ q ν T) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨G, H, S, R, C, ⟨-, -, hC, -⟩, rfl⟩
  exact mul_nonneg
    (mul_nonneg hC.le (Real.rpow_nonneg (lipPSummingNorm_nonneg p S.toLipMap) _))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)

private lemma lipDominatedValueSet_nonempty {p θ q ν : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : IsLipDominated p θ q ν T) : (lipDominatedValueSet p θ q ν T).Nonempty := by
  obtain ⟨G, H, S, R, C, hw⟩ := hT
  exact ⟨_, G, H, S, R, C, hw, rfl⟩

/-- Upper bound on `lipDominatedNorm` from any admissible factor `(G, H, S, R, C)`. -/
theorem lipDominatedNorm_le_of_factor {p θ q ν : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    {G H : RealBanachSpace} {S : LipOp X G} {R : StrongDual ℝ F →L[ℝ] H} {C : ℝ}
    (hw : IsLipDominatedFactor p θ q ν T G H S R C) :
    lipDominatedNorm p θ q ν T ≤
      C * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
        (R.summingENorm (expOfReal q)).toReal ^ (1 - ν) :=
  csInf_le (lipDominatedValueSet_bddBelow p θ q ν T) ⟨G, H, S, R, C, hw, rfl⟩

/-- Lower bound characterization of `lipDominatedNorm` when `IsLipDominated p θ q ν T`. -/
theorem le_lipDominatedNorm_iff {p θ q ν : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : IsLipDominated p θ q ν T) {c : ℝ} :
    c ≤ lipDominatedNorm p θ q ν T ↔
      ∀ (G H : RealBanachSpace) (S : LipOp X G) (R : StrongDual ℝ F →L[ℝ] H) (C : ℝ),
        IsLipDominatedFactor p θ q ν T G H S R C →
          c ≤ C * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
            (R.summingENorm (expOfReal q)).toReal ^ (1 - ν) := by
  rw [lipDominatedNorm,
    le_csInf_iff (lipDominatedValueSet_bddBelow p θ q ν T) (lipDominatedValueSet_nonempty hT)]
  refine ⟨fun h G H S R C hw ↦ h _ ⟨G, H, S, R, C, hw, rfl⟩, fun h v hv ↦ ?_⟩
  rcases hv with ⟨G, H, S, R, C, hw, rfl⟩
  exact h G H S R C hw

/-- Outside `IsLipDominated p θ q ν T`, `lipDominatedNorm p θ q ν T` takes the empty-infimum value
`0`. -/
theorem lipDominatedNorm_eq_zero_of_not {p θ q ν : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : ¬ IsLipDominated p θ q ν T) :
    lipDominatedNorm p θ q ν T = 0 := by
  have hemp : lipDominatedValueSet p θ q ν T = ∅ := by
    ext v
    simp only [lipDominatedValueSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨G, H, S, R, C, hw, -⟩
    exact hT ⟨G, H, S, R, C, hw⟩
  simp [lipDominatedNorm, hemp]

/-- Nonnegativity of `lipDominatedNorm`. -/
theorem lipDominatedNorm_nonneg (p θ q ν : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    0 ≤ lipDominatedNorm p θ q ν T := by
  by_cases hT : IsLipDominated p θ q ν T
  · refine (le_lipDominatedNorm_iff hT).2 fun G H S R C ⟨_, _, hC, _⟩ ↦ ?_
    exact mul_nonneg
      (mul_nonneg hC.le (Real.rpow_nonneg (lipPSummingNorm_nonneg p S.toLipMap) _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · simp [lipDominatedNorm_eq_zero_of_not hT]

/-- Every Lipschitz $(p, \theta, q, \nu)$-dominated operator satisfies
$\mathrm{Lip}(T) \le D^L_{(p, \theta, q, \nu)}(T)$ for $p > 0$, $\theta < 1$, and $\nu < 1$. -/
theorem norm_le_lipDominatedNorm {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ1 : θ < 1) (hν1 : ν < 1) {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : IsLipDominated p θ q ν T) : ‖T‖ ≤ lipDominatedNorm p θ q ν T := by
  refine (le_lipDominatedNorm_iff hT).2 fun G H S R C ⟨hS, hR, hC, hdom⟩ ↦ ?_
  set pS := lipPSummingNorm p S.toLipMap
  set qR := (R.summingENorm (expOfReal q)).toReal
  have hpS0 : 0 ≤ pS := lipPSummingNorm_nonneg p S.toLipMap
  have hqR0 : 0 ≤ qR := ENNReal.toReal_nonneg
  refine norm_le_of_forall_dual_apply_le
    (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hpS0 _)) (Real.rpow_nonneg hqR0 _))
    fun x' x'' b ↦ ?_
  have hS_sub : ‖S x' - S x''‖ ≤ pS * dist x' x'' := by
    calc
      ‖S x' - S x''‖ ≤ ‖S‖ * dist x' x'' := S.norm_sub_le_norm_mul_dist x' x''
      _ ≤ pS * dist x' x'' := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        simpa [LipOp.lipConst_eq_norm] using lipConst_le_lipPSummingNorm hp0 hS
  have hR_app : ‖R b‖ ≤ qR * ‖b‖ :=
    (R.le_opNorm b).trans (mul_le_mul_of_nonneg_right (opNorm_le_toReal_summingENorm hR)
      (norm_nonneg b))
  calc
    |b (T x' - T x'')|
        ≤ C * dist x' x'' ^ θ * ‖S x' - S x''‖ ^ (1 - θ) * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) :=
      hdom x' x'' b
    _ ≤ C * dist x' x'' ^ θ * (pS * dist x' x'') ^ (1 - θ) * ‖b‖ ^ ν * (qR * ‖b‖) ^ (1 - ν) := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hS_sub (sub_nonneg.2 hθ1.le)
      have h2 := Real.rpow_le_rpow (norm_nonneg _) hR_app (sub_nonneg.2 hν1.le)
      gcongr
    _ = C * pS ^ (1 - θ) * qR ^ (1 - ν) *
          (dist x' x'' ^ θ * dist x' x'' ^ (1 - θ)) * (‖b‖ ^ ν * ‖b‖ ^ (1 - ν)) := by
      rw [Real.mul_rpow hpS0 dist_nonneg, Real.mul_rpow hqR0 (norm_nonneg b)]
      ring
    _ = C * pS ^ (1 - θ) * qR ^ (1 - ν) * dist x' x'' * ‖b‖ := by
      rw [rpow_mul_rpow_one_sub dist_nonneg hθ1, rpow_mul_rpow_one_sub (norm_nonneg b) hν1]

private lemma isLipDominatedFactor_zero {p θ q ν : ℝ} (hp0 : 0 < p)
    (X : PointedMetricSpace) (F : RealBanachSpace) :
    IsLipDominatedFactor p θ q ν (0 : LipOp X F) realBanach realBanach 0 0 1 := by
  refine ⟨⟨0, by
    simpa [lipPSummingNorm_zero hp0 X realBanach] using
      isLipPSummingWith_lipPSummingNorm (isLipPSumming_lipDual hp0 (0 : LipDual X))⟩,
    by simp, zero_lt_one, fun x' x'' b ↦ ?_⟩
  simp only [LipOp.zero_apply, sub_self, map_zero, abs_zero]
  positivity

/-- The zero Lipschitz operator belongs to $\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$. -/
theorem isLipDominated_zero {p θ q ν : ℝ} (hp0 : 0 < p)
    (X : PointedMetricSpace) (F : RealBanachSpace) :
    IsLipDominated p θ q ν (0 : LipOp X F) :=
  ⟨realBanach, realBanach, 0, 0, 1, isLipDominatedFactor_zero hp0 X F⟩

@[simp]
theorem lipDominatedNorm_zero {p θ q ν : ℝ} (hp0 : 0 < p) (hθ1 : θ < 1)
    (X : PointedMetricSpace) (F : RealBanachSpace) :
    lipDominatedNorm p θ q ν (0 : LipOp X F) = 0 := by
  refine le_antisymm ?_ (lipDominatedNorm_nonneg p θ q ν _)
  have h := lipDominatedNorm_le_of_factor (isLipDominatedFactor_zero (θ := θ) (q := q) (ν := ν)
    hp0 X F)
  simpa [lipPSummingNorm_zero hp0 X realBanach, Real.zero_rpow (sub_pos.2 hθ1).ne'] using h

private lemma eq_zero_of_dominatedFactor_zero {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ1 : θ < 1) (hν1 : ν < 1) {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    {G H : RealBanachSpace} {S : LipOp X G} {R : StrongDual ℝ F →L[ℝ] H} {C : ℝ}
    (hw : IsLipDominatedFactor p θ q ν T G H S R C)
    (h0 : lipPSummingNorm p S.toLipMap = 0 ∨
      (R.summingENorm (expOfReal q)).toReal = 0) : T = 0 := by
  refine norm_le_zero_iff.1 ?_
  have hle := (norm_le_lipDominatedNorm hp0 hθ1 hν1 ⟨G, H, S, R, C, hw⟩).trans
    (lipDominatedNorm_le_of_factor hw)
  rcases h0 with hS0 | hR0
  · simpa [hS0, Real.zero_rpow (sub_pos.2 hθ1).ne'] using hle
  · simpa [hR0, Real.zero_rpow (sub_pos.2 hν1).ne'] using hle

private lemma isLipDominatedFactor_comp_pos {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {X₀ X : PointedMetricSpace} {F F₀ : RealBanachSpace}
    (B : F →L[ℝ] F₀) {T : LipOp X F} (A : LipMap X₀ X)
    {G H : RealBanachSpace} {S : LipOp X G} {R : StrongDual ℝ F →L[ℝ] H} {C : ℝ}
    (hBpos : 0 < ‖B‖) (hApos : 0 < A.lipConst)
    (hw : IsLipDominatedFactor p θ q ν T G H S R C) :
    IsLipDominatedFactor p θ q ν (LipOp.comp B T A) G H (S.compRight A) (R.comp (dualAdj B))
        (C * A.lipConst ^ θ * ‖B‖ ^ ν) ∧
      (C * A.lipConst ^ θ * ‖B‖ ^ ν) * lipPSummingNorm p (S.compRight A).toLipMap ^ (1 - θ) *
          ((R.comp (dualAdj B)).summingENorm (expOfReal q)).toReal ^ (1 - ν) ≤
        ‖B‖ * (C * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
          (R.summingENorm (expOfReal q)).toReal ^ (1 - ν)) * A.lipConst := by
  obtain ⟨hS, hR, hC, hdom⟩ := hw
  let S' : LipOp X₀ G := S.compRight A
  let R' : StrongDual ℝ F₀ →L[ℝ] H := R.comp (dualAdj B)
  have hS'_eq : S'.toLipMap = (LipMap.id G.toPointed).comp (S.toLipMap.comp A) := by ext x; rfl
  have hS' : IsLipPSumming p S'.toLipMap :=
    hS'_eq ▸ isLipPSumming_comp hp0 (LipMap.id G.toPointed) A hS
  have hS'_norm : lipPSummingNorm p S'.toLipMap ≤ lipPSummingNorm p S.toLipMap * A.lipConst := by
    rw [hS'_eq]
    refine (lipPSummingNorm_comp_le hp0 (LipMap.id G.toPointed) A hS).trans ?_
    have h1 : (LipMap.id G.toPointed).lipConst ≤ 1 := LipMap.lipConst_id_le G.toPointed
    have h2 : 0 ≤ lipPSummingNorm p S.toLipMap := lipPSummingNorm_nonneg p S.toLipMap
    have h3 : 0 ≤ A.lipConst := A.lipConst_nonneg
    calc
      _ ≤ 1 * lipPSummingNorm p S.toLipMap * A.lipConst := by gcongr
      _ = _ := by ring
  have hAdj_norm : ‖dualAdj B‖ ≤ ‖B‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _
  have hR'_le : R'.summingENorm (expOfReal q) ≤ R.summingENorm (expOfReal q) * ‖B‖ₑ := by
    refine (R.summingENorm_comp_right_le (dualAdj B)).trans ?_
    gcongr; rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hAdj_norm
  have hR' : R'.summingENorm (expOfReal q) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hR eNorm_ne_top) hR'_le
  have hR'_norm : (R'.summingENorm (expOfReal q)).toReal ≤
      (R.summingENorm (expOfReal q)).toReal * ‖B‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hR eNorm_ne_top) hR'_le
    rwa [ENNReal.toReal_mul, toReal_eNorm] at h
  refine ⟨⟨hS', hR', by positivity, fun x' x'' b₀ ↦ ?_⟩, ?_⟩
  · have h1 : b₀ ((LipOp.comp B T A) x' - (LipOp.comp B T A) x'') =
        (dualAdj B b₀) (T (A x') - T (A x'')) := by simp [LipOp.comp_apply, map_sub]
    have hAdj : ‖dualAdj B b₀‖ ≤ ‖B‖ * ‖b₀‖ :=
      ((dualAdj B).le_opNorm b₀).trans (mul_le_mul_of_nonneg_right hAdj_norm (norm_nonneg b₀))
    rw [h1]
    calc
      |(dualAdj B b₀) (T (A x') - T (A x''))|
          ≤ C * dist (A x') (A x'') ^ θ * ‖S (A x') - S (A x'')‖ ^ (1 - θ) *
              ‖dualAdj B b₀‖ ^ ν * ‖R (dualAdj B b₀)‖ ^ (1 - ν) :=
        hdom (A x') (A x'') (dualAdj B b₀)
      _ ≤ C * (A.lipConst * dist x' x'') ^ θ * ‖S' x' - S' x''‖ ^ (1 - θ) *
            (‖B‖ * ‖b₀‖) ^ ν * ‖R' b₀‖ ^ (1 - ν) := by
        have hd := Real.rpow_le_rpow dist_nonneg (A.dist_le_lipConst_mul_dist x' x'') hθ0
        have hb := Real.rpow_le_rpow (norm_nonneg _) hAdj hν0
        dsimp only [S', R', LipOp.compRight_apply, ContinuousLinearMap.comp_apply]
        gcongr
      _ = (C * A.lipConst ^ θ * ‖B‖ ^ ν) * dist x' x'' ^ θ * ‖S' x' - S' x''‖ ^ (1 - θ) *
            ‖b₀‖ ^ ν * ‖R' b₀‖ ^ (1 - ν) := by
        rw [Real.mul_rpow hApos.le dist_nonneg, Real.mul_rpow hBpos.le (norm_nonneg b₀)]; ring
  · have h1 := Real.rpow_le_rpow (lipPSummingNorm_nonneg p S'.toLipMap) hS'_norm
      (sub_nonneg.2 hθ1.le)
    have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg hR'_norm (sub_nonneg.2 hν1.le)
    have hn₁ : 0 ≤ C * A.lipConst ^ θ * ‖B‖ ^ ν *
        (lipPSummingNorm p S.toLipMap * A.lipConst) ^ (1 - θ) :=
      mul_nonneg (by positivity)
        (Real.rpow_nonneg (mul_nonneg (lipPSummingNorm_nonneg _ _) A.lipConst_nonneg) _)
    have hn₂ : 0 ≤ C * A.lipConst ^ θ * ‖B‖ ^ ν := by positivity
    calc
      (C * A.lipConst ^ θ * ‖B‖ ^ ν) * lipPSummingNorm p S'.toLipMap ^ (1 - θ) *
          (R'.summingENorm (expOfReal q)).toReal ^ (1 - ν)
          ≤ (C * A.lipConst ^ θ * ‖B‖ ^ ν) * (lipPSummingNorm p S.toLipMap * A.lipConst) ^
              (1 - θ) * ((R.summingENorm (expOfReal q)).toReal * ‖B‖) ^ (1 - ν) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hn₂) h2 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          hn₁
      _ = (C * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
              (R.summingENorm (expOfReal q)).toReal ^ (1 - ν)) *
            (‖B‖ ^ ν * ‖B‖ ^ (1 - ν)) * (A.lipConst ^ θ * A.lipConst ^ (1 - θ)) := by
        rw [Real.mul_rpow (lipPSummingNorm_nonneg p S.toLipMap) hApos.le,
          Real.mul_rpow ENNReal.toReal_nonneg hBpos.le]; ring
      _ = _ := by
        rw [rpow_mul_rpow_one_sub hBpos.le hν1, rpow_mul_rpow_one_sub hApos.le hθ1]; ring

/-- Two-sided ideal closure: if $T \in \mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$,
$A \in \mathrm{Lip}_0(X_0, X)$, and $B \in \mathfrak{L}(F, F_0)$, then
$B \circ T \circ A \in \mathcal{D}^L_{(p, \theta, q, \nu)}(X_0, F_0)$. -/
theorem isLipDominated_comp {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {X₀ X : PointedMetricSpace} {F F₀ : RealBanachSpace}
    (B : F →L[ℝ] F₀) {T : LipOp X F} (A : LipMap X₀ X)
    (hT : IsLipDominated p θ q ν T) :
    IsLipDominated p θ q ν (LipOp.comp B T A) := by
  by_cases hBA : ‖B‖ * A.lipConst = 0
  · have hzero : LipOp.comp B T A = 0 := norm_le_zero_iff.1 <| by
      have hle := LipOp.norm_comp_le B T A
      have h0 : ‖B‖ * ‖T‖ * A.lipConst = 0 := by
        calc ‖B‖ * ‖T‖ * A.lipConst = (‖B‖ * A.lipConst) * ‖T‖ := by ring
        _ = 0 := by rw [hBA, zero_mul]
      linarith
    exact hzero ▸ isLipDominated_zero hp0 X₀ F₀
  have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) fun h ↦ hBA (by rw [← h, zero_mul])
  have hApos : 0 < A.lipConst :=
    lt_of_le_of_ne A.lipConst_nonneg fun h ↦ hBA (by rw [← h, mul_zero])
  obtain ⟨G, H, S, R, C, hw⟩ := hT
  exact ⟨G, H, _, _, _, (isLipDominatedFactor_comp_pos hp0 hθ0 hθ1 hν0 hν1 B A hBpos hApos hw).1⟩

/-- Ideal norm inequality $D^L_{(p, \theta, q, \nu)}(B \circ T \circ A) \le
\|B\| \cdot D^L_{(p, \theta, q, \nu)}(T) \cdot \mathrm{Lip}(A)$. -/
theorem lipDominatedNorm_comp_le {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {X₀ X : PointedMetricSpace} {F F₀ : RealBanachSpace}
    (B : F →L[ℝ] F₀) {T : LipOp X F} (A : LipMap X₀ X)
    (hT : IsLipDominated p θ q ν T) :
    lipDominatedNorm p θ q ν (LipOp.comp B T A) ≤
      ‖B‖ * lipDominatedNorm p θ q ν T * A.lipConst := by
  by_cases hBA : ‖B‖ * A.lipConst = 0
  · have hzero : LipOp.comp B T A = 0 := norm_le_zero_iff.1 <| by
      have hle := LipOp.norm_comp_le B T A
      have h0 : ‖B‖ * ‖T‖ * A.lipConst = 0 := by
        calc ‖B‖ * ‖T‖ * A.lipConst = (‖B‖ * A.lipConst) * ‖T‖ := by ring
        _ = 0 := by rw [hBA, zero_mul]
      linarith
    rw [hzero, lipDominatedNorm_zero hp0 hθ1]
    exact mul_nonneg (mul_nonneg (norm_nonneg B) (lipDominatedNorm_nonneg p θ q ν T))
      A.lipConst_nonneg
  have hBA_pos : 0 < ‖B‖ * A.lipConst :=
    lt_of_le_of_ne (mul_nonneg (norm_nonneg B) A.lipConst_nonneg) (Ne.symm hBA)
  have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) fun h ↦ hBA (by rw [← h, zero_mul])
  have hApos : 0 < A.lipConst :=
    lt_of_le_of_ne A.lipConst_nonneg fun h ↦ hBA (by rw [← h, mul_zero])
  rw [mul_right_comm, mul_comm (‖B‖ * A.lipConst), ← div_le_iff₀ hBA_pos]
  refine (le_lipDominatedNorm_iff hT).2 fun G H S R C hw ↦ ?_
  rw [div_le_iff₀ hBA_pos]
  have hc := isLipDominatedFactor_comp_pos hp0 hθ0 hθ1 hν0 hν1 B A hBpos hApos hw
  exact (lipDominatedNorm_le_of_factor hc.1).trans
    (hc.2.trans_eq (by ring))

/-- Scalar multiples preserve membership in $\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$. -/
theorem isLipDominated_smul {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace}
    (c : ℝ) {T : LipOp X F} (hT : IsLipDominated p θ q ν T) :
    IsLipDominated p θ q ν (c • T) := by
  rw [LipOp.smul_eq_comp_id c T]
  exact isLipDominated_comp hp0 hθ0 hθ1 hν0 hν1 (c • ContinuousLinearMap.id ℝ F) (LipMap.id X) hT

/-- Absolute homogeneity $D^L_{(p, \theta, q, \nu)}(c \cdot T) =
|c| \cdot D^L_{(p, \theta, q, \nu)}(T)$ for $T \in \mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$. -/
theorem lipDominatedNorm_smul {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace}
    (c : ℝ) {T : LipOp X F} (hT : IsLipDominated p θ q ν T) :
    lipDominatedNorm p θ q ν (c • T) = |c| * lipDominatedNorm p θ q ν T := by
  have hle (a : ℝ) {U : LipOp X F} (hU : IsLipDominated p θ q ν U) :
      lipDominatedNorm p θ q ν (a • U) ≤ |a| * lipDominatedNorm p θ q ν U := by
    rw [LipOp.smul_eq_comp_id a U]
    have ha1 : ‖a • ContinuousLinearMap.id ℝ F‖ ≤ |a| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg a) ContinuousLinearMap.norm_id_le
    calc
      lipDominatedNorm p θ q ν (LipOp.comp (a • ContinuousLinearMap.id ℝ F) U (LipMap.id X))
          ≤ ‖a • ContinuousLinearMap.id ℝ F‖ * lipDominatedNorm p θ q ν U *
              (LipMap.id X).lipConst :=
        lipDominatedNorm_comp_le hp0 hθ0 hθ1 hν0 hν1 _ _ hU
      _ ≤ |a| * lipDominatedNorm p θ q ν U * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right ha1 (lipDominatedNorm_nonneg p θ q ν U))
          (LipMap.lipConst_id_le X) (LipMap.lipConst_nonneg _)
          (mul_nonneg (abs_nonneg a) (lipDominatedNorm_nonneg p θ q ν U))
      _ = |a| * lipDominatedNorm p θ q ν U := mul_one _
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero, zero_mul, lipDominatedNorm_zero hp0 hθ1]
  · refine le_antisymm (hle c hT) ?_
    have hpos : 0 < |c| := abs_pos.2 hc
    have hmul := mul_le_mul_of_nonneg_left (hle c⁻¹ (isLipDominated_smul hp0 hθ0 hθ1 hν0 hν1 c hT))
      hpos.le
    rwa [inv_smul_smul₀ hc, abs_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

private lemma isLipDominatedFactor_rankOne_pos {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace}
    (g : LipDual X) (e : F) (hg : 0 < ‖g‖) (he : 0 < ‖e‖) :
    let R : StrongDual ℝ F →L[ℝ] realBanach :=
      (NormedSpace.inclusionInDoubleDual ℝ F e).smulRight (1 : ℝ)
    IsLipDominatedFactor p θ q ν (rankOne g e) realBanach realBanach g R
      (‖g‖ ^ θ * ‖e‖ ^ ν) ∧
      (R.summingENorm (expOfReal q)).toReal ≤ ‖e‖ := by
  let R : StrongDual ℝ F →L[ℝ] realBanach :=
    (NormedSpace.inclusionInDoubleDual ℝ F e).smulRight (1 : ℝ)
  have hR_enorm : R.summingENorm (expOfReal q) ≤ ‖e‖ₑ := by
    rw [ContinuousLinearMap.summingENorm_smulRight, eNorm_one, mul_one, ← ofReal_norm,
      ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (NormedSpace.double_dual_bound (𝕜 := ℝ) (E := F) e)
  have hR_ne : R.summingENorm (expOfReal q) ≠ ∞ :=
    ne_top_of_le_ne_top eNorm_ne_top hR_enorm
  have hR_le : (R.summingENorm (expOfReal q)).toReal ≤ ‖e‖ := by
    have h := ENNReal.toReal_mono eNorm_ne_top hR_enorm
    rwa [toReal_eNorm] at h
  refine ⟨⟨isLipPSumming_lipDual hp0 g, hR_ne, by positivity, fun x' x'' b ↦ ?_⟩, hR_le⟩
  have happ : b (rankOne g e x' - rankOne g e x'') = (g x' - g x'') * b e := by
    rw [rankOne_apply, rankOne_apply, ← sub_smul, map_smul, smul_eq_mul]
  have hRb : ‖R b‖ = |b e| := by
    change |NormedSpace.inclusionInDoubleDual ℝ F e b • (1 : ℝ)| = |b e|
    rw [NormedSpace.dual_def, smul_eq_mul, mul_one]
  have hg_diff : |g x' - g x''| ≤ ‖g‖ * dist x' x'' := by
    simpa [Real.norm_eq_abs] using g.norm_sub_le_norm_mul_dist x' x''
  have hg_sub : |g x' - g x''| ≤ ‖g‖ ^ θ * dist x' x'' ^ θ * ‖g x' - g x''‖ ^ (1 - θ) := by
    calc
      |g x' - g x''| = |g x' - g x''| ^ θ * |g x' - g x''| ^ (1 - θ) :=
        (rpow_mul_rpow_one_sub (abs_nonneg _) hθ1).symm
      _ ≤ (‖g‖ * dist x' x'') ^ θ * ‖g x' - g x''‖ ^ (1 - θ) := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hg_diff hθ0)
          (Real.rpow_nonneg (abs_nonneg _) _)
      _ = ‖g‖ ^ θ * dist x' x'' ^ θ * ‖g x' - g x''‖ ^ (1 - θ) := by
        rw [Real.mul_rpow hg.le dist_nonneg]
  have hbe_diff : |b e| ≤ ‖e‖ * ‖b‖ := by
    rw [mul_comm]; exact b.le_opNorm e
  have hbe_sub : |b e| ≤ ‖e‖ ^ ν * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) := by
    calc
      |b e| = |b e| ^ ν * |b e| ^ (1 - ν) := (rpow_mul_rpow_one_sub (abs_nonneg _) hν1).symm
      _ ≤ (‖e‖ * ‖b‖) ^ ν * ‖R b‖ ^ (1 - ν) := by
        rw [hRb]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hbe_diff hν0)
          (Real.rpow_nonneg (abs_nonneg _) _)
      _ = ‖e‖ ^ ν * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) := by
        rw [Real.mul_rpow he.le (norm_nonneg b)]
  rw [happ, abs_mul]
  calc
    |g x' - g x''| * |b e|
        ≤ (‖g‖ ^ θ * dist x' x'' ^ θ * ‖g x' - g x''‖ ^ (1 - θ)) *
            (‖e‖ ^ ν * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν)) :=
      mul_le_mul hg_sub hbe_sub (abs_nonneg _) (by positivity)
    _ = (‖g‖ ^ θ * ‖e‖ ^ ν) * dist x' x'' ^ θ * ‖g x' - g x''‖ ^ (1 - θ) *
          ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) := by ring

/-- Every elementary rank-one operator $g \boxdot e$ belongs to
$\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$. -/
theorem isLipDominated_rankOne {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} (g : LipDual X) (e : F) :
    IsLipDominated p θ q ν (rankOne g e) := by
  by_cases h0 : ‖g‖ * ‖e‖ = 0
  · have hzero : rankOne g e = 0 := by
      refine norm_le_zero_iff.1 ?_
      rw [norm_rankOne, h0]
    rw [hzero]
    exact isLipDominated_zero hp0 X F
  have hg : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) fun h ↦ h0 (by rw [← h, zero_mul])
  have he : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) fun h ↦ h0 (by rw [← h, mul_zero])
  exact ⟨realBanach, realBanach, g, _, ‖g‖ ^ θ * ‖e‖ ^ ν,
    (isLipDominatedFactor_rankOne_pos hp0 hθ0 hθ1 hν0 hν1 g e hg he).1⟩

/-- Exact rank-one norm identity $D^L_{(p, \theta, q, \nu)}(g \boxdot e) =
\mathrm{Lip}(g) \|e\|$. -/
@[simp]
theorem lipDominatedNorm_rankOne {p θ q ν : ℝ} (hp0 : 0 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} (g : LipDual X) (e : F) :
    lipDominatedNorm p θ q ν (rankOne g e) = ‖g‖ * ‖e‖ := by
  by_cases h0 : ‖g‖ * ‖e‖ = 0
  · have hzero : rankOne g e = 0 := by
      refine norm_le_zero_iff.1 ?_
      rw [norm_rankOne, h0]
    rw [hzero, lipDominatedNorm_zero hp0 hθ1, h0]
  have hg : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) fun h ↦ h0 (by rw [← h, zero_mul])
  have he : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) fun h ↦ h0 (by rw [← h, mul_zero])
  obtain ⟨hw, hR_le⟩ := isLipDominatedFactor_rankOne_pos (p := p) (q := q)
    hp0 hθ0 hθ1 hν0 hν1 g e hg he
  refine le_antisymm ?_ ?_
  · calc
      lipDominatedNorm p θ q ν (rankOne g e)
          ≤ (‖g‖ ^ θ * ‖e‖ ^ ν) * lipPSummingNorm p g.toLipMap ^ (1 - θ) *
              (((NormedSpace.inclusionInDoubleDual ℝ F e).smulRight (1 : ℝ)).summingENorm
                (expOfReal q)).toReal ^ (1 - ν) :=
        lipDominatedNorm_le_of_factor hw
      _ ≤ (‖g‖ ^ θ * ‖e‖ ^ ν) * ‖g‖ ^ (1 - θ) * ‖e‖ ^ (1 - ν) := by
        rw [lipPSummingNorm_lipDual hp0 g]
        have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hR_le (sub_nonneg.2 hν1.le)
        gcongr
      _ = (‖g‖ ^ θ * ‖g‖ ^ (1 - θ)) * (‖e‖ ^ ν * ‖e‖ ^ (1 - ν)) := by ring
      _ = ‖g‖ * ‖e‖ := by
        rw [rpow_mul_rpow_one_sub hg.le hθ1, rpow_mul_rpow_one_sub he.le hν1]
  · rw [← norm_rankOne]
    exact norm_le_lipDominatedNorm hp0 hθ1 hν1 ⟨_, _, _, _, _, hw⟩

/-! ### 3. Additivity and normed space structure (Proposition 22) -/

private def lpSumPTwoLinearPair (q : ℝ≥0∞) [Fact (1 ≤ q)] {E H₁ H₂ : RealBanachSpace}
    (R₁ : E →L[ℝ] H₁) (R₂ : E →L[ℝ] H₂) : E →L[ℝ] lpSumPTwo q H₁ H₂ :=
  (WithLp.prodContinuousLinearEquiv q ℝ H₁ H₂).symm.toContinuousLinearMap.comp (R₁.prod R₂)

@[simp]
private lemma lpSumPTwoLinearPair_apply (q : ℝ≥0∞) [Fact (1 ≤ q)] {E H₁ H₂ : RealBanachSpace}
    (R₁ : E →L[ℝ] H₁) (R₂ : E →L[ℝ] H₂) (x : E) :
    lpSumPTwoLinearPair q R₁ R₂ x = lpSumPTwoMk q (R₁ x) (R₂ x) := rfl

private lemma summingENorm_lpSumPTwoLinearPair_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {E H₁ H₂ : RealBanachSpace} {R₁ : E →L[ℝ] H₁} {R₂ : E →L[ℝ] H₂}
    (hR₁ : R₁.summingENorm q ≠ ∞) (hR₂ : R₂.summingENorm q ≠ ∞) :
    (lpSumPTwoLinearPair q R₁ R₂).summingENorm q ≤
      ENNReal.ofReal (((R₁.summingENorm q).toReal ^ q.toReal +
        (R₂.summingENorm q).toReal ^ q.toReal) ^ (1 / q.toReal)) := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hq
  set Q := q.toReal
  set K₁ := (R₁.summingENorm q).toReal
  set K₂ := (R₂.summingENorm q).toReal
  have hK₁ : 0 ≤ K₁ := ENNReal.toReal_nonneg
  have hK₂ : 0 ≤ K₂ := ENNReal.toReal_nonneg
  have hK_nonneg : 0 ≤ (K₁ ^ Q + K₂ ^ Q) ^ (1 / Q) := by positivity
  rw [ContinuousLinearMap.summingENorm_le_ofReal_iff hK_nonneg]
  intro n x
  set W := TauCeti.weakLpNorm (𝕜 := ℝ) q x
  have hW : 0 ≤ W := apply_nonneg _ _
  have hb₁ : ∑ i : Fin n, ‖R₁ (x i)‖ ^ Q ≤ (K₁ * W) ^ Q := by
    have h := R₁.norm_toLp_le_toReal_summingENorm_mul hR₁ x
    rwa [PiLp.norm_eq_sum hq0, one_div, Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hK₁ hW) hq0] at h
  have hb₂ : ∑ i : Fin n, ‖R₂ (x i)‖ ^ Q ≤ (K₂ * W) ^ Q := by
    have h := R₂.norm_toLp_le_toReal_summingENorm_mul hR₂ x
    rwa [PiLp.norm_eq_sum hq0, one_div, Real.rpow_inv_le_iff_of_pos
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hK₂ hW) hq0] at h
  have hsum : ∑ i : Fin n, ‖lpSumPTwoLinearPair q R₁ R₂ (x i)‖ ^ Q ≤
      ((K₁ ^ Q + K₂ ^ Q) ^ (1 / Q) * W) ^ Q :=
    calc
      ∑ i : Fin n, ‖lpSumPTwoLinearPair q R₁ R₂ (x i)‖ ^ Q
          = ∑ i : Fin n, (‖R₁ (x i)‖ ^ Q + ‖R₂ (x i)‖ ^ Q) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [lpSumPTwoLinearPair_apply, norm_lpSumPTwoMk_rpow hq]
      _ = (∑ i : Fin n, ‖R₁ (x i)‖ ^ Q) + (∑ i : Fin n, ‖R₂ (x i)‖ ^ Q) :=
        Finset.sum_add_distrib
      _ ≤ (K₁ * W) ^ Q + (K₂ * W) ^ Q := add_le_add hb₁ hb₂
      _ = ((K₁ ^ Q + K₂ ^ Q) ^ (1 / Q) * W) ^ Q := by
        rw [Real.mul_rpow hK₁ hW, Real.mul_rpow hK₂ hW, ← add_mul,
          Real.mul_rpow hK_nonneg hW, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
  rw [PiLp.norm_eq_sum hq0, one_div]
  change (∑ i : Fin n, ‖lpSumPTwoLinearPair q R₁ R₂ (x i)‖ ^ Q) ^ Q⁻¹ ≤
    (K₁ ^ Q + K₂ ^ Q) ^ Q⁻¹ * W
  exact (Real.rpow_inv_le_iff_of_pos (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg (by positivity) hW) hq0).2 (by simpa [one_div] using hsum)

private lemma exists_lipDominatedFactor_lt {p θ q ν : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : IsLipDominated p θ q ν T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G H : RealBanachSpace) (S : LipOp X G) (R : StrongDual ℝ F →L[ℝ] H) (C : ℝ),
      IsLipDominatedFactor p θ q ν T G H S R C ∧
        C * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
          (R.summingENorm (expOfReal q)).toReal ^ (1 - ν) <
          lipDominatedNorm p θ q ν T + ε := by
  have hlt := exists_lt_of_csInf_lt (lipDominatedValueSet_nonempty hT)
    (lt_add_of_pos_right (lipDominatedNorm p θ q ν T) hε)
  obtain ⟨v, ⟨G, H, S, R, C, hw, rfl⟩, hv⟩ := hlt
  exact ⟨G, H, S, R, C, hw, hv⟩

private lemma factor_smul_norm {p θ q ν r : ℝ} (hp1 : 1 ≤ p)
    (hθ1 : θ < 1) (hν1 : ν < 1) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F} (hT_ne : T ≠ 0)
    {G H : RealBanachSpace} {S : LipOp X G} {R : StrongDual ℝ F →L[ℝ] H} {C : ℝ}
    (hw : IsLipDominatedFactor p θ q ν T G H S R C) :
    let M := C * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
      (R.summingENorm (expOfReal q)).toReal ^ (1 - ν)
    ∃ (S' : LipOp X G) (R' : StrongDual ℝ F →L[ℝ] H),
      IsLipPSumming p S'.toLipMap ∧ lipPSummingNorm p S'.toLipMap = M ^ (1 / p) ∧
      R'.summingENorm (expOfReal q) ≠ ∞ ∧
      (R'.summingENorm (expOfReal q)).toReal = M ^ (1 / q) ∧
      ∀ (x' x'' : X) (b : StrongDual ℝ F),
        |b (T x' - T x'')| ≤
          M ^ (1 / r) * dist x' x'' ^ θ * ‖S' x' - S' x''‖ ^ (1 - θ) *
            ‖b‖ ^ ν * ‖R' b‖ ^ (1 - ν) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨hS, hR, hC, hdom⟩ := hw
  have hw' : IsLipDominatedFactor p θ q ν T G H S R C := ⟨hS, hR, hC, hdom⟩
  have hpS_pos : 0 < lipPSummingNorm p S.toLipMap :=
    lt_of_le_of_ne (lipPSummingNorm_nonneg p S.toLipMap) fun h0 ↦
      hT_ne (eq_zero_of_dominatedFactor_zero hp0 hθ1 hν1 hw' (Or.inl h0.symm))
  have hqR_pos : 0 < (R.summingENorm (expOfReal q)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦
      hT_ne (eq_zero_of_dominatedFactor_zero hp0 hθ1 hν1 hw' (Or.inr h0.symm))
  set pS := lipPSummingNorm p S.toLipMap
  set qR := (R.summingENorm (expOfReal q)).toReal
  set M := C * pS ^ (1 - θ) * qR ^ (1 - ν)
  have hM : 0 < M := by positivity
  set s := M ^ (1 / p) / pS
  set t := M ^ (1 / q) / qR
  have hs : 0 < s := by positivity
  have ht : 0 < t := by positivity
  let S' : LipOp X G := s • S
  let R' : StrongDual ℝ F →L[ℝ] H := t • R
  have hS'_mem : IsLipPSumming p S'.toLipMap := by
    have heq : S'.toLipMap = (toLipMap (s • ContinuousLinearMap.id ℝ G)).comp
        (S.toLipMap.comp (LipMap.id X)) := by ext x; rfl
    exact heq ▸ isLipPSumming_comp hp0 _ (LipMap.id X) hS
  have hS'_norm : lipPSummingNorm p S'.toLipMap = M ^ (1 / p) := by
    rw [lipPSummingNorm_smul hp0 s S, abs_of_pos hs, div_mul_cancel₀ _ hpS_pos.ne']
  have hR'_ne : R'.summingENorm (expOfReal q) ≠ ∞ := by
    change (t • R).summingENorm (expOfReal q) ≠ ∞
    rw [ContinuousLinearMap.summingENorm_smul]; exact ENNReal.mul_ne_top eNorm_ne_top hR
  have hR'_norm : (R'.summingENorm (expOfReal q)).toReal = M ^ (1 / q) := by
    change ((t • R).summingENorm (expOfReal q)).toReal = M ^ (1 / q)
    rw [ContinuousLinearMap.summingENorm_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_eq_abs, abs_of_pos ht, div_mul_cancel₀ _ hqR_pos.ne']
  have hscale : M ^ (1 / r) * s ^ (1 - θ) * t ^ (1 - ν) = C := by
    have hpow : M ^ (1 / r) * (M ^ (1 / p)) ^ (1 - θ) * (M ^ (1 / q)) ^ (1 - ν) = M := by
      rw [← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le, ← Real.rpow_add hM, ← Real.rpow_add hM]
      have hexp : 1 / r + 1 / p * (1 - θ) + 1 / q * (1 - ν) = 1 := by
        simpa [one_div_mul_eq_div, div_eq_mul_inv, mul_comm] using hrel
      rw [hexp, Real.rpow_one]
    calc
      M ^ (1 / r) * s ^ (1 - θ) * t ^ (1 - ν)
          = M ^ (1 / r) * ((M ^ (1 / p)) ^ (1 - θ) / pS ^ (1 - θ)) *
              ((M ^ (1 / q)) ^ (1 - ν) / qR ^ (1 - ν)) := by
        rw [Real.div_rpow (by positivity) hpS_pos.le, Real.div_rpow (by positivity) hqR_pos.le]
      _ = (M ^ (1 / r) * (M ^ (1 / p)) ^ (1 - θ) * (M ^ (1 / q)) ^ (1 - ν)) /
            (pS ^ (1 - θ) * qR ^ (1 - ν)) := by ring
      _ = M / (pS ^ (1 - θ) * qR ^ (1 - ν)) := by rw [hpow]
      _ = C := by dsimp [M]; field_simp
  refine ⟨S', R', hS'_mem, hS'_norm, hR'_ne, hR'_norm, fun x' x'' b ↦ ?_⟩
  have hS1 : ‖S' x' - S' x''‖ = s * ‖S x' - S x''‖ := by
    simp only [S', LipOp.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hR1 : ‖R' b‖ = t * ‖R b‖ := by
    change ‖t • R b‖ = t * ‖R b‖; rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  rw [hS1, hR1, Real.mul_rpow hs.le (norm_nonneg _), Real.mul_rpow ht.le (norm_nonneg _)]
  calc
    |b (T x' - T x'')|
        ≤ C * dist x' x'' ^ θ * ‖S x' - S x''‖ ^ (1 - θ) * ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) :=
      hdom x' x'' b
    _ = M ^ (1 / r) * dist x' x'' ^ θ * (s ^ (1 - θ) * ‖S x' - S x''‖ ^ (1 - θ)) *
          ‖b‖ ^ ν * (t ^ (1 - ν) * ‖R b‖ ^ (1 - ν)) := by rw [← hscale]; ring

private lemma isLipDominated_add_of_nonzero {p θ q ν r : ℝ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hθ1 : θ < 1) (hν1 : ν < 1)
    (hr0 : 0 < r) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T₁ T₂ : LipOp X F}
    (hT₁_ne : T₁ ≠ 0) (hT₂_ne : T₂ ≠ 0)
    {G₁ G₂ H₁ H₂ : RealBanachSpace} {S₁ : LipOp X G₁} {S₂ : LipOp X G₂}
    {R₁ : StrongDual ℝ F →L[ℝ] H₁} {R₂ : StrongDual ℝ F →L[ℝ] H₂} {C₁ C₂ : ℝ}
    (hw₁ : IsLipDominatedFactor p θ q ν T₁ G₁ H₁ S₁ R₁ C₁)
    (hw₂ : IsLipDominatedFactor p θ q ν T₂ G₂ H₂ S₂ R₂ C₂) :
    let M₁ := C₁ * lipPSummingNorm p S₁.toLipMap ^ (1 - θ) *
      (R₁.summingENorm (expOfReal q)).toReal ^ (1 - ν)
    let M₂ := C₂ * lipPSummingNorm p S₂.toLipMap ^ (1 - θ) *
      (R₂.summingENorm (expOfReal q)).toReal ^ (1 - ν)
    IsLipDominated p θ q ν (T₁ + T₂) ∧
      lipDominatedNorm p θ q ν (T₁ + T₂) ≤ M₁ + M₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have h1ν : 0 < 1 - ν := sub_pos.2 hν1
  set M₁ := C₁ * lipPSummingNorm p S₁.toLipMap ^ (1 - θ) *
    (R₁.summingENorm (expOfReal q)).toReal ^ (1 - ν)
  set M₂ := C₂ * lipPSummingNorm p S₂.toLipMap ^ (1 - θ) *
    (R₂.summingENorm (expOfReal q)).toReal ^ (1 - ν)
  obtain ⟨S₁', R₁', hS₁'_mem, hS₁'_norm, hR₁'_ne, hR₁'_norm, hdom₁'⟩ :=
    factor_smul_norm hp1 hθ1 hν1 hrel hT₁_ne hw₁
  obtain ⟨S₂', R₂', hS₂'_mem, hS₂'_norm, hR₂'_ne, hR₂'_norm, hdom₂'⟩ :=
    factor_smul_norm hp1 hθ1 hν1 hrel hT₂_ne hw₂
  have hM₁ : 0 ≤ M₁ := mul_nonneg (mul_nonneg hw₁.2.2.1.le (Real.rpow_nonneg
    (lipPSummingNorm_nonneg _ _) _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hM₂ : 0 ≤ M₂ := mul_nonneg (mul_nonneg hw₂.2.2.1.le (Real.rpow_nonneg
    (lipPSummingNorm_nonneg _ _) _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hM_pos : 0 < M₁ + M₂ := by
    by_contra! hle
    have h1 : M₁ = 0 := le_antisymm (by linarith) hM₁
    have h0' := (norm_le_lipDominatedNorm hp0 hθ1 hν1 ⟨G₁, H₁, S₁, R₁, C₁, hw₁⟩).trans
      (lipDominatedNorm_le_of_factor hw₁)
    exact hT₁_ne (norm_le_zero_iff.1 (by simpa [M₁] using h0'.trans_eq h1))
  let pE : ℝ≥0∞ := expOfReal p
  let qE : ℝ≥0∞ := expOfReal q
  have hpE_eq : pE = ENNReal.ofReal p := expOfReal_eq_ofReal hp1
  have hqE_eq : qE = ENNReal.ofReal q := expOfReal_eq_ofReal hq1
  have hpE_ne : pE ≠ ∞ := hpE_eq ▸ ENNReal.ofReal_ne_top
  have hqE_ne : qE ≠ ∞ := hqE_eq ▸ ENNReal.ofReal_ne_top
  have hpE_toReal : pE.toReal = p := by rw [hpE_eq, ENNReal.toReal_ofReal hp0.le]
  have hqE_toReal : qE.toReal = q := by rw [hqE_eq, ENNReal.toReal_ofReal hq0.le]
  let S : LipOp X (lpSumPTwo pE G₁ G₂) := lpSumPTwoPair pE hpE_ne S₁' S₂'
  let R : StrongDual ℝ F →L[ℝ] lpSumPTwo qE H₁ H₂ :=
    lpSumPTwoLinearPair qE (E := F.dual) R₁' R₂'
  have hS_pair := lipPSummingNorm_lpSumPTwo_le (p := pE) hpE_ne (S₁ := S₁') (S₂ := S₂')
    (by simpa [hpE_toReal] using hS₁'_mem) (by simpa [hpE_toReal] using hS₂'_mem)
  rw [hpE_toReal] at hS_pair
  have hS_norm : lipPSummingNorm p S.toLipMap ≤ (M₁ + M₂) ^ (1 / p) := by
    refine hS_pair.2.trans_eq ?_
    rw [hS₁'_norm, hS₂'_norm, ← Real.rpow_mul hM₁, ← Real.rpow_mul hM₂,
      one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
  have hR_le : R.summingENorm qE ≤ ENNReal.ofReal ((M₁ + M₂) ^ (1 / q)) := by
    refine (summingENorm_lpSumPTwoLinearPair_le hqE_ne hR₁'_ne hR₂'_ne).trans_eq ?_
    rw [hqE_toReal, hR₁'_norm, hR₂'_norm, ← Real.rpow_mul hM₁, ← Real.rpow_mul hM₂,
      one_div_mul_cancel hq0.ne', Real.rpow_one, Real.rpow_one]
  have hR_ne : R.summingENorm qE ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR_le
  have hR_norm : (R.summingENorm qE).toReal ≤ (M₁ + M₂) ^ (1 / q) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hw_sum : IsLipDominatedFactor p θ q ν (T₁ + T₂)
      (lpSumPTwo pE G₁ G₂) (lpSumPTwo qE H₁ H₂) S R ((M₁ + M₂) ^ (1 / r)) := by
    refine ⟨hS_pair.1, hR_ne, by positivity, fun x' x'' b ↦ ?_⟩
    have htri : |b ((T₁ + T₂) x' - (T₁ + T₂) x'')| ≤
        |b (T₁ x' - T₁ x'')| + |b (T₂ x' - T₂ x'')| := by
      have heq : (T₁ + T₂) x' - (T₁ + T₂) x'' = (T₁ x' - T₁ x'') + (T₂ x' - T₂ x'') := by
        simp only [LipOp.add_apply]; abel
      rw [heq, map_add]; exact abs_add_le _ _
    let A : Fin 2 → ℝ := ![M₁, M₂]
    let B : Fin 2 → ℝ := ![‖S₁' x' - S₁' x''‖ ^ p, ‖S₂' x' - S₂' x''‖ ^ p]
    let D : Fin 2 → ℝ := ![‖R₁' b‖ ^ q, ‖R₂' b‖ ^ q]
    have hHolder := sum_rpow_mul_rpow_mul_rpow_le (Finset.univ : Finset (Fin 2))
      (one_div_pos.2 hr0) (div_pos h1θ hp0) (div_pos h1ν hq0) hrel (A := A) (B := B) (D := D)
      (fun i _ ↦ by fin_cases i <;> simp [A, hM₁, hM₂])
      (fun i _ ↦ by fin_cases i <;> simp [B, Real.rpow_nonneg])
      (fun i _ ↦ by fin_cases i <;> simp [D, Real.rpow_nonneg])
    have hL : ∑ i : Fin 2, A i ^ (1 / r) * B i ^ ((1 - θ) / p) * D i ^ ((1 - ν) / q) =
        M₁ ^ (1 / r) * ‖S₁' x' - S₁' x''‖ ^ (1 - θ) * ‖R₁' b‖ ^ (1 - ν) +
          M₂ ^ (1 / r) * ‖S₂' x' - S₂' x''‖ ^ (1 - θ) * ‖R₂' b‖ ^ (1 - ν) := by
      rw [Fin.sum_univ_two]
      simp only [A, B, D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ hq0.ne']
    have hSA : ∑ i : Fin 2, A i = M₁ + M₂ := by rw [Fin.sum_univ_two]; rfl
    have hSB : ∑ i : Fin 2, B i = ‖S x' - S x''‖ ^ p := by
      rw [Fin.sum_univ_two]
      change ‖S₁' x' - S₁' x''‖ ^ p + ‖S₂' x' - S₂' x''‖ ^ p =
        ‖lpSumPTwoMk pE (S₁' x') (S₂' x') - lpSumPTwoMk pE (S₁' x'') (S₂' x'')‖ ^ p
      rw [lpSumPTwoMk_sub]
      have hnp := (norm_lpSumPTwoMk_rpow (p := pE) hpE_ne (S₁' x' - S₁' x'')
        (S₂' x' - S₂' x'')).symm
      rwa [hpE_toReal] at hnp
    have hSD : ∑ i : Fin 2, D i = ‖R b‖ ^ q := by
      rw [Fin.sum_univ_two]
      change ‖R₁' b‖ ^ q + ‖R₂' b‖ ^ q = ‖lpSumPTwoMk qE (R₁' b) (R₂' b)‖ ^ q
      have hnr := (norm_lpSumPTwoMk_rpow (p := qE) hqE_ne (R₁' b) (R₂' b)).symm
      rwa [hqE_toReal] at hnr
    rw [hL, hSA, hSB, hSD, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ hq0.ne'] at hHolder
    calc
      |b ((T₁ + T₂) x' - (T₁ + T₂) x'')|
          ≤ |b (T₁ x' - T₁ x'')| + |b (T₂ x' - T₂ x'')| := htri
      _ ≤ (M₁ ^ (1 / r) * dist x' x'' ^ θ * ‖S₁' x' - S₁' x''‖ ^ (1 - θ) *
              ‖b‖ ^ ν * ‖R₁' b‖ ^ (1 - ν)) +
            (M₂ ^ (1 / r) * dist x' x'' ^ θ * ‖S₂' x' - S₂' x''‖ ^ (1 - θ) *
              ‖b‖ ^ ν * ‖R₂' b‖ ^ (1 - ν)) := add_le_add (hdom₁' x' x'' b) (hdom₂' x' x'' b)
      _ = dist x' x'' ^ θ * ‖b‖ ^ ν *
            (M₁ ^ (1 / r) * ‖S₁' x' - S₁' x''‖ ^ (1 - θ) * ‖R₁' b‖ ^ (1 - ν) +
              M₂ ^ (1 / r) * ‖S₂' x' - S₂' x''‖ ^ (1 - θ) * ‖R₂' b‖ ^ (1 - ν)) := by ring
      _ ≤ dist x' x'' ^ θ * ‖b‖ ^ ν *
            ((M₁ + M₂) ^ (1 / r) * ‖S x' - S x''‖ ^ (1 - θ) * ‖R b‖ ^ (1 - ν)) :=
        mul_le_mul_of_nonneg_left hHolder (by positivity)
      _ = (M₁ + M₂) ^ (1 / r) * dist x' x'' ^ θ * ‖S x' - S x''‖ ^ (1 - θ) *
            ‖b‖ ^ ν * ‖R b‖ ^ (1 - ν) := by ring
  refine ⟨⟨_, _, S, R, (M₁ + M₂) ^ (1 / r), hw_sum⟩, ?_⟩
  calc
    lipDominatedNorm p θ q ν (T₁ + T₂)
        ≤ (M₁ + M₂) ^ (1 / r) * lipPSummingNorm p S.toLipMap ^ (1 - θ) *
            (R.summingENorm qE).toReal ^ (1 - ν) :=
      lipDominatedNorm_le_of_factor hw_sum
    _ ≤ (M₁ + M₂) ^ (1 / r) * ((M₁ + M₂) ^ (1 / p)) ^ (1 - θ) *
          ((M₁ + M₂) ^ (1 / q)) ^ (1 - ν) := by
      have h1 := Real.rpow_le_rpow (lipPSummingNorm_nonneg p S.toLipMap) hS_norm h1θ.le
      have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg hR_norm h1ν.le
      have hn₁ : 0 ≤ (M₁ + M₂) ^ (1 / r) * ((M₁ + M₂) ^ (1 / p)) ^ (1 - θ) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
        (Real.rpow_nonneg ENNReal.toReal_nonneg _) hn₁
    _ = M₁ + M₂ := by
      rw [← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hM_pos.le,
        ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
      have hexp : 1 / r + 1 / p * (1 - θ) + 1 / q * (1 - ν) = 1 := by
        simpa [one_div_mul_eq_div, div_eq_mul_inv, mul_comm] using hrel
      rw [hexp, Real.rpow_one]

/-- Closure under addition for $\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$ when $1 \le p, q$,
$0 \le \theta, \nu < 1$, and $\frac{1}{r} + \frac{1-\theta}{p} + \frac{1-\nu}{q} = 1$ with
$r > 0$ (Proposition 22, Eqs. (19)–(21),
`main.tex:914-987`). -/
theorem isLipDominated_add {p θ q ν r : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1) (hr0 : 0 < r) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T₁ T₂ : LipOp X F}
    (hT₁ : IsLipDominated p θ q ν T₁) (hT₂ : IsLipDominated p θ q ν T₂) :
    IsLipDominated p θ q ν (T₁ + T₂) := by
  by_cases h1 : T₁ = 0
  · subst h1; simpa using hT₂
  by_cases h2 : T₂ = 0
  · subst h2; simpa using hT₁
  obtain ⟨G₁, H₁, S₁, R₁, C₁, hw₁⟩ := hT₁
  obtain ⟨G₂, H₂, S₂, R₂, C₂, hw₂⟩ := hT₂
  exact (isLipDominated_add_of_nonzero hp1 hq1 hθ1 hν1 hr0 hrel h1 h2 hw₁ hw₂).1

/-- Triangle inequality $D^L_{(p, \theta, q, \nu)}(T_1 + T_2) \le
D^L_{(p, \theta, q, \nu)}(T_1) + D^L_{(p, \theta, q, \nu)}(T_2)$ (Proposition 22,
`main.tex:914-987`). -/
theorem lipDominatedNorm_add_le {p θ q ν r : ℝ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ1 : θ < 1) (hν1 : ν < 1) (hr0 : 0 < r) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T₁ T₂ : LipOp X F}
    (hT₁ : IsLipDominated p θ q ν T₁) (hT₂ : IsLipDominated p θ q ν T₂) :
    lipDominatedNorm p θ q ν (T₁ + T₂) ≤
      lipDominatedNorm p θ q ν T₁ + lipDominatedNorm p θ q ν T₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  by_cases h1 : T₁ = 0
  · subst h1; simp [lipDominatedNorm_zero hp0 hθ1]
  by_cases h2 : T₂ = 0
  · subst h2; simp [lipDominatedNorm_zero hp0 hθ1]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨G₁, H₁, S₁, R₁, C₁, hw₁, hlt₁⟩ := exists_lipDominatedFactor_lt hT₁ (half_pos hε)
  obtain ⟨G₂, H₂, S₂, R₂, C₂, hw₂, hlt₂⟩ := exists_lipDominatedFactor_lt hT₂ (half_pos hε)
  have hle := (isLipDominated_add_of_nonzero hp1 hq1 hθ1 hν1 hr0 hrel h1 h2 hw₁ hw₂).2
  linarith

/-- The normed nonlinear ideal $[\mathcal{D}^L_{(p, \theta, q, \nu)}, D^L_{(p, \theta, q, \nu)}]$
for $1 \le p, q$, $0 \le \theta, \nu < 1$, and $r > 0$ with
$\frac{1}{r} + \frac{1-\theta}{p} + \frac{1-\nu}{q} = 1$ (Proposition 22,
`main.tex:914-987`). -/
@[expose]
def lipDominatedNormedIdeal (p θ q ν r : ℝ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hr0 : 0 < r) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1) : NormedNonlinearIdeal :=
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  NormedNonlinearIdeal.mkOfNorm
    { memSet := {T | IsLipDominated p θ q ν T}
      rankOne_mem := fun g e ↦ isLipDominated_rankOne hp0 hθ0 hθ1 hν0 hν1 g e
      add_mem := fun hS hT ↦ isLipDominated_add hp1 hq1 hθ1 hν1 hr0 hrel hS hT
      comp_mem := fun {_ _ _ _} B {_} A hT ↦ isLipDominated_comp hp0 hθ0 hθ1 hν0 hν1 B A hT }
    (fun T ↦ lipDominatedNorm p θ q ν T)
    (fun _ ↦ lipDominatedNorm_nonneg p θ q ν _)
    (fun g e ↦ lipDominatedNorm_rankOne hp0 hθ0 hθ1 hν0 hν1 g e)
    (fun hS hT ↦ lipDominatedNorm_add_le hp1 hq1 hθ1 hν1 hr0 hrel hS hT)
    (fun {_ _ _ _} B {_} A hT ↦ lipDominatedNorm_comp_le hp0 hθ0 hθ1 hν0 hν1 B A hT)

/-- Proposition 22 (`main.tex:914-987`): the normed space
$\mathcal{D}^L_{(p, \theta, q, \nu)}(X, F)$ equipped with the norm
$D^L_{(p, \theta, q, \nu)}$. -/
abbrev LipDominatedSpace (p θ q ν r : ℝ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hr0 : 0 < r) (hrel : 1 / r + (1 - θ) / p + (1 - ν) / q = 1)
    (X : PointedMetricSpace) (F : RealBanachSpace) : Type :=
  (lipDominatedNormedIdeal p θ q ν r hp1 hq1 hθ0 hθ1 hν0 hν1 hr0 hrel).Component X F

/-! ### 4. Specialization at `θ = ν = 0`: Lipschitz `(p, q)`-dominated operators -/

/-- Factorization predicate for a Lipschitz $(p, q)$-dominated operator ($\theta = \nu = 0$,
Remark 6 `main.tex:990-992`):
$|\langle T x' - T x'', b^*\rangle| \le C \|S x' - S x''\| \|R b^*\|$. -/
@[expose]
def IsLipPQDominatedFactor (p q : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F)
    (G H : RealBanachSpace) (S : LipOp X G) (R : StrongDual ℝ F →L[ℝ] H) (C : ℝ) : Prop :=
  IsLipPSumming p S.toLipMap ∧ R.summingENorm (expOfReal q) ≠ ∞ ∧ 0 < C ∧
    ∀ (x' x'' : X) (b : StrongDual ℝ F), |b (T x' - T x'')| ≤ C * ‖S x' - S x''‖ * ‖R b‖

/-- Membership predicate for the class $\mathcal{D}^L_{(p, q)}(X, F)$ of Lipschitz
$(p, q)$-dominated operators (Remark 6, `main.tex:990-992`). -/
@[expose]
def IsLipPQDominated (p q : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) : Prop :=
  ∃ (G H : RealBanachSpace) (S : LipOp X G) (R : StrongDual ℝ F →L[ℝ] H) (C : ℝ),
    IsLipPQDominatedFactor p q T G H S R C

/-- The Lipschitz $(p, q)$-dominated norm $D^L_{(p, q)}(T)$ (Remark 6, `main.tex:990-992`). -/
@[expose]
def lipPQDominatedNorm (p q : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) : ℝ :=
  sInf {v : ℝ | ∃ (G H : RealBanachSpace) (S : LipOp X G) (R : StrongDual ℝ F →L[ℝ] H) (C : ℝ),
    IsLipPQDominatedFactor p q T G H S R C ∧
      v = C * lipPSummingNorm p S.toLipMap * (R.summingENorm (expOfReal q)).toReal}

/-- Remark 6 (`main.tex:990-992`): at $\theta = 0$ and $\nu = 0$,
$\mathcal{D}^L_{(p, 0, q, 0)}(X, F)$ coincides with $\mathcal{D}^L_{(p, q)}(X, F)$. -/
theorem isLipDominated_zero_iff (p q : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    IsLipDominated p 0 q 0 T ↔ IsLipPQDominated p q T := by
  simp only [IsLipDominated, IsLipPQDominated, IsLipDominatedFactor, IsLipPQDominatedFactor,
    sub_zero, Real.rpow_zero, Real.rpow_one, mul_one]

/-- Remark 6 (`main.tex:990-992`): at $\theta = 0$ and $\nu = 0$,
$D^L_{(p, 0, q, 0)}(T) = D^L_{(p, q)}(T)$. -/
theorem lipDominatedNorm_zero_eq (p q : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    lipDominatedNorm p 0 q 0 T = lipPQDominatedNorm p q T := by
  simp only [lipDominatedNorm, lipPQDominatedNorm, lipDominatedValueSet, IsLipDominatedFactor,
    IsLipPQDominatedFactor, sub_zero, Real.rpow_zero, Real.rpow_one, mul_one]

end Papers.arxiv_1806_06060
