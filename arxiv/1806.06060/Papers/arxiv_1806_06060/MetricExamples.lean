module

public import Papers.arxiv_1806_06060.MetricIdeals

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Metric Characterization of `(p, θ)`-Summing Maps, Mixing Ideals, and Two-Ideal Interpolation

Formalizes the remaining metric-to-metric constructions of Section 4 of `arXiv:1806.06060v1`:
1. The Achour–Rueda–Yahi four-way characterization of Lipschitz $(p, \theta)$-summing maps for
   $1 \le p < \infty$ and $0 \le \theta < 1$, including canonical Lipschitz factorization through
   the intermediate quotient space $X_{p,\theta}^\mu$ and optimal constant equalities.
2. Achour–Dahia–Saleh's Lipschitz $(s; q, \theta)$-mixing sequence norm
   $\mathfrak{m}^{L,\theta}_{(s;q)}$ and normed metric nonlinear ideal
   $[\mathbf{M}^{L,\theta}_{(s;q)}, \mathbf{m}^{L,\theta}_{(s;q)}]$ for $0 < q \le s$ and
   $0 \le \theta < 1$.
3. The two-ideal metric interpolative procedure
   $[(\mathscr{A}^L, \mathscr{B}^L)_\theta, (\mathbf{A}^L, \mathbf{B}^L)_\theta]$ and its
   identification $[(\mathscr{A}^L, \mathscr{L})_\theta, (\mathbf{A}^L, \mathrm{Lip})_\theta] =
   [\mathscr{A}^L_\theta, \mathbf{A}^L_\theta]$.

## Main declarations

- `deltaEvalCont`, `deltaEvalRange`, `deltaEvalMap`, `lipDomStepGauge`, `lipDomChainDist`,
  `lipDomSpace`, `lipDomQuotientMap`, `exists_lipDomFactor_of_stepGauge`, `IsLipDomCondIII`,
  `lipPThetaSumming_tfae`, `lipPThetaSummingNorm_eq_sInf_condII`,
  `lipPThetaSummingNorm_eq_sInf_condIII`: canonical evaluation embedding $\delta_X$, quotient
  space $X_{p,\theta}^\mu$, and the Achour–Rueda–Yahi equivalence theorem.
- `lipMixingSeqNorm`, `IsLipMixingWith`, `IsLipMixing`, `lipMixingNorm`, `lipMixingIdeal`:
  Lipschitz $(s; q, \theta)$-mixing sequence norm and normed metric nonlinear ideal.
- `IsMetricTwoIdealInterpFactor`, `metricTwoIdealInterpMem`, `metricTwoIdealInterpValueSet`,
  `metricTwoIdealInterpNorm`, `metricTwoIdealInterpNorm_le_of_factor`,
  `NormedMetricNonlinearIdeal.twoIdealInterp`, `metricTwoIdealInterp_allMetricLip_mem_iff`,
  `metricTwoIdealInterpNorm_allMetricLip_eq`,
  `NormedMetricNonlinearIdeal.twoIdealInterp_allMetricLip_eq_interp`: two-ideal metric
  interpolative procedure and specialization to $\mathscr{L}$.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Section 4 (Subsection 4.2):
  - Theorem 4 (lines 1310–1350): `lipDomSpace`, `lipDomQuotientMap`,
    `lipPThetaSumming_tfae`, `lipPThetaSummingNorm_eq_sInf_condII`,
    `lipPThetaSummingNorm_eq_sInf_condIII`.
  - Example (2) and Proposition 26 (lines 1358–1376, Eq. (34)):
    `lipMixingSeqNorm`, `IsLipMixingWith`, `lipMixingIdeal`.
  - Remark 9 (lines 1405–1416, Eq. (35)): `IsMetricTwoIdealInterpFactor`,
    `NormedMetricNonlinearIdeal.twoIdealInterp`, `metricTwoIdealInterp_allMetricLip_mem_iff`,
    `metricTwoIdealInterpNorm_allMetricLip_eq`,
    `NormedMetricNonlinearIdeal.twoIdealInterp_allMetricLip_eq_interp`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Achour–Rueda–Yahi characterization of Lipschitz `(p, θ)`-summing maps -/

/-- Canonical evaluation map $\delta_X : X \to C(B_{X^\#}, \mathbb{R})$ sending `x` to `f ↦ f x`. -/
@[expose]
def deltaEvalCont (X : PointedMetricSpace) :
    LipOp X (RealBanachSpace.of C(LipUnitBall X, ℝ)) :=
  LipOp.mkOfFun (fun x ↦ LipUnitBall.evalCont x)
    ⟨1, LipschitzWith.of_dist_le_mul fun x' x'' ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm]
      exact (ContinuousMap.norm_le _ dist_nonneg).2 fun f ↦ by
        simpa [Real.norm_eq_abs] using f.abs_sub_le_dist x' x''⟩
    (by ext f; simp)

@[simp] theorem deltaEvalCont_apply (X : PointedMetricSpace) (x : X) (f : LipUnitBall X) :
    deltaEvalCont X x f = f x := rfl

/-- The canonical evaluation map $\delta_X : X \to C(B_{X^\#}, \mathbb{R})$ is an isometric
embedding: $\|\delta_X(x') - \delta_X(x'')\|_\infty = d_X(x', x'')$. -/
theorem norm_deltaEvalCont_sub (X : PointedMetricSpace) (x' x'' : X) :
    ‖deltaEvalCont X x' - deltaEvalCont X x''‖ = dist x' x'' := by
  refine le_antisymm ((ContinuousMap.norm_le _ dist_nonneg).2 fun f ↦ ?_) ?_
  · change |(deltaEvalCont X x' - deltaEvalCont X x'') f| ≤ dist x' x''
    rw [ContinuousMap.coe_sub, Pi.sub_apply, deltaEvalCont_apply, deltaEvalCont_apply]
    exact f.abs_sub_le_dist x' x''
  · obtain ⟨f, hf⟩ := LipUnitBall.exists_attaining_dist x' x''
    have hpt : |(deltaEvalCont X x' - deltaEvalCont X x'') f| ≤
        ‖deltaEvalCont X x' - deltaEvalCont X x''‖ := by
      simpa [Real.norm_eq_abs] using
        (deltaEvalCont X x' - deltaEvalCont X x'').norm_coe_le_norm f
    rw [ContinuousMap.coe_sub, Pi.sub_apply, deltaEvalCont_apply, deltaEvalCont_apply, hf] at hpt
    exact hpt

/-- The range $\delta_X(X) \subseteq C(B_{X^\#}, \mathbb{R})$ as a pointed metric space with
basepoint $\delta_X(o_X) = 0$. -/
def deltaEvalRange (X : PointedMetricSpace) : PointedMetricSpace :=
  PointedMetricSpace.of (Set.range (deltaEvalCont X))
    ⟨0, X.basepoint, (deltaEvalCont X).apply_basepoint⟩

/-- Canonical surjection $\delta_X : X \to \delta_X(X)$ as an isometric pointed Lipschitz map. -/
def deltaEvalMap (X : PointedMetricSpace) : LipMap X (deltaEvalRange X) where
  toFun x := ⟨deltaEvalCont X x, x, rfl⟩
  lipschitz := ⟨1, LipschitzWith.of_dist_le_mul fun x' x'' ↦ by
    change dist (deltaEvalCont X x') (deltaEvalCont X x'') ≤ 1 * dist x' x''
    rw [one_mul, dist_eq_norm, norm_deltaEvalCont_sub]⟩
  map_basepoint := Subtype.ext (deltaEvalCont X).apply_basepoint

theorem dist_deltaEvalMap (X : PointedMetricSpace) (x' x'' : X) :
    dist (deltaEvalMap X x') (deltaEvalMap X x'') = dist x' x'' := by
  change dist (deltaEvalCont X x') (deltaEvalCont X x'') = dist x' x''
  rw [dist_eq_norm, norm_deltaEvalCont_sub]

/-- Single-step $L^{p/(1-\theta)}(\mu)$-interpolative gauge on `X`:
$\bigl(\int_{B_{X^\#}} (|f x' - f x''|^{1-\theta} d_X(x', x'')^\theta)^{p/(1-\theta)}
\, d\mu(f)\bigr)^{(1-\theta)/p}$. -/
def lipDomStepGauge (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x' x'' : X) : ℝ :=
  (∫ f : LipUnitBall X, (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) ∂μ) ^
    ((1 - θ) / p)

theorem lipDomStepGauge_nonneg (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x' x'' : X) : 0 ≤ lipDomStepGauge X p θ μ x' x'' := by
  dsimp [lipDomStepGauge]
  exact Real.rpow_nonneg (integral_nonneg fun (_ : LipUnitBall X) ↦ by positivity) _

theorem lipDomStepGauge_comm (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x' x'' : X) :
    lipDomStepGauge X p θ μ x' x'' = lipDomStepGauge X p θ μ x'' x' := by
  dsimp [lipDomStepGauge]
  simp only [abs_sub_comm, dist_comm (α := X)]

theorem lipDomStepGauge_le_dist (X : PointedMetricSpace) {p θ : ℝ} (hp : 0 < p)
    (hθ1 : θ < 1) (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] (x' x'' : X) :
    lipDomStepGauge X p θ μ x' x'' ≤ dist x' x'' := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; have hq : 0 < p / (1 - θ) := div_pos hp h1θ
  have hcont : Continuous fun f : LipUnitBall X ↦
      (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) :=
    ((LipUnitBall.evalDiffRpow x' x'' h1θ.le).continuous.mul continuous_const).rpow_const
      fun _ ↦ Or.inr hq.le
  have hint : Integrable (fun f : LipUnitBall X ↦
      (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ))) μ :=
    Integrable.of_bound hcont.aestronglyMeasurable ‖(⟨_, hcont⟩ : C(LipUnitBall X, ℝ))‖
      (ae_of_all _ (⟨_, hcont⟩ : C(LipUnitBall X, ℝ)).norm_coe_le_norm)
  have hle_pt (f : LipUnitBall X) :
      (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) ≤
        dist x' x'' ^ (p / (1 - θ)) := by
    refine Real.rpow_le_rpow (by positivity) ?_ hq.le
    calc |f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ
        ≤ dist x' x'' ^ (1 - θ) * dist x' x'' ^ θ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) (f.abs_sub_le_dist x' x'') h1θ.le)
            (Real.rpow_nonneg dist_nonneg _)
      _ = dist x' x'' := by
          by_cases hd : dist x' x'' = 0
          · rw [hd, Real.zero_rpow h1θ.ne', zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hd)), sub_add_cancel,
              Real.rpow_one]
  have hint_le : ∫ f : LipUnitBall X,
        (|f x' - f x''| ^ (1 - θ) * dist x' x'' ^ θ) ^ (p / (1 - θ)) ∂μ ≤
      dist x' x'' ^ (p / (1 - θ)) :=
    (integral_mono hint (integrable_const _) hle_pt).trans_eq (by simp)
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le
    (div_pos h1θ hp).le).trans_eq ?_
  rw [← Real.rpow_mul dist_nonneg, show (p / (1 - θ)) * ((1 - θ) / p) = 1 by field_simp,
    Real.rpow_one]

/-- Length of a finite chain along `lipDomStepGauge` on `X`. -/
def lipDomChainSum (X : PointedMetricSpace) (p θ : ℝ) (μ : Measure (LipUnitBall X)) :
    List X → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => lipDomStepGauge X p θ μ x y + lipDomChainSum X p θ μ (y :: xs)

lemma lipDomChainSum_nonneg (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (l : List X) : 0 ≤ lipDomChainSum X p θ μ l :=
  match l with
  | [] | [_] => le_rfl
  | x :: y :: xs =>
    add_nonneg (lipDomStepGauge_nonneg X p θ μ x y) (lipDomChainSum_nonneg X p θ μ (y :: xs))

private lemma lipDomChainSum_append (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (l₁ l₂ : List X) (x : X) :
    lipDomChainSum X p θ μ (l₁ ++ [x] ++ l₂) =
      lipDomChainSum X p θ μ (l₁ ++ [x]) + lipDomChainSum X p θ μ (x :: l₂) := by
  induction l₁ with
  | nil => simp [lipDomChainSum]
  | cons a l₁ ih =>
    cases l₁ with
    | nil => simp [lipDomChainSum]
    | cons b l₁' => simpa [lipDomChainSum, List.cons_append, add_assoc] using ih

private lemma lipDomChainSum_reverse (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (l : List X) :
    lipDomChainSum X p θ μ l.reverse = lipDomChainSum X p θ μ l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l' =>
      calc lipDomChainSum X p θ μ (a :: b :: l').reverse
          = lipDomChainSum X p θ μ ((l'.reverse ++ [b]) ++ [a]) := by simp
        _ = lipDomChainSum X p θ μ (b :: l').reverse + lipDomStepGauge X p θ μ b a := by
            simpa [lipDomChainSum] using lipDomChainSum_append X p θ μ l'.reverse [a] b
        _ = lipDomChainSum X p θ μ (a :: b :: l') := by
            rw [ih, lipDomStepGauge_comm]; simp [lipDomChainSum, add_comm]

private lemma dist_le_lipDomChainSum {X Y : PointedMetricSpace} (T : LipMap X Y) {p θ C : ℝ}
    (μ : Measure (LipUnitBall X))
    (hdom : ∀ x' x'' : X, dist (T x') (T x'') ≤ C * lipDomStepGauge X p θ μ x' x'')
    (l : List X) (a b : X) (ha : l.head? = some a) (hb : l.getLast? = some b) :
    dist (T a) (T b) ≤ C * lipDomChainSum X p θ μ l := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst ha; subst hb; simp [lipDomChainSum]
    | cons y ys =>
      simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
      calc dist (T x) (T b) ≤ dist (T x) (T y) + dist (T y) (T b) := dist_triangle _ _ _
        _ ≤ C * lipDomStepGauge X p θ μ x y + C * lipDomChainSum X p θ μ (y :: ys) :=
            add_le_add (hdom x y) (ih y rfl (by simpa using hb))
        _ = C * lipDomChainSum X p θ μ (x :: y :: ys) := by simp [lipDomChainSum, mul_add]

/-- Chain pseudometric induced by `lipDomStepGauge X p θ μ` on `X`, giving the largest
pseudometric dominated by `lipDomStepGauge X p θ μ`. -/
def lipDomChainDist (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x y : X) : ℝ :=
  sInf {v : ℝ | ∃ l : List X,
    l.head? = some x ∧ l.getLast? = some y ∧ v = lipDomChainSum X p θ μ l}

private lemma lipDomChainSet_nonempty (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x y : X) :
    {v : ℝ | ∃ l : List X,
      l.head? = some x ∧ l.getLast? = some y ∧ v = lipDomChainSum X p θ μ l}.Nonempty :=
  ⟨_, [x, y], rfl, rfl, rfl⟩

private lemma lipDomChainSet_bddBelow (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x y : X) :
    BddBelow {v : ℝ | ∃ l : List X,
      l.head? = some x ∧ l.getLast? = some y ∧ v = lipDomChainSum X p θ μ l} :=
  ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ lipDomChainSum_nonneg X p θ μ _⟩

theorem lipDomChainDist_nonneg (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x y : X) : 0 ≤ lipDomChainDist X p θ μ x y :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ lipDomChainSum_nonneg X p θ μ _

theorem lipDomChainDist_le_step (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x y : X) :
    lipDomChainDist X p θ μ x y ≤ lipDomStepGauge X p θ μ x y :=
  (csInf_le (lipDomChainSet_bddBelow X p θ μ x y) ⟨[x, y], rfl, rfl, rfl⟩).trans_eq
    (by simp [lipDomChainSum])

theorem lipDomChainDist_self (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x : X) : lipDomChainDist X p θ μ x x = 0 :=
  le_antisymm
    ((csInf_le (lipDomChainSet_bddBelow X p θ μ x x) ⟨[x], rfl, rfl, rfl⟩).trans_eq
      (by simp [lipDomChainSum]))
    (lipDomChainDist_nonneg X p θ μ x x)

theorem lipDomChainDist_comm (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x y : X) :
    lipDomChainDist X p θ μ x y = lipDomChainDist X p θ μ y x := by
  have hsym (a b : X) : lipDomChainDist X p θ μ a b ≤ lipDomChainDist X p θ μ b a := by
    refine le_csInf (lipDomChainSet_nonempty X p θ μ b a) ?_
    rintro _ ⟨l, hl0, hln, rfl⟩
    exact (csInf_le (lipDomChainSet_bddBelow X p θ μ a b)
      ⟨l.reverse, by rw [List.head?_reverse]; exact hln,
        by rw [List.getLast?_reverse]; exact hl0, rfl⟩).trans_eq
      (lipDomChainSum_reverse X p θ μ l)
  exact le_antisymm (hsym x y) (hsym y x)

private lemma getLast?_append_cons {α : Type*} :
    ∀ (xs : List α) (b : α) (ys : List α), (xs ++ (b :: ys)).getLast? = (b :: ys).getLast?
  | [], _, _ | [_], _, _ => rfl
  | _ :: c :: xs, b, ys => getLast?_append_cons (c :: xs) b ys

theorem lipDomChainDist_triangle (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) (x y z : X) :
    lipDomChainDist X p θ μ x z ≤ lipDomChainDist X p θ μ x y + lipDomChainDist X p θ μ y z := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨v₁, ⟨l₁, h1h, h1l, rfl⟩, hv₁⟩ :=
    exists_lt_of_csInf_lt (lipDomChainSet_nonempty X p θ μ x y)
      (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨v₂, ⟨l₂, h2h, h2l, rfl⟩, hv₂⟩ :=
    exists_lt_of_csInf_lt (lipDomChainSet_nonempty X p θ μ y z)
      (lt_add_of_pos_right _ (half_pos hε))
  cases l₁ using List.reverseRecOn with
  | nil => simp at h1l
  | append_singleton m₁ y' =>
    have hy' : y' = y := by
      have hne : m₁ ++ [y'] ≠ [] := by simp
      have hlast := List.getLast?_eq_some_getLast hne
      rw [h1l, List.getLast_concat] at hlast; exact Option.some.inj hlast.symm
    cases l₂ with
    | nil => simp at h2h
    | cons y'' m₂ =>
      simp only [List.head?_cons, Option.some.injEq] at h2h
      have hy'' : y' = y'' := hy'.trans h2h.symm
      subst hy''
      let l := m₁ ++ [y'] ++ m₂
      have hlh : l.head? = some x := by cases m₁ <;> simpa [l] using h1h
      have hll : l.getLast? = some z := by
        cases m₂ with
        | nil => simpa [l] using h2l
        | cons b m₂' =>
          dsimp [l]; rw [getLast?_append_cons (m₁ ++ [y']) b m₂']; simpa using h2l
      calc lipDomChainDist X p θ μ x z ≤ lipDomChainSum X p θ μ l :=
            csInf_le (lipDomChainSet_bddBelow X p θ μ x z) ⟨l, hlh, hll, rfl⟩
        _ = lipDomChainSum X p θ μ (m₁ ++ [y']) + lipDomChainSum X p θ μ (y' :: m₂) :=
            lipDomChainSum_append X p θ μ m₁ m₂ y'
        _ < (lipDomChainDist X p θ μ x y + ε / 2) + (lipDomChainDist X p θ μ y z + ε / 2) := by
            rw [← hy'] at hv₁ hv₂ ⊢; exact add_lt_add hv₁ hv₂
        _ = lipDomChainDist X p θ μ x y + lipDomChainDist X p θ μ y z + ε := by ring

/-- Auxiliary carrier type for `deltaEvalRange X` equipped with the chain pseudometric
`lipDomChainDist X p θ μ`. -/
def lipDomPreSpace (X : PointedMetricSpace) (_p _θ : ℝ) (_μ : Measure (LipUnitBall X)) : Type :=
  deltaEvalRange X

/-- Canonical bijection between `X` and its isometric image `deltaEvalRange X`. -/
def lipDomPreSpaceEquiv (X : PointedMetricSpace) : X ≃ deltaEvalRange X where
  toFun := deltaEvalMap X
  invFun y := y.2.choose
  left_inv x := by
    have hx : deltaEvalCont X ((deltaEvalMap X x).2.choose) = deltaEvalCont X x :=
      (deltaEvalMap X x).2.choose_spec
    exact dist_eq_zero.1 (by rw [← norm_deltaEvalCont_sub, hx, sub_self, norm_zero])
  right_inv y := Subtype.ext y.2.choose_spec

/-- Chain pseudometric structure on `lipDomPreSpace X p θ μ` transported via
`lipDomPreSpaceEquiv X`. -/
@[instance_reducible]
def lipDomPrePseudoMetric (X : PointedMetricSpace) (p θ : ℝ)
    (μ : Measure (LipUnitBall X)) : PseudoMetricSpace (lipDomPreSpace X p θ μ) where
  dist y₁ y₂ := lipDomChainDist X p θ μ
    ((lipDomPreSpaceEquiv X).symm y₁) ((lipDomPreSpaceEquiv X).symm y₂)
  dist_self _ := lipDomChainDist_self X p θ μ _
  dist_comm _ _ := lipDomChainDist_comm X p θ μ _ _
  dist_triangle _ _ _ := lipDomChainDist_triangle X p θ μ _ _ _

/-- The Achour–Rueda–Yahi intermediate metric space $X_{p,\theta}^\mu$, constructed as the
metric separation quotient of $\delta_X(X)$ under the chain pseudometric induced by
$L^{p/(1-\theta)}(\mu)$-interpolation. -/
def lipDomSpace (X : PointedMetricSpace) (p θ : ℝ) (μ : Measure (LipUnitBall X)) :
    PointedMetricSpace :=
  @PointedMetricSpace.of
    (@SeparationQuotient (lipDomPreSpace X p θ μ)
      (lipDomPrePseudoMetric X p θ μ).toUniformSpace.toTopologicalSpace)
    (@SeparationQuotient.instMetricSpace _ (lipDomPrePseudoMetric X p θ μ))
    (@SeparationQuotient.mk _ (lipDomPrePseudoMetric X p θ μ).toUniformSpace.toTopologicalSpace
      (deltaEvalMap X X.basepoint))

/-- Canonical map $\phi \circ i : \delta_X(X) \to X_{p,\theta}^\mu$, which is $1$-Lipschitz for
`0 < p`, `θ < 1`, and a probability measure `μ`. -/
def lipDomQuotientMap (X : PointedMetricSpace) {p θ : ℝ} (hp : 0 < p)
    (hθ1 : θ < 1) (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] :
    LipMap (deltaEvalRange X) (lipDomSpace X p θ μ) where
  toFun y := @SeparationQuotient.mk (lipDomPreSpace X p θ μ)
    (lipDomPrePseudoMetric X p θ μ).toUniformSpace.toTopologicalSpace y
  lipschitz := ⟨1, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul]
    let ps := lipDomPrePseudoMetric X p θ μ
    let x₁ := (lipDomPreSpaceEquiv X).symm y₁; let x₂ := (lipDomPreSpaceEquiv X).symm y₂
    have hy₁ : deltaEvalMap X x₁ = y₁ := (lipDomPreSpaceEquiv X).apply_symm_apply y₁
    have hy₂ : deltaEvalMap X x₂ = y₂ := (lipDomPreSpaceEquiv X).apply_symm_apply y₂
    have hdist_eq : dist y₁ y₂ = dist x₁ x₂ := by rw [← dist_deltaEvalMap X x₁ x₂, hy₁, hy₂]
    have hmk : @dist (lipDomSpace X p θ μ) (lipDomSpace X p θ μ).metricSpace.toDist
        (@SeparationQuotient.mk (lipDomPreSpace X p θ μ) ps.toUniformSpace.toTopologicalSpace y₁)
        (@SeparationQuotient.mk (lipDomPreSpace X p θ μ) ps.toUniformSpace.toTopologicalSpace y₂) =
        lipDomChainDist X p θ μ x₁ x₂ := rfl
    rw [hmk, hdist_eq]
    exact (lipDomChainDist_le_step X p θ μ x₁ x₂).trans
      (lipDomStepGauge_le_dist X hp hθ1 μ x₁ x₂)⟩
  map_basepoint := by
    have hb : (deltaEvalRange X).basepoint = deltaEvalMap X X.basepoint :=
      Subtype.ext (deltaEvalCont X).apply_basepoint.symm
    change @SeparationQuotient.mk (lipDomPreSpace X p θ μ)
      (lipDomPrePseudoMetric X p θ μ).toUniformSpace.toTopologicalSpace
      (deltaEvalRange X).basepoint = _
    rw [hb]; rfl

theorem dist_lipDomQuotientMap_deltaEvalMap (X : PointedMetricSpace) {p θ : ℝ} (hp : 0 < p)
    (hθ1 : θ < 1) (μ : Measure (LipUnitBall X)) [IsProbabilityMeasure μ] (x₁ x₂ : X) :
    dist ((lipDomQuotientMap X hp hθ1 μ).comp (deltaEvalMap X) x₁)
      ((lipDomQuotientMap X hp hθ1 μ).comp (deltaEvalMap X) x₂) =
      lipDomChainDist X p θ μ x₁ x₂ := by
  have h1 : (lipDomPreSpaceEquiv X).symm (deltaEvalMap X x₁) = x₁ :=
    (lipDomPreSpaceEquiv X).left_inv x₁
  have h2 : (lipDomPreSpaceEquiv X).symm (deltaEvalMap X x₂) = x₂ :=
    (lipDomPreSpaceEquiv X).left_inv x₂
  have hmk : dist ((lipDomQuotientMap X hp hθ1 μ).comp (deltaEvalMap X) x₁)
      ((lipDomQuotientMap X hp hθ1 μ).comp (deltaEvalMap X) x₂) =
      lipDomChainDist X p θ μ
        ((lipDomPreSpaceEquiv X).symm (deltaEvalMap X x₁))
        ((lipDomPreSpaceEquiv X).symm (deltaEvalMap X x₂)) := rfl
  rw [hmk, h1, h2]

/-- If `T : LipMap X Y` satisfies `dist (T x') (T x'') ≤ C * lipDomStepGauge X p θ μ x' x''`,
then `T` factors through `X_{p,\theta}^\mu` via a `LipMap` `v` with `v.lipConst ≤ C`. -/
theorem exists_lipDomFactor_of_stepGauge {X Y : PointedMetricSpace} (T : LipMap X Y) {p θ C : ℝ}
    (hp : 0 < p) (hθ1 : θ < 1) (hC : 0 ≤ C) (μ : Measure (LipUnitBall X))
    [IsProbabilityMeasure μ]
    (hdom : ∀ x' x'' : X, dist (T x') (T x'') ≤ C * lipDomStepGauge X p θ μ x' x'') :
    ∃ v : LipMap (lipDomSpace X p θ μ) Y,
      v.lipConst ≤ C ∧ T = v.comp ((lipDomQuotientMap X hp hθ1 μ).comp (deltaEvalMap X)) := by
  let ps := lipDomPrePseudoMetric X p θ μ
  let ts := ps.toUniformSpace.toTopologicalSpace
  have hchain (x₁ x₂ : X) : dist (T x₁) (T x₂) ≤ C * lipDomChainDist X p θ μ x₁ x₂ := by
    rcases hC.eq_or_lt with rfl | hC_pos
    · simpa using hdom x₁ x₂
    · rw [← div_le_iff₀' hC_pos]
      refine le_csInf (lipDomChainSet_nonempty X p θ μ x₁ x₂) ?_
      rintro _ ⟨l, hlh, hll, rfl⟩
      exact (div_le_iff₀' hC_pos).2 (dist_le_lipDomChainSum T μ hdom l x₁ x₂ hlh hll)
  let f₀ : lipDomPreSpace X p θ μ → Y := fun y ↦ T ((lipDomPreSpaceEquiv X).symm y)
  have hf₀_insep : ∀ y₁ y₂ : lipDomPreSpace X p θ μ,
      @Inseparable (lipDomPreSpace X p θ μ) ts y₁ y₂ → f₀ y₁ = f₀ y₂ := by
    intro y₁ y₂ hy
    have hd0 : @dist (lipDomPreSpace X p θ μ) ps.toDist y₁ y₂ = 0 :=
      (@Metric.inseparable_iff (lipDomPreSpace X p θ μ) ps y₁ y₂).1 hy
    have h := hchain ((lipDomPreSpaceEquiv X).symm y₁) ((lipDomPreSpaceEquiv X).symm y₂)
    have hd_eq : lipDomChainDist X p θ μ
        ((lipDomPreSpaceEquiv X).symm y₁) ((lipDomPreSpaceEquiv X).symm y₂) =
        @dist (lipDomPreSpace X p θ μ) ps.toDist y₁ y₂ := rfl
    rw [hd_eq, hd0, mul_zero] at h
    exact dist_le_zero.1 h
  let vfun : @SeparationQuotient (lipDomPreSpace X p θ μ) ts → Y :=
    fun q ↦ @SeparationQuotient.lift (lipDomPreSpace X p θ μ) Y ts f₀ hf₀_insep q
  have hv_dist (q₁ q₂ : lipDomSpace X p θ μ) : dist (vfun q₁) (vfun q₂) ≤ C * dist q₁ q₂ := by
    obtain ⟨y₁, rfl⟩ := @SeparationQuotient.surjective_mk (lipDomPreSpace X p θ μ) ts q₁
    obtain ⟨y₂, rfl⟩ := @SeparationQuotient.surjective_mk (lipDomPreSpace X p θ μ) ts q₂
    have hv1 : vfun (@SeparationQuotient.mk (lipDomPreSpace X p θ μ) ts y₁) = f₀ y₁ :=
      @SeparationQuotient.lift_mk (lipDomPreSpace X p θ μ) Y ts f₀ hf₀_insep y₁
    have hv2 : vfun (@SeparationQuotient.mk (lipDomPreSpace X p θ μ) ts y₂) = f₀ y₂ :=
      @SeparationQuotient.lift_mk (lipDomPreSpace X p θ μ) Y ts f₀ hf₀_insep y₂
    have hqd : @dist (lipDomSpace X p θ μ) (lipDomSpace X p θ μ).metricSpace.toDist
        (@SeparationQuotient.mk (lipDomPreSpace X p θ μ) ts y₁)
        (@SeparationQuotient.mk (lipDomPreSpace X p θ μ) ts y₂) =
        lipDomChainDist X p θ μ
          ((lipDomPreSpaceEquiv X).symm y₁) ((lipDomPreSpaceEquiv X).symm y₂) := rfl
    rw [hv1, hv2, hqd]; exact hchain _ _
  let v : LipMap (lipDomSpace X p θ μ) Y :=
    { toFun := vfun
      lipschitz := ⟨⟨C, hC⟩, LipschitzWith.of_dist_le_mul hv_dist⟩
      map_basepoint := by
        have hbase : vfun (lipDomSpace X p θ μ).basepoint = f₀ (deltaEvalMap X X.basepoint) :=
          @SeparationQuotient.lift_mk (lipDomPreSpace X p θ μ) Y ts f₀ hf₀_insep
            (deltaEvalMap X X.basepoint)
        rw [hbase]
        change T ((lipDomPreSpaceEquiv X).symm ((lipDomPreSpaceEquiv X) X.basepoint)) = Y.basepoint
        rw [(lipDomPreSpaceEquiv X).symm_apply_apply X.basepoint, T.apply_basepoint] }
  refine ⟨v, (v.lipConst_le_iff hC).2 hv_dist, ?_⟩
  ext x
  have hx : v ((lipDomQuotientMap X hp hθ1 μ).comp (deltaEvalMap X) x) = f₀ (deltaEvalMap X x) :=
    @SeparationQuotient.lift_mk (lipDomPreSpace X p θ μ) Y ts f₀ hf₀_insep (deltaEvalMap X x)
  change T x = v ((lipDomQuotientMap X hp hθ1 μ).comp (deltaEvalMap X) x)
  rw [hx]
  change T x = T ((lipDomPreSpaceEquiv X).symm ((lipDomPreSpaceEquiv X) x))
  rw [(lipDomPreSpaceEquiv X).symm_apply_apply x]

/-- Condition `(iii)` of the Achour–Rueda–Yahi characterization: finite nonnegative-weight
$(p, \theta)$-summing inequality with constant `C`. -/
def IsLipDomCondIII (p θ C : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (x' x'' : Fin m → X) (a : Fin m → ℝ), (∀ j, 0 ≤ a j) →
    (∑ j : Fin m, a j * dist (T (x' j)) (T (x'' j)) ^ (p / (1 - θ))) ^ ((1 - θ) / p) ≤
      C * sSup {v : ℝ | ∃ f : LipUnitBall X,
        v = (∑ j : Fin m, a j * (|f (x' j) - f (x'' j)| ^ (1 - θ) *
          dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p)}

private lemma lipDeltaNorm_eq_sSup_mul {p θ : ℝ} (hp : 0 < p) (hθ1 : θ < 1)
    {X : PointedMetricSpace} {m : ℕ} (lam a : Fin m → ℝ) (x' x'' : Fin m → X)
    (ha : ∀ j, |lam j| ^ (p / (1 - θ)) = a j) :
    lipDeltaNorm p θ lam x' x'' =
      sSup {v : ℝ | ∃ f : LipUnitBall X,
        v = (∑ j : Fin m, a j * (|f (x' j) - f (x'' j)| ^ (1 - θ) *
          dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p)} := by
  have hterm (f : LipUnitBall X) :
      (∑ j : Fin m, a j * (|f (x' j) - f (x'' j)| ^ (1 - θ) *
          dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) =
      (∑ j : Fin m, (|lam j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
          dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^ ((1 - θ) / p) := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, Real.mul_rpow (abs_nonneg _) (by positivity), ha j]
  refine le_antisymm ?_ ?_
  · rw [lipDeltaNorm_le_iff hp.le hθ1.le]; intro f
    have hb : BddAbove {v : ℝ | ∃ f : LipUnitBall X, v = (∑ j : Fin m, a j *
        (|f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ (p / (1 - θ))) ^
        ((1 - θ) / p)} := ⟨lipDeltaNorm p θ lam x' x'', fun _ ⟨g, hg⟩ ↦
      hg ▸ (hterm g).le.trans (le_lipDeltaNorm hp.le hθ1.le lam x' x'' g)⟩
    exact (hterm f).symm.le.trans (le_csSup hb ⟨f, rfl⟩)
  · refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨f, rfl⟩; exact (hterm f).le.trans (le_lipDeltaNorm hp.le hθ1.le lam x' x'' f)

/-- Equivalence between `IsLipPSThetaSummingWith p p θ C T` and `IsLipDomCondIII p θ C T` for
`0 < p`, `θ < 1`. -/
theorem isLipPThetaSummingWith_iff_condIII {p θ C : ℝ} (hp : 0 < p) (hθ1 : θ < 1)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    IsLipPSThetaSummingWith p p θ C T ↔ IsLipDomCondIII p θ C T := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; have hq : 0 < p / (1 - θ) := div_pos hp h1θ
  rw [isLipPThetaSummingWith_iff_nonneg p θ C hp.le hθ1.le]
  constructor
  · rintro ⟨hC, h⟩; refine ⟨hC, fun m x' x'' a ha ↦ ?_⟩
    let lam : Fin m → ℝ := fun j ↦ a j ^ ((1 - θ) / p)
    have hlam_nonneg (j : Fin m) : 0 ≤ lam j := Real.rpow_nonneg (ha j) _
    have hlam_pow (j : Fin m) : |lam j| ^ (p / (1 - θ)) = a j := by
      rw [abs_of_nonneg (hlam_nonneg j), ← Real.rpow_mul (ha j),
        show ((1 - θ) / p) * (p / (1 - θ)) = 1 by field_simp, Real.rpow_one]
    have h1 := h m lam hlam_nonneg x' x''
    have hL : lipLpNorm (p / (1 - θ)) lam (T ∘ x') (T ∘ x'') =
        (∑ j : Fin m, a j * dist (T (x' j)) (T (x'' j)) ^ (p / (1 - θ))) ^ ((1 - θ) / p) := by
      rw [lipLpNorm_eq, one_div_div p (1 - θ)]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [hlam_pow j]
    rwa [hL, lipDeltaNorm_eq_sSup_mul hp hθ1 lam a x' x'' hlam_pow] at h1
  · rintro ⟨hC, h⟩; refine ⟨hC, fun m lam _ x' x'' ↦ ?_⟩
    let a : Fin m → ℝ := fun j ↦ |lam j| ^ (p / (1 - θ))
    have h1 := h m x' x'' a (fun j ↦ by positivity)
    have hL : lipLpNorm (p / (1 - θ)) lam (T ∘ x') (T ∘ x'') =
        (∑ j : Fin m, a j * dist (T (x' j)) (T (x'' j)) ^ (p / (1 - θ))) ^ ((1 - θ) / p) := by
      rw [lipLpNorm_eq, one_div_div p (1 - θ)]; rfl
    rwa [hL, lipDeltaNorm_eq_sSup_mul hp hθ1 lam a x' x'' (fun _ ↦ rfl)]

/-- **Theorem 4** (`main.tex:1310-1350`, Achour–Rueda–Yahi Theorem,
$1 \le p < \infty$, $0 \le \theta < 1$): four-way equivalence for `T : LipMap X Y` between
`(i)` Lipschitz $(p, \theta)$-summing membership, `(ii)` Pietsch integral domination on
`LipUnitBall X` by a regular Borel probability measure $\mu$, `(iii)` nonnegative-weight finite-sum
domination, and `(iv)` Lipschitz factorization through the canonical quotient space
$X_{p,\theta}^\mu$. -/
theorem lipPThetaSumming_tfae {p θ : ℝ} (hp : 1 ≤ p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    List.TFAE
      [ (lipPThetaSummingIdeal p θ (zero_lt_one.trans_le hp) hθ0 hθ1).mem T
      , ∃ (C : ℝ) (μ : Measure (LipUnitBall X)),
          0 ≤ C ∧ IsProbabilityMeasure μ ∧ μ.Regular ∧
            ∀ x' x'' : X, dist (T x') (T x'') ≤ C * lipDomStepGauge X p θ μ x' x''
      , ∃ C : ℝ, IsLipDomCondIII p θ C T
      , ∃ (μ : Measure (LipUnitBall X)) (hμ : IsProbabilityMeasure μ)
          (v : LipMap (lipDomSpace X p θ μ) Y),
          μ.Regular ∧
            T = v.comp ((@lipDomQuotientMap X p θ (zero_lt_one.trans_le hp) hθ1 μ hμ).comp
              (deltaEvalMap X)) ] := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  tfae_have 1 → 2 := fun hT ↦ by
    have hC := isLipPSThetaSummingWith_norm hT
    obtain ⟨μ, hμ, hreg, hdom⟩ := (lipPThetaSumming_le_iff_exists_measure hp hθ0 hθ1 hC.1 T).1 hC.2
    exact ⟨lipPSThetaSummingNorm p p θ T, μ, hC.1, hμ, hreg, hdom⟩
  tfae_have 2 → 4 := fun ⟨C, μ, hC, hμ, hreg, hdom⟩ ↦ by
    obtain ⟨v, -, hv_eq⟩ := exists_lipDomFactor_of_stepGauge T hp0 hθ1 hC μ hdom
    exact ⟨μ, hμ, v, hreg, hv_eq⟩
  tfae_have 4 → 2 := fun ⟨μ, hμ, v, hreg, hv_eq⟩ ↦ by
    refine ⟨v.lipConst, μ, v.lipConst_nonneg, hμ, hreg, fun x' x'' ↦ ?_⟩
    have h1 : dist (T x') (T x'') =
        dist (v ((lipDomQuotientMap X hp0 hθ1 μ).comp (deltaEvalMap X) x'))
          (v ((lipDomQuotientMap X hp0 hθ1 μ).comp (deltaEvalMap X) x'')) := by
      conv_lhs => rw [hv_eq]
      rfl
    rw [h1]
    calc dist (v ((lipDomQuotientMap X hp0 hθ1 μ).comp (deltaEvalMap X) x'))
          (v ((lipDomQuotientMap X hp0 hθ1 μ).comp (deltaEvalMap X) x''))
        ≤ v.lipConst * dist ((lipDomQuotientMap X hp0 hθ1 μ).comp (deltaEvalMap X) x')
            ((lipDomQuotientMap X hp0 hθ1 μ).comp (deltaEvalMap X) x'') :=
          v.dist_le_lipConst_mul_dist _ _
      _ = v.lipConst * lipDomChainDist X p θ μ x' x'' := by
          rw [dist_lipDomQuotientMap_deltaEvalMap]
      _ ≤ v.lipConst * lipDomStepGauge X p θ μ x' x'' :=
          mul_le_mul_of_nonneg_left (lipDomChainDist_le_step X p θ μ x' x'') v.lipConst_nonneg
  tfae_have 2 → 1 := fun ⟨C, μ, hC, hμ, hreg, hdom⟩ ↦
    ⟨C, hC, (lipPThetaSumming_le_iff_exists_measure hp hθ0 hθ1 hC T).2 ⟨μ, hμ, hreg, hdom⟩⟩
  tfae_have 1 ↔ 3 := by
    rw [lipPThetaSummingIdeal_mem, isLipPSThetaSumming_def]
    exact exists_congr fun C ↦ isLipPThetaSummingWith_iff_condIII hp0 hθ1 T
  tfae_finish

/-- Optimal constant equality for condition `(ii)` in Theorem 4 (`main.tex:1347-1348`). -/
theorem lipPThetaSummingNorm_eq_sInf_condII {p θ : ℝ} (hp : 1 ≤ p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    lipPSThetaSummingNorm p p θ T =
      sInf {C : ℝ | 0 ≤ C ∧ ∃ μ : Measure (LipUnitBall X),
        IsProbabilityMeasure μ ∧ μ.Regular ∧
          ∀ x' x'' : X, dist (T x') (T x'') ≤ C * lipDomStepGauge X p θ μ x' x''} := by
  change sInf {C : ℝ | IsLipPSThetaSummingWith p p θ C T} = _
  congr 1; ext C; constructor
  · rintro ⟨hC, hT⟩; exact ⟨hC, (lipPThetaSumming_le_iff_exists_measure hp hθ0 hθ1 hC T).1 hT⟩
  · rintro ⟨hC, μ, hμ, hreg, hdom⟩
    exact ⟨hC, (lipPThetaSumming_le_iff_exists_measure hp hθ0 hθ1 hC T).2 ⟨μ, hμ, hreg, hdom⟩⟩

/-- Optimal constant equality for condition `(iii)` in Theorem 4 (`main.tex:1347-1348`). -/
theorem lipPThetaSummingNorm_eq_sInf_condIII {p θ : ℝ} (hp : 1 ≤ p) (hθ1 : θ < 1)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    lipPSThetaSummingNorm p p θ T = sInf {C : ℝ | IsLipDomCondIII p θ C T} := by
  change sInf {C : ℝ | IsLipPSThetaSummingWith p p θ C T} = _
  congr 1; ext C; exact isLipPThetaSummingWith_iff_condIII (zero_lt_one.trans_le hp) hθ1 T

/-! ### 2. Basic example (2): Lipschitz `(s; q, θ)`-mixing maps -/

/-- Set of factorization values for `lipMixingSeqNorm` when `q ≠ s`. -/
@[expose]
def lipMixingValueSet (s q θ : ℝ) {Y : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (y' y'' : Fin m → Y) : Set ℝ :=
  let r := (1 / q - 1 / s)⁻¹
  {v : ℝ | ∃ (τ ρ : Fin m → ℝ), (∀ j, σ j = τ j * ρ j) ∧
    v = (∑ j : Fin m, |τ j| ^ (r / (1 - θ))) ^ ((1 - θ) / r) * lipDeltaNorm s θ ρ y' y''}

/-- Sequence norm $\mathfrak{m}_{(s; q)}^{L, \theta}(\sigma, y', y'')$ of Achour–Dahia–Saleh for
$0 < q \le s < \infty$ and $0 \le \theta < 1$, defined via factorizations
$\sigma_j = \tau_j \rho_j$ with $\tau \in \ell_{r/(1-\theta)}$ ($1/r = 1/q - 1/s$,
Section 4.2 Example (2), `main.tex:1358-1372`). -/
@[expose]
def lipMixingSeqNorm (s q θ : ℝ) {Y : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (y' y'' : Fin m → Y) : ℝ :=
  if q = s then lipDeltaNorm s θ σ y' y'' else sInf (lipMixingValueSet s q θ σ y' y'')

private lemma lipMixingValueSet_bddBelow (s q θ : ℝ) {Y : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (y' y'' : Fin m → Y) : BddBelow (lipMixingValueSet s q θ σ y' y'') := by
  refine ⟨0, ?_⟩
  rintro _ ⟨τ, ρ, -, rfl⟩
  exact mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
    (lipDeltaNorm_nonneg s θ ρ y' y'')

private lemma lipMixingValueSet_nonempty (s q θ : ℝ) {Y : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (y' y'' : Fin m → Y) : (lipMixingValueSet s q θ σ y' y'').Nonempty :=
  ⟨_, (fun _ ↦ 1), σ, (fun _ ↦ (one_mul _).symm), rfl⟩

private lemma csInf_lipMixingValueSet_le {s q θ : ℝ} {Y : PointedMetricSpace} {m : ℕ}
    {σ : Fin m → ℝ} {y' y'' : Fin m → Y} (τ ρ : Fin m → ℝ) (hfac : ∀ j, σ j = τ j * ρ j) :
    sInf (lipMixingValueSet s q θ σ y' y'') ≤
      (∑ j : Fin m, |τ j| ^ ((1 / q - 1 / s)⁻¹ / (1 - θ))) ^ ((1 - θ) / (1 / q - 1 / s)⁻¹) *
        lipDeltaNorm s θ ρ y' y'' :=
  csInf_le (lipMixingValueSet_bddBelow s q θ σ y' y'') ⟨τ, ρ, hfac, rfl⟩

theorem lipMixingSeqNorm_nonneg (s q θ : ℝ) {Y : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (y' y'' : Fin m → Y) : 0 ≤ lipMixingSeqNorm s q θ σ y' y'' := by
  by_cases hqs : q = s
  · simp [lipMixingSeqNorm, hqs, lipDeltaNorm_nonneg]
  · simp only [lipMixingSeqNorm, hqs, ↓reduceIte]
    exact Real.sInf_nonneg fun _ ⟨_, _, _, hv⟩ ↦
      hv ▸ mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
        (lipDeltaNorm_nonneg s θ _ y' y'')

/-- Precomposition with a pointed Lipschitz map `B : LipMap Y Y₀` multiplies
`lipMixingSeqNorm` by at most `B.lipConst`. -/
theorem lipMixingSeqNorm_comp_le {s q θ : ℝ} (hq : 0 < q) (hqs : q ≤ s) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {Y Y₀ : PointedMetricSpace} (B : LipMap Y Y₀) {m : ℕ}
    (σ : Fin m → ℝ) (y' y'' : Fin m → Y) :
    lipMixingSeqNorm s q θ σ (B ∘ y') (B ∘ y'') ≤
      B.lipConst * lipMixingSeqNorm s q θ σ y' y'' := by
  have hs : 0 < s := hq.trans_le hqs
  rcases hqs.eq_or_lt with rfl | hq_lt
  · simp only [lipMixingSeqNorm, ↓reduceIte]; exact lipDeltaNorm_comp_le hq hθ0 hθ1 B σ y' y''
  · simp only [lipMixingSeqNorm, hq_lt.ne, ↓reduceIte]
    set r := (1 / q - 1 / s)⁻¹
    rcases B.lipConst_nonneg.eq_or_lt with hB0 | hB_pos
    · have hB_eq : ∀ y : Y, B y = Y₀.basepoint := B.lipConst_eq_zero_iff.1 hB0.symm
      rw [← hB0, zero_mul]
      have hd0 : lipDeltaNorm s θ σ (B ∘ y') (B ∘ y'') = 0 := by
        refine le_antisymm ?_ (lipDeltaNorm_nonneg s θ _ _ _)
        rw [lipDeltaNorm_le_iff hs.le hθ1.le]; intro h
        have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
        simp [hB_eq, Real.zero_rpow h1θ.ne', Real.zero_rpow (div_pos hs h1θ).ne',
          Real.zero_rpow (div_pos h1θ hs).ne']
      exact (csInf_lipMixingValueSet_le (fun _ ↦ 1) σ (fun _ ↦ (one_mul _).symm)).trans_eq
        (by rw [hd0, mul_zero])
    · rw [← div_le_iff₀' hB_pos]
      refine le_csInf (lipMixingValueSet_nonempty s q θ σ y' y'') ?_
      rintro _ ⟨τ, ρ, hfac, rfl⟩
      rw [div_le_iff₀' hB_pos]
      have hτ : 0 ≤ (∑ j : Fin m, |τ j| ^ (r / (1 - θ))) ^ ((1 - θ) / r) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
      refine (csInf_lipMixingValueSet_le τ ρ hfac).trans ?_
      calc (∑ j : Fin m, |τ j| ^ (r / (1 - θ))) ^ ((1 - θ) / r) *
              lipDeltaNorm s θ ρ (B ∘ y') (B ∘ y'')
          ≤ (∑ j : Fin m, |τ j| ^ (r / (1 - θ))) ^ ((1 - θ) / r) *
              (B.lipConst * lipDeltaNorm s θ ρ y' y'') :=
              mul_le_mul_of_nonneg_left (lipDeltaNorm_comp_le hs hθ0 hθ1 B ρ y' y'') hτ
        _ = B.lipConst * ((∑ j : Fin m, |τ j| ^ (r / (1 - θ))) ^ ((1 - θ) / r) *
              lipDeltaNorm s θ ρ y' y'') := by ring

/-- Predicate expressing that `T : LipMap X Y` is Lipschitz `(s; q, θ)`-mixing with constant `C`:
$\mathfrak{m}_{(s; q)}^{L, \theta}(\sigma, T x', T x'') \le
C \cdot \delta_{q,\theta}^L(\sigma, x', x'')$ (Example (2), Eq. (34),
`main.tex:1358-1372`). -/
@[expose]
def IsLipMixingWith (s q θ C : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X),
    lipMixingSeqNorm s q θ σ (T ∘ x') (T ∘ x'') ≤ C * lipDeltaNorm q θ σ x' x''

/-- Membership predicate for the Lipschitz `(s; q, θ)`-mixing class
$\mathbf{M}_{(s; q)}^{L, \theta}(X, Y)$ (Example (2), Eq. (34),
`main.tex:1358-1372`). -/
@[expose]
def IsLipMixing (s q θ : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  ∃ C, IsLipMixingWith s q θ C T

/-- The Lipschitz `(s; q, θ)`-mixing norm $\mathbf{m}_{(s; q)}^{L, \theta}(T)$
(Example (2), `main.tex:1368-1371`). -/
@[expose]
def lipMixingNorm (s q θ : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : ℝ :=
  sInf {C : ℝ | IsLipMixingWith s q θ C T}

theorem lipMixingNorm_nonneg (s q θ : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    0 ≤ lipMixingNorm s q θ T :=
  Real.sInf_nonneg fun _ (hC : IsLipMixingWith s q θ _ T) ↦ hC.1

theorem isLipMixingWith_norm {s q θ : ℝ} {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : IsLipMixing s q θ T) :
    IsLipMixingWith s q θ (lipMixingNorm s q θ T) T := by
  refine ⟨lipMixingNorm_nonneg s q θ T, fun m σ x' x'' ↦ ?_⟩
  rcases (lipDeltaNorm_nonneg q θ σ x' x'').eq_or_lt with hw0 | hwpos
  · obtain ⟨_, hC₀⟩ := hT
    have hle := hC₀.2 m σ x' x''; rw [← hw0, mul_zero] at hle ⊢; exact hle
  · rw [← div_le_iff₀ hwpos]; exact le_csInf hT fun _ hC ↦ (div_le_iff₀ hwpos).2 (hC.2 m σ x' x'')

theorem lipMixingNorm_le_iff {s q θ C : ℝ} {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : IsLipMixing s q θ T) :
    lipMixingNorm s q θ T ≤ C ↔ IsLipMixingWith s q θ C T :=
  ⟨fun h ↦ let hw := isLipMixingWith_norm hT
    ⟨hw.1.trans h, fun m σ x' x'' ↦ (hw.2 m σ x' x'').trans
      (mul_le_mul_of_nonneg_right h (lipDeltaNorm_nonneg q θ σ x' x''))⟩,
   fun h ↦ csInf_le ⟨0, fun _ hC ↦ hC.1⟩ h⟩

lemma isLipMixingWith_rankOne {s q θ : ℝ} (hq : 0 < q) (hqs : q ≤ s) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    (g : LipDual X) (e : F) :
    IsLipMixingWith s q θ (‖g‖ * ‖e‖) (rankOne g e).toLipMap := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; have hs : 0 < s := hq.trans_le hqs
  refine ⟨mul_nonneg (norm_nonneg g) (norm_nonneg e), fun m σ x' x'' ↦ ?_⟩
  rcases hqs.eq_or_lt with rfl | hq_lt
  · simp only [lipMixingSeqNorm, ↓reduceIte]
    have hle : (rankOne g e).toLipMap.lipConst ≤ ‖g‖ * ‖e‖ := by
      simp [LipOp.toLipMap_lipConst, norm_rankOne]
    simpa [Function.comp_id] using
      (lipDeltaNorm_comp_le hq hθ0 hθ1 (rankOne g e).toLipMap σ x' x'').trans
        (mul_le_mul_of_nonneg_right hle (lipDeltaNorm_nonneg q θ σ x' x''))
  · simp only [lipMixingSeqNorm, hq_lt.ne, ↓reduceIte]
    rcases (mul_nonneg (norm_nonneg g) (norm_nonneg e)).eq_or_lt with hge0 | hge_pos
    · have hT0 : ∀ x : X, rankOne g e x = 0 := fun x ↦ by
        have h := ((rankOne g e).norm_le_iff le_rfl).1 (by rw [norm_rankOne, ← hge0])
        simpa using h x X.basepoint
      have hd0 : lipDeltaNorm s θ (fun _ ↦ 1) ((rankOne g e).toLipMap ∘ x')
          ((rankOne g e).toLipMap ∘ x'') = 0 := by
        refine le_antisymm ?_ (lipDeltaNorm_nonneg s θ _ _ _)
        rw [lipDeltaNorm_le_iff hs.le hθ1.le]; intro h
        have hsum0 : ∑ j : Fin m, (|(1 : ℝ)| *
            |h (rankOne g e (x' j)) - h (rankOne g e (x'' j))| ^ (1 - θ) *
            dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ) ^ (s / (1 - θ)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [hT0 (x' j), hT0 (x'' j), sub_self, abs_zero, Real.zero_rpow h1θ.ne', mul_zero,
              zero_mul, Real.zero_rpow (div_pos hs h1θ).ne']
        change (∑ j : Fin m, (|(1 : ℝ)| *
            |h (rankOne g e (x' j)) - h (rankOne g e (x'' j))| ^ (1 - θ) *
            dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ) ^ (s / (1 - θ))) ^
            ((1 - θ) / s) ≤ 0
        rw [hsum0, Real.zero_rpow (div_pos h1θ hs).ne']
      rw [← hge0, zero_mul]
      exact (csInf_lipMixingValueSet_le σ (fun _ ↦ 1) (fun _ ↦ (mul_one _).symm)).trans_eq
        (by rw [hd0, mul_zero])
    · have hg_pos : 0 < ‖g‖ := by
        by_contra! hle
        rw [le_antisymm hle (norm_nonneg g), zero_mul] at hge_pos; exact hge_pos.false
      have hf_le : ‖‖g‖⁻¹ • g‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg_pos), inv_mul_cancel₀ hg_pos.ne']
      let f : LipUnitBall X := LipUnitBall.ofLipDual (‖g‖⁻¹ • g) hf_le
      have hT_dist (j : Fin m) : dist (rankOne g e (x' j)) (rankOne g e (x'' j)) =
          (‖g‖ * ‖e‖) * |f (x' j) - f (x'' j)| := by
        rw [dist_eq_norm, rankOne_apply, rankOne_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have hg_eq : |g (x' j) - g (x'' j)| = ‖g‖ * |f (x' j) - f (x'' j)| := by
          simp only [f, LipUnitBall.ofLipDual_apply, LipOp.smul_apply, smul_eq_mul, ← mul_sub,
            abs_mul, abs_of_pos (inv_pos.2 hg_pos), ← mul_assoc, mul_inv_cancel₀ hg_pos.ne',
            one_mul]
        rw [hg_eq]; ring
      set r := (1 / q - 1 / s)⁻¹
      have hr_pos : 0 < r := inv_pos.2 (sub_pos.2 (one_div_lt_one_div_of_lt hq hq_lt))
      have hr_inv : 1 / r = 1 / q - 1 / s := by simp [r]
      have h_exps : q / r + q / s = 1 := by
        calc q / r + q / s = q * (1 / r + 1 / s) := by ring
          _ = q * (1 / q) := by rw [hr_inv]; ring
          _ = 1 := mul_one_div_cancel hq.ne'
      let w : Fin m → ℝ := fun j ↦
        |σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ
      have hw_nonneg (j : Fin m) : 0 ≤ w j := by positivity
      have hτ_pos (j : Fin m) (hwj : w j ≠ 0) : 0 < w j ^ (q / r) :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne (hw_nonneg j) (Ne.symm hwj)) _
      have h_sigma_if_w0 (j : Fin m) (hwj : w j = 0) :
          σ j = 0 ∨ dist (rankOne g e (x' j)) (rankOne g e (x'' j)) = 0 := by
        have h1 : |σ j| * (|f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) = 0 := by
          simpa [w, mul_assoc] using hwj
        rcases mul_eq_zero.1 h1 with hσa | hfd
        · exact Or.inl (abs_eq_zero.1 hσa)
        · right
          have hf0 : |f (x' j) - f (x'' j)| = 0 := by
            rcases mul_eq_zero.1 hfd with h1 | h2
            · by_contra hne'
              exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne'))
                (1 - θ)).ne' h1
            · have hd0 : dist (x' j) (x'' j) = 0 := by
                by_contra hne'
                rcases eq_or_ne θ 0 with rfl | _
                · simp at h2
                · exact (Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hne')) θ).ne' h2
              exact le_antisymm (hd0 ▸ f.abs_sub_le_dist (x' j) (x'' j)) (abs_nonneg _)
          rw [hT_dist j, hf0, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hW : 0 ≤ (∑ j : Fin m, w j ^ (q / (1 - θ))) ^ ((1 - θ) / r) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
      let ρ₀ : Fin m → ℝ := fun j ↦ if w j = 0 then 0 else σ j / w j ^ (q / r)
      have hS_bound : lipDeltaNorm s θ ρ₀
          ((rankOne g e).toLipMap ∘ x') ((rankOne g e).toLipMap ∘ x'') ≤
          (‖g‖ * ‖e‖) * (∑ j : Fin m, w j ^ (q / (1 - θ))) ^ ((1 - θ) / s) := by
        rw [lipDeltaNorm_le_iff hs.le hθ1.le]; intro h
        have hterm_h (j : Fin m) :
            (|ρ₀ j| * |h (rankOne g e (x' j)) - h (rankOne g e (x'' j))| ^ (1 - θ) *
              dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ) ^ (s / (1 - θ)) ≤
            (‖g‖ * ‖e‖) ^ (s / (1 - θ)) * w j ^ (q / (1 - θ)) := by
          by_cases hwj : w j = 0
          · simp [ρ₀, hwj, Real.zero_rpow (div_pos hs h1θ).ne', Real.zero_rpow (div_pos hq h1θ).ne']
          · have hw_pos : 0 < w j := lt_of_le_of_ne (hw_nonneg j) (Ne.symm hwj)
            have h_le_dist :
                |h (rankOne g e (x' j)) - h (rankOne g e (x'' j))| ^ (1 - θ) *
                  dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ ≤
                (‖g‖ * ‖e‖) * (|f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) := by
              calc |h (rankOne g e (x' j)) - h (rankOne g e (x'' j))| ^ (1 - θ) *
                      dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ
                  ≤ dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ (1 - θ) *
                      dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow (abs_nonneg _) (h.abs_sub_le_dist _ _) h1θ.le)
                      (Real.rpow_nonneg dist_nonneg _)
                _ = (‖g‖ * ‖e‖) * |f (x' j) - f (x'' j)| := by
                    by_cases hd0 : dist (rankOne g e (x' j)) (rankOne g e (x'' j)) = 0
                    · rw [hd0, Real.zero_rpow h1θ.ne', zero_mul]; linarith [hT_dist j]
                    · rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hd0)),
                        sub_add_cancel, Real.rpow_one, hT_dist j]
                _ ≤ (‖g‖ * ‖e‖) * (|f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) := by
                    refine mul_le_mul_of_nonneg_left ?_ hge_pos.le
                    by_cases hf0 : |f (x' j) - f (x'' j)| = 0
                    · rw [hf0, Real.zero_rpow h1θ.ne', zero_mul]
                    · have hf_pos := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hf0)
                      calc |f (x' j) - f (x'' j)|
                          = |f (x' j) - f (x'' j)| ^ (1 - θ) * |f (x' j) - f (x'' j)| ^ θ := by
                              rw [← Real.rpow_add hf_pos, sub_add_cancel, Real.rpow_one]
                        _ ≤ |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ :=
                            mul_le_mul_of_nonneg_left
                              (Real.rpow_le_rpow (abs_nonneg _) (f.abs_sub_le_dist _ _) hθ0)
                              (Real.rpow_nonneg (abs_nonneg _) _)
            have hbase : |σ j / w j ^ (q / r)| *
                (|h (rankOne g e (x' j)) - h (rankOne g e (x'' j))| ^ (1 - θ) *
                  dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ) ≤
                (‖g‖ * ‖e‖) * w j ^ (q / s) := by
              calc |σ j / w j ^ (q / r)| *
                      (|h (rankOne g e (x' j)) - h (rankOne g e (x'' j))| ^ (1 - θ) *
                        dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ)
                  ≤ (|σ j| / w j ^ (q / r)) *
                      ((‖g‖ * ‖e‖) * (|f (x' j) - f (x'' j)| ^ (1 - θ) *
                        dist (x' j) (x'' j) ^ θ)) := by
                    rw [abs_div, abs_of_pos (hτ_pos j hwj)]
                    exact mul_le_mul_of_nonneg_left h_le_dist (by positivity)
                _ = (‖g‖ * ‖e‖) * (w j / w j ^ (q / r)) := by dsimp [w]; ring
                _ = (‖g‖ * ‖e‖) * w j ^ (q / s) := by
                    congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg hw_pos.le]
                    conv_lhs => lhs; rw [← Real.rpow_one (w j)]
                    rw [← Real.rpow_add hw_pos]; congr 1; linarith [h_exps]
            simp only [ρ₀, hwj, ↓reduceIte, mul_assoc] at hbase ⊢
            refine (Real.rpow_le_rpow (by positivity) (by simpa [mul_assoc] using hbase)
              (div_pos hs h1θ).le).trans_eq ?_
            rw [← mul_assoc, Real.mul_rpow hge_pos.le (Real.rpow_nonneg hw_pos.le _),
              ← Real.rpow_mul hw_pos.le,
              show (q / s) * (s / (1 - θ)) = q / (1 - θ) by field_simp]
        refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.sum_le_sum fun j _ ↦ hterm_h j) (div_pos h1θ hs).le).trans_eq ?_
        rw [← Finset.mul_sum,
          Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
          ← Real.rpow_mul hge_pos.le,
          show (s / (1 - θ)) * ((1 - θ) / s) = 1 by field_simp, Real.rpow_one]
      let D := max ((‖g‖ * ‖e‖) * (∑ j : Fin m, w j ^ (q / (1 - θ))) ^ ((1 - θ) / s)) 1
      have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hS_le_D : lipDeltaNorm s θ ρ₀
          ((rankOne g e).toLipMap ∘ x') ((rankOne g e).toLipMap ∘ x'') ≤ D :=
        hS_bound.trans (le_max_left _ _)
      let S₀ := ∑ j : Fin m, w j ^ (q / (1 - θ))
      have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hlim : Tendsto (fun δ : ℝ ↦ (S₀ + (m : ℝ) * δ ^ (r / (1 - θ))) ^ ((1 - θ) / r))
          (𝓝[>] 0) (𝓝 (S₀ ^ ((1 - θ) / r))) := by
        have h0 :=
          (Real.continuous_rpow_const (div_pos hr_pos h1θ).le).continuousAt.tendsto (x := 0)
        rw [Real.zero_rpow (div_pos hr_pos h1θ).ne'] at h0
        have hadd : Tendsto (fun δ : ℝ ↦ S₀ + (m : ℝ) * δ ^ (r / (1 - θ))) (𝓝[>] 0) (𝓝 S₀) := by
          simpa using
            tendsto_const_nhds.add (tendsto_const_nhds.mul (h0.mono_left nhdsWithin_le_nhds))
        exact (Real.continuous_rpow_const (div_pos h1θ hr_pos).le).continuousAt.tendsto.comp hadd
      obtain ⟨δ₀, hδ₀, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (ε / D) (div_pos hε hD_pos)
      let δ := min δ₀ 1 / 2
      have hδ_pos : 0 < δ := by positivity
      have hδ_dist : dist δ 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        exact (half_lt_self (lt_min hδ₀ zero_lt_one)).trans_le (min_le_left δ₀ 1)
      have hS_lt := hδ_lt hδ_pos hδ_dist; rw [Real.dist_eq] at hS_lt
      have hS_upper : (S₀ + (m : ℝ) * δ ^ (r / (1 - θ))) ^ ((1 - θ) / r) <
          S₀ ^ ((1 - θ) / r) + ε / D := by
        linarith [le_abs_self ((S₀ + (m : ℝ) * δ ^ (r / (1 - θ))) ^ ((1 - θ) / r) -
          S₀ ^ ((1 - θ) / r))]
      let τδ : Fin m → ℝ := fun j ↦
        if w j = 0 then (if σ j = 0 then 0 else δ) else w j ^ (q / r)
      let ρδ : Fin m → ℝ := fun j ↦
        if w j = 0 then (if σ j = 0 then 0 else σ j / δ) else σ j / w j ^ (q / r)
      have hfacδ (j : Fin m) : σ j = τδ j * ρδ j := by
        by_cases hwj : w j = 0
        · by_cases hσj : σ j = 0 <;> simp [τδ, ρδ, hwj, hσj, mul_div_cancel₀ _ hδ_pos.ne']
        · simp [τδ, ρδ, hwj, mul_div_cancel₀ _ (hτ_pos j hwj).ne']
      have hρ_eq : lipDeltaNorm s θ ρδ ((rankOne g e).toLipMap ∘ x')
          ((rankOne g e).toLipMap ∘ x'') =
          lipDeltaNorm s θ ρ₀ ((rankOne g e).toLipMap ∘ x') ((rankOne g e).toLipMap ∘ x'') := by
        have hterm_eq (h : LipUnitBall F.toPointed) :
            (∑ j : Fin m, (|ρδ j| * |h ((rankOne g e).toLipMap (x' j)) -
              h ((rankOne g e).toLipMap (x'' j))| ^ (1 - θ) *
              dist ((rankOne g e).toLipMap (x' j))
                ((rankOne g e).toLipMap (x'' j)) ^ θ) ^ (s / (1 - θ))) ^ ((1 - θ) / s) =
            (∑ j : Fin m, (|ρ₀ j| * |h ((rankOne g e).toLipMap (x' j)) -
              h ((rankOne g e).toLipMap (x'' j))| ^ (1 - θ) *
              dist ((rankOne g e).toLipMap (x' j))
                ((rankOne g e).toLipMap (x'' j)) ^ θ) ^ (s / (1 - θ))) ^ ((1 - θ) / s) := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hwj : w j = 0
          · rcases h_sigma_if_w0 j hwj with hσ0 | hdist0
            · simp [ρδ, ρ₀, hwj, hσ0]
            · have hhd0 : |h (rankOne g e (x' j)) - h (rankOne g e (x'' j))| = 0 :=
                le_antisymm (hdist0 ▸ h.abs_sub_le_dist _ _) (abs_nonneg _)
              have hzero_term (c : ℝ) : (|c| * |h (rankOne g e (x' j)) -
                  h (rankOne g e (x'' j))| ^ (1 - θ) *
                  dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ θ) ^ (s / (1 - θ)) = 0 := by
                rw [hhd0, Real.zero_rpow h1θ.ne', mul_zero, zero_mul,
                  Real.zero_rpow (div_pos hs h1θ).ne']
              exact (hzero_term (ρδ j)).trans (hzero_term (ρ₀ j)).symm
          · simp [ρδ, ρ₀, hwj]
        refine le_antisymm ((lipDeltaNorm_le_iff hs.le hθ1.le _ _ _).2 fun h ↦
          (hterm_eq h).le.trans (le_lipDeltaNorm hs.le hθ1.le ρ₀ _ _ h))
          ((lipDeltaNorm_le_iff hs.le hθ1.le _ _ _).2 fun h ↦
            (hterm_eq h).symm.le.trans (le_lipDeltaNorm hs.le hθ1.le ρδ _ _ h))
      have hτ_sum : (∑ j : Fin m, |τδ j| ^ (r / (1 - θ))) ^ ((1 - θ) / r) ≤
          (S₀ + (m : ℝ) * δ ^ (r / (1 - θ))) ^ ((1 - θ) / r) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
          (div_pos h1θ hr_pos).le
        calc ∑ j : Fin m, |τδ j| ^ (r / (1 - θ))
            ≤ ∑ j : Fin m, (w j ^ (q / (1 - θ)) + δ ^ (r / (1 - θ))) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                by_cases hwj : w j = 0
                · by_cases hσj : σ j = 0
                  · simp [τδ, hwj, hσj, Real.zero_rpow (div_pos hr_pos h1θ).ne',
                      Real.zero_rpow (div_pos hq h1θ).ne', Real.rpow_nonneg hδ_pos.le]
                  · simp only [τδ, hwj, hσj, ↓reduceIte, abs_of_pos hδ_pos,
                      Real.zero_rpow (div_pos hq h1θ).ne', zero_add, le_refl]
                · simp only [τδ, hwj, ↓reduceIte, abs_of_pos (hτ_pos j hwj),
                    ← Real.rpow_mul (hw_nonneg j),
                    show (q / r) * (r / (1 - θ)) = q / (1 - θ) by field_simp]
                  exact le_add_of_nonneg_right (Real.rpow_nonneg hδ_pos.le _)
          _ = S₀ + (m : ℝ) * δ ^ (r / (1 - θ)) := by
                simp [S₀, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have h_prod : S₀ ^ ((1 - θ) / r) * ((‖g‖ * ‖e‖) * S₀ ^ ((1 - θ) / s)) =
          (‖g‖ * ‖e‖) * S₀ ^ ((1 - θ) / q) := by
        by_cases hS0 : S₀ = 0
        · simp [S₀, hS0, Real.zero_rpow (div_pos h1θ hr_pos).ne',
            Real.zero_rpow (div_pos h1θ hs).ne', Real.zero_rpow (div_pos h1θ hq).ne']
        · have hS0_pos := lt_of_le_of_ne hS₀_nonneg (Ne.symm hS0)
          rw [mul_left_comm, ← Real.rpow_add hS0_pos,
            show (1 - θ) / r + (1 - θ) / s = (1 - θ) * (1 / r + 1 / s) by ring, hr_inv]
          congr 2; ring
      calc sInf (lipMixingValueSet s q θ σ ((rankOne g e).toLipMap ∘ x')
              ((rankOne g e).toLipMap ∘ x''))
          ≤ (∑ j : Fin m, |τδ j| ^ (r / (1 - θ))) ^ ((1 - θ) / r) *
              lipDeltaNorm s θ ρδ ((rankOne g e).toLipMap ∘ x') ((rankOne g e).toLipMap ∘ x'') :=
            csInf_lipMixingValueSet_le τδ ρδ hfacδ
        _ ≤ (S₀ ^ ((1 - θ) / r) + ε / D) *
              lipDeltaNorm s θ ρ₀ ((rankOne g e).toLipMap ∘ x') ((rankOne g e).toLipMap ∘ x'') := by
            rw [hρ_eq]
            exact mul_le_mul_of_nonneg_right (hτ_sum.trans hS_upper.le)
              (lipDeltaNorm_nonneg _ _ _ _ _)
        _ ≤ S₀ ^ ((1 - θ) / r) * ((‖g‖ * ‖e‖) * S₀ ^ ((1 - θ) / s)) + (ε / D) * D := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hS_bound hW)
              (mul_le_mul_of_nonneg_left hS_le_D (by positivity))
        _ = (‖g‖ * ‖e‖) * S₀ ^ ((1 - θ) / q) + ε := by rw [h_prod, div_mul_cancel₀ _ hD_pos.ne']
        _ ≤ (‖g‖ * ‖e‖) * lipDeltaNorm q θ σ x' x'' + ε :=
            add_le_add (mul_le_mul_of_nonneg_left
              (le_lipDeltaNorm hq.le hθ1.le σ x' x'' f) hge_pos.le) le_rfl

lemma isLipMixingWith_comp {s q θ C : ℝ} (hq : 0 < q) (hqs : q ≤ s) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {X₀ X Y Y₀ : PointedMetricSpace} (B : LipMap Y Y₀) {T : LipMap X Y}
    (A : LipMap X₀ X) (hT : IsLipMixingWith s q θ C T) :
    IsLipMixingWith s q θ (B.lipConst * C * A.lipConst) (B.comp (T.comp A)) := by
  refine ⟨mul_nonneg (mul_nonneg B.lipConst_nonneg hT.1) A.lipConst_nonneg, fun m σ x' x'' ↦ ?_⟩
  calc lipMixingSeqNorm s q θ σ ((B.comp (T.comp A)) ∘ x') ((B.comp (T.comp A)) ∘ x'')
      ≤ B.lipConst * lipMixingSeqNorm s q θ σ (T ∘ (A ∘ x')) (T ∘ (A ∘ x'')) :=
        lipMixingSeqNorm_comp_le hq hqs hθ0 hθ1 B σ (T ∘ (A ∘ x')) (T ∘ (A ∘ x''))
    _ ≤ B.lipConst * (C * lipDeltaNorm q θ σ (A ∘ x') (A ∘ x'')) :=
        mul_le_mul_of_nonneg_left (hT.2 m σ (A ∘ x') (A ∘ x'')) B.lipConst_nonneg
    _ ≤ B.lipConst * (C * (A.lipConst * lipDeltaNorm q θ σ x' x'')) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (lipDeltaNorm_comp_le hq hθ0 hθ1 A σ x' x'') hT.1)
          B.lipConst_nonneg
    _ = B.lipConst * C * A.lipConst * lipDeltaNorm q θ σ x' x'' := by ring

/-- Proposition 26 (`main.tex:1373-1376`): the normed metric
nonlinear ideal $[\mathbf{M}_{(s; q)}^{L, \theta}, \mathbf{m}_{(s; q)}^{L, \theta}]$ of
Lipschitz $(s; q, \theta)$-mixing operators for $0 < q \le s$ and $0 \le \theta < 1$. -/
@[expose]
def lipMixingIdeal (s q θ : ℝ) (hq : 0 < q) (hqs : q ≤ s) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    NormedMetricNonlinearIdeal where
  memSet := {T | IsLipMixing s q θ T}
  rankOne_mem g e := ⟨‖g‖ * ‖e‖, isLipMixingWith_rankOne hq hqs hθ0 hθ1 g e⟩
  comp_mem {X₀ X Y Y₀} B {T} A hT := by
    obtain ⟨C, hC⟩ := hT; exact ⟨_, isLipMixingWith_comp hq hqs hθ0 hθ1 B A hC⟩
  mnorm T := lipMixingNorm s q θ T
  mnorm_nonneg _ := lipMixingNorm_nonneg s q θ _
  mnorm_comp_le {X₀ X Y Y₀} B {T} A hT :=
    (lipMixingNorm_le_iff
      ⟨_, isLipMixingWith_comp hq hqs hθ0 hθ1 B A (isLipMixingWith_norm hT)⟩).2
      (isLipMixingWith_comp hq hqs hθ0 hθ1 B A (isLipMixingWith_norm hT))

@[simp] theorem lipMixingIdeal_mem (s q θ : ℝ) (hq : 0 < q) (hqs : q ≤ s) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (lipMixingIdeal s q θ hq hqs hθ0 hθ1).mem T ↔ IsLipMixing s q θ T := by rfl

@[simp] theorem lipMixingIdeal_mnorm (s q θ : ℝ) (hq : 0 < q) (hqs : q ≤ s) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (lipMixingIdeal s q θ hq hqs hθ0 hθ1).mnorm T = lipMixingNorm s q θ T := rfl

/-! ### 3. Two-ideal metric interpolative procedure -/

/-- Remark 9 (`main.tex:1405-1416`): two-ideal metric interpolative
factor: $T : X \to Y$ is dominated with exponent $\theta$ by a constant $C \ge 0$ and maps
$S_1 \in \mathscr{A}^L(X, Z_1)$, $S_2 \in \mathscr{B}^L(X, Z_2)$ via
$d_Y(T x', T x'') \le C \cdot d_{Z_1}(S_1 x', S_1 x'')^{1-\theta}
d_{Z_2}(S_2 x', S_2 x'')^\theta$ for all $x', x'' \in X$. -/
@[expose]
def IsMetricTwoIdealInterpFactor (A B : MetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) (C : ℝ)
    (Z₁ Z₂ : PointedMetricSpace) (S₁ : LipMap X Z₁) (S₂ : LipMap X Z₂) : Prop :=
  0 ≤ C ∧ A.mem S₁ ∧ B.mem S₂ ∧ ∀ x' x'' : X,
    dist (T x') (T x'') ≤ C * dist (S₁ x') (S₁ x'') ^ (1 - θ) * dist (S₂ x') (S₂ x'') ^ θ

/-- Membership predicate for the two-ideal metric interpolative class
$(\mathscr{A}^L, \mathscr{B}^L)_\theta(X, Y)$ (Remark 9, `main.tex:1405-1416`). -/
@[expose]
def metricTwoIdealInterpMem (A B : MetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  ∃ (C : ℝ) (Z₁ Z₂ : PointedMetricSpace) (S₁ : LipMap X Z₁) (S₂ : LipMap X Z₂),
    IsMetricTwoIdealInterpFactor A B θ T C Z₁ Z₂ S₁ S₂

/-- Set of admissible factor values
$C \cdot \mathbf{A}^L(S_1)^{1-\theta} \cdot \mathbf{B}^L(S_2)^\theta$ for
$(\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$ (Remark 9, Eq. (35), `main.tex:1410-1413`). -/
@[expose]
def metricTwoIdealInterpValueSet (A B : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) : Set ℝ :=
  {v : ℝ | ∃ (C : ℝ) (Z₁ Z₂ : PointedMetricSpace) (S₁ : LipMap X Z₁) (S₂ : LipMap X Z₂),
    IsMetricTwoIdealInterpFactor A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ
      T C Z₁ Z₂ S₁ S₂ ∧
    v = C * A.mnorm S₁ ^ (1 - θ) * B.mnorm S₂ ^ θ}

/-- Two-ideal metric interpolative gauge $(\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$
(Remark 9, Eq. (35), `main.tex:1410-1413`). -/
@[expose]
def metricTwoIdealInterpNorm (A B : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) : ℝ :=
  sInf (metricTwoIdealInterpValueSet A B θ T)

private lemma metricTwoIdealInterpValueSet_bddBelow (A B : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    BddBelow (metricTwoIdealInterpValueSet A B θ T) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨C, Z₁, Z₂, S₁, S₂, ⟨hC, hS₁, hS₂, -⟩, rfl⟩
  exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (A.mnorm_nonneg hS₁) _))
    (Real.rpow_nonneg (B.mnorm_nonneg hS₂) _)

private lemma metricTwoIdealInterpValueSet_nonempty {A B : NormedMetricNonlinearIdeal} {θ : ℝ}
    {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : metricTwoIdealInterpMem A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ T) :
    (metricTwoIdealInterpValueSet A B θ T).Nonempty := by
  obtain ⟨C, Z₁, Z₂, S₁, S₂, hf⟩ := hT
  exact ⟨C * A.mnorm S₁ ^ (1 - θ) * B.mnorm S₂ ^ θ, C, Z₁, Z₂, S₁, S₂, hf, rfl⟩

/-- Upper bound on $(\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$ from any two-ideal factor. -/
theorem metricTwoIdealInterpNorm_le_of_factor {A B : NormedMetricNonlinearIdeal} {θ : ℝ}
    {X Y : PointedMetricSpace} {T : LipMap X Y} {C : ℝ} {Z₁ Z₂ : PointedMetricSpace}
    {S₁ : LipMap X Z₁} {S₂ : LipMap X Z₂}
    (h : IsMetricTwoIdealInterpFactor A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ
      T C Z₁ Z₂ S₁ S₂) :
    metricTwoIdealInterpNorm A B θ T ≤ C * A.mnorm S₁ ^ (1 - θ) * B.mnorm S₂ ^ θ :=
  csInf_le (metricTwoIdealInterpValueSet_bddBelow A B θ T) ⟨C, Z₁, Z₂, S₁, S₂, h, rfl⟩

/-- Lower bound characterization for $(\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$. -/
theorem le_metricTwoIdealInterpNorm_iff {A B : NormedMetricNonlinearIdeal} {θ : ℝ}
    {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : metricTwoIdealInterpMem A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ T)
    {c : ℝ} :
    c ≤ metricTwoIdealInterpNorm A B θ T ↔
      ∀ (C : ℝ) (Z₁ Z₂ : PointedMetricSpace) (S₁ : LipMap X Z₁) (S₂ : LipMap X Z₂),
        IsMetricTwoIdealInterpFactor A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ
          T C Z₁ Z₂ S₁ S₂ →
        c ≤ C * A.mnorm S₁ ^ (1 - θ) * B.mnorm S₂ ^ θ := by
  rw [metricTwoIdealInterpNorm,
    le_csInf_iff (metricTwoIdealInterpValueSet_bddBelow A B θ T)
      (metricTwoIdealInterpValueSet_nonempty hT)]
  exact ⟨fun h C Z₁ Z₂ S₁ S₂ hf ↦ h _ ⟨C, Z₁, Z₂, S₁, S₂, hf, rfl⟩,
    fun h _ ⟨C, Z₁, Z₂, S₁, S₂, hf, hrfl⟩ ↦ hrfl ▸ h C Z₁ Z₂ S₁ S₂ hf⟩

/-- Nonnegativity of $(\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$. -/
theorem metricTwoIdealInterpNorm_nonneg (A B : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) : 0 ≤ metricTwoIdealInterpNorm A B θ T := by
  by_cases hT : metricTwoIdealInterpMem A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ T
  · exact (le_metricTwoIdealInterpNorm_iff hT).2 fun C Z₁ Z₂ S₁ S₂ hf ↦
      mul_nonneg (mul_nonneg hf.1 (Real.rpow_nonneg (A.mnorm_nonneg hf.2.1) _))
        (Real.rpow_nonneg (B.mnorm_nonneg hf.2.2.1) _)
  · have hemp : metricTwoIdealInterpValueSet A B θ T = ∅ := by
      ext v
      simp only [metricTwoIdealInterpValueSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨C, Z₁, Z₂, S₁, S₂, hf, -⟩; exact hT ⟨C, Z₁, Z₂, S₁, S₂, hf⟩
    simp [metricTwoIdealInterpNorm, hemp]

lemma isMetricTwoIdealInterpFactor_rankOne (A B : MetricNonlinearIdeal) (θ : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (g : LipDual X) (e : F) :
    IsMetricTwoIdealInterpFactor A B θ (rankOne g e).toLipMap 1
      F.toPointed F.toPointed (rankOne g e).toLipMap (rankOne g e).toLipMap := by
  refine ⟨zero_le_one, A.rankOne_mem g e, B.rankOne_mem g e, fun x' x'' ↦ ?_⟩
  set T := (rankOne g e).toLipMap
  by_cases hT0 : dist (T x') (T x'') = 0
  · rw [hT0]; positivity
  · rw [one_mul, ← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hT0)),
      sub_add_cancel, Real.rpow_one]

lemma isMetricTwoIdealInterpFactor_comp {A B : MetricNonlinearIdeal} {θ : ℝ}
    {X₀ X Y Y₀ : PointedMetricSpace} (B₀ : LipMap Y Y₀) {T : LipMap X Y} (A₀ : LipMap X₀ X)
    {C : ℝ} {Z₁ Z₂ : PointedMetricSpace} {S₁ : LipMap X Z₁} {S₂ : LipMap X Z₂}
    (hf : IsMetricTwoIdealInterpFactor A B θ T C Z₁ Z₂ S₁ S₂) :
    IsMetricTwoIdealInterpFactor A B θ (B₀.comp (T.comp A₀)) (C * B₀.lipConst)
      Z₁ Z₂ (S₁.comp A₀) (S₂.comp A₀) := by
  obtain ⟨hC, hS₁, hS₂, hdom⟩ := hf
  refine ⟨mul_nonneg hC B₀.lipConst_nonneg, A.compRight_mem A₀ hS₁, B.compRight_mem A₀ hS₂,
    fun x' x'' ↦ ?_⟩
  calc dist ((B₀.comp (T.comp A₀)) x') ((B₀.comp (T.comp A₀)) x'')
      ≤ B₀.lipConst * dist (T (A₀ x')) (T (A₀ x'')) := B₀.dist_le_lipConst_mul_dist _ _
    _ ≤ B₀.lipConst *
          (C * dist (S₁ (A₀ x')) (S₁ (A₀ x'')) ^ (1 - θ) * dist (S₂ (A₀ x')) (S₂ (A₀ x'')) ^ θ) :=
        mul_le_mul_of_nonneg_left (hdom (A₀ x') (A₀ x'')) B₀.lipConst_nonneg
    _ = C * B₀.lipConst * dist ((S₁.comp A₀) x') ((S₁.comp A₀) x'') ^ (1 - θ) *
          dist ((S₂.comp A₀) x') ((S₂.comp A₀) x'') ^ θ := by
        change _ = C * B₀.lipConst * dist (S₁ (A₀ x')) (S₁ (A₀ x'')) ^ (1 - θ) *
          dist (S₂ (A₀ x')) (S₂ (A₀ x'')) ^ θ
        ring

/-- Remark 9 (`main.tex:1405-1416`): the two-ideal metric interpolative normed nonlinear ideal
$[(\mathscr{A}^L, \mathscr{B}^L)_\theta, (\mathbf{A}^L, \mathbf{B}^L)_\theta]$ for
$0 \le \theta < 1$. -/
@[expose]
def NormedMetricNonlinearIdeal.twoIdealInterp (A B : NormedMetricNonlinearIdeal) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : NormedMetricNonlinearIdeal where
  memSet := {T | metricTwoIdealInterpMem A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ T}
  rankOne_mem g e := ⟨1, _, _, _, _,
    isMetricTwoIdealInterpFactor_rankOne A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ g e⟩
  comp_mem {X₀ X Y Y₀} B₀ {T} A₀ hT := by
    obtain ⟨C, Z₁, Z₂, S₁, S₂, hf⟩ := hT
    exact ⟨_, _, _, _, _, isMetricTwoIdealInterpFactor_comp B₀ A₀ hf⟩
  mnorm T := metricTwoIdealInterpNorm A B θ T
  mnorm_nonneg _ := metricTwoIdealInterpNorm_nonneg A B θ _
  mnorm_comp_le {X₀ X Y Y₀} B₀ {T} A₀ hT := by
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
    by_cases hBA : B₀.lipConst * A₀.lipConst = 0
    · have hzero : (B₀.comp (T.comp A₀)).lipConst = 0 := by
        have h1 := (LipMap.lipConst_comp_le B₀ (T.comp A₀)).trans
          ((mul_le_mul_of_nonneg_left (LipMap.lipConst_comp_le T A₀)
            B₀.lipConst_nonneg).trans_eq (mul_assoc _ _ _).symm)
        have h0 : B₀.lipConst * T.lipConst * A₀.lipConst = 0 := by
          rw [mul_right_comm, hBA, zero_mul]
        exact le_antisymm (h1.trans_eq h0) (LipMap.lipConst_nonneg _)
      have hf0 : IsMetricTwoIdealInterpFactor A.toMetricNonlinearIdeal B.toMetricNonlinearIdeal θ
          (B₀.comp (T.comp A₀)) 0 realBanach.toPointed realBanach.toPointed
          (LipMap.constBase X₀ realBanach.toPointed)
          (LipMap.constBase X₀ realBanach.toPointed) := by
        refine ⟨le_rfl, A.toMetricNonlinearIdeal.constBase_mem _ _,
          B.toMetricNonlinearIdeal.constBase_mem _ _, fun x' x'' ↦ ?_⟩
        have hd := le_antisymm
          ((LipMap.dist_le_lipConst_mul_dist _ x' x'').trans_eq (by rw [hzero, zero_mul]))
          dist_nonneg
        rw [hd, zero_mul, zero_mul]
      exact ((metricTwoIdealInterpNorm_le_of_factor hf0).trans_eq (by simp)).trans
        (mul_nonneg (mul_nonneg B₀.lipConst_nonneg (metricTwoIdealInterpNorm_nonneg A B θ T))
          A₀.lipConst_nonneg)
    · have hBA_pos : 0 < B₀.lipConst * A₀.lipConst :=
        lt_of_le_of_ne (mul_nonneg B₀.lipConst_nonneg A₀.lipConst_nonneg) (Ne.symm hBA)
      have hA₀_pos : 0 < A₀.lipConst := by
        by_contra! hle
        rw [le_antisymm hle A₀.lipConst_nonneg, mul_zero] at hBA; exact hBA rfl
      rw [mul_right_comm, mul_comm (B₀.lipConst * A₀.lipConst), ← div_le_iff₀ hBA_pos]
      refine (le_metricTwoIdealInterpNorm_iff hT).2 fun C Z₁ Z₂ S₁ S₂ hf ↦ ?_
      rw [div_le_iff₀ hBA_pos, mul_comm (C * A.mnorm S₁ ^ (1 - θ) * B.mnorm S₂ ^ θ),
        ← mul_right_comm]
      have hmnorm₁ : A.mnorm (S₁.comp A₀) ^ (1 - θ) ≤ (A.mnorm S₁ * A₀.lipConst) ^ (1 - θ) :=
        Real.rpow_le_rpow (A.mnorm_nonneg (A.compRight_mem A₀ hf.2.1))
          (A.mnorm_compRight_le A₀ hf.2.1) h1θ.le
      have hmnorm₂ : B.mnorm (S₂.comp A₀) ^ θ ≤ (B.mnorm S₂ * A₀.lipConst) ^ θ :=
        Real.rpow_le_rpow (B.mnorm_nonneg (B.compRight_mem A₀ hf.2.2.1))
          (B.mnorm_compRight_le A₀ hf.2.2.1) hθ0
      refine (metricTwoIdealInterpNorm_le_of_factor
        (isMetricTwoIdealInterpFactor_comp B₀ A₀ hf)).trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hmnorm₁
        (mul_nonneg hf.1 B₀.lipConst_nonneg)) hmnorm₂
        (Real.rpow_nonneg (B.mnorm_nonneg (B.compRight_mem A₀ hf.2.2.1)) _)
        (mul_nonneg (mul_nonneg hf.1 B₀.lipConst_nonneg)
          (Real.rpow_nonneg (mul_nonneg (A.mnorm_nonneg hf.2.1) A₀.lipConst_nonneg) _))).trans_eq ?_
      rw [Real.mul_rpow (A.mnorm_nonneg hf.2.1) hA₀_pos.le,
        Real.mul_rpow (B.mnorm_nonneg hf.2.2.1) hA₀_pos.le]
      have hA1 : A₀.lipConst ^ (1 - θ) * A₀.lipConst ^ θ = A₀.lipConst := by
        rw [← Real.rpow_add hA₀_pos, sub_add_cancel, Real.rpow_one]
      calc C * B₀.lipConst * (A.mnorm S₁ ^ (1 - θ) * A₀.lipConst ^ (1 - θ)) *
            (B.mnorm S₂ ^ θ * A₀.lipConst ^ θ)
          = B₀.lipConst * (C * A.mnorm S₁ ^ (1 - θ) * B.mnorm S₂ ^ θ) *
              (A₀.lipConst ^ (1 - θ) * A₀.lipConst ^ θ) := by ring
        _ = B₀.lipConst * (C * A.mnorm S₁ ^ (1 - θ) * B.mnorm S₂ ^ θ) * A₀.lipConst := by rw [hA1]

/-- Equivalence between $(\mathscr{A}^L, \mathscr{L})_\theta$ and $\mathscr{A}^L_\theta$ for
$0 \le \theta < 1$ (Remark 9, `main.tex:1414-1416`). -/
theorem metricTwoIdealInterp_allMetricLip_mem_iff (A : MetricNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    metricTwoIdealInterpMem A allMetricLipIdeal.toMetricNonlinearIdeal θ T ↔
      metricInterpMem A θ T := by
  constructor
  · rintro ⟨C, Z₁, Z₂, S₁, S₂, hC, hS₁, -, hdom⟩
    refine ⟨C * S₂.lipConst ^ θ, Z₁, S₁,
      mul_nonneg hC (Real.rpow_nonneg S₂.lipConst_nonneg _), hS₁, fun x' x'' ↦ ?_⟩
    calc dist (T x') (T x'') ≤ C * dist (S₁ x') (S₁ x'') ^ (1 - θ) * dist (S₂ x') (S₂ x'') ^ θ :=
          hdom x' x''
      _ ≤ C * dist (S₁ x') (S₁ x'') ^ (1 - θ) * (S₂.lipConst * dist x' x'') ^ θ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (S₂.dist_le_lipConst_mul_dist x' x'') hθ0)
            (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _))
      _ = C * S₂.lipConst ^ θ * dist (S₁ x') (S₁ x'') ^ (1 - θ) * dist x' x'' ^ θ := by
          rw [Real.mul_rpow S₂.lipConst_nonneg dist_nonneg]; ring
  · rintro ⟨C, Z, S, hC, hS, hdom⟩
    exact ⟨C, Z, X, S, LipMap.id X, hC, hS, trivial, fun x' x'' ↦ by simpa using hdom x' x''⟩

/-- Norm identity $(\mathbf{A}^L, \mathrm{Lip})_\theta(T) = \mathbf{A}^L_\theta(T)$ for
$0 \le \theta < 1$ (Remark 9, `main.tex:1414-1416`). -/
theorem metricTwoIdealInterpNorm_allMetricLip_eq (A : NormedMetricNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    metricTwoIdealInterpNorm A allMetricLipIdeal θ T = metricInterpNorm A θ T := by
  by_cases hT : metricInterpMem A.toMetricNonlinearIdeal θ T
  · have hT2 := (metricTwoIdealInterp_allMetricLip_mem_iff A.toMetricNonlinearIdeal hθ0 T).2 hT
    refine le_antisymm ((le_metricInterpNorm_iff hT).2 fun C Z S hf ↦ ?_)
      ((le_metricTwoIdealInterpNorm_iff hT2).2 fun C Z₁ Z₂ S₁ S₂ hf2 ↦ ?_)
    · have hf2 : IsMetricTwoIdealInterpFactor A.toMetricNonlinearIdeal
          allMetricLipIdeal.toMetricNonlinearIdeal θ T C Z X S (LipMap.id X) :=
        ⟨hf.1, hf.2.1, trivial, fun x' x'' ↦ by simpa using hf.2.2 x' x''⟩
      have hId : allMetricLipIdeal.mnorm (LipMap.id X) ^ θ ≤ 1 := by
        simpa using Real.rpow_le_rpow (LipMap.lipConst_nonneg _) (LipMap.lipConst_id_le X) hθ0
      exact (metricTwoIdealInterpNorm_le_of_factor hf2).trans
        ((mul_le_mul_of_nonneg_left hId
          (mul_nonneg hf.1 (Real.rpow_nonneg (A.mnorm_nonneg hf.2.1) _))).trans_eq (mul_one _))
    · obtain ⟨hC, hS₁, -, hdom⟩ := hf2
      have hf1 : IsMetricInterpFactor A.toMetricNonlinearIdeal θ T (C * S₂.lipConst ^ θ) Z₁ S₁ :=
        ⟨mul_nonneg hC (Real.rpow_nonneg S₂.lipConst_nonneg _), hS₁, fun x' x'' ↦
          (hdom x' x'').trans <| (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (S₂.dist_le_lipConst_mul_dist x' x'') hθ0)
            (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _))).trans_eq <| by
              rw [Real.mul_rpow S₂.lipConst_nonneg dist_nonneg]; ring⟩
      exact (metricInterpNorm_le_of_factor hf1).trans_eq (by rw [allMetricLipIdeal_mnorm]; ring)
  · have hT2 : ¬ metricTwoIdealInterpMem A.toMetricNonlinearIdeal
        allMetricLipIdeal.toMetricNonlinearIdeal θ T :=
      fun h ↦ hT ((metricTwoIdealInterp_allMetricLip_mem_iff A.toMetricNonlinearIdeal hθ0 T).1 h)
    have hemp2 : metricTwoIdealInterpValueSet A allMetricLipIdeal θ T = ∅ := by
      ext v
      simp only [metricTwoIdealInterpValueSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨C, Z₁, Z₂, S₁, S₂, hf, -⟩; exact hT2 ⟨C, Z₁, Z₂, S₁, S₂, hf⟩
    rw [metricInterpNorm_eq_zero_of_not_mem A θ hT]
    simp [metricTwoIdealInterpNorm, hemp2]

/-- Bundled normed-ideal identity
$[(\mathscr{A}^L, \mathscr{L})_\theta, (\mathbf{A}^L, \mathrm{Lip})_\theta] =
[\mathscr{A}^L_\theta, \mathbf{A}^L_\theta]$ (Remark 9, `main.tex:1414-1416`). -/
theorem NormedMetricNonlinearIdeal.twoIdealInterp_allMetricLip_eq_interp
    (A : NormedMetricNonlinearIdeal) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    A.twoIdealInterp allMetricLipIdeal θ hθ0 hθ1 = A.interp θ hθ0 hθ1 := by
  ext
  · exact metricTwoIdealInterp_allMetricLip_mem_iff A.toMetricNonlinearIdeal hθ0 _
  · exact metricTwoIdealInterpNorm_allMetricLip_eq A hθ0 _

end Papers.arxiv_1806_06060
