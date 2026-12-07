module

public import Mathlib.Topology.Instances.Nat
public import Papers.arxiv_1806_06060.LipschitzSumming

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Metric Nonlinear Ideals, Metric Interpolation, and Lipschitz `(p, s, θ)`-Summing Maps

Nonlinear operator ideals acting between arbitrary pointed metric spaces `(X, Y)`, the metric
interpolative ideal procedure $(\mathscr{A}^L_\theta, \mathbf{A}^L_\theta)$, and Lipschitz
$(p, s, \theta)$-summing and $(p, \theta)$-summing ideals $\Pi^L_{(p,s,\theta)}$ and
$\Pi^L_{(p,\theta)}$ (together with the sharpness counterexample on $\mathbb{N} \to \mathbb{R}$ for
$0 < p < s$). The Achour–Rueda–Yahi characterization of $\Pi^L_{(p,\theta)}$, Lipschitz
$(s; q, \theta)$-mixing ideals, and the two-ideal metric interpolative procedure are proved in
`Papers.arxiv_1806_06060.MetricExamples`.

## Main declarations

- `MetricNonlinearIdeal`, `NormedMetricNonlinearIdeal`, `allMetricLipIdeal`: metric nonlinear
  ideals and normed metric nonlinear ideals between pointed metric spaces.
- `IsMetricInterpFactor`, `metricInterpMem`, `metricInterpValueSet`, `metricInterpNorm`,
  `metricInterpNorm_le_of_factor`, `NormedMetricNonlinearIdeal.interp`,
  `NormedMetricNonlinearIdeal.le_interp`, `NormedMetricNonlinearIdeal.interp_mnorm_le`: the metric
  interpolative procedure $[\mathscr{A}^L_\theta, \mathbf{A}^L_\theta]$ for $0 \le \theta < 1$.
- `IsLipPSThetaSummingWith`, `IsLipPSThetaSumming`, `lipPSThetaSummingNorm`,
  `lipPSThetaSummingIdeal`, `lipPThetaSummingIdeal`, `lipPSummingMetricIdeal`: Lipschitz
  $(p, s, \theta)$-summing ideals ($0 < s \le p$, $0 \le \theta < 1$), $\theta = 0$ specialization,
  and Lipschitz $(p, \theta)$-summing ideals.
- `natPointed`, `natParityLipDual`, `not_isLipPSThetaSumming_rankOne_nat_of_lt`: counterexample
  showing that elementary rank-one maps fail to be Lipschitz $(p, s, \theta)$-summing when
  $0 < p < s$ and $0 \le \theta < 1$.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Section 4:
  - Definition 5 (lines 1214–1224): `MetricNonlinearIdeal`,
    `MetricNonlinearIdeal.exists_ne_constBase`.
  - Definition 6 (lines 1233–1243, Eqs. (29)–(30)) and Proposition 24 (lines 1245–1264):
    `IsMetricInterpFactor`, `metricInterpMem`, `metricInterpValueSet`,
    `metricInterpNorm`, `NormedMetricNonlinearIdeal.interp`, `NormedMetricNonlinearIdeal.le_interp`.
  - Example (1) (Eq. (32), lines 1273–1282), Proposition 25
    (lines 1284–1286), Remark 8 (lines 1290–1300),
    and Corollary 2 (lines 1302–1304): `IsLipPSThetaSummingWith`, `lipPSThetaSummingIdeal`,
    `not_isLipPSThetaSumming_rankOne_nat_of_lt`, `lipPSThetaSumming_zero_iff`,
    `isLipPSThetaSummingWith_self_zero_iff`, `isLipPThetaSummingWith_iff_nonneg`,
    `lipPThetaSummingIdeal`, `lipPSummingMetricIdeal`.

## Formalization notes

- In Proposition 25 (`main.tex:1284–1286`, `arXiv:1806.06060v1`), the rank-one
  condition $(\widetilde{\widetilde{NOI_0}})$ for $[\Pi^L_{(p,s,\theta)}, \pi^L_{(p,s,\theta)}]$
  requires the exponent ordering $s \le p$ (in addition to $0 < s$ and $0 \le \theta < 1$). When
  $0 < p < s$ and $0 \le \theta < 1$, `not_isLipPSThetaSumming_rankOne_nat_of_lt` shows on
  `natPointed` ($\mathbb{N}$ with basepoint $0$) that the elementary rank-one map
  `rankOne natParityLipDual (1 : realBanach)` fails to belong to
  $\Pi^L_{(p,s,\theta)}(\mathbb{N}, \mathbb{R})$. `lipPSThetaSummingIdeal` establishes the ideal
  property under the sharp hypothesis `s ≤ p`.
-/

public section

noncomputable section

open Filter Finset Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Metric nonlinear ideals and normed metric nonlinear ideals -/

/-- Definition 5 (`main.tex:1214-1224`): a nonlinear operator ideal
between arbitrary pointed metric spaces, assigning a class
$\mathscr{A}^L(X, Y) \subseteq \mathscr{L}(X, Y)$ containing elementary rank-one maps into Banach
spaces ($\widetilde{\widetilde{NOI_0}}$) and closed under two-sided Lipschitz composition
($\widetilde{\widetilde{NOI_1}}$). -/
@[ext]
structure MetricNonlinearIdeal where
  /-- Component subset $\mathscr{A}^L(X, Y) \subseteq \mathscr{L}(X, Y)$. -/
  memSet : ∀ {X Y : PointedMetricSpace}, Set (LipMap X Y)
  /-- Every elementary rank-one map $g \boxdot e$ into a Banach space belongs to
  $\mathscr{A}^L(X, F)$. -/
  rankOne_mem : ∀ {X : PointedMetricSpace} {F : RealBanachSpace} (g : LipDual X) (e : F),
    (rankOne g e).toLipMap ∈ memSet
  /-- Two-sided composition property $B \circ T \circ A \in \mathscr{A}^L(X_0, Y_0)$. -/
  comp_mem : ∀ {X₀ X Y Y₀ : PointedMetricSpace} (B : LipMap Y Y₀) {T : LipMap X Y}
    (A : LipMap X₀ X), T ∈ memSet → B.comp (T.comp A) ∈ memSet

namespace MetricNonlinearIdeal

/-- Membership predicate for a metric nonlinear ideal component $\mathscr{A}^L(X, Y)$. -/
@[expose]
def mem (A : MetricNonlinearIdeal) {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  T ∈ A.memSet

instance : PartialOrder MetricNonlinearIdeal where
  le A B := ∀ {X Y : PointedMetricSpace} {T : LipMap X Y}, A.mem T → B.mem T
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := MetricNonlinearIdeal.ext (funext fun _ ↦ funext fun _ ↦
    Set.ext fun _ ↦ ⟨h₁, h₂⟩)

theorem le_iff {A B : MetricNonlinearIdeal} :
    A ≤ B ↔ ∀ {X Y : PointedMetricSpace} {T : LipMap X Y}, A.mem T → B.mem T := Iff.rfl

/-- Left composition with a pointed Lipschitz map preserves membership in a metric nonlinear
ideal. -/
theorem compLeft_mem (A : MetricNonlinearIdeal) {X Y Y₀ : PointedMetricSpace} (B : LipMap Y Y₀)
    {T : LipMap X Y} (hT : A.mem T) : A.mem (B.comp T) := by
  simpa [MetricNonlinearIdeal.mem] using A.comp_mem B (LipMap.id X) hT

/-- Right composition with a pointed Lipschitz map preserves membership in a metric nonlinear
ideal. -/
theorem compRight_mem (A : MetricNonlinearIdeal) {X₀ X Y : PointedMetricSpace}
    {T : LipMap X Y} (A₀ : LipMap X₀ X) (hT : A.mem T) : A.mem (T.comp A₀) := by
  simpa [MetricNonlinearIdeal.mem] using A.comp_mem (LipMap.id Y) A₀ hT

/-- The constant basepoint map belongs to every metric nonlinear ideal. -/
theorem constBase_mem (A : MetricNonlinearIdeal) (X Y : PointedMetricSpace) :
    A.mem (LipMap.constBase X Y) := by
  have heq : LipMap.constBase X Y =
      (LipMap.constBase realBanach.toPointed Y).comp
        (rankOne (0 : LipDual X) (0 : ℝ)).toLipMap := by
    ext x; rfl
  rw [heq]; exact A.compLeft_mem _ (A.rankOne_mem 0 0)

/-- Condition $(\widetilde{\widetilde{NOI_0}})$ implies that every metric nonlinear ideal contains
a nonzero pointed Lipschitz operator (Definition 5,
`main.tex:1223`). -/
theorem exists_ne_constBase (A : MetricNonlinearIdeal) :
    ∃ T : LipMap realBanach.toPointed realBanach.toPointed,
      A.mem T ∧ T ≠ LipMap.constBase realBanach.toPointed realBanach.toPointed := by
  let g : LipDual realBanach.toPointed := ofLinear (ContinuousLinearMap.id ℝ realBanach)
  refine ⟨(rankOne g (1 : realBanach)).toLipMap, A.rankOne_mem g (1 : realBanach), fun h ↦ ?_⟩
  have h1 := congrArg (fun f : LipMap realBanach.toPointed realBanach.toPointed ↦ f (1 : ℝ)) h
  change (1 : ℝ) * 1 = (0 : ℝ) at h1
  norm_num at h1

end MetricNonlinearIdeal

/-- A metric nonlinear ideal equipped with an ideal gauge $\mathbf{A}^L$ satisfying nonnegativity
and the two-sided composition inequality
$\mathbf{A}^L(B \circ T \circ A) \le \mathrm{Lip}(B) \mathbf{A}^L(T) \mathrm{Lip}(A)$
(Definition 5, `main.tex:1214-1224`). -/
@[ext]
structure NormedMetricNonlinearIdeal extends MetricNonlinearIdeal where
  /-- Ideal gauge $\mathbf{A}^L(T)$ on pointed Lipschitz maps. -/
  mnorm : ∀ {X Y : PointedMetricSpace}, LipMap X Y → ℝ
  /-- Nonnegativity of $\mathbf{A}^L(T)$ on members of the ideal. -/
  mnorm_nonneg : ∀ {X Y : PointedMetricSpace} {T : LipMap X Y},
    toMetricNonlinearIdeal.mem T → 0 ≤ mnorm T
  /-- Ideal composition bound
  $\mathbf{A}^L(BTA) \le \mathrm{Lip}(B)\mathbf{A}^L(T)\mathrm{Lip}(A)$. -/
  mnorm_comp_le : ∀ {X₀ X Y Y₀ : PointedMetricSpace} (B : LipMap Y Y₀) {T : LipMap X Y}
    (A : LipMap X₀ X), toMetricNonlinearIdeal.mem T →
      mnorm (B.comp (T.comp A)) ≤ B.lipConst * mnorm T * A.lipConst

namespace NormedMetricNonlinearIdeal

/-- Left composition bound $\mathbf{A}^L(B \circ T) \le \mathrm{Lip}(B) \mathbf{A}^L(T)$. -/
theorem mnorm_compLeft_le (A : NormedMetricNonlinearIdeal) {X Y Y₀ : PointedMetricSpace}
    (B : LipMap Y Y₀) {T : LipMap X Y} (hT : A.mem T) :
    A.mnorm (B.comp T) ≤ B.lipConst * A.mnorm T := by
  have h := A.mnorm_comp_le B (LipMap.id X) hT
  rw [LipMap.comp_id] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg B.lipConst_nonneg (A.mnorm_nonneg hT))
    (LipMap.lipConst_id_le X))

/-- Right composition bound $\mathbf{A}^L(T \circ A_0) \le \mathbf{A}^L(T) \mathrm{Lip}(A_0)$. -/
theorem mnorm_compRight_le (A : NormedMetricNonlinearIdeal) {X₀ X Y : PointedMetricSpace}
    {T : LipMap X Y} (A₀ : LipMap X₀ X) (hT : A.mem T) :
    A.mnorm (T.comp A₀) ≤ A.mnorm T * A₀.lipConst := by
  have h := A.mnorm_comp_le (LipMap.id Y) A₀ hT
  rw [LipMap.id_comp] at h
  have hle : (LipMap.id Y).lipConst * A.mnorm T ≤ A.mnorm T :=
    mul_le_of_le_one_left (A.mnorm_nonneg hT) (LipMap.lipConst_id_le Y)
  exact h.trans (mul_le_mul_of_nonneg_right hle A₀.lipConst_nonneg)

end NormedMetricNonlinearIdeal

/-- The largest normed metric nonlinear ideal $[\mathscr{L}, \mathrm{Lip}]$ consisting of all
pointed Lipschitz maps equipped with `LipMap.lipConst`. -/
@[expose]
def allMetricLipIdeal : NormedMetricNonlinearIdeal where
  memSet := Set.univ
  rankOne_mem _ _ := trivial
  comp_mem _ _ _ _ := trivial
  mnorm T := T.lipConst
  mnorm_nonneg _ := LipMap.lipConst_nonneg _
  mnorm_comp_le B T A _ :=
    (LipMap.lipConst_comp_le B (T.comp A)).trans
      ((mul_le_mul_of_nonneg_left (LipMap.lipConst_comp_le T A) B.lipConst_nonneg).trans_eq
        (mul_assoc _ _ _).symm)

@[simp] theorem allMetricLipIdeal_mem {X Y : PointedMetricSpace} (T : LipMap X Y) :
    allMetricLipIdeal.mem T := (trivial : T ∈ allMetricLipIdeal.memSet)

@[simp] theorem allMetricLipIdeal_mnorm {X Y : PointedMetricSpace} (T : LipMap X Y) :
    allMetricLipIdeal.mnorm T = T.lipConst := rfl

/-! ### 2. Metric interpolative ideal procedure -/

/-- Definition 6 (Eq. (29) `main.tex:1233-1237`):
factor condition expressing that $T : X \to Y$ is dominated in the metric interpolative
procedure $\mathscr{A}^L_\theta$ by a constant $C \ge 0$ and a map $S \in \mathscr{A}^L(X, Z)$:
$d_Y(T x', T x'') \le C \cdot d_Z(S x', S x'')^{1-\theta} d_X(x', x'')^\theta$ for all
$x', x'' \in X$. -/
@[expose]
def IsMetricInterpFactor (A : MetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) (C : ℝ)
    (Z : PointedMetricSpace) (S : LipMap X Z) : Prop :=
  0 ≤ C ∧ A.mem S ∧ ∀ x' x'' : X,
    dist (T x') (T x'') ≤ C * dist (S x') (S x'') ^ (1 - θ) * dist x' x'' ^ θ

/-- Membership predicate for the metric interpolative class $\mathscr{A}^L_\theta(X, Y)$
(Definition 6, `main.tex:1233-1243`). -/
@[expose]
def metricInterpMem (A : MetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  ∃ (C : ℝ) (Z : PointedMetricSpace) (S : LipMap X Z), IsMetricInterpFactor A θ T C Z S

/-- Set of admissible factor values $C \cdot \mathbf{A}^L(S)^{1-\theta}$ for the metric
interpolative gauge $\mathbf{A}^L_\theta(T)$ (Definition 6, Eq. (30)
`main.tex:1238-1243`). -/
@[expose]
def metricInterpValueSet (A : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) : Set ℝ :=
  {v : ℝ | ∃ (C : ℝ) (Z : PointedMetricSpace) (S : LipMap X Z),
    IsMetricInterpFactor A.toMetricNonlinearIdeal θ T C Z S ∧ v = C * A.mnorm S ^ (1 - θ)}

/-- Definition 6 (Eq. (30) `main.tex:1238-1243`):
the metric interpolative gauge $\mathbf{A}^L_\theta(T) := \inf C \mathbf{A}^L(S)^{1-\theta}$. -/
@[expose]
def metricInterpNorm (A : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) : ℝ :=
  sInf (metricInterpValueSet A θ T)

private lemma metricInterpValueSet_bddBelow (A : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    BddBelow (metricInterpValueSet A θ T) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨C, Z, S, ⟨hC, hS, -⟩, rfl⟩
  exact mul_nonneg hC (Real.rpow_nonneg (A.mnorm_nonneg hS) _)

private lemma metricInterpValueSet_nonempty {A : NormedMetricNonlinearIdeal} {θ : ℝ}
    {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : metricInterpMem A.toMetricNonlinearIdeal θ T) :
    (metricInterpValueSet A θ T).Nonempty := by
  obtain ⟨C, Z, S, hf⟩ := hT; exact ⟨C * A.mnorm S ^ (1 - θ), C, Z, S, hf, rfl⟩

/-- Upper bound on $\mathbf{A}^L_\theta(T)$ from any metric interpolative factor. -/
theorem metricInterpNorm_le_of_factor {A : NormedMetricNonlinearIdeal} {θ : ℝ}
    {X Y : PointedMetricSpace} {T : LipMap X Y} {C : ℝ} {Z : PointedMetricSpace}
    {S : LipMap X Z} (h : IsMetricInterpFactor A.toMetricNonlinearIdeal θ T C Z S) :
    metricInterpNorm A θ T ≤ C * A.mnorm S ^ (1 - θ) :=
  csInf_le (metricInterpValueSet_bddBelow A θ T) ⟨C, Z, S, h, rfl⟩

/-- Lower bound characterization for $\mathbf{A}^L_\theta(T)$ when
$T \in \mathscr{A}^L_\theta(X, Y)$. -/
theorem le_metricInterpNorm_iff {A : NormedMetricNonlinearIdeal} {θ : ℝ}
    {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : metricInterpMem A.toMetricNonlinearIdeal θ T) {c : ℝ} :
    c ≤ metricInterpNorm A θ T ↔
      ∀ (C : ℝ) (Z : PointedMetricSpace) (S : LipMap X Z),
        IsMetricInterpFactor A.toMetricNonlinearIdeal θ T C Z S →
        c ≤ C * A.mnorm S ^ (1 - θ) := by
  rw [metricInterpNorm,
    le_csInf_iff (metricInterpValueSet_bddBelow A θ T) (metricInterpValueSet_nonempty hT)]
  constructor
  · intro h C Z S hf; exact h _ ⟨C, Z, S, hf, rfl⟩
  · rintro h _ ⟨C, Z, S, hf, rfl⟩; exact h C Z S hf

/-- Outside $\mathscr{A}^L_\theta(X, Y)$, `metricInterpNorm` defaults to `0`. -/
theorem metricInterpNorm_eq_zero_of_not_mem (A : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : ¬ metricInterpMem A.toMetricNonlinearIdeal θ T) :
    metricInterpNorm A θ T = 0 := by
  have hemp : metricInterpValueSet A θ T = ∅ := by
    ext v; simp only [metricInterpValueSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨C, Z, S, hf, -⟩; exact hT ⟨C, Z, S, hf⟩
  simp [metricInterpNorm, hemp]

/-- Nonnegativity of $\mathbf{A}^L_\theta(T)$. -/
theorem metricInterpNorm_nonneg (A : NormedMetricNonlinearIdeal) (θ : ℝ)
    {X Y : PointedMetricSpace} (T : LipMap X Y) : 0 ≤ metricInterpNorm A θ T := by
  by_cases hT : metricInterpMem A.toMetricNonlinearIdeal θ T
  · exact (le_metricInterpNorm_iff hT).2 fun C Z S hf ↦
      mul_nonneg hf.1 (Real.rpow_nonneg (A.mnorm_nonneg hf.2.1) _)
  · rw [metricInterpNorm_eq_zero_of_not_mem A θ hT]

/-- Every map $T \in \mathscr{A}^L(X, Y)$ is a metric interpolative factor of itself with constant
$\mathrm{Lip}(T)^\theta$ when $0 \le \theta$. -/
lemma isMetricInterpFactor_self {A : MetricNonlinearIdeal} {θ : ℝ} (hθ0 : 0 ≤ θ)
    {X Y : PointedMetricSpace} {T : LipMap X Y} (hT : A.mem T) :
    IsMetricInterpFactor A θ T (T.lipConst ^ θ) Y T := by
  refine ⟨Real.rpow_nonneg T.lipConst_nonneg _, hT, fun x' x'' ↦ ?_⟩
  by_cases hT0 : dist (T x') (T x'') = 0
  · rw [hT0]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg T.lipConst_nonneg _) (Real.rpow_nonneg le_rfl _))
      (Real.rpow_nonneg dist_nonneg _)
  · have hpos : 0 < dist (T x') (T x'') := lt_of_le_of_ne dist_nonneg (Ne.symm hT0)
    have hpow := Real.rpow_le_rpow dist_nonneg (T.dist_le_lipConst_mul_dist x' x'') hθ0
    rw [Real.mul_rpow T.lipConst_nonneg dist_nonneg] at hpow
    calc
      dist (T x') (T x'') = dist (T x') (T x'') ^ (1 - θ) * dist (T x') (T x'') ^ θ := by
        rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ dist (T x') (T x'') ^ (1 - θ) * (T.lipConst ^ θ * dist x' x'' ^ θ) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg dist_nonneg _)
      _ = T.lipConst ^ θ * dist (T x') (T x'') ^ (1 - θ) * dist x' x'' ^ θ := by ring

lemma isMetricInterpFactor_rankOne (A : MetricNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) {X : PointedMetricSpace} {F : RealBanachSpace}
    (g : LipDual X) (e : F) :
    IsMetricInterpFactor A θ (rankOne g e).toLipMap ((‖g‖ * ‖e‖) ^ θ)
      F.toPointed (rankOne g e).toLipMap := by
  simpa [LipOp.toLipMap_lipConst, norm_rankOne] using
    isMetricInterpFactor_self hθ0 (A.rankOne_mem g e)

lemma isMetricInterpFactor_comp {A : MetricNonlinearIdeal} {θ : ℝ}
    (hθ0 : 0 ≤ θ) {X₀ X Y Y₀ : PointedMetricSpace}
    (B : LipMap Y Y₀) {T : LipMap X Y} (A₀ : LipMap X₀ X)
    {C : ℝ} {Z : PointedMetricSpace} {S : LipMap X Z}
    (hf : IsMetricInterpFactor A θ T C Z S) :
    IsMetricInterpFactor A θ (B.comp (T.comp A₀)) (C * B.lipConst * A₀.lipConst ^ θ)
      Z (S.comp A₀) := by
  obtain ⟨hC, hS, hdom⟩ := hf
  refine ⟨mul_nonneg (mul_nonneg hC B.lipConst_nonneg) (Real.rpow_nonneg A₀.lipConst_nonneg _),
    A.compRight_mem A₀ hS, fun x' x'' ↦ ?_⟩
  calc
    dist ((B.comp (T.comp A₀)) x') ((B.comp (T.comp A₀)) x'')
      ≤ B.lipConst * dist (T (A₀ x')) (T (A₀ x'')) := B.dist_le_lipConst_mul_dist _ _
    _ ≤ B.lipConst * (C * dist (S (A₀ x')) (S (A₀ x'')) ^ (1 - θ) * dist (A₀ x') (A₀ x'') ^ θ) :=
        mul_le_mul_of_nonneg_left (hdom (A₀ x') (A₀ x'')) B.lipConst_nonneg
    _ ≤ B.lipConst * (C * dist (S (A₀ x')) (S (A₀ x'')) ^ (1 - θ) *
          (A₀.lipConst * dist x' x'') ^ θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (A₀.dist_le_lipConst_mul_dist x' x'') hθ0)
          (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _))) B.lipConst_nonneg
    _ = C * B.lipConst * A₀.lipConst ^ θ *
          dist ((S.comp A₀) x') ((S.comp A₀) x'') ^ (1 - θ) * dist x' x'' ^ θ := by
        rw [Real.mul_rpow A₀.lipConst_nonneg dist_nonneg]
        change _ = C * B.lipConst * A₀.lipConst ^ θ *
          dist (S (A₀ x')) (S (A₀ x'')) ^ (1 - θ) * dist x' x'' ^ θ
        ring

/-- Proposition 24 (`main.tex:1245-1264`): the metric interpolative ideal
$[\mathscr{A}^L_\theta, \mathbf{A}^L_\theta]$ associated to a normed metric nonlinear ideal
$[\mathscr{A}^L, \mathbf{A}^L]$ and $0 \le \theta < 1$. -/
@[expose]
def NormedMetricNonlinearIdeal.interp (A : NormedMetricNonlinearIdeal) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : NormedMetricNonlinearIdeal where
  memSet := {T | metricInterpMem A.toMetricNonlinearIdeal θ T}
  rankOne_mem g e :=
    ⟨_, _, _, isMetricInterpFactor_rankOne A.toMetricNonlinearIdeal hθ0 g e⟩
  comp_mem {X₀ X Y Y₀} B {T} A₀ hT := by
    obtain ⟨C, Z, S, hf⟩ := hT
    exact ⟨_, _, _, isMetricInterpFactor_comp hθ0 B A₀ hf⟩
  mnorm T := metricInterpNorm A θ T
  mnorm_nonneg _ := metricInterpNorm_nonneg A θ _
  mnorm_comp_le {X₀ X Y Y₀} B {T} A₀ hT := by
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
    by_cases hBA : B.lipConst * A₀.lipConst = 0
    · have hzero : (B.comp (T.comp A₀)).lipConst = 0 := by
        have h1 : (B.comp (T.comp A₀)).lipConst ≤ B.lipConst * T.lipConst * A₀.lipConst :=
          (LipMap.lipConst_comp_le B (T.comp A₀)).trans
            ((mul_le_mul_of_nonneg_left (LipMap.lipConst_comp_le T A₀)
              B.lipConst_nonneg).trans_eq (mul_assoc _ _ _).symm)
        have h0 : B.lipConst * T.lipConst * A₀.lipConst = 0 := by
          calc
            B.lipConst * T.lipConst * A₀.lipConst = (B.lipConst * A₀.lipConst) * T.lipConst := by
              ring
            _ = 0 := by rw [hBA, zero_mul]
        exact le_antisymm (h1.trans_eq h0) (LipMap.lipConst_nonneg _)
      have hf0 : IsMetricInterpFactor A.toMetricNonlinearIdeal θ (B.comp (T.comp A₀)) 0
          realBanach.toPointed (LipMap.constBase X₀ realBanach.toPointed) := by
        refine ⟨le_rfl, A.toMetricNonlinearIdeal.constBase_mem _ _, fun x' x'' ↦ ?_⟩
        have hd : dist ((B.comp (T.comp A₀)) x') ((B.comp (T.comp A₀)) x'') = 0 :=
          le_antisymm
            ((LipMap.dist_le_lipConst_mul_dist _ x' x'').trans_eq (by rw [hzero, zero_mul]))
            dist_nonneg
        rw [hd, zero_mul, zero_mul]
      have hle0 : metricInterpNorm A θ (B.comp (T.comp A₀)) ≤ 0 := by
        calc
          metricInterpNorm A θ (B.comp (T.comp A₀))
            ≤ 0 * A.mnorm (LipMap.constBase X₀ realBanach.toPointed) ^ (1 - θ) :=
              metricInterpNorm_le_of_factor hf0
          _ = 0 := zero_mul _
      exact hle0.trans (mul_nonneg (mul_nonneg B.lipConst_nonneg (metricInterpNorm_nonneg A θ T))
        A₀.lipConst_nonneg)
    · have hBA_pos : 0 < B.lipConst * A₀.lipConst :=
        lt_of_le_of_ne (mul_nonneg B.lipConst_nonneg A₀.lipConst_nonneg) (Ne.symm hBA)
      have hA₀_pos : 0 < A₀.lipConst := by
        by_contra! hle
        have ha0 : A₀.lipConst = 0 := le_antisymm hle A₀.lipConst_nonneg
        rw [ha0, mul_zero] at hBA; exact hBA rfl
      rw [mul_right_comm, mul_comm (B.lipConst * A₀.lipConst), ← div_le_iff₀ hBA_pos]
      refine (le_metricInterpNorm_iff hT).2 fun C Z S hf ↦ ?_
      rw [div_le_iff₀ hBA_pos, mul_comm (C * A.mnorm S ^ (1 - θ)), ← mul_right_comm]
      have hf' := isMetricInterpFactor_comp hθ0 B A₀ hf
      have hmnorm_S' : A.mnorm (S.comp A₀) ^ (1 - θ) ≤ (A.mnorm S * A₀.lipConst) ^ (1 - θ) :=
        Real.rpow_le_rpow (A.mnorm_nonneg (A.compRight_mem A₀ hf.2.1))
          (A.mnorm_compRight_le A₀ hf.2.1) h1θ.le
      calc
        metricInterpNorm A θ (B.comp (T.comp A₀))
          ≤ (C * B.lipConst * A₀.lipConst ^ θ) * A.mnorm (S.comp A₀) ^ (1 - θ) :=
            metricInterpNorm_le_of_factor hf'
        _ ≤ (C * B.lipConst * A₀.lipConst ^ θ) * (A.mnorm S * A₀.lipConst) ^ (1 - θ) :=
            mul_le_mul_of_nonneg_left hmnorm_S'
              (mul_nonneg (mul_nonneg hf.1 B.lipConst_nonneg)
                (Real.rpow_nonneg A₀.lipConst_nonneg _))
        _ = B.lipConst * (C * A.mnorm S ^ (1 - θ)) * A₀.lipConst := by
            rw [Real.mul_rpow (A.mnorm_nonneg hf.2.1) hA₀_pos.le]
            have hA1 : A₀.lipConst ^ θ * A₀.lipConst ^ (1 - θ) = A₀.lipConst := by
              rw [← Real.rpow_add hA₀_pos, add_sub_cancel, Real.rpow_one]
            calc
              C * B.lipConst * A₀.lipConst ^ θ * (A.mnorm S ^ (1 - θ) * A₀.lipConst ^ (1 - θ))
                = B.lipConst * (C * A.mnorm S ^ (1 - θ)) *
                    (A₀.lipConst ^ θ * A₀.lipConst ^ (1 - θ)) := by ring
              _ = B.lipConst * (C * A.mnorm S ^ (1 - θ)) * A₀.lipConst := by rw [hA1]

@[simp]
theorem NormedMetricNonlinearIdeal.interp_mem_iff (A : NormedMetricNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (A.interp θ hθ0 hθ1).mem T ↔ metricInterpMem A.toMetricNonlinearIdeal θ T := by rfl

@[simp]
theorem NormedMetricNonlinearIdeal.interp_mnorm_eq (A : NormedMetricNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (A.interp θ hθ0 hθ1).mnorm T = metricInterpNorm A θ T := rfl

/-- Inclusion $\mathscr{A}^L \le \mathscr{A}^L_\theta$ for $0 \le \theta < 1$
(Proposition 24, `main.tex:1245-1264`). -/
theorem NormedMetricNonlinearIdeal.le_interp (A : NormedMetricNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    A.toMetricNonlinearIdeal ≤ (A.interp θ hθ0 hθ1).toMetricNonlinearIdeal :=
  fun hT ↦ ⟨_, _, _, isMetricInterpFactor_self hθ0 hT⟩

/-- Gauge bound $\mathbf{A}^L_\theta(T) \le \mathrm{Lip}(T)^\theta \mathbf{A}^L(T)^{1-\theta}$ for
$T \in \mathscr{A}^L(X, Y)$ and $0 \le \theta$ (Proposition 24, `main.tex:1245-1264`). -/
theorem NormedMetricNonlinearIdeal.interp_mnorm_le (A : NormedMetricNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) {X Y : PointedMetricSpace} {T : LipMap X Y} (hT : A.mem T) :
    metricInterpNorm A θ T ≤ T.lipConst ^ θ * A.mnorm T ^ (1 - θ) :=
  metricInterpNorm_le_of_factor (A := A) (isMetricInterpFactor_self hθ0 hT)

/-! ### 3. Basic example (1): Lipschitz `(p, s, θ)`-summing and `(p, θ)`-summing maps -/

/-- Monotonicity of finite $\ell_r$ norms: for $0 < r \le q$ and nonnegative terms $a_j \ge 0$,
$\left(\sum_{j \in s} a_j^q\right)^{1/q} \le \left(\sum_{j \in s} a_j^r\right)^{1/r}$. -/
private lemma rpow_sum_rpow_le_of_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    {r q : ℝ} (hr : 0 < r) (hrq : r ≤ q) :
    (∑ i ∈ s, a i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, a i ^ r) ^ (1 / r) := by
  classical
  have hq : 0 < q := hr.trans_le hrq
  let t : ℝ := r / q
  have ht0 : 0 < t := div_pos hr hq
  have ht1 : t ≤ 1 := (div_le_one hq).2 hrq
  have hind : ∀ u : Finset ι, (∀ i ∈ u, 0 ≤ a i) →
      (∑ i ∈ u, a i ^ q) ^ t ≤ ∑ i ∈ u, (a i ^ q) ^ t := by
    intro u hu
    induction u using Finset.induction with
    | empty => simp [Real.zero_rpow ht0.ne']
    | insert j u hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have hj0 : 0 ≤ a j := hu j (Finset.mem_insert_self j u)
      have hu0 : ∀ i ∈ u, 0 ≤ a i := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      have h1 := Real.rpow_add_le_add_rpow (Real.rpow_nonneg hj0 q)
        (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hu0 i hi) q) ht0.le ht1
      exact h1.trans (add_le_add le_rfl (ih hu0))
  have hsum : (∑ i ∈ s, a i ^ q) ^ t ≤ ∑ i ∈ s, a i ^ r := by
    refine (hind s ha).trans_eq ?_
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← Real.rpow_mul (ha i hi), show q * t = r by dsimp [t]; field_simp]
  have hs_nonneg : 0 ≤ ∑ i ∈ s, a i ^ q :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) q
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hs_nonneg t) hsum (one_div_pos.2 hr).le
  rwa [← Real.rpow_mul hs_nonneg, show t * (1 / r) = 1 / q by dsimp [t]; field_simp] at hrpow

/-- Predicate expressing that `T : LipMap X Y` is Lipschitz `(p, s, θ)`-summing with constant `C`:
$\|(\sigma, T x', T x'') \mid \ell_{p/(1-\theta)}\| \le C \cdot \|(\sigma, x', x'') \mid
\delta^L_{s,\theta}\|$ (Section 4.2 Example (1), Eq. (32),
`main.tex:1273-1282`). -/
@[expose]
def IsLipPSThetaSummingWith (p s θ C : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X),
    lipLpNorm (p / (1 - θ)) σ (T ∘ x') (T ∘ x'') ≤ C * lipDeltaNorm s θ σ x' x''

/-- Membership predicate for the Lipschitz `(p, s, θ)`-summing class
$\Pi^L_{(p, s, \theta)}(X, Y)$ (Example (1), Eq. (32),
`main.tex:1273-1282`). -/
@[expose]
def IsLipPSThetaSumming (p s θ : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : Prop :=
  ∃ C, IsLipPSThetaSummingWith p s θ C T

theorem isLipPSThetaSumming_def (p s θ : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    IsLipPSThetaSumming p s θ T ↔ ∃ C, IsLipPSThetaSummingWith p s θ C T := by rfl

/-- The Lipschitz `(p, s, θ)`-summing norm $\pi^L_{(p, s, \theta)}(T)$
(Example (1), `main.tex:1281-1282`). -/
@[expose]
def lipPSThetaSummingNorm (p s θ : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) : ℝ :=
  sInf {C : ℝ | IsLipPSThetaSummingWith p s θ C T}

theorem lipPSThetaSummingNorm_nonneg (p s θ : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    0 ≤ lipPSThetaSummingNorm p s θ T :=
  Real.sInf_nonneg fun _ (hC : IsLipPSThetaSummingWith p s θ _ T) ↦ hC.1

theorem isLipPSThetaSummingWith_norm {p s θ : ℝ} {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : IsLipPSThetaSumming p s θ T) :
    IsLipPSThetaSummingWith p s θ (lipPSThetaSummingNorm p s θ T) T := by
  refine ⟨lipPSThetaSummingNorm_nonneg p s θ T, fun m σ x' x'' ↦ ?_⟩
  rcases (lipDeltaNorm_nonneg s θ σ x' x'').eq_or_lt with hw0 | hwpos
  · obtain ⟨_, hC₀⟩ := hT
    have hle := hC₀.2 m σ x' x''; rw [← hw0, mul_zero] at hle ⊢; exact hle
  · rw [← div_le_iff₀ hwpos]; exact le_csInf hT fun _ hC ↦ (div_le_iff₀ hwpos).2 (hC.2 m σ x' x'')

theorem lipPSThetaSummingNorm_le_iff {p s θ C : ℝ} {X Y : PointedMetricSpace} {T : LipMap X Y}
    (hT : IsLipPSThetaSumming p s θ T) :
    lipPSThetaSummingNorm p s θ T ≤ C ↔ IsLipPSThetaSummingWith p s θ C T :=
  ⟨fun h ↦ let hw := isLipPSThetaSummingWith_norm hT
    ⟨hw.1.trans h, fun m σ x' x'' ↦ (hw.2 m σ x' x'').trans
      (mul_le_mul_of_nonneg_right h (lipDeltaNorm_nonneg s θ σ x' x''))⟩,
   fun h ↦ csInf_le ⟨0, fun _ hC ↦ hC.1⟩ h⟩

lemma lipLpNorm_eq {p : ℝ} {X : PointedMetricSpace} {m : ℕ}
    (σ : Fin m → ℝ) (x' x'' : Fin m → X) :
    lipLpNorm p σ x' x'' = (∑ j : Fin m, |σ j| ^ p * dist (x' j) (x'' j) ^ p) ^ (1 / p) := rfl

lemma isLipPSThetaSummingWith_rankOne {p s θ : ℝ} (hs : 0 < s) (hsp : s ≤ p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    (g : LipDual X) (e : F) :
    IsLipPSThetaSummingWith p s θ (‖g‖ * ‖e‖) (rankOne g e).toLipMap := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; have hp : 0 < p := hs.trans_le hsp
  set q := p / (1 - θ); set r := s / (1 - θ)
  have hq : 0 < q := div_pos hp h1θ; have hr : 0 < r := div_pos hs h1θ
  have hrq : r ≤ q := div_le_div_of_nonneg_right hsp h1θ.le
  refine ⟨mul_nonneg (norm_nonneg g) (norm_nonneg e), fun m σ x' x'' ↦ ?_⟩
  rcases (mul_nonneg (norm_nonneg g) (norm_nonneg e)).eq_or_lt with hge0 | hge_pos
  · have hT0 : ∀ x : X, rankOne g e x = 0 := fun x ↦ by
      have h := ((rankOne g e).norm_le_iff le_rfl).1 (by rw [norm_rankOne, ← hge0])
      simpa using h x X.basepoint
    rw [lipLpNorm_eq]
    have hsum0 : ∑ j : Fin m, |σ j| ^ q *
        dist (((rankOne g e).toLipMap ∘ x') j) (((rankOne g e).toLipMap ∘ x'') j) ^ q = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        change |σ j| ^ q * dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ q = 0
        rw [hT0 (x' j), hT0 (x'' j), dist_self, Real.zero_rpow hq.ne', mul_zero]
    rw [hsum0, Real.zero_rpow (one_div_pos.2 hq).ne', ← hge0, zero_mul]
  · have hg_pos : 0 < ‖g‖ := by
      by_contra! hle
      have hg0 : ‖g‖ = 0 := le_antisymm hle (norm_nonneg g)
      rw [hg0, zero_mul] at hge_pos; exact hge_pos.false
    have hf_le : ‖‖g‖⁻¹ • g‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg_pos), inv_mul_cancel₀ hg_pos.ne']
    let f : LipUnitBall X := LipUnitBall.ofLipDual (‖g‖⁻¹ • g) hf_le
    let w : Fin m → ℝ := fun j ↦
      |σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ
    have hw_nonneg (j : Fin m) : 0 ≤ w j := by positivity
    have hterm (j : Fin m) :
        |σ j| * dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ≤ (‖g‖ * ‖e‖) * w j := by
      have hdiff : dist (rankOne g e (x' j)) (rankOne g e (x'' j)) =
          (‖g‖ * ‖e‖) * |f (x' j) - f (x'' j)| := by
        rw [dist_eq_norm, rankOne_apply, rankOne_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have hg_eq : |g (x' j) - g (x'' j)| = ‖g‖ * |f (x' j) - f (x'' j)| := by
          simp only [f, LipUnitBall.ofLipDual_apply, LipOp.smul_apply, smul_eq_mul, ← mul_sub,
            abs_mul, abs_of_pos (inv_pos.2 hg_pos), ← mul_assoc, mul_inv_cancel₀ hg_pos.ne',
            one_mul]
        rw [hg_eq]; ring
      have hf_interp : |f (x' j) - f (x'' j)| ≤
          |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ := by
        by_cases hf0 : |f (x' j) - f (x'' j)| = 0
        · rw [hf0, Real.zero_rpow h1θ.ne', zero_mul]
        · have hf_pos : 0 < |f (x' j) - f (x'' j)| :=
            lt_of_le_of_ne (abs_nonneg _) (Ne.symm hf0)
          calc
            |f (x' j) - f (x'' j)|
              = |f (x' j) - f (x'' j)| ^ (1 - θ) * |f (x' j) - f (x'' j)| ^ θ := by
                rw [← Real.rpow_add hf_pos, sub_add_cancel, Real.rpow_one]
            _ ≤ |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (abs_nonneg _) (f.abs_sub_le_dist _ _) hθ0)
                  (Real.rpow_nonneg (abs_nonneg _) _)
      calc
        |σ j| * dist (rankOne g e (x' j)) (rankOne g e (x'' j))
          = (‖g‖ * ‖e‖) * (|σ j| * |f (x' j) - f (x'' j)|) := by rw [hdiff]; ring
        _ ≤ (‖g‖ * ‖e‖) * w j := by
            refine mul_le_mul_of_nonneg_left ?_ hge_pos.le
            calc
              |σ j| * |f (x' j) - f (x'' j)|
                ≤ |σ j| * (|f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) :=
                  mul_le_mul_of_nonneg_left hf_interp (abs_nonneg _)
              _ = w j := by ring
    have hsum : ∑ j : Fin m, |σ j| ^ q *
          dist (rankOne g e (x' j)) (rankOne g e (x'' j)) ^ q ≤
        (‖g‖ * ‖e‖) ^ q * ∑ j : Fin m, w j ^ q := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Real.mul_rpow (abs_nonneg _) dist_nonneg, ← Real.mul_rpow hge_pos.le (hw_nonneg j)]
      exact Real.rpow_le_rpow (by positivity) (hterm j) hq.le
    calc
      lipLpNorm q σ ((rankOne g e).toLipMap ∘ x') ((rankOne g e).toLipMap ∘ x'')
        ≤ ((‖g‖ * ‖e‖) ^ q * ∑ j : Fin m, w j ^ q) ^ (1 / q) := by
          rw [lipLpNorm_eq]
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum
            (one_div_pos.2 hq).le
      _ = (‖g‖ * ‖e‖) * (∑ j : Fin m, w j ^ q) ^ (1 / q) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hge_pos.le _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ← Real.rpow_mul hge_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]
      _ ≤ (‖g‖ * ‖e‖) * (∑ j : Fin m, w j ^ r) ^ (1 / r) :=
          mul_le_mul_of_nonneg_left (rpow_sum_rpow_le_of_le Finset.univ (fun j _ ↦ hw_nonneg j)
            hr hrq) hge_pos.le
      _ ≤ (‖g‖ * ‖e‖) * lipDeltaNorm s θ σ x' x'' := by
          refine mul_le_mul_of_nonneg_left ?_ hge_pos.le
          rw [one_div_div s (1 - θ)]; exact le_lipDeltaNorm hs.le hθ1.le σ x' x'' f

lemma isLipPSThetaSummingWith_comp {p s θ C : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X₀ X Y Y₀ : PointedMetricSpace}
    (B : LipMap Y Y₀) {T : LipMap X Y} (A : LipMap X₀ X)
    (hT : IsLipPSThetaSummingWith p s θ C T) :
    IsLipPSThetaSummingWith p s θ (B.lipConst * C * A.lipConst) (B.comp (T.comp A)) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; have hq : 0 < p / (1 - θ) := div_pos hp h1θ
  refine ⟨mul_nonneg (mul_nonneg B.lipConst_nonneg hT.1) A.lipConst_nonneg, fun m σ x' x'' ↦ ?_⟩
  calc
    lipLpNorm (p / (1 - θ)) σ ((B.comp (T.comp A)) ∘ x') ((B.comp (T.comp A)) ∘ x'')
      ≤ B.lipConst * lipLpNorm (p / (1 - θ)) σ (T ∘ (A ∘ x')) (T ∘ (A ∘ x'')) :=
        lipLpNorm_comp_le hq B σ (T ∘ (A ∘ x')) (T ∘ (A ∘ x''))
    _ ≤ B.lipConst * (C * lipDeltaNorm s θ σ (A ∘ x') (A ∘ x'')) :=
        mul_le_mul_of_nonneg_left (hT.2 m σ (A ∘ x') (A ∘ x'')) B.lipConst_nonneg
    _ ≤ B.lipConst * (C * (A.lipConst * lipDeltaNorm s θ σ x' x'')) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (lipDeltaNorm_comp_le hs hθ0 hθ1 A σ x' x'') hT.1)
          B.lipConst_nonneg
    _ = B.lipConst * C * A.lipConst * lipDeltaNorm s θ σ x' x'' := by ring

/-- The normed metric nonlinear ideal $[\Pi^L_{(p, s, \theta)}, \pi^L_{(p, s, \theta)}]$ of
Lipschitz $(p, s, \theta)$-summing maps for $0 < s \le p$ and $0 \le \theta < 1$
(`main.tex:1284-1286`, Proposition 25). -/
@[expose]
def lipPSThetaSummingIdeal (p s θ : ℝ) (hs : 0 < s) (hsp : s ≤ p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    NormedMetricNonlinearIdeal where
  memSet := {T | IsLipPSThetaSumming p s θ T}
  rankOne_mem g e := ⟨‖g‖ * ‖e‖, isLipPSThetaSummingWith_rankOne hs hsp hθ0 hθ1 g e⟩
  comp_mem {X₀ X Y Y₀} B {T} A hT := by
    obtain ⟨C, hC⟩ := hT
    exact ⟨_, isLipPSThetaSummingWith_comp (hs.trans_le hsp) hs hθ0 hθ1 B A hC⟩
  mnorm T := lipPSThetaSummingNorm p s θ T
  mnorm_nonneg _ := lipPSThetaSummingNorm_nonneg p s θ _
  mnorm_comp_le {X₀ X Y Y₀} B {T} A hT :=
    (lipPSThetaSummingNorm_le_iff
      ⟨_, isLipPSThetaSummingWith_comp (hs.trans_le hsp) hs hθ0 hθ1 B A
        (isLipPSThetaSummingWith_norm hT)⟩).2
      (isLipPSThetaSummingWith_comp (hs.trans_le hsp) hs hθ0 hθ1 B A
        (isLipPSThetaSummingWith_norm hT))

@[simp] theorem lipPSThetaSummingIdeal_mem (p s θ : ℝ) (hs : 0 < s) (hsp : s ≤ p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (lipPSThetaSummingIdeal p s θ hs hsp hθ0 hθ1).mem T ↔ IsLipPSThetaSumming p s θ T := by rfl

@[simp] theorem lipPSThetaSummingIdeal_mnorm (p s θ : ℝ) (hs : 0 < s) (hsp : s ≤ p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (lipPSThetaSummingIdeal p s θ hs hsp hθ0 hθ1).mnorm T = lipPSThetaSummingNorm p s θ T := rfl

/-- The natural numbers `ℕ` with standard metric and basepoint `0`. -/
abbrev natPointed : PointedMetricSpace := PointedMetricSpace.of ℕ 0

private lemma abs_natParity_sub_le_dist (m n : ℕ) :
    |(if m % 2 = 1 then (1 : ℝ) else 0) - (if n % 2 = 1 then (1 : ℝ) else 0)| ≤ dist m n := by
  by_cases hmn : m = n
  · subst hmn; simp
  · have hd : (1 : ℝ) ≤ dist m n := by
      rw [Nat.dist_eq]
      rcases lt_or_gt_of_ne hmn with h | h
      · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_nonneg (by linarith)]; linarith
    have hle1 : |(if m % 2 = 1 then (1 : ℝ) else 0) - (if n % 2 = 1 then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    exact hle1.trans hd

/-- Pointed `1`-Lipschitz parity functional on `natPointed` sending odd integers to `1` and even
integers to `0`. -/
@[expose]
def natParityLipDual : LipDual natPointed :=
  LipOp.mkOfFun (fun n : ℕ ↦ if n % 2 = 1 then (1 : ℝ) else 0)
    ⟨1, LipschitzWith.of_dist_le_mul fun m n ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_natParity_sub_le_dist m n⟩
    (by change (if (0 : ℕ) % 2 = 1 then (1 : ℝ) else 0) = 0; simp)

@[simp] theorem natParityLipDual_apply (n : natPointed) :
    natParityLipDual n = if (n : ℕ) % 2 = 1 then (1 : ℝ) else 0 := rfl

@[simp] theorem norm_natParityLipDual : ‖natParityLipDual‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact (natParityLipDual.norm_le_iff zero_le_one).2 fun m n ↦ by
      rw [Real.norm_eq_abs, one_mul]; exact abs_natParity_sub_le_dist m n
  · have h := natParityLipDual.norm_sub_le_norm_mul_dist (1 : natPointed) (0 : natPointed)
    have hd : dist (1 : natPointed) (0 : natPointed) = 1 := by
      change dist (1 : ℕ) (0 : ℕ) = 1
      rw [Nat.dist_eq]; norm_num
    have hv : ‖natParityLipDual (1 : natPointed) - natParityLipDual (0 : natPointed)‖ = 1 := by
      change |(if 1 % 2 = 1 then (1 : ℝ) else 0) - (if 0 % 2 = 1 then (1 : ℝ) else 0)| = 1
      norm_num
    rw [hv, hd, mul_one] at h
    exact h

/-- When `0 < p < s` and `0 ≤ θ < 1`, the elementary rank-one map
`rankOne natParityLipDual (1 : realBanach)` on `natPointed` is not Lipschitz `(p, s, θ)`-summing,
showing that `s ≤ p` is necessary for $[\Pi^L_{(p,s,\theta)}, \pi^L_{(p,s,\theta)}]$ to contain
rank-one operators (`main.tex:1284-1286`, Proposition 25). -/
theorem not_isLipPSThetaSumming_rankOne_nat_of_lt {p s θ : ℝ} (hp : 0 < p) (hps : p < s)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ¬ IsLipPSThetaSumming p s θ (rankOne natParityLipDual (1 : realBanach)).toLipMap := by
  rintro ⟨C, hC0, hC⟩
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hs : 0 < s := hp.trans hps
  set q := p / (1 - θ)
  set r := s / (1 - θ)
  have hr : 0 < r := div_pos hs h1θ
  set α := (1 - θ) / p - (1 - θ) / s
  have hα : 0 < α := by
    have hinv : 1 / s < 1 / p := one_div_lt_one_div_of_lt hp hps
    have hmul : 0 < (1 - θ) * (1 / p - 1 / s) := mul_pos h1θ (sub_pos.2 hinv)
    convert hmul using 1; ring
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + 1) ^ (1 / α))
  let m : ℕ := k + 1
  have hm_pos : 0 < (m : ℝ) := by positivity
  let T : LipMap natPointed realBanach.toPointed :=
    (rankOne natParityLipDual (1 : realBanach)).toLipMap
  let σ : Fin m → ℝ := fun _ ↦ 1
  let x' : Fin m → natPointed := fun j ↦ (2 * j.1 + 1 : ℕ)
  let x'' : Fin m → natPointed := fun j ↦ (2 * j.1 : ℕ)
  have hdist_x (j : Fin m) : dist (x' j) (x'' j) = 1 := by
    change dist (2 * j.1 + 1 : ℕ) (2 * j.1 : ℕ) = 1
    rw [Nat.dist_eq]; push_cast; rw [add_sub_cancel_left, abs_one]
  have hdist_T (j : Fin m) : dist (T (x' j)) (T (x'' j)) = 1 := by
    have hodd : (2 * j.1 + 1) % 2 = 1 := by omega
    have heven : (2 * j.1) % 2 = 0 := by omega
    change dist ((if (2 * j.1 + 1) % 2 = 1 then (1 : ℝ) else 0) • (1 : ℝ))
      ((if (2 * j.1) % 2 = 1 then (1 : ℝ) else 0) • (1 : ℝ)) = 1
    simp [hodd, heven]
  have hL : lipLpNorm q σ (T ∘ x') (T ∘ x'') = (m : ℝ) ^ ((1 - θ) / p) := by
    rw [lipLpNorm_eq, show 1 / q = (1 - θ) / p from one_div_div p (1 - θ)]
    congr 1
    calc
      ∑ j : Fin m, |σ j| ^ q * dist (T (x' j)) (T (x'' j)) ^ q
        = ∑ _j : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
            simp [σ, hdist_T j]
      _ = (m : ℝ) := by simp
  have hR : lipDeltaNorm s θ σ x' x'' ≤ (m : ℝ) ^ ((1 - θ) / s) := by
    rw [lipDeltaNorm_le_iff hs.le hθ1.le]
    intro f
    have hsum_le : ∑ j : Fin m,
          (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ r ≤
        (m : ℝ) := by
      calc
        ∑ j : Fin m,
            (|σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) * dist (x' j) (x'' j) ^ θ) ^ r
          ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have hfj : |f (x' j) - f (x'' j)| ≤ 1 :=
                (f.abs_sub_le_dist (x' j) (x'' j)).trans (hdist_x j).le
              have hfj_pow : |f (x' j) - f (x'' j)| ^ (1 - θ) ≤ 1 :=
                (Real.rpow_le_rpow (abs_nonneg _) hfj h1θ.le).trans_eq (Real.one_rpow _)
              have hdj_pow : dist (x' j) (x'' j) ^ θ ≤ 1 :=
                (Real.rpow_le_rpow dist_nonneg (hdist_x j).le hθ0).trans_eq (Real.one_rpow _)
              have hbase : |σ j| * |f (x' j) - f (x'' j)| ^ (1 - θ) *
                  dist (x' j) (x'' j) ^ θ ≤ 1 := by
                simp only [σ, abs_one, one_mul]
                exact (mul_le_mul_of_nonneg_left hdj_pow
                  (Real.rpow_nonneg (abs_nonneg _) _)).trans (by linarith)
              exact (Real.rpow_le_rpow (by positivity) hbase hr.le).trans_eq (Real.one_rpow _)
        _ = (m : ℝ) := by simp
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (div_pos h1θ hs).le
  have hbound : (m : ℝ) ^ ((1 - θ) / p) ≤ C * (m : ℝ) ^ ((1 - θ) / s) := by
    have hCm := hC m σ x' x''
    rw [hL] at hCm
    exact hCm.trans (mul_le_mul_of_nonneg_left hR hC0)
  have hm_rpow_le : (m : ℝ) ^ α ≤ C := by
    rw [Real.rpow_sub hm_pos, div_le_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
    exact hbound
  have hC1_pos : 0 < C + 1 := by linarith
  have hk_lt_m : (C + 1) ^ (1 / α) < (m : ℝ) := by
    have hkm : (k : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith
    exact hk.trans hkm
  have hC1_lt : C + 1 < (m : ℝ) ^ α := by
    have hpow := Real.rpow_lt_rpow (by positivity) hk_lt_m hα
    rwa [← Real.rpow_mul hC1_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  linarith

/-- At $\theta = 0$, `IsLipPSThetaSummingWith p s 0 C T` coincides with the $(p, s)$-summing
condition using `lipLpNorm p` and `lipWeakLpNorm s` (`main.tex:1290-1300`,
Remark 8). -/
theorem lipPSThetaSumming_zero_iff (p s C : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    IsLipPSThetaSummingWith p s 0 C T ↔
      0 ≤ C ∧ ∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X),
        lipLpNorm p σ (T ∘ x') (T ∘ x'') ≤ C * lipWeakLpNorm s σ x' x'' := by
  change (0 ≤ C ∧ ∀ (m : ℕ) (σ : Fin m → ℝ) (x' x'' : Fin m → X),
      lipLpNorm (p / (1 - 0)) σ (T ∘ x') (T ∘ x'') ≤ C * lipDeltaNorm s 0 σ x' x'') ↔ _
  simp only [sub_zero, div_one, lipDeltaNorm_zero_eq_lipWeakLpNorm]

/-- At $p = s$ and $\theta = 0$, Lipschitz $(p, p, 0)$-summing maps coincide with Farmer–Johnson
Lipschitz $p$-summing maps (`main.tex:1290-1300`, Remark 8). -/
theorem isLipPSThetaSummingWith_self_zero_iff (p C : ℝ) {X Y : PointedMetricSpace}
    (T : LipMap X Y) :
    IsLipPSThetaSummingWith p p 0 C T ↔ IsLipPSummingWith p C T :=
  (lipPSThetaSumming_zero_iff p p C T).trans Iff.rfl

/-- At $p = s$ and $\theta = 0$, $\pi^L_{(p, p, 0)}(T) = \pi^L_p(T)$ (`main.tex:1290-1300`,
Remark 8). -/
theorem lipPSThetaSummingNorm_self_zero_eq (p : ℝ) {X Y : PointedMetricSpace} (T : LipMap X Y) :
    lipPSThetaSummingNorm p p 0 T = lipPSummingNorm p T := by
  change sInf {C : ℝ | IsLipPSThetaSummingWith p p 0 C T} = sInf {C : ℝ | IsLipPSummingWith p C T}
  congr 1; ext C; exact isLipPSThetaSummingWith_self_zero_iff p C T

private lemma lipDeltaNorm_abs {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 1) {X : PointedMetricSpace}
    {m : ℕ} (σ : Fin m → ℝ) (x' x'' : Fin m → X) :
    lipDeltaNorm p θ (fun j ↦ |σ j|) x' x'' = lipDeltaNorm p θ σ x' x'' := by
  refine le_antisymm ?_ ?_
  · rw [lipDeltaNorm_le_iff hp hθ]; intro f
    simpa only [abs_abs] using le_lipDeltaNorm hp hθ σ x' x'' f
  · rw [lipDeltaNorm_le_iff hp hθ]; intro f
    simpa only [abs_abs] using le_lipDeltaNorm hp hθ (fun j ↦ |σ j|) x' x'' f

/-- Equivalence between signed and nonnegative weights in the Lipschitz $(p, \theta)$-summing
condition (`s = p`) (`main.tex:1290-1300`, Remark 8). -/
theorem isLipPThetaSummingWith_iff_nonneg (p θ C : ℝ) (hp : 0 ≤ p) (hθ : θ ≤ 1)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    IsLipPSThetaSummingWith p p θ C T ↔
      0 ≤ C ∧ ∀ (m : ℕ) (lam : Fin m → ℝ), (∀ j, 0 ≤ lam j) → ∀ (x' x'' : Fin m → X),
        lipLpNorm (p / (1 - θ)) lam (T ∘ x') (T ∘ x'') ≤ C * lipDeltaNorm p θ lam x' x'' := by
  refine ⟨fun h ↦ ⟨h.1, fun m lam _ x' x'' ↦ h.2 m lam x' x''⟩, fun h ↦ ⟨h.1, fun m σ x' x'' ↦ ?_⟩⟩
  have h1 := h.2 m (fun j ↦ |σ j|) (fun j ↦ abs_nonneg (σ j)) x' x''
  have hL : lipLpNorm (p / (1 - θ)) (fun j ↦ |σ j|) (T ∘ x') (T ∘ x'') =
      lipLpNorm (p / (1 - θ)) σ (T ∘ x') (T ∘ x'') := by simp [lipLpNorm_eq]
  rwa [hL, lipDeltaNorm_abs hp hθ] at h1

/-- The normed metric nonlinear ideal $[\Pi^L_{(p, \theta)}, \pi^L_{(p, \theta)}]$ of
Lipschitz $(p, \theta)$-summing maps (`s = p`) for $0 < p$ and $0 \le \theta < 1$
(`main.tex:1302-1304`, Corollary 2). -/
@[expose]
def lipPThetaSummingIdeal (p θ : ℝ) (hp : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    NormedMetricNonlinearIdeal :=
  lipPSThetaSummingIdeal p p θ hp le_rfl hθ0 hθ1

@[simp] theorem lipPThetaSummingIdeal_mem (p θ : ℝ) (hp : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (lipPThetaSummingIdeal p θ hp hθ0 hθ1).mem T ↔ IsLipPSThetaSumming p p θ T := by rfl

@[simp] theorem lipPThetaSummingIdeal_mnorm (p θ : ℝ) (hp : 0 < p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (lipPThetaSummingIdeal p θ hp hθ0 hθ1).mnorm T = lipPSThetaSummingNorm p p θ T := rfl

/-- The normed metric nonlinear ideal $[\Pi^L_p, \pi^L_p]$ of Farmer–Johnson Lipschitz
$p$-summing maps for $0 < p$ (`main.tex:1302-1304`, Corollary 2). -/
@[expose]
def lipPSummingMetricIdeal (p : ℝ) (hp : 0 < p) : NormedMetricNonlinearIdeal :=
  lipPThetaSummingIdeal p 0 hp le_rfl zero_lt_one

@[simp] theorem lipPSummingMetricIdeal_mem (p : ℝ) (hp : 0 < p)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (lipPSummingMetricIdeal p hp).mem T ↔ IsLipPSumming p T :=
  exists_congr fun C ↦ isLipPSThetaSummingWith_self_zero_iff p C T

@[simp] theorem lipPSummingMetricIdeal_mnorm (p : ℝ) (hp : 0 < p)
    {X Y : PointedMetricSpace} (T : LipMap X Y) :
    (lipPSummingMetricIdeal p hp).mnorm T = lipPSummingNorm p T :=
  lipPSThetaSummingNorm_self_zero_eq p T

end Papers.arxiv_1806_06060
