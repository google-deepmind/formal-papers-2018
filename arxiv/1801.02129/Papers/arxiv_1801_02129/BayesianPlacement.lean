module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Luo, Yih-Fang Huang, Vijay Gupta,
   "Placement of EV Charging Stations --- Balancing Benefits among Multiple Entities",
   arXiv:1801.02129 (v1), https://arxiv.org/abs/1801.02129, DOI:
   https://doi.org/10.1109/TSG.2015.2508740. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_1801_02129.DemandAndGrid
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spatial Competition, Bertrand First-Order Conditions, and Strategy Decision Hypervolume

Formalization of Section V and Algorithm 1 of Chao Luo, Yih-Fang Huang, and Vijay Gupta,
*Placement of EV Charging Stations---Balancing Benefits among Multiple Entities*
(`arXiv:1801.02129v1`).

## Main declarations

- `Papers.arxiv_1801_02129.bertrandFOCSum`, `hasDerivAt_providerProfit`,
  `bertrandFOC_iff_deriv_eq_zero`: Bertrand competition retail price first-order condition
  $\partial \Pi_k / \partial p_k = \sum_{n=1}^N \sum_{j=1}^L q_n s_{j,k} [\Phi_{j,k}^n +
  (p_k - c_{j,k}) \partial \Phi_{j,k}^n / \partial p_k] = 0$.
- `Papers.arxiv_1801_02129.nonnegTypeSpace`, `strategyExpectedUtility`, `decisionRegion`:
  the nonnegative type orthant $\mathbb{R}_+^L$, expected strategy utility, and the
  hypervolume decision region $\mathcal{H}(l)$.
- `Papers.arxiv_1801_02129.strategyDecisionCondition_iff`,
  `strategyDecisionCondition_binary_iff`: Theorem 1 (Strategy Decision Condition), showing
  that strategy $l$ strictly maximizes expected utility over all $j \ne l$ if and only if
  $\Theta_k \in \mathcal{H}(l)$.
- `Papers.arxiv_1801_02129.convex_decisionRegion`, `pairwiseDisjoint_decisionRegion`,
  `isBestResponse_of_mem_decisionRegion`, `existsUnique_mem_decisionRegion_of_no_ties`:
  convexity, pairwise disjointness, best-response optimality, and generic uniqueness of the
  decision hypervolume partition.
- `Papers.arxiv_1801_02129.algorithmPlacementOptimality_iff`,
  `exists_nonempty_decisionRegion_twoLocations`: Algorithm 1 optimal deployment selection
  and a non-degenerate two-location ($2^L = 4$ strategies) inhabitation witness.

## Source correspondence

- `manuscript.tex` Section V (Eqs. (19)–(21)): Bertrand retail price first-order conditions.
- `manuscript.tex` Section V (Theorem 1 [Strategy Decision Condition], Eqs. (22)–(24)):
  hypervolume decision region $\mathcal{H}(l)$ and proof via hyperplane inequalities.
- `manuscript.tex` Section VI (Algorithm 1, Step 3(b)): optimal deployment strategy
  criterion.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1801_02129

open Finset

/-! ### Bertrand Competition First-Order Conditions (Section V, Eqs. (19)–(21)) -/

/-- First-order derivative expression
$\sum_{n=1}^N \sum_{j=1}^L q_n s_{j,k} \left[\Phi_{j,k}^n + (p_k - c_{j,k})
\frac{\partial \Phi_{j,k}^n}{\partial p_k}\right]$ for provider $k$'s profit $\Pi_k$
with respect to retail price $p_k$. -/
def bertrandFOCSum {N L : ℕ} (q : Fin N → ℝ) (s c : Fin L → ℝ) (p : ℝ)
    (phi phiDeriv : Fin N → Fin L → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ j : Fin L, q n * s j * (phi n j + (p - c j) * phiDeriv n j)

theorem bertrandFOCSum_def {N L : ℕ} (q : Fin N → ℝ) (s c : Fin L → ℝ) (p : ℝ)
    (phi phiDeriv : Fin N → Fin L → ℝ) :
    bertrandFOCSum q s c p phi phiDeriv =
      ∑ n : Fin N, ∑ j : Fin L, q n * s j * (phi n j + (p - c j) * phiDeriv n j) :=
  rfl

/-- Differentiating provider $k$'s profit $\Pi_k(p_k)$ with respect to retail price $p_k$
yields the Bertrand first-order derivative `bertrandFOCSum`. -/
theorem hasDerivAt_providerProfit {N L : ℕ} (q : Fin N → ℝ) (c theta s : Fin L → ℝ)
    (phi : ℝ → Fin N → Fin L → ℝ) (phiDeriv : Fin N → Fin L → ℝ) (p : ℝ)
    (hphi : ∀ (n : Fin N) (j : Fin L), HasDerivAt (fun x ↦ phi x n j) (phiDeriv n j) p) :
    HasDerivAt
      (fun x ↦ providerProfit x (fun j ↦ ∑ n : Fin N, q n * phi x n j) c theta s)
      (bertrandFOCSum q s c p (phi p) phiDeriv)
      p := by
  have hfun :
      (fun x ↦ providerProfit x (fun j ↦ ∑ n : Fin N, q n * phi x n j) c theta s) =
      (fun x ↦
        (∑ j : Fin L, (x - c j) * (∑ n : Fin N, q n * phi x n j) * s j) - dotProduct theta s) := by
    ext x
    rw [providerProfit_def, providerRevenue_eq_sum]
  rw [hfun]
  have hterm : ∀ j : Fin L,
      HasDerivAt (fun x ↦ (x - c j) * (∑ n : Fin N, q n * phi x n j) * s j)
        (((∑ n : Fin N, q n * phi p n j) +
          (p - c j) * (∑ n : Fin N, q n * phiDeriv n j)) * s j)
        p := by
    intro j
    have hdem : HasDerivAt (fun x ↦ ∑ n : Fin N, q n * phi x n j)
        (∑ n : Fin N, q n * phiDeriv n j) p := by
      convert HasDerivAt.sum (u := Finset.univ) fun n _ ↦ (hphi n j).const_mul (q n) using 1
      ext x
      simp
    have hlin : HasDerivAt (fun x ↦ x - c j) 1 p := (hasDerivAt_id p).sub_const (c j)
    have hprod := hlin.mul hdem
    simpa [one_mul] using hprod.mul_const (s j)
  have hsum :
      HasDerivAt (fun x ↦ ∑ j : Fin L, (x - c j) * (∑ n : Fin N, q n * phi x n j) * s j)
        (∑ j : Fin L, ((∑ n : Fin N, q n * phi p n j) +
          (p - c j) * (∑ n : Fin N, q n * phiDeriv n j)) * s j)
        p := by
    convert HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j using 1
    ext x
    simp
  have hderiv_eq :
      (∑ j : Fin L, ((∑ n : Fin N, q n * phi p n j) +
        (p - c j) * (∑ n : Fin N, q n * phiDeriv n j)) * s j) =
      bertrandFOCSum q s c p (phi p) phiDeriv := by
    rw [bertrandFOCSum_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [← hderiv_eq]
  exact hsum.sub_const (dotProduct theta s)

/-- Equivalence between the Bertrand first-order condition (Eqs. (19)–(21)) and vanishing
of the derivative $\partial \Pi_k / \partial p_k = 0$. -/
theorem bertrandFOC_iff_deriv_eq_zero {N L : ℕ} (q : Fin N → ℝ) (c theta s : Fin L → ℝ)
    (phi : ℝ → Fin N → Fin L → ℝ) (phiDeriv : Fin N → Fin L → ℝ) (p : ℝ)
    (hphi : ∀ (n : Fin N) (j : Fin L), HasDerivAt (fun x ↦ phi x n j) (phiDeriv n j) p) :
    bertrandFOCSum q s c p (phi p) phiDeriv = 0 ↔
      deriv (fun x ↦ providerProfit x (fun j ↦ ∑ n : Fin N, q n * phi x n j) c theta s) p = 0 := by
  rw [(hasDerivAt_providerProfit q c theta s phi phiDeriv p hphi).deriv]

/-! ### Bayesian Game Type Space and Strategy Decision Hypervolume (Theorem 1) -/

/-- Nonnegative type orthant $\mathbb{R}_+^L$ of candidate station placement costs
$\Theta_k = [\theta_{1,k}, \dots, \theta_{L,k}]^{\mathrm{T}}$. -/
def nonnegTypeSpace (L : ℕ) : Set (Fin L → ℝ) :=
  {θ : Fin L → ℝ | ∀ j : Fin L, 0 ≤ θ j}

theorem nonnegTypeSpace_def (L : ℕ) :
    nonnegTypeSpace L = {θ : Fin L → ℝ | ∀ j : Fin L, 0 ≤ θ j} :=
  rfl

@[simp]
theorem mem_nonnegTypeSpace_iff {L : ℕ} {θ : Fin L → ℝ} :
    θ ∈ nonnegTypeSpace L ↔ ∀ j : Fin L, 0 ≤ θ j :=
  Iff.rfl

/-- Expected utility $\mathbb{E}[U_{k,l}] = \mathbb{E}[R_{k,l}] - \Theta_k^{\mathrm{T}}
S_{k,l} - w B_{k,l}$ of provider $k$ choosing placement strategy $l$ given type
$\Theta_k$. -/
def strategyExpectedUtility {ι : Type*} {L : ℕ} (expRev gridPen : ι → ℝ) (w : ℝ)
    (S : ι → Fin L → ℝ) (θ : Fin L → ℝ) (l : ι) : ℝ :=
  expRev l - dotProduct θ (S l) - w * gridPen l

theorem strategyExpectedUtility_def {ι : Type*} {L : ℕ} (expRev gridPen : ι → ℝ) (w : ℝ)
    (S : ι → Fin L → ℝ) (θ : Fin L → ℝ) (l : ι) :
    strategyExpectedUtility expRev gridPen w S θ l =
      expRev l - dotProduct θ (S l) - w * gridPen l :=
  rfl

/-- Strategy decision hypervolume
$\mathcal{H}(l) = \{\Theta_k \in \mathbb{R}_+^L : \Theta_k^{\mathrm{T}}(S_{k,j} - S_{k,l})
- (\mathbb{E}R_{k,j} - \mathbb{E}R_{k,l}) + w(B_{k,j} - B_{k,l}) > 0,\ \forall j \ne l\}$
in which placement strategy $l$ strictly dominates every alternative strategy $j \ne l$. -/
def decisionRegion {ι : Type*} {L : ℕ} (S : ι → Fin L → ℝ) (expRev gridPen : ι → ℝ)
    (w : ℝ) (l : ι) : Set (Fin L → ℝ) :=
  {θ ∈ nonnegTypeSpace L |
    ∀ j : ι, j ≠ l →
      0 < dotProduct θ (S j - S l) - (expRev j - expRev l) + w * (gridPen j - gridPen l)}

theorem decisionRegion_def {ι : Type*} {L : ℕ} (S : ι → Fin L → ℝ) (expRev gridPen : ι → ℝ)
    (w : ℝ) (l : ι) :
    decisionRegion S expRev gridPen w l =
      {θ ∈ nonnegTypeSpace L |
        ∀ j : ι, j ≠ l →
          0 < dotProduct θ (S j - S l) - (expRev j - expRev l) + w * (gridPen j - gridPen l)} :=
  rfl

@[simp]
theorem mem_decisionRegion_iff {ι : Type*} {L : ℕ} {S : ι → Fin L → ℝ}
    {expRev gridPen : ι → ℝ} {w : ℝ} {l : ι} {θ : Fin L → ℝ} :
    θ ∈ decisionRegion S expRev gridPen w l ↔
      θ ∈ nonnegTypeSpace L ∧
        ∀ j : ι, j ≠ l →
          0 < dotProduct θ (S j - S l) - (expRev j - expRev l) + w * (gridPen j - gridPen l) :=
  Iff.rfl

/-- **Theorem 1 (Strategy Decision Condition)**: For any type vector $\Theta_k \in
\mathbb{R}_+^L$, placement policy $l$ yields strictly higher expected utility than every
other policy $j \ne l$ if and only if $\Theta_k \in \mathcal{H}(l)$. -/
theorem strategyDecisionCondition_iff {ι : Type*} {L : ℕ} (S : ι → Fin L → ℝ)
    (expRev gridPen : ι → ℝ) (w : ℝ) {θ : Fin L → ℝ} (hθ : θ ∈ nonnegTypeSpace L) (l : ι) :
    (∀ j : ι, j ≠ l →
      strategyExpectedUtility expRev gridPen w S θ j <
        strategyExpectedUtility expRev gridPen w S θ l) ↔
      θ ∈ decisionRegion S expRev gridPen w l := by
  rw [mem_decisionRegion_iff]
  refine ⟨fun hopt ↦ ⟨hθ, fun j hjl ↦ ?_⟩, fun ⟨_, hreg⟩ j hjl ↦ ?_⟩
  · have hlt := hopt j hjl
    rw [strategyExpectedUtility_def, strategyExpectedUtility_def] at hlt
    rw [dotProduct_sub]
    linarith
  · have hpos := hreg j hjl
    rw [dotProduct_sub] at hpos
    rw [strategyExpectedUtility_def, strategyExpectedUtility_def]
    linarith

/-- Specialization of Theorem 1 to the $2^L$ binary placement policies indexed by
`Fin (2 ^ L)`. -/
theorem strategyDecisionCondition_binary_iff {L : ℕ} (S : Fin (2 ^ L) → Fin L → ℝ)
    (expRev gridPen : Fin (2 ^ L) → ℝ) (w : ℝ) {θ : Fin L → ℝ}
    (hθ : θ ∈ nonnegTypeSpace L) (l : Fin (2 ^ L)) :
    (∀ j : Fin (2 ^ L), j ≠ l →
      strategyExpectedUtility expRev gridPen w S θ j <
        strategyExpectedUtility expRev gridPen w S θ l) ↔
      θ ∈ decisionRegion S expRev gridPen w l :=
  strategyDecisionCondition_iff S expRev gridPen w hθ l

/-! ### Geometric and Game-Theoretic Properties of Decision Hypervolumes -/

/-- Each decision hypervolume $\mathcal{H}(l)$ is a convex subset of the type space
$\mathbb{R}^L$, being the intersection of $\mathbb{R}_+^L$ with open affine half-spaces. -/
theorem convex_decisionRegion {ι : Type*} {L : ℕ} (S : ι → Fin L → ℝ)
    (expRev gridPen : ι → ℝ) (w : ℝ) (l : ι) :
    Convex ℝ (decisionRegion S expRev gridPen w l) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  rw [mem_decisionRegion_iff] at h₁ h₂ ⊢
  refine ⟨fun j ↦ ?_, fun j hjl ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.1 j)) (mul_nonneg hb (h₂.1 j))
  · let d : Fin L → ℝ := S j - S l
    let c : ℝ := (expRev j - expRev l) - w * (gridPen j - gridPen l)
    have hdot : dotProduct (a • θ₁ + b • θ₂) d =
        a * dotProduct θ₁ d + b * dotProduct θ₂ d := by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hc1 : c < dotProduct θ₁ d := by
      have := h₁.2 j hjl
      dsimp [c, d]
      linarith
    have hc2 : c < dotProduct θ₂ d := by
      have := h₂.2 j hjl
      dsimp [c, d]
      linarith
    have hcomb : c < a * dotProduct θ₁ d + b * dotProduct θ₂ d := by
      by_cases ha0 : a = 0
      · subst ha0
        simp only [zero_add] at hab
        subst hab
        simpa using hc2
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1' : a * c < a * dotProduct θ₁ d := mul_lt_mul_of_pos_left hc1 hapos
        have h2' : b * c ≤ b * dotProduct θ₂ d := mul_le_mul_of_nonneg_left hc2.le hb
        calc
          c = (a + b) * c := by rw [hab, one_mul]
          _ = a * c + b * c := add_mul a b c
          _ < a * dotProduct θ₁ d + b * dotProduct θ₂ d := add_lt_add_of_lt_of_le h1' h2'
    dsimp [c, d] at hcomb
    linarith

/-- Decision hypervolumes $\mathcal{H}(l_1)$ and $\mathcal{H}(l_2)$ for distinct placement
strategies $l_1 \ne l_2$ are pairwise disjoint. -/
theorem pairwiseDisjoint_decisionRegion {ι : Type*} {L : ℕ} (S : ι → Fin L → ℝ)
    (expRev gridPen : ι → ℝ) (w : ℝ) {l₁ l₂ : ι} (hne : l₁ ≠ l₂) :
    Disjoint (decisionRegion S expRev gridPen w l₁) (decisionRegion S expRev gridPen w l₂) := by
  rw [Set.disjoint_left]
  intro θ h₁ h₂
  have hgt₁ := ((strategyDecisionCondition_iff S expRev gridPen w h₁.1 l₁).mpr h₁) l₂ hne.symm
  have hgt₂ := ((strategyDecisionCondition_iff S expRev gridPen w h₂.1 l₂).mpr h₂) l₁ hne
  linarith

/-- If $\Theta_k \in \mathcal{H}(l)$, then strategy $l$ is a unilateral best response for
provider $k$ against any profile $x$ in any 3-player game whose expected payoff to provider $k$
equals `strategyExpectedUtility`. -/
theorem isBestResponse_of_mem_decisionRegion {ι : Type*} {L : ℕ}
    (u : Fin 3 → (Fin 3 → ι) → ℝ) (S : ι → Fin L → ℝ) (expRev gridPen : ι → ℝ) (w : ℝ)
    (k : Fin 3) (x : Fin 3 → ι) {θ : Fin L → ℝ} {l : ι}
    (hu : ∀ y : Fin 3 → ι, u k y = strategyExpectedUtility expRev gridPen w S θ (y k))
    (hmem : θ ∈ decisionRegion S expRev gridPen w l) :
    ∀ z : ι, u k (Function.update x k z) ≤ u k (Function.update x k l) := by
  intro z
  rw [hu, hu]
  simp only [Function.update_self]
  by_cases hzl : z = l
  · subst hzl
    exact le_rfl
  · exact ((strategyDecisionCondition_iff S expRev gridPen w hmem.1 l).mpr hmem z hzl).le

/-- Whenever $\Theta_k \in \mathbb{R}_+^L$ has no ties in expected utility between distinct
strategies in a nonempty finite strategy set, $\Theta_k$ belongs to a unique decision
hypervolume $\mathcal{H}(l)$. -/
theorem existsUnique_mem_decisionRegion_of_no_ties {ι : Type*} [Finite ι] [Nonempty ι]
    {L : ℕ} (S : ι → Fin L → ℝ) (expRev gridPen : ι → ℝ) (w : ℝ)
    {θ : Fin L → ℝ} (hθ : θ ∈ nonnegTypeSpace L)
    (htie : ∀ j l : ι, j ≠ l →
      strategyExpectedUtility expRev gridPen w S θ j ≠
        strategyExpectedUtility expRev gridPen w S θ l) :
    ∃! l : ι, θ ∈ decisionRegion S expRev gridPen w l := by
  cases nonempty_fintype ι
  obtain ⟨l, _, hlmax⟩ :=
    Finset.exists_max_image Finset.univ (strategyExpectedUtility expRev gridPen w S θ)
      Finset.univ_nonempty
  refine ⟨l, ?_, fun l' hl' ↦ ?_⟩
  · dsimp only
    rw [← strategyDecisionCondition_iff S expRev gridPen w hθ l]
    intro j hjl
    exact lt_of_le_of_ne (hlmax j (Finset.mem_univ j)) (htie j l hjl)
  · by_contra hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_decisionRegion S expRev gridPen w hne) hl'
      ((strategyDecisionCondition_iff S expRev gridPen w hθ l).mp
        (fun j hjl ↦ lt_of_le_of_ne (hlmax j (Finset.mem_univ j)) (htie j l hjl)))

/-! ### Algorithm 1 Deployment Selection and Non-Vacuity Witness -/

/-- Characterization of Algorithm 1 Step 3(b): choosing $l^*$ to maximize
$R_{k,l} - \Theta_k^{\mathrm{T}} S_{k,l}$ coincides with maximizing expected utility under
zero grid-disturbance weight $w = 0$. -/
theorem algorithmPlacementOptimality_iff {ι : Type*} {L : ℕ} (R gridPen : ι → ℝ)
    (S : ι → Fin L → ℝ) (θ : Fin L → ℝ) (lStar : ι) :
    (∀ l : ι, R l - dotProduct θ (S l) ≤ R lStar - dotProduct θ (S lStar)) ↔
      ∀ l : ι,
        strategyExpectedUtility R gridPen 0 S θ l ≤
          strategyExpectedUtility R gridPen 0 S θ lStar := by
  simp [strategyExpectedUtility_def]

/-- Intended-domain non-vacuity witness: for $L = 2$ candidate locations and all $2^2 = 4$
binary placement strategies (`IsPlacementPolicy`), distinct positive revenues and grid
penalties with $w = 1/2 > 0$, the decision hypervolume $\mathcal{H}(1)$ contains the
strictly positive cost vector $\Theta = (1, 2) \in \mathbb{R}_+^2$. -/
theorem exists_nonempty_decisionRegion_twoLocations :
    ∃ (S : Fin (2 ^ 2) → Fin 2 → ℝ) (expRev gridPen : Fin (2 ^ 2) → ℝ)
      (w : ℝ) (θ : Fin 2 → ℝ),
      0 < w ∧
      (∀ m : Fin (2 ^ 2), IsPlacementPolicy (S m)) ∧
      (∀ j : Fin 2, 0 < θ j) ∧
      θ ∈ decisionRegion S expRev gridPen w 1 := by
  let S : Fin 4 → Fin 2 → ℝ := ![
    ![0, 0],
    ![1, 0],
    ![0, 1],
    ![1, 1]
  ]
  let expRev : Fin 4 → ℝ := ![0, 5, 4, 6]
  let gridPen : Fin 4 → ℝ := ![0, 2, 2, 4]
  let θ : Fin 2 → ℝ := ![1, 2]
  refine ⟨S, expRev, gridPen, 1 / 2, θ, by norm_num, ?_, ?_, ?_⟩
  · intro m j
    fin_cases m <;> fin_cases j <;> simp [S]
  · intro j
    fin_cases j <;> norm_num [θ]
  · rw [mem_decisionRegion_iff]
    refine ⟨fun j ↦ ?_, fun j hjl ↦ ?_⟩
    · fin_cases j <;> norm_num [θ]
    · fin_cases j
      · norm_num [S, expRev, gridPen, θ, dotProduct]
      · exact absurd rfl hjl
      · norm_num [S, expRev, gridPen, θ, dotProduct]
      · norm_num [S, expRev, gridPen, θ, dotProduct]

end Papers.arxiv_1801_02129
