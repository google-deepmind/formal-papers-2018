module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Bansode, Sharad Jadhav, Mukesh
   Patil, Navdeep Singh, "On a Potential Game-theoretic Approach to Event-triggered Distributed
   Resource Allocation", arXiv:1807.08679v1, https://arxiv.org/abs/1807.08679v1. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Population Simplex, Quadratic Potential Games, and Distributed Resource Allocation

Formalizes Section 2 of Bansode, Jadhav, Patil, and Singh (`arXiv:1807.08679v1`):
1. The population state simplex
   $\Delta = \{p \in \mathbb{R}^V_+ : \sum_{i \in V} p_i = P_{\mathrm{tot}}\}$ (Eq. (1))
   and its scaling bridge to `Convexity.StdSimplex ℝ V`.
2. Strictly concave quadratic potential games $S(p) = -\frac{1}{2} p^\top \Pi p + b^\top p + c$
   with symmetric positive definite $\Pi > 0$, fitness vector $f(p) = \nabla S(p) = -\Pi p + b$,
   exact quadratic Taylor expansion, Fréchet differentiability, and strict concavity.
3. The distributed resource allocation problem (Eq. (2)) maximizing global utility
   $U(p) = \sum_{i \in V} u_i(p_i)$ over $\Delta$, showing that uniform fitness
   $f_i(p^*) = f_j(p^*)$ characterizes the unique global maximizer on $\Delta$.

## Main declarations

- `populationSimplex` (`_def`, `mem_populationSimplex_iff`, `nonneg_of_mem_populationSimplex`,
  `le_total_of_mem_populationSimplex`, `populationSimplex_eq_range_stdSimplex`,
  `nonempty_populationSimplex`)
- `quadraticPotential` (`_def`), `quadraticFitness` (`_def`, `_apply`)
- `quadraticPotential_sub_eq`, `hasFDerivAt_quadraticPotential`,
  `quadraticPotential_strict_concave_bound`, `isMaxOn_quadraticPotential_of_equal_fitness`
- `separableUtility` (`_def`, `separableUtility_eq_quadraticPotential`, `posDef_diagonal_of_pos`)

## Source correspondence

`ieee_temp.tex` (`arXiv:1807.08679v1`):
- Section 2.2 (Eq. (1)): `populationSimplex`, `quadraticPotential`, `quadraticFitness`,
  `hasFDerivAt_quadraticPotential`.
- Section 2.3 (Eq. (2)): `separableUtility`, `isMaxOn_quadraticPotential_of_equal_fitness`.

## Formalization notes

Uses the normalized quadratic coefficient $-\frac{1}{2} p^\top \Pi p$ matching
$\nabla(\nabla S(p)) = -\Pi$ in Eq. (9) and $\dot{f}_i(p) = -\pi_{ii}\dot{p}_i$ in Eq. (13).
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_1807_08679

/-! ### Population State Simplex -/

/-- The population state simplex
$\Delta = \{p \in \mathbb{R}^V_+ : \sum_{i \in V} p_i = P_{\mathrm{tot}}\}$
from Eq. (1). -/
def populationSimplex (V : Type*) [Fintype V] (P_tot : ℝ) : Set (V → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i : V, p i = P_tot}

section Simplex

variable {V : Type*} [Fintype V]

/-- Definitional expansion of `populationSimplex`. -/
theorem populationSimplex_def (P_tot : ℝ) :
    populationSimplex V P_tot = {p | (∀ i, 0 ≤ p i) ∧ ∑ i : V, p i = P_tot} := rfl

/-- Membership characterization for `populationSimplex`. -/
@[simp, grind =]
theorem mem_populationSimplex_iff {P_tot : ℝ} {p : V → ℝ} :
    p ∈ populationSimplex V P_tot ↔ (∀ i, 0 ≤ p i) ∧ ∑ i : V, p i = P_tot := Iff.rfl

/-- Every coordinate of a point in `populationSimplex V P_tot` is nonnegative. -/
theorem nonneg_of_mem_populationSimplex {P_tot : ℝ} {p : V → ℝ}
    (hp : p ∈ populationSimplex V P_tot) (i : V) : 0 ≤ p i :=
  hp.1 i

/-- Every coordinate of a point in `populationSimplex V P_tot` is bounded above by `P_tot`. -/
theorem le_total_of_mem_populationSimplex {P_tot : ℝ} {p : V → ℝ}
    (hp : p ∈ populationSimplex V P_tot) (i : V) : p i ≤ P_tot := by
  calc
    p i ≤ ∑ j : V, p j :=
      Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
    _ = P_tot := hp.2

/-- When `0 < P_tot`, `populationSimplex V P_tot` is the image of `Convexity.StdSimplex ℝ V`
under scaling by `P_tot`. -/
theorem populationSimplex_eq_range_stdSimplex {P_tot : ℝ} (hP : 0 < P_tot) :
    populationSimplex V P_tot =
      Set.range (fun x : Convexity.StdSimplex ℝ V ↦ fun i : V ↦ P_tot * x.weights i) := by
  classical
  ext p
  simp only [mem_populationSimplex_iff, Set.mem_range]
  constructor
  · rintro ⟨hnonneg, hsum⟩
    let w : V →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ P_tot⁻¹ * p i)
    have hw_apply : ∀ i : V, w i = P_tot⁻¹ * p i := fun i ↦
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j ↦ P_tot⁻¹ * p j)) i
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
      rw [hw_apply]
      exact mul_nonneg (inv_nonneg.mpr hP.le) (hnonneg i)
    have hw_sum : w.sum (fun _ r ↦ r) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [hw_apply, ← Finset.mul_sum, hsum, inv_mul_cancel₀ hP.ne']
    refine ⟨⟨w, hw_nonneg, hw_sum⟩, ?_⟩
    ext i
    simp only [hw_apply, ← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]
  · rintro ⟨x, rfl⟩
    refine ⟨fun i ↦ mul_nonneg hP.le (x.nonneg i), ?_⟩
    have hx_sum : ∑ i : V, x.weights i = 1 := by
      have h1 := x.3
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
    simp only [← Finset.mul_sum, hx_sum, mul_one]

/-- On a nonempty finite strategy set with `0 ≤ P_tot`, `populationSimplex V P_tot` is nonempty. -/
theorem nonempty_populationSimplex [Nonempty V] {P_tot : ℝ} (hP : 0 ≤ P_tot) :
    (populationSimplex V P_tot).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine ⟨fun i ↦ if i = i₀ then P_tot else 0, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hP
    · exact le_rfl
  · simp

end Simplex

/-! ### Quadratic Potential Games and Fitness Vector -/

section QuadraticPotential

variable {V : Type*} [Fintype V]

/-- Strictly concave quadratic potential function $S(p) = -\frac{1}{2} p^\top \Pi p + b^\top p + c$
for a population game with symmetric positive definite interaction matrix `P`. -/
noncomputable def quadraticPotential (P : Matrix V V ℝ) (b : V → ℝ) (c : ℝ) (p : V → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (p ⬝ᵥ (P *ᵥ p)) + b ⬝ᵥ p + c

/-- Definitional expansion of `quadraticPotential`. -/
theorem quadraticPotential_def (P : Matrix V V ℝ) (b : V → ℝ) (c : ℝ) (p : V → ℝ) :
    quadraticPotential P b c p = -(1 / 2 : ℝ) * (p ⬝ᵥ (P *ᵥ p)) + b ⬝ᵥ p + c := rfl

/-- Fitness (marginal payoff) vector $f(p) = \nabla S(p) = -\Pi p + b$ associated with
`quadraticPotential P b c`. -/
def quadraticFitness (P : Matrix V V ℝ) (b : V → ℝ) (p : V → ℝ) : V → ℝ :=
  -(P *ᵥ p) + b

/-- Definitional expansion of `quadraticFitness`. -/
theorem quadraticFitness_def (P : Matrix V V ℝ) (b : V → ℝ) (p : V → ℝ) :
    quadraticFitness P b p = -(P *ᵥ p) + b := rfl

/-- Coordinate evaluation of `quadraticFitness`. -/
@[simp, grind =]
theorem quadraticFitness_apply (P : Matrix V V ℝ) (b : V → ℝ) (p : V → ℝ) (i : V) :
    quadraticFitness P b p i = -(P *ᵥ p) i + b i := rfl

private lemma dotProduct_mulVec_comm_of_isSymm {P : Matrix V V ℝ} (hP : P.IsSymm)
    (u v : V → ℝ) : u ⬝ᵥ (P *ᵥ v) = (P *ᵥ u) ⬝ᵥ v := by
  calc
    u ⬝ᵥ (P *ᵥ v) = (u ᵥ* P) ⬝ᵥ v := dotProduct_mulVec u P v
    _ = (Pᵀ *ᵥ u) ⬝ᵥ v := by rw [mulVec_transpose]
    _ = (P *ᵥ u) ⬝ᵥ v := by rw [hP.eq]

/-- Exact quadratic expansion of `quadraticPotential P b c` around `p` when `P` is symmetric:
$S(q) - S(p) = f(p)^\top (q - p) - \frac{1}{2} (q - p)^\top \Pi (q - p)$. -/
theorem quadraticPotential_sub_eq {P : Matrix V V ℝ} (hP : P.IsSymm) (b : V → ℝ) (c : ℝ)
    (p q : V → ℝ) :
    quadraticPotential P b c q - quadraticPotential P b c p =
      quadraticFitness P b p ⬝ᵥ (q - p) - (1 / 2 : ℝ) * ((q - p) ⬝ᵥ (P *ᵥ (q - p))) := by
  set h : V → ℝ := q - p
  have hq : q = p + h := by
    ext i
    simp [h]
  have hquad : q ⬝ᵥ (P *ᵥ q) =
      p ⬝ᵥ (P *ᵥ p) + 2 * ((P *ᵥ p) ⬝ᵥ h) + h ⬝ᵥ (P *ᵥ h) := by
    rw [hq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_comm_of_isSymm hP p h, dotProduct_comm h (P *ᵥ p)]
    ring
  have hlin : b ⬝ᵥ q = b ⬝ᵥ p + b ⬝ᵥ h := by
    rw [hq, dotProduct_add]
  have hfit : quadraticFitness P b p ⬝ᵥ h = -((P *ᵥ p) ⬝ᵥ h) + b ⬝ᵥ h := by
    rw [quadraticFitness_def, add_dotProduct, neg_dotProduct]
  rw [quadraticPotential_def, quadraticPotential_def, hquad, hlin, hfit]
  ring

/-- Linear functional $h \mapsto v^\top h$ bundled as a continuous linear map on `V → ℝ`. -/
noncomputable def dotProductCLM (v : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ v ⬝ᵥ h
      map_add' := fun h₁ h₂ ↦ dotProduct_add v h₁ h₂
      map_smul' := fun r h ↦ by simp [dotProduct_smul] }

/-- Evaluation of `dotProductCLM`. -/
@[simp, grind =]
theorem dotProductCLM_apply (v h : V → ℝ) : dotProductCLM v h = v ⬝ᵥ h := rfl

private lemma abs_dotProduct_mulVec_le (P : Matrix V V ℝ) (h : V → ℝ) :
    |h ⬝ᵥ (P *ᵥ h)| ≤ (∑ i : V, ∑ j : V, |P i j|) * ‖h‖ ^ 2 := by
  calc
    |h ⬝ᵥ (P *ᵥ h)| = |∑ i : V, ∑ j : V, P i j * (h i * h j)| := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ ≤ ∑ i : V, ∑ j : V, |P i j * (h i * h j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : V, ∑ j : V, |P i j| * ‖h‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc
        |h i| * |h j| ≤ ‖h‖ * ‖h‖ :=
          mul_le_mul (norm_le_pi_norm h i) (norm_le_pi_norm h j) (abs_nonneg _) (norm_nonneg h)
        _ = ‖h‖ ^ 2 := (sq ‖h‖).symm
    _ = (∑ i : V, ∑ j : V, |P i j|) * ‖h‖ ^ 2 := by
      simp_rw [← Finset.sum_mul]

/-- When `P` is symmetric, the Fréchet derivative of `quadraticPotential P b c` at `p`
is `dotProductCLM (quadraticFitness P b p)`, verifying $f(p) = \nabla S(p)$. -/
theorem hasFDerivAt_quadraticPotential {P : Matrix V V ℝ} (hP : P.IsSymm) (b : V → ℝ) (c : ℝ)
    (p : V → ℝ) :
    HasFDerivAt (quadraticPotential P b c) (dotProductCLM (quadraticFitness P b p)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set C : ℝ := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, |P i j|
  have hC : 0 ≤ C := by
    dsimp only [C]
    refine mul_nonneg (by norm_num) ?_
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbound : ∀ h : V → ℝ,
      ‖quadraticPotential P b c (p + h) - quadraticPotential P b c p -
        dotProductCLM (quadraticFitness P b p) h‖ ≤ (C * ‖h‖) * ‖h‖ := by
    intro h
    have hexp := quadraticPotential_sub_eq hP b c p (p + h)
    have hsub : p + h - p = h := add_sub_cancel_left p h
    rw [hsub] at hexp
    rw [Real.norm_eq_abs, hexp, dotProductCLM_apply]
    have hsimp :
        quadraticFitness P b p ⬝ᵥ h - (1 / 2 : ℝ) * (h ⬝ᵥ (P *ᵥ h)) -
          quadraticFitness P b p ⬝ᵥ h = -(1 / 2 : ℝ) * (h ⬝ᵥ (P *ᵥ h)) := by ring
    rw [hsimp, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * |h ⬝ᵥ (P *ᵥ h)|
          ≤ (1 / 2 : ℝ) * ((∑ i : V, ∑ j : V, |P i j|) * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le P h) (by norm_num)
      _ = (C * ‖h‖) * ‖h‖ := by
            dsimp only [C]
            ring
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  by_cases hC0 : C = 0
  · filter_upwards with h
    have hb := hbound h
    rw [hC0, zero_mul, zero_mul] at hb
    exact hb.trans (mul_nonneg hε.le (norm_nonneg h))
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [Metric.ball_mem_nhds (0 : V → ℝ) (div_pos hε hCpos)] with h hh
    rw [mem_ball_zero_iff] at hh
    have hCh : C * ‖h‖ ≤ ε := (lt_div_iff₀' hCpos).mp hh |>.le
    exact (hbound h).trans (mul_le_mul_of_nonneg_right hCh (norm_nonneg h))

/-- Strict concavity inequality for `quadraticPotential P b c` when `P` is positive definite:
$S(q) < S(p) + f(p)^\top (q - p)$ for every $q \ne p$. -/
theorem quadraticPotential_strict_concave_bound {P : Matrix V V ℝ} (hP : P.PosDef)
    (b : V → ℝ) (c : ℝ) {p q : V → ℝ} (hpq : q ≠ p) :
    quadraticPotential P b c q <
      quadraticPotential P b c p + quadraticFitness P b p ⬝ᵥ (q - p) := by
  have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq
  have hpos : 0 < (q - p) ⬝ᵥ (P *ᵥ (q - p)) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hne
  have hsymm : P.IsSymm := hP.isHermitian.isSymm
  have hexp := quadraticPotential_sub_eq hsymm b c p q
  linarith

/-- KKT / marginal-fitness optimality for distributed resource allocation (Eq. (2)):
if $\Pi > 0$ and all agents have identical fitness at $p^* \in \Delta$, then $p^*$ is the unique
global maximizer of `quadraticPotential P b c` over `populationSimplex V P_tot`. -/
theorem isMaxOn_quadraticPotential_of_equal_fitness {P : Matrix V V ℝ} (hP : P.PosDef)
    (b : V → ℝ) (c P_tot : ℝ) {p_star : V → ℝ} (hp_star : p_star ∈ populationSimplex V P_tot)
    (heq : ∀ i j : V, quadraticFitness P b p_star i = quadraticFitness P b p_star j) :
    IsMaxOn (quadraticPotential P b c) (populationSimplex V P_tot) p_star := by
  intro q hq
  by_cases hqp : q = p_star
  · subst hqp
    exact le_rfl
  · have hzero : quadraticFitness P b p_star ⬝ᵥ (q - p_star) = 0 := by
      by_cases hneV : Nonempty V
      · obtain ⟨i₀⟩ := hneV
        set f₀ : ℝ := quadraticFitness P b p_star i₀
        have hdot : quadraticFitness P b p_star ⬝ᵥ (q - p_star) =
            f₀ * (∑ i : V, q i - ∑ i : V, p_star i) := by
          simp only [dotProduct, Pi.sub_apply]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [heq i i₀]
        rw [hdot, hq.2, hp_star.2, sub_self, mul_zero]
      · have : IsEmpty V := not_nonempty_iff.mp hneV
        simp [dotProduct]
    have hlt := quadraticPotential_strict_concave_bound hP b c hqp
    rw [hzero, add_zero] at hlt
    exact hlt.le

end QuadraticPotential

/-! ### Separable Diagonal Utility Formulation -/

section SeparableUtility

variable {V : Type*}

/-- Separable global utility $U(p) = \sum_{i \in V} (-\frac{1}{2} \pi_i p_i^2 + b_i p_i + c_i)$
for the distributed resource allocation problem in Section 2.3. -/
noncomputable def separableUtility [Fintype V] (π b c p : V → ℝ) : ℝ :=
  ∑ i : V, (-(1 / 2 : ℝ) * π i * p i ^ 2 + b i * p i + c i)

/-- Definitional expansion of `separableUtility`. -/
theorem separableUtility_def [Fintype V] (π b c p : V → ℝ) :
    separableUtility π b c p = ∑ i : V, (-(1 / 2 : ℝ) * π i * p i ^ 2 + b i * p i + c i) := rfl

/-- `separableUtility π b c` equals `quadraticPotential (Matrix.diagonal π) b (∑ i, c i)`. -/
theorem separableUtility_eq_quadraticPotential [Fintype V] [DecidableEq V] (π b c p : V → ℝ) :
    separableUtility π b c p =
      quadraticPotential (Matrix.diagonal π) b (∑ i : V, c i) p := by
  simp only [separableUtility_def, quadraticPotential_def, dotProduct, mulVec_diagonal,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A diagonal matrix with strictly positive diagonal entries is positive definite. -/
theorem posDef_diagonal_of_pos [Finite V] [DecidableEq V] {π : V → ℝ} (hπ : ∀ i : V, 0 < π i) :
    let _ := Fintype.ofFinite V
    (Matrix.diagonal π).PosDef := by
  let _ := Fintype.ofFinite V
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isSymm_diagonal π, fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  simp only [dotProduct, mulVec_diagonal, star_trivial]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have : 0 ≤ π i * (x i ^ 2) := mul_nonneg (hπ i).le (sq_nonneg (x i))
    linarith
  · have : 0 < π i₀ * (x i₀ ^ 2) := mul_pos (hπ i₀) (sq_pos_of_ne_zero hi₀)
    linarith

end SeparableUtility

end Papers.arxiv_1807_08679
