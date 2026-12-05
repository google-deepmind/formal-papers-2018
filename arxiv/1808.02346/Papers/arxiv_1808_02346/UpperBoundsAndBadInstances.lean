module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Mário de Oliveira Filho, Frank
   Vallentin, "On the integrality gap of the maximum-cut semidefinite programming relaxation in
   fixed dimension", arXiv:1808.02346v3, https://arxiv.org/abs/1808.02346, DOI:
   https://doi.org/10.19086/da.14164. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import Papers.arxiv_1808_02346.Defs
public import Papers.arxiv_1808_02346.Discretization
public import Papers.arxiv_1808_02346.Reynolds

import PaperLib.Analysis.MvPolynomial.Schoenberg

/-!
# Linear Programming Upper Bounds and Asymptotic Bad Instances for Fixed-Dimension Max-Cut

Formalizes Section 4 (`oliveira2020.tex`, lines 963–1040) and Subsection 4.1 (lines 1101–1204) of
de Oliveira Filho and Vallentin, *On the integrality gap of the maximum-cut semidefinite
programming relaxation in fixed dimension* (`arXiv:1808.02346v3`, *Discrete Analysis* 2020:10):

* **Section 4**: valid constraints for $\mathrm{CUT}_\square(U)$ and Schoenberg spherical
  Gegenbauer translation (Eq. (17), `IsValidCutConstraint`, `sphericalGegenbauerConstraintCoeff`,
  `validCutConstraint_tsum_ge`), primal/dual LP relaxations Eq. (18) and Eq. (19)
  (`IsRelaxPrimalFeasible`, `IsRelaxDualFeasible`, `relaxDualObj`), bridge from Eq. (4)
  (`isRelaxPrimalFeasible_of_isMainFeasible`), weak duality (`relaxPrimal_le_relaxDual`), and
  dual upper bounds (`isMainFeasible_le_relaxDualObj`).
* **Subsection 4.1**: refining sphere partitions (`IsPartitionRefinement`,
  `RefiningSpherePartitionSeq`, `exists_refiningSpherePartitionSeq`), monotonicity and bounds of
  $\mathrm{SDP}_d(A_z^m)$ (`sdp_partitionWeightMatrix_mono_of_refinement`,
  `sdp_partitionWeightMatrix_le_two_sum`, `eventually_sdp_partitionWeightMatrix_pos`), asymptotic
  convergence Eq. (20) (`tendsto_sdp_ratio_partitionWeightMatrix`,
  `tendsto_sdp_ratio_le_relaxDualObj`), and bad instances
  (`exists_bad_instance_of_relaxDualFeasible`, `integralityRatio_le_relaxDualObj`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_1808_02346

/-! ### 1. Valid constraints for $\mathrm{CUT}_\square(U)$ and Schoenberg parameterization -/

/-- A real matrix $Z \colon U \times U \to \mathbb{R}$ and scalar $\beta \in \mathbb{R}$ form a
valid linear constraint for $\mathrm{CUT}_\square(U)$ if
$\sum_{x, y \in U} Z(x, y) M(x, y) \ge \beta$ for every $M \in \mathrm{CUT}_\square(U)$. -/
def IsValidCutConstraint {U : Type*} [Fintype U] (Z : U → U → ℝ) (β : ℝ) : Prop :=
  ∀ M ∈ cutPolytope U, ∑ x : U, ∑ y : U, Z x y * M x y ≥ β

/-- The degree-$k$ spherical Gegenbauer coefficient
$r_k = \sum_{x, y \in U} Z(x, y) P_k^{(n)}(\langle u(x), u(y) \rangle)$ associated to a constraint
matrix $Z \colon U \times U \to \mathbb{R}$ and spherical embedding $u \colon U \to S^{n-1}$. -/
def sphericalGegenbauerConstraintCoeff {n : ℕ} {U : Type*} [Fintype U]
    (Z : U → U → ℝ) (u : U → UnitSphere n) (k : ℕ) : ℝ :=
  ∑ x : U, ∑ y : U,
    Z x y * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
      ⟪(u x : EuclideanSpace ℝ (Fin n)), (u y : EuclideanSpace ℝ (Fin n))⟫

private lemma exists_unitSphere_pair_inner_eq {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ x₀ x₁ : UnitSphere n,
      ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (x₁ : EuclideanSpace ℝ (Fin n))⟫ = t := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hnorm0 : ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  let v₁ : EuclideanSpace ℝ (Fin n) :=
    t • EuclideanSpace.single i₀ 1 + Real.sqrt (1 - t ^ 2) • EuclideanSpace.single i₁ 1
  have hnorm1 : ‖v₁‖ = 1 := by
    have hsq : ‖v₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left, PiLp.single_apply, hi01, hi01.symm, ↓reduceIte,
        RCLike.conj_to_real]
      have := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2]); nlinarith
    nlinarith [norm_nonneg v₁]
  refine ⟨⟨EuclideanSpace.single i₀ 1, mem_sphere_zero_iff_norm.mpr hnorm0⟩,
    ⟨v₁, mem_sphere_zero_iff_norm.mpr hnorm1⟩, ?_⟩
  simp only [v₁, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left,
    PiLp.single_apply, hi01, ↓reduceIte, RCLike.conj_to_real, mul_one, mul_zero, add_zero]

private lemma abs_eval_sphericalGegenbauerPoly_le_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.sphericalGegenbauerPoly ℝ n k).eval t| ≤ 1 := by
  obtain ⟨x₀, x₁, hinner⟩ := exists_unitSphere_pair_inner_eq hn ht
  have hinner' : ⟪(x₁ : EuclideanSpace ℝ (Fin n)), (x₀ : EuclideanSpace ℝ (Fin n))⟫ = t :=
    (real_inner_comm _ _).trans hinner
  have hpsd := (InnerProductSpace.isPosSemidefKernel_iff_forall_fin _).mp
    (InnerProductSpace.isPosSemidefKernel_sphericalGegenbauerPoly hn k) 2 ![x₀, x₁]
  have h1 := hpsd.dotProduct_mulVec_nonneg ![1, 1]
  have h2 := hpsd.dotProduct_mulVec_nonneg ![1, -1]
  have hd (x : UnitSphere n) : (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
      ⟪(x : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫ = 1 := by
    rw [UnitSphere.inner_self_coe, Polynomial.eval_one_sphericalGegenbauerPoly ℝ hn k]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial, hd, hinner, hinner'] at h1 h2
  rw [abs_le]; constructor <;> linarith

private lemma summable_mul_eval_sphericalGegenbauerPoly {n : ℕ} (hn : 2 ≤ n)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hsumm : Summable a)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun k ↦ a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t) := by
  refine Summable.of_norm_bounded hsumm fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha k)]
  exact mul_le_of_le_one_right (ha k) (abs_eval_sphericalGegenbauerPoly_le_one hn k ht)

private lemma summable_mul_sphericalGegenbauerConstraintCoeff {n : ℕ} (hn : 2 ≤ n)
    {U : Type*} [Fintype U] (Z : U → U → ℝ) (u : U → UnitSphere n)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hsumm : Summable a) :
    Summable (fun k ↦ a k * sphericalGegenbauerConstraintCoeff Z u k) := by
  refine (summable_sum fun x (_ : x ∈ Finset.univ) ↦ summable_sum fun y (_ : y ∈ Finset.univ) ↦
    (summable_mul_eval_sphericalGegenbauerPoly hn ha hsumm
      (UnitSphere.inner_mem_Icc (u x) (u y))).mul_left (Z x y)).congr fun k ↦ ?_
  simp only [sphericalGegenbauerConstraintCoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Translation of a valid cut-polytope constraint $(Z, \beta)$ on a finite nonempty set $U$ to the
Schoenberg spherical Gegenbauer expansion (Eq. (17)) of a kernel
$K \in \mathrm{CUT}_\square(S^{n-1})$ for $n \ge 2$. -/
theorem validCutConstraint_tsum_ge {n : ℕ} (hn : 2 ≤ n)
    {K : UnitSphere n → UnitSphere n → ℝ} (hK : K ∈ sphereCutPolytope n)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hsumm : Summable a)
    (hK_ser : ∀ x y : UnitSphere n,
      K x y = ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
    {U : Type*} [Fintype U] [Nonempty U] {Z : U → U → ℝ} {β : ℝ}
    (hZ : IsValidCutConstraint Z β) (u : U → UnitSphere n) :
    ∑' k, a k * sphericalGegenbauerConstraintCoeff Z u k ≥ β := by
  have hM := hZ (Matrix.of fun x y ↦ K (u x) (u y))
    (sample_mem_cutPolytope_of_mem_sphereCutPolytope hK u)
  simp only [Matrix.of_apply] at hM
  have hterm (x y : U) : Summable (fun k ↦ Z x y *
      (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(u x : EuclideanSpace ℝ (Fin n)), (u y : EuclideanSpace ℝ (Fin n))⟫)) :=
    (summable_mul_eval_sphericalGegenbauerPoly hn ha hsumm
      (UnitSphere.inner_mem_Icc (u x) (u y))).mul_left (Z x y)
  have heq : (∑ x : U, ∑ y : U, Z x y * K (u x) (u y)) =
      ∑' k, a k * sphericalGegenbauerConstraintCoeff Z u k := by
    simp_rw [hK_ser, ← tsum_mul_left]
    have hinner_swap : (∑ x : U, ∑ y : U, ∑' k, Z x y *
        (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
          ⟪(u x : EuclideanSpace ℝ (Fin n)), (u y : EuclideanSpace ℝ (Fin n))⟫)) =
        ∑ x : U, ∑' k, ∑ y : U, Z x y *
          (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
            ⟪(u x : EuclideanSpace ℝ (Fin n)), (u y : EuclideanSpace ℝ (Fin n))⟫) :=
      Finset.sum_congr rfl fun x _ ↦ (Summable.tsum_finsetSum fun y _ ↦ hterm x y).symm
    rw [hinner_swap, ← Summable.tsum_finsetSum fun x _ ↦ summable_sum fun y _ ↦ hterm x y]
    refine tsum_congr fun k ↦ ?_
    simp only [sphericalGegenbauerConstraintCoeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  exact hM.trans_eq heq

/-! ### 2. Primal LP relaxation (Eq. (18)), dual LP (Eq. (19)), and weak duality -/

/-- Feasibility of $(a, \alpha)$ for the infinite-variable primal linear program
Eq. (18) over inner products $I \subseteq [-1, 1]$ and valid cut-polytope
constraints $(r_j, \beta_j)_{j \in \iota}$. -/
def IsRelaxPrimalFeasible {ι : Type*} (n : ℕ) (I : Finset ℝ)
    (r : ι → ℕ → ℝ) (β : ι → ℝ) (a : ℕ → ℝ) (α : ℝ) : Prop :=
  (∀ k, 0 ≤ a k) ∧ Summable a ∧ (∑' k, a k = 1) ∧
    (∀ t ∈ I, α * (1 - t) + ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t ≤ 1) ∧
    (∀ j : ι, Summable (fun k ↦ a k * r j k) ∧ ∑' k, a k * r j k ≥ β j)

private lemma exists_schoenberg_of_mem_sphereCutPolytope {n : ℕ} (hn : 2 ≤ n)
    {K : UnitSphere n → UnitSphere n → ℝ} (hK : K ∈ sphereCutPolytope n)
    (hK_inv : IsOrthoInvariant n K) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable a ∧ (∑' k, a k = 1) ∧
      ∀ x y : UnitSphere n,
        K x y = ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
          ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ := by
  have hpsd : InnerProductSpace.IsPosSemidefKernel K :=
    (InnerProductSpace.isPosSemidefKernel_def K).mpr fun m hm x ↦
      posSemidef_of_mem_cutPolytope (hK.2 m x hm)
  have hinv : InnerProductSpace.IsOrthoInvariantKernel K :=
    (InnerProductSpace.isOrthoInvariantKernel_def K).mpr fun U x y ↦ hK_inv U x y
  obtain ⟨a, ha, hsumm, hser⟩ := (InnerProductSpace.schoenberg_iff hn K).mp ⟨hK.1, hpsd, hinv⟩
  obtain ⟨x₀⟩ := UnitSphere.nonempty (by omega : 1 ≤ n)
  have hsum1 : ∑' k, a k = 1 := by
    rw [InnerProductSpace.tsum_schoenberg_coeff_eq_apply_self hn hser x₀,
      diag_eq_one_of_mem_sphereCutPolytope hK x₀]
  exact ⟨a, ha, hsumm, hsum1, hser⟩

private lemma schoenberg_series_at_stdVecs {n : ℕ} (hn : 2 ≤ n)
    {K : UnitSphere n → UnitSphere n → ℝ} (hK_inv : IsOrthoInvariant n K) {a : ℕ → ℝ}
    (hser : ∀ x y : UnitSphere n,
      K x y = ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    K (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) =
      ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t := by
  obtain ⟨x₀, x₁, hinner⟩ := exists_unitSphere_pair_inner_eq hn ht
  have hprof : kernelProfile n K t = K (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) :=
    dite_eq_left ⟨hn, ht⟩
  rw [← hprof, ← hinner]
  exact (kernelProfile_inner_eq hn hK_inv x₀ x₁).symm.trans (hser x₀ x₁)

/-- If $n \ge 2$, $(K, \alpha)$ is feasible for Eq. (4), $I \subseteq [-1, 1]$, and
each $(r_j, \beta_j)$ arises from a valid cut-polytope constraint $(Z_j, \beta_j)$ on a finite
nonempty set $U_j$ embedded via $u_j \colon U_j \to S^{n-1}$, then the Schoenberg coefficients $a$
of $K$ satisfy `IsRelaxPrimalFeasible`. -/
theorem isRelaxPrimalFeasible_of_isMainFeasible {ι : Type*}
    {U : ι → Type*} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] {n : ℕ} (hn : 2 ≤ n)
    {K : UnitSphere n → UnitSphere n → ℝ} {α : ℝ} (hfeas : IsMainFeasible n K α)
    {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1)
    (Z : ∀ j, U j → U j → ℝ) (u : ∀ j, U j → UnitSphere n) (β : ι → ℝ)
    (hZ : ∀ j, IsValidCutConstraint (Z j) (β j)) :
    ∃ a : ℕ → ℝ,
      IsRelaxPrimalFeasible n I
        (fun j ↦ sphericalGegenbauerConstraintCoeff (Z j) (u j)) β a α := by
  obtain ⟨a, ha, hsumm, hsum1, hser⟩ :=
    exists_schoenberg_of_mem_sphereCutPolytope hn hfeas.1 hfeas.2.1
  refine ⟨a, ha, hsumm, hsum1, fun t htI ↦ ?_, fun j ↦ ?_⟩
  · have ht := hI htI
    have hprof : kernelProfile n K t = K (stdSphereVec₀ hn) (stdSphereVec₁ hn ht) :=
      dite_eq_left ⟨hn, ht⟩
    have hmain := hfeas.2.2 t ht
    rw [hprof, schoenberg_series_at_stdVecs hn hfeas.2.1 hser ht] at hmain
    linarith
  · exact ⟨summable_mul_sphericalGegenbauerConstraintCoeff hn (Z j) (u j) ha hsumm,
      validCutConstraint_tsum_ge hn hfeas.1 ha hsumm hser (hZ j) (u j)⟩

/-- Feasibility of $(\lambda, z, y)$ for the dual linear program Eq. (19). -/
def IsRelaxDualFeasible {ι : Type*} [Fintype ι] (n : ℕ) (I : Finset ℝ)
    (r : ι → ℕ → ℝ) (lam : ℝ) (z : ℝ → ℝ) (y : ι → ℝ) : Prop :=
  (∀ t ∈ I, 0 ≤ z t) ∧ (∀ j : ι, 0 ≤ y j) ∧ (∑ t ∈ I, z t * (1 - t) = 1) ∧
    (∀ k : ℕ, 0 ≤ lam + ∑ t ∈ I, z t * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t -
      ∑ j : ι, y j * r j k)

/-- Objective value $\lambda + \sum_{t \in I} z(t) - \sum_{j \in \iota} y(j) \beta(j)$ of the dual
linear program Eq. (19). -/
def relaxDualObj {ι : Type*} [Fintype ι] (I : Finset ℝ) (β : ι → ℝ)
    (lam : ℝ) (z : ℝ → ℝ) (y : ι → ℝ) : ℝ :=
  lam + ∑ t ∈ I, z t - ∑ j : ι, y j * β j

private lemma nonneg_tsum_dual_pairing {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1)
    {r : ι → ℕ → ℝ} {β : ι → ℝ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hsumm : Summable a) (hsum1 : ∑' k, a k = 1)
    (hr : ∀ j : ι, Summable (fun k ↦ a k * r j k) ∧ ∑' k, a k * r j k ≥ β j)
    {lam : ℝ} {z : ℝ → ℝ} {y : ι → ℝ}
    (hD : IsRelaxDualFeasible n I r lam z y) :
    0 ≤ lam + (∑ t ∈ I, z t *
      (∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t)) - ∑ j : ι, y j * β j := by
  obtain ⟨_, hy_nn, _, hD_k⟩ := hD
  have hP_summ : ∀ t ∈ I,
      Summable (fun k ↦ a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t) :=
    fun t htI ↦ summable_mul_eval_sphericalGegenbauerPoly hn ha hsumm (hI htI)
  have hterm1 : Summable (fun k ↦ a k * lam) := hsumm.mul_right lam
  have hterm2 : Summable (fun k ↦
      ∑ t ∈ I, z t * (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t)) :=
    summable_sum fun t htI ↦ (hP_summ t htI).mul_left (z t)
  have hterm3 : Summable (fun k ↦ ∑ j : ι, y j * (a k * r j k)) :=
    summable_sum fun j _ ↦ (hr j).1.mul_left (y j)
  have hdiff_summ : Summable (fun k ↦ a k * lam +
      (∑ t ∈ I, z t * (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t)) -
      ∑ j : ι, y j * (a k * r j k)) := (hterm1.add hterm2).sub hterm3
  have hnonneg : 0 ≤ ∑' k, (a k * lam +
      (∑ t ∈ I, z t * (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t)) -
      ∑ j : ι, y j * (a k * r j k)) := by
    refine tsum_nonneg fun k ↦ ?_
    have heq : a k * lam +
        (∑ t ∈ I, z t * (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t)) -
        ∑ j : ι, y j * (a k * r j k) =
        a k * (lam + ∑ t ∈ I, z t * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t -
          ∑ j : ι, y j * r j k) := by
      have ht1 : (∑ t ∈ I, z t * (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t)) =
          a k * ∑ t ∈ I, z t * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      have hj1 : (∑ j : ι, y j * (a k * r j k)) = a k * ∑ j : ι, y j * r j k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [ht1, hj1]; ring
    rw [heq]; exact mul_nonneg (ha k) (hD_k k)
  rw [Summable.tsum_sub (hterm1.add hterm2) hterm3, hterm1.tsum_add hterm2,
    tsum_mul_right, hsum1, one_mul,
    Summable.tsum_finsetSum fun t htI ↦ (hP_summ t htI).mul_left (z t),
    Summable.tsum_finsetSum fun j _ ↦ (hr j).1.mul_left (y j)] at hnonneg
  have hsum_t : (∑ t ∈ I, ∑' k, z t * (a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t)) =
      ∑ t ∈ I, z t * ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t :=
    Finset.sum_congr rfl fun t _ ↦ tsum_mul_left
  have hsum_j : (∑ j : ι, ∑' k, y j * (a k * r j k)) = ∑ j : ι, y j * ∑' k, a k * r j k :=
    Finset.sum_congr rfl fun j _ ↦ tsum_mul_left
  rw [hsum_t, hsum_j] at hnonneg
  have hy_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hr j).2 (hy_nn j)
  linarith

/-- **Weak duality** between Eq. (18) and Eq. (19): for $n \ge 2$
and $I \subseteq [-1, 1]$, any primal-feasible $(a, \alpha)$ and dual-feasible $(\lambda, z, y)$
satisfy $\alpha \le \lambda + \sum_{t \in I} z(t) - \sum_{j \in \iota} y(j) \beta(j)$. -/
theorem relaxPrimal_le_relaxDual {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1)
    {r : ι → ℕ → ℝ} {β : ι → ℝ} {a : ℕ → ℝ} {α : ℝ}
    (hP : IsRelaxPrimalFeasible n I r β a α)
    {lam : ℝ} {z : ℝ → ℝ} {y : ι → ℝ}
    (hD : IsRelaxDualFeasible n I r lam z y) :
    α ≤ relaxDualObj I β lam z y := by
  obtain ⟨ha, hsumm, hsum1, hP_I, hP_R⟩ := hP
  have hpair := nonneg_tsum_dual_pairing hn hI ha hsumm hsum1 hP_R hD
  have hz_sum := Finset.sum_le_sum fun t htI ↦
    (mul_le_mul_of_nonneg_left (hP_I t htI) (hD.1 t htI)).trans_eq (mul_one _)
  have hexp : (∑ t ∈ I, z t *
      (α * (1 - t) + ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t)) =
      α + ∑ t ∈ I, z t * ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : (∑ t ∈ I, z t * (α * (1 - t))) = α * ∑ t ∈ I, z t * (1 - t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [h1, hD.2.2.1, mul_one]
  unfold relaxDualObj; linarith

/-- Every feasible value $\alpha$ of Eq. (4) is bounded above by the objective value
of any dual-feasible solution $(\lambda, z, y)$ of Eq. (19). -/
theorem isMainFeasible_le_relaxDualObj {ι : Type*} [Fintype ι]
    {U : ι → Type*} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] {n : ℕ} (hn : 2 ≤ n)
    {K : UnitSphere n → UnitSphere n → ℝ} {α : ℝ} (hfeas : IsMainFeasible n K α)
    {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1)
    {Z : ∀ j, U j → U j → ℝ} {u : ∀ j, U j → UnitSphere n} {β : ι → ℝ}
    (hZ : ∀ j, IsValidCutConstraint (Z j) (β j)) {lam : ℝ} {z : ℝ → ℝ} {y : ι → ℝ}
    (hD : IsRelaxDualFeasible n I
      (fun j ↦ sphericalGegenbauerConstraintCoeff (Z j) (u j)) lam z y) :
    α ≤ relaxDualObj I β lam z y :=
  let ⟨_, ha⟩ := isRelaxPrimalFeasible_of_isMainFeasible hn hfeas hI Z u β hZ
  relaxPrimal_le_relaxDual hn hI ha hD

/-! ### 3. Constructing bad instances (Subsection 4.1) -/

/-- Partition $P'$ refines $P$ if every cell of $P'$ is contained in some cell of $P$. -/
def IsPartitionRefinement {n m' m : ℕ}
    (P' : Fin m' → Set (UnitSphere n)) (P : Fin m → Set (UnitSphere n)) : Prop :=
  ∀ i' : Fin m', ∃ i : Fin m, P' i' ⊆ P i

/-- A refining sequence $(\mathcal{P}_m)_{m \ge 0}$ of finite measurable partitions of $S^{n-1}$
into nonempty cells whose maximum inner-product oscillation tends to $0$. -/
structure RefiningSpherePartitionSeq (n : ℕ) where
  /-- Number of cells in the $m$-th partition. -/
  card : ℕ → ℕ
  /-- Cells of the $m$-th partition of $S^{n-1}$. -/
  part : (m : ℕ) → Fin (card m) → Set (UnitSphere n)
  /-- Each $\mathcal{P}_m$ is a finite measurable partition of $S^{n-1}$. -/
  isSpherePartition : ∀ m, IsSpherePartition (part m)
  /-- Every cell of every $\mathcal{P}_m$ is nonempty. -/
  nonempty_cell : ∀ m (i : Fin (card m)), (part m i).Nonempty
  /-- $\mathcal{P}_{m+1}$ refines $\mathcal{P}_m$ for every $m \ge 0$. -/
  refines : ∀ m, IsPartitionRefinement (part (m + 1)) (part m)
  /-- Inner-product oscillation across pairs of cells vanishes as $m \to \infty$. -/
  vanishing_osc : ∀ ε > 0, ∃ M, ∀ m ≥ M,
    ∀ (i j : Fin (card m)) (x x' : UnitSphere n), x ∈ part m i → x' ∈ part m i →
      ∀ (y y' : UnitSphere n), y ∈ part m j → y' ∈ part m j →
        |⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ -
          ⟪(x' : EuclideanSpace ℝ (Fin n)), (y' : EuclideanSpace ℝ (Fin n))⟫| ≤ ε

/-- Transitivity of refinement along indices $m_1 \le m_2$. -/
theorem RefiningSpherePartitionSeq.refines_of_le {n : ℕ} (seq : RefiningSpherePartitionSeq n)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    IsPartitionRefinement (seq.part m₂) (seq.part m₁) := by
  induction m₂, h using Nat.le_induction with
  | base => exact fun i ↦ ⟨i, Subset.rfl⟩
  | succ k _ ih =>
    intro i₂
    obtain ⟨i₁, hi₁⟩ := seq.refines k i₂
    obtain ⟨i₀, hi₀⟩ := ih i₁
    exact ⟨i₀, hi₁.trans hi₀⟩

private structure FinSpherePart (n : ℕ) where
  card : ℕ
  part : Fin card → Set (UnitSphere n)
  isPart : IsSpherePartition part
  nonempty : ∀ i, (part i).Nonempty
  oscBound : ℝ
  osc : ∀ (i j : Fin card) (x x' : UnitSphere n), x ∈ part i → x' ∈ part i →
    ∀ (y y' : UnitSphere n), y ∈ part j → y' ∈ part j →
      |⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫ -
        ⟪(x' : EuclideanSpace ℝ (Fin n)), (y' : EuclideanSpace ℝ (Fin n))⟫| ≤ oscBound

private noncomputable def commonRefinePart {n : ℕ} (A B : FinSpherePart n) : FinSpherePart n := by
  classical
  let ι := { p : Fin A.card × Fin B.card // (A.part p.1 ∩ B.part p.2).Nonempty }
  let φ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun k ↦ A.part (φ k).1.1 ∩ B.part (φ k).1.2,
    ⟨fun k ↦ (A.isPart.1 _).inter (B.isPart.1 _), ?_, ?_⟩, fun k ↦ (φ k).2, B.oscBound,
    fun _ _ x x' hx hx' y y' hy hy' ↦ B.osc _ _ x x' hx.2 hx'.2 y y' hy.2 hy'.2⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hne : (φ i).1 ≠ (φ j).1 := fun h ↦ hij (φ.injective (Subtype.ext h))
    by_cases h1 : (φ i).1.1 = (φ j).1.1
    · exact Set.disjoint_left.mp (B.isPart.2.1 fun h2 ↦ hne (Prod.ext h1 h2)) hxi.2 hxj.2
    · exact Set.disjoint_left.mp (A.isPart.2.1 h1) hxi.1 hxj.1
  · ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (A.isPart.2.2.symm ▸ Set.mem_univ x) with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp (B.isPart.2.2.symm ▸ Set.mem_univ x) with ⟨j, hj⟩
    exact ⟨φ.symm ⟨(i, j), ⟨x, hi, hj⟩⟩, by simpa using ⟨hi, hj⟩⟩

/-- Existence of a refining sequence of finite measurable partitions of $S^{n-1}$ with vanishing
inner-product oscillation for every $n \ge 1$. -/
theorem exists_refiningSpherePartitionSeq {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (RefiningSpherePartitionSeq n) := by
  let mkPart (ε : ℝ) (hε : 0 < ε) : FinSpherePart n :=
    have h := exists_spherePartition_inner_osc hn hε
    ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.1, ε, h.choose_spec.choose_spec.2.2⟩
  let step : ℕ → FinSpherePart n := Nat.rec (mkPart 1 zero_lt_one)
    (fun m prev ↦ commonRefinePart prev (mkPart (1 / ((m : ℝ) + 2)) (by positivity)))
  refine ⟨⟨fun m ↦ (step m).card, fun m ↦ (step m).part, fun m ↦ (step m).isPart,
    fun m ↦ (step m).nonempty, fun m _ ↦ ⟨_, Set.inter_subset_left⟩, fun ε hε ↦ ?_⟩⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M + 1, fun m hm i j x x' hx hx' y y' hy hy' ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  have hosc := (step (1 + k)).osc i j x x' hx hx' y y' hy hy'
  have hb : (step (1 + k)).oscBound = 1 / ((k : ℝ) + 2) := by rw [add_comm 1 k]; rfl
  rw [hb] at hosc
  have hM' : 1 / ε < (M : ℝ) := hM; rw [div_lt_iff₀ hε] at hM'
  have hkm : (M : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show M ≤ k + 1 by omega)
  exact hosc.trans ((div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr (by nlinarith))

private lemma pairwiseDisjoint_inter_orbitCell {n m : ℕ} {P : Fin m → Set (UnitSphere n)}
    (hP : IsSpherePartition P) (u v : UnitSphere n) (S : Finset (Fin m × Fin m)) :
    (S : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun p ↦ orbitCell n u (P p.1) ∩ orbitCell n v (P p.2)) := by
  intro p _ q _ hpq
  change Disjoint _ _; rw [Set.disjoint_left]
  intro T hTp hTq
  by_cases h1 : p.1 = q.1
  · exact Set.disjoint_left.mp
      (pairwise_disjoint_orbitCell v hP.2.1 fun h2 ↦ hpq (Prod.ext h1 h2)) hTp.2 hTq.2
  · exact Set.disjoint_left.mp (pairwise_disjoint_orbitCell u hP.2.1 h1) hTp.1 hTq.1

private lemma fiber_iUnion_eq {n m' m : ℕ}
    {P' : Fin m' → Set (UnitSphere n)} (hP' : IsSpherePartition P')
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P)
    {parent : Fin m' → Fin m} (hparent : ∀ i', P' i' ⊆ P (parent i')) (i : Fin m) :
    P i = ⋃ i' ∈ Finset.univ.filter (fun i' : Fin m' ↦ parent i' = i), P' i' := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨i', hp, hi'⟩ ↦ hp ▸ hparent i' hi'⟩
  rcases Set.mem_iUnion.mp (hP'.2.2.symm ▸ Set.mem_univ x) with ⟨i', hi'⟩
  exact ⟨i', by by_contra hne; exact Set.disjoint_left.mp (hP.2.1 hne) (hparent i' hi') hx, hi'⟩

/-- Monotonicity of $\mathrm{SDP}_d(A_z)$ under partition refinement: if $P'$ refines $P$, then
$\mathrm{SDP}_d(A_z(P)) \le \mathrm{SDP}_d(A_z(P'))$ for every $d \ge 1$. -/
theorem sdp_partitionWeightMatrix_mono_of_refinement {n m' m d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {P' : Fin m' → Set (UnitSphere n)} (hP' : IsSpherePartition P')
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P)
    (href : IsPartitionRefinement P' P)
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ) :
    sdp d (partitionWeightMatrix hn P I ht z) ≤
      sdp d (partitionWeightMatrix hn P' I ht z) := by
  choose parent hparent using href
  let F (i : Fin m) : Finset (Fin m') := Finset.univ.filter (fun i' : Fin m' ↦ parent i' = i)
  have hcell_sum (u v : UnitSphere n) (i j : Fin m) :
      (orthoHaar n (orbitCell n u (P i) ∩ orbitCell n v (P j))).toReal =
        ∑ i' ∈ F i, ∑ j' ∈ F j,
          (orthoHaar n (orbitCell n u (P' i') ∩ orbitCell n v (P' j'))).toReal := by
    have hunion : orbitCell n u (P i) ∩ orbitCell n v (P j) =
        ⋃ p ∈ F i ×ˢ F j, (orbitCell n u (P' p.1) ∩ orbitCell n v (P' p.2)) := by
      ext T
      change ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv u ∈ P i ∧
          (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv v ∈ P j) ↔
        T ∈ ⋃ p ∈ F i ×ˢ F j, (orbitCell n u (P' p.1) ∩ orbitCell n v (P' p.2))
      rw [fiber_iUnion_eq hP' hP hparent i, fiber_iUnion_eq hP' hP hparent j]
      simp only [Set.mem_iUnion, Finset.mem_product, exists_prop]
      exact ⟨fun ⟨⟨i', hi', h1⟩, ⟨j', hj', h2⟩⟩ ↦ ⟨(i', j'), ⟨hi', hj'⟩, h1, h2⟩,
        fun ⟨⟨i', j'⟩, ⟨hi', hj'⟩, h1, h2⟩ ↦ ⟨⟨i', hi', h1⟩, ⟨j', hj', h2⟩⟩⟩
    rw [hunion, measure_biUnion_finset (pairwiseDisjoint_inter_orbitCell hP' u v _) fun p _ ↦
        (measurableSet_orbitCell u (hP'.1 p.1)).inter (measurableSet_orbitCell v (hP'.1 p.2)),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.sum_product]
  have hmat_sum (i j : Fin m) :
      partitionWeightMatrix hn P I ht z i j =
        ∑ i' ∈ F i, ∑ j' ∈ F j, partitionWeightMatrix hn P' I ht z i' j' := by
    change ∑ t ∈ I.attach, z t.1 *
        (orthoHaar n (orbitCell n (stdSphereVec₀ hn) (P i) ∩
          orbitCell n (stdSphereVec₁ hn (ht t.1 t.2)) (P j))).toReal =
      ∑ i' ∈ F i, ∑ j' ∈ F j, ∑ t ∈ I.attach, z t.1 *
        (orthoHaar n (orbitCell n (stdSphereVec₀ hn) (P' i') ∩
          orbitCell n (stdSphereVec₁ hn (ht t.1 t.2)) (P' j'))).toReal
    simp_rw [hcell_sum, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
  obtain ⟨f, hf⟩ := exists_eq_sdp hd (partitionWeightMatrix hn P I ht z)
  let f' : Fin m' → UnitSphere d := fun i' ↦ f (parent i')
  have hobj_eq :
      ∑ i : Fin m, ∑ j : Fin m, partitionWeightMatrix hn P I ht z i j *
        (1 - ⟪(f i : EuclideanSpace ℝ (Fin d)), (f j : EuclideanSpace ℝ (Fin d))⟫) =
      ∑ i' : Fin m', ∑ j' : Fin m', partitionWeightMatrix hn P' I ht z i' j' *
        (1 - ⟪(f' i' : EuclideanSpace ℝ (Fin d)), (f' j' : EuclideanSpace ℝ (Fin d))⟫) := by
    simp_rw [hmat_sum, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := parent) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := parent) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' hj' ↦ ?_
    simp [f', (Finset.mem_filter.mp hi').2, (Finset.mem_filter.mp hj').2]
  rw [← hf, hobj_eq]; exact le_sdp d (partitionWeightMatrix hn P' I ht z) f'

private lemma sum_partitionWeightMatrix_eq {n m : ℕ} (hn : 2 ≤ n)
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P)
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, partitionWeightMatrix hn P I ht z i j = ∑ t ∈ I, z t := by
  have hprob (u v : UnitSphere n) :
      ∑ i : Fin m, ∑ j : Fin m,
        (orthoHaar n (orbitCell n u (P i) ∩ orbitCell n v (P j))).toReal = 1 := by
    let C (p : Fin m × Fin m) := orbitCell n u (P p.1) ∩ orbitCell n v (P p.2)
    have hC_univ : (⋃ p ∈ Finset.univ, C p) = Set.univ := by
      ext T; change T ∈ ⋃ p ∈ Finset.univ, C p ↔ True
      simp only [C, Finset.mem_univ, Set.mem_iUnion, Set.mem_inter_iff, exists_true_left, iff_true]
      rcases Set.mem_iUnion.mp (hP.2.2.symm ▸ Set.mem_univ
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv u)) with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp (hP.2.2.symm ▸ Set.mem_univ
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv v)) with ⟨j, hj⟩
      exact ⟨(i, j), hi, hj⟩
    have h1 : (∑ p : Fin m × Fin m, orthoHaar n (C p)) = 1 := by
      rw [← measure_biUnion_finset (pairwiseDisjoint_inter_orbitCell hP u v Finset.univ) fun p _ ↦
        (measurableSet_orbitCell u (hP.1 p.1)).inter (measurableSet_orbitCell v (hP.1 p.2)),
        hC_univ]
      exact measure_univ
    rw [← Fintype.sum_prod_type (fun p ↦ (orthoHaar n (C p)).toReal),
      ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), h1, ENNReal.toReal_one]
  let w (t : { x // x ∈ I }) (i j : Fin m) : ℝ :=
    (orthoHaar n (orbitCell n (stdSphereVec₀ hn) (P i) ∩
      orbitCell n (stdSphereVec₁ hn (ht t.1 t.2)) (P j))).toReal
  change ∑ i : Fin m, ∑ j : Fin m, ∑ t ∈ I.attach, z t.1 * w t i j = ∑ t ∈ I, z t
  have hswap : (∑ i : Fin m, ∑ j : Fin m, ∑ t ∈ I.attach, z t.1 * w t i j) =
      ∑ t ∈ I.attach, z t.1 * ∑ i : Fin m, ∑ j : Fin m, w t i j := by
    calc (∑ i : Fin m, ∑ j : Fin m, ∑ t ∈ I.attach, z t.1 * w t i j)
        = ∑ i : Fin m, ∑ t ∈ I.attach, ∑ j : Fin m, z t.1 * w t i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ t ∈ I.attach, ∑ i : Fin m, ∑ j : Fin m, z t.1 * w t i j := Finset.sum_comm
      _ = ∑ t ∈ I.attach, z t.1 * ∑ i : Fin m, ∑ j : Fin m, w t i j :=
          Finset.sum_congr rfl fun t _ ↦
            (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm).trans
              (Finset.mul_sum _ _ _).symm
  rw [hswap]; exact (Finset.sum_congr rfl fun t _ ↦ by dsimp [w]; rw [hprob, mul_one]).trans
    (Finset.sum_attach I z)

/-- Uniform upper bound $\mathrm{SDP}_d(A_z(P)) \le 2 \sum_{t \in I} z(t)$ for $d \ge 1$. -/
theorem sdp_partitionWeightMatrix_le_two_sum {n m d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {P : Fin m → Set (UnitSphere n)} (hP : IsSpherePartition P)
    (I : Finset ℝ) (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) {z : ℝ → ℝ} (hz : ∀ t ∈ I, 0 ≤ z t) :
    sdp d (partitionWeightMatrix hn P I ht z) ≤ 2 * ∑ t ∈ I, z t := by
  obtain ⟨f, hf⟩ := exists_eq_sdp hd (partitionWeightMatrix hn P I ht z)
  rw [← hf]
  calc ∑ i : Fin m, ∑ j : Fin m, partitionWeightMatrix hn P I ht z i j *
        (1 - ⟪(f i : EuclideanSpace ℝ (Fin d)), (f j : EuclideanSpace ℝ (Fin d))⟫)
      ≤ ∑ i : Fin m, ∑ j : Fin m, partitionWeightMatrix hn P I ht z i j * 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (UnitSphere.one_sub_inner_le_two (f i) (f j))
            (partitionWeightMatrix_nonneg hn P I ht hz i j)
    _ = 2 * ∑ t ∈ I, z t := by
        simp_rw [mul_comm (partitionWeightMatrix hn P I ht z _ _) 2, ← Finset.mul_sum,
          sum_partitionWeightMatrix_eq hn hP I ht z]

/-- Eventual strict positivity of $\mathrm{SDP}_1(A_z^m)$ and $\mathrm{SDP}_n(A_z^m)$ along a
refining partition sequence when $I \subseteq [-1, 1)$, $z \ge 0$ on $I$, and $z(t_0) > 0$ for
some $t_0 \in I$. -/
theorem eventually_sdp_partitionWeightMatrix_pos {n : ℕ} (hn : 2 ≤ n)
    (seq : RefiningSpherePartitionSeq n) {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1)
    (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) {z : ℝ → ℝ} (hz : ∀ t ∈ I, 0 ≤ z t)
    (hz_pos : ∃ t ∈ I, 0 < z t) :
    ∃ M, ∀ m ≥ M, 0 < sdp 1 (partitionWeightMatrix hn (seq.part m) I ht z) ∧
      0 < sdp n (partitionWeightMatrix hn (seq.part m) I ht z) := by
  obtain ⟨t₀, ht₀, hzt₀⟩ := hz_pos
  let tmax : ℝ := I.sup' ⟨t₀, ht₀⟩ id
  have htmax_lt : tmax < 1 := (Finset.sup'_lt_iff _).mpr fun t htI ↦ (hI htI).2
  let δ : ℝ := (1 - tmax) / 2
  obtain ⟨M, hM⟩ := seq.vanishing_osc δ (by dsimp [δ]; linarith)
  have hα_pos : 0 < integralityRatio n :=
    lt_of_lt_of_le (lt_trans (by positivity) two_div_pi_lt_alphaGW) (alphaGW_le_integralityRatio hn)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hosc := sdp_ge_of_inner_osc hn (seq.isSpherePartition m) (seq.nonempty_cell m)
    (hM m hm) I ht z hz
  have hsdpn : 0 < sdp n (partitionWeightMatrix hn (seq.part m) I ht z) := by
    have hterm_nn : ∀ t ∈ I, 0 ≤ z t * ((1 - t) - δ) := fun t htI ↦
      mul_nonneg (hz t htI)
        (by have ht_le : t ≤ tmax := Finset.le_sup' id htI; dsimp [δ]; linarith)
    have ht₀_pos : 0 < z t₀ * ((1 - t₀) - δ) :=
      mul_pos hzt₀ (by have ht_le : t₀ ≤ tmax := Finset.le_sup' id ht₀; dsimp [δ]; linarith)
    exact lt_of_lt_of_le (lt_of_lt_of_le ht₀_pos (Finset.single_le_sum hterm_nn ht₀)) hosc
  exact ⟨lt_of_lt_of_le (mul_pos hα_pos hsdpn)
    (integralityRatio_mul_sdp_le_sdp_one (by omega)
      (partitionWeightMatrix_nonneg hn (seq.part m) I ht hz)), hsdpn⟩

/-- Along a refining sequence of sphere partitions with vanishing oscillation, the ratio
$\mathrm{SDP}_1(A_z^m) / \mathrm{SDP}_n(A_z^m)$ converges to a positive limit as $m \to \infty$. -/
theorem tendsto_sdp_ratio_partitionWeightMatrix {n : ℕ} (hn : 2 ≤ n)
    (seq : RefiningSpherePartitionSeq n) {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1)
    (ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1) {z : ℝ → ℝ} (hz : ∀ t ∈ I, 0 ≤ z t)
    (hz_pos : ∃ t ∈ I, 0 < z t) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun m ↦ sdp 1 (partitionWeightMatrix hn (seq.part m) I ht z) /
      sdp n (partitionWeightMatrix hn (seq.part m) I ht z)) atTop (nhds L) := by
  let f (d m : ℕ) : ℝ := sdp d (partitionWeightMatrix hn (seq.part m) I ht z)
  have hmono (d : ℕ) (hd : 1 ≤ d) : Monotone (f d) := fun a b hab ↦
    sdp_partitionWeightMatrix_mono_of_refinement hn hd (seq.isSpherePartition b)
      (seq.isSpherePartition a) (seq.refines_of_le hab) I ht z
  have hbdd (d : ℕ) (hd : 1 ≤ d) : BddAbove (Set.range (f d)) := ⟨2 * ∑ t ∈ I, z t, by
    rintro _ ⟨m, rfl⟩
    exact sdp_partitionWeightMatrix_le_two_sum hn hd (seq.isSpherePartition m) I ht hz⟩
  obtain ⟨M, hM⟩ := eventually_sdp_partitionWeightMatrix_pos hn seq hI ht hz hz_pos
  have hL₁ : 0 < ⨆ m, f 1 m := lt_of_lt_of_le (hM M le_rfl).1 (le_ciSup (hbdd 1 le_rfl) M)
  have hLₙ : 0 < ⨆ m, f n m := lt_of_lt_of_le (hM M le_rfl).2 (le_ciSup (hbdd n (by omega)) M)
  exact ⟨(⨆ m, f 1 m) / (⨆ m, f n m), div_pos hL₁ hLₙ,
    (tendsto_atTop_ciSup (hmono 1 le_rfl) (hbdd 1 le_rfl)).div
      (tendsto_atTop_ciSup (hmono n (by omega)) (hbdd n (by omega))) hLₙ.ne'⟩

private lemma exists_pos_of_sum_mul_one_sub_eq_one {I : Finset ℝ} {z : ℝ → ℝ}
    (hz_nn : ∀ t ∈ I, 0 ≤ z t) (hz_norm : ∑ t ∈ I, z t * (1 - t) = 1) :
    ∃ t ∈ I, 0 < z t := by
  by_contra hall; push Not at hall
  have h0 : ∑ t ∈ I, z t * (1 - t) = 0 :=
    Finset.sum_eq_zero fun t htI ↦ by rw [le_antisymm (hall t htI) (hz_nn t htI), zero_mul]
  linarith

/-- **Asymptotic upper bound (Eq. (20))**: for $n \ge 2$, $I \subseteq [-1, 1)$,
valid cut-polytope constraints $(Z_j, \beta_j)$, and any dual-feasible solution $(\lambda, z, y)$
of Eq. (19), the limit $L = \lim_{m \to \infty} \mathrm{SDP}_1(A_z^m) /
\mathrm{SDP}_n(A_z^m)$ along any refining partition sequence satisfies
$L \le \lambda + \sum_{t \in I} z(t) - \sum_{j \in \iota} y(j) \beta(j)$. -/
theorem tendsto_sdp_ratio_le_relaxDualObj {ι : Type*} [Fintype ι]
    {U : ι → Type*} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] {n : ℕ} (hn : 2 ≤ n)
    (seq : RefiningSpherePartitionSeq n) {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1)
    {Z : ∀ j, U j → U j → ℝ} {u : ∀ j, U j → UnitSphere n} {β : ι → ℝ}
    (hZ : ∀ j, IsValidCutConstraint (Z j) (β j)) {lam : ℝ} {z : ℝ → ℝ} {y : ι → ℝ}
    (hD : IsRelaxDualFeasible n I
      (fun j ↦ sphericalGegenbauerConstraintCoeff (Z j) (u j)) lam z y)
    {L : ℝ} (hL : Tendsto (fun m ↦
      sdp 1 (partitionWeightMatrix hn (seq.part m) I
        (fun _ ht ↦ Set.Ico_subset_Icc_self (hI ht)) z) /
      sdp n (partitionWeightMatrix hn (seq.part m) I
        (fun _ ht ↦ Set.Ico_subset_Icc_self (hI ht)) z)) atTop (nhds L)) :
    L ≤ relaxDualObj I β lam z y := by
  let ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1 := fun t htI ↦ Set.Ico_subset_Icc_self (hI htI)
  have hz_pos := exists_pos_of_sum_mul_one_sub_eq_one hD.1 hD.2.2.1
  obtain ⟨L', hL'_pos, hL'⟩ := tendsto_sdp_ratio_partitionWeightMatrix hn seq hI ht hD.1 hz_pos
  have hLL' : L = L' := tendsto_nhds_unique hL hL'
  by_contra hgt; push Not at hgt
  set α_dual := relaxDualObj I β lam z y; set α' := (max 0 α_dual + L) / 2; set ε := α' - α_dual
  have hα'_pos : 0 < α' := by have := le_max_left (0 : ℝ) α_dual; dsimp [α']; linarith
  have hε : 0 < ε := by have := le_max_right (0 : ℝ) α_dual; dsimp [ε, α']; linarith
  have hα'_lt : α' < L := by have := max_lt (hLL' ▸ hL'_pos) hgt; dsimp [α']; linarith
  obtain ⟨M₀, hM₀⟩ := eventually_sdp_partitionWeightMatrix_pos hn seq hI ht hD.1 hz_pos
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hL.eventually (Ici_mem_nhds hα'_lt))
  obtain ⟨t₀, ht₀, hzt₀⟩ := hz_pos
  let Zsum := ∑ t ∈ I, z t
  have hZsum_pos : 0 < Zsum := lt_of_lt_of_le hzt₀ (Finset.single_le_sum hD.1 ht₀)
  let η := ε / (2 * Zsum); let δ := η / α'
  obtain ⟨M₂, hM₂⟩ := seq.vanishing_osc δ (div_pos (div_pos hε (by positivity)) hα'_pos)
  let m := max (max M₀ M₁) M₂
  have hratio_m : α' * sdp n (partitionWeightMatrix hn (seq.part m) I ht z) ≤
      sdp 1 (partitionWeightMatrix hn (seq.part m) I ht z) :=
    (le_div_iff₀ (hM₀ m (le_trans (le_max_left _ _) (le_max_left _ _))).2).mp
      (hM₁ m (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hosc_m := sdp_ge_of_inner_osc hn (seq.isSpherePartition m) (seq.nonempty_cell m)
    (hM₂ m (le_max_right _ _)) I ht z hD.1
  obtain ⟨f, hf_meas, hf_sign, _, hf_ge⟩ :=
    exists_respectsPartition_sum_ge_sdp_one hn (seq.isSpherePartition m) I ht z
  let K := reynoldsOp n (outerSelf f)
  have hK_cut : K ∈ sphereCutPolytope n :=
    mem_sphereCutPolytope_reynoldsOp_outerSelf (by omega) hf_meas hf_sign
  have hK_inv : IsOrthoInvariant n K := fun U x y ↦ reynoldsOp_ortho_invariant n (outerSelf f) U x y
  obtain ⟨a, ha, hsumm, hsum1, hser⟩ := exists_schoenberg_of_mem_sphereCutPolytope hn hK_cut hK_inv
  have hpair := nonneg_tsum_dual_pairing hn ht ha hsumm hsum1
    (fun j ↦ ⟨summable_mul_sphericalGegenbauerConstraintCoeff hn (Z j) (u j) ha hsumm,
      validCutConstraint_tsum_ge hn hK_cut ha hsumm hser (hZ j) (u j)⟩) hD
  have hK_tsum : (∑ t ∈ I, z t * ∑' k, a k * (Polynomial.sphericalGegenbauerPoly ℝ n k).eval t) =
      ∑ t ∈ I.attach, z t.1 * K (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2)) := by
    rw [← Finset.sum_attach I]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [schoenberg_series_at_stdVecs hn hK_inv hser]
  have hchain : α_dual + ε - η * Zsum ≤
      Zsum - ∑ t ∈ I.attach, z t.1 * K (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2)) := by
    have h1 : (∑ t ∈ I, z t * (α' * (1 - t))) = α' * ∑ t ∈ I, z t * (1 - t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hlhs : ∑ t ∈ I, z t * (α' * (1 - t) - η) = α_dual + ε - η * Zsum := by
      have hsub : (∑ t ∈ I, z t * (α' * (1 - t) - η)) =
          (∑ t ∈ I, z t * (α' * (1 - t))) - ∑ t ∈ I, z t * η := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hsub, h1, hD.2.2.1, mul_one, ← Finset.sum_mul]; dsimp [Zsum, ε]; ring
    have hrhs : (∑ t ∈ I.attach, z t.1 *
        (1 - K (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2)))) =
        Zsum - ∑ t ∈ I.attach, z t.1 * K (stdSphereVec₀ hn) (stdSphereVec₁ hn (ht t.1 t.2)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one]; rw [Finset.sum_attach I z]
    have h2 : ∑ t ∈ I, z t * (α' * (1 - t) - η) = α' * ∑ t ∈ I, z t * ((1 - t) - δ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      calc z t * (α' * (1 - t) - η) = z t * (α' * (1 - t) - α' * δ) := by
            rw [mul_div_cancel₀ η hα'_pos.ne']
        _ = α' * (z t * ((1 - t) - δ)) := by ring
    rw [← hlhs, ← hrhs, h2]
    exact ((mul_le_mul_of_nonneg_left hosc_m hα'_pos.le).trans hratio_m).trans hf_ge
  have hηZ : η * Zsum = ε / 2 := by dsimp [η]; field_simp [hZsum_pos.ne']
  dsimp [α_dual, relaxDualObj] at hchain hpair; linarith

/-- **Constructing bad instances**: for $n \ge 2$, $I \subseteq [-1, 1)$, valid constraints
$(Z_j, \beta_j)$, dual-feasible $(\lambda, z, y)$ with objective $\alpha_{\mathrm{dual}}$, and
$\varepsilon > 0$, there exists an entrywise nonnegative matrix $A$ with $\mathrm{SDP}_n(A) > 0$ and
$\mathrm{SDP}_1(A) / \mathrm{SDP}_n(A) \le \alpha_{\mathrm{dual}} + \varepsilon$. -/
theorem exists_bad_instance_of_relaxDualFeasible {ι : Type*} [Fintype ι]
    {U : ι → Type*} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] {n : ℕ} (hn : 2 ≤ n)
    {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1)
    {Z : ∀ j, U j → U j → ℝ} {u : ∀ j, U j → UnitSphere n} {β : ι → ℝ}
    (hZ : ∀ j, IsValidCutConstraint (Z j) (β j)) {lam : ℝ} {z : ℝ → ℝ} {y : ι → ℝ}
    (hD : IsRelaxDualFeasible n I
      (fun j ↦ sphericalGegenbauerConstraintCoeff (Z j) (u j)) lam z y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ), 0 < m ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < sdp n A ∧
      sdp 1 A / sdp n A ≤ relaxDualObj I β lam z y + ε := by
  let ht : ∀ t ∈ I, t ∈ Set.Icc (-1 : ℝ) 1 := fun t htI ↦ Set.Ico_subset_Icc_self (hI htI)
  have hz_pos := exists_pos_of_sum_mul_one_sub_eq_one hD.1 hD.2.2.1
  obtain ⟨seq⟩ := exists_refiningSpherePartitionSeq (by omega : 1 ≤ n)
  obtain ⟨L, _, hL⟩ := tendsto_sdp_ratio_partitionWeightMatrix hn seq hI ht hD.1 hz_pos
  have hL_le := tendsto_sdp_ratio_le_relaxDualObj hn seq hI hZ hD hL
  obtain ⟨M₀, hM₀⟩ := eventually_sdp_partitionWeightMatrix_pos hn seq hI ht hD.1 hz_pos
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    (hL.eventually (Iic_mem_nhds (show L < relaxDualObj I β lam z y + ε by linarith)))
  obtain ⟨u⟩ := UnitSphere.nonempty (by omega : 1 ≤ n)
  rcases Set.mem_iUnion.mp
    ((seq.isSpherePartition (max M₀ M₁)).2.2.symm ▸ Set.mem_univ u) with ⟨i, _⟩
  exact ⟨seq.card (max M₀ M₁), partitionWeightMatrix hn (seq.part (max M₀ M₁)) I ht z,
    Fin.pos i, partitionWeightMatrix_nonneg hn (seq.part (max M₀ M₁)) I ht hD.1,
    (hM₀ _ (le_max_left _ _)).2, hM₁ _ (le_max_right _ _)⟩

/-- Every dual-feasible solution $(\lambda, z, y)$ of Eq. (19) on a finite set
$I \subseteq [-1, 1)$ gives an upper bound on $\alpha_n$. -/
theorem integralityRatio_le_relaxDualObj {ι : Type*} [Fintype ι]
    {U : ι → Type*} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)] {n : ℕ} (hn : 2 ≤ n)
    {I : Finset ℝ} (hI : (I : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1)
    {Z : ∀ j, U j → U j → ℝ} {u : ∀ j, U j → UnitSphere n} {β : ι → ℝ}
    (hZ : ∀ j, IsValidCutConstraint (Z j) (β j)) {lam : ℝ} {z : ℝ → ℝ} {y : ι → ℝ}
    (hD : IsRelaxDualFeasible n I
      (fun j ↦ sphericalGegenbauerConstraintCoeff (Z j) (u j)) lam z y) :
    integralityRatio n ≤ relaxDualObj I β lam z y :=
  le_of_forall_pos_le_add fun _ hε ↦
    let ⟨_, _, _, hA, hsdpn, hle⟩ := exists_bad_instance_of_relaxDualFeasible hn hI hZ hD hε
    (integralityRatio_le_div (by omega : 1 ≤ n) hA hsdpn).trans hle

end Papers.arxiv_1808_02346
