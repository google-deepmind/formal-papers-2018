module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen, "Qualitative Properties of the Minimum
Sum-of-Squares Clustering Problem", arXiv:1810.02057 (v1), https://arxiv.org/abs/1810.02057v1.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1810_02057.BasicProperties
public import Papers.arxiv_1810_02057.DCCalculus

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Characterizations of Nontrivial Local Solutions for the MSSC Problem

DC decomposition of the unconstrained minimum sum-of-squares clustering (MSSC) objective,
subdifferential calculus on the Hilbert product space `PiLp 2`, and necessary and sufficient
first-order optimality characterizations for nontrivial local solutions satisfying condition `(C1)`,
formalizing Section 3 of Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen,
*Qualitative Properties of the Minimum Sum-of-Squares Clustering Problem* (`arXiv:1810.02057v1`,
`CYY_p1_181004f.tex`).

## Main declarations

- **DC decomposition `(8)`–`(13)`**: `Papers.arxiv_1810_02057.msscF1`,
  `Papers.arxiv_1810_02057.msscH`, `Papers.arxiv_1810_02057.msscPhi`,
  `Papers.arxiv_1810_02057.msscF2`, `Papers.arxiv_1810_02057.msscObj_eq_msscF1_sub_msscF2`,
  `Papers.arxiv_1810_02057.activeIndexSet`.
- **Active index characterization**:
  `Papers.arxiv_1810_02057.mem_activeIndexSet_iff_mem_attractionIndexSet`,
  `Papers.arxiv_1810_02057.mem_activeIndexSet_iff_mem_attractionSet`,
  `Papers.arxiv_1810_02057.meaning_of_Ji`.
- **Subdifferential formulas `(14)`–`(19)`**:
  `Papers.arxiv_1810_02057.hasGradientAt_msscF1_piLp2`,
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_msscF1_piLp2`,
  `Papers.arxiv_1810_02057.hasGradientAt_msscH_piLp2`,
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_msscPhi_piLp2`,
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_msscF2_piLp2`,
  `Papers.arxiv_1810_02057.clarkeGradSubdiff_msscF2_subset_msscF1_of_isLocalSolution`.
- **Attraction ball union and optimality characterizations**:
  `Papers.arxiv_1810_02057.attractionBallUnion`,
  `Papers.arxiv_1810_02057.nontriviality_of_global_solution_of_le_card_image`,
  `Papers.arxiv_1810_02057.nontriviality_of_global_solution`,
  `Papers.arxiv_1810_02057.card_activeIndexSet_eq_one_of_isNontrivialLocalSolution`,
  `Papers.arxiv_1810_02057.eq_inv_card_smul_sum_of_isNontrivialLocalSolution`,
  `Papers.arxiv_1810_02057.eq_centroid_attractionIndexSet_of_isNontrivialLocalSolution`,
  `Papers.arxiv_1810_02057.notMem_attractionBallUnion_of_empty_of_isNontrivialLocalSolution`,
  `Papers.arxiv_1810_02057.necessary_optimality_condition`,
  `Papers.arxiv_1810_02057.isLocalSolution_of_card_activeIndexSet_eq_one`,
  `Papers.arxiv_1810_02057.sufficient_optimality_condition`.

## Source correspondence

From `CYY_p1_181004f.tex` (`arXiv:1810.02057v1`):
- DC decomposition `\eqref{DC function fkx}`–`\eqref{J_i function}` (lines 313–340):
  `msscF1`, `msscH`, `msscPhi`, `msscF2`, `msscObj_eq_msscF1_sub_msscF2`, `activeIndexSet`.
- Proposition  (`\eqref{Jix_formula}`, lines 342–361):
  `mem_activeIndexSet_iff_mem_attractionIndexSet`, `mem_activeIndexSet_iff_mem_attractionSet`,
  `meaning_of_Ji`.
- Subdifferential formulas `(14)`–`(19)` (`\eqref{Subdifferential Phi_i function}`,
  `\eqref{x_tilde}`, `\eqref{a_tilde}`, `\eqref{Subdifferential fk2}`,
  `\eqref{Optimality_condition_DC 1a}`, lines 331, 364–380): `hasGradientAt_msscF1_piLp2`,
  `clarkeGradSubdiff_msscF1_piLp2`, `hasGradientAt_msscH_piLp2`,
  `clarkeGradSubdiff_msscPhi_piLp2`, `clarkeGradSubdiff_msscF2_piLp2`,
  `clarkeGradSubdiff_msscF2_subset_msscF1_of_isLocalSolution`.
- Remark  (line 390):
  `nontriviality_of_global_solution_of_le_card_image`, `nontriviality_of_global_solution`.
- Attraction ball union $\mathcal{A}[\mathbf{x}]$ (line 401): `attractionBallUnion`.
- Theorem  (`\eqref{local_solution_components}`,
  `\eqref{abnormal_components}`, lines 395–437):
  `card_activeIndexSet_eq_one_of_isNontrivialLocalSolution`,
  `eq_inv_card_smul_sum_of_isNontrivialLocalSolution`,
  `eq_centroid_attractionIndexSet_of_isNontrivialLocalSolution`,
  `notMem_attractionBallUnion_of_empty_of_isNontrivialLocalSolution`,
  `necessary_optimality_condition`.
- Theorem  (lines 441–466):
  `sufficient_optimality_condition`, `isLocalSolution_of_card_activeIndexSet_eq_one`.

## Formalization Notes

- Remark  (line 390 of `arXiv:1810.02057v1`) relies on
  Proposition  and therefore requires `k ≤ |range a|` (for example
  `k ≤ m` and pairwise distinct data points) so that global solutions satisfy condition `(C1)`.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_1810_02057

open ProbabilityTheory

section Helpers

private lemma convexOn_component_norm_sq {n k : ℕ} (a : EuclideanSpace ℝ (Fin n)) (q : Fin k) :
    ConvexOn ℝ Set.univ
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ ‖a - z.ofLp q‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  have hsub : a - (c • x + d • y).ofLp q = c • (a - x.ofLp q) + d • (a - y.ofLp q) := by
    have ha : a = (c + d) • a := by rw [hcd, one_smul]
    calc a - (c • x + d • y).ofLp q
        = (c + d) • a - (c • x.ofLp q + d • y.ofLp q) := by rw [← ha]; rfl
      _ = c • (a - x.ofLp q) + d • (a - y.ofLp q) := by
        rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only
  rw [hsub]
  have htri : ‖c • (a - x.ofLp q) + d • (a - y.ofLp q)‖ ≤
      c * ‖a - x.ofLp q‖ + d * ‖a - y.ofLp q‖ := by
    calc ‖c • (a - x.ofLp q) + d • (a - y.ofLp q)‖
        ≤ ‖c • (a - x.ofLp q)‖ + ‖d • (a - y.ofLp q)‖ := norm_add_le _ _
      _ = c * ‖a - x.ofLp q‖ + d * ‖a - y.ofLp q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]
  have hsq : (c * ‖a - x.ofLp q‖ + d * ‖a - y.ofLp q‖) ^ 2 ≤
      c * ‖a - x.ofLp q‖ ^ 2 + d * ‖a - y.ofLp q‖ ^ 2 := by
    have hid : c * ‖a - x.ofLp q‖ ^ 2 + d * ‖a - y.ofLp q‖ ^ 2 -
        (c * ‖a - x.ofLp q‖ + d * ‖a - y.ofLp q‖) ^ 2 =
        c * d * (‖a - x.ofLp q‖ - ‖a - y.ofLp q‖) ^ 2 := by
      calc c * ‖a - x.ofLp q‖ ^ 2 + d * ‖a - y.ofLp q‖ ^ 2 -
            (c * ‖a - x.ofLp q‖ + d * ‖a - y.ofLp q‖) ^ 2
          = (c + d) * (c * ‖a - x.ofLp q‖ ^ 2 + d * ‖a - y.ofLp q‖ ^ 2) -
              (c * ‖a - x.ofLp q‖ + d * ‖a - y.ofLp q‖) ^ 2 := by rw [hcd, one_mul]
        _ = c * d * (‖a - x.ofLp q‖ - ‖a - y.ofLp q‖) ^ 2 := by ring
    have hdiff : 0 ≤ c * d * (‖a - x.ofLp q‖ - ‖a - y.ofLp q‖) ^ 2 := by positivity
    linarith
  have hle : ‖c • (a - x.ofLp q) + d • (a - y.ofLp q)‖ ^ 2 ≤
      (c * ‖a - x.ofLp q‖ + d * ‖a - y.ofLp q‖) ^ 2 := by gcongr
  simpa only [smul_eq_mul] using hle.trans hsq

private lemma convexOn_finset_sum_univ {ι H : Type*} [AddCommMonoid H] [Module ℝ H]
    (s : Finset ι) {φ : ι → H → ℝ} (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i)) :
    ConvexOn ℝ Set.univ (fun y ↦ ∑ i ∈ s, φ i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, φ i y) = fun y ↦ φ a y + ∑ i ∈ s, φ i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hconv a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))

private lemma continuous_component_norm_sq {n k : ℕ} (a : EuclideanSpace ℝ (Fin n)) (q : Fin k) :
    Continuous
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ ‖a - z.ofLp q‖ ^ 2) :=
  (continuous_const.sub ((continuous_apply q).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))))).norm.pow 2

private lemma continuous_finset_sup' {ι X : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {h : ι → X → ℝ} (hc : ∀ j ∈ s, Continuous (h j)) :
    Continuous (fun y ↦ s.sup' hs (fun j ↦ h j y)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using hc j (Finset.mem_singleton_self j)
  | cons j t hjt ht ih =>
    have hfun : (fun y ↦ (t.cons j hjt).sup' (Finset.cons_nonempty hjt) (fun k ↦ h k y)) =
        fun y ↦ h j y ⊔ t.sup' ht (fun k ↦ h k y) := by
      ext y; exact Finset.sup'_cons ht (fun k ↦ h k y)
    rw [hfun]
    exact (hc j (Finset.mem_cons_self j t)).sup
      (ih fun k hk ↦ hc k (Finset.mem_cons_of_mem hk))

private lemma hasStrictFDerivAt_component_norm_sq {n k : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (q : Fin k) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    HasStrictFDerivAt
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ ‖a - z.ofLp q‖ ^ 2)
      (innerSL ℝ (WithLp.toLp 2 (Pi.single q (2 • (x q - a))))) (WithLp.toLp 2 x) := by
  let E := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
  have hsub : HasStrictFDerivAt (fun z : E ↦ z.ofLp q - a)
      (PiLp.proj 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) q) (WithLp.toLp 2 x) :=
    HasStrictFDerivAt.sub_const a (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (WithLp.toLp 2 x) q)
  have hsq : HasStrictFDerivAt (fun z : E ↦ ‖z.ofLp q - a‖ ^ 2)
      ((2 • innerSL ℝ (x q - a)).comp
        (PiLp.proj 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) q))
      (WithLp.toLp 2 x) :=
    (hasStrictFDerivAt_norm_sq (x q - a)).comp (WithLp.toLp 2 x) hsub
  have hfun : (fun z : E ↦ ‖z.ofLp q - a‖ ^ 2) = fun z : E ↦ ‖a - z.ofLp q‖ ^ 2 := by
    ext z; rw [norm_sub_rev]
  have hlin : (2 • innerSL ℝ (x q - a)).comp
      (PiLp.proj 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) q) =
      innerSL ℝ (WithLp.toLp 2 (Pi.single q (2 • (x q - a)))) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply]
    rw [PiLp.inner_apply (WithLp.toLp 2 (Pi.single q (2 • (x q - a)))) v,
      Finset.sum_eq_single q]
    · simp [two_smul, inner_add_left]
    · intro r _ hr
      simp [Pi.single_eq_of_ne hr]
    · intro hnot; exact absurd (Finset.mem_univ q) hnot
  rwa [hfun, hlin] at hsq

private lemma hasGradientAt_of_hasStrictFDerivAt_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g x : H}
    (hf : HasStrictFDerivAt f (innerSL ℝ g) x) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl
  rw [hdual]
  exact hf.hasFDerivAt

private lemma inv_card_smul_sum_eq_centroid {n m : ℕ} {s : Finset (Fin m)} (hs : s.Nonempty)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (s.card : ℝ)⁻¹ • ∑ i ∈ s, a i = s.centroid ℝ a := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp [Finset.centroidWeights_apply, ← Finset.smul_sum]

end Helpers

section DCFunctions

variable {n m k : ℕ}

/-- First convex DC component
$f^1(\mathbf{x}) = \frac{1}{m} \sum_{i=1}^m \sum_{j=1}^k \|\mathbf{a}^i - \mathbf{x}^j\|^2$
of the unconstrained MSSC objective. Totalizes to `0` when `m = 0`. -/
noncomputable def msscF1 (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin k, ‖a i - x j‖ ^ 2

lemma msscF1_def (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscF1 a x = (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin k, ‖a i - x j‖ ^ 2 := rfl
@[simp, grind =] lemma msscF1_apply (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscF1 a x = (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin k, ‖a i - x j‖ ^ 2 := rfl
/-- Global convexity of `fun z ↦ msscF1 a z.ofLp` on `PiLp 2`. -/
theorem convexOn_msscF1_piLp2 (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF1 a z.ofLp) := by
  simp only [msscF1_apply]
  have hsum : ConvexOn ℝ Set.univ
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦
        ∑ i : Fin m, ∑ j : Fin k, ‖a i - z.ofLp j‖ ^ 2) :=
    convexOn_finset_sum_univ Finset.univ fun i _ ↦
      convexOn_finset_sum_univ Finset.univ fun j _ ↦ convexOn_component_norm_sq (a i) j
  simpa only [smul_eq_mul] using hsum.smul (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
/-- Continuity of `fun z ↦ msscF1 a z.ofLp` on `PiLp 2`. -/
theorem continuous_msscF1_piLp2 (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Continuous
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF1 a z.ofLp) := by
  simp only [msscF1_apply]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_component_norm_sq (a i) j)

/-- Smooth convex component
$h_{i,j}(\mathbf{x}) = \sum_{q \neq j} \|\mathbf{a}^i - \mathbf{x}^q\|^2$
entering the pointwise maximum $\varphi_i(\mathbf{x})$. -/
noncomputable def msscH (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ q ∈ Finset.univ.erase j, ‖a i - x q‖ ^ 2
lemma msscH_def (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscH a i j x = ∑ q ∈ Finset.univ.erase j, ‖a i - x q‖ ^ 2 := rfl
@[simp, grind =] lemma msscH_apply (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscH a i j x = ∑ q ∈ Finset.univ.erase j, ‖a i - x q‖ ^ 2 := rfl
/-- Decomposition $h_{i,j}(\mathbf{x}) = \sum_{q} \|\mathbf{a}^i - \mathbf{x}^q\|^2 -
\|\mathbf{a}^i - \mathbf{x}^j\|^2$. -/
theorem msscH_eq_sum_sub (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscH a i j x = (∑ q : Fin k, ‖a i - x q‖ ^ 2) - ‖a i - x j‖ ^ 2 := by
  rw [msscH_apply, ← Finset.add_sum_erase Finset.univ (fun q ↦ ‖a i - x q‖ ^ 2)
    (Finset.mem_univ j), add_sub_cancel_left]
/-- Global convexity of `fun z ↦ msscH a i j z.ofLp` on `PiLp 2`. -/
theorem convexOn_msscH_piLp2 (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k) :
    ConvexOn ℝ Set.univ
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscH a i j z.ofLp) := by
  simp only [msscH_apply]
  exact convexOn_finset_sum_univ (Finset.univ.erase j) fun q _ ↦
    convexOn_component_norm_sq (a i) q
/-- Continuity of `fun z ↦ msscH a i j z.ofLp` on `PiLp 2`. -/
theorem continuous_msscH_piLp2 (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k) :
    Continuous
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscH a i j z.ofLp) := by
  simp only [msscH_apply]
  exact continuous_finsetSum (Finset.univ.erase j) fun q _ ↦
    continuous_component_norm_sq (a i) q

section NonemptyClusters
variable [NeZero k]

/-- Pointwise maximum $\varphi_i(\mathbf{x}) = \max_{j \in \mathrm{Fin}\, k} h_{i,j}(\mathbf{x})$,
guarded by `[NeZero k]`. -/
noncomputable def msscPhi (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ msscH a i j x)
lemma msscPhi_def (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscPhi a i x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ msscH a i j x) := rfl
@[simp, grind =] lemma msscPhi_apply (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscPhi a i x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ msscH a i j x) := rfl
/-- Exact identity $\varphi_i(\mathbf{x}) = \sum_{q} \|\mathbf{a}^i - \mathbf{x}^q\|^2 -
\min_j \|\mathbf{a}^i - \mathbf{x}^j\|^2$. -/
theorem msscPhi_eq_sum_sub_inf' (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscPhi a i x = (∑ q : Fin k, ‖a i - x q‖ ^ 2) -
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ ‖a i - x j‖ ^ 2) := by
  rw [msscPhi_apply]
  set S : ℝ := ∑ q : Fin k, ‖a i - x q‖ ^ 2
  set M : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k ↦ ‖a i - x j‖ ^ 2)
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro j _
    rw [msscH_eq_sum_sub]
    exact sub_le_sub_left (Finset.inf'_le (fun q : Fin k ↦ ‖a i - x q‖ ^ 2) (Finset.mem_univ j)) S
  · obtain ⟨j₀, hj₀, hj₀_eq⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin k ↦ ‖a i - x j‖ ^ 2)
    have hle : S - M = msscH a i j₀ x := by rw [msscH_eq_sum_sub, ← hj₀_eq]
    rw [hle]
    exact Finset.le_sup' (fun j ↦ msscH a i j x) hj₀
/-- Global convexity of `fun z ↦ msscPhi a i z.ofLp` on `PiLp 2`. -/
theorem convexOn_msscPhi_piLp2 (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ConvexOn ℝ Set.univ
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscPhi a i z.ofLp) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  simp only [msscPhi_apply, Finset.sup'_le_iff, smul_eq_mul]
  intro j _
  have hcvx := (convexOn_msscH_piLp2 a i j).2 (Set.mem_univ x) (Set.mem_univ y) hc hd hcd
  simp only [smul_eq_mul] at hcvx
  exact hcvx.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun q ↦ msscH a i q x.ofLp) (Finset.mem_univ j)) hc)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun q ↦ msscH a i q y.ofLp) (Finset.mem_univ j))
      hd))
/-- Continuity of `fun z ↦ msscPhi a i z.ofLp` on `PiLp 2`. -/
theorem continuous_msscPhi_piLp2 (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    Continuous
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscPhi a i z.ofLp) := by
  simp only [msscPhi_apply]
  exact continuous_finset_sup' Finset.univ_nonempty fun j _ ↦ continuous_msscH_piLp2 a i j

/-- Second convex DC component $f^2(\mathbf{x}) = \frac{1}{m} \sum_{i=1}^m \varphi_i(\mathbf{x})$
of the unconstrained MSSC objective. Guarded by `[NeZero k]` and totalizes to `0` when `m = 0`. -/
noncomputable def msscF2 (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, msscPhi a i x
lemma msscF2_def (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscF2 a x = (1 / (m : ℝ)) * ∑ i : Fin m, msscPhi a i x := rfl
@[simp, grind =] lemma msscF2_apply (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscF2 a x = (1 / (m : ℝ)) * ∑ i : Fin m, msscPhi a i x := rfl
/-- Global convexity of `fun z ↦ msscF2 a z.ofLp` on `PiLp 2`. -/
theorem convexOn_msscF2_piLp2 (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF2 a z.ofLp) := by
  simp only [msscF2_apply]
  have hsum : ConvexOn ℝ Set.univ
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦
        ∑ i : Fin m, msscPhi a i z.ofLp) :=
    convexOn_finset_sum_univ Finset.univ fun i _ ↦ convexOn_msscPhi_piLp2 a i
  simpa only [smul_eq_mul] using hsum.smul (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
/-- Continuity of `fun z ↦ msscF2 a z.ofLp` on `PiLp 2`. -/
theorem continuous_msscF2_piLp2 (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    Continuous
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF2 a z.ofLp) := by
  simp only [msscF2_apply]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_msscPhi_piLp2 a i)
/-- DC representation $f(\mathbf{x}) = f^1(\mathbf{x}) - f^2(\mathbf{x})$ of the unconstrained
MSSC objective, holding for all `m : ℕ` (including `m = 0`). -/
theorem msscObj_eq_msscF1_sub_msscF2 (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    msscObj a x = msscF1 a x - msscF2 a x := by
  rw [msscObj_apply, msscF1_apply, msscF2_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [msscPhi_eq_sum_sub_inf', sub_sub_cancel]

/-- Active index set $J_i(\mathbf{x}) = \{j \in \mathrm{Fin}\, k \mid h_{i,j}(\mathbf{x}) =
\varphi_i(\mathbf{x})\}$ at data point `a i`. -/
noncomputable def activeIndexSet (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin m) : Finset (Fin k) := by
  classical exact Finset.univ.filter fun j ↦ msscH a i j x = msscPhi a i x
lemma activeIndexSet_def (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    activeIndexSet a x i = by
      classical exact Finset.univ.filter fun j ↦ msscH a i j x = msscPhi a i x := rfl
@[simp, grind =] lemma mem_activeIndexSet_iff (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k) :
    j ∈ activeIndexSet a x i ↔ msscH a i j x = msscPhi a i x := by
  classical simp [activeIndexSet_def]

/-- The active index set `activeIndexSet a x i` is always nonempty under `[NeZero k]`. -/
theorem activeIndexSet_nonempty (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (activeIndexSet a x i).Nonempty := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun q ↦ msscH a i q x)
  exact ⟨j, (mem_activeIndexSet_iff a x i j).mpr (by rw [msscPhi_apply, hj])⟩

/-- Equivalence $j \in J_i(\mathbf{x}) \iff i \in I(j)$ relating active indices and attraction
index sets. -/
theorem mem_activeIndexSet_iff_mem_attractionIndexSet (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k) :
    j ∈ activeIndexSet a x i ↔ i ∈ attractionIndexSet a x j := by
  rw [mem_activeIndexSet_iff, mem_attractionIndexSet_iff_sq_eq_inf', msscH_eq_sum_sub,
    msscPhi_eq_sum_sub_inf', sub_right_inj]

/-- Equivalence $j \in J_i(\mathbf{x}) \iff \mathbf{a}^i \in A[\mathbf{x}^j]$ relating active
indices and attraction sets. -/
theorem mem_activeIndexSet_iff_mem_attractionSet (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin k) :
    j ∈ activeIndexSet a x i ↔ a i ∈ attractionSet a x j :=
  (mem_activeIndexSet_iff_mem_attractionIndexSet a x i j).trans
    (mem_attractionIndexSet_iff_mem_attractionSet a x j i)

/-- Formula identifying `activeIndexSet a x i` with `{j | a i ∈ attractionSet a x j}`. -/
theorem meaning_of_Ji (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin m)
    [DecidablePred fun j ↦ a i ∈ attractionSet a x j] :
    activeIndexSet a x i = Finset.univ.filter fun j ↦ a i ∈ attractionSet a x j := by
  ext j
  rw [mem_activeIndexSet_iff_mem_attractionSet]
  simp

end NonemptyClusters

end DCFunctions

section SubdifferentialFormulas

private lemma hasStrictFDerivAt_msscF1_piLp2 {n m k : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    HasStrictFDerivAt
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF1 a z.ofLp)
      (innerSL ℝ
        (2 • (WithLp.toLp 2 x - WithLp.toLp 2 (fun _ ↦ dataBarycenter a))))
      (WithLp.toLp 2 x) := by
  let E := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
  have hinner : ∀ i : Fin m, HasStrictFDerivAt
      (fun z : E ↦ ∑ j : Fin k, ‖a i - z.ofLp j‖ ^ 2)
      (innerSL ℝ (∑ j : Fin k, WithLp.toLp 2 (Pi.single j (2 • (x j - a i)))))
      (WithLp.toLp 2 x) := fun i ↦ by
    rw [map_sum]
    exact HasStrictFDerivAt.fun_sum fun j _ ↦ hasStrictFDerivAt_component_norm_sq (a i) j x
  have houter : HasStrictFDerivAt (fun z : E ↦ msscF1 a z.ofLp)
      ((1 / (m : ℝ)) • innerSL ℝ
        (∑ i : Fin m, ∑ j : Fin k, WithLp.toLp 2 (Pi.single j (2 • (x j - a i)))))
      (WithLp.toLp 2 x) := by
    have hfun : (fun z : E ↦ msscF1 a z.ofLp) =
        fun z : E ↦ (1 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin k, ‖a i - z.ofLp j‖ ^ 2 := by
      ext z; exact msscF1_apply a z.ofLp
    rw [hfun, map_sum]
    exact (HasStrictFDerivAt.fun_sum fun i _ ↦ hinner i).const_mul (1 / (m : ℝ))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hgrad : (1 / (m : ℝ)) •
      (∑ i : Fin m, ∑ j : Fin k, WithLp.toLp 2 (Pi.single j (2 • (x j - a i))) : E) =
      2 • (WithLp.toLp 2 x - WithLp.toLp 2 (fun _ ↦ dataBarycenter a)) := by
    apply PiLp.ext
    intro j
    have hsingle : ∀ i : Fin m,
        ((∑ q : Fin k, WithLp.toLp 2 (Pi.single q (2 • (x q - a i))) : E).ofLp j) =
          2 • (x j - a i) := fun i ↦ by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro q _ hq; simp [Pi.single_eq_of_ne hq.symm]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hbar : (m : ℝ) • dataBarycenter a = ∑ i : Fin m, a i := by
      rw [@dataBarycenter_eq_smul_sum n m ⟨hm.ne'⟩ a, smul_inv_smul₀ hm_ne]
    change (1 / (m : ℝ)) •
        ((∑ i : Fin m, ∑ q : Fin k, WithLp.toLp 2 (Pi.single q (2 • (x q - a i))) : E).ofLp j) =
      (2 • (WithLp.toLp 2 x - WithLp.toLp 2 (fun _ ↦ dataBarycenter a))).ofLp j
    rw [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      Pi.smul_apply, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [hsingle, ← Nat.cast_smul_eq_nsmul ℝ 2]
    calc (1 / (m : ℝ)) • ∑ i : Fin m, ((2 : ℕ) : ℝ) • (x j - a i)
        = (1 / (m : ℝ)) • (((2 : ℕ) : ℝ) • ((m : ℝ) • x j - ∑ i : Fin m, a i)) := by
          rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m, smul_sub]
      _ = ((2 : ℕ) : ℝ) • ((1 / (m : ℝ)) • ((m : ℝ) • x j - (m : ℝ) • dataBarycenter a)) := by
          rw [hbar, smul_comm]
      _ = ((2 : ℕ) : ℝ) • (x j - dataBarycenter a) := by
          rw [← smul_sub, one_div, inv_smul_smul₀ hm_ne]
  rw [← map_smul, hgrad] at houter
  exact houter

/-- Gradient of `fun z ↦ msscF1 a z.ofLp` on `PiLp 2` when `0 < m`. -/
theorem hasGradientAt_msscF1_piLp2 {n m k : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    HasGradientAt
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF1 a z.ofLp)
      (2 • (WithLp.toLp 2 x - WithLp.toLp 2 (fun _ ↦ dataBarycenter a)))
      (WithLp.toLp 2 x) :=
  hasGradientAt_of_hasStrictFDerivAt_innerSL (hasStrictFDerivAt_msscF1_piLp2 hm a x)

/-- Clarke/convex subdifferential singleton formula for `fun z ↦ msscF1 a z.ofLp` on `PiLp 2`
when `0 < m`. -/
theorem clarkeGradSubdiff_msscF1_piLp2 {n m k : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF1 a z.ofLp)
        (WithLp.toLp 2 x) =
      {2 • (WithLp.toLp 2 x - WithLp.toLp 2 (fun _ ↦ dataBarycenter a))} :=
  (hasStrictFDerivAt_msscF1_piLp2 hm a x).clarkeGradSubdiff_eq_singleton

/-- Gradient of `fun z ↦ msscH a i j z.ofLp` on `PiLp 2`. -/
theorem hasGradientAt_msscH_piLp2 {n m k : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin k) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    HasGradientAt
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscH a i j z.ofLp)
      (2 • (WithLp.toLp 2 (Function.update x j 0) -
        WithLp.toLp 2 (Function.update (fun _ ↦ a i) j 0)))
      (WithLp.toLp 2 x) := by
  let E := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
  have hsum : HasStrictFDerivAt (fun z : E ↦ msscH a i j z.ofLp)
      (innerSL ℝ
        (∑ q ∈ Finset.univ.erase j, WithLp.toLp 2 (Pi.single q (2 • (x q - a i)))))
      (WithLp.toLp 2 x) := by
    have hfun : (fun z : E ↦ msscH a i j z.ofLp) =
        fun z : E ↦ ∑ q ∈ Finset.univ.erase j, ‖a i - z.ofLp q‖ ^ 2 := by
      ext z; exact msscH_apply a i j z.ofLp
    rw [hfun, map_sum]
    exact HasStrictFDerivAt.fun_sum fun q _ ↦ hasStrictFDerivAt_component_norm_sq (a i) q x
  have hgrad : (∑ q ∈ Finset.univ.erase j, WithLp.toLp 2 (Pi.single q (2 • (x q - a i))) : E) =
      2 • (WithLp.toLp 2 (Function.update x j 0) -
        WithLp.toLp 2 (Function.update (fun _ ↦ a i) j 0)) := by
    apply PiLp.ext
    intro r
    change (∑ q ∈ Finset.univ.erase j, WithLp.toLp 2 (Pi.single q (2 • (x q - a i))) : E).ofLp r =
      (2 • (WithLp.toLp 2 (Function.update x j 0) -
        WithLp.toLp 2 (Function.update (fun _ ↦ a i) j 0)) : E).ofLp r
    rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, Pi.smul_apply, Pi.sub_apply]
    by_cases hr : r = j
    · subst hr
      rw [Function.update_self, Function.update_self, sub_self, smul_zero]
      exact Finset.sum_eq_zero fun q hq ↦ by
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hq).symm]
    · rw [Function.update_of_ne hr, Function.update_of_ne hr,
        Finset.sum_eq_single r
          (fun q _ hqr ↦ by simp [Pi.single_eq_of_ne hqr.symm])
          (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩) hnot)]
      simp
  rw [hgrad] at hsum
  exact hasGradientAt_of_hasStrictFDerivAt_innerSL hsum

/-- Subdifferential formula for `fun z ↦ msscPhi a i z.ofLp` on `PiLp 2` as the convex hull of
active gradients indexed by `activeIndexSet a x i`, under `[NeZero k]`. -/
theorem clarkeGradSubdiff_msscPhi_piLp2 {n m k : ℕ} [NeZero k]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscPhi a i z.ofLp)
        (WithLp.toLp 2 x) =
      convexHull ℝ {v | ∃ j ∈ activeIndexSet a x i,
        v = 2 • (WithLp.toLp 2 (Function.update x j 0) -
          WithLp.toLp 2 (Function.update (fun _ ↦ a i) j 0))} := by
  let E := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
  have hsup := clarkeGradSubdiff_finset_sup' (H := E) (s := (Finset.univ : Finset (Fin k)))
    Finset.univ_nonempty
    (h := fun j (z : E) ↦ msscH a i j z.ofLp)
    (g := fun j ↦ (2 • (WithLp.toLp 2 (Function.update x j 0) -
      WithLp.toLp 2 (Function.update (fun _ ↦ a i) j 0)) : E))
    (x := (WithLp.toLp 2 x : E))
    (fun j _ ↦ convexOn_msscH_piLp2 a i j)
    (fun j _ ↦ hasGradientAt_msscH_piLp2 a i j x)
  have hfun : (fun y : E ↦ msscPhi a i y.ofLp) =
      fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ msscH a i j y.ofLp := by
    ext y; exact msscPhi_apply a i y.ofLp
  rw [hfun, hsup]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_and, mem_activeIndexSet_iff, msscPhi_apply]
  rfl

/-- Subdifferential formula for `fun z ↦ msscF2 a z.ofLp` on `PiLp 2` when `0 < m` and
`[NeZero k]`. -/
theorem clarkeGradSubdiff_msscF2_piLp2 {n m k : ℕ} [NeZero k] (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF2 a z.ofLp)
        (WithLp.toLp 2 x) =
      (1 / (m : ℝ)) • {w | ∃ g : Fin m → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)),
        (∀ i, g i ∈ VariationalAnalysis.clarkeGradSubdiff
          (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscPhi a i z.ofLp)
          (WithLp.toLp 2 x)) ∧
        w = ∑ i : Fin m, g i} := by
  let E := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
  have hfun : (fun z : E ↦ msscF2 a z.ofLp) =
      fun z : E ↦ (1 / (m : ℝ)) * ∑ i : Fin m, msscPhi a i z.ofLp := by
    ext z; exact msscF2_apply a z.ofLp
  have hsum_conv : ConvexOn ℝ Set.univ (fun z : E ↦ ∑ i : Fin m, msscPhi a i z.ofLp) :=
    convexOn_finset_sum_univ Finset.univ fun i _ ↦ convexOn_msscPhi_piLp2 a i
  have hsum_cont : ContinuousAt (fun z : E ↦ ∑ i : Fin m, msscPhi a i z.ofLp) (WithLp.toLp 2 x) :=
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_msscPhi_piLp2 a i).continuousAt
  have hmul_pos : 0 < (1 / (m : ℝ)) := by positivity
  rw [hfun, clarkeGradSubdiff_const_mul_pos hmul_pos hsum_conv hsum_cont,
    clarkeGradSubdiff_finset_sum (s := Finset.univ)
      (fun i _ ↦ convexOn_msscPhi_piLp2 a i)
      (fun i _ ↦ (continuous_msscPhi_piLp2 a i).continuousAt)]
  congr 1
  ext w
  simp

/-- DC optimality inclusion `∂f²(x) ⊆ ∂f¹(x)` at any local solution `x` of the MSSC problem,
holding for all `m : ℕ` under `[NeZero k]`. -/
theorem clarkeGradSubdiff_msscF2_subset_msscF1_of_isLocalSolution {n m k : ℕ} [NeZero k]
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsLocalSolution a x) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF2 a z.ofLp)
        (WithLp.toLp 2 x) ⊆
      VariationalAnalysis.clarkeGradSubdiff
        (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF1 a z.ofLp)
        (WithLp.toLp 2 x) := by
  let E := PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))
  have hmin : IsLocalMin
      ((fun z : E ↦ msscF1 a z.ofLp) - (fun z : E ↦ msscF2 a z.ofLp)) (WithLp.toLp 2 x) := by
    have hfun : ((fun z : E ↦ msscF1 a z.ofLp) - (fun z : E ↦ msscF2 a z.ofLp)) =
        fun z : E ↦ msscObj a z.ofLp := by
      ext z; exact (msscObj_eq_msscF1_sub_msscF2 a z.ofLp).symm
    rw [hfun]
    exact (isLocalSolution_iff_piLp2 a x).mp hx
  exact clarkeGradSubdiff_subset_of_isLocalMin_sub (convexOn_msscF1_piLp2 a)
    (convexOn_msscF2_piLp2 a) (continuous_msscF1_piLp2 a).continuousAt
    (continuous_msscF2_piLp2 a).continuousAt hmin

end SubdifferentialFormulas

section AttractionBallUnion

variable {n m k : ℕ} [NeZero k]

/-- Union $\mathcal{A}[\mathbf{x}] = \bigcup_{q} \bigcup_{p \in I(q)}
\bar{B}(\mathbf{a}^p, \|\mathbf{a}^p - \mathbf{x}^q\|)$ of closed attraction balls. -/
noncomputable def attractionBallUnion (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ q : Fin k, ⋃ p ∈ attractionIndexSet a x q, Metric.closedBall (a p) ‖a p - x q‖

lemma attractionBallUnion_def (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    attractionBallUnion a x =
      ⋃ q : Fin k, ⋃ p ∈ attractionIndexSet a x q, Metric.closedBall (a p) ‖a p - x q‖ := rfl
@[simp, grind =] lemma mem_attractionBallUnion_iff (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ attractionBallUnion a x ↔
      ∃ q : Fin k, ∃ p ∈ attractionIndexSet a x q, ‖y - a p‖ ≤ ‖a p - x q‖ := by
  simp only [attractionBallUnion_def, Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm,
    exists_prop]

end AttractionBallUnion

section OptimalityConditions

variable {n m k : ℕ} [NeZero k]

/-- Sharp global-to-nontrivial-local implication: under `k ≤ |range a|`, every global solution of
`(2)` is a nontrivial local solution. -/
theorem nontriviality_of_global_solution_of_le_card_image
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hk : k ≤ (Finset.univ.image a).card) (hx : IsGlobalSolution a x) :
    IsNontrivialLocalSolution a x :=
  ⟨hx.isLocalSolution, hasDistinctComponents_of_isGlobalSolution_of_le_card_image hk hx⟩

/-- Under `k ≤ m` and pairwise distinct data points, every global solution of `(2)` is a
nontrivial local solution. -/
theorem nontriviality_of_global_solution
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hkm : k ≤ m) (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) :
    IsNontrivialLocalSolution a x :=
  ⟨hx.isLocalSolution, hasDistinctComponents_of_isGlobalSolution hkm hdist hx⟩

private noncomputable def msscPhiAtom {n k : ℕ} (a : EuclideanSpace ℝ (Fin n)) (j : Fin k)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) :=
  2 • (WithLp.toLp 2 (Function.update x j 0) - WithLp.toLp 2 (Function.update (fun _ ↦ a) j 0))
private lemma msscPhiAtom_apply_self {n k : ℕ} (a : EuclideanSpace ℝ (Fin n)) (j : Fin k)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    (msscPhiAtom a j x).ofLp j = 0 := by
  simp [msscPhiAtom]
private lemma msscPhiAtom_apply_ne {n k : ℕ} (a : EuclideanSpace ℝ (Fin n)) {j q : Fin k}
    (hq : q ≠ j) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    (msscPhiAtom a j x).ofLp q = 2 • (x q - a) := by
  simp [msscPhiAtom, Function.update_of_ne hq]
private lemma msscPhiAtom_mem_clarkeGradSubdiff
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    {i : Fin m} {j : Fin k} (hj : j ∈ activeIndexSet a x i) :
    msscPhiAtom (a i) j x ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscPhi a i z.ofLp)
      (WithLp.toLp 2 x) := by
  rw [clarkeGradSubdiff_msscPhi_piLp2]
  exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩

/-- At any nontrivial local solution `x`, every data point `a i` has a unique active centroid
index (`(activeIndexSet a x i).card = 1`). -/
theorem card_activeIndexSet_eq_one_of_isNontrivialLocalSolution
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsNontrivialLocalSolution a x) (i : Fin m) :
    (activeIndexSet a x i).card = 1 := by
  have hm : 0 < m := Fin.pos i
  have hpos : 0 < (activeIndexSet a x i).card :=
    Finset.card_pos.mpr (activeIndexSet_nonempty a x i)
  by_contra hne1
  have hlt : 1 < (activeIndexSet a x i).card := lt_of_le_of_ne hpos (Ne.symm hne1)
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hlt
  choose j₀ hj₀ using fun q : Fin m ↦ activeIndexSet_nonempty a x q
  let g₁ : Fin m → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) :=
    fun q ↦ if q = i then msscPhiAtom (a i) j₁ x else msscPhiAtom (a q) (j₀ q) x
  let g₂ : Fin m → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) :=
    fun q ↦ if q = i then msscPhiAtom (a i) j₂ x else msscPhiAtom (a q) (j₀ q) x
  have hg₁_mem : (1 / (m : ℝ)) • ∑ q : Fin m, g₁ q ∈
      VariationalAnalysis.clarkeGradSubdiff
        (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF2 a z.ofLp)
        (WithLp.toLp 2 x) := by
    rw [clarkeGradSubdiff_msscF2_piLp2 hm a x]
    refine Set.smul_mem_smul_set ⟨g₁, fun q ↦ ?_, rfl⟩
    by_cases hq : q = i
    · subst hq; simpa [g₁] using msscPhiAtom_mem_clarkeGradSubdiff hj₁
    · simpa [g₁, hq] using msscPhiAtom_mem_clarkeGradSubdiff (hj₀ q)
  have hg₂_mem : (1 / (m : ℝ)) • ∑ q : Fin m, g₂ q ∈
      VariationalAnalysis.clarkeGradSubdiff
        (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF2 a z.ofLp)
        (WithLp.toLp 2 x) := by
    rw [clarkeGradSubdiff_msscF2_piLp2 hm a x]
    refine Set.smul_mem_smul_set ⟨g₂, fun q ↦ ?_, rfl⟩
    by_cases hq : q = i
    · subst hq; simpa [g₂] using msscPhiAtom_mem_clarkeGradSubdiff hj₂
    · simpa [g₂, hq] using msscPhiAtom_mem_clarkeGradSubdiff (hj₀ q)
  have hsub := clarkeGradSubdiff_msscF2_subset_msscF1_of_isLocalSolution hx.isLocalSolution
  have h1 := hsub hg₁_mem
  have h2 := hsub hg₂_mem
  rw [clarkeGradSubdiff_msscF1_piLp2 hm a x, Set.mem_singleton_iff] at h1 h2
  have hm_inv : (1 / (m : ℝ)) ≠ 0 := by positivity
  have hsum_eq : ∑ q : Fin m, g₁ q = ∑ q : Fin m, g₂ q :=
    smul_right_injective _ hm_inv (h1.trans h2.symm)
  rw [← Finset.add_sum_erase Finset.univ g₁ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ g₂ (Finset.mem_univ i)] at hsum_eq
  have hrest : ∑ q ∈ Finset.univ.erase i, g₁ q = ∑ q ∈ Finset.univ.erase i, g₂ q :=
    Finset.sum_congr rfl fun q hq ↦ by
      have hqi := Finset.ne_of_mem_erase hq
      simp [g₁, g₂, hqi]
  rw [hrest, add_left_inj] at hsum_eq
  have hatom : msscPhiAtom (a i) j₁ x = msscPhiAtom (a i) j₂ x := by
    simpa [g₁, g₂] using hsum_eq
  have hx1 : x j₁ = a i := by
    have hcoord := congrArg (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦
      z.ofLp j₁) hatom
    rw [msscPhiAtom_apply_self, msscPhiAtom_apply_ne (a i) hne,
      ← Nat.cast_smul_eq_nsmul ℝ 2] at hcoord
    exact sub_eq_zero.mp ((smul_eq_zero.mp hcoord.symm).resolve_left (by norm_num))
  have hx2 : x j₂ = a i := by
    have hcoord := congrArg (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦
      z.ofLp j₂) hatom
    rw [msscPhiAtom_apply_self, msscPhiAtom_apply_ne (a i) hne.symm,
      ← Nat.cast_smul_eq_nsmul ℝ 2] at hcoord
    exact sub_eq_zero.mp ((smul_eq_zero.mp hcoord).resolve_left (by norm_num))
  exact hx.hasDistinctComponents.ne hne (hx1.trans hx2.symm)

/-- At any nontrivial local solution `x`, every attractive component `x j` equals the mean
`|I(j)|⁻¹ • ∑ i ∈ I(j), a i` of its attraction index set. -/
theorem eq_inv_card_smul_sum_of_isNontrivialLocalSolution
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsNontrivialLocalSolution a x) {j : Fin k} (hj : (attractionIndexSet a x j).Nonempty) :
    x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet a x j, a i := by
  have hcard_ne : ((attractionIndexSet a x j).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hj.card_ne_zero
  obtain ⟨i₀, _⟩ := hj
  have hm : 0 < m := Fin.pos i₀
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  choose j₀ hj₀ using fun i : Fin m ↦
    Finset.card_eq_one.mp (card_activeIndexSet_eq_one_of_isNontrivialLocalSolution hx i)
  have hj₀_mem : ∀ i : Fin m, j₀ i ∈ activeIndexSet a x i := fun i ↦ by
    rw [hj₀ i]; exact Finset.mem_singleton_self _
  have hg_mem : (1 / (m : ℝ)) • ∑ i : Fin m, msscPhiAtom (a i) (j₀ i) x ∈
      VariationalAnalysis.clarkeGradSubdiff
        (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ msscF2 a z.ofLp)
        (WithLp.toLp 2 x) := by
    rw [clarkeGradSubdiff_msscF2_piLp2 hm a x]
    exact Set.smul_mem_smul_set ⟨fun i ↦ msscPhiAtom (a i) (j₀ i) x,
      fun i ↦ msscPhiAtom_mem_clarkeGradSubdiff (hj₀_mem i), rfl⟩
  have hsub := clarkeGradSubdiff_msscF2_subset_msscF1_of_isLocalSolution hx.isLocalSolution hg_mem
  rw [clarkeGradSubdiff_msscF1_piLp2 hm a x, Set.mem_singleton_iff] at hsub
  have hcoord := congrArg (fun z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦
    z.ofLp j) hsub
  dsimp only at hcoord
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    WithLp.ofLp_sum, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply] at hcoord
  have hterm : ∀ i : Fin m, (msscPhiAtom (a i) (j₀ i) x).ofLp j =
      if i ∈ attractionIndexSet a x j then 0 else 2 • (x j - a i) := fun i ↦ by
    have heqv : i ∈ attractionIndexSet a x j ↔ j₀ i = j := by
      rw [← mem_activeIndexSet_iff_mem_attractionIndexSet, hj₀ i, Finset.mem_singleton, eq_comm]
    by_cases hi : i ∈ attractionIndexSet a x j
    · simp [hi, heqv.mp hi, msscPhiAtom_apply_self]
    · simp [hi, msscPhiAtom_apply_ne (a i) (fun h ↦ hi (heqv.mpr h.symm))]
  have hscaled := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ (m : ℝ) • v) hcoord
  dsimp only at hscaled
  rw [← smul_assoc, smul_eq_mul, one_div, mul_inv_cancel₀ hm_ne, one_smul,
    smul_comm (m : ℝ) (2 : ℕ)] at hscaled
  have hsum_split : ∑ i : Fin m, (msscPhiAtom (a i) (j₀ i) x).ofLp j =
      2 • ∑ i ∈ Finset.univ \ attractionIndexSet a x j, (x j - a i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (attractionIndexSet a x j))]
    have hzero : ∑ i ∈ attractionIndexSet a x j, (msscPhiAtom (a i) (j₀ i) x).ofLp j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hterm i]; simp [hi]
    have hrest : ∑ i ∈ Finset.univ \ attractionIndexSet a x j,
          (msscPhiAtom (a i) (j₀ i) x).ofLp j =
        ∑ i ∈ Finset.univ \ attractionIndexSet a x j, 2 • (x j - a i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hterm i]; simp [(Finset.mem_sdiff.mp hi).2]
    rw [hzero, add_zero, hrest, Finset.smul_sum]
  rw [hsum_split, ← Nat.cast_smul_eq_nsmul ℝ 2, ← Nat.cast_smul_eq_nsmul ℝ 2] at hscaled
  have hsdiff : ∑ i ∈ Finset.univ \ attractionIndexSet a x j, (x j - a i) =
      (m : ℝ) • (x j - dataBarycenter a) :=
    smul_right_injective _ (by norm_num : ((2 : ℕ) : ℝ) ≠ 0) hscaled
  have hbar : (m : ℝ) • (x j - dataBarycenter a) = ∑ i : Fin m, (x j - a i) := by
    have hdata : (m : ℝ) • dataBarycenter a = ∑ i : Fin m, a i := by
      rw [@dataBarycenter_eq_smul_sum n m ⟨hm.ne'⟩ a, smul_inv_smul₀ hm_ne]
    rw [smul_sub, hdata, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m]
  have hwhole := Finset.sum_sdiff
    (Finset.subset_univ (attractionIndexSet a x j)) (f := fun i ↦ x j - a i)
  have hzero : ∑ i ∈ attractionIndexSet a x j, (x j - a i) = 0 := by
    rw [hsdiff, hbar, add_eq_left] at hwhole; exact hwhole
  rw [Finset.sum_sub_distrib, Finset.sum_const, sub_eq_zero,
    ← Nat.cast_smul_eq_nsmul ℝ (attractionIndexSet a x j).card] at hzero
  exact ((inv_smul_eq_iff₀ hcard_ne).mpr hzero.symm).symm

/-- At any nontrivial local solution `x`, every attractive component `x j` equals the centroid
`(attractionIndexSet a x j).centroid ℝ a`. -/
theorem eq_centroid_attractionIndexSet_of_isNontrivialLocalSolution
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsNontrivialLocalSolution a x) {j : Fin k} (hj : (attractionIndexSet a x j).Nonempty) :
    x j = (attractionIndexSet a x j).centroid ℝ a :=
  (eq_inv_card_smul_sum_of_isNontrivialLocalSolution hx hj).trans
    (inv_card_smul_sum_eq_centroid hj a)

/-- At any nontrivial local solution `x`, every component `x j` with empty attraction set lies
outside `attractionBallUnion a x`. -/
theorem notMem_attractionBallUnion_of_empty_of_isNontrivialLocalSolution
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsNontrivialLocalSolution a x) {j : Fin k} (hj : attractionIndexSet a x j = ∅) :
    x j ∉ attractionBallUnion a x := by
  intro hmem
  rw [mem_attractionBallUnion_iff] at hmem
  obtain ⟨q, p, hp, hle⟩ := hmem
  rw [norm_sub_rev] at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hq := (mem_attractionIndexSet_iff a x q p).mp hp j
    linarith
  · have hqj : q ≠ j := fun he ↦ by subst he; rw [hj] at hp; exact Finset.notMem_empty p hp
    have hpj : j ∈ activeIndexSet a x p := by
      rw [mem_activeIndexSet_iff_mem_attractionIndexSet, mem_attractionIndexSet_iff]
      intro r
      rw [heq]
      exact (mem_attractionIndexSet_iff a x q p).mp hp r
    have hpq : q ∈ activeIndexSet a x p :=
      (mem_activeIndexSet_iff_mem_attractionIndexSet a x p q).mpr hp
    have hcard : 1 < (activeIndexSet a x p).card :=
      Finset.one_lt_card.mpr ⟨q, hpq, j, hpj, hqj⟩
    have h1 := card_activeIndexSet_eq_one_of_isNontrivialLocalSolution hx p
    omega

/-- Necessary optimality conditions for a nontrivial local solution `x`: unique active index per
data point, centroid formula on nonempty attraction index sets, and exclusion of empty-attraction
components from `attractionBallUnion a x`. -/
theorem necessary_optimality_condition
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsNontrivialLocalSolution a x) :
    (∀ i : Fin m, (activeIndexSet a x i).card = 1) ∧
      (∀ j : Fin k, (attractionIndexSet a x j).Nonempty →
        x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet a x j, a i) ∧
      (∀ j : Fin k, attractionIndexSet a x j = ∅ → x j ∉ attractionBallUnion a x) :=
  ⟨card_activeIndexSet_eq_one_of_isNontrivialLocalSolution hx,
    fun _ hj ↦ eq_inv_card_smul_sum_of_isNontrivialLocalSolution hx hj,
    fun _ hj ↦ notMem_attractionBallUnion_of_empty_of_isNontrivialLocalSolution hx hj⟩

private lemma isLocalSolution_of_strict_attraction
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (j : Fin m → Fin k)
    (hj_eq : ∀ i : Fin m, activeIndexSet a x i = {j i})
    (hstrict : ∀ (i : Fin m) (j' : Fin k), j' ≠ j i → ‖a i - x (j i)‖ < ‖a i - x j'‖)
    (h21 : ∀ j : Fin k, (attractionIndexSet a x j).Nonempty →
      x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet a x j, a i) :
    IsLocalSolution a x := by
  classical
  rw [isLocalSolution_iff_ball]
  let gaps : Finset ℝ := insert 1 (Finset.univ.image fun p : Fin m × Fin k ↦
    if p.2 = j p.1 then 1 else (‖a p.1 - x p.2‖ - ‖a p.1 - x (j p.1)‖) / 3)
  let ε : ℝ := gaps.inf' (Finset.insert_nonempty _ _) id
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | himg
    · exact zero_lt_one
    · obtain ⟨⟨i, q⟩, _, rfl⟩ := Finset.mem_image.mp himg
      dsimp only
      split_ifs with hq
      · exact zero_lt_one
      · exact div_pos (sub_pos.mpr (hstrict i q hq)) (by norm_num)
  refine ⟨ε, hε_pos, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  have hy_comp : ∀ q : Fin k, ‖y q - x q‖ < ε := fun q ↦ by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist y x q).trans_lt hy
  have hy_strict : ∀ (i : Fin m) (q : Fin k), q ≠ j i → ‖a i - y (j i)‖ < ‖a i - y q‖ := by
    intro i q hq
    have hgap : ε ≤ (‖a i - x q‖ - ‖a i - x (j i)‖) / 3 := by
      have hmem : (‖a i - x q‖ - ‖a i - x (j i)‖) / 3 ∈ gaps := by
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, q), Finset.mem_univ _, ?_⟩)
        simp [hq]
      exact Finset.inf'_le id hmem
    have h1 : ‖a i - y (j i)‖ < ‖a i - x (j i)‖ + ε := by
      have htri : ‖a i - y (j i)‖ ≤ ‖a i - x (j i)‖ + ‖y (j i) - x (j i)‖ := by
        calc ‖a i - y (j i)‖
            = ‖(a i - x (j i)) - (y (j i) - x (j i))‖ := by abel_nf
          _ ≤ ‖a i - x (j i)‖ + ‖y (j i) - x (j i)‖ := norm_sub_le _ _
      linarith [hy_comp (j i)]
    have h2 : ‖a i - x q‖ - ε < ‖a i - y q‖ := by
      have htri : ‖a i - x q‖ ≤ ‖a i - y q‖ + ‖y q - x q‖ := by
        calc ‖a i - x q‖
            = ‖(a i - y q) + (y q - x q)‖ := by abel_nf
          _ ≤ ‖a i - y q‖ + ‖y q - x q‖ := norm_add_le _ _
      linarith [hy_comp q]
    linarith
  have hy_inf : ∀ i : Fin m,
      Finset.univ.inf' Finset.univ_nonempty (fun q : Fin k ↦ ‖a i - y q‖ ^ 2) =
        ‖a i - y (j i)‖ ^ 2 := fun i ↦ by
    refine le_antisymm (Finset.inf'_le (fun q : Fin k ↦ ‖a i - y q‖ ^ 2) (Finset.mem_univ (j i)))
      (Finset.le_inf' Finset.univ_nonempty _ fun q _ ↦ ?_)
    by_cases hq : q = j i
    · subst hq; exact le_rfl
    · have hlt := hy_strict i q hq
      exact sq_le_sq' (by linarith [norm_nonneg (a i - y (j i)), hlt]) hlt.le
  have hx_inf : ∀ i : Fin m,
      Finset.univ.inf' Finset.univ_nonempty (fun q : Fin k ↦ ‖a i - x q‖ ^ 2) =
        ‖a i - x (j i)‖ ^ 2 := fun i ↦ by
    have himem : i ∈ attractionIndexSet a x (j i) := by
      rw [← mem_activeIndexSet_iff_mem_attractionIndexSet, hj_eq i]
      exact Finset.mem_singleton_self _
    exact ((mem_attractionIndexSet_iff_sq_eq_inf' a x (j i) i).mp himem).symm
  have hpart : ∀ q : Fin k, attractionIndexSet a x q = Finset.univ.filter fun i ↦ j i = q := by
    intro q; ext i
    rw [← mem_activeIndexSet_iff_mem_attractionIndexSet, hj_eq i, Finset.mem_singleton,
      Finset.mem_filter]
    simp [eq_comm]
  have hsum_eq : ∀ z : Fin k → EuclideanSpace ℝ (Fin n),
      ∑ i : Fin m, ‖a i - z (j i)‖ ^ 2 =
        ∑ q : Fin k, clusterWCSS (attractionIndexSet a x q) a (z q) := fun z ↦ by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) j (fun i ↦ ‖a i - z (j i)‖ ^ 2)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← hpart q, clusterWCSS_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hpart q, Finset.mem_filter] at hi
    rw [hi.2]
  rw [msscObj_apply, msscObj_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun q : Fin k ↦ ‖a i - x q‖ ^ 2)
      = ∑ i : Fin m, ‖a i - x (j i)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ hx_inf i
    _ = ∑ q : Fin k, clusterWCSS (attractionIndexSet a x q) a (x q) := hsum_eq x
    _ ≤ ∑ q : Fin k, clusterWCSS (attractionIndexSet a x q) a (y q) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        by_cases hq : (attractionIndexSet a x q).Nonempty
        · rw [h21 q hq, inv_card_smul_sum_eq_centroid hq a]
          exact clusterWCSS_centroid_le (attractionIndexSet a x q) a (y q)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hq, clusterWCSS_empty, clusterWCSS_empty]
    _ = ∑ i : Fin m, ‖a i - y (j i)‖ ^ 2 := (hsum_eq y).symm
    _ = ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun q : Fin k ↦ ‖a i - y q‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ (hy_inf i).symm

private lemma lt_of_activeIndexSet_eq_singleton
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    {i : Fin m} {j j' : Fin k} (hj_eq : activeIndexSet a x i = {j}) (hne : j' ≠ j) :
    ‖a i - x j‖ < ‖a i - x j'‖ := by
  have himem : i ∈ attractionIndexSet a x j := by
    rw [← mem_activeIndexSet_iff_mem_attractionIndexSet, hj_eq]
    exact Finset.mem_singleton_self _
  have hle : ‖a i - x j‖ ≤ ‖a i - x j'‖ := (mem_attractionIndexSet_iff a x j i).mp himem j'
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hj'mem : j' ∈ activeIndexSet a x i := by
    rw [mem_activeIndexSet_iff_mem_attractionIndexSet, mem_attractionIndexSet_iff]
    intro r
    rw [← heq]
    exact (mem_attractionIndexSet_iff a x j i).mp himem r
  rw [hj_eq, Finset.mem_singleton] at hj'mem
  exact hj'mem

/-- Sharper local optimality criterion: unique active indices and the centroid formula on nonempty
attraction index sets already suffice for `IsLocalSolution a x`, without requiring condition
`(C1)` or empty-attraction exclusion. -/
theorem isLocalSolution_of_card_activeIndexSet_eq_one
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hJ : ∀ i : Fin m, (activeIndexSet a x i).card = 1)
    (h21 : ∀ j : Fin k, (attractionIndexSet a x j).Nonempty →
      x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet a x j, a i) :
    IsLocalSolution a x := by
  choose j hj_eq using fun i : Fin m ↦ Finset.card_eq_one.mp (hJ i)
  exact isLocalSolution_of_strict_attraction j hj_eq
    (fun i _ hne ↦ lt_of_activeIndexSet_eq_singleton (hj_eq i) hne) h21

/-- Sufficient optimality conditions for a nontrivial local solution `x`: condition `(C1)`,
unique active index per data point, centroid formula on nonempty attraction index sets, and
exclusion of empty-attraction components from `attractionBallUnion a x`. -/
theorem sufficient_optimality_condition
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hc1 : HasDistinctComponents x)
    (hJ : ∀ i : Fin m, (activeIndexSet a x i).card = 1)
    (h21 : ∀ j : Fin k, (attractionIndexSet a x j).Nonempty →
      x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet a x j, a i)
    (h22 : ∀ j : Fin k, attractionIndexSet a x j = ∅ → x j ∉ attractionBallUnion a x) :
    IsNontrivialLocalSolution a x := by
  refine ⟨?_, hc1⟩
  choose j hj_eq using fun i : Fin m ↦ Finset.card_eq_one.mp (hJ i)
  refine isLocalSolution_of_strict_attraction j hj_eq (fun i j' hne ↦ ?_) h21
  have himem : i ∈ attractionIndexSet a x (j i) := by
    rw [← mem_activeIndexSet_iff_mem_attractionIndexSet, hj_eq i]
    exact Finset.mem_singleton_self _
  by_cases hj' : attractionIndexSet a x j' = ∅
  · have hnot := h22 j' hj'
    rw [mem_attractionBallUnion_iff] at hnot
    push Not at hnot
    have hlt := hnot (j i) i himem
    rw [norm_sub_rev (x j') (a i)] at hlt
    exact hlt
  · exact lt_of_activeIndexSet_eq_singleton (hj_eq i) hne

end OptimalityConditions

end Papers.arxiv_1810_02057
