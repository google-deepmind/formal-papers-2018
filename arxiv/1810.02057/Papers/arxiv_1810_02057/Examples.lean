module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen, "Qualitative Properties of the Minimum
Sum-of-Squares Clustering Problem", arXiv:1810.02057 (v1), https://arxiv.org/abs/1810.02057v1.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1810_02057.LocalOptimality

/-!
# Worked Examples for the MSSC Problem and $k$-Means Algorithm

Concrete two-dimensional three-point worked examples ($m = 3$, $n = 2$, $k = 2$) illustrating the
$k$-means algorithm, global vs. local-nonglobal solutions, unboundedness and non-closedness of the
nontrivial local solution set, and boundary convergence failures, formalizing Examples 1–4 of
Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen, *Qualitative Properties of the Minimum
Sum-of-Squares Clustering Problem* (`arXiv:1810.02057v1`,
`CYY_p1_181004f.tex`).

## Main declarations

- **Planar setup and core candidate systems**: `Papers.arxiv_1810_02057.r2Pt`,
  `Papers.arxiv_1810_02057.norm_r2Pt_sub_sq`, `Papers.arxiv_1810_02057.exData`,
  `Papers.arxiv_1810_02057.exData_pairwise_ne`, `Papers.arxiv_1810_02057.exBar`,
  `Papers.arxiv_1810_02057.exHat`, `Papers.arxiv_1810_02057.exTilde`,
  `Papers.arxiv_1810_02057.exCenter`, `Papers.arxiv_1810_02057.exCenter_eq_dataBarycenter`,
  `Papers.arxiv_1810_02057.exBallUnion`.
- **Example 1 ($k$-means trajectories)**: `Papers.arxiv_1810_02057.kmeans_example_a`,
  `Papers.arxiv_1810_02057.kmeans_example_b`, `Papers.arxiv_1810_02057.kmeans_example_c`,
  `Papers.arxiv_1810_02057.kmeans_example_d`, `Papers.arxiv_1810_02057.kmeans_example_e`,
  `Papers.arxiv_1810_02057.counterexample_kmeans_example_b_obj`,
  `Papers.arxiv_1810_02057.counterexample_kmeans_example_d_obj`.
- **Example 2 (global and local-nonglobal solutions)**:
  `Papers.arxiv_1810_02057.basic_example_global_subset`,
  `Papers.arxiv_1810_02057.basic_example_values`,
  `Papers.arxiv_1810_02057.basic_example_solutions`.
- **Example 3 (complete description of nontrivial local solutions)**:
  `Papers.arxiv_1810_02057.local_solutions_example_iff`,
  `Papers.arxiv_1810_02057.local_solutions_example_unbounded_and_not_isClosed`.
- **Example 4 (convergence analysis of $k$-means)**:
  `Papers.arxiv_1810_02057.convergence_analysis_example_items`,
  `Papers.arxiv_1810_02057.convergence_analysis_example_frontier`.

## Source correspondence

From `CYY_p1_181004f.tex` (`arXiv:1810.02057v1`):
- Example  (lines 283–294): `r2Pt`, `exData`, `kmeans_example_a`,
  `kmeans_example_b`, `kmeans_example_c`, `kmeans_example_d`, `kmeans_example_e`.
- Example  and `\eqref{core_local_solutions}` (lines 468–473):
  `exBar`, `exHat`, `exTilde`, `basic_example_global_subset`, `basic_example_values`,
  `basic_example_solutions`.
- Example  (lines 475–476): `exCenter`, `exBallUnion`,
  `local_solutions_example_iff`, `local_solutions_example_unbounded_and_not_isClosed`.
- Example  and Figure 1  (lines 478–488):
  `convergence_analysis_example_items`, `convergence_analysis_example_frontier`.

## Formalization Notes

- In Example  (lines 287 and 291 of `arXiv:1810.02057v1`, repeated at
  line 307), the reported objective values for items (b) and (d) are swapped: for item (b) with
  $\mathbf{x} = ((\frac{1}{3}, \frac{1}{3}), (2, 3))$, the true objective value is
  $f(\mathbf{x}) = \frac{1}{3}(\frac{2}{9} + \frac{5}{9} + \frac{5}{9}) = \frac{4}{9}$ rather
  than $\frac{1}{3}$ (`counterexample_kmeans_example_b_obj`), while for item (d) with
  $\mathbf{x} = ((0, 0), (\frac{1}{2}, \frac{1}{2}))$ (a component permutation of
  $\bar{\mathbf{x}}$ in Example , line 472), the true objective value is
  $f(\mathbf{x}) = \frac{1}{3}(0 + \frac{1}{2} + \frac{1}{2}) = \frac{1}{3}$ rather than
  $\frac{4}{9}$ (`counterexample_kmeans_example_d_obj`).
- In Example  (line 479 of `arXiv:1810.02057v1`),
  ${\mathbf{x}}^2 \in \mathbb{R}^{2\times 2}$ is a typographical slip for
  ${\mathbf{x}}^2 \in \mathbb{R}^2$.
-/

public section

namespace Papers.arxiv_1810_02057

section Setup

/-- Planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def r2Pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

lemma r2Pt_def (x y : ℝ) : r2Pt x y = WithLp.toLp 2 ![x, y] := by unfold r2Pt; rfl

@[simp, grind =] lemma r2Pt_apply (x y : ℝ) (i : Fin 2) : (r2Pt x y).ofLp i = ![x, y] i := by
  rw [r2Pt_def]

@[simp, grind =] lemma r2Pt_eq_iff (x₁ y₁ x₂ y₂ : ℝ) :
    r2Pt x₁ y₁ = r2Pt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h

/-- Squared Euclidean distance formula between two planar points `r2Pt x₁ y₁` and `r2Pt x₂ y₂`. -/
theorem norm_r2Pt_sub_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖r2Pt x₁ y₁ - r2Pt x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Three-point planar data set $A = \{(0, 0), (1, 0), (0, 1)\}$ used in Examples 1–4. -/
noncomputable def exData : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![r2Pt 0 0, r2Pt 1 0, r2Pt 0 1]

lemma exData_def : exData = ![r2Pt 0 0, r2Pt 1 0, r2Pt 0 1] := by unfold exData; rfl

@[simp, grind =] lemma exData_apply (i : Fin 3) :
    exData i = ![r2Pt 0 0, r2Pt 1 0, r2Pt 0 1] i := by
  rw [exData_def]

/-- The three data points of `exData` are pairwise distinct. -/
theorem exData_pairwise_ne : Pairwise fun i₁ i₂ ↦ exData i₁ ≠ exData i₂ := by
  intro i₁ i₂ hne
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [exData_apply, r2Pt_eq_iff]

/-- Local-nonglobal candidate $\bar{\mathbf{x}} = ((\frac{1}{2}, \frac{1}{2}), (0, 0))$ from
`(23)`. -/
noncomputable def exBar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![r2Pt (1 / 2) (1 / 2), r2Pt 0 0]

lemma exBar_def : exBar = ![r2Pt (1 / 2) (1 / 2), r2Pt 0 0] := by unfold exBar; rfl

@[simp, grind =] lemma exBar_apply (j : Fin 2) :
    exBar j = ![r2Pt (1 / 2) (1 / 2), r2Pt 0 0] j := by
  rw [exBar_def]

/-- First global candidate $\hat{\mathbf{x}} = ((0, \frac{1}{2}), (1, 0))$ from `(23)`. -/
noncomputable def exHat : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![r2Pt 0 (1 / 2), r2Pt 1 0]

lemma exHat_def : exHat = ![r2Pt 0 (1 / 2), r2Pt 1 0] := by unfold exHat; rfl

@[simp, grind =] lemma exHat_apply (j : Fin 2) :
    exHat j = ![r2Pt 0 (1 / 2), r2Pt 1 0] j := by
  rw [exHat_def]

/-- Second global candidate $\widetilde{\mathbf{x}} = ((\frac{1}{2}, 0), (0, 1))$ from `(23)`. -/
noncomputable def exTilde : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![r2Pt (1 / 2) 0, r2Pt 0 1]

lemma exTilde_def : exTilde = ![r2Pt (1 / 2) 0, r2Pt 0 1] := by unfold exTilde; rfl

@[simp, grind =] lemma exTilde_apply (j : Fin 2) :
    exTilde j = ![r2Pt (1 / 2) 0, r2Pt 0 1] j := by
  rw [exTilde_def]

/-- Barycenter $(\frac{1}{3}, \frac{1}{3})$ of the three-point data set `exData`. -/
noncomputable def exCenter : EuclideanSpace ℝ (Fin 2) := r2Pt (1 / 3) (1 / 3)

lemma exCenter_def : exCenter = r2Pt (1 / 3) (1 / 3) := by unfold exCenter; rfl

/-- Identification of `exCenter` with `dataBarycenter exData`. -/
theorem exCenter_eq_dataBarycenter : exCenter = dataBarycenter exData := by
  rw [dataBarycenter_eq_smul_sum]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [exCenter_def, Fin.sum_univ_three]

/-- Union of the three closed balls $\bigcup_{i=1}^3 \bar{B}(\mathbf{a}^i,
\|\mathbf{a}^i - (\frac{1}{3}, \frac{1}{3})\|)$. -/
noncomputable def exBallUnion : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : Fin 3, Metric.closedBall (exData i) ‖exData i - exCenter‖

lemma exBallUnion_def :
    exBallUnion = ⋃ i : Fin 3, Metric.closedBall (exData i) ‖exData i - exCenter‖ := by
  unfold exBallUnion; rfl

@[simp, grind =] lemma mem_exBallUnion_iff (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ exBallUnion ↔ ∃ i : Fin 3, ‖y - exData i‖ ≤ ‖exData i - exCenter‖ := by
  simp only [exBallUnion_def, Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm]

end Setup

section Helpers

private lemma exData_zero : exData 0 = r2Pt 0 0 := by rw [exData_apply]; rfl
private lemma exData_one : exData 1 = r2Pt 1 0 := by rw [exData_apply]; rfl
private lemma exData_two : exData 2 = r2Pt 0 1 := by rw [exData_apply]; rfl
private lemma vec2_zero {α : Type*} (u v : α) : (![u, v] : Fin 2 → α) 0 = u := rfl
private lemma vec2_one {α : Type*} (u v : α) : (![u, v] : Fin 2 → α) 1 = v := rfl

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma fin_two_eq_zero_or_one (q : Fin 2) : q = 0 ∨ q = 1 := by fin_cases q <;> simp

private lemma fin_three_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma perm_fin_two_eq (σ : Equiv.Perm (Fin 2)) :
    σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap 0 1 := by
  rcases fin_two_eq_zero_or_one (σ 0) with h0 | h0 <;>
    rcases fin_two_eq_zero_or_one (σ 1) with h1 | h1
  · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
  · left; ext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [h0, h1]
  · right; ext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [h0, h1]
  · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)

private lemma norm_sub_r2Pt_sq (z : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ‖z - r2Pt x y‖ ^ 2 = (z.ofLp 0 - x) ^ 2 + (z.ofLp 1 - y) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma centroid_eq_inv_card_smul_sum {n m : ℕ} {s : Finset (Fin m)} (hs : s.Nonempty)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    s.centroid ℝ a = (s.card : ℝ)⁻¹ • ∑ i ∈ s, a i := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp [Finset.centroidWeights_apply, ← Finset.smul_sum]

private lemma singleton_centroid_exData (i : Fin 3) :
    ({i} : Finset (Fin 3)).centroid ℝ exData = exData i := by
  rw [centroid_eq_inv_card_smul_sum (Finset.singleton_nonempty i)]
  simp

private lemma pair_smul_sum_exData {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) {cx cy : ℝ}
    (hx : ((exData i₁).ofLp 0 + (exData i₂).ofLp 0) / 2 = cx)
    (hy : ((exData i₁).ofLp 1 + (exData i₂).ofLp 1) / 2 = cy) :
    (2 : ℝ)⁻¹ • ∑ i ∈ ({i₁, i₂} : Finset (Fin 3)), exData i = r2Pt cx cy := by
  rw [Finset.sum_pair hne]
  apply PiLp.ext; intro r
  fin_cases r <;> simp [← hx, ← hy, inv_mul_eq_div, add_div]

private lemma pair_centroid_exData {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) {cx cy : ℝ}
    (hx : ((exData i₁).ofLp 0 + (exData i₂).ofLp 0) / 2 = cx)
    (hy : ((exData i₁).ofLp 1 + (exData i₂).ofLp 1) / 2 = cy) :
    ({i₁, i₂} : Finset (Fin 3)).centroid ℝ exData = r2Pt cx cy := by
  rw [centroid_eq_inv_card_smul_sum (Finset.insert_nonempty _ _), Finset.card_pair hne,
    Nat.cast_ofNat]
  exact pair_smul_sum_exData hne hx hy

private lemma univ_centroid_exData :
    (Finset.univ : Finset (Fin 3)).centroid ℝ exData = exCenter := by
  rw [centroid_eq_inv_card_smul_sum Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin,
    ← dataBarycenter_eq_smul_sum, ← exCenter_eq_dataBarycenter]

private lemma inf'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))) ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
  fin_cases j <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma msscObj_two_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    msscObj exData ![u, v] = (1 / 3 : ℝ) *
      (min (‖r2Pt 0 0 - u‖ ^ 2) (‖r2Pt 0 0 - v‖ ^ 2) +
       min (‖r2Pt 1 0 - u‖ ^ 2) (‖r2Pt 1 0 - v‖ ^ 2) +
       min (‖r2Pt 0 1 - u‖ ^ 2) (‖r2Pt 0 1 - v‖ ^ 2)) := by
  rw [msscObj_apply, Fin.sum_univ_three]
  simp only [inf'_fin_two, exData_zero, exData_one, exData_two, vec2_zero, vec2_one]
  norm_num [add_assoc]

private lemma mem_attractionIndexSet_two_zero_iff {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin 2 → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    i ∈ attractionIndexSet a x 0 ↔ ‖a i - x 0‖ ^ 2 ≤ ‖a i - x 1‖ ^ 2 := by
  rw [mem_attractionIndexSet_iff, Fin.forall_fin_two]
  exact ⟨fun h ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h.2,
    fun h ↦ ⟨le_rfl, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩⟩

private lemma mem_attractionIndexSet_two_one_iff {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin 2 → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    i ∈ attractionIndexSet a x 1 ↔ ‖a i - x 1‖ ^ 2 ≤ ‖a i - x 0‖ ^ 2 := by
  rw [mem_attractionIndexSet_iff, Fin.forall_fin_two]
  exact ⟨fun h ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h.1,
    fun h ↦ ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h, le_rfl⟩⟩

private lemma mem_naturalClusterIdx_two_zero_iff {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin 2 → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    i ∈ naturalClusterIdx a x 0 ↔ ‖a i - x 0‖ ^ 2 ≤ ‖a i - x 1‖ ^ 2 := by
  rw [mem_naturalClusterIdx_iff, mem_naturalCluster_iff, mem_attractionSet_iff]
  refine ⟨fun ⟨⟨_, hle⟩, _⟩ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hle 1),
    fun hsq ↦ ⟨⟨Set.mem_range_self i, fun q ↦ ?_⟩, fun p hp ↦ ?_⟩⟩
  · fin_cases q <;> [exact le_rfl; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
  · fin_cases p <;> simp at hp

private lemma mem_naturalClusterIdx_two_one_iff {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin 2 → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    i ∈ naturalClusterIdx a x 1 ↔ ‖a i - x 1‖ ^ 2 < ‖a i - x 0‖ ^ 2 := by
  rw [mem_naturalClusterIdx_iff, mem_naturalCluster_iff, mem_attractionSet_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨_, hle, _⟩, hprev⟩
    have hne : ‖a i - x 1‖ ≠ ‖a i - x 0‖ := fun heq ↦
      hprev 0 (by decide) ((mem_attractionSet_iff a x 0 (a i)).mpr
        ⟨Set.mem_range_self i, fun q ↦ by fin_cases q <;> [exact le_rfl; exact heq.symm.le]⟩)
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (lt_of_le_of_ne hle hne)
  · intro hlt_sq
    have hlt := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq
    refine ⟨⟨Set.mem_range_self i, hlt.le, le_rfl⟩, fun p hp hpattr ↦ ?_⟩
    fin_cases p
    · linarith [((mem_attractionSet_iff a x 0 (a i)).mp hpattr).2 1]
    · simp at hp

private lemma mem_activeIndexSet_two_zero_iff {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin 2 → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (0 : Fin 2) ∈ activeIndexSet a x i ↔ ‖a i - x 0‖ ^ 2 ≤ ‖a i - x 1‖ ^ 2 :=
  (mem_activeIndexSet_iff_mem_attractionIndexSet a x i 0).trans
    (mem_attractionIndexSet_two_zero_iff a x i)

private lemma mem_activeIndexSet_two_one_iff {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin 2 → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (1 : Fin 2) ∈ activeIndexSet a x i ↔ ‖a i - x 1‖ ^ 2 ≤ ‖a i - x 0‖ ^ 2 :=
  (mem_activeIndexSet_iff_mem_attractionIndexSet a x i 1).trans
    (mem_attractionIndexSet_two_one_iff a x i)

private lemma activeIndexSet_two_card_eq_one_iff {n m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (x : Fin 2 → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (activeIndexSet a x i).card = 1 ↔ ‖a i - x 0‖ ^ 2 ≠ ‖a i - x 1‖ ^ 2 := by
  constructor
  · intro hcard heq
    have hsub : ({0, 1} : Finset (Fin 2)) ⊆ activeIndexSet a x i := fun q _ ↦ by
      rcases fin_two_eq_zero_or_one q with rfl | rfl
      · exact (mem_activeIndexSet_two_zero_iff a x i).mpr heq.le
      · exact (mem_activeIndexSet_two_one_iff a x i).mpr heq.symm.le
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)] at h2
    omega
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : activeIndexSet a x i = {0} := by
        ext q; rcases fin_two_eq_zero_or_one q with rfl | rfl
        · exact iff_of_true ((mem_activeIndexSet_two_zero_iff a x i).mpr hlt.le)
            (Finset.mem_singleton_self _)
        · exact iff_of_false
            (fun h ↦ by linarith [(mem_activeIndexSet_two_one_iff a x i).mp h])
            (Finset.mem_singleton.not.mpr one_ne_zero)
      rw [heq, Finset.card_singleton]
    · have heq : activeIndexSet a x i = {1} := by
        ext q; rcases fin_two_eq_zero_or_one q with rfl | rfl
        · exact iff_of_false
            (fun h ↦ by linarith [(mem_activeIndexSet_two_zero_iff a x i).mp h])
            (Finset.mem_singleton.not.mpr zero_ne_one)
        · exact iff_of_true ((mem_activeIndexSet_two_one_iff a x i).mpr hgt.le)
            (Finset.mem_singleton_self _)
      rw [heq, Finset.card_singleton]

private lemma naturalClusterIdx_exData_zero_eq {u v : EuclideanSpace ℝ (Fin 2)}
    (s : Finset (Fin 3))
    (h0 : ‖r2Pt 0 0 - u‖ ^ 2 ≤ ‖r2Pt 0 0 - v‖ ^ 2 ↔ (0 : Fin 3) ∈ s)
    (h1 : ‖r2Pt 1 0 - u‖ ^ 2 ≤ ‖r2Pt 1 0 - v‖ ^ 2 ↔ (1 : Fin 3) ∈ s)
    (h2 : ‖r2Pt 0 1 - u‖ ^ 2 ≤ ‖r2Pt 0 1 - v‖ ^ 2 ↔ (2 : Fin 3) ∈ s) :
    naturalClusterIdx exData ![u, v] 0 = s := by
  ext i; revert i; rw [forall_fin_three]
  simpa only [mem_naturalClusterIdx_two_zero_iff, exData_zero, exData_one, exData_two,
    vec2_zero, vec2_one] using And.intro h0 (And.intro h1 h2)

private lemma naturalClusterIdx_exData_one_eq {u v : EuclideanSpace ℝ (Fin 2)}
    (s : Finset (Fin 3))
    (h0 : ‖r2Pt 0 0 - v‖ ^ 2 < ‖r2Pt 0 0 - u‖ ^ 2 ↔ (0 : Fin 3) ∈ s)
    (h1 : ‖r2Pt 1 0 - v‖ ^ 2 < ‖r2Pt 1 0 - u‖ ^ 2 ↔ (1 : Fin 3) ∈ s)
    (h2 : ‖r2Pt 0 1 - v‖ ^ 2 < ‖r2Pt 0 1 - u‖ ^ 2 ↔ (2 : Fin 3) ∈ s) :
    naturalClusterIdx exData ![u, v] 1 = s := by
  ext i; revert i; rw [forall_fin_three]
  simpa only [mem_naturalClusterIdx_two_one_iff, exData_zero, exData_one, exData_two,
    vec2_zero, vec2_one] using And.intro h0 (And.intro h1 h2)

private lemma kmeansStep_two_ne_ne {u v u' v' : EuclideanSpace ℝ (Fin 2)}
    {s₀ s₁ : Finset (Fin 3)} (hs₀ : s₀.Nonempty) (hs₁ : s₁.Nonempty)
    (h0 : naturalClusterIdx exData ![u, v] 0 = s₀)
    (h1 : naturalClusterIdx exData ![u, v] 1 = s₁)
    (hc0 : s₀.centroid ℝ exData = u') (hc1 : s₁.centroid ℝ exData = v') :
    kmeansStep exData ![u, v] = ![u', v'] := by
  funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl
  · rw [kmeansStep_apply_of_nonempty _ _ (h0 ▸ hs₀), h0, hc0, vec2_zero]
  · rw [kmeansStep_apply_of_nonempty _ _ (h1 ▸ hs₁), h1, hc1, vec2_one]

private lemma kmeansStep_two_ne_empty {u v u' : EuclideanSpace ℝ (Fin 2)}
    {s₀ : Finset (Fin 3)} (hs₀ : s₀.Nonempty)
    (h0 : naturalClusterIdx exData ![u, v] 0 = s₀)
    (h1 : naturalClusterIdx exData ![u, v] 1 = ∅)
    (hc0 : s₀.centroid ℝ exData = u') :
    kmeansStep exData ![u, v] = ![u', v] := by
  funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl
  · rw [kmeansStep_apply_of_nonempty _ _ (h0 ▸ hs₀), h0, hc0, vec2_zero]
  · rw [kmeansStep_apply_of_not_nonempty _ _ (by rw [h1]; exact Finset.not_nonempty_empty)]
    rfl

private lemma mem_exBallUnion_iff_sq (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ exBallUnion ↔ ∃ i : Fin 3, ‖y - exData i‖ ^ 2 ≤ ‖exData i - exCenter‖ ^ 2 := by
  rw [mem_exBallUnion_iff]
  exact exists_congr fun i ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

private lemma notMem_exBallUnion_of_sq_gt (x y : ℝ)
    (h0 : 2 / 9 < x ^ 2 + y ^ 2)
    (h1 : 5 / 9 < (x - 1) ^ 2 + y ^ 2)
    (h2 : 5 / 9 < x ^ 2 + (y - 1) ^ 2) :
    r2Pt x y ∉ exBallUnion := by
  rw [mem_exBallUnion_iff_sq]; push Not
  intro i; revert i; rw [forall_fin_three]
  simp only [exData_zero, exData_one, exData_two, exCenter_def, norm_r2Pt_sub_sq]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma exCenter_mem_interior_exBallUnion : exCenter ∈ interior exBallUnion := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 9, by norm_num, fun z hz ↦ ?_⟩
  by_contra hnot
  rw [mem_exBallUnion_iff_sq] at hnot; push Not at hnot
  have h0 := hnot 0; have h1 := hnot 1; have h2 := hnot 2
  have hz_sq : ‖z - exCenter‖ ^ 2 < (1 / 9 : ℝ) ^ 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact sq_lt_sq' (by linarith [norm_nonneg (z - exCenter)]) hz
  rw [exCenter_def, norm_sub_r2Pt_sq] at hz_sq
  rw [exData_zero, norm_sub_r2Pt_sq, exCenter_def, norm_r2Pt_sub_sq] at h0
  rw [exData_one, norm_sub_r2Pt_sq, exCenter_def, norm_r2Pt_sub_sq] at h1
  rw [exData_two, norm_sub_r2Pt_sq, exCenter_def, norm_r2Pt_sub_sq] at h2
  set dx : ℝ := z.ofLp 0 - 1 / 3
  set dy : ℝ := z.ofLp 1 - 1 / 3
  have hz0 : z.ofLp 0 = dx + 1 / 3 := by ring
  have hz1 : z.ofLp 1 = dy + 1 / 3 := by ring
  rw [hz0, hz1] at h0 h1 h2
  have hu : 0 < 2 / 3 * (dx + dy) + (dx ^ 2 + dy ^ 2) := by linarith
  have hv : 0 < 2 / 3 * (-2 * dx + dy) + (dx ^ 2 + dy ^ 2) := by linarith
  have hw : 0 < 2 / 3 * (dx - 2 * dy) + (dx ^ 2 + dy ^ 2) := by linarith
  have hr2_pos : 0 < dx ^ 2 + dy ^ 2 := by nlinarith
  nlinarith

private lemma exData_attraction_partition {x : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hx : IsNontrivialLocalSolution exData x) :
    Disjoint (attractionIndexSet exData x 0) (attractionIndexSet exData x 1) ∧
      attractionIndexSet exData x 0 ∪ attractionIndexSet exData x 1 = Finset.univ ∧
      (attractionIndexSet exData x 0).card + (attractionIndexSet exData x 1).card = 3 := by
  have hcard1 := card_activeIndexSet_eq_one_of_isNontrivialLocalSolution hx
  have hdisj : Disjoint (attractionIndexSet exData x 0) (attractionIndexSet exData x 1) := by
    rw [Finset.disjoint_left]; intro i hi0 hi1
    have hsub : ({0, 1} : Finset (Fin 2)) ⊆ activeIndexSet exData x i := fun q _ ↦ by
      rcases fin_two_eq_zero_or_one q with rfl | rfl
      · exact (mem_activeIndexSet_iff_mem_attractionIndexSet exData x i 0).mpr hi0
      · exact (mem_activeIndexSet_iff_mem_attractionIndexSet exData x i 1).mpr hi1
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)] at h2
    have h1' := hcard1 i; omega
  have hunion : attractionIndexSet exData x 0 ∪ attractionIndexSet exData x 1 = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨q, hq⟩ := activeIndexSet_nonempty exData x i
    fin_cases q
    · left; exact (mem_activeIndexSet_iff_mem_attractionIndexSet exData x i 0).mp hq
    · right; exact (mem_activeIndexSet_iff_mem_attractionIndexSet exData x i 1).mp hq
  have hsum := Finset.card_union_add_card_inter
    (attractionIndexSet exData x 0) (attractionIndexSet exData x 1)
  rw [hunion, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_univ, Fintype.card_fin,
    Finset.card_empty, add_zero] at hsum
  exact ⟨hdisj, hunion, hsum.symm⟩

private lemma eq_core_of_card_one_two {x : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hdisj : Disjoint (attractionIndexSet exData x 0) (attractionIndexSet exData x 1))
    (hunion : attractionIndexSet exData x 0 ∪ attractionIndexSet exData x 1 = Finset.univ)
    (hcard0 : (attractionIndexSet exData x 0).card = 2)
    (hcard1 : (attractionIndexSet exData x 1).card = 1)
    (hcent : ∀ j : Fin 2, (attractionIndexSet exData x j).Nonempty →
      x j = ((attractionIndexSet exData x j).card : ℝ)⁻¹ •
        ∑ i ∈ attractionIndexSet exData x j, exData i) :
    x ∈ ({exBar, exHat, exTilde} : Set (Fin 2 → EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hcard1
  have hI0_eq : attractionIndexSet exData x 0 = Finset.univ \ {i₁} := by
    ext i
    have hmem_u : i ∈ attractionIndexSet exData x 0 ∪ attractionIndexSet exData x 1 :=
      hunion ▸ Finset.mem_univ i
    have hnot_i : ¬(i ∈ attractionIndexSet exData x 0 ∧ i ∈ attractionIndexSet exData x 1) :=
      fun h ↦ Finset.disjoint_left.mp hdisj h.1 h.2
    rw [Finset.mem_union, hi₁, Finset.mem_singleton] at hmem_u
    rw [hi₁, Finset.mem_singleton] at hnot_i
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun hi0 ↦ ⟨Finset.mem_univ i, fun heq ↦ hnot_i ⟨hi0, heq⟩⟩,
      fun ⟨_, hne⟩ ↦ hmem_u.resolve_right hne⟩
  have hx0 : x 0 = (2 : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet exData x 0, exData i := by
    simpa only [hcard0, Nat.cast_ofNat] using hcent 0 (Finset.card_pos.mp (by omega))
  have hx1 : x 1 = exData i₁ := by
    have hc1 := hcent 1 (hi₁ ▸ Finset.singleton_nonempty i₁)
    rw [hi₁, Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton] at hc1
    exact hc1
  rcases fin_three_eq i₁ with rfl | rfl | rfl
  · left
    have hI0 : attractionIndexSet exData x 0 = {1, 2} := by rw [hI0_eq]; decide
    funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl
    · rw [hx0, hI0]; exact pair_smul_sum_exData (by decide : (1 : Fin 3) ≠ 2)
        (by rw [exData_one, exData_two]; norm_num) (by rw [exData_one, exData_two]; norm_num)
    · rw [hx1, exBar_apply, vec2_one, exData_zero]
  · right; left
    have hI0 : attractionIndexSet exData x 0 = {0, 2} := by rw [hI0_eq]; decide
    funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl
    · rw [hx0, hI0]; exact pair_smul_sum_exData (by decide : (0 : Fin 3) ≠ 2)
        (by rw [exData_zero, exData_two]; norm_num) (by rw [exData_zero, exData_two]; norm_num)
    · rw [hx1, exHat_apply, vec2_one, exData_one]
  · right; right
    have hI0 : attractionIndexSet exData x 0 = {0, 1} := by rw [hI0_eq]; decide
    funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl
    · rw [hx0, hI0]; exact pair_smul_sum_exData (by decide : (0 : Fin 3) ≠ 1)
        (by rw [exData_zero, exData_one]; norm_num) (by rw [exData_zero, exData_one]; norm_num)
    · rw [hx1, exTilde_apply, vec2_one, exData_two]

private lemma eq_center_pair_of_empty {x : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hx : IsNontrivialLocalSolution exData x)
    (hunion : attractionIndexSet exData x 0 ∪ attractionIndexSet exData x 1 = Finset.univ)
    (h1 : attractionIndexSet exData x 1 = ∅) :
    x 0 = exCenter ∧ x 1 ∉ exBallUnion := by
  obtain ⟨_, hcent, hball⟩ := necessary_optimality_condition hx
  have h0 : attractionIndexSet exData x 0 = Finset.univ := by rwa [h1, Finset.union_empty] at hunion
  have hx0 : x 0 = exCenter := by
    have hc := hcent 0 (h0 ▸ Finset.univ_nonempty)
    rwa [h0, Finset.card_univ, Fintype.card_fin, ← dataBarycenter_eq_smul_sum,
      ← exCenter_eq_dataBarycenter] at hc
  refine ⟨hx0, fun hmem ↦ ?_⟩
  rw [mem_exBallUnion_iff] at hmem
  obtain ⟨p, hp⟩ := hmem
  exact hball 1 h1 ((mem_attractionBallUnion_iff exData x (x 1)).mpr
    ⟨0, p, h0 ▸ Finset.mem_univ p, hx0 ▸ hp⟩)

end Helpers

section Example1

/-- Example 1(a) (, line 285): starting from `(a¹, a²)`, one $k$-means
step yields `((0, 1/2), a²)`, which is a fixed point with objective value `1 / 6`. -/
theorem kmeans_example_a :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![exData 0, exData 1]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := kmeansStep exData x₀
    naturalClusterIdx exData x₀ 0 = {0, 2} ∧
      naturalClusterIdx exData x₀ 1 = {1} ∧
      x₁ = ![r2Pt 0 (1 / 2), exData 1] ∧
      naturalClusterIdx exData x₁ 0 = {0, 2} ∧
      naturalClusterIdx exData x₁ 1 = {1} ∧
      kmeansStopWith 0 exData x₁ ∧
      msscObj exData x₁ = 1 / 6 := by
  intro x₀ x₁
  have h0_0 : naturalClusterIdx exData x₀ 0 = {0, 2} :=
    naturalClusterIdx_exData_zero_eq {0, 2}
      (iff_of_true (by simp only [exData_zero, exData_one, norm_r2Pt_sub_sq]; norm_num)
        (by decide))
      (iff_of_false (by simp only [exData_zero, exData_one, norm_r2Pt_sub_sq]; norm_num)
        (by decide))
      (iff_of_true (by simp only [exData_zero, exData_one, norm_r2Pt_sub_sq]; norm_num)
        (by decide))
  have h0_1 : naturalClusterIdx exData x₀ 1 = {1} :=
    naturalClusterIdx_exData_one_eq {1}
      (iff_of_false (by simp only [exData_zero, exData_one, norm_r2Pt_sub_sq]; norm_num)
        (by decide))
      (iff_of_true (by simp only [exData_zero, exData_one, norm_r2Pt_sub_sq]; norm_num)
        (by decide))
      (iff_of_false (by simp only [exData_zero, exData_one, norm_r2Pt_sub_sq]; norm_num)
        (by decide))
  have hx₁ : x₁ = ![r2Pt 0 (1 / 2), exData 1] :=
    kmeansStep_two_ne_ne (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _) h0_0 h0_1
      (pair_centroid_exData (by decide : (0 : Fin 3) ≠ 2)
        (by rw [exData_zero, exData_two]; norm_num) (by rw [exData_zero, exData_two]; norm_num))
      (singleton_centroid_exData 1)
  have h1_0 : naturalClusterIdx exData x₁ 0 = {0, 2} := by
    rw [hx₁]; exact naturalClusterIdx_exData_zero_eq {0, 2}
      (iff_of_true (by simp only [exData_one, norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_false (by simp only [exData_one, norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_true (by simp only [exData_one, norm_r2Pt_sub_sq]; norm_num) (by decide))
  have h1_1 : naturalClusterIdx exData x₁ 1 = {1} := by
    rw [hx₁]; exact naturalClusterIdx_exData_one_eq {1}
      (iff_of_false (by simp only [exData_one, norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_true (by simp only [exData_one, norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_false (by simp only [exData_one, norm_r2Pt_sub_sq]; norm_num) (by decide))
  have hstep1 : kmeansStep exData x₁ = x₁ := by
    rw [hx₁]
    exact kmeansStep_two_ne_ne (Finset.insert_nonempty _ _) (Finset.singleton_nonempty _)
      (hx₁ ▸ h1_0) (hx₁ ▸ h1_1)
      (pair_centroid_exData (by decide : (0 : Fin 3) ≠ 2)
        (by rw [exData_zero, exData_two]; norm_num) (by rw [exData_zero, exData_two]; norm_num))
      (singleton_centroid_exData 1)
  have hobj : msscObj exData x₁ = 1 / 6 := by
    rw [hx₁, exData_one, msscObj_two_eq]; simp only [norm_r2Pt_sub_sq]; norm_num
  exact ⟨h0_0, h0_1, hx₁, h1_0, h1_1, (kmeansStopWith_zero_iff exData x₁).mpr hstep1, hobj⟩

/-- Example 1(b) (, line 287): starting from `((1/4, 3/4), (2, 3))`,
the clusters are `{0, 1, 2}` and `∅`, updating to `((1/3, 1/3), (2, 3))` with objective `4 / 9`. -/
theorem kmeans_example_b :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![r2Pt (1 / 4) (3 / 4), r2Pt 2 3]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := kmeansStep exData x₀
    naturalClusterIdx exData x₀ 0 = {0, 1, 2} ∧
      naturalClusterIdx exData x₀ 1 = ∅ ∧
      x₁ = ![r2Pt (1 / 3) (1 / 3), r2Pt 2 3] ∧
      msscObj exData x₁ = 4 / 9 := by
  intro x₀ x₁
  have h0_0 : naturalClusterIdx exData x₀ 0 = {0, 1, 2} :=
    naturalClusterIdx_exData_zero_eq {0, 1, 2}
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
  have h0_1 : naturalClusterIdx exData x₀ 1 = ∅ :=
    naturalClusterIdx_exData_one_eq ∅
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
  have hx₁ : x₁ = ![r2Pt (1 / 3) (1 / 3), r2Pt 2 3] :=
    kmeansStep_two_ne_empty Finset.univ_nonempty (h0_0.trans (by decide)) h0_1
      (univ_centroid_exData.trans exCenter_def)
  have hobj : msscObj exData x₁ = 4 / 9 := by
    rw [hx₁, msscObj_two_eq]; simp only [norm_r2Pt_sub_sq]; norm_num
  exact ⟨h0_0, h0_1, hx₁, hobj⟩

/-- Counterexample witnessing that the objective value in Example 1(b) (line 287 of
`arXiv:1810.02057v1`) is `4 / 9` rather than `1 / 3`. -/
theorem counterexample_kmeans_example_b_obj :
    msscObj exData ![r2Pt (1 / 3) (1 / 3), r2Pt 2 3] ≠ 1 / 3 := by
  have h := kmeans_example_b.2.2.2
  rw [kmeans_example_b.2.2.1] at h
  linarith

/-- Example 1(c) (, line 289): starting from `((0, 1), (0, 0))`, the
clusters are `{2}` and `{0, 1}`, updating to `((0, 1), (1/2, 0))` with objective `1 / 6`. -/
theorem kmeans_example_c :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![r2Pt 0 1, r2Pt 0 0]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := kmeansStep exData x₀
    naturalClusterIdx exData x₀ 0 = {2} ∧
      naturalClusterIdx exData x₀ 1 = {0, 1} ∧
      x₁ = ![r2Pt 0 1, r2Pt (1 / 2) 0] ∧
      msscObj exData x₁ = 1 / 6 := by
  intro x₀ x₁
  have h0_0 : naturalClusterIdx exData x₀ 0 = {2} :=
    naturalClusterIdx_exData_zero_eq {2}
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
  have h0_1 : naturalClusterIdx exData x₀ 1 = {0, 1} :=
    naturalClusterIdx_exData_one_eq {0, 1}
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
  have hx₁ : x₁ = ![r2Pt 0 1, r2Pt (1 / 2) 0] :=
    kmeansStep_two_ne_ne (Finset.singleton_nonempty _) (Finset.insert_nonempty _ _) h0_0 h0_1
      ((singleton_centroid_exData 2).trans exData_two)
      (pair_centroid_exData (by decide : (0 : Fin 3) ≠ 1)
        (by rw [exData_zero, exData_one]; norm_num) (by rw [exData_zero, exData_one]; norm_num))
  have hobj : msscObj exData x₁ = 1 / 6 := by
    rw [hx₁, msscObj_two_eq]; simp only [norm_r2Pt_sub_sq]; norm_num
  exact ⟨h0_0, h0_1, hx₁, hobj⟩

/-- Example 1(d) (, line 291): starting from `((0, 0), (1/2, 1/2))`, the
clusters are `{0}` and `{1, 2}`, leaving the centroids unchanged with objective `1 / 3`. -/
theorem kmeans_example_d :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![r2Pt 0 0, r2Pt (1 / 2) (1 / 2)]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := kmeansStep exData x₀
    naturalClusterIdx exData x₀ 0 = {0} ∧
      naturalClusterIdx exData x₀ 1 = {1, 2} ∧
      x₁ = ![r2Pt 0 0, r2Pt (1 / 2) (1 / 2)] ∧
      msscObj exData x₁ = 1 / 3 := by
  intro x₀ x₁
  have h0_0 : naturalClusterIdx exData x₀ 0 = {0} :=
    naturalClusterIdx_exData_zero_eq {0}
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
  have h0_1 : naturalClusterIdx exData x₀ 1 = {1, 2} :=
    naturalClusterIdx_exData_one_eq {1, 2}
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; norm_num) (by decide))
  have hx₁ : x₁ = ![r2Pt 0 0, r2Pt (1 / 2) (1 / 2)] :=
    kmeansStep_two_ne_ne (Finset.singleton_nonempty _) (Finset.insert_nonempty _ _) h0_0 h0_1
      ((singleton_centroid_exData 0).trans exData_zero)
      (pair_centroid_exData (by decide : (1 : Fin 3) ≠ 2)
        (by rw [exData_one, exData_two]; norm_num) (by rw [exData_one, exData_two]; norm_num))
  have hobj : msscObj exData x₁ = 1 / 3 := by
    rw [hx₁, msscObj_two_eq]; simp only [norm_r2Pt_sub_sq]; norm_num
  exact ⟨h0_0, h0_1, hx₁, hobj⟩

/-- Counterexample witnessing that the objective value in Example 1(d) (line 291 of
`arXiv:1810.02057v1`) is `1 / 3` rather than `4 / 9`. -/
theorem counterexample_kmeans_example_d_obj :
    msscObj exData ![r2Pt 0 0, r2Pt (1 / 2) (1 / 2)] ≠ 4 / 9 := by
  have h := kmeans_example_d.2.2.2
  rw [kmeans_example_d.2.2.1] at h
  linarith

/-- Example 1(e) (, line 293): starting from
`((1/3, 1/3), (1 + √5/3, 0))`, the clusters are `{0, 1, 2}` and `∅`, so the point is a fixed
point (`kmeansStopWith 0`) with objective `4 / 9`. -/
theorem kmeans_example_e :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![r2Pt (1 / 3) (1 / 3), r2Pt (1 + Real.sqrt 5 / 3) 0]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := kmeansStep exData x₀
    naturalClusterIdx exData x₀ 0 = {0, 1, 2} ∧
      naturalClusterIdx exData x₀ 1 = ∅ ∧
      x₁ = x₀ ∧
      kmeansStopWith 0 exData x₀ ∧
      msscObj exData x₁ = 4 / 9 := by
  intro x₀ x₁
  have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h0_0 : naturalClusterIdx exData x₀ 0 = {0, 1, 2} :=
    naturalClusterIdx_exData_zero_eq {0, 1, 2}
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; nlinarith) (by decide))
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; nlinarith) (by decide))
      (iff_of_true (by simp only [norm_r2Pt_sub_sq]; nlinarith) (by decide))
  have h0_1 : naturalClusterIdx exData x₀ 1 = ∅ :=
    naturalClusterIdx_exData_one_eq ∅
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; nlinarith) (by decide))
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; nlinarith) (by decide))
      (iff_of_false (by simp only [norm_r2Pt_sub_sq]; nlinarith) (by decide))
  have hx₁ : x₁ = x₀ :=
    kmeansStep_two_ne_empty Finset.univ_nonempty (h0_0.trans (by decide)) h0_1
      (univ_centroid_exData.trans exCenter_def)
  have hobj : msscObj exData x₁ = 4 / 9 := by
    rw [hx₁, msscObj_two_eq]; simp only [norm_r2Pt_sub_sq]
    rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    norm_num
  exact ⟨h0_0, h0_1, hx₁, (kmeansStopWith_zero_iff exData x₀).mpr hx₁, hobj⟩

end Example1

section Example2

/-- Example 2 (, line 470): up to component permutation, every global
solution of `exData` lies in `{exBar, exHat, exTilde}`. -/
theorem basic_example_global_subset (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hx : IsGlobalSolution exData x) :
    ∃ σ : Equiv.Perm (Fin 2),
      x ∘ σ ∈ ({exBar, exHat, exTilde} : Set (Fin 2 → EuclideanSpace ℝ (Fin 2))) := by
  have hx_nt := nontriviality_of_global_solution (by decide : 2 ≤ 3) exData_pairwise_ne hx
  obtain ⟨_, hcent, _⟩ := necessary_optimality_condition hx_nt
  obtain ⟨hdisj, hunion, hsum⟩ := exData_attraction_partition hx_nt
  have hc0_pos : 1 ≤ (attractionIndexSet exData x 0).card :=
    Finset.card_pos.mpr (attractionIndexSet_nonempty_of_isGlobalSolution
      (by decide : 2 ≤ 3) exData_pairwise_ne hx 0)
  have hc1_pos : 1 ≤ (attractionIndexSet exData x 1).card :=
    Finset.card_pos.mpr (attractionIndexSet_nonempty_of_isGlobalSolution
      (by decide : 2 ≤ 3) exData_pairwise_ne hx 1)
  have hcases : (attractionIndexSet exData x 0).card = 2 ∨
      (attractionIndexSet exData x 1).card = 2 := by omega
  rcases hcases with hc0 | hc1
  · have hc1 : (attractionIndexSet exData x 1).card = 1 := by omega
    exact ⟨Equiv.refl (Fin 2), eq_core_of_card_one_two hdisj hunion hc0 hc1 hcent⟩
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hs0 : attractionIndexSet exData (x ∘ σ) 0 = attractionIndexSet exData x 1 := by
      ext i; simp [σ, mem_attractionIndexSet_iff]
    have hs1 : attractionIndexSet exData (x ∘ σ) 1 = attractionIndexSet exData x 0 := by
      ext i; simp [σ, mem_attractionIndexSet_iff]
    refine ⟨σ, eq_core_of_card_one_two ?_ ?_ (by rw [hs0]; exact hc1) (by rw [hs1]; omega) ?_⟩
    · rw [hs0, hs1]; exact hdisj.symm
    · rw [hs0, hs1, Finset.union_comm]; exact hunion
    · intro j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> intro hj
      · rw [hs0] at hj ⊢; exact hcent 1 hj
      · rw [hs1] at hj ⊢; exact hcent 0 hj

/-- Example 2 (, line 472): objective values at the three core candidate
solutions `exBar`, `exHat`, and `exTilde`. -/
theorem basic_example_values :
    msscObj exData exBar = 1 / 3 ∧
      msscObj exData exHat = 1 / 6 ∧
      msscObj exData exTilde = 1 / 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exBar_def, msscObj_two_eq]; simp only [norm_r2Pt_sub_sq]; norm_num
  · rw [exHat_def, msscObj_two_eq]; simp only [norm_r2Pt_sub_sq]; norm_num
  · rw [exTilde_def, msscObj_two_eq]; simp only [norm_r2Pt_sub_sq]; norm_num

/-- Example 2 (, line 472): `exHat` and `exTilde` are global solutions,
while `exBar` is a nontrivial local solution that is not a global solution. -/
theorem basic_example_solutions :
    IsGlobalSolution exData exHat ∧
      IsGlobalSolution exData exTilde ∧
      ¬ IsGlobalSolution exData exBar ∧
      IsNontrivialLocalSolution exData exBar ∧
      IsLocalSolution exData exBar := by
  obtain ⟨hvBar, hvHat, hvTilde⟩ := basic_example_values
  obtain ⟨xStar, hxStar⟩ := exists_isGlobalSolution (k := 2) exData
  obtain ⟨σ, hmem⟩ := basic_example_global_subset xStar hxStar
  have hvStar : msscObj exData xStar = 1 / 6 := by
    have hperm := (msscObj_comp_perm exData xStar σ).symm
    have hle_hat : msscObj exData xStar ≤ 1 / 6 := hvHat ▸ hxStar exHat
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2 | h3
    · rw [hperm, h1, hvBar] at hle_hat; linarith
    · rw [hperm, h2, hvHat]
    · rw [hperm, h3, hvTilde]
  have hHat_glob : IsGlobalSolution exData exHat := fun x' ↦ by
    rw [hvHat, ← hvStar]; exact hxStar x'
  have hTilde_glob : IsGlobalSolution exData exTilde := fun x' ↦ by
    rw [hvTilde, ← hvStar]; exact hxStar x'
  have hBar_not_glob : ¬ IsGlobalSolution exData exBar := fun hglob ↦ by
    have hle := hglob exHat; linarith
  have hBar_nt : IsNontrivialLocalSolution exData exBar := by
    have hI0 : attractionIndexSet exData exBar 0 = {1, 2} := by
      ext i; revert i; rw [forall_fin_three]
      simp only [mem_attractionIndexSet_two_zero_iff, exBar_apply, exData_zero, exData_one,
        exData_two, vec2_zero, vec2_one, norm_r2Pt_sub_sq]
      exact ⟨iff_of_false (by norm_num) (by decide), iff_of_true (by norm_num) (by decide),
        iff_of_true (by norm_num) (by decide)⟩
    have hI1 : attractionIndexSet exData exBar 1 = {0} := by
      ext i; revert i; rw [forall_fin_three]
      simp only [mem_attractionIndexSet_two_one_iff, exBar_apply, exData_zero, exData_one,
        exData_two, vec2_zero, vec2_one, norm_r2Pt_sub_sq]
      exact ⟨iff_of_true (by norm_num) (by decide), iff_of_false (by norm_num) (by decide),
        iff_of_false (by norm_num) (by decide)⟩
    refine sufficient_optimality_condition ?_ ?_ ?_ ?_
    · intro j₁ j₂ hne
      rcases fin_two_eq_zero_or_one j₁ with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one j₂ with rfl | rfl
      · exact absurd rfl hne
      · simp [exBar_apply, r2Pt_eq_iff]
      · simp [exBar_apply, r2Pt_eq_iff]
      · exact absurd rfl hne
    · intro i; rw [activeIndexSet_two_card_eq_one_iff]
      revert i; rw [forall_fin_three]
      simp only [exBar_apply, exData_zero, exData_one, exData_two, vec2_zero, vec2_one,
        norm_r2Pt_sub_sq, ne_eq]
      norm_num
    · intro j _; rcases fin_two_eq_zero_or_one j with rfl | rfl
      · rw [hI0, Finset.card_pair (by decide : (1 : Fin 3) ≠ 2), Nat.cast_ofNat,
          exBar_apply, vec2_zero]
        exact (pair_smul_sum_exData (by decide : (1 : Fin 3) ≠ 2)
          (by rw [exData_one, exData_two]; norm_num)
          (by rw [exData_one, exData_two]; norm_num)).symm
      · rw [hI1, Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton,
          exData_zero, exBar_apply, vec2_one]
    · intro j hj; rcases fin_two_eq_zero_or_one j with rfl | rfl
      · rw [hI0] at hj; exact absurd hj (by decide)
      · rw [hI1] at hj; exact absurd hj (by decide)
  exact ⟨hHat_glob, hTilde_glob, hBar_not_glob, hBar_nt, hBar_nt.isLocalSolution⟩

end Example2

section Example3

/-- Example 3 (, line 475): complete characterization of the
nontrivial local solutions of `exData` up to component permutations. -/
theorem local_solutions_example_iff (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    IsNontrivialLocalSolution exData x ↔
      ∃ σ : Equiv.Perm (Fin 2),
        x ∘ σ ∈ ({exBar, exHat, exTilde} : Set (Fin 2 → EuclideanSpace ℝ (Fin 2))) ∨
          ((x ∘ σ) 0 = exCenter ∧ (x ∘ σ) 1 ∉ exBallUnion) := by
  constructor
  · intro hx
    have hsolve : ∀ y : Fin 2 → EuclideanSpace ℝ (Fin 2),
        IsNontrivialLocalSolution exData y →
        (attractionIndexSet exData y 1).card ≤ (attractionIndexSet exData y 0).card →
        y ∈ ({exBar, exHat, exTilde} : Set (Fin 2 → EuclideanSpace ℝ (Fin 2))) ∨
          (y 0 = exCenter ∧ y 1 ∉ exBallUnion) := by
      intro y hy hle
      obtain ⟨_, hcent, _⟩ := necessary_optimality_condition hy
      obtain ⟨hdisj, hunion, hsum⟩ := exData_attraction_partition hy
      have hcases : (attractionIndexSet exData y 1).card = 0 ∨
          (attractionIndexSet exData y 1).card = 1 := by omega
      rcases hcases with hc1 | hc1
      · exact Or.inr (eq_center_pair_of_empty hy hunion (Finset.card_eq_zero.mp hc1))
      · exact Or.inl (eq_core_of_card_one_two hdisj hunion (by omega) hc1 hcent)
    by_cases hle : (attractionIndexSet exData x 1).card ≤ (attractionIndexSet exData x 0).card
    · exact ⟨Equiv.refl (Fin 2), hsolve x hx hle⟩
    · refine ⟨Equiv.swap 0 1, hsolve (x ∘ Equiv.swap 0 1) (hx.comp_perm _) ?_⟩
      have hs0 : attractionIndexSet exData (x ∘ Equiv.swap 0 1) 0 =
          attractionIndexSet exData x 1 := by ext i; simp [mem_attractionIndexSet_iff]
      have hs1 : attractionIndexSet exData (x ∘ Equiv.swap 0 1) 1 =
          attractionIndexSet exData x 0 := by ext i; simp [mem_attractionIndexSet_iff]
      rw [hs0, hs1]; omega
  · rintro ⟨σ, hcases⟩
    suffices hperm : IsNontrivialLocalSolution exData (x ∘ σ) by
      have h := hperm.comp_perm σ.symm
      rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
    rcases hcases with hcore | ⟨hy0, hy1⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcore
      rcases hcore with h1 | h2 | h3
      · rw [h1]; exact basic_example_solutions.2.2.2.1
      · rw [h2]; exact nontriviality_of_global_solution (by decide : 2 ≤ 3) exData_pairwise_ne
          basic_example_solutions.1
      · rw [h3]; exact nontriviality_of_global_solution (by decide : 2 ≤ 3) exData_pairwise_ne
          basic_example_solutions.2.1
    · have hgt : ∀ i : Fin 3, ‖exData i - exCenter‖ < ‖exData i - (x ∘ σ) 1‖ := by
        intro i; rw [mem_exBallUnion_iff] at hy1; push Not at hy1
        simpa only [norm_sub_rev] using hy1 i
      have hI0 : attractionIndexSet exData (x ∘ σ) 0 = Finset.univ := by
        ext i; simp only [mem_attractionIndexSet_iff, Finset.mem_univ, iff_true]
        intro q; revert q; rw [Fin.forall_fin_two]
        exact ⟨le_rfl, by rw [hy0]; exact (hgt i).le⟩
      have hI1 : attractionIndexSet exData (x ∘ σ) 1 = ∅ := by
        ext i; simp only [mem_attractionIndexSet_iff, Finset.notMem_empty, iff_false, not_forall]
        exact ⟨0, by rw [hy0]; exact not_le_of_gt (hgt i)⟩
      refine sufficient_optimality_condition ?_ ?_ ?_ ?_
      · intro j₁ j₂ hne
        rcases fin_two_eq_zero_or_one j₁ with rfl | rfl <;>
          rcases fin_two_eq_zero_or_one j₂ with rfl | rfl
        · exact absurd rfl hne
        · intro heq; have h0 := hgt 0; rw [← hy0, heq, norm_sub_rev] at h0; exact lt_irrefl _ h0
        · intro heq; have h0 := hgt 0; rw [← hy0, ← heq, norm_sub_rev] at h0; exact lt_irrefl _ h0
        · exact absurd rfl hne
      · intro i; rw [activeIndexSet_two_card_eq_one_iff, hy0]
        intro heq
        linarith [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq, hgt i]
      · intro j hj; rcases fin_two_eq_zero_or_one j with rfl | rfl
        · rw [hI0, Finset.card_univ, Fintype.card_fin, ← dataBarycenter_eq_smul_sum,
            ← exCenter_eq_dataBarycenter, hy0]
        · rw [hI1] at hj; exact absurd hj Finset.not_nonempty_empty
      · intro j hj hmem
        rcases fin_two_eq_zero_or_one j with rfl | rfl
        · rw [hI0] at hj; exact absurd hj (by decide)
        · rw [mem_attractionBallUnion_iff] at hmem
          obtain ⟨q, p, hp, hle⟩ := hmem
          rcases fin_two_eq_zero_or_one q with rfl | rfl
          · rw [hy0, norm_sub_rev] at hle; linarith [hgt p]
          · rw [hI1] at hp; exact Finset.notMem_empty p hp

/-- Example 3 (, line 476): the set of nontrivial local solutions
of `exData` is unbounded and not closed. -/
theorem local_solutions_example_unbounded_and_not_isClosed :
    ¬ Bornology.IsBounded
        {x : Fin 2 → EuclideanSpace ℝ (Fin 2) | IsNontrivialLocalSolution exData x} ∧
      ¬ IsClosed
        {x : Fin 2 → EuclideanSpace ℝ (Fin 2) | IsNontrivialLocalSolution exData x} := by
  let S : Set (Fin 2 → EuclideanSpace ℝ (Fin 2)) := {x | IsNontrivialLocalSolution exData x}
  have hmem_ray : ∀ t : ℝ, 2 ≤ t → ![exCenter, r2Pt t 0] ∈ S := by
    intro t ht
    rw [Set.mem_ofPred_eq, local_solutions_example_iff]
    refine ⟨Equiv.refl (Fin 2), Or.inr ⟨rfl, ?_⟩⟩
    exact notMem_exBallUnion_of_sq_gt t 0 (by nlinarith) (by nlinarith) (by nlinarith)
  refine ⟨?_, ?_⟩
  · intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    set t : ℝ := max 2 (|C| + 1)
    have hnorm_le : ‖(![exCenter, r2Pt t 0] : Fin 2 → EuclideanSpace ℝ (Fin 2))‖ ≤ C :=
      hC _ (hmem_ray t (le_max_left _ _))
    have h1_le : ‖r2Pt t 0‖ ≤ ‖(![exCenter, r2Pt t 0] : Fin 2 → EuclideanSpace ℝ (Fin 2))‖ :=
      norm_le_pi_norm (![exCenter, r2Pt t 0] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 1
    have ht_le : t ≤ ‖r2Pt t 0‖ := by
      have habs : |(r2Pt t 0).ofLp 0| ≤ ‖r2Pt t 0‖ := PiLp.norm_apply_le (r2Pt t 0) 0
      simpa [abs_of_nonneg (by linarith [le_max_left 2 (|C| + 1)] : 0 ≤ t)] using habs
    have htC : |C| + 1 ≤ t := le_max_right _ _
    linarith [le_abs_self C]
  · intro hclosed
    let u : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ ![exCenter, r2Pt (1 + Real.sqrt 5 / 3 + 1 / ((n : ℝ) + 1)) 0]
    let xe : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![exCenter, r2Pt (1 + Real.sqrt 5 / 3) 0]
    have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hu_mem : ∀ n : ℕ, u n ∈ S := by
      intro n
      rw [Set.mem_ofPred_eq, local_solutions_example_iff]
      refine ⟨Equiv.refl (Fin 2), Or.inr ⟨rfl, ?_⟩⟩
      have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact notMem_exBallUnion_of_sq_gt (1 + Real.sqrt 5 / 3 + 1 / ((n : ℝ) + 1)) 0
        (by nlinarith) (by nlinarith) (by nlinarith)
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds xe) := by
      rw [tendsto_pi_nhds]; intro j; rcases fin_two_eq_zero_or_one j with rfl | rfl
      · simp [u, xe]
      · rw [tendsto_iff_norm_sub_tendsto_zero]
        have hnorm_eq : (fun n : ℕ ↦ ‖u n 1 - xe 1‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
          ext n
          have hsq : ‖u n 1 - xe 1‖ ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
            simp only [u, xe, vec2_one, norm_r2Pt_sub_sq]; ring
          have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hpos).mp hsq.le)
            ((sq_le_sq₀ hpos (norm_nonneg _)).mp hsq.symm.le)
        rw [hnorm_eq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hxe_mem : xe ∈ S := hclosed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
    rw [Set.mem_ofPred_eq, local_solutions_example_iff] at hxe_mem
    obtain ⟨σ, hcases⟩ := hxe_mem
    rcases hcases with hcore | ⟨_, hnot_ball⟩
    · have hobj_xe : msscObj exData xe = 4 / 9 := by
        have h5 := kmeans_example_e.2.2.2.2
        rwa [kmeans_example_e.2.2.1, ← exCenter_def] at h5
      have hperm := (msscObj_comp_perm exData xe σ).symm
      obtain ⟨hvBar, hvHat, hvTilde⟩ := basic_example_values
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcore
      rcases hcore with h1 | h2 | h3
      · rw [hperm, h1, hvBar] at hobj_xe; linarith
      · rw [hperm, h2, hvHat] at hobj_xe; linarith
      · rw [hperm, h3, hvTilde] at hobj_xe; linarith
    · have hxe1_in : (xe ∘ σ) 1 ∈ exBallUnion := by
        rcases perm_fin_two_eq σ with rfl | rfl
        · rw [mem_exBallUnion_iff_sq]; refine ⟨1, ?_⟩
          simp only [xe, Function.comp_apply, Equiv.refl_apply, vec2_one, exData_one,
            exCenter_def, norm_r2Pt_sub_sq]; nlinarith
        · rw [mem_exBallUnion_iff_sq]; refine ⟨0, ?_⟩
          simp only [xe, Function.comp_apply, Equiv.swap_apply_right, vec2_zero, exData_zero,
            exCenter_def, norm_r2Pt_sub_sq]; nlinarith
      exact hnot_ball hxe1_in

end Example3

section Example4

/-- Example 4 (, lines 478–480): items (a) and (c) of
Example 1 are global solutions, items (b) and (d) are local-nonglobal solutions, and item (e)
lies on the boundary of `exBallUnion` with `activeIndexSet exData x_e 1 = {0, 1}` and is not a
local solution. -/
theorem convergence_analysis_example_items :
    IsGlobalSolution exData ![r2Pt 0 (1 / 2), exData 1] ∧
      IsGlobalSolution exData ![r2Pt 0 1, r2Pt (1 / 2) 0] ∧
      (IsLocalSolution exData ![r2Pt (1 / 3) (1 / 3), r2Pt 2 3] ∧
        ¬ IsGlobalSolution exData ![r2Pt (1 / 3) (1 / 3), r2Pt 2 3]) ∧
      (IsLocalSolution exData ![r2Pt 0 0, r2Pt (1 / 2) (1 / 2)] ∧
        ¬ IsGlobalSolution exData ![r2Pt 0 0, r2Pt (1 / 2) (1 / 2)]) ∧
      (let xe : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
        ![r2Pt (1 / 3) (1 / 3), r2Pt (1 + Real.sqrt 5 / 3) 0]
      exData 1 ∈ attractionSet exData xe 0 ∩ attractionSet exData xe 1 ∧
        activeIndexSet exData xe 1 = {0, 1} ∧
        xe 1 ∈ frontier exBallUnion ∧
        ¬ IsLocalSolution exData xe) := by
  obtain ⟨_, hvHat, _⟩ := basic_example_values
  obtain ⟨hHat_glob, hTilde_glob, hBar_not_glob, _, hBar_loc⟩ := basic_example_solutions
  have ha_eq : (![r2Pt 0 (1 / 2), exData 1] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = exHat := by
    funext j; fin_cases j <;> simp [exHat_apply]
  have hc_eq : (![r2Pt 0 1, r2Pt (1 / 2) 0] : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
      exTilde ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> simp [exTilde_apply]
  have hd_eq : (![r2Pt 0 0, r2Pt (1 / 2) (1 / 2)] : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
      exBar ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> simp [exBar_apply]
  have hb_nt : IsNontrivialLocalSolution exData ![r2Pt (1 / 3) (1 / 3), r2Pt 2 3] := by
    rw [local_solutions_example_iff]
    refine ⟨Equiv.refl (Fin 2), Or.inr ⟨exCenter_def.symm, ?_⟩⟩
    exact notMem_exBallUnion_of_sq_gt 2 3 (by norm_num) (by norm_num) (by norm_num)
  have hb_not_glob : ¬ IsGlobalSolution exData ![r2Pt (1 / 3) (1 / 3), r2Pt 2 3] := by
    intro hglob
    have hobj_b := kmeans_example_b.2.2.2
    rw [kmeans_example_b.2.2.1] at hobj_b
    linarith [hglob exHat]
  have hd_not_glob : ¬ IsGlobalSolution exData ![r2Pt 0 0, r2Pt (1 / 2) (1 / 2)] := by
    intro hglob; rw [hd_eq] at hglob
    exact hBar_not_glob (by simpa [Function.comp_assoc] using hglob.comp_perm (Equiv.swap 0 1))
  refine ⟨ha_eq ▸ hHat_glob, hc_eq ▸ hTilde_glob.comp_perm (Equiv.swap 0 1),
    ⟨hb_nt.isLocalSolution, hb_not_glob⟩,
    ⟨hd_eq ▸ hBar_loc.comp_perm (Equiv.swap 0 1), hd_not_glob⟩, ?_⟩
  intro xe
  have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hdist_eq : ‖exData 1 - xe 0‖ ^ 2 = ‖exData 1 - xe 1‖ ^ 2 := by
    simp only [xe, exData_one, vec2_zero, vec2_one, norm_r2Pt_sub_sq]; nlinarith
  have hattr0 : exData 1 ∈ attractionSet exData xe 0 := by
    rw [← mem_attractionIndexSet_iff_mem_attractionSet, mem_attractionIndexSet_two_zero_iff]
    exact hdist_eq.le
  have hattr1 : exData 1 ∈ attractionSet exData xe 1 := by
    rw [← mem_attractionIndexSet_iff_mem_attractionSet, mem_attractionIndexSet_two_one_iff]
    exact hdist_eq.symm.le
  have hact1 : activeIndexSet exData xe 1 = {0, 1} := by
    ext q; rcases fin_two_eq_zero_or_one q with rfl | rfl
    · exact iff_of_true ((mem_activeIndexSet_two_zero_iff exData xe 1).mpr hdist_eq.le)
        (Finset.mem_insert_self _ _)
    · exact iff_of_true ((mem_activeIndexSet_two_one_iff exData xe 1).mpr hdist_eq.symm.le)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hfront : xe 1 ∈ frontier exBallUnion := by
    have hclosed : IsClosed exBallUnion :=
      isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
    rw [frontier, hclosed.closure_eq, Set.mem_sdiff]
    refine ⟨?_, fun hint ↦ ?_⟩
    · rw [mem_exBallUnion_iff_sq]; refine ⟨1, ?_⟩
      simp only [xe, vec2_one, exData_one, exCenter_def, norm_r2Pt_sub_sq]; nlinarith
    · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      obtain ⟨ε, hε, hsub⟩ := hint
      let z : EuclideanSpace ℝ (Fin 2) := r2Pt (1 + Real.sqrt 5 / 3 + ε / 2) 0
      have hz_ball : z ∈ Metric.ball (xe 1) ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖z - xe 1‖ ^ 2 = (ε / 2) ^ 2 := by
          simp only [z, xe, vec2_one, norm_r2Pt_sub_sq]; ring
        linarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq.le]
      exact notMem_exBallUnion_of_sq_gt (1 + Real.sqrt 5 / 3 + ε / 2) 0
        (by nlinarith) (by nlinarith) (by nlinarith) (hsub hz_ball)
  have hnot_loc : ¬ IsLocalSolution exData xe := by
    intro hloc
    have hdist_comp : HasDistinctComponents xe := by
      intro j₁ j₂ hne
      rcases fin_two_eq_zero_or_one j₁ with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one j₂ with rfl | rfl
      · exact absurd rfl hne
      · intro heq
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
        dsimp only [xe] at h0
        rw [vec2_zero, vec2_one, r2Pt_apply, r2Pt_apply, vec2_zero, vec2_zero] at h0
        linarith
      · intro heq
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
        dsimp only [xe] at h0
        rw [vec2_one, vec2_zero, r2Pt_apply, r2Pt_apply, vec2_zero, vec2_zero] at h0
        linarith
      · exact absurd rfl hne
    have hcard := card_activeIndexSet_eq_one_of_isNontrivialLocalSolution ⟨hloc, hdist_comp⟩ 1
    rw [hact1, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)] at hcard
    omega
  exact ⟨⟨hattr0, hattr1⟩, hact1, hfront, hnot_loc⟩

/-- Example 4 (, lines 479–480): for every `y` on the
boundary `frontier exBallUnion`, the centroid pair `![exCenter, y]` is not a local solution. -/
theorem convergence_analysis_example_frontier :
    ∀ y ∈ frontier exBallUnion, ¬ IsLocalSolution exData ![exCenter, y] := by
  intro y hy hloc
  have hclosed : IsClosed exBallUnion :=
    isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
  rw [frontier, hclosed.closure_eq, Set.mem_sdiff] at hy
  obtain ⟨hy_in, hy_not_int⟩ := hy
  have hy_ne : y ≠ exCenter := fun heq ↦ hy_not_int (heq ▸ exCenter_mem_interior_exBallUnion)
  have hdist : HasDistinctComponents ![exCenter, y] := by
    intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Ne.symm]
  have hle_all : ∀ i : Fin 3, ‖exData i - exCenter‖ ≤ ‖exData i - y‖ := by
    intro i; by_contra hlt; push Not at hlt
    have hsub : Metric.ball (exData i) ‖exData i - exCenter‖ ⊆ exBallUnion := fun z hz ↦ by
      rw [mem_exBallUnion_iff]
      exact ⟨i, le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)⟩
    have hy_nhds : exBallUnion ∈ nhds y := by
      rw [Metric.mem_nhds_iff]
      refine ⟨‖exData i - exCenter‖ - ‖exData i - y‖, sub_pos.mpr hlt, fun z hz ↦ hsub ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have htri : ‖z - exData i‖ ≤ ‖z - y‖ + ‖exData i - y‖ := by
        calc ‖z - exData i‖ = ‖(z - y) - (exData i - y)‖ := by abel_nf
          _ ≤ ‖z - y‖ + ‖exData i - y‖ := norm_sub_le _ _
      linarith
    exact hy_not_int (mem_interior_iff_mem_nhds.mpr hy_nhds)
  rw [mem_exBallUnion_iff] at hy_in
  obtain ⟨i₀, hi₀⟩ := hy_in
  rw [norm_sub_rev] at hi₀
  have heq_i₀ : ‖exData i₀ - exCenter‖ = ‖exData i₀ - y‖ := le_antisymm (hle_all i₀) hi₀
  have h0_mem : (0 : Fin 2) ∈ activeIndexSet exData ![exCenter, y] i₀ := by
    rw [mem_activeIndexSet_two_zero_iff]; simp only [vec2_zero, vec2_one, heq_i₀]; rfl
  have h1_mem : (1 : Fin 2) ∈ activeIndexSet exData ![exCenter, y] i₀ := by
    rw [mem_activeIndexSet_two_one_iff]; simp only [vec2_zero, vec2_one, heq_i₀]; rfl
  have hsub_act : ({0, 1} : Finset (Fin 2)) ⊆ activeIndexSet exData ![exCenter, y] i₀ := by
    intro q _; rcases fin_two_eq_zero_or_one q with rfl | rfl <;> assumption
  have h2_le := Finset.card_le_card hsub_act
  rw [Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)] at h2_le
  have hcard1 := card_activeIndexSet_eq_one_of_isNontrivialLocalSolution ⟨hloc, hdist⟩ i₀
  omega

end Example4

end Papers.arxiv_1810_02057
