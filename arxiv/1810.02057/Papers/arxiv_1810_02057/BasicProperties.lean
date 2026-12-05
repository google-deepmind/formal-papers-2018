module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen, "Qualitative Properties of the Minimum
Sum-of-Squares Clustering Problem", arXiv:1810.02057 (v1), https://arxiv.org/abs/1810.02057v1.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1810_02057.Defs

/-!
# Basic Qualitative Properties of the MSSC Problem

Formalization of Section 2 results from Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen,
*Qualitative Properties of the Minimum Sum-of-Squares Clustering Problem* (`arXiv:1810.02057v1`,
`CYY_p1_181004f.tex`).

## Main declarations

- **Equivalence of `(1)` and `(2)`**:
  `Papers.arxiv_1810_02057.isGlobalSolution_of_isBasicSolution`,
  `Papers.arxiv_1810_02057.isBasicSolution_naturalIncidence_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.isGlobalSolution_iff_exists_isBasicSolution`,
  `Papers.arxiv_1810_02057.equivalence_prop`.
- **Natural clustering nonemptiness**:
  `Papers.arxiv_1810_02057.naturalCluster_nonempty_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.natural_clustering_property`,
  `Papers.arxiv_1810_02057.naturalClusterIdx_nonempty_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.naturalClusterIdx_nonempty_of_isGlobalSolution_of_pairwise`.
- **Local solution centroid formula**:
  `Papers.arxiv_1810_02057.eq_centroid_attractionIndexSet_of_isLocalSolution`,
  `Papers.arxiv_1810_02057.eq_inv_card_smul_sum_of_isLocalSolution`,
  `Papers.arxiv_1810_02057.thm_local_solutions`.
- **Existence, finiteness, and global centroid formula**:
  `Papers.arxiv_1810_02057.exists_isGlobalSolution`,
  `Papers.arxiv_1810_02057.exists_isBasicSolution`,
  `Papers.arxiv_1810_02057.isAttractiveComponent_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.attractionIndexSet_nonempty_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.eq_centroid_attractionIndexSet_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.eq_inv_card_smul_sum_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.finite_globalSolutionSet`,
  `Papers.arxiv_1810_02057.finite_basicSolutionSet`, `Papers.arxiv_1810_02057.thm_basic_facts`.
- **Distinctness of global solution components and counterexample**:
  `Papers.arxiv_1810_02057.hasDistinctComponents_of_isGlobalSolution_of_le_card_image`,
  `Papers.arxiv_1810_02057.hasDistinctComponents_of_isGlobalSolution`,
  `Papers.arxiv_1810_02057.counterexample_prop_distinct_components`.
- **Degenerate non-distinct-data examples**:
  `Papers.arxiv_1810_02057.rem_degenerate_case_two`,
  `Papers.arxiv_1810_02057.rem_degenerate_case_four`.
- **Containment in subset barycenters, convex hull, and data ball**:
  `Papers.arxiv_1810_02057.isGlobalSolution_mem_subsetBarycenterSet`,
  `Papers.arxiv_1810_02057.isGlobalSolution_mem_convexHull`,
  `Papers.arxiv_1810_02057.isGlobalSolution_mem_closedBall_dataRadius`,
  `Papers.arxiv_1810_02057.isLocalSolution_attractive_mem_subsetBarycenterSet`,
  `Papers.arxiv_1810_02057.isLocalSolution_attractive_mem_convexHull`,
  `Papers.arxiv_1810_02057.isLocalSolution_attractive_mem_closedBall_dataRadius`.

## Source correspondence

From `CYY_p1_181004f.tex` (`arXiv:1810.02057v1`):
- Proposition  (lines 177–186): `isGlobalSolution_of_isBasicSolution`,
  `isBasicSolution_naturalIncidence_of_isGlobalSolution`,
  `isGlobalSolution_iff_exists_isBasicSolution`, `equivalence_prop`.
- Proposition  (lines 188–193):
  `naturalCluster_nonempty_of_isGlobalSolution`, `natural_clustering_property`,
  `naturalClusterIdx_nonempty_of_isGlobalSolution`,
  `naturalClusterIdx_nonempty_of_isGlobalSolution_of_pairwise`.
- Theorem  (lines 194–224): `exists_isGlobalSolution`,
  `exists_isBasicSolution`, `isAttractiveComponent_of_isGlobalSolution`,
  `attractionIndexSet_nonempty_of_isGlobalSolution`,
  `eq_centroid_attractionIndexSet_of_isGlobalSolution`,
  `eq_inv_card_smul_sum_of_isGlobalSolution`, `finite_globalSolutionSet`, `finite_basicSolutionSet`,
  `thm_basic_facts`.
- Proposition  (lines 226–231):
  `hasDistinctComponents_of_isGlobalSolution_of_le_card_image`,
  `hasDistinctComponents_of_isGlobalSolution`, `counterexample_prop_distinct_components`.
- Remark  (line 233): `rem_degenerate_case_two`,
  `rem_degenerate_case_four`.
- Theorem  (lines 238–242):
  `eq_centroid_attractionIndexSet_of_isLocalSolution`, `eq_inv_card_smul_sum_of_isLocalSolution`,
  `thm_local_solutions`.
- Remark on `\mathcal{B} \subset \mathrm{co}\, A \subset \bar{B}(\mathbf{a}^0, \rho)` (line 246):
  `isGlobalSolution_mem_subsetBarycenterSet`, `isGlobalSolution_mem_convexHull`,
  `isGlobalSolution_mem_closedBall_dataRadius`,
  `isLocalSolution_attractive_mem_subsetBarycenterSet`,
  `isLocalSolution_attractive_mem_convexHull`,
  `isLocalSolution_attractive_mem_closedBall_dataRadius`.

## Formalization Notes

- Proposition  (lines 226–231 of `arXiv:1810.02057v1`) states that
  every global solution of `(2)` has pairwise distinct components without listing the standing
  hypothesis `k ≤ m` and pairwise distinctness of the data points (or `k ≤ |range a|`), and its
  proof writes `k ≤ n` instead of `k ≤ m`. Without `k ≤ |range a|`, repeated data points yield
  global solutions with repeated components (`counterexample_prop_distinct_components`); the
  repaired statements are `hasDistinctComponents_of_isGlobalSolution_of_le_card_image` and
  `hasDistinctComponents_of_isGlobalSolution`.
- Theorem  and the remark at line 246 implicitly rely on the section's
  standing assumptions `1 ≤ k ≤ m` and pairwise distinct data points
  (`Pairwise (fun i₁ i₂ ↦ a i₁ ≠ a i₂)`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_1810_02057

open ProbabilityTheory

section EquivalenceProp
variable {n m k : ℕ} [NeZero k]

/-- Any centroid-incidence pair `(x, α)` solving `(1)` yields a global solution `x` of `(2)`. -/
theorem isGlobalSolution_of_isBasicSolution {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {α : Fin m → Fin k → ℝ}
    (h : IsBasicSolution a x α) : IsGlobalSolution a x := by
  intro x'
  calc msscObj a x
      ≤ msscPsi a x α := msscObj_le_msscPsi a x h.isIncidenceMatrix
    _ ≤ msscPsi a x' (naturalIncidence a x') := h.le x' (isIncidenceMatrix_naturalIncidence a x')
    _ = msscObj a x' := msscPsi_naturalIncidence_eq_msscObj a x'

/-- Any global solution `x` of `(2)`, paired with its natural incidence matrix
`naturalIncidence a x`, is a basic solution of `(1)`. -/
theorem isBasicSolution_naturalIncidence_of_isGlobalSolution
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : IsGlobalSolution a x) : IsBasicSolution a x (naturalIncidence a x) := by
  refine ⟨isIncidenceMatrix_naturalIncidence a x, fun x' α' hα' ↦ ?_⟩
  calc msscPsi a x (naturalIncidence a x)
      = msscObj a x := msscPsi_naturalIncidence_eq_msscObj a x
    _ ≤ msscObj a x' := hx.le x'
    _ ≤ msscPsi a x' α' := msscObj_le_msscPsi a x' hα'

/-- Equivalence characterization: `x` is a global solution of `(2)` iff `(x, α)` is a basic
solution of `(1)` for some incidence matrix `α`. -/
theorem isGlobalSolution_iff_exists_isBasicSolution (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsGlobalSolution a x ↔ ∃ α, IsBasicSolution a x α :=
  ⟨fun hx ↦ ⟨naturalIncidence a x, isBasicSolution_naturalIncidence_of_isGlobalSolution hx⟩,
    fun ⟨_, h⟩ ↦ isGlobalSolution_of_isBasicSolution h⟩

/-- Bundled equivalence between `(1)` and `(2)`: every basic solution projects to a global
solution, and every global solution lifts via `naturalIncidence` to a basic solution. -/
theorem equivalence_prop (a : Fin m → EuclideanSpace ℝ (Fin n))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    (∀ α, IsBasicSolution a x α → IsGlobalSolution a x) ∧
      (IsGlobalSolution a x → IsBasicSolution a x (naturalIncidence a x)) :=
  ⟨fun _ h ↦ isGlobalSolution_of_isBasicSolution h,
    isBasicSolution_naturalIncidence_of_isGlobalSolution⟩

end EquivalenceProp

section NaturalClusteringProperty
variable {n m k : ℕ} [NeZero k]

private lemma card_image_eq_of_pairwise_ne {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hdist : Pairwise fun i₁ i₂ ↦ f i₁ ≠ f i₂) :
    (Finset.univ.image f).card = Fintype.card α := by
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by_contra fun hne ↦ hdist hne heq
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]

/-- Sharp nonemptiness of every natural cluster of a global solution under `k ≤ |range a|`. -/
theorem naturalCluster_nonempty_of_isGlobalSolution {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hk : k ≤ (Finset.univ.image a).card)
    (hx : IsGlobalSolution a x) : ∀ j : Fin k, (naturalCluster a x j).Nonempty := by
  classical
  intro j₀
  by_contra hnot
  have h_empty : naturalCluster a x j₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
  have hex : ∃ (i₁ : Fin m) (j₁ : Fin k), a i₁ ∈ naturalCluster a x j₁ ∧ a i₁ ≠ x j₁ := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.univ.image a ⊆ (Finset.univ.erase j₀).image x := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      have hrange : a i ∈ ⋃ j : Fin k, naturalCluster a x j := by
        rw [iUnion_naturalCluster_eq_range]
        exact Set.mem_range_self i
      rcases Set.mem_iUnion.mp hrange with ⟨j, hj⟩
      have hne : j ≠ j₀ := fun h ↦ by
        subst h
        rw [h_empty] at hj
        exact hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩,
        (hnone i j hj).symm⟩
    have hcard_le : (Finset.univ.image a).card ≤ k - 1 := by
      calc (Finset.univ.image a).card
          ≤ ((Finset.univ.erase j₀).image x).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.erase j₀).card := Finset.card_image_le
        _ = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    have hkpos : 0 < k := NeZero.pos k
    omega
  obtain ⟨i₁, j₁, hi₁_nat, hi₁_ne⟩ := hex
  let xtilde : Fin k → EuclideanSpace ℝ (Fin n) := Function.update x j₀ (a i₁)
  have hle_pt : ∀ i : Fin m,
      Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i - xtilde r‖ ^ 2) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i - x r‖ ^ 2) := by
    intro i
    obtain ⟨q, ⟨_, hq⟩, _⟩ :=
      (naturalClusterIdx_isClusterPartition a x).existsUnique_mem_of_mem (Finset.mem_univ i)
    have hq_nat : a i ∈ naturalCluster a x q := (mem_naturalClusterIdx_iff a x q i).mp hq
    have hq_ne : q ≠ j₀ := fun h ↦ by
      subst h
      rw [h_empty] at hq_nat
      exact hq_nat
    have hq_attr : i ∈ attractionIndexSet a x q :=
      (mem_attractionIndexSet_iff_mem_attractionSet a x q i).mpr
        (naturalCluster_subset_attractionSet a x q hq_nat)
    have hq_eq : ‖a i - x q‖ ^ 2 =
        Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i - x r‖ ^ 2) :=
      (mem_attractionIndexSet_iff_sq_eq_inf' a x q i).mp hq_attr
    calc Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i - xtilde r‖ ^ 2)
        ≤ ‖a i - xtilde q‖ ^ 2 :=
          Finset.inf'_le (fun r ↦ ‖a i - xtilde r‖ ^ 2) (Finset.mem_univ q)
      _ = ‖a i - x q‖ ^ 2 := by simp [xtilde, Function.update_of_ne hq_ne]
      _ = Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i - x r‖ ^ 2) := hq_eq
  have hlt_i₁ :
      Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i₁ - xtilde r‖ ^ 2) <
        Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i₁ - x r‖ ^ 2) := by
    have h0 : Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i₁ - xtilde r‖ ^ 2) ≤ 0 := by
      calc Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i₁ - xtilde r‖ ^ 2)
          ≤ ‖a i₁ - xtilde j₀‖ ^ 2 :=
            Finset.inf'_le (fun r ↦ ‖a i₁ - xtilde r‖ ^ 2) (Finset.mem_univ j₀)
        _ = 0 := by simp [xtilde]
    have hpos : 0 < ‖a i₁ - x j₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi₁_ne))
    have hi₁_attr : i₁ ∈ attractionIndexSet a x j₁ :=
      (mem_attractionIndexSet_iff_mem_attractionSet a x j₁ i₁).mpr
        (naturalCluster_subset_attractionSet a x j₁ hi₁_nat)
    have hi₁_eq : ‖a i₁ - x j₁‖ ^ 2 =
        Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i₁ - x r‖ ^ 2) :=
      (mem_attractionIndexSet_iff_sq_eq_inf' a x j₁ i₁).mp hi₁_attr
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hcard_pos : 0 < (Finset.univ.image a).card := lt_of_lt_of_le (NeZero.pos k) hk
    have hle_m : (Finset.univ.image a).card ≤ m := by
      calc (Finset.univ.image a).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Finset.card_fin m
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hcard_pos hle_m)
  have hsum_lt :
      ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i - xtilde r‖ ^ 2) <
        ∑ i : Fin m, Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ‖a i - x r‖ ^ 2) :=
    Finset.sum_lt_sum (fun i _ ↦ hle_pt i) ⟨i₁, Finset.mem_univ i₁, hlt_i₁⟩
  have hobj_lt : msscObj a xtilde < msscObj a x := by
    rw [msscObj_apply, msscObj_apply]
    exact mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hm_pos)
  exact hobj_lt.not_ge (hx.le xtilde)

/-- Under `k ≤ m` and pairwise distinct data points, every natural cluster associated with a
global solution of `(2)` is nonempty. -/
theorem natural_clustering_property {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    (naturalCluster a x j).Nonempty := by
  have hk : k ≤ (Finset.univ.image a).card := by
    rw [card_image_eq_of_pairwise_ne hdist, Fintype.card_fin]
    exact hkm
  exact naturalCluster_nonempty_of_isGlobalSolution hk hx j

private lemma naturalClusterIdx_nonempty_of_naturalCluster_nonempty
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)} {j : Fin k}
    (hne : (naturalCluster a x j).Nonempty) : (naturalClusterIdx a x j).Nonempty := by
  rcases hne with ⟨y, hy⟩
  rcases naturalCluster_subset_range a x j hy with ⟨i, rfl⟩
  exact ⟨i, (mem_naturalClusterIdx_iff a x j i).mpr hy⟩

/-- Sharp index-set nonemptiness for natural clusters of a global solution under `k ≤ |range a|`.
-/
theorem naturalClusterIdx_nonempty_of_isGlobalSolution {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hk : k ≤ (Finset.univ.image a).card)
    (hx : IsGlobalSolution a x) (j : Fin k) : (naturalClusterIdx a x j).Nonempty :=
  naturalClusterIdx_nonempty_of_naturalCluster_nonempty
    (naturalCluster_nonempty_of_isGlobalSolution hk hx j)

/-- Index-set nonemptiness for natural clusters of a global solution under `k ≤ m` and pairwise
distinct data points. -/
theorem naturalClusterIdx_nonempty_of_isGlobalSolution_of_pairwise
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    (naturalClusterIdx a x j).Nonempty :=
  naturalClusterIdx_nonempty_of_naturalCluster_nonempty
    (natural_clustering_property hkm hdist hx j)

end NaturalClusteringProperty

section LocalSolutions
variable {n m k : ℕ} [NeZero k]

private lemma centroid_eq_inv_card_smul_sum {s : Finset (Fin m)} (hs : s.Nonempty)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    s.centroid ℝ a = (s.card : ℝ)⁻¹ • ∑ i ∈ s, a i := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp [Finset.centroidWeights_apply, ← Finset.smul_sum]

/-- If `x` is a local solution of `(2)` and `attractionIndexSet a x j` is nonempty, then `x j`
equals the centroid `(attractionIndexSet a x j).centroid ℝ a`. -/
theorem eq_centroid_attractionIndexSet_of_isLocalSolution
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)} {j : Fin k}
    (hx : IsLocalSolution a x) (hj : (attractionIndexSet a x j).Nonempty) :
    x j = (attractionIndexSet a x j).centroid ℝ a := by
  classical
  set Ij : Finset (Fin m) := attractionIndexSet a x j
  set c : EuclideanSpace ℝ (Fin n) := Ij.centroid ℝ a
  by_contra hne
  have hc_ne : c ≠ x j := fun h ↦ hne h.symm
  have hnorm_pos : 0 < ‖c - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne)
  have hloc : IsLocalMin (fun z : EuclideanSpace ℝ (Fin n) ↦
      msscObj a (Function.update x j z)) (x j) := hx.isLocalMin_update j
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff_ball] at hloc
  obtain ⟨ε, hε, hmin⟩ := hloc
  let t : ℝ := min (1 / 2) (ε / (2 * ‖c - x j‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hnorm_pos))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_mul_lt : t * ‖c - x j‖ < ε := by
    have hle : t * ‖c - x j‖ ≤ (ε / (2 * ‖c - x j‖)) * ‖c - x j‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have heq : (ε / (2 * ‖c - x j‖)) * ‖c - x j‖ = ε / 2 := by
      field_simp [hnorm_pos.ne']
    linarith
  let z : EuclideanSpace ℝ (Fin n) := x j + t • (c - x j)
  have hz_ball : z ∈ Metric.ball (x j) ε := by
    rw [Metric.mem_ball, dist_eq_norm, show z - x j = t • (c - x j) by simp [z],
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact ht_mul_lt
  have hle_obj : msscObj a x ≤ msscObj a (Function.update x j z) := by
    have h := hmin z hz_ball
    simpa only [Function.update_eq_self] using h
  have hsum_Ij :
      ∑ i ∈ Ij, Finset.univ.inf' Finset.univ_nonempty
        (fun q ↦ ‖a i - Function.update x j z q‖ ^ 2) ≤ clusterWCSS Ij a z := by
    rw [clusterWCSS_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - Function.update x j z q‖ ^ 2)
        ≤ ‖a i - Function.update x j z j‖ ^ 2 :=
          Finset.inf'_le (fun q ↦ ‖a i - Function.update x j z q‖ ^ 2) (Finset.mem_univ j)
      _ = ‖a i - z‖ ^ 2 := by rw [Function.update_self]
  have hsum_Ij_x :
      ∑ i ∈ Ij, Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - x q‖ ^ 2) =
        clusterWCSS Ij a (x j) := by
    rw [clusterWCSS_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact ((mem_attractionIndexSet_iff_sq_eq_inf' a x j i).mp hi).symm
  have hsum_compl :
      ∑ i ∈ Ijᶜ, Finset.univ.inf' Finset.univ_nonempty
          (fun q ↦ ‖a i - Function.update x j z q‖ ^ 2) ≤
        ∑ i ∈ Ijᶜ, Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - x q‖ ^ 2) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_not : i ∉ Ij := (Finset.mem_compl.mp hi)
    obtain ⟨q₀, _, hq₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun q : Fin k ↦ ‖a i - x q‖ ^ 2)
    have hq₀_ne : q₀ ≠ j := fun h ↦ by
      subst h
      exact hi_not ((mem_attractionIndexSet_iff_sq_eq_inf' a x q₀ i).mpr hq₀.symm)
    calc Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - Function.update x j z q‖ ^ 2)
        ≤ ‖a i - Function.update x j z q₀‖ ^ 2 :=
          Finset.inf'_le (fun q ↦ ‖a i - Function.update x j z q‖ ^ 2) (Finset.mem_univ q₀)
      _ = ‖a i - x q₀‖ ^ 2 := by rw [Function.update_of_ne hq₀_ne]
      _ = Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - x q‖ ^ 2) := hq₀.symm
  have hwcss_lt : clusterWCSS Ij a z < clusterWCSS Ij a (x j) := by
    rw [clusterWCSS_eq_centroid_add hj a z, clusterWCSS_eq_centroid_add hj a (x j)]
    have hcz : c - z = (1 - t) • (c - x j) := by
      simp only [z]
      rw [sub_smul, one_smul]
      abel
    have hnorm_cz : ‖c - z‖ = (1 - t) * ‖c - x j‖ := by
      rw [hcz, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt_one.le)]
    have hsq_lt : ‖c - z‖ ^ 2 < ‖c - x j‖ ^ 2 := by
      rw [hnorm_cz, mul_pow]
      have h1mt_sq_lt : (1 - t) ^ 2 < 1 := by nlinarith
      exact mul_lt_of_lt_one_left (sq_pos_of_pos hnorm_pos) h1mt_sq_lt
    have hcard_pos : (0 : ℝ) < (Ij.card : ℝ) := Nat.cast_pos.mpr hj.card_pos
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hsq_lt hcard_pos)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    obtain ⟨i₀, _⟩ := hj
    exact Nat.cast_pos.mpr (Fin.pos i₀)
  have hobj_lt : msscObj a (Function.update x j z) < msscObj a x := by
    rw [msscObj_apply, msscObj_apply]
    refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hm_pos)
    rw [← Finset.sum_add_sum_compl Ij
        (fun i ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun q ↦ ‖a i - Function.update x j z q‖ ^ 2)),
      ← Finset.sum_add_sum_compl Ij
        (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - x q‖ ^ 2))]
    linarith
  exact hobj_lt.not_ge hle_obj

/-- Explicit centroid formula for any component of a local solution of `(2)` with nonempty
attraction index set. -/
theorem eq_inv_card_smul_sum_of_isLocalSolution {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {j : Fin k} (hx : IsLocalSolution a x)
    (hj : (attractionIndexSet a x j).Nonempty) :
    x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet a x j, a i := by
  rw [eq_centroid_attractionIndexSet_of_isLocalSolution hx hj,
    centroid_eq_inv_card_smul_sum hj a]

/-- Every attractive component of a local solution of `(2)` equals the barycenter of the data
points in its attraction set. -/
theorem thm_local_solutions {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hx : IsLocalSolution a x) (j : Fin k)
    (hj : IsAttractiveComponent a x j) :
    x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet a x j, a i :=
  eq_inv_card_smul_sum_of_isLocalSolution hx
    ((isAttractiveComponent_iff_attractionIndexSet_nonempty a x j).mp hj)

end LocalSolutions

section BasicFacts
variable {n m k : ℕ} [NeZero k]

private lemma exists_isGlobalSolution_of_neZero [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ x : Fin k → EuclideanSpace ℝ (Fin n), IsGlobalSolution a x := by
  let a₀ : EuclideanSpace ℝ (Fin n) := dataBarycenter a
  let r : ℝ := dataRadius a
  let K : Set (Fin k → EuclideanSpace ℝ (Fin n)) := Metric.closedBall (fun _ ↦ a₀) (2 * r)
  have hK_ne : K.Nonempty :=
    ⟨fun _ ↦ a₀, Metric.mem_closedBall_self (by linarith [dataRadius_nonneg a])⟩
  obtain ⟨xbar, _, hxbar_min⟩ :=
    (isCompact_closedBall (fun _ : Fin k ↦ a₀) (2 * r)).exists_isMinOn hK_ne
      (continuous_msscObj a).continuousOn
  refine ⟨xbar, fun x ↦ ?_⟩
  let xtilde : Fin k → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ if ‖x j - a₀‖ ≤ 2 * r then x j else a₀
  have hxtilde_mem : xtilde ∈ K := by
    rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith [dataRadius_nonneg a])]
    intro j
    by_cases hj : ‖x j - a₀‖ ≤ 2 * r
    · simp [xtilde, hj, dist_eq_norm]
    · simp only [xtilde, hj, ↓reduceIte, dist_self]
      exact mul_nonneg two_pos.le (dataRadius_nonneg a)
  have h_le_tilde : msscObj a xbar ≤ msscObj a xtilde := hxbar_min hxtilde_mem
  have htilde_le : msscObj a xtilde ≤ msscObj a x := by
    rw [msscObj_apply, msscObj_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    have hnorm_le : ‖a i - xtilde j‖ ≤ ‖a i - x j‖ := by
      by_cases hj : ‖x j - a₀‖ ≤ 2 * r
      · simp [xtilde, hj]
      · have hgt : 2 * r < ‖x j - a₀‖ := lt_of_not_ge hj
        have har : ‖a i - a₀‖ ≤ r := norm_sub_dataBarycenter_le_dataRadius a i
        have htri : ‖x j - a₀‖ ≤ ‖a i - x j‖ + ‖a i - a₀‖ := by
          calc ‖x j - a₀‖
              = ‖(x j - a i) + (a i - a₀)‖ := by abel_nf
            _ ≤ ‖x j - a i‖ + ‖a i - a₀‖ := norm_add_le _ _
            _ = ‖a i - x j‖ + ‖a i - a₀‖ := by rw [norm_sub_rev]
        have hlt : ‖a i - a₀‖ < ‖a i - x j‖ := by linarith
        simpa [xtilde, hj] using hlt.le
    calc Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - xtilde q‖ ^ 2)
        ≤ ‖a i - xtilde j‖ ^ 2 :=
          Finset.inf'_le (fun q ↦ ‖a i - xtilde q‖ ^ 2) (Finset.mem_univ j)
      _ ≤ ‖a i - x j‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_le
  exact h_le_tilde.trans htilde_le

/-- Unconditional existence of a global solution to `(2)` for every data family `a`. -/
theorem exists_isGlobalSolution (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ x : Fin k → EuclideanSpace ℝ (Fin n), IsGlobalSolution a x := by
  cases m with
  | zero =>
    refine ⟨fun _ ↦ 0, fun x' ↦ ?_⟩
    have h0 : msscObj a (fun _ : Fin k ↦ (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
      simp [msscObj_apply]
    rw [h0]
    exact msscObj_nonneg a x'
  | succ m' => exact exists_isGlobalSolution_of_neZero a

/-- Unconditional existence of a basic solution `(x, α)` to `(1)` for every data family `a`. -/
theorem exists_isBasicSolution (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ (x : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin m → Fin k → ℝ), IsBasicSolution a x α := by
  obtain ⟨x, hx⟩ := exists_isGlobalSolution (k := k) a
  exact ⟨x, naturalIncidence a x, isBasicSolution_naturalIncidence_of_isGlobalSolution hx⟩

/-- Under `k ≤ m` and pairwise distinct data points, every component of a global solution of `(2)`
is attractive. -/
theorem isAttractiveComponent_of_isGlobalSolution {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    IsAttractiveComponent a x j := by
  rw [isAttractiveComponent_iff]
  exact (natural_clustering_property hkm hdist hx j).mono
    (naturalCluster_subset_attractionSet a x j)

/-- Under `k ≤ m` and pairwise distinct data points, every attraction index set of a global
solution of `(2)` is nonempty. -/
theorem attractionIndexSet_nonempty_of_isGlobalSolution {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    (attractionIndexSet a x j).Nonempty :=
  (isAttractiveComponent_iff_attractionIndexSet_nonempty a x j).mp
    (isAttractiveComponent_of_isGlobalSolution hkm hdist hx j)

/-- Under `k ≤ m` and pairwise distinct data points, every component `x j` of a global solution
equals `(attractionIndexSet a x j).centroid ℝ a`. -/
theorem eq_centroid_attractionIndexSet_of_isGlobalSolution
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    x j = (attractionIndexSet a x j).centroid ℝ a :=
  eq_centroid_attractionIndexSet_of_isLocalSolution hx.isLocalSolution
    (attractionIndexSet_nonempty_of_isGlobalSolution hkm hdist hx j)

/-- Under `k ≤ m` and pairwise distinct data points, every component `x j` of a global solution
satisfies the explicit barycenter formula over `attractionIndexSet a x j`. -/
theorem eq_inv_card_smul_sum_of_isGlobalSolution {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ • ∑ i ∈ attractionIndexSet a x j, a i :=
  eq_inv_card_smul_sum_of_isLocalSolution hx.isLocalSolution
    (attractionIndexSet_nonempty_of_isGlobalSolution hkm hdist hx j)

/-- Finiteness of the global solution set of `(2)` under `k ≤ m` and pairwise distinct data
points. -/
theorem finite_globalSolutionSet {a : Fin m → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) :
    {x : Fin k → EuclideanSpace ℝ (Fin n) | IsGlobalSolution a x}.Finite := by
  have hpi : {x : Fin k → EuclideanSpace ℝ (Fin n) | ∀ j, x j ∈ subsetBarycenterSet a}.Finite :=
    Set.Finite.pi' fun _ ↦ subsetBarycenterSet_finite a
  refine hpi.subset fun x hx j ↦ ?_
  rw [Set.mem_ofPred_eq] at hx
  exact (mem_subsetBarycenterSet_iff a (x j)).mpr
    ⟨attractionIndexSet a x j, attractionIndexSet_nonempty_of_isGlobalSolution hkm hdist hx j,
      eq_centroid_attractionIndexSet_of_isGlobalSolution hkm hdist hx j⟩

/-- Finiteness of the basic solution set of `(1)` under `k ≤ m` and pairwise distinct data points.
-/
theorem finite_basicSolutionSet {a : Fin m → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) :
    {p : (Fin k → EuclideanSpace ℝ (Fin n)) × (Fin m → Fin k → ℝ) |
      IsBasicSolution a p.1 p.2}.Finite := by
  have hsol : {x : Fin k → EuclideanSpace ℝ (Fin n) | IsGlobalSolution a x}.Finite :=
    finite_globalSolutionSet hkm hdist
  have h01 : ({0, 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)
  have hinc : {α : Fin m → Fin k → ℝ | IsIncidenceMatrix α}.Finite := by
    have hpi : {α : Fin m → Fin k → ℝ | ∀ i j, α i j ∈ ({0, 1} : Set ℝ)}.Finite :=
      Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦ h01
    refine hpi.subset fun α hα i j ↦ ?_
    rw [Set.mem_ofPred_eq] at hα
    rcases hα.eq_zero_or_one i j with h0 | h1
    · left; exact h0
    · right; exact h1
  refine (hsol.prod hinc).subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp
  exact ⟨isGlobalSolution_of_isBasicSolution hp, hp.isIncidenceMatrix⟩

/-- Bundled basic qualitative facts for `(1)` and `(2)`: unconditional existence of solutions,
and under `k ≤ m` and pairwise distinct data points, finiteness of both solution sets, nonemptiness
of every attraction set, and the centroid component formula. -/
theorem thm_basic_facts (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (∃ x : Fin k → EuclideanSpace ℝ (Fin n), IsGlobalSolution a x) ∧
    (∃ (x : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin m → Fin k → ℝ),
      IsBasicSolution a x α) ∧
    (k ≤ m → Pairwise (fun i₁ i₂ ↦ a i₁ ≠ a i₂) →
      {x : Fin k → EuclideanSpace ℝ (Fin n) | IsGlobalSolution a x}.Finite ∧
      {p : (Fin k → EuclideanSpace ℝ (Fin n)) × (Fin m → Fin k → ℝ) |
        IsBasicSolution a p.1 p.2}.Finite ∧
      ∀ x : Fin k → EuclideanSpace ℝ (Fin n), IsGlobalSolution a x →
        ∀ j : Fin k, (attractionSet a x j).Nonempty ∧
          x j = ((attractionIndexSet a x j).card : ℝ)⁻¹ •
            ∑ i ∈ attractionIndexSet a x j, a i) := by
  refine ⟨exists_isGlobalSolution a, exists_isBasicSolution a, fun hkm hdist ↦ ?_⟩
  refine ⟨finite_globalSolutionSet hkm hdist, finite_basicSolutionSet hkm hdist, fun x hx j ↦ ?_⟩
  exact ⟨(isAttractiveComponent_iff a x j).mp
      (isAttractiveComponent_of_isGlobalSolution hkm hdist hx j),
    eq_inv_card_smul_sum_of_isGlobalSolution hkm hdist hx j⟩

end BasicFacts

section DistinctComponents
variable {n m k : ℕ} [NeZero k]

/-- Sharp repaired distinctness property: under `k ≤ |range a|`, every global solution of `(2)`
satisfies condition `(C1)` (`HasDistinctComponents`). -/
theorem hasDistinctComponents_of_isGlobalSolution_of_le_card_image
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hk : k ≤ (Finset.univ.image a).card) (hx : IsGlobalSolution a x) :
    HasDistinctComponents x := by
  rw [hasDistinctComponents_iff]
  intro j₁ j₂ hne heq
  have hnat := naturalCluster_nonempty_of_isGlobalSolution hk hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨y, hy⟩ := hnat j₂
    rw [mem_naturalCluster_iff] at hy
    have hy₁ : y ∈ attractionSet a x j₁ := by
      rcases (mem_attractionSet_iff a x j₂ y).mp hy.1 with ⟨hr, hle⟩
      exact (mem_attractionSet_iff a x j₁ y).mpr ⟨hr, fun q ↦ by rw [heq]; exact hle q⟩
    exact hy.2 j₁ hlt hy₁
  · obtain ⟨y, hy⟩ := hnat j₁
    rw [mem_naturalCluster_iff] at hy
    have hy₂ : y ∈ attractionSet a x j₂ := by
      rcases (mem_attractionSet_iff a x j₁ y).mp hy.1 with ⟨hr, hle⟩
      exact (mem_attractionSet_iff a x j₂ y).mpr ⟨hr, fun q ↦ by rw [← heq]; exact hle q⟩
    exact hy.2 j₂ hgt hy₂

/-- Repaired distinctness property: under `k ≤ m` and pairwise distinct data points, every global
solution of `(2)` satisfies condition `(C1)` (`HasDistinctComponents`). -/
theorem hasDistinctComponents_of_isGlobalSolution {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) :
    HasDistinctComponents x := by
  have hk : k ≤ (Finset.univ.image a).card := by
    rw [card_image_eq_of_pairwise_ne hdist, Fintype.card_fin]
    exact hkm
  exact hasDistinctComponents_of_isGlobalSolution_of_le_card_image hk hx

/-- Counterexample showing that without pairwise distinctness of data points (or `k ≤ |range a|`),
a global solution of `(2)` need not satisfy `HasDistinctComponents`. -/
theorem counterexample_prop_distinct_components :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsGlobalSolution a x ∧ ¬ HasDistinctComponents x := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  refine ⟨a, x, fun x' ↦ ?_, fun hx ↦ hx.ne (by decide : (0 : Fin 2) ≠ 1) rfl⟩
  have h0 : msscObj a x = 0 := by simp [msscObj_apply, a, x]
  rw [h0]
  exact msscObj_nonneg a x'

end DistinctComponents

section DegenerateExamples

private lemma unbounded_of_arbitrary_last {k : ℕ} {S : Set (Fin k → EuclideanSpace ℝ (Fin 2))}
    (j : Fin k) (hw : ∀ v : EuclideanSpace ℝ (Fin 2), ∃ x ∈ S, x j = v) :
    ¬ Bornology.IsBounded S := by
  intro hbd
  obtain ⟨R, hR⟩ := hbd.exists_norm_le
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max R 0 + 1, 0]
  obtain ⟨x, hxS, hxj⟩ := hw v
  have hv_sq : ‖v‖ ^ 2 = (max R 0 + 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [v, Fin.sum_univ_two]
  have hv_norm : ‖v‖ = max R 0 + 1 := by
    have hnn : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
    nlinarith [norm_nonneg v]
  have hle : ‖v‖ ≤ R := by
    calc ‖v‖ = ‖x j‖ := by rw [hxj]
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ R := hR x hxS
  linarith [le_max_left R 0]

/-- First degenerate example (`m = 2, k = 2` with `a 0 = a 1`): `![a 0, v]` achieves zero
objective value and is globally optimal for every `v`, so the global solution set is unbounded. -/
theorem rem_degenerate_case_two {a : Fin 2 → EuclideanSpace ℝ (Fin 2)} (ha : a 0 = a 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (msscObj a ![a 0, v] = 0 ∧ IsGlobalSolution a ![a 0, v]) ∧
      ¬ Bornology.IsBounded {x : Fin 2 → EuclideanSpace ℝ (Fin 2) | IsGlobalSolution a x} := by
  have hsol : ∀ w : EuclideanSpace ℝ (Fin 2),
      msscObj a ![a 0, w] = 0 ∧ IsGlobalSolution a ![a 0, w] := by
    intro w
    have h0 : msscObj a ![a 0, w] = 0 := by
      rw [msscObj_apply]
      have hsum0 : ∑ i : Fin 2,
          Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - ![a 0, w] q‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ le_antisymm ?_
          (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ sq_nonneg _)
        have hle : Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - ![a 0, w] q‖ ^ 2) ≤
            ‖a i - ![a 0, w] 0‖ ^ 2 :=
          Finset.inf'_le (fun q ↦ ‖a i - ![a 0, w] q‖ ^ 2) (Finset.mem_univ (0 : Fin 2))
        fin_cases i
        · exact hle.trans_eq (by simp)
        · exact hle.trans_eq (by simp [ha])
      rw [hsum0, mul_zero]
    refine ⟨h0, fun x' ↦ ?_⟩
    rw [h0]
    exact msscObj_nonneg a x'
  refine ⟨hsol v, unbounded_of_arbitrary_last (1 : Fin 2) fun w ↦ ?_⟩
  exact ⟨![a 0, w], (hsol w).2, rfl⟩

/-- Second degenerate example (`m = 4, k = 3` with `a 0 = a 1`, `a 2 = a 3`, `a 1 ≠ a 2`):
`A` has cardinality `2`, `![a 0, a 2, v]` achieves zero objective value and is globally optimal
for every `v`, the global solution set is unbounded, and `attractionIndexSet a ![a 0, a 2, v] 2`
is empty whenever `v ≠ a 0` and `v ≠ a 2`. -/
theorem rem_degenerate_case_four {a : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h01 : a 0 = a 1) (h23 : a 2 = a 3) (h12 : a 1 ≠ a 2) (v : EuclideanSpace ℝ (Fin 2)) :
    (Finset.univ.image a).card = 2 ∧
      (msscObj a ![a 0, a 2, v] = 0 ∧ IsGlobalSolution a ![a 0, a 2, v]) ∧
      ¬ Bornology.IsBounded {x : Fin 3 → EuclideanSpace ℝ (Fin 2) | IsGlobalSolution a x} ∧
      (v ≠ a 0 → v ≠ a 2 → attractionIndexSet a ![a 0, a 2, v] 2 = ∅) := by
  classical
  have hcard : (Finset.univ.image a).card = 2 := by
    have himg : Finset.univ.image a = {a 1, a 2} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · left; exact h01
        · left; rfl
        · right; rfl
        · right; exact h23.symm
      · rintro (rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [himg, Finset.card_pair h12]
  have hsol : ∀ w : EuclideanSpace ℝ (Fin 2),
      msscObj a ![a 0, a 2, w] = 0 ∧ IsGlobalSolution a ![a 0, a 2, w] := by
    intro w
    have h0 : msscObj a ![a 0, a 2, w] = 0 := by
      rw [msscObj_apply]
      have hsum0 : ∑ i : Fin 4,
          Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖a i - ![a 0, a 2, w] q‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ le_antisymm ?_
          (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ sq_nonneg _)
        fin_cases i
        · exact (Finset.inf'_le (fun q ↦ ‖a 0 - ![a 0, a 2, w] q‖ ^ 2)
            (Finset.mem_univ (0 : Fin 3))).trans_eq (by simp)
        · exact (Finset.inf'_le (fun q ↦ ‖a 1 - ![a 0, a 2, w] q‖ ^ 2)
            (Finset.mem_univ (0 : Fin 3))).trans_eq (by simp [h01])
        · exact (Finset.inf'_le (fun q ↦ ‖a 2 - ![a 0, a 2, w] q‖ ^ 2)
            (Finset.mem_univ (1 : Fin 3))).trans_eq (by simp)
        · exact (Finset.inf'_le (fun q ↦ ‖a 3 - ![a 0, a 2, w] q‖ ^ 2)
            (Finset.mem_univ (1 : Fin 3))).trans_eq (by simp [h23])
      rw [hsum0, mul_zero]
    refine ⟨h0, fun x' ↦ ?_⟩
    rw [h0]
    exact msscObj_nonneg a x'
  refine ⟨hcard, hsol v, unbounded_of_arbitrary_last (2 : Fin 3) fun w ↦ ?_, fun hv0 hv2 ↦ ?_⟩
  · exact ⟨![a 0, a 2, w], (hsol w).2, rfl⟩
  · ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    rw [mem_attractionIndexSet_iff] at hi
    fin_cases i
    · have hle : ‖a 0 - v‖ ≤ ‖a 0 - a 0‖ := hi (0 : Fin 3)
      rw [sub_self, norm_zero] at hle
      exact hv0 (eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
    · have hle : ‖a 1 - v‖ ≤ ‖a 1 - a 0‖ := hi (0 : Fin 3)
      rw [← h01, sub_self, norm_zero] at hle
      exact hv0 (eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
    · have hle : ‖a 2 - v‖ ≤ ‖a 2 - a 2‖ := hi (1 : Fin 3)
      rw [sub_self, norm_zero] at hle
      exact hv2 (eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
    · have hle : ‖a 3 - v‖ ≤ ‖a 3 - a 2‖ := hi (1 : Fin 3)
      rw [← h23, sub_self, norm_zero] at hle
      exact hv2 (eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm

end DegenerateExamples

section ContainmentRemark
variable {n m k : ℕ} [NeZero k]

/-- Under `k ≤ m` and pairwise distinct data points, every component of a global solution of `(2)`
belongs to `subsetBarycenterSet a`. -/
theorem isGlobalSolution_mem_subsetBarycenterSet {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    x j ∈ subsetBarycenterSet a := by
  rw [mem_subsetBarycenterSet_iff]
  exact ⟨attractionIndexSet a x j, attractionIndexSet_nonempty_of_isGlobalSolution hkm hdist hx j,
    eq_centroid_attractionIndexSet_of_isGlobalSolution hkm hdist hx j⟩

/-- Under `k ≤ m` and pairwise distinct data points, every component of a global solution of `(2)`
belongs to `convexHull ℝ (Set.range a)`. -/
theorem isGlobalSolution_mem_convexHull {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    x j ∈ convexHull ℝ (Set.range a) :=
  subsetBarycenterSet_subset_convexHull a
    (isGlobalSolution_mem_subsetBarycenterSet hkm hdist hx j)

/-- Under `k ≤ m`, `NeZero m`, and pairwise distinct data points, every component of a global
solution of `(2)` lies in `Metric.closedBall (dataBarycenter a) (dataRadius a)`. -/
theorem isGlobalSolution_mem_closedBall_dataRadius [NeZero m]
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)} (hkm : k ≤ m)
    (hdist : Pairwise fun i₁ i₂ ↦ a i₁ ≠ a i₂) (hx : IsGlobalSolution a x) (j : Fin k) :
    x j ∈ Metric.closedBall (dataBarycenter a) (dataRadius a) :=
  subsetBarycenterSet_subset_closedBall_dataRadius a
    (isGlobalSolution_mem_subsetBarycenterSet hkm hdist hx j)

/-- Every attractive component of a local solution of `(2)` belongs to `subsetBarycenterSet a`. -/
theorem isLocalSolution_attractive_mem_subsetBarycenterSet
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)} {j : Fin k}
    (hx : IsLocalSolution a x) (hj : IsAttractiveComponent a x j) :
    x j ∈ subsetBarycenterSet a := by
  rw [mem_subsetBarycenterSet_iff]
  have hj_ne : (attractionIndexSet a x j).Nonempty :=
    (isAttractiveComponent_iff_attractionIndexSet_nonempty a x j).mp hj
  exact ⟨attractionIndexSet a x j, hj_ne,
    eq_centroid_attractionIndexSet_of_isLocalSolution hx hj_ne⟩

/-- Every attractive component of a local solution of `(2)` belongs to
`convexHull ℝ (Set.range a)`. -/
theorem isLocalSolution_attractive_mem_convexHull {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {j : Fin k} (hx : IsLocalSolution a x)
    (hj : IsAttractiveComponent a x j) : x j ∈ convexHull ℝ (Set.range a) :=
  subsetBarycenterSet_subset_convexHull a
    (isLocalSolution_attractive_mem_subsetBarycenterSet hx hj)

/-- Assuming `NeZero m`, every attractive component of a local solution of `(2)` lies in
`Metric.closedBall (dataBarycenter a) (dataRadius a)`. -/
theorem isLocalSolution_attractive_mem_closedBall_dataRadius [NeZero m]
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x : Fin k → EuclideanSpace ℝ (Fin n)} {j : Fin k}
    (hx : IsLocalSolution a x) (hj : IsAttractiveComponent a x j) :
    x j ∈ Metric.closedBall (dataBarycenter a) (dataRadius a) :=
  subsetBarycenterSet_subset_closedBall_dataRadius a
    (isLocalSolution_attractive_mem_subsetBarycenterSet hx hj)

end ContainmentRemark

end Papers.arxiv_1810_02057
