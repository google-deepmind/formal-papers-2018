module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Herzet, M. Diallo, P. Héas, "A
   Mathematical Characterization of the Performance of the 'Multi-Slice' Projector",
   arXiv:1805.03910v1 (submitted 2018-05-10), https://arxiv.org/abs/1805.03910v1. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_03910.Defs
public import Papers.arxiv_1805_03910.Knapsack

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Existence, Uniqueness, and Worst-Case Performance of the Multi-Slice Projector

This module formalizes the existence, uniqueness, and worst-case reconstruction error bound for the
multi-slice projector in a real Hilbert space `H` from Herzet, Diallo, and Héas
(`CRM_MSROM.tex`, `arXiv:1805.03910v1`, submitted 2018-05-10, Theorem 2 and Section 3).

## Main declarations

* `Papers.arxiv_1805_03910.exists_isMultiSliceSol_of_nonempty`,
  `Papers.arxiv_1805_03910.exists_isMultiSliceSol_of_forall_mem_slice`: existence of a
  multi-slice minimizer by compactness of the closed bounded feasible set in
  `nestedSubspace v (Fin.last n)`.
* `Papers.arxiv_1805_03910.isMultiSliceSol_unique_of_gramSingularValue_pos`,
  `Papers.arxiv_1805_03910.existsUnique_isMultiSliceSol_of_gramSingularValue_pos`,
  `Papers.arxiv_1805_03910.existsUnique_isMultiSliceSol_of_forall_mem_slice`: uniqueness and
  unique existence of the multi-slice solution when `0 < n` and the smallest Gram singular value is
  strictly positive.
* `Papers.arxiv_1805_03910.norm_sub_sq_eq_starProjection_add_trueDist_sq`,
  `Papers.arxiv_1805_03910.msCost_starProjection_le`,
  `Papers.arxiv_1805_03910.inner_adaptedRiesz_adaptedBasisV_gen`,
  `Papers.arxiv_1805_03910.msCost_eq_sum_sq_adapted`,
  `Papers.arxiv_1805_03910.sum_gramSingularValue_sq_inner_sub_sq_le`,
  `Papers.arxiv_1805_03910.abs_inner_adaptedBasisV_le_of_isMultiSliceFeasible`,
  `Papers.arxiv_1805_03910.abs_inner_adaptedBasisV_starProjection_le`,
  `Papers.arxiv_1805_03910.abs_inner_adaptedBasisV_sub_le_deltaBound`,
  `Papers.arxiv_1805_03910.isBoxEllipsoidFeasible_sub_starProjection`: Section 3 proof steps
  establishing Pythagorean error splitting, residual bounds, SVD cost diagonalization, and
  ellipsoid-box feasibility of `(nestedSubspace v (Fin.last n)).starProjection hStar - hMS`.
* `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le_of_isFullSVD`,
  `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le`,
  `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le_ge_cutoff`: worst-case performance upper
  bound for any full SVD (or an existentially chosen one), plus conditional equivalence with the
  source paper's `≥`-cutoff formulation under `0 < n` and `0 < C ∨ ∀ j, 0 < σ j`.
* `Papers.arxiv_1805_03910.exists_not_multiSlice_ge_cutoff_bound`: explicit
  `EuclideanSpace ℝ (Fin 4)` witness with `n = 2`, `m = 2` demonstrating why the strict-`>`
  cutoff repair is required when `C = 0` and trailing singular values vanish.

## Source correspondence

This module corresponds to `CRM_MSROM.tex` (`arXiv:1805.03910v1`, submitted 2018-05-10),
Theorem 2 (lines 141–162) and Section 3 (lines 294–578):
* Existence and uniqueness (`CRM_MSROM.tex:161, 298`):
  `Papers.arxiv_1805_03910.exists_isMultiSliceSol_of_nonempty`,
  `Papers.arxiv_1805_03910.exists_isMultiSliceSol_of_forall_mem_slice`,
  `Papers.arxiv_1805_03910.isMultiSliceSol_unique_of_gramSingularValue_pos`,
  `Papers.arxiv_1805_03910.existsUnique_isMultiSliceSol_of_gramSingularValue_pos`.
* Eq. (28): `Papers.arxiv_1805_03910.norm_sub_sq_eq_starProjection_add_trueDist_sq`.
* Eq. (32) (unconditional `m, n`):
  `Papers.arxiv_1805_03910.inner_adaptedRiesz_adaptedBasisV_gen`.
* Eq. (35): `Papers.arxiv_1805_03910.msCost_starProjection_le`.
* Eq. (39): `Papers.arxiv_1805_03910.msCost_eq_sum_sq_adapted`.
* Section 3.1.2 (`D_1` membership):
  `Papers.arxiv_1805_03910.sum_gramSingularValue_sq_inner_sub_sq_le`.
* Section 3.1.3 (Eqs. (43)–(44), `D_2`):
  `Papers.arxiv_1805_03910.abs_inner_adaptedBasisV_le_of_isMultiSliceFeasible`,
  `Papers.arxiv_1805_03910.abs_inner_adaptedBasisV_starProjection_le`,
  `Papers.arxiv_1805_03910.abs_inner_adaptedBasisV_sub_le_deltaBound`,
  `Papers.arxiv_1805_03910.isBoxEllipsoidFeasible_sub_starProjection`.
* Theorem 2 (Eqs. (13)–(15)):
  `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le_of_isFullSVD`,
  `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le`,
  `Papers.arxiv_1805_03910.isMultiSliceSol_norm_sub_le_ge_cutoff`.

## Formalization notes

* **Zero-budget / zero-weight cutoff degeneracy (Theorem 2, Eqs. (13)–(15))**:
  The source paper defines the cutoff index `ℓ` via the non-strict inequality
  `∑_{j=ℓ}^n σ_j^2 δ_j^2 ≥ 4 γ^2 ε_n^2` whenever `∑_{j=1}^n σ_j^2 δ_j^2 ≥ 4 γ^2 ε_n^2`. When
  `4 γ^2 ε_n^2 = 0` and trailing singular values vanish (`σ_n = 0`), the largest index is `ℓ = n`,
  omitting earlier zero-weight coordinates `j < n` where `σ_j = 0` and `δ_j > 0`; see
  `Papers.arxiv_1805_03910.exists_not_multiSlice_ge_cutoff_bound` on `EuclideanSpace ℝ (Fin 4)`
  where the `≥`-cutoff formula yields `0 < 2 = ‖hStar - hMS‖`. Replacing the `≥`-cutoff by
  `Papers.arxiv_1805_03910.boxEllipsoidMax` (strict `>` cutoff on the active branch) restores
  unconditional validity for all `m, n : ℕ`, while agreeing with the paper's `≥`-cutoff formula
  under `0 < n` and `0 < 4 γ^2 ε_n^2 ∨ ∀ j, 0 < σ j`.
* **SVD selection under repeated singular values (Eqs. (13), (29))**:
  When `gramMatrix a v z` has repeated singular values, the right singular matrix `D.V` (`X`)
  and hence `deltaBound D.V εHat (trueDist v hStar)` are not unique; Theorem 2 holds for any
  full SVD `D` satisfying `D.IsFullSVD (gramMatrix a v z)`.
* **Dimension hypothesis on cost expansion (Eq. (39))**:
  The two-sum decomposition Eq. (39) holds under `n ≤ m` (the paper's `m ≥ n`), while the
  ellipsoid bound and worst-case error bound extend unconditionally to all `m, n : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_1805_03910

open scoped InnerProductSpace Matrix

/-! ### 1. Existence and Uniqueness -/

section Existence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma infDist_nestedSubspace_eq_norm_orthogonal {n : ℕ} (v : Fin n → H)
    (k : Fin (n + 1)) (h : H) :
    Metric.infDist h (nestedSubspace v k : Set H) =
      ‖(nestedSubspace v k)ᗮ.starProjection h‖ := by
  have hdiff : h - (nestedSubspace v k).starProjection h =
      (nestedSubspace v k)ᗮ.starProjection h :=
    (Submodule.starProjection_orthogonal_val (K := nestedSubspace v k) h).symm
  rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm, hdiff]

private lemma isMultiSliceFeasible_midpoint {n : ℕ} {v : Fin n → H} {εHat : Fin (n + 1) → ℝ}
    {h₁ h₂ : H} (hh₁ : IsMultiSliceFeasible v εHat h₁) (hh₂ : IsMultiSliceFeasible v εHat h₂) :
    IsMultiSliceFeasible v εHat ((1 / 2 : ℝ) • (h₁ + h₂)) := by
  have hmem₁ := (isMultiSliceFeasible_iff.mp hh₁).1
  have hmem₂ := (isMultiSliceFeasible_iff.mp hh₂).1
  refine (isMultiSliceFeasible_iff).mpr ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hmem₁ hmem₂),
    fun k ↦ ?_⟩
  rw [infDist_nestedSubspace_eq_norm_orthogonal, map_smul, map_add, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  have htri := norm_add_le ((nestedSubspace v k)ᗮ.starProjection h₁)
    ((nestedSubspace v k)ᗮ.starProjection h₂)
  have hk₁ : ‖(nestedSubspace v k)ᗮ.starProjection h₁‖ ≤ εHat k := by
    rw [← infDist_nestedSubspace_eq_norm_orthogonal]
    exact (isMultiSliceFeasible_iff.mp hh₁).2 k
  have hk₂ : ‖(nestedSubspace v k)ᗮ.starProjection h₂‖ ≤ εHat k := by
    rw [← infDist_nestedSubspace_eq_norm_orthogonal]
    exact (isMultiSliceFeasible_iff.mp hh₂).2 k
  linarith

private lemma msCost_midpoint_identity {m : ℕ} (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (z : Fin m → H) (h₁ h₂ : H) :
    msCost a b z ((1 / 2 : ℝ) • (h₁ + h₂)) +
        (1 / 4 : ℝ) * ∑ j : Fin m, (a (h₁ - h₂) (z j)) ^ 2 =
      (1 / 2 : ℝ) * (msCost a b z h₁ + msCost a b z h₂) := by
  simp only [msCost_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmid : a ((1 / 2 : ℝ) • (h₁ + h₂)) (z j) =
      (1 / 2 : ℝ) * (a h₁ (z j) + a h₂ (z j)) := by
    simp [map_smul, map_add]; ring
  have hdiff : a (h₁ - h₂) (z j) = a h₁ (z j) - a h₂ (z j) := by simp [map_sub]
  rw [hmid, hdiff]; ring

/-- If the multi-slice feasible region is nonempty, then `IsMultiSliceSol a b v z εHat` admits a
solution, by compactness of the closed bounded feasible subset inside
`nestedSubspace v (Fin.last n)` and continuity of `msCost a b z`. -/
theorem exists_isMultiSliceSol_of_nonempty {m n : ℕ}
    (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (v : Fin n → H) (z : Fin m → H) (εHat : Fin (n + 1) → ℝ)
    (hne : ∃ h₀ : H, IsMultiSliceFeasible v εHat h₀) :
    ∃ hMS : H, IsMultiSliceSol a b v z εHat hMS := by
  let V : Submodule ℝ H := nestedSubspace v (Fin.last n)
  let S : Set H := {h : H | IsMultiSliceFeasible v εHat h}
  let SV : Set V := Subtype.val ⁻¹' S
  have hProper : ProperSpace V := FiniteDimensional.proper_real V
  have hClosed : IsClosed SV := by
    have hSV_eq : SV = ⋂ k : Fin (n + 1),
        {x : V | Metric.infDist (x : H) (nestedSubspace v k : Set H) ≤ εHat k} := by
      ext x
      simp [SV, S, isMultiSliceFeasible_iff]
    rw [hSV_eq]
    refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
    exact (Metric.continuous_infDist_pt _).comp continuous_subtype_val
  have hBounded : Bornology.IsBounded SV := by
    refine isBounded_iff_forall_norm_le.mpr ⟨εHat 0, fun x hx ↦ ?_⟩
    have hx0 : Metric.infDist (x : H) (nestedSubspace v 0 : Set H) ≤ εHat 0 :=
      (isMultiSliceFeasible_iff.mp hx).2 0
    change ‖(x : H)‖ ≤ εHat 0
    rwa [nestedSubspace_zero, Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right] at hx0
  have hCompactV : IsCompact SV := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hClosed, hBounded⟩
  have hImage : Subtype.val '' SV = S := by
    ext h
    exact ⟨fun ⟨x, hx, hxh⟩ ↦ hxh ▸ hx, fun hh ↦ ⟨⟨h, (isMultiSliceFeasible_iff.mp hh).1⟩, hh, rfl⟩⟩
  have hCompactS : IsCompact S := hImage ▸ hCompactV.image continuous_subtype_val
  have hCont : Continuous (msCost a b z) := by
    have hfun : msCost a b z = fun h ↦ ∑ j : Fin m, (b (z j) - a h (z j)) ^ 2 :=
      funext (msCost_def a b z)
    rw [hfun]
    have hterm : ∀ j : Fin m, Continuous (fun h : H ↦ (b (z j) - a h (z j)) ^ 2) := fun j ↦
      (continuous_const.sub (a.continuous.clm_apply continuous_const)).pow 2
    exact Finset.univ.induction_on continuous_const fun j s hj hs ↦ by
      have hadd : Continuous (fun h : H ↦ (b (z j) - a h (z j)) ^ 2 +
          ∑ k ∈ s, (b (z k) - a h (z k)) ^ 2) := (hterm j).add hs
      simpa only [Finset.sum_insert hj] using hadd
  obtain ⟨hMS, hMS_mem, hMS_min⟩ := hCompactS.exists_isMinOn hne hCont.continuousOn
  exact ⟨hMS, (isMultiSliceSol_iff).mpr ⟨hMS_mem, fun h hh ↦ hMS_min hh⟩⟩

/-- If `hStar` lies in every prior slice `slice (nestedSubspace v k) (εHat k)`, then a
multi-slice solution exists. -/
theorem exists_isMultiSliceSol_of_forall_mem_slice {m n : ℕ}
    (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (v : Fin n → H) (z : Fin m → H) (εHat : Fin (n + 1) → ℝ)
    {hStar : H} (hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (εHat k)) :
    ∃ hMS : H, IsMultiSliceSol a b v z εHat hMS :=
  exists_isMultiSliceSol_of_nonempty a b v z εHat
    ⟨(nestedSubspace v (Fin.last n)).starProjection hStar,
      isMultiSliceFeasible_starProjection_of_forall v εHat
        fun k ↦ (mem_slice_iff).mp (hhStar k)⟩

end Existence

section Uniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniqueness of the multi-slice solution when `0 < n`, `v` is orthonormal, and the `n`-th
Gram singular value `gramSingularValue a v z ⟨n - 1, _⟩` is strictly positive. -/
theorem isMultiSliceSol_unique_of_gramSingularValue_pos {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {εHat : Fin (n + 1) → ℝ}
    (hn : 0 < n) (hv : Orthonormal ℝ v)
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    {h₁ h₂ : H} (h₁_sol : IsMultiSliceSol a b v z εHat h₁)
    (h₂_sol : IsMultiSliceSol a b v z εHat h₂) : h₁ = h₂ := by
  have hfeas₁ := (isMultiSliceSol_iff.mp h₁_sol).1
  have hfeas₂ := (isMultiSliceSol_iff.mp h₂_sol).1
  have hmid_feas := isMultiSliceFeasible_midpoint hfeas₁ hfeas₂
  have hle₁ := (isMultiSliceSol_iff.mp h₁_sol).2 _ hmid_feas
  have hle₂ := (isMultiSliceSol_iff.mp h₂_sol).2 _ hmid_feas
  have hid := msCost_midpoint_identity a b z h₁ h₂
  have hsum_zero : ∑ j : Fin m, (a (h₁ - h₂) (z j)) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hinner_zero : ∀ j : Fin m, ⟪rieszRep a z j, h₁ - h₂⟫_ℝ = 0 := fun j ↦ by
    have hterm_le : (a (h₁ - h₂) (z j)) ^ 2 ≤ ∑ i : Fin m, (a (h₁ - h₂) (z i)) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (a (h₁ - h₂) (z i))) (Finset.mem_univ j)
    have hsq0 : (a (h₁ - h₂) (z j)) ^ 2 = 0 := by linarith [sq_nonneg (a (h₁ - h₂) (z j))]
    rw [inner_rieszRep_left]
    exact sq_eq_zero_iff.mp hsq0
  let d : H := h₁ - h₂
  have hd_mem : d ∈ nestedSubspace v (Fin.last n) :=
    Submodule.sub_mem _ (isMultiSliceFeasible_iff.mp hfeas₁).1
      (isMultiSliceFeasible_iff.mp hfeas₂).1
  have hd_exp : d = ∑ i : Fin n, ⟪v i, d⟫_ℝ • v i := by
    have hproj := Submodule.starProjection_eq_self_iff.mpr hd_mem
    rw [starProjection_nestedSubspace hv (Fin.last n) d] at hproj
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < (Fin.last n).1) = Finset.univ := by
      ext j
      simp [Fin.val_last]
    rw [hfilt] at hproj
    exact hproj.symm
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ ⟪v i, d⟫_ℝ)
  let G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (gramMatrix a v z).toEuclideanLin
  have hGc_zero : G c = 0 := by
    ext j
    have hj_eval : (G c) j = ∑ i : Fin n, gramMatrix a v z j i * ⟪v i, d⟫_ℝ := by
      simp [G, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, c]
    have hinner_exp : ⟪rieszRep a z j, d⟫_ℝ =
        ∑ i : Fin n, gramMatrix a v z j i * ⟪v i, d⟫_ℝ := by
      conv_lhs => rw [hd_exp, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, gramMatrix_apply, mul_comm]
    rw [hj_eval, ← hinner_exp, hinner_zero j, PiLp.zero_apply]
  have hc_mem : c ∈ G.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n - 1} := by
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    exfalso
    apply hi
    have hi_lt : (i : ℕ) < n :=
      lt_of_lt_of_le i.isLt (le_of_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))
    exact Nat.le_sub_one_of_lt hi_lt
  have hcoer := G.singularValues_mul_norm_le_norm_apply hc_mem
  rw [hGc_zero, norm_zero] at hcoer
  have hσ_eq : G.singularValues (n - 1) =
      gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    rw [gramSingularValue_def]
  rw [hσ_eq] at hcoer
  have hc_norm_zero : ‖c‖ = 0 := by nlinarith [norm_nonneg c]
  have hnorm_c : ‖c‖ ^ 2 = ∑ i : Fin n, ⟪v i, d⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [c, sq]
  have hd_sq : ‖d‖ ^ 2 = ∑ i : Fin n, ⟪v i, d⟫_ℝ ^ 2 := by
    conv_lhs => rw [hd_exp, ← real_inner_self_eq_norm_sq, hv.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conj_trivial, sq]
  have hd_norm_zero : ‖d‖ = 0 :=
    sq_eq_zero_iff.mp (by rw [hd_sq, ← hnorm_c, hc_norm_zero, zero_pow two_ne_zero])
  exact sub_eq_zero.mp (norm_eq_zero.mp hd_norm_zero)

/-- Unique existence of the multi-slice solution whenever the feasible region is nonempty,
`0 < n`, `v` is orthonormal, and the smallest Gram singular value is strictly positive. -/
theorem existsUnique_isMultiSliceSol_of_gramSingularValue_pos {m n : ℕ}
    (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (v : Fin n → H) (z : Fin m → H) (εHat : Fin (n + 1) → ℝ)
    (hn : 0 < n) (hv : Orthonormal ℝ v)
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    (hne : ∃ h₀ : H, IsMultiSliceFeasible v εHat h₀) :
    ∃! hMS : H, IsMultiSliceSol a b v z εHat hMS := by
  obtain ⟨hMS, hMS_sol⟩ := exists_isMultiSliceSol_of_nonempty a b v z εHat hne
  exact ⟨hMS, hMS_sol, fun h h_sol ↦
    isMultiSliceSol_unique_of_gramSingularValue_pos hn hv hσ h_sol hMS_sol⟩

/-- Unique existence of the multi-slice solution when `hStar` lies in every prior slice,
`0 < n`, `v` is orthonormal, and the smallest Gram singular value is strictly positive. -/
theorem existsUnique_isMultiSliceSol_of_forall_mem_slice {m n : ℕ}
    (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ)
    (v : Fin n → H) (z : Fin m → H) (εHat : Fin (n + 1) → ℝ)
    (hn : 0 < n) (hv : Orthonormal ℝ v)
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    {hStar : H} (hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (εHat k)) :
    ∃! hMS : H, IsMultiSliceSol a b v z εHat hMS := by
  obtain ⟨hMS, hMS_sol⟩ := exists_isMultiSliceSol_of_forall_mem_slice a b v z εHat hhStar
  exact ⟨hMS, hMS_sol, fun h h_sol ↦
    isMultiSliceSol_unique_of_gramSingularValue_pos hn hv hσ h_sol hMS_sol⟩

end Uniqueness

/-! ### 2. Section 3 Proof Steps -/

section ProofStepsBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pythagorean decomposition for any `h ∈ nestedSubspace v (Fin.last n)`:
`‖hStar - h‖ ^ 2 = ‖(nestedSubspace v (Fin.last n)).starProjection hStar - h‖ ^ 2 + ε_n ^ 2`. -/
theorem norm_sub_sq_eq_starProjection_add_trueDist_sq {n : ℕ}
    (v : Fin n → H) (hStar : H) {h : H} (hh : h ∈ nestedSubspace v (Fin.last n)) :
    ‖hStar - h‖ ^ 2 =
      ‖(nestedSubspace v (Fin.last n)).starProjection hStar - h‖ ^ 2 +
        trueDist v hStar (Fin.last n) ^ 2 := by
  let V : Submodule ℝ H := nestedSubspace v (Fin.last n)
  let pStar : H := V.starProjection hStar
  have hsplit : hStar - h = (pStar - h) + (hStar - pStar) := by abel
  have hmem : pStar - h ∈ V := V.sub_mem (Submodule.starProjection_apply_mem V hStar) hh
  have horth : ⟪pStar - h, hStar - pStar⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero hStar _ hmem
  have hdist : ‖hStar - pStar‖ = trueDist v hStar (Fin.last n) := by
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist, trueDist_def]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, hdist]

/-- Coordinate box bound for any multi-slice feasible `h`: the adapted coordinate
`|⟪v_j^*, h⟫|` is bounded by `∑ k, |X k j| * εHat k.castSucc`. -/
theorem abs_inner_adaptedBasisV_le_of_isMultiSliceFeasible {n : ℕ}
    {v : Fin n → H} (hv : Orthonormal ℝ v) (X : Matrix (Fin n) (Fin n) ℝ)
    {εHat : Fin (n + 1) → ℝ} {h : H} (hh : IsMultiSliceFeasible v εHat h) (j : Fin n) :
    |⟪adaptedBasisV v X j, h⟫_ℝ| ≤ ∑ k : Fin n, |X k j| * εHat k.castSucc := by
  refine (abs_inner_adaptedBasisV_le_sum_mul_infDist hv X j h).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left ((isMultiSliceFeasible_iff.mp hh).2 k.castSucc) (abs_nonneg _)

/-- Coordinate box bound for the orthogonal projection of any `hStar : H`: the adapted coordinate
`|⟪v_j^*, P_{V_n}(hStar)⟫|` is bounded by `∑ k, |X k j| * ε_k`. -/
theorem abs_inner_adaptedBasisV_starProjection_le {n : ℕ}
    {v : Fin n → H} (hv : Orthonormal ℝ v) (X : Matrix (Fin n) (Fin n) ℝ)
    (hStar : H) (j : Fin n) :
    |⟪adaptedBasisV v X j, (nestedSubspace v (Fin.last n)).starProjection hStar⟫_ℝ| ≤
      ∑ k : Fin n, |X k j| * trueDist v hStar k.castSucc := by
  refine (abs_inner_adaptedBasisV_le_sum_mul_infDist hv X j _).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [trueDist_def]
  exact mul_le_mul_of_nonneg_left
    (infDist_starProjection_nestedSubspace_le v k.castSucc hStar) (abs_nonneg _)

/-- Coordinate box bound for the difference `(nestedSubspace v (Fin.last n)).starProjection hStar`
`- h` when `h` is multi-slice feasible: `|⟪v_j^*, P_{V_n}(hStar) - h⟫| ≤ δ_j`. -/
theorem abs_inner_adaptedBasisV_sub_le_deltaBound {n : ℕ}
    {v : Fin n → H} (hv : Orthonormal ℝ v) (X : Matrix (Fin n) (Fin n) ℝ)
    {εHat : Fin (n + 1) → ℝ} (hStar : H) {h : H} (hh : IsMultiSliceFeasible v εHat h)
    (j : Fin n) :
    |⟪adaptedBasisV v X j, (nestedSubspace v (Fin.last n)).starProjection hStar - h⟫_ℝ| ≤
      deltaBound X εHat (trueDist v hStar) j := by
  rw [inner_sub_right]
  refine (abs_sub _ _).trans ?_
  have h1 := abs_inner_adaptedBasisV_starProjection_le hv X hStar j
  have h2 := abs_inner_adaptedBasisV_le_of_isMultiSliceFeasible hv X hh j
  have hsum : (∑ k : Fin n, |X k j| * trueDist v hStar k.castSucc) +
      ∑ k : Fin n, |X k j| * εHat k.castSucc = deltaBound X εHat (trueDist v hStar) j := by
    rw [deltaBound_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

private lemma epsHat_nonneg_of_forall_mem_slice {n : ℕ} {v : Fin n → H}
    {εHat : Fin (n + 1) → ℝ} {hStar : H}
    (hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (εHat k)) :
    0 ≤ εHat := fun k ↦
  le_trans Metric.infDist_nonneg ((mem_slice_iff).mp (hhStar k))

end ProofStepsBasic

section ProofStepsHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Residual cost bound for the orthogonal projection
`(nestedSubspace v (Fin.last n)).starProjection hStar` when `IsVariationalSol a b hStar`. -/
theorem msCost_starProjection_le {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    (v : Fin n → H) (z : Fin m → H) {hStar : H} (hsol : IsVariationalSol a b hStar) :
    msCost a b z ((nestedSubspace v (Fin.last n)).starProjection hStar) ≤
      gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2 := by
  let V : Submodule ℝ H := nestedSubspace v (Fin.last n)
  let pStar : H := V.starProjection hStar
  rw [msCost_eq_sum_inner_rieszRep hsol z pStar]
  simp_rw [← inner_sub_right]
  have horth_mem : hStar - pStar ∈ Vᗮ := by
    rw [(Submodule.starProjection_orthogonal_val (K := V) hStar).symm]
    exact Submodule.starProjection_apply_mem Vᗮ hStar
  have hbound := sum_inner_rieszRep_sq_le_gammaConst_sq a v z horth_mem
  have hdist : ‖hStar - pStar‖ = trueDist v hStar (Fin.last n) := by
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist, trueDist_def]
  rwa [hdist] at hbound

/-- Unconditional biorthogonality relation for arbitrary dimensions `m, n : ℕ`, generalizing
`Papers.arxiv_1805_03910.inner_adaptedRiesz_adaptedBasisV` without `n ≤ m`. -/
theorem inner_adaptedRiesz_adaptedBasisV_gen {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H} {D : Matrix.FullSVD m n}
    (hD : D.IsFullSVD (gramMatrix a v z)) (i : Fin m) (j : Fin n) :
    ⟪adaptedRiesz a z D.U i, adaptedBasisV v D.V j⟫_ℝ =
      if h : (i : ℕ) = (j : ℕ) then D.s ⟨i, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0 := by
  have hinner :
      ⟪adaptedRiesz a z D.U i, adaptedBasisV v D.V j⟫_ℝ =
        (D.Uᵀ * gramMatrix a v z * D.V) i j := by
    rw [adaptedRiesz_def, adaptedBasisV_def, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, ← gramMatrix_apply]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hmat : D.Uᵀ * gramMatrix a v z * D.V = D.sigmaMatrix := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    calc
      D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = D.sigmaMatrix := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  rw [hinner, hmat, Matrix.FullSVD.sigmaMatrix_apply]

private lemma inner_adaptedRiesz_of_mem_nestedSubspace {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v) (hD : D.IsFullSVD (gramMatrix a v z))
    {h : H} (hh : h ∈ nestedSubspace v (Fin.last n)) (i : Fin m) :
    ⟪adaptedRiesz a z D.U i, h⟫_ℝ =
      if hi : (i : ℕ) < n then
        gramSingularValue a v z ⟨i, hi⟩ * ⟪adaptedBasisV v D.V ⟨i, hi⟩, h⟫_ℝ
      else 0 := by
  have hexp := eq_sum_inner_adaptedBasisV_of_mem hv hD.2.1 hh
  conv_lhs => rw [hexp, inner_sum]
  simp_rw [real_inner_smul_right, inner_adaptedRiesz_adaptedBasisV_gen hD i]
  split_ifs with hi
  · let j₀ : Fin n := ⟨i.1, hi⟩
    rw [Finset.sum_eq_single j₀]
    · have hij : (i : ℕ) = (j₀ : ℕ) := rfl
      rw [dite_eq_left hij]
      have hsing : D.s ⟨i.1, Nat.lt_min.2 ⟨i.isLt, hij ▸ j₀.isLt⟩⟩ =
          gramSingularValue a v z j₀ := by
        rw [gramSingularValue_def, ← hD.singularValues_eq ⟨i.1, Nat.lt_min.2 ⟨i.isLt, hi⟩⟩]
      rw [hsing, mul_comm]
    · intro k _ hkne
      have hne : (i : ℕ) ≠ (k : ℕ) := fun hval ↦ hkne (Fin.ext hval.symm)
      rw [dite_eq_right hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (i : ℕ) ≠ (k : ℕ) := fun hval ↦ hi (hval ▸ k.isLt)
    rw [dite_eq_right hne, mul_zero]

private lemma msCost_eq_sum_sq_adapted_gen {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v) (hD : D.IsFullSVD (gramMatrix a v z))
    {hStar : H} (hsol : IsVariationalSol a b hStar)
    {h : H} (hh : h ∈ nestedSubspace v (Fin.last n)) :
    msCost a b z h =
      (∑ j : Fin (min m n),
        (⟪adaptedRiesz a z D.U (Fin.castLE (min_le_left m n) j), hStar⟫_ℝ -
          gramSingularValue a v z (Fin.castLE (min_le_right m n) j) *
            ⟪adaptedBasisV v D.V (Fin.castLE (min_le_right m n) j), h⟫_ℝ) ^ 2) +
        ∑ i : Fin m with n ≤ i.1, ⟪adaptedRiesz a z D.U i, hStar⟫_ℝ ^ 2 := by
  rw [msCost_eq_sum_inner_rieszRep hsol z h, ← sum_inner_adaptedRiesz_sub_sq a z hD.1 hStar h]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin m ↦ i.1 < n)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, Nat.lt_min.2 ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) heq))
      (fun j _ ↦ ⟨Fin.castLE (min_le_left m n) j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le j.isLt (min_le_right m n)⟩,
        Fin.ext rfl⟩)
      (fun i hi ↦ ?_)
    have hin : i.1 < n := (Finset.mem_filter.mp hi).2
    rw [inner_adaptedRiesz_of_mem_nestedSubspace hv hD hh i, dite_eq_left hin]
    rfl
  · refine Finset.sum_congr (by ext i; simp) fun i hi ↦ ?_
    have hge : ¬ i.1 < n := not_lt.mpr (Finset.mem_filter.mp hi).2
    rw [inner_adaptedRiesz_of_mem_nestedSubspace hv hD hh i, dite_eq_right hge, sub_zero]

/-- SVD diagonalization of the residual cost `msCost a b z h` for
`h ∈ nestedSubspace v (Fin.last n)` when `n ≤ m`. -/
theorem msCost_eq_sum_sq_adapted {m n : ℕ} (hnm : n ≤ m)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v) (hD : D.IsFullSVD (gramMatrix a v z))
    {hStar : H} (hsol : IsVariationalSol a b hStar)
    {h : H} (hh : h ∈ nestedSubspace v (Fin.last n)) :
    msCost a b z h =
      (∑ j : Fin n,
        (⟪adaptedRiesz a z D.U (Fin.castLE hnm j), hStar⟫_ℝ -
          gramSingularValue a v z j * ⟪adaptedBasisV v D.V j, h⟫_ℝ) ^ 2) +
        ∑ j : Fin m with n ≤ j.1, ⟪adaptedRiesz a z D.U j, hStar⟫_ℝ ^ 2 := by
  rw [msCost_eq_sum_sq_adapted_gen hv hD hsol hh]
  congr 1
  exact Finset.sum_bij (fun j _ ↦ Fin.castLE (min_le_right m n) j)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
    (fun j _ ↦ ⟨Fin.cast (min_eq_right hnm).symm j, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Ellipsoid bound for `(nestedSubspace v (Fin.last n)).starProjection hStar - hMS` along adapted
basis coordinates, valid for arbitrary `m, n : ℕ`. -/
theorem sum_gramSingularValue_sq_inner_sub_sq_le {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {εHat : Fin (n + 1) → ℝ}
    {hStar hMS : H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v)
    (hsol : IsVariationalSol a b hStar)
    (hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (εHat k))
    (hMS_sol : IsMultiSliceSol a b v z εHat hMS)
    (hD : D.IsFullSVD (gramMatrix a v z)) :
    ∑ j : Fin n, gramSingularValue a v z j ^ 2 *
        ⟪adaptedBasisV v D.V j,
          (nestedSubspace v (Fin.last n)).starProjection hStar - hMS⟫_ℝ ^ 2 ≤
      4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2 := by
  let pStar : H := (nestedSubspace v (Fin.last n)).starProjection hStar
  have hpStar_mem : pStar ∈ nestedSubspace v (Fin.last n) := Submodule.starProjection_apply_mem _ _
  have hpStar_feas : IsMultiSliceFeasible v εHat pStar :=
    isMultiSliceFeasible_starProjection_of_forall v εHat
      fun k ↦ (mem_slice_iff).mp (hhStar k)
  have hMS_mem : hMS ∈ nestedSubspace v (Fin.last n) :=
    (isMultiSliceFeasible_iff.mp (isMultiSliceSol_iff.mp hMS_sol).1).1
  have hcost_MS : msCost a b z hMS ≤ msCost a b z pStar :=
    (isMultiSliceSol_iff.mp hMS_sol).2 pStar hpStar_feas
  have hcost_pStar : msCost a b z pStar ≤
      gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2 :=
    msCost_starProjection_le v z hsol
  have hsplit_zero :
      ∑ j : Fin n with m ≤ j.1, gramSingularValue a v z j ^ 2 *
          ⟪adaptedBasisV v D.V j, pStar - hMS⟫_ℝ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hσ0 : gramSingularValue a v z j = 0 := by
      rw [gramSingularValue_def]
      refine (gramMatrix a v z).toEuclideanLin.singularValues_of_finrank_le_right ?_
      simpa only [finrank_euclideanSpace_fin] using (Finset.mem_filter.mp hj).2
    rw [hσ0, zero_pow two_ne_zero, zero_mul]
  have hsum_split :
      ∑ j : Fin n, gramSingularValue a v z j ^ 2 *
          ⟪adaptedBasisV v D.V j, pStar - hMS⟫_ℝ ^ 2 =
        ∑ j : Fin (min m n), gramSingularValue a v z (Fin.castLE (min_le_right m n) j) ^ 2 *
          ⟪adaptedBasisV v D.V (Fin.castLE (min_le_right m n) j), pStar - hMS⟫_ℝ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin n ↦ j.1 < m)]
    have hnot : (Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < m) =
        Finset.univ.filter fun j : Fin n ↦ m ≤ j.1 := by
      ext j
      simp [not_lt]
    rw [hnot, hsplit_zero, add_zero]
    symm
    exact Finset.sum_bij (fun j _ ↦ Fin.castLE (min_le_right m n) j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le j.isLt (min_le_left m n)⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
      (fun j hj ↦ ⟨⟨j.1, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hquad_le :
      ∑ j : Fin (min m n), gramSingularValue a v z (Fin.castLE (min_le_right m n) j) ^ 2 *
          ⟪adaptedBasisV v D.V (Fin.castLE (min_le_right m n) j), pStar - hMS⟫_ℝ ^ 2 ≤
        2 * (∑ j : Fin (min m n),
          (⟪adaptedRiesz a z D.U (Fin.castLE (min_le_left m n) j), hStar⟫_ℝ -
            gramSingularValue a v z (Fin.castLE (min_le_right m n) j) *
              ⟪adaptedBasisV v D.V (Fin.castLE (min_le_right m n) j), pStar⟫_ℝ) ^ 2) +
        2 * (∑ j : Fin (min m n),
          (⟪adaptedRiesz a z D.U (Fin.castLE (min_le_left m n) j), hStar⟫_ℝ -
            gramSingularValue a v z (Fin.castLE (min_le_right m n) j) *
              ⟪adaptedBasisV v D.V (Fin.castLE (min_le_right m n) j), hMS⟫_ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [inner_sub_right]
    set σj := gramSingularValue a v z (Fin.castLE (min_le_right m n) j)
    set uj := ⟪adaptedRiesz a z D.U (Fin.castLE (min_le_left m n) j), hStar⟫_ℝ
    set αp := ⟪adaptedBasisV v D.V (Fin.castLE (min_le_right m n) j), pStar⟫_ℝ
    set αm := ⟪adaptedBasisV v D.V (Fin.castLE (min_le_right m n) j), hMS⟫_ℝ
    nlinarith [sq_nonneg ((uj - σj * αp) + (uj - σj * αm))]
  have hsub_cost : ∀ {h : H}, h ∈ nestedSubspace v (Fin.last n) →
      ∑ j : Fin (min m n),
          (⟪adaptedRiesz a z D.U (Fin.castLE (min_le_left m n) j), hStar⟫_ℝ -
            gramSingularValue a v z (Fin.castLE (min_le_right m n) j) *
              ⟪adaptedBasisV v D.V (Fin.castLE (min_le_right m n) j), h⟫_ℝ) ^ 2 ≤
        msCost a b z h := fun hh ↦ by
    rw [msCost_eq_sum_sq_adapted_gen hv hD hsol hh]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpStar_sub := hsub_cost hpStar_mem
  have hMS_sub := hsub_cost hMS_mem
  rw [hsum_split]
  linarith

/-- Combined ellipsoid-box feasibility `IsBoxEllipsoidFeasible` for the adapted coordinates of
`(nestedSubspace v (Fin.last n)).starProjection hStar - hMS`. -/
theorem isBoxEllipsoidFeasible_sub_starProjection {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {εHat : Fin (n + 1) → ℝ}
    {hStar hMS : H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v)
    (hsol : IsVariationalSol a b hStar)
    (hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (εHat k))
    (hMS_sol : IsMultiSliceSol a b v z εHat hMS)
    (hD : D.IsFullSVD (gramMatrix a v z)) :
    IsBoxEllipsoidFeasible (gramSingularValue a v z)
      (deltaBound D.V εHat (trueDist v hStar))
      (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2)
      (fun j ↦ ⟪adaptedBasisV v D.V j,
        (nestedSubspace v (Fin.last n)).starProjection hStar - hMS⟫_ℝ) :=
  (isBoxEllipsoidFeasible_iff _ _ _ _).mpr
    ⟨sum_gramSingularValue_sq_inner_sub_sq_le hv hsol hhStar hMS_sol hD,
      fun j ↦ abs_inner_adaptedBasisV_sub_le_deltaBound hv D.V hStar
        (isMultiSliceSol_iff.mp hMS_sol).1 j⟩

end ProofStepsHilbert

/-! ### 3. Worst-Case Performance Bounds -/

section WorstCaseBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Worst-case multi-slice error bound for any full SVD `D` of `gramMatrix a v z`, valid for all
`m, n : ℕ`. -/
theorem isMultiSliceSol_norm_sub_le_of_isFullSVD {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {εHat : Fin (n + 1) → ℝ}
    {hStar hMS : H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v)
    (hsol : IsVariationalSol a b hStar)
    (hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (εHat k))
    (hMS_sol : IsMultiSliceSol a b v z εHat hMS)
    (hD : D.IsFullSVD (gramMatrix a v z)) :
    ‖hStar - hMS‖ ≤ Real.sqrt
      (boxEllipsoidMax (gramSingularValue a v z)
        (deltaBound D.V εHat (trueDist v hStar))
        (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2) +
        trueDist v hStar (Fin.last n) ^ 2) := by
  have hMS_mem : hMS ∈ nestedSubspace v (Fin.last n) :=
    (isMultiSliceFeasible_iff.mp (isMultiSliceSol_iff.mp hMS_sol).1).1
  have hdiff_mem : (nestedSubspace v (Fin.last n)).starProjection hStar - hMS ∈
      nestedSubspace v (Fin.last n) :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hMS_mem
  have hparseval :
      ‖(nestedSubspace v (Fin.last n)).starProjection hStar - hMS‖ ^ 2 =
        ∑ j : Fin n, ⟪adaptedBasisV v D.V j,
          (nestedSubspace v (Fin.last n)).starProjection hStar - hMS⟫_ℝ ^ 2 :=
    (sum_sq_inner_adaptedBasisV_of_mem hv hD.2.1 hdiff_mem).symm
  have hfeas := isBoxEllipsoidFeasible_sub_starProjection hv hsol hhStar hMS_sol hD
  have hC : 0 ≤ 4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2 := by positivity
  have hδ : ∀ j : Fin n, 0 ≤ deltaBound D.V εHat (trueDist v hStar) j :=
    deltaBound_nonneg D.V (epsHat_nonneg_of_forall_mem_slice hhStar)
      (fun k ↦ trueDist_nonneg v hStar k)
  have hmax := sum_sq_le_boxEllipsoidMax (gramSingularValue a v z)
    (deltaBound D.V εHat (trueDist v hStar))
    (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2)
    hC (gramSingularValue_nonneg a v z) (gramSingularValue_antitone a v z) hδ hfeas
  have hsq :
      ‖hStar - hMS‖ ^ 2 ≤
        boxEllipsoidMax (gramSingularValue a v z)
          (deltaBound D.V εHat (trueDist v hStar))
          (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2) +
          trueDist v hStar (Fin.last n) ^ 2 := by
    rw [norm_sub_sq_eq_starProjection_add_trueDist_sq v hStar hMS_mem, hparseval]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Worst-case multi-slice error bound for an existentially chosen full SVD `D` of
`gramMatrix a v z`, valid for all `m, n : ℕ`. -/
theorem isMultiSliceSol_norm_sub_le {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {εHat : Fin (n + 1) → ℝ}
    {hStar hMS : H}
    (hv : Orthonormal ℝ v)
    (hsol : IsVariationalSol a b hStar)
    (hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (εHat k))
    (hMS_sol : IsMultiSliceSol a b v z εHat hMS) :
    ∃ D : Matrix.FullSVD m n, D.IsFullSVD (gramMatrix a v z) ∧
      ‖hStar - hMS‖ ≤ Real.sqrt
        (boxEllipsoidMax (gramSingularValue a v z)
          (deltaBound D.V εHat (trueDist v hStar))
          (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2) +
          trueDist v hStar (Fin.last n) ^ 2) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (gramMatrix a v z)
  exact ⟨D, hD, isMultiSliceSol_norm_sub_le_of_isFullSVD hv hsol hhStar hMS_sol hD⟩

/-- Conditional agreement between `boxEllipsoidMax` and the non-strict `≥`-cutoff multi-slice
error bound whenever `0 < n` and `0 < 4 * γ^2 * ε_n^2 ∨ ∀ j, 0 < σ_j`. -/
theorem isMultiSliceSol_norm_sub_le_ge_cutoff {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {εHat : Fin (n + 1) → ℝ}
    {hStar hMS : H} {D : Matrix.FullSVD m n}
    (hn : 0 < n)
    (hv : Orthonormal ℝ v)
    (hsol : IsVariationalSol a b hStar)
    (hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (εHat k))
    (hMS_sol : IsMultiSliceSol a b v z εHat hMS)
    (hD : D.IsFullSVD (gramMatrix a v z))
    (hpos : 0 < 4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2 ∨
      ∀ j : Fin n, 0 < gramSingularValue a v z j)
    (hle : 4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2 ≤
      ∑ j : Fin n, gramSingularValue a v z j ^ 2 *
        deltaBound D.V εHat (trueDist v hStar) j ^ 2) :
    ∃ ℓ' : Fin n,
      (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2 ≤
        ∑ j : Fin n with ℓ' ≤ j, gramSingularValue a v z j ^ 2 *
          deltaBound D.V εHat (trueDist v hStar) j ^ 2) ∧
      (∀ m' : Fin n, ℓ' < m' →
        ∑ j : Fin n with m' ≤ j, gramSingularValue a v z j ^ 2 *
          deltaBound D.V εHat (trueDist v hStar) j ^ 2 <
            4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2) ∧
      (∃ ρ' ∈ Set.Icc (0 : ℝ) 1,
        ρ' * gramSingularValue a v z ℓ' ^ 2 *
            deltaBound D.V εHat (trueDist v hStar) ℓ' ^ 2 +
          ∑ j : Fin n with ℓ' < j, gramSingularValue a v z j ^ 2 *
            deltaBound D.V εHat (trueDist v hStar) j ^ 2 =
          4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2) ∧
      ∀ ρ' ∈ Set.Icc (0 : ℝ) 1,
        ρ' * gramSingularValue a v z ℓ' ^ 2 *
            deltaBound D.V εHat (trueDist v hStar) ℓ' ^ 2 +
          ∑ j : Fin n with ℓ' < j, gramSingularValue a v z j ^ 2 *
            deltaBound D.V εHat (trueDist v hStar) j ^ 2 =
          4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2 →
        boxEllipsoidMax (gramSingularValue a v z)
          (deltaBound D.V εHat (trueDist v hStar))
          (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2) =
          (∑ j : Fin n with ℓ' < j, deltaBound D.V εHat (trueDist v hStar) j ^ 2) +
            ρ' * deltaBound D.V εHat (trueDist v hStar) ℓ' ^ 2 ∧
        ‖hStar - hMS‖ ≤ Real.sqrt
          ((∑ j : Fin n with ℓ' < j, deltaBound D.V εHat (trueDist v hStar) j ^ 2) +
            ρ' * deltaBound D.V εHat (trueDist v hStar) ℓ' ^ 2 +
            trueDist v hStar (Fin.last n) ^ 2) := by
  classical
  let σ : Fin n → ℝ := gramSingularValue a v z
  let δ : Fin n → ℝ := deltaBound D.V εHat (trueDist v hStar)
  let C : ℝ := 4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last n) ^ 2
  let S : Finset (Fin n) := Finset.univ.filter fun m' : Fin n ↦
    C ≤ ∑ j : Fin n with m' ≤ j, σ j ^ 2 * δ j ^ 2
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) ≤ j) = Finset.univ := by
      ext j; simp [Fin.le_def]
    simpa [S, hfilt] using hle
  let ℓ' : Fin n := S.max' ⟨⟨0, hn⟩, h0_mem⟩
  have hℓ'_le : C ≤ ∑ j : Fin n with ℓ' ≤ j, σ j ^ 2 * δ j ^ 2 :=
    (Finset.mem_filter.mp (S.max'_mem ⟨⟨0, hn⟩, h0_mem⟩)).2
  have hℓ'_max : ∀ m' : Fin n, ℓ' < m' → ∑ j : Fin n with m' ≤ j, σ j ^ 2 * δ j ^ 2 < C := by
    intro m' hm'
    by_contra! hcm'
    exact absurd (S.le_max' m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm'⟩))
      (not_le_of_gt hm')
  have hℓ'_strict : ∑ j : Fin n with ℓ' < j, σ j ^ 2 * δ j ^ 2 ≤ C := by
    by_cases hsucc : ℓ'.1 + 1 < n
    · have hfilt : (Finset.univ.filter fun j : Fin n ↦ ℓ' < j) =
          Finset.univ.filter fun j : Fin n ↦ (⟨ℓ'.1 + 1, hsucc⟩ : Fin n) ≤ j := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
        omega
      rw [hfilt]
      exact le_of_lt (hℓ'_max ⟨ℓ'.1 + 1, hsucc⟩ (Nat.lt_succ_self ℓ'.1))
    · have hnone : (Finset.univ.filter fun j : Fin n ↦ ℓ' < j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ by have : ℓ'.1 + 1 ≤ j.1 := hj; omega
      rw [hnone, Finset.sum_empty]
      positivity
  have hδ : ∀ j : Fin n, 0 ≤ δ j := deltaBound_nonneg D.V (epsHat_nonneg_of_forall_mem_slice hhStar)
    (fun k ↦ trueDist_nonneg v hStar k)
  have hbase := isMultiSliceSol_norm_sub_le_of_isFullSVD hv hsol hhStar hMS_sol hD
  have hsplit : ∑ j : Fin n with ℓ' ≤ j, σ j ^ 2 * δ j ^ 2 =
      σ ℓ' ^ 2 * δ ℓ' ^ 2 + ∑ j : Fin n with ℓ' < j, σ j ^ 2 * δ j ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (by simp : ℓ' ∈ Finset.univ.filter fun j : Fin n ↦ ℓ' ≤ j)]
    congr 1
    refine Finset.sum_congr (by
      ext j
      simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle (Ne.symm hne),
        fun hlt ↦ ⟨ne_of_gt hlt, le_of_lt hlt⟩⟩) (fun _ _ ↦ rfl)
  have hex_rho : ∃ ρ' ∈ Set.Icc (0 : ℝ) 1,
      ρ' * σ ℓ' ^ 2 * δ ℓ' ^ 2 + ∑ j : Fin n with ℓ' < j, σ j ^ 2 * δ j ^ 2 = C := by
    by_cases hw : σ ℓ' ^ 2 * δ ℓ' ^ 2 = 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [mul_assoc, hw, mul_zero, zero_add]
      rw [hsplit, hw, zero_add] at hℓ'_le
      exact le_antisymm hℓ'_strict hℓ'_le
    · have hw_pos : 0 < σ ℓ' ^ 2 * δ ℓ' ^ 2 :=
        lt_of_le_of_ne (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hw)
      let ρ' : ℝ := (C - ∑ j : Fin n with ℓ' < j, σ j ^ 2 * δ j ^ 2) / (σ ℓ' ^ 2 * δ ℓ' ^ 2)
      refine ⟨ρ', ⟨div_nonneg (sub_nonneg.mpr hℓ'_strict) hw_pos.le,
        (div_le_one hw_pos).mpr (by linarith [hℓ'_le, hsplit])⟩, ?_⟩
      dsimp only [ρ']
      rw [mul_assoc, div_mul_cancel₀ _ hw, sub_add_cancel]
  refine ⟨ℓ', hℓ'_le, hℓ'_max, hex_rho, fun ρ' hρ' hρ'_eq ↦ ?_⟩
  have hbox := boxEllipsoidMax_eq_ge_cutoff σ δ C (by positivity) (gramSingularValue_nonneg a v z)
    (gramSingularValue_antitone a v z) hδ hpos hℓ'_le hρ' hρ'_eq
  exact ⟨hbox, by rwa [← hbox]⟩

end WorstCaseBound

/-! ### 4. Non-Strict Cutoff Counterexample on `EuclideanSpace ℝ (Fin 4)` -/

section CutoffCounterexample

/-- Explicit `EuclideanSpace ℝ (Fin 4)` witness (`n = 2`, `m = 2`) exhibiting the zero-budget /
zero-weight degeneracy of the non-strict `≥`-cutoff error formula: with invertible bilinear form
`a(x, y) = x 2 * y 0 + x 3 * y 1 + x 0 * y 2 + x 1 * y 3`, `v = z = ![e₀, e₁]`, `hStar = e₀`,
`b = a hStar`, `εHat = trueDist v hStar`, `hMS = -e₀`, and `D = ⟨1, 0, 1⟩`, we have `C = 0`,
`gramMatrix a v z = 0`, `‖hStar - hMS‖ = 2`, and the largest index `ℓ' = 1` with
`0 ≤ ∑ j with ℓ' ≤ j, σ_j^2 δ_j^2` produces `0 < 2` for every `ρ' ∈ [0, 1]`, whereas
`isMultiSliceSol_norm_sub_le_of_isFullSVD` yields the sharp bound `2 ≤ 2`. -/
theorem exists_not_multiSlice_ge_cutoff_bound :
    ∃ (a : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (b : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
      (v z : Fin 2 → EuclideanSpace ℝ (Fin 4))
      (hStar hMS : EuclideanSpace ℝ (Fin 4))
      (εHat : Fin 3 → ℝ)
      (D : Matrix.FullSVD 2 2),
      Orthonormal ℝ v ∧
      Orthonormal ℝ z ∧
      Orthonormal ℝ (rieszRep a z) ∧
      IsVariationalSol a b hStar ∧
      (∀ h, IsVariationalSol a b h → h = hStar) ∧
      (∀ k : Fin 3, hStar ∈ slice (nestedSubspace v k) (εHat k)) ∧
      IsMultiSliceSol a b v z εHat hMS ∧
      gramMatrix a v z = 0 ∧
      D.IsFullSVD (gramMatrix a v z) ∧
      4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last 2) ^ 2 = 0 ∧
      (0 : ℝ) ≤ ∑ j : Fin 2 with (1 : Fin 2) ≤ j,
        gramSingularValue a v z j ^ 2 *
          deltaBound D.V εHat (trueDist v hStar) j ^ 2 ∧
      ‖hStar - hMS‖ = 2 ∧
      Real.sqrt
        (boxEllipsoidMax (gramSingularValue a v z)
          (deltaBound D.V εHat (trueDist v hStar))
          (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last 2) ^ 2) +
          trueDist v hStar (Fin.last 2) ^ 2) = 2 ∧
      ∀ ρ' ∈ Set.Icc (0 : ℝ) 1,
        ρ' * gramSingularValue a v z 1 ^ 2 *
            deltaBound D.V εHat (trueDist v hStar) 1 ^ 2 +
          ∑ j : Fin 2 with (1 : Fin 2) < j,
            gramSingularValue a v z j ^ 2 *
              deltaBound D.V εHat (trueDist v hStar) j ^ 2 =
          4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last 2) ^ 2 ∧
        Real.sqrt
          ((∑ j : Fin 2 with (1 : Fin 2) < j,
              deltaBound D.V εHat (trueDist v hStar) j ^ 2) +
            ρ' * deltaBound D.V εHat (trueDist v hStar) 1 ^ 2 +
            trueDist v hStar (Fin.last 2) ^ 2) = 0 ∧
        Real.sqrt
          ((∑ j : Fin 2 with (1 : Fin 2) < j,
              deltaBound D.V εHat (trueDist v hStar) j ^ 2) +
            ρ' * deltaBound D.V εHat (trueDist v hStar) 1 ^ 2 +
            trueDist v hStar (Fin.last 2) ^ 2) < ‖hStar - hMS‖ := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i 1
  have hsingle : ∀ p q : Fin 4, e p q = if p = q then 1 else 0 := fun p q ↦ by
    simp [e, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hinner_e : ∀ p q : Fin 4, ⟪e p, e q⟫_ℝ = if p = q then 1 else 0 := fun p q ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, hsingle]
    fin_cases p <;> fin_cases q <;> norm_num
  have he_ortho : Orthonormal ℝ e := orthonormal_iff_ite.mpr hinner_e
  let J_lin : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 2, x 3, x 0, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let J : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := J_lin.toContinuousLinearMap
  have hJ_invol : ∀ x, J (J x) = x := fun x ↦ by ext i; fin_cases i <;> simp [J, J_lin]
  have hJ_symm : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ := fun x y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
      J, LinearMap.coe_toContinuousLinearMap', J_lin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hJe0 : J (e 0) = e 2 := by ext i; fin_cases i <;> simp [J, J_lin, hsingle]
  have hJe1 : J (e 1) = e 3 := by ext i; fin_cases i <;> simp [J, J_lin, hsingle]
  let a : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := (innerSL ℝ).comp J
  let v : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![e 0, e 1]
  let z : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![e 0, e 1]
  let hStar : EuclideanSpace ℝ (Fin 4) := e 0
  let b : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := a hStar
  let εHat : Fin 3 → ℝ := trueDist v hStar
  let hMS : EuclideanSpace ℝ (Fin 4) := -e 0
  let D : Matrix.FullSVD 2 2 := ⟨1, 0, 1⟩
  have hv_ortho : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v] <;> rw [hinner_e] <;> simp
  have hriesz_eq : rieszRep a z = ![e 2, e 3] := by
    ext j i
    have hr : rieszRep a z j = J (z j) := ext_inner_right ℝ fun y ↦ by
      rw [inner_rieszRep_left, real_inner_comm]; exact hJ_symm y (z j)
    rw [hr]; fin_cases j <;> simp [z, hJe0, hJe1]
  have hriesz_ortho : Orthonormal ℝ (rieszRep a z) := by
    rw [hriesz_eq, orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp <;> rw [hinner_e] <;> simp
  have hsol_uniq : ∀ h, IsVariationalSol a b h → h = hStar := fun h hh ↦ by
    have hJeq : J h = J hStar := ext_inner_right ℝ fun y ↦ by
      simpa [a, b, real_inner_comm] using hh y
    rw [← hJ_invol h, hJeq, hJ_invol]
  have he0_mem1 : e 0 ∈ nestedSubspace v 1 :=
    (nestedSubspace_def v 1).symm ▸ Submodule.subset_span ⟨0, by decide, rfl⟩
  have he0_mem2 : e 0 ∈ nestedSubspace v (Fin.last 2) :=
    (nestedSubspace_last v).symm ▸ Submodule.subset_span ⟨0, rfl⟩
  have he0_norm : ‖e 0‖ = 1 := he_ortho.1 0
  have hdist0 : trueDist v hStar 0 = 1 := by
    rw [trueDist_def, nestedSubspace_zero, Submodule.bot_coe, Metric.infDist_singleton,
      dist_zero_right, he0_norm]
  have hdist1 : trueDist v hStar 1 = 0 :=
    (trueDist_def v hStar 1).symm ▸ Metric.infDist_zero_of_mem he0_mem1
  have hdist2 : trueDist v hStar (Fin.last 2) = 0 :=
    (trueDist_def v hStar (Fin.last 2)).symm ▸ Metric.infDist_zero_of_mem he0_mem2
  have hMS_feas : IsMultiSliceFeasible v εHat hMS := by
    refine (isMultiSliceFeasible_iff).mpr ⟨Submodule.neg_mem _ he0_mem2, fun k ↦ ?_⟩
    fin_cases k
    · change Metric.infDist (-e 0) (nestedSubspace v 0 : Set _) ≤ εHat 0
      rw [nestedSubspace_zero, Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right,
        norm_neg, he0_norm, show εHat 0 = 1 from hdist0]
    · change Metric.infDist (-e 0) (nestedSubspace v 1 : Set _) ≤ εHat 1
      rw [Metric.infDist_zero_of_mem (Submodule.neg_mem _ he0_mem1), show εHat 1 = 0 from hdist1]
    · change Metric.infDist (-e 0) (nestedSubspace v 2 : Set _) ≤ εHat 2
      rw [show (2 : Fin 3) = Fin.last 2 from rfl,
        Metric.infDist_zero_of_mem (Submodule.neg_mem _ he0_mem2),
        show εHat (Fin.last 2) = 0 from hdist2]
  have hgram : gramMatrix a v z = 0 := by
    ext i j
    rw [gramMatrix_apply, hriesz_eq, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> dsimp [v] <;> rw [hinner_e] <;> simp
  have ha_zero_on_v : ∀ h ∈ nestedSubspace v (Fin.last 2), ∀ j : Fin 2, a h (z j) = 0 := by
    intro h hh j
    rw [← inner_rieszRep_right, hriesz_eq]
    rw [nestedSubspace_last] at hh
    refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_left _)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun c y _ hy ↦ by rw [inner_smul_left, hy, mul_zero]) hh
    rcases hy with ⟨i, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp [v] <;> rw [hinner_e] <;> simp
  have hMS_sol : IsMultiSliceSol a b v z εHat hMS := by
    refine (isMultiSliceSol_iff).mpr ⟨hMS_feas, fun h _ ↦ ?_⟩
    have hcost0 : msCost a b z hMS = 0 := by
      rw [msCost_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ha_zero_on_v hMS (isMultiSliceFeasible_iff.mp hMS_feas).1 j,
        show b (z j) = a hStar (z j) from rfl, ha_zero_on_v hStar he0_mem2 j, sub_self,
        zero_pow two_ne_zero]
    rw [hcost0]
    exact msCost_nonneg a b z h
  have hD : D.IsFullSVD (gramMatrix a v z) := by
    refine (Matrix.FullSVD.isFullSVD_iff D (gramMatrix a v z)).mpr
      ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, fun _ ↦ le_rfl, antitone_const, ?_⟩
    rw [hgram, Matrix.FullSVD.eval_def]
    ext i j
    simp [D, Matrix.mul_apply, Matrix.FullSVD.sigmaMatrix_apply]
  have hσ_zero : ∀ j : Fin 2, gramSingularValue a v z j = 0 := fun j ↦ by
    rw [gramSingularValue_def, hgram]; simp
  have hC_zero : 4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last 2) ^ 2 = 0 := by
    rw [hdist2]; ring
  have hc0 : (0 : Fin 2).castSucc = 0 := rfl
  have hc1 : (1 : Fin 2).castSucc = 1 := rfl
  have hδ0 : deltaBound D.V εHat (trueDist v hStar) 0 = 2 := by
    rw [deltaBound_def, Fin.sum_univ_two]; simp [D, εHat, hc0, hc1, hdist0, hdist1]; norm_num
  have hδ1 : deltaBound D.V εHat (trueDist v hStar) 1 = 0 := by
    rw [deltaBound_def, Fin.sum_univ_two]; simp [D, εHat, hc0, hc1, hdist0, hdist1]
  have hnorm_diff : ‖hStar - hMS‖ = 2 := by
    have hdiff : hStar - hMS = (2 : ℝ) • e 0 := by simp only [hStar, hMS, sub_neg_eq_add, two_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
  have hbox_eq :
      boxEllipsoidMax (gramSingularValue a v z) (deltaBound D.V εHat (trueDist v hStar))
          (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last 2) ^ 2) = 4 := by
    have hle0 : ∑ j : Fin 2, gramSingularValue a v z j ^ 2 *
          deltaBound D.V εHat (trueDist v hStar) j ^ 2 ≤
        4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last 2) ^ 2 := by
      rw [hC_zero]; simp [hσ_zero]
    rw [boxEllipsoidMax_of_le _ _ _ hle0, Fin.sum_univ_two, hδ0, hδ1]; norm_num
  have hrepaired :
      Real.sqrt (boxEllipsoidMax (gramSingularValue a v z) (deltaBound D.V εHat (trueDist v hStar))
          (4 * gammaConst a v z ^ 2 * trueDist v hStar (Fin.last 2) ^ 2) +
          trueDist v hStar (Fin.last 2) ^ 2) = 2 := by
    rw [hbox_eq, hdist2, show (4 : ℝ) + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨a, b, v, z, hStar, hMS, εHat, D, hv_ortho, hv_ortho, hriesz_ortho, fun _ ↦ rfl,
    hsol_uniq, fun k ↦ (mem_slice_iff).mpr (by rw [← trueDist_def]), hMS_sol, hgram, hD, hC_zero,
    by simp [hσ_zero], hnorm_diff, hrepaired, fun ρ' _ ↦ ⟨by rw [hC_zero]; simp [hσ_zero], ?_, ?_⟩⟩
  · have hempty : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by
      ext j; fin_cases j <;> simp
    rw [hempty, Finset.sum_empty, hδ1, hdist2]; norm_num
  · have hempty : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by
      ext j; fin_cases j <;> simp
    rw [hempty, Finset.sum_empty, hδ1, hdist2, hnorm_diff]; norm_num

end CutoffCounterexample

end Papers.arxiv_1805_03910
