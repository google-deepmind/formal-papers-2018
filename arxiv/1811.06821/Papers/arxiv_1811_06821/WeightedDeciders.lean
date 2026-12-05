module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Elbracht, Jay Lilian Kneip, and Maximilian Teegen, "Tangles are Decided by Weighted
Vertex Sets", arXiv:1811.06821 (v4), https://arxiv.org/abs/1811.06821 (Advances in Combinatorics
2020:9, DOI: 10.19086/aic.13691). Original paper copyright (c) 2018-2020 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SetFamily.SetSeparation.Profile
public import PaperLib.Optimization.LinearProgramming.TuckerDuality

/-!
# Weighted Vertex-Set Deciders for Regular Profiles and Tangles

Under standard Lean axioms, this module formalizes Section 2 ("Weighted deciders") of Christian
Elbracht, Jay Lilian Kneip, and Maximilian Teegen, *"Tangles are Decided by Weighted Vertex Sets"*,
`arXiv:1811.06821v4` (*Advances in Combinatorics* 2020:9, `weighted-deciders-journal.tex`).

Given a separation universe `U` on a finite ground type `V` and a regular `k`-profile `P` in `U`,
the cross-difference matrix `maximalSepMatrix P` indexed by the `TSepLe`-maximal elements of `P`
has vanishing diagonal and strictly positive off-diagonal symmetric part. Applying Tucker's
skew-symmetric duality theorem (Lemma 4) to the skew-symmetric part, aggregating separator weights
via `sepSumWeight`, and perturbing at a strict right-side vertex in the single-coordinate support
case yields a nonnegative real weight function deciding `P` on all separations in `U` of order
`< k`. Rational density and common-denominator clearing convert this real weight into a
natural-valued vertex weight `w : V → ℕ`, establishing Theorem 5 (regular profiles), Theorem 2
(simple graph tangles), and the hypergraph tangle remark after Theorem 2.

## Main declarations

* `Papers.arxiv_1811_06821.maximalSepMatrix`: maximal-separation cross-difference matrix.
* `Papers.arxiv_1811_06821.maximalSepMatrix_add_transpose_pos_of_ne`: off-diagonal positivity of
  `M + Mᵀ` via Lemma 3.
* `Papers.arxiv_1811_06821.sepSumWeight`: separator-sum vertex weights and double-counting
  identities.
* `Papers.arxiv_1811_06821.exists_real_weight_decider_of_isRegularProfile`: real nonnegative
  vertex-weight decider for regular `k`-profiles.
* `Papers.arxiv_1811_06821.exists_nat_weight_of_real_nonneg_strict_ineq`: discretization of
  nonnegative real vertex weights preserving finite families of strict subset-sum inequalities.
* `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isRegularProfile`,
  `Papers.arxiv_1811_06821.exists_nat_weight_decider_finset_of_isRegularProfile`: Theorem 5.
* `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isTangle`,
  `Papers.arxiv_1811_06821.exists_nat_weight_decider_finset_of_isTangle`: Theorem 2.
* `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_hypergraph_isTangle`,
  `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_hypergraph_isTangle_of_finite`: hypergraph
  tangle extension remark after Theorem 2.
-/

public section

open scoped Matrix
open PaperLib.SetSeparation

namespace Papers.arxiv_1811_06821

/-! ### 1. Maximal-separation cross-difference matrix and double-counting -/

section MaximalSepMatrix

variable {V : Type*}

/-- For a family `P` of oriented separations of `V`, the square real matrix indexed by the
`TSepLe`-maximal elements of `P` whose `(i, j)` entry equals
`|(B_i ∩ (A_j ∩ B_j))| - |(A_i ∩ (A_j ∩ B_j))|`. -/
@[expose] noncomputable def maximalSepMatrix (P : Set (Set V × Set V)) :
    Matrix {s : Set V × Set V // IsMaximalSep P s}
      {s : Set V × Set V // IsMaximalSep P s} ℝ :=
  Matrix.of fun i j ↦
    ((i.1.2 ∩ (j.1.1 ∩ j.1.2)).ncard : ℝ) - ((i.1.1 ∩ (j.1.1 ∩ j.1.2)).ncard : ℝ)

/-- Definitional unfolding of `maximalSepMatrix`. -/
theorem maximalSepMatrix_def (P : Set (Set V × Set V)) :
    maximalSepMatrix P = Matrix.of fun i j ↦
      ((i.1.2 ∩ (j.1.1 ∩ j.1.2)).ncard : ℝ) - ((i.1.1 ∩ (j.1.1 ∩ j.1.2)).ncard : ℝ) :=
  rfl

@[simp, grind =]
theorem maximalSepMatrix_apply (P : Set (Set V × Set V))
    (i j : {s : Set V × Set V // IsMaximalSep P s}) :
    maximalSepMatrix P i j =
      ((i.1.2 ∩ (j.1.1 ∩ j.1.2)).ncard : ℝ) - ((i.1.1 ∩ (j.1.1 ∩ j.1.2)).ncard : ℝ) :=
  rfl

/-- Every diagonal entry of `maximalSepMatrix` vanishes. -/
theorem maximalSepMatrix_diag (P : Set (Set V × Set V))
    (i : {s : Set V × Set V // IsMaximalSep P s}) :
    maximalSepMatrix P i i = 0 := by
  rw [maximalSepMatrix_apply]
  have h1 : i.1.2 ∩ (i.1.1 ∩ i.1.2) = i.1.1 ∩ i.1.2 := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  have h2 : i.1.1 ∩ (i.1.1 ∩ i.1.2) = i.1.1 ∩ i.1.2 := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  rw [h1, h2, sub_self]

/-- For any `k`-profile `P` in a separation universe `U`, distinct `TSepLe`-maximal elements
`i ≠ j` of `P` satisfy `0 < maximalSepMatrix P i j + maximalSepMatrix P j i`. -/
theorem maximalSepMatrix_add_transpose_pos_of_ne {U P : Set (Set V × Set V)} {k : ℕ}
    (hU : IsUniverse U) (hP : IsProfile U k P)
    {i j : {s : Set V × Set V // IsMaximalSep P s}} (hne : i ≠ j) :
    0 < maximalSepMatrix P i j + maximalSepMatrix P j i := by
  have hlt : (((i.1.1 ∩ (j.1.1 ∩ j.1.2)).ncard + (j.1.1 ∩ (i.1.1 ∩ i.1.2)).ncard : ℕ) : ℝ) <
      (((i.1.2 ∩ (j.1.1 ∩ j.1.2)).ncard + (j.1.2 ∩ (i.1.1 ∩ i.1.2)).ncard : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (hP.ncard_inter_sep_lt hU i.2 j.2 (Subtype.coe_ne_coe.mpr hne))
  rw [Nat.cast_add, Nat.cast_add] at hlt
  rw [maximalSepMatrix_apply, maximalSepMatrix_apply]
  linarith

/-- Every diagonal entry of `Matrix.transposeSymmPart (maximalSepMatrix P)` vanishes. -/
theorem transposeSymmPart_maximalSepMatrix_diag (P : Set (Set V × Set V))
    (i : {s : Set V × Set V // IsMaximalSep P s}) :
    Matrix.transposeSymmPart (maximalSepMatrix P) i i = 0 := by
  rw [Matrix.transposeSymmPart_apply, maximalSepMatrix_diag, add_zero, mul_zero]

/-- Off the diagonal (`i ≠ j`), `Matrix.transposeSymmPart (maximalSepMatrix P) i j` is
strictly positive for any `k`-profile `P` in a separation universe `U`. -/
theorem transposeSymmPart_maximalSepMatrix_pos_of_ne {U P : Set (Set V × Set V)} {k : ℕ}
    (hU : IsUniverse U) (hP : IsProfile U k P)
    {i j : {s : Set V × Set V // IsMaximalSep P s}} (hne : i ≠ j) :
    0 < Matrix.transposeSymmPart (maximalSepMatrix P) i j := by
  rw [Matrix.transposeSymmPart_apply]
  exact mul_pos (by norm_num) (maximalSepMatrix_add_transpose_pos_of_ne hU hP hne)

end MaximalSepMatrix

section SepSumWeight

/-- For a separation family `P` on a ground type `V` and coordinates `x` indexed by the
`TSepLe`-maximal elements of `P`, the vertex weight `sepSumWeight P x v` sums `x i` over all
maximal elements `i` whose separator `i.1.1 ∩ i.1.2` contains `v`. -/
@[expose] noncomputable def sepSumWeight {V : Type*} (P : Set (Set V × Set V))
    (x : {s : Set V × Set V // IsMaximalSep P s} → ℝ) (v : V) : ℝ :=
  ∑ᶠ i ∈ {j : {s : Set V × Set V // IsMaximalSep P s} | v ∈ j.1.1 ∩ j.1.2}, x i

/-- Definitional unfolding of `sepSumWeight`. -/
theorem sepSumWeight_def {V : Type*} (P : Set (Set V × Set V))
    (x : {s : Set V × Set V // IsMaximalSep P s} → ℝ) (v : V) :
    sepSumWeight P x v =
      ∑ᶠ i ∈ {j : {s : Set V × Set V // IsMaximalSep P s} | v ∈ j.1.1 ∩ j.1.2}, x i :=
  rfl

/-- If `x` has nonnegative coordinates, then `sepSumWeight P x` is nonnegative at every vertex. -/
theorem sepSumWeight_nonneg {V : Type*} (P : Set (Set V × Set V))
    {x : {s : Set V × Set V // IsMaximalSep P s} → ℝ} (hx : ∀ i, 0 ≤ x i) (v : V) :
    0 ≤ sepSumWeight P x v := by
  rw [sepSumWeight_def]
  exact finsum_nonneg fun i ↦ finsum_nonneg fun _ ↦ hx i

/-- Double-counting identity for `sepSumWeight`: on a finite ground type `V`, summing
`sepSumWeight P x` over any subset `Y ⊆ V` equals the `x`-weighted sum of the intersection sizes
`|(Y ∩ (A_i ∩ B_i))|`. -/
theorem finsum_sepSumWeight_eq {V : Type*} [Finite V] (P : Set (Set V × Set V))
    (x : {s : Set V × Set V // IsMaximalSep P s} → ℝ) (Y : Set V) :
    ∑ᶠ y ∈ Y, sepSumWeight P x y =
      ∑ᶠ i : {s : Set V × Set V // IsMaximalSep P s},
        x i * ((Y ∩ (i.1.1 ∩ i.1.2)).ncard : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype {s : Set V × Set V // IsMaximalSep P s} := Fintype.ofFinite _
  rw [finsum_mem_eq_toFinset_sum, finsum_eq_sum_of_fintype]
  have hterm (y : V) :
      sepSumWeight P x y =
        ∑ i : {s : Set V × Set V // IsMaximalSep P s},
          if y ∈ i.1.1 ∩ i.1.2 then x i else 0 := by
    rw [sepSumWeight_def, finsum_mem_eq_toFinset_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext y
  simp

/-- For any `TSepLe`-maximal element `i` of `P` on a finite ground type `V`, subtracting the
`sepSumWeight P x` total on the left side `i.1.1` from that on the right side `i.1.2` gives
`(maximalSepMatrix P *ᵥ x) i`. -/
theorem finsum_sepSumWeight_sub_eq_mulVec {V : Type*} [Finite V] (P : Set (Set V × Set V))
    [Fintype {s : Set V × Set V // IsMaximalSep P s}]
    (x : {s : Set V × Set V // IsMaximalSep P s} → ℝ)
    (i : {s : Set V × Set V // IsMaximalSep P s}) :
    ∑ᶠ u ∈ i.1.2, sepSumWeight P x u - ∑ᶠ u ∈ i.1.1, sepSumWeight P x u =
      (maximalSepMatrix P *ᵥ x) i := by
  rw [finsum_sepSumWeight_eq, finsum_sepSumWeight_eq, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  simp only [Matrix.mulVec, dotProduct, maximalSepMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end SepSumWeight

/-! ### 2. Real nonnegative weight decider theorem for regular profiles -/

section RealWeightDecider

variable {V : Type*} [Finite V]

private lemma finsum_mem_mono_of_nonneg {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {X Y : Set V}
    (hXY : X ⊆ Y) :
    ∑ᶠ u ∈ X, w u ≤ ∑ᶠ u ∈ Y, w u := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Set.toFinset_subset_toFinset.mpr hXY)
    fun u _ _ ↦ hw u

private lemma finsum_mem_ite_eq [DecidableEq V] (S : Set V) (v₀ : V) [Decidable (v₀ ∈ S)]
    (ε : ℝ) :
    (∑ᶠ u ∈ S, if u = v₀ then ε else 0) = if v₀ ∈ S then ε else 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [finsum_mem_eq_toFinset_sum]
  simp [Set.mem_toFinset]

private lemma decider_iff_of_maximal_strict {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (hmax : ∀ s : Set V × Set V, IsMaximalSep P s → ∑ᶠ u ∈ s.1, w u < ∑ᶠ u ∈ s.2, w u)
    {A B : Set V} (hAB_U : (A, B) ∈ U) (hord : (A ∩ B).encard < k) :
    (A, B) ∈ P ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u := by
  have hmem_lt : ∀ {C D : Set V}, (C, D) ∈ P → ∑ᶠ u ∈ C, w u < ∑ᶠ u ∈ D, w u := by
    intro C D hCD
    obtain ⟨m, hm, hle⟩ := exists_isMaximalSep_tsepLe hCD
    rw [SimpleGraph.tsepLe_iff] at hle
    exact (finsum_mem_mono_of_nonneg hw hle.1).trans_lt
      ((hmax m hm).trans_le (finsum_mem_mono_of_nonneg hw hle.2))
  refine ⟨hmem_lt, fun hlt ↦ ?_⟩
  exact (hP.mem_or_swap_mem hAB_U hord).resolve_right fun hBA ↦ lt_asymm hlt (hmem_lt hBA)

/-- Every regular `k`-profile `P` in a separation universe `U` on a finite ground type `V` is
decided on all separations in `U` of order `< k` by a nonnegative real vertex-weight function
`w : V → ℝ`. -/
theorem exists_real_weight_decider_of_isRegularProfile {U P : Set (Set V × Set V)} {k : ℕ}
    (hU : IsUniverse U) (hP : IsRegularProfile U k P) :
    ∃ w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧
      ∀ A B : Set V, (A, B) ∈ U → (A ∩ B).encard < k →
        ((A, B) ∈ P ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  suffices hmax_ex : ∃ w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧
      ∀ s : Set V × Set V, IsMaximalSep P s → ∑ᶠ u ∈ s.1, w u < ∑ᶠ u ∈ s.2, w u by
    obtain ⟨w, hw, hmax⟩ := hmax_ex
    exact ⟨w, hw, fun A B hAB hord ↦ decider_iff_of_maximal_strict hP.isProfile hw hmax hAB hord⟩
  by_cases hneI : Nonempty {s : Set V × Set V // IsMaximalSep P s}
  · classical
    let I := {s : Set V × Set V // IsMaximalSep P s}
    have : Fintype V := Fintype.ofFinite V
    have : Fintype I := Fintype.ofFinite I
    let M : Matrix I I ℝ := maximalSepMatrix P
    let K' : Matrix I I ℝ := Matrix.transposeSymmPart M
    let K : Matrix I I ℝ := Matrix.transposeSkewPart M
    obtain ⟨x, hKx, hx, hpos⟩ :=
      Matrix.exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg
        (M := K) (Matrix.transpose_transposeSkewPart M)
    have hex_pos : ∃ i₀ : I, 0 < x i₀ := by
      by_contra! hall
      have hx0 : x = 0 := funext fun i ↦ le_antisymm (hall i) (hx i)
      obtain ⟨i₀⟩ := hneI
      have hi₀ := hpos i₀
      simp [hx0] at hi₀
    obtain ⟨i₀, hxi₀⟩ := hex_pos
    have hM_decomp : ∀ j : I, (M *ᵥ x) j = (K *ᵥ x) j + (K' *ᵥ x) j := fun j ↦ by
      have hadd : K + K' = M := Matrix.transposeSkewPart_add_transposeSymmPart M
      rw [← hadd, Matrix.add_mulVec, Pi.add_apply]
    by_cases htwo : ∃ i₁ : I, i₁ ≠ i₀ ∧ 0 < x i₁
    · obtain ⟨i₁, hi₁_ne, hxi₁⟩ := htwo
      refine ⟨sepSumWeight P x, sepSumWeight_nonneg P hx, fun s hs ↦ ?_⟩
      let j : I := ⟨s, hs⟩
      have hK'_nonneg : ∀ l : I, 0 ≤ K' j l * x l := fun l ↦ by
        by_cases hjl : j = l
        · subst hjl
          rw [show K' j j = Matrix.transposeSymmPart (maximalSepMatrix P) j j from rfl,
            transposeSymmPart_maximalSepMatrix_diag, zero_mul]
        · exact mul_nonneg
            (transposeSymmPart_maximalSepMatrix_pos_of_ne hU hP.isProfile hjl).le (hx l)
      have hK'_pos : 0 < (K' *ᵥ x) j := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_pos' (fun l _ ↦ hK'_nonneg l) ?_
        by_cases hji₀ : j = i₀
        · refine ⟨i₁, Finset.mem_univ i₁, mul_pos ?_ hxi₁⟩
          exact transposeSymmPart_maximalSepMatrix_pos_of_ne hU hP.isProfile (hji₀ ▸ hi₁_ne.symm)
        · refine ⟨i₀, Finset.mem_univ i₀, mul_pos ?_ hxi₀⟩
          exact transposeSymmPart_maximalSepMatrix_pos_of_ne hU hP.isProfile hji₀
      have hMx_pos : 0 < (M *ᵥ x) j := by
        rw [hM_decomp j]
        exact add_pos_of_nonneg_of_pos (hKx j) hK'_pos
      have hdiff := finsum_sepSumWeight_sub_eq_mulVec P x j
      exact sub_pos.mp (hdiff.symm ▸ hMx_pos)
    · push Not at htwo
      have hx_zero : ∀ l : I, l ≠ i₀ → x l = 0 := fun l hl ↦
        le_antisymm (htwo l hl) (hx l)
      let w₀ : V → ℝ := sepSumWeight P x
      have hw₀_nonneg : ∀ v : V, 0 ≤ w₀ v := sepSumWeight_nonneg P hx
      have hw₀_pos_ne : ∀ j : I, j ≠ i₀ → 0 < ∑ᶠ u ∈ j.1.2, w₀ u - ∑ᶠ u ∈ j.1.1, w₀ u := by
        intro j hj
        have hK'j : (K' *ᵥ x) j = K' j i₀ * x i₀ := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_single i₀ (fun l _ hl ↦ by rw [hx_zero l hl, mul_zero])
            (fun habs ↦ (habs (Finset.mem_univ i₀)).elim)
        have hK'_pos : 0 < (K' *ᵥ x) j := by
          rw [hK'j]
          exact mul_pos (transposeSymmPart_maximalSepMatrix_pos_of_ne hU hP.isProfile hj) hxi₀
        have hMx_pos : 0 < (M *ᵥ x) j := by
          rw [hM_decomp j]
          exact add_pos_of_nonneg_of_pos (hKx j) hK'_pos
        have hdiff := finsum_sepSumWeight_sub_eq_mulVec P x j
        exact hdiff.symm ▸ hMx_pos
      have hw₀_eq_i₀ : ∑ᶠ u ∈ i₀.1.2, w₀ u - ∑ᶠ u ∈ i₀.1.1, w₀ u = 0 := by
        rw [show w₀ = sepSumWeight P x from rfl, finsum_sepSumWeight_sub_eq_mulVec P x i₀,
          Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i₀ (fun l _ hl ↦ by rw [hx_zero l hl, mul_zero])
          (fun habs ↦ (habs (Finset.mem_univ i₀)).elim)]
        change (maximalSepMatrix P) i₀ i₀ * x i₀ = 0
        rw [maximalSepMatrix_diag, zero_mul]
      obtain ⟨v₀, hv₀B, hv₀A⟩ := hP.right_sdiff_nonempty i₀.2.mem
      let J : Finset I := Finset.univ.erase i₀
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧
          ∀ j : I, j ≠ i₀ → ε < ∑ᶠ u ∈ j.1.2, w₀ u - ∑ᶠ u ∈ j.1.1, w₀ u := by
        by_cases hJ : J.Nonempty
        · let m : ℝ := J.inf' hJ fun j ↦ ∑ᶠ u ∈ j.1.2, w₀ u - ∑ᶠ u ∈ j.1.1, w₀ u
          have hm_pos : 0 < m :=
            (Finset.lt_inf'_iff hJ).mpr fun j hj ↦ hw₀_pos_ne j (Finset.ne_of_mem_erase hj)
          refine ⟨m / 2, half_pos hm_pos, fun j hj ↦ ?_⟩
          have hm_le : m ≤ ∑ᶠ u ∈ j.1.2, w₀ u - ∑ᶠ u ∈ j.1.1, w₀ u :=
            Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          linarith
        · exact ⟨1, zero_lt_one, fun j hj ↦
            (hJ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).elim⟩
      obtain ⟨ε, hε_pos, hε_lt⟩ := hex_eps
      let w : V → ℝ := fun v ↦ w₀ v + if v = v₀ then ε else 0
      have hw_nonneg : ∀ v : V, 0 ≤ w v := fun v ↦ by
        refine add_nonneg (hw₀_nonneg v) ?_
        split_ifs
        · exact hε_pos.le
        · exact le_rfl
      have hw_sum : ∀ S : Set V,
          ∑ᶠ u ∈ S, w u = (∑ᶠ u ∈ S, w₀ u) + if v₀ ∈ S then ε else 0 := fun S ↦ by
        rw [show w = fun v ↦ w₀ v + if v = v₀ then ε else 0 from rfl,
          finsum_mem_add_distrib (Set.toFinite S), finsum_mem_ite_eq]
      refine ⟨w, hw_nonneg, fun s hs ↦ ?_⟩
      let j : I := ⟨s, hs⟩
      change ∑ᶠ u ∈ j.1.1, w u < ∑ᶠ u ∈ j.1.2, w u
      rw [hw_sum j.1.1, hw_sum j.1.2]
      by_cases hj : j = i₀
      · rw [hj]
        have hA : (if v₀ ∈ i₀.1.1 then ε else 0) = 0 := by simp [hv₀A]
        have hB : (if v₀ ∈ i₀.1.2 then ε else 0) = ε := by simp [hv₀B]
        rw [hA, hB, add_zero]
        linarith
      · have hlt_j := hε_lt j hj
        have h1 : (if v₀ ∈ j.1.1 then ε else 0) ≤ ε := by
          split_ifs
          · exact le_rfl
          · exact hε_pos.le
        have h2 : 0 ≤ (if v₀ ∈ j.1.2 then ε else 0) := by
          split_ifs
          · exact hε_pos.le
          · exact le_rfl
        linarith
  · exact ⟨0, fun _ ↦ le_rfl, fun s hs ↦ (hneI ⟨⟨s, hs⟩⟩).elim⟩

end RealWeightDecider

/-! ### 3. Discretization of nonnegative real weights to natural weights -/

/-- Any nonnegative real weight function `w : V → ℝ` on a finite type `V` satisfying a family `S`
of strict subset-sum inequalities `w(A) < w(B)` admits a natural-valued weight function
`wNat : V → ℕ` satisfying the same strict subset-sum inequalities for every `(A, B) ∈ S`. -/
theorem exists_nat_weight_of_real_nonneg_strict_ineq {V : Type*} [Finite V] {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) {S : Set (Set V × Set V)}
    (hS : ∀ ⦃p : Set V × Set V⦄, p ∈ S → ∑ᶠ u ∈ p.1, w u < ∑ᶠ u ∈ p.2, w u) :
    ∃ wNat : V → ℕ, ∀ ⦃p : Set V × Set V⦄, p ∈ S → ∑ᶠ u ∈ p.1, wNat u < ∑ᶠ u ∈ p.2, wNat u := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (Set V × Set V) := Fintype.ofFinite (Set V × Set V)
  by_cases hS_ne : S.toFinset.Nonempty
  · let gap : ℝ :=
      S.toFinset.inf' hS_ne fun p ↦ ∑ u ∈ p.2.toFinset, w u - ∑ u ∈ p.1.toFinset, w u
    have hgap_pos : 0 < gap := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hpS : p ∈ S := Set.mem_toFinset.mp hp
      have hlt := hS hpS
      rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum] at hlt
      exact sub_pos.mpr hlt
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
    let δ : ℝ := gap / ((Fintype.card V : ℝ) + 1)
    have hδ_pos : 0 < δ := div_pos hgap_pos hcard_pos
    choose q hq_lo hq_hi using fun v : V ↦ exists_rat_btwn (lt_add_of_pos_right (w v) hδ_pos)
    have hq_pos : ∀ v : V, 0 < q v := fun v ↦
      Rat.cast_pos.mp ((hw v).trans_lt (hq_lo v))
    have hq_sum_lt : ∀ p ∈ S, ∑ u ∈ p.1.toFinset, q u < ∑ u ∈ p.2.toFinset, q u := by
      intro p hp
      refine Rat.cast_lt (K := ℝ).mp ?_
      rw [Rat.cast_sum, Rat.cast_sum]
      have hle1 : ∑ u ∈ p.1.toFinset, (q u : ℝ) ≤ ∑ u ∈ p.1.toFinset, (w u + δ) :=
        Finset.sum_le_sum fun u _ ↦ (hq_hi u).le
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle1
      have hcard_lt : (p.1.toFinset.card : ℝ) < (Fintype.card V : ℝ) + 1 := by
        have hle_card : p.1.toFinset.card ≤ Fintype.card V := p.1.toFinset.card_le_univ
        have hle_real : (p.1.toFinset.card : ℝ) ≤ (Fintype.card V : ℝ) :=
          Nat.cast_le.mpr hle_card
        linarith
      have hmul_lt : (p.1.toFinset.card : ℝ) * δ < gap := by
        calc (p.1.toFinset.card : ℝ) * δ
            < ((Fintype.card V : ℝ) + 1) * δ := mul_lt_mul_of_pos_right hcard_lt hδ_pos
          _ = gap := mul_div_cancel₀ gap hcard_pos.ne'
      have hgap_le : gap ≤ ∑ u ∈ p.2.toFinset, w u - ∑ u ∈ p.1.toFinset, w u :=
        Finset.inf'_le _ (Set.mem_toFinset.mpr hp)
      have hle2 : ∑ u ∈ p.2.toFinset, w u ≤ ∑ u ∈ p.2.toFinset, (q u : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ (hq_lo u).le
      linarith
    let D : ℕ := ∏ u : V, (q u).den
    have hD_pos : 0 < D := Finset.prod_pos fun u _ ↦ (q u).den_pos
    have hD_qpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
    let wNat : V → ℕ := fun v ↦ (q v).num.natAbs * ∏ u ∈ Finset.univ.erase v, (q u).den
    have hwNat_cast : ∀ v : V, ((wNat v : ℕ) : ℚ) = (D : ℚ) * q v := by
      intro v
      have hD_split : (q v).den * (∏ u ∈ Finset.univ.erase v, (q u).den) = D :=
        Finset.mul_prod_erase Finset.univ (fun u ↦ (q u).den) (Finset.mem_univ v)
      have hnum_nonneg : 0 ≤ (q v).num := (Rat.num_pos.mpr (hq_pos v)).le
      have hnatAbs : (((q v).num.natAbs : ℕ) : ℚ) = ((q v).num : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nonneg]
      have hden_ne : ((q v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q v).den_nz
      have hq_mul_den : q v * ((q v).den : ℚ) = ((q v).num : ℚ) := by
        calc q v * ((q v).den : ℚ)
            = ((q v).num : ℚ) / ((q v).den : ℚ) * ((q v).den : ℚ) := by rw [(q v).num_div_den]
          _ = ((q v).num : ℚ) := div_mul_cancel₀ _ hden_ne
      calc ((wNat v : ℕ) : ℚ)
          = (((q v).num.natAbs : ℕ) : ℚ) * ((∏ u ∈ Finset.univ.erase v, (q u).den : ℕ) : ℚ) := by
            simp [wNat, Nat.cast_mul]
        _ = ((q v).num : ℚ) * ((∏ u ∈ Finset.univ.erase v, (q u).den : ℕ) : ℚ) := by
            rw [hnatAbs]
        _ = (q v * ((q v).den : ℚ)) * ((∏ u ∈ Finset.univ.erase v, (q u).den : ℕ) : ℚ) := by
            rw [hq_mul_den]
        _ = (((q v).den : ℚ) * ((∏ u ∈ Finset.univ.erase v, (q u).den : ℕ) : ℚ)) * q v := by ring
        _ = (D : ℚ) * q v := by rw [← Nat.cast_mul, hD_split]
    refine ⟨wNat, fun p hp ↦ ?_⟩
    rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum]
    refine Nat.cast_lt (α := ℚ).mp ?_
    rw [Nat.cast_sum, Nat.cast_sum]
    simp_rw [hwNat_cast, ← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left (hq_sum_lt p hp) hD_qpos
  · exact ⟨0, fun p hp ↦ (hS_ne ⟨p, Set.mem_toFinset.mpr hp⟩).elim⟩

/-! ### 4. Natural-valued weighted deciders for regular profiles (Theorem 5) -/

/-- **Theorem 5**: Every regular `k`-profile `P` in a separation universe `U` on a finite ground
type `V` admits a natural-valued vertex-weight function `w : V → ℕ` such that a separation
`(A, B) ∈ U` of order `< k` belongs to `P` if and only if `∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u`. -/
theorem exists_nat_weight_decider_of_isRegularProfile {V : Type*} [Finite V]
    {U P : Set (Set V × Set V)} {k : ℕ} (hU : IsUniverse U) (hP : IsRegularProfile U k P) :
    ∃ w : V → ℕ, ∀ A B : Set V, (A, B) ∈ U → (A ∩ B).encard < k →
      ((A, B) ∈ P ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  obtain ⟨wR, hwR_nonneg, hwR_iff⟩ := exists_real_weight_decider_of_isRegularProfile hU hP
  obtain ⟨w, hw⟩ := exists_nat_weight_of_real_nonneg_strict_ineq hwR_nonneg (S := P)
    fun p hp ↦ (hwR_iff p.1 p.2 (hP.isProfile.mem_universe hp) (hP.isProfile.encard_lt hp)).mp hp
  refine ⟨w, fun A B hAB hord ↦ ⟨fun hmem ↦ hw hmem, fun hlt ↦ ?_⟩⟩
  exact (hP.isProfile.mem_or_swap_mem hAB hord).resolve_right fun hBA ↦ lt_asymm hlt (hw hBA)

/-- `Finset` formulation of Theorem 5 over a finite ground type `[Finite V]` with explicit finite
sums `∑ u ∈ A, w u < ∑ u ∈ B, w u`. -/
theorem exists_nat_weight_decider_finset_of_isRegularProfile {V : Type*} [Finite V]
    {U P : Set (Set V × Set V)} {k : ℕ} (hU : IsUniverse U) (hP : IsRegularProfile U k P) :
    ∃ w : V → ℕ, ∀ A B : Finset V, ((A : Set V), (B : Set V)) ∈ U →
      ((A : Set V) ∩ (B : Set V)).ncard < k →
      (((A : Set V), (B : Set V)) ∈ P ↔ ∑ u ∈ A, w u < ∑ u ∈ B, w u) := by
  obtain ⟨w, hw⟩ := exists_nat_weight_decider_of_isRegularProfile hU hP
  refine ⟨w, fun A B hAB hncard ↦ ?_⟩
  have henc : ((A : Set V) ∩ (B : Set V)).encard < k := by
    rw [← (Set.toFinite ((A : Set V) ∩ (B : Set V))).cast_ncard_eq]
    exact Nat.cast_lt.mpr hncard
  simpa only [finsum_mem_coe_finset] using hw (A : Set V) (B : Set V) hAB henc

/-! ### 5. Natural-valued weighted deciders for graph and hypergraph tangles (Theorem 2) -/

/-- **Theorem 2**: Every `k`-tangle `τ` in a simple graph `G` on a finite vertex type `V` admits a
natural-valued vertex-weight function `w : V → ℕ` such that a separation `(A, B)` of `G` of order
`< k` belongs to `τ` if and only if `∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u`. -/
theorem exists_nat_weight_decider_of_isTangle {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {τ : Set (Set V × Set V)} (hτ : G.IsTangle k τ) :
    ∃ w : V → ℕ, ∀ A B : Set V, G.IsSeparation A B → (A ∩ B).encard < k →
      ((A, B) ∈ τ ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  obtain ⟨w, hw⟩ := exists_nat_weight_decider_of_isRegularProfile
    (PaperLib.SimpleGraph.isUniverse_sepUniverse G)
    (PaperLib.SimpleGraph.IsTangle.isRegularProfile hτ)
  exact ⟨w, fun A B hsep hord ↦ hw A B (PaperLib.SimpleGraph.mem_sepUniverse_iff.mpr hsep) hord⟩

/-- `Finset` formulation of Theorem 2 over a finite vertex type `[Finite V]` with explicit finite
sums `∑ u ∈ A, w u < ∑ u ∈ B, w u`. -/
theorem exists_nat_weight_decider_finset_of_isTangle {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} {τ : Set (Set V × Set V)} (hτ : G.IsTangle k τ) :
    ∃ w : V → ℕ, ∀ A B : Finset V, G.IsSeparation (A : Set V) (B : Set V) →
      ((A : Set V) ∩ (B : Set V)).ncard < k →
      (((A : Set V), (B : Set V)) ∈ τ ↔ ∑ u ∈ A, w u < ∑ u ∈ B, w u) := by
  obtain ⟨w, hw⟩ := exists_nat_weight_decider_finset_of_isRegularProfile
    (PaperLib.SimpleGraph.isUniverse_sepUniverse G)
    (PaperLib.SimpleGraph.IsTangle.isRegularProfile hτ)
  exact ⟨w, fun A B hsep hord ↦ hw A B (PaperLib.SimpleGraph.mem_sepUniverse_iff.mpr hsep) hord⟩

/-- **Hypergraph extension remark after Theorem 2**: Every `k`-tangle `τ` in a hypergraph `H` with
finite vertex set `H.vertexSet` admits a natural-valued vertex-weight function `w : V → ℕ` such
that a separation `(A, B)` of `H` of order `< k` belongs to `τ` if and only if
`∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u`. -/
theorem exists_nat_weight_decider_of_hypergraph_isTangle {V : Type*} {H : Hypergraph V}
    (hfin : H.vertexSet.Finite) {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : PaperLib.Hypergraph.IsTangle H k τ) :
    ∃ w : V → ℕ, ∀ A B : Set V, PaperLib.Hypergraph.IsSeparation H A B → (A ∩ B).encard < k →
      ((A, B) ∈ τ ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  classical
  have : Finite H.vertexSet := hfin.to_subtype
  obtain ⟨w₀, hw₀⟩ := exists_nat_weight_decider_of_isRegularProfile
    (PaperLib.Hypergraph.isUniverse_vertexSepUniverse H)
    hτ.isRegularProfile_vertexSepUniverse
  let w : V → ℕ := fun v ↦ if hv : v ∈ H.vertexSet then w₀ ⟨v, hv⟩ else 0
  have himg {S : Set V} (hS : S ⊆ H.vertexSet) :
      Subtype.val '' (Subtype.val ⁻¹' S : Set H.vertexSet) = S :=
    Set.image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq])
  have hsum_pre {S : Set V} (hS : S ⊆ H.vertexSet) :
      ∑ᶠ u ∈ S, w u = ∑ᶠ x ∈ (Subtype.val ⁻¹' S : Set H.vertexSet), w₀ x := by
    conv_lhs => rw [← himg hS]
    rw [finsum_mem_image Subtype.val_injective.injOn]
    exact finsum_mem_congr rfl fun x _ ↦ by simp [w, x.2]
  refine ⟨w, fun A B hsep hord ↦ ?_⟩
  obtain ⟨hA, hB, -, -⟩ := PaperLib.Hypergraph.isSeparation_iff.mp hsep
  let A' : Set H.vertexSet := Subtype.val ⁻¹' A
  let B' : Set H.vertexSet := Subtype.val ⁻¹' B
  have hAB'_U : (A', B') ∈ PaperLib.Hypergraph.vertexSepUniverse H := by
    rw [PaperLib.Hypergraph.mem_vertexSepUniverse_iff_isSeparation_image]
    dsimp only [A', B']
    rwa [himg hA, himg hB]
  have hord' : (A' ∩ B').encard < k := by
    have hinter_img : Subtype.val '' (A' ∩ B') = A ∩ B := himg (Set.inter_subset_left.trans hA)
    rwa [← Subtype.val_injective.encard_image (A' ∩ B'), hinter_img]
  have hmem_iff : (A', B') ∈ PaperLib.Hypergraph.toVertexSepSet H τ ↔ (A, B) ∈ τ := by
    rw [PaperLib.Hypergraph.mem_toVertexSepSet_iff]
    dsimp only [A', B']
    rw [himg hA, himg hB]
  rw [← hmem_iff, hsum_pre hA, hsum_pre hB]
  exact hw₀ A' B' hAB'_U hord'

/-- Every `k`-tangle `τ` in a hypergraph `H` on a finite ambient vertex type `V` admits a
natural-valued vertex-weight function `w : V → ℕ` deciding `τ` on all separations of `H` of order
`< k`. -/
theorem exists_nat_weight_decider_of_hypergraph_isTangle_of_finite {V : Type*} [Finite V]
    {H : Hypergraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : PaperLib.Hypergraph.IsTangle H k τ) :
    ∃ w : V → ℕ, ∀ A B : Set V, PaperLib.Hypergraph.IsSeparation H A B → (A ∩ B).encard < k →
      ((A, B) ∈ τ ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) :=
  exists_nat_weight_decider_of_hypergraph_isTangle H.vertexSet.toFinite hτ

end Papers.arxiv_1811_06821
