module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Amir Yehudayoff, "An
   isoperimetric inequality for Hamming balls and local expansion in hypercubes",
   arXiv:1807.00626 (v3), https://arxiv.org/abs/1807.00626 (DOI: https://doi.org/10.37236/9860).
   Original paper copyright (c) 2018-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1807_00626.Defs

import Papers.arxiv_1807_00626.QuadraticInterlacing

/-!
# Local Expansion in Hypercubes (`arXiv:1807.00626v3`)

This module formalizes Section 3 and the residual shadow-excess bound used in Section 2 of
Zilin Jiang and Amir Yehudayoff, *An isoperimetric inequality for Hamming balls and local expansion
in hypercubes* (`arXiv:1807.00626v3`, `iso_ball.tex`).

Specifically, for positive integers $r, s \ge 1$ with $n = r + s$ and an $r$-uniform family
$\mathcal{A} \subseteq \mathcal{S}_n(r)$ of density $\alpha = |\mathcal{A}| / \binom{n}{r}$, we
prove the hypercube local expansion theorem:
\[
  |\partial_n \mathcal{A}| \ge \left(\frac{r}{s+1} + \frac{s}{r+1}\right)|\mathcal{A}| +
    \sqrt{\frac{n}{rs}} \alpha(1 - \alpha)\binom{n}{r},
\]
together with its residual shadow-excess formulation separating the lower and upper shadow excesses
$|\partial^-_n \mathcal{A}| - \frac{r}{s+1}|\mathcal{A}|$ and
$|\partial^+_n \mathcal{A}| - \frac{s}{r+1}|\mathcal{A}|$.

The proof proceeds by strong induction on $n$, reducing $s < r$ to $r \le s$ via set
complementation, treating the $r = 1$ base case directly from exact lower and upper shadow counts,
splitting along a heavily occupied coordinate for $2 \le r \le s$ to derive the two boundary
decompositions (Eqs. (13a) and (13b)), and analyzing the resulting quadratic envelopes via
concavity and quadratic root interlacing (Claim 1 and Claim 2 of Section 3).

## Main declarations

* `Papers.arxiv_1807_00626.ncard_vertexBoundary_subsetHypercubeGraph_ge`: local expansion
  vertex-boundary lower bound in `subsetHypercubeGraph n` for uniform families
  `𝒜 ⊆ powersetCard r univ`.
* `Papers.arxiv_1807_00626.card_cubeLowerShadow_add_card_cubeUpperShadow_sub_ge`: residual
  shadow-excess form of local expansion bounding `√(n / (r * s)) * (1 - α) * #𝒜` by the sum of
  the lower and upper normalized-matching excesses.

## Source correspondence

From `iso_ball.tex` (`arXiv:1807.00626v3`):

* Theorem 4 (lines 147–152, Eq. (1)) and Section 3 proof (lines 438–699, including Eqs. (13a)–(13b),
  Claim 1, and Claim 2): `ncard_vertexBoundary_subsetHypercubeGraph_ge`.
* Case 2 residual shadow-excess step in Lemma 7 (lines 327–330):
  `card_cubeLowerShadow_add_card_cubeUpperShadow_sub_ge`.
-/

public section

namespace Papers.arxiv_1807_00626

open Finset
open scoped FinsetFamily

/-! ### Trivial-density boundary cases and symmetry -/

private lemma localExpansion_of_card_zero_or_choose {n r s : ℕ} (hn : n = r + s)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCard r univ)
    (hcard : #𝒜 = 0 ∨ #𝒜 = n.choose r) :
    ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒜 : ℝ) +
        Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) *
          ((#𝒜 : ℝ) / n.choose r) * (1 - (#𝒜 : ℝ) / n.choose r) * (n.choose r : ℝ) ≤
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))).ncard := by
  have hlym := normalized_matching_hypercube hn h𝒜
  have hbd : (((subsetHypercubeGraph n).extBoundarySet
      (𝒜 : Set (Finset (Fin n)))).ncard : ℝ) =
      (#(cubeLowerShadow n r 𝒜) : ℝ) + (#(cubeUpperShadow n r 𝒜) : ℝ) := by
    exact_mod_cast ncard_extBoundarySet_subsetHypercubeGraph_eq_add h𝒜
  have hzero : Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) *
      ((#𝒜 : ℝ) / n.choose r) * (1 - (#𝒜 : ℝ) / n.choose r) * (n.choose r : ℝ) = 0 := by
    rcases hcard with h0 | hc
    · simp [h0]
    · have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
      have hne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      rw [hc, div_self hne]
      ring
  rw [hzero, add_zero, hbd]
  linarith [hlym.1, hlym.2]

private lemma localExpansion_compls {n r s : ℕ} (hn : n = r + s)
    {𝒜 : Finset (Finset (Fin n))}
    (hbound :
      ((s : ℝ) / ((r : ℝ) + 1) + (r : ℝ) / ((s : ℝ) + 1)) * (#(𝒜ᶜˢ) : ℝ) +
          Real.sqrt ((n : ℝ) / ((s : ℝ) * r)) *
            ((#(𝒜ᶜˢ) : ℝ) / n.choose s) * (1 - (#(𝒜ᶜˢ) : ℝ) / n.choose s) *
            (n.choose s : ℝ) ≤
        ((subsetHypercubeGraph n).extBoundarySet
          ((𝒜ᶜˢ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))).ncard) :
    ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒜 : ℝ) +
        Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) *
          ((#𝒜 : ℝ) / n.choose r) * (1 - (#𝒜 : ℝ) / n.choose r) * (n.choose r : ℝ) ≤
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))).ncard := by
  have hcard : #(𝒜ᶜˢ) = #𝒜 := card_compls 𝒜
  have hchoose : n.choose s = n.choose r := (Nat.choose_symm_of_eq_add hn).symm
  have hbd : ((subsetHypercubeGraph n).extBoundarySet
      ((𝒜ᶜˢ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))).ncard =
      ((subsetHypercubeGraph n).extBoundarySet
        (𝒜 : Set (Finset (Fin n)))).ncard :=
    ncard_extBoundarySet_subsetHypercubeGraph_compls 𝒜
  rw [hcard, hchoose, hbd] at hbound
  simpa only [add_comm ((s : ℝ) / ((r : ℝ) + 1)), mul_comm (s : ℝ) (r : ℝ)] using hbound

private lemma compls_subset_powersetCard {n r s : ℕ} (hn : n = r + s)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    𝒜ᶜˢ ⊆ powersetCard s univ := by
  intro X hX
  rw [mem_compls] at hX
  have hXc : #Xᶜ = r := (mem_powersetCard_univ.mp (h𝒜 hX))
  have hsum : #X + #Xᶜ = n := by simp [Fintype.card_fin]
  exact mem_powersetCard_univ.mpr (by omega)

/-! ### Base case `r = 1` -/

private lemma cubeLowerShadow_one_eq_singleton {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ powersetCard 1 univ) (hpos : 0 < #𝒜) :
    cubeLowerShadow n 1 𝒜 = {∅} := by
  rw [cubeLowerShadow_eq_shadow h𝒜]
  ext Y
  simp only [mem_shadow_iff, mem_singleton]
  constructor
  · rintro ⟨X, hXA, x, _, rfl⟩
    have hX1 : #X = 1 := mem_powersetCard_univ.mp (h𝒜 hXA)
    rw [← card_eq_zero, card_erase_of_mem ‹_›, hX1]
  · rintro rfl
    obtain ⟨X, hXA⟩ := card_pos.mp hpos
    have hX1 : #X = 1 := mem_powersetCard_univ.mp (h𝒜 hXA)
    obtain ⟨x, rfl⟩ := card_eq_one.mp hX1
    exact ⟨{x}, hXA, x, mem_singleton_self x, erase_singleton x⟩

private lemma card_cubeUpperShadow_one {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ powersetCard 1 univ) :
    #(cubeUpperShadow n 1 𝒜) = n.choose 2 - (n - #𝒜).choose 2 := by
  let U : Finset (Fin n) := univ.filter fun x ↦ {x} ∈ 𝒜
  have hAU : 𝒜 = U.image singleton := by
    ext X
    simp only [mem_image, mem_filter, mem_univ, true_and, U]
    constructor
    · intro hX
      have hX1 : #X = 1 := mem_powersetCard_univ.mp (h𝒜 hX)
      obtain ⟨x, rfl⟩ := card_eq_one.mp hX1
      exact ⟨x, hX, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  have hcardU : #U = #𝒜 := by
    rw [hAU, card_image_of_injective _ singleton_injective]
  have hup : cubeUpperShadow n 1 𝒜 = powersetCard 2 univ \ powersetCard 2 (univ \ U) := by
    rw [cubeUpperShadow_eq_upShadow h𝒜]
    ext Y
    simp only [mem_upShadow_iff, mem_sdiff, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨X, hXA, y, hy, rfl⟩
      have hX1 : #X = 1 := mem_powersetCard_univ.mp (h𝒜 hXA)
      obtain ⟨x, rfl⟩ := card_eq_one.mp hX1
      refine ⟨by rw [card_insert_of_notMem hy, card_singleton], fun ⟨hsub, _⟩ ↦ ?_⟩
      have hx : x ∈ univ \ U := hsub (mem_insert_of_mem (mem_singleton_self x))
      simp only [mem_sdiff, mem_univ, mem_filter, true_and, U] at hx
      exact hx hXA
    · rintro ⟨hY2, hnot⟩
      have hnsub : ¬ (Y ⊆ univ \ U) := fun hsub ↦ hnot ⟨hsub, hY2⟩
      obtain ⟨x, hxY, hxnot⟩ := not_subset.mp hnsub
      have hxA : {x} ∈ 𝒜 := by
        simpa only [mem_sdiff, mem_univ, mem_filter, true_and, not_not, U] using hxnot
      have her1 : #(Y.erase x) = 1 := by rw [card_erase_of_mem hxY, hY2]
      obtain ⟨y, hy⟩ := card_eq_one.mp her1
      have hyx : y ≠ x := by
        intro hxy
        have hmem : x ∈ Y.erase x := hy ▸ hxy ▸ mem_singleton_self x
        exact (notMem_erase x Y) hmem
      refine ⟨{x}, hxA, y, fun hmem ↦ hyx (mem_singleton.mp hmem), ?_⟩
      ext z
      have hz_er : z ∈ Y.erase x ↔ z = y := by rw [hy, mem_singleton]
      rw [mem_insert, mem_singleton]
      by_cases hzx : z = x
      · subst hzx; simp [hxY]
      · simp only [mem_erase, ne_eq, hzx, not_false_eq_true, true_and] at hz_er
        simp [hzx, hz_er]
  have hsub : powersetCard 2 (univ \ U) ⊆ powersetCard 2 univ := powersetCard_mono (subset_univ _)
  rw [hup, card_sdiff_of_subset hsub, card_powersetCard, card_powersetCard, card_sdiff_of_subset
    (subset_univ U), card_univ, Fintype.card_fin, hcardU]

private lemma choose_two_cast (m : ℕ) : ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  cases m with
  | zero => simp
  | succ k =>
    have hnat : (k + 1).choose 2 * 2 = (k + 1) * k := by
      simpa using Nat.choose_succ_right_eq (k + 1) 1
    have hreal : ((k + 1).choose 2 : ℝ) * 2 = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith

private lemma localExpansion_base_one {n s : ℕ} (hs : 0 < s) (hn : n = 1 + s)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCard 1 univ)
    (hpos : 0 < #𝒜) (hlt : #𝒜 < n) :
    ((1 : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((1 : ℝ) + 1)) * (#𝒜 : ℝ) +
        Real.sqrt ((n : ℝ) / ((1 : ℝ) * s)) *
          ((#𝒜 : ℝ) / n.choose 1) * (1 - (#𝒜 : ℝ) / n.choose 1) * (n.choose 1 : ℝ) ≤
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))).ncard := by
  have hn2 : 2 ≤ n := by omega
  have hbd_nat : ((subsetHypercubeGraph n).extBoundarySet
      (𝒜 : Set (Finset (Fin n)))).ncard = 1 + n.choose 2 - (n - #𝒜).choose 2 := by
    rw [ncard_extBoundarySet_subsetHypercubeGraph_eq_add h𝒜,
      cubeLowerShadow_one_eq_singleton h𝒜 hpos, card_singleton, card_cubeUpperShadow_one h𝒜]
    have hle : (n - #𝒜).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n #𝒜)
    omega
  have hle_sub : (n - #𝒜).choose 2 ≤ 1 + n.choose 2 :=
    (Nat.choose_le_choose 2 (Nat.sub_le n #𝒜)).trans (Nat.le_add_left _ _)
  have hbd : (((subsetHypercubeGraph n).extBoundarySet
      (𝒜 : Set (Finset (Fin n)))).ncard : ℝ) =
      1 + (n.choose 2 : ℝ) - ((n - #𝒜).choose 2 : ℝ) := by
    rw [hbd_nat, Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_one]
  rw [hbd, Nat.choose_one_right]
  set k : ℝ := (#𝒜 : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr hpos
  have hk_lt : k < (n : ℝ) := Nat.cast_lt.mpr hlt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hdiff_id : 1 + (n.choose 2 : ℝ) - ((n - #𝒜).choose 2 : ℝ) -
      ((1 : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((1 : ℝ) + 1)) * k =
      (1 - k / n) * (1 + k * n / 2) := by
    have hns : (n : ℝ) = 1 + (s : ℝ) := by exact_mod_cast hn
    have hsn : (s : ℝ) + 1 = (n : ℝ) := by linarith
    have hs_eq : (s : ℝ) = (n : ℝ) - 1 := by linarith
    have hsub_cast : ((n - #𝒜 : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hlt.le]
    rw [choose_two_cast n, choose_two_cast (n - #𝒜), hsub_cast, hsn, hs_eq]
    clear hns hsn hs_eq hsub_cast hn
    field_simp [hn_ne]
    ring
  have hmain_id : Real.sqrt ((n : ℝ) / ((1 : ℝ) * s)) * (k / n) * (1 - k / n) * n =
      (1 - k / n) * (Real.sqrt ((n : ℝ) / s) * k) := by
    rw [one_mul]
    field_simp
  have hsqrt_le : Real.sqrt ((n : ℝ) / s) * k ≤ 1 + k * n / 2 := by
    have hrhs_nonneg : 0 ≤ 1 + k * n / 2 :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg hk_pos.le hn_pos.le) zero_le_two)
    have hlhs_nonneg : 0 ≤ Real.sqrt ((n : ℝ) / s) * k :=
      mul_nonneg (Real.sqrt_nonneg _) hk_pos.le
    rw [← sq_le_sq₀ hlhs_nonneg hrhs_nonneg, mul_pow,
      Real.sq_sqrt (div_nonneg hn_pos.le hs_pos.le)]
    have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hs_eq : (s : ℝ) = (n : ℝ) - 1 := by
      have : (n : ℝ) = 1 + (s : ℝ) := by exact_mod_cast hn
      linarith
    have hratio : (n : ℝ) / s ≤ 2 := by
      rw [div_le_iff₀ hs_pos, hs_eq]
      linarith
    have hmul : ((n : ℝ) / s) * k ^ 2 ≤ 2 * k ^ 2 :=
      mul_le_mul_of_nonneg_right hratio (sq_nonneg k)
    have hkn : k ^ 2 ≤ k * n := by nlinarith
    have hk2 : k ^ 2 ≤ k ^ 2 * n ^ 2 / 4 := by
      have hn4 : (4 : ℝ) ≤ n ^ 2 := by nlinarith
      nlinarith [sq_nonneg k]
    nlinarith
  have h1m_nonneg : 0 ≤ 1 - k / n := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact hk_lt.le
  have hprod := mul_le_mul_of_nonneg_left hsqrt_le h1m_nonneg
  linarith [hdiff_id, hmain_id, hprod]

/-! ### Coordinate selection, permutation, and slice boundaries (Eqs. (13a), (13b)) -/

private lemma exists_mem_card_filter_mul_ge {m r : ℕ} {𝒜 : Finset (Finset (Fin (m + 1)))}
    (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    ∃ i₀ : Fin (m + 1), #𝒜 * r ≤ #(𝒜.filter fun X ↦ i₀ ∈ X) * (m + 1) := by
  classical
  have hsum : ∑ i : Fin (m + 1), #(𝒜.filter fun X ↦ i ∈ X) = #𝒜 * r := by
    calc
      ∑ i : Fin (m + 1), #(𝒜.filter fun X ↦ i ∈ X)
        = ∑ i : Fin (m + 1), ∑ X ∈ 𝒜, if i ∈ X then 1 else 0 := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [card_filter]
      _ = ∑ X ∈ 𝒜, ∑ i : Fin (m + 1), if i ∈ X then 1 else 0 := sum_comm
      _ = ∑ X ∈ 𝒜, #X := by
          refine sum_congr rfl fun X _ ↦ ?_
          simp
      _ = ∑ _X ∈ 𝒜, r := sum_congr rfl fun X hX ↦ mem_powersetCard_univ.mp (h𝒜 hX)
      _ = #𝒜 * r := by rw [sum_const, smul_eq_mul]
  obtain ⟨i₀, _, hi₀⟩ := exists_max_image (univ : Finset (Fin (m + 1)))
    (fun i ↦ #(𝒜.filter fun X ↦ i ∈ X)) univ_nonempty
  refine ⟨i₀, ?_⟩
  calc
    #𝒜 * r = ∑ i : Fin (m + 1), #(𝒜.filter fun X ↦ i ∈ X) := hsum.symm
    _ ≤ ∑ _i : Fin (m + 1), #(𝒜.filter fun X ↦ i₀ ∈ X) :=
      sum_le_sum fun i hi ↦ hi₀ i hi
    _ = #(𝒜.filter fun X ↦ i₀ ∈ X) * (m + 1) := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma map_perm_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun X : Finset (Fin n) ↦ X.map σ.toEmbedding) := by
  intro X Y hXY
  ext i
  have hmem : σ i ∈ X.map σ.toEmbedding ↔ σ i ∈ Y.map σ.toEmbedding := by
    dsimp only at hXY
    rw [hXY]
  simpa only [mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    using hmem

private lemma perm_image_props {n r : ℕ} (σ : Equiv.Perm (Fin n))
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    let 𝒜' : Finset (Finset (Fin n)) := 𝒜.image fun X ↦ X.map σ.toEmbedding
    𝒜' ⊆ powersetCard r univ ∧ #𝒜' = #𝒜 ∧
      ((subsetHypercubeGraph n).extBoundarySet
        (𝒜' : Set (Finset (Fin n)))).ncard =
        ((subsetHypercubeGraph n).extBoundarySet
          (𝒜 : Set (Finset (Fin n)))).ncard := by
  classical
  intro 𝒜'
  have hsub : 𝒜' ⊆ powersetCard r univ := by
    intro Y hY
    obtain ⟨X, hXA, rfl⟩ := mem_image.mp hY
    rw [mem_powersetCard_univ, card_map]
    exact mem_powersetCard_univ.mp (h𝒜 hXA)
  have hcard : #𝒜' = #𝒜 := card_image_of_injective 𝒜 (map_perm_injective σ)
  have himg : (permIsoSubsetHypercubeGraph σ) '' (𝒜 : Set (Finset (Fin n))) =
      (𝒜' : Set (Finset (Fin n))) := by
    ext Y
    simp only [Set.mem_image, mem_coe, permIsoSubsetHypercubeGraph_apply, 𝒜', mem_image]
  have hbd : ((subsetHypercubeGraph n).extBoundarySet
      (𝒜' : Set (Finset (Fin n)))).ncard =
      ((subsetHypercubeGraph n).extBoundarySet
        (𝒜 : Set (Finset (Fin n)))).ncard := by
    rw [← himg, SimpleGraph.Iso.extBoundarySet_image,
      Set.ncard_image_of_injective _ (permIsoSubsetHypercubeGraph σ).injective]
  exact ⟨hsub, hcard, hbd⟩

private def sliceZero {m : ℕ} (𝒜 : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  univ.filter fun Y ↦ Y.map Fin.castSuccEmb ∈ 𝒜

private def sliceOne {m : ℕ} (𝒜 : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  univ.filter fun Y ↦ insert (Fin.last m) (Y.map Fin.castSuccEmb) ∈ 𝒜

private lemma last_notMem_map_castSuccEmb {m : ℕ} (Y : Finset (Fin m)) :
    Fin.last m ∉ Y.map Fin.castSuccEmb := by
  simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro i _
  exact Fin.ne_of_lt (Fin.castSucc_lt_last i)

private lemma map_castSuccEmb_injective {m : ℕ} :
    Function.Injective (fun Y : Finset (Fin m) ↦ Y.map Fin.castSuccEmb) := by
  intro X Y hXY
  ext i
  have hmem : Fin.castSucc i ∈ X.map Fin.castSuccEmb ↔
      Fin.castSucc i ∈ Y.map Fin.castSuccEmb := by
    dsimp only at hXY
    rw [hXY]
  simpa only [mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right] using hmem

private lemma insert_last_map_castSuccEmb_injective {m : ℕ} :
    Function.Injective (fun Y : Finset (Fin m) ↦ insert (Fin.last m) (Y.map Fin.castSuccEmb)) := by
  intro X Y hXY
  apply map_castSuccEmb_injective
  have h1 := congrArg (fun S : Finset (Fin (m + 1)) ↦ S.erase (Fin.last m)) hXY
  simpa only [erase_insert (last_notMem_map_castSuccEmb X),
    erase_insert (last_notMem_map_castSuccEmb Y)] using h1

private lemma sliceZero_subset {m r : ℕ} {𝒜 : Finset (Finset (Fin (m + 1)))}
    (h𝒜 : 𝒜 ⊆ powersetCard r univ) : sliceZero 𝒜 ⊆ powersetCard r univ := by
  intro Y hY
  rw [sliceZero, mem_filter] at hY
  have hcard := mem_powersetCard_univ.mp (h𝒜 hY.2)
  rw [card_map] at hcard
  exact mem_powersetCard_univ.mpr hcard

private lemma sliceOne_subset {m r : ℕ} (hr : 1 ≤ r) {𝒜 : Finset (Finset (Fin (m + 1)))}
    (h𝒜 : 𝒜 ⊆ powersetCard r univ) : sliceOne 𝒜 ⊆ powersetCard (r - 1) univ := by
  intro Y hY
  rw [sliceOne, mem_filter] at hY
  have hcard := mem_powersetCard_univ.mp (h𝒜 hY.2)
  rw [card_insert_of_notMem (last_notMem_map_castSuccEmb Y), card_map] at hcard
  exact mem_powersetCard_univ.mpr (by omega)

private lemma card_sliceZero_add_card_sliceOne {m : ℕ} (𝒜 : Finset (Finset (Fin (m + 1)))) :
    #(sliceZero 𝒜) + #(sliceOne 𝒜) = #𝒜 ∧
      #(sliceOne 𝒜) = #(𝒜.filter fun X ↦ Fin.last m ∈ X) := by
  classical
  have h0 : (sliceZero 𝒜).image (fun Y ↦ Y.map Fin.castSuccEmb) =
      𝒜.filter fun X ↦ Fin.last m ∉ X := by
    ext X
    simp only [mem_image, sliceZero, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨Y, hYA, rfl⟩
      exact ⟨hYA, last_notMem_map_castSuccEmb Y⟩
    · rintro ⟨hXA, hnot⟩
      have heq : (univ.filter fun i : Fin m ↦ Fin.castSucc i ∈ X).map Fin.castSuccEmb = X := by
        ext z
        cases z using Fin.lastCases with
        | last => simp [hnot]
        | cast i => simp
      exact ⟨univ.filter fun i : Fin m ↦ Fin.castSucc i ∈ X, by rwa [heq], heq⟩
  have h1 : (sliceOne 𝒜).image (fun Y ↦ insert (Fin.last m) (Y.map Fin.castSuccEmb)) =
      𝒜.filter fun X ↦ Fin.last m ∈ X := by
    ext X
    simp only [mem_image, sliceOne, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨Y, hYA, rfl⟩
      exact ⟨hYA, mem_insert_self _ _⟩
    · rintro ⟨hXA, hmem⟩
      have heq : insert (Fin.last m) ((univ.filter fun i : Fin m ↦
            Fin.castSucc i ∈ X).map Fin.castSuccEmb) = X := by
        ext z
        cases z using Fin.lastCases with
        | last => simp [hmem]
        | cast i => simp [Fin.ne_of_lt (Fin.castSucc_lt_last i)]
      exact ⟨univ.filter fun i : Fin m ↦ Fin.castSucc i ∈ X, by rwa [heq], heq⟩
  have hc0 : #(sliceZero 𝒜) = #(𝒜.filter fun X ↦ Fin.last m ∉ X) := by
    rw [← h0, card_image_of_injective _ map_castSuccEmb_injective]
  have hc1 : #(sliceOne 𝒜) = #(𝒜.filter fun X ↦ Fin.last m ∈ X) := by
    rw [← h1, card_image_of_injective _ insert_last_map_castSuccEmb_injective]
  refine ⟨?_, hc1⟩
  rw [hc0, hc1, add_comm]
  exact card_filter_add_card_filter_not _

private lemma adj_map_castSuccEmb {m : ℕ} {Z Y : Finset (Fin m)}
    (hadj : (subsetHypercubeGraph m).Adj Z Y) :
    (subsetHypercubeGraph (m + 1)).Adj
      (Z.map Fin.castSuccEmb) (Y.map Fin.castSuccEmb) := by
  rw [subsetHypercubeGraph_adj_iff] at hadj ⊢
  rcases hadj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · refine Or.inl ⟨Fin.castSucc i, ?_, ?_⟩
    · simpa [Fin.castSuccEmb_apply] using hi
    · rw [map_insert, Fin.castSuccEmb_apply]
  · refine Or.inr ⟨Fin.castSucc i, ?_, ?_⟩
    · simpa [Fin.castSuccEmb_apply] using hi
    · rw [map_erase, Fin.castSuccEmb_apply]

private lemma adj_insert_last_map_castSuccEmb {m : ℕ} {Z Y : Finset (Fin m)}
    (hadj : (subsetHypercubeGraph m).Adj Z Y) :
    (subsetHypercubeGraph (m + 1)).Adj
      (insert (Fin.last m) (Z.map Fin.castSuccEmb))
      (insert (Fin.last m) (Y.map Fin.castSuccEmb)) := by
  rw [subsetHypercubeGraph_adj_iff] at hadj ⊢
  rcases hadj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · refine Or.inl ⟨Fin.castSucc i, ?_, ?_⟩
    · simp only [mem_insert, mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
        not_or]
      exact ⟨Fin.ne_of_lt (Fin.castSucc_lt_last i), hi⟩
    · rw [insert_comm, map_insert, Fin.castSuccEmb_apply]
  · refine Or.inr ⟨Fin.castSucc i, ?_, ?_⟩
    · simp only [mem_insert, mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      exact Or.inr hi
    · have hne : Fin.castSucc i ≠ Fin.last m := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      rw [erase_insert_of_ne hne.symm, map_erase, Fin.castSuccEmb_apply]

private lemma image_vertexBoundary_sliceZero_subset {m : ℕ}
    (𝒜 : Finset (Finset (Fin (m + 1)))) :
    (fun Y : Finset (Fin m) ↦ Y.map Fin.castSuccEmb) ''
        (subsetHypercubeGraph m).extBoundarySet
          (sliceZero 𝒜 : Set (Finset (Fin m))) ⊆
      (subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1)))) := by
  rintro _ ⟨Y, hY, rfl⟩
  rw [SimpleGraph.mem_extBoundarySet_iff] at hY ⊢
  rcases hY with ⟨⟨Z, hZA, hZY⟩, hYnot⟩
  refine ⟨⟨Z.map Fin.castSuccEmb, ?_, adj_map_castSuccEmb hZY⟩, ?_⟩
  · simpa [sliceZero] using hZA
  · simpa [sliceZero] using hYnot

private lemma image_vertexBoundary_sliceOne_subset {m : ℕ}
    (𝒜 : Finset (Finset (Fin (m + 1)))) :
    (fun Y : Finset (Fin m) ↦ insert (Fin.last m) (Y.map Fin.castSuccEmb)) ''
        (subsetHypercubeGraph m).extBoundarySet
          (sliceOne 𝒜 : Set (Finset (Fin m))) ⊆
      (subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1)))) := by
  rintro _ ⟨Y, hY, rfl⟩
  rw [SimpleGraph.mem_extBoundarySet_iff] at hY ⊢
  rcases hY with ⟨⟨Z, hZA, hZY⟩, hYnot⟩
  refine ⟨⟨insert (Fin.last m) (Z.map Fin.castSuccEmb), ?_,
    adj_insert_last_map_castSuccEmb hZY⟩, ?_⟩
  · simpa [sliceOne] using hZA
  · simpa [sliceOne] using hYnot

/-- Decomposing the hypercube vertex boundary across `Fin.last m` into the boundaries of the zero
and one slices. -/
private lemma ncard_vertexBoundary_slice_add_le {m : ℕ}
    (𝒜 : Finset (Finset (Fin (m + 1)))) :
    ((subsetHypercubeGraph m).extBoundarySet
        (sliceZero 𝒜 : Set (Finset (Fin m)))).ncard +
      ((subsetHypercubeGraph m).extBoundarySet
        (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard ≤
      ((subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1))))).ncard := by
  let B₀ : Set (Finset (Fin (m + 1))) :=
    (fun Y : Finset (Fin m) ↦ Y.map Fin.castSuccEmb) ''
      (subsetHypercubeGraph m).extBoundarySet (sliceZero 𝒜 : Set (Finset (Fin m)))
  let B₁ : Set (Finset (Fin (m + 1))) :=
    (fun Y : Finset (Fin m) ↦ insert (Fin.last m) (Y.map Fin.castSuccEmb)) ''
      (subsetHypercubeGraph m).extBoundarySet (sliceOne 𝒜 : Set (Finset (Fin m)))
  have hdisj : Disjoint B₀ B₁ := by
    rw [Set.disjoint_left]
    rintro X ⟨Y₀, _, rfl⟩ ⟨Y₁, _, hEq⟩
    dsimp only at hEq
    have hmem : Fin.last m ∈ Y₀.map Fin.castSuccEmb := hEq ▸ mem_insert_self _ _
    exact (last_notMem_map_castSuccEmb Y₀) hmem
  have hsub : B₀ ∪ B₁ ⊆
      (subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1)))) :=
    Set.union_subset (image_vertexBoundary_sliceZero_subset 𝒜)
      (image_vertexBoundary_sliceOne_subset 𝒜)
  have hc0 : B₀.ncard = ((subsetHypercubeGraph m).extBoundarySet
      (sliceZero 𝒜 : Set (Finset (Fin m)))).ncard :=
    Set.ncard_image_of_injective _ map_castSuccEmb_injective
  have hc1 : B₁.ncard = ((subsetHypercubeGraph m).extBoundarySet
      (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard :=
    Set.ncard_image_of_injective _ insert_last_map_castSuccEmb_injective
  calc
    ((subsetHypercubeGraph m).extBoundarySet
        (sliceZero 𝒜 : Set (Finset (Fin m)))).ncard +
      ((subsetHypercubeGraph m).extBoundarySet
        (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard
      = B₀.ncard + B₁.ncard := by rw [hc0, hc1]
    _ = (B₀ ∪ B₁).ncard := (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
    _ ≤ ((subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1))))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Bounding the hypercube vertex boundary from below via the boundary of `sliceOne 𝒜`, the upper
shadow of `sliceZero 𝒜`, and `sliceOne 𝒜` itself. -/
private lemma ncard_vertexBoundary_slice_add_shadow_le {m r : ℕ} (hr : 1 ≤ r)
    {𝒜 : Finset (Finset (Fin (m + 1)))} (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    ((subsetHypercubeGraph m).extBoundarySet
        (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard +
      #(cubeUpperShadow m r (sliceZero 𝒜)) + #(sliceOne 𝒜) ≤
      ((subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1))))).ncard := by
  let B₁ : Set (Finset (Fin (m + 1))) :=
    (fun Y : Finset (Fin m) ↦ insert (Fin.last m) (Y.map Fin.castSuccEmb)) ''
      (subsetHypercubeGraph m).extBoundarySet (sliceOne 𝒜 : Set (Finset (Fin m)))
  let B₂ : Set (Finset (Fin (m + 1))) :=
    (fun Y : Finset (Fin m) ↦ Y.map Fin.castSuccEmb) ''
      (cubeUpperShadow m r (sliceZero 𝒜) : Set (Finset (Fin m)))
  let B₃ : Set (Finset (Fin (m + 1))) :=
    (fun Y : Finset (Fin m) ↦ Y.map Fin.castSuccEmb) ''
      (sliceOne 𝒜 : Set (Finset (Fin m)))
  have hB₂_sub : B₂ ⊆
      (subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1)))) := by
    refine Set.Subset.trans ?_ (image_vertexBoundary_sliceZero_subset 𝒜)
    refine Set.image_mono fun Y hY ↦ ?_
    exact ((mem_cubeUpperShadow_iff).mp (mem_coe.mp hY)).1
  have hB₃_sub : B₃ ⊆
      (subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1)))) := by
    rintro _ ⟨Y, hY, rfl⟩
    rw [SimpleGraph.mem_extBoundarySet_iff]
    have hYA : insert (Fin.last m) (Y.map Fin.castSuccEmb) ∈ 𝒜 := by
      simpa [sliceOne] using hY
    have hadj : (subsetHypercubeGraph (m + 1)).Adj
        (insert (Fin.last m) (Y.map Fin.castSuccEmb)) (Y.map Fin.castSuccEmb) := by
      rw [subsetHypercubeGraph_adj_iff]
      exact Or.inr ⟨Fin.last m, mem_insert_self _ _, erase_insert (last_notMem_map_castSuccEmb Y)⟩
    have hnot : Y.map Fin.castSuccEmb ∉ 𝒜 := by
      intro hmem
      have hcard_eq : #(Y.map Fin.castSuccEmb) = r := mem_powersetCard_univ.mp (h𝒜 hmem)
      have hcard_one : #Y = r - 1 := mem_powersetCard_univ.mp (sliceOne_subset hr h𝒜 hY)
      rw [card_map] at hcard_eq
      omega
    exact ⟨⟨insert (Fin.last m) (Y.map Fin.castSuccEmb), hYA, hadj⟩, hnot⟩
  have hdisj23 : Disjoint B₂ B₃ := by
    rw [Set.disjoint_left]
    rintro X ⟨Y₂, hY₂, rfl⟩ ⟨Y₃, hY₃, hEq⟩
    have hc2 : #(Y₂.map Fin.castSuccEmb) = r + 1 := by
      rw [card_map]
      exact ((mem_cubeUpperShadow_iff).mp (mem_coe.mp hY₂)).2
    have hc3 : #(Y₃.map Fin.castSuccEmb) = r - 1 := by
      rw [card_map]
      exact mem_powersetCard_univ.mp (sliceOne_subset hr h𝒜 (mem_coe.mp hY₃))
    dsimp only at hEq
    rw [hEq, hc2] at hc3
    omega
  have hdisj1 : Disjoint B₁ (B₂ ∪ B₃) := by
    rw [Set.disjoint_left]
    rintro X ⟨Y₁, _, rfl⟩ (⟨Y₂, _, hEq⟩ | ⟨Y₃, _, hEq⟩)
    · dsimp only at hEq
      exact (last_notMem_map_castSuccEmb Y₂) (hEq ▸ mem_insert_self _ _)
    · dsimp only at hEq
      exact (last_notMem_map_castSuccEmb Y₃) (hEq ▸ mem_insert_self _ _)
  have hsub : B₁ ∪ (B₂ ∪ B₃) ⊆
      (subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1)))) :=
    Set.union_subset (image_vertexBoundary_sliceOne_subset 𝒜) (Set.union_subset hB₂_sub hB₃_sub)
  have hc1 : B₁.ncard = ((subsetHypercubeGraph m).extBoundarySet
      (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard :=
    Set.ncard_image_of_injective _ insert_last_map_castSuccEmb_injective
  have hc2 : B₂.ncard = #(cubeUpperShadow m r (sliceZero 𝒜)) := by
    rw [Set.ncard_image_of_injective _ map_castSuccEmb_injective, Set.ncard_coe_finset]
  have hc3 : B₃.ncard = #(sliceOne 𝒜) := by
    rw [Set.ncard_image_of_injective _ map_castSuccEmb_injective, Set.ncard_coe_finset]
  calc
    ((subsetHypercubeGraph m).extBoundarySet
        (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard +
      #(cubeUpperShadow m r (sliceZero 𝒜)) + #(sliceOne 𝒜)
      = B₁.ncard + (B₂.ncard + B₃.ncard) := by rw [hc1, hc2, hc3, add_assoc]
    _ = B₁.ncard + (B₂ ∪ B₃).ncard := by
      rw [← Set.ncard_union_eq hdisj23 (Set.toFinite _) (Set.toFinite _)]
    _ = (B₁ ∪ (B₂ ∪ B₃)).ncard :=
      (Set.ncard_union_eq hdisj1 (Set.toFinite _) (Set.toFinite _)).symm
    _ ≤ ((subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1))))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-! ### Concavity, quadratic envelopes, Claim 1, and Claim 2 -/

private noncomputable def quadC (r s : ℕ) : ℝ := Real.sqrt ((r + s : ℝ) / (r * s))

private noncomputable def quadC0 (r s : ℕ) : ℝ :=
  Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ)))

private noncomputable def quadC1 (r s : ℕ) : ℝ :=
  Real.sqrt (((r + s - 1 : ℕ) : ℝ) / ((r - 1 : ℕ) * s))

private noncomputable def quadT (r s : ℕ) : ℝ := (s : ℝ) / (r + 1) - (r : ℝ) / (s + 1)

private noncomputable def quadL1 (r s : ℕ) (α x : ℝ) : ℝ :=
  quadT r s * x +
    s * quadC0 r s * (α - (r / (r + s : ℝ)) * x) * (1 - α + (r / (r + s : ℝ)) * x) +
    r * quadC1 r s * (α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x)

private noncomputable def quadL2 (r s : ℕ) (α x : ℝ) : ℝ :=
  (quadT r s + r) * x +
    r * quadC1 r s * (α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x)

private noncomputable def quadL2m (r s : ℕ) (α x : ℝ) : ℝ :=
  (quadT r s + r) * x +
    r * quadC r s * (α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x)

private noncomputable def quadQ (r s : ℕ) (α : ℝ) : ℝ :=
  (r + s : ℝ) * quadC r s * α * (1 - α)

private lemma quadC_pos {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) : 0 < quadC r s := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))

private lemma quadC0_pos {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) : 0 < quadC0 r s := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs1 : (0 : ℝ) < (s - 1 : ℕ) := by exact_mod_cast (by omega : 0 < s - 1)
  have hm : (0 : ℝ) < (r + s - 1 : ℕ) := by exact_mod_cast (by omega : 0 < r + s - 1)
  exact Real.sqrt_pos.mpr (div_pos hm (mul_pos hr0 hs1))

private lemma quadC0_le_quadC1 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) : quadC0 r s ≤ quadC1 r s := by
  apply Real.sqrt_le_sqrt
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hr1 : (0 : ℝ) < (r - 1 : ℕ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hs1 : (0 : ℝ) < (s - 1 : ℕ) := by exact_mod_cast (by omega : 0 < s - 1)
  have hm : (0 : ℝ) ≤ (r + s - 1 : ℕ) := Nat.cast_nonneg _
  refine div_le_div_of_nonneg_left hm (mul_pos hr1 hs0) ?_
  have hnat : (r - 1) * s ≤ r * (s - 1) := by
    zify [show 1 ≤ r by omega, show 1 ≤ s by omega]
    nlinarith [show (r : ℤ) ≤ s by exact_mod_cast hrs]
  exact_mod_cast hnat

private lemma quadC_lt_quadC1 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) : quadC r s < quadC1 r s :=
  (localExpansion_c_lt_c0 hr hrs).trans_le (quadC0_le_quadC1 hr hrs)

private lemma concave_quad_ge {a b d u v x q : ℝ} (ha : a ≤ 0) (hu : u ≤ x) (hx : x ≤ v)
    (huv : u < v) (hqu : q ≤ a * u ^ 2 + b * u + d) (hqv : q ≤ a * v ^ 2 + b * v + d) :
    q ≤ a * x ^ 2 + b * x + d := by
  have h1 : 0 ≤ v - x := sub_nonneg.mpr hx
  have h2 : 0 ≤ x - u := sub_nonneg.mpr hu
  have h3 : 0 < v - u := sub_pos.mpr huv
  have hid : (v - u) * (a * x ^ 2 + b * x + d) =
      (v - x) * (a * u ^ 2 + b * u + d) + (x - u) * (a * v ^ 2 + b * v + d) +
        (-a) * (v - u) * (x - u) * (v - x) := by ring
  have hnonneg : 0 ≤ (-a) * (v - u) * (x - u) * (v - x) := by
    have ha' : 0 ≤ -a := neg_nonneg.mpr ha
    positivity
  have hmul : (v - u) * q ≤ (v - u) * (a * x ^ 2 + b * x + d) := by
    calc
      (v - u) * q = (v - x) * q + (x - u) * q := by ring
      _ ≤ (v - x) * (a * u ^ 2 + b * u + d) + (x - u) * (a * v ^ 2 + b * v + d) := by
        gcongr
      _ ≤ (v - u) * (a * x ^ 2 + b * x + d) := by linarith
  exact le_of_mul_le_mul_left hmul h3

private lemma quadL1_zero_gt_quadQ {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : quadQ r s α < quadL1 r s α 0 := by
  have hc0 : quadC r s < quadC0 r s := localExpansion_c_lt_c0 hr hrs
  have hc1 : quadC r s < quadC1 r s := quadC_lt_quadC1 hr hrs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hα : 0 < α * (1 - α) := mul_pos hα0 (sub_pos.mpr hα1)
  have h1 : (s : ℝ) * quadC r s * (α * (1 - α)) < s * quadC0 r s * (α * (1 - α)) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc0 hs0) hα
  have h2 : (r : ℝ) * quadC r s * (α * (1 - α)) < r * quadC1 r s * (α * (1 - α)) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc1 hr0) hα
  have hL : quadL1 r s α 0 =
      s * quadC0 r s * (α * (1 - α)) + r * quadC1 r s * (α * (1 - α)) := by
    simp only [quadL1]
    ring
  have hQ : quadQ r s α =
      s * quadC r s * (α * (1 - α)) + r * quadC r s * (α * (1 - α)) := by
    simp only [quadQ]
    ring
  linarith

/-- Density upper bound `α < (t + r) / (s * c)` deduced whenever `quadL1 r s α xStar < quadQ r s α`
at `xStar = ((r + s : ℝ) / s) * (1 - α)`. -/
private lemma alpha_lt_of_quadL1_xStar_lt {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α : ℝ}
    (hα1 : α < 1) (hlt : quadL1 r s α (((r + s : ℝ) / s) * (1 - α)) < quadQ r s α) :
    α < (quadT r s + r) / (s * quadC r s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn0 : (0 : ℝ) < (r + s : ℝ) := by positivity
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hfac : 0 < ((r + s : ℝ) / s) * (1 - α) := by positivity
  have hden : 0 < (r + s : ℝ) * quadC0 r s - s * quadC r s :=
    localExpansion_denom_pos hr hrs
  have hid : quadL1 r s α (((r + s : ℝ) / s) * (1 - α)) - quadQ r s α =
      ((r + s : ℝ) / s * (1 - α)) *
        (((r + s : ℝ) * quadC0 r s - s * quadC r s) * α - (r * quadC0 r s - quadT r s)) := by
    simp only [quadL1, quadQ]
    field_simp
    ring
  have hneg : ((r + s : ℝ) * quadC0 r s - s * quadC r s) * α -
      (r * quadC0 r s - quadT r s) < 0 := by
    have hmul : ((r + s : ℝ) / s * (1 - α)) *
        (((r + s : ℝ) * quadC0 r s - s * quadC r s) * α - (r * quadC0 r s - quadT r s)) < 0 := by
      linarith
    exact neg_of_mul_neg_right hmul hfac.le
  have hα_lt : α < (r * quadC0 r s - quadT r s) / ((r + s : ℝ) * quadC0 r s - s * quadC r s) :=
    (lt_div_iff₀ hden).mpr (by linarith)
  exact hα_lt.trans (localExpansion_alpha_const_lt hr hrs)

private lemma quadL2m_le_quadL2 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α x : ℝ}
    (hα0 : 0 < α) (hx0 : 0 ≤ x) (hx1 : x ≤ ((r + s : ℝ) / s) * (1 - α)) :
    quadL2m r s α x ≤ quadL2 r s α x := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn0 : (0 : ℝ) < (r + s : ℝ) := by positivity
  have hαx_pos : 0 ≤ α + (s / (r + s : ℝ)) * x := by positivity
  have hαx_le : α + (s / (r + s : ℝ)) * x ≤ 1 := by
    have hmul : (s / (r + s : ℝ)) * x ≤ (s / (r + s : ℝ)) * (((r + s : ℝ) / s) * (1 - α)) :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    have hsimp : (s / (r + s : ℝ)) * (((r + s : ℝ) / s) * (1 - α)) = 1 - α := by
      field_simp
    linarith
  have hprod : 0 ≤ (α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x) :=
    mul_nonneg hαx_pos (by linarith)
  have hcc1 : quadC r s ≤ quadC1 r s := (quadC_lt_quadC1 hr hrs).le
  have hterm : r * quadC r s * (α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x) ≤
      r * quadC1 r s * (α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x) := by
    calc
      r * quadC r s * (α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x)
        = (r * quadC r s) * ((α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x)) := by
          ring
      _ ≤ (r * quadC1 r s) * ((α + (s / (r + s : ℝ)) * x) *
          (1 - α - (s / (r + s : ℝ)) * x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc1 hr0) hprod
      _ = r * quadC1 r s * (α + (s / (r + s : ℝ)) * x) * (1 - α - (s / (r + s : ℝ)) * x) := by
          ring
  simp only [quadL2m, quadL2]
  linarith

private lemma quadQ_lt_quadL2m_xStar {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α : ℝ}
    (hα1 : α < 1) (hα_lt : α < (quadT r s + r) / (s * quadC r s)) :
    quadQ r s α < quadL2m r s α (((r + s : ℝ) / s) * (1 - α)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hc0 : 0 < quadC r s := quadC_pos hr hrs
  have hsc : 0 < (s : ℝ) * quadC r s := mul_pos hs0 hc0
  have hmul : α * (s * quadC r s) < quadT r s + r := (lt_div_iff₀ hsc).mp hα_lt
  have hL : quadL2m r s α (((r + s : ℝ) / s) * (1 - α)) =
      (quadT r s + r) * (((r + s : ℝ) / s) * (1 - α)) := by
    simp only [quadL2m]
    have hzero : 1 - α - (s / (r + s : ℝ)) * (((r + s : ℝ) / s) * (1 - α)) = 0 := by
      field_simp
      ring
    rw [hzero, mul_zero, add_zero]
  rw [hL, quadQ]
  have h1α : 0 < (r + s : ℝ) / s * (1 - α) := by positivity
  calc
    (r + s : ℝ) * quadC r s * α * (1 - α)
      = (α * (s * quadC r s)) * (((r + s : ℝ) / s) * (1 - α)) := by field_simp
    _ < (quadT r s + r) * (((r + s : ℝ) / s) * (1 - α)) :=
      mul_lt_mul_of_pos_right hmul h1α

private lemma quadL1_concave_on {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α u v x q : ℝ}
    (hu : u ≤ x) (hx : x ≤ v) (huv : u < v) (hqu : q ≤ quadL1 r s α u)
    (hqv : q ≤ quadL1 r s α v) : q ≤ quadL1 r s α x := by
  have hc0 : 0 ≤ quadC0 r s := (quadC0_pos hr hrs).le
  have hc1 : 0 ≤ quadC1 r s := (quadC_lt_quadC1 hr hrs).le.trans_eq' rfl |>.trans'
    (quadC_pos hr hrs).le
  let a : ℝ := -(s * quadC0 r s * r ^ 2 + r * quadC1 r s * s ^ 2) / (r + s : ℝ) ^ 2
  let b : ℝ := quadT r s +
    (s * quadC0 r s * r * (2 * α - 1) + r * quadC1 r s * s * (1 - 2 * α)) / (r + s : ℝ)
  let d : ℝ := (s * quadC0 r s + r * quadC1 r s) * α * (1 - α)
  have hfn : ∀ z, quadL1 r s α z = a * z ^ 2 + b * z + d := fun z ↦ by
    have hn : (r + s : ℝ) ≠ 0 := by exact_mod_cast (by omega : r + s ≠ 0)
    simp only [quadL1, a, b, d]
    field_simp
    ring
  rw [hfn x]
  refine concave_quad_ge ?_ hu hx huv (hfn u ▸ hqu) (hfn v ▸ hqv)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hnum : 0 ≤ s * quadC0 r s * r ^ 2 + r * quadC1 r s * s ^ 2 := by positivity
  dsimp only [a]
  rw [neg_div, neg_nonpos]
  exact div_nonneg hnum (sq_nonneg _)

private lemma linear_add_quad_concave_on {p k c α b u v x q : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hu : u ≤ x) (hx : x ≤ v) (huv : u < v)
    (hqu : q ≤ p * u + k * c * (α + b * u) * (1 - α - b * u))
    (hqv : q ≤ p * v + k * c * (α + b * v) * (1 - α - b * v)) :
    q ≤ p * x + k * c * (α + b * x) * (1 - α - b * x) := by
  let a' : ℝ := -(k * c * b ^ 2)
  let b' : ℝ := p + k * c * b * (1 - 2 * α)
  let d' : ℝ := k * c * α * (1 - α)
  have hfn : ∀ z, p * z + k * c * (α + b * z) * (1 - α - b * z) =
      a' * z ^ 2 + b' * z + d' := fun z ↦ by dsimp only [a', b', d']; ring
  rw [hfn x]
  refine concave_quad_ge ?_ hu hx huv (hfn u ▸ hqu) (hfn v ▸ hqv)
  dsimp only [a']
  nlinarith [mul_nonneg hk hc, sq_nonneg b]

private lemma quadL2_concave_on {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α u v x q : ℝ}
    (hu : u ≤ x) (hx : x ≤ v) (huv : u < v) (hqu : q ≤ quadL2 r s α u)
    (hqv : q ≤ quadL2 r s α v) : q ≤ quadL2 r s α x :=
  linear_add_quad_concave_on (Nat.cast_nonneg r)
    ((quadC_pos hr hrs).le.trans (quadC_lt_quadC1 hr hrs).le) hu hx huv hqu hqv

private lemma quadL2m_concave_on {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α u v x q : ℝ}
    (hu : u ≤ x) (hx : x ≤ v) (huv : u < v) (hqu : q ≤ quadL2m r s α u)
    (hqv : q ≤ quadL2m r s α v) : q ≤ quadL2m r s α x :=
  linear_add_quad_concave_on (Nat.cast_nonneg r) (quadC_pos hr hrs).le hu hx huv hqu hqv

private lemma interlace_cond_of_quad_pos {r s c c₀ t α : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hpoly : 0 < (s / r) * α ^ 2 -
      2 * (s / (2 * r) + (t + r) / (r * c) - 1 / c₀) * α +
      (1 + (t + r) / (s * c) + 1 / c₀) * ((t + r) / (r * c) - 1 / c₀)) :
    let n : ℝ := r + s
    let B₁ : ℝ := (n / r) * (1 - 2 * α) + n ^ 2 / (r * s * c₀)
    let C₁ : ℝ := (n ^ 2 / r ^ 2) * α * (1 - α)
    let B₂ : ℝ := (n / s) * (1 - 2 * α) + n ^ 2 * (t + r) / (r * s ^ 2 * c)
    let C₂ : ℝ := (n ^ 2 / (r * s)) * α * (1 - α)
    ((-C₁) - C₂) ^ 2 + (B₁ - (-B₂)) * (B₁ * C₂ - (-B₂) * (-C₁)) < 0 := by
  intro n B₁ C₁ B₂ C₂
  have hC : C₁ + C₂ = (n ^ 3 / (r ^ 2 * s)) * α * (1 - α) := by
    dsimp only [C₁, C₂, n]
    field_simp
    ring
  have hB : B₁ + B₂ = (n ^ 2 / (r * s)) * (1 - 2 * α + (t + r) / (s * c) + 1 / c₀) := by
    dsimp only [B₁, B₂, n]
    field_simp
    ring
  have hBC : B₂ * C₁ - B₁ * C₂ =
      (n ^ 4 / (r ^ 2 * s ^ 2)) * ((t + r) / (r * c) - 1 / c₀) * α * (1 - α) := by
    dsimp only [B₁, C₁, B₂, C₂, n]
    field_simp
    ring
  have h1 : ((-C₁) - C₂) ^ 2 + (B₁ - (-B₂)) * (B₁ * C₂ - (-B₂) * (-C₁)) =
      (C₁ + C₂) ^ 2 - (B₁ + B₂) * (B₂ * C₁ - B₁ * C₂) := by ring
  have hquad : (1 - 2 * α + (t + r) / (s * c) + 1 / c₀) * ((t + r) / (r * c) - 1 / c₀) -
      (s / r) * α * (1 - α) =
      (s / r) * α ^ 2 - 2 * (s / (2 * r) + (t + r) / (r * c) - 1 / c₀) * α +
        (1 + (t + r) / (s * c) + 1 / c₀) * ((t + r) / (r * c) - 1 / c₀) := by
    field_simp
    ring
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hn_pos : 0 < n := add_pos hr hs
  have hfac_pos : 0 < (n ^ 6 / (r ^ 3 * s ^ 3)) * α * (1 - α) := by positivity
  have hid : ((-C₁) - C₂) ^ 2 + (B₁ - (-B₂)) * (B₁ * C₂ - (-B₂) * (-C₁)) =
      -((n ^ 6 / (r ^ 3 * s ^ 3)) * α * (1 - α)) *
        ((1 - 2 * α + (t + r) / (s * c) + 1 / c₀) * ((t + r) / (r * c) - 1 / c₀) -
          (s / r) * α * (1 - α)) := by
    rw [h1, hC, hB, hBC]
    clear h1 hC hB hBC hquad
    field_simp
    ring
  rw [hid, hquad]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hfac_pos) hpoly

/-- Existence and interlacing `x₂⁻ < x₁⁺` of positive roots with `quadQ r s α ≤ quadL1 r s α x₁⁺`
and `quadQ r s α ≤ quadL2 r s α x₂⁻` when `quadL1 r s α xStar < quadQ r s α` and
`quadL2 r s α 0 < quadQ r s α`. -/
private lemma exists_roots_interlace_of_lt {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hL1x : quadL1 r s α (((r + s : ℝ) / s) * (1 - α)) < quadQ r s α)
    (hL20 : quadL2 r s α 0 < quadQ r s α) :
    ∃ x₁p x₂m : ℝ, 0 < x₁p ∧ x₁p < ((r + s : ℝ) / s) * (1 - α) ∧
      0 < x₂m ∧ x₂m < ((r + s : ℝ) / s) * (1 - α) ∧ x₂m < x₁p ∧
      quadQ r s α ≤ quadL1 r s α x₁p ∧ quadQ r s α ≤ quadL2 r s α x₂m := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn0 : (0 : ℝ) < (r + s : ℝ) := by positivity
  have hc : 0 < quadC r s := quadC_pos hr hrs
  have hc0 : 0 < quadC0 r s := quadC0_pos hr hrs
  have hxStar_pos : 0 < ((r + s : ℝ) / s) * (1 - α) := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    positivity
  let xStar : ℝ := ((r + s : ℝ) / s) * (1 - α)
  let B₁ : ℝ := ((r + s : ℝ) / r) * (1 - 2 * α) + (r + s : ℝ) ^ 2 / (r * s * quadC0 r s)
  let C₁ : ℝ := ((r + s : ℝ) ^ 2 / r ^ 2) * α * (1 - α)
  let B₂ : ℝ := ((r + s : ℝ) / s) * (1 - 2 * α) +
    (r + s : ℝ) ^ 2 * (quadT r s + r) / (r * s ^ 2 * quadC r s)
  let C₂ : ℝ := ((r + s : ℝ) ^ 2 / (r * s)) * α * (1 - α)
  let P₁ : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C B₁ * Polynomial.X + Polynomial.C (-C₁)
  let P₂ : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (-B₂) * Polynomial.X + Polynomial.C C₂
  have hP₁_id : ∀ z : ℝ, P₁.eval z =
      -((r + s : ℝ) ^ 2 / (r ^ 2 * s * quadC0 r s)) * (quadL1 r s α z - quadL2 r s α z) :=
    fun z ↦ by
      simp only [P₁, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, B₁, C₁, quadL1, quadL2]
      field_simp
      ring
  have hP₂_id : ∀ z : ℝ, P₂.eval z =
      -((r + s : ℝ) ^ 2 / (r * s ^ 2 * quadC r s)) * (quadL2m r s α z - quadQ r s α) :=
    fun z ↦ by
      simp only [P₂, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, B₂, C₂, quadL2m, quadQ]
      field_simp
      ring
  have hα_lt : α < (quadT r s + r) / (s * quadC r s) :=
    alpha_lt_of_quadL1_xStar_lt hr hrs hα1 hL1x
  have hL2m_xStar : quadQ r s α < quadL2m r s α xStar :=
    quadQ_lt_quadL2m_xStar hr hrs hα1 hα_lt
  have hL2_xStar : quadQ r s α < quadL2 r s α xStar :=
    hL2m_xStar.trans_le (quadL2m_le_quadL2 hr hrs hα0 hxStar_pos.le le_rfl)
  have hL1_0 : quadQ r s α < quadL1 r s α 0 := quadL1_zero_gt_quadQ hr hrs hα0 hα1
  have hL2m_0 : quadL2m r s α 0 < quadQ r s α :=
    (quadL2m_le_quadL2 hr hrs hα0 le_rfl hxStar_pos.le).trans_lt hL20
  have hP₁_pos : 0 < (r + s : ℝ) ^ 2 / (r ^ 2 * s * quadC0 r s) := by positivity
  have hP₂_pos : 0 < (r + s : ℝ) ^ 2 / (r * s ^ 2 * quadC r s) := by positivity
  have hP₁_0 : P₁.eval 0 < 0 := by rw [hP₁_id]; nlinarith
  have hP₁_x : 0 < P₁.eval xStar := by rw [hP₁_id]; nlinarith
  have hP₂_0 : 0 < P₂.eval 0 := by rw [hP₂_id]; nlinarith
  have hP₂_x : P₂.eval xStar < 0 := by rw [hP₂_id]; nlinarith
  obtain ⟨x₁m, x₁p, hx₁m, hx₁p, hx₁p_x, hr₁m, hr₁p⟩ :=
    exists_roots_monic_quadratic_neg_pos hxStar_pos hP₁_0 hP₁_x
  obtain ⟨x₂m, x₂p, hx₂m, hx₂m_x, hx₂p_x, hr₂m, hr₂p⟩ :=
    exists_roots_monic_quadratic_pos_neg hxStar_pos hP₂_0 hP₂_x
  have hcond : ((-C₁) - C₂) ^ 2 + (B₁ - (-B₂)) * (B₁ * C₂ - (-B₂) * (-C₁)) < 0 := by
    have hdisc := localExpansion_discriminant_lt hr hrs
    let A : ℝ := (s : ℝ) / r
    let B : ℝ := (s : ℝ) / (2 * r) + (quadT r s + r) / (r * quadC r s) - 1 / quadC0 r s
    let D : ℝ := (1 + (quadT r s + r) / (s * quadC r s) + 1 / quadC0 r s) *
      ((quadT r s + r) / (r * quadC r s) - 1 / quadC0 r s)
    have hdisc' : B ^ 2 < A * D := by
      simpa only [A, B, D, quadT, quadC, quadC0, mul_assoc] using hdisc
    have hA_pos : 0 < A := div_pos hs0 hr0
    have hpoly_pos : 0 < A * α ^ 2 - 2 * B * α + D := by
      have hsq : 0 ≤ (A * α - B) ^ 2 := sq_nonneg _
      have hmul : 0 < A * (A * α ^ 2 - 2 * B * α + D) := by nlinarith
      exact pos_of_mul_pos_right hmul hA_pos.le
    exact interlace_cond_of_quad_pos hr0 hs0 hc hc0 hα0 hα1 hpoly_pos
  have hinter : x₂m < x₁p :=
    quadratic_root_interlace (hx₁m.trans hx₁p) hr₁m hr₁p (hx₂m_x.trans hx₂p_x)
      hr₂m hr₂p hcond
  have hL1_eq_L2 : quadL1 r s α x₁p = quadL2 r s α x₁p := by
    have hev := hr₁p; rw [Polynomial.IsRoot.def, hP₁_id] at hev
    linarith [(mul_eq_zero.mp hev).resolve_left (neg_ne_zero.mpr hP₁_pos.ne')]
  have hL2m_eq_Q : quadL2m r s α x₂m = quadQ r s α := by
    have hev := hr₂m; rw [Polynomial.IsRoot.def, hP₂_id] at hev
    linarith [(mul_eq_zero.mp hev).resolve_left (neg_ne_zero.mpr hP₂_pos.ne')]
  have hQ_le_L2m_x1p : quadQ r s α ≤ quadL2m r s α x₁p :=
    quadL2m_concave_on hr hrs hinter.le hx₁p_x.le hx₂m_x hL2m_eq_Q.ge hL2m_xStar.le
  have hQ_le_L1_x1p : quadQ r s α ≤ quadL1 r s α x₁p := by
    rw [hL1_eq_L2]
    exact hQ_le_L2m_x1p.trans (quadL2m_le_quadL2 hr hrs hα0 hx₁p.le hx₁p_x.le)
  have hQ_le_L2_x2m : quadQ r s α ≤ quadL2 r s α x₂m :=
    hL2m_eq_Q.ge.trans (quadL2m_le_quadL2 hr hrs hα0 hx₂m.le hx₂m_x.le)
  exact ⟨x₁p, x₂m, hx₁p, hx₁p_x, hx₂m, hx₂m_x, hinter, hQ_le_L1_x1p, hQ_le_L2_x2m⟩

private lemma localExpansion_quad_max_ge {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ ((r + s : ℝ) / s) * (1 - α)) :
    quadQ r s α ≤ max (quadL1 r s α x) (quadL2 r s α x) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hxStar_pos : 0 < ((r + s : ℝ) / s) * (1 - α) := by positivity
  have hL10 : quadQ r s α ≤ quadL1 r s α 0 := (quadL1_zero_gt_quadQ hr hrs hα0 hα1).le
  by_cases h1 : quadQ r s α ≤ quadL1 r s α (((r + s : ℝ) / s) * (1 - α))
  · exact le_max_of_le_left (quadL1_concave_on hr hrs hx0 hx1 hxStar_pos hL10 h1)
  · push Not at h1
    by_cases h2 : quadQ r s α ≤ quadL2 r s α 0
    · have hα_lt := alpha_lt_of_quadL1_xStar_lt hr hrs hα1 h1
      have hL2xStar : quadQ r s α ≤ quadL2 r s α (((r + s : ℝ) / s) * (1 - α)) :=
        (quadQ_lt_quadL2m_xStar hr hrs hα1 hα_lt).le.trans
          (quadL2m_le_quadL2 hr hrs hα0 hxStar_pos.le le_rfl)
      exact le_max_of_le_right (quadL2_concave_on hr hrs hx0 hx1 hxStar_pos h2 hL2xStar)
    · push Not at h2
      obtain ⟨x₁p, x₂m, hx₁p, hx₁p_x, hx₂m, hx₂m_x, hinter, hQL1, hQL2m⟩ :=
        exists_roots_interlace_of_lt hr hrs hα0 hα1 h1 h2
      have hα_lt := alpha_lt_of_quadL1_xStar_lt hr hrs hα1 h1
      have hL2xStar : quadQ r s α ≤ quadL2 r s α (((r + s : ℝ) / s) * (1 - α)) :=
        (quadQ_lt_quadL2m_xStar hr hrs hα1 hα_lt).le.trans
          (quadL2m_le_quadL2 hr hrs hα0 hxStar_pos.le le_rfl)
      rcases le_or_gt x x₁p with hle | hgt
      · exact le_max_of_le_left (quadL1_concave_on hr hrs hx0 hle hx₁p hL10 hQL1)
      · have hx₂m_le : x₂m ≤ x := (hinter.trans hgt).le
        exact le_max_of_le_right (quadL2_concave_on hr hrs hx₂m_le hx1 hx₂m_x hQL2m hL2xStar)

/-! ### Strong induction step for `2 ≤ r ≤ s` -/

private lemma choose_ratio_pred_and_self {m r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hm : m + 1 = r + s) :
    ((m.choose (r - 1) : ℝ) / (m + 1).choose r = (r : ℝ) / (r + s : ℝ)) ∧
      ((m.choose r : ℝ) / (m + 1).choose r = (s : ℝ) / (r + s : ℝ)) := by
  have h1 : (m + 1) * m.choose (r - 1) = (m + 1).choose r * r := by
    have h := Nat.add_one_mul_choose_eq m (r - 1)
    rwa [Nat.sub_add_cancel hr] at h
  have h2 : m.choose r * (m + 1) = (m + 1).choose r * s := by
    have h := Nat.choose_mul_succ_eq m r
    have hsub : m + 1 - r = s := by omega
    rwa [hsub] at h
  have hpos_ch : 0 < (m + 1).choose r := Nat.choose_pos (by omega)
  have hne_ch : ((m + 1).choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos_ch.ne'
  have hne_rs : (r + s : ℝ) ≠ 0 := by exact_mod_cast (by omega : r + s ≠ 0)
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (r + s : ℝ) := by exact_mod_cast hm
  constructor
  · rw [div_eq_div_iff hne_ch hne_rs, ← hm_cast]
    have h1_cast : ((m + 1 : ℕ) : ℝ) * m.choose (r - 1) = ((m + 1).choose r : ℝ) * r := by
      exact_mod_cast h1
    linarith
  · rw [div_eq_div_iff hne_ch hne_rs, ← hm_cast]
    have h2_cast : (m.choose r : ℝ) * ((m + 1 : ℕ) : ℝ) = ((m + 1).choose r : ℝ) * s := by
      exact_mod_cast h2
    linarith

private lemma ind_step_L1_sum_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (α₀ α₁ : ℝ) :
    let α : ℝ := ((s : ℝ) / (r + s : ℝ)) * α₀ + ((r : ℝ) / (r + s : ℝ)) * α₁
    ((r : ℝ) / s + ((s : ℝ) - 1) / ((r : ℝ) + 1)) * (α₀ * (s / (r + s : ℝ))) +
        quadC0 r s * α₀ * (1 - α₀) * (s / (r + s : ℝ)) +
        ((((r : ℝ) - 1) / ((s : ℝ) + 1) + (s : ℝ) / r) * (α₁ * (r / (r + s : ℝ))) +
          quadC1 r s * α₁ * (1 - α₁) * (r / (r + s : ℝ))) =
      ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * α +
        quadL1 r s α (α₁ - α₀) / (r + s : ℝ) := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hn_ne : (r + s : ℝ) ≠ 0 := by exact_mod_cast (by omega : r + s ≠ 0)
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
  intro α
  simp only [quadL1, quadT, α]
  field_simp
  ring

private lemma ind_step_L2_sum_eq {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (α₀ α₁ : ℝ) :
    let α : ℝ := ((s : ℝ) / (r + s : ℝ)) * α₀ + ((r : ℝ) / (r + s : ℝ)) * α₁
    (((r : ℝ) - 1) / ((s : ℝ) + 1) + (s : ℝ) / r) * (α₁ * (r / (r + s : ℝ))) +
        quadC1 r s * α₁ * (1 - α₁) * (r / (r + s : ℝ)) +
        (((s : ℝ) - 1) / ((r : ℝ) + 1)) * (α₀ * (s / (r + s : ℝ))) +
        α₁ * (r / (r + s : ℝ)) =
      ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * α +
        quadL2 r s α (α₁ - α₀) / (r + s : ℝ) := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hn_ne : (r + s : ℝ) ≠ 0 := by exact_mod_cast (by omega : r + s ≠ 0)
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
  intro α
  simp only [quadL2, quadT, α]
  field_simp
  ring

private lemma ind_step_alpha_bounds {m r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : m + 1 = r + s)
    {𝒜 : Finset (Finset (Fin (m + 1)))} (h𝒜 : 𝒜 ⊆ powersetCard r univ)
    (hpos : 0 < #𝒜) (hlt : #𝒜 < (m + 1).choose r)
    (hpig : #𝒜 * r ≤ #(sliceOne 𝒜) * (m + 1)) :
    let α₀ : ℝ := (#(sliceZero 𝒜) : ℝ) / m.choose r
    let α₁ : ℝ := (#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)
    let α : ℝ := ((s : ℝ) / (r + s : ℝ)) * α₀ + ((r : ℝ) / (r + s : ℝ)) * α₁
    (#𝒜 : ℝ) / (m + 1).choose r = α ∧ 0 < α ∧ α < 1 ∧ 0 ≤ α₁ - α₀ ∧
      α₁ - α₀ ≤ ((r + s : ℝ) / s) * (1 - α) := by
  have h𝒜₁ : sliceOne 𝒜 ⊆ powersetCard (r - 1) univ := sliceOne_subset hr h𝒜
  have hcard_sum : #(sliceZero 𝒜) + #(sliceOne 𝒜) = #𝒜 :=
    (card_sliceZero_add_card_sliceOne 𝒜).1
  have hch_pos_r : (0 : ℝ) < (m + 1).choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch0_pos : (0 : ℝ) < m.choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch1_pos : (0 : ℝ) < m.choose (r - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  obtain ⟨hrat1, hrat0⟩ := choose_ratio_pred_and_self hr hs hm
  intro α₀ α₁ α
  have hα_val : (#𝒜 : ℝ) / (m + 1).choose r = α := by
    have hsum_r : (#(sliceZero 𝒜) : ℝ) + (#(sliceOne 𝒜) : ℝ) = (#𝒜 : ℝ) := by
      exact_mod_cast hcard_sum
    have hA0 : (#(sliceZero 𝒜) : ℝ) / ((m + 1).choose r : ℝ) = α₀ * ((s : ℝ) / (r + s : ℝ)) := by
      dsimp only [α₀]; rw [← hrat0, div_mul_div_cancel₀ hch0_pos.ne']
    have hA1 : (#(sliceOne 𝒜) : ℝ) / ((m + 1).choose r : ℝ) = α₁ * ((r : ℝ) / (r + s : ℝ)) := by
      dsimp only [α₁]; rw [← hrat1, div_mul_div_cancel₀ hch1_pos.ne']
    calc
      (#𝒜 : ℝ) / ((m + 1).choose r : ℝ)
        = (#(sliceZero 𝒜) : ℝ) / ((m + 1).choose r : ℝ) +
            (#(sliceOne 𝒜) : ℝ) / ((m + 1).choose r : ℝ) := by rw [← hsum_r, add_div]
      _ = α := by rw [hA0, hA1]; dsimp only [α]; ring
  have hα0_pos : 0 < α := hα_val ▸ div_pos (Nat.cast_pos.mpr hpos) hch_pos_r
  have hα1_lt : α < 1 := hα_val ▸ (div_lt_one hch_pos_r).mpr (Nat.cast_lt.mpr hlt)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn_pos : (0 : ℝ) < r + s := by positivity
  have hα_le_α₁ : α ≤ α₁ := by
    have hpig_r : (#𝒜 : ℝ) * r ≤ (#(sliceOne 𝒜) : ℝ) * (r + s : ℝ) := by
      rw [← show ((m + 1 : ℕ) : ℝ) = r + s by exact_mod_cast hm]
      exact_mod_cast hpig
    have hmul : α * ((m + 1).choose r : ℝ) * r ≤
        α₁ * (m.choose (r - 1) : ℝ) * (r + s : ℝ) := by
      rw [← hα_val, div_mul_cancel₀ _ hch_pos_r.ne',
        show α₁ * (m.choose (r - 1) : ℝ) = (#(sliceOne 𝒜) : ℝ) from
          div_mul_cancel₀ _ hch1_pos.ne']
      exact hpig_r
    have hdiv := div_le_div_of_nonneg_right hmul hch_pos_r.le
    have h1 : α * r ≤ α₁ * r := by
      calc
        α * r = α * ((m + 1).choose r : ℝ) * r / ((m + 1).choose r : ℝ) := by
            rw [mul_right_comm, mul_div_cancel_right₀ _ hch_pos_r.ne']
        _ ≤ α₁ * (m.choose (r - 1) : ℝ) * (r + s : ℝ) / ((m + 1).choose r : ℝ) := hdiv
        _ = α₁ * ((m.choose (r - 1) : ℝ) / ((m + 1).choose r : ℝ)) * (r + s : ℝ) := by ring
        _ = α₁ * r := by rw [hrat1]; field_simp
    exact le_of_mul_le_mul_right h1 hr_pos
  have hx0 : 0 ≤ α₁ - α₀ := by
    have hn_ne : (r + s : ℝ) ≠ 0 := hn_pos.ne'
    have hdiff : (s / (r + s : ℝ)) * (α - α₀) = (r / (r + s : ℝ)) * (α₁ - α) := by
      dsimp only [α]; field_simp; ring
    have hnonneg : 0 ≤ (s / (r + s : ℝ)) * (α - α₀) := by
      rw [hdiff]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hα_le_α₁)
    have hα₀_le : α₀ ≤ α := by
      linarith [nonneg_of_mul_nonneg_right hnonneg (div_pos hs_pos hn_pos)]
    linarith
  have hx1 : α₁ - α₀ ≤ ((r + s : ℝ) / s) * (1 - α) := by
    have hα₁_le : α₁ ≤ 1 := by
      rw [div_le_one hch1_pos]
      have hle : #(sliceOne 𝒜) ≤ #(powersetCard (r - 1) (univ : Finset (Fin m))) :=
        card_le_card h𝒜₁
      rw [card_powersetCard, card_univ, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hα_s : α + (s / (r + s : ℝ)) * (α₁ - α₀) = α₁ := by
      dsimp only [α]; field_simp; ring
    have hle : (s / (r + s : ℝ)) * (α₁ - α₀) ≤ 1 - α := by linarith
    calc
      α₁ - α₀ = ((r + s : ℝ) / s) * ((s / (r + s : ℝ)) * (α₁ - α₀)) := by field_simp
      _ ≤ ((r + s : ℝ) / s) * (1 - α) := mul_le_mul_of_nonneg_left hle (by positivity)
  exact ⟨hα_val, hα0_pos, hα1_lt, hx0, hx1⟩

private lemma ind_step_sliceZero_bound {m r s : ℕ} (hs : 1 ≤ s) (hm : m + 1 = r + s)
    (hrat0 : (m.choose r : ℝ) / (m + 1).choose r = (s : ℝ) / (r + s : ℝ))
    {𝒜 : Finset (Finset (Fin (m + 1)))}
    (ih₀ : ((r : ℝ) / ((s - 1 : ℕ) + 1) + ((s - 1 : ℕ) : ℝ) / ((r : ℝ) + 1)) *
          (#(sliceZero 𝒜) : ℝ) +
        Real.sqrt ((m : ℝ) / ((r : ℝ) * (s - 1 : ℕ))) *
          ((#(sliceZero 𝒜) : ℝ) / m.choose r) * (1 - (#(sliceZero 𝒜) : ℝ) / m.choose r) *
          (m.choose r : ℝ) ≤
      ((subsetHypercubeGraph m).extBoundarySet
        (sliceZero 𝒜 : Set (Finset (Fin m)))).ncard) :
    let α₀ : ℝ := (#(sliceZero 𝒜) : ℝ) / m.choose r
    ((r : ℝ) / s + ((s : ℝ) - 1) / ((r : ℝ) + 1)) * (α₀ * (s / (r + s : ℝ))) +
        quadC0 r s * α₀ * (1 - α₀) * (s / (r + s : ℝ)) ≤
      (((subsetHypercubeGraph m).extBoundarySet
        (sliceZero 𝒜 : Set (Finset (Fin m)))).ncard : ℝ) / ((m + 1).choose r : ℝ) := by
  have hch_pos_r : (0 : ℝ) < (m + 1).choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch0_pos : (0 : ℝ) < m.choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm_real : (m : ℝ) = ((r + s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m = r + s - 1)
  have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  intro α₀
  have hdiv := div_le_div_of_nonneg_right ih₀ hch_pos_r.le
  have hterm1 : (#(sliceZero 𝒜) : ℝ) / (m + 1).choose r = α₀ * (s / (r + s : ℝ)) := by
    dsimp only [α₀]; rw [← hrat0, div_mul_div_cancel₀ hch0_pos.ne']
  have hs1_eq : ((s - 1 : ℕ) : ℝ) + 1 = s := by rw [hs_sub]; ring
  have hsqrt0 : Real.sqrt ((m : ℝ) / ((r : ℝ) * (s - 1 : ℕ))) = quadC0 r s := by
    rw [hm_real]; rfl
  have hid : (((r : ℝ) / ((s - 1 : ℕ) + 1) + ((s - 1 : ℕ) : ℝ) / ((r : ℝ) + 1)) *
        (#(sliceZero 𝒜) : ℝ) +
      Real.sqrt ((m : ℝ) / ((r : ℝ) * (s - 1 : ℕ))) *
        ((#(sliceZero 𝒜) : ℝ) / m.choose r) * (1 - (#(sliceZero 𝒜) : ℝ) / m.choose r) *
        (m.choose r : ℝ)) / ((m + 1).choose r : ℝ) =
      ((r : ℝ) / s + ((s : ℝ) - 1) / ((r : ℝ) + 1)) * (α₀ * (s / (r + s : ℝ))) +
        quadC0 r s * α₀ * (1 - α₀) * (s / (r + s : ℝ)) := by
    rw [add_div, mul_div_assoc _ (#(sliceZero 𝒜) : ℝ), hterm1, hsqrt0, hs1_eq, hs_sub]
    change _ + quadC0 r s * α₀ * (1 - α₀) * (m.choose r : ℝ) / (m + 1).choose r = _
    rw [mul_div_assoc _ (m.choose r : ℝ), hrat0]
  exact hid ▸ hdiv

private lemma ind_step_sliceOne_bound {m r s : ℕ} (hr : 1 ≤ r) (hm : m + 1 = r + s)
    (hrat1 : (m.choose (r - 1) : ℝ) / (m + 1).choose r = (r : ℝ) / (r + s : ℝ))
    {𝒜 : Finset (Finset (Fin (m + 1)))}
    (ih₁ : (((r - 1 : ℕ) : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r - 1 : ℕ) + 1)) *
          (#(sliceOne 𝒜) : ℝ) +
        Real.sqrt ((m : ℝ) / (((r - 1 : ℕ) : ℝ) * s)) *
          ((#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)) *
          (1 - (#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)) * (m.choose (r - 1) : ℝ) ≤
      ((subsetHypercubeGraph m).extBoundarySet
        (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard) :
    let α₁ : ℝ := (#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)
    (((r : ℝ) - 1) / ((s : ℝ) + 1) + (s : ℝ) / r) * (α₁ * (r / (r + s : ℝ))) +
        quadC1 r s * α₁ * (1 - α₁) * (r / (r + s : ℝ)) ≤
      (((subsetHypercubeGraph m).extBoundarySet
        (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard : ℝ) / ((m + 1).choose r : ℝ) := by
  have hch_pos_r : (0 : ℝ) < (m + 1).choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch1_pos : (0 : ℝ) < m.choose (r - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm_real : (m : ℝ) = ((r + s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m = r + s - 1)
  have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  intro α₁
  have hdiv := div_le_div_of_nonneg_right ih₁ hch_pos_r.le
  have hterm1 : (#(sliceOne 𝒜) : ℝ) / (m + 1).choose r = α₁ * (r / (r + s : ℝ)) := by
    dsimp only [α₁]; rw [← hrat1, div_mul_div_cancel₀ hch1_pos.ne']
  have hr1_eq : ((r - 1 : ℕ) : ℝ) + 1 = r := by rw [hr_sub]; ring
  have hsqrt1 : Real.sqrt ((m : ℝ) / (((r - 1 : ℕ) : ℝ) * s)) = quadC1 r s := by
    rw [hm_real]; rfl
  have hid : ((((r - 1 : ℕ) : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r - 1 : ℕ) + 1)) *
        (#(sliceOne 𝒜) : ℝ) +
      Real.sqrt ((m : ℝ) / (((r - 1 : ℕ) : ℝ) * s)) *
        ((#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)) *
        (1 - (#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)) * (m.choose (r - 1) : ℝ)) /
        ((m + 1).choose r : ℝ) =
      (((r : ℝ) - 1) / ((s : ℝ) + 1) + (s : ℝ) / r) * (α₁ * (r / (r + s : ℝ))) +
        quadC1 r s * α₁ * (1 - α₁) * (r / (r + s : ℝ)) := by
    rw [add_div, mul_div_assoc _ (#(sliceOne 𝒜) : ℝ), hterm1, hsqrt1, hr1_eq, hr_sub]
    change _ + quadC1 r s * α₁ * (1 - α₁) * (m.choose (r - 1) : ℝ) / (m + 1).choose r = _
    rw [mul_div_assoc _ (m.choose (r - 1) : ℝ), hrat1]
  exact hid ▸ hdiv

private lemma localExpansion_ind_step {m r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (hm : m + 1 = r + s)
    {𝒜 : Finset (Finset (Fin (m + 1)))} (h𝒜 : 𝒜 ⊆ powersetCard r univ)
    (hpos : 0 < #𝒜) (hlt : #𝒜 < (m + 1).choose r)
    (ih₀ : ((r : ℝ) / ((s - 1 : ℕ) + 1) + ((s - 1 : ℕ) : ℝ) / ((r : ℝ) + 1)) *
          (#(sliceZero 𝒜) : ℝ) +
        Real.sqrt ((m : ℝ) / ((r : ℝ) * (s - 1 : ℕ))) *
          ((#(sliceZero 𝒜) : ℝ) / m.choose r) * (1 - (#(sliceZero 𝒜) : ℝ) / m.choose r) *
          (m.choose r : ℝ) ≤
      ((subsetHypercubeGraph m).extBoundarySet
        (sliceZero 𝒜 : Set (Finset (Fin m)))).ncard)
    (ih₁ : (((r - 1 : ℕ) : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r - 1 : ℕ) + 1)) *
          (#(sliceOne 𝒜) : ℝ) +
        Real.sqrt ((m : ℝ) / (((r - 1 : ℕ) : ℝ) * s)) *
          ((#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)) *
          (1 - (#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)) * (m.choose (r - 1) : ℝ) ≤
      ((subsetHypercubeGraph m).extBoundarySet
        (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard)
    (hpig : #𝒜 * r ≤ #(sliceOne 𝒜) * (m + 1)) :
    ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒜 : ℝ) +
        Real.sqrt (((m + 1 : ℕ) : ℝ) / ((r : ℝ) * s)) *
          ((#𝒜 : ℝ) / (m + 1).choose r) * (1 - (#𝒜 : ℝ) / (m + 1).choose r) *
          ((m + 1).choose r : ℝ) ≤
      ((subsetHypercubeGraph (m + 1)).extBoundarySet
        (𝒜 : Set (Finset (Fin (m + 1))))).ncard := by
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have h𝒜₀ : sliceZero 𝒜 ⊆ powersetCard r univ := sliceZero_subset h𝒜
  have hlym₀ := (normalized_matching_hypercube (by omega : m = r + (s - 1)) h𝒜₀).2
  have hch_pos_r : (0 : ℝ) < (m + 1).choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch0_pos : (0 : ℝ) < m.choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch1_pos : (0 : ℝ) < m.choose (r - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  obtain ⟨hrat1, hrat0⟩ := choose_ratio_pred_and_self hr1 hs1 hm
  let α₀ : ℝ := (#(sliceZero 𝒜) : ℝ) / m.choose r
  let α₁ : ℝ := (#(sliceOne 𝒜) : ℝ) / m.choose (r - 1)
  let α : ℝ := ((s : ℝ) / (r + s : ℝ)) * α₀ + ((r : ℝ) / (r + s : ℝ)) * α₁
  let x : ℝ := α₁ - α₀
  obtain ⟨hα_val, hα0_pos, hα1_lt, hx0, hx1⟩ :=
    ind_step_alpha_bounds hr1 hs1 hm h𝒜 hpos hlt hpig
  have hn_pos : (0 : ℝ) < r + s := by exact_mod_cast (by omega : 0 < r + s)
  have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
  let bd₀ : ℝ := ((subsetHypercubeGraph m).extBoundarySet
      (sliceZero 𝒜 : Set (Finset (Fin m)))).ncard
  let bd₁ : ℝ := ((subsetHypercubeGraph m).extBoundarySet
      (sliceOne 𝒜 : Set (Finset (Fin m)))).ncard
  let bd : ℝ := ((subsetHypercubeGraph (m + 1)).extBoundarySet
      (𝒜 : Set (Finset (Fin (m + 1))))).ncard
  have hb1 : bd₀ / (m + 1).choose r + bd₁ / (m + 1).choose r ≤ bd / (m + 1).choose r := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hch_pos_r.le
    dsimp only [bd₀, bd₁, bd]
    exact_mod_cast ncard_vertexBoundary_slice_add_le 𝒜
  have hb2 : bd₁ / (m + 1).choose r + #(cubeUpperShadow m r (sliceZero 𝒜)) / (m + 1).choose r +
      #(sliceOne 𝒜) / (m + 1).choose r ≤ bd / (m + 1).choose r := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hch_pos_r.le
    dsimp only [bd₁, bd]
    exact_mod_cast ncard_vertexBoundary_slice_add_shadow_le hr1 h𝒜
  have hind0 : ((r : ℝ) / s + ((s : ℝ) - 1) / ((r : ℝ) + 1)) * (α₀ * (s / (r + s : ℝ))) +
      quadC0 r s * α₀ * (1 - α₀) * (s / (r + s : ℝ)) ≤ bd₀ / (m + 1).choose r :=
    ind_step_sliceZero_bound hs1 hm hrat0 ih₀
  have hind1 : (((r : ℝ) - 1) / ((s : ℝ) + 1) + (s : ℝ) / r) * (α₁ * (r / (r + s : ℝ))) +
      quadC1 r s * α₁ * (1 - α₁) * (r / (r + s : ℝ)) ≤ bd₁ / (m + 1).choose r :=
    ind_step_sliceOne_bound hr1 hm hrat1 ih₁
  have hL1_div : ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * α +
      quadL1 r s α x / (r + s : ℝ) ≤ bd / (m + 1).choose r := by
    have hsum := ind_step_L1_sum_eq hr1 hs1 α₀ α₁
    change _ = ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * α +
      quadL1 r s α x / (r + s : ℝ) at hsum
    linarith
  have hL2_div : ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * α +
      quadL2 r s α x / (r + s : ℝ) ≤ bd / (m + 1).choose r := by
    have hlym_div : (((s : ℝ) - 1) / ((r : ℝ) + 1)) * (α₀ * (s / (r + s : ℝ))) ≤
        (#(cubeUpperShadow m r (sliceZero 𝒜)) : ℝ) / (m + 1).choose r := by
      have hdiv := div_le_div_of_nonneg_right hlym₀ hch_pos_r.le
      rw [mul_div_assoc, show (#(sliceZero 𝒜) : ℝ) / (m + 1).choose r =
          α₀ * (s / (r + s : ℝ)) by
          dsimp only [α₀]; rw [← hrat0, div_mul_div_cancel₀ hch0_pos.ne'], hs_sub] at hdiv
      exact hdiv
    have hA1_div : (#(sliceOne 𝒜) : ℝ) / (m + 1).choose r = α₁ * (r / (r + s : ℝ)) := by
      dsimp only [α₁]; rw [← hrat1, div_mul_div_cancel₀ hch1_pos.ne']
    have hsum := ind_step_L2_sum_eq hr1 hs1 α₀ α₁
    change _ = ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * α +
      quadL2 r s α x / (r + s : ℝ) at hsum
    linarith
  have hmax := localExpansion_quad_max_ge hr hrs hα0_pos hα1_lt hx0 hx1
  have hcomb : ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * α +
      quadQ r s α / (r + s : ℝ) ≤ bd / (m + 1).choose r := by
    rcases le_max_iff.mp hmax with hle1 | hle2
    · have hq : quadQ r s α / (r + s : ℝ) ≤ quadL1 r s α x / (r + s : ℝ) :=
        div_le_div_of_nonneg_right hle1 hn_pos.le
      linarith
    · have hq : quadQ r s α / (r + s : ℝ) ≤ quadL2 r s α x / (r + s : ℝ) :=
        div_le_div_of_nonneg_right hle2 hn_pos.le
      linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb hch_pos_r.le
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (r + s : ℝ) := by exact_mod_cast hm
  have h_alpha_eq : (#𝒜 : ℝ) / (m + 1).choose r = α := hα_val
  have h_alpha_ch : α * ((m + 1).choose r : ℝ) = (#𝒜 : ℝ) := by
    rw [← h_alpha_eq, div_mul_cancel₀ _ hch_pos_r.ne']
  have hlhs : (((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * α +
      quadQ r s α / (r + s : ℝ)) * ((m + 1).choose r : ℝ) =
      ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒜 : ℝ) +
        Real.sqrt (((m + 1 : ℕ) : ℝ) / ((r : ℝ) * s)) *
          ((#𝒜 : ℝ) / (m + 1).choose r) * (1 - (#𝒜 : ℝ) / (m + 1).choose r) *
          ((m + 1).choose r : ℝ) := by
    rw [add_mul, mul_assoc _ α, h_alpha_ch]
    congr 1
    rw [hm_cast, h_alpha_eq]
    simp only [quadQ, quadC]
    calc
      (r + s : ℝ) * Real.sqrt ((r + s : ℝ) / (r * s)) * α * (1 - α) / (r + s : ℝ) *
          ((m + 1).choose r : ℝ)
        = ((r + s : ℝ) * (Real.sqrt ((r + s : ℝ) / (r * s)) * α * (1 - α)) / (r + s : ℝ)) *
            ((m + 1).choose r : ℝ) := by ring
      _ = Real.sqrt ((r + s : ℝ) / (r * s)) * α * (1 - α) * ((m + 1).choose r : ℝ) := by
          rw [mul_div_cancel_left₀ _ hn_pos.ne']
  have hrhs : bd / ((m + 1).choose r : ℝ) * ((m + 1).choose r : ℝ) = bd :=
    div_mul_cancel₀ _ hch_pos_r.ne'
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma localExpansion_strong_ind :
    ∀ n r s : ℕ, 0 < r → 0 < s → n = r + s →
      ∀ 𝒜 : Finset (Finset (Fin n)), 𝒜 ⊆ powersetCard r univ →
        ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒜 : ℝ) +
        Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) *
            ((#𝒜 : ℝ) / n.choose r) * (1 - (#𝒜 : ℝ) / n.choose r) * (n.choose r : ℝ) ≤
          ((subsetHypercubeGraph n).extBoundarySet
            (𝒜 : Set (Finset (Fin n)))).ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hle_case : ∀ r s : ℕ, 0 < r → 0 < s → n = r + s → r ≤ s →
        ∀ 𝒜 : Finset (Finset (Fin n)), 𝒜 ⊆ powersetCard r univ →
          ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒜 : ℝ) +
              Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) *
                ((#𝒜 : ℝ) / n.choose r) * (1 - (#𝒜 : ℝ) / n.choose r) * (n.choose r : ℝ) ≤
            ((subsetHypercubeGraph n).extBoundarySet
              (𝒜 : Set (Finset (Fin n)))).ncard := by
      intro r s hr hs hn hrs 𝒜 h𝒜
      by_cases h0 : #𝒜 = 0
      · exact localExpansion_of_card_zero_or_choose hn h𝒜 (Or.inl h0)
      · have hpos : 0 < #𝒜 := Nat.pos_of_ne_zero h0
        have hle_ch : #𝒜 ≤ n.choose r := by
          simpa [card_powersetCard, card_univ, Fintype.card_fin] using card_le_card h𝒜
        by_cases hfull : #𝒜 = n.choose r
        · exact localExpansion_of_card_zero_or_choose hn h𝒜 (Or.inr hfull)
        · have hlt : #𝒜 < n.choose r := lt_of_le_of_ne hle_ch hfull
          rcases Nat.lt_or_ge r 2 with hr1 | hr2
          · have hr_eq : r = 1 := by omega
            subst hr_eq
            rw [Nat.choose_one_right] at hlt
            simpa only [Nat.cast_one] using localExpansion_base_one hs hn h𝒜 hpos hlt
          · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            subst hm
            obtain ⟨i₀, hi₀⟩ := exists_mem_card_filter_mul_ge h𝒜
            let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ (Fin.last m)
            let 𝒜' : Finset (Finset (Fin (m + 1))) := 𝒜.image fun X ↦ X.map σ.toEmbedding
            obtain ⟨h𝒜'sub, h𝒜'card, h𝒜'bd⟩ := perm_image_props σ h𝒜
            have hfilter_eq : #(𝒜'.filter fun X ↦ Fin.last m ∈ X) =
                #(𝒜.filter fun X ↦ i₀ ∈ X) := by
              classical
              symm
              refine card_bij (fun X _ ↦ X.map σ.toEmbedding) ?_ ?_ ?_
              · intro X hX
                rw [mem_filter] at hX ⊢
                refine ⟨mem_image_of_mem _ hX.1, ?_⟩
                rw [mem_map]
                exact ⟨i₀, hX.2, by simp [σ]⟩
              · exact fun X _ Y _ hXY ↦ map_perm_injective σ hXY
              · intro Y hY
                rw [mem_filter] at hY
                obtain ⟨X, hXA, rfl⟩ := mem_image.mp hY.1
                have hmem : i₀ ∈ X := by
                  obtain ⟨z, hz, hσz⟩ := mem_map.mp hY.2
                  have hσ : σ z = σ i₀ := by simpa [σ] using hσz
                  exact (σ.injective hσ) ▸ hz
                exact ⟨X, mem_filter.mpr ⟨hXA, hmem⟩, rfl⟩
            have hpig : #𝒜' * r ≤ #(sliceOne 𝒜') * (m + 1) := by
              rw [(card_sliceZero_add_card_sliceOne 𝒜').2, hfilter_eq, h𝒜'card]
              exact hi₀
            have ih₀ := ih m (Nat.lt_succ_self m) r (s - 1) (by omega) (by omega) (by omega)
              (sliceZero 𝒜') (sliceZero_subset h𝒜'sub)
            have ih₁ := ih m (Nat.lt_succ_self m) (r - 1) s (by omega) hs (by omega)
              (sliceOne 𝒜') (sliceOne_subset (by omega) h𝒜'sub)
            have hstep := localExpansion_ind_step hr2 hrs (by omega : m + 1 = r + s) h𝒜'sub
              (h𝒜'card ▸ hpos) (h𝒜'card ▸ hlt) ih₀ ih₁ hpig
            rwa [h𝒜'card, h𝒜'bd] at hstep
    intro r s hr hs hn 𝒜 h𝒜
    rcases le_or_gt r s with hrs | hsr
    · exact hle_case r s hr hs hn hrs 𝒜 h𝒜
    · exact localExpansion_compls hn
        (hle_case s r hs hr (by omega) hsr.le (𝒜ᶜˢ) (compls_subset_powersetCard hn h𝒜))

/-! ### Main theorems -/

/-- **Local expansion in hypercubes**: for positive integers `r, s` with `n = r + s` and every
`r`-uniform family `𝒜 ⊆ powersetCard r univ`, letting `α = #𝒜 / n.choose r`, the vertex boundary
of `𝒜` in `subsetHypercubeGraph n` has cardinality at least
`(r / (s + 1) + s / (r + 1)) * #𝒜 + √(n / (r * s)) * α * (1 - α) * n.choose r`. -/
theorem ncard_vertexBoundary_subsetHypercubeGraph_ge {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hn : n = r + s)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    ((r : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((r : ℝ) + 1)) * (#𝒜 : ℝ) +
        Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) *
          ((#𝒜 : ℝ) / n.choose r) * (1 - (#𝒜 : ℝ) / n.choose r) * (n.choose r : ℝ) ≤
      ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))).ncard :=
  localExpansion_strong_ind n r s hr hs hn 𝒜 h𝒜

/-- **Residual shadow-excess form of local expansion**: for positive integers `r, s` with
`n = r + s` and every `r`-uniform family `𝒜 ⊆ powersetCard r univ`,
`√(n / (r * s)) * (1 - #𝒜 / n.choose r) * #𝒜` is bounded above by the sum of the lower and
upper shadow excesses `#(cubeLowerShadow n r 𝒜) - (r / (s + 1)) * #𝒜` and
`#(cubeUpperShadow n r 𝒜) - (s / (r + 1)) * #𝒜`. -/
theorem card_cubeLowerShadow_add_card_cubeUpperShadow_sub_ge {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hn : n = r + s)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCard r univ) :
    Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) *
        (1 - (#𝒜 : ℝ) / n.choose r) * (#𝒜 : ℝ) ≤
      (#(cubeLowerShadow n r 𝒜) - ((r : ℝ) / ((s : ℝ) + 1)) * (#𝒜 : ℝ)) +
        (#(cubeUpperShadow n r 𝒜) - ((s : ℝ) / ((r : ℝ) + 1)) * (#𝒜 : ℝ)) := by
  have hmain := ncard_vertexBoundary_subsetHypercubeGraph_ge hr hs hn h𝒜
  have hbd : (((subsetHypercubeGraph n).extBoundarySet
      (𝒜 : Set (Finset (Fin n)))).ncard : ℝ) =
      (#(cubeLowerShadow n r 𝒜) : ℝ) + (#(cubeUpperShadow n r 𝒜) : ℝ) := by
    exact_mod_cast ncard_extBoundarySet_subsetHypercubeGraph_eq_add h𝒜
  have hch_pos : (0 : ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_ne : (n.choose r : ℝ) ≠ 0 := hch_pos.ne'
  have hlhs : Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) *
        ((#𝒜 : ℝ) / n.choose r) * (1 - (#𝒜 : ℝ) / n.choose r) * (n.choose r : ℝ) =
      Real.sqrt ((n : ℝ) / ((r : ℝ) * s)) * (1 - (#𝒜 : ℝ) / n.choose r) * (#𝒜 : ℝ) := by
    field_simp
  linarith [hmain, hbd, hlhs]

end Papers.arxiv_1807_00626
