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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1807_00626.Defs

import Papers.arxiv_1807_00626.BinomialBounds
import Papers.arxiv_1807_00626.LocalExpansion

/-!
# Isoperimetric Inequality for Hamming Balls (`arXiv:1807.00626v3`)

Formalization of Section 1 Theorem 1 and Section 2 Lemma 7 of Zilin Jiang and Amir Yehudayoff,
*An isoperimetric inequality for Hamming balls and local expansion in hypercubes*
(`arXiv:1807.00626v3`, `iso_ball.tex`).

Specifically, for a family $\mathcal{A} \subseteq \mathcal{B}_n(R)$ in the $n$-dimensional Hamming
ball graph $B_n(R)$ (`hammingBallGraph n R`):

1. **Threshold radius `hammingBallThreshold`**: the least radius $r_0 \le R$ such that
   $(R / (2n)) |\mathcal{A}| \le |\mathcal{B}_n(r_0)|$ (defaulting to $0$ when no such $r \le R$
   exists), together with its definitional expansion, upper bound, specification, pred-strictness,
   and uniqueness APIs.
2. **Main technical lower bound (Lemma 7)**: for $n \ge 80$, $R \le n - r_0$, and
   nonempty $\mathcal{A} \subseteq \mathcal{B}_n(R)$, the vertex boundary in $B_n(R)$ satisfies
   \[
     |\partial_{B_n(R)} \mathcal{A}| \ge \frac{2 c \sqrt{r_0}}{5n} \varepsilon |\mathcal{A}|,
   \]
   proved by decomposing $\mathcal{A}$ across layers $\mathcal{A}_r = \mathcal{A} \cap
   \mathcal{S}_n(r)$, treating a large top layer via normalized matching, and splitting the
   remaining regime via a density dichotomy between interlayer variation and interior local
   expansion.
3. **Isoperimetric inequality for Hamming balls (Theorem 1)**: for every
   $\rho \in (0, 1/2)$ there exists $n_0 > 0$ such that for all $n \ge n_0$, $R \le n / 2$, and
   $\mathcal{A} \subseteq \mathcal{B}_n(R)$ with
   $|\mathcal{B}_n(\lfloor \rho n \rfloor)| \le |\mathcal{A}| \le
   |\mathcal{B}_n(R)| - |\mathcal{B}_n(\lfloor \rho n \rfloor)|$,
   \[
     |\partial_{B_n(R)} \mathcal{A}| \ge
       \frac{\rho^{3/2}}{18\sqrt{n}} \min(|\mathcal{A}|, |\mathcal{B}_n(R) \setminus \mathcal{A}|).
   \]

## Main declarations

* `Papers.arxiv_1807_00626.hammingBallThreshold`: least $r_0 \le R$ with $(R / (2n)) |\mathcal{A}|
  \le |\mathcal{B}_n(r_0)|$, with API lemmas `hammingBallThreshold_def`,
  `hammingBallThreshold_le`, `card_powersetCardLe_hammingBallThreshold_ge`,
  `card_powersetCardLe_sub_one_lt_of_pos`, `hammingBallThreshold_le_of_le`,
  `lt_hammingBallThreshold_of_lt`, and `hammingBallThreshold_eq_of`.
* `Papers.arxiv_1807_00626.ncard_vertexBoundary_hammingBallGraph_ge_of_nonempty`: main technical
  vertex-boundary lower bound in `hammingBallGraph n R` for $n \ge 80$ and $R \le n - r_0$.
* `Papers.arxiv_1807_00626.exists_ncard_vertexBoundary_hammingBallGraph_ge`: approximate vertex
  isoperimetric inequality for Hamming balls $B_n(R)$ with $R \le n / 2$.

## Source correspondence

From `iso_ball.tex` (`arXiv:1807.00626v3`):

- Lemma 7 (lines 185–344, including Claim 1, Claim 2, Case 1, and Case 2):
  `hammingBallThreshold`, `ncard_vertexBoundary_hammingBallGraph_ge_of_nonempty`.
- Theorem 1 (lines 78–87, proof lines 346–418):
  `exists_ncard_vertexBoundary_hammingBallGraph_ge`.
-/

public section

namespace Papers.arxiv_1807_00626

open Finset SimpleGraph

/-! ### 1. Hamming ball threshold radius and API -/

section Threshold

/-- The threshold radius `r₀ ≤ R` defined as the least `r ≤ R` such that
`((R : ℝ) / (2 * n)) * #𝒜 ≤ #(Finset.powersetCardLe r Finset.univ)`, defaulting to `0` if no
such `r ≤ R` exists. -/
@[expose] noncomputable def hammingBallThreshold (n R : ℕ) (𝒜 : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact if h : ∃ r ≤ R, ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      #(Finset.powersetCardLe r (Finset.univ : Finset (Fin n)))
    then Nat.find h else 0

/-- Definitional expansion of `hammingBallThreshold`. -/
theorem hammingBallThreshold_def (n R : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    hammingBallThreshold n R 𝒜 = by
      classical
      exact if h : ∃ r ≤ R, ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
          #(Finset.powersetCardLe r (Finset.univ : Finset (Fin n)))
        then Nat.find h else 0 := rfl

private lemma exists_hammingBallThreshold {n R : ℕ} (hRn : R ≤ 2 * n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ) :
    ∃ r ≤ R, ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      #(Finset.powersetCardLe r (Finset.univ : Finset (Fin n))) := by
  refine ⟨R, le_rfl, ?_⟩
  have hcard : (#𝒜 : ℝ) ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) := by
    exact_mod_cast Finset.card_le_card h𝒜
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hR0 : R = 0 := by omega
    subst hR0
    simp
  · have hratio : (R : ℝ) / (2 * n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hRn
    calc
      ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤ 1 * (#𝒜 : ℝ) :=
        mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
      _ = (#𝒜 : ℝ) := one_mul _
      _ ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) := hcard

/-- `hammingBallThreshold n R 𝒜` is always at most `R`. -/
theorem hammingBallThreshold_le (n R : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    hammingBallThreshold n R 𝒜 ≤ R := by
  classical
  rw [hammingBallThreshold_def]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.zero_le R

/-- Specification lower bound for `hammingBallThreshold`: when `R ≤ 2 * n` and
`𝒜 ⊆ Finset.powersetCardLe R Finset.univ`, the ball of radius `hammingBallThreshold n R 𝒜` has size
at least `((R : ℝ) / (2 * n)) * #𝒜`. -/
theorem card_powersetCardLe_hammingBallThreshold_ge {n R : ℕ} (hRn : R ≤ 2 * n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ) :
    ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      #(Finset.powersetCardLe (hammingBallThreshold n R 𝒜) (Finset.univ : Finset (Fin n))) := by
  classical
  have hex := exists_hammingBallThreshold hRn h𝒜
  rw [hammingBallThreshold_def, dite_eq_left hex]
  exact (Nat.find_spec hex).2

/-- Minimality at `r₀ - 1`: whenever `1 ≤ hammingBallThreshold n R 𝒜`, the Hamming ball of radius
`hammingBallThreshold n R 𝒜 - 1` has size strictly less than `((R : ℝ) / (2 * n)) * #𝒜`. -/
theorem card_powersetCardLe_sub_one_lt_of_pos {n R : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hr₀ : 1 ≤ hammingBallThreshold n R 𝒜) :
    (#(Finset.powersetCardLe (hammingBallThreshold n R 𝒜 - 1)
        (Finset.univ : Finset (Fin n))) : ℝ) <
      ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) := by
  classical
  by_cases hex : ∃ r ≤ R, ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      #(Finset.powersetCardLe r (Finset.univ : Finset (Fin n)))
  · rw [hammingBallThreshold_def, dite_eq_left hex] at hr₀ ⊢
    have hspec := Nat.find_spec hex
    have hlt : Nat.find hex - 1 < Nat.find hex := Nat.sub_lt hr₀ Nat.one_pos
    have hmin := Nat.find_min hex hlt
    push Not at hmin
    exact hmin (Nat.le_trans (Nat.sub_le _ _) hspec.1)
  · rw [hammingBallThreshold_def, dite_eq_right hex] at hr₀
    omega

/-- Upper bound for `hammingBallThreshold`: any `r ≤ R` meeting the threshold bound is
an upper bound on `hammingBallThreshold n R 𝒜`. -/
theorem hammingBallThreshold_le_of_le {n R r : ℕ} (hr : r ≤ R)
    {𝒜 : Finset (Finset (Fin n))}
    (hge : ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      #(Finset.powersetCardLe r (Finset.univ : Finset (Fin n)))) :
    hammingBallThreshold n R 𝒜 ≤ r := by
  classical
  have hex : ∃ k ≤ R, ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      #(Finset.powersetCardLe k (Finset.univ : Finset (Fin n))) := ⟨r, hr, hge⟩
  rw [hammingBallThreshold_def, dite_eq_left hex]
  exact Nat.find_min' hex ⟨hr, hge⟩

/-- Strict lower bound for `hammingBallThreshold`: when `R ≤ 2 * n` and
`𝒜 ⊆ Finset.powersetCardLe R Finset.univ`, any radius `m` whose Hamming ball is strictly smaller
than `((R : ℝ) / (2 * n)) * #𝒜` lies strictly below `hammingBallThreshold n R 𝒜`. -/
theorem lt_hammingBallThreshold_of_lt {n R m : ℕ} (hRn : R ≤ 2 * n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ)
    (hlt : (#(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) : ℝ) <
      ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ)) :
    m < hammingBallThreshold n R 𝒜 := by
  by_contra hle
  push Not at hle
  have hmono : (#(Finset.powersetCardLe (hammingBallThreshold n R 𝒜)
      (Finset.univ : Finset (Fin n))) : ℝ) ≤
      #(Finset.powersetCardLe m (Finset.univ : Finset (Fin n))) := by
    exact_mod_cast Finset.card_le_card (Finset.powersetCardLe_mono_left hle Finset.univ)
  have hge := card_powersetCardLe_hammingBallThreshold_ge hRn h𝒜
  linarith

/-- Uniqueness characterization of `hammingBallThreshold`: `r₀` equals
`hammingBallThreshold n R 𝒜` whenever `r₀ ≤ R`,
`((R : ℝ) / (2 * n)) * #𝒜 ≤ #(powersetCardLe r₀ univ)`, and every strictly smaller `r < r₀`
fails that bound. -/
theorem hammingBallThreshold_eq_of {n R r₀ : ℕ} (hr₀ : r₀ ≤ R)
    {𝒜 : Finset (Finset (Fin n))}
    (hge : ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      #(Finset.powersetCardLe r₀ (Finset.univ : Finset (Fin n))))
    (hlt : ∀ r < r₀,
      (#(Finset.powersetCardLe r (Finset.univ : Finset (Fin n))) : ℝ) <
        ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ)) :
    hammingBallThreshold n R 𝒜 = r₀ := by
  classical
  have hex : ∃ r ≤ R, ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      #(Finset.powersetCardLe r (Finset.univ : Finset (Fin n))) := ⟨r₀, hr₀, hge⟩
  rw [hammingBallThreshold_def, dite_eq_left hex, Nat.find_eq_iff]
  exact ⟨⟨hr₀, hge⟩, fun r hr ⟨_, hle⟩ ↦ not_lt.mpr hle (hlt r hr)⟩

end Threshold

/-! ### 2. Main technical vertex-boundary lower bound (Lemma 7) -/

section MainBound

private lemma choose_le_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hstep : n.choose k ≤ n.choose (k + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
      rw [Nat.choose_succ_right_eq n k]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (ih (by omega)).trans hstep

private lemma choose_le_of_le_sub {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n - a) :
    n.choose a ≤ n.choose b := by
  rcases le_or_gt b (n / 2) with hb | hb
  · exact choose_le_of_le_half hab hb
  · have hnb : n - b ≤ n / 2 := by omega
    have hanb : a ≤ n - b := by omega
    have hsymm : n.choose b = n.choose (n - b) := (Nat.choose_symm (by omega)).symm
    rw [hsymm]
    exact choose_le_of_le_half hanb hnb

private lemma natCast_sub_le_cast_sub (u v : ℕ) :
    (u : ℝ) - (v : ℝ) ≤ ((u - v : ℕ) : ℝ) := by
  rcases le_total v u with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
    exact_mod_cast h

private lemma sum_Ico_abs_sub_le {a b r' r : ℕ} (hr'a : a ≤ r') (hr'b : r' ≤ b)
    (hra : a ≤ r) (hrb : r ≤ b) (f : ℕ → ℝ) :
    |f r' - f r| ≤ ∑ k ∈ Finset.Ico a b, |f k - f (k + 1)| := by
  have hordered : ∀ u v : ℕ, u ≤ v → |f u - f v| ≤ ∑ k ∈ Finset.Ico u v, |f k - f (k + 1)| := by
    intro u v huv
    induction v, huv using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      calc
        |f u - f (k + 1)| = |(f u - f k) + (f k - f (k + 1))| := by ring_nf
        _ ≤ |f u - f k| + |f k - f (k + 1)| := abs_add_le _ _
        _ ≤ (∑ i ∈ Finset.Ico u k, |f i - f (i + 1)|) + |f k - f (k + 1)| :=
            add_le_add ih le_rfl
  have hnonneg : ∀ k ∈ Finset.Ico a b, 0 ≤ |f k - f (k + 1)| := fun _ _ ↦ abs_nonneg _
  rcases le_total r' r with h | h
  · exact (hordered r' r h).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hr'a hrb)
        fun k hk _ ↦ hnonneg k hk)
  · rw [abs_sub_comm]
    exact (hordered r r' h).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hra hr'b)
        fun k hk _ ↦ hnonneg k hk)

private def layerSlice {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (r : ℕ) :
    Finset (Finset (Fin n)) :=
  𝒜 ∩ Finset.powersetCard r Finset.univ

private noncomputable def layerBoundaryCard (n : ℕ) (𝒜 : Finset (Finset (Fin n))) (r : ℕ) : ℕ :=
  ((subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) ∩
    (Finset.powersetCard r (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n)))).ncard

private lemma layerSlice_subset_left {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (r : ℕ) :
    layerSlice 𝒜 r ⊆ 𝒜 :=
  Finset.inter_subset_left

private lemma layerSlice_subset_powersetCard {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (r : ℕ) :
    layerSlice 𝒜 r ⊆ Finset.powersetCard r Finset.univ :=
  Finset.inter_subset_right

private lemma card_eq_sum_layerSlice {n R : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ) :
    #𝒜 = ∑ r ∈ Finset.range (R + 1), #(layerSlice 𝒜 r) := by
  classical
  have hunion : 𝒜 = (Finset.range (R + 1)).biUnion (layerSlice 𝒜) := by
    ext X
    simp only [Finset.mem_biUnion, Finset.mem_range, layerSlice, Finset.mem_inter,
      Finset.mem_powersetCard_univ]
    constructor
    · intro hX
      have hle := (Finset.mem_powersetCardLe.mp (h𝒜 hX)).2
      exact ⟨#X, Nat.lt_succ_of_le hle, hX, rfl⟩
    · rintro ⟨r, _, hX, _⟩
      exact hX
  have hdisj : (Finset.range (R + 1) : Set ℕ).PairwiseDisjoint (layerSlice 𝒜) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun X hi hj ↦ ?_
    simp only [layerSlice, Finset.mem_inter, Finset.mem_powersetCard_univ] at hi hj
    exact hij (hi.2.symm.trans hj.2)
  conv_lhs => rw [hunion]
  exact Finset.card_biUnion hdisj

private lemma card_cubeLowerShadow_layerSlice_sub_le {n : ℕ} (r : ℕ)
    (𝒜 : Finset (Finset (Fin n))) :
    (#(cubeLowerShadow n (r + 1) (layerSlice 𝒜 (r + 1))) : ℝ) -
        (#(layerSlice 𝒜 r) : ℝ) ≤
      (layerBoundaryCard n 𝒜 r : ℝ) := by
  have hnat := card_cubeLowerShadow_sub_le_ncard_extBoundarySet_inter
    r (layerSlice_subset_left 𝒜 (r + 1))
  have hcast : ((#(cubeLowerShadow n (r + 1) (layerSlice 𝒜 (r + 1))) -
      #(layerSlice 𝒜 r) : ℕ) : ℝ) ≤ (layerBoundaryCard n 𝒜 r : ℝ) := by
    exact_mod_cast hnat
  exact (natCast_sub_le_cast_sub _ _).trans hcast

private lemma card_cubeUpperShadow_layerSlice_sub_le {n : ℕ} (r : ℕ)
    (𝒜 : Finset (Finset (Fin n))) :
    (#(cubeUpperShadow n r (layerSlice 𝒜 r)) : ℝ) -
        (#(layerSlice 𝒜 (r + 1)) : ℝ) ≤
      (layerBoundaryCard n 𝒜 (r + 1) : ℝ) := by
  have hnat := card_cubeUpperShadow_sub_le_ncard_extBoundarySet_inter
    r (layerSlice_subset_left 𝒜 r)
  have hcast : ((#(cubeUpperShadow n r (layerSlice 𝒜 r)) -
      #(layerSlice 𝒜 (r + 1)) : ℕ) : ℝ) ≤ (layerBoundaryCard n 𝒜 (r + 1) : ℝ) := by
    exact_mod_cast hnat
  exact (natCast_sub_le_cast_sub _ _).trans hcast

private lemma large_n_claim_aux {n : ℕ} (hn : 80 ≤ n) :
    Real.sqrt (2 * (n : ℝ)) ≤ 0.3 * (n : ℝ) - 9.7 := by
  have hn80 : (80 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

private lemma mainBound_large_top_layer {n R r₀ : ℕ} {c : ℝ}
    (hRn : R ≤ n) (hR1 : 1 ≤ R) (hn80 : 80 ≤ n) (h2r0 : 2 * r₀ ≤ n) (hc_le : c ≤ 1)
    {𝒜 : Finset (Finset (Fin n))}
    (htop : (1 - 1.94 * ((R : ℝ) / (2 * n))) * (#𝒜 : ℝ) ≤ #(layerSlice 𝒜 R)) :
    ((2 * c * Real.sqrt r₀) / (5 * n)) * ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
  set ε : ℝ := (R : ℝ) / (2 * n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsub_pos : (0 : ℝ) < ((n - R : ℕ) : ℝ) + 1 := by positivity
  have hlym := (normalized_matching_hypercube (by omega : n = R + (n - R))
    (layerSlice_subset_powersetCard 𝒜 R)).1
  have hlow := card_cubeLowerShadow_layerSlice_sub_le (R - 1) 𝒜
  rw [show R - 1 + 1 = R by omega] at hlow
  have hdisj : Disjoint (layerSlice 𝒜 (R - 1)) (layerSlice 𝒜 R) := by
    refine Finset.disjoint_left.mpr fun X h1 h2 ↦ ?_
    simp only [layerSlice, Finset.mem_inter, Finset.mem_powersetCard_univ] at h1 h2
    omega
  have hsub_union : layerSlice 𝒜 (R - 1) ∪ layerSlice 𝒜 R ⊆ 𝒜 :=
    Finset.union_subset (layerSlice_subset_left 𝒜 (R - 1)) (layerSlice_subset_left 𝒜 R)
  have hcard_pair : (#(layerSlice 𝒜 (R - 1)) : ℝ) + (#(layerSlice 𝒜 R) : ℝ) ≤ (#𝒜 : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj ▸ Finset.card_le_card hsub_union)
  have hb_step1 : ((R : ℝ) / (((n - R : ℕ) : ℝ) + 1) + 1) * (#(layerSlice 𝒜 R) : ℝ) -
      (#𝒜 : ℝ) ≤ (layerBoundaryCard n 𝒜 (R - 1) : ℝ) := by
    linarith
  have hsub_cast : ((n - R : ℕ) : ℝ) + 1 = (n : ℝ) - R + 1 := by
    rw [Nat.cast_sub hRn]
  have hcoeff_sum : (R : ℝ) / (((n - R : ℕ) : ℝ) + 1) + 1 =
      ((n : ℝ) + 1) / ((n : ℝ) - R + 1) := by
    rw [hsub_cast]
    have hden_ne : (n : ℝ) - R + 1 ≠ 0 := by linarith [show (R : ℝ) ≤ n by exact_mod_cast hRn]
    field_simp
    ring
  have hcoeff_nonneg : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) - R + 1) := by
    have hden_pos : 0 < (n : ℝ) - R + 1 := by
      linarith [show (R : ℝ) ≤ n by exact_mod_cast hRn]
    positivity
  have hb_step2 : (((n : ℝ) + 1) / ((n : ℝ) - R + 1) * (1 - 1.94 * ε) - 1) * (#𝒜 : ℝ) ≤
      (layerBoundaryCard n 𝒜 (R - 1) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htop hcoeff_nonneg
    rw [hcoeff_sum] at hb_step1
    rw [← mul_assoc] at hmul
    rw [sub_mul, one_mul]
    linarith
  have hcoeff_id : ((n : ℝ) + 1) / ((n : ℝ) - R + 1) * (1 - 1.94 * ε) - 1 =
      (0.06 * (n : ℝ) - 1.94) / ((n : ℝ) - R + 1) * ε := by
    have hden_ne : (n : ℝ) - R + 1 ≠ 0 := by linarith [show (R : ℝ) ≤ n by exact_mod_cast hRn]
    have hR_eq : (R : ℝ) = 2 * (n : ℝ) * ε := by dsimp [ε]; field_simp
    calc
      ((n : ℝ) + 1) / ((n : ℝ) - R + 1) * (1 - 1.94 * ε) - 1
        = (((n : ℝ) + 1) * (1 - 1.94 * ε) - ((n : ℝ) - R + 1)) / ((n : ℝ) - R + 1) := by
          rw [div_mul_eq_mul_div, div_sub_one hden_ne]
      _ = ((0.06 * (n : ℝ) - 1.94) * ε) / ((n : ℝ) - R + 1) := by
          congr 1; rw [hR_eq]; ring
      _ = (0.06 * (n : ℝ) - 1.94) / ((n : ℝ) - R + 1) * ε := (div_mul_eq_mul_div _ _ _).symm
  have hnum_pos : 0 ≤ 0.06 * (n : ℝ) - 1.94 := by
    have hn80_r : (80 : ℝ) ≤ n := by exact_mod_cast hn80
    linarith
  have hden_le : (n : ℝ) - R + 1 ≤ n := by
    have hR1_r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith
  have hden_pos : 0 < (n : ℝ) - R + 1 := by
    linarith [show (R : ℝ) ≤ n by exact_mod_cast hRn]
  have hfrac_ge : (0.06 * (n : ℝ) - 1.94) / n ≤ (0.06 * (n : ℝ) - 1.94) / ((n : ℝ) - R + 1) :=
    div_le_div_of_nonneg_left hnum_pos hden_pos hden_le
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) / (5 * n) ≤ (0.06 * (n : ℝ) - 1.94) / n := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have haux := large_n_claim_aux hn80
    nlinarith [hn_pos]
  have h2r0_le : 2 * Real.sqrt r₀ ≤ Real.sqrt (2 * (n : ℝ)) := by
    have h4 : (4 : ℝ) * (r₀ : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : 4 * r₀ ≤ 2 * n)
    calc
      2 * Real.sqrt r₀ = Real.sqrt (4 * (r₀ : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt h4
  have hc_mul : 2 * c * Real.sqrt r₀ ≤ 2 * Real.sqrt r₀ := by
    nlinarith [Real.sqrt_nonneg r₀]
  have hcoeff_fin : ((2 * c * Real.sqrt r₀) / (5 * n)) ≤
      (0.06 * (n : ℝ) - 1.94) / ((n : ℝ) - R + 1) := by
    calc
      (2 * c * Real.sqrt r₀) / (5 * n) ≤ (2 * Real.sqrt r₀) / (5 * n) :=
        div_le_div_of_nonneg_right hc_mul (by positivity)
      _ ≤ Real.sqrt (2 * (n : ℝ)) / (5 * n) :=
        div_le_div_of_nonneg_right h2r0_le (by positivity)
      _ ≤ (0.06 * (n : ℝ) - 1.94) / n := hsqrt_le
      _ ≤ (0.06 * (n : ℝ) - 1.94) / ((n : ℝ) - R + 1) := hfrac_ge
  have hεA_nonneg : 0 ≤ ε * (#𝒜 : ℝ) := by positivity
  have hsingle : ((2 * c * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ) ≤
      (layerBoundaryCard n 𝒜 (R - 1) : ℝ) := by
    calc
      ((2 * c * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ)
        = ((2 * c * Real.sqrt r₀) / (5 * n)) * (ε * (#𝒜 : ℝ)) := by ring
      _ ≤ ((0.06 * (n : ℝ) - 1.94) / ((n : ℝ) - R + 1)) * (ε * (#𝒜 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff_fin hεA_nonneg
      _ = ((0.06 * (n : ℝ) - 1.94) / ((n : ℝ) - R + 1) * ε) * (#𝒜 : ℝ) := by ring
      _ ≤ (layerBoundaryCard n 𝒜 (R - 1) : ℝ) := hcoeff_id ▸ hb_step2
  have hmem : R - 1 ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
  have hsum_ge : (layerBoundaryCard n 𝒜 (R - 1) : ℝ) ≤
      ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) :=
    Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hmem
  exact hsingle.trans hsum_ge

private lemma mainBound_density_dichotomy {n R : ℕ} (hRn : R ≤ n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ)
    (hne : 𝒜.Nonempty) (hr₀_pos : 1 ≤ hammingBallThreshold n R 𝒜) :
    let ε : ℝ := (R : ℝ) / (2 * n)
    let r₀ : ℕ := hammingBallThreshold n R 𝒜
    let c : ℝ := 1 - 1 / ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
      (#𝒜 : ℝ) - ε)
    let α : ℕ → ℝ := fun r ↦ (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ)
    0 < c →
      (4 * c / 7 ≤ ∑ r ∈ Finset.Ico r₀ R, |α r - α (r + 1)|) ∨
        (∀ r ∈ Finset.Ico r₀ R, α r ≤ 1 - 3 * c / 7) := by
  intro ε r₀ c α hc_pos
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hsum_lt, r', hr'mem, hr'gt⟩
  rw [Finset.mem_Ico] at hr'mem
  have hr₀_le_R : r₀ ≤ R := hammingBallThreshold_le n R 𝒜
  have hall_gt : ∀ r ∈ Finset.Icc r₀ R, 1 - c < α r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hdiff : |α r' - α r| ≤ ∑ k ∈ Finset.Ico r₀ R, |α k - α (k + 1)| :=
      sum_Ico_abs_sub_le hr'mem.1 hr'mem.2.le hr.1 hr.2 α
    have hle : α r' - α r ≤ |α r' - α r| := le_abs_self _
    linarith
  have hlayer_gt : ∀ r ∈ Finset.Icc r₀ R, (1 - c) * (n.choose r : ℝ) < (#(layerSlice 𝒜 r) : ℝ) := by
    intro r hr
    have hrmem := Finset.mem_Icc.mp hr
    have hch_pos : (0 : ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos (hrmem.2.trans hRn))
    have h1 := mul_lt_mul_of_pos_right (hall_gt r hr) hch_pos
    have hα : α r * (n.choose r : ℝ) = (#(layerSlice 𝒜 r) : ℝ) := by
      dsimp [α]
      exact div_mul_cancel₀ _ hch_pos.ne'
    rwa [hα] at h1
  have hIcc_ne : (Finset.Icc r₀ R).Nonempty := ⟨r₀, Finset.mem_Icc.mpr ⟨le_rfl, hr₀_le_R⟩⟩
  have hsum_gt : (1 - c) * ∑ r ∈ Finset.Icc r₀ R, (n.choose r : ℝ) <
      ∑ r ∈ Finset.Icc r₀ R, (#(layerSlice 𝒜 r) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hIcc_ne hlayer_gt
  have hsum_slice_le : ∑ r ∈ Finset.Icc r₀ R, (#(layerSlice 𝒜 r) : ℝ) ≤ (#𝒜 : ℝ) := by
    have hA_sum : (#𝒜 : ℝ) = ∑ r ∈ Finset.range (R + 1), (#(layerSlice 𝒜 r) : ℝ) := by
      exact_mod_cast card_eq_sum_layerSlice h𝒜
    rw [hA_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Nat.cast_nonneg _
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr.2)
  have hsum_choose_eq : ∑ r ∈ Finset.Icc r₀ R, (n.choose r : ℝ) =
      (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) -
        (#(Finset.powersetCardLe (r₀ - 1) (Finset.univ : Finset (Fin n))) : ℝ) := by
    have hball_R : (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) =
        ∑ r ∈ Finset.range (R + 1), (n.choose r : ℝ) := by
      rw [Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin]
      push_cast
      rfl
    have hball_pred : (#(Finset.powersetCardLe (r₀ - 1) (Finset.univ : Finset (Fin n))) : ℝ) =
        ∑ r ∈ Finset.range r₀, (n.choose r : ℝ) := by
      rw [Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin,
        show r₀ - 1 + 1 = r₀ by omega]
      push_cast
      rfl
    have hsplit : ∑ r ∈ Finset.range (R + 1), (n.choose r : ℝ) =
        (∑ r ∈ Finset.range r₀, (n.choose r : ℝ)) + ∑ r ∈ Finset.Ico r₀ (R + 1), (n.choose r : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ (by omega : r₀ ≤ R + 1)).symm
    have hIco_eq : Finset.Ico r₀ (R + 1) = Finset.Icc r₀ R := by
      ext k
      simp [Finset.mem_Ico, Finset.mem_Icc]
    rw [hball_R, hball_pred, hsplit, hIco_eq]
    ring
  have hA_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hB_ge : (#𝒜 : ℝ) ≤ (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) := by
    exact_mod_cast Finset.card_le_card h𝒜
  have hR_pos : 1 ≤ R := hr₀_pos.trans hr₀_le_R
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε_le : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (R : ℝ) ≤ n := by exact_mod_cast hRn
    linarith
  have hden_pos : 0 < (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
      (#𝒜 : ℝ) - ε := by
    have h1 : 1 ≤ (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) / (#𝒜 : ℝ) :=
      (one_le_div hA_pos).mpr hB_ge
    linarith
  have h1mc_pos : 0 < 1 - c := by
    dsimp [c]
    have hinv_pos : 0 < 1 / ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
        (#𝒜 : ℝ) - ε) := div_pos one_pos hden_pos
    linarith
  have hpred_lt : (#(Finset.powersetCardLe (r₀ - 1) (Finset.univ : Finset (Fin n))) : ℝ) <
      ε * (#𝒜 : ℝ) := card_powersetCardLe_sub_one_lt_of_pos hr₀_pos
  have hprod_id : (1 - c) *
      ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - ε * (#𝒜 : ℝ)) =
      (#𝒜 : ℝ) := by
    have hsub_ne : (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) / (#𝒜 : ℝ) -
        ε ≠ 0 := hden_pos.ne'
    have h1 : (1 - c) *
        ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) / (#𝒜 : ℝ) - ε) = 1 := by
      dsimp [c]
      rw [sub_sub_cancel, one_div_mul_cancel hsub_ne]
    calc
      (1 - c) * ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - ε * (#𝒜 : ℝ))
        = (1 - c) *
            (((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) / (#𝒜 : ℝ) - ε) *
              (#𝒜 : ℝ)) := by
          congr 1
          rw [sub_mul, div_mul_cancel₀ _ hA_pos.ne']
      _ = (1 - c) *
            ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) / (#𝒜 : ℝ) - ε) *
            (#𝒜 : ℝ) := by
          rw [mul_assoc]
      _ = 1 * (#𝒜 : ℝ) := by rw [h1]
      _ = (#𝒜 : ℝ) := one_mul _
  have hlt_contr : (#𝒜 : ℝ) <
      (1 - c) * ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) -
        (#(Finset.powersetCardLe (r₀ - 1) (Finset.univ : Finset (Fin n))) : ℝ)) := by
    rw [← hprod_id]
    exact mul_lt_mul_of_pos_left (by linarith) h1mc_pos
  rw [hsum_choose_eq] at hsum_gt
  linarith

private lemma mainBound_case_one {n R : ℕ} {c : ℝ} (hRn : R ≤ n) (hn3 : 3 ≤ n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ)
    (hR_sub : R ≤ n - hammingBallThreshold n R 𝒜)
    (hsum : 4 * c / 7 ≤
      ∑ r ∈ Finset.Ico (hammingBallThreshold n R 𝒜) R,
        |(#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ) -
          (#(layerSlice 𝒜 (r + 1)) : ℝ) / (n.choose (r + 1) : ℝ)|) :
    ((2 * c * Real.sqrt (hammingBallThreshold n R 𝒜)) / (5 * n)) *
        ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
  set ε : ℝ := (R : ℝ) / (2 * n)
  set r₀ : ℕ := hammingBallThreshold n R 𝒜
  let α : ℕ → ℝ := fun r ↦ (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ)
  have hr₀_le_R : r₀ ≤ R := hammingBallThreshold_le n R 𝒜
  have h2r₀ : 2 * r₀ ≤ n := by omega
  have hr₀_half : r₀ ≤ n / 2 := by omega
  have hsqrt75 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hchoose_r₀ : ((7 * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ) ≤ (n.choose r₀ : ℝ) := by
    have hdiv_sqrt := card_powersetCardLe_div_sqrt_le_card_powersetCard hn3 hr₀_half
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hdiv_sqrt
    have hball_ge := card_powersetCardLe_hammingBallThreshold_ge (by omega : R ≤ 2 * n) h𝒜
    have hchoose_ge : ε * (#𝒜 : ℝ) / Real.sqrt n ≤ (n.choose r₀ : ℝ) :=
      (div_le_div_of_nonneg_right hball_ge hsqrtn_pos.le).trans hdiv_sqrt
    have hsqrt_rel : (7 * Real.sqrt r₀) / (5 * n) ≤ 1 / Real.sqrt n := by
      have h4r₀ : 2 * (r₀ : ℝ) ≤ n := by exact_mod_cast h2r₀
      have hsq : Real.sqrt (2 * (r₀ : ℝ)) ≤ Real.sqrt n := Real.sqrt_le_sqrt h4r₀
      have h75 : (7 * Real.sqrt r₀) / (5 * n) ≤ Real.sqrt (2 * (r₀ : ℝ)) / n := by
        have hmul : (7 / 5 : ℝ) * Real.sqrt r₀ ≤ Real.sqrt 2 * Real.sqrt r₀ :=
          mul_le_mul_of_nonneg_right hsqrt75 (Real.sqrt_nonneg _)
        rw [← Real.sqrt_mul (by norm_num)] at hmul
        calc
          (7 * Real.sqrt r₀) / (5 * n) = ((7 / 5 : ℝ) * Real.sqrt r₀) / n := by ring
          _ ≤ Real.sqrt (2 * (r₀ : ℝ)) / n := div_le_div_of_nonneg_right hmul hn_pos.le
      have hdiv : Real.sqrt (2 * (r₀ : ℝ)) / n ≤ 1 / Real.sqrt n := by
        rw [div_le_div_iff₀ hn_pos hsqrtn_pos, one_mul]
        calc
          Real.sqrt (2 * (r₀ : ℝ)) * Real.sqrt n ≤ Real.sqrt n * Real.sqrt n :=
            mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
          _ = n := Real.mul_self_sqrt hn_pos.le
      exact h75.trans hdiv
    have hεA_nonneg : 0 ≤ ε * (#𝒜 : ℝ) := by positivity
    calc
      ((7 * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ)
        = ((7 * Real.sqrt r₀) / (5 * n)) * (ε * (#𝒜 : ℝ)) := by ring
      _ ≤ (1 / Real.sqrt n) * (ε * (#𝒜 : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt_rel hεA_nonneg
      _ = ε * (#𝒜 : ℝ) / Real.sqrt n := by ring
      _ ≤ (n.choose r₀ : ℝ) := hchoose_ge
  have hstep : ∀ r ∈ Finset.Ico r₀ R,
      |α r - α (r + 1)| * (((7 * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ)) ≤
        (layerBoundaryCard n 𝒜 r : ℝ) + (layerBoundaryCard n 𝒜 (r + 1) : ℝ) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hrn : r + 1 ≤ n := by omega
    have hch_r_pos : (0 : ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch_r1_pos : (0 : ℝ) < n.choose (r + 1) := Nat.cast_pos.mpr (Nat.choose_pos hrn)
    have hch_rel : ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) =
        ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) := by
      exact_mod_cast (by simpa [mul_comm] using Nat.choose_succ_right_eq n r :
        (r + 1) * n.choose (r + 1) = (n - r) * n.choose r)
    have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - r)
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hlym_low := (normalized_matching_hypercube (by omega : n = (r + 1) + (n - (r + 1)))
      (layerSlice_subset_powersetCard 𝒜 (r + 1))).1
    have hsub_cast : ((n - (r + 1) : ℕ) : ℝ) + 1 = ((n - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - (r + 1) + 1 = n - r)
    rw [hsub_cast] at hlym_low
    have hlow_eq : (((r + 1 : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) * (#(layerSlice 𝒜 (r + 1)) : ℝ) =
        α (r + 1) * (n.choose r : ℝ) := by
      dsimp [α]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hnr_pos.ne' hch_r1_pos.ne']
      calc
        ((r + 1 : ℕ) : ℝ) * (#(layerSlice 𝒜 (r + 1)) : ℝ) * (n.choose (r + 1) : ℝ)
          = (#(layerSlice 𝒜 (r + 1)) : ℝ) * (((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ)) := by
            ring
        _ = (#(layerSlice 𝒜 (r + 1)) : ℝ) * (((n - r : ℕ) : ℝ) * (n.choose r : ℝ)) := by
            rw [hch_rel]
        _ = (#(layerSlice 𝒜 (r + 1)) : ℝ) * (n.choose r : ℝ) * ((n - r : ℕ) : ℝ) := by ring
    have hbr_ge : (α (r + 1) - α r) * (n.choose r : ℝ) ≤ (layerBoundaryCard n 𝒜 r : ℝ) := by
      have hb := card_cubeLowerShadow_layerSlice_sub_le r 𝒜
      have hAr : (#(layerSlice 𝒜 r) : ℝ) = α r * (n.choose r : ℝ) :=
        (div_mul_cancel₀ _ hch_r_pos.ne').symm
      linarith
    have hlym_up := (normalized_matching_hypercube (by omega : n = r + (n - r))
      (layerSlice_subset_powersetCard 𝒜 r)).2
    have hup_eq : (((n - r : ℕ) : ℝ) / ((r : ℝ) + 1)) * (#(layerSlice 𝒜 r) : ℝ) =
        α r * (n.choose (r + 1) : ℝ) := by
      dsimp [α]
      have hr1' : (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by norm_cast
      rw [hr1', div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff hr1_pos.ne' hch_r_pos.ne']
      calc
        ((n - r : ℕ) : ℝ) * (#(layerSlice 𝒜 r) : ℝ) * (n.choose r : ℝ)
          = (#(layerSlice 𝒜 r) : ℝ) * (((n - r : ℕ) : ℝ) * (n.choose r : ℝ)) := by ring
        _ = (#(layerSlice 𝒜 r) : ℝ) * (((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ)) := by
            rw [hch_rel]
        _ = (#(layerSlice 𝒜 r) : ℝ) * (n.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by ring
    have hbr1_ge : (α r - α (r + 1)) * (n.choose (r + 1) : ℝ) ≤
        (layerBoundaryCard n 𝒜 (r + 1) : ℝ) := by
      have hb := card_cubeUpperShadow_layerSlice_sub_le r 𝒜
      have hAr1 : (#(layerSlice 𝒜 (r + 1)) : ℝ) = α (r + 1) * (n.choose (r + 1) : ℝ) :=
        (div_mul_cancel₀ _ hch_r1_pos.ne').symm
      linarith
    have hchoose_r_ge : (n.choose r₀ : ℝ) ≤ (n.choose r : ℝ) := by
      exact_mod_cast choose_le_of_le_sub hr.1 (by omega)
    have hchoose_r1_ge : (n.choose r₀ : ℝ) ≤ (n.choose (r + 1) : ℝ) := by
      exact_mod_cast choose_le_of_le_sub (by omega : r₀ ≤ r + 1) (by omega)
    rcases le_total (α r) (α (r + 1)) with hle | hge
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hmul := mul_le_mul_of_nonneg_left (hchoose_r₀.trans hchoose_r_ge) (sub_nonneg.mpr hle)
      linarith [show (0 : ℝ) ≤ (layerBoundaryCard n 𝒜 (r + 1) : ℝ) from Nat.cast_nonneg _]
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have hmul := mul_le_mul_of_nonneg_left (hchoose_r₀.trans hchoose_r1_ge) (sub_nonneg.mpr hge)
      linarith [show (0 : ℝ) ≤ (layerBoundaryCard n 𝒜 r : ℝ) from Nat.cast_nonneg _]
  have hsum_step : (∑ r ∈ Finset.Ico r₀ R, |α r - α (r + 1)|) *
      (((7 * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ)) ≤
      ∑ r ∈ Finset.Ico r₀ R,
        ((layerBoundaryCard n 𝒜 r : ℝ) + (layerBoundaryCard n 𝒜 (r + 1) : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hstep
  have hsum_bd_le : ∑ r ∈ Finset.Ico r₀ R,
      ((layerBoundaryCard n 𝒜 r : ℝ) + (layerBoundaryCard n 𝒜 (r + 1) : ℝ)) ≤
      2 * ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ r ∈ Finset.Ico r₀ R, (layerBoundaryCard n 𝒜 r : ℝ) ≤
        ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Nat.cast_nonneg _
      intro r hr
      exact Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega)
    have h2 : ∑ r ∈ Finset.Ico r₀ R, (layerBoundaryCard n 𝒜 (r + 1) : ℝ) ≤
        ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
      have hshift : ∑ r ∈ Finset.Ico r₀ R, (layerBoundaryCard n 𝒜 (r + 1) : ℝ) =
          ∑ r ∈ Finset.Ico (r₀ + 1) (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
        simpa [add_comm] using Finset.sum_Ico_add (fun r ↦ (layerBoundaryCard n 𝒜 r : ℝ)) r₀ R 1
      rw [hshift]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Nat.cast_nonneg _
      intro r hr
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
    linarith
  have hcoeff_nonneg : 0 ≤ ((7 * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ) := by positivity
  have hcomb : (4 * c / 7) * (((7 * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ)) ≤
      2 * ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) :=
    (mul_le_mul_of_nonneg_right hsum hcoeff_nonneg).trans (hsum_step.trans hsum_bd_le)
  linarith [show (4 * c / 7) * (((7 * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ)) =
    2 * (((2 * c * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ)) by ring]

private noncomputable def upperExcess {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (r : ℕ) : ℝ :=
  (#(cubeUpperShadow n r (layerSlice 𝒜 r)) : ℝ) -
    (((n - r : ℕ) : ℝ) / ((r : ℝ) + 1)) * (#(layerSlice 𝒜 r) : ℝ)

private noncomputable def lowerExcess {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (r : ℕ) : ℝ :=
  (#(cubeLowerShadow n r (layerSlice 𝒜 r)) : ℝ) -
    ((r : ℝ) / (((n - r : ℕ) : ℝ) + 1)) * (#(layerSlice 𝒜 r) : ℝ)

private lemma upperExcess_nonneg {n r : ℕ} (hrn : r ≤ n) (𝒜 : Finset (Finset (Fin n))) :
    0 ≤ upperExcess 𝒜 r := by
  have h := (normalized_matching_hypercube (by omega : n = r + (n - r))
    (layerSlice_subset_powersetCard 𝒜 r)).2
  dsimp [upperExcess]
  linarith

private lemma lowerExcess_nonneg {n r : ℕ} (hrn : r ≤ n) (𝒜 : Finset (Finset (Fin n))) :
    0 ≤ lowerExcess 𝒜 r := by
  have h := (normalized_matching_hypercube (by omega : n = r + (n - r))
    (layerSlice_subset_powersetCard 𝒜 r)).1
  dsimp [lowerExcess]
  linarith

private lemma caseTwo_step_ineq {n r : ℕ} (hrn : r < n) (𝒜 : Finset (Finset (Fin n))) :
    (((n - r : ℕ) : ℝ) / n) * lowerExcess 𝒜 (r + 1) +
        (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r ≤
      (((n - r : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) +
        (((r + 1 : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 (r + 1) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r)
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hsub_cast : ((n - (r + 1) : ℕ) : ℝ) + 1 = ((n - r : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - (r + 1) + 1 = n - r)
  have hr1_cast : (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
  have hb1 : (((r + 1 : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) * (#(layerSlice 𝒜 (r + 1)) : ℝ) +
      lowerExcess 𝒜 (r + 1) - (#(layerSlice 𝒜 r) : ℝ) ≤ (layerBoundaryCard n 𝒜 r : ℝ) := by
    have hlow := card_cubeLowerShadow_layerSlice_sub_le r 𝒜
    dsimp [lowerExcess]
    rw [hsub_cast]
    linarith
  have hb2 : (((n - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * (#(layerSlice 𝒜 r) : ℝ) +
      upperExcess 𝒜 r - (#(layerSlice 𝒜 (r + 1)) : ℝ) ≤ (layerBoundaryCard n 𝒜 (r + 1) : ℝ) := by
    have hup := card_cubeUpperShadow_layerSlice_sub_le r 𝒜
    dsimp [upperExcess]
    rw [hr1_cast]
    linarith
  have hmul1 := mul_le_mul_of_nonneg_left hb1 (div_nonneg hnr_pos.le hn_pos.le)
  have hmul2 := mul_le_mul_of_nonneg_left hb2 (div_nonneg hr1_pos.le hn_pos.le)
  have hid : (((n - r : ℕ) : ℝ) / n) *
      ((((r + 1 : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) * (#(layerSlice 𝒜 (r + 1)) : ℝ) +
        lowerExcess 𝒜 (r + 1) - (#(layerSlice 𝒜 r) : ℝ)) +
      (((r + 1 : ℕ) : ℝ) / n) *
      ((((n - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * (#(layerSlice 𝒜 r) : ℝ) +
        upperExcess 𝒜 r - (#(layerSlice 𝒜 (r + 1)) : ℝ)) =
      (((n - r : ℕ) : ℝ) / n) * lowerExcess 𝒜 (r + 1) +
        (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r := by
    field_simp [hn_pos.ne', hnr_pos.ne', hr1_pos.ne']
    ring
  linarith

private lemma caseTwo_weighted_boundary_le {n R r₀ : ℕ} (hr₀_pos : 1 ≤ r₀) (hRn : R ≤ n)
    (hn : 0 < n) (𝒜 : Finset (Finset (Fin n))) :
    ∑ r ∈ Finset.Ico (r₀ - 1) R,
        ((((n - r : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) +
          (((r + 1 : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 (r + 1) : ℝ)) ≤
      ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Finset.sum_add_distrib]
  have hshift : ∑ r ∈ Finset.Ico (r₀ - 1) R,
      (((r + 1 : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 (r + 1) : ℝ) =
      ∑ r ∈ Finset.Ico r₀ (R + 1), ((r : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) := by
    have hs := Finset.sum_Ico_add
      (fun (k : ℕ) ↦ ((k : ℝ) / n) * (layerBoundaryCard n 𝒜 k : ℝ)) (r₀ - 1) R 1
    rw [show r₀ - 1 + 1 = r₀ by omega] at hs
    simpa [add_comm] using hs
  rw [hshift]
  have hsub1 : Finset.Ico (r₀ - 1) R ⊆ Finset.range (R + 1) := by
    intro r hr
    exact Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega)
  have hsub2 : Finset.Ico r₀ (R + 1) ⊆ Finset.range (R + 1) := by
    intro r hr
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
  have hite1 : ∑ r ∈ Finset.Ico (r₀ - 1) R,
      (((n - r : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) =
      ∑ r ∈ Finset.range (R + 1),
        if r ∈ Finset.Ico (r₀ - 1) R then
          (((n - r : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub1]
  have hite2 : ∑ r ∈ Finset.Ico r₀ (R + 1), ((r : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) =
      ∑ r ∈ Finset.range (R + 1),
        if r ∈ Finset.Ico r₀ (R + 1) then
          ((r : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub2]
  rw [hite1, hite2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hr_le_n : r ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hRn
  have hb_nonneg : 0 ≤ (layerBoundaryCard n 𝒜 r : ℝ) := Nat.cast_nonneg _
  by_cases h1 : r ∈ Finset.Ico (r₀ - 1) R <;> by_cases h2 : r ∈ Finset.Ico r₀ (R + 1)
  · simp only [h1, h2, ↓reduceIte]
    have hcoeff : ((n - r : ℕ) : ℝ) / n + (r : ℝ) / n = 1 := by
      rw [Nat.cast_sub hr_le_n, ← add_div, sub_add_cancel, div_self hn_pos.ne']
    have hcomb : (((n - r : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) +
        ((r : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) =
        (layerBoundaryCard n 𝒜 r : ℝ) := by
      calc
        (((n - r : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) +
            ((r : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ)
          = (((n - r : ℕ) : ℝ) / n + (r : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) := by ring
        _ = (layerBoundaryCard n 𝒜 r : ℝ) := by rw [hcoeff, one_mul]
    exact hcomb.le
  · simp only [h1, h2, ↓reduceIte, add_zero]
    have hcoeff : ((n - r : ℕ) : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast Nat.sub_le n r
    calc
      (((n - r : ℕ) : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) ≤
          1 * (layerBoundaryCard n 𝒜 r : ℝ) := mul_le_mul_of_nonneg_right hcoeff hb_nonneg
      _ = (layerBoundaryCard n 𝒜 r : ℝ) := one_mul _
  · simp only [h1, h2, ↓reduceIte, zero_add]
    have hcoeff : (r : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast hr_le_n
    calc
      ((r : ℝ) / n) * (layerBoundaryCard n 𝒜 r : ℝ) ≤
          1 * (layerBoundaryCard n 𝒜 r : ℝ) := mul_le_mul_of_nonneg_right hcoeff hb_nonneg
      _ = (layerBoundaryCard n 𝒜 r : ℝ) := one_mul _
  · simp only [h1, h2, ↓reduceIte, add_zero]
    exact hb_nonneg

private lemma caseTwo_excess_pointwise {n R r₀ r : ℕ} {c : ℝ}
    (hr₀_pos : 1 ≤ r₀) (hRn : R ≤ n) (hR_sub : R ≤ n - r₀) (hc_pos : 0 < c)
    (hr : r ∈ Finset.Ico r₀ R) {𝒜 : Finset (Finset (Fin n))}
    (hα : (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ) ≤ 1 - 3 * c / 7) :
    ((3 * c * Real.sqrt r₀) / (7 * n)) * (#(layerSlice 𝒜 r) : ℝ) ≤
      (((n - r + 1 : ℕ) : ℝ) / n) * lowerExcess 𝒜 r +
        (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r := by
  rw [Finset.mem_Ico] at hr
  have hr_pos : 0 < r := by omega
  have hs_pos : 0 < n - r := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr_r : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hs_r : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr hs_pos
  have hlex := card_cubeLowerShadow_add_card_cubeUpperShadow_sub_ge
    hr_pos hs_pos (by omega : n = r + (n - r)) (layerSlice_subset_powersetCard 𝒜 r)
  have hlex' : Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
      (1 - (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ)) * (#(layerSlice 𝒜 r) : ℝ) ≤
      lowerExcess 𝒜 r + upperExcess 𝒜 r := by
    dsimp [lowerExcess, upperExcess]
    linarith
  have hlow_nn : 0 ≤ lowerExcess 𝒜 r := lowerExcess_nonneg (by omega) 𝒜
  have hup_nn : 0 ≤ upperExcess 𝒜 r := upperExcess_nonneg (by omega) 𝒜
  have hcoeff_low : ((n - r : ℕ) : ℝ) / n ≤ ((n - r + 1 : ℕ) : ℝ) / n := by
    apply div_le_div_of_nonneg_right _ hn_pos.le
    exact_mod_cast Nat.le_succ (n - r)
  have hcoeff_up : (r : ℝ) / n ≤ ((r + 1 : ℕ) : ℝ) / n := by
    apply div_le_div_of_nonneg_right _ hn_pos.le
    exact_mod_cast Nat.le_succ r
  have hm_ge : min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) *
      (lowerExcess 𝒜 r + upperExcess 𝒜 r) ≤
      (((n - r + 1 : ℕ) : ℝ) / n) * lowerExcess 𝒜 r +
        (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r := by
    have h1 : min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) * lowerExcess 𝒜 r ≤
        (((n - r + 1 : ℕ) : ℝ) / n) * lowerExcess 𝒜 r :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hcoeff_low) hlow_nn
    have h2 : min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) * upperExcess 𝒜 r ≤
        (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hcoeff_up) hup_nn
    linarith
  have hmin_nonneg : 0 ≤ min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) :=
    le_min (by positivity) (by positivity)
  have hsqrt_min : Real.sqrt r₀ / n ≤ min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) *
      Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) := by
    have hr₀_le_r : (r₀ : ℝ) ≤ r := by exact_mod_cast hr.1
    have hr₀_le_s : (r₀ : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : r₀ ≤ n - r)
    have hr_le_n : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    have hs_le_n : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    rcases min_cases (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
      have hprod : ((r₀ : ℝ) / n ^ 2) ≤ ((n - r : ℕ) : ℝ) / ((r : ℝ) * n) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (mul_pos hr_r hn_pos)]
        nlinarith [mul_le_mul hr₀_le_s hr_le_n (by positivity) (by positivity)]
      have hsqrt_eq : (((n - r : ℕ) : ℝ) / n) *
          Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) =
          Real.sqrt (((n - r : ℕ) : ℝ) / ((r : ℝ) * n)) := by
        rw [← Real.sqrt_sq (div_nonneg hs_r.le hn_pos.le),
          ← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        field_simp [hn_pos.ne', hr_r.ne', hs_r.ne']
      rw [hsqrt_eq]
      calc
        Real.sqrt r₀ / n = Real.sqrt ((r₀ : ℝ) / n ^ 2) := by
          rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hn_pos.le]
        _ ≤ Real.sqrt (((n - r : ℕ) : ℝ) / ((r : ℝ) * n)) := Real.sqrt_le_sqrt hprod
    · rw [hmin]
      have hprod : ((r₀ : ℝ) / n ^ 2) ≤ (r : ℝ) / (n * ((n - r : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (mul_pos hn_pos hs_r)]
        nlinarith [mul_le_mul hr₀_le_r hs_le_n (by positivity) (by positivity)]
      have hsqrt_eq : ((r : ℝ) / n) *
          Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) =
          Real.sqrt ((r : ℝ) / (n * ((n - r : ℕ) : ℝ))) := by
        rw [← Real.sqrt_sq (div_nonneg hr_r.le hn_pos.le),
          ← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        field_simp [hn_pos.ne', hr_r.ne', hs_r.ne']
      rw [hsqrt_eq]
      calc
        Real.sqrt r₀ / n = Real.sqrt ((r₀ : ℝ) / n ^ 2) := by
          rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hn_pos.le]
        _ ≤ Real.sqrt ((r : ℝ) / (n * ((n - r : ℕ) : ℝ))) := Real.sqrt_le_sqrt hprod
  have h1m : 3 * c / 7 ≤ 1 - (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ) := by linarith
  have h1 : (3 * c / 7) * (Real.sqrt r₀ / n) * (#(layerSlice 𝒜 r) : ℝ) ≤
      min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) * (lowerExcess 𝒜 r + upperExcess 𝒜 r) := by
    have h2 : (3 * c / 7) * Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
        (#(layerSlice 𝒜 r) : ℝ) ≤
        Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
          (1 - (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ)) * (#(layerSlice 𝒜 r) : ℝ) := by
      have hnonneg : 0 ≤ Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
          (#(layerSlice 𝒜 r) : ℝ) := by positivity
      calc
        (3 * c / 7) * Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
            (#(layerSlice 𝒜 r) : ℝ)
          = (3 * c / 7) * (Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
              (#(layerSlice 𝒜 r) : ℝ)) := by ring
        _ ≤ (1 - (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ)) *
              (Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
                (#(layerSlice 𝒜 r) : ℝ)) := mul_le_mul_of_nonneg_right h1m hnonneg
        _ = Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
              (1 - (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ)) *
              (#(layerSlice 𝒜 r) : ℝ) := by ring
    have h3 := (mul_le_mul_of_nonneg_left (h2.trans hlex') hmin_nonneg)
    have h4 : (3 * c / 7) * (Real.sqrt r₀ / n) * (#(layerSlice 𝒜 r) : ℝ) ≤
        min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) *
          (Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
            (3 * c / 7) * (#(layerSlice 𝒜 r) : ℝ)) := by
      calc
        (3 * c / 7) * (Real.sqrt r₀ / n) * (#(layerSlice 𝒜 r) : ℝ)
          ≤ (3 * c / 7) * (min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) *
              Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ)))) *
              (#(layerSlice 𝒜 r) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left hsqrt_min (by positivity)
        _ = min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) *
              (Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
                (3 * c / 7) * (#(layerSlice 𝒜 r) : ℝ)) := by ring
    have h5 : min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) *
        (Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
          (3 * c / 7) * (#(layerSlice 𝒜 r) : ℝ)) =
        min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) *
          ((3 * c / 7) * Real.sqrt ((n : ℝ) / ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
            (#(layerSlice 𝒜 r) : ℝ)) := by ring
    exact (h4.trans_eq h5).trans h3
  calc
    ((3 * c * Real.sqrt r₀) / (7 * n)) * (#(layerSlice 𝒜 r) : ℝ)
      = (3 * c / 7) * (Real.sqrt r₀ / n) * (#(layerSlice 𝒜 r) : ℝ) := by ring
    _ ≤ min (((n - r : ℕ) : ℝ) / n) ((r : ℝ) / n) * (lowerExcess 𝒜 r + upperExcess 𝒜 r) := h1
    _ ≤ (((n - r + 1 : ℕ) : ℝ) / n) * lowerExcess 𝒜 r +
        (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r := hm_ge

private lemma mainBound_case_two {n R : ℕ} {c : ℝ} (hRn : R ≤ n) (hn : 0 < n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ)
    (hr₀_pos : 1 ≤ hammingBallThreshold n R 𝒜)
    (hR_sub : R ≤ n - hammingBallThreshold n R 𝒜) (hc_pos : 0 < c)
    (htop_lt : (#(layerSlice 𝒜 R) : ℝ) < (1 - 1.94 * ((R : ℝ) / (2 * n))) * (#𝒜 : ℝ))
    (hα : ∀ r ∈ Finset.Ico (hammingBallThreshold n R 𝒜) R,
      (#(layerSlice 𝒜 r) : ℝ) / (n.choose r : ℝ) ≤ 1 - 3 * c / 7) :
    ((2 * c * Real.sqrt (hammingBallThreshold n R 𝒜)) / (5 * n)) *
        ((R : ℝ) / (2 * n)) * (#𝒜 : ℝ) ≤
      ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
  set ε : ℝ := (R : ℝ) / (2 * n)
  set r₀ : ℕ := hammingBallThreshold n R 𝒜
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr₀_le_R : r₀ ≤ R := hammingBallThreshold_le n R 𝒜
  have h1 : ∑ r ∈ Finset.Ico (r₀ - 1) R,
      ((((n - r : ℕ) : ℝ) / n) * lowerExcess 𝒜 (r + 1) +
        (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r) ≤
      ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
    refine (Finset.sum_le_sum fun r hr ↦ caseTwo_step_ineq ?_ 𝒜).trans
      (caseTwo_weighted_boundary_le hr₀_pos hRn hn 𝒜)
    exact (Finset.mem_Ico.mp hr).2.trans_le hRn
  have h2 : ∑ r ∈ Finset.Ico r₀ R,
      ((((n - r + 1 : ℕ) : ℝ) / n) * lowerExcess 𝒜 r +
        (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r) ≤
      ∑ r ∈ Finset.Ico (r₀ - 1) R,
        ((((n - r : ℕ) : ℝ) / n) * lowerExcess 𝒜 (r + 1) +
          (((r + 1 : ℕ) : ℝ) / n) * upperExcess 𝒜 r) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have hshift : ∑ r ∈ Finset.Ico (r₀ - 1) R,
          (((n - r : ℕ) : ℝ) / n) * lowerExcess 𝒜 (r + 1) =
          ∑ r ∈ Finset.Ico r₀ (R + 1),
            (((n - r + 1 : ℕ) : ℝ) / n) * lowerExcess 𝒜 r := by
        have hcongr : ∑ r ∈ Finset.Ico (r₀ - 1) R,
            (((n - r : ℕ) : ℝ) / n) * lowerExcess 𝒜 (r + 1) =
            ∑ r ∈ Finset.Ico (r₀ - 1) R,
              (((n - (r + 1) + 1 : ℕ) : ℝ) / n) * lowerExcess 𝒜 (r + 1) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrn : r + 1 ≤ n := (Finset.mem_Ico.mp hr).2.trans_le hRn
          rw [show n - (r + 1) + 1 = n - r by omega]
        rw [hcongr]
        have hs := Finset.sum_Ico_add
          (fun k ↦ (((n - k + 1 : ℕ) : ℝ) / n) * lowerExcess 𝒜 k) (r₀ - 1) R 1
        rw [show r₀ - 1 + 1 = r₀ by omega] at hs
        simpa [add_comm] using hs
      rw [hshift]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ R))
        fun r hr _ ↦ ?_
      have hrn : r ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans hRn
      exact mul_nonneg (by positivity) (lowerExcess_nonneg hrn 𝒜)
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.sub_le r₀ 1))
        fun r hr _ ↦ ?_
      have hrn : r ≤ n := (Nat.le_of_lt (Finset.mem_Ico.mp hr).2).trans hRn
      exact mul_nonneg (by positivity) (upperExcess_nonneg hrn 𝒜)
  have h3 : ((3 * c * Real.sqrt r₀) / (7 * n)) * ∑ r ∈ Finset.Ico r₀ R, (#(layerSlice 𝒜 r) : ℝ) ≤
      ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun r hr ↦
      caseTwo_excess_pointwise hr₀_pos hRn hR_sub hc_pos hr (hα r hr)).trans (h2.trans h1)
  have hslice_sum : 0.94 * ε * (#𝒜 : ℝ) ≤ ∑ r ∈ Finset.Ico r₀ R, (#(layerSlice 𝒜 r) : ℝ) := by
    have hsplit1 : ∑ r ∈ Finset.range (R + 1), (#(layerSlice 𝒜 r) : ℝ) =
        (∑ r ∈ Finset.range R, (#(layerSlice 𝒜 r) : ℝ)) + (#(layerSlice 𝒜 R) : ℝ) :=
      Finset.sum_range_succ _ R
    have hsplit2 : ∑ r ∈ Finset.range R, (#(layerSlice 𝒜 r) : ℝ) =
        (∑ r ∈ Finset.range r₀, (#(layerSlice 𝒜 r) : ℝ)) +
          ∑ r ∈ Finset.Ico r₀ R, (#(layerSlice 𝒜 r) : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ (by omega : r₀ ≤ R)).symm
    have hA_eq : (#𝒜 : ℝ) = ∑ r ∈ Finset.range (R + 1), (#(layerSlice 𝒜 r) : ℝ) := by
      exact_mod_cast card_eq_sum_layerSlice h𝒜
    have hlow_le : ∑ r ∈ Finset.range r₀, (#(layerSlice 𝒜 r) : ℝ) ≤
        #(Finset.powersetCardLe (r₀ - 1) (Finset.univ : Finset (Fin n))) := by
      have hnat : ∑ r ∈ Finset.range r₀, #(layerSlice 𝒜 r) ≤
          #(Finset.powersetCardLe (r₀ - 1) (Finset.univ : Finset (Fin n))) := by
        rw [Finset.card_powersetCardLe, Finset.card_univ, Fintype.card_fin,
          show r₀ - 1 + 1 = r₀ by omega]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        calc
          #(layerSlice 𝒜 r) ≤ #(Finset.powersetCard r (Finset.univ : Finset (Fin n))) :=
            Finset.card_le_card (layerSlice_subset_powersetCard 𝒜 r)
          _ = n.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    have hpred_lt : (#(Finset.powersetCardLe (r₀ - 1) (Finset.univ : Finset (Fin n))) : ℝ) <
        ε * (#𝒜 : ℝ) := card_powersetCardLe_sub_one_lt_of_pos hr₀_pos
    linarith
  have hconst_nonneg : 0 ≤ (3 * c * Real.sqrt r₀) / (7 * n) := by positivity
  have h4 := (mul_le_mul_of_nonneg_left hslice_sum hconst_nonneg).trans h3
  have hconst_le : ((2 * c * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ) ≤
      ((3 * c * Real.sqrt r₀) / (7 * n)) * (0.94 * ε * (#𝒜 : ℝ)) := by
    have hdiff : ((3 * c * Real.sqrt r₀) / (7 * n)) * (0.94 * ε * (#𝒜 : ℝ)) -
        ((2 * c * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ) =
        (1 / 350) * ((c * Real.sqrt r₀ * ε * (#𝒜 : ℝ)) / n) := by ring
    have hpos_term : 0 ≤ (1 / 350) * ((c * Real.sqrt r₀ * ε * (#𝒜 : ℝ)) / n) := by positivity
    linarith
  exact hconst_le.trans h4

/-- **Main technical bound (Lemma 7)**: for `n ≥ 80`, `R ≤ n - r₀`, and nonempty
`𝒜 ⊆ Finset.powersetCardLe R Finset.univ`, where `ε = R / (2n)`,
`r₀ = hammingBallThreshold n R 𝒜`, and `c = 1 - 1 / (#ℬ_n(R) / #𝒜 - ε)`, the vertex boundary of
`𝒜` in `hammingBallGraph n R` has cardinality at least `(2 * c * √r₀ / (5 * n)) * ε * #𝒜`. -/
theorem ncard_vertexBoundary_hammingBallGraph_ge_of_nonempty {n R : ℕ} (hRn : R ≤ n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ Finset.powersetCardLe R Finset.univ)
    (hne : 𝒜.Nonempty) (hn80 : 80 ≤ n) (hR_sub : R ≤ n - hammingBallThreshold n R 𝒜) :
    let ε : ℝ := (R : ℝ) / (2 * n)
    let r₀ : ℕ := hammingBallThreshold n R 𝒜
    let c : ℝ := 1 - 1 / ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
      (#𝒜 : ℝ) - ε)
    ((2 * c * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ) ≤
      ((hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard := by
  intro ε r₀ c
  by_cases hr₀_pos : 1 ≤ r₀
  · by_cases hc_pos : 0 < c
    · have hbd_sum : (((hammingBallGraph n R).extBoundarySet
          (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard : ℝ) =
          ∑ r ∈ Finset.range (R + 1), (layerBoundaryCard n 𝒜 r : ℝ) := by
        exact_mod_cast ncard_extBoundarySet_hammingBallGraph_eq_sum h𝒜
      rw [hbd_sum]
      have hr₀_le_R : r₀ ≤ R := hammingBallThreshold_le n R 𝒜
      have hR1 : 1 ≤ R := hr₀_pos.trans hr₀_le_R
      have h2r₀ : 2 * r₀ ≤ n := by omega
      have hA_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hB_ge : (#𝒜 : ℝ) ≤ (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) := by
        exact_mod_cast Finset.card_le_card h𝒜
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hε_le : ε ≤ 1 / 2 := by
        dsimp [ε]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (R : ℝ) ≤ n := by exact_mod_cast hRn
        linarith
      have hc_le : c ≤ 1 := by
        have hden_pos : 0 < (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
            (#𝒜 : ℝ) - ε := by
          have h1 : 1 ≤ (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
              (#𝒜 : ℝ) := (one_le_div hA_pos).mpr hB_ge
          linarith
        dsimp [c]
        have hinv_pos : 0 < 1 / ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
            (#𝒜 : ℝ) - ε) := div_pos one_pos hden_pos
        linarith
      by_cases htop : (1 - 1.94 * ε) * (#𝒜 : ℝ) ≤ #(layerSlice 𝒜 R)
      · exact mainBound_large_top_layer hRn hR1 hn80 h2r₀ hc_le htop
      · push Not at htop
        rcases mainBound_density_dichotomy hRn h𝒜 hne hr₀_pos hc_pos with h1 | h2
        · exact mainBound_case_one hRn (by omega) h𝒜 hR_sub h1
        · exact mainBound_case_two hRn (by omega) h𝒜 hr₀_pos hR_sub hc_pos htop h2
    · push Not at hc_pos
      have hlhs_le : ((2 * c * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ) ≤ 0 := by
        have hnonneg : 0 ≤ (2 * Real.sqrt r₀ / (5 * n)) * ε * (#𝒜 : ℝ) := by positivity
        have heq : ((2 * c * Real.sqrt r₀) / (5 * n)) * ε * (#𝒜 : ℝ) =
            c * ((2 * Real.sqrt r₀ / (5 * n)) * ε * (#𝒜 : ℝ)) := by ring
        rw [heq]
        exact mul_nonpos_of_nonpos_of_nonneg hc_pos hnonneg
      exact hlhs_le.trans (Nat.cast_nonneg _)
  · have hr₀_zero : r₀ = 0 := by omega
    rw [hr₀_zero]
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_div, zero_mul]
    exact Nat.cast_nonneg _

end MainBound

/-! ### 3. Isoperimetric inequality for Hamming balls (Theorem 1) -/

section IsoBall

private lemma exists_nat_threshold_params {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1 / 2) :
    ∃ r₁ n₀ : ℕ, 0 < n₀ ∧ 80 ≤ n₀ ∧ 4 / ρ ≤ ((1 - ρ) / ρ) ^ r₁ ∧
      ∀ n : ℕ, n₀ ≤ n → r₁ ≤ ⌊ρ * n⌋₊ ∧ ⌊ρ * n⌋₊ ≤ n ∧
        (35 / 36 : ℝ) ^ 2 * ρ * n ≤ ((⌊ρ * n⌋₊ - r₁ : ℕ) : ℝ) := by
  have hratio_gt : 1 < (1 - ρ) / ρ := by
    rw [lt_div_iff₀ hρ₀, one_mul]
    linarith
  obtain ⟨r₁, hr₁⟩ := pow_unbounded_of_one_lt (4 / ρ) hratio_gt
  refine ⟨r₁, max 80 (Nat.ceil (((r₁ : ℝ) + 1) * 1296 / (71 * ρ)) + 1), by omega, le_max_left _ _,
    hr₁.le, fun n hn ↦ ?_⟩
  have hceil : Nat.ceil (((r₁ : ℝ) + 1) * 1296 / (71 * ρ)) + 1 ≤ n :=
    (le_max_right _ _).trans hn
  have hn_ge : ((r₁ : ℝ) + 1) * 1296 / (71 * ρ) ≤ n := by
    have h1 : ((r₁ : ℝ) + 1) * 1296 / (71 * ρ) ≤
        Nat.ceil (((r₁ : ℝ) + 1) * 1296 / (71 * ρ)) := Nat.le_ceil _
    have h2 : (Nat.ceil (((r₁ : ℝ) + 1) * 1296 / (71 * ρ)) : ℝ) ≤ n := by
      exact_mod_cast (by omega : Nat.ceil (((r₁ : ℝ) + 1) * 1296 / (71 * ρ)) ≤ n)
    exact h1.trans h2
  have hmul : ((r₁ : ℝ) + 1) * 1296 ≤ 71 * ρ * n := by
    rw [div_le_iff₀ (by positivity)] at hn_ge
    linarith
  have hr₁_le : r₁ ≤ ⌊ρ * n⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    nlinarith [show (0 : ℝ) ≤ r₁ from Nat.cast_nonneg r₁]
  have hfloor_le : ⌊ρ * n⌋₊ ≤ n := by
    have hmul_le : ρ * n ≤ n := by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact_mod_cast (Nat.floor_le (by positivity)).trans hmul_le
  have hsub_cast : ((⌊ρ * n⌋₊ - r₁ : ℕ) : ℝ) = (⌊ρ * n⌋₊ : ℝ) - r₁ := Nat.cast_sub hr₁_le
  have hfloor_gt : ρ * n - 1 < (⌊ρ * n⌋₊ : ℝ) := Nat.sub_one_lt_floor (ρ * n)
  have hlb : (35 / 36 : ℝ) ^ 2 * ρ * n ≤ ((⌊ρ * n⌋₊ - r₁ : ℕ) : ℝ) := by
    rw [hsub_cast]
    nlinarith
  exact ⟨hr₁_le, hfloor_le, hlb⟩

private lemma mainBound_lower_of_half_ball {n R r₁ : ℕ} {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1 / 2)
    (hn80 : 80 ≤ n) (hRn2 : 2 * R ≤ n) (hρnR : ρ * n < R)
    (hr₁_pow : 4 / ρ ≤ ((1 - ρ) / ρ) ^ r₁) (hr₁_le : r₁ ≤ ⌊ρ * n⌋₊) (hfloor_le : ⌊ρ * n⌋₊ ≤ n)
    (hsqrt_lb : (35 / 36 : ℝ) ^ 2 * ρ * n ≤ ((⌊ρ * n⌋₊ - r₁ : ℕ) : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ⊆ Finset.powersetCardLe R Finset.univ)
    (hℱ_low : (1 / 2 : ℝ) * #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) ≤
      (#ℱ : ℝ))
    (hℱ_high : 2 * #ℱ ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n)))) :
    ((ρ ^ (3 / 2 : ℝ)) / (12 * Real.sqrt n)) * (#ℱ : ℝ) ≤
      ((hammingBallGraph n R).extBoundarySet
        (Subtype.val ⁻¹' (ℱ : Set (Finset (Fin n))))).ncard := by
  have hball_pos : 0 < #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) :=
    Finset.card_pos.mpr (Finset.powersetCardLe_nonempty _ _)
  have hne : ℱ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hball_ge : (1 : ℝ) ≤
        #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) := by
      exact_mod_cast hball_pos
    rw [h0, Finset.card_empty, Nat.cast_zero] at hℱ_low
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hRn : R ≤ n := by omega
  have hr₀_le_R : hammingBallThreshold n R ℱ ≤ R := hammingBallThreshold_le n R ℱ
  have hR_sub : R ≤ n - hammingBallThreshold n R ℱ := by omega
  have hmain := ncard_vertexBoundary_hammingBallGraph_ge_of_nonempty hRn hℱ hne hn80 hR_sub
  set ε : ℝ := (R : ℝ) / (2 * n)
  set r₀ : ℕ := hammingBallThreshold n R ℱ
  set c : ℝ := 1 - 1 / ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
    (#ℱ : ℝ) - ε)
  have hε_gt : ρ / 2 < ε := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hε_le : ε ≤ 1 / 4 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 * (R : ℝ) ≤ n := by exact_mod_cast hRn2
    linarith
  have hc_ge : 3 / 7 ≤ c := by
    have hℱ_pos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hratio : 2 ≤
        (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) / (#ℱ : ℝ) := by
      rw [le_div_iff₀ hℱ_pos]
      exact_mod_cast hℱ_high
    have hden_ge : 7 / 4 ≤ (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
        (#ℱ : ℝ) - ε := by linarith
    have hinv_le : 1 / ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) /
        (#ℱ : ℝ) - ε) ≤ 4 / 7 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    dsimp [c]
    linarith
  have hstep := pow_ratio_mul_card_powersetCardLe_sub_le hρ₀ (by linarith : ρ < 1)
    hr₁_le hfloor_le
  have hsub_pos : (0 : ℝ) < #(Finset.powersetCardLe (⌊ρ * n⌋₊ - r₁)
      (Finset.univ : Finset (Fin n))) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.powersetCardLe_nonempty _ _))
  have hball_step : (4 / ρ) *
      (#(Finset.powersetCardLe (⌊ρ * n⌋₊ - r₁) (Finset.univ : Finset (Fin n))) : ℝ) ≤
      #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) :=
    (mul_le_mul_of_nonneg_right hr₁_pow hsub_pos.le).trans hstep
  have hlt_eps : (#(Finset.powersetCardLe (⌊ρ * n⌋₊ - r₁) (Finset.univ : Finset (Fin n))) : ℝ) <
      ε * (#ℱ : ℝ) := by
    have h1 : (#(Finset.powersetCardLe (⌊ρ * n⌋₊ - r₁) (Finset.univ : Finset (Fin n))) : ℝ) ≤
        (ρ / 4) * #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) := by
      calc
        (#(Finset.powersetCardLe (⌊ρ * n⌋₊ - r₁) (Finset.univ : Finset (Fin n))) : ℝ)
          = (ρ / 4) * ((4 / ρ) * (#(Finset.powersetCardLe (⌊ρ * n⌋₊ - r₁)
              (Finset.univ : Finset (Fin n))) : ℝ)) := by field_simp
        _ ≤ (ρ / 4) * #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) :=
          mul_le_mul_of_nonneg_left hball_step (by positivity)
    have h2 : (ρ / 4) * #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) ≤
        (ρ / 2) * (#ℱ : ℝ) := by
      calc
        (ρ / 4) * (#(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) : ℝ)
          = (ρ / 2) * ((1 / 2 : ℝ) * #(Finset.powersetCardLe ⌊ρ * n⌋₊
              (Finset.univ : Finset (Fin n)))) := by ring
        _ ≤ (ρ / 2) * (#ℱ : ℝ) := mul_le_mul_of_nonneg_left hℱ_low (by positivity)
    have hℱ_pos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact (h1.trans h2).trans_lt (mul_lt_mul_of_pos_right hε_gt hℱ_pos)
  have hr₀_ge : ⌊ρ * n⌋₊ - r₁ ≤ r₀ :=
    (lt_hammingBallThreshold_of_lt (by omega : R ≤ 2 * n) hℱ hlt_eps).le
  have hsqrt_r₀ : (35 / 36 : ℝ) * Real.sqrt (ρ * n) ≤ Real.sqrt r₀ := by
    have hr₀_real : (35 / 36 : ℝ) ^ 2 * (ρ * n) ≤ (r₀ : ℝ) := by
      have htmp : (35 / 36 : ℝ) ^ 2 * ρ * n ≤ (r₀ : ℝ) :=
        hsqrt_lb.trans (Nat.cast_le.mpr hr₀_ge)
      linarith
    calc
      (35 / 36 : ℝ) * Real.sqrt (ρ * n) = Real.sqrt ((35 / 36 : ℝ) ^ 2 * (ρ * n)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt r₀ := Real.sqrt_le_sqrt hr₀_real
  have hcoeff_ge : ρ ^ (3 / 2 : ℝ) / (12 * Real.sqrt n) ≤
      ((2 * c * Real.sqrt r₀) / (5 * n)) * ε := by
    have h32 : ρ ^ (3 / 2 : ℝ) = ρ * Real.sqrt ρ := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hρ₀, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsq_id : ρ ^ (3 / 2 : ℝ) / (12 * Real.sqrt n) =
        ((2 * (3 / 7 : ℝ) * ((35 / 36 : ℝ) * Real.sqrt (ρ * n))) / (5 * n)) * (ρ / 2) := by
      rw [h32, Real.sqrt_mul hρ₀.le, show
          ((2 * (3 / 7 : ℝ) * ((35 / 36 : ℝ) * (Real.sqrt ρ * Real.sqrt n))) / (5 * n)) *
            (ρ / 2) =
          (ρ * Real.sqrt ρ * Real.sqrt n) / (12 * n) by ring]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc
        ρ * Real.sqrt ρ * (12 * n) =
            ρ * Real.sqrt ρ * (12 * (Real.sqrt n * Real.sqrt n)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
        _ = ρ * Real.sqrt ρ * Real.sqrt n * (12 * Real.sqrt n) := by ring
    rw [hsq_id]
    have hmul_le : 2 * (3 / 7 : ℝ) * ((35 / 36 : ℝ) * Real.sqrt (ρ * n)) ≤
        2 * c * Real.sqrt r₀ := by
      have hnonneg1 : 0 ≤ (35 / 36 : ℝ) * Real.sqrt (ρ * n) := by positivity
      have hnonneg2 : 0 ≤ 2 * c := by linarith
      calc
        2 * (3 / 7 : ℝ) * ((35 / 36 : ℝ) * Real.sqrt (ρ * n))
          ≤ 2 * c * ((35 / 36 : ℝ) * Real.sqrt (ρ * n)) :=
            mul_le_mul_of_nonneg_right (by linarith) hnonneg1
        _ ≤ 2 * c * Real.sqrt r₀ := mul_le_mul_of_nonneg_left hsqrt_r₀ hnonneg2
    have hdiv_le : (2 * (3 / 7 : ℝ) * ((35 / 36 : ℝ) * Real.sqrt (ρ * n))) / (5 * n) ≤
        (2 * c * Real.sqrt r₀) / (5 * n) :=
      div_le_div_of_nonneg_right hmul_le (by positivity)
    exact mul_le_mul hdiv_le hε_gt.le (by positivity) (by positivity)
  have hfinal := mul_le_mul_of_nonneg_right hcoeff_ge (Nat.cast_nonneg (#ℱ))
  exact hfinal.trans hmain

/-- **Isoperimetric inequality for Hamming balls (Theorem 1)**: for every
`ρ ∈ (0, 1 / 2)`, there exists `n₀ > 0` such that for all `n ≥ n₀`, `2 * R ≤ n`, and every
`𝒜 ⊆ Finset.powersetCardLe R Finset.univ` satisfying
`#ℬ_n(⌊ρ n⌋₊) ≤ #𝒜 ≤ #ℬ_n(R) - #ℬ_n(⌊ρ n⌋₊)`, the vertex boundary of `𝒜` in
`hammingBallGraph n R` has cardinality at least
`(ρ ^ (3 / 2) / (18 * √n)) * min (#𝒜) (#ℬ_n(R) - #𝒜)`. -/
theorem exists_ncard_vertexBoundary_hammingBallGraph_ge {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1 / 2) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {n R : ℕ}, n₀ ≤ n → 2 * R ≤ n →
      ∀ {𝒜 : Finset (Finset (Fin n))}, 𝒜 ⊆ Finset.powersetCardLe R Finset.univ →
        #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) ≤ #𝒜 →
        #𝒜 ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) -
          #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) →
        ((ρ ^ (3 / 2 : ℝ)) / (18 * Real.sqrt n)) *
            min (#𝒜 : ℝ) ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜) ≤
          ((hammingBallGraph n R).extBoundarySet
            (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard := by
  classical
  obtain ⟨r₁, n₀, hn₀_pos, hn₀_80, hr₁_pow, hparams⟩ := exists_nat_threshold_params hρ₀ hρ₁
  refine ⟨n₀, hn₀_pos, fun {n R} hn hRn2 {𝒜} h𝒜 hlow hhigh ↦ ?_⟩
  obtain ⟨hr₁_le, hfloor_le, hsqrt_lb⟩ := hparams n hn
  have hn80 : 80 ≤ n := hn₀_80.trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hball_floor_pos : 0 < #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) :=
    Finset.card_pos.mpr (Finset.powersetCardLe_nonempty _ _)
  have hball_lt : #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) <
      #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) := by
    omega
  have hfloor_lt_R : ⌊ρ * n⌋₊ < R := by
    by_contra hle
    push Not at hle
    have hcard_le :=
      Finset.card_le_card (Finset.powersetCardLe_mono_left hle (Finset.univ : Finset (Fin n)))
    omega
  have hρnR : ρ * n < R := by
    have hlt := Nat.lt_floor_add_one (ρ * n)
    have hle : (⌊ρ * n⌋₊ : ℝ) + 1 ≤ R := by exact_mod_cast hfloor_lt_R
    exact hlt.trans_le hle
  have h𝒜_le_B : #𝒜 ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) :=
    Finset.card_le_card h𝒜
  have hrpow_pos : 0 < ρ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hρ₀ _
  have hrpow_lt : ρ ^ (3 / 2 : ℝ) < 1 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hρ₀, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hsq_lt : Real.sqrt ρ < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    nlinarith [Real.sqrt_nonneg ρ]
  rcases le_or_gt (2 * #𝒜) #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) with
    hcase1 | hcase2
  · have hmin_eq : min (#𝒜 : ℝ)
        ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜) = (#𝒜 : ℝ) := by
      refine min_eq_left ?_
      have : 2 * (#𝒜 : ℝ) ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) := by
        exact_mod_cast hcase1
      linarith
    rw [hmin_eq]
    have h𝒜_low : (1 / 2 : ℝ) *
        #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) ≤ (#𝒜 : ℝ) := by
      have : (#(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) : ℝ) ≤ #𝒜 := by
        exact_mod_cast hlow
      linarith
    have hmain1 := mainBound_lower_of_half_ball hρ₀ hρ₁ hn80 hRn2 hρnR hr₁_pow hr₁_le hfloor_le
      hsqrt_lb h𝒜 h𝒜_low hcase1
    have h18 : (ρ ^ (3 / 2 : ℝ) / (18 * Real.sqrt n)) * (#𝒜 : ℝ) ≤
        (ρ ^ (3 / 2 : ℝ) / (12 * Real.sqrt n)) * (#𝒜 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_left hrpow_pos.le (by positivity) (by linarith)
    exact h18.trans hmain1
  · have hmin_eq : min (#𝒜 : ℝ)
        ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜) =
        (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜 := by
      refine min_eq_right ?_
      have : (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) < 2 * (#𝒜 : ℝ) := by
        exact_mod_cast hcase2
      linarith
    rw [hmin_eq]
    set b : ℕ := ((hammingBallGraph n R).extBoundarySet
      (Subtype.val ⁻¹' (𝒜 : Set (Finset (Fin n))))).ncard
    by_cases hb_large : #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) - #𝒜 ≤ 2 * b
    · have hb_real : (1 / 2 : ℝ) *
          ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜) ≤ (b : ℝ) := by
        have h1 : (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - #𝒜 ≤
            2 * (b : ℝ) := by
          rw [← Nat.cast_sub h𝒜_le_B]
          exact_mod_cast hb_large
        linarith
      have hcoeff : ρ ^ (3 / 2 : ℝ) / (18 * Real.sqrt n) ≤ 1 / 2 := by
        have h1 : (1 : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by norm_num) hn_pos.le]
          exact_mod_cast (by omega : 1 ≤ n)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hdiff_nonneg : 0 ≤ (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) -
          #𝒜 := by
        have : (#𝒜 : ℝ) ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) := by
          exact_mod_cast h𝒜_le_B
        linarith
      exact (mul_le_mul_of_nonneg_right hcoeff hdiff_nonneg).trans hb_real
    · push Not at hb_large
      let 𝒜' : Finset (Finset (Fin n)) :=
        (Finset.powersetCardLe R Finset.univ \ 𝒜).filter fun X ↦
          X ∉ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n)))
      have h𝒜' : 𝒜' ⊆ Finset.powersetCardLe R Finset.univ :=
        (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have h𝒜'_iff : ∀ X, X ∈ 𝒜' ↔ X ∈ Finset.powersetCardLe R Finset.univ ∧ X ∉ 𝒜 ∧
          X ∉ (subsetHypercubeGraph n).extBoundarySet (𝒜 : Set (Finset (Fin n))) := by
        intro X
        simp [𝒜', and_assoc]
      have hcard_𝒜' : #𝒜' = #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) - #𝒜 - b :=
        card_eq_of_sdiff_filter_boundary h𝒜 h𝒜'_iff
      have h𝒜'_low : (1 / 2 : ℝ) *
          #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) ≤ (#𝒜' : ℝ) := by
        have hnat : #(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) ≤ 2 * #𝒜' := by
          omega
        have : (#(Finset.powersetCardLe ⌊ρ * n⌋₊ (Finset.univ : Finset (Fin n))) : ℝ) ≤
            2 * (#𝒜' : ℝ) := by exact_mod_cast hnat
        linarith
      have h𝒜'_high : 2 * #𝒜' ≤ #(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) := by
        omega
      have hmain2 := mainBound_lower_of_half_ball hρ₀ hρ₁ hn80 hRn2 hρnR hr₁_pow hr₁_le hfloor_le
        hsqrt_lb h𝒜' h𝒜'_low h𝒜'_high
      have hbd_le : ((hammingBallGraph n R).extBoundarySet
          (Subtype.val ⁻¹' (𝒜' : Set (Finset (Fin n))))).ncard ≤ b :=
        ncard_extBoundarySet_hammingBallGraph_sdiff_le h𝒜 h𝒜'_iff
      have h𝒜'_cast : (#𝒜' : ℝ) =
          (#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - (#𝒜 : ℝ) - (b : ℝ) := by
        rw [hcard_𝒜', Nat.cast_sub (by omega), Nat.cast_sub h𝒜_le_B]
      set K : ℝ := ρ ^ (3 / 2 : ℝ) / (12 * Real.sqrt n)
      have hb_ge : K * ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) -
          (#𝒜 : ℝ) - (b : ℝ)) ≤ (b : ℝ) := by
        have hbd_r : (((hammingBallGraph n R).extBoundarySet
            (Subtype.val ⁻¹' (𝒜' : Set (Finset (Fin n))))).ncard : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast hbd_le
        linarith [h𝒜'_cast ▸ hmain2]
      have h1K_le : 1 + K ≤ 3 / 2 := by
        have h1 : (1 : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by norm_num) hn_pos.le]
          exact_mod_cast (by omega : 1 ≤ n)
        have hK_le : K ≤ 1 / 12 := by
          dsimp [K]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      have hb_32 : K * ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) -
          (#𝒜 : ℝ)) ≤ (3 / 2 : ℝ) * (b : ℝ) := by
        have hb_nn : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
        nlinarith
      have hK_eq : (2 / 3 : ℝ) * K = ρ ^ (3 / 2 : ℝ) / (18 * Real.sqrt n) := by
        dsimp [K]
        ring
      have hb_fin : (2 / 3 : ℝ) * K *
          ((#(Finset.powersetCardLe R (Finset.univ : Finset (Fin n))) : ℝ) - (#𝒜 : ℝ)) ≤
          (b : ℝ) := by
        linarith
      rwa [hK_eq] at hb_fin

end IsoBall

end Papers.arxiv_1807_00626
