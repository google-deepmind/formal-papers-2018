module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomek Bartoszynski, Saharon Shelah, "A note
   on small sets of reals", arXiv:1805.02703v1, https://arxiv.org/abs/1805.02703v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_02703.PartitionRefinement
public import Papers.arxiv_1805_02703.ProbabilisticHitting

import Mathlib.Analysis.PSeries

/-!
# Strict Inclusion of Small* Sets in Small Sets

Formalizes Theorem 13 of Bartoszyński and Shelah, *"A note on small sets of reals"*
(`arXiv:1805.02703v1`, Section 3, lines 751–800): not every small subset of Cantor space
`ℕ → Bool` is small$^\star$, establishing the strict inclusion $\mathcal{S}^\star \subsetneq
\mathcal{S}$ (`smallStarSets ⊂ smallSets`) and the non-closure of $\mathcal{S}^\star$ under binary
unions under standard Lean axioms.

The witness `smallNotSmallStarWitness` interleaves the doubled even coordinate blocks
$\bar{I}^0_n = \{2k : k \in [n(n+1), (n+1)(n+2))\}$ and the shifted-doubled odd coordinate blocks
$\bar{I}^1_n = \{2k + 1 : k \in [n^2, (n+1)^2)\}$, equipped for $n \ge 140$ with balanced-split
hitting families of relative density $< 1 / n^2$ in split ratio $[1 / 5, 4 / 5]$. Because all even
blocks are disjoint from all odd blocks, the interleaved sequence is a single pairwise disjoint
small block sequence, while each parity half individually forms a small$^\star$ set. Against any
putative small$^\star$ interval cover $I_l = [k_l, k_{l+1})$, coarsening consecutive intervals so
that alternate cutpoints $K_t = k_{d_{2t+1}}$ are sufficiently separated forces each $K_t$ to
split a distinct block $\bar{I}^i_m \subseteq I'_{2t} \cup I'_{2t+1}$ in ratio $[1 / 5, 4 / 5]$,
contradicting `not_limsupBlockSet_subset_of_split_blocks_sdiff`.

## Main declarations

- `Papers.arxiv_1805_02703.evenInterleavedBlock`,
  `Papers.arxiv_1805_02703.oddInterleavedBlock`,
  `Papers.arxiv_1805_02703.interleavedSmallBlock`: the even-coordinate blocks $\bar{I}^0_n$,
  odd-coordinate blocks $\bar{I}^1_n$, and their interleaved partition of `ℕ`.
- `Papers.arxiv_1805_02703.interleavedSmallHit`,
  `Papers.arxiv_1805_02703.evenInterleavedHit`,
  `Papers.arxiv_1805_02703.oddInterleavedHit`: `[1 / 5, 4 / 5]`-hitting families of relative
  density $< 1 / n^2$ for $n \ge 140$.
- `Papers.arxiv_1805_02703.smallNotSmallStarWitness`: the limsup set witnessed by
  `(interleavedSmallBlock, interleavedSmallHit)`.
- `Papers.arxiv_1805_02703.smallNotSmallStarWitness_eq_union`,
  `Papers.arxiv_1805_02703.isSmall_smallNotSmallStarWitness`,
  `Papers.arxiv_1805_02703.isSmallStar_limsup_evenInterleaved`,
  `Papers.arxiv_1805_02703.isSmallStar_limsup_oddInterleaved`: union decomposition into two
  small$^\star$ halves and proof that `smallNotSmallStarWitness` is small.
- `Papers.arxiv_1805_02703.exists_interleavedSmallBlock_split_of_ge`,
  `Papers.arxiv_1805_02703.exists_interleavedSmallBlock_split`: combinatorial cutpoint theorem
  showing every cutpoint $K \ge 24$ splits some block `interleavedSmallBlock r` in
  $[1 / 5, 4 / 5]$.
- `Papers.arxiv_1805_02703.not_isSmallStar_smallNotSmallStarWitness`,
  `Papers.arxiv_1805_02703.exists_isSmall_not_isSmallStar`,
  `Papers.arxiv_1805_02703.smallStarSets_ssubset_smallSets`,
  `Papers.arxiv_1805_02703.not_forall_isSmallStar_union`: main separation $\mathcal{S}^\star
  \subsetneq \mathcal{S}$ and non-closure of $\mathcal{S}^\star$ under finite unions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.02703v1`, Section 3, lines 751–800):
- Construction of $\bar{I}^0_n, \bar{I}^1_n, \bar{J}^0_n, \bar{J}^1_n$ and smallness of
  $(\{\bar{I}^0_n, \bar{I}^1_n\}, \{\bar{J}^0_n, \bar{J}^1_n\})_{n \in \omega}$
  (`main.tex:762-770`): `evenInterleavedBlock`, `oddInterleavedBlock`, `interleavedSmallBlock`,
  `interleavedSmallHit`, `evenInterleavedHit`, `oddInterleavedHit`, `smallNotSmallStarWitness`,
  `smallNotSmallStarWitness_eq_union`, `isSmall_smallNotSmallStarWitness`.
- Interval coarsening and balanced cutpoint selection (`main.tex:771-800`):
  `exists_interleavedSmallBlock_split_of_ge`, `not_isSmallStar_smallNotSmallStarWitness`.
- Theorem 13 (`main.tex:751-753`):
  `exists_isSmall_not_isSmallStar`, `smallStarSets_ssubset_smallSets`,
  `not_forall_isSmallStar_union`, `smallStarSets_ssubset_idealSum_smallStarSets`.

## Implementation notes

In the proof of Theorem 13 (`main.tex:776-797`, `arXiv:1805.02703v1`), odd cutpoints of the form
$K = 2(2M(2M + 1) + 3M + 1) + 1$ ($M \ge 1$) avoid the $[1/4, 3/4]$ split window across all blocks
$\bar{I}^0_m, \bar{I}^1_m$. Relaxing the split ratio to $[1/5, 4/5]$ (valid for density
$< 1 / m^2$ for all $m \ge 140$ via `exists_hitting_finset_inv_sq_one_fifth_of_ge`) repairs the
coarsening step unconditionally without altering Theorem 13. See `README.md` (`## Formalization
Notes`).
-/

public section

open Filter Set
open scoped Function

namespace Papers.arxiv_1805_02703

/-! ### Even, odd, and interleaved coordinate blocks -/

/-- The even-doubled coordinate block $\bar{I}^0_n = \{2k : n(n + 1) \le k < (n + 1)(n + 2)\}$ of
cardinality `2 * n + 2`. -/
@[expose] def evenInterleavedBlock (n : ℕ) : Finset ℕ :=
  (Finset.Ico (n * (n + 1)) ((n + 1) * (n + 2))).map
    ⟨fun k ↦ 2 * k, fun _ _ h ↦ by dsimp at h; omega⟩

lemma evenInterleavedBlock_def (n : ℕ) :
    evenInterleavedBlock n =
      (Finset.Ico (n * (n + 1)) ((n + 1) * (n + 2))).map
        ⟨fun k ↦ 2 * k, fun _ _ h ↦ by dsimp at h; omega⟩ := rfl

@[simp, grind =]
theorem mem_evenInterleavedBlock_iff {n x : ℕ} :
    x ∈ evenInterleavedBlock n ↔
      ∃ k, n * (n + 1) ≤ k ∧ k < (n + 1) * (n + 2) ∧ 2 * k = x := by
  simp only [evenInterleavedBlock_def, Finset.mem_map, Finset.mem_Ico]
  exact ⟨fun ⟨k, ⟨h1, h2⟩, hx⟩ ↦ ⟨k, h1, h2, hx⟩, fun ⟨k, h1, h2, hx⟩ ↦ ⟨k, ⟨h1, h2⟩, hx⟩⟩

@[simp]
theorem card_evenInterleavedBlock (n : ℕ) : (evenInterleavedBlock n).card = 2 * n + 2 := by
  rw [evenInterleavedBlock_def, Finset.card_map, Nat.card_Ico]
  have h : (n + 1) * (n + 2) = n * (n + 1) + (2 * n + 2) := by ring
  omega

/-- The odd-doubled coordinate block $\bar{I}^1_n = \{2k + 1 : n^2 \le k < (n + 1)^2\}$ of
cardinality `2 * n + 1`. -/
@[expose] def oddInterleavedBlock (n : ℕ) : Finset ℕ :=
  (Finset.Ico (n ^ 2) ((n + 1) ^ 2)).map
    ⟨fun k ↦ 2 * k + 1, fun _ _ h ↦ by dsimp at h; omega⟩

lemma oddInterleavedBlock_def (n : ℕ) :
    oddInterleavedBlock n =
      (Finset.Ico (n ^ 2) ((n + 1) ^ 2)).map
        ⟨fun k ↦ 2 * k + 1, fun _ _ h ↦ by dsimp at h; omega⟩ := rfl

@[simp, grind =]
theorem mem_oddInterleavedBlock_iff {n x : ℕ} :
    x ∈ oddInterleavedBlock n ↔
      ∃ k, n ^ 2 ≤ k ∧ k < (n + 1) ^ 2 ∧ 2 * k + 1 = x := by
  simp only [oddInterleavedBlock_def, Finset.mem_map, Finset.mem_Ico]
  exact ⟨fun ⟨k, ⟨h1, h2⟩, hx⟩ ↦ ⟨k, h1, h2, hx⟩, fun ⟨k, h1, h2, hx⟩ ↦ ⟨k, ⟨h1, h2⟩, hx⟩⟩

@[simp]
theorem card_oddInterleavedBlock (n : ℕ) : (oddInterleavedBlock n).card = 2 * n + 1 := by
  rw [oddInterleavedBlock_def, Finset.card_map, Nat.card_Ico]
  have h : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  omega

/-- Distinct even-doubled blocks `evenInterleavedBlock n` are pairwise disjoint. -/
theorem pairwise_disjoint_evenInterleavedBlock : Pairwise (Disjoint on evenInterleavedBlock) := by
  intro n m hnm
  wlog hlt : n < m generalizing n m
  · exact (this hnm.symm (lt_of_le_of_ne (le_of_not_gt hlt) hnm.symm)).symm
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨k₁, _, hk₁_hi, rfl⟩ := mem_evenInterleavedBlock_iff.mp hx₁
  obtain ⟨k₂, hk₂_lo, _, hk₂_eq⟩ := mem_evenInterleavedBlock_iff.mp hx₂
  have hkk : k₁ = k₂ := by omega
  have hle : (n + 1) * (n + 2) ≤ m * (m + 1) :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (by omega)
  omega

/-- Distinct odd-doubled blocks `oddInterleavedBlock n` are pairwise disjoint. -/
theorem pairwise_disjoint_oddInterleavedBlock : Pairwise (Disjoint on oddInterleavedBlock) := by
  intro n m hnm
  wlog hlt : n < m generalizing n m
  · exact (this hnm.symm (lt_of_le_of_ne (le_of_not_gt hlt) hnm.symm)).symm
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨k₁, _, hk₁_hi, rfl⟩ := mem_oddInterleavedBlock_iff.mp hx₁
  obtain ⟨k₂, hk₂_lo, _, hk₂_eq⟩ := mem_oddInterleavedBlock_iff.mp hx₂
  have hkk : k₁ = k₂ := by omega
  have hle : (n + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2
  omega

/-- Every even-doubled block is disjoint from every odd-doubled block by parity. -/
theorem disjoint_evenInterleavedBlock_oddInterleavedBlock (n m : ℕ) :
    Disjoint (evenInterleavedBlock n) (oddInterleavedBlock m) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨k₁, _, _, rfl⟩ := mem_evenInterleavedBlock_iff.mp hx₁
  obtain ⟨k₂, _, _, hk₂⟩ := mem_oddInterleavedBlock_iff.mp hx₂
  omega

/-- The interleaved block sequence $(\{\bar{I}^0_n, \bar{I}^1_n\})_{n \in \omega}$ placing
`evenInterleavedBlock n` at index `2 * n` and `oddInterleavedBlock n` at index `2 * n + 1`. -/
@[expose] def interleavedSmallBlock (r : ℕ) : Finset ℕ :=
  if r % 2 = 0 then evenInterleavedBlock (r / 2) else oddInterleavedBlock (r / 2)

lemma interleavedSmallBlock_def (r : ℕ) :
    interleavedSmallBlock r =
      if r % 2 = 0 then evenInterleavedBlock (r / 2) else oddInterleavedBlock (r / 2) := rfl

@[simp]
theorem interleavedSmallBlock_two_mul (n : ℕ) :
    interleavedSmallBlock (2 * n) = evenInterleavedBlock n := by
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [interleavedSmallBlock_def, hmod, hdiv]

@[simp]
theorem interleavedSmallBlock_two_mul_add_one (n : ℕ) :
    interleavedSmallBlock (2 * n + 1) = oddInterleavedBlock n := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [interleavedSmallBlock_def, hmod, hdiv]

/-- Every block `interleavedSmallBlock r` has cardinality at least `2 * (r / 2) + 1`. -/
theorem card_interleavedSmallBlock_ge (r : ℕ) :
    2 * (r / 2) + 1 ≤ (interleavedSmallBlock r).card := by
  rw [interleavedSmallBlock_def]
  split_ifs <;> simp

private lemma exists_pronic_interval (q : ℕ) :
    ∃ m : ℕ, m * (m + 1) ≤ q ∧ q < (m + 1) * (m + 2) := by
  let s := Nat.sqrt q
  have hs_lo : s * s ≤ q := Nat.sqrt_le q
  have hs_hi : q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt q
  by_cases hmid : s * (s + 1) ≤ q
  · have hlt : (s + 1) * (s + 1) < (s + 1) * (s + 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact ⟨s, hmid, hs_hi.trans hlt⟩
  · have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hs_zero : s = 0 := by omega
      rw [hs_zero] at hs_hi hmid
      omega
    refine ⟨s - 1, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hs_pos]
      exact (Nat.mul_le_mul_right s (Nat.sub_le s 1)).trans hs_lo
    · have h2 : (s - 1 + 1) * (s - 1 + 2) = s * (s + 1) := by
        rw [Nat.sub_add_cancel hs_pos, show s - 1 + 2 = s + 1 by omega]
      omega

/-- The interleaved blocks `interleavedSmallBlock` form a partition of `ℕ` into nonempty finite
sets. -/
theorem isPartition_interleavedSmallBlock : IsPartition interleavedSmallBlock := by
  rw [isPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [Function.onFun]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · simp only [interleavedSmallBlock_def, ha, hb, ↓reduceIte]
      exact pairwise_disjoint_evenInterleavedBlock fun hdiv ↦ hab (by omega)
    · simp only [interleavedSmallBlock_def, ha, hb, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte]
      exact disjoint_evenInterleavedBlock_oddInterleavedBlock _ _
    · simp only [interleavedSmallBlock_def, ha, hb, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte]
      exact (disjoint_evenInterleavedBlock_oddInterleavedBlock _ _).symm
    · simp only [interleavedSmallBlock_def, ha, hb, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte]
      exact pairwise_disjoint_oddInterleavedBlock fun hdiv ↦ hab (by omega)
  · intro r
    refine Finset.card_pos.mp ?_
    have := card_interleavedSmallBlock_ge r
    omega
  · intro x
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · obtain ⟨m, hm_lo, hm_hi⟩ := exists_pronic_interval (x / 2)
      refine ⟨2 * m, ?_⟩
      rw [interleavedSmallBlock_two_mul, mem_evenInterleavedBlock_iff]
      exact ⟨x / 2, hm_lo, hm_hi, by omega⟩
    · let m := Nat.sqrt (x / 2)
      refine ⟨2 * m + 1, ?_⟩
      rw [interleavedSmallBlock_two_mul_add_one, mem_oddInterleavedBlock_iff]
      refine ⟨x / 2, ?_, ?_, by omega⟩
      · simpa [sq] using Nat.sqrt_le (x / 2)
      · simpa [sq] using Nat.lt_succ_sqrt (x / 2)

/-! ### Balanced-split hitting families and the small witness set -/

/-- Selected `[1 / 5, 4 / 5]`-hitting family on `interleavedSmallBlock r` of relative density
`< 1 / (r / 2)^2` for `r / 2 ≥ 140`, and `∅` for `r / 2 < 140`. -/
@[expose] noncomputable def interleavedSmallHit (r : ℕ) :
    Finset (∀ _ : interleavedSmallBlock r, Bool) :=
  if hr : 140 ≤ r / 2 then
    (exists_hitting_finset_inv_sq_one_fifth_of_ge hr (interleavedSmallBlock r)
      (card_interleavedSmallBlock_ge r)).choose
  else
    ∅

lemma interleavedSmallHit_def (r : ℕ) :
    interleavedSmallHit r =
      if hr : 140 ≤ r / 2 then
        (exists_hitting_finset_inv_sq_one_fifth_of_ge hr (interleavedSmallBlock r)
          (card_interleavedSmallBlock_ge r)).choose
      else
        ∅ := rfl

/-- For `r / 2 < 140`, `interleavedSmallHit r` is empty. -/
theorem interleavedSmallHit_eq_empty_of_lt {r : ℕ} (hr : r / 2 < 140) :
    interleavedSmallHit r = ∅ := by
  rw [interleavedSmallHit_def, dite_eq_right (not_le.mpr hr)]

/-- For `r / 2 ≥ 140`, `interleavedSmallHit r` has relative density `< 1 / (r / 2)^2`. -/
theorem card_interleavedSmallHit_div_lt {r : ℕ} (hr : 140 ≤ r / 2) :
    ((interleavedSmallHit r).card : ℝ) / (2 : ℝ) ^ (interleavedSmallBlock r).card <
      1 / ((r / 2 : ℕ) : ℝ) ^ 2 := by
  rw [interleavedSmallHit_def, dite_eq_left hr]
  exact (exists_hitting_finset_inv_sq_one_fifth_of_ge hr (interleavedSmallBlock r)
    (card_interleavedSmallBlock_ge r)).choose_spec.1

/-- For `r / 2 ≥ 140`, `interleavedSmallHit r` hits all half-dense product families across splits
of `interleavedSmallBlock r` in ratio `[1 / 5, 4 / 5]`. -/
theorem hitsSplitsInRatio_interleavedSmallHit {r : ℕ} (hr : 140 ≤ r / 2) :
    HitsSplitsInRatio (1 / 5) (interleavedSmallBlock r) (interleavedSmallHit r) := by
  rw [interleavedSmallHit_def, dite_eq_left hr]
  exact (exists_hitting_finset_inv_sq_one_fifth_of_ge hr (interleavedSmallBlock r)
    (card_interleavedSmallBlock_ge r)).choose_spec.2

private lemma card_interleavedSmallHit_div_le (r : ℕ) :
    ((interleavedSmallHit r).card : ℝ) / (2 : ℝ) ^ (interleavedSmallBlock r).card ≤
      1 / ((r / 2 : ℕ) : ℝ) ^ 2 := by
  by_cases hr : 140 ≤ r / 2
  · exact (card_interleavedSmallHit_div_lt hr).le
  · rw [interleavedSmallHit_eq_empty_of_lt (lt_of_not_ge hr)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private lemma summable_of_even_odd_nonneg {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r)
    (heven : Summable (fun n ↦ f (2 * n))) (hodd : Summable (fun n ↦ f (2 * n + 1))) :
    Summable f := by
  refine summable_of_sum_range_le hf (c := ∑' n, f (2 * n) + ∑' n, f (2 * n + 1)) fun N ↦ ?_
  have hsub : Finset.range N ⊆
      (Finset.range N).image (2 * ·) ∪ (Finset.range N).image (fun n ↦ 2 * n + 1) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨r / 2, Finset.mem_range.mpr (by omega), by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨r / 2, Finset.mem_range.mpr (by omega), by omega⟩)
  calc ∑ r ∈ Finset.range N, f r
      ≤ ∑ r ∈ (Finset.range N).image (2 * ·) ∪
          (Finset.range N).image (fun n ↦ 2 * n + 1), f r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hf r
    _ = ∑ r ∈ (Finset.range N).image (2 * ·), f r +
          ∑ r ∈ (Finset.range N).image (fun n ↦ 2 * n + 1), f r := by
        refine Finset.sum_union (Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_)
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr₁
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hr₂
        omega
    _ = ∑ n ∈ Finset.range N, f (2 * n) + ∑ n ∈ Finset.range N, f (2 * n + 1) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega),
          Finset.sum_image (fun a _ b _ h ↦ by omega)]
    _ ≤ ∑' n, f (2 * n) + ∑' n, f (2 * n + 1) :=
        add_le_add (heven.sum_le_tsum _ fun n _ ↦ hf (2 * n))
          (hodd.sum_le_tsum _ fun n _ ↦ hf (2 * n + 1))

/-- `(interleavedSmallBlock, interleavedSmallHit)` is a valid small block sequence. -/
theorem isSmallBlockSeq_interleavedSmallBlock :
    IsSmallBlockSeq interleavedSmallBlock interleavedSmallHit := by
  rw [isSmallBlockSeq_iff]
  refine ⟨isPartition_interleavedSmallBlock.pairwise_disjoint, ?_⟩
  have hp2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  refine summable_of_even_odd_nonneg (fun _ ↦ by positivity) ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp2
    have hdiv : (2 * n) / 2 = n := by omega
    simpa [hdiv] using card_interleavedSmallHit_div_le (2 * n)
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp2
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simpa [hdiv] using card_interleavedSmallHit_div_le (2 * n + 1)

/-- The induced hitting family $\bar{J}^0_n$ on `evenInterleavedBlock n`. -/
@[expose] noncomputable def evenInterleavedHit (n : ℕ) :
    Finset (∀ _ : evenInterleavedBlock n, Bool) :=
  castBlockFinset (interleavedSmallBlock_two_mul n) (interleavedSmallHit (2 * n))

lemma evenInterleavedHit_def (n : ℕ) :
    evenInterleavedHit n =
      castBlockFinset (interleavedSmallBlock_two_mul n) (interleavedSmallHit (2 * n)) := rfl

/-- The induced hitting family $\bar{J}^1_n$ on `oddInterleavedBlock n`. -/
@[expose] noncomputable def oddInterleavedHit (n : ℕ) :
    Finset (∀ _ : oddInterleavedBlock n, Bool) :=
  castBlockFinset (interleavedSmallBlock_two_mul_add_one n) (interleavedSmallHit (2 * n + 1))

lemma oddInterleavedHit_def (n : ℕ) :
    oddInterleavedHit n =
      castBlockFinset (interleavedSmallBlock_two_mul_add_one n)
        (interleavedSmallHit (2 * n + 1)) := rfl

private lemma hitsSplitsInRatio_castBlockFinset {c : ℝ} {A B : Finset ℕ} (h : A = B)
    {J : Finset (∀ _ : A, Bool)} (hJ : HitsSplitsInRatio c A J) :
    HitsSplitsInRatio c B (castBlockFinset h J) := by
  subst h
  have hcast : castBlockFinset rfl J = J := rfl
  rwa [hcast]

/-- For `n ≥ 140`, `evenInterleavedHit n` satisfies `HitsSplitsInRatio (1 / 5)` on
`evenInterleavedBlock n`. -/
theorem hitsSplitsInRatio_evenInterleavedHit {n : ℕ} (hn : 140 ≤ n) :
    HitsSplitsInRatio (1 / 5) (evenInterleavedBlock n) (evenInterleavedHit n) :=
  hitsSplitsInRatio_castBlockFinset (interleavedSmallBlock_two_mul n)
    (hitsSplitsInRatio_interleavedSmallHit (by omega))

/-- For `n ≥ 140`, `oddInterleavedHit n` satisfies `HitsSplitsInRatio (1 / 5)` on
`oddInterleavedBlock n`. -/
theorem hitsSplitsInRatio_oddInterleavedHit {n : ℕ} (hn : 140 ≤ n) :
    HitsSplitsInRatio (1 / 5) (oddInterleavedBlock n) (oddInterleavedHit n) :=
  hitsSplitsInRatio_castBlockFinset (interleavedSmallBlock_two_mul_add_one n)
    (hitsSplitsInRatio_interleavedSmallHit (by omega))

/-- `(evenInterleavedBlock, evenInterleavedHit)` is a small block sequence. -/
theorem isSmallBlockSeq_evenInterleavedBlock :
    IsSmallBlockSeq evenInterleavedBlock evenInterleavedHit := by
  rw [isSmallBlockSeq_iff]
  refine ⟨pairwise_disjoint_evenInterleavedBlock, ?_⟩
  have hsub := isSmallBlockSeq_interleavedSmallBlock.summable.comp_injective
    (i := fun n : ℕ ↦ 2 * n) (fun a b (h : 2 * a = 2 * b) ↦ by omega)
  refine hsub.congr fun n ↦ ?_
  simp [Function.comp_apply, evenInterleavedHit_def]

/-- `(oddInterleavedBlock, oddInterleavedHit)` is a small block sequence. -/
theorem isSmallBlockSeq_oddInterleavedBlock :
    IsSmallBlockSeq oddInterleavedBlock oddInterleavedHit := by
  rw [isSmallBlockSeq_iff]
  refine ⟨pairwise_disjoint_oddInterleavedBlock, ?_⟩
  have hsub := isSmallBlockSeq_interleavedSmallBlock.summable.comp_injective
    (i := fun n : ℕ ↦ 2 * n + 1) (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
  refine hsub.congr fun n ↦ ?_
  simp [Function.comp_apply, oddInterleavedHit_def]

private lemma card_restrictBlock_ext_div {A B : Finset ℕ} (hAB : A ⊆ B)
    (H : Finset (∀ _ : A, Bool)) :
    ((Finset.univ.filter fun s : (∀ _ : B, Bool) ↦ restrictBlock hAB s ∈ H).card : ℝ) /
        (2 : ℝ) ^ B.card =
      (H.card : ℝ) / (2 : ℝ) ^ A.card := by
  classical
  let e : (∀ _ : B, Bool) ≃ (∀ _ : A, Bool) × (∀ _ : ↥(B \ A), Bool) :=
    { toFun := fun s ↦ (restrictBlock hAB s, restrictBlock Finset.sdiff_subset s)
      invFun := fun p i ↦
        if hi : i.1 ∈ A then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
      left_inv := fun s ↦ by
        funext i
        by_cases hi : i.1 ∈ A <;> simp [hi, restrictBlock_apply]
      right_inv := fun p ↦ by
        ext i
        · simp [restrictBlock_apply, i.2]
        · simp [restrictBlock_apply, (Finset.mem_sdiff.mp i.2).2] }
  have hbij :
      (Finset.univ.filter fun s : (∀ _ : B, Bool) ↦ restrictBlock hAB s ∈ H).card =
        (H ×ˢ (Finset.univ : Finset (∀ _ : ↥(B \ A), Bool))).card := by
    refine Finset.card_bij (fun s _ ↦ e s) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).2, Finset.mem_univ _⟩
    · intro s₁ _ s₂ _ heq
      exact e.injective heq
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      have h1 : restrictBlock hAB (e.symm p) = p.1 :=
        congr_arg Prod.fst (e.apply_symm_apply p)
      simp [h1, (Finset.mem_product.mp hp).1]
  have hle : A.card ≤ B.card := Finset.card_le_card hAB
  have hB : B.card = A.card + (B \ A).card := by
    rw [Finset.card_sdiff_of_subset hAB]
    omega
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_bool, Finset.card_univ, Fintype.card_coe]
  push_cast
  conv_lhs => rhs; rw [hB, pow_add]
  have hpos : (2 : ℝ) ^ (B \ A).card ≠ 0 := by positivity
  field_simp [hpos]

private lemma isSmallStar_limsupBlockSet_of_subset_Ico {B : ℕ → Finset ℕ}
    {H : ∀ n, Finset (∀ _ : B n, Bool)} {k : ℕ → ℕ} (hk : StrictMono k)
    (hsub : ∀ n, B n ⊆ Finset.Ico (k n) (k (n + 1)))
    (hsum : Summable (fun n ↦ ((H n).card : ℝ) / (2 : ℝ) ^ (B n).card)) :
    IsSmallStar (limsupBlockSet B H) := by
  classical
  let J : ∀ n, Finset (∀ _ : Finset.Ico (k n) (k (n + 1)), Bool) := fun n ↦
    Finset.univ.filter fun s ↦ restrictBlock (hsub n) s ∈ H n
  rw [isSmallStar_iff]
  refine ⟨k, J, hk, ?_, ?_⟩
  · exact hsum.congr fun n ↦ (card_restrictBlock_ext_div (hsub n) (H n)).symm
  · intro x hx
    rw [mem_limsupBlockSet_iff_forall_exists] at hx ⊢
    intro N
    obtain ⟨n, hn, hxn⟩ := hx N
    refine ⟨n, hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [restrictBlock_comp_restrict]

/-- The even-coordinate limsup half `limsupBlockSet evenInterleavedBlock evenInterleavedHit` is
itself a `small*` set. -/
theorem isSmallStar_limsup_evenInterleaved :
    IsSmallStar (limsupBlockSet evenInterleavedBlock evenInterleavedHit) := by
  refine isSmallStar_limsupBlockSet_of_subset_Ico
    (k := fun n ↦ 2 * (n * (n + 1)))
    (strictMono_nat_of_lt_succ fun n ↦ by
      have hlt : n * (n + 1) < (n + 1) * (n + 1 + 1) := by
        rw [Nat.mul_comm n (n + 1)]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega)
    (fun n x hx ↦ ?_)
    isSmallBlockSeq_evenInterleavedBlock.summable
  obtain ⟨k, hlo, hhi, rfl⟩ := mem_evenInterleavedBlock_iff.mp hx
  change k < (n + 1) * (n + 1 + 1) at hhi
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

/-- The odd-coordinate limsup half `limsupBlockSet oddInterleavedBlock oddInterleavedHit` is
itself a `small*` set. -/
theorem isSmallStar_limsup_oddInterleaved :
    IsSmallStar (limsupBlockSet oddInterleavedBlock oddInterleavedHit) := by
  refine isSmallStar_limsupBlockSet_of_subset_Ico
    (k := fun n ↦ 2 * n ^ 2)
    (strictMono_nat_of_lt_succ fun n ↦ by
      have hlt : n ^ 2 < (n + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)
      omega)
    (fun n x hx ↦ ?_)
    isSmallBlockSeq_oddInterleavedBlock.summable
  obtain ⟨k, hlo, hhi, rfl⟩ := mem_oddInterleavedBlock_iff.mp hx
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

/-- The small witness
$(\{\bar{I}^0_n, \bar{I}^1_n\}, \{\bar{J}^0_n, \bar{J}^1_n\})_{n \in \omega}$ separating
`smallSets` from `smallStarSets`. -/
@[expose] noncomputable def smallNotSmallStarWitness : Set (ℕ → Bool) :=
  limsupBlockSet interleavedSmallBlock interleavedSmallHit

lemma smallNotSmallStarWitness_def :
    smallNotSmallStarWitness = limsupBlockSet interleavedSmallBlock interleavedSmallHit := rfl

/-- `smallNotSmallStarWitness` equals the union of the even-coordinate and odd-coordinate limsup
sets. -/
theorem smallNotSmallStarWitness_eq_union :
    smallNotSmallStarWitness =
      limsupBlockSet evenInterleavedBlock evenInterleavedHit ∪
        limsupBlockSet oddInterleavedBlock oddInterleavedHit := by
  ext x
  simp only [smallNotSmallStarWitness_def, Set.mem_union, mem_limsupBlockSet_iff_forall_exists]
  refine ⟨fun h ↦ ?_, fun h N ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨⟨N₀, hN₀⟩, ⟨N₁, hN₁⟩⟩ := hnot
    obtain ⟨r, hr, hxr⟩ := h (2 * max N₀ N₁)
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have heq : r = 2 * (r / 2) := by omega
      rw [heq] at hxr
      have hmem : (evenInterleavedBlock (r / 2)).restrict x ∈ evenInterleavedHit (r / 2) := by
        rwa [evenInterleavedHit_def, restrict_mem_castBlockFinset]
      exact hN₀ (r / 2) (by omega) hmem
    · have heq : r = 2 * (r / 2) + 1 := by omega
      rw [heq] at hxr
      have hmem : (oddInterleavedBlock (r / 2)).restrict x ∈ oddInterleavedHit (r / 2) := by
        rwa [oddInterleavedHit_def, restrict_mem_castBlockFinset]
      exact hN₁ (r / 2) (by omega) hmem
  · rcases h with h₀ | h₁
    · obtain ⟨n, hn, hxn⟩ := h₀ N
      rw [evenInterleavedHit_def, restrict_mem_castBlockFinset] at hxn
      exact ⟨2 * n, by omega, hxn⟩
    · obtain ⟨n, hn, hxn⟩ := h₁ N
      rw [oddInterleavedHit_def, restrict_mem_castBlockFinset] at hxn
      exact ⟨2 * n + 1, by omega, hxn⟩

/-- `smallNotSmallStarWitness` is a small set. -/
theorem isSmall_smallNotSmallStarWitness : IsSmall smallNotSmallStarWitness :=
  isSmall_iff.mpr ⟨interleavedSmallBlock, interleavedSmallHit,
    isSmallBlockSeq_interleavedSmallBlock, Set.Subset.rfl⟩

/-- `smallNotSmallStarWitness` belongs to `smallSets`. -/
theorem smallNotSmallStarWitness_mem_smallSets : smallNotSmallStarWitness ∈ smallSets :=
  mem_smallSets_iff.mpr isSmall_smallNotSmallStarWitness

/-- `smallNotSmallStarWitness` has `cantorUniformMeasure` zero. -/
theorem smallNotSmallStarWitness_mem_cantorNullSets :
    smallNotSmallStarWitness ∈ cantorNullSets :=
  isSmall_smallNotSmallStarWitness.mem_cantorNullSets

/-! ### Balanced cutpoint splitting for interleaved blocks -/

/-- Exact cardinality of the initial-segment intersection `evenInterleavedBlock m ∩ [0, K)`. -/
theorem card_evenInterleavedBlock_inter_Ico_zero (m K : ℕ) :
    (evenInterleavedBlock m ∩ Finset.Ico 0 K).card =
      min ((m + 1) * (m + 2)) ((K + 1) / 2) - m * (m + 1) := by
  have heq :
      evenInterleavedBlock m ∩ Finset.Ico 0 K =
        (Finset.Ico (m * (m + 1)) (min ((m + 1) * (m + 2)) ((K + 1) / 2))).map
          ⟨fun k ↦ 2 * k, fun _ _ h ↦ by dsimp at h; omega⟩ := by
    ext x
    simp only [Finset.mem_inter, mem_evenInterleavedBlock_iff, Finset.mem_Ico, Nat.zero_le,
      true_and, Finset.mem_map, lt_min_iff]
    refine ⟨fun ⟨⟨k, h1, h2, hkx⟩, hxK⟩ ↦ ⟨k, ⟨h1, h2, by omega⟩, hkx⟩,
      fun ⟨k, ⟨h1, h2, hkK⟩, hkx⟩ ↦ ⟨⟨k, h1, h2, hkx⟩, by change 2 * k = x at hkx; omega⟩⟩
  rw [heq, Finset.card_map, Nat.card_Ico]

/-- Exact cardinality of the initial-segment intersection `oddInterleavedBlock n ∩ [0, K)`. -/
theorem card_oddInterleavedBlock_inter_Ico_zero (n K : ℕ) :
    (oddInterleavedBlock n ∩ Finset.Ico 0 K).card =
      min ((n + 1) ^ 2) (K / 2) - n ^ 2 := by
  have heq :
      oddInterleavedBlock n ∩ Finset.Ico 0 K =
        (Finset.Ico (n ^ 2) (min ((n + 1) ^ 2) (K / 2))).map
          ⟨fun k ↦ 2 * k + 1, fun _ _ h ↦ by dsimp at h; omega⟩ := by
    ext x
    simp only [Finset.mem_inter, mem_oddInterleavedBlock_iff, Finset.mem_Ico, Nat.zero_le,
      true_and, Finset.mem_map, lt_min_iff]
    refine ⟨fun ⟨⟨k, h1, h2, hkx⟩, hxK⟩ ↦ ⟨k, ⟨h1, h2, by omega⟩, hkx⟩,
      fun ⟨k, ⟨h1, h2, hkK⟩, hkx⟩ ↦ ⟨⟨k, h1, h2, hkx⟩, by change 2 * k + 1 = x at hkx; omega⟩⟩
  rw [heq, Finset.card_map, Nat.card_Ico]

private lemma split_ratio_bounds_of_nat {S u : Finset ℕ}
    (hlo : S.card ≤ 5 * u.card) (hhi : 5 * u.card ≤ 4 * S.card) :
    (1 : ℝ) / 5 * (S.card : ℝ) ≤ (u.card : ℝ) ∧
      (u.card : ℝ) ≤ (1 - 1 / 5) * (S.card : ℝ) := by
  have hlo' : (S.card : ℝ) ≤ 5 * (u.card : ℝ) := by exact_mod_cast hlo
  have hhi' : 5 * (u.card : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hhi
  exact ⟨by linarith, by linarith⟩

/-- Every cutpoint `K ≥ 24` splits some block `interleavedSmallBlock r` in ratio `[1 / 5, 4 / 5]`;
moreover, whenever `M * (M + 1) ≤ K / 2`, the chosen index `r` satisfies `M ≤ r / 2` and every
element of `interleavedSmallBlock r` is at least `2 * M ^ 2`. -/
theorem exists_interleavedSmallBlock_split_of_ge {K M : ℕ} (hK : 24 ≤ K)
    (hM : M * (M + 1) ≤ K / 2) :
    ∃ r : ℕ, M ≤ r / 2 ∧
      (∀ x ∈ interleavedSmallBlock r, 2 * M ^ 2 ≤ x) ∧
      (1 : ℝ) / 5 * ((interleavedSmallBlock r).card : ℝ) ≤
        ((interleavedSmallBlock r ∩ Finset.Ico 0 K).card : ℝ) ∧
      ((interleavedSmallBlock r ∩ Finset.Ico 0 K).card : ℝ) ≤
        (1 - 1 / 5) * ((interleavedSmallBlock r).card : ℝ) := by
  let q₁ := K / 2
  let q₀ := (K + 1) / 2
  have hq₁_ge : 12 ≤ q₁ := by omega
  have hq₀₁ : q₁ ≤ q₀ ∧ q₀ ≤ q₁ + 1 := ⟨by omega, by omega⟩
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_pronic_interval q₁
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> omega
  have hMm : M ≤ m := by
    by_contra hlt
    have h1 : m + 1 ≤ M := by omega
    have h2 : (m + 1) * (m + 2) ≤ M * (M + 1) := Nat.mul_le_mul h1 (by omega)
    omega
  let s := m ^ 2
  have hm_pronic : m * (m + 1) = s + m := by ring
  have hm1_sq : (m + 1) ^ 2 = s + 2 * m + 1 := by ring
  have hm1_pronic : (m + 1) * (m + 2) = s + 3 * m + 2 := by ring
  have hm2_sq : (m + 2) ^ 2 = s + 4 * m + 4 := by ring
  have hq₀_le : q₀ ≤ (m + 1) * (m + 2) := by omega
  let a₀ := q₀ - m * (m + 1)
  have ha₀_eq : a₀ = q₀ - (s + m) := by rw [← hm_pronic]
  have ha₀_card : (evenInterleavedBlock m ∩ Finset.Ico 0 K).card = a₀ := by
    rw [card_evenInterleavedBlock_inter_Ico_zero, min_eq_right hq₀_le]
  by_cases hlow : 2 * m + 2 ≤ 5 * a₀
  · by_cases hhigh : 5 * a₀ ≤ 4 * (2 * m + 2)
    · refine ⟨2 * m, by omega, ?_, ?_⟩
      · intro x hx
        rw [interleavedSmallBlock_two_mul, mem_evenInterleavedBlock_iff] at hx
        obtain ⟨k, hk_lo, _, rfl⟩ := hx
        have hM2 : M ^ 2 ≤ m * (m + 1) :=
          (sq M).trans_le (Nat.mul_le_mul hMm (by omega))
        omega
      · rw [interleavedSmallBlock_two_mul]
        exact split_ratio_bounds_of_nat
          (by rw [card_evenInterleavedBlock, ha₀_card]; exact hlow)
          (by rw [card_evenInterleavedBlock, ha₀_card]; exact hhigh)
    · push Not at hhigh
      have hq₁_hi' : q₁ < (m + 2) ^ 2 := by omega
      have ha₁'_card :
          (oddInterleavedBlock (m + 1) ∩ Finset.Ico 0 K).card = q₁ - (m + 1) ^ 2 := by
        rw [card_oddInterleavedBlock_inter_Ico_zero, min_eq_right hq₁_hi'.le]
      have ha₁'_lo : 2 * (m + 1) + 1 ≤ 5 * (q₁ - (m + 1) ^ 2) := by omega
      have ha₁'_hi : 5 * (q₁ - (m + 1) ^ 2) ≤ 4 * (2 * (m + 1) + 1) := by omega
      refine ⟨2 * (m + 1) + 1, by omega, ?_, ?_⟩
      · intro x hx
        rw [interleavedSmallBlock_two_mul_add_one, mem_oddInterleavedBlock_iff] at hx
        obtain ⟨k, hk_lo, _, rfl⟩ := hx
        have hM2 : M ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · rw [interleavedSmallBlock_two_mul_add_one]
        exact split_ratio_bounds_of_nat
          (by rw [card_oddInterleavedBlock, ha₁'_card]; exact ha₁'_lo)
          (by rw [card_oddInterleavedBlock, ha₁'_card]; exact ha₁'_hi)
  · push Not at hlow
    have hq₁_hi : q₁ < (m + 1) ^ 2 := by omega
    have ha₁_card : (oddInterleavedBlock m ∩ Finset.Ico 0 K).card = q₁ - m ^ 2 := by
      rw [card_oddInterleavedBlock_inter_Ico_zero, min_eq_right hq₁_hi.le]
    have ha₁_lo : 2 * m + 1 ≤ 5 * (q₁ - m ^ 2) := by
      change 2 * m + 1 ≤ 5 * (q₁ - s)
      omega
    have ha₁_hi : 5 * (q₁ - m ^ 2) ≤ 4 * (2 * m + 1) := by
      change 5 * (q₁ - s) ≤ 4 * (2 * m + 1)
      omega
    refine ⟨2 * m + 1, by omega, ?_, ?_⟩
    · intro x hx
      rw [interleavedSmallBlock_two_mul_add_one, mem_oddInterleavedBlock_iff] at hx
      obtain ⟨k, hk_lo, _, rfl⟩ := hx
      have hM2 : M ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hMm 2
      omega
    · rw [interleavedSmallBlock_two_mul_add_one]
      exact split_ratio_bounds_of_nat
        (by rw [card_oddInterleavedBlock, ha₁_card]; exact ha₁_lo)
        (by rw [card_oddInterleavedBlock, ha₁_card]; exact ha₁_hi)

/-- Every cutpoint `K ≥ 24` splits some block `interleavedSmallBlock r` in ratio
`[1 / 5, 4 / 5]`. -/
theorem exists_interleavedSmallBlock_split {K : ℕ} (hK : 24 ≤ K) :
    ∃ r : ℕ,
      (1 : ℝ) / 5 * ((interleavedSmallBlock r).card : ℝ) ≤
        ((interleavedSmallBlock r ∩ Finset.Ico 0 K).card : ℝ) ∧
      ((interleavedSmallBlock r ∩ Finset.Ico 0 K).card : ℝ) ≤
        (1 - 1 / 5) * ((interleavedSmallBlock r).card : ℝ) := by
  obtain ⟨r, _, _, hlo, hhi⟩ := exists_interleavedSmallBlock_split_of_ge (M := 0) hK (by simp)
  exact ⟨r, hlo, hhi⟩

/-! ### Interval coarsening and main theorem $\mathcal{S}^\star \subsetneq \mathcal{S}$ -/

private lemma isPartition_Ico_of_strictMono {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf : StrictMono f) :
    IsPartition (fun s ↦ Finset.Ico (f s) (f (s + 1))) := by
  classical
  rw [isPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    wlog hlt : s < t generalizing s t
    · exact (this hst.symm (lt_of_le_of_ne (le_of_not_gt hlt) hst.symm)).symm
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_Ico] at hx₁ hx₂
    have hle : f (s + 1) ≤ f t := hf.monotone (Nat.succ_le_of_lt hlt)
    omega
  · intro s
    exact ⟨f s, Finset.mem_Ico.mpr ⟨le_rfl, hf (Nat.lt_succ_self s)⟩⟩
  · intro x
    have hex : ∃ m : ℕ, x < f m :=
      ⟨x + 1, lt_of_lt_of_le (Nat.lt_succ_self x) (hf.id_le (x + 1))⟩
    let m := Nat.find hex
    have hm_lt : x < f m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, hf0] at hm_lt
      omega
    refine ⟨m - 1, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · exact le_of_not_gt (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) zero_lt_one))
    · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)]

private lemma biUnion_Ico_eq_Ico {k : ℕ → ℕ} (hk : StrictMono k) {A B : ℕ} (hAB : A ≤ B) :
    (Finset.Ico A B).biUnion (fun l ↦ Finset.Ico (k l) (k (l + 1))) =
      Finset.Ico (k A) (k B) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    have hsplit : Finset.Ico A (B + 1) = Finset.Ico A B ∪ {B} := by
      ext l
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hsplit, Finset.union_biUnion, ih, Finset.singleton_biUnion]
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico]
    have h1 : k A ≤ k B := hk.monotone hAB
    have h2 : k B < k (B + 1) := hk (Nat.lt_succ_self B)
    omega

private lemma groupedBlock_Ico_eq {k d : ℕ → ℕ} (hk : StrictMono k) (hd : StrictMono d)
    (s : ℕ) :
    groupedBlock (fun l ↦ Finset.Ico (k l) (k (l + 1)))
        (fun s ↦ Finset.Ico (d s) (d (s + 1))) s =
      Finset.Ico (k (d s)) (k (d (s + 1))) :=
  biUnion_Ico_eq_Ico hk (hd.monotone (Nat.le_succ s))

private noncomputable def coarsenStepData (k : ℕ → ℕ) (hk : StrictMono k) (p : ℕ × ℕ) :
    {q : ℕ × ℕ × ℕ //
      p.1 < q.1 ∧ q.1 < q.2.1 ∧
      140 ≤ q.2.2 / 2 ∧ p.2 ≤ q.2.2 ∧
      (∀ x ∈ interleavedSmallBlock q.2.2, k p.1 ≤ x ∧ x < k q.2.1) ∧
      (1 : ℝ) / 5 * ((interleavedSmallBlock q.2.2).card : ℝ) ≤
        ((interleavedSmallBlock q.2.2 ∩ Finset.Ico 0 (k q.1)).card : ℝ) ∧
      ((interleavedSmallBlock q.2.2 ∩ Finset.Ico 0 (k q.1)).card : ℝ) ≤
        (1 - 1 / 5) * ((interleavedSmallBlock q.2.2).card : ℝ)} := by
  let M : ℕ := max 140 (max p.2 (k p.1))
  let d₁ : ℕ := max (p.1 + 1) (2 * (M * (M + 1)))
  have hp_lt_d₁ : p.1 < d₁ := lt_of_lt_of_le (Nat.lt_succ_self p.1) (le_max_left _ _)
  have hM_ge140 : 140 ≤ M := le_max_left _ _
  have hd₁_ge : 2 * (M * (M + 1)) ≤ k d₁ := (le_max_right _ _).trans (hk.id_le d₁)
  have hK_ge24 : 24 ≤ k d₁ := by
    have hprod : 140 * 141 ≤ M * (M + 1) := Nat.mul_le_mul hM_ge140 (by omega)
    omega
  have hM_pronic : M * (M + 1) ≤ k d₁ / 2 := by omega
  let hsplit := exists_interleavedSmallBlock_split_of_ge hK_ge24 hM_pronic
  let r₀ : ℕ := hsplit.choose
  have hr₀ := hsplit.choose_spec
  let d₂ : ℕ := max (d₁ + 1) ((interleavedSmallBlock r₀).sup id + 1)
  have hp2_le_r₀ : p.2 ≤ r₀ := by
    have hM_ge_p2 : p.2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hr_div : M ≤ r₀ / 2 := hr₀.1
    omega
  have hx_bounds : ∀ x ∈ interleavedSmallBlock r₀, k p.1 ≤ x ∧ x < k d₂ := fun x hx ↦ by
    have hM_ge_kp : k p.1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hM_sq : M ≤ M ^ 2 := Nat.le_self_pow (by omega) M
    have hx_lo : 2 * M ^ 2 ≤ x := hr₀.2.1 x hx
    have hx_sup : x ≤ (interleavedSmallBlock r₀).sup id := Finset.le_sup (f := id) hx
    have hd₂_gt : (interleavedSmallBlock r₀).sup id < k d₂ :=
      lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans (hk.id_le d₂))
    exact ⟨by omega, lt_of_le_of_lt hx_sup hd₂_gt⟩
  exact ⟨(d₁, d₂, r₀), hp_lt_d₁, lt_of_lt_of_le (Nat.lt_succ_self d₁) (le_max_left _ _),
    hM_ge140.trans hr₀.1, hp2_le_r₀, hx_bounds, hr₀.2.2.1, hr₀.2.2.2⟩

private lemma exists_coarsened_interval_split_seq {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ (d idx : ℕ → ℕ),
      d 0 = 0 ∧ StrictMono d ∧ StrictMono idx ∧
      (∀ t, 140 ≤ idx t / 2) ∧
      (∀ t x, x ∈ interleavedSmallBlock (idx t) →
        k (d (2 * t)) ≤ x ∧ x < k (d (2 * t + 2))) ∧
      (∀ t,
        (1 : ℝ) / 5 * ((interleavedSmallBlock (idx t)).card : ℝ) ≤
          ((interleavedSmallBlock (idx t) ∩ Finset.Ico 0 (k (d (2 * t + 1)))).card : ℝ) ∧
        ((interleavedSmallBlock (idx t) ∩ Finset.Ico 0 (k (d (2 * t + 1)))).card : ℝ) ≤
          (1 - 1 / 5) * ((interleavedSmallBlock (idx t)).card : ℝ)) := by
  let st : ℕ → ℕ × ℕ :=
    Nat.rec (0, 0) fun _ p ↦
      let step := coarsenStepData k hk p
      (step.1.2.1, step.1.2.2 + 1)
  let d : ℕ → ℕ := fun s ↦
    if s % 2 = 0 then (st (s / 2)).1 else (coarsenStepData k hk (st (s / 2))).1.1
  let idx : ℕ → ℕ := fun t ↦ (coarsenStepData k hk (st t)).1.2.2
  have hd_even : ∀ t, d (2 * t) = (st t).1 := fun t ↦ by
    have hmod : (2 * t) % 2 = 0 := by omega
    have hdiv : (2 * t) / 2 = t := by omega
    simp [d, hmod, hdiv]
  have hd_odd : ∀ t, d (2 * t + 1) = (coarsenStepData k hk (st t)).1.1 := fun t ↦ by
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    have hdiv : (2 * t + 1) / 2 = t := by omega
    simp only [d, hmod, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte]
    rw [hdiv]
  have hd_even_succ : ∀ t, d (2 * t + 2) = (coarsenStepData k hk (st t)).1.2.1 := fun t ↦ by
    change d (2 * (t + 1)) = _
    rw [hd_even (t + 1)]
  refine ⟨d, idx, hd_even 0, ?_, ?_, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun s ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · have heq : s = 2 * (s / 2) := by omega
      rw [heq, hd_even, hd_odd]
      exact (coarsenStepData k hk (st (s / 2))).2.1
    · have heq : s = 2 * (s / 2) + 1 := by omega
      rw [heq, hd_odd, show 2 * (s / 2) + 1 + 1 = 2 * (s / 2) + 2 by omega, hd_even_succ]
      exact (coarsenStepData k hk (st (s / 2))).2.2.1
  · refine strictMono_nat_of_lt_succ fun t ↦ ?_
    have hge : (st (t + 1)).2 ≤ idx (t + 1) :=
      (coarsenStepData k hk (st (t + 1))).2.2.2.2.1
    change idx t + 1 ≤ idx (t + 1) at hge
    omega
  · exact fun t ↦ (coarsenStepData k hk (st t)).2.2.2.1
  · intro t x hx
    rw [hd_even, hd_even_succ]
    exact (coarsenStepData k hk (st t)).2.2.2.2.2.1 x hx
  · intro t
    rw [hd_odd]
    exact ⟨(coarsenStepData k hk (st t)).2.2.2.2.2.2.1,
      (coarsenStepData k hk (st t)).2.2.2.2.2.2.2⟩

/-- The small set `smallNotSmallStarWitness` is not small$^\star$. -/
theorem not_isSmallStar_smallNotSmallStarWitness : ¬ IsSmallStar smallNotSmallStarWitness := by
  intro hstar
  obtain ⟨k, J, hk0, hk, hsum, hsub⟩ := isSmallStar_iff_zero.mp hstar
  let I : ℕ → Finset ℕ := fun l ↦ Finset.Ico (k l) (k (l + 1))
  have hIJ : IsSmallBlockSeq I J := by
    rw [isSmallBlockSeq_iff]
    exact ⟨(isPartition_Ico_of_strictMono hk0 hk).pairwise_disjoint, hsum⟩
  obtain ⟨d, idx, hd0, hd, hidx, hidx_ge, hbounds, hsplit⟩ :=
    exists_coarsened_interval_split_seq hk
  let a : ℕ → Finset ℕ := fun s ↦ Finset.Ico (d s) (d (s + 1))
  have ha : IsPartition a := isPartition_Ico_of_strictMono hd0 hd
  let I' : ℕ → Finset ℕ := groupedBlock I a
  let J' : ∀ s, Finset (∀ _ : I' s, Bool) := groupedFinset I J a
  have hIJ' : IsSmallBlockSeq I' J' := isSmallBlockSeq_grouped hIJ ha
  have hI'_eq : ∀ s, I' s = Finset.Ico (k (d s)) (k (d (s + 1))) :=
    groupedBlock_Ico_eq hk hd
  have hsub' :
      limsupBlockSet interleavedSmallBlock interleavedSmallHit ⊆ limsupBlockSet I' J' := by
    rw [limsupBlockSet_grouped_eq ha, ← smallNotSmallStarWitness_def]
    exact hsub
  refine not_limsupBlockSet_subset_of_split_blocks_sdiff
    isSmallBlockSeq_interleavedSmallBlock hIJ' hidx
    (m₀ := fun t ↦ 2 * t) (m₁ := fun t ↦ 2 * t + 1)
    (fun _ ↦ by omega)
    (Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun t ht ↦ by omega⟩)
    (Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun t ht ↦ by omega⟩)
    (fun t x hx ↦ ?_)
    (fun t B₀ B₁ hB₀ hB₁ ↦ ?_)
    hsub'
  · obtain ⟨hx_lo, hx_hi⟩ := hbounds t x hx
    rw [Finset.mem_union, hI'_eq (2 * t), hI'_eq (2 * t + 1), Finset.mem_Ico, Finset.mem_Ico]
    by_cases hmid : x < k (d (2 * t + 1))
    · exact Or.inl ⟨hx_lo, hmid⟩
    · exact Or.inr ⟨Nat.le_of_not_lt hmid, hx_hi⟩
  · have hinter_eq :
        interleavedSmallBlock (idx t) ∩ I' (2 * t) =
          interleavedSmallBlock (idx t) ∩ Finset.Ico 0 (k (d (2 * t + 1))) := by
      ext x
      simp only [Finset.mem_inter, hI'_eq (2 * t), Finset.mem_Ico, Nat.zero_le, true_and]
      refine ⟨fun ⟨hx, _, hlt⟩ ↦ ⟨hx, hlt⟩,
        fun ⟨hx, hlt⟩ ↦ ⟨hx, (hbounds t x hx).1, hlt⟩⟩
    obtain ⟨hlo, hhi⟩ := hsplit t
    rw [← hinter_eq] at hlo hhi
    exact hitsSplitsInRatio_interleavedSmallHit (hidx_ge t)
      (interleavedSmallBlock (idx t) ∩ I' (2 * t)) Finset.inter_subset_left B₀ B₁
      hlo hhi hB₀ hB₁

/-- `smallNotSmallStarWitness` does not belong to `smallStarSets`. -/
theorem smallNotSmallStarWitness_notMem_smallStarSets :
    smallNotSmallStarWitness ∉ smallStarSets :=
  not_isSmallStar_smallNotSmallStarWitness

/-- There exists a small subset of Cantor space `ℕ → Bool` that is not small$^\star$. -/
theorem exists_isSmall_not_isSmallStar :
    ∃ X : Set (ℕ → Bool), IsSmall X ∧ ¬ IsSmallStar X :=
  ⟨smallNotSmallStarWitness, isSmall_smallNotSmallStarWitness,
    not_isSmallStar_smallNotSmallStarWitness⟩

/-- Not every small set is small$^\star$: the family $\mathcal{S}^\star$ of small$^\star$ sets is
a strict subset of the family $\mathcal{S}$ of small sets ($\mathcal{S}^\star \subsetneq
\mathcal{S}$). -/
theorem smallStarSets_ssubset_smallSets : smallStarSets ⊂ smallSets :=
  ⟨smallStarSets_subset_smallSets, fun hsub ↦
    smallNotSmallStarWitness_notMem_smallStarSets (hsub smallNotSmallStarWitness_mem_smallSets)⟩

/-- `IsSmallStar` is not closed under binary unions: the even-coordinate and odd-coordinate halves
of `smallNotSmallStarWitness` are both `IsSmallStar`, whereas their union is not. -/
theorem not_forall_isSmallStar_union :
    ¬ ∀ X Y : Set (ℕ → Bool), IsSmallStar X → IsSmallStar Y → IsSmallStar (X ∪ Y) := by
  intro hunion
  have h := hunion _ _ isSmallStar_limsup_evenInterleaved isSmallStar_limsup_oddInterleaved
  rw [← smallNotSmallStarWitness_eq_union] at h
  exact not_isSmallStar_smallNotSmallStarWitness h

/-- `smallStarSets` is a strict subset of `idealSum smallStarSets smallStarSets`. -/
theorem smallStarSets_ssubset_idealSum_smallStarSets :
    smallStarSets ⊂ idealSum smallStarSets smallStarSets := by
  refine ⟨subset_idealSum_left ⟨∅, empty_mem_smallStarSets⟩, fun hsub ↦ ?_⟩
  have hmem : smallNotSmallStarWitness ∈ idealSum smallStarSets smallStarSets :=
    mem_idealSum_iff.mpr ⟨_, isSmallStar_limsup_evenInterleaved,
      _, isSmallStar_limsup_oddInterleaved, smallNotSmallStarWitness_eq_union.subset⟩
  exact smallNotSmallStarWitness_notMem_smallStarSets (hsub hmem)

end Papers.arxiv_1805_02703
