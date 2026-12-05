module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lemire, "Fast Random Integer
   Generation in an Interval", arXiv:1805.10941v1, https://arxiv.org/abs/1805.10941v1, DOI:
   https://doi.org/10.1145/3230636. Original paper copyright (c) 2018 Daniel Lemire, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fisher-Yates Shuffle, Buffered Fisher-Yates Shuffle, and Reservoir Sampling

This module formalizes Algorithms 1, 2, and 6 of Daniel Lemire, *Fast Random Integer Generation in
an Interval* (`arXiv:1805.10941`):

- **Algorithm 1** (`algo:knuthshuffle`, `main.tex:154-163`): Fisher-Yates random shuffle.
- **Algorithm 6** (`algo:bufferedknuthshuffle`, `main.tex:633-655`): Buffered Fisher-Yates random
  shuffle, proved distributionally identical to Algorithm 1 and using the exact same number of
  random index draws (`main.tex:625-627`).
- **Algorithm 2** (`algo:reservoirsampling`, `main.tex:166-183`): Reservoir sampling, proved to
  return `k` distinct elements from an `n`-element array with all `n.choose k` subsets equiprobable.

## Main definitions

- `Papers.arxiv_1805_10941.fisherYatesPMF`,
  `Papers.arxiv_1805_10941.fisherYatesArrayPMF`: Algorithm 1 permutation and array distributions.
- `Papers.arxiv_1805_10941.bufferedFisherYatesPMF`,
  `Papers.arxiv_1805_10941.bufferedFisherYatesRandomCount`: Algorithm 6 buffered permutation
  distribution and random-index draw count.
- `Papers.arxiv_1805_10941.reservoirIndicesPMF`,
  `Papers.arxiv_1805_10941.reservoirArrayPMF`: Algorithm 2 reservoir index and array
  distributions.

## Main results

- `Papers.arxiv_1805_10941.fisherYatesPMF_eq_uniform`,
  `Papers.arxiv_1805_10941.fisherYatesPMF_apply`: Algorithm 1 produces every permutation in
  `Equiv.Perm (Fin n)` with equal probability `(n!)⁻¹`.
- `Papers.arxiv_1805_10941.bufferedFisherYatesPMF_eq_fisherYatesPMF`,
  `Papers.arxiv_1805_10941.bufferedFisherYatesPMF_eq_uniform`,
  `Papers.arxiv_1805_10941.bufferedFisherYatesRandomCount_eq`: Algorithm 6 is equivalent to
  Algorithm 1 and draws the exact same number `n - 1` of random indices.
- `Papers.arxiv_1805_10941.reservoirIndicesPMF_support_valid`,
  `Papers.arxiv_1805_10941.reservoirIndicesPMF_map_image`,
  `Papers.arxiv_1805_10941.reservoirArrayPMF_map_image_of_injective`: Algorithm 2 selects `k`
  distinct elements and makes all `n.choose k` subsets equiprobable.
-/

public section

open scoped ENNReal
open Cslib.Probability

namespace Papers.arxiv_1805_10941

/-! ### Algorithm 1: Fisher-Yates random shuffle (`algo:knuthshuffle`, `main.tex:154-163`) -/

/-- Descending loop of Algorithm 1 (`algo:knuthshuffle`, `main.tex:157-160`): for `i` down to `1`,
draw `j` uniformly in `[0, i]` (`Fin (i + 1)`) and exchange positions `i` and `j`. -/
noncomputable def fisherYatesLoop (n : ℕ) :
    (i : ℕ) → i < n → Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n))
  | 0, _, σ => PMF.pure σ
  | i + 1, hi, σ =>
    (PMF.uniformOfFintype (Fin (i + 2))).bind fun j =>
      fisherYatesLoop n i (by omega) (σ * Equiv.swap ⟨i + 1, hi⟩ ⟨j.val, by omega⟩)

/-- Algorithm 1 (`algo:knuthshuffle`, `main.tex:154-163`): Fisher-Yates random shuffle returning
a random permutation of `Fin n`. -/
noncomputable def fisherYatesPMF : (n : ℕ) → PMF (Equiv.Perm (Fin n))
  | 0 => PMF.pure 1
  | m + 1 => fisherYatesLoop (m + 1) m (Nat.lt_succ_self m) 1

/-- Algorithm 1 applied to an array `A : Fin n → α` (permuting indices via `σ`). -/
noncomputable def fisherYatesArrayPMF {α : Type*} {n : ℕ} (A : Fin n → α) : PMF (Fin n → α) :=
  (fisherYatesPMF n).map (fun σ : Equiv.Perm (Fin n) => fun x => A (σ x))

/-- Number of random indices drawn by Algorithm 1 on an array of length `n` (`n - 1`). -/
def fisherYatesRandomCount (n : ℕ) : ℕ :=
  n - 1

/-- Permutations of `Fin n` that fix all indices strictly greater than `i`. -/
private abbrev PrefixPerm (n i : ℕ) :=
  { τ : Equiv.Perm (Fin n) // ∀ k : Fin n, i < k.val → τ k = k }

private instance prefixPermNonempty (n i : ℕ) : Nonempty (PrefixPerm n i) :=
  ⟨⟨1, fun _ _ => rfl⟩⟩

/-- Left-multiplication equivariance of `fisherYatesLoop`. -/
private theorem fisherYatesLoop_mul_left (n : ℕ) :
    ∀ (i : ℕ) (hi : i < n) (σ : Equiv.Perm (Fin n)),
      fisherYatesLoop n i hi σ = (fisherYatesLoop n i hi 1).map (σ * ·)
  | 0, _, σ => by
    simp [fisherYatesLoop]
  | i + 1, hi, σ => by
    simp only [fisherYatesLoop, PMF.map_bind]
    congr 1
    funext j
    have h1 := fisherYatesLoop_mul_left n i (by omega)
      (σ * Equiv.swap ⟨i + 1, hi⟩ ⟨j.val, by omega⟩)
    have h2 := fisherYatesLoop_mul_left n i (by omega)
      (1 * Equiv.swap ⟨i + 1, hi⟩ ⟨j.val, by omega⟩)
    rw [h1, h2, PMF.map_comp]
    refine congrArg (fun f => (fisherYatesLoop n i (by omega) 1).map f) ?_
    funext τ
    simp [mul_assoc]

/-- Decomposition equivalence `Fin (i + 2) × PrefixPerm n i ≃ PrefixPerm n (i + 1)` via
`(j, τ) ↦ swap (i + 1) j * τ`. -/
private def prefixPermEquiv {n i : ℕ} (hi : i + 1 < n) :
    Fin (i + 2) × PrefixPerm n i ≃ PrefixPerm n (i + 1) where
  toFun p :=
    ⟨Equiv.swap ⟨i + 1, hi⟩ (⟨p.1.val, by omega⟩ : Fin n) * p.2.val, by
      intro k hk
      have hτk : p.2.val k = k := p.2.property k (by omega)
      have hne1 : k ≠ ⟨i + 1, hi⟩ := by
        intro h
        have hv : k.val = i + 1 := congrArg Fin.val h
        omega
      have hne2 : k ≠ (⟨p.1.val, by omega⟩ : Fin n) := by
        intro h
        have hv : k.val = p.1.val := congrArg Fin.val h
        omega
      simp [Equiv.Perm.mul_apply, hτk, Equiv.swap_apply_of_ne_of_ne hne1 hne2]⟩
  invFun π :=
    have hjlt : (π.val ⟨i + 1, hi⟩).val < i + 2 := by
      by_contra hge
      have hgt : i + 1 < (π.val ⟨i + 1, hi⟩).val := by omega
      have hfix := π.property (π.val ⟨i + 1, hi⟩) hgt
      have hinj := π.val.injective hfix
      have hval : (π.val ⟨i + 1, hi⟩).val = i + 1 := congrArg Fin.val hinj
      omega
    (⟨(π.val ⟨i + 1, hi⟩).val, hjlt⟩,
      ⟨Equiv.swap ⟨i + 1, hi⟩ (π.val ⟨i + 1, hi⟩) * π.val, by
        intro k hk
        by_cases hk1 : k = ⟨i + 1, hi⟩
        · subst hk1
          simp [Equiv.Perm.mul_apply]
        · have hgt : i + 1 < k.val := by
            have hne : k.val ≠ i + 1 := fun h => hk1 (Fin.ext h)
            omega
          have hπk : π.val k = k := π.property k hgt
          have hne2 : k ≠ π.val ⟨i + 1, hi⟩ := by
            intro h
            have := congrArg Fin.val h
            omega
          simp [Equiv.Perm.mul_apply, hπk, Equiv.swap_apply_of_ne_of_ne hk1 hne2]⟩)
  left_inv p := by
    rcases p with ⟨j, τ⟩
    have hτi : τ.val ⟨i + 1, hi⟩ = ⟨i + 1, hi⟩ := τ.property ⟨i + 1, hi⟩ (Nat.lt_succ_self i)
    have hπi :
        (Equiv.swap ⟨i + 1, hi⟩ (⟨j.val, by omega⟩ : Fin n) * τ.val) ⟨i + 1, hi⟩ =
          ⟨j.val, by omega⟩ := by
      simp [Equiv.Perm.mul_apply, hτi]
    apply Prod.ext
    · apply Fin.ext
      simpa using congrArg Fin.val hπi
    · apply Subtype.ext
      dsimp only
      rw [hπi, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  right_inv π := by
    apply Subtype.ext
    dsimp only
    have heq : (⟨(π.val ⟨i + 1, hi⟩).val, by omega⟩ : Fin n) = π.val ⟨i + 1, hi⟩ :=
      Fin.eta _ _
    rw [heq, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- After running `fisherYatesLoop` from `i` down to `1` starting at `1`, the permutation is
uniformly distributed over `PrefixPerm n i`. -/
private theorem fisherYatesLoop_eq_uniform_prefixPerm (n : ℕ) :
    ∀ (i : ℕ) (hi : i < n),
      fisherYatesLoop n i hi 1 = (PMF.uniformOfFintype (PrefixPerm n i)).map Subtype.val
  | 0, hi => by
    have huniq : ∀ τ : PrefixPerm n 0, τ = ⟨1, fun _ _ => rfl⟩ := by
      intro τ
      apply Subtype.ext
      apply Equiv.ext
      intro k
      change τ.val k = k
      by_cases hk0 : k.val = 0
      · by_contra hne
        have hpos : 0 < (τ.val k).val := by
          have : (τ.val k).val ≠ 0 := by
            intro h0
            exact hne (Fin.ext (by omega))
          omega
        have hfix := τ.property (τ.val k) hpos
        have heq := τ.val.injective hfix
        exact hne heq
      · have hpos : 0 < k.val := by omega
        exact τ.property k hpos
    ext σ
    rw [fisherYatesLoop, PMF.pure_apply, PMF.map_apply, tsum_fintype]
    have hcard1 : Fintype.card (PrefixPerm n 0) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨1, fun _ _ => rfl⟩, huniq⟩
    rw [Finset.sum_eq_single ⟨1, fun _ _ => rfl⟩]
    · simp [PMF.uniformOfFintype_apply, hcard1]
    · intro τ _ hne
      exact absurd (huniq τ) hne
    · intro h
      exact absurd (Finset.mem_univ _) h
  | i + 1, hi => by
    rw [fisherYatesLoop]
    have hstep :
        (PMF.uniformOfFintype (Fin (i + 2))).bind (fun j =>
            fisherYatesLoop n i (by omega) (1 * Equiv.swap ⟨i + 1, hi⟩ ⟨j.val, by omega⟩)) =
          ((PMF.uniformOfFintype (Fin (i + 2) × PrefixPerm n i)).map (prefixPermEquiv hi)).map
            Subtype.val := by
      rw [PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind]
      congr 1
      funext j
      rw [one_mul, fisherYatesLoop_mul_left n i (by omega),
        fisherYatesLoop_eq_uniform_prefixPerm n i (by omega), PMF.map_comp, PMF.map_comp]
      rfl
    rw [hstep, PMF.uniformOfFintype_map_equiv]

/-- Correctness of Algorithm 1 (`algo:knuthshuffle`, `main.tex:154-163`): Fisher-Yates random
shuffle produces the uniform distribution over all `n!` permutations of `Fin n`. -/
theorem fisherYatesPMF_eq_uniform (n : ℕ) :
    fisherYatesPMF n = PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
  cases n with
  | zero =>
    ext σ
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ
    simp [fisherYatesPMF, PMF.uniformOfFintype_apply]
  | succ m =>
    rw [fisherYatesPMF, fisherYatesLoop_eq_uniform_prefixPerm (m + 1) m (Nat.lt_succ_self m)]
    let e : PrefixPerm (m + 1) m ≃ Equiv.Perm (Fin (m + 1)) :=
      { toFun := Subtype.val
        invFun := fun σ => ⟨σ, fun k hk => by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact PMF.uniformOfFintype_map_equiv e

/-- Every permutation `σ : Equiv.Perm (Fin n)` is produced by Algorithm 1 with equal probability
`(n!)⁻¹` (`main.tex:162`). -/
theorem fisherYatesPMF_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    fisherYatesPMF n σ = (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  rw [fisherYatesPMF_eq_uniform, PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]

/-- For an array `A : Fin n → α` with distinct elements (`Function.Injective A`), every permuted
array `fun x => A (σ x)` occurs with equal probability `(n!)⁻¹` under Algorithm 1
(`main.tex:162`). -/
theorem fisherYatesArrayPMF_apply_of_injective {α : Type*} {n : ℕ} {A : Fin n → α}
    (hA : Function.Injective A) (σ : Equiv.Perm (Fin n)) :
    fisherYatesArrayPMF A (fun x => A (σ x)) = (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  unfold fisherYatesArrayPMF
  rw [PMF.map_apply, tsum_eq_single σ]
  · simp [fisherYatesPMF_apply]
  · intro τ hτ
    have hne : (fun x => A (σ x)) ≠ (fun x => A (τ x)) :=
      fun heq => hτ (Equiv.ext fun x => hA (congrFun heq x)).symm
    simp [hne]

/-! ### Algorithm 6: Buffered Fisher-Yates shuffle (`algo:bufferedknuthshuffle`) -/

/-- Sample a buffer `Z` of `k` independent random indices `Z_0 ∈ [0, i], Z_1 ∈ [0, i - 1], ...,
Z_{k-1} ∈ [0, i - k + 1]` (lines 4-6 of Algorithm 6, `main.tex:640-642`). -/
noncomputable def sampleSwapBatch : (i k : ℕ) → PMF (List ℕ)
  | _, 0 => PMF.pure []
  | i, k + 1 =>
    (PMF.uniformOfFintype (Fin (i + 1))).bind fun j =>
      (sampleSwapBatch (i - 1) k).map (fun zs => j.val :: zs)

/-- Apply a precomputed buffer `zs` of swap indices to permutation `σ` at descending positions
`i, i - 1, ...` (lines 7-9 of Algorithm 6, `main.tex:643-645`). -/
def applySwapBatch (n : ℕ) : (i : ℕ) → List ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | _, [], σ => σ
  | i, j :: zs, σ =>
    let σ' :=
      if hi : i < n then
        if hj : j < n then σ * Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩ else σ
      else σ
    applySwapBatch n (i - 1) zs σ'

/-- Main loop of Algorithm 6 (`algo:bufferedknuthshuffle`, `main.tex:639-652`): while `i ≥ B`,
precompute a batch of `B` random indices and then execute the `B` swaps; finally finish the
remaining `i < B` swaps one by one. -/
noncomputable def bufferedFisherYatesLoop (n B : ℕ) (hB : 0 < B) :
    (i : ℕ) → i < n → Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n))
  | i, hi, σ =>
    if hge : B ≤ i then
      (sampleSwapBatch i B).bind fun zs =>
        bufferedFisherYatesLoop n B hB (i - B) (by omega) (applySwapBatch n i zs σ)
    else
      fisherYatesLoop n i hi σ
termination_by i => i

/-- Algorithm 6 (`algo:bufferedknuthshuffle`, `main.tex:633-655`): buffered Fisher-Yates random
shuffle with positive buffer size `B`. -/
noncomputable def bufferedFisherYatesPMF (n B : ℕ) (hB : 0 < B) : PMF (Equiv.Perm (Fin n)) :=
  match n with
  | 0 => PMF.pure 1
  | m + 1 => bufferedFisherYatesLoop (m + 1) B hB m (Nat.lt_succ_self m) 1

/-- Loop random-index counter for Algorithm 6 (`main.tex:639-652`). -/
def bufferedLoopRandomCount (B : ℕ) (hB : 0 < B) : ℕ → ℕ
  | i =>
    if B ≤ i then B + bufferedLoopRandomCount B hB (i - B)
    else i
termination_by i => i

/-- Total number of random indices drawn by Algorithm 6 (`main.tex:626-627`). -/
def bufferedFisherYatesRandomCount (n B : ℕ) (hB : 0 < B) : ℕ :=
  match n with
  | 0 => 0
  | m + 1 => bufferedLoopRandomCount B hB m

/-- Key batch-coalescing lemma: precomputing a batch of `k ≤ i` random indices and then applying
the `k` swaps followed by `fisherYatesLoop` from `i - k` equals running `fisherYatesLoop` from `i`.
-/
private theorem sampleSwapBatch_bind_fisherYatesLoop (n : ℕ) :
    ∀ (k i : ℕ) (hi : i < n) (hk : k ≤ i) (σ : Equiv.Perm (Fin n)),
      (sampleSwapBatch i k).bind (fun zs =>
          fisherYatesLoop n (i - k) (by omega) (applySwapBatch n i zs σ)) =
        fisherYatesLoop n i hi σ
  | 0, i, hi, _, σ => by
    simp [sampleSwapBatch, applySwapBatch]
  | k + 1, i, hi, hk, σ => by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp only [sampleSwapBatch, PMF.bind_bind, PMF.bind_map, fisherYatesLoop]
    congr 1
    funext j
    have hj_lt : j.val < n := by omega
    have hfun :
        ((fun zs =>
            fisherYatesLoop n (m + 1 - (k + 1)) (by omega) (applySwapBatch n (m + 1) zs σ)) ∘
          fun zs => j.val :: zs) =
        fun zs =>
          fisherYatesLoop n (m - k) (by omega)
            (applySwapBatch n m zs (σ * Equiv.swap ⟨m + 1, hi⟩ ⟨j.val, hj_lt⟩)) := by
      funext zs
      simp only [Function.comp_apply, applySwapBatch, hi, hj_lt, ↓reduceDIte, Nat.add_sub_cancel]
      have hsub : m + 1 - (k + 1) = m - k := by omega
      congr 1
    rw [hfun]
    exact sampleSwapBatch_bind_fisherYatesLoop n k m (by omega) (by omega)
      (σ * Equiv.swap ⟨m + 1, hi⟩ ⟨j.val, hj_lt⟩)

/-- Loop-level equivalence between buffered and conventional Fisher-Yates (`main.tex:625-627`). -/
private theorem bufferedFisherYatesLoop_eq_fisherYatesLoop (n B : ℕ) (hB : 0 < B) :
    ∀ (i : ℕ) (hi : i < n) (σ : Equiv.Perm (Fin n)),
      bufferedFisherYatesLoop n B hB i hi σ = fisherYatesLoop n i hi σ := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi σ
    rw [bufferedFisherYatesLoop]
    split_ifs with hge
    · have hrec : ∀ zs,
          bufferedFisherYatesLoop n B hB (i - B) (by omega) (applySwapBatch n i zs σ) =
            fisherYatesLoop n (i - B) (by omega) (applySwapBatch n i zs σ) :=
        fun zs => ih (i - B) (by omega) (by omega) (applySwapBatch n i zs σ)
      simp_rw [hrec]
      exact sampleSwapBatch_bind_fisherYatesLoop n B i hi hge σ
    · rfl

/-- Exact distributional equivalence of Algorithm 6 and Algorithm 1 (`main.tex:626-627`):
for every array length `n` and positive buffer size `B`, the buffered Fisher-Yates shuffle has the
exact same permutation distribution as the conventional Fisher-Yates shuffle. -/
theorem bufferedFisherYatesPMF_eq_fisherYatesPMF (n B : ℕ) (hB : 0 < B) :
    bufferedFisherYatesPMF n B hB = fisherYatesPMF n := by
  cases n with
  | zero => rfl
  | succ m =>
    exact bufferedFisherYatesLoop_eq_fisherYatesLoop (m + 1) B hB m (Nat.lt_succ_self m) 1

/-- Unbiasedness of Algorithm 6 (`algo:bufferedknuthshuffle`): every permutation of `Fin n` is
equiprobable for any positive buffer size `B`. -/
theorem bufferedFisherYatesPMF_eq_uniform (n B : ℕ) (hB : 0 < B) :
    bufferedFisherYatesPMF n B hB = PMF.uniformOfFintype (Equiv.Perm (Fin n)) := by
  rw [bufferedFisherYatesPMF_eq_fisherYatesPMF, fisherYatesPMF_eq_uniform]

/-- Exact random-index draw count equivalence (`main.tex:626-627`): Algorithm 6 computes the exact
same number of random indices (`n - 1`) as Algorithm 1. -/
theorem bufferedFisherYatesRandomCount_eq (n B : ℕ) (hB : 0 < B) :
    bufferedFisherYatesRandomCount n B hB = fisherYatesRandomCount n := by
  have hloop : ∀ i : ℕ, bufferedLoopRandomCount B hB i = i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rw [bufferedLoopRandomCount]
      split_ifs with hge
      · rw [ih (i - B) (by omega)]
        omega
      · rfl
  cases n with
  | zero => rfl
  | succ m =>
    simp [bufferedFisherYatesRandomCount, fisherYatesRandomCount, hloop]

/-! ### Algorithm 2: Reservoir sampling (`algo:reservoirsampling`, `main.tex:166-183`) -/

/-- Single step `i` of Algorithm 2 (`algo:reservoirsampling`, `main.tex:175-178`): draw `j`
uniformly in `[0, i]` (`Fin (i + 1)`); if `j < k`, replace slot `j` of the reservoir with `i`. -/
noncomputable def reservoirStep (k i : ℕ) (R : Fin k → ℕ) : PMF (Fin k → ℕ) :=
  (PMF.uniformOfFintype (Fin (i + 1))).map fun j =>
    if h : j.val < k then Function.update R ⟨j.val, h⟩ i else R

/-- Reservoir index distribution after processing `k + d` elements (`0, ..., k + d - 1`). -/
noncomputable def reservoirLoop (k : ℕ) : ℕ → PMF (Fin k → ℕ)
  | 0 => PMF.pure (fun r : Fin k => r.val)
  | d + 1 => (reservoirLoop k d).bind (reservoirStep k (k + d))

/-- Algorithm 2 (`algo:reservoirsampling`, `main.tex:166-183`): distribution of the `k` sampled
array indices from `[0, n)` (for `k ≤ n`). -/
noncomputable def reservoirIndicesPMF (k n : ℕ) : PMF (Fin k → ℕ) :=
  reservoirLoop k (n - k)

/-- Algorithm 2 applied to an array `A : Fin n → α` (valid for `k ≤ n`, using a default when out
of range, which never occurs on the support). -/
noncomputable def reservoirArrayPMF {α : Type*} {n : ℕ} (A : Fin n → α) (k : ℕ) (default : α) :
    PMF (Fin k → α) :=
  (reservoirIndicesPMF k n).map fun R r =>
    if h : R r < n then A ⟨R r, h⟩ else default

/-- Every reservoir index assignment in the support of `reservoirLoop k d` is injective (all `k`
indices are distinct) and lies in `[0, k + d)`. -/
private theorem reservoirLoop_support_valid (k : ℕ) :
    ∀ (d : ℕ) {R : Fin k → ℕ}, R ∈ (reservoirLoop k d).support →
      Function.Injective R ∧ ∀ r : Fin k, R r < k + d
  | 0, R, hR => by
    simp only [reservoirLoop, PMF.support_pure, Set.mem_singleton_iff] at hR
    subst hR
    exact ⟨Fin.val_injective, fun r => by simp⟩
  | d + 1, R', hR' => by
    simp only [reservoirLoop, PMF.mem_support_bind_iff] at hR'
    obtain ⟨R, hR, hstep⟩ := hR'
    obtain ⟨hinj, hlt⟩ := reservoirLoop_support_valid k d hR
    simp only [reservoirStep, PMF.mem_support_map_iff] at hstep
    obtain ⟨j, _, rfl⟩ := hstep
    split_ifs with hjk
    · refine ⟨?_, ?_⟩
      · intro r₁ r₂ heq
        by_cases h1 : r₁ = ⟨j.val, hjk⟩ <;> by_cases h2 : r₂ = ⟨j.val, hjk⟩
        · exact h1.trans h2.symm
        · rw [h1, Function.update_self, Function.update_of_ne h2] at heq
          have := hlt r₂
          omega
        · rw [h2, Function.update_self, Function.update_of_ne h1] at heq
          have := hlt r₁
          omega
        · rw [Function.update_of_ne h1, Function.update_of_ne h2] at heq
          exact hinj heq
      · intro r
        by_cases hr : r = ⟨j.val, hjk⟩
        · rw [hr, Function.update_self]
          omega
        · rw [Function.update_of_ne hr]
          exact Nat.lt_succ_of_lt (hlt r)
    · exact ⟨hinj, fun r => Nat.lt_succ_of_lt (hlt r)⟩

/-- Support validity of Algorithm 2 (`main.tex:182`): for `k ≤ n`, every reservoir produced by
`reservoirIndicesPMF k n` consists of `k` distinct indices in `[0, n)`. -/
theorem reservoirIndicesPMF_support_valid {k n : ℕ} (hkn : k ≤ n) {R : Fin k → ℕ}
    (hR : R ∈ (reservoirIndicesPMF k n).support) :
    Function.Injective R ∧ ∀ r : Fin k, R r < n := by
  have h := reservoirLoop_support_valid k (n - k) hR
  rwa [Nat.add_sub_cancel' hkn] at h

/-- Binomial absorption identity `(m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k` for
`k ≤ m`. -/
private theorem sub_mul_choose_succ {m k : ℕ} :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  have h1 := Nat.choose_mul_succ_eq m k
  linarith [mul_comm (m + 1 - k) ((m + 1).choose k), mul_comm (m + 1) (m.choose k)]

/-- Nonemptiness of `(Finset.range m).powersetCard k` when `k ≤ m`. -/
theorem powersetCard_range_nonempty {k m : ℕ} (hkm : k ≤ m) :
    ((Finset.range m).powersetCard k).Nonempty := by
  refine ⟨Finset.range k, ?_⟩
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.range_mono hkm, Finset.card_range k⟩

/-- Image of `Function.update R j m` when `R : Fin k → ℕ` is injective. -/
private theorem image_update_of_injective {k m : ℕ} {R : Fin k → ℕ}
    (hinj : Function.Injective R) (j : Fin k) :
    Finset.univ.image (Function.update R j m) = insert m ((Finset.univ.image R).erase (R j)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : r = j
    · left; simp [hr]
    · right
      rw [Function.update_of_ne hr]
      exact ⟨fun heq => hr (hinj heq), r, rfl⟩
  · rintro (rfl | ⟨hne, r, rfl⟩)
    · exact ⟨j, Function.update_self j x R⟩
    · refine ⟨r, ?_⟩
      have hr : r ≠ j := fun h => hne (congrArg R h)
      exact Function.update_of_ne hr m R

/-- Single-step subset transition probability for a valid reservoir `R` when `m ∉ T`. -/
private theorem reservoirStep_image_of_not_mem {k m : ℕ} (hkm : k ≤ m) {R : Fin k → ℕ}
    (hlt : ∀ r : Fin k, R r < m) {T : Finset ℕ} (hmT : m ∉ T) :
    ((reservoirStep k m R).map (fun R' => Finset.univ.image R')) T =
      if Finset.univ.image R = T then
        ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  unfold reservoirStep
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_ite,
    Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  split_ifs with hRT
  · congr 1
    have hfilt :
        (Finset.univ.filter (fun j : Fin (m + 1) =>
            T = Finset.univ.image (if h : j.val < k then Function.update R ⟨j.val, h⟩ m else R))) =
          Finset.univ.filter (fun j : Fin (m + 1) => k ≤ j.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjk : j.val < k
      · simp only [hjk, ↓reduceDIte, Nat.not_le.mpr hjk, iff_false]
        intro heq
        apply hmT
        rw [heq, Finset.mem_image]
        exact ⟨⟨j.val, hjk⟩, Finset.mem_univ _, Function.update_self _ _ _⟩
      · simp only [hjk, ↓reduceDIte, Nat.le_of_not_lt hjk, iff_true]
        exact hRT.symm
    rw [hfilt]
    have hcard :
        (Finset.univ.filter (fun j : Fin (m + 1) => k ≤ j.val)).card = m + 1 - k := by
      have hbij :
          (Finset.univ.filter (fun j : Fin (m + 1) => k ≤ j.val)).card =
            (Finset.range (m + 1 - k)).card := by
        refine Finset.card_bij
          (fun j _ => j.val - k)
          (fun j _ => Finset.mem_range.mpr (by omega))
          (fun j₁ hj₁ j₂ hj₂ heq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            exact Fin.ext (by omega))
          (fun r hr => by
            simp only [Finset.mem_range] at hr
            exact ⟨⟨k + r, by omega⟩, by simp, by dsimp only; omega⟩)
      simpa using hbij
    exact congrArg Nat.cast hcard
  · have hempty :
        Finset.univ.filter (fun j : Fin (m + 1) =>
            T = Finset.univ.image (if h : j.val < k then Function.update R ⟨j.val, h⟩ m else R)) =
          ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ heq
      by_cases hjk : j.val < k
      · simp only [hjk, ↓reduceDIte] at heq
        apply hmT
        rw [heq, Finset.mem_image]
        exact ⟨⟨j.val, hjk⟩, Finset.mem_univ _, Function.update_self _ _ _⟩
      · simp only [hjk, ↓reduceDIte] at heq
        exact hRT heq.symm
    have _ := hlt
    rw [hempty]
    simp

/-- Single-step subset transition probability for a valid reservoir `R` when `m ∈ T` and
`T.card = k`. -/
private theorem reservoirStep_image_of_mem {k m : ℕ} {R : Fin k → ℕ}
    (hinj : Function.Injective R) (hlt : ∀ r : Fin k, R r < m)
    {T : Finset ℕ} (hTcard : T.card = k) (hmT : m ∈ T) :
    ((reservoirStep k m R).map (fun R' => Finset.univ.image R')) T =
      if T.erase m ⊆ Finset.univ.image R then ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have hmS : m ∉ Finset.univ.image R := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r
    exact (hlt r).ne
  have hScard : (Finset.univ.image R).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  unfold reservoirStep
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_ite,
    Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  split_ifs with hsub
  · have hdiff_card : ((Finset.univ.image R) \ T.erase m).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hScard, Finset.card_erase_of_mem hmT, hTcard]
      have hkpos : 0 < k := by
        rw [← hTcard]
        exact Finset.card_pos.mpr ⟨m, hmT⟩
      omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hx_mem : x ∈ (Finset.univ.image R) \ T.erase m := by
      rw [hx_eq]
      exact Finset.mem_singleton_self x
    have hx_in_img : x ∈ Finset.univ.image R := (Finset.mem_sdiff.mp hx_mem).1
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hx_in_img
    have hr₀_lt : r₀.val < m + 1 := by
      have hk_le : k ≤ m := by
        have h1 : Finset.univ.image R ⊆ Finset.range m := fun a ha => by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
          exact Finset.mem_range.mpr (hlt r)
        have h2 := Finset.card_le_card h1
        rw [hScard, Finset.card_range] at h2
        exact h2
      omega
    have hfilt :
        Finset.univ.filter (fun j : Fin (m + 1) =>
            T = Finset.univ.image (if h : j.val < k then Function.update R ⟨j.val, h⟩ m else R)) =
          {⟨r₀.val, hr₀_lt⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro heq
        by_cases hjk : j.val < k
        · simp only [hjk, ↓reduceDIte, image_update_of_injective hinj] at heq
          have hmem_erase : R ⟨j.val, hjk⟩ ∉ T.erase m := by
            intro hmem
            have : R ⟨j.val, hjk⟩ ∈ (Finset.univ.image R).erase (R ⟨j.val, hjk⟩) := by
              have h1 : R ⟨j.val, hjk⟩ ∈ T := Finset.mem_of_mem_erase hmem
              rw [heq, Finset.mem_insert] at h1
              rcases h1 with hrm | hrm
              · exact absurd hrm (hlt _).ne
              · exact hrm
            exact (Finset.mem_erase.mp this).1 rfl
          have hmem_sdiff : R ⟨j.val, hjk⟩ ∈ (Finset.univ.image R) \ T.erase m :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem R (Finset.mem_univ _), hmem_erase⟩
          rw [hx_eq, Finset.mem_singleton] at hmem_sdiff
          have hreq : (⟨j.val, hjk⟩ : Fin k) = r₀ := hinj (hmem_sdiff.trans hr₀.symm)
          exact Fin.ext (show j.val = r₀.val from congrArg Fin.val hreq)
        · simp only [hjk, ↓reduceDIte] at heq
          exact absurd (heq ▸ hmT) hmS
      · rintro rfl
        have hjk : r₀.val < k := r₀.isLt
        simp only [hjk, ↓reduceDIte, Fin.eta, image_update_of_injective hinj, hr₀]
        have herase : (Finset.univ.image R).erase x = T.erase m := by
          ext a
          constructor
          · intro ha
            obtain ⟨hax, haS⟩ := Finset.mem_erase.mp ha
            by_contra haT
            have : a ∈ (Finset.univ.image R) \ T.erase m := Finset.mem_sdiff.mpr ⟨haS, haT⟩
            rw [hx_eq, Finset.mem_singleton] at this
            exact hax this
          · intro haT
            refine Finset.mem_erase.mpr ⟨?_, hsub haT⟩
            rintro rfl
            exact (Finset.mem_sdiff.mp hx_mem).2 haT
        rw [herase, Finset.insert_erase hmT]
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_mul]
  · have hempty :
        Finset.univ.filter (fun j : Fin (m + 1) =>
            T = Finset.univ.image (if h : j.val < k then Function.update R ⟨j.val, h⟩ m else R)) =
          ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ heq
      by_cases hjk : j.val < k
      · simp only [hjk, ↓reduceDIte, image_update_of_injective hinj] at heq
        apply hsub
        intro a ha
        have haT : a ∈ T := Finset.mem_of_mem_erase ha
        have ham : a ≠ m := (Finset.mem_erase.mp ha).1
        rw [heq, Finset.mem_insert] at haT
        rcases haT with rfl | haE
        · exact absurd rfl ham
        · exact Finset.mem_of_mem_erase haE
      · simp only [hjk, ↓reduceDIte] at heq
        exact hmS (heq ▸ hmT)
    rw [hempty]
    simp

/-- Inductive uniformity invariant for Algorithm 2 (`main.tex:182`): after processing `k + d`
elements, the subset of indices held in the reservoir is uniformly distributed over all
`((k + d).choose k)` subsets of size `k` of `[0, k + d)`. -/
private theorem reservoirLoop_map_image_eq_uniform (k : ℕ) :
    ∀ d : ℕ,
      (reservoirLoop k d).map (fun R => Finset.univ.image R) =
        PMF.uniformOfFinset ((Finset.range (k + d)).powersetCard k)
          (powersetCard_range_nonempty (Nat.le_add_right k d))
  | 0 => by
    have hpc : (Finset.range (k + 0)).powersetCard k = {Finset.range k} := by
      ext S
      simp only [Nat.add_zero, Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard])
      · rintro rfl
        exact ⟨Finset.Subset.rfl, Finset.card_range k⟩
    have himg : Finset.univ.image (fun r : Fin k => r.val) = Finset.range k := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ r.isLt, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    ext T
    rw [reservoirLoop, PMF.pure_map, PMF.pure_apply, PMF.uniformOfFinset_apply, hpc, himg]
    simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, inv_one]
    by_cases h : T = Finset.range k <;> simp [h]
  | d + 1 => by
    classical
    set m := k + d with hm_def
    have hkm : k ≤ m := Nat.le_add_right k d
    have ih := reservoirLoop_map_image_eq_uniform k d
    have hm1 : k + (d + 1) = m + 1 := by omega
    ext T
    rw [reservoirLoop, PMF.map_bind, PMF.bind_apply, PMF.uniformOfFinset_apply, hm1]
    have hcard_pc : ((Finset.range (m + 1)).powersetCard k).card = (m + 1).choose k := by
      rw [Finset.card_powersetCard, Finset.card_range]
    have hcard_pc_m : ((Finset.range m).powersetCard k).card = m.choose k := by
      rw [Finset.card_powersetCard, Finset.card_range]
    have hmul_id :
        ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (m.choose k : ℝ≥0∞)⁻¹ =
          ((m + 1).choose k : ℝ≥0∞)⁻¹ := by
      have hid := sub_mul_choose_succ (m := m) (k := k)
      have hsub_pos : 0 < m + 1 - k := by omega
      have hcast :
          ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1).choose k : ℝ≥0∞) =
            ((m + 1 : ℕ) : ℝ≥0∞) * (m.choose k : ℝ≥0∞) := by
        exact_mod_cast hid
      rw [mul_assoc,
        ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ← hcast,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hsub_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hsub_pos.ne')
          (ENNReal.natCast_ne_top _),
        one_mul]
    by_cases hTmem : T ∈ (Finset.range (m + 1)).powersetCard k
    · simp only [hTmem, ↓reduceIte, hcard_pc]
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTmem
      by_cases hmT : m ∈ T
      · -- Case: `m ∈ T`
        have htsum_eq :
            (∑' R : Fin k → ℕ,
                reservoirLoop k d R *
                  ((reservoirStep k m R).map (fun R' => Finset.univ.image R')) T) =
              ∑' R : Fin k → ℕ,
                if T.erase m ⊆ Finset.univ.image R then
                  reservoirLoop k d R * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
                else 0 := by
          refine tsum_congr fun R => ?_
          by_cases hsupp : R ∈ (reservoirLoop k d).support
          · obtain ⟨hinj, hlt⟩ := reservoirLoop_support_valid k d hsupp
            rw [reservoirStep_image_of_mem hinj (by simpa [← hm_def] using hlt) hTcard hmT]
            split_ifs <;> simp
          · have h0 : reservoirLoop k d R = 0 := by
              simpa [PMF.mem_support_iff] using hsupp
            simp [h0]
        rw [htsum_eq]
        let F : Finset (Finset ℕ) :=
          ((Finset.range m).powersetCard k).filter (fun S => T.erase m ⊆ S)
        have hF_sum :
            (∑' R : Fin k → ℕ,
                if T.erase m ⊆ Finset.univ.image R then
                  reservoirLoop k d R * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
                else 0) =
              (∑ S ∈ F, ((reservoirLoop k d).map (fun R => Finset.univ.image R)) S) *
                ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_mul]
          have hterm (S : Finset ℕ) :
              ((reservoirLoop k d).map (fun R => Finset.univ.image R)) S *
                  ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ =
                ∑' R : Fin k → ℕ,
                  if S = Finset.univ.image R then
                    reservoirLoop k d R * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
                  else 0 := by
            rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
            refine tsum_congr fun R => ?_
            split_ifs <;> simp
          simp_rw [hterm]
          rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          refine tsum_congr fun R => ?_
          by_cases hsupp : R ∈ (reservoirLoop k d).support
          · obtain ⟨hinj, hlt⟩ := reservoirLoop_support_valid k d hsupp
            have hSmem : Finset.univ.image R ∈ (Finset.range m).powersetCard k := by
              rw [Finset.mem_powersetCard]
              refine ⟨fun x hx => ?_, ?_⟩
              · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_range.mpr (by simpa [← hm_def] using hlt r)
              · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
            by_cases hsub : T.erase m ⊆ Finset.univ.image R
            · simp only [hsub, ↓reduceIte]
              rw [Finset.sum_eq_single (Finset.univ.image R)]
              · simp
              · intro S _ hne; simp [hne]
              · intro hnot
                exact absurd (Finset.mem_filter.mpr ⟨hSmem, hsub⟩) hnot
            · simp only [hsub, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun S hSF => ?_
              have hne : S ≠ Finset.univ.image R := by
                intro heq
                exact hsub (heq ▸ (Finset.mem_filter.mp hSF).2)
              simp [hne]
          · have h0 : reservoirLoop k d R = 0 := by
              simpa [PMF.mem_support_iff] using hsupp
            simp [h0]
        rw [hF_sum]
        have hF_eval :
            ∑ S ∈ F, ((reservoirLoop k d).map (fun R => Finset.univ.image R)) S =
              (F.card : ℝ≥0∞) * (m.choose k : ℝ≥0∞)⁻¹ := by
          have h1 : ∀ S ∈ F,
              ((reservoirLoop k d).map (fun R => Finset.univ.image R)) S =
                (m.choose k : ℝ≥0∞)⁻¹ := fun S hSF => by
            rw [ih, PMF.uniformOfFinset_apply, ite_eq_left (Finset.mem_filter.mp hSF).1, hcard_pc_m]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have hF_card : F.card = m + 1 - k := by
          have hkpos : 0 < k := by
            rw [← hTcard]
            exact Finset.card_pos.mpr ⟨m, hmT⟩
          have hsub_range : T.erase m ⊆ Finset.range m := by
            intro x hx
            have hxT := hTsub (Finset.mem_of_mem_erase hx)
            have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
            rw [Finset.mem_range] at hxT ⊢
            omega
          have hbij : ((Finset.range m) \ T.erase m).card = F.card := by
            refine Finset.card_bij
              (fun x _ => insert x (T.erase m))
              (fun x hx => ?_)
              (fun x₁ hx₁ x₂ _ heq => ?_)
              (fun S hS => ?_)
            · obtain ⟨hxm, hxT⟩ := Finset.mem_sdiff.mp hx
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.insert_subset hxm hsub_range, ?_⟩, Finset.subset_insert x _⟩
              rw [Finset.card_insert_of_notMem hxT, Finset.card_erase_of_mem hmT, hTcard]
              omega
            · have hx₁T : x₁ ∉ T.erase m := (Finset.mem_sdiff.mp hx₁).2
              have hmem : x₁ ∈ insert x₂ (T.erase m) := heq ▸ Finset.mem_insert_self x₁ _
              rcases Finset.mem_insert.mp hmem with h12 | h1T
              · exact h12
              · exact absurd h1T hx₁T
            · have hS' := Finset.mem_filter.mp hS
              have hc1 : (S \ T.erase m).card = 1 := by
                rw [Finset.card_sdiff_of_subset hS'.2, (Finset.mem_powersetCard.mp hS'.1).2,
                  Finset.card_erase_of_mem hmT, hTcard]
                omega
              obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
              have hx_mem : x ∈ S \ T.erase m := by
                rw [hx_eq]
                exact Finset.mem_singleton_self x
              obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx_mem
              refine ⟨x, Finset.mem_sdiff.mpr ⟨(Finset.mem_powersetCard.mp hS'.1).1 hxS, hxT⟩, ?_⟩
              ext a
              rw [Finset.mem_insert]
              constructor
              · rintro (rfl | ha)
                · exact hxS
                · exact hS'.2 ha
              · intro haS
                by_cases haT : a ∈ T.erase m
                · exact Or.inr haT
                · left
                  have : a ∈ S \ T.erase m := Finset.mem_sdiff.mpr ⟨haS, haT⟩
                  rw [hx_eq, Finset.mem_singleton] at this
                  exact this
          rw [← hbij, Finset.card_sdiff_of_subset hsub_range, Finset.card_range,
            Finset.card_erase_of_mem hmT, hTcard]
          omega
        rw [hF_eval, hF_card, mul_right_comm]
        exact hmul_id
      · -- Case: `m ∉ T`
        have hTmem_m : T ∈ (Finset.range m).powersetCard k := by
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => ?_, hTcard⟩
          have hx' := Finset.mem_range.mp (hTsub hx)
          have hxm : x ≠ m := fun h => hmT (h ▸ hx)
          exact Finset.mem_range.mpr (by omega)
        have htsum_eq :
            (∑' R : Fin k → ℕ,
                reservoirLoop k d R *
                  ((reservoirStep k m R).map (fun R' => Finset.univ.image R')) T) =
              ((reservoirLoop k d).map (fun R => Finset.univ.image R)) T *
                (((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun R => ?_
          by_cases hsupp : R ∈ (reservoirLoop k d).support
          · obtain ⟨_, hlt⟩ := reservoirLoop_support_valid k d hsupp
            rw [reservoirStep_image_of_not_mem hkm (by simpa [← hm_def] using hlt) hmT]
            by_cases hRT : Finset.univ.image R = T
            · simp [hRT]
            · simp [hRT, Ne.symm hRT]
          · have h0 : reservoirLoop k d R = 0 := by
              simpa [PMF.mem_support_iff] using hsupp
            simp [h0]
        rw [htsum_eq, ih, PMF.uniformOfFinset_apply, ite_eq_left hTmem_m, hcard_pc_m, mul_comm]
        exact hmul_id
    · -- Case: `T ∉ (Finset.range (m + 1)).powersetCard k`
      simp only [hTmem, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun R => ?_
      by_cases hsupp : R ∈ (reservoirLoop k d).support
      · have hzero :
            ((reservoirStep k m R).map (fun R' => Finset.univ.image R')) T = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun R' => ?_
          by_cases hR' : R' ∈ (reservoirStep k m R).support
          · have hsupp' : R' ∈ (reservoirLoop k (d + 1)).support :=
              (PMF.mem_support_bind_iff _ _ _).mpr ⟨R, hsupp, hR'⟩
            obtain ⟨hinj', hlt'⟩ := reservoirLoop_support_valid k (d + 1) hsupp'
            have hmem' : Finset.univ.image R' ∈ (Finset.range (m + 1)).powersetCard k := by
              rw [Finset.mem_powersetCard]
              refine ⟨fun x hx => ?_, ?_⟩
              · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_range.mpr (by simpa [hm_def, Nat.add_assoc] using hlt' r)
              · rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin]
            have hne : T ≠ Finset.univ.image R' := fun h => hTmem (h ▸ hmem')
            simp [hne]
          · have h0 : reservoirStep k m R R' = 0 := by
              simpa [PMF.mem_support_iff] using hR'
            simp [h0]
        rw [hzero, mul_zero]
      · have h0 : reservoirLoop k d R = 0 := by
          simpa [PMF.mem_support_iff] using hsupp
        rw [h0, zero_mul]

/-- Correctness of Algorithm 2 (`algo:reservoirsampling`, `main.tex:166-183`): for `k ≤ n`,
the unordered set of `k` indices sampled by reservoir sampling is uniformly distributed over all
`n.choose k` subsets of size `k` of `[0, n)`. -/
theorem reservoirIndicesPMF_map_image {k n : ℕ} (hkn : k ≤ n) :
    (reservoirIndicesPMF k n).map (fun R => Finset.univ.image R) =
      PMF.uniformOfFinset ((Finset.range n).powersetCard k) (powersetCard_range_nonempty hkn) := by
  unfold reservoirIndicesPMF
  have h := reservoirLoop_map_image_eq_uniform k (n - k)
  simpa only [Nat.add_sub_cancel' hkn] using h

/-- Every `k`-element index subset `S ⊆ Finset.range n` is selected by Algorithm 2 with equal
probability `(n.choose k)⁻¹` (`main.tex:182`). -/
theorem reservoirIndicesPMF_subset_prob {k n : ℕ} (hkn : k ≤ n) {S : Finset ℕ}
    (hS : S ∈ (Finset.range n).powersetCard k) :
    ((reservoirIndicesPMF k n).map (fun R => Finset.univ.image R)) S =
      (n.choose k : ℝ≥0∞)⁻¹ := by
  rw [reservoirIndicesPMF_map_image hkn, PMF.uniformOfFinset_apply, ite_eq_left hS,
    Finset.card_powersetCard, Finset.card_range]

/-- Array-level correctness of Algorithm 2 (`main.tex:182`): for an array `A : Fin n → α` with
distinct elements (`Function.Injective A`) and `k ≤ n`, the sampled `k`-element subset of `A` is
uniformly distributed over all `n.choose k` subsets of size `k` of `Finset.univ.image A`. -/
theorem reservoirArrayPMF_map_image_of_injective {α : Type*} [DecidableEq α] {n k : ℕ}
    {A : Fin n → α} (hA : Function.Injective A) (hkn : k ≤ n) (default : α) :
    (reservoirArrayPMF A k default).map (fun R => Finset.univ.image R) =
      PMF.uniformOfFinset ((Finset.univ.image A).powersetCard k) (by
        have hcard : (Finset.univ.image A).card = n := by
          rw [Finset.card_image_of_injective _ hA, Finset.card_univ, Fintype.card_fin]
        exact Finset.powersetCard_nonempty.mpr (by rw [hcard]; exact hkn)) := by
  let f : ℕ → α := fun i => if h : i < n then A ⟨i, h⟩ else default
  have hmap_eq :
      (reservoirArrayPMF A k default).map (fun R => Finset.univ.image R) =
        ((reservoirIndicesPMF k n).map (fun R => Finset.univ.image R)).map
          (fun S => S.image f) := by
    unfold reservoirArrayPMF
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext R
    ext a
    simp [f]
  rw [hmap_eq, reservoirIndicesPMF_map_image hkn]
  have hf_inj : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, f i = f j → i = j := by
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    simp only [f, hi', hj', ↓reduceDIte] at heq
    exact congrArg Fin.val (hA heq)
  have hf_img : (Finset.range n).image f = Finset.univ.image A := by
    ext a
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, by simp [f, hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, by simp [f, i.isLt]⟩
  ext U
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  have hcardU : ((Finset.univ.image A).powersetCard k).card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_image_of_injective _ hA, Finset.card_univ,
      Fintype.card_fin]
  have hcardR : ((Finset.range n).powersetCard k).card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_range]
  split_ifs with hU
  · rw [hcardU]
    obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
    let S₀ : Finset ℕ := (Finset.range n).filter (fun i => f i ∈ U)
    have hS₀_img : S₀.image f = U := by
      ext a
      simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨i, ⟨_, ha⟩, rfl⟩; exact ha
      · intro ha
        have haImg : a ∈ (Finset.range n).image f := hf_img.symm ▸ hUsub ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haImg
        exact ⟨i, ⟨Finset.mem_range.mp hi, ha⟩, rfl⟩
    have hS₀_mem : S₀ ∈ (Finset.range n).powersetCard k := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      have hinjS : Set.InjOn f S₀ := fun i hi j hj h =>
        hf_inj i (Finset.filter_subset _ _ hi) j (Finset.filter_subset _ _ hj) h
      rw [← Finset.card_image_of_injOn hinjS, hS₀_img, hUcard]
    rw [tsum_eq_single S₀]
    · simp [hS₀_img, PMF.uniformOfFinset_apply, hS₀_mem, hcardR]
    · intro S hS
      by_cases hSmem : S ∈ (Finset.range n).powersetCard k
      · have hne : U ≠ S.image f := by
          intro heq
          apply hS
          ext i
          simp only [S₀, Finset.mem_filter]
          constructor
          · intro hiS
            have hir : i ∈ Finset.range n := (Finset.mem_powersetCard.mp hSmem).1 hiS
            exact ⟨hir, heq ▸ Finset.mem_image_of_mem f hiS⟩
          · rintro ⟨hir, hfi⟩
            rw [heq, Finset.mem_image] at hfi
            obtain ⟨j, hjS, hfj⟩ := hfi
            have hjr : j ∈ Finset.range n := (Finset.mem_powersetCard.mp hSmem).1 hjS
            have hji : j = i := hf_inj j hjr i hir hfj
            exact hji ▸ hjS
        simp [hne]
      · simp [PMF.uniformOfFinset_apply, hSmem]
  · refine tsum_eq_zero_iff.mpr fun S => ?_
    by_cases hSmem : S ∈ (Finset.range n).powersetCard k
    · have hne : U ≠ S.image f := by
        intro heq
        apply hU
        rw [heq, Finset.mem_powersetCard]
        obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSmem
        refine ⟨?_, ?_⟩
        · rw [← hf_img]
          exact Finset.image_subset_image hSsub
        · have hinjS : Set.InjOn f S := fun i hi j hj h =>
            hf_inj i (hSsub hi) j (hSsub hj) h
          rw [Finset.card_image_of_injOn hinjS, hScard]
      simp [hne]
    · simp [PMF.uniformOfFinset_apply, hSmem]

/-! ### Non-vacuity witness on intended parameters -/

/-- Intended-domain joint non-vacuity witness for Algorithms 1, 2, and 6 on concrete nontrivial
parameters (`n = 10`, buffer `B = 3`, reservoir size `k = 4`). -/
theorem shufflingAndSampling_nonvacuity :
    bufferedFisherYatesPMF 10 3 (by decide) = PMF.uniformOfFintype (Equiv.Perm (Fin 10)) ∧
      bufferedFisherYatesRandomCount 10 3 (by decide) = 9 ∧
      ((reservoirIndicesPMF 4 10).map (fun R => Finset.univ.image R)) {0, 2, 5, 9} =
        ((Nat.choose 10 4 : ℕ) : ℝ≥0∞)⁻¹ := by
  refine ⟨bufferedFisherYatesPMF_eq_uniform 10 3 (by decide),
    bufferedFisherYatesRandomCount_eq 10 3 (by decide), ?_⟩
  exact reservoirIndicesPMF_subset_prob (by decide : 4 ≤ 10) (by decide)

end Papers.arxiv_1805_10941
