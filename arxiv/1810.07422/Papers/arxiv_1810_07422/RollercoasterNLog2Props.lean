module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1810_07422.Defs
public import Papers.arxiv_1810_07422.MongeDefs
public import Papers.arxiv_1810_07422.TiskinLIS
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Section 4 Recurrences, Observation 3, and Propositions 2–4

This module formalizes the mathematical recurrences and anti-Monge step-matrix properties of
Section 4 (`main.tex:669-778`) of Gawrychowski, Manea, and Serafin, "Fast and Longest
Rollercoasters" (`arXiv:1810.07422`):

1. Thresholded LIS/LDS matrices `lisMatrixThresh` ($M'$) and `ldsMatrixThresh`, and valid-index
   sets `incValidIdx` ($Z$) and `decValidIdx`.
2. **Proposition 2**: `prop_inc_recurrence` and `prop_dec_recurrence`.
3. Bounded recurrences `incBounded` ($\mathrm{inc}_d[x]$) and `decBounded` ($\mathrm{dec}_d[x]$),
   and **Observation 3**: `obs_inc_bounded_eq` and `obs_dec_bounded_eq`.
4. Step matrices `incStepMatrix` ($A_{\mathrm{inc}}$) and `decStepMatrix` ($A_{\mathrm{dec}}$),
   **Proposition 3** (`prop_incStepMatrix_fallingStaircaseAntiMonge`, `main.tex:757-768`), and
   **Proposition 4** (`prop_inc_split_colMax`, `prop_inc_split_colMax_some`).

## Main definitions

* `Papers.arxiv_1810_07422.lisMatrixThresh`, `ldsMatrixThresh`: thresholded range-LIS/LDS
  matrices $M'$.
* `Papers.arxiv_1810_07422.incValidIdx`, `decValidIdx`, `incPrime`, `decPrime`,
  `incSingle`, `decSingle`, `incBounded`, `decBounded`: Proposition 2 and Observation 3 quantities.
* `Papers.arxiv_1810_07422.incStepMatrix`, `decStepMatrix`: falling staircase anti-Monge
  matrices $A_{\mathrm{inc}}$ and $A_{\mathrm{dec}}$.

## Main results

* `Papers.arxiv_1810_07422.prop_inc_recurrence`, `prop_dec_recurrence` (**Proposition 2**).
* `Papers.arxiv_1810_07422.obs_inc_bounded_eq`, `obs_dec_bounded_eq` (**Observation 3**).
* `Papers.arxiv_1810_07422.prop_incStepMatrix_fallingStaircaseAntiMonge`,
  `prop_decStepMatrix_fallingStaircaseAntiMonge` (**Proposition 3**, `main.tex:757-768`).
* `Papers.arxiv_1810_07422.prop_inc_split_colMax`, `prop_inc_split_colMax_some`,
  `prop_dec_split_colMax_none`, `prop_dec_split_colMax_some` (**Proposition 4**).
-/

public section

namespace Papers.arxiv_1810_07422

section RecurrencesAndPropositions

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Thresholded LIS-in-range matrix $M'$ (`main.tex:670-671`): entries `< k` are replaced by
`none` ($-\infty$). -/
noncomputable def lisMatrixThresh (k : ℕ) (S : Fin n → α) (i j : Fin (n + 1)) : Option ℤ :=
  if (k : ℤ) ≤ lisMatrix S i j then some (lisMatrix S i j) else none

/-- Thresholded LDS-in-range matrix (`main.tex:670-671`, dual). -/
noncomputable def ldsMatrixThresh (k : ℕ) (S : Fin n → α) (i j : Fin (n + 1)) : Option ℤ :=
  if (k : ℤ) ≤ ldsMatrix S i j then some (ldsMatrix S i j) else none

/-- Set $Z(\mathrm{lo}, \mathrm{hi})$ for endpoint `x` (`main.tex:671-672`): 1-indexed positions
`i ∈ [lo, hi]` with `1 ≤ i ≤ x` such that the LIS of `S[i-1..x)` has length at least `k`. -/
noncomputable def incValidIdx (k : ℕ) (S : Fin n → α) (lo hi x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc lo hi).filter fun i => 1 ≤ i ∧ i ≤ x ∧ k ≤ lisRange S (i - 1) x

/-- Dual valid-index set for decreasing last runs. -/
noncomputable def decValidIdx (k : ℕ) (S : Fin n → α) (lo hi x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc lo hi).filter fun i => 1 ≤ i ∧ i ≤ x ∧ k ≤ ldsRange S (i - 1) x

/-- Auxiliary maximum $\mathrm{inc}'[x]$ (`main.tex:678, 681`). -/
noncomputable def incPrime (k : ℕ) (S : Fin n → α) (x : ℕ) : ℕ :=
  (incValidIdx k S 1 x x).sup fun i => decLen k S i + lisRange S (i - 1) x - 1

/-- Auxiliary maximum $\mathrm{dec}'[x]$ (`main.tex:678`, dual). -/
noncomputable def decPrime (k : ℕ) (S : Fin n → α) (x : ℕ) : ℕ :=
  (decValidIdx k S 1 x x).sup fun i => incLen k S i + ldsRange S (i - 1) x - 1

/-- Single-run increasing baseline $\max(0, M'[0, x])$. -/
noncomputable def incSingle (k : ℕ) (S : Fin n → α) (x : ℕ) : ℕ :=
  if k ≤ lisRange S 0 x then lisRange S 0 x else 0

/-- Single-run decreasing baseline. -/
noncomputable def decSingle (k : ℕ) (S : Fin n → α) (x : ℕ) : ℕ :=
  if k ≤ ldsRange S 0 x then ldsRange S 0 x else 0

private theorem incSingle_le_incLen {k x : ℕ} {S : Fin n → α} (hk : 2 ≤ k) :
    incSingle k S x ≤ incLen k S x := by
  unfold incSingle
  split_ifs with hge
  · obtain ⟨r, hr_rg, hr_inc, hr_len⟩ := exists_lisRange (S := S) 0 x
    rw [← hr_len]
    have hrc : IsKRollercoasterSubseq k S r :=
      isKRollercoasterSubseq_iff.mpr
        ⟨hr_inc.isSubseqIdx, isKRollercoaster_of_strictInc hr_inc.pairwise_lt_map (by simp; omega)⟩
    have hends : EndsInc (r.map S) := endsInc_iff.mpr <| by
      refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_map, List.getElem_map]
      simp only [List.length_map]
      exact ((List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hr_inc))
        (r.length - 2) (r.length - 1) (by omega) (by omega) (by omega)).2
    exact length_le_incLen hr_rg hrc hends
  · exact Nat.zero_le _

/-- **Proposition 2** (`\label{prop:inc}`, `main.tex:674-682`):
for every `2 ≤ k`, injective `S`, and `x : ℕ`,
`incLen k S x = max (incPrime k S x) (incSingle k S x)`. -/
theorem prop_inc_recurrence {k x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) :
    incLen k S x = max (incPrime k S x) (incSingle k S x) := by
  apply le_antisymm
  · by_cases h0 : incLen k S x = 0
    · omega
    · obtain ⟨A, hA_rg, hA_rc, hA_inc, hA_len⟩ := exists_incLen_of_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨a, ha, hrun, hk_drop, hdrop_inc, htake_fn⟩ := split_last_incRun hS hA_rc hA_inc
      by_cases ha0 : a = 0
      · subst ha0
        simp only [List.drop_zero] at hk_drop hdrop_inc
        have hle_lis : A.length ≤ lisRange S 0 x := length_le_lisRange hA_rg hdrop_inc
        have hsingle : incSingle k S x = lisRange S 0 x := by
          unfold incSingle; simp [show k ≤ lisRange S 0 x by omega]
        rw [← hA_len]; exact le_trans hle_lis (by rw [← hsingle]; exact le_max_right _ _)
      · have hpos_a : 0 < a := Nat.pos_of_ne_zero ha0
        obtain ⟨htake_rc, htake_dec⟩ := htake_fn hpos_a
        have hlast_lis := longest_rollercoaster_last_run_is_lis hk hS hA_rg hA_rc hA_inc hA_len
          ha hrun
        let i := (A[a]'ha).val + 1
        have hia : i - 1 = (A[a]'ha).val := by omega
        have hi_le_x : i ≤ x := by
          have := (inRange_iff.mp hA_rg _ (List.getElem_mem ha)).2; omega
        have hi_mem : i ∈ incValidIdx k S 1 x x := by
          classical
          simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc, hia]
          exact ⟨⟨by omega, hi_le_x⟩, by omega, hi_le_x, by rw [← hlast_lis]; exact hk_drop⟩
        have htake_rg : InRange 0 i (A.take (a + 1)) := inRange_iff.mpr fun u hu => by
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu
          rw [List.getElem_take]
          simp only [List.length_take] at ht
          have hle : A[t]'(by omega) ≤ A[a]'ha := by
            rcases eq_or_lt_of_le (show t ≤ a by omega) with rfl | hlt
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_iff_getElem.mp
                (isSubseqIdx_iff.mp (isKRollercoasterSubseq_iff.mp hA_rc).1)) t a
                (by omega) ha hlt)
          exact ⟨Nat.zero_le _, by have := Fin.le_iff_val_le_val.mp hle; dsimp [i]; omega⟩
        have htake_le : (A.take (a + 1)).length ≤ decLen k S i :=
          length_le_decLen htake_rg htake_rc htake_dec
        have htake_len : (A.take (a + 1)).length = a + 1 := by simp; omega
        have hdrop_len : (A.drop a).length = A.length - a := List.length_drop
        have hbound : A.length ≤ decLen k S i + lisRange S (i - 1) x - 1 := by
          rw [hia, ← hlast_lis]; omega
        have hle_prime : decLen k S i + lisRange S (i - 1) x - 1 ≤ incPrime k S x :=
          Finset.le_sup (f := fun j => decLen k S j + lisRange S (j - 1) x - 1) hi_mem
        rw [← hA_len]
        exact le_trans (le_trans hbound hle_prime) (le_max_left _ _)
  · apply max_le
    · refine Finset.sup_le fun i hi => ?_
      classical
      simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc] at hi
      obtain ⟨_, hi1, hix, hklis⟩ := hi
      by_cases hdec0 : decLen k S i = 0
      · have hmono : lisRange S (i - 1) x ≤ lisRange S 0 x :=
          lisRange_mono (Nat.zero_le _) le_rfl
        have hsingle : incSingle k S x = lisRange S 0 x := by
          unfold incSingle; simp [show k ≤ lisRange S 0 x by omega]
        have hle := incSingle_le_incLen (k := k) (S := S) (x := x) hk
        rw [hsingle] at hle; omega
      · obtain ⟨A, hA_rg, hA_rc, hA_dec, hA_len⟩ :=
          exists_decLen_of_pos (Nat.pos_of_ne_zero hdec0)
        obtain ⟨r, hr_rg, hr_inc, hr_len⟩ := exists_lisRange (S := S) (i - 1) x
        have hsub : (i - 1) + 1 = i := by omega
        obtain ⟨C, hC_rg, hC_rc, hC_inc, hC_len, _⟩ :=
          rollercoaster_glue_inc hk hS (by omega : i - 1 < x) (hsub.symm ▸ hA_rg) hA_rc hA_dec
            hr_rg hr_inc (by omega)
        have hC_le := length_le_incLen hC_rg hC_rc hC_inc
        omega
    · exact incSingle_le_incLen hk

/-- Order-dual of **Proposition 2** (`\label{prop:inc}`, `main.tex:674-682`). -/
theorem prop_dec_recurrence {k x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) :
    decLen k S x = max (decPrime k S x) (decSingle k S x) := by
  have hS' : Function.Injective (OrderDual.toDual ∘ S) := OrderDual.toDual.injective.comp hS
  have h := prop_inc_recurrence hk hS' (x := x)
  rw [decLen_eq_incLen_dual, h]
  congr 1
  · unfold decPrime incPrime
    have hZ : decValidIdx k S 1 x x = incValidIdx k (OrderDual.toDual ∘ S) 1 x x := by
      classical
      ext i; simp [decValidIdx, incValidIdx, ldsRange_eq_lisRange_dual]
    rw [hZ]
    refine Finset.sup_congr rfl fun i _ => ?_
    have hinc_dual : incLen k S i = decLen k (OrderDual.toDual ∘ S) i := by
      rw [decLen_eq_incLen_dual]; rfl
    rw [hinc_dual, ldsRange_eq_lisRange_dual]
  · simp [decSingle, incSingle, ldsRange_eq_lisRange_dual]

/-- Bounded recurrence $\mathrm{inc}_d[x]$ (`main.tex:699-708`): restricts the previous-run index
`i` to `1 ≤ i ≤ d - 1` (i.e. `i < d`). -/
noncomputable def incBounded (k : ℕ) (S : Fin n → α) (d x : ℕ) : ℕ :=
  max ((incValidIdx k S 1 (d - 1) x).sup fun i => decLen k S i + lisRange S (i - 1) x - 1)
    (incSingle k S x)

/-- Dual bounded recurrence $\mathrm{dec}_d[x]$ (`main.tex:708`). -/
noncomputable def decBounded (k : ℕ) (S : Fin n → α) (d x : ℕ) : ℕ :=
  max ((decValidIdx k S 1 (d - 1) x).sup fun i => incLen k S i + ldsRange S (i - 1) x - 1)
    (decSingle k S x)

/-- Base identity $\mathrm{inc}_1[x] = \max(0, M'[0, x])$ (`main.tex:707-708`). -/
theorem incBounded_one (k : ℕ) (S : Fin n → α) (x : ℕ) :
    incBounded k S 1 x = incSingle k S x := by
  unfold incBounded
  have hemp : incValidIdx k S 1 0 x = ∅ := by
    classical
    ext i; simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
      iff_false, not_and]; omega
  simp [hemp]

/-- Base identity $\mathrm{dec}_1[x]$ (`main.tex:708`). -/
theorem decBounded_one (k : ℕ) (S : Fin n → α) (x : ℕ) :
    decBounded k S 1 x = decSingle k S x := by
  unfold decBounded
  have hemp : decValidIdx k S 1 0 x = ∅ := by
    classical
    ext i; simp only [decValidIdx, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
      iff_false, not_and]; omega
  simp [hemp]

/-- Order-dual identity for `decBounded`. -/
theorem decBounded_eq_incBounded_dual (k : ℕ) (S : Fin n → α) (d x : ℕ) :
    decBounded k S d x = incBounded k (OrderDual.toDual ∘ S) d x := by
  unfold decBounded incBounded
  congr 1
  · have hZ : decValidIdx k S 1 (d - 1) x = incValidIdx k (OrderDual.toDual ∘ S) 1 (d - 1) x := by
      classical
      ext i; simp [decValidIdx, incValidIdx, ldsRange_eq_lisRange_dual]
    rw [hZ]
    refine Finset.sup_congr rfl fun i _ => ?_
    have hinc_dual : incLen k S i = decLen k (OrderDual.toDual ∘ S) i := by
      rw [decLen_eq_incLen_dual]; rfl
    rw [hinc_dual, ldsRange_eq_lisRange_dual]
  · simp [decSingle, incSingle, ldsRange_eq_lisRange_dual]

/-- **Observation 3** (`\label{obs:inc}`, `main.tex:709-712`):
for every `2 ≤ k`, injective `S`, and `x + 1 < d + k` (i.e., `d > x - k + 1`),
`incBounded k S d x = incLen k S x`. -/
theorem obs_inc_bounded_eq {k d x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) (hd : x + 1 < d + k) :
    incBounded k S d x = incLen k S x := by
  rw [prop_inc_recurrence hk hS, incBounded, incPrime]
  congr 1
  have hZ : incValidIdx k S 1 (d - 1) x = incValidIdx k S 1 x x := by
    classical
    ext i
    simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hi1, hix, hklis⟩; exact ⟨⟨h1, hix⟩, hi1, hix, hklis⟩
    · rintro ⟨⟨h1, hix⟩, hi1, _, hklis⟩
      have hle := lisRange_le_sub S (i - 1) x
      exact ⟨⟨h1, by omega⟩, hi1, hix, hklis⟩
  rw [hZ]

/-- Dual of **Observation 3** (`\label{obs:inc}`, `main.tex:709-712`). -/
theorem obs_dec_bounded_eq {k d x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) (hd : x + 1 < d + k) :
    decBounded k S d x = decLen k S x := by
  rw [decBounded_eq_incBounded_dual, decLen_eq_incLen_dual]
  exact obs_inc_bounded_eq hk (OrderDual.toDual.injective.comp hS) hd

/-- The $(m - i) \times (j + 1 - m)$ step matrix $A_{\mathrm{inc}}$ (`main.tex:746-752`) for
updating `inc[mid..hi]` from `dec[lo..mid-1]`. -/
noncomputable def incStepMatrix (k : ℕ) (S : Fin n → α) (lo mid hi : ℕ)
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (r : Fin (mid - lo)) (c : Fin (hi + 1 - mid)) : Option ℤ :=
  match lisMatrixThresh k S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩ with
  | some v => some ((decLen k S (lo + r.val) : ℤ) + v - 1)
  | none => none

/-- Dual $(m - i) \times (j + 1 - m)$ step matrix $A_{\mathrm{dec}}$ (`main.tex:744-752`). -/
noncomputable def decStepMatrix (k : ℕ) (S : Fin n → α) (lo mid hi : ℕ)
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (r : Fin (mid - lo)) (c : Fin (hi + 1 - mid)) : Option ℤ :=
  match ldsMatrixThresh k S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩ with
  | some v => some ((incLen k S (lo + r.val) : ℤ) + v - 1)
  | none => none

/-- **Proposition 3** (`main.tex:757-768`): for any `k : ℕ` and injective `S`, the step matrix
`incStepMatrix` ($A_{\mathrm{inc}}$) is falling staircase anti-Monge. -/
theorem prop_incStepMatrix_fallingStaircaseAntiMonge {k lo mid hi : ℕ} {S : Fin n → α}
    (hS : Function.Injective S)
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n) :
    IsFallingStaircaseAntiMonge (incStepMatrix k S lo mid hi hlo hmid hhi hhin) := by
  rw [isFallingStaircaseAntiMonge_iff]
  refine ⟨?_, ?_⟩
  · rw [isFallingStaircase_iff]
    intro r r' hrr' c c' hcc' hnone
    unfold incStepMatrix lisMatrixThresh at hnone ⊢
    have hlt : lisMatrix S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩ < (k : ℤ) := by
      by_cases hge : (k : ℤ) ≤ lisMatrix S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩
      · simp [hge] at hnone
      · omega
    have hle' : lisMatrix S ⟨lo + r'.val - 1, by omega⟩ ⟨mid + c'.val, by omega⟩ < (k : ℤ) := by
      have h1 : lo + r.val - 1 < mid + c.val := by omega
      have h2 : lo + r'.val - 1 < mid + c'.val := by omega
      rw [lisMatrix_of_lt S h1] at hlt
      rw [lisMatrix_of_lt S h2]
      dsimp only at hlt ⊢
      have hmono := lisRange_mono (S := S)
        (show lo + r.val - 1 ≤ lo + r'.val - 1 by omega)
        (show mid + c'.val ≤ mid + c.val by omega)
      omega
    have hnot : ¬ (k : ℤ) ≤ lisMatrix S ⟨lo + r'.val - 1, by omega⟩ ⟨mid + c'.val, by omega⟩ :=
      not_le.mpr hle'
    simp [hnot]
  · intro r₁ r₂ hr c₁ c₂ hc a b c d ha hb hc' hd
    unfold incStepMatrix lisMatrixThresh at ha hb hc' hd
    split_ifs at ha hb hc' hd
    simp only [Option.some.injEq] at ha hb hc' hd
    have ham := isAntiMonge_iff.mp (lisMatrix_isAntiMonge hS)
      ⟨lo + r₁.val - 1, by omega⟩ ⟨lo + r₂.val - 1, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega))
      ⟨mid + c₁.val, by omega⟩ ⟨mid + c₂.val, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega))
    omega

/-- Dual of **Proposition 3** (`main.tex:757-768`): `decStepMatrix` ($A_{\mathrm{dec}}$) is
falling staircase anti-Monge. -/
theorem prop_decStepMatrix_fallingStaircaseAntiMonge {k lo mid hi : ℕ} {S : Fin n → α}
    (hS : Function.Injective S)
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n) :
    IsFallingStaircaseAntiMonge (decStepMatrix k S lo mid hi hlo hmid hhi hhin) := by
  have hS' : Function.Injective (OrderDual.toDual ∘ S) := OrderDual.toDual.injective.comp hS
  have h := prop_incStepMatrix_fallingStaircaseAntiMonge (k := k) (S := OrderDual.toDual ∘ S)
    hS' hlo hmid hhi hhin
  have heq : decStepMatrix k S lo mid hi hlo hmid hhi hhin =
      incStepMatrix k (OrderDual.toDual ∘ S) lo mid hi hlo hmid hhi hhin := by
    funext r c
    unfold decStepMatrix incStepMatrix ldsMatrixThresh lisMatrixThresh
    simp only [ldsMatrix_eq_lisMatrix_dual]
    have hinc_dual : incLen k S (lo + r.val) = decLen k (OrderDual.toDual ∘ S) (lo + r.val) := by
      rw [decLen_eq_incLen_dual]; rfl
    rw [hinc_dual]
  rw [heq]; exact h

/-- Helper relating `incStepMatrix` entries to `incValidIdx`. -/
theorem incStepMatrix_eq_some_iff {k lo mid hi : ℕ} {S : Fin n → α}
    (hk : 2 ≤ k) (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (r : Fin (mid - lo)) (c : Fin (hi + 1 - mid)) (v : ℤ) :
    incStepMatrix k S lo mid hi hlo hmid hhi hhin r c = some v ↔
      lo + r.val ∈ incValidIdx k S lo (mid - 1) (mid + c.val) ∧
      v = (decLen k S (lo + r.val) + lisRange S (lo + r.val - 1) (mid + c.val) - 1 : ℕ) := by
  unfold incStepMatrix lisMatrixThresh
  have hlt : lo + r.val - 1 < mid + c.val := by omega
  rw [lisMatrix_of_lt S hlt]
  dsimp only
  constructor
  · intro h
    split_ifs at h with hge
    simp only [Option.some.injEq] at h
    have hklis : k ≤ lisRange S (lo + r.val - 1) (mid + c.val) := by omega
    have hmem : lo + r.val ∈ incValidIdx k S lo (mid - 1) (mid + c.val) := by
      classical
      simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega, hklis⟩
    exact ⟨hmem, by omega⟩
  · rintro ⟨hmem, hv⟩
    classical
    simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc] at hmem
    have hge : (k : ℤ) ≤ (lisRange S (lo + r.val - 1) (mid + c.val) : ℤ) := by omega
    simp only [hge, ↓reduceIte, Option.some.injEq]
    omega

/-- **Proposition 4** (blank column case, `main.tex:770-777`). -/
theorem prop_inc_split_colMax_none {k lo mid hi : ℕ} {S : Fin n → α}
    (hk : 2 ≤ k) (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (c : Fin (hi + 1 - mid))
    (hall_none : ∀ r : Fin (mid - lo), incStepMatrix k S lo mid hi hlo hmid hhi hhin r c = none) :
    incBounded k S mid (mid + c.val) = incBounded k S lo (mid + c.val) := by
  unfold incBounded
  congr 1
  have hZ : incValidIdx k S 1 (mid - 1) (mid + c.val) =
      incValidIdx k S 1 (lo - 1) (mid + c.val) := by
    classical
    ext i
    simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hi1, hix, hklis⟩
      by_cases hlt : i < lo
      · exact ⟨⟨h1, by omega⟩, hi1, hix, hklis⟩
      · exfalso
        let r : Fin (mid - lo) := ⟨i - lo, by omega⟩
        have hnone := hall_none r
        have hmem' : lo + r.val ∈ incValidIdx k S lo (mid - 1) (mid + c.val) := by
          simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by omega, by omega,
            by simpa [r, show lo + (i - lo) = i by omega] using hklis⟩
        have hsome := (incStepMatrix_eq_some_iff hk hlo hmid hhi hhin r c
          ((decLen k S (lo + r.val) + lisRange S (lo + r.val - 1) (mid + c.val) - 1 : ℕ) : ℤ)).mpr
          ⟨hmem', rfl⟩
        rw [hnone] at hsome; cases hsome
    · rintro ⟨⟨h1, h2⟩, hi1, hix, hklis⟩
      exact ⟨⟨h1, by omega⟩, hi1, hix, hklis⟩
  rw [hZ]

/-- **Proposition 4** (non-blank column maximum case, `main.tex:770-777`). -/
theorem prop_inc_split_colMax_some {k lo mid hi : ℕ} {S : Fin n → α}
    (hk : 2 ≤ k) (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (c : Fin (hi + 1 - mid)) (rStar : Fin (mid - lo)) (vStar : ℤ)
    (hsome : incStepMatrix k S lo mid hi hlo hmid hhi hhin rStar c = some vStar)
    (hmax : ∀ (r : Fin (mid - lo)) (v : ℤ),
      incStepMatrix k S lo mid hi hlo hmid hhi hhin r c = some v → v ≤ vStar) :
    incBounded k S mid (mid + c.val) = max (incBounded k S lo (mid + c.val)) vStar.toNat := by
  have hst := (incStepMatrix_eq_some_iff hk hlo hmid hhi hhin rStar c vStar).mp hsome
  have hv_toNat : vStar.toNat =
      decLen k S (lo + rStar.val) + lisRange S (lo + rStar.val - 1) (mid + c.val) - 1 := by
    rw [hst.2]; simp
  unfold incBounded
  apply le_antisymm
  · apply max_le
    · refine Finset.sup_le fun i hi_mem => ?_
      classical
      simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc] at hi_mem
      obtain ⟨⟨h1, h2⟩, hi1, hix, hklis⟩ := hi_mem
      by_cases hlt : i < lo
      · have hmemL : i ∈ incValidIdx k S 1 (lo - 1) (mid + c.val) := by
          simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨h1, by omega⟩, hi1, hix, hklis⟩
        exact le_trans
          (Finset.le_sup
            (f := fun j => decLen k S j + lisRange S (j - 1) (mid + c.val) - 1) hmemL)
          (le_trans (le_max_left _ _) (le_max_left _ _))
      · let r : Fin (mid - lo) := ⟨i - lo, by omega⟩
        have hri : lo + r.val = i := by dsimp [r]; omega
        have hmemR : lo + r.val ∈ incValidIdx k S lo (mid - 1) (mid + c.val) := by
          simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc, hri]
          exact ⟨⟨by omega, h2⟩, hi1, hix, hklis⟩
        let v : ℤ := ((decLen k S i + lisRange S (i - 1) (mid + c.val) - 1 : ℕ) : ℤ)
        have hsomeR : incStepMatrix k S lo mid hi hlo hmid hhi hhin r c = some v :=
          (incStepMatrix_eq_some_iff hk hlo hmid hhi hhin r c v).mpr ⟨hmemR, by simp [v, hri]⟩
        have hle := hmax r v hsomeR
        have hle_nat : decLen k S i + lisRange S (i - 1) (mid + c.val) - 1 ≤ vStar.toNat := by
          rw [hv_toNat]; rw [hst.2] at hle; omega
        exact le_trans hle_nat (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · apply max_le
    · apply max_le
      · refine le_trans (Finset.sup_mono ?_) (le_max_left _ _)
        classical
        intro i hi_mem
        simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc] at hi_mem ⊢
        exact ⟨⟨hi_mem.1.1, by omega⟩, hi_mem.2⟩
      · exact le_max_right _ _
    · rw [hv_toNat]
      have hmemM : lo + rStar.val ∈ incValidIdx k S 1 (mid - 1) (mid + c.val) := by
        classical
        have h1 := hst.1
        simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc] at h1 ⊢
        exact ⟨⟨by omega, h1.1.2⟩, h1.2⟩
      exact le_trans
        (Finset.le_sup (f := fun j => decLen k S j + lisRange S (j - 1) (mid + c.val) - 1) hmemM)
        (le_max_left _ _)

/-- **Proposition 4** (`\label{prop:log2}`, `main.tex:770-777`):
splitting `incBounded k S mid ℓ` into `incBounded k S lo ℓ` and the column maximum of
`incStepMatrix` at column `ℓ - mid` (combining both the blank and non-blank column cases). -/
theorem prop_inc_split_colMax {k lo mid hi : ℕ} {S : Fin n → α}
    (hk : 2 ≤ k) (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (c : Fin (hi + 1 - mid)) :
    ((∀ r : Fin (mid - lo), incStepMatrix k S lo mid hi hlo hmid hhi hhin r c = none) →
      incBounded k S mid (mid + c.val) = incBounded k S lo (mid + c.val)) ∧
    (∀ (rStar : Fin (mid - lo)) (vStar : ℤ),
      incStepMatrix k S lo mid hi hlo hmid hhi hhin rStar c = some vStar →
      (∀ (r : Fin (mid - lo)) (v : ℤ),
        incStepMatrix k S lo mid hi hlo hmid hhi hhin r c = some v → v ≤ vStar) →
      incBounded k S mid (mid + c.val) = max (incBounded k S lo (mid + c.val)) vStar.toNat) :=
  ⟨prop_inc_split_colMax_none hk hlo hmid hhi hhin c,
   prop_inc_split_colMax_some hk hlo hmid hhi hhin c⟩

/-- Order-dual identity relating `decStepMatrix` to `incStepMatrix`. -/
theorem decStepMatrix_eq_incStepMatrix_dual {k lo mid hi : ℕ} {S : Fin n → α}
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (r : Fin (mid - lo)) (c : Fin (hi + 1 - mid)) :
    decStepMatrix k S lo mid hi hlo hmid hhi hhin r c =
      incStepMatrix k (OrderDual.toDual ∘ S) lo mid hi hlo hmid hhi hhin r c := by
  unfold incStepMatrix decStepMatrix lisMatrixThresh ldsMatrixThresh
  simp only [ldsMatrix_eq_lisMatrix_dual]
  have hinc_dual : incLen k S (lo + r.val) = decLen k (OrderDual.toDual ∘ S) (lo + r.val) := by
    rw [decLen_eq_incLen_dual]; rfl
  rw [hinc_dual]

/-- Dual of **Proposition 4** (blank column case). -/
theorem prop_dec_split_colMax_none {k lo mid hi : ℕ} {S : Fin n → α}
    (hk : 2 ≤ k) (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (c : Fin (hi + 1 - mid))
    (hall_none : ∀ r : Fin (mid - lo), decStepMatrix k S lo mid hi hlo hmid hhi hhin r c = none) :
    decBounded k S mid (mid + c.val) = decBounded k S lo (mid + c.val) := by
  rw [decBounded_eq_incBounded_dual, decBounded_eq_incBounded_dual]
  exact prop_inc_split_colMax_none hk hlo hmid hhi hhin c
    (fun r => by rw [← decStepMatrix_eq_incStepMatrix_dual]; exact hall_none r)

/-- Dual of **Proposition 4** (non-blank column maximum case). -/
theorem prop_dec_split_colMax_some {k lo mid hi : ℕ} {S : Fin n → α}
    (hk : 2 ≤ k) (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (c : Fin (hi + 1 - mid)) (rStar : Fin (mid - lo)) (vStar : ℤ)
    (hsome : decStepMatrix k S lo mid hi hlo hmid hhi hhin rStar c = some vStar)
    (hmax : ∀ (r : Fin (mid - lo)) (v : ℤ),
      decStepMatrix k S lo mid hi hlo hmid hhi hhin r c = some v → v ≤ vStar) :
    decBounded k S mid (mid + c.val) = max (decBounded k S lo (mid + c.val)) vStar.toNat := by
  rw [decBounded_eq_incBounded_dual, decBounded_eq_incBounded_dual]
  exact prop_inc_split_colMax_some hk hlo hmid hhi hhin c rStar vStar
    (by rw [← decStepMatrix_eq_incStepMatrix_dual]; exact hsome)
    (fun r v hv => hmax r v (by rw [decStepMatrix_eq_incStepMatrix_dual]; exact hv))


/-- Membership characterization for `incValidIdx`. -/
theorem mem_incValidIdx_iff {k lo hi x i : ℕ} {S : Fin n → α} :
    i ∈ incValidIdx k S lo hi x ↔
      (lo ≤ i ∧ i ≤ hi) ∧ 1 ≤ i ∧ i ≤ x ∧ k ≤ lisRange S (i - 1) x := by
  classical
  simp only [incValidIdx, Finset.mem_filter, Finset.mem_Icc]

/-- Value of `incSingle` when the prefix LIS meets threshold `k`. -/
theorem incSingle_of_ge {k x : ℕ} {S : Fin n → α} (h : k ≤ lisRange S 0 x) :
    incSingle k S x = lisRange S 0 x := by
  simp only [incSingle, h, ↓reduceIte]

/-- Value of `incSingle` when the prefix LIS is strictly below `k`. -/
theorem incSingle_of_lt {k x : ℕ} {S : Fin n → α} (h : lisRange S 0 x < k) :
    incSingle k S x = 0 := by
  have hnot : ¬ k ≤ lisRange S 0 x := Nat.not_le.mpr h
  simp only [incSingle, hnot, ↓reduceIte]

/-- Value of `decSingle` when the prefix LDS meets threshold `k`. -/
theorem decSingle_of_ge {k x : ℕ} {S : Fin n → α} (h : k ≤ ldsRange S 0 x) :
    decSingle k S x = ldsRange S 0 x := by
  simp only [decSingle, h, ↓reduceIte]

/-- Value of `decSingle` when the prefix LDS is strictly below `k`. -/
theorem decSingle_of_lt {k x : ℕ} {S : Fin n → α} (h : ldsRange S 0 x < k) :
    decSingle k S x = 0 := by
  have hnot : ¬ k ≤ ldsRange S 0 x := Nat.not_le.mpr h
  simp only [decSingle, hnot, ↓reduceIte]

/-- Single-run baseline lower bound `incSingle k S x ≤ incBounded k S d x`. -/
theorem incSingle_le_incBounded (k : ℕ) (S : Fin n → α) (d x : ℕ) :
    incSingle k S x ≤ incBounded k S d x := by
  unfold incBounded; exact le_max_right _ _

/-- Dual single-run baseline lower bound `decSingle k S x ≤ decBounded k S d x`. -/
theorem decSingle_le_decBounded (k : ℕ) (S : Fin n → α) (d x : ℕ) :
    decSingle k S x ≤ decBounded k S d x := by
  unfold decBounded; exact le_max_right _ _

/-- Value of `incStepMatrix` when `lisMatrix` meets threshold `k`. -/
theorem incStepMatrix_of_ge {k lo mid hi : ℕ} {S : Fin n → α}
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (r : Fin (mid - lo)) (c : Fin (hi + 1 - mid))
    (hge : (k : ℤ) ≤ lisMatrix S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩) :
    incStepMatrix k S lo mid hi hlo hmid hhi hhin r c =
      some ((decLen k S (lo + r.val) : ℤ) +
        lisMatrix S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩ - 1) := by
  unfold incStepMatrix lisMatrixThresh
  simp only [hge, ↓reduceIte]

/-- Value of `incStepMatrix` when `lisMatrix` is strictly below `k`. -/
theorem incStepMatrix_of_lt {k lo mid hi : ℕ} {S : Fin n → α}
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (r : Fin (mid - lo)) (c : Fin (hi + 1 - mid))
    (hlt : ¬ (k : ℤ) ≤ lisMatrix S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩) :
    incStepMatrix k S lo mid hi hlo hmid hhi hhin r c = none := by
  unfold incStepMatrix lisMatrixThresh
  simp only [hlt, ↓reduceIte]

/-- Value of `decStepMatrix` when `ldsMatrix` meets threshold `k`. -/
theorem decStepMatrix_of_ge {k lo mid hi : ℕ} {S : Fin n → α}
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (r : Fin (mid - lo)) (c : Fin (hi + 1 - mid))
    (hge : (k : ℤ) ≤ ldsMatrix S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩) :
    decStepMatrix k S lo mid hi hlo hmid hhi hhin r c =
      some ((incLen k S (lo + r.val) : ℤ) +
        ldsMatrix S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩ - 1) := by
  unfold decStepMatrix ldsMatrixThresh
  simp only [hge, ↓reduceIte]

/-- Value of `decStepMatrix` when `ldsMatrix` is strictly below `k`. -/
theorem decStepMatrix_of_lt {k lo mid hi : ℕ} {S : Fin n → α}
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (r : Fin (mid - lo)) (c : Fin (hi + 1 - mid))
    (hlt : ¬ (k : ℤ) ≤ ldsMatrix S ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩) :
    decStepMatrix k S lo mid hi hlo hmid hhi hhin r c = none := by
  unfold decStepMatrix ldsMatrixThresh
  simp only [hlt, ↓reduceIte]

end RecurrencesAndPropositions

end Papers.arxiv_1810_07422
