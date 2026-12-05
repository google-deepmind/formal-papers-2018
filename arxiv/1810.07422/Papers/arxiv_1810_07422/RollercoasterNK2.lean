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

public import Papers.arxiv_1810_07422.NK2Phases
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 and Theorem 3: $O(nk^2)$-Time Longest $k$-Rollercoaster

This module assembles **Algorithm 2** (`\label{alg:nk2}`, `main.tex:282-445`) on top of
`NK2Phases` and proves **Theorem 3** (`\label{nk-squared}`, `main.tex:446-448`) together with
Section 5's $O(n)$-time rollercoaster reconstruction (`main.tex:808-812`) for Gawrychowski, Manea,
and Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`).

## Main definitions

* `Papers.arxiv_1810_07422.rollercoasterNK2Table`: executes Algorithm 2 and returns the completed
  DP table (`NK2State n`) in $O(nk^2)$ time.
* `Papers.arxiv_1810_07422.rollercoasterNK2`: executes Algorithm 2 and Section 5 traceback to
  compute both the exact length and an actual longest $k$-rollercoaster subsequence.

## Main results

* `Papers.arxiv_1810_07422.rollercoasterNK2Table_spec`: soundness, completeness, and
  `≤ 197 * n * k ^ 2` time bound for Algorithm 2's DP table.
* `Papers.arxiv_1810_07422.rollercoaster_nk2_theorem` (**Theorem 3**):
  for any injective sequence `S : Fin n → α` and `k ≥ 3`, computes `maxKRollercoasterLength k S`
  and recovers a longest $k$-rollercoaster in at most `200 * n * k ^ 2` ticks ($O(nk^2)$ time),
  with $O(n)$ (`≤ 3 * n` ticks) additional time for Section 5 reconstruction.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section Algorithm2

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Process part `ℓ` of the alternating $k$-decomposition: Phase A cross-part sweeps (`d ∈ 1..4`),
4 iterations of Phase B intra-part sweeps (`prop_alternations`), and final `i = 1` refresh. -/
private def processPart (S : Fin n → α) (k : ℕ)
    (parts : Array (DecompPart n)) (revSorted : Array (List (Fin n)))
    (hrev : revSorted.size = parts.size) (ℓ : ℕ) (hℓ : ℓ < parts.size)
    (hr : (parts[ℓ]'hℓ).r ≤ n) (st : NK2State n) : TimeM ℕ (NK2State n) := do
  let st0 ← crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev [1, 2, 3, 4] st
  let part := parts[ℓ]'hℓ
  let st1 ← intraPartIter S k part hr st0
  let st2 ← intraPartIter S k part hr st1
  let st3 ← intraPartIter S k part hr st2
  let st4 ← intraPartIter S k part hr st3
  relaxInitRange k part.l part.r hr st4

/-- Coverage invariant along a fixed longest $k$-rollercoaster `idx` with run decomposition
`(rs, ds)`: every position `pos` with `idx[pos] < bound` has its DP entry `≥ pos + 1`. -/
private def CoveredBelow (k : ℕ) (idx : List (Fin n)) (rs : List ℕ) (ds : List Bool)
    (st : NK2State n) (bound : ℕ) : Prop :=
  ∀ (m : ℕ) (hm : m < ds.length) (pos : ℕ) (hpos : pos < idx.length),
    (idx[pos]'hpos).val < bound →
    rs[m]?.getD 0 ≤ pos → pos ≤ rs[m + 1]?.getD 0 →
    let r_m := rs[m]?.getD 0
    (pos = r_m → pos + 1 ≤ (st.getCell (ds[m]'hm) 1 (idx[pos]'hpos)).len) ∧
    (r_m < pos →
      pos + 1 ≤ (st.getCell (ds[m]'hm) (min (pos - r_m + 1) k) (idx[pos]'hpos)).len)

private theorem run_bounds_strictMono {rs : List ℕ} {ds : List Bool} {k : ℕ}
    (hk : 2 ≤ k) (hrs : rs.length = ds.length + 1)
    (hstep : ∀ (m : ℕ) (hm : m < ds.length),
      k ≤ rs[m + 1]'(by omega) - rs[m]'(by omega) + 1) :
    ∀ (a b : ℕ) (ha : a < rs.length) (hb : b < rs.length), a < b → rs[a]'ha < rs[b]'hb := by
  intro a b ha hb hab
  induction b with
  | zero => omega
  | succ b ih =>
    have hs := hstep b (by omega)
    by_cases heq : a = b
    · subst heq; omega
    · exact lt_trans (ih (by omega) (by omega)) (by omega)

/-- Single-part inductive step for Algorithm 2 completeness: advances `CoveredBelow` from
`(parts[ℓ]).l` to `(parts[ℓ]).r` using Lemma 2 (`lemma_split_inc`/`dec`) and Proposition 1
(`prop_alternations`). -/
private theorem processPart_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    (hS : Function.Injective S)
    (parts : Array (DecompPart n)) (revSorted : Array (List (Fin n)))
    (hrev : revSorted.size = parts.size)
    (hrev_eq : ∀ (t : ℕ) (ht : t < parts.size),
      revSorted[t]'(hrev.symm ▸ ht) = (parts[t]'ht).sorted.reverse)
    (hdec : IsAlternatingKDecomp k S (parts.toList.map fun p => (p.l, p.r)))
    (hpartsV : ∀ (t : ℕ) (ht : t < parts.size), DecompPartValid k S (parts[t]'ht))
    (ℓ : ℕ) (hℓ : ℓ < parts.size) (hr : (parts[ℓ]'hℓ).r ≤ n)
    {st : NK2State n} (hv : DPTableValid k S st)
    {idx : List (Fin n)} (hrc : IsKRollercoasterSubseq k S idx)
    (hmax : idx.length = maxKRollercoasterLength k S)
    {rs : List ℕ} {ds : List Bool}
    (hds_pos : 0 < ds.length)
    (hrs : rs.length = ds.length + 1)
    (hrs0 : rs[0]'(by omega) = 0)
    (hrsend : rs[ds.length]'(by omega) = idx.length - 1)
    (hruns : ∀ (m : ℕ) (hm : m < ds.length),
      k ≤ rs[m + 1]'(by omega) - rs[m]'(by omega) + 1 ∧
      (if ds[m]'hm then IsIncRun (idx.map S) (rs[m]'(by omega)) (rs[m + 1]'(by omega))
       else IsDecRun (idx.map S) (rs[m]'(by omega)) (rs[m + 1]'(by omega))))
    (hdirs_alt : ∀ (m : ℕ) (hm : m + 1 < ds.length), ds[m + 1]'hm = !(ds[m]'(by omega)))
    (hcov : CoveredBelow k idx rs ds st (parts[ℓ]'hℓ).l) :
    let out := processPart S k parts revSorted hrev ℓ hℓ hr st
    DPTableValid k S out.ret ∧
      (∀ d' i' j, (st.getCell d' i' j).len ≤ (out.ret.getCell d' i' j).len) ∧
      CoveredBelow k idx rs ds out.ret (parts[ℓ]'hℓ).r ∧
      out.time ≤
        (([1, 2, 3, 4] : List ℕ).map fun d =>
          if h : 0 < d ∧ d ≤ ℓ then
            2 * k * (((parts[ℓ]'hℓ).r - (parts[ℓ]'hℓ).l) +
              ((parts[ℓ - d]'(by omega)).r - (parts[ℓ - d]'(by omega)).l))
          else 0).sum +
        (120 * k * k + 32 * k + 10) * ((parts[ℓ]'hℓ).r - (parts[ℓ]'hℓ).l) := by
  have hbounds : ∀ (a b : ℕ) (ha : a < parts.size) (hb : b < parts.size),
      a < b → (parts[a]'ha).r ≤ (parts[b]'hb).l := fun a b ha hb hab => by
    have h1 := hdec.bounds_mono a b (by simp [ha]) (by simp [hb]) hab
    simpa using h1
  have hpartV := hpartsV ℓ hℓ
  have h0 := crossPartOffsetsLoop_spec hk parts revSorted hrev hrev_eq hpartsV hbounds ℓ hℓ
    [1, 2, 3, 4] st hv
  set st0Out := crossPartOffsetsLoop S k parts revSorted ℓ hℓ hrev [1, 2, 3, 4] st
  have h1 := intraPartIter_spec hk hpartV hr h0.1
  set st1Out := intraPartIter S k (parts[ℓ]'hℓ) hr st0Out.ret
  have h2 := intraPartIter_spec hk hpartV hr h1.1
  set st2Out := intraPartIter S k (parts[ℓ]'hℓ) hr st1Out.ret
  have h3 := intraPartIter_spec hk hpartV hr h2.1
  set st3Out := intraPartIter S k (parts[ℓ]'hℓ) hr st2Out.ret
  have h4 := intraPartIter_spec hk hpartV hr h3.1
  set st4Out := intraPartIter S k (parts[ℓ]'hℓ) hr st3Out.ret
  have h5 := relaxInitRange_spec hk (le_of_lt hpartV.lt_r) hr h4.1
  set st5Out := relaxInitRange k (parts[ℓ]'hℓ).l (parts[ℓ]'hℓ).r hr st4Out.ret
  have hret : (processPart S k parts revSorted hrev ℓ hℓ hr st).ret = st5Out.ret := by
    simp [processPart, st0Out, st1Out, st2Out, st3Out, st4Out, st5Out]
  have htime : (processPart S k parts revSorted hrev ℓ hℓ hr st).time =
      st0Out.time +
        (st1Out.time + (st2Out.time + (st3Out.time + (st4Out.time + st5Out.time)))) := by
    simp [processPart, st0Out, st1Out, st2Out, st3Out, st4Out, st5Out]
  have hmono_all : ∀ d' i' j, (st.getCell d' i' j).len ≤ (st5Out.ret.getCell d' i' j).len :=
    fun d' i' j => le_trans (h0.2.1 d' i' j) (le_trans (h1.2.1 d' i' j) (le_trans (h2.2.1 d' i' j)
      (le_trans (h3.2.1 d' i' j) (le_trans (h4.2.1 d' i' j) (h5.2.1 d' i' j)))))
  have hrun_mono : ∀ (m : ℕ) (hm : m < ds.length),
      ∀ i j (hi : i < idx.length) (hj : j < idx.length),
        rs[m]'(by omega) ≤ i → i < j → j ≤ rs[m + 1]'(by omega) →
        if ds[m]'hm then S (idx[i]'hi) < S (idx[j]'hj) else S (idx[j]'hj) < S (idx[i]'hi) := by
    intro m hm i j hi hj h1' hij h2'
    have hr_m := (hruns m hm).2
    cases hdm : ds[m]'hm
    · simp only [hdm, Bool.false_eq_true, ↓reduceIte] at hr_m ⊢
      have hgt := hr_m.isDecSlice.gt_of_lt (by simp [hi]) (by simp [hj]) h1' hij h2'
      simpa only [List.getElem_map] using hgt
    · simp only [hdm, ↓reduceIte] at hr_m ⊢
      have hlt := hr_m.isIncSlice.lt_of_lt (by simp [hi]) (by simp [hj]) h1' hij h2'
      simpa only [List.getElem_map] using hlt
  have hrun_isRun : ∀ (m : ℕ) (hm : m < ds.length),
      IsRun (idx.map S) (rs[m]'(by omega)) (rs[m + 1]'(by omega)) := by
    intro m hm
    have hr_m := (hruns m hm).2
    cases hdm : ds[m]'hm <;> simp only [hdm, ↓reduceIte, Bool.false_eq_true] at hr_m
    · exact hr_m.isRun
    · exact hr_m.isRun
  have hrs_lt : ∀ (m : ℕ) (hm : m < rs.length), rs[m]'hm < idx.length := by
    intro m hm
    have hsm := run_bounds_strictMono (by omega) hrs (fun t ht => (hruns t ht).1)
    have hr0 := hrun_isRun 0 hds_pos
    have hlt0 := hr0.lt_length; simp at hlt0
    by_cases heq : m = ds.length
    · subst heq; omega
    · have := hsm m ds.length hm (by omega) (by omega); omega
  have hrs_getD : ∀ (m : ℕ) (hm : m < rs.length), rs[m]?.getD 0 = rs[m]'hm := fun m hm => by
    simp [List.getElem?_eq_getElem hm]
  have hsub := (isKRollercoasterSubseq_iff.mp hrc).1
  have hpw_idx := List.pairwise_iff_getElem.mp (isSubseqIdx_iff.mp hsub)
  have hidx_le_val : ∀ (a b : ℕ) (ha : a < idx.length) (hb : b < idx.length),
      a ≤ b → (idx[a]'ha).val ≤ (idx[b]'hb).val := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (Fin.lt_def.mp (hpw_idx a b ha hb hlt))
  have hpropagate4 : ∀ (m0 : ℕ) (hm0 : m0 < ds.length) (startPos : ℕ)
      (hsa : rs[m0]'(by omega) ≤ startPos) (hsb : startPos ≤ rs[m0 + 1]'(by omega))
      (hsl : (parts[ℓ]'hℓ).l ≤ (idx[startPos]'(by have := hrs_lt (m0 + 1) (by omega); omega)).val),
      ((startPos = rs[m0]'(by omega) ∧
          (rs[m0]'(by omega) = 0 ∨
            rs[m0]'(by omega) + 1 ≤
              (st0Out.ret.getCell (!(ds[m0]'hm0)) k
                (idx[rs[m0]'(by omega)]'(hrs_lt m0 (by omega)))).len)) ∨
        (rs[m0]'(by omega) < startPos ∧
          startPos + 1 ≤
            (st0Out.ret.getCell (ds[m0]'hm0) (min (startPos - rs[m0]'(by omega) + 1) k)
              (idx[startPos]'(by have := hrs_lt (m0 + 1) (by omega); omega))).len)) →
      ∀ (m : ℕ) (hm : m < ds.length), m0 ≤ m → m ≤ m0 + 3 →
        ∀ (pos : ℕ) (hpos : pos < idx.length),
          startPos ≤ pos → rs[m]'(by omega) ≤ pos → pos ≤ rs[m + 1]'(by omega) →
          (idx[pos]'hpos).val < (parts[ℓ]'hℓ).r →
          (pos = rs[m]'(by omega) →
            pos + 1 ≤ (st5Out.ret.getCell (ds[m]'hm) 1 (idx[pos]'hpos)).len) ∧
          (rs[m]'(by omega) < pos →
            pos + 1 ≤
              (st5Out.ret.getCell (ds[m]'hm) (min (pos - rs[m]'(by omega) + 1) k)
                (idx[pos]'hpos)).len) := by
    intro m0 hm0 startPos hsa hsb hsl hinit
    have hsp_lt : startPos < idx.length := by have := hrs_lt (m0 + 1) (by omega); omega
    have hcov_r0 : ∀ (pos : ℕ) (hpos : pos < idx.length),
        startPos ≤ pos → pos ≤ rs[m0 + 1]'(by omega) → (idx[pos]'hpos).val < (parts[ℓ]'hℓ).r →
        (pos = rs[m0]'(by omega) →
          pos + 1 ≤ (st1Out.ret.getCell (ds[m0]'hm0) 1 (idx[pos]'hpos)).len) ∧
        (rs[m0]'(by omega) < pos →
          pos + 1 ≤ (st1Out.ret.getCell (ds[m0]'hm0) (min (pos - rs[m0]'(by omega) + 1) k)
            (idx[pos]'hpos)).len) :=
      h1.2.2.1 (ds[m0]'hm0) idx hsub (rs[m0]'(by omega)) (rs[m0 + 1]'(by omega)) startPos
        hsa hsb (hrs_lt (m0 + 1) (by omega)) (hrun_mono m0 hm0) hsl hinit
    have hcov_r1 : ∀ (hm1 : m0 + 1 < ds.length) (pos : ℕ) (hpos : pos < idx.length),
        rs[m0 + 1]'(by omega) ≤ pos → pos ≤ rs[m0 + 2]'(by omega) →
        (idx[pos]'hpos).val < (parts[ℓ]'hℓ).r →
        (pos = rs[m0 + 1]'(by omega) →
          pos + 1 ≤ (st2Out.ret.getCell (ds[m0 + 1]'hm1) 1 (idx[pos]'hpos)).len) ∧
        (rs[m0 + 1]'(by omega) < pos →
          pos + 1 ≤ (st2Out.ret.getCell (ds[m0 + 1]'hm1)
            (min (pos - rs[m0 + 1]'(by omega) + 1) k) (idx[pos]'hpos)).len) := by
      intro hm1 pos hpos hlo hhi hpr
      have hr1_lt := hrs_lt (m0 + 1) (by omega)
      have hr1_r : (idx[rs[m0 + 1]'(by omega)]'hr1_lt).val < (parts[ℓ]'hℓ).r :=
        lt_of_le_of_lt (hidx_le_val _ pos hr1_lt hpos hlo) hpr
      have hr1_l : (parts[ℓ]'hℓ).l ≤ (idx[rs[m0 + 1]'(by omega)]'hr1_lt).val :=
        le_trans hsl (hidx_le_val startPos _ hsp_lt hr1_lt hsb)
      have hr0_len := (hruns m0 hm0).1
      have hcov_end0 := (hcov_r0 (rs[m0 + 1]'(by omega)) hr1_lt hsb le_rfl hr1_r).2 (by omega)
      have hmin_k : min (rs[m0 + 1]'(by omega) - rs[m0]'(by omega) + 1) k = k := by omega
      rw [hmin_k] at hcov_end0
      have halt : (!(ds[m0 + 1]'hm1)) = ds[m0]'hm0 := by rw [hdirs_alt m0 hm1]; simp
      exact h2.2.2.1 (ds[m0 + 1]'hm1) idx hsub (rs[m0 + 1]'(by omega)) (rs[m0 + 2]'(by omega))
        (rs[m0 + 1]'(by omega)) le_rfl (by have := (hruns (m0 + 1) hm1).1; omega)
        (hrs_lt (m0 + 2) (by omega)) (hrun_mono (m0 + 1) hm1) hr1_l
        (.inl ⟨rfl, .inr (by rwa [halt])⟩) pos hpos hlo hhi hpr
    have hcov_r2 : ∀ (hm2 : m0 + 2 < ds.length) (pos : ℕ) (hpos : pos < idx.length),
        rs[m0 + 2]'(by omega) ≤ pos → pos ≤ rs[m0 + 3]'(by omega) →
        (idx[pos]'hpos).val < (parts[ℓ]'hℓ).r →
        (pos = rs[m0 + 2]'(by omega) →
          pos + 1 ≤ (st3Out.ret.getCell (ds[m0 + 2]'hm2) 1 (idx[pos]'hpos)).len) ∧
        (rs[m0 + 2]'(by omega) < pos →
          pos + 1 ≤ (st3Out.ret.getCell (ds[m0 + 2]'hm2)
            (min (pos - rs[m0 + 2]'(by omega) + 1) k) (idx[pos]'hpos)).len) := by
      intro hm2 pos hpos hlo hhi hpr
      have hm1 : m0 + 1 < ds.length := by omega
      have hr2_lt := hrs_lt (m0 + 2) (by omega)
      have hr2_r : (idx[rs[m0 + 2]'(by omega)]'hr2_lt).val < (parts[ℓ]'hℓ).r :=
        lt_of_le_of_lt (hidx_le_val _ pos hr2_lt hpos hlo) hpr
      have hr1_len : k ≤ rs[m0 + 2]'(by omega) - rs[m0 + 1]'(by omega) + 1 := (hruns (m0 + 1) hm1).1
      have hr1_lt_2 : rs[m0 + 1]'(by omega) < rs[m0 + 2]'(by omega) := by omega
      have hr2_l : (parts[ℓ]'hℓ).l ≤ (idx[rs[m0 + 2]'(by omega)]'hr2_lt).val :=
        le_trans hsl (hidx_le_val startPos _ hsp_lt hr2_lt (by omega))
      have hcov_end1 := (hcov_r1 hm1 (rs[m0 + 2]'(by omega)) hr2_lt (le_of_lt hr1_lt_2) le_rfl
        hr2_r).2 hr1_lt_2
      have hmin_k : min (rs[m0 + 2]'(by omega) - rs[m0 + 1]'(by omega) + 1) k = k := by omega
      rw [hmin_k] at hcov_end1
      have halt : (!(ds[m0 + 2]'hm2)) = ds[m0 + 1]'hm1 := by rw [hdirs_alt (m0 + 1) hm2]; simp
      exact h3.2.2.1 (ds[m0 + 2]'hm2) idx hsub (rs[m0 + 2]'(by omega)) (rs[m0 + 3]'(by omega))
        (rs[m0 + 2]'(by omega)) le_rfl (by have := (hruns (m0 + 2) hm2).1; omega)
        (hrs_lt (m0 + 3) (by omega)) (hrun_mono (m0 + 2) hm2) hr2_l
        (.inl ⟨rfl, .inr (by rwa [halt])⟩) pos hpos hlo hhi hpr
    have hcov_r3 : ∀ (hm3 : m0 + 3 < ds.length) (pos : ℕ) (hpos : pos < idx.length),
        rs[m0 + 3]'(by omega) ≤ pos → pos ≤ rs[m0 + 4]'(by omega) →
        (idx[pos]'hpos).val < (parts[ℓ]'hℓ).r →
        (pos = rs[m0 + 3]'(by omega) →
          pos + 1 ≤ (st4Out.ret.getCell (ds[m0 + 3]'hm3) 1 (idx[pos]'hpos)).len) ∧
        (rs[m0 + 3]'(by omega) < pos →
          pos + 1 ≤ (st4Out.ret.getCell (ds[m0 + 3]'hm3)
            (min (pos - rs[m0 + 3]'(by omega) + 1) k) (idx[pos]'hpos)).len) := by
      intro hm3 pos hpos hlo hhi hpr
      have hm2 : m0 + 2 < ds.length := by omega
      have hr3_lt := hrs_lt (m0 + 3) (by omega)
      have hr3_r : (idx[rs[m0 + 3]'(by omega)]'hr3_lt).val < (parts[ℓ]'hℓ).r :=
        lt_of_le_of_lt (hidx_le_val _ pos hr3_lt hpos hlo) hpr
      have hr1_len : k ≤ rs[m0 + 2]'(by omega) - rs[m0 + 1]'(by omega) + 1 :=
        (hruns (m0 + 1) (by omega)).1
      have hr2_len : k ≤ rs[m0 + 3]'(by omega) - rs[m0 + 2]'(by omega) + 1 := (hruns (m0 + 2) hm2).1
      have hr2_lt_3 : rs[m0 + 2]'(by omega) < rs[m0 + 3]'(by omega) := by omega
      have hr3_l : (parts[ℓ]'hℓ).l ≤ (idx[rs[m0 + 3]'(by omega)]'hr3_lt).val :=
        le_trans hsl (hidx_le_val startPos _ hsp_lt hr3_lt (by omega))
      have hcov_end2 := (hcov_r2 hm2 (rs[m0 + 3]'(by omega)) hr3_lt (le_of_lt hr2_lt_3) le_rfl
        hr3_r).2 hr2_lt_3
      have hmin_k : min (rs[m0 + 3]'(by omega) - rs[m0 + 2]'(by omega) + 1) k = k := by omega
      rw [hmin_k] at hcov_end2
      have halt : (!(ds[m0 + 3]'hm3)) = ds[m0 + 2]'hm2 := by rw [hdirs_alt (m0 + 2) hm3]; simp
      exact h4.2.2.1 (ds[m0 + 3]'hm3) idx hsub (rs[m0 + 3]'(by omega)) (rs[m0 + 4]'(by omega))
        (rs[m0 + 3]'(by omega)) le_rfl (by have := (hruns (m0 + 3) hm3).1; omega)
        (hrs_lt (m0 + 4) (by omega)) (hrun_mono (m0 + 3) hm3) hr3_l
        (.inl ⟨rfl, .inr (by rwa [halt])⟩) pos hpos hlo hhi hpr
    intro m hm hm_ge hm_le pos hpos hsp hlo hhi hpr
    have hm_cases : m = m0 ∨ m = m0 + 1 ∨ m = m0 + 2 ∨ m = m0 + 3 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · have h := hcov_r0 pos hpos hsp hhi hpr
      exact ⟨fun h1' => le_trans (h.1 h1') (le_trans (h2.2.1 _ _ _)
          (le_trans (h3.2.1 _ _ _) (le_trans (h4.2.1 _ _ _) (h5.2.1 _ _ _)))),
        fun h2' => le_trans (h.2 h2') (le_trans (h2.2.1 _ _ _)
          (le_trans (h3.2.1 _ _ _) (le_trans (h4.2.1 _ _ _) (h5.2.1 _ _ _))))⟩
    · have h := hcov_r1 hm pos hpos hlo hhi hpr
      exact ⟨fun h1' => le_trans (h.1 h1')
          (le_trans (h3.2.1 _ _ _) (le_trans (h4.2.1 _ _ _) (h5.2.1 _ _ _))),
        fun h2' => le_trans (h.2 h2')
          (le_trans (h3.2.1 _ _ _) (le_trans (h4.2.1 _ _ _) (h5.2.1 _ _ _)))⟩
    · have h := hcov_r2 hm pos hpos hlo hhi hpr
      exact ⟨fun h1' => le_trans (h.1 h1') (le_trans (h4.2.1 _ _ _) (h5.2.1 _ _ _)),
        fun h2' => le_trans (h.2 h2') (le_trans (h4.2.1 _ _ _) (h5.2.1 _ _ _))⟩
    · have h := hcov_r3 hm pos hpos hlo hhi hpr
      exact ⟨fun h1' => le_trans (h.1 h1') (h5.2.1 _ _ _),
        fun h2' => le_trans (h.2 h2') (h5.2.1 _ _ _)⟩
  dsimp only
  rw [hret, htime]
  refine ⟨h5.1, hmono_all, fun m hm pos hpos hpos_r hlo hhi => ?_, ?_⟩
  · have hlo' : rs[m]'(by omega) ≤ pos := by rwa [hrs_getD m (by omega)] at hlo
    have hhi' : pos ≤ rs[m + 1]'(by omega) := by rwa [hrs_getD (m + 1) (by omega)] at hhi
    rw [hrs_getD m (by omega)]
    by_cases hlt_l : (idx[pos]'hpos).val < (parts[ℓ]'hℓ).l
    · have hprev := hcov m hm pos hpos hlt_l hlo hhi
      rw [hrs_getD m (by omega)] at hprev
      exact ⟨fun h1' => le_trans (hprev.1 h1') (hmono_all _ _ _),
        fun h2' => le_trans (hprev.2 h2') (hmono_all _ _ _)⟩
    · have hpos_l : (parts[ℓ]'hℓ).l ≤ (idx[pos]'hpos).val := by omega
      classical
      let S_in := (Finset.range idx.length).filter fun p =>
        ∃ (hp : p < idx.length), (parts[ℓ]'hℓ).l ≤ (idx[p]'hp).val
      have hS_ne : S_in.Nonempty := ⟨pos, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hpos, hpos, hpos_l⟩⟩
      let pos_lo := S_in.min' hS_ne
      have hlo_mem := Finset.mem_filter.mp (Finset.min'_mem S_in hS_ne)
      have hlo_lt : pos_lo < idx.length := Finset.mem_range.mp hlo_mem.1
      have hlo_l : (parts[ℓ]'hℓ).l ≤ (idx[pos_lo]'hlo_lt).val := hlo_mem.2.choose_spec
      have hlo_le_pos : pos_lo ≤ pos :=
        Finset.min'_le S_in pos (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, hpos, hpos_l⟩)
      have hlo_r : (idx[pos_lo]'hlo_lt).val < (parts[ℓ]'hℓ).r :=
        lt_of_le_of_lt (hidx_le_val pos_lo pos hlo_lt hpos hlo_le_pos) hpos_r
      have hsm := run_bounds_strictMono (by omega) hrs (fun t ht => (hruns t ht).1)
      by_cases hlo0 : pos_lo = 0
      · have hm_le3 : m ≤ 3 := by
          by_contra hgt3
          have hm4 : 4 < ds.length := by omega
          have hr4_le : rs[4]'(by omega) ≤ pos := by
            by_cases heq : 4 = m
            · subst heq; exact hlo'
            · exact le_trans (le_of_lt (hsm 4 m (by omega) (by omega) (by omega))) hlo'
          have hr4_lt := hrs_lt 4 (by omega)
          have hr4_r : (idx[rs[4]'(by omega)]'hr4_lt).val < (parts[ℓ]'hℓ).r :=
            lt_of_le_of_lt (hidx_le_val _ pos hr4_lt hpos hr4_le) hpos_r
          exact prop_alternations (by omega) hdec hrc (hrun_isRun 0 (by omega))
            (hrun_isRun 1 (by omega)) (hrun_isRun 2 (by omega)) (hrun_isRun 3 (by omega))
            (hrun_isRun 4 hm4) (ℓ := ℓ) (by simp [hℓ]) hlo_lt hr4_lt
            ⟨by omega, by have := (hruns 0 hds_pos).1; omega⟩
            ⟨le_rfl, by have := (hruns 4 hm4).1; omega⟩
            (by simpa using hlo_l) (by simpa using hr4_r)
        exact hpropagate4 0 hds_pos 0 (by omega) (by have := (hruns 0 hds_pos).1; omega)
          (by simpa [hlo0] using hlo_l) (.inl ⟨by omega, .inl hrs0⟩)
          m hm (Nat.zero_le m) hm_le3 pos hpos (by omega) hlo' hhi' hpos_r
      · have hprev_lt_l : (idx[pos_lo - 1]'(by omega)).val < (parts[ℓ]'hℓ).l := by
          by_contra hnot
          have hmem' : pos_lo - 1 ∈ S_in := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
          have := Finset.min'_le S_in (pos_lo - 1) hmem'
          omega
        have hex_m0 : ∃ (m0 : ℕ) (hm0 : m0 < ds.length),
            rs[m0]'(by omega) < pos_lo ∧ pos_lo ≤ rs[m0 + 1]'(by omega) := by
          let Sm := (Finset.range ds.length).filter fun t =>
            ∃ (ht : t < ds.length), pos_lo ≤ rs[t + 1]'(by omega)
          have hSm_ne : Sm.Nonempty := ⟨ds.length - 1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, by
              have h1 : ds.length - 1 + 1 = ds.length := by omega
              have h2 : rs[ds.length - 1 + 1]'(by omega) = rs[ds.length]'(by omega) := by congr 1
              rw [h2, hrsend]; omega⟩⟩
          let m0 := Sm.min' hSm_ne
          have hm0_f := Finset.mem_filter.mp (Finset.min'_mem Sm hSm_ne)
          have hm0_lt : m0 < ds.length := Finset.mem_range.mp hm0_f.1
          refine ⟨m0, hm0_lt, ?_, hm0_f.2.choose_spec⟩
          by_cases hm00 : m0 = 0
          · have h0eq : rs[m0]'(by omega) = rs[0]'(by omega) := by congr 1
            rw [h0eq, hrs0]; omega
          · by_contra hnot
            have hmem' : m0 - 1 ∈ Sm := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by omega, by
                have h1 : rs[m0 - 1 + 1]'(by omega) = rs[m0]'(by omega) := by congr 1; omega
                rw [h1]; omega⟩
            have := Finset.min'_le Sm (m0 - 1) hmem'
            omega
        obtain ⟨m0, hm0, hm0_lo, hm0_hi⟩ := hex_m0
        obtain ⟨ℓ', hℓ'_map, hℓ'_l, hℓ'_r⟩ :=
          hdec.exists_unique_part (idx[pos_lo - 1]'(by omega))
        have hℓ'_lt : ℓ' < parts.size := by simpa using hℓ'_map
        simp only [List.getElem_map, Array.getElem_toList] at hℓ'_l hℓ'_r
        have hsplit_bound : ℓ' ≤ ℓ ∧ ℓ ≤ ℓ' + 4 := by
          have hrun_m0 := (hruns m0 hm0).2
          have hlo_eq : pos_lo - 1 + 1 = pos_lo := by omega
          have hidx_eq : idx[pos_lo - 1 + 1]'(by omega) = idx[pos_lo]'hlo_lt := by congr 1
          cases hdm0 : ds[m0]'hm0
          · simp only [hdm0, Bool.false_eq_true, ↓reduceIte] at hrun_m0
            exact lemma_split_dec (pos := pos_lo - 1) (by omega) hS hdec hrc hmax hrun_m0
              (by omega) (by omega) hℓ'_map (by simp [hℓ]) (by simpa using ⟨hℓ'_l, hℓ'_r⟩)
              (by simpa [hidx_eq] using ⟨hlo_l, hlo_r⟩)
          · simp only [hdm0, ↓reduceIte] at hrun_m0
            exact lemma_split_inc (pos := pos_lo - 1) (by omega) hS hdec hrc hmax hrun_m0
              (by omega) (by omega) hℓ'_map (by simp [hℓ]) (by simpa using ⟨hℓ'_l, hℓ'_r⟩)
              (by simpa [hidx_eq] using ⟨hlo_l, hlo_r⟩)
        have hℓ'_lt_ℓ : ℓ' < ℓ := by
          by_contra hnot
          have hge : ℓ ≤ ℓ' := by omega
          rcases eq_or_lt_of_le hge with rfl | hgt
          · omega
          · have := hbounds ℓ ℓ' hℓ hℓ'_lt hgt; omega
        let d_off := ℓ - ℓ'
        have hd_mem : d_off ∈ ([1, 2, 3, 4] : List ℕ) := by
          have : d_off = 1 ∨ d_off = 2 ∨ d_off = 3 ∨ d_off = 4 := by omega
          rcases this with h | h | h | h <;> simp [h]
        have hℓ'_eq : ℓ - d_off = ℓ' := by omega
        have hval_edge :
            if ds[m0]'hm0 then
              S (idx[pos_lo - 1]'(by omega)) < S (idx[pos_lo]'hlo_lt)
            else S (idx[pos_lo]'hlo_lt) < S (idx[pos_lo - 1]'(by omega)) :=
          hrun_mono m0 hm0 (pos_lo - 1) pos_lo (by omega) hlo_lt (by omega) (by omega) hm0_hi
        have hcross := h0.2.2.2.1 d_off hd_mem (by omega) (by omega) (ds[m0]'hm0)
          (idx[pos_lo]'hlo_lt) (idx[pos_lo - 1]'(by omega)) hlo_l hlo_r
          (by simpa [hℓ'_eq] using hℓ'_l) (by simpa [hℓ'_eq] using hℓ'_r) hval_edge
        have hprev_cov := hcov m0 hm0 (pos_lo - 1) (by omega) hprev_lt_l
          (by rw [hrs_getD m0 (by omega)]; omega) (by rw [hrs_getD (m0 + 1) (by omega)]; omega)
        rw [hrs_getD m0 (by omega)] at hprev_cov
        have hpos_lo_cov :
            pos_lo + 1 ≤
              (st0Out.ret.getCell (ds[m0]'hm0) (min (pos_lo - rs[m0]'(by omega) + 1) k)
                (idx[pos_lo]'hlo_lt)).len := by
          by_cases h1eq : pos_lo - 1 = rs[m0]'(by omega)
          · have hmin2 : min (pos_lo - rs[m0]'(by omega) + 1) k = 2 := by omega
            rw [hmin2]
            have hc := hprev_cov.1 h1eq
            have hc2 : (st.getCell (ds[m0]'hm0) 1 (idx[pos_lo - 1]'(by omega))).len + 1 ≤
                (st0Out.ret.getCell (ds[m0]'hm0) 2 (idx[pos_lo]'hlo_lt)).len :=
              hcross.1 2 le_rfl (by omega) (show 0 < (st.getCell (ds[m0]'hm0) 1 _).len by omega)
            omega
          · have hc := hprev_cov.2 (by omega)
            by_cases hle_k : pos_lo - rs[m0]'(by omega) + 1 ≤ k
            · have hmin1 : min (pos_lo - 1 - rs[m0]'(by omega) + 1) k =
                  (pos_lo - rs[m0]'(by omega) + 1) - 1 := by omega
              have hmin2 : min (pos_lo - rs[m0]'(by omega) + 1) k =
                  pos_lo - rs[m0]'(by omega) + 1 := by omega
              rw [hmin1] at hc; rw [hmin2]
              have hc2 := hcross.1 (pos_lo - rs[m0]'(by omega) + 1) (by omega) hle_k (by omega)
              omega
            · have hmin1 : min (pos_lo - 1 - rs[m0]'(by omega) + 1) k = k := by omega
              have hmin2 : min (pos_lo - rs[m0]'(by omega) + 1) k = k := by omega
              rw [hmin1] at hc; rw [hmin2]
              have hc2 := hcross.2 (by omega)
              omega
        have hm_ge : m0 ≤ m := by
          by_contra hlt_m
          have h1' : rs[m + 1]'(by omega) ≤ rs[m0]'(by omega) := by
            by_cases heq : m + 1 = m0
            · subst heq; exact le_rfl
            · exact le_of_lt (hsm (m + 1) m0 (by omega) (by omega) (by omega))
          omega
        have hm_le : m ≤ m0 + 3 := by
          by_contra hgt3
          have hm4 : m0 + 4 < ds.length := by omega
          have hr4_le : rs[m0 + 4]'(by omega) ≤ pos := by
            by_cases heq : m0 + 4 = m
            · subst heq; exact hlo'
            · exact le_trans (le_of_lt (hsm (m0 + 4) m (by omega) (by omega) (by omega))) hlo'
          have hr4_lt := hrs_lt (m0 + 4) (by omega)
          have hr4_r : (idx[rs[m0 + 4]'(by omega)]'hr4_lt).val < (parts[ℓ]'hℓ).r :=
            lt_of_le_of_lt (hidx_le_val _ pos hr4_lt hpos hr4_le) hpos_r
          exact prop_alternations (by omega) hdec hrc (hrun_isRun m0 (by omega))
            (hrun_isRun (m0 + 1) (by omega)) (hrun_isRun (m0 + 2) (by omega))
            (hrun_isRun (m0 + 3) (by omega)) (hrun_isRun (m0 + 4) hm4)
            (ℓ := ℓ) (by simp [hℓ]) hlo_lt hr4_lt
            ⟨le_of_lt hm0_lo, hm0_hi⟩ ⟨le_rfl, by have := (hruns (m0 + 4) hm4).1; omega⟩
            (by simpa using hlo_l) (by simpa using hr4_r)
        exact hpropagate4 m0 hm0 pos_lo (le_of_lt hm0_lo) hm0_hi hlo_l
          (.inr ⟨hm0_lo, hpos_lo_cov⟩) m hm hm_ge hm_le pos hpos hlo_le_pos hlo' hhi' hpos_r
  · have ht0 := h0.2.2.2.2
    have ht1 := h1.2.2.2
    have ht2 := h2.2.2.2
    have ht3 := h3.2.2.2
    have ht4 := h4.2.2.2
    have ht5 := h5.2.2.2
    nlinarith

/-- Main loop over all parts `ℓ = cur..parts.size - 1` of Algorithm 2. -/
private def processAllPartsLoop (S : Fin n → α) (k : ℕ)
    (parts : Array (DecompPart n)) (revSorted : Array (List (Fin n)))
    (hrev : revSorted.size = parts.size)
    (hparts_r : ∀ (t : ℕ) (ht : t < parts.size), (parts[t]'ht).r ≤ n)
    (cur : ℕ) (st : NK2State n) : TimeM ℕ (NK2State n) :=
  if h : cur < parts.size then do
    let st1 ← processPart S k parts revSorted hrev cur h (hparts_r cur h) st
    processAllPartsLoop S k parts revSorted hrev hparts_r (cur + 1) st1
  else
    pure st
termination_by parts.size - cur

/-- **Algorithm 2** (`\label{alg:nk2}`, `main.tex:282-445`): computes the completed DP table
(`NK2State n`) in $O(nk^2)$ time. -/
def rollercoasterNK2Table (k : ℕ) (S : Fin n → α) : TimeM ℕ (NK2State n) := do
  let partsList ← alternatingKDecomp k S
  let parts := partsList.toArray
  let revSorted ← buildRevSortedLoop parts 0 #[]
  TimeM.tick (2 * (k + 1) * n)
  let st0 := NK2State.empty k n
  if hcond : revSorted.size = parts.size ∧ ∀ (t : ℕ) (ht : t < parts.size), (parts[t]'ht).r ≤ n
  then
    processAllPartsLoop S k parts revSorted hcond.1 hcond.2 0 st0
  else
    pure st0

/-- **Algorithm 2 + Section 5 Recovery** (`\label{alg:nk2}`, `main.tex:282-448, 808-812`):
computes both the length and an actual longest $k$-rollercoaster subsequence of `S` in $O(nk^2)$
total time. -/
def rollercoasterNK2 (k : ℕ) (S : Fin n → α) : TimeM ℕ (ℕ × List (Fin n)) := do
  let st ← rollercoasterNK2Table k S
  let idx ← recoverRollercoasterNK2 k st
  return (idx.length, idx)

private theorem sum_widths_of_decomp {k : ℕ} {S : Fin n → α} {parts : Array (DecompPart n)}
    (hdec : IsAlternatingKDecomp k S (parts.toList.map fun p => (p.l, p.r))) :
    ∀ (m : ℕ) (hm : m ≤ parts.size),
      ((parts.toList.take m).map fun p => p.r - p.l).sum =
        if h0 : 0 < m then (parts[m - 1]'(by omega)).r else 0 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, hprev]
    simp only [Array.getElem_toList, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    by_cases hm0 : m = 0
    · subst hm0
      have hs0 := hdec.start_zero (by simp; omega)
      simp only [List.getElem_map, Array.getElem_toList] at hs0
      simp [hs0]
    · have hm_pos : 0 < m := by omega
      simp only [hm_pos, ↓reduceDIte]
      have hcont := hdec.contiguous (m - 1) (by simp; omega)
      simp only [List.getElem_map, Array.getElem_toList, Nat.sub_add_cancel hm_pos] at hcont
      have hlt := hdec.nonempty_part m (by simp; omega)
      simp only [List.getElem_map, Array.getElem_toList] at hlt
      omega

private theorem sum_widths_le_n {k : ℕ} {S : Fin n → α} {parts : Array (DecompPart n)}
    (hdec : IsAlternatingKDecomp k S (parts.toList.map fun p => (p.l, p.r))) :
    (parts.toList.map fun p => p.r - p.l).sum = n := by
  have h1 := sum_widths_of_decomp hdec parts.size le_rfl
  rw [List.take_of_length_le (by simp)] at h1
  rw [h1]
  split_ifs with h0
  · have hend := hdec.end_n (by simp; omega)
    simpa using hend
  · have hnil : parts.toList.map (fun p => (p.l, p.r)) = [] :=
      List.eq_nil_of_length_eq_zero (by simp [show parts.size = 0 by omega])
    exact (hdec.empty_iff.mp hnil).symm

private theorem list_take_sum_le {w : List ℕ} {a b : ℕ} (hab : a ≤ b) :
    (w.take a).sum ≤ (w.take b).sum := by
  have h1 : w.take a = (w.take b).take a := by
    rw [List.take_take, Nat.min_eq_left hab]
  rw [h1]
  have h2 := (List.take_append_drop a (w.take b)).symm
  conv_rhs => rw [h2, List.sum_append]
  exact Nat.le_add_right _ _

private theorem sum_cross_offset_le {w : List ℕ} (d : ℕ) :
    ((List.range w.length).map fun ℓ =>
      if 0 < d ∧ d ≤ ℓ then (w[ℓ]?.getD 0) + (w[ℓ - d]?.getD 0) else 0).sum ≤
    2 * w.sum := by
  have h1 : ∀ (m : ℕ) (hm : m ≤ w.length),
      ((List.range m).map fun ℓ =>
        if 0 < d ∧ d ≤ ℓ then w[ℓ]?.getD 0 else 0).sum ≤ (w.take m).sum := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, List.take_succ_eq_append_getElem (by omega), List.sum_append,
        List.sum_singleton, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have := ih (by omega)
      split_ifs <;> omega
  have h2 : ∀ (r : ℕ) (hr : r ≤ w.length),
      ((List.range r).map fun ℓ =>
        if 0 < d ∧ d ≤ ℓ then w[ℓ - d]?.getD 0 else 0).sum ≤ (w.take (r - d)).sum := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have hih := ih (by omega)
      by_cases hdr : 0 < d ∧ d ≤ r
      · split_ifs
        have hsub : r + 1 - d = (r - d) + 1 := by omega
        rw [hsub, List.take_succ_eq_append_getElem (by omega), List.sum_append,
          List.sum_singleton, List.getElem?_eq_getElem (by omega), Option.getD_some]
        omega
      · split_ifs
        rw [Nat.add_zero]
        exact le_trans hih (list_take_sum_le (by omega))
  have hadd : ∀ (xs : List ℕ) (f g : ℕ → ℕ),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
    intro xs f g
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  have hfn_eq : (fun ℓ => if 0 < d ∧ d ≤ ℓ then w[ℓ]?.getD 0 + w[ℓ - d]?.getD 0 else 0) =
      (fun ℓ => (if 0 < d ∧ d ≤ ℓ then w[ℓ]?.getD 0 else 0) +
        (if 0 < d ∧ d ≤ ℓ then w[ℓ - d]?.getD 0 else 0)) := by
    funext ℓ; split_ifs <;> simp
  rw [hfn_eq, hadd]
  have ha := h1 w.length le_rfl
  have hb := le_trans (h2 w.length le_rfl) (list_take_sum_le (Nat.sub_le w.length d))
  rw [List.take_length] at ha hb
  omega

private theorem processAllPartsLoop_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    (hS : Function.Injective S)
    (parts : Array (DecompPart n)) (revSorted : Array (List (Fin n)))
    (hrev : revSorted.size = parts.size)
    (hrev_eq : ∀ (t : ℕ) (ht : t < parts.size),
      revSorted[t]'(hrev.symm ▸ ht) = (parts[t]'ht).sorted.reverse)
    (hdec : IsAlternatingKDecomp k S (parts.toList.map fun p => (p.l, p.r)))
    (hpartsV : ∀ (t : ℕ) (ht : t < parts.size), DecompPartValid k S (parts[t]'ht))
    (hparts_r : ∀ (t : ℕ) (ht : t < parts.size), (parts[t]'ht).r ≤ n)
    {idx : List (Fin n)} (hrc : IsKRollercoasterSubseq k S idx)
    (hmax : idx.length = maxKRollercoasterLength k S)
    {rs : List ℕ} {ds : List Bool}
    (hds_pos : 0 < ds.length)
    (hrs : rs.length = ds.length + 1)
    (hrs0 : rs[0]'(by omega) = 0)
    (hrsend : rs[ds.length]'(by omega) = idx.length - 1)
    (hruns : ∀ (m : ℕ) (hm : m < ds.length),
      k ≤ rs[m + 1]'(by omega) - rs[m]'(by omega) + 1 ∧
      (if ds[m]'hm then IsIncRun (idx.map S) (rs[m]'(by omega)) (rs[m + 1]'(by omega))
       else IsDecRun (idx.map S) (rs[m]'(by omega)) (rs[m + 1]'(by omega))))
    (hdirs_alt : ∀ (m : ℕ) (hm : m + 1 < ds.length), ds[m + 1]'hm = !(ds[m]'(by omega))) :
    ∀ (cur : ℕ) (_hcur : cur ≤ parts.size) (st : NK2State n),
      DPTableValid k S st →
      (∀ (hcur_lt : cur < parts.size), CoveredBelow k idx rs ds st (parts[cur]'hcur_lt).l) →
      (cur = parts.size → CoveredBelow k idx rs ds st n) →
      let out := processAllPartsLoop S k parts revSorted hrev hparts_r cur st
      DPTableValid k S out.ret ∧
        CoveredBelow k idx rs ds out.ret n ∧
        out.time ≤
          (((List.range parts.size).drop cur).map fun ℓ =>
            (([1, 2, 3, 4] : List ℕ).map fun d =>
              if 0 < d ∧ d ≤ ℓ then
                2 * k * ((((parts.toList.map fun p => p.r - p.l)[ℓ]?.getD 0)) +
                  (((parts.toList.map fun p => p.r - p.l)[ℓ - d]?.getD 0)))
              else 0).sum +
            (120 * k * k + 32 * k + 10) *
              ((parts.toList.map fun p => p.r - p.l)[ℓ]?.getD 0)).sum := by
  intro cur
  induction hrem : parts.size - cur generalizing cur with
  | zero =>
    intro _hcur st hv _ hcov_n
    have hnot : ¬ cur < parts.size := by omega
    have hret : (processAllPartsLoop S k parts revSorted hrev hparts_r cur st).ret = st := by
      rw [processAllPartsLoop]; simp [hnot]
    have htime : (processAllPartsLoop S k parts revSorted hrev hparts_r cur st).time = 0 := by
      rw [processAllPartsLoop]; simp [hnot]
    dsimp only
    rw [hret, htime]
    exact ⟨hv, hcov_n (by omega), Nat.zero_le _⟩
  | succ d ih =>
    intro _hcur st hv hcov_cur _
    have hlt : cur < parts.size := by omega
    have hstep := processPart_spec hk hS parts revSorted hrev hrev_eq hdec hpartsV cur hlt
      (hparts_r cur hlt) hv hrc hmax hds_pos hrs hrs0 hrsend hruns hdirs_alt (hcov_cur hlt)
    set out1 := processPart S k parts revSorted hrev cur hlt (hparts_r cur hlt) st
    have hcov_next : ∀ (h1 : cur + 1 < parts.size),
        CoveredBelow k idx rs ds out1.ret (parts[cur + 1]'h1).l := by
      intro h1
      have hcont := hdec.contiguous cur (by simp [h1])
      simp only [List.getElem_map, Array.getElem_toList] at hcont
      rw [← hcont]
      exact hstep.2.2.1
    have hcov_end : cur + 1 = parts.size → CoveredBelow k idx rs ds out1.ret n := by
      intro heq
      have hend := hdec.end_n (by simp; omega)
      simp only [List.getElem_map, Array.getElem_toList] at hend
      have hidx : parts.size - 1 = cur := by omega
      have hrn : (parts[cur]'hlt).r = n := by simpa [hidx] using hend
      exact fun m hm pos hpos hlt' hlo hhi =>
        hstep.2.2.1 m hm pos hpos (hrn.symm ▸ hlt') hlo hhi
    have hrec := ih (cur + 1) (by omega) (by omega) out1.ret hstep.1 hcov_next hcov_end
    set recOut := processAllPartsLoop S k parts revSorted hrev hparts_r (cur + 1) out1.ret
    have hret :
        (processAllPartsLoop S k parts revSorted hrev hparts_r cur st).ret = recOut.ret := by
      rw [processAllPartsLoop]
      simp only [hlt, ↓reduceDIte, TimeM.ret_bind, out1, recOut]
    have htime : (processAllPartsLoop S k parts revSorted hrev hparts_r cur st).time =
        out1.time + recOut.time := by
      rw [processAllPartsLoop]
      simp only [hlt, ↓reduceDIte, TimeM.time_bind, out1, recOut]
    dsimp only
    rw [hret, htime]
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    rw [List.drop_eq_getElem_cons (by simp [hlt]), List.map_cons, List.sum_cons]
    simp only [List.getElem_range]
    let w := parts.toList.map fun p => p.r - p.l
    have hw_get : ∀ (t : ℕ) (ht : t < parts.size),
        w[t]?.getD 0 = (parts[t]'ht).r - (parts[t]'ht).l := by
      intro t ht
      rw [List.getElem?_eq_getElem (by simp [w, ht])]
      simp [w]
    have hterm_eq : ∀ d0,
        (if h : 0 < d0 ∧ d0 ≤ cur then
          2 * k * (((parts[cur]'hlt).r - (parts[cur]'hlt).l) +
            ((parts[cur - d0]'(by omega)).r - (parts[cur - d0]'(by omega)).l))
        else 0) =
        (if 0 < d0 ∧ d0 ≤ cur then
          2 * k * ((w[cur]?.getD 0) + (w[cur - d0]?.getD 0))
        else 0) := by
      intro d0
      split_ifs
      · rw [hw_get cur hlt, hw_get (cur - d0) (by omega)]
      · rfl
    have ht1 : out1.time ≤
        (([1, 2, 3, 4] : List ℕ).map fun d0 =>
          if 0 < d0 ∧ d0 ≤ cur then
            2 * k * ((w[cur]?.getD 0) + (w[cur - d0]?.getD 0))
          else 0).sum +
        (120 * k * k + 32 * k + 10) * (w[cur]?.getD 0) := by
      have h1 := hstep.2.2.2
      simp only [hterm_eq] at h1
      rwa [← hw_get cur hlt] at h1
    have htr := hrec.2.2
    exact le_trans (Nat.add_le_add ht1 htr) le_rfl

/-- Specification of Algorithm 2's table construction (`rollercoasterNK2Table`): produces a valid
DP table in at most `197 * n * k ^ 2` ticks, achieving `maxKRollercoasterLength k S`. -/
theorem rollercoasterNK2Table_spec {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    (hS : Function.Injective S) :
    let out := rollercoasterNK2Table k S
    DPTableValid k S out.ret ∧
      (0 < maxKRollercoasterLength k S →
        ∃ (j : Fin n) (dir : Bool),
          maxKRollercoasterLength k S ≤ (out.ret.getCell dir k j).len) ∧
      out.time ≤ 197 * n * k ^ 2 := by
  have hdec_spec := alternatingKDecomp_spec (k := k) hS (by omega)
  set decOut := alternatingKDecomp k S
  set parts := decOut.ret.toArray
  have hdec : IsAlternatingKDecomp k S (parts.toList.map fun p => (p.l, p.r)) := by
    simpa [parts] using hdec_spec.1
  have hpartsV : ∀ (t : ℕ) (ht : t < parts.size), DecompPartValid k S (parts[t]'ht) := by
    intro t ht
    have ht' : t < decOut.ret.length := by simpa [parts] using ht
    exact (hdec_spec.2.1 t ht').2
  have hparts_r : ∀ (t : ℕ) (ht : t < parts.size), (parts[t]'ht).r ≤ n :=
    fun t ht => (hpartsV t ht).r_le
  have hrev_spec := buildRevSortedLoop_spec parts 0 (Nat.zero_le _) #[] rfl (fun _ h => by omega)
  set revOut := buildRevSortedLoop parts 0 #[]
  have hcond : revOut.ret.size = parts.size ∧
      ∀ (t : ℕ) (ht : t < parts.size), (parts[t]'ht).r ≤ n := ⟨hrev_spec.1, hparts_r⟩
  have hrev_eq : ∀ (t : ℕ) (ht : t < parts.size),
      revOut.ret[t]'(hcond.1.symm ▸ ht) = (parts[t]'ht).sorted.reverse := hrev_spec.2.1
  have hw_sum : (parts.toList.map fun p => p.r - p.l).sum = n := sum_widths_le_n hdec
  have hrev_time : revOut.time ≤ 2 * n := by
    have h1 := hrev_spec.2.2
    rw [List.drop_zero] at h1
    have hlen_le : ∀ (t : ℕ) (ht : t < parts.size),
        (parts[t]'ht).sorted.length + 1 ≤ 2 * ((parts[t]'ht).r - (parts[t]'ht).l) := by
      intro t ht
      have hlen := decompPart_sorted_length (hpartsV t ht)
      have hlt := (hpartsV t ht).lt_r
      omega
    have hsum_le : (parts.toList.map fun p => p.sorted.length + 1).sum ≤
        2 * (parts.toList.map fun p => p.r - p.l).sum := by
      have haux : ∀ (ls : List (DecompPart n)),
          (∀ p ∈ ls, p.sorted.length + 1 ≤ 2 * (p.r - p.l)) →
          (ls.map fun p => p.sorted.length + 1).sum ≤ 2 * (ls.map fun p => p.r - p.l).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          have h1' := hls p (by simp)
          have h2' := ih fun q hq => hls q (List.mem_cons_of_mem p hq)
          omega
      exact haux parts.toList fun p hp => by
        rw [List.mem_iff_getElem] at hp
        obtain ⟨t, ht, rfl⟩ := hp
        exact hlen_le t (by simpa using ht)
    have hrev_t : revOut.time = (parts.toList.map fun p => p.sorted.length + 1).sum := by
      simpa [revOut, List.drop_zero] using hrev_spec.2.2
    omega
  obtain ⟨idx, hrc, hmax⟩ := exists_maxKRollercoaster k S
  let w := parts.toList.map fun p => p.r - p.l
  have hloop_time_bound :
      ((List.range parts.size).map fun ℓ =>
        (([1, 2, 3, 4] : List ℕ).map fun d =>
          if 0 < d ∧ d ≤ ℓ then
            2 * k * ((w[ℓ]?.getD 0) + (w[ℓ - d]?.getD 0))
          else 0).sum +
        (120 * k * k + 32 * k + 10) * (w[ℓ]?.getD 0)).sum ≤
      (120 * k * k + 48 * k + 10) * n := by
    have hadd : ∀ (xs : List ℕ) (f g : ℕ → ℕ),
        (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
      intro xs f g
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    rw [hadd]
    have hcross_sum :
        ((List.range parts.size).map fun ℓ =>
          (([1, 2, 3, 4] : List ℕ).map fun d =>
            if 0 < d ∧ d ≤ ℓ then 2 * k * (w[ℓ]?.getD 0 + w[ℓ - d]?.getD 0) else 0).sum).sum ≤
        16 * k * n := by
      have hswap : ∀ (d : ℕ),
          ((List.range parts.size).map fun ℓ =>
            if 0 < d ∧ d ≤ ℓ then 2 * k * (w[ℓ]?.getD 0 + w[ℓ - d]?.getD 0) else 0).sum ≤
          4 * k * n := by
        intro d
        have hpull : ∀ (xs : List ℕ) (f : ℕ → ℕ),
            (xs.map fun x => 2 * k * f x).sum = 2 * k * (xs.map f).sum := by
          intro xs f
          induction xs with
          | nil => simp
          | cons x xs ih => simp [ih, Nat.mul_add]
        have hfeq :
            (fun ℓ => if 0 < d ∧ d ≤ ℓ then 2 * k * (w[ℓ]?.getD 0 + w[ℓ - d]?.getD 0) else 0) =
            (fun ℓ => 2 * k * (if 0 < d ∧ d ≤ ℓ then w[ℓ]?.getD 0 + w[ℓ - d]?.getD 0 else 0)) := by
          funext ℓ; split_ifs <;> simp
        rw [hfeq, hpull]
        have hwl : parts.size = w.length := by simp [w]
        rw [hwl]
        have hs := sum_cross_offset_le (w := w) d
        have hws : w.sum = n := hw_sum
        have hle := Nat.mul_le_mul_left (2 * k) hs
        rw [hws] at hle
        nlinarith
      have hexp : ∀ ℓ,
          (([1, 2, 3, 4] : List ℕ).map fun d =>
            if 0 < d ∧ d ≤ ℓ then 2 * k * (w[ℓ]?.getD 0 + w[ℓ - d]?.getD 0) else 0).sum =
          (if 0 < 1 ∧ 1 ≤ ℓ then 2 * k * (w[ℓ]?.getD 0 + w[ℓ - 1]?.getD 0) else 0) +
          ((if 0 < 2 ∧ 2 ≤ ℓ then 2 * k * (w[ℓ]?.getD 0 + w[ℓ - 2]?.getD 0) else 0) +
          ((if 0 < 3 ∧ 3 ≤ ℓ then 2 * k * (w[ℓ]?.getD 0 + w[ℓ - 3]?.getD 0) else 0) +
           (if 0 < 4 ∧ 4 ≤ ℓ then 2 * k * (w[ℓ]?.getD 0 + w[ℓ - 4]?.getD 0) else 0))) := by
        intro ℓ; simp
      simp only [hexp]
      rw [hadd, hadd, hadd]
      have s1 := hswap 1; have s2 := hswap 2; have s3 := hswap 3; have s4 := hswap 4
      nlinarith
    have hintra_sum :
        ((List.range parts.size).map fun ℓ =>
          (120 * k * k + 32 * k + 10) * (w[ℓ]?.getD 0)).sum =
        (120 * k * k + 32 * k + 10) * n := by
      have hpull : ∀ (xs : List ℕ) (c : ℕ) (f : ℕ → ℕ),
          (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
        intro xs c f
        induction xs with
        | nil => simp
        | cons x xs ih => simp [ih, Nat.mul_add]
      rw [hpull]
      have hsum_w : ((List.range parts.size).map fun ℓ => w[ℓ]?.getD 0).sum = w.sum := by
        have hwl : parts.size = w.length := by simp [w]
        rw [hwl]
        have haux : ∀ (m : ℕ) (hm : m ≤ w.length),
            ((List.range m).map fun ℓ => w[ℓ]?.getD 0).sum = (w.take m).sum := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, List.take_succ_eq_append_getElem (by omega), List.sum_append,
              List.sum_singleton, List.getElem?_eq_getElem (by omega), Option.getD_some,
              ih (by omega)]
        simpa using haux w.length le_rfl
      rw [hsum_w, hw_sum]
    rw [hintra_sum]
    nlinarith
  have htotal_time_arith : ∀ (loopT : ℕ),
      loopT ≤ (120 * k * k + 48 * k + 10) * n →
      decOut.time + (revOut.time + (2 * (k + 1) * n + loopT)) ≤ 197 * n * k ^ 2 := by
    intro loopT hlt
    have hlog_le : Nat.log 2 k ≤ k := le_of_lt (Nat.log_lt_self 2 (by omega))
    have hdec_t : decOut.time ≤ n * (3 * k + 10) :=
      le_trans hdec_spec.2.2 (Nat.mul_le_mul_left n (by omega))
    have hsq : k ^ 2 = k * k := sq k
    rw [hsq]
    nlinarith
  have hcond_dec : ∀ (t : ℕ) (ht : t < decOut.ret.length), (decOut.ret[t]'ht).r ≤ n :=
    fun t ht => (hdec_spec.2.1 t ht).2.r_le
  have hcond_rev : revOut.ret.size = decOut.ret.length := by simpa [parts] using hcond.1
  set loopOut := processAllPartsLoop S k parts revOut.ret hcond.1 hcond.2 0 (NK2State.empty k n)
  have hout_ret : (rollercoasterNK2Table k S).ret = loopOut.ret := by
    simp [rollercoasterNK2Table, decOut, parts, revOut, hcond_dec, hcond_rev, loopOut]
  have hout_time : (rollercoasterNK2Table k S).time =
      decOut.time + (revOut.time + (2 * (k + 1) * n + loopOut.time)) := by
    simp [rollercoasterNK2Table, decOut, parts, revOut, hcond_dec, hcond_rev, loopOut]
  by_cases hnil : idx = []
  · have hmax0 : maxKRollercoasterLength k S = 0 := by rw [← hmax, hnil]; rfl
    have hloop_vt : ∀ (cur : ℕ) (_hcur : cur ≤ parts.size) (st : NK2State n),
        DPTableValid k S st →
        let out := processAllPartsLoop S k parts revOut.ret hcond.1 hcond.2 cur st
        DPTableValid k S out.ret ∧
          out.time ≤
            (((List.range parts.size).drop cur).map fun ℓ =>
              (([1, 2, 3, 4] : List ℕ).map fun d =>
                if 0 < d ∧ d ≤ ℓ then
                  2 * k * ((w[ℓ]?.getD 0) + (w[ℓ - d]?.getD 0))
                else 0).sum +
              (120 * k * k + 32 * k + 10) * (w[ℓ]?.getD 0)).sum := by
      intro cur
      induction hrem : parts.size - cur generalizing cur with
      | zero =>
        intro _ st hv
        have hnot : ¬ cur < parts.size := by omega
        have hr1 : (processAllPartsLoop S k parts revOut.ret hcond.1 hcond.2 cur st).ret = st := by
          rw [processAllPartsLoop]; simp [hnot]
        have ht1 : (processAllPartsLoop S k parts revOut.ret hcond.1 hcond.2 cur st).time = 0 := by
          rw [processAllPartsLoop]; simp [hnot]
        dsimp only; rw [hr1, ht1]; exact ⟨hv, Nat.zero_le _⟩
      | succ d ih =>
        intro _ st hv
        have hlt : cur < parts.size := by omega
        have hbounds : ∀ (a b : ℕ) (ha : a < parts.size) (hb : b < parts.size),
            a < b → (parts[a]'ha).r ≤ (parts[b]'hb).l := fun a b ha hb hab => by
          have hb' := hdec.bounds_mono a b (by simp [ha]) (by simp [hb]) hab
          simp only [List.getElem_map, Array.getElem_toList] at hb'
          exact hb'
        have h0 := crossPartOffsetsLoop_spec hk parts revOut.ret hcond.1 hrev_eq hpartsV hbounds
          cur hlt [1, 2, 3, 4] st hv
        set s0 := crossPartOffsetsLoop S k parts revOut.ret cur hlt hcond.1 [1, 2, 3, 4] st
        have h1 := intraPartIter_spec hk (hpartsV cur hlt) (hparts_r cur hlt) h0.1
        set s1 := intraPartIter S k (parts[cur]'hlt) (hparts_r cur hlt) s0.ret
        have h2 := intraPartIter_spec hk (hpartsV cur hlt) (hparts_r cur hlt) h1.1
        set s2 := intraPartIter S k (parts[cur]'hlt) (hparts_r cur hlt) s1.ret
        have h3 := intraPartIter_spec hk (hpartsV cur hlt) (hparts_r cur hlt) h2.1
        set s3 := intraPartIter S k (parts[cur]'hlt) (hparts_r cur hlt) s2.ret
        have h4 := intraPartIter_spec hk (hpartsV cur hlt) (hparts_r cur hlt) h3.1
        set s4 := intraPartIter S k (parts[cur]'hlt) (hparts_r cur hlt) s3.ret
        have h5 := relaxInitRange_spec hk (le_of_lt (hpartsV cur hlt).lt_r) (hparts_r cur hlt) h4.1
        set s5 := relaxInitRange k (parts[cur]'hlt).l (parts[cur]'hlt).r (hparts_r cur hlt) s4.ret
        set pOut := processPart S k parts revOut.ret hcond.1 cur hlt (hparts_r cur hlt) st
        have hp_ret : pOut.ret = s5.ret := by simp [pOut, processPart, s0, s1, s2, s3, s4, s5]
        have hp_time :
            pOut.time = s0.time + (s1.time + (s2.time + (s3.time + (s4.time + s5.time)))) := by
          simp [pOut, processPart, s0, s1, s2, s3, s4, s5]
        have hrec := ih (cur + 1) (by omega) (by omega) pOut.ret (hp_ret ▸ h5.1)
        set rOut := processAllPartsLoop S k parts revOut.ret hcond.1 hcond.2 (cur + 1) pOut.ret
        have hret' :
            (processAllPartsLoop S k parts revOut.ret hcond.1 hcond.2 cur st).ret = rOut.ret := by
          rw [processAllPartsLoop]; simp only [hlt, ↓reduceDIte, TimeM.ret_bind, pOut, rOut]
        have htime' : (processAllPartsLoop S k parts revOut.ret hcond.1 hcond.2 cur st).time =
            pOut.time + rOut.time := by
          rw [processAllPartsLoop]; simp only [hlt, ↓reduceDIte, TimeM.time_bind, pOut, rOut]
        dsimp only; rw [hret', htime']
        refine ⟨hrec.1, ?_⟩
        rw [List.drop_eq_getElem_cons (by simp [hlt]), List.map_cons, List.sum_cons]
        simp only [List.getElem_range]
        have hw_get : ∀ (t : ℕ) (ht : t < parts.size),
            w[t]?.getD 0 = (parts[t]'ht).r - (parts[t]'ht).l := by
          intro t ht
          rw [List.getElem?_eq_getElem (by simp [w, ht])]
          simp [w]
        have hterm_eq : ∀ d0,
            (if h : 0 < d0 ∧ d0 ≤ cur then
              2 * k * (((parts[cur]'hlt).r - (parts[cur]'hlt).l) +
                ((parts[cur - d0]'(by omega)).r - (parts[cur - d0]'(by omega)).l))
            else 0) =
            (if 0 < d0 ∧ d0 ≤ cur then 2 * k * (w[cur]?.getD 0 + w[cur - d0]?.getD 0) else 0) := by
          intro d0
          split_ifs
          · rw [hw_get cur hlt, hw_get (cur - d0) (by omega)]
          · rfl
        have ht0 := h0.2.2.2.2; simp only [hterm_eq] at ht0
        have ht1 := h1.2.2.2; have ht2 := h2.2.2.2; have ht3 := h3.2.2.2; have ht4 := h4.2.2.2
        have ht5 := h5.2.2.2; have htr := hrec.2
        rw [hw_get cur hlt] at ht0 ⊢
        nlinarith
    have hlp := hloop_vt 0 (Nat.zero_le _) (NK2State.empty k n) (dpTableValid_empty k S)
    dsimp only
    rw [hout_ret, hout_time]
    refine ⟨hlp.1, fun hpos => by omega, htotal_time_arith loopOut.time ?_⟩
    simpa [List.drop_zero] using le_trans hlp.2 hloop_time_bound
  · have hadj : AdjDistinct (idx.map S) :=
      (isKRollercoasterSubseq_iff.mp hrc).1.adjDistinct_map hS
    obtain ⟨rs, ds, hds_pos, hrs, hrs0, hrsend, hruns, hdirs_alt⟩ :=
      exists_run_decomp (by omega) hadj (isKRollercoasterSubseq_iff.mp hrc).2 (by simp [hnil])
    simp only [List.length_map] at hrsend
    have hcov0 : ∀ (h0 : 0 < parts.size),
        CoveredBelow k idx rs ds (NK2State.empty k n) (parts[0]'h0).l := by
      intro h0 m hm pos hpos hlt
      have hs0 := hdec.start_zero (by simp [h0])
      simp only [List.getElem_map, Array.getElem_toList] at hs0
      omega
    have hcov_empty_n : 0 = parts.size → CoveredBelow k idx rs ds (NK2State.empty k n) n := by
      intro h0 m hm pos hpos hlt
      have hnil_p : parts.toList.map (fun p => (p.l, p.r)) = [] :=
        List.eq_nil_of_length_eq_zero (by simp [← h0])
      have hn0 : n = 0 := hdec.empty_iff.mp hnil_p
      omega
    have hlp := processAllPartsLoop_spec hk hS parts revOut.ret hcond.1 hrev_eq hdec hpartsV
      hparts_r hrc hmax hds_pos hrs hrs0 hrsend hruns hdirs_alt 0 (Nat.zero_le _)
      (NK2State.empty k n) (dpTableValid_empty k S) hcov0 hcov_empty_n
    dsimp only
    rw [hout_ret, hout_time]
    refine ⟨hlp.1, fun _ => ?_, htotal_time_arith loopOut.time ?_⟩
    · have hlen_pos : 0 < idx.length := List.length_pos_of_ne_nil hnil
      let lastM := ds.length - 1
      have hlm : lastM < ds.length := by omega
      have hlm1 : lastM + 1 = ds.length := by omega
      have hlast_pos : idx.length - 1 < idx.length := by omega
      have hget_m : rs[lastM]?.getD 0 = rs[lastM]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      have hget_m1 : rs[lastM + 1]?.getD 0 = idx.length - 1 := by
        rw [List.getElem?_eq_getElem (by omega)]
        simpa [hlm1] using hrsend
      have hrm_len := (hruns lastM hlm).1
      have hrm_end : rs[lastM + 1]'(by omega) = idx.length - 1 := by simpa [hlm1] using hrsend
      have hcov_end := (hlp.2.1 lastM hlm (idx.length - 1) hlast_pos
        (idx[idx.length - 1]'hlast_pos).isLt
        (by rw [hget_m]; omega) (by rw [hget_m1])).2 (by rw [hget_m]; omega)
      rw [hget_m] at hcov_end
      have hmin_k : min (idx.length - 1 - rs[lastM]'(by omega) + 1) k = k := by omega
      rw [hmin_k] at hcov_end
      change idx.length - 1 + 1 ≤
        (loopOut.ret.getCell (ds[lastM]'hlm) k (idx[idx.length - 1]'hlast_pos)).len at hcov_end
      exact ⟨idx[idx.length - 1]'hlast_pos, ds[lastM]'hlm, by omega⟩
    · simpa [List.drop_zero] using le_trans hlp.2.2 hloop_time_bound

/-- **Theorem 3** (`\label{nk-squared}`, `main.tex:446-448`) and **Section 5 Recovery**
(`main.tex:808-812`): for every injective sequence `S : Fin n → α` and `k ≥ 3`, Algorithm 2
(`rollercoasterNK2 k S`) computes the exact length `maxKRollercoasterLength k S` and reconstructs
an actual longest $k$-rollercoaster subsequence of `S` in at most `200 * n * k ^ 2` ticks
($O(nk^2)$ time), where the Section 5 traceback itself takes at most `3 * n` ticks ($O(n)$). -/
theorem rollercoaster_nk2_theorem {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    (hS : Function.Injective S) :
    let out := rollercoasterNK2 k S
    out.ret.1 = maxKRollercoasterLength k S ∧
      IsKRollercoasterSubseq k S out.ret.2 ∧
      out.ret.2.length = maxKRollercoasterLength k S ∧
      out.time ≤ 200 * n * k ^ 2 := by
  have htab := rollercoasterNK2Table_spec hk hS
  set tabOut := rollercoasterNK2Table k S
  have hrec := recoverRollercoasterNK2_spec hk hS htab.1
  set recOut := recoverRollercoasterNK2 k tabOut.ret
  have hret : (rollercoasterNK2 k S).ret = (recOut.ret.length, recOut.ret) := by
    simp [rollercoasterNK2, tabOut, recOut]
  have htime : (rollercoasterNK2 k S).time = tabOut.time + recOut.time := by
    simp [rollercoasterNK2, tabOut, recOut]
  have hlen_le : recOut.ret.length ≤ maxKRollercoasterLength k S :=
    length_le_maxKRollercoasterLength hrec.1
  have hlen_ge : maxKRollercoasterLength k S ≤ recOut.ret.length := by
    by_cases h0 : maxKRollercoasterLength k S = 0
    · omega
    · obtain ⟨j, dir, hle⟩ := htab.2.1 (by omega)
      exact le_trans hle (hrec.2.1 j dir)
  have hlen_eq : recOut.ret.length = maxKRollercoasterLength k S := le_antisymm hlen_le hlen_ge
  dsimp only
  rw [hret, htime]
  refine ⟨hlen_eq, hrec.1, hlen_eq, ?_⟩
  have ht1 : tabOut.time ≤ 197 * n * k ^ 2 := htab.2.2
  have ht2 : recOut.time ≤ 3 * n := hrec.2.2
  have hsq : k ^ 2 = k * k := sq k
  have hk2 : 1 ≤ k * k := by nlinarith
  rw [hsq] at ht1 ⊢
  nlinarith

end Algorithm2

end Papers.arxiv_1810_07422
