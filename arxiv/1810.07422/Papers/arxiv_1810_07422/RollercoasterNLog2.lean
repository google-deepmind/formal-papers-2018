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


public import Papers.arxiv_1810_07422.RollercoasterNLog2Props
public import Papers.arxiv_1810_07422.MongeSMAWK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $O(n \log^2 n)$ Algorithm for Longest $k$-Rollercoasters (Section 4, Lemma 8 & Theorem 4)

This module formalizes the divide-and-conquer algorithm of Section 4 (`main.tex:725-803`) of
Gawrychowski, Manea, and Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`),
together with the predecessor tables `Pred_inc` and `Pred_dec` needed for Section 5's
$O(n \log n)$ recovery:

1. **Lemma 8** (`\label{lem:zlozonosc}`, `computeMidStep_spec`): computing $\mathrm{inc}_m[m:j]$
   and $\mathrm{dec}_m[m:j]$ (with predecessors) in $O((j - i + 1) \log n)$ time via Corollary 1
   and Tiskin's range-LIS/LDS oracles.
2. **Algorithm 3** (`\label{alg:log2}`, `computeNLog2Rec`) and **Theorem 4**
   (`rollercoaster_nlog2_theorem`, `main.tex:791-793`): computing `maxKRollercoasterLength k S`
   and valid predecessor tables in $O(n \log^2 n)$ time.

## Main definitions

* `Papers.arxiv_1810_07422.NLog2State`, `PredIncValid`, `PredDecValid`, `PredIncFinal`,
  `PredDecFinal`: dynamic programming arrays and predecessor invariants.
* `Papers.arxiv_1810_07422.computeMidStep`, `computeNLog2Rec`, `computeRollercoasterNLog2`:
  Lemma 8 step, Algorithm 3 divide-and-conquer recursion, and full $O(n \log^2 n)$ driver.

## Main results

* `Papers.arxiv_1810_07422.computeMidStep_spec` (**Lemma 8**).
* `Papers.arxiv_1810_07422.computeNLog2Rec_spec`: exactness and $O(L \log L \log n)$ time
  bound of Algorithm 3.
* `Papers.arxiv_1810_07422.rollercoaster_nlog2_theorem` (**Theorem 4**, `main.tex:791-793`).
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section Algorithm3

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Dynamic programming arrays maintained by Algorithm 3 (`main.tex:725-741, 815-820`),
indexed by `0..n` (positions `1..n` correspond to 1-indexed prefixes `S[0..x)`). -/
structure NLog2State where
  /-- Current $\mathrm{inc}$ DP values (`size = n + 1`). -/
  inc : Array ℕ
  /-- Current $\mathrm{dec}$ DP values (`size = n + 1`). -/
  dec : Array ℕ
  /-- Predecessor split indices `Pred_inc` (`none` = single run, `some p` = glue after `dec[p]`). -/
  predInc : Array (Option ℕ)
  /-- Predecessor split indices `Pred_dec` (`none` = single run, `some p` = glue after `inc[p]`). -/
  predDec : Array (Option ℕ)

/-- Array-size validity for `NLog2State`. -/
structure NLog2State.Sized (st : NLog2State) (n : ℕ) : Prop where
  inc_sz : st.inc.size = n + 1
  dec_sz : st.dec.size = n + 1
  predInc_sz : st.predInc.size = n + 1
  predDec_sz : st.predDec.size = n + 1

/-- Invariant for `st.inc[x]` and `st.predInc[x]` at cutoff `d` (`1 ≤ x ≤ n`). -/
def PredIncValid (k : ℕ) (S : Fin n → α) (st : NLog2State) (hsz : st.Sized n)
    (d x : ℕ) (hx : x ≤ n) : Prop :=
  st.inc[x]'(by rw [hsz.inc_sz]; omega) = incBounded k S d x ∧
    match st.predInc[x]'(by rw [hsz.predInc_sz]; omega) with
    | none => st.inc[x]'(by rw [hsz.inc_sz]; omega) = incSingle k S x
    | some p =>
      1 ≤ p ∧ p < d ∧ p < x ∧ k ≤ lisRange S (p - 1) x ∧ 0 < decLen k S p ∧
        st.inc[x]'(by rw [hsz.inc_sz]; omega) = decLen k S p + lisRange S (p - 1) x - 1

/-- Invariant for `st.dec[x]` and `st.predDec[x]` at cutoff `d` (`1 ≤ x ≤ n`). -/
def PredDecValid (k : ℕ) (S : Fin n → α) (st : NLog2State) (hsz : st.Sized n)
    (d x : ℕ) (hx : x ≤ n) : Prop :=
  st.dec[x]'(by rw [hsz.dec_sz]; omega) = decBounded k S d x ∧
    match st.predDec[x]'(by rw [hsz.predDec_sz]; omega) with
    | none => st.dec[x]'(by rw [hsz.dec_sz]; omega) = decSingle k S x
    | some p =>
      1 ≤ p ∧ p < d ∧ p < x ∧ k ≤ ldsRange S (p - 1) x ∧ 0 < incLen k S p ∧
        st.dec[x]'(by rw [hsz.dec_sz]; omega) = incLen k S p + ldsRange S (p - 1) x - 1

/-- Finalized invariant for `st.inc[x]` and `st.predInc[x]` (`st.inc[x] = incLen k S x`). -/
def PredIncFinal (k : ℕ) (S : Fin n → α) (st : NLog2State) (hsz : st.Sized n)
    (x : ℕ) (hx : x ≤ n) : Prop :=
  st.inc[x]'(by rw [hsz.inc_sz]; omega) = incLen k S x ∧
    match st.predInc[x]'(by rw [hsz.predInc_sz]; omega) with
    | none => st.inc[x]'(by rw [hsz.inc_sz]; omega) = incSingle k S x
    | some p =>
      1 ≤ p ∧ p < x ∧ k ≤ lisRange S (p - 1) x ∧ 0 < decLen k S p ∧
        st.inc[x]'(by rw [hsz.inc_sz]; omega) = decLen k S p + lisRange S (p - 1) x - 1

/-- Finalized invariant for `st.dec[x]` and `st.predDec[x]` (`st.dec[x] = decLen k S x`). -/
def PredDecFinal (k : ℕ) (S : Fin n → α) (st : NLog2State) (hsz : st.Sized n)
    (x : ℕ) (hx : x ≤ n) : Prop :=
  st.dec[x]'(by rw [hsz.dec_sz]; omega) = decLen k S x ∧
    match st.predDec[x]'(by rw [hsz.predDec_sz]; omega) with
    | none => st.dec[x]'(by rw [hsz.dec_sz]; omega) = decSingle k S x
    | some p =>
      1 ≤ p ∧ p < x ∧ k ≤ ldsRange S (p - 1) x ∧ 0 < incLen k S p ∧
        st.dec[x]'(by rw [hsz.dec_sz]; omega) = incLen k S p + ldsRange S (p - 1) x - 1

/-- Value component of `PredIncFinal`. -/
theorem PredIncFinal.inc_eq {k x : ℕ} {S : Fin n → α} {st : NLog2State}
    {hsz : st.Sized n} {hx : x ≤ n} (h : PredIncFinal k S st hsz x hx) :
    st.inc[x]'(by rw [hsz.inc_sz]; omega) = incLen k S x := h.1

/-- Predecessor component of `PredIncFinal`. -/
theorem PredIncFinal.pred_spec {k x : ℕ} {S : Fin n → α} {st : NLog2State}
    {hsz : st.Sized n} {hx : x ≤ n} (h : PredIncFinal k S st hsz x hx) :
    match st.predInc[x]'(by rw [hsz.predInc_sz]; omega) with
    | none => st.inc[x]'(by rw [hsz.inc_sz]; omega) = incSingle k S x
    | some p =>
      1 ≤ p ∧ p < x ∧ k ≤ lisRange S (p - 1) x ∧ 0 < decLen k S p ∧
        st.inc[x]'(by rw [hsz.inc_sz]; omega) = decLen k S p + lisRange S (p - 1) x - 1 := h.2

/-- Value component of `PredDecFinal`. -/
theorem PredDecFinal.dec_eq {k x : ℕ} {S : Fin n → α} {st : NLog2State}
    {hsz : st.Sized n} {hx : x ≤ n} (h : PredDecFinal k S st hsz x hx) :
    st.dec[x]'(by rw [hsz.dec_sz]; omega) = decLen k S x := h.1

/-- Predecessor component of `PredDecFinal`. -/
theorem PredDecFinal.pred_spec {k x : ℕ} {S : Fin n → α} {st : NLog2State}
    {hsz : st.Sized n} {hx : x ≤ n} (h : PredDecFinal k S st hsz x hx) :
    match st.predDec[x]'(by rw [hsz.predDec_sz]; omega) with
    | none => st.dec[x]'(by rw [hsz.dec_sz]; omega) = decSingle k S x
    | some p =>
      1 ≤ p ∧ p < x ∧ k ≤ ldsRange S (p - 1) x ∧ 0 < incLen k S p ∧
        st.dec[x]'(by rw [hsz.dec_sz]; omega) = incLen k S p + ldsRange S (p - 1) x - 1 := h.2

private theorem predIncValid_to_final {k d x : ℕ} {S : Fin n → α} {st : NLog2State}
    {hsz : st.Sized n} (hk : 2 ≤ k) (hS : Function.Injective S)
    (hxn : x ≤ n) (hd : x + 1 < d + k)
    (hv : PredIncValid k S st hsz d x hxn) : PredIncFinal k S st hsz x hxn := by
  refine ⟨hv.1.trans (obs_inc_bounded_eq hk hS hd), ?_⟩
  have h2 := hv.2
  cases hp : st.predInc[x]'(by rw [hsz.predInc_sz]; omega) with
  | none => rw [hp] at h2; exact h2
  | some p => rw [hp] at h2; exact ⟨h2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩

private theorem predDecValid_to_final {k d x : ℕ} {S : Fin n → α} {st : NLog2State}
    {hsz : st.Sized n} (hk : 2 ≤ k) (hS : Function.Injective S)
    (hxn : x ≤ n) (hd : x + 1 < d + k)
    (hv : PredDecValid k S st hsz d x hxn) : PredDecFinal k S st hsz x hxn := by
  refine ⟨hv.1.trans (obs_dec_bounded_eq hk hS hd), ?_⟩
  have h2 := hv.2
  cases hp : st.predDec[x]'(by rw [hsz.predDec_sz]; omega) with
  | none => rw [hp] at h2; exact h2
  | some p => rw [hp] at h2; exact ⟨h2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩

/-- Apply column-maxima updates from `colMax` onto `arr` and `pred` for positions `mid + c`. -/
private def applyColMaxLoop {m cLen : ℕ} (lo mid : ℕ)
    (colMax : Array (Option (Fin m × ℤ))) (cur : ℕ)
    (arr : Array ℕ) (pred : Array (Option ℕ)) : TimeM ℕ (Array ℕ × Array (Option ℕ)) :=
  if cur < cLen then do
    TimeM.tick 1
    let idx := mid + cur
    let (arr', pred') :=
      match colMax[cur]? with
      | some (some (rStar, vStar)) =>
        let cand := vStar.toNat
        if hidx : idx < arr.size ∧ idx < pred.size then
          if arr[idx]'hidx.1 < cand then
            (arr.set idx cand hidx.1, pred.set idx (some (lo + rStar.val)) hidx.2)
          else (arr, pred)
        else (arr, pred)
      | _ => (arr, pred)
    applyColMaxLoop (cLen := cLen) lo mid colMax (cur + 1) arr' pred'
  else
    pure (arr, pred)
termination_by cLen - cur

private theorem applyColMaxLoop_spec {m cLen : ℕ} (lo mid : ℕ)
    (colMax : Array (Option (Fin m × ℤ))) (hcolSz : colMax.size = cLen) :
    ∀ (d cur : ℕ), cLen - cur = d → cur ≤ cLen →
      ∀ (arr : Array ℕ) (pred : Array (Option ℕ)),
      let out := applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred
      ∃ (hsz1 : out.ret.1.size = arr.size) (hsz2 : out.ret.2.size = pred.size),
        (∀ (x : ℕ) (hx1 : x < arr.size) (hx2 : x < pred.size),
          (x < mid + cur ∨ mid + cLen ≤ x) →
          out.ret.1[x]'(hsz1.symm ▸ hx1) = arr[x]'hx1 ∧
          out.ret.2[x]'(hsz2.symm ▸ hx2) = pred[x]'hx2) ∧
        (∀ (c : ℕ) (_hc : cur ≤ c) (hc' : c < cLen)
          (hidx1 : mid + c < arr.size) (hidx2 : mid + c < pred.size),
          match colMax[c]'(hcolSz.symm ▸ hc') with
          | none =>
            out.ret.1[mid + c]'(hsz1.symm ▸ hidx1) = arr[mid + c]'hidx1 ∧
            out.ret.2[mid + c]'(hsz2.symm ▸ hidx2) = pred[mid + c]'hidx2
          | some (rStar, vStar) =>
            out.ret.1[mid + c]'(hsz1.symm ▸ hidx1) = max (arr[mid + c]'hidx1) vStar.toNat ∧
            out.ret.2[mid + c]'(hsz2.symm ▸ hidx2) =
              if arr[mid + c]'hidx1 < vStar.toNat then some (lo + rStar.val)
              else pred[mid + c]'hidx2) ∧
        out.time = d := by
  intro d
  induction d with
  | zero =>
    intro cur hrem hcur arr pred
    have hnot : ¬ cur < cLen := by omega
    have hret : (applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred).ret = (arr, pred) := by
      rw [applyColMaxLoop]; simp [hnot]
    have htime : (applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred).time = 0 := by
      rw [applyColMaxLoop]; simp [hnot]
    have hsz1 : (applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred).ret.1.size =
        arr.size := by rw [hret]
    have hsz2 : (applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred).ret.2.size =
        pred.size := by rw [hret]
    refine ⟨hsz1, hsz2, fun x hx1 hx2 _ => ?_, fun _ hc hc' _ _ => by omega, htime⟩
    have hge : ∀ (p : Array ℕ × Array (Option ℕ)) (hp : p = (arr, pred))
        (h1 : p.1.size = arr.size) (h2 : p.2.size = pred.size),
        p.1[x]'(h1.symm ▸ hx1) = arr[x]'hx1 ∧ p.2[x]'(h2.symm ▸ hx2) = pred[x]'hx2 := by
      rintro _ rfl _ _; exact ⟨rfl, rfl⟩
    exact hge _ hret hsz1 hsz2
  | succ d ih =>
    intro cur hrem hcur arr pred
    have hlt : cur < cLen := by omega
    have hcur_col : cur < colMax.size := by rw [hcolSz]; exact hlt
    let idx := mid + cur
    let stepPair : Array ℕ × Array (Option ℕ) :=
      match colMax[cur]'hcur_col with
      | some (rStar, vStar) =>
        if hidx : idx < arr.size ∧ idx < pred.size then
          if arr[idx]'hidx.1 < vStar.toNat then
            (arr.set idx vStar.toNat hidx.1, pred.set idx (some (lo + rStar.val)) hidx.2)
          else (arr, pred)
        else (arr, pred)
      | none => (arr, pred)
    have hsz1 : stepPair.1.size = arr.size := by
      dsimp only [stepPair]; cases colMax[cur]'hcur_col with
      | none => rfl
      | some p => dsimp only; split_ifs <;> simp
    have hsz2 : stepPair.2.size = pred.size := by
      dsimp only [stepPair]; cases colMax[cur]'hcur_col with
      | none => rfl
      | some p => dsimp only; split_ifs <;> simp
    have hstep_ne : ∀ (x : ℕ) (hx1 : x < arr.size) (hx2 : x < pred.size)
        (hs1 : x < stepPair.1.size) (hs2 : x < stepPair.2.size), x ≠ idx →
        stepPair.1[x]'hs1 = arr[x]'hx1 ∧ stepPair.2[x]'hs2 = pred[x]'hx2 := by
      intro x hx1 hx2 hs1 hs2 hne
      cases hcm : colMax[cur]'hcur_col with
      | none =>
        have hsp : stepPair = (arr, pred) := by dsimp only [stepPair]; rw [hcm]
        revert hs1 hs2; rw [hsp]; intro _ _; exact ⟨rfl, rfl⟩
      | some p =>
        obtain ⟨rStar, vStar⟩ := p
        by_cases hidx : idx < arr.size ∧ idx < pred.size
        · by_cases hlt' : arr[idx]'hidx.1 < vStar.toNat
          · have hsp : stepPair =
                (arr.set idx vStar.toNat hidx.1, pred.set idx (some (lo + rStar.val)) hidx.2) := by
              dsimp only [stepPair]; rw [hcm]; simp [hidx, hlt']
            revert hs1 hs2; rw [hsp]; intro _ _
            exact ⟨Array.getElem_set_ne hidx.1 hx1 (Ne.symm hne),
              Array.getElem_set_ne hidx.2 hx2 (Ne.symm hne)⟩
          · have hsp : stepPair = (arr, pred) := by
              dsimp only [stepPair]; rw [hcm]; simp [hidx, hlt']
            revert hs1 hs2; rw [hsp]; intro _ _; exact ⟨rfl, rfl⟩
        · have hsp : stepPair = (arr, pred) := by
            dsimp only [stepPair]; rw [hcm]; simp [hidx]
          revert hs1 hs2; rw [hsp]; intro _ _; exact ⟨rfl, rfl⟩
    have hstep_eq : ∀ (hidx1 : idx < arr.size) (hidx2 : idx < pred.size)
        (hs1 : idx < stepPair.1.size) (hs2 : idx < stepPair.2.size),
        match colMax[cur]'hcur_col with
        | none =>
          stepPair.1[idx]'hs1 = arr[idx]'hidx1 ∧
          stepPair.2[idx]'hs2 = pred[idx]'hidx2
        | some (rStar, vStar) =>
          stepPair.1[idx]'hs1 = max (arr[idx]'hidx1) vStar.toNat ∧
          stepPair.2[idx]'hs2 =
            if arr[idx]'hidx1 < vStar.toNat then some (lo + rStar.val) else pred[idx]'hidx2 := by
      intro hidx1 hidx2 hs1 hs2
      have hidx : idx < arr.size ∧ idx < pred.size := ⟨hidx1, hidx2⟩
      cases hcm : colMax[cur]'hcur_col with
      | none =>
        have hsp : stepPair = (arr, pred) := by dsimp only [stepPair]; rw [hcm]
        revert hs1 hs2; rw [hsp]; intro _ _; exact ⟨rfl, rfl⟩
      | some p =>
        obtain ⟨rStar, vStar⟩ := p
        by_cases hlt' : arr[idx]'hidx1 < vStar.toNat
        · have hsp : stepPair =
              (arr.set idx vStar.toNat hidx1, pred.set idx (some (lo + rStar.val)) hidx2) := by
            dsimp only [stepPair]; rw [hcm]; simp [hidx, hlt']
          revert hs1 hs2; rw [hsp]; intro _ _
          simp only [hlt', ↓reduceIte, Array.getElem_set_self]
          exact ⟨(Nat.max_eq_right (le_of_lt hlt')).symm, trivial⟩
        · have hsp : stepPair = (arr, pred) := by
            dsimp only [stepPair]; rw [hcm]; simp [hidx, hlt']
          revert hs1 hs2; rw [hsp]; intro _ _
          simp only [hlt', ↓reduceIte]
          exact ⟨(Nat.max_eq_left (not_lt.mp hlt')).symm, trivial⟩
    obtain ⟨hrec_sz1, hrec_sz2, hrec_out, hrec_in, hrec_t⟩ :=
      ih (cur + 1) (by omega) (by omega) stepPair.1 stepPair.2
    have hget_cm : colMax[cur]? = some (colMax[cur]'hcur_col) := Array.getElem?_eq_getElem hcur_col
    have hmatch_eq :
        (match colMax[cur]? with
          | some (some (rStar, vStar)) =>
            let cand := vStar.toNat
            if hidx : idx < arr.size ∧ idx < pred.size then
              if arr[idx]'hidx.1 < cand then
                (arr.set idx cand hidx.1, pred.set idx (some (lo + rStar.val)) hidx.2)
              else (arr, pred)
            else (arr, pred)
          | _ => (arr, pred)) = stepPair := by
      rw [hget_cm]; dsimp only [stepPair]; cases colMax[cur]'hcur_col <;> rfl
    have hret : (applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred).ret =
        (applyColMaxLoop (cLen := cLen) lo mid colMax (cur + 1) stepPair.1 stepPair.2).ret := by
      rw [applyColMaxLoop]
      simp only [hlt, ↓reduceIte, TimeM.ret_bind, idx, hmatch_eq]
    have htime : (applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred).time =
        1 + (applyColMaxLoop (cLen := cLen) lo mid colMax (cur + 1)
          stepPair.1 stepPair.2).time := by
      rw [applyColMaxLoop]
      simp only [hlt, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, idx, hmatch_eq]
    have hout_sz1 : (applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred).ret.1.size =
        arr.size := by rw [hret, hrec_sz1, hsz1]
    have hout_sz2 : (applyColMaxLoop (cLen := cLen) lo mid colMax cur arr pred).ret.2.size =
        pred.size := by rw [hret, hrec_sz2, hsz2]
    refine ⟨hout_sz1, hout_sz2, fun x hx1 hx2 hout => ?_, fun c hc hc' hidx1 hidx2 => ?_,
      by rw [htime, hrec_t]; omega⟩
    · simp only [hret]
      have h1 := hrec_out x (hsz1.symm ▸ hx1) (hsz2.symm ▸ hx2) (by omega)
      have h2 := hstep_ne x hx1 hx2 (hsz1.symm ▸ hx1) (hsz2.symm ▸ hx2) (by dsimp [idx]; omega)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · by_cases hceq : c = cur
      · subst c
        simp only [hret]
        have h1 := hrec_out idx (hsz1.symm ▸ hidx1) (hsz2.symm ▸ hidx2)
          (Or.inl (by dsimp [idx]; omega))
        have h2 := hstep_eq hidx1 hidx2 (hsz1.symm ▸ hidx1) (hsz2.symm ▸ hidx2)
        cases hcm : colMax[cur]'hcur_col with
        | none => rw [hcm] at h2; exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        | some p => rw [hcm] at h2; exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      · simp only [hret]
        have hgt : cur + 1 ≤ c := by omega
        have h1 := hrec_in c hgt hc' (hsz1.symm ▸ hidx1) (hsz2.symm ▸ hidx2)
        have h2 := hstep_ne (mid + c) hidx1 hidx2 (hsz1.symm ▸ hidx1) (hsz2.symm ▸ hidx2)
          (by dsimp [idx]; omega)
        cases hcm : colMax[c]'(hcolSz.symm ▸ hc') with
        | none => rw [hcm] at h1; exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        | some p => rw [hcm] at h1; rw [h2.1, h2.2] at h1; exact h1

/-- **Lemma 8 Algorithm** (`\label{lem:zlozonosc}`, `main.tex:743-788`):
computes $\mathrm{inc}_m[m:j]$ and $\mathrm{dec}_m[m:j]$ (with predecessor updates) in
$O((j - i + 1) \log n)$ time using Corollary 1 and Tiskin's range-LIS/LDS oracles. -/
def computeMidStep (lisOracle : TiskinLISOracle n) (ldsOracle : TiskinLDSOracle n)
    (k lo mid hi : ℕ) (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    (st : NLog2State) : TimeM ℕ NLog2State := do
  let incEntry : Fin (mid - lo) → Fin (hi + 1 - mid) → TimeM ℕ (Option ℤ) := fun r c => do
    TimeM.tick 1
    let v ← lisOracle.query ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩
    if (k : ℤ) ≤ v then
      let dv := st.dec[lo + r.val]?.getD 0
      return some ((dv : ℤ) + v - 1)
    else
      return none
  let decEntry : Fin (mid - lo) → Fin (hi + 1 - mid) → TimeM ℕ (Option ℤ) := fun r c => do
    TimeM.tick 1
    let v ← ldsOracle.query ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩
    if (k : ℤ) ≤ v then
      let iv := st.inc[lo + r.val]?.getD 0
      return some ((iv : ℤ) + v - 1)
    else
      return none
  let incMax ← fallingStaircaseColMaxima incEntry
  let decMax ← fallingStaircaseColMaxima decEntry
  let (inc', predInc') ← applyColMaxLoop (cLen := hi + 1 - mid) lo mid incMax 0 st.inc st.predInc
  let (dec', predDec') ← applyColMaxLoop (cLen := hi + 1 - mid) lo mid decMax 0 st.dec st.predDec
  return ⟨inc', dec', predInc', predDec'⟩

/-- **Lemma 8** (`\label{lem:zlozonosc}`, `main.tex:779-788`):
exactness, predecessor-invariant preservation, and $O((j - i + 1) \log n)$ running time of
`computeMidStep`. -/
theorem computeMidStep_spec {S : Fin n → α} {lisOracle : TiskinLISOracle n}
    {ldsOracle : TiskinLDSOracle n}
    (hlis : ∀ i j, (lisOracle.query i j).ret = lisMatrix S i j ∧
      (lisOracle.query i j).time ≤ Nat.clog 2 n + 3)
    (hlds : ∀ i j, (ldsOracle.query i j).ret = ldsMatrix S i j ∧
      (ldsOracle.query i j).time ≤ Nat.clog 2 n + 3)
    {k lo mid hi : ℕ} (hk : 2 ≤ k) (hS : Function.Injective S)
    (hlo : 1 ≤ lo) (hmid : lo ≤ mid) (hhi : mid ≤ hi + 1) (hhin : hi ≤ n)
    {st : NLog2State} (hsz : st.Sized n)
    (hleft_inc : ∀ x (hx : x ≤ n), lo ≤ x → x < mid →
      st.inc[x]'(by rw [hsz.inc_sz]; omega) = incLen k S x)
    (hleft_dec : ∀ x (hx : x ≤ n), lo ≤ x → x < mid →
      st.dec[x]'(by rw [hsz.dec_sz]; omega) = decLen k S x)
    (hright_inc : ∀ x (hx : x ≤ n), mid ≤ x → x ≤ hi → PredIncValid k S st hsz lo x hx)
    (hright_dec : ∀ x (hx : x ≤ n), mid ≤ x → x ≤ hi → PredDecValid k S st hsz lo x hx) :
    let out := computeMidStep lisOracle ldsOracle k lo mid hi hlo hmid hhi hhin st
    ∃ (hsz' : out.ret.Sized n),
      (∀ x (hx : x ≤ n), (x < mid ∨ hi < x) →
        out.ret.inc[x]'(by rw [hsz'.inc_sz]; omega) = st.inc[x]'(by rw [hsz.inc_sz]; omega) ∧
        out.ret.dec[x]'(by rw [hsz'.dec_sz]; omega) = st.dec[x]'(by rw [hsz.dec_sz]; omega) ∧
        out.ret.predInc[x]'(by rw [hsz'.predInc_sz]; omega) =
          st.predInc[x]'(by rw [hsz.predInc_sz]; omega) ∧
        out.ret.predDec[x]'(by rw [hsz'.predDec_sz]; omega) =
          st.predDec[x]'(by rw [hsz.predDec_sz]; omega)) ∧
      (∀ x (hx : x ≤ n), mid ≤ x → x ≤ hi → PredIncValid k S out.ret hsz' mid x hx) ∧
      (∀ x (hx : x ≤ n), mid ≤ x → x ≤ hi → PredDecValid k S out.ret hsz' mid x hx) ∧
      out.time ≤ (34 * Nat.clog 2 n + 180) * (hi + 1 - lo) := by
  let incEntry : Fin (mid - lo) → Fin (hi + 1 - mid) → TimeM ℕ (Option ℤ) := fun r c => do
    TimeM.tick 1
    let v ← lisOracle.query ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩
    if (k : ℤ) ≤ v then
      let dv := st.dec[lo + r.val]?.getD 0
      return some ((dv : ℤ) + v - 1)
    else
      return none
  let decEntry : Fin (mid - lo) → Fin (hi + 1 - mid) → TimeM ℕ (Option ℤ) := fun r c => do
    TimeM.tick 1
    let v ← ldsOracle.query ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩
    if (k : ℤ) ≤ v then
      let iv := st.inc[lo + r.val]?.getD 0
      return some ((iv : ℤ) + v - 1)
    else
      return none
  have hincEntry : ∀ r c,
      (incEntry r c).ret = incStepMatrix k S lo mid hi hlo hmid hhi hhin r c ∧
      (incEntry r c).time ≤ Nat.clog 2 n + 4 := by
    intro r c
    have hq := hlis ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩
    have hdec_get : st.dec[lo + r.val]?.getD 0 = decLen k S (lo + r.val) := by
      have hlt : lo + r.val < st.dec.size := by rw [hsz.dec_sz]; omega
      rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
      exact hleft_dec (lo + r.val) (by omega) (by omega) (by omega)
    constructor
    · simp only [incEntry, TimeM.ret_bind, hq.1]
      split_ifs with hge
      · simp only [TimeM.ret_pure, hdec_get]
        exact (incStepMatrix_of_ge hlo hmid hhi hhin r c hge).symm
      · simp only [TimeM.ret_pure]
        exact (incStepMatrix_of_lt hlo hmid hhi hhin r c hge).symm
    · simp only [incEntry, TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp only [TimeM.time_pure, Nat.add_zero] <;> omega
  have hdecEntry : ∀ r c,
      (decEntry r c).ret = decStepMatrix k S lo mid hi hlo hmid hhi hhin r c ∧
      (decEntry r c).time ≤ Nat.clog 2 n + 4 := by
    intro r c
    have hq := hlds ⟨lo + r.val - 1, by omega⟩ ⟨mid + c.val, by omega⟩
    have hinc_get : st.inc[lo + r.val]?.getD 0 = incLen k S (lo + r.val) := by
      have hlt : lo + r.val < st.inc.size := by rw [hsz.inc_sz]; omega
      rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
      exact hleft_inc (lo + r.val) (by omega) (by omega) (by omega)
    constructor
    · simp only [decEntry, TimeM.ret_bind, hq.1]
      split_ifs with hge
      · simp only [TimeM.ret_pure, hinc_get]
        exact (decStepMatrix_of_ge hlo hmid hhi hhin r c hge).symm
      · simp only [TimeM.ret_pure]
        exact (decStepMatrix_of_lt hlo hmid hhi hhin r c hge).symm
    · simp only [decEntry, TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp only [TimeM.time_pure, Nat.add_zero] <;> omega
  have hcmInc := fallingStaircase_colMaxima_spec
    (prop_incStepMatrix_fallingStaircaseAntiMonge hS hlo hmid hhi hhin)
    incEntry (Nat.clog 2 n + 4) hincEntry
  set cmIncOut := fallingStaircaseColMaxima incEntry
  obtain ⟨hcmInc_sz, hcmInc_spec, hcmInc_t⟩ := hcmInc
  have hcmDec := fallingStaircase_colMaxima_spec
    (prop_decStepMatrix_fallingStaircaseAntiMonge hS hlo hmid hhi hhin)
    decEntry (Nat.clog 2 n + 4) hdecEntry
  set cmDecOut := fallingStaircaseColMaxima decEntry
  obtain ⟨hcmDec_sz, hcmDec_spec, hcmDec_t⟩ := hcmDec
  obtain ⟨hapInc_sz1, hapInc_sz2, hapInc_out, hapInc_in, hapInc_t⟩ :=
    applyColMaxLoop_spec lo mid cmIncOut.ret hcmInc_sz (hi + 1 - mid) 0
      (by omega) (Nat.zero_le _) st.inc st.predInc
  set apIncOut := applyColMaxLoop (cLen := hi + 1 - mid) lo mid cmIncOut.ret 0 st.inc st.predInc
  obtain ⟨hapDec_sz1, hapDec_sz2, hapDec_out, hapDec_in, hapDec_t⟩ :=
    applyColMaxLoop_spec lo mid cmDecOut.ret hcmDec_sz (hi + 1 - mid) 0
      (by omega) (Nat.zero_le _) st.dec st.predDec
  set apDecOut := applyColMaxLoop (cLen := hi + 1 - mid) lo mid cmDecOut.ret 0 st.dec st.predDec
  have hret : (computeMidStep lisOracle ldsOracle k lo mid hi hlo hmid hhi hhin st).ret =
      ⟨apIncOut.ret.1, apDecOut.ret.1, apIncOut.ret.2, apDecOut.ret.2⟩ := by
    simp [computeMidStep, incEntry, decEntry, cmIncOut, cmDecOut, apIncOut, apDecOut]
  have htime : (computeMidStep lisOracle ldsOracle k lo mid hi hlo hmid hhi hhin st).time =
      cmIncOut.time + (cmDecOut.time + (apIncOut.time + apDecOut.time)) := by
    simp [computeMidStep, incEntry, decEntry, cmIncOut, cmDecOut, apIncOut, apDecOut]
  have hsz' :
      (computeMidStep lisOracle ldsOracle k lo mid hi hlo hmid hhi hhin st).ret.Sized n := by
    rw [hret]
    exact ⟨by rw [hapInc_sz1, hsz.inc_sz], by rw [hapDec_sz1, hsz.dec_sz],
      by rw [hapInc_sz2, hsz.predInc_sz], by rw [hapDec_sz2, hsz.predDec_sz]⟩
  refine ⟨hsz', fun x hx hout => ?_, fun x hx hxm hxhi => ?_, fun x hx hxm hxhi => ?_, ?_⟩
  · simp only [hret]
    have h1 := hapInc_out x (by rw [hsz.inc_sz]; omega) (by rw [hsz.predInc_sz]; omega) (by omega)
    have h2 := hapDec_out x (by rw [hsz.dec_sz]; omega) (by rw [hsz.predDec_sz]; omega) (by omega)
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · let c : Fin (hi + 1 - mid) := ⟨x - mid, by omega⟩
    have hx_eq : mid + c.val = x := by dsimp [c]; omega
    have hprev := hright_inc x hx hxm hxhi
    have hcm := hcmInc_spec c
    have hap := hapInc_in c.val (Nat.zero_le _) c.isLt
      (by rw [hsz.inc_sz]; omega) (by rw [hsz.predInc_sz]; omega)
    simp only [PredIncValid, hret]
    cases hval : cmIncOut.ret[c.val]'(hcmInc_sz.symm ▸ c.isLt) with
    | none =>
      rw [hval] at hcm hap
      have hinc_eq : apIncOut.ret.1[x]'(by rw [hapInc_sz1, hsz.inc_sz]; omega) =
          st.inc[x]'(by rw [hsz.inc_sz]; omega) := by simpa [hx_eq] using hap.1
      have hpred_eq : apIncOut.ret.2[x]'(by rw [hapInc_sz2, hsz.predInc_sz]; omega) =
          st.predInc[x]'(by rw [hsz.predInc_sz]; omega) := by simpa [hx_eq] using hap.2
      have hsplit := prop_inc_split_colMax_none hk hlo hmid hhi hhin c hcm
      rw [hx_eq] at hsplit
      refine ⟨by rw [hinc_eq, hprev.1, hsplit], ?_⟩
      rw [hinc_eq, hpred_eq]
      have h2 := hprev.2
      cases hp : st.predInc[x]'(by rw [hsz.predInc_sz]; omega) with
      | none => rw [hp] at h2; exact h2
      | some p => rw [hp] at h2; exact ⟨h2.1, by omega, h2.2.2⟩
    | some rv =>
      obtain ⟨rStar, vStar⟩ := rv
      rw [hval] at hcm hap
      have hinc_eq : apIncOut.ret.1[x]'(by rw [hapInc_sz1, hsz.inc_sz]; omega) =
          max (st.inc[x]'(by rw [hsz.inc_sz]; omega)) vStar.toNat := by
        simpa [hx_eq] using hap.1
      have hpred_eq : apIncOut.ret.2[x]'(by rw [hapInc_sz2, hsz.predInc_sz]; omega) =
          if st.inc[x]'(by rw [hsz.inc_sz]; omega) < vStar.toNat then some (lo + rStar.val)
          else st.predInc[x]'(by rw [hsz.predInc_sz]; omega) := by
        simpa [hx_eq] using hap.2
      have hsplit := prop_inc_split_colMax_some hk hlo hmid hhi hhin c rStar vStar hcm.1 hcm.2
      rw [hx_eq] at hsplit
      refine ⟨by rw [hinc_eq, hprev.1, hsplit], ?_⟩
      rw [hinc_eq, hpred_eq]
      by_cases himp : st.inc[x]'(by rw [hsz.inc_sz]; omega) < vStar.toNat
      · simp only [himp, ↓reduceIte]
        have hst := (incStepMatrix_eq_some_iff hk hlo hmid hhi hhin rStar c vStar).mp hcm.1
        rw [hx_eq] at hst
        have hklis : k ≤ lisRange S (lo + rStar.val - 1) x :=
          (mem_incValidIdx_iff.mp hst.1).2.2.2
        have hv_nat : vStar.toNat =
            decLen k S (lo + rStar.val) + lisRange S (lo + rStar.val - 1) x - 1 := by
          rw [hst.2]; simp
        have hdec_pos : 0 < decLen k S (lo + rStar.val) := by
          by_contra h0
          have hz : decLen k S (lo + rStar.val) = 0 := by omega
          have hmono : lisRange S (lo + rStar.val - 1) x ≤ lisRange S 0 x :=
            lisRange_mono (Nat.zero_le _) le_rfl
          have hsingle_le : incSingle k S x ≤ st.inc[x]'(by rw [hsz.inc_sz]; omega) := by
            rw [hprev.1]; exact incSingle_le_incBounded k S lo x
          have hsingle_eq : incSingle k S x = lisRange S 0 x :=
            incSingle_of_ge (by omega)
          omega
        refine ⟨by omega, by omega, by omega, hklis, hdec_pos, ?_⟩
        rw [Nat.max_eq_right (le_of_lt himp), hv_nat]
      · simp only [himp, ↓reduceIte, Nat.max_eq_left (not_lt.mp himp)]
        have h2 := hprev.2
        cases hp : st.predInc[x]'(by rw [hsz.predInc_sz]; omega) with
        | none => rw [hp] at h2; exact h2
        | some p => rw [hp] at h2; exact ⟨h2.1, by omega, h2.2.2⟩
  · let c : Fin (hi + 1 - mid) := ⟨x - mid, by omega⟩
    have hx_eq : mid + c.val = x := by dsimp [c]; omega
    have hprev := hright_dec x hx hxm hxhi
    have hcm := hcmDec_spec c
    have hap := hapDec_in c.val (Nat.zero_le _) c.isLt
      (by rw [hsz.dec_sz]; omega) (by rw [hsz.predDec_sz]; omega)
    simp only [PredDecValid, hret]
    cases hval : cmDecOut.ret[c.val]'(hcmDec_sz.symm ▸ c.isLt) with
    | none =>
      rw [hval] at hcm hap
      have hdec_eq : apDecOut.ret.1[x]'(by rw [hapDec_sz1, hsz.dec_sz]; omega) =
          st.dec[x]'(by rw [hsz.dec_sz]; omega) := by simpa [hx_eq] using hap.1
      have hpred_eq : apDecOut.ret.2[x]'(by rw [hapDec_sz2, hsz.predDec_sz]; omega) =
          st.predDec[x]'(by rw [hsz.predDec_sz]; omega) := by simpa [hx_eq] using hap.2
      have hsplit := prop_dec_split_colMax_none hk hlo hmid hhi hhin c hcm
      rw [hx_eq] at hsplit
      refine ⟨by rw [hdec_eq, hprev.1, hsplit], ?_⟩
      rw [hdec_eq, hpred_eq]
      have h2 := hprev.2
      cases hp : st.predDec[x]'(by rw [hsz.predDec_sz]; omega) with
      | none => rw [hp] at h2; exact h2
      | some p => rw [hp] at h2; exact ⟨h2.1, by omega, h2.2.2⟩
    | some rv =>
      obtain ⟨rStar, vStar⟩ := rv
      rw [hval] at hcm hap
      have hdec_eq : apDecOut.ret.1[x]'(by rw [hapDec_sz1, hsz.dec_sz]; omega) =
          max (st.dec[x]'(by rw [hsz.dec_sz]; omega)) vStar.toNat := by
        simpa [hx_eq] using hap.1
      have hpred_eq : apDecOut.ret.2[x]'(by rw [hapDec_sz2, hsz.predDec_sz]; omega) =
          if st.dec[x]'(by rw [hsz.dec_sz]; omega) < vStar.toNat then some (lo + rStar.val)
          else st.predDec[x]'(by rw [hsz.predDec_sz]; omega) := by
        simpa [hx_eq] using hap.2
      have hsplit := prop_dec_split_colMax_some hk hlo hmid hhi hhin c rStar vStar hcm.1 hcm.2
      rw [hx_eq] at hsplit
      refine ⟨by rw [hdec_eq, hprev.1, hsplit], ?_⟩
      rw [hdec_eq, hpred_eq]
      by_cases himp : st.dec[x]'(by rw [hsz.dec_sz]; omega) < vStar.toNat
      · simp only [himp, ↓reduceIte]
        have heq_dual :
            incStepMatrix k (OrderDual.toDual ∘ S) lo mid hi hlo hmid hhi hhin rStar c =
              decStepMatrix k S lo mid hi hlo hmid hhi hhin rStar c :=
          (decStepMatrix_eq_incStepMatrix_dual hlo hmid hhi hhin rStar c).symm
        have hst := (incStepMatrix_eq_some_iff hk hlo hmid hhi hhin rStar c vStar).mp
          (heq_dual.trans hcm.1)
        rw [hx_eq] at hst
        have hinc_d : decLen k (OrderDual.toDual ∘ S) (lo + rStar.val) =
            incLen k S (lo + rStar.val) := by rw [decLen_eq_incLen_dual]; rfl
        have hklds : k ≤ ldsRange S (lo + rStar.val - 1) x := by
          rw [ldsRange_eq_lisRange_dual]
          exact (mem_incValidIdx_iff.mp hst.1).2.2.2
        have hv_nat : vStar.toNat =
            incLen k S (lo + rStar.val) + ldsRange S (lo + rStar.val - 1) x - 1 := by
          rw [hst.2, hinc_d, ← ldsRange_eq_lisRange_dual]; simp
        have hinc_pos : 0 < incLen k S (lo + rStar.val) := by
          by_contra h0
          have hz : incLen k S (lo + rStar.val) = 0 := by omega
          have hmono : ldsRange S (lo + rStar.val - 1) x ≤ ldsRange S 0 x := by
            rw [ldsRange_eq_lisRange_dual, ldsRange_eq_lisRange_dual]
            exact lisRange_mono (Nat.zero_le _) le_rfl
          have hsingle_le : decSingle k S x ≤ st.dec[x]'(by rw [hsz.dec_sz]; omega) := by
            rw [hprev.1]; exact decSingle_le_decBounded k S lo x
          have hsingle_eq : decSingle k S x = ldsRange S 0 x :=
            decSingle_of_ge (by omega)
          omega
        refine ⟨by omega, by omega, by omega, hklds, hinc_pos, ?_⟩
        rw [Nat.max_eq_right (le_of_lt himp), hv_nat]
      · simp only [himp, ↓reduceIte, Nat.max_eq_left (not_lt.mp himp)]
        have h2 := hprev.2
        cases hp : st.predDec[x]'(by rw [hsz.predDec_sz]; omega) with
        | none => rw [hp] at h2; exact h2
        | some p => rw [hp] at h2; exact ⟨h2.1, by omega, h2.2.2⟩
  · rw [htime]
    have ht1 := hcmInc_t
    have ht2 := hcmDec_t
    have ht3 : apIncOut.time = hi + 1 - mid := hapInc_t
    have ht4 : apDecOut.time = hi + 1 - mid := hapDec_t
    have hlen_sum : (mid - lo) + (hi + 1 - mid) = hi + 1 - lo := by omega
    have hstep_t :
        2 * ((13 * (Nat.clog 2 n + 4) + 28) * (hi + 1 - mid) +
          (4 * (Nat.clog 2 n + 4) + 5) * (mid - lo)) + 2 * (hi + 1 - mid) ≤
        (34 * Nat.clog 2 n + 180) * (hi + 1 - lo) := by
      have h1 : (13 * (Nat.clog 2 n + 4) + 28) = 13 * Nat.clog 2 n + 80 := by ring
      have h2 : (4 * (Nat.clog 2 n + 4) + 5) = 4 * Nat.clog 2 n + 21 := by ring
      rw [h1, h2, ← hlen_sum]
      nlinarith
    omega

/-- **Algorithm 3** (`\label{alg:log2}`, `main.tex:725-741`):
divide-and-conquer procedure `Compute(k, S[lo:hi], inc_lo, dec_lo)` updating `st` on `[lo, hi]`
from cutoff `lo` to exact `incLen` / `decLen` values and predecessors. -/
def computeNLog2Rec (lisOracle : TiskinLISOracle n) (ldsOracle : TiskinLDSOracle n)
    (k lo hi : ℕ) (hlo : 1 ≤ lo) (hhin : hi ≤ n)
    (st : NLog2State) : TimeM ℕ NLog2State :=
  if hbase : hi ≤ lo ∨ hi - lo + 2 ≤ k then do
    TimeM.tick 1
    return st
  else do
    let mid := (lo + hi + 1) / 2
    let st1 ← computeNLog2Rec lisOracle ldsOracle k lo (mid - 1) hlo (by omega) st
    let st2 ← computeMidStep lisOracle ldsOracle k lo mid hi hlo (by omega) (by omega) hhin st1
    computeNLog2Rec lisOracle ldsOracle k mid hi (by omega) hhin st2
termination_by hi + 1 - lo

private theorem computeNLog2Rec_time_step {L LL LR c tL tR tM : ℕ}
    (hsum : LL + LR = L) (kc : ℕ)
    (h1 : tL ≤ (34 * c + 181) * LL * kc)
    (h2 : tR ≤ (34 * c + 181) * LR * kc)
    (h3 : tM ≤ (34 * c + 180) * L) :
    tL + (tM + tR) ≤ (34 * c + 181) * L * (kc + 1) := by
  have hEq1 : (34 * c + 181) * LL * kc + (34 * c + 181) * LR * kc =
      (34 * c + 181) * L * kc := by rw [← hsum]; ring
  have hEq2 : (34 * c + 181) * L * (kc + 1) =
      (34 * c + 181) * L * kc + (34 * c + 181) * L := by ring
  have h3' : (34 * c + 180) * L ≤ (34 * c + 181) * L := Nat.mul_le_mul_right L (by omega)
  omega

/-- Exact specification of **Algorithm 3** (`computeNLog2Rec`):
computes exact `incLen`, `decLen`, `Pred_inc`, and `Pred_dec` on `[lo, hi]` without disturbing
positions outside `[lo, hi]`, in `≤ (34 * Nat.clog 2 n + 181) * L * (Nat.clog 2 L + 1)` ticks
where `L = hi + 1 - lo`. -/
theorem computeNLog2Rec_spec {S : Fin n → α} {lisOracle : TiskinLISOracle n}
    {ldsOracle : TiskinLDSOracle n}
    (hlis : ∀ i j, (lisOracle.query i j).ret = lisMatrix S i j ∧
      (lisOracle.query i j).time ≤ Nat.clog 2 n + 3)
    (hlds : ∀ i j, (ldsOracle.query i j).ret = ldsMatrix S i j ∧
      (ldsOracle.query i j).time ≤ Nat.clog 2 n + 3)
    {k : ℕ} (hk : 2 ≤ k) (hS : Function.Injective S) :
    ∀ (L lo hi : ℕ), hi + 1 - lo = L → (hlo : 1 ≤ lo) → (hle : lo ≤ hi) → (hhin : hi ≤ n) →
      ∀ (st : NLog2State) (hsz : st.Sized n),
      (∀ x (hx : x ≤ n), lo ≤ x → x ≤ hi → PredIncValid k S st hsz lo x hx) →
      (∀ x (hx : x ≤ n), lo ≤ x → x ≤ hi → PredDecValid k S st hsz lo x hx) →
      let out := computeNLog2Rec lisOracle ldsOracle k lo hi hlo hhin st
      ∃ (hsz' : out.ret.Sized n),
        (∀ x (hx : x ≤ n), (x < lo ∨ hi < x) →
          out.ret.inc[x]'(by rw [hsz'.inc_sz]; omega) = st.inc[x]'(by rw [hsz.inc_sz]; omega) ∧
          out.ret.dec[x]'(by rw [hsz'.dec_sz]; omega) = st.dec[x]'(by rw [hsz.dec_sz]; omega) ∧
          out.ret.predInc[x]'(by rw [hsz'.predInc_sz]; omega) =
            st.predInc[x]'(by rw [hsz.predInc_sz]; omega) ∧
          out.ret.predDec[x]'(by rw [hsz'.predDec_sz]; omega) =
            st.predDec[x]'(by rw [hsz.predDec_sz]; omega)) ∧
        (∀ x (hx : x ≤ n), lo ≤ x → x ≤ hi → PredIncFinal k S out.ret hsz' x hx) ∧
        (∀ x (hx : x ≤ n), lo ≤ x → x ≤ hi → PredDecFinal k S out.ret hsz' x hx) ∧
        out.time ≤ (34 * Nat.clog 2 n + 181) * L * (Nat.clog 2 L + 1) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro lo hi hrem hlo hle hhin st hsz hincV hdecV
    by_cases hbase : hi ≤ lo ∨ hi - lo + 2 ≤ k
    · have hret : (computeNLog2Rec lisOracle ldsOracle k lo hi hlo hhin st).ret = st := by
        rw [computeNLog2Rec.eq_def]; simp [hbase]
      have htime : (computeNLog2Rec lisOracle ldsOracle k lo hi hlo hhin st).time = 1 := by
        rw [computeNLog2Rec.eq_def]; simp [hbase]
      have hsz' : (computeNLog2Rec lisOracle ldsOracle k lo hi hlo hhin st).ret.Sized n := by
        rw [hret]; exact hsz
      refine ⟨hsz', fun x hx _ => ?_, fun x hx hxlo hxhi => ?_, fun x hx hxlo hxhi => ?_, ?_⟩
      · have hge : ∀ (s : NLog2State) (hs : s = st) (hs' : s.Sized n),
            s.inc[x]'(by rw [hs'.inc_sz]; omega) = st.inc[x]'(by rw [hsz.inc_sz]; omega) ∧
            s.dec[x]'(by rw [hs'.dec_sz]; omega) = st.dec[x]'(by rw [hsz.dec_sz]; omega) ∧
            s.predInc[x]'(by rw [hs'.predInc_sz]; omega) =
              st.predInc[x]'(by rw [hsz.predInc_sz]; omega) ∧
            s.predDec[x]'(by rw [hs'.predDec_sz]; omega) =
              st.predDec[x]'(by rw [hsz.predDec_sz]; omega) := by
          rintro _ rfl _; exact ⟨rfl, rfl, rfl, rfl⟩
        exact hge _ hret hsz'
      · simp only [PredIncFinal, hret]
        exact predIncValid_to_final hk hS hx (by omega) (hincV x hx hxlo hxhi)
      · simp only [PredDecFinal, hret]
        exact predDecValid_to_final hk hS hx (by omega) (hdecV x hx hxlo hxhi)
      · rw [htime]
        have hL1 : 1 ≤ L := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ 34 * Nat.clog 2 n + 181) hL1)
          (by omega : 1 ≤ Nat.clog 2 L + 1)
    · have hL2 : 2 ≤ L := by omega
      let mid := (lo + hi + 1) / 2
      have hlo_mid : lo ≤ mid - 1 := by omega
      have hmid_hi : mid ≤ hi := by omega
      let LL := (mid - 1) + 1 - lo
      let LR := hi + 1 - mid
      have hLL_lt : LL < L := by omega
      have hLR_lt : LR < L := by omega
      have hsum : LL + LR = L := by omega
      have hL := ih LL hLL_lt lo (mid - 1) rfl hlo hlo_mid (by omega) st hsz
        (fun x hx h1 h2 => hincV x hx h1 (by omega))
        (fun x hx h1 h2 => hdecV x hx h1 (by omega))
      set outL := computeNLog2Rec lisOracle ldsOracle k lo (mid - 1) hlo (by omega) st
      obtain ⟨hszL, hL_out, hL_inc, hL_dec, hL_t⟩ := hL
      have hM_right_inc : ∀ x (hx : x ≤ n), mid ≤ x → x ≤ hi →
          PredIncValid k S outL.ret hszL lo x hx := by
        intro x hx hxm hxhi
        have hout := hL_out x hx (Or.inr (by omega))
        have hp := hincV x hx (by omega) hxhi
        refine ⟨hout.1.trans hp.1, ?_⟩
        rw [hout.1, hout.2.2.1]; exact hp.2
      have hM_right_dec : ∀ x (hx : x ≤ n), mid ≤ x → x ≤ hi →
          PredDecValid k S outL.ret hszL lo x hx := by
        intro x hx hxm hxhi
        have hout := hL_out x hx (Or.inr (by omega))
        have hp := hdecV x hx (by omega) hxhi
        refine ⟨hout.2.1.trans hp.1, ?_⟩
        rw [hout.2.1, hout.2.2.2]; exact hp.2
      have hM := computeMidStep_spec hlis hlds hk hS hlo (by omega : lo ≤ mid)
        (by omega : mid ≤ hi + 1) hhin hszL
        (fun x hx h1 h2 => (hL_inc x hx h1 (by omega)).1)
        (fun x hx h1 h2 => (hL_dec x hx h1 (by omega)).1)
        hM_right_inc hM_right_dec
      set outM := computeMidStep lisOracle ldsOracle k lo mid hi hlo (by omega) (by omega) hhin
        outL.ret
      obtain ⟨hszM, hM_out, hM_inc, hM_dec, hM_t⟩ := hM
      have hR := ih LR hLR_lt mid hi rfl (by omega) hmid_hi hhin outM.ret hszM hM_inc hM_dec
      set outR := computeNLog2Rec lisOracle ldsOracle k mid hi (by omega) hhin outM.ret
      obtain ⟨hszR, hR_out, hR_inc, hR_dec, hR_t⟩ := hR
      have hret : (computeNLog2Rec lisOracle ldsOracle k lo hi hlo hhin st).ret = outR.ret := by
        rw [computeNLog2Rec.eq_def]
        simp only [hbase, ↓reduceDIte, TimeM.ret_bind, mid, outL, outM, outR]
      have htime : (computeNLog2Rec lisOracle ldsOracle k lo hi hlo hhin st).time =
          outL.time + (outM.time + outR.time) := by
        rw [computeNLog2Rec.eq_def]
        simp only [hbase, ↓reduceDIte, TimeM.time_bind, mid, outL, outM, outR]
      have hsz' : (computeNLog2Rec lisOracle ldsOracle k lo hi hlo hhin st).ret.Sized n := by
        rw [hret]; exact hszR
      refine ⟨hsz', fun x hx hout => ?_, fun x hx hxlo hxhi => ?_, fun x hx hxlo hxhi => ?_, ?_⟩
      · simp only [hret]
        have h1 := hR_out x hx (by omega)
        have h2 := hM_out x hx (by omega)
        have h3 := hL_out x hx (by omega)
        exact ⟨h1.1.trans (h2.1.trans h3.1), h1.2.1.trans (h2.2.1.trans h3.2.1),
          h1.2.2.1.trans (h2.2.2.1.trans h3.2.2.1), h1.2.2.2.trans (h2.2.2.2.trans h3.2.2.2)⟩
      · simp only [PredIncFinal, hret]
        by_cases hxm : x < mid
        · have h1 := hR_out x hx (Or.inl hxm)
          have h2 := hM_out x hx (Or.inl hxm)
          have h3 := hL_inc x hx hxlo (by omega)
          simp only [PredIncFinal] at h3
          rw [h1.1, h2.1, h1.2.2.1, h2.2.2.1]; exact h3
        · exact hR_inc x hx (by omega) hxhi
      · simp only [PredDecFinal, hret]
        by_cases hxm : x < mid
        · have h1 := hR_out x hx (Or.inl hxm)
          have h2 := hM_out x hx (Or.inl hxm)
          have h3 := hL_dec x hx hxlo (by omega)
          simp only [PredDecFinal] at h3
          rw [h1.2.1, h2.2.1, h1.2.2.2, h2.2.2.2]; exact h3
        · exact hR_dec x hx (by omega) hxhi
      · rw [htime]
        have hclog1 : Nat.clog 2 LL + 1 ≤ Nat.clog 2 L := by
          have hceil : Nat.clog 2 L = Nat.clog 2 ((L + 1) / 2) + 1 :=
            Nat.clog_of_one_lt (by omega) (by omega)
          have hmono := Nat.clog_mono_right 2 (show LL ≤ (L + 1) / 2 by omega)
          omega
        have hclog2 : Nat.clog 2 LR + 1 ≤ Nat.clog 2 L := by
          have hceil : Nat.clog 2 L = Nat.clog 2 ((L + 1) / 2) + 1 :=
            Nat.clog_of_one_lt (by omega) (by omega)
          have hmono := Nat.clog_mono_right 2 (show LR ≤ (L + 1) / 2 by omega)
          omega
        have htL' : outL.time ≤ (34 * Nat.clog 2 n + 181) * LL * Nat.clog 2 L :=
          le_trans hL_t (Nat.mul_le_mul_left _ hclog1)
        have htR' : outR.time ≤ (34 * Nat.clog 2 n + 181) * LR * Nat.clog 2 L :=
          le_trans hR_t (Nat.mul_le_mul_left _ hclog2)
        have htM' : outM.time ≤ (34 * Nat.clog 2 n + 180) * L := by
          simpa [hrem] using hM_t
        exact computeNLog2Rec_time_step hsum (Nat.clog 2 L) htL' htR' htM'

/-- Initialize `inc_1[0..n]`, `dec_1[0..n]`, and `none` predecessor arrays in $O(n \log n)$
time using the Tiskin LIS/LDS oracles (`main.tex:718, 797`). -/
private def initNLog2Loop (lisOracle : TiskinLISOracle n) (ldsOracle : TiskinLDSOracle n)
    (k cur : ℕ) (incArr decArr : Array ℕ) (pInc pDec : Array (Option ℕ)) :
    TimeM ℕ NLog2State :=
  if h : cur ≤ n then do
    TimeM.tick 1
    let vInc ← lisOracle.query ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩
    let vDec ← ldsOracle.query ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩
    let iVal := if cur = 0 then 0 else if (k : ℤ) ≤ vInc then vInc.toNat else 0
    let dVal := if cur = 0 then 0 else if (k : ℤ) ≤ vDec then vDec.toNat else 0
    initNLog2Loop lisOracle ldsOracle k (cur + 1) (incArr.push iVal) (decArr.push dVal)
      (pInc.push none) (pDec.push none)
  else
    pure ⟨incArr, decArr, pInc, pDec⟩
termination_by n + 1 - cur

private theorem initNLog2Loop_spec {S : Fin n → α} {lisOracle : TiskinLISOracle n}
    {ldsOracle : TiskinLDSOracle n}
    (hlis : ∀ i j, (lisOracle.query i j).ret = lisMatrix S i j ∧
      (lisOracle.query i j).time ≤ Nat.clog 2 n + 3)
    (hlds : ∀ i j, (ldsOracle.query i j).ret = ldsMatrix S i j ∧
      (ldsOracle.query i j).time ≤ Nat.clog 2 n + 3)
    (k : ℕ) :
    ∀ (d cur : ℕ), n + 1 - cur = d → cur ≤ n + 1 →
      ∀ (incArr decArr : Array ℕ) (pInc pDec : Array (Option ℕ)),
      ∀ (h1 : incArr.size = cur) (h2 : decArr.size = cur)
        (h3 : pInc.size = cur) (h4 : pDec.size = cur),
      (∀ x (hx : x < cur), 1 ≤ x →
        incArr[x]'(by omega) = incSingle k S x ∧
        decArr[x]'(by omega) = decSingle k S x ∧
        pInc[x]'(by omega) = none ∧ pDec[x]'(by omega) = none) →
      let out := initNLog2Loop lisOracle ldsOracle k cur incArr decArr pInc pDec
      ∃ (hsz : out.ret.Sized n),
        (∀ x (hx : x ≤ n), 1 ≤ x →
          out.ret.inc[x]'(by rw [hsz.inc_sz]; omega) = incSingle k S x ∧
          out.ret.dec[x]'(by rw [hsz.dec_sz]; omega) = decSingle k S x ∧
          out.ret.predInc[x]'(by rw [hsz.predInc_sz]; omega) = none ∧
          out.ret.predDec[x]'(by rw [hsz.predDec_sz]; omega) = none) ∧
        out.time ≤ d * (2 * Nat.clog 2 n + 7) := by
  intro d
  induction d with
  | zero =>
    intro cur hrem hcur incArr decArr pInc pDec h1 h2 h3 h4 hprev
    have hnot : ¬ cur ≤ n := by omega
    have hret : (initNLog2Loop lisOracle ldsOracle k cur incArr decArr pInc pDec).ret =
        ⟨incArr, decArr, pInc, pDec⟩ := by rw [initNLog2Loop]; simp [hnot]
    have htime : (initNLog2Loop lisOracle ldsOracle k cur incArr decArr pInc pDec).time = 0 := by
      rw [initNLog2Loop]; simp [hnot]
    have hsz : (initNLog2Loop lisOracle ldsOracle k cur incArr decArr pInc pDec).ret.Sized n := by
      rw [hret]
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    refine ⟨hsz, fun x hx hx1 => ?_, by rw [htime]; exact Nat.zero_le _⟩
    simp only [hret]
    exact hprev x (by omega) hx1
  | succ d ih =>
    intro cur hrem hcur incArr decArr pInc pDec h1 h2 h3 h4 hprev
    have hle : cur ≤ n := by omega
    have hq1 := hlis ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩
    have hq2 := hlds ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩
    let iVal := if cur = 0 then 0
      else if (k : ℤ) ≤ (lisOracle.query ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩).ret
      then (lisOracle.query ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩).ret.toNat else 0
    let dVal := if cur = 0 then 0
      else if (k : ℤ) ≤ (ldsOracle.query ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩).ret
      then (ldsOracle.query ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩).ret.toNat else 0
    have hiVal : 1 ≤ cur → iVal = incSingle k S cur := by
      intro hpos
      have hne0 : cur ≠ 0 := by omega
      have hlt0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val <
          (⟨cur, by omega⟩ : Fin (n + 1)).val := by dsimp; omega
      have hmat := lisMatrix_of_lt S hlt0
      dsimp only at hmat
      simp only [iVal, hne0, ↓reduceIte, hq1.1, hmat]
      by_cases hge : k ≤ lisRange S 0 cur
      · have hge' : (k : ℤ) ≤ (lisRange S 0 cur : ℤ) := by omega
        rw [incSingle_of_ge hge]; simp [hge']
      · have hge' : ¬ (k : ℤ) ≤ (lisRange S 0 cur : ℤ) := by omega
        rw [incSingle_of_lt (Nat.lt_of_not_ge hge)]; simp [hge']
    have hdVal : 1 ≤ cur → dVal = decSingle k S cur := by
      intro hpos
      have hne0 : cur ≠ 0 := by omega
      have hlt0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val <
          (⟨cur, by omega⟩ : Fin (n + 1)).val := by dsimp; omega
      have hmat := ldsMatrix_of_lt S hlt0
      dsimp only at hmat
      simp only [dVal, hne0, ↓reduceIte, hq2.1, hmat]
      by_cases hge : k ≤ ldsRange S 0 cur
      · have hge' : (k : ℤ) ≤ (ldsRange S 0 cur : ℤ) := by omega
        rw [decSingle_of_ge hge]; simp [hge']
      · have hge' : ¬ (k : ℤ) ≤ (ldsRange S 0 cur : ℤ) := by omega
        rw [decSingle_of_lt (Nat.lt_of_not_ge hge)]; simp [hge']
    have hrec := ih (cur + 1) (by omega) (by omega) (incArr.push iVal) (decArr.push dVal)
      (pInc.push none) (pDec.push none) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4])
      (fun x hx hx1 => by
        by_cases hxlt : x < cur
        · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt (by omega),
            Array.getElem_push_lt (by omega), Array.getElem_push_lt (by omega)]
          exact hprev x hxlt hx1
        · have hxeq : x = cur := by omega
          subst x
          have hg1 : (incArr.push iVal)[cur]'(by simp [h1]) = iVal := by
            simp only [← h1, Array.getElem_push_eq]
          have hg2 : (decArr.push dVal)[cur]'(by simp [h2]) = dVal := by
            simp only [← h2, Array.getElem_push_eq]
          have hg3 : (pInc.push none)[cur]'(by simp [h3]) = none := by
            simp only [← h3, Array.getElem_push_eq]
          have hg4 : (pDec.push none)[cur]'(by simp [h4]) = none := by
            simp only [← h4, Array.getElem_push_eq]
          exact ⟨hg1.trans (hiVal hx1), hg2.trans (hdVal hx1), hg3, hg4⟩)
    obtain ⟨hszR, hspecR, htR⟩ := hrec
    have hret : (initNLog2Loop lisOracle ldsOracle k cur incArr decArr pInc pDec).ret =
        (initNLog2Loop lisOracle ldsOracle k (cur + 1) (incArr.push iVal) (decArr.push dVal)
          (pInc.push none) (pDec.push none)).ret := by
      rw [initNLog2Loop]; simp only [hle, ↓reduceDIte, TimeM.ret_bind, iVal, dVal]
    have htime : (initNLog2Loop lisOracle ldsOracle k cur incArr decArr pInc pDec).time =
        1 + ((lisOracle.query ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩).time +
          ((ldsOracle.query ⟨0, Nat.zero_lt_succ n⟩ ⟨cur, by omega⟩).time +
            (initNLog2Loop lisOracle ldsOracle k (cur + 1) (incArr.push iVal) (decArr.push dVal)
              (pInc.push none) (pDec.push none)).time)) := by
      rw [initNLog2Loop]; simp only [hle, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, iVal, dVal]
    have hsz' : (initNLog2Loop lisOracle ldsOracle k cur incArr decArr pInc pDec).ret.Sized n := by
      rw [hret]; exact hszR
    refine ⟨hsz', fun x hx hx1 => ?_, ?_⟩
    · simp only [hret]; exact hspecR x hx hx1
    · rw [htime]
      have ht1 := hq1.2; have ht2 := hq2.2
      have hmul : (d + 1) * (2 * Nat.clog 2 n + 7) =
          d * (2 * Nat.clog 2 n + 7) + (2 * Nat.clog 2 n + 7) := by ring
      omega

/-- Complete $O(n \log^2 n)$ algorithm (`main.tex:716-741, 791-802`) computing the length of a
longest $k$-rollercoaster in `S` together with the final DP and predecessor tables `NLog2State`. -/
def computeRollercoasterNLog2 (k : ℕ) (S : Fin n → α) : TimeM ℕ (ℕ × NLog2State) := do
  let lisOracle ← buildTiskinLISOracle S
  let ldsOracle ← buildTiskinLDSOracle S
  let st0 ← initNLog2Loop lisOracle ldsOracle k 0 #[] #[] #[] #[]
  if 1 ≤ n then do
    let st ← computeNLog2Rec lisOracle ldsOracle k 1 n le_rfl le_rfl st0
    TimeM.tick 1
    let ans := max (st.inc[n]?.getD 0) (st.dec[n]?.getD 0)
    return (ans, st)
  else do
    TimeM.tick 1
    return (0, st0)

/-- **Theorem 4** (`main.tex:791-793`):
for every sequence `S : Fin n → α` of distinct elements and every `k ≥ 3` (in fact `k ≥ 2`),
`computeRollercoasterNLog2 k S` computes `maxKRollercoasterLength k S` together with complete
`incLen`, `decLen`, `Pred_inc`, and `Pred_dec` tables in
`≤ 400 * n * ((Nat.clog 2 n + 1)^2) + 50` ticks ($O(n \log^2 n)$). -/
theorem rollercoaster_nlog2_theorem {k : ℕ} {S : Fin n → α} (hk : 3 ≤ k)
    (hS : Function.Injective S) :
    let out := computeRollercoasterNLog2 k S
    out.ret.1 = maxKRollercoasterLength k S ∧
      (∃ (hsz : out.ret.2.Sized n),
        (∀ x (hx : x ≤ n), 1 ≤ x → PredIncFinal k S out.ret.2 hsz x hx) ∧
        (∀ x (hx : x ≤ n), 1 ≤ x → PredDecFinal k S out.ret.2 hsz x hx)) ∧
      out.time ≤ 400 * n * ((Nat.clog 2 n + 1) ^ 2) + 50 := by
  have hk2 : 2 ≤ k := by omega
  have hlisO := buildTiskinLISOracle_spec hS
  set lisOut := buildTiskinLISOracle S
  have hldsO := buildTiskinLDSOracle_spec hS
  set ldsOut := buildTiskinLDSOracle S
  have hinit := initNLog2Loop_spec hlisO.2 hldsO.2 k (n + 1) 0 (by omega) (Nat.zero_le _)
    #[] #[] #[] #[] rfl rfl rfl rfl (fun _ h => by omega)
  set initOut := initNLog2Loop lisOut.ret ldsOut.ret k 0 #[] #[] #[] #[]
  obtain ⟨hsz0, hinit_spec, hinit_t⟩ := hinit
  by_cases hn : 1 ≤ n
  · have hinc0 : ∀ x (hx : x ≤ n), 1 ≤ x → x ≤ n → PredIncValid k S initOut.ret hsz0 1 x hx := by
      intro x hx hx1 _
      have hs := hinit_spec x hx hx1
      refine ⟨by rw [hs.1, incBounded_one], ?_⟩
      rw [hs.2.2.1]; exact hs.1
    have hdec0 : ∀ x (hx : x ≤ n), 1 ≤ x → x ≤ n → PredDecValid k S initOut.ret hsz0 1 x hx := by
      intro x hx hx1 _
      have hs := hinit_spec x hx hx1
      refine ⟨by rw [hs.2.1, decBounded_one], ?_⟩
      rw [hs.2.2.2]; exact hs.2.1
    have hrec := computeNLog2Rec_spec hlisO.2 hldsO.2 hk2 hS n 1 n (by omega) le_rfl hn le_rfl
      initOut.ret hsz0 hinc0 hdec0
    set recOut := computeNLog2Rec lisOut.ret ldsOut.ret k 1 n le_rfl le_rfl initOut.ret
    obtain ⟨hszF, _, hincF, hdecF, hrec_t⟩ := hrec
    have hinc_n : recOut.ret.inc[n]?.getD 0 = incLen k S n := by
      have hlt : n < recOut.ret.inc.size := by rw [hszF.inc_sz]; omega
      rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
      exact (hincF n le_rfl hn le_rfl).1
    have hdec_n : recOut.ret.dec[n]?.getD 0 = decLen k S n := by
      have hlt : n < recOut.ret.dec.size := by rw [hszF.dec_sz]; omega
      rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
      exact (hdecF n le_rfl hn le_rfl).1
    have hret : (computeRollercoasterNLog2 k S).ret =
        (max (recOut.ret.inc[n]?.getD 0) (recOut.ret.dec[n]?.getD 0), recOut.ret) := by
      simp [computeRollercoasterNLog2, lisOut, ldsOut, initOut, hn, recOut]
    have htime : (computeRollercoasterNLog2 k S).time =
        lisOut.time + (ldsOut.time + (initOut.time + (recOut.time + 1))) := by
      simp [computeRollercoasterNLog2, lisOut, ldsOut, initOut, hn, recOut]
    dsimp only; rw [hret, htime]
    refine ⟨?_, ⟨hszF, fun x hx hx1 => hincF x hx hx1 hx, fun x hx hx1 => hdecF x hx hx1 hx⟩, ?_⟩
    · rw [hinc_n, hdec_n, max_comm, max_decLen_incLen_eq_maxKRollercoasterLength hk2 hS]
    · have ht1 : lisOut.time ≤ 67 * n * (Nat.clog 2 n + 1) ^ 2 + 18 := hlisO.1
      have ht2 : ldsOut.time ≤ 67 * n * (Nat.clog 2 n + 1) ^ 2 + 18 := hldsO.1
      have ht3 : initOut.time ≤ (n + 1) * (2 * Nat.clog 2 n + 7) := hinit_t
      have ht4 : recOut.time ≤ (34 * Nat.clog 2 n + 181) * n * (Nat.clog 2 n + 1) := hrec_t
      have hsq : 1 ≤ (Nat.clog 2 n + 1) ^ 2 := by nlinarith
      have hinit_le : (n + 1) * (2 * Nat.clog 2 n + 7) ≤
          14 * n * (Nat.clog 2 n + 1) ^ 2 + 12 := by
        have h1' : n * (2 * Nat.clog 2 n + 7) ≤ 7 * n * (Nat.clog 2 n + 1) ^ 2 := by nlinarith
        have h2' : 2 * Nat.clog 2 n + 7 ≤ 7 * n * (Nat.clog 2 n + 1) ^ 2 := by nlinarith
        nlinarith
      have hrec_le : (34 * Nat.clog 2 n + 181) * n * (Nat.clog 2 n + 1) ≤
          215 * n * (Nat.clog 2 n + 1) ^ 2 := by
        have h1' : 34 * Nat.clog 2 n + 181 ≤ 215 * (Nat.clog 2 n + 1) := by omega
        have h2' : (34 * Nat.clog 2 n + 181) * (Nat.clog 2 n + 1) ≤
            215 * (Nat.clog 2 n + 1) ^ 2 := by nlinarith
        nlinarith
      have htot : 400 * n * (Nat.clog 2 n + 1) ^ 2 =
          67 * n * (Nat.clog 2 n + 1) ^ 2 + 67 * n * (Nat.clog 2 n + 1) ^ 2 +
          14 * n * (Nat.clog 2 n + 1) ^ 2 + 215 * n * (Nat.clog 2 n + 1) ^ 2 +
          37 * n * (Nat.clog 2 n + 1) ^ 2 := by ring
      omega
  · have hn0 : n = 0 := by omega
    subst hn0
    have hret : (computeRollercoasterNLog2 k S).ret = (0, initOut.ret) := by
      simp [computeRollercoasterNLog2, lisOut, ldsOut, initOut]
    have htime : (computeRollercoasterNLog2 k S).time =
        lisOut.time + (ldsOut.time + (initOut.time + 1)) := by
      simp [computeRollercoasterNLog2, lisOut, ldsOut, initOut]
    dsimp only; rw [hret, htime]
    refine ⟨?_, ⟨hsz0, fun x hx hx1 => by omega, fun x hx hx1 => by omega⟩, ?_⟩
    · symm
      obtain ⟨idx, _, hlen⟩ := exists_maxKRollercoaster k S
      cases idx with
      | nil => simpa using hlen.symm
      | cons a _ => exact Fin.elim0 a
    · have ht1 := hlisO.1
      have ht2 := hldsO.1
      have ht3 := hinit_t
      simp at ht1 ht2 ht3 ⊢
      omega

end Algorithm3

end Papers.arxiv_1810_07422
