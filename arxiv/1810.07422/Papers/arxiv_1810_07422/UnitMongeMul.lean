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

public import Papers.arxiv_1810_07422.UnitMongeCompress
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Tiskin's $O(n \log n)$ Unit-Monge Sub-Permutation Multiplication

This module implements and verifies Tiskin's **Algorithm 8.2** (steady-ant unit-Monge
sub-permutation multiplication `A ⊡ B`, cited at `main.tex:620`) of Gawrychowski, Manea, and
Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`).

Given valid sparse sub-permutations `A : SubPerm r h` and `B : SubPerm h c`, `unitMongeMul A B`
computes a valid `C : SubPerm r c` whose distribution matrix equals the tropical min-plus product
`C.dist x y = minPlusDist A B x y = min_{0 ≤ z ≤ h} (A.dist x z + B.dist z y)` in at most
`16 * (r + c + h) * (Nat.clog 2 h + 1)` ticks ($O((r + c + h) \log(h + 2))$).

## Main definitions

* `Papers.arxiv_1810_07422.unitMongeMul`: divide-and-conquer steady-ant multiplication `A ⊡ B`.

## Main results

* `Papers.arxiv_1810_07422.unitMongeMul_spec`: validity, exact tropical distribution-matrix
  identity `C.dist = minPlusDist A B`, and $O((r + c + h) \log(h + 2))$ time bound.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section CombineStep

private def hasAL {r h : ℕ} (A : SubPerm r h) (h1 : ℕ) (x : Fin r) : Bool :=
  match A.rowToCol[x.val]? with
  | some (some z) => decide (z.val < h1)
  | _ => false

private def hasBB {h c : ℕ} (B : SubPerm h c) (h1 : ℕ) (y : Fin c) : Bool :=
  match B.colToRow[y.val]? with
  | some (some z) => decide (h1 ≤ z.val)
  | _ => false

private def deltaRowStep {r h c : ℕ} (A : SubPerm r h) (h1 : ℕ) (C1 C2 : SubPerm r c)
    (x : Fin r) (y : ℕ) : ℤ :=
  (if hasAL A h1 x then (1 : ℤ) else 0) +
    (match C2.rowToCol[x.val]? with
      | some (some j) => if j.val < y then (1 : ℤ) else 0
      | _ => 0) -
    (match C1.rowToCol[x.val]? with
      | some (some j) => if j.val < y then (1 : ℤ) else 0
      | _ => 0)

private def deltaColStep {r h c : ℕ} (B : SubPerm h c) (h1 : ℕ) (C1 C2 : SubPerm r c)
    (x : ℕ) (y : Fin c) : ℤ :=
  (if hasBB B h1 y then (1 : ℤ) else 0) +
    (match C1.colToRow[y.val]? with
      | some (some i) => if x ≤ i.val then (1 : ℤ) else 0
      | _ => 0) -
    (match C2.colToRow[y.val]? with
      | some (some i) => if x ≤ i.val then (1 : ℤ) else 0
      | _ => 0)

private def advanceYLoop {r h c : ℕ} (B : SubPerm h c) (h1 : ℕ) (C1 C2 : SubPerm r c)
    (x y : ℕ) (δ : ℤ) : TimeM ℕ (ℕ × ℤ) :=
  if hy : y < c then
    if 0 < δ then do
      TimeM.tick 1
      advanceYLoop B h1 C1 C2 x (y + 1) (δ - deltaColStep B h1 C1 C2 x ⟨y, hy⟩)
    else pure (y, δ)
  else pure (y, δ)
termination_by c - y

private def antRowsLoop {r h c : ℕ} (A : SubPerm r h) (B : SubPerm h c) (h1 : ℕ)
    (C1 C2 : SubPerm r c) (x y : ℕ) (δ : ℤ) (splitArr : Array ℕ) : TimeM ℕ (Array ℕ) :=
  if 0 < x then
    if hxr : x - 1 < r then do
      let x' := x - 1
      let δ1 := δ + deltaRowStep A h1 C1 C2 ⟨x', hxr⟩ y
      let (y', δ') ← advanceYLoop B h1 C1 C2 x' y δ1
      TimeM.tick 1
      let s := if δ' ≤ 0 then y' else c + 1
      let splitArr' := if hs : x' < splitArr.size then splitArr.set x' s hs else splitArr
      antRowsLoop A B h1 C1 C2 x' y' δ' splitArr'
    else pure splitArr
  else pure splitArr
termination_by x

private def combineRowEntry {r c : ℕ} (C1 C2 : SubPerm r c) (splitArr : Array ℕ)
    (x : Fin r) : Option (Fin c) :=
  let sCur := splitArr[x.val]?.getD 0
  let sNxt := splitArr[x.val + 1]?.getD 0
  if hlt : sNxt < sCur then
    if h : sCur ≤ c then some ⟨sCur - 1, by omega⟩ else none
  else
    match C1.rowToCol[x.val]? with
    | some (some j) => if j.val < sCur then some j else none
    | _ =>
      match C2.rowToCol[x.val]? with
      | some (some j) => if sCur ≤ j.val then some j else none
      | _ => none

private def combineRowsLoop {r c : ℕ} (C1 C2 : SubPerm r c) (splitArr : Array ℕ)
    (cur : ℕ) (acc : Array (Option (Fin c))) : TimeM ℕ (Array (Option (Fin c))) :=
  if h : cur < r then do
    TimeM.tick 1
    combineRowsLoop C1 C2 splitArr (cur + 1) (acc.push (combineRowEntry C1 C2 splitArr ⟨cur, h⟩))
  else
    pure acc
termination_by r - cur

private theorem advanceYLoop_le_c {r h c : ℕ} (B : SubPerm h c) (h1 : ℕ) (C1 C2 : SubPerm r c)
    (x : ℕ) :
    ∀ (d y : ℕ), c - y = d → y ≤ c → ∀ (δ : ℤ),
      (advanceYLoop B h1 C1 C2 x y δ).ret.1 ≤ c := by
  intro d
  induction d with
  | zero =>
    intro y hrem hy δ; have hnot : ¬ y < c := by omega
    rw [advanceYLoop]; simp [hnot, hy]
  | succ d ih =>
    intro y hrem hy δ; have hlt : y < c := by omega
    rw [advanceYLoop]; simp only [hlt, ↓reduceDIte]
    split_ifs
    · simp only [TimeM.ret_bind]; exact ih (y + 1) (by omega) (by omega) _
    · simpa using hy

private theorem advanceYLoop_spec {r h c : ℕ} {B : SubPerm h c} {h1 : ℕ} {C1 C2 : SubPerm r c}
    {Δ : Fin (r + 1) → Fin (c + 1) → ℤ} {x : ℕ} (hx : x ≤ r)
    (hstep : ∀ y : Fin c,
      Δ ⟨x, by omega⟩ y.castSucc - Δ ⟨x, by omega⟩ y.succ = deltaColStep B h1 C1 C2 x y ∧
      (deltaColStep B h1 C1 C2 x y = 0 ∨ deltaColStep B h1 C1 C2 x y = 1)) :
    ∀ (d y : ℕ) (hrem : c - y = d) (hy : y ≤ c) (δ : ℤ),
      δ = Δ ⟨x, by omega⟩ ⟨y, by omega⟩ →
      (∀ (j : ℕ) (hj : j < y), 0 < Δ ⟨x, by omega⟩ ⟨j, by omega⟩) →
      let out := advanceYLoop B h1 C1 C2 x y δ
      y ≤ out.ret.1 ∧ out.ret.1 ≤ c ∧
        out.ret.2 = Δ ⟨x, by omega⟩ ⟨out.ret.1,
          by have := advanceYLoop_le_c B h1 C1 C2 x d y hrem hy δ; dsimp only [out]; omega⟩ ∧
        (∀ (j : ℕ) (hj : j < out.ret.1), 0 < Δ ⟨x, by omega⟩
          ⟨j, by have hle : out.ret.1 ≤ c := advanceYLoop_le_c B h1 C1 C2 x d y hrem hy δ; omega⟩) ∧
        (out.ret.1 < c → out.ret.2 ≤ 0) ∧
        out.time = out.ret.1 - y := by
  intro d
  induction d with
  | zero =>
    intro y hrem hy δ hδ hpos
    have hnot : ¬ y < c := by omega
    have hret : (advanceYLoop B h1 C1 C2 x y δ).ret = (y, δ) := by
      rw [advanceYLoop]; simp [hnot]
    have htime : (advanceYLoop B h1 C1 C2 x y δ).time = 0 := by
      rw [advanceYLoop]; simp [hnot]
    dsimp only; simp only [hret, htime]
    exact ⟨le_rfl, hy, hδ, hpos, fun h => by omega, by omega⟩
  | succ d ih =>
    intro y hrem hy δ hδ hpos
    have hlt : y < c := by omega
    by_cases hgt : 0 < δ
    · have hst := (hstep ⟨y, hlt⟩).1
      have hδ' : δ - deltaColStep B h1 C1 C2 x ⟨y, hlt⟩ = Δ ⟨x, by omega⟩ ⟨y + 1, by omega⟩ := by
        have h1' : (⟨y, hlt⟩ : Fin c).castSucc = ⟨y, by omega⟩ := Fin.ext rfl
        have h2' : (⟨y, hlt⟩ : Fin c).succ = ⟨y + 1, by omega⟩ := Fin.ext rfl
        rw [h1', h2'] at hst
        omega
      have hpos' : ∀ (j : ℕ) (hj : j < y + 1), 0 < Δ ⟨x, by omega⟩ ⟨j, by omega⟩ := by
        intro j hj
        by_cases hjlt : j < y
        · exact hpos j hjlt
        · have heq : j = y := by omega
          subst heq; omega
      have hrec := ih (y + 1) (by omega) (by omega) _ hδ' hpos'
      obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := hrec
      have hret : (advanceYLoop B h1 C1 C2 x y δ).ret =
          (advanceYLoop B h1 C1 C2 x (y + 1)
            (δ - deltaColStep B h1 C1 C2 x ⟨y, hlt⟩)).ret := by
        rw [advanceYLoop]; simp [hlt, hgt]
      have htime : (advanceYLoop B h1 C1 C2 x y δ).time =
          1 + (advanceYLoop B h1 C1 C2 x (y + 1)
            (δ - deltaColStep B h1 C1 C2 x ⟨y, hlt⟩)).time := by
        rw [advanceYLoop]; simp [hlt, hgt]
      dsimp only; simp only [hret, htime]
      exact ⟨by omega, hr2, hr3, hr4, hr5, by omega⟩
    · have hret : (advanceYLoop B h1 C1 C2 x y δ).ret = (y, δ) := by
        rw [advanceYLoop]; simp [hlt, hgt]
      have htime : (advanceYLoop B h1 C1 C2 x y δ).time = 0 := by
        rw [advanceYLoop]; simp [hlt, hgt]
      dsimp only; simp only [hret, htime]
      exact ⟨le_rfl, hy, hδ, hpos, fun _ => by omega, by omega⟩

private theorem antRowsLoop_size {r h c : ℕ} (A : SubPerm r h) (B : SubPerm h c) (h1 : ℕ)
    (C1 C2 : SubPerm r c) :
    ∀ (x y : ℕ) (δ : ℤ) (splitArr : Array ℕ),
      (antRowsLoop A B h1 C1 C2 x y δ splitArr).ret.size = splitArr.size := by
  intro x
  induction x with
  | zero => intro y δ splitArr; rw [antRowsLoop]; simp
  | succ x ih =>
    intro y δ splitArr
    rw [antRowsLoop]
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hxr : x < r
    · simp only [hxr, ↓reduceDIte, TimeM.ret_bind]
      rw [ih]
      split_ifs <;> simp
    · simp [hxr]

private theorem antRowsLoop_spec {r h c : ℕ} {A : SubPerm r h} {B : SubPerm h c} {h1 : ℕ}
    {C1 C2 : SubPerm r c} {Δ : Fin (r + 1) → Fin (c + 1) → ℤ}
    (hrow : ∀ (x : Fin r) (y : Fin (c + 1)),
      Δ x.castSucc y - Δ x.succ y = deltaRowStep A h1 C1 C2 x y.val ∧
      (deltaRowStep A h1 C1 C2 x y.val = 0 ∨ deltaRowStep A h1 C1 C2 x y.val = 1))
    (hcol : ∀ (x : Fin (r + 1)) (y : Fin c),
      Δ x y.castSucc - Δ x y.succ = deltaColStep B h1 C1 C2 x.val y ∧
      (deltaColStep B h1 C1 C2 x.val y = 0 ∨ deltaColStep B h1 C1 C2 x.val y = 1)) :
    ∀ (x : ℕ) (hx : x ≤ r) (y : ℕ) (hy : y ≤ c) (δ : ℤ),
      δ = Δ ⟨x, by omega⟩ ⟨y, by omega⟩ →
      (∀ (j : ℕ) (hj : j < y), 0 < Δ ⟨x, by omega⟩ ⟨j, by omega⟩) →
      (y < c → δ ≤ 0) →
      ∀ (splitArr : Array ℕ) (hsz : splitArr.size = r + 1),
      (∀ (i : ℕ) (hi : i ≤ r), x ≤ i →
        splitArr[i]'(by omega) ≤ c + 1 ∧
        ∀ (j : ℕ) (hj : j ≤ c), j < splitArr[i]'(by omega) ↔ 0 < Δ ⟨i, by omega⟩ ⟨j, by omega⟩) →
      let out := antRowsLoop A B h1 C1 C2 x y δ splitArr
      out.ret.size = r + 1 ∧
        (∀ (i : ℕ) (hi : i ≤ r),
          out.ret[i]'(by rw [antRowsLoop_size, hsz]; omega) ≤ c + 1 ∧
          ∀ (j : ℕ) (hj : j ≤ c),
            j < out.ret[i]'(by rw [antRowsLoop_size, hsz]; omega) ↔
              0 < Δ ⟨i, by omega⟩ ⟨j, by omega⟩) ∧
        out.time ≤ x + (c - y) := by
  have hcol_anti : ∀ (x : Fin (r + 1)) (j₁ j₂ : ℕ) (h1' : j₁ ≤ j₂) (h2' : j₂ ≤ c),
      Δ x ⟨j₂, by omega⟩ ≤ Δ x ⟨j₁, by omega⟩ := by
    intro x j₁ j₂ h1' h2'
    suffices ∀ d (hd : j₁ + d ≤ c), Δ x ⟨j₁ + d, by omega⟩ ≤ Δ x ⟨j₁, by omega⟩ by
      have := this (j₂ - j₁) (by omega)
      have hfeq : (⟨j₁ + (j₂ - j₁), by omega⟩ : Fin (c + 1)) = ⟨j₂, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [hfeq] using this
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have h1'' := ih (by omega)
      have h2'' := hcol x ⟨j₁ + d, by omega⟩
      have hca : (⟨j₁ + d, by omega⟩ : Fin c).castSucc = ⟨j₁ + d, by omega⟩ := Fin.ext rfl
      have hsu : (⟨j₁ + d, by omega⟩ : Fin c).succ = ⟨j₁ + (d + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hca, hsu] at h2''
      rcases h2'' with ⟨hsub, h0 | h1'⟩ <;> omega
  intro x
  induction x with
  | zero =>
    intro hx y hy δ hδ hpos hle splitArr hsz hinv
    have hret : (antRowsLoop A B h1 C1 C2 0 y δ splitArr).ret = splitArr := by
      rw [antRowsLoop]; simp
    have htime : (antRowsLoop A B h1 C1 C2 0 y δ splitArr).time = 0 := by
      rw [antRowsLoop]; simp
    dsimp only; simp only [hret, htime]
    exact ⟨hsz, fun i hi => hinv i hi (Nat.zero_le i), Nat.zero_le _⟩
  | succ x ih =>
    intro hx y hy δ hδ hpos hle splitArr hsz hinv
    have hxr : x < r := by omega
    let δ1 := δ + deltaRowStep A h1 C1 C2 ⟨x, hxr⟩ y
    have hδ1 : δ1 = Δ ⟨x, by omega⟩ ⟨y, by omega⟩ := by
      have hst := (hrow ⟨x, hxr⟩ ⟨y, by omega⟩).1
      have hc1 : (⟨x, hxr⟩ : Fin r).castSucc = ⟨x, by omega⟩ := Fin.ext rfl
      have hs1 : (⟨x, hxr⟩ : Fin r).succ = ⟨x + 1, by omega⟩ := Fin.ext rfl
      rw [hc1, hs1] at hst
      dsimp only [δ1] at hst ⊢; rw [hδ]; omega
    have hpos1 : ∀ (j : ℕ) (hj : j < y), 0 < Δ ⟨x, by omega⟩ ⟨j, by omega⟩ := by
      intro j hj
      have h1' := hpos j hj
      have hst := hrow ⟨x, hxr⟩ ⟨j, by omega⟩
      have hc1 : (⟨x, hxr⟩ : Fin r).castSucc = ⟨x, by omega⟩ := Fin.ext rfl
      have hs1 : (⟨x, hxr⟩ : Fin r).succ = ⟨x + 1, by omega⟩ := Fin.ext rfl
      rw [hc1, hs1] at hst
      rcases hst with ⟨hsub, h0 | h1''⟩ <;> omega
    have hadv := advanceYLoop_spec (B := B) (h1 := h1) (C1 := C1) (C2 := C2)
      (x := x) (by omega) (hcol ⟨x, by omega⟩) (c - y) y rfl hy δ1 hδ1 hpos1
    set advOut := advanceYLoop B h1 C1 C2 x y δ1
    have hy_le : y ≤ advOut.ret.1 := hadv.1
    have hy'_le : advOut.ret.1 ≤ c := hadv.2.1
    have hδ'_eq : advOut.ret.2 = Δ ⟨x, by omega⟩ ⟨advOut.ret.1, by omega⟩ := hadv.2.2.1
    have hpos' : ∀ (j : ℕ) (hj : j < advOut.ret.1), 0 < Δ ⟨x, by omega⟩ ⟨j, by omega⟩ :=
      hadv.2.2.2.1
    have hle' : advOut.ret.1 < c → advOut.ret.2 ≤ 0 := hadv.2.2.2.2.1
    have hadv_t : advOut.time = advOut.ret.1 - y := hadv.2.2.2.2.2
    let y' := advOut.ret.1
    let δ' := advOut.ret.2
    let s := if δ' ≤ 0 then y' else c + 1
    let splitArr' := splitArr.set x s (by omega)
    have hsz' : splitArr'.size = r + 1 := by simp [splitArr', hsz]
    have hinv' : ∀ (i : ℕ) (hi : i ≤ r), x ≤ i →
        splitArr'[i]'(by omega) ≤ c + 1 ∧
        ∀ (j : ℕ) (hj : j ≤ c),
          j < splitArr'[i]'(by omega) ↔ 0 < Δ ⟨i, by omega⟩ ⟨j, by omega⟩ := by
      intro i hi hxi
      by_cases hieq : i = x
      · subst i
        have hget : splitArr'[x]'(by omega) = s := by simp [splitArr']
        simp only [hget]
        refine ⟨by dsimp only [s]; split_ifs <;> omega, fun j hj => ?_⟩
        dsimp only [s]
        split_ifs with hδle
        · constructor
          · intro hjlt; exact hpos' j hjlt
          · intro hgt
            by_contra hge
            have hanti := hcol_anti ⟨x, by omega⟩ y' j (by omega) hj
            dsimp only [y', δ'] at hanti hδle
            omega
        · have hy'_eq_c : y' = c := by by_contra hne; exact hδle (hle' (by omega))
          constructor
          · intro _
            by_cases hjlt : j < c
            · exact hpos' j (by omega)
            · have hjeq : j = c := by omega
              subst j
              have : Δ ⟨x, by omega⟩ ⟨c, by omega⟩ = δ' := by
                dsimp only [δ']; rw [hδ'_eq]; congr 1; exact Fin.ext hy'_eq_c.symm
              omega
          · intro _; omega
      · have hget : splitArr'[i]'(by omega) = splitArr[i]'(by omega) :=
          Array.getElem_set_ne (by omega) (by omega) (Ne.symm hieq)
        simp only [hget]
        exact hinv i hi (by omega)
    have hrec := ih (by omega) y' hy'_le δ' hδ'_eq hpos' hle' splitArr' hsz' hinv'
    have hret : (antRowsLoop A B h1 C1 C2 (x + 1) y δ splitArr).ret =
        (antRowsLoop A B h1 C1 C2 x y' δ' splitArr').ret := by
      rw [antRowsLoop]
      simp only [Nat.zero_lt_succ, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, hxr,
        TimeM.ret_bind, δ1, advOut, y', δ', s, hsz, show x < r + 1 by omega, splitArr']
    have htime : (antRowsLoop A B h1 C1 C2 (x + 1) y δ splitArr).time =
        advOut.time + 1 + (antRowsLoop A B h1 C1 C2 x y' δ' splitArr').time := by
      rw [antRowsLoop]
      simp only [Nat.zero_lt_succ, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, hxr,
        TimeM.time_bind, TimeM.time_tick, δ1, advOut, y', δ', s, hsz, show x < r + 1 by omega,
        splitArr', Nat.add_assoc]
    dsimp only; simp only [hret, htime]
    exact ⟨hrec.1, hrec.2.1, by omega⟩

private theorem combineRowsLoop_size {r c : ℕ} (C1 C2 : SubPerm r c) (splitArr : Array ℕ) :
    ∀ (cur : ℕ) (acc : Array (Option (Fin c))),
      (combineRowsLoop C1 C2 splitArr cur acc).ret.size = acc.size + (r - cur) := by
  intro cur
  induction hrem : r - cur generalizing cur with
  | zero =>
    intro acc; have hnot : ¬ cur < r := by omega
    rw [combineRowsLoop]; simp [hnot]
  | succ d ih =>
    intro acc; have hlt : cur < r := by omega
    rw [combineRowsLoop]; simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (cur + 1) (by omega)]; simp; omega

private theorem combineRowsLoop_spec {r c : ℕ} (C1 C2 : SubPerm r c) (splitArr : Array ℕ) :
    ∀ (d cur : ℕ), r - cur = d → ∀ (hcur : cur ≤ r)
      (acc : Array (Option (Fin c))) (hacc : acc.size = cur),
      (∀ (x : Fin r) (hx : x.val < cur),
        acc[x.val]'(by omega) = combineRowEntry C1 C2 splitArr x) →
      let out := combineRowsLoop C1 C2 splitArr cur acc
      out.ret.size = r ∧
        (∀ (x : Fin r),
          out.ret[x.val]'(by rw [combineRowsLoop_size]; omega) =
            combineRowEntry C1 C2 splitArr x) ∧
        out.time = d := by
  intro d
  induction d with
  | zero =>
    intro cur hrem hcur acc hacc hprev
    have hnot : ¬ cur < r := by omega
    have hret : (combineRowsLoop C1 C2 splitArr cur acc).ret = acc := by
      rw [combineRowsLoop]; simp [hnot]
    have htime : (combineRowsLoop C1 C2 splitArr cur acc).time = 0 := by
      rw [combineRowsLoop]; simp [hnot]
    dsimp only; simp only [hret, htime]
    exact ⟨by omega, fun x => hprev x (by omega), trivial⟩
  | succ d ih =>
    intro cur hrem hcur acc hacc hprev
    have hlt : cur < r := by omega
    let entry := combineRowEntry C1 C2 splitArr ⟨cur, hlt⟩
    have hrec := ih (cur + 1) (by omega) (by omega) (acc.push entry) (by simp [hacc])
      (fun x hx => by
        by_cases hlt' : x.val < cur
        · rw [Array.getElem_push_lt (by omega)]; exact hprev x hlt'
        · have heq : x = ⟨cur, hlt⟩ := Fin.ext (by dsimp; omega)
          subst heq; simp only [← hacc, Array.getElem_push_eq, entry])
    have hret : (combineRowsLoop C1 C2 splitArr cur acc).ret =
        (combineRowsLoop C1 C2 splitArr (cur + 1) (acc.push entry)).ret := by
      rw [combineRowsLoop]; simp only [hlt, ↓reduceDIte, TimeM.ret_bind, entry]
    have htime : (combineRowsLoop C1 C2 splitArr cur acc).time =
        1 + (combineRowsLoop C1 C2 splitArr (cur + 1) (acc.push entry)).time := by
      rw [combineRowsLoop]; simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, entry]
    dsimp only; simp only [hret, htime]
    exact ⟨hrec.1, hrec.2.1, by omega⟩

/-- Core cell theorem: the 4-line `combineRowEntry` formula equals the exact `1 × 1`
cross-difference of `D = min(D1, D2)` at every `(x, y) : Fin r × Fin c`! -/
private theorem combineRowEntry_crossDiff {r h c : ℕ} {A : SubPerm r h} {h1 : ℕ}
    {C1 C2 : SubPerm r c} (hC1 : C1.Valid) (hC2 : C2.Valid)
    {D1 D2 : Fin (r + 1) → Fin (c + 1) → ℕ}
    (hdisj1 : ∀ x : Fin r, hasAL A h1 x = false →
      C1.rowToCol[x.val]'(hC1.row_size.symm ▸ x.isLt) = none)
    (hdisj2 : ∀ x : Fin r, hasAL A h1 x = true →
      C2.rowToCol[x.val]'(hC2.row_size.symm ▸ x.isLt) = none)
    (hcd1 : ∀ (x : Fin r) (y : Fin c),
      D1 x.castSucc y.succ + D1 x.succ y.castSucc =
        D1 x.castSucc y.castSucc + D1 x.succ y.succ + C1.mat x y)
    (hcd2 : ∀ (x : Fin r) (y : Fin c),
      D2 x.castSucc y.succ + D2 x.succ y.castSucc =
        D2 x.castSucc y.castSucc + D2 x.succ y.succ + C2.mat x y)
    (hrowΔ : ∀ (x : Fin r) (y : Fin (c + 1)),
      ((D2 x.castSucc y : ℤ) - (D1 x.castSucc y : ℤ)) - ((D2 x.succ y : ℤ) - (D1 x.succ y : ℤ)) =
        deltaRowStep A h1 C1 C2 x y.val ∧
      (deltaRowStep A h1 C1 C2 x y.val = 0 ∨ deltaRowStep A h1 C1 C2 x y.val = 1))
    (hcolΔ : ∀ (x : Fin (r + 1)) (y : Fin c),
      (((D2 x y.castSucc : ℤ) - (D1 x y.castSucc : ℤ)) -
        ((D2 x y.succ : ℤ) - (D1 x y.succ : ℤ))) = 0 ∨
      (((D2 x y.castSucc : ℤ) - (D1 x y.castSucc : ℤ)) -
        ((D2 x y.succ : ℤ) - (D1 x y.succ : ℤ))) = 1)
    {splitArr : Array ℕ} (hsz : splitArr.size = r + 1)
    (hsp : ∀ (i : ℕ) (hi : i ≤ r),
      splitArr[i]'(by omega) ≤ c + 1 ∧
      ∀ (j : ℕ) (hj : j ≤ c),
        j < splitArr[i]'(by omega) ↔
          0 < ((D2 ⟨i, by omega⟩ ⟨j, by omega⟩ : ℤ) - (D1 ⟨i, by omega⟩ ⟨j, by omega⟩ : ℤ)))
    (x : Fin r) (y : Fin c) :
    min (D1 x.castSucc y.succ) (D2 x.castSucc y.succ) +
      min (D1 x.succ y.castSucc) (D2 x.succ y.castSucc) =
    min (D1 x.castSucc y.castSucc) (D2 x.castSucc y.castSucc) +
      min (D1 x.succ y.succ) (D2 x.succ y.succ) +
      (if combineRowEntry C1 C2 splitArr x = some y then 1 else 0) := by
  let a : ℤ := (D2 x.castSucc y.castSucc : ℤ) - (D1 x.castSucc y.castSucc : ℤ)
  let b : ℤ := (D2 x.castSucc y.succ : ℤ) - (D1 x.castSucc y.succ : ℤ)
  let cp : ℤ := (D2 x.succ y.castSucc : ℤ) - (D1 x.succ y.castSucc : ℤ)
  let d : ℤ := (D2 x.succ y.succ : ℤ) - (D1 x.succ y.succ : ℤ)
  have hab : a - b = 0 ∨ a - b = 1 := hcolΔ x.castSucc y
  have hcd : cp - d = 0 ∨ cp - d = 1 := hcolΔ x.succ y
  have hac : a - cp = deltaRowStep A h1 C1 C2 x y.val ∧ (a - cp = 0 ∨ a - cp = 1) := by
    have h1' := hrowΔ x y.castSucc
    exact ⟨h1'.1, by rw [h1'.1]; exact h1'.2⟩
  have hbd : b - d = deltaRowStep A h1 C1 C2 x (y.val + 1) ∧ (b - d = 0 ∨ b - d = 1) := by
    have h1' := hrowΔ x y.succ
    exact ⟨h1'.1, by rw [h1'.1]; exact h1'.2⟩
  have hm1 := hcd1 x y
  have hm2 := hcd2 x y
  have hC1_01 : C1.mat x y = 0 ∨ C1.mat x y = 1 := by
    rw [C1.mat_eq_row hC1]; split_ifs <;> simp
  have hC2_01 : C2.mat x y = 0 ∨ C2.mat x y = 1 := by
    rw [C2.mat_eq_row hC2]; split_ifs <;> simp
  have hnot_both : ¬ (C1.mat x y = 1 ∧ C2.mat x y = 1) := by
    rintro ⟨h1', h2'⟩
    rw [C1.mat_eq_row hC1] at h1'; rw [C2.mat_eq_row hC2] at h2'
    cases hal : hasAL A h1 x
    · rw [hdisj1 x hal] at h1'; simp at h1'
    · rw [hdisj2 x hal] at h2'; simp at h2'
  -- Express `sCur = splitArr[x]` and `sNxt = splitArr[x + 1]`:
  have hsCur_get : splitArr[x.val]?.getD 0 = splitArr[x.val]'(by omega) := by
    rw [Array.getElem?_eq_getElem (by omega)]; rfl
  have hsNxt_get : splitArr[x.val + 1]?.getD 0 = splitArr[x.val + 1]'(by omega) := by
    rw [Array.getElem?_eq_getElem (by omega)]; rfl
  set sCur := splitArr[x.val]'(by omega)
  set sNxt := splitArr[x.val + 1]'(by omega)
  have hsCur_le : sCur ≤ c + 1 := (hsp x.val (by omega)).1
  have hsNxt_le : sNxt ≤ c + 1 := (hsp (x.val + 1) (by omega)).1
  have ha_iff : y.val < sCur ↔ 0 < a := (hsp x.val (by omega)).2 y.val (by omega)
  have hb_iff : y.val + 1 < sCur ↔ 0 < b := (hsp x.val (by omega)).2 (y.val + 1) (by omega)
  have hcp_iff : y.val < sNxt ↔ 0 < cp := (hsp (x.val + 1) (by omega)).2 y.val (by omega)
  have hd_iff : y.val + 1 < sNxt ↔ 0 < d := (hsp (x.val + 1) (by omega)).2 (y.val + 1) (by omega)
  have hsNxt_le_sCur : sNxt ≤ sCur := by
    by_contra hgt
    have hlt_c : sCur < c + 1 := by omega
    have h1' := ((hsp (x.val + 1) (by omega)).2 sCur (by omega)).mp (by omega)
    have h2' : ¬ 0 < ((D2 ⟨x.val, by omega⟩ ⟨sCur, by omega⟩ : ℤ) -
        (D1 ⟨x.val, by omega⟩ ⟨sCur, by omega⟩ : ℤ)) := by
      rw [← (hsp x.val (by omega)).2 sCur (by omega)]; exact Nat.lt_irrefl _
    have hst := hrowΔ x ⟨sCur, by omega⟩
    have hc1 : x.castSucc = ⟨x.val, by omega⟩ := Fin.ext rfl
    have hs1 : x.succ = ⟨x.val + 1, by omega⟩ := Fin.ext rfl
    rw [hc1, hs1] at hst
    omega
  -- Check `combineRowEntry` matches exact `0/1` value `rhs`:
  -- First, note the exact integer identity:
  -- `min(D1_01, D2_01) + min(D1_10, D2_10) - min(D1_00, D2_00) - min(D1_11, D2_11)`
  -- `= C1[x, y] + (min 0 b + min 0 cp - min 0 a - min 0 d)`!
  have hC1_get : C1.rowToCol[x.val]? = some (C1.rowToCol[x.val]'(hC1.row_size.symm ▸ x.isLt)) :=
    Array.getElem?_eq_getElem (hC1.row_size.symm ▸ x.isLt)
  have hC2_get : C2.rowToCol[x.val]? = some (C2.rowToCol[x.val]'(hC2.row_size.symm ▸ x.isLt)) :=
    Array.getElem?_eq_getElem (hC2.row_size.symm ▸ x.isLt)
  have hval_entry :
      (if combineRowEntry C1 C2 splitArr x = some y then (1 : ℕ) else 0) =
      if sNxt < sCur then
        if sCur ≤ c ∧ y.val + 1 = sCur then 1 else 0
      else if y.val < sCur then C1.mat x y else C2.mat x y := by
    unfold combineRowEntry
    simp only [hsCur_get, hsNxt_get, hC1_get, hC2_get, C1.mat_eq_row hC1, C2.mat_eq_row hC2]
    by_cases hlt : sNxt < sCur
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hsc : sCur ≤ c
      · simp only [hsc, ↓reduceDIte, Option.some.injEq, true_and]
        have hiff : (⟨sCur - 1, by omega⟩ : Fin c) = y ↔ y.val + 1 = sCur := by
          constructor
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · intro h; exact Fin.ext (by dsimp; omega)
        simp [hiff]
      · simp [hsc]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      cases hc1 : C1.rowToCol[x.val]'(hC1.row_size.symm ▸ x.isLt) with
      | some j1 =>
        have hc2 : C2.rowToCol[x.val]'(hC2.row_size.symm ▸ x.isLt) = none := by
          cases hal : hasAL A h1 x
          · rw [hdisj1 x hal] at hc1; cases hc1
          · exact hdisj2 x hal
        rw [hc2]
        by_cases hj1 : j1.val < sCur
        · simp only [hj1, ↓reduceIte]
          by_cases hjeq : j1 = y
          · subst hjeq; simp [hj1]
          · simp [hjeq]
        · simp only [hj1, ↓reduceIte]
          by_cases hjeq : j1 = y
          · subst hjeq; simp [hj1]
          · simp [hjeq]
      | none =>
        cases hc2 : C2.rowToCol[x.val]'(hC2.row_size.symm ▸ x.isLt) with
        | none => split_ifs <;> simp
        | some j2 =>
          by_cases hj2 : sCur ≤ j2.val
          · simp only [hj2, ↓reduceIte]
            by_cases hjeq : j2 = y
            · subst hjeq
              have hnotlt : ¬ j2.val < sCur := by omega
              simp [hnotlt]
            · simp [hjeq]
          · simp only [hj2, ↓reduceIte]
            by_cases hjeq : j2 = y
            · subst hjeq
              have hlt' : j2.val < sCur := by omega
              simp [hlt']
            · simp [hjeq]
  rw [hval_entry]
  have hab' : 0 ≤ a - b ∧ a - b ≤ 1 := by rcases hab with h | h <;> omega
  have hcd' : 0 ≤ cp - d ∧ cp - d ≤ 1 := by rcases hcd with h | h <;> omega
  have hac' : 0 ≤ a - cp ∧ a - cp ≤ 1 := by rcases hac.2 with h | h <;> omega
  have hbd' : 0 ≤ b - d ∧ b - d ≤ 1 := by rcases hbd.2 with h | h <;> omega
  have hC1_le1 : C1.mat x y ≤ 1 := by rcases hC1_01 with h | h <;> omega
  have hC2_le1 : C2.mat x y ≤ 1 := by rcases hC2_01 with h | h <;> omega
  have hcrossΔ : (b + cp) - (a + d) = (C2.mat x y : ℤ) - (C1.mat x y : ℤ) := by
    dsimp only [a, b, cp, d]; omega
  by_cases hlt : sNxt < sCur
  · simp only [hlt, ↓reduceIte]
    have hstep_corner : deltaRowStep A h1 C1 C2 x (sCur - 1) = 1 := by
      have h1' := (hsp x.val (by omega)).2 (sCur - 1) (by omega)
      have h2' := (hsp (x.val + 1) (by omega)).2 (sCur - 1) (by omega)
      have hp1 : 0 < ((D2 ⟨x.val, by omega⟩ ⟨sCur - 1, by omega⟩ : ℤ) -
          (D1 ⟨x.val, by omega⟩ ⟨sCur - 1, by omega⟩ : ℤ)) := h1'.mp (by omega)
      have hp2 : ¬ 0 < ((D2 ⟨x.val + 1, by omega⟩ ⟨sCur - 1, by omega⟩ : ℤ) -
          (D1 ⟨x.val + 1, by omega⟩ ⟨sCur - 1, by omega⟩ : ℤ)) := by
        rw [← h2']; omega
      have hst := hrowΔ x ⟨sCur - 1, by omega⟩
      have hc1 : x.castSucc = ⟨x.val, by omega⟩ := Fin.ext rfl
      have hs1 : x.succ = ⟨x.val + 1, by omega⟩ := Fin.ext rfl
      rw [hc1, hs1] at hst
      rcases hst with ⟨hsub, h0 | h1''⟩ <;> omega
    have hC1_zero_lt : y.val + 1 < sCur → C1.mat x y = 0 := by
      intro hy1
      rw [C1.mat_eq_row hC1]
      split_ifs with hxy
      · exfalso
        have hstep_u : deltaRowStep A h1 C1 C2 x (sCur - 1) = 0 := by
          unfold deltaRowStep
          rw [hC1_get, hC2_get, hxy]
          have hhal : hasAL A h1 x = true := by
            cases hal : hasAL A h1 x
            · rw [hdisj1 x hal] at hxy; cases hxy
            · rfl
          rw [hhal, hdisj2 x hhal]
          have hylt : y.val < sCur - 1 := by omega
          simp [hylt]
        omega
      · rfl
    have hC2_zero_ge : sCur ≤ y.val → C2.mat x y = 0 := by
      intro hy2
      rw [C2.mat_eq_row hC2]
      split_ifs with hxy
      · exfalso
        have hstep_u : deltaRowStep A h1 C1 C2 x (sCur - 1) = 0 := by
          unfold deltaRowStep
          rw [hC1_get, hC2_get, hxy]
          have hhal : hasAL A h1 x = false := by
            cases hal : hasAL A h1 x
            · rfl
            · rw [hdisj2 x hal] at hxy; cases hxy
          rw [hhal, hdisj1 x hhal]
          have hynot : ¬ y.val < sCur - 1 := by omega
          simp [hynot]
        omega
      · rfl
    by_cases hcorner : sCur ≤ c ∧ y.val + 1 = sCur
    · simp only [hcorner, and_self, ↓reduceIte]
      have ha_pos : 0 < a := ha_iff.mp (by omega)
      have hb_le : b ≤ 0 := by have := hb_iff; omega
      have hcp_le : cp ≤ 0 := by have := hcp_iff; omega
      dsimp only [a, b, cp, d] at *
      omega
    · simp only [hcorner, ↓reduceIte]
      by_cases hy_left : y.val < sNxt
      · have h1' : C1.mat x y = 0 := hC1_zero_lt (by omega)
        have ha_pos : 0 < a := ha_iff.mp (by omega)
        have hcp_pos : 0 < cp := hcp_iff.mp hy_left
        dsimp only [a, b, cp, d] at *
        omega
      · by_cases hy_mid : y.val + 1 < sCur
        · have h1' : C1.mat x y = 0 := hC1_zero_lt hy_mid
          have ha_pos : 0 < a := ha_iff.mp (by omega)
          have hb_pos : 0 < b := hb_iff.mp hy_mid
          have hcp_le : cp ≤ 0 := by have := hcp_iff; omega
          dsimp only [a, b, cp, d] at *
          omega
        · have hge : sCur ≤ y.val := by omega
          have h2' : C2.mat x y = 0 := hC2_zero_ge hge
          have ha_le : a ≤ 0 := by have := ha_iff; omega
          dsimp only [a, b, cp, d] at *
          omega
  · -- `sNxt = sCur`!
    have hsEq : sNxt = sCur := by omega
    simp only [hlt, ↓reduceIte]
    by_cases hylt : y.val < sCur
    · simp only [hylt, ↓reduceIte]
      have ha_pos : 0 < a := ha_iff.mp hylt
      have hcp_pos : 0 < cp := hcp_iff.mp (by omega)
      dsimp only [a, b, cp, d] at *
      omega
    · simp only [hylt, ↓reduceIte]
      have ha_le : a ≤ 0 := by have := ha_iff; omega
      dsimp only [a, b, cp, d] at *
      omega

end CombineStep

section UnitMongeAlgorithm

/-- Base case `h = 1`: multiply `A : SubPerm r 1` and `B : SubPerm 1 c` in `r + c + 2` ticks. -/
private def unitMongeMulOne {r c : ℕ} (A : SubPerm r 1) (B : SubPerm 1 c) :
    TimeM ℕ (SubPerm r c) := do
  TimeM.tick (r + c + 2)
  let rArr := Array.replicate r none
  let cArr := Array.replicate c none
  match A.colToRow[0]?, B.rowToCol[0]? with
  | some (some i0), some (some j0) =>
    let rArr' := if hi : i0.val < rArr.size then rArr.set i0.val (some j0) hi else rArr
    let cArr' := if hj : j0.val < cArr.size then cArr.set j0.val (some i0) hj else cArr
    return ⟨rArr', cArr'⟩
  | _, _ => return ⟨rArr, cArr⟩

private theorem unitMongeMulOne_spec {r c : ℕ} {A : SubPerm r 1} {B : SubPerm 1 c}
    (hA : A.Valid) (hB : B.Valid) :
    let out := unitMongeMulOne A B
    out.ret.Valid ∧ (∀ x y, out.ret.dist x y = minPlusDist A B x y) ∧
      out.time = r + c + 2 := by
  have hA0 : A.colToRow[0]? = some (A.colToRow[0]'(by rw [hA.col_size]; omega)) :=
    Array.getElem?_eq_getElem (by rw [hA.col_size]; omega)
  have hB0 : B.rowToCol[0]? = some (B.rowToCol[0]'(by rw [hB.row_size]; omega)) :=
    Array.getElem?_eq_getElem (by rw [hB.row_size]; omega)
  have hAdist : ∀ x : Fin (r + 1),
      A.dist x ⟨1, by omega⟩ =
        match A.colToRow[0]'(by rw [hA.col_size]; omega) with
        | some i0 => if x.val ≤ i0.val then 1 else 0
        | none => 0 := by
    intro x
    have hst := A.dist_col_step hA x ⟨0, by omega⟩
    have h0 : (⟨0, by omega⟩ : Fin 1).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
    have h1 : (⟨0, by omega⟩ : Fin 1).succ = ⟨1, by omega⟩ := Fin.ext rfl
    simp only [h0, h1, SubPerm.dist_eq, distributionMatrix_zero_col, Nat.zero_add] at hst
    rw [← SubPerm.dist_eq] at hst
    exact hst
  have hBdist : ∀ y : Fin (c + 1),
      B.dist ⟨0, by omega⟩ y =
        match B.rowToCol[0]'(by rw [hB.row_size]; omega) with
        | some j0 => if j0.val < y.val then 1 else 0
        | none => 0 := by
    intro y
    have hst := B.dist_row_step hB ⟨0, by omega⟩ y
    have h0 : (⟨0, by omega⟩ : Fin 1).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
    have h1 : (⟨0, by omega⟩ : Fin 1).succ = ⟨1, by omega⟩ := Fin.ext rfl
    simp only [h0, h1, SubPerm.dist_eq, distributionMatrix_last_row, Nat.zero_add] at hst
    rw [← SubPerm.dist_eq] at hst
    exact hst
  have hmin_eq : ∀ x y,
      minPlusDist A B x y = min (B.dist ⟨0, by omega⟩ y) (A.dist x ⟨1, by omega⟩) := by
    intro x y
    apply le_antisymm
    · apply le_min
      · have h1 := minPlusDist_le A B x y ⟨0, by omega⟩
        simp only [SubPerm.dist_eq, distributionMatrix_zero_col, Nat.zero_add] at h1
        rw [← SubPerm.dist_eq] at h1; exact h1
      · have h2 := minPlusDist_le A B x y ⟨1, by omega⟩
        simp only [SubPerm.dist_eq, distributionMatrix_last_row, Nat.add_zero] at h2
        rw [← SubPerm.dist_eq] at h2; exact h2
    · apply le_minPlusDist; intro z
      have hz : z = ⟨0, by omega⟩ ∨ z = ⟨1, by omega⟩ := by
        rcases (by omega : z.val = 0 ∨ z.val = 1) with h | h <;>
          [left; right] <;> exact Fin.ext h
      rcases hz with rfl | rfl
      · simp only [SubPerm.dist_eq, distributionMatrix_zero_col, Nat.zero_add]
        rw [← SubPerm.dist_eq]; exact min_le_left _ _
      · simp only [SubPerm.dist_eq, distributionMatrix_last_row, Nat.add_zero]
        rw [← SubPerm.dist_eq]; exact min_le_right _ _
  have htime : (unitMongeMulOne A B).time = r + c + 2 := by
    unfold unitMongeMulOne; simp [hA0, hB0]
    cases A.colToRow[0]'(by rw [hA.col_size]; omega) <;>
      cases B.rowToCol[0]'(by rw [hB.row_size]; omega) <;> simp
  cases hcA : A.colToRow[0]'(by rw [hA.col_size]; omega) with
  | none =>
    have hret : (unitMongeMulOne A B).ret = ⟨Array.replicate r none, Array.replicate c none⟩ := by
      simp [unitMongeMulOne, hA0, hB0, hcA]
    dsimp only; rw [hret, htime]
    refine ⟨⟨by simp, by simp, fun i j => by simp⟩, fun x y => ?_, rfl⟩
    rw [hmin_eq, hAdist, hcA, Nat.min_zero, SubPerm.dist_eq, distributionMatrix_eq]
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    rw [SubPerm.mat_eq]
    simp
  | some i0 =>
    cases hrB : B.rowToCol[0]'(by rw [hB.row_size]; omega) with
    | none =>
      have hret : (unitMongeMulOne A B).ret = ⟨Array.replicate r none, Array.replicate c none⟩ := by
        simp [unitMongeMulOne, hA0, hB0, hcA, hrB]
      dsimp only; rw [hret, htime]
      refine ⟨⟨by simp, by simp, fun i j => by simp⟩, fun x y => ?_, rfl⟩
      rw [hmin_eq, hBdist, hrB, Nat.zero_min, SubPerm.dist_eq, distributionMatrix_eq]
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      rw [SubPerm.mat_eq]
      simp
    | some j0 =>
      let res : SubPerm r c :=
        ⟨(Array.replicate r none).set i0.val (some j0) (by simp [i0.isLt]),
         (Array.replicate c none).set j0.val (some i0) (by simp [j0.isLt])⟩
      have hret : (unitMongeMulOne A B).ret = res := by
        simp [unitMongeMulOne, hA0, hB0, hcA, hrB, res]
      have hv : res.Valid := by
        refine ⟨by simp [res], by simp [res], fun i j => ?_⟩
        dsimp only [res]
        by_cases hi : i0.val = i.val
        · have hi' : i = i0 := Fin.ext hi.symm
          subst hi'
          by_cases hj : j0.val = j.val
          · have hj' : j = j0 := Fin.ext hj.symm
            subst hj'; simp
          · rw [Array.getElem_set_self,
              Array.getElem_set_ne (by simp [j0.isLt]) (by simp [j.isLt]) hj]
            simp [show j0 ≠ j from fun h => hj (congrArg Fin.val h)]
        · rw [Array.getElem_set_ne (by simp [i0.isLt]) (by simp [i.isLt]) hi]
          by_cases hj : j0.val = j.val
          · have hj' : j = j0 := Fin.ext hj.symm
            subst hj'
            simp [show i0 ≠ i from fun h => hi (congrArg Fin.val h)]
          · rw [Array.getElem_set_ne (by simp [j0.isLt]) (by simp [j.isLt]) hj]; simp
      dsimp only; rw [hret, htime]
      refine ⟨hv, fun x y => ?_, rfl⟩
      rw [hmin_eq, hAdist, hBdist, hcA, hrB, SubPerm.dist_eq, distributionMatrix_eq]
      simp_rw [res.mat_eq_row hv]
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j0]
        · dsimp only [res]; simp only [Array.getElem_set_self, ↓reduceIte]
          split_ifs <;> omega
        · intro j _ hne
          dsimp only [res]; simp only [Array.getElem_set_self]
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · intro i _ hne
        apply Finset.sum_eq_zero; intro j _
        dsimp only [res]
        rw [Array.getElem_set_ne (by simp [i0.isLt]) (by simp [i.isLt])
          (fun h => hne (Fin.ext h.symm))]
        simp
      · intro h; exact absurd (Finset.mem_univ i0) h

/-- **Tiskin Algorithm 8.2** (`main.tex:620`): unit-Monge sub-permutation multiplication `A ⊡ B`
in $O((r + c + h) \log(h + 2))$ time using active row/column compression and the steady-ant walk. -/
def unitMongeMul {r h c : ℕ} (A : SubPerm r h) (B : SubPerm h c) : TimeM ℕ (SubPerm r c) :=
  if _h0 : h = 0 then
    SubPerm.empty r c
  else if _h1 : h = 1 then
    unitMongeMulOne (by subst _h1; exact A) (by subst _h1; exact B)
  else do
    let h1 := h / 2
    let spA ← splitSubPermA A h1
    let spB ← splitSubPermB B h1
    let C1c ← unitMongeMul spA.AL spB.BT
    let C2c ← unitMongeMul spA.AR spB.BB
    let C1 ← uncompressSubPerm spA.rowsL spB.colsT C1c
    let C2 ← uncompressSubPerm spA.rowsR spB.colsB C2c
    TimeM.tick (r + 1)
    let splitArr ← antRowsLoop A B h1 C1 C2 r 0 0 (Array.replicate (r + 1) 0)
    let rowMap ← combineRowsLoop C1 C2 splitArr 0 #[]
    let colMap ← invertPartialMap (r := r) rowMap
    return ⟨rowMap, colMap⟩
termination_by h
decreasing_by
  all_goals omega

private theorem unitMongeMul_time_step
    {r c h h1 rL rR cT cB k tA tB tC1c tC2c tC1 tC2 tAnt tComb tCol : ℕ}
    (hge : 2 ≤ h) (hh1 : h1 ≤ h)
    (hr : rL + rR ≤ r) (hc : cT + cB ≤ c)
    (htA : tA ≤ 2 * r + h) (htB : tB ≤ 2 * c + h)
    (htC1c : tC1c ≤ 16 * (rL + cT + h1) * k)
    (htC2c : tC2c ≤ 16 * (rR + cB + (h - h1)) * k)
    (htC1 : tC1 = 2 * r + c + rL) (htC2 : tC2 = 2 * r + c + rR)
    (htAnt : tAnt ≤ r + c) (htComb : tComb = r) (htCol : tCol = r + c) :
    tA + (tB + (tC1c + (tC2c + (tC1 + (tC2 + ((r + 1) + (tAnt + (tComb + tCol)))))))) ≤
      16 * (r + c + h) * (k + 1) := by
  have hsum_k : 16 * (rL + cT + h1) * k + 16 * (rR + cB + (h - h1)) * k ≤
      16 * (r + c + h) * k := by
    have h1' : (rL + cT + h1) + (rR + cB + (h - h1)) ≤ r + c + h := by omega
    have h2' : 16 * (rL + cT + h1) + 16 * (rR + cB + (h - h1)) ≤ 16 * (r + c + h) := by omega
    calc 16 * (rL + cT + h1) * k + 16 * (rR + cB + (h - h1)) * k
        = (16 * (rL + cT + h1) + 16 * (rR + cB + (h - h1))) * k := by rw [Nat.add_mul]
      _ ≤ 16 * (r + c + h) * k := Nat.mul_le_mul_right k h2'
  have hmul : 16 * (r + c + h) * (k + 1) = 16 * (r + c + h) * k + 16 * (r + c + h) := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **Specification of Tiskin Algorithm 8.2 (`unitMongeMul`)**: for any valid sub-permutations
`A : SubPerm r h` and `B : SubPerm h c`, `unitMongeMul A B` produces a valid `C : SubPerm r c`
with `C.dist x y = minPlusDist A B x y` in at most `16 * (r + c + h) * (Nat.clog 2 h + 1)` ticks
($O((r + c + h) \log(h + 2))$). -/
theorem unitMongeMul_spec :
    ∀ (h r c : ℕ) (A : SubPerm r h) (B : SubPerm h c),
      A.Valid → B.Valid →
      let out := unitMongeMul A B
      out.ret.Valid ∧
        (∀ x y, out.ret.dist x y = minPlusDist A B x y) ∧
        out.time ≤ 16 * (r + c + h) * (Nat.clog 2 h + 1) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro r c A B hA hB
    by_cases h0 : h = 0
    · subst h0
      have hE := SubPerm.empty_spec r c
      have hret : (unitMongeMul A B).ret = (SubPerm.empty r c).ret := by
        rw [unitMongeMul.eq_def]; simp
      have htime : (unitMongeMul A B).time = (SubPerm.empty r c).time := by
        rw [unitMongeMul.eq_def]; simp
      dsimp only; rw [hret, htime]
      refine ⟨hE.1, fun x y => ?_, by rw [hE.2.2]; nlinarith⟩
      rw [hE.2.1 x y]
      symm
      apply Nat.eq_zero_of_le_zero
      have h1 := minPlusDist_le A B x y ⟨0, by omega⟩
      simp only [SubPerm.dist_eq, distributionMatrix_zero_col, distributionMatrix_last_row] at h1
      exact h1
    · by_cases h1eq : h = 1
      · subst h1eq
        have hO := unitMongeMulOne_spec hA hB
        have hret : (unitMongeMul A B).ret = (unitMongeMulOne A B).ret := by
          rw [unitMongeMul.eq_def]; simp
        have htime : (unitMongeMul A B).time = (unitMongeMulOne A B).time := by
          rw [unitMongeMul.eq_def]; simp
        dsimp only; rw [hret, htime]
        exact ⟨hO.1, hO.2.1, by rw [hO.2.2]; nlinarith⟩
      · have hge2 : 2 ≤ h := by omega
        let h1 := h / 2
        have hh1_le : h1 ≤ h := Nat.div_le_self h 2
        have hh1_lt : h1 < h := by omega
        have hh2_lt : h - h1 < h := by omega
        set spAOut := splitSubPermA A h1
        set spA := spAOut.ret
        have hspA := splitSubPermA_spec hA h1 hh1_le
        dsimp only at hspA
        set spBOut := splitSubPermB B h1
        set spB := spBOut.ret
        have hspB := splitSubPermB_spec hB h1 hh1_le
        dsimp only at hspB
        set C1cOut := unitMongeMul spA.AL spB.BT
        have hC1c := ih h1 hh1_lt spA.rowsL.size spB.colsT.size spA.AL spB.BT hspA.1 hspB.1
        dsimp only at hC1c
        set C2cOut := unitMongeMul spA.AR spB.BB
        have hC2c := ih (h - h1) hh2_lt spA.rowsR.size spB.colsB.size spA.AR spB.BB
          hspA.2.1 hspB.2.1
        dsimp only at hC2c
        set C1Out := uncompressSubPerm spA.rowsL spB.colsT C1cOut.ret
        have hC1 := uncompressSubPerm_spec spA.rowsL spB.colsT hspA.2.2.2.1 hspB.2.2.2.1
          C1cOut.ret hC1c.1
        dsimp only at hC1
        obtain ⟨hC1_v, hC1_row, hC1_dist, hC1_t⟩ := hC1
        set C2Out := uncompressSubPerm spA.rowsR spB.colsB C2cOut.ret
        have hC2 := uncompressSubPerm_spec spA.rowsR spB.colsB hspA.2.2.2.2.1 hspB.2.2.2.2.1
          C2cOut.ret hC2c.1
        dsimp only at hC2
        obtain ⟨hC2_v, hC2_row, hC2_dist, hC2_t⟩ := hC2
        set C1 := C1Out.ret
        set C2 := C2Out.ret
        -- Define `D1` and `D2` and prove `min(D1, D2) = minPlusDist A B`!
        let D1 : Fin (r + 1) → Fin (c + 1) → ℕ := fun x y => C1.dist x y + B.dist ⟨h1, by omega⟩ y
        let D2 : Fin (r + 1) → Fin (c + 1) → ℕ := fun x y => C2.dist x y + A.dist x ⟨h1, by omega⟩
        have hD1_eq : ∀ x y, D1 x y =
            Finset.univ.inf' Finset.univ_nonempty
              (fun z : Fin (h1 + 1) =>
                A.dist x ⟨z.val, by omega⟩ + B.dist ⟨z.val, by omega⟩ y) := by
          intro x y
          dsimp only [D1]
          rw [hC1_dist x y, hC1c.2.1]
          apply le_antisymm
          · apply Finset.le_inf'; intro z _
            have h1' := minPlusDist_le spA.AL spB.BT
              ⟨rankInSorted spA.rowsL x.val, by have := rankInSorted_le spA.rowsL x.val; omega⟩
              ⟨rankInSorted spB.colsT y.val, by have := rankInSorted_le spB.colsT y.val; omega⟩ z
            have eA := hspA.2.2.2.2.2.1 x z
            have eB := hspB.2.2.2.2.2.1 z y
            dsimp only [spA, spAOut, spB, spBOut] at h1' ⊢
            omega
          · obtain ⟨z, hz⟩ := exists_minPlusDist_eq spA.AL spB.BT
              ⟨rankInSorted spA.rowsL x.val, by have := rankInSorted_le spA.rowsL x.val; omega⟩
              ⟨rankInSorted spB.colsT y.val, by have := rankInSorted_le spB.colsT y.val; omega⟩
            have hinf := Finset.inf'_le (f := fun z : Fin (h1 + 1) =>
              A.dist x ⟨z.val, by omega⟩ + B.dist ⟨z.val, by omega⟩ y) (Finset.mem_univ z)
            have eA := hspA.2.2.2.2.2.1 x z
            have eB := hspB.2.2.2.2.2.1 z y
            dsimp only [spA, spAOut, spB, spBOut] at hz ⊢
            omega
        have hD2_eq : ∀ x y, D2 x y =
            Finset.univ.inf' Finset.univ_nonempty
              (fun z : Fin (h - h1 + 1) =>
                A.dist x ⟨h1 + z.val, by omega⟩ + B.dist ⟨h1 + z.val, by omega⟩ y) := by
          intro x y
          dsimp only [D2]
          rw [hC2_dist x y, hC2c.2.1]
          apply le_antisymm
          · apply Finset.le_inf'; intro z _
            have h1' := minPlusDist_le spA.AR spB.BB
              ⟨rankInSorted spA.rowsR x.val, by have := rankInSorted_le spA.rowsR x.val; omega⟩
              ⟨rankInSorted spB.colsB y.val, by have := rankInSorted_le spB.colsB y.val; omega⟩ z
            have eA := hspA.2.2.2.2.2.2.1 x z
            have eB := hspB.2.2.2.2.2.2.1 z y
            dsimp only [spA, spAOut, spB, spBOut] at h1' ⊢
            omega
          · obtain ⟨z, hz⟩ := exists_minPlusDist_eq spA.AR spB.BB
              ⟨rankInSorted spA.rowsR x.val, by have := rankInSorted_le spA.rowsR x.val; omega⟩
              ⟨rankInSorted spB.colsB y.val, by have := rankInSorted_le spB.colsB y.val; omega⟩
            have hinf := Finset.inf'_le (f := fun z : Fin (h - h1 + 1) =>
              A.dist x ⟨h1 + z.val, by omega⟩ + B.dist ⟨h1 + z.val, by omega⟩ y) (Finset.mem_univ z)
            have eA := hspA.2.2.2.2.2.2.1 x z
            have eB := hspB.2.2.2.2.2.2.1 z y
            dsimp only [spA, spAOut, spB, spBOut] at hz ⊢
            omega
        have hmin_eq : ∀ x y, min (D1 x y) (D2 x y) = minPlusDist A B x y := by
          intro x y
          apply le_antisymm
          · apply le_minPlusDist; intro z
            by_cases hz : z.val ≤ h1
            · apply le_trans (min_le_left _ _)
              rw [hD1_eq]
              have h1' := Finset.inf'_le (f := fun z' : Fin (h1 + 1) =>
                A.dist x ⟨z'.val, by omega⟩ + B.dist ⟨z'.val, by omega⟩ y)
                (Finset.mem_univ ⟨z.val, by omega⟩)
              exact h1'
            · apply le_trans (min_le_right _ _)
              rw [hD2_eq]
              have h1' := Finset.inf'_le (f := fun z' : Fin (h - h1 + 1) =>
                A.dist x ⟨h1 + z'.val, by omega⟩ + B.dist ⟨h1 + z'.val, by omega⟩ y)
                (Finset.mem_univ ⟨z.val - h1, by omega⟩)
              have hfz : (⟨h1 + (z.val - h1), by omega⟩ : Fin (h + 1)) = z :=
                Fin.ext (by dsimp; omega)
              dsimp only at h1'
              rw [hfz] at h1'
              exact h1'
          · apply le_min
            · rw [hD1_eq]
              obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
                (fun z : Fin (h1 + 1) => A.dist x ⟨z.val, by omega⟩ + B.dist ⟨z.val, by omega⟩ y)
              rw [hz]; exact minPlusDist_le A B x y ⟨z.val, by omega⟩
            · rw [hD2_eq]
              obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
                (fun z : Fin (h - h1 + 1) =>
                  A.dist x ⟨h1 + z.val, by omega⟩ + B.dist ⟨h1 + z.val, by omega⟩ y)
              rw [hz]; exact minPlusDist_le A B x y ⟨h1 + z.val, by omega⟩
        -- Prove the 4 disjointness facts directly from `D1`/`D2`!
        have hdisj1 : ∀ x : Fin r, hasAL A h1 x = false →
            C1.rowToCol[x.val]'(hC1_v.row_size.symm ▸ x.isLt) = none := by
          intro x hno
          have hA_eq : ∀ z : Fin (h1 + 1),
              A.dist x.castSucc ⟨z.val, by omega⟩ = A.dist x.succ ⟨z.val, by omega⟩ := by
            intro z
            rw [A.dist_row_step hA x ⟨z.val, by omega⟩]
            unfold hasAL at hno
            rw [Array.getElem?_eq_getElem (hA.row_size.symm ▸ x.isLt)] at hno
            cases hrc : A.rowToCol[x.val]'(hA.row_size.symm ▸ x.isLt) with
            | none => simp
            | some z0 =>
              rw [hrc] at hno; simp only [decide_eq_false_iff_not] at hno
              have hnot : ¬ z0.val < z.val := by omega
              simp [hnot]
          have hD1_eq' : D1 x.castSucc ⟨c, by omega⟩ = D1 x.succ ⟨c, by omega⟩ := by
            rw [hD1_eq, hD1_eq]; congr 1; funext z; rw [hA_eq z]
          have hC1_eq : C1.dist x.castSucc ⟨c, by omega⟩ = C1.dist x.succ ⟨c, by omega⟩ := by
            dsimp only [D1] at hD1_eq'; omega
          have hst := C1.dist_row_step hC1_v x ⟨c, by omega⟩
          cases hcr : C1.rowToCol[x.val]'(hC1_v.row_size.symm ▸ x.isLt) with
          | none => rfl
          | some j => rw [hcr] at hst; simp [j.isLt] at hst; omega
        have hdisj2 : ∀ x : Fin r, hasAL A h1 x = true →
            C2.rowToCol[x.val]'(hC2_v.row_size.symm ▸ x.isLt) = none := by
          intro x hyes
          have hA_eq : ∀ z : Fin (h - h1 + 1),
              A.dist x.castSucc ⟨h1 + z.val, by omega⟩ =
                A.dist x.succ ⟨h1 + z.val, by omega⟩ + 1 := by
            intro z
            rw [A.dist_row_step hA x ⟨h1 + z.val, by omega⟩]
            unfold hasAL at hyes
            rw [Array.getElem?_eq_getElem (hA.row_size.symm ▸ x.isLt)] at hyes
            cases hrc : A.rowToCol[x.val]'(hA.row_size.symm ▸ x.isLt) with
            | none => rw [hrc] at hyes; simp at hyes
            | some z0 =>
              rw [hrc] at hyes; simp only [decide_eq_true_eq] at hyes
              have hlt' : z0.val < h1 + z.val := by omega
              simp [hlt']
          have hAh1 : A.dist x.castSucc ⟨h1, by omega⟩ = A.dist x.succ ⟨h1, by omega⟩ + 1 := by
            simpa using hA_eq ⟨0, by omega⟩
          have hD2_eq' : D2 x.castSucc ⟨c, by omega⟩ = D2 x.succ ⟨c, by omega⟩ + 1 := by
            rw [hD2_eq, hD2_eq]
            apply le_antisymm
            · obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
                (fun z : Fin (h - h1 + 1) =>
                  A.dist x.succ ⟨h1 + z.val, by omega⟩ +
                    B.dist ⟨h1 + z.val, by omega⟩ ⟨c, by omega⟩)
              rw [hz]
              have h1' := Finset.inf'_le (f := fun z : Fin (h - h1 + 1) =>
                A.dist x.castSucc ⟨h1 + z.val, by omega⟩ +
                  B.dist ⟨h1 + z.val, by omega⟩ ⟨c, by omega⟩) (Finset.mem_univ z)
              have := hA_eq z; omega
            · obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
                (fun z : Fin (h - h1 + 1) =>
                  A.dist x.castSucc ⟨h1 + z.val, by omega⟩ +
                    B.dist ⟨h1 + z.val, by omega⟩ ⟨c, by omega⟩)
              rw [hz]
              have h1' := Finset.inf'_le (f := fun z : Fin (h - h1 + 1) =>
                A.dist x.succ ⟨h1 + z.val, by omega⟩ + B.dist ⟨h1 + z.val, by omega⟩ ⟨c, by omega⟩)
                (Finset.mem_univ z)
              have := hA_eq z; omega
          have hC2_eq : C2.dist x.castSucc ⟨c, by omega⟩ = C2.dist x.succ ⟨c, by omega⟩ := by
            dsimp only [D2] at hD2_eq'; omega
          have hst := C2.dist_row_step hC2_v x ⟨c, by omega⟩
          cases hcr : C2.rowToCol[x.val]'(hC2_v.row_size.symm ▸ x.isLt) with
          | none => rfl
          | some j => rw [hcr] at hst; simp [j.isLt] at hst; omega
        have hdisjB1 : ∀ y : Fin c, hasBB B h1 y = true →
            C1.colToRow[y.val]'(hC1_v.col_size.symm ▸ y.isLt) = none := by
          intro y hyes
          have hB_eq : ∀ z : Fin (h1 + 1),
              B.dist ⟨z.val, by omega⟩ y.succ = B.dist ⟨z.val, by omega⟩ y.castSucc + 1 := by
            intro z
            rw [B.dist_col_step hB ⟨z.val, by omega⟩ y]
            unfold hasBB at hyes
            rw [Array.getElem?_eq_getElem (hB.col_size.symm ▸ y.isLt)] at hyes
            cases hcr : B.colToRow[y.val]'(hB.col_size.symm ▸ y.isLt) with
            | none => rw [hcr] at hyes; simp at hyes
            | some z0 =>
              rw [hcr] at hyes; simp only [decide_eq_true_eq] at hyes
              have hle' : z.val ≤ z0.val := by omega
              simp [hle']
          have hBh1 : B.dist ⟨h1, by omega⟩ y.succ = B.dist ⟨h1, by omega⟩ y.castSucc + 1 :=
            hB_eq ⟨h1, Nat.lt_succ_self h1⟩
          have hD1_eq' : D1 ⟨0, by omega⟩ y.succ = D1 ⟨0, by omega⟩ y.castSucc + 1 := by
            rw [hD1_eq, hD1_eq]
            apply le_antisymm
            · obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
                (fun z : Fin (h1 + 1) =>
                  A.dist ⟨0, by omega⟩ ⟨z.val, by omega⟩ + B.dist ⟨z.val, by omega⟩ y.castSucc)
              rw [hz]
              have h1' := Finset.inf'_le (f := fun z : Fin (h1 + 1) =>
                A.dist ⟨0, by omega⟩ ⟨z.val, by omega⟩ + B.dist ⟨z.val, by omega⟩ y.succ)
                (Finset.mem_univ z)
              have := hB_eq z; omega
            · obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
                (fun z : Fin (h1 + 1) =>
                  A.dist ⟨0, by omega⟩ ⟨z.val, by omega⟩ + B.dist ⟨z.val, by omega⟩ y.succ)
              rw [hz]
              have h1' := Finset.inf'_le (f := fun z : Fin (h1 + 1) =>
                A.dist ⟨0, by omega⟩ ⟨z.val, by omega⟩ + B.dist ⟨z.val, by omega⟩ y.castSucc)
                (Finset.mem_univ z)
              have := hB_eq z; omega
          have hC1_eq : C1.dist ⟨0, by omega⟩ y.succ = C1.dist ⟨0, by omega⟩ y.castSucc := by
            dsimp only [D1] at hD1_eq'; omega
          have hst := C1.dist_col_step hC1_v ⟨0, by omega⟩ y
          cases hcr : C1.colToRow[y.val]'(hC1_v.col_size.symm ▸ y.isLt) with
          | none => rfl
          | some i => rw [hcr] at hst; simp only [Nat.zero_le, ↓reduceIte] at hst; omega
        have hdisjB2 : ∀ y : Fin c, hasBB B h1 y = false →
            C2.colToRow[y.val]'(hC2_v.col_size.symm ▸ y.isLt) = none := by
          intro y hno
          have hB_eq : ∀ z : Fin (h - h1 + 1),
              B.dist ⟨h1 + z.val, by omega⟩ y.succ = B.dist ⟨h1 + z.val, by omega⟩ y.castSucc := by
            intro z
            rw [B.dist_col_step hB ⟨h1 + z.val, by omega⟩ y]
            unfold hasBB at hno
            rw [Array.getElem?_eq_getElem (hB.col_size.symm ▸ y.isLt)] at hno
            cases hcr : B.colToRow[y.val]'(hB.col_size.symm ▸ y.isLt) with
            | none => simp
            | some z0 =>
              rw [hcr] at hno; simp only [decide_eq_false_iff_not] at hno
              have hnot : ¬ h1 + z.val ≤ z0.val := by omega
              simp [hnot]
          have hD2_eq' : D2 ⟨0, by omega⟩ y.succ = D2 ⟨0, by omega⟩ y.castSucc := by
            rw [hD2_eq, hD2_eq]; congr 1; funext z; rw [hB_eq z]
          have hC2_eq : C2.dist ⟨0, by omega⟩ y.succ = C2.dist ⟨0, by omega⟩ y.castSucc := by
            dsimp only [D2] at hD2_eq'; omega
          have hst := C2.dist_col_step hC2_v ⟨0, by omega⟩ y
          cases hcr : C2.colToRow[y.val]'(hC2_v.col_size.symm ▸ y.isLt) with
          | none => rfl
          | some i => rw [hcr] at hst; simp only [Nat.zero_le, ↓reduceIte] at hst; omega
        -- Prove `Δ` row and column step lemmas:
        let Δ : Fin (r + 1) → Fin (c + 1) → ℤ := fun x y => (D2 x y : ℤ) - (D1 x y : ℤ)
        have hrowΔ : ∀ (x : Fin r) (y : Fin (c + 1)),
            Δ x.castSucc y - Δ x.succ y = deltaRowStep A h1 C1 C2 x y.val ∧
            (deltaRowStep A h1 C1 C2 x y.val = 0 ∨ deltaRowStep A h1 C1 C2 x y.val = 1) := by
          intro x y
          have hsA : A.dist x.castSucc ⟨h1, by omega⟩ =
              A.dist x.succ ⟨h1, by omega⟩ + if hasAL A h1 x then 1 else 0 := by
            rw [A.dist_row_step hA x ⟨h1, by omega⟩]; congr 1
            unfold hasAL
            rw [Array.getElem?_eq_getElem (hA.row_size.symm ▸ x.isLt)]
            cases A.rowToCol[x.val]'(hA.row_size.symm ▸ x.isLt) <;> simp
          have hs1 := C1.dist_row_step hC1_v x y
          have hs2 := C2.dist_row_step hC2_v x y
          have hC1_get :
              C1.rowToCol[x.val]? = some (C1.rowToCol[x.val]'(hC1_v.row_size.symm ▸ x.isLt)) :=
            Array.getElem?_eq_getElem (hC1_v.row_size.symm ▸ x.isLt)
          have hC2_get :
              C2.rowToCol[x.val]? = some (C2.rowToCol[x.val]'(hC2_v.row_size.symm ▸ x.isLt)) :=
            Array.getElem?_eq_getElem (hC2_v.row_size.symm ▸ x.isLt)
          have heq : Δ x.castSucc y - Δ x.succ y = deltaRowStep A h1 C1 C2 x y.val := by
            dsimp only [Δ, D1, D2, deltaRowStep]
            simp only [hsA, hs1, hs2, hC1_get, hC2_get]
            cases C1.rowToCol[x.val]'(hC1_v.row_size.symm ▸ x.isLt) <;>
              cases C2.rowToCol[x.val]'(hC2_v.row_size.symm ▸ x.isLt) <;>
              (dsimp only; split_ifs <;> omega)
          refine ⟨heq, ?_⟩
          unfold deltaRowStep
          rw [hC1_get, hC2_get]
          cases hal : hasAL A h1 x
          · rw [hdisj1 x hal]
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases C2.rowToCol[x.val]'(hC2_v.row_size.symm ▸ x.isLt) with
            | none => dsimp only; decide
            | some _ => dsimp only; split_ifs <;> decide
          · rw [hdisj2 x hal]
            simp only [↓reduceIte]
            cases C1.rowToCol[x.val]'(hC1_v.row_size.symm ▸ x.isLt) with
            | none => dsimp only; decide
            | some _ => dsimp only; split_ifs <;> decide
        have hcolΔ : ∀ (x : Fin (r + 1)) (y : Fin c),
            Δ x y.castSucc - Δ x y.succ = deltaColStep B h1 C1 C2 x.val y ∧
            (deltaColStep B h1 C1 C2 x.val y = 0 ∨ deltaColStep B h1 C1 C2 x.val y = 1) := by
          intro x y
          have hsB : B.dist ⟨h1, by omega⟩ y.succ =
              B.dist ⟨h1, by omega⟩ y.castSucc + if hasBB B h1 y then 1 else 0 := by
            rw [B.dist_col_step hB ⟨h1, by omega⟩ y]; congr 1
            unfold hasBB
            rw [Array.getElem?_eq_getElem (hB.col_size.symm ▸ y.isLt)]
            cases B.colToRow[y.val]'(hB.col_size.symm ▸ y.isLt) <;> simp
          have hs1 := C1.dist_col_step hC1_v x y
          have hs2 := C2.dist_col_step hC2_v x y
          have hC1_get :
              C1.colToRow[y.val]? = some (C1.colToRow[y.val]'(hC1_v.col_size.symm ▸ y.isLt)) :=
            Array.getElem?_eq_getElem (hC1_v.col_size.symm ▸ y.isLt)
          have hC2_get :
              C2.colToRow[y.val]? = some (C2.colToRow[y.val]'(hC2_v.col_size.symm ▸ y.isLt)) :=
            Array.getElem?_eq_getElem (hC2_v.col_size.symm ▸ y.isLt)
          have heq : Δ x y.castSucc - Δ x y.succ = deltaColStep B h1 C1 C2 x.val y := by
            dsimp only [Δ, D1, D2, deltaColStep]
            simp only [hsB, hs1, hs2, hC1_get, hC2_get]
            cases C1.colToRow[y.val]'(hC1_v.col_size.symm ▸ y.isLt) <;>
              cases C2.colToRow[y.val]'(hC2_v.col_size.symm ▸ y.isLt) <;>
              (dsimp only; split_ifs <;> omega)
          refine ⟨heq, ?_⟩
          unfold deltaColStep
          rw [hC1_get, hC2_get]
          cases hbb : hasBB B h1 y
          · rw [hdisjB2 y hbb]
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases C1.colToRow[y.val]'(hC1_v.col_size.symm ▸ y.isLt) with
            | none => dsimp only; decide
            | some _ => dsimp only; split_ifs <;> decide
          · rw [hdisjB1 y hbb]
            simp only [↓reduceIte]
            cases C2.colToRow[y.val]'(hC2_v.col_size.symm ▸ y.isLt) with
            | none => dsimp only; decide
            | some _ => dsimp only; split_ifs <;> decide
        -- Run steady-ant walk `antRowsLoop`:
        have hΔr0 : (0 : ℤ) = Δ ⟨r, by omega⟩ ⟨0, by omega⟩ := by
          dsimp only [Δ, D1, D2]
          simp only [SubPerm.dist_eq, distributionMatrix_zero_col, distributionMatrix_last_row,
            Nat.add_zero]
          rfl
        have hant := antRowsLoop_spec hrowΔ hcolΔ r le_rfl 0 (Nat.zero_le c) 0 hΔr0
          (fun _ hj => by omega) (fun _ => le_rfl) (Array.replicate (r + 1) 0) (by simp)
          (fun i hi hri => by
            have heq : i = r := by omega
            subst heq
            refine ⟨by simp, fun j hj => ?_⟩
            simp only [Array.getElem_replicate, Nat.not_lt_zero, false_iff, not_lt]
            dsimp only [Δ, D1, D2]
            simp only [SubPerm.dist_eq, distributionMatrix_last_row, Nat.zero_add]
            omega)
        set antOut := antRowsLoop A B h1 C1 C2 r 0 0 (Array.replicate (r + 1) 0)
        set splitArr := antOut.ret
        have hcomb := combineRowsLoop_spec C1 C2 splitArr r 0 (by omega) (Nat.zero_le r) #[] rfl
          (fun _ hx => by omega)
        set combOut := combineRowsLoop C1 C2 splitArr 0 #[]
        set rowMap := combOut.ret
        -- Cross-difference identity for `D := min(D1, D2)` and `rowMap`:
        have hcd1 : ∀ (x : Fin r) (y : Fin c),
            D1 x.castSucc y.succ + D1 x.succ y.castSucc =
              D1 x.castSucc y.castSucc + D1 x.succ y.succ + C1.mat x y := by
          intro x y
          have h1' := distributionMatrix_unit_crossDiff C1.mat x y
          dsimp only [D1]; simp only [SubPerm.dist_eq]; omega
        have hcd2 : ∀ (x : Fin r) (y : Fin c),
            D2 x.castSucc y.succ + D2 x.succ y.castSucc =
              D2 x.castSucc y.castSucc + D2 x.succ y.succ + C2.mat x y := by
          intro x y
          have h1' := distributionMatrix_unit_crossDiff C2.mat x y
          dsimp only [D2]; simp only [SubPerm.dist_eq]; omega
        let M : Fin r → Fin c → ℕ :=
          fun x y => if rowMap[x.val]'(hcomb.1.symm ▸ x.isLt) = some y then 1 else 0
        have hM_cd : ∀ (x : Fin r) (y : Fin c),
            minPlusDist A B x.castSucc y.succ + minPlusDist A B x.succ y.castSucc =
              minPlusDist A B x.castSucc y.castSucc + minPlusDist A B x.succ y.succ + M x y := by
          intro x y
          have hrm_x : rowMap[x.val]'(hcomb.1.symm ▸ x.isLt) = combineRowEntry C1 C2 splitArr x :=
            hcomb.2.1 x
          simp only [← hmin_eq, M, hrm_x]
          exact combineRowEntry_crossDiff hC1_v hC2_v hdisj1 hdisj2 hcd1 hcd2 hrowΔ
            (fun x' y' => by have := hcolΔ x' y'; rw [this.1]; exact this.2)
            hant.1 hant.2.1 x y
        -- Prove `rowMap` is injective on `some` via column telescoping (`col_sum_eq_of_crossDiff`)!
        have hinj : ∀ (i₁ i₂ : Fin r) (y : Fin c),
            rowMap[i₁.val]'(hcomb.1.symm ▸ i₁.isLt) = some y →
            rowMap[i₂.val]'(hcomb.1.symm ▸ i₂.isLt) = some y → i₁ = i₂ := by
          intro i₁ i₂ y h1' h2'
          have hcsum := col_sum_eq_of_crossDiff M (minPlusDist A B)
            (minPlusDist_last_row A B) hM_cd y
          have hD_step : minPlusDist A B ⟨0, by omega⟩ y.succ ≤
              minPlusDist A B ⟨0, by omega⟩ y.castSucc + 1 := by
            obtain ⟨z, hz⟩ := exists_minPlusDist_eq A B ⟨0, by omega⟩ y.castSucc
            rw [hz]
            have hle' := minPlusDist_le A B ⟨0, by omega⟩ y.succ z
            have hBs := B.dist_col_step hB z y
            cases hcB : B.colToRow[y.val]'(hB.col_size.symm ▸ y.isLt) with
            | none => rw [hcB] at hBs; dsimp only at hBs; omega
            | some i => rw [hcB] at hBs; dsimp only at hBs; split_ifs at hBs <;> omega
          have hsum_le1 : ∑ x : Fin r, M x y ≤ 1 := by omega
          by_contra hne
          have h2le : M i₁ y + M i₂ y ≤ ∑ x : Fin r, M x y := by
            have hsub : ({i₁, i₂} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
            have h1'' := Finset.sum_le_sum_of_subset (f := fun x => M x y) hsub
            rw [Finset.sum_pair hne] at h1''
            exact h1''
          have hm1 : M i₁ y = 1 := by simp [M, h1']
          have hm2 : M i₂ y = 1 := by simp [M, h2']
          omega
        have hinv := invertPartialMap_spec rowMap hcomb.1 hinj
        set colOut := invertPartialMap (r := r) rowMap
        obtain ⟨hcol_sz, hcol_iff, hcol_t⟩ := hinv
        let res : SubPerm r c := ⟨rowMap, colOut.ret⟩
        have hres_v : res.Valid := ⟨hcomb.1, hcol_sz, fun i j => (hcol_iff j i).symm⟩
        have hret : (unitMongeMul A B).ret = res := by
          rw [unitMongeMul.eq_def]
          simp only [h0, h1eq, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure, spAOut, spA,
            spBOut, spB, C1cOut, C2cOut, C1Out, C2Out, C1, C2, antOut, splitArr, combOut, rowMap,
            colOut, res, h1]
        have htime : (unitMongeMul A B).time =
            spAOut.time + (spBOut.time + (C1cOut.time + (C2cOut.time +
              (C1Out.time + (C2Out.time +
                ((r + 1) + (antOut.time + (combOut.time + colOut.time)))))))) := by
          rw [unitMongeMul.eq_def]
          simp only [h0, h1eq, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
            spAOut, spA, spBOut, spB, C1cOut, C2cOut, C1Out, C2Out, C1, C2, antOut, splitArr,
            combOut, rowMap, colOut, Nat.add_zero, h1]
        dsimp only; rw [hret, htime]
        refine ⟨hres_v, fun x y => ?_, ?_⟩
        · have hmat_eq : res.mat = M := by
            funext i j; rw [res.mat_eq_row hres_v]
          rw [SubPerm.dist_eq, hmat_eq]
          exact distributionMatrix_eq_of_crossDiff M (minPlusDist A B)
            (minPlusDist_last_row A B) (minPlusDist_zero_col A B) hM_cd x y
        · -- Time bound: `≤ 16 * (r + c + h) * (Nat.clog 2 h + 1)`!
          have hclog1 : Nat.clog 2 h1 + 1 ≤ Nat.clog 2 h := by
            have hceil : Nat.clog 2 h = Nat.clog 2 ((h + 1) / 2) + 1 :=
              Nat.clog_of_one_lt (by omega) (by omega)
            have hmono : Nat.clog 2 h1 ≤ Nat.clog 2 ((h + 1) / 2) :=
              Nat.clog_mono_right 2 (by omega)
            omega
          have hclog2 : Nat.clog 2 (h - h1) + 1 ≤ Nat.clog 2 h := by
            have hceil : Nat.clog 2 h = Nat.clog 2 ((h + 1) / 2) + 1 :=
              Nat.clog_of_one_lt (by omega) (by omega)
            have heq : h - h1 = (h + 1) / 2 := by omega
            rw [heq]; omega
          have htA : spAOut.time ≤ 2 * r + h := hspA.2.2.2.2.2.2.2
          have htB : spBOut.time ≤ 2 * c + h := hspB.2.2.2.2.2.2.2
          have htC1c : C1cOut.time ≤
              16 * (spA.rowsL.size + spB.colsT.size + h1) * Nat.clog 2 h := by
            exact le_trans hC1c.2.2 (Nat.mul_le_mul_left _ hclog1)
          have htC2c : C2cOut.time ≤
              16 * (spA.rowsR.size + spB.colsB.size + (h - h1)) * Nat.clog 2 h := by
            exact le_trans hC2c.2.2 (Nat.mul_le_mul_left _ hclog2)
          have htAnt : antOut.time ≤ r + c := by simpa using hant.2.2
          have htComb : combOut.time = r := hcomb.2.2
          have hr_sum : spA.rowsL.size + spA.rowsR.size ≤ r := hspA.2.2.1
          have hc_sum : spB.colsT.size + spB.colsB.size ≤ c := hspB.2.2.1
          exact unitMongeMul_time_step hge2 hh1_le hr_sum hc_sum htA htB htC1c htC2c
            hC1_t hC2_t htAnt htComb hcol_t

end UnitMongeAlgorithm

end Papers.arxiv_1810_07422
