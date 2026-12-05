module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.WordRAM.Primitives
public import Papers.arxiv_1810_02099.WordRAM.DC3Up

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM LCP Cartesian Tree Construction

Constructs the min-Cartesian tree of an array `w[0..m)` (typically `LCP[1..n-1]`) in a single
monotone-stack pass of at most `2 * m` iterations (`≤ 10 * m` memory ops, zero local control work).
Every internal node `k < m` represents the interval `[lcpTreeL w k, lcpTreeR w m k]` of gaps
(corresponding to leaf interval `[lcpTreeL w k, lcpTreeR w m k + 1]`), with `left[k]` and
`right[k]` recording internal children (`m` denoting a leaf) and `popOrder[0..m)` giving a
complete postorder permutation of `0..m-1`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Pure Cartesian-tree interval endpoints and LCA lemmas -/

private def lcpTreeLGo (w : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => if w k < w l then lcpTreeLGo w k l else l + 1

/-- Left endpoint of the Cartesian-tree interval of `k` for weight function `w`: the smallest
`l ≤ k` such that `w k < w j` for all `j ∈ [l, k)`. -/
def lcpTreeL (w : ℕ → ℕ) (k : ℕ) : ℕ :=
  lcpTreeLGo w k k

private def lcpTreeRGo (w : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if w k ≤ w (r + 1) then lcpTreeRGo w k fuel (r + 1) else r

/-- Right endpoint of the Cartesian-tree interval of `k` in `[0, m)` for weight function `w`: the
largest `r ∈ [k, m)` such that `w k ≤ w j` for all `j ∈ (k, r]`. -/
def lcpTreeR (w : ℕ → ℕ) (m k : ℕ) : ℕ :=
  lcpTreeRGo w k (m - 1 - k) k

private theorem lcpTreeLGo_spec (w : ℕ → ℕ) (k l : ℕ) :
    lcpTreeLGo w k l ≤ l ∧
    (∀ j, lcpTreeLGo w k l ≤ j → j < l → w k < w j) ∧
    (0 < lcpTreeLGo w k l → w (lcpTreeLGo w k l - 1) ≤ w k) := by
  induction l with
  | zero =>
    exact ⟨le_rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩
  | succ l ih =>
    unfold lcpTreeLGo
    split_ifs with hlt
    · refine ⟨by omega, fun j hj1 hj2 => ?_, ih.2.2⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj2) with rfl | hjlt
      · exact hlt
      · exact ih.2.1 j hj1 hjlt
    · exact ⟨le_rfl, fun _ h1 h2 => by omega, fun _ => by simp only [Nat.add_sub_cancel]; omega⟩

/-- `lcpTreeL w k ≤ k`. -/
theorem lcpTreeL_le (w : ℕ → ℕ) (k : ℕ) : lcpTreeL w k ≤ k :=
  (lcpTreeLGo_spec w k k).1

/-- Every index strictly left of `k` inside `[lcpTreeL w k, k)` has strictly larger weight. -/
theorem lcpTreeL_spec_lt {w : ℕ → ℕ} {k j : ℕ} (h1 : lcpTreeL w k ≤ j) (h2 : j < k) :
    w k < w j :=
  (lcpTreeLGo_spec w k k).2.1 j h1 h2

/-- If `lcpTreeL w k > 0`, the element immediately to its left has weight `≤ w k`. -/
theorem lcpTreeL_spec_pred {w : ℕ → ℕ} {k : ℕ} (hpos : 0 < lcpTreeL w k) :
    w (lcpTreeL w k - 1) ≤ w k :=
  (lcpTreeLGo_spec w k k).2.2 hpos

/-- Uniqueness characterization of `lcpTreeL`. -/
theorem lcpTreeL_eq_of_bounds {w : ℕ → ℕ} {k l : ℕ} (hlk : l ≤ k)
    (hlt : ∀ j, l ≤ j → j < k → w k < w j) (hpred : 0 < l → w (l - 1) ≤ w k) :
    lcpTreeL w k = l := by
  apply le_antisymm
  · by_contra hgt
    have hpos : 0 < lcpTreeL w k := by omega
    have h1 := lcpTreeL_spec_pred hpos
    have h2 := hlt (lcpTreeL w k - 1) (by omega) (by have := lcpTreeL_le w k; omega)
    omega
  · by_contra hlt'
    have hpos : 0 < l := by omega
    have h1 := hpred hpos
    have h2 := lcpTreeL_spec_lt (w := w) (k := k) (j := l - 1) (by omega) (by omega)
    omega

private theorem lcpTreeRGo_spec (w : ℕ → ℕ) (k fuel r : ℕ) :
    r ≤ lcpTreeRGo w k fuel r ∧ lcpTreeRGo w k fuel r ≤ r + fuel ∧
    (∀ j, r < j → j ≤ lcpTreeRGo w k fuel r → w k ≤ w j) ∧
    (lcpTreeRGo w k fuel r < r + fuel → w (lcpTreeRGo w k fuel r + 1) < w k) := by
  induction fuel generalizing r with
  | zero =>
    simp only [lcpTreeRGo]
    exact ⟨le_rfl, le_rfl, fun _ h1 h2 => by omega, fun h => by omega⟩
  | succ fuel ih =>
    unfold lcpTreeRGo
    split_ifs with hle
    · obtain ⟨h1, h2, h3, h4⟩ := ih (r + 1)
      refine ⟨by omega, by omega, fun j hj1 hj2 => ?_, fun hlt => h4 (by omega)⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj1) with rfl | hjgt
      · exact hle
      · exact h3 j hjgt hj2
    · exact ⟨le_rfl, by omega, fun _ h1 h2 => by omega, fun _ => by omega⟩

/-- `k ≤ lcpTreeR w m k`. -/
theorem le_lcpTreeR (w : ℕ → ℕ) (m k : ℕ) : k ≤ lcpTreeR w m k :=
  (lcpTreeRGo_spec w k (m - 1 - k) k).1

/-- For `k < m`, `lcpTreeR w m k < m`. -/
theorem lcpTreeR_lt {w : ℕ → ℕ} {m k : ℕ} (hk : k < m) : lcpTreeR w m k < m := by
  unfold lcpTreeR
  have := (lcpTreeRGo_spec w k (m - 1 - k) k).2.1
  omega

/-- Every index strictly to the right of `k` inside `(k, lcpTreeR w m k]` has weight `≥ w k`. -/
theorem lcpTreeR_spec_le {w : ℕ → ℕ} {m k j : ℕ} (h1 : k < j) (h2 : j ≤ lcpTreeR w m k) :
    w k ≤ w j :=
  (lcpTreeRGo_spec w k (m - 1 - k) k).2.2.1 j h1 h2

/-- If `lcpTreeR w m k + 1 < m`, the element immediately to its right has weight `< w k`. -/
theorem lcpTreeR_spec_succ {w : ℕ → ℕ} {m k : ℕ} (hk : k < m) (hsucc : lcpTreeR w m k + 1 < m) :
    w (lcpTreeR w m k + 1) < w k := by
  unfold lcpTreeR at hsucc ⊢
  exact (lcpTreeRGo_spec w k (m - 1 - k) k).2.2.2 (by omega)

/-- Uniqueness characterization of `lcpTreeR`. -/
theorem lcpTreeR_eq_of_bounds {w : ℕ → ℕ} {m k r : ℕ} (hkr : k ≤ r) (hrm : r < m)
    (hle : ∀ j, k < j → j ≤ r → w k ≤ w j) (hsucc : r + 1 < m → w (r + 1) < w k) :
    lcpTreeR w m k = r := by
  apply le_antisymm
  · by_contra hgt
    have h1 := hsucc (by have := lcpTreeR_lt (w := w) (by omega : k < m); omega)
    have h2 := lcpTreeR_spec_le (w := w) (m := m) (k := k) (j := r + 1) (by omega) (by omega)
    omega
  · by_contra hlt
    have h1 := lcpTreeR_spec_succ (w := w) (m := m) (k := k) (by omega) (by omega)
    have h2 := hle (lcpTreeR w m k + 1) (by have := le_lcpTreeR w m k; omega) (by omega)
    omega

/-- `w k` minimizes `w` on its entire Cartesian-tree interval `[lcpTreeL w k, lcpTreeR w m k]`. -/
theorem lcpTree_min_on_interval {w : ℕ → ℕ} {m k j : ℕ}
    (h1 : lcpTreeL w k ≤ j) (h2 : j ≤ lcpTreeR w m k) : w k ≤ w j := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact le_of_lt (lcpTreeL_spec_lt h1 hlt)
  · exact le_rfl
  · exact lcpTreeR_spec_le hgt h2

private def argminRange (w : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | d + 1 =>
    let k := argminRange w a d
    if w (a + d) < w k then a + d else k

private theorem argminRange_spec (w : ℕ → ℕ) (a : ℕ) :
    ∀ len, 1 ≤ len →
      a ≤ argminRange w a len ∧ argminRange w a len < a + len ∧
      (∀ j, a ≤ j → j < argminRange w a len → w (argminRange w a len) < w j) ∧
      (∀ j, a ≤ j → j < a + len → w (argminRange w a len) ≤ w j) := by
  intro len
  induction len with
  | zero => intro h; omega
  | succ d ih =>
    intro _
    cases d with
    | zero =>
      simp only [argminRange, Nat.add_zero, lt_self_iff_false, ↓reduceIte]
      exact ⟨le_rfl, by omega, fun _ h1 h2 => by omega, fun j h1 h2 => by
        have : j = a := by omega
        subst this; exact le_rfl⟩
    | succ d' =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      unfold argminRange
      dsimp only
      split_ifs with hlt
      · refine ⟨by omega, by omega, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_⟩
        · exact lt_of_lt_of_le hlt (h4 j hj1 hj2)
        · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj2) with rfl | hjlt
          · exact le_rfl
          · exact le_of_lt (lt_of_lt_of_le hlt (h4 j hj1 hjlt))
      · refine ⟨h1, by omega, h3, fun j hj1 hj2 => ?_⟩
        by_cases hjeq : j = a + (d' + 1)
        · rw [hjeq]; omega
        · exact h4 j hj1 (by omega)

/-- Exact LCA existence in the Cartesian tree: for any two leaf positions `a < b ≤ m`, there is a
node `k ∈ [a, b)` minimizing `w` on `[a, b)` whose interval `[lcpTreeL w k, lcpTreeR w m k]`
contains `[a, b - 1]`. -/
theorem lcpTree_exists_lca {w : ℕ → ℕ} {m a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    ∃ k < m, lcpTreeL w k ≤ a ∧ a ≤ k ∧ k < b ∧ b - 1 ≤ lcpTreeR w m k ∧
      ∀ j, a ≤ j → j < b → w k ≤ w j := by
  obtain ⟨h1, h2, h3, h4⟩ := argminRange_spec w a (b - a) (by omega)
  set k := argminRange w a (b - a)
  refine ⟨k, by omega, ?_, h1, by omega, ?_, fun j hj1 hj2 => h4 j hj1 (by omega)⟩
  · by_contra hgt
    have hpos : 0 < lcpTreeL w k := by omega
    have hp := lcpTreeL_spec_pred (w := w) hpos
    have hl := h3 (lcpTreeL w k - 1) (by omega) (by have := lcpTreeL_le w k; omega)
    omega
  · by_contra hlt
    have hs := lcpTreeR_spec_succ (w := w) (m := m) (k := k) (by omega) (by omega)
    have hr := h4 (lcpTreeR w m k + 1) (by have := le_lcpTreeR w m k; omega) (by omega)
    omega

private def lcpTreeLGe (w : ℕ → ℕ) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => if d ≤ w l then lcpTreeLGe w d l else l + 1

private theorem lcpTreeLGe_spec (w : ℕ → ℕ) (d l : ℕ) :
    lcpTreeLGe w d l ≤ l ∧
    (∀ j, lcpTreeLGe w d l ≤ j → j < l → d ≤ w j) ∧
    (0 < lcpTreeLGe w d l → w (lcpTreeLGe w d l - 1) < d) := by
  induction l with
  | zero =>
    exact ⟨le_rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩
  | succ l ih =>
    unfold lcpTreeLGe
    split_ifs with hle
    · refine ⟨by omega, fun j hj1 hj2 => ?_, ih.2.2⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj2) with rfl | hjlt
      · exact hle
      · exact ih.2.1 j hj1 hjlt
    · exact ⟨le_rfl, fun _ h1 h2 => by omega, fun _ => by simp only [Nat.add_sub_cancel]; omega⟩

/-- Exact top-of-equal-depth-block LCA existence (true suffix-tree node): for any `a < b ≤ m`,
there is a Cartesian-tree node `u < m` whose weight equals `min_{j ∈ [a, b)} w j`, whose leaf
interval contains both `a` and `b`, and whose boundary neighbors strictly drop below `w u`. -/
theorem lcpTree_exists_top_lca {w : ℕ → ℕ} {m a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    ∃ u < m,
      lcpTreeL w u ≤ a ∧ b - 1 ≤ lcpTreeR w m u ∧
      (∀ j, a ≤ j → j < b → w u ≤ w j) ∧
      (∃ j, a ≤ j ∧ j < b ∧ w j = w u) ∧
      (0 < lcpTreeL w u → w (lcpTreeL w u - 1) < w u) ∧
      (lcpTreeR w m u + 1 < m → w (lcpTreeR w m u + 1) < w u) := by
  obtain ⟨hk1, hk2, _, hk4⟩ := argminRange_spec w a (b - a) (by omega)
  set k := argminRange w a (b - a)
  set d := w k
  obtain ⟨hl0_le, hl0_ge, hl0_pred⟩ := lcpTreeLGe_spec w d k
  set l0 := lcpTreeLGe w d k
  have hl0_le_a : l0 ≤ a := by
    by_contra hgt
    have h1 := hl0_pred (by omega)
    have h2 := hk4 (l0 - 1) (by omega) (by omega)
    omega
  obtain ⟨hu1, hu2, hu3, hu4⟩ := argminRange_spec w l0 (k + 1 - l0) (by omega)
  set u := argminRange w l0 (k + 1 - l0)
  have hwu_eq : w u = d := by
    apply le_antisymm
    · exact hu4 k (by omega) (by omega)
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : u < k + 1)) with heq | hlt
      · rw [heq]
      · exact hl0_ge u hu1 hlt
  have hLu : lcpTreeL w u = l0 :=
    lcpTreeL_eq_of_bounds hu1 (fun j hj1 hj2 => hu3 j hj1 hj2)
      (fun hpos => le_of_lt (hwu_eq ▸ hl0_pred hpos))
  have hRu_ge : b - 1 ≤ lcpTreeR w m u := by
    by_contra hlt
    have hs := lcpTreeR_spec_succ (w := w) (m := m) (k := u) (by omega) (by omega)
    have hr := le_lcpTreeR w m u
    by_cases hle_k : lcpTreeR w m u + 1 ≤ k
    · rcases eq_or_lt_of_le hle_k with heq | hlt_k
      · rw [heq] at hs; omega
      · have := hl0_ge (lcpTreeR w m u + 1) (by omega) hlt_k; omega
    · have := hk4 (lcpTreeR w m u + 1) (by omega) (by omega); omega
  refine ⟨u, by omega, by rw [hLu]; exact hl0_le_a, hRu_ge,
    fun j hj1 hj2 => by rw [hwu_eq]; exact hk4 j hj1 (by omega),
    ⟨k, hk1, by omega, hwu_eq.symm⟩,
    fun hpos => by rw [hLu] at hpos ⊢; rw [hwu_eq]; exact hl0_pred hpos,
    fun hs => lcpTreeR_spec_succ (by omega) hs⟩

/-! ## Word-RAM `lcpTreeProg` arguments, validity, and implementation -/

/-- Memory layout arguments for `lcpTreeProg`. -/
@[ext] structure LCPTreeArgs where
  /-- Base address of weight array `w[0..m)`. -/
  wBase : ℕ
  /-- Number of internal nodes `m` (`0` permitted). -/
  m : ℕ
  /-- Base address of output `left[0..m)` (`m` = leaf `k`, `< m` = internal left child). -/
  leftBase : ℕ
  /-- Base address of output `right[0..m)` (`m` = leaf `k + 1`, `< m` = internal right child). -/
  rightBase : ℕ
  /-- Base address of output `popOrder[0..m)` (postorder permutation of `0..m-1`). -/
  popBase : ℕ
  /-- Base address of scratch stack `stk[0..m)`. -/
  stkBase : ℕ

/-- Tuple encoding of `LCPTreeArgs` for `WordEncoding`. -/
@[expose] def LCPTreeArgs.equiv : LCPTreeArgs ≃ ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun a := (a.wBase, a.m, a.leftBase, a.rightBase, a.popBase, a.stkBase)
  invFun := fun (wBase, m, leftBase, rightBase, popBase, stkBase) =>
    ⟨wBase, m, leftBase, rightBase, popBase, stkBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding LCPTreeArgs := .ofEquiv LCPTreeArgs.equiv

/-- Pairwise disjointness precondition for `lcpTreeProg`. -/
structure LCPTreeValid (a : LCPTreeArgs) : Prop where
  w_left : Disj a.wBase a.m a.leftBase a.m
  w_right : Disj a.wBase a.m a.rightBase a.m
  w_pop : Disj a.wBase a.m a.popBase a.m
  w_stk : Disj a.wBase a.m a.stkBase a.m
  left_right : Disj a.leftBase a.m a.rightBase a.m
  left_pop : Disj a.leftBase a.m a.popBase a.m
  left_stk : Disj a.leftBase a.m a.stkBase a.m
  right_pop : Disj a.rightBase a.m a.popBase a.m
  right_stk : Disj a.rightBase a.m a.stkBase a.m
  pop_stk : Disj a.popBase a.m a.stkBase a.m

private def lcpTreeStep (p : LCPTreeArgs × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let a := p.1
  let i := p.2.1.1
  let top := p.2.1.2
  let popCnt := p.2.2.1
  let last := p.2.2.2
  if i < a.m then
    if 0 < top then
      let t ← Memory.read (a.stkBase + (top - 1))
      let wt ← Memory.read (a.wBase + t)
      let wi ← Memory.read (a.wBase + i)
      if wi < wt then
        Memory.write (a.rightBase + t) last
        Memory.write (a.popBase + popCnt) t
        pure ((i, top - 1), (popCnt + 1, t))
      else
        Memory.write (a.leftBase + i) last
        Memory.write (a.stkBase + top) i
        pure ((i + 1, top + 1), (popCnt, a.m))
    else
      Memory.write (a.leftBase + i) last
      Memory.write (a.stkBase + top) i
      pure ((i + 1, top + 1), (popCnt, a.m))
  else
    let t ← Memory.read (a.stkBase + (top - 1))
    Memory.write (a.rightBase + t) last
    Memory.write (a.popBase + popCnt) t
    pure ((i, top - 1), (popCnt + 1, t))

/-- Single-loop monotone-stack LCP Cartesian tree builder; returns the root (`a.m` if `a.m = 0`). -/
def lcpTreeProg (a : LCPTreeArgs) : Memory.Prog ℕ := do
  let st ← boundedWhile (fun (x : LCPTreeArgs) (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 < x.m)
    lcpTreeStep a (2 * a.m) ((0, 0), (0, a.m))
  pure st.2.2

private theorem lcpTreeStep_realizes :
    Realizes .exact lcpTreeStep
      (WordEncoding.encode (α := LCPTreeArgs × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w p s =>
        let a := p.1; let i := p.2.1.1; let top := p.2.1.2
        let popCnt := p.2.2.1; let last := p.2.2.2
        popCnt < a.m ∧ i ≤ a.m ∧ top + popCnt = i ∧ last ≤ a.m ∧
        (0 < top → s.mem (a.stkBase + (top - 1)) < a.m) ∧
        Fits w (a.wBase + a.m) ∧ Fits w (a.leftBase + a.m) ∧ Fits w (a.rightBase + a.m) ∧
        Fits w (a.popBase + a.m) ∧ Fits w (a.stkBase + a.m))
      (fun _ _ => 0) := by
  unfold lcpTreeStep
  realize
  all_goals
    obtain ⟨hpop, hi, hsum, hlast, htop, hfw, hfl, hfr, hfp, hfs⟩ := h
    first
      | exact hfw.of_le (by have := htop (by omega); omega)
      | exact hfl.of_le (by omega)
      | exact hfr.of_le (by have := htop (by omega); omega)
      | exact hfp.of_le (by omega)
      | exact hfs.of_le (by omega)
      | omega

/-! ## Loop invariant and functional specification of `lcpTreeProg` -/

private def LCPTreeInv (a : LCPTreeArgs) (s0 : Memory.State)
    (st : (ℕ × ℕ) × (ℕ × ℕ)) (u : Memory.State) : Prop :=
  let w := fun k => s0.mem (a.wBase + k)
  let i := st.1.1; let top := st.1.2; let popCnt := st.2.1; let last := st.2.2
  i ≤ a.m ∧ top + popCnt = i ∧ (last = a.m ∨ last < i) ∧
  (∀ j < top, u.mem (a.stkBase + j) < i) ∧
  (∀ j, j + 1 < top →
    u.mem (a.stkBase + j) < u.mem (a.stkBase + (j + 1)) ∧
    w (u.mem (a.stkBase + j)) ≤ w (u.mem (a.stkBase + (j + 1)))) ∧
  (∀ j < top, lcpTreeL w (u.mem (a.stkBase + j)) =
    if j = 0 then 0 else u.mem (a.stkBase + (j - 1)) + 1) ∧
  (last = a.m → (if top = 0 then 0 else u.mem (a.stkBase + (top - 1)) + 1) = i) ∧
  (last < a.m →
    (∃ p < popCnt, u.mem (a.popBase + p) = last) ∧
    lcpTreeL w last = (if top = 0 then 0 else u.mem (a.stkBase + (top - 1)) + 1) ∧
    lcpTreeR w a.m last + 1 = i ∧
    (0 < top → w (u.mem (a.stkBase + (top - 1))) ≤ w last) ∧
    (i < a.m → w i < w last)) ∧
  (∀ p < popCnt, u.mem (a.popBase + p) < i) ∧
  (∀ p₁ < popCnt, ∀ p₂ < popCnt,
    u.mem (a.popBase + p₁) = u.mem (a.popBase + p₂) → p₁ = p₂) ∧
  (∀ p < popCnt, ∀ j < top, u.mem (a.popBase + p) ≠ u.mem (a.stkBase + j)) ∧
  (∀ k < i,
    u.mem (a.leftBase + k) ≤ a.m ∧
    (u.mem (a.leftBase + k) = a.m → lcpTreeL w k = k) ∧
    (u.mem (a.leftBase + k) < a.m →
      (∃ p < popCnt, u.mem (a.popBase + p) = u.mem (a.leftBase + k) ∧
        ∀ q < popCnt, u.mem (a.popBase + q) = k → p < q) ∧
      lcpTreeL w k = lcpTreeL w (u.mem (a.leftBase + k)) ∧
      lcpTreeR w a.m (u.mem (a.leftBase + k)) + 1 = k)) ∧
  (∀ p < popCnt,
    let k := u.mem (a.popBase + p)
    u.mem (a.rightBase + k) ≤ a.m ∧
    (u.mem (a.rightBase + k) = a.m → lcpTreeR w a.m k = k) ∧
    (u.mem (a.rightBase + k) < a.m →
      (∃ q < p, u.mem (a.popBase + q) = u.mem (a.rightBase + k)) ∧
      lcpTreeL w (u.mem (a.rightBase + k)) = k + 1 ∧
      lcpTreeR w a.m k = lcpTreeR w a.m (u.mem (a.rightBase + k)))) ∧
  (∀ addr,
    (addr < a.leftBase ∨ a.leftBase + a.m ≤ addr) →
    (addr < a.rightBase ∨ a.rightBase + a.m ≤ addr) →
    (addr < a.popBase ∨ a.popBase + a.m ≤ addr) →
    (addr < a.stkBase ∨ a.stkBase + a.m ≤ addr) →
    u.mem addr = s0.mem addr) ∧
  u.frontier = s0.frontier

private theorem lcpTreeInv_init (a : LCPTreeArgs) (s0 : Memory.State) :
    LCPTreeInv a s0 ((0, 0), (0, a.m)) s0 := by
  refine ⟨Nat.zero_le _, rfl, Or.inl rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl, rfl⟩

private theorem lcpTree_pop_pres {a : LCPTreeArgs} {s0 u : Memory.State}
    {i top popCnt last : ℕ} (hv : LCPTreeValid a)
    (hi : LCPTreeInv a s0 ((i, top), (popCnt, last)) u)
    (htop_pos : 0 < top)
    (hstop : i < a.m → s0.mem (a.wBase + i) < s0.mem (a.wBase + u.mem (a.stkBase + (top - 1)))) :
    let t := u.mem (a.stkBase + (top - 1))
    let u' : Memory.State :=
      ⟨Function.update (Function.update u.mem (a.rightBase + t) last) (a.popBase + popCnt) t,
        u.frontier⟩
    LCPTreeInv a s0 ((i, top - 1), (popCnt + 1, t)) u' := by
  dsimp only [LCPTreeInv] at hi ⊢
  set w : ℕ → ℕ := fun k => s0.mem (a.wBase + k)
  obtain ⟨hi_le, hsum, hlast_bd, hstk_lt, hstk_mono, hstk_L, hlast_m, hlast_lt,
    hpop_lt, hpop_inj, hpop_disj, hleft, hright, hpres, hfr⟩ := hi
  set t := u.mem (a.stkBase + (top - 1))
  have ht_lt_i : t < i := hstk_lt (top - 1) (by omega)
  have ht_lt_m : t < a.m := by omega
  have hpop_lt_m : popCnt < a.m := by omega
  let u' : Memory.State :=
    ⟨Function.update (Function.update u.mem (a.rightBase + t) last) (a.popBase + popCnt) t,
      u.frontier⟩
  have hrp := hv.right_pop; have hrs := hv.right_stk; have hlr := hv.left_right
  have hlp := hv.left_pop; have hps := hv.pop_stk
  have hu'_stk : ∀ j < a.m, u'.mem (a.stkBase + j) = u.mem (a.stkBase + j) := fun j hj => by
    dsimp only [u']
    rw [Function.update_of_ne (by rcases hps with h | h <;> omega),
      Function.update_of_ne (by rcases hrs with h | h <;> omega)]
  have hu'_left : ∀ k < a.m, u'.mem (a.leftBase + k) = u.mem (a.leftBase + k) := fun k hk => by
    dsimp only [u']
    rw [Function.update_of_ne (by rcases hlp with h | h <;> omega),
      Function.update_of_ne (by rcases hlr with h | h <;> omega)]
  have hu'_pop_old : ∀ p < popCnt, u'.mem (a.popBase + p) = u.mem (a.popBase + p) := fun p hp => by
    dsimp only [u']
    rw [Function.update_of_ne (by omega),
      Function.update_of_ne (by rcases hrp with h | h <;> omega)]
  have hu'_pop_new : u'.mem (a.popBase + popCnt) = t := by
    dsimp only [u']; rw [Function.update_self]
  have hu'_right_new : u'.mem (a.rightBase + t) = last := by
    dsimp only [u']
    rw [Function.update_of_ne (by rcases hrp with h | h <;> omega), Function.update_self]
  have hu'_right_old : ∀ k < a.m, k ≠ t → u'.mem (a.rightBase + k) = u.mem (a.rightBase + k) :=
    fun k hk hne => by
      dsimp only [u']
      rw [Function.update_of_ne (by rcases hrp with h | h <;> omega),
        Function.update_of_ne (by omega)]
  -- Prove `lcpTreeR w a.m t + 1 = i`
  have hRt : lcpTreeR w a.m t + 1 = i := by
    rcases hlast_bd with rfl | hlast_i
    · have ht1 : t + 1 = i := by
        have h := hlast_m rfl
        rw [ite_eq_right (by omega : top ≠ 0)] at h
        exact h
      have hRt_eq : lcpTreeR w a.m t = t :=
        lcpTreeR_eq_of_bounds le_rfl ht_lt_m (fun _ h1 h2 => by omega)
          (fun hsucc => by rw [ht1] at hsucc ⊢; exact hstop hsucc)
      omega
    · obtain ⟨_, hL_last, hR_last, hwt_le, _⟩ := hlast_lt (by omega)
      rw [ite_eq_right (by omega : top ≠ 0)] at hL_last
      have hwt_le' : w t ≤ w last := hwt_le htop_pos
      have hRt_eq : lcpTreeR w a.m t = lcpTreeR w a.m last :=
        lcpTreeR_eq_of_bounds (by have := lcpTreeL_le w last; have := le_lcpTreeR w a.m last; omega)
          (lcpTreeR_lt (by omega))
          (fun j hj1 hj2 => le_trans hwt_le' (lcpTree_min_on_interval (by omega) hj2))
          (fun hsucc => by rw [hR_last] at hsucc ⊢; exact hstop hsucc)
      omega
  have hLt : lcpTreeL w t = if top - 1 = 0 then 0 else u.mem (a.stkBase + (top - 2)) + 1 := by
    have h := hstk_L (top - 1) (by omega)
    rw [show top - 1 - 1 = top - 2 by omega] at h
    exact h
  change LCPTreeInv a s0 ((i, top - 1), (popCnt + 1, t)) u'
  dsimp only [LCPTreeInv]
  refine ⟨hi_le, by omega, Or.inr ht_lt_i,
    fun j hj => by rw [hu'_stk j (by omega)]; exact hstk_lt j (by omega),
    fun j hj => by
      rw [hu'_stk j (by omega), hu'_stk (j + 1) (by omega)]; exact hstk_mono j (by omega),
    fun j hj => by
      rw [hu'_stk j (by omega)]
      have h := hstk_L j (by omega)
      split_ifs with hj0
      · rw [ite_eq_left hj0] at h; exact h
      · rw [ite_eq_right hj0] at h; rw [hu'_stk (j - 1) (by omega)]; exact h,
    fun h => absurd h (by omega),
    fun _ => ⟨⟨popCnt, Nat.lt_succ_self _, hu'_pop_new⟩,
      by
        rw [hLt]
        split_ifs with h0
        · rfl
        · rw [show top - 1 - 1 = top - 2 by omega, hu'_stk (top - 2) (by omega)],
      hRt,
      fun hpos => by
        rw [hu'_stk (top - 1 - 1) (by omega), show top - 1 - 1 = top - 2 by omega]
        have := hstk_mono (top - 2) (by omega)
        rw [show top - 2 + 1 = top - 1 by omega] at this
        exact this.2,
      fun him => hstop him⟩,
    fun p hp => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp) with rfl | hlt
      · rw [hu'_pop_new]; exact ht_lt_i
      · rw [hu'_pop_old p hlt]; exact hpop_lt p hlt,
    fun p₁ hp₁ p₂ hp₂ heq => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp₁) with rfl | h1 <;>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp₂) with rfl | h2
      · rfl
      · rw [hu'_pop_new, hu'_pop_old p₂ h2] at heq
        exact absurd heq.symm (hpop_disj p₂ h2 (top - 1) (by omega))
      · rw [hu'_pop_old p₁ h1, hu'_pop_new] at heq
        exact absurd heq (hpop_disj p₁ h1 (top - 1) (by omega))
      · rw [hu'_pop_old p₁ h1, hu'_pop_old p₂ h2] at heq; exact hpop_inj p₁ h1 p₂ h2 heq,
    fun p hp j hj => by
      rw [hu'_stk j (by omega)]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp) with rfl | hlt
      · rw [hu'_pop_new]
        have hlt_stk : u.mem (a.stkBase + j) < t := by
          have hchain : ∀ d, j + d < top → u.mem (a.stkBase + j) ≤ u.mem (a.stkBase + (j + d)) := by
            intro d; induction d with
            | zero => intro _; exact le_rfl
            | succ d ihd =>
              intro hd; exact le_trans (ihd (by omega))
                (le_of_lt (hstk_mono (j + d) (by omega)).1)
          have h1 := hchain (top - 2 - j) (by omega)
          have h2 := (hstk_mono (top - 2) (by omega)).1
          have htop2 : 2 ≤ top := by clear hstk_L hlast_m hlast_lt hleft hright hpres; omega
          have h1_idx : j + (top - 2 - j) = top - 2 := by
            clear hstk_L hlast_m hlast_lt hleft hright hpres; omega
          have h2_idx : top - 2 + 1 = top - 1 := by
            clear hstk_L hlast_m hlast_lt hleft hright hpres; omega
          rw [h1_idx] at h1
          rw [h2_idx] at h2
          exact lt_of_le_of_lt h1 h2
        omega
      · rw [hu'_pop_old p hlt]; exact hpop_disj p hlt j (by omega),
    fun k hk => by
      rw [hu'_left k (by omega)]
      obtain ⟨h1, h2, h3⟩ := hleft k hk
      refine ⟨h1, h2, fun hlt => ?_⟩
      obtain ⟨⟨p, hp, hpeq, hplt⟩, hLk, hRk⟩ := h3 hlt
      refine ⟨⟨p, Nat.lt_succ_of_lt hp, (hu'_pop_old p hp).trans hpeq, fun q hq hqeq => ?_⟩,
        hLk, hRk⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl | hqlt
      · exact hp
      · rw [hu'_pop_old q hqlt] at hqeq; exact hplt q hqlt hqeq,
    fun p hp => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp) with rfl | hlt
      · rw [hu'_pop_new, hu'_right_new]
        refine ⟨by omega, fun hlm => ?_, fun hlt' => ?_⟩
        · have h := hlast_m hlm; rw [ite_eq_right (by omega : top ≠ 0)] at h
          change lcpTreeR w a.m t = t; omega
        · obtain ⟨⟨q, hq, hqeq⟩, hL_last, hR_last, _, _⟩ := hlast_lt hlt'
          rw [ite_eq_right (by omega : top ≠ 0)] at hL_last
          exact ⟨⟨q, hq, (hu'_pop_old q hq).trans hqeq⟩, hL_last, by
            change lcpTreeR w a.m t = lcpTreeR w a.m last; omega⟩
      · rw [hu'_pop_old p hlt]
        have hne : u.mem (a.popBase + p) ≠ t := hpop_disj p hlt (top - 1) (by omega)
        rw [hu'_right_old _ (by have := hpop_lt p hlt; omega) hne]
        obtain ⟨h1, h2, h3⟩ := hright p hlt
        refine ⟨h1, h2, fun hlt' => ?_⟩
        obtain ⟨⟨q, hqp, hqeq⟩, hL, hR⟩ := h3 hlt'
        exact ⟨⟨q, hqp, (hu'_pop_old q (lt_trans hqp hlt)).trans hqeq⟩, hL, hR⟩,
    fun addr h1 h2 h3 h4 => by
      dsimp only [u']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hpres addr h1 h2 h3 h4,
    hfr⟩

private theorem lcpTree_push_pres {a : LCPTreeArgs} {s0 u : Memory.State}
    {i top popCnt last : ℕ} (hv : LCPTreeValid a)
    (hi : LCPTreeInv a s0 ((i, top), (popCnt, last)) u)
    (hi_lt : i < a.m)
    (hge : 0 < top → s0.mem (a.wBase + u.mem (a.stkBase + (top - 1))) ≤ s0.mem (a.wBase + i)) :
    let u' : Memory.State :=
      ⟨Function.update (Function.update u.mem (a.leftBase + i) last) (a.stkBase + top) i,
        u.frontier⟩
    LCPTreeInv a s0 ((i + 1, top + 1), (popCnt, a.m)) u' := by
  dsimp only [LCPTreeInv] at hi ⊢
  set w : ℕ → ℕ := fun k => s0.mem (a.wBase + k)
  obtain ⟨hi_le, hsum, hlast_bd, hstk_lt, hstk_mono, hstk_L, hlast_m, hlast_lt,
    hpop_lt, hpop_inj, hpop_disj, hleft, hright, hpres, hfr⟩ := hi
  let u' : Memory.State :=
    ⟨Function.update (Function.update u.mem (a.leftBase + i) last) (a.stkBase + top) i,
      u.frontier⟩
  have hls := hv.left_stk; have hlr := hv.left_right; have hlp := hv.left_pop
  have hrs := hv.right_stk; have hps := hv.pop_stk
  have hu'_stk_old : ∀ j < top, u'.mem (a.stkBase + j) = u.mem (a.stkBase + j) := fun j hj => by
    dsimp only [u']
    rw [Function.update_of_ne (by omega),
      Function.update_of_ne (by rcases hls with h | h <;> omega)]
  have hu'_stk_new : u'.mem (a.stkBase + top) = i := by
    dsimp only [u']; rw [Function.update_self]
  have hu'_left_new : u'.mem (a.leftBase + i) = last := by
    dsimp only [u']
    rw [Function.update_of_ne (by rcases hls with h | h <;> omega), Function.update_self]
  have hu'_left_old : ∀ k < i, u'.mem (a.leftBase + k) = u.mem (a.leftBase + k) := fun k hk => by
    dsimp only [u']
    rw [Function.update_of_ne (by rcases hls with h | h <;> omega),
      Function.update_of_ne (by omega)]
  have hu'_pop : ∀ p < a.m, u'.mem (a.popBase + p) = u.mem (a.popBase + p) := fun p hp => by
    dsimp only [u']
    rw [Function.update_of_ne (by rcases hps with h | h <;> omega),
      Function.update_of_ne (by rcases hlp with h | h <;> omega)]
  have hu'_right : ∀ k < a.m, u'.mem (a.rightBase + k) = u.mem (a.rightBase + k) := fun k hk => by
    dsimp only [u']
    rw [Function.update_of_ne (by rcases hrs with h | h <;> omega),
      Function.update_of_ne (by rcases hlr with h | h <;> omega)]
  -- Prove `lcpTreeL w i = if top = 0 then 0 else u.mem (a.stkBase + (top - 1)) + 1`
  have hLi : lcpTreeL w i = if top = 0 then 0 else u.mem (a.stkBase + (top - 1)) + 1 := by
    rcases hlast_bd with rfl | hlast_i
    · have h := hlast_m rfl
      rw [h]
      apply lcpTreeL_eq_of_bounds le_rfl (fun _ h1 h2 => by omega)
      intro hpos
      split_ifs at h with ht0
      · omega
      · have hpred : i - 1 = u.mem (a.stkBase + (top - 1)) := by omega
        rw [hpred]; exact hge (by omega)
    · obtain ⟨_, hL_last, hR_last, _, hwi_lt⟩ := hlast_lt (by omega)
      rw [← hL_last]
      apply lcpTreeL_eq_of_bounds (w := w) (by have := lcpTreeL_le w last; omega)
        (fun j hj1 hj2 =>
          lt_of_lt_of_le (hwi_lt hi_lt)
            (lcpTree_min_on_interval (w := w) (m := a.m) (k := last) hj1 (by omega)))
      intro hpos
      rw [hL_last] at hpos ⊢
      split_ifs at hpos ⊢ with ht0
      · omega
      · simp only [Nat.add_sub_cancel]; exact hge (by omega)
  change LCPTreeInv a s0 ((i + 1, top + 1), (popCnt, a.m)) u'
  dsimp only [LCPTreeInv]
  refine ⟨by omega, by omega, Or.inl rfl,
    fun j hj => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · rw [hu'_stk_new]; omega
      · rw [hu'_stk_old j hlt]; have := hstk_lt j hlt; omega,
    fun j hj => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjeq | hlt
      · have hj1 : j + 1 = top := hjeq
        have hjlt : j < top := by omega
        rw [hu'_stk_old j hjlt, hj1, hu'_stk_new]
        refine ⟨hstk_lt j hjlt, ?_⟩
        rw [show j = top - 1 by omega]; exact hge (by omega)
      · rw [hu'_stk_old j (by omega), hu'_stk_old (j + 1) hlt]; exact hstk_mono j hlt,
    fun j hj => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · rw [hu'_stk_new, hLi]
        split_ifs with ht0
        · rfl
        · rw [hu'_stk_old (j - 1) (by omega)]
      · rw [hu'_stk_old j hlt]
        have h := hstk_L j hlt
        split_ifs with hj0
        · rw [ite_eq_left hj0] at h; exact h
        · rw [ite_eq_right hj0] at h; rw [hu'_stk_old (j - 1) (by omega)]; exact h,
    fun _ => by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hu'_stk_new],
    fun h => absurd h (Nat.lt_irrefl _),
    fun p hp => by rw [hu'_pop p (by omega)]; have := hpop_lt p hp; omega,
    fun p₁ hp₁ p₂ hp₂ heq => by
      rw [hu'_pop p₁ (by omega), hu'_pop p₂ (by omega)] at heq; exact hpop_inj p₁ hp₁ p₂ hp₂ heq,
    fun p hp j hj => by
      rw [hu'_pop p (by omega)]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · rw [hu'_stk_new]; have := hpop_lt p hp; omega
      · rw [hu'_stk_old j hlt]; exact hpop_disj p hp j hlt,
    fun k hk => by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · rw [hu'_left_new]
        refine ⟨by omega, fun hlm => by rw [hLi, hlast_m hlm], fun hlt' => ?_⟩
        obtain ⟨⟨p, hp, hpeq⟩, hL_last, hR_last, _, _⟩ := hlast_lt hlt'
        exact ⟨⟨p, hp, (hu'_pop p (by omega)).trans hpeq, fun q hq hqeq => by
          rw [hu'_pop q (by omega)] at hqeq; have := hpop_lt q hq; omega⟩,
          by rw [hLi, ← hL_last], hR_last⟩
      · rw [hu'_left_old k hlt]
        obtain ⟨h1, h2, h3⟩ := hleft k hlt
        refine ⟨h1, h2, fun hlt' => ?_⟩
        obtain ⟨⟨p, hp, hpeq, hplt⟩, hLk, hRk⟩ := h3 hlt'
        exact ⟨⟨p, hp, (hu'_pop p (by omega)).trans hpeq, fun q hq hqeq => by
          rw [hu'_pop q (by omega)] at hqeq; exact hplt q hq hqeq⟩, hLk, hRk⟩,
    fun p hp => by
      rw [hu'_pop p (by omega), hu'_right _ (by have := hpop_lt p hp; omega)]
      obtain ⟨h1, h2, h3⟩ := hright p hp
      refine ⟨h1, h2, fun hlt' => ?_⟩
      obtain ⟨⟨q, hqp, hqeq⟩, hL, hR⟩ := h3 hlt'
      exact ⟨⟨q, hqp, (hu'_pop q (by omega)).trans hqeq⟩, hL, hR⟩,
    fun addr h1 h2 h3 h4 => by
      dsimp only [u']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hpres addr h1 h2 h3 h4,
    hfr⟩

private theorem lcpTreeStep_pres {a : LCPTreeArgs} {s0 u : Memory.State}
    {st : (ℕ × ℕ) × (ℕ × ℕ)} (hv : LCPTreeValid a) (hi : LCPTreeInv a s0 st u)
    (hg : st.2.1 < a.m) :
    let st' := (Memory.spec 0).clientResult u (lcpTreeStep (a, st))
    let u' := (Memory.spec 0).clientState u (lcpTreeStep (a, st))
    LCPTreeInv a s0 st' u' ∧ st'.1.1 + st'.2.1 = st.1.1 + st.2.1 + 1 ∧
    memoryCost (lcpTreeStep (a, st)) u ≤ 5 := by
  have hw_eq : ∀ k < a.m, u.mem (a.wBase + k) = s0.mem (a.wBase + k) := fun k hk => by
    have hwl := hv.w_left; have hwr := hv.w_right; have hwp := hv.w_pop; have hws := hv.w_stk
    exact hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a.wBase + k)
      (by rcases hwl with h | h <;> omega) (by rcases hwr with h | h <;> omega)
      (by rcases hwp with h | h <;> omega) (by rcases hws with h | h <;> omega)
  have hsum := hi.2.1
  have hi_le := hi.1
  unfold lcpTreeStep
  dsimp only
  split_ifs with him htop
  · have ht_lt : u.mem (a.stkBase + (st.1.2 - 1)) < a.m := by
      have := hi.2.2.2.1 (st.1.2 - 1) (by omega); omega
    rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientState_bind_read, clientState_bind_read, clientState_bind_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    rw [hw_eq _ ht_lt, hw_eq _ him]
    split_ifs with hlt
    · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure,
        clientState_bind_write, clientState_bind_write, clientState_pure,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      exact ⟨lcpTree_pop_pres hv hi htop (fun _ => hlt), by dsimp only; omega, by omega⟩
    · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure,
        clientState_bind_write, clientState_bind_write, clientState_pure,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      exact ⟨lcpTree_push_pres hv hi him (fun _ => by omega), by dsimp only; omega, by omega⟩
  · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_pure,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
    exact ⟨lcpTree_push_pres hv hi him (fun h => absurd h htop), by dsimp only; omega, by omega⟩
  · rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
      clientResult_pure, clientState_bind_read, clientState_bind_write, clientState_bind_write,
      clientState_pure, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
    exact ⟨lcpTree_pop_pres hv hi (by omega) (fun h => absurd h him), by dsimp only; omega,
      by omega⟩

private theorem inj_fin_surj {m : ℕ} {f : ℕ → ℕ}
    (hlt : ∀ p < m, f p < m) (hinj : ∀ p₁ < m, ∀ p₂ < m, f p₁ = f p₂ → p₁ = p₂) :
    ∀ k < m, ∃ p < m, f p = k := by
  let g : Fin m → Fin m := fun p => ⟨f p.1, hlt p.1 p.2⟩
  have hginj : Function.Injective g := fun p₁ p₂ h =>
    Fin.ext (hinj p₁.1 p₁.2 p₂.1 p₂.2 (congrArg Fin.val h))
  have hgsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hginj
  intro k hk
  obtain ⟨p, hp⟩ := hgsurj ⟨k, hk⟩
  exact ⟨p.1, p.2, congrArg Fin.val hp⟩

/-- Full functional specification and linear memory cost (`≤ 10 * a.m`) of `lcpTreeProg`. -/
theorem lcpTreeProg_spec {a : LCPTreeArgs} {s : Memory.State} (hv : LCPTreeValid a) :
    let prog := lcpTreeProg a
    let root := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    let w := fun k => s.mem (a.wBase + k)
    (a.m = 0 → root = 0) ∧
    (0 < a.m → root < a.m ∧ lcpTreeL w root = 0 ∧ lcpTreeR w a.m root + 1 = a.m) ∧
    (∀ p < a.m, s'.mem (a.popBase + p) < a.m) ∧
    (∀ p₁ < a.m, ∀ p₂ < a.m, s'.mem (a.popBase + p₁) = s'.mem (a.popBase + p₂) → p₁ = p₂) ∧
    (∀ k < a.m, ∃ p < a.m, s'.mem (a.popBase + p) = k) ∧
    (∀ k < a.m,
      s'.mem (a.leftBase + k) ≤ a.m ∧
      (s'.mem (a.leftBase + k) = a.m → lcpTreeL w k = k) ∧
      (s'.mem (a.leftBase + k) < a.m →
        (∃ p < a.m, s'.mem (a.popBase + p) = s'.mem (a.leftBase + k) ∧
          ∀ q < a.m, s'.mem (a.popBase + q) = k → p < q) ∧
        lcpTreeL w k = lcpTreeL w (s'.mem (a.leftBase + k)) ∧
        lcpTreeR w a.m (s'.mem (a.leftBase + k)) + 1 = k)) ∧
    (∀ p < a.m,
      let k := s'.mem (a.popBase + p)
      s'.mem (a.rightBase + k) ≤ a.m ∧
      (s'.mem (a.rightBase + k) = a.m → lcpTreeR w a.m k = k) ∧
      (s'.mem (a.rightBase + k) < a.m →
        (∃ q < p, s'.mem (a.popBase + q) = s'.mem (a.rightBase + k)) ∧
        lcpTreeL w (s'.mem (a.rightBase + k)) = k + 1 ∧
        lcpTreeR w a.m k = lcpTreeR w a.m (s'.mem (a.rightBase + k)))) ∧
    (∀ addr,
      (addr < a.leftBase ∨ a.leftBase + a.m ≤ addr) →
      (addr < a.rightBase ∨ a.rightBase + a.m ≤ addr) →
      (addr < a.popBase ∨ a.popBase + a.m ≤ addr) →
      (addr < a.stkBase ∨ a.stkBase + a.m ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 10 * a.m := by
  let g := fun (x : LCPTreeArgs) (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 < x.m
  have hinv0 := lcpTreeInv_init a s
  set st1 :=
    (Memory.spec 0).clientResult s (boundedWhile g lcpTreeStep a (2 * a.m) ((0, 0), (0, a.m)))
  set s1 :=
    (Memory.spec 0).clientState s (boundedWhile g lcpTreeStep a (2 * a.m) ((0, 0), (0, a.m)))
  have hinv1 : LCPTreeInv a s st1 s1 :=
    boundedWhile_invariant_of (guard := g) (body := lcpTreeStep) (d := a) (I := LCPTreeInv a s)
      (fun st u hi hg => (lcpTreeStep_pres hv hi hg).1) (2 * a.m) ((0, 0), (0, a.m)) s hinv0
  have hstop1 : ¬ st1.2.1 < a.m :=
    boundedWhile_stops_of_measure (guard := g) (body := lcpTreeStep) (d := a) (I := LCPTreeInv a s)
      (rank := fun st _ => 2 * a.m - (st.1.1 + st.2.1))
      (fun st _ hi hr => by dsimp only [g]; have := hi.1; have := hi.2.1; omega)
      (fun st u hi hg => by
        obtain ⟨hnext, hinc, _⟩ := lcpTreeStep_pres hv hi hg
        have := hi.1; have := hi.2.1
        exact ⟨hnext, by omega⟩)
      (fuel := 2 * a.m) (a := ((0, 0), (0, a.m))) (s := s) hinv0 (by omega)
  have hcost1 : memoryCost (boundedWhile g lcpTreeStep a (2 * a.m) ((0, 0), (0, a.m))) s ≤
      10 * a.m := by
    have hpot := memoryCost_boundedWhile_le_potential (guard := g) (body := lcpTreeStep) (d := a)
      (I := LCPTreeInv a s) (Φ := fun st _ => 5 * (2 * a.m - (st.1.1 + st.2.1)))
      (fun st u hi hg => by
        obtain ⟨hnext, hinc, hmc⟩ := lcpTreeStep_pres hv hi hg
        have := hi.1; have := hi.2.1
        exact ⟨hnext, by omega⟩) (2 * a.m) ((0, 0), (0, a.m)) s hinv0
    omega
  obtain ⟨hi_le, hsum, hlast_bd, _, _, _, hlast_m, hlast_lt, hpop_lt, hpop_inj, _,
    hleft, hright, hpres, hfr⟩ := hinv1
  have hpop_eq : st1.2.1 = a.m := by omega
  have hi_eq : st1.1.1 = a.m := by omega
  have htop_eq : st1.1.2 = 0 := by omega
  have hres_eq : (Memory.spec 0).clientResult s (lcpTreeProg a) = st1.2.2 := by
    unfold lcpTreeProg; rw [clientResult_bind, clientResult_pure]
  have hst_eq : (Memory.spec 0).clientState s (lcpTreeProg a) = s1 := by
    unfold lcpTreeProg; rw [clientState_bind, clientState_pure]
  dsimp only
  rw [hres_eq, hst_eq]
  rw [hpop_eq] at hpop_lt hpop_inj hleft hright
  rw [hi_eq] at hpop_lt hleft
  refine ⟨fun hm0 => by rcases hlast_bd with h | h <;> omega, fun hmpos => ?_, hpop_lt, hpop_inj,
    inj_fin_surj hpop_lt hpop_inj, hleft, hright, hpres, hfr, ?_⟩
  · have hlt_m : st1.2.2 < a.m := by
      rcases hlast_bd with heq | hlt
      · have h := hlast_m heq; rw [ite_eq_left htop_eq] at h; omega
      · omega
    obtain ⟨_, hL, hR, _, _⟩ := hlast_lt hlt_m
    rw [ite_eq_left htop_eq] at hL
    exact ⟨hlt_m, hL, by omega⟩
  · unfold lcpTreeProg; rw [memoryCost_bind', memoryCost_pure]; omega

/-! ## Word-RAM realization and admissibility of `lcpTreeProg` -/

/-- Exact Word-RAM realization of `lcpTreeProg` with linear local control work (`2 * a.m`). -/
theorem lcpTreeProg_realizes :
    Realizes .exact lcpTreeProg (WordEncoding.encode (α := LCPTreeArgs))
      (WordEncoding.encode (α := ℕ))
      (fun w a _ =>
        LCPTreeValid a ∧
        Fits w (a.wBase + a.m) ∧ Fits w (a.leftBase + a.m) ∧ Fits w (a.rightBase + a.m) ∧
        Fits w (a.popBase + a.m) ∧ Fits w (a.stkBase + a.m) ∧ Fits w (2 * a.m))
      (fun a _ => 2 * a.m) := by
  unfold lcpTreeProg
  realize [lcpTreeStep_realizes]
  all_goals obtain ⟨hv, hfw, hfl, hfr, hfp, hfs, hf2m⟩ := h
  · intro _
    let g := fun (x : LCPTreeArgs) (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 < x.m
    refine whileSafe_of_measure_pure (guard := g) (body := lcpTreeStep) _ w d
      (I := LCPTreeInv d s) (rank := fun st _ => 2 * d.m - (st.1.1 + st.2.1))
      (fun st _ hi hr => by dsimp only [g]; have := hi.1; have := hi.2.1; omega)
      (fun st u hi hg => by
        obtain ⟨hnext, hinc, _⟩ := lcpTreeStep_pres hv hi hg
        have hi_le := hi.1; have hsum := hi.2.1; have hlast := hi.2.2.1
        dsimp only
        refine ⟨⟨hg, hi_le, hsum, by rcases hlast with h | h <;> omega,
          fun ht => by have := hi.2.2.2.1 (st.1.2 - 1) (by omega); omega,
          hfw, hfl, hfr, hfp, hfs⟩, hnext, by omega⟩)
      (fuel := 2 * d.m) (a := ((0, 0), (0, d.m))) (lcpTreeInv_init d s) (by omega)
  · have hwk : ∀ fuel st u,
        whileWork (fun x st => st.2.1 < x.m) lcpTreeStep (fun _ _ => 0) d fuel st u ≤ fuel := by
      intro fuel; induction fuel with
      | zero => intro _ _; rfl
      | succ fuel ih =>
        intro st u
        unfold whileWork
        split_ifs
        · have := ih ((Memory.spec 0).clientResult u (lcpTreeStep (d, st)))
            ((Memory.spec 0).clientState u (lcpTreeStep (d, st)))
          omega
        · omega
    exact hwk (2 * d.m) ((0, 0), (0, d.m)) s

/-- Admissibility of `lcpTreeProg`. -/
theorem validHistory_lcpTreeProg {w : ℕ} {a : LCPTreeArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : LCPTreeValid a)
    (hw : a.wBase + a.m ≤ s.frontier) (hl : a.leftBase + a.m ≤ s.frontier)
    (hr : a.rightBase + a.m ≤ s.frontier) (hp : a.popBase + a.m ≤ s.frontier)
    (hs : a.stkBase + a.m ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lcpTreeProg a)) := by
  let g := fun (x : LCPTreeArgs) (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 < x.m
  unfold lcpTreeProg
  have haux : ∀ fuel st u, Memory.WellFormed w u → LCPTreeInv a s st u →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (boundedWhile g lcpTreeStep a fuel st)) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _; exact validHistory_pure _ _ _
    | succ fuel ih =>
      intro st u hwf_u hi
      rw [show boundedWhile g lcpTreeStep a (fuel + 1) st =
        if g a st then (lcpTreeStep (a, st)).bind (boundedWhile g lcpTreeStep a fuel)
        else pure st from rfl]
      refine validHistory_ite (fun hg => ?_) (fun _ => validHistory_pure _ _ _)
      have hnext := (lcpTreeStep_pres hv hi hg).1
      have hfr_u : u.frontier = s.frontier := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hi_le := hi.1; have hsum := hi.2.1; have hlast := hi.2.2.1
      have hfit_m : Fits w a.m := hwf_u.frontier_fits.of_le (by omega)
      have hstep_v : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (lcpTreeStep (a, st))) := by
        unfold lcpTreeStep; dsimp only
        refine validHistory_ite (fun him => ?_) (fun him => ?_)
        · refine validHistory_ite (fun htop => ?_) (fun _ => ?_)
          · have ht_lt : u.mem (a.stkBase + (st.1.2 - 1)) < a.m := by
              have := hi.2.2.2.1 (st.1.2 - 1) (by omega); omega
            refine validHistory_read_bind (by omega)
              (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_))
            refine validHistory_ite
              (fun _ => validHistory_write_bind (by omega)
                (hfit_m.of_le (by rcases hlast with h | h <;> omega))
                (validHistory_write_bind (by dsimp only; omega) (hfit_m.of_le (by omega))
                  (validHistory_pure _ _ _)))
              (fun _ => validHistory_write_bind (by omega)
                (hfit_m.of_le (by rcases hlast with h | h <;> omega))
                (validHistory_write_bind (by dsimp only; omega) (hfit_m.of_le (by omega))
                  (validHistory_pure _ _ _)))
          · exact validHistory_write_bind (by omega)
              (hfit_m.of_le (by rcases hlast with h | h <;> omega))
              (validHistory_write_bind (by dsimp only; omega) (hfit_m.of_le (by omega))
                (validHistory_pure _ _ _))
        · have ht_lt : u.mem (a.stkBase + (st.1.2 - 1)) < a.m := by
            have := hi.2.2.2.1 (st.1.2 - 1) (by omega); omega
          exact validHistory_read_bind (by omega)
            (validHistory_write_bind (by omega)
              (hfit_m.of_le (by rcases hlast with h | h <;> omega))
              (validHistory_write_bind (by dsimp only; omega) (hfit_m.of_le (by omega))
                (validHistory_pure _ _ _)))
      exact validHistory_bind_step hstep_v (ih _ _ (wellFormed_clientState hwf_u hstep_v) hnext)
  exact validHistory_bind_step (haux (2 * a.m) ((0, 0), (0, a.m)) s hwf (lcpTreeInv_init a s))
    (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
