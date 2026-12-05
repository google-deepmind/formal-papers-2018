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

public import Papers.arxiv_1810_02099.WordRAM.DC3
public import Papers.arxiv_1810_02099.WordRAM.RMQBuild
public import Papers.arxiv_1810_02099.WordRAM.SuffixTreeMath

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Explicit `σ`-ary Suffix Tree Construction Passes (`SuffixTreeBuildPasses`)

Implements the arguments, combinatorial uniqueness/collision-freedom lemmas, and the reverse-
postorder `par`/`rep` pass of the explicit `σ`-ary suffix tree `ST(x)`:

1. `stParRepProg`: reverse-postorder `par`/`rep` computation establishing `LCPTreeRepSpec`.
2. `stNodeSlinkProg`: node `depth`/`occ` initialization and `O(1)`-RMQ suffix-link computation.
3. `stIntEdgesProg`: canonical internal-edge insertion into `child[0..n * σ)`.
4. `stLeafEdgesProg`: leaf-edge insertion into `child[0..n * σ)`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Arguments, Workspace Size, and Validity Bundle -/

/-- Scratch workspace size (in words) for `stBuildProg` on length `n` and alphabet size `σ`. -/
abbrev stBuildWsSize (n σ : ℕ) : ℕ :=
  55 * n + σ + 45

/-- Memory layout arguments for `stBuildProg`. -/
@[ext] structure STBuildArgs where
  /-- Base address of input string `x[0..n)`. -/
  xBase : ℕ
  /-- Length `n ≥ 1` of `x`. -/
  n : ℕ
  /-- Alphabet size `σ ≥ 1` (`1 ≤ x[i] ≤ σ`). -/
  σ : ℕ
  /-- Base address of output `depth[0..2 * n)`. -/
  depthBase : ℕ
  /-- Base address of output `occ[0..2 * n)`. -/
  occBase : ℕ
  /-- Base address of output `slink[0..n)`. -/
  slinkBase : ℕ
  /-- Base address of output `child[0..n * σ)`. -/
  childBase : ℕ
  /-- Base address of scratch workspace of length `stBuildWsSize n σ`. -/
  wsBase : ℕ

/-- Tuple encoding of `STBuildArgs` for `WordEncoding`. -/
@[expose] def STBuildArgs.equiv :
    STBuildArgs ≃ (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) where
  toFun a := ((a.xBase, a.n, a.σ, a.depthBase), (a.occBase, a.slinkBase, a.childBase, a.wsBase))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding STBuildArgs :=
  WordEncoding.ofEquiv STBuildArgs.equiv

/-- Validity bundle for `stBuildProg`: positive `n` and `σ`, alphabet bounds `1 ≤ x[i] ≤ σ`, and
pairwise disjointness of input, outputs, and scratch workspace. -/
structure STBuildValid (a : STBuildArgs) (mem : ℕ → ℕ) : Prop where
  /-- String length is positive. -/
  hn : 1 ≤ a.n
  /-- Alphabet size is positive. -/
  hσ : 1 ≤ a.σ
  /-- Every character lies in `{1, …, σ}`. -/
  hchars : ∀ i < a.n, 1 ≤ mem (a.xBase + i) ∧ mem (a.xBase + i) ≤ a.σ
  /-- `x` and `depth` are disjoint. -/
  x_depth : Disj a.xBase a.n a.depthBase (2 * a.n)
  /-- `x` and `occ` are disjoint. -/
  x_occ : Disj a.xBase a.n a.occBase (2 * a.n)
  /-- `x` and `slink` are disjoint. -/
  x_slink : Disj a.xBase a.n a.slinkBase a.n
  /-- `x` and `child` are disjoint. -/
  x_child : Disj a.xBase a.n a.childBase (a.n * a.σ)
  /-- `x` and workspace are disjoint. -/
  x_ws : Disj a.xBase a.n a.wsBase (stBuildWsSize a.n a.σ)
  /-- `depth` and `occ` are disjoint. -/
  depth_occ : Disj a.depthBase (2 * a.n) a.occBase (2 * a.n)
  /-- `depth` and `slink` are disjoint. -/
  depth_slink : Disj a.depthBase (2 * a.n) a.slinkBase a.n
  /-- `depth` and `child` are disjoint. -/
  depth_child : Disj a.depthBase (2 * a.n) a.childBase (a.n * a.σ)
  /-- `depth` and workspace are disjoint. -/
  depth_ws : Disj a.depthBase (2 * a.n) a.wsBase (stBuildWsSize a.n a.σ)
  /-- `occ` and `slink` are disjoint. -/
  occ_slink : Disj a.occBase (2 * a.n) a.slinkBase a.n
  /-- `occ` and `child` are disjoint. -/
  occ_child : Disj a.occBase (2 * a.n) a.childBase (a.n * a.σ)
  /-- `occ` and workspace are disjoint. -/
  occ_ws : Disj a.occBase (2 * a.n) a.wsBase (stBuildWsSize a.n a.σ)
  /-- `slink` and `child` are disjoint. -/
  slink_child : Disj a.slinkBase a.n a.childBase (a.n * a.σ)
  /-- `slink` and workspace are disjoint. -/
  slink_ws : Disj a.slinkBase a.n a.wsBase (stBuildWsSize a.n a.σ)
  /-- `child` and workspace are disjoint. -/
  child_ws : Disj a.childBase (a.n * a.σ) a.wsBase (stBuildWsSize a.n a.σ)

/-! ## Pure Cartesian-Tree Parent & Collision-Freedom Combinatorics -/

/-- No node in a Cartesian tree can be both a left child and a right child; every non-root node has
a unique parent `(u, isLeft)` which appears strictly later in `pop`. -/
theorem lcpTree_parent_unique {w left right pop : ℕ → ℕ} {n root : ℕ}
    (hroot_lt : root < n) (hroot_L : lcpTreeL w root = 0)
    (hroot_R : lcpTreeR w n root + 1 = n)
    (hleft : ∀ k < n, left k ≤ n ∧ (left k = n → lcpTreeL w k = k) ∧
      (left k < n → lcpTreeL w k = lcpTreeL w (left k) ∧ lcpTreeR w n (left k) + 1 = k))
    (hright : ∀ k < n, right k ≤ n ∧ (right k = n → lcpTreeR w n k = k) ∧
      (right k < n → lcpTreeL w (right k) = k + 1 ∧ lcpTreeR w n k = lcpTreeR w n (right k)))
    (_hpop_lt : ∀ p < n, pop p < n)
    (hpop_inj : ∀ p₁ < n, ∀ p₂ < n, pop p₁ = pop p₂ → p₁ = p₂)
    (_hpop_surj : ∀ k < n, ∃ p < n, pop p = k)
    (hleft_pop : ∀ k < n, left k < n →
      ∃ p < n, pop p = left k ∧ ∀ q < n, pop q = k → p < q)
    (hright_pop : ∀ p < n, right (pop p) < n → ∃ q < p, pop q = right (pop p)) :
    (∀ u < n, left u ≠ root ∧ right u ≠ root) ∧
    (∀ u < n, left u < n → right u < n → left u ≠ right u) ∧
    (∀ u₁ < n, ∀ u₂ < n, left u₁ = left u₂ → left u₁ < n → u₁ = u₂) ∧
    (∀ u₁ < n, ∀ u₂ < n, right u₁ = right u₂ → right u₁ < n → u₁ = u₂) ∧
    (∀ u₁ < n, ∀ u₂ < n, left u₁ < n → left u₁ ≠ right u₂) ∧
    (∀ v < n, v ≠ root → ∃ u < n, (v = left u ∨ v = right u) ∧
      ∀ pv < n, pop pv = v → ∀ pu < n, pop pu = u → pv < pu) := by
  have hno_root : ∀ u < n, left u ≠ root ∧ right u ≠ root := fun u hu => by
    constructor
    · intro heq
      have hlt : left u < n := heq ▸ hroot_lt
      have := (hleft u hu).2.2 hlt
      rw [heq] at this; omega
    · intro heq
      have hlt : right u < n := heq ▸ hroot_lt
      have := (hright u hu).2.2 hlt
      rw [heq] at this; omega
  have hlr_ne : ∀ u < n, left u < n → right u < n → left u ≠ right u := fun u hu hl hr heq => by
    have h1 := (hleft u hu).2.2 hl
    have h2 := (hright u hu).2.2 hr
    have h3 := lcpTreeL_le w (left u); have h4 := le_lcpTreeR w n (left u)
    rw [heq] at h1 h3 h4; omega
  have hl_inj : ∀ u₁ < n, ∀ u₂ < n, left u₁ = left u₂ → left u₁ < n → u₁ = u₂ :=
    fun u₁ hu₁ u₂ hu₂ heq hlt => by
      have h1 := (hleft u₁ hu₁).2.2 hlt
      have h2 := (hleft u₂ hu₂).2.2 (heq ▸ hlt)
      rw [← heq] at h2; omega
  have hr_inj : ∀ u₁ < n, ∀ u₂ < n, right u₁ = right u₂ → right u₁ < n → u₁ = u₂ :=
    fun u₁ hu₁ u₂ hu₂ heq hlt => by
      have h1 := (hright u₁ hu₁).2.2 hlt
      have h2 := (hright u₂ hu₂).2.2 (heq ▸ hlt)
      rw [← heq] at h2; omega
  have hlr_disj : ∀ u₁ < n, ∀ u₂ < n, left u₁ < n → left u₁ ≠ right u₂ :=
    fun u₁ hu₁ u₂ hu₂ hlt heq => by
      have h1 := (hleft u₁ hu₁).2.2 hlt
      have h2 := (hright u₂ hu₂).2.2 (heq ▸ hlt)
      rw [← heq] at h2
      have hpred : w u₂ ≤ w u₁ := by
        have hp := lcpTreeL_spec_pred (w := w) (k := u₁) (by omega)
        rwa [show lcpTreeL w u₁ - 1 = u₂ by omega] at hp
      have hsucc : w u₁ < w u₂ := by
        have hs := lcpTreeR_spec_succ (w := w) (m := n) (k := u₂) hu₂ (by omega)
        rwa [show lcpTreeR w n u₂ + 1 = u₁ by omega] at hs
      omega
  have hex_par : ∀ v < n, v ≠ root → ∃ u < n, (v = left u ∨ v = right u) ∧
      ∀ pv < n, pop pv = v → ∀ pu < n, pop pu = u → pv < pu := by
    intro v hv hne
    have hwalk : ∀ d cur, cur < n → lcpTreeL w cur ≤ v → v ≤ lcpTreeR w n cur →
        lcpTreeR w n cur - lcpTreeL w cur ≤ d → cur ≠ v →
        ∃ u < n, (v = left u ∨ v = right u) := by
      intro d; induction d with
      | zero =>
        intro cur _ hL hR hd hcv
        have := lcpTreeL_le w cur; have := le_lcpTreeR w n cur; omega
      | succ d ih =>
        intro cur hcur hL hR hd hcv
        rcases lt_or_gt_of_ne hcv with hlt | hgt
        · -- `cur < v` → go to `right cur`
          have hr_ne : right cur ≠ n := fun heq => by
            have := (hright cur hcur).2.1 heq; omega
          have hr_lt : right cur < n := by have := (hright cur hcur).1; omega
          by_cases hhit : v = right cur
          · exact ⟨cur, hcur, Or.inr hhit⟩
          · have hrc := (hright cur hcur).2.2 hr_lt
            have := lcpTreeL_le w cur
            exact ih (right cur) hr_lt (by omega) (by omega) (by omega) (Ne.symm hhit)
        · -- `v < cur` → go to `left cur`
          have hl_ne : left cur ≠ n := fun heq => by
            have := (hleft cur hcur).2.1 heq; omega
          have hl_lt : left cur < n := by have := (hleft cur hcur).1; omega
          by_cases hhit : v = left cur
          · exact ⟨cur, hcur, Or.inl hhit⟩
          · have hlc := (hleft cur hcur).2.2 hl_lt
            have := le_lcpTreeR w n cur
            exact ih (left cur) hl_lt (by omega) (by omega) (by omega) (Ne.symm hhit)
    obtain ⟨u, hu, hch⟩ := hwalk n root hroot_lt (by omega) (by omega) (by omega) (Ne.symm hne)
    refine ⟨u, hu, hch, fun pv hpv hpopv pu hpu hpopu => ?_⟩
    rcases hch with hcl | hcr
    · obtain ⟨p', hp', hpop', hlt'⟩ := hleft_pop u hu (hcl ▸ hv)
      rw [← hcl] at hpop'
      have : pv = p' := hpop_inj pv hpv p' hp' (hpopv.trans hpop'.symm)
      rw [this]; exact hlt' pu hpu hpopu
    · obtain ⟨q', hq', hpop'⟩ := hright_pop pu hpu (by rw [hpopu, ← hcr]; exact hv)
      rw [hpopu, ← hcr] at hpop'
      have : pv = q' := hpop_inj pv hpv q' (by omega) (hpopv.trans hpop'.symm)
      omega
  exact ⟨hno_root, hlr_ne, hl_inj, hr_inj, hlr_disj, hex_par⟩

/-- Helper: if two distinct suffixes `r₁, r₂ < n` inside `[L_p, R_p + 1]` share character `a` at
offset `w p`, then every gap `k ∈ [min r₁ r₂, max r₁ r₂)` satisfies `w p + 1 ≤ w k`. -/
theorem st_lcp_ge_of_same_char {x sa : List ℕ} {σ p r₁ r₂ : ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa)
    (hp : p < x.length) (hr₁ : r₁ < x.length) (hr₂ : r₂ < x.length) (hne : r₁ ≠ r₂)
    (h1L : lcpTreeL (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) p ≤ r₁)
    (h1R : r₁ ≤ lcpTreeR (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) x.length p + 1)
    (h2L : lcpTreeL (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) p ≤ r₂)
    (h2R : r₂ ≤ lcpTreeR (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) x.length p + 1)
    (hpos₁ : sa[r₁]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[p + 1]?.getD 0 < x.length)
    (hpos₂ : sa[r₂]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[p + 1]?.getD 0 < x.length)
    (hch : x[sa[r₁]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[p + 1]?.getD 0]'hpos₁ =
      x[sa[r₂]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[p + 1]?.getD 0]'hpos₂) :
    ∀ k, min r₁ r₂ ≤ k → k < max r₁ r₂ →
      (lcpArray (x ++ [σ + 1]) sa)[p + 1]?.getD 0 + 1 ≤
        (lcpArray (x ++ [σ + 1]) sa)[k + 1]?.getD 0 := by
  set T := x ++ [σ + 1]
  set w := fun u => (lcpArray T sa)[u + 1]?.getD 0
  have hlen : sa.length = x.length + 1 := by
    rw [hsa.length_eq, List.length_append, List.length_singleton]
  have hpos₁' : sa[r₁]'(by omega) + w p < x.length := hpos₁
  have hpos₂' : sa[r₂]'(by omega) + w p < x.length := hpos₂
  have hlcp_p : w p ≤ List.lcpLen (T.drop (sa[r₁]'(by omega))) (T.drop (sa[r₂]'(by omega))) :=
    st_interval_lcp_ge hchars hsa hp h1L h1R h2L h2R
  have hlcp_ge : w p + 1 ≤
      List.lcpLen (T.drop (sa[r₁]'(by omega))) (T.drop (sa[r₂]'(by omega))) := by
    rw [List.le_lcpLen_iff]
    refine ⟨by simp [T]; omega, by simp [T]; omega, ?_⟩
    apply List.ext_getElem (by simp [T]; omega)
    intro t ht1 _
    have ht : t < w p + 1 := by simp [T] at ht1; omega
    simp only [List.getElem_take, List.getElem_drop]
    have hlt1 : sa[r₁]'(by omega) + t < x.length := by omega
    have hlt2 : sa[r₂]'(by omega) + t < x.length := by omega
    rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
    · have htk := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt (lt_of_lt_of_le hlt hlcp_p))).2.2
      have hc := congrArg (·[t]?) htk
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self t),
        List.getElem?_take_of_lt (Nat.lt_succ_self t), List.getElem?_drop, List.getElem?_drop,
        List.getElem?_eq_getElem (by simp [T]; omega),
        List.getElem?_eq_getElem (by simp [T]; omega),
        List.getElem_append_left hlt1, List.getElem_append_left hlt2] at hc
      exact Option.some.inj hc
    · exact hch
  intro k hk1 hk2
  have hk_lt : k < x.length := by omega
  have hwk_eq : (lcpArray T sa)[k + 1]?.getD 0 =
      (lcpArray T sa)[k + 1]'(by rw [length_lcpArray, hlen]; omega) := by
    rw [List.getElem?_eq_getElem (by rw [length_lcpArray, hlen]; omega), Option.getD_some]
  change w p + 1 ≤ (lcpArray T sa)[k + 1]?.getD 0
  rw [hwk_eq]
  rcases lt_or_gt_of_ne hne with h12 | h21
  · have := lcpLen_le_getElem_lcpArray hsa (a := r₁) (b := r₂) (k := k)
      (by omega) (by omega) (by omega)
    omega
  · have := lcpLen_le_getElem_lcpArray hsa (a := r₂) (b := r₁) (k := k)
      (by omega) (by omega) (by omega)
    rw [List.lcpLen_comm] at this
    omega

/-- Weight of `stLeafKey w r` dominates both adjacent gap weights `w r` and (for `r > 0`)
`w (r - 1)`. -/
theorem le_w_stLeafKey (w : ℕ → ℕ) (r : ℕ) :
    w r ≤ w (stLeafKey w r) ∧ (0 < r → w (r - 1) ≤ w (stLeafKey w r)) := by
  by_cases hr0 : r = 0
  · subst hr0; rw [stLeafKey_zero]; exact ⟨le_rfl, by omega⟩
  · rw [stLeafKey_of_pos hr0]
    split_ifs <;> omega

/-- No two distinct leaves share the same `(rep (stLeafKey w r), edgeChar)` slot. -/
theorem st_child_leaf_disj {x sa : List ℕ} {σ root r₁ r₂ : ℕ} {left right par rep : ℕ → ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa)
    (hs : LCPTreeRepSpec (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0)
      left right par rep x.length root)
    (hr₁ : r₁ < x.length) (hr₂ : r₂ < x.length)
    (hpar : rep (stLeafKey (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r₁) =
      rep (stLeafKey (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r₂))
    (hpos₁ : sa[r₁]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (stLeafKey (fun u =>
        (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r₁) + 1]?.getD 0 < x.length)
    (hpos₂ : sa[r₂]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (stLeafKey (fun u =>
        (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r₂) + 1]?.getD 0 < x.length)
    (hch : x[sa[r₁]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (stLeafKey (fun u =>
        (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r₁) + 1]?.getD 0]'hpos₁ =
      x[sa[r₂]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (stLeafKey (fun u =>
        (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r₂) + 1]?.getD 0]'hpos₂) :
    r₁ = r₂ := by
  set w := fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0
  set p := rep (stLeafKey w r₁)
  have hkr₁_lt : stLeafKey w r₁ < x.length := stLeafKey_lt hr₁
  have hkr₂_lt : stLeafKey w r₂ < x.length := stLeafKey_lt hr₂
  have hp_lt : p < x.length := hs.hrep_lt _ hkr₁_lt
  have hkr_in : ∀ r, r < x.length → rep (stLeafKey w r) = p →
      lcpTreeL w p ≤ r ∧ r ≤ lcpTreeR w x.length p + 1 := fun r hr hrep => by
    have hklt : stLeafKey w r < x.length := stLeafKey_lt hr
    have hkle : stLeafKey w r ≤ r := stLeafKey_le w r
    have hrle : r ≤ stLeafKey w r + 1 := le_stLeafKey_succ w r
    have hL := hs.hrep_L (stLeafKey w r) hklt; rw [hrep] at hL
    have hR := hs.hrep_R (stLeafKey w r) hklt; rw [hrep] at hR
    have hL0 := lcpTreeL_le w (stLeafKey w r)
    have hR0 := le_lcpTreeR w x.length (stLeafKey w r)
    omega
  by_contra hne
  have h1 := hkr_in r₁ hr₁ rfl
  have h2 := hkr_in r₂ hr₂ hpar.symm
  have hpos₂' : sa[r₂]'(by rw [hsa.length_eq]; simp; omega) + w p < x.length := by
    rwa [show p = rep (stLeafKey w r₂) from hpar]
  have hch' : x[sa[r₁]'(by rw [hsa.length_eq]; simp; omega) + w p]'hpos₁ =
      x[sa[r₂]'(by rw [hsa.length_eq]; simp; omega) + w p]'hpos₂' := by
    have hch0 : x[sa[r₁]'(by rw [hsa.length_eq]; simp; omega) + w p]'hpos₁ =
        x[sa[r₂]'(by rw [hsa.length_eq]; simp; omega) + w (rep (stLeafKey w r₂))]'hpos₂ := hch
    have hpar' : rep (stLeafKey w r₂) = p := hpar.symm
    exact hch0.trans (by congr 1; simp only [hpar'])
  have hgap := st_lcp_ge_of_same_char hchars hsa hp_lt hr₁ hr₂ hne h1.1 h1.2 h2.1 h2.2
    hpos₁ hpos₂' hch'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hw1 : w p + 1 ≤ w r₁ := hgap r₁ (by omega) (by omega)
    have hwp : w p = w (stLeafKey w r₁) := hs.hrep_w _ hkr₁_lt
    have := (le_w_stLeafKey w r₁).1; omega
  · have hw2 : w p + 1 ≤ w r₂ := hgap r₂ (by omega) (by omega)
    have hwp : w p = w (stLeafKey w r₂) := by
      rw [show p = rep (stLeafKey w r₂) from hpar]; exact hs.hrep_w _ hkr₂_lt
    have := (le_w_stLeafKey w r₂).1; omega

/-- No canonical internal child `q` and leaf `r` share the same `(p, edgeChar)` slot. -/
theorem st_child_int_leaf_disj {x sa : List ℕ} {σ root q r : ℕ} {left right par rep : ℕ → ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa)
    (hs : LCPTreeRepSpec (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0)
      left right par rep x.length root)
    (hq : q < x.length) (hq_can : rep q = q) (hq_ne : q ≠ root) (hr : r < x.length)
    (hpar : rep (par q) = rep (stLeafKey (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r))
    (hpos_q : sa[q]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (par q) + 1]?.getD 0 < x.length)
    (hpos_r : sa[r]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (stLeafKey (fun u =>
        (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r) + 1]?.getD 0 < x.length)
    (hch : x[sa[q]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (par q) + 1]?.getD 0]'hpos_q =
      x[sa[r]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (stLeafKey (fun u =>
        (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r) + 1]?.getD 0]'hpos_r) : False := by
  set T := x ++ [σ + 1]
  set w := fun u => (lcpArray T sa)[u + 1]?.getD 0
  change LCPTreeRepSpec w left right par rep x.length root at hs
  set p := rep (par q)
  have hlen : sa.length = x.length + 1 := by
    rw [hsa.length_eq, List.length_append, List.length_singleton]
  have hpar_lt := hs.hpar_lt q hq
  have hp_lt : p < x.length := hs.hrep_lt (par q) hpar_lt
  have hkr_lt : stLeafKey w r < x.length := stLeafKey_lt hr
  have hwp_lt_wq : w p < w q := by
    have hwp_le : w (par q) ≤ w q := by
      rcases hs.hpar_child q hq hq_ne with ⟨_, hL, hR⟩ | ⟨_, hL, hR⟩
      · have := lcpTreeL_le w q; have := le_lcpTreeR w x.length q
        have := le_lcpTreeR w x.length (par q)
        exact lcpTree_min_on_interval (w := w) (m := x.length) (k := par q) (j := q)
          (by omega) (by omega)
      · have := lcpTreeL_le w q; have := le_lcpTreeR w x.length q
        have := lcpTreeL_le w (par q)
        exact lcpTree_min_on_interval (w := w) (m := x.length) (k := par q) (j := q)
          (by omega) (by omega)
    have hne_w : w (par q) ≠ w q := fun heq => by
      have hrep_eq := (hs.hrep_step q hq hq_ne).1 heq.symm
      have hL_inc := hs.hrep_L (par q) hpar_lt
      have hR_inc := hs.hrep_R (par q) hpar_lt
      rw [← hrep_eq, hq_can] at hL_inc hR_inc
      rcases hs.hpar_child q hq hq_ne with ⟨_, _, hR⟩ | ⟨_, hL, _⟩
      · have := le_lcpTreeR w x.length (par q); omega
      · have := lcpTreeL_le w (par q); omega
    rw [hs.hrep_w (par q) hpar_lt]; omega
  have hq1_lt : q + 1 < x.length := by
    by_contra hge
    have hqe : q = x.length - 1 := by omega
    have hlast : w (x.length - 1) = 0 := by
      simp only [w]
      rw [List.getElem?_eq_getElem (by rw [length_lcpArray, hlen]; omega), Option.getD_some]
      have hidx : x.length - 1 + 1 = x.length := by omega
      simpa only [hidx] using st_lcp_last_zero (by omega) hchars hsa
    rw [hqe, hlast] at hwp_lt_wq; omega
  have hq_in_p : lcpTreeL w p ≤ q ∧ q + 1 ≤ lcpTreeR w x.length p + 1 := by
    have hL : lcpTreeL w p ≤ lcpTreeL w (par q) := hs.hrep_L (par q) hpar_lt
    have hR : lcpTreeR w x.length (par q) ≤ lcpTreeR w x.length p := hs.hrep_R (par q) hpar_lt
    have hLq := lcpTreeL_le w q; have hRq := le_lcpTreeR w x.length q
    have hLp := lcpTreeL_le w (par q); have hRp := le_lcpTreeR w x.length (par q)
    rcases hs.hpar_child q hq hq_ne with ⟨_, hLc, hRc⟩ | ⟨_, hLc, hRc⟩ <;> omega
  have hr_in_p : lcpTreeL w p ≤ r ∧ r ≤ lcpTreeR w x.length p + 1 := by
    have hkle : stLeafKey w r ≤ r := stLeafKey_le w r
    have hrle : r ≤ stLeafKey w r + 1 := le_stLeafKey_succ w r
    have hL := hs.hrep_L (stLeafKey w r) hkr_lt; rw [← hpar] at hL
    have hR := hs.hrep_R (stLeafKey w r) hkr_lt; rw [← hpar] at hR
    have hL0 := lcpTreeL_le w (stLeafKey w r); have hR0 := le_lcpTreeR w x.length (stLeafKey w r)
    omega
  have hwp_kr : w p = w (stLeafKey w r) := by
    rw [show p = rep (stLeafKey w r) from hpar]; exact hs.hrep_w _ hkr_lt
  have hpos_r' : sa[r]'(by omega) + w p < x.length := by
    rwa [show p = rep (stLeafKey w r) from hpar]
  have hch' : x[sa[q]'(by omega) + w p]'hpos_q = x[sa[r]'(by omega) + w p]'hpos_r' := by
    have hch0 : x[sa[q]'(by omega) + w p]'hpos_q =
        x[sa[r]'(by omega) + w (rep (stLeafKey w r))]'hpos_r := hch
    have hpar' : rep (stLeafKey w r) = p := hpar.symm
    exact hch0.trans (by congr 1; simp only [hpar'])
  by_cases hqr : q = r
  · -- Pick `r₀ = q + 1 ≠ r`! `w r = w q ≥ w p + 1` directly!!
    rw [← hqr] at hwp_kr
    have := (le_w_stLeafKey w q).1; omega
  · have hgap := st_lcp_ge_of_same_char hchars hsa hp_lt hq hr hqr hq_in_p.1
      (by change q ≤ lcpTreeR w x.length p + 1; omega)
      hr_in_p.1 hr_in_p.2 hpos_q hpos_r' hch'
    rcases lt_or_gt_of_ne hqr with hlt | hgt
    · have hw1 : w p + 1 ≤ w (r - 1) := hgap (r - 1) (by omega) (by omega)
      have := (le_w_stLeafKey w r).2 (by omega); omega
    · have hw1 : w p + 1 ≤ w r := hgap r (by omega) (by omega)
      have := (le_w_stLeafKey w r).1; omega

/-- No two distinct canonical internal children `q₁, q₂` of `p` share the same edge character. -/
theorem st_child_int_disj {x sa : List ℕ} {σ root q₁ q₂ : ℕ} {left right par rep : ℕ → ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa)
    (hs : LCPTreeRepSpec (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0)
      left right par rep x.length root)
    (hq₁ : q₁ < x.length) (hcan₁ : rep q₁ = q₁) (hne₁ : q₁ ≠ root)
    (hq₂ : q₂ < x.length) (hcan₂ : rep q₂ = q₂) (hne₂ : q₂ ≠ root)
    (hpar : rep (par q₁) = rep (par q₂))
    (hpos₁ : sa[q₁]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (par q₁) + 1]?.getD 0 < x.length)
    (hpos₂ : sa[q₂]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (par q₂) + 1]?.getD 0 < x.length)
    (hch : x[sa[q₁]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (par q₁) + 1]?.getD 0]'hpos₁ =
      x[sa[q₂]'(by rw [hsa.length_eq]; simp; omega) +
      (lcpArray (x ++ [σ + 1]) sa)[rep (par q₂) + 1]?.getD 0]'hpos₂) :
    q₁ = q₂ := by
  set w := fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0
  change LCPTreeRepSpec w left right par rep x.length root at hs
  set p := rep (par q₁)
  have hlen : sa.length = x.length + 1 := by
    rw [hsa.length_eq, List.length_append, List.length_singleton]
  have hp_lt : p < x.length := hs.hrep_lt (par q₁) (hs.hpar_lt q₁ hq₁)
  have hchild_props : ∀ q, q < x.length → rep q = q → q ≠ root → rep (par q) = p →
      w p < w q ∧ w (par q) = w p ∧ lcpTreeL w p ≤ q ∧ q ≤ lcpTreeR w x.length p + 1 := by
    intro q hq hcan hne hrep
    have hplt := hs.hpar_lt q hq
    have hwp_eq : w (par q) = w p := by rw [← hrep, hs.hrep_w (par q) hplt]
    have hwp_le : w (par q) ≤ w q := by
      rcases hs.hpar_child q hq hne with ⟨_, hL, hR⟩ | ⟨_, hL, hR⟩
      · have := lcpTreeL_le w q; have := le_lcpTreeR w x.length q
        have := le_lcpTreeR w x.length (par q)
        exact lcpTree_min_on_interval (w := w) (m := x.length) (k := par q) (j := q)
          (by omega) (by omega)
      · have := lcpTreeL_le w q; have := le_lcpTreeR w x.length q
        have := lcpTreeL_le w (par q)
        exact lcpTree_min_on_interval (w := w) (m := x.length) (k := par q) (j := q)
          (by omega) (by omega)
    have hne_w : w (par q) ≠ w q := fun heq => by
      have hrep_eq := (hs.hrep_step q hq hne).1 heq.symm
      have hL_inc := hs.hrep_L (par q) hplt; have hR_inc := hs.hrep_R (par q) hplt
      rw [← hrep_eq, hcan] at hL_inc hR_inc
      rcases hs.hpar_child q hq hne with ⟨_, _, hR⟩ | ⟨_, hL, _⟩
      · have := le_lcpTreeR w x.length (par q); omega
      · have := lcpTreeL_le w (par q); omega
    have hL := hs.hrep_L (par q) hplt; rw [hrep] at hL
    have hR := hs.hrep_R (par q) hplt; rw [hrep] at hR
    have hLq := lcpTreeL_le w q; have hRq := le_lcpTreeR w x.length q
    have hLp := lcpTreeL_le w (par q); have hRp := le_lcpTreeR w x.length (par q)
    refine ⟨by omega, hwp_eq, ?_, ?_⟩
    · rcases hs.hpar_child q hq hne with ⟨_, hLc, hRc⟩ | ⟨_, hLc, hRc⟩ <;> omega
    · rcases hs.hpar_child q hq hne with ⟨_, hLc, hRc⟩ | ⟨_, hLc, hRc⟩ <;> omega
  have h1 := hchild_props q₁ hq₁ hcan₁ hne₁ rfl
  have h2 := hchild_props q₂ hq₂ hcan₂ hne₂ hpar.symm
  have hord : ∀ a b, a < x.length → rep a = a → a ≠ root → rep (par a) = p →
      b < x.length → rep b = b → b ≠ root → rep (par b) = p → a < b →
      (∀ k, a ≤ k → k < b → w p + 1 ≤ w k) → False := by
    intro a b ha hcana hnea hpa hb hcanb hneb hpb hab hgap
    have ha_p := hchild_props a ha hcana hnea hpa
    have hb_p := hchild_props b hb hcanb hneb hpb
    have hRa_lt_b : lcpTreeR w x.length a + 1 ≤ b → False := fun hle => by
      have hR_le_wp : w (lcpTreeR w x.length a + 1) ≤ w p := by
        rcases hs.hpar_child a ha hnea with ⟨_, _, hRc⟩ | ⟨_, _, hRc⟩
        · rw [hRc]; omega
        · have hsucc := lcpTreeR_spec_succ (w := w) (m := x.length) (hs.hpar_lt a ha) (by omega)
          rw [hRc] at hsucc; omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hR_le_wp; omega
      · have := hgap (lcpTreeR w x.length a + 1) (by have := le_lcpTreeR w x.length a; omega) hlt
        omega
    have hRa_not_le : ¬ lcpTreeR w x.length a + 1 ≤ b := hRa_lt_b
    have hb_le_Ra : b ≤ lcpTreeR w x.length a := by omega
    have hwa_le_wb : w a ≤ w b :=
      lcpTree_min_on_interval (w := w) (m := x.length) (k := a) (j := b)
        (by have := lcpTreeL_le w a; omega) hb_le_Ra
    by_cases hLb : lcpTreeL w b ≤ a
    · have hwb_le_wa : w b ≤ w a :=
        lcpTree_min_on_interval (w := w) (m := x.length) (k := b) (j := a) hLb
          (by have := le_lcpTreeR w x.length b; omega)
      have heq := canon_eq_of_mem_same_weight hs ha hcana hb hcanb (by omega)
        (lcpTreeL_le w a) (le_lcpTreeR w x.length a) hLb
        (by have := le_lcpTreeR w x.length b; omega)
      omega
    · rcases hs.hpar_child b hb hneb with ⟨_, hLb_eq, hRb_eq⟩ | ⟨_, hLb_eq, _⟩
      · have hpred_p := lcpTreeL_spec_pred (w := w) (k := par b) (by omega)
        rw [hLb_eq] at hpred_p
        have hge_a := lcpTree_min_on_interval (w := w) (m := x.length) (k := a)
          (j := lcpTreeL w b - 1) (by have := lcpTreeL_le w a; omega)
          (by have := lcpTreeL_le w b; omega)
        omega
      · have hge_a := lcpTree_min_on_interval (w := w) (m := x.length) (k := a) (j := par b)
          (by have := lcpTreeL_le w a; omega) (by have := lcpTreeL_le w b; omega)
        omega
  by_contra hne
  have hpos₂' : sa[q₂]'(by omega) + w p < x.length := by rwa [show p = rep (par q₂) from hpar]
  have hch' : x[sa[q₁]'(by omega) + w p]'hpos₁ = x[sa[q₂]'(by omega) + w p]'hpos₂' := by
    have hch0 : x[sa[q₁]'(by omega) + w p]'hpos₁ =
        x[sa[q₂]'(by omega) + w (rep (par q₂))]'hpos₂ := hch
    have hpar' : rep (par q₂) = p := hpar.symm
    exact hch0.trans (by congr 1; simp only [hpar'])
  have hgap := st_lcp_ge_of_same_char hchars hsa hp_lt hq₁ hq₂ hne h1.2.2.1 h1.2.2.2
    h2.2.2.1 h2.2.2.2 hpos₁ hpos₂' hch'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hord q₁ q₂ hq₁ hcan₁ hne₁ rfl hq₂ hcan₂ hne₂ hpar.symm hlt
      (fun k hk1 hk2 => hgap k (by omega) (by omega))
  · exact hord q₂ q₁ hq₂ hcan₂ hne₂ hpar.symm hq₁ hcan₁ hne₁ rfl hgt
      (fun k hk1 hk2 => hgap k (by omega) (by omega))

/-! ## Pass 1: Reverse-Postorder `par` / `rep` Computation (`stParRepProg`) -/

private def stParRepChild (p : (STBuildArgs × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let a := p.1.1; let u := p.1.2.1; let wu := p.1.2.2; let ru := p.2.1; let c := p.2.2
  if c < a.n then do
    let wc ← Memory.read (a.wsBase + 3 * a.n + 6 + c)
    Memory.write (a.wsBase + 7 * a.n + 6 + c) u
    Memory.write (a.wsBase + 8 * a.n + 6 + c) (if wc = wu then ru else c)
  else pure ()

private theorem memoryCost_stParRepChild_le (a : STBuildArgs) (u wu ru c : ℕ) (st : Memory.State) :
    memoryCost (stParRepChild ((a, u, wu), (ru, c))) st ≤ 3 := by
  unfold stParRepChild; dsimp only
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_write, memoryCost_write]
  · rw [memoryCost_pure]; omega

private theorem frontier_stParRepChild (a : STBuildArgs) (u wu ru c : ℕ) (st : Memory.State) :
    ((Memory.spec 0).clientState st (stParRepChild ((a, u, wu), (ru, c)))).frontier =
      st.frontier := by
  unfold stParRepChild; dsimp only
  by_cases hc : c < a.n
  · rw [ite_eq_left hc, clientState_bind_read, clientState_bind_write, clientState_write]
  · rw [ite_eq_right hc, clientState_pure]

private theorem mem_stParRepChild_outside (a : STBuildArgs) (u wu ru c : ℕ) (st : Memory.State)
    {addr : ℕ} (ha : addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) :
    ((Memory.spec 0).clientState st (stParRepChild ((a, u, wu), (ru, c)))).mem addr =
      st.mem addr := by
  unfold stParRepChild; dsimp only
  by_cases hc : c < a.n
  · rw [ite_eq_left hc, clientState_bind_read, clientState_bind_write, clientState_write]
    dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [ite_eq_right hc, clientState_pure]

private def stParRepStep (p : STBuildArgs × ℕ) : Memory.Prog ℕ := do
  let a := p.1; let step := p.2
  let u ← Memory.read (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step))
  let wu ← Memory.read (a.wsBase + 3 * a.n + 6 + u)
  let ru ← Memory.read (a.wsBase + 8 * a.n + 6 + u)
  let lc ← Memory.read (a.wsBase + 4 * a.n + 6 + u)
  stParRepChild ((a, u, wu), (ru, lc))
  let rc ← Memory.read (a.wsBase + 5 * a.n + 6 + u)
  stParRepChild ((a, u, wu), (ru, rc))
  pure (step + 1)

/-- Reverse-postorder pass computing `par[0..n)` at `wsBase + 7*n + 6` and canonical `rep[0..n)`
at `wsBase + 8*n + 6` from `w = lcp[1..n+1)`, `left`, `right`, `pop`, and `root`. -/
def stParRepProg (p : STBuildArgs × ℕ) : Memory.Prog Unit := do
  let a := p.1; let root := p.2
  Memory.write (a.wsBase + 7 * a.n + 6 + root) root
  Memory.write (a.wsBase + 8 * a.n + 6 + root) root
  let _ ← iterate stParRepStep a a.n 0
  pure ()

/-- Specification of `stParRepProg`: produces `LCPTreeRepSpec` in `≤ 11 * a.n + 2` memory ops. -/
theorem stParRepProg_spec {a : STBuildArgs} {root : ℕ} {s : Memory.State}
    (hn : 1 ≤ a.n)
    (hroot_lt : root < a.n)
    (hroot_L : lcpTreeL (fun k => s.mem (a.wsBase + 3 * a.n + 6 + k)) root = 0)
    (hroot_R : lcpTreeR (fun k => s.mem (a.wsBase + 3 * a.n + 6 + k)) a.n root + 1 = a.n)
    (hpop_lt : ∀ p < a.n, s.mem (a.wsBase + 6 * a.n + 6 + p) < a.n)
    (hpop_inj : ∀ p₁ < a.n, ∀ p₂ < a.n,
      s.mem (a.wsBase + 6 * a.n + 6 + p₁) = s.mem (a.wsBase + 6 * a.n + 6 + p₂) → p₁ = p₂)
    (hpop_surj : ∀ k < a.n, ∃ p < a.n, s.mem (a.wsBase + 6 * a.n + 6 + p) = k)
    (hleft : ∀ k < a.n,
      s.mem (a.wsBase + 4 * a.n + 6 + k) ≤ a.n ∧
      (s.mem (a.wsBase + 4 * a.n + 6 + k) = a.n →
        lcpTreeL (fun j => s.mem (a.wsBase + 3 * a.n + 6 + j)) k = k) ∧
      (s.mem (a.wsBase + 4 * a.n + 6 + k) < a.n →
        (∃ p < a.n, s.mem (a.wsBase + 6 * a.n + 6 + p) = s.mem (a.wsBase + 4 * a.n + 6 + k) ∧
          ∀ q < a.n, s.mem (a.wsBase + 6 * a.n + 6 + q) = k → p < q) ∧
        lcpTreeL (fun j => s.mem (a.wsBase + 3 * a.n + 6 + j)) k =
          lcpTreeL (fun j => s.mem (a.wsBase + 3 * a.n + 6 + j))
            (s.mem (a.wsBase + 4 * a.n + 6 + k)) ∧
        lcpTreeR (fun j => s.mem (a.wsBase + 3 * a.n + 6 + j)) a.n
            (s.mem (a.wsBase + 4 * a.n + 6 + k)) + 1 = k))
    (hright : ∀ p < a.n,
      let k := s.mem (a.wsBase + 6 * a.n + 6 + p)
      s.mem (a.wsBase + 5 * a.n + 6 + k) ≤ a.n ∧
      (s.mem (a.wsBase + 5 * a.n + 6 + k) = a.n →
        lcpTreeR (fun j => s.mem (a.wsBase + 3 * a.n + 6 + j)) a.n k = k) ∧
      (s.mem (a.wsBase + 5 * a.n + 6 + k) < a.n →
        (∃ q < p, s.mem (a.wsBase + 6 * a.n + 6 + q) = s.mem (a.wsBase + 5 * a.n + 6 + k)) ∧
        lcpTreeL (fun j => s.mem (a.wsBase + 3 * a.n + 6 + j))
            (s.mem (a.wsBase + 5 * a.n + 6 + k)) = k + 1 ∧
        lcpTreeR (fun j => s.mem (a.wsBase + 3 * a.n + 6 + j)) a.n k =
          lcpTreeR (fun j => s.mem (a.wsBase + 3 * a.n + 6 + j)) a.n
            (s.mem (a.wsBase + 5 * a.n + 6 + k)))) :
    let s' := (Memory.spec 0).clientState s (stParRepProg (a, root))
    LCPTreeRepSpec
      (fun k => s.mem (a.wsBase + 3 * a.n + 6 + k))
      (fun k => s.mem (a.wsBase + 4 * a.n + 6 + k))
      (fun k => s.mem (a.wsBase + 5 * a.n + 6 + k))
      (fun k => s'.mem (a.wsBase + 7 * a.n + 6 + k))
      (fun k => s'.mem (a.wsBase + 8 * a.n + 6 + k))
      a.n root ∧
    (∀ addr, (addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (stParRepProg (a, root)) s ≤ 11 * a.n + 2 := by
  set w := fun k => s.mem (a.wsBase + 3 * a.n + 6 + k)
  set left := fun k => s.mem (a.wsBase + 4 * a.n + 6 + k)
  set right := fun k => s.mem (a.wsBase + 5 * a.n + 6 + k)
  set pop := fun p => s.mem (a.wsBase + 6 * a.n + 6 + p)
  change ∀ p < a.n, pop p < a.n at hpop_lt
  change ∀ p₁ < a.n, ∀ p₂ < a.n, pop p₁ = pop p₂ → p₁ = p₂ at hpop_inj
  change ∀ k < a.n, ∃ p < a.n, pop p = k at hpop_surj
  change ∀ k < a.n, left k ≤ a.n ∧ (left k = a.n → lcpTreeL w k = k) ∧
    (left k < a.n → (∃ p < a.n, pop p = left k ∧ ∀ q < a.n, pop q = k → p < q) ∧
      lcpTreeL w k = lcpTreeL w (left k) ∧ lcpTreeR w a.n (left k) + 1 = k) at hleft
  change ∀ p < a.n, right (pop p) ≤ a.n ∧ (right (pop p) = a.n → lcpTreeR w a.n (pop p) = pop p) ∧
    (right (pop p) < a.n → (∃ q < p, pop q = right (pop p)) ∧
      lcpTreeL w (right (pop p)) = pop p + 1 ∧
      lcpTreeR w a.n (pop p) = lcpTreeR w a.n (right (pop p))) at hright
  have hright_k : ∀ k < a.n, right k ≤ a.n ∧ (right k = a.n → lcpTreeR w a.n k = k) ∧
      (right k < a.n →
        lcpTreeL w (right k) = k + 1 ∧ lcpTreeR w a.n k = lcpTreeR w a.n (right k)) :=
    fun k hk => by
      obtain ⟨p, hp, hpk⟩ := hpop_surj k hk
      have hr := hright p hp
      rw [hpk] at hr
      exact ⟨hr.1, hr.2.1, fun hlt => ⟨(hr.2.2 hlt).2.1, (hr.2.2 hlt).2.2⟩⟩
  have ⟨hno_root, hlr_ne, hl_inj, hr_inj, hlr_disj, hex_par⟩ := lcpTree_parent_unique
    hroot_lt hroot_L hroot_R
    (fun k hk => ⟨(hleft k hk).1, (hleft k hk).2.1, fun h => ⟨(hleft k hk).2.2 h |>.2.1,
      (hleft k hk).2.2 h |>.2.2⟩⟩)
    hright_k hpop_lt hpop_inj hpop_surj
    (fun k hk h => (hleft k hk).2.2 h |>.1)
    (fun p hp h => (hright p hp).2.2 h |>.1)
  let InitAt : ℕ → ℕ → Prop := fun step v =>
    v = root ∨ ∃ k < step, v = left (pop (a.n - 1 - k)) ∨ v = right (pop (a.n - 1 - k))
  let Inv : ℕ → Memory.State → Prop := fun step t =>
    t.frontier = s.frontier ∧
    (∀ addr, (addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) →
      t.mem addr = s.mem addr) ∧
    t.mem (a.wsBase + 7 * a.n + 6 + root) = root ∧
    t.mem (a.wsBase + 8 * a.n + 6 + root) = root ∧
    ∀ v < a.n, InitAt step v →
      let pv := t.mem (a.wsBase + 7 * a.n + 6 + v)
      let rv := t.mem (a.wsBase + 8 * a.n + 6 + v)
      pv < a.n ∧ rv < a.n ∧ InitAt step pv ∧ InitAt step rv ∧
      t.mem (a.wsBase + 8 * a.n + 6 + rv) = rv ∧
      w rv = w v ∧ lcpTreeL w rv ≤ lcpTreeL w v ∧ lcpTreeR w a.n v ≤ lcpTreeR w a.n rv ∧
      (v ≠ root →
        ((v = left pv ∧ lcpTreeL w pv = lcpTreeL w v ∧ lcpTreeR w a.n v + 1 = pv) ∨
         (v = right pv ∧ lcpTreeL w v = pv + 1 ∧ lcpTreeR w a.n pv = lcpTreeR w a.n v)) ∧
        (w v = w pv → rv = t.mem (a.wsBase + 8 * a.n + 6 + pv)) ∧
        (w pv < w v → rv = v))
  have hinit_mono : ∀ {step x}, InitAt step x → InitAt (step + 1) x := fun h =>
    h.elim Or.inl fun ⟨k, hk, hch⟩ => Or.inr ⟨k, by omega, hch⟩
  have hchild_upd : ∀ {step u c : ℕ} {t : Memory.State} (hstep : step < a.n)
      (hu_eq : u = pop (a.n - 1 - step)) (hc_lt : c < a.n)
      (hch : (c = left u ∧ lcpTreeL w u = lcpTreeL w c ∧ lcpTreeR w a.n c + 1 = u) ∨
             (c = right u ∧ lcpTreeL w c = u + 1 ∧ lcpTreeR w a.n u = lcpTreeR w a.n c))
      (hnot_init : ¬ InitAt step c) (hc_ne_root : c ≠ root)
      (hu_lt : u < a.n)
      (hru_lt : t.mem (a.wsBase + 8 * a.n + 6 + u) < a.n)
      (hru_idem : t.mem (a.wsBase + 8 * a.n + 6 + t.mem (a.wsBase + 8 * a.n + 6 + u)) =
        t.mem (a.wsBase + 8 * a.n + 6 + u))
      (hru_w : w (t.mem (a.wsBase + 8 * a.n + 6 + u)) = w u)
      (hru_L : lcpTreeL w (t.mem (a.wsBase + 8 * a.n + 6 + u)) ≤ lcpTreeL w u)
      (hru_R : lcpTreeR w a.n u ≤ lcpTreeR w a.n (t.mem (a.wsBase + 8 * a.n + 6 + u)))
      (hru_ne_c : t.mem (a.wsBase + 8 * a.n + 6 + u) ≠ c)
      (hu_ne_c : u ≠ c),
      let rNew := if w c = w u then t.mem (a.wsBase + 8 * a.n + 6 + u) else c
      let mem' := Function.update
        (Function.update t.mem (a.wsBase + 7 * a.n + 6 + c) u)
        (a.wsBase + 8 * a.n + 6 + c) rNew
      mem' (a.wsBase + 7 * a.n + 6 + c) = u ∧
      mem' (a.wsBase + 8 * a.n + 6 + c) = rNew ∧
      rNew < a.n ∧ mem' (a.wsBase + 8 * a.n + 6 + rNew) = rNew ∧
      w rNew = w c ∧ lcpTreeL w rNew ≤ lcpTreeL w c ∧ lcpTreeR w a.n c ≤ lcpTreeR w a.n rNew ∧
      (w c = w u → rNew = mem' (a.wsBase + 8 * a.n + 6 + u)) ∧
      (w u < w c → rNew = c) := by
    intro step u c t _ _ hc_lt hch _ _ hu_lt hru_lt hru_idem hru_w hru_L hru_R hru_ne_c hu_ne_c
      rNew mem'
    have hp_c : mem' (a.wsBase + 7 * a.n + 6 + c) = u := by
      dsimp only [mem']; rw [Function.update_of_ne (by omega), Function.update_self]
    have hr_c : mem' (a.wsBase + 8 * a.n + 6 + c) = rNew := by
      dsimp only [mem']; rw [Function.update_self]
    have hr_u : mem' (a.wsBase + 8 * a.n + 6 + u) = t.mem (a.wsBase + 8 * a.n + 6 + u) := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hwu_le_wc : w u ≤ w c := by
      rcases hch with ⟨_, hL, hR⟩ | ⟨_, hL, hR⟩
      · have := lcpTreeL_le w c; have := le_lcpTreeR w a.n c; have := le_lcpTreeR w a.n u
        exact lcpTree_min_on_interval (w := w) (m := a.n) (k := u) (j := c) (by omega) (by omega)
      · have := lcpTreeL_le w c; have := le_lcpTreeR w a.n c; have := lcpTreeL_le w u
        exact lcpTree_min_on_interval (w := w) (m := a.n) (k := u) (j := c) (by omega) (by omega)
    have hLc_ge : lcpTreeL w u ≤ lcpTreeL w c := by
      rcases hch with ⟨_, hL, _⟩ | ⟨_, hL, _⟩
      · omega
      · have := lcpTreeL_le w u; omega
    have hRc_le : lcpTreeR w a.n c ≤ lcpTreeR w a.n u := by
      rcases hch with ⟨_, _, hR⟩ | ⟨_, _, hR⟩
      · have := le_lcpTreeR w a.n u; omega
      · omega
    refine ⟨hp_c, hr_c, ?_, ?_, ?_, ?_, ?_,
      fun heq => by dsimp only [rNew]; rw [ite_eq_left heq, hr_u],
      fun hlt => by dsimp only [rNew]; rw [ite_eq_right (by omega)]⟩
    · dsimp only [rNew]; split_ifs <;> omega
    · dsimp only [rNew]; split_ifs with heq
      · dsimp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hru_idem]
      · dsimp only [mem']; rw [Function.update_self]; dsimp only [rNew]; rw [ite_eq_right heq]
    · dsimp only [rNew]; split_ifs with heq
      · exact hru_w.trans heq.symm
      · rfl
    · dsimp only [rNew]; split_ifs
      · exact le_trans hru_L hLc_ge
      · exact le_rfl
    · dsimp only [rNew]; split_ifs
      · exact le_trans hRc_le hru_R
      · exact le_rfl
  have hstep_pres : ∀ step t, step < a.n → Inv step t →
      (Memory.spec 0).clientResult t (stParRepStep (a, step)) = step + 1 ∧
      Inv (step + 1) ((Memory.spec 0).clientState t (stParRepStep (a, step))) ∧
      memoryCost (stParRepStep (a, step)) t ≤ 11 := by
    intro step t hstep ⟨hfr, hpres, hrt_p, hrt_r, hinv⟩
    set u := pop (a.n - 1 - step)
    have hu_lt : u < a.n := hpop_lt _ (by omega)
    have hu_init : InitAt step u := by
      by_cases hur : u = root
      · exact Or.inl hur
      · obtain ⟨par_u, hpu_lt, hch_u, hpop_lt_u⟩ := hex_par u hu_lt hur
        obtain ⟨idx_p, hidx_p, hpop_p⟩ := hpop_surj par_u hpu_lt
        have hlt_idx := hpop_lt_u (a.n - 1 - step) (by omega) rfl idx_p hidx_p hpop_p
        refine Or.inr ⟨a.n - 1 - idx_p, by omega, ?_⟩
        rwa [show a.n - 1 - (a.n - 1 - idx_p) = idx_p by omega, hpop_p]
    have hiu := hinv u hu_lt hu_init
    set ru := t.mem (a.wsBase + 8 * a.n + 6 + u)
    have hru_lt : ru < a.n := hiu.2.1
    have hru_init : InitAt step ru := hiu.2.2.2.1
    have hru_idem : t.mem (a.wsBase + 8 * a.n + 6 + ru) = ru := hiu.2.2.2.2.1
    have hru_w : w ru = w u := hiu.2.2.2.2.2.1
    have hru_L : lcpTreeL w ru ≤ lcpTreeL w u := hiu.2.2.2.2.2.2.1
    have hru_R : lcpTreeR w a.n u ≤ lcpTreeR w a.n ru := hiu.2.2.2.2.2.2.2.1
    have hpop_t : t.mem (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step)) = u :=
      hpres _ (by omega)
    have hwu_t : t.mem (a.wsBase + 3 * a.n + 6 + u) = w u := hpres _ (by omega)
    have hlc_t : t.mem (a.wsBase + 4 * a.n + 6 + u) = left u := hpres _ (by omega)
    have hrc_t : t.mem (a.wsBase + 5 * a.n + 6 + u) = right u := hpres _ (by omega)
    have hnot_init_child : ∀ c, c < a.n → (c = left u ∨ c = right u) → ¬ InitAt step c := by
      intro c hc hcu hci
      rcases hci with rfl | ⟨k, hk, hck⟩
      · rcases hcu with h | h
        · exact (hno_root u hu_lt).1 h.symm
        · exact (hno_root u hu_lt).2 h.symm
      · have hne_u : pop (a.n - 1 - k) ≠ u := fun heq => by
          have := hpop_inj (a.n - 1 - k) (by omega) (a.n - 1 - step) (by omega) heq; omega
        rcases hcu with h1 | h1 <;> rcases hck with h2 | h2
        · exact hne_u (hl_inj _ (hpop_lt _ (by omega)) u hu_lt (h2.symm.trans h1) (h2 ▸ hc))
        · exact hlr_disj u hu_lt _ (hpop_lt _ (by omega)) (h1 ▸ hc) (h1.symm.trans h2)
        · exact hlr_disj _ (hpop_lt _ (by omega)) u hu_lt (h2 ▸ hc) (h2.symm.trans h1)
        · exact hne_u (hr_inj _ (hpop_lt _ (by omega)) u hu_lt (h2.symm.trans h1) (h2 ▸ hc))
    have hne_from_u : ∀ c, c < a.n → (c = left u ∨ c = right u) → c ≠ u ∧ c ≠ ru ∧ c ≠ root := by
      intro c hc hcu
      refine ⟨?_, ?_, ?_⟩
      · rcases hcu with rfl | rfl
        · have := (hleft u hu_lt).2.2 hc |>.2.2; have := le_lcpTreeR w a.n (left u); omega
        · have := (hright_k u hu_lt).2.2 hc |>.1; have := lcpTreeL_le w (right u); omega
      · intro hcr
        have hpos_ru_lt : ∀ p1 < a.n, pop p1 = c → ∀ p2 < a.n, pop p2 = u → p1 < p2 := by
          intro p1 hp1 h1 p2 hp2 h2
          rcases hcu with rfl | rfl
          · obtain ⟨p', hp', hpp', hlt'⟩ := (hleft u hu_lt).2.2 hc |>.1
            have : p1 = p' := hpop_inj p1 hp1 p' hp' (h1.trans hpp'.symm)
            rw [this]; exact hlt' p2 hp2 h2
          · obtain ⟨q', hq', hqq'⟩ := (hright p2 hp2).2.2 (by rw [h2]; exact hc) |>.1
            rw [h2] at hqq'
            have : p1 = q' := hpop_inj p1 hp1 q' (by omega) (h1.trans hqq'.symm)
            omega
        have hru_L_eq := hru_L; have hru_R_eq := hru_R
        rw [← hcr] at hru_L_eq hru_R_eq
        rcases hcu with rfl | rfl
        · have := (hleft u hu_lt).2.2 hc |>.2.2; have := le_lcpTreeR w a.n u; omega
        · have := (hright_k u hu_lt).2.2 hc |>.1; have := lcpTreeL_le w u; omega
      · rcases hcu with rfl | rfl
        · exact (hno_root u hu_lt).1
        · exact (hno_root u hu_lt).2
    -- Prove intermediate state after optional left-child update, then right-child update
    have hmc_step : memoryCost (stParRepStep (a, step)) t ≤ 11 := by
      unfold stParRepStep; dsimp only
      refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stParRepChild_le a _ _ _ _ _) fun _ _ =>
        memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stParRepChild_le a _ _ _ _ _) fun _ _ =>
        (memoryCost_pure _ _).le
    have hstep_res : (Memory.spec 0).clientResult t (stParRepStep (a, step)) = step + 1 := by
      unfold stParRepStep; dsimp only
      rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, clientResult_bind, clientResult_bind_read, clientResult_bind,
        clientResult_pure]
    -- Apply left-child and right-child updates cleanly via `applyChild` helper
    let applyChild : ℕ → Memory.State → Memory.State := fun c st =>
      if c < a.n then
        let rNew := if w c = w u then ru else c
        ⟨Function.update (Function.update st.mem (a.wsBase + 7 * a.n + 6 + c) u)
          (a.wsBase + 8 * a.n + 6 + c) rNew, st.frontier⟩
      else st
    have hst_eq : (Memory.spec 0).clientState t (stParRepStep (a, step)) =
        applyChild (right u) (applyChild (left u) t) := by
      unfold stParRepStep; dsimp only
      rw [clientState_bind_read, hpop_t, clientState_bind_read, hwu_t,
        clientState_bind_read, clientState_bind_read, hlc_t]
      set t1 := applyChild (left u) t
      have ht1_eq : (Memory.spec 0).clientState t (stParRepChild ((a, u, w u), (ru, left u))) =
          t1 := by
        unfold stParRepChild; dsimp only [t1, applyChild]
        by_cases hlc : left u < a.n
        · rw [ite_eq_left hlc, ite_eq_left hlc, clientState_bind_read,
            hpres _ (by omega), clientState_bind_write, clientState_write]
        · rw [ite_eq_right hlc, ite_eq_right hlc, clientState_pure]
      rw [clientState_bind, ht1_eq]
      have ht1_pres : ∀ addr, (addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) →
          t1.mem addr = s.mem addr := fun addr haddr => by
        by_cases hlc : left u < a.n
        · simp only [t1, applyChild, hlc, ↓reduceIte]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hpres addr haddr
        · simp only [t1, applyChild, hlc, ↓reduceIte]; exact hpres addr haddr
      rw [clientState_bind_read, ht1_pres _ (by omega)]
      have ht2_eq : (Memory.spec 0).clientState t1 (stParRepChild ((a, u, w u), (ru, right u))) =
          applyChild (right u) t1 := by
        unfold stParRepChild; dsimp only [applyChild]
        by_cases hrc : right u < a.n
        · rw [ite_eq_left hrc, ite_eq_left hrc, clientState_bind_read,
            ht1_pres _ (by omega), clientState_bind_write, clientState_write]
        · rw [ite_eq_right hrc, ite_eq_right hrc, clientState_pure]
      rw [clientState_bind, ht2_eq, clientState_pure]
    refine ⟨hstep_res, ?_, hmc_step⟩
    rw [hst_eq]
    set t1 := applyChild (left u) t
    set t2 := applyChild (right u) t1
    have hfr2 : t2.frontier = s.frontier := by
      dsimp only [t2, t1, applyChild]; split_ifs <;> exact hfr
    have hpres2 : ∀ addr, (addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) →
        t2.mem addr = s.mem addr := fun addr ha => by
      by_cases hlc : left u < a.n <;> by_cases hrc : right u < a.n <;>
        simp only [t2, t1, applyChild, hlc, hrc, ↓reduceIte]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres addr ha
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres addr ha
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres addr ha
      · exact hpres addr ha
    have hne_c : ∀ v < a.n, InitAt step v →
        (left u < a.n → v ≠ left u) ∧ (right u < a.n → v ≠ right u) := fun v hv hvi =>
      ⟨fun hl heq => hnot_init_child (left u) hl (Or.inl rfl) (heq ▸ hvi),
       fun hr heq => hnot_init_child (right u) hr (Or.inr rfl) (heq ▸ hvi)⟩
    have hpres_old : ∀ v < a.n, InitAt step v →
        t2.mem (a.wsBase + 7 * a.n + 6 + v) = t.mem (a.wsBase + 7 * a.n + 6 + v) ∧
        t2.mem (a.wsBase + 8 * a.n + 6 + v) = t.mem (a.wsBase + 8 * a.n + 6 + v) := by
      intro v hv hvi
      have ⟨hnl, hnr⟩ := hne_c v hv hvi
      by_cases hlc : left u < a.n <;> by_cases hrc : right u < a.n
      · have := hnl hlc; have := hnr hrc
        simp only [t2, t1, applyChild, hlc, hrc, ↓reduceIte]
        exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
          by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
      · have := hnl hlc
        simp only [t2, t1, applyChild, hlc, hrc, ↓reduceIte]
        exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
          by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
      · have := hnr hrc
        simp only [t2, t1, applyChild, hlc, hrc, ↓reduceIte]
        exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
          by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
      · simp only [t2, t1, applyChild, hlc, hrc, ↓reduceIte, and_self]
    have hrt_upd := hpres_old root hroot_lt (Or.inl rfl)
    refine ⟨hfr2, hpres2, hrt_upd.1.trans hrt_p, hrt_upd.2.trans hrt_r, fun v hv hvi => ?_⟩
    by_cases hold : InitAt step v
    · have hvp := hpres_old v hv hold
      have hiv := hinv v hv hold
      set pv := t.mem (a.wsBase + 7 * a.n + 6 + v)
      set rv := t.mem (a.wsBase + 8 * a.n + 6 + v)
      have hpv_lt : pv < a.n := hiv.1
      have hrv_lt : rv < a.n := hiv.2.1
      have hpv_init : InitAt step pv := hiv.2.2.1
      have hrv_init : InitAt step rv := hiv.2.2.2.1
      have hrv_p := hpres_old rv hrv_lt hrv_init
      have hpv_p := hpres_old pv hpv_lt hpv_init
      dsimp only
      rw [hvp.1, hvp.2, hrv_p.2, hpv_p.2]
      exact ⟨hpv_lt, hrv_lt, hinit_mono hpv_init, hinit_mono hrv_init, hiv.2.2.2.2⟩
    · have hv_ch : v = left u ∨ v = right u := by
        rcases hvi with rfl | ⟨k, hk, hch⟩
        · exact absurd (Or.inl rfl) hold
        · by_cases hks : k = step
          · subst hks; exact hch
          · exact absurd (Or.inr ⟨k, by omega, hch⟩) hold
      have hne_u := hne_from_u v hv hv_ch
      have hu_p := hpres_old u hu_lt hu_init
      have hru_p := hpres_old ru hru_lt hru_init
      rcases hv_ch with hvl | hvr
      · have hlc_lt : left u < a.n := hvl ▸ hv
        have hch_l : (v = left u ∧ lcpTreeL w u = lcpTreeL w v ∧ lcpTreeR w a.n v + 1 = u) ∨
            (v = right u ∧ lcpTreeL w v = u + 1 ∧ lcpTreeR w a.n u = lcpTreeR w a.n v) := by
          have hl := (hleft u hu_lt).2.2 hlc_lt
          exact Or.inl ⟨hvl, hvl ▸ hl.2.1, hvl ▸ hl.2.2⟩
        have hupd := hchild_upd (t := t) hstep rfl hv hch_l hold hne_u.2.2 hu_lt hru_lt hru_idem
          hru_w hru_L hru_R hne_u.2.1.symm hne_u.1.symm
        have ht1_def : t1.mem = Function.update
            (Function.update t.mem (a.wsBase + 7 * a.n + 6 + v) u)
            (a.wsBase + 8 * a.n + 6 + v) (if w v = w u then ru else v) := by
          dsimp only [t1, applyChild]; rw [ite_eq_left hlc_lt, ← hvl]
        have hne_lr : right u < a.n → v ≠ right u := fun hrc => by
          rw [hvl]; exact hlr_ne u hu_lt hlc_lt hrc
        have hpres_t2 : ∀ x, x < a.n → (right u < a.n → x ≠ right u) →
            t2.mem (a.wsBase + 7 * a.n + 6 + x) = t1.mem (a.wsBase + 7 * a.n + 6 + x) ∧
            t2.mem (a.wsBase + 8 * a.n + 6 + x) = t1.mem (a.wsBase + 8 * a.n + 6 + x) := by
          intro x hx hxr
          by_cases hrc : right u < a.n
          · have := hxr hrc
            simp only [t2, applyChild, hrc, ↓reduceIte]
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
              by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
          · simp only [t2, applyChild, hrc, ↓reduceIte, and_self]
        have hv_t2 := hpres_t2 v hv hne_lr
        set rNew := if w v = w u then ru else v
        have hrNew_ne : right u < a.n → rNew ≠ right u := fun hrc => by
          dsimp only [rNew]; split_ifs
          · exact (hne_c ru hru_lt hru_init).2 hrc
          · exact hne_lr hrc
        have hrNew_lt : rNew < a.n := hupd.2.2.1
        have hrNew_t2 := hpres_t2 rNew hrNew_lt hrNew_ne
        have hrNew_init : InitAt (step + 1) rNew := by
          dsimp only [rNew]; split_ifs
          · exact hinit_mono hru_init
          · exact hvi
        dsimp only
        rw [hv_t2.1, hv_t2.2, ht1_def, hupd.1, hupd.2.1, hrNew_t2.2, hu_p.2, ht1_def]
        refine ⟨hu_lt, hrNew_lt, hinit_mono hu_init, hrNew_init, hupd.2.2.2.1,
          hupd.2.2.2.2.1, hupd.2.2.2.2.2.1, hupd.2.2.2.2.2.2.1,
          fun _ => ⟨hch_l, fun heq => by dsimp only [rNew]; rw [ite_eq_left heq],
            fun hlt => by dsimp only [rNew, u] at hlt ⊢; rw [ite_eq_right (by omega)]⟩⟩
      · have hrc_lt : right u < a.n := hvr ▸ hv
        have hch_r : (v = left u ∧ lcpTreeL w u = lcpTreeL w v ∧ lcpTreeR w a.n v + 1 = u) ∨
            (v = right u ∧ lcpTreeL w v = u + 1 ∧ lcpTreeR w a.n u = lcpTreeR w a.n v) := by
          have hr := (hright_k u hu_lt).2.2 hrc_lt
          exact Or.inr ⟨hvr, hvr ▸ hr.1, hvr ▸ hr.2⟩
        have ht1_pres_old : ∀ x < a.n, InitAt step x →
            t1.mem (a.wsBase + 8 * a.n + 6 + x) = t.mem (a.wsBase + 8 * a.n + 6 + x) := by
          intro x hx hxi
          have hnl := (hne_c x hx hxi).1
          by_cases hlc : left u < a.n
          · have := hnl hlc
            simp only [t1, applyChild, hlc, ↓reduceIte]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          · simp only [t1, applyChild, hlc, ↓reduceIte]
        have ht1_ru : t1.mem (a.wsBase + 8 * a.n + 6 + u) = ru := ht1_pres_old u hu_lt hu_init
        have ht1_idem : t1.mem (a.wsBase + 8 * a.n + 6 + ru) = ru :=
          (ht1_pres_old ru hru_lt hru_init).trans hru_idem
        have hupd := hchild_upd (t := t1) hstep rfl hv hch_r hold hne_u.2.2 hu_lt
          (by rw [ht1_ru]; exact hru_lt)
          (by rw [ht1_ru]; exact ht1_idem)
          (by rw [ht1_ru]; exact hru_w)
          (by rw [ht1_ru]; exact hru_L)
          (by rw [ht1_ru]; exact hru_R)
          (by rw [ht1_ru]; exact hne_u.2.1.symm)
          hne_u.1.symm
        have ht2_def : t2.mem = Function.update
            (Function.update t1.mem (a.wsBase + 7 * a.n + 6 + v) u)
            (a.wsBase + 8 * a.n + 6 + v)
            (if w v = w u then t1.mem (a.wsBase + 8 * a.n + 6 + u) else v) := by
          dsimp only [t2, applyChild]; rw [ite_eq_left hrc_lt, ← hvr, ht1_ru]
        set rNew := if w v = w u then t1.mem (a.wsBase + 8 * a.n + 6 + u) else v
        have hrNew_init : InitAt (step + 1) rNew := by
          dsimp only [rNew]; rw [ht1_ru]; split_ifs
          · exact hinit_mono hru_init
          · exact hvi
        dsimp only
        rw [ht2_def, hupd.1, hupd.2.1]
        exact ⟨hu_lt, hupd.2.2.1, hinit_mono hu_init, hrNew_init, hupd.2.2.2.1,
          hupd.2.2.2.2.1, hupd.2.2.2.2.2.1, hupd.2.2.2.2.2.2.1,
          fun _ => ⟨hch_r, hupd.2.2.2.2.2.2.2.1, hupd.2.2.2.2.2.2.2.2⟩⟩
  -- Base state `s0` after writing `par[root] = root` and `rep[root] = root`
  set s0 : Memory.State :=
    ⟨Function.update (Function.update s.mem (a.wsBase + 7 * a.n + 6 + root) root)
      (a.wsBase + 8 * a.n + 6 + root) root, s.frontier⟩
  have hinv0 : Inv 0 s0 := by
    refine ⟨rfl, fun addr ha => ?_, ?_, ?_, fun v hv hvi => ?_⟩
    · dsimp only [s0]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · dsimp only [s0]; rw [Function.update_of_ne (by omega), Function.update_self]
    · dsimp only [s0]; rw [Function.update_self]
    · have hvr : v = root := by
        rcases hvi with rfl | ⟨k, hk, _⟩
        · rfl
        · omega
      subst v
      have hp0 : s0.mem (a.wsBase + 7 * a.n + 6 + root) = root := by
        dsimp only [s0]; rw [Function.update_of_ne (by omega), Function.update_self]
      have hr0 : s0.mem (a.wsBase + 8 * a.n + 6 + root) = root := by
        dsimp only [s0]; rw [Function.update_self]
      dsimp only; rw [hp0, hr0, hr0]
      exact ⟨hroot_lt, hroot_lt, Or.inl rfl, Or.inl rfl, rfl, rfl, le_rfl, le_rfl,
        fun h => absurd rfl h⟩
  have hloop := iterate_invariant_of stParRepStep a
    (I := fun rem step t => step + rem = a.n ∧ Inv step t)
    (fun rem step t ⟨hsum, hinv⟩ => by
      have hst := hstep_pres step t (by omega) hinv
      rw [hst.1]
      exact ⟨by omega, hst.2.1⟩)
    (n := a.n) (a := 0) (s := s0) ⟨Nat.zero_add _, hinv0⟩
  have hcost := memoryCost_iterate_le_of stParRepStep 11 a
    (fun step t => by
      unfold stParRepStep; dsimp only
      refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stParRepChild_le a _ _ _ _ _) fun _ _ =>
        memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stParRepChild_le a _ _ _ _ _) fun _ _ =>
        (memoryCost_pure _ _).le)
    a.n 0 s0
  have hres : (Memory.spec 0).clientResult s0 (iterate stParRepStep a a.n 0) = a.n := by
    have := hloop.1; omega
  rw [hres] at hloop
  have hfinal_eq : (Memory.spec 0).clientState s (stParRepProg (a, root)) =
      (Memory.spec 0).clientState s0 (iterate stParRepStep a a.n 0) := by
    unfold stParRepProg; dsimp only
    rw [clientState_bind_write, clientState_bind_write, clientState_bind, clientState_pure]
  have hmc_all : memoryCost (stParRepProg (a, root)) s ≤ 11 * a.n + 2 := by
    unfold stParRepProg; dsimp only
    rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_pure]
    change 1 + (1 + (memoryCost (iterate stParRepStep a a.n 0) s0 + 0)) ≤ 11 * a.n + 2
    omega
  have hall_init : ∀ v < a.n, InitAt a.n v := fun v hv => by
    by_cases hvr : v = root
    · exact Or.inl hvr
    · obtain ⟨u, hu, hch, _⟩ := hex_par v hv hvr
      obtain ⟨p, hp, hpu⟩ := hpop_surj u hu
      refine Or.inr ⟨a.n - 1 - p, by omega, ?_⟩
      rwa [show a.n - 1 - (a.n - 1 - p) = p by omega, hpu]
  obtain ⟨hfr_f, hpres_f, hrt_pf, hrt_rf, hinv_f⟩ := hloop.2
  dsimp only
  rw [hfinal_eq]
  refine ⟨⟨hroot_lt, hroot_L, hroot_R, hrt_pf, hrt_rf,
    fun v hv => (hinv_f v hv (hall_init v hv)).2.1,
    fun v hv => (hinv_f v hv (hall_init v hv)).2.2.2.2.1,
    fun v hv => (hinv_f v hv (hall_init v hv)).2.2.2.2.2.1,
    fun v hv => (hinv_f v hv (hall_init v hv)).2.2.2.2.2.2.1,
    fun v hv => (hinv_f v hv (hall_init v hv)).2.2.2.2.2.2.2.1,
    fun v hv => (hinv_f v hv (hall_init v hv)).1,
    fun v hv hne => (hinv_f v hv (hall_init v hv)).2.2.2.2.2.2.2.2 hne |>.1,
    fun v hv hne => ⟨(hinv_f v hv (hall_init v hv)).2.2.2.2.2.2.2.2 hne |>.2.1,
      (hinv_f v hv (hall_init v hv)).2.2.2.2.2.2.2.2 hne |>.2.2⟩⟩,
    hpres_f, hfr_f, hmc_all⟩

private theorem stParRepChild_realizes :
    Realizes .exact stParRepChild
      (WordEncoding.encode (α := (STBuildArgs × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p _ =>
        let a := p.1.1; let c := p.2.2
        c ≤ a.n ∧ Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stParRepChild
  realize []
  all_goals
    obtain ⟨hc, hfws⟩ := h
    exact hfws.of_le (by dsimp [stBuildWsSize]; omega)

private theorem stParRepStep_realizes :
    Realizes .exact stParRepStep (WordEncoding.encode (α := STBuildArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let a := p.1; let step := p.2
        step < a.n ∧
        s.mem (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step)) < a.n ∧
        s.mem (a.wsBase + 4 * a.n + 6 + s.mem (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step))) ≤ a.n ∧
        s.mem (a.wsBase + 5 * a.n + 6 + s.mem (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step))) ≤ a.n ∧
        Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stParRepStep
  realize [stParRepChild_realizes]
  all_goals
    obtain ⟨hstep, hu_lt, hlc_le, hrc_le, hfws⟩ := h
    first
      | exact hfws.of_le (by dsimp [stBuildWsSize]; omega)
      | exact hlc_le
      | (rw [mem_stParRepChild_outside _ _ _ _ _ _ (by omega)]; exact hrc_le)
      | omega

/-- Exact Word-RAM realization of `stParRepProg` with zero local control work. -/
theorem stParRepProg_realizes :
    Realizes .exact stParRepProg (WordEncoding.encode (α := STBuildArgs × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1; let root := p.2
        root < a.n ∧
        (∀ idx < a.n, s.mem (a.wsBase + 6 * a.n + 6 + idx) < a.n) ∧
        (∀ u < a.n, s.mem (a.wsBase + 4 * a.n + 6 + u) ≤ a.n) ∧
        (∀ u < a.n, s.mem (a.wsBase + 5 * a.n + 6 + u) ≤ a.n) ∧
        Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stParRepProg
  realize [stParRepStep_realizes]
  all_goals
    obtain ⟨hroot, hpop, hleft, hright, hfws⟩ := h
    try exact hfws.of_le (by dsimp [stBuildWsSize]; omega)
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem step t => step + rem = d.1.n ∧
      (∀ addr, (addr < d.1.wsBase + 7 * d.1.n + 6 ∨ d.1.wsBase + 9 * d.1.n + 6 ≤ addr) →
        t.mem addr = s.mem addr))
    (fun rem step t ⟨hsum, hpres⟩ => by
      have hst : step < d.1.n := by omega
      have hpop_t : t.mem (d.1.wsBase + 6 * d.1.n + 6 + (d.1.n - 1 - step)) =
          s.mem (d.1.wsBase + 6 * d.1.n + 6 + (d.1.n - 1 - step)) := hpres _ (by omega)
      have hu_lt : t.mem (d.1.wsBase + 6 * d.1.n + 6 + (d.1.n - 1 - step)) < d.1.n := by
        rw [hpop_t]; exact hpop _ (by omega)
      have hlc_t : t.mem (d.1.wsBase + 4 * d.1.n + 6 +
          t.mem (d.1.wsBase + 6 * d.1.n + 6 + (d.1.n - 1 - step))) ≤ d.1.n := by
        rw [hpres _ (by omega)]; exact hleft _ hu_lt
      have hrc_t : t.mem (d.1.wsBase + 5 * d.1.n + 6 +
          t.mem (d.1.wsBase + 6 * d.1.n + 6 + (d.1.n - 1 - step))) ≤ d.1.n := by
        rw [hpres _ (by omega)]; exact hright _ hu_lt
      refine ⟨⟨hst, hu_lt, hlc_t, hrc_t, hfws⟩, ?_⟩
      have hres_s : (Memory.spec 0).clientResult t (stParRepStep (d.1, step)) = step + 1 := by
        unfold stParRepStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
          clientResult_bind_read, clientResult_bind, clientResult_bind_read,
          clientResult_bind, clientResult_pure]
      rw [hres_s]
      refine ⟨by omega, fun addr ha => ?_⟩
      unfold stParRepStep; dsimp only
      rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_read, clientState_bind, clientState_bind_read,
        clientState_bind, clientState_pure,
        mem_stParRepChild_outside _ _ _ _ _ _ ha,
        mem_stParRepChild_outside _ _ _ _ _ _ ha]
      exact hpres addr ha)
    ⟨Nat.zero_add _, fun addr ha => by
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩

/-- Valid-history preservation for `stParRepProg`. -/
theorem validHistory_stParRepProg {w : ℕ} {a : STBuildArgs} {root : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hroot : root < a.n)
    (hpop : ∀ idx < a.n, s.mem (a.wsBase + 6 * a.n + 6 + idx) < a.n)
    (hfws : a.wsBase + stBuildWsSize a.n a.σ ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (stParRepProg (a, root))) := by
  have hfn : Fits w a.n := hwf.frontier_fits.of_le (by dsimp [stBuildWsSize] at hfws; omega)
  have h_child : ∀ (st : Memory.State) (u wu ru c : ℕ),
      st.frontier = s.frontier → Fits w u → Fits w ru →
      (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st (stParRepChild ((a, u, wu), (ru, c)))) :=
    fun st u wu ru c hfr hfu hfru => by
      unfold stParRepChild; dsimp only
      exact validHistory_ite (fun hc =>
        validHistory_read_bind (by rw [hfr]; dsimp [stBuildWsSize] at hfws; omega)
          (validHistory_write_bind (by rw [hfr]; dsimp [stBuildWsSize] at hfws; omega) hfu
            (validHistory_write (by dsimp only; rw [hfr]; dsimp [stBuildWsSize] at hfws; omega)
              (by split_ifs
                  · exact hfru
                  · exact hfn.of_le (by omega)))))
        (fun _ => validHistory_pure _ _ _)
  unfold stParRepProg; dsimp only
  have hv_w1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.write (a.wsBase + 7 * a.n + 6 + root) root)) :=
    validHistory_write (by dsimp [stBuildWsSize] at hfws; omega) (hfn.of_le (by omega))
  refine validHistory_bind_step hv_w1 ?_
  rw [clientState_width]
  have hwf1 : Memory.WellFormed w
      ((Memory.spec 0).clientState s (Memory.write (a.wsBase + 7 * a.n + 6 + root) root)) := by
    have h := wellFormed_clientState hwf hv_w1; rwa [clientState_width] at h
  have hv_w2 : (Memory.spec w).ValidHistory
      ((Memory.spec 0).clientState s (Memory.write (a.wsBase + 7 * a.n + 6 + root) root))
      ((Memory.spec w).clientHistory
        ((Memory.spec 0).clientState s (Memory.write (a.wsBase + 7 * a.n + 6 + root) root))
        (Memory.write (a.wsBase + 8 * a.n + 6 + root) root)) :=
    validHistory_write (by rw [clientState_write]; dsimp [stBuildWsSize] at hfws ⊢; omega)
      (hfn.of_le (by omega))
  refine validHistory_bind_step hv_w2 ?_
  rw [clientState_width]
  have hwf0 : Memory.WellFormed w
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (Memory.write (a.wsBase + 7 * a.n + 6 + root) root))
        (Memory.write (a.wsBase + 8 * a.n + 6 + root) root)) := by
    have h := wellFormed_clientState hwf1 hv_w2; rwa [clientState_width] at h
  rw [clientState_write, clientState_write] at hwf0 ⊢
  set s0 : Memory.State :=
    ⟨Function.update (Function.update s.mem (a.wsBase + 7 * a.n + 6 + root) root)
      (a.wsBase + 8 * a.n + 6 + root) root, s.frontier⟩
  have haux : ∀ rem step t, step + rem = a.n → Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ addr, (addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) →
        t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate stParRepStep a rem step)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro step t hsum hwt hfrt hpres
      have hst : step < a.n := by omega
      have hpop_t : t.mem (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step)) =
          s.mem (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step)) := hpres _ (by omega)
      set u := t.mem (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step))
      have hu_lt : u < a.n := by
        rw [show u = s.mem (a.wsBase + 6 * a.n + 6 + (a.n - 1 - step)) from hpop_t]
        exact hpop _ (by omega)
      have hfu : Fits w u := hfn.of_le (by omega)
      have hfru : Fits w (t.mem (a.wsBase + 8 * a.n + 6 + u)) :=
        hwt.mem_fits (a.wsBase + 8 * a.n + 6 + u)
      have hvh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (stParRepStep (a, step))) := by
        unfold stParRepStep; dsimp only
        refine validHistory_read_bind (by dsimp [stBuildWsSize] at hfws; omega) ?_
        refine validHistory_read_bind (by dsimp [stBuildWsSize] at hfws; omega) ?_
        refine validHistory_read_bind (by dsimp [stBuildWsSize] at hfws; omega) ?_
        refine validHistory_read_bind (by dsimp [stBuildWsSize] at hfws; omega) ?_
        have h1 := h_child t u (t.mem (a.wsBase + 3 * a.n + 6 + u))
          (t.mem (a.wsBase + 8 * a.n + 6 + u)) (t.mem (a.wsBase + 4 * a.n + 6 + u))
          hfrt hfu hfru
        refine validHistory_bind_step h1 ?_
        rw [clientState_width]
        refine validHistory_read_bind
          (by rw [frontier_stParRepChild, hfrt]; dsimp [stBuildWsSize] at hfws; omega) ?_
        exact validHistory_bind_step
          (h_child _ u (t.mem (a.wsBase + 3 * a.n + 6 + u))
            (t.mem (a.wsBase + 8 * a.n + 6 + u)) _ ((frontier_stParRepChild _ _ _ _ _ _).trans hfrt)
            hfu hfru)
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hvh ?_
      rw [clientResult_width, clientState_width]
      have hwt' : Memory.WellFormed w ((Memory.spec 0).clientState t (stParRepStep (a, step))) := by
        have h := wellFormed_clientState hwt hvh; rwa [clientState_width] at h
      have hres_s : (Memory.spec 0).clientResult t (stParRepStep (a, step)) = step + 1 := by
        unfold stParRepStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
          clientResult_bind_read, clientResult_bind, clientResult_bind_read,
          clientResult_bind, clientResult_pure]
      have hfr_s : ((Memory.spec 0).clientState t (stParRepStep (a, step))).frontier =
          s.frontier := by
        unfold stParRepStep; dsimp only
        rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
          clientState_bind_read, clientState_bind, clientState_bind_read,
          clientState_bind, clientState_pure, frontier_stParRepChild, frontier_stParRepChild]
        exact hfrt
      have hpres_s : ∀ addr, (addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) →
          ((Memory.spec 0).clientState t (stParRepStep (a, step))).mem addr = s.mem addr := by
        intro addr ha
        unfold stParRepStep; dsimp only
        rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
          clientState_bind_read, clientState_bind, clientState_bind_read,
          clientState_bind, clientState_pure,
          mem_stParRepChild_outside _ _ _ _ _ _ ha,
          mem_stParRepChild_outside _ _ _ _ _ _ ha]
        exact hpres addr ha
      rw [hres_s]
      exact ih (step + 1) _ (by omega) hwt' hfr_s hpres_s
  exact validHistory_bind_step (haux a.n 0 s0 (Nat.zero_add _) hwf0 rfl fun addr ha => by
      dsimp only [s0]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
