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

public import Papers.arxiv_1810_02099.WordRAM.LCPTree
public import Papers.arxiv_1810_02099.WordRAM.RunsMath

import Mathlib.Tactic.Linarith

/-!
# Combinatorial Suffix Tree Theory on the LCP Cartesian Tree (`SuffixTreeMath`)

Provides the pure combinatorial foundation for the explicit `σ`-ary suffix tree `ST(x)` built from
`SA`, `ISA`, `LCP`, `RMQ`, and the LCP Cartesian tree of `T = x ++ [σ + 1]`:

1. `SuffixTreeValid`: clean abstract interface consumed by Chang–Lawler online matching statistics
   (`SuffixTreeQuery.lean`).
2. Sentinel suffix-array properties: `sa[n] = n`, `w[n - 1] = 0`, exact `lcpLen` preservation, and
   exact `lcpLen` shift-by-1 identity for suffix links.
3. Canonical LCP-tree node characterization (`rep[u] = u`) and `suffixTreeValid_of_lcpTree`,
   proving all edge, occurrence, suffix-link, and completeness invariants of `ST(x)`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Abstract Suffix Tree Contract (`SuffixTreeValid`) -/

/-- Abstract validity bundle for an explicit `σ`-ary suffix tree of `x` (`n = x.length ≥ 1`) with
internal nodes `< n`, leaf nodes `n .. 2 * n - 1`, sentinel `noNode = 2 * n`, suffix links `slink`,
and explicit `σ`-ary transition table `child (u * σ + (a - 1))`. -/
structure SuffixTreeValid (x : List ℕ) (σ root : ℕ)
    (isExp : ℕ → Prop) (depth occ slink child : ℕ → ℕ) : Prop where
  /-- String length is positive. -/
  hn : 1 ≤ x.length
  /-- Alphabet size is positive. -/
  hσ : 1 ≤ σ
  /-- All symbols of `x` lie in `{1, …, σ}`. -/
  hchars : ∀ i (hi : i < x.length), 1 ≤ x[i] ∧ x[i] ≤ σ
  /-- The root is an explicit internal node. -/
  hroot_exp : isExp root
  /-- The root represents the empty string (string depth `0`). -/
  hroot_depth : depth root = 0
  /-- The root's suffix link is itself. -/
  hroot_slink : slink root = root
  /-- Every explicit internal node has index `< n`. -/
  hexp_lt : ∀ u, isExp u → u < x.length
  /-- Every node (internal or leaf) has a valid occurrence position `< n`. -/
  hnode_occ_lt : ∀ v < 2 * x.length, occ v < x.length
  /-- Every node's representative factor `x[occ v .. occ v + depth v)` stays inside `x`. -/
  hnode_bounds : ∀ v < 2 * x.length, occ v + depth v ≤ x.length
  /-- Suffix links map explicit internal nodes to explicit internal nodes with depth `d - 1` and
  shifted path label `S(slink u) = S(u).drop 1`. -/
  hslink : ∀ u, isExp u → isExp (slink u) ∧
    (depth u = 0 → slink u = root) ∧
    (0 < depth u → depth (slink u) = depth u - 1 ∧
      x.extract (occ (slink u)) (occ (slink u) + depth (slink u)) =
        x.extract (occ u + 1) (occ u + depth u))
  /-- Transition table entries are bounded by `2 * n` (`noNode`). -/
  hchild_bound : ∀ u, isExp u → ∀ a, 1 ≤ a → a ≤ σ → child (u * σ + (a - 1)) ≤ 2 * x.length
  /-- Every present transition `v < 2 * n` from explicit node `u` on character `a` strictly
  increases depth, targets an explicit node if `< n`, and agrees with `S(u) ++ [a]`. -/
  hchild_lt : ∀ u, isExp u → ∀ a, 1 ≤ a → a ≤ σ →
    let v := child (u * σ + (a - 1))
    v < 2 * x.length →
      depth u < depth v ∧
      (v < x.length → isExp v) ∧
      x.extract (occ v) (occ v + depth u) = x.extract (occ u) (occ u + depth u) ∧
      x[occ v + depth u]? = some a
  /-- Completeness of transitions: any factor `w` of `x` prefixed by `S(u) ++ [a]` follows the
  unique child `v = child (u * σ + (a - 1)) < 2 * n`, cannot exceed `depth v` if `v` is a leaf,
  and agrees with `S(v)` up to `min w.length (depth v)`. -/
  hchild_complete : ∀ u, isExp u → ∀ a, 1 ≤ a → a ≤ σ → ∀ w : List ℕ,
    x.extract (occ u) (occ u + depth u) ++ [a] <+: w → w <:+: x →
      let v := child (u * σ + (a - 1))
      v < 2 * x.length ∧
      (x.length ≤ v → w.length ≤ depth v) ∧
      x.extract (occ v) (occ v + min w.length (depth v)) = w.take (min w.length (depth v))

/-! ## Sentinel Text `T = x ++ [σ + 1]` and Suffix-Array Lemmas -/

private theorem getElem_append_sent_lt {x : List ℕ} {σ i : ℕ} (hi : i < x.length) :
    (x ++ [σ + 1])[i]'(by simp; omega) = x[i] :=
  List.getElem_append_left hi

private theorem getElem_append_sent_last (x : List ℕ) (σ : ℕ) :
    (x ++ [σ + 1])[x.length]'(by simp) = σ + 1 := by
  simp

/-- In `T = x ++ [σ + 1]` where all symbols of `x` are `≤ σ`, every proper suffix `i < n` is
strictly lexicographically smaller than the sentinel suffix `T.drop n = [σ + 1]`. -/
theorem drop_lt_sent_last {x : List ℕ} {σ i : ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ) (hi : i < x.length) :
    (x ++ [σ + 1]).drop i < (x ++ [σ + 1]).drop x.length := by
  have h1 : (x ++ [σ + 1]).drop i = x[i] :: (x ++ [σ + 1]).drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), getElem_append_sent_lt hi]
  have h2 : (x ++ [σ + 1]).drop x.length = [σ + 1] := by simp
  rw [h1, h2]
  exact List.Lex.rel (by have := hchars i hi; omega)

/-- For `T = x ++ [σ + 1]`, the sentinel position `n` always occupies the last slot `sa[n] = n`,
and every earlier entry `r < n` satisfies `sa[r] < n`. -/
theorem st_sa_last {x sa : List ℕ} {σ : ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa) :
    sa[x.length]'(by rw [hsa.length_eq]; simp) = x.length ∧
    ∀ r (hr : r < x.length), sa[r]'(by rw [hsa.length_eq]; simp; omega) < x.length := by
  have hlen : sa.length = x.length + 1 := by rw [hsa.length_eq]; simp
  obtain ⟨r₀, hr₀, hsr₀⟩ := hsa.exists_getElem_eq (i := x.length) (by simp)
  have hr₀_eq : r₀ = x.length := by
    by_contra hne
    have hlt : r₀ < x.length := by omega
    have hlt_sa : (x ++ [σ + 1]).drop sa[r₀] < (x ++ [σ + 1]).drop sa[x.length] :=
      hsa.drop_lt_drop hlt (by omega)
    rw [hsr₀] at hlt_sa
    have hne_last : sa[x.length]'(by omega) ≠ x.length := by
      intro heq
      have hinj := (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp (hsr₀.trans heq.symm)
      omega
    have hlt_last : sa[x.length]'(by omega) < x.length := by
      have := hsa.getElem_lt (r := x.length) (by omega); simp at this; omega
    exact lt_asymm hlt_sa (drop_lt_sent_last hchars hlt_last)
  have hsa_last : sa[x.length]'(by omega) = x.length := by subst hr₀_eq; exact hsr₀
  refine ⟨hsa_last, fun r hr => ?_⟩
  have hlt := hsa.getElem_lt (r := r) (by omega); simp at hlt
  have hne : sa[r]'(by omega) ≠ x.length := fun heq => by
    have := (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp (heq.trans hsa_last.symm); omega
  omega

/-- The final gap weight `w (n - 1) = lcpArray T sa [n]` is always `0`. -/
theorem st_lcp_last_zero {x sa : List ℕ} {σ : ℕ} (hn : 1 ≤ x.length)
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa) :
    (lcpArray (x ++ [σ + 1]) sa)[x.length]'(by
      rw [length_lcpArray, hsa.length_eq]; simp) = 0 := by
  have hlen : sa.length = x.length + 1 := by rw [hsa.length_eq]; simp
  have ⟨hlast, hlt⟩ := st_sa_last hchars hsa
  rw [getElem_lcpArray_of_pos (x ++ [σ + 1]) sa (by rw [length_lcpArray, hlen]; omega)
    (by omega), hlast]
  set i := sa[x.length - 1]'(by omega)
  have hi : i < x.length := hlt (x.length - 1) (by omega)
  have h1 : (x ++ [σ + 1]).drop i = x[i] :: (x ++ [σ + 1]).drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), getElem_append_sent_lt hi]
  have h2 : (x ++ [σ + 1]).drop x.length = [σ + 1] := by simp
  rw [h1, h2, List.lcpLen_cons_cons]
  have hne : x[i] ≠ σ + 1 := by have := hchars i hi; omega
  simp [hne]

/-- For two distinct positions `i, j < n`, `lcpLen` in `T = x ++ [σ + 1]` agrees with `lcpLen` in
`x`, satisfies `i + d ≤ n ∧ j + d ≤ n`, and differs strictly at offset `d` in `T`. -/
theorem st_lcpLen_append_sent {x : List ℕ} {σ i j : ℕ}
    (hchars : ∀ k (hk : k < x.length), x[k] ≤ σ)
    (hi : i < x.length) (hj : j < x.length) (hij : i ≠ j) :
    let T := x ++ [σ + 1]
    let d := List.lcpLen (T.drop i) (T.drop j)
    d = List.lcpLen (x.drop i) (x.drop j) ∧
    i + d ≤ x.length ∧ j + d ≤ x.length ∧
    T[i + d]? ≠ T[j + d]? := by
  intro T d
  have hTlen : T.length = x.length + 1 := by simp [T]
  have hd_le_i : d ≤ T.length - i := by
    have := List.lcpLen_le_length_left (T.drop i) (T.drop j); simpa using this
  have hd_le_j : d ≤ T.length - j := by
    have := List.lcpLen_le_length_right (T.drop i) (T.drop j); simpa using this
  have hagree : ∀ t (ht : t < d),
      T[i + t]'(by
        have h1 : t < List.lcpLen (T.drop i) (T.drop j) := ht
        have h2 := hd_le_i; omega) =
      T[j + t]'(by
        have h1 : t < List.lcpLen (T.drop i) (T.drop j) := ht
        have h2 := hd_le_j; omega) :=
    fun t ht => by
    have h := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt ht)).2.2
    have hc := congrArg (·[t]?) h
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self t),
      List.getElem?_take_of_lt (Nat.lt_succ_self t),
      List.getElem?_drop, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hc
    exact Option.some.inj hc
  have hid : i + d ≤ x.length := by
    by_contra hgt
    have heq : i + d = x.length + 1 := by omega
    have hlt_j : j + (x.length - i) < x.length := by omega
    have ha := hagree (x.length - i) (by omega)
    have hi_eq : T[i + (x.length - i)]'(by rw [hTlen]; omega) = σ + 1 := by
      simpa only [show i + (x.length - i) = x.length by omega] using getElem_append_sent_last x σ
    rw [hi_eq, getElem_append_sent_lt hlt_j] at ha
    have := hchars _ hlt_j; omega
  have hjd : j + d ≤ x.length := by
    by_contra hgt
    have heq : j + d = x.length + 1 := by omega
    have hlt_i : i + (x.length - j) < x.length := by omega
    have ha := hagree (x.length - j) (by omega)
    have hj_eq : T[j + (x.length - j)]'(by rw [hTlen]; omega) = σ + 1 := by
      simpa only [show j + (x.length - j) = x.length by omega] using getElem_append_sent_last x σ
    rw [hj_eq, getElem_append_sent_lt hlt_i] at ha
    have := hchars _ hlt_i; omega
  have hdiff : T[i + d]? ≠ T[j + d]? := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    intro heq
    have heq' := Option.some.inj heq
    have hge : d + 1 ≤ d := by
      rw [List.le_lcpLen_iff]
      refine ⟨by simp [T]; omega, by simp [T]; omega, ?_⟩
      apply List.ext_getElem (by simp [T]; omega)
      intro t ht1 _
      simp only [List.getElem_take, List.getElem_drop]
      have ht : t < d + 1 := by simp [T] at ht1; omega
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
      · exact hagree t hlt
      · exact heq'
    omega
  have heq_x : d = List.lcpLen (x.drop i) (x.drop j) := by
    apply le_antisymm
    · rw [List.le_lcpLen_iff]
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      apply List.ext_getElem (by simp; omega)
      intro t ht1 _
      have ht : t < d := by simp at ht1; omega
      simp only [List.getElem_take, List.getElem_drop]
      have ha := hagree t ht
      rwa [getElem_append_sent_lt (by omega), getElem_append_sent_lt (by omega)] at ha
    · set dx := List.lcpLen (x.drop i) (x.drop j)
      have hdxi : dx ≤ x.length - i := by
        have := List.lcpLen_le_length_left (x.drop i) (x.drop j); simpa using this
      have hdxj : dx ≤ x.length - j := by
        have := List.lcpLen_le_length_right (x.drop i) (x.drop j); simpa using this
      rw [List.le_lcpLen_iff]
      refine ⟨by simp [T]; omega, by simp [T]; omega, ?_⟩
      apply List.ext_getElem (by simp [T]; omega)
      intro t ht1 _
      have ht : t < dx := by simp [T] at ht1; omega
      simp only [List.getElem_take, List.getElem_drop]
      rw [getElem_append_sent_lt (by omega), getElem_append_sent_lt (by omega)]
      have h := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt ht)).2.2
      have hc := congrArg (·[t]?) h
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self t),
        List.getElem?_take_of_lt (Nat.lt_succ_self t),
        List.getElem?_drop, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hc
      exact Option.some.inj hc
  exact ⟨heq_x, hid, hjd, hdiff⟩

/-- Exact suffix-link LCP shift identity: for distinct `i, j < n` with `1 ≤ d = lcpLen (T.drop i)
(T.drop j)`, shifting both positions by `1` reduces `lcpLen` to `d - 1`. -/
theorem st_lcpLen_shift_succ {x : List ℕ} {σ i j : ℕ}
    (_hchars : ∀ k (hk : k < x.length), x[k] ≤ σ)
    (hi : i < x.length) (hj : j < x.length) (_hij : i ≠ j)
    (hd : 1 ≤ List.lcpLen ((x ++ [σ + 1]).drop i) ((x ++ [σ + 1]).drop j)) :
    List.lcpLen ((x ++ [σ + 1]).drop (i + 1)) ((x ++ [σ + 1]).drop (j + 1)) =
      List.lcpLen ((x ++ [σ + 1]).drop i) ((x ++ [σ + 1]).drop j) - 1 := by
  set T := x ++ [σ + 1]
  have h1 : T.drop i = T[i]'(by simp [T]; omega) :: T.drop (i + 1) :=
    List.drop_eq_getElem_cons (by simp [T]; omega)
  have h2 : T.drop j = T[j]'(by simp [T]; omega) :: T.drop (j + 1) :=
    List.drop_eq_getElem_cons (by simp [T]; omega)
  have h0 : T[i]'(by simp [T]; omega) = T[j]'(by simp [T]; omega) := by
    have h := (List.le_lcpLen_iff.mp hd).2.2
    have hc := congrArg (·[0]?) h
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_drop, Nat.add_zero, Nat.add_zero,
      List.getElem?_eq_getElem (by simp [T]; omega),
      List.getElem?_eq_getElem (by simp [T]; omega)] at hc
    exact Option.some.inj hc
  have hcons : List.lcpLen (T.drop i) (T.drop j) =
      List.lcpLen (T.drop (i + 1)) (T.drop (j + 1)) + 1 := by
    rw [h1, h2, List.lcpLen_cons_cons, ite_eq_left h0]
  omega

/-- Extract equality from `lcpLen`: if `d ≤ lcpLen (T.drop i) (T.drop j)` and `i + d ≤ x.length`,
`j + d ≤ x.length`, then `x.extract i (i + d) = x.extract j (j + d)`. -/
theorem extract_eq_of_le_lcpLen_sent {x : List ℕ} {σ i j d : ℕ}
    (hi : i + d ≤ x.length) (hj : j + d ≤ x.length)
    (hle : d ≤ List.lcpLen ((x ++ [σ + 1]).drop i) ((x ++ [σ + 1]).drop j)) :
    x.extract i (i + d) = x.extract j (j + d) := by
  apply List.ext_getElem (by rw [length_extract_of_le x hi, length_extract_of_le x hj]; omega)
  intro t ht1 _
  have ht : t < d := by rw [length_extract_of_le x hi] at ht1; omega
  have h1 := List.getElem?_extract x (a := i) (b := i + d) (k := t) (by omega)
  have h2 := List.getElem?_extract x (a := j) (b := j + d) (k := t) (by omega)
  rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem (by omega)] at h1
  rw [List.getElem?_eq_getElem (by rw [length_extract_of_le x hj]; omega),
    List.getElem?_eq_getElem (by omega)] at h2
  rw [Option.some.inj h1, Option.some.inj h2]
  have htake := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt (lt_of_lt_of_le ht hle))).2.2
  have hc := congrArg (·[t]?) htake
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self t),
    List.getElem?_take_of_lt (Nat.lt_succ_self t),
    List.getElem?_drop, List.getElem?_drop,
    List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
    getElem_append_sent_lt (by omega), getElem_append_sent_lt (by omega)] at hc
  exact Option.some.inj hc

/-! ## Canonical LCP-Tree Representative & Interval Lemmas -/

/-- Structural specification of the reverse-postorder `par`/`rep` pass on an LCP Cartesian tree
of `w[0..n)` (`n ≥ 1`). -/
structure LCPTreeRepSpec (w left right par rep : ℕ → ℕ) (n root : ℕ) : Prop where
  /-- Root is a valid internal node `< n`. -/
  hroot_lt : root < n
  /-- Root spans `[0, n - 1]`. -/
  hroot_L : lcpTreeL w root = 0
  /-- Root spans `[0, n - 1]`. -/
  hroot_R : lcpTreeR w n root + 1 = n
  /-- Root is its own parent and canonical representative. -/
  hroot_par : par root = root
  /-- Root is its own canonical representative. -/
  hroot_rep : rep root = root
  /-- Every node `u < n` has `rep u < n`, `rep (rep u) = rep u`, `w (rep u) = w u`, and its
  interval is contained in that of `rep u`. -/
  hrep_lt : ∀ u < n, rep u < n
  /-- Idempotence of `rep`. -/
  hrep_idem : ∀ u < n, rep (rep u) = rep u
  /-- Weight preservation of `rep`. -/
  hrep_w : ∀ u < n, w (rep u) = w u
  /-- Left-endpoint inclusion for `rep`. -/
  hrep_L : ∀ u < n, lcpTreeL w (rep u) ≤ lcpTreeL w u
  /-- Right-endpoint inclusion for `rep`. -/
  hrep_R : ∀ u < n, lcpTreeR w n u ≤ lcpTreeR w n (rep u)
  /-- Every non-root node `u < n` has a valid parent `p = par u < n` of which `u` is `left p`
  or `right p`, with `w p ≤ w u`, and `rep u = u ↔ w p < w u`. -/
  hpar_lt : ∀ u < n, par u < n
  /-- Every non-root node is a left or right child of its parent. -/
  hpar_child : ∀ u < n, u ≠ root →
    (u = left (par u) ∧ lcpTreeL w (par u) = lcpTreeL w u ∧ lcpTreeR w n u + 1 = par u) ∨
    (u = right (par u) ∧ lcpTreeL w u = par u + 1 ∧ lcpTreeR w n (par u) = lcpTreeR w n u)
  /-- Relationship between `rep u` and `rep (par u)`. -/
  hrep_step : ∀ u < n, u ≠ root →
    (w u = w (par u) → rep u = rep (par u)) ∧ (w (par u) < w u → rep u = u)

/-- Every canonical node `p < n` (`rep p = p`) has strict left boundary `w (L_p - 1) < w p`
whenever `0 < L_p`. -/
theorem canon_strict_left {w left right par rep : ℕ → ℕ} {n root p : ℕ}
    (hs : LCPTreeRepSpec w left right par rep n root) (hp : p < n) (hcan : rep p = p)
    (hpos : 0 < lcpTreeL w p) : w (lcpTreeL w p - 1) < w p := by
  have hle := lcpTreeL_spec_pred (w := w) hpos
  have hne_root : p ≠ root := fun heq => by subst heq; have := hs.hroot_L; omega
  have hpar_lt := hs.hpar_lt p hp
  have hwp_le : w (par p) ≤ w p := by
    rcases hs.hpar_child p hp hne_root with ⟨_, hL, hR⟩ | ⟨_, hL, hR⟩
    · have h1 := lcpTreeL_le w p; have h2 := le_lcpTreeR w n p
      have h3 := le_lcpTreeR w n (par p)
      exact lcpTree_min_on_interval (w := w) (m := n) (k := par p) (j := p) (by omega) (by omega)
    · have h1 := lcpTreeL_le w p; have h2 := le_lcpTreeR w n p
      have h3 := lcpTreeL_le w (par p)
      exact lcpTree_min_on_interval (w := w) (m := n) (k := par p) (j := p) (by omega) (by omega)
  have hwp_lt : w (par p) < w p := by
    by_contra hge
    have heq : w p = w (par p) := by omega
    have hrep_eq := (hs.hrep_step p hp hne_root).1 heq
    have hne : p ≠ par p := by
      rcases hs.hpar_child p hp hne_root with ⟨_, _, hR⟩ | ⟨_, hL, _⟩
      · have := le_lcpTreeR w n p; omega
      · have := lcpTreeL_le w p; omega
    -- `rep p = rep (par p)` with `rep p = p` means `p = rep (par p)`, so `par p` lies inside
    -- `[L_p, R_p]`, contradicting `R_p + 1 = par p` or `L_p = par p + 1`!
    have hL_inc := hs.hrep_L (par p) hpar_lt
    have hR_inc := hs.hrep_R (par p) hpar_lt
    rw [← hrep_eq, hcan] at hL_inc hR_inc
    rcases hs.hpar_child p hp hne_root with ⟨_, _, hR⟩ | ⟨_, hL, _⟩
    · have := le_lcpTreeR w n (par p); omega
    · have := lcpTreeL_le w (par p); omega
  rcases hs.hpar_child p hp hne_root with ⟨_, hL, _⟩ | ⟨_, hL, _⟩
  · have hpred := lcpTreeL_spec_pred (w := w) (k := par p) (by omega)
    rw [hL] at hpred; omega
  · rw [show lcpTreeL w p - 1 = par p by omega]; exact hwp_lt

/-- Exact uniqueness of canonical nodes sharing a gap index `k` and having the same weight `w`. -/
theorem canon_eq_of_mem_same_weight {w left right par rep : ℕ → ℕ} {n root p₁ p₂ k : ℕ}
    (hs : LCPTreeRepSpec w left right par rep n root)
    (hp₁ : p₁ < n) (hcan₁ : rep p₁ = p₁) (hp₂ : p₂ < n) (hcan₂ : rep p₂ = p₂)
    (hw : w p₁ = w p₂)
    (h1L : lcpTreeL w p₁ ≤ k) (h1R : k ≤ lcpTreeR w n p₁)
    (h2L : lcpTreeL w p₂ ≤ k) (h2R : k ≤ lcpTreeR w n p₂) : p₁ = p₂ := by
  have hL_eq : lcpTreeL w p₁ = lcpTreeL w p₂ := by
    apply le_antisymm
    · by_contra hgt
      have hpos : 0 < lcpTreeL w p₁ := by omega
      have hlt := canon_strict_left hs hp₁ hcan₁ hpos
      have hge := lcpTree_min_on_interval (w := w) (m := n) (k := p₂)
        (j := lcpTreeL w p₁ - 1) (by omega) (by omega)
      omega
    · by_contra hgt
      have hpos : 0 < lcpTreeL w p₂ := by omega
      have hlt := canon_strict_left hs hp₂ hcan₂ hpos
      have hge := lcpTree_min_on_interval (w := w) (m := n) (k := p₁)
        (j := lcpTreeL w p₂ - 1) (by omega) (by omega)
      omega
  have hR_eq : lcpTreeR w n p₁ = lcpTreeR w n p₂ := by
    apply le_antisymm
    · by_contra hgt
      have hlt := lcpTreeR_spec_succ (w := w) (m := n) (k := p₂) hp₂
        (by have := lcpTreeR_lt (w := w) hp₁; omega)
      have hge := lcpTree_min_on_interval (w := w) (m := n) (k := p₁)
        (j := lcpTreeR w n p₂ + 1) (by omega) (by omega)
      omega
    · by_contra hgt
      have hlt := lcpTreeR_spec_succ (w := w) (m := n) (k := p₁) hp₁
        (by have := lcpTreeR_lt (w := w) hp₂; omega)
      have hge := lcpTree_min_on_interval (w := w) (m := n) (k := p₂)
        (j := lcpTreeR w n p₁ + 1) (by omega) (by omega)
      omega
  -- Now `[L_{p₁}, R_{p₁}] = [L_{p₂}, R_{p₂}]` and `w p₁ = w p₂`. Since `lcpTreeL` uses strict `<`
  -- to the left, both `p₁` and `p₂` are the leftmost minimizer on `[L, R]`, hence `p₁ = p₂`!
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · have := lcpTreeL_spec_lt (w := w) (k := p₂) (j := p₁)
      (by rw [← hL_eq]; exact lcpTreeL_le w p₁) hlt
    omega
  · rfl
  · have := lcpTreeL_spec_lt (w := w) (k := p₁) (j := p₂)
      (by rw [hL_eq]; exact lcpTreeL_le w p₂) hgt
    omega

/-- Any index `k` with `w k = w p` inside `[L_p, R_p]` of a canonical node `p` satisfies
`rep k = p`. -/
theorem rep_eq_of_mem_same_weight {w left right par rep : ℕ → ℕ} {n root p k : ℕ}
    (hs : LCPTreeRepSpec w left right par rep n root)
    (hp : p < n) (hcan : rep p = p) (hk : k < n) (hw : w k = w p)
    (hL : lcpTreeL w p ≤ k) (hR : k ≤ lcpTreeR w n p) : rep k = p :=
  canon_eq_of_mem_same_weight hs (hs.hrep_lt k hk) (hs.hrep_idem k hk) hp hcan
    ((hs.hrep_w k hk).trans hw)
    (le_trans (hs.hrep_L k hk) (lcpTreeL_le w k))
    (le_trans (le_lcpTreeR w n k) (hs.hrep_R k hk)) hL hR

/-- For any canonical node `p` and any two ranks `r₁, r₂ ∈ [L_p, R_p + 1]` (`< n`),
`x.extract sa[r₁] (sa[r₁] + w p) = x.extract sa[r₂] (sa[r₂] + w p)`. -/
theorem st_interval_lcp_ge {x sa : List ℕ} {σ : ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa)
    {k r₁ r₂ : ℕ} (hk : k < x.length)
    (h1L : lcpTreeL (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) k ≤ r₁)
    (h1R : r₁ ≤ lcpTreeR (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) x.length k + 1)
    (h2L : lcpTreeL (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) k ≤ r₂)
    (h2R : r₂ ≤ lcpTreeR (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) x.length k + 1) :
    let T := x ++ [σ + 1]
    let w := fun u => (lcpArray T sa)[u + 1]?.getD 0
    have hlen : sa.length = x.length + 1 := by
      rw [hsa.length_eq, List.length_append, List.length_singleton]
    have hRlt := lcpTreeR_lt (w := fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) hk
    w k ≤ List.lcpLen (T.drop (sa[r₁]'(by omega))) (T.drop (sa[r₂]'(by omega))) := by
  intro T w hlen hRlt
  have h1Lw : lcpTreeL w k ≤ r₁ := h1L
  have h1Rw : r₁ ≤ lcpTreeR w x.length k + 1 := h1R
  have h2Lw : lcpTreeL w k ≤ r₂ := h2L
  have h2Rw : r₂ ≤ lcpTreeR w x.length k + 1 := h2R
  have hRlt_w : lcpTreeR w x.length k < x.length := hRlt
  have hw_eq : ∀ u (hu : u < x.length),
      w u = (lcpArray T sa)[u + 1]'(by rw [length_lcpArray, hlen]; omega) := fun u hu => by
    simp only [w]
    rw [List.getElem?_eq_getElem (by rw [length_lcpArray, hlen]; omega), Option.getD_some]
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · apply le_lcpLen_of_forall_le_lcpArray hlt (by omega)
    intro u hu1 hu2
    rw [← hw_eq u (by omega)]
    exact lcpTree_min_on_interval (w := w) (m := x.length) (k := k) (j := u) (by omega) (by omega)
  · have hlen_drop : (T.drop (sa[r₁]'(by omega))).length = x.length + 1 - sa[r₁]'(by omega) := by
      simp [T]
    rw [List.lcpLen_self, hlen_drop]
    by_cases hw0 : w k = 0
    · omega
    · have hkn : k < x.length - 1 := by
        by_contra hge
        have heq : k = x.length - 1 := by omega
        have hlast : w (x.length - 1) = 0 := by
          rw [hw_eq (x.length - 1) (by omega)]
          have hidx : x.length - 1 + 1 = x.length := by omega
          simpa only [hidx] using st_lcp_last_zero (by omega) hchars hsa
        exact hw0 (heq ▸ hlast)
      have hR_lt_last : lcpTreeR w x.length k < x.length - 1 := by
        by_contra hge
        have hmin := lcpTree_min_on_interval (w := w) (m := x.length) (k := k)
          (j := x.length - 1) (by have := lcpTreeL_le w k; omega) (by omega)
        have hlast : w (x.length - 1) = 0 := by
          rw [hw_eq (x.length - 1) (by omega)]
          have hidx : x.length - 1 + 1 = x.length := by omega
          simpa only [hidx] using st_lcp_last_zero (by omega) hchars hsa
        omega
      have hr₁_lt : r₁ < x.length := by omega
      have hsr₁ : sa[r₁]'(by omega) < x.length := (st_sa_last hchars hsa).2 r₁ hr₁_lt
      -- `r₁` has an adjacent gap in `[L_k, R_k]` (either `r₁` or `r₁ - 1`)
      by_cases hrR : r₁ ≤ lcpTreeR w x.length k
      · have hle1 := lcpTree_min_on_interval (w := w) (m := x.length) (k := k) (j := r₁) h1Lw hrR
        rw [hw_eq r₁ hr₁_lt,
          getElem_lcpArray_of_pos T sa (by rw [length_lcpArray, hlen]; omega) (by omega)] at hle1
        have hle2 := List.lcpLen_le_length_left (T.drop (sa[r₁]'(by omega)))
          (T.drop (sa[r₁ + 1]'(by omega)))
        simp only [List.length_drop, T, List.length_append, List.length_singleton] at hle2
        simp only [Nat.add_sub_cancel] at hle1
        dsimp only [T] at hle1 hle2
        omega
      · have hr_gt : lcpTreeL w k < r₁ := by
          have := lcpTreeL_le w k; have := le_lcpTreeR w x.length k; omega
        have hle1 := lcpTree_min_on_interval (w := w) (m := x.length) (k := k) (j := r₁ - 1)
          (by omega) (by omega)
        have hsub : r₁ - 1 + 1 = r₁ := by omega
        have hw_r1 : w (r₁ - 1) = List.lcpLen (T.drop (sa[r₁ - 1]'(by omega)))
            (T.drop (sa[r₁]'(by omega))) := by
          rw [hw_eq (r₁ - 1) (by omega)]
          have hget := getElem_lcpArray_of_pos T sa (r := r₁)
            (by rw [length_lcpArray, hlen]; omega) (by omega)
          simpa only [hsub] using hget
        have hle2 := List.lcpLen_le_length_right (T.drop (sa[r₁ - 1]'(by omega)))
          (T.drop (sa[r₁]'(by omega)))
        simp only [List.length_drop, T, List.length_append, List.length_singleton] at hle2
        dsimp only [T] at hw_r1 hle2
        omega
  · rw [List.lcpLen_comm]
    apply le_lcpLen_of_forall_le_lcpArray hgt (by omega)
    intro u hu1 hu2
    rw [← hw_eq u (by omega)]
    exact lcpTree_min_on_interval (w := w) (m := x.length) (k := k) (j := u) (by omega) (by omega)

/-- For any internal node `k < n`, `sa[k] + w k ≤ n`. -/
theorem st_sa_add_w_le {x sa : List ℕ} {σ k : ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa) (hk : k < x.length) :
    let T := x ++ [σ + 1]
    let w := fun u => (lcpArray T sa)[u + 1]?.getD 0
    have hlen : sa.length = x.length + 1 := by
      rw [hsa.length_eq, List.length_append, List.length_singleton]
    sa[k]'(by omega) + w k ≤ x.length := by
  intro T w hlen
  have hsk := (st_sa_last hchars hsa).2 k hk
  have hw_eq : w k = (lcpArray T sa)[k + 1]'(by rw [length_lcpArray, hlen]; omega) := by
    simp only [w]
    rw [List.getElem?_eq_getElem (by rw [length_lcpArray, hlen]; omega), Option.getD_some]
  by_cases hkn : k + 1 < x.length
  · have hsk1 := (st_sa_last hchars hsa).2 (k + 1) hkn
    have hne : sa[k]'(by omega) ≠ sa[k + 1]'(by omega) := fun heq => by
      have := (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq; omega
    have hst := st_lcpLen_append_sent hchars hsk hsk1 hne
    rw [hw_eq, getElem_lcpArray_of_pos T sa (by rw [length_lcpArray, hlen]; omega) (by omega)]
    simpa only [Nat.add_sub_cancel] using hst.2.1
  · have hk_eq : k + 1 = x.length := by omega
    rw [hw_eq]
    have hlast : (lcpArray T sa)[k + 1]'(by rw [length_lcpArray, hlen]; omega) = 0 := by
      simpa only [hk_eq] using st_lcp_last_zero (by omega) hchars hsa
    omega

/-- Exact interval characterization for a canonical node `p`: `r < n` lies in `[L_p, R_p + 1]`
iff `x.extract sa[p] (sa[p] + w p)` is a prefix of `x.drop sa[r]`. -/
theorem st_canon_leaf_iff {x sa : List ℕ} {σ root p r : ℕ} {left right par rep : ℕ → ℕ}
    (hchars : ∀ j (hj : j < x.length), x[j] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa)
    (hs : LCPTreeRepSpec (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0)
      left right par rep x.length root)
    (hp : p < x.length) (hcan : rep p = p) (hr : r < x.length) :
    let T := x ++ [σ + 1]
    let w := fun u => (lcpArray T sa)[u + 1]?.getD 0
    have hlen : sa.length = x.length + 1 := by
      rw [hsa.length_eq, List.length_append, List.length_singleton]
    (lcpTreeL w p ≤ r ∧ r ≤ lcpTreeR w x.length p + 1) ↔
      x.extract (sa[p]'(by omega)) (sa[p]'(by omega) + w p) <+:
        x.drop (sa[r]'(by omega)) := by
  intro T w hlen
  have hsp := (st_sa_last hchars hsa).2 p hp
  have hsr := (st_sa_last hchars hsa).2 r hr
  have hsp_w : sa[p]'(by omega) + w p ≤ x.length := st_sa_add_w_le hchars hsa hp
  have hw_eq : ∀ u (hu : u < x.length),
      w u = (lcpArray T sa)[u + 1]'(by rw [length_lcpArray, hlen]; omega) := fun u hu => by
    simp only [w]
    rw [List.getElem?_eq_getElem (by rw [length_lcpArray, hlen]; omega), Option.getD_some]
  constructor
  · rintro ⟨h1, h2⟩
    have hlcp := st_interval_lcp_ge hchars hsa hp (lcpTreeL_le w p)
      (by change p ≤ lcpTreeR w x.length p + 1; have := le_lcpTreeR w x.length p; omega) h1 h2
    have hsr_w : sa[r]'(by omega) + w p ≤ x.length := by
      by_cases hpr : p = r
      · subst hpr; exact hsp_w
      · have hne : sa[p]'(by omega) ≠ sa[r]'(by omega) := fun heq =>
          hpr ((hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq)
        have hst := st_lcpLen_append_sent hchars hsp hsr hne
        exact le_trans (Nat.add_le_add_left hlcp _) hst.2.2.1
    have hex := extract_eq_of_le_lcpLen_sent hsp_w hsr_w hlcp
    rw [hex, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    exact List.take_prefix _ _
  · intro hpref
    have hlen_le : w p ≤ (x.drop (sa[r]'(by omega))).length := by
      have h1 := hpref.length_le
      rw [length_extract_of_le x hsp_w] at h1; omega
    have hsr_w : sa[r]'(by omega) + w p ≤ x.length := by simp at hlen_le; omega
    have hlcp_ge : w p ≤ List.lcpLen (T.drop (sa[p]'(by omega))) (T.drop (sa[r]'(by omega))) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by simp [T]; omega, by simp [T]; omega, ?_⟩
      apply List.ext_getElem (by simp [T]; omega)
      intro t ht1 _
      have ht : t < w p := by simp [T] at ht1; omega
      simp only [List.getElem_take, List.getElem_drop]
      rw [getElem_append_sent_lt (by omega), getElem_append_sent_lt (by omega)]
      obtain ⟨suf, hsuf⟩ := hpref
      have hc := congrArg (·[t]?) hsuf
      have hex_len : (x.extract (sa[p]'(by omega)) (sa[p]'(by omega) + w p)).length = w p := by
        rw [length_extract_of_le x hsp_w]; omega
      rw [List.getElem?_append_left (by omega), List.getElem?_extract x (by omega),
        List.getElem?_drop, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)] at hc
      exact Option.some.inj hc
    constructor
    · by_contra hlt
      have hpos : 0 < lcpTreeL w p := by omega
      have hlt_w : w (lcpTreeL w p - 1) < w p := canon_strict_left hs hp hcan hpos
      have hle_w := lcpLen_le_getElem_lcpArray hsa (a := r) (b := p) (k := lcpTreeL w p - 1)
        (by omega) (by have := lcpTreeL_le w p; omega) (by omega)
      rw [List.lcpLen_comm] at hle_w
      rw [hw_eq (lcpTreeL w p - 1) (by have := lcpTreeL_le w p; omega)] at hlt_w
      have hidx : lcpTreeL w p - 1 + 1 = lcpTreeL w p := by omega
      have hle_w' : List.lcpLen (T.drop (sa[p]'(by omega))) (T.drop (sa[r]'(by omega))) ≤
          (lcpArray T sa)[lcpTreeL w p - 1 + 1]'(by
            rw [length_lcpArray, hlen]; have := lcpTreeL_le w p; omega) := by
        simpa only [hidx] using hle_w
      dsimp only [T] at hlcp_ge hlt_w hle_w'
      omega
    · by_contra hgt
      have hRlt := lcpTreeR_lt (w := w) hp
      have hsucc_lt : lcpTreeR w x.length p + 1 < x.length := by omega
      have hlt_w : w (lcpTreeR w x.length p + 1) < w p :=
        lcpTreeR_spec_succ (w := w) (m := x.length) (k := p) hp hsucc_lt
      have hle_w := lcpLen_le_getElem_lcpArray hsa (a := p) (b := r)
        (k := lcpTreeR w x.length p + 1)
        (by have := le_lcpTreeR w x.length p; omega) (by omega) (by omega)
      rw [hw_eq (lcpTreeR w x.length p + 1) hsucc_lt] at hlt_w
      have hle_w' : List.lcpLen (T.drop (sa[p]'(by omega))) (T.drop (sa[r]'(by omega))) ≤
          (lcpArray T sa)[lcpTreeR w x.length p + 1 + 1]'(by
            rw [length_lcpArray, hlen]; omega) := hle_w
      omega

/-! ## Master Suffix-Tree Assembly Theorem -/

/-- Deepest internal node index `k_r` associated with leaf `r < n`. -/
@[expose] def stLeafKey (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r = 0 then 0 else if w (r - 1) ≥ w r then r - 1 else r

/-- Base case: leaf `0` maps to internal node `0`. -/
theorem stLeafKey_zero (w : ℕ → ℕ) : stLeafKey w 0 = 0 := rfl

/-- Positive case: leaf `r > 0` picks `r - 1` if `w (r - 1) ≥ w r`, else `r`. -/
theorem stLeafKey_of_pos {w : ℕ → ℕ} {r : ℕ} (hr : r ≠ 0) :
    stLeafKey w r = if w (r - 1) ≥ w r then r - 1 else r :=
  ite_eq_right hr

/-- `stLeafKey w r` never exceeds `r`. -/
theorem stLeafKey_le (w : ℕ → ℕ) (r : ℕ) : stLeafKey w r ≤ r := by
  unfold stLeafKey; split_ifs <;> omega

/-- `stLeafKey w r` stays below `n` whenever `r < n`. -/
theorem stLeafKey_lt {w : ℕ → ℕ} {r n : ℕ} (hr : r < n) : stLeafKey w r < n :=
  lt_of_le_of_lt (stLeafKey_le w r) hr

/-- `r` is at most `stLeafKey w r + 1`. -/
theorem le_stLeafKey_succ (w : ℕ → ℕ) (r : ℕ) : r ≤ stLeafKey w r + 1 := by
  unfold stLeafKey; split_ifs <;> omega

/-- **Master Suffix Tree Assembly Theorem**: if `(depth, occ, slink, child)` are populated by the
canonical LCP-tree passes over `T = x ++ [σ + 1]`, they satisfy `SuffixTreeValid`. -/
theorem suffixTreeValid_of_lcpTree {x sa : List ℕ} {σ root : ℕ}
    {left right par rep depth occ slink child : ℕ → ℕ}
    (hn : 1 ≤ x.length) (hσ : 1 ≤ σ)
    (hchars : ∀ i (hi : i < x.length), 1 ≤ x[i] ∧ x[i] ≤ σ)
    (hsa : IsSuffixArray (x ++ [σ + 1]) sa)
    (hs : LCPTreeRepSpec (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0)
      left right par rep x.length root)
    (hdepth_int : ∀ u < x.length, depth u = (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0)
    (hdepth_leaf : ∀ r (hr : r < x.length),
      depth (x.length + r) = x.length - sa[r]'(by rw [hsa.length_eq]; simp; omega))
    (hocc_int : ∀ u (hu : u < x.length), occ u = sa[u]'(by rw [hsa.length_eq]; simp; omega))
    (hocc_leaf : ∀ r (hr : r < x.length),
      occ (x.length + r) = sa[r]'(by rw [hsa.length_eq]; simp; omega))
    (hslink_spec : ∀ p (hp : p < x.length), rep p = p →
      let T := x ++ [σ + 1]
      let w := fun u => (lcpArray T sa)[u + 1]?.getD 0
      (w p = 0 → slink p = root) ∧
      (0 < w p → ∃ u < x.length, slink p = rep u ∧ w u = w p - 1 ∧
        ∀ r₁ r₂ (hr₁ : r₁ < x.length + 1) (hr₂ : r₂ < x.length + 1),
          sa[r₁]'(by rw [hsa.length_eq]; simp; omega) =
            sa[p]'(by rw [hsa.length_eq]; simp; omega) + 1 →
          sa[r₂]'(by rw [hsa.length_eq]; simp; omega) =
            sa[p + 1]'(by rw [hsa.length_eq]; simp; omega) + 1 →
          min r₁ r₂ ≤ u ∧ u < max r₁ r₂))
    (hchild_bound : ∀ p < x.length, ∀ a, 1 ≤ a → a ≤ σ → child (p * σ + (a - 1)) ≤ 2 * x.length)
    (hchild_int : ∀ q (hq : q < x.length), rep q = q → q ≠ root →
      let T := x ++ [σ + 1]
      let w := fun u => (lcpArray T sa)[u + 1]?.getD 0
      let p := rep (par q)
      have hlen : sa.length = x.length + 1 := by
        rw [hsa.length_eq, List.length_append, List.length_singleton]
      ∀ (hpos : sa[q]'(by omega) + w p < x.length),
        let a := x[sa[q]'(by omega) + w p]'hpos
        child (p * σ + (a - 1)) = q)
    (hchild_leaf : ∀ r (hr : r < x.length),
      let T := x ++ [σ + 1]
      let w := fun u => (lcpArray T sa)[u + 1]?.getD 0
      let p := rep (stLeafKey w r)
      have hlen : sa.length = x.length + 1 := by
        rw [hsa.length_eq, List.length_append, List.length_singleton]
      ∀ (hpos : sa[r]'(by omega) + w p < x.length),
        let a := x[sa[r]'(by omega) + w p]'hpos
        child (p * σ + (a - 1)) = x.length + r)
    (hchild_only : ∀ p < x.length, rep p = p → ∀ a, 1 ≤ a → a ≤ σ →
      child (p * σ + (a - 1)) < 2 * x.length →
      (∃ (q : ℕ) (hq : q < x.length), rep q = q ∧ q ≠ root ∧ rep (par q) = p ∧
        child (p * σ + (a - 1)) = q ∧
        x[sa[q]'(by rw [hsa.length_eq]; simp; omega) +
          (lcpArray (x ++ [σ + 1]) sa)[p + 1]?.getD 0]? = some a) ∨
      (∃ (r : ℕ) (hr : r < x.length),
        rep (stLeafKey (fun u => (lcpArray (x ++ [σ + 1]) sa)[u + 1]?.getD 0) r) = p ∧
        child (p * σ + (a - 1)) = x.length + r ∧
        x[sa[r]'(by rw [hsa.length_eq]; simp; omega) +
          (lcpArray (x ++ [σ + 1]) sa)[p + 1]?.getD 0]? = some a)) :
    SuffixTreeValid x σ root (fun u => u < x.length ∧ rep u = u) depth occ slink child := by
  set T := x ++ [σ + 1]
  set w := fun u => (lcpArray T sa)[u + 1]?.getD 0
  have hchars_le : ∀ j (hj : j < x.length), x[j] ≤ σ := fun j hj => (hchars j hj).2
  have hlen : sa.length = x.length + 1 := by
    rw [hsa.length_eq, List.length_append, List.length_singleton]
  have ⟨hsa_last, hsa_lt⟩ := st_sa_last hchars_le hsa
  have hw_eq : ∀ u (hu : u < x.length),
      w u = (lcpArray T sa)[u + 1]'(by rw [length_lcpArray, hlen]; omega) := fun u hu => by
    simp only [w]
    rw [List.getElem?_eq_getElem (by rw [length_lcpArray, hlen]; omega), Option.getD_some]
  have hw_last : w (x.length - 1) = 0 := by
    rw [hw_eq (x.length - 1) (by omega)]
    have hidx : x.length - 1 + 1 = x.length := by omega
    simpa only [hidx] using st_lcp_last_zero hn hchars_le hsa
  have hw_root : w root = 0 := by
    have hmin := lcpTree_min_on_interval (w := w) (m := x.length) (k := root) (j := x.length - 1)
      (by rw [hs.hroot_L]; exact Nat.zero_le _) (by have := hs.hroot_R; omega)
    omega
  refine ⟨hn, hσ, hchars, ⟨hs.hroot_lt, hs.hroot_rep⟩,
    (by rw [hdepth_int root hs.hroot_lt]; exact hw_root),
    (hslink_spec root hs.hroot_lt hs.hroot_rep).1 hw_root,
    fun _ h => h.1, fun v hv => ?_, fun v hv => ?_, fun u hu => ?_,
    fun u hu a ha1 ha2 => hchild_bound u hu.1 a ha1 ha2,
    fun u hu a ha1 ha2 hlt => ?_, fun u hu a ha1 ha2 word hpref hinf => ?_⟩
  · by_cases hvn : v < x.length
    · rw [hocc_int v hvn]; exact hsa_lt v hvn
    · rw [show v = x.length + (v - x.length) by omega, hocc_leaf (v - x.length) (by omega)]
      exact hsa_lt (v - x.length) (by omega)
  · by_cases hvn : v < x.length
    · rw [hocc_int v hvn, hdepth_int v hvn]; exact st_sa_add_w_le hchars_le hsa hvn
    · rw [show v = x.length + (v - x.length) by omega, hocc_leaf (v - x.length) (by omega),
        hdepth_leaf (v - x.length) (by omega)]
      have := hsa_lt (v - x.length) (by omega); omega
  · obtain ⟨hu_lt, hu_can⟩ := hu
    have hsl := hslink_spec u hu_lt hu_can
    have hdu_w : depth u = w u := hdepth_int u hu_lt
    rw [hdu_w]
    by_cases hw0 : w u = 0
    · rw [hsl.1 hw0]
      exact ⟨⟨hs.hroot_lt, hs.hroot_rep⟩, fun _ => rfl, fun h => absurd hw0 (by omega)⟩
    · obtain ⟨k, hk_lt, hsl_eq, hwk, hkrng⟩ := hsl.2 (by change 0 < w u; omega)
      change w k = w u - 1 at hwk
      have hq_lt : slink u < x.length := hsl_eq ▸ hs.hrep_lt k hk_lt
      have hq_can : rep (slink u) = slink u := hsl_eq ▸ hs.hrep_idem k hk_lt
      have hdw : depth (slink u) = w u - 1 := by
        have h1 : depth (slink u) = w (slink u) := hdepth_int _ hq_lt
        rw [h1, hsl_eq, hs.hrep_w k hk_lt, hwk]
      refine ⟨⟨hq_lt, hq_can⟩, fun h => absurd h hw0, fun _ => ⟨hdw, ?_⟩⟩
      have hu_n1 : u + 1 < x.length := by
        by_contra hge
        have heq : u = x.length - 1 := by omega
        exact hw0 (heq ▸ hw_last)
      have hsu := hsa_lt u hu_lt
      have hsu1 := hsa_lt (u + 1) hu_n1
      obtain ⟨r₁, hr₁, hsr₁⟩ := hsa.exists_getElem_eq (i := sa[u]'(by omega) + 1)
        (by rw [List.length_append, List.length_singleton]; omega)
      obtain ⟨r₂, hr₂, hsr₂⟩ := hsa.exists_getElem_eq (i := sa[u + 1]'(by omega) + 1)
        (by rw [List.length_append, List.length_singleton]; omega)
      have ⟨hk1, hk2⟩ := hkrng r₁ r₂ (by omega) (by omega) hsr₁ hsr₂
      have hr₁_mem : lcpTreeL w (slink u) ≤ r₁ ∧ r₁ ≤ lcpTreeR w x.length (slink u) + 1 := by
        rw [hsl_eq]
        have hL := le_trans (hs.hrep_L k hk_lt) (lcpTreeL_le w k)
        have hR := le_trans (le_lcpTreeR w x.length k) (hs.hrep_R k hk_lt)
        by_cases h12 : r₁ ≤ r₂
        · have hmin : min r₁ r₂ = r₁ := min_eq_left h12
          have hmax : max r₁ r₂ = r₂ := max_eq_right h12
          rw [hmin] at hk1; rw [hmax] at hk2
          have hlcp_eq : List.lcpLen (T.drop (sa[r₁]'(by omega))) (T.drop (sa[r₂]'(by omega))) =
              w u - 1 := by
            rw [hsr₁, hsr₂]
            have hne : sa[u]'(by omega) ≠ sa[u + 1]'(by omega) := fun heq => by
              have := (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq; omega
            have hwu_lcp : w u = List.lcpLen (T.drop (sa[u]'(by omega)))
                (T.drop (sa[u + 1]'(by omega))) := by
              rw [hw_eq u hu_lt,
                getElem_lcpArray_of_pos T sa (by rw [length_lcpArray, hlen]; omega) (by omega)]
              simp only [Nat.add_sub_cancel]
            have hsh := st_lcpLen_shift_succ hchars_le hsu hsu1 hne
              (by dsimp only [T] at hwu_lcp; omega)
            dsimp only [T] at hwu_lcp ⊢; omega
          have hL_le_r₁ : lcpTreeL w (rep k) ≤ r₁ := by
            by_contra hgt
            have hlt_b := canon_strict_left hs (hs.hrep_lt k hk_lt)
              (hs.hrep_idem k hk_lt) (by omega)
            rw [hs.hrep_w k hk_lt, hwk] at hlt_b
            have hle_b := lcpLen_le_getElem_lcpArray hsa (a := r₁) (b := r₂)
              (k := lcpTreeL w (rep k) - 1) (by omega) (by omega) (by omega)
            rw [hw_eq _ (by
              have := lcpTreeL_le w (rep k); have := hs.hrep_lt k hk_lt; omega)] at hlt_b
            have hle_b' : List.lcpLen (T.drop (sa[r₁]'(by omega))) (T.drop (sa[r₂]'(by omega))) ≤
                (lcpArray T sa)[lcpTreeL w (rep k) - 1 + 1]'(by
                  rw [length_lcpArray, hlen]; omega) :=
              hle_b
            omega
          exact ⟨hL_le_r₁, by omega⟩
        · have hmin : min r₁ r₂ = r₂ := min_eq_right (by omega)
          have hmax : max r₁ r₂ = r₁ := max_eq_left (by omega)
          rw [hmin] at hk1; rw [hmax] at hk2
          have hlcp_eq : List.lcpLen (T.drop (sa[r₂]'(by omega))) (T.drop (sa[r₁]'(by omega))) =
              w u - 1 := by
            rw [List.lcpLen_comm, hsr₁, hsr₂]
            have hne : sa[u]'(by omega) ≠ sa[u + 1]'(by omega) := fun heq => by
              have := (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq; omega
            have hwu_lcp : w u = List.lcpLen (T.drop (sa[u]'(by omega)))
                (T.drop (sa[u + 1]'(by omega))) := by
              rw [hw_eq u hu_lt,
                getElem_lcpArray_of_pos T sa (by rw [length_lcpArray, hlen]; omega) (by omega)]
              simp only [Nat.add_sub_cancel]
            have hsh := st_lcpLen_shift_succ hchars_le hsu hsu1 hne
              (by dsimp only [T] at hwu_lcp; omega)
            dsimp only [T] at hwu_lcp ⊢; omega
          have hr₁_le_R : r₁ ≤ lcpTreeR w x.length (rep k) + 1 := by
            by_contra hgt
            have hRlt := lcpTreeR_lt (w := w) (hs.hrep_lt k hk_lt)
            have hlt_b := lcpTreeR_spec_succ (w := w) (m := x.length) (k := rep k)
              (hs.hrep_lt k hk_lt) (by omega)
            rw [hs.hrep_w k hk_lt, hwk] at hlt_b
            have hle_b := lcpLen_le_getElem_lcpArray hsa (a := r₂) (b := r₁)
              (k := lcpTreeR w x.length (rep k) + 1) (by omega) (by omega) (by omega)
            rw [hw_eq _ (by omega)] at hlt_b
            omega
          exact ⟨by omega, hr₁_le_R⟩
      have hlcp_qr₁ : w (slink u) ≤ List.lcpLen (T.drop (sa[slink u]'(by omega)))
          (T.drop (sa[r₁]'(by omega))) :=
        st_interval_lcp_ge hchars_le hsa hq_lt (lcpTreeL_le w (slink u))
          (by change slink u ≤ lcpTreeR w x.length (slink u) + 1
              have := le_lcpTreeR w x.length (slink u); omega) hr₁_mem.1 hr₁_mem.2
      have hwslink : w (slink u) = w u - 1 := by
        have h1 : depth (slink u) = w (slink u) := hdepth_int _ hq_lt
        omega
      rw [hsr₁, hwslink] at hlcp_qr₁
      rw [hocc_int _ hq_lt, hocc_int u hu_lt, hdw]
      have hsu_w : sa[u]'(by omega) + w u ≤ x.length := st_sa_add_w_le hchars_le hsa hu_lt
      have hsq_w : sa[slink u]'(by omega) + (w u - 1) ≤ x.length := by
        have h1 : sa[slink u]'(by omega) + w (slink u) ≤ x.length :=
          st_sa_add_w_le hchars_le hsa hq_lt
        omega
      have hex := extract_eq_of_le_lcpLen_sent hsq_w (by omega) hlcp_qr₁
      rwa [show sa[u]'(by omega) + 1 + (w u - 1) = sa[u]'(by omega) + w u by omega] at hex
  · -- `hchild_lt`
    obtain ⟨hu_lt, hu_can⟩ := hu
    rcases hchild_only u hu_lt hu_can a ha1 ha2 hlt with
        ⟨q, hq_lt, hq_can, hq_ne, hpar_q, hcq, hchar_q⟩ |
        ⟨r, hr_lt, hkey_r, hcr, hchar_r⟩
    · rw [hcq, hdepth_int u hu_lt, hdepth_int q hq_lt, hocc_int u hu_lt, hocc_int q hq_lt]
      have hpar_lt := hs.hpar_lt q hq_lt
      have hwu_lt_wq : w u < w q := by
        have hwp_le : w (par q) ≤ w q := by
          rcases hs.hpar_child q hq_lt hq_ne with ⟨_, hL, hR⟩ | ⟨_, hL, hR⟩
          · have := lcpTreeL_le w q; have := le_lcpTreeR w x.length q
            have := le_lcpTreeR w x.length (par q)
            exact lcpTree_min_on_interval (w := w) (m := x.length) (k := par q) (j := q)
              (by omega) (by omega)
          · have := lcpTreeL_le w q; have := le_lcpTreeR w x.length q
            have := lcpTreeL_le w (par q)
            exact lcpTree_min_on_interval (w := w) (m := x.length) (k := par q) (j := q)
              (by omega) (by omega)
        have hne_w : w (par q) ≠ w q := fun heq => by
          have hrep_eq := (hs.hrep_step q hq_lt hq_ne).1 heq.symm
          have hL_inc := hs.hrep_L (par q) hpar_lt
          have hR_inc := hs.hrep_R (par q) hpar_lt
          rw [← hrep_eq, hq_can] at hL_inc hR_inc
          rcases hs.hpar_child q hq_lt hq_ne with ⟨_, _, hR⟩ | ⟨_, hL, _⟩
          · have := le_lcpTreeR w x.length (par q); omega
          · have := lcpTreeL_le w (par q); omega
        rw [← hpar_q, hs.hrep_w (par q) hpar_lt]; omega
      have hq_in_u : lcpTreeL w u ≤ q ∧ q ≤ lcpTreeR w x.length u + 1 := by
        rw [← hpar_q]
        have hL := hs.hrep_L (par q) hpar_lt
        have hR := hs.hrep_R (par q) hpar_lt
        have hLq := lcpTreeL_le w q; have hRq := le_lcpTreeR w x.length q
        have hLp := lcpTreeL_le w (par q); have hRp := le_lcpTreeR w x.length (par q)
        rcases hs.hpar_child q hq_lt hq_ne with ⟨_, hLc, hRc⟩ | ⟨_, hLc, hRc⟩ <;> omega
      have hlcp := st_interval_lcp_ge hchars_le hsa hu_lt hq_in_u.1 hq_in_u.2
        (lcpTreeL_le w u)
        (by change u ≤ lcpTreeR w x.length u + 1; have := le_lcpTreeR w x.length u; omega)
      have hsq_w : sa[q]'(by omega) + w u ≤ x.length := by
        have h1 : sa[q]'(by omega) + w q ≤ x.length := st_sa_add_w_le hchars_le hsa hq_lt
        omega
      have hsu_w : sa[u]'(by omega) + w u ≤ x.length := st_sa_add_w_le hchars_le hsa hu_lt
      exact ⟨hwu_lt_wq, fun _ => ⟨hq_lt, hq_can⟩,
        extract_eq_of_le_lcpLen_sent hsq_w hsu_w hlcp, hchar_q⟩
    · rw [hcr, hdepth_int u hu_lt, hdepth_leaf r hr_lt, hocc_int u hu_lt, hocc_leaf r hr_lt]
      have hchar_r' : x[sa[r]'(by omega) + w u]? = some a := hchar_r
      have hpos : sa[r]'(by omega) + w u < x.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hchar_r'
        exact absurd hchar_r' (by simp)
      have hkr_lt : stLeafKey w r < x.length := by unfold stLeafKey; split_ifs <;> omega
      have hkr_le : stLeafKey w r ≤ r := by unfold stLeafKey; split_ifs <;> omega
      have hr_le_kr1 : r ≤ stLeafKey w r + 1 := by unfold stLeafKey; split_ifs <;> omega
      have hr_in_u : lcpTreeL w u ≤ r ∧ r ≤ lcpTreeR w x.length u + 1 := by
        have hkey_r' : rep (stLeafKey w r) = u := hkey_r
        rw [← hkey_r']
        have hL := hs.hrep_L (stLeafKey w r) hkr_lt
        have hR := hs.hrep_R (stLeafKey w r) hkr_lt
        have hL0 := lcpTreeL_le w (stLeafKey w r)
        have hR0 := le_lcpTreeR w x.length (stLeafKey w r)
        omega
      have hlcp := st_interval_lcp_ge hchars_le hsa hu_lt hr_in_u.1 hr_in_u.2
        (lcpTreeL_le w u)
        (by change u ≤ lcpTreeR w x.length u + 1; have := le_lcpTreeR w x.length u; omega)
      have hsu_w : sa[u]'(by omega) + w u ≤ x.length := st_sa_add_w_le hchars_le hsa hu_lt
      exact ⟨by change w u < x.length - sa[r]'(by omega); dsimp only [w] at hpos ⊢; omega,
        fun h => absurd h (by omega),
        extract_eq_of_le_lcpLen_sent (by dsimp only [w] at hpos ⊢; omega) hsu_w hlcp, hchar_r⟩
  · -- `hchild_complete`
    obtain ⟨hu_lt, hu_can⟩ := hu
    rw [hocc_int u hu_lt, hdepth_int u hu_lt] at hpref
    obtain ⟨pos, hpos_b, hpos_eq⟩ := isInfix_iff_exists_extract.mp hinf
    have hsu_w : sa[u]'(by omega) + w u ≤ x.length := st_sa_add_w_le hchars_le hsa hu_lt
    have hpref_len : w u + 1 ≤ word.length := by
      have h1 := hpref.length_le
      rw [List.length_append, length_extract_of_le x hsu_w, List.length_singleton] at h1; omega
    have hpos_lt : pos < x.length := by omega
    obtain ⟨r_w, hr_w_lt, hsr_w⟩ := hsa.exists_getElem_eq (i := pos)
      (by rw [List.length_append, List.length_singleton]; omega)
    have hr_w_n : r_w < x.length := by
      by_contra hge
      have heq : r_w = x.length := by omega
      have hsr_last : sa[x.length]'(by omega) = pos := by subst heq; exact hsr_w
      omega
    have hword_pref : word <+: x.drop (sa[r_w]'(by omega)) := by
      rw [hsr_w, ← hpos_eq, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
      exact List.take_prefix _ _
    have hSu_a_pref : x.extract (sa[u]'(by omega)) (sa[u]'(by omega) + w u) ++ [a] <+:
        x.drop (sa[r_w]'(by omega)) := hpref.trans hword_pref
    -- Set of all suffixes `r < n` whose drop starts with `S(u) ++ [a]`.
    let P : ℕ → Prop := fun r =>
      ∃ (hr : r < x.length),
        x.extract (sa[u]'(by omega)) (sa[u]'(by omega) + w u) ++ [a] <+:
          x.drop (sa[r]'(by omega))
    classical
    have hexP : ∃ r, P r := ⟨r_w, hr_w_n, hSu_a_pref⟩
    set r_lo := Nat.find hexP
    have hlo_P : P r_lo := Nat.find_spec hexP
    have hlo_lt : r_lo < x.length := hlo_P.1
    have hlo_min : ∀ r < r_lo, ¬ P r := fun r hr => Nat.find_min hexP hr
    have hex_hi : ∃ d, P (x.length - 1 - d) := ⟨x.length - 1 - r_w, by
      rw [show x.length - 1 - (x.length - 1 - r_w) = r_w by omega]; exact ⟨hr_w_n, hSu_a_pref⟩⟩
    set r_hi := x.length - 1 - Nat.find hex_hi
    have hhi_P : P r_hi := Nat.find_spec hex_hi
    have hhi_lt : r_hi < x.length := hhi_P.1
    have hhi_max : ∀ r, r_hi < r → ¬ P r := fun r hr hPr => by
      have h1 : x.length - 1 - r < Nat.find hex_hi := by have := hPr.1; omega
      exact Nat.find_min hex_hi h1 (by
        rw [show x.length - 1 - (x.length - 1 - r) = r by have := hPr.1; omega]; exact hPr)
    have hlo_le_rw : r_lo ≤ r_w := Nat.find_min' hexP ⟨hr_w_n, hSu_a_pref⟩
    have hrw_le_hi : r_w ≤ r_hi := by
      by_contra hgt; exact hhi_max r_w (by omega) ⟨hr_w_n, hSu_a_pref⟩
    have hP_in_u : ∀ r, P r → lcpTreeL w u ≤ r ∧ r ≤ lcpTreeR w x.length u + 1 := fun r hPr => by
      exact (st_canon_leaf_iff hchars_le hsa hs hu_lt hu_can hPr.1).mpr
        ((List.prefix_append _ _).trans hPr.2)
    have hP_char : ∀ r (hPr : P r),
        ∃ (hpos : sa[r]'(by have := hPr.1; omega) + w u < x.length),
          x[sa[r]'(by have := hPr.1; omega) + w u]'hpos = a := by
      intro r ⟨hr, hpre⟩
      have hlen_p := hpre.length_le
      rw [List.length_append, length_extract_of_le x hsu_w, List.length_singleton,
        List.length_drop] at hlen_p
      refine ⟨by omega, ?_⟩
      obtain ⟨suf, hsuf⟩ := hpre
      have hc := congrArg (·[w u]?) hsuf
      have hex_len : (x.extract (sa[u]'(by omega)) (sa[u]'(by omega) + w u)).length = w u := by
        rw [length_extract_of_le x hsu_w]; omega
      rw [List.getElem?_append_left (by rw [List.length_append, hex_len]; simp),
        List.getElem?_append_right (by omega), hex_len, Nat.sub_self,
        show [a][0]? = some a from rfl, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega)] at hc
      exact (Option.some.inj hc).symm
    have hP_lcp_ge : ∀ r₁ r₂ (hP1 : P r₁) (hP2 : P r₂), r₁ < r₂ →
        w u + 1 ≤ List.lcpLen (T.drop (sa[r₁]'(by have := hP1.1; omega)))
          (T.drop (sa[r₂]'(by have := hP2.1; omega))) := by
      intro r₁ r₂ ⟨hr₁, hp₁⟩ ⟨hr₂, hp₂⟩ h12
      have hlen1 := hp₁.length_le; have hlen2 := hp₂.length_le
      rw [List.length_append, length_extract_of_le x hsu_w, List.length_singleton,
        List.length_drop] at hlen1 hlen2
      rw [List.le_lcpLen_iff]
      refine ⟨by simp [T]; omega, by simp [T]; omega, ?_⟩
      apply List.ext_getElem (by simp [T]; omega)
      intro t ht1 _
      have ht : t < w u + 1 := by simp [T] at ht1; omega
      simp only [List.getElem_take, List.getElem_drop]
      rw [getElem_append_sent_lt (by omega), getElem_append_sent_lt (by omega)]
      obtain ⟨s₁, hs₁⟩ := hp₁; obtain ⟨s₂, hs₂⟩ := hp₂
      have hc1 := congrArg (·[t]?) hs₁; have hc2 := congrArg (·[t]?) hs₂
      have hex_len : (x.extract (sa[u]'(by omega)) (sa[u]'(by omega) + w u)).length = w u := by
        rw [length_extract_of_le x hsu_w]; omega
      rw [List.getElem?_append_left (by rw [List.length_append, hex_len]; simp; omega)] at hc1 hc2
      exact Option.some.inj (by
        rw [← List.getElem?_eq_getElem (by omega), ← List.getElem?_drop, ← hc1, hc2,
          List.getElem?_drop, List.getElem?_eq_getElem (by omega)])
    have hP_bd_left : 0 < r_lo → w (r_lo - 1) ≤ w u := fun hpos => by
      by_contra hgt
      have hge : w u + 1 ≤ List.lcpLen (T.drop (sa[r_lo - 1]'(by omega)))
          (T.drop (sa[r_lo]'(by omega))) := by
        rw [hw_eq (r_lo - 1) (by omega),
          getElem_lcpArray_of_pos T sa (by rw [length_lcpArray, hlen]; omega) (by omega)] at hgt
        have hsub : r_lo - 1 + 1 = r_lo := by omega
        simp only [hsub] at hgt
        omega
      have hne : sa[r_lo - 1]'(by omega) ≠ sa[r_lo]'(by omega) := fun heq => by
        have := (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq; omega
      have hst := st_lcpLen_append_sent hchars_le (hsa_lt (r_lo - 1) (by omega))
        (hsa_lt r_lo hlo_lt) hne
      dsimp only [T] at hge hst
      have hex := extract_eq_of_le_lcpLen_sent (by omega) (by omega) hge
      have hlo_p : x.extract (sa[u]'(by omega)) (sa[u]'(by omega) + w u) ++ [a] =
          x.extract (sa[r_lo]'(by omega)) (sa[r_lo]'(by omega) + (w u + 1)) := by
        obtain ⟨suf, hsuf⟩ := hlo_P.2
        have htake := congrArg (List.take (w u + 1)) hsuf
        have hex_len : (x.extract (sa[u]'(by omega)) (sa[u]'(by omega) + w u)).length = w u := by
          rw [length_extract_of_le x hsu_w]; omega
        rw [List.take_append_of_le_length (by rw [List.length_append, hex_len]; simp),
          List.take_of_length_le (by rw [List.length_append, hex_len]; simp)] at htake
        conv_rhs => rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
        exact htake
      apply hlo_min (r_lo - 1) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hlo_p, ← hex, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
      exact List.take_prefix _ _
    have hP_bd_right : w r_hi ≤ w u := by
      by_cases hhi_last : r_hi + 1 = x.length
      · rw [show r_hi = x.length - 1 by omega, hw_last]; exact Nat.zero_le _
      · by_contra hgt
        have hge : w u + 1 ≤ List.lcpLen (T.drop (sa[r_hi]'(by omega)))
            (T.drop (sa[r_hi + 1]'(by omega))) := by
          rw [hw_eq r_hi hhi_lt,
            getElem_lcpArray_of_pos T sa (by rw [length_lcpArray, hlen]; omega) (by omega)] at hgt
          simp only [Nat.add_sub_cancel] at hgt
          omega
        have hne : sa[r_hi]'(by omega) ≠ sa[r_hi + 1]'(by omega) := fun heq => by
          have := (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq; omega
        have hst := st_lcpLen_append_sent hchars_le (hsa_lt r_hi hhi_lt)
          (hsa_lt (r_hi + 1) (by omega)) hne
        dsimp only [T] at hge hst
        have hex := extract_eq_of_le_lcpLen_sent (by omega) (by omega) hge
        have hhi_p : x.extract (sa[u]'(by omega)) (sa[u]'(by omega) + w u) ++ [a] =
            x.extract (sa[r_hi]'(by omega)) (sa[r_hi]'(by omega) + (w u + 1)) := by
          obtain ⟨suf, hsuf⟩ := hhi_P.2
          have htake := congrArg (List.take (w u + 1)) hsuf
          have hex_len : (x.extract (sa[u]'(by omega)) (sa[u]'(by omega) + w u)).length = w u := by
            rw [length_extract_of_le x hsu_w]; omega
          rw [List.take_append_of_le_length (by rw [List.length_append, hex_len]; simp),
            List.take_of_length_le (by rw [List.length_append, hex_len]; simp)] at htake
          conv_rhs => rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
          exact htake
        apply hhi_max (r_hi + 1) (by omega)
        refine ⟨by omega, ?_⟩
        rw [hhi_p, hex, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
        exact List.take_prefix _ _
    rcases eq_or_lt_of_le (le_trans hlo_le_rw hrw_le_hi) with hEq | hLt
    · -- Case 1: unique suffix `r_w = r_lo = r_hi` → leaf edge `v = x.length + r_w`!
      have hrw_lo : r_w = r_lo := by omega
      have hrw_hi : r_w = r_hi := by omega
      have hkr_w : w (stLeafKey w r_w) = w u ∧ lcpTreeL w u ≤ stLeafKey w r_w ∧
          stLeafKey w r_w ≤ lcpTreeR w x.length u := by
        have hru := hP_in_u r_w ⟨hr_w_n, hSu_a_pref⟩
        have hLleR : lcpTreeL w u ≤ lcpTreeR w x.length u :=
          le_trans (lcpTreeL_le w u) (le_lcpTreeR w x.length u)
        unfold stLeafKey
        by_cases hr0 : r_w = 0
        · rw [ite_eq_left hr0]
          have h0_in : lcpTreeL w u ≤ 0 ∧ 0 ≤ lcpTreeR w x.length u := ⟨by omega, by omega⟩
          have hge := lcpTree_min_on_interval (w := w) (m := x.length) h0_in.1 h0_in.2
          have hle : w 0 ≤ w u := by rw [← hr0, hrw_hi]; exact hP_bd_right
          exact ⟨by omega, h0_in.1, h0_in.2⟩
        · rw [ite_eq_right hr0]
          have hleL : w (r_w - 1) ≤ w u := by rw [hrw_lo]; exact hP_bd_left (by omega)
          have hleR : w r_w ≤ w u := by rw [hrw_hi]; exact hP_bd_right
          by_cases hcmp : w (r_w - 1) ≥ w r_w
          · rw [ite_eq_left hcmp]
            have hge : w u ≤ w (r_w - 1) := by
              by_cases h1 : lcpTreeL w u ≤ r_w - 1
              · exact lcpTree_min_on_interval (w := w) (m := x.length) h1 (by omega)
              · have h2 : w u ≤ w r_w :=
                  lcpTree_min_on_interval (w := w) (m := x.length) (by omega) (by omega)
                omega
            have hin : lcpTreeL w u ≤ r_w - 1 := by
              by_contra hlt
              have hlt' := canon_strict_left hs hu_lt hu_can (by omega)
              rw [show lcpTreeL w u - 1 = r_w - 1 by omega] at hlt'
              omega
            exact ⟨by omega, hin, by omega⟩
          · rw [ite_eq_right hcmp]
            have hge : w u ≤ w r_w := by
              by_cases h1 : r_w ≤ lcpTreeR w x.length u
              · exact lcpTree_min_on_interval (w := w) (m := x.length) (by omega) h1
              · have h2 : w u ≤ w (r_w - 1) :=
                  lcpTree_min_on_interval (w := w) (m := x.length) (by omega) (by omega)
                omega
            have hin : r_w ≤ lcpTreeR w x.length u := by
              by_contra hgt
              have hlt' := lcpTreeR_spec_succ (w := w) (m := x.length) hu_lt (by omega)
              rw [show lcpTreeR w x.length u + 1 = r_w by omega] at hlt'
              omega
            exact ⟨by omega, by omega, hin⟩
      have hkr_lt : stLeafKey w r_w < x.length := by unfold stLeafKey; split_ifs <;> omega
      have hrep_kr : rep (stLeafKey w r_w) = u :=
        rep_eq_of_mem_same_weight hs hu_lt hu_can hkr_lt hkr_w.1 hkr_w.2.1 hkr_w.2.2
      obtain ⟨hpos_rw, hch_rw⟩ := hP_char r_w ⟨hr_w_n, hSu_a_pref⟩
      have hchild_eq : child (u * σ + (a - 1)) = x.length + r_w := by
        have hpos_p : sa[r_w]'(by omega) + w (rep (stLeafKey w r_w)) < x.length := by
          rw [hrep_kr]; exact hpos_rw
        have h := hchild_leaf r_w hr_w_n hpos_p
        have harg : rep (stLeafKey w r_w) * σ +
            (x[sa[r_w]'(by omega) + w (rep (stLeafKey w r_w))]'hpos_p - 1) =
            u * σ + (a - 1) := by
          congr 1
          · rw [hrep_kr]
          · congr 1; simp only [hrep_kr]; exact hch_rw
        exact (congrArg child harg).symm.trans h
      dsimp only
      rw [hchild_eq, hocc_leaf r_w hr_w_n, hdepth_leaf r_w hr_w_n]
      have hw_le : word.length ≤ x.length - sa[r_w]'(by omega) := by omega
      refine ⟨by omega, fun _ => hw_le, ?_⟩
      rw [min_eq_left hw_le, List.take_length, hsr_w, hpos_eq]
    · -- Case 2: `r_lo < r_hi` → internal canonical node `q = rep k`!
      obtain ⟨k, hk_lt, hLk, hlo_k, hk_hi, hhi_R, hk_min⟩ :=
        lcpTree_exists_lca (w := w) (m := x.length) hLt (le_of_lt hhi_lt)
      have hwk_gt : w u < w k := by
        have hge := hP_lcp_ge r_lo r_hi hlo_P hhi_P hLt
        have hle := lcpLen_le_getElem_lcpArray hsa (a := r_lo) (b := r_hi) (k := k)
          hlo_k hk_hi (by omega)
        rw [hw_eq k hk_lt]; omega
      have hLk_eq : lcpTreeL w k = r_lo := by
        apply le_antisymm hLk
        by_contra hlt
        have hge := lcpTree_min_on_interval (w := w) (m := x.length) (k := k) (j := r_lo - 1)
          (by omega) (by have := le_lcpTreeR w x.length k; omega)
        have hle := hP_bd_left (by omega)
        omega
      have hRk_eq : lcpTreeR w x.length k = r_hi - 1 := by
        apply le_antisymm _ hhi_R
        by_contra hgt
        have hge := lcpTree_min_on_interval (w := w) (m := x.length) (k := k) (j := r_hi)
          (by omega) (by omega)
        have hle := hP_bd_right
        omega
      set q := rep k
      have hq_lt : q < x.length := hs.hrep_lt k hk_lt
      have hq_can : rep q = q := hs.hrep_idem k hk_lt
      have hwq_eq : w q = w k := hs.hrep_w k hk_lt
      have hLq_le_Rq : lcpTreeL w q ≤ lcpTreeR w x.length q :=
        le_trans (lcpTreeL_le w q) (le_lcpTreeR w x.length q)
      have hLq_le_Lk : lcpTreeL w q ≤ lcpTreeL w k := hs.hrep_L k hk_lt
      have hRk_le_Rq : lcpTreeR w x.length k ≤ lcpTreeR w x.length q := hs.hrep_R k hk_lt
      have hLq_eq : lcpTreeL w q = r_lo := by
        apply le_antisymm (le_trans hLq_le_Lk (le_of_eq hLk_eq))
        by_contra hlt
        have hge := lcpTree_min_on_interval (w := w) (m := x.length) (k := q) (j := r_lo - 1)
          (by omega) (by have := le_lcpTreeR w x.length k; omega)
        have hle := hP_bd_left (by omega)
        omega
      have hRq_eq : lcpTreeR w x.length q = r_hi - 1 := by
        apply le_antisymm _ (le_trans hhi_R hRk_le_Rq)
        by_contra hgt
        have hge := lcpTree_min_on_interval (w := w) (m := x.length) (k := q) (j := r_hi)
          (by omega) (by omega)
        have hle := hP_bd_right
        omega
      have hq_ne_root : q ≠ root := fun heq => by rw [heq, hw_root] at hwq_eq; omega
      have hpar_lt := hs.hpar_lt q hq_lt
      have hpar_in_u : lcpTreeL w u ≤ par q ∧ par q ≤ lcpTreeR w x.length u ∧
          w (par q) = w u := by
        have hlo_u := hP_in_u r_lo hlo_P
        have hhi_u := hP_in_u r_hi hhi_P
        have hLu_u := lcpTreeL_le w u
        have hu_Ru := le_lcpTreeR w x.length u
        rcases hs.hpar_child q hq_lt hq_ne_root with ⟨_, hLc, hRc⟩ | ⟨_, hLc, hRc⟩
        · have hpar_eq : par q = r_hi := by omega
          have hpar_le_Ru : par q ≤ lcpTreeR w x.length u := by
            by_contra hgt
            have hpar_eq_Ru1 : r_hi = lcpTreeR w x.length u + 1 := by omega
            have hlt_Ru1 := lcpTreeR_spec_succ (w := w) (m := x.length) hu_lt (by omega)
            rw [← hpar_eq_Ru1] at hlt_Ru1
            have hLu_lt_lo : lcpTreeL w u < r_lo := by
              by_contra hle'
              have hmin_q := lcpTree_min_on_interval (w := w) (m := x.length) (k := q) (j := u)
                (by omega) (by omega)
              omega
            have hge_lo1 := lcpTree_min_on_interval (w := w) (m := x.length) (k := u)
              (j := r_lo - 1) (by omega) (by omega)
            have hpred_p := lcpTreeL_spec_pred (w := w) (k := par q) (by omega)
            rw [hLc, hLq_eq, hpar_eq] at hpred_p
            omega
          have hge := lcpTree_min_on_interval (w := w) (m := x.length) (k := u) (j := par q)
            (by omega) hpar_le_Ru
          have hle : w (par q) ≤ w u := hpar_eq ▸ hP_bd_right
          exact ⟨by omega, hpar_le_Ru, by omega⟩
        · have hpar_eq : par q = r_lo - 1 := by omega
          have hpos_lo : 0 < r_lo := by omega
          have hLu_le_par : lcpTreeL w u ≤ par q := by
            by_contra hlt
            have hlo_eq_Lu : r_lo = lcpTreeL w u := by omega
            have hlt_Lu := canon_strict_left hs hu_lt hu_can (by omega)
            rw [← hlo_eq_Lu, ← hpar_eq] at hlt_Lu
            have hhi_lt_Ru1 : r_hi - 1 < lcpTreeR w x.length u := by
              by_contra hge'
              have hmin_q := lcpTree_min_on_interval (w := w) (m := x.length) (k := q) (j := u)
                (by omega) (by omega)
              omega
            have hge_hi := lcpTree_min_on_interval (w := w) (m := x.length) (k := u) (j := r_hi)
              (by omega) (by omega)
            have hsucc_p := lcpTreeR_spec_succ (w := w) (m := x.length) (k := par q) hpar_lt
              (by omega)
            rw [hRc, hRq_eq, show r_hi - 1 + 1 = r_hi by omega] at hsucc_p
            omega
          have hge := lcpTree_min_on_interval (w := w) (m := x.length) (k := u) (j := par q)
            hLu_le_par (by omega)
          have hle : w (par q) ≤ w u := hpar_eq ▸ hP_bd_left hpos_lo
          exact ⟨hLu_le_par, by omega, by omega⟩
      have hrep_par : rep (par q) = u :=
        rep_eq_of_mem_same_weight hs hu_lt hu_can hpar_lt hpar_in_u.2.2 hpar_in_u.1 hpar_in_u.2.1
      have hq_in_P : lcpTreeL w q ≤ q ∧ q ≤ lcpTreeR w x.length q :=
        ⟨lcpTreeL_le w q, le_lcpTreeR w x.length q⟩
      have hq_range : r_lo ≤ q ∧ q < r_hi := by omega
      have hq_lcp_lo : w u + 1 ≤ List.lcpLen (T.drop (sa[r_lo]'(by omega)))
          (T.drop (sa[q]'(by omega))) := by
        have h : w q ≤ List.lcpLen (T.drop (sa[r_lo]'(by omega))) (T.drop (sa[q]'(by omega))) :=
          st_interval_lcp_ge hchars_le hsa hq_lt
            (by change lcpTreeL w q ≤ r_lo; omega)
            (by change r_lo ≤ lcpTreeR w x.length q + 1; omega)
            (lcpTreeL_le w q)
            (by change q ≤ lcpTreeR w x.length q + 1; have := le_lcpTreeR w x.length q; omega)
        omega
      have hq_char : ∀ (hpos : sa[q]'(by omega) + w u < x.length),
          x[sa[q]'(by omega) + w u]'hpos = a := by
        intro hpos_q
        obtain ⟨hpos_lo, hch_lo⟩ := hP_char r_lo hlo_P
        have htake := (List.le_lcpLen_iff.mp hq_lcp_lo).2.2
        have hc := congrArg (·[w u]?) htake
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self _),
          List.getElem?_take_of_lt (Nat.lt_succ_self _),
          List.getElem?_drop, List.getElem?_drop,
          List.getElem?_eq_getElem (by simp [T]; omega),
          List.getElem?_eq_getElem (by simp [T]; omega),
          getElem_append_sent_lt hpos_lo, getElem_append_sent_lt hpos_q] at hc
        exact (Option.some.inj hc).symm.trans hch_lo
      have hchild_eq : child (u * σ + (a - 1)) = q := by
        have hpos_q : sa[q]'(by omega) + w u < x.length := by
          have h1 : sa[q]'(by omega) + w q ≤ x.length := st_sa_add_w_le hchars_le hsa hq_lt
          omega
        have hpos_p : sa[q]'(by omega) + w (rep (par q)) < x.length := by
          rw [hrep_par]; exact hpos_q
        have h := hchild_int q hq_lt hq_can hq_ne_root hpos_p
        have harg : rep (par q) * σ +
            (x[sa[q]'(by omega) + w (rep (par q))]'hpos_p - 1) = u * σ + (a - 1) := by
          congr 1
          · rw [hrep_par]
          · congr 1; simp only [hrep_par]; exact hq_char hpos_q
        exact (congrArg child harg).symm.trans h
      dsimp only
      rw [hchild_eq, hocc_int q hq_lt, hdepth_int q hq_lt]
      refine ⟨by omega, fun h => absurd h (by omega), ?_⟩
      have hlcp_qr : w q ≤ List.lcpLen (T.drop (sa[q]'(by omega)))
          (T.drop (sa[r_w]'(by omega))) :=
        st_interval_lcp_ge hchars_le hsa hq_lt (lcpTreeL_le w q)
          (by change q ≤ lcpTreeR w x.length q + 1; have := le_lcpTreeR w x.length q; omega)
          (by change lcpTreeL w q ≤ r_w; omega)
          (by change r_w ≤ lcpTreeR w x.length q + 1; omega)
      set m := min word.length (w q)
      have hsq_m : sa[q]'(by omega) + m ≤ x.length := by
        have h1 : sa[q]'(by omega) + w q ≤ x.length := st_sa_add_w_le hchars_le hsa hq_lt
        omega
      have hsr_m : sa[r_w]'(by omega) + m ≤ x.length := by omega
      have hex := extract_eq_of_le_lcpLen_sent hsq_m hsr_m (le_trans (min_le_right _ _) hlcp_qr)
      rw [hex, hsr_w]
      have htake_ex := List.take_extract x (a := pos) (b := pos + m) (c := pos + word.length)
        (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at htake_ex
      rw [← htake_ex, hpos_eq]

end Papers.arxiv_1810_02099
