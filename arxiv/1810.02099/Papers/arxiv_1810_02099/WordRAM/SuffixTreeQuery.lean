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

public import Papers.arxiv_1810_02099.SquareFree
public import Papers.arxiv_1810_02099.WordRAM.SuffixTreeMath

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Online Chang–Lawler `SQMS_y` Query Engine in `O(|y|)` Word-RAM Time (`SuffixTreeQuery`)

Implements the online query phase of Theorem 1 (`main.tex:207-209`): given the preprocessed
read-only data structure `DS(x)` (containing `x`, `L_x`, and the explicit `σ`-ary suffix tree
`ST(x)`) and an online query string `y[0..m)`, `msQueryProg` computes `SQMS_y[0..m)` in strict
`O(m + 1)` Word-RAM time (`≤ 24 * m + 12` memory operations and `≤ 3 * m + 1` local control work),
completely independent of `|x|` and `σ`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Flat `DS(x)` Layout and Validity Contract -/

/-- Word size of the flat preprocessed data structure `DS(x)` for string length `n` and alphabet
size `σ`: header `[n, σ, root]` (3 words), `x` (`n`), `L_x` (`n`), `depth` (`2n`), `occ` (`2n`),
`slink` (`n`), and explicit `σ`-ary child table (`n * σ`). -/
abbrev sqmsDataSize (n σ : ℕ) : ℕ :=
  3 + 7 * n + n * σ

/-- Read-only validity contract for the flat data structure `DS(x)` stored at `dsBase`. -/
structure SQMSDataValid (x : List ℕ) (σ dsBase : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Alphabet size is positive. -/
  hσ : 1 ≤ σ
  /-- Header word `0` stores `x.length`. -/
  hn_eq : mem dsBase = x.length
  /-- Header word `1` stores `σ`. -/
  hσ_eq : mem (dsBase + 1) = σ
  /-- For nonempty `x`, `DS(x)` stores `x`, `L_x`, and a valid explicit `σ`-ary suffix tree. -/
  hnonempty : 1 ≤ x.length →
    (∀ i (hi : i < x.length), mem (dsBase + 3 + i) = x[i]) ∧
    (∀ i < x.length, mem (dsBase + 3 + x.length + i) = longestSqFreeAt x i) ∧
    ∃ isExp, SuffixTreeValid x σ (mem (dsBase + 2)) isExp
      (fun u => mem (dsBase + 3 + 2 * x.length + u))
      (fun u => mem (dsBase + 3 + 4 * x.length + u))
      (fun u => mem (dsBase + 3 + 6 * x.length + u))
      (fun k => mem (dsBase + 3 + 7 * x.length + k))

/-! ## Chang–Lawler Query Program (`msQueryProg`) -/

/-- Parameter bundle passed to the Chang–Lawler query loop. -/
@[ext] structure MSQueryMeta where
  /-- Length `n ≥ 1` of `x`. -/
  n : ℕ
  /-- Alphabet size `σ ≥ 1`. -/
  σ : ℕ
  /-- Root node index `< n` of `ST(x)`. -/
  root : ℕ
  /-- Base address of read-only `DS(x)`. -/
  dsBase : ℕ
  /-- Base address of query string `y[0..m)`. -/
  yBase : ℕ
  /-- Length `m` of `y`. -/
  m : ℕ
  /-- Base address of output array `SQMS_y[0..m)`. -/
  outBase : ℕ

/-- Tuple encoding of `MSQueryMeta` for `WordEncoding`. -/
@[expose] def MSQueryMeta.equiv : MSQueryMeta ≃ (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) where
  toFun q := ((q.n, q.σ, q.root), (q.dsBase, q.yBase, q.m, q.outBase))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding MSQueryMeta :=
  WordEncoding.ofEquiv MSQueryMeta.equiv

private def msEmitProg (p : MSQueryMeta × (ℕ × ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let q := p.1
  let j := p.2.1; let u := p.2.2.1; let len := p.2.2.2.1; let occVal := p.2.2.2.2
  let lx ← Memory.read (q.dsBase + 3 + q.n + occVal)
  let ans := if len ≤ lx then len else lx
  Memory.write (q.outBase + j) ans
  if len = 0 then
    pure (j + 1, q.root, 0)
  else do
    let su ← Memory.read (q.dsBase + 3 + 6 * q.n + u)
    pure (j + 1, su, len - 1)

private def msExplicitStep (p : MSQueryMeta × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let q := p.1
  let j := p.2.1; let u := p.2.2.1; let len := p.2.2.2
  if j + len < q.m then do
    let ch ← Memory.read (q.yBase + (j + len))
    if 1 ≤ ch then
      if ch ≤ q.σ then do
        let v ← Memory.read (q.dsBase + 3 + 7 * q.n + u * q.σ + (ch - 1))
        if v < 2 * q.n then do
          let dv ← Memory.read (q.dsBase + 3 + 2 * q.n + v)
          if len + 1 = dv then
            if v < q.n then pure (j, v, len + 1)
            else pure (j, u, len + 1)
          else pure (j, u, len + 1)
        else do
          let ou ← Memory.read (q.dsBase + 3 + 4 * q.n + u)
          msEmitProg (q, (j, u, len, ou))
      else do
        let ou ← Memory.read (q.dsBase + 3 + 4 * q.n + u)
        msEmitProg (q, (j, u, len, ou))
    else do
      let ou ← Memory.read (q.dsBase + 3 + 4 * q.n + u)
      msEmitProg (q, (j, u, len, ou))
  else do
    let ou ← Memory.read (q.dsBase + 3 + 4 * q.n + u)
    msEmitProg (q, (j, u, len, ou))

private def msImplicitStep (p : MSQueryMeta × (ℕ × ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let q := p.1
  let j := p.2.1; let u := p.2.2.1; let len := p.2.2.2.1; let du := p.2.2.2.2
  let ch0 ← Memory.read (q.yBase + (j + du))
  let v ← Memory.read (q.dsBase + 3 + 7 * q.n + u * q.σ + (ch0 - 1))
  let dv ← Memory.read (q.dsBase + 3 + 2 * q.n + v)
  if dv ≤ len then
    if v < q.n then pure (j, v, len)
    else do
      let ov ← Memory.read (q.dsBase + 3 + 4 * q.n + v)
      msEmitProg (q, (j, u, len, ov))
  else do
    let ov ← Memory.read (q.dsBase + 3 + 4 * q.n + v)
    if j + len < q.m then do
      let cx ← Memory.read (q.dsBase + 3 + (ov + len))
      let cy ← Memory.read (q.yBase + (j + len))
      if cx = cy then pure (j, u, len + 1)
      else msEmitProg (q, (j, u, len, ov))
    else
      msEmitProg (q, (j, u, len, ov))

private def msQueryStep (p : MSQueryMeta × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let q := p.1
  let j := p.2.1; let u := p.2.2.1; let len := p.2.2.2
  let du ← Memory.read (q.dsBase + 3 + 2 * q.n + u)
  if len = du then
    msExplicitStep (q, (j, u, len))
  else
    msImplicitStep (q, (j, u, len, du))

/-- Online `O(m)` Chang–Lawler `SQMS_y` query program reading `DS(x)` at `dsBase` and `y[0..m)` at
`yBase`, and writing `SQMS_y[0..m)` at `outBase`. -/
def msQueryProg (p : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let dsBase := p.1.1; let yBase := p.1.2
  let m := p.2.1; let outBase := p.2.2
  let n ← Memory.read dsBase
  let σ ← Memory.read (dsBase + 1)
  let root ← Memory.read (dsBase + 2)
  if n = 0 then do
    fillRange ((outBase, 0), m)
    pure ()
  else do
    let q : MSQueryMeta := ⟨n, σ, root, dsBase, yBase, m, outBase⟩
    let _ ← boundedWhile (fun (a : MSQueryMeta) (st : ℕ × ℕ × ℕ) => st.1 < a.m)
      msQueryStep q (3 * m + 1) (0, root, 0)
    pure ()

/-! ## Combinatorial Invariant and Step Preservation -/

private theorem extract_extend_one {a b : List ℕ} {i j d c : ℕ}
    (hi : i + (d + 1) ≤ a.length) (hj : j + (d + 1) ≤ b.length)
    (hpre : a.extract i (i + d) = b.extract j (j + d))
    (ha : a[i + d]? = some c) (hb : b[j + d]? = some c) :
    a.extract i (i + (d + 1)) = b.extract j (j + (d + 1)) := by
  apply List.ext_getElem (by rw [length_extract_of_le a hi, length_extract_of_le b hj]; omega)
  intro t ht1 _
  have ht : t < d + 1 := by rw [length_extract_of_le a hi] at ht1; omega
  have h1 := List.getElem?_extract a (a := i) (b := i + (d + 1)) (k := t) (by omega)
  have h2 := List.getElem?_extract b (a := j) (b := j + (d + 1)) (k := t) (by omega)
  rw [List.getElem?_eq_getElem ht1] at h1
  rw [List.getElem?_eq_getElem (by rw [length_extract_of_le b hj]; omega)] at h2
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
  · have h1' := List.getElem?_extract a (a := i) (b := i + d) (k := t) (by omega)
    have h2' := List.getElem?_extract b (a := j) (b := j + d) (k := t) (by omega)
    rw [hpre] at h1'
    exact Option.some.inj (h1.trans (h1'.symm.trans (h2'.trans h2.symm)))
  · exact Option.some.inj (h1.trans (ha.trans (hb.symm.trans h2.symm)))

private theorem extract_append_singleton {a : List ℕ} {i d c : ℕ}
    (hi : i + (d + 1) ≤ a.length) (hc : a[i + d]? = some c) :
    a.extract i (i + d) ++ [c] = a.extract i (i + (d + 1)) := by
  have hlen1 : (a.extract i (i + d)).length = d := by rw [length_extract_of_le a (by omega)]; omega
  apply List.ext_getElem (by rw [List.length_append, hlen1, List.length_singleton,
    length_extract_of_le a hi]; omega)
  intro t ht1 _
  have ht : t < d + 1 := by rw [List.length_append, hlen1, List.length_singleton] at ht1; omega
  have h2 := List.getElem?_extract a (a := i) (b := i + (d + 1)) (k := t) (by omega)
  rw [List.getElem?_eq_getElem (by rw [length_extract_of_le a hi]; omega)] at h2
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
  · rw [List.getElem_append_left (by omega)]
    have h1 := List.getElem?_extract a (a := i) (b := i + d) (k := t) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj (h1.trans h2.symm)
  · rw [List.getElem_append_right (by omega)]
    simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
    exact Option.some.inj (hc.symm.trans h2.symm)

private theorem extract_prefix_of_le {a : List ℕ} {i d₁ d₂ : ℕ}
    (h12 : d₁ ≤ d₂) (_h2 : i + d₂ ≤ a.length) :
    a.extract i (i + d₁) <+: a.extract i (i + d₂) := by
  have htake := List.take_extract a (a := i) (b := i + d₁) (c := i + d₂) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at htake
  rw [← htake]
  exact List.take_prefix _ _

private theorem extract_drop_one {a : List ℕ} {i d : ℕ} (hd : 1 ≤ d) (h : i + d ≤ a.length) :
    (a.extract i (i + d)).drop 1 = a.extract (i + 1) (i + d) := by
  apply List.ext_getElem (by
    rw [List.length_drop, length_extract_of_le a h, length_extract_of_le a h]; omega)
  intro t ht1 _
  have ht : t < d - 1 := by rw [List.length_drop, length_extract_of_le a h] at ht1; omega
  rw [List.getElem_drop]
  have h1 := List.getElem?_extract a (a := i) (b := i + d) (k := 1 + t) (by omega)
  have h2 := List.getElem?_extract a (a := i + 1) (b := i + d) (k := t) (by omega)
  rw [List.getElem?_eq_getElem (by rw [length_extract_of_le a h]; omega)] at h1
  rw [List.getElem?_eq_getElem (by rw [length_extract_of_le a h]; omega)] at h2
  rw [show i + (1 + t) = i + 1 + t by omega] at h1
  exact Option.some.inj (h1.trans h2.symm)

private theorem char_in_alphabet_of_extract_isInfix {x y : List ℕ} {σ j d k : ℕ}
    (hchars : ∀ i (hi : i < x.length), 1 ≤ x[i] ∧ x[i] ≤ σ)
    (hinf : y.extract j (j + d) <:+: x) (hjd : j + d ≤ y.length) (hk : k < d) :
    1 ≤ y[j + k]'(by omega) ∧ y[j + k]'(by omega) ≤ σ := by
  obtain ⟨pos, hpos_b, hpos_eq⟩ := isInfix_iff_exists_extract.mp hinf
  have hlen : (y.extract j (j + d)).length = d := by rw [length_extract_of_le y hjd]; omega
  have hc := congrArg (·[k]?) hpos_eq
  rw [List.getElem?_extract x (by omega), List.getElem?_extract y (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hc
  rw [← Option.some.inj hc]
  exact hchars (pos + k) (by omega)

private theorem isMatchingStatsAt_of_not_succ {x y : List ℕ} {j len occVal : ℕ}
    (hjb : j + len ≤ y.length) (hob : occVal + len ≤ x.length)
    (heq : x.extract occVal (occVal + len) = y.extract j (j + len))
    (hmax : ¬ (j + (len + 1) ≤ y.length ∧ y.extract j (j + (len + 1)) <:+: x)) :
    IsMatchingStatsAt x y j len occVal := by
  refine ⟨hjb, hob, heq, fun k hkb hinf => ?_⟩
  by_contra hgt
  exact hmax ⟨by omega, (extract_prefix_of_le (by omega) hkb).isInfix.trans hinf⟩

private def MSInv (x y : List ℕ) (isExp : ℕ → Prop) (q : MSQueryMeta) (s0 : Memory.State)
    (st : ℕ × ℕ × ℕ) (t : Memory.State) : Prop :=
  let j := st.1; let u := st.2.1; let len := st.2.2
  let depth := fun v => s0.mem (q.dsBase + 3 + 2 * q.n + v)
  let occ := fun v => s0.mem (q.dsBase + 3 + 4 * q.n + v)
  j ≤ q.m ∧ j + len ≤ q.m ∧ isExp u ∧ depth u ≤ len ∧
  x.extract (occ u) (occ u + depth u) = y.extract j (j + depth u) ∧
  y.extract j (j + len) <:+: x ∧
  (∀ j' < j, t.mem (q.outBase + j') = sqmsAt x y j') ∧
  (∀ addr, (addr < q.outBase ∨ q.outBase + q.m ≤ addr) → t.mem addr = s0.mem addr) ∧
  t.frontier = s0.frontier

private theorem msInv_init {x y : List ℕ} {σ : ℕ} {isExp : ℕ → Prop} {q : MSQueryMeta}
    {s0 : Memory.State}
    (hst : SuffixTreeValid x σ q.root isExp
      (fun v => s0.mem (q.dsBase + 3 + 2 * q.n + v))
      (fun v => s0.mem (q.dsBase + 3 + 4 * q.n + v))
      (fun v => s0.mem (q.dsBase + 3 + 6 * q.n + v))
      (fun k => s0.mem (q.dsBase + 3 + 7 * q.n + k)))
    (_hn : q.n = x.length) :
    MSInv x y isExp q s0 (0, q.root, 0) s0 := by
  have h0 : s0.mem (q.dsBase + 3 + 2 * q.n + q.root) = 0 := hst.hroot_depth
  refine ⟨Nat.zero_le _, Nat.zero_le _, hst.hroot_exp, ?_, ?_, ?_,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  · dsimp only; omega
  · dsimp only; simp [h0]
  · simp

private theorem msEmitProg_spec {x y : List ℕ} {σ : ℕ} {isExp : ℕ → Prop} {q : MSQueryMeta}
    {s0 t : Memory.State} {j u len occVal : ℕ}
    (hn : q.n = x.length) (hm : q.m = y.length)
    (hL : ∀ i < x.length, s0.mem (q.dsBase + 3 + x.length + i) = longestSqFreeAt x i)
    (hst : SuffixTreeValid x σ q.root isExp
      (fun v => s0.mem (q.dsBase + 3 + 2 * q.n + v))
      (fun v => s0.mem (q.dsBase + 3 + 4 * q.n + v))
      (fun v => s0.mem (q.dsBase + 3 + 6 * q.n + v))
      (fun k => s0.mem (q.dsBase + 3 + 7 * q.n + k)))
    (hdisj_ds : Disj q.dsBase (sqmsDataSize q.n q.σ) q.outBase q.m)
    (hinv : MSInv x y isExp q s0 (j, u, len) t) (hjm : j < q.m)
    (hocc_lt : occVal < x.length)
    (hms : IsMatchingStatsAt x y j len occVal) :
    let res := (Memory.spec 0).clientResult t (msEmitProg (q, (j, u, len, occVal)))
    let t' := (Memory.spec 0).clientState t (msEmitProg (q, (j, u, len, occVal)))
    let depth := fun v => s0.mem (q.dsBase + 3 + 2 * q.n + v)
    MSInv x y isExp q s0 res t' ∧
    3 * j + len + depth u < 3 * res.1 + res.2.2 + depth res.2.1 ∧
    memoryCost (msEmitProg (q, (j, u, len, occVal))) t ≤ 3 := by
  dsimp only [MSInv] at hinv
  obtain ⟨_, hjl, hu_exp, hdu_le, hSu_eq, hinf, hout, hpres, hfr⟩ := hinv
  have hu_lt : u < x.length := hst.hexp_lt u hu_exp
  dsimp only [sqmsDataSize] at hdisj_ds
  have hlx_eq : t.mem (q.dsBase + 3 + q.n + occVal) = longestSqFreeAt x occVal := by
    rw [hpres _ (by rcases hdisj_ds with h | h <;> omega), hn]; exact hL occVal hocc_lt
  have hsu_eq : t.mem (q.dsBase + 3 + 6 * q.n + u) = s0.mem (q.dsBase + 3 + 6 * q.n + u) :=
    hpres _ (by rcases hdisj_ds with h | h <;> omega)
  have hsq : (if len ≤ longestSqFreeAt x occVal then len else longestSqFreeAt x occVal) =
      sqmsAt x y j := by
    rw [sqmsAt_eq_min_matchingStats hms, Nat.min_def]
  have hpres_upd : ∀ addr, (addr < q.outBase ∨ q.outBase + q.m ≤ addr) →
      Function.update t.mem (q.outBase + j) (sqmsAt x y j) addr = s0.mem addr := fun addr ha => by
    rw [Function.update_of_ne (by omega)]; exact hpres addr ha
  have hout_upd : ∀ j' < j + 1,
      Function.update t.mem (q.outBase + j) (sqmsAt x y j) (q.outBase + j') = sqmsAt x y j' := by
    intro j' hj'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
    · rw [Function.update_of_ne (by omega)]; exact hout j' hlt
    · rw [Function.update_self]
  unfold msEmitProg; dsimp only
  by_cases hlen0 : len = 0
  · rw [clientResult_bind_read, clientState_bind_read, hlx_eq, hsq,
      clientResult_bind_write, clientState_bind_write, ite_eq_left hlen0,
      clientResult_pure, clientState_pure]
    have hdu0 : s0.mem (q.dsBase + 3 + 2 * q.n + u) = 0 := by omega
    dsimp only [MSInv]
    refine ⟨⟨by omega, by omega, hst.hroot_exp, ?_, ?_, by simp, hout_upd, hpres_upd, hfr⟩, ?_, ?_⟩
    · have := hst.hroot_depth; omega
    · have := hst.hroot_depth; simp [this]
    · have := hst.hroot_depth; omega
    · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      omega
  · rw [clientResult_bind_read, clientState_bind_read, hlx_eq, hsq,
      clientResult_bind_write, clientState_bind_write, ite_eq_right hlen0,
      clientResult_bind_read, clientState_bind_read, clientResult_pure, clientState_pure]
    have hsu_ne : q.dsBase + 3 + 6 * q.n + u ≠ q.outBase + j := by
      rcases hdisj_ds with h | h <;> omega
    dsimp only
    rw [Function.update_of_ne hsu_ne, hsu_eq]
    obtain ⟨hsu_exp, hsu_0, hsu_pos⟩ := hst.hslink u hu_exp
    have hinf_next : y.extract (j + 1) (j + 1 + (len - 1)) <:+: x := by
      rw [show j + 1 + (len - 1) = j + len by omega,
        ← extract_drop_one (by omega) (by omega)]
      exact (List.drop_suffix 1 _).isInfix.trans hinf
    have hdu_and_eq : s0.mem (q.dsBase + 3 + 2 * q.n + s0.mem (q.dsBase + 3 + 6 * q.n + u)) ≤
          len - 1 ∧
        x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + s0.mem (q.dsBase + 3 + 6 * q.n + u)))
          (s0.mem (q.dsBase + 3 + 4 * q.n + s0.mem (q.dsBase + 3 + 6 * q.n + u)) +
            s0.mem (q.dsBase + 3 + 2 * q.n + s0.mem (q.dsBase + 3 + 6 * q.n + u))) =
          y.extract (j + 1) (j + 1 +
            s0.mem (q.dsBase + 3 + 2 * q.n + s0.mem (q.dsBase + 3 + 6 * q.n + u))) ∧
        3 * j + len + s0.mem (q.dsBase + 3 + 2 * q.n + u) <
          3 * (j + 1) + (len - 1) +
            s0.mem (q.dsBase + 3 + 2 * q.n + s0.mem (q.dsBase + 3 + 6 * q.n + u)) := by
      by_cases hdu0 : s0.mem (q.dsBase + 3 + 2 * q.n + u) = 0
      · rw [hsu_0 hdu0, hst.hroot_depth]
        refine ⟨Nat.zero_le _, by simp, by omega⟩
      · obtain ⟨hd_eq, hex_eq⟩ := hsu_pos (by omega)
        refine ⟨by omega, ?_, by omega⟩
        rw [hex_eq, hd_eq, show j + 1 + (s0.mem (q.dsBase + 3 + 2 * q.n + u) - 1) =
          j + s0.mem (q.dsBase + 3 + 2 * q.n + u) by omega,
          ← extract_drop_one (a := x) (by omega) (hst.hnode_bounds u (by omega)),
          ← extract_drop_one (a := y) (by omega) (by omega), hSu_eq]
    dsimp only [MSInv]
    refine ⟨⟨by omega, by omega, hsu_exp, hdu_and_eq.1, hdu_and_eq.2.1, hinf_next,
      hout_upd, hpres_upd, hfr⟩, hdu_and_eq.2.2, ?_⟩
    simp only [memoryCost_bind', memoryCost_read, clientResult_read,
      memoryCost_write, memoryCost_pure]
    omega

private theorem msQueryStep_spec {x y : List ℕ} {σ : ℕ} {isExp : ℕ → Prop} {q : MSQueryMeta}
    {s0 t : Memory.State} {st : ℕ × ℕ × ℕ}
    (hn : q.n = x.length) (hσ_eq : q.σ = σ) (hm : q.m = y.length)
    (hx : ∀ i (hi : i < x.length), s0.mem (q.dsBase + 3 + i) = x[i])
    (hL : ∀ i < x.length, s0.mem (q.dsBase + 3 + x.length + i) = longestSqFreeAt x i)
    (hy : ∀ i (hi : i < y.length), s0.mem (q.yBase + i) = y[i])
    (hst : SuffixTreeValid x σ q.root isExp
      (fun v => s0.mem (q.dsBase + 3 + 2 * q.n + v))
      (fun v => s0.mem (q.dsBase + 3 + 4 * q.n + v))
      (fun v => s0.mem (q.dsBase + 3 + 6 * q.n + v))
      (fun k => s0.mem (q.dsBase + 3 + 7 * q.n + k)))
    (hdisj_ds : Disj q.dsBase (sqmsDataSize q.n q.σ) q.outBase q.m)
    (hdisj_y : Disj q.yBase q.m q.outBase q.m)
    (hinv : MSInv x y isExp q s0 st t) (hjm : st.1 < q.m) :
    let res := (Memory.spec 0).clientResult t (msQueryStep (q, st))
    let t' := (Memory.spec 0).clientState t (msQueryStep (q, st))
    let depth := fun v => s0.mem (q.dsBase + 3 + 2 * q.n + v)
    MSInv x y isExp q s0 res t' ∧
    3 * st.1 + st.2.2 + depth st.2.1 < 3 * res.1 + res.2.2 + depth res.2.1 ∧
    memoryCost (msQueryStep (q, st)) t ≤ 10 := by
  rcases st with ⟨j, u, len⟩
  have hinv_orig : MSInv x y isExp q s0 (j, u, len) t := hinv
  dsimp only [MSInv] at hinv
  obtain ⟨_, hjl, hu_exp, hdu_le, hSu_eq, hinf, hout, hpres, hfr⟩ := hinv
  have hu_lt : u < x.length := hst.hexp_lt u hu_exp
  have hσ1 : 1 ≤ σ := hst.hσ
  dsimp only [sqmsDataSize] at hdisj_ds hdisj_y
  have hread_d : ∀ v < 2 * q.n, t.mem (q.dsBase + 3 + 2 * q.n + v) =
      s0.mem (q.dsBase + 3 + 2 * q.n + v) := fun v hv =>
    hpres _ (by rcases hdisj_ds with h | h <;> omega)
  have hread_o : ∀ v < 2 * q.n, t.mem (q.dsBase + 3 + 4 * q.n + v) =
      s0.mem (q.dsBase + 3 + 4 * q.n + v) := fun v hv =>
    hpres _ (by rcases hdisj_ds with h | h <;> omega)
  have hread_x : ∀ i (hi : i < x.length), t.mem (q.dsBase + 3 + i) = x[i] := fun i hi => by
    rw [hpres _ (by rcases hdisj_ds with h | h <;> omega)]; exact hx i hi
  have hread_y : ∀ i (hi : i < y.length), t.mem (q.yBase + i) = y[i] := fun i hi => by
    rw [hpres _ (by rcases hdisj_y with h | h <;> omega)]; exact hy i hi
  have hread_c : ∀ a, 1 ≤ a → a ≤ σ →
      t.mem (q.dsBase + 3 + 7 * q.n + u * q.σ + (a - 1)) =
      s0.mem (q.dsBase + 3 + 7 * q.n + u * q.σ + (a - 1)) := fun a ha1 ha2 => by
    have hmul : u * q.σ + q.σ ≤ q.n * q.σ := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    exact hpres _ (by rcases hdisj_ds with h | h <;> omega)
  set du := s0.mem (q.dsBase + 3 + 2 * q.n + u)
  have hdu_t : t.mem (q.dsBase + 3 + 2 * q.n + u) = du := hread_d u (by omega)
  unfold msQueryStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
    clientState_read, clientResult_read, hdu_t]
  by_cases hlen_du : len = du
  · -- Branch A: at explicit node `u` (`len = du`)
    rw [ite_eq_left hlen_du]
    unfold msExplicitStep; dsimp only
    have hou_lt : s0.mem (q.dsBase + 3 + 4 * q.n + u) < x.length :=
      hst.hnode_occ_lt u (by omega)
    have hou_bd : s0.mem (q.dsBase + 3 + 4 * q.n + u) + len ≤ x.length := by
      rw [hlen_du]; exact hst.hnode_bounds u (by omega)
    have heq_u : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + u))
        (s0.mem (q.dsBase + 3 + 4 * q.n + u) + len) = y.extract j (j + len) := by
      rw [hlen_du]; exact hSu_eq
    have hemit_u : ¬ (j + (len + 1) ≤ y.length ∧ y.extract j (j + (len + 1)) <:+: x) →
        let prog := Memory.read (q.dsBase + 3 + 4 * q.n + u) >>= fun ou =>
          msEmitProg (q, (j, u, len, ou))
        MSInv x y isExp q s0 ((Memory.spec 0).clientResult t prog)
            ((Memory.spec 0).clientState t prog) ∧
          3 * j + len + du <
            3 * ((Memory.spec 0).clientResult t prog).1 +
              ((Memory.spec 0).clientResult t prog).2.2 +
              s0.mem (q.dsBase + 3 + 2 * q.n + ((Memory.spec 0).clientResult t prog).2.1) ∧
          memoryCost prog t ≤ 4 := fun hmax => by
      dsimp only
      rw [clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
        clientState_read, clientResult_read, hread_o u (by omega)]
      have hsp := msEmitProg_spec hn hm hL hst hdisj_ds hinv_orig hjm hou_lt
        (isMatchingStatsAt_of_not_succ (by omega) hou_bd heq_u hmax)
      exact ⟨hsp.1, hsp.2.1, by omega⟩
    by_cases hjlm : j + len < q.m
    · rw [ite_eq_left hjlm, clientResult_bind_read, clientState_bind_read, memoryCost_bind',
        memoryCost_read, clientState_read, clientResult_read, hread_y (j + len) (by omega)]
      set ch := y[j + len]'(by omega)
      by_cases hch1 : 1 ≤ ch
      · rw [ite_eq_left hch1]
        by_cases hch2 : ch ≤ q.σ
        · rw [ite_eq_left hch2, clientResult_bind_read, clientState_bind_read, memoryCost_bind',
            memoryCost_read, clientState_read, clientResult_read,
            hread_c ch hch1 (by omega)]
          set v := s0.mem (q.dsBase + 3 + 7 * q.n + u * q.σ + (ch - 1))
          have hv_eq : s0.mem (q.dsBase + 3 + 7 * q.n + (u * σ + (ch - 1))) = v := by
            rw [← hσ_eq]; simp only [v, Nat.add_assoc]
          by_cases hvn : v < 2 * q.n
          · rw [ite_eq_left hvn, clientResult_bind_read, clientState_bind_read, memoryCost_bind',
              memoryCost_read, clientState_read, clientResult_read, hread_d v hvn]
            set dv := s0.mem (q.dsBase + 3 + 2 * q.n + v)
            have hclt := hst.hchild_lt u hu_exp ch hch1 (by omega) (by rw [hv_eq]; omega)
            rw [hv_eq] at hclt
            obtain ⟨hdu_lt_dv, hv_exp, hv_pref, hv_ch⟩ := hclt
            have hv_bd : s0.mem (q.dsBase + 3 + 4 * q.n + v) + dv ≤ x.length :=
              hst.hnode_bounds v (by omega)
            have hex_ext : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + v))
                (s0.mem (q.dsBase + 3 + 4 * q.n + v) + (len + 1)) =
                y.extract j (j + (len + 1)) := by
              rw [hlen_du]
              exact extract_extend_one (by omega) (by omega) (hv_pref.trans hSu_eq) hv_ch
                (by rw [List.getElem?_eq_getElem (by omega)]; simp only [ch, hlen_du])
            have hinf_ext : y.extract j (j + (len + 1)) <:+: x :=
              hex_ext ▸ List.extract_isInfix _ _ _
            by_cases hdv_eq : len + 1 = dv
            · rw [ite_eq_left hdv_eq]
              by_cases hv_int : v < q.n
              · rw [ite_eq_left hv_int, clientResult_pure, clientState_pure, memoryCost_pure]
                dsimp only [MSInv]
                refine ⟨⟨by omega, by omega, hv_exp (by omega), by dsimp only [dv] at hdv_eq; omega,
                  by rw [show s0.mem (q.dsBase + 3 + 2 * q.n + v) = len + 1 from hdv_eq.symm]
                     exact hex_ext, hinf_ext, hout, hpres, hfr⟩,
                  by dsimp only [du, dv] at hdv_eq ⊢; omega, by omega⟩
              · rw [ite_eq_right hv_int, clientResult_pure, clientState_pure, memoryCost_pure]
                dsimp only [MSInv]
                exact ⟨⟨by omega, by omega, hu_exp, by dsimp only [du] at hlen_du ⊢; omega,
                  hSu_eq, hinf_ext, hout, hpres, hfr⟩, by omega, by omega⟩
            · rw [ite_eq_right hdv_eq, clientResult_pure, clientState_pure, memoryCost_pure]
              dsimp only [MSInv]
              exact ⟨⟨by omega, by omega, hu_exp, by dsimp only [du] at hlen_du ⊢; omega,
                hSu_eq, hinf_ext, hout, hpres, hfr⟩, by omega, by omega⟩
          · rw [ite_eq_right hvn]
            have hno : ¬ (j + (len + 1) ≤ y.length ∧ y.extract j (j + (len + 1)) <:+: x) := by
              rintro ⟨hjb1, hinf1⟩
              have hpre1 : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + u))
                  (s0.mem (q.dsBase + 3 + 4 * q.n + u) + du) ++ [ch] <+:
                  y.extract j (j + (len + 1)) := by
                have hSu_du : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + u))
                    (s0.mem (q.dsBase + 3 + 4 * q.n + u) + du) = y.extract j (j + du) := hSu_eq
                rw [hSu_du, ← hlen_du,
                  extract_append_singleton hjb1 (by rw [List.getElem?_eq_getElem (by omega)])]
              have hc := (hst.hchild_complete u hu_exp ch hch1 (by omega)
                (y.extract j (j + (len + 1))) hpre1 hinf1).1
              rw [hv_eq] at hc; omega
            have hres := hemit_u hno
            exact ⟨hres.1, hres.2.1, by omega⟩
        · rw [ite_eq_right hch2]
          have hno : ¬ (j + (len + 1) ≤ y.length ∧ y.extract j (j + (len + 1)) <:+: x) := by
            rintro ⟨hjb1, hinf1⟩
            have hc := char_in_alphabet_of_extract_isInfix hst.hchars hinf1 hjb1
              (Nat.lt_succ_self len)
            omega
          have hres := hemit_u hno
          exact ⟨hres.1, hres.2.1, by omega⟩
      · rw [ite_eq_right hch1]
        have hno : ¬ (j + (len + 1) ≤ y.length ∧ y.extract j (j + (len + 1)) <:+: x) := by
          rintro ⟨hjb1, hinf1⟩
          have hc := char_in_alphabet_of_extract_isInfix hst.hchars hinf1 hjb1
            (Nat.lt_succ_self len)
          omega
        have hres := hemit_u hno
        exact ⟨hres.1, hres.2.1, by omega⟩
    · rw [ite_eq_right hjlm]
      have hres := hemit_u (fun h => by omega)
      exact ⟨hres.1, hres.2.1, by omega⟩
  · -- Branch B: mid-edge below `u` (`du < len`)
    rw [ite_eq_right hlen_du]
    unfold msImplicitStep; dsimp only
    have hdu_lt : du < len := by dsimp only [du]; omega
    have hch0_bd := char_in_alphabet_of_extract_isInfix hst.hchars hinf (by omega) hdu_lt
    set ch0 := y[j + du]'(by omega)
    have hpre_cur : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + u))
        (s0.mem (q.dsBase + 3 + 4 * q.n + u) + du) ++ [ch0] <+:
        y.extract j (j + len) := by
      have hSu_du : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + u))
          (s0.mem (q.dsBase + 3 + 4 * q.n + u) + du) = y.extract j (j + du) := hSu_eq
      rw [hSu_du, extract_append_singleton (by omega)
        (by rw [List.getElem?_eq_getElem (by omega)])]
      exact extract_prefix_of_le (by omega) (by omega)
    have hcomp := hst.hchild_complete u hu_exp ch0 hch0_bd.1 hch0_bd.2
      (y.extract j (j + len)) hpre_cur hinf
    set v := s0.mem (q.dsBase + 3 + 7 * q.n + u * q.σ + (ch0 - 1))
    have hv_eq : s0.mem (q.dsBase + 3 + 7 * q.n + (u * σ + (ch0 - 1))) = v := by
      rw [← hσ_eq]; simp only [v, Nat.add_assoc]
    rw [hv_eq] at hcomp
    obtain ⟨hv_lt, hv_leaf, hv_match⟩ := hcomp
    have hclt := hst.hchild_lt u hu_exp ch0 hch0_bd.1 hch0_bd.2 (by rw [hv_eq]; exact hv_lt)
    rw [hv_eq] at hclt
    obtain ⟨hdu_lt_dv, hv_exp, _, _⟩ := hclt
    set dv := s0.mem (q.dsBase + 3 + 2 * q.n + v)
    have hlen_yex : (y.extract j (j + len)).length = len := by
      rw [length_extract_of_le y (by omega)]; omega
    rw [hlen_yex] at hv_leaf hv_match
    rw [clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
      clientState_read, clientResult_read, hread_y (j + du) (by omega),
      clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
      clientState_read, clientResult_read, hread_c ch0 hch0_bd.1 hch0_bd.2,
      clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
      clientState_read, clientResult_read, hread_d v (by omega)]
    by_cases hdv_le : dv ≤ len
    · rw [ite_eq_left hdv_le]
      by_cases hv_int : v < q.n
      · -- Rescan down to explicit child `v`
        rw [ite_eq_left hv_int, clientResult_pure, clientState_pure, memoryCost_pure]
        have hSv_eq : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + v))
            (s0.mem (q.dsBase + 3 + 4 * q.n + v) + dv) = y.extract j (j + dv) := by
          rw [min_eq_right hdv_le] at hv_match
          rw [hv_match]
          have ht := List.take_extract y (a := j) (b := j + dv) (c := j + len) (by omega) (by omega)
          rwa [Nat.add_sub_cancel_left] at ht
        dsimp only [MSInv]
        have hlt_dv : du < dv := hdu_lt_dv
        exact ⟨⟨by omega, hjl, hv_exp (by omega), hdv_le, hSv_eq, hinf, hout, hpres, hfr⟩,
          by change 3 * j + len + du < 3 * j + len + dv; omega, by omega⟩
      · -- Leaf `v` with `dv = len` → emit!
        rw [ite_eq_right hv_int, clientResult_bind_read, clientState_bind_read, memoryCost_bind',
          memoryCost_read, clientState_read, clientResult_read, hread_o v (by omega)]
        have hlen_eq_dv : len = dv := by have := hv_leaf (by omega); omega
        have hov_lt : s0.mem (q.dsBase + 3 + 4 * q.n + v) < x.length :=
          hst.hnode_occ_lt v hv_lt
        have hov_bd : s0.mem (q.dsBase + 3 + 4 * q.n + v) + len ≤ x.length := by
          rw [hlen_eq_dv]; exact hst.hnode_bounds v hv_lt
        have heq_v : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + v))
            (s0.mem (q.dsBase + 3 + 4 * q.n + v) + len) = y.extract j (j + len) := by
          rw [min_eq_left (by omega), List.take_of_length_le (by omega)] at hv_match
          exact hv_match
        have hno : ¬ (j + (len + 1) ≤ y.length ∧ y.extract j (j + (len + 1)) <:+: x) := by
          rintro ⟨hjb1, hinf1⟩
          have hpre1 : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + u))
              (s0.mem (q.dsBase + 3 + 4 * q.n + u) + du) ++ [ch0] <+:
              y.extract j (j + (len + 1)) :=
            hpre_cur.trans (extract_prefix_of_le (by omega) hjb1)
          have hlf := (hst.hchild_complete u hu_exp ch0 hch0_bd.1 hch0_bd.2
            (y.extract j (j + (len + 1))) hpre1 hinf1).2.1
          rw [hv_eq, length_extract_of_le y hjb1] at hlf
          have := hlf (by omega); omega
        have hsp := msEmitProg_spec hn hm hL hst hdisj_ds hinv_orig hjm hov_lt
          (isMatchingStatsAt_of_not_succ (by omega) hov_bd heq_v hno)
        exact ⟨hsp.1, hsp.2.1, by omega⟩
    · -- Strictly inside edge `(u, v)`: `len < dv`
      rw [ite_eq_right hdv_le, clientResult_bind_read, clientState_bind_read, memoryCost_bind',
        memoryCost_read, clientState_read, clientResult_read, hread_o v (by omega)]
      set ov := s0.mem (q.dsBase + 3 + 4 * q.n + v)
      have hov_lt : ov < x.length := hst.hnode_occ_lt v hv_lt
      have hov_bd : ov + dv ≤ x.length := hst.hnode_bounds v hv_lt
      have heq_v : x.extract ov (ov + len) = y.extract j (j + len) := by
        rw [min_eq_left (by omega), List.take_of_length_le (by omega)] at hv_match
        exact hv_match
      by_cases hjlm : j + len < q.m
      · rw [ite_eq_left hjlm, clientResult_bind_read, clientState_bind_read, memoryCost_bind',
          memoryCost_read, clientState_read, clientResult_read, hread_x (ov + len) (by omega),
          clientResult_bind_read, clientState_bind_read, memoryCost_bind', memoryCost_read,
          clientState_read, clientResult_read, hread_y (j + len) (by omega)]
        by_cases hch_eq : x[ov + len]'(by omega) = y[j + len]'(by omega)
        · rw [ite_eq_left hch_eq, clientResult_pure, clientState_pure, memoryCost_pure]
          have hex_ext := extract_extend_one (a := x) (b := y) (by omega) (by omega) heq_v
            (by rw [List.getElem?_eq_getElem (by omega)])
            (by rw [List.getElem?_eq_getElem (by omega), hch_eq])
          have hinf_ext : y.extract j (j + (len + 1)) <:+: x :=
            hex_ext ▸ List.extract_isInfix _ _ _
          dsimp only [MSInv]
          exact ⟨⟨by omega, by omega, hu_exp, by omega, hSu_eq,
            hinf_ext, hout, hpres, hfr⟩, by omega, by omega⟩
        · rw [ite_eq_right hch_eq]
          have hno : ¬ (j + (len + 1) ≤ y.length ∧ y.extract j (j + (len + 1)) <:+: x) := by
            rintro ⟨hjb1, hinf1⟩
            have hpre1 : x.extract (s0.mem (q.dsBase + 3 + 4 * q.n + u))
                (s0.mem (q.dsBase + 3 + 4 * q.n + u) + du) ++ [ch0] <+:
                y.extract j (j + (len + 1)) :=
              hpre_cur.trans (extract_prefix_of_le (by omega) hjb1)
            have hmt := (hst.hchild_complete u hu_exp ch0 hch0_bd.1 hch0_bd.2
              (y.extract j (j + (len + 1))) hpre1 hinf1).2.2
            have hlen1 : (y.extract j (j + (len + 1))).length = len + 1 := by
              rw [length_extract_of_le y hjb1]; omega
            rw [hv_eq, hlen1, min_eq_left (by omega), List.take_of_length_le (by omega)] at hmt
            have hc := congrArg (·[len]?) hmt
            rw [List.getElem?_extract x (by omega),
              List.getElem?_extract y (by omega),
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hc
            exact hch_eq (Option.some.inj hc)
          have hsp := msEmitProg_spec hn hm hL hst hdisj_ds hinv_orig hjm hov_lt
            (isMatchingStatsAt_of_not_succ (by omega) (by omega) heq_v hno)
          exact ⟨hsp.1, hsp.2.1, by omega⟩
      · rw [ite_eq_right hjlm]
        have hsp := msEmitProg_spec hn hm hL hst hdisj_ds hinv_orig hjm hov_lt
          (isMatchingStatsAt_of_not_succ (by omega) (by omega) heq_v (fun h => by omega))
        exact ⟨hsp.1, hsp.2.1, by omega⟩

/-! ## Top-Level Functional Specification of `msQueryProg` -/

/-- Functional correctness and `O(m)` memory-cost bound of `msQueryProg` (completely independent of
`|x|` and `σ`). -/
theorem msQueryProg_spec {x y : List ℕ} {σ dsBase yBase outBase : ℕ} {s : Memory.State}
    (hds : SQMSDataValid x σ dsBase s.mem)
    (hy : ∀ j (hj : j < y.length), s.mem (yBase + j) = y[j])
    (hdisj_ds : Disj dsBase (sqmsDataSize x.length σ) outBase y.length)
    (hdisj_y : Disj yBase y.length outBase y.length) :
    let s' := (Memory.spec 0).clientState s (msQueryProg ((dsBase, yBase), (y.length, outBase)))
    (∀ j < y.length, s'.mem (outBase + j) = sqmsAt x y j) ∧
    (∀ addr, (addr < outBase ∨ outBase + y.length ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (msQueryProg ((dsBase, yBase), (y.length, outBase))) s ≤ 30 * y.length + 12 := by
  dsimp only
  unfold msQueryProg; dsimp only
  rw [clientState_bind_read, hds.hn_eq, clientState_bind_read, hds.hσ_eq, clientState_bind_read,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hds.hn_eq,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hds.hσ_eq,
    memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
  by_cases hn0 : x.length = 0
  · rw [ite_eq_left hn0, clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
    have hx_nil : x = [] := List.eq_nil_of_length_eq_zero hn0
    have ⟨hf1, hf2⟩ := fillRange_spec outBase 0 y.length s
    have hmc := memoryCost_fillRange_le outBase 0 y.length s
    refine ⟨fun j hj => ?_, hf2, frontier_fillRange _ _ _ _, by omega⟩
    rw [hf1 j hj, hx_nil]
    symm
    have ⟨hjb, hinf, _⟩ := sqmsAt_spec (x := ([] : List ℕ)) (y := y) (j := j) (le_of_lt hj)
    have hlen0 := hinf.length_le
    rw [length_extract_of_le y hjb] at hlen0
    simp at hlen0; omega
  · rw [ite_eq_right hn0, clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
    obtain ⟨hx_mem, hL_mem, isExp, hst⟩ := hds.hnonempty (by omega)
    set q : MSQueryMeta := ⟨x.length, σ, s.mem (dsBase + 2), dsBase, yBase, y.length, outBase⟩
    have hstep := fun st t (hi : MSInv x y isExp q s st t) (hg : st.1 < q.m) =>
      msQueryStep_spec rfl rfl rfl hx_mem hL_mem hy hst hdisj_ds hdisj_y hi hg
    have hinv0 := msInv_init (q := q) (y := y) hst rfl
    have hinv1 := boundedWhile_invariant_of
      (guard := fun (a : MSQueryMeta) (st : ℕ × ℕ × ℕ) => st.1 < a.m) (body := msQueryStep) (d := q)
      (I := MSInv x y isExp q s) (fun st t hi hg => (hstep st t hi hg).1)
      (3 * y.length + 1) (0, s.mem (dsBase + 2), 0) s hinv0
    have hstop := boundedWhile_stops_of_measure
      (guard := fun (a : MSQueryMeta) (st : ℕ × ℕ × ℕ) => st.1 < a.m) (body := msQueryStep) (d := q)
      (I := MSInv x y isExp q s)
      (rank := fun st _ => 3 * q.m - (3 * st.1 + st.2.2 +
        s.mem (q.dsBase + 3 + 2 * q.n + st.2.1)))
      (fun st _ hi hr => by
        dsimp only [MSInv] at hi ⊢
        have := hi.1; have := hi.2.1; have := hi.2.2.2.1
        omega)
      (fun st t hi hg => by
        obtain ⟨hi', hinc, _⟩ := hstep st t hi hg
        dsimp only [MSInv] at hi hi' hinc
        have := hi.1; have := hi.2.1; have := hi.2.2.2.1
        have := hi'.1; have := hi'.2.1; have := hi'.2.2.2.1
        exact ⟨hi', by omega⟩)
      (fuel := 3 * y.length + 1) (a := (0, s.mem (dsBase + 2), 0)) (s := s) hinv0
      (by dsimp only [q]; omega)
    have hmc1 := memoryCost_boundedWhile_le_potential
      (guard := fun (a : MSQueryMeta) (st : ℕ × ℕ × ℕ) => st.1 < a.m) (body := msQueryStep) (d := q)
      (I := MSInv x y isExp q s)
      (Φ := fun st _ => 10 * (3 * q.m - (3 * st.1 + st.2.2 +
        s.mem (q.dsBase + 3 + 2 * q.n + st.2.1))))
      (fun st t hi hg => by
        obtain ⟨hi', hinc, hmc⟩ := hstep st t hi hg
        dsimp only [MSInv] at hi hi' hinc
        have := hi.1; have := hi.2.1; have := hi.2.2.2.1
        have := hi'.1; have := hi'.2.1; have := hi'.2.2.2.1
        exact ⟨hi', by omega⟩)
      (3 * y.length + 1) (0, s.mem (dsBase + 2), 0) s hinv0
    dsimp only [MSInv] at hinv1
    have hqm : q.m = y.length := rfl
    have hqout : q.outBase = outBase := rfl
    have hj_eq : ((Memory.spec 0).clientResult s
        (boundedWhile (fun (a : MSQueryMeta) (st : ℕ × ℕ × ℕ) => st.1 < a.m) msQueryStep q
          (3 * y.length + 1) (0, s.mem (dsBase + 2), 0))).1 = y.length := by
      have := hinv1.1; omega
    have hmc1' : memoryCost
        (boundedWhile (fun (a : MSQueryMeta) (st : ℕ × ℕ × ℕ) => st.1 < a.m) msQueryStep q
          (3 * y.length + 1) (0, s.mem (dsBase + 2), 0)) s ≤ 30 * y.length := by
      have h0 : 10 * (3 * q.m - (3 * 0 + 0 +
          s.mem (q.dsBase + 3 + 2 * q.n + s.mem (dsBase + 2)))) ≤ 30 * y.length := by
        rw [hqm]; omega
      exact le_trans hmc1 h0
    refine ⟨fun j hj => by rw [← hqout]; exact hinv1.2.2.2.2.2.2.1 j (by omega),
      fun addr ha => hinv1.2.2.2.2.2.2.2.1 addr (by omega),
      hinv1.2.2.2.2.2.2.2.2, by omega⟩

/-! ## Word-RAM Realization and Admissibility -/

private theorem msEmitProg_realizes :
    Realizes .exact msEmitProg (WordEncoding.encode (α := MSQueryMeta × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w p _ =>
        let q := p.1; let j := p.2.1; let u := p.2.2.1; let len := p.2.2.2.1
        let occVal := p.2.2.2.2
        j < q.m ∧ u < q.n ∧ occVal < q.n ∧ len ≤ q.m ∧
        Fits w (q.dsBase + sqmsDataSize q.n q.σ) ∧ Fits w (q.outBase + q.m))
      (fun _ _ => 0) := by
  unfold msEmitProg
  realize
  all_goals
    obtain ⟨hjm, hun, hov, hlm, hfds, hfout⟩ := h
    dsimp only [sqmsDataSize] at hfds
    first
      | exact hfds.of_le (by omega)
      | exact hfout.of_le (by omega)
      | omega

private theorem msExplicitStep_realizes :
    Realizes .exact msExplicitStep (WordEncoding.encode (α := MSQueryMeta × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w p s =>
        let q := p.1; let j := p.2.1; let u := p.2.2.1; let len := p.2.2.2
        j < q.m ∧ j + len ≤ q.m ∧ u < q.n ∧
        s.mem (q.dsBase + 3 + 4 * q.n + u) < q.n ∧
        Fits w (q.dsBase + sqmsDataSize q.n q.σ) ∧ Fits w (q.yBase + q.m) ∧
        Fits w (q.outBase + q.m))
      (fun _ _ => 0) := by
  unfold msExplicitStep
  realize [msEmitProg_realizes]
  all_goals
    obtain ⟨hjm, hjl, hun, hou, hfds, hfy, hfout⟩ := h
    dsimp only [sqmsDataSize] at hfds ⊢
    have hmul : d.2.2.1 * d.1.σ + d.1.σ ≤ d.1.n * d.1.σ := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    first
      | exact hfds.of_le (by omega)
      | exact hfy.of_le (by omega)
      | exact hfout.of_le (by omega)
      | exact hou
      | omega

private theorem msImplicitStep_realizes :
    Realizes .exact msImplicitStep (WordEncoding.encode (α := MSQueryMeta × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w p s =>
        let q := p.1; let j := p.2.1; let u := p.2.2.1; let len := p.2.2.2.1; let du := p.2.2.2.2
        let ch0 := s.mem (q.yBase + (j + du))
        let v := s.mem (q.dsBase + 3 + 7 * q.n + u * q.σ + (ch0 - 1))
        let dv := s.mem (q.dsBase + 3 + 2 * q.n + v)
        let ov := s.mem (q.dsBase + 3 + 4 * q.n + v)
        j < q.m ∧ j + len ≤ q.m ∧ u < q.n ∧ du < len ∧
        1 ≤ ch0 ∧ ch0 ≤ q.σ ∧ v < 2 * q.n ∧ ov < q.n ∧ ov + dv ≤ q.n ∧
        Fits w (q.dsBase + sqmsDataSize q.n q.σ) ∧ Fits w (q.yBase + q.m) ∧
        Fits w (q.outBase + q.m))
      (fun _ _ => 0) := by
  unfold msImplicitStep
  realize [msEmitProg_realizes]
  all_goals
    dsimp only at h
    obtain ⟨hjm, hjl, hun, hdu, hch1, hch2, hv_lt, hov_lt, hov_bd, hfds, hfy, hfout⟩ := h
    dsimp only [sqmsDataSize] at hfds ⊢
    have hmul : d.2.2.1 * d.1.σ + d.1.σ ≤ d.1.n * d.1.σ := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    first
      | exact hfds.of_le (by omega)
      | exact hfy.of_le (by omega)
      | exact hfout.of_le (by omega)
      | exact hov_lt
      | omega

private theorem msQueryStep_realizes :
    Realizes .exact msQueryStep (WordEncoding.encode (α := MSQueryMeta × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w p s =>
        let q := p.1; let j := p.2.1; let u := p.2.2.1; let len := p.2.2.2
        let du := s.mem (q.dsBase + 3 + 2 * q.n + u)
        j < q.m ∧ j + len ≤ q.m ∧ u < q.n ∧ du ≤ len ∧
        s.mem (q.dsBase + 3 + 4 * q.n + u) < q.n ∧
        (du < len →
          let ch0 := s.mem (q.yBase + (j + du))
          let v := s.mem (q.dsBase + 3 + 7 * q.n + u * q.σ + (ch0 - 1))
          let dv := s.mem (q.dsBase + 3 + 2 * q.n + v)
          let ov := s.mem (q.dsBase + 3 + 4 * q.n + v)
          1 ≤ ch0 ∧ ch0 ≤ q.σ ∧ v < 2 * q.n ∧ ov < q.n ∧ ov + dv ≤ q.n) ∧
        Fits w (q.dsBase + sqmsDataSize q.n q.σ) ∧ Fits w (q.yBase + q.m) ∧
        Fits w (q.outBase + q.m))
      (fun _ _ => 0) := by
  unfold msQueryStep
  realize [msExplicitStep_realizes, msImplicitStep_realizes]
  all_goals
    dsimp only at h
    obtain ⟨hjm, hjl, hun, hdu, hou, himp, hfds, hfy, hfout⟩ := h
    dsimp only [sqmsDataSize] at hfds ⊢
    first
      | exact hfds.of_le (by omega)
      | exact hfy.of_le (by omega)
      | exact hfout.of_le (by omega)
      | exact hou
      | exact (himp (by omega)).1
      | exact (himp (by omega)).2.1
      | exact (himp (by omega)).2.2.1
      | exact (himp (by omega)).2.2.2.1
      | exact (himp (by omega)).2.2.2.2
      | omega

/-- Exact Word-RAM realization of `msQueryProg` with `O(m)` local control work (`3 * m + 1`),
completely independent of `|x|` and `σ`. -/
theorem msQueryProg_realizes :
    Realizes .exact msQueryProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let dsBase := p.1.1; let yBase := p.1.2; let m := p.2.1; let outBase := p.2.2
        ∃ (x y : List ℕ) (σ : ℕ), y.length = m ∧ SQMSDataValid x σ dsBase s.mem ∧
          (∀ j (hj : j < y.length), s.mem (yBase + j) = y[j]) ∧
          Disj dsBase (sqmsDataSize x.length σ) outBase m ∧
          Disj yBase m outBase m ∧
          Fits w (dsBase + sqmsDataSize x.length σ) ∧ Fits w (yBase + m) ∧
          Fits w (outBase + m) ∧ Fits w (3 * m + 1))
      (fun p _ => 3 * p.2.1 + 1) := by
  unfold msQueryProg
  realize [fillRange_realizes, msQueryStep_realizes]
  all_goals
    obtain ⟨x, y, σ, hm, hds, hy, hdisj_ds, hdisj_y, hfds, hfy, hfout, hf3m⟩ := h
    have hn_eq := hds.hn_eq; have hσ_eq := hds.hσ_eq
    try exact hfds.of_le (by dsimp [sqmsDataSize]; omega)
    try exact hfout
    try omega
  · intro _
    obtain ⟨hx_mem, hL_mem, isExp, hst⟩ := hds.hnonempty (by omega)
    set q : MSQueryMeta := ⟨x.length, σ, s.mem (d.1.1 + 2), d.1.1, d.1.2, d.2.1, d.2.2⟩
    let g := fun (a : MSQueryMeta) (st : ℕ × ℕ × ℕ) => st.1 < a.m
    have hstep := fun st t (hi : MSInv x y isExp q s st t) (hg : g q st) =>
      msQueryStep_spec rfl rfl hm.symm hx_mem hL_mem hy hst hdisj_ds hdisj_y hi hg
    rw [hn_eq, hσ_eq]
    refine whileSafe_of_measure_pure (guard := g) (body := msQueryStep) _ w q
      (I := MSInv x y isExp q s)
      (rank := fun st _ => 3 * q.m - (3 * st.1 + st.2.2 +
        s.mem (q.dsBase + 3 + 2 * q.n + st.2.1)))
      (fun st _ hi hr => by
        dsimp only [g, MSInv] at hi ⊢; have := hi.1; have := hi.2.1; have := hi.2.2.2.1; omega)
      (fun st t hi hg => by
        obtain ⟨hi', hinc, _⟩ := hstep st t hi hg
        dsimp only [MSInv, g] at hi hi' hg hinc
        have hqn : q.n = x.length := rfl; have hqm : q.m = d.2.1 := rfl
        have hqds : q.dsBase = d.1.1 := rfl; have hqy : q.yBase = d.1.2 := rfl
        have hqout : q.outBase = d.2.2 := rfl
        have hu_lt := hst.hexp_lt st.2.1 hi.2.2.1
        have hpres := hi.2.2.2.2.2.2.2.1
        have hjl_y : st.1 + st.2.2 ≤ y.length := by have := hi.2.1; omega
        dsimp only [sqmsDataSize] at hdisj_ds hdisj_y
        have hdu_eq : t.mem (d.1.1 + 3 + 2 * x.length + st.2.1) =
            s.mem (d.1.1 + 3 + 2 * x.length + st.2.1) :=
          hpres _ (by rcases hdisj_ds with h | h <;> omega)
        have hou_eq : t.mem (d.1.1 + 3 + 4 * x.length + st.2.1) =
            s.mem (d.1.1 + 3 + 4 * x.length + st.2.1) :=
          hpres _ (by rcases hdisj_ds with h | h <;> omega)
        refine ⟨⟨hg, hi.2.1, hu_lt, by rw [hdu_eq]; exact hi.2.2.2.1,
          by rw [hou_eq]; exact hst.hnode_occ_lt _ (by omega), fun hdu_lt => ?_,
          hfds, hfy, hfout⟩, hi', ?_⟩
        · rw [hdu_eq] at hdu_lt
          set du := s.mem (d.1.1 + 3 + 2 * x.length + st.2.1)
          have hdu_lt' : du < st.2.2 := hdu_lt
          have hch0_t : t.mem (d.1.2 + (st.1 + du)) = y[st.1 + du]'(by omega) := by
            rw [hpres _ (by rcases hdisj_y with h | h <;> omega)]
            exact hy _ (by omega)
          have hch0_bd := char_in_alphabet_of_extract_isInfix hst.hchars hi.2.2.2.2.2.1
            hjl_y hdu_lt'
          have hpre_cur : x.extract (s.mem (d.1.1 + 3 + 4 * x.length + st.2.1))
              (s.mem (d.1.1 + 3 + 4 * x.length + st.2.1) + du) ++
                [y[st.1 + du]'(by omega)] <+:
              y.extract st.1 (st.1 + st.2.2) := by
            have hSu_du : x.extract (s.mem (d.1.1 + 3 + 4 * x.length + st.2.1))
                (s.mem (d.1.1 + 3 + 4 * x.length + st.2.1) + du) =
                y.extract st.1 (st.1 + du) := hi.2.2.2.2.1
            rw [hSu_du, extract_append_singleton (by omega)
              (by rw [List.getElem?_eq_getElem (by omega)])]
            exact extract_prefix_of_le (by omega) hjl_y
          have hv_lt := (hst.hchild_complete st.2.1 hi.2.2.1 _ hch0_bd.1 hch0_bd.2
            (y.extract st.1 (st.1 + st.2.2)) hpre_cur hi.2.2.2.2.2.1).1
          have hmul : st.2.1 * σ + σ ≤ x.length * σ := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          have hc_eq : t.mem (d.1.1 + 3 + 7 * x.length + st.2.1 * σ +
              (y[st.1 + du]'(by omega) - 1)) =
              s.mem (d.1.1 + 3 + 7 * x.length + (st.2.1 * σ +
                (y[st.1 + du]'(by omega) - 1))) := by
            rw [hpres _ (by rcases hdisj_ds with h | h <;> omega)]
            simp only [Nat.add_assoc]
          dsimp only
          rw [hdu_eq, hch0_t, hc_eq,
            hpres _ (by rcases hdisj_ds with h | h <;> omega),
            hpres _ (by rcases hdisj_ds with h | h <;> omega)]
          exact ⟨hch0_bd.1, hch0_bd.2, hv_lt, hst.hnode_occ_lt _ hv_lt, hst.hnode_bounds _ hv_lt⟩
        · have := hi.1; have := hi.2.1; have := hi.2.2.2.1
          have := hi'.1; have := hi'.2.1; have := hi'.2.2.2.1
          omega)
      (fuel := 3 * d.2.1 + 1) (a := (0, q.root, 0)) (s := s) (msInv_init (q := q) hst rfl)
      (by dsimp only [q]; omega)

private theorem validHistory_msEmitProg {w : ℕ} {q : MSQueryMeta} {j u len occVal : ℕ}
    {t : Memory.State} (hwf : Memory.WellFormed w t)
    (hjm : j < q.m) (hun : u < q.n) (hov : occVal < q.n)
    (hds : q.dsBase + sqmsDataSize q.n q.σ ≤ t.frontier)
    (hout : q.outBase + q.m ≤ t.frontier) (hlen : Fits w len) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (msEmitProg (q, (j, u, len, occVal)))) := by
  dsimp only [sqmsDataSize] at hds
  unfold msEmitProg; dsimp only
  refine validHistory_read_bind (by omega) ?_
  have hfit_ans : Fits w (if len ≤ t.mem (q.dsBase + 3 + q.n + occVal) then len
      else t.mem (q.dsBase + 3 + q.n + occVal)) := by
    split_ifs
    · exact hlen
    · exact hwf.mem_fits _
  refine validHistory_write_bind (by omega) hfit_ans ?_
  exact validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun _ => validHistory_read_bind (by dsimp only; omega) (validHistory_pure _ _ _))

/-- Admissibility of `msQueryProg`. -/
theorem validHistory_msQueryProg {w : ℕ} {x y : List ℕ} {σ dsBase yBase outBase : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hds : SQMSDataValid x σ dsBase s.mem)
    (hy : ∀ j (hj : j < y.length), s.mem (yBase + j) = y[j])
    (hdisj_ds : Disj dsBase (sqmsDataSize x.length σ) outBase y.length)
    (hdisj_y : Disj yBase y.length outBase y.length)
    (hds_fr : dsBase + sqmsDataSize x.length σ ≤ s.frontier)
    (hy_fr : yBase + y.length ≤ s.frontier) (hout_fr : outBase + y.length ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (msQueryProg ((dsBase, yBase), (y.length, outBase)))) := by
  have hds_fr' := hds_fr; dsimp only [sqmsDataSize] at hds_fr'
  unfold msQueryProg; dsimp only
  refine validHistory_read_bind (by omega) ?_
  rw [hds.hn_eq]
  refine validHistory_read_bind (by omega) ?_
  rw [hds.hσ_eq]
  refine validHistory_read_bind (by omega) ?_
  refine validHistory_ite
    (fun _ => validHistory_bind_step (validHistory_fillRange hwf hout_fr (fits_zero w))
      (validHistory_pure _ _ _))
    fun hn0 => ?_
  obtain ⟨hx_mem, hL_mem, isExp, hst⟩ := hds.hnonempty (by omega)
  set q : MSQueryMeta := ⟨x.length, σ, s.mem (dsBase + 2), dsBase, yBase, y.length, outBase⟩
  let g := fun (a : MSQueryMeta) (st : ℕ × ℕ × ℕ) => st.1 < a.m
  have haux : ∀ fuel st t, Memory.WellFormed w t → MSInv x y isExp q s st t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (boundedWhile g msQueryStep q fuel st)) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _; exact validHistory_pure _ _ _
    | succ fuel ih =>
      intro st t hwft hi
      rw [show boundedWhile g msQueryStep q (fuel + 1) st =
        if g q st then (msQueryStep (q, st)).bind (boundedWhile g msQueryStep q fuel)
        else pure st from rfl]
      refine validHistory_ite (fun hg => ?_) (fun _ => validHistory_pure _ _ _)
      have hnext := (msQueryStep_spec rfl rfl rfl hx_mem hL_mem hy hst hdisj_ds hdisj_y hi hg).1
      rcases st with ⟨j, u, len⟩
      dsimp only [MSInv, g, q] at hi hg
      have hu_lt := hst.hexp_lt u hi.2.2.1
      have hpres := hi.2.2.2.2.2.2.2.1
      have hfrt : t.frontier = s.frontier := hi.2.2.2.2.2.2.2.2
      dsimp only [sqmsDataSize] at hdisj_ds hdisj_y
      have hdu_t : t.mem (dsBase + 3 + 2 * x.length + u) = s.mem (dsBase + 3 + 2 * x.length + u) :=
        hpres _ (by rcases hdisj_ds with h | h <;> omega)
      have hou_t : t.mem (dsBase + 3 + 4 * x.length + u) = s.mem (dsBase + 3 + 4 * x.length + u) :=
        hpres _ (by rcases hdisj_ds with h | h <;> omega)
      have hfit_len : Fits w len := hwft.frontier_fits.of_le (by have := hi.2.1; omega)
      have hstep_v : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (msQueryStep (q, (j, u, len)))) := by
        unfold msQueryStep; dsimp only [q]
        refine validHistory_read_bind (by omega) ?_
        rw [hdu_t]
        refine validHistory_ite (fun _ => ?_) (fun hne => ?_)
        · unfold msExplicitStep; dsimp only [q]
          have hem : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (do
              let ou ← Memory.read (dsBase + 3 + 4 * x.length + u)
              msEmitProg (q, (j, u, len, ou)))) :=
            validHistory_read_bind (by omega) (by
              rw [hou_t]
              exact validHistory_msEmitProg hwft hg hu_lt (hst.hnode_occ_lt u (by omega))
                (by rw [hfrt]; exact hds_fr) (by rw [hfrt]; exact hout_fr) hfit_len)
          refine validHistory_ite (fun hjlm => ?_) (fun _ => hem)
          refine validHistory_read_bind (by omega) ?_
          refine validHistory_ite (fun hch1 => ?_) (fun _ => hem)
          refine validHistory_ite (fun hch2 => ?_) (fun _ => hem)
          have hmul : u * σ + σ ≤ x.length * σ := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          refine validHistory_read_bind (by omega) ?_
          refine validHistory_ite (fun hvn => ?_) (fun _ => hem)
          refine validHistory_read_bind (by omega) ?_
          exact validHistory_ite
            (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
              (fun _ => validHistory_pure _ _ _))
            (fun _ => validHistory_pure _ _ _)
        · unfold msImplicitStep; dsimp only [q]
          set du := s.mem (dsBase + 3 + 2 * x.length + u)
          have hjl_y : j + len ≤ y.length := hi.2.1
          have hdu_lt : du < len := by have := hi.2.2.2.1; omega
          have hch0_t : t.mem (yBase + (j + du)) = y[j + du]'(by omega) := by
            rw [hpres _ (by rcases hdisj_y with h | h <;> omega)]
            exact hy _ (by omega)
          have hch0_bd := char_in_alphabet_of_extract_isInfix hst.hchars hi.2.2.2.2.2.1
            hjl_y hdu_lt
          have hpre_cur : x.extract (s.mem (dsBase + 3 + 4 * x.length + u))
              (s.mem (dsBase + 3 + 4 * x.length + u) + du) ++
                [y[j + du]'(by omega)] <+: y.extract j (j + len) := by
            have hSu_du : x.extract (s.mem (dsBase + 3 + 4 * x.length + u))
                (s.mem (dsBase + 3 + 4 * x.length + u) + du) = y.extract j (j + du) :=
              hi.2.2.2.2.1
            rw [hSu_du, extract_append_singleton (by omega)
              (by rw [List.getElem?_eq_getElem (by omega)])]
            exact extract_prefix_of_le (by omega) hjl_y
          have hv_lt := (hst.hchild_complete u hi.2.2.1 _ hch0_bd.1 hch0_bd.2
            (y.extract j (j + len)) hpre_cur hi.2.2.2.2.2.1).1
          have hmul : u * σ + σ ≤ x.length * σ := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          refine validHistory_read_bind (by omega) ?_
          rw [hch0_t]
          refine validHistory_read_bind (by omega) ?_
          have hc_eq : t.mem (dsBase + 3 + 7 * x.length + u * σ +
              (y[j + du]'(by omega) - 1)) =
              s.mem (dsBase + 3 + 7 * x.length + (u * σ +
                (y[j + du]'(by omega) - 1))) := by
            rw [hpres _ (by rcases hdisj_ds with h | h <;> omega)]; simp only [Nat.add_assoc]
          rw [hc_eq]
          set v := s.mem (dsBase + 3 + 7 * x.length + (u * σ +
            (y[j + du]'(by omega) - 1)))
          refine validHistory_read_bind (by omega) ?_
          have hdv_t : t.mem (dsBase + 3 + 2 * x.length + v) =
              s.mem (dsBase + 3 + 2 * x.length + v) :=
            hpres _ (by rcases hdisj_ds with h | h <;> omega)
          have hov_t : t.mem (dsBase + 3 + 4 * x.length + v) =
              s.mem (dsBase + 3 + 4 * x.length + v) :=
            hpres _ (by rcases hdisj_ds with h | h <;> omega)
          rw [hdv_t]
          have hov_lt := hst.hnode_occ_lt v hv_lt
          have hov_bd := hst.hnode_bounds v hv_lt
          refine validHistory_ite
            (fun _ => validHistory_ite (fun _ => validHistory_pure _ _ _)
              (fun _ => validHistory_read_bind (by omega) (by
                rw [hov_t]
                exact validHistory_msEmitProg hwft hg hu_lt hov_lt (by rw [hfrt]; exact hds_fr)
                  (by rw [hfrt]; exact hout_fr) hfit_len)))
            fun hdv_gt => ?_
          refine validHistory_read_bind (by omega) ?_
          rw [hov_t]
          refine validHistory_ite
            (fun hjlm => validHistory_read_bind (by omega)
              (validHistory_read_bind (by omega)
                (validHistory_ite (fun _ => validHistory_pure _ _ _)
                  (fun _ => validHistory_msEmitProg hwft hg hu_lt hov_lt
                    (by rw [hfrt]; exact hds_fr) (by rw [hfrt]; exact hout_fr) hfit_len))))
            (fun _ => validHistory_msEmitProg hwft hg hu_lt hov_lt
              (by rw [hfrt]; exact hds_fr) (by rw [hfrt]; exact hout_fr) hfit_len)
      exact validHistory_bind_step hstep_v (ih _ _ (wellFormed_clientState hwft hstep_v) hnext)
  exact validHistory_bind_step (haux (3 * y.length + 1) (0, q.root, 0) s hwf (msInv_init hst rfl))
    (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
