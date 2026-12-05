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

public import Papers.arxiv_1810_02099.WordRAM.SuffixTreeBuildPasses

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Suffix Tree Internal and Leaf Edge Insertion Passes (`SuffixTreeBuildEdges`)

Implements the linear-time Pass-3 and Pass-4 construction passes of the explicit `σ`-ary suffix
tree `ST(x)`:

1. `stIntEdgesProg`: writes all canonical internal-node edges into `child[0..n * σ)`.
2. `stLeafEdgesProg`: writes all leaf edges into `child[0..n * σ)` without overwriting internal
   edges.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Pass 3: Canonical Internal-Node Edges (`stIntEdgesProg`) -/

private def stIntEdgesBody (p : (STBuildArgs × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let a := p.1.1; let root := p.1.2; let q := p.2.1; let rq := p.2.2
  if rq = q ∧ q ≠ root then do
    let pq ← Memory.read (a.wsBase + 7 * a.n + 6 + q)
    let pnode ← Memory.read (a.wsBase + 8 * a.n + 6 + pq)
    let wp ← Memory.read (a.wsBase + 3 * a.n + 6 + pnode)
    let saq ← Memory.read (a.wsBase + a.n + 3 + q)
    if saq + wp < a.n then do
      let ch ← Memory.read (a.xBase + (saq + wp))
      Memory.write (a.childBase + (pnode * a.σ + (ch - 1))) q
    else pure ()
  else pure ()

private theorem memoryCost_stIntEdgesBody_le (a : STBuildArgs) (root q rq : ℕ) (s : Memory.State) :
    memoryCost (stIntEdgesBody ((a, root), (q, rq))) s ≤ 6 := by
  unfold stIntEdgesBody; dsimp only
  exact memoryCost_ite_le (k := 6)
    (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 2)
        (memoryCost_read_bind_le fun _ _ => (memoryCost_write _ _ _).le)
        (by rw [memoryCost_pure]; omega))
    (by rw [memoryCost_pure]; omega)

private theorem frontier_stIntEdgesBody (a : STBuildArgs) (root q rq : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (stIntEdgesBody ((a, root), (q, rq)))).frontier =
      s.frontier := by
  unfold stIntEdgesBody; dsimp only
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read, clientState_bind_read]
    split_ifs
    · rw [clientState_bind_read, clientState_write]
    · rw [clientState_pure]
  · rw [clientState_pure]

private theorem mem_stIntEdgesBody_outside {a : STBuildArgs} {root q rq addr : ℕ}
    {s : Memory.State}
    (hp : s.mem (a.wsBase + 8 * a.n + 6 + s.mem (a.wsBase + 7 * a.n + 6 + q)) < a.n)
    (hch : ∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ)
    (ha : addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) :
    ((Memory.spec 0).clientState s (stIntEdgesBody ((a, root), (q, rq)))).mem addr =
      s.mem addr := by
  unfold stIntEdgesBody; dsimp only
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read, clientState_bind_read]
    split_ifs with hlt
    · rw [clientState_bind_read, clientState_write]; dsimp only
      have h1 := hch _ hlt
      have hmul : (s.mem (a.wsBase + 8 * a.n + 6 + s.mem (a.wsBase + 7 * a.n + 6 + q)) + 1) * a.σ ≤
          a.n * a.σ := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Function.update_of_ne (by omega) _ _
    · rw [clientState_pure]
  · rw [clientState_pure]

private def stIntEdgesStep (p : (STBuildArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let a := p.1.1; let root := p.1.2; let q := p.2
  let rq ← Memory.read (a.wsBase + 8 * a.n + 6 + q)
  stIntEdgesBody ((a, root), (q, rq))
  pure (q + 1)

/-- Linear-time pass inserting all canonical internal-node edges into `child[0..n * σ)`. -/
def stIntEdgesProg (p : STBuildArgs × ℕ) : Memory.Prog Unit := do
  let _ ← iterate stIntEdgesStep p p.1.n 0
  pure ()

/-- Specification of `stIntEdgesProg`: populates every canonical internal child slot uniquely in
`≤ 7 * n` memory ops while preserving all cells outside `child[0..n * σ)`. -/
theorem stIntEdgesProg_spec {a : STBuildArgs} {root : ℕ} {x sa : List ℕ} {s : Memory.State}
    (hv : STBuildValid a s.mem)
    (hx_len : x.length = a.n)
    (hx_mem : ∀ i (hi : i < x.length), s.mem (a.xBase + i) = x[i])
    (hsa : IsSuffixArray (x ++ [a.σ + 1]) sa)
    (hsa_mem : ∀ i (hi : i < sa.length), s.mem (a.wsBase + a.n + 3 + i) = sa[i])
    (hw_mem : ∀ k < a.n, s.mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0)
    (hrep_spec : LCPTreeRepSpec
      (fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0)
      (fun k => s.mem (a.wsBase + 4 * a.n + 6 + k))
      (fun k => s.mem (a.wsBase + 5 * a.n + 6 + k))
      (fun k => s.mem (a.wsBase + 7 * a.n + 6 + k))
      (fun k => s.mem (a.wsBase + 8 * a.n + 6 + k))
      x.length root)
    (hchild_init : ∀ idx < a.n * a.σ, s.mem (a.childBase + idx) = 2 * a.n) :
    let s' := (Memory.spec 0).clientState s (stIntEdgesProg (a, root))
    let w := fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0
    let par := fun k => s.mem (a.wsBase + 7 * a.n + 6 + k)
    let rep := fun k => s.mem (a.wsBase + 8 * a.n + 6 + k)
    (∀ idx < a.n * a.σ, s'.mem (a.childBase + idx) ≤ 2 * a.n) ∧
    (∀ q (hq : q < x.length), rep q = q → q ≠ root →
      let p := rep (par q)
      ∀ (hpos : sa[q]'(by rw [hsa.length_eq]; simp; omega) + w p < x.length),
        let ch := x[sa[q]'(by rw [hsa.length_eq]; simp; omega) + w p]'hpos
        s'.mem (a.childBase + (p * a.σ + (ch - 1))) = q) ∧
    (∀ p < x.length, rep p = p → ∀ ch, 1 ≤ ch → ch ≤ a.σ →
      s'.mem (a.childBase + (p * a.σ + (ch - 1))) < 2 * x.length →
      ∃ (q : ℕ) (hq : q < x.length), rep q = q ∧ q ≠ root ∧ rep (par q) = p ∧
        s'.mem (a.childBase + (p * a.σ + (ch - 1))) = q ∧
        x[sa[q]'(by rw [hsa.length_eq]; simp; omega) + w p]? = some ch) ∧
    (∀ addr, (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (stIntEdgesProg (a, root)) s ≤ 7 * a.n := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  set w := fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0
  set par := fun k => s.mem (a.wsBase + 7 * a.n + 6 + k)
  set rep := fun k => s.mem (a.wsBase + 8 * a.n + 6 + k)
  have hchars : ∀ i (hi : i < x.length), 1 ≤ x[i] ∧ x[i] ≤ a.σ := fun i hi => by
    rw [← hx_mem i hi]; exact hv.hchars i (by omega)
  have hchars_le : ∀ i (hi : i < x.length), x[i] ≤ a.σ := fun i hi => (hchars i hi).2
  have hlen : sa.length = x.length + 1 := by
    rw [hsa.length_eq, List.length_append, List.length_singleton]
  have hxc := hv.x_child; have hcw := hv.child_ws
  have slot_lt : ∀ p < a.n, ∀ ch, 1 ≤ ch → ch ≤ a.σ → p * a.σ + (ch - 1) < a.n * a.σ :=
    fun p hp ch h1 h2 => by
      have hmul : (p + 1) * a.σ ≤ a.n * a.σ := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have slot_inj : ∀ p₁ p₂ ch₁ ch₂, 1 ≤ ch₁ → ch₁ ≤ a.σ → 1 ≤ ch₂ → ch₂ ≤ a.σ →
      p₁ * a.σ + (ch₁ - 1) = p₂ * a.σ + (ch₂ - 1) → p₁ = p₂ ∧ ch₁ = ch₂ := by
    intro p₁ p₂ ch₁ ch₂ h11 h12 h21 h22 heq
    have hd1 : (p₁ * a.σ + (ch₁ - 1)) / a.σ = p₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div (by have := hv.hσ; omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hd2 : (p₂ * a.σ + (ch₂ - 1)) / a.σ = p₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div (by have := hv.hσ; omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hp : p₁ = p₂ := by rw [← hd1, ← hd2, heq]
    subst hp; exact ⟨rfl, by omega⟩
  let Inv : ℕ → Memory.State → Prop := fun q t =>
    (∀ idx < a.n * a.σ, t.mem (a.childBase + idx) ≤ 2 * a.n) ∧
    (∀ q' (hq' : q' < min q a.n), rep q' = q' → q' ≠ root →
      let p := rep (par q')
      ∀ (hpos : sa[q']'(by omega) + w p < x.length),
        let ch := x[sa[q']'(by omega) + w p]'hpos
        t.mem (a.childBase + (p * a.σ + (ch - 1))) = q') ∧
    (∀ p < x.length, rep p = p → ∀ ch, 1 ≤ ch → ch ≤ a.σ →
      t.mem (a.childBase + (p * a.σ + (ch - 1))) < 2 * x.length →
      ∃ (q' : ℕ) (hq' : q' < min q a.n), rep q' = q' ∧ q' ≠ root ∧ rep (par q') = p ∧
        t.mem (a.childBase + (p * a.σ + (ch - 1))) = q' ∧
        x[sa[q']'(by omega) + w p]? = some ch) ∧
    (∀ addr, (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) → t.mem addr = s.mem addr) ∧
    t.frontier = s.frontier
  have hstep : ∀ q t, q < a.n → Inv q t →
      (Memory.spec 0).clientResult t (stIntEdgesStep ((a, root), q)) = q + 1 ∧
      Inv (q + 1) ((Memory.spec 0).clientState t (stIntEdgesStep ((a, root), q))) ∧
      memoryCost (stIntEdgesStep ((a, root), q)) t ≤ 7 := by
    intro q t hq ⟨hbd, hdone, honly, hpres, hfr⟩
    have hws_t : ∀ off < stBuildWsSize a.n a.σ, t.mem (a.wsBase + off) = s.mem (a.wsBase + off) :=
      fun off hoff => by
        exact hpres _ (by rcases hcw with h | h <;> omega)
    have hmc : memoryCost (stIntEdgesStep ((a, root), q)) t ≤ 7 := by
      unfold stIntEdgesStep; dsimp only
      exact memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stIntEdgesBody_le a root q _ _)
          fun _ _ => (memoryCost_pure _ _).le
    have hres_s : (Memory.spec 0).clientResult t (stIntEdgesStep ((a, root), q)) = q + 1 := by
      unfold stIntEdgesStep; dsimp only
      rw [clientResult_bind_read, clientResult_bind, clientResult_pure]
    have hrq_t : t.mem (a.wsBase + 8 * a.n + 6 + q) = rep q := by
      have := hws_t (8 * a.n + 6 + q) (by omega)
      rwa [show a.wsBase + (8 * a.n + 6 + q) = a.wsBase + 8 * a.n + 6 + q by omega] at this
    refine ⟨hres_s, ?_, hmc⟩
    unfold stIntEdgesStep; dsimp only
    rw [clientState_bind_read, hrq_t, clientState_bind, clientState_pure]
    unfold stIntEdgesBody; dsimp only
    by_cases hcond : rep q = q ∧ q ≠ root
    · rw [ite_eq_left hcond]
      set pnode := rep (par q)
      have hpq_lt : par q < a.n := by have := hrep_spec.hpar_lt q (by omega); omega
      have hp_lt : pnode < a.n := by have := hrep_spec.hrep_lt (par q) (by omega); omega
      have hpq_t : t.mem (a.wsBase + 7 * a.n + 6 + q) = par q := by
        have := hws_t (7 * a.n + 6 + q) (by omega)
        rwa [show a.wsBase + (7 * a.n + 6 + q) = a.wsBase + 7 * a.n + 6 + q by omega] at this
      have hp_t : t.mem (a.wsBase + 8 * a.n + 6 + par q) = pnode := by
        have := hws_t (8 * a.n + 6 + par q) (by omega)
        rwa [show a.wsBase + (8 * a.n + 6 + par q) =
          a.wsBase + 8 * a.n + 6 + par q by omega] at this
      have hwp_t : t.mem (a.wsBase + 3 * a.n + 6 + pnode) = w pnode := by
        have := hws_t (3 * a.n + 6 + pnode) (by omega)
        rw [show a.wsBase + (3 * a.n + 6 + pnode) =
          a.wsBase + 3 * a.n + 6 + pnode by omega] at this
        exact this.trans (hw_mem _ hp_lt)
      have hsaq_t : t.mem (a.wsBase + a.n + 3 + q) = sa[q]'(by omega) := by
        have := hws_t (a.n + 3 + q) (by omega)
        rw [show a.wsBase + (a.n + 3 + q) = a.wsBase + a.n + 3 + q by omega] at this
        exact this.trans (hsa_mem q (by omega))
      rw [clientState_bind_read, hpq_t, clientState_bind_read, hp_t,
        clientState_bind_read, hwp_t, clientState_bind_read, hsaq_t]
      by_cases hpos : sa[q]'(by omega) + w pnode < a.n
      · rw [ite_eq_left hpos, clientState_bind_read, clientState_write]
        have hx_t : t.mem (a.xBase + (sa[q]'(by omega) + w pnode)) =
            x[sa[q]'(by omega) + w pnode]'(by omega) := by
          rw [hpres _ (by rcases hxc with h | h <;> omega), hx_mem _ (by omega)]
        rw [hx_t]
        set ch0 := x[sa[q]'(by omega) + w pnode]'(by omega)
        have hch0 := hchars (sa[q]'(by omega) + w pnode) (by omega)
        have hsl0 : pnode * a.σ + (ch0 - 1) < a.n * a.σ := slot_lt pnode hp_lt ch0 hch0.1 hch0.2
        refine ⟨fun idx hidx => ?_, fun q' hq' hcan' hne' hpos' => ?_,
          fun p' hp' hcan_p' ch hch1 hch2 hlt => ?_, fun addr ha => ?_, hfr⟩
        · dsimp only
          by_cases heq : a.childBase + (pnode * a.σ + (ch0 - 1)) = a.childBase + idx
          · rw [← heq, Function.update_self]; omega
          · rw [Function.update_of_ne (Ne.symm heq)]; exact hbd idx hidx
        · dsimp only
          by_cases hqq : q' = q
          · subst hqq; exact Function.update_self _ _ _
          · have hne_slot : pnode * a.σ + (ch0 - 1) ≠
                rep (par q') * a.σ + (x[sa[q']'(by omega) + w (rep (par q'))]'hpos' - 1) := by
              intro heq
              have hch' := hchars _ hpos'
              have ⟨hpeq, hcheq⟩ := slot_inj _ _ _ _ hch0.1 hch0.2 hch'.1 hch'.2 heq
              exact hqq (st_child_int_disj hchars_le hsa hrep_spec (by omega) hcond.1 hcond.2
                (by omega) hcan' hne' hpeq (by dsimp only [pnode, w] at hpos; omega)
                hpos' hcheq).symm
            rw [Function.update_of_ne (by omega)]
            exact hdone q' (by omega) hcan' hne' hpos'
        · dsimp only at hlt ⊢
          by_cases hslot : pnode * a.σ + (ch0 - 1) = p' * a.σ + (ch - 1)
          · have ⟨hpeq, hcheq⟩ := slot_inj _ _ _ _ hch0.1 hch0.2 hch1 hch2 hslot
            rw [show a.childBase + (p' * a.σ + (ch - 1)) =
              a.childBase + (pnode * a.σ + (ch0 - 1)) by omega, Function.update_self]
            refine ⟨q, by omega, hcond.1, hcond.2, hpeq, rfl, ?_⟩
            rw [← hpeq, ← hcheq, List.getElem?_eq_getElem (by omega)]
          · rw [Function.update_of_ne (by omega)] at hlt ⊢
            obtain ⟨q', hq', h1, h2, h3, h4, h5⟩ := honly p' hp' hcan_p' ch hch1 hch2 hlt
            exact ⟨q', by omega, h1, h2, h3, h4, h5⟩
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha
      · rw [ite_eq_right hpos, clientState_pure]
        refine ⟨hbd, fun q' hq' hcan' hne' hpos' => ?_,
          fun p' hp' hcan_p' ch hch1 hch2 hlt => ?_, hpres, hfr⟩
        · by_cases hqq : q' = q
          · subst hqq; dsimp only [pnode] at hpos; omega
          · exact hdone q' (by omega) hcan' hne' hpos'
        · obtain ⟨q', hq', h1, h2, h3, h4, h5⟩ := honly p' hp' hcan_p' ch hch1 hch2 hlt
          exact ⟨q', by omega, h1, h2, h3, h4, h5⟩
    · rw [ite_eq_right hcond, clientState_pure]
      refine ⟨hbd, fun q' hq' hcan' hne' hpos' => ?_,
        fun p' hp' hcan_p' ch hch1 hch2 hlt => ?_, hpres, hfr⟩
      · by_cases hqq : q' = q
        · subst hqq; exact absurd ⟨hcan', hne'⟩ hcond
        · exact hdone q' (by omega) hcan' hne' hpos'
      · obtain ⟨q', hq', h1, h2, h3, h4, h5⟩ := honly p' hp' hcan_p' ch hch1 hch2 hlt
        exact ⟨q', by omega, h1, h2, h3, h4, h5⟩
  have hloop := iterate_invariant_of stIntEdgesStep (a, root)
    (I := fun rem q t => q + rem = a.n ∧ Inv q t)
    (fun rem q t ⟨hsum, hinv⟩ => by
      have hs := hstep q t (by omega) hinv
      rw [hs.1]; exact ⟨by omega, hs.2.1⟩)
    (n := a.n) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun idx hidx => by rw [hchild_init idx hidx],
      fun _ h => by simp at h,
      fun p hp _ ch h1 h2 hlt => by
        rw [hchild_init _ (slot_lt p (by omega) ch h1 h2)] at hlt; omega,
      fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of stIntEdgesStep 7 (a, root)
    (fun q t => by
      unfold stIntEdgesStep; dsimp only
      exact memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stIntEdgesBody_le a root q _ _)
          fun _ _ => (memoryCost_pure _ _).le)
    a.n 0 s
  have hres : (Memory.spec 0).clientResult s (iterate stIntEdgesStep (a, root) a.n 0) = a.n := by
    have := hloop.1; omega
  rw [hres] at hloop
  obtain ⟨hbd, hdone, honly, hpres, hfr⟩ := hloop.2
  dsimp only
  unfold stIntEdgesProg; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  refine ⟨hbd, fun q hq => hdone q (by omega), fun p hp hcan ch h1 h2 hlt => ?_,
    hpres, hfr, by omega⟩
  obtain ⟨q', hq', hrest⟩ := honly p hp hcan ch h1 h2 hlt
  exact ⟨q', by omega, hrest⟩

private theorem stIntEdgesBody_realizes :
    Realizes .exact stIntEdgesBody (WordEncoding.encode (α := (STBuildArgs × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1.1; let q := p.2.1
        q < a.n ∧
        s.mem (a.wsBase + 7 * a.n + 6 + q) < a.n ∧
        s.mem (a.wsBase + 8 * a.n + 6 + s.mem (a.wsBase + 7 * a.n + 6 + q)) < a.n ∧
        s.mem (a.wsBase + a.n + 3 + q) ≤ a.n ∧
        s.mem (a.wsBase + 3 * a.n + 6 +
          s.mem (a.wsBase + 8 * a.n + 6 + s.mem (a.wsBase + 7 * a.n + 6 + q))) ≤ a.n ∧
        (∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ) ∧
        Fits w (a.xBase + a.n) ∧ Fits w (a.childBase + a.n * a.σ) ∧
        Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stIntEdgesBody
  realize []
  all_goals
    obtain ⟨hq, hpq, hp, hsaq, hwp, hch, hfx, hfc, hfws⟩ := h
    have hst_ws : stBuildWsSize d.1.1.n d.1.1.σ = 55 * d.1.1.n + d.1.1.σ + 45 := rfl
    first
      | exact hfx.of_le (by omega)
      | exact hfws.of_le (by omega)
      | exact (hch _ (by omega)).1
      | (exact hfc.of_le (by
          have h1 := hch (s.mem (d.1.1.wsBase + d.1.1.n + 3 + d.2.1) +
            s.mem (d.1.1.wsBase + 3 * d.1.1.n + 6 + s.mem (d.1.1.wsBase + 8 * d.1.1.n + 6 +
              s.mem (d.1.1.wsBase + 7 * d.1.1.n + 6 + d.2.1)))) (by omega)
          have hmul : (s.mem (d.1.1.wsBase + 8 * d.1.1.n + 6 +
              s.mem (d.1.1.wsBase + 7 * d.1.1.n + 6 + d.2.1)) + 1) * d.1.1.σ ≤
              d.1.1.n * d.1.1.σ := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega))

private theorem stIntEdgesStep_realizes :
    Realizes .exact stIntEdgesStep (WordEncoding.encode (α := (STBuildArgs × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let a := p.1.1; let q := p.2
        q < a.n ∧
        s.mem (a.wsBase + 7 * a.n + 6 + q) < a.n ∧
        s.mem (a.wsBase + 8 * a.n + 6 + s.mem (a.wsBase + 7 * a.n + 6 + q)) < a.n ∧
        s.mem (a.wsBase + a.n + 3 + q) ≤ a.n ∧
        s.mem (a.wsBase + 3 * a.n + 6 +
          s.mem (a.wsBase + 8 * a.n + 6 + s.mem (a.wsBase + 7 * a.n + 6 + q))) ≤ a.n ∧
        (∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ) ∧
        Fits w (a.xBase + a.n) ∧ Fits w (a.childBase + a.n * a.σ) ∧
        Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stIntEdgesStep
  realize [stIntEdgesBody_realizes]
  all_goals
    obtain ⟨hq, hpq, hp, hsaq, hwp, hch, hfx, hfc, hfws⟩ := h
    have hst_ws : stBuildWsSize d.1.1.n d.1.1.σ = 55 * d.1.1.n + d.1.1.σ + 45 := rfl
    first
      | exact hq
      | exact hpq
      | exact hp
      | exact hsaq
      | exact hwp
      | exact hch
      | exact hfx
      | exact hfc
      | exact hfws
      | exact hfws.of_le (by omega)

/-- Exact Word-RAM realization of `stIntEdgesProg` with zero local work. -/
theorem stIntEdgesProg_realizes :
    Realizes .exact stIntEdgesProg (WordEncoding.encode (α := STBuildArgs × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1
        (∀ q < a.n, s.mem (a.wsBase + 7 * a.n + 6 + q) < a.n) ∧
        (∀ q < a.n, s.mem (a.wsBase + 8 * a.n + 6 + q) < a.n) ∧
        (∀ q < a.n, s.mem (a.wsBase + a.n + 3 + q) ≤ a.n) ∧
        (∀ q < a.n, s.mem (a.wsBase + 3 * a.n + 6 + q) ≤ a.n) ∧
        (∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ) ∧
        Disj a.xBase a.n a.childBase (a.n * a.σ) ∧
        Disj a.childBase (a.n * a.σ) a.wsBase (stBuildWsSize a.n a.σ) ∧
        Fits w (a.xBase + a.n) ∧ Fits w (a.childBase + a.n * a.σ) ∧
        Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stIntEdgesProg
  realize [stIntEdgesStep_realizes]
  obtain ⟨hpar, hrep, hsa, hw, hch, hxc, hcw, hfx, hfc, hfws⟩ := h
  have hst_ws : stBuildWsSize d.1.n d.1.σ = 55 * d.1.n + d.1.σ + 45 := rfl
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem q t => q + rem = d.1.n ∧
      (∀ addr, (addr < d.1.childBase ∨ d.1.childBase + d.1.n * d.1.σ ≤ addr) →
        t.mem addr = s.mem addr))
    (fun rem q t ⟨hsum, hpres⟩ => by
      have hq : q < d.1.n := by omega
      have hws : ∀ off < stBuildWsSize d.1.n d.1.σ,
          t.mem (d.1.wsBase + off) = s.mem (d.1.wsBase + off) := fun off hoff => by
        exact hpres _ (by rcases hcw with h | h <;> omega)
      have hpq_e : t.mem (d.1.wsBase + 7 * d.1.n + 6 + q) =
          s.mem (d.1.wsBase + 7 * d.1.n + 6 + q) := by
        have := hws (7 * d.1.n + 6 + q) (by omega)
        rwa [show d.1.wsBase + (7 * d.1.n + 6 + q) =
          d.1.wsBase + 7 * d.1.n + 6 + q by omega] at this
      have hp_lt := hpar q hq
      have hrep_e : t.mem (d.1.wsBase + 8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q)) =
          s.mem (d.1.wsBase + 8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q)) := by
        have := hws (8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q))
          (by omega)
        rwa [show d.1.wsBase + (8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q)) =
          d.1.wsBase + 8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q) by omega] at this
      have hrp_lt := hrep _ hp_lt
      have hsa_e : t.mem (d.1.wsBase + d.1.n + 3 + q) = s.mem (d.1.wsBase + d.1.n + 3 + q) := by
        have := hws (d.1.n + 3 + q) (by omega)
        rwa [show d.1.wsBase + (d.1.n + 3 + q) = d.1.wsBase + d.1.n + 3 + q by omega] at this
      have hwp_e : t.mem (d.1.wsBase + 3 * d.1.n + 6 +
          s.mem (d.1.wsBase + 8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q))) =
          s.mem (d.1.wsBase + 3 * d.1.n + 6 +
          s.mem (d.1.wsBase + 8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q))) := by
        have := hws (3 * d.1.n + 6 +
          s.mem (d.1.wsBase + 8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q)))
          (by omega)
        rwa [show d.1.wsBase + (3 * d.1.n + 6 +
            s.mem (d.1.wsBase + 8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q))) =
          d.1.wsBase + 3 * d.1.n + 6 +
            s.mem (d.1.wsBase + 8 * d.1.n + 6 + s.mem (d.1.wsBase + 7 * d.1.n + 6 + q))
          by omega] at this
      have hch_t : ∀ i < d.1.n, 1 ≤ t.mem (d.1.xBase + i) ∧ t.mem (d.1.xBase + i) ≤ d.1.σ :=
        fun i hi => by rw [hpres _ (by rcases hxc with h | h <;> omega)]; exact hch i hi
      refine ⟨⟨hq, by rw [hpq_e]; exact hp_lt, by rw [hpq_e, hrep_e]; exact hrp_lt,
        by rw [hsa_e]; exact hsa q hq, by rw [hpq_e, hrep_e, hwp_e]; exact hw _ hrp_lt,
        hch_t, hfx, hfc, hfws⟩, ?_⟩
      unfold stIntEdgesStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind, clientState_bind,
        clientResult_pure, clientState_pure]
      refine ⟨by omega, fun addr ha => ?_⟩
      rw [mem_stIntEdgesBody_outside (by rw [hpq_e, hrep_e]; exact hrp_lt) hch_t ha]
      exact hpres addr ha)
    ⟨Nat.zero_add _, fun _ _ => rfl⟩

private theorem validHistory_stIntEdgesBody {w : ℕ} {a : STBuildArgs} {root q rq : ℕ}
    {t : Memory.State} (hq : q < a.n) (hfn : Fits w a.n)
    (hpq_lt : t.mem (a.wsBase + 7 * a.n + 6 + q) < a.n)
    (hp_lt : t.mem (a.wsBase + 8 * a.n + 6 + t.mem (a.wsBase + 7 * a.n + 6 + q)) < a.n)
    (hch : ∀ i < a.n, 1 ≤ t.mem (a.xBase + i) ∧ t.mem (a.xBase + i) ≤ a.σ)
    (hfx : a.xBase + a.n ≤ t.frontier) (hfc : a.childBase + a.n * a.σ ≤ t.frontier)
    (hfws : a.wsBase + stBuildWsSize a.n a.σ ≤ t.frontier) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (stIntEdgesBody ((a, root), (q, rq)))) := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  unfold stIntEdgesBody; dsimp only
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by omega) ?_
  refine validHistory_read_bind (by omega) ?_
  refine validHistory_read_bind (by omega) ?_
  refine validHistory_read_bind (by omega) ?_
  refine validHistory_ite (fun hlt => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by omega) ?_
  have h1 := hch _ hlt
  have hmul : (t.mem (a.wsBase + 8 * a.n + 6 + t.mem (a.wsBase + 7 * a.n + 6 + q)) + 1) * a.σ ≤
      a.n * a.σ := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  exact validHistory_write (by omega) (hfn.of_le (by omega))

/-- Admissibility of `stIntEdgesProg`. -/
theorem validHistory_stIntEdgesProg {w : ℕ} {a : STBuildArgs} {root : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hpar : ∀ q < a.n, s.mem (a.wsBase + 7 * a.n + 6 + q) < a.n)
    (hrep : ∀ q < a.n, s.mem (a.wsBase + 8 * a.n + 6 + q) < a.n)
    (hch : ∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ)
    (hxc : Disj a.xBase a.n a.childBase (a.n * a.σ))
    (hcw : Disj a.childBase (a.n * a.σ) a.wsBase (stBuildWsSize a.n a.σ))
    (hfx : a.xBase + a.n ≤ s.frontier) (hfc : a.childBase + a.n * a.σ ≤ s.frontier)
    (hfws : a.wsBase + stBuildWsSize a.n a.σ ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (stIntEdgesProg (a, root))) := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  have hfn : Fits w a.n := hwf.frontier_fits.of_le (by omega)
  have haux : ∀ rem q t, q + rem = a.n → Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ addr, (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) → t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate stIntEdgesStep (a, root) rem q)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro q t hsum hwft hfrt hpres
      have hq : q < a.n := by omega
      have hws : ∀ off < stBuildWsSize a.n a.σ, t.mem (a.wsBase + off) = s.mem (a.wsBase + off) :=
        fun off hoff => by
          exact hpres _ (by rcases hcw with h | h <;> omega)
      have hpq_lt : t.mem (a.wsBase + 7 * a.n + 6 + q) < a.n := by
        have := hws (7 * a.n + 6 + q) (by omega)
        rw [show a.wsBase + (7 * a.n + 6 + q) = a.wsBase + 7 * a.n + 6 + q by omega] at this
        rw [this]; exact hpar q hq
      have hp_lt : t.mem (a.wsBase + 8 * a.n + 6 + t.mem (a.wsBase + 7 * a.n + 6 + q)) < a.n := by
        have := hws (8 * a.n + 6 + t.mem (a.wsBase + 7 * a.n + 6 + q))
          (by omega)
        rw [show a.wsBase + (8 * a.n + 6 + t.mem (a.wsBase + 7 * a.n + 6 + q)) =
          a.wsBase + 8 * a.n + 6 + t.mem (a.wsBase + 7 * a.n + 6 + q) by omega] at this
        rw [this]; exact hrep _ hpq_lt
      have hch_t : ∀ i < a.n, 1 ≤ t.mem (a.xBase + i) ∧ t.mem (a.xBase + i) ≤ a.σ :=
        fun i hi => by rw [hpres _ (by rcases hxc with h | h <;> omega)]; exact hch i hi
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (stIntEdgesStep ((a, root), q))) := by
        unfold stIntEdgesStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        exact validHistory_bind_step
          (validHistory_stIntEdgesBody hq hfn hpq_lt hp_lt hch_t
            (by omega) (by omega) (by omega))
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep_vh ?_
      rw [clientResult_width, clientState_width]
      have hwft' : Memory.WellFormed w
          ((Memory.spec 0).clientState t (stIntEdgesStep ((a, root), q))) :=
        (clientState_width (w := w) ..) ▸ wellFormed_clientState hwft hstep_vh
      have hres_s : (Memory.spec 0).clientResult t (stIntEdgesStep ((a, root), q)) = q + 1 := by
        unfold stIntEdgesStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind, clientResult_pure]
      have hfr_s : ((Memory.spec 0).clientState t (stIntEdgesStep ((a, root), q))).frontier =
          s.frontier := by
        unfold stIntEdgesStep; dsimp only
        rw [clientState_bind_read, clientState_bind, clientState_pure,
          frontier_stIntEdgesBody, hfrt]
      have hpres_s : ∀ addr, (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) →
          ((Memory.spec 0).clientState t (stIntEdgesStep ((a, root), q))).mem addr =
            s.mem addr := fun addr ha => by
        unfold stIntEdgesStep; dsimp only
        rw [clientState_bind_read, clientState_bind, clientState_pure,
          mem_stIntEdgesBody_outside hp_lt hch_t ha]
        exact hpres addr ha
      rw [hres_s]
      exact ih (q + 1) _ (by omega) hwft' hfr_s hpres_s
  unfold stIntEdgesProg; dsimp only
  exact validHistory_bind_step (haux a.n 0 s (Nat.zero_add _) hwf rfl (fun _ _ => rfl))
    (validHistory_pure _ _ _)

/-! ## Pass 4: Leaf Edges (`stLeafEdgesProg`) -/

private def stLeafKeyProg (p : (STBuildArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let a := p.1.1; let r := p.1.2; let wr := p.2
  if r = 0 then pure 0
  else do
    let wm ← Memory.read (a.wsBase + 3 * a.n + 6 + (r - 1))
    pure (if wm ≥ wr then r - 1 else r)

private theorem clientState_stLeafKeyProg (a : STBuildArgs) (r wr : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (stLeafKeyProg ((a, r), wr)) = s := by
  unfold stLeafKeyProg; dsimp only
  split_ifs
  · exact clientState_pure _ _
  · rw [clientState_bind_read, clientState_pure]

private theorem clientResult_stLeafKeyProg_lt {a : STBuildArgs} {r wr : ℕ} {s : Memory.State}
    (hr : r < a.n) :
    (Memory.spec 0).clientResult s (stLeafKeyProg ((a, r), wr)) < a.n := by
  unfold stLeafKeyProg; dsimp only
  split_ifs
  · rw [clientResult_pure]; omega
  · rw [clientResult_bind_read, clientResult_pure]; split_ifs <;> omega

private theorem memoryCost_stLeafKeyProg_le (a : STBuildArgs) (r wr : ℕ) (s : Memory.State) :
    memoryCost (stLeafKeyProg ((a, r), wr)) s ≤ 1 := by
  unfold stLeafKeyProg; dsimp only
  exact memoryCost_ite_le (k := 1) (by rw [memoryCost_pure]; omega)
    (memoryCost_read_bind_le fun _ _ => (memoryCost_pure _ _).le)

private def stLeafEdgesBody (p : (STBuildArgs × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog Unit := do
  let a := p.1.1; let r := p.1.2; let pnode := p.2.1; let wp := p.2.2.1; let sar := p.2.2.2
  if sar + wp < a.n then do
    let ch ← Memory.read (a.xBase + (sar + wp))
    Memory.write (a.childBase + (pnode * a.σ + (ch - 1))) (a.n + r)
  else pure ()

private theorem memoryCost_stLeafEdgesBody_le (a : STBuildArgs) (r pnode wp sar : ℕ)
    (s : Memory.State) :
    memoryCost (stLeafEdgesBody ((a, r), (pnode, wp, sar))) s ≤ 2 := by
  unfold stLeafEdgesBody; dsimp only
  exact memoryCost_ite_le (k := 2)
    (memoryCost_read_bind_le fun _ _ => (memoryCost_write _ _ _).le)
    (by rw [memoryCost_pure]; omega)

private theorem frontier_stLeafEdgesBody (a : STBuildArgs) (r pnode wp sar : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (stLeafEdgesBody ((a, r), (pnode, wp, sar)))).frontier =
      s.frontier := by
  unfold stLeafEdgesBody; dsimp only
  split_ifs
  · rw [clientState_bind_read, clientState_write]
  · rw [clientState_pure]

private theorem mem_stLeafEdgesBody_outside {a : STBuildArgs} {r pnode wp sar addr : ℕ}
    {s : Memory.State} (hp : pnode < a.n)
    (hch : ∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ)
    (ha : addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) :
    ((Memory.spec 0).clientState s (stLeafEdgesBody ((a, r), (pnode, wp, sar)))).mem addr =
      s.mem addr := by
  unfold stLeafEdgesBody; dsimp only
  split_ifs with hlt
  · rw [clientState_bind_read, clientState_write]; dsimp only
    have h1 := hch _ hlt
    have hmul : (pnode + 1) * a.σ ≤ a.n * a.σ := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact Function.update_of_ne (by omega) _ _
  · rw [clientState_pure]

private def stLeafEdgesStep (p : STBuildArgs × ℕ) : Memory.Prog ℕ := do
  let a := p.1; let r := p.2
  let wr ← Memory.read (a.wsBase + 3 * a.n + 6 + r)
  let k ← stLeafKeyProg ((a, r), wr)
  let pnode ← Memory.read (a.wsBase + 8 * a.n + 6 + k)
  let wp ← Memory.read (a.wsBase + 3 * a.n + 6 + pnode)
  let sar ← Memory.read (a.wsBase + a.n + 3 + r)
  stLeafEdgesBody ((a, r), (pnode, wp, sar))
  pure (r + 1)

/-- Linear-time pass inserting all leaf edges into `child[0..n * σ)` without overwriting canonical
internal edges. -/
def stLeafEdgesProg (a : STBuildArgs) : Memory.Prog Unit := do
  let _ ← iterate stLeafEdgesStep a a.n 0
  pure ()

/-- Specification of `stLeafEdgesProg`: preserves all canonical internal edges while populating
every leaf edge uniquely in `≤ 7 * n` memory ops. -/
theorem stLeafEdgesProg_spec {a : STBuildArgs} {root : ℕ} {x sa : List ℕ} {s : Memory.State}
    (hv : STBuildValid a s.mem)
    (hx_len : x.length = a.n)
    (hx_mem : ∀ i (hi : i < x.length), s.mem (a.xBase + i) = x[i])
    (hsa : IsSuffixArray (x ++ [a.σ + 1]) sa)
    (hsa_mem : ∀ i (hi : i < sa.length), s.mem (a.wsBase + a.n + 3 + i) = sa[i])
    (hw_mem : ∀ k < a.n, s.mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0)
    (hrep_spec : LCPTreeRepSpec
      (fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0)
      (fun k => s.mem (a.wsBase + 4 * a.n + 6 + k))
      (fun k => s.mem (a.wsBase + 5 * a.n + 6 + k))
      (fun k => s.mem (a.wsBase + 7 * a.n + 6 + k))
      (fun k => s.mem (a.wsBase + 8 * a.n + 6 + k))
      x.length root)
    (hbd0 : ∀ idx < a.n * a.σ, s.mem (a.childBase + idx) ≤ 2 * a.n)
    (hint0 : ∀ q (hq : q < x.length),
      s.mem (a.wsBase + 8 * a.n + 6 + q) = q → q ≠ root →
      let w := fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0
      let p := s.mem (a.wsBase + 8 * a.n + 6 + s.mem (a.wsBase + 7 * a.n + 6 + q))
      ∀ (hpos : sa[q]'(by rw [hsa.length_eq]; simp; omega) + w p < x.length),
        let ch := x[sa[q]'(by rw [hsa.length_eq]; simp; omega) + w p]'hpos
        s.mem (a.childBase + (p * a.σ + (ch - 1))) = q)
    (honly0 : ∀ p < x.length, s.mem (a.wsBase + 8 * a.n + 6 + p) = p →
      ∀ ch, 1 ≤ ch → ch ≤ a.σ →
      s.mem (a.childBase + (p * a.σ + (ch - 1))) < 2 * x.length →
      ∃ (q : ℕ) (hq : q < x.length), s.mem (a.wsBase + 8 * a.n + 6 + q) = q ∧ q ≠ root ∧
        s.mem (a.wsBase + 8 * a.n + 6 + s.mem (a.wsBase + 7 * a.n + 6 + q)) = p ∧
        s.mem (a.childBase + (p * a.σ + (ch - 1))) = q ∧
        x[sa[q]'(by rw [hsa.length_eq]; simp; omega) +
          (lcpArray (x ++ [a.σ + 1]) sa)[p + 1]?.getD 0]? = some ch) :
    let s' := (Memory.spec 0).clientState s (stLeafEdgesProg a)
    let w := fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0
    let par := fun k => s.mem (a.wsBase + 7 * a.n + 6 + k)
    let rep := fun k => s.mem (a.wsBase + 8 * a.n + 6 + k)
    (∀ idx < a.n * a.σ, s'.mem (a.childBase + idx) ≤ 2 * a.n) ∧
    (∀ q (hq : q < x.length), rep q = q → q ≠ root →
      let p := rep (par q)
      ∀ (hpos : sa[q]'(by rw [hsa.length_eq]; simp; omega) + w p < x.length),
        let ch := x[sa[q]'(by rw [hsa.length_eq]; simp; omega) + w p]'hpos
        s'.mem (a.childBase + (p * a.σ + (ch - 1))) = q) ∧
    (∀ r (hr : r < x.length),
      let p := rep (stLeafKey w r)
      ∀ (hpos : sa[r]'(by rw [hsa.length_eq]; simp; omega) + w p < x.length),
        let ch := x[sa[r]'(by rw [hsa.length_eq]; simp; omega) + w p]'hpos
        s'.mem (a.childBase + (p * a.σ + (ch - 1))) = x.length + r) ∧
    (∀ p < x.length, rep p = p → ∀ ch, 1 ≤ ch → ch ≤ a.σ →
      s'.mem (a.childBase + (p * a.σ + (ch - 1))) < 2 * x.length →
      (∃ (q : ℕ) (hq : q < x.length), rep q = q ∧ q ≠ root ∧ rep (par q) = p ∧
        s'.mem (a.childBase + (p * a.σ + (ch - 1))) = q ∧
        x[sa[q]'(by rw [hsa.length_eq]; simp; omega) + w p]? = some ch) ∨
      (∃ (r : ℕ) (hr : r < x.length), rep (stLeafKey w r) = p ∧
        s'.mem (a.childBase + (p * a.σ + (ch - 1))) = x.length + r ∧
        x[sa[r]'(by rw [hsa.length_eq]; simp; omega) + w p]? = some ch)) ∧
    (∀ addr, (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (stLeafEdgesProg a) s ≤ 7 * a.n := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  set w := fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0
  set par := fun k => s.mem (a.wsBase + 7 * a.n + 6 + k)
  set rep := fun k => s.mem (a.wsBase + 8 * a.n + 6 + k)
  have hchars : ∀ i (hi : i < x.length), 1 ≤ x[i] ∧ x[i] ≤ a.σ := fun i hi => by
    rw [← hx_mem i hi]; exact hv.hchars i (by omega)
  have hchars_le : ∀ i (hi : i < x.length), x[i] ≤ a.σ := fun i hi => (hchars i hi).2
  have hlen : sa.length = x.length + 1 := by
    rw [hsa.length_eq, List.length_append, List.length_singleton]
  have hxc := hv.x_child; have hcw := hv.child_ws
  have slot_lt : ∀ p < a.n, ∀ ch, 1 ≤ ch → ch ≤ a.σ → p * a.σ + (ch - 1) < a.n * a.σ :=
    fun p hp ch h1 h2 => by
      have hmul : (p + 1) * a.σ ≤ a.n * a.σ := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have slot_inj : ∀ p₁ p₂ ch₁ ch₂, 1 ≤ ch₁ → ch₁ ≤ a.σ → 1 ≤ ch₂ → ch₂ ≤ a.σ →
      p₁ * a.σ + (ch₁ - 1) = p₂ * a.σ + (ch₂ - 1) → p₁ = p₂ ∧ ch₁ = ch₂ := by
    intro p₁ p₂ ch₁ ch₂ h11 h12 h21 h22 heq
    have hd1 : (p₁ * a.σ + (ch₁ - 1)) / a.σ = p₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div (by have := hv.hσ; omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hd2 : (p₂ * a.σ + (ch₂ - 1)) / a.σ = p₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div (by have := hv.hσ; omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hp : p₁ = p₂ := by rw [← hd1, ← hd2, heq]
    subst hp; exact ⟨rfl, by omega⟩
  let Inv : ℕ → Memory.State → Prop := fun r t =>
    (∀ idx < a.n * a.σ, t.mem (a.childBase + idx) ≤ 2 * a.n) ∧
    (∀ q (hq : q < x.length), rep q = q → q ≠ root →
      let p := rep (par q)
      ∀ (hpos : sa[q]'(by omega) + w p < x.length),
        let ch := x[sa[q]'(by omega) + w p]'hpos
        t.mem (a.childBase + (p * a.σ + (ch - 1))) = q) ∧
    (∀ r' (hr' : r' < min r a.n),
      let p := rep (stLeafKey w r')
      ∀ (hpos : sa[r']'(by omega) + w p < x.length),
        let ch := x[sa[r']'(by omega) + w p]'hpos
        t.mem (a.childBase + (p * a.σ + (ch - 1))) = x.length + r') ∧
    (∀ p < x.length, rep p = p → ∀ ch, 1 ≤ ch → ch ≤ a.σ →
      t.mem (a.childBase + (p * a.σ + (ch - 1))) < 2 * x.length →
      (∃ (q : ℕ) (hq : q < x.length), rep q = q ∧ q ≠ root ∧ rep (par q) = p ∧
        t.mem (a.childBase + (p * a.σ + (ch - 1))) = q ∧
        x[sa[q]'(by omega) + w p]? = some ch) ∨
      (∃ (r' : ℕ) (hr' : r' < min r a.n), rep (stLeafKey w r') = p ∧
        t.mem (a.childBase + (p * a.σ + (ch - 1))) = x.length + r' ∧
        x[sa[r']'(by omega) + w p]? = some ch)) ∧
    (∀ addr, (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) → t.mem addr = s.mem addr) ∧
    t.frontier = s.frontier
  have hstep : ∀ r t, r < a.n → Inv r t →
      (Memory.spec 0).clientResult t (stLeafEdgesStep (a, r)) = r + 1 ∧
      Inv (r + 1) ((Memory.spec 0).clientState t (stLeafEdgesStep (a, r))) ∧
      memoryCost (stLeafEdgesStep (a, r)) t ≤ 7 := by
    intro r t hr ⟨hbd, hint, hleaf, honly, hpres, hfr⟩
    have hws_t : ∀ off < stBuildWsSize a.n a.σ, t.mem (a.wsBase + off) = s.mem (a.wsBase + off) :=
      fun off hoff => by
        exact hpres _ (by rcases hcw with h | h <;> omega)
    have hmc : memoryCost (stLeafEdgesStep (a, r)) t ≤ 7 := by
      unfold stLeafEdgesStep; dsimp only
      exact memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stLeafKeyProg_le a r _ _) fun _ _ =>
        memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stLeafEdgesBody_le a r _ _ _ _)
          fun _ _ => (memoryCost_pure _ _).le
    have hres_s : (Memory.spec 0).clientResult t (stLeafEdgesStep (a, r)) = r + 1 := by
      unfold stLeafEdgesStep; dsimp only
      rw [clientResult_bind_read, clientResult_bind, clientResult_bind_read,
        clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure]
    have hwr_t : t.mem (a.wsBase + 3 * a.n + 6 + r) = w r := by
      have := hws_t (3 * a.n + 6 + r) (by omega)
      rw [show a.wsBase + (3 * a.n + 6 + r) = a.wsBase + 3 * a.n + 6 + r by omega] at this
      exact this.trans (hw_mem r hr)
    have hk_res : (Memory.spec 0).clientResult t (stLeafKeyProg ((a, r), w r)) = stLeafKey w r := by
      unfold stLeafKeyProg; dsimp only
      by_cases hr0 : r = 0
      · subst hr0; rw [stLeafKey_zero, ite_eq_left rfl, clientResult_pure]
      · rw [stLeafKey_of_pos hr0, ite_eq_right hr0, clientResult_bind_read, clientResult_pure]
        have hwm_t : t.mem (a.wsBase + 3 * a.n + 6 + (r - 1)) = w (r - 1) := by
          have := hws_t (3 * a.n + 6 + (r - 1)) (by omega)
          rw [show a.wsBase + (3 * a.n + 6 + (r - 1)) =
            a.wsBase + 3 * a.n + 6 + (r - 1) by omega] at this
          exact this.trans (hw_mem (r - 1) (by omega))
        rw [hwm_t]
    set pnode := rep (stLeafKey w r)
    have hkr_lt : stLeafKey w r < a.n := stLeafKey_lt hr
    have hp_lt : pnode < a.n := by
      have := hrep_spec.hrep_lt (stLeafKey w r) (by omega); omega
    have hp_t : t.mem (a.wsBase + 8 * a.n + 6 + stLeafKey w r) = pnode := by
      have := hws_t (8 * a.n + 6 + stLeafKey w r) (by omega)
      rwa [show a.wsBase + (8 * a.n + 6 + stLeafKey w r) =
        a.wsBase + 8 * a.n + 6 + stLeafKey w r by omega] at this
    have hwp_t : t.mem (a.wsBase + 3 * a.n + 6 + pnode) = w pnode := by
      have := hws_t (3 * a.n + 6 + pnode) (by omega)
      rw [show a.wsBase + (3 * a.n + 6 + pnode) =
        a.wsBase + 3 * a.n + 6 + pnode by omega] at this
      exact this.trans (hw_mem _ hp_lt)
    have hsar_t : t.mem (a.wsBase + a.n + 3 + r) = sa[r]'(by omega) := by
      have := hws_t (a.n + 3 + r) (by omega)
      rw [show a.wsBase + (a.n + 3 + r) = a.wsBase + a.n + 3 + r by omega] at this
      exact this.trans (hsa_mem r (by omega))
    refine ⟨hres_s, ?_, hmc⟩
    unfold stLeafEdgesStep; dsimp only
    rw [clientState_bind_read, hwr_t, clientState_bind, hk_res, clientState_stLeafKeyProg,
      clientState_bind_read, hp_t, clientState_bind_read, hwp_t,
      clientState_bind_read, hsar_t, clientState_bind, clientState_pure]
    unfold stLeafEdgesBody; dsimp only
    by_cases hpos : sa[r]'(by omega) + w pnode < a.n
    · rw [ite_eq_left hpos, clientState_bind_read, clientState_write]
      have hx_t : t.mem (a.xBase + (sa[r]'(by omega) + w pnode)) =
          x[sa[r]'(by omega) + w pnode]'(by omega) := by
        rw [hpres _ (by rcases hxc with h | h <;> omega), hx_mem _ (by omega)]
      rw [hx_t]
      set ch0 := x[sa[r]'(by omega) + w pnode]'(by omega)
      have hch0 := hchars (sa[r]'(by omega) + w pnode) (by omega)
      have hsl0 : pnode * a.σ + (ch0 - 1) < a.n * a.σ := slot_lt pnode hp_lt ch0 hch0.1 hch0.2
      refine ⟨fun idx hidx => ?_, fun q hq hcan hne hpos_q => ?_,
        fun r' hr' hpos' => ?_, fun p' hp' hcan_p' ch hch1 hch2 hlt => ?_,
        fun addr ha => ?_, hfr⟩
      · dsimp only
        by_cases heq : a.childBase + (pnode * a.σ + (ch0 - 1)) = a.childBase + idx
        · rw [← heq, Function.update_self]; omega
        · rw [Function.update_of_ne (Ne.symm heq)]; exact hbd idx hidx
      · dsimp only
        have hne_slot : pnode * a.σ + (ch0 - 1) ≠
            rep (par q) * a.σ + (x[sa[q]'(by omega) + w (rep (par q))]'hpos_q - 1) := by
          intro heq
          have hchq := hchars _ hpos_q
          have ⟨hpeq, hcheq⟩ := slot_inj _ _ _ _ hch0.1 hch0.2 hchq.1 hchq.2 heq
          exact st_child_int_leaf_disj hchars_le hsa hrep_spec hq hcan hne (by omega)
            hpeq.symm hpos_q (by dsimp only [pnode, w] at hpos; omega) hcheq.symm
        rw [Function.update_of_ne (by omega)]
        exact hint q hq hcan hne hpos_q
      · dsimp only
        by_cases hrr : r' = r
        · subst hrr; rw [Function.update_self, hx_len]
        · have hne_slot : pnode * a.σ + (ch0 - 1) ≠
              rep (stLeafKey w r') * a.σ +
                (x[sa[r']'(by omega) + w (rep (stLeafKey w r'))]'hpos' - 1) := by
            intro heq
            have hch' := hchars _ hpos'
            have ⟨hpeq, hcheq⟩ := slot_inj _ _ _ _ hch0.1 hch0.2 hch'.1 hch'.2 heq
            exact hrr (st_child_leaf_disj hchars_le hsa hrep_spec (by omega) (by omega)
              hpeq (by dsimp only [pnode, w] at hpos; omega) hpos' hcheq).symm
          rw [Function.update_of_ne (by omega)]
          exact hleaf r' (by omega) hpos'
      · dsimp only at hlt ⊢
        by_cases hslot : pnode * a.σ + (ch0 - 1) = p' * a.σ + (ch - 1)
        · have ⟨hpeq, hcheq⟩ := slot_inj _ _ _ _ hch0.1 hch0.2 hch1 hch2 hslot
          rw [show a.childBase + (p' * a.σ + (ch - 1)) =
            a.childBase + (pnode * a.σ + (ch0 - 1)) by omega, Function.update_self]
          refine Or.inr ⟨r, by omega, hpeq, by rw [hx_len], ?_⟩
          rw [← hpeq, ← hcheq, List.getElem?_eq_getElem (by omega)]
        · rw [Function.update_of_ne (by omega)] at hlt ⊢
          rcases honly p' hp' hcan_p' ch hch1 hch2 hlt with h1 | ⟨r', hr', h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨r', by omega, h2⟩
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha
    · rw [ite_eq_right hpos, clientState_pure]
      refine ⟨hbd, hint, fun r' hr' hpos' => ?_, fun p' hp' hcan_p' ch hch1 hch2 hlt => ?_,
        hpres, hfr⟩
      · by_cases hrr : r' = r
        · subst hrr; dsimp only [pnode] at hpos; omega
        · exact hleaf r' (by omega) hpos'
      · rcases honly p' hp' hcan_p' ch hch1 hch2 hlt with h1 | ⟨r', hr', h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨r', by omega, h2⟩
  have hloop := iterate_invariant_of stLeafEdgesStep a
    (I := fun rem r t => r + rem = a.n ∧ Inv r t)
    (fun rem r t ⟨hsum, hinv⟩ => by
      have hs := hstep r t (by omega) hinv
      rw [hs.1]; exact ⟨by omega, hs.2.1⟩)
    (n := a.n) (a := 0) (s := s)
    ⟨Nat.zero_add _, hbd0, hint0, fun _ h => by simp at h,
      fun p hp hcan ch h1 h2 hlt => Or.inl (honly0 p hp hcan ch h1 h2 hlt),
      fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of stLeafEdgesStep 7 a
    (fun r t => by
      unfold stLeafEdgesStep; dsimp only
      exact memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stLeafKeyProg_le a r _ _) fun _ _ =>
        memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stLeafEdgesBody_le a r _ _ _ _)
          fun _ _ => (memoryCost_pure _ _).le)
    a.n 0 s
  have hres : (Memory.spec 0).clientResult s (iterate stLeafEdgesStep a a.n 0) = a.n := by
    have := hloop.1; omega
  rw [hres] at hloop
  obtain ⟨hbd, hint, hleaf, honly, hpres, hfr⟩ := hloop.2
  dsimp only
  unfold stLeafEdgesProg
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  refine ⟨hbd, hint, fun r hr => hleaf r (by omega), fun p hp hcan ch h1 h2 hlt => ?_,
    hpres, hfr, by omega⟩
  rcases honly p hp hcan ch h1 h2 hlt with h1 | ⟨r', hr', h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨r', by omega, h2⟩

private theorem stLeafKeyProg_realizes :
    Realizes .exact stLeafKeyProg (WordEncoding.encode (α := (STBuildArgs × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ =>
        let a := p.1.1; let r := p.1.2
        r < a.n ∧ Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stLeafKeyProg
  realize []
  all_goals
    obtain ⟨hr, hfws⟩ := h
    have hst_ws : stBuildWsSize d.1.1.n d.1.1.σ = 55 * d.1.1.n + d.1.1.σ + 45 := rfl
    first
      | exact hfws.of_le (by omega)
      | omega

private theorem stLeafEdgesBody_realizes :
    Realizes .exact stLeafEdgesBody (WordEncoding.encode (α := (STBuildArgs × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1.1; let r := p.1.2; let pnode := p.2.1; let wp := p.2.2.1; let sar := p.2.2.2
        r < a.n ∧ pnode < a.n ∧ wp ≤ a.n ∧ sar ≤ a.n ∧
        (∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ) ∧
        Fits w (a.xBase + a.n) ∧ Fits w (a.childBase + a.n * a.σ) ∧
        Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stLeafEdgesBody
  realize []
  all_goals
    obtain ⟨hr, hp, hwp, hsar, hch, hfx, hfc, hfws⟩ := h
    have hst_ws : stBuildWsSize d.1.1.n d.1.1.σ = 55 * d.1.1.n + d.1.1.σ + 45 := rfl
    first
      | exact hfx.of_le (by omega)
      | exact hfws.of_le (by omega)
      | exact (hch _ (by omega)).1
      | (exact hfc.of_le (by
          have h1 := hch (d.2.2.2 + d.2.2.1) (by omega)
          have hmul : (d.2.1 + 1) * d.1.1.σ ≤ d.1.1.n * d.1.1.σ := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega))

private theorem stLeafEdgesStep_realizes :
    Realizes .exact stLeafEdgesStep (WordEncoding.encode (α := STBuildArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let a := p.1; let r := p.2
        r < a.n ∧
        (∀ k < a.n, s.mem (a.wsBase + 8 * a.n + 6 + k) < a.n) ∧
        (∀ k < a.n, s.mem (a.wsBase + 3 * a.n + 6 + k) ≤ a.n) ∧
        s.mem (a.wsBase + a.n + 3 + r) ≤ a.n ∧
        (∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ) ∧
        Fits w (a.xBase + a.n) ∧ Fits w (a.childBase + a.n * a.σ) ∧
        Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stLeafEdgesStep
  realize [stLeafKeyProg_realizes, stLeafEdgesBody_realizes]
  all_goals
    obtain ⟨hr, hrep, hw, hsar, hch, hfx, hfc, hfws⟩ := h
    have hst_ws : stBuildWsSize d.1.n d.1.σ = 55 * d.1.n + d.1.σ + 45 := rfl
    have hk_lt := clientResult_stLeafKeyProg_lt (a := d.1) (r := d.2)
      (wr := s.mem (d.1.wsBase + 3 * d.1.n + 6 + d.2)) (s := s) hr
    have hk_st := clientState_stLeafKeyProg d.1 d.2 (s.mem (d.1.wsBase + 3 * d.1.n + 6 + d.2)) s
    try rw [hk_st]
    first
      | exact hr
      | exact hrep _ hk_lt
      | exact hw _ (hrep _ hk_lt)
      | exact hsar
      | exact hch
      | exact hfx
      | exact hfc
      | exact hfws
      | exact hfws.of_le (by omega)
      | exact hfws.of_le (by have := hrep _ hk_lt; omega)

/-- Exact Word-RAM realization of `stLeafEdgesProg` with zero local work. -/
theorem stLeafEdgesProg_realizes :
    Realizes .exact stLeafEdgesProg (WordEncoding.encode (α := STBuildArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        (∀ k < a.n, s.mem (a.wsBase + 8 * a.n + 6 + k) < a.n) ∧
        (∀ k < a.n, s.mem (a.wsBase + 3 * a.n + 6 + k) ≤ a.n) ∧
        (∀ r < a.n, s.mem (a.wsBase + a.n + 3 + r) ≤ a.n) ∧
        (∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ) ∧
        Disj a.xBase a.n a.childBase (a.n * a.σ) ∧
        Disj a.childBase (a.n * a.σ) a.wsBase (stBuildWsSize a.n a.σ) ∧
        Fits w (a.xBase + a.n) ∧ Fits w (a.childBase + a.n * a.σ) ∧
        Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stLeafEdgesProg
  realize [stLeafEdgesStep_realizes]
  obtain ⟨hrep, hw, hsa, hch, hxc, hcw, hfx, hfc, hfws⟩ := h
  have hst_ws : stBuildWsSize d.n d.σ = 55 * d.n + d.σ + 45 := rfl
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem r t => r + rem = d.n ∧
      (∀ addr, (addr < d.childBase ∨ d.childBase + d.n * d.σ ≤ addr) → t.mem addr = s.mem addr))
    (fun rem r t ⟨hsum, hpres⟩ => by
      have hr : r < d.n := by omega
      have hws : ∀ off < stBuildWsSize d.n d.σ, t.mem (d.wsBase + off) = s.mem (d.wsBase + off) :=
        fun off hoff => by
          exact hpres _ (by rcases hcw with h | h <;> omega)
      have hrep_t : ∀ k < d.n, t.mem (d.wsBase + 8 * d.n + 6 + k) < d.n := fun k hk => by
        have := hws (8 * d.n + 6 + k) (by omega)
        rw [show d.wsBase + (8 * d.n + 6 + k) = d.wsBase + 8 * d.n + 6 + k by omega] at this
        rw [this]; exact hrep k hk
      have hw_t : ∀ k < d.n, t.mem (d.wsBase + 3 * d.n + 6 + k) ≤ d.n := fun k hk => by
        have := hws (3 * d.n + 6 + k) (by omega)
        rw [show d.wsBase + (3 * d.n + 6 + k) = d.wsBase + 3 * d.n + 6 + k by omega] at this
        rw [this]; exact hw k hk
      have hsar_t : t.mem (d.wsBase + d.n + 3 + r) ≤ d.n := by
        have := hws (d.n + 3 + r) (by omega)
        rw [show d.wsBase + (d.n + 3 + r) = d.wsBase + d.n + 3 + r by omega] at this
        rw [this]; exact hsa r hr
      have hch_t : ∀ i < d.n, 1 ≤ t.mem (d.xBase + i) ∧ t.mem (d.xBase + i) ≤ d.σ :=
        fun i hi => by rw [hpres _ (by rcases hxc with h | h <;> omega)]; exact hch i hi
      refine ⟨⟨hr, hrep_t, hw_t, hsar_t, hch_t, hfx, hfc, hfws⟩, ?_⟩
      unfold stLeafEdgesStep; dsimp only
      have hk_lt := clientResult_stLeafKeyProg_lt (a := d) (r := r)
        (wr := t.mem (d.wsBase + 3 * d.n + 6 + r)) (s := t) hr
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind, clientState_bind,
        clientState_stLeafKeyProg, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, clientResult_bind, clientState_bind,
        clientResult_pure, clientState_pure]
      refine ⟨by omega, fun addr ha => ?_⟩
      rw [mem_stLeafEdgesBody_outside (hrep_t _ hk_lt) hch_t ha]
      exact hpres addr ha)
    ⟨Nat.zero_add _, fun _ _ => rfl⟩

private theorem validHistory_stLeafKeyProg {w : ℕ} {a : STBuildArgs} {r wr : ℕ} {t : Memory.State}
    (hr : r < a.n) (hfws : a.wsBase + stBuildWsSize a.n a.σ ≤ t.frontier) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (stLeafKeyProg ((a, r), wr))) := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  unfold stLeafKeyProg; dsimp only
  exact validHistory_ite (fun _ => validHistory_pure _ _ _)
    (fun _ => validHistory_read_bind (by omega)
      (validHistory_pure _ _ _))

private theorem validHistory_stLeafEdgesBody {w : ℕ} {a : STBuildArgs} {r pnode wp sar : ℕ}
    {t : Memory.State} (hr : r < a.n) (hp : pnode < a.n) (hf2n : Fits w (2 * a.n))
    (hch : ∀ i < a.n, 1 ≤ t.mem (a.xBase + i) ∧ t.mem (a.xBase + i) ≤ a.σ)
    (hfx : a.xBase + a.n ≤ t.frontier) (hfc : a.childBase + a.n * a.σ ≤ t.frontier) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (stLeafEdgesBody ((a, r), (pnode, wp, sar)))) := by
  unfold stLeafEdgesBody; dsimp only
  refine validHistory_ite (fun hlt => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_read_bind (by omega) ?_
  have h1 := hch _ hlt
  have hmul : (pnode + 1) * a.σ ≤ a.n * a.σ := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  exact validHistory_write (by omega) (hf2n.of_le (by omega))

/-- Admissibility of `stLeafEdgesProg`. -/
theorem validHistory_stLeafEdgesProg {w : ℕ} {a : STBuildArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hrep : ∀ k < a.n, s.mem (a.wsBase + 8 * a.n + 6 + k) < a.n)
    (hch : ∀ i < a.n, 1 ≤ s.mem (a.xBase + i) ∧ s.mem (a.xBase + i) ≤ a.σ)
    (hxc : Disj a.xBase a.n a.childBase (a.n * a.σ))
    (hcw : Disj a.childBase (a.n * a.σ) a.wsBase (stBuildWsSize a.n a.σ))
    (hfx : a.xBase + a.n ≤ s.frontier) (hfc : a.childBase + a.n * a.σ ≤ s.frontier)
    (hfws : a.wsBase + stBuildWsSize a.n a.σ ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (stLeafEdgesProg a)) := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  have hf2n : Fits w (2 * a.n) := hwf.frontier_fits.of_le (by omega)
  have haux : ∀ rem r t, r + rem = a.n → Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ addr, (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) → t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate stLeafEdgesStep a rem r)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro r t hsum hwft hfrt hpres
      have hr : r < a.n := by omega
      have hws : ∀ off < stBuildWsSize a.n a.σ, t.mem (a.wsBase + off) = s.mem (a.wsBase + off) :=
        fun off hoff => by
          exact hpres _ (by rcases hcw with h | h <;> omega)
      have hrep_t : ∀ k < a.n, t.mem (a.wsBase + 8 * a.n + 6 + k) < a.n := fun k hk => by
        have := hws (8 * a.n + 6 + k) (by omega)
        rw [show a.wsBase + (8 * a.n + 6 + k) = a.wsBase + 8 * a.n + 6 + k by omega] at this
        rw [this]; exact hrep k hk
      have hch_t : ∀ i < a.n, 1 ≤ t.mem (a.xBase + i) ∧ t.mem (a.xBase + i) ≤ a.σ :=
        fun i hi => by rw [hpres _ (by rcases hxc with h | h <;> omega)]; exact hch i hi
      have hk_lt := clientResult_stLeafKeyProg_lt (a := a) (r := r)
        (wr := t.mem (a.wsBase + 3 * a.n + 6 + r)) (s := t) hr
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (stLeafEdgesStep (a, r))) := by
        unfold stLeafEdgesStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_bind_step
          (validHistory_stLeafKeyProg hr (by omega)) ?_
        rw [clientResult_width, clientState_width, clientState_stLeafKeyProg]
        have hp_lt := hrep_t _ hk_lt
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_read_bind (by omega) ?_
        exact validHistory_bind_step
          (validHistory_stLeafEdgesBody hr hp_lt hf2n hch_t (by omega) (by omega))
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep_vh ?_
      rw [clientResult_width, clientState_width]
      have hwft' : Memory.WellFormed w
          ((Memory.spec 0).clientState t (stLeafEdgesStep (a, r))) :=
        (clientState_width (w := w) ..) ▸ wellFormed_clientState hwft hstep_vh
      have hres_s : (Memory.spec 0).clientResult t (stLeafEdgesStep (a, r)) = r + 1 := by
        unfold stLeafEdgesStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind, clientResult_bind_read,
          clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure]
      have hfr_s : ((Memory.spec 0).clientState t (stLeafEdgesStep (a, r))).frontier =
          s.frontier := by
        unfold stLeafEdgesStep; dsimp only
        rw [clientState_bind_read, clientState_bind, clientState_stLeafKeyProg,
          clientState_bind_read, clientState_bind_read, clientState_bind_read,
          clientState_bind, clientState_pure, frontier_stLeafEdgesBody, hfrt]
      have hpres_s : ∀ addr, (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) →
          ((Memory.spec 0).clientState t (stLeafEdgesStep (a, r))).mem addr = s.mem addr :=
        fun addr ha => by
          unfold stLeafEdgesStep; dsimp only
          rw [clientState_bind_read, clientState_bind, clientState_stLeafKeyProg,
            clientState_bind_read, clientState_bind_read, clientState_bind_read,
            clientState_bind, clientState_pure,
            mem_stLeafEdgesBody_outside (hrep_t _ hk_lt) hch_t ha]
          exact hpres addr ha
      rw [hres_s]
      exact ih (r + 1) _ (by omega) hwft' hfr_s hpres_s
  unfold stLeafEdgesProg
  exact validHistory_bind_step (haux a.n 0 s (Nat.zero_add _) hwf rfl (fun _ _ => rfl))
    (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
