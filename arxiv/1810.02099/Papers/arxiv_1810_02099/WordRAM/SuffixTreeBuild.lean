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

public import Papers.arxiv_1810_02099.WordRAM.SuffixTreeBuildSlink
public import Papers.arxiv_1810_02099.WordRAM.SuffixTreeBuildEdges

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Full `O(n * σ)` Explicit Suffix Tree Builder (`SuffixTreeBuild`)

Assembles the complete explicit `σ`-ary suffix tree `ST(x)` from `x[0..n)` over `{1, …, σ}` in
`O(n * σ + n + σ)` Word-RAM time (`O(n)` over constant alphabet `σ = O(1)`):

1. `stBuildPart1`: copies `T = x ++ [σ + 1]`, runs `dc3Prog`, `kasaiProg`, `rmqBuildProg`, and
   `lcpTreeProg`.
2. `stBuildPart2`: runs `stParRepProg`, `stNodeSlinkProg`, initializes `child[0..n * σ)` to `2 * n`,
   and runs `stIntEdgesProg` and `stLeafEdgesProg`.
3. `stBuildProg`: combines both parts, returning `root` and establishing `SuffixTreeValid`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Congruence Helpers for `lcpTreeL`, `lcpTreeR`, and `LCPTreeRepSpec` -/

private theorem lcpTreeL_congr {w₁ w₂ : ℕ → ℕ} {m k : ℕ} (hk : k < m)
    (h : ∀ j < m, w₁ j = w₂ j) : lcpTreeL w₁ k = lcpTreeL w₂ k := by
  apply lcpTreeL_eq_of_bounds (lcpTreeL_le w₂ k)
  · intro j hj1 hj2; rw [h k hk, h j (by omega)]; exact lcpTreeL_spec_lt hj1 hj2
  · intro hpos
    rw [h k hk, h (lcpTreeL w₂ k - 1) (by have := lcpTreeL_le w₂ k; omega)]
    exact lcpTreeL_spec_pred hpos

private theorem lcpTreeR_congr {w₁ w₂ : ℕ → ℕ} {m k : ℕ} (hk : k < m)
    (h : ∀ j < m, w₁ j = w₂ j) : lcpTreeR w₁ m k = lcpTreeR w₂ m k := by
  apply lcpTreeR_eq_of_bounds (le_lcpTreeR w₂ m k) (lcpTreeR_lt hk)
  · intro j hj1 hj2
    rw [h k hk, h j (by have := lcpTreeR_lt (w := w₂) hk; omega)]
    exact lcpTreeR_spec_le hj1 hj2
  · intro hlt
    rw [h k hk, h (lcpTreeR w₂ m k + 1) hlt]
    exact lcpTreeR_spec_succ hk hlt

private theorem lcpTreeRepSpec_congr {w₁ w₂ left₁ left₂ right₁ right₂ par₁ par₂ rep₁ rep₂ : ℕ → ℕ}
    {n root : ℕ} (hs : LCPTreeRepSpec w₁ left₁ right₁ par₁ rep₁ n root)
    (hw : ∀ k < n, w₁ k = w₂ k) (hl : ∀ k < n, left₁ k = left₂ k)
    (hr : ∀ k < n, right₁ k = right₂ k) (hp : ∀ k < n, par₁ k = par₂ k)
    (hrep : ∀ k < n, rep₁ k = rep₂ k) :
    LCPTreeRepSpec w₂ left₂ right₂ par₂ rep₂ n root where
  hroot_lt := hs.hroot_lt
  hroot_L := by rw [← lcpTreeL_congr hs.hroot_lt hw]; exact hs.hroot_L
  hroot_R := by rw [← lcpTreeR_congr hs.hroot_lt hw]; exact hs.hroot_R
  hroot_par := by rw [← hp root hs.hroot_lt]; exact hs.hroot_par
  hroot_rep := by rw [← hrep root hs.hroot_lt]; exact hs.hroot_rep
  hrep_lt := fun v hv => by rw [← hrep v hv]; exact hs.hrep_lt v hv
  hrep_idem := fun v hv => by
    have hlt := hs.hrep_lt v hv
    rw [← hrep v hv, ← hrep _ hlt]; exact hs.hrep_idem v hv
  hrep_w := fun v hv => by
    have hlt := hs.hrep_lt v hv
    rw [← hrep v hv, ← hw _ hlt, ← hw v hv]; exact hs.hrep_w v hv
  hrep_L := fun v hv => by
    have hlt := hs.hrep_lt v hv
    rw [← hrep v hv, ← lcpTreeL_congr hlt hw, ← lcpTreeL_congr hv hw]; exact hs.hrep_L v hv
  hrep_R := fun v hv => by
    have hlt := hs.hrep_lt v hv
    rw [← hrep v hv, ← lcpTreeR_congr hlt hw, ← lcpTreeR_congr hv hw]; exact hs.hrep_R v hv
  hpar_lt := fun v hv => by rw [← hp v hv]; exact hs.hpar_lt v hv
  hpar_child := fun v hv hne => by
    have hplt := hs.hpar_lt v hv
    rw [← hp v hv, ← hl _ hplt, ← hr _ hplt,
      ← lcpTreeL_congr hplt hw, ← lcpTreeL_congr hv hw,
      ← lcpTreeR_congr hplt hw, ← lcpTreeR_congr hv hw]
    exact hs.hpar_child v hv hne
  hrep_step := fun v hv hne => by
    have hplt := hs.hpar_lt v hv
    have ⟨h1, h2⟩ := hs.hrep_step v hv hne
    rw [← hp v hv]
    refine ⟨fun heq => ?_, fun hlt => ?_⟩
    · rw [← hw v hv, ← hw _ hplt] at heq
      rw [← hrep v hv, ← hrep _ hplt]
      exact h1 heq
    · rw [← hw _ hplt, ← hw v hv] at hlt
      rw [← hrep v hv]
      exact h2 hlt

/-! ## Two-Stage Program Definition -/

private def stBuildPart1 (a : STBuildArgs) : Memory.Prog (ℕ × RMQMeta) := do
  copyRange ((a.xBase, a.wsBase), a.n)
  Memory.write (a.wsBase + a.n) (a.σ + 1)
  dc3Prog ⟨a.wsBase, a.n + 1, a.σ + 2, a.wsBase + a.n + 3, a.wsBase + 39 * a.n + 18⟩
  kasaiProg ⟨a.n + 1, a.wsBase, a.wsBase + a.n + 3, a.wsBase + 2 * a.n + 4, a.wsBase + 3 * a.n + 5⟩
  let rmq ← rmqBuildProg (a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 9 * a.n + 6)
  let root ← lcpTreeProg ⟨a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 4 * a.n + 6,
    a.wsBase + 5 * a.n + 6, a.wsBase + 6 * a.n + 6, a.wsBase + 39 * a.n + 18⟩
  pure (root, rmq)

private def stBuildPart2 (p : (STBuildArgs × ℕ) × RMQMeta) : Memory.Prog Unit := do
  let a := p.1.1; let root := p.1.2; let rmq := p.2
  stParRepProg (a, root)
  stNodeSlinkProg ((a, root), rmq)
  fillRange ((a.childBase, 2 * a.n), a.n * a.σ)
  stIntEdgesProg (a, root)
  stLeafEdgesProg a

/-- Builds the explicit `σ`-ary suffix tree `ST(x)` into `depth`, `occ`, `slink`, `child`, and
returns the root node index `< a.n`. -/
def stBuildProg (a : STBuildArgs) : Memory.Prog ℕ := do
  let res ← stBuildPart1 a
  stBuildPart2 ((a, res.1), res.2)
  pure res.1

/-! ## Part-1 Stage States and Spec -/

private noncomputable def stS1 (a : STBuildArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (copyRange ((a.xBase, a.wsBase), a.n))

private noncomputable def stS2 (a : STBuildArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (stS1 a s) (Memory.write (a.wsBase + a.n) (a.σ + 1))

private noncomputable def stS3 (a : STBuildArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (stS2 a s)
    (dc3Prog ⟨a.wsBase, a.n + 1, a.σ + 2, a.wsBase + a.n + 3, a.wsBase + 39 * a.n + 18⟩)

private noncomputable def stS4 (a : STBuildArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (stS3 a s)
    (kasaiProg ⟨a.n + 1, a.wsBase, a.wsBase + a.n + 3, a.wsBase + 2 * a.n + 4,
      a.wsBase + 3 * a.n + 5⟩)

private noncomputable def stRmq (a : STBuildArgs) (s : Memory.State) : RMQMeta :=
  (Memory.spec 0).clientResult (stS4 a s)
    (rmqBuildProg (a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 9 * a.n + 6))

private noncomputable def stS5 (a : STBuildArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (stS4 a s)
    (rmqBuildProg (a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 9 * a.n + 6))

private noncomputable def stRoot (a : STBuildArgs) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult (stS5 a s)
    (lcpTreeProg ⟨a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 4 * a.n + 6,
      a.wsBase + 5 * a.n + 6, a.wsBase + 6 * a.n + 6, a.wsBase + 39 * a.n + 18⟩)

private noncomputable def stS6 (a : STBuildArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (stS5 a s)
    (lcpTreeProg ⟨a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 4 * a.n + 6,
      a.wsBase + 5 * a.n + 6, a.wsBase + 6 * a.n + 6, a.wsBase + 39 * a.n + 18⟩)

private theorem stBuildPart1_res_state (a : STBuildArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (stBuildPart1 a) = (stRoot a s, stRmq a s) ∧
    (Memory.spec 0).clientState s (stBuildPart1 a) = stS6 a s := by
  unfold stBuildPart1; dsimp only
  constructor
  · rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_pure]; rfl
  · rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_pure]; rfl

private structure STPart1Spec (a : STBuildArgs) (s : Memory.State) : Prop where
  hdc3_v : DC3Valid ⟨a.wsBase, a.n + 1, a.σ + 2, a.wsBase + a.n + 3,
    a.wsBase + 39 * a.n + 18⟩ (stS2 a s).mem
  hk_d : KasaiDisj ⟨a.n + 1, a.wsBase, a.wsBase + a.n + 3, a.wsBase + 2 * a.n + 4,
    a.wsBase + 3 * a.n + 5⟩
  hlt_v : LCPTreeValid ⟨a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 4 * a.n + 6,
    a.wsBase + 5 * a.n + 6, a.wsBase + 6 * a.n + 6, a.wsBase + 39 * a.n + 18⟩
  hfr1 : (stS1 a s).frontier = s.frontier
  hfr2 : (stS2 a s).frontier = s.frontier
  hfr3 : (stS3 a s).frontier = s.frontier
  hfr4 : (stS4 a s).frontier = s.frontier
  hfr5 : (stS5 a s).frontier = s.frontier
  hfr6 : (stS6 a s).frontier = s.frontier
  hsa : IsSuffixArray (memList s.mem a.xBase a.n ++ [a.σ + 1])
    (memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1))
  hs3_T : ∀ i (hi : i < a.n + 1), (stS3 a s).mem (a.wsBase + i) =
    (memList s.mem a.xBase a.n ++ [a.σ + 1])[i]'(by simp [memList_length]; omega)
  hs3_sa : ∀ r (hr : r < a.n + 1), (stS3 a s).mem (a.wsBase + a.n + 3 + r) =
    (memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1))[r]'(by simp [memList_length]; omega)
  hs6_sa : ∀ i (hi : i < a.n + 1), (stS6 a s).mem (a.wsBase + a.n + 3 + i) =
    (memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1))[i]'(by simp [memList_length]; omega)
  hs6_rk : ∀ i (hi : i < a.n + 1),
    (stS6 a s).mem (a.wsBase + 2 * a.n + 4 +
      (memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1))[i]'(by
        simp [memList_length]; omega)) = i
  hs6_w : ∀ k < a.n, (stS6 a s).mem (a.wsBase + 3 * a.n + 6 + k) =
    (lcpArray (memList s.mem a.xBase a.n ++ [a.σ + 1])
      (memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1)))[k + 1]?.getD 0
  hrmq_arr : (stRmq a s).arrBase = a.wsBase + 3 * a.n + 6
  hrmq_n : (stRmq a s).n = a.n
  hrmq_lo : a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).blkSigBase ∧
    a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).microTblBase ∧
    a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).stBase ∧
    a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).logBase ∧
    a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).powBase
  hrmq_hi : (stRmq a s).blkSigBase + (stRmq a s).M ≤ a.wsBase + 39 * a.n + 18 ∧
    (stRmq a s).microTblBase + (stRmq a s).S * ((stRmq a s).b * (stRmq a s).b) ≤
      a.wsBase + 39 * a.n + 18 ∧
    (stRmq a s).stBase + (stRmq a s).K * (stRmq a s).M ≤ a.wsBase + 39 * a.n + 18 ∧
    (stRmq a s).logBase + (stRmq a s).M + 1 ≤ a.wsBase + 39 * a.n + 18 ∧
    (stRmq a s).powBase + (stRmq a s).K ≤ a.wsBase + 39 * a.n + 18
  hrmq_v6 : RMQValid (stRmq a s) (stS6 a s).mem
  hroot_lt : stRoot a s < a.n
  hroot_L : lcpTreeL (fun j => (stS6 a s).mem (a.wsBase + 3 * a.n + 6 + j)) (stRoot a s) = 0
  hroot_R : lcpTreeR (fun j => (stS6 a s).mem (a.wsBase + 3 * a.n + 6 + j)) a.n (stRoot a s) + 1 =
    a.n
  hpop_lt : ∀ p < a.n, (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + p) < a.n
  hpop_inj : ∀ p₁ < a.n, ∀ p₂ < a.n,
    (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + p₁) = (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + p₂) →
    p₁ = p₂
  hpop_surj : ∀ k < a.n, ∃ p < a.n, (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + p) = k
  hleft : ∀ k < a.n,
    let w := fun j => (stS6 a s).mem (a.wsBase + 3 * a.n + 6 + j)
    (stS6 a s).mem (a.wsBase + 4 * a.n + 6 + k) ≤ a.n ∧
    ((stS6 a s).mem (a.wsBase + 4 * a.n + 6 + k) = a.n → lcpTreeL w k = k) ∧
    ((stS6 a s).mem (a.wsBase + 4 * a.n + 6 + k) < a.n →
      (∃ p < a.n, (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + p) =
          (stS6 a s).mem (a.wsBase + 4 * a.n + 6 + k) ∧
        ∀ q < a.n, (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + q) = k → p < q) ∧
      lcpTreeL w k = lcpTreeL w ((stS6 a s).mem (a.wsBase + 4 * a.n + 6 + k)) ∧
      lcpTreeR w a.n ((stS6 a s).mem (a.wsBase + 4 * a.n + 6 + k)) + 1 = k)
  hright : ∀ p < a.n,
    let w := fun j => (stS6 a s).mem (a.wsBase + 3 * a.n + 6 + j)
    let k := (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + p)
    (stS6 a s).mem (a.wsBase + 5 * a.n + 6 + k) ≤ a.n ∧
    ((stS6 a s).mem (a.wsBase + 5 * a.n + 6 + k) = a.n → lcpTreeR w a.n k = k) ∧
    ((stS6 a s).mem (a.wsBase + 5 * a.n + 6 + k) < a.n →
      (∃ q < p, (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + q) =
        (stS6 a s).mem (a.wsBase + 5 * a.n + 6 + k)) ∧
      lcpTreeL w ((stS6 a s).mem (a.wsBase + 5 * a.n + 6 + k)) = k + 1 ∧
      lcpTreeR w a.n k = lcpTreeR w a.n ((stS6 a s).mem (a.wsBase + 5 * a.n + 6 + k)))
  hs6_pres : ∀ addr, (addr < a.wsBase ∨ a.wsBase + stBuildWsSize a.n a.σ ≤ addr) →
    (stS6 a s).mem addr = s.mem addr
  hcost1 : memoryCost (stBuildPart1 a) s ≤ 526 * a.n + 12 * a.σ + 416

private theorem buildSTPart1 {a : STBuildArgs} {s : Memory.State} (hv : STBuildValid a s.mem) :
    STPart1Spec a s := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  have hdc3_ws : dc3WsSize (a.n + 1) (a.σ + 2) = 15 * (a.n + 1) + (a.σ + 2) + 4 := rfl
  have hn := hv.hn; have hσ := hv.hσ
  have hxw := hv.x_ws
  set x := memList s.mem a.xBase a.n
  set T := x ++ [a.σ + 1]
  have hTlen : T.length = a.n + 1 := by simp [T, x, memList_length]
  have h1 := copyRange_spec (src := a.xBase) (dst := a.wsBase) (len := a.n)
    (by rcases hxw with h | h <;> omega) s
  have hfr1 : (stS1 a s).frontier = s.frontier := frontier_copyRange a.xBase a.wsBase a.n s
  have hfr2 : (stS2 a s).frontier = s.frontier := by
    unfold stS2; rw [clientState_write]; exact hfr1
  have hs2_T : ∀ i (hi : i < a.n + 1), (stS2 a s).mem (a.wsBase + i) = T[i]'(by omega) := by
    intro i hi
    unfold stS2 stS1; rw [clientState_write]; dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [Function.update_of_ne (by omega), h1.1 i hlt]
      dsimp only [T]
      rw [List.getElem_append_left (by rw [memList_length]; exact hlt)]
      simp only [x, memList_getElem]
    · rw [Function.update_self]
      dsimp only [T]
      rw [List.getElem_append_right (by rw [memList_length])]
      simp only [x, memList_length, Nat.sub_self, List.getElem_singleton]
  have hs2_list : memList (stS2 a s).mem a.wsBase (a.n + 1) = T := by
    apply List.ext_getElem (by rw [memList_length, hTlen])
    intro i hi _; rw [memList_getElem]; exact hs2_T i (by rw [memList_length] at hi; exact hi)
  have hs2_pres : ∀ addr, (addr < a.wsBase ∨ a.wsBase + (a.n + 1) ≤ addr) →
      (stS2 a s).mem addr = s.mem addr := fun addr ha => by
    unfold stS2 stS1; rw [clientState_write]; dsimp only
    rw [Function.update_of_ne (by omega)]; exact h1.2 addr (by omega)
  have hdc3_v : DC3Valid ⟨a.wsBase, a.n + 1, a.σ + 2, a.wsBase + a.n + 3,
      a.wsBase + 39 * a.n + 18⟩ (stS2 a s).mem := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, Or.inl (by dsimp only; omega),
      Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩
    · rw [hs2_T i hi]; dsimp only [T]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · rw [List.getElem_append_left (by rw [memList_length]; exact hlt)]
        simp only [x, memList_getElem]; exact (hv.hchars i hlt).1
      · rw [List.getElem_append_right (by rw [memList_length])]
        simp only [x, memList_length, Nat.sub_self, List.getElem_singleton]; omega
    · rw [hs2_T i hi]; dsimp only [T]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · rw [List.getElem_append_left (by rw [memList_length]; exact hlt)]
        simp only [x, memList_getElem]; have := (hv.hchars i hlt).2; omega
      · rw [List.getElem_append_right (by rw [memList_length])]
        simp only [x, memList_length, Nat.sub_self, List.getElem_singleton]; omega
  have h3 := dc3Prog_spec hdc3_v; dsimp only at h3
  have hfr3 : (stS3 a s).frontier = s.frontier := h3.2.2.1.trans hfr2
  have hsa : IsSuffixArray T (memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1)) := by
    have := h3.1; rwa [hs2_list] at this
  set sa := memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1)
  have hs3_T : ∀ i (hi : i < a.n + 1), (stS3 a s).mem (a.wsBase + i) = T[i]'(by omega) :=
    fun i hi => (h3.2.1 _ (by omega) (by omega)).trans (hs2_T i hi)
  have hs3_sa : ∀ r (hr : r < a.n + 1), (stS3 a s).mem (a.wsBase + a.n + 3 + r) =
      sa[r]'(by simp [sa, memList_length]; omega) := fun r hr => by
    simp only [sa, memList_getElem]
  have hk_d : KasaiDisj ⟨a.n + 1, a.wsBase, a.wsBase + a.n + 3, a.wsBase + 2 * a.n + 4,
      a.wsBase + 3 * a.n + 5⟩ :=
    ⟨Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
     Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩
  have h4 := kasaiProg_spec hk_d hTlen hsa hs3_T (fun r hr => hs3_sa r hr); dsimp only at h4
  have hfr4 : (stS4 a s).frontier = s.frontier := h4.2.2.2.1.trans hfr3
  have hs4_w : ∀ k < a.n, (stS4 a s).mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray T sa)[k + 1]?.getD 0 := fun k hk => by
    have hidx : a.wsBase + 3 * a.n + 6 + k = a.wsBase + 3 * a.n + 5 + (k + 1) := by omega
    unfold stS4; rw [hidx, h4.2.1 (k + 1) (by omega),
      List.getElem?_eq_getElem (by rw [length_lcpArray, hsa.length_eq, hTlen]; omega),
      Option.getD_some]
  obtain ⟨hrmq_arr, hrmq_n, _, _, _, _, hrmq_bs, hhi1, hhi2, hhi3, hhi4, hhi5,
    hrmq_v5, hs5_pres, hs5_fr, hc5⟩ := rmqBuildProg_spec (arrBase := a.wsBase + 3 * a.n + 6)
    (n := a.n) (rmqBase := a.wsBase + 9 * a.n + 6) (s := stS4 a s) hn (Or.inl (by omega))
  have h5_lo := rmqBuildProg_lo_bases (a.wsBase + 3 * a.n + 6) a.n (a.wsBase + 9 * a.n + 6)
    (stS4 a s)
  change (stRmq a s).arrBase = _ at hrmq_arr
  change (stRmq a s).n = _ at hrmq_n
  change (stRmq a s).blkSigBase = _ at hrmq_bs
  change (stRmq a s).blkSigBase ≤ (stRmq a s).microTblBase ∧
    (stRmq a s).blkSigBase ≤ (stRmq a s).stBase ∧
    (stRmq a s).blkSigBase ≤ (stRmq a s).logBase ∧
    (stRmq a s).blkSigBase ≤ (stRmq a s).powBase at h5_lo
  obtain ⟨h5l1, h5l2, h5l3, h5l4⟩ := h5_lo
  change (stRmq a s).blkSigBase + (stRmq a s).M ≤ _ at hhi1
  change (stRmq a s).microTblBase + (stRmq a s).S * ((stRmq a s).b * (stRmq a s).b) ≤ _ at hhi2
  change (stRmq a s).stBase + (stRmq a s).K * (stRmq a s).M ≤ _ at hhi3
  change (stRmq a s).logBase + (stRmq a s).M + 1 ≤ _ at hhi4
  change (stRmq a s).powBase + (stRmq a s).K ≤ _ at hhi5
  have hfr5 : (stS5 a s).frontier = s.frontier := hs5_fr.trans hfr4
  have hlt_v : LCPTreeValid ⟨a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 4 * a.n + 6,
      a.wsBase + 5 * a.n + 6, a.wsBase + 6 * a.n + 6, a.wsBase + 39 * a.n + 18⟩ :=
    ⟨Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
     Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
     Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
     Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
     Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩
  have h6 := lcpTreeProg_spec (s := stS5 a s) hlt_v; dsimp only at h6
  have hfr6 : (stS6 a s).frontier = s.frontier := h6.2.2.2.2.2.2.2.2.1.trans hfr5
  have hrmq_lo : a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).blkSigBase ∧
      a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).microTblBase ∧
      a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).stBase ∧
      a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).logBase ∧
      a.wsBase + 9 * a.n + 6 ≤ (stRmq a s).powBase :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hrmq_hi : (stRmq a s).blkSigBase + (stRmq a s).M ≤ a.wsBase + 39 * a.n + 18 ∧
      (stRmq a s).microTblBase + (stRmq a s).S * ((stRmq a s).b * (stRmq a s).b) ≤
        a.wsBase + 39 * a.n + 18 ∧
      (stRmq a s).stBase + (stRmq a s).K * (stRmq a s).M ≤ a.wsBase + 39 * a.n + 18 ∧
      (stRmq a s).logBase + (stRmq a s).M + 1 ≤ a.wsBase + 39 * a.n + 18 ∧
      (stRmq a s).powBase + (stRmq a s).K ≤ a.wsBase + 39 * a.n + 18 :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hs6_w_eq5 : ∀ j < a.n,
      (stS6 a s).mem (a.wsBase + 3 * a.n + 6 + j) = (stS5 a s).mem (a.wsBase + 3 * a.n + 6 + j) :=
    fun j hj => h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega)
  have hrmq_v6 : RMQValid (stRmq a s) (stS6 a s).mem := rmqValid_of_mem_eq hrmq_v5
    (fun j hj => by rw [hrmq_arr]; exact hs6_w_eq5 j (by omega))
    (fun j hj => h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega))
    (fun j hj => h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega))
    (fun j hj => h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega))
    (fun j hj => h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega))
    (fun j hj => h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega))
  have hroot := h6.2.1 (by omega)
  have hroot_lt : stRoot a s < a.n := hroot.1
  have hcost1 : memoryCost (stBuildPart1 a) s ≤ 526 * a.n + 12 * a.σ + 416 := by
    unfold stBuildPart1
    rw [memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write]
    change memoryCost (copyRange ((a.xBase, a.wsBase), a.n)) s +
      (1 + memoryCost (do
        dc3Prog ⟨a.wsBase, a.n + 1, a.σ + 2, a.wsBase + a.n + 3, a.wsBase + 39 * a.n + 18⟩
        kasaiProg ⟨a.n + 1, a.wsBase, a.wsBase + a.n + 3, a.wsBase + 2 * a.n + 4,
          a.wsBase + 3 * a.n + 5⟩
        let rmq ← rmqBuildProg (a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 9 * a.n + 6)
        let root ← lcpTreeProg ⟨a.wsBase + 3 * a.n + 6, a.n, a.wsBase + 4 * a.n + 6,
          a.wsBase + 5 * a.n + 6, a.wsBase + 6 * a.n + 6, a.wsBase + 39 * a.n + 18⟩
        pure (root, rmq)) (stS2 a s)) ≤ _
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    have hc1 := memoryCost_copyRange_le a.xBase a.wsBase a.n s
    have hc3 := h3.2.2.2; have hc4 := h4.2.2.2.2
    have hc6 := h6.2.2.2.2.2.2.2.2.2
    change memoryCost _ (stS2 a s) ≤ _ at hc3
    change memoryCost _ (stS3 a s) ≤ _ at hc4
    change memoryCost _ (stS4 a s) ≤ _ at hc5
    change memoryCost _ (stS5 a s) ≤ _ at hc6
    dsimp only [stS3, stS4, stS5] at hc4 hc5 hc6
    omega
  refine ⟨hdc3_v, hk_d, hlt_v, hfr1, hfr2, hfr3, hfr4, hfr5, hfr6, hsa, hs3_T, hs3_sa,
    fun i hi => ?_, fun i hi => ?_, fun k hk => ?_, hrmq_arr, hrmq_n, hrmq_lo, hrmq_hi, hrmq_v6,
    hroot_lt, by rw [lcpTreeL_congr hroot_lt hs6_w_eq5]; exact hroot.2.1,
    by rw [lcpTreeR_congr hroot_lt hs6_w_eq5]; exact hroot.2.2,
    h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, fun k hk => ?_, fun p hp => ?_, fun addr ha => ?_, hcost1⟩
  · exact (h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega)).trans
      ((hs5_pres _ (by omega)).trans ((h4.2.2.1 _ (by omega) (by omega)).trans (hs3_sa i hi)))
  · have hsa_lt : (memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1))[i]'(by
        rw [memList_length]; exact hi) < a.n + 1 := by
      have := hsa.getElem_lt (r := i) (by rw [memList_length]; exact hi)
      rw [hTlen] at this; exact this
    exact (h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by omega)).trans
      ((hs5_pres _ (by omega)).trans (h4.1 i (by omega)))
  · exact (hs6_w_eq5 k hk).trans ((hs5_pres _ (by omega)).trans (hs4_w k hk))
  · have ⟨h1, h2, h3⟩ := h6.2.2.2.2.2.1 k hk
    refine ⟨h1, fun heq => by rw [lcpTreeL_congr hk hs6_w_eq5]; exact h2 heq, fun hlt => ?_⟩
    have ⟨hp1, hL, hR⟩ := h3 hlt
    have hlt' : (stS6 a s).mem (a.wsBase + 4 * a.n + 6 + k) < a.n := hlt
    rw [lcpTreeL_congr hk hs6_w_eq5, lcpTreeL_congr hlt' hs6_w_eq5, lcpTreeR_congr hlt' hs6_w_eq5]
    exact ⟨hp1, hL, hR⟩
  · have ⟨h1, h2, h3⟩ := h6.2.2.2.2.2.2.1 p hp
    have hk_lt : (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + p) < a.n := h6.2.2.1 p hp
    refine ⟨h1, fun heq => by rw [lcpTreeR_congr hk_lt hs6_w_eq5]; exact h2 heq, fun hlt => ?_⟩
    have ⟨hq1, hL, hR⟩ := h3 hlt
    have hlt' : (stS6 a s).mem (a.wsBase + 5 * a.n + 6 +
        (stS6 a s).mem (a.wsBase + 6 * a.n + 6 + p)) < a.n := hlt
    rw [lcpTreeL_congr hlt' hs6_w_eq5, lcpTreeR_congr hk_lt hs6_w_eq5,
      lcpTreeR_congr hlt' hs6_w_eq5]
    exact ⟨hq1, hL, hR⟩
  · exact (h6.2.2.2.2.2.2.2.1 addr (by omega) (by omega) (by omega) (by omega)).trans
      ((hs5_pres addr (by omega)).trans ((h4.2.2.1 addr (by omega) (by omega)).trans
        ((h3.2.1 addr (by omega) (by omega)).trans (hs2_pres addr (by omega)))))

/-! ## Full Specification of `stBuildProg` -/

/-- Complete functional specification and linear-in-`n * σ` memory-cost bound of `stBuildProg`:
populates `depth`, `occ`, `slink`, and `child` satisfying `SuffixTreeValid`, preserves all memory
outside the output and scratch arrays, and uses at most `600 * n + 15 * σ + n * σ + 450` memory
operations. -/
theorem stBuildProg_spec {a : STBuildArgs} {s : Memory.State} (hv : STBuildValid a s.mem) :
    let root := (Memory.spec 0).clientResult s (stBuildProg a)
    let s' := (Memory.spec 0).clientState s (stBuildProg a)
    let x := memList s.mem a.xBase a.n
    root < a.n ∧
    (∃ isExp, SuffixTreeValid x a.σ root isExp
      (fun u => s'.mem (a.depthBase + u))
      (fun u => s'.mem (a.occBase + u))
      (fun u => s'.mem (a.slinkBase + u))
      (fun k => s'.mem (a.childBase + k))) ∧
    (∀ addr,
      (addr < a.depthBase ∨ a.depthBase + 2 * a.n ≤ addr) →
      (addr < a.occBase ∨ a.occBase + 2 * a.n ≤ addr) →
      (addr < a.slinkBase ∨ a.slinkBase + a.n ≤ addr) →
      (addr < a.childBase ∨ a.childBase + a.n * a.σ ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + stBuildWsSize a.n a.σ ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (stBuildProg a) s ≤ 600 * a.n + 15 * a.σ + a.n * a.σ + 450 := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  have p1 := buildSTPart1 hv
  have hn := hv.hn; have hσ := hv.hσ
  have hx_d := hv.x_depth; have hx_o := hv.x_occ; have hx_s := hv.x_slink
  have hx_c := hv.x_child; have hx_w := hv.x_ws
  have hd_o := hv.depth_occ; have hd_s := hv.depth_slink; have hd_c := hv.depth_child
  have hd_w := hv.depth_ws; have ho_s := hv.occ_slink; have ho_c := hv.occ_child
  have ho_w := hv.occ_ws; have hs_c := hv.slink_child; have hs_w := hv.slink_ws
  have hc_w := hv.child_ws
  set x := memList s.mem a.xBase a.n
  set sa := memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1)
  set root := stRoot a s
  set rmq := stRmq a s
  set s6 := stS6 a s
  have hx_len : x.length = a.n := memList_length s.mem a.xBase a.n
  have hx_chars : ∀ i (hi : i < x.length), 1 ≤ x[i] ∧ x[i] ≤ a.σ := fun i hi => by
    simp only [x, memList_getElem]; exact hv.hchars i (by omega)
  have h7 := stParRepProg_spec (a := a) (root := root) (s := s6) hn
    p1.hroot_lt p1.hroot_L p1.hroot_R p1.hpop_lt p1.hpop_inj p1.hpop_surj p1.hleft p1.hright
  set s7 := (Memory.spec 0).clientState s6 (stParRepProg (a, root))
  have hs7_pres_ws : ∀ addr, (addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) →
      s7.mem addr = s6.mem addr := h7.2.1
  have hs7_x : ∀ i (hi : i < x.length), s7.mem (a.xBase + i) = x[i] := fun i hi => by
    rw [hs7_pres_ws _ (by rcases hx_w with h | h <;> omega),
      p1.hs6_pres _ (by rcases hx_w with h | h <;> omega)]
    simp only [x, memList_getElem]
  have hs7_v : STBuildValid a s7.mem :=
    ⟨hn, hσ, fun i hi => by rw [hs7_x i (by omega)]; exact hx_chars i (by omega),
     hv.x_depth, hv.x_occ, hv.x_slink, hv.x_child, hv.x_ws, hv.depth_occ, hv.depth_slink,
     hv.depth_child, hv.depth_ws, hv.occ_slink, hv.occ_child, hv.occ_ws, hv.slink_child,
     hv.slink_ws, hv.child_ws⟩
  have hrmq_v7 : RMQValid rmq s7.mem := rmqValid_of_mem_eq p1.hrmq_v6
    (fun j hj => hs7_pres_ws _ (by
      dsimp only [rmq] at hj ⊢; rw [p1.hrmq_arr]; have := p1.hrmq_n; omega))
    (fun j hj => hs7_pres_ws _ (by dsimp only [rmq]; have := p1.hrmq_lo.1; omega))
    (fun j hj => hs7_pres_ws _ (by dsimp only [rmq]; have := p1.hrmq_lo.2.1; omega))
    (fun j hj => hs7_pres_ws _ (by dsimp only [rmq]; have := p1.hrmq_lo.2.2.1; omega))
    (fun j hj => hs7_pres_ws _ (by dsimp only [rmq]; have := p1.hrmq_lo.2.2.2.1; omega))
    (fun j hj => hs7_pres_ws _ (by dsimp only [rmq]; have := p1.hrmq_lo.2.2.2.2; omega))
  have hs7_sa : ∀ i (hi : i < sa.length), s7.mem (a.wsBase + a.n + 3 + i) = sa[i] := fun i hi => by
    have hi' : i < a.n + 1 := by simpa [sa, memList_length] using hi
    exact (hs7_pres_ws _ (by omega)).trans (p1.hs6_sa i hi')
  have hs7_rk : ∀ i (hi : i < sa.length), s7.mem (a.wsBase + 2 * a.n + 4 + sa[i]) = i :=
    fun i hi => by
      have hi' : i < a.n + 1 := by simpa [sa, memList_length] using hi
      have hlt : sa[i] < a.n + 1 := by
        have := p1.hsa.getElem_lt hi
        rw [List.length_append, List.length_singleton, hx_len] at this; omega
      exact (hs7_pres_ws _ (by omega)).trans (p1.hs6_rk i hi')
  have hs7_w : ∀ k < a.n, s7.mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0 := fun k hk =>
    (hs7_pres_ws _ (by omega)).trans (p1.hs6_w k hk)
  have h8 := stNodeSlinkProg_spec (a := a) (root := root) (rmq := rmq) (x := x) (sa := sa)
    (s := s7) hs7_v hx_len hs7_x p1.hsa hs7_sa hs7_rk hs7_w p1.hrmq_arr p1.hrmq_n p1.hrmq_lo
    p1.hrmq_hi hrmq_v7
  set s8 := (Memory.spec 0).clientState s7 (stNodeSlinkProg ((a, root), rmq))
  have hs8_ws : ∀ off < stBuildWsSize a.n a.σ, s8.mem (a.wsBase + off) = s7.mem (a.wsBase + off) :=
    fun off hoff => by
      exact h8.2.2.2.2.2.1 _ (by rcases hd_w with h | h <;> omega)
        (by rcases ho_w with h | h <;> omega) (by rcases hs_w with h | h <;> omega)
  have hs8_x : ∀ i (hi : i < x.length), s8.mem (a.xBase + i) = x[i] := fun i hi =>
    (h8.2.2.2.2.2.1 _ (by rcases hx_d with h | h <;> omega)
      (by rcases hx_o with h | h <;> omega) (by rcases hx_s with h | h <;> omega)).trans
      (hs7_x i hi)
  have h9 := fillRange_spec a.childBase (2 * a.n) (a.n * a.σ) s8
  have hfr9 := frontier_fillRange a.childBase (2 * a.n) (a.n * a.σ) s8
  set s9 := (Memory.spec 0).clientState s8 (fillRange ((a.childBase, 2 * a.n), a.n * a.σ))
  have hs9_ws : ∀ off < stBuildWsSize a.n a.σ, s9.mem (a.wsBase + off) = s7.mem (a.wsBase + off) :=
    fun off hoff => by
      exact (h9.2 _ (by rcases hc_w with h | h <;> omega)).trans (hs8_ws off hoff)
  have hs9_x : ∀ i (hi : i < x.length), s9.mem (a.xBase + i) = x[i] := fun i hi =>
    (h9.2 _ (by rcases hx_c with h | h <;> omega)).trans (hs8_x i hi)
  have hs9_v : STBuildValid a s9.mem :=
    ⟨hn, hσ, fun i hi => by rw [hs9_x i (by omega)]; exact hx_chars i (by omega),
     hv.x_depth, hv.x_occ, hv.x_slink, hv.x_child, hv.x_ws, hv.depth_occ, hv.depth_slink,
     hv.depth_child, hv.depth_ws, hv.occ_slink, hv.occ_child, hv.occ_ws, hv.slink_child,
     hv.slink_ws, hv.child_ws⟩
  have hs9_sa : ∀ i (hi : i < sa.length), s9.mem (a.wsBase + a.n + 3 + i) = sa[i] := fun i hi => by
    have hi' : i < a.n + 1 := by simpa [sa, memList_length] using hi
    have h := hs9_ws (a.n + 3 + i) (by omega)
    rw [show a.wsBase + (a.n + 3 + i) = a.wsBase + a.n + 3 + i by omega] at h
    exact h.trans (hs7_sa i hi)
  have hs9_w : ∀ k < a.n, s9.mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0 := fun k hk => by
    have h := hs9_ws (3 * a.n + 6 + k) (by omega)
    rw [show a.wsBase + (3 * a.n + 6 + k) = a.wsBase + 3 * a.n + 6 + k by omega] at h
    exact h.trans (hs7_w k hk)
  have hrep9 : LCPTreeRepSpec (fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0)
      (fun k => s9.mem (a.wsBase + 4 * a.n + 6 + k))
      (fun k => s9.mem (a.wsBase + 5 * a.n + 6 + k))
      (fun k => s9.mem (a.wsBase + 7 * a.n + 6 + k))
      (fun k => s9.mem (a.wsBase + 8 * a.n + 6 + k)) x.length root := by
    rw [hx_len]
    refine lcpTreeRepSpec_congr h7.1 (fun k hk => p1.hs6_w k hk)
      (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
    · have h := hs9_ws (4 * a.n + 6 + k) (by omega)
      rw [show a.wsBase + (4 * a.n + 6 + k) = a.wsBase + 4 * a.n + 6 + k by omega] at h
      exact (hs7_pres_ws _ (by omega)).symm.trans h.symm
    · have h := hs9_ws (5 * a.n + 6 + k) (by omega)
      rw [show a.wsBase + (5 * a.n + 6 + k) = a.wsBase + 5 * a.n + 6 + k by omega] at h
      exact (hs7_pres_ws _ (by omega)).symm.trans h.symm
    · have h := hs9_ws (7 * a.n + 6 + k) (by omega)
      rw [show a.wsBase + (7 * a.n + 6 + k) = a.wsBase + 7 * a.n + 6 + k by omega] at h
      exact h.symm
    · have h := hs9_ws (8 * a.n + 6 + k) (by omega)
      rw [show a.wsBase + (8 * a.n + 6 + k) = a.wsBase + 8 * a.n + 6 + k by omega] at h
      exact h.symm
  have h10 := stIntEdgesProg_spec (a := a) (root := root) (x := x) (sa := sa) (s := s9)
    hs9_v hx_len hs9_x p1.hsa hs9_sa hs9_w hrep9 h9.1
  set s10 := (Memory.spec 0).clientState s9 (stIntEdgesProg (a, root))
  have hs10_ws : ∀ off < stBuildWsSize a.n a.σ,
      s10.mem (a.wsBase + off) = s9.mem (a.wsBase + off) := fun off hoff => by
    exact h10.2.2.2.1 _ (by rcases hc_w with h | h <;> omega)
  have hs10_x : ∀ i (hi : i < x.length), s10.mem (a.xBase + i) = x[i] := fun i hi =>
    (h10.2.2.2.1 _ (by rcases hx_c with h | h <;> omega)).trans (hs9_x i hi)
  have hs10_v : STBuildValid a s10.mem :=
    ⟨hn, hσ, fun i hi => by rw [hs10_x i (by omega)]; exact hx_chars i (by omega),
     hv.x_depth, hv.x_occ, hv.x_slink, hv.x_child, hv.x_ws, hv.depth_occ, hv.depth_slink,
     hv.depth_child, hv.depth_ws, hv.occ_slink, hv.occ_child, hv.occ_ws, hv.slink_child,
     hv.slink_ws, hv.child_ws⟩
  have hs10_sa : ∀ i (hi : i < sa.length), s10.mem (a.wsBase + a.n + 3 + i) = sa[i] :=
    fun i hi => by
      have hi' : i < a.n + 1 := by simpa [sa, memList_length] using hi
      have h := hs10_ws (a.n + 3 + i) (by omega)
      rw [show a.wsBase + (a.n + 3 + i) = a.wsBase + a.n + 3 + i by omega] at h
      exact h.trans (hs9_sa i hi)
  have hs10_w : ∀ k < a.n, s10.mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0 := fun k hk => by
    have h := hs10_ws (3 * a.n + 6 + k) (by omega)
    rw [show a.wsBase + (3 * a.n + 6 + k) = a.wsBase + 3 * a.n + 6 + k by omega] at h
    exact h.trans (hs9_w k hk)
  have hs10_par : ∀ k < a.n, s10.mem (a.wsBase + 7 * a.n + 6 + k) =
      s9.mem (a.wsBase + 7 * a.n + 6 + k) := fun k hk => by
    have h := hs10_ws (7 * a.n + 6 + k) (by omega)
    rwa [show a.wsBase + (7 * a.n + 6 + k) = a.wsBase + 7 * a.n + 6 + k by omega] at h
  have hs10_rep : ∀ k < a.n, s10.mem (a.wsBase + 8 * a.n + 6 + k) =
      s9.mem (a.wsBase + 8 * a.n + 6 + k) := fun k hk => by
    have h := hs10_ws (8 * a.n + 6 + k) (by omega)
    rwa [show a.wsBase + (8 * a.n + 6 + k) = a.wsBase + 8 * a.n + 6 + k by omega] at h
  have hrep10 : LCPTreeRepSpec (fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0)
      (fun k => s10.mem (a.wsBase + 4 * a.n + 6 + k))
      (fun k => s10.mem (a.wsBase + 5 * a.n + 6 + k))
      (fun k => s10.mem (a.wsBase + 7 * a.n + 6 + k))
      (fun k => s10.mem (a.wsBase + 8 * a.n + 6 + k)) x.length root := by
    refine lcpTreeRepSpec_congr hrep9 (fun _ _ => rfl)
      (fun k hk => by
        have h := hs10_ws (4 * a.n + 6 + k) (by omega)
        rw [show a.wsBase + (4 * a.n + 6 + k) = a.wsBase + 4 * a.n + 6 + k by omega] at h
        exact h.symm)
      (fun k hk => by
        have h := hs10_ws (5 * a.n + 6 + k) (by omega)
        rw [show a.wsBase + (5 * a.n + 6 + k) = a.wsBase + 5 * a.n + 6 + k by omega] at h
        exact h.symm)
      (fun k hk => (hs10_par k (by omega)).symm)
      (fun k hk => (hs10_rep k (by omega)).symm)
  have h11 := stLeafEdgesProg_spec (a := a) (root := root) (x := x) (sa := sa) (s := s10)
    hs10_v hx_len hs10_x p1.hsa hs10_sa hs10_w hrep10 h10.1
    (fun q hq hcan hne hpos => by
      rw [hs10_rep q (by omega)] at hcan
      have hp_lt := hrep9.hpar_lt q hq
      simp only [hs10_par q (by omega),
        hs10_rep (s9.mem (a.wsBase + 7 * a.n + 6 + q)) (by omega)] at hpos ⊢
      exact h10.2.1 q hq hcan hne hpos)
    (fun p hp hcan ch h1 h2 hlt => by
      rw [hs10_rep p (by omega)] at hcan
      obtain ⟨q, hq, hqcan, hqne, hqpar, hqval, hqch⟩ := h10.2.2.1 p hp hcan ch h1 h2 hlt
      have hp_lt := hrep9.hpar_lt q hq
      exact ⟨q, hq, by rw [hs10_rep q (by omega)]; exact hqcan, hqne,
        by rw [hs10_par q (by omega), hs10_rep _ (by omega)]; exact hqpar, hqval, hqch⟩)
  set s11 := (Memory.spec 0).clientState s10 (stLeafEdgesProg a)
  have ⟨hres1, hst1⟩ := stBuildPart1_res_state a s
  have hres_all : (Memory.spec 0).clientResult s (stBuildProg a) = root := by
    unfold stBuildProg; rw [clientResult_bind, hres1, clientResult_bind, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s (stBuildProg a) = s11 := by
    unfold stBuildProg; rw [clientState_bind, hres1, hst1, clientState_bind, clientState_pure]
    unfold stBuildPart2; dsimp only
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind]
  have hcost_all : memoryCost (stBuildProg a) s ≤ 600 * a.n + 15 * a.σ + a.n * a.σ + 450 := by
    unfold stBuildProg
    rw [memoryCost_bind', hres1, hst1, memoryCost_bind', memoryCost_pure]
    unfold stBuildPart2; dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind']
    have hc1 := p1.hcost1; have hc7 := h7.2.2.2; have hc8 := h8.2.2.2.2.2.2.2
    have hc9 := memoryCost_fillRange_le a.childBase (2 * a.n) (a.n * a.σ) s8
    have hc10 := h10.2.2.2.2.2; have hc11 := h11.2.2.2.2.2.2
    change memoryCost _ s6 ≤ _ at hc7
    change memoryCost _ s7 ≤ _ at hc8
    change memoryCost _ s9 ≤ _ at hc10
    change memoryCost _ s10 ≤ _ at hc11
    dsimp only [s6, s7, s8, s9, s10, root, rmq] at hc7 hc8 hc9 hc10 hc11
    omega
  have hs11_dep : ∀ u < 2 * a.n, s11.mem (a.depthBase + u) = s8.mem (a.depthBase + u) :=
    fun u hu => (h11.2.2.2.2.1 _ (by rcases hd_c with h | h <;> omega)).trans
      ((h10.2.2.2.1 _ (by rcases hd_c with h | h <;> omega)).trans
        (h9.2 _ (by rcases hd_c with h | h <;> omega)))
  have hs11_occ : ∀ u < 2 * a.n, s11.mem (a.occBase + u) = s8.mem (a.occBase + u) :=
    fun u hu => (h11.2.2.2.2.1 _ (by rcases ho_c with h | h <;> omega)).trans
      ((h10.2.2.2.1 _ (by rcases ho_c with h | h <;> omega)).trans
        (h9.2 _ (by rcases ho_c with h | h <;> omega)))
  have hs11_sl : ∀ u < a.n, s11.mem (a.slinkBase + u) = s8.mem (a.slinkBase + u) :=
    fun u hu => (h11.2.2.2.2.1 _ (by rcases hs_c with h | h <;> omega)).trans
      ((h10.2.2.2.1 _ (by rcases hs_c with h | h <;> omega)).trans
        (h9.2 _ (by rcases hs_c with h | h <;> omega)))
  dsimp only
  rw [hres_all, hst_all]
  refine ⟨p1.hroot_lt, ⟨fun u => u < x.length ∧ s10.mem (a.wsBase + 8 * a.n + 6 + u) = u, ?_⟩,
    fun addr ha1 ha2 ha3 ha4 ha5 => ?_, ?_, hcost_all⟩
  · refine suffixTreeValid_of_lcpTree (by omega) hσ hx_chars p1.hsa hrep10
      (fun u hu => by rw [hs11_dep u (by omega)]; exact h8.1 u (by omega))
      (fun r hr => by
        rw [hs11_dep (x.length + r) (by omega),
          show a.depthBase + (x.length + r) = a.depthBase + x.length + r by omega]
        exact h8.2.1 r hr)
      (fun u hu => by rw [hs11_occ u (by omega)]; exact h8.2.2.1 u hu)
      (fun r hr => by
        rw [hs11_occ (x.length + r) (by omega),
          show a.occBase + (x.length + r) = a.occBase + x.length + r by omega]
        exact h8.2.2.2.1 r hr)
      (fun p hp _ => by
        rw [hs11_sl p (by omega)]
        obtain ⟨h0, hpos⟩ := h8.2.2.2.2.1 p hp
        refine ⟨h0, fun hwpos => ?_⟩
        obtain ⟨k, hk, hval, hwk, hrng⟩ := hpos hwpos
        have hrep_k : s10.mem (a.wsBase + 8 * a.n + 6 + k) =
            s7.mem (a.wsBase + 8 * a.n + 6 + k) := by
          rw [hs10_rep k (by omega)]
          have h := hs9_ws (8 * a.n + 6 + k) (by omega)
          rwa [show a.wsBase + (8 * a.n + 6 + k) = a.wsBase + 8 * a.n + 6 + k by omega] at h
        exact ⟨k, hk, hval.trans hrep_k.symm, hwk, hrng⟩)
      (fun p hp ch h1 h2 => by
        have hmul : (p + 1) * a.σ ≤ a.n * a.σ := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have := h11.1 (p * a.σ + (ch - 1)) (by omega); omega)
      (fun q hq hcan hne hpos => h11.2.1 q hq hcan hne hpos)
      (fun r hr hpos => h11.2.2.1 r hr hpos)
      (fun p hp hcan ch h1 h2 hlt => h11.2.2.2.1 p hp hcan ch h1 h2 hlt)
  · exact (h11.2.2.2.2.1 addr ha4).trans
      ((h10.2.2.2.1 addr ha4).trans
        ((h9.2 addr ha4).trans
          ((h8.2.2.2.2.2.1 addr ha1 ha2 ha3).trans
            ((h7.2.1 addr (by omega)).trans (p1.hs6_pres addr (by omega))))))
  · exact h11.2.2.2.2.2.1.trans (h10.2.2.2.2.1.trans (hfr9.trans
      (h8.2.2.2.2.2.2.1.trans (h7.2.2.1.trans p1.hfr6))))

/-! ## Word-RAM Realization and Admissibility -/

private theorem stBuildPart1_realizes :
    Realizes .exact stBuildPart1 (WordEncoding.encode (α := STBuildArgs))
      (WordEncoding.encode (α := ℕ × RMQMeta))
      (fun w a s =>
        STBuildValid a s.mem ∧
        Fits w (a.xBase + a.n) ∧ Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun a _ => 11 * a.n + 9) := by
  unfold stBuildPart1
  realize [copyRange_realizes, dc3Prog_realizes, kasaiProg_realizes,
    rmqBuildProg_realizes, lcpTreeProg_realizes]
  all_goals
    obtain ⟨hv, hfx, hfws⟩ := h
    have hst_ws : stBuildWsSize d.n d.σ = 55 * d.n + d.σ + 45 := rfl
    have hdc3_ws : dc3WsSize (d.n + 1) (d.σ + 2) = 15 * (d.n + 1) + (d.σ + 2) + 4 := rfl
    have hn := hv.hn; have hσ := hv.hσ
    have p1 := buildSTPart1 hv
    first
      | exact hfx
      | exact hfws.of_le (by omega)
      | exact p1.hdc3_v
      | exact p1.hk_d
      | exact p1.hlt_v
      | exact hn
      | exact Or.inl (by omega)
      | exact ⟨memList s.mem d.xBase d.n ++ [d.σ + 1],
          memList (stS3 d s).mem (d.wsBase + d.n + 3) (d.n + 1),
          by simp [memList_length], p1.hsa, p1.hs3_T, p1.hs3_sa⟩
      | omega

private theorem stBuildPart2_realizes :
    Realizes .exact stBuildPart2 (WordEncoding.encode (α := (STBuildArgs × ℕ) × RMQMeta))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1.1; let root := p.1.2; let rmq := p.2
        ∃ s0 : Memory.State, STBuildValid a s0.mem ∧
          s = stS6 a s0 ∧ root = stRoot a s0 ∧ rmq = stRmq a s0 ∧
          Fits w (a.xBase + a.n) ∧ Fits w (a.depthBase + 2 * a.n) ∧
          Fits w (a.occBase + 2 * a.n) ∧ Fits w (a.slinkBase + a.n) ∧
          Fits w (a.childBase + a.n * a.σ) ∧ Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stBuildPart2
  realize [stParRepProg_realizes, stNodeSlinkProg_realizes, fillRange_realizes,
    stIntEdgesProg_realizes, stLeafEdgesProg_realizes]
  all_goals
    obtain ⟨s0, hv, hs_eq, hroot_eq, hrmq_eq, hfx, hfd, hfo, hfs, hfc, hfws⟩ := h
    have hst_ws : stBuildWsSize d.1.1.n d.1.1.σ = 55 * d.1.1.n + d.1.1.σ + 45 := rfl
    try rw [hs_eq]
    try rw [hroot_eq]
    try rw [hrmq_eq]
    have p1 := buildSTPart1 hv
    have hn := hv.hn; have hσ := hv.hσ
    have hx_d := hv.x_depth; have hx_o := hv.x_occ; have hx_s := hv.x_slink
    have hx_c := hv.x_child; have hx_w := hv.x_ws
    have hd_w := hv.depth_ws; have ho_w := hv.occ_ws; have hs_w := hv.slink_ws
    have hc_w := hv.child_ws
    try first
      | exact p1.hroot_lt
      | exact p1.hpop_lt
      | exact fun u hu => (p1.hleft u hu).1
      | exact fun u hu => by
          obtain ⟨p, hp, hpu⟩ := p1.hpop_surj u hu
          have := (p1.hright p hp).1; rwa [hpu] at this
      | exact p1.hrmq_arr
      | exact p1.hrmq_n
      | exact p1.hrmq_lo.1
      | exact p1.hrmq_lo.2.1
      | exact p1.hrmq_lo.2.2.1
      | exact p1.hrmq_lo.2.2.2.1
      | exact p1.hrmq_lo.2.2.2.2
      | exact p1.hrmq_hi.1
      | exact p1.hrmq_hi.2.1
      | exact p1.hrmq_hi.2.2.1
      | exact p1.hrmq_hi.2.2.2.1
      | exact p1.hrmq_hi.2.2.2.2
      | exact hv.depth_ws
      | exact hv.occ_ws
      | exact hv.slink_ws
      | exact hv.x_child
      | exact hv.child_ws
      | exact hfx
      | exact hfd
      | exact hfo
      | exact hfs
      | exact hfc
      | exact hfc.of_le (by omega)
      | exact hfws
      | exact hfws.of_le (by omega)
      | omega
  all_goals
    set x := memList s0.mem d.1.1.xBase d.1.1.n
    set sa := memList (stS3 d.1.1 s0).mem (d.1.1.wsBase + d.1.1.n + 3) (d.1.1.n + 1)
    have hx_len : x.length = d.1.1.n := memList_length s0.mem d.1.1.xBase d.1.1.n
    have hx_chars : ∀ i (hi : i < x.length), 1 ≤ x[i] ∧ x[i] ≤ d.1.1.σ := fun i hi => by
      simp only [x, memList_getElem]; exact hv.hchars i (by omega)
    have hchars_le : ∀ i (hi : i < x.length), x[i] ≤ d.1.1.σ := fun i hi => (hx_chars i hi).2
    have h7 := stParRepProg_spec (a := d.1.1) (root := stRoot d.1.1 s0) (s := stS6 d.1.1 s0) hn
      p1.hroot_lt p1.hroot_L p1.hroot_R p1.hpop_lt p1.hpop_inj p1.hpop_surj p1.hleft p1.hright
    set s7 := (Memory.spec 0).clientState (stS6 d.1.1 s0) (stParRepProg (d.1.1, stRoot d.1.1 s0))
    have hs7_pres_ws : ∀ addr, (addr < d.1.1.wsBase + 7 * d.1.1.n + 6 ∨
        d.1.1.wsBase + 9 * d.1.1.n + 6 ≤ addr) → s7.mem addr = (stS6 d.1.1 s0).mem addr := h7.2.1
    have hs7_sa : ∀ i (hi : i < sa.length), s7.mem (d.1.1.wsBase + d.1.1.n + 3 + i) = sa[i] :=
      fun i hi => by
        have hi' : i < d.1.1.n + 1 := by simpa [sa, memList_length] using hi
        exact (hs7_pres_ws _ (by omega)).trans (p1.hs6_sa i hi')
    have hs7_rk : ∀ i (hi : i < sa.length), s7.mem (d.1.1.wsBase + 2 * d.1.1.n + 4 + sa[i]) = i :=
      fun i hi => by
        have hi' : i < d.1.1.n + 1 := by simpa [sa, memList_length] using hi
        have hlt : sa[i] < d.1.1.n + 1 := by
          have := p1.hsa.getElem_lt hi
          rw [List.length_append, List.length_singleton, hx_len] at this; omega
        exact (hs7_pres_ws _ (by omega)).trans (p1.hs6_rk i hi')
    have hs7_w : ∀ k < d.1.1.n, s7.mem (d.1.1.wsBase + 3 * d.1.1.n + 6 + k) =
        (lcpArray (x ++ [d.1.1.σ + 1]) sa)[k + 1]?.getD 0 := fun k hk =>
      (hs7_pres_ws _ (by omega)).trans (p1.hs6_w k hk)
    have hp1_hsa : IsSuffixArray (x ++ [d.1.1.σ + 1]) sa := p1.hsa
    have ⟨hsa_last, hsa_lt⟩ := st_sa_last hchars_le hp1_hsa
    have hrmq_v7 : RMQValid (stRmq d.1.1 s0) s7.mem := rmqValid_of_mem_eq p1.hrmq_v6
      (fun j hj => hs7_pres_ws _ (by rw [p1.hrmq_arr]; have := p1.hrmq_n; omega))
      (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.1; omega))
      (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.2.1; omega))
      (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.2.2.1; omega))
      (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.2.2.2.1; omega))
      (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.2.2.2.2; omega))
    try first
      | exact hrmq_v7
      | (intro u hu; rw [hs7_sa u (by simp [sa, memList_length]; omega)]
         have := hsa_lt u (by omega); omega)
      | (intro u hu hwpos
         have hwu := hs7_w u hu; rw [hwu] at hwpos
         have hsa_len : sa.length = d.1.1.n + 1 := memList_length _ _ _
         have hT_len : (x ++ [d.1.1.σ + 1]).length = d.1.1.n + 1 := by
           rw [List.length_append, List.length_singleton, hx_len]
         have hu1 : u + 1 < d.1.1.n := by
           by_contra hge
           have heq : u = x.length - 1 := by omega
           have h0 := st_lcp_last_zero (by omega) hchars_le hp1_hsa
           rw [heq, List.getElem?_eq_getElem (by
             rw [length_lcpArray, hp1_hsa.length_eq, hT_len]; omega), Option.getD_some] at hwpos
           have hidx : x.length - 1 + 1 = x.length := by omega
           simp only [hidx] at hwpos; omega
         have hs1 : sa[u]'(by omega) < d.1.1.n := by
           have := hsa_lt u (by omega); omega
         have hs2 : sa[u + 1]'(by omega) < d.1.1.n := by
           have := hsa_lt (u + 1) (by omega); omega
         obtain ⟨r₁, hr₁, hsr₁⟩ := hp1_hsa.exists_getElem_eq
           (i := sa[u]'(by omega) + 1) (by omega)
         obtain ⟨r₂, hr₂, hsr₂⟩ := hp1_hsa.exists_getElem_eq
           (i := sa[u + 1]'(by omega) + 1) (by omega)
         have hne_sa : sa[u]'(by omega) ≠ sa[u + 1]'(by omega) := fun heq => by
           have := (hp1_hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq; omega
         rw [hs7_sa u (by omega), hs7_sa (u + 1) (by omega),
           ← hsr₁, ← hsr₂, hs7_rk r₁ hr₁, hs7_rk r₂ hr₂]
         exact ⟨hu1, by omega, by omega, fun heq => by subst heq; omega⟩)
  all_goals
    have hs7_x : ∀ i (hi : i < x.length), s7.mem (d.1.1.xBase + i) = x[i] := fun i hi => by
      rw [hs7_pres_ws _ (by rcases hx_w with h | h <;> omega),
        p1.hs6_pres _ (by rcases hx_w with h | h <;> omega)]
      simp only [x, memList_getElem]
    have hs7_v : STBuildValid d.1.1 s7.mem :=
      ⟨hn, hσ, fun i hi => by rw [hs7_x i (by omega)]; exact hx_chars i (by omega),
       hv.x_depth, hv.x_occ, hv.x_slink, hv.x_child, hv.x_ws, hv.depth_occ, hv.depth_slink,
       hv.depth_child, hv.depth_ws, hv.occ_slink, hv.occ_child, hv.occ_ws, hv.slink_child,
       hv.slink_ws, hv.child_ws⟩
    have h8 := stNodeSlinkProg_spec (a := d.1.1) (root := stRoot d.1.1 s0)
      (rmq := stRmq d.1.1 s0) (x := x) (sa := sa) (s := s7)
      hs7_v hx_len hs7_x p1.hsa hs7_sa hs7_rk hs7_w p1.hrmq_arr p1.hrmq_n p1.hrmq_lo p1.hrmq_hi
      hrmq_v7
    set s8 := (Memory.spec 0).clientState s7
      (stNodeSlinkProg ((d.1.1, stRoot d.1.1 s0), stRmq d.1.1 s0))
    have hs8_ws : ∀ off < stBuildWsSize d.1.1.n d.1.1.σ,
        s8.mem (d.1.1.wsBase + off) = s7.mem (d.1.1.wsBase + off) := fun off hoff => by
      exact h8.2.2.2.2.2.1 _ (by rcases hd_w with h | h <;> omega)
        (by rcases ho_w with h | h <;> omega) (by rcases hs_w with h | h <;> omega)
    have h9 := fillRange_spec d.1.1.childBase (2 * d.1.1.n) (d.1.1.n * d.1.1.σ) s8
    set s9 := (Memory.spec 0).clientState s8
      (fillRange ((d.1.1.childBase, 2 * d.1.1.n), d.1.1.n * d.1.1.σ))
    have hs9_ws : ∀ off < stBuildWsSize d.1.1.n d.1.1.σ,
        s9.mem (d.1.1.wsBase + off) = s7.mem (d.1.1.wsBase + off) := fun off hoff => by
      exact (h9.2 _ (by rcases hc_w with h | h <;> omega)).trans (hs8_ws off hoff)
    have hs9_x : ∀ i (hi : i < x.length), s9.mem (d.1.1.xBase + i) = x[i] := fun i hi =>
      (h9.2 _ (by rcases hx_c with h | h <;> omega)).trans
        ((h8.2.2.2.2.2.1 _ (by rcases hx_d with h | h <;> omega)
          (by rcases hx_o with h | h <;> omega) (by rcases hx_s with h | h <;> omega)).trans
          (hs7_x i hi))
    have hs9_par : ∀ q < d.1.1.n, s9.mem (d.1.1.wsBase + 7 * d.1.1.n + 6 + q) < d.1.1.n :=
      fun q hq => by
        have h := hs9_ws (7 * d.1.1.n + 6 + q) (by omega)
        rw [show d.1.1.wsBase + (7 * d.1.1.n + 6 + q) =
          d.1.1.wsBase + 7 * d.1.1.n + 6 + q by omega] at h
        rw [h]; exact h7.1.hpar_lt q hq
    have hs9_rep : ∀ q < d.1.1.n, s9.mem (d.1.1.wsBase + 8 * d.1.1.n + 6 + q) < d.1.1.n :=
      fun q hq => by
        have h := hs9_ws (8 * d.1.1.n + 6 + q) (by omega)
        rw [show d.1.1.wsBase + (8 * d.1.1.n + 6 + q) =
          d.1.1.wsBase + 8 * d.1.1.n + 6 + q by omega] at h
        rw [h]; exact h7.1.hrep_lt q hq
    have hs9_sa : ∀ q < d.1.1.n, s9.mem (d.1.1.wsBase + d.1.1.n + 3 + q) ≤ d.1.1.n :=
      fun q hq => by
        have h := hs9_ws (d.1.1.n + 3 + q) (by omega)
        rw [show d.1.1.wsBase + (d.1.1.n + 3 + q) = d.1.1.wsBase + d.1.1.n + 3 + q by omega] at h
        rw [h, hs7_sa q (by simp [sa, memList_length]; omega)]
        have := hsa_lt q (by omega); omega
    have hs9_w : ∀ q < d.1.1.n, s9.mem (d.1.1.wsBase + 3 * d.1.1.n + 6 + q) ≤ d.1.1.n :=
      fun q hq => by
        have h := hs9_ws (3 * d.1.1.n + 6 + q) (by omega)
        rw [show d.1.1.wsBase + (3 * d.1.1.n + 6 + q) =
          d.1.1.wsBase + 3 * d.1.1.n + 6 + q by omega] at h
        rw [h, hs7_w q hq]
        have := st_sa_add_w_le hchars_le hp1_hsa (k := q) (by omega)
        dsimp only at this; omega
    try first
      | exact hs9_par
      | exact hs9_rep
      | exact hs9_sa
      | exact hs9_w
      | exact fun i hi => by
          dsimp only [s7, s8, s9] at hs9_x; rw [hs9_x i (by omega)]; exact hx_chars i (by omega)
  all_goals
    have hs9_v : STBuildValid d.1.1 s9.mem :=
      ⟨hn, hσ, fun i hi => by rw [hs9_x i (by omega)]; exact hx_chars i (by omega),
       hv.x_depth, hv.x_occ, hv.x_slink, hv.x_child, hv.x_ws, hv.depth_occ, hv.depth_slink,
       hv.depth_child, hv.depth_ws, hv.occ_slink, hv.occ_child, hv.occ_ws, hv.slink_child,
       hv.slink_ws, hv.child_ws⟩
    have hs9_sa' : ∀ i (hi : i < sa.length), s9.mem (d.1.1.wsBase + d.1.1.n + 3 + i) = sa[i] :=
      fun i hi => by
        have hi' : i < d.1.1.n + 1 := by simpa [sa, memList_length] using hi
        have h := hs9_ws (d.1.1.n + 3 + i) (by omega)
        rw [show d.1.1.wsBase + (d.1.1.n + 3 + i) = d.1.1.wsBase + d.1.1.n + 3 + i by omega] at h
        exact h.trans (hs7_sa i hi)
    have hs9_w' : ∀ k < d.1.1.n, s9.mem (d.1.1.wsBase + 3 * d.1.1.n + 6 + k) =
        (lcpArray (x ++ [d.1.1.σ + 1]) sa)[k + 1]?.getD 0 := fun k hk => by
      have h := hs9_ws (3 * d.1.1.n + 6 + k) (by omega)
      rw [show d.1.1.wsBase + (3 * d.1.1.n + 6 + k) =
        d.1.1.wsBase + 3 * d.1.1.n + 6 + k by omega] at h
      exact h.trans (hs7_w k hk)
    have hrep9 : LCPTreeRepSpec (fun k => (lcpArray (x ++ [d.1.1.σ + 1]) sa)[k + 1]?.getD 0)
        (fun k => s9.mem (d.1.1.wsBase + 4 * d.1.1.n + 6 + k))
        (fun k => s9.mem (d.1.1.wsBase + 5 * d.1.1.n + 6 + k))
        (fun k => s9.mem (d.1.1.wsBase + 7 * d.1.1.n + 6 + k))
        (fun k => s9.mem (d.1.1.wsBase + 8 * d.1.1.n + 6 + k)) x.length (stRoot d.1.1 s0) := by
      rw [hx_len]
      refine lcpTreeRepSpec_congr h7.1 (fun k hk => p1.hs6_w k hk)
        (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
      · have h := hs9_ws (4 * d.1.1.n + 6 + k) (by omega)
        rw [show d.1.1.wsBase + (4 * d.1.1.n + 6 + k) =
          d.1.1.wsBase + 4 * d.1.1.n + 6 + k by omega] at h
        exact (hs7_pres_ws _ (by omega)).symm.trans h.symm
      · have h := hs9_ws (5 * d.1.1.n + 6 + k) (by omega)
        rw [show d.1.1.wsBase + (5 * d.1.1.n + 6 + k) =
          d.1.1.wsBase + 5 * d.1.1.n + 6 + k by omega] at h
        exact (hs7_pres_ws _ (by omega)).symm.trans h.symm
      · have h := hs9_ws (7 * d.1.1.n + 6 + k) (by omega)
        rw [show d.1.1.wsBase + (7 * d.1.1.n + 6 + k) =
          d.1.1.wsBase + 7 * d.1.1.n + 6 + k by omega] at h
        exact h.symm
      · have h := hs9_ws (8 * d.1.1.n + 6 + k) (by omega)
        rw [show d.1.1.wsBase + (8 * d.1.1.n + 6 + k) =
          d.1.1.wsBase + 8 * d.1.1.n + 6 + k by omega] at h
        exact h.symm
    have h10 := stIntEdgesProg_spec (a := d.1.1) (root := stRoot d.1.1 s0) (x := x) (sa := sa)
      (s := s9) hs9_v hx_len hs9_x p1.hsa hs9_sa' hs9_w' hrep9 h9.1
    have hs10_pres := h10.2.2.2.1
    dsimp only [s7, s8, s9] at hs10_pres hs9_rep hs9_w hs9_sa hs9_x
    first
      | exact fun k hk => by
          rw [hs10_pres _ (by rcases hc_w with h | h <;> omega)]; exact hs9_rep k hk
      | exact fun k hk => by
          rw [hs10_pres _ (by rcases hc_w with h | h <;> omega)]; exact hs9_w k hk
      | exact fun r hr => by
          rw [hs10_pres _ (by rcases hc_w with h | h <;> omega)]; exact hs9_sa r hr
      | exact fun i hi => by
          rw [hs10_pres _ (by rcases hx_c with h | h <;> omega), hs9_x i (by omega)]
          exact hx_chars i (by omega)

/-- Exact Word-RAM realization of `stBuildProg` with linear local control work `11 * a.n + 9`. -/
theorem stBuildProg_realizes :
    Realizes .exact stBuildProg (WordEncoding.encode (α := STBuildArgs))
      (WordEncoding.encode (α := ℕ))
      (fun w a s =>
        STBuildValid a s.mem ∧
        Fits w (a.xBase + a.n) ∧ Fits w (a.depthBase + 2 * a.n) ∧
        Fits w (a.occBase + 2 * a.n) ∧ Fits w (a.slinkBase + a.n) ∧
        Fits w (a.childBase + a.n * a.σ) ∧ Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun a _ => 11 * a.n + 9) := by
  unfold stBuildProg
  realize [stBuildPart1_realizes, stBuildPart2_realizes]
  all_goals
    obtain ⟨hv, hfx, hfd, hfo, hfs, hfc, hfws⟩ := h
    have ⟨hres1, hst1⟩ := stBuildPart1_res_state d s
    first
      | exact hv
      | exact hfx
      | exact hfws
      | exact ⟨s, hv, hst1, congrArg Prod.fst hres1, congrArg Prod.snd hres1,
          hfx, hfd, hfo, hfs, hfc, hfws⟩

/-- Admissibility of `stBuildProg`. -/
theorem validHistory_stBuildProg {w : ℕ} {a : STBuildArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : STBuildValid a s.mem)
    (hfx : a.xBase + a.n ≤ s.frontier) (hfd : a.depthBase + 2 * a.n ≤ s.frontier)
    (hfo : a.occBase + 2 * a.n ≤ s.frontier) (hfs : a.slinkBase + a.n ≤ s.frontier)
    (hfc : a.childBase + a.n * a.σ ≤ s.frontier)
    (hfws : a.wsBase + stBuildWsSize a.n a.σ ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (stBuildProg a)) := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  have hdc3_ws : dc3WsSize (a.n + 1) (a.σ + 2) = 15 * (a.n + 1) + (a.σ + 2) + 4 := rfl
  have p1 := buildSTPart1 hv
  have hn := hv.hn; have hσ := hv.hσ
  have hx_d := hv.x_depth; have hx_o := hv.x_occ; have hx_s := hv.x_slink
  have hx_c := hv.x_child; have hx_w := hv.x_ws
  have hd_w := hv.depth_ws; have ho_w := hv.occ_ws; have hs_w := hv.slink_ws
  have hc_w := hv.child_ws
  have hfws_raw : a.wsBase + (55 * a.n + a.σ + 45) ≤ s.frontier := by
    exact hfws
  set x := memList s.mem a.xBase a.n
  set sa := memList (stS3 a s).mem (a.wsBase + a.n + 3) (a.n + 1)
  have hx_len : x.length = a.n := memList_length s.mem a.xBase a.n
  have hx_chars : ∀ i (hi : i < x.length), 1 ≤ x[i] ∧ x[i] ≤ a.σ := fun i hi => by
    simp only [x, memList_getElem]; exact hv.hchars i (by omega)
  have hchars_le : ∀ i (hi : i < x.length), x[i] ≤ a.σ := fun i hi => (hx_chars i hi).2
  have hv_p1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (stBuildPart1 a)) := by
    unfold stBuildPart1
    have hv1 := validHistory_copyRange (dst := a.wsBase) hwf hfx (by omega)
    refine validHistory_bind_step hv1 ?_
    rw [clientState_width]
    have hwf1 : Memory.WellFormed w (stS1 a s) := by
      have h := wellFormed_clientState hwf hv1; rwa [clientState_width] at h
    have hv2 : (Memory.spec w).ValidHistory (stS1 a s)
        ((Memory.spec w).clientHistory (stS1 a s) (Memory.write (a.wsBase + a.n) (a.σ + 1))) :=
      validHistory_write (by rw [p1.hfr1]; omega) (hwf.frontier_fits.of_le (by omega))
    refine validHistory_bind_step hv2 ?_
    rw [clientState_width]
    have hwf2 : Memory.WellFormed w (stS2 a s) := by
      have h := wellFormed_clientState hwf1 hv2; rwa [clientState_width] at h
    have hv3 := validHistory_dc3Prog hwf2 p1.hdc3_v (by dsimp only; rw [p1.hfr2]; omega)
      (by dsimp only; rw [p1.hfr2]; omega) (by dsimp only; rw [p1.hfr2]; omega)
    refine validHistory_bind_step hv3 ?_
    rw [clientState_width]
    have hwf3 : Memory.WellFormed w (stS3 a s) := by
      have h := wellFormed_clientState hwf2 hv3; rwa [clientState_width] at h
    have hv4 := validHistory_kasaiProg hwf3 p1.hk_d (by simp [memList_length]) p1.hsa
      (fun r hr => p1.hs3_sa r hr) (by dsimp only; rw [p1.hfr3]; omega)
      (by dsimp only; rw [p1.hfr3]; omega) (by dsimp only; rw [p1.hfr3]; omega)
      (by dsimp only; rw [p1.hfr3]; omega)
    refine validHistory_bind_step hv4 ?_
    rw [clientState_width]
    have hwf4 : Memory.WellFormed w (stS4 a s) := by
      have h := wellFormed_clientState hwf3 hv4; rwa [clientState_width] at h
    have hv5 := validHistory_rmqBuildProg (arrBase := a.wsBase + 3 * a.n + 6)
      (rmqBase := a.wsBase + 9 * a.n + 6) hwf4 hn (Or.inl (by omega))
      (by rw [p1.hfr4]; omega) (by rw [p1.hfr4]; omega)
    refine validHistory_bind_step hv5 ?_
    rw [clientState_width]
    have hwf5 : Memory.WellFormed w (stS5 a s) := by
      have h := wellFormed_clientState hwf4 hv5; rwa [clientState_width] at h
    have hv6 := validHistory_lcpTreeProg hwf5 p1.hlt_v (by dsimp only; rw [p1.hfr5]; omega)
      (by dsimp only; rw [p1.hfr5]; omega) (by dsimp only; rw [p1.hfr5]; omega)
      (by dsimp only; rw [p1.hfr5]; omega) (by dsimp only; rw [p1.hfr5]; omega)
    exact validHistory_bind_step hv6 (validHistory_pure _ _ _)
  unfold stBuildProg
  refine validHistory_bind_step hv_p1 ?_
  rw [clientResult_width, clientState_width]
  have ⟨hres1, hst1⟩ := stBuildPart1_res_state a s
  have hwf6 : Memory.WellFormed w (stS6 a s) := by
    have h := wellFormed_clientState hwf hv_p1; rwa [clientState_width, hst1] at h
  rw [hres1, hst1]
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  unfold stBuildPart2; dsimp only
  have hv7 := validHistory_stParRepProg hwf6 p1.hroot_lt p1.hpop_lt (by rw [p1.hfr6]; exact hfws)
  refine validHistory_bind_step hv7 ?_
  rw [clientState_width]
  set s7 := (Memory.spec 0).clientState (stS6 a s) (stParRepProg (a, stRoot a s))
  have hwf7 : Memory.WellFormed w s7 := by
    have h := wellFormed_clientState hwf6 hv7; rwa [clientState_width] at h
  have h7 := stParRepProg_spec (a := a) (root := stRoot a s) (s := stS6 a s) hn
    p1.hroot_lt p1.hroot_L p1.hroot_R p1.hpop_lt p1.hpop_inj p1.hpop_surj p1.hleft p1.hright
  have hfr7 : s7.frontier = s.frontier := h7.2.2.1.trans p1.hfr6
  have hs7_pres_ws : ∀ addr, (addr < a.wsBase + 7 * a.n + 6 ∨ a.wsBase + 9 * a.n + 6 ≤ addr) →
      s7.mem addr = (stS6 a s).mem addr := h7.2.1
  have hs7_sa : ∀ i (hi : i < sa.length), s7.mem (a.wsBase + a.n + 3 + i) = sa[i] := fun i hi => by
    have hi' : i < a.n + 1 := by simpa [sa, memList_length] using hi
    exact (hs7_pres_ws _ (by omega)).trans (p1.hs6_sa i hi')
  have hs7_rk : ∀ i (hi : i < sa.length), s7.mem (a.wsBase + 2 * a.n + 4 + sa[i]) = i :=
    fun i hi => by
      have hi' : i < a.n + 1 := by simpa [sa, memList_length] using hi
      have hlt : sa[i] < a.n + 1 := by
        have := p1.hsa.getElem_lt hi
        rw [List.length_append, List.length_singleton, hx_len] at this; omega
      exact (hs7_pres_ws _ (by omega)).trans (p1.hs6_rk i hi')
  have hs7_w : ∀ k < a.n, s7.mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0 := fun k hk =>
    (hs7_pres_ws _ (by omega)).trans (p1.hs6_w k hk)
  have hp1_hsa : IsSuffixArray (x ++ [a.σ + 1]) sa := p1.hsa
  have ⟨hsa_last, hsa_lt⟩ := st_sa_last hchars_le hp1_hsa
  have hrmq_v7 : RMQValid (stRmq a s) s7.mem := rmqValid_of_mem_eq p1.hrmq_v6
    (fun j hj => hs7_pres_ws _ (by rw [p1.hrmq_arr]; have := p1.hrmq_n; omega))
    (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.1; omega))
    (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.2.1; omega))
    (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.2.2.1; omega))
    (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.2.2.2.1; omega))
    (fun j hj => hs7_pres_ws _ (by have := p1.hrmq_lo.2.2.2.2; omega))
  have hv8 := validHistory_stNodeSlinkProg hwf7 p1.hroot_lt
    (fun u hu => by
      rw [hs7_sa u (by simp [sa, memList_length]; omega)]
      have := hsa_lt u (by omega); omega)
    (fun u hu hwpos => by
      have hwu := hs7_w u hu; rw [hwu] at hwpos
      have hsa_len : sa.length = a.n + 1 := memList_length _ _ _
      have hT_len : (x ++ [a.σ + 1]).length = a.n + 1 := by
        rw [List.length_append, List.length_singleton, hx_len]
      have hu1 : u + 1 < a.n := by
        by_contra hge
        have heq : u = x.length - 1 := by omega
        have h0 := st_lcp_last_zero (by omega) hchars_le hp1_hsa
        rw [heq, List.getElem?_eq_getElem (by
          rw [length_lcpArray, hp1_hsa.length_eq, hT_len]; omega), Option.getD_some] at hwpos
        have hidx : x.length - 1 + 1 = x.length := by omega
        simp only [hidx] at hwpos; omega
      have hs1 : sa[u]'(by omega) < a.n := by
        have := hsa_lt u (by omega); omega
      have hs2 : sa[u + 1]'(by omega) < a.n := by
        have := hsa_lt (u + 1) (by omega); omega
      obtain ⟨r₁, hr₁, hsr₁⟩ := hp1_hsa.exists_getElem_eq
        (i := sa[u]'(by omega) + 1) (by omega)
      obtain ⟨r₂, hr₂, hsr₂⟩ := hp1_hsa.exists_getElem_eq
        (i := sa[u + 1]'(by omega) + 1) (by omega)
      have hne_sa : sa[u]'(by omega) ≠ sa[u + 1]'(by omega) := fun heq => by
        have := (hp1_hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq; omega
      rw [hs7_sa u (by omega), hs7_sa (u + 1) (by omega),
        ← hsr₁, ← hsr₂, hs7_rk r₁ hr₁, hs7_rk r₂ hr₂]
      exact ⟨hu1, by omega, by omega, fun heq => by subst heq; omega⟩)
    hrmq_v7 p1.hrmq_arr p1.hrmq_n p1.hrmq_lo p1.hrmq_hi hv.depth_ws hv.occ_ws hv.slink_ws
    (by rw [hfr7]; exact hfd) (by rw [hfr7]; exact hfo) (by rw [hfr7]; exact hfs)
    (by rw [hfr7]; exact hfws)
  refine validHistory_bind_step hv8 ?_
  rw [clientState_width]
  set s8 := (Memory.spec 0).clientState s7 (stNodeSlinkProg ((a, stRoot a s), stRmq a s))
  have hwf8 : Memory.WellFormed w s8 := by
    have h := wellFormed_clientState hwf7 hv8; rwa [clientState_width] at h
  have hs7_x : ∀ i (hi : i < x.length), s7.mem (a.xBase + i) = x[i] := fun i hi => by
    rw [hs7_pres_ws _ (by rcases hx_w with h | h <;> omega),
      p1.hs6_pres _ (by rcases hx_w with h | h <;> omega)]
    simp only [x, memList_getElem]
  have hs7_v : STBuildValid a s7.mem :=
    ⟨hn, hσ, fun i hi => by rw [hs7_x i (by omega)]; exact hx_chars i (by omega),
     hv.x_depth, hv.x_occ, hv.x_slink, hv.x_child, hv.x_ws, hv.depth_occ, hv.depth_slink,
     hv.depth_child, hv.depth_ws, hv.occ_slink, hv.occ_child, hv.occ_ws, hv.slink_child,
     hv.slink_ws, hv.child_ws⟩
  have h8 := stNodeSlinkProg_spec (a := a) (root := stRoot a s) (rmq := stRmq a s)
    (x := x) (sa := sa) (s := s7) hs7_v hx_len hs7_x p1.hsa hs7_sa hs7_rk hs7_w p1.hrmq_arr
    p1.hrmq_n p1.hrmq_lo p1.hrmq_hi hrmq_v7
  have hfr8 : s8.frontier = s.frontier := h8.2.2.2.2.2.2.1.trans hfr7
  have hv9 := validHistory_fillRange (base := a.childBase) (val := 2 * a.n) (len := a.n * a.σ)
    hwf8 (by rw [hfr8]; exact hfc) (hwf.frontier_fits.of_le (by omega))
  refine validHistory_bind_step hv9 ?_
  rw [clientState_width]
  set s9 := (Memory.spec 0).clientState s8 (fillRange ((a.childBase, 2 * a.n), a.n * a.σ))
  have hwf9 : Memory.WellFormed w s9 := by
    have h := wellFormed_clientState hwf8 hv9; rwa [clientState_width] at h
  have h9 := fillRange_spec a.childBase (2 * a.n) (a.n * a.σ) s8
  have hfr9 : s9.frontier = s.frontier := (frontier_fillRange _ _ _ s8).trans hfr8
  have hs9_ws : ∀ off < stBuildWsSize a.n a.σ, s9.mem (a.wsBase + off) = s7.mem (a.wsBase + off) :=
    fun off hoff => by
      exact (h9.2 _ (by rcases hc_w with h | h <;> omega)).trans
        (h8.2.2.2.2.2.1 _ (by rcases hd_w with h | h <;> omega)
          (by rcases ho_w with h | h <;> omega) (by rcases hs_w with h | h <;> omega))
  have hs9_x : ∀ i (hi : i < x.length), s9.mem (a.xBase + i) = x[i] := fun i hi =>
    (h9.2 _ (by rcases hx_c with h | h <;> omega)).trans
      ((h8.2.2.2.2.2.1 _ (by rcases hx_d with h | h <;> omega)
        (by rcases hx_o with h | h <;> omega) (by rcases hx_s with h | h <;> omega)).trans
        (hs7_x i hi))
  have hs9_par : ∀ q < a.n, s9.mem (a.wsBase + 7 * a.n + 6 + q) < a.n := fun q hq => by
    have h := hs9_ws (7 * a.n + 6 + q) (by omega)
    rw [show a.wsBase + (7 * a.n + 6 + q) = a.wsBase + 7 * a.n + 6 + q by omega] at h
    rw [h]; exact h7.1.hpar_lt q hq
  have hs9_rep : ∀ q < a.n, s9.mem (a.wsBase + 8 * a.n + 6 + q) < a.n := fun q hq => by
    have h := hs9_ws (8 * a.n + 6 + q) (by omega)
    rw [show a.wsBase + (8 * a.n + 6 + q) = a.wsBase + 8 * a.n + 6 + q by omega] at h
    rw [h]; exact h7.1.hrep_lt q hq
  have hv10 := validHistory_stIntEdgesProg (root := stRoot a s) hwf9 hs9_par hs9_rep
    (fun i hi => by rw [hs9_x i (by omega)]; exact hx_chars i (by omega))
    hv.x_child hv.child_ws (by rw [hfr9]; exact hfx) (by rw [hfr9]; exact hfc)
    (by rw [hfr9]; exact hfws)
  refine validHistory_bind_step hv10 ?_
  rw [clientState_width]
  set s10 := (Memory.spec 0).clientState s9 (stIntEdgesProg (a, stRoot a s))
  have hwf10 : Memory.WellFormed w s10 := by
    have h := wellFormed_clientState hwf9 hv10; rwa [clientState_width] at h
  have hs9_v : STBuildValid a s9.mem :=
    ⟨hn, hσ, fun i hi => by rw [hs9_x i (by omega)]; exact hx_chars i (by omega),
     hv.x_depth, hv.x_occ, hv.x_slink, hv.x_child, hv.x_ws, hv.depth_occ, hv.depth_slink,
     hv.depth_child, hv.depth_ws, hv.occ_slink, hv.occ_child, hv.occ_ws, hv.slink_child,
     hv.slink_ws, hv.child_ws⟩
  have hs9_sa : ∀ i (hi : i < sa.length), s9.mem (a.wsBase + a.n + 3 + i) = sa[i] := fun i hi => by
    have hi' : i < a.n + 1 := by simpa [sa, memList_length] using hi
    have h := hs9_ws (a.n + 3 + i) (by omega)
    rw [show a.wsBase + (a.n + 3 + i) = a.wsBase + a.n + 3 + i by omega] at h
    exact h.trans (hs7_sa i hi)
  have hs9_w : ∀ k < a.n, s9.mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0 := fun k hk => by
    have h := hs9_ws (3 * a.n + 6 + k) (by omega)
    rw [show a.wsBase + (3 * a.n + 6 + k) = a.wsBase + 3 * a.n + 6 + k by omega] at h
    exact h.trans (hs7_w k hk)
  have hrep9 : LCPTreeRepSpec (fun k => (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0)
      (fun k => s9.mem (a.wsBase + 4 * a.n + 6 + k))
      (fun k => s9.mem (a.wsBase + 5 * a.n + 6 + k))
      (fun k => s9.mem (a.wsBase + 7 * a.n + 6 + k))
      (fun k => s9.mem (a.wsBase + 8 * a.n + 6 + k)) x.length (stRoot a s) := by
    rw [hx_len]
    refine lcpTreeRepSpec_congr h7.1 (fun k hk => p1.hs6_w k hk)
      (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
    · have h := hs9_ws (4 * a.n + 6 + k) (by omega)
      rw [show a.wsBase + (4 * a.n + 6 + k) = a.wsBase + 4 * a.n + 6 + k by omega] at h
      exact (hs7_pres_ws _ (by omega)).symm.trans h.symm
    · have h := hs9_ws (5 * a.n + 6 + k) (by omega)
      rw [show a.wsBase + (5 * a.n + 6 + k) = a.wsBase + 5 * a.n + 6 + k by omega] at h
      exact (hs7_pres_ws _ (by omega)).symm.trans h.symm
    · have h := hs9_ws (7 * a.n + 6 + k) (by omega)
      rw [show a.wsBase + (7 * a.n + 6 + k) = a.wsBase + 7 * a.n + 6 + k by omega] at h
      exact h.symm
    · have h := hs9_ws (8 * a.n + 6 + k) (by omega)
      rw [show a.wsBase + (8 * a.n + 6 + k) = a.wsBase + 8 * a.n + 6 + k by omega] at h
      exact h.symm
  have h10 := stIntEdgesProg_spec (a := a) (root := stRoot a s) (x := x) (sa := sa) (s := s9)
    hs9_v hx_len hs9_x p1.hsa hs9_sa hs9_w hrep9 h9.1
  have hfr10 : s10.frontier = s.frontier := h10.2.2.2.2.1.trans hfr9
  exact validHistory_stLeafEdgesProg hwf10
    (fun k hk => by rw [h10.2.2.2.1 _ (by rcases hc_w with h | h <;> omega)]; exact hs9_rep k hk)
    (fun i hi => by
      rw [h10.2.2.2.1 _ (by rcases hx_c with h | h <;> omega), hs9_x i (by omega)]
      exact hx_chars i (by omega))
    hv.x_child hv.child_ws (by rw [hfr10]; exact hfx) (by rw [hfr10]; exact hfc)
    (by rw [hfr10]; exact hfws)

end Papers.arxiv_1810_02099
