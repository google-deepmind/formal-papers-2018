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

public import Papers.arxiv_1810_02099.WordRAM.DSUOps

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Interval Micro-Macro DSU Painter (`DSUPaintOne`)

Implements `paintOneIntervalProg` and `dsuPaintProg`, which paint unpainted positions `S[i]` for a
sequence of intervals `[l_j, r_j + 1 - 2 * p_j]` sorted by nondecreasing period `p_j` in strict
`O(n + cnt)` deterministic Word-RAM time using Gabow–Tarjan micro-block bitmasks (`b = Θ(log n)`)
and a macro-block union-by-rank + path-halving DSU on `M = ⌈n / b⌉` blocks.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-- Scratch workspace size required by `dsuPaintProg` on target length `n`. -/
abbrev dsuPaintWsSize (n : ℕ) : ℕ := 8 * n + 16

/-! ## Pure Helpers: Nonzero Micro-Mask Update & Unpainted-Cell Decrement -/

private theorem dsuInv_update_nonzero {M K blk val : ℕ} {micro par rk rm : ℕ → ℕ}
    (h : DSUInv M K micro par rk rm) (hnz0 : micro blk ≠ 0) (hnz1 : val ≠ 0) :
    DSUInv M K (Function.update micro blk val) par rk rm := by
  have hiff : ∀ j, Function.update micro blk val j = 0 ↔ micro j = 0 := fun j => by
    by_cases hjb : j = blk
    · subst hjb; simp [Function.update_self, hnz0, hnz1]
    · simp [Function.update_of_ne hjb]
  exact ⟨h.par_le, h.rk_inc, h.rk_le, h.size_bound, h.rm_ge, h.rm_le,
    fun u hu j hj1 hj2 => (hiff j).mpr (h.rm_zero u hu j hj1 hj2),
    fun u hu hlt => fun h0 => h.rm_nz u hu hlt ((hiff _).mp h0),
    fun j hj h0 => h.zero_link j hj ((hiff j).mp h0)⟩

/-- Any index `i < n` lies in micro-block `i / b < M`. -/
theorem div_lt_numBlocks {n b M i : ℕ} (_hb : 1 ≤ b) (hM : M = (n - 1) / b + 1)
    (hi : i < n) : i / b < M := by
  have h1 : i ≤ n - 1 := by omega
  have h2 : i / b ≤ (n - 1) / b := Nat.div_le_div_right h1
  omega

private theorem numBlocks_mul_ge {n b M : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hM : M = (n - 1) / b + 1) : n ≤ M * b := by
  rw [hM, Nat.add_mul, Nat.one_mul]
  have hdiv := Nat.div_add_mod (n - 1) b
  have hmod := Nat.mod_lt (n - 1) (by omega : 0 < b)
  rw [Nat.mul_comm] at hdiv
  omega

/-- Lookup table index `mk * b + off` is strictly below `P * b`. -/
theorem tbl_idx_lt {m : DSUPaintMeta} {mk off : ℕ} (hmk : mk < m.P) (hof : off < m.b) :
    mk * m.b + off < m.P * m.b := by
  have h1 := Nat.mul_le_mul_right m.b (by omega : mk + 1 ≤ m.P)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-! ## Single-Interval Painter (`paintOneStep`, `paintOneIntervalProg`) -/

/-- One micro-macro step of `paintOneIntervalProg`: either paints the next unpainted cell in the
current micro-block (unioning the block with `blk + 1` if it becomes empty), terminates, or uses
`dsuFindProg` to jump to the next nonempty macro-block. -/
def paintOneStep (p : (DSUPaintMeta × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let m := p.1.1; let sBase := p.1.2
  let pos := p.2.1; let rEnd := p.2.2.1; let val := p.2.2.2
  let blk := pos / m.b
  let off := pos % m.b
  let mask ← Memory.read (m.microBase + blk)
  let nxt ← Memory.read (m.tblBase + mask * m.b + off)
  if nxt < m.b then do
    let cell := blk * m.b + nxt
    if cell ≤ rEnd then do
      Memory.write (sBase + cell) val
      let p2 ← Memory.read (m.powBase + nxt)
      let mask' := mask - p2
      Memory.write (m.microBase + blk) mask'
      if mask' = 0 then do
        dsuUnionNextProg (m, blk)
        pure (cell + 1, rEnd, val)
      else
        pure (cell + 1, rEnd, val)
    else
      pure (m.n, rEnd, val)
  else if blk + 1 < m.M then do
    let root ← dsuFindProg ((m.parBase, m.M, m.K), blk + 1)
    let nextBlk ← Memory.read (m.rmBase + root)
    pure (nextBlk * m.b, rEnd, val)
  else
    pure (m.n, rEnd, val)

/-- Local control-work expression of `paintOneStep` for `Realizes .exact`. -/
def paintOneStepWork (p : (DSUPaintMeta × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) : ℕ :=
  let m := p.1.1; let sBase := p.1.2
  let pos := p.2.1; let rEnd := p.2.2.1; let val := p.2.2.2
  let blk := pos / m.b; let off := pos % m.b
  let mask := s.mem (m.microBase + blk)
  let nxt := s.mem (m.tblBase + mask * m.b + off)
  if nxt < m.b then
    let cell := blk * m.b + nxt
    if cell ≤ rEnd then
      let p2 := s.mem (m.powBase + nxt)
      let mask' := mask - p2
      if mask' = 0 then
        let s0 : Memory.State :=
          ⟨Function.update (Function.update s.mem (sBase + cell) val) (m.microBase + blk) 0,
            s.frontier⟩
        let s1 := (Memory.spec 0).clientState s0 (dsuFindProg ((m.parBase, m.M, m.K), blk))
        whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
          (m.parBase, m.M, m.K) (m.K + 1) (blk, 1) s0 +
        whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
          (m.parBase, m.M, m.K) (m.K + 1) (blk + 1, 1) s1
      else 0
    else 0
  else if blk + 1 < m.M then
    whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
      (m.parBase, m.M, m.K) (m.K + 1) (blk + 1, 1) s
  else 0

/-- Wrapper of `paintOneStep` carrying `rLim = rEnd + 1` for a single-comparison loop guard. -/
def paintOneStepLim (p : (DSUPaintMeta × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let res ← paintOneStep (p.1, (p.2.1.1, p.2.2.1, p.2.2.2))
  pure ((res.1, p.2.1.2), (res.2.1, res.2.2))

/-- Local control-work expression of `paintOneIntervalProg` for `Realizes .exact`. -/
@[expose] def paintOneIntervalWork (p : (DSUPaintMeta × ℕ) × (ℕ × ℕ × ℕ))
    (s : Memory.State) : ℕ :=
  whileWork (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.1.1 < st.1.2) paintOneStepLim
    (fun q u => paintOneStepWork ((p.1.1, p.1.2), (q.2.1.1, q.2.2.1, q.2.2.2)) u)
    p.1 (2 * p.1.1.n + 2) ((p.2.1, p.2.2.1 + 1), (p.2.2.1, p.2.2.2)) s

/-- Paints all unpainted positions `i ∈ [pos, rEnd]` of `S[sBase..sBase+m.n)` with `val`. -/
def paintOneIntervalProg (p : (DSUPaintMeta × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog Unit := do
  let m := p.1.1
  let _ ← boundedWhile (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.1.1 < st.1.2)
    paintOneStepLim p.1 (2 * m.n + 2) ((p.2.1, p.2.2.1 + 1), (p.2.2.1, p.2.2.2))
  pure ()

private def paintFlag (m : DSUPaintMeta) (pos : ℕ) (mem : ℕ → ℕ) : ℕ :=
  if pos < m.n ∧ pos % m.b = 0 ∧ mem (m.microBase + pos / m.b) ≠ 0 then 0 else 1

private theorem paintOneStep_spec {m : DSUPaintMeta} {sBase pos rEnd val : ℕ} {s : Memory.State}
    (hp : PaintStateInv m sBase s.mem) (_hpos_r : pos ≤ rEnd) (hpos_n : pos < m.n)
    (hrEnd : rEnd < m.n) (hval : val ≠ m.n + 1) :
    let res := (Memory.spec 0).clientResult s (paintOneStep ((m, sBase), (pos, rEnd, val)))
    let s' := (Memory.spec 0).clientState s (paintOneStep ((m, sBase), (pos, rEnd, val)))
    let φ0 := 2 * unpaintedCount m sBase s.mem + paintFlag m pos s.mem
    let φ1 := 2 * unpaintedCount m sBase s'.mem + paintFlag m res.1 s'.mem
    res.2.1 = rEnd ∧ res.2.2 = val ∧ pos < res.1 ∧
    PaintStateInv m sBase s'.mem ∧
    (∀ i < m.n, s'.mem (sBase + i) =
      if pos ≤ i ∧ i < res.1 ∧ i ≤ rEnd ∧ s.mem (sBase + i) = m.n + 1 then val
      else s.mem (sBase + i)) ∧
    (∀ addr,
      (addr < sBase ∨ sBase + m.n ≤ addr) →
      (addr < m.microBase ∨ m.microBase + m.M ≤ addr) →
      (addr < m.parBase ∨ m.parBase + (m.M + 1) ≤ addr) →
      (addr < m.rkBase ∨ m.rkBase + (m.M + 1) ≤ addr) →
      (addr < m.rmBase ∨ m.rmBase + (m.M + 1) ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    unpaintedCount m sBase s'.mem ≤ unpaintedCount m sBase s.mem ∧
    memDsuPot m s' ≤ memDsuPot m s ∧
    ((res.1 ≤ rEnd ∧ res.1 < m.n) → φ1 < φ0) ∧
    memoryCost (paintOneStep ((m, sBase), (pos, rEnd, val))) s ≤
      15 * (unpaintedCount m sBase s.mem - unpaintedCount m sBase s'.mem) +
      3 * (memDsuPot m s - memDsuPot m s') + 5 ∧
    paintOneStepWork ((m, sBase), (pos, rEnd, val)) s ≤
      2 * (unpaintedCount m sBase s.mem - unpaintedCount m sBase s'.mem) +
      (memDsuPot m s - memDsuPot m s') + 1 := by
  have hb := hp.hb; have hM := hp.hM_def
  set blk := pos / m.b
  set off := pos % m.b
  have hblk_lt : blk < m.M := div_lt_numBlocks hb hM hpos_n
  have hoff_lt : off < m.b := Nat.mod_lt pos (by omega)
  have hpos_eq : blk * m.b + off = pos := by
    have := Nat.div_add_mod pos m.b; rw [Nat.mul_comm] at this; exact this
  set mask := s.mem (m.microBase + blk)
  have hmask_lt : mask < m.P := hp.hmicro_lt blk hblk_lt
  have hnxt_eq : s.mem (m.tblBase + mask * m.b + off) = nextBitVal m.b mask off :=
    hp.htbl mask hmask_lt off hoff_lt
  set nxt := nextBitVal m.b mask off
  have hpow_d := hp.hpow_disj; have htbl_d := hp.htbl_disj; have hmic_d := hp.hmic_disj
  have hpar_d := hp.hpar_disj; have hrk_d := hp.hrk_disj; have hrm_d := hp.hrm_disj
  dsimp only
  unfold paintOneStep paintOneStepWork; dsimp only
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, hnxt_eq,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hnxt_eq]
  by_cases hnxt_lt : nxt < m.b
  · simp only [hnxt_lt, ↓reduceIte]
    have hspec := nextBitVal_lt_spec (b := m.b) (mask := mask) (off := off) hnxt_lt
    set cell := blk * m.b + nxt
    have hcell_ge : pos ≤ cell := by omega
    have hmid_painted : ∀ i, pos ≤ i → i < cell → i < m.n → s.mem (sBase + i) ≠ m.n + 1 := by
      intro i hi1 hi2 hi_lt
      have hi_div : i / m.b = blk := (Nat.div_eq_iff (by omega)).mpr (by omega)
      have hi_mod : off ≤ i % m.b ∧ i % m.b < nxt := by
        have hdm := Nat.div_add_mod i m.b; rw [hi_div, Nat.mul_comm] at hdm; omega
      intro hEq
      have h1 := (hp.hmicro_sync i hi_lt).mpr hEq
      rw [hi_div] at h1
      change (mask / 2 ^ (i % m.b)) % 2 = 1 at h1
      have h0 := hspec.2.2 (i % m.b) hi_mod.1 hi_mod.2
      omega
    by_cases hcell_le : cell ≤ rEnd
    · simp only [hcell_le, ↓reduceIte]
      have hcell_lt : cell < m.n := by omega
      have hcell_div : cell / m.b = blk := by
        dsimp only [cell]
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hnxt_lt]; omega
      have hcell_mod : cell % m.b = nxt := by
        dsimp only [cell]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hnxt_lt]
      have hcell_unp : s.mem (sBase + cell) = m.n + 1 :=
        (hp.hmicro_sync cell hcell_lt).mp (by rw [hcell_div, hcell_mod]; exact hspec.2.1)
      set sW : Memory.State := ⟨Function.update s.mem (sBase + cell) val, s.frontier⟩
      have hp2_sW : sW.mem (m.powBase + nxt) = 2 ^ nxt := by
        dsimp only [sW]
        rw [Function.update_of_ne (by rcases hpow_d.1 with h | h <;> omega)]
        exact hp.hpow nxt (by omega)
      have hp2_s : s.mem (m.powBase + nxt) = 2 ^ nxt := hp.hpow nxt (by omega)
      set mask' := mask - 2 ^ nxt
      have hmask'_lt : mask' < m.P := by omega
      have hmask_nz : mask ≠ 0 := by
        intro h0; have := hspec.2.1; rw [h0, Nat.zero_div] at this; omega
      have hbit_sub := bit_sub_two_pow (hp.hP_eq ▸ hmask_lt) hnxt_lt hspec.2.1
      have hbit_new : ∀ k < m.b, ((mask' / 2 ^ k) % 2) =
          if k = nxt then 0 else ((mask / 2 ^ k) % 2) := fun k _ => by
        by_cases hkn : k = nxt
        · subst hkn; simp only [↓reduceIte]; exact hbit_sub.2.2.1
        · simp only [hkn, ↓reduceIte]; exact hbit_sub.2.2.2 k hkn
      rw [clientResult_bind_write, clientState_bind_write,
        clientResult_bind_read, clientState_bind_read, hp2_sW,
        clientResult_bind_write, clientState_bind_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp2_sW,
        memoryCost_bind', memoryCost_write, clientState_write, hp2_s]
      set sM : Memory.State := ⟨Function.update sW.mem (m.microBase + blk) mask', s.frontier⟩
      have hblk_nn : 0 ≤ blk := Nat.zero_le _
      have hsM_S : ∀ i < m.n, sM.mem (sBase + i) =
          Function.update s.mem (sBase + cell) val (sBase + i) := fun i hi => by
        dsimp only [sM, sW]
        exact Function.update_of_ne (by rcases hmic_d.1 with h | h <;> omega) _ _
      have hsM_S_ite : ∀ i < m.n, sM.mem (sBase + i) =
          if pos ≤ i ∧ i < cell + 1 ∧ i ≤ rEnd ∧ s.mem (sBase + i) = m.n + 1 then val
          else s.mem (sBase + i) := fun i hi => by
        rw [hsM_S i hi]
        by_cases hic : i = cell
        · subst hic; rw [Function.update_self]; simp [hcell_ge, hcell_le, hcell_unp]
        · rw [Function.update_of_ne (by omega)]
          split_ifs with hcond
          · exact absurd hcond.2.2.2 (hmid_painted i hcond.1 (by omega) hi)
          · rfl
      have hsM_sync : ∀ i < m.n,
          ((sM.mem (m.microBase + i / m.b)) / 2 ^ (i % m.b)) % 2 = 1 ↔
            sM.mem (sBase + i) = m.n + 1 := by
        intro i hi; rw [hsM_S i hi]
        by_cases hic : i = cell
        · subst hic; rw [Function.update_self]
          have : sM.mem (m.microBase + cell / m.b) = mask' := by
            dsimp only [sM]; rw [hcell_div, Function.update_self]
          rw [this, hcell_mod, hbit_new nxt hnxt_lt, ite_eq_left rfl]; simp [hval]
        · rw [Function.update_of_ne (by omega)]
          by_cases hdb : i / m.b = blk
          · have hmod_ne : i % m.b ≠ nxt := by
              intro hm; apply hic
              have hdm := Nat.div_add_mod i m.b; rw [hdb, hm, Nat.mul_comm] at hdm; omega
            have : sM.mem (m.microBase + i / m.b) = mask' := by
              dsimp only [sM]; rw [hdb, Function.update_self]
            rw [this, hbit_new (i % m.b) (Nat.mod_lt i (by omega)), ite_eq_right hmod_ne]
            have := hp.hmicro_sync i hi; rwa [hdb] at this
          · have : sM.mem (m.microBase + i / m.b) = s.mem (m.microBase + i / m.b) := by
              have hi_div_lt : i / m.b < m.M := div_lt_numBlocks hb hM hi
              have hi_div_nn : 0 ≤ i / m.b := Nat.zero_le _
              dsimp only [sM, sW]
              rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by rcases hmic_d.1 with h | h <;> omega)]
            rw [this]; exact hp.hmicro_sync i hi
      have hunp_sM : unpaintedCount m sBase sM.mem + 1 = unpaintedCount m sBase s.mem := by
        rw [unpaintedCount_congr hsM_S]
        exact unpaintedCount_update_paint hcell_lt hcell_unp hval
      have hsM_pres : ∀ addr, (addr < sBase ∨ sBase + m.n ≤ addr) →
          (addr < m.microBase ∨ m.microBase + m.M ≤ addr) → sM.mem addr = s.mem addr :=
        fun addr ha1 ha2 => by
          dsimp only [sM, sW]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hsW_dsu : DSUInv m.M m.K (fun j => sW.mem (m.microBase + j))
          (fun j => sW.mem (m.parBase + j)) (fun j => sW.mem (m.rkBase + j))
          (fun j => sW.mem (m.rmBase + j)) :=
        dsuInv_congr hp.hdsu
          (fun j hj => Function.update_of_ne (by rcases hmic_d.1 with h | h <;> omega) _ _)
          (fun j hj => Function.update_of_ne (by rcases hpar_d.1 with h | h <;> omega) _ _)
          (fun j hj => Function.update_of_ne (by rcases hrk_d.1 with h | h <;> omega) _ _)
          (fun j hj => Function.update_of_ne (by rcases hrm_d with h | h <;> omega) _ _)
      have hpot_sW : memDsuPot m sW = memDsuPot m s :=
        dsuPot_congr hp.hdsu.par_le
          (fun j hj => Function.update_of_ne (by rcases hpar_d.1 with h | h <;> omega) _ _)
          (fun j hj => Function.update_of_ne (by rcases hrk_d.1 with h | h <;> omega) _ _)
      by_cases hm0 : mask' = 0
      · simp only [show s.mem (m.microBase + pos / m.b) - 2 ^ nxt = 0 from hm0, ↓reduceIte]
        rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure,
          memoryCost_bind', memoryCost_pure]
        have hsM_eq0 : sM = ⟨Function.update sW.mem (m.microBase + blk) 0, sW.frontier⟩ := by
          simp only [sM, hm0]; rfl
        have hsM_mem : Function.update sW.mem (m.microBase + blk) 0 = sM.mem := by
          simp only [sM, hm0]
        have hsW_nz : sW.mem (m.microBase + blk) ≠ 0 := by
          dsimp only [sW]; rw [Function.update_of_ne (by rcases hmic_d.1 with h | h <;> omega)]
          exact hmask_nz
        have hun := dsuUnionNextProg_spec (m := m) (blk := blk) (s := sW) hsW_dsu hp.hK_ge
          hp.hmic_disj.2.1 hp.hmic_disj.2.2.1 hp.hmic_disj.2.2.2 hp.hpar_disj.2.1
          hp.hpar_disj.2.2 hp.hrk_disj.2 hblk_lt hsW_nz
        dsimp only at hun
        rw [← hsM_eq0, hsM_mem] at hun
        set s' := (Memory.spec 0).clientState sM (dsuUnionNextProg (m, blk))
        have hs'_S : ∀ i < m.n, s'.mem (sBase + i) = sM.mem (sBase + i) := fun i hi =>
          hun.2.1 _ (by rcases hpar_d.1 with h | h <;> omega)
            (by rcases hrk_d.1 with h | h <;> omega) (by rcases hrm_d with h | h <;> omega)
        have hs'_mic : ∀ j < m.M, s'.mem (m.microBase + j) = sM.mem (m.microBase + j) :=
          fun j hj => hun.2.1 _ (by rcases hmic_d.2.1 with h | h <;> omega)
            (by rcases hmic_d.2.2.1 with h | h <;> omega)
            (by rcases hmic_d.2.2.2 with h | h <;> omega)
        have hp' : PaintStateInv m sBase s'.mem := by
          refine ⟨hp.hn, hp.hb, hp.hbn, hp.hM1, hp.hMn, hp.hM_def, hp.hK_ge, hp.hP_eq,
            hp.hpow_disj, hp.htbl_disj, hp.hmic_disj, hp.hpar_disj, hp.hrk_disj, hp.hrm_disj,
            fun r hr => ?_, fun mk hmk of hof => ?_, fun j hj => ?_, fun i hi => ?_,
            dsuInv_congr hun.1 hs'_mic (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩
          · rw [hun.2.1 _ (by rcases hpow_d.2.2.2.1 with h | h <;> omega)
              (by rcases hpow_d.2.2.2.2.1 with h | h <;> omega)
              (by rcases hpow_d.2.2.2.2.2 with h | h <;> omega),
              hsM_pres _ (by rcases hpow_d.1 with h | h <;> omega)
              (by rcases hpow_d.2.2.1 with h | h <;> omega)]
            exact hp.hpow r hr
          · have hti := tbl_idx_lt hmk hof
            rw [hun.2.1 _ (by rcases htbl_d.2.2.1 with h | h <;> omega)
              (by rcases htbl_d.2.2.2.1 with h | h <;> omega)
              (by rcases htbl_d.2.2.2.2 with h | h <;> omega),
              hsM_pres _ (by rcases htbl_d.1 with h | h <;> omega)
              (by rcases htbl_d.2.1 with h | h <;> omega)]
            exact hp.htbl mk hmk of hof
          · rw [hs'_mic j hj]; dsimp only [sM, sW]
            by_cases hjb : j = blk
            · subst hjb; rw [Function.update_self]; exact hmask'_lt
            · rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by rcases hmic_d.1 with h | h <;> omega)]
              exact hp.hmicro_lt j hj
          · rw [hs'_S i hi, hs'_mic (i / m.b) (div_lt_numBlocks hb hM hi)]; exact hsM_sync i hi
        have hunp' : unpaintedCount m sBase s'.mem + 1 = unpaintedCount m sBase s.mem := by
          rw [unpaintedCount_congr hs'_S]; exact hunp_sM
        have hfl0 : paintFlag m pos s.mem ≤ 1 := by unfold paintFlag; split_ifs <;> omega
        have hfl1 : paintFlag m (cell + 1) s'.mem ≤ 1 := by unfold paintFlag; split_ifs <;> omega
        have hpot_le : memDsuPot m s' ≤ memDsuPot m s := by rw [← hpot_sW]; exact hun.2.2.2.1
        have hmc_un := hun.2.2.2.2.1; have hwk_un := hun.2.2.2.2.2
        rw [hpot_sW] at hmc_un hwk_un
        dsimp only [blk] at hmc_un hwk_un
        refine ⟨rfl, rfl, by omega, hp', fun i hi => by rw [hs'_S i hi]; exact hsM_S_ite i hi,
          fun addr ha1 ha2 ha3 ha4 ha5 => (hun.2.1 addr ha3 ha4 ha5).trans (hsM_pres addr ha1 ha2),
          hun.2.2.1, by omega, hpot_le, fun _ => by dsimp only; omega, by omega, ?_⟩
        rw [← hsM_eq0]; omega
      · simp only [show ¬ s.mem (m.microBase + pos / m.b) - 2 ^ nxt = 0 from hm0, ↓reduceIte]
        rw [clientResult_pure, clientState_pure, memoryCost_pure]
        have hdsuM : DSUInv m.M m.K (fun j => sM.mem (m.microBase + j))
            (fun j => sM.mem (m.parBase + j)) (fun j => sM.mem (m.rkBase + j))
            (fun j => sM.mem (m.rmBase + j)) := by
          have h1 := dsuInv_update_nonzero hp.hdsu hmask_nz hm0
          exact dsuInv_congr h1
            (fun j hj => by
              dsimp only [sM, sW]; by_cases hjb : j = blk
              · subst hjb; simp [Function.update_self]
              · rw [Function.update_of_ne (by omega),
                  Function.update_of_ne (by rcases hmic_d.1 with h | h <;> omega),
                  Function.update_of_ne hjb])
            (fun j hj => hsM_pres _ (by rcases hpar_d.1 with h | h <;> omega)
              (by rcases hmic_d.2.1 with h | h <;> omega))
            (fun j hj => hsM_pres _ (by rcases hrk_d.1 with h | h <;> omega)
              (by rcases hmic_d.2.2.1 with h | h <;> omega))
            (fun j hj => hsM_pres _ (by rcases hrm_d with h | h <;> omega)
              (by rcases hmic_d.2.2.2 with h | h <;> omega))
        have hp' : PaintStateInv m sBase sM.mem := by
          refine ⟨hp.hn, hp.hb, hp.hbn, hp.hM1, hp.hMn, hp.hM_def, hp.hK_ge, hp.hP_eq,
            hp.hpow_disj, hp.htbl_disj, hp.hmic_disj, hp.hpar_disj, hp.hrk_disj, hp.hrm_disj,
            fun r hr => by
              rw [hsM_pres _ (by rcases hpow_d.1 with h | h <;> omega)
                (by rcases hpow_d.2.2.1 with h | h <;> omega)]; exact hp.hpow r hr,
            fun mk hmk of hof => by
              have hti := tbl_idx_lt hmk hof
              rw [hsM_pres _ (by rcases htbl_d.1 with h | h <;> omega)
                (by rcases htbl_d.2.1 with h | h <;> omega)]; exact hp.htbl mk hmk of hof,
            fun j hj => by
              dsimp only [sM, sW]; by_cases hjb : j = blk
              · subst hjb; rw [Function.update_self]; exact hmask'_lt
              · rw [Function.update_of_ne (by omega),
                  Function.update_of_ne (by rcases hmic_d.1 with h | h <;> omega)]
                exact hp.hmicro_lt j hj,
            hsM_sync, hdsuM⟩
        have hpotM : memDsuPot m sM = memDsuPot m s :=
          dsuPot_congr hp.hdsu.par_le
            (fun j hj => hsM_pres _ (by rcases hpar_d.1 with h | h <;> omega)
              (by rcases hmic_d.2.1 with h | h <;> omega))
            (fun j hj => hsM_pres _ (by rcases hrk_d.1 with h | h <;> omega)
              (by rcases hmic_d.2.2.1 with h | h <;> omega))
        have hfl0 : paintFlag m pos s.mem ≤ 1 := by unfold paintFlag; split_ifs <;> omega
        have hfl1 : paintFlag m (cell + 1) sM.mem ≤ 1 := by unfold paintFlag; split_ifs <;> omega
        refine ⟨rfl, rfl, by omega, hp', hsM_S_ite,
          fun addr ha1 ha2 _ _ _ => hsM_pres addr ha1 ha2, rfl, by omega, by omega,
          fun _ => by dsimp only; omega, by omega, by omega⟩
    · simp only [hcell_le, ↓reduceIte]
      rw [clientResult_pure, clientState_pure, memoryCost_pure]
      refine ⟨rfl, rfl, by omega, hp, fun i hi => ?_, fun _ _ _ _ _ _ => rfl, rfl, le_rfl, le_rfl,
        fun h => by omega, by omega, by omega⟩
      split_ifs with hcond
      · exact absurd hcond.2.2.2 (hmid_painted i hcond.1 (by omega) hi)
      · rfl
  · simp only [hnxt_lt, ↓reduceIte]
    have hnone := nextBitVal_eq_b_spec (b := m.b) (mask := mask) (off := off)
      (by have := nextBitVal_le m.b mask off; omega)
    have hblk_painted : ∀ i, pos ≤ i → i < (blk + 1) * m.b → i < m.n →
        s.mem (sBase + i) ≠ m.n + 1 := by
      intro i hi1 hi2 hi_lt
      have hmb : (blk + 1) * m.b = blk * m.b + m.b := by rw [Nat.add_mul, Nat.one_mul]
      have hi_div : i / m.b = blk := (Nat.div_eq_iff (by omega)).mpr (by omega)
      have hi_mod : off ≤ i % m.b ∧ i % m.b < m.b := by
        have hdm := Nat.div_add_mod i m.b; rw [hi_div, Nat.mul_comm] at hdm
        exact ⟨by omega, Nat.mod_lt i (by omega)⟩
      intro hEq
      have h1 := (hp.hmicro_sync i hi_lt).mpr hEq
      rw [hi_div] at h1
      change (mask / 2 ^ (i % m.b)) % 2 = 1 at h1
      have h0 := hnone (i % m.b) hi_mod.1 hi_mod.2
      omega
    have hfl0_eq1 : paintFlag m pos s.mem = 1 := by
      unfold paintFlag; split_ifs with hcond
      · exfalso; obtain ⟨_, hmod0, hnz⟩ := hcond
        have hoff0 : off = 0 := hmod0
        exact hnz (eq_zero_of_bits_zero (by rw [← hp.hP_eq]; exact hmask_lt)
          (fun k hk => hnone k (by omega) hk))
      · rfl
    by_cases hblk1 : blk + 1 < m.M
    · simp only [show pos / m.b + 1 < m.M from hblk1, ↓reduceIte]
      rw [clientResult_bind, clientState_bind, clientResult_bind_read, clientState_bind_read,
        clientResult_pure, clientState_pure, memoryCost_bind', memoryCost_bind',
        memoryCost_read, clientState_read, memoryCost_pure]
      have hf := dsuFindProg_spec (parBase := m.parBase) (M := m.M) (K := m.K) (u := blk + 1)
        (s := s) hp.hdsu (by omega)
      dsimp only at hf
      set root := (Memory.spec 0).clientResult s (dsuFindProg ((m.parBase, m.M, m.K), blk + 1))
      set s1 := (Memory.spec 0).clientState s (dsuFindProg ((m.parBase, m.M, m.K), blk + 1))
      have hroot_le : root ≤ m.M := hf.1 ▸ dsuRoot_le hp.hdsu (by omega)
      have hrm_eq : s1.mem (m.rmBase + root) = s.mem (m.rmBase + root) :=
        hf.2.2.2.1 _ (by rcases hpar_d.2.2 with h | h <;> omega)
      set nextBlk := s.mem (m.rmBase + root)
      have hnb_ge : blk + 1 ≤ nextBlk := by
        dsimp only [nextBlk]; rw [hf.1]; exact hp.hdsu.rm_ge (blk + 1) (by omega)
      have hnb_le : nextBlk ≤ m.M := by
        dsimp only [nextBlk]; rw [hf.1]; exact hp.hdsu.rm_le (blk + 1) (by omega)
      have hs1_pres : ∀ addr, (addr < m.parBase ∨ m.parBase + (m.M + 1) ≤ addr) →
          s1.mem addr = s.mem addr := hf.2.2.2.1
      have hs1_S : ∀ i < m.n, s1.mem (sBase + i) = s.mem (sBase + i) := fun i hi =>
        hs1_pres _ (by rcases hpar_d.1 with h | h <;> omega)
      have hs1_mic : ∀ j < m.M, s1.mem (m.microBase + j) = s.mem (m.microBase + j) := fun j hj =>
        hs1_pres _ (by rcases hmic_d.2.1 with h | h <;> omega)
      have hs1_rk : ∀ j ≤ m.M, s1.mem (m.rkBase + j) = s.mem (m.rkBase + j) := fun j hj =>
        hs1_pres _ (by rcases hpar_d.2.1 with h | h <;> omega)
      have hs1_rm : ∀ j ≤ m.M, s1.mem (m.rmBase + j) = s.mem (m.rmBase + j) := fun j hj =>
        hs1_pres _ (by rcases hpar_d.2.2 with h | h <;> omega)
      have hp1 : PaintStateInv m sBase s1.mem := by
        refine ⟨hp.hn, hp.hb, hp.hbn, hp.hM1, hp.hMn, hp.hM_def, hp.hK_ge, hp.hP_eq,
          hp.hpow_disj, hp.htbl_disj, hp.hmic_disj, hp.hpar_disj, hp.hrk_disj, hp.hrm_disj,
          fun r hr => (hs1_pres _ (by rcases hpow_d.2.2.2.1 with h | h <;> omega)).trans
            (hp.hpow r hr),
          fun mk hmk of hof => by
            have hti := tbl_idx_lt hmk hof
            exact (hs1_pres _ (by rcases htbl_d.2.2.1 with h | h <;> omega)).trans
              (hp.htbl mk hmk of hof),
          fun j hj => by rw [hs1_mic j hj]; exact hp.hmicro_lt j hj,
          fun i hi => by
            rw [hs1_S i hi, hs1_mic (i / m.b) (div_lt_numBlocks hb hM hi)]
            exact hp.hmicro_sync i hi,
          dsuInv_congr hf.2.1 hs1_mic (fun _ _ => rfl) hs1_rk hs1_rm⟩
      have hpot1 : memDsuPot m s1 = dsuPot m.M m.K (fun j => s1.mem (m.parBase + j))
          (fun j => s.mem (m.rkBase + j)) :=
        dsuPot_congr hf.2.1.par_le (fun _ _ => rfl) hs1_rk
      have hunp1 : unpaintedCount m sBase s1.mem = unpaintedCount m sBase s.mem :=
        unpaintedCount_congr hs1_S
      have hpos_lt_nb : pos < nextBlk * m.b := by
        have h1 := Nat.mul_le_mul_right m.b hnb_ge
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hskip_painted : ∀ i, pos ≤ i → i < nextBlk * m.b → i < m.n →
          s.mem (sBase + i) ≠ m.n + 1 := by
        intro i hi1 hi2 hi_lt
        by_cases hlt1 : i < (blk + 1) * m.b
        · exact hblk_painted i hi1 hlt1 hi_lt
        · have hi_div_ge : blk + 1 ≤ i / m.b := by
            have := Nat.div_le_div_right (c := m.b) (by omega : (blk + 1) * m.b ≤ i)
            rwa [Nat.mul_div_cancel _ (by omega)] at this
          have hi_div_lt : i / m.b < nextBlk := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi2
          have hmic0 : s.mem (m.microBase + i / m.b) = 0 := by
            dsimp only [nextBlk] at hi_div_lt; rw [hf.1] at hi_div_lt
            exact hp.hdsu.rm_zero (blk + 1) (by omega) (i / m.b) hi_div_ge hi_div_lt
          intro hEq
          have h1 := (hp.hmicro_sync i hi_lt).mpr hEq
          rw [hmic0, Nat.zero_div] at h1; omega
      have hfl1_cond : nextBlk * m.b ≤ rEnd ∧ nextBlk * m.b < m.n →
          paintFlag m (nextBlk * m.b) s1.mem = 0 := fun ⟨_, hlt_n⟩ => by
        have hnb_lt : nextBlk < m.M := by
          by_contra hge
          have hgeM : m.M ≤ nextBlk := by omega
          have h1 := numBlocks_mul_ge hp.hn hb hM
          have h2 := Nat.mul_le_mul_right m.b hgeM
          omega
        have hnz : s.mem (m.microBase + nextBlk) ≠ 0 := by
          dsimp only [nextBlk] at hnb_lt ⊢; rw [hf.1] at hnb_lt ⊢
          exact hp.hdsu.rm_nz (blk + 1) (by omega) hnb_lt
        unfold paintFlag
        have hdiv : nextBlk * m.b / m.b = nextBlk := Nat.mul_div_cancel _ (by omega)
        have hmod : nextBlk * m.b % m.b = 0 := Nat.mul_mod_left _ _
        rw [ite_eq_left ⟨hlt_n, hmod, by rw [hdiv, hs1_mic nextBlk hnb_lt]; exact hnz⟩]
      have hpot_le : memDsuPot m s1 ≤ memDsuPot m s := by rw [hpot1]; exact hf.2.2.2.2.2.1
      have hmc_f : memoryCost (dsuFindProg ((m.parBase, m.M, m.K), pos / m.b + 1)) s ≤
          3 * (memDsuPot m s - memDsuPot m s1) + 2 := by
        have h := hf.2.2.2.2.2.2.1; rw [← hpot1] at h; exact h
      have hwk_f : whileWork (fun _ (st : ℕ × ℕ) => st.2 ≠ 0) dsuFindStep (fun _ _ => 0)
          (m.parBase, m.M, m.K) (m.K + 1) (pos / m.b + 1, 1) s ≤
          (memDsuPot m s - memDsuPot m s1) + 1 := by
        have h := hf.2.2.2.2.2.2.2; rw [← hpot1] at h; exact h
      rw [hrm_eq]
      refine ⟨rfl, rfl, hpos_lt_nb, hp1, fun i hi => ?_,
        fun addr _ _ ha3 _ _ => hs1_pres addr ha3, hf.2.2.2.2.1, by omega, hpot_le,
        fun hcond => by rw [hunp1, hfl0_eq1, hfl1_cond hcond]; omega, by omega, by omega⟩
      rw [hs1_S i hi]
      split_ifs with hcond
      · exact absurd hcond.2.2.2 (hskip_painted i hcond.1 hcond.2.1 hi)
      · rfl
    · simp only [show ¬ pos / m.b + 1 < m.M from hblk1, ↓reduceIte]
      rw [clientResult_pure, clientState_pure, memoryCost_pure]
      have hge_n : m.n ≤ (blk + 1) * m.b := by
        have h1 := numBlocks_mul_ge hp.hn hb hM
        have h2 := Nat.mul_le_mul_right m.b (by omega : m.M ≤ blk + 1)
        omega
      refine ⟨rfl, rfl, by omega, hp, fun i hi => ?_, fun _ _ _ _ _ _ => rfl, rfl, le_rfl, le_rfl,
        fun h => by omega, by omega, by omega⟩
      split_ifs with hcond
      · exact absurd hcond.2.2.2 (hblk_painted i hcond.1 (by omega) hi)
      · rfl

/-- Functional specification and amortized potential-bounded cost of `paintOneIntervalProg`. -/
theorem paintOneIntervalProg_spec {m : DSUPaintMeta} {sBase pos0 rEnd val : ℕ} {s : Memory.State}
    (hp : PaintStateInv m sBase s.mem) (hrEnd : rEnd < m.n) (hval : val ≠ m.n + 1) :
    let prog := paintOneIntervalProg ((m, sBase), (pos0, rEnd, val))
    let s' := (Memory.spec 0).clientState s prog
    PaintStateInv m sBase s'.mem ∧
    (∀ i < m.n, s'.mem (sBase + i) =
      if pos0 ≤ i ∧ i ≤ rEnd ∧ s.mem (sBase + i) = m.n + 1 then val else s.mem (sBase + i)) ∧
    (∀ addr,
      (addr < sBase ∨ sBase + m.n ≤ addr) →
      (addr < m.microBase ∨ m.microBase + m.M ≤ addr) →
      (addr < m.parBase ∨ m.parBase + (m.M + 1) ≤ addr) →
      (addr < m.rkBase ∨ m.rkBase + (m.M + 1) ≤ addr) →
      (addr < m.rmBase ∨ m.rmBase + (m.M + 1) ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    unpaintedCount m sBase s'.mem ≤ unpaintedCount m sBase s.mem ∧
    memDsuPot m s' ≤ memDsuPot m s ∧
    memoryCost prog s ≤
      25 * (unpaintedCount m sBase s.mem - unpaintedCount m sBase s'.mem) +
      3 * (memDsuPot m s - memDsuPot m s') + 10 ∧
    paintOneIntervalWork ((m, sBase), (pos0, rEnd, val)) s ≤
      6 * (unpaintedCount m sBase s.mem - unpaintedCount m sBase s'.mem) +
      (memDsuPot m s - memDsuPot m s') + 4 := by
  let g : DSUPaintMeta × ℕ → (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun _ st => st.1.1 < st.1.2
  let wk : (DSUPaintMeta × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.State → ℕ :=
    fun q u => paintOneStepWork ((m, sBase), (q.2.1.1, q.2.2.1, q.2.2.2)) u
  have haux : ∀ fuel pos t,
      2 * unpaintedCount m sBase t.mem + paintFlag m pos t.mem + 1 ≤ fuel →
      PaintStateInv m sBase t.mem →
      let loop := boundedWhile g paintOneStepLim (m, sBase) fuel ((pos, rEnd + 1), (rEnd, val))
      let t' := (Memory.spec 0).clientState t loop
      PaintStateInv m sBase t'.mem ∧
      (∀ i < m.n, t'.mem (sBase + i) =
        if pos ≤ i ∧ i ≤ rEnd ∧ t.mem (sBase + i) = m.n + 1 then val else t.mem (sBase + i)) ∧
      (∀ addr,
        (addr < sBase ∨ sBase + m.n ≤ addr) →
        (addr < m.microBase ∨ m.microBase + m.M ≤ addr) →
        (addr < m.parBase ∨ m.parBase + (m.M + 1) ≤ addr) →
        (addr < m.rkBase ∨ m.rkBase + (m.M + 1) ≤ addr) →
        (addr < m.rmBase ∨ m.rmBase + (m.M + 1) ≤ addr) →
        t'.mem addr = t.mem addr) ∧
      t'.frontier = t.frontier ∧
      unpaintedCount m sBase t'.mem ≤ unpaintedCount m sBase t.mem ∧
      memDsuPot m t' ≤ memDsuPot m t ∧
      memoryCost loop t ≤
        25 * (unpaintedCount m sBase t.mem - unpaintedCount m sBase t'.mem) +
        5 * (paintFlag m pos t.mem) +
        3 * (memDsuPot m t - memDsuPot m t') + 5 ∧
      whileWork g paintOneStepLim wk (m, sBase) fuel ((pos, rEnd + 1), (rEnd, val)) t ≤
        6 * (unpaintedCount m sBase t.mem - unpaintedCount m sBase t'.mem) +
        2 * (paintFlag m pos t.mem) +
        (memDsuPot m t - memDsuPot m t') + 2 := by
    intro fuel; induction fuel with
    | zero => intro _ _ hle; omega
    | succ fuel ih =>
      intro pos t hfuel hpt
      dsimp only
      by_cases hg : pos < rEnd + 1
      · have hbw : boundedWhile g paintOneStepLim (m, sBase) (fuel + 1)
              ((pos, rEnd + 1), (rEnd, val)) =
            (do let st ← paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val)))
                boundedWhile g paintOneStepLim (m, sBase) fuel st) := by
          change (if g (m, sBase) ((pos, rEnd + 1), (rEnd, val)) then _ else _) = _
          rw [ite_eq_left hg]
        rw [hbw, clientState_bind, memoryCost_bind']
        unfold whileWork; rw [ite_eq_left hg]
        have hst := paintOneStep_spec (pos := pos) hpt (by omega) (by omega) hrEnd hval
        dsimp only at hst
        have hlim_res : (Memory.spec 0).clientResult t
            (paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val)))) =
            ((((Memory.spec 0).clientResult t (paintOneStep ((m, sBase), (pos, rEnd, val)))).1,
              rEnd + 1), (rEnd, val)) := by
          unfold paintOneStepLim; dsimp only
          rw [clientResult_bind, clientResult_pure, hst.1, hst.2.1]
        have hlim_st : (Memory.spec 0).clientState t
            (paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val)))) =
            (Memory.spec 0).clientState t (paintOneStep ((m, sBase), (pos, rEnd, val))) := by
          unfold paintOneStepLim; dsimp only; rw [clientState_bind, clientState_pure]
        have hlim_mc : memoryCost (paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val)))) t =
            memoryCost (paintOneStep ((m, sBase), (pos, rEnd, val))) t := by
          unfold paintOneStepLim; dsimp only; rw [memoryCost_bind', memoryCost_pure]; omega
        rw [hlim_res, hlim_st, hlim_mc]
        set res := (Memory.spec 0).clientResult t (paintOneStep ((m, sBase), (pos, rEnd, val)))
        set t1 := (Memory.spec 0).clientState t (paintOneStep ((m, sBase), (pos, rEnd, val)))
        by_cases hg1 : res.1 < rEnd + 1
        · have hφ_lt := hst.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩
          have hrec := ih res.1 t1 (by omega) hst.2.2.2.1
          dsimp only at hrec
          have hfl_le : paintFlag m pos t.mem ≤ 1 := by unfold paintFlag; split_ifs <;> omega
          have hfl1_le : paintFlag m res.1 t1.mem ≤ 1 := by unfold paintFlag; split_ifs <;> omega
          refine ⟨hrec.1, fun i hi => ?_, fun addr h1 h2 h3 h4 h5 =>
              (hrec.2.2.1 addr h1 h2 h3 h4 h5).trans (hst.2.2.2.2.2.1 addr h1 h2 h3 h4 h5),
            hrec.2.2.2.1.trans hst.2.2.2.2.2.2.1,
            le_trans hrec.2.2.2.2.1 hst.2.2.2.2.2.2.2.1,
            le_trans hrec.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · rw [hrec.2.1 i hi, hst.2.2.2.2.1 i hi]
            split_ifs <;> first | rfl | omega
          · have h1 := hst.2.2.2.2.2.2.2.2.2.2.1; have h2 := hrec.2.2.2.2.2.2.1
            have hu1 := hst.2.2.2.2.2.2.2.1; have hu2 := hrec.2.2.2.2.1
            have hp1 := hst.2.2.2.2.2.2.2.2.1; have hp2 := hrec.2.2.2.2.2.1
            omega
          · have h1 := hst.2.2.2.2.2.2.2.2.2.2.2; have h2 := hrec.2.2.2.2.2.2.2
            have hu1 := hst.2.2.2.2.2.2.2.1; have hu2 := hrec.2.2.2.2.1
            have hp1 := hst.2.2.2.2.2.2.2.2.1; have hp2 := hrec.2.2.2.2.2.1
            dsimp only [wk] at h2 ⊢; omega
        · have hdone_bw : boundedWhile g paintOneStepLim (m, sBase) fuel
              ((res.1, rEnd + 1), (rEnd, val)) = pure ((res.1, rEnd + 1), (rEnd, val)) := by
            cases fuel <;> simp [boundedWhile, g, hg1]
          have hdone_wk : whileWork g paintOneStepLim wk (m, sBase) fuel
              ((res.1, rEnd + 1), (rEnd, val)) t1 = 0 := by
            cases fuel <;> simp [whileWork, g, hg1]
          rw [hdone_bw, hdone_wk, clientState_pure, memoryCost_pure]
          refine ⟨hst.2.2.2.1, fun i hi => ?_, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1,
            hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · rw [hst.2.2.2.2.1 i hi]; split_ifs <;> first | rfl | omega
          · have h1 := hst.2.2.2.2.2.2.2.2.2.2.1; omega
          · have h1 := hst.2.2.2.2.2.2.2.2.2.2.2; dsimp only [wk]; omega
      · have hdone_bw : boundedWhile g paintOneStepLim (m, sBase) (fuel + 1)
            ((pos, rEnd + 1), (rEnd, val)) = pure ((pos, rEnd + 1), (rEnd, val)) := by
          simp [boundedWhile, g, hg]
        have hdone_wk : whileWork g paintOneStepLim wk (m, sBase) (fuel + 1)
            ((pos, rEnd + 1), (rEnd, val)) t = 0 := by
          simp [whileWork, g, hg]
        rw [hdone_bw, hdone_wk, clientState_pure, memoryCost_pure]
        refine ⟨hpt, fun i hi => ?_, fun _ _ _ _ _ _ => rfl, rfl, le_rfl, le_rfl, by omega,
          by omega⟩
        split_ifs with hcond
        · omega
        · rfl
  have hfl : paintFlag m pos0 s.mem ≤ 1 := by unfold paintFlag; split_ifs <;> omega
  have hu_le : unpaintedCount m sBase s.mem ≤ m.n := unpaintedCount_le
  have h := haux (2 * m.n + 2) pos0 s (by omega) hp
  dsimp only [g, wk] at h
  dsimp only
  unfold paintOneIntervalProg paintOneIntervalWork; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, by omega, by omega⟩

private theorem paintOneStep_realizes :
    Realizes .exact paintOneStep (WordEncoding.encode (α := (DSUPaintMeta × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w p s =>
        let m := p.1.1; let sBase := p.1.2
        let pos := p.2.1; let rEnd := p.2.2.1; let val := p.2.2.2
        PaintStateInv m sBase s.mem ∧ pos ≤ rEnd ∧ pos < m.n ∧ rEnd < m.n ∧ val ≠ m.n + 1 ∧
        Fits w (sBase + m.n) ∧ Fits w (m.powBase + m.b + 1) ∧
        Fits w (m.tblBase + m.P * m.b) ∧ Fits w (m.microBase + m.M) ∧
        Fits w (m.parBase + m.M + 1) ∧ Fits w (m.rkBase + m.M + 1) ∧
        Fits w (m.rmBase + m.M + 1) ∧ Fits w (m.M * m.b + 1) ∧
        Fits w (m.K + 2) ∧ Fits w (m.n + 1))
      paintOneStepWork := by
  unfold paintOneStep
  realize [dsuUnionNextProg_realizes, dsuFindProg_realizes]
  all_goals
    obtain ⟨hp, hpos_r, hpos_n, hrEnd, hval, hfs, hfpw, hftbl, hfmic, hfpar, hfrk, hfrm,
      hfMb, hfK, hfn⟩ := h
    set m := d.1.1; set sBase := d.1.2
    set pos := d.2.1; set rEnd := d.2.2.1; set val := d.2.2.2
    have hb := hp.hb; have hM := hp.hM_def
    have hblk_lt : pos / m.b < m.M := div_lt_numBlocks hb hM hpos_n
    have hoff_lt : pos % m.b < m.b := Nat.mod_lt pos (by omega)
    have hmask_lt : s.mem (m.microBase + pos / m.b) < m.P := hp.hmicro_lt _ hblk_lt
    have hti := tbl_idx_lt hmask_lt hoff_lt
    have hmul_b : s.mem (m.microBase + pos / m.b) * m.b ≤ m.P * m.b :=
      Nat.mul_le_mul_right m.b (le_of_lt hmask_lt)
    have hblk_b_le : pos / m.b * m.b + m.b ≤ m.M * m.b := by
      have h1 := Nat.mul_le_mul_right m.b (by omega : pos / m.b + 1 ≤ m.M)
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    try first
      | exact hfmic.of_le (by omega)
      | exact hftbl.of_le (by omega)
      | exact hfs.of_le (by omega)
      | exact hfpw.of_le (by omega)
      | exact hfpar.of_le (by omega)
      | exact hfrk.of_le (by omega)
      | exact hfrm.of_le (by omega)
      | exact hfMb.of_le (by omega)
      | exact hfK.of_le (by omega)
      | exact hp.hpar_disj.2.1
      | exact hp.hpar_disj.2.2
      | omega
  · have hpow_d := hp.hpow_disj
    have hnxt_eq : s.mem (m.tblBase + s.mem (m.microBase + pos / m.b) * m.b + pos % m.b) =
        nextBitVal m.b (s.mem (m.microBase + pos / m.b)) (pos % m.b) :=
      hp.htbl _ hmask_lt _ hoff_lt
    have hp2_eq : Function.update s.mem (sBase + (pos / m.b * m.b +
        s.mem (m.tblBase + s.mem (m.microBase + pos / m.b) * m.b + pos % m.b))) val
        (m.powBase + s.mem (m.tblBase + s.mem (m.microBase + pos / m.b) * m.b + pos % m.b)) =
        2 ^ (s.mem (m.tblBase + s.mem (m.microBase + pos / m.b) * m.b + pos % m.b)) := by
      rw [Function.update_of_ne (by rcases hpow_d.1 with h | h <;> omega)]
      exact hp.hpow _ (by omega)
    rw [hp2_eq, hnxt_eq]
    have hlt_b : nextBitVal m.b (s.mem (m.microBase + pos / m.b)) (pos % m.b) < m.b := by
      rwa [← hnxt_eq]
    exact (bit_sub_two_pow (hp.hP_eq ▸ hmask_lt) hlt_b (nextBitVal_lt_spec hlt_b).2.1).1
  · have hmic_d := hp.hmic_disj; have hpar_d := hp.hpar_disj
    have hrk_d := hp.hrk_disj; have hrm_d := hp.hrm_disj
    have hblk_nn : 0 ≤ pos / m.b := Nat.zero_le _
    refine ⟨fun j => s.mem (m.microBase + j), dsuInv_congr hp.hdsu (fun _ _ => rfl)
      (fun j hj => by
        rw [Function.update_of_ne (by rcases hmic_d.2.1 with h | h <;> omega),
          Function.update_of_ne (by rcases hpar_d.1 with h | h <;> omega)])
      (fun j hj => by
        rw [Function.update_of_ne (by rcases hmic_d.2.2.1 with h | h <;> omega),
          Function.update_of_ne (by rcases hrk_d.1 with h | h <;> omega)])
      (fun j hj => by
        rw [Function.update_of_ne (by rcases hmic_d.2.2.2 with h | h <;> omega),
          Function.update_of_ne (by rcases hrm_d with h | h <;> omega)])⟩
  · exact ⟨fun j => s.mem (m.microBase + j), fun j => s.mem (m.rkBase + j),
      fun j => s.mem (m.rmBase + j), hp.hdsu⟩
  · have hf := dsuFindProg_spec (parBase := m.parBase) (M := m.M) (K := m.K) (u := pos / m.b + 1)
      (s := s) hp.hdsu (by omega)
    dsimp only at hf
    have hr_le : (Memory.spec 0).clientResult s
        (dsuFindProg ((m.parBase, m.M, m.K), pos / m.b + 1)) ≤ m.M :=
      hf.1 ▸ dsuRoot_le hp.hdsu (by omega)
    exact hfrm.of_le (by omega)
  · have hf := dsuFindProg_spec (parBase := m.parBase) (M := m.M) (K := m.K) (u := pos / m.b + 1)
      (s := s) hp.hdsu (by omega)
    dsimp only at hf
    have hr_le : (Memory.spec 0).clientResult s
        (dsuFindProg ((m.parBase, m.M, m.K), pos / m.b + 1)) ≤ m.M :=
      hf.1 ▸ dsuRoot_le hp.hdsu (by omega)
    have hpar_d := hp.hpar_disj.2.2
    have hrm_eq : ((Memory.spec 0).clientState s
        (dsuFindProg ((m.parBase, m.M, m.K), pos / m.b + 1))).mem
        (m.rmBase + (Memory.spec 0).clientResult s
          (dsuFindProg ((m.parBase, m.M, m.K), pos / m.b + 1))) =
        s.mem (m.rmBase + (Memory.spec 0).clientResult s
          (dsuFindProg ((m.parBase, m.M, m.K), pos / m.b + 1))) :=
      hf.2.2.2.1 _ (by rcases hpar_d with h | h <;> omega)
    have hnb_le : s.mem (m.rmBase + (Memory.spec 0).clientResult s
        (dsuFindProg ((m.parBase, m.M, m.K), pos / m.b + 1))) ≤ m.M :=
      hf.1 ▸ hp.hdsu.rm_le (pos / m.b + 1) (by omega)
    rw [hrm_eq]
    exact hfMb.of_le (by have := Nat.mul_le_mul_right m.b hnb_le; omega)
  · unfold paintOneStepWork; dsimp only [m, sBase, pos, rEnd, val] at *
    by_cases h1 : s.mem (d.1.1.tblBase + s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) * d.1.1.b +
        d.2.1 % d.1.1.b) < d.1.1.b
    · simp only [h1, ↓reduceIte]
      by_cases h2 : d.2.1 / d.1.1.b * d.1.1.b +
          s.mem (d.1.1.tblBase + s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) * d.1.1.b +
            d.2.1 % d.1.1.b) ≤ d.2.2.1
      · have h2' : ¬ d.2.2.1 < d.2.1 / d.1.1.b * d.1.1.b +
            s.mem (d.1.1.tblBase + s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) * d.1.1.b +
              d.2.1 % d.1.1.b) := by omega
        simp only [h2, h2', ↓reduceIte]
        have hpow_d := hp.hpow_disj
        have hp2_eq : Function.update s.mem (d.1.2 + (d.2.1 / d.1.1.b * d.1.1.b +
            s.mem (d.1.1.tblBase + s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) * d.1.1.b +
              d.2.1 % d.1.1.b))) d.2.2.2
            (d.1.1.powBase + s.mem (d.1.1.tblBase +
              s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) * d.1.1.b + d.2.1 % d.1.1.b)) =
            s.mem (d.1.1.powBase + s.mem (d.1.1.tblBase +
              s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) * d.1.1.b + d.2.1 % d.1.1.b)) :=
          Function.update_of_ne (by rcases hpow_d.1 with h | h <;> omega) _ _
        rw [hp2_eq]
        by_cases h3 : s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) -
            s.mem (d.1.1.powBase + s.mem (d.1.1.tblBase +
              s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) * d.1.1.b + d.2.1 % d.1.1.b)) = 0
        · simp only [h3, ↓reduceIte]; exact le_rfl
        · simp only [h3, ↓reduceIte]; exact le_rfl
      · have h2' : d.2.2.1 < d.2.1 / d.1.1.b * d.1.1.b +
            s.mem (d.1.1.tblBase + s.mem (d.1.1.microBase + d.2.1 / d.1.1.b) * d.1.1.b +
              d.2.1 % d.1.1.b) := by omega
        simp only [h2, h2', ↓reduceIte]; exact le_rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : d.2.1 / d.1.1.b + 1 < d.1.1.M
      · simp only [h2, ↓reduceIte]; exact le_rfl
      · simp only [h2, ↓reduceIte]; exact le_rfl

private theorem paintOneStepLim_realizes :
    Realizes .exact paintOneStepLim
      (WordEncoding.encode (α := (DSUPaintMeta × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w p s =>
        let m := p.1.1; let sBase := p.1.2
        let pos := p.2.1.1; let rEnd := p.2.2.1; let val := p.2.2.2
        PaintStateInv m sBase s.mem ∧ pos ≤ rEnd ∧ pos < m.n ∧ rEnd < m.n ∧ val ≠ m.n + 1 ∧
        Fits w (sBase + m.n) ∧ Fits w (m.powBase + m.b + 1) ∧
        Fits w (m.tblBase + m.P * m.b) ∧ Fits w (m.microBase + m.M) ∧
        Fits w (m.parBase + m.M + 1) ∧ Fits w (m.rkBase + m.M + 1) ∧
        Fits w (m.rmBase + m.M + 1) ∧ Fits w (m.M * m.b + 1) ∧
        Fits w (m.K + 2) ∧ Fits w (m.n + 1))
      (fun p s => paintOneStepWork (p.1, (p.2.1.1, p.2.2.1, p.2.2.2)) s) := by
  unfold paintOneStepLim
  realize [paintOneStep_realizes]
  all_goals
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
    first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
      | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14
      | exact h15

/-- Exact Word-RAM realization of `paintOneIntervalProg`. -/
theorem paintOneIntervalProg_realizes :
    Realizes .exact paintOneIntervalProg
      (WordEncoding.encode (α := (DSUPaintMeta × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let m := p.1.1; let sBase := p.1.2
        let rEnd := p.2.2.1; let val := p.2.2.2
        PaintStateInv m sBase s.mem ∧ rEnd < m.n ∧ val ≠ m.n + 1 ∧
        Fits w (sBase + m.n) ∧ Fits w (m.powBase + m.b + 1) ∧
        Fits w (m.tblBase + m.P * m.b) ∧ Fits w (m.microBase + m.M) ∧
        Fits w (m.parBase + m.M + 1) ∧ Fits w (m.rkBase + m.M + 1) ∧
        Fits w (m.rmBase + m.M + 1) ∧ Fits w (m.M * m.b + 1) ∧
        Fits w (m.K + 2) ∧ Fits w (2 * m.n + 2))
      paintOneIntervalWork := by
  unfold paintOneIntervalProg
  realize [paintOneStepLim_realizes]
  all_goals
    obtain ⟨hp, hrEnd, hval, hfs, hfpw, hftbl, hfmic, hfpar, hfrk, hfrm,
      hfMb, hfK, hf2n⟩ := h
    try exact hf2n.of_le (by omega)
  · intro _
    refine whileSafe_of_measure_pure
      (guard := fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.1.1 < st.1.2)
      (body := paintOneStepLim) _ w d.1
      (I := fun st t => st.1.2 = d.2.2.1 + 1 ∧ st.2.1 = d.2.2.1 ∧ st.2.2 = d.2.2.2 ∧
        PaintStateInv d.1.1 d.1.2 t.mem)
      (rank := fun st t =>
        if st.1.1 < st.1.2 then
          2 * unpaintedCount d.1.1 d.1.2 t.mem + paintFlag d.1.1 st.1.1 t.mem + 1
        else 0)
      (fun st _ _ hrank => by split_ifs at hrank; omega)
      (fun st t ⟨hrl, hr, hv, hpt⟩ hg => by
        dsimp only
        refine ⟨⟨hpt, by omega, by omega, by omega, by omega, hfs, hfpw, hftbl, hfmic, hfpar,
          hfrk, hfrm, hfMb, hfK, hf2n.of_le (by omega)⟩, ?_⟩
        have hst := paintOneStep_spec (pos := st.1.1) (rEnd := st.2.1) (val := st.2.2) hpt
          (by omega) (by omega) (by omega) (by omega)
        dsimp only at hst
        have hd1 : (d.1.1, d.1.2) = d.1 := rfl
        rw [hd1] at hst
        have hlim_res : (Memory.spec 0).clientResult t (paintOneStepLim (d.1, st)) =
            ((((Memory.spec 0).clientResult t
              (paintOneStep (d.1, (st.1.1, st.2.1, st.2.2)))).1, st.1.2), (st.2.1, st.2.2)) := by
          unfold paintOneStepLim; dsimp only
          rw [clientResult_bind, clientResult_pure, hst.1, hst.2.1]
        have hlim_st : (Memory.spec 0).clientState t (paintOneStepLim (d.1, st)) =
            (Memory.spec 0).clientState t (paintOneStep (d.1, (st.1.1, st.2.1, st.2.2))) := by
          unfold paintOneStepLim; dsimp only; rw [clientState_bind, clientState_pure]
        rw [hlim_res, hlim_st]
        refine ⟨⟨hrl, hr, hv, hst.2.2.2.1⟩, ?_⟩
        dsimp only
        rw [ite_eq_left hg]
        split_ifs with hg1
        · have := hst.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩; omega
        · omega)
      (fuel := 2 * d.1.1.n + 2) (a := ((d.2.1, d.2.2.1 + 1), (d.2.2.1, d.2.2.2)))
      ⟨rfl, rfl, rfl, hp⟩ (by
        dsimp only; split_ifs
        · have := unpaintedCount_le (m := d.1.1) (sBase := d.1.2) (mem := s.mem)
          have : paintFlag d.1.1 d.2.1 s.mem ≤ 1 := by unfold paintFlag; split_ifs <;> omega
          omega
        · omega)

/-- Admissibility of `paintOneIntervalProg`. -/
theorem validHistory_paintOneIntervalProg {w : ℕ} {m : DSUPaintMeta}
    {sBase pos0 rEnd val : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hp : PaintStateInv m sBase s.mem) (hrEnd : rEnd < m.n) (hval : val ≠ m.n + 1)
    (hfval : Fits w val) (hfs : sBase + m.n ≤ s.frontier)
    (hfpw : m.powBase + m.b + 1 ≤ s.frontier) (hftbl : m.tblBase + m.P * m.b ≤ s.frontier)
    (hfmic : m.microBase + m.M ≤ s.frontier) (hfpar : m.parBase + m.M + 1 ≤ s.frontier)
    (hfrk : m.rkBase + m.M + 1 ≤ s.frontier) (hfrm : m.rmBase + m.M + 1 ≤ s.frontier)
    (hfK : Fits w (m.K + 2)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (paintOneIntervalProg ((m, sBase), (pos0, rEnd, val)))) := by
  let g : DSUPaintMeta × ℕ → (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun _ st => st.1.1 < st.1.2
  have haux : ∀ fuel pos t, Memory.WellFormed w t → t.frontier = s.frontier →
      PaintStateInv m sBase t.mem →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (boundedWhile g paintOneStepLim (m, sBase) fuel ((pos, rEnd + 1), (rEnd, val)))) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ fuel ih =>
      intro pos t hwft hfrt hpt
      rw [show boundedWhile g paintOneStepLim (m, sBase) (fuel + 1) ((pos, rEnd + 1), (rEnd, val)) =
        if pos < rEnd + 1 then
          (paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val)))).bind
            (boundedWhile g paintOneStepLim (m, sBase) fuel)
        else pure ((pos, rEnd + 1), (rEnd, val)) from rfl]
      refine validHistory_ite (fun hg => ?_) (fun _ => validHistory_pure _ _ _)
      have hb := hpt.hb; have hM := hpt.hM_def
      have hblk_lt : pos / m.b < m.M := div_lt_numBlocks hb hM (by omega)
      have hoff_lt : pos % m.b < m.b := Nat.mod_lt pos (by omega)
      have hmask_lt : t.mem (m.microBase + pos / m.b) < m.P := hpt.hmicro_lt _ hblk_lt
      have hti := tbl_idx_lt hmask_lt hoff_lt
      have hv_step : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (paintOneStep ((m, sBase), (pos, rEnd, val)))) := by
        unfold paintOneStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite (fun hnxt_lt => ?_) (fun _ => ?_)
        · refine validHistory_ite (fun hcell_le => ?_) (fun _ => validHistory_pure _ _ _)
          refine validHistory_write_bind (by omega) hfval ?_
          refine validHistory_read_bind (by dsimp only; omega) ?_
          refine validHistory_write_bind (by dsimp only; omega)
            ((hwft.mem_fits (m.microBase + pos / m.b)).of_le (Nat.sub_le _ _)) ?_
          refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
          set nxtV := t.mem (m.tblBase + t.mem (m.microBase + pos / m.b) * m.b + pos % m.b)
          set cellV := pos / m.b * m.b + nxtV
          set p2V := (Function.update t.mem (sBase + cellV) val) (m.powBase + nxtV)
          set tM : Memory.State :=
            ⟨Function.update (Function.update t.mem (sBase + cellV) val)
              (m.microBase + pos / m.b) (t.mem (m.microBase + pos / m.b) - p2V), t.frontier⟩
          have hwfM : Memory.WellFormed w tM := by
            refine ⟨hwft.frontier_fits, fun addr => ?_⟩
            dsimp only [tM]
            by_cases h1 : addr = m.microBase + pos / m.b
            · rw [h1, Function.update_self]
              exact (hwft.mem_fits (m.microBase + pos / m.b)).of_le (Nat.sub_le _ _)
            · rw [Function.update_of_ne h1]
              by_cases h2 : addr = sBase + cellV
              · rw [h2, Function.update_self]; exact hfval
              · rw [Function.update_of_ne h2]; exact hwft.mem_fits addr
          have hmic_d := hpt.hmic_disj; have hpar_d := hpt.hpar_disj
          have hrk_d := hpt.hrk_disj; have hrm_d := hpt.hrm_disj
          have hcell_lt : cellV < m.n := by omega
          have hblk_nn : 0 ≤ pos / m.b := Nat.zero_le _
          have hdsuM : DSUInv m.M m.K (fun j => t.mem (m.microBase + j))
              (fun j => tM.mem (m.parBase + j)) (fun j => tM.mem (m.rkBase + j))
              (fun j => tM.mem (m.rmBase + j)) :=
            dsuInv_congr hpt.hdsu (fun _ _ => rfl)
              (fun j hj => by
                dsimp only [tM]
                rw [Function.update_of_ne (by rcases hmic_d.2.1 with h | h <;> omega),
                  Function.update_of_ne (by rcases hpar_d.1 with h | h <;> omega)])
              (fun j hj => by
                dsimp only [tM]
                rw [Function.update_of_ne (by rcases hmic_d.2.2.1 with h | h <;> omega),
                  Function.update_of_ne (by rcases hrk_d.1 with h | h <;> omega)])
              (fun j hj => by
                dsimp only [tM]
                rw [Function.update_of_ne (by rcases hmic_d.2.2.2 with h | h <;> omega),
                  Function.update_of_ne (by rcases hrm_d with h | h <;> omega)])
          have hv_u := validHistory_dsuUnionNextProg hwfM hblk_lt hdsuM hpt.hpar_disj.2.1
            hpt.hpar_disj.2.2 (by dsimp only [tM]; omega) (by dsimp only [tM]; omega)
            (by dsimp only [tM]; omega) hfK
          exact validHistory_bind_step hv_u (validHistory_pure _ _ _)
        · refine validHistory_ite (fun hblk1 => ?_) (fun _ => validHistory_pure _ _ _)
          have hv_f := validHistory_dsuFindProg (u := pos / m.b + 1) hwft hpt.hdsu
            (by omega) (by omega)
          refine validHistory_bind_step hv_f ?_
          have hf := dsuFindProg_spec (parBase := m.parBase) (M := m.M) (K := m.K)
            (u := pos / m.b + 1) (s := t) hpt.hdsu (by omega)
          dsimp only at hf
          have hr_le : (Memory.spec 0).clientResult t
              (dsuFindProg ((m.parBase, m.M, m.K), pos / m.b + 1)) ≤ m.M :=
            hf.1 ▸ dsuRoot_le hpt.hdsu (by omega)
          rw [clientState_width, clientResult_width]
          exact validHistory_read_bind (by rw [hf.2.2.2.2.1]; omega) (validHistory_pure _ _ _)
      have hv_lim : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val))))) := by
        unfold paintOneStepLim; dsimp only
        exact validHistory_bind_step hv_step (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_lim ?_
      rw [clientState_width, clientResult_width]
      have hwft' : Memory.WellFormed w
          ((Memory.spec 0).clientState t
            (paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val))))) := by
        have h := wellFormed_clientState hwft hv_lim; rwa [clientState_width] at h
      have hst := paintOneStep_spec (pos := pos) hpt (by omega) (by omega) hrEnd hval
      dsimp only at hst
      have hlim_res : (Memory.spec 0).clientResult t
          (paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val)))) =
          ((((Memory.spec 0).clientResult t (paintOneStep ((m, sBase), (pos, rEnd, val)))).1,
            rEnd + 1), (rEnd, val)) := by
        unfold paintOneStepLim; dsimp only
        rw [clientResult_bind, clientResult_pure, hst.1, hst.2.1]
      have hlim_st : (Memory.spec 0).clientState t
          (paintOneStepLim ((m, sBase), ((pos, rEnd + 1), (rEnd, val)))) =
          (Memory.spec 0).clientState t (paintOneStep ((m, sBase), (pos, rEnd, val))) := by
        unfold paintOneStepLim; dsimp only; rw [clientState_bind, clientState_pure]
      rw [hlim_res, hlim_st]
      rw [hlim_st] at hwft'
      exact ih _ _ hwft' (hst.2.2.2.2.2.2.1.trans hfrt) hst.2.2.2.1
  unfold paintOneIntervalProg
  exact validHistory_bind_step (haux (2 * m.n + 2) pos0 s hwf rfl hp) (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
