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

public import Papers.arxiv_1810_02099.WordRAM.DSUPaintOne

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-Sequence `O(n + cnt)` Micro-Macro DSU Interval Painter (`DSUPaint`)

Implements `dsuPaintProg`, which initializes the micro-block lookup table and macro-block DSU and
paints a sequence of period-sorted runs `[l_j, r_j + 1 - 2 * p_j]` in strict `O(n + cnt)` Word-RAM
time.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-- One outer iteration of `dsuPaintProg`: reads the `j`-th sorted run and paints its
unpainted square-start positions with `2 * per`. -/
def paintAllStep (p : (DSUPaintArgs × DSUPaintMeta) × ℕ) : Memory.Prog ℕ := do
  let a := p.1.1; let m := p.1.2; let j := p.2
  let idx ← Memory.read (a.ordBase + j)
  let l ← Memory.read (a.outLBase + idx)
  let r ← Memory.read (a.outRBase + idx)
  let per ← Memory.read (a.outPBase + idx)
  let rEnd := r + 1 - 2 * per
  paintOneIntervalProg ((m, a.sBase), (l, rEnd, 2 * per))
  pure (j + 1)

private def dsuPaintInit1Prog (p : DSUPaintArgs × DSUPaintMeta) : Memory.Prog Unit := do
  let m := p.2
  rmqFillPowProg (m.powBase, m.b + 1)
  buildNextBitProg ((m.powBase, m.tblBase, m.b), m.P)
  fillRange ((m.microBase, m.P - 1), m.M)
  initIdRangeProg (m.parBase, m.M + 1)
  pure ()

private def dsuPaintInit2Prog (p : DSUPaintArgs × DSUPaintMeta) : Memory.Prog Unit := do
  let a := p.1; let m := p.2
  fillRange ((m.rkBase, 0), m.M + 1)
  initIdRangeProg (m.rmBase, m.M + 1)
  fillRange ((a.sBase, a.n + 1), a.n)
  pure ()

private def dsuPaintInitProg (p : DSUPaintArgs × DSUPaintMeta) : Memory.Prog Unit := do
  dsuPaintInit1Prog p
  dsuPaintInit2Prog p
  pure ()

private def dsuPaintLoopProg (p : DSUPaintArgs × DSUPaintMeta) : Memory.Prog Unit := do
  let _ ← iterate paintAllStep p p.1.cnt 0
  pure ()

private def dsuPaintBodyProg (p : DSUPaintArgs × (ℕ × ℕ × ℕ × ℕ)) : Memory.Prog Unit := do
  let a := p.1
  let b := p.2.1; let M := p.2.2.1; let K := p.2.2.2.1; let P := p.2.2.2.2
  let powBase := a.wsBase
  let tblBase := powBase + (b + 1)
  let microBase := tblBase + P * b
  let parBase := microBase + M
  let rkBase := parBase + (M + 1)
  let rmBase := rkBase + (M + 1)
  let m : DSUPaintMeta := ⟨a.n, b, M, K, P, powBase, tblBase, microBase, parBase, rkBase, rmBase⟩
  dsuPaintInitProg (a, m)
  dsuPaintLoopProg (a, m)
  pure ()

/-- Full deterministic `O(n + cnt)` micro-macro interval painter computing `S[0..n)` from runs
sorted by nondecreasing period `outP`. -/
def dsuPaintProg (a : DSUPaintArgs) : Memory.Prog Unit := do
  let lgN ← natLogProg a.n
  let b := if lgN / 6 = 0 then 1 else lgN / 6
  let M := (a.n - 1) / b + 1
  let lgM ← natLogProg M
  let K := lgM + 1
  let P ← rmqPow2Prog (a.wsBase, b)
  dsuPaintBodyProg (a, (b, M, K, P))

/-- Validity bundle for `dsuPaintProg`: positive length, pairwise disjoint input/output/workspace
buffers, valid sorted run indices, and well-formed run intervals `[l, r]` of period `p`. -/
structure DSUPaintValid (a : DSUPaintArgs) (mem : ℕ → ℕ) : Prop where
  /-- String length is positive. -/
  hn : 1 ≤ a.n
  /-- `outL` and `S` are disjoint. -/
  outL_s : Disj a.outLBase a.cnt a.sBase a.n
  /-- `outL` and scratch workspace are disjoint. -/
  outL_ws : Disj a.outLBase a.cnt a.wsBase (dsuPaintWsSize a.n)
  /-- `outR` and `S` are disjoint. -/
  outR_s : Disj a.outRBase a.cnt a.sBase a.n
  /-- `outR` and scratch workspace are disjoint. -/
  outR_ws : Disj a.outRBase a.cnt a.wsBase (dsuPaintWsSize a.n)
  /-- `outP` and `S` are disjoint. -/
  outP_s : Disj a.outPBase a.cnt a.sBase a.n
  /-- `outP` and scratch workspace are disjoint. -/
  outP_ws : Disj a.outPBase a.cnt a.wsBase (dsuPaintWsSize a.n)
  /-- `ord` and `S` are disjoint. -/
  ord_s : Disj a.ordBase a.cnt a.sBase a.n
  /-- `ord` and scratch workspace are disjoint. -/
  ord_ws : Disj a.ordBase a.cnt a.wsBase (dsuPaintWsSize a.n)
  /-- `S` and scratch workspace are disjoint. -/
  s_ws : Disj a.sBase a.n a.wsBase (dsuPaintWsSize a.n)
  /-- Every entry of `ord[0..cnt)` is a valid run index `< cnt`. -/
  ord_lt : ∀ j < a.cnt, mem (a.ordBase + j) < a.cnt
  /-- `ord` sorts runs in nondecreasing order of period `outP`. -/
  ord_mono : ∀ j₁ j₂, j₁ < j₂ → j₂ < a.cnt →
    mem (a.outPBase + mem (a.ordBase + j₁)) ≤ mem (a.outPBase + mem (a.ordBase + j₂))
  /-- Every run `idx < cnt` has `1 ≤ p`, `2 * p ≤ r - l + 1`, and `r < n`. -/
  run_valid : ∀ idx < a.cnt,
    1 ≤ mem (a.outPBase + idx) ∧
    mem (a.outLBase + idx) + 2 * mem (a.outPBase + idx) ≤ mem (a.outRBase + idx) + 1 ∧
    mem (a.outRBase + idx) < a.n

private def dsuMetaOf (a : DSUPaintArgs) : DSUPaintMeta :=
  let b := rmqBlockSize a.n
  let M := rmqNumBlocks a.n
  let K := rmqLevels a.n
  let P := 2 ^ b
  let powBase := a.wsBase
  let tblBase := powBase + (b + 1)
  let microBase := tblBase + P * b
  let parBase := microBase + M
  let rkBase := parBase + (M + 1)
  let rmBase := rkBase + (M + 1)
  ⟨a.n, b, M, K, P, powBase, tblBase, microBase, parBase, rkBase, rmBase⟩

private theorem dsuMetaOf_bounds {a : DSUPaintArgs} (hn : 1 ≤ a.n) :
    let m := dsuMetaOf a
    1 ≤ m.b ∧ m.b ≤ m.n ∧ 1 ≤ m.M ∧ m.M ≤ m.n ∧ m.M = (m.n - 1) / m.b + 1 ∧
    Nat.log 2 (m.M + 1) ≤ m.K ∧ m.P = 2 ^ m.b ∧
    m.P * m.b ≤ a.n + 4 ∧ m.M * m.K ≤ 24 * a.n ∧ m.K ≤ a.n + 1 ∧
    m.rmBase + (m.M + 1) ≤ a.wsBase + dsuPaintWsSize a.n ∧
    m.M * m.b ≤ 2 * a.n := by
  dsimp only [dsuMetaOf]
  have hb := rmqBlockSize_pos a.n
  have hbn := rmqBlockSize_le hn
  have ⟨hM1, hMn, _, _, hMb⟩ := rmqNumBlocks_bounds hn
  have hPb := two_pow_blk_mul_le hn
  have hKM := rmqLevels_mul_numBlocks_le hn
  have hK_le : rmqLevels a.n ≤ a.n + 1 :=
    le_trans (rmqLevels_le_numBlocks hn) (by omega)
  have hK_ge : Nat.log 2 (rmqNumBlocks a.n + 1) ≤ rmqLevels a.n :=
    log_rmqNumBlocks_succ_le_rmqLevels hn
  have hws_eq : dsuPaintWsSize a.n = 8 * a.n + 16 := rfl
  refine ⟨hb, hbn, hM1, hMn, rfl, hK_ge, rfl, hPb, by rw [Nat.mul_comm]; exact hKM, hK_le,
    by omega, hMb⟩

private theorem dsuMetaOf_core_bounds {a : DSUPaintArgs} (hn : 1 ≤ a.n) :
    let m := dsuMetaOf a
    1 ≤ m.b ∧ m.b ≤ a.n ∧ 1 ≤ m.M ∧ m.M ≤ a.n ∧ m.P * m.b ≤ a.n + 4 ∧
      m.rmBase + (m.M + 1) ≤ a.wsBase + dsuPaintWsSize a.n ∧ m.P ≤ a.n + 4 := by
  have hmb := dsuMetaOf_bounds hn; dsimp only at hmb
  exact ⟨hmb.1, hmb.2.1, hmb.2.2.1, hmb.2.2.2.1, hmb.2.2.2.2.2.2.2.1,
    hmb.2.2.2.2.2.2.2.2.2.2.1, le_trans (Nat.le_mul_of_pos_right _ hmb.1) hmb.2.2.2.2.2.2.2.1⟩

private theorem dsuMetaOf_two_pow_succ_le {a : DSUPaintArgs} (hn : 1 ≤ a.n) :
    2 ^ ((dsuMetaOf a).b + 1) ≤ dsuPaintWsSize a.n := by
  have hmb := dsuMetaOf_bounds hn
  have h1 : 2 ^ (dsuMetaOf a).b ≤ 2 ^ (dsuMetaOf a).b * (dsuMetaOf a).b :=
    Nat.le_mul_of_pos_right _ hmb.1
  have h2 : (dsuMetaOf a).P * (dsuMetaOf a).b ≤ a.n + 4 := hmb.2.2.2.2.2.2.2.1
  rw [hmb.2.2.2.2.2.2.1] at h2
  rw [Nat.pow_succ]
  have hws_eq : dsuPaintWsSize a.n = 8 * a.n + 16 := rfl
  omega

private theorem dsuPaintInitProg_spec {a : DSUPaintArgs} {s : Memory.State}
    (hn : 1 ≤ a.n) (hsws : Disj a.sBase a.n a.wsBase (dsuPaintWsSize a.n)) :
    let m := dsuMetaOf a
    let s7 := (Memory.spec 0).clientState s (dsuPaintInitProg (a, m))
    PaintStateInv m a.sBase s7.mem ∧
    (∀ i < a.n, s7.mem (a.sBase + i) = a.n + 1) ∧
    (∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → s7.mem addr = s.mem addr) ∧
    s7.frontier = s.frontier ∧
    memDsuPot m s7 = (m.M + 1) * m.K ∧
    memoryCost (dsuPaintInitProg (a, m)) s ≤ 10 * a.n + 26 := by
  have hmb := dsuMetaOf_bounds hn
  set m := dsuMetaOf a
  obtain ⟨hmb_b1, hmb_bn, hmb_M1, hmb_Mn, hmb_Pb, hbd_end, hP_le⟩ := dsuMetaOf_core_bounds hn
  set s1 := (Memory.spec 0).clientState s (rmqFillPowProg (m.powBase, m.b + 1))
  have h1 := rmqFillPowProg_spec m.powBase (m.b + 1) s; dsimp only at h1
  set s2 := (Memory.spec 0).clientState s1 (buildNextBitProg ((m.powBase, m.tblBase, m.b), m.P))
  have h2 := buildNextBitProg_spec (powBase := m.powBase) (tblBase := m.tblBase) (b := m.b)
    (P := m.P) (s := s1) hmb.1 (Or.inl (by dsimp [m, dsuMetaOf]; omega))
    (fun r hr => h1.1 r (by omega)); dsimp only at h2
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((m.microBase, m.P - 1), m.M))
  have h3 := fillRange_spec m.microBase (m.P - 1) m.M s2; dsimp only at h3
  set s4 := (Memory.spec 0).clientState s3 (initIdRangeProg (m.parBase, m.M + 1))
  have h4 := initIdRangeProg_spec m.parBase (m.M + 1) s3; dsimp only at h4
  set s5 := (Memory.spec 0).clientState s4 (fillRange ((m.rkBase, 0), m.M + 1))
  have h5 := fillRange_spec m.rkBase 0 (m.M + 1) s4; dsimp only at h5
  set s6 := (Memory.spec 0).clientState s5 (initIdRangeProg (m.rmBase, m.M + 1))
  have h6 := initIdRangeProg_spec m.rmBase (m.M + 1) s5; dsimp only at h6
  set s7 := (Memory.spec 0).clientState s6 (fillRange ((a.sBase, a.n + 1), a.n))
  have h7 := fillRange_spec a.sBase (a.n + 1) a.n s6; dsimp only at h7
  have hs7_eq : (Memory.spec 0).clientState s (dsuPaintInitProg (a, m)) = s7 := by
    unfold dsuPaintInitProg dsuPaintInit1Prog dsuPaintInit2Prog; dsimp only
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure, clientState_pure]
  have hs7_pres : ∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → s7.mem addr = s.mem addr :=
    fun addr ha1 ha2 => by
      rw [h7.2 addr ha1, h6.2.1 addr (by dsimp [m, dsuMetaOf] at *; omega),
        h5.2 addr (by dsimp [m, dsuMetaOf] at *; omega),
        h4.2.1 addr (by dsimp [m, dsuMetaOf] at *; omega),
        h3.2 addr (by dsimp [m, dsuMetaOf] at *; omega),
        h2.2.1 addr (by dsimp [m, dsuMetaOf] at *; omega),
        h1.2.1 addr (by dsimp [m, dsuMetaOf] at *; omega)]
  have hs7_fr : s7.frontier = s.frontier :=
    (frontier_fillRange _ _ _ _).trans (h6.2.2.1.trans ((frontier_fillRange _ _ _ _).trans
      (h4.2.2.1.trans ((frontier_fillRange _ _ _ _).trans (h2.2.2.1.trans h1.2.2.1)))))
  have hs7_S : ∀ i < m.n, s7.mem (a.sBase + i) = m.n + 1 := fun i hi => h7.1 i hi
  have hs7_mic : ∀ j < m.M, s7.mem (m.microBase + j) = m.P - 1 := fun j hj => by
    rw [h7.2 _ (by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega),
      h6.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega),
      h5.2 _ (by dsimp [m, dsuMetaOf] at *; omega),
      h4.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega), h3.1 j hj]
  have hs7_par : ∀ j ≤ m.M, s7.mem (m.parBase + j) = j := fun j hj => by
    rw [h7.2 _ (by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega),
      h6.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega),
      h5.2 _ (by dsimp [m, dsuMetaOf] at *; omega),
      h4.1 j (by omega)]
  have hs7_rk : ∀ j ≤ m.M, s7.mem (m.rkBase + j) = 0 := fun j hj => by
    rw [h7.2 _ (by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega),
      h6.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega), h5.1 j (by omega)]
  have hs7_rm : ∀ j ≤ m.M, s7.mem (m.rmBase + j) = j := fun j hj => by
    rw [h7.2 _ (by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega),
      h6.1 j (by omega)]
  have hP_ge2 : 2 ≤ m.P := by
    rw [hmb.2.2.2.2.2.2.1]
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hmb.1
  have hp7 : PaintStateInv m a.sBase s7.mem := by
    refine ⟨hn, hmb.1, hmb.2.1, hmb.2.2.1, hmb.2.2.2.1, hmb.2.2.2.2.1, hmb.2.2.2.2.2.1,
      hmb.2.2.2.2.2.2.1,
      ⟨by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega,
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega), Or.inl (by dsimp [m, dsuMetaOf] at *; omega),
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega), Or.inl (by dsimp [m, dsuMetaOf] at *; omega),
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega)⟩,
      ⟨by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega,
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega), Or.inl (by dsimp [m, dsuMetaOf] at *; omega),
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega),
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega)⟩,
      ⟨by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega,
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega), Or.inl (by dsimp [m, dsuMetaOf] at *; omega),
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega)⟩,
      ⟨by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega,
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega),
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega)⟩,
      ⟨by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega,
       Or.inl (by dsimp [m, dsuMetaOf] at *; omega)⟩,
      by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega,
      fun r hr => by
        rw [h7.2 _ (by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega),
          h6.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega),
          h5.2 _ (by dsimp [m, dsuMetaOf] at *; omega),
          h4.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega),
          h3.2 _ (by dsimp [m, dsuMetaOf] at *; omega),
          h2.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega), h1.1 r (by omega)],
      fun mk hmk of hof => by
        have hti := tbl_idx_lt hmk hof
        rw [h7.2 _ (by dsimp [m, dsuMetaOf] at *; rcases hsws with h | h <;> omega),
          h6.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega),
          h5.2 _ (by dsimp [m, dsuMetaOf] at *; omega),
          h4.2.1 _ (by dsimp [m, dsuMetaOf] at *; omega),
          h3.2 _ (by dsimp [m, dsuMetaOf] at *; omega),
          h2.1 mk hmk of hof],
      fun j hj => by rw [hs7_mic j hj]; omega,
      fun i hi => by
        rw [hs7_S i hi, hs7_mic (i / m.b) (div_lt_numBlocks hmb.1 hmb.2.2.2.2.1 hi),
          hmb.2.2.2.2.2.2.1]
        have hbit := bit_two_pow_sub_one (Nat.mod_lt i (lt_of_lt_of_le Nat.zero_lt_one hmb.1))
        exact iff_of_true hbit rfl,
      dsuInv_congr (dsuInv_init m.M m.K (fun _ => m.P - 1) (fun _ _ => by omega))
        hs7_mic hs7_par hs7_rk hs7_rm⟩
  have hmc : memoryCost (dsuPaintInitProg (a, m)) s ≤ 10 * a.n + 26 := by
    have hs1_def : (Memory.spec 0).clientState s (rmqFillPowProg (m.powBase, m.b + 1)) = s1 := rfl
    have hs2_def : (Memory.spec 0).clientState s1
        (buildNextBitProg ((m.powBase, m.tblBase, m.b), m.P)) = s2 := rfl
    have hs3_def : (Memory.spec 0).clientState s2
        (fillRange ((m.microBase, m.P - 1), m.M)) = s3 := rfl
    have hs4_def : (Memory.spec 0).clientState s3 (initIdRangeProg (m.parBase, m.M + 1)) = s4 := rfl
    have hs5_def : (Memory.spec 0).clientState s4
        (fillRange ((m.rkBase, 0), m.M + 1)) = s5 := rfl
    have hs6_def : (Memory.spec 0).clientState s5 (initIdRangeProg (m.rmBase, m.M + 1)) = s6 := rfl
    unfold dsuPaintInitProg dsuPaintInit1Prog dsuPaintInit2Prog; dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_pure, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure, hs1_def, hs2_def, hs3_def, hs4_def,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_pure, memoryCost_pure, hs5_def, hs6_def]
    have hc1 := h1.2.2.2
    have hc2 := h2.2.2.2
    have hc3 := memoryCost_fillRange_le m.microBase (m.P - 1) m.M s2
    have hc4 := h4.2.2.2
    have hc5 := memoryCost_fillRange_le m.rkBase 0 (m.M + 1) s4
    have hc6 := h6.2.2.2
    have hc7 := memoryCost_fillRange_le a.sBase (a.n + 1) a.n s6
    have hMn : m.M ≤ a.n := hmb.2.2.2.1
    have hbn : m.b ≤ a.n := hmb.2.1
    have hPb : m.P * m.b ≤ a.n + 4 := hmb.2.2.2.2.2.2.2.1
    omega
  dsimp only
  rw [hs7_eq]
  exact ⟨hp7, hs7_S, hs7_pres, hs7_fr, dsuPot_init hs7_par hs7_rk, hmc⟩

private theorem dsuPaint_read_eqs {a : DSUPaintArgs} {s t : Memory.State} {j : ℕ}
    (hv : DSUPaintValid a s.mem) (hj : j < a.cnt)
    (hpres : ∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → t.mem addr = s.mem addr) :
    let idx := s.mem (a.ordBase + j)
    idx < a.cnt ∧
    t.mem (a.ordBase + j) = idx ∧
    t.mem (a.outLBase + idx) = s.mem (a.outLBase + idx) ∧
    t.mem (a.outRBase + idx) = s.mem (a.outRBase + idx) ∧
    t.mem (a.outPBase + idx) = s.mem (a.outPBase + idx) := by
  have hoLs := hv.outL_s; have hoLw := hv.outL_ws
  have hoRs := hv.outR_s; have hoRw := hv.outR_ws
  have hoPs := hv.outP_s; have hoPw := hv.outP_ws
  have horS := hv.ord_s; have horW := hv.ord_ws
  have hidx := hv.ord_lt j hj
  exact ⟨hidx,
    hpres _ (by rcases horS with h | h <;> omega) (by rcases horW with h | h <;> omega),
    hpres _ (by rcases hoLs with h | h <;> omega) (by rcases hoLw with h | h <;> omega),
    hpres _ (by rcases hoRs with h | h <;> omega) (by rcases hoRw with h | h <;> omega),
    hpres _ (by rcases hoPs with h | h <;> omega) (by rcases hoPw with h | h <;> omega)⟩

private theorem paintAllStep_exec {a : DSUPaintArgs} {m : DSUPaintMeta} {s t : Memory.State}
    {j : ℕ} (hord_eq : t.mem (a.ordBase + j) = s.mem (a.ordBase + j))
    (hl_eq : t.mem (a.outLBase + s.mem (a.ordBase + j)) =
      s.mem (a.outLBase + s.mem (a.ordBase + j)))
    (hr_eq : t.mem (a.outRBase + s.mem (a.ordBase + j)) =
      s.mem (a.outRBase + s.mem (a.ordBase + j)))
    (hp_eq : t.mem (a.outPBase + s.mem (a.ordBase + j)) =
      s.mem (a.outPBase + s.mem (a.ordBase + j))) :
    let idx := s.mem (a.ordBase + j)
    (Memory.spec 0).clientResult t (paintAllStep ((a, m), j)) = j + 1 ∧
    (Memory.spec 0).clientState t (paintAllStep ((a, m), j)) =
      (Memory.spec 0).clientState t (paintOneIntervalProg
        ((m, a.sBase), (s.mem (a.outLBase + idx),
          s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx),
          2 * s.mem (a.outPBase + idx)))) := by
  unfold paintAllStep; dsimp only
  refine ⟨?_, ?_⟩
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, clientResult_bind, clientResult_pure]
  · rw [clientState_bind_read, hord_eq, clientState_bind_read, hl_eq,
      clientState_bind_read, hr_eq, clientState_bind_read, hp_eq,
      clientState_bind, clientState_pure]

/-- Functional specification and deterministic `O(n + cnt)` memory-cost bound of `dsuPaintProg`. -/
theorem dsuPaintProg_spec {a : DSUPaintArgs} {s : Memory.State} (hv : DSUPaintValid a s.mem) :
    let s' := (Memory.spec 0).clientState s (dsuPaintProg a)
    (∀ i < a.n,
      ((∃ j < a.cnt,
          let idx := s.mem (a.ordBase + j)
          s.mem (a.outLBase + idx) ≤ i ∧
          i + 2 * s.mem (a.outPBase + idx) ≤ s.mem (a.outRBase + idx) + 1) →
        ∃ j₀ < a.cnt,
          let idx0 := s.mem (a.ordBase + j₀)
          s.mem (a.outLBase + idx0) ≤ i ∧
          i + 2 * s.mem (a.outPBase + idx0) ≤ s.mem (a.outRBase + idx0) + 1 ∧
          s'.mem (a.sBase + i) = 2 * s.mem (a.outPBase + idx0) ∧
          ∀ j < a.cnt,
            let idx := s.mem (a.ordBase + j)
            s.mem (a.outLBase + idx) ≤ i →
            i + 2 * s.mem (a.outPBase + idx) ≤ s.mem (a.outRBase + idx) + 1 →
            s'.mem (a.sBase + i) ≤ 2 * s.mem (a.outPBase + idx)) ∧
      ((¬ ∃ j < a.cnt,
          let idx := s.mem (a.ordBase + j)
          s.mem (a.outLBase + idx) ≤ i ∧
          i + 2 * s.mem (a.outPBase + idx) ≤ s.mem (a.outRBase + idx) + 1) →
        s'.mem (a.sBase + i) = a.n + 1)) ∧
    (∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (dsuPaintProg a) s ≤ 130 * a.n + 15 * a.cnt + 60 := by
  have hn := hv.hn
  have hmb := dsuMetaOf_bounds hn
  set m := dsuMetaOf a
  obtain ⟨hmb_b1, hmb_bn, hmb_M1, hmb_Mn, hmb_Pb, hbd_end, hP_le⟩ := dsuMetaOf_core_bounds hn
  have hoLs := hv.outL_s; have hoLw := hv.outL_ws
  have hoRs := hv.outR_s; have hoRw := hv.outR_ws
  have hoPs := hv.outP_s; have hoPw := hv.outP_ws
  have horS := hv.ord_s; have horW := hv.ord_ws
  set s7 := (Memory.spec 0).clientState s (dsuPaintInitProg (a, m))
  have ⟨hp7, hs7_S, hs7_pres, hs7_fr, hpot7, hmc7⟩ := dsuPaintInitProg_spec (s := s) hn hv.s_ws
  let covers : ℕ → ℕ → Prop := fun j i =>
    let idx := s.mem (a.ordBase + j)
    s.mem (a.outLBase + idx) ≤ i ∧
    i + 2 * s.mem (a.outPBase + idx) ≤ s.mem (a.outRBase + idx) + 1
  have hloop : ∀ rem j t, j + rem = a.cnt →
      PaintStateInv m a.sBase t.mem →
      (∀ i < a.n,
        ((∃ j' < j, covers j' i) →
          ∃ j₀ < j, covers j₀ i ∧
            t.mem (a.sBase + i) = 2 * s.mem (a.outPBase + s.mem (a.ordBase + j₀)) ∧
            ∀ j' < j, covers j' i →
              t.mem (a.sBase + i) ≤ 2 * s.mem (a.outPBase + s.mem (a.ordBase + j'))) ∧
        ((¬ ∃ j' < j, covers j' i) → t.mem (a.sBase + i) = a.n + 1)) →
      (∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
        (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → t.mem addr = s.mem addr) →
      t.frontier = s.frontier →
      let t' := (Memory.spec 0).clientState t (iterate paintAllStep (a, m) rem j)
      (∀ i < a.n,
        ((∃ j' < a.cnt, covers j' i) →
          ∃ j₀ < a.cnt, covers j₀ i ∧
            t'.mem (a.sBase + i) = 2 * s.mem (a.outPBase + s.mem (a.ordBase + j₀)) ∧
            ∀ j' < a.cnt, covers j' i →
              t'.mem (a.sBase + i) ≤ 2 * s.mem (a.outPBase + s.mem (a.ordBase + j'))) ∧
        ((¬ ∃ j' < a.cnt, covers j' i) → t'.mem (a.sBase + i) = a.n + 1)) ∧
      (∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
        (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → t'.mem addr = s.mem addr) ∧
      t'.frontier = s.frontier ∧
      memoryCost (iterate paintAllStep (a, m) rem j) t ≤
        25 * unpaintedCount m a.sBase t.mem + 3 * memDsuPot m t + 14 * rem := by
    intro rem; induction rem with
    | zero =>
      intro j t hsum _ hcov hpres hfr
      have hj : j = a.cnt := by omega
      subst hj
      simp only [iterate, memoryCost_pure]
      exact ⟨hcov, hpres, hfr, Nat.zero_le _⟩
    | succ rem ih =>
      intro j t hsum hpt hcov hpres hfr
      have hj_lt : j < a.cnt := by omega
      set idx := s.mem (a.ordBase + j)
      have ⟨hidx_lt, hord_eq, hl_eq, hr_eq, hp_eq⟩ := dsuPaint_read_eqs hv hj_lt hpres
      have ⟨hp1, hlrp, hr_lt⟩ := hv.run_valid idx hidx_lt
      have hpi := paintOneIntervalProg_spec (m := m) (sBase := a.sBase)
        (pos0 := s.mem (a.outLBase + idx))
        (rEnd := s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx))
        (val := 2 * s.mem (a.outPBase + idx)) (s := t) hpt
        (by dsimp [m, dsuMetaOf]; omega) (by dsimp [m, dsuMetaOf]; omega)
      dsimp only at hpi
      have ⟨hstep_res, hstep_st⟩ := paintAllStep_exec (m := m) hord_eq hl_eq hr_eq hp_eq
      have hstep_mc : memoryCost (paintAllStep ((a, m), j)) t ≤
          25 * (unpaintedCount m a.sBase t.mem -
                unpaintedCount m a.sBase
                  ((Memory.spec 0).clientState t (paintAllStep ((a, m), j))).mem) +
          3 * (memDsuPot m t -
                memDsuPot m ((Memory.spec 0).clientState t (paintAllStep ((a, m), j)))) + 14 := by
        rw [hstep_st]
        unfold paintAllStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hord_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hl_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hr_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hp_eq,
          memoryCost_bind', memoryCost_pure]
        have := hpi.2.2.2.2.2.2.1; dsimp only [idx] at this ⊢; omega
      set t1 := (Memory.spec 0).clientState t (paintAllStep ((a, m), j))
      have hpt1 : PaintStateInv m a.sBase t1.mem := hstep_st ▸ hpi.1
      have hcov1 : ∀ i < a.n,
          ((∃ j' < j + 1, covers j' i) →
            ∃ j₀ < j + 1, covers j₀ i ∧
              t1.mem (a.sBase + i) = 2 * s.mem (a.outPBase + s.mem (a.ordBase + j₀)) ∧
              ∀ j' < j + 1, covers j' i →
                t1.mem (a.sBase + i) ≤ 2 * s.mem (a.outPBase + s.mem (a.ordBase + j'))) ∧
          ((¬ ∃ j' < j + 1, covers j' i) → t1.mem (a.sBase + i) = a.n + 1) := by
        intro i hi
        have hS1 : t1.mem (a.sBase + i) =
            if s.mem (a.outLBase + idx) ≤ i ∧
               i ≤ s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx) ∧
               t.mem (a.sBase + i) = a.n + 1 then 2 * s.mem (a.outPBase + idx)
            else t.mem (a.sBase + i) := hstep_st ▸ hpi.2.1 i hi
        constructor
        · rintro ⟨j', hj', hcj'⟩
          by_cases hex : ∃ j₁ < j, covers j₁ i
          · obtain ⟨j₀, hj₀, hcj₀, heq₀, hmin₀⟩ := (hcov i hi).1 hex
            have hidx0_lt := hv.ord_lt j₀ (by omega)
            have hval0_lt : 2 * s.mem (a.outPBase + s.mem (a.ordBase + j₀)) < a.n + 1 := by
              have ⟨_, h2p, hr0⟩ := hv.run_valid _ hidx0_lt; omega
            have hteq : t1.mem (a.sBase + i) = t.mem (a.sBase + i) := by
              rw [hS1]; split_ifs with hcond
              · omega
              · rfl
            refine ⟨j₀, by omega, hcj₀, hteq.trans heq₀, fun j₂ hj₂ hcj₂ => ?_⟩
            rw [hteq]
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj₂) with hj₂_eq | hlt2
            · rw [hj₂_eq, heq₀]; have := hv.ord_mono j₀ j (by omega) hj_lt; omega
            · exact hmin₀ j₂ hlt2 hcj₂
          · have hjj : j' = j := by
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj') with hj'_eq | hlt'
              · exact hj'_eq
              · exact absurd ⟨j', hlt', hcj'⟩ hex
            have hcj : covers j i := hjj ▸ hcj'
            have ht_unp : t.mem (a.sBase + i) = a.n + 1 := (hcov i hi).2 hex
            have hteq : t1.mem (a.sBase + i) = 2 * s.mem (a.outPBase + idx) := by
              have hcj_ub : i + 2 * s.mem (a.outPBase + idx) ≤ s.mem (a.outRBase + idx) + 1 :=
                hcj.2
              rw [hS1, ite_eq_left ⟨hcj.1, by omega, ht_unp⟩]
            refine ⟨j, by omega, hcj, hteq, fun j₂ hj₂ hcj₂ => ?_⟩
            have hj₂_eq : j₂ = j := by
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj₂) with h | hlt2
              · exact h
              · exact absurd ⟨j₂, hlt2, hcj₂⟩ hex
            rw [hj₂_eq, hteq]
        · intro hno
          have hno_prev : ¬ ∃ j₁ < j, covers j₁ i := fun ⟨j₁, hj₁, hc⟩ => hno ⟨j₁, by omega, hc⟩
          have ht_unp := (hcov i hi).2 hno_prev
          rw [hS1]; split_ifs with hcond
          · refine absurd ⟨j, by omega, ?_⟩ hno
            exact ⟨hcond.1, by dsimp only [idx] at hcond hlrp ⊢; omega⟩
          · exact ht_unp
      have hpres1 : ∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
          (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → t1.mem addr = s.mem addr := by
        intro addr ha1 ha2
        rw [hstep_st]
        refine (hpi.2.2.1 addr ha1
          (by dsimp [m, dsuMetaOf] at *; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)).trans (hpres addr ha1 ha2)
      have hfr1 : t1.frontier = s.frontier := (hstep_st ▸ hpi.2.2.2.1).trans hfr
      have hih := ih (j + 1) t1 (by omega) hpt1 hcov1 hpres1 hfr1
      dsimp only at hih
      have hit_st : (Memory.spec 0).clientState t (iterate paintAllStep (a, m) (rem + 1) j) =
          (Memory.spec 0).clientState t1 (iterate paintAllStep (a, m) rem (j + 1)) := by
        change (Memory.spec 0).clientState t
          ((paintAllStep ((a, m), j)) >>= iterate paintAllStep (a, m) rem) = _
        rw [clientState_bind, hstep_res]
      have hit_mc : memoryCost (iterate paintAllStep (a, m) (rem + 1) j) t =
          memoryCost (paintAllStep ((a, m), j)) t +
          memoryCost (iterate paintAllStep (a, m) rem (j + 1)) t1 := by
        change memoryCost ((paintAllStep ((a, m), j)) >>= iterate paintAllStep (a, m) rem) t = _
        rw [memoryCost_bind', hstep_res]
      dsimp only
      rw [hit_st, hit_mc]
      have hu_le : unpaintedCount m a.sBase t1.mem ≤ unpaintedCount m a.sBase t.mem :=
        hstep_st ▸ hpi.2.2.2.2.1
      have hp_le : memDsuPot m t1 ≤ memDsuPot m t := hstep_st ▸ hpi.2.2.2.2.2.1
      exact ⟨hih.1, hih.2.1, hih.2.2.1, by omega⟩
  have hL := hloop a.cnt 0 s7 (Nat.zero_add _) hp7
    (fun i hi => ⟨fun ⟨j', hj', _⟩ => absurd hj' (Nat.not_lt_zero _), fun _ => hs7_S i hi⟩)
    hs7_pres hs7_fr
  dsimp only at hL
  dsimp only
  unfold dsuPaintProg dsuPaintBodyProg dsuPaintLoopProg; dsimp only
  have hlogN := natLogProg_spec a.n s
  have hstN := clientState_natLogProg a.n s
  have hlogM := natLogProg_spec m.M s
  have hstM := clientState_natLogProg m.M s
  have hpow2 := rmqPow2Prog_spec a.wsBase m.b s
  have hb_eq : (if Nat.log 2 a.n / 6 = 0 then 1 else Nat.log 2 a.n / 6) = m.b :=
    rmqBlockSize_eq_ite a.n
  have hM_eq : (a.n - 1) / m.b + 1 = m.M := rfl
  have hK_eq : Nat.log 2 m.M + 1 = m.K := rfl
  have hP_eq : 2 ^ m.b = m.P := rfl
  have hm_eq : (⟨a.n, m.b, m.M, m.K, m.P, a.wsBase, a.wsBase + (m.b + 1),
      a.wsBase + (m.b + 1) + m.P * m.b, a.wsBase + (m.b + 1) + m.P * m.b + m.M,
      a.wsBase + (m.b + 1) + m.P * m.b + m.M + (m.M + 1),
      a.wsBase + (m.b + 1) + m.P * m.b + m.M + (m.M + 1) + (m.M + 1)⟩ : DSUPaintMeta) = m := rfl
  have hs7_def : (Memory.spec 0).clientState s (dsuPaintInitProg (a, m)) = s7 := rfl
  rw [clientState_bind, hlogN, hstN, hb_eq, hM_eq, clientState_bind, hlogM, hstM, hK_eq,
    clientState_bind, hpow2.1, hpow2.2.1, hP_eq, hm_eq,
    clientState_bind, hs7_def, clientState_bind, clientState_bind, clientState_pure,
    clientState_pure]
  dsimp only [covers] at hL
  refine ⟨fun i hi => ⟨fun hex => ?_, (hL.1 i hi).2⟩, hL.2.1, hL.2.2.1, ?_⟩
  · obtain ⟨j₀, hj₀, ⟨h1, h2⟩, h3, h4⟩ := (hL.1 i hi).1 hex
    exact ⟨j₀, hj₀, h1, h2, h3, fun j hj ha hb => h4 j hj ⟨ha, hb⟩⟩
  rw [memoryCost_bind', hlogN, hstN, hb_eq, hM_eq,
    memoryCost_bind', hlogM, hstM, hK_eq,
    memoryCost_bind', hpow2.1, hpow2.2.1, hP_eq, hm_eq,
    memoryCost_bind', hs7_def, memoryCost_bind', memoryCost_bind', memoryCost_pure,
    memoryCost_pure]
  have hc_logN := memoryCost_natLogProg_le a.n s
  have hc_logM := memoryCost_natLogProg_le m.M s
  have hlgN_le : Nat.log 2 a.n ≤ a.n := Nat.log_le_self 2 a.n
  have hlgM_le : Nat.log 2 m.M ≤ m.M := Nat.log_le_self 2 m.M
  have hc_pow2 := hpow2.2.2
  have hu7 : unpaintedCount m a.sBase s7.mem ≤ a.n := unpaintedCount_le
  have hMK : m.M * m.K ≤ 24 * a.n := hmb.2.2.2.2.2.2.2.2.1
  have hKle : m.K ≤ a.n + 1 := hmb.2.2.2.2.2.2.2.2.2.1
  have hpot7' : memDsuPot m s7 = (m.M + 1) * m.K := hpot7
  have hpot7_le : memDsuPot m s7 ≤ 25 * a.n + 1 := by
    rw [hpot7', Nat.add_mul, Nat.one_mul]; omega
  have hL_mc : memoryCost (iterate paintAllStep (a, m) a.cnt 0) s7 ≤
      25 * unpaintedCount m a.sBase s7.mem + 3 * memDsuPot m s7 + 14 * a.cnt := hL.2.2.2
  have hmc7' : memoryCost (dsuPaintInitProg (a, m)) s ≤ 10 * a.n + 26 := hmc7
  have hbn : m.b ≤ a.n := hmb.2.1
  have hMn : m.M ≤ a.n := hmb.2.2.2.1
  omega

/-! ## Word-RAM Realization and Admissibility -/

private theorem dsuPaintInit1Prog_realizes :
    Realizes .exact dsuPaintInit1Prog (WordEncoding.encode (α := DSUPaintArgs × DSUPaintMeta))
      (WordEncoding.encode (α := Unit))
      (fun w p _ =>
        let a := p.1; let m := p.2
        1 ≤ a.n ∧ m = dsuMetaOf a ∧ Fits w (a.wsBase + dsuPaintWsSize a.n))
      (fun p _ => p.2.P) := by
  unfold dsuPaintInit1Prog
  realize [rmqFillPowProg_realizes, buildNextBitProg_realizes, fillRange_realizes,
    initIdRangeProg_realizes]
  all_goals
    obtain ⟨hn, hm_eq, hfws⟩ := h
    have hws_eq : dsuPaintWsSize d.1.n = 8 * d.1.n + 16 := rfl
    have hmb := dsuMetaOf_bounds hn; dsimp only at hmb
    have hbd_end := hmb.2.2.2.2.2.2.2.2.2.2.1
    have hP2 := dsuMetaOf_two_pow_succ_le hn
    have hP_le : (dsuMetaOf d.1).P ≤ d.1.n + 4 :=
      le_trans (Nat.le_mul_of_pos_right _ hmb.1) hmb.2.2.2.2.2.2.2.1
    have hP1 : 1 ≤ (dsuMetaOf d.1).P := by rw [hmb.2.2.2.2.2.2.1]; exact Nat.one_le_two_pow
    try rw [hm_eq]
    try exact hP1
    try exact hfws.of_le (by dsimp [dsuMetaOf] at hP_le hbd_end hmb ⊢; omega)
    try exact Or.inl (by dsimp [dsuMetaOf]; omega)
    try omega
  · intro r hr
    exact (rmqFillPowProg_spec (dsuMetaOf d.1).powBase ((dsuMetaOf d.1).b + 1) s).1 r (by omega)

private theorem dsuPaintInit2Prog_realizes :
    Realizes .exact dsuPaintInit2Prog (WordEncoding.encode (α := DSUPaintArgs × DSUPaintMeta))
      (WordEncoding.encode (α := Unit))
      (fun w p _ =>
        let a := p.1; let m := p.2
        1 ≤ a.n ∧ m = dsuMetaOf a ∧ Fits w (a.sBase + a.n) ∧
        Fits w (a.wsBase + dsuPaintWsSize a.n) ∧ Fits w (2 * a.n + 4))
      (fun _ _ => 0) := by
  unfold dsuPaintInit2Prog
  realize [fillRange_realizes, initIdRangeProg_realizes]
  all_goals
    obtain ⟨hn, hm_eq, hfs, hfws, hf2n⟩ := h
    have hws_eq : dsuPaintWsSize d.1.n = 8 * d.1.n + 16 := rfl
    have hmb := dsuMetaOf_bounds hn; dsimp only at hmb
    have hbd_end := hmb.2.2.2.2.2.2.2.2.2.2.1
    try rw [hm_eq]
    first
      | exact hfws.of_le (by dsimp [dsuMetaOf] at *; omega)
      | exact hfs.of_le (by omega)

private theorem dsuPaintInitProg_realizes :
    Realizes .exact dsuPaintInitProg (WordEncoding.encode (α := DSUPaintArgs × DSUPaintMeta))
      (WordEncoding.encode (α := Unit))
      (fun w p _ =>
        let a := p.1; let m := p.2
        1 ≤ a.n ∧ m = dsuMetaOf a ∧ Fits w (a.sBase + a.n) ∧
        Fits w (a.wsBase + dsuPaintWsSize a.n) ∧ Fits w (2 * a.n + 4))
      (fun p _ => p.2.P) := by
  unfold dsuPaintInitProg
  realize [dsuPaintInit1Prog_realizes, dsuPaintInit2Prog_realizes]
  all_goals
    obtain ⟨hn, hm_eq, hfs, hfws, hf2n⟩ := h
    first | exact hn | exact hm_eq | exact hfs | exact hfws | exact hf2n

private def paintAllStepWork (p : (DSUPaintArgs × DSUPaintMeta) × ℕ) (s : Memory.State) : ℕ :=
  let a := p.1.1; let m := p.1.2; let j := p.2
  let idx := s.mem (a.ordBase + j)
  let l := s.mem (a.outLBase + idx)
  let r := s.mem (a.outRBase + idx)
  let per := s.mem (a.outPBase + idx)
  paintOneIntervalWork ((m, a.sBase), (l, r + 1 - 2 * per, 2 * per)) s

private theorem paintAllStep_realizes :
    Realizes .exact paintAllStep (WordEncoding.encode (α := (DSUPaintArgs × DSUPaintMeta) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let a := p.1.1; let m := p.1.2; let j := p.2
        j < a.cnt ∧ PaintStateInv m a.sBase s.mem ∧ m.n = a.n ∧
        s.mem (a.ordBase + j) < a.cnt ∧
        1 ≤ s.mem (a.outPBase + s.mem (a.ordBase + j)) ∧
        s.mem (a.outLBase + s.mem (a.ordBase + j)) +
          2 * s.mem (a.outPBase + s.mem (a.ordBase + j)) ≤
          s.mem (a.outRBase + s.mem (a.ordBase + j)) + 1 ∧
        s.mem (a.outRBase + s.mem (a.ordBase + j)) < a.n ∧
        Fits w (a.ordBase + a.cnt) ∧ Fits w (a.outLBase + a.cnt) ∧
        Fits w (a.outRBase + a.cnt) ∧ Fits w (a.outPBase + a.cnt) ∧
        Fits w (a.sBase + a.n) ∧ Fits w (m.powBase + m.b + 1) ∧
        Fits w (m.tblBase + m.P * m.b) ∧ Fits w (m.microBase + m.M) ∧
        Fits w (m.parBase + m.M + 1) ∧ Fits w (m.rkBase + m.M + 1) ∧
        Fits w (m.rmBase + m.M + 1) ∧ Fits w (m.M * m.b + 1) ∧
        Fits w (m.K + 2) ∧ Fits w (2 * m.n + 2))
      paintAllStepWork := by
  unfold paintAllStep
  realize [paintOneIntervalProg_realizes]
  all_goals
    obtain ⟨hj, hp, hmn, hidx, hp1, hlrp, hrlt, hfo, hfl, hfr, hfp, hfs, hfpw, hftbl,
      hfmic, hfpar, hfrk, hfrm, hfMb, hfK, hf2n⟩ := h
    first
      | exact hp
      | exact hfo.of_le (by omega)
      | exact hfl.of_le (by omega)
      | exact hfr.of_le (by omega)
      | exact hfp.of_le (by omega)
      | exact hfs.of_le (by omega)
      | exact hfpw.of_le (by omega)
      | exact hftbl.of_le (by omega)
      | exact hfmic.of_le (by omega)
      | exact hfpar.of_le (by omega)
      | exact hfrk.of_le (by omega)
      | exact hfrm.of_le (by omega)
      | exact hfMb.of_le (by omega)
      | exact hfK.of_le (by omega)
      | exact hf2n.of_le (by omega)
      | omega

private theorem dsuPaintLoopProg_realizes :
    Realizes .exact dsuPaintLoopProg (WordEncoding.encode (α := DSUPaintArgs × DSUPaintMeta))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1; let m := p.2
        DSUPaintValid a s.mem ∧ m = dsuMetaOf a ∧ PaintStateInv m a.sBase s.mem ∧
        memDsuPot m s ≤ 25 * a.n + 1 ∧
        Fits w (a.ordBase + a.cnt) ∧ Fits w (a.outLBase + a.cnt) ∧
        Fits w (a.outRBase + a.cnt) ∧ Fits w (a.outPBase + a.cnt) ∧
        Fits w (a.sBase + a.n) ∧ Fits w (a.wsBase + dsuPaintWsSize a.n) ∧
        Fits w (2 * a.n + 4))
      (fun p _ => 31 * p.1.n + 6 * p.1.cnt + 2) := by
  unfold dsuPaintLoopProg
  realize [paintAllStep_realizes]
  · rcases d with ⟨a, m⟩
    obtain ⟨hval, hm_eq, hpt0, _, hfo, hfl, hfr, hfp, hfs, hfws, hf2n⟩ := h
    dsimp only at *
    subst hm_eq
    have hn := hval.hn
    have hmb := dsuMetaOf_bounds hn; dsimp only at hmb
    have hbd_end := hmb.2.2.2.2.2.2.2.2.2.2.1
    have hoLs := hval.outL_s; have hoLw := hval.outL_ws
    have hoRs := hval.outR_s; have hoRw := hval.outR_ws
    have hoPs := hval.outP_s; have hoPw := hval.outP_ws
    have horS := hval.ord_s; have horW := hval.ord_ws
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem j t => j + rem = a.cnt ∧ PaintStateInv (dsuMetaOf a) a.sBase t.mem ∧
        (∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
          (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → t.mem addr = s.mem addr))
      (fun rem j t ⟨hsum, hpt, hpres⟩ => by
        have hj_lt : j < a.cnt := by omega
        set idx := s.mem (a.ordBase + j)
        have ⟨hidx_lt, hord_eq, hl_eq, hr_eq, hp_eq⟩ := dsuPaint_read_eqs hval hj_lt hpres
        have ⟨hp1, hlrp, hr_lt⟩ := hval.run_valid idx hidx_lt
        refine ⟨⟨hj_lt, hpt, rfl, by rw [hord_eq]; exact hidx_lt,
          by rw [hord_eq, hp_eq]; exact hp1, by rw [hord_eq, hl_eq, hr_eq, hp_eq]; exact hlrp,
          by rw [hord_eq, hr_eq]; exact hr_lt, hfo, hfl, hfr, hfp, hfs,
          hfws.of_le (by dsimp [dsuMetaOf] at *; omega),
          hfws.of_le (by dsimp [dsuMetaOf] at *; omega),
          hfws.of_le (by dsimp [dsuMetaOf] at *; omega),
          hfws.of_le (by dsimp [dsuMetaOf] at *; omega),
          hfws.of_le (by dsimp [dsuMetaOf] at *; omega),
          hfws.of_le (by dsimp [dsuMetaOf] at *; omega),
          hf2n.of_le (by
            have := hmb.2.2.2.2.2.2.2.2.2.2.2; dsimp only [dsuMetaOf] at this ⊢; omega),
          hf2n.of_le (by
            have := hmb.2.2.2.2.2.2.2.2.2.1; dsimp only [dsuMetaOf] at this ⊢; omega),
          hf2n.of_le (by dsimp [dsuMetaOf]; omega)⟩, ?_⟩
        have hpi := paintOneIntervalProg_spec (m := dsuMetaOf a) (sBase := a.sBase)
          (pos0 := s.mem (a.outLBase + idx))
          (rEnd := s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx))
          (val := 2 * s.mem (a.outPBase + idx)) (s := t) hpt
          (by dsimp [dsuMetaOf]; omega) (by dsimp [dsuMetaOf]; omega)
        dsimp only at hpi
        have ⟨hstep_res, hstep_st⟩ :=
          paintAllStep_exec (m := dsuMetaOf a) hord_eq hl_eq hr_eq hp_eq
        rw [hstep_res, hstep_st]
        exact ⟨by omega, hpi.1, fun addr ha1 ha2 =>
          (hpi.2.2.1 addr ha1
            (by dsimp [dsuMetaOf] at *; omega)
            (by dsimp [dsuMetaOf] at *; omega)
            (by dsimp [dsuMetaOf] at *; omega)
            (by dsimp [dsuMetaOf] at *; omega)).trans (hpres addr ha1 ha2)⟩)
      ⟨Nat.zero_add _, hpt0, fun _ _ _ => rfl⟩
  · rcases d with ⟨a, m⟩
    obtain ⟨hval, hm_eq, hpt0, hpot0, _, _, _, _, _, _, _⟩ := h
    dsimp only at *
    subst hm_eq
    have hn := hval.hn
    have hmb := dsuMetaOf_bounds hn; dsimp only at hmb
    have hbd_end := hmb.2.2.2.2.2.2.2.2.2.2.1
    have hoLs := hval.outL_s; have hoLw := hval.outL_ws
    have hoRs := hval.outR_s; have hoRw := hval.outR_ws
    have hoPs := hval.outP_s; have hoPw := hval.outP_ws
    have horS := hval.ord_s; have horW := hval.ord_ws
    have hwk_aux : ∀ rem j t, j + rem = a.cnt → PaintStateInv (dsuMetaOf a) a.sBase t.mem →
        (∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
          (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → t.mem addr = s.mem addr) →
        iterationWork paintAllStep paintAllStepWork (a, dsuMetaOf a) rem j t ≤
          6 * unpaintedCount (dsuMetaOf a) a.sBase t.mem + memDsuPot (dsuMetaOf a) t + 6 * rem := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ _; simp [iterationWork]
      | succ rem ih =>
        intro j t hsum hpt hpres
        have hj_lt : j < a.cnt := by omega
        set idx := s.mem (a.ordBase + j)
        have ⟨hidx_lt, hord_eq, hl_eq, hr_eq, hp_eq⟩ := dsuPaint_read_eqs hval hj_lt hpres
        have ⟨hp1, hlrp, hr_lt⟩ := hval.run_valid idx hidx_lt
        have hpi := paintOneIntervalProg_spec (m := dsuMetaOf a) (sBase := a.sBase)
          (pos0 := s.mem (a.outLBase + idx))
          (rEnd := s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx))
          (val := 2 * s.mem (a.outPBase + idx)) (s := t) hpt
          (by dsimp [dsuMetaOf]; omega) (by dsimp [dsuMetaOf]; omega)
        dsimp only at hpi
        have hstep_res : (Memory.spec 0).clientResult t
            (paintAllStep ((a, dsuMetaOf a), j)) = j + 1 := by
          unfold paintAllStep; dsimp only
          rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
            clientResult_bind_read, clientResult_bind, clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState t (paintAllStep ((a, dsuMetaOf a), j)) =
            (Memory.spec 0).clientState t (paintOneIntervalProg
              ((dsuMetaOf a, a.sBase), (s.mem (a.outLBase + idx),
                s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx),
                2 * s.mem (a.outPBase + idx)))) := by
          unfold paintAllStep; dsimp only
          rw [clientState_bind_read, hord_eq, clientState_bind_read, hl_eq,
            clientState_bind_read, hr_eq, clientState_bind_read, hp_eq,
            clientState_bind, clientState_pure]
        have hsw : paintAllStepWork ((a, dsuMetaOf a), j) t =
            paintOneIntervalWork ((dsuMetaOf a, a.sBase), (s.mem (a.outLBase + idx),
              s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx),
              2 * s.mem (a.outPBase + idx))) t := by
          unfold paintAllStepWork; dsimp only
          rw [hord_eq, hl_eq, hr_eq, hp_eq]
        unfold iterationWork
        rw [hstep_res, hstep_st, hsw]
        have hrec := ih (j + 1) _ (by omega) hpi.1 fun addr ha1 ha2 =>
          (hpi.2.2.1 addr ha1
            (by dsimp [dsuMetaOf] at *; omega)
            (by dsimp [dsuMetaOf] at *; omega)
            (by dsimp [dsuMetaOf] at *; omega)
            (by dsimp [dsuMetaOf] at *; omega)).trans (hpres addr ha1 ha2)
        have hwk_pi := hpi.2.2.2.2.2.2.2
        have hu_le := hpi.2.2.2.2.1; have hp_le := hpi.2.2.2.2.2.1
        omega
    have hwk := hwk_aux a.cnt 0 s (Nat.zero_add _) hpt0 (fun _ _ _ => rfl)
    have hu0 : unpaintedCount (dsuMetaOf a) a.sBase s.mem ≤ a.n := unpaintedCount_le
    change iterationWork paintAllStep paintAllStepWork (a, dsuMetaOf a) a.cnt 0 s ≤
      31 * a.n + 6 * a.cnt + 2
    omega

private theorem dsuPaintBodyProg_realizes :
    Realizes .exact dsuPaintBodyProg
      (WordEncoding.encode (α := DSUPaintArgs × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1; let b := p.2.1; let M := p.2.2.1; let K := p.2.2.2.1; let P := p.2.2.2.2
        DSUPaintValid a s.mem ∧
        b = rmqBlockSize a.n ∧ M = rmqNumBlocks a.n ∧ K = rmqLevels a.n ∧ P = 2 ^ b ∧
        Fits w (a.ordBase + a.cnt) ∧ Fits w (a.outLBase + a.cnt) ∧
        Fits w (a.outRBase + a.cnt) ∧ Fits w (a.outPBase + a.cnt) ∧
        Fits w (a.sBase + a.n) ∧ Fits w (a.wsBase + dsuPaintWsSize a.n) ∧
        Fits w (2 * a.n + 4))
      (fun p _ => 33 * p.1.n + 6 * p.1.cnt + 8) := by
  unfold dsuPaintBodyProg
  realize [dsuPaintInitProg_realizes, dsuPaintLoopProg_realizes]
  all_goals
    rcases d with ⟨a, b, M, K, P⟩
    obtain ⟨hval, hb_eq, hM_eq, hK_eq, hP_eq, hfo, hfl, hfr, hfp, hfs, hfws, hf2n⟩ := h
    dsimp only at *
    subst hb_eq hM_eq hK_eq hP_eq
    have hn := hval.hn
    have hmb := dsuMetaOf_bounds hn; dsimp only at hmb
    have hbd_end := hmb.2.2.2.2.2.2.2.2.2.2.1
    have hinit := dsuPaintInitProg_spec (s := s) hn hval.s_ws
    dsimp only at hinit
    have hP_le : (dsuMetaOf a).P ≤ a.n + 4 :=
      le_trans (Nat.le_mul_of_pos_right _ hmb.1) hmb.2.2.2.2.2.2.2.1
    have hmeta_eq : (⟨a.n, rmqBlockSize a.n, rmqNumBlocks a.n, rmqLevels a.n,
        2 ^ rmqBlockSize a.n, a.wsBase, a.wsBase + (rmqBlockSize a.n + 1),
        a.wsBase + (rmqBlockSize a.n + 1) + 2 ^ rmqBlockSize a.n * rmqBlockSize a.n,
        a.wsBase + (rmqBlockSize a.n + 1) + 2 ^ rmqBlockSize a.n * rmqBlockSize a.n +
          rmqNumBlocks a.n,
        a.wsBase + (rmqBlockSize a.n + 1) + 2 ^ rmqBlockSize a.n * rmqBlockSize a.n +
          rmqNumBlocks a.n + (rmqNumBlocks a.n + 1),
        a.wsBase + (rmqBlockSize a.n + 1) + 2 ^ rmqBlockSize a.n * rmqBlockSize a.n +
          rmqNumBlocks a.n + (rmqNumBlocks a.n + 1) + (rmqNumBlocks a.n + 1)⟩ : DSUPaintMeta) =
        dsuMetaOf a := rfl
    try rw [hmeta_eq]
    try first
      | exact hn
      | exact hfo
      | exact hfl
      | exact hfr
      | exact hfp
      | exact hfs
      | exact hfws
      | exact hf2n
      | exact hinit.1
      | exact hfws.of_le (by dsimp [dsuMetaOf] at *; omega)
      | (have hMK := hmb.2.2.2.2.2.2.2.2.1; have hKle := hmb.2.2.2.2.2.2.2.2.2.1
         rw [hinit.2.2.2.2.1, Nat.add_mul, Nat.one_mul]; omega)
      | (dsimp only [dsuMetaOf] at hP_le; omega)
  have hoLs := hval.outL_s; have hoLw := hval.outL_ws
  have hoRs := hval.outR_s; have hoRw := hval.outR_ws
  have hoPs := hval.outP_s; have hoPw := hval.outP_ws
  have horS := hval.ord_s; have horW := hval.ord_ws
  have hpres := hinit.2.2.1
  refine ⟨hn, hval.outL_s, hval.outL_ws, hval.outR_s, hval.outR_ws,
    hval.outP_s, hval.outP_ws, hval.ord_s, hval.ord_ws, hval.s_ws,
    fun j hj => ?_, fun j₁ j₂ h12 h2 => ?_, fun idx hidx => ?_⟩
  · rw [hpres _ (by rcases horS with h | h <;> omega) (by rcases horW with h | h <;> omega)]
    exact hval.ord_lt j hj
  · have h1 := hpres (a.ordBase + j₁) (by rcases horS with h | h <;> omega)
      (by rcases horW with h | h <;> omega)
    have h2' := hpres (a.ordBase + j₂) (by rcases horS with h | h <;> omega)
      (by rcases horW with h | h <;> omega)
    rw [h1, h2',
      hpres _ (by have := hval.ord_lt j₁ (by omega); rcases hoPs with h | h <;> omega)
        (by have := hval.ord_lt j₁ (by omega); rcases hoPw with h | h <;> omega),
      hpres _ (by have := hval.ord_lt j₂ h2; rcases hoPs with h | h <;> omega)
        (by have := hval.ord_lt j₂ h2; rcases hoPw with h | h <;> omega)]
    exact hval.ord_mono j₁ j₂ h12 h2
  · rw [hpres _ (by rcases hoPs with h | h <;> omega) (by rcases hoPw with h | h <;> omega),
      hpres _ (by rcases hoLs with h | h <;> omega) (by rcases hoLw with h | h <;> omega),
      hpres _ (by rcases hoRs with h | h <;> omega) (by rcases hoRw with h | h <;> omega)]
    exact hval.run_valid idx hidx

/-- Exact Word-RAM realization of `dsuPaintProg` with linear local control work. -/
theorem dsuPaintProg_realizes :
    Realizes .exact dsuPaintProg (WordEncoding.encode (α := DSUPaintArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        DSUPaintValid a s.mem ∧
        Fits w (a.ordBase + a.cnt) ∧ Fits w (a.outLBase + a.cnt) ∧
        Fits w (a.outRBase + a.cnt) ∧ Fits w (a.outPBase + a.cnt) ∧
        Fits w (a.sBase + a.n) ∧ Fits w (a.wsBase + dsuPaintWsSize a.n) ∧
        Fits w (2 * a.n + 4))
      (fun a _ => 37 * a.n + 7 * a.cnt + 20) := by
  unfold dsuPaintProg
  realize [natLogProg_realizes, rmqPow2Prog_realizes, dsuPaintBodyProg_realizes]
  all_goals
    obtain ⟨hval, hfo, hfl, hfr, hfp, hfs, hfws, hf2n⟩ := h
    have hn := hval.hn
    have hmb := dsuMetaOf_bounds hn; dsimp only [dsuMetaOf] at hmb
    have hb_eq : (if Nat.log 2 d.n / 6 = 0 then 1 else Nat.log 2 d.n / 6) = rmqBlockSize d.n :=
      rmqBlockSize_eq_ite d.n
    have hM_eq : (d.n - 1) / rmqBlockSize d.n + 1 = rmqNumBlocks d.n := rfl
    have hK_eq : Nat.log 2 (rmqNumBlocks d.n) + 1 = rmqLevels d.n := rfl
    have hlogN_r := natLogProg_spec d.n s
    have hlogN_s := clientState_natLogProg d.n s
    have hlogM_r := natLogProg_spec (rmqNumBlocks d.n) s
    have hlogM_s := clientState_natLogProg (rmqNumBlocks d.n) s
    have hpow2 := rmqPow2Prog_spec d.wsBase (rmqBlockSize d.n) s
    have hP_le : 2 ^ rmqBlockSize d.n ≤ d.n + 4 :=
      le_trans (Nat.le_mul_of_pos_right _ hmb.1) hmb.2.2.2.2.2.2.2.1
    have hlgN_le : Nat.log 2 d.n ≤ d.n := Nat.log_le_self 2 d.n
    have hlgM_le : Nat.log 2 (rmqNumBlocks d.n) ≤ rmqNumBlocks d.n := Nat.log_le_self 2 _
    have hdiv6 : Nat.log 2 d.n / 6 ≤ Nat.log 2 d.n := Nat.div_le_self _ _
    have hdivM : (d.n - 1) / rmqBlockSize d.n ≤ d.n - 1 := Nat.div_le_self _ _
    have hdivM2 : (d.n - 1) / (Nat.log 2 d.n / 6) ≤ d.n - 1 := Nat.div_le_self _ _
    simp only [hlogN_r, hlogN_s] at *
    try (have hb' : Nat.log 2 d.n / 6 = rmqBlockSize d.n := rmqBlockSize_eq_of_pos (by omega)
         rw [hb'] at *)
    simp only [hb_eq, hM_eq, hlogM_r, hlogM_s, hK_eq, hpow2.1, hpow2.2.1] at *
  all_goals
    first
      | exact hval
      | exact hfo
      | exact hfl
      | exact hfr
      | exact hfp
      | exact hfs
      | exact hfws
      | exact hf2n
      | exact hf2n.of_le (by omega)
      | exact hfws.of_le (by omega)
      | omega

private theorem validHistory_dsuPaintInitProg {w : ℕ} {a : DSUPaintArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hn : 1 ≤ a.n)
    (hfs : a.sBase + a.n ≤ s.frontier) (hfws : a.wsBase + dsuPaintWsSize a.n ≤ s.frontier)
    (hf2n : Fits w (2 * a.n + 4)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dsuPaintInitProg (a, dsuMetaOf a))) := by
  have hmb := dsuMetaOf_bounds hn
  set m := dsuMetaOf a
  obtain ⟨hmb_b1, hmb_bn, hmb_M1, hmb_Mn, hmb_Pb, hbd_end, hP_le⟩ := dsuMetaOf_core_bounds hn
  have hP2 := dsuMetaOf_two_pow_succ_le hn
  unfold dsuPaintInitProg dsuPaintInit1Prog dsuPaintInit2Prog; dsimp only
  have hv1 := validHistory_rmqFillPowProg (powBase := m.powBase) (K := m.b + 1) (s := s)
    (by dsimp [m, dsuMetaOf] at *; omega)
    (hwf.frontier_fits.of_le (by dsimp [m] at *; omega))
  refine validHistory_bind_step ?_ ?_
  · refine validHistory_bind_step hv1 ?_
    have hwf1 := wellFormed_clientState hwf hv1
    set s1 := (Memory.spec 0).clientState s (rmqFillPowProg (m.powBase, m.b + 1))
    have h1 := rmqFillPowProg_spec m.powBase (m.b + 1) s; dsimp only at h1
    have hv2 := validHistory_buildNextBitProg (powBase := m.powBase) (tblBase := m.tblBase)
      (b := m.b) (P := m.P) hwf1 hmb.1 (Or.inl (by dsimp [m, dsuMetaOf]; omega))
      (fun r hr => h1.1 r (by omega))
      (by rw [h1.2.2.1]; dsimp [m, dsuMetaOf] at *; omega)
      (by rw [h1.2.2.1]; dsimp [m, dsuMetaOf] at *; omega)
    refine validHistory_bind_step hv2 ?_
    have hwf2 := wellFormed_clientState hwf1 hv2
    set s2 := (Memory.spec 0).clientState s1 (buildNextBitProg ((m.powBase, m.tblBase, m.b), m.P))
    have h2 := buildNextBitProg_spec (powBase := m.powBase) (tblBase := m.tblBase) (b := m.b)
      (P := m.P) (s := s1) hmb.1 (Or.inl (by dsimp [m, dsuMetaOf]; omega))
      (fun r hr => h1.1 r (by omega)); dsimp only at h2
    have hfr2 : s2.frontier = s.frontier := h2.2.2.1.trans h1.2.2.1
    have hv3 := validHistory_fillRange (base := m.microBase) (val := m.P - 1) (len := m.M)
      hwf2 (by rw [hfr2]; dsimp [m, dsuMetaOf] at *; omega)
      (hwf.frontier_fits.of_le (by have : dsuPaintWsSize a.n = 8 * a.n + 16 := rfl
                                   dsimp only [m] at hP_le ⊢; omega))
    refine validHistory_bind_step hv3 ?_
    have hwf3 := wellFormed_clientState hwf2 hv3
    have hfr3 : ((Memory.spec 0).clientState s2
        (fillRange ((m.microBase, m.P - 1), m.M))).frontier = s.frontier :=
      (frontier_fillRange _ _ _ _).trans hfr2
    have hv4 := validHistory_initIdRangeProg (base := m.parBase) (len := m.M + 1) hwf3
      (by rw [hfr3]; dsimp [m, dsuMetaOf] at *; omega)
    exact validHistory_bind_step hv4 (validHistory_pure _ _ _)
  · set s4 := (Memory.spec 0).clientState s
      (rmqFillPowProg (m.powBase, m.b + 1) >>= fun _ =>
       buildNextBitProg ((m.powBase, m.tblBase, m.b), m.P) >>= fun _ =>
       fillRange ((m.microBase, m.P - 1), m.M) >>= fun _ =>
       initIdRangeProg (m.parBase, m.M + 1) >>= fun _ => pure ())
    have hwf4 : Memory.WellFormed w s4 := by
      have hv_all : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
          (dsuPaintInit1Prog (a, m))) := by
        unfold dsuPaintInit1Prog; dsimp only
        refine validHistory_bind_step hv1 ?_
        have hwf1 := wellFormed_clientState hwf hv1
        set s1 := (Memory.spec 0).clientState s (rmqFillPowProg (m.powBase, m.b + 1))
        have h1 := rmqFillPowProg_spec m.powBase (m.b + 1) s; dsimp only at h1
        have hv2 := validHistory_buildNextBitProg (powBase := m.powBase) (tblBase := m.tblBase)
          (b := m.b) (P := m.P) hwf1 hmb.1 (Or.inl (by dsimp [m, dsuMetaOf]; omega))
          (fun r hr => h1.1 r (by omega))
          (by rw [h1.2.2.1]; dsimp [m, dsuMetaOf] at *; omega)
          (by rw [h1.2.2.1]; dsimp [m, dsuMetaOf] at *; omega)
        refine validHistory_bind_step hv2 ?_
        have hwf2 := wellFormed_clientState hwf1 hv2
        set s2 := (Memory.spec 0).clientState s1
          (buildNextBitProg ((m.powBase, m.tblBase, m.b), m.P))
        have h2 := buildNextBitProg_spec (powBase := m.powBase) (tblBase := m.tblBase) (b := m.b)
          (P := m.P) (s := s1) hmb.1 (Or.inl (by dsimp [m, dsuMetaOf]; omega))
          (fun r hr => h1.1 r (by omega)); dsimp only at h2
        have hfr2 : s2.frontier = s.frontier := h2.2.2.1.trans h1.2.2.1
        have hv3 := validHistory_fillRange (base := m.microBase) (val := m.P - 1) (len := m.M)
          hwf2 (by rw [hfr2]; dsimp [m, dsuMetaOf] at *; omega)
          (hwf.frontier_fits.of_le (by have : dsuPaintWsSize a.n = 8 * a.n + 16 := rfl
                                       dsimp only [m] at hP_le ⊢; omega))
        refine validHistory_bind_step hv3 ?_
        have hwf3 := wellFormed_clientState hwf2 hv3
        have hfr3 : ((Memory.spec 0).clientState s2
            (fillRange ((m.microBase, m.P - 1), m.M))).frontier = s.frontier :=
          (frontier_fillRange _ _ _ _).trans hfr2
        exact validHistory_bind_step (validHistory_initIdRangeProg (base := m.parBase)
          (len := m.M + 1) hwf3
          (by rw [hfr3]; dsimp [m, dsuMetaOf] at *; omega))
          (validHistory_pure _ _ _)
      exact wellFormed_clientState hwf hv_all
    have hfr4 : s4.frontier = s.frontier := by
      dsimp only [s4]
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_pure]
      have h1 := (rmqFillPowProg_spec m.powBase (m.b + 1) s).2.2.1
      have h2 := (buildNextBitProg_spec (powBase := m.powBase) (tblBase := m.tblBase) (b := m.b)
        (P := m.P) (s := (Memory.spec 0).clientState s (rmqFillPowProg (m.powBase, m.b + 1)))
        hmb.1 (Or.inl (by dsimp [m, dsuMetaOf]; omega))
        (fun r hr => (rmqFillPowProg_spec m.powBase (m.b + 1) s).1 r (by omega))).2.2.1
      set s3 := (Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (rmqFillPowProg (m.powBase, m.b + 1)))
          (buildNextBitProg ((m.powBase, m.tblBase, m.b), m.P)))
        (fillRange ((m.microBase, m.P - 1), m.M))
      have h3 := frontier_fillRange m.microBase (m.P - 1) m.M
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (rmqFillPowProg (m.powBase, m.b + 1)))
          (buildNextBitProg ((m.powBase, m.tblBase, m.b), m.P)))
      have h4 := (initIdRangeProg_spec m.parBase (m.M + 1) s3).2.2.1
      exact h4.trans (h3.trans (h2.trans h1))
    have hv5 := validHistory_fillRange (base := m.rkBase) (val := 0) (len := m.M + 1) hwf4
      (by rw [hfr4]; dsimp [m, dsuMetaOf] at *; omega) (hf2n.of_le (by omega))
    refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
    refine validHistory_bind_step hv5 ?_
    have hwf5 := wellFormed_clientState hwf4 hv5
    set s5 := (Memory.spec 0).clientState s4 (fillRange ((m.rkBase, 0), m.M + 1))
    have hfr5 : s5.frontier = s.frontier := (frontier_fillRange _ _ _ _).trans hfr4
    have hv6 := validHistory_initIdRangeProg (base := m.rmBase) (len := m.M + 1) hwf5
      (by rw [hfr5]; dsimp [m, dsuMetaOf] at *; omega)
    refine validHistory_bind_step hv6 ?_
    have hwf6 := wellFormed_clientState hwf5 hv6
    have hfr6 : ((Memory.spec 0).clientState s5 (initIdRangeProg (m.rmBase, m.M + 1))).frontier =
        s.frontier := (initIdRangeProg_spec m.rmBase (m.M + 1) s5).2.2.1.trans hfr5
    have hv7 := validHistory_fillRange (base := a.sBase) (val := a.n + 1) (len := a.n) hwf6
      (by rw [hfr6]; omega) (hf2n.of_le (by omega))
    exact validHistory_bind_step hv7 (validHistory_pure _ _ _)

/-- Admissibility of `dsuPaintProg`. -/
theorem validHistory_dsuPaintProg {w : ℕ} {a : DSUPaintArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : DSUPaintValid a s.mem)
    (hfo : a.ordBase + a.cnt ≤ s.frontier) (hfl : a.outLBase + a.cnt ≤ s.frontier)
    (hfr : a.outRBase + a.cnt ≤ s.frontier) (hfp : a.outPBase + a.cnt ≤ s.frontier)
    (hfs : a.sBase + a.n ≤ s.frontier) (hfws : a.wsBase + dsuPaintWsSize a.n ≤ s.frontier)
    (hf2n : Fits w (2 * a.n + 4)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dsuPaintProg a)) := by
  have hn := hv.hn
  have hmb := dsuMetaOf_bounds hn
  set m := dsuMetaOf a
  obtain ⟨hmb_b1, hmb_bn, hmb_M1, hmb_Mn, hmb_Pb, hbd_end, hP_le⟩ := dsuMetaOf_core_bounds hn
  have hoLs := hv.outL_s; have hoLw := hv.outL_ws
  have hoRs := hv.outR_s; have hoRw := hv.outR_ws
  have hoPs := hv.outP_s; have hoPw := hv.outP_ws
  have horS := hv.ord_s; have horW := hv.ord_ws
  unfold dsuPaintProg dsuPaintBodyProg dsuPaintLoopProg; dsimp only
  refine validHistory_bind_step
    (validHistory_natLogProg (by omega)) ?_
  rw [natLogProg_spec, clientState_natLogProg]
  have hb_eq : (if Nat.log 2 a.n / 6 = 0 then 1 else Nat.log 2 a.n / 6) = m.b :=
    rmqBlockSize_eq_ite a.n
  have hM_eq : (a.n - 1) / m.b + 1 = m.M := rfl
  rw [hb_eq, hM_eq]
  refine validHistory_bind_step
    (validHistory_natLogProg (by omega)) ?_
  rw [natLogProg_spec, clientState_natLogProg]
  have hK_eq : Nat.log 2 m.M + 1 = m.K := rfl
  rw [hK_eq]
  refine validHistory_bind_step
    (validHistory_rmqPow2Prog (by have : dsuPaintWsSize a.n = 8 * a.n + 16 := rfl; omega)) ?_
  rw [(rmqPow2Prog_spec a.wsBase m.b s).1, (rmqPow2Prog_spec a.wsBase m.b s).2.1]
  have hP_eq : 2 ^ m.b = m.P := rfl
  have hm_eq : (⟨a.n, m.b, m.M, m.K, m.P, a.wsBase, a.wsBase + (m.b + 1),
      a.wsBase + (m.b + 1) + m.P * m.b, a.wsBase + (m.b + 1) + m.P * m.b + m.M,
      a.wsBase + (m.b + 1) + m.P * m.b + m.M + (m.M + 1),
      a.wsBase + (m.b + 1) + m.P * m.b + m.M + (m.M + 1) + (m.M + 1)⟩ : DSUPaintMeta) = m := rfl
  rw [hP_eq, hm_eq]
  have hv_init := validHistory_dsuPaintInitProg hwf hn hfs hfws hf2n
  refine validHistory_bind_step hv_init ?_
  have hwf7 := wellFormed_clientState hwf hv_init
  set s7 := (Memory.spec 0).clientState s (dsuPaintInitProg (a, m))
  have ⟨hp7, _, hs7_pres, hs7_fr, _, _⟩ := dsuPaintInitProg_spec (s := s) hn hv.s_ws
  have haux : ∀ rem j t, j + rem = a.cnt → Memory.WellFormed w t → t.frontier = s.frontier →
      PaintStateInv m a.sBase t.mem →
      (∀ addr, (addr < a.sBase ∨ a.sBase + a.n ≤ addr) →
        (addr < a.wsBase ∨ a.wsBase + dsuPaintWsSize a.n ≤ addr) → t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate paintAllStep (a, m) rem j)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro j t hsum hwft hfrt hpt hpres
      have hj_lt : j < a.cnt := by omega
      set idx := s.mem (a.ordBase + j)
      have ⟨hidx_lt, hord_eq, hl_eq, hr_eq, hp_eq⟩ := dsuPaint_read_eqs hv hj_lt hpres
      have ⟨hp1, hlrp, hr_lt⟩ := hv.run_valid idx hidx_lt
      have hv_st : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (paintAllStep ((a, m), j))) := by
        unfold paintAllStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [hord_eq]
        refine validHistory_read_bind (by omega) ?_
        rw [hl_eq]
        refine validHistory_read_bind (by omega) ?_
        rw [hr_eq]
        refine validHistory_read_bind (by omega) ?_
        rw [hp_eq]
        have hv_p := validHistory_paintOneIntervalProg (m := m) (sBase := a.sBase)
          (pos0 := s.mem (a.outLBase + idx))
          (rEnd := s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx))
          (val := 2 * s.mem (a.outPBase + idx)) hwft hpt
          (by dsimp [m, dsuMetaOf]; omega) (by dsimp [m, dsuMetaOf]; omega)
          (hf2n.of_le (by omega)) (by dsimp [m, dsuMetaOf]; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)
          (by dsimp [m, dsuMetaOf] at *; omega)
          (hf2n.of_le (by have := hmb.2.2.2.2.2.2.2.2.2.1; omega))
        exact validHistory_bind_step hv_p (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_st ?_
      have hwft' := wellFormed_clientState hwft hv_st
      have hpi := paintOneIntervalProg_spec (m := m) (sBase := a.sBase)
        (pos0 := s.mem (a.outLBase + idx))
        (rEnd := s.mem (a.outRBase + idx) + 1 - 2 * s.mem (a.outPBase + idx))
        (val := 2 * s.mem (a.outPBase + idx)) (s := t) hpt
        (by dsimp [m, dsuMetaOf]; omega) (by dsimp [m, dsuMetaOf]; omega)
      dsimp only at hpi
      have ⟨hstep_res, hstep_st⟩ := paintAllStep_exec (m := m) hord_eq hl_eq hr_eq hp_eq
      rw [hstep_res, hstep_st]
      exact ih (j + 1) _ (by omega) (hstep_st ▸ hwft') (hpi.2.2.2.1.trans hfrt) hpi.1
        fun addr ha1 ha2 =>
          (hpi.2.2.1 addr ha1
            (by dsimp [m, dsuMetaOf] at *; omega)
            (by dsimp [m, dsuMetaOf] at *; omega)
            (by dsimp [m, dsuMetaOf] at *; omega)
            (by dsimp [m, dsuMetaOf] at *; omega)).trans (hpres addr ha1 ha2)
  exact validHistory_bind_step
    (validHistory_bind_step (haux a.cnt 0 s7 (Nat.zero_add _) hwf7 hs7_fr hp7 hs7_pres)
      (validHistory_pure _ _ _))
    (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
