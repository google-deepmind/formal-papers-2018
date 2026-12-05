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

public import Papers.arxiv_1810_02099.WordRAM.ColorCountPasses

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Top-Down Pass (`ccTopDownLoop`) & Top-Level `colorCountProg`

Completes Hui's (1992) linear-time colour-set-size and nearest-good-ancestor-depth computation on
`LCPTree`:

- `ccTopDownLoop`: traverses `popOrder` in reverse (`m - 1` down to `0`), propagating the maximum
  weight `w[u]` among ancestors having at least `k'` distinct colours down to every leaf
  `leafGood[0..m]`.
- `colorCountProg`: combines initialization, `ccCorrLoop`, `ccBottomUpLoop`, and `ccTopDownLoop`
  in `O(m + k)` memory operations and `0` local work.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Pass 3: Top-down propagation of nearest good ancestor depth (`ccTopDownLoop`) -/

private def ccTopDownStep (p : ColorCountArgs × ℕ) : Memory.Prog ℕ := do
  let a := p.1; let step := p.2
  let leafSumBase := a.wsBase + a.k + a.m
  let corrSumBase := a.wsBase + a.k + 2 * a.m
  let nodeGoodBase := a.wsBase + a.k + 3 * a.m
  let u ← Memory.read (a.popBase + (a.m - 1 - step))
  let cur ← Memory.read (nodeGoodBase + u)
  let ls ← Memory.read (leafSumBase + u)
  let cs ← Memory.read (corrSumBase + u)
  let wu ← Memory.read (a.wBase + u)
  let d ← ccUpdateDepth ((cur, ls, cs), (a.k', wu))
  let lc ← Memory.read (a.leftBase + u)
  ccWriteChild ((nodeGoodBase, a.leafGoodBase, a.m), (lc, u, d))
  let rc ← Memory.read (a.rightBase + u)
  ccWriteChild ((nodeGoodBase, a.leafGoodBase, a.m), (rc, u + 1, d))
  pure (step + 1)

/-- Pass 3 of `colorCountProg`: propagates maximum good-ancestor weight top-down along reverse
`popOrder` to all leaves `leafGood[0..m]`. -/
def ccTopDownLoop (a : ColorCountArgs) : Memory.Prog Unit := do
  let _ ← iterate ccTopDownStep a a.m 0
  pure ()

/-- Linear-time Hui colour-set-size and nearest-good-ancestor program on `LCPTree`. -/
def colorCountProg (a : ColorCountArgs) : Memory.Prog Unit := do
  let prevBase := a.wsBase
  let corrBase := a.wsBase + a.k
  let nodeGoodBase := a.wsBase + a.k + 3 * a.m
  fillRange ((prevBase, a.m + 1), a.k)
  fillRange ((corrBase, 0), a.m)
  fillRange ((nodeGoodBase, 0), a.m)
  fillRange ((a.leafGoodBase, 0), a.m + 1)
  ccCorrLoop a
  ccBottomUpLoop a
  ccTopDownLoop a

private theorem ccTopDownLoop_spec {a : ColorCountArgs} {s : Memory.State}
    (hv : ColorCountValid a s.mem)
    (hls : ∀ u < a.m, s.mem (a.wsBase + a.k + a.m + u) =
      lcpTreeR (fun j => s.mem (a.wBase + j)) a.m u - lcpTreeL (fun j => s.mem (a.wBase + j)) u + 2)
    (hcs : ∀ u < a.m, s.mem (a.wsBase + a.k + 2 * a.m + u) =
      prevPairsCount (fun ℓ => s.mem (a.leafColBase + ℓ)) a.m
        (lcpTreeL (fun j => s.mem (a.wBase + j)) u)
        (lcpTreeR (fun j => s.mem (a.wBase + j)) a.m u + 1))
    (hng0 : ∀ u < a.m, s.mem (a.wsBase + a.k + 3 * a.m + u) = 0) :
    let w := fun j => s.mem (a.wBase + j)
    let col := fun ℓ => s.mem (a.leafColBase + ℓ)
    let s' := (Memory.spec 0).clientState s (ccTopDownLoop a)
    (∀ ℓ ≤ a.m, s'.mem (a.leafGoodBase + ℓ) = maxGoodAncestorWeight w col a.m a.k' ℓ) ∧
    (∀ addr,
      (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
      (addr < a.wsBase + a.k + 3 * a.m ∨ a.wsBase + a.k + 4 * a.m ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (ccTopDownLoop a) s ≤ 10 * a.m := by
  classical
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  set w := fun j => s.mem (a.wBase + j)
  set col := fun ℓ => s.mem (a.leafColBase + ℓ)
  let ngB := a.wsBase + a.k + 3 * a.m
  let goodPred : ℕ → Prop := fun v =>
    a.k' ≤ distinctColorsCount col (lcpTreeL w v) (lcpTreeR w a.m v + 1)
  let strictAncMax : ℕ → ℕ := fun u =>
    ((Finset.range a.m).filter (fun v =>
      lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v ∧ v ≠ u ∧ goodPred v)).sup w
  let ancMax : ℕ → ℕ := fun u =>
    ((Finset.range a.m).filter (fun v =>
      lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v ∧ goodPred v)).sup w
  have hanc_eq : ∀ u < a.m,
      ancMax u = if goodPred u then max (strictAncMax u) (w u) else strictAncMax u := by
    intro u hu
    have hsplit : (Finset.range a.m).filter (fun v =>
        lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v ∧ goodPred v) =
        if goodPred u then
          insert u ((Finset.range a.m).filter (fun v =>
            lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v ∧ v ≠ u ∧ goodPred v))
        else (Finset.range a.m).filter (fun v =>
            lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v ∧ v ≠ u ∧ goodPred v) := by
      have hLu := lcpTreeL_le w u; have hRu := le_lcpTreeR w a.m u
      split_ifs with hg <;>
        (ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; constructor)
      · rintro ⟨hvm, h1, h2, h3⟩
        by_cases hvu : v = u
        · exact Or.inl hvu
        · exact Or.inr ⟨hvm, h1, h2, hvu, h3⟩
      · rintro (rfl | ⟨hvm, h1, h2, _, h3⟩)
        · exact ⟨hu, hLu, hRu, hg⟩
        · exact ⟨hvm, h1, h2, h3⟩
      · rintro ⟨hvm, h1, h2, h3⟩
        exact ⟨hvm, h1, h2, fun h => by subst h; exact hg h3, h3⟩
      · rintro ⟨hvm, h1, h2, _, h3⟩; exact ⟨hvm, h1, h2, h3⟩
    dsimp only [ancMax, strictAncMax]; rw [hsplit]
    split_ifs with hg
    · rw [Finset.sup_insert]; exact max_comm _ _
    · rfl
  have hinv := iterate_invariant_of ccTopDownStep a
    (I := fun rem step t => step + rem = a.m ∧
      (∀ u < a.m,
        (∀ v < a.m, lcpTreeL w v ≤ u → u ≤ lcpTreeR w a.m v → v = u) →
          t.mem (ngB + u) = strictAncMax u) ∧
      (∀ q, a.m - step ≤ q → q < a.m →
        let v := s.mem (a.popBase + q)
        (s.mem (a.leftBase + v) = a.m → t.mem (a.leafGoodBase + v) = ancMax v) ∧
        (s.mem (a.leftBase + v) < a.m → t.mem (ngB + s.mem (a.leftBase + v)) = ancMax v) ∧
        (s.mem (a.rightBase + v) = a.m → t.mem (a.leafGoodBase + (v + 1)) = ancMax v) ∧
        (s.mem (a.rightBase + v) < a.m → t.mem (ngB + s.mem (a.rightBase + v)) = ancMax v)) ∧
      (∀ addr,
        (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
        (addr < ngB ∨ ngB + a.m ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem step t ⟨hsum, hroot, hdone, hpres, hfr⟩ => by
      have hstep : step < a.m := by omega
      have hlg_ws := hv.lg_ws
      have hro_eq : ∀ addr,
          (a.wBase ≤ addr ∧ addr < a.wBase + a.m) ∨
          (a.leftBase ≤ addr ∧ addr < a.leftBase + a.m) ∨
          (a.rightBase ≤ addr ∧ addr < a.rightBase + a.m) ∨
          (a.popBase ≤ addr ∧ addr < a.popBase + a.m) →
          t.mem addr = s.mem addr := fun addr ha => by
        apply hpres
        · by_contra hnot
          have hr := hv.ro_disj addr (Or.inl (by omega))
          rcases ha with h | h | h | h <;> omega
        · by_contra hnot
          have hr := hv.ro_disj addr (Or.inr (by dsimp [ngB] at hnot ⊢; omega))
          rcases ha with h | h | h | h <;> omega
      set p := a.m - 1 - step
      have hp : p < a.m := by omega
      have hu_eq : t.mem (a.popBase + p) = s.mem (a.popBase + p) :=
        hro_eq _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      set u := s.mem (a.popBase + p)
      have hu_lt : u < a.m := hv.pop_lt p hp
      have hcur_eq : t.mem (ngB + u) = strictAncMax u := by
        rcases lcpTree_root_or_child hv (u := u) with hr | ⟨v, hv_lt, hch⟩
        · exact hroot u hu_lt hr
        · obtain ⟨pv, hpv, hspv⟩ := hv.pop_surj v hv_lt
          have hrel := lcpTree_parent_of_strict_ancestor hv v hv_lt pv hpv hspv
          rcases hch with hlc | hrc
          · have hLsp := hv.left_spec v hv_lt; dsimp only at hLsp
            obtain ⟨⟨p', hp', hpp', hall⟩, _, _⟩ := hLsp.2.2 (by rw [hlc]; exact hu_lt)
            have hp'_eq : p' = p := hv.pop_inj p' hp' p hp (hpp'.trans hlc)
            have hp_lt_pv : p < pv := hp'_eq ▸ hall pv hpv hspv
            have hdv := (hdone pv (by omega) hpv).2.1
            rw [hspv, hlc] at hdv
            rw [hdv hu_lt]
            dsimp only [ancMax, strictAncMax]; congr 1; ext z
            simp only [Finset.mem_filter, Finset.mem_range]
            have hLrel := hrel.1 (by rw [hlc]; exact hu_lt) z
            rw [hlc] at hLrel
            exact ⟨fun ⟨hz, h1, h2, h3⟩ =>
              ⟨hz, ((hLrel hz).mpr ⟨h1, h2⟩).1, ((hLrel hz).mpr ⟨h1, h2⟩).2.1,
                ((hLrel hz).mpr ⟨h1, h2⟩).2.2, h3⟩,
              fun ⟨hz, h1, h2, h3, h4⟩ =>
                ⟨hz, ((hLrel hz).mp ⟨h1, h2, h3⟩).1, ((hLrel hz).mp ⟨h1, h2, h3⟩).2, h4⟩⟩
          · have hRsp := hv.right_spec pv hpv; dsimp only at hRsp; rw [hspv] at hRsp
            obtain ⟨⟨q, hqlt, hqq⟩, _, _⟩ := hRsp.2.2 (by rw [hrc]; exact hu_lt)
            have hq_eq : q = p := hv.pop_inj q (by omega) p hp (hqq.trans hrc)
            have hdv := (hdone pv (by omega) hpv).2.2.2
            rw [hspv, hrc] at hdv
            rw [hdv hu_lt]
            dsimp only [ancMax, strictAncMax]; congr 1; ext z
            simp only [Finset.mem_filter, Finset.mem_range]
            have hRrel := hrel.2.1 (by rw [hrc]; exact hu_lt) z
            rw [hrc] at hRrel
            exact ⟨fun ⟨hz, h1, h2, h3⟩ =>
              ⟨hz, ((hRrel hz).mpr ⟨h1, h2⟩).1, ((hRrel hz).mpr ⟨h1, h2⟩).2.1,
                ((hRrel hz).mpr ⟨h1, h2⟩).2.2, h3⟩,
              fun ⟨hz, h1, h2, h3, h4⟩ =>
                ⟨hz, ((hRrel hz).mp ⟨h1, h2, h3⟩).1, ((hRrel hz).mp ⟨h1, h2, h3⟩).2, h4⟩⟩
      have hls_eq : t.mem (a.wsBase + a.k + a.m + u) = lcpTreeR w a.m u - lcpTreeL w u + 2 :=
        (hpres _ (by rcases hlg_ws with h | h <;> omega) (by dsimp [ngB]; omega)).trans
          (hls u hu_lt)
      have hcs_eq : t.mem (a.wsBase + a.k + 2 * a.m + u) =
          prevPairsCount col a.m (lcpTreeL w u) (lcpTreeR w a.m u + 1) :=
        (hpres _ (by rcases hlg_ws with h | h <;> omega) (by dsimp [ngB]; omega)).trans
          (hcs u hu_lt)
      have hwu_eq : t.mem (a.wBase + u) = w u := hro_eq _ (Or.inl ⟨by omega, by omega⟩)
      have hlc_eq : t.mem (a.leftBase + u) = s.mem (a.leftBase + u) :=
        hro_eq _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have hrc_eq : t.mem (a.rightBase + u) = s.mem (a.rightBase + u) :=
        hro_eq _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hgood_iff : (prevPairsCount col a.m (lcpTreeL w u) (lcpTreeR w a.m u + 1) + a.k' ≤
          lcpTreeR w a.m u - lcpTreeL w u + 2) ↔ goodPred u := by
        have hLu := lcpTreeL_le w u; have hRu := le_lcpTreeR w a.m u
        have hRlt := lcpTreeR_lt (w := w) (m := a.m) hu_lt
        have hid := distinctColorsCount_add_prevPairsCount col a.m (lcpTreeL w u)
          (lcpTreeR w a.m u + 1) (by omega) (by omega)
        dsimp only [goodPred]; omega
      set lc := s.mem (a.leftBase + u)
      set rc := s.mem (a.rightBase + u)
      have hLsp := hv.left_spec u hu_lt; have hRsp := hv.right_spec p hp
      dsimp only at hLsp hRsp
      change lc ≤ a.m ∧ (lc = a.m → lcpTreeL w u = u) ∧
        (lc < a.m → _ ∧ lcpTreeL w u = lcpTreeL w lc ∧ lcpTreeR w a.m lc + 1 = u) at hLsp
      change rc ≤ a.m ∧ (rc = a.m → lcpTreeR w a.m u = u) ∧
        (rc < a.m → _ ∧ lcpTreeL w rc = u + 1 ∧ lcpTreeR w a.m u = lcpTreeR w a.m rc) at hRsp
      have hlc_le : lc ≤ a.m := hLsp.1
      have hrc_le : rc ≤ a.m := hRsp.1
      have hd_eq : (if prevPairsCount col a.m (lcpTreeL w u) (lcpTreeR w a.m u + 1) + a.k' ≤
          lcpTreeR w a.m u - lcpTreeL w u + 2 then max (strictAncMax u) (w u)
          else strictAncMax u) = ancMax u := by
        rw [hanc_eq u hu_lt]
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 (hgood_iff.mp h1))
        · exact False.elim (h1 (hgood_iff.mpr h2))
        · rfl
      have hlc_ne_rc : lc < a.m → rc < a.m → lc ≠ rc := fun hlc hrc heq => by
        obtain ⟨_, _, hRlc⟩ := hLsp.2.2 hlc
        obtain ⟨_, hLrc, _⟩ := hRsp.2.2 hrc
        have := le_lcpTreeR w a.m lc; have := lcpTreeL_le w rc; omega
      unfold ccTopDownStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hu_eq,
        clientResult_bind_read, clientState_bind_read, hcur_eq,
        clientResult_bind_read, clientState_bind_read, hls_eq,
        clientResult_bind_read, clientState_bind_read, hcs_eq,
        clientResult_bind_read, clientState_bind_read, hwu_eq,
        clientResult_bind, clientState_bind, clientResult_ccUpdateDepth,
        clientState_ccUpdateDepth, hd_eq,
        clientResult_bind_read, clientState_bind_read, hlc_eq,
        clientResult_bind, clientState_bind, clientState_ccWriteChild]
      set t1 : Memory.State :=
        if lc = a.m then ⟨Function.update t.mem (a.leafGoodBase + u) (ancMax u), t.frontier⟩
        else ⟨Function.update t.mem (ngB + lc) (ancMax u), t.frontier⟩
      have hrc_t1 : t1.mem (a.rightBase + u) = rc := by
        dsimp only [t1]
        have hdisj1 := (hv.ro_disj (a.leafGoodBase + u) (Or.inl (by omega))).2.2.1
        split_ifs with hlm <;> dsimp only
        · rw [Function.update_of_ne (by omega)]; exact hrc_eq
        · have hlc_lt : lc < a.m := by have := hLsp.1; omega
          have hdisj2 := (hv.ro_disj (ngB + lc)
            (Or.inr (by dsimp [ngB]; omega))).2.2.1
          rw [Function.update_of_ne (by omega)]; exact hrc_eq
      rw [clientResult_bind_read, clientState_bind_read, hrc_t1,
        clientResult_bind, clientState_bind, clientState_ccWriteChild,
        clientResult_pure, clientState_pure]
      set t2 : Memory.State := if rc = a.m then
          ⟨Function.update t1.mem (a.leafGoodBase + (u + 1)) (ancMax u), t1.frontier⟩
        else ⟨Function.update t1.mem (ngB + rc) (ancMax u), t1.frontier⟩
      have ht1_fr : t1.frontier = s.frontier := by dsimp only [t1]; split_ifs <;> exact hfr
      have ht2_fr : t2.frontier = s.frontier := by dsimp only [t2]; split_ifs <;> exact ht1_fr
      have ht2_ng_ne : ∀ x < a.m, (lc < a.m → x ≠ lc) → (rc < a.m → x ≠ rc) →
          t2.mem (ngB + x) = t.mem (ngB + x) := fun x hx hxl hxr => by
        have h1 : t1.mem (ngB + x) = t.mem (ngB + x) := by
          dsimp only [t1]; split_ifs with hlm <;> dsimp only
          · exact Function.update_of_ne (by dsimp [ngB]; rcases hlg_ws with h | h <;> omega) _ _
          · exact Function.update_of_ne (by have := hxl (by omega); omega) _ _
        dsimp only [t2]; split_ifs with hrm <;> dsimp only
        · rw [Function.update_of_ne (by dsimp [ngB]; rcases hlg_ws with h | h <;> omega)]; exact h1
        · rw [Function.update_of_ne (by have := hxr (by omega); omega)]; exact h1
      have ht2_lg_ne : ∀ ℓ ≤ a.m, (lc = a.m → ℓ ≠ u) → (rc = a.m → ℓ ≠ u + 1) →
          t2.mem (a.leafGoodBase + ℓ) = t.mem (a.leafGoodBase + ℓ) := fun ℓ hℓ h1 h2 => by
        have ht1' : t1.mem (a.leafGoodBase + ℓ) = t.mem (a.leafGoodBase + ℓ) := by
          dsimp only [t1]; split_ifs with hlm <;> dsimp only
          · exact Function.update_of_ne (by have := h1 hlm; omega) _ _
          · have hlc_lt : lc < a.m := by omega
            exact Function.update_of_ne (by dsimp [ngB]; rcases hlg_ws with h | h <;> omega) _ _
        dsimp only [t2]; split_ifs with hrm <;> dsimp only
        · rw [Function.update_of_ne (by have := h2 hrm; omega)]; exact ht1'
        · have hrc_lt : rc < a.m := by omega
          rw [Function.update_of_ne (by dsimp [ngB]; rcases hlg_ws with h | h <;> omega)]
          exact ht1'
      refine ⟨by omega, fun x hx hrt => ?_, fun q hq1 hq2 => ?_, fun addr h1 h2 => ?_, ht2_fr⟩
      · rw [ht2_ng_ne x hx
          (fun hlc heq => by
            subst heq; obtain ⟨_, hLeq, hReq⟩ := hLsp.2.2 hlc
            have hRlc := le_lcpTreeR w a.m lc
            have hRu := le_lcpTreeR w a.m u
            have := hrt u hu_lt (by rw [hLeq]; exact lcpTreeL_le w lc) (by omega)
            omega)
          (fun hrc heq => by
            subst heq; obtain ⟨_, hLeq, hReq⟩ := hRsp.2.2 hrc
            have hLu := lcpTreeL_le w u
            have hLrc := lcpTreeL_le w rc
            have := hrt u hu_lt (by omega) (by rw [hReq]; exact le_lcpTreeR w a.m rc)
            omega)]
        exact hroot x hx hrt
      · by_cases hqp : q = p
        · subst hqp
          refine ⟨fun hlm => ?_, fun hlt => ?_, fun hrm => ?_, fun hlt => ?_⟩
          · dsimp only [t2]
            have h1 : t1.mem (a.leafGoodBase + u) = ancMax u := by
              dsimp only [t1]; rw [ite_eq_left hlm]; exact Function.update_self _ _ _
            split_ifs with hrm <;> dsimp only
            · rw [Function.update_of_ne (by omega)]; exact h1
            · have hrc_lt : rc < a.m := by omega
              rw [Function.update_of_ne (by dsimp [ngB]; rcases hlg_ws with h | h <;> omega)]
              exact h1
          · dsimp only [t2]
            have h1 : t1.mem (ngB + lc) = ancMax u := by
              dsimp only [t1]; rw [ite_eq_right (by change lc < a.m at hlt; omega)]
              exact Function.update_self _ _ _
            split_ifs with hrm <;> dsimp only
            · rw [Function.update_of_ne (by dsimp [ngB]; rcases hlg_ws with h | h <;> omega)]
              exact h1
            · have hrc_lt : rc < a.m := by omega
              have hlt' : lc < a.m := hlt
              rw [Function.update_of_ne
                (fun heq => hlc_ne_rc hlt' hrc_lt (Nat.add_left_cancel heq))]
              exact h1
          · dsimp only [t2]; rw [ite_eq_left (show rc = a.m from hrm)]
            exact Function.update_self _ _ _
          · dsimp only [t2]; rw [ite_eq_right (by change rc < a.m at hlt; omega)]
            exact Function.update_self _ _ _
        · have hqp_gt : p < q := by clear hLsp hRsp hlc_ne_rc hlc_le hrc_le; omega
          have hdq := hdone q (by clear hLsp hRsp hlc_ne_rc hlc_le hrc_le; omega) hq2
          set v := s.mem (a.popBase + q)
          have hv_lt : v < a.m := hv.pop_lt q hq2
          have hvu_ne : v ≠ u := fun heq => hqp (hv.pop_inj q hq2 p hp heq)
          have hv_Lsp := hv.left_spec v hv_lt; have hv_Rsp := hv.right_spec q hq2
          dsimp only at hv_Lsp hv_Rsp
          change _ ≤ a.m ∧ (_ → lcpTreeL w v = v) ∧ _ at hv_Lsp
          change _ ≤ a.m ∧ (_ → lcpTreeR w a.m v = v) ∧ _ at hv_Rsp
          have hno_child : ∀ c < a.m,
              (s.mem (a.leftBase + v) = c ∨ s.mem (a.rightBase + v) = c) →
              (lc < a.m → c ≠ lc) ∧ (rc < a.m → c ≠ rc) := fun c hc hcv => by
            have hrel_v := lcpTree_parent_of_strict_ancestor hv v hv_lt q hq2 rfl
            have hrel_u := lcpTree_parent_of_strict_ancestor hv u hu_lt p hp rfl
            have hv_self : lcpTreeL w v ≤ v ∧ v ≤ lcpTreeR w a.m v :=
              ⟨lcpTreeL_le w v, le_lcpTreeR w a.m v⟩
            have hu_self : lcpTreeL w u ≤ u ∧ u ≤ lcpTreeR w a.m u :=
              ⟨lcpTreeL_le w u, le_lcpTreeR w a.m u⟩
            have hc_v : lcpTreeL w v ≤ c ∧ c ≤ lcpTreeR w a.m v ∧ v ≠ c := by
              rcases hcv with hlv | hrv
              · have := (hrel_v.1 (by rw [hlv]; exact hc) v hv_lt).mpr hv_self
                rw [hlv] at this; exact this
              · have := (hrel_v.2.1 (by rw [hrv]; exact hc) v hv_lt).mpr hv_self
                rw [hrv] at this; exact this
            refine ⟨fun hlc heq => ?_, fun hrc heq => ?_⟩
            · subst heq
              have hvu_anc := (hrel_u.1 hlc v hv_lt).mp hc_v
              have huc := (hrel_u.1 hlc u hu_lt).mpr hu_self
              have huv_anc : lcpTreeL w u ≤ v ∧ v ≤ lcpTreeR w a.m u := by
                rcases hcv with hlv | hrv
                · have h1 := (hrel_v.1 (by rw [hlv]; exact hlc) u hu_lt).mp; rw [hlv] at h1
                  exact h1 huc
                · have h1 := (hrel_v.2.1 (by rw [hrv]; exact hlc) u hu_lt).mp; rw [hrv] at h1
                  exact h1 huc
              have hlt1 := lcpTree_pop_mono hv hq2 hp rfl rfl hvu_anc.1 hvu_anc.2 hvu_ne
              have hlt2 := lcpTree_pop_mono hv hp hq2 rfl rfl huv_anc.1 huv_anc.2 hvu_ne.symm
              omega
            · subst heq
              have hvu_anc := (hrel_u.2.1 hrc v hv_lt).mp hc_v
              have huc := (hrel_u.2.1 hrc u hu_lt).mpr hu_self
              have huv_anc : lcpTreeL w u ≤ v ∧ v ≤ lcpTreeR w a.m u := by
                rcases hcv with hlv | hrv
                · have h1 := (hrel_v.1 (by rw [hlv]; exact hrc) u hu_lt).mp; rw [hlv] at h1
                  exact h1 huc
                · have h1 := (hrel_v.2.1 (by rw [hrv]; exact hrc) u hu_lt).mp; rw [hrv] at h1
                  exact h1 huc
              have hlt1 := lcpTree_pop_mono hv hq2 hp rfl rfl hvu_anc.1 hvu_anc.2 hvu_ne
              have hlt2 := lcpTree_pop_mono hv hp hq2 rfl rfl huv_anc.1 huv_anc.2 hvu_ne.symm
              omega
          refine ⟨fun hlm => ?_, fun hlt => ?_, fun hrm => ?_, fun hlt => ?_⟩
          · rw [ht2_lg_ne v (by omega) (fun _ => hvu_ne) (fun hrm' heq => by
              have hLu := hv_Lsp.2.1 hlm
              have hRu := hRsp.2.1 hrm'
              have h1 := lcpTreeL_spec_pred (w := w) (k := v) (by omega)
              have h2 := lcpTreeR_spec_succ (w := w) (m := a.m) (k := u) hu_lt (by omega)
              rw [hLu, heq, Nat.add_sub_cancel] at h1; rw [hRu] at h2; omega)]
            exact hdq.1 hlm
          · have hno := hno_child _ hlt (Or.inl rfl)
            rw [ht2_ng_ne _ hlt hno.1 hno.2]; exact hdq.2.1 hlt
          · rw [ht2_lg_ne (v + 1) (by omega) (fun hlm' heq => by
              have hLu := hLsp.2.1 hlm'
              have hRv := hv_Rsp.2.1 hrm
              have h1 := lcpTreeL_spec_pred (w := w) (k := u) (by omega)
              have h2 := lcpTreeR_spec_succ (w := w) (m := a.m) (k := v) hv_lt (by omega)
              rw [hLu, ← heq, Nat.add_sub_cancel] at h1; rw [hRv] at h2; omega)
              (fun _ heq => hvu_ne (by omega))]
            exact hdq.2.2.1 hrm
          · have hno := hno_child _ hlt (Or.inr rfl)
            rw [ht2_ng_ne _ hlt hno.1 hno.2]; exact hdq.2.2.2 hlt
      · have ht1_p : t1.mem addr = t.mem addr := by
          dsimp only [t1]; split_ifs with hlm <;> dsimp only
          · exact Function.update_of_ne (by omega) _ _
          · have hlc_lt : lc < a.m := by omega
            exact Function.update_of_ne (by dsimp [ngB] at h2 ⊢; omega) _ _
        dsimp only [t2]; split_ifs with hrm <;> dsimp only
        · rw [Function.update_of_ne (by omega), ht1_p]; exact hpres addr h1 h2
        · have hrc_lt : rc < a.m := by omega
          rw [Function.update_of_ne (by dsimp [ngB] at h2 ⊢; omega), ht1_p]; exact hpres addr h1 h2)
    (n := a.m) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun u hu hrt => by
      rw [hng0 u hu]; symm
      dsimp only [strictAncMax]
      have hemp : (Finset.range a.m).filter (fun v =>
          lcpTreeL w v ≤ u ∧ u ≤ lcpTreeR w a.m v ∧ v ≠ u ∧ goodPred v) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨hv_lt, h1, h2, h3, _⟩; exact h3 (hrt v hv_lt h1 h2)
      rw [hemp, Finset.sup_empty]; rfl,
      fun _ h1 h2 => by omega, fun _ _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of ccTopDownStep 10 a
    (fun step t => by
      unfold ccTopDownStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_ccUpdateDepth, clientState_ccUpdateDepth,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_ccWriteChild,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_ccWriteChild, memoryCost_pure]; omega) a.m 0 s
  dsimp only
  unfold ccTopDownLoop
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  have hstep_eq : (Memory.spec 0).clientResult s (iterate ccTopDownStep a a.m 0) = a.m := by
    have := hinv.1; omega
  refine ⟨fun ℓ hℓ => ?_, fun addr h1 h2 => hinv.2.2.2.1 addr h1 (by dsimp [ngB]; omega),
    hinv.2.2.2.2, by omega⟩
  rcases lcpTree_leaf_parent hv hℓ with ⟨hℓm, hlm⟩ | ⟨hℓ0, hrm⟩
  · obtain ⟨p, hp, hsp⟩ := hv.pop_surj ℓ hℓm
    have hd := (hinv.2.2.1 p (by omega) hp).1
    rw [hsp] at hd
    rw [hd hlm]
    have hrel := (lcpTree_parent_of_strict_ancestor hv ℓ hℓm p hp hsp).2.2.1 hlm
    apply le_antisymm
    · dsimp only [ancMax]
      refine Finset.sup_le fun v hvS => ?_
      obtain ⟨hvm, h1, h2, h3⟩ := Finset.mem_filter.mp hvS
      have hvm' := Finset.mem_range.mp hvm
      have hcov := (hrel v hvm').mpr ⟨h1, h2⟩
      exact (maxGoodAncestorWeight_spec w col a.m a.k' ℓ).1 v hvm' hcov.1 hcov.2 h3
    · by_cases h0 : maxGoodAncestorWeight w col a.m a.k' ℓ = 0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨v, hvm, h1, h2, h3, hveq⟩ :=
          (maxGoodAncestorWeight_spec w col a.m a.k' ℓ).2 (Nat.pos_of_ne_zero h0)
        rw [← hveq]
        have hcov := (hrel v hvm).mp ⟨h1, h2⟩
        exact Finset.le_sup (f := w)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvm, hcov.1, hcov.2, h3⟩)
  · obtain ⟨p, hp, hsp⟩ := hv.pop_surj (ℓ - 1) (by omega)
    have hd := (hinv.2.2.1 p (by omega) hp).2.2.1
    rw [hsp, show ℓ - 1 + 1 = ℓ by omega] at hd
    rw [hd hrm]
    have hrel := (lcpTree_parent_of_strict_ancestor hv (ℓ - 1) (by omega) p hp hsp).2.2.2 hrm
    rw [show ℓ - 1 + 1 = ℓ by omega] at hrel
    apply le_antisymm
    · dsimp only [ancMax]
      refine Finset.sup_le fun v hvS => ?_
      obtain ⟨hvm, h1, h2, h3⟩ := Finset.mem_filter.mp hvS
      have hvm' := Finset.mem_range.mp hvm
      have hcov := (hrel v hvm').mpr ⟨h1, h2⟩
      exact (maxGoodAncestorWeight_spec w col a.m a.k' ℓ).1 v hvm' hcov.1 hcov.2 h3
    · by_cases h0 : maxGoodAncestorWeight w col a.m a.k' ℓ = 0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨v, hvm, h1, h2, h3, hveq⟩ :=
          (maxGoodAncestorWeight_spec w col a.m a.k' ℓ).2 (Nat.pos_of_ne_zero h0)
        rw [← hveq]
        have hcov := (hrel v hvm).mp ⟨h1, h2⟩
        exact Finset.le_sup (f := w)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvm, hcov.1, hcov.2, h3⟩)

private theorem ccTopDownStep_pres {a : ColorCountArgs} {s t : Memory.State} {step : ℕ}
    (hv : ColorCountValid a s.mem) (hstep : step < a.m)
    (hpres : ∀ addr,
      (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
      (addr < a.wsBase + a.k + 3 * a.m ∨ a.wsBase + a.k + 4 * a.m ≤ addr) →
      t.mem addr = s.mem addr) :
    let res := (Memory.spec 0).clientResult t (ccTopDownStep (a, step))
    let t' := (Memory.spec 0).clientState t (ccTopDownStep (a, step))
    res = step + 1 ∧ t'.frontier = t.frontier ∧
    (∀ addr,
      (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
      (addr < a.wsBase + a.k + 3 * a.m ∨ a.wsBase + a.k + 4 * a.m ≤ addr) →
      t'.mem addr = s.mem addr) := by
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have hvt : ColorCountValid a t.mem := colorCountValid_of_pres hv (fun addr h1 h2 =>
    hpres addr h1 (by omega))
  dsimp only
  unfold ccTopDownStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind, clientState_bind, clientState_ccUpdateDepth,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind, clientState_bind, clientState_ccWriteChild]
  have hu_lt := hvt.pop_lt (a.m - 1 - step) (by omega)
  have hlc_le := (hvt.left_spec _ hu_lt).1
  set u := t.mem (a.popBase + (a.m - 1 - step))
  set lc := t.mem (a.leftBase + u)
  set d := (Memory.spec 0).clientResult t (ccUpdateDepth
    ((t.mem (a.wsBase + a.k + 3 * a.m + u), t.mem (a.wsBase + a.k + a.m + u),
      t.mem (a.wsBase + a.k + 2 * a.m + u)), (a.k', t.mem (a.wBase + u))))
  set t1 : Memory.State :=
    if lc = a.m then ⟨Function.update t.mem (a.leafGoodBase + u) d, t.frontier⟩
    else ⟨Function.update t.mem (a.wsBase + a.k + 3 * a.m + lc) d, t.frontier⟩
  have hrc_le : t1.mem (a.rightBase + u) ≤ a.m := by
    have hrc0 := (hvt.right_spec (a.m - 1 - step) (by omega)).1
    dsimp only [t1]; split_ifs with hlm <;> dsimp only
    · have hdisj := (hv.ro_disj (a.leafGoodBase + u) (Or.inl (by omega))).2.2.1
      rw [Function.update_of_ne (by omega)]; exact hrc0
    · have hdisj := (hv.ro_disj (a.wsBase + a.k + 3 * a.m + lc)
        (Or.inr (by omega))).2.2.1
      rw [Function.update_of_ne (by omega)]; exact hrc0
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind, clientState_bind, clientState_ccWriteChild,
    clientResult_pure, clientState_pure]
  have ht1_fr : t1.frontier = t.frontier := by dsimp only [t1]; split_ifs <;> rfl
  refine ⟨rfl, by split_ifs <;> exact ht1_fr, fun addr h1 h2 => ?_⟩
  have ht1_p : t1.mem addr = t.mem addr := by
    dsimp only [t1]; split_ifs with hlm <;> dsimp only
    · exact Function.update_of_ne (by omega) _ _
    · have hlc_lt : lc < a.m := by have := hlc_le; omega
      exact Function.update_of_ne (by omega) _ _
  split_ifs <;> (dsimp only; rw [Function.update_of_ne (by omega), ht1_p]; exact hpres addr h1 h2)

private theorem ccTopDownStep_realizes :
    Realizes .exact ccTopDownStep (WordEncoding.encode (α := ColorCountArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let a := p.1; let step := p.2
        ColorCountValid a s.mem ∧ step < a.m ∧
        (∀ u < a.m, s.mem (a.wsBase + a.k + 2 * a.m + u) ≤ a.m + 1) ∧
        Fits w (a.wBase + a.m) ∧ Fits w (a.leftBase + a.m) ∧ Fits w (a.rightBase + a.m) ∧
        Fits w (a.popBase + a.m) ∧ Fits w (a.leafGoodBase + a.m + 1) ∧
        Fits w (a.wsBase + colorCountWsSize a.m a.k) ∧ Fits w (a.m + 1 + a.k'))
      (fun _ _ => 0) := by
  unfold ccTopDownStep
  realize [ccUpdateDepth_realizes, ccWriteChild_realizes]
  all_goals
    obtain ⟨hv, hstep, hcs, hfw, hfl, hfr, hfp, hflg, hfws, hfmk⟩ := h
    have hcc_ws : colorCountWsSize d.1.m d.1.k = 4 * d.1.m + d.1.k := rfl
    have hu_lt := hv.pop_lt (d.1.m - 1 - d.2) (by omega)
    have hlc_le := (hv.left_spec _ hu_lt).1
    have hrc_le := (hv.right_spec (d.1.m - 1 - d.2) (by omega)).1
    try rw [clientState_ccUpdateDepth]
    try first
      | exact hfw.of_le (by omega)
      | exact hfl.of_le (by omega)
      | exact hfr.of_le (by omega)
      | exact hfp.of_le (by omega)
      | exact hflg.of_le (by omega)
      | exact hfws.of_le (by omega)
      | (have := hcs _ hu_lt; exact hfmk.of_le (by omega))
      | omega
  rw [clientState_ccWriteChild]
  split_ifs with hlm
  · have hdisj := (hv.ro_disj (d.1.leafGoodBase + s.mem (d.1.popBase + (d.1.m - 1 - d.2)))
      (Or.inl (by omega))).2.2.1
    dsimp only; rw [Function.update_of_ne (by omega)]; exact hrc_le
  · have hdisj := (hv.ro_disj (d.1.wsBase + d.1.k + 3 * d.1.m +
      s.mem (d.1.leftBase + s.mem (d.1.popBase + (d.1.m - 1 - d.2))))
      (Or.inr (by omega))).2.2.1
    dsimp only; rw [Function.update_of_ne (by omega)]; exact hrc_le

private theorem ccTopDownLoop_realizes :
    Realizes .exact ccTopDownLoop (WordEncoding.encode (α := ColorCountArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        ColorCountValid a s.mem ∧
        (∀ u < a.m, s.mem (a.wsBase + a.k + 2 * a.m + u) ≤ a.m + 1) ∧
        Fits w (a.wBase + a.m) ∧ Fits w (a.leftBase + a.m) ∧ Fits w (a.rightBase + a.m) ∧
        Fits w (a.popBase + a.m) ∧ Fits w (a.leafGoodBase + a.m + 1) ∧
        Fits w (a.wsBase + colorCountWsSize a.m a.k) ∧ Fits w (a.m + 1 + a.k'))
      (fun _ _ => 0) := by
  unfold ccTopDownLoop
  realize [ccTopDownStep_realizes]
  obtain ⟨hv, hcs, hfw, hfl, hfr, hfp, hflg, hfws, hfmk⟩ := h
  have hcc_ws : colorCountWsSize d.m d.k = 4 * d.m + d.k := rfl
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem step t => step + rem = d.m ∧
      (∀ addr,
        (addr < d.leafGoodBase ∨ d.leafGoodBase + (d.m + 1) ≤ addr) →
        (addr < d.wsBase + d.k + 3 * d.m ∨ d.wsBase + d.k + 4 * d.m ≤ addr) →
        t.mem addr = s.mem addr))
    (fun rem step t ⟨hsum, hpres⟩ => by
      have hvt : ColorCountValid d t.mem := colorCountValid_of_pres hv (fun addr h1 h2 =>
        hpres addr h1 (by omega))
      have hlg_ws := hv.lg_ws
      have hcs_t : ∀ u < d.m, t.mem (d.wsBase + d.k + 2 * d.m + u) ≤ d.m + 1 := fun u hu => by
        rw [hpres _ (by rcases hlg_ws with h | h <;> omega) (by omega)]; exact hcs u hu
      have hst := ccTopDownStep_pres (step := step) hv (by omega) hpres
      dsimp only at hst ⊢
      refine ⟨⟨hvt, by omega, hcs_t, hfw, hfl, hfr, hfp, hflg, hfws, hfmk⟩, ?_⟩
      rw [hst.1]; exact ⟨by omega, hst.2.2⟩)
    ⟨Nat.zero_add _, fun _ _ _ => rfl⟩

private theorem validHistory_ccTopDownLoop {w : ℕ} {a : ColorCountArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : ColorCountValid a s.mem)
    (hw_fr : a.wBase + a.m ≤ s.frontier) (hl_fr : a.leftBase + a.m ≤ s.frontier)
    (hr_fr : a.rightBase + a.m ≤ s.frontier) (hp_fr : a.popBase + a.m ≤ s.frontier)
    (hlg_fr : a.leafGoodBase + a.m + 1 ≤ s.frontier)
    (hws_fr : a.wsBase + colorCountWsSize a.m a.k ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (ccTopDownLoop a)) := by
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have haux : ∀ rem step t, step + rem = a.m → Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ addr,
        (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
        (addr < a.wsBase + a.k + 3 * a.m ∨ a.wsBase + a.k + 4 * a.m ≤ addr) →
        t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate ccTopDownStep a rem step)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro step t hsum hwft hfrt hpres
      have hvt := colorCountValid_of_pres hv (fun addr h1 h2 =>
        hpres addr h1 (by omega))
      have hu_lt := hvt.pop_lt (a.m - 1 - step) (by omega)
      have hlc_le := (hvt.left_spec _ hu_lt).1
      have hrc_le := (hvt.right_spec (a.m - 1 - step) (by omega)).1
      have hv_step : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (ccTopDownStep (a, step))) := by
        unfold ccTopDownStep; dsimp only
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
            (validHistory_read_bind (by omega) ?_))))
        refine validHistory_bind_step (validHistory_ccUpdateDepth w _ _ _ _ _ _) ?_
        rw [clientResult_ccUpdateDepth, clientState_ccUpdateDepth]
        set u := t.mem (a.popBase + (a.m - 1 - step))
        set d := if t.mem (a.wsBase + a.k + 2 * a.m + u) + a.k' ≤
            t.mem (a.wsBase + a.k + a.m + u) then
          max (t.mem (a.wsBase + a.k + 3 * a.m + u)) (t.mem (a.wBase + u))
        else t.mem (a.wsBase + a.k + 3 * a.m + u)
        have hfd : Fits w d := by
          dsimp only [d]; split_ifs
          · rcases le_total (t.mem (a.wsBase + a.k + 3 * a.m + u)) (t.mem (a.wBase + u)) with
              hle | hle
            · rw [max_eq_right hle]; exact hwft.mem_fits _
            · rw [max_eq_left hle]; exact hwft.mem_fits _
          · exact hwft.mem_fits _
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_bind_step
          (validHistory_ccWriteChild hlc_le (by omega) (by omega) (by omega) hfd) ?_
        rw [clientState_ccWriteChild]
        set t1 : Memory.State := if t.mem (a.leftBase + u) = a.m then
            ⟨Function.update t.mem (a.leafGoodBase + u) d, t.frontier⟩
          else ⟨Function.update t.mem (a.wsBase + a.k + 3 * a.m + t.mem (a.leftBase + u)) d,
            t.frontier⟩
        have ht1_fr : t1.frontier = s.frontier := by dsimp only [t1]; split_ifs <;> exact hfrt
        have hrc_t1 : t1.mem (a.rightBase + u) ≤ a.m := by
          dsimp only [t1]; split_ifs with hlm <;> dsimp only
          · have hdisj := (hv.ro_disj (a.leafGoodBase + u) (Or.inl (by omega))).2.2.1
            rw [Function.update_of_ne (by omega)]; exact hrc_le
          · have hdisj := (hv.ro_disj (a.wsBase + a.k + 3 * a.m + t.mem (a.leftBase + u))
              (Or.inr (by omega))).2.2.1
            rw [Function.update_of_ne (by omega)]; exact hrc_le
        refine validHistory_read_bind (by rw [ht1_fr]; omega) ?_
        exact validHistory_bind_step
          (validHistory_ccWriteChild hrc_t1 (by omega) (by rw [ht1_fr]; omega)
            (by rw [ht1_fr]; omega) hfd) (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_step ?_
      have hwft' := wellFormed_clientState hwft hv_step
      have hst := ccTopDownStep_pres (step := step) hv (by omega) hpres
      dsimp only at hst
      rw [hst.1]
      exact ih (step + 1) _ (by omega) hwft' (hst.2.1.trans hfrt) hst.2.2
  unfold ccTopDownLoop
  exact validHistory_bind_step (haux a.m 0 s (Nat.zero_add _) hwf rfl (fun _ _ _ => rfl))
    (validHistory_pure _ _ _)

/-! ## Shared pipeline states and top-level `colorCountProg` theorems -/

private noncomputable def ccS1 (a : ColorCountArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (fillRange ((a.wsBase, a.m + 1), a.k))

private noncomputable def ccS2 (a : ColorCountArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ccS1 a s) (fillRange ((a.wsBase + a.k, 0), a.m))

private noncomputable def ccS3 (a : ColorCountArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ccS2 a s) (fillRange ((a.wsBase + a.k + 3 * a.m, 0), a.m))

private noncomputable def ccS4 (a : ColorCountArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ccS3 a s) (fillRange ((a.leafGoodBase, 0), a.m + 1))

private noncomputable def ccS5 (a : ColorCountArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ccS4 a s) (ccCorrLoop a)

private noncomputable def ccS6 (a : ColorCountArgs) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ccS5 a s) (ccBottomUpLoop a)

private structure CCStagesSpec (a : ColorCountArgs) (s : Memory.State) : Prop where
  hfr1 : (ccS1 a s).frontier = s.frontier
  hfr2 : (ccS2 a s).frontier = s.frontier
  hfr3 : (ccS3 a s).frontier = s.frontier
  hfr4 : (ccS4 a s).frontier = s.frontier
  hfr5 : (ccS5 a s).frontier = s.frontier
  hfr6 : (ccS6 a s).frontier = s.frontier
  hv4 : ColorCountValid a (ccS4 a s).mem
  hprev4 : ∀ c < a.k, (ccS4 a s).mem (a.wsBase + c) = a.m + 1
  hcorr4 : ∀ u < a.m, (ccS4 a s).mem (a.wsBase + a.k + u) = 0
  hv5 : ColorCountValid a (ccS5 a s).mem
  hcorr5 : ∀ u < a.m, (ccS5 a s).mem (a.wsBase + a.k + u) =
    corrTarget (fun j => (ccS5 a s).mem (a.wBase + j))
      (fun ℓ => (ccS5 a s).mem (a.leafColBase + ℓ)) a.m (a.m + 1) u
  hv6 : ColorCountValid a (ccS6 a s).mem
  hls6 : ∀ u < a.m, (ccS6 a s).mem (a.wsBase + a.k + a.m + u) =
    lcpTreeR (fun j => (ccS6 a s).mem (a.wBase + j)) a.m u -
      lcpTreeL (fun j => (ccS6 a s).mem (a.wBase + j)) u + 2
  hcs6 : ∀ u < a.m, (ccS6 a s).mem (a.wsBase + a.k + 2 * a.m + u) =
    prevPairsCount (fun ℓ => (ccS6 a s).mem (a.leafColBase + ℓ)) a.m
      (lcpTreeL (fun j => (ccS6 a s).mem (a.wBase + j)) u)
      (lcpTreeR (fun j => (ccS6 a s).mem (a.wBase + j)) a.m u + 1)
  hng6 : ∀ u < a.m, (ccS6 a s).mem (a.wsBase + a.k + 3 * a.m + u) = 0
  hpres6 : ∀ addr,
    (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
    (addr < a.wsBase ∨ a.wsBase + colorCountWsSize a.m a.k ≤ addr) →
    (ccS6 a s).mem addr = s.mem addr
  hcost5 : memoryCost (ccCorrLoop a) (ccS4 a s) ≤ 27 * (a.m + 1)
  hcost6 : memoryCost (ccBottomUpLoop a) (ccS5 a s) ≤ 12 * a.m

private theorem buildCCStages {a : ColorCountArgs} {s : Memory.State}
    (hv : ColorCountValid a s.mem) : CCStagesSpec a s := by
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have hlg_ws := hv.lg_ws
  have ⟨hs1_f, hs1_p⟩ := fillRange_spec a.wsBase (a.m + 1) a.k s
  have hfr1 : (ccS1 a s).frontier = s.frontier := frontier_fillRange _ _ _ _
  have ⟨hs2_f, hs2_p⟩ := fillRange_spec (a.wsBase + a.k) 0 a.m (ccS1 a s)
  have hfr2 : (ccS2 a s).frontier = s.frontier := (frontier_fillRange _ _ _ _).trans hfr1
  have ⟨hs3_f, hs3_p⟩ := fillRange_spec (a.wsBase + a.k + 3 * a.m) 0 a.m (ccS2 a s)
  have hfr3 : (ccS3 a s).frontier = s.frontier := (frontier_fillRange _ _ _ _).trans hfr2
  have ⟨hs4_f, hs4_p⟩ := fillRange_spec a.leafGoodBase 0 (a.m + 1) (ccS3 a s)
  have hfr4 : (ccS4 a s).frontier = s.frontier := (frontier_fillRange _ _ _ _).trans hfr3
  have hs4_pres : ∀ addr,
      (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + colorCountWsSize a.m a.k ≤ addr) →
      (ccS4 a s).mem addr = s.mem addr := fun addr h1 h2 => by
    exact (hs4_p addr h1).trans ((hs3_p addr (by omega)).trans
      ((hs2_p addr (by omega)).trans (hs1_p addr (by omega))))
  have hv4 := colorCountValid_of_pres hv hs4_pres
  have hprev4 : ∀ c < a.k, (ccS4 a s).mem (a.wsBase + c) = a.m + 1 := fun c hc =>
    (hs4_p _ (by rcases hlg_ws with h | h <;> omega)).trans
      ((hs3_p _ (by omega)).trans ((hs2_p _ (by omega)).trans (hs1_f c hc)))
  have hcorr4 : ∀ u < a.m, (ccS4 a s).mem (a.wsBase + a.k + u) = 0 := fun u hu =>
    (hs4_p _ (by rcases hlg_ws with h | h <;> omega)).trans
      ((hs3_p _ (by omega)).trans (hs2_f u hu))
  have h5 := ccCorrLoop_spec hv4 hprev4 hcorr4
  have h5_eq : (Memory.spec 0).clientState (ccS4 a s) (ccCorrLoop a) = ccS5 a s := rfl
  rw [h5_eq] at h5
  have hfr5 : (ccS5 a s).frontier = s.frontier := h5.2.2.1.trans hfr4
  have hs5_pres : ∀ addr,
      (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + colorCountWsSize a.m a.k ≤ addr) →
      (ccS5 a s).mem addr = s.mem addr := fun addr h1 h2 =>
    (h5.2.1 addr (by omega)).trans (hs4_pres addr h1 h2)
  have hv5 := colorCountValid_of_pres hv hs5_pres
  have hro45 : ∀ addr,
      (a.wBase ≤ addr ∧ addr < a.wBase + a.m) ∨
      (a.leafColBase ≤ addr ∧ addr < a.leafColBase + (a.m + 1)) →
      (ccS5 a s).mem addr = (ccS4 a s).mem addr := fun addr ha => by
    apply h5.2.1; by_contra hnot
    have hr := hv.ro_disj addr (Or.inr (by omega))
    rcases ha with h | h <;> omega
  have hcorr5 : ∀ u < a.m, (ccS5 a s).mem (a.wsBase + a.k + u) =
      corrTarget (fun j => (ccS5 a s).mem (a.wBase + j))
        (fun ℓ => (ccS5 a s).mem (a.leafColBase + ℓ)) a.m (a.m + 1) u := fun u hu => by
    rw [h5.1 u hu]
    exact corrTarget_congr le_rfl (fun j hj => (hro45 _ (Or.inl ⟨by omega, by omega⟩)).symm)
      (fun ℓ hℓ => (hro45 _ (Or.inr ⟨by omega, by omega⟩)).symm)
  have h6 := ccBottomUpLoop_spec hv5 hcorr5
  have h6_eq : (Memory.spec 0).clientState (ccS5 a s) (ccBottomUpLoop a) = ccS6 a s := rfl
  rw [h6_eq] at h6
  have hfr6 : (ccS6 a s).frontier = s.frontier := h6.2.2.1.trans hfr5
  have hs6_pres : ∀ addr,
      (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + colorCountWsSize a.m a.k ≤ addr) →
      (ccS6 a s).mem addr = s.mem addr := fun addr h1 h2 =>
    (h6.2.1 addr (by omega)).trans (hs5_pres addr h1 h2)
  have hv6 := colorCountValid_of_pres hv hs6_pres
  have hro56 : ∀ addr,
      (a.wBase ≤ addr ∧ addr < a.wBase + a.m) ∨
      (a.leafColBase ≤ addr ∧ addr < a.leafColBase + (a.m + 1)) →
      (ccS6 a s).mem addr = (ccS5 a s).mem addr := fun addr ha => by
    apply h6.2.1; by_contra hnot
    have hr := hv.ro_disj addr (Or.inr (by omega))
    rcases ha with h | h <;> omega
  have hw56 : ∀ j < a.m, (ccS5 a s).mem (a.wBase + j) = (ccS6 a s).mem (a.wBase + j) :=
    fun j hj => (hro56 _ (Or.inl ⟨by omega, by omega⟩)).symm
  have hls6 : ∀ u < a.m, (ccS6 a s).mem (a.wsBase + a.k + a.m + u) =
      lcpTreeR (fun j => (ccS6 a s).mem (a.wBase + j)) a.m u -
        lcpTreeL (fun j => (ccS6 a s).mem (a.wBase + j)) u + 2 := fun u hu => by
    rw [(h6.1 u hu).1, lcpTreeL_congr hu hw56, lcpTreeR_congr hu hw56]
  have hcs6 : ∀ u < a.m, (ccS6 a s).mem (a.wsBase + a.k + 2 * a.m + u) =
      prevPairsCount (fun ℓ => (ccS6 a s).mem (a.leafColBase + ℓ)) a.m
        (lcpTreeL (fun j => (ccS6 a s).mem (a.wBase + j)) u)
        (lcpTreeR (fun j => (ccS6 a s).mem (a.wBase + j)) a.m u + 1) := fun u hu => by
    rw [(h6.1 u hu).2, lcpTreeL_congr hu hw56, lcpTreeR_congr hu hw56,
      prevPairsCount_eq_card, prevPairsCount_eq_card]
    congr 1; ext ℓ
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine and_congr_right fun hℓ => ?_
    have hRlt := lcpTreeR_lt (w := fun j => (ccS6 a s).mem (a.wBase + j)) (m := a.m) hu
    rw [prevSameCol_congr (by omega)
      (fun j hj => (hro56 _ (Or.inr ⟨by omega, by omega⟩)).symm)]
  have hng6 : ∀ u < a.m, (ccS6 a s).mem (a.wsBase + a.k + 3 * a.m + u) = 0 := fun u hu =>
    (h6.2.1 _ (by omega)).trans ((h5.2.1 _ (by omega)).trans
      ((hs4_p _ (by rcases hlg_ws with h | h <;> omega)).trans (hs3_f u hu)))
  exact ⟨hfr1, hfr2, hfr3, hfr4, hfr5, hfr6, hv4, hprev4, hcorr4, hv5, hcorr5, hv6,
    hls6, hcs6, hng6, hs6_pres, h5.2.2.2, h6.2.2.2⟩

/-- Full functional specification of `colorCountProg`: writes `maxGoodAncestorWeight w col m k' ℓ`
into `leafGoodBase + ℓ` for every leaf `ℓ ≤ a.m`, preserves all memory outside `leafGoodBase` and
`wsBase`, preserves frontier, and runs in at most `53 * a.m + 2 * a.k + 30` memory operations. -/
theorem colorCountProg_spec {a : ColorCountArgs} {s : Memory.State}
    (hv : ColorCountValid a s.mem) :
    let w := fun j => s.mem (a.wBase + j)
    let col := fun ℓ => s.mem (a.leafColBase + ℓ)
    let s' := (Memory.spec 0).clientState s (colorCountProg a)
    (∀ ℓ ≤ a.m, s'.mem (a.leafGoodBase + ℓ) = maxGoodAncestorWeight w col a.m a.k' ℓ) ∧
    (∀ addr,
      (addr < a.leafGoodBase ∨ a.leafGoodBase + (a.m + 1) ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + colorCountWsSize a.m a.k ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (colorCountProg a) s ≤ 53 * a.m + 2 * a.k + 30 := by
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have st := buildCCStages hv
  have h7 := ccTopDownLoop_spec st.hv6 st.hls6 st.hcs6 st.hng6
  have hro06 : ∀ addr,
      (a.wBase ≤ addr ∧ addr < a.wBase + a.m) ∨
      (a.leafColBase ≤ addr ∧ addr < a.leafColBase + (a.m + 1)) →
      (ccS6 a s).mem addr = s.mem addr := fun addr ha => by
    apply st.hpres6
    · by_contra hnot; have hr := hv.ro_disj addr (Or.inl (by omega))
      rcases ha with h | h <;> omega
    · by_contra hnot
      have hr := hv.ro_disj addr (Or.inr (by omega))
      rcases ha with h | h <;> omega
  have hw06 : ∀ j < a.m, (ccS6 a s).mem (a.wBase + j) = s.mem (a.wBase + j) :=
    fun j hj => hro06 _ (Or.inl ⟨by omega, by omega⟩)
  have hs1_eq : (Memory.spec 0).clientState s (fillRange ((a.wsBase, a.m + 1), a.k)) =
      ccS1 a s := rfl
  have hs2_eq : (Memory.spec 0).clientState (ccS1 a s) (fillRange ((a.wsBase + a.k, 0), a.m)) =
      ccS2 a s := rfl
  have hs3_eq : (Memory.spec 0).clientState (ccS2 a s)
      (fillRange ((a.wsBase + a.k + 3 * a.m, 0), a.m)) = ccS3 a s := rfl
  have hs4_eq : (Memory.spec 0).clientState (ccS3 a s) (fillRange ((a.leafGoodBase, 0), a.m + 1)) =
      ccS4 a s := rfl
  have hs5_eq : (Memory.spec 0).clientState (ccS4 a s) (ccCorrLoop a) = ccS5 a s := rfl
  have hs6_eq : (Memory.spec 0).clientState (ccS5 a s) (ccBottomUpLoop a) = ccS6 a s := rfl
  dsimp only
  unfold colorCountProg; dsimp only
  rw [clientState_bind, hs1_eq, clientState_bind, hs2_eq, clientState_bind, hs3_eq,
    clientState_bind, hs4_eq, clientState_bind, hs5_eq, clientState_bind, hs6_eq,
    memoryCost_bind', hs1_eq, memoryCost_bind', hs2_eq, memoryCost_bind', hs3_eq,
    memoryCost_bind', hs4_eq, memoryCost_bind', hs5_eq, memoryCost_bind', hs6_eq]
  refine ⟨fun ℓ hℓ => ?_, fun addr h1 h2 =>
    (h7.2.1 addr h1 (by omega)).trans (st.hpres6 addr h1 h2),
    h7.2.2.1.trans st.hfr6, by
      have hc1 := memoryCost_fillRange_le a.wsBase (a.m + 1) a.k s
      have hc2 := memoryCost_fillRange_le (a.wsBase + a.k) 0 a.m (ccS1 a s)
      have hc3 := memoryCost_fillRange_le (a.wsBase + a.k + 3 * a.m) 0 a.m (ccS2 a s)
      have hc4 := memoryCost_fillRange_le a.leafGoodBase 0 (a.m + 1) (ccS3 a s)
      have hc5 := st.hcost5; have hc6 := st.hcost6; have hc7 := h7.2.2.2
      omega⟩
  rw [h7.1 ℓ hℓ]
  exact maxGoodAncestorWeight_congr hw06
    (fun j hj => hro06 _ (Or.inr ⟨by omega, by omega⟩))

/-- Exact Word-RAM realization of `colorCountProg` with zero local work. -/
theorem colorCountProg_realizes :
    Realizes .exact colorCountProg (WordEncoding.encode (α := ColorCountArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        ColorCountValid a s.mem ∧
        Fits w (a.wBase + a.m) ∧ Fits w (a.leftBase + a.m) ∧ Fits w (a.rightBase + a.m) ∧
        Fits w (a.popBase + a.m) ∧ Fits w (a.leafColBase + a.m + 1) ∧
        Fits w (a.leafGoodBase + a.m + 1) ∧
        Fits w (a.wsBase + colorCountWsSize a.m a.k) ∧
        Fits w (a.rmq.blkSigBase + 30 * a.m + 12) ∧
        Fits w (3 * a.m + 3) ∧ Fits w (a.m + 1 + a.k'))
      (fun _ _ => 0) := by
  unfold colorCountProg
  realize [fillRange_realizes, ccCorrLoop_realizes, ccBottomUpLoop_realizes, ccTopDownLoop_realizes]
  all_goals
    obtain ⟨hv, hfw, hfl, hfr, hfp, hflc, hflg, hfws, hfrmq, hf3m, hfmk⟩ := h
    have hcc_ws : colorCountWsSize d.m d.k = 4 * d.m + d.k := rfl
    try first
      | exact hfw | exact hfl | exact hfr | exact hfp | exact hflc | exact hflg
      | exact hfws | exact hfrmq | exact hf3m | exact hfmk
      | exact hfws.of_le (by omega)
      | exact hf3m.of_le (by omega)
  all_goals
    have st := buildCCStages hv
    first
      | exact st.hv4 | exact st.hprev4 | exact st.hcorr4
      | exact st.hv5 | exact st.hcorr5
      | exact st.hv6
      | (intro u hu
         change (ccS6 d s).mem (d.wsBase + d.k + 2 * d.m + u) ≤ d.m + 1
         rw [st.hcs6 u hu]
         have hRlt := lcpTreeR_lt (w := fun j => (ccS6 d s).mem (d.wBase + j)) (m := d.m) hu
         exact le_trans (prevPairsCount_le _ _ _ _) (by omega))

/-- Admissibility of `colorCountProg`. -/
theorem validHistory_colorCountProg {w : ℕ} {a : ColorCountArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : ColorCountValid a s.mem)
    (hw_fr : a.wBase + a.m ≤ s.frontier) (hl_fr : a.leftBase + a.m ≤ s.frontier)
    (hr_fr : a.rightBase + a.m ≤ s.frontier) (hp_fr : a.popBase + a.m ≤ s.frontier)
    (hlc_fr : a.leafColBase + a.m + 1 ≤ s.frontier)
    (hlg_fr : a.leafGoodBase + a.m + 1 ≤ s.frontier)
    (hws_fr : a.wsBase + colorCountWsSize a.m a.k ≤ s.frontier)
    (hrmq_fr : a.rmq.blkSigBase + 30 * a.m + 12 ≤ s.frontier)
    (hf3m : Fits w (3 * a.m + 3)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (colorCountProg a)) := by
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have st := buildCCStages hv
  unfold colorCountProg; dsimp only
  have hv1 := validHistory_fillRange (base := a.wsBase) (val := a.m + 1) (len := a.k)
    hwf (by omega) (hf3m.of_le (by omega))
  refine validHistory_bind_step hv1 ?_
  have hwf1 : Memory.WellFormed w (ccS1 a s) := wellFormed_clientState hwf hv1
  have hv2 := validHistory_fillRange (base := a.wsBase + a.k) (val := 0) (len := a.m)
    hwf1 (by rw [st.hfr1]; omega) (fits_zero w)
  refine validHistory_bind_step hv2 ?_
  have hwf2 : Memory.WellFormed w (ccS2 a s) := wellFormed_clientState hwf1 hv2
  have hv3 := validHistory_fillRange (base := a.wsBase + a.k + 3 * a.m) (val := 0) (len := a.m)
    hwf2 (by rw [st.hfr2]; omega) (fits_zero w)
  refine validHistory_bind_step hv3 ?_
  have hwf3 : Memory.WellFormed w (ccS3 a s) := wellFormed_clientState hwf2 hv3
  have hv4 := validHistory_fillRange (base := a.leafGoodBase) (val := 0) (len := a.m + 1)
    hwf3 (by rw [st.hfr3]; omega) (fits_zero w)
  refine validHistory_bind_step hv4 ?_
  have hwf4 : Memory.WellFormed w (ccS4 a s) := wellFormed_clientState hwf3 hv4
  have hv5 := validHistory_ccCorrLoop hwf4 st.hv4 st.hprev4 st.hcorr4
    (by rw [st.hfr4]; omega) (by rw [st.hfr4]; omega)
    (by rw [st.hfr4]; omega) (by rw [st.hfr4]; omega) hf3m
  refine validHistory_bind_step hv5 ?_
  have hwf5 : Memory.WellFormed w (ccS5 a s) := wellFormed_clientState hwf4 hv5
  have hv6 := validHistory_ccBottomUpLoop hwf5 st.hv5 st.hcorr5
    (by rw [st.hfr5]; omega) (by rw [st.hfr5]; omega) (by rw [st.hfr5]; omega)
    (by rw [st.hfr5]; omega) hf3m
  refine validHistory_bind_step hv6 ?_
  have hwf6 : Memory.WellFormed w (ccS6 a s) := wellFormed_clientState hwf5 hv6
  change (Memory.spec w).ValidHistory (ccS6 a s)
    ((Memory.spec w).clientHistory (ccS6 a s) (ccTopDownLoop a))
  exact validHistory_ccTopDownLoop hwf6 st.hv6
    (by rw [st.hfr6]; omega) (by rw [st.hfr6]; omega) (by rw [st.hfr6]; omega)
    (by rw [st.hfr6]; omega) (by rw [st.hfr6]; omega)
    (by rw [st.hfr6]; omega)

end Papers.arxiv_1810_02099
