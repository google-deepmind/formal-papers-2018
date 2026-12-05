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
# Suffix Tree Node Depths, Occurrences, and Suffix Links (`SuffixTreeBuildSlink`)

Implements the linear-time Pass-2 construction `stNodeSlinkProg` that populates `depth[0..2 * n)`,
`occ[0..2 * n)`, and `slink[0..n)` using `O(1)` RMQ queries over `w[0..n) = lcp[1..n+1)`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Pass 2: Node Depths, Occurrences, and RMQ Suffix Links (`stNodeSlinkProg`) -/

private def stNodeSlinkWrite (p : ((STBuildArgs × ℕ) × RMQMeta) × (ℕ × ℕ × ℕ)) :
    Memory.Prog Unit := do
  let a := p.1.1.1; let root := p.1.1.2; let rmq := p.1.2
  let u := p.2.1; let sau := p.2.2.1; let wu := p.2.2.2
  if wu = 0 then
    Memory.write (a.slinkBase + u) root
  else do
    let sau1 ← Memory.read (a.wsBase + a.n + 3 + (u + 1))
    let r₁ ← Memory.read (a.wsBase + 2 * a.n + 4 + (sau + 1))
    let r₂ ← Memory.read (a.wsBase + 2 * a.n + 4 + (sau1 + 1))
    let lo := if r₁ ≤ r₂ then r₁ else r₂
    let hi := if r₁ ≤ r₂ then r₂ else r₁
    let k ← rmqQueryProg (rmq, lo, hi - 1)
    let rk ← Memory.read (a.wsBase + 8 * a.n + 6 + k)
    Memory.write (a.slinkBase + u) rk

private theorem memoryCost_stNodeSlinkWrite_le (p : ((STBuildArgs × ℕ) × RMQMeta) × (ℕ × ℕ × ℕ))
    (t : Memory.State) : memoryCost (stNodeSlinkWrite p) t ≤ 19 := by
  unfold stNodeSlinkWrite; dsimp only
  refine memoryCost_ite_le (k := 19)
    ((memoryCost_write _ _ _).le.trans (by omega))
    (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_read_bind_le fun _ _ =>
      memoryCost_bind_le (memoryCost_rmqQueryProg_le _ _) fun _ _ =>
      memoryCost_read_bind_le fun _ _ => (memoryCost_write _ _ _).le)

private theorem frontier_stNodeSlinkWrite (p : ((STBuildArgs × ℕ) × RMQMeta) × (ℕ × ℕ × ℕ))
    (t : Memory.State) :
    ((Memory.spec 0).clientState t (stNodeSlinkWrite p)).frontier = t.frontier := by
  unfold stNodeSlinkWrite; dsimp only
  split_ifs
  · rw [clientState_write]
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind, clientState_rmqQueryProg, clientState_bind_read, clientState_write]

private theorem mem_stNodeSlinkWrite_of_ne (p : ((STBuildArgs × ℕ) × RMQMeta) × (ℕ × ℕ × ℕ))
    (t : Memory.State) {addr : ℕ} (hne : addr ≠ p.1.1.1.slinkBase + p.2.1) :
    ((Memory.spec 0).clientState t (stNodeSlinkWrite p)).mem addr = t.mem addr := by
  unfold stNodeSlinkWrite; dsimp only
  split_ifs
  · rw [clientState_write]; exact Function.update_of_ne hne _ _
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
      clientState_bind, clientState_rmqQueryProg, clientState_bind_read, clientState_write]
    exact Function.update_of_ne hne _ _

private def stNodeSlinkStep (p : ((STBuildArgs × ℕ) × RMQMeta) × ℕ) : Memory.Prog ℕ := do
  let a := p.1.1.1; let root := p.1.1.2; let rmq := p.1.2; let u := p.2
  let sau ← Memory.read (a.wsBase + a.n + 3 + u)
  let wu ← Memory.read (a.wsBase + 3 * a.n + 6 + u)
  Memory.write (a.depthBase + u) wu
  Memory.write (a.depthBase + a.n + u) (a.n - sau)
  Memory.write (a.occBase + u) sau
  Memory.write (a.occBase + a.n + u) sau
  stNodeSlinkWrite (((a, root), rmq), (u, sau, wu))
  pure (u + 1)

/-- Linear-time pass populating `depth[0..2*n)`, `occ[0..2*n)`, and `slink[0..n)` from `SA`, `ISA`,
`LCP`, `rep`, and the `O(1)` RMQ structure over `w[0..n)`. -/
def stNodeSlinkProg (p : (STBuildArgs × ℕ) × RMQMeta) : Memory.Prog Unit := do
  let _ ← iterate stNodeSlinkStep p p.1.1.n 0
  pure ()

/-- Functional specification and `≤ 25 * n` memory-cost bound for `stNodeSlinkProg`. -/
theorem stNodeSlinkProg_spec {a : STBuildArgs} {root : ℕ} {rmq : RMQMeta} {x sa : List ℕ}
    {s : Memory.State} (hv : STBuildValid a s.mem)
    (hx_len : x.length = a.n)
    (hx_mem : ∀ i (hi : i < x.length), s.mem (a.xBase + i) = x[i])
    (hsa : IsSuffixArray (x ++ [a.σ + 1]) sa)
    (hsa_mem : ∀ i (hi : i < sa.length), s.mem (a.wsBase + a.n + 3 + i) = sa[i])
    (hrk_mem : ∀ i (hi : i < sa.length),
      s.mem (a.wsBase + 2 * a.n + 4 + sa[i]) = i)
    (hw_mem : ∀ k < a.n, s.mem (a.wsBase + 3 * a.n + 6 + k) =
      (lcpArray (x ++ [a.σ + 1]) sa)[k + 1]?.getD 0)
    (hrmq_arr : rmq.arrBase = a.wsBase + 3 * a.n + 6)
    (hrmq_n : rmq.n = a.n)
    (hrmq_lo : a.wsBase + 9 * a.n + 6 ≤ rmq.blkSigBase ∧
      a.wsBase + 9 * a.n + 6 ≤ rmq.microTblBase ∧
      a.wsBase + 9 * a.n + 6 ≤ rmq.stBase ∧
      a.wsBase + 9 * a.n + 6 ≤ rmq.logBase ∧
      a.wsBase + 9 * a.n + 6 ≤ rmq.powBase)
    (hrmq_hi : rmq.blkSigBase + rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
      rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ a.wsBase + 39 * a.n + 18 ∧
      rmq.stBase + rmq.K * rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
      rmq.logBase + rmq.M + 1 ≤ a.wsBase + 39 * a.n + 18 ∧
      rmq.powBase + rmq.K ≤ a.wsBase + 39 * a.n + 18)
    (hrmq_v : RMQValid rmq s.mem) :
    let s' := (Memory.spec 0).clientState s (stNodeSlinkProg ((a, root), rmq))
    let T := x ++ [a.σ + 1]
    let w := fun k => (lcpArray T sa)[k + 1]?.getD 0
    (∀ u < a.n, s'.mem (a.depthBase + u) = w u) ∧
    (∀ r (hr : r < x.length), s'.mem (a.depthBase + x.length + r) =
      x.length - sa[r]'(by rw [hsa.length_eq]; simp; omega)) ∧
    (∀ u (hu : u < x.length), s'.mem (a.occBase + u) =
      sa[u]'(by rw [hsa.length_eq]; simp; omega)) ∧
    (∀ r (hr : r < x.length), s'.mem (a.occBase + x.length + r) =
      sa[r]'(by rw [hsa.length_eq]; simp; omega)) ∧
    (∀ p (hp : p < x.length),
      (w p = 0 → s'.mem (a.slinkBase + p) = root) ∧
      (0 < w p → ∃ k < x.length,
        s'.mem (a.slinkBase + p) = s.mem (a.wsBase + 8 * a.n + 6 + k) ∧
        w k = w p - 1 ∧
        ∀ r₁ r₂ (hr₁ : r₁ < x.length + 1) (hr₂ : r₂ < x.length + 1),
          sa[r₁]'(by rw [hsa.length_eq]; simp; omega) =
            sa[p]'(by rw [hsa.length_eq]; simp; omega) + 1 →
          sa[r₂]'(by rw [hsa.length_eq]; simp; omega) =
            sa[p + 1]'(by rw [hsa.length_eq]; simp; omega) + 1 →
          min r₁ r₂ ≤ k ∧ k < max r₁ r₂)) ∧
    (∀ addr,
      (addr < a.depthBase ∨ a.depthBase + 2 * a.n ≤ addr) →
      (addr < a.occBase ∨ a.occBase + 2 * a.n ≤ addr) →
      (addr < a.slinkBase ∨ a.slinkBase + a.n ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (stNodeSlinkProg ((a, root), rmq)) s ≤ 25 * a.n := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  set T := x ++ [a.σ + 1]
  set w := fun k => (lcpArray T sa)[k + 1]?.getD 0
  have hchars : ∀ i (hi : i < x.length), x[i] ≤ a.σ := fun i hi => by
    rw [← hx_mem i hi]; exact (hv.hchars i (by omega)).2
  have hlen : sa.length = x.length + 1 := by
    rw [hsa.length_eq, List.length_append, List.length_singleton]
  have ⟨hsa_last, hsa_lt⟩ := st_sa_last hchars hsa
  have hw_eq : ∀ k (hk : k < x.length),
      w k = (lcpArray T sa)[k + 1]'(by rw [length_lcpArray, hlen]; omega) := fun k hk => by
    simp only [w]
    rw [List.getElem?_eq_getElem (by rw [length_lcpArray, hlen]; omega), Option.getD_some]
  have hn1 : 1 ≤ a.n := hv.hn
  have hw_last : w (x.length - 1) = 0 := by
    rw [hw_eq (x.length - 1) (by omega)]
    have hidx : x.length - 1 + 1 = x.length := by omega
    simpa only [hidx] using st_lcp_last_zero (by omega) hchars hsa
  have hd_o := hv.depth_occ; have hd_s := hv.depth_slink; have hd_w := hv.depth_ws
  have ho_s := hv.occ_slink; have ho_w := hv.occ_ws; have hs_w := hv.slink_ws
  have hws_pres : ∀ (t : Memory.State),
      (∀ addr, (addr < a.depthBase ∨ a.depthBase + 2 * a.n ≤ addr) →
        (addr < a.occBase ∨ a.occBase + 2 * a.n ≤ addr) →
        (addr < a.slinkBase ∨ a.slinkBase + a.n ≤ addr) → t.mem addr = s.mem addr) →
      ∀ off < stBuildWsSize a.n a.σ, t.mem (a.wsBase + off) = s.mem (a.wsBase + off) :=
    fun t hp off hoff => by
      exact hp (a.wsBase + off) (by rcases hd_w with h | h <;> omega)
        (by rcases ho_w with h | h <;> omega) (by rcases hs_w with h | h <;> omega)
  let SlinkOk : (p : ℕ) → p < a.n → Memory.State → Prop := fun p hp t =>
    (w p = 0 → t.mem (a.slinkBase + p) = root) ∧
    (0 < w p → ∃ k < x.length,
      t.mem (a.slinkBase + p) = s.mem (a.wsBase + 8 * a.n + 6 + k) ∧
      w k = w p - 1 ∧
      ∀ r₁ r₂ (hr₁ : r₁ < x.length + 1) (hr₂ : r₂ < x.length + 1),
        sa[r₁]'(by omega) = sa[p]'(by omega) + 1 →
        sa[r₂]'(by omega) = sa[p + 1]'(by omega) + 1 →
        min r₁ r₂ ≤ k ∧ k < max r₁ r₂)
  let Inv : ℕ → Memory.State → Prop := fun u t =>
    (∀ j < min u a.n, t.mem (a.depthBase + j) = w j) ∧
    (∀ j (hj : j < min u a.n), t.mem (a.depthBase + a.n + j) = a.n - sa[j]'(by omega)) ∧
    (∀ j (hj : j < min u a.n), t.mem (a.occBase + j) = sa[j]'(by omega)) ∧
    (∀ j (hj : j < min u a.n), t.mem (a.occBase + a.n + j) = sa[j]'(by omega)) ∧
    (∀ j (hj : j < min u a.n), SlinkOk j (by omega) t) ∧
    (∀ addr, (addr < a.depthBase ∨ a.depthBase + 2 * a.n ≤ addr) →
      (addr < a.occBase ∨ a.occBase + 2 * a.n ≤ addr) →
      (addr < a.slinkBase ∨ a.slinkBase + a.n ≤ addr) → t.mem addr = s.mem addr) ∧
    t.frontier = s.frontier
  have hstep : ∀ u t, u < a.n → Inv u t →
      (Memory.spec 0).clientResult t (stNodeSlinkStep (((a, root), rmq), u)) = u + 1 ∧
      Inv (u + 1) ((Memory.spec 0).clientState t (stNodeSlinkStep (((a, root), rmq), u))) ∧
      memoryCost (stNodeSlinkStep (((a, root), rmq), u)) t ≤ 25 := by
    intro u t hu ⟨hdi, hdl, hoi, hol, hsl, hpres, hfr⟩
    have hws_t := hws_pres t hpres
    have hsau_t : t.mem (a.wsBase + a.n + 3 + u) = sa[u]'(by omega) := by
      have := hws_t (a.n + 3 + u) (by omega)
      rw [show a.wsBase + a.n + 3 + u = a.wsBase + (a.n + 3 + u) by omega, this,
        ← show a.wsBase + a.n + 3 + u = a.wsBase + (a.n + 3 + u) by omega]
      exact hsa_mem u (by omega)
    have hwu_t : t.mem (a.wsBase + 3 * a.n + 6 + u) = w u := by
      have := hws_t (3 * a.n + 6 + u) (by omega)
      rw [show a.wsBase + 3 * a.n + 6 + u = a.wsBase + (3 * a.n + 6 + u) by omega, this,
        ← show a.wsBase + 3 * a.n + 6 + u = a.wsBase + (3 * a.n + 6 + u) by omega]
      exact hw_mem u hu
    set t4 : Memory.State :=
      ⟨Function.update (Function.update (Function.update
        (Function.update t.mem (a.depthBase + u) (w u))
        (a.depthBase + a.n + u) (a.n - sa[u]'(by omega)))
        (a.occBase + u) (sa[u]'(by omega)))
        (a.occBase + a.n + u) (sa[u]'(by omega)), t.frontier⟩
    have ht4_pres : ∀ addr, (addr < a.depthBase ∨ a.depthBase + 2 * a.n ≤ addr) →
        (addr < a.occBase ∨ a.occBase + 2 * a.n ≤ addr) →
        (addr < a.slinkBase ∨ a.slinkBase + a.n ≤ addr) → t4.mem addr = s.mem addr :=
      fun addr ha1 ha2 ha3 => by
        dsimp only [t4]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres addr ha1 ha2 ha3
    have ht4_ws := hws_pres t4 ht4_pres
    have hmc : memoryCost (stNodeSlinkStep (((a, root), rmq), u)) t ≤ 25 := by
      unfold stNodeSlinkStep; dsimp only
      refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stNodeSlinkWrite_le _ _) fun _ _ =>
        (memoryCost_pure _ _).le
    have hres_s : (Memory.spec 0).clientResult t
        (stNodeSlinkStep (((a, root), rmq), u)) = u + 1 := by
      unfold stNodeSlinkStep; dsimp only
      rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind, clientResult_pure]
    have hfin_upd : ∀ val,
        let t5 : Memory.State := ⟨Function.update t4.mem (a.slinkBase + u) val, t.frontier⟩
        (∀ j < min (u + 1) a.n, t5.mem (a.depthBase + j) = w j) ∧
        (∀ j (hj : j < min (u + 1) a.n), t5.mem (a.depthBase + a.n + j) = a.n - sa[j]'(by omega)) ∧
        (∀ j (hj : j < min (u + 1) a.n), t5.mem (a.occBase + j) = sa[j]'(by omega)) ∧
        (∀ j (hj : j < min (u + 1) a.n), t5.mem (a.occBase + a.n + j) = sa[j]'(by omega)) ∧
        (∀ j < u, t5.mem (a.slinkBase + j) = t.mem (a.slinkBase + j)) ∧
        t5.mem (a.slinkBase + u) = val ∧
        (∀ addr, (addr < a.depthBase ∨ a.depthBase + 2 * a.n ≤ addr) →
          (addr < a.occBase ∨ a.occBase + 2 * a.n ≤ addr) →
          (addr < a.slinkBase ∨ a.slinkBase + a.n ≤ addr) → t5.mem addr = s.mem addr) := by
      intro val t5
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
        fun j hj => ?_, by dsimp only [t5]; exact Function.update_self _ _ _,
        fun addr ha1 ha2 ha3 => by
          dsimp only [t5]; rw [Function.update_of_ne (by omega)]; exact ht4_pres addr ha1 ha2 ha3⟩
      · dsimp only [t5, t4]
        rw [Function.update_of_ne (by rcases hd_s with h | h <;> omega),
          Function.update_of_ne (by rcases hd_o with h | h <;> omega),
          Function.update_of_ne (by rcases hd_o with h | h <;> omega),
          Function.update_of_ne (by omega)]
        by_cases hju : j = u
        · subst hju; exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]; exact hdi j (by omega)
      · dsimp only [t5, t4]
        rw [Function.update_of_ne (by rcases hd_s with h | h <;> omega),
          Function.update_of_ne (by rcases hd_o with h | h <;> omega),
          Function.update_of_ne (by rcases hd_o with h | h <;> omega)]
        by_cases hju : j = u
        · subst hju; exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdl j (by omega)
      · dsimp only [t5, t4]
        rw [Function.update_of_ne (by rcases ho_s with h | h <;> omega),
          Function.update_of_ne (by omega)]
        by_cases hju : j = u
        · subst hju; exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by rcases hd_o with h | h <;> omega),
            Function.update_of_ne (by rcases hd_o with h | h <;> omega)]
          exact hoi j (by omega)
      · dsimp only [t5, t4]
        rw [Function.update_of_ne (by rcases ho_s with h | h <;> omega)]
        by_cases hju : j = u
        · subst hju; exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by rcases hd_o with h | h <;> omega),
            Function.update_of_ne (by rcases hd_o with h | h <;> omega)]
          exact hol j (by omega)
      · dsimp only [t5, t4]
        rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases ho_s with h | h <;> omega),
          Function.update_of_ne (by rcases ho_s with h | h <;> omega),
          Function.update_of_ne (by rcases hd_s with h | h <;> omega),
          Function.update_of_ne (by rcases hd_s with h | h <;> omega)]
    refine ⟨hres_s, ?_, hmc⟩
    unfold stNodeSlinkStep; dsimp only
    rw [clientState_bind_read, hsau_t, clientState_bind_read, hwu_t,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind]
    unfold stNodeSlinkWrite; dsimp only
    by_cases hwu0 : w u = 0
    · rw [ite_eq_left hwu0, clientState_write, clientState_pure]
      have hf := hfin_upd root
      refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun j hj => ?_, hf.2.2.2.2.2.2, hfr⟩
      by_cases hju : j = u
      · subst hju
        exact ⟨fun _ => hf.2.2.2.2.2.1, fun h => absurd hwu0 (by omega)⟩
      · have hprev := hsl j (by omega)
        dsimp only [SlinkOk] at hprev ⊢
        dsimp only [t4] at hf
        rw [hf.2.2.2.2.1 j (by omega)]
        exact hprev
    · rw [ite_eq_right hwu0]
      have hu1_lt : u + 1 < x.length := by
        by_contra hge
        have heq : u = x.length - 1 := by omega
        exact hwu0 (heq ▸ hw_last)
      have hsu_lt : sa[u]'(by omega) < x.length := hsa_lt u (by omega)
      have hsu1_lt : sa[u + 1]'(by omega) < x.length := hsa_lt (u + 1) hu1_lt
      have hsau1_t : t4.mem (a.wsBase + a.n + 3 + (u + 1)) = sa[u + 1]'(by omega) := by
        have := ht4_ws (a.n + 3 + (u + 1)) (by omega)
        rw [show a.wsBase + a.n + 3 + (u + 1) = a.wsBase + (a.n + 3 + (u + 1)) by omega, this,
          ← show a.wsBase + a.n + 3 + (u + 1) = a.wsBase + (a.n + 3 + (u + 1)) by omega]
        exact hsa_mem (u + 1) (by omega)
      obtain ⟨r₁, hr₁, hsr₁⟩ := hsa.exists_getElem_eq (i := sa[u]'(by omega) + 1)
        (by rw [List.length_append, List.length_singleton]; omega)
      obtain ⟨r₂, hr₂, hsr₂⟩ := hsa.exists_getElem_eq (i := sa[u + 1]'(by omega) + 1)
        (by rw [List.length_append, List.length_singleton]; omega)
      have hrk1_t : t4.mem (a.wsBase + 2 * a.n + 4 + (sa[u]'(by omega) + 1)) = r₁ := by
        have := ht4_ws (2 * a.n + 4 + (sa[u]'(by omega) + 1)) (by omega)
        rw [show a.wsBase + 2 * a.n + 4 + (sa[u]'(by omega) + 1) =
          a.wsBase + (2 * a.n + 4 + (sa[u]'(by omega) + 1)) by omega, this,
          ← show a.wsBase + 2 * a.n + 4 + (sa[u]'(by omega) + 1) =
            a.wsBase + (2 * a.n + 4 + (sa[u]'(by omega) + 1)) by omega, ← hsr₁]
        exact hrk_mem r₁ hr₁
      have hrk2_t : t4.mem (a.wsBase + 2 * a.n + 4 + (sa[u + 1]'(by omega) + 1)) = r₂ := by
        have := ht4_ws (2 * a.n + 4 + (sa[u + 1]'(by omega) + 1)) (by omega)
        rw [show a.wsBase + 2 * a.n + 4 + (sa[u + 1]'(by omega) + 1) =
          a.wsBase + (2 * a.n + 4 + (sa[u + 1]'(by omega) + 1)) by omega, this,
          ← show a.wsBase + 2 * a.n + 4 + (sa[u + 1]'(by omega) + 1) =
            a.wsBase + (2 * a.n + 4 + (sa[u + 1]'(by omega) + 1)) by omega, ← hsr₂]
        exact hrk_mem r₂ hr₂
      have hne_sa : sa[u]'(by omega) ≠ sa[u + 1]'(by omega) := fun heq => by
        have := (hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq; omega
      have hne_r : r₁ ≠ r₂ := fun heq => by subst heq; omega
      have hrmq_t4 : RMQValid rmq t4.mem := rmqValid_of_mem_eq hrmq_v
        (fun j hj => by
          rw [hrmq_arr]; have := ht4_ws (3 * a.n + 6 + j) (by omega)
          simpa only [Nat.add_assoc] using this)
        (fun j hj => by
          have := ht4_ws (rmq.blkSigBase - a.wsBase + j) (by omega)
          rwa [show a.wsBase + (rmq.blkSigBase - a.wsBase + j) =
            rmq.blkSigBase + j by omega] at this)
        (fun j hj => by
          have := ht4_ws (rmq.microTblBase - a.wsBase + j) (by omega)
          rwa [show a.wsBase + (rmq.microTblBase - a.wsBase + j) =
            rmq.microTblBase + j by omega] at this)
        (fun j hj => by
          have := ht4_ws (rmq.stBase - a.wsBase + j) (by omega)
          rwa [show a.wsBase + (rmq.stBase - a.wsBase + j) = rmq.stBase + j by omega] at this)
        (fun j hj => by
          have := ht4_ws (rmq.logBase - a.wsBase + j) (by omega)
          rwa [show a.wsBase + (rmq.logBase - a.wsBase + j) = rmq.logBase + j by omega] at this)
        (fun j hj => by
          have := ht4_ws (rmq.powBase - a.wsBase + j) (by omega)
          rwa [show a.wsBase + (rmq.powBase - a.wsBase + j) = rmq.powBase + j by omega] at this)
      set lo := if r₁ ≤ r₂ then r₁ else r₂
      set hi := if r₁ ≤ r₂ then r₂ else r₁
      have hlo_eq : lo = min r₁ r₂ := by dsimp only [lo]; exact (min_def r₁ r₂).symm
      have hhi_eq : hi = max r₁ r₂ := (max_def r₁ r₂).symm
      have hlo_lt_hi : lo < hi := by dsimp only [lo, hi]; split_ifs <;> omega
      have hhi_le_n : hi ≤ a.n := by dsimp only [hi]; split_ifs <;> omega
      set k := (Memory.spec 0).clientResult t4 (rmqQueryProg (rmq, lo, hi - 1))
      have hmin_k := rmqQueryProg_spec hrmq_t4 (l := lo) (r := hi - 1) (by omega) (by omega)
      have hk_lt : k < x.length := by have := hmin_k.m_le; omega
      have hrep_k : t4.mem (a.wsBase + 8 * a.n + 6 + k) = s.mem (a.wsBase + 8 * a.n + 6 + k) := by
        have := ht4_ws (8 * a.n + 6 + k) (by omega)
        simpa only [Nat.add_assoc] using this
      have hwu_lcp : w u = List.lcpLen (T.drop (sa[u]'(by omega)))
          (T.drop (sa[u + 1]'(by omega))) := by
        rw [hw_eq u (by omega),
          getElem_lcpArray_of_pos T sa (by rw [length_lcpArray, hlen]; omega) (by omega)]
        simp only [Nat.add_sub_cancel]
      have hlcp_shift : List.lcpLen (T.drop (sa[lo]'(by omega))) (T.drop (sa[hi]'(by omega))) =
          w u - 1 := by
        have hsh := st_lcpLen_shift_succ hchars hsu_lt hsu1_lt hne_sa
          (by dsimp only [T] at hwu_lcp; omega)
        dsimp only [lo, hi]; split_ifs
        · rw [hsr₁, hsr₂]; dsimp only [T] at hwu_lcp ⊢; omega
        · rw [List.lcpLen_comm, hsr₁, hsr₂]; dsimp only [T] at hwu_lcp ⊢; omega
      have hwk_eq : w k = w u - 1 := by
        have harr_w : ∀ t' < a.n, t4.mem (rmq.arrBase + t') = w t' := fun t' ht' => by
          rw [hrmq_arr]
          have := ht4_ws (3 * a.n + 6 + t') (by omega)
          rw [show a.wsBase + 3 * a.n + 6 + t' = a.wsBase + (3 * a.n + 6 + t') by omega, this,
            ← show a.wsBase + 3 * a.n + 6 + t' = a.wsBase + (3 * a.n + 6 + t') by omega]
          exact hw_mem t' ht'
        have hge : w u - 1 ≤ w k := by
          rw [hw_eq k hk_lt, ← hlcp_shift]
          exact lcpLen_le_getElem_lcpArray hsa (a := lo) (b := hi) (k := k)
            hmin_k.le_m (by have := hmin_k.m_le; omega) (by omega)
        have hle : w k ≤ w u - 1 := by
          rw [← hlcp_shift]
          apply le_lcpLen_of_forall_le_lcpArray hlo_lt_hi (by omega)
          intro j hj1 hj2
          have h1 := hmin_k.min_le j hj1 (by omega)
          rw [harr_w k (by omega), harr_w j (by omega), hw_eq j (by omega)] at h1
          exact h1
        omega
      rw [clientState_bind_read, hsau1_t,
        clientState_bind_read, hrk1_t, clientState_bind_read, hrk2_t,
        clientState_bind, clientState_rmqQueryProg,
        clientState_bind_read, hrep_k, clientState_write, clientState_pure]
      have hf := hfin_upd (s.mem (a.wsBase + 8 * a.n + 6 + k))
      refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun j hj => ?_, hf.2.2.2.2.2.2, hfr⟩
      by_cases hju : j = u
      · subst hju
        refine ⟨fun h => absurd h hwu0, fun _ =>
          ⟨k, hk_lt, hf.2.2.2.2.2.1, hwk_eq, fun r₁' r₂' hr₁' hr₂' h1' h2' => ?_⟩⟩
        have hr1_eq : r₁' = r₁ :=
          (hsa.getElem_eq_getElem_iff (by omega) hr₁).mp (h1'.trans hsr₁.symm)
        have hr2_eq : r₂' = r₂ :=
          (hsa.getElem_eq_getElem_iff (by omega) hr₂).mp (h2'.trans hsr₂.symm)
        subst hr1_eq hr2_eq
        have := hmin_k.le_m; have := hmin_k.m_le; omega
      · have hprev := hsl j (by omega)
        dsimp only [SlinkOk] at hprev ⊢
        dsimp only [t4] at hf
        rw [hf.2.2.2.2.1 j (by omega)]
        exact hprev
  have hloop := iterate_invariant_of stNodeSlinkStep ((a, root), rmq)
    (I := fun rem u t => u + rem = a.n ∧ Inv u t)
    (fun rem u t ⟨hsum, hinv⟩ => by
      have hs := hstep u t (by omega) hinv
      rw [hs.1]
      exact ⟨by omega, hs.2.1⟩)
    (n := a.n) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ _ _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of stNodeSlinkStep 25 ((a, root), rmq)
    (fun u t => by
      unfold stNodeSlinkStep; dsimp only
      exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
        memoryCost_bind_le (memoryCost_stNodeSlinkWrite_le _ _) fun _ _ =>
        (memoryCost_pure _ _).le)
    a.n 0 s
  have hres : (Memory.spec 0).clientResult s
      (iterate stNodeSlinkStep ((a, root), rmq) a.n 0) = a.n := by
    have := hloop.1; omega
  rw [hres] at hloop
  obtain ⟨hdi, hdl, hoi, hol, hsl, hpres, hfr⟩ := hloop.2
  dsimp only
  unfold stNodeSlinkProg; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  refine ⟨fun u hu => hdi u (by omega),
    fun r hr => by rw [hx_len]; exact hdl r (by omega),
    fun u hu => hoi u (by omega),
    fun r hr => by rw [hx_len]; exact hol r (by omega),
    fun p hp => hsl p (by omega), hpres, hfr, by omega⟩

private theorem stNodeSlinkWrite_realizes :
    Realizes .exact stNodeSlinkWrite
      (WordEncoding.encode (α := ((STBuildArgs × ℕ) × RMQMeta) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1.1.1; let rmq := p.1.2
        let u := p.2.1; let sau := p.2.2.1; let wu := p.2.2.2
        u < a.n ∧ sau < a.n ∧
        (0 < wu →
          u + 1 < a.n ∧ s.mem (a.wsBase + a.n + 3 + (u + 1)) < a.n ∧
          let r₁ := s.mem (a.wsBase + 2 * a.n + 4 + (sau + 1))
          let r₂ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + (u + 1)) + 1))
          r₁ ≤ a.n ∧ r₂ ≤ a.n ∧ r₁ ≠ r₂) ∧
        RMQValid rmq s.mem ∧ rmq.arrBase = a.wsBase + 3 * a.n + 6 ∧ rmq.n = a.n ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.blkSigBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.microTblBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.stBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.logBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.powBase ∧
        rmq.blkSigBase + rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.stBase + rmq.K * rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.logBase + rmq.M + 1 ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.powBase + rmq.K ≤ a.wsBase + 39 * a.n + 18 ∧
        Fits w (a.slinkBase + a.n) ∧ Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stNodeSlinkWrite
  realize [rmqQueryProg_realizes]
  all_goals
    obtain ⟨hu, hsau, hpos, hrmq, harr, hrmqn, hlo1, hlo2, hlo3, hlo4, hlo5,
      hhi1, hhi2, hhi3, hhi4, hhi5, hfs, hfws⟩ := h
    have hst_ws : stBuildWsSize d.1.1.1.n d.1.1.1.σ = 55 * d.1.1.1.n + d.1.1.1.σ + 45 := rfl
    have hMb : d.1.2.M * d.1.2.b ≤ 2 * d.1.1.1.n := by
      have := hrmq.b_eq ▸ hrmq.M_eq ▸ (rmqNumBlocks_bounds hrmq.n_pos).2.2.2.2
      omega
    try first
      | exact hrmq
      | exact hfs.of_le (by omega)
      | exact hfws.of_le (by omega)
      | omega
  all_goals
    have ⟨hu1, hsau1, hr1, hr2, hne⟩ := hpos (by omega)
    set r₁ := s.mem (d.1.1.1.wsBase + 2 * d.1.1.1.n + 4 + (d.2.2.1 + 1))
    set r₂ := s.mem (d.1.1.1.wsBase + 2 * d.1.1.1.n + 4 +
      (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + (d.2.1 + 1)) + 1))
    first
      | exact hfws.of_le (by
          have hm := rmqQueryProg_spec hrmq
            (l := if r₁ ≤ r₂ then r₁ else r₂) (r := (if r₁ ≤ r₂ then r₂ else r₁) - 1)
            (by split_ifs <;> omega) (by split_ifs <;> omega)
          have := hm.m_le; split_ifs at this ⊢ <;> omega)
      | (split_ifs <;> omega)

private theorem stNodeSlinkStep_realizes :
    Realizes .exact stNodeSlinkStep (WordEncoding.encode (α := ((STBuildArgs × ℕ) × RMQMeta) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let a := p.1.1.1; let rmq := p.1.2; let u := p.2
        u < a.n ∧ s.mem (a.wsBase + a.n + 3 + u) < a.n ∧
        (0 < s.mem (a.wsBase + 3 * a.n + 6 + u) →
          u + 1 < a.n ∧ s.mem (a.wsBase + a.n + 3 + (u + 1)) < a.n ∧
          let r₁ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + u) + 1))
          let r₂ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + (u + 1)) + 1))
          r₁ ≤ a.n ∧ r₂ ≤ a.n ∧ r₁ ≠ r₂) ∧
        RMQValid rmq s.mem ∧ rmq.arrBase = a.wsBase + 3 * a.n + 6 ∧ rmq.n = a.n ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.blkSigBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.microTblBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.stBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.logBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.powBase ∧
        rmq.blkSigBase + rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.stBase + rmq.K * rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.logBase + rmq.M + 1 ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.powBase + rmq.K ≤ a.wsBase + 39 * a.n + 18 ∧
        Disj a.depthBase (2 * a.n) a.wsBase (stBuildWsSize a.n a.σ) ∧
        Disj a.occBase (2 * a.n) a.wsBase (stBuildWsSize a.n a.σ) ∧
        Fits w (a.depthBase + 2 * a.n) ∧ Fits w (a.occBase + 2 * a.n) ∧
        Fits w (a.slinkBase + a.n) ∧ Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stNodeSlinkStep
  realize [stNodeSlinkWrite_realizes]
  all_goals
    obtain ⟨hu, hsau, hpos, hrmq, harr, hrmqn, hlo1, hlo2, hlo3, hlo4, hlo5,
      hhi1, hhi2, hhi3, hhi4, hhi5, hdw, how, hfd, hfo, hfs, hfws⟩ := h
    have hst_ws : stBuildWsSize d.1.1.1.n d.1.1.1.σ = 55 * d.1.1.1.n + d.1.1.1.σ + 45 := rfl
    try first
      | exact hfd.of_le (by omega)
      | exact hfo.of_le (by omega)
      | exact hfs.of_le (by omega)
      | exact hfws.of_le (by omega)
      | exact hu
      | exact hsau
      | exact harr
      | exact hrmqn
      | exact hlo1
      | exact hlo2
      | exact hlo3
      | exact hlo4
      | exact hlo5
      | exact hhi1
      | exact hhi2
      | exact hhi3
      | exact hhi4
      | exact hhi5
      | omega
  all_goals
    have hpres4 : ∀ off < stBuildWsSize d.1.1.1.n d.1.1.1.σ,
        (Function.update (Function.update (Function.update (Function.update s.mem
          (d.1.1.1.depthBase + d.2) (s.mem (d.1.1.1.wsBase + 3 * d.1.1.1.n + 6 + d.2)))
          (d.1.1.1.depthBase + d.1.1.1.n + d.2)
            (d.1.1.1.n - s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + d.2)))
          (d.1.1.1.occBase + d.2) (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + d.2)))
          (d.1.1.1.occBase + d.1.1.1.n + d.2) (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + d.2)))
          (d.1.1.1.wsBase + off) = s.mem (d.1.1.1.wsBase + off) := fun off hoff => by
      rw [Function.update_of_ne (by rcases how with h | h <;> omega),
        Function.update_of_ne (by rcases how with h | h <;> omega),
        Function.update_of_ne (by rcases hdw with h | h <;> omega),
        Function.update_of_ne (by rcases hdw with h | h <;> omega)]
  · intro hw0
    obtain ⟨hu1, hsau1, hr1, hr2, hne⟩ := hpos hw0
    have h1 := hpres4 (d.1.1.1.n + 3 + (d.2 + 1)) (by omega)
    rw [show d.1.1.1.wsBase + (d.1.1.1.n + 3 + (d.2 + 1)) =
      d.1.1.1.wsBase + d.1.1.1.n + 3 + (d.2 + 1) by omega] at h1
    have h2 := hpres4 (2 * d.1.1.1.n + 4 + (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + d.2) + 1))
      (by omega)
    rw [show d.1.1.1.wsBase + (2 * d.1.1.1.n + 4 +
        (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + d.2) + 1)) =
      d.1.1.1.wsBase + 2 * d.1.1.1.n + 4 +
        (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + d.2) + 1) by omega] at h2
    have h3 := hpres4 (2 * d.1.1.1.n + 4 + (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + (d.2 + 1)) + 1))
      (by omega)
    rw [show d.1.1.1.wsBase + (2 * d.1.1.1.n + 4 +
        (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + (d.2 + 1)) + 1)) =
      d.1.1.1.wsBase + 2 * d.1.1.1.n + 4 +
        (s.mem (d.1.1.1.wsBase + d.1.1.1.n + 3 + (d.2 + 1)) + 1) by omega] at h3
    rw [h1, h2, h3]; exact ⟨hu1, hsau1, hr1, hr2, hne⟩
  · exact rmqValid_of_mem_eq hrmq
      (fun j hj => by
        rw [harr]; have := hpres4 (3 * d.1.1.1.n + 6 + j) (by omega)
        simpa only [Nat.add_assoc] using this)
      (fun j hj => by
        have := hpres4 (d.1.2.blkSigBase - d.1.1.1.wsBase + j) (by omega)
        rwa [show d.1.1.1.wsBase + (d.1.2.blkSigBase - d.1.1.1.wsBase + j) =
          d.1.2.blkSigBase + j by omega] at this)
      (fun j hj => by
        have := hpres4 (d.1.2.microTblBase - d.1.1.1.wsBase + j) (by omega)
        rwa [show d.1.1.1.wsBase + (d.1.2.microTblBase - d.1.1.1.wsBase + j) =
          d.1.2.microTblBase + j by omega] at this)
      (fun j hj => by
        have := hpres4 (d.1.2.stBase - d.1.1.1.wsBase + j) (by omega)
        rwa [show d.1.1.1.wsBase + (d.1.2.stBase - d.1.1.1.wsBase + j) =
          d.1.2.stBase + j by omega] at this)
      (fun j hj => by
        have := hpres4 (d.1.2.logBase - d.1.1.1.wsBase + j) (by omega)
        rwa [show d.1.1.1.wsBase + (d.1.2.logBase - d.1.1.1.wsBase + j) =
          d.1.2.logBase + j by omega] at this)
      (fun j hj => by
        have := hpres4 (d.1.2.powBase - d.1.1.1.wsBase + j) (by omega)
        rwa [show d.1.1.1.wsBase + (d.1.2.powBase - d.1.1.1.wsBase + j) =
          d.1.2.powBase + j by omega] at this)

/-- Exact Word-RAM realization of `stNodeSlinkProg` with zero local work. -/
theorem stNodeSlinkProg_realizes :
    Realizes .exact stNodeSlinkProg (WordEncoding.encode (α := (STBuildArgs × ℕ) × RMQMeta))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let a := p.1.1; let rmq := p.2
        (∀ u < a.n, s.mem (a.wsBase + a.n + 3 + u) < a.n) ∧
        (∀ u < a.n, 0 < s.mem (a.wsBase + 3 * a.n + 6 + u) →
          u + 1 < a.n ∧
          let r₁ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + u) + 1))
          let r₂ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + (u + 1)) + 1))
          r₁ ≤ a.n ∧ r₂ ≤ a.n ∧ r₁ ≠ r₂) ∧
        RMQValid rmq s.mem ∧ rmq.arrBase = a.wsBase + 3 * a.n + 6 ∧ rmq.n = a.n ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.blkSigBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.microTblBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.stBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.logBase ∧
        a.wsBase + 9 * a.n + 6 ≤ rmq.powBase ∧
        rmq.blkSigBase + rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.stBase + rmq.K * rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.logBase + rmq.M + 1 ≤ a.wsBase + 39 * a.n + 18 ∧
        rmq.powBase + rmq.K ≤ a.wsBase + 39 * a.n + 18 ∧
        Disj a.depthBase (2 * a.n) a.wsBase (stBuildWsSize a.n a.σ) ∧
        Disj a.occBase (2 * a.n) a.wsBase (stBuildWsSize a.n a.σ) ∧
        Disj a.slinkBase a.n a.wsBase (stBuildWsSize a.n a.σ) ∧
        Fits w (a.depthBase + 2 * a.n) ∧ Fits w (a.occBase + 2 * a.n) ∧
        Fits w (a.slinkBase + a.n) ∧ Fits w (a.wsBase + stBuildWsSize a.n a.σ))
      (fun _ _ => 0) := by
  unfold stNodeSlinkProg
  realize [stNodeSlinkStep_realizes]
  obtain ⟨hsa_lt, hpos, hrmq, harr, hrmqn, hlo1, hlo2, hlo3, hlo4, hlo5,
    hhi1, hhi2, hhi3, hhi4, hhi5, hdw, how, hsw, hfd, hfo, hfs, hfws⟩ := h
  have hst_ws : stBuildWsSize d.1.1.n d.1.1.σ = 55 * d.1.1.n + d.1.1.σ + 45 := rfl
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem u t => u + rem = d.1.1.n ∧
      ∀ off < stBuildWsSize d.1.1.n d.1.1.σ,
        t.mem (d.1.1.wsBase + off) = s.mem (d.1.1.wsBase + off))
    (fun rem u t ⟨hsum, hws⟩ => by
      have hu : u < d.1.1.n := by omega
      have hrmq_t : RMQValid d.2 t.mem := rmqValid_of_mem_eq hrmq
        (fun j hj => by
          rw [harr]; have := hws (3 * d.1.1.n + 6 + j) (by omega)
          simpa only [Nat.add_assoc] using this)
        (fun j hj => by
          have := hws (d.2.blkSigBase - d.1.1.wsBase + j) (by omega)
          rwa [show d.1.1.wsBase + (d.2.blkSigBase - d.1.1.wsBase + j) =
            d.2.blkSigBase + j by omega] at this)
        (fun j hj => by
          have := hws (d.2.microTblBase - d.1.1.wsBase + j) (by omega)
          rwa [show d.1.1.wsBase + (d.2.microTblBase - d.1.1.wsBase + j) =
            d.2.microTblBase + j by omega] at this)
        (fun j hj => by
          have := hws (d.2.stBase - d.1.1.wsBase + j) (by omega)
          rwa [show d.1.1.wsBase + (d.2.stBase - d.1.1.wsBase + j) =
            d.2.stBase + j by omega] at this)
        (fun j hj => by
          have := hws (d.2.logBase - d.1.1.wsBase + j) (by omega)
          rwa [show d.1.1.wsBase + (d.2.logBase - d.1.1.wsBase + j) =
            d.2.logBase + j by omega] at this)
        (fun j hj => by
          have := hws (d.2.powBase - d.1.1.wsBase + j) (by omega)
          rwa [show d.1.1.wsBase + (d.2.powBase - d.1.1.wsBase + j) =
            d.2.powBase + j by omega] at this)
      have hsau_eq : t.mem (d.1.1.wsBase + d.1.1.n + 3 + u) =
          s.mem (d.1.1.wsBase + d.1.1.n + 3 + u) := by
        have := hws (d.1.1.n + 3 + u) (by omega)
        simpa only [Nat.add_assoc] using this
      have hwu_eq : t.mem (d.1.1.wsBase + 3 * d.1.1.n + 6 + u) =
          s.mem (d.1.1.wsBase + 3 * d.1.1.n + 6 + u) := by
        have := hws (3 * d.1.1.n + 6 + u) (by omega)
        simpa only [Nat.add_assoc] using this
      refine ⟨⟨hu, by rw [hsau_eq]; exact hsa_lt u hu, fun hw0 => ?_, hrmq_t, harr, hrmqn,
        hlo1, hlo2, hlo3, hlo4, hlo5, hhi1, hhi2, hhi3, hhi4, hhi5, hdw, how,
        hfd, hfo, hfs, hfws⟩, ?_⟩
      · rw [hwu_eq] at hw0
        obtain ⟨hu1, hr1, hr2, hne⟩ := hpos u hu hw0
        have hsau1_eq : t.mem (d.1.1.wsBase + d.1.1.n + 3 + (u + 1)) =
            s.mem (d.1.1.wsBase + d.1.1.n + 3 + (u + 1)) := by
          have := hws (d.1.1.n + 3 + (u + 1)) (by omega)
          simpa only [Nat.add_assoc] using this
        have hs1 := hsa_lt u hu; have hs2 := hsa_lt (u + 1) hu1
        have hrk1 : t.mem (d.1.1.wsBase + 2 * d.1.1.n + 4 +
            (s.mem (d.1.1.wsBase + d.1.1.n + 3 + u) + 1)) =
            s.mem (d.1.1.wsBase + 2 * d.1.1.n + 4 +
            (s.mem (d.1.1.wsBase + d.1.1.n + 3 + u) + 1)) := by
          have := hws (2 * d.1.1.n + 4 + (s.mem (d.1.1.wsBase + d.1.1.n + 3 + u) + 1))
            (by omega)
          simpa only [Nat.add_assoc] using this
        have hrk2 : t.mem (d.1.1.wsBase + 2 * d.1.1.n + 4 +
            (s.mem (d.1.1.wsBase + d.1.1.n + 3 + (u + 1)) + 1)) =
            s.mem (d.1.1.wsBase + 2 * d.1.1.n + 4 +
            (s.mem (d.1.1.wsBase + d.1.1.n + 3 + (u + 1)) + 1)) := by
          have := hws (2 * d.1.1.n + 4 + (s.mem (d.1.1.wsBase + d.1.1.n + 3 + (u + 1)) + 1))
            (by omega)
          simpa only [Nat.add_assoc] using this
        rw [hsau_eq, hsau1_eq, hrk1, hrk2]
        exact ⟨hu1, hs2, hr1, hr2, hne⟩
      · unfold stNodeSlinkStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
          clientState_bind_read, clientResult_bind_write, clientState_bind_write,
          clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
          clientState_bind_write, clientResult_bind_write, clientState_bind_write,
          clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
        refine ⟨by omega, fun off hoff => ?_⟩
        rw [mem_stNodeSlinkWrite_of_ne _ _ (by dsimp only; rcases hsw with h | h <;> omega)]
        dsimp only
        rw [Function.update_of_ne (by rcases how with h | h <;> omega),
          Function.update_of_ne (by rcases how with h | h <;> omega),
          Function.update_of_ne (by rcases hdw with h | h <;> omega),
          Function.update_of_ne (by rcases hdw with h | h <;> omega)]
        exact hws off (by omega))
    ⟨Nat.zero_add _, fun _ _ => rfl⟩

/-- Admissibility of `stNodeSlinkProg`. -/
theorem validHistory_stNodeSlinkProg {w : ℕ} {a : STBuildArgs} {root : ℕ} {rmq : RMQMeta}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hroot : root < a.n)
    (hsa_lt : ∀ u < a.n, s.mem (a.wsBase + a.n + 3 + u) < a.n)
    (hpos : ∀ u < a.n, 0 < s.mem (a.wsBase + 3 * a.n + 6 + u) →
      u + 1 < a.n ∧
      let r₁ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + u) + 1))
      let r₂ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + (u + 1)) + 1))
      r₁ ≤ a.n ∧ r₂ ≤ a.n ∧ r₁ ≠ r₂)
    (hrmq : RMQValid rmq s.mem) (harr : rmq.arrBase = a.wsBase + 3 * a.n + 6)
    (hrmqn : rmq.n = a.n)
    (hlo : a.wsBase + 9 * a.n + 6 ≤ rmq.blkSigBase ∧
      a.wsBase + 9 * a.n + 6 ≤ rmq.microTblBase ∧
      a.wsBase + 9 * a.n + 6 ≤ rmq.stBase ∧
      a.wsBase + 9 * a.n + 6 ≤ rmq.logBase ∧
      a.wsBase + 9 * a.n + 6 ≤ rmq.powBase)
    (hhi : rmq.blkSigBase + rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
      rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ a.wsBase + 39 * a.n + 18 ∧
      rmq.stBase + rmq.K * rmq.M ≤ a.wsBase + 39 * a.n + 18 ∧
      rmq.logBase + rmq.M + 1 ≤ a.wsBase + 39 * a.n + 18 ∧
      rmq.powBase + rmq.K ≤ a.wsBase + 39 * a.n + 18)
    (hdw : Disj a.depthBase (2 * a.n) a.wsBase (stBuildWsSize a.n a.σ))
    (how : Disj a.occBase (2 * a.n) a.wsBase (stBuildWsSize a.n a.σ))
    (hsw : Disj a.slinkBase a.n a.wsBase (stBuildWsSize a.n a.σ))
    (hfd : a.depthBase + 2 * a.n ≤ s.frontier) (hfo : a.occBase + 2 * a.n ≤ s.frontier)
    (hfs : a.slinkBase + a.n ≤ s.frontier)
    (hfws : a.wsBase + stBuildWsSize a.n a.σ ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (stNodeSlinkProg ((a, root), rmq))) := by
  have hst_ws : stBuildWsSize a.n a.σ = 55 * a.n + a.σ + 45 := rfl
  have hfn : Fits w a.n := hwf.frontier_fits.of_le (by omega)
  have haux : ∀ rem u t, u + rem = a.n → Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ off < stBuildWsSize a.n a.σ, t.mem (a.wsBase + off) = s.mem (a.wsBase + off)) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate stNodeSlinkStep ((a, root), rmq) rem u)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro u t hsum hwft hfrt hws
      have hu : u < a.n := by omega
      have hsau_eq : t.mem (a.wsBase + a.n + 3 + u) = s.mem (a.wsBase + a.n + 3 + u) := by
        have := hws (a.n + 3 + u) (by omega)
        simpa only [Nat.add_assoc] using this
      have hwu_eq : t.mem (a.wsBase + 3 * a.n + 6 + u) = s.mem (a.wsBase + 3 * a.n + 6 + u) := by
        have := hws (3 * a.n + 6 + u) (by omega)
        simpa only [Nat.add_assoc] using this
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (stNodeSlinkStep (((a, root), rmq), u))) := by
        unfold stNodeSlinkStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_read_bind (by omega) ?_
        have hfwu : Fits w (t.mem (a.wsBase + 3 * a.n + 6 + u)) :=
          hwft.mem_fits (a.wsBase + 3 * a.n + 6 + u)
        have hfsau : Fits w (t.mem (a.wsBase + a.n + 3 + u)) :=
          hwft.mem_fits (a.wsBase + a.n + 3 + u)
        refine validHistory_write_bind (by omega) hfwu ?_
        refine validHistory_write_bind (by dsimp only; omega) (hfn.of_le (Nat.sub_le _ _)) ?_
        refine validHistory_write_bind (by dsimp only; omega) hfsau ?_
        refine validHistory_write_bind (by dsimp only; omega) hfsau ?_
        set t4 : Memory.State :=
          ⟨Function.update (Function.update (Function.update (Function.update t.mem
            (a.depthBase + u) (t.mem (a.wsBase + 3 * a.n + 6 + u)))
            (a.depthBase + a.n + u) (a.n - t.mem (a.wsBase + a.n + 3 + u)))
            (a.occBase + u) (t.mem (a.wsBase + a.n + 3 + u)))
            (a.occBase + a.n + u) (t.mem (a.wsBase + a.n + 3 + u)), t.frontier⟩
        have hwf4 : Memory.WellFormed w t4 := by
          refine ⟨hwft.frontier_fits, fun addr => ?_⟩
          dsimp only [t4]
          by_cases h1 : addr = a.occBase + a.n + u
          · subst h1; simpa only [Function.update_self] using hfsau
          · rw [Function.update_of_ne h1]
            by_cases h2 : addr = a.occBase + u
            · subst h2; simpa only [Function.update_self] using hfsau
            · rw [Function.update_of_ne h2]
              by_cases h3 : addr = a.depthBase + a.n + u
              · subst h3; simpa only [Function.update_self] using hfn.of_le (Nat.sub_le _ _)
              · rw [Function.update_of_ne h3]
                by_cases h4 : addr = a.depthBase + u
                · subst h4; simpa only [Function.update_self] using hfwu
                · rw [Function.update_of_ne h4]; exact hwft.mem_fits addr
        have hws4 : ∀ off < stBuildWsSize a.n a.σ,
            t4.mem (a.wsBase + off) = s.mem (a.wsBase + off) :=
          fun off hoff => by
            dsimp only [t4]
            rw [Function.update_of_ne (by rcases how with h | h <;> omega),
              Function.update_of_ne (by rcases how with h | h <;> omega),
              Function.update_of_ne (by rcases hdw with h | h <;> omega),
              Function.update_of_ne (by rcases hdw with h | h <;> omega)]
            exact hws off (by omega)
        have hvw : (Memory.spec w).ValidHistory t4
            ((Memory.spec w).clientHistory t4
              (stNodeSlinkWrite (((a, root), rmq),
                (u, t.mem (a.wsBase + a.n + 3 + u), t.mem (a.wsBase + 3 * a.n + 6 + u))))) := by
          unfold stNodeSlinkWrite; dsimp only
          refine validHistory_ite
            (fun _ => validHistory_write (by dsimp only [t4]; omega) (hfn.of_le (by omega)))
            (fun hwne => ?_)
          rw [hwu_eq] at hwne
          obtain ⟨hu1, hr1, hr2, hne⟩ := hpos u hu (by omega)
          have hs1 := hsa_lt u hu; have hs2 := hsa_lt (u + 1) hu1
          have hrmq4 : RMQValid rmq t4.mem := rmqValid_of_mem_eq hrmq
            (fun j hj => by
              rw [harr]; have := hws4 (3 * a.n + 6 + j) (by omega)
              simpa only [Nat.add_assoc] using this)
            (fun j hj => by
              have := hws4 (rmq.blkSigBase - a.wsBase + j) (by omega)
              rwa [show a.wsBase + (rmq.blkSigBase - a.wsBase + j) =
                rmq.blkSigBase + j by omega] at this)
            (fun j hj => by
              have := hws4 (rmq.microTblBase - a.wsBase + j) (by omega)
              rwa [show a.wsBase + (rmq.microTblBase - a.wsBase + j) =
                rmq.microTblBase + j by omega] at this)
            (fun j hj => by
              have := hws4 (rmq.stBase - a.wsBase + j) (by omega)
              rwa [show a.wsBase + (rmq.stBase - a.wsBase + j) = rmq.stBase + j by omega] at this)
            (fun j hj => by
              have := hws4 (rmq.logBase - a.wsBase + j) (by omega)
              rwa [show a.wsBase + (rmq.logBase - a.wsBase + j) = rmq.logBase + j by omega] at this)
            (fun j hj => by
              have := hws4 (rmq.powBase - a.wsBase + j) (by omega)
              rwa [show a.wsBase + (rmq.powBase - a.wsBase + j) = rmq.powBase + j by omega] at this)
          refine validHistory_read_bind
            (by dsimp only [t4]; omega) ?_
          have hsau1_4 : t4.mem (a.wsBase + a.n + 3 + (u + 1)) =
              s.mem (a.wsBase + a.n + 3 + (u + 1)) := by
            have := hws4 (a.n + 3 + (u + 1)) (by omega)
            simpa only [Nat.add_assoc] using this
          rw [hsau_eq, hsau1_4]
          refine validHistory_read_bind
            (by dsimp only [t4]; omega) ?_
          refine validHistory_read_bind
            (by dsimp only [t4]; omega) ?_
          have hr1_4 : t4.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + u) + 1)) =
              s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + u) + 1)) := by
            have := hws4 (2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + u) + 1))
              (by omega)
            simpa only [Nat.add_assoc] using this
          have hr2_4 : t4.mem (a.wsBase + 2 * a.n + 4 +
                (s.mem (a.wsBase + a.n + 3 + (u + 1)) + 1)) =
              s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + (u + 1)) + 1)) := by
            have := hws4 (2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + (u + 1)) + 1))
              (by omega)
            simpa only [Nat.add_assoc] using this
          rw [hr1_4, hr2_4]
          set r₁ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + u) + 1))
          set r₂ := s.mem (a.wsBase + 2 * a.n + 4 + (s.mem (a.wsBase + a.n + 3 + (u + 1)) + 1))
          have hv_rmq := validHistory_rmqQueryProg (w := w) hrmq4
            (l := if r₁ ≤ r₂ then r₁ else r₂) (r := (if r₁ ≤ r₂ then r₂ else r₁) - 1)
            (by split_ifs <;> omega) (by split_ifs <;> omega)
            (by dsimp only [t4]; omega)
            (by dsimp only [t4]; omega)
            (by dsimp only [t4]; omega)
            (by dsimp only [t4]; omega)
            (by dsimp only [t4]; omega)
            (by dsimp only [t4]; omega)
          refine validHistory_bind_step hv_rmq ?_
          rw [clientResult_width, clientState_width, clientState_rmqQueryProg]
          have hmin_k := rmqQueryProg_spec hrmq4 (l := if r₁ ≤ r₂ then r₁ else r₂)
            (r := (if r₁ ≤ r₂ then r₂ else r₁) - 1)
            (by split_ifs <;> omega) (by split_ifs <;> omega)
          have hk_lt : (Memory.spec 0).clientResult t4 (rmqQueryProg
              (rmq, if r₁ ≤ r₂ then r₁ else r₂, (if r₁ ≤ r₂ then r₂ else r₁) - 1)) < a.n := by
            have := hmin_k.m_le; split_ifs at this ⊢ <;> omega
          refine validHistory_read_bind
            (by dsimp only [t4] at hk_lt ⊢; omega) ?_
          exact validHistory_write (by dsimp only [t4]; omega) (hwf4.mem_fits _)
        exact validHistory_bind_step hvw (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep_vh ?_
      rw [clientResult_width, clientState_width]
      have hwft' : Memory.WellFormed w
          ((Memory.spec 0).clientState t (stNodeSlinkStep (((a, root), rmq), u))) :=
        (clientState_width (w := w) ..) ▸ wellFormed_clientState hwft hstep_vh
      have hres_s : (Memory.spec 0).clientResult t
        (stNodeSlinkStep (((a, root), rmq), u)) = u + 1 := by
        unfold stNodeSlinkStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
          clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_bind, clientResult_pure]
      have hfr_s : ((Memory.spec 0).clientState t
          (stNodeSlinkStep (((a, root), rmq), u))).frontier = s.frontier := by
        unfold stNodeSlinkStep; dsimp only
        rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
          clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_bind, clientState_pure, frontier_stNodeSlinkWrite]
        exact hfrt
      have hws_s : ∀ off < stBuildWsSize a.n a.σ,
          ((Memory.spec 0).clientState t
            (stNodeSlinkStep (((a, root), rmq), u))).mem (a.wsBase + off) =
          s.mem (a.wsBase + off) := fun off hoff => by
        unfold stNodeSlinkStep; dsimp only
        rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
          clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_bind, clientState_pure,
          mem_stNodeSlinkWrite_of_ne _ _ (by dsimp only; rcases hsw with h | h <;> omega)]
        dsimp only
        rw [Function.update_of_ne (by rcases how with h | h <;> omega),
          Function.update_of_ne (by rcases how with h | h <;> omega),
          Function.update_of_ne (by rcases hdw with h | h <;> omega),
          Function.update_of_ne (by rcases hdw with h | h <;> omega)]
        exact hws off (by omega)
      rw [hres_s]
      exact ih (u + 1) _ (by omega) hwft' hfr_s hws_s
  unfold stNodeSlinkProg; dsimp only
  exact validHistory_bind_step (haux a.n 0 s (Nat.zero_add _) hwf rfl (fun _ _ => rfl))
    (validHistory_pure _ _ _)


end Papers.arxiv_1810_02099
