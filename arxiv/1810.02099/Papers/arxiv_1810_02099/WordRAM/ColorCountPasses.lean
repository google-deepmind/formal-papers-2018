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

public import Papers.arxiv_1810_02099.WordRAM.ColorCountMath

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Passes 1 & 2 of Hui Colour Set Size (`ccCorrLoop`, `ccBottomUpLoop`)

Implements and verifies the first two linear-time passes of `colorCountProg`:

1. `ccCorrLoop`: scans leaves `ℓ = 0 .. m`, queries `O(1)` RMQ on `[prev(ℓ), ℓ - 1]`, and
   accumulates `corr[k*] += 1`.
2. `ccBottomUpLoop`: traverses `popOrder[0..m)` bottom-up, computing subtree leaf count
   `leafSum[u] = R(u) - L(u) + 2` and correction count `corrSum[u] = prevPairsCount(L(u), R(u)+1)`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Pass 1: Hui LCA correction accumulation (`ccCorrLoop`) -/

private def ccCorrStep (p : ColorCountArgs × ℕ) : Memory.Prog ℕ := do
  let a := p.1; let ℓ := p.2
  let prevBase := a.wsBase
  let corrBase := a.wsBase + a.k
  let col ← Memory.read (a.leafColBase + ℓ)
  let prev ← Memory.read (prevBase + col)
  Memory.write (prevBase + col) ℓ
  if prev < ℓ then do
    let kStar ← rmqQueryProg (a.rmq, prev, ℓ - 1)
    let cur ← Memory.read (corrBase + kStar)
    Memory.write (corrBase + kStar) (cur + 1)
    pure (ℓ + 1)
  else
    pure (ℓ + 1)

/-- Pass 1 of `colorCountProg`: accumulates Hui LCA duplicate-colour corrections into
`wsBase + k + u`. -/
def ccCorrLoop (a : ColorCountArgs) : Memory.Prog Unit := do
  let _ ← iterate ccCorrStep a (a.m + 1) 0
  pure ()

/-- Functional specification of `ccCorrLoop`. -/
theorem ccCorrLoop_spec {a : ColorCountArgs} {s : Memory.State}
    (hv : ColorCountValid a s.mem)
    (hprev0 : ∀ c < a.k, s.mem (a.wsBase + c) = a.m + 1)
    (hcorr0 : ∀ u < a.m, s.mem (a.wsBase + a.k + u) = 0) :
    let s' := (Memory.spec 0).clientState s (ccCorrLoop a)
    (∀ u < a.m, s'.mem (a.wsBase + a.k + u) =
      corrTarget (fun j => s.mem (a.wBase + j)) (fun ℓ => s.mem (a.leafColBase + ℓ))
        a.m (a.m + 1) u) ∧
    (∀ addr, (addr < a.wsBase ∨ a.wsBase + a.k + a.m ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (ccCorrLoop a) s ≤ 27 * (a.m + 1) := by
  classical
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  let wFn := fun j => s.mem (a.wBase + j)
  let colFn := fun ℓ => s.mem (a.leafColBase + ℓ)
  have hinv := iterate_invariant_of ccCorrStep a
    (I := fun rem ℓ t => ℓ + rem = a.m + 1 ∧
      (∀ c < a.k, (t.mem (a.wsBase + c) = a.m + 1 ∧ ∀ j < ℓ, colFn j ≠ c) ∨
        (t.mem (a.wsBase + c) < ℓ ∧ colFn (t.mem (a.wsBase + c)) = c ∧
          ∀ j, t.mem (a.wsBase + c) < j → j < ℓ → colFn j ≠ c)) ∧
      (∀ u < a.m, t.mem (a.wsBase + a.k + u) = corrTarget wFn colFn a.m ℓ u) ∧
      (∀ addr, (addr < a.wsBase ∨ a.wsBase + a.k + a.m ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem ℓ t ⟨hsum, hprev, hcorr, hpres, hfr⟩ => by
      have hℓ : ℓ ≤ a.m := by omega
      have hcol_eq : t.mem (a.leafColBase + ℓ) = colFn ℓ := by
        apply hpres
        by_contra hnot
        have := (hv.ro_disj (a.leafColBase + ℓ)
          (Or.inr (by omega))).2.2.2.2.1
        omega
      have hcol_lt : colFn ℓ < a.k := hv.col_lt ℓ hℓ
      have hprev_eq : t.mem (a.wsBase + colFn ℓ) = prevSameCol colFn a.m ℓ := by
        rcases hprev (colFn ℓ) hcol_lt with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · rcases prevSameCol_spec colFn a.m ℓ with ⟨hp1, hp2, _⟩ | ⟨hp1, _⟩
          · exact False.elim (h2 _ hp1 hp2)
          · exact h1.trans hp1.symm
        · rcases prevSameCol_spec colFn a.m ℓ with ⟨hp1, hp2, hp3⟩ | ⟨_, hp2⟩
          · apply le_antisymm
            · by_contra hgt; exact hp3 _ (by omega) h1 h2
            · by_contra hgt; exact h3 _ (by omega) hp1 hp2
          · exact False.elim (hp2 _ h1 h2)
      unfold ccCorrStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hcol_eq,
        clientResult_bind_read, clientState_bind_read, hprev_eq,
        clientResult_bind_write, clientState_bind_write]
      set t1 : Memory.State := ⟨Function.update t.mem (a.wsBase + colFn ℓ) ℓ, t.frontier⟩
      have hvt1 : ColorCountValid a t1.mem := colorCountValid_of_pres hv (fun addr _ h2 => by
        dsimp only [t1]
        rw [Function.update_of_ne (by omega)]
        exact hpres addr (by omega))
      have hprev_upd : ∀ c < a.k,
          (t1.mem (a.wsBase + c) = a.m + 1 ∧ ∀ j < ℓ + 1, colFn j ≠ c) ∨
          (t1.mem (a.wsBase + c) < ℓ + 1 ∧ colFn (t1.mem (a.wsBase + c)) = c ∧
            ∀ j, t1.mem (a.wsBase + c) < j → j < ℓ + 1 → colFn j ≠ c) := fun c hc => by
        dsimp only [t1]
        by_cases hceq : c = colFn ℓ
        · subst hceq; rw [Function.update_self]
          exact Or.inr ⟨Nat.lt_succ_self ℓ, rfl, fun j h1 h2 => by omega⟩
        · rw [Function.update_of_ne (by omega)]
          rcases hprev c hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · left; refine ⟨h1, fun j hj => ?_⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
            · exact Ne.symm hceq
            · exact h2 j hlt
          · right; refine ⟨by omega, h2, fun j hj1 hj2 => ?_⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj2) with rfl | hlt
            · exact Ne.symm hceq
            · exact h3 j hj1 hlt
      by_cases hplt : prevSameCol colFn a.m ℓ < ℓ
      · rw [ite_eq_left hplt, clientResult_bind, clientState_bind, clientState_rmqQueryProg,
          clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
          clientState_bind_write, clientResult_pure, clientState_pure]
        have hq := rmqQueryProg_spec hvt1.rmq_v (l := prevSameCol colFn a.m ℓ) (r := ℓ - 1)
          (by omega) (by rw [hv.rmq_n]; omega)
        set kStar := (Memory.spec 0).clientResult t1
          (rmqQueryProg (a.rmq, prevSameCol colFn a.m ℓ, ℓ - 1))
        have hkStar_lt : kStar < a.m := by have := hq.m_le; omega
        have hq_w : IsLeftmostMin wFn (prevSameCol colFn a.m ℓ) (ℓ - 1) kStar := by
          have hw_eq : ∀ j < a.m, t1.mem (a.rmq.arrBase + j) = wFn j := fun j hj => by
            rw [hv.rmq_arr]; dsimp only [t1]
            have hdisj := (hv.ro_disj (a.wsBase + colFn ℓ)
              (Or.inr (by omega))).1
            rw [Function.update_of_ne (by omega)]
            apply hpres
            by_contra hnot
            have := (hv.ro_disj (a.wBase + j) (Or.inr (by omega))).1
            omega
          refine ⟨hq.le_m, hq.m_le, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
          · rw [← hw_eq kStar hkStar_lt, ← hw_eq u (by omega)]; exact hq.min_le u hu1 hu2
          · rw [← hw_eq kStar hkStar_lt, ← hw_eq u (by omega)]; exact hq.strict_left u hu1 hu2
        refine ⟨by omega, fun c hc => ?_, fun u hu => ?_, fun addr haddr => ?_, hfr⟩
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hprev_upd c hc
        · dsimp only
          rw [corrTarget_succ_of_lt hplt hq_w]
          by_cases huk : u = kStar
          · subst huk; rw [Function.update_self, ite_eq_left rfl]
            dsimp only [t1]; rw [Function.update_of_ne (by omega), hcorr kStar hu]
          · rw [Function.update_of_ne (by omega), ite_eq_right huk]
            dsimp only [t1]; rw [Function.update_of_ne (by omega), hcorr u hu, Nat.add_zero]
        · dsimp only [t1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hpres addr haddr
      · rw [ite_eq_right hplt, clientResult_pure, clientState_pure]
        refine ⟨by omega, hprev_upd, fun u hu => ?_, fun addr haddr => ?_, hfr⟩
        · dsimp only [t1]
          rw [Function.update_of_ne (by omega), hcorr u hu, corrTarget_succ_of_ge hplt]
        · dsimp only [t1]
          rw [Function.update_of_ne (by omega)]
          exact hpres addr haddr)
    (n := a.m + 1) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun c hc => Or.inl ⟨hprev0 c hc, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      fun u hu => by rw [hcorr0 u hu, corrTarget_zero], fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of ccCorrStep 27 a
    (fun ℓ t => by
      unfold ccCorrStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_write, clientState_write]
      split_ifs
      · rw [memoryCost_bind', clientState_rmqQueryProg, memoryCost_bind', memoryCost_read,
          clientState_read, memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hq := memoryCost_rmqQueryProg_le (a.rmq, t.mem (a.wsBase + t.mem (a.leafColBase + ℓ)),
          ℓ - 1) ⟨Function.update t.mem (a.wsBase + t.mem (a.leafColBase + ℓ)) ℓ, t.frontier⟩
        omega
      · rw [memoryCost_pure]; omega) (a.m + 1) 0 s
  dsimp only
  unfold ccCorrLoop
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  have hℓ_eq : (Memory.spec 0).clientResult s (iterate ccCorrStep a (a.m + 1) 0) = a.m + 1 := by
    have := hinv.1; omega
  rw [hℓ_eq] at hinv
  exact ⟨hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2, by omega⟩

private theorem ccCorrStep_realizes :
    Realizes .exact ccCorrStep (WordEncoding.encode (α := ColorCountArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let a := p.1; let ℓ := p.2
        ColorCountValid a s.mem ∧ ℓ ≤ a.m ∧
        (∀ c < a.k, s.mem (a.wsBase + c) = a.m + 1 ∨ s.mem (a.wsBase + c) < ℓ) ∧
        (∀ u < a.m, s.mem (a.wsBase + a.k + u) ≤ ℓ) ∧
        Fits w (a.wBase + a.m) ∧ Fits w (a.leafColBase + a.m + 1) ∧
        Fits w (a.wsBase + colorCountWsSize a.m a.k) ∧
        Fits w (a.rmq.blkSigBase + 30 * a.m + 12) ∧ Fits w (2 * a.m + 2))
      (fun _ _ => 0) := by
  unfold ccCorrStep
  realize [rmqQueryProg_realizes]
  all_goals
    obtain ⟨hv, hℓ, hprev, hcorr, hfw, hflc, hfws, hfrmq, hf2m⟩ := h
    have hcc_ws : colorCountWsSize d.1.m d.1.k = 4 * d.1.m + d.1.k := rfl
    have hcol_lt := hv.col_lt d.2 hℓ
    have hrmq_mb : d.1.rmq.M * d.1.rmq.b ≤ 2 * d.1.rmq.n :=
      hv.rmq_v.b_eq ▸ hv.rmq_v.M_eq ▸ (rmqNumBlocks_bounds hv.rmq_v.n_pos).2.2.2.2
    try first
      | exact hfw.of_le (by rw [hv.rmq_arr, hv.rmq_n])
      | exact hflc.of_le (by omega)
      | exact hfws.of_le (by omega)
      | exact hfrmq.of_le (by have := hv.rmq_bs; omega)
      | exact hfrmq.of_le (by have := hv.rmq_mt; omega)
      | exact hfrmq.of_le (by have := hv.rmq_st; omega)
      | exact hfrmq.of_le (by have := hv.rmq_log; omega)
      | exact hfrmq.of_le (by have := hv.rmq_pow; omega)
      | exact hf2m.of_le (by have := hv.rmq_n; omega)
      | (rw [hv.rmq_n]; omega)
      | omega
  all_goals
    set t1 : Memory.State :=
      ⟨Function.update s.mem (d.1.wsBase + s.mem (d.1.leafColBase + d.2)) d.2, s.frontier⟩
    have hvt1 : ColorCountValid d.1 t1.mem :=
      colorCountValid_of_pres hv (fun addr _ h2 => by
        dsimp only [t1]
        rw [Function.update_of_ne (by omega)])
    first
      | exact hvt1.rmq_v
      | (have hq := rmqQueryProg_spec (s := t1) hvt1.rmq_v
           (l := s.mem (d.1.wsBase + s.mem (d.1.leafColBase + d.2))) (r := d.2 - 1)
           (by omega) (by rw [hv.rmq_n]; omega)
         have hle := hq.m_le
         first
           | exact hfws.of_le (by omega)
           | (rw [clientState_rmqQueryProg]
              dsimp only [t1]
              rw [Function.update_of_ne (by omega)]
              set kStar := (Memory.spec 0).clientResult t1
                (rmqQueryProg (d.1.rmq, s.mem (d.1.wsBase + s.mem (d.1.leafColBase + d.2)),
                  d.2 - 1))
              have := hcorr kStar (by omega); exact hf2m.of_le (by omega)))

private theorem ccCorrStep_bounds_step {a : ColorCountArgs} {s t : Memory.State} {ℓ : ℕ}
    (hv : ColorCountValid a s.mem) (hℓ : ℓ ≤ a.m)
    (hpv : ∀ c < a.k, t.mem (a.wsBase + c) = a.m + 1 ∨ t.mem (a.wsBase + c) < ℓ)
    (hcr : ∀ u < a.m, t.mem (a.wsBase + a.k + u) ≤ ℓ)
    (hpres : ∀ addr, (addr < a.wsBase ∨ a.wsBase + a.k + a.m ≤ addr) → t.mem addr = s.mem addr) :
    let res := (Memory.spec 0).clientResult t (ccCorrStep (a, ℓ))
    let t' := (Memory.spec 0).clientState t (ccCorrStep (a, ℓ))
    res = ℓ + 1 ∧ t'.frontier = t.frontier ∧
    (∀ c < a.k, t'.mem (a.wsBase + c) = a.m + 1 ∨ t'.mem (a.wsBase + c) < ℓ + 1) ∧
    (∀ u < a.m, t'.mem (a.wsBase + a.k + u) ≤ ℓ + 1) ∧
    (∀ addr, (addr < a.wsBase ∨ a.wsBase + a.k + a.m ≤ addr) → t'.mem addr = s.mem addr) := by
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have hvt : ColorCountValid a t.mem := colorCountValid_of_pres hv (fun addr _ h2 =>
    hpres addr (by omega))
  have hcol_lt := hvt.col_lt ℓ hℓ
  dsimp only
  unfold ccCorrStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_write, clientState_bind_write]
  set t1 : Memory.State :=
    ⟨Function.update t.mem (a.wsBase + t.mem (a.leafColBase + ℓ)) ℓ, t.frontier⟩
  have hvt1 : ColorCountValid a t1.mem := colorCountValid_of_pres hv (fun addr _ h2 => by
    dsimp only [t1]
    rw [Function.update_of_ne (by omega)]
    exact hpres addr (by omega))
  split_ifs with hplt
  · rw [clientResult_bind, clientState_bind, clientState_rmqQueryProg,
      clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
      clientState_bind_write, clientResult_pure, clientState_pure]
    have hq := rmqQueryProg_spec hvt1.rmq_v
      (l := t.mem (a.wsBase + t.mem (a.leafColBase + ℓ))) (r := ℓ - 1)
      (by omega) (by rw [hv.rmq_n]; omega)
    have hle := hq.m_le
    dsimp only [t1] at hle
    set kStar := (Memory.spec 0).clientResult
      ⟨Function.update t.mem (a.wsBase + t.mem (a.leafColBase + ℓ)) ℓ, t.frontier⟩
      (rmqQueryProg (a.rmq, t.mem (a.wsBase + t.mem (a.leafColBase + ℓ)), ℓ - 1))
    refine ⟨rfl, rfl, fun c hc => ?_, fun u hu => ?_, fun addr haddr => ?_⟩
    · dsimp only [t1]; rw [Function.update_of_ne (by omega)]
      by_cases heq : c = t.mem (a.leafColBase + ℓ)
      · subst heq; rw [Function.update_self]; exact Or.inr (Nat.lt_succ_self ℓ)
      · rw [Function.update_of_ne (by omega)]
        rcases hpv c hc with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by omega)
    · dsimp only [t1]
      by_cases heq : u = kStar
      · rw [heq, Function.update_self, Function.update_of_ne (by omega)]
        have := hcr kStar (by omega); omega
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have := hcr u hu; omega
    · dsimp only [t1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hpres addr haddr
  · rw [clientResult_pure, clientState_pure]
    refine ⟨rfl, rfl, fun c hc => ?_, fun u hu => ?_, fun addr haddr => ?_⟩
    · dsimp only [t1]
      by_cases heq : c = t.mem (a.leafColBase + ℓ)
      · subst heq; rw [Function.update_self]; exact Or.inr (Nat.lt_succ_self ℓ)
      · rw [Function.update_of_ne (by omega)]
        rcases hpv c hc with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by omega)
    · dsimp only [t1]; rw [Function.update_of_ne (by omega)]; have := hcr u hu; omega
    · dsimp only [t1]; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr

/-- Exact Word-RAM realization of `ccCorrLoop`. -/
theorem ccCorrLoop_realizes :
    Realizes .exact ccCorrLoop (WordEncoding.encode (α := ColorCountArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        ColorCountValid a s.mem ∧
        (∀ c < a.k, s.mem (a.wsBase + c) = a.m + 1) ∧
        (∀ u < a.m, s.mem (a.wsBase + a.k + u) = 0) ∧
        Fits w (a.wBase + a.m) ∧ Fits w (a.leafColBase + a.m + 1) ∧
        Fits w (a.wsBase + colorCountWsSize a.m a.k) ∧
        Fits w (a.rmq.blkSigBase + 30 * a.m + 12) ∧ Fits w (2 * a.m + 2))
      (fun _ _ => 0) := by
  unfold ccCorrLoop
  realize [ccCorrStep_realizes]
  · obtain ⟨_, _, _, _, _, _, _, hf2m⟩ := h
    exact hf2m.of_le (by omega)
  · obtain ⟨hv, hprev0, hcorr0, hfw, hflc, hfws, hfrmq, hf2m⟩ := h
    have hcc_ws : colorCountWsSize d.m d.k = 4 * d.m + d.k := rfl
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem ℓ t => ℓ + rem = d.m + 1 ∧
        (∀ c < d.k, t.mem (d.wsBase + c) = d.m + 1 ∨ t.mem (d.wsBase + c) < ℓ) ∧
        (∀ u < d.m, t.mem (d.wsBase + d.k + u) ≤ ℓ) ∧
        (∀ addr, (addr < d.wsBase ∨ d.wsBase + d.k + d.m ≤ addr) → t.mem addr = s.mem addr))
      (fun rem ℓ t ⟨hsum, hpv, hcr, hpres⟩ => by
        have hvt := colorCountValid_of_pres hv (fun addr _ h2 =>
          hpres addr (by omega))
        have hs := ccCorrStep_bounds_step hv (by omega) hpv hcr hpres
        dsimp only at hs
        refine ⟨⟨hvt, by dsimp only; omega, hpv, hcr, hfw, hflc, hfws, hfrmq, hf2m⟩, ?_⟩
        rw [hs.1]; exact ⟨by omega, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩)
      ⟨Nat.zero_add _, fun c hc => Or.inl (hprev0 c hc),
        fun u hu => by rw [hcorr0 u hu], fun _ _ => rfl⟩

/-- Admissibility of `ccCorrLoop`. -/
theorem validHistory_ccCorrLoop {w : ℕ} {a : ColorCountArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : ColorCountValid a s.mem)
    (hprev0 : ∀ c < a.k, s.mem (a.wsBase + c) = a.m + 1)
    (hcorr0 : ∀ u < a.m, s.mem (a.wsBase + a.k + u) = 0)
    (hw_fr : a.wBase + a.m ≤ s.frontier) (hlc_fr : a.leafColBase + a.m + 1 ≤ s.frontier)
    (hws_fr : a.wsBase + colorCountWsSize a.m a.k ≤ s.frontier)
    (hrmq_fr : a.rmq.blkSigBase + 30 * a.m + 12 ≤ s.frontier)
    (hf3m : Fits w (3 * a.m + 3)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (ccCorrLoop a)) := by
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have haux : ∀ rem ℓ t, ℓ + rem = a.m + 1 → Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ c < a.k, t.mem (a.wsBase + c) = a.m + 1 ∨ t.mem (a.wsBase + c) < ℓ) →
      (∀ u < a.m, t.mem (a.wsBase + a.k + u) ≤ ℓ) →
      (∀ addr, (addr < a.wsBase ∨ a.wsBase + a.k + a.m ≤ addr) → t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate ccCorrStep a rem ℓ)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro ℓ t hsum hwft hfrt hpv hcr hpres
      have hvt := colorCountValid_of_pres hv (fun addr _ h2 =>
        hpres addr (by omega))
      have hcol_lt := hvt.col_lt ℓ (by omega)
      have hv_step : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (ccCorrStep (a, ℓ))) := by
        unfold ccCorrStep; dsimp only
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hf3m.of_le (by omega)) ?_))
        refine validHistory_ite (fun hplt => ?_) (fun _ => validHistory_pure _ _ _)
        set t1 : Memory.State :=
          ⟨Function.update t.mem (a.wsBase + t.mem (a.leafColBase + ℓ)) ℓ, t.frontier⟩
        have hvt1 : ColorCountValid a t1.mem := colorCountValid_of_pres hv (fun addr _ h2 => by
          dsimp only [t1]
          rw [Function.update_of_ne (by omega)]
          exact hpres addr (by omega))
        have hvq := validHistory_rmqQueryProg (w := w) (s := t1) hvt1.rmq_v
          (l := t.mem (a.wsBase + t.mem (a.leafColBase + ℓ))) (r := ℓ - 1)
          (by omega) (by rw [hv.rmq_n]; omega)
          (by rw [hv.rmq_arr, hv.rmq_n]; dsimp only [t1]; rw [hfrt]; omega)
          (by dsimp only [t1]; rw [hfrt]; have := hv.rmq_bs; omega)
          (by dsimp only [t1]; rw [hfrt]; have := hv.rmq_mt; omega)
          (by dsimp only [t1]; rw [hfrt]; have := hv.rmq_st; omega)
          (by dsimp only [t1]; rw [hfrt]; have := hv.rmq_log; omega)
          (by dsimp only [t1]; rw [hfrt]; have := hv.rmq_pow; omega)
        refine validHistory_bind_step hvq ?_
        rw [clientState_rmqQueryProg]
        have hq := rmqQueryProg_spec hvt1.rmq_v
          (l := t.mem (a.wsBase + t.mem (a.leafColBase + ℓ))) (r := ℓ - 1)
          (by omega) (by rw [hv.rmq_n]; omega)
        have hle := hq.m_le
        dsimp only [t1] at hle
        set kStar := (Memory.spec 0).clientResult
          ⟨Function.update t.mem (a.wsBase + t.mem (a.leafColBase + ℓ)) ℓ, t.frontier⟩
          (rmqQueryProg (a.rmq, t.mem (a.wsBase + t.mem (a.leafColBase + ℓ)), ℓ - 1))
        refine validHistory_read_bind (by dsimp only [t1]; omega) ?_
        have hcur_le : t1.mem (a.wsBase + a.k + kStar) ≤ ℓ := by
          dsimp only [t1]; rw [Function.update_of_ne (by omega)]; exact hcr kStar (by omega)
        exact validHistory_write_bind (by dsimp only [t1]; omega) (hf3m.of_le (by omega))
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_step ?_
      have hwft' := wellFormed_clientState hwft hv_step
      have hs := ccCorrStep_bounds_step hv (by omega) hpv hcr hpres
      rw [hs.1]
      exact ih (ℓ + 1) _ (by omega) hwft' (hs.2.1.trans hfrt) hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  unfold ccCorrLoop
  exact validHistory_bind_step (haux (a.m + 1) 0 s (Nat.zero_add _) hwf rfl
    (fun c hc => Or.inl (hprev0 c hc)) (fun u hu => by rw [hcorr0 u hu])
    (fun _ _ => rfl)) (validHistory_pure _ _ _)

/-! ## Pass 2: Bottom-up subtree `(leafSum, corrSum)` (`ccBottomUpLoop`) -/

private def ccBottomUpStep (p : ColorCountArgs × ℕ) : Memory.Prog ℕ := do
  let a := p.1; let idx := p.2
  let corrBase := a.wsBase + a.k
  let leafSumBase := a.wsBase + a.k + a.m
  let corrSumBase := a.wsBase + a.k + 2 * a.m
  let u ← Memory.read (a.popBase + idx)
  let lc ← Memory.read (a.leftBase + u)
  let rc ← Memory.read (a.rightBase + u)
  let lLeaf ← ccReadOr ((leafSumBase, a.m), (lc, 1))
  let rLeaf ← ccReadOr ((leafSumBase, a.m), (rc, 1))
  Memory.write (leafSumBase + u) (lLeaf + rLeaf)
  let lCorr ← ccReadOr ((corrSumBase, a.m), (lc, 0))
  let rCorr ← ccReadOr ((corrSumBase, a.m), (rc, 0))
  let cSelf ← Memory.read (corrBase + u)
  Memory.write (corrSumBase + u) (cSelf + lCorr + rCorr)
  pure (idx + 1)

/-- Pass 2 of `colorCountProg`: computes subtree leaf counts and correction counts bottom-up along
`popOrder`. -/
def ccBottomUpLoop (a : ColorCountArgs) : Memory.Prog Unit := do
  let _ ← iterate ccBottomUpStep a a.m 0
  pure ()

private def ccBottomUpInv (a : ColorCountArgs) (s : Memory.State) (rem p : ℕ)
    (t : Memory.State) : Prop :=
  let w := fun j => s.mem (a.wBase + j)
  let col := fun ℓ => s.mem (a.leafColBase + ℓ)
  p + rem = a.m ∧
  (∀ q < p,
    let u := s.mem (a.popBase + q)
    t.mem (a.wsBase + a.k + a.m + u) = lcpTreeR w a.m u - lcpTreeL w u + 2 ∧
    t.mem (a.wsBase + a.k + 2 * a.m + u) =
      ∑ j ∈ Finset.Icc (lcpTreeL w u) (lcpTreeR w a.m u), corrTarget w col a.m (a.m + 1) j) ∧
  (∀ addr, (addr < a.wsBase + a.k + a.m ∨ a.wsBase + a.k + 3 * a.m ≤ addr) →
    t.mem addr = s.mem addr) ∧
  t.frontier = s.frontier

private theorem ccBottomUpInv_step {a : ColorCountArgs} {s t : Memory.State} {rem p : ℕ}
    (hv : ColorCountValid a s.mem)
    (hcorr : ∀ u < a.m, s.mem (a.wsBase + a.k + u) =
      corrTarget (fun j => s.mem (a.wBase + j)) (fun ℓ => s.mem (a.leafColBase + ℓ))
        a.m (a.m + 1) u)
    (hinv : ccBottomUpInv a s (rem + 1) p t) :
    (Memory.spec 0).clientResult t (ccBottomUpStep (a, p)) = p + 1 ∧
    ccBottomUpInv a s rem (p + 1) ((Memory.spec 0).clientState t (ccBottomUpStep (a, p))) := by
  classical
  obtain ⟨hsum, hdone, hpres, hfr⟩ := hinv
  let w := fun j => s.mem (a.wBase + j)
  let col := fun ℓ => s.mem (a.leafColBase + ℓ)
  let lsB := a.wsBase + a.k + a.m
  let csB := a.wsBase + a.k + 2 * a.m
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have hp : p < a.m := by omega
  have hro_eq : ∀ addr,
      (a.wBase ≤ addr ∧ addr < a.wBase + a.m) ∨
      (a.leftBase ≤ addr ∧ addr < a.leftBase + a.m) ∨
      (a.rightBase ≤ addr ∧ addr < a.rightBase + a.m) ∨
      (a.popBase ≤ addr ∧ addr < a.popBase + a.m) →
      t.mem addr = s.mem addr := fun addr ha => by
    apply hpres
    by_contra hnot
    have hr := hv.ro_disj addr (Or.inr (by omega))
    rcases ha with h | h | h | h <;> omega
  have hu_eq : t.mem (a.popBase + p) = s.mem (a.popBase + p) :=
    hro_eq _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  set u := s.mem (a.popBase + p)
  have hu_lt : u < a.m := hv.pop_lt p hp
  have hlc_eq : t.mem (a.leftBase + u) = s.mem (a.leftBase + u) :=
    hro_eq _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hrc_eq : t.mem (a.rightBase + u) = s.mem (a.rightBase + u) :=
    hro_eq _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have hcself_eq : t.mem (a.wsBase + a.k + u) = corrTarget w col a.m (a.m + 1) u :=
    (hpres _ (by omega)).trans (hcorr u hu_lt)
  set lc := s.mem (a.leftBase + u)
  set rc := s.mem (a.rightBase + u)
  have hLsp := hv.left_spec u hu_lt
  have hRsp := hv.right_spec p hp
  dsimp only at hLsp hRsp
  change lc ≤ a.m ∧ (lc = a.m → lcpTreeL w u = u) ∧
    (lc < a.m → (∃ p' < a.m, s.mem (a.popBase + p') = lc ∧
      ∀ q < a.m, s.mem (a.popBase + q) = u → p' < q) ∧
      lcpTreeL w u = lcpTreeL w lc ∧ lcpTreeR w a.m lc + 1 = u) at hLsp
  change rc ≤ a.m ∧ (rc = a.m → lcpTreeR w a.m u = u) ∧
    (rc < a.m → (∃ q < p, s.mem (a.popBase + q) = rc) ∧
      lcpTreeL w rc = u + 1 ∧ lcpTreeR w a.m u = lcpTreeR w a.m rc) at hRsp
  have hLu_le : lcpTreeL w u ≤ u := lcpTreeL_le w u
  have hRu_ge : u ≤ lcpTreeR w a.m u := le_lcpTreeR w a.m u
  refine ⟨?_, ?_⟩
  · unfold ccBottomUpStep; dsimp only
    rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind, clientResult_bind, clientResult_bind_write,
      clientResult_bind, clientResult_bind, clientResult_bind_read,
      clientResult_bind_write, clientResult_pure]
  unfold ccBottomUpStep; dsimp only
  rw [clientState_bind_read, hu_eq,
    clientState_bind_read, hlc_eq,
    clientState_bind_read, hrc_eq,
    clientState_bind, clientResult_ccReadOr, clientState_ccReadOr,
    clientState_bind, clientResult_ccReadOr, clientState_ccReadOr,
    clientState_bind_write]
  set lsVal := (if lc = a.m then 1 else t.mem (lsB + lc)) +
    (if rc = a.m then 1 else t.mem (lsB + rc))
  have hls_val : lsVal = lcpTreeR w a.m u - lcpTreeL w u + 2 := by
    have hleft_v : (if lc = a.m then 1 else t.mem (lsB + lc)) = u - lcpTreeL w u + 1 := by
      split_ifs with hlm
      · have := hLsp.2.1 hlm; omega
      · obtain ⟨⟨p', hp', hpp', hall⟩, hLeq, hReq⟩ := hLsp.2.2 (by have := hLsp.1; omega)
        have hd := (hdone p' (hall p hp rfl)).1
        rw [hpp'] at hd
        have h1 := lcpTreeL_le w lc; have h2 := le_lcpTreeR w a.m lc
        dsimp only [lsB, w] at hd h1 h2 hLeq hReq ⊢
        rw [hd]; omega
    have hright_v : (if rc = a.m then 1 else t.mem (lsB + rc)) = lcpTreeR w a.m u - u + 1 := by
      split_ifs with hrm
      · have := hRsp.2.1 hrm; omega
      · obtain ⟨⟨q, hqp, hqeq⟩, hLeq, hReq⟩ := hRsp.2.2 (by have := hRsp.1; omega)
        have hd := (hdone q hqp).1
        rw [hqeq] at hd
        have h1 := lcpTreeL_le w rc; have h2 := le_lcpTreeR w a.m rc
        dsimp only [lsB, w] at hd h1 h2 hLeq hReq ⊢
        rw [hd]; omega
    dsimp only [lsVal]; rw [hleft_v, hright_v]; omega
  rw [clientState_bind, clientResult_ccReadOr, clientState_ccReadOr,
    clientState_bind, clientResult_ccReadOr, clientState_ccReadOr,
    clientState_bind_read, clientState_bind_write, clientState_pure]
  have hupd_cs : ∀ j < a.m,
      Function.update t.mem (lsB + u) lsVal (csB + j) = t.mem (csB + j) := fun j hj => by
    rw [Function.update_of_ne (by dsimp [lsB, csB]; omega)]
  have hupd_self : Function.update t.mem (lsB + u) lsVal (a.wsBase + a.k + u) =
      corrTarget w col a.m (a.m + 1) u := by
    rw [Function.update_of_ne (by dsimp [lsB]; omega), hcself_eq]
  set csVal := Function.update t.mem (lsB + u) lsVal (a.wsBase + a.k + u) +
    (if lc = a.m then 0 else Function.update t.mem (lsB + u) lsVal (csB + lc)) +
    (if rc = a.m then 0 else Function.update t.mem (lsB + u) lsVal (csB + rc))
  have hcs_val : csVal =
      ∑ j ∈ Finset.Icc (lcpTreeL w u) (lcpTreeR w a.m u), corrTarget w col a.m (a.m + 1) j := by
    have hleft_c : (if lc = a.m then 0 else Function.update t.mem (lsB + u) lsVal (csB + lc)) =
        ∑ j ∈ Finset.Ico (lcpTreeL w u) u, corrTarget w col a.m (a.m + 1) j := by
      split_ifs with hlm
      · rw [hLsp.2.1 hlm]; simp
      · have hlt : lc < a.m := by have := hLsp.1; omega
        obtain ⟨⟨p', hp', hpp', hall⟩, hLeq, hReq⟩ := hLsp.2.2 hlt
        have hd := (hdone p' (hall p hp rfl)).2
        rw [hpp'] at hd
        rw [hupd_cs lc hlt]; dsimp only [csB, w, col] at hd hLeq hReq ⊢; rw [hd]
        congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hright_c : (if rc = a.m then 0 else Function.update t.mem (lsB + u) lsVal (csB + rc)) =
        ∑ j ∈ Finset.Ioc u (lcpTreeR w a.m u), corrTarget w col a.m (a.m + 1) j := by
      split_ifs with hrm
      · rw [hRsp.2.1 hrm]; simp
      · have hlt : rc < a.m := by have := hRsp.1; omega
        obtain ⟨⟨q, hqp, hqeq⟩, hLeq, hReq⟩ := hRsp.2.2 hlt
        have hd := (hdone q hqp).2
        rw [hqeq] at hd
        rw [hupd_cs rc hlt]; dsimp only [csB, w, col] at hd hLeq hReq ⊢; rw [hd]
        congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    dsimp only [csVal]
    rw [hupd_self, hleft_c, hright_c]
    have hsplit : Finset.Icc (lcpTreeL w u) (lcpTreeR w a.m u) =
        insert u (Finset.Ico (lcpTreeL w u) u ∪ Finset.Ioc u (lcpTreeR w a.m u)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Ico, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_union (by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega)]
    omega
  refine ⟨by omega, fun q hq => ?_, fun addr haddr => ?_, hfr⟩
  · dsimp only
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_of_ne (by dsimp [lsB, csB]; omega), Function.update_self,
        Function.update_self]
      exact ⟨hls_val, hcs_val⟩
    · have hne : s.mem (a.popBase + q) ≠ u := fun heq => hqp (hv.pop_inj q (by omega) p hp heq)
      have hq_lt : s.mem (a.popBase + q) < a.m := hv.pop_lt q (by omega)
      rw [Function.update_of_ne (by dsimp [lsB, csB]; omega),
        Function.update_of_ne (by dsimp [lsB]; omega),
        Function.update_of_ne (by dsimp [csB]; omega),
        Function.update_of_ne (by dsimp [lsB, csB]; omega)]
      exact hdone q (by omega)
  · dsimp only
    rw [Function.update_of_ne (by dsimp [csB]; omega),
      Function.update_of_ne (by dsimp [lsB]; omega)]
    exact hpres addr haddr

private theorem ccBottomUpInv_child_bounds {a : ColorCountArgs} {s t : Memory.State} {rem p : ℕ}
    (hv : ColorCountValid a s.mem)
    (hcorr : ∀ u < a.m, s.mem (a.wsBase + a.k + u) =
      corrTarget (fun j => s.mem (a.wBase + j)) (fun ℓ => s.mem (a.leafColBase + ℓ))
        a.m (a.m + 1) u)
    (hinv : ccBottomUpInv a s (rem + 1) p t) :
    let u := t.mem (a.popBase + p)
    let lc := t.mem (a.leftBase + u)
    let rc := t.mem (a.rightBase + u)
    t.mem (a.wsBase + a.k + u) ≤ a.m + 1 ∧
    (lc < a.m → t.mem (a.wsBase + a.k + a.m + lc) ≤ a.m + 1 ∧
      t.mem (a.wsBase + a.k + 2 * a.m + lc) ≤ a.m + 1) ∧
    (rc < a.m → t.mem (a.wsBase + a.k + a.m + rc) ≤ a.m + 1 ∧
      t.mem (a.wsBase + a.k + 2 * a.m + rc) ≤ a.m + 1) := by
  obtain ⟨hsum, hdone, hpres, _⟩ := hinv
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have hp : p < a.m := by omega
  have hro : ∀ addr,
      (a.leftBase ≤ addr ∧ addr < a.leftBase + a.m) ∨
      (a.rightBase ≤ addr ∧ addr < a.rightBase + a.m) ∨
      (a.popBase ≤ addr ∧ addr < a.popBase + a.m) →
      t.mem addr = s.mem addr := fun addr ha => by
    apply hpres; by_contra hnot
    have hr := hv.ro_disj addr (Or.inr (by omega))
    rcases ha with h | h | h <;> omega
  have hu_eq : t.mem (a.popBase + p) = s.mem (a.popBase + p) :=
    hro _ (Or.inr (Or.inr ⟨by omega, by omega⟩))
  set u := s.mem (a.popBase + p)
  have hu_lt : u < a.m := hv.pop_lt p hp
  have hlc_eq : t.mem (a.leftBase + u) = s.mem (a.leftBase + u) :=
    hro _ (Or.inl ⟨by omega, by omega⟩)
  have hrc_eq : t.mem (a.rightBase + u) = s.mem (a.rightBase + u) :=
    hro _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
  dsimp only
  rw [hu_eq, hlc_eq, hrc_eq]
  refine ⟨?_, fun hlc => ?_, fun hrc => ?_⟩
  · rw [hpres _ (by omega), hcorr u hu_lt]; exact corrTarget_le _ _ _ _ _
  · obtain ⟨⟨p', hp', hpp', hall⟩, _, _⟩ := (hv.left_spec u hu_lt).2.2 hlc
    have hd := hdone p' (hall p hp rfl)
    rw [hpp'] at hd
    have hRlt := lcpTreeR_lt (w := fun j => s.mem (a.wBase + j)) (m := a.m) hlc
    exact ⟨by rw [hd.1]; omega, hd.2 ▸ sum_corrTarget_le _ _ hlc⟩
  · have hRsp := hv.right_spec p hp; dsimp only at hRsp
    obtain ⟨⟨q, hqp, hqq⟩, _, _⟩ := hRsp.2.2 hrc
    have hd := hdone q hqp
    rw [hqq] at hd
    dsimp only [u] at hrc
    have hRlt := lcpTreeR_lt (w := fun j => s.mem (a.wBase + j)) (m := a.m) hrc
    exact ⟨by rw [hd.1]; omega, hd.2 ▸ sum_corrTarget_le _ _ hrc⟩

/-- Functional specification of `ccBottomUpLoop`. -/
theorem ccBottomUpLoop_spec {a : ColorCountArgs} {s : Memory.State}
    (hv : ColorCountValid a s.mem)
    (hcorr : ∀ u < a.m, s.mem (a.wsBase + a.k + u) =
      corrTarget (fun j => s.mem (a.wBase + j)) (fun ℓ => s.mem (a.leafColBase + ℓ))
        a.m (a.m + 1) u) :
    let w := fun j => s.mem (a.wBase + j)
    let col := fun ℓ => s.mem (a.leafColBase + ℓ)
    let s' := (Memory.spec 0).clientState s (ccBottomUpLoop a)
    (∀ u < a.m,
      s'.mem (a.wsBase + a.k + a.m + u) = lcpTreeR w a.m u - lcpTreeL w u + 2 ∧
      s'.mem (a.wsBase + a.k + 2 * a.m + u) =
        prevPairsCount col a.m (lcpTreeL w u) (lcpTreeR w a.m u + 1)) ∧
    (∀ addr, (addr < a.wsBase + a.k + a.m ∨ a.wsBase + a.k + 3 * a.m ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (ccBottomUpLoop a) s ≤ 12 * a.m := by
  have hinv := iterate_invariant_of ccBottomUpStep a (I := ccBottomUpInv a s)
    (fun rem p t hi => by
      have hs := ccBottomUpInv_step hv hcorr hi
      rw [hs.1]; exact hs.2)
    (n := a.m) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of ccBottomUpStep 12 a
    (fun idx t => by
      unfold ccBottomUpStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', clientState_ccReadOr,
        memoryCost_bind', clientState_ccReadOr,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', clientState_ccReadOr,
        memoryCost_bind', clientState_ccReadOr,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_write, memoryCost_pure]
      have h1 := memoryCost_ccReadOr_le (a.wsBase + a.k + a.m) a.m
        (t.mem (a.leftBase + t.mem (a.popBase + idx))) 1 t
      have h2 := memoryCost_ccReadOr_le (a.wsBase + a.k + a.m) a.m
        (t.mem (a.rightBase + t.mem (a.popBase + idx))) 1 t
      set t1 : Memory.State :=
        ⟨Function.update t.mem (a.wsBase + a.k + a.m + t.mem (a.popBase + idx))
          ((Memory.spec 0).clientResult t
              (ccReadOr ((a.wsBase + a.k + a.m, a.m),
                t.mem (a.leftBase + t.mem (a.popBase + idx)), 1)) +
            (Memory.spec 0).clientResult t
              (ccReadOr ((a.wsBase + a.k + a.m, a.m),
                t.mem (a.rightBase + t.mem (a.popBase + idx)), 1))), t.frontier⟩
      have h3 := memoryCost_ccReadOr_le (a.wsBase + a.k + 2 * a.m) a.m
        (t.mem (a.leftBase + t.mem (a.popBase + idx))) 0 t1
      have h4 := memoryCost_ccReadOr_le (a.wsBase + a.k + 2 * a.m) a.m
        (t.mem (a.rightBase + t.mem (a.popBase + idx))) 0 t1
      omega) a.m 0 s
  dsimp only
  unfold ccBottomUpLoop
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  have hp_eq : (Memory.spec 0).clientResult s (iterate ccBottomUpStep a a.m 0) = a.m := by
    have := hinv.1; omega
  refine ⟨fun u hu => ?_, hinv.2.2.1, hinv.2.2.2, by omega⟩
  obtain ⟨p, hpm, hpu⟩ := hv.pop_surj u hu
  have hd := hinv.2.1 p (by omega)
  rw [hpu] at hd
  exact ⟨hd.1, hd.2.trans (sum_corrTarget_eq_prevPairsCount _ _ hu)⟩

private theorem ccBottomUpStep_realizes :
    Realizes .exact ccBottomUpStep (WordEncoding.encode (α := ColorCountArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let a := p.1; let idx := p.2
        let u := s.mem (a.popBase + idx)
        let lc := s.mem (a.leftBase + u)
        let rc := s.mem (a.rightBase + u)
        ColorCountValid a s.mem ∧ idx < a.m ∧
        s.mem (a.wsBase + a.k + u) ≤ a.m + 1 ∧
        (lc < a.m → s.mem (a.wsBase + a.k + a.m + lc) ≤ a.m + 1 ∧
          s.mem (a.wsBase + a.k + 2 * a.m + lc) ≤ a.m + 1) ∧
        (rc < a.m → s.mem (a.wsBase + a.k + a.m + rc) ≤ a.m + 1 ∧
          s.mem (a.wsBase + a.k + 2 * a.m + rc) ≤ a.m + 1) ∧
        Fits w (a.popBase + a.m) ∧ Fits w (a.leftBase + a.m) ∧ Fits w (a.rightBase + a.m) ∧
        Fits w (a.wsBase + colorCountWsSize a.m a.k) ∧ Fits w (3 * a.m + 3))
      (fun _ _ => 0) := by
  unfold ccBottomUpStep
  realize [ccReadOr_realizes]
  all_goals
    obtain ⟨hv, hidx, hself, hlc_bd, hrc_bd, hfp, hfl, hfr, hfws, hf3m⟩ := h
    have hcc_ws : colorCountWsSize d.1.m d.1.k = 4 * d.1.m + d.1.k := rfl
    have hu_lt := hv.pop_lt d.2 hidx
    have hlc_le := (hv.left_spec _ hu_lt).1
    have hrc_le := (hv.right_spec d.2 hidx).1
    try first
      | exact hfp.of_le (by omega)
      | exact hfl.of_le (by omega)
      | exact hfr.of_le (by omega)
      | exact hfws.of_le (by omega)
      | omega
  · simp only [clientResult_ccReadOr]
    repeat rw [clientState_ccReadOr_arg]
    split_ifs with h1 h2
    · exact hf3m.of_le (by omega)
    · have := (hrc_bd (by omega)).1; exact hf3m.of_le (by omega)
    · have := (hlc_bd (by omega)).1; exact hf3m.of_le (by omega)
    · have := (hlc_bd (by omega)).1; have := (hrc_bd (by omega)).1; exact hf3m.of_le (by omega)
  · simp only [clientResult_ccReadOr]
    repeat rw [clientState_ccReadOr_arg]
    dsimp only
    rw [Function.update_of_ne (by omega)]
    split_ifs with h1 h2
    · exact hf3m.of_le (by omega)
    · rw [Function.update_of_ne (by omega)]
      have := (hrc_bd (by omega)).2; exact hf3m.of_le (by omega)
    · rw [Function.update_of_ne (by omega)]
      have := (hlc_bd (by omega)).2; exact hf3m.of_le (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have := (hlc_bd (by omega)).2; have := (hrc_bd (by omega)).2; exact hf3m.of_le (by omega)

/-- Exact Word-RAM realization of `ccBottomUpLoop` (no zero-initialization needed on `leafSum` or
`corrSum`). -/
theorem ccBottomUpLoop_realizes :
    Realizes .exact ccBottomUpLoop (WordEncoding.encode (α := ColorCountArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        ColorCountValid a s.mem ∧
        (∀ u < a.m, s.mem (a.wsBase + a.k + u) =
          corrTarget (fun j => s.mem (a.wBase + j)) (fun ℓ => s.mem (a.leafColBase + ℓ))
            a.m (a.m + 1) u) ∧
        Fits w (a.popBase + a.m) ∧ Fits w (a.leftBase + a.m) ∧ Fits w (a.rightBase + a.m) ∧
        Fits w (a.wsBase + colorCountWsSize a.m a.k) ∧ Fits w (3 * a.m + 3))
      (fun _ _ => 0) := by
  unfold ccBottomUpLoop
  realize [ccBottomUpStep_realizes]
  obtain ⟨hv, hcorr, hfp, hfl, hfr, hfws, hf3m⟩ := h
  have hcc_ws : colorCountWsSize d.m d.k = 4 * d.m + d.k := rfl
  refine iterationSafe_of_stepInv _ _ w _ (ccBottomUpInv d s)
    (fun rem p t hi => by
      have hvt := colorCountValid_of_pres hv (fun addr _ h2 =>
        hi.2.2.1 addr (by omega))
      have ⟨hself, hlc_bd, hrc_bd⟩ := ccBottomUpInv_child_bounds hv hcorr hi
      have hst := ccBottomUpInv_step hv hcorr hi
      dsimp only
      refine ⟨⟨hvt, by have := hi.1; omega, hself, hlc_bd, hrc_bd, hfp, hfl, hfr, hfws, hf3m⟩, ?_⟩
      rw [hst.1]; exact hst.2)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩

/-- Admissibility of `ccBottomUpLoop`. -/
theorem validHistory_ccBottomUpLoop {w : ℕ} {a : ColorCountArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : ColorCountValid a s.mem)
    (hcorr : ∀ u < a.m, s.mem (a.wsBase + a.k + u) =
      corrTarget (fun j => s.mem (a.wBase + j)) (fun ℓ => s.mem (a.leafColBase + ℓ))
        a.m (a.m + 1) u)
    (hl_fr : a.leftBase + a.m ≤ s.frontier) (hr_fr : a.rightBase + a.m ≤ s.frontier)
    (hp_fr : a.popBase + a.m ≤ s.frontier)
    (hws_fr : a.wsBase + colorCountWsSize a.m a.k ≤ s.frontier)
    (hf3m : Fits w (3 * a.m + 3)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (ccBottomUpLoop a)) := by
  have hcc_ws : colorCountWsSize a.m a.k = 4 * a.m + a.k := rfl
  have haux : ∀ rem p t, Memory.WellFormed w t → ccBottomUpInv a s rem p t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate ccBottomUpStep a rem p)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro p t hwft hi
      have hfrt : t.frontier = s.frontier := hi.2.2.2
      have hvt := colorCountValid_of_pres hv (fun addr _ h2 =>
        hi.2.2.1 addr (by omega))
      have hp : p < a.m := by have := hi.1; omega
      have hu_lt := hvt.pop_lt p hp
      have hlc_le := (hvt.left_spec _ hu_lt).1
      have hrc_le := (hvt.right_spec p hp).1
      have ⟨hself, hlc_bd, hrc_bd⟩ := ccBottomUpInv_child_bounds hv hcorr hi
      have hv_step : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (ccBottomUpStep (a, p))) := by
        unfold ccBottomUpStep; dsimp only
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) ?_))
        refine validHistory_bind_step (validHistory_ccReadOr hlc_le (by omega)) ?_
        rw [clientResult_ccReadOr, clientState_ccReadOr]
        refine validHistory_bind_step (validHistory_ccReadOr hrc_le (by omega)) ?_
        rw [clientResult_ccReadOr, clientState_ccReadOr]
        set lsVal := (if t.mem (a.leftBase + t.mem (a.popBase + p)) = a.m then 1
            else t.mem (a.wsBase + a.k + a.m + t.mem (a.leftBase + t.mem (a.popBase + p)))) +
            (if t.mem (a.rightBase + t.mem (a.popBase + p)) = a.m then 1
            else t.mem (a.wsBase + a.k + a.m + t.mem (a.rightBase + t.mem (a.popBase + p))))
        have hls_le : lsVal ≤ 2 * a.m + 2 := by
          dsimp only [lsVal]; split_ifs with h1 h2
          · omega
          · have := (hrc_bd (by omega)).1; omega
          · have := (hlc_bd (by omega)).1; omega
          · have := (hlc_bd (by omega)).1; have := (hrc_bd (by omega)).1; omega
        refine validHistory_write_bind (by omega) (hf3m.of_le (by omega)) ?_
        refine validHistory_bind_step (validHistory_ccReadOr hlc_le (by dsimp only; omega)) ?_
        rw [clientResult_ccReadOr, clientState_ccReadOr]
        refine validHistory_bind_step (validHistory_ccReadOr hrc_le (by dsimp only; omega)) ?_
        rw [clientResult_ccReadOr, clientState_ccReadOr]
        refine validHistory_read_bind (by dsimp only; omega) ?_
        have hcs_le :
            Function.update t.mem (a.wsBase + a.k + a.m + t.mem (a.popBase + p)) lsVal
              (a.wsBase + a.k + t.mem (a.popBase + p)) +
            (if t.mem (a.leftBase + t.mem (a.popBase + p)) = a.m then 0 else
              Function.update t.mem (a.wsBase + a.k + a.m + t.mem (a.popBase + p)) lsVal
                (a.wsBase + a.k + 2 * a.m + t.mem (a.leftBase + t.mem (a.popBase + p)))) +
            (if t.mem (a.rightBase + t.mem (a.popBase + p)) = a.m then 0 else
              Function.update t.mem (a.wsBase + a.k + a.m + t.mem (a.popBase + p)) lsVal
                (a.wsBase + a.k + 2 * a.m + t.mem (a.rightBase + t.mem (a.popBase + p)))) ≤
            3 * a.m + 3 := by
          rw [Function.update_of_ne (by omega)]
          split_ifs with h1 h2
          · omega
          · rw [Function.update_of_ne (by omega)]; have := (hrc_bd (by omega)).2; omega
          · rw [Function.update_of_ne (by omega)]; have := (hlc_bd (by omega)).2; omega
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            have := (hlc_bd (by omega)).2; have := (hrc_bd (by omega)).2; omega
        exact validHistory_write_bind (by dsimp only; omega) (hf3m.of_le (by omega))
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_step ?_
      have hwft' := wellFormed_clientState hwft hv_step
      have hst := ccBottomUpInv_step hv hcorr hi
      rw [hst.1]
      exact ih (p + 1) _ hwft' hst.2
  unfold ccBottomUpLoop
  exact validHistory_bind_step (haux a.m 0 s hwf
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩)
    (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
