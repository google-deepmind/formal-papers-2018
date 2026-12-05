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
public import Papers.arxiv_1810_02099.WordRAM.Runs
public import Papers.arxiv_1810_02099.WordRAM.DSUPaint

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Construction of `L_x` (`IntervalPaint`)

Implements `buildArrayLProg`, which computes the square-free prefix length array
`L_x[i] = longestSqFreeAt x i` (`arXiv:1810.02099`, Section 2, `main.tex:181-193`) in strict
linear Word-RAM time `O(n + K)` and space `O(n + K)`:

1. Extracts all runs `(outL, outR, outP)` of `x` (`cnt ≤ 2 * n`) via `runsProg`.
2. Computes `C[0..n)` (`arrayCProg`) in a scatter + right-to-left suffix-minimum sweep.
3. Sorts the runs by period via `countingSortOffsetProg` and paints `S[0..n)` (`arraySProg`) via
   the deterministic `O(n)` micro-macro DSU interval painter `dsuPaintProg`.
4. Combines `C` and `S` (`arrayLCombineProg`) into `L_x[0..n)` and bridges directly to
   `arrayL_eq_longestSqFreeAt`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.CountingSort
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Workspace Size, Arguments, and Preconditions -/

/-- Scratch workspace size required by `buildArrayLProg` on length `n` and alphabet bound `K`. -/
abbrev arrayLWsSize (n K : ℕ) : ℕ :=
  8 * n + runsWsSize n K

/-- Memory layout arguments for `buildArrayLProg`. -/
@[ext] structure ArrayLArgs where
  /-- Base address of input string `x[0..n)`. -/
  txtBase : ℕ
  /-- Length `n` of input string `x`. -/
  n : ℕ
  /-- Strict upper bound `K ≥ 2` on symbols of `x` (`1 ≤ x[i] < K`). -/
  K : ℕ
  /-- Base address of output array `L_x[0..n)`. -/
  lBase : ℕ
  /-- Base address of scratch workspace (`arrayLWsSize n K` words). -/
  wsBase : ℕ

/-- Tuple encoding of `ArrayLArgs` for `WordEncoding`. -/
@[expose] def ArrayLArgs.equiv : ArrayLArgs ≃ (ℕ × ℕ × ℕ) × (ℕ × ℕ) where
  toFun a := ((a.txtBase, a.n, a.K), (a.lBase, a.wsBase))
  invFun := fun ((t, n, K), (l, w)) => ⟨t, n, K, l, w⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ArrayLArgs := .ofEquiv ArrayLArgs.equiv

/-- Precondition bundle for `buildArrayLProg`. -/
structure ArrayLValid (a : ArrayLArgs) (mem : ℕ → ℕ) : Prop where
  /-- Alphabet bound is at least `2`. -/
  K_ge2 : 2 ≤ a.K
  /-- All symbols of `x` are positive. -/
  chars_pos : ∀ i < a.n, 1 ≤ mem (a.txtBase + i)
  /-- All symbols of `x` are strictly below `K`. -/
  chars_lt : ∀ i < a.n, mem (a.txtBase + i) < a.K
  /-- Input text and output `L_x` do not overlap. -/
  txt_l : Disj a.txtBase a.n a.lBase a.n
  /-- Input text and scratch workspace do not overlap. -/
  txt_ws : Disj a.txtBase a.n a.wsBase (arrayLWsSize a.n a.K)
  /-- Output `L_x` and scratch workspace do not overlap. -/
  l_ws : Disj a.lBase a.n a.wsBase (arrayLWsSize a.n a.K)

/-! ## Stage 2: Array `C` (`arrayCProg`) -/

private def arrayCScatterStep (p : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let outL := p.1.1; let outP := p.1.2.1; let minEnd := p.1.2.2; let idx := p.2
  let l ← Memory.read (outL + idx)
  let per ← Memory.read (outP + idx)
  let e := l + 2 * per
  let cur ← Memory.read (minEnd + l)
  if e < cur then do
    Memory.write (minEnd + l) e
    pure (idx + 1)
  else
    pure (idx + 1)

private def arrayCSweepStep (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := p.1.1; let minEnd := p.1.2.1; let cBase := p.1.2.2
  let step := p.2.1; let best := p.2.2
  let i := n - 1 - step
  let cval := if best = n + 1 then n + 1 else best - i
  Memory.write (cBase + i) cval
  let v ← Memory.read (minEnd + i)
  let best' := if v < best then v else best
  pure (step + 1, best')

/-- Computes `C[0..n)` from runs `(outL, outP)[0..cnt)` using scratch `minEnd[0..n)`. -/
def arrayCProg (p : (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) : Memory.Prog Unit := do
  let n := p.1.1; let cnt := p.1.2
  let outL := p.2.1; let outP := p.2.2.1; let cBase := p.2.2.2.1; let minEnd := p.2.2.2.2
  fillRange ((minEnd, n + 1), n)
  let _ ← iterate arrayCScatterStep (outL, outP, minEnd) cnt 0
  let _ ← iterate arrayCSweepStep (n, minEnd, cBase) n (0, n + 1)
  pure ()

private theorem arrayCScatterStep_realizes :
    Realizes .exact arrayCScatterStep (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let outL := p.1.1; let outP := p.1.2.1; let minEnd := p.1.2.2; let idx := p.2
        1 ≤ s.mem (outP + idx) ∧
        Fits w (outL + idx) ∧ Fits w (outP + idx) ∧ Fits w (idx + 1) ∧
        Fits w (s.mem (outL + idx) + 2 * s.mem (outP + idx)) ∧
        Fits w (minEnd + s.mem (outL + idx)))
      (fun _ _ => 0) := by
  unfold arrayCScatterStep
  realize []
  all_goals
    obtain ⟨hp1, h1, h2, h3, h4, h5⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4.of_le (by omega) | exact h5.of_le (by omega)

private theorem arrayCSweepStep_realizes :
    Realizes .exact arrayCSweepStep (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p _ =>
        let n := p.1.1; let minEnd := p.1.2.1; let cBase := p.1.2.2
        let step := p.2.1; let best := p.2.2
        step < n ∧ (best = n + 1 ∨ n - 1 - step < best) ∧
        Fits w (n + 1) ∧ Fits w (minEnd + n) ∧ Fits w (cBase + n))
      (fun _ _ => 0) := by
  unfold arrayCSweepStep
  realize []
  all_goals
    obtain ⟨hstep, hbest, hfn, hfm, hfc⟩ := h
    first
      | exact hfn.of_le (by omega)
      | exact hfm.of_le (by omega)
      | exact hfc.of_le (by omega)
      | (rcases hbest with h | h <;> omega)

private theorem arrayCProg_spec {n cnt outL outP cBase minEnd : ℕ} {s : Memory.State}
    (hd_Lm : Disj outL cnt minEnd n) (hd_Pm : Disj outP cnt minEnd n)
    (hd_mc : Disj minEnd n cBase n)
    (hrun : ∀ idx < cnt, 1 ≤ s.mem (outP + idx) ∧
      s.mem (outL + idx) + 2 * s.mem (outP + idx) ≤ n) :
    let prog := arrayCProg ((n, cnt), (outL, outP, cBase, minEnd))
    let s' := (Memory.spec 0).clientState s prog
    (∀ i < n,
      ((∃ idx < cnt, i < s.mem (outL + idx)) →
        ∃ idx₀ < cnt, i < s.mem (outL + idx₀) ∧
          s'.mem (cBase + i) = s.mem (outL + idx₀) + 2 * s.mem (outP + idx₀) - i ∧
          ∀ idx < cnt, i < s.mem (outL + idx) →
            s'.mem (cBase + i) ≤ s.mem (outL + idx) + 2 * s.mem (outP + idx) - i) ∧
      ((¬ ∃ idx < cnt, i < s.mem (outL + idx)) → s'.mem (cBase + i) = n + 1)) ∧
    (∀ addr, (addr < cBase ∨ cBase + n ≤ addr) → (addr < minEnd ∨ minEnd + n ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 4 * n + 4 * cnt := by
  set s1 := (Memory.spec 0).clientState s (fillRange ((minEnd, n + 1), n))
  have h1 := fillRange_spec minEnd (n + 1) n s; dsimp only at h1
  have hfr1 : s1.frontier = s.frontier := frontier_fillRange minEnd (n + 1) n s
  have hscat_inv := iterate_invariant_of arrayCScatterStep (outL, outP, minEnd)
    (I := fun rem idx t => idx + rem = cnt ∧
      (∀ j < n, t.mem (minEnd + j) ≤ n + 1 ∧
        (∀ r < idx, s.mem (outL + r) = j →
          t.mem (minEnd + j) ≤ s.mem (outL + r) + 2 * s.mem (outP + r)) ∧
        (t.mem (minEnd + j) < n + 1 →
          ∃ r < idx, s.mem (outL + r) = j ∧
            t.mem (minEnd + j) = s.mem (outL + r) + 2 * s.mem (outP + r))) ∧
      (∀ addr, (addr < minEnd ∨ minEnd + n ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem idx t ⟨hsum, hme, hpres, hfr⟩ => by
      have hL : t.mem (outL + idx) = s.mem (outL + idx) :=
        hpres _ (by rcases hd_Lm with h | h <;> omega)
      have hP : t.mem (outP + idx) = s.mem (outP + idx) :=
        hpres _ (by rcases hd_Pm with h | h <;> omega)
      have ⟨hp1, hle_n⟩ := hrun idx (by omega)
      set l := s.mem (outL + idx); set per := s.mem (outP + idx)
      have hl_lt : l < n := by omega
      unfold arrayCScatterStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hL,
        clientResult_bind_read, clientState_bind_read, hP,
        clientResult_bind_read, clientState_bind_read]
      by_cases hlt : l + 2 * per < t.mem (minEnd + l)
      · rw [ite_eq_left hlt, clientResult_bind_write, clientState_bind_write,
          clientResult_pure, clientState_pure]
        refine ⟨by omega, fun j hj => ?_, fun addr ha => ?_, hfr⟩
        · dsimp only
          by_cases hjl : j = l
          · subst hjl; rw [Function.update_self]
            refine ⟨by omega, fun r hr hrl => ?_, fun _ => ⟨idx, by omega, rfl, rfl⟩⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt' | rfl
            · have := (hme l hj).2.1 r hlt' hrl; omega
            · exact le_rfl
          · rw [Function.update_of_ne (by omega)]
            refine ⟨(hme j hj).1, fun r hr hrl => ?_, fun hlt' => ?_⟩
            · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt' | rfl
              · exact (hme j hj).2.1 r hlt' hrl
              · exact absurd hrl.symm hjl
            · obtain ⟨r, hr, hrl, heq⟩ := (hme j hj).2.2 hlt'
              exact ⟨r, by omega, hrl, heq⟩
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha
      · rw [ite_eq_right hlt, clientResult_pure, clientState_pure]
        refine ⟨by omega, fun j hj => ⟨(hme j hj).1, fun r hr hrl => ?_, fun hlt' => ?_⟩,
          hpres, hfr⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt' | rfl
          · exact (hme j hj).2.1 r hlt' hrl
          · dsimp only [l, per] at hlt; rw [← hrl]; omega
        · obtain ⟨r, hr, hrl, heq⟩ := (hme j hj).2.2 hlt'
          exact ⟨r, by omega, hrl, heq⟩)
    (n := cnt) (a := 0) (s := s1)
    ⟨Nat.zero_add _, fun j hj => ⟨by rw [h1.1 j hj], fun _ h => absurd h (Nat.not_lt_zero _),
      fun h => by rw [h1.1 j hj] at h; omega⟩, h1.2, hfr1⟩
  set s2 := (Memory.spec 0).clientState s1 (iterate arrayCScatterStep (outL, outP, minEnd) cnt 0)
  have hcnt_eq : (Memory.spec 0).clientResult s1
      (iterate arrayCScatterStep (outL, outP, minEnd) cnt 0) = cnt := by have := hscat_inv.1; omega
  rw [hcnt_eq] at hscat_inv
  have hs2_me := hscat_inv.2.1; have hs2_pres := hscat_inv.2.2.1; have hs2_fr := hscat_inv.2.2.2
  have hsw_inv := iterate_invariant_of arrayCSweepStep (n, minEnd, cBase)
    (I := fun rem (st : ℕ × ℕ) t => st.1 + rem = n ∧
      (∀ j < n, t.mem (minEnd + j) = s2.mem (minEnd + j)) ∧
      ((∃ idx < cnt, n ≤ st.1 + s.mem (outL + idx)) →
        ∃ idx₀ < cnt, n ≤ st.1 + s.mem (outL + idx₀) ∧
          st.2 = s.mem (outL + idx₀) + 2 * s.mem (outP + idx₀) ∧
          ∀ idx < cnt, n ≤ st.1 + s.mem (outL + idx) →
            st.2 ≤ s.mem (outL + idx) + 2 * s.mem (outP + idx)) ∧
      ((¬ ∃ idx < cnt, n ≤ st.1 + s.mem (outL + idx)) → st.2 = n + 1) ∧
      (∀ i, n - st.1 ≤ i → i < n →
        ((∃ idx < cnt, i < s.mem (outL + idx)) →
          ∃ idx₀ < cnt, i < s.mem (outL + idx₀) ∧
            t.mem (cBase + i) = s.mem (outL + idx₀) + 2 * s.mem (outP + idx₀) - i ∧
            ∀ idx < cnt, i < s.mem (outL + idx) →
              t.mem (cBase + i) ≤ s.mem (outL + idx) + 2 * s.mem (outP + idx) - i) ∧
        ((¬ ∃ idx < cnt, i < s.mem (outL + idx)) → t.mem (cBase + i) = n + 1)) ∧
      (∀ addr, (addr < cBase ∨ cBase + n ≤ addr) → t.mem addr = s2.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem st t ⟨hsum, hme_t, hbest_ex, hbest_no, hdone, hpres, hfr⟩ => by
      unfold arrayCSweepStep; dsimp only
      rw [clientResult_bind_write, clientState_bind_write,
        clientResult_bind_read, clientState_bind_read, clientResult_pure, clientState_pure]
      generalize hi_def : n - 1 - st.1 = i
      have hi_lt : i < n := by omega
      have hmi_upd : (Function.update t.mem (cBase + i)
          (if st.2 = n + 1 then n + 1 else st.2 - i)) (minEnd + i) = s2.mem (minEnd + i) := by
        rw [Function.update_of_ne (by rcases hd_mc with h | h <;> omega), hme_t i hi_lt]
      simp only [hmi_upd]
      have hc_spec :
          ((∃ idx < cnt, i < s.mem (outL + idx)) →
            ∃ idx₀ < cnt, i < s.mem (outL + idx₀) ∧
              (if st.2 = n + 1 then n + 1 else st.2 - i) =
                s.mem (outL + idx₀) + 2 * s.mem (outP + idx₀) - i ∧
              ∀ idx < cnt, i < s.mem (outL + idx) →
                (if st.2 = n + 1 then n + 1 else st.2 - i) ≤
                  s.mem (outL + idx) + 2 * s.mem (outP + idx) - i) ∧
          ((¬ ∃ idx < cnt, i < s.mem (outL + idx)) →
            (if st.2 = n + 1 then n + 1 else st.2 - i) = n + 1) := by
        constructor
        · intro ⟨idx, hidx, hlt⟩
          obtain ⟨idx₀, hidx₀, hge₀, hst2, hmin₀⟩ := hbest_ex ⟨idx, hidx, by omega⟩
          have ⟨_, hle_n⟩ := hrun idx₀ hidx₀
          rw [ite_eq_right (by omega : st.2 ≠ n + 1)]
          exact ⟨idx₀, hidx₀, by omega, by rw [hst2], fun r hr hrl => by
            have := hmin₀ r hr (by omega); omega⟩
        · intro hno
          have hno' : ¬ ∃ idx < cnt, n ≤ st.1 + s.mem (outL + idx) :=
            fun ⟨idx, hidx, hge⟩ => hno ⟨idx, hidx, by omega⟩
          rw [hbest_no hno', ite_eq_left rfl]
      have hstep_gt : ∀ a, n ≤ st.1 + 1 + a → a ≠ i → n ≤ st.1 + a := fun a ha hne => by
        clear hbest_ex hbest_no hdone hs2_me hpres hme_t hmi_upd hc_spec; omega
      have hstep_j : ∀ j, n - (st.1 + 1) ≤ j → j ≠ i → n - st.1 ≤ j := fun j hj hne => by
        clear hbest_ex hbest_no hdone hs2_me hpres hme_t hmi_upd hc_spec; omega
      refine ⟨by omega, fun j hj => by
          rw [Function.update_of_ne (by rcases hd_mc with h | h <;> omega)]
          exact hme_t j hj,
        ?_, ?_, fun j hj1 hj2 => ?_, fun addr ha => by
          rw [Function.update_of_ne (by omega)]; exact hpres addr ha, hfr⟩
      · intro ⟨idx, hidx, hge⟩
        by_cases hv_lt : s2.mem (minEnd + i) < st.2
        · rw [ite_eq_left hv_lt]
          have hst2_le : st.2 ≤ n + 1 := by
            by_cases hex : ∃ r < cnt, n ≤ st.1 + s.mem (outL + r)
            · obtain ⟨r₀, hr₀, _, hst2, _⟩ := hbest_ex hex
              have := (hrun r₀ hr₀).2; omega
            · rw [hbest_no hex]
          obtain ⟨r₀, hr₀, hr₀L, hr₀E⟩ := (hs2_me i hi_lt).2.2 (by omega)
          refine ⟨r₀, hr₀, by omega, hr₀E, fun r hr hrg => ?_⟩
          by_cases hrL : s.mem (outL + r) = i
          · exact (hs2_me i hi_lt).2.1 r hr hrL
          · obtain ⟨q₀, _, _, hqE, hqM⟩ := hbest_ex ⟨r, hr, hstep_gt _ hrg hrL⟩
            have := hqM r hr (hstep_gt _ hrg hrL); omega
        · rw [ite_eq_right hv_lt]
          have hex : ∃ r < cnt, n ≤ st.1 + s.mem (outL + r) := by
            by_contra hno
            have hst2_eq := hbest_no hno
            have hidxL : s.mem (outL + idx) = i := by
              by_contra hne; exact hno ⟨idx, hidx, hstep_gt _ hge hne⟩
            have hle1 := (hs2_me i hi_lt).2.1 idx hidx hidxL
            have hle2 := (hrun idx hidx).2; omega
          obtain ⟨r₀, hr₀, hr₀g, hr₀E, hr₀M⟩ := hbest_ex hex
          refine ⟨r₀, hr₀, by omega, hr₀E, fun r hr hrg => ?_⟩
          by_cases hrL : s.mem (outL + r) = i
          · have hle1 := (hs2_me i hi_lt).2.1 r hr hrL; omega
          · exact hr₀M r hr (hstep_gt _ hrg hrL)
      · intro hno
        have hno1 : ¬ ∃ r < cnt, n ≤ st.1 + s.mem (outL + r) :=
          fun ⟨r, hr, hrg⟩ => hno ⟨r, hr, by omega⟩
        have hv_eq : s2.mem (minEnd + i) = n + 1 := by
          have hle := (hs2_me i hi_lt).1
          by_contra hne
          obtain ⟨r, hr, hrL, _⟩ := (hs2_me i hi_lt).2.2 (by omega)
          exact hno ⟨r, hr, by omega⟩
        rw [hbest_no hno1, hv_eq]; simp
      · by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact hc_spec
        · rw [Function.update_of_ne (by omega)]; exact hdone j (hstep_j j hj1 hji) hj2)
    (n := n) (a := (0, n + 1)) (s := s2)
    ⟨Nat.zero_add _, fun _ _ => rfl, fun ⟨idx, hidx, hge⟩ => by
        have ⟨hp1, hle_n⟩ := hrun idx hidx; omega,
      fun _ => rfl, fun _ h1 h2 => by omega, fun _ _ => rfl, hs2_fr⟩
  have hsw_res : ((Memory.spec 0).clientResult s2
      (iterate arrayCSweepStep (n, minEnd, cBase) n (0, n + 1))).1 = n := by
    have := hsw_inv.1; omega
  rw [hsw_res] at hsw_inv
  have hmc_fill := memoryCost_fillRange_le minEnd (n + 1) n s
  have hmc_scat : ∀ t, memoryCost (iterate arrayCScatterStep (outL, outP, minEnd) cnt 0) t ≤
      4 * cnt := fun t => memoryCost_iterate_le_of arrayCScatterStep 4 (outL, outP, minEnd)
    (fun _ _ => by
      unfold arrayCScatterStep; dsimp only
      exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
          (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
          (by rw [memoryCost_pure]; omega)) cnt 0 t
  have hmc_sw : ∀ t, memoryCost (iterate arrayCSweepStep (n, minEnd, cBase) n (0, n + 1)) t ≤
      3 * n := fun t => memoryCost_iterate_le_of arrayCSweepStep 3 (n, minEnd, cBase)
    (fun _ _ => by
      unfold arrayCSweepStep; dsimp only
      exact memoryCost_write_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        by rw [memoryCost_pure]; omega) n (0, n + 1) t
  dsimp only
  unfold arrayCProg; dsimp only
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  refine ⟨fun i hi => hsw_inv.2.2.2.2.1 i (by omega) hi,
    fun addr ha1 ha2 => (hsw_inv.2.2.2.2.2.1 addr ha1).trans (hs2_pres addr ha2),
    hsw_inv.2.2.2.2.2.2, ?_⟩
  have htot := memoryCost_bind_le hmc_fill fun _ t1 =>
    memoryCost_bind_le (hmc_scat t1) fun _ t2 =>
    memoryCost_bind_le (hmc_sw t2) fun _ t3 => (memoryCost_pure () t3).le
  omega

private theorem arrayCProg_realizes :
    Realizes .exact arrayCProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let n := p.1.1; let cnt := p.1.2
        let outL := p.2.1; let outP := p.2.2.1; let cBase := p.2.2.2.1; let minEnd := p.2.2.2.2
        Disj outL cnt minEnd n ∧ Disj outP cnt minEnd n ∧ Disj minEnd n cBase n ∧
        (∀ idx < cnt, 1 ≤ s.mem (outP + idx) ∧ s.mem (outL + idx) + 2 * s.mem (outP + idx) ≤ n) ∧
        Fits w (outL + cnt) ∧ Fits w (outP + cnt) ∧ Fits w (cBase + n) ∧
        Fits w (minEnd + n) ∧ Fits w (cnt + 1) ∧ Fits w (n + 1))
      (fun _ _ => 0) := by
  unfold arrayCProg
  realize [fillRange_realizes, arrayCScatterStep_realizes, arrayCSweepStep_realizes]
  all_goals
    obtain ⟨hd_Lm, hd_Pm, hd_mc, hrun, hfL, hfP, hfC, hfM, hfcnt, hfn⟩ := h
    try first | exact hfM | exact hfn
  · set s1 := (Memory.spec 0).clientState s (fillRange ((d.2.2.2.2, d.1.1 + 1), d.1.1))
    have h1 := fillRange_spec d.2.2.2.2 (d.1.1 + 1) d.1.1 s; dsimp only at h1
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem idx t => idx + rem = d.1.2 ∧
        (∀ addr, (addr < d.2.2.2.2 ∨ d.2.2.2.2 + d.1.1 ≤ addr) → t.mem addr = s.mem addr))
      (fun rem idx t ⟨hsum, hpres⟩ => by
        have hL : t.mem (d.2.1 + idx) = s.mem (d.2.1 + idx) :=
          hpres _ (by rcases hd_Lm with h | h <;> omega)
        have hP : t.mem (d.2.2.1 + idx) = s.mem (d.2.2.1 + idx) :=
          hpres _ (by rcases hd_Pm with h | h <;> omega)
        have ⟨hp1, hle_n⟩ := hrun idx (by omega)
        dsimp only
        refine ⟨⟨by rw [hP]; exact hp1, hfL.of_le (by omega), hfP.of_le (by omega),
          hfcnt.of_le (by omega), hfn.of_le (by rw [hL, hP]; omega),
          hfM.of_le (by rw [hL]; omega)⟩, ?_⟩
        unfold arrayCScatterStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read, hL,
          clientResult_bind_read, clientState_bind_read, hP,
          clientResult_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
          refine ⟨by omega, fun addr ha => ?_⟩
          dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha
        · rw [clientResult_pure, clientState_pure]; exact ⟨by omega, hpres⟩)
      ⟨Nat.zero_add _, h1.2⟩
  · set s1 := (Memory.spec 0).clientState s (fillRange ((d.2.2.2.2, d.1.1 + 1), d.1.1))
    have h1 := fillRange_spec d.2.2.2.2 (d.1.1 + 1) d.1.1 s; dsimp only at h1
    have hsc := iterate_invariant_of arrayCScatterStep (d.2.1, d.2.2.1, d.2.2.2.2)
      (I := fun rem idx t => idx + rem = d.1.2 ∧
        (∀ j < d.1.1, t.mem (d.2.2.2.2 + j) = d.1.1 + 1 ∨ j < t.mem (d.2.2.2.2 + j)) ∧
        (∀ addr, (addr < d.2.2.2.2 ∨ d.2.2.2.2 + d.1.1 ≤ addr) → t.mem addr = s.mem addr))
      (fun rem idx t ⟨hsum, hgt, hpres⟩ => by
        have hL : t.mem (d.2.1 + idx) = s.mem (d.2.1 + idx) :=
          hpres _ (by rcases hd_Lm with h | h <;> omega)
        have hP : t.mem (d.2.2.1 + idx) = s.mem (d.2.2.1 + idx) :=
          hpres _ (by rcases hd_Pm with h | h <;> omega)
        have ⟨hp1, hle_n⟩ := hrun idx (by omega)
        unfold arrayCScatterStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read, hL,
          clientResult_bind_read, clientState_bind_read, hP,
          clientResult_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
          refine ⟨by omega, fun j hj => ?_, fun addr ha => ?_⟩
          · dsimp only; by_cases hjl : j = s.mem (d.2.1 + idx)
            · subst hjl; rw [Function.update_self]; right; omega
            · rw [Function.update_of_ne (by omega)]; exact hgt j hj
          · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha
        · rw [clientResult_pure, clientState_pure]; exact ⟨by omega, hgt, hpres⟩)
      (n := d.1.2) (a := 0) (s := s1)
      ⟨Nat.zero_add _, fun j hj => Or.inl (h1.1 j hj), h1.2⟩
    set s2 := (Memory.spec 0).clientState s1
      (iterate arrayCScatterStep (d.2.1, d.2.2.1, d.2.2.2.2) d.1.2 0)
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ) t => st.1 + rem = d.1.1 ∧
        (st.2 = d.1.1 + 1 ∨ d.1.1 - st.1 ≤ st.2) ∧
        (∀ j < d.1.1, t.mem (d.2.2.2.2 + j) = d.1.1 + 1 ∨ j < t.mem (d.2.2.2.2 + j)))
      (fun rem st t ⟨hsum, hbest, hgt⟩ => by
        dsimp only
        refine ⟨⟨by omega, hbest.imp id (fun h => by omega), hfn, hfM, hfC⟩, ?_⟩
        unfold arrayCSweepStep; dsimp only
        rw [clientResult_bind_write, clientState_bind_write,
          clientResult_bind_read, clientState_bind_read, clientResult_pure, clientState_pure]
        dsimp only
        have hupd : (Function.update t.mem (d.2.2.2.1 + (d.1.1 - 1 - st.1))
            (if st.2 = d.1.1 + 1 then d.1.1 + 1 else st.2 - (d.1.1 - 1 - st.1)))
            (d.2.2.2.2 + (d.1.1 - 1 - st.1)) = t.mem (d.2.2.2.2 + (d.1.1 - 1 - st.1)) :=
          Function.update_of_ne (by rcases hd_mc with h | h <;> omega) _ _
        simp only [hupd]
        refine ⟨by omega, ?_, fun j hj => by
          rw [Function.update_of_ne (by rcases hd_mc with h | h <;> omega)]
          exact hgt j hj⟩
        have hgi := hgt (d.1.1 - 1 - st.1) (by omega)
        split_ifs
        · rcases hgi with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        · rcases hbest with h | h
          · exact Or.inl h
          · exact Or.inr (by omega))
      ⟨Nat.zero_add _, Or.inl rfl, hsc.2.1⟩

private theorem validHistory_arrayCProg {w n cnt outL outP cBase minEnd : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hd_Lm : Disj outL cnt minEnd n) (hd_Pm : Disj outP cnt minEnd n)
    (hrun : ∀ idx < cnt, 1 ≤ s.mem (outP + idx) ∧
      s.mem (outL + idx) + 2 * s.mem (outP + idx) ≤ n)
    (hfL : outL + cnt ≤ s.frontier) (hfP : outP + cnt ≤ s.frontier)
    (hfC : cBase + n ≤ s.frontier) (hfM : minEnd + n ≤ s.frontier) (hfn : Fits w (n + 1)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (arrayCProg ((n, cnt), (outL, outP, cBase, minEnd)))) := by
  unfold arrayCProg; dsimp only
  have hv1 := validHistory_fillRange (base := minEnd) (val := n + 1) (len := n) hwf hfM hfn
  refine validHistory_bind_step hv1 ?_
  rw [clientState_width]
  have hwf1 : Memory.WellFormed w
      ((Memory.spec 0).clientState s (fillRange ((minEnd, n + 1), n))) :=
    (clientState_width (w := w) ..) ▸ wellFormed_clientState hwf hv1
  set s1 := (Memory.spec 0).clientState s (fillRange ((minEnd, n + 1), n))
  have h1 := fillRange_spec minEnd (n + 1) n s; dsimp only at h1
  have hfr1 : s1.frontier = s.frontier := frontier_fillRange minEnd (n + 1) n s
  have hv2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1
        (iterate arrayCScatterStep (outL, outP, minEnd) cnt 0)) := by
    have haux : ∀ rem idx t, idx + rem = cnt → Memory.WellFormed w t → t.frontier = s.frontier →
        (∀ addr, (addr < minEnd ∨ minEnd + n ≤ addr) → t.mem addr = s.mem addr) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (iterate arrayCScatterStep (outL, outP, minEnd) rem idx)) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro idx t hsum hwft hfrt hpres
        have hL : t.mem (outL + idx) = s.mem (outL + idx) :=
          hpres _ (by rcases hd_Lm with h | h <;> omega)
        have hP : t.mem (outP + idx) = s.mem (outP + idx) :=
          hpres _ (by rcases hd_Pm with h | h <;> omega)
        have ⟨hp1, hle_n⟩ := hrun idx (by omega)
        have hvs : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (arrayCScatterStep ((outL, outP, minEnd), idx))) := by
          unfold arrayCScatterStep; dsimp only
          refine validHistory_read_bind (by omega) ?_; rw [hL]
          refine validHistory_read_bind (by omega) ?_; rw [hP]
          refine validHistory_read_bind (by omega) ?_
          exact validHistory_ite
            (fun _ => validHistory_write_bind (by omega) (hfn.of_le (by omega))
              (validHistory_pure _ _ _))
            (fun _ => validHistory_pure _ _ _)
        refine validHistory_bind_step hvs ?_
        rw [clientResult_width, clientState_width]
        have hwft' : Memory.WellFormed w
            ((Memory.spec 0).clientState t (arrayCScatterStep ((outL, outP, minEnd), idx))) :=
          (clientState_width (w := w) ..) ▸ wellFormed_clientState hwft hvs
        unfold arrayCScatterStep at hwft' ⊢; dsimp only at hwft' ⊢
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
        rw [clientState_bind_read, clientState_bind_read, clientState_bind_read] at hwft' ⊢
        rw [hL, hP] at hwft' ⊢
        split_ifs at hwft' ⊢
        · rw [clientResult_bind_write, clientResult_pure]
          rw [clientState_bind_write, clientState_pure] at hwft' ⊢
          exact ih (idx + 1) _ (by omega) hwft' hfrt fun addr ha => by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha
        · rw [clientResult_pure]; rw [clientState_pure] at hwft' ⊢
          exact ih (idx + 1) _ (by omega) hwft' hfrt hpres
    exact haux cnt 0 s1 (Nat.zero_add _) hwf1 hfr1 h1.2
  refine validHistory_bind_step hv2 ?_
  rw [clientState_width]
  have hwf2 : Memory.WellFormed w
      ((Memory.spec 0).clientState s1 (iterate arrayCScatterStep (outL, outP, minEnd) cnt 0)) :=
    (clientState_width (w := w) ..) ▸ wellFormed_clientState hwf1 hv2
  set s2 := (Memory.spec 0).clientState s1 (iterate arrayCScatterStep (outL, outP, minEnd) cnt 0)
  have hfr2 : s2.frontier = s.frontier := iterate_invariant_of arrayCScatterStep
    (outL, outP, minEnd) (I := fun _ _ t => t.frontier = s.frontier)
    (fun _ _ t hfr => by
      unfold arrayCScatterStep; dsimp only
      rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
      split_ifs
      · rw [clientState_bind_write, clientState_pure]; exact hfr
      · rw [clientState_pure]; exact hfr) (n := cnt) (a := 0) (s := s1) hfr1
  have hv3 : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2
        (iterate arrayCSweepStep (n, minEnd, cBase) n (0, n + 1))) := by
    have haux : ∀ rem (st : ℕ × ℕ) t, st.1 + rem = n → st.2 ≤ n + 1 →
        Memory.WellFormed w t → t.frontier = s.frontier →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (iterate arrayCSweepStep (n, minEnd, cBase) rem st)) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro st t hsum hst2 hwft hfrt
        have hvs : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (arrayCSweepStep ((n, minEnd, cBase), st))) := by
          unfold arrayCSweepStep; dsimp only
          exact validHistory_write_bind (by omega) (hfn.of_le (by split_ifs <;> omega))
            (validHistory_read_bind (by dsimp only; omega) (validHistory_pure _ _ _))
        refine validHistory_bind_step hvs ?_
        rw [clientResult_width, clientState_width]
        have hwft' : Memory.WellFormed w
            ((Memory.spec 0).clientState t (arrayCSweepStep ((n, minEnd, cBase), st))) :=
          (clientState_width (w := w) ..) ▸ wellFormed_clientState hwft hvs
        unfold arrayCSweepStep at hwft' ⊢; dsimp only at hwft' ⊢
        rw [clientResult_bind_write, clientResult_bind_read, clientResult_pure]
        rw [clientState_bind_write, clientState_bind_read, clientState_pure] at hwft' ⊢
        exact ih _ _ (by omega) (by split_ifs <;> omega) hwft' hfrt
    exact haux n (0, n + 1) s2 (Nat.zero_add _) le_rfl hwf2 hfr2
  exact validHistory_bind_step hv3 (validHistory_pure _ _ _)

/-! ## Stage 3: Array `S` (`arraySProg`) -/

/-- Sorts runs `(outL, outR, outP)[0..cnt)` by period `outP` and paints `S[0..n)` via
`dsuPaintProg`, using scratch `subWs[0..4*n + dsuPaintWsSize n)`. -/
def arraySProg (p : (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) : Memory.Prog Unit := do
  let n := p.1.1; let cnt := p.1.2
  let outL := p.2.1; let outR := p.2.2.1; let outP := p.2.2.2.1
  let sBase := p.2.2.2.2.1; let subWs := p.2.2.2.2.2
  let idBase := subWs
  let ordBase := subWs + 2 * n
  let cntBase := subWs + 4 * n
  initIdRangeProg (idBase, cnt)
  countingSortOffsetProg ⟨cnt, n + 1, outP, cnt, 0, idBase, cntBase, ordBase⟩
  dsuPaintProg ⟨n, cnt, outL, outR, outP, ordBase, sBase, cntBase⟩

private theorem arrayS_csort_setup {n cnt outL outR outP subWs : ℕ} {s : Memory.State}
    (hcnt : cnt ≤ 2 * n)
    (hd_Pw : Disj outP cnt subWs (4 * n + dsuPaintWsSize n))
    (hrun : ∀ idx < cnt, 1 ≤ s.mem (outP + idx) ∧
      s.mem (outL + idx) + 2 * s.mem (outP + idx) ≤ s.mem (outR + idx) + 1 ∧
      s.mem (outR + idx) < n) :
    let s1 := (Memory.spec 0).clientState s (initIdRangeProg (subWs, cnt))
    let cs : CSortArgs := ⟨cnt, n + 1, outP, cnt, 0, subWs, subWs + 4 * n, subWs + 2 * n⟩
    (∀ i < cnt, csortKey cs s1.mem i = s.mem (outP + i)) ∧ CSortValid cs s1.mem := by
  have hdsu_ws : dsuPaintWsSize n = 8 * n + 16 := rfl
  set s1 := (Memory.spec 0).clientState s (initIdRangeProg (subWs, cnt))
  have h1 := initIdRangeProg_spec subWs cnt s; dsimp only at h1
  let cs : CSortArgs := ⟨cnt, n + 1, outP, cnt, 0, subWs, subWs + 4 * n, subWs + 2 * n⟩
  have hkey_eq : ∀ i < cnt, csortKey cs s1.mem i = s.mem (outP + i) := fun i hi => by
    have hlt : s1.mem (cs.inBase + i) + cs.off < cs.keyLen := by
      dsimp only [cs]; rw [h1.1 i hi, Nat.add_zero]; exact hi
    rw [csortKey_of_lt hlt]; dsimp only [cs]; rw [h1.1 i hi, Nat.add_zero]
    exact h1.2.1 _ (by rcases hd_Pw with h | h <;> omega)
  refine ⟨hkey_eq,
    ⟨by dsimp [cs]; rcases hd_Pw with h | h <;> omega,
     by dsimp [cs]; rcases hd_Pw with h | h <;> omega,
     Or.inl (by dsimp [cs]; omega), Or.inl (by dsimp [cs]; omega),
     Or.inr (by dsimp [cs]; omega),
     fun i hi => by dsimp only [cs] at hi ⊢; rw [hkey_eq i hi]; have := hrun i hi; omega⟩⟩

private theorem arrayS_dsu_setup {n cnt outL outR outP sBase subWs : ℕ} {s : Memory.State}
    (hn : 1 ≤ n) (hcnt : cnt ≤ 2 * n)
    (hd_Ls : Disj outL cnt sBase n) (hd_Lw : Disj outL cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_Rs : Disj outR cnt sBase n) (hd_Rw : Disj outR cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_Ps : Disj outP cnt sBase n) (hd_Pw : Disj outP cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_sw : Disj sBase n subWs (4 * n + dsuPaintWsSize n))
    (hrun : ∀ idx < cnt, 1 ≤ s.mem (outP + idx) ∧
      s.mem (outL + idx) + 2 * s.mem (outP + idx) ≤ s.mem (outR + idx) + 1 ∧
      s.mem (outR + idx) < n) :
    let s1 := (Memory.spec 0).clientState s (initIdRangeProg (subWs, cnt))
    let cs : CSortArgs := ⟨cnt, n + 1, outP, cnt, 0, subWs, subWs + 4 * n, subWs + 2 * n⟩
    let s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs)
    (∀ addr, (addr < subWs ∨ subWs + (4 * n + dsuPaintWsSize n) ≤ addr) →
      s2.mem addr = s.mem addr) ∧
    (∀ j < cnt, ∃ i < cnt, position (csortKey cs s1.mem) cnt i = j ∧
      s2.mem (subWs + 2 * n + j) = i) ∧
    DSUPaintValid ⟨n, cnt, outL, outR, outP, subWs + 2 * n, sBase, subWs + 4 * n⟩ s2.mem := by
  have hdsu_ws : dsuPaintWsSize n = 8 * n + 16 := rfl
  set s1 := (Memory.spec 0).clientState s (initIdRangeProg (subWs, cnt))
  have h1 := initIdRangeProg_spec subWs cnt s; dsimp only at h1
  let cs : CSortArgs := ⟨cnt, n + 1, outP, cnt, 0, subWs, subWs + 4 * n, subWs + 2 * n⟩
  have ⟨hkey_eq, hcs_v⟩ := arrayS_csort_setup hcnt hd_Pw hrun
  have h2 := countingSortOffsetProg_spec hcs_v; dsimp only at h2
  set s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs)
  have hs2_pres : ∀ addr, (addr < subWs ∨ subWs + (4 * n + dsuPaintWsSize n) ≤ addr) →
      s2.mem addr = s.mem addr := fun addr ha =>
    (h2.2.1 addr (by omega)
      (by omega)).trans (h1.2.1 addr (by omega))
  have hpos_bij := position_bijective (csortKey cs s1.mem) cnt
  have hord_bij : ∀ j < cnt, ∃ i < cnt, position (csortKey cs s1.mem) cnt i = j ∧
      s2.mem (subWs + 2 * n + j) = i := fun j hj => by
    obtain ⟨⟨i, hi⟩, hpi⟩ := hpos_bij.2 ⟨j, hj⟩
    have hpi_val : position (csortKey cs s1.mem) cnt i = j := congrArg Fin.val hpi
    refine ⟨i, hi, hpi_val, ?_⟩
    have := h2.1 i hi
    rw [hpi_val, h1.1 i hi] at this; exact this
  refine ⟨hs2_pres, hord_bij,
    ⟨hn, hd_Ls, by dsimp only; rcases hd_Lw with h | h <;> omega,
     hd_Rs, by dsimp only; rcases hd_Rw with h | h <;> omega,
     hd_Ps, by dsimp only; rcases hd_Pw with h | h <;> omega,
     by dsimp only; rcases hd_sw with h | h <;> omega,
     Or.inl (by dsimp only; omega),
     by dsimp only; rcases hd_sw with h | h <;> omega,
     fun j hj => by
       dsimp only at hj ⊢; obtain ⟨i, hi, _, heq⟩ := hord_bij j hj; exact heq ▸ hi,
     fun j₁ j₂ h12 hj2 => by
       dsimp only at hj2 ⊢
       obtain ⟨i₁, hi₁, hp₁, heq₁⟩ := hord_bij j₁ (by omega)
       obtain ⟨i₂, hi₂, hp₂, heq₂⟩ := hord_bij j₂ hj2
       rw [heq₁, heq₂, hs2_pres _ (by rcases hd_Pw with h | h <;> omega),
         hs2_pres _ (by rcases hd_Pw with h | h <;> omega)]
       by_contra hgt
       have hk : csortKey cs s1.mem i₂ < csortKey cs s1.mem i₁ := by
         rw [hkey_eq i₁ hi₁, hkey_eq i₂ hi₂]; omega
       have := position_lt_key (csortKey cs s1.mem) hi₂ hk; omega,
     fun idx hidx => by
       dsimp only at hidx ⊢
       rw [hs2_pres _ (by rcases hd_Pw with h | h <;> omega),
         hs2_pres _ (by rcases hd_Lw with h | h <;> omega),
         hs2_pres _ (by rcases hd_Rw with h | h <;> omega)]
       exact hrun idx hidx⟩⟩

private theorem arraySProg_spec {n cnt outL outR outP sBase subWs : ℕ} {s : Memory.State}
    (hn : 1 ≤ n) (hcnt : cnt ≤ 2 * n)
    (hd_Ls : Disj outL cnt sBase n) (hd_Lw : Disj outL cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_Rs : Disj outR cnt sBase n) (hd_Rw : Disj outR cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_Ps : Disj outP cnt sBase n) (hd_Pw : Disj outP cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_sw : Disj sBase n subWs (4 * n + dsuPaintWsSize n))
    (hrun : ∀ idx < cnt, 1 ≤ s.mem (outP + idx) ∧
      s.mem (outL + idx) + 2 * s.mem (outP + idx) ≤ s.mem (outR + idx) + 1 ∧
      s.mem (outR + idx) < n) :
    let prog := arraySProg ((n, cnt), (outL, outR, outP, sBase, subWs))
    let s' := (Memory.spec 0).clientState s prog
    (∀ i < n,
      ((∃ idx < cnt, s.mem (outL + idx) ≤ i ∧
          i + 2 * s.mem (outP + idx) ≤ s.mem (outR + idx) + 1) →
        ∃ idx₀ < cnt, s.mem (outL + idx₀) ≤ i ∧
          i + 2 * s.mem (outP + idx₀) ≤ s.mem (outR + idx₀) + 1 ∧
          s'.mem (sBase + i) = 2 * s.mem (outP + idx₀) ∧
          ∀ idx < cnt, s.mem (outL + idx) ≤ i →
            i + 2 * s.mem (outP + idx) ≤ s.mem (outR + idx) + 1 →
            s'.mem (sBase + i) ≤ 2 * s.mem (outP + idx)) ∧
      ((¬ ∃ idx < cnt, s.mem (outL + idx) ≤ i ∧
          i + 2 * s.mem (outP + idx) ≤ s.mem (outR + idx) + 1) →
        s'.mem (sBase + i) = n + 1)) ∧
    (∀ addr, (addr < sBase ∨ sBase + n ≤ addr) →
      (addr < subWs ∨ subWs + (4 * n + dsuPaintWsSize n) ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 133 * n + 25 * cnt + 63 := by
  have hdsu_ws : dsuPaintWsSize n = 8 * n + 16 := rfl
  set idBase := subWs; set ordBase := subWs + 2 * n; set cntBase := subWs + 4 * n
  set s1 := (Memory.spec 0).clientState s (initIdRangeProg (idBase, cnt))
  have h1 := initIdRangeProg_spec idBase cnt s; dsimp only at h1
  let cs : CSortArgs := ⟨cnt, n + 1, outP, cnt, 0, idBase, cntBase, ordBase⟩
  have ⟨hkey_eq, hcs_v⟩ := arrayS_csort_setup hcnt hd_Pw hrun
  have h2 := countingSortOffsetProg_spec hcs_v; dsimp only at h2
  set s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs)
  have ⟨hs2_pres, hord_bij, hda_v⟩ :=
    arrayS_dsu_setup hn hcnt hd_Ls hd_Lw hd_Rs hd_Rw hd_Ps hd_Pw hd_sw hrun
  have hord_lt : ∀ j < cnt, s2.mem (ordBase + j) < cnt := fun j hj => by
    obtain ⟨i, hi, _, heq⟩ := hord_bij j hj; exact heq ▸ hi
  have hord_surj : ∀ idx < cnt, ∃ j < cnt, s2.mem (ordBase + j) = idx := fun idx hidx => by
    refine ⟨position (csortKey cs s1.mem) cnt idx, position_lt _ hidx, ?_⟩
    have := h2.1 idx hidx
    rw [h1.1 idx hidx] at this; exact this
  let da : DSUPaintArgs := ⟨n, cnt, outL, outR, outP, ordBase, sBase, cntBase⟩
  have h3 := dsuPaintProg_spec (a := da) hda_v; dsimp only [da] at h3
  have hs2_L : ∀ idx < cnt, s2.mem (outL + idx) = s.mem (outL + idx) := fun idx hidx =>
    hs2_pres _ (by rcases hd_Lw with h | h <;> omega)
  have hs2_R : ∀ idx < cnt, s2.mem (outR + idx) = s.mem (outR + idx) := fun idx hidx =>
    hs2_pres _ (by rcases hd_Rw with h | h <;> omega)
  have hs2_P : ∀ idx < cnt, s2.mem (outP + idx) = s.mem (outP + idx) := fun idx hidx =>
    hs2_pres _ (by rcases hd_Pw with h | h <;> omega)
  dsimp only
  unfold arraySProg; dsimp only
  rw [clientState_bind, clientState_bind, memoryCost_bind', memoryCost_bind']
  refine ⟨fun i hi => ?_,
    fun addr ha1 ha2 => (h3.2.1 addr ha1 (by omega)).trans (hs2_pres addr ha2),
    h3.2.2.1.trans (h2.2.2.trans h1.2.2.1), ?_⟩
  · constructor
    · intro ⟨idx, hidx, hL, hR⟩
      obtain ⟨j, hj, hj_eq⟩ := hord_surj idx hidx
      obtain ⟨j₀, hj₀, hL₀, hR₀, hS₀, hmin₀⟩ := (h3.1 i hi).1 ⟨j, hj, by
        rw [hj_eq, hs2_L idx hidx, hs2_P idx hidx, hs2_R idx hidx]; exact ⟨hL, hR⟩⟩
      set idx₀ := s2.mem (ordBase + j₀)
      have hidx₀ : idx₀ < cnt := hord_lt j₀ hj₀
      rw [hs2_L idx₀ hidx₀] at hL₀
      rw [hs2_P idx₀ hidx₀, hs2_R idx₀ hidx₀] at hR₀
      rw [hs2_P idx₀ hidx₀] at hS₀
      refine ⟨idx₀, hidx₀, hL₀, hR₀, hS₀, fun r hr hrL hrR => ?_⟩
      obtain ⟨jr, hjr, hjr_eq⟩ := hord_surj r hr
      have hmr := hmin₀ jr hjr (by rw [hjr_eq, hs2_L r hr]; exact hrL)
        (by rw [hjr_eq, hs2_P r hr, hs2_R r hr]; exact hrR)
      rwa [hjr_eq, hs2_P r hr] at hmr
    · intro hno
      apply (h3.1 i hi).2
      rintro ⟨j, hj, hL, hR⟩
      set idx := s2.mem (ordBase + j)
      have hidx : idx < cnt := hord_lt j hj
      rw [hs2_L idx hidx] at hL
      rw [hs2_P idx hidx, hs2_R idx hidx] at hR
      exact hno ⟨idx, hidx, hL, hR⟩
  · have hc1 := h1.2.2.2
    have hc2 := memoryCost_countingSortOffsetProg_le cs s1
    have hc3 := h3.2.2.2
    dsimp only [cs, da, idBase, ordBase, cntBase, s1, s2] at hc1 hc2 hc3 ⊢
    omega

private theorem arraySProg_realizes :
    Realizes .exact arraySProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let n := p.1.1; let cnt := p.1.2
        let outL := p.2.1; let outR := p.2.2.1; let outP := p.2.2.2.1
        let sBase := p.2.2.2.2.1; let subWs := p.2.2.2.2.2
        1 ≤ n ∧ cnt ≤ 2 * n ∧
        Disj outL cnt sBase n ∧ Disj outL cnt subWs (4 * n + dsuPaintWsSize n) ∧
        Disj outR cnt sBase n ∧ Disj outR cnt subWs (4 * n + dsuPaintWsSize n) ∧
        Disj outP cnt sBase n ∧ Disj outP cnt subWs (4 * n + dsuPaintWsSize n) ∧
        Disj sBase n subWs (4 * n + dsuPaintWsSize n) ∧
        (∀ idx < cnt, 1 ≤ s.mem (outP + idx) ∧
          s.mem (outL + idx) + 2 * s.mem (outP + idx) ≤ s.mem (outR + idx) + 1 ∧
          s.mem (outR + idx) < n) ∧
        Fits w (outL + cnt) ∧ Fits w (outR + cnt) ∧ Fits w (outP + cnt) ∧
        Fits w (sBase + n) ∧ Fits w (subWs + (4 * n + dsuPaintWsSize n)) ∧
        Fits w (2 * n + 4))
      (fun p _ => 37 * p.1.1 + 7 * p.1.2 + 20) := by
  unfold arraySProg
  realize [initIdRangeProg_realizes, countingSortOffsetProg_realizes, dsuPaintProg_realizes]
  all_goals
    obtain ⟨hn, hcnt, hd_Ls, hd_Lw, hd_Rs, hd_Rw, hd_Ps, hd_Pw, hd_sw, hrun,
      hfL, hfR, hfP, hfS, hfw, hf2n⟩ := h
    have hdsu_ws : dsuPaintWsSize d.1.1 = 8 * d.1.1 + 16 := rfl
    try first
      | exact hfw.of_le (by omega)
      | exact hfL.of_le (by omega)
      | exact hfR.of_le (by omega)
      | exact hfP.of_le (by omega)
      | exact hfS.of_le (by omega)
      | omega
  · exact (arrayS_csort_setup hcnt hd_Pw hrun).2
  · intro i hi
    have h1 := initIdRangeProg_spec d.2.2.2.2.2 d.1.2 s; dsimp only at h1
    rw [h1.1 i hi]
    exact ⟨hf2n.of_le (by omega), hfP.of_le (by omega)⟩
  · exact (arrayS_dsu_setup hn hcnt hd_Ls hd_Lw hd_Rs hd_Rw hd_Ps hd_Pw hd_sw hrun).2.2

private theorem validHistory_arraySProg {w n cnt outL outR outP sBase subWs : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hn : 1 ≤ n) (hcnt : cnt ≤ 2 * n)
    (hd_Ls : Disj outL cnt sBase n) (hd_Lw : Disj outL cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_Rs : Disj outR cnt sBase n) (hd_Rw : Disj outR cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_Ps : Disj outP cnt sBase n) (hd_Pw : Disj outP cnt subWs (4 * n + dsuPaintWsSize n))
    (hd_sw : Disj sBase n subWs (4 * n + dsuPaintWsSize n))
    (hrun : ∀ idx < cnt, 1 ≤ s.mem (outP + idx) ∧
      s.mem (outL + idx) + 2 * s.mem (outP + idx) ≤ s.mem (outR + idx) + 1 ∧
      s.mem (outR + idx) < n)
    (hfL : outL + cnt ≤ s.frontier) (hfR : outR + cnt ≤ s.frontier)
    (hfP : outP + cnt ≤ s.frontier) (hfS : sBase + n ≤ s.frontier)
    (hfw : subWs + (4 * n + dsuPaintWsSize n) ≤ s.frontier) (hf2n : Fits w (2 * n + 4)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (arraySProg ((n, cnt), (outL, outR, outP, sBase, subWs)))) := by
  have hdsu_ws : dsuPaintWsSize n = 8 * n + 16 := rfl
  unfold arraySProg; dsimp only
  have hv1 := validHistory_initIdRangeProg (base := subWs) (len := cnt) hwf (by omega)
  refine validHistory_bind_step hv1 ?_
  rw [clientState_width]
  have hwf1 : Memory.WellFormed w ((Memory.spec 0).clientState s (initIdRangeProg (subWs, cnt))) :=
    (clientState_width (w := w) ..) ▸ wellFormed_clientState hwf hv1
  set s1 := (Memory.spec 0).clientState s (initIdRangeProg (subWs, cnt))
  have h1 := initIdRangeProg_spec subWs cnt s; dsimp only at h1
  let cs : CSortArgs := ⟨cnt, n + 1, outP, cnt, 0, subWs, subWs + 4 * n, subWs + 2 * n⟩
  have ⟨hkey_eq, hcs_v⟩ := arrayS_csort_setup hcnt hd_Pw hrun
  have hv2 := validHistory_countingSortOffsetProg (a := cs) hwf1 hcs_v
    (by dsimp [cs]; rw [h1.2.2.1]; omega) (by dsimp [cs]; rw [h1.2.2.1]; omega)
    (by dsimp [cs]; rw [h1.2.2.1]; omega) (by dsimp [cs]; rw [h1.2.2.1]; omega)
  refine validHistory_bind_step hv2 ?_
  rw [clientState_width]
  have hwf2 : Memory.WellFormed w ((Memory.spec 0).clientState s1 (countingSortOffsetProg cs)) :=
    (clientState_width (w := w) ..) ▸ wellFormed_clientState hwf1 hv2
  set s2 := (Memory.spec 0).clientState s1 (countingSortOffsetProg cs)
  have h2 := countingSortOffsetProg_spec hcs_v; dsimp only at h2
  have hfr2 : s2.frontier = s.frontier := h2.2.2.trans h1.2.2.1
  have hda_v := (arrayS_dsu_setup hn hcnt hd_Ls hd_Lw hd_Rs hd_Rw hd_Ps hd_Pw hd_sw hrun).2.2
  exact validHistory_dsuPaintProg hwf2 hda_v (by dsimp; rw [hfr2]; omega)
    (by dsimp; rw [hfr2]; omega) (by dsimp; rw [hfr2]; omega) (by dsimp; rw [hfr2]; omega)
    (by dsimp; rw [hfr2]; omega) (by dsimp only; rw [hfr2]; omega) hf2n

/-! ## Stage 4: Combining `C` and `S` into `L_x` (`arrayLCombineProg`) -/

private def arrayLCombineStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let n := p.1.1.1; let cBase := p.1.1.2; let sBase := p.1.2.1; let lBase := p.1.2.2; let i := p.2
  let cv ← Memory.read (cBase + i)
  let sv ← Memory.read (sBase + i)
  let mv := if cv < sv then cv else sv
  let lv := if mv = n + 1 then n - i else mv - 1
  Memory.write (lBase + i) lv
  pure (i + 1)

/-- Combines `C[0..n)` and `S[0..n)` into `L_x[0..n)`. -/
def arrayLCombineProg (p : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let _ ← iterate arrayLCombineStep p p.1.1 0
  pure ()

private theorem arrayLCombineStep_realizes :
    Realizes .exact arrayLCombineStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let n := p.1.1.1; let cBase := p.1.1.2; let sBase := p.1.2.1; let lBase := p.1.2.2
        let i := p.2
        i < n ∧ 1 ≤ s.mem (cBase + i) ∧ 1 ≤ s.mem (sBase + i) ∧
        Fits w (n + 1) ∧ Fits w (cBase + n) ∧ Fits w (sBase + n) ∧ Fits w (lBase + n))
      (fun _ _ => 0) := by
  unfold arrayLCombineStep
  realize []
  all_goals
    obtain ⟨hi, hc, hs, hfn, hfC, hfS, hfL⟩ := h
    first
      | exact hfn.of_le (by omega)
      | exact hfC.of_le (by omega)
      | exact hfS.of_le (by omega)
      | exact hfL.of_le (by omega)
      | omega

private theorem arrayLCombineProg_spec {n cBase sBase lBase : ℕ} {s : Memory.State}
    (hd_cl : Disj cBase n lBase n) (hd_sl : Disj sBase n lBase n) :
    let prog := arrayLCombineProg ((n, cBase), (sBase, lBase))
    let s' := (Memory.spec 0).clientState s prog
    (∀ i < n, s'.mem (lBase + i) =
      let mv := min (s.mem (cBase + i)) (s.mem (sBase + i))
      if mv = n + 1 then n - i else mv - 1) ∧
    (∀ addr, (addr < lBase ∨ lBase + n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 3 * n := by
  have hinv := iterate_invariant_of arrayLCombineStep ((n, cBase), (sBase, lBase))
    (I := fun rem i t => i + rem = n ∧
      (∀ j < i, t.mem (lBase + j) =
        let mv := min (s.mem (cBase + j)) (s.mem (sBase + j))
        if mv = n + 1 then n - j else mv - 1) ∧
      (∀ addr, (addr < lBase ∨ lBase + n ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem i t ⟨hsum, hdone, hpres, hfr⟩ => by
      have hC : t.mem (cBase + i) = s.mem (cBase + i) :=
        hpres _ (by rcases hd_cl with h | h <;> omega)
      have hS : t.mem (sBase + i) = s.mem (sBase + i) :=
        hpres _ (by rcases hd_sl with h | h <;> omega)
      unfold arrayLCombineStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hC,
        clientResult_bind_read, clientState_bind_read, hS,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      refine ⟨by omega, fun j hj => ?_, fun addr ha => ?_, hfr⟩
      · dsimp only; by_cases hji : j = i
        · subst hji; rw [Function.update_self]; simp only [min_def]; split_ifs <;> omega
        · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega)
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha)
    (n := n) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hmc := memoryCost_iterate_le_of arrayLCombineStep 3 ((n, cBase), (sBase, lBase))
    (fun _ _ => by
      unfold arrayLCombineStep; dsimp only
      exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le) n 0 s
  have hres : (Memory.spec 0).clientResult s
      (iterate arrayLCombineStep ((n, cBase), (sBase, lBase)) n 0) = n := by
    have := hinv.1; omega
  rw [hres] at hinv
  dsimp only
  unfold arrayLCombineProg; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2, by omega⟩

private theorem arrayLCombineProg_realizes :
    Realizes .exact arrayLCombineProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w p s =>
        let n := p.1.1; let cBase := p.1.2; let sBase := p.2.1; let lBase := p.2.2
        Disj cBase n lBase n ∧ Disj sBase n lBase n ∧
        (∀ i < n, 1 ≤ s.mem (cBase + i) ∧ 1 ≤ s.mem (sBase + i)) ∧
        Fits w (n + 1) ∧ Fits w (cBase + n) ∧ Fits w (sBase + n) ∧ Fits w (lBase + n))
      (fun _ _ => 0) := by
  unfold arrayLCombineProg
  realize [arrayLCombineStep_realizes]
  obtain ⟨hd_cl, hd_sl, hpos, hfn, hfC, hfS, hfL⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem i t => i + rem = d.1.1 ∧
      (∀ addr, (addr < d.2.2 ∨ d.2.2 + d.1.1 ≤ addr) → t.mem addr = s.mem addr))
    (fun rem i t ⟨hsum, hpres⟩ => by
      have hC : t.mem (d.1.2 + i) = s.mem (d.1.2 + i) :=
        hpres _ (by rcases hd_cl with h | h <;> omega)
      have hS : t.mem (d.2.1 + i) = s.mem (d.2.1 + i) :=
        hpres _ (by rcases hd_sl with h | h <;> omega)
      have ⟨h1, h2⟩ := hpos i (by omega)
      dsimp only
      refine ⟨⟨by omega, by omega, by omega, hfn, hfC, hfS, hfL⟩, ?_⟩
      unfold arrayLCombineStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      refine ⟨by omega, fun addr ha => ?_⟩
      dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr ha)
    ⟨Nat.zero_add _, fun _ _ => rfl⟩

private theorem validHistory_arrayLCombineProg {w n cBase sBase lBase : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfC : cBase + n ≤ s.frontier) (hfS : sBase + n ≤ s.frontier) (hfL : lBase + n ≤ s.frontier)
    (hfn : Fits w (n + 1)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (arrayLCombineProg ((n, cBase), (sBase, lBase)))) := by
  have haux : ∀ rem i t, i + rem = n → Memory.WellFormed w t → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate arrayLCombineStep ((n, cBase), (sBase, lBase)) rem i)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro i t hsum hwft hfrt
      have hvs : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (arrayLCombineStep (((n, cBase), (sBase, lBase)), i))) := by
        unfold arrayLCombineStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_write_bind (by omega) ?_ (validHistory_pure _ _ _)
        split_ifs <;>
          first
            | exact hfn.of_le (by omega)
            | exact (hwft.mem_fits _).of_le (Nat.sub_le _ _)
      refine validHistory_bind_step hvs ?_
      rw [clientResult_width, clientState_width]
      have hwft' : Memory.WellFormed w ((Memory.spec 0).clientState t
          (arrayLCombineStep (((n, cBase), (sBase, lBase)), i))) := by
        have h := wellFormed_clientState hwft hvs; rwa [clientState_width] at h
      unfold arrayLCombineStep at hwft' ⊢; dsimp only at hwft' ⊢
      rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
        clientResult_pure]
      rw [clientState_bind_read, clientState_bind_read,
        clientState_bind_write, clientState_pure] at hwft' ⊢
      exact ih (i + 1) _ (by omega) hwft' hfrt
  unfold arrayLCombineProg
  exact validHistory_bind_step (haux n 0 s (Nat.zero_add _) hwf rfl) (validHistory_pure _ _ _)

/-! ## Top-Level `buildArrayLProg` -/

/-- Full linear-time Word-RAM construction of `L_x[0..n)` (`longestSqFreeAt x`). -/
def buildArrayLProg (a : ArrayLArgs) : Memory.Prog Unit := do
  if a.n = 0 then
    pure ()
  else do
    let outL := a.wsBase
    let outR := a.wsBase + 2 * a.n
    let outP := a.wsBase + 4 * a.n
    let cBase := a.wsBase + 6 * a.n
    let sBase := a.wsBase + 7 * a.n
    let subWs := a.wsBase + 8 * a.n
    let cnt ← runsProg ⟨a.txtBase, a.n, a.K, outL, outR, outP, subWs⟩
    arrayCProg ((a.n, cnt), (outL, outP, cBase, subWs))
    arraySProg ((a.n, cnt), (outL, outR, outP, sBase, subWs))
    arrayLCombineProg ((a.n, cBase), (sBase, a.lBase))

private theorem arrayC_eq_of_runs_spec {x : List ℕ} {i val : ℕ}
    (h1 : (∃ run : Run, IsRun x run ∧ i < run.l) →
      ∃ run₀ : Run, IsRun x run₀ ∧ i < run₀.l ∧
        val = run₀.l + 2 * run₀.p - i ∧
        ∀ run : Run, IsRun x run → i < run.l → val ≤ run.l + 2 * run.p - i)
    (h2 : (¬ ∃ run : Run, IsRun x run ∧ i < run.l) → val = x.length + 1) :
    arrayC x i = if val = x.length + 1 then ⊤ else (val : WithTop ℕ) := by
  by_cases hex : ∃ run : Run, IsRun x run ∧ i < run.l
  · obtain ⟨run₀, hrun₀, hl₀, hval, hmin⟩ := h1 hex
    have hle_n : val ≤ x.length := by
      have := hrun₀.two_mul_p_le; have := hrun₀.r_lt_length; have := hrun₀.l_le_r; omega
    rw [ite_eq_right (by omega : val ≠ x.length + 1)]
    apply le_antisymm
    · rw [hval]; exact arrayC_le_of_isRun hrun₀ hl₀
    · cases hC : arrayC x i with
      | top => exact le_top
      | coe m =>
        obtain ⟨run, hrun, hl, hm⟩ := exists_isRun_of_arrayC_eq hC
        exact WithTop.coe_le_coe.mpr (by rw [← hm]; exact hmin run hrun hl)
  · rw [h2 hex, ite_eq_left rfl]
    cases hC : arrayC x i with
    | top => rfl
    | coe m =>
      obtain ⟨run, hrun, hl, _⟩ := exists_isRun_of_arrayC_eq hC
      exact absurd ⟨run, hrun, hl⟩ hex

private theorem arrayS_eq_of_runs_spec {x : List ℕ} {i val : ℕ}
    (h1 : (∃ run : Run, IsRun x run ∧ run.l ≤ i ∧ i + 2 * run.p ≤ run.r + 1) →
      ∃ run₀ : Run, IsRun x run₀ ∧ run₀.l ≤ i ∧ i + 2 * run₀.p ≤ run₀.r + 1 ∧
        val = 2 * run₀.p ∧
        ∀ run : Run, IsRun x run → run.l ≤ i → i + 2 * run.p ≤ run.r + 1 → val ≤ 2 * run.p)
    (h2 : (¬ ∃ run : Run, IsRun x run ∧ run.l ≤ i ∧ i + 2 * run.p ≤ run.r + 1) →
      val = x.length + 1) :
    arrayS x i = if val = x.length + 1 then ⊤ else (val : WithTop ℕ) := by
  by_cases hex : ∃ run : Run, IsRun x run ∧ run.l ≤ i ∧ i + 2 * run.p ≤ run.r + 1
  · obtain ⟨run₀, hrun₀, hL₀, hR₀, hval, hmin⟩ := h1 hex
    have hle_n : val ≤ x.length := by have := hrun₀.r_lt_length; omega
    rw [ite_eq_right (by omega : val ≠ x.length + 1)]
    apply le_antisymm
    · rw [hval]; exact arrayS_le_of_isRun hrun₀ hL₀ hR₀
    · cases hS : arrayS x i with
      | top => exact le_top
      | coe m =>
        obtain ⟨run, hrun, hL, hR, hm⟩ := exists_isRun_of_arrayS_eq hS
        exact WithTop.coe_le_coe.mpr (by rw [← hm]; exact hmin run hrun hL hR)
  · rw [h2 hex, ite_eq_left rfl]
    cases hS : arrayS x i with
    | top => rfl
    | coe m =>
      obtain ⟨run, hrun, hL, hR, _⟩ := exists_isRun_of_arrayS_eq hS
      exact absurd ⟨run, hrun, hL, hR⟩ hex

private theorem buildArrayL_runsValid {a : ArrayLArgs} {mem : ℕ → ℕ} (hv : ArrayLValid a mem) :
    RunsValid ⟨a.txtBase, a.n, a.K, a.wsBase, a.wsBase + 2 * a.n,
      a.wsBase + 4 * a.n, a.wsBase + 8 * a.n⟩ mem := by
  have htw := hv.txt_ws
  dsimp only [arrayLWsSize] at htw
  have hrn_ws : runsWsSize a.n a.K = 87 * a.n + a.K + 28 := rfl
  exact ⟨hv.K_ge2, hv.chars_pos, hv.chars_lt,
    by dsimp only; rcases htw with h | h <;> omega,
    by dsimp only; rcases htw with h | h <;> omega,
    by dsimp only; rcases htw with h | h <;> omega,
    by dsimp only; rcases htw with h | h <;> omega,
    Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
    Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega),
    Or.inl (by dsimp only; omega), Or.inl (by dsimp only; omega)⟩

private theorem buildArrayL_run_bounds {a : ArrayLArgs} {s : Memory.State}
    (hv : ArrayLValid a s.mem) :
    let ra : RunsArgs := ⟨a.txtBase, a.n, a.K, a.wsBase, a.wsBase + 2 * a.n,
      a.wsBase + 4 * a.n, a.wsBase + 8 * a.n⟩
    let cnt := (Memory.spec 0).clientResult s (runsProg ra)
    let s1 := (Memory.spec 0).clientState s (runsProg ra)
    ∀ idx < cnt, 1 ≤ s1.mem (a.wsBase + 4 * a.n + idx) ∧
      s1.mem (a.wsBase + idx) + 2 * s1.mem (a.wsBase + 4 * a.n + idx) ≤
        s1.mem (a.wsBase + 2 * a.n + idx) + 1 ∧
      s1.mem (a.wsBase + 2 * a.n + idx) < a.n := fun idx hidx => by
  have h1 := runsProg_spec (buildArrayL_runsValid hv)
  have hr := h1.2.1 idx hidx
  have hp := hr.p_pos; have h2p := hr.two_mul_p_le; have hlr := hr.l_le_r
  have hrlt := hr.r_lt_length; rw [memList_length] at hrlt
  dsimp only at hp h2p hlr hrlt
  exact ⟨hp, by omega, hrlt⟩

/-- Complete functional specification and linear memory-cost bound of `buildArrayLProg`:
populates `L_x[i] = longestSqFreeAt (memList s.mem a.txtBase a.n) i` for every `i < a.n`. -/
theorem buildArrayLProg_spec {a : ArrayLArgs} {s : Memory.State} (hv : ArrayLValid a s.mem) :
    let x := memList s.mem a.txtBase a.n
    let s' := (Memory.spec 0).clientState s (buildArrayLProg a)
    (∀ i < a.n, s'.mem (a.lBase + i) = longestSqFreeAt x i) ∧
    (∀ addr, (addr < a.lBase ∨ a.lBase + a.n ≤ addr) →
      (addr < a.wsBase ∨ a.wsBase + arrayLWsSize a.n a.K ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (buildArrayLProg a) s ≤ 1920 * a.n + 40 * a.K + 420 := by
  dsimp only
  unfold buildArrayLProg; dsimp only
  by_cases hn0 : a.n = 0
  · rw [ite_eq_left hn0, clientState_pure, memoryCost_pure]
    exact ⟨fun _ h => absurd h (by omega), fun _ _ _ => rfl, rfl, by omega⟩
  · rw [ite_eq_right hn0]
    have htl := hv.txt_l; have htw := hv.txt_ws; have hlw := hv.l_ws
    dsimp only [arrayLWsSize] at htl htw hlw
    have hrn_ws : runsWsSize a.n a.K = 87 * a.n + a.K + 28 := rfl
    have hdsu_ws : dsuPaintWsSize a.n = 8 * a.n + 16 := rfl
    let ra : RunsArgs := ⟨a.txtBase, a.n, a.K, a.wsBase, a.wsBase + 2 * a.n,
      a.wsBase + 4 * a.n, a.wsBase + 8 * a.n⟩
    have hra_v : RunsValid ra s.mem := buildArrayL_runsValid hv
    have h1 := runsProg_spec hra_v; dsimp only [ra] at h1
    set cnt := (Memory.spec 0).clientResult s (runsProg ra)
    set s1 := (Memory.spec 0).clientState s (runsProg ra)
    set x := memList s.mem a.txtBase a.n
    have hxlen : x.length = a.n := memList_length _ _ _
    have hrun_b1 : ∀ idx < cnt, 1 ≤ s1.mem (a.wsBase + 4 * a.n + idx) ∧
        s1.mem (a.wsBase + idx) + 2 * s1.mem (a.wsBase + 4 * a.n + idx) ≤
          s1.mem (a.wsBase + 2 * a.n + idx) + 1 ∧
        s1.mem (a.wsBase + 2 * a.n + idx) < a.n := buildArrayL_run_bounds hv
    have h2 := arrayCProg_spec (n := a.n) (cnt := cnt) (outL := a.wsBase)
      (outP := a.wsBase + 4 * a.n) (cBase := a.wsBase + 6 * a.n) (minEnd := a.wsBase + 8 * a.n)
      (s := s1) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
      (fun idx hidx => ⟨(hrun_b1 idx hidx).1, by have := hrun_b1 idx hidx; omega⟩)
    dsimp only at h2
    set s2 := (Memory.spec 0).clientState s1
      (arrayCProg ((a.n, cnt), (a.wsBase, a.wsBase + 4 * a.n, a.wsBase + 6 * a.n,
        a.wsBase + 8 * a.n)))
    have hs2_L : ∀ idx < cnt, s2.mem (a.wsBase + idx) = s1.mem (a.wsBase + idx) := fun idx hidx =>
      h2.2.1 _ (by omega) (by omega)
    have hs2_R : ∀ idx < cnt, s2.mem (a.wsBase + 2 * a.n + idx) =
        s1.mem (a.wsBase + 2 * a.n + idx) := fun idx hidx => h2.2.1 _ (by omega) (by omega)
    have hs2_P : ∀ idx < cnt, s2.mem (a.wsBase + 4 * a.n + idx) =
        s1.mem (a.wsBase + 4 * a.n + idx) := fun idx hidx => h2.2.1 _ (by omega) (by omega)
    have h3 := arraySProg_spec (n := a.n) (cnt := cnt) (outL := a.wsBase)
      (outR := a.wsBase + 2 * a.n) (outP := a.wsBase + 4 * a.n) (sBase := a.wsBase + 7 * a.n)
      (subWs := a.wsBase + 8 * a.n) (s := s2) (by omega) h1.1
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun idx hidx => by
        rw [hs2_L idx hidx, hs2_R idx hidx, hs2_P idx hidx]; exact hrun_b1 idx hidx)
    dsimp only at h3
    set s3 := (Memory.spec 0).clientState s2
      (arraySProg ((a.n, cnt), (a.wsBase, a.wsBase + 2 * a.n, a.wsBase + 4 * a.n,
        a.wsBase + 7 * a.n, a.wsBase + 8 * a.n)))
    have h4 := arrayLCombineProg_spec (n := a.n) (cBase := a.wsBase + 6 * a.n)
      (sBase := a.wsBase + 7 * a.n) (lBase := a.lBase) (s := s3)
      (by rcases hlw with h | h <;> omega)
      (by rcases hlw with h | h <;> omega)
    dsimp only at h4
    rw [clientState_bind, clientState_bind, clientState_bind,
      memoryCost_bind', memoryCost_bind', memoryCost_bind']
    refine ⟨fun i hi => ?_, fun addr ha1 ha2 => ?_,
      h4.2.2.1.trans (h3.2.2.1.trans (h2.2.2.1.trans h1.2.2.2.2.1)), ?_⟩
    · rw [h4.1 i hi, ← arrayL_eq_longestSqFreeAt (by rw [hxlen]; exact hi)]
      have hc_eq3 : s3.mem (a.wsBase + 6 * a.n + i) = s2.mem (a.wsBase + 6 * a.n + i) :=
        h3.2.1 _ (by omega) (by omega)
      rw [hc_eq3]
      have hC_eq : arrayC x i = if s2.mem (a.wsBase + 6 * a.n + i) = a.n + 1 then ⊤
          else (s2.mem (a.wsBase + 6 * a.n + i) : WithTop ℕ) := by
        rw [show a.n + 1 = x.length + 1 by omega]
        refine arrayC_eq_of_runs_spec (fun ⟨run, hrun, hl⟩ => ?_) (fun hno => ?_)
        · obtain ⟨idx, hidx, hL, _, _⟩ := h1.2.2.1 run hrun
          obtain ⟨idx₀, hidx₀, hlt₀, heq₀, hmin₀⟩ := (h2.1 i hi).1 ⟨idx, hidx, by omega⟩
          refine ⟨⟨s1.mem (a.wsBase + idx₀), s1.mem (a.wsBase + 2 * a.n + idx₀),
            s1.mem (a.wsBase + 4 * a.n + idx₀)⟩, h1.2.1 idx₀ hidx₀, hlt₀, heq₀, fun r hr hrl => ?_⟩
          obtain ⟨ir, hir, hrL, _, hrP⟩ := h1.2.2.1 r hr
          have := hmin₀ ir hir (by omega); omega
        · rw [hxlen]; apply (h2.1 i hi).2
          rintro ⟨idx, hidx, hlt⟩
          exact hno ⟨⟨s1.mem (a.wsBase + idx), s1.mem (a.wsBase + 2 * a.n + idx),
            s1.mem (a.wsBase + 4 * a.n + idx)⟩, h1.2.1 idx hidx, hlt⟩
      have hS_eq : arrayS x i = if s3.mem (a.wsBase + 7 * a.n + i) = a.n + 1 then ⊤
          else (s3.mem (a.wsBase + 7 * a.n + i) : WithTop ℕ) := by
        rw [show a.n + 1 = x.length + 1 by omega]
        refine arrayS_eq_of_runs_spec (fun ⟨run, hrun, hL, hR⟩ => ?_) (fun hno => ?_)
        · obtain ⟨idx, hidx, hrL, hrR, hrP⟩ := h1.2.2.1 run hrun
          obtain ⟨idx₀, hidx₀, hL₀, hR₀, hS₀, hmin₀⟩ := (h3.1 i hi).1 ⟨idx, hidx, by
            rw [hs2_L idx hidx, hs2_R idx hidx, hs2_P idx hidx]; exact ⟨by omega, by omega⟩⟩
          rw [hs2_L idx₀ hidx₀] at hL₀
          rw [hs2_R idx₀ hidx₀, hs2_P idx₀ hidx₀] at hR₀
          rw [hs2_P idx₀ hidx₀] at hS₀
          refine ⟨⟨s1.mem (a.wsBase + idx₀), s1.mem (a.wsBase + 2 * a.n + idx₀),
            s1.mem (a.wsBase + 4 * a.n + idx₀)⟩, h1.2.1 idx₀ hidx₀, hL₀, hR₀, hS₀,
            fun r hr hrl hrr => ?_⟩
          obtain ⟨ir, hir, h1L, h1R, h1P⟩ := h1.2.2.1 r hr
          have := hmin₀ ir hir (by rw [hs2_L ir hir]; omega)
            (by rw [hs2_R ir hir, hs2_P ir hir]; omega)
          rwa [hs2_P ir hir, h1P] at this
        · rw [hxlen]; apply (h3.1 i hi).2
          rintro ⟨idx, hidx, hL, hR⟩
          rw [hs2_L idx hidx] at hL
          rw [hs2_R idx hidx, hs2_P idx hidx] at hR
          exact hno ⟨⟨s1.mem (a.wsBase + idx), s1.mem (a.wsBase + 2 * a.n + idx),
            s1.mem (a.wsBase + 4 * a.n + idx)⟩, h1.2.1 idx hidx, hL, hR⟩
      have hc_le : s2.mem (a.wsBase + 6 * a.n + i) ≤ a.n + 1 := by
        by_cases hex : ∃ idx < cnt, i < s1.mem (a.wsBase + idx)
        · obtain ⟨idx₀, hidx₀, _, heq₀, _⟩ := (h2.1 i hi).1 hex
          have := hrun_b1 idx₀ hidx₀; omega
        · rw [(h2.1 i hi).2 hex]
      have hs_le : s3.mem (a.wsBase + 7 * a.n + i) ≤ a.n + 1 := by
        by_cases hex : ∃ idx < cnt, s2.mem (a.wsBase + idx) ≤ i ∧
            i + 2 * s2.mem (a.wsBase + 4 * a.n + idx) ≤ s2.mem (a.wsBase + 2 * a.n + idx) + 1
        · obtain ⟨idx₀, hidx₀, _, _, heq₀, _⟩ := (h3.1 i hi).1 hex
          rw [hs2_P idx₀ hidx₀] at heq₀; have := hrun_b1 idx₀ hidx₀; omega
        · rw [(h3.1 i hi).2 hex]
      set cv := s2.mem (a.wsBase + 6 * a.n + i); set sv := s3.mem (a.wsBase + 7 * a.n + i)
      by_cases hc : cv = a.n + 1 <;> by_cases hs : sv = a.n + 1
      · have htop : min (arrayC x i) (arrayS x i) = ⊤ := by rw [hC_eq, hS_eq]; simp [cv, sv, hc, hs]
        rw [arrayL_eq_sub_of_min_top htop, hxlen]; simp [hc, hs]
      · have hcoe : min (arrayC x i) (arrayS x i) = (sv : WithTop ℕ) := by
          rw [hC_eq, hS_eq]; simp [cv, sv, hc, hs]
        rw [arrayL_eq_pred_of_min_coe hcoe, hc, min_eq_right (by omega : sv ≤ a.n + 1)]; simp [hs]
      · have hcoe : min (arrayC x i) (arrayS x i) = (cv : WithTop ℕ) := by
          rw [hC_eq, hS_eq]; simp [cv, sv, hc, hs]
        rw [arrayL_eq_pred_of_min_coe hcoe, hs, min_eq_left (by omega : cv ≤ a.n + 1)]; simp [hc]
      · have hcoe : min (arrayC x i) (arrayS x i) = ((min cv sv : ℕ) : WithTop ℕ) := by
          rw [hC_eq, hS_eq, ite_eq_right hc, ite_eq_right hs]
          rcases le_total cv sv with h | h <;> simp [h]
        have hne : min cv sv ≠ a.n + 1 := by omega
        rw [arrayL_eq_pred_of_min_coe hcoe, ite_eq_right hne]; simp
    · dsimp only [arrayLWsSize] at ha2
      exact (h4.2.1 addr ha1).trans
        ((h3.2.1 addr (by omega) (by omega)).trans
          ((h2.2.1 addr (by omega) (by omega)).trans
            (h1.2.2.2.1 addr (by omega) (by omega) (by omega) (by omega))))
    · have hc1 := h1.2.2.2.2.2; have hc2 := h2.2.2.2; have hc3 := h3.2.2.2; have hc4 := h4.2.2.2
      have hcnt := h1.1
      dsimp only [cnt, ra, s1, s2, s3] at hc1 hc2 hc3 hc4 hcnt ⊢
      omega

/-- Exact Word-RAM realization of `buildArrayLProg` with linear local work `85 * a.n + 25`. -/
theorem buildArrayLProg_realizes :
    Realizes .exact buildArrayLProg (WordEncoding.encode (α := ArrayLArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        ArrayLValid a s.mem ∧
        Fits w (a.txtBase + a.n + 2) ∧ Fits w (a.lBase + a.n) ∧
        Fits w (a.wsBase + arrayLWsSize a.n a.K) ∧ Fits w (2 * a.n + 4) ∧ Fits w a.K)
      (fun a _ => 85 * a.n + 25) := by
  unfold buildArrayLProg
  realize [runsProg_realizes, arrayCProg_realizes, arraySProg_realizes, arrayLCombineProg_realizes]
  all_goals
    obtain ⟨hv, hft, hfl, hfw, hf2n, hfK⟩ := h
    have htl := hv.txt_l; have htw := hv.txt_ws; have hlw := hv.l_ws
    dsimp only [arrayLWsSize] at htl htw hlw hfw
    have hrn_ws : runsWsSize d.n d.K = 87 * d.n + d.K + 28 := rfl
    have hdsu_ws : dsuPaintWsSize d.n = 8 * d.n + 16 := rfl
    try first
      | exact hft
      | exact hfl
      | exact hfK
      | exact hf2n.of_le (by omega)
      | exact hfw.of_le (by omega)
      | (split_ifs <;> omega)
      | omega
  all_goals
    let ra : RunsArgs := ⟨d.txtBase, d.n, d.K, d.wsBase, d.wsBase + 2 * d.n,
      d.wsBase + 4 * d.n, d.wsBase + 8 * d.n⟩
    have hra_v : RunsValid ra s.mem := buildArrayL_runsValid hv
    try exact hra_v
  all_goals
    have h1 := runsProg_spec hra_v; dsimp only [ra] at h1
    set cnt := (Memory.spec 0).clientResult s (runsProg ra)
    set s1 := (Memory.spec 0).clientState s (runsProg ra)
    have hcnt : cnt ≤ 2 * d.n := h1.1
    have hrun_b1 : ∀ idx < cnt, 1 ≤ s1.mem (d.wsBase + 4 * d.n + idx) ∧
        s1.mem (d.wsBase + idx) + 2 * s1.mem (d.wsBase + 4 * d.n + idx) ≤
          s1.mem (d.wsBase + 2 * d.n + idx) + 1 ∧
        s1.mem (d.wsBase + 2 * d.n + idx) < d.n := buildArrayL_run_bounds hv
    try first
      | exact hcnt
      | exact hfw.of_le (by omega)
      | (intro idx hidx; exact ⟨(hrun_b1 idx hidx).1, by have := hrun_b1 idx hidx; omega⟩)
      | (rcases hlw with h | h <;> omega)
      | (split_ifs <;> omega)
      | omega
  all_goals
    have h2 := arrayCProg_spec (n := d.n) (cnt := cnt) (outL := d.wsBase)
      (outP := d.wsBase + 4 * d.n) (cBase := d.wsBase + 6 * d.n) (minEnd := d.wsBase + 8 * d.n)
      (s := s1) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
      (fun idx hidx => ⟨(hrun_b1 idx hidx).1, by have := hrun_b1 idx hidx; omega⟩)
    dsimp only at h2
    set s2 := (Memory.spec 0).clientState s1 (arrayCProg ((d.n, cnt),
      (d.wsBase, d.wsBase + 4 * d.n, d.wsBase + 6 * d.n, d.wsBase + 8 * d.n)))
    have hs2_L : ∀ idx < cnt, s2.mem (d.wsBase + idx) = s1.mem (d.wsBase + idx) :=
      fun idx hidx => h2.2.1 _ (by omega) (by omega)
    have hs2_R : ∀ idx < cnt, s2.mem (d.wsBase + 2 * d.n + idx) =
        s1.mem (d.wsBase + 2 * d.n + idx) := fun idx hidx => h2.2.1 _ (by omega) (by omega)
    have hs2_P : ∀ idx < cnt, s2.mem (d.wsBase + 4 * d.n + idx) =
        s1.mem (d.wsBase + 4 * d.n + idx) := fun idx hidx => h2.2.1 _ (by omega) (by omega)
    have hrun_b2 : ∀ idx < cnt, 1 ≤ s2.mem (d.wsBase + 4 * d.n + idx) ∧
        s2.mem (d.wsBase + idx) + 2 * s2.mem (d.wsBase + 4 * d.n + idx) ≤
          s2.mem (d.wsBase + 2 * d.n + idx) + 1 ∧
        s2.mem (d.wsBase + 2 * d.n + idx) < d.n := fun idx hidx => by
      rw [hs2_L idx hidx, hs2_R idx hidx, hs2_P idx hidx]; exact hrun_b1 idx hidx
    try exact hrun_b2
  have h3 := arraySProg_spec (n := d.n) (cnt := cnt) (outL := d.wsBase)
    (outR := d.wsBase + 2 * d.n) (outP := d.wsBase + 4 * d.n) (sBase := d.wsBase + 7 * d.n)
    (subWs := d.wsBase + 8 * d.n) (s := s2) (by omega) hcnt
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hrun_b2
  dsimp only at h3
  intro i hi; rw [h3.2.1 (d.wsBase + 6 * d.n + i) (by omega) (by omega)]
  constructor
  · by_cases hex : ∃ idx < cnt, i < s1.mem (d.wsBase + idx)
    · obtain ⟨idx₀, hidx₀, hlt₀, heq₀, _⟩ := (h2.1 i hi).1 hex
      have := hrun_b1 idx₀ hidx₀; omega
    · rw [(h2.1 i hi).2 hex]; omega
  · by_cases hex : ∃ idx < cnt, s2.mem (d.wsBase + idx) ≤ i ∧
        i + 2 * s2.mem (d.wsBase + 4 * d.n + idx) ≤ s2.mem (d.wsBase + 2 * d.n + idx) + 1
    · obtain ⟨idx₀, hidx₀, _, _, heq₀, _⟩ := (h3.1 i hi).1 hex
      rw [hs2_P idx₀ hidx₀] at heq₀; have := hrun_b1 idx₀ hidx₀; omega
    · rw [(h3.1 i hi).2 hex]; omega

/-- Admissibility of `buildArrayLProg`. -/
theorem validHistory_buildArrayLProg {w : ℕ} {a : ArrayLArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : ArrayLValid a s.mem)
    (htxt : a.txtBase + a.n ≤ s.frontier) (hl : a.lBase + a.n ≤ s.frontier)
    (hws : a.wsBase + arrayLWsSize a.n a.K ≤ s.frontier)
    (hf2n : Fits w (2 * a.n + 4)) (hfK : Fits w a.K) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildArrayLProg a)) := by
  have htl := hv.txt_l; have htw := hv.txt_ws; have hlw := hv.l_ws
  dsimp only [arrayLWsSize] at htl htw hlw hws
  have hrn_ws : runsWsSize a.n a.K = 87 * a.n + a.K + 28 := rfl
  have hdsu_ws : dsuPaintWsSize a.n = 8 * a.n + 16 := rfl
  unfold buildArrayLProg; dsimp only
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun hn0 => ?_
  let ra : RunsArgs := ⟨a.txtBase, a.n, a.K, a.wsBase, a.wsBase + 2 * a.n,
    a.wsBase + 4 * a.n, a.wsBase + 8 * a.n⟩
  have hra_v : RunsValid ra s.mem := buildArrayL_runsValid hv
  have hv1 := validHistory_runsProg hwf hra_v htxt (by dsimp [ra]; omega) (by dsimp [ra]; omega)
    (by dsimp [ra]; omega) (by dsimp [ra]; omega) hfK
  refine validHistory_bind_step hv1 ?_
  rw [clientState_width, clientResult_width]
  have hwf1 : Memory.WellFormed w ((Memory.spec 0).clientState s (runsProg ra)) := by
    have h := wellFormed_clientState hwf hv1; rwa [clientState_width] at h
  have h1 := runsProg_spec hra_v; dsimp only [ra] at h1
  have hrun_b1' := buildArrayL_run_bounds hv; dsimp only at hrun_b1'
  generalize hcnt_def : (Memory.spec 0).clientResult s (runsProg ra) = cnt
  generalize hs1_def : (Memory.spec 0).clientState s (runsProg ra) = s1
  rw [hcnt_def, hs1_def] at h1 hrun_b1'
  rw [hs1_def] at hwf1
  have hcnt : cnt ≤ 2 * a.n := h1.1
  have hfr1 : s1.frontier = s.frontier := h1.2.2.2.2.1
  have hrun_b1 : ∀ idx < cnt, 1 ≤ s1.mem (a.wsBase + 4 * a.n + idx) ∧
      s1.mem (a.wsBase + idx) + 2 * s1.mem (a.wsBase + 4 * a.n + idx) ≤
        s1.mem (a.wsBase + 2 * a.n + idx) + 1 ∧
      s1.mem (a.wsBase + 2 * a.n + idx) < a.n := hrun_b1'
  have hv2 := validHistory_arrayCProg (n := a.n) (cnt := cnt) (outL := a.wsBase)
    (outP := a.wsBase + 4 * a.n) (cBase := a.wsBase + 6 * a.n) (minEnd := a.wsBase + 8 * a.n)
    hwf1 (Or.inl (by omega)) (Or.inl (by omega))
    (fun idx hidx => ⟨(hrun_b1 idx hidx).1, by have := hrun_b1 idx hidx; omega⟩)
    (by rw [hfr1]; omega) (by rw [hfr1]; omega) (by rw [hfr1]; omega) (by rw [hfr1]; omega)
    (hf2n.of_le (by omega))
  refine validHistory_bind_step hv2 ?_
  rw [clientState_width]
  have hwf2 : Memory.WellFormed w
      ((Memory.spec 0).clientState s1 (arrayCProg ((a.n, cnt),
        (a.wsBase, a.wsBase + 4 * a.n, a.wsBase + 6 * a.n, a.wsBase + 8 * a.n)))) :=
    (clientState_width (w := w) ..) ▸ wellFormed_clientState hwf1 hv2
  have h2 := arrayCProg_spec (n := a.n) (cnt := cnt) (outL := a.wsBase)
    (outP := a.wsBase + 4 * a.n) (cBase := a.wsBase + 6 * a.n) (minEnd := a.wsBase + 8 * a.n)
    (s := s1) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    (fun idx hidx => ⟨(hrun_b1 idx hidx).1, by have := hrun_b1 idx hidx; omega⟩)
  dsimp only at h2
  generalize hs2_def : (Memory.spec 0).clientState s1 (arrayCProg ((a.n, cnt),
    (a.wsBase, a.wsBase + 4 * a.n, a.wsBase + 6 * a.n, a.wsBase + 8 * a.n))) = s2
  rw [hs2_def] at h2 hwf2
  have hfr2 : s2.frontier = s.frontier := h2.2.2.1.trans hfr1
  have hs2_L : ∀ idx < cnt, s2.mem (a.wsBase + idx) = s1.mem (a.wsBase + idx) :=
    fun idx hidx => h2.2.1 _ (by omega) (by omega)
  have hs2_R : ∀ idx < cnt, s2.mem (a.wsBase + 2 * a.n + idx) =
      s1.mem (a.wsBase + 2 * a.n + idx) := fun idx hidx => h2.2.1 _ (by omega) (by omega)
  have hs2_P : ∀ idx < cnt, s2.mem (a.wsBase + 4 * a.n + idx) =
      s1.mem (a.wsBase + 4 * a.n + idx) := fun idx hidx => h2.2.1 _ (by omega) (by omega)
  have hv3 := validHistory_arraySProg (n := a.n) (cnt := cnt) (outL := a.wsBase)
    (outR := a.wsBase + 2 * a.n) (outP := a.wsBase + 4 * a.n) (sBase := a.wsBase + 7 * a.n)
    (subWs := a.wsBase + 8 * a.n) hwf2 (by omega) hcnt
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (fun idx hidx => by rw [hs2_L idx hidx, hs2_R idx hidx, hs2_P idx hidx]; exact hrun_b1 idx hidx)
    (by rw [hfr2]; omega) (by rw [hfr2]; omega) (by rw [hfr2]; omega) (by rw [hfr2]; omega)
    (by rw [hfr2]; omega) hf2n
  refine validHistory_bind_step hv3 ?_
  rw [clientState_width]
  have hwf3 : Memory.WellFormed w
      ((Memory.spec 0).clientState s2
        (arraySProg ((a.n, cnt), (a.wsBase, a.wsBase + 2 * a.n, a.wsBase + 4 * a.n,
          a.wsBase + 7 * a.n, a.wsBase + 8 * a.n)))) :=
    (clientState_width (w := w) ..) ▸ wellFormed_clientState hwf2 hv3
  have h3 := arraySProg_spec (n := a.n) (cnt := cnt) (outL := a.wsBase)
    (outR := a.wsBase + 2 * a.n) (outP := a.wsBase + 4 * a.n) (sBase := a.wsBase + 7 * a.n)
    (subWs := a.wsBase + 8 * a.n) (s := s2) (by omega) hcnt
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (fun idx hidx => by rw [hs2_L idx hidx, hs2_R idx hidx, hs2_P idx hidx]; exact hrun_b1 idx hidx)
  dsimp only at h3
  have hfr3 : ((Memory.spec 0).clientState s2 _).frontier = s.frontier := h3.2.2.1.trans hfr2
  exact validHistory_arrayLCombineProg hwf3
    (by rw [hfr3]; omega) (by rw [hfr3]; omega) (by rw [hfr3]; omega) (hf2n.of_le (by omega))

end Papers.arxiv_1810_02099
