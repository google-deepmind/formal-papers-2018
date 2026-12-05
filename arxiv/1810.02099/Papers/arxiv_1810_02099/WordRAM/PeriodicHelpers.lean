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

public import Papers.arxiv_1810_02099.WordRAM.PeriodicBridge
public import Papers.arxiv_1810_02099.WordRAM.Primitives

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Helper Programs for Theorem 2 (`LPCF`)

Provides the three linear-time Word-RAM helper subroutines assembled in `Theorem2Periodic.lean`:

1. `buildConcatProg`: constructs `T = concatSent N xs'` and `posCol[0..M)` in `O(M)` time.
2. `buildLeafColProg`: computes `leafCol[ℓ] = posCol[SA[ℓ]]` in `O(M)` time.
3. `scoreRunsProg`: evaluates `alg2RunScore` over all emitted runs in `O(count)` time.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Word-RAM Helper 1: `buildConcatProg` -/

/-- Arguments for `buildConcatProg`. -/
@[ext] structure BuildConcatArgs where
  /-- Base address of string lengths `lens[0..k)`. -/
  lenBase : ℕ
  /-- Base address of flat compressed characters `comp[0..N)`. -/
  compBase : ℕ
  /-- Base address of output `T = concatSent N xs'` (`N + k` words). -/
  tBase : ℕ
  /-- Base address of output `posCol[0..N+k)`. -/
  posColBase : ℕ
  /-- Number of strings `k`. -/
  k : ℕ
  /-- Total character count `N`. -/
  N : ℕ

/-- Tuple encoding of `BuildConcatArgs` for `WordEncoding`. -/
@[expose] def BuildConcatArgs.equiv : BuildConcatArgs ≃ (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) where
  toFun a := ((a.lenBase, a.compBase, a.tBase), (a.posColBase, a.k, a.N))
  invFun := fun ((l, c, t), (p, k, N)) => ⟨l, c, t, p, k, N⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding BuildConcatArgs := .ofEquiv BuildConcatArgs.equiv

private def buildConcatStep (p : BuildConcatArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := p.1; let s := p.2.1; let offF := p.2.2
  let offT := offF + s
  let len ← Memory.read (a.lenBase + s)
  copyRange ((a.compBase + offF, a.tBase + offT), len)
  Memory.write (a.tBase + offT + len) (a.N + 1 + s)
  fillRange ((a.posColBase + offT, s), len + 1)
  pure (s + 1, offF + len)

/-- Linear-time Word-RAM builder for `T = concatSent N xs'` and `posCol[0..N+k)`. -/
def buildConcatProg (a : BuildConcatArgs) : Memory.Prog Unit := do
  let _ ← iterate buildConcatStep a a.k (0, 0)
  pure ()

/-- Disjointness bundle for `buildConcatProg`. -/
structure BuildConcatDisj (a : BuildConcatArgs) : Prop where
  len_t : Disj a.lenBase a.k a.tBase (a.N + a.k)
  len_col : Disj a.lenBase a.k a.posColBase (a.N + a.k)
  comp_t : Disj a.compBase a.N a.tBase (a.N + a.k)
  comp_col : Disj a.compBase a.N a.posColBase (a.N + a.k)
  t_col : Disj a.tBase (a.N + a.k) a.posColBase (a.N + a.k)

/-- Functional specification of `buildConcatProg`. -/
theorem buildConcatProg_spec {a : BuildConcatArgs} {xs' : List (List ℕ)} {s : Memory.State}
    (hd : BuildConcatDisj a) (hk : xs'.length = a.k)
    (hN : (xs'.map List.length).sum = a.N)
    (hlen : ∀ j (hj : j < xs'.length), s.mem (a.lenBase + j) = xs'[j].length)
    (hcomp : ∀ t (ht : t < a.N), s.mem (a.compBase + t) =
      xs'.flatten[t]'(by rw [length_flatten_eq, hN]; exact ht)) :
    let s' := (Memory.spec 0).clientState s (buildConcatProg a)
    (∀ pos (hpos : pos < a.N + a.k),
      s'.mem (a.tBase + pos) =
        (concatSent a.N xs')[pos]'(by rw [length_concatSent, hN, hk]; exact hpos) ∧
      s'.mem (a.posColBase + pos) = posColor xs' pos) ∧
    (∀ addr,
      (addr < a.tBase ∨ a.tBase + (a.N + a.k) ≤ addr) →
      (addr < a.posColBase ∨ a.posColBase + (a.N + a.k) ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (buildConcatProg a) s ≤ 4 * (a.N + a.k) := by
  have hlt := hd.len_t; have hlc := hd.len_col; have hct := hd.comp_t
  have hcc := hd.comp_col; have htc := hd.t_col
  have hinv := iterate_invariant_of buildConcatStep a
    (I := fun rem (st : ℕ × ℕ) t =>
      st.1 + rem = a.k ∧ st.2 = flatOffset xs' st.1 ∧
      (∀ pos (hpos : pos < a.N + a.k), pos < sentOffset xs' st.1 →
        t.mem (a.tBase + pos) =
          (concatSent a.N xs')[pos]'(by rw [length_concatSent, hN, hk]; exact hpos) ∧
        t.mem (a.posColBase + pos) = posColor xs' pos) ∧
      (∀ addr,
        (addr < a.tBase ∨ a.tBase + (a.N + a.k) ≤ addr) →
        (addr < a.posColBase ∨ a.posColBase + (a.N + a.k) ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem st t ⟨hsum, hof, hdone, hpres, hfr⟩ => by
      rcases st with ⟨i, offF⟩
      dsimp only at hsum hof
      have hi : i < a.k := by omega
      have his : i < xs'.length := by omega
      have hlen_i : t.mem (a.lenBase + i) = xs'[i].length :=
        (hpres _ (by rcases hlt with h | h <;> omega) (by rcases hlc with h | h <;> omega)).trans
          (hlen i his)
      have hoff_eq : flatOffset xs' i + i = sentOffset xs' i :=
        (sentOffset_eq_flatOffset_add (by omega)).symm
      have hoff_end : sentOffset xs' i + xs'[i].length < a.N + a.k := by
        rw [← hN, ← hk, ← sentOffset_length]
        have := sentOffset_mono (xs := xs') (s₁ := i + 1) (s₂ := xs'.length) (by omega)
        rw [sentOffset_succ his] at this; omega
      have hof_end : flatOffset xs' i + xs'[i].length ≤ a.N := by
        rw [← hN, ← flatOffset_length]
        have h1 := flatOffset_mono (xs := xs') (s₁ := i + 1) (s₂ := xs'.length) (by omega)
        rw [flatOffset_succ his] at h1; omega
      unfold buildConcatStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hlen_i, hof, hoff_eq]
      set t1 := (Memory.spec 0).clientState t
        (copyRange ((a.compBase + flatOffset xs' i, a.tBase + sentOffset xs' i), xs'[i].length))
      have ⟨ht1_c, ht1_p⟩ := copyRange_spec (src := a.compBase + flatOffset xs' i)
        (dst := a.tBase + sentOffset xs' i) (len := xs'[i].length)
        (by rcases hct with h | h <;> omega) t
      have ht1_fr : t1.frontier = s.frontier := (frontier_copyRange _ _ _ _).trans hfr
      set t2 : Memory.State :=
        ⟨Function.update t1.mem (a.tBase + sentOffset xs' i + xs'[i].length) (a.N + 1 + i),
          t1.frontier⟩
      set t3 := (Memory.spec 0).clientState t2
        (fillRange ((a.posColBase + sentOffset xs' i, i), xs'[i].length + 1))
      have ⟨ht3_f, ht3_p⟩ := fillRange_spec (a.posColBase + sentOffset xs' i) i
        (xs'[i].length + 1) t2
      have ht3_fr : t3.frontier = s.frontier := (frontier_fillRange _ _ _ _).trans ht1_fr
      rw [clientResult_bind, clientState_bind, clientResult_bind_write, clientState_bind_write,
        clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
      refine ⟨by omega, (flatOffset_succ his).symm,
        fun pos hpos hlt_s => ?_, fun addr h1 h2 => ?_, ht3_fr⟩
      · have hpos_lt : pos < sentOffset xs' i + xs'[i].length + 1 := by
          rw [sentOffset_succ his] at hlt_s; exact hlt_s
        by_cases hlt_old : pos < sentOffset xs' i
        · have ht3_t : t3.mem (a.tBase + pos) = t.mem (a.tBase + pos) := by
            rw [ht3_p _ (by rcases htc with h | h <;> omega)]
            dsimp only [t2]; rw [Function.update_of_ne (by omega)]
            exact ht1_p _ (by omega)
          have ht3_c : t3.mem (a.posColBase + pos) = t.mem (a.posColBase + pos) := by
            rw [ht3_p _ (by omega)]
            dsimp only [t2]; rw [Function.update_of_ne (by rcases htc with h | h <;> omega)]
            exact ht1_p _ (by rcases htc with h | h <;> omega)
          rw [ht3_t, ht3_c]; exact hdone pos hpos hlt_old
        · set j := pos - sentOffset xs' i
          have hj_le : j ≤ xs'[i].length := by omega
          have hpos_eq : pos = sentOffset xs' i + j := by omega
          refine ⟨?_, ?_⟩
          · rw [ht3_p _ (by rcases htc with h | h <;> omega)]
            by_cases hjlt : j < xs'[i].length
            · dsimp only [t2]
              rw [Function.update_of_ne (by omega),
                show a.tBase + pos = a.tBase + sentOffset xs' i + j by omega, ht1_c j hjlt,
                show a.compBase + flatOffset xs' i + j =
                  a.compBase + (flatOffset xs' i + j) by omega,
                hpres _ (by rcases hct with h | h <;> omega) (by rcases hcc with h | h <;> omega),
                hcomp _ (by omega), getElem_flatten_flatOffset his hjlt]
              simp only [hpos_eq]; exact (getElem_concatSent_char his hjlt).symm
            · have hjeq : j = xs'[i].length := by omega
              dsimp only [t2]
              rw [show a.tBase + pos = a.tBase + sentOffset xs' i + xs'[i].length by omega,
                Function.update_self]
              simp only [hpos_eq, hjeq]; exact (getElem_concatSent_sentinel his).symm
          · rw [show a.posColBase + pos = a.posColBase + sentOffset xs' i + j by omega,
              ht3_f j (by omega)]
            simp only [hpos_eq]; exact (posColor_sentOffset his hj_le).symm
      · rw [ht3_p addr (by omega)]
        dsimp only [t2]
        rw [Function.update_of_ne (by omega), ht1_p addr (by omega)]
        exact hpres addr h1 h2)
    (n := a.k) (a := (0, 0)) (s := s)
    ⟨Nat.zero_add _, (flatOffset_zero xs').symm,
      fun _ _ h => absurd h (by rw [sentOffset_zero]; omega), fun _ _ _ => rfl, rfl⟩
  have hcost : memoryCost (iterate buildConcatStep a a.k (0, 0)) s ≤ 4 * (a.N + a.k) := by
    have haux : ∀ rem (st : ℕ × ℕ) t, st.1 + rem = a.k → st.2 = flatOffset xs' st.1 →
        (∀ addr,
          (addr < a.tBase ∨ a.tBase + (a.N + a.k) ≤ addr) →
          (addr < a.posColBase ∨ a.posColBase + (a.N + a.k) ≤ addr) → t.mem addr = s.mem addr) →
        memoryCost (iterate buildConcatStep a rem st) t ≤
          4 * (a.N + a.k - sentOffset xs' st.1) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ _; simp only [iterate, memoryCost_pure]; exact Nat.zero_le _
      | succ rem ih =>
        intro st t hsum hof hpres
        rcases st with ⟨i, offF⟩
        dsimp only at hsum hof
        have hi : i < a.k := by omega
        have his : i < xs'.length := by omega
        have hlen_i : t.mem (a.lenBase + i) = xs'[i].length :=
          (hpres _ (by rcases hlt with h | h <;> omega) (by rcases hlc with h | h <;> omega)).trans
            (hlen i his)
        have hoff_eq : flatOffset xs' i + i = sentOffset xs' i :=
          (sentOffset_eq_flatOffset_add (by omega)).symm
        have hoff_end : sentOffset xs' i + xs'[i].length < a.N + a.k := by
          rw [← hN, ← hk, ← sentOffset_length]
          have := sentOffset_mono (xs := xs') (s₁ := i + 1) (s₂ := xs'.length) (by omega)
          rw [sentOffset_succ his] at this; omega
        change memoryCost
            ((buildConcatStep (a, (i, offF))) >>= iterate buildConcatStep a rem) t ≤ _
        rw [memoryCost_bind']
        have hstep_cost : memoryCost (buildConcatStep (a, (i, offF))) t ≤
            4 * (xs'[i].length + 1) := by
          unfold buildConcatStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlen_i,
            memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_pure]
          have hc1 := memoryCost_copyRange_le (a.compBase + offF) (a.tBase + (offF + i))
            xs'[i].length t
          set t1 := (Memory.spec 0).clientState t
            (copyRange ((a.compBase + offF, a.tBase + (offF + i)), xs'[i].length))
          have hc2 := memoryCost_fillRange_le (a.posColBase + (offF + i)) i (xs'[i].length + 1)
            ⟨Function.update t1.mem (a.tBase + (offF + i) + xs'[i].length) (a.N + 1 + i),
              t1.frontier⟩
          omega
        have hstep_st :
            let res := (Memory.spec 0).clientResult t (buildConcatStep (a, (i, offF)))
            let t' := (Memory.spec 0).clientState t (buildConcatStep (a, (i, offF)))
            res.1 = i + 1 ∧ res.2 = flatOffset xs' (i + 1) ∧
            (∀ addr,
              (addr < a.tBase ∨ a.tBase + (a.N + a.k) ≤ addr) →
              (addr < a.posColBase ∨ a.posColBase + (a.N + a.k) ≤ addr) →
              t'.mem addr = s.mem addr) := by
          unfold buildConcatStep; dsimp only
          rw [clientResult_bind_read, clientState_bind_read, hlen_i, hof, hoff_eq,
            clientResult_bind, clientState_bind, clientResult_bind_write, clientState_bind_write,
            clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
          refine ⟨rfl, (flatOffset_succ his).symm, fun addr h1 h2 => ?_⟩
          set t1 := (Memory.spec 0).clientState t
            (copyRange ((a.compBase + flatOffset xs' i, a.tBase + sentOffset xs' i),
              xs'[i].length))
          have hof_end : flatOffset xs' i + xs'[i].length ≤ a.N := by
            rw [← hN, ← flatOffset_length]
            have h1 := flatOffset_mono (xs := xs') (s₁ := i + 1) (s₂ := xs'.length) (by omega)
            rw [flatOffset_succ his] at h1; omega
          have ⟨_, ht1_p⟩ := copyRange_spec (src := a.compBase + flatOffset xs' i)
            (dst := a.tBase + sentOffset xs' i) (len := xs'[i].length)
            (by rcases hct with h | h <;> omega) t
          set t2 : Memory.State :=
            ⟨Function.update t1.mem (a.tBase + sentOffset xs' i + xs'[i].length) (a.N + 1 + i),
              t1.frontier⟩
          have ⟨_, ht3_p⟩ := fillRange_spec (a.posColBase + sentOffset xs' i) i
            (xs'[i].length + 1) t2
          rw [ht3_p addr (by omega)]; dsimp only [t2]
          rw [Function.update_of_ne (by omega), ht1_p addr (by omega)]
          exact hpres addr h1 h2
        have hrec := ih _ _ (by rw [hstep_st.1]; omega) (by rw [hstep_st.1]; exact hstep_st.2.1)
          hstep_st.2.2
        rw [hstep_st.1, sentOffset_succ his] at hrec
        dsimp only; omega
    simpa [sentOffset_zero] using haux a.k (0, 0) s (Nat.zero_add _) (flatOffset_zero xs').symm
      (fun _ _ _ => rfl)
  dsimp only
  unfold buildConcatProg
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  have h1 : ((Memory.spec 0).clientResult s (iterate buildConcatStep a a.k (0, 0))).1 = a.k := by
    have := hinv.1; omega
  have hsent_full : sentOffset xs' a.k = a.N + a.k := by
    rw [← hk, sentOffset_length, hN, hk]
  rw [h1, hsent_full] at hinv
  exact ⟨fun pos hpos => hinv.2.2.1 pos hpos hpos, hinv.2.2.2.1, hinv.2.2.2.2, by omega⟩

private theorem buildConcatStep_realizes :
    Realizes .exact buildConcatStep (WordEncoding.encode (α := BuildConcatArgs × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p s =>
        let a := p.1; let i := p.2.1; let offF := p.2.2
        i < a.k ∧ offF + s.mem (a.lenBase + i) ≤ a.N ∧
        offF + i + s.mem (a.lenBase + i) < a.N + a.k ∧
        Fits w (a.lenBase + a.k) ∧ Fits w (a.compBase + a.N) ∧
        Fits w (a.tBase + a.N + a.k) ∧ Fits w (a.posColBase + a.N + a.k) ∧
        Fits w (a.N + a.k + 2))
      (fun _ _ => 0) := by
  unfold buildConcatStep
  realize [copyRange_realizes, fillRange_realizes]
  all_goals
    obtain ⟨hi, hof, hot, hfl, hfc, hft, hfp, hfM⟩ := h
    first
      | exact hfl.of_le (by omega)
      | exact hfc.of_le (by omega)
      | exact hft.of_le (by omega)
      | exact hfp.of_le (by omega)

/-- Exact Word-RAM realization of `buildConcatProg`. -/
theorem buildConcatProg_realizes :
    Realizes .exact buildConcatProg (WordEncoding.encode (α := BuildConcatArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        ∃ xs' : List (List ℕ), BuildConcatDisj a ∧ xs'.length = a.k ∧
          (xs'.map List.length).sum = a.N ∧
          (∀ j (hj : j < xs'.length), s.mem (a.lenBase + j) = xs'[j].length) ∧
          Fits w (a.lenBase + a.k) ∧ Fits w (a.compBase + a.N) ∧
          Fits w (a.tBase + a.N + a.k) ∧ Fits w (a.posColBase + a.N + a.k) ∧
          Fits w (a.N + a.k + 2))
      (fun _ _ => 0) := by
  unfold buildConcatProg
  realize [buildConcatStep_realizes]
  obtain ⟨xs', hd, hk, hN, hlen, hfl, hfc, hft, hfp, hfM⟩ := h
  have hlt := hd.len_t; have hlc := hd.len_col; have hct := hd.comp_t
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × ℕ) t =>
      st.1 + rem = d.k ∧ st.2 = flatOffset xs' st.1 ∧
      (∀ addr,
        (addr < d.tBase ∨ d.tBase + (d.N + d.k) ≤ addr) →
        (addr < d.posColBase ∨ d.posColBase + (d.N + d.k) ≤ addr) → t.mem addr = s.mem addr))
    (fun rem st t ⟨hsum, hof, hpres⟩ => by
      rcases st with ⟨i, offF⟩
      dsimp only at hsum hof
      have hi : i < d.k := by omega
      have his : i < xs'.length := by omega
      have hlen_i : t.mem (d.lenBase + i) = xs'[i].length :=
        (hpres _ (by rcases hlt with h | h <;> omega) (by rcases hlc with h | h <;> omega)).trans
          (hlen i his)
      have hoff_eq : flatOffset xs' i + i = sentOffset xs' i :=
        (sentOffset_eq_flatOffset_add (by omega)).symm
      have hoff_end : sentOffset xs' i + xs'[i].length < d.N + d.k := by
        rw [← hN, ← hk, ← sentOffset_length]
        have := sentOffset_mono (xs := xs') (s₁ := i + 1) (s₂ := xs'.length) (by omega)
        rw [sentOffset_succ his] at this; omega
      have hof_end : flatOffset xs' i + xs'[i].length ≤ d.N := by
        rw [← hN, ← flatOffset_length]
        have h1 := flatOffset_mono (xs := xs') (s₁ := i + 1) (s₂ := xs'.length) (by omega)
        rw [flatOffset_succ his] at h1; omega
      refine ⟨⟨hi, by rw [hlen_i, hof]; omega, by rw [hlen_i, hof, hoff_eq]; omega,
        hfl, hfc, hft, hfp, hfM⟩, ?_⟩
      unfold buildConcatStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hlen_i, hof, hoff_eq,
        clientResult_bind, clientState_bind, clientResult_bind_write, clientState_bind_write,
        clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
      refine ⟨by omega, (flatOffset_succ his).symm, fun addr h1 h2 => ?_⟩
      set t1 := (Memory.spec 0).clientState t
        (copyRange ((d.compBase + flatOffset xs' i, d.tBase + sentOffset xs' i), xs'[i].length))
      have ⟨_, ht1_p⟩ := copyRange_spec (src := d.compBase + flatOffset xs' i)
        (dst := d.tBase + sentOffset xs' i) (len := xs'[i].length)
        (by rcases hct with h | h <;> omega) t
      set t2 : Memory.State :=
        ⟨Function.update t1.mem (d.tBase + sentOffset xs' i + xs'[i].length) (d.N + 1 + i),
          t1.frontier⟩
      have ⟨_, ht3_p⟩ := fillRange_spec (d.posColBase + sentOffset xs' i) i
        (xs'[i].length + 1) t2
      rw [ht3_p addr (by omega)]; dsimp only [t2]
      rw [Function.update_of_ne (by omega), ht1_p addr (by omega)]
      exact hpres addr h1 h2)
    ⟨Nat.zero_add _, (flatOffset_zero xs').symm, fun _ _ _ => rfl⟩

/-- Admissibility of `buildConcatProg`. -/
theorem validHistory_buildConcatProg {w : ℕ} {a : BuildConcatArgs} {xs' : List (List ℕ)}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hd : BuildConcatDisj a)
    (hk : xs'.length = a.k) (hN : (xs'.map List.length).sum = a.N)
    (hlen : ∀ j (hj : j < xs'.length), s.mem (a.lenBase + j) = xs'[j].length)
    (hl_fr : a.lenBase + a.k ≤ s.frontier) (hc_fr : a.compBase + a.N ≤ s.frontier)
    (ht_fr : a.tBase + (a.N + a.k) ≤ s.frontier)
    (hp_fr : a.posColBase + (a.N + a.k) ≤ s.frontier)
    (hfM : Fits w (a.N + a.k + 2)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (buildConcatProg a)) := by
  have hlt := hd.len_t; have hlc := hd.len_col; have hct := hd.comp_t
  have haux : ∀ rem (st : ℕ × ℕ) t, st.1 + rem = a.k → st.2 = flatOffset xs' st.1 →
      Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ addr,
        (addr < a.tBase ∨ a.tBase + (a.N + a.k) ≤ addr) →
        (addr < a.posColBase ∨ a.posColBase + (a.N + a.k) ≤ addr) → t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate buildConcatStep a rem st)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro st t hsum hof hwft hfrt hpres
      rcases st with ⟨i, offF⟩
      dsimp only at hsum hof
      have hi : i < a.k := by omega
      have his : i < xs'.length := by omega
      have hlen_i : t.mem (a.lenBase + i) = xs'[i].length :=
        (hpres _ (by rcases hlt with h | h <;> omega) (by rcases hlc with h | h <;> omega)).trans
          (hlen i his)
      have hoff_eq : flatOffset xs' i + i = sentOffset xs' i :=
        (sentOffset_eq_flatOffset_add (by omega)).symm
      have hoff_end : sentOffset xs' i + xs'[i].length < a.N + a.k := by
        rw [← hN, ← hk, ← sentOffset_length]
        have := sentOffset_mono (xs := xs') (s₁ := i + 1) (s₂ := xs'.length) (by omega)
        rw [sentOffset_succ his] at this; omega
      have hof_end : flatOffset xs' i + xs'[i].length ≤ a.N := by
        rw [← hN, ← flatOffset_length]
        have h1 := flatOffset_mono (xs := xs') (s₁ := i + 1) (s₂ := xs'.length) (by omega)
        rw [flatOffset_succ his] at h1; omega
      have hv_step : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (buildConcatStep (a, (i, offF)))) := by
        unfold buildConcatStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [hlen_i, hof, hoff_eq]
        have hv1 := validHistory_copyRange (src := a.compBase + flatOffset xs' i)
          (dst := a.tBase + sentOffset xs' i) (len := xs'[i].length)
          hwft (by omega) (by omega)
        refine validHistory_bind_step hv1 ?_
        set t1 := (Memory.spec 0).clientState t
          (copyRange ((a.compBase + flatOffset xs' i, a.tBase + sentOffset xs' i), xs'[i].length))
        have hwf1 : Memory.WellFormed w t1 := wellFormed_clientState hwft hv1
        have hfr1 : t1.frontier = s.frontier :=
          (frontier_copyRange (a.compBase + flatOffset xs' i) (a.tBase + sentOffset xs' i)
            xs'[i].length t).trans hfrt
        refine validHistory_write_bind (by rw [hfr1]; omega) (hfM.of_le (by omega)) ?_
        set t2 : Memory.State :=
          ⟨Function.update t1.mem (a.tBase + sentOffset xs' i + xs'[i].length) (a.N + 1 + i),
            t1.frontier⟩
        have hwf2 : Memory.WellFormed w t2 := by
          refine ⟨hwf1.frontier_fits, fun addr => ?_⟩
          dsimp only [t2]
          simp only [Function.update_apply]; split_ifs
          · exact hfM.of_le (by omega)
          · exact hwf1.mem_fits addr
        have hv3 := validHistory_fillRange (base := a.posColBase + sentOffset xs' i) (val := i)
          (len := xs'[i].length + 1) hwf2 (by dsimp only [t2]; rw [hfr1]; omega)
          (hfM.of_le (by omega))
        exact validHistory_bind_step hv3 (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_step ?_
      have hwft' := wellFormed_clientState hwft hv_step
      have hst :
          let res := (Memory.spec 0).clientResult t (buildConcatStep (a, (i, offF)))
          let t' := (Memory.spec 0).clientState t (buildConcatStep (a, (i, offF)))
          res.1 = i + 1 ∧ res.2 = flatOffset xs' (i + 1) ∧ t'.frontier = s.frontier ∧
          (∀ addr,
            (addr < a.tBase ∨ a.tBase + (a.N + a.k) ≤ addr) →
            (addr < a.posColBase ∨ a.posColBase + (a.N + a.k) ≤ addr) →
            t'.mem addr = s.mem addr) := by
        unfold buildConcatStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read, hlen_i, hof, hoff_eq,
          clientResult_bind, clientState_bind, clientResult_bind_write, clientState_bind_write,
          clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
        set t1 := (Memory.spec 0).clientState t
          (copyRange ((a.compBase + flatOffset xs' i, a.tBase + sentOffset xs' i), xs'[i].length))
        have ⟨_, ht1_p⟩ := copyRange_spec (src := a.compBase + flatOffset xs' i)
          (dst := a.tBase + sentOffset xs' i) (len := xs'[i].length)
          (by rcases hct with h | h <;> omega) t
        have hfr1 : t1.frontier = s.frontier := (frontier_copyRange (a.compBase + flatOffset xs' i)
          (a.tBase + sentOffset xs' i) xs'[i].length t).trans hfrt
        set t2 : Memory.State :=
          ⟨Function.update t1.mem (a.tBase + sentOffset xs' i + xs'[i].length) (a.N + 1 + i),
            t1.frontier⟩
        have ⟨_, ht3_p⟩ := fillRange_spec (a.posColBase + sentOffset xs' i) i
          (xs'[i].length + 1) t2
        have hfr3 := (frontier_fillRange (a.posColBase + sentOffset xs' i) i (xs'[i].length + 1)
          t2).trans hfr1
        refine ⟨rfl, (flatOffset_succ his).symm, hfr3, fun addr h1 h2 => ?_⟩
        rw [ht3_p addr (by omega)]; dsimp only [t2]
        rw [Function.update_of_ne (by omega), ht1_p addr (by omega)]
        exact hpres addr h1 h2
      exact ih _ _ (by rw [hst.1]; omega) (by rw [hst.1]; exact hst.2.1) hwft'
        hst.2.2.1 hst.2.2.2
  unfold buildConcatProg
  exact validHistory_bind_step (haux a.k (0, 0) s (Nat.zero_add _) (flatOffset_zero xs').symm hwf
    rfl (fun _ _ _ => rfl)) (validHistory_pure _ _ _)

/-! ## Word-RAM Helper 2: `buildLeafColProg` -/

private def buildLeafColStep (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let saB := p.1.1; let posColB := p.1.2.1; let leafColB := p.1.2.2.1; let ℓ := p.2
  let pos ← Memory.read (saB + ℓ)
  let c ← Memory.read (posColB + pos)
  Memory.write (leafColB + ℓ) c
  pure (ℓ + 1)

/-- Computes `leafCol[ℓ] = posCol[SA[ℓ]]` for `ℓ = 0 .. M - 1` in `3 * M` memory operations. -/
def buildLeafColProg (d : ℕ × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate buildLeafColStep d d.2.2.2 0
  pure ()

/-- Functional specification of `buildLeafColProg`. -/
theorem buildLeafColProg_spec {saB posColB leafColB M : ℕ} {s : Memory.State}
    (h1 : Disj saB M leafColB M) (h2 : Disj posColB M leafColB M)
    (hsa_lt : ∀ ℓ < M, s.mem (saB + ℓ) < M) :
    let s' := (Memory.spec 0).clientState s (buildLeafColProg (saB, posColB, leafColB, M))
    (∀ ℓ < M, s'.mem (leafColB + ℓ) = s.mem (posColB + s.mem (saB + ℓ))) ∧
    (∀ addr, (addr < leafColB ∨ leafColB + M ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (buildLeafColProg (saB, posColB, leafColB, M)) s ≤ 3 * M := by
  have hinv := iterate_invariant_of buildLeafColStep (saB, posColB, leafColB, M)
    (I := fun rem ℓ t => ℓ + rem = M ∧
      (∀ j < ℓ, t.mem (leafColB + j) = s.mem (posColB + s.mem (saB + j))) ∧
      (∀ addr, (addr < leafColB ∨ leafColB + M ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem ℓ t ⟨hsum, hdone, hpres, hfr⟩ => by
      have hℓ : ℓ < M := by omega
      have hsa_eq : t.mem (saB + ℓ) = s.mem (saB + ℓ) := hpres _ (by rcases h1 with h | h <;> omega)
      have hpc_eq : t.mem (posColB + s.mem (saB + ℓ)) = s.mem (posColB + s.mem (saB + ℓ)) :=
        hpres _ (by have := hsa_lt ℓ hℓ; rcases h2 with h | h <;> omega)
      unfold buildLeafColStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, hsa_eq,
        clientResult_bind_read, clientState_bind_read, hpc_eq,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      refine ⟨by omega, fun j hj => ?_, fun addr haddr => ?_, hfr⟩
      · dsimp only; by_cases hjl : j = ℓ
        · subst hjl; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega)
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := M) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of buildLeafColStep 3 (saB, posColB, leafColB, M)
    (fun _ _ => by
      unfold buildLeafColStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_write, memoryCost_pure]) M 0 s
  dsimp only
  unfold buildLeafColProg
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  have hℓ_eq :
      (Memory.spec 0).clientResult s (iterate buildLeafColStep (saB, posColB, leafColB, M) M 0) =
      M := by have := hinv.1; omega
  rw [hℓ_eq] at hinv
  exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2, by omega⟩

private theorem buildLeafColStep_realizes :
    Realizes .exact buildLeafColStep (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let saB := p.1.1; let posColB := p.1.2.1; let leafColB := p.1.2.2.1
        let M := p.1.2.2.2; let ℓ := p.2
        ℓ < M ∧ s.mem (saB + ℓ) < M ∧
        Fits w (saB + M) ∧ Fits w (posColB + M) ∧ Fits w (leafColB + M))
      (fun _ _ => 0) := by
  unfold buildLeafColStep
  realize []
  all_goals
    obtain ⟨hℓ, hsa, hf1, hf2, hf3⟩ := h
    first | exact hf1.of_le (by omega) | exact hf2.of_le (by omega) | exact hf3.of_le (by omega)

/-- Exact Word-RAM realization of `buildLeafColProg`. -/
theorem buildLeafColProg_realizes :
    Realizes .exact buildLeafColProg (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s =>
        let saB := d.1; let posColB := d.2.1; let leafColB := d.2.2.1; let M := d.2.2.2
        Disj saB M leafColB M ∧ Disj posColB M leafColB M ∧
        (∀ ℓ < M, s.mem (saB + ℓ) < M) ∧
        Fits w (saB + M) ∧ Fits w (posColB + M) ∧ Fits w (leafColB + M))
      (fun _ _ => 0) := by
  unfold buildLeafColProg
  realize [buildLeafColStep_realizes]
  obtain ⟨h1, h2, hsa_lt, hf1, hf2, hf3⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem ℓ t => ℓ + rem = d.2.2.2 ∧
      (∀ addr, (addr < d.2.2.1 ∨ d.2.2.1 + d.2.2.2 ≤ addr) → t.mem addr = s.mem addr))
    (fun rem ℓ t ⟨hsum, hpres⟩ => by
      have hℓ : ℓ < d.2.2.2 := by omega
      have hsa_eq : t.mem (d.1 + ℓ) = s.mem (d.1 + ℓ) :=
        hpres _ (by rcases h1 with h | h <;> omega)
      refine ⟨⟨hℓ, by rw [hsa_eq]; exact hsa_lt ℓ hℓ, hf1, hf2, hf3⟩, ?_⟩
      unfold buildLeafColStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      exact ⟨by omega, fun addr haddr => by
        dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr⟩)
    ⟨Nat.zero_add _, fun _ _ => rfl⟩

/-- Admissibility of `buildLeafColProg`. -/
theorem validHistory_buildLeafColProg {w saB posColB leafColB M : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h1 : Disj saB M leafColB M)
    (hsa_lt : ∀ ℓ < M, s.mem (saB + ℓ) < M)
    (hsa_fr : saB + M ≤ s.frontier) (hpc_fr : posColB + M ≤ s.frontier)
    (hlc_fr : leafColB + M ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildLeafColProg (saB, posColB, leafColB, M))) := by
  have haux : ∀ rem ℓ t, ℓ + rem = M → Memory.WellFormed w t → t.frontier = s.frontier →
      (∀ addr, (addr < leafColB ∨ leafColB + M ≤ addr) → t.mem addr = s.mem addr) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate buildLeafColStep (saB, posColB, leafColB, M) rem ℓ)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro ℓ t hsum hwft hfrt hpres
      have hℓ : ℓ < M := by omega
      have hsa_eq : t.mem (saB + ℓ) = s.mem (saB + ℓ) :=
        hpres _ (by rcases h1 with h | h <;> omega)
      have hv_step : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (buildLeafColStep ((saB, posColB, leafColB, M), ℓ))) := by
        unfold buildLeafColStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        rw [hsa_eq]
        refine validHistory_read_bind (by have := hsa_lt ℓ hℓ; omega) ?_
        exact validHistory_write_bind (by omega) (hwft.mem_fits _) (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_step ?_
      have hwft' := wellFormed_clientState hwft hv_step
      unfold buildLeafColStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read,
        clientResult_bind_read, clientState_bind_read,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      exact ih (ℓ + 1) _ (by omega) hwft' hfrt fun addr haddr => by
        dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
  unfold buildLeafColProg
  exact validHistory_bind_step (haux M 0 s (Nat.zero_add _) hwf rfl (fun _ _ => rfl))
    (validHistory_pure _ _ _)

/-! ## Word-RAM Helper 3: `scoreRunsProg` -/

/-- Arguments for `scoreRunsProg`. -/
@[ext] structure ScoreRunsArgs where
  /-- Base address of run start-position array `outL[0..count)`. -/
  outLBase : ℕ
  /-- Base address of run end-position array `outR[0..count)`. -/
  outRBase : ℕ
  /-- Base address of run minimal-period array `outP[0..count)`. -/
  outPBase : ℕ
  /-- Base address of inverse suffix array `rank[0..M)`. -/
  rkBase : ℕ
  /-- Base address of per-leaf nearest good ancestor depth array `leafGood[0..M)`. -/
  leafGoodBase : ℕ
  /-- Number of emitted runs to score. -/
  count : ℕ

/-- Tuple encoding of `ScoreRunsArgs` for `WordEncoding`. -/
@[expose] def ScoreRunsArgs.equiv : ScoreRunsArgs ≃ (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) where
  toFun a := ((a.outLBase, a.outRBase, a.outPBase), (a.rkBase, a.leafGoodBase, a.count))
  invFun := fun ((l, r, p), (rk, lg, c)) => ⟨l, r, p, rk, lg, c⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ScoreRunsArgs := .ofEquiv ScoreRunsArgs.equiv

private def scoreOneRun (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let len := d.1.1; let p := d.1.2; let g := d.2.1; let best := d.2.2
  if len ≤ g then progMax (best, len)
  else if 2 * p ≤ g then progMax (best, g)
  else pure best

private theorem clientResult_scoreOneRun (len p g best : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (scoreOneRun ((len, p), (g, best))) =
      max best (if len ≤ g then len else if 2 * p ≤ g then g else 0) := by
  unfold scoreOneRun; dsimp only; split_ifs
  · exact clientResult_progMax _ _ _
  · exact clientResult_progMax _ _ _
  · rw [clientResult_pure, Nat.max_zero]

private theorem clientState_scoreOneRun (len p g best : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (scoreOneRun ((len, p), (g, best))) = s := by
  unfold scoreOneRun; dsimp only; split_ifs
  · exact clientState_progMax _ _ _
  · exact clientState_progMax _ _ _
  · exact clientState_pure _ _

private theorem memoryCost_scoreOneRun (len p g best : ℕ) (s : Memory.State) :
    memoryCost (scoreOneRun ((len, p), (g, best))) s = 0 := by
  unfold scoreOneRun; dsimp only; split_ifs
  · exact memoryCost_progMax _ _ _
  · exact memoryCost_progMax _ _ _
  · exact memoryCost_pure _ _

private theorem scoreOneRun_realizes :
    Realizes .exact scoreOneRun (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (2 * d.1.2 + 2)) (fun _ _ => 0) := by
  unfold scoreOneRun
  realize [progMax_realizes]
  all_goals exact h.of_le (by omega)

private theorem validHistory_scoreOneRun (w len p g best : ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (scoreOneRun ((len, p), (g, best)))) := by
  unfold scoreOneRun; dsimp only
  exact validHistory_ite (fun _ => validHistory_progMax w _ _ _) fun _ =>
    validHistory_ite (fun _ => validHistory_progMax w _ _ _) fun _ => validHistory_pure _ _ _

private def scoreRunsStep (p : ScoreRunsArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := p.1; let idx := p.2.1; let best := p.2.2
  let l ← Memory.read (a.outLBase + idx)
  let r ← Memory.read (a.outRBase + idx)
  let per ← Memory.read (a.outPBase + idx)
  let rk ← Memory.read (a.rkBase + l)
  let g ← Memory.read (a.leafGoodBase + rk)
  let best' ← scoreOneRun ((r - l + 1, per), (g, best))
  pure (idx + 1, best')

/-- Scans `idx = 0 .. a.count - 1` and returns the maximum Algorithm-2 score over all emitted
runs in `5 * a.count` memory operations (read-only). -/
def scoreRunsProg (a : ScoreRunsArgs) : Memory.Prog ℕ := do
  let res ← iterate scoreRunsStep a a.count (0, 0)
  pure res.2

/-- Pure score formula matching Algorithm 2 (`alg2RunScore`) on a run triple `(l, r, p)` with
nearest good ancestor depth `g`. -/
@[expose] def runScoreVal (l r p g : ℕ) : ℕ :=
  if r - l + 1 ≤ g then r - l + 1 else if 2 * p ≤ g then g else 0

/-- Case split for a positive `runScoreVal`: either the full run is good (`r - l + 1 ≤ g`), or a
proper prefix of length `g ≥ 2 * p` is good. -/
theorem runScoreVal_pos_cases {l r p g : ℕ} (h : 0 < runScoreVal l r p g) :
    (r - l + 1 ≤ g ∧ runScoreVal l r p g = r - l + 1) ∨
      (g < r - l + 1 ∧ 2 * p ≤ g ∧ runScoreVal l r p g = g) := by
  unfold runScoreVal at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨by omega, h2, rfl⟩
  · omega

/-- Lower bound: any value `v` satisfying `2 * p ≤ v`, `v ≤ g`, and `v ≤ r - l + 1` is at most
`runScoreVal l r p g`. -/
theorem le_runScoreVal_of_bounds {l r p g v : ℕ}
    (hv1 : 2 * p ≤ v) (hv2 : v ≤ g) (hv3 : v ≤ r - l + 1) :
    v ≤ runScoreVal l r p g := by
  unfold runScoreVal
  split_ifs <;> omega

private theorem scoreRunsStep_exec (a : ScoreRunsArgs) (idx best : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (scoreRunsStep (a, (idx, best))) =
      (idx + 1, max best (runScoreVal (t.mem (a.outLBase + idx)) (t.mem (a.outRBase + idx))
        (t.mem (a.outPBase + idx))
        (t.mem (a.leafGoodBase + t.mem (a.rkBase + t.mem (a.outLBase + idx)))))) ∧
    (Memory.spec 0).clientState t (scoreRunsStep (a, (idx, best))) = t := by
  unfold scoreRunsStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind, clientState_bind, clientResult_scoreOneRun, clientState_scoreOneRun,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Functional specification of `scoreRunsProg`. -/
theorem scoreRunsProg_spec (a : ScoreRunsArgs) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (scoreRunsProg a)
    (∀ idx < a.count,
      runScoreVal (s.mem (a.outLBase + idx)) (s.mem (a.outRBase + idx)) (s.mem (a.outPBase + idx))
        (s.mem (a.leafGoodBase + s.mem (a.rkBase + s.mem (a.outLBase + idx)))) ≤ res) ∧
    (0 < res → ∃ idx < a.count,
      runScoreVal (s.mem (a.outLBase + idx)) (s.mem (a.outRBase + idx)) (s.mem (a.outPBase + idx))
        (s.mem (a.leafGoodBase + s.mem (a.rkBase + s.mem (a.outLBase + idx)))) = res) ∧
    (Memory.spec 0).clientState s (scoreRunsProg a) = s ∧
    memoryCost (scoreRunsProg a) s ≤ 5 * a.count := by
  have hinv := iterate_invariant_of scoreRunsStep a
    (I := fun rem (st : ℕ × ℕ) t => st.1 + rem = a.count ∧ t = s ∧
      (∀ idx < st.1,
        runScoreVal (s.mem (a.outLBase + idx)) (s.mem (a.outRBase + idx))
          (s.mem (a.outPBase + idx))
          (s.mem (a.leafGoodBase + s.mem (a.rkBase + s.mem (a.outLBase + idx)))) ≤ st.2) ∧
      (0 < st.2 → ∃ idx < st.1,
        runScoreVal (s.mem (a.outLBase + idx)) (s.mem (a.outRBase + idx))
          (s.mem (a.outPBase + idx))
          (s.mem (a.leafGoodBase + s.mem (a.rkBase + s.mem (a.outLBase + idx)))) = st.2))
    (fun rem st t ⟨hsum, hts, hle, hwit⟩ => by
      subst hts; rcases st with ⟨idx, best⟩
      have ⟨hres, hst⟩ := scoreRunsStep_exec a idx best t
      rw [hres, hst]
      set sc := runScoreVal (t.mem (a.outLBase + idx)) (t.mem (a.outRBase + idx))
        (t.mem (a.outPBase + idx))
        (t.mem (a.leafGoodBase + t.mem (a.rkBase + t.mem (a.outLBase + idx))))
      refine ⟨by omega, rfl, fun j hj => ?_, fun hpos => ?_⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
        · exact le_max_right best sc
        · exact le_trans (hle j hlt) (le_max_left best sc)
      · dsimp only at hpos ⊢
        change 0 < max best sc at hpos
        change ∃ idx_1 < idx + 1, _ = max best sc
        rcases le_total best sc with h | h
        · rw [max_eq_right h]; exact ⟨idx, Nat.lt_succ_self _, rfl⟩
        · rw [max_eq_left h] at hpos ⊢
          obtain ⟨j, hj, heq⟩ := hwit hpos
          exact ⟨j, by omega, heq⟩)
    (n := a.count) (a := (0, 0)) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (by omega)⟩
  have hcost := memoryCost_iterate_le_of scoreRunsStep 5 a
    (fun _ _ => by
      unfold scoreRunsStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientState_read,
        memoryCost_bind', memoryCost_scoreOneRun, clientState_scoreOneRun,
        memoryCost_pure]) a.count (0, 0) s
  dsimp only
  unfold scoreRunsProg
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure,
    memoryCost_bind', memoryCost_pure]
  have h1 : ((Memory.spec 0).clientResult s (iterate scoreRunsStep a a.count (0, 0))).1 =
      a.count := by have := hinv.1; omega
  rw [h1] at hinv
  exact ⟨hinv.2.2.1, hinv.2.2.2, hinv.2.1, by omega⟩

private theorem scoreRunsStep_realizes :
    Realizes .exact scoreRunsStep (WordEncoding.encode (α := ScoreRunsArgs × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p s =>
        let a := p.1; let idx := p.2.1
        idx < a.count ∧
        s.mem (a.outLBase + idx) ≤ s.mem (a.outRBase + idx) ∧
        Fits w (a.outLBase + a.count) ∧ Fits w (a.outRBase + a.count) ∧
        Fits w (a.outPBase + a.count) ∧
        Fits w (a.rkBase + s.mem (a.outLBase + idx) + 1) ∧
        Fits w (a.leafGoodBase + s.mem (a.rkBase + s.mem (a.outLBase + idx)) + 1) ∧
        Fits w (s.mem (a.outRBase + idx) + 1) ∧
        Fits w (2 * s.mem (a.outPBase + idx) + 2))
      (fun _ _ => 0) := by
  unfold scoreRunsStep
  realize [scoreOneRun_realizes]
  all_goals
    obtain ⟨hidx, hlr, hfoL, hfoR, hfoP, hfrk, hflg, hfr, hfp⟩ := h
    first
      | exact hfoL.of_le (by omega) | exact hfoR.of_le (by omega)
      | exact hfoP.of_le (by omega) | exact hfrk.of_le (by omega)
      | exact hflg.of_le (by omega) | exact hfr.of_le (by omega)
      | exact hfp | omega

/-- Exact Word-RAM realization of `scoreRunsProg`. -/
theorem scoreRunsProg_realizes :
    Realizes .exact scoreRunsProg (WordEncoding.encode (α := ScoreRunsArgs))
      (WordEncoding.encode (α := ℕ))
      (fun w a s =>
        (∀ idx < a.count,
          s.mem (a.outLBase + idx) ≤ s.mem (a.outRBase + idx) ∧
          Fits w (a.rkBase + s.mem (a.outLBase + idx) + 1) ∧
          Fits w (a.leafGoodBase + s.mem (a.rkBase + s.mem (a.outLBase + idx)) + 1) ∧
          Fits w (s.mem (a.outRBase + idx) + 1) ∧
          Fits w (2 * s.mem (a.outPBase + idx) + 2)) ∧
        Fits w (a.outLBase + a.count) ∧ Fits w (a.outRBase + a.count) ∧
        Fits w (a.outPBase + a.count))
      (fun _ _ => 0) := by
  unfold scoreRunsProg
  realize [scoreRunsStep_realizes]
  obtain ⟨hall, hfoL, hfoR, hfoP⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × ℕ) t => st.1 + rem = d.count ∧ t = s)
    (fun rem st t ⟨hsum, hts⟩ => by
      subst hts; rcases st with ⟨idx, best⟩
      have hidx : idx < d.count := by omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := hall idx hidx
      refine ⟨⟨hidx, h1, hfoL, hfoR, hfoP, h2, h3, h4, h5⟩, ?_⟩
      have ⟨hres, hst⟩ := scoreRunsStep_exec d idx best t
      rw [hres, hst]
      exact ⟨by omega, rfl⟩)
    ⟨Nat.zero_add _, rfl⟩

/-- Admissibility of `scoreRunsProg`. -/
theorem validHistory_scoreRunsProg {w : ℕ} {a : ScoreRunsArgs} {s : Memory.State}
    (hoL : a.outLBase + a.count ≤ s.frontier) (hoR : a.outRBase + a.count ≤ s.frontier)
    (hoP : a.outPBase + a.count ≤ s.frontier)
    (hall : ∀ idx < a.count,
      a.rkBase + s.mem (a.outLBase + idx) < s.frontier ∧
      a.leafGoodBase + s.mem (a.rkBase + s.mem (a.outLBase + idx)) < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (scoreRunsProg a)) := by
  have haux : ∀ rem (st : ℕ × ℕ), st.1 + rem = a.count →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate scoreRunsStep a rem st)) := by
    intro rem; induction rem with
    | zero => intro _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro st hsum; rcases st with ⟨idx, best⟩
      have hidx : idx < a.count := by omega
      obtain ⟨hrk, hlg⟩ := hall idx hidx
      have hv_step : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (scoreRunsStep (a, (idx, best)))) := by
        unfold scoreRunsStep; dsimp only
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_read_bind hrk
            (validHistory_read_bind hlg ?_))))
        exact validHistory_bind_step (validHistory_scoreOneRun w _ _ _ _ _)
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hv_step ?_
      have ⟨hres, hst⟩ := scoreRunsStep_exec a idx best s
      rw [hres, hst]
      exact ih _ (by omega)
  unfold scoreRunsProg
  exact validHistory_bind_step (haux a.count (0, 0) (Nat.zero_add _)) (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
