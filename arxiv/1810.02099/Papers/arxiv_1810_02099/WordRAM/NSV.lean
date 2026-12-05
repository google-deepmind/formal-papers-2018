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

public import Papers.arxiv_1810_02099.WordRAM.RunsMath
public import Papers.arxiv_1810_02099.WordRAM.RMQBuild

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time NSV Monotone Stack, `O(1)` LCE Query, and String Transforms on the Word RAM

Provides the four Word-RAM building blocks for linear-time Bannai et al. runs extraction
(`WordRAM/Runs.lean`):

1. **`nsvProg`**: single-loop right-to-left monotone stack computing nearest smaller values to the
   right (`NSV`) of an array `arrBase[0..n)` in `≤ 10 * n` memory operations (`2 * n` local work).
2. **`lceQueryProg`**: `O(1)` longest common extension query (`≤ 25` ops, `0` local work) using
   an inverse suffix array `rankBase`, `lcpBase`, and a Fischer–Heun `RMQMeta` over `lcp[1..n-1]`.
3. **`buildRevProg`**: copies `srcBase[0..n)` in reverse order to `dstBase[0..n)` (`≤ 2 * n` ops).
4. **`buildDualProg`**: writes `K - srcBase[k]` to `dstBase[k]` for `k < n` (`≤ 2 * n` ops).
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Nearest Smaller Value to the Right (`nsvProg`) -/

/-- Disjointness of the three `n`-word arrays used by `nsvProg`. -/
@[expose] def NsvDisj (arrBase n nsvBase stkBase : ℕ) : Prop :=
  (arrBase + n ≤ nsvBase ∨ nsvBase + n ≤ arrBase) ∧
  (arrBase + n ≤ stkBase ∨ stkBase + n ≤ arrBase) ∧
  (nsvBase + n ≤ stkBase ∨ stkBase + n ≤ nsvBase)

private def nsvStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let arrBase := p.1.1.1
  let n := p.1.1.2
  let nsvBase := p.1.2.1
  let stkBase := p.1.2.2
  let rem := p.2.1
  let top := p.2.2
  if top = 0 then do
    Memory.write (nsvBase + (rem - 1)) n
    Memory.write (stkBase + 0) (rem - 1)
    pure (rem - 1, 1)
  else do
    let j ← Memory.read (stkBase + (top - 1))
    let aj ← Memory.read (arrBase + j)
    let ai ← Memory.read (arrBase + (rem - 1))
    if ai ≤ aj then
      pure (rem, top - 1)
    else do
      Memory.write (nsvBase + (rem - 1)) j
      Memory.write (stkBase + top) (rem - 1)
      pure (rem - 1, top + 1)

/-- Single-loop right-to-left monotone stack computing, for each `i < n`, the smallest `j ∈ (i, n)`
with `arr[j] < arr[i]` (or `n` if none exists). -/
def nsvProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let _ ← boundedWhile (fun _ (st : ℕ × ℕ) => st.1 ≠ 0) nsvStep d (2 * d.1.2) (d.1.2, 0)
  pure ()

private structure NsvInv (arrBase n nsvBase stkBase : ℕ) (s0 : Memory.State)
    (st : ℕ × ℕ) (t : Memory.State) : Prop where
  rem_le : st.1 ≤ n
  top_le : st.2 ≤ n - st.1
  stk_bounds : ∀ k < st.2, st.1 ≤ t.mem (stkBase + k) ∧ t.mem (stkBase + k) < n
  stk_dec : ∀ k, k + 1 < st.2 → t.mem (stkBase + (k + 1)) < t.mem (stkBase + k)
  gap_dom : ∀ k < st.2, ∀ u,
    t.mem (stkBase + k) < u →
    u < (if k = 0 then n else t.mem (stkBase + (k - 1))) →
    s0.mem (arrBase + t.mem (stkBase + k)) ≤ s0.mem (arrBase + u)
  front_dom : 0 < st.1 → ∀ u, st.1 ≤ u →
    u < (if st.2 = 0 then n else t.mem (stkBase + (st.2 - 1))) →
    s0.mem (arrBase + (st.1 - 1)) ≤ s0.mem (arrBase + u)
  done_nsv : ∀ i, st.1 ≤ i → i < n →
    let j := t.mem (nsvBase + i)
    i < j ∧ j ≤ n ∧
    (j = n ∨ s0.mem (arrBase + j) < s0.mem (arrBase + i)) ∧
    (∀ u, i < u → u < j → s0.mem (arrBase + i) ≤ s0.mem (arrBase + u))
  pres : ∀ addr, (addr < nsvBase ∨ nsvBase + n ≤ addr) →
    (addr < stkBase ∨ stkBase + n ≤ addr) → t.mem addr = s0.mem addr
  frontier : t.frontier = s0.frontier

private theorem nsvInv_init {arrBase n nsvBase stkBase : ℕ} {s0 : Memory.State} :
    NsvInv arrBase n nsvBase stkBase s0 (n, 0) s0 :=
  ⟨le_rfl, by omega, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ h1 h2 => by dsimp only at h1 h2; simp only [↓reduceIte] at h2; omega,
    fun _ h1 h2 => by omega, fun _ _ _ => rfl, rfl⟩

private theorem nsvStep_pres {arrBase n nsvBase stkBase : ℕ} {s0 t : Memory.State} {st : ℕ × ℕ}
    (hdisj : NsvDisj arrBase n nsvBase stkBase)
    (hinv : NsvInv arrBase n nsvBase stkBase s0 st t) (hrem : st.1 ≠ 0) :
    let d := ((arrBase, n), (nsvBase, stkBase))
    let st' := (Memory.spec 0).clientResult t (nsvStep (d, st))
    let t' := (Memory.spec 0).clientState t (nsvStep (d, st))
    NsvInv arrBase n nsvBase stkBase s0 st' t' ∧
    2 * st'.1 + st'.2 + 1 = 2 * st.1 + st.2 ∧
    memoryCost (nsvStep (d, st)) t ≤ 5 := by
  rcases st with ⟨rem, top⟩
  have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem
  have hrem_le : rem ≤ n := hinv.rem_le
  have htop_le : top ≤ n - rem := hinv.top_le
  have hdisj_an := hdisj.1; have hdisj_as := hdisj.2.1; have hdisj_ns := hdisj.2.2
  have harr_eq : ∀ k < n, t.mem (arrBase + k) = s0.mem (arrBase + k) := fun k hk =>
    hinv.pres (arrBase + k) (by rcases hdisj_an with h | h <;> omega)
      (by rcases hdisj_as with h | h <;> omega)
  dsimp only
  unfold nsvStep; dsimp only
  by_cases htop0 : top = 0
  · subst htop0
    rw [ite_eq_left rfl, clientResult_bind_write, clientState_bind_write,
      clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
    have hcost : memoryCost (do
        Memory.write (nsvBase + (rem - 1)) n
        Memory.write (stkBase + 0) (rem - 1)
        pure (rem - 1, 1)) t ≤ 5 := by
      rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
        memoryCost_write, memoryCost_pure]; omega
    refine ⟨?_, by omega, hcost⟩
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hinv.frontier⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      dsimp only; rw [Nat.add_zero, Function.update_self]; omega
    · intro k hk; omega
    · intro k hk u hu1 hu2
      have hk0 : k = 0 := by omega
      subst hk0
      dsimp only at hu1 hu2 ⊢
      rw [Nat.add_zero, Function.update_self] at hu1 ⊢
      simp only [↓reduceIte] at hu2
      exact hinv.front_dom hrem_pos u (by omega) (by simpa only [↓reduceIte] using hu2)
    · intro _ u hu1 hu2
      dsimp only at hu2
      rw [Nat.sub_self, Nat.add_zero, Function.update_self] at hu2
      simp only [Nat.one_ne_zero, ↓reduceIte] at hu2; omega
    · intro i hi1 hi2
      dsimp only
      rw [Function.update_of_ne (by rcases hdisj_ns with h | h <;> omega)]
      by_cases hi_eq : i = rem - 1
      · subst hi_eq
        rw [Function.update_self]
        refine ⟨by omega, le_rfl, Or.inl rfl, fun u hu1 hu2 => ?_⟩
        exact hinv.front_dom hrem_pos u (by omega) (by simpa only [↓reduceIte] using hu2)
      · rw [Function.update_of_ne (by omega)]
        exact hinv.done_nsv i (by omega) hi2
    · intro addr h1 h2
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hinv.pres addr h1 h2
  · rw [ite_eq_right htop0, clientResult_bind_read, clientState_bind_read,
      clientResult_bind_read, clientState_bind_read, clientResult_bind_read, clientState_bind_read]
    set j := t.mem (stkBase + (top - 1))
    have ⟨hj_ge, hj_lt⟩ := hinv.stk_bounds (top - 1) (by omega)
    have htj : t.mem (arrBase + j) = s0.mem (arrBase + j) := harr_eq j hj_lt
    have hti : t.mem (arrBase + (rem - 1)) = s0.mem (arrBase + (rem - 1)) :=
      harr_eq (rem - 1) (by omega)
    by_cases hcmp : t.mem (arrBase + (rem - 1)) ≤ t.mem (arrBase + j)
    · rw [ite_eq_left hcmp, clientResult_pure, clientState_pure]
      have hcost : memoryCost (do
          let j ← Memory.read (stkBase + (top - 1))
          let aj ← Memory.read (arrBase + j)
          let ai ← Memory.read (arrBase + (rem - 1))
          if ai ≤ aj then pure (rem, top - 1)
          else do
            Memory.write (nsvBase + (rem - 1)) j
            Memory.write (stkBase + top) (rem - 1)
            pure (rem - 1, top + 1)) t ≤ 5 := by
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          ite_eq_left hcmp, memoryCost_pure]; omega
      refine ⟨?_, by omega, hcost⟩
      refine ⟨hrem_le, by omega, fun k hk => hinv.stk_bounds k (by omega),
        fun k hk => hinv.stk_dec k (by omega),
        fun k hk => hinv.gap_dom k (by omega), ?_, hinv.done_nsv, hinv.pres, hinv.frontier⟩
      intro _ u hu1 hu2
      by_cases huj : u < j
      · exact hinv.front_dom hrem_pos u hu1 (by simp only [htop0, ↓reduceIte]; exact huj)
      · by_cases hueq : u = j
        · subst hueq; rw [← hti, ← htj]; exact hcmp
        · have hgap := hinv.gap_dom (top - 1) (by omega) u (by omega) (by
            by_cases ht1 : top - 1 = 0
            · simp only [ht1, ↓reduceIte] at hu2 ⊢; exact hu2
            · simp only [ht1, ↓reduceIte] at hu2 ⊢; exact hu2)
          rw [hti, htj] at hcmp
          exact le_trans hcmp hgap
    · rw [ite_eq_right hcmp, clientResult_bind_write, clientState_bind_write,
        clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      have hcost : memoryCost (do
          let j ← Memory.read (stkBase + (top - 1))
          let aj ← Memory.read (arrBase + j)
          let ai ← Memory.read (arrBase + (rem - 1))
          if ai ≤ aj then pure (rem, top - 1)
          else do
            Memory.write (nsvBase + (rem - 1)) j
            Memory.write (stkBase + top) (rem - 1)
            pure (rem - 1, top + 1)) t ≤ 5 := by
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          ite_eq_right hcmp, memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      refine ⟨?_, by omega, hcost⟩
      have hupd_stk : ∀ k < top,
          (Function.update (Function.update t.mem (nsvBase + (rem - 1)) j) (stkBase + top)
            (rem - 1)) (stkBase + k) = t.mem (stkBase + k) := fun k hk => by
        rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases hdisj_ns with h | h <;> omega)]
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hinv.frontier⟩
      · intro k hk
        dsimp only
        by_cases hkt : k = top
        · subst hkt; rw [Function.update_self]; omega
        · rw [hupd_stk k (by omega)]
          have := hinv.stk_bounds k (by omega); omega
      · intro k hk
        dsimp only
        by_cases hkt : k + 1 = top
        · rw [hkt, Function.update_self, hupd_stk k (by omega)]
          have hk_eq : k = top - 1 := by omega
          rw [hk_eq]; omega
        · rw [hupd_stk (k + 1) (by omega), hupd_stk k (by omega)]
          exact hinv.stk_dec k (by omega)
      · intro k hk u hu1 hu2
        dsimp only at hu1 hu2 ⊢
        by_cases hkt : k = top
        · subst hkt
          rw [Function.update_self] at hu1 ⊢
          simp only [htop0, ↓reduceIte] at hu2
          rw [hupd_stk (k - 1) (by omega)] at hu2
          exact hinv.front_dom hrem_pos u (by omega) (by simp only [htop0, ↓reduceIte]; exact hu2)
        · rw [hupd_stk k (by omega)] at hu1 ⊢
          have hhi : (if k = 0 then n else
              (Function.update (Function.update t.mem (nsvBase + (rem - 1)) j) (stkBase + top)
                (rem - 1)) (stkBase + (k - 1))) =
              (if k = 0 then n else t.mem (stkBase + (k - 1))) := by
            split_ifs with hk0
            · rfl
            · exact hupd_stk (k - 1) (by omega)
          rw [hhi] at hu2
          exact hinv.gap_dom k (by omega) u hu1 hu2
      · intro _ u hu1 hu2
        dsimp only at hu2
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hu2
        rw [Function.update_self] at hu2; omega
      · intro i hi1 hi2
        dsimp only
        rw [Function.update_of_ne (by rcases hdisj_ns with h | h <;> omega)]
        by_cases hi_eq : i = rem - 1
        · subst hi_eq
          rw [Function.update_self]
          rw [hti, htj] at hcmp
          refine ⟨by omega, by omega, Or.inr (by omega), fun u hu1 hu2 => ?_⟩
          exact hinv.front_dom hrem_pos u (by omega) (by simp only [htop0, ↓reduceIte]; exact hu2)
        · rw [Function.update_of_ne (by omega)]
          exact hinv.done_nsv i (by omega) hi2
      · intro addr h1 h2
        dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hinv.pres addr h1 h2

/-- Functional specification, frame preservation, and `≤ 10 * n` memory-cost bound of `nsvProg`. -/
theorem nsvProg_spec {arrBase n nsvBase stkBase : ℕ} {s : Memory.State}
    (hdisj : NsvDisj arrBase n nsvBase stkBase) :
    let prog := nsvProg ((arrBase, n), (nsvBase, stkBase))
    let s' := (Memory.spec 0).clientState s prog
    (∀ i < n,
      let j := s'.mem (nsvBase + i)
      i < j ∧ j ≤ n ∧
      (j = n ∨ s.mem (arrBase + j) < s.mem (arrBase + i)) ∧
      (∀ u, i < u → u < j → s.mem (arrBase + i) ≤ s.mem (arrBase + u))) ∧
    (∀ addr, (addr < nsvBase ∨ nsvBase + n ≤ addr) →
      (addr < stkBase ∨ stkBase + n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 10 * n := by
  let d := ((arrBase, n), (nsvBase, stkBase))
  let g : ((ℕ × ℕ) × (ℕ × ℕ)) → (ℕ × ℕ) → Prop := fun _ st => st.1 ≠ 0
  have hinv := boundedWhile_invariant_of g nsvStep d (NsvInv arrBase n nsvBase stkBase s)
    (fun st t hi hg => (nsvStep_pres hdisj hi hg).1) (2 * n) (n, 0) s nsvInv_init
  have hstop := boundedWhile_stops_of_measure g nsvStep d (NsvInv arrBase n nsvBase stkBase s)
    (fun st _ => 2 * st.1 + st.2) (fun st _ _ hr => by dsimp only [g]; omega)
    (fun st t hi hg => by
      have hp := nsvStep_pres hdisj hi hg
      dsimp only [d] at hp ⊢
      exact ⟨hp.1, by omega⟩) (fuel := 2 * n) nsvInv_init (by omega)
  have hrem0 :
      ((Memory.spec 0).clientResult s (boundedWhile g nsvStep d (2 * n) (n, 0))).1 = 0 := by
    dsimp only [g, d] at hstop ⊢; omega
  have hcost := memoryCost_boundedWhile_le_potential g nsvStep d
    (NsvInv arrBase n nsvBase stkBase s) (fun st _ => 5 * (2 * st.1 + st.2))
    (fun st t hi hg => by
      have hp := nsvStep_pres hdisj hi hg
      dsimp only [d] at hp ⊢
      exact ⟨hp.1, by omega⟩) (2 * n) (n, 0) s nsvInv_init
  dsimp only
  unfold nsvProg; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  dsimp only [g, d] at hcost
  refine ⟨fun i hi => hinv.done_nsv i (by omega) hi, hinv.pres, hinv.frontier, by omega⟩

/-- Bridge from `nsvProg` on an inverse suffix array `rank` to `nsvLt x i`. -/
theorem nsv_eq_nsvLt_of_rank {x sa : List ℕ} {rank : ℕ → ℕ} {i j : ℕ}
    (hsa : IsSuffixArray x sa) (hrank : ∀ r (hr : r < sa.length), rank (sa[r]) = r)
    (hi : i < x.length) (hij : i < j) (hj : j ≤ x.length)
    (hright : j = x.length ∨ rank j < rank i)
    (hmid : ∀ u, i < u → u < j → rank i ≤ rank u) :
    j = nsvLt x i := by
  have hsal : sa.length = x.length := hsa.length_eq
  have hget : ∀ p < x.length, ∃ r, ∃ (hr : r < sa.length), sa[r] = p ∧ rank p = r := fun p hp => by
    obtain ⟨r, hr, hsr⟩ := hsa.exists_getElem_eq hp
    exact ⟨r, hr, hsr, by simpa [hsr] using hrank r hr⟩
  symm
  rw [nsvLt_eq_iff hij hj]
  obtain ⟨ri, hri, hsi, hri_eq⟩ := hget i hi
  refine ⟨?_, fun t hit htj hlt => ?_⟩
  · by_cases hjn : j = x.length
    · exact Or.inl hjn
    · right
      have hlt_rk : rank j < rank i := hright.resolve_left hjn
      obtain ⟨rj, hrj, hsj, hrj_eq⟩ := hget j (by omega)
      rw [hri_eq, hrj_eq] at hlt_rk
      exact (drop_lt_iff_rank_lt hsa hri hrj hsi hsj).mpr hlt_rk
  · obtain ⟨rt, hrt, hst, hrt_eq⟩ := hget t (by omega)
    have hlt_rk : rt < ri := (drop_lt_iff_rank_lt hsa hri hrt hsi hst).mp hlt
    have hle := hmid t hit htj
    rw [hri_eq, hrt_eq] at hle; omega

private theorem nsvStep_realizes :
    Realizes .exact nsvStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p s =>
        let arrBase := p.1.1.1; let n := p.1.1.2
        let nsvBase := p.1.2.1; let stkBase := p.1.2.2
        let rem := p.2.1; let top := p.2.2
        1 ≤ rem ∧ rem ≤ n ∧ top < n ∧
        (top ≠ 0 → s.mem (stkBase + (top - 1)) < n) ∧
        Fits w (arrBase + n) ∧ Fits w (nsvBase + n) ∧ Fits w (stkBase + n))
      (fun _ _ => 0) := by
  unfold nsvStep
  realize []
  all_goals
    obtain ⟨hr1, hrn, htn, hstk, hfa, hfn, hfs⟩ := h
    first | exact hfa.of_le (by omega) | exact hfn.of_le (by omega) |
      exact hfs.of_le (by omega) | omega

/-- Exact Word-RAM realization of `nsvProg` with `2 * n` local loop work. -/
theorem nsvProg_realizes :
    Realizes .exact nsvProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ =>
        let arrBase := d.1.1; let n := d.1.2
        let nsvBase := d.2.1; let stkBase := d.2.2
        NsvDisj arrBase n nsvBase stkBase ∧
        Fits w (arrBase + n) ∧ Fits w (nsvBase + n) ∧ Fits w (stkBase + n) ∧ Fits w (2 * n))
      (fun d _ => 2 * d.1.2) := by
  unfold nsvProg
  realize [nsvStep_realizes]
  all_goals
    obtain ⟨hdisj, hfa, hfn, hfs, hf2⟩ := h
    try omega
  · intro _
    rcases d with ⟨⟨arrBase, n⟩, ⟨nsvBase, stkBase⟩⟩
    refine whileSafe_of_measure_pure (fun _ (st : ℕ × ℕ) => st.1 ≠ 0) nsvStep _ w
      ((arrBase, n), (nsvBase, stkBase))
      (NsvInv arrBase n nsvBase stkBase s) (fun st _ => 2 * st.1 + st.2)
      (fun st _ _ hr => by omega)
      (fun st t hi hg => by
        have hp := nsvStep_pres hdisj hi hg
        dsimp only at hp ⊢
        refine ⟨?_, hp.1, by omega⟩
        refine ⟨by omega, hi.rem_le, by have := hi.rem_le; have := hi.top_le; omega,
          fun htop => (hi.stk_bounds (st.2 - 1) (by omega)).2, hfa, hfn, hfs⟩)
      (fuel := 2 * n) nsvInv_init (by dsimp only; omega)
  · have hwk : ∀ fuel st u,
        whileWork (fun _ (st : ℕ × ℕ) => st.1 ≠ 0) nsvStep (fun _ _ => 0) d fuel st u ≤ fuel := by
      intro fuel; induction fuel with
      | zero => intro _ _; rfl
      | succ fuel ih =>
        intro st u; unfold whileWork; split_ifs
        · have := ih ((Memory.spec 0).clientResult u (nsvStep (d, st)))
            ((Memory.spec 0).clientState u (nsvStep (d, st)))
          omega
        · omega
    exact hwk (2 * d.1.2) (d.1.2, 0) s

/-- Admissibility of `nsvProg`. -/
theorem validHistory_nsvProg {w arrBase n nsvBase stkBase : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hdisj : NsvDisj arrBase n nsvBase stkBase)
    (harr : arrBase + n ≤ s.frontier) (hnsv : nsvBase + n ≤ s.frontier)
    (hstk : stkBase + n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (nsvProg ((arrBase, n), (nsvBase, stkBase)))) := by
  let d := ((arrBase, n), (nsvBase, stkBase))
  let g : ((ℕ × ℕ) × (ℕ × ℕ)) → (ℕ × ℕ) → Prop := fun _ st => st.1 ≠ 0
  have haux : ∀ fuel st t, Memory.WellFormed w t → NsvInv arrBase n nsvBase stkBase s st t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (boundedWhile g nsvStep d fuel st)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _; exact validHistory_pure _ _ _
    | succ fuel ih =>
      intro st t hwft hinv
      unfold boundedWhile
      refine validHistory_ite (fun hg => ?_) (fun _ => validHistory_pure _ _ _)
      have hrem_pos : 0 < st.1 := Nat.pos_of_ne_zero hg
      have hrem_le : st.1 ≤ n := hinv.rem_le
      have htop_lt : st.2 < n := by have := hinv.top_le; omega
      have hfr : t.frontier = s.frontier := hinv.frontier
      have hv_step : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (nsvStep (d, st))) := by
        unfold nsvStep; dsimp only [d]
        refine validHistory_ite (fun _ => ?_) (fun htop0 => ?_)
        · exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hwft.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _))
        · have hj_lt := (hinv.stk_bounds (st.2 - 1) (by omega)).2
          refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
            (validHistory_read_bind (by omega) ?_))
          refine validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => ?_)
          exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hwft.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _))
      refine validHistory_bind_step hv_step ?_
      exact ih _ _ (wellFormed_clientState hwft hv_step) (nsvStep_pres hdisj hinv hg).1
  unfold nsvProg; dsimp only
  exact validHistory_bind_step (haux (2 * n) (n, 0) s hwf nsvInv_init) (validHistory_pure _ _ _)

/-! ## `O(1)` LCE Query via Inverse Suffix Array + RMQ (`lceQueryProg`) -/

/-- `O(1)` longest common extension query between distinct suffixes `i ≠ j` of a text `T` using its
inverse suffix array `rankBase`, `lcpBase`, and an RMQ structure `rmq` over `lcp[1..n-1]`. -/
def lceQueryProg (d : (RMQMeta × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let rmq := d.1.1
  let lcpBase := d.1.2.1
  let rankBase := d.1.2.2
  let i := d.2.1
  let j := d.2.2
  let ri ← Memory.read (rankBase + i)
  let rj ← Memory.read (rankBase + j)
  let lo ← progMin (ri, rj)
  let hi ← progMax (ri, rj)
  let k ← rmqQueryProg (rmq, lo, hi - 1)
  Memory.read (lcpBase + 1 + k)

/-- `lceQueryProg` is read-only and preserves memory state. -/
theorem clientState_lceQueryProg (d : (RMQMeta × ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (lceQueryProg d) = s := by
  unfold lceQueryProg; dsimp only
  rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_progMin,
    clientState_bind, clientState_progMax, clientState_bind, clientState_rmqQueryProg,
    clientState_read]

/-- Constant memory-cost bound (`≤ 25` ops) of `lceQueryProg`. -/
theorem memoryCost_lceQueryProg_le (d : (RMQMeta × ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (lceQueryProg d) s ≤ 25 := by
  unfold lceQueryProg; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind', memoryCost_read,
    clientState_read, memoryCost_bind', memoryCost_progMin, clientState_progMin,
    memoryCost_bind', memoryCost_progMax, clientState_progMax,
    memoryCost_bind', clientState_rmqQueryProg, memoryCost_read]
  have hq := memoryCost_rmqQueryProg_le
    (d.1.1,
      (Memory.spec 0).clientResult s
        (progMin ((Memory.spec 0).clientResult s (Memory.read (d.1.2.2 + d.2.1)),
          (Memory.spec 0).clientResult s (Memory.read (d.1.2.2 + d.2.2)))),
      (Memory.spec 0).clientResult s
        (progMax ((Memory.spec 0).clientResult s (Memory.read (d.1.2.2 + d.2.1)),
          (Memory.spec 0).clientResult s (Memory.read (d.1.2.2 + d.2.2)))) - 1) s
  omega

/-- Functional correctness of `lceQueryProg`: returns `List.lcpLen (T.drop i) (T.drop j)` for any
distinct `i, j < T.length`. -/
theorem lceQueryProg_spec {rmq : RMQMeta} {lcpBase rankBase i j : ℕ} {T sa : List ℕ}
    {s : Memory.State} (hsa : IsSuffixArray T sa)
    (hrmq_v : RMQValid rmq s.mem) (hrmq_arr : rmq.arrBase = lcpBase + 1)
    (hrmq_n : rmq.n + 1 = T.length)
    (hlcp : ∀ k (hk : k < T.length),
      s.mem (lcpBase + k) = (lcpArray T sa)[k]'(by rw [length_lcpArray, hsa.length_eq]; exact hk))
    (hrank : ∀ r (hr : r < sa.length), s.mem (rankBase + sa[r]) = r)
    (hi : i < T.length) (hj : j < T.length) (hne : i ≠ j) :
    (Memory.spec 0).clientResult s (lceQueryProg ((rmq, lcpBase, rankBase), (i, j))) =
      List.lcpLen (T.drop i) (T.drop j) := by
  have hsal : sa.length = T.length := hsa.length_eq
  obtain ⟨ri, hri, hsi⟩ := hsa.exists_getElem_eq hi
  obtain ⟨rj, hrj, hsj⟩ := hsa.exists_getElem_eq hj
  have hri_m : s.mem (rankBase + i) = ri := by simpa [hsi] using hrank ri hri
  have hrj_m : s.mem (rankBase + j) = rj := by simpa [hsj] using hrank rj hrj
  have hr_ne : ri ≠ rj := fun heq => hne (by rw [← hsi, ← hsj]; congr 1)
  unfold lceQueryProg; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_progMin,
    clientState_progMin, clientResult_bind, clientResult_progMax, clientState_progMax,
    clientResult_bind, clientState_rmqQueryProg, clientResult_read, hri_m, hrj_m]
  set lo := min ri rj
  set hi' := max ri rj
  have hlt : lo < hi' := by omega
  have hhi_lt : hi' < sa.length := by omega
  have hlo_lt : lo < sa.length := by omega
  have hq := rmqQueryProg_spec hrmq_v (l := lo) (r := hi' - 1) (by omega) (by omega)
  set k := (Memory.spec 0).clientResult s (rmqQueryProg (rmq, lo, hi' - 1))
  have hk_eq : s.mem (lcpBase + 1 + k) =
      (lcpArray T sa)[k + 1]'(by rw [length_lcpArray, hsal]; have := hq.m_le; omega) := by
    rw [show lcpBase + 1 + k = lcpBase + (k + 1) by omega]
    exact hlcp (k + 1) (by have := hq.m_le; omega)
  rw [hk_eq]
  have hmin : ∀ u, lo ≤ u → ∀ (hu : u < hi'),
      (lcpArray T sa)[k + 1]'(by rw [length_lcpArray]; have := hq.m_le; omega) ≤
        (lcpArray T sa)[u + 1]'(by rw [length_lcpArray]; omega) := fun u hu1 hu2 => by
    have h1 := hq.min_le u hu1 (by omega)
    rw [hrmq_arr, show lcpBase + 1 + k = lcpBase + (k + 1) by omega,
      show lcpBase + 1 + u = lcpBase + (u + 1) by omega,
      hlcp (k + 1) (by have := hq.m_le; omega), hlcp (u + 1) (by omega)] at h1
    exact h1
  have hlcp_eq := lcpLen_drop_eq_lcpArray_rmq hsa hlo_lt hhi_lt hlt hq.le_m
    (by have := hq.m_le; omega) hmin
  rw [← hlcp_eq]
  rcases lt_or_gt_of_ne hr_ne with h1 | h2
  · have hlo_eq : lo = ri := min_eq_left (le_of_lt h1)
    have hhi_eq : hi' = rj := max_eq_right (le_of_lt h1)
    simp only [hlo_eq, hhi_eq, hsi, hsj]
  · have hlo_eq : lo = rj := min_eq_right (le_of_lt h2)
    have hhi_eq : hi' = ri := max_eq_left (le_of_lt h2)
    simp only [hlo_eq, hhi_eq, hsi, hsj]
    exact List.lcpLen_comm _ _

/-- Exact Word-RAM realization of `lceQueryProg` with zero local work. -/
theorem lceQueryProg_realizes :
    Realizes .exact lceQueryProg (WordEncoding.encode (α := (RMQMeta × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let rmq := d.1.1; let lcpBase := d.1.2.1; let rankBase := d.1.2.2
        let i := d.2.1; let j := d.2.2
        RMQValid rmq s.mem ∧ rmq.arrBase = lcpBase + 1 ∧
        i ≤ rmq.n ∧ j ≤ rmq.n ∧
        s.mem (rankBase + i) ≤ rmq.n ∧ s.mem (rankBase + j) ≤ rmq.n ∧
        s.mem (rankBase + i) ≠ s.mem (rankBase + j) ∧
        Fits w (lcpBase + 1 + rmq.n) ∧ Fits w (rankBase + rmq.n + 1) ∧
        Fits w (rmq.blkSigBase + rmq.M) ∧
        Fits w (rmq.microTblBase + rmq.S * (rmq.b * rmq.b)) ∧
        Fits w (rmq.stBase + rmq.K * rmq.M) ∧
        Fits w (rmq.logBase + rmq.M + 1) ∧
        Fits w (rmq.powBase + rmq.K) ∧
        Fits w (rmq.M * rmq.b))
      (fun _ _ => 0) := by
  unfold lceQueryProg
  realize [progMin_realizes, progMax_realizes, rmqQueryProg_realizes]
  all_goals
    obtain ⟨hv, harr, hi, hj, hri, hrj, hne, hflcp, hfrk, hfbs, hfmt, hfst, hflog, hfpow, hfmb⟩ := h
    try rw [clientState_progMin]
    try rw [clientState_progMax]
    try rw [clientResult_progMin]
    try rw [clientResult_progMax]
    try first
      | trivial
      | exact hflcp.of_le (by omega)
      | exact hfrk.of_le (by omega)
      | omega
  have hq := rmqQueryProg_spec hv (l := min (s.mem (d.1.2.2 + d.2.1)) (s.mem (d.1.2.2 + d.2.2)))
    (r := max (s.mem (d.1.2.2 + d.2.1)) (s.mem (d.1.2.2 + d.2.2)) - 1) (by omega) (by omega)
  have hle := hq.m_le
  exact hflcp.of_le (by omega)

/-- Admissibility of `lceQueryProg`. -/
theorem validHistory_lceQueryProg {w : ℕ} {rmq : RMQMeta} {lcpBase rankBase i j : ℕ}
    {s : Memory.State} (hv : RMQValid rmq s.mem)
    (hi : i ≤ rmq.n) (hj : j ≤ rmq.n)
    (hri : s.mem (rankBase + i) ≤ rmq.n) (hrj : s.mem (rankBase + j) ≤ rmq.n)
    (hne : s.mem (rankBase + i) ≠ s.mem (rankBase + j))
    (hlcp_fr : lcpBase + 1 + rmq.n ≤ s.frontier)
    (hrk_fr : rankBase + rmq.n + 1 ≤ s.frontier)
    (harr_fr : rmq.arrBase + rmq.n ≤ s.frontier)
    (hbs_fr : rmq.blkSigBase + rmq.M ≤ s.frontier)
    (hmt_fr : rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ s.frontier)
    (hst_fr : rmq.stBase + rmq.K * rmq.M ≤ s.frontier)
    (hlog_fr : rmq.logBase + rmq.M + 1 ≤ s.frontier)
    (hpow_fr : rmq.powBase + rmq.K ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lceQueryProg ((rmq, lcpBase, rankBase), (i, j)))) := by
  unfold lceQueryProg; dsimp only
  refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
  refine validHistory_bind_step (validHistory_progMin w _ _ _) ?_
  rw [clientResult_progMin, clientState_progMin]
  refine validHistory_bind_step (validHistory_progMax w _ _ _) ?_
  rw [clientResult_progMax, clientState_progMax]
  have hlo_le : min (s.mem (rankBase + i)) (s.mem (rankBase + j)) ≤
      max (s.mem (rankBase + i)) (s.mem (rankBase + j)) - 1 := by omega
  have hhi_lt : max (s.mem (rankBase + i)) (s.mem (rankBase + j)) - 1 < rmq.n := by omega
  have hv_q := validHistory_rmqQueryProg (w := w) hv hlo_le hhi_lt harr_fr hbs_fr hmt_fr hst_fr
    hlog_fr hpow_fr
  refine validHistory_bind_step hv_q ?_
  rw [clientState_rmqQueryProg]
  have hq := rmqQueryProg_spec hv hlo_le hhi_lt
  have hle := hq.m_le
  exact validHistory_read (by omega)

/-! ## Reverse and Dual-Complement String Builders -/

private def buildRevStep (p : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let srcBase := p.1.1; let dstBase := p.1.2.1; let n := p.1.2.2; let k := p.2
  let v ← Memory.read (srcBase + (n - 1 - k))
  Memory.write (dstBase + k) v
  pure (k + 1)

/-- Copies `srcBase[0..n)` in reverse order into `dstBase[0..n)`. -/
def buildRevProg (d : ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate buildRevStep d d.2.2 0
  pure ()

/-- Functional specification, frame preservation, and `≤ 2 * n` cost bound of `buildRevProg`. -/
theorem buildRevProg_spec {srcBase dstBase n : ℕ} {s : Memory.State}
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + n ≤ srcBase) :
    let prog := buildRevProg (srcBase, dstBase, n)
    let s' := (Memory.spec 0).clientState s prog
    (∀ k < n, s'.mem (dstBase + k) = s.mem (srcBase + (n - 1 - k))) ∧
    (∀ addr, (addr < dstBase ∨ dstBase + n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 2 * n := by
  have hinv := iterate_invariant_of buildRevStep (srcBase, dstBase, n)
    (I := fun rem k t => k + rem = n ∧
      (∀ j < k, t.mem (dstBase + j) = s.mem (srcBase + (n - 1 - j))) ∧
      (∀ addr, (addr < dstBase ∨ dstBase + n ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem k t ⟨hsum, hdone, hpres, hfr⟩ => by
      unfold buildRevStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
        clientState_bind_write, clientResult_pure, clientState_pure]
      refine ⟨by omega, fun j hj => ?_, fun addr haddr => ?_, hfr⟩
      · dsimp only
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]
          exact hpres _ (by rcases hdisj with h | h <;> omega)
        · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega)
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := n) (a := 0) (s := s) ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of buildRevStep 2 (srcBase, dstBase, n)
    (fun _ _ => by
      unfold buildRevStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
        memoryCost_write, memoryCost_pure]) n 0 s
  dsimp only
  unfold buildRevProg; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  exact ⟨fun k hk => hinv.2.1 k (by omega), hinv.2.2.1, hinv.2.2.2, by omega⟩

private theorem buildRevStep_realizes :
    Realizes .exact buildRevStep (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ => p.2 < p.1.2.2 ∧ Fits w (p.1.1 + p.1.2.2) ∧ Fits w (p.1.2.1 + p.1.2.2))
      (fun _ _ => 0) := by
  unfold buildRevStep
  realize []
  all_goals
    obtain ⟨hk, hfs, hfd⟩ := h
    first | exact hfs.of_le (by omega) | exact hfd.of_le (by omega) | omega

/-- Exact Word-RAM realization of `buildRevProg` with zero local work. -/
theorem buildRevProg_realizes :
    Realizes .exact buildRevProg (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Fits w (d.1 + d.2.2) ∧ Fits w (d.2.1 + d.2.2))
      (fun _ _ => 0) := by
  unfold buildRevProg
  realize [buildRevStep_realizes]
  obtain ⟨hfs, hfd⟩ := h
  refine iterationSafe_of_stepInv _ _ w _ (fun rem k _ => k + rem = d.2.2)
    (fun rem k t hsum => by
      dsimp only
      refine ⟨⟨by omega, hfs, hfd⟩, ?_⟩
      unfold buildRevStep; dsimp only
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]; omega)
    (Nat.zero_add _)

/-- Admissibility of `buildRevProg`. -/
theorem validHistory_buildRevProg {w srcBase dstBase n : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsrc : srcBase + n ≤ s.frontier)
    (hdst : dstBase + n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildRevProg (srcBase, dstBase, n))) := by
  have haux : ∀ rem k t, k + rem = n → Memory.WellFormed w t → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate buildRevStep (srcBase, dstBase, n) rem k)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro k t hsum hwft hfrt
      have hv : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (buildRevStep ((srcBase, dstBase, n), k))) := by
        unfold buildRevStep; dsimp only
        exact validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hwft.mem_fits _) (validHistory_pure _ _ _))
      refine validHistory_bind_step hv ?_
      have hwft' := wellFormed_clientState hwft hv
      have hres : (Memory.spec 0).clientResult t (buildRevStep ((srcBase, dstBase, n), k)) =
          k + 1 := by
        unfold buildRevStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
      have hfr' : ((Memory.spec 0).clientState t
          (buildRevStep ((srcBase, dstBase, n), k))).frontier = s.frontier := by
        unfold buildRevStep; dsimp only
        rw [clientState_bind_read, clientState_bind_write, clientState_pure]; exact hfrt
      rw [hres]
      exact ih (k + 1) _ (by omega) hwft' hfr'
  unfold buildRevProg; dsimp only
  exact validHistory_bind_step (haux n 0 s (Nat.zero_add _) hwf rfl) (validHistory_pure _ _ _)

private def buildDualStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let srcBase := p.1.1.1; let dstBase := p.1.1.2; let K := p.1.2.1; let k := p.2
  let v ← Memory.read (srcBase + k)
  Memory.write (dstBase + k) (K - v)
  pure (k + 1)

/-- Writes `K - srcBase[k]` into `dstBase[k]` for every `k < n`. -/
def buildDualProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let _ ← iterate buildDualStep d d.2.2 0
  pure ()

/-- Functional specification, frame preservation, and `≤ 2 * n` cost bound of `buildDualProg`. -/
theorem buildDualProg_spec {srcBase dstBase K n : ℕ} {s : Memory.State}
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + n ≤ srcBase) :
    let prog := buildDualProg ((srcBase, dstBase), (K, n))
    let s' := (Memory.spec 0).clientState s prog
    (∀ k < n, s'.mem (dstBase + k) = K - s.mem (srcBase + k)) ∧
    (∀ addr, (addr < dstBase ∨ dstBase + n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 2 * n := by
  have hinv := iterate_invariant_of buildDualStep ((srcBase, dstBase), (K, n))
    (I := fun rem k t => k + rem = n ∧
      (∀ j < k, t.mem (dstBase + j) = K - s.mem (srcBase + j)) ∧
      (∀ addr, (addr < dstBase ∨ dstBase + n ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem k t ⟨hsum, hdone, hpres, hfr⟩ => by
      unfold buildDualStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
        clientState_bind_write, clientResult_pure, clientState_pure]
      refine ⟨by omega, fun j hj => ?_, fun addr haddr => ?_, hfr⟩
      · dsimp only
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]
          rw [hpres _ (by rcases hdisj with h | h <;> omega)]
        · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega)
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := n) (a := 0) (s := s) ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl⟩
  have hcost := memoryCost_iterate_le_of buildDualStep 2 ((srcBase, dstBase), (K, n))
    (fun _ _ => by
      unfold buildDualStep; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
        memoryCost_write, memoryCost_pure]) n 0 s
  dsimp only
  unfold buildDualProg; dsimp only
  rw [clientState_bind, clientState_pure, memoryCost_bind', memoryCost_pure]
  exact ⟨fun k hk => hinv.2.1 k (by omega), hinv.2.2.1, hinv.2.2.2, by omega⟩

private theorem buildDualStep_realizes :
    Realizes .exact buildDualStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s => p.2 < p.1.2.2 ∧ s.mem (p.1.1.1 + p.2) ≤ p.1.2.1 ∧
        Fits w (p.1.1.1 + p.1.2.2) ∧ Fits w (p.1.1.2 + p.1.2.2) ∧ Fits w p.1.2.1)
      (fun _ _ => 0) := by
  unfold buildDualStep
  realize []
  all_goals
    obtain ⟨hk, hle, hfs, hfd, hfK⟩ := h
    first | exact hfs.of_le (by omega) | exact hfd.of_le (by omega) | omega

/-- Exact Word-RAM realization of `buildDualProg` with zero local work. -/
theorem buildDualProg_realizes :
    Realizes .exact buildDualProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s =>
        (d.1.1 + d.2.2 ≤ d.1.2 ∨ d.1.2 + d.2.2 ≤ d.1.1) ∧
        (∀ k < d.2.2, s.mem (d.1.1 + k) ≤ d.2.1) ∧
        Fits w (d.1.1 + d.2.2) ∧ Fits w (d.1.2 + d.2.2) ∧ Fits w d.2.1)
      (fun _ _ => 0) := by
  unfold buildDualProg
  realize [buildDualStep_realizes]
  obtain ⟨hdisj, hbd, hfs, hfd, hfK⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem k t => k + rem = d.2.2 ∧
      (∀ addr, (addr < d.1.2 ∨ d.1.2 + d.2.2 ≤ addr) → t.mem addr = s.mem addr))
    (fun rem k t ⟨hsum, hpres⟩ => by
      have hsrc_eq : t.mem (d.1.1 + k) = s.mem (d.1.1 + k) :=
        hpres _ (by rcases hdisj with h | h <;> omega)
      dsimp only
      refine ⟨⟨by omega, hsrc_eq ▸ hbd k (by omega), hfs, hfd, hfK⟩, ?_⟩
      unfold buildDualStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
        clientState_bind_write, clientResult_pure, clientState_pure]
      exact ⟨by omega, fun addr haddr => by
        dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr⟩)
    ⟨Nat.zero_add _, fun _ _ => rfl⟩

/-- Admissibility of `buildDualProg`. -/
theorem validHistory_buildDualProg {w srcBase dstBase K n : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsrc : srcBase + n ≤ s.frontier)
    (hdst : dstBase + n ≤ s.frontier) (hfK : Fits w K) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildDualProg ((srcBase, dstBase), (K, n)))) := by
  have haux : ∀ rem k t, k + rem = n → Memory.WellFormed w t → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate buildDualStep ((srcBase, dstBase), (K, n)) rem k)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro k t hsum hwft hfrt
      have hv : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (buildDualStep (((srcBase, dstBase), (K, n)), k))) := by
        unfold buildDualStep; dsimp only
        exact validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hfK.of_le (Nat.sub_le _ _))
            (validHistory_pure _ _ _))
      refine validHistory_bind_step hv ?_
      have hwft' := wellFormed_clientState hwft hv
      have hres : (Memory.spec 0).clientResult t
          (buildDualStep (((srcBase, dstBase), (K, n)), k)) = k + 1 := by
        unfold buildDualStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
      have hfr' : ((Memory.spec 0).clientState t
          (buildDualStep (((srcBase, dstBase), (K, n)), k))).frontier = s.frontier := by
        unfold buildDualStep; dsimp only
        rw [clientState_bind_read, clientState_bind_write, clientState_pure]; exact hfrt
      rw [hres]
      exact ih (k + 1) _ (by omega) hwft' hfr'
  unfold buildDualProg; dsimp only
  exact validHistory_bind_step (haux n 0 s (Nat.zero_add _) hwf rfl) (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
