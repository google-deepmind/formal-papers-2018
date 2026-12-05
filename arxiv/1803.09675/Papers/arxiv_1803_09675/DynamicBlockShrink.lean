module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kammer, Andrej Sajenko, "Extra Space
   during Initialization of Succinct Data Structures and Dynamical Initializable Arrays",
   arXiv:1803.09675v1, https://arxiv.org/abs/1803.09675v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09675.DynamicBlockShrinkCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shrink Case 5D and Unified `dynBlockExecStep (.shrink N_new)` Specification

This module completes the amortized analysis of `shrink` (`main.tex` Section 5.3, L1691–1704):

1. `shrink_chain_case5D_spec`: Mode `chain`, `32 * w < newFree` and `8 * (G * w + w) ≤ newFree`.
   Cleans `bv10` above `N_new`, appends `N_new` to `M` via `verDictStep (.add N_new)`, cleans
   invalid chains `≥ N_new` in `latestSg`, moves `curFull` to `verSgs oldV` and bumps `vCur`
   (calling `purifyState` if `vCur = 2 * w`), preserving `DynBlockRep` with amortized cost `≤ 500`.
2. `dynBlockExecStep_shrink_spec`: unified specification of `dynBlockExecStep w st (.shrink N_new)`
   across Modes `full`, `bitvec`, and `chain` Cases 5A–5D.

## Main results

* `shrink_chain_case5D_spec`, `dynBlockExecStep_shrink_spec`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Drain Closure and Step-1 Pre-Cleanup for Case 5D -/

/-- Under `ChainCoreRep`, `oldDrainQ st ≤ oldSubgroups st * w`. -/
private theorem oldDrainQ_le_oldSubgroups_mul_w {w : ℕ} {mb : DynBlockModel}
    {st : DynBlockState w} (hcore : ChainCoreRep w mb st) :
    oldDrainQ st ≤ oldSubgroups st * w := by
  simp only [oldDrainQ_eq]
  by_cases hz : oldSubgroups st = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hhead : headOldSize st ≤ w := by
      simp only [headOldSize_eq]
      cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
      | none => simp
      | some v =>
        obtain ⟨_, hv_lt, _, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
        dsimp only
        cases hvs : st.verSgs v with
        | nil => simp
        | cons id rest =>
          obtain ⟨e, he, he_inv, _, _⟩ :=
            (hcore.hchain_inv.2.2.2.2.2.2.2.2.2.1 v (by omega)).2 id (by simp [hvs])
          dsimp only; rw [he]; dsimp only
          rw [DynamicSubgroup.size_eq_card he_inv.1]
          exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hsplit : (oldSubgroups st - 1) * w + w = oldSubgroups st * w := by
      have : oldSubgroups st = (oldSubgroups st - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
    omega

/-- Drain closure for Case 5D: once `stF` satisfies `ChainCoreRep` with `oldSubgroups stF ≤ old3`,
`curChains stF ≤ if hasLat then w else 0`, `old3 + (if hasLat then 1 else 0) ≤ G`,
`dynFreeBlocks stF = newFree`, `32 * w < newFree`, and `8 * (G * w + w) ≤ newFree`, `stF`
satisfies the full `DynBlockRep`. -/
private theorem rep_of_case5D_core {w G old3 newFree : ℕ} {hasLat : Bool}
    {mb' : DynBlockModel} {stF : DynBlockState w}
    (hcoreF : ChainCoreRep w mb' stF)
    (hold_le : oldSubgroups stF ≤ old3)
    (hcur_le : curChains stF ≤ if hasLat then w else 0)
    (hG_le : old3 + (if hasLat then 1 else 0) ≤ G)
    (hfree_eq : dynFreeBlocks stF = newFree)
    (hfree_gt : 32 * w < newFree) (hG_free : 8 * (G * w + w) ≤ newFree) :
    DynBlockRep w mb' stF := by
  refine rep_of_chainCoreRep hcoreF ⟨?_, ?_⟩
  · have hod := oldDrainQ_le_oldSubgroups_mul_w hcoreF
    have hmul : oldSubgroups stF * w ≤ G * w := Nat.mul_le_mul_right w (by omega)
    rw [hfree_eq]; omega
  · have hod := oldDrainQ_le_oldSubgroups_mul_w hcoreF
    have hsum : oldSubgroups stF * w + curChains stF ≤ G * w := by
      cases hasLat with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcur_le hG_le
        have hmul : oldSubgroups stF * w ≤ G * w := Nat.mul_le_mul_right w (by omega)
        omega
      | true =>
        simp only [↓reduceIte] at hcur_le hG_le
        have hmul : (oldSubgroups stF + 1) * w ≤ G * w := Nat.mul_le_mul_right w (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    rw [hfree_eq]; omega

/-- Helper matching Step 1 of Case 5D in `dynBlockShrink`. -/
private def case5DPreclean {w : ℕ} (st : DynBlockState w) (N_new : ℕ) : DynBlockState w × ℕ :=
  if N_new < st.bvEnd then
    let p := cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
    let len := N_new - p.1.bvBase
    ({ p.1 with bvEnd := N_new, bv01 := p.1.bv01 % 2 ^ len, bv10 := p.1.bv10 % 2 ^ len }, p.2)
  else (st, 0)

/-- Step 1 of Case 5D: optional `cleanBv10Range` + truncation to `N_new` when `N_new < st.bvEnd`. -/
private theorem case5D_preclean_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {N_new : ℕ} (hcore : ChainCoreRep w mb st) (hN_le : N_new ≤ st.numBlocks)
    (ht_lt : st.threshold < N_new) :
    let st1 := (case5DPreclean st N_new).1
    let cBv := (case5DPreclean st N_new).2
    SgStoreInv w st1 st1.numBlocks none 0 ∧
    st1.numBlocks = st.numBlocks ∧ st1.threshold = st.threshold ∧ st1.initVal = st.initVal ∧
    st1.bvBase = st.bvBase ∧ st1.bvEnd = min st.bvEnd N_new ∧
    st1.verDict = st.verDict ∧ st1.vCur = st.vCur ∧ st1.sgMap = st.sgMap ∧
    st1.curFull = st.curFull ∧ st1.latestSg = st.latestSg ∧ st1.verSgs = st.verSgs ∧
    st1.verChainCnt = st.verChainCnt ∧ sgTotalCount st1 = sgTotalCount st ∧
    (st1.bvBase ≤ st1.threshold ∧ st1.bvBase ≤ st1.bvEnd ∧ st1.bvEnd ≤ N_new ∧
      st1.bvEnd - st1.bvBase ≤ 64 * w ∧
      (∀ k, st1.bvEnd - st1.bvBase ≤ k → st1.bv01.testBit k = false ∧ st1.bv10.testBit k = false)) ∧
    (∃ birth : ℕ → ℕ,
      (∀ B, st1.threshold ≤ B → B < st1.bvEnd → st1.bv01.testBit (B - st1.bvBase) = true →
        birth B + 2 ≤ st1.threshold ∧ B < birth B + 64 * w) ∧
      (∀ B₁ B₂, st1.threshold ≤ B₁ → B₁ < st1.bvEnd → st1.bv01.testBit (B₁ - st1.bvBase) = true →
        st1.threshold ≤ B₂ → B₂ < st1.bvEnd → st1.bv01.testBit (B₂ - st1.bvBase) = true →
        B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁)) ∧
    ((∀ B_u, st1.threshold ≤ B_u → B_u < st1.bvEnd → st1.bv10.testBit (B_u - st1.bvBase) = true →
        st1.bv01.testBit (B_u - st1.bvBase) = false ∧
        let B_w := st1.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st1.threshold ∧ st1.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st1.threshold ≤ B₁ → B₁ < st1.bvEnd → st1.bv10.testBit (B₁ - st1.bvBase) = true →
        st1.threshold ≤ B₂ → B₂ < st1.bvEnd → st1.bv10.testBit (B₂ - st1.bvBase) = true →
        st1.mem (dynBlockLayout.ptrAddr B₁) = st1.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)) ∧
    activeBv01Count st1 =
      bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold) ∧
    (∀ i < N_new * dynBlockLayout.b, (dynBlockRead st1 i).1 = mb.val i) ∧
    dynBlockPot w st1 + 40 * cBv = dynBlockPot w st := by
  have hinv := sgStoreInv_of_chainCoreRep hcore
  dsimp only [case5DPreclean]
  by_cases hlt_be : N_new < st.bvEnd
  · simp only [hlt_be, ↓reduceIte]
    set p := cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
    set s' := p.1
    set cBv := p.2
    have hlo_ge : st.threshold - st.bvBase ≤ N_new - st.bvBase := by
      have := hcore.hbv_win.1; omega
    have hc := cleanBv10Range_spec hcore.hmem_bd hcore.hinit_bd hcore.hbv_win.1 hcore.hbv10_wf
      hlo_ge le_rfl
    change CleanBv10Post w st (N_new - st.bvBase) (st.bvEnd - st.bvBase) s' cBv at hc
    have hinv_s := cleanBv10Range_sgStoreInv hinv hc hlo_ge le_rfl
    set len := N_new - s'.bvBase
    set st1 : DynBlockState w :=
      { s' with bvEnd := N_new, bv01 := s'.bv01 % 2 ^ len, bv10 := s'.bv10 % 2 ^ len }
    have h10_hi : ∀ B_u, N_new ≤ B_u → B_u < s'.bvEnd →
        s'.bv10.testBit (B_u - s'.bvBase) = false := fun Bu h1 h2 => by
      rw [hc.hbv10_bit]; rw [hc.hbe] at h2; rw [hc.hbb]
      have := hcore.hbv_win.1
      simp [show N_new - st.bvBase ≤ Bu - st.bvBase by omega,
        show Bu - st.bvBase < st.bvEnd - st.bvBase by omega]
    have hinv1 : SgStoreInv w st1 st1.numBlocks none 0 :=
      { huc := hinv_s.huc, hfull := hinv_s.hfull,
        ht_le := by dsimp only [st1]; rw [hc.hN]; exact hinv_s.ht_le,
        hw13 := hinv_s.hw13,
        hmax_bd := by dsimp only [st1]; rw [hc.hN]; exact hinv_s.hmax_bd,
        hmem_bd := hinv_s.hmem_bd, hbv_base := hinv_s.hbv_base,
        hbv_end := by dsimp only [st1]; rw [hc.hN]; exact hN_le,
        hvd := hinv_s.hvd, hnd_all := hinv_s.hnd_all, hdom := hinv_s.hdom,
        hfree_nd := hinv_s.hfree_nd, hfree_disj := hinv_s.hfree_disj,
        hact_lt := hinv_s.hact_lt, hnext_eq := hinv_s.hnext_eq, hnext_bd := hinv_s.hnext_bd,
        hver_hi := hinv_s.hver_hi, hcnt_hi := hinv_s.hcnt_hi, hver_sgs := hinv_s.hver_sgs,
        hcur_cnt := hinv_s.hcur_cnt, hcur_full := hinv_s.hcur_full,
        hlatest := hinv_s.hlatest, hextra := hinv_s.hextra,
        hwf := fun sgId e s Bu hsg hv => by
          have hw := hinv_s.hwf sgId e s Bu hsg hv
          refine ⟨hw.1, hw.2.1, hw.2.2.1, fun Bu' h1 h2 h3 => ?_, hw.2.2.2.2.1, fun hlv => ?_⟩
          · dsimp only [st1] at h1 h2 h3 ⊢
            have hk : Bu' - s'.bvBase < len := by have := hinv_s.hbv_base; omega
            rw [bv_trunc_testBit] at h3; simp only [hk, ↓reduceIte] at h3
            exact hw.2.2.2.1 Bu' h1 (by rw [hc.hbe]; omega) h3
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hlv
            refine ⟨h1, by dsimp only [st1]; rw [hc.hN]; exact h2, h3, h4, fun hb1 hb2 => ?_, h6⟩
            dsimp only [st1] at hb1 hb2 ⊢
            have hk : Bu - s'.bvBase < len := by omega
            obtain ⟨h01, h10⟩ := h5 hb1 (by rw [hc.hbe]; omega)
            rw [bv_trunc_testBit, bv_trunc_testBit]; simp [hk, h01, h10] }
    have hread_s : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead s' i).1 = mb.val i := by
      intro i hi_lt
      have hB_ltN : i / dynBlockLayout.b < N_new :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
      have hr := cleanBv10Range_read_lt (i := i) hcore.hfull hcore.hbv_win.1 hcore.hbv10_wf
        (fun _ sgId e s Bu hsg hv => ⟨(hcore.hchain_wf sgId e s Bu hsg hv).1,
          (hcore.hchain_wf sgId e s Bu hsg hv).2.2.2.1⟩)
        hc hlo_ge le_rfl (by have := hcore.hbv_win.1; omega)
      exact hr.trans (hcore.hread i (lt_of_lt_of_le hi_lt (Nat.mul_le_mul_right _ hN_le)))
    have h10_eq : ∀ B_w, isBv10Written st1 B_w = isBv10Written s' B_w := fun B_w => by
      simp only [isBv10Written_eq]; dsimp only [st1]; rw [decide_eq_decide]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hk : s'.mem (dynBlockLayout.ptrAddr B_w) - s'.bvBase < len := by omega
        rw [bv_trunc_testBit] at h5; simp only [hk, ↓reduceIte] at h5
        exact ⟨h1, h2, h3, by rw [hc.hbe]; omega, h5, h6⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hltN : s'.mem (dynBlockLayout.ptrAddr B_w) < N_new := by
          by_contra hge; rw [h10_hi _ (by omega) h4] at h5; simp at h5
        have hk : s'.mem (dynBlockLayout.ptrAddr B_w) - s'.bvBase < len := by omega
        exact ⟨h1, h2, h3, hltN, by rw [bv_trunc_testBit]; simp [hk, h5], h6⟩
    have hread1 : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st1 i).1 = mb.val i := by
      intro i hi_lt
      rw [← hread_s i hi_lt]
      have hB_ltN : i / dynBlockLayout.b < N_new :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
      have hlw1 : lookupSgWritten st1 (i / dynBlockLayout.b) =
          lookupSgWritten s' (i / dynBlockLayout.b) := rfl
      have hlu1 : lookupSgUnwritten st1 (i / dynBlockLayout.b) =
          lookupSgUnwritten s' (i / dynBlockLayout.b) := rfl
      by_cases hBt : i / dynBlockLayout.b < s'.threshold
      · cases h10 : isBv10Written s' (i / dynBlockLayout.b) with
        | true =>
          rw [chainRead_lt_bv10 st1 hinv_s.hfull hBt ((h10_eq _).trans h10),
            chainRead_lt_bv10 s' hinv_s.hfull hBt h10]
        | false =>
          cases hlw : lookupSgWritten s' (i / dynBlockLayout.b) with
          | some _ =>
            rw [chainRead_lt_sg st1 hinv_s.hfull hBt ((h10_eq _).trans h10) (hlw1.trans hlw),
              chainRead_lt_sg s' hinv_s.hfull hBt h10 hlw]
          | none =>
            rw [chainRead_lt_plain st1 hinv_s.hfull hBt ((h10_eq _).trans h10) (hlw1.trans hlw),
              chainRead_lt_plain s' hinv_s.hfull hBt h10 hlw]
      · have hge : s'.threshold ≤ i / dynBlockLayout.b := by omega
        have hk : i / dynBlockLayout.b - s'.bvBase < len := by have := hinv_s.hbv_base; omega
        have h01_eq : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) =
            s'.bv01.testBit (i / dynBlockLayout.b - s'.bvBase) := by
          dsimp only [st1]; rw [bv_trunc_testBit]; simp [hk]
        have h10_b : st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) =
            s'.bv10.testBit (i / dynBlockLayout.b - s'.bvBase) := by
          dsimp only [st1]; rw [bv_trunc_testBit]; simp [hk]
        have hge_b : s'.bvBase ≤ i / dynBlockLayout.b := by have := hinv_s.hbv_base; omega
        have hlt_e : i / dynBlockLayout.b < s'.bvEnd := by rw [hc.hbe]; omega
        by_cases h01 : s'.bv01.testBit (i / dynBlockLayout.b - s'.bvBase) = true
        · rw [chainRead_ge_bv01 st1 hinv_s.hfull hge hge_b hB_ltN (h01_eq.trans h01),
            chainRead_ge_bv01 s' hinv_s.hfull hge hge_b hlt_e h01]
        · have h01f : s'.bv01.testBit (i / dynBlockLayout.b - s'.bvBase) = false :=
            Bool.eq_false_iff.mpr h01
          by_cases h10 : s'.bv10.testBit (i / dynBlockLayout.b - s'.bvBase) = true
          · rw [chainRead_ge_bv10 st1 hinv_s.hfull hge hge_b hB_ltN (h01_eq.trans h01f)
                (h10_b.trans h10),
              chainRead_ge_bv10 s' hinv_s.hfull hge hge_b hlt_e h01f h10]
          · cases hlu : lookupSgUnwritten s' (i / dynBlockLayout.b) with
            | none =>
              rw [chainRead_ge_00 st1 hinv_s.hfull hge
                    (by rintro ⟨_, _, h⟩; rw [h01_eq] at h; exact h01 h)
                    (by rintro ⟨_, _, h⟩; rw [h10_b] at h; exact h10 h) (hlu1.trans hlu),
                chainRead_ge_00 s' hinv_s.hfull hge
                    (by rintro ⟨_, _, h⟩; exact h01 h)
                    (by rintro ⟨_, _, h⟩; exact h10 h) hlu]
            | some _ =>
              rw [chainRead_ge_sg st1 hinv_s.hfull hge
                    (by rintro ⟨_, _, h⟩; rw [h01_eq] at h; exact h01 h)
                    (by rintro ⟨_, _, h⟩; rw [h10_b] at h; exact h10 h) (hlu1.trans hlu),
                chainRead_ge_sg s' hinv_s.hfull hge
                    (by rintro ⟨_, _, h⟩; exact h01 h)
                    (by rintro ⟨_, _, h⟩; exact h10 h) hlu]
    have h01_cnt : activeBv01Count st1 =
        bvPopcount (st.bv01 >>> (st.threshold - st.bvBase))
          (min st.bvEnd N_new - st.threshold) := by
      simp only [activeBv01Count_eq]; dsimp only [st1]
      rw [hc.ht, hc.hbb, hc.hbv01, Nat.min_eq_right (le_of_lt hlt_be)]
      refine bvPopcount_congr fun k hk => ?_
      rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_trunc_testBit]
      have hlt_len : k + (st.threshold - st.bvBase) < len := by
        dsimp only [len]; rw [hc.hbb]; have := hcore.hbv_win.1; omega
      simp [hlt_len]
    have h10_cnt : activeBv10Count st1 = activeBv10Count s' := by
      simp only [activeBv10Count_eq]; dsimp only [st1]
      have hsplit : s'.bvEnd - s'.threshold =
          (N_new - s'.threshold) + ((s'.bvEnd - s'.threshold) - (N_new - s'.threshold)) := by
        rw [hc.hbe, hc.ht]; omega
      rw [hsplit, bvPopcount_add]
      have hlow : bvPopcount ((s'.bv10 % 2 ^ len) >>> (s'.threshold - s'.bvBase))
          (N_new - s'.threshold) =
          bvPopcount (s'.bv10 >>> (s'.threshold - s'.bvBase)) (N_new - s'.threshold) := by
        refine bvPopcount_congr fun k hk => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_trunc_testBit]
        have hlt_len : k + (s'.threshold - s'.bvBase) < len := by
          dsimp only [len]; have := hinv_s.hbv_base; omega
        simp [hlt_len]
      have hhi : bvPopcount ((s'.bv10 >>> (s'.threshold - s'.bvBase)) >>> (N_new - s'.threshold))
          ((s'.bvEnd - s'.threshold) - (N_new - s'.threshold)) = 0 := by
        rw [← bvPopcount_zero]
        refine bvPopcount_congr fun k hk => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, Nat.zero_testBit]
        have hBu_ge : N_new ≤ s'.threshold + (k + (N_new - s'.threshold)) := by omega
        have hBu_lt : s'.threshold + (k + (N_new - s'.threshold)) < s'.bvEnd := by
          rw [hc.hbe, hc.ht] at hk ⊢; omega
        have hsub : s'.threshold + (k + (N_new - s'.threshold)) - s'.bvBase =
            k + (N_new - s'.threshold) + (s'.threshold - s'.bvBase) := by
          have := hinv_s.hbv_base; omega
        rw [← hsub]; exact h10_hi _ hBu_ge hBu_lt
      rw [hlow, hhi, Nat.add_zero]
    have hpot1 : dynBlockPot w st1 + 40 * cBv = dynBlockPot w st := by
      have hpeq : dynBlockPot w st1 = dynBlockPot w s' := by
        simp only [dynBlockPot_eq]; rw [h10_cnt]; rfl
      rw [hpeq]; exact hc.hpot rfl
    refine ⟨hinv1, hc.hN, hc.ht, hc.hinit, hc.hbb, by omega,
      hc.hvd, hc.hvc, hc.hsg, hc.hcf, hc.hlat, hc.hvs, hc.hcnt,
      by simp only [sgTotalCount_eq]; rw [hc.hvc, hc.hvs, hc.hcf, hc.hlat],
      ⟨by rw [hc.hbb, hc.ht]; exact hcore.hbv_win.1,
        by rw [hc.hbb]; have := hcore.hbv_win.1; omega, le_rfl,
        by dsimp only [len]; rw [hc.hbb]; have := hcore.hbv_win.2.2.2.1; omega,
        fun k hk => by
          rw [bv_trunc_testBit, bv_trunc_testBit]; simp [show ¬(k < len) by omega]⟩,
      ?_, ?_, h01_cnt, hread1, hpot1⟩
    · obtain ⟨birth, hb1, hb2⟩ := hcore.hbv01_birth
      refine ⟨birth, fun B h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 hne => ?_⟩
      · have hk : B - s'.bvBase < len := by have := hinv_s.hbv_base; omega
        rw [bv_trunc_testBit] at h3; simp only [hk, ↓reduceIte] at h3
        rw [hc.ht] at h1; rw [hc.hbb, hc.hbv01] at h3
        have h0 := hb1 B h1 (by omega) h3
        exact ⟨by rw [hc.ht]; exact h0.1, h0.2⟩
      · have hk1 : B1 - s'.bvBase < len := by have := hinv_s.hbv_base; omega
        have hk2 : B2 - s'.bvBase < len := by have := hinv_s.hbv_base; omega
        rw [bv_trunc_testBit] at h3 h6; simp only [hk1, hk2, ↓reduceIte] at h3 h6
        rw [hc.ht] at h1 h4; rw [hc.hbb, hc.hbv01] at h3 h6
        exact hb2 B1 B2 h1 (by omega) h3 h4 (by omega) h6 hne
    · refine ⟨fun Bu h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
      · have hk : Bu - s'.bvBase < len := by have := hinv_s.hbv_base; omega
        rw [bv_trunc_testBit] at h3; simp only [hk, ↓reduceIte] at h3
        obtain ⟨h01, hltW, hback⟩ := hc.hbv10_wf'.1 Bu h1 (by rw [hc.hbe]; omega) h3
        exact ⟨by rw [bv_trunc_testBit]; simp [hk, h01], hltW, hback⟩
      · have hk1 : B1 - s'.bvBase < len := by have := hinv_s.hbv_base; omega
        have hk2 : B2 - s'.bvBase < len := by have := hinv_s.hbv_base; omega
        rw [bv_trunc_testBit] at h3 h6; simp only [hk1, hk2, ↓reduceIte] at h3 h6
        exact hc.hbv10_wf'.2 B1 B2 h1 (by rw [hc.hbe]; omega) h3 h4 (by rw [hc.hbe]; omega) h6 heq
  · simp only [hlt_be, ↓reduceIte]
    refine ⟨hinv, trivial, trivial, trivial, trivial, by omega, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial,
      ⟨hcore.hbv_win.1, hcore.hbv_win.2.1, by omega, hcore.hbv_win.2.2.2.1, hcore.hbv_win.2.2.2.2⟩,
      hcore.hbv01_birth, hcore.hbv10_wf,
      by simp only [activeBv01Count_eq]; rw [Nat.min_eq_left (by omega)],
      fun i hi_lt => hcore.hread i (lt_of_lt_of_le hi_lt (Nat.mul_le_mul_right _ hN_le)),
      by omega⟩

/-! ## Section 2: Step 2 (`cleanInvalidInSg` on `latestSg`) for Case 5D -/

/-- Helper matching Step 2 of Case 5D in `dynBlockShrink`. -/
private def case5DCleanLatest {w : ℕ} (st1 : DynBlockState w) (N_new : ℕ) : DynBlockState w × ℕ :=
  match st1.latestSg with
  | none => (st1, 0)
  | some lid => cleanInvalidInSg lid N_new w st1

/-- Step 2 of Case 5D: cleaning invalid chains `≥ N_new` from `latestSg` (when present) preserves
`SgStoreInv`, `hbv10_wf`, logical reads on `< N_new * b`, `curFull`, and drops `dynBlockPot` by
`≥ 120 * cLatest`. -/
private theorem case5D_cleanLatest_spec {w : ℕ} {mb : DynBlockModel} {st1 : DynBlockState w}
    {N_new : ℕ} (hinv1 : SgStoreInv w st1 st1.numBlocks none 0)
    (hinit_bd : st1.initVal < 2 ^ w) (hN_le : N_new ≤ st1.numBlocks)
    (hbv10_wf1 :
      (∀ B_u, st1.threshold ≤ B_u → B_u < st1.bvEnd → st1.bv10.testBit (B_u - st1.bvBase) = true →
        st1.bv01.testBit (B_u - st1.bvBase) = false ∧
        let B_w := st1.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st1.threshold ∧ st1.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st1.threshold ≤ B₁ → B₁ < st1.bvEnd → st1.bv10.testBit (B₁ - st1.bvBase) = true →
        st1.threshold ≤ B₂ → B₂ < st1.bvEnd → st1.bv10.testBit (B₂ - st1.bvBase) = true →
        st1.mem (dynBlockLayout.ptrAddr B₁) = st1.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    (hread1 : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st1 i).1 = mb.val i) :
    let st2 := (case5DCleanLatest st1 N_new).1
    let cLatest := (case5DCleanLatest st1 N_new).2
    SgStoreInv w st2 st2.numBlocks none 0 ∧
    st2.numBlocks = st1.numBlocks ∧ st2.threshold = st1.threshold ∧ st2.initVal = st1.initVal ∧
    st2.bvBase = st1.bvBase ∧ st2.bvEnd = st1.bvEnd ∧
    st2.bv01 = st1.bv01 ∧ st2.bv10 = st1.bv10 ∧
    st2.verDict = st1.verDict ∧ st2.vCur = st1.vCur ∧ st2.curFull = st1.curFull ∧
    ((∀ B_u, st2.threshold ≤ B_u → B_u < st2.bvEnd → st2.bv10.testBit (B_u - st2.bvBase) = true →
        st2.bv01.testBit (B_u - st2.bvBase) = false ∧
        let B_w := st2.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd → st2.bv10.testBit (B₁ - st2.bvBase) = true →
        st2.threshold ≤ B₂ → B₂ < st2.bvEnd → st2.bv10.testBit (B₂ - st2.bvBase) = true →
        st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)) ∧
    (∀ lid le, st2.latestSg = some lid → st2.sgMap lid = some le →
      ∀ s bu, le.idx.vals s = some bu → bu < N_new) ∧
    (∀ i < N_new * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i) ∧
    sgTotalCount st2 ≤ sgTotalCount st1 ∧
    activeBv01Count st2 = activeBv01Count st1 ∧
    dynBlockPot w st2 + 120 * cLatest ≤ dynBlockPot w st1 := by
  dsimp only [case5DCleanLatest]
  cases hlat : st1.latestSg with
  | none =>
    dsimp only
    exact ⟨hinv1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbv10_wf1,
      fun _ _ h => by rw [hlat] at h; simp at h, hread1, le_rfl, rfl, by omega⟩
  | some lid =>
    obtain ⟨le, hle, _, hver, _, hsz_lt⟩ := hinv1.hlatest lid hlat
    have hact : lid ∈ allActiveSgIds st1 :=
      (mem_allActiveSgIds_iff st1 lid).mpr (Or.inr (Or.inr hlat))
    have hncf : lid ∉ st1.curFull := fun hm => by
      have hnd := hinv1.hnd_all
      simp only [allActiveSgIds_eq] at hnd
      simp only [Option.toList_none, List.append_nil, hlat, Option.toList_some] at hnd
      have hd := (List.nodup_append.mp hnd).2.2 lid (List.mem_append_right _ hm) lid (by simp)
      exact hd rfl
    have hc := cleanInvalidInSg_spec (bound := N_new) (fuel := w)
      hinv1 hinit_bd hact hncf hle (le_of_lt hsz_lt)
    set r := cleanInvalidInSg lid N_new w st1
    set st2 := r.1
    set cLatest := r.2
    change CleanInvalidPost w st1.numBlocks none 0 st1 lid N_new le st2 cLatest at hc
    have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 := by rw [hc.hN]; exact hc.hinv
    have hpot2 : dynBlockPot w st2 + 120 * cLatest ≤ dynBlockPot w st1 := by
      have hp := hc.hpot
      simp only [hver, ↓reduceIte] at hp; exact hp
    have hwf10_2 :
        (∀ B_u, st2.threshold ≤ B_u → B_u < st2.bvEnd → st2.bv10.testBit (B_u - st2.bvBase) = true →
          st2.bv01.testBit (B_u - st2.bvBase) = false ∧
          let B_w := st2.mem (dynBlockLayout.ptrAddr B_u)
          B_w < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
        (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd → st2.bv10.testBit (B₁ - st2.bvBase) = true →
          st2.threshold ≤ B₂ → B₂ < st2.bvEnd → st2.bv10.testBit (B₂ - st2.bvBase) = true →
          st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
      have hptrU : ∀ Bu, st1.threshold ≤ Bu →
          st2.mem (dynBlockLayout.ptrAddr Bu) = st1.mem (dynBlockLayout.ptrAddr Bu) := fun Bu hge =>
        hc.hmem.hmem_ge _ (by rw [ptrAddr_div]; exact hge)
      refine ⟨fun Bu h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
      · rw [hc.ht] at h1; rw [hc.hbe] at h2; rw [hc.hbb, hc.hbv10] at h3
        obtain ⟨h01f, hBw_lt, hptrW⟩ := hbv10_wf1.1 Bu h1 h2 h3
        rw [hc.hbb, hc.hbv01, hptrU Bu h1]
        have hnw1 : lookupSgWritten st1 (st1.mem (dynBlockLayout.ptrAddr Bu)) = none := by
          cases hm : lookupSgWritten st1 (st1.mem (dynBlockLayout.ptrAddr Bu)) with
          | none => rfl
          | some val =>
            rcases val with ⟨id0, s0, e0, bu0⟩
            obtain ⟨hsg0, hv0, hp0⟩ :=
              (sgStore_lookupSgWritten_some_iff hinv1 _ id0 s0 e0 bu0).mp hm
            exact absurd hp0.symm ((hinv1.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.1 Bu h1 h2 h3)
        have hnw2 : lookupSgWritten st2 (st1.mem (dynBlockLayout.ptrAddr Bu)) = none := by
          cases hm : lookupSgWritten st2 (st1.mem (dynBlockLayout.ptrAddr Bu)) with
          | none => rfl
          | some _ =>
            have hs1 := (hc.hmem.hmem_some _ (by rw [hm]; rfl)).1
            rw [hnw1] at hs1; simp at hs1
        refine ⟨h01f, by rw [hc.ht]; exact hBw_lt, ?_⟩
        have heqW := (hc.hmem.hmem_none
          (dynBlockLayout.ptrAddr (st1.mem (dynBlockLayout.ptrAddr Bu)))
          (by rw [ptrAddr_div]; exact hBw_lt) (by rw [ptrAddr_div]; exact hnw2)).1
          (by rw [ptrAddr_div]; exact hnw1)
        exact heqW.trans hptrW
      · rw [hc.ht] at h1 h4; rw [hc.hbe] at h2 h5; rw [hc.hbb, hc.hbv10] at h3 h6
        rw [hptrU B1 h1, hptrU B2 h4] at heq
        exact hbv10_wf1.2 B1 B2 h1 h2 h3 h4 h5 h6 heq
    have hclean2 : ∀ lid' le', st2.latestSg = some lid' → st2.sgMap lid' = some le' →
        ∀ s bu, le'.idx.vals s = some bu → bu < N_new := by
      intro lid' le' hl' hsg' s bu hv'
      obtain ⟨_, hlat2⟩ := hc.hlat_sgs hver
      split_ifs at hlat2 with hsome
      · rw [hlat2] at hl'; cases hl'
        exact hc.hclean le' s bu hsg' hv'
      · rw [hlat2] at hl'; simp at hl'
    have hread2 : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i := by
      intro i hi_lt
      rw [← hread1 i hi_lt]
      have hB_ltN : i / dynBlockLayout.b < N_new :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
      set B := i / dynBlockLayout.b
      by_cases hBt : B < st1.threshold
      · have hBt2 : B < st2.threshold := by rw [hc.ht]; exact hBt
        have h10_eq : isBv10Written st2 B = isBv10Written st1 B := by
          simp only [isBv10Written_eq]; rw [decide_eq_decide]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5, h6⟩
            rw [hc.ht] at h2; rw [hc.hbe] at h4; rw [hc.hbb, hc.hbv10] at h5
            have hnw1 : lookupSgWritten st1 B = none := by
              cases hm : lookupSgWritten st1 B with
              | none => rfl
              | some val =>
                rcases val with ⟨id0, s0, e0, bu0⟩
                obtain ⟨hsg0, hv0, hp0⟩ :=
                  (sgStore_lookupSgWritten_some_iff hinv1 _ id0 s0 e0 bu0).mp hm
                have hptrU := hc.hmem.hmem_ge (dynBlockLayout.ptrAddr
                  (st2.mem (dynBlockLayout.ptrAddr B))) (by rw [ptrAddr_div]; exact h2)
                rw [hptrU] at h6
                exact absurd (h6.trans hp0.symm)
                  ((hinv1.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.1 _ h2 h4 h5)
            have hnw2 : lookupSgWritten st2 B = none := by
              cases hm : lookupSgWritten st2 B with
              | none => rfl
              | some _ =>
                have hs1 := (hc.hmem.hmem_some _ (by rw [hm]; rfl)).1
                rw [hnw1] at hs1; simp at hs1
            have hpW : st2.mem (dynBlockLayout.ptrAddr B) = st1.mem (dynBlockLayout.ptrAddr B) :=
              (hc.hmem.hmem_none (dynBlockLayout.ptrAddr B) (by rw [ptrAddr_div]; exact hBt)
                (by rw [ptrAddr_div]; exact hnw2)).1 (by rw [ptrAddr_div]; exact hnw1)
            rw [hpW] at h2 h3 h4 h5 h6
            rw [hc.hmem.hmem_ge _ (by rw [ptrAddr_div]; exact h2)] at h6
            exact ⟨hBt, h2, by rw [hc.hbb] at h3; exact h3, h4, h5, h6⟩
          · rintro ⟨h1, h2, h3, h4, h5, h6⟩
            have hnw1 : lookupSgWritten st1 B = none := by
              cases hm : lookupSgWritten st1 B with
              | none => rfl
              | some val =>
                rcases val with ⟨id0, s0, e0, bu0⟩
                obtain ⟨hsg0, hv0, hp0⟩ :=
                  (sgStore_lookupSgWritten_some_iff hinv1 _ id0 s0 e0 bu0).mp hm
                exact absurd (h6.trans hp0.symm)
                  ((hinv1.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.1 _ h2 h4 h5)
            have hnw2 : lookupSgWritten st2 B = none := by
              cases hm : lookupSgWritten st2 B with
              | none => rfl
              | some _ =>
                have hs1 := (hc.hmem.hmem_some _ (by rw [hm]; rfl)).1
                rw [hnw1] at hs1; simp at hs1
            have hpW : st2.mem (dynBlockLayout.ptrAddr B) = st1.mem (dynBlockLayout.ptrAddr B) :=
              (hc.hmem.hmem_none (dynBlockLayout.ptrAddr B) (by rw [ptrAddr_div]; exact hBt)
                (by rw [ptrAddr_div]; exact hnw2)).1 (by rw [ptrAddr_div]; exact hnw1)
            rw [hpW]
            exact ⟨hBt2, by rw [hc.ht]; exact h2, by rw [hc.hbb]; exact h3,
              by rw [hc.hbe]; exact h4, by rw [hc.hbb, hc.hbv10]; exact h5,
              (hc.hmem.hmem_ge _ (by rw [ptrAddr_div]; exact h2)).trans h6⟩
        cases h10 : isBv10Written st1 B with
        | true =>
          rw [chainRead_lt_bv10 st2 hinv2.hfull hBt2 (h10_eq.trans h10),
            chainRead_lt_bv10 st1 hinv1.hfull hBt h10, hc.hinit]
        | false =>
          cases hlw2 : lookupSgWritten st2 B with
          | some _ =>
            have hs1 : (lookupSgWritten st1 B).isSome = true :=
              (hc.hmem.hmem_some B (by rw [hlw2]; rfl)).1
            cases hlw1 : lookupSgWritten st1 B with
            | none => rw [hlw1] at hs1; simp at hs1
            | some _ =>
              rw [chainRead_lt_sg st2 hinv2.hfull hBt2 (h10_eq.trans h10) hlw2,
                chainRead_lt_sg st1 hinv1.hfull hBt h10 hlw1, hc.hinit]
          | none =>
            cases hlw1 : lookupSgWritten st1 B with
            | some _ =>
              rw [chainRead_lt_plain st2 hinv2.hfull hBt2 (h10_eq.trans h10) hlw2,
                chainRead_lt_sg st1 hinv1.hfull hBt h10 hlw1]
              exact (hc.hmem.hmem_none i hBt hlw2).2 (by rw [hlw1]; rfl)
            | none =>
              rw [chainRead_lt_plain st2 hinv2.hfull hBt2 (h10_eq.trans h10) hlw2,
                chainRead_lt_plain st1 hinv1.hfull hBt h10 hlw1]
              exact (hc.hmem.hmem_none i hBt hlw2).1 hlw1
      · have hge1 : st1.threshold ≤ B := by omega
        have hge2 : st2.threshold ≤ B := by rw [hc.ht]; exact hge1
        by_cases h01 : st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv01.testBit (B - st1.bvBase) = true
        · rw [chainRead_ge_bv01 st2 hinv2.hfull hge2 (by rw [hc.hbb]; exact h01.1)
              (by rw [hc.hbe]; exact h01.2.1) (by rw [hc.hbb, hc.hbv01]; exact h01.2.2),
            chainRead_ge_bv01 st1 hinv1.hfull hge1 h01.1 h01.2.1 h01.2.2]
          exact hc.hmem.hmem_ge i hge1
        · have h01_2 : ¬(st2.bvBase ≤ B ∧ B < st2.bvEnd ∧
              st2.bv01.testBit (B - st2.bvBase) = true) := by
            rw [hc.hbb, hc.hbe, hc.hbv01]; exact h01
          by_cases h10 : st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv10.testBit (B - st1.bvBase) = true
          · have h01f : st1.bv01.testBit (B - st1.bvBase) = false := by
              cases hb : st1.bv01.testBit (B - st1.bvBase) with
              | false => rfl
              | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
            rw [chainRead_ge_bv10 st2 hinv2.hfull hge2 (by rw [hc.hbb]; exact h10.1)
                (by rw [hc.hbe]; exact h10.2.1) (by rw [hc.hbb, hc.hbv01]; exact h01f)
                (by rw [hc.hbb, hc.hbv10]; exact h10.2.2),
              chainRead_ge_bv10 st1 hinv1.hfull hge1 h10.1 h10.2.1 h01f h10.2.2]
            have hptrU : st2.mem (dynBlockLayout.ptrAddr B) = st1.mem (dynBlockLayout.ptrAddr B) :=
              hc.hmem.hmem_ge _ (by rw [ptrAddr_div]; exact hge1)
            rw [hptrU]
            by_cases hr : i % dynBlockLayout.b < dynBlockLayout.userInWritten
            · set bw := st1.mem (dynBlockLayout.ptrAddr B)
              have hbw_lt : bw < st1.threshold := (hbv10_wf1.1 B hge1 h10.2.1 h10.2.2).2.1
              have hnw1 : lookupSgWritten st1 bw = none := by
                cases hm : lookupSgWritten st1 bw with
                | none => rfl
                | some val =>
                  rcases val with ⟨id0, s0, e0, bu0⟩
                  obtain ⟨hsg0, hv0, hp0⟩ :=
                    (sgStore_lookupSgWritten_some_iff hinv1 _ id0 s0 e0 bu0).mp hm
                  exact absurd hp0.symm ((hinv1.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.1 B hge1
                    h10.2.1 h10.2.2)
              have hnw2 : lookupSgWritten st2 bw = none := by
                cases hm : lookupSgWritten st2 bw with
                | none => rfl
                | some _ =>
                  have hs1 := (hc.hmem.hmem_some _ (by rw [hm]; rfl)).1
                  rw [hnw1] at hs1; simp at hs1
              exact (hc.hmem.hmem_none _ (by rw [chainedDataAddr_div_lt _ _ _ hr]; exact hbw_lt)
                (by rw [chainedDataAddr_div_lt _ _ _ hr]; exact hnw2)).1
                (by rw [chainedDataAddr_div_lt _ _ _ hr]; exact hnw1)
            · exact hc.hmem.hmem_ge _ (by
                rw [chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ (by decide))]; exact hge1)
          · have h10_2 : ¬(st2.bvBase ≤ B ∧ B < st2.bvEnd ∧
                st2.bv10.testBit (B - st2.bvBase) = true) := by
              rw [hc.hbb, hc.hbe, hc.hbv10]; exact h10
            have hlive_eq : ∀ ver blk, isChainLive st2 ver blk = isChainLive st1 ver blk :=
              fun ver blk => by simp only [isChainLive_eq]; rw [hc.hvc, hc.hvd]
            cases hlu1 : lookupSgUnwritten st1 B with
            | none =>
              have hlu2 : lookupSgUnwritten st2 B = none := by
                refine (sgStore_lookupSgUnwritten_none_iff hinv2
                  (by rw [hc.hN]; omega)).mpr fun id' e' s' hsg' hv' => ?_
                obtain ⟨e0, hsg0, hv0, hver0, _⟩ := hc.hbwd id' e' s' B hsg' hv'
                rw [hlive_eq, ← hver0]
                exact (sgStore_lookupSgUnwritten_none_iff hinv1 (by omega)).mp hlu1 id' e0 s'
                  hsg0 hv0
              rw [chainRead_ge_00 st2 hinv2.hfull hge2 h01_2 h10_2 hlu2,
                chainRead_ge_00 st1 hinv1.hfull hge1 h01 h10 hlu1, hc.hinit]
            | some val =>
              rcases val with ⟨id1, s1, e1, bw1⟩
              obtain ⟨_, hsg1, hv1, hp1, hlv1⟩ :=
                (sgStore_lookupSgUnwritten_some_iff hinv1 B id1 s1 e1 bw1).mp hlu1
              obtain ⟨e2, hsg2, hv2, hver2, hp2⟩ :=
                hc.hfwd id1 e1 s1 B hsg1 hv1 (Or.inr hB_ltN)
              have hlu2 : lookupSgUnwritten st2 B = some (id1, s1, e2, bw1) :=
                (sgStore_lookupSgUnwritten_some_iff hinv2 B id1 s1 e2 bw1).mpr
                  ⟨by rw [hc.hN]; omega, hsg2, hv2, hp2.trans hp1,
                    by rw [hlive_eq, hver2]; exact hlv1⟩
              rw [chainRead_ge_sg st2 hinv2.hfull hge2 h01_2 h10_2 hlu2,
                chainRead_ge_sg st1 hinv1.hfull hge1 h01 h10 hlu1]
              have hbw1_lt : bw1 < st1.threshold := by
                rw [← hp1]; exact (hinv1.hwf id1 e1 s1 B hsg1 hv1).1
              have hlw2_some : (lookupSgWritten st2 bw1).isSome = true := by
                rw [(sgStore_lookupSgWritten_some_iff hinv2 bw1 id1 s1 e2 B).mpr
                  ⟨hsg2, hv2, hp2.trans hp1⟩]; simp
              exact (hc.hmem.hmem_some bw1 hlw2_some).2.2 B (i % dynBlockLayout.b) hge1
                (by omega) (Nat.mod_lt _ (by decide))
    exact ⟨hinv2, hc.hN, hc.ht, hc.hinit, hc.hbb, hc.hbe, hc.hbv01, hc.hbv10, hc.hvd, hc.hvc,
      hc.hcf, hwf10_2, hclean2, hread2, hc.htot_cnt_le, hc.hbv01_cnt, hpot2⟩

/-! ## Section 3: Shrink Case 5D and Unified `dynBlockExecStep (.shrink N_new)` -/

/-- Shrink Case 5D (`st.useChain = true`, `32 * w < newFree`, `8 * (G * w + w) ≤ newFree`):
stays in Mode `chain`, adds `N_new` to `M`, cleans invalid chains in `latestSg`, moves `curFull`
to `verSgs oldV`, bumps `vCur` (calling `purifyState` if `newV = 2 * w`), preserving `DynBlockRep`
with amortized cost `≤ 500`. -/
theorem shrink_chain_case5D_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w} {N_new : ℕ}
    (hrep : DynBlockRep w mb st) (huc : st.useChain = true)
    (hN_le : N_new ≤ mb.numBlocks) (hNt : ¬(N_new ≤ st.threshold))
    (hfree_gt : ¬((N_new - st.threshold) -
      bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold) ≤
      32 * w))
    (hG_le : ¬(8 * (sgTotalCount st * w + w) >
      (N_new - st.threshold) -
        bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold))) :
    let r := dynBlockShrink st N_new
    DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 r.1 ∧
    r.2 + dynBlockPot w r.1 ≤ 500 + dynBlockPot w st := by
  have hcore := chainCoreRep_of_rep hrep huc
  have hw13 := chainCore_w_ge hcore
  have hw0 : 0 < w := by omega
  have hle_st : N_new ≤ st.numBlocks := by rw [hrep.hN]; exact hN_le
  have hN_bd : N_new * dynBlockLayout.b < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_st) hrep.hN_bd
  set bvEndNew := min st.bvEnd N_new
  set bv01Surv := bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (bvEndNew - st.threshold)
  set newFree := (N_new - st.threshold) - bv01Surv
  set mb' : DynBlockModel := (dynBlockStep mb (.shrink N_new)).1
  -- Step 1: Pre-clean `bv10` and truncate `[bvBase, bvEnd)` to `N_new`.
  have hp1_raw := case5D_preclean_spec hcore hle_st (by omega)
  rcases hp1_eq : case5DPreclean st N_new with ⟨st1, cBv⟩
  rw [hp1_eq] at hp1_raw; dsimp only at hp1_raw
  obtain ⟨hinv1, hN1, ht1, hi1, hbb1, hbe1, hvd1_eq, hvc1, _, _, _, _, _, hG1,
      hbv_win1, hbv01_birth1, hwf10_1, h01_1, hread1, hpot1⟩ := hp1_raw
  -- Step 2: `verDictStep 3 w st1.verDict (.add N_new)`.
  obtain ⟨bounds, hvd_rep0, hblen0, hvc_lt0, hbleN0, hbmono0⟩ := hcore.hchain_ver
  have hvd_rep1 : VerDictRep 3 w bounds st1.verDict := hvd1_eq ▸ hvd_rep0
  have hval_add : verDictValid (3 * w) bounds (.add N_new) := by simp only [verDictValid_add]; omega
  rcases hpAdd_eq : verDictStep 3 w st1.verDict (.add N_new) with ⟨vd1, addRes, cAdd⟩
  have hvd_rep_new : VerDictRep 3 w (bounds.map (min · N_new) ++ [N_new]) vd1 := by
    have h0 := (verDictStep_rep 3 w hw0 hvd_rep1 (.add N_new) hval_add).1
    rw [hpAdd_eq] at h0; exact h0
  have hcAdd_am : cAdd + 6 * bitsetPopcount vd1.R w ≤
      12 + 6 * bitsetPopcount st1.verDict.R w := by
    have h0 := verDictStep_amortized 3 w hw0 hvd_rep1 (.add N_new) hval_add
    rw [hpAdd_eq] at h0; exact h0
  set bounds1 : List ℕ := bounds.map (min · N_new) ++ [N_new]
  have hb1_len : bounds1.length = st1.vCur + 1 := by simp [bounds1, hblen0, hvc1]
  have hb1_lt : ∀ u (hu : u < st1.vCur),
      bounds1[u]'(by omega) = min (bounds[u]'(by omega)) N_new := fun u hu => by
    have hml : u < (bounds.map (min · N_new)).length := by
      simp only [List.length_map, hblen0, ← hvc1]; exact hu
    simp only [bounds1, List.getElem_append_left hml, List.getElem_map]
  have hb1_top : bounds1[st1.vCur]'(by omega) = N_new := by
    have hml : (bounds.map (min · N_new)).length = st1.vCur := by simp [hblen0, hvc1]
    simp only [bounds1, List.getElem_append_right (le_of_eq hml), hml, Nat.sub_self,
      List.getElem_cons_zero]
  have hb1_le : ∀ v (hv : v < bounds1.length), bounds1[v]'hv ≤ N_new := fun v hv => by
    by_cases hlt : v < st1.vCur
    · rw [hb1_lt v hlt]; exact Nat.min_le_right _ _
    · have hv_eq : v = st1.vCur := by omega
      subst hv_eq; rw [hb1_top]
  have hb1_mono : ∀ v₁ v₂ (h1 : v₁ < v₂) (h2 : v₂ < bounds1.length),
      bounds1[v₁]'(by omega) ≤ bounds1[v₂]'h2 := fun v₁ v₂ h1 h2 => by
    by_cases hv2 : v₂ < st1.vCur
    · rw [hb1_lt v₁ (by omega), hb1_lt v₂ hv2]
      have h0 := hbmono0 v₁ v₂ h1 (by omega); omega
    · have hv2_eq : v₂ = st1.vCur := by omega
      subst hv2_eq; rw [hb1_lt v₁ (by omega), hb1_top]; exact Nat.min_le_right _ _
  -- Step 3: Clean invalid chains `≥ N_new` in `latestSg`.
  have hp2_raw := case5D_cleanLatest_spec hinv1 (by rw [hi1]; exact hrep.hinit_bd)
    (by rw [hN1]; exact hle_st) hwf10_1 hread1
  rcases hp2_eq : case5DCleanLatest st1 N_new with ⟨st2, cLatest⟩
  rw [hp2_eq] at hp2_raw; dsimp only at hp2_raw
  obtain ⟨hinv2, hN2, ht2, hi2, hbb2, hbe2, h01_2, h10_2, hvd2_eq, hvc2, _, hwf10_2,
      hclean2, hread2, hG2, h01_cnt2, hpot2⟩ := hp2_raw
  -- Step 4: Construct `st3` (move `curFull` → `verSgs oldV`, relink `latestSg` → `newV`).
  set oldV := st2.vCur
  set newV := oldV + 1
  set p3 :=
    match st2.latestSg with
    | none => (st2.sgMap, Function.update st2.verChainCnt newV 0)
    | some lid =>
      match st2.sgMap lid with
      | none => (st2.sgMap, Function.update st2.verChainCnt newV 0)
      | some le =>
        (Function.update st2.sgMap lid (some { le with ver := newV }),
          Function.update
            (Function.update st2.verChainCnt oldV (st2.verChainCnt oldV - le.idx.size))
            newV le.idx.size)
  set sgMap3 := p3.1
  set verCnt3 := p3.2
  set st3 : DynBlockState w :=
    { st2 with
        numBlocks := N_new, verDict := vd1, vCur := newV,
        sgMap := sgMap3, verSgs := Function.update st2.verSgs oldV st2.curFull,
        curFull := [], verChainCnt := verCnt3 }
  have hlat_not_old2 : ∀ lid, st2.latestSg = some lid →
      ∀ u < oldV, lid ∉ st2.verSgs u := fun lid hl u hu hmu => by
    obtain ⟨e1, he1, _, hv1, _, _⟩ := hinv2.hlatest lid hl
    obtain ⟨e2, he2, _, hv2, _⟩ := (hinv2.hver_sgs u hu).2 lid hmu
    rw [he1] at he2; cases he2; omega
  have hlat_not_cf2 : ∀ lid, st2.latestSg = some lid → lid ∉ st2.curFull := fun lid hl hm => by
    have hnd := hinv2.hnd_all
    simp only [allActiveSgIds_eq] at hnd
    simp only [Option.toList_none, List.append_nil, hl, Option.toList_some] at hnd
    exact (List.nodup_append.mp hnd).2.2 lid (List.mem_append_right _ hm) lid (by simp) rfl
  have hp3_props :
      (∀ id, st2.latestSg ≠ some id → sgMap3 id = st2.sgMap id) ∧
      (∀ lid le, st2.latestSg = some lid → st2.sgMap lid = some le →
        sgMap3 lid = some { le with ver := newV }) ∧
      (∀ id, (sgMap3 id).isSome ↔ (st2.sgMap id).isSome) ∧
      verCnt3 oldV = sgListChains st2.sgMap st2.curFull ∧
      verCnt3 newV =
        (match st2.latestSg with
          | none => 0
          | some lid => match st2.sgMap lid with | none => 0 | some le => le.idx.size) ∧
      (∀ u, u ≠ oldV → u ≠ newV → verCnt3 u = st2.verChainCnt u) := by
    cases hl : st2.latestSg with
    | none =>
      have hcnt_old : st2.verChainCnt oldV = sgListChains st2.sgMap st2.curFull := by
        have h1 := hinv2.hcur_cnt; simp only [curChains_eq] at h1
        simp only [hl, Nat.add_zero] at h1; exact h1
      refine ⟨fun _ _ => by simp [sgMap3, p3, hl], fun _ _ h => by simp at h,
        fun _ => by simp [sgMap3, p3, hl],
        by simp [verCnt3, p3, hl, Function.update_of_ne (show oldV ≠ newV by omega), hcnt_old],
        by simp [verCnt3, p3, hl],
        fun u _ h2 => by simp [verCnt3, p3, hl, Function.update_of_ne h2]⟩
    | some lid =>
      obtain ⟨le, hle, _, _, _, _⟩ := hinv2.hlatest lid hl
      have hcnt_old : st2.verChainCnt oldV = sgListChains st2.sgMap st2.curFull + le.idx.size := by
        have h1 := hinv2.hcur_cnt; simp only [curChains_eq] at h1
        simp only [hl, hle] at h1; exact h1
      have hsg_eq : sgMap3 = Function.update st2.sgMap lid (some { le with ver := newV }) := by
        simp [sgMap3, p3, hl, hle]
      have hvc_eq : verCnt3 = Function.update
          (Function.update st2.verChainCnt oldV (st2.verChainCnt oldV - le.idx.size))
          newV le.idx.size := by simp [verCnt3, p3, hl, hle]
      refine ⟨fun id hid => by
          rw [hsg_eq]; exact Function.update_of_ne (fun h => hid (by rw [h])) _ _,
        fun lid' le' h1 h2 => by
          cases h1; rw [hle] at h2; cases h2; rw [hsg_eq]; simp,
        fun id => by
          rw [hsg_eq]
          by_cases hid : id = lid
          · subst id; simp [hle]
          · rw [Function.update_of_ne hid],
        by rw [hvc_eq, Function.update_of_ne (show oldV ≠ newV by omega), Function.update_self,
            hcnt_old]; omega,
        by rw [hvc_eq, Function.update_self]; dsimp only; rw [hle],
        fun u h1 h2 => by rw [hvc_eq, Function.update_of_ne h2, Function.update_of_ne h1]⟩
  have hact3_eq : allActiveSgIds st3 = allActiveSgIds st2 := by
    simp only [allActiveSgIds_eq]; dsimp only [st3]
    rw [show newV = oldV + 1 from rfl, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Function.update_self, List.append_nil]
    congr 2
    refine List.flatMap_congr fun u hu => ?_
    have hu_lt := List.mem_range.mp hu
    exact Function.update_of_ne (by omega) _ _
  have hsg_old3 : ∀ u < oldV, sgListChains sgMap3 (st2.verSgs u) =
      sgListChains st2.sgMap (st2.verSgs u) := fun u hu =>
    sgListChains_congr fun id hid => hp3_props.1 id fun hl => hlat_not_old2 id hl u hu hid
  have hsg_cf3 : sgListChains sgMap3 st2.curFull = sgListChains st2.sgMap st2.curFull :=
    sgListChains_congr fun id hid => hp3_props.1 id fun hl => hlat_not_cf2 id hl hid
  have hmiss_old3 : ∀ u < oldV, sgListMissing sgMap3 (st2.verSgs u) =
      sgListMissing st2.sgMap (st2.verSgs u) := fun u hu =>
    sgListMissing_congr fun id hid => hp3_props.1 id fun hl => hlat_not_old2 id hl u hu hid
  have hmiss_cf3 : sgListMissing sgMap3 st2.curFull = sgListMissing st2.sgMap st2.curFull :=
    sgListMissing_congr fun id hid => hp3_props.1 id fun hl => hlat_not_cf2 id hl hid
  have hcur3_eq : curChains st3 =
      (match st2.latestSg with
        | none => 0
        | some lid => match st2.sgMap lid with | none => 0 | some le => le.idx.size) := by
    simp only [curChains_eq]; dsimp only [st3]; simp only [sgListChains_nil, Nat.zero_add]
    cases hl : st2.latestSg with
    | none => rfl
    | some lid =>
      obtain ⟨le, hle, _, _, _, _⟩ := hinv2.hlatest lid hl
      dsimp only; rw [hp3_props.2.1 lid le hl hle, hle]
  have hlive3_rel : ∀ id e2 e3 (s : Fin w) bu, st2.sgMap id = some e2 → st3.sgMap id = some e3 →
      e2.idx.vals s = some bu →
      e3.idx = e2.idx ∧ e3.partner = e2.partner ∧
      isChainLive st3 e3.ver bu = (isChainLive st2 e2.ver bu && decide (bu < N_new)) := by
    intro id e2 e3 s bu he2 he3 hv2
    by_cases hl : st2.latestSg = some id
    · dsimp only [st3] at he3; rw [hp3_props.2.1 id e2 hl he2] at he3; cases he3
      obtain ⟨e', he', _, hv', _, _⟩ := hinv2.hlatest id hl
      rw [he2] at he'; cases he'
      have hbu_lt : bu < N_new := hclean2 id e2 hl he2 s bu hv2
      refine ⟨rfl, rfl, ?_⟩
      simp only [isChainLive_eq]; simp [st3, hv', hbu_lt]
    · dsimp only [st3] at he3; rw [hp3_props.1 id hl, he2] at he3; cases he3
      have hdom := (hinv2.hdom id).mpr (by simp [he2])
      simp only [Option.toList_none, List.append_nil, mem_allActiveSgIds_iff, hl, or_false] at hdom
      refine ⟨rfl, rfl, ?_⟩
      rcases hdom with ⟨u, hu, hmu⟩ | hcf
      · obtain ⟨e', he', _, hv', _⟩ := (hinv2.hver_sgs u hu).2 id hmu
        rw [he2] at he'; cases he'
        have hu_lt1 : u < bounds1.length := by rw [hb1_len, ← hvc2]; omega
        have hu_lt0 : u < bounds.length := by rw [hblen0, ← hvc1, ← hvc2]; omega
        have hmb2 : st2.verDict.minbound u = bounds[u]'hu_lt0 :=
          verDictRep_minbound_eq hw0 (hvd2_eq ▸ hvd_rep1) hu_lt0
        have hmb3 : vd1.minbound u = min (bounds[u]'hu_lt0) N_new :=
          (verDictRep_minbound_eq hw0 hvd_rep_new hu_lt1).trans
            (hb1_lt u (by rw [← hvc2]; exact hu))
        simp only [isChainLive_eq]
        have hvc3 : st3.vCur = newV := rfl
        have hvc2' : st2.vCur = oldV := rfl
        have hvd3 : st3.verDict = vd1 := rfl
        rw [hv', hvc3, hvc2', hvd3]
        simp only [show ¬(u = newV) by omega, show ¬(u = oldV) by omega, ↓reduceIte,
          hmb2, hmb3, Nat.lt_min]
        by_cases h1 : bu < bounds[u]'hu_lt0 <;> by_cases h2 : bu < N_new <;> simp [h1, h2]
      · obtain ⟨e', he', _, hv', _⟩ := hinv2.hcur_full id hcf
        rw [he2] at he'; cases he'
        have ho_lt1 : oldV < bounds1.length := by rw [hb1_len, ← hvc2]; omega
        have htop_o : bounds1[oldV]'ho_lt1 = N_new := by
          have hml : (bounds.map (min · N_new)).length = oldV := by simp [hblen0, hvc1, hvc2]
          simp only [bounds1, List.getElem_append_right (le_of_eq hml), hml, Nat.sub_self,
            List.getElem_cons_zero]
        have hmb3 : vd1.minbound oldV = N_new :=
          (verDictRep_minbound_eq hw0 hvd_rep_new ho_lt1).trans htop_o
        simp only [isChainLive_eq]
        have hvc3 : st3.vCur = newV := rfl
        have hvc2' : st2.vCur = oldV := rfl
        have hvd3 : st3.verDict = vd1 := rfl
        rw [hv', hvc3, hvc2', hvd3]
        simp only [show ¬(oldV = newV) by omega, ↓reduceIte, hmb3, Bool.true_and]
  have hinv3 : SgStoreInv w st3 N_new none 0 :=
    { huc := hinv2.huc, hfull := hinv2.hfull, ht_le := by dsimp only [st3]; rw [ht2, ht1]; omega,
      hw13 := hw13, hmax_bd := hN_bd, hmem_bd := hinv2.hmem_bd, hbv_base := hinv2.hbv_base,
      hbv_end := by dsimp only [st3]; rw [hbe2, hbe1]; omega,
      hvd := ⟨bounds1, hvd_rep_new, by dsimp only [st3, newV]; rw [hb1_len, hvc2],
        by dsimp only [st3, newV]; omega⟩,
      hnd_all := by
        simp only [Option.toList_none, List.append_nil, hact3_eq]; simpa using hinv2.hnd_all,
      hdom := fun id => by
        simp only [Option.toList_none, List.append_nil, hact3_eq]
        have hd2 : id ∈ allActiveSgIds st2 ↔ (st2.sgMap id).isSome := by simpa using hinv2.hdom id
        exact hd2.trans (hp3_props.2.2.1 id).symm,
      hfree_nd := hinv2.hfree_nd,
      hfree_disj := fun id hid => by
        simp only [Option.toList_none, List.append_nil, hact3_eq]
        simpa using hinv2.hfree_disj id hid,
      hact_lt := fun id hid => by
        simp only [Option.toList_none, List.append_nil, hact3_eq] at hid
        exact hinv2.hact_lt id (by simpa using hid),
      hnext_eq := by
        have htot_eq : sgTotalCount st3 = sgTotalCount st2 := by
          simp only [sgTotalCount_eq]; dsimp only [st3]
          rw [show newV = oldV + 1 from rfl, Finset.sum_range_succ, Function.update_self]
          have hs : (Finset.range oldV).sum
                (fun v => (Function.update st2.verSgs oldV st2.curFull v).length) =
              (Finset.range oldV).sum (fun v => (st2.verSgs v).length) :=
            Finset.sum_congr rfl fun u hu => by
              rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hu))]
          rw [hs]; change (Finset.range oldV).sum (fun v => (st2.verSgs v).length) +
            st2.curFull.length + 0 + (if st2.latestSg.isSome then 1 else 0) =
            (Finset.range oldV).sum (fun v => (st2.verSgs v).length) +
            st2.curFull.length + (if st2.latestSg.isSome then 1 else 0)
          omega
        have h0 := hinv2.hnext_eq
        simp only [Option.toList_none, List.length_nil, Nat.add_zero] at h0 ⊢
        rw [htot_eq]; exact h0,
      hnext_bd := hinv2.hnext_bd,
      hver_hi := fun v hv => by
        dsimp only [st3, newV] at hv ⊢
        rw [Function.update_of_ne (by omega)]
        exact hinv2.hver_hi v (by omega),
      hcnt_hi := fun v hv => by
        dsimp only [st3] at hv ⊢
        rw [hp3_props.2.2.2.2.2 v (by omega) (by omega)]
        exact hinv2.hcnt_hi v (by omega),
      hver_sgs := fun v hv => by
        dsimp only [st3] at hv ⊢
        simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
        by_cases hvo : v = oldV
        · subst hvo
          rw [Function.update_self, hp3_props.2.2.2.1, hsg_cf3]
          refine ⟨rfl, fun id hid => ?_⟩
          obtain ⟨e, he, he_inv, hver, hsz⟩ := hinv2.hcur_full id hid
          exact ⟨e, (hp3_props.1 id fun hl => hlat_not_cf2 id hl hid).trans he,
            he_inv, hver, by omega⟩
        · have hv_lt : v < oldV := by omega
          rw [Function.update_of_ne hvo, hp3_props.2.2.2.2.2 v hvo (by omega), hsg_old3 v hv_lt]
          have h0 := hinv2.hver_sgs v hv_lt
          simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte,
            Nat.add_zero] at h0
          refine ⟨h0.1, fun id hid => ?_⟩
          obtain ⟨e, he, he_inv, hver, hpos⟩ := h0.2 id hid
          exact ⟨e, (hp3_props.1 id fun hl => hlat_not_old2 id hl v hv_lt hid).trans he,
            he_inv, hver, hpos⟩,
      hcur_cnt := by dsimp only [st3]; rw [hcur3_eq, hp3_props.2.2.2.2.1],
      hcur_full := fun _ h => by simp [st3] at h,
      hlatest := fun lid hl => by
        dsimp only [st3] at hl ⊢
        obtain ⟨le, hle, hinv_e, _, hpos, hltw⟩ := hinv2.hlatest lid hl
        exact ⟨{ le with ver := newV }, hp3_props.2.1 lid le hl hle, hinv_e, rfl, hpos, hltw⟩,
      hextra := fun _ h => by simp at h,
      hwf := fun sgId e3 s Bu he3 hv3 => by
        have his2 : (st2.sgMap sgId).isSome :=
          (hp3_props.2.2.1 sgId).mp (by dsimp only [st3] at he3; simp [he3])
        cases he2 : st2.sgMap sgId with
        | none => rw [he2] at his2; simp at his2
        | some e2 =>
          have hidx_eq : e3.idx = e2.idx ∧ e3.partner = e2.partner := by
            by_cases hl : st2.latestSg = some sgId
            · dsimp only [st3] at he3
              rw [hp3_props.2.1 sgId e2 hl he2] at he3; cases he3; exact ⟨rfl, rfl⟩
            · dsimp only [st3] at he3
              rw [hp3_props.1 sgId hl, he2] at he3; cases he3; exact ⟨rfl, rfl⟩
          have hv2 : e2.idx.vals s = some Bu := hidx_eq.1 ▸ hv3
          obtain ⟨_, _, hlv_rel⟩ := hlive3_rel sgId e2 e3 s Bu he2 he3 hv2
          have hw2 := hinv2.hwf sgId e2 s Bu he2 hv2
          rw [hidx_eq.2]
          refine ⟨hw2.1, hw2.2.1, hw2.2.2.1, hw2.2.2.2.1, fun id' e3' s' Bu' he3' hv3' hp' => ?_,
            fun hlv3 => ?_⟩
          · have his2' : (st2.sgMap id').isSome :=
              (hp3_props.2.2.1 id').mp (by dsimp only [st3] at he3'; simp [he3'])
            cases he2' : st2.sgMap id' with
            | none => rw [he2'] at his2'; simp at his2'
            | some e2' =>
              have hi' : e3'.idx = e2'.idx ∧ e3'.partner = e2'.partner := by
                by_cases hl : st2.latestSg = some id'
                · dsimp only [st3] at he3'; rw [hp3_props.2.1 id' e2' hl he2'] at he3'
                  cases he3'; exact ⟨rfl, rfl⟩
                · dsimp only [st3] at he3'; rw [hp3_props.1 id' hl, he2'] at he3'
                  cases he3'; exact ⟨rfl, rfl⟩
              exact hw2.2.2.2.2.1 id' e2' s' Bu' he2' (hi'.1 ▸ hv3') (hi'.2 ▸ hp')
          · rw [hlv_rel, Bool.and_eq_true, decide_eq_true_eq] at hlv3
            obtain ⟨h1, _, h3, h4, h5, h6⟩ := hw2.2.2.2.2.2 hlv3.1
            refine ⟨h1, hlv3.2, h3, h4, h5, fun id' e3' s' he3' hv3' hlv3' => ?_⟩
            have his2' : (st2.sgMap id').isSome :=
              (hp3_props.2.2.1 id').mp (by dsimp only [st3] at he3'; simp [he3'])
            cases he2' : st2.sgMap id' with
            | none => rw [he2'] at his2'; simp at his2'
            | some e2' =>
              have hi' : e3'.idx = e2'.idx ∧ e3'.partner = e2'.partner := by
                by_cases hl : st2.latestSg = some id'
                · dsimp only [st3] at he3'; rw [hp3_props.2.1 id' e2' hl he2'] at he3'
                  cases he3'; exact ⟨rfl, rfl⟩
                · dsimp only [st3] at he3'; rw [hp3_props.1 id' hl, he2'] at he3'
                  cases he3'; exact ⟨rfl, rfl⟩
              obtain ⟨_, _, hlv_rel'⟩ := hlive3_rel id' e2' e3' s' Bu he2' he3' (hi'.1 ▸ hv3')
              rw [hlv_rel', Bool.and_eq_true] at hlv3'
              exact h6 id' e2' s' he2' (hi'.1 ▸ hv3') hlv3'.1 }
  have hread3 : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st3 i).1 = mb'.val i := by
    intro i hi_lt
    change (dynBlockRead st3 i).1 = mb.val i
    rw [← hread2 i hi_lt]
    have hB_ltN : i / dynBlockLayout.b < N_new :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
    set B := i / dynBlockLayout.b
    by_cases hBt : B < st2.threshold
    · have h10_eq : isBv10Written st3 B = isBv10Written st2 B := rfl
      cases h10 : isBv10Written st2 B with
      | true =>
        rw [chainRead_lt_bv10 st3 hinv3.hfull hBt (h10_eq.trans h10),
          chainRead_lt_bv10 st2 hinv2.hfull hBt h10]
      | false =>
        cases hlw2 : lookupSgWritten st2 B with
        | none =>
          have hlw3 : lookupSgWritten st3 B = none := by
            refine (sgStore_lookupSgWritten_none_iff hinv3 B).mpr fun id' e3' s' bu' he3' hv3' => ?_
            have his2' : (st2.sgMap id').isSome :=
              (hp3_props.2.2.1 id').mp (by dsimp only [st3] at he3'; simp [he3'])
            cases he2' : st2.sgMap id' with
            | none => rw [he2'] at his2'; simp at his2'
            | some e2' =>
              have hi' : e3'.idx = e2'.idx ∧ e3'.partner = e2'.partner := by
                by_cases hl : st2.latestSg = some id'
                · dsimp only [st3] at he3'; rw [hp3_props.2.1 id' e2' hl he2'] at he3'
                  cases he3'; exact ⟨rfl, rfl⟩
                · dsimp only [st3] at he3'; rw [hp3_props.1 id' hl, he2'] at he3'
                  cases he3'; exact ⟨rfl, rfl⟩
              rw [hi'.2]
              exact (sgStore_lookupSgWritten_none_iff hinv2 B).mp hlw2 id' e2' s' bu' he2'
                (hi'.1 ▸ hv3')
          rw [chainRead_lt_plain st3 hinv3.hfull hBt (h10_eq.trans h10) hlw3,
            chainRead_lt_plain st2 hinv2.hfull hBt h10 hlw2]
        | some val =>
          rcases val with ⟨id', s', e2', bu'⟩
          obtain ⟨he2', hv2', hp2'⟩ :=
            (sgStore_lookupSgWritten_some_iff hinv2 B id' s' e2' bu').mp hlw2
          have his3' : (st3.sgMap id').isSome := (hp3_props.2.2.1 id').mpr (by simp [he2'])
          cases he3' : st3.sgMap id' with
          | none => rw [he3'] at his3'; simp at his3'
          | some e3' =>
            obtain ⟨hi', hp', _⟩ := hlive3_rel id' e2' e3' s' bu' he2' he3' hv2'
            have hlw3 : lookupSgWritten st3 B = some (id', s', e3', bu') :=
              (sgStore_lookupSgWritten_some_iff hinv3 B id' s' e3' bu').mpr
                ⟨he3', hi'.symm ▸ hv2', (congrFun hp' s').trans hp2'⟩
            rw [chainRead_lt_sg st3 hinv3.hfull hBt (h10_eq.trans h10) hlw3,
              chainRead_lt_sg st2 hinv2.hfull hBt h10 hlw2]
    · have hge : st2.threshold ≤ B := by omega
      by_cases h01 : st2.bvBase ≤ B ∧ B < st2.bvEnd ∧ st2.bv01.testBit (B - st2.bvBase) = true
      · rw [chainRead_ge_bv01 st3 hinv3.hfull hge h01.1 h01.2.1 h01.2.2,
          chainRead_ge_bv01 st2 hinv2.hfull hge h01.1 h01.2.1 h01.2.2]
      · by_cases h10 : st2.bvBase ≤ B ∧ B < st2.bvEnd ∧ st2.bv10.testBit (B - st2.bvBase) = true
        · have h01f : st2.bv01.testBit (B - st2.bvBase) = false := by
            cases hb : st2.bv01.testBit (B - st2.bvBase) with
            | false => rfl
            | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
          rw [chainRead_ge_bv10 st3 hinv3.hfull hge h10.1 h10.2.1 h01f h10.2.2,
            chainRead_ge_bv10 st2 hinv2.hfull hge h10.1 h10.2.1 h01f h10.2.2]
        · cases hlu2 : lookupSgUnwritten st2 B with
          | none =>
            have hlu3 : lookupSgUnwritten st3 B = none := by
              refine (sgStore_lookupSgUnwritten_none_iff hinv3 hB_ltN).mpr
                fun id' e3' s' he3' hv3' => ?_
              have his2' : (st2.sgMap id').isSome :=
                (hp3_props.2.2.1 id').mp (by dsimp only [st3] at he3'; simp [he3'])
              cases he2' : st2.sgMap id' with
              | none => rw [he2'] at his2'; simp at his2'
              | some e2' =>
                have hi' : e3'.idx = e2'.idx ∧ e3'.partner = e2'.partner := by
                  by_cases hl : st2.latestSg = some id'
                  · dsimp only [st3] at he3'; rw [hp3_props.2.1 id' e2' hl he2'] at he3'
                    cases he3'; exact ⟨rfl, rfl⟩
                  · dsimp only [st3] at he3'; rw [hp3_props.1 id' hl, he2'] at he3'
                    cases he3'; exact ⟨rfl, rfl⟩
                obtain ⟨_, _, hlv_rel⟩ := hlive3_rel id' e2' e3' s' B he2' he3' (hi'.1 ▸ hv3')
                have hlv2 := (sgStore_lookupSgUnwritten_none_iff hinv2
                  (by rw [hN2, hN1]; omega)).mp hlu2 id' e2' s' he2' (hi'.1 ▸ hv3')
                rw [hlv_rel, hlv2]; rfl
            rw [chainRead_ge_00 st3 hinv3.hfull hge h01 h10 hlu3,
              chainRead_ge_00 st2 hinv2.hfull hge h01 h10 hlu2]
          | some val =>
            rcases val with ⟨id', s', e2', bw'⟩
            obtain ⟨_, he2', hv2', hp2', hlv2⟩ :=
              (sgStore_lookupSgUnwritten_some_iff hinv2 B id' s' e2' bw').mp hlu2
            have his3' : (st3.sgMap id').isSome := (hp3_props.2.2.1 id').mpr (by simp [he2'])
            cases he3' : st3.sgMap id' with
            | none => rw [he3'] at his3'; simp at his3'
            | some e3' =>
              obtain ⟨hi', hp', hlv_rel⟩ := hlive3_rel id' e2' e3' s' B he2' he3' hv2'
              have hlu3 : lookupSgUnwritten st3 B = some (id', s', e3', bw') :=
                (sgStore_lookupSgUnwritten_some_iff hinv3 B id' s' e3' bw').mpr
                  ⟨hB_ltN, he3', hi'.symm ▸ hv2', (congrFun hp' s').trans hp2',
                    by rw [hlv_rel, hlv2]; simp [hB_ltN]⟩
              rw [chainRead_ge_sg st3 hinv3.hfull hge h01 h10 hlu3,
                chainRead_ge_sg st2 hinv2.hfull hge h01 h10 hlu2]
  -- Potential bound from `st` to `st3`: `cBv + cAdd + cLatest + Φ(st3) ≤ 292 + Φ(st)`.
  have hpot3_le : cBv + cAdd + cLatest + dynBlockPot w st3 ≤ 292 + dynBlockPot w st := by
    have hbv10_eq : activeBv10Count st3 = activeBv10Count st2 := rfl
    have htot3 : sgTotalChains st3 = sgTotalChains st2 := by
      simp only [sgTotalChains_eq, oldChains_eq, curChains_eq]; dsimp only [st3]
      rw [show newV = oldV + 1 from rfl, Finset.sum_range_succ, Function.update_self, hsg_cf3]
      have hs : (Finset.range oldV).sum
            (fun u => sgListChains sgMap3 (Function.update st2.verSgs oldV st2.curFull u)) =
          (Finset.range oldV).sum (fun u => sgListChains st2.sgMap (st2.verSgs u)) :=
        Finset.sum_congr rfl fun u hu => by
          rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hu)),
            hsg_old3 u (Finset.mem_range.mp hu)]
      rw [hs]; simp only [sgListChains_nil, Nat.zero_add]
      have hst2_old : (Finset.range st2.vCur).sum (fun u => sgListChains st2.sgMap (st2.verSgs u)) =
          (Finset.range oldV).sum (fun u => sgListChains st2.sgMap (st2.verSgs u)) := rfl
      rw [hst2_old]
      cases hl : st2.latestSg with
      | none => dsimp only; omega
      | some lid =>
        obtain ⟨le, hle, _, _, _, _⟩ := hinv2.hlatest lid hl
        dsimp only; rw [hp3_props.2.1 lid le hl hle, hle]; dsimp only; omega
    have hmiss3 : sgMissingSlots st3 = sgMissingSlots st2 := by
      simp only [sgMissingSlots_eq]; dsimp only [st3]
      rw [show newV = oldV + 1 from rfl, Finset.sum_range_succ, Function.update_self, hmiss_cf3]
      have hs : (Finset.range oldV).sum
            (fun u => sgListMissing sgMap3 (Function.update st2.verSgs oldV st2.curFull u)) =
          (Finset.range oldV).sum (fun u => sgListMissing st2.sgMap (st2.verSgs u)) :=
        Finset.sum_congr rfl fun u hu => by
          rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hu)),
            hmiss_old3 u (Finset.mem_range.mp hu)]
      rw [hs]; simp; rfl
    have hgold3 : sgGoldNum st3 ≤ sgGoldNum st2 + w := by
      have hlat_le : curChains st3 ≤ w := by
        rw [hcur3_eq]
        cases hl : st2.latestSg with
        | none => exact Nat.zero_le w
        | some lid =>
          obtain ⟨le, hle, _, _, _, hltw⟩ := hinv2.hlatest lid hl
          dsimp only; rw [hle]; dsimp only; omega
      simp only [sgGoldNum_eq]
      rw [show st3.vCur = oldV + 1 from rfl, show st3.sgMap = sgMap3 from rfl,
        show st3.verSgs = Function.update st2.verSgs oldV st2.curFull from rfl]
      rw [Finset.sum_range_succ, Function.update_self, hsg_cf3]
      have hs : (Finset.range oldV).sum
            (fun u => u * sgListChains sgMap3 (Function.update st2.verSgs oldV st2.curFull u)) =
          (Finset.range oldV).sum (fun u => u * sgListChains st2.sgMap (st2.verSgs u)) :=
        Finset.sum_congr rfl fun u hu => by
          rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hu)),
            hsg_old3 u (Finset.mem_range.mp hu)]
      rw [hs]
      have hcur2_split : curChains st2 = sgListChains st2.sgMap st2.curFull + curChains st3 := by
        rw [hcur3_eq]; simp only [curChains_eq]; rfl
      rw [hcur2_split, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have hst2_g : (Finset.range st2.vCur).sum
            (fun u => u * sgListChains st2.sgMap (st2.verSgs u)) =
          (Finset.range oldV).sum (fun u => u * sgListChains st2.sgMap (st2.verSgs u)) := rfl
      have hvc2_o : st2.vCur = oldV := rfl
      rw [hst2_g, hvc2_o]; omega
    have hgold_div : (6 * sgGoldNum st3) / w ≤ (6 * sgGoldNum st2) / w + 6 := by
      have h1 : 6 * sgGoldNum st3 ≤ 6 * sgGoldNum st2 + 6 * w := by omega
      have h2 := Nat.div_le_div_right (c := w) h1
      rw [Nat.add_mul_div_right _ _ hw0] at h2; exact h2
    have hpot_st2_eq : dynBlockPot w st2 =
        120 * sgTotalChains st2 + 40 * activeBv10Count st2 + 40 * sgMissingSlots st2 +
        40 * oldV + 40 * ((6 * sgGoldNum st2) / w) + 6 * bitsetPopcount st1.verDict.R w := by
      simp only [dynBlockPot_eq]; rw [hvd2_eq]
    have hpot_st3_eq : dynBlockPot w st3 =
        120 * sgTotalChains st2 + 40 * activeBv10Count st2 + 40 * sgMissingSlots st2 +
        40 * (oldV + 1) + 40 * ((6 * sgGoldNum st3) / w) + 6 * bitsetPopcount vd1.R w := by
      simp only [dynBlockPot_eq]; rw [hbv10_eq, htot3, hmiss3]
    rw [hpot_st3_eq]; rw [hpot_st2_eq] at hpot2; omega
  have hfree3 : dynFreeBlocks st3 = newFree := by
    simp only [dynFreeBlocks_eq]; dsimp only [st3]
    have h01_3 : activeBv01Count st3 = bv01Surv := by
      change activeBv01Count st2 = bv01Surv; rw [h01_cnt2, h01_1]
    rw [h01_3, ht2, ht1]
  have hG3 : sgTotalCount st3 ≤ sgTotalCount st := by
    have htot_eq : sgTotalCount st3 = sgTotalCount st2 := by
      simp only [sgTotalCount_eq]; dsimp only [st3]
      rw [show newV = oldV + 1 from rfl, Finset.sum_range_succ, Function.update_self]
      have hs : (Finset.range oldV).sum
            (fun v => (Function.update st2.verSgs oldV st2.curFull v).length) =
          (Finset.range oldV).sum (fun v => (st2.verSgs v).length) :=
        Finset.sum_congr rfl fun u hu => by
          rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hu))]
      rw [hs]; change (Finset.range oldV).sum (fun v => (st2.verSgs v).length) +
        st2.curFull.length + 0 + (if st2.latestSg.isSome then 1 else 0) =
        (Finset.range oldV).sum (fun v => (st2.verSgs v).length) +
        st2.curFull.length + (if st2.latestSg.isSome then 1 else 0)
      omega
    omega
  have hcur3_bound : curChains st3 ≤ if st3.latestSg.isSome then w else 0 := by
    rw [hcur3_eq]; dsimp only [st3]
    cases hl : st2.latestSg with
    | none => simp
    | some lid =>
      obtain ⟨le, hle, _, _, _, hltw⟩ := hinv2.hlatest lid hl
      simp only [Option.isSome_some, ↓reduceIte, hle]; omega
  have hG3_sum : oldSubgroups st3 + (if st3.latestSg.isSome then 1 else 0) ≤ sgTotalCount st := by
    have h1 : sgTotalCount st3 = oldSubgroups st3 + 0 + (if st3.latestSg.isSome then 1 else 0) := by
      simp only [sgTotalCount_eq, oldSubgroups_eq]; rfl
    omega
  have hbv_win3 :
      st3.bvBase ≤ st3.threshold ∧ st3.bvBase ≤ st3.bvEnd ∧ st3.bvEnd ≤ N_new ∧
      st3.bvEnd - st3.bvBase ≤ 64 * w ∧
      (∀ k, st3.bvEnd - st3.bvBase ≤ k →
        st3.bv01.testBit k = false ∧ st3.bv10.testBit k = false) := by
    dsimp only [st3]; rw [hbb2, ht2, hbe2, h01_2, h10_2]; exact hbv_win1
  have hbv01_birth3 :
      ∃ birth : ℕ → ℕ,
        (∀ B, st3.threshold ≤ B → B < st3.bvEnd → st3.bv01.testBit (B - st3.bvBase) = true →
          birth B + 2 ≤ st3.threshold ∧ B < birth B + 64 * w) ∧
        (∀ B₁ B₂, st3.threshold ≤ B₁ → B₁ < st3.bvEnd → st3.bv01.testBit (B₁ - st3.bvBase) = true →
          st3.threshold ≤ B₂ → B₂ < st3.bvEnd → st3.bv01.testBit (B₂ - st3.bvBase) = true →
          B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁) := by
    dsimp only [st3]; rw [ht2, hbe2, hbb2, h01_2]; exact hbv01_birth1
  have hbody : dynBlockShrink st N_new =
      if newV = 2 * w then
        let r := purifyState st3 N_new
        (r.1, cBv + cAdd + cLatest + r.2 + 65)
      else (st3, cBv + cAdd + cLatest + 65) := by
    rw [dynBlockShrink_of_chain hcore.hfull huc]
    simp only [hNt, ↓reduceIte]
    have hfg : ¬((N_new - st.threshold) -
        bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold) ≤
        32 * w) := hfree_gt
    have hgl : ¬(8 * (sgTotalCount st * w + w) >
        (N_new - st.threshold) -
          bvPopcount (st.bv01 >>> (st.threshold - st.bvBase))
            (min st.bvEnd N_new - st.threshold)) := hG_le
    simp only [hfg, hgl, ↓reduceIte]
    change (let p := case5DPreclean st N_new
      let pAdd := verDictStep 3 w p.1.verDict (.add N_new)
      let p2 := case5DCleanLatest p.1 N_new
      let oldV := p2.1.vCur
      let newV := oldV + 1
      let p3 :=
        match p2.1.latestSg with
        | none => (p2.1.sgMap, Function.update p2.1.verChainCnt newV 0)
        | some lid =>
          match p2.1.sgMap lid with
          | none => (p2.1.sgMap, Function.update p2.1.verChainCnt newV 0)
          | some le =>
            (Function.update p2.1.sgMap lid (some { le with ver := newV }),
              Function.update
                (Function.update p2.1.verChainCnt oldV (p2.1.verChainCnt oldV - le.idx.size))
                newV le.idx.size)
      let st3' : DynBlockState w :=
        { p2.1 with
            numBlocks := N_new, verDict := pAdd.1, vCur := newV,
            sgMap := p3.1, verSgs := Function.update p2.1.verSgs oldV p2.1.curFull,
            curFull := [], verChainCnt := p3.2 }
      if newV = 2 * w then
        let r := purifyState st3' N_new
        (r.1, p.2 + pAdd.2.2 + p2.2 + r.2 + 65)
      else (st3', p.2 + pAdd.2.2 + p2.2 + 65)) = _
    rw [hp1_eq]; dsimp only
    rw [hpAdd_eq, hp2_eq]
  rw [hbody]; dsimp only
  by_cases hpur : newV = 2 * w
  · simp only [hpur, ↓reduceIte]
    obtain ⟨hcore4, hold4, _, hcur4, hfree4, hpot4⟩ :=
      purifyState_spec (mb := mb') hinv3 rfl rfl (hi2.trans (hi1.trans hrep.hinit))
        (by dsimp only [st3]; rw [hi2, hi1]; exact hrep.hinit_bd)
        (by dsimp only [st3]; rw [ht2, ht1]; omega) hN_bd hread3 hbv_win3 hbv01_birth3 hwf10_2
        hvd_rep_new (hb1_len.trans (by omega)) hb1_le hb1_mono hpur rfl
    refine ⟨rep_of_case5D_core hcore4 hold4 (by rw [hcur4]; exact hcur3_bound) hG3_sum
      (hfree4.trans hfree3) (by omega) (by omega), ?_⟩
    omega
  · simp only [hpur, ↓reduceIte]
    have hcore3 : ChainCoreRep w mb' st3 :=
      { hN := rfl, hinit := hi2.trans (hi1.trans hrep.hinit),
        hinit_bd := by dsimp only [st3]; rw [hi2, hi1]; exact hrep.hinit_bd,
        hfull := hinv3.hfull, huc := hinv3.huc,
        ht_lt := by dsimp only [st3]; rw [ht2, ht1]; omega,
        hN_bd := hN_bd, hmem_bd := hinv3.hmem_bd, hread := hread3,
        hbv_win := hbv_win3, hbv01_birth := hbv01_birth3, hbv10_wf := hwf10_2,
        hchain_ver := ⟨bounds1, hvd_rep_new, by dsimp only [st3, newV]; rw [hb1_len, hvc2],
          by dsimp only [st3, newV]; omega, hb1_le, hb1_mono⟩,
        hchain_inv := ⟨by simpa using hinv3.hnd_all, fun id => by simpa using hinv3.hdom id,
          hinv3.hfree_nd, fun id hid => by simpa using hinv3.hfree_disj id hid,
          fun id hid => hinv3.hact_lt id (by simpa using hid),
          by simpa using hinv3.hnext_eq, hinv3.hnext_bd, hinv3.hver_hi, hinv3.hcnt_hi,
          fun u hu => by have h0 := hinv3.hver_sgs u hu; simpa using h0,
          hinv3.hcur_cnt, hinv3.hcur_full, hinv3.hlatest⟩,
        hchain_wf := hinv3.hwf }
    exact ⟨rep_of_case5D_core hcore3 le_rfl hcur3_bound hG3_sum hfree3 (by omega) (by omega),
      by omega⟩

/-- Unified specification of `dynBlockExecStep w st (.shrink N_new)` across Modes 1, 2, and 3. -/
theorem dynBlockExecStep_shrink_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {N_new : ℕ} (hrep : DynBlockRep w mb st) (hN_le : N_new ≤ mb.numBlocks) :
    let r := dynBlockExecStep w st (.shrink N_new)
    DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 r.1 ∧
    r.2.1 = (dynBlockStep mb (.shrink N_new)).2 ∧
    r.2.2 + dynBlockPot w r.1 ≤ 500 + dynBlockPot w st := by
  have hstep : dynBlockExecStep w st (.shrink N_new) =
      let p := dynBlockShrink st N_new
      (p.1, (), p.2) := rfl
  rw [hstep]; dsimp only
  have hmb_res : (dynBlockStep mb (.shrink N_new)).2 = () := rfl
  rw [hmb_res]
  by_cases hf : st.fullInit = true
  · obtain ⟨h1, h2⟩ := shrink_full_spec hrep hf hN_le
    exact ⟨h1, rfl, h2⟩
  · have hff : st.fullInit = false := Bool.eq_false_iff.mpr hf
    by_cases hu : st.useChain = true
    · by_cases hNt : N_new ≤ st.threshold
      · obtain ⟨h1, h2⟩ := shrink_chain_case5A_spec hrep hu hN_le hNt
        exact ⟨h1, rfl, h2⟩
      · by_cases hfr : (N_new - st.threshold) -
            bvPopcount (st.bv01 >>> (st.threshold - st.bvBase))
              (min st.bvEnd N_new - st.threshold) ≤ 32 * w
        · obtain ⟨h1, h2⟩ := shrink_chain_case5B_spec hrep hu hN_le hNt hfr
          exact ⟨h1, rfl, h2⟩
        · by_cases hG : 8 * (sgTotalCount st * w + w) >
              (N_new - st.threshold) -
                bvPopcount (st.bv01 >>> (st.threshold - st.bvBase))
                  (min st.bvEnd N_new - st.threshold)
          · obtain ⟨h1, h2⟩ := shrink_chain_case5C_spec hrep hu hN_le hNt hfr hG
            exact ⟨h1, rfl, h2⟩
          · obtain ⟨h1, h2⟩ := shrink_chain_case5D_spec hrep hu hN_le hNt hfr hG
            exact ⟨h1, rfl, h2⟩
    · have huf : st.useChain = false := Bool.eq_false_iff.mpr hu
      obtain ⟨h1, h2⟩ := shrink_bitvec_spec hrep hff huf hN_le
      exact ⟨h1, rfl, h2⟩

end Papers.arxiv_1803_09675
