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

public import Papers.arxiv_1803_09675.DynamicBlockSweeps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shrink & Purification Cleanup Helpers: `cleanBv10Range` and `cleanInvalidInSg`

This module proves specifications for the two block-cleaning loops shared by `shrink` and
`purifyState`:

1. `cleanBv10Range_spec`: sweeps `bv10` over `[lo, hi)`, clearing bits and initializing each
   freed written partner block `B_w < threshold` to `initVal`, preserving `hbv10_wf`,
   `SgStoreInv`, `dynBlockRead` below `bvBase + lo`, and dropping `dynBlockPot` by `40 * c`.
2. `PurMemRel`, `purLive`, `PurLiveWf`: transitive memory-preservation and temporary-liveness
   invariants used throughout `purifySgList`, `purifyVersions`, and `purifyState`.
3. `cleanInvalidInSg_spec`: removes every chain `B_u ≥ bound` from a non-`curFull` subgroup
   (either `latestSg` in Case 5D or an old-version subgroup in `purifySgList`), preserving
   `SgStoreInv`, `PurMemRel`, `PurLiveWf`, and dropping `dynBlockPot` by `≥ 80 * d`
   (`≥ 120 * d` for `latestSg`).

## Main definitions

* `CleanBv10Post`: bundled post-condition of `cleanBv10Range`.
* `PurMemRel`, `purLive`, `PurLiveWf`: transitive purification memory and liveness invariants.
* `CleanInvalidPost`: bundled post-condition of `cleanInvalidInSg`.

## Main results

* `cleanBv10Range_spec`, `cleanBv10Range_sgStoreInv`, `cleanBv10Range_read_lt`.
* `PurMemRel.refl`, `PurMemRel.trans`, `purLiveWf_of_sgStoreInv_clean`.
* `cleanInvalidInSg_spec`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: `cleanBv10Range` Specification (Mode `bitvec` & Mode `chain`) -/

/-- Bundled post-condition of `cleanBv10Range st hi lo`. -/
structure CleanBv10Post (w : ℕ) (st : DynBlockState w) (lo hi : ℕ)
    (st' : DynBlockState w) (c : ℕ) : Prop where
  hfull : st'.fullInit = st.fullInit
  hN : st'.numBlocks = st.numBlocks
  ht : st'.threshold = st.threshold
  hinit : st'.initVal = st.initVal
  huc : st'.useChain = st.useChain
  hbb : st'.bvBase = st.bvBase
  hbe : st'.bvEnd = st.bvEnd
  hbv01 : st'.bv01 = st.bv01
  hvd : st'.verDict = st.verDict
  hvc : st'.vCur = st.vCur
  hsg : st'.sgMap = st.sgMap
  hnext : st'.nextSgId = st.nextSgId
  hfree : st'.freeSgIds = st.freeSgIds
  hlat : st'.latestSg = st.latestSg
  hcf : st'.curFull = st.curFull
  hvs : st'.verSgs = st.verSgs
  hcnt : st'.verChainCnt = st.verChainCnt
  hmem_bd : ∀ a, st'.mem a < 2 ^ w
  hbv10_bit : ∀ k, st'.bv10.testBit k =
    if lo ≤ k ∧ k < hi then false else st.bv10.testBit k
  hc_eq : c = bvPopcount (st.bv10 >>> lo) (hi - lo)
  hmem_ge : ∀ a, st.threshold ≤ a / dynBlockLayout.b → st'.mem a = st.mem a
  hmem_lt_other : ∀ a, a / dynBlockLayout.b < st.threshold →
    (∀ k, lo ≤ k → k < hi → st.bv10.testBit k = true →
      st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) ≠ a / dynBlockLayout.b) →
    st'.mem a = st.mem a
  hmem_lt_hit : ∀ a k, lo ≤ k → k < hi → st.bv10.testBit k = true →
    a / dynBlockLayout.b = st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) →
    st'.mem a = st.initVal
  hbv10_wf' :
    (∀ B_u, st'.threshold ≤ B_u → B_u < st'.bvEnd →
      st'.bv10.testBit (B_u - st'.bvBase) = true →
      st'.bv01.testBit (B_u - st'.bvBase) = false ∧
      let B_w := st'.mem (dynBlockLayout.ptrAddr B_u)
      B_w < st'.threshold ∧ st'.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
    (∀ B₁ B₂, st'.threshold ≤ B₁ → B₁ < st'.bvEnd →
      st'.bv10.testBit (B₁ - st'.bvBase) = true →
      st'.threshold ≤ B₂ → B₂ < st'.bvEnd →
      st'.bv10.testBit (B₂ - st'.bvBase) = true →
      st'.mem (dynBlockLayout.ptrAddr B₁) = st'.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)
  hactive_bv01 : activeBv01Count st' = activeBv01Count st
  hactive_bv10 : hi = st.bvEnd - st.bvBase →
    activeBv10Count st' + c = activeBv10Count st
  hpot : hi = st.bvEnd - st.bvBase →
    dynBlockPot w st' + 40 * c = dynBlockPot w st

/-- Complete specification of `cleanBv10Range st hi lo` for any valid `bv10` window. -/
theorem cleanBv10Range_spec {w : ℕ} {st : DynBlockState w}
    (hmem_bd : ∀ a, st.mem a < 2 ^ w) (hinit_bd : st.initVal < 2 ^ w)
    (hbt : st.bvBase ≤ st.threshold)
    (hbv10_wf :
      (∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd →
        st.bv10.testBit (B_u - st.bvBase) = true →
        st.bv01.testBit (B_u - st.bvBase) = false ∧
        let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd →
        st.bv10.testBit (B₁ - st.bvBase) = true →
        st.threshold ≤ B₂ → B₂ < st.bvEnd →
        st.bv10.testBit (B₂ - st.bvBase) = true →
        st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    {lo hi : ℕ} (hlo_ge : st.threshold - st.bvBase ≤ lo) (hhi_le : hi ≤ st.bvEnd - st.bvBase) :
    CleanBv10Post w st lo hi (cleanBv10Range st hi lo).1 (cleanBv10Range st hi lo).2 := by
  have hmk : ∀ (st' : DynBlockState w) (c : ℕ) (lo' : ℕ),
      st.threshold - st.bvBase ≤ lo' →
      st'.fullInit = st.fullInit → st'.numBlocks = st.numBlocks → st'.threshold = st.threshold →
      st'.initVal = st.initVal → st'.useChain = st.useChain → st'.bvBase = st.bvBase →
      st'.bvEnd = st.bvEnd → st'.bv01 = st.bv01 → st'.verDict = st.verDict →
      st'.vCur = st.vCur → st'.sgMap = st.sgMap → st'.nextSgId = st.nextSgId →
      st'.freeSgIds = st.freeSgIds → st'.latestSg = st.latestSg → st'.curFull = st.curFull →
      st'.verSgs = st.verSgs → st'.verChainCnt = st.verChainCnt →
      (∀ a, st'.mem a < 2 ^ w) →
      (∀ k, st'.bv10.testBit k = if lo' ≤ k ∧ k < hi then false else st.bv10.testBit k) →
      c = bvPopcount (st.bv10 >>> lo') (hi - lo') →
      (∀ a, st.threshold ≤ a / dynBlockLayout.b → st'.mem a = st.mem a) →
      (∀ a, a / dynBlockLayout.b < st.threshold →
        (∀ k, lo' ≤ k → k < hi → st.bv10.testBit k = true →
          st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) ≠ a / dynBlockLayout.b) →
        st'.mem a = st.mem a) →
      (∀ a k, lo' ≤ k → k < hi → st.bv10.testBit k = true →
        a / dynBlockLayout.b = st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) →
        st'.mem a = st.initVal) →
      CleanBv10Post w st lo' hi st' c := by
    intro st' c lo' hlo' hfull hN ht hinit huc hbb hbe hbv01 hvd hvc hsg hnext hfree hlat hcf
      hvs hcnt hmb hbit hceq hmge hmlo hmlh
    have hwf' :
        (∀ B_u, st'.threshold ≤ B_u → B_u < st'.bvEnd →
          st'.bv10.testBit (B_u - st'.bvBase) = true →
          st'.bv01.testBit (B_u - st'.bvBase) = false ∧
          let B_w := st'.mem (dynBlockLayout.ptrAddr B_u)
          B_w < st'.threshold ∧ st'.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
        (∀ B₁ B₂, st'.threshold ≤ B₁ → B₁ < st'.bvEnd →
          st'.bv10.testBit (B₁ - st'.bvBase) = true →
          st'.threshold ≤ B₂ → B₂ < st'.bvEnd →
          st'.bv10.testBit (B₂ - st'.bvBase) = true →
          st'.mem (dynBlockLayout.ptrAddr B₁) = st'.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
      have hsurv : ∀ B_u, st'.threshold ≤ B_u → B_u < st'.bvEnd →
          st'.bv10.testBit (B_u - st'.bvBase) = true →
          st.bv10.testBit (B_u - st.bvBase) = true ∧
          ¬(lo' ≤ B_u - st.bvBase ∧ B_u - st.bvBase < hi) := by
        intro B_u _ _ htb
        rw [hbb, hbit] at htb
        by_cases hrange : lo' ≤ B_u - st.bvBase ∧ B_u - st.bvBase < hi
        · simp [hrange] at htb
        · simp only [hrange, ↓reduceIte] at htb; exact ⟨htb, hrange⟩
      constructor
      · intro B_u h1 h2 h3
        obtain ⟨h3o, hnr⟩ := hsurv B_u h1 h2 h3
        rw [ht] at h1; rw [hbe] at h2
        obtain ⟨h01, hltW, hback⟩ := hbv10_wf.1 B_u h1 h2 h3o
        have hpU : st'.mem (dynBlockLayout.ptrAddr B_u) = st.mem (dynBlockLayout.ptrAddr B_u) :=
          hmge _ (by rw [ptrAddr_div]; exact h1)
        have hpW : st'.mem (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr B_u))) =
            st.mem (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr B_u))) := by
          refine hmlo _ (by rw [ptrAddr_div]; exact hltW) fun k hk1 hk2 hkb => ?_
          rw [ptrAddr_div]
          intro heq
          have hBeq := hbv10_wf.2 (st.bvBase + k) B_u (by omega) (by omega)
            (by simpa [Nat.add_sub_cancel_left] using hkb) h1 h2 h3o heq
          exact hnr ⟨by omega, by omega⟩
        refine ⟨by rw [hbv01, hbb]; exact h01, by rw [hpU, ht]; exact hltW, ?_⟩
        rw [hpU, hpW, hback]
      · intro B₁ B₂ h1 h2 h3 h4 h5 h6 heq
        obtain ⟨h3o, _⟩ := hsurv B₁ h1 h2 h3
        obtain ⟨h6o, _⟩ := hsurv B₂ h4 h5 h6
        rw [ht] at h1 h4; rw [hbe] at h2 h5
        rw [hmge _ (by rw [ptrAddr_div]; exact h1),
          hmge _ (by rw [ptrAddr_div]; exact h4)] at heq
        exact hbv10_wf.2 B₁ B₂ h1 h2 h3o h4 h5 h6o heq
    have hact01 : activeBv01Count st' = activeBv01Count st := by
      simp only [activeBv01Count_eq]; rw [hbv01, ht, hbb, hbe]
    have hact10 : hi = st.bvEnd - st.bvBase → activeBv10Count st' + c = activeBv10Count st := by
      intro hhi_eq
      simp only [activeBv10Count_eq]
      rw [ht, hbb, hbe, hceq]
      by_cases hlt : lo' ≤ hi
      · have hsplit : st.bvEnd - st.threshold =
            (lo' - (st.threshold - st.bvBase)) + (hi - lo') := by
          omega
        rw [hsplit, bvPopcount_add, bvPopcount_add]
        have hleft : bvPopcount (st'.bv10 >>> (st.threshold - st.bvBase))
            (lo' - (st.threshold - st.bvBase)) =
            bvPopcount (st.bv10 >>> (st.threshold - st.bvBase))
              (lo' - (st.threshold - st.bvBase)) := by
          refine bvPopcount_congr fun k hk => ?_
          rw [bv_shiftRight_testBit, bv_shiftRight_testBit, hbit]
          have hnot : ¬(lo' ≤ k + (st.threshold - st.bvBase) ∧
              k + (st.threshold - st.bvBase) < hi) := by omega
          simp [hnot]
        have hright0 : bvPopcount ((st'.bv10 >>> (st.threshold - st.bvBase)) >>>
            (lo' - (st.threshold - st.bvBase))) (hi - lo') = 0 := by
          trans bvPopcount 0 (hi - lo')
          · refine bvPopcount_congr fun k hk => ?_
            rw [bv_shiftRight_testBit, bv_shiftRight_testBit, hbit, Nat.zero_testBit]
            have hin : lo' ≤ k + (lo' - (st.threshold - st.bvBase)) +
                (st.threshold - st.bvBase) ∧
                k + (lo' - (st.threshold - st.bvBase)) +
                (st.threshold - st.bvBase) < hi := by omega
            simp [hin]
          · exact bvPopcount_zero _
        have hright_orig : bvPopcount ((st.bv10 >>> (st.threshold - st.bvBase)) >>>
            (lo' - (st.threshold - st.bvBase))) (hi - lo') =
            bvPopcount (st.bv10 >>> lo') (hi - lo') := by
          refine bvPopcount_congr fun k _ => ?_
          rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]
          congr 1; omega
        rw [hleft, hright0, hright_orig, Nat.add_zero]
      · have hsub0 : hi - lo' = 0 := by omega
        simp only [hsub0, bvPopcount_eq, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, hbit]
        have hnot : ¬(lo' ≤ k + (st.threshold - st.bvBase) ∧
            k + (st.threshold - st.bvBase) < hi) := by omega
        simp [hnot]
    have hpot : hi = st.bvEnd - st.bvBase → dynBlockPot w st' + 40 * c = dynBlockPot w st := by
      intro hhi_eq
      have h10 := hact10 hhi_eq
      have htot : sgTotalChains st' = sgTotalChains st := by
        simp only [sgTotalChains_eq, oldChains_eq, curChains_eq]; rw [hvc, hsg, hvs, hcf, hlat]
      have hmiss : sgMissingSlots st' = sgMissingSlots st := by
        simp only [sgMissingSlots_eq]; rw [hvc, hsg, hvs, hcf]
      have hgold : sgGoldNum st' = sgGoldNum st := by
        simp only [sgGoldNum_eq, curChains_eq]; rw [hvc, hsg, hvs, hcf, hlat]
      simp only [dynBlockPot_eq]
      rw [htot, hmiss, hvc, hgold, hvd]
      omega
    exact
      { hfull := hfull, hN := hN, ht := ht, hinit := hinit, huc := huc, hbb := hbb, hbe := hbe,
        hbv01 := hbv01, hvd := hvd, hvc := hvc, hsg := hsg, hnext := hnext, hfree := hfree,
        hlat := hlat, hcf := hcf, hvs := hvs, hcnt := hcnt, hmem_bd := hmb, hbv10_bit := hbit,
        hc_eq := hceq, hmem_ge := hmge, hmem_lt_other := hmlo, hmem_lt_hit := hmlh,
        hbv10_wf' := hwf', hactive_bv01 := hact01, hactive_bv10 := hact10, hpot := hpot }
  induction hrem : hi - lo generalizing lo with
  | zero =>
    have hge : ¬(lo < hi) := by omega
    rw [cleanBv10Range_eq]
    simp only [hge, ↓reduceIte]
    refine hmk st 0 lo hlo_ge rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hmem_bd (fun k => by
        have hn : ¬(lo ≤ k ∧ k < hi) := by omega
        simp [hn])
      (by rw [hrem]; simp only [bvPopcount_eq]; simp) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ hk1 hk2 => by omega)
  | succ rem ih =>
    have hlt : lo < hi := by omega
    have hrec := ih (lo := lo + 1) (by omega) (by omega)
    rw [cleanBv10Range_eq]
    simp only [hlt, ↓reduceIte]
    set r := cleanBv10Range st hi (lo + 1)
    set st1 := r.1
    have hst1_bit_lo : st1.bv10.testBit lo = st.bv10.testBit lo := by
      have hb := hrec.hbv10_bit lo
      have hn : ¬(lo + 1 ≤ lo ∧ lo < hi) := by omega
      simpa [hn] using hb
    have hpop_step : bvPopcount (st.bv10 >>> lo) (hi - lo) =
        (if st.bv10.testBit lo = true then 1 else 0) +
          bvPopcount (st.bv10 >>> (lo + 1)) (hi - (lo + 1)) := by
      have h1 : hi - lo = 1 + (hi - (lo + 1)) := by omega
      rw [h1, bvPopcount_add]
      have hfst : bvPopcount (st.bv10 >>> lo) 1 = if st.bv10.testBit lo = true then 1 else 0 := by
        simp only [bvPopcount_eq]
        rw [Finset.sum_range_one, bv_shiftRight_testBit, Nat.zero_add]
      have hsnd : bvPopcount (st.bv10 >>> lo >>> 1) (hi - (lo + 1)) =
          bvPopcount (st.bv10 >>> (lo + 1)) (hi - (lo + 1)) :=
        bvPopcount_congr fun k _ => by
          rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]
          congr 1; omega
      rw [hfst, hsnd]
    cases htb : st1.bv10.testBit lo with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have htb0 : st.bv10.testBit lo = false := hst1_bit_lo.symm.trans htb
      refine hmk st1 r.2 lo hlo_ge hrec.hfull hrec.hN hrec.ht hrec.hinit hrec.huc hrec.hbb
        hrec.hbe hrec.hbv01 hrec.hvd hrec.hvc hrec.hsg hrec.hnext hrec.hfree hrec.hlat hrec.hcf
        hrec.hvs hrec.hcnt hrec.hmem_bd (fun k => ?_) ?_ hrec.hmem_ge ?_ ?_
      · rw [hrec.hbv10_bit k]
        by_cases hkl : k = lo
        · subst hkl; simp [hlt, htb0]
        · by_cases hr : lo ≤ k ∧ k < hi
          · have hr1 : lo + 1 ≤ k ∧ k < hi := by omega
            simp only [hr, hr1]
          · have hr1 : ¬(lo + 1 ≤ k ∧ k < hi) := by omega
            simp only [hr, hr1, ↓reduceIte]
      · rw [hpop_step, htb0, hrec.hc_eq]; simp
      · intro a ha hall
        exact hrec.hmem_lt_other a ha fun k hk1 hk2 hkb => hall k (by omega) hk2 hkb
      · intro a k hk1 hk2 hkb hdiv
        by_cases hkl : k = lo
        · subst hkl; rw [htb0] at hkb; simp at hkb
        · exact hrec.hmem_lt_hit a k (by omega) hk2 hkb hdiv
    | true =>
      simp only [↓reduceIte]
      have htb0 : st.bv10.testBit lo = true := hst1_bit_lo.symm.trans htb
      set B_u := st1.bvBase + lo
      set B_w := st1.mem (dynBlockLayout.ptrAddr B_u)
      have hBu_eq : B_u = st.bvBase + lo := by simp [B_u, hrec.hbb]
      have hBu_ge : st.threshold ≤ B_u := by omega
      have hBu_lt : B_u < st.bvEnd := by omega
      have hBw_eq : B_w = st.mem (dynBlockLayout.ptrAddr (st.bvBase + lo)) := by
        dsimp only [B_w]; rw [hBu_eq, hrec.hmem_ge _ (by rw [ptrAddr_div]; omega)]
      have hBw_lt : B_w < st.threshold := by
        rw [hBw_eq]
        exact (hbv10_wf.1 (st.bvBase + lo) (by omega) (by omega)
          (by simpa [Nat.add_sub_cancel_left] using htb0)).2.1
      set st2 : DynBlockState w :=
        { st1 with
            mem := initBlockMem st1.mem B_w st1.initVal,
            bv10 := st1.bv10 ^^^ (1 <<< lo) }
      refine hmk st2 (r.2 + 1) lo hlo_ge hrec.hfull hrec.hN hrec.ht hrec.hinit hrec.huc hrec.hbb
        hrec.hbe hrec.hbv01 hrec.hvd hrec.hvc hrec.hsg hrec.hnext hrec.hfree hrec.hlat hrec.hcf
        hrec.hvs hrec.hcnt (initBlockMem_bd hrec.hmem_bd (by rw [hrec.hinit]; exact hinit_bd))
        (fun k => ?_) ?_ ?_ ?_ ?_
      · dsimp only [st2]
        rw [testBit_xor_one_shiftLeft]
        by_cases hkl : k = lo
        · subst hkl; simp [hlt, htb]
        · simp only [hkl, decide_false, Bool.xor_false, hrec.hbv10_bit k]
          by_cases hr : lo ≤ k ∧ k < hi
          · have hr1 : lo + 1 ≤ k ∧ k < hi := by omega
            simp only [hr, hr1]
          · have hr1 : ¬(lo + 1 ≤ k ∧ k < hi) := by omega
            simp only [hr, hr1, ↓reduceIte]
      · rw [hpop_step, htb0, hrec.hc_eq]; simp [Nat.add_comm]
      · intro a ha
        dsimp only [st2]
        rw [initBlockMem_ne (by omega)]
        exact hrec.hmem_ge a ha
      · intro a ha hall
        have hneW : a / dynBlockLayout.b ≠ B_w := by
          rw [hBw_eq]; exact (hall lo le_rfl hlt htb0).symm
        dsimp only [st2]
        rw [initBlockMem_ne hneW]
        exact hrec.hmem_lt_other a ha fun k hk1 hk2 hkb => hall k (by omega) hk2 hkb
      · intro a k hk1 hk2 hkb hdiv
        dsimp only [st2]
        by_cases hkl : k = lo
        · subst hkl
          rw [initBlockMem_eq (by rw [hBw_eq]; exact hdiv), hrec.hinit]
        · have hneW : a / dynBlockLayout.b ≠ B_w := by
            rw [hdiv, hBw_eq]
            intro heq
            have hBeq := hbv10_wf.2 (st.bvBase + k) (st.bvBase + lo) (by omega) (by omega)
              (by simpa [Nat.add_sub_cancel_left] using hkb) (by omega) (by omega)
              (by simpa [Nat.add_sub_cancel_left] using htb0) heq
            omega
          rw [initBlockMem_ne hneW]
          exact hrec.hmem_lt_hit a k (by omega) hk2 hkb hdiv

/-- `cleanBv10Range` preserves `SgStoreInv` in Mode `chain`. -/
theorem cleanBv10Range_sgStoreInv {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st st' : DynBlockState w} {lo hi c : ℕ}
    (h : SgStoreInv w st maxBu extra extraVer)
    (hc : CleanBv10Post w st lo hi st' c)
    (hlo_ge : st.threshold - st.bvBase ≤ lo) (hhi_le : hi ≤ st.bvEnd - st.bvBase) :
    SgStoreInv w st' maxBu extra extraVer :=
  { huc := hc.huc.trans h.huc, hfull := hc.hfull.trans h.hfull,
    ht_le := by rw [hc.ht]; exact h.ht_le, hw13 := h.hw13, hmax_bd := h.hmax_bd,
    hmem_bd := hc.hmem_bd,
    hbv_base := by rw [hc.hbb, hc.ht]; exact h.hbv_base,
    hbv_end := by rw [hc.hbe, hc.hN]; exact h.hbv_end,
    hvd := by rw [hc.hvd, hc.hvc]; exact h.hvd,
    hnd_all := by
      simp only [allActiveSgIds_eq]; rw [hc.hvc, hc.hvs, hc.hcf, hc.hlat]; exact h.hnd_all,
    hdom := fun id => by
      simp only [allActiveSgIds_eq]; rw [hc.hvc, hc.hvs, hc.hcf, hc.hlat, hc.hsg]; exact h.hdom id,
    hfree_nd := by rw [hc.hfree]; exact h.hfree_nd,
    hfree_disj := fun id hid => by
      simp only [allActiveSgIds_eq]; rw [hc.hvc, hc.hvs, hc.hcf, hc.hlat, hc.hnext]
      rw [hc.hfree] at hid; exact h.hfree_disj id hid,
    hact_lt := fun id hid => by
      simp only [allActiveSgIds_eq] at hid
      rw [hc.hvc, hc.hvs, hc.hcf, hc.hlat] at hid
      rw [hc.hnext]; exact h.hact_lt id hid,
    hnext_eq := by
      simp only [sgTotalCount_eq]
      rw [hc.hnext, hc.hvc, hc.hvs, hc.hcf, hc.hlat, hc.hfree]; exact h.hnext_eq,
    hnext_bd := by rw [hc.hnext]; exact h.hnext_bd,
    hver_hi := fun v hv => by rw [hc.hvc] at hv; rw [hc.hvs]; exact h.hver_hi v hv,
    hcnt_hi := fun v hv => by rw [hc.hvc] at hv; rw [hc.hcnt]; exact h.hcnt_hi v hv,
    hver_sgs := fun v hv => by
      rw [hc.hvc] at hv
      simp only [extraSgChains_eq]; rw [hc.hcnt, hc.hsg, hc.hvs]; exact h.hver_sgs v hv,
    hcur_cnt := by
      simp only [curChains_eq]; rw [hc.hcnt, hc.hvc, hc.hsg, hc.hcf, hc.hlat]; exact h.hcur_cnt,
    hcur_full := fun id hid => by
      rw [hc.hcf] at hid; rw [hc.hsg, hc.hvc]; exact h.hcur_full id hid,
    hlatest := fun lid hl => by
      rw [hc.hlat] at hl; rw [hc.hsg, hc.hvc]; exact h.hlatest lid hl,
    hextra := fun did hd => by rw [hc.hvc, hc.hsg]; exact h.hextra did hd,
    hwf := fun sgId e s B_u hsg hv => by
      rw [hc.hsg] at hsg
      have hw := h.hwf sgId e s B_u hsg hv
      have hnbv : ∀ k, lo ≤ k → k < hi → st.bv10.testBit k = true →
          st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) ≠ e.partner s := by
        intro k hk1 hk2 hkb
        exact hw.2.2.2.1 (st.bvBase + k) (by have := h.hbv_base; omega)
          (by have := h.hbv_base; omega) (by simpa [Nat.add_sub_cancel_left] using hkb)
      have hm_Bw : ∀ a, a / dynBlockLayout.b = e.partner s → st'.mem a = st.mem a :=
        fun a ha => hc.hmem_lt_other a (by rw [ha]; exact hw.1)
          (fun k h1 h2 h3 => by rw [ha]; exact hnbv k h1 h2 h3)
      refine ⟨by rw [hc.ht]; exact hw.1,
        (hm_Bw _ (dynSgIdAddr_div _)).trans hw.2.1,
        (hm_Bw _ (dynSlotAddr_div _)).trans hw.2.2.1,
        fun Bu' h1 h2 h3 => ?_,
        fun sgId' e' s' Bu' hsg' hv' hp' => by
          rw [hc.hsg] at hsg'; exact hw.2.2.2.2.1 sgId' e' s' Bu' hsg' hv' hp',
        fun hlive => ?_⟩
      · rw [hc.ht] at h1; rw [hc.hbe] at h2; rw [hc.hbb, hc.hbv10_bit] at h3
        by_cases hr : lo ≤ Bu' - st.bvBase ∧ Bu' - st.bvBase < hi
        · simp [hr] at h3
        · simp only [hr, ↓reduceIte] at h3
          rw [hc.hmem_ge _ (by rw [ptrAddr_div]; exact h1)]
          exact hw.2.2.2.1 Bu' h1 h2 h3
      · have hlive0 : isChainLive st e.ver B_u = true := by
          simp only [isChainLive_eq] at hlive ⊢; rw [hc.hvc, hc.hvd] at hlive; exact hlive
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hlive0
        refine ⟨by rw [hc.ht]; exact h1, h2,
          (hm_Bw _ (ptrAddr_div _)).trans h3,
          (hc.hmem_ge _ (by rw [ptrAddr_div]; exact h1)).trans h4,
          fun hb1 hb2 => ?_,
          fun sgId' e' s' hsg' hv' hlv' => ?_⟩
        · rw [hc.hbb] at hb1; rw [hc.hbe] at hb2
          obtain ⟨h01, h10⟩ := h5 hb1 hb2
          refine ⟨by rw [hc.hbv01, hc.hbb]; exact h01, ?_⟩
          rw [hc.hbb, hc.hbv10_bit]
          split_ifs
          · rfl
          · exact h10
        · rw [hc.hsg] at hsg'
          have hlv0 : isChainLive st e'.ver B_u = true := by
            simp only [isChainLive_eq] at hlv' ⊢; rw [hc.hvc, hc.hvd] at hlv'; exact hlv'
          exact h6 sgId' e' s' hsg' hv' hlv0 }

/-- `cleanBv10Range st hi lo` preserves `(dynBlockRead st i).1` at every address `i` with
`i / b < st.bvBase + lo` (in both Mode `bitvec` and Mode `chain`). -/
theorem cleanBv10Range_read_lt {w : ℕ} {st st' : DynBlockState w} {lo hi c : ℕ}
    (hfull : st.fullInit = false) (hbt : st.bvBase ≤ st.threshold)
    (hbv10_wf :
      (∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd →
        st.bv10.testBit (B_u - st.bvBase) = true →
        st.bv01.testBit (B_u - st.bvBase) = false ∧
        let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd →
        st.bv10.testBit (B₁ - st.bvBase) = true →
        st.threshold ≤ B₂ → B₂ < st.bvEnd →
        st.bv10.testBit (B₂ - st.bvBase) = true →
        st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    (hsg_disj : st.useChain = true →
      ∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
        e.partner s < st.threshold ∧
        ∀ Bu', st.threshold ≤ Bu' → Bu' < st.bvEnd →
          st.bv10.testBit (Bu' - st.bvBase) = true →
          st.mem (dynBlockLayout.ptrAddr Bu') ≠ e.partner s)
    (hc : CleanBv10Post w st lo hi st' c)
    (hlo_ge : st.threshold - st.bvBase ≤ lo) (hhi_le : hi ≤ st.bvEnd - st.bvBase)
    {i : ℕ} (hi_lt : i / dynBlockLayout.b < st.bvBase + lo) :
    (dynBlockRead st' i).1 = (dynBlockRead st i).1 := by
  have hfull' : st'.fullInit = false := hc.hfull.trans hfull
  have hlw_eq : ∀ B_w, (∀ k, lo ≤ k → k < hi → st.bv10.testBit k = true →
      st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) ≠ B_w) →
      lookupSgWritten st' B_w = lookupSgWritten st B_w := by
    intro B_w hnb
    simp only [lookupSgWritten_eq]
    rw [hc.huc, hc.ht, hc.hsg]
    by_cases hcond : st.useChain = true ∧ B_w < st.threshold
    · simp only [hcond, and_self, ↓reduceIte]
      rw [hc.hmem_lt_other _ (by rw [dynSlotAddr_div]; exact hcond.2)
          (fun k h1 h2 h3 => by rw [dynSlotAddr_div]; exact hnb k h1 h2 h3),
        hc.hmem_lt_other _ (by rw [dynSgIdAddr_div]; exact hcond.2)
          (fun k h1 h2 h3 => by rw [dynSgIdAddr_div]; exact hnb k h1 h2 h3)]
    · simp [hcond]
  have hlu_eq : ∀ B_u, st.threshold ≤ B_u → B_u < st.bvBase + lo →
      lookupSgUnwritten st' B_u = lookupSgUnwritten st B_u := by
    intro B_u htB hBlt
    simp only [lookupSgUnwritten_eq]
    rw [hc.huc, hc.ht, hc.hN]
    by_cases hcond : st.useChain = true ∧ st.threshold ≤ B_u ∧ B_u < st.numBlocks
    · simp only [hcond, and_self, ↓reduceIte]
      rw [hc.hmem_ge _ (by rw [ptrAddr_div]; exact htB)]
      set B_w := st.mem (dynBlockLayout.ptrAddr B_u)
      by_cases hnb : ∀ k, lo ≤ k → k < hi → st.bv10.testBit k = true →
          st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) ≠ B_w
      · have hptrW : B_w < st.threshold →
            st'.mem (dynBlockLayout.ptrAddr B_w) = st.mem (dynBlockLayout.ptrAddr B_w) := fun hlt =>
          hc.hmem_lt_other _ (by rw [ptrAddr_div]; exact hlt)
            (fun k h1 h2 h3 => by rw [ptrAddr_div]; exact hnb k h1 h2 h3)
        by_cases hBwlt : B_w < st.threshold
        · rw [hptrW hBwlt]
          by_cases hp : st.mem (dynBlockLayout.ptrAddr B_w) = B_u
          · simp only [hBwlt, hp, and_self, ↓reduceIte, hlw_eq B_w hnb]
            cases lookupSgWritten st B_w with
            | none => rfl
            | some val =>
              rcases val with ⟨sgId0, s0, e0, bu0⟩
              have hlive_eq : isChainLive st' e0.ver B_u = isChainLive st e0.ver B_u := by
                simp only [isChainLive_eq]; rw [hc.hvc, hc.hvd]
              dsimp only; rw [hlive_eq]
          · simp [hBwlt, hp]
        · simp [hBwlt]
      · push Not at hnb
        obtain ⟨k, hk1, hk2, hkb, hBw_eq⟩ := hnb
        have hBwlt : B_w < st.threshold := by
          rw [← hBw_eq]
          exact (hbv10_wf.1 (st.bvBase + k) (by omega) (by omega)
            (by simpa [Nat.add_sub_cancel_left] using hkb)).2.1
        have hback : st.mem (dynBlockLayout.ptrAddr B_w) = st.bvBase + k := by
          rw [← hBw_eq]
          exact (hbv10_wf.1 (st.bvBase + k) (by omega) (by omega)
            (by simpa [Nat.add_sub_cancel_left] using hkb)).2.2
        have hne_rhs : st.mem (dynBlockLayout.ptrAddr B_w) ≠ B_u := by rw [hback]; omega
        split_ifs with h1 h2 h3
        · exact absurd h2.2 hne_rhs
        · cases hlw' : lookupSgWritten st' B_w with
          | none => rfl
          | some val =>
            rcases val with ⟨sgId0, s0, e0, bu0⟩
            simp only [lookupSgWritten_eq] at hlw'
            rw [hc.huc, hc.ht, hc.hsg] at hlw'
            simp only [hcond.1, hBwlt, and_self, ↓reduceIte] at hlw'
            split_ifs at hlw' with hs0
            cases hsg0 : st.sgMap (st'.mem (dynSgIdAddr B_w)) with
            | none => rw [hsg0] at hlw'; simp at hlw'
            | some e1 =>
              rw [hsg0] at hlw'; dsimp only at hlw'
              cases hv0 : e1.idx.vals ⟨st'.mem (dynSlotAddr B_w), hs0⟩ with
              | none => rw [hv0] at hlw'; simp at hlw'
              | some bu1 =>
                rw [hv0] at hlw'; dsimp only at hlw'
                split_ifs at hlw' with hp0
                have hdisj := (hsg_disj hcond.1 _ e1 _ bu1 hsg0 hv0).2 (st.bvBase + k)
                  (by omega) (by omega) (by simpa [Nat.add_sub_cancel_left] using hkb)
                exact absurd (hBw_eq.trans hp0.symm) hdisj
        · exact absurd h3.2 hne_rhs
        · rfl
    · simp [hcond]
  by_cases hBt : i / dynBlockLayout.b < st.threshold
  · have hBt' : i / dynBlockLayout.b < st'.threshold := by rw [hc.ht]; exact hBt
    by_cases hhit : ∃ k, lo ≤ k ∧ k < hi ∧ st.bv10.testBit k = true ∧
        st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) = i / dynBlockLayout.b
    · obtain ⟨k, hk1, hk2, hkb, hdiv⟩ := hhit
      have his10_old : isBv10Written st (i / dynBlockLayout.b) = true := by
        simp only [isBv10Written_eq]; rw [decide_eq_true_eq]
        have hback := (hbv10_wf.1 (st.bvBase + k) (by omega) (by omega)
          (by simpa [Nat.add_sub_cancel_left] using hkb)).2.2
        rw [hdiv] at hback
        refine ⟨hBt, by rw [hback]; omega, by rw [hback]; omega, by rw [hback]; omega, ?_,
          by rw [hback]; exact hdiv⟩
        rw [hback, Nat.add_sub_cancel_left]; exact hkb
      have hread_old : (dynBlockRead st i).1 = st.initVal :=
        chainRead_lt_bv10 st hfull hBt his10_old
      rw [hread_old]
      cases h10' : isBv10Written st' (i / dynBlockLayout.b) with
      | true => rw [chainRead_lt_bv10 st' hfull' hBt' h10', hc.hinit]
      | false =>
        cases hlw' : lookupSgWritten st' (i / dynBlockLayout.b) with
        | some val =>
          rcases val with ⟨sgId0, s0, e0, bu0⟩
          rw [chainRead_lt_sg st' hfull' hBt' h10' hlw', hc.hinit]
        | none =>
          rw [chainRead_lt_plain st' hfull' hBt' h10' hlw']
          exact hc.hmem_lt_hit i k hk1 hk2 hkb hdiv.symm
    · push Not at hhit
      have hnb : ∀ k, lo ≤ k → k < hi → st.bv10.testBit k = true →
          st.mem (dynBlockLayout.ptrAddr (st.bvBase + k)) ≠ i / dynBlockLayout.b := hhit
      have his10_eq : isBv10Written st' (i / dynBlockLayout.b) =
          isBv10Written st (i / dynBlockLayout.b) := by
        simp only [isBv10Written_eq]
        rw [hc.ht, hc.hbb, hc.hbe, decide_eq_decide]
        have hptrW : st'.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) =
            st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) :=
          hc.hmem_lt_other _ (by rw [ptrAddr_div]; exact hBt)
            (fun k h1 h2 h3 => by rw [ptrAddr_div]; exact hnb k h1 h2 h3)
        rw [hptrW]
        set B_u := st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b))
        constructor
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          rw [hc.hbv10_bit] at h5
          by_cases hr : lo ≤ B_u - st.bvBase ∧ B_u - st.bvBase < hi
          · simp [hr] at h5
          · simp only [hr, ↓reduceIte] at h5
            rw [hc.hmem_ge _ (by rw [ptrAddr_div]; exact h2)] at h6
            exact ⟨h1, h2, h3, h4, h5, h6⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          have hnr : ¬(lo ≤ B_u - st.bvBase ∧ B_u - st.bvBase < hi) := by
            rintro ⟨hr1, hr2⟩
            have heq : st.bvBase + (B_u - st.bvBase) = B_u := by omega
            exact hnb (B_u - st.bvBase) hr1 hr2 h5 (by rw [heq]; exact h6)
          refine ⟨h1, h2, h3, h4, ?_,
            by rw [hc.hmem_ge _ (by rw [ptrAddr_div]; exact h2)]; exact h6⟩
          rw [hc.hbv10_bit]; simp [hnr, h5]
      cases h10 : isBv10Written st (i / dynBlockLayout.b) with
      | true =>
        rw [chainRead_lt_bv10 st' hfull' hBt' (his10_eq.trans h10),
          chainRead_lt_bv10 st hfull hBt h10, hc.hinit]
      | false =>
        have h10' : isBv10Written st' (i / dynBlockLayout.b) = false := his10_eq.trans h10
        cases hlw : lookupSgWritten st (i / dynBlockLayout.b) with
        | some val =>
          rcases val with ⟨sgId0, s0, e0, bu0⟩
          rw [chainRead_lt_sg st' hfull' hBt' h10' (by rw [hlw_eq _ hnb]; exact hlw),
            chainRead_lt_sg st hfull hBt h10 hlw, hc.hinit]
        | none =>
          rw [chainRead_lt_plain st' hfull' hBt' h10' (by rw [hlw_eq _ hnb]; exact hlw),
            chainRead_lt_plain st hfull hBt h10 hlw]
          exact hc.hmem_lt_other i hBt hnb
  · have hge : st.threshold ≤ i / dynBlockLayout.b := by omega
    have hge' : st'.threshold ≤ i / dynBlockLayout.b := by rw [hc.ht]; exact hge
    have hnr : ¬(lo ≤ i / dynBlockLayout.b - st.bvBase ∧
        i / dynBlockLayout.b - st.bvBase < hi) := by
      omega
    have h10bit : st'.bv10.testBit (i / dynBlockLayout.b - st'.bvBase) =
        st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) := by
      rw [hc.hbb, hc.hbv10_bit]; simp [hnr]
    by_cases h01 : st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
        st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true
    · have h01' : st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
          st'.bv01.testBit (i / dynBlockLayout.b - st'.bvBase) = true := by
        rw [hc.hbb, hc.hbe, hc.hbv01]; exact h01
      rw [chainRead_ge_bv01 st' hfull' hge' h01'.1 h01'.2.1 h01'.2.2,
        chainRead_ge_bv01 st hfull hge h01.1 h01.2.1 h01.2.2]
      exact hc.hmem_ge i hge
    · have h01' : ¬(st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
          st'.bv01.testBit (i / dynBlockLayout.b - st'.bvBase) = true) := by
        rw [hc.hbb, hc.hbe, hc.hbv01]; exact h01
      by_cases h10 : st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
          st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true
      · have h10' : st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
            st'.bv10.testBit (i / dynBlockLayout.b - st'.bvBase) = true := by
          rw [h10bit, hc.hbb, hc.hbe]; exact h10
        have h01f : st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = false := by
          cases hb : st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) with
          | false => rfl
          | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
        have h01f' : st'.bv01.testBit (i / dynBlockLayout.b - st'.bvBase) = false := by
          rw [hc.hbb, hc.hbv01]; exact h01f
        have hpU : st'.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) =
            st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) :=
          hc.hmem_ge _ (by rw [ptrAddr_div]; exact hge)
        rw [chainRead_ge_bv10 st' hfull' hge' h10'.1 h10'.2.1 h01f' h10'.2.2,
          chainRead_ge_bv10 st hfull hge h10.1 h10.2.1 h01f h10.2.2, hpU]
        set B_w := st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b))
        have hBw_lt : B_w < st.threshold := (hbv10_wf.1 _ hge h10.2.1 h10.2.2).2.1
        rcases chainedDataAddr_div_mem (B_w := B_w) (B_u := i / dynBlockLayout.b)
            (r := i % dynBlockLayout.b) (by omega) (Nat.mod_lt i (by decide)) with hd | hd
        · refine hc.hmem_lt_other _ (by rw [hd]; exact hBw_lt) fun k hk1 hk2 hkb => ?_
          rw [hd]; intro heq
          have hBeq := hbv10_wf.2 (st.bvBase + k) (i / dynBlockLayout.b) (by omega) (by omega)
            (by simpa [Nat.add_sub_cancel_left] using hkb) hge h10.2.1 h10.2.2 heq
          omega
        · exact hc.hmem_ge _ (by rw [hd]; exact hge)
      · have h10' : ¬(st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
            st'.bv10.testBit (i / dynBlockLayout.b - st'.bvBase) = true) := by
          rw [h10bit, hc.hbb, hc.hbe]; exact h10
        cases hlu : lookupSgUnwritten st (i / dynBlockLayout.b) with
        | none =>
          rw [chainRead_ge_00 st' hfull' hge' h01' h10' (by rw [hlu_eq _ hge hi_lt]; exact hlu),
            chainRead_ge_00 st hfull hge h01 h10 hlu, hc.hinit]
        | some val =>
          rcases val with ⟨sgId0, s0, e0, B_w⟩
          rw [chainRead_ge_sg st' hfull' hge' h01' h10' (by rw [hlu_eq _ hge hi_lt]; exact hlu),
            chainRead_ge_sg st hfull hge h01 h10 hlu]
          simp only [lookupSgUnwritten_eq] at hlu
          split_ifs at hlu with hcond1 hcond2
          cases hlw0 : lookupSgWritten st
              (st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b))) with
          | none => rw [hlw0] at hlu; simp at hlu
          | some v0 =>
            rcases v0 with ⟨id1, s1, e1, bu1⟩
            rw [hlw0] at hlu; dsimp only at hlu
            split_ifs at hlu with hcond3
            simp only [Option.some.injEq, Prod.mk.injEq] at hlu
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hlu
            simp only [lookupSgWritten_eq] at hlw0
            simp only [hcond1.1, hcond2.1, and_self, ↓reduceIte] at hlw0
            split_ifs at hlw0 with hs1
            cases hsg1 : st.sgMap (st.mem (dynSgIdAddr _)) with
            | none => rw [hsg1] at hlw0; simp at hlw0
            | some e2 =>
              rw [hsg1] at hlw0; dsimp only at hlw0
              cases hv1 : e2.idx.vals ⟨st.mem (dynSlotAddr _), hs1⟩ with
              | none => rw [hv1] at hlw0; simp at hlw0
              | some bu2 =>
                rw [hv1] at hlw0; dsimp only at hlw0
                split_ifs at hlw0 with hp1
                rcases chainedDataAddr_div_mem
                    (B_w := st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)))
                    (B_u := i / dynBlockLayout.b) (r := i % dynBlockLayout.b)
                    (by omega) (Nat.mod_lt i (by decide)) with hd | hd
                · refine hc.hmem_lt_other _ (by rw [hd]; exact hcond2.1) fun k hk1 hk2 hkb => ?_
                  rw [hd, ← hp1]
                  exact (hsg_disj hcond1.1 _ e2 _ bu2 hsg1 hv1).2 (st.bvBase + k)
                    (by omega) (by omega) (by simpa [Nat.add_sub_cancel_left] using hkb)
                · exact hc.hmem_ge _ (by rw [hd]; exact hge)

/-! ## Section 2: Transitive Purification Memory & Liveness Invariants -/

/-- Transitive memory-preservation invariant across `cleanInvalidInSg`, `drainSgIntoVer`,
`purifySgList`, and `purifyVersions`:
* blocks `≥ threshold` are untouched;
* written blocks freed from `S` are initialized to `initVal`, while never-in-`S` written blocks
  are untouched;
* blocks still in `S` retain their original `ptrAddr` and `chainedDataAddr` words. -/
structure PurMemRel {w : ℕ} (st0 st : DynBlockState w) : Prop where
  ht : st.threshold = st0.threshold
  hinit : st.initVal = st0.initVal
  hmem_ge : ∀ a, st0.threshold ≤ a / dynBlockLayout.b → st.mem a = st0.mem a
  hmem_none : ∀ a, a / dynBlockLayout.b < st0.threshold →
    lookupSgWritten st (a / dynBlockLayout.b) = none →
    (lookupSgWritten st0 (a / dynBlockLayout.b) = none → st.mem a = st0.mem a) ∧
    ((lookupSgWritten st0 (a / dynBlockLayout.b)).isSome → st.mem a = st0.initVal)
  hmem_some : ∀ B_w, (lookupSgWritten st B_w).isSome →
    (lookupSgWritten st0 B_w).isSome ∧
    st.mem (dynBlockLayout.ptrAddr B_w) = st0.mem (dynBlockLayout.ptrAddr B_w) ∧
    (∀ B_u r, st0.threshold ≤ B_u → B_w ≠ B_u → r < dynBlockLayout.b →
      st.mem (dynBlockLayout.chainedDataAddr B_w B_u r) =
        st0.mem (dynBlockLayout.chainedDataAddr B_w B_u r))

theorem PurMemRel.refl {w : ℕ} (st : DynBlockState w) : PurMemRel st st where
  ht := rfl
  hinit := rfl
  hmem_ge := fun _ _ => rfl
  hmem_none := fun _ _ hnone => ⟨fun _ => rfl, fun hsome => by rw [hnone] at hsome; simp at hsome⟩
  hmem_some := fun _ hs => ⟨hs, rfl, fun _ _ _ _ _ => rfl⟩

theorem PurMemRel.trans {w : ℕ} {st0 st1 st2 : DynBlockState w}
    (h01 : PurMemRel st0 st1) (h12 : PurMemRel st1 st2) : PurMemRel st0 st2 where
  ht := h12.ht.trans h01.ht
  hinit := h12.hinit.trans h01.hinit
  hmem_ge := fun a ha =>
    (h12.hmem_ge a (by rw [h01.ht]; exact ha)).trans (h01.hmem_ge a ha)
  hmem_none := fun a ha hnone2 => by
    have ha1 : a / dynBlockLayout.b < st1.threshold := by rw [h01.ht]; exact ha
    cases h1 : lookupSgWritten st1 (a / dynBlockLayout.b) with
    | none =>
      have h12_eq := (h12.hmem_none a ha1 hnone2).1 h1
      have h01_p := h01.hmem_none a ha h1
      exact ⟨fun h0 => h12_eq.trans (h01_p.1 h0), fun h0 => h12_eq.trans (h01_p.2 h0)⟩
    | some _ =>
      have hs1 : (lookupSgWritten st1 (a / dynBlockLayout.b)).isSome := by simp [h1]
      have hs0 := (h01.hmem_some _ hs1).1
      refine ⟨fun h0 => by rw [h0] at hs0; simp at hs0, fun _ => ?_⟩
      exact ((h12.hmem_none a ha1 hnone2).2 hs1).trans h01.hinit
  hmem_some := fun B_w hs2 => by
    obtain ⟨hs1, hp12, hc12⟩ := h12.hmem_some B_w hs2
    obtain ⟨hs0, hp01, hc01⟩ := h01.hmem_some B_w hs1
    exact ⟨hs0, hp12.trans hp01, fun Bu r hge hne hr =>
      (hc12 Bu r (by rw [h01.ht]; exact hge) hne hr).trans (hc01 Bu r hge hne hr)⟩

/-- Temporary liveness predicate during `purifyVersions` for `v > v'`: chains already placed into
the target version `v'` are unconditionally live (they have all been filtered against their
original `minbound v ≤ N_new`), while all other versions use `isChainLive`. -/
@[expose] def purLive {w : ℕ} (st : DynBlockState w) (v' ver B_u : ℕ) : Bool :=
  if ver = v' then true else isChainLive st ver B_u

/-- Chains already in the target purification version `v'` are unconditionally `purLive`. -/
@[simp] theorem purLive_self {w : ℕ} (st : DynBlockState w) (v' B_u : ℕ) :
    purLive st v' v' B_u = true := by
  unfold purLive; simp

/-- For any version `ver ≠ v'`, `purLive` agrees with `isChainLive`. -/
theorem purLive_of_ne {w : ℕ} (st : DynBlockState w) {v' ver : ℕ} (hne : ver ≠ v') (B_u : ℕ) :
    purLive st v' ver B_u = isChainLive st ver B_u := by
  unfold purLive; simp [hne]

/-- `purLive` depends only on `vCur` and `verDict`. -/
theorem purLive_congr {w : ℕ} {st1 st2 : DynBlockState w}
    (hvc : st1.vCur = st2.vCur) (hvd : st1.verDict = st2.verDict) (v' ver B_u : ℕ) :
    purLive st1 v' ver B_u = purLive st2 v' ver B_u := by
  unfold purLive; simp only [isChainLive_eq]; rw [hvc, hvd]

/-- Branching characterization of `purLive`. -/
theorem purLive_eq_ite {w : ℕ} (st : DynBlockState w) (v' ver B_u : ℕ) :
    purLive st v' ver B_u = if ver = v' then true else isChainLive st ver B_u := rfl

/-- Geometric well-formedness & unwritten-block uniqueness under `purLive st v'`. -/
@[expose] def PurLiveWf (w : ℕ) (st : DynBlockState w) (maxBu v' : ℕ) : Prop :=
  ∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
    purLive st v' e.ver B_u = true →
      let B_w := e.partner s
      st.threshold ≤ B_u ∧ B_u < maxBu ∧
      st.mem (dynBlockLayout.ptrAddr B_w) = B_u ∧
      st.mem (dynBlockLayout.ptrAddr B_u) = B_w ∧
      (st.bvBase ≤ B_u → B_u < st.bvEnd →
        st.bv01.testBit (B_u - st.bvBase) = false ∧
        st.bv10.testBit (B_u - st.bvBase) = false) ∧
      (∀ sgId' e' (s' : Fin w), st.sgMap sgId' = some e' → e'.idx.vals s' = some B_u →
        purLive st v' e'.ver B_u = true → sgId' = sgId ∧ s' = s)

/-- Once every chain in version `v'` already satisfies `isChainLive st v' B_u = true` (right after
purifying `v = v'`), `purLive st v'` coincides with `isChainLive st` on every stored chain, so
`PurLiveWf` holds directly from `SgStoreInv.hwf`. -/
theorem purLiveWf_of_sgStoreInv_clean {w maxBu extraVer v' : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer)
    (hclean_v' : ∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.ver = v' →
      e.idx.vals s = some B_u → isChainLive st v' B_u = true) :
    PurLiveWf w st maxBu v' := by
  have heq_live : ∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
      purLive st v' e.ver B_u = isChainLive st e.ver B_u := by
    intro sgId e s B_u hsg hv
    unfold purLive
    by_cases hev : e.ver = v'
    · subst hev; simp [hclean_v' sgId e s B_u hsg rfl hv]
    · simp [hev]
  intro sgId e s B_u hsg hv hpl
  rw [heq_live sgId e s B_u hsg hv] at hpl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (h.hwf sgId e s B_u hsg hv).2.2.2.2.2 hpl
  refine ⟨h1, h2, h3, h4, h5, fun sgId' e' s' hsg' hv' hpl' => ?_⟩
  rw [heq_live sgId' e' s' B_u hsg' hv'] at hpl'
  exact h6 sgId' e' s' hsg' hv' hpl'

/-! ## Section 3: `cleanInvalidInSg` Specification (Case 5D & `purifySgList`) -/

/-- Exact field-level behavior of `deleteFromSg` on `latestSg` (never touches `mem`). -/
private theorem deleteFromSg_latest_raw {w : ℕ} {st : DynBlockState w} {sgId : ℕ}
    {e : SubgroupEntry w} (hsg : st.sgMap sgId = some e) (hlat : st.latestSg = some sgId)
    {s : Fin w} (hs : (e.idx.vals s).isSome = true) :
    let st1 := deleteFromSg st sgId s
    let e1 := e.deleteChain s
    st1.mem = st.mem ∧ st1.curFull = st.curFull ∧ st1.verSgs = st.verSgs ∧
    (∀ id, id ≠ sgId → st1.sgMap id = st.sgMap id) ∧
    (if e1.idx.size = 0 then st1.sgMap sgId = none ∧ st1.latestSg = none
      else st1.sgMap sgId = some e1 ∧ st1.latestSg = some sgId) := by
  simp only [deleteFromSg_eq]
  simp only [hsg, hs, Bool.true_eq_false, ↓reduceIte, hlat]
  by_cases hz : (e.deleteChain s).idx.size = 0
  · simp only [hz, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, fun id hid => Function.update_of_ne hid _ _, by simp, trivial⟩
  · simp only [hz, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, fun id hid => Function.update_of_ne hid _ _, by simp, trivial⟩

/-- `deleteFromSg` on an old-version subgroup (`e.ver < st.vCur`) leaves `st.mem` unchanged. -/
private theorem deleteFromSg_old_mem {w : ℕ} {st : DynBlockState w} {sgId : ℕ}
    {e : SubgroupEntry w} (hsg : st.sgMap sgId = some e) (hlat : st.latestSg ≠ some sgId)
    (hver : e.ver ≠ st.vCur) {s : Fin w} (hs : (e.idx.vals s).isSome = true) :
    (deleteFromSg st sgId s).mem = st.mem := by
  simp only [deleteFromSg_eq]
  simp only [hsg, hs, Bool.true_eq_false, ↓reduceIte, hlat, hver]
  split_ifs <;> rfl

/-- Bundled post-condition of `cleanInvalidInSg sgId bound fuel st`. -/
structure CleanInvalidPost (w maxBu : ℕ) (extra : Option ℕ) (extraVer : ℕ)
    (st : DynBlockState w) (sgId bound : ℕ) (e : SubgroupEntry w)
    (st' : DynBlockState w) (d : ℕ) : Prop where
  hinv : SgStoreInv w st' maxBu extra extraVer
  hfull : st'.fullInit = st.fullInit
  hN : st'.numBlocks = st.numBlocks
  ht : st'.threshold = st.threshold
  hinit : st'.initVal = st.initVal
  huc : st'.useChain = st.useChain
  hbb : st'.bvBase = st.bvBase
  hbe : st'.bvEnd = st.bvEnd
  hbv01 : st'.bv01 = st.bv01
  hbv10 : st'.bv10 = st.bv10
  hvd : st'.verDict = st.verDict
  hvc : st'.vCur = st.vCur
  hcf : st'.curFull = st.curFull
  hmem : PurMemRel st st'
  hsg_other : ∀ id, id ≠ sgId → st'.sgMap id = st.sgMap id
  hsg_self_ver : ∀ e', st'.sgMap sgId = some e' → e'.ver = e.ver
  hclean : ∀ e' (s' : Fin w) bu', st'.sgMap sgId = some e' → e'.idx.vals s' = some bu' →
    bu' < bound
  hbwd : ∀ id e' (s' : Fin w) bu', st'.sgMap id = some e' → e'.idx.vals s' = some bu' →
    ∃ e0, st.sgMap id = some e0 ∧ e0.idx.vals s' = some bu' ∧
      e0.ver = e'.ver ∧ e0.partner s' = e'.partner s'
  hfwd : ∀ id e0 (s0 : Fin w) bu0, st.sgMap id = some e0 → e0.idx.vals s0 = some bu0 →
    (id ≠ sgId ∨ bu0 < bound) →
    ∃ e', st'.sgMap id = some e' ∧ e'.idx.vals s0 = some bu0 ∧
      e'.ver = e0.ver ∧ e'.partner s0 = e0.partner s0
  hvs_other : ∀ u, u ≠ e.ver → st'.verSgs u = st.verSgs u
  hold_sgs : e.ver < st.vCur →
    st'.latestSg = st.latestSg ∧
    st'.verSgs e.ver = (if (st'.sgMap sgId).isSome then st.verSgs e.ver
      else listEraseOne sgId (st.verSgs e.ver))
  hlat_sgs : e.ver = st.vCur →
    st'.verSgs e.ver = st.verSgs e.ver ∧
    st'.latestSg = if (st'.sgMap sgId).isSome then some sgId else none
  hdel_sz : d + (match st'.sgMap sgId with | none => 0 | some e' => e'.idx.size) = e.idx.size
  htot : sgTotalChains st' + d = sgTotalChains st
  hmiss : sgMissingSlots st' ≤ sgMissingSlots st + (if e.ver < st.vCur then d else 0)
  hgold : sgGoldNum st' + d * e.ver = sgGoldNum st
  hold_cnt_le : oldSubgroups st' ≤ oldSubgroups st
  htot_cnt_le : sgTotalCount st' ≤ sgTotalCount st
  hbv01_cnt : activeBv01Count st' = activeBv01Count st
  hbv10_cnt : activeBv10Count st' = activeBv10Count st
  hfree : dynFreeBlocks st' = dynFreeBlocks st
  hpot : dynBlockPot w st' + (if e.ver = st.vCur then 120 else 80) * d ≤ dynBlockPot w st

/-- Single deletion + partner-block initialization step for `cleanInvalidInSg`. -/
private theorem cleanInvalidInSg_one_step {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer)
    (hinit_bd : st.initVal < 2 ^ w)
    {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (hact : sgId ∈ allActiveSgIds st) (hncf : sgId ∉ st.curFull)
    (hsg : st.sgMap sgId = some e) (hval : e.idx.vals s = some B_u) :
    let B_w := e.partner s
    let st1 := deleteFromSg st sgId s
    let st2 := { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
    SgStoreInv w st2 maxBu extra extraVer ∧
    PurMemRel st st2 ∧
    st2.fullInit = st.fullInit ∧ st2.numBlocks = st.numBlocks ∧ st2.threshold = st.threshold ∧
    st2.initVal = st.initVal ∧ st2.useChain = st.useChain ∧ st2.bvBase = st.bvBase ∧
    st2.bvEnd = st.bvEnd ∧ st2.bv01 = st.bv01 ∧ st2.bv10 = st.bv10 ∧
    st2.verDict = st.verDict ∧ st2.vCur = st.vCur ∧ st2.curFull = st.curFull ∧
    (∀ id, id ≠ sgId → st2.sgMap id = st.sgMap id) ∧
    (if e.idx.size = 1 then st2.sgMap sgId = none
      else st2.sgMap sgId = some (e.deleteChain s)) ∧
    (∀ u, u ≠ e.ver → st2.verSgs u = st.verSgs u) ∧
    (e.ver < st.vCur → st2.latestSg = st.latestSg ∧
      st2.verSgs e.ver = if e.idx.size = 1 then listEraseOne sgId (st.verSgs e.ver)
        else st.verSgs e.ver) ∧
    (e.ver = st.vCur → st2.verSgs e.ver = st.verSgs e.ver ∧
      st2.latestSg = if e.idx.size = 1 then none else some sgId) ∧
    sgTotalChains st2 + 1 = sgTotalChains st ∧
    sgMissingSlots st2 ≤ sgMissingSlots st + (if e.ver < st.vCur then 1 else 0) ∧
    sgGoldNum st2 + e.ver = sgGoldNum st ∧
    oldSubgroups st2 ≤ oldSubgroups st ∧
    sgTotalCount st2 ≤ sgTotalCount st ∧
    activeBv01Count st2 = activeBv01Count st ∧
    activeBv10Count st2 = activeBv10Count st ∧
    dynFreeBlocks st2 = dynFreeBlocks st ∧
    dynBlockPot w st2 + (if e.ver = st.vCur then 120 else 80) ≤ dynBlockPot w st := by
  have hinfo := sgStore_entry_info h hsg
  have he_inv : e.Inv := hinfo.1
  have hpos : 0 < e.idx.size := hinfo.2.1
  have hdel_e := SubgroupEntry.deleteChain_spec he_inv (s := s) (by simp [hval])
  set B_w := e.partner s
  set st1 := deleteFromSg st sgId s
  set st2 : DynBlockState w := { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
  have hd := deleteFromSg_spec h hact hsg hval
  have hs_some : (e.idx.vals s).isSome = true := by simp [hval]
  have hmem1 : st1.mem = st.mem := by
    by_cases hlat : st.latestSg = some sgId
    · exact (deleteFromSg_latest_raw hsg hlat hs_some).1
    · rcases hinfo.2.2.2 with ⟨hlt, _⟩ | ⟨_, hcf | hl⟩
      · exact deleteFromSg_old_mem hsg hlat (by omega) hs_some
      · exact absurd hcf hncf
      · exact absurd hl hlat
  have hcf1 : st1.curFull = st.curFull := by
    by_cases hlat : st.latestSg = some sgId
    · exact (deleteFromSg_latest_raw hsg hlat hs_some).2.1
    · rcases hinfo.2.2.2 with ⟨hlt, _⟩ | ⟨_, hcf | hl⟩
      · exact (hd.hold_branch hlt).2.2.2.1
      · exact absurd hcf hncf
      · exact absurd hl hlat
  have hsg_other1 : ∀ id, id ≠ sgId → st1.sgMap id = st.sgMap id := by
    by_cases hlat : st.latestSg = some sgId
    · exact (deleteFromSg_latest_raw hsg hlat hs_some).2.2.2.1
    · rcases hinfo.2.2.2 with ⟨hlt, _⟩ | ⟨_, hcf | hl⟩
      · exact (hd.hold_branch hlt).2.2.2.2.1
      · exact absurd hcf hncf
      · exact absurd hl hlat
  have hsg_self1 : if e.idx.size = 1 then st1.sgMap sgId = none
      else st1.sgMap sgId = some (e.deleteChain s) := by
    by_cases hlat : st.latestSg = some sgId
    · have hr := (deleteFromSg_latest_raw hsg hlat hs_some).2.2.2.2
      by_cases h1 : e.idx.size = 1
      · have hz : (e.deleteChain s).idx.size = 0 := by rw [hdel_e.2.2.1]; omega
        simp only [h1, ↓reduceIte]; simp only [hz, ↓reduceIte] at hr; exact hr.1
      · have hnz : (e.deleteChain s).idx.size ≠ 0 := by rw [hdel_e.2.2.1]; omega
        simp only [h1, ↓reduceIte]; simp only [hnz, ↓reduceIte] at hr; exact hr.1
    · rcases hinfo.2.2.2 with ⟨hlt, _⟩ | ⟨_, hcf | hl⟩
      · have hr := (hd.hold_branch hlt).2.2.2.2.2.2
        split_ifs at hr ⊢ with h1
        · exact hr.1
        · exact hr.1
      · exact absurd hcf hncf
      · exact absurd hl hlat
  have hvs_other1 : ∀ u, u ≠ e.ver → st1.verSgs u = st.verSgs u := by
    by_cases hlat : st.latestSg = some sgId
    · intro u _; exact congrFun (deleteFromSg_latest_raw hsg hlat hs_some).2.2.1 u
    · rcases hinfo.2.2.2 with ⟨hlt, _⟩ | ⟨_, hcf | hl⟩
      · exact (hd.hold_branch hlt).2.2.2.2.2.1
      · exact absurd hcf hncf
      · exact absurd hl hlat
  have hold_sgs1 : e.ver < st.vCur → st1.latestSg = st.latestSg ∧
      st1.verSgs e.ver = if e.idx.size = 1 then listEraseOne sgId (st.verSgs e.ver)
        else st.verSgs e.ver := fun hlt => by
    have hb := hd.hold_branch hlt
    refine ⟨hb.2.2.1, ?_⟩
    have hr := hb.2.2.2.2.2.2
    split_ifs at hr ⊢ <;> exact hr.2
  have hlat_sgs1 : e.ver = st.vCur → st1.verSgs e.ver = st.verSgs e.ver ∧
      st1.latestSg = if e.idx.size = 1 then none else some sgId := fun heq => by
    have hlat : st.latestSg = some sgId := by
      rcases hinfo.2.2.2 with ⟨hlt, _⟩ | ⟨_, hcf | hl⟩
      · omega
      · exact absurd hcf hncf
      · exact hl
    have hr := deleteFromSg_latest_raw hsg hlat hs_some
    refine ⟨congrFun hr.2.2.1 e.ver, ?_⟩
    have hr2 := hr.2.2.2.2
    by_cases h1 : e.idx.size = 1
    · have hz : (e.deleteChain s).idx.size = 0 := by rw [hdel_e.2.2.1]; omega
      simp only [h1, ↓reduceIte]; simp only [hz, ↓reduceIte] at hr2; exact hr2.2
    · have hnz : (e.deleteChain s).idx.size ≠ 0 := by rw [hdel_e.2.2.1]; omega
      simp only [h1, ↓reduceIte]; simp only [hnz, ↓reduceIte] at hr2; exact hr2.2
  have hw0 := h.hwf sgId e s B_u hsg hval
  have hBw_lt : B_w < st.threshold := hw0.1
  have hBw_nsg1 : ∀ sgId' e' (s' : Fin w) B_u', st1.sgMap sgId' = some e' →
      e'.idx.vals s' = some B_u' → e'.partner s' ≠ B_w :=
    (sgStore_lookupSgWritten_none_iff hd.hinv B_w).mp hd.hlw_Bw
  have hmem2_bd : ∀ a, st2.mem a < 2 ^ w :=
    initBlockMem_bd hd.hinv.hmem_bd (by rw [hd.hinit]; exact hinit_bd)
  have hmem2_ne : ∀ a, a / dynBlockLayout.b ≠ B_w → st2.mem a = st1.mem a :=
    fun a hne => initBlockMem_ne hne
  have hptr2_ne : ∀ B', B' ≠ B_w →
      st2.mem (dynBlockLayout.ptrAddr B') = st1.mem (dynBlockLayout.ptrAddr B') :=
    fun B' hne => hmem2_ne _ (by rw [ptrAddr_div]; exact hne)
  have hinv2 : SgStoreInv w st2 maxBu extra extraVer :=
    { huc := hd.hinv.huc, hfull := hd.hinv.hfull, ht_le := hd.hinv.ht_le,
      hw13 := hd.hinv.hw13, hmax_bd := hd.hinv.hmax_bd, hmem_bd := hmem2_bd,
      hbv_base := hd.hinv.hbv_base, hbv_end := hd.hinv.hbv_end, hvd := hd.hinv.hvd,
      hnd_all := hd.hinv.hnd_all, hdom := hd.hinv.hdom, hfree_nd := hd.hinv.hfree_nd,
      hfree_disj := hd.hinv.hfree_disj, hact_lt := hd.hinv.hact_lt, hnext_eq := hd.hinv.hnext_eq,
      hnext_bd := hd.hinv.hnext_bd, hver_hi := hd.hinv.hver_hi, hcnt_hi := hd.hinv.hcnt_hi,
      hver_sgs := hd.hinv.hver_sgs, hcur_cnt := hd.hinv.hcur_cnt, hcur_full := hd.hinv.hcur_full,
      hlatest := hd.hinv.hlatest, hextra := hd.hinv.hextra,
      hwf := fun sgId' e' s' B_u' hsg' hv' => by
        have hw1 := hd.hinv.hwf sgId' e' s' B_u' hsg' hv'
        have hne_p : e'.partner s' ≠ B_w := hBw_nsg1 sgId' e' s' B_u' hsg' hv'
        refine ⟨hw1.1,
          (hmem2_ne _ (by rw [dynSgIdAddr_div]; exact hne_p)).trans hw1.2.1,
          (hmem2_ne _ (by rw [dynSlotAddr_div]; exact hne_p)).trans hw1.2.2.1,
          fun Bu2 h1 h2 h3 => ?_,
          hw1.2.2.2.2.1, fun hlive => ?_⟩
        · dsimp only [st2] at h1
          rw [hptr2_ne Bu2 (by rw [hd.ht] at h1; omega)]
          exact hw1.2.2.2.1 Bu2 h1 h2 h3
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw1.2.2.2.2.2 hlive
          refine ⟨h1, h2, (hptr2_ne _ hne_p).trans h3,
            (hptr2_ne B_u' (by rw [hd.ht] at h1; omega)).trans h4, h5, h6⟩ }
  have hlw2_Bw : lookupSgWritten st2 B_w = none :=
    (sgStore_lookupSgWritten_none_iff hinv2 B_w).mpr hBw_nsg1
  have hlw2_ne : ∀ B', B' ≠ B_w →
      ((lookupSgWritten st2 B').isSome ↔ (lookupSgWritten st B').isSome) := by
    intro B' hne
    have h12 : (lookupSgWritten st2 B').isSome ↔ (lookupSgWritten st1 B').isSome := by
      constructor <;> intro hs
      · cases hm : lookupSgWritten st2 B' with
        | none => rw [hm] at hs; simp at hs
        | some val =>
          rcases val with ⟨id0, s0, e0, bu0⟩
          obtain ⟨hsg0, hv0, hp0⟩ :=
            (sgStore_lookupSgWritten_some_iff hinv2 B' id0 s0 e0 bu0).mp hm
          rw [(sgStore_lookupSgWritten_some_iff hd.hinv B' id0 s0 e0 bu0).mpr ⟨hsg0, hv0, hp0⟩]
          simp
      · cases hm : lookupSgWritten st1 B' with
        | none => rw [hm] at hs; simp at hs
        | some val =>
          rcases val with ⟨id0, s0, e0, bu0⟩
          obtain ⟨hsg0, hv0, hp0⟩ :=
            (sgStore_lookupSgWritten_some_iff hd.hinv B' id0 s0 e0 bu0).mp hm
          rw [(sgStore_lookupSgWritten_some_iff hinv2 B' id0 s0 e0 bu0).mpr ⟨hsg0, hv0, hp0⟩]; simp
    exact h12.trans (hd.hlw_other B' hne).1
  have hlw0_Bw : (lookupSgWritten st B_w).isSome := by
    rw [(sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩]; simp
  have hpur : PurMemRel st st2 :=
    { ht := hd.ht, hinit := hd.hinit,
      hmem_ge := fun a ha => (hmem2_ne a (by omega)).trans (by rw [hmem1]),
      hmem_none := fun a ha hnone2 => by
        by_cases hdiv : a / dynBlockLayout.b = B_w
        · refine ⟨fun h0 => by rw [← hdiv, h0] at hlw0_Bw; simp at hlw0_Bw, fun _ => ?_⟩
          dsimp only [st2]; rw [initBlockMem_eq hdiv, hd.hinit]
        · have hnone0 : lookupSgWritten st (a / dynBlockLayout.b) = none := by
            cases hm : lookupSgWritten st (a / dynBlockLayout.b) with
            | none => rfl
            | some _ =>
              have hs2 := (hlw2_ne _ hdiv).mpr (by simp [hm])
              rw [hnone2] at hs2; simp at hs2
          refine ⟨fun _ => (hmem2_ne a hdiv).trans (by rw [hmem1]),
            fun hs0 => by rw [hnone0] at hs0; simp at hs0⟩
      hmem_some := fun B' hs2 => by
        have hne : B' ≠ B_w := fun heq => by rw [heq, hlw2_Bw] at hs2; simp at hs2
        refine ⟨(hlw2_ne B' hne).mp hs2,
          (hptr2_ne B' hne).trans (by rw [hmem1]),
          fun Bu r hge hne_bu hr => ?_⟩
        rcases chainedDataAddr_div_mem hne_bu hr with hd' | hd'
        · exact (hmem2_ne _ (by rw [hd']; exact hne)).trans (by rw [hmem1])
        · exact (hmem2_ne _ (by rw [hd']; omega)).trans (by rw [hmem1]) }
  have hold_cnt_le : oldSubgroups st2 ≤ oldSubgroups st := by
    simp only [oldSubgroups_eq]; dsimp only [st2]; rw [hd.hvc]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases hue : u = e.ver
    · subst hue
      have hlt : e.ver < st.vCur := Finset.mem_range.mp hu
      rw [(hold_sgs1 hlt).2]
      split_ifs
      · by_cases hmem : sgId ∈ st.verSgs e.ver
        · have := listEraseOne_length_mem hmem; omega
        · rw [listEraseOne_of_not_mem hmem]
      · exact le_rfl
    · rw [hvs_other1 u hue]
  have htot_cnt_le : sgTotalCount st2 ≤ sgTotalCount st := by
    simp only [sgTotalCount_eq]; dsimp only [st2]
    change oldSubgroups st2 + st1.curFull.length + (if st1.latestSg.isSome then 1 else 0) ≤
      oldSubgroups st + st.curFull.length + (if st.latestSg.isSome then 1 else 0)
    rw [hcf1]
    have hlat_le : (if st1.latestSg.isSome then 1 else 0) ≤
        (if st.latestSg.isSome then 1 else 0) := by
      rcases hinfo.2.2.2 with ⟨hlt, _⟩ | ⟨heq, hcf | hl⟩
      · rw [(hold_sgs1 hlt).1]
      · exact absurd hcf hncf
      · rw [(hlat_sgs1 heq).2, hl]; by_cases h1 : e.idx.size = 1 <;> simp [h1]
    omega
  exact ⟨hinv2, hpur, hd.hfull, hd.hN, hd.ht, hd.hinit, hd.huc, hd.hbb, hd.hbe, hd.hbv01, hd.hbv10,
    hd.hvd, hd.hvc, hcf1, hsg_other1, hsg_self1, hvs_other1, hold_sgs1, hlat_sgs1, hd.htot,
    hd.hmiss, hd.hgold, hold_cnt_le, htot_cnt_le, hd.hbv01_cnt, hd.hbv10_cnt, hd.hfree, hd.hpot⟩

/-- Complete specification of `cleanInvalidInSg sgId bound fuel st` for any non-`curFull` subgroup
(either `latestSg` in Case 5D or an old-version subgroup `sgId ∈ st.verSgs v` in `purifySgList`). -/
theorem cleanInvalidInSg_spec {w maxBu extraVer : ℕ} {extra : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer) (hinit_bd : st.initVal < 2 ^ w)
    {sgId bound fuel : ℕ} {e : SubgroupEntry w}
    (hact : sgId ∈ allActiveSgIds st) (hncf : sgId ∉ st.curFull)
    (hsg : st.sgMap sgId = some e) (hfuel : e.idx.size ≤ fuel) :
    CleanInvalidPost w maxBu extra extraVer st sgId bound e
      (cleanInvalidInSg sgId bound fuel st).1 (cleanInvalidInSg sgId bound fuel st).2 := by
  induction fuel generalizing st e with
  | zero =>
    have hpos := (sgStore_entry_info h hsg).2.1
    omega
  | succ fuel ih =>
    have hinfo := sgStore_entry_info h hsg
    have he_inv : e.Inv := hinfo.1
    rw [cleanInvalidInSg_succ]
    rw [hsg]
    dsimp only
    set invalidOpt := if bound = 0 then e.idx.findMax else e.idx.findInvalid (bound - 1)
    have hopt_none : invalidOpt = none →
        ∀ (s' : Fin w) bu', e.idx.vals s' = some bu' → bu' < bound := by
      intro hnone s' bu' hv'
      by_cases hb0 : bound = 0
      · simp only [invalidOpt, hb0, ↓reduceIte] at hnone
        have hall := (DynamicSubgroup.findMax_spec he_inv.1).1.mp hnone
        rw [hall s'] at hv'; simp at hv'
      · simp only [invalidOpt, hb0, ↓reduceIte] at hnone
        have hle := (DynamicSubgroup.findInvalid_spec he_inv.1 (bound - 1)).1.mp hnone s' bu' hv'
        omega
    have hopt_some : ∀ s bu, invalidOpt = some (s, bu) →
        e.idx.vals s = some bu ∧ bound ≤ bu := by
      intro s bu hsome
      by_cases hb0 : bound = 0
      · simp only [invalidOpt, hb0, ↓reduceIte] at hsome
        exact ⟨((DynamicSubgroup.findMax_spec he_inv.1).2 s bu hsome).1,
          by rw [hb0]; exact Nat.zero_le _⟩
      · simp only [invalidOpt, hb0, ↓reduceIte] at hsome
        obtain ⟨hvs, hgt⟩ := (DynamicSubgroup.findInvalid_spec he_inv.1 (bound - 1)).2 s bu hsome
        exact ⟨hvs, by omega⟩
    cases hinv_opt : invalidOpt with
    | none =>
      dsimp only
      have hclean0 := hopt_none hinv_opt
      exact
        { hinv := h, hfull := rfl, hN := rfl, ht := rfl, hinit := rfl, huc := rfl, hbb := rfl,
          hbe := rfl, hbv01 := rfl, hbv10 := rfl, hvd := rfl, hvc := rfl, hcf := rfl,
          hmem := PurMemRel.refl st, hsg_other := fun _ _ => rfl,
          hsg_self_ver := fun e' he' => by rw [hsg] at he'; cases he'; rfl,
          hclean := fun e' s' bu' he' hv' => by
            rw [hsg] at he'; cases he'; exact hclean0 s' bu' hv',
          hbwd := fun id e' s' bu' he' hv' => ⟨e', he', hv', rfl, rfl⟩,
          hfwd := fun id e0 s0 bu0 he0 hv0 _ => ⟨e0, he0, hv0, rfl, rfl⟩,
          hvs_other := fun _ _ => rfl,
          hold_sgs := fun _ => ⟨rfl, by simp [hsg]⟩,
          hlat_sgs := fun heq => ⟨rfl, by
            rcases hinfo.2.2.2 with ⟨hlt, _⟩ | ⟨_, hcf | hl⟩
            · omega
            · exact absurd hcf hncf
            · simp [hsg, hl]⟩,
          hdel_sz := by simp [hsg],
          htot := by omega, hmiss := by omega, hgold := by omega,
          hold_cnt_le := le_rfl, htot_cnt_le := le_rfl,
          hbv01_cnt := rfl, hbv10_cnt := rfl, hfree := rfl, hpot := by omega }
    | some p =>
      rcases p with ⟨s, B_u⟩
      dsimp only
      obtain ⟨hval, hBu_ge⟩ := hopt_some s B_u hinv_opt
      have hstep := cleanInvalidInSg_one_step h hinit_bd hact hncf hsg hval
      obtain ⟨hinv2, hpur2, hfull2, hN2, ht2, hinit2, huc2, hbb2, hbe2, hbv01_2, hbv10_2,
        hvd2, hvc2, hcf2, hsg_o2, hsg_s2, hvs_o2, hold2, hlat2, htot2, hmiss2, hgold2,
        hold_le2, htot_le2, h01_2, h10_2, hfree2, hpot2⟩ := hstep
      set B_w := e.partner s
      set st1 := deleteFromSg st sgId s
      set st2 : DynBlockState w := { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
      have hdel_e := SubgroupEntry.deleteChain_spec he_inv (s := s) (by simp [hval])
      by_cases hsz1 : e.idx.size = 1
      · simp only [hsz1, ↓reduceIte] at hsg_s2
        have hrec_eq : cleanInvalidInSg sgId bound fuel st2 = (st2, 0) := by
          cases fuel with
          | zero => rfl
          | succ k => rw [cleanInvalidInSg_succ, hsg_s2]
        rw [hrec_eq]
        dsimp only
        refine
          { hinv := hinv2, hfull := hfull2, hN := hN2, ht := ht2, hinit := hinit2, huc := huc2,
            hbb := hbb2, hbe := hbe2, hbv01 := hbv01_2, hbv10 := hbv10_2, hvd := hvd2, hvc := hvc2,
            hcf := hcf2, hmem := hpur2, hsg_other := hsg_o2,
            hsg_self_ver := fun e' he' => by rw [hsg_s2] at he'; simp at he',
            hclean := fun e' _ _ he' _ => by rw [hsg_s2] at he'; simp at he',
            hbwd := fun id e' s' bu' he' hv' => by
              have hid : id ≠ sgId := fun heq => by rw [heq, hsg_s2] at he'; simp at he'
              rw [hsg_o2 id hid] at he'
              exact ⟨e', he', hv', rfl, rfl⟩,
            hfwd := fun id e0 s0 bu0 he0 hv0 hcond => by
              by_cases hid : id = sgId
              · subst id; rw [hsg] at he0; cases he0
                have hs0 : s0 = s := by
                  by_contra hne
                  have hge2 : 2 ≤ e.idx.size := by
                    rw [DynamicSubgroup.size_eq_card he_inv.1]
                    have hsub : ({s, s0} : Finset (Fin w)) ⊆
                        Finset.univ.filter fun t => (e.idx.vals t).isSome := by
                      intro t ht
                      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      rcases ht with rfl | rfl <;> simp [hval, hv0]
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_pair (Ne.symm hne)] at hc; exact hc
                  omega
                subst hs0; rw [hval] at hv0; cases hv0
                exact absurd (hcond.resolve_left (by simp)) (by omega)
              · exact ⟨e0, (hsg_o2 id hid).trans he0, hv0, rfl, rfl⟩,
            hvs_other := hvs_o2,
            hold_sgs := fun hlt => by
              obtain ⟨hl, hv⟩ := hold2 hlt
              simp only [hsz1, ↓reduceIte] at hv
              simp [hsg_s2, hl, hv],
            hlat_sgs := fun heq => by
              obtain ⟨hv, hl⟩ := hlat2 heq
              simp only [hsz1, ↓reduceIte] at hl
              simp [hsg_s2, hl, hv],
            hdel_sz := by simp [hsg_s2, hsz1],
            htot := htot2, hmiss := hmiss2, hgold := by simpa using hgold2,
            hold_cnt_le := hold_le2, htot_cnt_le := htot_le2,
            hbv01_cnt := h01_2, hbv10_cnt := h10_2, hfree := hfree2,
            hpot := by simpa using hpot2 }
      · simp only [hsz1, ↓reduceIte] at hsg_s2
        set e2 := e.deleteChain s
        have hact2 : sgId ∈ allActiveSgIds st2 := by
          have hmem := (hinv2.hdom sgId).mpr (by simp [hsg_s2])
          rw [List.mem_append] at hmem
          refine hmem.resolve_right fun hex => ?_
          have hnd0 := h.hnd_all
          exact (List.nodup_append.mp hnd0).2.2 sgId hact sgId hex rfl
        have hncf2 : sgId ∉ st2.curFull := by rw [hcf2]; exact hncf
        have hsz2 : e2.idx.size = e.idx.size - 1 := hdel_e.2.2.1
        have hrec := ih hinv2 (by rw [hinit2]; exact hinit_bd) hact2 hncf2 hsg_s2 (by omega)
        set r := cleanInvalidInSg sgId bound fuel st2
        have he2_ver : e2.ver = e.ver := hdel_e.2.1
        have hvc_eq : st2.vCur = st.vCur := hvc2
        refine
          { hinv := hrec.hinv, hfull := hrec.hfull.trans hfull2, hN := hrec.hN.trans hN2,
            ht := hrec.ht.trans ht2, hinit := hrec.hinit.trans hinit2, huc := hrec.huc.trans huc2,
            hbb := hrec.hbb.trans hbb2, hbe := hrec.hbe.trans hbe2,
            hbv01 := hrec.hbv01.trans hbv01_2, hbv10 := hrec.hbv10.trans hbv10_2,
            hvd := hrec.hvd.trans hvd2, hvc := hrec.hvc.trans hvc2, hcf := hrec.hcf.trans hcf2,
            hmem := hpur2.trans hrec.hmem,
            hsg_other := fun id hid => (hrec.hsg_other id hid).trans (hsg_o2 id hid),
            hsg_self_ver := fun e' he' => (hrec.hsg_self_ver e' he').trans he2_ver,
            hclean := hrec.hclean,
            hbwd := fun id e' s' bu' he' hv' => by
              obtain ⟨e1, he1, hv1, hver1, hp1⟩ := hrec.hbwd id e' s' bu' he' hv'
              by_cases hid : id = sgId
              · subst hid; rw [hsg_s2] at he1; cases he1
                rw [hdel_e.2.2.2.1] at hv1
                have hs' : s' ≠ s := fun heq => by subst heq; simp at hv1
                rw [Function.update_of_ne hs'] at hv1
                exact ⟨e, hsg, hv1, he2_ver.symm.trans hver1, by rw [← hp1, hdel_e.2.2.2.2]⟩
              · rw [hsg_o2 id hid] at he1
                exact ⟨e1, he1, hv1, hver1, hp1⟩,
            hfwd := fun id e0 s0 bu0 he0 hv0 hcond => by
              by_cases hid : id = sgId
              · subst id; rw [hsg] at he0; cases he0
                have hbu_lt : bu0 < bound := hcond.resolve_left (by simp)
                have hs0 : s0 ≠ s := fun heq => by
                  subst heq; rw [hval] at hv0; cases hv0; omega
                have hv2 : e2.idx.vals s0 = some bu0 := by
                  rw [hdel_e.2.2.2.1, Function.update_of_ne hs0]; exact hv0
                obtain ⟨e', he', hv', hver', hp'⟩ := hrec.hfwd sgId e2 s0 bu0 hsg_s2 hv2 hcond
                exact ⟨e', he', hv', hver'.trans he2_ver, hp'.trans (by rw [hdel_e.2.2.2.2])⟩
              · exact hrec.hfwd id e0 s0 bu0 ((hsg_o2 id hid).trans he0) hv0 hcond,
            hvs_other := fun u hu => (hrec.hvs_other u (by rw [he2_ver]; exact hu)).trans
              (hvs_o2 u hu),
            hold_sgs := fun hlt => by
              obtain ⟨hl2, hv2⟩ := hold2 hlt
              simp only [hsz1, ↓reduceIte] at hv2
              obtain ⟨hlr, hvr⟩ := hrec.hold_sgs (by rw [he2_ver, hvc_eq]; exact hlt)
              rw [he2_ver] at hvr
              exact ⟨hlr.trans hl2, by rw [hvr, hv2]⟩,
            hlat_sgs := fun heq => by
              obtain ⟨hv2, hl2⟩ := hlat2 heq
              simp only [hsz1, ↓reduceIte] at hl2
              obtain ⟨hvr, hlr⟩ := hrec.hlat_sgs (by rw [he2_ver, hvc_eq]; exact heq)
              rw [he2_ver] at hvr
              exact ⟨hvr.trans hv2, hlr⟩,
            hdel_sz := by have := hrec.hdel_sz; omega,
            htot := by have := hrec.htot; omega,
            hmiss := by
              have hm := hrec.hmiss
              rw [he2_ver, hvc_eq] at hm
              split_ifs at hm hmiss2 ⊢ <;> omega,
            hgold := by
              have hg := hrec.hgold
              rw [he2_ver] at hg
              have hmul : (r.2 + 1) * e.ver = r.2 * e.ver + e.ver := by ring
              omega,
            hold_cnt_le := le_trans hrec.hold_cnt_le hold_le2,
            htot_cnt_le := le_trans hrec.htot_cnt_le htot_le2,
            hbv01_cnt := hrec.hbv01_cnt.trans h01_2,
            hbv10_cnt := hrec.hbv10_cnt.trans h10_2,
            hfree := hrec.hfree.trans hfree2,
            hpot := by
              have hp := hrec.hpot
              rw [he2_ver, hvc_eq] at hp
              split_ifs at hp hpot2 ⊢ <;> omega }

/-- `cleanInvalidInSg` on a version `v ≠ v'` preserves `PurLiveWf` (since every deleted chain had
`B_u ≥ bound`, so when `bound = st.verDict.minbound v`, every deleted chain was already dead, and
every surviving chain retains its `ptrAddr` and uniqueness). -/
theorem cleanInvalidInSg_purLiveWf {w maxBu extraVer v' : ℕ} {extra : Option ℕ}
    {st st' : DynBlockState w} {sgId bound d : ℕ} {e : SubgroupEntry w}
    (hpl : PurLiveWf w st maxBu v')
    (hc : CleanInvalidPost w maxBu extra extraVer st sgId bound e st' d) :
    PurLiveWf w st' maxBu v' := by
  have hpl_eq : ∀ ver blk, purLive st' v' ver blk = purLive st v' ver blk := fun ver blk => by
    unfold purLive; simp only [isChainLive_eq]; rw [hc.hvc, hc.hvd]
  intro id1 e1 s1 bu1 hsg1 hv1 hlive1
  obtain ⟨e0, hsg0, hv0, hver0, hp0⟩ := hc.hbwd id1 e1 s1 bu1 hsg1 hv1
  have hlive0 : purLive st v' e0.ver bu1 = true := by
    rw [hver0, ← hpl_eq]; exact hlive1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpl id1 e0 s1 bu1 hsg0 hv0 hlive0
  have hlw1 : (lookupSgWritten st' (e1.partner s1)).isSome := by
    rw [(sgStore_lookupSgWritten_some_iff hc.hinv (e1.partner s1) id1 s1 e1 bu1).mpr
      ⟨hsg1, hv1, rfl⟩]
    simp
  have hptrW : st'.mem (dynBlockLayout.ptrAddr (e1.partner s1)) = bu1 := by
    rw [(hc.hmem.hmem_some _ hlw1).2.1, ← hp0]; exact h3
  have hptrU : st'.mem (dynBlockLayout.ptrAddr bu1) = e1.partner s1 := by
    rw [hc.hmem.hmem_ge _ (by rw [ptrAddr_div]; exact h1), ← hp0]; exact h4
  refine ⟨by rw [hc.ht]; exact h1, h2, hptrW, hptrU,
    fun hb1 hb2 => by
      rw [hc.hbb] at hb1; rw [hc.hbe] at hb2
      rw [hc.hbb, hc.hbv01, hc.hbv10]; exact h5 hb1 hb2,
    fun id2 e2 s2 hsg2 hv2 hlive2 => ?_⟩
  obtain ⟨e0', hsg0', hv0', hver0', _⟩ := hc.hbwd id2 e2 s2 bu1 hsg2 hv2
  have hlive0' : purLive st v' e0'.ver bu1 = true := by
    rw [hver0', ← hpl_eq]; exact hlive2
  exact h6 id2 e0' s2 hsg0' hv0' hlive0'

end Papers.arxiv_1803_09675
