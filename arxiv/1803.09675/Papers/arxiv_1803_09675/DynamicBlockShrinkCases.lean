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

public import Papers.arxiv_1803_09675.DynamicBlockFullInit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Shrink Cases: Mode `full`, Mode `bitvec`, and Mode `chain` Cases 5A–5C

This module proves the representation-preservation and amortized-cost specifications of
`dynBlockShrink` for every non-staying shrink regime:

1. `shrink_full_spec`: Mode `full` (`fullInit = true`), cost `1`, `ΔΦ = 0`.
2. `shrink_bitvec_spec`: Mode `bitvec` (`fullInit = false, useChain = false`), either entering Mode
   `full` (`N_new ≤ threshold`) or truncating `[threshold, N_new)` (`threshold < N_new`).
3. `shrink_chain_case5A_spec`: Mode `chain`, `N_new ≤ threshold` → Mode `full`.
4. `shrink_chain_case5B_spec`: Mode `chain`, `newFree ≤ 32 * w` → Mode `bitvec`.
5. `shrink_chain_case5C_spec`: Mode `chain`, `32 * w < newFree < 8 * (G * w + w)` → Mode `full`
   (paid by `Δ(C + τ)` via `oldSubgroups_add_curFull_mul_w_le`).

## Main results

* `shrink_full_spec`, `shrink_bitvec_spec`, `shrink_chain_case5A_spec`, `shrink_chain_case5B_spec`,
  `shrink_chain_case5C_spec`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Mode `full` and Mode `bitvec` Shrink Specifications -/

/-- Helper constructing `DynBlockRep` for a Mode-`full` reset state (`fullInit = true`) once raw
memory matches `mb.val` on `< N_new * b`. -/
theorem dynBlockRep_of_fullReset {w : ℕ} {mb : DynBlockModel} {N_new : ℕ}
    {mem : ℕ → ℕ} {initv : ℕ}
    (hinit : initv = mb.initVal) (hinit_bd : initv < 2 ^ w)
    (hN_bd : N_new * dynBlockLayout.b < 2 ^ w) (hmem_bd : ∀ a, mem a < 2 ^ w)
    (hread : ∀ i < N_new * dynBlockLayout.b, mem i = mb.val i) :
    let st' : DynBlockState w :=
      { mem := mem, fullInit := true, numBlocks := N_new, threshold := N_new,
        initVal := initv, useChain := false, bvBase := N_new, bvEnd := N_new,
        bv01 := 0, bv10 := 0, verDict := VerDictState.empty 3 w, vCur := 0,
        sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
        curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
    DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 st' ∧ dynBlockPot w st' = 0 := by
  dsimp only
  have hrep : DynBlockRep w (dynBlockStep mb (.shrink N_new)).1
      { mem := mem, fullInit := true, numBlocks := N_new, threshold := N_new,
        initVal := initv, useChain := false, bvBase := N_new, bvEnd := N_new,
        bv01 := 0, bv10 := 0, verDict := VerDictState.empty 3 w, vCur := 0,
        sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
        curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 } :=
    { hN := rfl, hinit := hinit, hinit_bd := hinit_bd, ht_le := le_rfl,
      hN_bd := hN_bd, hmem_bd := hmem_bd,
      hread := fun i hi => by
        simp only [dynBlockRead_eq, ↓reduceIte]; exact hread i hi,
      hmode_full := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl,
        rfl, fun _ => rfl, fun _ => rfl⟩,
      hmode_bv := fun h => by simp at h,
      hbv_win := fun h => by simp at h,
      hbv01_birth := fun h => by simp at h,
      hbv10_wf := fun h => by simp at h,
      hchain_ver := fun h => by simp at h,
      hchain_inv := fun h => by simp at h,
      hchain_wf := fun h => by simp at h,
      hchain_drain := fun h => by simp at h }
  exact ⟨hrep, dynBlockPot_of_fullInit hrep rfl⟩

/-- Shrink specification in Mode `full` (`st.fullInit = true`). -/
theorem shrink_full_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w} {N_new : ℕ}
    (hrep : DynBlockRep w mb st) (hfull : st.fullInit = true) (hN_le : N_new ≤ mb.numBlocks) :
    let r := dynBlockShrink st N_new
    DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 r.1 ∧
    r.2 + dynBlockPot w r.1 ≤ 500 + dynBlockPot w st := by
  have hle_st : N_new ≤ st.numBlocks := by rw [hrep.hN]; exact hN_le
  have hN_bd : N_new * dynBlockLayout.b < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_st) hrep.hN_bd
  obtain ⟨_, huc, _, _, h01, h10, hvd, hvc, hsg, hnx, hfr, hlat, hcf, hvs, hcnt⟩ :=
    hrep.hmode_full hfull
  have hbody : dynBlockShrink st N_new =
      ({ st with numBlocks := N_new, threshold := N_new, bvBase := N_new, bvEnd := N_new }, 1) :=
    dynBlockShrink_of_fullInit hfull N_new
  rw [hbody]; dsimp only
  have hread' : ∀ i < N_new * dynBlockLayout.b, st.mem i = mb.val i := fun i hi => by
    have h0 := hrep.hread i (lt_of_lt_of_le hi (Nat.mul_le_mul_right _ hle_st))
    simp only [dynBlockRead_eq, hfull, ↓reduceIte] at h0; exact h0
  have hrep' : DynBlockRep w (dynBlockStep mb (.shrink N_new)).1
      { st with numBlocks := N_new, threshold := N_new, bvBase := N_new, bvEnd := N_new } :=
    { hN := rfl, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd, ht_le := le_rfl,
      hN_bd := hN_bd, hmem_bd := hrep.hmem_bd,
      hread := fun i hi => by
        simp only [dynBlockRead_eq]; simp only [hfull, ↓reduceIte]; exact hread' i hi,
      hmode_full := fun _ => ⟨rfl, huc, rfl, rfl, h01, h10, hvd, hvc, hsg, hnx, hfr, hlat, hcf,
        hvs, hcnt⟩,
      hmode_bv := fun h => by rw [hfull] at h; simp at h,
      hbv_win := fun h => by rw [hfull] at h; simp at h,
      hbv01_birth := fun h => by rw [hfull] at h; simp at h,
      hbv10_wf := fun h => by rw [hfull] at h; simp at h,
      hchain_ver := fun h => by rw [huc] at h; simp at h,
      hchain_inv := fun h => by rw [huc] at h; simp at h,
      hchain_wf := fun h => by rw [huc] at h; simp at h,
      hchain_drain := fun h => by rw [huc] at h; simp at h }
  rw [dynBlockPot_of_fullInit hrep' hfull, dynBlockPot_of_fullInit hrep hfull]
  exact ⟨hrep', by omega⟩

/-- Shrink specification in Mode `bitvec` (`st.fullInit = false`, `st.useChain = false`). -/
theorem shrink_bitvec_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w} {N_new : ℕ}
    (hrep : DynBlockRep w mb st) (hff : st.fullInit = false) (huf : st.useChain = false)
    (hN_le : N_new ≤ mb.numBlocks) :
    let r := dynBlockShrink st N_new
    DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 r.1 ∧
    r.2 + dynBlockPot w r.1 ≤ 500 + dynBlockPot w st := by
  have hle_st : N_new ≤ st.numBlocks := by rw [hrep.hN]; exact hN_le
  have hN_bd : N_new * dynBlockLayout.b < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_st) hrep.hN_bd
  obtain ⟨ht_lt, hbb, hbe, hwin_le, hvd, hvc, hsg, hnx, hfr, hlat, hcf, hvs, hcnt⟩ :=
    hrep.hmode_bv hff huf
  have hbv_win := hrep.hbv_win hff
  have hbv10_wf := hrep.hbv10_wf hff
  set lo := if N_new ≤ st.threshold then 0 else N_new - st.bvBase
  set hi := st.bvEnd - st.bvBase
  have hlo_ge : st.threshold - st.bvBase ≤ lo := by rw [hbb]; simp
  set p1 := cleanBv10Range st hi lo
  set st1 := p1.1
  set cBv := p1.2
  have hc := cleanBv10Range_spec hrep.hmem_bd hrep.hinit_bd (by omega) hbv10_wf hlo_ge le_rfl
  change CleanBv10Post w st lo hi st1 cBv at hc
  have hpot1 : dynBlockPot w st1 + 40 * cBv = dynBlockPot w st := hc.hpot rfl
  have hfull1 : st1.fullInit = false := hc.hfull.trans hff
  have huc1 : st1.useChain = false := hc.huc.trans huf
  have hread1 : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st1 i).1 = mb.val i := by
    intro i hi_lt
    have hB_ltN : i / dynBlockLayout.b < N_new :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
    have hB_lo : i / dynBlockLayout.b < st.bvBase + lo := by
      dsimp only [lo]; split_ifs <;> omega
    have hr := cleanBv10Range_read_lt hff (by omega) hbv10_wf
      (fun h => by rw [huf] at h; simp at h) hc hlo_ge le_rfl hB_lo
    exact hr.trans (hrep.hread i (lt_of_lt_of_le hi_lt (Nat.mul_le_mul_right _ hle_st)))
  have hbody : dynBlockShrink st N_new =
      if N_new ≤ st.threshold then
        ({ st1 with
            fullInit := true, numBlocks := N_new, threshold := N_new,
            bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0 }, cBv + 65)
      else
        let len := N_new - st.bvBase
        ({ st1 with
            numBlocks := N_new, bvEnd := N_new,
            bv01 := st1.bv01 % 2 ^ len, bv10 := st1.bv10 % 2 ^ len }, cBv + 65) := by
    rw [dynBlockShrink_of_bitvec hff huf]
  rw [hbody]; dsimp only
  by_cases hNt : N_new ≤ st.threshold
  · simp only [hNt, ↓reduceIte]
    have hlo0 : lo = 0 := by simp [lo, hNt]
    have h10_off : ∀ B_u, st1.threshold ≤ B_u → B_u < st1.bvEnd →
        st1.bv10.testBit (B_u - st1.bvBase) = false := fun Bu h1 h2 => by
      rw [hc.hbv10_bit]; rw [hc.ht] at h1; rw [hc.hbe] at h2; rw [hc.hbb]
      simp [hlo0, hi, show Bu - st.bvBase < st.bvEnd - st.bvBase by omega]
    have hmem_read : ∀ i < N_new * dynBlockLayout.b, st1.mem i = mb.val i := fun i hi_lt => by
      have hB_ltN : i / dynBlockLayout.b < N_new :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
      have hBt1 : i / dynBlockLayout.b < st1.threshold := by rw [hc.ht]; omega
      have h10f : isBv10Written st1 (i / dynBlockLayout.b) = false := by
        simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
        rintro ⟨_, h1, _, h2, h3, _⟩; rw [h10_off _ h1 h2] at h3; simp at h3
      have hlwf : lookupSgWritten st1 (i / dynBlockLayout.b) = none :=
        lookupSgWritten_of_useChain_false huc1 _
      have hr := hread1 i hi_lt
      rw [chainRead_lt_plain st1 hfull1 hBt1 h10f hlwf] at hr; exact hr
    have hrep' : DynBlockRep w (dynBlockStep mb (.shrink N_new)).1
        { st1 with
            fullInit := true, numBlocks := N_new, threshold := N_new,
            bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0 } :=
      { hN := rfl, hinit := hc.hinit.trans hrep.hinit,
        hinit_bd := by rw [hc.hinit]; exact hrep.hinit_bd, ht_le := le_rfl,
        hN_bd := hN_bd, hmem_bd := hc.hmem_bd,
        hread := fun i hi_lt => by
          simp only [dynBlockRead_eq]; simp only [↓reduceIte]; exact hmem_read i hi_lt,
        hmode_full := fun _ => ⟨rfl, huc1, rfl, rfl, rfl, rfl, hc.hvd.trans hvd, hc.hvc.trans hvc,
          fun id => by rw [hc.hsg]; exact hsg id, hc.hnext.trans hnx, hc.hfree.trans hfr,
          hc.hlat.trans hlat, hc.hcf.trans hcf, fun v => by rw [hc.hvs]; exact hvs v,
          fun v => by rw [hc.hcnt]; exact hcnt v⟩,
        hmode_bv := fun h => by simp at h,
        hbv_win := fun h => by simp at h,
        hbv01_birth := fun h => by simp at h,
        hbv10_wf := fun h => by simp at h,
        hchain_ver := fun h => by rw [huc1] at h; simp at h,
        hchain_inv := fun h => by rw [huc1] at h; simp at h,
        hchain_wf := fun h => by rw [huc1] at h; simp at h,
        hchain_drain := fun h => by rw [huc1] at h; simp at h }
    rw [dynBlockPot_of_fullInit hrep' rfl]
    exact ⟨hrep', by omega⟩
  · simp only [hNt, ↓reduceIte]
    have hlo_eq : lo = N_new - st.bvBase := by simp [lo, hNt]
    set len := N_new - st.bvBase
    set st' : DynBlockState w :=
      { st1 with
          numBlocks := N_new, bvEnd := N_new,
          bv01 := st1.bv01 % 2 ^ len, bv10 := st1.bv10 % 2 ^ len }
    have h10_hi : ∀ B_u, N_new ≤ B_u → B_u < st1.bvEnd →
        st1.bv10.testBit (B_u - st1.bvBase) = false := fun Bu h1 h2 => by
      rw [hc.hbv10_bit, hc.hbb, hlo_eq]; rw [hc.hbe] at h2
      have hge : len ≤ Bu - st.bvBase := by dsimp only [len]; omega
      have hlt : Bu - st.bvBase < hi := by dsimp only [hi]; omega
      simp only [hge, hlt, and_self, ↓reduceIte]
    have h10_eq : ∀ B_w, isBv10Written st' B_w = isBv10Written st1 B_w := fun B_w => by
      simp only [isBv10Written_eq]; dsimp only [st']; rw [decide_eq_decide]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        rw [bv_trunc_testBit] at h5
        by_cases hk : st1.mem (dynBlockLayout.ptrAddr B_w) - st1.bvBase < len
        · simp only [hk, ↓reduceIte] at h5
          exact ⟨h1, h2, h3, by rw [hc.hbe, hbe]; omega, h5, h6⟩
        · simp [hk] at h5
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hltN : st1.mem (dynBlockLayout.ptrAddr B_w) < N_new := by
          by_contra hge
          rw [h10_hi _ (by omega) h4] at h5; simp at h5
        refine ⟨h1, h2, h3, hltN, ?_, h6⟩
        rw [bv_trunc_testBit]
        have hk : st1.mem (dynBlockLayout.ptrAddr B_w) - st1.bvBase < len := by rw [hc.hbb]; omega
        simp [hk, h5]
    have hread' : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st' i).1 = mb.val i := by
      intro i hi_lt
      rw [← hread1 i hi_lt]
      have hB_ltN : i / dynBlockLayout.b < N_new :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
      by_cases hBt : i / dynBlockLayout.b < st1.threshold
      · have hlw' : lookupSgWritten st' (i / dynBlockLayout.b) = none :=
          lookupSgWritten_of_useChain_false huc1 _
        have hlw1 : lookupSgWritten st1 (i / dynBlockLayout.b) = none :=
          lookupSgWritten_of_useChain_false huc1 _
        cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
        | true =>
          rw [chainRead_lt_bv10 st' hfull1 hBt ((h10_eq _).trans h10),
            chainRead_lt_bv10 st1 hfull1 hBt h10]
        | false =>
          rw [chainRead_lt_plain st' hfull1 hBt ((h10_eq _).trans h10) hlw',
            chainRead_lt_plain st1 hfull1 hBt h10 hlw1]
      · have hge : st1.threshold ≤ i / dynBlockLayout.b := by omega
        have hk : i / dynBlockLayout.b - st1.bvBase < len := by rw [hc.hbb]; omega
        have h01_eq : st'.bv01.testBit (i / dynBlockLayout.b - st'.bvBase) =
            st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) := by
          dsimp only [st']; rw [bv_trunc_testBit]; simp [hk]
        have h10_b : st'.bv10.testBit (i / dynBlockLayout.b - st'.bvBase) =
            st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) := by
          dsimp only [st']; rw [bv_trunc_testBit]; simp [hk]
        have hlt_e1 : i / dynBlockLayout.b < st1.bvEnd := by rw [hc.hbe, hbe]; omega
        have hge_b1 : st1.bvBase ≤ i / dynBlockLayout.b := by
          rw [hc.hbb, hbb]; rw [hc.ht] at hge; omega
        by_cases h01 : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
        · rw [chainRead_ge_bv01 st' hfull1 hge hge_b1 hB_ltN (h01_eq.trans h01),
            chainRead_ge_bv01 st1 hfull1 hge hge_b1 hlt_e1 h01]
        · have h01f : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false :=
            Bool.eq_false_iff.mpr h01
          by_cases h10 : st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
          · rw [chainRead_ge_bv10 st' hfull1 hge hge_b1 hB_ltN (h01_eq.trans h01f)
                (h10_b.trans h10),
              chainRead_ge_bv10 st1 hfull1 hge hge_b1 hlt_e1 h01f h10]
          · have hlu' : lookupSgUnwritten st' (i / dynBlockLayout.b) = none :=
              lookupSgUnwritten_of_useChain_false (by dsimp only [st']; exact huc1) _
            have hlu1 : lookupSgUnwritten st1 (i / dynBlockLayout.b) = none :=
              lookupSgUnwritten_of_useChain_false huc1 _
            rw [chainRead_ge_00 st' hfull1 hge (by rintro ⟨_, _, h⟩; rw [h01_eq] at h; exact h01 h)
                (by rintro ⟨_, _, h⟩; rw [h10_b] at h; exact h10 h) hlu',
              chainRead_ge_00 st1 hfull1 hge (by rintro ⟨_, _, h⟩; exact h01 h)
                (by rintro ⟨_, _, h⟩; exact h10 h) hlu1]
    have hrep' : DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 st' :=
      { hN := rfl, hinit := hc.hinit.trans hrep.hinit,
        hinit_bd := by rw [hc.hinit]; exact hrep.hinit_bd,
        ht_le := by dsimp only [st']; rw [hc.ht]; omega,
        hN_bd := hN_bd, hmem_bd := hc.hmem_bd, hread := hread',
        hmode_full := fun h => by rw [hfull1] at h; simp at h,
        hmode_bv := fun _ _ =>
          ⟨by dsimp only [st']; rw [hc.ht]; omega,
            by dsimp only [st']; rw [hc.hbb, hc.ht, hbb], rfl,
            by dsimp only [st']; rw [hc.ht]; omega,
            hc.hvd.trans hvd, hc.hvc.trans hvc, fun id => by rw [hc.hsg]; exact hsg id,
            hc.hnext.trans hnx, hc.hfree.trans hfr, hc.hlat.trans hlat, hc.hcf.trans hcf,
            fun v => by rw [hc.hvs]; exact hvs v, fun v => by rw [hc.hcnt]; exact hcnt v⟩,
        hbv_win := fun _ =>
          ⟨by dsimp only [st']; rw [hc.hbb, hc.ht, hbb],
            by dsimp only [st']; rw [hc.hbb, hbb]; omega, le_rfl,
            by dsimp only [st']; rw [hc.hbb, hbb]; omega,
            fun k hk => by
              dsimp only [st'] at hk ⊢; rw [hc.hbb] at hk
              rw [bv_trunc_testBit, bv_trunc_testBit]
              simp [show ¬(k < len) by omega]⟩,
        hbv01_birth := fun _ => by
          obtain ⟨birth, hb1, hb2⟩ := hrep.hbv01_birth hff
          refine ⟨birth, fun B h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 hne => ?_⟩
          · dsimp only [st'] at h1 h2 h3
            rw [hc.ht] at h1; rw [hc.hbb, hc.hbv01, bv_trunc_testBit] at h3
            have hk : B - st.bvBase < len := by omega
            simp only [hk, ↓reduceIte] at h3
            have h0 := hb1 B h1 (by omega) h3
            exact ⟨by dsimp only [st']; rw [hc.ht]; exact h0.1, h0.2⟩
          · dsimp only [st'] at h1 h2 h3 h4 h5 h6
            rw [hc.ht] at h1 h4
            rw [hc.hbb, hc.hbv01, bv_trunc_testBit] at h3 h6
            simp only [show B1 - st.bvBase < len by omega,
              show B2 - st.bvBase < len by omega, ↓reduceIte] at h3 h6
            exact hb2 B1 B2 h1 (by omega) h3 h4 (by omega) h6 hne,
        hbv10_wf := fun _ =>
          ⟨fun Bu h1 h2 h3 => by
            dsimp only [st'] at h1 h2 h3 ⊢
            have hk : Bu - st1.bvBase < len := by rw [hc.hbb]; rw [hc.ht] at h1; omega
            rw [bv_trunc_testBit] at h3; simp only [hk, ↓reduceIte] at h3
            obtain ⟨h01, hlt, hback⟩ := hc.hbv10_wf'.1 Bu h1 (by rw [hc.hbe, hbe]; omega) h3
            exact ⟨by rw [bv_trunc_testBit]; simp [hk, h01], hlt, hback⟩,
          fun B1 B2 h1 h2 h3 h4 h5 h6 heq => by
            dsimp only [st'] at h1 h2 h3 h4 h5 h6 heq
            have hk1 : B1 - st1.bvBase < len := by rw [hc.hbb]; rw [hc.ht] at h1; omega
            have hk2 : B2 - st1.bvBase < len := by rw [hc.hbb]; rw [hc.ht] at h4; omega
            rw [bv_trunc_testBit] at h3 h6; simp only [hk1, hk2, ↓reduceIte] at h3 h6
            exact hc.hbv10_wf'.2 B1 B2 h1 (by rw [hc.hbe, hbe]; omega) h3 h4
              (by rw [hc.hbe, hbe]; omega) h6 heq⟩,
        hchain_ver := fun h => by rw [huc1] at h; simp at h,
        hchain_inv := fun h => by rw [huc1] at h; simp at h,
        hchain_wf := fun h => by rw [huc1] at h; simp at h,
        hchain_drain := fun h => by rw [huc1] at h; simp at h }
    have hpot_le : dynBlockPot w st' ≤ dynBlockPot w st1 := by
      have hcnt_le : activeBv10Count st' ≤ activeBv10Count st1 := by
        simp only [activeBv10Count_eq]; dsimp only [st']
        have hbb1 : st1.bvBase = st1.threshold := by rw [hc.hbb, hc.ht, hbb]
        rw [hbb1, Nat.sub_self, Nat.shiftRight_zero, Nat.shiftRight_zero,
          bvPopcount_mod_pow (by dsimp only [len]; rw [hc.ht, hbb])]
        exact bvPopcount_mono (by rw [hc.hbe, hbe, hc.ht]; omega)
      rw [dynBlockPot_of_not_useChain hrep' huc1]
      simp only [dynBlockPot_eq]; omega
    exact ⟨hrep', by omega⟩

/-! ## Section 2: Mode `chain` Case 5A (`N_new ≤ threshold` → Mode `full`) -/

private theorem shrink_chain_setup {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {N_new : ℕ} (hrep : DynBlockRep w mb st) (huc : st.useChain = true)
    (hN_le : N_new ≤ mb.numBlocks) :
    ChainCoreRep w mb st ∧ SgStoreInv w st st.numBlocks none 0 ∧
    N_new ≤ st.numBlocks ∧ N_new * dynBlockLayout.b < 2 ^ w := by
  have hcore := chainCoreRep_of_rep hrep huc
  have hle_st : N_new ≤ st.numBlocks := by rw [hrep.hN]; exact hN_le
  exact ⟨hcore, sgStoreInv_of_chainCoreRep hcore, hle_st,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_st) hrep.hN_bd⟩

/-- Shrink Case 5A (`st.useChain = true`, `N_new ≤ st.threshold`): cleans active `bv10` blocks,
unchains all `S`-chains via `drainAllSg N_new false`, and enters Mode `full`. -/
theorem shrink_chain_case5A_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w} {N_new : ℕ}
    (hrep : DynBlockRep w mb st) (huc : st.useChain = true)
    (hN_le : N_new ≤ mb.numBlocks) (hNt : N_new ≤ st.threshold) :
    let r := dynBlockShrink st N_new
    DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 r.1 ∧
    r.2 + dynBlockPot w r.1 ≤ 500 + dynBlockPot w st := by
  obtain ⟨hcore, hinv, hle_st, hN_bd⟩ := shrink_chain_setup hrep huc hN_le
  set p1 := cleanBv10Range st (st.bvEnd - st.bvBase) (st.threshold - st.bvBase)
  set st1 := p1.1
  set cBv := p1.2
  have hc := cleanBv10Range_spec hrep.hmem_bd hrep.hinit_bd hcore.hbv_win.1 hcore.hbv10_wf
    le_rfl le_rfl
  change CleanBv10Post w st (st.threshold - st.bvBase) (st.bvEnd - st.bvBase) st1 cBv at hc
  have hinv1 := cleanBv10Range_sgStoreInv hinv hc le_rfl le_rfl
  have hinv1' : SgStoreInv w st1 st1.numBlocks none 0 := by rw [hc.hN]; exact hinv1
  have hpot1 : dynBlockPot w st1 + 40 * cBv = dynBlockPot w st := hc.hpot rfl
  have hbv10_off : ∀ B_u, st1.threshold ≤ B_u → B_u < st1.bvEnd →
      st1.bv10.testBit (B_u - st1.bvBase) = false := fun Bu h1 h2 => by
    rw [hc.hbv10_bit]; rw [hc.ht] at h1; rw [hc.hbe] at h2; rw [hc.hbb]
    have hbb := hcore.hbv_win.1
    simp [show st.threshold - st.bvBase ≤ Bu - st.bvBase by omega,
      show Bu - st.bvBase < st.bvEnd - st.bvBase by omega]
  have hread1 : UnchainReadInv w mb N_new st1 := by
    intro i hi
    have hB_ltN : i / dynBlockLayout.b < N_new :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    have hBt : i / dynBlockLayout.b < st1.threshold := by rw [hc.ht]; omega
    dsimp only; simp only [hBt, ↓reduceIte]
    have hr := (cleanBv10Range_read_lt hcore.hfull hcore.hbv_win.1 hcore.hbv10_wf
      (fun _ sgId e s Bu hsg hv => ⟨(hcore.hchain_wf sgId e s Bu hsg hv).1,
        (hcore.hchain_wf sgId e s Bu hsg hv).2.2.2.1⟩)
      hc le_rfl le_rfl (by have := hcore.hbv_win.1; omega)).trans
      (hrep.hread i (lt_of_lt_of_le hi (Nat.mul_le_mul_right _ hle_st)))
    have h10f : isBv10Written st1 (i / dynBlockLayout.b) = false := by
      simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
      rintro ⟨_, h1, _, h2, h3, _⟩; rw [hbv10_off _ h1 h2] at h3; simp at h3
    cases hlw : lookupSgWritten st1 (i / dynBlockLayout.b) with
    | some val =>
      rcases val with ⟨id', s', e', bu'⟩
      simp only [Option.isSome_some, ↓reduceIte]
      rw [chainRead_lt_sg st1 (hc.hfull.trans hcore.hfull) hBt h10f hlw] at hr
      exact hr.symm
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [chainRead_lt_plain st1 (hc.hfull.trans hcore.hfull) hBt h10f hlw] at hr
      exact hr
  obtain ⟨hmem2_bd, hinit2, hcSg, hread2⟩ :=
    drainAllSg_unchain_spec hinv1' (by rw [hc.hinit]; exact hrep.hinit_bd) hbv10_off
      (by rw [hc.hN]; exact hle_st) le_rfl hread1
  have hbody : dynBlockShrink st N_new =
      let st2 := (drainAllSg N_new false (sgTotalChains st1) st1).1
      let cSg := (drainAllSg N_new false (sgTotalChains st1) st1).2
      ({ st2 with
          fullInit := true, useChain := false, numBlocks := N_new, threshold := N_new,
          bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0,
          verDict := VerDictState.empty 3 w, vCur := 0,
          sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
          curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, cBv + cSg + 65) := by
    rw [dynBlockShrink_of_chain hcore.hfull huc]
    simp only [hNt, ↓reduceIte]; rfl
  rw [hbody]; dsimp only
  obtain ⟨hrep', hpot'⟩ := dynBlockRep_of_fullReset (hinit2.trans (hc.hinit.trans hrep.hinit))
    (by rw [hinit2, hc.hinit]; exact hrep.hinit_bd) hN_bd hmem2_bd hread2
  refine ⟨hrep', ?_⟩
  rw [hpot', hcSg]
  have hsg_le : sgTotalChains st1 ≤ dynBlockPot w st1 := by simp only [dynBlockPot_eq]; omega
  omega

/-! ## Section 3: Mode `chain` Case 5B (`newFree ≤ 32 * w` → Mode `bitvec`) -/

/-- Shrink Case 5B (`st.useChain = true`, `st.threshold < N_new`, `newFree ≤ 32 * w`):
cleans `bv10` above `N_new`, aligns the bitvector window to `[threshold, N_new)`, drains all
`S`-chains into `bv10` via `drainAllSg N_new true`, and enters Mode `bitvec`. -/
theorem shrink_chain_case5B_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w} {N_new : ℕ}
    (hrep : DynBlockRep w mb st) (huc : st.useChain = true)
    (hN_le : N_new ≤ mb.numBlocks) (hNt : ¬(N_new ≤ st.threshold))
    (hfree_le : (N_new - st.threshold) -
      bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold) ≤
      32 * w) :
    let r := dynBlockShrink st N_new
    DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 r.1 ∧
    r.2 + dynBlockPot w r.1 ≤ 500 + dynBlockPot w st := by
  obtain ⟨hcore, hinv, hle_st, hN_bd⟩ := shrink_chain_setup hrep huc hN_le
  set bvEndNew := min st.bvEnd N_new
  have hwin_new : N_new - st.threshold ≤ 64 * w := by
    have h01_le := activeBv01Count_le hrep
    have hsurv_le : bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (bvEndNew - st.threshold) ≤
        activeBv01Count st :=
      bvPopcount_mono (by omega)
    omega
  set p1 : DynBlockState w × ℕ :=
    if N_new < st.bvEnd then cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
    else (st, 0)
  set st1 := p1.1
  set cBv := p1.2
  have hp1 :
      SgStoreInv w st1 st.numBlocks none 0 ∧
      st1.numBlocks = st.numBlocks ∧ st1.threshold = st.threshold ∧ st1.initVal = st.initVal ∧
      st1.bvBase = st.bvBase ∧ st1.bvEnd = st.bvEnd ∧ st1.bv01 = st.bv01 ∧
      (∀ B_u, N_new ≤ B_u → B_u < st1.bvEnd → st1.bv10.testBit (B_u - st1.bvBase) = false) ∧
      ((∀ B_u, st1.threshold ≤ B_u → B_u < st1.bvEnd → st1.bv10.testBit (B_u - st1.bvBase) = true →
          st1.bv01.testBit (B_u - st1.bvBase) = false ∧
          let B_w := st1.mem (dynBlockLayout.ptrAddr B_u)
          B_w < st1.threshold ∧ st1.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
        (∀ B₁ B₂, st1.threshold ≤ B₁ → B₁ < st1.bvEnd → st1.bv10.testBit (B₁ - st1.bvBase) = true →
          st1.threshold ≤ B₂ → B₂ < st1.bvEnd → st1.bv10.testBit (B₂ - st1.bvBase) = true →
          st1.mem (dynBlockLayout.ptrAddr B₁) = st1.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)) ∧
      (∀ i < N_new * dynBlockLayout.b, (dynBlockRead st1 i).1 = mb.val i) ∧
      dynBlockPot w st1 + 40 * cBv = dynBlockPot w st := by
    by_cases hlt_be : N_new < st.bvEnd
    · have hp1_eq : p1 = cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase) := by
        simp [p1, hlt_be]
      have hlo_ge : st.threshold - st.bvBase ≤ N_new - st.bvBase := by
        have := hcore.hbv_win.1; omega
      have hc := cleanBv10Range_spec hrep.hmem_bd hrep.hinit_bd hcore.hbv_win.1 hcore.hbv10_wf
        hlo_ge le_rfl
      rw [← hp1_eq] at hc
      refine ⟨cleanBv10Range_sgStoreInv hinv hc hlo_ge le_rfl,
        hc.hN, hc.ht, hc.hinit, hc.hbb, hc.hbe, hc.hbv01,
        fun Bu h1 h2 => by
          rw [hc.hbv10_bit]; rw [hc.hbe] at h2; rw [hc.hbb]
          have := hcore.hbv_win.1
          simp [show N_new - st.bvBase ≤ Bu - st.bvBase by omega,
            show Bu - st.bvBase < st.bvEnd - st.bvBase by omega],
        hc.hbv10_wf',
        fun i hi_lt => by
          have hB_ltN : i / dynBlockLayout.b < N_new :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
          have hr := cleanBv10Range_read_lt (i := i) hcore.hfull hcore.hbv_win.1 hcore.hbv10_wf
            (fun _ sgId e s Bu hsg hv => ⟨(hcore.hchain_wf sgId e s Bu hsg hv).1,
              (hcore.hchain_wf sgId e s Bu hsg hv).2.2.2.1⟩)
            hc hlo_ge le_rfl (by have := hcore.hbv_win.1; omega)
          exact hr.trans (hrep.hread i (lt_of_lt_of_le hi_lt (Nat.mul_le_mul_right _ hle_st))),
        hc.hpot rfl⟩
    · have hp1_eq : p1 = (st, 0) := by simp [p1, hlt_be]
      have hst1 : st1 = st := congrArg Prod.fst hp1_eq
      have hcBv : cBv = 0 := congrArg Prod.snd hp1_eq
      rw [hst1, hcBv]
      exact ⟨hinv, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h1 h2 => by omega, hcore.hbv10_wf,
        fun i hi_lt => hrep.hread i (lt_of_lt_of_le hi_lt (Nat.mul_le_mul_right _ hle_st)),
        by omega⟩
  obtain ⟨hinv1, hN1, ht1, hi1, hbb1, hbe1, h01_1, h10_hi1, hwf10_1, hread1, hpot1⟩ := hp1
  set st1_cut : DynBlockState w := { st1 with numBlocks := N_new, bvEnd := bvEndNew }
  have h10_cut : ∀ B_w, isBv10Written st1_cut B_w = isBv10Written st1 B_w := fun B_w => by
    simp only [isBv10Written_eq]; dsimp only [st1_cut]; rw [decide_eq_decide]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, by rw [hbe1]; omega, h5, h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have hltN : st1.mem (dynBlockLayout.ptrAddr B_w) < N_new := by
        by_contra hge; rw [h10_hi1 _ (by omega) h4] at h5; simp at h5
      exact ⟨h1, h2, h3, by rw [hbe1] at h4; omega, h5, h6⟩
  have hread_cut : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st1_cut i).1 = mb.val i := by
    intro i hi_lt
    rw [← hread1 i hi_lt]
    have hB_ltN : i / dynBlockLayout.b < N_new :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
    have hlw_c : lookupSgWritten st1_cut (i / dynBlockLayout.b) =
        lookupSgWritten st1 (i / dynBlockLayout.b) := rfl
    have hlu_c : lookupSgUnwritten st1_cut (i / dynBlockLayout.b) =
        lookupSgUnwritten st1 (i / dynBlockLayout.b) := by
      simp only [lookupSgUnwritten_eq]; dsimp only [st1_cut]
      have hlt1 : i / dynBlockLayout.b < st1.numBlocks := by rw [hN1]; omega
      simp only [hB_ltN, hlt1, and_true]; rfl
    by_cases hBt : i / dynBlockLayout.b < st1.threshold
    · cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
      | true =>
        rw [chainRead_lt_bv10 st1_cut hinv1.hfull hBt ((h10_cut _).trans h10),
          chainRead_lt_bv10 st1 hinv1.hfull hBt h10]
      | false =>
        cases hlw : lookupSgWritten st1 (i / dynBlockLayout.b) with
        | some _ =>
          rw [chainRead_lt_sg st1_cut hinv1.hfull hBt ((h10_cut _).trans h10) (hlw_c.trans hlw),
            chainRead_lt_sg st1 hinv1.hfull hBt h10 hlw]
        | none =>
          rw [chainRead_lt_plain st1_cut hinv1.hfull hBt ((h10_cut _).trans h10) (hlw_c.trans hlw),
            chainRead_lt_plain st1 hinv1.hfull hBt h10 hlw]
    · have hge : st1.threshold ≤ i / dynBlockLayout.b := by omega
      have hiff_end : i / dynBlockLayout.b < bvEndNew ↔ i / dynBlockLayout.b < st1.bvEnd := by
        rw [hbe1]; omega
      by_cases h01 : st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
          st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
      · rw [chainRead_ge_bv01 st1_cut hinv1.hfull hge h01.1 (hiff_end.mpr h01.2.1) h01.2.2,
          chainRead_ge_bv01 st1 hinv1.hfull hge h01.1 h01.2.1 h01.2.2]
      · have h01_c : ¬(st1_cut.bvBase ≤ i / dynBlockLayout.b ∧
            i / dynBlockLayout.b < st1_cut.bvEnd ∧
            st1_cut.bv01.testBit (i / dynBlockLayout.b - st1_cut.bvBase) = true) := by
          rintro ⟨h1, h2, h3⟩; exact h01 ⟨h1, hiff_end.mp h2, h3⟩
        by_cases h10 : st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
            st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
        · have h01f : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
            cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
            | false => rfl
            | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
          rw [chainRead_ge_bv10 st1_cut hinv1.hfull hge h10.1 (hiff_end.mpr h10.2.1) h01f h10.2.2,
            chainRead_ge_bv10 st1 hinv1.hfull hge h10.1 h10.2.1 h01f h10.2.2]
        · have h10_c : ¬(st1_cut.bvBase ≤ i / dynBlockLayout.b ∧
              i / dynBlockLayout.b < st1_cut.bvEnd ∧
              st1_cut.bv10.testBit (i / dynBlockLayout.b - st1_cut.bvBase) = true) := by
            rintro ⟨h1, h2, h3⟩; exact h10 ⟨h1, hiff_end.mp h2, h3⟩
          cases hlu : lookupSgUnwritten st1 (i / dynBlockLayout.b) with
          | none =>
            rw [chainRead_ge_00 st1_cut hinv1.hfull hge h01_c h10_c (hlu_c.trans hlu),
              chainRead_ge_00 st1 hinv1.hfull hge h01 h10 hlu]
          | some _ =>
            rw [chainRead_ge_sg st1_cut hinv1.hfull hge h01_c h10_c (hlu_c.trans hlu),
              chainRead_ge_sg st1 hinv1.hfull hge h01 h10 hlu]
  have hpot_cut : dynBlockPot w st1_cut = dynBlockPot w st1 := by
    have h10_cnt : activeBv10Count st1_cut = activeBv10Count st1 := by
      simp only [activeBv10Count_eq]; dsimp only [st1_cut]
      have hle_e : bvEndNew - st1.threshold ≤ st1.bvEnd - st1.threshold := by rw [hbe1]; omega
      have hsplit : st1.bvEnd - st1.threshold =
          (bvEndNew - st1.threshold) +
            ((st1.bvEnd - st1.threshold) - (bvEndNew - st1.threshold)) := by
        omega
      rw [hsplit, bvPopcount_add]
      have hzero : bvPopcount ((st1.bv10 >>> (st1.threshold - st1.bvBase)) >>>
          (bvEndNew - st1.threshold))
          ((st1.bvEnd - st1.threshold) - (bvEndNew - st1.threshold)) = 0 := by
        rw [← bvPopcount_zero]
        refine bvPopcount_congr fun k hk => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, Nat.zero_testBit]
        have hBu_ge : N_new ≤ st1.threshold + (k + (bvEndNew - st1.threshold)) := by
          rw [ht1, hbe1] at hk; rw [ht1]; omega
        have hBu_lt : st1.threshold + (k + (bvEndNew - st1.threshold)) < st1.bvEnd := by
          rw [ht1, hbe1] at hk ⊢; omega
        have hsub : st1.threshold + (k + (bvEndNew - st1.threshold)) - st1.bvBase =
            k + (bvEndNew - st1.threshold) + (st1.threshold - st1.bvBase) := by
          have := hinv1.hbv_base; omega
        rw [← hsub]; exact h10_hi1 _ hBu_ge hBu_lt
      rw [hzero, Nat.add_zero]
    simp only [dynBlockPot_eq]; rw [h10_cnt]; rfl
  set st2 := alignBvToWindow st1_cut
  have hst2_f :
      st2.mem = st1.mem ∧ st2.fullInit = false ∧ st2.useChain = true ∧
      st2.numBlocks = N_new ∧ st2.threshold = st.threshold ∧ st2.initVal = st.initVal ∧
      st2.bvBase = st.threshold ∧ st2.bvEnd = N_new ∧
      st2.verDict = st1.verDict ∧ st2.vCur = st1.vCur ∧ st2.sgMap = st1.sgMap ∧
      st2.nextSgId = st1.nextSgId ∧ st2.freeSgIds = st1.freeSgIds ∧
      st2.latestSg = st1.latestSg ∧ st2.curFull = st1.curFull ∧
      st2.verSgs = st1.verSgs ∧ st2.verChainCnt = st1.verChainCnt := by
    dsimp only [st2]; simp only [alignBvToWindow_eq]; split_ifs
    · exact ⟨rfl, hinv1.hfull, hinv1.huc, rfl, ht1, hi1, ht1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
    · exact ⟨rfl, hinv1.hfull, hinv1.huc, rfl, ht1, hi1, ht1, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
  have hbt_cut : st1_cut.bvBase ≤ st1_cut.threshold := hinv1.hbv_base
  have hbe_cut : st1_cut.bvEnd ≤ st1_cut.numBlocks := by dsimp only [st1_cut]; omega
  have hinv2 : SgStoreInv w st2 st.numBlocks none 0 :=
    { huc := hst2_f.2.2.1, hfull := hst2_f.2.1,
      ht_le := by rw [hst2_f.2.2.2.2.1]; exact hrep.ht_le,
      hw13 := hinv1.hw13, hmax_bd := hinv1.hmax_bd,
      hmem_bd := by rw [hst2_f.1]; exact hinv1.hmem_bd,
      hbv_base := by rw [hst2_f.2.2.2.2.2.2.1, hst2_f.2.2.2.2.1],
      hbv_end := by rw [hst2_f.2.2.2.2.2.2.2.1, hst2_f.2.2.2.1],
      hvd := by rw [hst2_f.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.1]; exact hinv1.hvd,
      hnd_all := by
        simp only [allActiveSgIds_eq]
        rw [hst2_f.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hinv1.hnd_all,
      hdom := fun id => by
        simp only [allActiveSgIds_eq]
        rw [hst2_f.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.1]
        exact hinv1.hdom id,
      hfree_nd := by rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hinv1.hfree_nd,
      hfree_disj := fun id hid => by
        simp only [allActiveSgIds_eq]
        rw [hst2_f.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.1] at hid
        exact hinv1.hfree_disj id hid,
      hact_lt := fun id hid => by
        simp only [allActiveSgIds_eq] at hid
        rw [hst2_f.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hid
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact hinv1.hact_lt id hid,
      hnext_eq := by
        simp only [sgTotalCount_eq]
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hinv1.hnext_eq,
      hnext_bd := by rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact hinv1.hnext_bd,
      hver_hi := fun v hv => by
        rw [hst2_f.2.2.2.2.2.2.2.2.2.1] at hv
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hinv1.hver_hi v hv,
      hcnt_hi := fun v hv => by
        rw [hst2_f.2.2.2.2.2.2.2.2.2.1] at hv
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hinv1.hcnt_hi v hv,
      hver_sgs := fun v hv => by
        rw [hst2_f.2.2.2.2.2.2.2.2.2.1] at hv
        simp only [extraSgChains_eq]
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hst2_f.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hinv1.hver_sgs v hv,
      hcur_cnt := by
        simp only [curChains_eq]
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hst2_f.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hinv1.hcur_cnt,
      hcur_full := fun id hid => by
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hid
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.1]; exact hinv1.hcur_full id hid,
      hlatest := fun lid hl => by
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hl
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.2.1]; exact hinv1.hlatest lid hl,
      hextra := fun _ h => by simp at h,
      hwf := fun sgId e s Bu hsg hv => by
        rw [hst2_f.2.2.2.2.2.2.2.2.2.2.1] at hsg
        have hw := hinv1.hwf sgId e s Bu hsg hv
        refine ⟨by rw [hst2_f.2.2.2.2.1, ← ht1]; exact hw.1,
          by rw [hst2_f.1]; exact hw.2.1, by rw [hst2_f.1]; exact hw.2.2.1,
          fun Bu' h1 h2 h3 => ?_,
          fun id' e' s' Bu' hsg' hv' hp' => by
            rw [hst2_f.2.2.2.2.2.2.2.2.2.2.1] at hsg'
            exact hw.2.2.2.2.1 id' e' s' Bu' hsg' hv' hp',
          fun hlv => ?_⟩
        · have hge1 : st1_cut.threshold ≤ Bu' := by
            dsimp only [st1_cut]; rw [ht1, ← hst2_f.2.2.2.2.1]; exact h1
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv10 st1_cut hbt_cut hbe_cut Bu' hge1).mp
            ⟨h2, h3⟩
          rw [hst2_f.1]
          exact hw.2.2.2.1 Bu' hge1 (by dsimp only [st1_cut] at h2'; rw [hbe1]; omega) h3'
        · have hlv1 : isChainLive st1 e.ver Bu = true := by
            simp only [isChainLive_eq] at hlv ⊢
            rw [hst2_f.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.1] at hlv; exact hlv
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hlv1
          refine ⟨by rw [hst2_f.2.2.2.2.1, ← ht1]; exact h1, h2,
            by rw [hst2_f.1]; exact h3, by rw [hst2_f.1]; exact h4, fun hb1 hb2 => ?_,
            fun id' e' s' hsg' hv' hlv' => ?_⟩
          · have hge1 : st1_cut.threshold ≤ Bu := h1
            constructor
            · cases hb : st2.bv01.testBit (Bu - st2.bvBase) with
              | false => rfl
              | true =>
                obtain ⟨hlt', htb'⟩ :=
                  (alignBvToWindow_active_bv01 st1_cut hbt_cut hbe_cut Bu hge1).mp ⟨hb2, hb⟩
                have hnb := h5 (by have := hinv1.hbv_base; omega)
                  (by dsimp only [st1_cut] at hlt'; rw [hbe1]; omega)
                rw [hnb.1] at htb'; simp at htb'
            · cases hb : st2.bv10.testBit (Bu - st2.bvBase) with
              | false => rfl
              | true =>
                obtain ⟨hlt', htb'⟩ :=
                  (alignBvToWindow_active_bv10 st1_cut hbt_cut hbe_cut Bu hge1).mp ⟨hb2, hb⟩
                have hnb := h5 (by have := hinv1.hbv_base; omega)
                  (by dsimp only [st1_cut] at hlt'; rw [hbe1]; omega)
                rw [hnb.2] at htb'; simp at htb'
          · rw [hst2_f.2.2.2.2.2.2.2.2.2.2.1] at hsg'
            have hlv1' : isChainLive st1 e'.ver Bu = true := by
              simp only [isChainLive_eq] at hlv' ⊢
              rw [hst2_f.2.2.2.2.2.2.2.2.2.1, hst2_f.2.2.2.2.2.2.2.2.1] at hlv'; exact hlv'
            exact h6 id' e' s' hsg' hv' hlv1' }
  have hbvz2 : ∀ k, N_new - st2.threshold ≤ k →
      st2.bv01.testBit k = false ∧ st2.bv10.testBit k = false := fun k hk => by
    rw [hst2_f.2.2.2.2.1] at hk
    constructor
    · rw [alignBvToWindow_bv01_testBit st1_cut k]
      dsimp only [st1_cut]; rw [ht1]; simp [show ¬(k < bvEndNew - st.threshold) by omega]
    · rw [alignBvToWindow_bv10_testBit st1_cut k]
      dsimp only [st1_cut]; rw [ht1]; simp [show ¬(k < bvEndNew - st.threshold) by omega]
  have hwf10_2 :
      (∀ B_u, st2.threshold ≤ B_u → B_u < N_new → st2.bv10.testBit (B_u - st2.threshold) = true →
        st2.bv01.testBit (B_u - st2.threshold) = false ∧
        let B_w := st2.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < N_new → st2.bv10.testBit (B₁ - st2.threshold) = true →
        st2.threshold ≤ B₂ → B₂ < N_new → st2.bv10.testBit (B₂ - st2.threshold) = true →
        st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
    have hbase2 : st2.bvBase = st2.threshold := by rw [hst2_f.2.2.2.2.2.2.1, hst2_f.2.2.2.2.1]
    refine ⟨fun Bu h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
    · have hge1 : st1_cut.threshold ≤ Bu := by
        dsimp only [st1_cut]; rw [ht1, ← hst2_f.2.2.2.2.1]; exact h1
      obtain ⟨hlt1, htb1⟩ := (alignBvToWindow_active_bv10 st1_cut hbt_cut hbe_cut Bu hge1).mp
        ⟨by rw [hst2_f.2.2.2.2.2.2.2.1]; exact h2, by rw [hbase2]; exact h3⟩
      obtain ⟨h01f, hltW, hback⟩ := hwf10_1.1 Bu hge1
        (by dsimp only [st1_cut] at hlt1; rw [hbe1]; omega) htb1
      refine ⟨?_, by rw [hst2_f.1, hst2_f.2.2.2.2.1, ← ht1]; exact hltW,
        by rw [hst2_f.1]; exact hback⟩
      cases hb : st2.bv01.testBit (Bu - st2.threshold) with
      | false => rfl
      | true =>
        obtain ⟨_, htb01⟩ := (alignBvToWindow_active_bv01 st1_cut hbt_cut hbe_cut Bu hge1).mp
          ⟨by rw [hst2_f.2.2.2.2.2.2.2.1]; exact h2, by rw [hbase2]; exact hb⟩
        rw [h01f] at htb01; simp at htb01
    · have hge1 : st1_cut.threshold ≤ B1 := by
        dsimp only [st1_cut]; rw [ht1, ← hst2_f.2.2.2.2.1]; exact h1
      have hge2 : st1_cut.threshold ≤ B2 := by
        dsimp only [st1_cut]; rw [ht1, ← hst2_f.2.2.2.2.1]; exact h4
      obtain ⟨hlt1, htb1⟩ := (alignBvToWindow_active_bv10 st1_cut hbt_cut hbe_cut B1 hge1).mp
        ⟨by rw [hst2_f.2.2.2.2.2.2.2.1]; exact h2, by rw [hbase2]; exact h3⟩
      obtain ⟨hlt2, htb2⟩ := (alignBvToWindow_active_bv10 st1_cut hbt_cut hbe_cut B2 hge2).mp
        ⟨by rw [hst2_f.2.2.2.2.2.2.2.1]; exact h5, by rw [hbase2]; exact h6⟩
      rw [hst2_f.1] at heq
      exact hwf10_1.2 B1 B2 hge1 (by dsimp only [st1_cut] at hlt1; rw [hbe1]; omega) htb1
        hge2 (by dsimp only [st1_cut] at hlt2; rw [hbe1]; omega) htb2 heq
  have hread2 : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i := fun i hi_lt =>
    (alignBvToWindow_read st1_cut hbt_cut hbe_cut i).trans (hread_cut i hi_lt)
  have hpot2 : dynBlockPot w st2 = dynBlockPot w st1 :=
    (alignBvToWindow_counts st1_cut hbe_cut).2.2.2.trans hpot_cut
  set p3 := drainAllSg N_new true (sgTotalChains st2) st2
  set st3 := p3.1
  set cSg := p3.2
  obtain ⟨hmem3_bd, hfull3, hN3, ht3, hi3, hbb3, hbe3, h01_3, hbvz3, hwf10_3, hsg3, hread3,
      hpot3⟩ :=
    drainAllSg_toBv10_spec hinv2 (by rw [hst2_f.2.2.2.2.2.1]; exact hrep.hinit_bd)
      hst2_f.2.2.2.1 (by rw [hst2_f.2.2.2.2.2.2.1, hst2_f.2.2.2.2.1])
      hst2_f.2.2.2.2.2.2.2.1 hbvz2 hwf10_2 hread2 le_rfl
  change 40 * cSg + 40 * activeBv10Count st3 ≤ dynBlockPot w st2 at hpot3
  set st' : DynBlockState w :=
    { st3 with
        useChain := false, numBlocks := N_new, bvEnd := N_new,
        verDict := VerDictState.empty 3 w, vCur := 0,
        sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
        curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
  have hread' : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st' i).1 = mb.val i := by
    intro i hi_lt
    rw [← hread3 i hi_lt]
    have hlw3_all : ∀ B, lookupSgWritten st3 B = none := fun B => by
      simp only [lookupSgWritten_eq]; split_ifs
      · dsimp only [st3, p3]; rw [hsg3]
      · rfl
      · rfl
    have hlw3 : lookupSgWritten st3 (i / dynBlockLayout.b) = none := hlw3_all _
    have hlu3 : lookupSgUnwritten st3 (i / dynBlockLayout.b) = none := by
      simp only [lookupSgUnwritten_eq]; split_ifs
      · simp [hlw3_all]
      · rfl
      · rfl
    have hlw' : lookupSgWritten st' (i / dynBlockLayout.b) = none :=
      lookupSgWritten_of_useChain_false rfl _
    have hlu' : lookupSgUnwritten st' (i / dynBlockLayout.b) = none :=
      lookupSgUnwritten_of_useChain_false rfl _
    have h10_eq : isBv10Written st' (i / dynBlockLayout.b) =
        isBv10Written st3 (i / dynBlockLayout.b) := by
      simp only [isBv10Written_eq]; dsimp only [st']; rw [hbe3]
    by_cases hBt : i / dynBlockLayout.b < st3.threshold
    · cases h10 : isBv10Written st3 (i / dynBlockLayout.b) with
      | true =>
        rw [chainRead_lt_bv10 st' hfull3 hBt (h10_eq.trans h10),
          chainRead_lt_bv10 st3 hfull3 hBt h10]
      | false =>
        rw [chainRead_lt_plain st' hfull3 hBt (h10_eq.trans h10) hlw',
          chainRead_lt_plain st3 hfull3 hBt h10 hlw3]
    · have hge : st3.threshold ≤ i / dynBlockLayout.b := by omega
      by_cases h01 : st3.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st3.bvEnd ∧
          st3.bv01.testBit (i / dynBlockLayout.b - st3.bvBase) = true
      · rw [chainRead_ge_bv01 st' hfull3 hge h01.1
            (by dsimp only [st']; rw [← hbe3]; exact h01.2.1) h01.2.2,
          chainRead_ge_bv01 st3 hfull3 hge h01.1 h01.2.1 h01.2.2]
      · have h01' : ¬(st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
            st'.bv01.testBit (i / dynBlockLayout.b - st'.bvBase) = true) := by
          dsimp only [st']; rw [← hbe3]; exact h01
        by_cases h10 : st3.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st3.bvEnd ∧
            st3.bv10.testBit (i / dynBlockLayout.b - st3.bvBase) = true
        · have h01f : st3.bv01.testBit (i / dynBlockLayout.b - st3.bvBase) = false := by
            cases hb : st3.bv01.testBit (i / dynBlockLayout.b - st3.bvBase) with
            | false => rfl
            | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
          rw [chainRead_ge_bv10 st' hfull3 hge h10.1
              (by dsimp only [st']; rw [← hbe3]; exact h10.2.1) h01f h10.2.2,
            chainRead_ge_bv10 st3 hfull3 hge h10.1 h10.2.1 h01f h10.2.2]
        · have h10' : ¬(st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
              st'.bv10.testBit (i / dynBlockLayout.b - st'.bvBase) = true) := by
            dsimp only [st']; rw [← hbe3]; exact h10
          rw [chainRead_ge_00 st' hfull3 hge h01' h10' hlu',
            chainRead_ge_00 st3 hfull3 hge h01 h10 hlu3]
  have hrep' : DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 st' :=
    { hN := rfl, hinit := hi3.trans (hst2_f.2.2.2.2.2.1.trans hrep.hinit),
      hinit_bd := by rw [hi3, hst2_f.2.2.2.2.2.1]; exact hrep.hinit_bd,
      ht_le := by dsimp only [st']; rw [ht3, hst2_f.2.2.2.2.1]; omega,
      hN_bd := hN_bd, hmem_bd := hmem3_bd, hread := hread',
      hmode_full := fun h => by rw [hfull3] at h; simp at h,
      hmode_bv := fun _ _ =>
        ⟨by dsimp only [st']; rw [ht3, hst2_f.2.2.2.2.1]; omega, hbb3, rfl,
          by dsimp only [st']; rw [ht3, hst2_f.2.2.2.2.1]; exact hwin_new,
          rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
      hbv_win := fun _ =>
        ⟨by dsimp only [st']; rw [hbb3],
          by dsimp only [st']; rw [hbb3, ht3, hst2_f.2.2.2.2.1]; omega, le_rfl,
          by dsimp only [st']; rw [hbb3, ht3, hst2_f.2.2.2.2.1]; exact hwin_new,
          fun k hk => by dsimp only [st'] at hk ⊢; rw [hbb3] at hk; exact hbvz3 k hk⟩,
      hbv01_birth := fun _ => by
        obtain ⟨birth, hb1, hb2⟩ := hcore.hbv01_birth
        have hlift : ∀ B, st'.threshold ≤ B → B < st'.bvEnd →
            st'.bv01.testBit (B - st'.bvBase) = true →
            st.threshold ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) = true := by
          intro B h1 h2 h3
          dsimp only [st'] at h1 h2 h3
          have hge1 : st1_cut.threshold ≤ B := by
            rw [ht3, hst2_f.2.2.2.2.1] at h1; dsimp only [st1_cut]; rw [ht1]; exact h1
          have htb2 : st2.bv01.testBit (B - st2.bvBase) = true := by
            rw [← h01_3, hst2_f.2.2.2.2.2.2.1, ← hst2_f.2.2.2.2.1, ← ht3, ← hbb3]; exact h3
          obtain ⟨hlt_c, htb_c⟩ := (alignBvToWindow_active_bv01 st1_cut hbt_cut hbe_cut B hge1).mp
            ⟨by rw [hst2_f.2.2.2.2.2.2.2.1]; exact h2, htb2⟩
          dsimp only [st1_cut] at hlt_c htb_c
          rw [hbb1, h01_1] at htb_c
          exact ⟨by rw [ht3, hst2_f.2.2.2.2.1] at h1; exact h1, by omega, htb_c⟩
        refine ⟨birth, fun B h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 hne => ?_⟩
        · obtain ⟨ha, hb, hc'⟩ := hlift B h1 h2 h3
          have h0 := hb1 B ha hb hc'
          exact ⟨by dsimp only [st']; rw [ht3, hst2_f.2.2.2.2.1]; exact h0.1, h0.2⟩
        · obtain ⟨a1, b1, c1⟩ := hlift B1 h1 h2 h3
          obtain ⟨a2, b2, c2⟩ := hlift B2 h4 h5 h6
          exact hb2 B1 B2 a1 b1 c1 a2 b2 c2 hne,
      hbv10_wf := fun _ => by
        dsimp only [st']; rw [hbb3]; exact hwf10_3,
      hchain_ver := fun h => by simp at h,
      hchain_inv := fun h => by simp at h,
      hchain_wf := fun h => by simp at h,
      hchain_drain := fun h => by simp at h }
  have hbody : dynBlockShrink st N_new = (st', cBv + cSg + 65) := by
    rw [dynBlockShrink_of_chain hcore.hfull huc]
    simp only [hNt, ↓reduceIte]
    have hfl : (N_new - st.threshold) -
        bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold) ≤
        32 * w := hfree_le
    simp only [hfl, ↓reduceIte]
    rfl
  rw [hbody]; dsimp only
  refine ⟨hrep', ?_⟩
  rw [dynBlockPot_of_not_useChain hrep' rfl]
  have h10_eq : activeBv10Count st' = activeBv10Count st3 := by
    simp only [activeBv10Count_eq]; dsimp only [st']; rw [hbe3]
  rw [h10_eq]; omega

/-! ## Section 4: Mode `chain` Case 5C (`32 * w < newFree < 8 * (G * w + w)` → Mode `full`) -/

/-- Every old subgroup and every `curFull` subgroup contributes `w` total slots to
`sgTotalChains + sgMissingSlots`. -/
theorem oldSubgroups_add_curFull_mul_w_le {w maxBu : ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu none 0) :
    (oldSubgroups st + st.curFull.length) * w ≤ sgTotalChains st + sgMissingSlots st := by
  have hold : oldSubgroups st * w =
      oldChains st +
        (Finset.range st.vCur).sum (fun v => sgListMissing st.sgMap (st.verSgs v)) := by
    simp only [oldSubgroups_eq, oldChains_eq]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_lt := Finset.mem_range.mp hv
    exact (sgListChains_add_missing fun id hid => by
      obtain ⟨e, he, he_inv, _, _⟩ := (h.hver_sgs v hv_lt).2 id hid
      refine ⟨e, he, ?_⟩
      rw [DynamicSubgroup.size_eq_card he_inv.1]
      exact le_trans (Finset.card_filter_le _ _) (by simp)).symm
  have hcf : st.curFull.length * w =
      sgListChains st.sgMap st.curFull + sgListMissing st.sgMap st.curFull :=
    (sgListChains_add_missing fun id hid => by
      obtain ⟨e, he, _, _, hsz⟩ := h.hcur_full id hid
      exact ⟨e, he, le_of_eq hsz⟩).symm
  simp only [sgTotalChains_eq, curChains_eq, sgMissingSlots_eq]
  rw [Nat.add_mul, hold, hcf]
  omega

/-- Shrink Case 5C (`st.useChain = true`, `32 * w < newFree < 8 * (G * w + w)`):
cleans `bv10` above `N_new`, initializes `[threshold, N_new)` via `fullInitBlocks`, drains all
`S`-chains via `drainAllSg N_new false`, and enters Mode `full` (paid by `Δ(C + τ)`). -/
theorem shrink_chain_case5C_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w} {N_new : ℕ}
    (hrep : DynBlockRep w mb st) (huc : st.useChain = true)
    (hN_le : N_new ≤ mb.numBlocks) (hNt : ¬(N_new ≤ st.threshold))
    (hfree_gt : ¬((N_new - st.threshold) -
      bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold) ≤
      32 * w))
    (hG_gt : 8 * (sgTotalCount st * w + w) >
      (N_new - st.threshold) -
        bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold)) :
    let r := dynBlockShrink st N_new
    DynBlockRep w (dynBlockStep mb (.shrink N_new)).1 r.1 ∧
    r.2 + dynBlockPot w r.1 ≤ 500 + dynBlockPot w st := by
  obtain ⟨hcore, hinv, hle_st, hN_bd⟩ := shrink_chain_setup hrep huc hN_le
  have hw13 := hinv.hw13
  set bvEndNew := min st.bvEnd N_new
  set bv01Surv := bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (bvEndNew - st.threshold)
  set newFree := (N_new - st.threshold) - bv01Surv
  have h01_le : bv01Surv ≤ 32 * w :=
    le_trans (bvPopcount_mono (by omega)) (activeBv01Count_le hrep)
  have hG_ge4 : 4 ≤ sgTotalCount st := by
    by_contra hlt
    have hG3 : sgTotalCount st ≤ 3 := by omega
    have hmul : 8 * (sgTotalCount st * w + w) ≤ 32 * w := by
      have : sgTotalCount st * w ≤ 3 * w := Nat.mul_le_mul_right w hG3
      omega
    omega
  set p1 : DynBlockState w × ℕ :=
    if N_new < st.bvEnd then cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
    else (st, 0)
  set st1 := p1.1
  set cBv := p1.2
  have hp1 :
      SgStoreInv w st1 st1.numBlocks none 0 ∧
      st1.numBlocks = st.numBlocks ∧ st1.threshold = st.threshold ∧ st1.initVal = st.initVal ∧
      st1.bvBase = st.bvBase ∧ st1.bvEnd = st.bvEnd ∧
      sgTotalCount st1 = sgTotalCount st ∧
      (∀ B_u, N_new ≤ B_u → B_u < st1.bvEnd → st1.bv10.testBit (B_u - st1.bvBase) = false) ∧
      ((∀ B_u, st1.threshold ≤ B_u → B_u < st1.bvEnd → st1.bv10.testBit (B_u - st1.bvBase) = true →
          st1.bv01.testBit (B_u - st1.bvBase) = false ∧
          let B_w := st1.mem (dynBlockLayout.ptrAddr B_u)
          B_w < st1.threshold ∧ st1.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
        (∀ B₁ B₂, st1.threshold ≤ B₁ → B₁ < st1.bvEnd → st1.bv10.testBit (B₁ - st1.bvBase) = true →
          st1.threshold ≤ B₂ → B₂ < st1.bvEnd → st1.bv10.testBit (B₂ - st1.bvBase) = true →
          st1.mem (dynBlockLayout.ptrAddr B₁) = st1.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)) ∧
      (∀ i < N_new * dynBlockLayout.b, (dynBlockRead st1 i).1 = mb.val i) ∧
      dynBlockPot w st1 + 40 * cBv = dynBlockPot w st := by
    by_cases hlt_be : N_new < st.bvEnd
    · have hp1_eq : p1 = cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase) := by
        simp [p1, hlt_be]
      have hlo_ge : st.threshold - st.bvBase ≤ N_new - st.bvBase := by
        have := hcore.hbv_win.1; omega
      have hc := cleanBv10Range_spec hrep.hmem_bd hrep.hinit_bd hcore.hbv_win.1 hcore.hbv10_wf
        hlo_ge le_rfl
      rw [← hp1_eq] at hc
      have hinv1 := cleanBv10Range_sgStoreInv hinv hc hlo_ge le_rfl
      refine ⟨by rw [hc.hN]; exact hinv1, hc.hN, hc.ht, hc.hinit, hc.hbb, hc.hbe,
        by simp only [sgTotalCount_eq]; rw [hc.hvc, hc.hvs, hc.hcf, hc.hlat],
        fun Bu h1 h2 => by
          rw [hc.hbv10_bit]; rw [hc.hbe] at h2; rw [hc.hbb]
          have := hcore.hbv_win.1
          simp [show N_new - st.bvBase ≤ Bu - st.bvBase by omega,
            show Bu - st.bvBase < st.bvEnd - st.bvBase by omega],
        hc.hbv10_wf',
        fun i hi_lt => by
          have hB_ltN : i / dynBlockLayout.b < N_new :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi_lt)
          have hr := cleanBv10Range_read_lt (i := i) hcore.hfull hcore.hbv_win.1 hcore.hbv10_wf
            (fun _ sgId e s Bu hsg hv => ⟨(hcore.hchain_wf sgId e s Bu hsg hv).1,
              (hcore.hchain_wf sgId e s Bu hsg hv).2.2.2.1⟩)
            hc hlo_ge le_rfl (by have := hcore.hbv_win.1; omega)
          exact hr.trans (hrep.hread i (lt_of_lt_of_le hi_lt (Nat.mul_le_mul_right _ hle_st))),
        hc.hpot rfl⟩
    · have hp1_eq : p1 = (st, 0) := by simp [p1, hlt_be]
      have hst1 : st1 = st := congrArg Prod.fst hp1_eq
      have hcBv : cBv = 0 := congrArg Prod.snd hp1_eq
      rw [hst1, hcBv]
      exact ⟨hinv, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h1 h2 => by omega, hcore.hbv10_wf,
        fun i hi_lt => hrep.hread i (lt_of_lt_of_le hi_lt (Nat.mul_le_mul_right _ hle_st)),
        by omega⟩
  obtain ⟨hinv1, hN1, ht1, hi1, _, _, hG1, h10_hi1, hwf10_1, hread1, hpot1⟩ := hp1
  set pFull := fullInitBlocks st1 N_new st1.threshold
  set st1' : DynBlockState w := { st1 with mem := pFull.1, bv10 := 0 }
  obtain ⟨hcFull, hinv1', hread1'⟩ :=
    fullInitBlocks_unchainReadInv hinv1 (by rw [hi1]; exact hrep.hinit_bd) hinv1.hbv_base
      (by rw [ht1]; omega) (by rw [hN1]; exact hle_st) h10_hi1 hwf10_1 hread1
  have hbv10_zero : ∀ B_u, st1'.threshold ≤ B_u → B_u < st1'.bvEnd →
      st1'.bv10.testBit (B_u - st1'.bvBase) = false := fun _ _ _ => Nat.zero_testBit _
  obtain ⟨hmem2_bd, hinit2, hcSg, hread2⟩ :=
    drainAllSg_unchain_spec hinv1' (by rw [hi1]; exact hrep.hinit_bd) hbv10_zero
      (by dsimp only [st1']; rw [hN1]; exact hle_st) le_rfl hread1'
  have hbody : dynBlockShrink st N_new =
      let st2 := (drainAllSg N_new false (sgTotalChains st1') st1').1
      let cSg := (drainAllSg N_new false (sgTotalChains st1') st1').2
      ({ st2 with
          fullInit := true, useChain := false, numBlocks := N_new, threshold := N_new,
          bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0,
          verDict := VerDictState.empty 3 w, vCur := 0,
          sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
          curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 },
        cBv + cSg + pFull.2 + 65) := by
    rw [dynBlockShrink_of_chain hcore.hfull huc]
    simp only [hNt, ↓reduceIte]
    have hfg : ¬((N_new - st.threshold) -
        bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (min st.bvEnd N_new - st.threshold) ≤
        32 * w) := hfree_gt
    have hgg : 8 * (sgTotalCount st * w + w) >
        (N_new - st.threshold) -
          bvPopcount (st.bv01 >>> (st.threshold - st.bvBase))
            (min st.bvEnd N_new - st.threshold) := hG_gt
    simp only [hfg, hgg, ↓reduceIte]
    rfl
  rw [hbody]; dsimp only
  obtain ⟨hrep', hpot'⟩ := dynBlockRep_of_fullReset (hinit2.trans (hi1.trans hrep.hinit))
    (by rw [hinit2, hi1]; exact hrep.hinit_bd) hN_bd hmem2_bd hread2
  refine ⟨hrep', ?_⟩
  rw [hpot', hcSg, hcFull]
  -- Pay `cFull = N_new - t` and `cSg = sgTotalChains st1` from `120 * C + 40 * τ`.
  have htot1' : sgTotalChains st1' = sgTotalChains st1 := rfl
  have hbound_G : (oldSubgroups st1 + st1.curFull.length) * w ≤
      sgTotalChains st1 + sgMissingSlots st1 :=
    oldSubgroups_add_curFull_mul_w_le hinv1
  have hG_sub : sgTotalCount st1 - 1 ≤ oldSubgroups st1 + st1.curFull.length := by
    simp only [sgTotalCount_eq, oldSubgroups_eq]; split_ifs <;> omega
  have hG_mul : (sgTotalCount st1 - 1) * w ≤ sgTotalChains st1 + sgMissingSlots st1 :=
    le_trans (Nat.mul_le_mul_right w hG_sub) hbound_G
  have h16_le_32 : 16 * (sgTotalCount st1 * w + w) ≤ 32 * ((sgTotalCount st1 - 1) * w) := by
    have hge4 : 4 ≤ sgTotalCount st1 := hG1 ▸ hG_ge4
    have hsplit : (sgTotalCount st1 - 1) * w + w = sgTotalCount st1 * w := by
      have : sgTotalCount st1 = (sgTotalCount st1 - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
    have h4w : 4 * w ≤ sgTotalCount st1 * w := Nat.mul_le_mul_right w hge4
    omega
  have hcFull_le : N_new - st1.threshold ≤ 32 * (sgTotalChains st1 + sgMissingSlots st1) := by
    rw [ht1]
    have h1 : N_new - st.threshold ≤ newFree + bv01Surv := by omega
    have h2 : newFree + bv01Surv < 2 * newFree := by omega
    have h3 : 2 * newFree < 16 * (sgTotalCount st * w + w) := by omega
    rw [← hG1] at h3
    omega
  have hpot1_ge : 120 * sgTotalChains st1 + 40 * sgMissingSlots st1 ≤ dynBlockPot w st1 := by
    simp only [dynBlockPot_eq]; omega
  rw [htot1']; omega

end Papers.arxiv_1803_09675
