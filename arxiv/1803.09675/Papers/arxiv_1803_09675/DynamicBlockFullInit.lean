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

public import Papers.arxiv_1803_09675.DynamicBlockDrainAll

/-!
# Full-Initialization Sweep for Shrink Case 5C (`DynamicBlockFullInit`)

This module proves the specification of `fullInitBlocks` and its `UnchainReadInv` bridge
establishing `UnchainReadInv` for `drainAllSg N_new false` during Shrink Case 5C.

## Main results

* `fullInitBlocks_spec`: resolves `bv10` and `00` blocks in `[lo, N_new)` into `mem` while
  preserving `bv01` and live-`S` unwritten blocks and `S`-written blocks, in `N_new - lo` steps.
* `fullInitBlocks_unchainReadInv`: bridges `fullInitBlocks` + `bv10 := 0` into `SgStoreInv` and
  `UnchainReadInv`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 4: `fullInitBlocks` Specification (Shrink Case 5C) -/

/-- Full specification of `fullInitBlocks st N_new lo` for `st.threshold ≤ lo ≤ N_new`:
resolves every `bv10` and `00` block in `[lo, N_new)` directly into `mem`, preserves `bv01` and
live-`S` unwritten blocks, preserves `S`-written blocks, and runs in `N_new - lo` steps. -/
theorem fullInitBlocks_spec {w : ℕ} {st : DynBlockState w} {N_new : ℕ}
    (h : SgStoreInv w st st.numBlocks none 0) (hinit_bd : st.initVal < 2 ^ w)
    (hbt : st.bvBase ≤ st.threshold) (hN_le : N_new ≤ st.numBlocks)
    (hbv10_wf :
      (∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd → st.bv10.testBit (B_u - st.bvBase) = true →
        st.bv01.testBit (B_u - st.bvBase) = false ∧
        let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv10.testBit (B₁ - st.bvBase) = true →
        st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv10.testBit (B₂ - st.bvBase) = true →
        st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    (lo : ℕ) (hlo_ge : st.threshold ≤ lo) (hlo_le : lo ≤ N_new) :
    let r := fullInitBlocks st N_new lo
    r.2 = N_new - lo ∧
    (∀ a, r.1 a < 2 ^ w) ∧
    (∀ a, a / dynBlockLayout.b < st.threshold →
      ((∃ B_u, lo ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
          st.bv10.testBit (B_u - st.bvBase) = true ∧
          st.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b) →
        r.1 a = st.initVal) ∧
      ((¬∃ B_u, lo ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
          st.bv10.testBit (B_u - st.bvBase) = true ∧
          st.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b) →
        r.1 a = st.mem a)) ∧
    (∀ a, st.threshold ≤ a / dynBlockLayout.b → a / dynBlockLayout.b < lo → r.1 a = st.mem a) ∧
    (∀ a, lo ≤ a / dynBlockLayout.b → a / dynBlockLayout.b < N_new →
      if (lookupSgUnwritten st (a / dynBlockLayout.b)).isSome then r.1 a = st.mem a
      else r.1 a = (dynBlockRead st a).1) ∧
    (∀ a, N_new ≤ a / dynBlockLayout.b → r.1 a = st.mem a) := by
  induction hrem : N_new - lo generalizing lo with
  | zero =>
    have heq : lo = N_new := by omega
    subst heq
    have hzero : fullInitBlocks st lo lo = (st.mem, 0) := by
      rw [fullInitBlocks_eq]; simp
    rw [hzero]
    refine ⟨by omega, h.hmem_bd, fun a _ => ⟨fun ⟨Bu, h1, h2, _, _⟩ => by omega, fun _ => rfl⟩,
      fun _ _ _ => rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ rem ih =>
    have hlt : lo < N_new := by omega
    have hrec := ih (lo + 1) (by omega) (by omega) (by omega)
    set r1 := fullInitBlocks st N_new (lo + 1)
    obtain ⟨hc1, hbd1, hlt_t1, hmid1, hhi1, hge1⟩ := hrec
    have hstep_eq : fullInitBlocks st N_new lo =
        if st.bvBase ≤ lo ∧ lo < st.bvEnd ∧ st.bv01.testBit (lo - st.bvBase) then
          (r1.1, r1.2 + 1)
        else if st.bvBase ≤ lo ∧ lo < st.bvEnd ∧ st.bv10.testBit (lo - st.bvBase) then
          let B_w := r1.1 (dynBlockLayout.ptrAddr lo)
          (unchainBlockMem r1.1 B_w lo st.initVal, r1.2 + 1)
        else if (lookupSgUnwritten st lo).isSome then
          (r1.1, r1.2 + 1)
        else
          (initBlockMem r1.1 lo st.initVal, r1.2 + 1) := by
      conv_lhs => rw [fullInitBlocks_eq]
      simp only [hlt, ↓reduceIte]; rfl
    rw [hstep_eq]
    by_cases h01 : st.bvBase ≤ lo ∧ lo < st.bvEnd ∧ st.bv01.testBit (lo - st.bvBase) = true
    · simp only [h01, and_self, ↓reduceIte]
      have h10f : ¬(lo < st.bvEnd ∧ st.bv10.testBit (lo - st.bvBase) = true) := by
        rintro ⟨h1, h2⟩; rw [(hbv10_wf.1 lo hlo_ge h1 h2).1] at h01; simp at h01
      have hlu_none : lookupSgUnwritten st lo = none := by
        refine (sgStore_lookupSgUnwritten_none_iff h (by omega)).mpr fun id' e' s' hsg' hv' => ?_
        cases hl' : isChainLive st e'.ver lo with
        | false => rfl
        | true =>
          have hnb := ((h.hwf id' e' s' lo hsg' hv').2.2.2.2.2 hl').2.2.2.2.1 h01.1 h01.2.1
          rw [hnb.1] at h01; simp at h01
      refine ⟨by omega, hbd1, fun a ha => ?_, fun a ha1 ha2 => hmid1 a ha1 (by omega),
        fun a ha1 ha2 => ?_, hge1⟩
      · have hiff : (∃ B_u, lo ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
              st.bv10.testBit (B_u - st.bvBase) = true ∧
              st.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b) ↔
            (∃ B_u, lo + 1 ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
              st.bv10.testBit (B_u - st.bvBase) = true ∧
              st.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b) := by
          constructor
          · rintro ⟨Bu, h1, h2, h3, h4⟩
            by_cases hBu : Bu = lo
            · subst hBu; exact absurd ⟨by omega, h3⟩ h10f
            · exact ⟨Bu, by omega, h2, h3, h4⟩
          · rintro ⟨Bu, h1, h2, h3, h4⟩; exact ⟨Bu, by omega, h2, h3, h4⟩
        exact ⟨fun hex => (hlt_t1 a ha).1 (hiff.mp hex),
          fun hno => (hlt_t1 a ha).2 (fun hex => hno (hiff.mpr hex))⟩
      · by_cases hlo : a / dynBlockLayout.b = lo
        · simp only [hlo, hlu_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [hmid1 a (by omega) (by omega),
            chainRead_ge_bv01 st h.hfull (by omega) (by rw [hlo]; exact h01.1)
              (by rw [hlo]; exact h01.2.1) (by rw [hlo]; exact h01.2.2)]
        · exact hhi1 a (by omega) ha2
    · simp only [h01, ↓reduceIte]
      by_cases h10 : st.bvBase ≤ lo ∧ lo < st.bvEnd ∧ st.bv10.testBit (lo - st.bvBase) = true
      · simp only [h10, and_self, ↓reduceIte]
        have h01f : st.bv01.testBit (lo - st.bvBase) = false := by
          cases hb : st.bv01.testBit (lo - st.bvBase) with
          | false => rfl
          | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
        have hlu_none : lookupSgUnwritten st lo = none := by
          refine (sgStore_lookupSgUnwritten_none_iff h (by omega)).mpr fun id' e' s' hsg' hv' => ?_
          cases hl' : isChainLive st e'.ver lo with
          | false => rfl
          | true =>
            have hnb := ((h.hwf id' e' s' lo hsg' hv').2.2.2.2.2 hl').2.2.2.2.1 h10.1 h10.2.1
            rw [hnb.2] at h10; simp at h10
        have hptr_lo : r1.1 (dynBlockLayout.ptrAddr lo) = st.mem (dynBlockLayout.ptrAddr lo) :=
          hmid1 _ (by rw [ptrAddr_div]; exact hlo_ge) (by rw [ptrAddr_div]; omega)
        set B_w := st.mem (dynBlockLayout.ptrAddr lo)
        obtain ⟨_, hBw_lt, _⟩ := hbv10_wf.1 lo hlo_ge h10.2.1 h10.2.2
        have hBw_no_hi : ¬∃ B_u, lo + 1 ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
            st.bv10.testBit (B_u - st.bvBase) = true ∧
            st.mem (dynBlockLayout.ptrAddr B_u) = B_w := by
          rintro ⟨Bu, h1, h2, h3, h4⟩
          have heq := hbv10_wf.2 Bu lo (by omega) (by omega) h3 hlo_ge h10.2.1 h10.2.2 h4
          omega
        refine ⟨by omega, fun a => by
            rw [hptr_lo]; simp only [unchainBlockMem_apply]
            split_ifs
            · exact hbd1 _
            · exact hinit_bd
            · exact hbd1 _,
          fun a ha => ?_,
          fun a ha1 ha2 => by
            rw [hptr_lo]; simp only [unchainBlockMem_apply]
            simp only [show a / dynBlockLayout.b ≠ lo by omega,
              show a / dynBlockLayout.b ≠ B_w by omega, ↓reduceIte]
            exact hmid1 a ha1 (by omega),
          fun a ha1 ha2 => ?_,
          fun a ha => by
            rw [hptr_lo]; simp only [unchainBlockMem_apply]
            simp only [show a / dynBlockLayout.b ≠ lo by omega,
              show a / dynBlockLayout.b ≠ B_w by omega, ↓reduceIte]
            exact hge1 a ha⟩
        · rw [hptr_lo]
          by_cases hBw : a / dynBlockLayout.b = B_w
          · refine ⟨fun _ => ?_, fun hno =>
              absurd ⟨lo, le_rfl, by omega, h10.2.2, hBw.symm⟩ hno⟩
            simp only [unchainBlockMem_apply]
            simp only [hBw, show B_w ≠ lo by omega, ↓reduceIte]
          · have hiff : (∃ B_u, lo ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
                  st.bv10.testBit (B_u - st.bvBase) = true ∧
                  st.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b) ↔
                (∃ B_u, lo + 1 ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
                  st.bv10.testBit (B_u - st.bvBase) = true ∧
                  st.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b) := by
              constructor
              · rintro ⟨Bu, h1, h2, h3, h4⟩
                by_cases hBu : Bu = lo
                · subst hBu; exact absurd h4.symm hBw
                · exact ⟨Bu, by omega, h2, h3, h4⟩
              · rintro ⟨Bu, h1, h2, h3, h4⟩; exact ⟨Bu, by omega, h2, h3, h4⟩
            simp only [unchainBlockMem_apply]
            simp only [show a / dynBlockLayout.b ≠ lo by omega, hBw, ↓reduceIte]
            exact ⟨fun hex => (hlt_t1 a ha).1 (hiff.mp hex),
              fun hno => (hlt_t1 a ha).2 (fun hex => hno (hiff.mpr hex))⟩
        · rw [hptr_lo]
          by_cases hlo : a / dynBlockLayout.b = lo
          · simp only [hlo, hlu_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            simp only [unchainBlockMem_apply]; simp only [hlo, ↓reduceIte]
            rw [chainRead_ge_bv10 st h.hfull (by omega) (by rw [hlo]; exact h10.1)
              (by rw [hlo]; exact h10.2.1) (by rw [hlo]; exact h01f) (by rw [hlo]; exact h10.2.2),
              hlo]
            by_cases hr : a % dynBlockLayout.b < dynBlockLayout.userInWritten
            · have hlt_cd := (hlt_t1 (dynBlockLayout.chainedDataAddr B_w lo (a % dynBlockLayout.b))
                (by rw [chainedDataAddr_div_lt _ _ _ hr]; exact hBw_lt)).2
              rw [chainedDataAddr_div_lt _ _ _ hr] at hlt_cd
              exact hlt_cd hBw_no_hi
            · exact hmid1 _
                (by rw [chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ (by decide))]; omega)
                (by rw [chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ (by decide))]; omega)
          · simp only [unchainBlockMem_apply]
            simp only [hlo, show a / dynBlockLayout.b ≠ B_w by omega, ↓reduceIte]
            exact hhi1 a (by omega) ha2
      · simp only [h10, ↓reduceIte]
        have hiff_lt : ∀ a, (∃ B_u, lo ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
              st.bv10.testBit (B_u - st.bvBase) = true ∧
              st.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b) ↔
            (∃ B_u, lo + 1 ≤ B_u ∧ B_u < min st.bvEnd N_new ∧
              st.bv10.testBit (B_u - st.bvBase) = true ∧
              st.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b) := fun a => by
          constructor
          · rintro ⟨Bu, h1, h2, h3, h4⟩
            by_cases hBu : Bu = lo
            · subst hBu; exact absurd ⟨by omega, by omega, h3⟩ h10
            · exact ⟨Bu, by omega, h2, h3, h4⟩
          · rintro ⟨Bu, h1, h2, h3, h4⟩; exact ⟨Bu, by omega, h2, h3, h4⟩
        by_cases hlu : (lookupSgUnwritten st lo).isSome = true
        · simp only [hlu, ↓reduceIte]
          refine ⟨by omega, hbd1,
            fun a ha => ⟨fun hex => (hlt_t1 a ha).1 ((hiff_lt a).mp hex),
              fun hno => (hlt_t1 a ha).2 (fun hex => hno ((hiff_lt a).mpr hex))⟩,
            fun a ha1 ha2 => hmid1 a ha1 (by omega), fun a ha1 ha2 => ?_, hge1⟩
          by_cases hlo : a / dynBlockLayout.b = lo
          · simp only [hlo, hlu, ↓reduceIte]; exact hmid1 a (by omega) (by omega)
          · exact hhi1 a (by omega) ha2
        · have hlu_none : lookupSgUnwritten st lo = none := by
            cases hm : lookupSgUnwritten st lo with
            | none => rfl
            | some _ => rw [hm] at hlu; simp at hlu
          simp only [hlu_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by omega, fun a => by
              simp only [initBlockMem_apply]; split_ifs
              · exact hinit_bd
              · exact hbd1 a,
            fun a ha => by
              simp only [initBlockMem_apply]
              simp only [show a / dynBlockLayout.b ≠ lo by omega, ↓reduceIte]
              exact ⟨fun hex => (hlt_t1 a ha).1 ((hiff_lt a).mp hex),
                fun hno => (hlt_t1 a ha).2 (fun hex => hno ((hiff_lt a).mpr hex))⟩,
            fun a ha1 ha2 => by
              simp only [initBlockMem_apply]
              simp only [show a / dynBlockLayout.b ≠ lo by omega, ↓reduceIte]
              exact hmid1 a ha1 (by omega),
            fun a ha1 ha2 => ?_,
            fun a ha => by
              simp only [initBlockMem_apply]
              simp only [show a / dynBlockLayout.b ≠ lo by omega, ↓reduceIte]
              exact hge1 a ha⟩
          by_cases hlo : a / dynBlockLayout.b = lo
          · simp only [hlo, hlu_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            simp only [initBlockMem_apply]; simp only [hlo, ↓reduceIte]
            rw [chainRead_ge_00 st h.hfull (by omega) (by rw [hlo]; exact h01)
              (by rw [hlo]; exact h10) (by rw [hlo]; exact hlu_none)]
          · simp only [initBlockMem_apply]; simp only [hlo, ↓reduceIte]; exact hhi1 a (by omega) ha2

/-- Applying `fullInitBlocks st1 N_new st1.threshold` and clearing `bv10 := 0` preserves
`SgStoreInv` and establishes `UnchainReadInv w mb N_new` for Case 5C's `drainAllSg N_new false`. -/
theorem fullInitBlocks_unchainReadInv {w : ℕ} {mb : DynBlockModel} {st1 : DynBlockState w}
    {N_new : ℕ} (h : SgStoreInv w st1 st1.numBlocks none 0) (hinit_bd : st1.initVal < 2 ^ w)
    (hbt : st1.bvBase ≤ st1.threshold) (ht_le : st1.threshold ≤ N_new)
    (hN_le : N_new ≤ st1.numBlocks)
    (hbv10_hi : ∀ B_u, N_new ≤ B_u → B_u < st1.bvEnd →
      st1.bv10.testBit (B_u - st1.bvBase) = false)
    (hbv10_wf :
      (∀ B_u, st1.threshold ≤ B_u → B_u < st1.bvEnd → st1.bv10.testBit (B_u - st1.bvBase) = true →
        st1.bv01.testBit (B_u - st1.bvBase) = false ∧
        let B_w := st1.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st1.threshold ∧ st1.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st1.threshold ≤ B₁ → B₁ < st1.bvEnd → st1.bv10.testBit (B₁ - st1.bvBase) = true →
        st1.threshold ≤ B₂ → B₂ < st1.bvEnd → st1.bv10.testBit (B₂ - st1.bvBase) = true →
        st1.mem (dynBlockLayout.ptrAddr B₁) = st1.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    (hread : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st1 i).1 = mb.val i) :
    let r := fullInitBlocks st1 N_new st1.threshold
    let st1' : DynBlockState w := { st1 with mem := r.1, bv10 := 0 }
    r.2 = N_new - st1.threshold ∧
    SgStoreInv w st1' st1'.numBlocks none 0 ∧
    UnchainReadInv w mb N_new st1' := by
  obtain ⟨hc, hbd, hlt_t, _, hhi, hge⟩ :=
    fullInitBlocks_spec h hinit_bd hbt hN_le hbv10_wf st1.threshold le_rfl ht_le
  set mem2 := (fullInitBlocks st1 N_new st1.threshold).1
  set st1' : DynBlockState w := { st1 with mem := mem2, bv10 := 0 }
  have hmem_sg_w : ∀ id e (s : Fin w) bu, st1.sgMap id = some e → e.idx.vals s = some bu →
      ∀ a, a / dynBlockLayout.b = e.partner s → mem2 a = st1.mem a := by
    intro id e s bu hsg hv a ha
    have hw := h.hwf id e s bu hsg hv
    have h1 := (hlt_t a (by rw [ha]; exact hw.1)).2
    have hno : ¬∃ B_u, st1.threshold ≤ B_u ∧ B_u < min st1.bvEnd N_new ∧
        st1.bv10.testBit (B_u - st1.bvBase) = true ∧
        st1.mem (dynBlockLayout.ptrAddr B_u) = a / dynBlockLayout.b := by
      rintro ⟨Bu, hb1, hb2, hb3, hb4⟩
      exact hw.2.2.2.1 Bu hb1 (by omega) hb3 (hb4.trans ha)
    exact h1 hno
  have hmem_sg_u : ∀ id e (s : Fin w) bu, st1.sgMap id = some e → e.idx.vals s = some bu →
      isChainLive st1 e.ver bu = true →
      ∀ a, a / dynBlockLayout.b = bu → mem2 a = st1.mem a := by
    intro id e s bu hsg hv hlv a ha
    obtain ⟨hge_u, hlt_N, _, _, _, _⟩ := (h.hwf id e s bu hsg hv).2.2.2.2.2 hlv
    by_cases hbuN : bu < N_new
    · have h1 := hhi a (by rw [ha]; exact hge_u) (by rw [ha]; exact hbuN)
      have hlu : (lookupSgUnwritten st1 (a / dynBlockLayout.b)).isSome = true := by
        rw [ha, (sgStore_lookupSgUnwritten_some_iff h bu id s e (e.partner s)).mpr
          ⟨hlt_N, hsg, hv, rfl, hlv⟩]
        simp
      simp only [hlu, ↓reduceIte] at h1; exact h1
    · exact hge a (by rw [ha]; omega)
  have hinv1' : SgStoreInv w st1' st1'.numBlocks none 0 :=
    { huc := h.huc, hfull := h.hfull, ht_le := h.ht_le, hw13 := h.hw13, hmax_bd := h.hmax_bd,
      hmem_bd := hbd, hbv_base := h.hbv_base, hbv_end := h.hbv_end, hvd := h.hvd,
      hnd_all := h.hnd_all, hdom := h.hdom, hfree_nd := h.hfree_nd, hfree_disj := h.hfree_disj,
      hact_lt := h.hact_lt, hnext_eq := h.hnext_eq, hnext_bd := h.hnext_bd,
      hver_hi := h.hver_hi, hcnt_hi := h.hcnt_hi, hver_sgs := h.hver_sgs, hcur_cnt := h.hcur_cnt,
      hcur_full := h.hcur_full, hlatest := h.hlatest, hextra := h.hextra,
      hwf := fun id e s bu hsg hv => by
        have hw := h.hwf id e s bu hsg hv
        refine ⟨hw.1,
          (hmem_sg_w id e s bu hsg hv _ (dynSgIdAddr_div _)).trans hw.2.1,
          (hmem_sg_w id e s bu hsg hv _ (dynSlotAddr_div _)).trans hw.2.2.1,
          fun _ _ _ h3 => by simp [st1'] at h3, hw.2.2.2.2.1, fun hlv => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hlv
        exact ⟨h1, h2, (hmem_sg_w id e s bu hsg hv _ (ptrAddr_div _)).trans h3,
          (hmem_sg_u id e s bu hsg hv hlv _ (ptrAddr_div _)).trans h4,
          fun hb1 hb2 => ⟨(h5 hb1 hb2).1, by simp [st1']⟩, h6⟩ }
  have hlw_eq : ∀ B', lookupSgWritten st1' B' = lookupSgWritten st1 B' := fun B' => by
    cases hm : lookupSgWritten st1 B' with
    | none =>
      exact (sgStore_lookupSgWritten_none_iff hinv1' B').mpr
        ((sgStore_lookupSgWritten_none_iff h B').mp hm)
    | some val =>
      rcases val with ⟨id', s', e', bu'⟩
      obtain ⟨hsg', hv', hp'⟩ := (sgStore_lookupSgWritten_some_iff h B' id' s' e' bu').mp hm
      exact (sgStore_lookupSgWritten_some_iff hinv1' B' id' s' e' bu').mpr ⟨hsg', hv', hp'⟩
  have hlu_eq : ∀ B', lookupSgUnwritten st1' B' = lookupSgUnwritten st1 B' := fun B' => by
    by_cases hB' : B' < st1.numBlocks
    · cases hm : lookupSgUnwritten st1 B' with
      | none =>
        exact (sgStore_lookupSgUnwritten_none_iff hinv1' hB').mpr
          ((sgStore_lookupSgUnwritten_none_iff h hB').mp hm)
      | some val =>
        rcases val with ⟨id', s', e', bw'⟩
        obtain ⟨hN', hsg', hv', hp', hlv'⟩ :=
          (sgStore_lookupSgUnwritten_some_iff h B' id' s' e' bw').mp hm
        exact (sgStore_lookupSgUnwritten_some_iff hinv1' B' id' s' e' bw').mpr
          ⟨hN', hsg', hv', hp', hlv'⟩
    · simp only [lookupSgUnwritten_eq]; simp [st1', hB']
  refine ⟨hc, hinv1', ?_⟩
  change UnchainReadInv w mb N_new st1'
  intro i hi
  have hB_ltN : i / dynBlockLayout.b < N_new :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  set B := i / dynBlockLayout.b
  change (if B < st1'.threshold then
      if (lookupSgWritten st1' B).isSome then mb.val i = st1'.initVal
      else st1'.mem i = mb.val i
    else
      match lookupSgUnwritten st1' B with
      | some (_, _, _, B_w) =>
        st1'.mem (dynBlockLayout.chainedDataAddr B_w B (i % dynBlockLayout.b)) = mb.val i
      | none => st1'.mem i = mb.val i)
  have hr_i := hread i hi
  by_cases hBt : B < st1.threshold
  · simp only [show B < st1'.threshold from hBt, ↓reduceIte, hlw_eq]
    cases hlw : lookupSgWritten st1 B with
    | some val =>
      rcases val with ⟨id', s', e', bu'⟩
      simp only [Option.isSome_some, ↓reduceIte]
      have h10f : isBv10Written st1 B = false := by
        obtain ⟨hsg', hv', hp'⟩ := (sgStore_lookupSgWritten_some_iff h B id' s' e' bu').mp hlw
        simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
        rintro ⟨_, h1, _, h2, h3, h4⟩
        exact (h.hwf id' e' s' bu' hsg' hv').2.2.2.1 _ h1 h2 h3 (h4.trans hp'.symm)
      rw [← hr_i, chainRead_lt_sg st1 h.hfull hBt h10f hlw]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have h1 := hlt_t i hBt
      by_cases hex : ∃ B_u, st1.threshold ≤ B_u ∧ B_u < min st1.bvEnd N_new ∧
          st1.bv10.testBit (B_u - st1.bvBase) = true ∧ st1.mem (dynBlockLayout.ptrAddr B_u) = B
      · obtain ⟨Bu, hb1, hb2, hb3, hb4⟩ := hex
        obtain ⟨_, _, hback⟩ := hbv10_wf.1 Bu hb1 (by omega) hb3
        rw [hb4] at hback
        have h10t : isBv10Written st1 B = true := by
          simp only [isBv10Written_eq]; rw [decide_eq_true_eq, hback]
          exact ⟨hBt, hb1, by omega, by omega, hb3, hb4⟩
        rw [← hr_i, chainRead_lt_bv10 st1 h.hfull hBt h10t]
        exact h1.1 ⟨Bu, hb1, hb2, hb3, hb4⟩
      · have h10f : isBv10Written st1 B = false := by
          simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
          rintro ⟨_, hb1, _, hb2, hb3, hb4⟩
          by_cases hltN : st1.mem (dynBlockLayout.ptrAddr B) < N_new
          · exact hex ⟨_, hb1, by omega, hb3, hb4⟩
          · rw [hbv10_hi _ (by omega) hb2] at hb3; simp at hb3
        rw [← hr_i, chainRead_lt_plain st1 h.hfull hBt h10f hlw]; exact h1.2 hex
  · simp only [show ¬(B < st1'.threshold) from hBt, ↓reduceIte, hlu_eq]
    cases hlu : lookupSgUnwritten st1 B with
    | none =>
      dsimp only
      have h1 := hhi i (by omega) hB_ltN
      change (if (lookupSgUnwritten st1 B).isSome then mem2 i = st1.mem i
        else mem2 i = (dynBlockRead st1 i).1) at h1
      simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
      exact h1.trans hr_i
    | some val =>
      rcases val with ⟨id', s', e', bw'⟩
      dsimp only
      obtain ⟨_, hsg', hv', hp', hlv'⟩ :=
        (sgStore_lookupSgUnwritten_some_iff h B id' s' e' bw').mp hlu
      have hnb := ((h.hwf id' e' s' B hsg' hv').2.2.2.2.2 hlv').2.2.2.2.1
      have h01f : ¬(st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv01.testBit (B - st1.bvBase) = true) := by
        rintro ⟨h1, h2, h3⟩; rw [(hnb h1 h2).1] at h3; simp at h3
      have h10f : ¬(st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv10.testBit (B - st1.bvBase) = true) := by
        rintro ⟨h1, h2, h3⟩; rw [(hnb h1 h2).2] at h3; simp at h3
      rw [← hr_i, chainRead_ge_sg st1 h.hfull (by omega) h01f h10f hlu]
      by_cases hr : i % dynBlockLayout.b < dynBlockLayout.userInWritten
      · exact hmem_sg_w id' e' s' B hsg' hv' _ (by rw [chainedDataAddr_div_lt _ _ _ hr, hp'])
      · exact hmem_sg_u id' e' s' B hsg' hv' hlv' _
          (chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ (by decide)))

end Papers.arxiv_1803_09675
