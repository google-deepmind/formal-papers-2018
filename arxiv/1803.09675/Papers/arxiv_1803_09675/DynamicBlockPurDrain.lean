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

public import Papers.arxiv_1803_09675.DynamicBlockPurBase
import Mathlib.Tactic.Ring

/-!
# Subgroup Draining During Purification (`DynamicBlockPurDrain`)

This module proves the inductive specification and 1-bit half-full potential drop for
`drainSgIntoVer`, using the single-chain transfer step `drainSgIntoVer_one_step` from
`DynamicBlockPurBase`.

## Main definitions

* `DrainSgPost`: bundled post-condition of `drainSgIntoVer sgId v' fuel st dstOpt`.

## Main results

* `drainSgIntoVer_spec`: complete invariant, `PurMemRel`, `PurLiveWf`, chain-bijection, and
  potential-component specification for `drainSgIntoVer`.
* `drainSgIntoVer_pot_drop`: 1-bit half-full potential drop showing that draining any `< w / 2`
  subgroup into a nonempty `dstOpt = some did` drops `purPotNoGold` by at least `1 + m`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-- Bundled post-condition of `drainSgIntoVer sgId v' fuel st dstOpt`. -/
structure DrainSgPost (w maxBu v v' : ℕ) (st : DynBlockState w) (dstOpt : Option ℕ)
    (sgId : ℕ) (e : SubgroupEntry w)
    (st' : DynBlockState w) (dstOpt' : Option ℕ) (m : ℕ) : Prop where
  hinv : SgStoreInv w st' maxBu dstOpt' v'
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
  hlat : st'.latestSg = st.latestSg
  hmem : PurMemRel st st'
  hm_eq : m = e.idx.size
  hvs_other : ∀ u, u ≠ v → u ≠ v' → st'.verSgs u = st.verSgs u
  hvs_v_ne : v ≠ v' → st'.verSgs v = listEraseOne sgId (st.verSgs v)
  hvs_v'_sub : ∀ id ∈ st'.verSgs v',
    id ∈ st.verSgs v' ∧ id ≠ sgId ∨
    (∃ e', st'.sgMap id = some e' ∧ e'.ver = v' ∧
      ∀ (s' : Fin w) bu', e'.idx.vals s' = some bu' →
        (∃ s0, e.idx.vals s0 = some bu') ∨
        (∃ did de s0, dstOpt = some did ∧ st.sgMap did = some de ∧ de.idx.vals s0 = some bu'))
  hvs_v'_keep : ∀ id ∈ st.verSgs v', id ≠ sgId → id ∈ st'.verSgs v' ∧ st'.sgMap id = st.sgMap id
  hsg_other_ver : ∀ id e0, st.sgMap id = some e0 → id ≠ sgId → dstOpt ≠ some id →
    st'.sgMap id = some e0
  hdst'_chains : ∀ did de (s' : Fin w) bu', dstOpt' = some did → st'.sgMap did = some de →
    de.idx.vals s' = some bu' →
    (∃ s0, e.idx.vals s0 = some bu') ∨
    (∃ did0 de0 s0, dstOpt = some did0 ∧ st.sgMap did0 = some de0 ∧ de0.idx.vals s0 = some bu')
  hpl_wf : PurLiveWf w st maxBu v' → PurLiveWf w st' maxBu v'
  hchain_fwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
    ∃ id1 e1 s1, st'.sgMap id1 = some e1 ∧ e1.idx.vals s1 = some bu0 ∧
      e1.partner s1 = e0.partner s0 ∧
      e1.ver = if id0 = sgId then v' else e0.ver
  hchain_bwd : ∀ id1 e1 (s1 : Fin w) bu1, st'.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
    ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
      e1.partner s1 = e0.partner s0 ∧
      e1.ver = if id0 = sgId then v' else e0.ver
  heff_chains : effChains st' dstOpt' = effChains st dstOpt
  heff_gold : effGoldNum st' v' dstOpt' + (v - v') * e.idx.size = effGoldNum st v' dstOpt
  heff_miss : effMissing st' dstOpt' +
    (if dstOpt.isSome ∧ extraSgChains st.sgMap dstOpt + e.idx.size ≤ w then w else 0) =
    effMissing st dstOpt
  hdst'_sz : extraSgChains st'.sgMap dstOpt' = (extraSgChains st.sgMap dstOpt + e.idx.size) % w
  hdst'_some : dstOpt'.isSome ↔ (extraSgChains st.sgMap dstOpt + e.idx.size) % w ≠ 0
  hold_cnt : oldSubgroups st' + dstOpt'.toList.length +
    (if dstOpt.isSome ∧ extraSgChains st.sgMap dstOpt + e.idx.size ≤ w then 1 else 0) =
    oldSubgroups st + dstOpt.toList.length
  hbv01_cnt : activeBv01Count st' = activeBv01Count st
  hbv10_cnt : activeBv10Count st' = activeBv10Count st
  hfree : dynFreeBlocks st' = dynFreeBlocks st

/-- Unfolding bridge equating one iteration of `drainSgIntoVer` with `drainInsertStep`. -/
private theorem drainSgIntoVer_unfold_step {w : ℕ} {sgId v' fuel : ℕ} {st : DynBlockState w}
    {dstOpt : Option ℕ} {e : SubgroupEntry w} {s : Fin w} {B_u : ℕ}
    (hsg : st.sgMap sgId = some e) (hfm : e.idx.findMax = some (s, B_u)) :
    let step := drainInsertStep v' (deleteFromSg st sgId s) dstOpt B_u (e.partner s)
    drainSgIntoVer sgId v' (fuel + 1) st dstOpt =
      if e.idx.size = 1 then (step.1, step.2, 1)
      else
        let r := drainSgIntoVer sgId v' fuel step.1 step.2
        (r.1, r.2.1, r.2.2 + 1) := by
  cases dstOpt with
  | none =>
    dsimp only; rw [drainSgIntoVer_succ]
    rw [hsg]; dsimp only; rw [hfm]; dsimp only
    simp only [drainInsertStep_eq, drainPickDst_eq]
    cases (SubgroupEntry.empty w v').insertChain B_u (e.partner s) with
    | none => rfl
    | some p => rcases p with ⟨_, de1⟩; rfl
  | some did =>
    dsimp only; rw [drainSgIntoVer_succ]
    rw [hsg]; dsimp only; rw [hfm]; dsimp only
    simp only [drainInsertStep_eq, drainPickDst_eq]
    cases (deleteFromSg st sgId s).sgMap did with
    | none =>
      dsimp only
      cases (SubgroupEntry.empty w v').insertChain B_u (e.partner s) with
      | none => rfl
      | some p => rcases p with ⟨_, de1⟩; rfl
    | some de =>
      dsimp only
      cases de.insertChain B_u (e.partner s) with
      | none => rfl
      | some p => rcases p with ⟨_, de1⟩; rfl

/-- Complete specification of `drainSgIntoVer sgId v' fuel st dstOpt` when `e.idx.size < w`
and every chain in `sgId` is live in version `v`. -/
theorem drainSgIntoVer_spec {w maxBu v v' fuel : ℕ} {dstOpt : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu dstOpt v')
    (hv_lt : v < st.vCur) (hv'_le : v' ≤ v)
    {sgId : ℕ} {e : SubgroupEntry w}
    (hmem_v : sgId ∈ st.verSgs v) (hsg : st.sgMap sgId = some e)
    (hsz_lt : e.idx.size < w) (hfuel : e.idx.size ≤ fuel)
    (hlive_all : ∀ (s : Fin w) B_u, e.idx.vals s = some B_u → isChainLive st v B_u = true) :
    let r := drainSgIntoVer sgId v' fuel st dstOpt
    DrainSgPost w maxBu v v' st dstOpt sgId e r.1 r.2.1 r.2.2 := by
  induction fuel generalizing st dstOpt e with
  | zero =>
    have hpos := (sgStore_entry_info h hsg).2.1
    omega
  | succ fuel ih =>
    have he_info := (h.hver_sgs v hv_lt).2 sgId hmem_v
    obtain ⟨e', he', he_inv, he_ver, he_pos⟩ := he_info
    rw [hsg] at he'; cases he'
    have hfm_ne : e.idx.findMax ≠ none := by
      intro hnone
      have := (DynamicSubgroup.findMax_none_iff_size_zero he_inv.1).mp hnone
      omega
    cases hfm : e.idx.findMax with
    | none => exact absurd hfm hfm_ne
    | some p =>
      rcases p with ⟨s, B_u⟩
      have hval : e.idx.vals s = some B_u := ((DynamicSubgroup.findMax_spec he_inv.1).2 s B_u hfm).1
      have hlive_u : isChainLive st v B_u = true := hlive_all s B_u hval
      obtain ⟨dstId, ns, dstE1, hs⟩ :=
        drainSgIntoVer_one_step h hv_lt hv'_le hmem_v hsg hval hlive_u
      set st1 := deleteFromSg st sgId s
      set step := drainInsertStep v' st1 dstOpt B_u (e.partner s)
      set st2 := step.1
      set dstOpt2 := step.2
      have hbody := drainSgIntoVer_unfold_step (fuel := fuel) (v' := v') (dstOpt := dstOpt) hsg hfm
      dsimp only at hbody
      change drainSgIntoVer sgId v' (fuel + 1) st dstOpt =
          if e.idx.size = 1 then (st2, dstOpt2, 1)
          else
            let r := drainSgIntoVer sgId v' fuel st2 dstOpt2
            (r.1, r.2.1, r.2.2 + 1) at hbody
      rw [hbody]
      by_cases hsz1 : e.idx.size = 1
      · simp only [hsz1, ↓reduceIte]
        have huniq_s : ∀ s0 bu0, e.idx.vals s0 = some bu0 → s0 = s := by
          intro s0 bu0 hv0
          by_contra hne
          have hge2 : 2 ≤ e.idx.size := by
            rw [DynamicSubgroup.size_eq_card he_inv.1]
            have hsub : ({s, s0} : Finset (Fin w)) ⊆
                Finset.univ.filter fun t => (e.idx.vals t).isSome := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases ht with rfl | rfl <;> simp [hval, hv0]
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hne)] at hc; exact hc
          omega
        have hlt_w_add : extraSgChains st.sgMap dstOpt + 1 ≤ w := by
          cases hdo : dstOpt with
          | none => simp [extraSgChains_eq]; have := h.hw13; omega
          | some did =>
            obtain ⟨_, de, hde, _, _, _, hlt⟩ := h.hextra did hdo
            simp [extraSgChains_eq, hde]; omega
        refine
          { hinv := hs.hinv, hfull := hs.hfull, hN := hs.hN, ht := hs.ht, hinit := hs.hinit,
            huc := hs.huc, hbb := hs.hbb, hbe := hs.hbe, hbv01 := hs.hbv01, hbv10 := hs.hbv10,
            hvd := hs.hvd, hvc := hs.hvc, hcf := hs.hcf, hlat := hs.hlat, hmem := hs.hpur,
            hm_eq := hsz1.symm,
            hvs_other := hs.hvs_other,
            hvs_v_ne := fun hne => by simpa [hsz1] using hs.hvs_v_ne hne,
            hvs_v'_sub := fun id hid => by
              rw [hs.hvs_v'_eq] at hid; dsimp only at hid
              have hbase : ∀ x, x ∈ (if v = v' ∧ e.idx.size = 1 then
                  listEraseOne sgId (st.verSgs v') else st.verSgs v') →
                  x ∈ st.verSgs v' ∧ x ≠ sgId := by
                intro x hx
                by_cases hvv : v = v'
                · subst hvv; simp only [hsz1, and_self, ↓reduceIte] at hx
                  exact (listEraseOne_mem_iff (verSgs_nodup h hv_lt)).mp hx
                · simp only [hvv, false_and, ↓reduceIte] at hx
                  refine ⟨hx, fun heq => ?_⟩
                  subst heq; exact verSgs_disj h (by omega) hv_lt (Ne.symm hvv) hmem_v hx
              by_cases hw : dstE1.idx.size = w
              · simp only [hw, ↓reduceIte] at hid
                rcases List.mem_cons.mp hid with rfl | hid
                · right; refine ⟨dstE1, hs.hsg_dst, hs.hE1_ver, fun s' bu' hv' => ?_⟩
                  rcases hs.hE1_chains s' bu' hv' with ⟨_, rfl, _⟩ | ⟨did, de, hdo, hde0, hdv, _⟩
                  · exact Or.inl ⟨s, hval⟩
                  · exact Or.inr ⟨did, de, s', hdo, hde0, hdv⟩
                · exact Or.inl (hbase id hid)
              · simp only [hw, ↓reduceIte] at hid
                exact Or.inl (hbase id hid),
            hvs_v'_keep := fun id hid hne => by
              have hne_d := hs.hdst_not_v' id hid hne
              refine ⟨?_, hs.hsg_other id hne hne_d⟩
              rw [hs.hvs_v'_eq]; dsimp only
              have hmem_b : id ∈ (if v = v' ∧ e.idx.size = 1 then
                  listEraseOne sgId (st.verSgs v') else st.verSgs v') := by
                by_cases hvv : v = v'
                · subst hvv; simp only [hsz1, and_self, ↓reduceIte]
                  exact (listEraseOne_mem_iff (verSgs_nodup h hv_lt)).mpr ⟨hid, hne⟩
                · simp only [hvv, false_and, ↓reduceIte]; exact hid
              by_cases hw : dstE1.idx.size = w
              · simp only [hw, ↓reduceIte]; exact List.mem_cons_of_mem _ hmem_b
              · simp only [hw, ↓reduceIte]; exact hmem_b,
            hsg_other_ver := fun id e0 hsg0 hid hnd =>
              (hs.hsg_other id hid (hs.hdst_ne_other id e0 hsg0 hid hnd)).trans hsg0,
            hdst'_chains := fun did de s' bu' hdo' hde' hv' => by
              rw [hs.hdstOpt'_eq] at hdo'
              split_ifs at hdo'
              simp only [Option.some.injEq] at hdo'; subst hdo'
              rw [hs.hsg_dst] at hde'; cases hde'
              rcases hs.hE1_chains s' bu' hv' with ⟨_, rfl, _⟩ | ⟨d0, de0, hdo0, hde0, hdv, _⟩
              · exact Or.inl ⟨s, hval⟩
              · exact Or.inr ⟨d0, de0, s', hdo0, hde0, hdv⟩,
            hpl_wf := hs.hpl_wf,
            hchain_fwd := fun id0 e0 s0 bu0 hsg0 hv0 => by
              obtain ⟨id1, e1, s1, h1, h2, h3, h4⟩ := hs.hfwd id0 e0 s0 bu0 hsg0 hv0
              refine ⟨id1, e1, s1, h1, h2, h3, ?_⟩
              rw [h4]
              by_cases hid : id0 = sgId
              · subst hid; rw [hsg] at hsg0; cases hsg0
                simp [huniq_s s0 bu0 hv0]
              · simp [hid],
            hchain_bwd := fun id1 e1 s1 bu1 hsg1 hv1 => by
              obtain ⟨id0, e0, s0, h1, h2, h3, h4⟩ := hs.hbwd id1 e1 s1 bu1 hsg1 hv1
              refine ⟨id0, e0, s0, h1, h2, h3, ?_⟩
              rw [h4]
              by_cases hid : id0 = sgId
              · subst hid; rw [hsg] at h1; cases h1
                simp [huniq_s s0 bu1 h2]
              · simp [hid],
            heff_chains := hs.heff_chains,
            heff_gold := by simpa [hsz1] using hs.heff_gold,
            heff_miss := by
              have hm := hs.heff_miss
              simp only [hsz1, hlt_w_add, and_true, show ¬(1 < 1) by omega, false_and,
                ↓reduceIte, Nat.add_zero] at hm ⊢
              simpa [and_comm] using hm,
            hdst'_sz := by simpa [hsz1] using hs.hdst'_sz,
            hdst'_some := by simpa [hsz1] using hs.hdst'_some,
            hold_cnt := by
              have ho := hs.hold_cnt
              simp only [hsz1, hlt_w_add, and_true, show ¬(1 < 1) by omega, false_and,
                ↓reduceIte, Nat.add_zero] at ho ⊢
              simpa [and_comm] using ho,
            hbv01_cnt := hs.hbv01_cnt, hbv10_cnt := hs.hbv10_cnt, hfree := hs.hfree }
      · simp only [hsz1, ↓reduceIte]
        have hgt1 : 1 < e.idx.size := by omega
        obtain ⟨hdst_ne_sg, hsg2_self, hmem_v2⟩ := hs.hgt1 hgt1
        set e2 := e.deleteChain s
        have hdel_e := SubgroupEntry.deleteChain_spec he_inv (s := s) (by simp [hval])
        have he2_sz : e2.idx.size = e.idx.size - 1 := hdel_e.2.2.1
        have hlive2 : ∀ (s' : Fin w) B_u', e2.idx.vals s' = some B_u' →
            isChainLive st2 v B_u' = true := by
          intro s' B_u' hv'
          rw [hdel_e.2.2.2.1] at hv'
          have hne : s' ≠ s := fun heq => by subst heq; simp at hv'
          rw [Function.update_of_ne hne] at hv'
          simp only [isChainLive_eq]; rw [hs.hvc, hs.hvd]
          exact hlive_all s' B_u' hv'
        have hrec := ih hs.hinv (by rw [hs.hvc]; exact hv_lt)
          hmem_v2 hsg2_self (by omega) (by omega) hlive2
        set r := drainSgIntoVer sgId v' fuel st2 dstOpt2
        have hrec_e_src : ∀ (s0 : Fin w) bu0, e2.idx.vals s0 = some bu0 →
            ∃ s1, e.idx.vals s1 = some bu0 := fun s0 bu0 hv0 => by
          rw [hdel_e.2.2.2.1] at hv0
          have hne : s0 ≠ s := fun heq => by subst heq; simp at hv0
          rw [Function.update_of_ne hne] at hv0; exact ⟨s0, hv0⟩
        have hdst2_src : ∀ did2 de2 (s0 : Fin w) bu0, dstOpt2 = some did2 →
            st2.sgMap did2 = some de2 → de2.idx.vals s0 = some bu0 →
            (∃ s1, e.idx.vals s1 = some bu0) ∨
            (∃ did0 de0 s1, dstOpt = some did0 ∧ st.sgMap did0 = some de0 ∧
              de0.idx.vals s1 = some bu0) := by
          intro did2 de2 s0 bu0 hdo2 hde2 hv0
          rw [hs.hdstOpt'_eq] at hdo2; split_ifs at hdo2
          simp only [Option.some.injEq] at hdo2; subst hdo2
          rw [hs.hsg_dst] at hde2; cases hde2
          rcases hs.hE1_chains s0 bu0 hv0 with ⟨_, rfl, _⟩ | ⟨did0, de0, hdo0, hde0, hdv, _⟩
          · exact Or.inl ⟨s, hval⟩
          · exact Or.inr ⟨did0, de0, s0, hdo0, hde0, hdv⟩
        refine
          { hinv := hrec.hinv, hfull := hrec.hfull.trans hs.hfull, hN := hrec.hN.trans hs.hN,
            ht := hrec.ht.trans hs.ht, hinit := hrec.hinit.trans hs.hinit,
            huc := hrec.huc.trans hs.huc, hbb := hrec.hbb.trans hs.hbb,
            hbe := hrec.hbe.trans hs.hbe, hbv01 := hrec.hbv01.trans hs.hbv01,
            hbv10 := hrec.hbv10.trans hs.hbv10, hvd := hrec.hvd.trans hs.hvd,
            hvc := hrec.hvc.trans hs.hvc, hcf := hrec.hcf.trans hs.hcf,
            hlat := hrec.hlat.trans hs.hlat, hmem := hs.hpur.trans hrec.hmem,
            hm_eq := by have := hrec.hm_eq; omega,
            hvs_other := fun u huv huv' =>
              (hrec.hvs_other u huv huv').trans (hs.hvs_other u huv huv'),
            hvs_v_ne := fun hne => by
              rw [hrec.hvs_v_ne hne, hs.hvs_v_ne hne]; simp [hsz1],
            hvs_v'_sub := fun id hid => by
              rcases hrec.hvs_v'_sub id hid with ⟨hm2, hne⟩ | ⟨e', he', hv', hch'⟩
              · rw [hs.hvs_v'_eq] at hm2; dsimp only at hm2
                simp only [hsz1, and_false, ↓reduceIte] at hm2
                split_ifs at hm2 with hw
                · rcases List.mem_cons.mp hm2 with hid_eq | hm0
                  · subst id; right
                    have hkeep_dst : r.1.sgMap dstId = some dstE1 := by
                      refine hrec.hsg_other_ver dstId dstE1 hs.hsg_dst hdst_ne_sg ?_
                      rw [hs.hdstOpt'_eq]; simp [hw]
                    refine ⟨dstE1, hkeep_dst, hs.hE1_ver, fun s' bu' hv0 => ?_⟩
                    rcases hs.hE1_chains s' bu' hv0 with
                        ⟨_, rfl, _⟩ | ⟨did0, de0, hdo0, hde0, hdv, _⟩
                    · exact Or.inl ⟨s, hval⟩
                    · exact Or.inr ⟨did0, de0, s', hdo0, hde0, hdv⟩
                  · exact Or.inl ⟨hm0, hne⟩
                · exact Or.inl ⟨hm2, hne⟩
              · right; refine ⟨e', he', hv', fun s' bu' hv0 => ?_⟩
                rcases hch' s' bu' hv0 with ⟨s0, hv0'⟩ | ⟨did2, de2, s0, hdo2, hde2, hv0'⟩
                · exact Or.inl (hrec_e_src s0 bu' hv0')
                · exact hdst2_src did2 de2 s0 bu' hdo2 hde2 hv0',
            hvs_v'_keep := fun id hid hne => by
              have hne_d := hs.hdst_not_v' id hid hne
              have hm2 : id ∈ st2.verSgs v' := by
                rw [hs.hvs_v'_eq]; dsimp only; simp only [hsz1, and_false, ↓reduceIte]
                split_ifs
                · exact List.mem_cons_of_mem _ hid
                · exact hid
              obtain ⟨hmr, hsgr⟩ := hrec.hvs_v'_keep id hm2 hne
              exact ⟨hmr, hsgr.trans (hs.hsg_other id hne hne_d)⟩,
            hsg_other_ver := fun id e0 hsg0 hid hnd => by
              have hne_d := hs.hdst_ne_other id e0 hsg0 hid hnd
              have hsg2_id : st2.sgMap id = some e0 := (hs.hsg_other id hid hne_d).trans hsg0
              have hnd2 : dstOpt2 ≠ some id := by
                rw [hs.hdstOpt'_eq]; split_ifs
                · simp
                · intro heq; simp only [Option.some.injEq] at heq; exact hne_d heq.symm
              exact hrec.hsg_other_ver id e0 hsg2_id hid hnd2,
            hdst'_chains := fun did de s' bu' hdo' hde' hv' => by
              rcases hrec.hdst'_chains did de s' bu' hdo' hde' hv' with
                  ⟨s0, hv0⟩ | ⟨did2, de2, s0, hdo2, hde2, hv0⟩
              · exact Or.inl (hrec_e_src s0 bu' hv0)
              · exact hdst2_src did2 de2 s0 bu' hdo2 hde2 hv0,
            hpl_wf := fun hpl => hrec.hpl_wf (hs.hpl_wf hpl),
            hchain_fwd := fun id0 e0 s0 bu0 hsg0 hv0 => by
              obtain ⟨id1, e1, s1, hsg1, hv1, hp1, hver1⟩ := hs.hfwd id0 e0 s0 bu0 hsg0 hv0
              obtain ⟨id2, e2', s2, hsg2, hv2, hp2, hver2⟩ :=
                hrec.hchain_fwd id1 e1 s1 bu0 hsg1 hv1
              refine ⟨id2, e2', s2, hsg2, hv2, hp2.trans hp1, ?_⟩
              rw [hver2, hver1]
              by_cases h1 : id1 = sgId
              · subst id1
                have hid0 : id0 = sgId := by
                  rw [hsg2_self] at hsg1; cases hsg1
                  obtain ⟨id0', e0', s0', hsg0', hv0', hp0', _⟩ :=
                    hs.hbwd sgId e2 s1 bu0 hsg2_self hv1
                  have heq0 := (h.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.2.1 id0' e0' s0' bu0 hsg0' hv0'
                    (hp0'.symm.trans hp1)
                  rw [hdel_e.2.2.2.1] at hv1
                  have hs1_ne : s1 ≠ s := fun heq => by subst heq; simp at hv1
                  rw [Function.update_of_ne hs1_ne] at hv1
                  have heq0' := (h.hwf id0' e0' s0' bu0 hsg0' hv0').2.2.2.2.1 sgId e s1 bu0 hsg hv1
                    (by rw [← hdel_e.2.2.2.2, hp0'])
                  exact heq0.1.symm.trans heq0'.1.symm
                simp [hid0]
              · simp only [h1, ↓reduceIte]
                by_cases hid0 : id0 = sgId
                · subst id0
                  by_cases hs0 : s0 = s
                  · simp [hs0]
                  · rw [hsg] at hsg0; cases hsg0
                    have hv_e2 : e2.idx.vals s0 = some bu0 := by
                      rw [hdel_e.2.2.2.1, Function.update_of_ne hs0]; exact hv0
                    have hu := (hs.hinv.hwf sgId e2 s0 bu0 hsg2_self hv_e2).2.2.2.2.1
                      id1 e1 s1 bu0 hsg1 hv1 (hp1.trans (by rw [hdel_e.2.2.2.2]))
                    exact absurd hu.1 h1
                · simp [hid0],
            hchain_bwd := fun id2 e2' s2 bu2 hsg2 hv2 => by
              obtain ⟨id1, e1, s1, hsg1, hv1, hp2, hver2⟩ :=
                hrec.hchain_bwd id2 e2' s2 bu2 hsg2 hv2
              obtain ⟨id0, e0, s0, hsg0, hv0, hp1, hver1⟩ := hs.hbwd id1 e1 s1 bu2 hsg1 hv1
              refine ⟨id0, e0, s0, hsg0, hv0, hp2.trans hp1, ?_⟩
              rw [hver2, hver1]
              by_cases h1 : id1 = sgId
              · subst id1
                rw [hsg2_self] at hsg1; cases hsg1
                rw [hdel_e.2.2.2.1] at hv1
                have hs1_ne : s1 ≠ s := fun heq => by subst heq; simp at hv1
                rw [Function.update_of_ne hs1_ne] at hv1
                have hu := (h.hwf id0 e0 s0 bu2 hsg0 hv0).2.2.2.2.1 sgId e s1 bu2 hsg hv1
                  (by rw [← hdel_e.2.2.2.2, hp1])
                simp [hu.1.symm]
              · simp only [h1, ↓reduceIte]
                by_cases hid0 : id0 = sgId
                · subst id0
                  by_cases hs0 : s0 = s
                  · simp [hs0]
                  · rw [hsg] at hsg0; cases hsg0
                    have hv_e2 : e2.idx.vals s0 = some bu2 := by
                      rw [hdel_e.2.2.2.1, Function.update_of_ne hs0]; exact hv0
                    have hu := (hs.hinv.hwf sgId e2 s0 bu2 hsg2_self hv_e2).2.2.2.2.1
                      id1 e1 s1 bu2 hsg1 hv1 (hp1.trans (by rw [hdel_e.2.2.2.2]))
                    exact absurd hu.1 h1
                · simp [hid0],
            heff_chains := hrec.heff_chains.trans hs.heff_chains,
            heff_gold := by
              have hg1 := hrec.heff_gold
              have hg0 := hs.heff_gold
              have hmul : (v - v') * e.idx.size = (v - v') * e2.idx.size + (v - v') := by
                rw [he2_sz]; cases h_sz : e.idx.size with
                | zero => omega
                | succ k => simp [Nat.mul_succ]
              omega,
            heff_miss := by
              have hm_rec := hrec.heff_miss
              have hm0 := hs.heff_miss
              rw [hs.hdst'_sz] at hm_rec
              have hd_lt : extraSgChains st.sgMap dstOpt < w := by
                cases hdo : dstOpt with
                | none => simp [extraSgChains_eq]; have := h.hw13; omega
                | some did =>
                  obtain ⟨_, de, hde, _, _, _, hlt⟩ := h.hextra did hdo
                  simp [extraSgChains_eq, hde]; omega
              by_cases hdo_s : dstOpt.isSome
              · have hnot_n : dstOpt.isNone = false := by cases dstOpt <;> simp at hdo_s ⊢
                simp only [hsz1, hnot_n, Bool.false_eq_true, false_and, and_false, ↓reduceIte,
                  Nat.add_zero] at hm0
                by_cases hsum_le : extraSgChains st.sgMap dstOpt + e.idx.size ≤ w
                · have hmod : (extraSgChains st.sgMap dstOpt + 1) % w =
                      extraSgChains st.sgMap dstOpt + 1 := Nat.mod_eq_of_lt (by omega)
                  have hd2_s : dstOpt2.isSome = true := by rw [hs.hdst'_some, hmod]; omega
                  have hcond_rec : dstOpt2.isSome = true ∧
                      (extraSgChains st.sgMap dstOpt + 1) % w + e2.idx.size ≤ w :=
                    ⟨hd2_s, by rw [hmod]; omega⟩
                  simp only [hcond_rec, and_self, ↓reduceIte] at hm_rec
                  simp only [hdo_s, hsum_le, and_self, ↓reduceIte]
                  omega
                · by_cases hhit : extraSgChains st.sgMap dstOpt + 1 = w
                  · have hmod : (extraSgChains st.sgMap dstOpt + 1) % w = 0 := by simp [hhit]
                    have hd2_n : dstOpt2.isSome = false := by
                      cases h2 : dstOpt2.isSome with
                      | false => rfl
                      | true => exact absurd (hs.hdst'_some.mp h2) (by simp [hmod])
                    simp only [hd2_n, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
                      at hm_rec
                    simp only [hdo_s, hsum_le, and_false, ↓reduceIte, Nat.add_zero]
                    omega
                  · have hmod : (extraSgChains st.sgMap dstOpt + 1) % w =
                        extraSgChains st.sgMap dstOpt + 1 := Nat.mod_eq_of_lt (by omega)
                    have hnot_rec : ¬(dstOpt2.isSome = true ∧
                        (extraSgChains st.sgMap dstOpt + 1) % w + e2.idx.size ≤ w) := by
                      rw [hmod]; omega
                    simp only [hnot_rec, ↓reduceIte, Nat.add_zero] at hm_rec
                    simp only [hdo_s, hsum_le, and_false, ↓reduceIte, Nat.add_zero]
                    omega
              · have hdo_n : dstOpt = none := by cases dstOpt <;> simp at hdo_s ⊢
                have h0 : extraSgChains st.sgMap dstOpt = 0 := by rw [hdo_n]; rfl
                have hmod : (extraSgChains st.sgMap dstOpt + 1) % w = 1 := by
                  rw [h0]; exact Nat.mod_eq_of_lt (by have := h.hw13; omega)
                have hd2_s : dstOpt2.isSome = true := by rw [hs.hdst'_some, hmod]; omega
                have hcond_rec : dstOpt2.isSome = true ∧
                    (extraSgChains st.sgMap dstOpt + 1) % w + e2.idx.size ≤ w :=
                  ⟨hd2_s, by rw [hmod]; omega⟩
                simp only [hcond_rec, and_self, ↓reduceIte] at hm_rec
                simp only [hdo_n, Option.isSome_none, Bool.false_eq_true, Option.isNone_none,
                  hgt1, hsz1, and_self, false_and, ↓reduceIte, Nat.add_zero] at hm0 ⊢
                omega,
            hdst'_sz := by
              rw [hrec.hdst'_sz, hs.hdst'_sz, Nat.mod_add_mod]
              congr 1; omega,
            hdst'_some := by
              rw [hrec.hdst'_some, hs.hdst'_sz, Nat.mod_add_mod]
              rw [show extraSgChains st.sgMap dstOpt + 1 + e2.idx.size =
                extraSgChains st.sgMap dstOpt + e.idx.size by omega],
            hold_cnt := by
              have ho_rec := hrec.hold_cnt
              have ho0 := hs.hold_cnt
              rw [hs.hdst'_sz] at ho_rec
              have hd_lt : extraSgChains st.sgMap dstOpt < w := by
                cases hdo : dstOpt with
                | none => simp [extraSgChains_eq]; have := h.hw13; omega
                | some did =>
                  obtain ⟨_, de, hde, _, _, _, hlt⟩ := h.hextra did hdo
                  simp [extraSgChains_eq, hde]; omega
              by_cases hdo_s : dstOpt.isSome
              · have hnot_n : dstOpt.isNone = false := by cases dstOpt <;> simp at hdo_s ⊢
                simp only [hsz1, hnot_n, Bool.false_eq_true, false_and, and_false, ↓reduceIte,
                  Nat.add_zero] at ho0
                by_cases hsum_le : extraSgChains st.sgMap dstOpt + e.idx.size ≤ w
                · have hmod : (extraSgChains st.sgMap dstOpt + 1) % w =
                      extraSgChains st.sgMap dstOpt + 1 := Nat.mod_eq_of_lt (by omega)
                  have hd2_s : dstOpt2.isSome = true := by rw [hs.hdst'_some, hmod]; omega
                  have hcond_rec : dstOpt2.isSome = true ∧
                      (extraSgChains st.sgMap dstOpt + 1) % w + e2.idx.size ≤ w :=
                    ⟨hd2_s, by rw [hmod]; omega⟩
                  simp only [hcond_rec, and_self, ↓reduceIte] at ho_rec
                  simp only [hdo_s, hsum_le, and_self, ↓reduceIte]
                  omega
                · by_cases hhit : extraSgChains st.sgMap dstOpt + 1 = w
                  · have hmod : (extraSgChains st.sgMap dstOpt + 1) % w = 0 := by simp [hhit]
                    have hd2_n : dstOpt2.isSome = false := by
                      cases h2 : dstOpt2.isSome with
                      | false => rfl
                      | true => exact absurd (hs.hdst'_some.mp h2) (by simp [hmod])
                    simp only [hd2_n, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
                      at ho_rec
                    simp only [hdo_s, hsum_le, and_false, ↓reduceIte, Nat.add_zero]
                    omega
                  · have hmod : (extraSgChains st.sgMap dstOpt + 1) % w =
                        extraSgChains st.sgMap dstOpt + 1 := Nat.mod_eq_of_lt (by omega)
                    have hnot_rec : ¬(dstOpt2.isSome = true ∧
                        (extraSgChains st.sgMap dstOpt + 1) % w + e2.idx.size ≤ w) := by
                      rw [hmod]; omega
                    simp only [hnot_rec, ↓reduceIte, Nat.add_zero] at ho_rec
                    simp only [hdo_s, hsum_le, and_false, ↓reduceIte, Nat.add_zero]
                    omega
              · have hdo_n : dstOpt = none := by cases dstOpt <;> simp at hdo_s ⊢
                have h0 : extraSgChains st.sgMap dstOpt = 0 := by rw [hdo_n]; rfl
                have hmod : (extraSgChains st.sgMap dstOpt + 1) % w = 1 := by
                  rw [h0]; exact Nat.mod_eq_of_lt (by have := h.hw13; omega)
                have hd2_s : dstOpt2.isSome = true := by rw [hs.hdst'_some, hmod]; omega
                have hcond_rec : dstOpt2.isSome = true ∧
                    (extraSgChains st.sgMap dstOpt + 1) % w + e2.idx.size ≤ w :=
                  ⟨hd2_s, by rw [hmod]; omega⟩
                simp only [hcond_rec, and_self, ↓reduceIte] at ho_rec
                simp only [hdo_n, Option.isSome_none, Bool.false_eq_true, Option.isNone_none,
                  hgt1, hsz1, and_self, false_and, ↓reduceIte, Nat.add_zero] at ho0 ⊢
                omega,
            hbv01_cnt := hrec.hbv01_cnt.trans hs.hbv01_cnt,
            hbv10_cnt := hrec.hbv10_cnt.trans hs.hbv10_cnt,
            hfree := hrec.hfree.trans hs.hfree }

/-- **1-Bit Half-Full Potential Drop for `drainSgIntoVer`**: whenever `dstOpt = some did` and
`2 * e.idx.size < w`, draining `sgId` into `dstOpt` drops `purPotNoGold` by at least `20 * w - 1`
(paying for `1 + e.idx.size < w` with huge slack). -/
theorem drainSgIntoVer_pot_drop {w maxBu v v' : ℕ} {did : ℕ}
    {st st' : DynBlockState w} {dstOpt' : Option ℕ} {sgId m : ℕ} {e : SubgroupEntry w}
    (h : SgStoreInv w st maxBu (some did) v')
    (hsmall : 2 * e.idx.size < w)
    (hd : DrainSgPost w maxBu v v' st (some did) sgId e st' dstOpt' m) :
    purPotNoGold w st' dstOpt' + (1 + m) ≤ purPotNoGold w st (some did) := by
  have hw13 := h.hw13
  obtain ⟨_, de, hde, _, _, hde_pos, hde_lt⟩ := h.hextra did rfl
  have hk1 : extraSgChains st.sgMap (some did) = de.idx.size := by simp [extraSgChains_eq, hde]
  have hflag_eq : ∀ (stX : DynBlockState w) (opt : Option ℕ),
      (∀ d, opt = some d → ∃ e', stX.sgMap d = some e' ∧ 0 < e'.idx.size) →
      dstHalfFlag stX opt = if w / 2 < extraSgChains stX.sgMap opt then 20 * w else 0 := by
    intro stX opt hopt
    cases opt with
    | none => simp [dstHalfFlag_eq, extraSgChains_eq]
    | some d =>
      obtain ⟨e', he', _⟩ := hopt d rfl
      simp [dstHalfFlag_eq, extraSgChains_eq, he']
  have hflag0 : dstHalfFlag st (some did) = if w / 2 < de.idx.size then 20 * w else 0 := by
    simp [dstHalfFlag_eq, hde]
  have hflag1 : dstHalfFlag st' dstOpt' =
      if w / 2 < (de.idx.size + e.idx.size) % w then 20 * w else 0 := by
    rw [hflag_eq st' dstOpt' (fun d hd' => let ⟨_, e', he', _, _, hpos, _⟩ := hd.hinv.hextra d hd'
      ⟨e', he', hpos⟩), hd.hdst'_sz, hk1]
  have hmiss := hd.heff_miss
  rw [hk1] at hmiss
  have hm_eq := hd.hm_eq
  simp only [purPotNoGold_eq]
  rw [hd.hbv10_cnt, hd.heff_chains, hd.hvc, hd.hvd, hflag0, hflag1]
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  by_cases hle : de.idx.size + e.idx.size ≤ w
  · simp only [Option.isSome_some, hle, and_self, ↓reduceIte] at hmiss
    have hnone_le : (if dstOpt'.isNone then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hf1_le : (if w / 2 < (de.idx.size + e.idx.size) % w then 20 * w else 0) ≤ 20 * w := by
      split_ifs <;> omega
    omega
  · simp only [Option.isSome_some, hle, and_false, ↓reduceIte, Nat.add_zero] at hmiss
    have hmod : (de.idx.size + e.idx.size) % w = de.idx.size + e.idx.size - w := by
      have h1 : de.idx.size + e.idx.size = w + (de.idx.size + e.idx.size - w) := by omega
      conv_lhs => rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hk1_hi : w / 2 < de.idx.size := by omega
    have hk'_lo : ¬(w / 2 < (de.idx.size + e.idx.size) % w) := by rw [hmod]; omega
    have hnone_f : dstOpt'.isNone = false := by
      have hs : dstOpt'.isSome = true := hd.hdst'_some.mpr (by rw [hk1, hmod]; omega)
      cases dstOpt' <;> simp at hs ⊢
    simp only [hk1_hi, hk'_lo, hnone_f, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega

end Papers.arxiv_1803_09675
