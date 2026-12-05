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

public import Papers.arxiv_1803_09675.DynamicBlockBitvec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Mode `chain` Core Invariant, Window Alignment, and Drain Finalization

This module factors out the Mode-`chain` core representation invariant `ChainCoreRep` (matching
`DynBlockRep` in Mode `chain` without the outer drain inequality, so intermediate sweep steps can
maintain it cleanly), proves reusable Mode-`chain` read and lookup lemmas, establishes the
algebraic large-free-block drain closure `drain_of_large_free`, and proves full specifications for
`alignBvToWindow` and `finalizeDrainIfEmpty`.

## Main definitions

* `ChainCoreRep`: Mode-`chain` structural invariant without `hchain_drain`.

## Main results

* `chainCoreRep_of_rep`, `rep_of_chainCoreRep`, `drain_of_large_free`.
* `alignBvToWindow_core_spec`: aligns `[bvBase, bvEnd)` to `[threshold, numBlocks)` preserving
  `ChainCoreRep`, logical reads, free blocks, and potential.
* `finalizeDrainIfEmpty_spec`: transitions cleanly from Mode `chain` to Mode `bitvec` once all
  subgroups in `S` have been drained.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Mode `chain` Core Representation `ChainCoreRep` -/

/-- Mode-`chain` structural invariant matching `DynBlockRep` except without `hchain_drain`, so
internal subgroup sweeps (`cleanOldChains`, `drainChainsToBv10`, `acquireFreshWritten`,
`purifyState`) can preserve it step by step. -/
structure ChainCoreRep (w : ℕ) (mb : DynBlockModel) (st : DynBlockState w) : Prop where
  hN : st.numBlocks = mb.numBlocks
  hinit : st.initVal = mb.initVal
  hinit_bd : st.initVal < 2 ^ w
  hfull : st.fullInit = false
  huc : st.useChain = true
  ht_lt : st.threshold < st.numBlocks
  hN_bd : st.numBlocks * dynBlockLayout.b < 2 ^ w
  hmem_bd : ∀ a, st.mem a < 2 ^ w
  hread : ∀ i < st.numBlocks * dynBlockLayout.b, (dynBlockRead st i).1 = mb.val i
  hbv_win :
    st.bvBase ≤ st.threshold ∧ st.bvBase ≤ st.bvEnd ∧ st.bvEnd ≤ st.numBlocks ∧
    st.bvEnd - st.bvBase ≤ 64 * w ∧
    (∀ k, st.bvEnd - st.bvBase ≤ k → st.bv01.testBit k = false ∧ st.bv10.testBit k = false)
  hbv01_birth :
    ∃ birth : ℕ → ℕ,
      (∀ B, st.threshold ≤ B → B < st.bvEnd → st.bv01.testBit (B - st.bvBase) = true →
        birth B + 2 ≤ st.threshold ∧ B < birth B + 64 * w) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv01.testBit (B₁ - st.bvBase) = true →
        st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv01.testBit (B₂ - st.bvBase) = true →
        B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁)
  hbv10_wf :
    (∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd → st.bv10.testBit (B_u - st.bvBase) = true →
      st.bv01.testBit (B_u - st.bvBase) = false ∧
      let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
      B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
    (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv10.testBit (B₁ - st.bvBase) = true →
      st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv10.testBit (B₂ - st.bvBase) = true →
      st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)
  hchain_ver :
    ∃ bounds : List ℕ,
      VerDictRep 3 w bounds st.verDict ∧ bounds.length = st.vCur ∧ st.vCur < 2 * w ∧
      (∀ v (hv : v < bounds.length), bounds[v]'hv ≤ st.numBlocks) ∧
      (∀ v₁ v₂ (h1 : v₁ < v₂) (h2 : v₂ < bounds.length), bounds[v₁]'(by omega) ≤ bounds[v₂]'h2)
  hchain_inv :
    (allActiveSgIds st).Nodup ∧
    (∀ id, id ∈ allActiveSgIds st ↔ (st.sgMap id).isSome) ∧
    st.freeSgIds.Nodup ∧
    (∀ id ∈ st.freeSgIds, id ∉ allActiveSgIds st ∧ id < st.nextSgId) ∧
    (∀ id ∈ allActiveSgIds st, id < st.nextSgId) ∧
    st.nextSgId = sgTotalCount st + st.freeSgIds.length ∧
    st.nextSgId < 2 ^ w ∧
    (∀ v, st.vCur ≤ v → st.verSgs v = []) ∧
    (∀ v, st.vCur < v → st.verChainCnt v = 0) ∧
    (∀ v < st.vCur, st.verChainCnt v = sgListChains st.sgMap (st.verSgs v) ∧
      ∀ id ∈ st.verSgs v, ∃ e, st.sgMap id = some e ∧ e.Inv ∧ e.ver = v ∧ 0 < e.idx.size) ∧
    st.verChainCnt st.vCur = curChains st ∧
    (∀ id ∈ st.curFull, ∃ e, st.sgMap id = some e ∧ e.Inv ∧ e.ver = st.vCur ∧ e.idx.size = w) ∧
    (∀ lid, st.latestSg = some lid →
      ∃ e, st.sgMap lid = some e ∧ e.Inv ∧ e.ver = st.vCur ∧ 0 < e.idx.size ∧ e.idx.size < w)
  hchain_wf :
    (∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
      let B_w := e.partner s
      B_w < st.threshold ∧
      st.mem (dynSgIdAddr B_w) = sgId ∧
      st.mem (dynSlotAddr B_w) = s.val ∧
      (∀ B_u', st.threshold ≤ B_u' → B_u' < st.bvEnd →
        st.bv10.testBit (B_u' - st.bvBase) = true →
        st.mem (dynBlockLayout.ptrAddr B_u') ≠ B_w) ∧
      (∀ sgId' e' (s' : Fin w) B_u', st.sgMap sgId' = some e' → e'.idx.vals s' = some B_u' →
        e'.partner s' = B_w → sgId' = sgId ∧ s' = s) ∧
      (isChainLive st e.ver B_u = true →
        st.threshold ≤ B_u ∧ B_u < st.numBlocks ∧
        st.mem (dynBlockLayout.ptrAddr B_w) = B_u ∧
        st.mem (dynBlockLayout.ptrAddr B_u) = B_w ∧
        (st.bvBase ≤ B_u → B_u < st.bvEnd →
          st.bv01.testBit (B_u - st.bvBase) = false ∧
          st.bv10.testBit (B_u - st.bvBase) = false) ∧
        (∀ sgId' e' (s' : Fin w), st.sgMap sgId' = some e' → e'.idx.vals s' = some B_u →
          isChainLive st e'.ver B_u = true → sgId' = sgId ∧ s' = s)))

theorem chainCoreRep_of_rep {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) : ChainCoreRep w mb st := by
  have hv := hrep.hchain_ver hc
  exact
    { hN := hrep.hN, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd,
      hfull := hv.1, huc := hc, ht_lt := hv.2.1, hN_bd := hrep.hN_bd, hmem_bd := hrep.hmem_bd,
      hread := hrep.hread, hbv_win := hrep.hbv_win hv.1, hbv01_birth := hrep.hbv01_birth hv.1,
      hbv10_wf := hrep.hbv10_wf hv.1, hchain_ver := hv.2.2, hchain_inv := hrep.hchain_inv hc,
      hchain_wf := hrep.hchain_wf hc }

theorem rep_of_chainCoreRep {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st)
    (hdrain : 4 * oldDrainQ st ≤ dynFreeBlocks st ∧
      oldDrainQ st + curChains st + 216 * w ≤ 8 * dynFreeBlocks st) :
    DynBlockRep w mb st where
  hN := h.hN
  hinit := h.hinit
  hinit_bd := h.hinit_bd
  ht_le := le_of_lt h.ht_lt
  hN_bd := h.hN_bd
  hmem_bd := h.hmem_bd
  hread := h.hread
  hmode_full := fun hf => by rw [h.hfull] at hf; simp at hf
  hmode_bv := fun _ hnc => by rw [h.huc] at hnc; simp at hnc
  hbv_win := fun _ => h.hbv_win
  hbv01_birth := fun _ => h.hbv01_birth
  hbv10_wf := fun _ => h.hbv10_wf
  hchain_ver := fun _ => ⟨h.hfull, h.ht_lt, h.hchain_ver⟩
  hchain_inv := fun _ => h.hchain_inv
  hchain_wf := fun _ => h.hchain_wf
  hchain_drain := fun _ => hdrain

theorem chainCore_w_ge {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) : 13 ≤ w := by
  have hpos : 0 < st.numBlocks := by have := h.ht_lt; omega
  have hlt : 4096 < 2 ^ w := by
    have h1 := h.hN_bd
    rw [dynBlockLayout_b] at h1
    have : 1 * 4096 ≤ st.numBlocks * 4096 := Nat.mul_le_mul_right 4096 hpos
    omega
  by_contra hlt13
  have hpow : 2 ^ w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
  have h4096 : 2 ^ 12 = 4096 := by decide
  omega

theorem chainCore_activeBv01Count_le {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) : activeBv01Count st ≤ 32 * w := by
  obtain ⟨hbt, _, _, _, _⟩ := h.hbv_win
  obtain ⟨birth, hbr, hsep⟩ := h.hbv01_birth
  simp only [activeBv01Count_eq]
  rw [bvPopcount_eq_card]
  set S := (Finset.range (st.bvEnd - st.threshold)).filter fun k =>
    (st.bv01 >>> (st.threshold - st.bvBase)).testBit k = true
  have hbit : ∀ k ∈ S, st.threshold ≤ st.threshold + k ∧ st.threshold + k < st.bvEnd ∧
      st.bv01.testBit ((st.threshold + k) - st.bvBase) = true := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range, bv_shiftRight_testBit] at hk
    refine ⟨by omega, by omega, ?_⟩
    rw [show st.threshold + k - st.bvBase = k + (st.threshold - st.bvBase) by omega]
    exact hk.2
  let f : ℕ → ℕ := fun k => (st.threshold - 2 - birth (st.threshold + k)) / 2
  have hmaps : Set.MapsTo f ↑S ↑(Finset.range (32 * w)) := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := hbit k (Finset.mem_coe.mp hk)
    obtain ⟨hb1, hb2⟩ := hbr (st.threshold + k) h1 h2 h3
    simp only [Finset.mem_coe, Finset.mem_range, f]; omega
  have hinj : Set.InjOn f ↑S := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    obtain ⟨h1a, h1b, h1c⟩ := hbit k₁ (Finset.mem_coe.mp hk₁)
    obtain ⟨h2a, h2b, h2c⟩ := hbit k₂ (Finset.mem_coe.mp hk₂)
    obtain ⟨hb1, _⟩ := hbr (st.threshold + k₁) h1a h1b h1c
    obtain ⟨hb2, _⟩ := hbr (st.threshold + k₂) h2a h2b h2c
    by_contra hne
    rcases hsep (st.threshold + k₁) (st.threshold + k₂) h1a h1b h1c h2a h2b h2c (by omega) with
      hs | hs <;> (dsimp only [f] at hfeq; omega)
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

theorem chainCore_curChains_le_freeBlocks {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) : curChains st ≤ dynFreeBlocks st := by
  have hinv := h.hchain_inv
  have hwf := h.hchain_wf
  obtain ⟨hbt, _, hbeN, _, _⟩ := h.hbv_win
  set Fset := (Finset.range (st.numBlocks - st.threshold)).filter fun k =>
    ¬(st.threshold + k < st.bvEnd ∧ st.bv01.testBit (st.threshold + k - st.bvBase) = true)
  have hFcard : Fset.card = dynFreeBlocks st := by
    simp only [dynFreeBlocks_eq, activeBv01Count_eq]
    rw [bvPopcount_eq_card]
    set Bset := (Finset.range (st.numBlocks - st.threshold)).filter fun k =>
      st.threshold + k < st.bvEnd ∧ st.bv01.testBit (st.threshold + k - st.bvBase) = true
    have hBcard : Bset.card =
        ((Finset.range (st.bvEnd - st.threshold)).filter fun k =>
          (st.bv01 >>> (st.threshold - st.bvBase)).testBit k = true).card := by
      congr 1; ext k
      simp only [Bset, Finset.mem_filter, Finset.mem_range, bv_shiftRight_testBit]
      constructor
      · rintro ⟨_, hlt, htb⟩
        refine ⟨by omega, ?_⟩
        rw [show k + (st.threshold - st.bvBase) = st.threshold + k - st.bvBase by omega]
        exact htb
      · rintro ⟨hlt, htb⟩
        refine ⟨by omega, by omega, ?_⟩
        rw [show st.threshold + k - st.bvBase = k + (st.threshold - st.bvBase) by omega]
        exact htb
    have hcomp : Bset.card + Fset.card = st.numBlocks - st.threshold := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      have hunion : Bset ∪ Fset = Finset.range (st.numBlocks - st.threshold) := by
        ext k
        simp only [Bset, Fset, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h1 | h1) <;> exact h1.1
        · intro hk
          by_cases hp : st.threshold + k < st.bvEnd ∧
              st.bv01.testBit (st.threshold + k - st.bvBase) = true
          · exact Or.inl ⟨hk, hp⟩
          · exact Or.inr ⟨hk, hp⟩
      rw [hunion, Finset.card_range]
    omega
  set curIds := st.curFull ++ st.latestSg.toList
  have hcur_nd : curIds.Nodup := by
    have hnd := hinv.1
    simp only [allActiveSgIds_eq] at hnd
    rw [List.append_assoc] at hnd
    exact (List.nodup_append.mp hnd).2.1
  have hcur_chains : curChains st = sgListChains st.sgMap curIds := by
    unfold curIds; simp only [curChains_eq]
    have haux : ∀ l₁ l₂ : List ℕ,
        sgListChains st.sgMap (l₁ ++ l₂) = sgListChains st.sgMap l₁ + sgListChains st.sgMap l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons a r ih => simp [ih, Nat.add_assoc]
    rw [haux]
    cases st.latestSg <;> simp
  set Ppred : ℕ × Fin w → Bool := fun p =>
    match st.sgMap p.1 with | none => false | some e => (e.idx.vals p.2).isSome
  set Pset := (curIds.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true
  have hPcard : Pset.card = sgListChains st.sgMap curIds := by
    have hmem_cur : ∀ id ∈ curIds, ∃ e, st.sgMap id = some e ∧ e.Inv := by
      intro id hid
      simp only [curIds, List.mem_append] at hid
      rcases hid with hcf | hlat
      · obtain ⟨e, he, hi, _, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.1 id hcf
        exact ⟨e, he, hi⟩
      · cases hls : st.latestSg with
        | none => rw [hls] at hlat; simp at hlat
        | some lid =>
          rw [hls] at hlat; simp only [Option.toList_some, List.mem_singleton] at hlat
          subst hlat
          obtain ⟨e, he, hi, _, _, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2 id hls
          exact ⟨e, he, hi⟩
    have hsum : ∀ (l : List ℕ), l.Nodup → (∀ id ∈ l, ∃ e, st.sgMap id = some e ∧ e.Inv) →
        ((l.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true).card =
          sgListChains st.sgMap l := by
      intro l hnd hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
        obtain ⟨e, he, hi⟩ := hl a (by simp)
        have hrest := ih hnd' (fun id hid => hl id (by simp [hid]))
        set A := ((Finset.univ : Finset (Fin w)).filter fun s => (e.idx.vals s).isSome).image
          (Prod.mk a)
        set B := (rest.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true
        have hunion : (((a :: rest).toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter
            fun p => Ppred p = true) = A ∪ B := by
          ext ⟨x, s⟩
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
            List.mem_toFinset, List.mem_cons, Finset.mem_univ, and_true, Finset.mem_image,
            Prod.mk.injEq, Ppred]
          constructor
          · rintro ⟨rfl | hx, hp⟩
            · left; rw [he] at hp; exact ⟨s, ⟨trivial, hp⟩, rfl, rfl⟩
            · right; exact ⟨hx, hp⟩
          · rintro (⟨s', hs', rfl, rfl⟩ | ⟨hx, hp⟩)
            · exact ⟨Or.inl rfl, by rw [he]; exact hs'.2⟩
            · exact ⟨Or.inr hx, hp⟩
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro ⟨x, s⟩ hxA hxB
          simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
            List.mem_toFinset, Prod.mk.injEq] at hxA hxB
          obtain ⟨_, _, rfl, _⟩ := hxA
          exact han hxB.1.1
        rw [hunion, Finset.card_union_of_disjoint hdisj, hrest]
        simp only [sgListChains_cons, he]
        congr 1
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        exact (DynamicSubgroup.size_eq_card hi.1).symm
    exact hsum curIds hcur_nd hmem_cur
  let g : ℕ × Fin w → ℕ := fun p =>
    match st.sgMap p.1 with | none => 0 | some e => (e.idx.vals p.2).getD 0 - st.threshold
  have hver_cur : ∀ p ∈ Pset, ∃ e B_u, st.sgMap p.1 = some e ∧ e.ver = st.vCur ∧
      e.idx.vals p.2 = some B_u := by
    intro ⟨id, s⟩ hp
    simp only [Pset, Ppred, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
      Finset.mem_univ, and_true] at hp
    have hev : ∃ e, st.sgMap id = some e ∧ e.ver = st.vCur := by
      simp only [curIds, List.mem_append] at hp
      rcases hp.1 with hcf | hlat
      · obtain ⟨e, he, _, hv, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.1 id hcf
        exact ⟨e, he, hv⟩
      · cases hls : st.latestSg with
        | none => rw [hls] at hlat; simp at hlat
        | some lid =>
          rw [hls] at hlat; simp only [Option.toList_some, List.mem_singleton] at hlat
          subst hlat
          obtain ⟨e, he, _, hv, _, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2 id hls
          exact ⟨e, he, hv⟩
    obtain ⟨e, he, hv⟩ := hev
    have hsome := hp.2
    rw [he] at hsome; dsimp only at hsome
    cases hval : e.idx.vals s with
    | none => rw [hval] at hsome; simp at hsome
    | some B_u => exact ⟨e, B_u, he, hv, hval⟩
  have hmaps : Set.MapsTo g ↑Pset ↑Fset := by
    intro p hp
    obtain ⟨e, B_u, he, hv, hval⟩ := hver_cur p (Finset.mem_coe.mp hp)
    have hlive : isChainLive st e.ver B_u = true := by simp [isChainLive_eq, hv]
    obtain ⟨htB, hBN, _, _, hnbv, _⟩ := (hwf p.1 e p.2 B_u he hval).2.2.2.2.2 hlive
    simp only [Finset.mem_coe, Fset, Finset.mem_filter, Finset.mem_range, g, he, hval,
      Option.getD_some]
    refine ⟨by omega, ?_⟩
    rintro ⟨hlt, htb⟩
    rw [show st.threshold + (B_u - st.threshold) = B_u by omega] at hlt htb
    exact Bool.false_ne_true ((hnbv (by omega) hlt).1.symm.trans htb)
  have hinj : Set.InjOn g ↑Pset := by
    intro p₁ hp₁ p₂ hp₂ hgeq
    obtain ⟨e₁, B₁, he₁, hv₁, hval₁⟩ := hver_cur p₁ (Finset.mem_coe.mp hp₁)
    obtain ⟨e₂, B₂, he₂, hv₂, hval₂⟩ := hver_cur p₂ (Finset.mem_coe.mp hp₂)
    have hlive₁ : isChainLive st e₁.ver B₁ = true := by simp [isChainLive_eq, hv₁]
    have hlive₂ : isChainLive st e₂.ver B₂ = true := by simp [isChainLive_eq, hv₂]
    have htB₁ := ((hwf p₁.1 e₁ p₁.2 B₁ he₁ hval₁).2.2.2.2.2 hlive₁).1
    have htB₂ := ((hwf p₂.1 e₂ p₂.2 B₂ he₂ hval₂).2.2.2.2.2 hlive₂).1
    have hBeq : B₁ = B₂ := by
      dsimp only [g] at hgeq
      rw [he₁, he₂] at hgeq; dsimp only at hgeq
      rw [hval₁, hval₂] at hgeq; simp only [Option.getD_some] at hgeq; omega
    subst hBeq
    have huniq := ((hwf p₁.1 e₁ p₁.2 B₁ he₁ hval₁).2.2.2.2.2 hlive₁).2.2.2.2.2
      p₂.1 e₂ p₂.2 he₂ hval₂ hlive₂
    exact Prod.ext huniq.1.symm huniq.2.symm
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [hPcard, hFcard, ← hcur_chains] at hcard
  exact hcard

/-- Exact algebraic drain-closure lemma: whenever `4 * oldDrainQ ≤ dynFreeBlocks` and
`32 * w ≤ dynFreeBlocks`, `ChainCoreRep` automatically satisfies the full `hchain_drain`
invariant (since `4 * (oldDrainQ + curChains + 216 * w) ≤ (1 + 4 + 27) * dynFreeBlocks`). -/
theorem drain_of_large_free {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st)
    (h1 : 4 * oldDrainQ st ≤ dynFreeBlocks st)
    (h2 : 32 * w ≤ dynFreeBlocks st) :
    4 * oldDrainQ st ≤ dynFreeBlocks st ∧
    oldDrainQ st + curChains st + 216 * w ≤ 8 * dynFreeBlocks st := by
  have hcur := chainCore_curChains_le_freeBlocks h
  exact ⟨h1, by omega⟩

/-! ## Section 2: Mode-`chain` Lookup & Explicit Read Evaluators -/

theorem chainCore_isBv10Written_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) (B_w : ℕ) :
    isBv10Written st B_w = true ↔
      ∃ B_u, st.threshold ≤ B_u ∧ B_u < st.bvEnd ∧
        st.bv10.testBit (B_u - st.bvBase) = true ∧
        st.mem (dynBlockLayout.ptrAddr B_u) = B_w := by
  obtain ⟨hbt, _, _, _, _⟩ := h.hbv_win
  obtain ⟨hwf1, _⟩ := h.hbv10_wf
  simp only [isBv10Written_eq]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, htBu, _, hBuEnd, hbit, hback⟩
    exact ⟨st.mem (dynBlockLayout.ptrAddr B_w), htBu, hBuEnd, hbit, hback⟩
  · rintro ⟨B_u, htBu, hBuEnd, hbit, hptr⟩
    obtain ⟨_, hlt, hback⟩ := hwf1 B_u htBu hBuEnd hbit
    rw [hptr] at hlt hback
    rw [hback]
    exact ⟨hlt, htBu, by omega, hBuEnd, hbit, hptr⟩

theorem chainCore_lookupSgWritten_some_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) (B_w sgId : ℕ) (s : Fin w) (e : SubgroupEntry w) (B_u : ℕ) :
    lookupSgWritten st B_w = some (sgId, s, e, B_u) ↔
      st.sgMap sgId = some e ∧ e.idx.vals s = some B_u ∧ e.partner s = B_w := by
  have hwf := h.hchain_wf
  simp only [lookupSgWritten_eq]
  constructor
  · intro hm
    split_ifs at hm with h1 hs
    cases hsg : st.sgMap (st.mem (dynSgIdAddr B_w)) with
    | none => rw [hsg] at hm; simp at hm
    | some e0 =>
      rw [hsg] at hm; dsimp only at hm
      cases hv : e0.idx.vals ⟨st.mem (dynSlotAddr B_w), hs⟩ with
      | none => rw [hv] at hm; simp at hm
      | some bu0 =>
        rw [hv] at hm; dsimp only at hm
        split_ifs at hm with hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        exact ⟨hsg, hv, hp⟩
  · rintro ⟨hsg, hv, hp⟩
    obtain ⟨hlt, hsgAddr, hslAddr, _⟩ := hwf sgId e s B_u hsg hv
    rw [hp] at hlt hsgAddr hslAddr
    have h1 : st.useChain = true ∧ B_w < st.threshold := ⟨h.huc, hlt⟩
    have hs : st.mem (dynSlotAddr B_w) < w := by rw [hslAddr]; exact s.isLt
    simp only [h1, and_self, ↓reduceIte, hs, ↓reduceDIte, hsgAddr, hsg]
    have hfin : (⟨st.mem (dynSlotAddr B_w), hs⟩ : Fin w) = s := Fin.ext hslAddr
    rw [hfin, hv, hp]; simp

theorem chainCore_lookupSgWritten_none_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) (B_w : ℕ) :
    lookupSgWritten st B_w = none ↔
      ∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
        e.partner s ≠ B_w := by
  constructor
  · intro hnone sgId e s B_u hsg hv hp
    have hsome := (chainCore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hv, hp⟩
    rw [hnone] at hsome; simp at hsome
  · intro hall
    cases hm : lookupSgWritten st B_w with
    | none => rfl
    | some val =>
      rcases val with ⟨sgId, s, e, B_u⟩
      obtain ⟨hsg, hv, hp⟩ := (chainCore_lookupSgWritten_some_iff h B_w sgId s e B_u).mp hm
      exact absurd hp (hall sgId e s B_u hsg hv)

theorem chainCore_lookupSgUnwritten_some_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) (B_u sgId : ℕ) (s : Fin w) (e : SubgroupEntry w) (B_w : ℕ) :
    lookupSgUnwritten st B_u = some (sgId, s, e, B_w) ↔
      st.sgMap sgId = some e ∧ e.idx.vals s = some B_u ∧ e.partner s = B_w ∧
      isChainLive st e.ver B_u = true := by
  have hwf := h.hchain_wf
  simp only [lookupSgUnwritten_eq]
  constructor
  · intro hm
    split_ifs at hm with h1 h2
    cases hlw : lookupSgWritten st (st.mem (dynBlockLayout.ptrAddr B_u)) with
    | none => rw [hlw] at hm; simp at hm
    | some val =>
      rcases val with ⟨sgId0, s0, e0, bu0⟩
      rw [hlw] at hm; dsimp only at hm
      split_ifs at hm with h3
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨hsg, hv, hp⟩ :=
        (chainCore_lookupSgWritten_some_iff h _ sgId0 s0 e0 bu0).mp hlw
      rw [h3.1] at hv
      exact ⟨hsg, hv, hp, h3.2⟩
  · rintro ⟨hsg, hv, hp, hlive⟩
    have hw := hwf sgId e s B_u hsg hv
    have hBwlt : B_w < st.threshold := by rw [← hp]; exact hw.1
    obtain ⟨htBu, hBuN, hptrW, hptrU, _, _⟩ := hw.2.2.2.2.2 hlive
    rw [hp] at hptrW hptrU
    have h1 : st.useChain = true ∧ st.threshold ≤ B_u ∧ B_u < st.numBlocks := ⟨h.huc, htBu, hBuN⟩
    simp only [h1, and_self, ↓reduceIte, hptrU]
    have h2 : B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u := ⟨hBwlt, hptrW⟩
    simp only [h2, and_self, ↓reduceIte]
    rw [(chainCore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hv, hp⟩]
    simp [hlive]

theorem chainCore_lookupSgUnwritten_none_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) (B_u : ℕ) :
    lookupSgUnwritten st B_u = none ↔
      ∀ sgId e (s : Fin w), st.sgMap sgId = some e → e.idx.vals s = some B_u →
        isChainLive st e.ver B_u = false := by
  constructor
  · intro hnone sgId e s hsg hv
    cases hl : isChainLive st e.ver B_u with
    | false => rfl
    | true =>
      have hsome := (chainCore_lookupSgUnwritten_some_iff h B_u sgId s e (e.partner s)).mpr
        ⟨hsg, hv, rfl, hl⟩
      rw [hnone] at hsome; simp at hsome
  · intro hall
    cases hm : lookupSgUnwritten st B_u with
    | none => rfl
    | some val =>
      rcases val with ⟨sgId, s, e, B_w⟩
      obtain ⟨hsg, hv, _, hl⟩ := (chainCore_lookupSgUnwritten_some_iff h B_u sgId s e B_w).mp hm
      exact absurd hl (by rw [hall sgId e s hsg hv]; decide)

theorem chainRead_lt_bv10 {w : ℕ} (st : DynBlockState w) {i : ℕ}
    (hfull : st.fullInit = false) (hBt : i / dynBlockLayout.b < st.threshold)
    (h10 : isBv10Written st (i / dynBlockLayout.b) = true) :
    (dynBlockRead st i).1 = st.initVal := by
  simp only [dynBlockRead_eq]; simp [hfull, hBt, h10]

theorem chainRead_lt_sg {w : ℕ} (st : DynBlockState w) {i sgId B_u : ℕ} {s : Fin w}
    {e : SubgroupEntry w} (hfull : st.fullInit = false)
    (hBt : i / dynBlockLayout.b < st.threshold)
    (h10 : isBv10Written st (i / dynBlockLayout.b) = false)
    (hsg : lookupSgWritten st (i / dynBlockLayout.b) = some (sgId, s, e, B_u)) :
    (dynBlockRead st i).1 = st.initVal := by
  simp only [dynBlockRead_eq]; simp [hfull, hBt, h10, hsg]

theorem chainRead_lt_plain {w : ℕ} (st : DynBlockState w) {i : ℕ}
    (hfull : st.fullInit = false) (hBt : i / dynBlockLayout.b < st.threshold)
    (h10 : isBv10Written st (i / dynBlockLayout.b) = false)
    (hsg : lookupSgWritten st (i / dynBlockLayout.b) = none) :
    (dynBlockRead st i).1 = st.mem i := by
  simp only [dynBlockRead_eq]; simp [hfull, hBt, h10, hsg]

theorem chainRead_ge_bv01 {w : ℕ} (st : DynBlockState w) {i : ℕ}
    (hfull : st.fullInit = false) (hge : st.threshold ≤ i / dynBlockLayout.b)
    (h1 : st.bvBase ≤ i / dynBlockLayout.b) (h2 : i / dynBlockLayout.b < st.bvEnd)
    (h01 : st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true) :
    (dynBlockRead st i).1 = st.mem i := by
  simp only [dynBlockRead_eq]
  have hnot : ¬(i / dynBlockLayout.b < st.threshold) := by omega
  simp [hfull, hnot, h1, h2, h01]

theorem chainRead_ge_bv10 {w : ℕ} (st : DynBlockState w) {i : ℕ}
    (hfull : st.fullInit = false) (hge : st.threshold ≤ i / dynBlockLayout.b)
    (h1 : st.bvBase ≤ i / dynBlockLayout.b) (h2 : i / dynBlockLayout.b < st.bvEnd)
    (h01 : st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = false)
    (h10 : st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true) :
    (dynBlockRead st i).1 =
      st.mem (dynBlockLayout.chainedDataAddr
        (st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)))
        (i / dynBlockLayout.b) (i % dynBlockLayout.b)) := by
  simp only [dynBlockRead_eq]
  have hnot : ¬(i / dynBlockLayout.b < st.threshold) := by omega
  simp [hfull, hnot, h1, h2, h01, h10]

theorem chainRead_ge_sg {w : ℕ} (st : DynBlockState w) {i sgId B_w : ℕ} {s : Fin w}
    {e : SubgroupEntry w} (hfull : st.fullInit = false)
    (hge : st.threshold ≤ i / dynBlockLayout.b)
    (hn01 : ¬(st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
      st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true))
    (hn10 : ¬(st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
      st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true))
    (hsg : lookupSgUnwritten st (i / dynBlockLayout.b) = some (sgId, s, e, B_w)) :
    (dynBlockRead st i).1 =
      st.mem (dynBlockLayout.chainedDataAddr B_w
        (i / dynBlockLayout.b) (i % dynBlockLayout.b)) := by
  simp only [dynBlockRead_eq]
  have hnot : ¬(i / dynBlockLayout.b < st.threshold) := by omega
  simp [hfull, hnot, hn01, hn10, hsg]

theorem chainRead_ge_00 {w : ℕ} (st : DynBlockState w) {i : ℕ}
    (hfull : st.fullInit = false) (hge : st.threshold ≤ i / dynBlockLayout.b)
    (hn01 : ¬(st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
      st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true))
    (hn10 : ¬(st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
      st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true))
    (hsg : lookupSgUnwritten st (i / dynBlockLayout.b) = none) :
    (dynBlockRead st i).1 = st.initVal := by
  simp only [dynBlockRead_eq]
  have hnot : ¬(i / dynBlockLayout.b < st.threshold) := by omega
  simp [hfull, hnot, hn01, hn10, hsg]

/-! ## Section 3: `alignBvToWindow` Specification -/

theorem testBit_and_mask_sub_one (x n k : ℕ) :
    (x &&& ((1 <<< n) - 1)).testBit k = (decide (k < n) && x.testBit k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, bv_trunc_testBit]
  by_cases hkn : k < n <;> simp [hkn]

theorem alignBvToWindow_bv01_testBit {w : ℕ} (st : DynBlockState w) (k : ℕ) :
    (alignBvToWindow st).bv01.testBit k =
      (decide (k < st.bvEnd - st.threshold) &&
        st.bv01.testBit (k + (st.threshold - st.bvBase))) := by
  simp only [alignBvToWindow_eq]
  split_ifs with hle
  · have hsub : st.bvEnd - st.threshold = 0 := by omega
    simp [hsub]
  · dsimp only
    rw [testBit_and_mask_sub_one, bv_shiftRight_testBit]

theorem alignBvToWindow_bv10_testBit {w : ℕ} (st : DynBlockState w) (k : ℕ) :
    (alignBvToWindow st).bv10.testBit k =
      (decide (k < st.bvEnd - st.threshold) &&
        st.bv10.testBit (k + (st.threshold - st.bvBase))) := by
  simp only [alignBvToWindow_eq]
  split_ifs with hle
  · have hsub : st.bvEnd - st.threshold = 0 := by omega
    simp [hsub]
  · dsimp only
    rw [testBit_and_mask_sub_one, bv_shiftRight_testBit]

theorem alignBvToWindow_active_bv01 {w : ℕ} (st : DynBlockState w)
    (hbt : st.bvBase ≤ st.threshold) (hbeN : st.bvEnd ≤ st.numBlocks) (B : ℕ)
    (htB : st.threshold ≤ B) :
    (B < (alignBvToWindow st).bvEnd ∧
      (alignBvToWindow st).bv01.testBit (B - (alignBvToWindow st).bvBase) = true) ↔
    (B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) = true) := by
  have hbase : (alignBvToWindow st).bvBase = st.threshold := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hend : (alignBvToWindow st).bvEnd = st.numBlocks := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  rw [hbase, hend, alignBvToWindow_bv01_testBit st]
  have heq : B - st.threshold + (st.threshold - st.bvBase) = B - st.bvBase := by omega
  rw [heq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hlt, htb⟩; exact ⟨by omega, htb⟩
  · rintro ⟨hlt, htb⟩; exact ⟨by omega, by omega, htb⟩

theorem alignBvToWindow_active_bv10 {w : ℕ} (st : DynBlockState w)
    (hbt : st.bvBase ≤ st.threshold) (hbeN : st.bvEnd ≤ st.numBlocks) (B : ℕ)
    (htB : st.threshold ≤ B) :
    (B < (alignBvToWindow st).bvEnd ∧
      (alignBvToWindow st).bv10.testBit (B - (alignBvToWindow st).bvBase) = true) ↔
    (B < st.bvEnd ∧ st.bv10.testBit (B - st.bvBase) = true) := by
  have hbase : (alignBvToWindow st).bvBase = st.threshold := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hend : (alignBvToWindow st).bvEnd = st.numBlocks := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  rw [hbase, hend, alignBvToWindow_bv10_testBit st]
  have heq : B - st.threshold + (st.threshold - st.bvBase) = B - st.bvBase := by omega
  rw [heq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hlt, htb⟩; exact ⟨by omega, htb⟩
  · rintro ⟨hlt, htb⟩; exact ⟨by omega, by omega, htb⟩

theorem alignBvToWindow_isBv10Written {w : ℕ} (st : DynBlockState w)
    (hbt : st.bvBase ≤ st.threshold) (hbeN : st.bvEnd ≤ st.numBlocks) (B_w : ℕ) :
    isBv10Written (alignBvToWindow st) B_w = isBv10Written st B_w := by
  have hmem : (alignBvToWindow st).mem = st.mem := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have ht : (alignBvToWindow st).threshold = st.threshold := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hbase : (alignBvToWindow st).bvBase = st.threshold := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  simp only [isBv10Written_eq]
  rw [hmem, ht, decide_eq_decide]
  set B_u := st.mem (dynBlockLayout.ptrAddr B_w)
  constructor <;> rintro ⟨h1, h2, _, h4, h5, h6⟩
  · obtain ⟨h4', h5'⟩ := (alignBvToWindow_active_bv10 st hbt hbeN B_u h2).mp ⟨h4, h5⟩
    exact ⟨h1, h2, by omega, h4', h5', h6⟩
  · obtain ⟨h4', h5'⟩ := (alignBvToWindow_active_bv10 st hbt hbeN B_u h2).mpr ⟨h4, h5⟩
    exact ⟨h1, h2, by rw [hbase]; exact h2, h4', h5', h6⟩

theorem alignBvToWindow_read {w : ℕ} (st : DynBlockState w)
    (hbt : st.bvBase ≤ st.threshold) (hbeN : st.bvEnd ≤ st.numBlocks) (i : ℕ) :
    (dynBlockRead (alignBvToWindow st) i).1 = (dynBlockRead st i).1 := by
  have hf : (alignBvToWindow st).fullInit = st.fullInit := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hm : (alignBvToWindow st).mem = st.mem := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have ht : (alignBvToWindow st).threshold = st.threshold := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hiv : (alignBvToWindow st).initVal = st.initVal := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hbase : (alignBvToWindow st).bvBase = st.threshold := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hlw : ∀ B_w, lookupSgWritten (alignBvToWindow st) B_w = lookupSgWritten st B_w :=
    fun _ => by simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hlu : ∀ B_u, lookupSgUnwritten (alignBvToWindow st) B_u = lookupSgUnwritten st B_u :=
    fun B_u => by simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  simp only [dynBlockRead_eq]
  rw [hf, hm, ht, hiv, alignBvToWindow_isBv10Written st hbt hbeN, hlw, hlu]
  by_cases hfi : st.fullInit = true
  · simp [hfi]
  · simp only [hfi]
    by_cases hBt : i / dynBlockLayout.b < st.threshold
    · simp [hBt]
    · simp only [hBt, ↓reduceIte]
      have hge : st.threshold ≤ i / dynBlockLayout.b := by omega
      have h01iff : ((alignBvToWindow st).bvBase ≤ i / dynBlockLayout.b ∧
            i / dynBlockLayout.b < (alignBvToWindow st).bvEnd ∧
            (alignBvToWindow st).bv01.testBit
              (i / dynBlockLayout.b - (alignBvToWindow st).bvBase) = true) ↔
          (st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
            st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true) := by
        constructor
        · rintro ⟨_, h2, h3⟩
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv01 st hbt hbeN _ hge).mp ⟨h2, h3⟩
          exact ⟨by omega, h2', h3'⟩
        · rintro ⟨_, h2, h3⟩
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv01 st hbt hbeN _ hge).mpr ⟨h2, h3⟩
          exact ⟨by rw [hbase]; exact hge, h2', h3'⟩
      have h10iff : ((alignBvToWindow st).bvBase ≤ i / dynBlockLayout.b ∧
            i / dynBlockLayout.b < (alignBvToWindow st).bvEnd ∧
            (alignBvToWindow st).bv10.testBit
              (i / dynBlockLayout.b - (alignBvToWindow st).bvBase) = true) ↔
          (st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
            st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true) := by
        constructor
        · rintro ⟨_, h2, h3⟩
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv10 st hbt hbeN _ hge).mp ⟨h2, h3⟩
          exact ⟨by omega, h2', h3'⟩
        · rintro ⟨_, h2, h3⟩
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv10 st hbt hbeN _ hge).mpr ⟨h2, h3⟩
          exact ⟨by rw [hbase]; exact hge, h2', h3'⟩
      by_cases h01 : st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
          st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true
      · simp [h01, h01iff.mpr h01]
      · have h01' : ¬((alignBvToWindow st).bvBase ≤ i / dynBlockLayout.b ∧
            i / dynBlockLayout.b < (alignBvToWindow st).bvEnd ∧
            (alignBvToWindow st).bv01.testBit
              (i / dynBlockLayout.b - (alignBvToWindow st).bvBase) = true) :=
          fun h => h01 (h01iff.mp h)
        simp only [h01, h01', ↓reduceIte]
        by_cases h10 : st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
            st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true
        · simp [h10, h10iff.mpr h10]
        · have h10' : ¬((alignBvToWindow st).bvBase ≤ i / dynBlockLayout.b ∧
              i / dynBlockLayout.b < (alignBvToWindow st).bvEnd ∧
              (alignBvToWindow st).bv10.testBit
                (i / dynBlockLayout.b - (alignBvToWindow st).bvBase) = true) :=
            fun h => h10 (h10iff.mp h)
          simp [h10, h10']

theorem alignBvToWindow_counts {w : ℕ} (st : DynBlockState w)
    (hbeN : st.bvEnd ≤ st.numBlocks) :
    activeBv01Count (alignBvToWindow st) = activeBv01Count st ∧
    activeBv10Count (alignBvToWindow st) = activeBv10Count st ∧
    dynFreeBlocks (alignBvToWindow st) = dynFreeBlocks st ∧
    dynBlockPot w (alignBvToWindow st) = dynBlockPot w st := by
  have hbase : (alignBvToWindow st).bvBase = st.threshold := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hend : (alignBvToWindow st).bvEnd = st.numBlocks := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have ht : (alignBvToWindow st).threshold = st.threshold := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hN : (alignBvToWindow st).numBlocks = st.numBlocks := by
    simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have haux : ∀ (f : DynBlockState w → ℕ),
      (∀ k, (f (alignBvToWindow st)).testBit k =
        (decide (k < st.bvEnd - st.threshold) &&
          (f st).testBit (k + (st.threshold - st.bvBase)))) →
      bvPopcount (f (alignBvToWindow st) >>> ((alignBvToWindow st).threshold -
        (alignBvToWindow st).bvBase)) ((alignBvToWindow st).bvEnd -
        (alignBvToWindow st).threshold) =
      bvPopcount (f st >>> (st.threshold - st.bvBase)) (st.bvEnd - st.threshold) := by
    intro f hf
    rw [ht, hbase, hend, Nat.sub_self, Nat.shiftRight_zero]
    have hsplit : st.numBlocks - st.threshold =
        (st.bvEnd - st.threshold) + (st.numBlocks - st.threshold - (st.bvEnd - st.threshold)) := by
      omega
    rw [hsplit, bvPopcount_add]
    have hlow : bvPopcount (f (alignBvToWindow st)) (st.bvEnd - st.threshold) =
        bvPopcount (f st >>> (st.threshold - st.bvBase)) (st.bvEnd - st.threshold) := by
      refine bvPopcount_congr fun k hk => ?_
      rw [hf k, bv_shiftRight_testBit]
      simp [hk]
    have hhi : bvPopcount (f (alignBvToWindow st) >>> (st.bvEnd - st.threshold))
        (st.numBlocks - st.threshold - (st.bvEnd - st.threshold)) = 0 := by
      rw [← bvPopcount_zero (st.numBlocks - st.threshold - (st.bvEnd - st.threshold))]
      refine bvPopcount_congr fun k _ => ?_
      rw [bv_shiftRight_testBit, hf, Nat.zero_testBit]
      have hge : ¬(k + (st.bvEnd - st.threshold) < st.bvEnd - st.threshold) := by omega
      simp [hge]
    rw [hlow, hhi, Nat.add_zero]
  have h01 : activeBv01Count (alignBvToWindow st) = activeBv01Count st :=
    haux (·.bv01) (alignBvToWindow_bv01_testBit st)
  have h10 : activeBv10Count (alignBvToWindow st) = activeBv10Count st :=
    haux (·.bv10) (alignBvToWindow_bv10_testBit st)
  have hfree : dynFreeBlocks (alignBvToWindow st) = dynFreeBlocks st := by
    simp only [dynFreeBlocks_eq]; rw [hN, ht, h01]
  have hpot : dynBlockPot w (alignBvToWindow st) = dynBlockPot w st := by
    have h1 : sgTotalChains (alignBvToWindow st) = sgTotalChains st := by
      simp only [alignBvToWindow_eq]; split_ifs <;> rfl
    have h2 : sgMissingSlots (alignBvToWindow st) = sgMissingSlots st := by
      simp only [alignBvToWindow_eq]; split_ifs <;> rfl
    have h3 : (alignBvToWindow st).vCur = st.vCur := by
      simp only [alignBvToWindow_eq]; split_ifs <;> rfl
    have h4 : sgGoldNum (alignBvToWindow st) = sgGoldNum st := by
      simp only [alignBvToWindow_eq]; split_ifs <;> rfl
    have h5 : (alignBvToWindow st).verDict = st.verDict := by
      simp only [alignBvToWindow_eq]; split_ifs <;> rfl
    simp only [dynBlockPot_eq]
    rw [h1, h10, h2, h3, h4, h5]
  exact ⟨h01, h10, hfree, hpot⟩

/-- Full specification of `alignBvToWindow` under `ChainCoreRep` whenever
`numBlocks - threshold ≤ 64 * w`. -/
theorem alignBvToWindow_core_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) (hwin : st.numBlocks - st.threshold ≤ 64 * w) :
    let st' := alignBvToWindow st
    ChainCoreRep w mb st' ∧
    st'.bvBase = st'.threshold ∧ st'.bvEnd = st'.numBlocks ∧
    st'.threshold = st.threshold ∧ st'.numBlocks = st.numBlocks ∧
    dynFreeBlocks st' = dynFreeBlocks st ∧
    dynBlockPot w st' = dynBlockPot w st ∧
    oldDrainQ st' = oldDrainQ st ∧ curChains st' = curChains st := by
  obtain ⟨hbt, _, hbeN, _, _⟩ := h.hbv_win
  set st' := alignBvToWindow st
  have hbase : st'.bvBase = st.threshold := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hend : st'.bvEnd = st.numBlocks := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hN : st'.numBlocks = st.numBlocks := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have ht : st'.threshold = st.threshold := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hmem : st'.mem = st.mem := by unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hf : st'.fullInit = st.fullInit := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have huc : st'.useChain = st.useChain := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hiv : st'.initVal = st.initVal := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hvd : st'.verDict = st.verDict := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hvc : st'.vCur = st.vCur := by unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hsg : st'.sgMap = st.sgMap := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hnx : st'.nextSgId = st.nextSgId := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hfr : st'.freeSgIds = st.freeSgIds := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hlat : st'.latestSg = st.latestSg := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hcf : st'.curFull = st.curFull := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hvs : st'.verSgs = st.verSgs := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hcnt : st'.verChainCnt = st.verChainCnt := by
    unfold st'; simp only [alignBvToWindow_eq]; split_ifs <;> rfl
  have hcore' : ChainCoreRep w mb st' :=
    { hN := hN.trans h.hN, hinit := hiv.trans h.hinit, hinit_bd := by rw [hiv]; exact h.hinit_bd,
      hfull := hf.trans h.hfull, huc := huc.trans h.huc,
      ht_lt := by rw [ht, hN]; exact h.ht_lt, hN_bd := by rw [hN]; exact h.hN_bd,
      hmem_bd := by rw [hmem]; exact h.hmem_bd,
      hread := fun i hi => by
        rw [alignBvToWindow_read st hbt hbeN i]; exact h.hread i (by rw [← hN]; exact hi),
      hbv_win := by
        rw [hbase, hend, ht, hN]
        refine ⟨le_rfl, le_of_lt h.ht_lt, le_rfl, hwin, fun k hk => ?_⟩
        rw [alignBvToWindow_bv01_testBit st, alignBvToWindow_bv10_testBit st]
        have hge : ¬(k < st.bvEnd - st.threshold) := by omega
        simp [hge],
      hbv01_birth := by
        obtain ⟨birth, hbr, hsep⟩ := h.hbv01_birth
        refine ⟨birth, fun B h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 hne => ?_⟩
        · rw [ht] at h1 ⊢
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv01 st hbt hbeN B h1).mp ⟨h2, h3⟩
          exact hbr B h1 h2' h3'
        · rw [ht] at h1 h4
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv01 st hbt hbeN B₁ h1).mp ⟨h2, h3⟩
          obtain ⟨h5', h6'⟩ := (alignBvToWindow_active_bv01 st hbt hbeN B₂ h4).mp ⟨h5, h6⟩
          exact hsep B₁ B₂ h1 h2' h3' h4 h5' h6' hne,
      hbv10_wf := by
        refine ⟨fun B_u h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
        · rw [ht] at h1 ⊢
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv10 st hbt hbeN B_u h1).mp ⟨h2, h3⟩
          obtain ⟨h01f, hlt, hbk⟩ := h.hbv10_wf.1 B_u h1 h2' h3'
          rw [hmem]
          refine ⟨?_, hlt, hbk⟩
          cases h01' : st'.bv01.testBit (B_u - st'.bvBase) with
          | false => rfl
          | true =>
            have := ((alignBvToWindow_active_bv01 st hbt hbeN B_u h1).mp ⟨h2, h01'⟩).2
            rw [h01f] at this; simp at this
        · rw [ht] at h1 h4; rw [hmem] at heq
          obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv10 st hbt hbeN B₁ h1).mp ⟨h2, h3⟩
          obtain ⟨h5', h6'⟩ := (alignBvToWindow_active_bv10 st hbt hbeN B₂ h4).mp ⟨h5, h6⟩
          exact h.hbv10_wf.2 B₁ B₂ h1 h2' h3' h4 h5' h6' heq,
      hchain_ver := by rw [hvd, hvc, hN]; exact h.hchain_ver,
      hchain_inv := by
        have h1 : allActiveSgIds st' = allActiveSgIds st := by
          simp only [allActiveSgIds_eq]; rw [hvc, hvs, hcf, hlat]
        have h2 : sgTotalCount st' = sgTotalCount st := by
          simp only [sgTotalCount_eq]; rw [hvc, hvs, hcf, hlat]
        have h3 : curChains st' = curChains st := by
          simp only [curChains_eq]; rw [hsg, hcf, hlat]
        rw [h1, h2, h3, hsg, hfr, hnx, hvc, hvs, hcnt, hcf, hlat]
        exact h.hchain_inv,
      hchain_wf := by
        intro sgId e s B_u hsg' hv'
        rw [hsg] at hsg'
        have hw := h.hchain_wf sgId e s B_u hsg' hv'
        have hlive_eq : isChainLive st' e.ver B_u = isChainLive st e.ver B_u := by
          simp only [isChainLive_eq]; rw [hvc, hvd]
        rw [ht, hmem, hsg, hlive_eq]
        refine ⟨hw.1, hw.2.1, hw.2.2.1, fun B_u' h1 h2 h3 => ?_, hw.2.2.2.2.1, fun hlive => ?_⟩
        · obtain ⟨h2', h3'⟩ := (alignBvToWindow_active_bv10 st hbt hbeN B_u' h1).mp ⟨h2, h3⟩
          exact hw.2.2.2.1 B_u' h1 h2' h3'
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hlive
          refine ⟨h1, by rw [hN]; exact h2, h3, h4, fun hb1 hb2 => ?_,
            fun sgId' e' s' hsg2 hv2 hl2 => ?_⟩
          · constructor
            · cases h01' : st'.bv01.testBit (B_u - st'.bvBase) with
              | false => rfl
              | true =>
                obtain ⟨hlt', htb'⟩ :=
                  (alignBvToWindow_active_bv01 st hbt hbeN B_u h1).mp ⟨hb2, h01'⟩
                have := (h5 (by omega) hlt').1
                rw [this] at htb'; simp at htb'
            · cases h10' : st'.bv10.testBit (B_u - st'.bvBase) with
              | false => rfl
              | true =>
                obtain ⟨hlt', htb'⟩ :=
                  (alignBvToWindow_active_bv10 st hbt hbeN B_u h1).mp ⟨hb2, h10'⟩
                have := (h5 (by omega) hlt').2
                rw [this] at htb'; simp at htb'
          · rw [show isChainLive st' e'.ver B_u = isChainLive st e'.ver B_u by
              simp only [isChainLive_eq]; rw [hvc, hvd]] at hl2
            exact h6 sgId' e' s' hsg2 hv2 hl2 }
  obtain ⟨_, _, hfree, hpot⟩ := alignBvToWindow_counts st hbeN
  have hod : oldDrainQ st' = oldDrainQ st := oldDrainQ_congr hvc hvs hsg
  have hcc : curChains st' = curChains st := by
    simp only [curChains_eq]; rw [hsg, hcf, hlat]
  exact ⟨hcore', by rw [hbase, ht], by rw [hend, hN], ht, hN, hfree, hpot, hod, hcc⟩

/-! ## Section 4: `finalizeDrainIfEmpty` Specification -/

/-- Specification of `finalizeDrainIfEmpty`: when `S` is completely empty and `[bvBase, bvEnd)`
already equals `[threshold, numBlocks)` with length `≤ 64 * w`, drops `M` and enters Mode `bitvec`
with `DynBlockRep` and non-increasing potential; otherwise leaves `st` unchanged with `S`
nonempty. -/
theorem finalizeDrainIfEmpty_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st)
    (hbb : st.bvBase = st.threshold) (hbe : st.bvEnd = st.numBlocks)
    (hwin : st.numBlocks - st.threshold ≤ 64 * w) :
    let st' := finalizeDrainIfEmpty st
    (st'.useChain = false ∧ DynBlockRep w mb st' ∧ dynBlockPot w st' ≤ dynBlockPot w st) ∨
    (st' = st ∧ 0 < sgTotalChains st) := by
  simp only [finalizeDrainIfEmpty_eq]
  by_cases hemp : st.latestSg.isNone ∧ st.curFull.isEmpty ∧
      (firstNonEmptyVer st.verSgs 0 st.vCur).isNone
  · left
    have hne_tN : st.threshold ≠ st.numBlocks := ne_of_lt h.ht_lt
    simp only [hemp, and_self, ↓reduceIte, hne_tN]
    set st' : DynBlockState w :=
      { st with
          useChain := false, verDict := VerDictState.empty 3 w, vCur := 0,
          sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
          curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
    have hall_none : ∀ id, st.sgMap id = none := by
      intro id
      cases hsg : st.sgMap id with
      | none => rfl
      | some e =>
        have hmem : id ∈ allActiveSgIds st := (h.hchain_inv.2.1 id).mpr (by simp [hsg])
        rw [mem_allActiveSgIds_iff] at hmem
        rcases hmem with ⟨v, hv, hvs⟩ | hcf | hlat
        · have hnil := (firstNonEmptyVer_none_iff st.verSgs 0 st.vCur).mp
            (Option.isNone_iff_eq_none.mp hemp.2.2) v (Nat.zero_le v) (by omega)
          rw [hnil] at hvs; simp at hvs
        · rw [List.isEmpty_iff.mp hemp.2.1] at hcf; simp at hcf
        · rw [Option.isNone_iff_eq_none.mp hemp.1] at hlat; simp at hlat
    have hlw_none : ∀ B_w, lookupSgWritten st B_w = none := fun B_w =>
      (chainCore_lookupSgWritten_none_iff h B_w).mpr fun id _ _ _ hsg _ => by
        rw [hall_none id] at hsg; simp at hsg
    have hlu_none : ∀ B_u, lookupSgUnwritten st B_u = none := fun B_u =>
      (chainCore_lookupSgUnwritten_none_iff h B_u).mpr fun id _ _ hsg _ => by
        rw [hall_none id] at hsg; simp at hsg
    have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b, (dynBlockRead st' i).1 = mb.val i := by
      intro i hi
      have hr := h.hread i hi
      have hsame : (dynBlockRead st' i).1 = (dynBlockRead st i).1 := by
        simp only [dynBlockRead_eq]; dsimp only [st']
        have h10 : isBv10Written st' (i / dynBlockLayout.b) =
            isBv10Written st (i / dynBlockLayout.b) := rfl
        rw [h10, lookupSgWritten_of_useChain_false rfl, hlw_none,
          lookupSgUnwritten_of_useChain_false rfl, hlu_none]
      exact hsame.trans hr
    have hbv' : BvModeState w 2 mb st' :=
      { hN := h.hN, hinit := h.hinit, hinit_bd := h.hinit_bd, hfull := h.hfull, huc := rfl,
        ht_lt := h.ht_lt, hN_bd := h.hN_bd, hmem_bd := h.hmem_bd, hread := hread',
        hbvBase := hbb, hbvEnd := hbe, hwin := hwin,
        hbvz := by have := h.hbv_win.2.2.2.2; rw [hbb, hbe] at this; exact this,
        hclean := ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
        hbirth := by have := h.hbv01_birth; rw [hbb, hbe] at this; exact this,
        hbv10_wf := by have := h.hbv10_wf; rw [hbb, hbe] at this; exact this }
    have hrep' : DynBlockRep w mb st' := rep_of_bvModeState hbv'
    refine ⟨trivial, hrep', ?_⟩
    rw [dynBlockPot_of_not_useChain hrep' rfl]
    simp only [dynBlockPot_eq]
    change 40 * activeBv10Count st ≤ _
    omega
  · right
    simp only [hemp, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    by_contra h0
    have hz : sgTotalChains st = 0 := by omega
    simp only [sgTotalChains_eq, oldChains_eq, curChains_eq] at hz
    have hlat : st.latestSg.isNone = true := by
      cases hls : st.latestSg with
      | none => rfl
      | some lid =>
        obtain ⟨e, he, _, _, hpos, _⟩ := h.hchain_inv.2.2.2.2.2.2.2.2.2.2.2.2 lid hls
        rw [hls] at hz; dsimp only at hz; rw [he] at hz; dsimp only at hz; omega
    have hcf : st.curFull.isEmpty = true := by
      cases hcl : st.curFull with
      | nil => rfl
      | cons cid rest =>
        obtain ⟨e, he, _, _, hsz⟩ := h.hchain_inv.2.2.2.2.2.2.2.2.2.2.2.1 cid (by rw [hcl]; simp)
        have hw13 := chainCore_w_ge h
        rw [hcl] at hz; simp only [sgListChains_cons, he, hsz] at hz; omega
    have hfn : (firstNonEmptyVer st.verSgs 0 st.vCur).isNone = true := by
      cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
      | none => rfl
      | some v =>
        obtain ⟨_, hv, hne, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
        have hvlt : v < st.vCur := by omega
        cases hvl : st.verSgs v with
        | nil => exact absurd hvl hne
        | cons sid rest =>
          obtain ⟨_, hmem⟩ := h.hchain_inv.2.2.2.2.2.2.2.2.2.1 v hvlt
          obtain ⟨e, he, _, _, hpos⟩ := hmem sid (by rw [hvl]; simp)
          have hsum := Finset.add_sum_erase (Finset.range st.vCur)
            (fun u => sgListChains st.sgMap (st.verSgs u)) (Finset.mem_range.mpr hvlt)
          rw [hvl] at hsum; simp only [sgListChains_cons, he] at hsum; omega
    exact hemp ⟨hlat, hcf, hfn⟩

end Papers.arxiv_1803_09675
