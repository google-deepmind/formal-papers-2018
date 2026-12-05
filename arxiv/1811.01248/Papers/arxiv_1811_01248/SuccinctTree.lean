module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01248.SuccinctTreeSelect
import Papers.arxiv_1811_01248.SuccinctBitVectorSparseQueryCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Succinct Tree Representation with `O(1)` Parent Query (Lemma 3)

This module proves exact height-1 Word-RAM evaluation of `treeParentLargeExpr` and `treeParentExpr`,
constructs the unified succinct tree serialization `encodeSuccinctTree`, and establishes Lemma 3
(`lemma:succinct_tree`, `main.tex:180-183`) of Dmitry Kosolobov and Nikita Sivukhin, *Compressed
Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.encodeSuccinctTree`: unified 1-bit-tagged encoding of any
  `T : RootedTreeDFS m` (`≤ 2m + treeOverhead m` bits).

## Main results

* `Papers.arxiv_1811_01248.lemma_succinct_tree_explicit`: universal non-asymptotic space
  (`2m + treeOverhead m` bits) and `O(1)` Word-RAM `parent` theorem for every `T : RootedTreeDFS m`.
* `Papers.arxiv_1811_01248.lemma_succinct_tree`: Lemma 3 (`lemma:succinct_tree`,
  `main.tex:180-183`) in asymptotic `2m + o(m)` bits and universal constant Word-RAM `parent` time.
-/

public section

namespace Papers.arxiv_1811_01248

open Cslib.WordRAM

/-! ## Semantic helpers for height-1 3-step `bwd_search` -/

/-- Excess range bound over an interval `[a, k]` whose endpoint `k` has BP bit `true` (`cnt ≥ 1`).
-/
private theorem tree_step_exc_bounds {m L a k span : ℕ} (T : RootedTreeDFS m)
    (ha : a ≤ k) (hk : k < 2 * (m + 1)) (hspan : k - a < span)
    (hbit : (bpListOfTree T)[k]'(by rw [length_bpListOfTree]; exact hk) = true) :
    let excA := 2 * ((treeBpPad T L).take a).count true - a
    excA + 2 ≤ bpExcess T k + span ∧ bpExcess T k ≤ excA + span := by
  intro excA
  have hsub := bpExcess_sub_interval (L := L) T ha hk
  have hcnt_pos : 1 ≤ (((treeBpPad T L).drop a).take (k + 1 - a)).count true := by
    have hlen : k - a < (((treeBpPad T L).drop a).take (k + 1 - a)).length := by
      rw [List.length_take, List.length_drop]
      have hbp_le : 2 * (m + 1) ≤ (treeBpPad T L).length := by
        simp only [treeBpPad_eq]; rw [List.length_append, length_bpListOfTree]; omega
      omega
    have hget : (((treeBpPad T L).drop a).take (k + 1 - a))[k - a]'hlen = true := by
      rw [List.getElem_take, List.getElem_drop]
      simp only [show a + (k - a) = k by omega]
      have hk_bp : k < (bpListOfTree T).length := by rw [length_bpListOfTree]; exact hk
      have h1 : (treeBpPad T L)[k]'(by
          simp only [treeBpPad_eq]; rw [List.length_append, length_bpListOfTree]; omega) =
          (bpListOfTree T)[k]'hk_bp := by
        simp only [treeBpPad_eq]; exact List.getElem_append_left hk_bp
      rw [h1]; exact hbit
    have hmem : true ∈ ((treeBpPad T L).drop a).take (k + 1 - a) := by
      rw [← hget]; exact List.getElem_mem hlen
    exact List.count_pos_iff.mpr hmem
  dsimp only [excA] at hsub ⊢
  omega

/-- Slot `k < treeR L` of macro-chunk `blk`'s packed min-excess word equals `treeMicroMinExc`. -/
private theorem treeMacroMinWords_slot_eq {m L blk k : ℕ} (hL : 2 ^ 26 ≤ L)
    (T : RootedTreeDFS m) (hblk : blk < treeNMac m L) (hk : k < treeR L) :
    let word := readBits (treeMacroMinWords T L) (blk * treeWminWord L) (treeWminWord L)
    (word / 2 ^ (k * treeWexc L)) % 2 ^ treeWexc L = treeMicroMinExc T L blk k := by
  intro word
  have hB1_lt : 2 * treeB1 L + 1 < 2 ^ treeWexc L := by
    have h1 := treeB1_le_sq hL
    have h2 : treeR L ≤ L := Nat.sqrt_le_self L
    have h3 : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have h4 : L ^ 2 < 2 ^ (2 * Nat.log 2 L + 2) := by
      have := Nat.pow_lt_pow_left h3 (by decide : 2 ≠ 0)
      rwa [← Nat.pow_mul, show (Nat.log 2 L + 1) * 2 = 2 * Nat.log 2 L + 2 by ring] at this
    have h5 : 2 ^ (2 * Nat.log 2 L + 2) ≤ 2 ^ (treeWexc L - 2) :=
      Nat.pow_le_pow_right (by decide) (by simp only [treeWexc_eq]; omega)
    have h6 : 2 ^ treeWexc L = 4 * 2 ^ (treeWexc L - 2) := by
      calc 2 ^ treeWexc L = 2 ^ (2 + (treeWexc L - 2)) :=
            congrArg (2 ^ ·) (by simp only [treeWexc_eq]; omega)
        _ = 2 ^ 2 * 2 ^ (treeWexc L - 2) := Nat.pow_add 2 2 _
        _ = 4 * 2 ^ (treeWexc L - 2) := rfl
    nlinarith only [h1, h2, h4, h5, h6]
  let xs := (List.range (treeR L)).map (treeMicroMinExc T L blk)
  have hxs_len : xs.length = treeR L := by simp [xs]
  have hslice : HasSlice (treeMacroMinWords T L) (blk * treeWminWord L)
      (encodeArray (treeWexc L) xs) := by
    have hs0 : HasSlice (treeMacroMinWords T L) 0
        (((List.range (treeNMac m L)).map fun b =>
          encodeArray (treeWexc L) ((List.range (treeR L)).map (treeMicroMinExc T L b))).flatten) :=
      hasSlice_refl (treeMacroMinWords T L)
    have h1 := hasSlice_flatten_get hs0 (i := blk) (by simp [hblk])
    have hoff : ((((List.range (treeNMac m L)).map fun b =>
        encodeArray (treeWexc L) ((List.range (treeR L)).map (treeMicroMinExc T L b))).take
        blk).map List.length).sum = blk * treeWminWord L := by
      rw [← List.map_take, List.map_map]
      have htk : (List.range (treeNMac m L)).take blk = List.range blk := by
        apply List.ext_getElem (by simp; omega); intro i _ _; simp
      rw [htk]
      have hgen : ∀ n, ((List.range n).map (List.length ∘ fun b =>
          encodeArray (treeWexc L) ((List.range (treeR L)).map (treeMicroMinExc T L b)))).sum =
          n * treeWminWord L := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, Function.comp_apply, length_encodeArray, List.length_map,
            List.length_range, ih, Nat.add_mul, Nat.one_mul]; rfl
      exact hgen blk
    simpa only [Nat.zero_add, hoff, List.getElem_map, List.getElem_range] using h1
  have hword_eq : word = readBits (encodeArray (treeWexc L) xs) 0 (xs.length * treeWexc L) := by
    have hfit : 0 + treeWminWord L ≤ (encodeArray (treeWexc L) xs).length := by
      rw [length_encodeArray, hxs_len]; simp [treeWminWord_eq]
    have h1 := hasSlice_readBits hslice hfit
    rw [Nat.add_zero] at h1
    simpa only [word, hxs_len, treeWminWord_eq] using h1
  rw [hword_eq, div_mod_readBits_encodeArray xs (by rw [hxs_len]; exact hk)
    (fun i hi => by
      simp only [xs, List.getElem_map, List.getElem_range]
      exact lt_of_le_of_lt (treeMicroMinExc_le T L blk i) hB1_lt)]
  simp [xs]

private theorem treeMacroExc_getElem_eq {m L blk : ℕ} (T : RootedTreeDFS m)
    (hblk : blk < treeNMac m L + 1) (hblkN : blk * treeB1 L ≤ 2 * (m + 1)) :
    (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq, hblk]) =
      2 * ((treeBpPad T L).take (blk * treeB1 L)).count true - blk * treeB1 L := by
  have hlen : blk < ((List.range (treeNMac m L + 1)).map fun b =>
      if b * treeB1 L ≤ 2 * (m + 1) then
        2 * ((treeBpPad T L).take (b * treeB1 L)).count true - b * treeB1 L
      else 0).length := by simp [hblk]
  change ((List.range (treeNMac m L + 1)).map fun b =>
      if b * treeB1 L ≤ 2 * (m + 1) then
        2 * ((treeBpPad T L).take (b * treeB1 L)).count true - b * treeB1 L
      else 0)[blk]'hlen = _
  simp only [List.getElem_map, List.getElem_range, hblkN, ↓reduceIte]

/-- Exact characterization of `treeMicroMinExc T L blk k < d_v + B₁ - excB`. -/
private theorem treeMicroMinExc_lt_iff {m L blk k d_v : ℕ}
    (T : RootedTreeDFS m) (hblk : blk < treeNMac m L) (hblkN : blk * treeB1 L ≤ 2 * (m + 1))
    (hk : k < treeR L)
    (hexc_lo : (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega) ≤ d_v + treeB1 L)
    (hexc_hi : d_v + treeB1 L - (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega) ≤
      2 * treeB1 L + 1) :
    treeMicroMinExc T L blk k <
        d_v + treeB1 L - (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega) ↔
      ∃ t < treeB2 L, (blk * treeR L + k) * treeB2 L + t < 2 * (m + 1) ∧
        bpExcess T ((blk * treeR L + k) * treeB2 L + t) < d_v := by
  have hexcB_eq : (treeMacroExc T L)[blk]'(by simp [treeMacroExc_eq]; omega) =
      2 * ((treeBpPad T L).take (blk * treeB1 L)).count true - blk * treeB1 L :=
    treeMacroExc_getElem_eq T (by omega) hblkN
  simp only [treeMicroMinExc_eq]
  rw [foldl_min_lt_iff]
  simp only [List.mem_map, List.mem_range, hblkN, ↓reduceIte]
  constructor
  · rintro (hbad | ⟨_, ⟨t, ht, rfl⟩, hlt⟩)
    · omega
    · split_ifs at hlt with hltN
      · have hlo_pos : blk * treeB1 L ≤ (blk * treeR L + k) * treeB2 L + t := by
          simp only [treeB1_eq]
          have : (blk * treeR L + k) * treeB2 L = blk * (treeB2 L * treeR L) + k * treeB2 L := by
            ring
          omega
        have hhi_pos : (blk * treeR L + k) * treeB2 L + t + 1 - blk * treeB1 L ≤ treeB1 L := by
          simp only [treeB1_eq]
          have h1 : (blk * treeR L + k) * treeB2 L + t + 1 ≤
              (blk * treeR L + (k + 1)) * treeB2 L := by
            have : (blk * treeR L + (k + 1)) * treeB2 L =
                (blk * treeR L + k) * treeB2 L + treeB2 L := by ring
            omega
          have h2 : (blk * treeR L + (k + 1)) * treeB2 L ≤ (blk * treeR L + treeR L) * treeB2 L :=
            Nat.mul_le_mul_right _ (by omega)
          have h3 : (blk * treeR L + treeR L) * treeB2 L =
              blk * (treeB2 L * treeR L) + treeB2 L * treeR L := by ring
          omega
        have hsub := bpExcess_sub_interval (L := L) T hlo_pos hltN
        rw [← hexcB_eq] at hsub hlt
        exact ⟨t, ht, hltN, by omega⟩
      · omega
  · rintro ⟨t, ht, hltN, hltE⟩
    refine Or.inr ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    simp only [hltN, ↓reduceIte]
    have hlo_pos : blk * treeB1 L ≤ (blk * treeR L + k) * treeB2 L + t := by
      simp only [treeB1_eq]
      have : (blk * treeR L + k) * treeB2 L = blk * (treeB2 L * treeR L) + k * treeB2 L := by ring
      omega
    have hhi_pos : (blk * treeR L + k) * treeB2 L + t + 1 - blk * treeB1 L ≤ treeB1 L := by
      simp only [treeB1_eq]
      have h1 : (blk * treeR L + k) * treeB2 L + t + 1 ≤
          (blk * treeR L + (k + 1)) * treeB2 L := by
        have : (blk * treeR L + (k + 1)) * treeB2 L =
            (blk * treeR L + k) * treeB2 L + treeB2 L := by ring
        omega
      have h2 : (blk * treeR L + (k + 1)) * treeB2 L ≤ (blk * treeR L + treeR L) * treeB2 L :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (blk * treeR L + treeR L) * treeB2 L =
          blk * (treeB2 L * treeR L) + treeB2 L * treeR L := by ring
      omega
    have hsub := bpExcess_sub_interval (L := L) T hlo_pos hltN
    rw [← hexcB_eq] at hsub ⊢
    omega

private theorem treeParent_basic_bounds {m L w : ℕ} (hL : 2 ^ 26 ≤ L)
    (hL_eq : L = Nat.log 2 (m + 1)) (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) :
    1 ≤ w ∧ 0 < treeB2 L ∧ 0 < treeR L ∧ 0 < treeB1 L ∧
      m + 1 < 2 ^ (L + 1) ∧ 2 * (m + 1) < 2 ^ treeWpos L ∧ 4 * (m + 1) < 2 ^ w := by
  obtain ⟨hw50, _, _, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  have hw1 : 1 ≤ w := by omega
  have hB2 : 0 < treeB2 L := by have := treeB2_ge hL; omega
  have hr_pos : 0 < treeR L := by have := treeR_ge hL; omega
  have hB1_pos : 0 < treeB1 L := by have := treeB1_pos hL; omega
  have hm_lt : m + 1 < 2 ^ (L + 1) := by rw [hL_eq]; exact lt_two_pow_log_succ (m + 1)
  have h2m_lt : 2 * (m + 1) < 2 ^ treeWpos L := by
    have h1 : 2 ^ treeWpos L = 4 * 2 ^ (L + 1) := by
      simp only [treeWpos_eq]; rw [show L + 3 = 2 + (L + 1) by omega, Nat.pow_add]
    omega
  have hN_w : 4 * (m + 1) < 2 ^ w := by
    have : 2 ^ (L + 4) ≤ 2 ^ (2 * L + 20) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by rw [show L + 4 = 3 + (L + 1) by omega, Nat.pow_add]
    omega
  exact ⟨hw1, hB2, hr_pos, hB1_pos, hm_lt, h2m_lt, hN_w⟩

private theorem parent_openPos_bounds {m : ℕ} (T : RootedTreeDFS m) {v : Fin (m + 1)}
    (hv : 0 < v.val) (hdv_ge2 : 2 ≤ T.depth v) :
    0 < (T.parent v).val ∧ 0 < openPos T (T.parent v) ∧
      openPos T (T.parent v) < openPos T v ∧ openPos T (T.parent v) < 2 * (m + 1) ∧
      bpExcess T (openPos T (T.parent v) - 1) = T.depth v - 1 ∧
      ∀ k, openPos T (T.parent v) - 1 < k → k < openPos T v → T.depth v ≤ bpExcess T k := by
  have hpar_pos : 0 < (T.parent v).val := by
    by_contra h0
    have hp0 : T.parent v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have h1 := T.depth_pos hv; rw [hp0, T.depth_zero] at h1; omega
  have hp_pos : 0 < openPos T (T.parent v) := by
    have h1 := openPos_strictMono T (u := (0 : Fin (m + 1))) (v := T.parent v) hpar_pos
    rw [openPos_zero] at h1; exact h1
  have hp_lt_j : openPos T (T.parent v) < openPos T v := openPos_strictMono T (T.parent_lt v hv)
  have hspec_par := bpExcess_parent_spec T hv
  exact ⟨hpar_pos, hp_pos, hp_lt_j, lt_trans hp_lt_j (openPos_lt T v), hspec_par.2.2 hp_pos,
    fun k h1 h2 => hspec_par.2.1 k (by omega) h2⟩

/-- Far-branch (`p < b * B₁`) helper for `evalTreeParentLarge`. -/
private theorem evalTreeParentLargeFar {m L w S_work base : ℕ} {enc : List Bool}
    {T : RootedTreeDFS m} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {v : Fin (m + 1)}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hv : 0 < v.val) (hdv_ge2 : 2 ≤ T.depth v)
    (hfar : openPos T (T.parent v) / treeB1 L < openPos T v / treeB1 L)
    (heDv : env regTrDv = T.depth v) (heJ : env regTrJ = openPos T v) :
    ∃ t, evalExpr w enc S_work scratch text env
      (RamExpr.letIn regTrPr
        (callDense denseRankExpr (eTrBase 32) (eTrHdr 15) (.var regTrJ))
      (RamExpr.letIn regTrBStar
        (eReadArr (eTrBase 33) (eSub (.var regTrPr) (.const 1)) (eTrHdr 5))
      (RamExpr.letIn regTrResB
        (treeBwdBlockExpr (.var regTrBStar) (eTrHdr 1))
        (.ite (.eq (.var regTrResB) (.const 0))
          (eMul (.var regTrBStar) (eTrHdr 2))
          (RamExpr.letIn regTrMbB
            (eAdd (eMul (.var regTrBStar) (eTrHdr 1))
              (eSub (.var regTrResB) (.const 1)))
            (eAdd (eMul (.var regTrMbB) (eTrHdr 0))
              (treeBwdMicroExpr (.var regTrMbB) (eTrHdr 0)))))))) =
      some (openPos T (T.parent v), t) := by
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨hw50, _, hWhdr, _, h64, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨hw1, hB2, hr_pos, hB1_pos, hm_lt, h2m_lt, hN_w⟩ := treeParent_basic_bounds hL hL_eq hw
  have hWpos_w : treeWpos L ≤ w := by simp only [treeWpos_eq, treeWhdr_eq] at hWhdr ⊢; omega
  set j := openPos T v
  set d_v := T.depth v
  set p := openPos T (T.parent v)
  have hj_lt : j < 2 * (m + 1) := openPos_lt T v
  have hj_w : j < 2 ^ w := lt_trans hj_lt (by omega)
  have hdv_le : d_v ≤ m + 1 := (T.depth_le_val v).trans (by have := v.isLt; omega)
  obtain ⟨hpar_pos, hp_pos, hp_lt_j, hp_lt_N, hq_exc, hafter_q⟩ :=
    parent_openPos_bounds T hv hdv_ge2
  set qStar := p - 1
  have hnm := treeNMac_mul_ge (m := m) hL
  have hmulB : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
    simp only [treeB1_eq]; ring
  have hb_lt : j / treeB1 L < treeNMac m L := by
    rw [Nat.div_lt_iff_lt_mul hB1_pos]; omega
  -- Step C: call `denseRankExpr` on `pioDense` at `j`!
  have hsPio : HasSlice enc
      (base + (treeLargeHeader T L)[32]'(by rw [length_treeLargeHeader]; decide))
      (encodeDense (2 * (m + 1)) (isMacroPio T (treeB1 L))) := lay.chunkSlice 12 (by decide)
  have hpop_pio : popcount (isMacroPio T (treeB1 L)) ≤ 2 * (m + 1) := by
    rw [popcount_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hN_le18 : 2 * (m + 1) ≤ 2 * (m + 1) * (Nat.log 2 (2 * (m + 1)) + 2) ^ 18 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨_, evPr⟩ := evalDenseCallGen (S_work := S_work) (scratch := scratch)
    (text := text) (N := 2 * (m + 1)) (env := env)
    (evalTrBase S_work scratch text lay hEnv hw henc 32 (by decide) (by decide))
    (evalTrHdrEq S_work scratch text lay hEnv.update_denseBase hw henc 15 (by decide)
      (denseHb (2 * (m + 1))) rfl)
    ⟨_, evalDenseVar
      (env := Function.update (Function.update env regDenseBase
        (base + (treeLargeHeader T L)[32]'(by rw [length_treeLargeHeader]; decide)))
        regDenseHb (denseHb (2 * (m + 1))))
      (v := regTrJ) (val := j)
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
          exact heJ) hj_w⟩
    (fun env' eB' eH' eA' =>
      ((dense_bitvector_exists (M_ref := 2 * (m + 1)) (isMacroPio T (treeB1 L))
        hpop_pio le_rfl hN_le18).2 h64 henc hsPio eB' eH').1 j hj_lt eA')
  set pr := rank1 (isMacroPio T (treeB1 L)) j
  have hpr_spec := treePioTarget_spec hL T hv hfar
  have hpr1 : 1 ≤ pr := hpr_spec.1
  have hpr2 : pr ≤ popcount (isMacroPio T (treeB1 L)) := hpr_spec.2.1
  have hpr_w : pr < 2 ^ w := evalExpr_val_lt evPr
  set e10 := Function.update env regTrPr pr
  have hE10 := hEnv.update_outside regTrPr pr (Or.inr (by decide))
  have heDv10 : e10 regTrDv = d_v := by
    dsimp only [e10]; rw [Function.update_of_ne (by decide)]; exact heDv
  have hsPT : HasSlice enc
      (base + (treeLargeHeader T L)[33]'(by rw [length_treeLargeHeader]; decide))
      (encodeArray (treeWpos L) (treePioTarget T L)) := lay.chunkSlice 13 (by decide)
  have hpt_len : (treePioTarget T L).length = popcount (isMacroPio T (treeB1 L)) := by
    simp [treePioTarget_eq]
  have hpt_fit := encodeArray_slot_fit (W := treeWpos L) (b := pr - 1) (by rw [hpt_len]; omega)
  obtain ⟨_, evBasePT10⟩ :=
    evalTrBase S_work scratch text lay hE10 hw henc 33 (by decide) (by decide)
  obtain ⟨_, evWpos10⟩ :=
    evalTrHdrEq S_work scratch text lay hE10 hw henc 5 (by decide) (treeWpos L) rfl
  obtain ⟨_, evBStar⟩ := evalExpr_eReadArr evBasePT10
    (evalExpr_eSub (evalDenseVar (env := e10) (v := regTrPr) (val := pr) (by simp [e10]) hpr_w)
      (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
        e10 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))))
    evWpos10 hWpos_w (hasSlice_slot_le hsPT hpt_fit) (by have := hsPT.le_length; omega)
  have hbStar_eq : (treePioTarget T L)[pr - 1]'(by rw [hpt_len]; omega) = p / treeB1 L :=
    hpr_spec.2.2
  have hbStar_vlt : (treePioTarget T L)[pr - 1]'(by rw [hpt_len]; omega) < 2 ^ treeWpos L := by
    rw [hbStar_eq]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hp_lt_N h2m_lt)
  rw [hasSlice_readBits_encodeArray hsPT (i := pr - 1) (by rw [hpt_len]; omega) hbStar_vlt,
    hbStar_eq] at evBStar
  set bStar := p / treeB1 L
  have hbStar_lt : bStar < treeNMac m L := lt_trans hfar hb_lt
  have hbStar_w : bStar < 2 ^ w := evalExpr_val_lt evBStar
  have hbStar_end_le_j : (bStar + 1) * treeB1 L ≤ j := by
    have h1 : (bStar + 1) * treeB1 L ≤ (j / treeB1 L) * treeB1 L := Nat.mul_le_mul_right _ hfar
    exact h1.trans (Nat.div_mul_le_self _ _)
  have hbStarN : bStar * treeB1 L ≤ 2 * (m + 1) := by
    dsimp only [bStar]; have := Nat.div_mul_le_self p (treeB1 L); omega
  set e11 := Function.update e10 regTrBStar bStar
  have hE11 := hE10.update_outside regTrBStar bStar (Or.inr (by decide))
  have heDv11 : e11 regTrDv = d_v := by
    dsimp only [e11]; rw [Function.update_of_ne (by decide)]; exact heDv10
  have hstepC_exc := tree_step_exc_bounds (L := L) T (a := bStar * treeB1 L) (k := p)
    (span := treeB1 L) (Nat.div_mul_le_self _ _) hp_lt_N
    (by dsimp only [bStar]; have hdm := Nat.div_add_mod p (treeB1 L)
        have hmd := Nat.mod_lt p hB1_pos; rw [Nat.mul_comm] at hdm; omega)
    (bpListOfTree_openPos T (T.parent v))
  rw [(bpExcess_parent_spec T hv).1] at hstepC_exc
  set excBS := (treeMacroExc T L)[bStar]'(by simp [treeMacroExc_eq]; omega)
  set wordBS := readBits (treeMacroMinWords T L) (bStar * treeWminWord L) (treeWminWord L)
  obtain ⟨_, evR_c⟩ := evalTrHdrEq S_work scratch text lay
    ((hE11.update_outside regTrExcB excBS (Or.inr (by decide))).update_outside
      regTrWord wordBS (Or.inr (by decide))) hw henc 1 (by decide) (treeR L) rfl
  obtain ⟨_, evResC⟩ := evalTreeBwdBlock lay hE11 hw henc heDv11 hdv_le hbStar_lt le_rfl
    (by rw [treeMacroExc_getElem_eq T (by omega) hbStarN]; omega)
    (by simp only [treeTgtSpan_eq]; rw [treeMacroExc_getElem_eq T (by omega) hbStarN]; omega)
    (evalDenseVar (env := e11) (v := regTrBStar) (val := bStar) (by simp [e11]) hbStar_w)
    (evalDenseVar (env := Function.update e11 regTrExcB excBS) (v := regTrBStar)
      (val := bStar) (by rw [Function.update_of_ne (by decide)]; simp [e11]) hbStar_w)
    evR_c
  set resC := lastLtVal (treeWexc L) wordBS (d_v + treeB1 L - excBS) (treeR L)
  have hresC_w : resC < 2 ^ w := evalExpr_val_lt evResC
  set e12 := Function.update e11 regTrResB resC
  have hE12 := hE11.update_outside regTrResB resC (Or.inr (by decide))
  have heBS12 : e12 regTrBStar = bStar := by
    dsimp only [e12]; rw [Function.update_of_ne (by decide)]; simp [e11]
  have heDv12 : e12 regTrDv = d_v := by
    dsimp only [e12]; rw [Function.update_of_ne (by decide)]; exact heDv11
  have evCmpC := evalExpr_eq hw1
    (evalDenseVar (env := e12) (v := regTrResB) (val := resC) (by simp [e12]) hresC_w)
    (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
      e12 0 (Nat.two_pow_pos _))
  have evInnerC : ∃ t, evalExpr w enc S_work scratch text e12
      (.ite (.eq (.var regTrResB) (.const 0))
        (eMul (.var regTrBStar) (eTrHdr 2))
        (RamExpr.letIn regTrMbB
          (eAdd (eMul (.var regTrBStar) (eTrHdr 1))
            (eSub (.var regTrResB) (.const 1)))
          (eAdd (eMul (.var regTrMbB) (eTrHdr 0))
            (treeBwdMicroExpr (.var regTrMbB) (eTrHdr 0))))) = some (p, t) := by
    by_cases hAtBS : p = bStar * treeB1 L
    · have hresC_0 : resC = 0 := by
        dsimp only [resC]; rw [lastLtVal_eq_zero_iff]
        intro k hk
        rw [treeMacroMinWords_slot_eq hL T hbStar_lt hk]
        by_contra hlt
        have hlt' := (treeMicroMinExc_lt_iff T hbStar_lt hbStarN hk
          (by rw [treeMacroExc_getElem_eq T (by omega) hbStarN]; omega)
          (by rw [treeMacroExc_getElem_eq T (by omega) hbStarN]; omega)).mp (Nat.lt_of_not_ge hlt)
        obtain ⟨t, ht, _, hltE⟩ := hlt'
        have hpos_ge : p ≤ (bStar * treeR L + k) * treeB2 L + t := by
          have : bStar * treeB1 L ≤ (bStar * treeR L + k) * treeB2 L := by
            simp only [treeB1_eq]; rw [Nat.add_mul]; nlinarith only
          omega
        have hpos_lt : (bStar * treeR L + k) * treeB2 L + t < j := by
          have h1 : (bStar * treeR L + k + 1) * treeB2 L ≤
              (bStar * treeR L + treeR L) * treeB2 L := Nat.mul_le_mul_right _ (by omega)
          have h2 : (bStar * treeR L + treeR L) * treeB2 L = (bStar + 1) * treeB1 L := by
            simp only [treeB1_eq]; ring
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have := (bpExcess_parent_spec T hv).2.1 _ hpos_ge hpos_lt; omega
      simp only [hresC_0, ↓reduceIte] at evCmpC
      obtain ⟨_, evB1_12⟩ := evalTrHdrEq
        S_work scratch text lay hE12 hw henc 2 (by decide) (treeB1 L) rfl
      have evP := evalExpr_eMul (evalDenseVar heBS12 hbStar_w) evB1_12 (by omega)
      rw [← hAtBS] at evP
      exact ⟨_, evalExpr_ite_true evCmpC (by decide) evP⟩
    · have hq_lo : bStar * treeB1 L ≤ qStar := by
        dsimp only [bStar] at hAtBS; dsimp only [bStar, qStar]
        have := Nat.div_mul_le_self p (treeB1 L); omega
      have hq_hi : qStar < (bStar + 1) * treeB1 L := by
        dsimp only [bStar, qStar]
        have hdm := Nat.div_add_mod p (treeB1 L); have hmd := Nat.mod_lt p hB1_pos
        rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm] at hdm; omega
      set cStar := (qStar - bStar * treeB1 L) / treeB2 L
      have hcStar_lt : cStar < treeR L := by
        dsimp only [cStar]; rw [Nat.div_lt_iff_lt_mul hB2]
        have : treeR L * treeB2 L = treeB1 L := by simp only [treeB1_eq]; ring
        rw [Nat.add_mul, Nat.one_mul] at hq_hi; omega
      have hmbStar_eq : bStar * treeR L + cStar = qStar / treeB2 L := by
        have h1 : (bStar * treeR L + cStar) * treeB2 L =
            bStar * treeB1 L + cStar * treeB2 L := by simp only [treeB1_eq]; ring
        have hdm := Nat.div_add_mod (qStar - bStar * treeB1 L) (treeB2 L)
        have hmd := Nat.mod_lt (qStar - bStar * treeB1 L) hB2
        have hdm2 := Nat.div_add_mod qStar (treeB2 L)
        have hmd2 := Nat.mod_lt qStar hB2
        dsimp only [cStar] at h1 hdm ⊢
        rw [Nat.mul_comm] at hdm hdm2
        have hlt1 : (bStar * treeR L + cStar) * treeB2 L ≤ qStar := by dsimp [cStar] at h1 ⊢; omega
        have hlt2 : qStar < (bStar * treeR L + cStar + 1) * treeB2 L := by
          rw [Nat.add_mul, Nat.one_mul]; dsimp [cStar] at h1 ⊢; omega
        have hlt_a : bStar * treeR L + cStar < qStar / treeB2 L + 1 :=
          Nat.lt_of_mul_lt_mul_right (a := treeB2 L) (by
            have : (qStar / treeB2 L + 1) * treeB2 L =
                qStar / treeB2 L * treeB2 L + treeB2 L := by ring
            omega)
        have hlt_b : qStar / treeB2 L < bStar * treeR L + cStar + 1 :=
          Nat.lt_of_mul_lt_mul_right (a := treeB2 L) (by omega)
        omega
      have hresC_eq : resC = cStar + 1 := by
        dsimp only [resC]
        refine lastLtVal_eq_succ_of_max hcStar_lt ?_ ?_
        · rw [treeMacroMinWords_slot_eq hL T hbStar_lt hcStar_lt]
          exact (treeMicroMinExc_lt_iff T hbStar_lt hbStarN hcStar_lt
            (by rw [treeMacroExc_getElem_eq T (by omega) hbStarN]; omega)
            (by rw [treeMacroExc_getElem_eq T (by omega) hbStarN]; omega)).mpr
            ⟨qStar % treeB2 L, Nat.mod_lt qStar hB2, by
              rw [hmbStar_eq]
              have hdm := Nat.div_add_mod qStar (treeB2 L); rw [Nat.mul_comm] at hdm; omega, by
              rw [hmbStar_eq]
              have hdm := Nat.div_add_mod qStar (treeB2 L); rw [Nat.mul_comm] at hdm
              rw [hdm, hq_exc]; omega⟩
        · intro k hk1 hk2
          rw [treeMacroMinWords_slot_eq hL T hbStar_lt hk2]
          by_contra hlt
          have hlt' := (treeMicroMinExc_lt_iff T hbStar_lt hbStarN hk2
            (by rw [treeMacroExc_getElem_eq T (by omega) hbStarN]; omega)
            (by rw [treeMacroExc_getElem_eq T (by omega) hbStarN]; omega)).mp (Nat.lt_of_not_ge hlt)
          obtain ⟨t, ht, _, hltE⟩ := hlt'
          have hpos_gt : qStar < (bStar * treeR L + k) * treeB2 L + t := by
            have h1 : (qStar / treeB2 L + 1) * treeB2 L ≤
                (bStar * treeR L + k) * treeB2 L := Nat.mul_le_mul_right _ (by omega)
            have hdm := Nat.div_add_mod qStar (treeB2 L)
            have hmd := Nat.mod_lt qStar hB2
            rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.mul_comm] at hdm; omega
          have hpos_lt : (bStar * treeR L + k) * treeB2 L + t < j := by
            have h1 : (bStar * treeR L + k + 1) * treeB2 L ≤
                (bStar * treeR L + treeR L) * treeB2 L := Nat.mul_le_mul_right _ (by omega)
            have h2 : (bStar * treeR L + treeR L) * treeB2 L =
                (bStar + 1) * treeB1 L := by simp only [treeB1_eq]; ring
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have := hafter_q _ hpos_gt hpos_lt; omega
      have hresC_ne : resC ≠ 0 := by rw [hresC_eq]; exact Nat.succ_ne_zero _
      simp only [hresC_ne, ↓reduceIte] at evCmpC
      set mbC := bStar * treeR L + cStar
      have hmbC_end : (mbC + 1) * treeB2 L ≤ j := by
        have h1 : (mbC + 1) * treeB2 L ≤ (bStar * treeR L + treeR L) * treeB2 L :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (bStar * treeR L + treeR L) * treeB2 L = (bStar + 1) * treeB1 L := by
          simp only [treeB1_eq]; ring
        omega
      have hmbC_mul_lt : mbC * treeB2 L < j := by
        rw [Nat.add_mul, Nat.one_mul] at hmbC_end; omega
      have hmbC_lt : mbC < (treeNMac m L + 1) * treeR L :=
        Nat.lt_of_mul_lt_mul_right (a := treeB2 L) (by
          rw [hmulB]
          have : (treeNMac m L + 1) * treeB1 L = treeNMac m L * treeB1 L + treeB1 L := by ring
          omega)
      have hmbC_w : mbC < 2 ^ w := by
        have h1 : mbC ≤ mbC * treeB2 L := Nat.le_mul_of_pos_right _ hB2
        omega
      obtain ⟨_, evR12⟩ := evalTrHdrEq
        S_work scratch text lay hE12 hw henc 1 (by decide) (treeR L) rfl
      have evMbC := evalExpr_eAdd
        (evalExpr_eMul (evalDenseVar heBS12 hbStar_w) evR12 (by omega))
        (evalExpr_eSub (evalDenseVar (env := e12) (v := regTrResB) (val := resC)
          (by simp [e12]) hresC_w)
          (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
            e12 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))))
        (by rw [show bStar * treeR L + (resC - 1) = mbC by omega]; exact hmbC_w)
      rw [show bStar * treeR L + (resC - 1) = mbC by omega] at evMbC
      set e13 := Function.update e12 regTrMbB mbC
      have hE13 := hE12.update_outside regTrMbB mbC (Or.inr (by decide))
      have heDv13 : e13 regTrDv = d_v := by
        dsimp only [e13]; rw [Function.update_of_ne (by decide)]; exact heDv12
      have hspecC := treeLarge_bwd_in_micro hL T hmbC_lt le_rfl
        (by rw [Nat.add_mul, Nat.one_mul] at hmbC_end; omega)
        (by rw [show mbC = qStar / treeB2 L from hmbStar_eq]; exact Nat.div_mul_le_self _ _)
        (by rw [show mbC = qStar / treeB2 L from hmbStar_eq]
            have hdm := Nat.div_add_mod qStar (treeB2 L); have hmd := Nat.mod_lt qStar hB2
            rw [Nat.mul_comm] at hdm; omega)
        (by omega) hq_exc (by omega)
        (fun k h1 h2 _ => hafter_q k h1 (by rw [Nat.add_mul, Nat.one_mul] at hmbC_end; omega))
      obtain ⟨_, evB2_13a⟩ := evalTrHdrEq
        S_work scratch text lay hE13 hw henc 0 (by decide) (treeB2 L) rfl
      obtain ⟨_, evB2_13b⟩ := evalTrHdrEq S_work scratch text lay
        (hE13.update_outside regTrMb mbC (Or.inr (by decide)))
        hw henc 0 (by decide) (treeB2 L) rfl
      obtain ⟨_, evMicC⟩ := evalTreeBwdMicro lay hE13 hw henc heDv13 hdv_le hmbC_lt le_rfl
        hspecC.1 hspecC.2.1
        (evalDenseVar (env := e13) (v := regTrMbB) (val := mbC) (by simp [e13]) hmbC_w) evB2_13b
      rw [hspecC.2.2] at evMicC
      have evP := evalExpr_eAdd
        (evalExpr_eMul (evalDenseVar (env := e13) (v := regTrMbB) (val := mbC)
          (by simp [e13]) hmbC_w) evB2_13a (by omega))
        evMicC (by
          have : mbC * treeB2 L ≤ qStar := by
            rw [show mbC = qStar / treeB2 L from hmbStar_eq]; exact Nat.div_mul_le_self _ _
          omega)
      rw [show mbC * treeB2 L + (qStar - mbC * treeB2 L + 1) = p by
        have : mbC * treeB2 L ≤ qStar := by
          rw [show mbC = qStar / treeB2 L from hmbStar_eq]; exact Nat.div_mul_le_self _ _
        omega] at evP
      exact ⟨_, evalExpr_ite_false evCmpC (evalExpr_letIn evMbC evP)⟩
  obtain ⟨_, evIC⟩ := evInnerC
  exact ⟨_, evalExpr_letIn evPr (evalExpr_letIn evBStar (evalExpr_letIn evResC evIC))⟩

/-- Not-in-microblock (`qStar < mb * B₂`) helper for `evalTreeParentLarge`. -/
private theorem evalTreeParentLargeNotMicro {m L w S_work base : ℕ} {enc : List Bool}
    {T : RootedTreeDFS m} {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {v : Fin (m + 1)}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hv : 0 < v.val) (hdv_ge2 : 2 ≤ T.depth v)
    (hNotMic : ¬ openPos T v / treeB2 L * treeB2 L ≤ openPos T (T.parent v) - 1)
    (heDv : env regTrDv = T.depth v) (heJ : env regTrJ = openPos T v)
    (heB : env regTrB = openPos T v / treeB2 L / treeR L)
    (heC : env regTrC = openPos T v / treeB2 L % treeR L) :
    ∃ t, evalExpr w enc S_work scratch text env
      (RamExpr.letIn regTrResB (treeBwdBlockExpr (.var regTrB) (.var regTrC))
        (.ite (.lt (.const 0) (.var regTrResB))
          (RamExpr.letIn regTrMbB
            (eAdd (eMul (.var regTrB) (eTrHdr 1))
              (eSub (.var regTrResB) (.const 1)))
            (eAdd (eMul (.var regTrMbB) (eTrHdr 0))
              (treeBwdMicroExpr (.var regTrMbB) (eTrHdr 0))))
          (RamExpr.letIn regTrExcB (eReadArr (eTrBase 30) (.var regTrB) (eTrHdr 5))
            (.ite (.lt (.var regTrExcB) (.var regTrDv))
              (eMul (.var regTrB) (eTrHdr 2))
              (RamExpr.letIn regTrPr
                (callDense denseRankExpr (eTrBase 32) (eTrHdr 15) (.var regTrJ))
              (RamExpr.letIn regTrBStar
                (eReadArr (eTrBase 33) (eSub (.var regTrPr) (.const 1)) (eTrHdr 5))
              (RamExpr.letIn regTrResB
                (treeBwdBlockExpr (.var regTrBStar) (eTrHdr 1))
                (.ite (.eq (.var regTrResB) (.const 0))
                  (eMul (.var regTrBStar) (eTrHdr 2))
                  (RamExpr.letIn regTrMbB
                    (eAdd (eMul (.var regTrBStar) (eTrHdr 1))
                      (eSub (.var regTrResB) (.const 1)))
                    (eAdd (eMul (.var regTrMbB) (eTrHdr 0))
                      (treeBwdMicroExpr (.var regTrMbB) (eTrHdr 0)))))))))))) =
      some (openPos T (T.parent v), t) := by
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨hw50, _, hWhdr, _, _, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨hw1, hB2, hr_pos, hB1_pos, hm_lt, h2m_lt, hN_w⟩ := treeParent_basic_bounds hL hL_eq hw
  have hWpos_w : treeWpos L ≤ w := by simp only [treeWpos_eq, treeWhdr_eq] at hWhdr ⊢; omega
  set j := openPos T v
  set d_v := T.depth v
  set p := openPos T (T.parent v)
  have hj_lt : j < 2 * (m + 1) := openPos_lt T v
  have hj_w : j < 2 ^ w := lt_trans hj_lt (by omega)
  have hdv_le : d_v ≤ m + 1 := (T.depth_le_val v).trans (by have := v.isLt; omega)
  obtain ⟨hpar_pos, hp_pos, hp_lt_j, hp_lt_N, hq_exc, hafter_q⟩ :=
    parent_openPos_bounds T hv hdv_ge2
  set qStar := p - 1
  set mb := j / treeB2 L
  set b := mb / treeR L
  set c := mb % treeR L
  have hnm := treeNMac_mul_ge (m := m) hL
  have hmulB : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
    simp only [treeB1_eq]; ring
  have hmb_lt : mb < (treeNMac m L + 1) * treeR L := by
    dsimp only [mb]; rw [Nat.div_lt_iff_lt_mul hB2, hmulB]
    have : (treeNMac m L + 1) * treeB1 L = treeNMac m L * treeB1 L + treeB1 L := by ring
    omega
  have hb_eq_div : b = j / treeB1 L := by
    simp only [b, mb, treeB1_eq]; rw [Nat.div_div_eq_div_mul]
  have hb_lt : b < treeNMac m L := by
    rw [hb_eq_div, Nat.div_lt_iff_lt_mul hB1_pos]; omega
  have hmb_mul_le : mb * treeB2 L ≤ j := Nat.div_mul_le_self j (treeB2 L)
  have hb_dm : b * treeR L + c = mb := by
    dsimp only [b, c]; have := Nat.div_add_mod mb (treeR L); rwa [Nat.mul_comm] at this
  have hmb_w : mb < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hj_w
  have hb_w : b < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hmb_w
  have hc_w : c < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hmb_w
  have hbN : b * treeB1 L ≤ 2 * (m + 1) := by
    have := Nat.div_mul_le_self j (treeB1 L); rw [hb_eq_div]; omega
  have hstepB_exc := tree_step_exc_bounds (L := L) T (a := b * treeB1 L) (k := j)
    (span := treeB1 L) (by rw [hb_eq_div]; exact Nat.div_mul_le_self _ _) hj_lt
    (by rw [hb_eq_div]; have hdm := Nat.div_add_mod j (treeB1 L)
        have hmd := Nat.mod_lt j hB1_pos; rw [Nat.mul_comm] at hdm; omega)
    (bpListOfTree_openPos T v)
  rw [bpExcess_openPos T v] at hstepB_exc
  have hexcB_raw : (treeMacroExc T L)[b]'(by simp [treeMacroExc_eq]; omega) =
      2 * ((treeBpPad T L).take (b * treeB1 L)).count true - b * treeB1 L :=
    treeMacroExc_getElem_eq T (by omega) hbN
  set excB := (treeMacroExc T L)[b]'(by simp [treeMacroExc_eq]; omega)
  set wordB := readBits (treeMacroMinWords T L) (b * treeWminWord L) (treeWminWord L)
  obtain ⟨_, evResB⟩ := evalTreeBwdBlock lay hEnv hw henc heDv hdv_le hb_lt
    (Nat.mod_lt mb hr_pos).le (by rw [treeMacroExc_getElem_eq T (by omega) hbN]; omega)
    (by simp only [treeTgtSpan_eq]; rw [treeMacroExc_getElem_eq T (by omega) hbN]; omega)
    (evalDenseVar heB hb_w)
    (evalDenseVar (env := Function.update env regTrExcB excB) (v := regTrB) (val := b)
      (by rw [Function.update_of_ne (by decide)]; exact heB) hb_w)
    (evalDenseVar (env := Function.update (Function.update env regTrExcB excB) regTrWord wordB)
      (v := regTrC) (val := c)
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
          exact heC) hc_w)
  set resB := lastLtVal (treeWexc L) wordB (d_v + treeB1 L - excB) c
  have hresB_w : resB < 2 ^ w := evalExpr_val_lt evResB
  set e8 := Function.update env regTrResB resB
  have hE8 := hEnv.update_outside regTrResB resB (Or.inr (by decide))
  have heB8 : e8 regTrB = b := by dsimp only [e8]; rw [Function.update_of_ne (by decide)]; exact heB
  have heDv8 : e8 regTrDv = d_v := by
    dsimp only [e8]; rw [Function.update_of_ne (by decide)]; exact heDv
  have heJ8 : e8 regTrJ = j := by dsimp only [e8]; rw [Function.update_of_ne (by decide)]; exact heJ
  have evCmpB := evalExpr_lt hw1 (evalDenseConst
    (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e8 0 (Nat.two_pow_pos _))
    (evalDenseVar (env := e8) (v := regTrResB) (val := resB) (by simp [e8]) hresB_w)
  by_cases hInB : b * treeB1 L ≤ qStar
  · -- Case B: `qStar` lies in `[b * B₁, mb * B₂)`!
    set cStar := (qStar - b * treeB1 L) / treeB2 L
    have hcStar_lt : cStar < c := by
      dsimp only [cStar]; rw [Nat.div_lt_iff_lt_mul hB2]
      have h1 : b * treeB1 L + c * treeB2 L = mb * treeB2 L := by
        calc b * treeB1 L + c * treeB2 L = (b * treeR L + c) * treeB2 L := by
              simp only [treeB1_eq]; ring
          _ = mb * treeB2 L := by rw [hb_dm]
      omega
    have hmbStar_eq : b * treeR L + cStar = qStar / treeB2 L := by
      have h1 : (b * treeR L + cStar) * treeB2 L = b * treeB1 L + cStar * treeB2 L := by
        simp only [treeB1_eq]; ring
      have hdm := Nat.div_add_mod (qStar - b * treeB1 L) (treeB2 L)
      have hmd := Nat.mod_lt (qStar - b * treeB1 L) hB2
      have hdm2 := Nat.div_add_mod qStar (treeB2 L)
      have hmd2 := Nat.mod_lt qStar hB2
      dsimp only [cStar] at h1 hdm ⊢
      rw [Nat.mul_comm] at hdm hdm2
      have hlt1 : (b * treeR L + cStar) * treeB2 L ≤ qStar := by dsimp [cStar] at h1 ⊢; omega
      have hlt2 : qStar < (b * treeR L + cStar + 1) * treeB2 L := by
        rw [Nat.add_mul, Nat.one_mul]; dsimp [cStar] at h1 ⊢; omega
      have hlt_a : b * treeR L + cStar < qStar / treeB2 L + 1 :=
        Nat.lt_of_mul_lt_mul_right (a := treeB2 L) (by
          have : (qStar / treeB2 L + 1) * treeB2 L =
              qStar / treeB2 L * treeB2 L + treeB2 L := by ring
          omega)
      have hlt_b : qStar / treeB2 L < b * treeR L + cStar + 1 :=
        Nat.lt_of_mul_lt_mul_right (a := treeB2 L) (by omega)
      omega
    have hresB_eq : resB = cStar + 1 := by
      dsimp only [resB]
      refine lastLtVal_eq_succ_of_max hcStar_lt ?_ ?_
      · rw [treeMacroMinWords_slot_eq hL T hb_lt (lt_trans hcStar_lt (Nat.mod_lt mb hr_pos))]
        exact (treeMicroMinExc_lt_iff T hb_lt hbN (lt_trans hcStar_lt (Nat.mod_lt mb hr_pos))
          (by rw [treeMacroExc_getElem_eq T (by omega) hbN]; omega)
          (by rw [treeMacroExc_getElem_eq T (by omega) hbN]; omega)).mpr
          ⟨qStar % treeB2 L, Nat.mod_lt qStar hB2, by
            rw [hmbStar_eq]
            have hdm := Nat.div_add_mod qStar (treeB2 L); rw [Nat.mul_comm] at hdm; omega, by
            rw [hmbStar_eq]
            have hdm := Nat.div_add_mod qStar (treeB2 L); rw [Nat.mul_comm] at hdm
            rw [hdm, hq_exc]; omega⟩
      · intro k hk1 hk2
        rw [treeMacroMinWords_slot_eq hL T hb_lt (lt_trans hk2 (Nat.mod_lt mb hr_pos))]
        by_contra hlt
        have hlt' := (treeMicroMinExc_lt_iff T hb_lt hbN
          (lt_trans hk2 (Nat.mod_lt mb hr_pos))
          (by rw [treeMacroExc_getElem_eq T (by omega) hbN]; omega)
          (by rw [treeMacroExc_getElem_eq T (by omega) hbN]; omega)).mp (Nat.lt_of_not_ge hlt)
        obtain ⟨t, ht, _, hltE⟩ := hlt'
        have hpos_gt : qStar < (b * treeR L + k) * treeB2 L + t := by
          have h1 : (qStar / treeB2 L + 1) * treeB2 L ≤ (b * treeR L + k) * treeB2 L :=
            Nat.mul_le_mul_right _ (by omega)
          have hdm := Nat.div_add_mod qStar (treeB2 L); have hmd := Nat.mod_lt qStar hB2
          rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.mul_comm] at hdm; omega
        have hpos_lt : (b * treeR L + k) * treeB2 L + t < j := by
          have h1 : (b * treeR L + k) * treeB2 L + t < (b * treeR L + c) * treeB2 L := by
            have ha : (b * treeR L + k + 1) * treeB2 L ≤ (b * treeR L + c) * treeB2 L :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at ha; omega
          rw [hb_dm] at h1; omega
        have := hafter_q _ hpos_gt hpos_lt; omega
    have hresB_pos : 0 < resB := by rw [hresB_eq]; exact Nat.succ_pos _
    simp only [hresB_pos, ↓reduceIte] at evCmpB
    set mbB := b * treeR L + cStar
    have hmbB_lt : mbB < (treeNMac m L + 1) * treeR L := lt_trans (by omega : mbB < mb) hmb_lt
    have hmbB_w : mbB < 2 ^ w := lt_trans (by omega : mbB < mb) hmb_w
    obtain ⟨_, evR8⟩ := evalTrHdrEq S_work scratch text lay hE8 hw henc 1 (by decide) (treeR L) rfl
    have evMbB := evalExpr_eAdd
      (evalExpr_eMul (evalDenseVar heB8 hb_w) evR8 (by omega))
      (evalExpr_eSub (evalDenseVar (env := e8) (v := regTrResB) (val := resB)
          (by simp [e8]) hresB_w)
        (evalDenseConst (enc := enc) (S_work := S_work) (scratch := scratch) (text := text)
          e8 1 (Nat.one_lt_two_pow (by omega : w ≠ 0))))
      (by rw [show b * treeR L + (resB - 1) = mbB by omega]; exact hmbB_w)
    rw [show b * treeR L + (resB - 1) = mbB by omega] at evMbB
    set e9 := Function.update e8 regTrMbB mbB
    have hE9 := hE8.update_outside regTrMbB mbB (Or.inr (by decide))
    have heDv9 : e9 regTrDv = d_v := by
      dsimp only [e9]; rw [Function.update_of_ne (by decide)]; exact heDv8
    have hspecB := treeLarge_bwd_in_micro hL T hmbB_lt le_rfl (by
      have h1 : (mbB + 1) * treeB2 L ≤ mb * treeB2 L := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega)
      (by rw [show mbB = qStar / treeB2 L from hmbStar_eq]; exact Nat.div_mul_le_self _ _)
      (by rw [show mbB = qStar / treeB2 L from hmbStar_eq]
          have hdm := Nat.div_add_mod qStar (treeB2 L); have hmd := Nat.mod_lt qStar hB2
          rw [Nat.mul_comm] at hdm; omega)
      (by omega) hq_exc (by omega) (fun k h1 h2 _ => hafter_q k h1 (by
        have h3 : (mbB + 1) * treeB2 L ≤ mb * treeB2 L := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h3; omega))
    obtain ⟨_, evB2_9a⟩ :=
      evalTrHdrEq S_work scratch text lay hE9 hw henc 0 (by decide) (treeB2 L) rfl
    obtain ⟨_, evB2_9b⟩ := evalTrHdrEq S_work scratch text lay
      (hE9.update_outside regTrMb mbB (Or.inr (by decide))) hw henc 0 (by decide) (treeB2 L) rfl
    obtain ⟨_, evMicB⟩ := evalTreeBwdMicro lay hE9 hw henc heDv9 hdv_le hmbB_lt le_rfl
      hspecB.1 hspecB.2.1
      (evalDenseVar (env := e9) (v := regTrMbB) (val := mbB) (by simp [e9]) hmbB_w) evB2_9b
    rw [hspecB.2.2] at evMicB
    have hmbB_mul_le : mbB * treeB2 L ≤ j := by
      have h1 : mbB * treeB2 L ≤ mb * treeB2 L := Nat.mul_le_mul_right _ (by omega)
      omega
    have evP := evalExpr_eAdd
      (evalExpr_eMul (evalDenseVar (env := e9) (v := regTrMbB) (val := mbB) (by simp [e9]) hmbB_w)
        evB2_9a (by omega))
      evMicB (by
        have : mbB * treeB2 L ≤ qStar := by
          rw [show mbB = qStar / treeB2 L from hmbStar_eq]; exact Nat.div_mul_le_self _ _
        omega)
    rw [show mbB * treeB2 L + (qStar - mbB * treeB2 L + 1) = p by
      have : mbB * treeB2 L ≤ qStar := by
        rw [show mbB = qStar / treeB2 L from hmbStar_eq]; exact Nat.div_mul_le_self _ _
      omega] at evP
    exact ⟨_, evalExpr_letIn evResB
      (evalExpr_ite_true evCmpB (by decide) (evalExpr_letIn evMbB evP))⟩
  · -- `qStar < b * B₁`, so `resB = 0`!
    have hresB_0 : resB = 0 := by
      dsimp only [resB]; rw [lastLtVal_eq_zero_iff]
      intro k hk
      rw [treeMacroMinWords_slot_eq hL T hb_lt (lt_trans hk (Nat.mod_lt mb hr_pos))]
      by_contra hlt
      have hlt' := (treeMicroMinExc_lt_iff T hb_lt hbN (lt_trans hk (Nat.mod_lt mb hr_pos))
        (by rw [treeMacroExc_getElem_eq T (by omega) hbN]; omega)
        (by rw [treeMacroExc_getElem_eq T (by omega) hbN]; omega)).mp (Nat.lt_of_not_ge hlt)
      obtain ⟨t, ht, _, hltE⟩ := hlt'
      have hpos_gt : qStar < (b * treeR L + k) * treeB2 L + t := by
        have : b * treeB1 L ≤ (b * treeR L + k) * treeB2 L := by
          simp only [treeB1_eq]; rw [Nat.add_mul]; nlinarith only
        omega
      have hpos_lt : (b * treeR L + k) * treeB2 L + t < j := by
        have h1 : (b * treeR L + k + 1) * treeB2 L ≤ (b * treeR L + c) * treeB2 L :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul, hb_dm] at h1; omega
      have := hafter_q _ hpos_gt hpos_lt; omega
    simp only [hresB_0, lt_self_iff_false, ↓reduceIte] at evCmpB
    have hsExc : HasSlice enc
        (base + (treeLargeHeader T L)[30]'(by rw [length_treeLargeHeader]; decide))
        (encodeArray (treeWpos L) (treeMacroExc T L)) := lay.chunkSlice 10 (by decide)
    have hexc_len : (treeMacroExc T L).length = treeNMac m L + 1 := by simp [treeMacroExc_eq]
    have hexc_fit := encodeArray_slot_fit (W := treeWpos L) (b := b) (by rw [hexc_len]; omega)
    obtain ⟨_, evBaseExc8⟩ :=
      evalTrBase S_work scratch text lay hE8 hw henc 30 (by decide) (by decide)
    obtain ⟨_, evWpos8⟩ :=
      evalTrHdrEq S_work scratch text lay hE8 hw henc 5 (by decide) (treeWpos L) rfl
    obtain ⟨_, evExc8⟩ := evalExpr_eReadArr evBaseExc8 (evalDenseVar heB8 hb_w) evWpos8
      hWpos_w (hasSlice_slot_le hsExc hexc_fit) (by have := hsExc.le_length; omega)
    have hexc_vlt : excB < 2 ^ treeWpos L := by
      rw [hexcB_raw]; have := treeBpPad_take_count_le (L := L) T (b * treeB1 L); omega
    rw [hasSlice_readBits_encodeArray hsExc (i := b) (by rw [hexc_len]; omega) hexc_vlt] at evExc8
    set e9 := Function.update e8 regTrExcB excB
    have hE9 := hE8.update_outside regTrExcB excB (Or.inr (by decide))
    have heB9 : e9 regTrB = b := by
      dsimp only [e9]; rw [Function.update_of_ne (by decide)]; exact heB8
    have heDv9 : e9 regTrDv = d_v := by
      dsimp only [e9]; rw [Function.update_of_ne (by decide)]; exact heDv8
    have heJ9 : e9 regTrJ = j := by
      dsimp only [e9]; rw [Function.update_of_ne (by decide)]; exact heJ8
    have evCmpExc := evalExpr_lt (enc := enc) (S_work := S_work) (scratch := scratch)
      (text := text) hw1
      (evalDenseVar (env := e9) (v := regTrExcB) (val := excB) (by simp [e9])
        (evalExpr_val_lt evExc8))
      (evalDenseVar heDv9 (by omega))
    have hb_pos : 0 < b := by
      by_contra h0; have : b = 0 := by omega
      rw [this, Nat.zero_mul] at hInB; omega
    have hexcB_pred : excB = bpExcess T (b * treeB1 L - 1) :=
      treeMacroExc_eq_bpExcess_pred hL T hb_pos (by
        have : b * treeB1 L ≤ j := by rw [hb_eq_div]; exact Nat.div_mul_le_self _ _
        omega)
    by_cases hAtBnd : p = b * treeB1 L
    · have hexc_lt : excB < d_v := by
        have hpred : b * treeB1 L - 1 = qStar := by dsimp only [qStar]; omega
        rw [hexcB_pred, hpred, hq_exc]; omega
      simp only [hexc_lt, ↓reduceIte] at evCmpExc
      obtain ⟨_, evB1_9⟩ :=
        evalTrHdrEq S_work scratch text lay hE9 hw henc 2 (by decide) (treeB1 L) rfl
      have evP := evalExpr_eMul (evalDenseVar heB9 hb_w) evB1_9 (by omega)
      rw [← hAtBnd] at evP
      exact ⟨_, evalExpr_letIn evResB (evalExpr_ite_false evCmpB (evalExpr_letIn evExc8
        (evalExpr_ite_true evCmpExc (by decide) evP)))⟩
    · have hp_lt_bB1 : p < b * treeB1 L := by dsimp only [qStar] at hInB; omega
      have hexc_ge : ¬ excB < d_v := by
        rw [hexcB_pred]
        have := (bpExcess_parent_spec T hv).2.1 (b * treeB1 L - 1) (by omega) (by
          have : b * treeB1 L ≤ j := by rw [hb_eq_div]; exact Nat.div_mul_le_self _ _
          omega)
        omega
      simp only [hexc_ge, ↓reduceIte] at evCmpExc
      have hfar : openPos T (T.parent v) / treeB1 L < openPos T v / treeB1 L := by
        have h1 : p / treeB1 L < b := (Nat.div_lt_iff_lt_mul hB1_pos).mpr hp_lt_bB1
        rwa [hb_eq_div] at h1
      obtain ⟨_, evFar⟩ := evalTreeParentLargeFar lay hE9 hw henc hv hdv_ge2 hfar heDv9 heJ9
      exact ⟨_, evalExpr_letIn evResB (evalExpr_ite_false evCmpB (evalExpr_letIn evExc8
        (evalExpr_ite_false evCmpExc evFar)))⟩

/-- Exact `O(1)` Word-RAM evaluation of `treeParentLargeExpr` on any non-root vertex `v`. -/
theorem evalTreeParentLarge {m L w S_work base : ℕ} {enc : List Bool} {T : RootedTreeDFS m}
    {scratch : ℕ → ℕ} {text : List ℕ} {env : ℕ → ℕ} {v : Fin (m + 1)}
    (lay : TreeLargeLayout enc T L base) (hEnv : TreeLargeEnv (m := m) L base env)
    (hw : 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w) (henc : enc.length + 16 < 2 ^ w)
    (hv : 0 < v.val) (heV : env regTrV = v.val) :
    ∃ t, evalExpr w enc S_work scratch text env treeParentLargeExpr =
      some ((T.parent v).val, t) := by
  have hL := lay.hL
  have hL_eq := lay.hL_eq
  obtain ⟨hw50, h6Lw, hWhdr, _, h64, _, h2L20⟩ := treeLarge_word_bounds hL_eq hL hw
  obtain ⟨hw1, hB2, hr_pos, hB1_pos, hm_lt, h2m_lt, hN_w⟩ := treeParent_basic_bounds hL hL_eq hw
  have hWpos_w : treeWpos L ≤ w := by simp only [treeWpos_eq, treeWhdr_eq] at hWhdr ⊢; omega
  -- Step 0: compute `j = openPos T v` and `d_v = 2 * v - j = T.depth v`
  obtain ⟨_, evJ⟩ := evalTreeSelectV lay hEnv hw henc heV
  set j := openPos T v
  have hj_lt : j < 2 * (m + 1) := openPos_lt T v
  have hj_w : j < 2 ^ w := lt_trans hj_lt (by omega)
  set e1 := Function.update env regTrJ j
  have hE1 := hEnv.update_outside regTrJ j (Or.inr (by decide))
  have heV1 : e1 regTrV = v.val := by
    dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact heV
  have hdv_eq : 2 * v.val - j = T.depth v := by
    have h1 := bpExcess_openPos T v
    rw [bpExcess_eq, rank1_bpOfTree_openPos] at h1
    dsimp only [j]; omega
  have hdv_pos : 1 ≤ T.depth v := by rw [T.depth_pos hv]; omega
  have hdv_le : T.depth v ≤ m + 1 := (T.depth_le_val v).trans (by have := v.isLt; omega)
  have evDv := evalExpr_eSub
    (evalExpr_eMul (evalDenseConst
      (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e1 2 (by omega))
      (evalDenseVar heV1 (by have := v.isLt; omega)) (by have := v.isLt; omega))
    (evalDenseVar (env := e1) (v := regTrJ) (val := j) (by simp [e1]) hj_w)
  rw [hdv_eq] at evDv
  set d_v := T.depth v
  set e2 := Function.update e1 regTrDv d_v
  have hE2 := hE1.update_outside regTrDv d_v (Or.inr (by decide))
  have heJ2 : e2 regTrJ = j := by
    dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
  have evDv1 := evalExpr_eq hw1
    (evalDenseVar (env := e2) (v := regTrDv) (val := d_v) (by simp [e2]) (by omega))
    (evalDenseConst
      (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e2 1
        (Nat.one_lt_two_pow (by omega : w ≠ 0)))
  by_cases hd1 : d_v = 1
  · -- Root-child branch (`T.depth v = 1 ⇒ T.parent v = 0`)
    simp only [hd1, ↓reduceIte] at evDv1
    have hpar0 : (T.parent v).val = 0 := by
      have h1 : T.depth (T.parent v) = 0 := by have := T.depth_pos hv; dsimp [d_v] at hd1; omega
      by_contra hne
      have h2 := T.depth_pos (v := T.parent v) (Nat.pos_of_ne_zero hne)
      omega
    rw [hpar0]
    exact ⟨_, evalExpr_letIn evJ (evalExpr_letIn evDv
      (evalExpr_ite_true evDv1 (by decide) (evalDenseConst
        (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e2 0 (Nat.two_pow_pos
          _))))⟩
  · -- Deep branch (`2 ≤ d_v`, so `0 < p = openPos T (T.parent v)`, `q* = p - 1` exists!)
    simp only [hd1, ↓reduceIte] at evDv1
    have hdv_ge2 : 2 ≤ d_v := by omega
    set p := openPos T (T.parent v)
    obtain ⟨hpar_pos, hp_pos, hp_lt_j, hp_lt_N, hq_exc, hafter_q⟩ :=
      parent_openPos_bounds T hv hdv_ge2
    set qStar := p - 1
    -- Bind `mb = j / B₂`, `off = j % B₂`, `b = mb / r`, `c = mb % r`
    set mb := j / treeB2 L
    set off := j % treeB2 L
    set b := mb / treeR L
    set c := mb % treeR L
    have hnm := treeNMac_mul_ge (m := m) hL
    have hnm1 : treeNMac m L * treeB1 L + treeB1 L = (treeNMac m L + 1) * treeB1 L := by ring
    have hmulB : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
      simp only [treeB1_eq]; ring
    have hmb_lt : mb < (treeNMac m L + 1) * treeR L := by
      dsimp only [mb]; rw [Nat.div_lt_iff_lt_mul hB2, hmulB]; omega
    have hb_eq_div : b = j / treeB1 L := by
      simp only [b, mb, treeB1_eq]; rw [Nat.div_div_eq_div_mul]
    have hb_lt : b < treeNMac m L := by
      rw [hb_eq_div, Nat.div_lt_iff_lt_mul hB1_pos]; omega
    have hmb_dm : mb * treeB2 L + off = j := by
      dsimp only [mb, off]; have := Nat.div_add_mod j (treeB2 L); rwa [Nat.mul_comm] at this
    have hb_dm : b * treeR L + c = mb := by
      dsimp only [b, c]; have := Nat.div_add_mod mb (treeR L); rwa [Nat.mul_comm] at this
    have hb_mul_eq : b * treeB1 L + c * treeB2 L = mb * treeB2 L := by
      simp only [treeB1_eq]; rw [← hb_dm]; ring
    have hmb_w : mb < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hj_w
    have hoff_w : off < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hj_w
    have hb_w : b < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hmb_w
    have hc_w : c < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hmb_w
    obtain ⟨_, evB2_2⟩ := evalTrHdrEq
      S_work scratch text lay hE2 hw henc 0 (by decide) (treeB2 L) rfl
    have evMb := evalExpr_eDiv (evalDenseVar heJ2 hj_w) evB2_2
    set e3 := Function.update e2 regTrMb mb
    have hE3 := hE2.update_outside regTrMb mb (Or.inr (by decide))
    have heJ3 : e3 regTrJ = j := by
      dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heJ2
    obtain ⟨_, evB2_3⟩ := evalTrHdrEq
      S_work scratch text lay hE3 hw henc 0 (by decide) (treeB2 L) rfl
    have evOff := evalExpr_eMod (evalDenseVar heJ3 hj_w) evB2_3
    set e4 := Function.update e3 regTrOff off
    have hE4 := hE3.update_outside regTrOff off (Or.inr (by decide))
    have heMb4 : e4 regTrMb = mb := by
      dsimp only [e4]; rw [Function.update_of_ne (by decide)]; simp [e3]
    obtain ⟨_, evR4⟩ := evalTrHdrEq S_work scratch text lay hE4 hw henc 1 (by decide) (treeR L) rfl
    have evB := evalExpr_eDiv (evalDenseVar heMb4 hmb_w) evR4
    set e5 := Function.update e4 regTrB b
    have hE5 := hE4.update_outside regTrB b (Or.inr (by decide))
    have heMb5 : e5 regTrMb = mb := by
      dsimp only [e5]; rw [Function.update_of_ne (by decide)]; exact heMb4
    obtain ⟨_, evR5⟩ := evalTrHdrEq S_work scratch text lay hE5 hw henc 1 (by decide) (treeR L) rfl
    have evC := evalExpr_eMod (evalDenseVar heMb5 hmb_w) evR5
    set e6 := Function.update e5 regTrC c
    have hE6 := hE5.update_outside regTrC c (Or.inr (by decide))
    have heMb6 : e6 regTrMb = mb := by
      dsimp only [e6]; rw [Function.update_of_ne (by decide)]; exact heMb5
    have heOff6 : e6 regTrOff = off := by
      dsimp only [e6, e5]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; simp [e4]
    have heB6 : e6 regTrB = b := by
      dsimp only [e6]; rw [Function.update_of_ne (by decide)]; simp [e5]
    have heDv6 : e6 regTrDv = d_v := by
      dsimp only [e6, e5, e4, e3]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; simp [e2]
    have heJ6 : e6 regTrJ = j := by
      dsimp only [e6, e5, e4]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact heJ3
    -- Step A: evaluate `resA = treeBwdMicroExpr mb off`
    have hstepA_exc := tree_step_exc_bounds (L := L) T (a := mb * treeB2 L) (k := j)
      (span := treeB2 L) (by omega) hj_lt (by have := Nat.mod_lt j hB2; omega)
      (bpListOfTree_openPos T v)
    rw [bpExcess_openPos T v] at hstepA_exc
    obtain ⟨_, evResA⟩ := evalTreeBwdMicro lay hE6 hw henc heDv6 hdv_le hmb_lt
      (Nat.mod_lt j hB2).le (by omega) (by simp only [treeRelTSpan_eq]; omega)
      (evalDenseVar heMb6 hmb_w)
      (evalDenseVar (env := Function.update e6 regTrMb mb) (v := regTrOff) (val := off)
        (by rw [Function.update_of_ne (by decide)]; exact heOff6) hoff_w)
    set excM_A := 2 * ((treeBpPad T L).take (mb * treeB2 L)).count true - mb * treeB2 L
    set pat_A := readBits (treeBpPad T L) (mb * treeB2 L) (treeB2 L)
    set resA := bwdLeafVal (treeB2 L) pat_A off (d_v + treeB2 L - excM_A)
    have hresA_w : resA < 2 ^ w := evalExpr_val_lt evResA
    set e7 := Function.update e6 regTrResA resA
    have hE7 := hE6.update_outside regTrResA resA (Or.inr (by decide))
    have heMb7 : e7 regTrMb = mb := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact heMb6
    have heB7 : e7 regTrB = b := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact heB6
    have heC7 : e7 regTrC = c := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; simp [e6]
    have heDv7 : e7 regTrDv = d_v := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact heDv6
    have heJ7 : e7 regTrJ = j := by
      dsimp only [e7]; rw [Function.update_of_ne (by decide)]; exact heJ6
    -- Prove the 3-step `ite` tree evaluates to `p = openPos T (T.parent v)`!
    have evP_branch : ∃ t, evalExpr w enc S_work scratch text e7
        (.ite (.lt (.const 0) (.var regTrResA))
          (eAdd (eMul (.var regTrMb) (eTrHdr 0)) (.var regTrResA))
          (RamExpr.letIn regTrResB (treeBwdBlockExpr (.var regTrB) (.var regTrC))
            (.ite (.lt (.const 0) (.var regTrResB))
              (RamExpr.letIn regTrMbB
                (eAdd (eMul (.var regTrB) (eTrHdr 1)) (eSub (.var regTrResB) (.const 1)))
                (eAdd (eMul (.var regTrMbB) (eTrHdr 0))
                  (treeBwdMicroExpr (.var regTrMbB) (eTrHdr 0))))
              (RamExpr.letIn regTrExcB (eReadArr (eTrBase 30) (.var regTrB) (eTrHdr 5))
                (.ite (.lt (.var regTrExcB) (.var regTrDv))
                  (eMul (.var regTrB) (eTrHdr 2))
                  (RamExpr.letIn regTrPr
                    (callDense denseRankExpr (eTrBase 32) (eTrHdr 15) (.var regTrJ))
                  (RamExpr.letIn regTrBStar
                    (eReadArr (eTrBase 33) (eSub (.var regTrPr) (.const 1)) (eTrHdr 5))
                  (RamExpr.letIn regTrResB (treeBwdBlockExpr (.var regTrBStar) (eTrHdr 1))
                    (.ite (.eq (.var regTrResB) (.const 0))
                      (eMul (.var regTrBStar) (eTrHdr 2))
                      (RamExpr.letIn regTrMbB
                        (eAdd (eMul (.var regTrBStar) (eTrHdr 1))
                          (eSub (.var regTrResB) (.const 1)))
                        (eAdd (eMul (.var regTrMbB) (eTrHdr 0))
                          (treeBwdMicroExpr (.var regTrMbB) (eTrHdr 0))))))))))))) =
        some (p, t) := by
      have evCmpA := evalExpr_lt hw1 (evalDenseConst
        (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e7 0 (Nat.two_pow_pos
          _))
        (evalDenseVar (env := e7) (v := regTrResA) (val := resA) (by simp [e7]) hresA_w)
      by_cases hInA : mb * treeB2 L ≤ qStar
      · -- Case A: `qStar` is inside microblock `mb`!
        have hspecA := treeLarge_bwd_in_micro hL T hmb_lt (Nat.mod_lt j hB2).le (by omega)
          hInA (by omega) (by omega) hq_exc (by omega) (fun k h1 h2 _ => hafter_q k h1 (by omega))
        have hresA_eq : resA = qStar - mb * treeB2 L + 1 := hspecA.2.2
        have hresA_pos : 0 < resA := by omega
        simp only [hresA_pos, ↓reduceIte] at evCmpA
        obtain ⟨_, evB2_7⟩ := evalTrHdrEq
          S_work scratch text lay hE7 hw henc 0 (by decide) (treeB2 L) rfl
        have evP := evalExpr_eAdd
          (evalExpr_eMul (evalDenseVar heMb7 hmb_w) evB2_7 (by omega))
          (evalDenseVar (env := e7) (v := regTrResA) (val := resA) (by simp [e7]) hresA_w)
          (by omega)
        rw [show mb * treeB2 L + resA = p by omega] at evP
        exact ⟨_, evalExpr_ite_true evCmpA (by decide) evP⟩
      · -- Not in microblock `mb`: `qStar < mb * B₂`, so `resA = 0`!
        have hresA_0 : resA = 0 := by
          dsimp only [resA]; rw [bwdLeafVal_eq_zero_iff]
          intro t ht
          have hfitBp : mb * treeB2 L + treeB2 L ≤ (treeBpPad T L).length := by
            rw [length_treeBpPad hL T]
            have h1 := Nat.mul_le_mul_right (treeB2 L) hmb_lt
            rw [Nat.succ_mul, hmulB] at h1; exact h1
          have hpop := popPrefixVal_readBits_eq (treeBpPad T L) hfitBp
            (lt_trans ht (Nat.mod_lt j hB2))
          have hsub := bpExcess_sub_interval (L := L) T (a := mb * treeB2 L)
            (k := mb * treeB2 L + t) (by omega) (by omega)
          have ha := hafter_q (mb * treeB2 L + t) (by omega) (by omega)
          have hdiff : mb * treeB2 L + t + 1 - mb * treeB2 L = t + 1 := by omega
          rw [hdiff] at hsub
          dsimp only [pat_A, excM_A] at hsub ⊢
          rw [hpop]; omega
        simp only [hresA_0, lt_self_iff_false, ↓reduceIte] at evCmpA
        obtain ⟨_, evNM⟩ := evalTreeParentLargeNotMicro lay hE7 hw henc hv hdv_ge2 hInA heDv7 heJ7
          heB7 heC7
        exact ⟨_, evalExpr_ite_false evCmpA evNM⟩
    obtain ⟨_, evP⟩ := evP_branch
    set e8 := Function.update e7 regTrP p
    have hE8 := hE7.update_outside regTrP p (Or.inr (by decide))
    obtain ⟨_, evRkP⟩ := evalTreeRankAt lay hE8 hw henc hp_lt_N
      (evalDenseVar (env := e8) (v := regTrP) (val := p) (by simp [e8])
        (lt_trans hp_lt_N (by omega)))
    rw [rank1_bpOfTree_openPos T (T.parent v)] at evRkP
    have evAns := evalExpr_eSub evRkP
      (evalDenseConst
        (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e8 1
          (Nat.one_lt_two_pow (by omega : w ≠ 0)))
    rw [Nat.add_sub_cancel] at evAns
    exact ⟨_, evalExpr_letIn evJ (evalExpr_letIn evDv (evalExpr_ite_false evDv1
      (evalExpr_letIn evMb (evalExpr_letIn evOff (evalExpr_letIn evB (evalExpr_letIn evC
        (evalExpr_letIn evResA (evalExpr_letIn evP evAns))))))))⟩

/-! ## Unified encoding `encodeSuccinctTree` and Lemma 3 (`lemma_succinct_tree`) -/

/-- Unified 1-bit-tagged succinct encoding of any `T : RootedTreeDFS m` (`≤ 2m + treeOverhead m`
bits): tag `0` uses a direct fixed-width parent array for `Nat.log 2 (m + 1) < denseThresholdL`,
and tag `1` uses the height-1 BP structure `encodeTreeLarge`. -/
noncomputable def encodeSuccinctTree {m : ℕ} (T : RootedTreeDFS m) : List Bool :=
  if Nat.log 2 (m + 1) < denseThresholdL then
    let wPar := Nat.log 2 (m + 1) + 1
    encodeNat 1 0 ++ encodeNat 27 wPar ++
      encodeArray wPar ((List.range (m + 1)).map fun v =>
        if hv : v < m + 1 then (T.parent ⟨v, hv⟩).val else 0)
  else
    encodeNat 1 1 ++ encodeTreeLarge T (Nat.log 2 (m + 1))

/-- Universal non-asymptotic version of Lemma 3 (`lemma:succinct_tree`, `main.tex:180-183`):
every DFS-numbered tree `T : RootedTreeDFS m` is encoded in at most `2m + treeOverhead m` bits
(`treeOverhead m = o(m)`) with exact `O(1)` Word-RAM `parent(v)` via `treeParentExpr`. -/
theorem lemma_succinct_tree_explicit {m : ℕ} (T : RootedTreeDFS m) :
    ((encodeSuccinctTree T).length : ℝ) ≤ 2 * (m : ℝ) + treeOverhead m ∧
    (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
      2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
      enc.length + 16 < 2 ^ w →
      HasSlice enc base (encodeSuccinctTree T) →
      ∀ (env : ℕ → ℕ),
        env regDenseBase = base → env regDenseHb = denseHb (2 * (m + 1)) →
        ∀ (v : Fin (m + 1)), env regDenseArg = v.val →
          ∃ t ≤ treeParentExpr.stepBound,
            evalExpr w enc S_work scratch text env treeParentExpr =
              some ((T.parent v).val, t)) := by
  have hw_basic : ∀ {w : ℕ}, 2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
      50 ≤ w ∧ denseHb (2 * (m + 1)) ≤ w ∧ m + 16 < 2 ^ w ∧
      Nat.log 2 (m + 1) + 1 ≤ w := fun {w} hw => by
    have h50 : 50 ≤ w :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hw)
    have hN64 : 64 * (2 * (m + 1) + 16) ^ 4 ≤ 2 ^ w := by
      have h1 : (2 * (m + 1) + 16) ^ 4 ≤ (2 * (m + 16)) ^ 4 :=
        Nat.pow_le_pow_left (by omega) 4
      have h2 : (2 * (m + 16)) ^ 4 = 16 * (m + 16) ^ 4 := by ring
      have h3 : (m + 16) ^ 4 ≤ (m + 16) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : 64 * 16 ≤ 2 ^ 50 := by decide
      calc 64 * (2 * (m + 1) + 16) ^ 4 ≤ 64 * (16 * (m + 16) ^ 4) := by
              rw [← h2]; exact Nat.mul_le_mul_left 64 h1
        _ = (64 * 16) * (m + 16) ^ 4 := by ring
        _ ≤ 2 ^ 50 * (m + 16) ^ 6 := Nat.mul_le_mul h4 h3
        _ ≤ 2 ^ w := hw
    have hm16 : m + 16 < 2 ^ w := by
      have h1 : m + 16 ≤ (m + 16) ^ 6 := le_self_pow₀ (by omega) (by decide)
      have h2 : 1 < 2 ^ 50 := by decide
      nlinarith only [hw, h1, h2]
    have hlog_w : Nat.log 2 (m + 1) + 1 ≤ w := by
      have h1 : 2 ^ (Nat.log 2 (m + 1) + 1) ≤ 2 * (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (two_pow_log_le (Nat.succ_pos m))
      have h2 : 2 * (m + 1) ≤ 2 ^ w := by
        have ha : 2 * (m + 1) ≤ 64 * (2 * (m + 1) + 16) ^ 4 := by
          have : 2 * (m + 1) ≤ (2 * (m + 1) + 16) ^ 4 :=
            le_trans (by omega) (le_self_pow₀ (by omega) (by decide))
          omega
        exact ha.trans hN64
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
    exact ⟨h50, denseHb_le_w hN64, hm16, hlog_w⟩
  by_cases hsm : Nat.log 2 (m + 1) < denseThresholdL
  · -- Small-tree regime (`tag = 0`)
    have henc_eq : encodeSuccinctTree T =
        encodeNat 1 0 ++ encodeNat 27 (Nat.log 2 (m + 1) + 1) ++
          encodeArray (Nat.log 2 (m + 1) + 1) ((List.range (m + 1)).map fun v =>
            if hv : v < m + 1 then (T.parent ⟨v, hv⟩).val else 0) := by
      simp [encodeSuccinctTree, hsm]
    refine ⟨?_, ?_⟩
    · rw [henc_eq, List.length_append, List.length_append, length_encodeNat, length_encodeNat,
        length_encodeArray, List.length_map, List.length_range]
      have hm_le : m + 1 ≤ 2 ^ denseThresholdL := by
        have h1 : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := lt_two_pow_log_succ (m + 1)
        exact h1.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hlen_le : 1 + 27 + (m + 1) * (Nat.log 2 (m + 1) + 1) ≤ treeSmallConst := by
        rw [treeSmallConst_eq]
        have hmul := Nat.mul_le_mul hm_le (by omega : Nat.log 2 (m + 1) + 1 ≤ denseThresholdL)
        exact Nat.add_le_add (by decide : 1 + 27 ≤ 28) hmul
      have hlen_R : ((1 + 27 + (m + 1) * (Nat.log 2 (m + 1) + 1) : ℕ) : ℝ) ≤
          (treeSmallConst : ℝ) := by exact_mod_cast hlen_le
      have hnn1 : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
      have hnn2 : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
      have hnn3 : (0 : ℝ) ≤ 3000000 * ((m : ℝ) + 1) *
          (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by positivity
      simp only [treeOverhead_eq]; linarith
    · intro w S_work base enc scratch text hw henc hs env eBase eHb v eArg
      obtain ⟨hw50, _, hm16, hlog_w⟩ := hw_basic hw
      have hw1 : 1 ≤ w := by omega
      rw [henc_eq] at hs
      have evArg0 := evalExpr_eq hw1 (evalDenseVar eArg (by have := v.isLt; omega))
        (evalDenseConst
          (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 0
            (Nat.two_pow_pos _))
      by_cases hv0 : v.val = 0
      · simp only [hv0, ↓reduceIte] at evArg0
        have hpar0 : (T.parent v).val = 0 := by
          have : v = 0 := Fin.ext hv0
          rw [this, T.parent_zero]; rfl
        rw [hpar0]
        have ev := evalExpr_ite_true (f :=
            RamExpr.letIn regTrTag (.readBits (.var regDenseBase) (.const 1))
            (RamExpr.letIn regTrBase (eAdd (.var regDenseBase) (.const 1))
              (.ite (.eq (.var regTrTag) (.const 0))
                (RamExpr.letIn regTrWpar (.readBits (.var regTrBase) (.const 27))
                  (eReadArr (eAdd (.var regTrBase) (.const 27))
                    (.var regDenseArg) (.var regTrWpar)))
                (RamExpr.letIn regTrWhdr (.readBits (.var regTrBase) (.var regDenseHb))
                (RamExpr.letIn regTrHdr (eAdd (.var regTrBase) (.var regDenseHb))
                (RamExpr.letIn regTrV (.var regDenseArg) treeParentLargeExpr))))))
          evArg0 (by decide) (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 0
              (Nat.two_pow_pos _))
        exact ⟨_, evalExpr_steps_le ev, ev⟩
      · simp only [hv0, ↓reduceIte] at evArg0
        set wPar := Nat.log 2 (m + 1) + 1
        have hwPar_lt : wPar < 2 ^ 27 := by
          have h1 : Nat.log 2 (m + 1) < 2 ^ 26 := by rwa [denseThresholdL_eq] at hsm
          dsimp only [wPar]; have : 2 ^ 27 = 2 * 2 ^ 26 := by decide
          omega
        have hsTag : HasSlice enc base (encodeNat 1 0) := hasSlice_left (hasSlice_left hs)
        have hsWpar : HasSlice enc (base + 1) (encodeNat 27 wPar) := by
          have h1 := hasSlice_right (hasSlice_left hs); rwa [length_encodeNat] at h1
        have hsArr : HasSlice enc (base + 1 + 27)
            (encodeArray wPar ((List.range (m + 1)).map fun u =>
              if hu : u < m + 1 then (T.parent ⟨u, hu⟩).val else 0)) := by
          have h1 := hasSlice_right hs
          rwa [List.length_append, length_encodeNat, length_encodeNat, ← Nat.add_assoc] at h1
        have hbase_w : base + 28 < 2 ^ w := by
          have := hsWpar.le_length; rw [length_encodeNat] at this; omega
        have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
          (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 1
              (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
          (by have := hsTag.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hsTag (by decide)] at evTag
        set e1 := Function.update env regTrTag 0
        have heB1 : e1 regDenseBase = base := by
          dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
        have evBase1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
          (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e1 1
              (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)
        set e2 := Function.update e1 regTrBase (base + 1)
        have heTag2 : e2 regTrTag = 0 := by
          dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
        have heArg2 : e2 regDenseArg = v.val := by
          dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eArg
        have evTag0 := evalExpr_eq hw1 (evalDenseVar heTag2 (Nat.two_pow_pos _))
          (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e2 0
              (Nat.two_pow_pos _))
        simp only [↓reduceIte] at evTag0
        have evWpar := evalExpr_readBits
          (evalDenseVar (env := e2) (v := regTrBase) (val := base + 1) (by simp [e2]) (by omega))
          (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e2 27
              (lt_of_lt_of_le (by decide : 27 < 2 ^ 50)
            (Nat.pow_le_pow_right (by decide) hw50)))
          (by omega) (by have := hsWpar.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hsWpar hwPar_lt] at evWpar
        set e3 := Function.update e2 regTrWpar wPar
        have heTB3 : e3 regTrBase = base + 1 := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
        have heArg3 : e3 regDenseArg = v.val := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heArg2
        have hfitA : v.val * wPar + wPar ≤
            (encodeArray wPar ((List.range (m + 1)).map fun u =>
              if hu : u < m + 1 then (T.parent ⟨u, hu⟩).val else 0)).length := by
          rw [length_encodeArray, List.length_map, List.length_range]
          have h1 := Nat.mul_le_mul_right wPar v.isLt; rwa [Nat.succ_mul] at h1
        obtain ⟨_, evAns⟩ := evalExpr_eReadArr
          (evalExpr_eAdd (evalDenseVar heTB3 (by omega))
            (evalDenseConst
              (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e3 27
                (lt_of_lt_of_le (by decide : 27 < 2 ^ 50)
              (Nat.pow_le_pow_right (by decide) hw50)))
            (by omega))
          (evalDenseVar heArg3 (by have := v.isLt; omega))
          (evalDenseVar (env := e3) (v := regTrWpar) (val := wPar) (by simp [e3])
            (evalExpr_val_lt evWpar))
          hlog_w (hasSlice_slot_le hsArr hfitA)
          (by have := hsArr.le_length; omega)
        have hpar_lt : (T.parent v).val < 2 ^ wPar :=
          lt_trans (T.parent v).isLt (lt_two_pow_log_succ (m + 1))
        have hrd := hasSlice_readBits_encodeArray hsArr (i := v.val) (by simp [v.isLt])
          (by simp only [List.getElem_map, List.getElem_range, v.isLt, ↓reduceDIte]; exact hpar_lt)
        simp only [List.getElem_map, List.getElem_range, v.isLt, ↓reduceDIte, Fin.eta] at hrd
        rw [hrd] at evAns
        have ev : ∃ t, evalExpr w enc S_work scratch text env treeParentExpr =
            some ((T.parent v).val, t) :=
          ⟨_, evalExpr_ite_false evArg0 (evalExpr_letIn evTag
            (evalExpr_letIn evBase1 (evalExpr_ite_true evTag0 (by decide)
              (evalExpr_letIn evWpar evAns))))⟩
        obtain ⟨t, ht⟩ := ev
        exact ⟨t, evalExpr_steps_le ht, ht⟩
  · -- Large-tree regime (`tag = 1`, `L = Nat.log 2 (m + 1) ≥ 2 ^ 26`)
    have hL : 2 ^ 26 ≤ Nat.log 2 (m + 1) := by
      have : denseThresholdL ≤ Nat.log 2 (m + 1) := by omega
      rwa [denseThresholdL_eq] at this
    set L := Nat.log 2 (m + 1)
    have henc_eq : encodeSuccinctTree T = encodeNat 1 1 ++ encodeTreeLarge T L := by
      simp [encodeSuccinctTree, hsm, L]
    refine ⟨?_, ?_⟩
    · rw [henc_eq, List.length_append, length_encodeNat, Nat.cast_add, Nat.cast_one]
      have h1 := (length_encodeTreeLarge_bounds T hL).1
      linarith
    · intro w S_work base enc scratch text hw henc hs env eBase eHb v eArg
      obtain ⟨hw50, hhb_w, hm16, _⟩ := hw_basic hw
      obtain ⟨_, _, hWhdr_w, _, _, _, _⟩ := treeLarge_word_bounds (L := L) rfl hL hw
      have hw1 : 1 ≤ w := by omega
      rw [henc_eq] at hs
      have evArg0 := evalExpr_eq hw1 (evalDenseVar eArg (by have := v.isLt; omega))
        (evalDenseConst
          (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 0
            (Nat.two_pow_pos _))
      by_cases hv0 : v.val = 0
      · simp only [hv0, ↓reduceIte] at evArg0
        have hpar0 : (T.parent v).val = 0 := by
          have : v = 0 := Fin.ext hv0
          rw [this, T.parent_zero]; rfl
        rw [hpar0]
        have ev := evalExpr_ite_true (f :=
            RamExpr.letIn regTrTag (.readBits (.var regDenseBase) (.const 1))
            (RamExpr.letIn regTrBase (eAdd (.var regDenseBase) (.const 1))
              (.ite (.eq (.var regTrTag) (.const 0))
                (RamExpr.letIn regTrWpar (.readBits (.var regTrBase) (.const 27))
                  (eReadArr (eAdd (.var regTrBase) (.const 27))
                    (.var regDenseArg) (.var regTrWpar)))
                (RamExpr.letIn regTrWhdr (.readBits (.var regTrBase) (.var regDenseHb))
                (RamExpr.letIn regTrHdr (eAdd (.var regTrBase) (.var regDenseHb))
                (RamExpr.letIn regTrV (.var regDenseArg) treeParentLargeExpr))))))
          evArg0 (by decide) (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 0
              (Nat.two_pow_pos _))
        exact ⟨_, evalExpr_steps_le ev, ev⟩
      · simp only [hv0, ↓reduceIte] at evArg0
        have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
        have hsTag : HasSlice enc base (encodeNat 1 1) := hasSlice_left hs
        have hsBody : HasSlice enc (base + 1) (encodeTreeLarge T L) := by
          have h1 := hasSlice_right hs; rwa [length_encodeNat] at h1
        have hsWhdr : HasSlice enc (base + 1)
            (encodeNat (denseHb (2 * (m + 1))) (treeWhdr L)) :=
          hasSlice_left (hasSlice_left hsBody)
        have hwhdr_lt_hb : treeWhdr L < 2 ^ denseHb (2 * (m + 1)) := by
          rw [denseHb_eq]
          have h1 : 4 * Nat.log 2 (2 * (m + 1) + 16) + 64 <
              2 ^ (Nat.log 2 (4 * Nat.log 2 (2 * (m + 1) + 16) + 64) + 1) :=
            lt_two_pow_log_succ _
          have h2 : 2 ^ (Nat.log 2 (4 * Nat.log 2 (2 * (m + 1) + 16) + 64) + 2) =
              2 * 2 ^ (Nat.log 2 (4 * Nat.log 2 (2 * (m + 1) + 16) + 64) + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have h3 : L ≤ Nat.log 2 (2 * (m + 1) + 16) := Nat.log_mono_right (by omega)
          simp only [treeWhdr_eq]; omega
        have hbase_w : base + 1 + denseHb (2 * (m + 1)) < 2 ^ w := by
          have := hsWhdr.le_length; rw [length_encodeNat] at this; omega
        have evTag := evalExpr_readBits (evalDenseVar eBase (by omega))
          (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) env 1
              (Nat.one_lt_two_pow (by omega : w ≠ 0))) hw1
          (by have := hsTag.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hsTag (by decide)] at evTag
        set e1 := Function.update env regTrTag 1
        have heB1 : e1 regDenseBase = base := by
          dsimp only [e1]; rw [Function.update_of_ne (by decide)]; exact eBase
        have evBase1 := evalExpr_eAdd (evalDenseVar heB1 (by omega))
          (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e1 1
              (Nat.one_lt_two_pow (by omega : w ≠ 0))) (by omega)
        set e2 := Function.update e1 regTrBase (base + 1)
        have heTag2 : e2 regTrTag = 1 := by
          dsimp only [e2]; rw [Function.update_of_ne (by decide)]; simp [e1]
        have heHb2 : e2 regDenseHb = denseHb (2 * (m + 1)) := by
          dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eHb
        have heArg2 : e2 regDenseArg = v.val := by
          dsimp only [e2, e1]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact eArg
        have evTag0 := evalExpr_eq hw1
          (evalDenseVar heTag2 (Nat.one_lt_two_pow (by omega : w ≠ 0)))
          (evalDenseConst
            (enc := enc) (S_work := S_work) (scratch := scratch) (text := text) e2 0
              (Nat.two_pow_pos _))
        simp only [Nat.one_ne_zero, ↓reduceIte] at evTag0
        have evWhdr := evalExpr_readBits (S_work := S_work) (scratch := scratch) (text := text)
          (evalDenseVar (env := e2) (v := regTrBase) (val := base + 1) (by simp [e2]) (by omega))
          (evalDenseVar heHb2 (by omega)) hhb_w
          (by have := hsWhdr.le_length; rw [length_encodeNat] at this; exact this)
        rw [hasSlice_readBits_encodeNat hsWhdr hwhdr_lt_hb] at evWhdr
        set e3 := Function.update e2 regTrWhdr (treeWhdr L)
        have heTB3 : e3 regTrBase = base + 1 := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; simp [e2]
        have heHb3 : e3 regDenseHb = denseHb (2 * (m + 1)) := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heHb2
        have heArg3 : e3 regDenseArg = v.val := by
          dsimp only [e3]; rw [Function.update_of_ne (by decide)]; exact heArg2
        have evHdr := evalExpr_eAdd (w := w) (S_work := S_work) (enc := enc) (scratch := scratch)
          (text := text) (evalDenseVar heTB3 (by omega))
          (evalDenseVar heHb3 (by omega)) (by omega)
        set e4 := Function.update e3 regTrHdr (base + 1 + denseHb (2 * (m + 1)))
        have heArg4 : e4 regDenseArg = v.val := by
          dsimp only [e4]; rw [Function.update_of_ne (by decide)]; exact heArg3
        have evV := evalDenseVar (w := w) (S_work := S_work) (enc := enc) (scratch := scratch)
          (text := text) heArg4 (by have := v.isLt; omega)
        set e5 := Function.update e4 regTrV v.val
        have hEnv5 : TreeLargeEnv (m := m) L (base + 1) e5 :=
          { eBase := by
              dsimp only [e5, e4]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact heTB3
            eWhdr := by
              dsimp only [e5, e4]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; simp [e3]
            eHdr := by
              dsimp only [e5]; rw [Function.update_of_ne (by decide)]; simp [e4] }
        have lay : TreeLargeLayout enc T L (base + 1) := ⟨hsBody, rfl, hL⟩
        obtain ⟨_, evBody⟩ := evalTreeParentLarge lay hEnv5 hw henc hv_pos (by simp [e5])
        have ev : ∃ t, evalExpr w enc S_work scratch text env treeParentExpr =
            some ((T.parent v).val, t) :=
          ⟨_, evalExpr_ite_false evArg0 (evalExpr_letIn evTag
            (evalExpr_letIn evBase1 (evalExpr_ite_false evTag0 (evalExpr_letIn evWhdr
              (evalExpr_letIn evHdr (evalExpr_letIn evV evBody))))))⟩
        obtain ⟨t, ht⟩ := ev
        exact ⟨t, evalExpr_steps_le ht, ht⟩

/-- Exact small-regime bit-length bound for `encodeSuccinctTree T`. -/
theorem length_encodeSuccinctTree_le_small {m : ℕ} (T : RootedTreeDFS m)
    (h : Nat.log 2 (m + 1) < denseThresholdL) :
    (encodeSuccinctTree T).length ≤ treeSmallConst := by
  simp only [encodeSuccinctTree, h, ↓reduceIte, List.length_append, length_encodeNat,
    length_encodeArray, List.length_map, List.length_range]
  rw [treeSmallConst_eq]
  have hm_le : m + 1 ≤ 2 ^ denseThresholdL :=
    (lt_two_pow_log_succ (m + 1)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hmul := Nat.mul_le_mul hm_le (by omega : Nat.log 2 (m + 1) + 1 ≤ denseThresholdL)
  exact Nat.add_le_add (by decide : 1 + 27 ≤ 28) hmul

/-- Exact large-regime bit-length bound for `encodeSuccinctTree T`. -/
theorem length_encodeSuccinctTree_le_large {m : ℕ} (T : RootedTreeDFS m)
    (h : 2 ^ 26 ≤ Nat.log 2 (m + 1)) :
    (encodeSuccinctTree T).length ≤ 2 ^ treeWhdr (Nat.log 2 (m + 1)) := by
  have hnot : ¬ Nat.log 2 (m + 1) < denseThresholdL := by rw [denseThresholdL_eq]; omega
  simp only [encodeSuccinctTree, hnot, ↓reduceIte, List.length_append, length_encodeNat]
  have := (length_encodeTreeLarge_bounds T h).2.1
  omega

/-- **Lemma 3 (`lemma:succinct_tree`, `main.tex:180-183`)**: Every ordered rooted tree with `m`
edges (`m + 1` DFS-numbered vertices) can be represented in `2m + o(m)` bits so that `parent(v)`
is answered in universal constant Word-RAM time `C_q`. -/
theorem lemma_succinct_tree :
    ∃ (C_q : ℕ) (err : ℕ → ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → err m ≤ ε * (m : ℝ)) ∧
      (∀ {m : ℕ} (T : RootedTreeDFS m),
        ∃ payload : List Bool,
          (payload.length : ℝ) ≤ 2 * (m : ℝ) + err m ∧
          (∀ {w S_work base : ℕ} {enc : List Bool} {scratch : ℕ → ℕ} {text : List ℕ},
            2 ^ 50 * (m + 16) ^ 6 ≤ 2 ^ w →
            enc.length + 16 < 2 ^ w →
            HasSlice enc base payload →
            ∀ (env : ℕ → ℕ),
              env regDenseBase = base → env regDenseHb = denseHb (2 * (m + 1)) →
              ∀ (v : Fin (m + 1)), env regDenseArg = v.val →
                ∃ t ≤ C_q,
                  evalExpr w enc S_work scratch text env treeParentExpr =
                    some ((T.parent v).val, t))) := by
  refine ⟨treeParentExpr.stepBound, treeOverhead, treeOverhead_sublinear, fun {m} T => ?_⟩
  exact ⟨encodeSuccinctTree T, lemma_succinct_tree_explicit T⟩

end Papers.arxiv_1811_01248
