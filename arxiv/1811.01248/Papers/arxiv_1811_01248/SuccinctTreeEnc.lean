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

public import Papers.arxiv_1811_01248.SuccinctTreeAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height-1 Succinct Tree Encoding and `2m + o(m)` Space Bound (Lemma 3)

This module constructs the concrete height-1 balanced-parentheses encoding `TreeLargeEnc` for
large DFS-numbered rooted trees (`L = Nat.log 2 (m + 1) ≥ 2 ^ 26`), proves the exact semantic
invariants for all 19 serialized components (`bpPad`, `rankSuper`, `rankMicro`, 2-level select
directories and arenas, `macroExc`, `macroMinWord`, `pioDense`, `pioTarget`, and the five
Four-Russians tables), and establishes the `2m + o(m)` bit-space bound for Lemma 3
(`lemma:succinct_tree`, `main.tex:180-183`) of Kosolobov and Sivukhin,
*Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.treeOverhead`: explicit `o(m)` overhead term for Lemma 3.
* `Papers.arxiv_1811_01248.TreeLargeEnc`: serialized height-1 BP encoding with 39-word header
  and 19 contiguous payload chunks.
* `Papers.arxiv_1811_01248.TreeLargeLayout`: bit-arena slice certificate connecting an outer
  `enc : List Bool` to `TreeLargeEnc`.

## Main results

* `Papers.arxiv_1811_01248.treeLarge_length_le`: exact `2m + treeOverhead m` bit-length bound.
* `Papers.arxiv_1811_01248.treeLarge_rank1_spec`: 3-read `rank1 (bpOfTree T) j` identity.
* `Papers.arxiv_1811_01248.treeLarge_select_spec`: height-1 `openPos T v` recovery identity.
* `Papers.arxiv_1811_01248.treeLarge_bwd_spec`: height-1 `openPos T (T.parent v)` recovery.
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## `List.foldl min` helpers -/

theorem foldl_min_le_init (xs : List ℕ) (init : ℕ) : xs.foldl min init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a xs ih => exact (ih (min init a)).trans (Nat.min_le_left init a)

theorem foldl_min_le_mem {xs : List ℕ} {init x : ℕ} (hx : x ∈ xs) : xs.foldl min init ≤ x := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons b xs ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (foldl_min_le_init xs (min init x)).trans (Nat.min_le_right init x)
    · exact ih hmem

theorem le_foldl_min_iff {xs : List ℕ} {init a : ℕ} :
    a ≤ xs.foldl min init ↔ a ≤ init ∧ ∀ x ∈ xs, a ≤ x := by
  induction xs generalizing init with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp]
    tauto

theorem foldl_min_lt_iff {xs : List ℕ} {init a : ℕ} :
    xs.foldl min init < a ↔ init < a ∨ ∃ x ∈ xs, x < a := by
  constructor
  · intro h
    by_contra hno; push Not at hno
    have hge := le_foldl_min_iff.mpr hno
    omega
  · rintro (h | ⟨x, hx, hlt⟩)
    · exact lt_of_le_of_lt (foldl_min_le_init xs init) h
    · exact lt_of_le_of_lt (foldl_min_le_mem hx) hlt

/-! ## Sublinear overhead bound for Lemma 3 -/

/-- Explicit `o(m)` bit overhead above `2m` for Lemma 3 (`lemma:succinct_tree`). -/
@[expose] noncomputable def treeOverhead (m : ℕ) : ℝ :=
  (treeSmallConst : ℝ) + (denseSmallConst : ℝ) +
    3000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4)

/-! ## Concrete components of the height-1 large-tree encoding -/

/-- Number of BP macro-chunks `nMac = ⌈2(m + 1) / B₁⌉`. -/
@[expose] def treeNMac (m L : ℕ) : ℕ := (2 * (m + 1) + treeB1 L - 1) / treeB1 L

/-- Padded BP bit list of exact length `(treeNMac m L + 1) * treeB1 L`. -/
@[expose] def treeBpPad {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List Bool :=
  bpListOfTree T ++ List.replicate ((treeNMac m L + 1) * treeB1 L - 2 * (m + 1)) false

theorem treeNMac_mul_ge {m L : ℕ} (hL : 2 ^ 26 ≤ L) :
    2 * (m + 1) ≤ treeNMac m L * treeB1 L := by
  have hB1 : 0 < treeB1 L := by have := treeB1_pos hL; omega
  dsimp only [treeNMac]
  have hdiv := Nat.div_add_mod (2 * (m + 1) + treeB1 L - 1) (treeB1 L)
  have hmod := Nat.mod_lt (2 * (m + 1) + treeB1 L - 1) hB1
  rw [Nat.mul_comm] at hdiv; omega

theorem treeNMac_le {m L : ℕ} (hL : 2 ^ 26 ≤ L) :
    treeNMac m L ≤ 2 * (m + 1) / treeB1 L + 1 := by
  have hB1 : 0 < treeB1 L := by have := treeB1_pos hL; omega
  dsimp only [treeNMac]
  have h1 : 2 * (m + 1) + treeB1 L - 1 ≤ 2 * (m + 1) + treeB1 L := by omega
  have h2 := Nat.div_le_div_right (c := treeB1 L) h1
  rw [Nat.add_div_right _ hB1] at h2; exact h2

theorem length_treeBpPad {m L : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m) :
    (treeBpPad T L).length = (treeNMac m L + 1) * treeB1 L := by
  dsimp only [treeBpPad]
  rw [List.length_append, length_bpListOfTree, List.length_replicate]
  have h1 := treeNMac_mul_ge (m := m) hL
  have hB1 := treeB1_pos hL
  have h2 : treeNMac m L * treeB1 L + treeB1 L = (treeNMac m L + 1) * treeB1 L := by ring
  omega

theorem treeBpPad_take_count_eq {m L : ℕ} (T : RootedTreeDFS m) {k : ℕ} (hk : k ≤ 2 * (m + 1)) :
    ((treeBpPad T L).take k).count true = ((bpListOfTree T).take k).count true := by
  dsimp only [treeBpPad]
  rw [List.take_append_of_le_length (by rw [length_bpListOfTree]; exact hk)]

theorem treeBpPad_take_count_ge {m L : ℕ} (T : RootedTreeDFS m) {k : ℕ} (hk : 2 * (m + 1) ≤ k) :
    ((treeBpPad T L).take k).count true = m + 1 := by
  dsimp only [treeBpPad]
  rw [List.take_append, List.take_of_length_le (by rw [length_bpListOfTree]; exact hk),
    List.count_append, count_true_bpListOfTree, List.take_replicate, List.count_replicate]
  simp

theorem treeBpPad_take_count_le {m L : ℕ} (T : RootedTreeDFS m) (k : ℕ) :
    ((treeBpPad T L).take k).count true ≤ m + 1 := by
  by_cases hk : k ≤ 2 * (m + 1)
  · rw [treeBpPad_take_count_eq T hk]
    have h1 := (List.take_sublist k (bpListOfTree T)).count_le true
    rwa [count_true_bpListOfTree] at h1
  · rw [treeBpPad_take_count_ge T (by omega)]

/-- Superblock prefix-popcount array `rankSuper[b] = count true (bpPad.take (b * B₁))`. -/
@[expose] def treeRankSuper {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List ℕ :=
  (List.range (treeNMac m L + 1)).map fun b =>
    ((treeBpPad T L).take (b * treeB1 L)).count true

/-- Within-macro-chunk relative microblock popcount `rankMicro[mb]`. -/
@[expose] def treeRankMicro {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List ℕ :=
  (List.range ((treeNMac m L + 1) * treeR L)).map fun mb =>
    ((treeBpPad T L).take (mb * treeB2 L)).count true -
      ((treeBpPad T L).take ((mb / treeR L) * treeB1 L)).count true

theorem treeRankSuper_add_rankMicro {m L mb : ℕ} (_hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m)
    (hmb : mb < (treeNMac m L + 1) * treeR L) :
    (treeRankSuper T L)[mb / treeR L]'(by
      simp only [treeRankSuper, List.length_map, List.length_range]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmb)) +
    (treeRankMicro T L)[mb]'(by simp [treeRankMicro, hmb]) =
      ((treeBpPad T L).take (mb * treeB2 L)).count true := by
  simp only [treeRankSuper, treeRankMicro, List.getElem_map, List.getElem_range]
  have hle : (mb / treeR L) * treeB1 L ≤ mb * treeB2 L := by
    simp only [treeB1_eq]
    have h1 : mb / treeR L * treeR L ≤ mb := Nat.div_mul_le_self mb (treeR L)
    calc mb / treeR L * (treeB2 L * treeR L) = (mb / treeR L * treeR L) * treeB2 L := by ring
      _ ≤ mb * treeB2 L := Nat.mul_le_mul_right _ h1
  have hsub : ((treeBpPad T L).take ((mb / treeR L) * treeB1 L)).count true ≤
      ((treeBpPad T L).take (mb * treeB2 L)).count true := by
    have htk : (treeBpPad T L).take ((mb / treeR L) * treeB1 L) =
        ((treeBpPad T L).take (mb * treeB2 L)).take ((mb / treeR L) * treeB1 L) := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [htk]
    exact (List.take_sublist _ _).count_le true
  omega

/-- Exact 3-read `rank1 (bpOfTree T) j` identity on `treeBpPad`, `treeRankSuper`, `treeRankMicro`,
and `popPrefixVal`. -/
theorem treeLarge_rank1_spec {m L j : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m)
    (hj : j < 2 * (m + 1)) :
    let mb := j / treeB2 L
    let off := j % treeB2 L
    let b := mb / treeR L
    let pat := readBits (treeBpPad T L) (mb * treeB2 L) (treeB2 L)
    (treeRankSuper T L)[b]'(by
      simp only [treeRankSuper, List.length_map, List.length_range]
      have hB1 := treeB1_pos hL
      have hnm := treeNMac_mul_ge (m := m) hL
      have hnm1 : treeNMac m L * treeB1 L + treeB1 L = (treeNMac m L + 1) * treeB1 L := by ring
      have hdiv : mb / treeR L = j / treeB1 L := by
        simp only [mb, treeB1_eq]; rw [Nat.div_div_eq_div_mul]
      dsimp only [b]; rw [hdiv]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)) +
    (treeRankMicro T L)[mb]'(by
      simp only [treeRankMicro, List.length_map, List.length_range]
      have hB2 : 0 < treeB2 L := by have := treeB2_ge hL; omega
      have hnm := treeNMac_mul_ge (m := m) hL
      have hnm1 : treeNMac m L * treeB1 L + treeB1 L = (treeNMac m L + 1) * treeB1 L := by ring
      dsimp only [mb]; rw [Nat.div_lt_iff_lt_mul hB2]
      have : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
        simp only [treeB1_eq]; ring
      rw [this]; omega) +
    popPrefixVal pat off = rank1 (bpOfTree T) j := by
  intro mb off b pat
  have hB2 : 0 < treeB2 L := by have := treeB2_ge hL; omega
  have hnm := treeNMac_mul_ge (m := m) hL
  have hnm1 : treeNMac m L * treeB1 L + treeB1 L = (treeNMac m L + 1) * treeB1 L := by ring
  have hmb : mb < (treeNMac m L + 1) * treeR L := by
    dsimp only [mb]; rw [Nat.div_lt_iff_lt_mul hB2]
    have : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
      simp only [treeB1_eq]; ring
    rw [this]; omega
  rw [treeRankSuper_add_rankMicro hL T hmb]
  have hfit : mb * treeB2 L + treeB2 L ≤ (treeBpPad T L).length := by
    rw [length_treeBpPad hL T]
    have h1 : (mb + 1) * treeB2 L ≤ ((treeNMac m L + 1) * treeR L) * treeB2 L :=
      Nat.mul_le_mul_right _ hmb
    have h2 : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
      simp only [treeB1_eq]; ring
    rw [Nat.add_mul, Nat.one_mul, h2] at h1; exact h1
  have hpop := popPrefixVal_readBits_eq (treeBpPad T L) hfit (Nat.mod_lt j hB2)
  dsimp only [pat]
  rw [hpop]
  have htake : (treeBpPad T L).take (j + 1) =
      (treeBpPad T L).take (mb * treeB2 L) ++
        ((treeBpPad T L).drop (mb * treeB2 L)).take (off + 1) := by
    rw [← List.take_add]
    have hdm : mb * treeB2 L + off = j := by
      dsimp only [mb, off]; have := Nat.div_add_mod j (treeB2 L); rwa [Nat.mul_comm] at this
    rw [show mb * treeB2 L + (off + 1) = j + 1 by omega]
  rw [← List.count_append, ← htake, treeBpPad_take_count_eq T (by omega),
    rank1_bpOfTree_eq_count T hj]

/-! ## Height-1 2-level select structure -/

/-- Number of L1 select groups (`G₁ = L ^ 3` ones per group). -/
@[expose] def treeNG1 (m L : ℕ) : ℕ := (m + 1 + treeG1 L - 1) / treeG1 L

/-- Safe open-parenthesis position of vertex index `v` (`2(m + 1)` if out of bounds). -/
@[expose] def treeOpenOrEnd {m : ℕ} (T : RootedTreeDFS m) (v : ℕ) : ℕ :=
  if hv : v < m + 1 then openPos T ⟨v, hv⟩ else 2 * (m + 1)

theorem treeOpenOrEnd_mono {m : ℕ} (T : RootedTreeDFS m) {u v : ℕ} (h : u ≤ v) :
    treeOpenOrEnd T u ≤ treeOpenOrEnd T v := by
  dsimp only [treeOpenOrEnd]
  split_ifs with hu hv
  · rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (openPos_strictMono T (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hlt).le
  · exact (openPos_lt T ⟨u, hu⟩).le
  · omega
  · exact le_rfl

/-- Start BP position of L1 group `g₁`. -/
@[expose] def s1Start {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) : ℕ :=
  treeOpenOrEnd T (g₁ * treeG1 L)

/-- Span of L1 group `g₁`. -/
@[expose] def s1Span {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) : ℕ :=
  treeOpenOrEnd T ((g₁ + 1) * treeG1 L) - treeOpenOrEnd T (g₁ * treeG1 L)

/-- Whether L1 group `g₁` is sparse (`L ^ 5 ≤ s1Span`). -/
@[expose] def s1IsSparse {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) : Bool :=
  decide (L ^ 5 ≤ s1Span T L g₁)

/-- Number of elements in L1 group `g₁`. -/
@[expose] def s1Count (m L g₁ : ℕ) : ℕ := min (treeG1 L) (m + 1 - g₁ * treeG1 L)

/-- Number of L2 subgroups inside L1 group `g₁`. -/
@[expose] def s1NSub (m L g₁ : ℕ) : ℕ := (s1Count m L g₁ + treeG2 L - 1) / treeG2 L

/-- Explicit L1-sparse chunk for group `g₁` (empty if dense). -/
@[expose] def s1SparseChunk {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) : List Bool :=
  if s1IsSparse T L g₁ then
    encodeArray (treeWpos L) ((List.range (s1Count m L g₁)).map fun i =>
      treeOpenOrEnd T (g₁ * treeG1 L + i))
  else []

/-- Start BP position of L2 subgroup `(g₁, g₂)`. -/
@[expose] def s2Start {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) : ℕ :=
  treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L)

/-- Span of L2 subgroup `(g₁, g₂)`. -/
@[expose] def s2Span {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) : ℕ :=
  treeOpenOrEnd T (g₁ * treeG1 L + (g₂ + 1) * treeG2 L) -
    treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L)

/-- Whether L2 subgroup `(g₁, g₂)` is sparse (`B₂ * (r - 1) ≤ s2Span`). -/
@[expose] def s2IsSparse {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) : Bool :=
  decide (treeB2 L * (treeR L - 1) ≤ s2Span T L g₁ g₂)

/-- Number of elements in L2 subgroup `(g₁, g₂)`. -/
@[expose] def s2Count (m L g₁ g₂ : ℕ) : ℕ :=
  min (treeG2 L) (m + 1 - (g₁ * treeG1 L + g₂ * treeG2 L))

/-- Payload chunk for L2 subgroup `(g₁, g₂)` inside an L1-dense group `g₁`:
relative `treeWrel1 L`-bit offsets if L2-sparse, or a single `treeWselWord L`-bit packed cumulative
microblock-popcount word if L2-dense. -/
@[expose] def s2PayChunk {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) : List Bool :=
  if s2IsSparse T L g₁ g₂ then
    encodeArray (treeWrel1 L) ((List.range (s2Count m L g₁ g₂)).map fun i =>
      treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L + i) - s1Start T L g₁)
  else
    let v₂ := g₁ * treeG1 L + g₂ * treeG2 L
    let mb₀ := s2Start T L g₁ g₂ / treeB2 L
    encodeArray (treeWcum L) ((List.range (treeR L)).map fun c =>
      min (treeG2 L) (((treeBpPad T L).take ((mb₀ + c + 1) * treeB2 L)).count true - v₂))

/-- List of L2 payload chunks for an L1-dense group `g₁` (empty if L1-sparse). -/
@[expose] def s1L2PayList {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) : List (List Bool) :=
  if s1IsSparse T L g₁ then []
  else (List.range (s1NSub m L g₁)).map (s2PayChunk T L g₁)

/-- Local bit-offset of L2 subgroup `g₂` inside L1-dense group `g₁`'s L2 payload arena. -/
@[expose] def s2LocalOff {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) : ℕ :=
  (((s1L2PayList T L g₁).take g₂).map List.length).sum

/-- Fixed-width (`treeWl2Rec L` bits) L2 directory record for `(g₁, g₂)`:
`(rel₂, isSparse₂, localOff₂)`. -/
@[expose] def s2DirRecord {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) : List Bool :=
  encodeNat (treeWrel1 L) (s2Start T L g₁ g₂ - s1Start T L g₁) ++
    encodeNat 1 (if s2IsSparse T L g₁ g₂ then 1 else 0) ++
    encodeNat (treeWoff2 L) (s2LocalOff T L g₁ g₂)

theorem length_s2DirRecord {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) :
    (s2DirRecord T L g₁ g₂).length = treeWl2Rec L := by
  simp [s2DirRecord, length_encodeNat, treeWl2Rec_eq, Nat.add_assoc]

/-- L2 directory chunk for L1 group `g₁` (empty if L1-sparse). -/
@[expose] def s1L2DirChunk {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) : List Bool :=
  if s1IsSparse T L g₁ then []
  else ((List.range (s1NSub m L g₁)).map (s2DirRecord T L g₁)).flatten

/-- L2 payload chunk for L1 group `g₁` (empty if L1-sparse). -/
@[expose] def s1L2PayChunk {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) : List Bool :=
  (s1L2PayList T L g₁).flatten

/-- List of all L1-sparse chunks (one per `g₁ < nG1`, empty for dense groups). -/
@[expose] def s1SparseList {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List (List Bool) :=
  (List.range (treeNG1 m L)).map (s1SparseChunk T L)

/-- List of all L2 directory chunks (one per `g₁ < nG1`, empty for sparse groups). -/
@[expose] def s1L2DirList {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List (List Bool) :=
  (List.range (treeNG1 m L)).map (s1L2DirChunk T L)

/-- List of all L2 payload chunks (one per `g₁ < nG1`, empty for sparse groups). -/
@[expose] def s1L2PayListAll {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List (List Bool) :=
  (List.range (treeNG1 m L)).map (s1L2PayChunk T L)

/-- Global L1 select pointer `s1Ptr[g₁]`: offset into `selL1SparseArena` if L1-sparse, else
offset into `selL2DirArena`. -/
@[expose] def treeS1Ptr {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List ℕ :=
  (List.range (treeNG1 m L)).map fun g₁ =>
    if s1IsSparse T L g₁ then
      (((s1SparseList T L).take g₁).map List.length).sum
    else
      (((s1L2DirList T L).take g₁).map List.length).sum

/-- Global L1 L2-payload pointer `s1PayPtr[g₁]`: offset into `selL2PayArena`. -/
@[expose] def treeS1PayPtr {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List ℕ :=
  (List.range (treeNG1 m L)).map fun g₁ =>
    (((s1L2PayListAll T L).take g₁).map List.length).sum

/-- Exact height-1 L2-dense cumulative-word recovery: `selChildVal` selects `c* = mb* - mb₀`,
and `selLeafVal` selects `openPos T v % B₂`. -/
theorem treeLarge_select_dense_spec {m L : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m)
    (v : Fin (m + 1))
    (hnd2 : s2IsSparse T L (v.val / treeG1 L) ((v.val % treeG1 L) / treeG2 L) = false) :
    let g₁ := v.val / treeG1 L
    let g₂ := (v.val % treeG1 L) / treeG2 L
    let rem2 := v.val % treeG2 L
    let mb₀ := s2Start T L g₁ g₂ / treeB2 L
    let word := readBits (s2PayChunk T L g₁ g₂) 0 (treeWselWord L)
    let cStar := selChildVal (treeR L) (treeWcum L) word rem2
    let mb := mb₀ + cStar
    let pat := readBits (treeBpPad T L) (mb * treeB2 L) (treeB2 L)
    let localRem := v.val - ((treeBpPad T L).take (mb * treeB2 L)).count true
    cStar < treeR L ∧
    mb < (treeNMac m L + 1) * treeR L ∧
    localRem < treeB2 L ∧
    mb * treeB2 L + selLeafVal (treeB2 L) pat localRem = openPos T v := by
  intro g₁ g₂ rem2 mb₀ word cStar mb pat localRem
  have hB2 : 0 < treeB2 L := by have := treeB2_ge hL; omega
  have hr_ge : 2 ^ 13 ≤ treeR L := treeR_ge hL
  have hG1_pos : 0 < treeG1 L := by simp only [treeG1_eq]; positivity
  have hG2_pos : 0 < treeG2 L := by simp only [treeG2_eq]; omega
  have hG1_mul : treeG1 L = L ^ 2 * treeG2 L := by simp only [treeG1_eq, treeG2_eq]; ring
  set v₂ := g₁ * treeG1 L + g₂ * treeG2 L
  have hv_eq : v.val = v₂ + rem2 := by
    have h1 : g₁ * treeG1 L + v.val % treeG1 L = v.val := by
      dsimp only [g₁]; have := Nat.div_add_mod v.val (treeG1 L); rwa [Nat.mul_comm] at this
    have h2 : g₂ * treeG2 L + (v.val % treeG1 L) % treeG2 L = v.val % treeG1 L := by
      dsimp only [g₂]; have := Nat.div_add_mod (v.val % treeG1 L) (treeG2 L)
      rwa [Nat.mul_comm] at this
    have hmod : (v.val % treeG1 L) % treeG2 L = rem2 := by
      dsimp only [rem2]
      rw [hG1_mul, Nat.mod_mul_left_mod]
    dsimp only [v₂]; omega
  have hv₂_lt : v₂ < m + 1 := by have := v.isLt; omega
  have hrem2_lt : rem2 < treeG2 L := Nat.mod_lt v.val hG2_pos
  have hspan_lt : s2Span T L g₁ g₂ < treeB2 L * (treeR L - 1) := by
    dsimp only [s2IsSparse] at hnd2
    exact Nat.lt_of_not_ge (of_decide_eq_false hnd2)
  have hp_lo : s2Start T L g₁ g₂ ≤ openPos T v := by
    have h1 := treeOpenOrEnd_mono T (u := v₂) (v := v.val) (by omega)
    dsimp only [s2Start]
    simpa only [treeOpenOrEnd, v.isLt, ↓reduceDIte] using h1
  have hp_hi : openPos T v < s2Start T L g₁ g₂ + treeB2 L * (treeR L - 1) := by
    have hnext : openPos T v < treeOpenOrEnd T (v₂ + treeG2 L) := by
      dsimp only [treeOpenOrEnd]
      split_ifs with hlt
      · exact openPos_strictMono T (u := v) (v := ⟨v₂ + treeG2 L, hlt⟩) (by simp; omega)
      · exact openPos_lt T v
    have hsp : s2Span T L g₁ g₂ = treeOpenOrEnd T (v₂ + treeG2 L) - s2Start T L g₁ g₂ := by
      dsimp only [s2Span, s2Start, v₂]
      rw [show g₁ * treeG1 L + (g₂ + 1) * treeG2 L = g₁ * treeG1 L + g₂ * treeG2 L + treeG2 L by
        ring]
    omega
  set mbStar := openPos T v / treeB2 L
  have hmb₀_le : mb₀ ≤ mbStar := Nat.div_le_div_right hp_lo
  have hmbStar_lt : mbStar < mb₀ + treeR L := by
    dsimp only [mbStar, mb₀]
    rw [Nat.div_lt_iff_lt_mul hB2]
    have hdm : s2Start T L g₁ g₂ / treeB2 L * treeB2 L + s2Start T L g₁ g₂ % treeB2 L =
        s2Start T L g₁ g₂ := by
      have := Nat.div_add_mod (s2Start T L g₁ g₂) (treeB2 L); rwa [Nat.mul_comm] at this
    have hmd := Nat.mod_lt (s2Start T L g₁ g₂) hB2
    have hmul : (s2Start T L g₁ g₂ / treeB2 L + treeR L) * treeB2 L =
        s2Start T L g₁ g₂ / treeB2 L * treeB2 L + treeB2 L + treeB2 L * (treeR L - 1) := by
      have : treeR L = 1 + (treeR L - 1) := by omega
      conv_lhs => rw [this]
      ring
    omega
  -- Prove `cStar = mbStar - mb₀` via `selChildVal_spec` and `div_mod_readBits_encodeArray`
  let xs : List ℕ := (List.range (treeR L)).map fun c =>
    min (treeG2 L) (((treeBpPad T L).take ((mb₀ + c + 1) * treeB2 L)).count true - v₂)
  have hxs_len : xs.length = treeR L := by simp [xs]
  have hxs_lt : ∀ i (hi : i < xs.length), xs[i]'hi < 2 ^ treeWcum L := fun i hi => by
    have h1 : xs[i]'hi ≤ treeG2 L := by
      simp only [xs, List.getElem_map, List.getElem_range]; exact Nat.min_le_left _ _
    have h2 : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have h3 : 2 ^ (Nat.log 2 L + 1) ≤ 2 ^ treeWcum L :=
      Nat.pow_le_pow_right (by norm_num) (by simp only [treeWcum_eq]; omega)
    simp only [treeG2_eq] at h1; omega
  have hslot : ∀ c (hc : c < treeR L),
      (word / 2 ^ (c * treeWcum L)) % 2 ^ treeWcum L =
        min (treeG2 L) (((treeBpPad T L).take ((mb₀ + c + 1) * treeB2 L)).count true - v₂) := by
    intro c hc
    have hword_eq : word = readBits (encodeArray (treeWcum L) xs) 0 (xs.length * treeWcum L) := by
      dsimp only [word, s2PayChunk, g₁, g₂]
      rw [hnd2]
      simp only [Bool.false_eq_true, ↓reduceIte, hxs_len]; rfl
    rw [hword_eq, div_mod_readBits_encodeArray xs (by rw [hxs_len]; exact hc) hxs_lt]
    simp [xs]
  have hbp_before : ((treeBpPad T L).take (openPos T v)).count true = v.val := by
    rw [treeBpPad_take_count_eq T (openPos_lt T v).le]
    have h1 := rank1_bpOfTree_openPos T v
    rw [rank1_bpOfTree_eq_count T (openPos_lt T v)] at h1
    have hlen : openPos T v < (bpListOfTree T).length := by
      rw [length_bpListOfTree]; exact openPos_lt T v
    rw [List.take_succ_eq_append_getElem hlen, List.count_append, List.count_singleton] at h1
    have ht : (bpListOfTree T)[openPos T v]'hlen = true := bpListOfTree_openPos T v
    rw [ht] at h1; simp at h1; omega
  have hbp_at : ((treeBpPad T L).take (openPos T v + 1)).count true = v.val + 1 := by
    rw [treeBpPad_take_count_eq T (openPos_lt T v), ← rank1_bpOfTree_eq_count T (openPos_lt T v)]
    exact rank1_bpOfTree_openPos T v
  have hcStar_eq : cStar = mbStar - mb₀ := by
    dsimp only [cStar]
    refine selChildVal_spec (cStar := mbStar - mb₀) (by omega) ?_ ?_
    · rw [hslot (mbStar - mb₀) (by omega)]
      have hle : openPos T v + 1 ≤ (mb₀ + (mbStar - mb₀) + 1) * treeB2 L := by
        rw [show mb₀ + (mbStar - mb₀) + 1 = mbStar + 1 by omega]
        dsimp only [mbStar]
        have hdm := Nat.div_add_mod (openPos T v) (treeB2 L)
        have hmd := Nat.mod_lt (openPos T v) hB2
        rw [Nat.mul_comm] at hdm; rw [Nat.add_mul, Nat.one_mul]; omega
      have hcnt : v.val + 1 ≤
          ((treeBpPad T L).take ((mb₀ + (mbStar - mb₀) + 1) * treeB2 L)).count true := by
        rw [← hbp_at]
        have htk : (treeBpPad T L).take (openPos T v + 1) =
            ((treeBpPad T L).take
              ((mb₀ + (mbStar - mb₀) + 1) * treeB2 L)).take (openPos T v + 1) := by
          rw [List.take_take, Nat.min_eq_left hle]
        rw [htk]; exact (List.take_sublist _ _).count_le true
      exact lt_min hrem2_lt (by omega)
    · intro c hc
      rw [hslot c (by omega)]
      refine (Nat.min_le_right _ _).trans ?_
      have hle : (mb₀ + c + 1) * treeB2 L ≤ openPos T v := by
        have h1 : (mb₀ + c + 1) * treeB2 L ≤ mbStar * treeB2 L :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : mbStar * treeB2 L ≤ openPos T v := Nat.div_mul_le_self _ _
        exact h1.trans h2
      have hcnt : ((treeBpPad T L).take ((mb₀ + c + 1) * treeB2 L)).count true ≤ v.val := by
        rw [← hbp_before]
        have htk : (treeBpPad T L).take ((mb₀ + c + 1) * treeB2 L) =
            ((treeBpPad T L).take (openPos T v)).take ((mb₀ + c + 1) * treeB2 L) := by
          rw [List.take_take, Nat.min_eq_left hle]
        rw [htk]; exact (List.take_sublist _ _).count_le true
      omega
  have hmb_eq : mb = mbStar := by dsimp only [mb]; omega
  have hmb_lt : mb < (treeNMac m L + 1) * treeR L := by
    rw [hmb_eq]; dsimp only [mbStar]; rw [Nat.div_lt_iff_lt_mul hB2]
    have hnm := treeNMac_mul_ge (m := m) hL
    have hnm1 : treeNMac m L * treeB1 L + treeB1 L = (treeNMac m L + 1) * treeB1 L := by ring
    have : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
      simp only [treeB1_eq]; ring
    rw [this]; have := openPos_lt T v; omega
  have hfit : mb * treeB2 L + treeB2 L ≤ (treeBpPad T L).length := by
    rw [length_treeBpPad hL T]
    have h1 : (mb + 1) * treeB2 L ≤ ((treeNMac m L + 1) * treeR L) * treeB2 L :=
      Nat.mul_le_mul_right _ hmb_lt
    have h2 : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
      simp only [treeB1_eq]; ring
    rw [Nat.add_mul, Nat.one_mul, h2] at h1; exact h1
  set off := openPos T v % treeB2 L
  have hoff_lt : off < treeB2 L := Nat.mod_lt _ hB2
  have hdm : mb * treeB2 L + off = openPos T v := by
    rw [hmb_eq]; dsimp only [mbStar, off]
    have := Nat.div_add_mod (openPos T v) (treeB2 L); rwa [Nat.mul_comm] at this
  have hpop_off : popPrefixVal pat off = localRem + 1 := by
    dsimp only [pat, localRem]
    rw [popPrefixVal_readBits_eq (treeBpPad T L) hfit hoff_lt]
    have htake : (treeBpPad T L).take (openPos T v + 1) =
        (treeBpPad T L).take (mb * treeB2 L) ++
          ((treeBpPad T L).drop (mb * treeB2 L)).take (off + 1) := by
      rw [← List.take_add, show mb * treeB2 L + (off + 1) = openPos T v + 1 by omega]
    have hcnt := congrArg (List.count true) htake
    rw [List.count_append, hbp_at] at hcnt
    have hle : ((treeBpPad T L).take (mb * treeB2 L)).count true ≤ v.val := by
      rw [← hbp_before]
      have htk : (treeBpPad T L).take (mb * treeB2 L) =
          ((treeBpPad T L).take (openPos T v)).take (mb * treeB2 L) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htk]; exact (List.take_sublist _ _).count_le true
    omega
  have hrem_lt : localRem < treeB2 L := by
    have := popPrefixVal_le pat off; omega
  have hbit : (pat / 2 ^ off) % 2 = 1 := by
    dsimp only [pat]
    rw [readBits_bit_eq (treeBpPad T L) hfit hoff_lt]
    have hget : (treeBpPad T L)[mb * treeB2 L + off]'(by omega) = true := by
      have hpos_lt : openPos T v < (bpListOfTree T).length := by
        rw [length_bpListOfTree]; exact openPos_lt T v
      have h1 : (treeBpPad T L)[openPos T v]'(by omega) =
          (bpListOfTree T)[openPos T v]'hpos_lt := by
        dsimp only [treeBpPad]; exact List.getElem_append_left hpos_lt
      simpa only [hdm] using h1.trans (bpListOfTree_openPos T v)
    rw [hget]; simp
  refine ⟨by omega, hmb_lt, hrem_lt, ?_⟩
  rw [selLeafVal_spec hoff_lt hbit hpop_off, hdm]

/-! ## Height-1 `bwd_search` arrays (`macroExc`, `macroMinWord`, `pioTarget`) -/

/-- Excess immediately before macro-chunk `b` (`2 * count(take (b * B₁)) - b * B₁`, `0` past `N`).
-/
@[expose] def treeMacroExc {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List ℕ :=
  (List.range (treeNMac m L + 1)).map fun b =>
    if b * treeB1 L ≤ 2 * (m + 1) then
      2 * ((treeBpPad T L).take (b * treeB1 L)).count true - b * treeB1 L
    else 0

theorem treeMacroExc_eq_bpExcess_pred {m L b : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m)
    (hb_pos : 0 < b) (hb_lt : b * treeB1 L < 2 * (m + 1)) :
    (treeMacroExc T L)[b]'(by
      simp only [treeMacroExc, List.length_map, List.length_range]
      have hnm := treeNMac_mul_ge (m := m) hL
      have : b < treeNMac m L := by nlinarith
      omega) = bpExcess T (b * treeB1 L - 1) := by
  have hB1 : 0 < treeB1 L := by have := treeB1_pos hL; omega
  have hpos : 0 < b * treeB1 L := Nat.mul_pos hb_pos hB1
  simp only [treeMacroExc, List.getElem_map, List.getElem_range, hb_lt.le, ↓reduceIte]
  rw [bpExcess_eq, treeBpPad_take_count_eq T hb_lt.le, rank1_bpOfTree_eq_count T (by omega),
    show b * treeB1 L - 1 + 1 = b * treeB1 L by omega]

theorem two_mul_take_ge {m L k : ℕ} (T : RootedTreeDFS m) (hk : k ≤ 2 * (m + 1)) :
    k ≤ 2 * ((treeBpPad T L).take k).count true := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [treeBpPad_take_count_eq T hk, ← rank1_bpOfTree_eq_count T (by omega)]
    exact two_mul_rank1_bpOfTree_ge T (by omega)

/-- Shifted excess `bpExcess T (mb * B₂ + t) + B₁ - macroExc[b]` for microblock `mb = b * r + c`.
-/
@[expose] def treeMicroMinExc {m : ℕ} (T : RootedTreeDFS m) (L b c : ℕ) : ℕ :=
  let mb := b * treeR L + c
  let excB := if b * treeB1 L ≤ 2 * (m + 1) then
    2 * ((treeBpPad T L).take (b * treeB1 L)).count true - b * treeB1 L else 0
  ((List.range (treeB2 L)).map fun t =>
    if mb * treeB2 L + t < 2 * (m + 1) then
      bpExcess T (mb * treeB2 L + t) + treeB1 L - excB
    else 2 * treeB1 L + 1).foldl min (2 * treeB1 L + 1)

theorem treeMicroMinExc_le {m : ℕ} (T : RootedTreeDFS m) (L b c : ℕ) :
    treeMicroMinExc T L b c ≤ 2 * treeB1 L + 1 :=
  foldl_min_le_init _ _

/-- Excess change over any sub-interval `[a, k]` is bounded by `k - a + 1`. -/
theorem bpExcess_sub_interval {m L a k : ℕ} (T : RootedTreeDFS m) (ha : a ≤ k)
    (hk : k < 2 * (m + 1)) :
    let excA := 2 * ((treeBpPad T L).take a).count true - a
    let cnt := (((treeBpPad T L).drop a).take (k + 1 - a)).count true
    bpExcess T k + (k + 1 - a) = excA + 2 * cnt ∧
    excA ≤ bpExcess T k + (k + 1 - a) ∧
    bpExcess T k ≤ excA + (k + 1 - a) := by
  intro excA cnt
  have hgeA := two_mul_take_ge (L := L) T (by omega : a ≤ 2 * (m + 1))
  have hgeK := two_mul_rank1_bpOfTree_ge T hk
  have htake : (treeBpPad T L).take (k + 1) =
      (treeBpPad T L).take a ++ ((treeBpPad T L).drop a).take (k + 1 - a) := by
    rw [← List.take_add, show a + (k + 1 - a) = k + 1 by omega]
  have hcnt_eq : rank1 (bpOfTree T) k = ((treeBpPad T L).take a).count true + cnt := by
    rw [rank1_bpOfTree_eq_count T hk, ← treeBpPad_take_count_eq (L := L) T (by omega),
      htake, List.count_append]
  have hcnt_le : cnt ≤ k + 1 - a := by
    have h1 := List.count_le_length (a := true) (l := ((treeBpPad T L).drop a).take (k + 1 - a))
    exact h1.trans (List.length_take_le _ _)
  rw [bpExcess_eq]
  dsimp only [excA]
  omega

/-- Packed min-excess word list for all `nMac` macro-chunks (`nMac * treeWminWord L` bits). -/
@[expose] def treeMacroMinWords {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List Bool :=
  ((List.range (treeNMac m L)).map fun b =>
    encodeArray (treeWexc L) ((List.range (treeR L)).map (treeMicroMinExc T L b))).flatten

theorem length_treeMacroMinWords {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    (treeMacroMinWords T L).length = treeNMac m L * treeWminWord L := by
  simp only [treeMacroMinWords, treeWminWord_eq]
  rw [List.length_flatten, List.map_map]
  have h1 : List.map (List.length ∘ fun b =>
      encodeArray (treeWexc L) ((List.range (treeR L)).map (treeMicroMinExc T L b)))
      (List.range (treeNMac m L)) = List.replicate (treeNMac m L) (treeR L * treeWexc L) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp [length_encodeArray]
  rw [h1, List.sum_replicate, smul_eq_mul]

/-- Target macro-chunk `openPos T (T.parent v_i) / B₁` for each macro-pioneer `i < popcount`. -/
@[expose] noncomputable def treePioTarget {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List ℕ :=
  (List.range (popcount (isMacroPio T (treeB1 L)))).map fun i =>
    let j := selPos (isMacroPio T (treeB1 L)) (i + 1)
    let r := rank1 (bpOfTree T) j
    if hr : 0 < r ∧ r - 1 < m + 1 then
      openPos T (T.parent ⟨r - 1, hr.2⟩) / treeB1 L
    else 0

theorem treePioTarget_spec {m L : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m)
    {v : Fin (m + 1)} (hv : 0 < v.val)
    (hfar : openPos T (T.parent v) / treeB1 L < openPos T v / treeB1 L) :
    let pr := rank1 (isMacroPio T (treeB1 L)) (openPos T v)
    1 ≤ pr ∧ pr ≤ popcount (isMacroPio T (treeB1 L)) ∧
    (treePioTarget T L)[pr - 1]'(by
      simp only [treePioTarget, List.length_map, List.length_range]
      have h1 := (macroPio_same_target_block T (by have := treeB1_pos hL; omega) hv hfar).1
      have h2 := rank1_le_popcount (isMacroPio T (treeB1 L)) (openPos T v)
      omega) = openPos T (T.parent v) / treeB1 L := by
  intro pr
  obtain ⟨hpr1, vstar, hvstar_eq, hblk_eq⟩ :=
    macroPio_same_target_block T (by have := treeB1_pos hL; omega) hv hfar
  have hpr2 : pr ≤ popcount (isMacroPio T (treeB1 L)) :=
    rank1_le_popcount (isMacroPio T (treeB1 L)) (openPos T v)
  refine ⟨hpr1, hpr2, ?_⟩
  have hlen_eq : (treePioTarget T L).length = popcount (isMacroPio T (treeB1 L)) := by
    simp [treePioTarget]
  have hget : (treePioTarget T L)[pr - 1]'(by rw [hlen_eq]; omega) =
      (let j := selPos (isMacroPio T (treeB1 L)) (pr - 1 + 1)
       let r := rank1 (bpOfTree T) j
       if hr : 0 < r ∧ r - 1 < m + 1 then
         openPos T (T.parent ⟨r - 1, hr.2⟩) / treeB1 L
       else 0) := by
    unfold treePioTarget
    rw [List.getElem_map, List.getElem_range]
  rw [hget]
  dsimp only
  rw [show pr - 1 + 1 = pr by omega, ← hvstar_eq, rank1_bpOfTree_openPos T vstar]
  have hcond : 0 < vstar.val + 1 ∧ vstar.val + 1 - 1 < m + 1 :=
    ⟨Nat.succ_pos _, by simpa using vstar.isLt⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hvfin : (⟨vstar.val + 1 - 1, hcond.2⟩ : Fin (m + 1)) = vstar := Fin.ext (by simp)
  rw [hvfin, hblk_eq]

/-! ## Exact 3-step `bwd_search` correctness theorem -/

/-- Exact microblock `bwdLeafVal` recovery when `q* = p - 1` lies inside microblock `mb` with
offset `< off` and `mb * B₂ + off ≤ 2 * (m + 1)`. -/
theorem treeLarge_bwd_in_micro {m L mb off d_v qStar : ℕ} (hL : 2 ^ 26 ≤ L)
    (T : RootedTreeDFS m) (hmb : mb < (treeNMac m L + 1) * treeR L)
    (hoff : off ≤ treeB2 L) (hoff_N : mb * treeB2 L + off ≤ 2 * (m + 1))
    (hq_lo : mb * treeB2 L ≤ qStar) (hq_hi : qStar < mb * treeB2 L + off)
    (hq_lt_N : qStar < 2 * (m + 1))
    (hq_exc : bpExcess T qStar = d_v - 1) (hdv_pos : 1 ≤ d_v)
    (hafter : ∀ k, qStar < k → k < mb * treeB2 L + off → k < 2 * (m + 1) → d_v ≤ bpExcess T k) :
    let excM := 2 * ((treeBpPad T L).take (mb * treeB2 L)).count true - mb * treeB2 L
    let pat := readBits (treeBpPad T L) (mb * treeB2 L) (treeB2 L)
    excM ≤ d_v + treeB2 L ∧
    d_v + treeB2 L - excM < treeRelTSpan L ∧
    bwdLeafVal (treeB2 L) pat off (d_v + treeB2 L - excM) = qStar - mb * treeB2 L + 1 := by
  intro excM pat
  have hB2 : 0 < treeB2 L := by have := treeB2_ge hL; omega
  have hfit : mb * treeB2 L + treeB2 L ≤ (treeBpPad T L).length := by
    rw [length_treeBpPad hL T]
    have h1 : (mb + 1) * treeB2 L ≤ ((treeNMac m L + 1) * treeR L) * treeB2 L :=
      Nat.mul_le_mul_right _ hmb
    have h2 : (treeNMac m L + 1) * treeR L * treeB2 L = (treeNMac m L + 1) * treeB1 L := by
      simp only [treeB1_eq]; ring
    rw [Nat.add_mul, Nat.one_mul, h2] at h1; exact h1
  have hsubQ := bpExcess_sub_interval (L := L) T hq_lo hq_lt_N
  have hexc_le : excM ≤ d_v + treeB2 L := by
    have := hsubQ.2.1; dsimp only [excM] at this ⊢; omega
  have hrel_lt : d_v + treeB2 L - excM < treeRelTSpan L := by
    have := hsubQ.2.2; simp only [treeRelTSpan_eq, excM] at this ⊢; omega
  refine ⟨hexc_le, hrel_lt, ?_⟩
  have hshift : ∀ t < off, mb * treeB2 L + t < 2 * (m + 1) →
      2 * popPrefixVal pat t + treeB2 L - (t + 1) =
        bpExcess T (mb * treeB2 L + t) + treeB2 L - excM ∧
      excM ≤ bpExcess T (mb * treeB2 L + t) + treeB2 L := fun t ht hltN => by
    have hpop := popPrefixVal_readBits_eq (treeBpPad T L) hfit (by omega : t < treeB2 L)
    have hsub := bpExcess_sub_interval (L := L) T (a := mb * treeB2 L) (k := mb * treeB2 L + t)
      (by omega) hltN
    have hdiff : mb * treeB2 L + t + 1 - mb * treeB2 L = t + 1 := by omega
    rw [hdiff] at hsub
    dsimp only [pat]
    rw [hpop]
    dsimp only [excM] at hsub ⊢
    omega
  refine bwdLeafVal_eq_succ_of_max (tStar := qStar - mb * treeB2 L) (by omega) ?_ ?_
  · have hs := hshift (qStar - mb * treeB2 L) (by omega) (by omega)
    rw [show mb * treeB2 L + (qStar - mb * treeB2 L) = qStar by omega] at hs
    omega
  · intro t ht1 ht2
    have hltN : mb * treeB2 L + t < 2 * (m + 1) := by omega
    have hs := hshift t ht2 hltN
    have ha := hafter (mb * treeB2 L + t) (by omega) (by omega) hltN
    omega


/-! ## Assembly of the 19-chunk height-1 `encodeTreeLarge` payload -/

/-- The 19 contiguous payload chunks of the height-1 large-tree encoding for `T : RootedTreeDFS m`
with `L = Nat.log 2 (m + 1) ≥ 2 ^ 26`. -/
@[expose] noncomputable def treeLargeChunks {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    List (List Bool) :=
  [ treeBpPad T L,
    encodeArray (treeWpos L) (treeRankSuper T L),
    encodeArray (treeWrm L) (treeRankMicro T L),
    encodeArray (treeWpos L) ((List.range (treeNG1 m L)).map (s1Start T L)),
    encodeArray 1 ((List.range (treeNG1 m L)).map fun g₁ => if s1IsSparse T L g₁ then 1 else 0),
    encodeArray (treeWptr L) (treeS1Ptr T L),
    encodeArray (treeWptr L) (treeS1PayPtr T L),
    (s1SparseList T L).flatten,
    (s1L2DirList T L).flatten,
    (s1L2PayListAll T L).flatten,
    encodeArray (treeWpos L) (treeMacroExc T L),
    treeMacroMinWords T L,
    encodeDense (2 * (m + 1)) (isMacroPio T (treeB1 L)),
    encodeArray (treeWpos L) (treePioTarget T L),
    popPrefixTbl L,
    selChildTbl L,
    selLeafTbl L,
    lastLtTbl L,
    bwdLeafTbl L ]

/-- Header word width `2 * L + 8` for `treeLargeHeader`, large enough for every chunk offset. -/
@[expose] def treeWhdr (L : ℕ) : ℕ := 2 * L + 8

/-- The 39-word header array for `encodeTreeLarge`. -/
@[expose] noncomputable def treeLargeHeader {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List ℕ :=
  let chunks := treeLargeChunks T L
  let off0 := denseHb (2 * (m + 1)) + 39 * treeWhdr L
  let offAt : ℕ → ℕ := fun k => off0 + ((chunks.take k).map List.length).sum
  [ treeB2 L, treeR L, treeB1 L, treeG1 L, treeG2 L,
    treeWpos L, treeWptr L, treeWrm L, treeWselWord L, treeWminWord L,
    treeWrel1 L, treeWoff2 L, treeWl2Rec L, treeWpop L, treeWleaf L,
    denseHb (2 * (m + 1)),
    treeTgtSpan L, treeLimSpan L, treeOffSpan L, treeRelTSpan L,
    offAt 0, offAt 1, offAt 2, offAt 3, offAt 4, offAt 5, offAt 6, offAt 7, offAt 8, offAt 9,
    offAt 10, offAt 11, offAt 12, offAt 13, offAt 14, offAt 15, offAt 16, offAt 17, offAt 18 ]

/-- Complete serialized height-1 large-tree encoding (excluding the 1-bit outer tag). -/
@[expose] noncomputable def encodeTreeLarge {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) : List Bool :=
  encodeNat (denseHb (2 * (m + 1))) (treeWhdr L) ++
    encodeArray (treeWhdr L) (treeLargeHeader T L) ++
    (treeLargeChunks T L).flatten

theorem length_treeLargeHeader {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    (treeLargeHeader T L).length = 39 := by
  simp [treeLargeHeader]

theorem treeOverhead_eq (m : ℕ) :
    treeOverhead m = (treeSmallConst : ℝ) + (denseSmallConst : ℝ) +
      3000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := rfl

theorem treeBpPad_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    treeBpPad T L =
      bpListOfTree T ++ List.replicate ((treeNMac m L + 1) * treeB1 L - 2 * (m + 1)) false := rfl

theorem treeRankSuper_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    treeRankSuper T L = (List.range (treeNMac m L + 1)).map fun b =>
      ((treeBpPad T L).take (b * treeB1 L)).count true := rfl

theorem treeRankMicro_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    treeRankMicro T L = (List.range ((treeNMac m L + 1) * treeR L)).map fun mb =>
      ((treeBpPad T L).take (mb * treeB2 L)).count true -
        ((treeBpPad T L).take ((mb / treeR L) * treeB1 L)).count true := rfl

theorem treeNG1_eq (m L : ℕ) : treeNG1 m L = (m + 1 + treeG1 L - 1) / treeG1 L := rfl

theorem treeOpenOrEnd_eq {m : ℕ} (T : RootedTreeDFS m) (v : ℕ) :
    treeOpenOrEnd T v = if hv : v < m + 1 then openPos T ⟨v, hv⟩ else 2 * (m + 1) := rfl

theorem s1Start_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) :
    s1Start T L g₁ = treeOpenOrEnd T (g₁ * treeG1 L) := rfl

theorem s1Span_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) :
    s1Span T L g₁ = treeOpenOrEnd T ((g₁ + 1) * treeG1 L) - treeOpenOrEnd T (g₁ * treeG1 L) := rfl

theorem s1IsSparse_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) :
    s1IsSparse T L g₁ = decide (L ^ 5 ≤ s1Span T L g₁) := rfl

theorem s1Count_eq (m L g₁ : ℕ) :
    s1Count m L g₁ = min (treeG1 L) (m + 1 - g₁ * treeG1 L) := rfl

theorem s1NSub_eq (m L g₁ : ℕ) :
    s1NSub m L g₁ = (s1Count m L g₁ + treeG2 L - 1) / treeG2 L := rfl

theorem s1SparseChunk_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) :
    s1SparseChunk T L g₁ =
      if s1IsSparse T L g₁ then
        encodeArray (treeWpos L) ((List.range (s1Count m L g₁)).map fun i =>
          treeOpenOrEnd T (g₁ * treeG1 L + i))
      else [] := rfl

theorem s2Start_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) :
    s2Start T L g₁ g₂ = treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L) := rfl

theorem s2Count_eq (m L g₁ g₂ : ℕ) :
    s2Count m L g₁ g₂ = min (treeG2 L) (m + 1 - (g₁ * treeG1 L + g₂ * treeG2 L)) := rfl

theorem s2PayChunk_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) :
    s2PayChunk T L g₁ g₂ =
      if s2IsSparse T L g₁ g₂ then
        encodeArray (treeWrel1 L) ((List.range (s2Count m L g₁ g₂)).map fun i =>
          treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L + i) - s1Start T L g₁)
      else
        let v₂ := g₁ * treeG1 L + g₂ * treeG2 L
        let mb₀ := s2Start T L g₁ g₂ / treeB2 L
        encodeArray (treeWcum L) ((List.range (treeR L)).map fun c =>
          min (treeG2 L) (((treeBpPad T L).take ((mb₀ + c + 1) * treeB2 L)).count true - v₂)) := rfl

theorem s1L2PayList_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) :
    s1L2PayList T L g₁ =
      if s1IsSparse T L g₁ then []
      else (List.range (s1NSub m L g₁)).map (s2PayChunk T L g₁) := rfl

theorem s2LocalOff_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ g₂ : ℕ) :
    s2LocalOff T L g₁ g₂ = (((s1L2PayList T L g₁).take g₂).map List.length).sum := rfl

theorem s1L2DirChunk_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) :
    s1L2DirChunk T L g₁ =
      if s1IsSparse T L g₁ then []
      else ((List.range (s1NSub m L g₁)).map (s2DirRecord T L g₁)).flatten := rfl

theorem s1L2PayChunk_eq {m : ℕ} (T : RootedTreeDFS m) (L g₁ : ℕ) :
    s1L2PayChunk T L g₁ = (s1L2PayList T L g₁).flatten := rfl

theorem s1SparseList_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    s1SparseList T L = (List.range (treeNG1 m L)).map (s1SparseChunk T L) := rfl

theorem s1L2DirList_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    s1L2DirList T L = (List.range (treeNG1 m L)).map (s1L2DirChunk T L) := rfl

theorem s1L2PayListAll_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    s1L2PayListAll T L = (List.range (treeNG1 m L)).map (s1L2PayChunk T L) := rfl

theorem treeS1Ptr_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    treeS1Ptr T L = (List.range (treeNG1 m L)).map fun g₁ =>
      if s1IsSparse T L g₁ then (((s1SparseList T L).take g₁).map List.length).sum
      else (((s1L2DirList T L).take g₁).map List.length).sum := rfl

theorem treeS1PayPtr_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    treeS1PayPtr T L = (List.range (treeNG1 m L)).map fun g₁ =>
      (((s1L2PayListAll T L).take g₁).map List.length).sum := rfl

theorem treeMacroExc_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    treeMacroExc T L = (List.range (treeNMac m L + 1)).map fun b =>
      if b * treeB1 L ≤ 2 * (m + 1) then
        2 * ((treeBpPad T L).take (b * treeB1 L)).count true - b * treeB1 L
      else 0 := rfl

theorem treeMicroMinExc_eq {m : ℕ} (T : RootedTreeDFS m) (L b c : ℕ) :
    treeMicroMinExc T L b c =
      let mb := b * treeR L + c
      let excB := if b * treeB1 L ≤ 2 * (m + 1) then
        2 * ((treeBpPad T L).take (b * treeB1 L)).count true - b * treeB1 L else 0
      ((List.range (treeB2 L)).map fun t =>
        if mb * treeB2 L + t < 2 * (m + 1) then
          bpExcess T (mb * treeB2 L + t) + treeB1 L - excB
        else 2 * treeB1 L + 1).foldl min (2 * treeB1 L + 1) := rfl

theorem treePioTarget_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    treePioTarget T L = (List.range (popcount (isMacroPio T (treeB1 L)))).map fun i =>
      let j := selPos (isMacroPio T (treeB1 L)) (i + 1)
      let r := rank1 (bpOfTree T) j
      if hr : 0 < r ∧ r - 1 < m + 1 then openPos T (T.parent ⟨r - 1, hr.2⟩) / treeB1 L
      else 0 := rfl

theorem treeLargeChunks_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    treeLargeChunks T L =
      [ treeBpPad T L,
        encodeArray (treeWpos L) (treeRankSuper T L),
        encodeArray (treeWrm L) (treeRankMicro T L),
        encodeArray (treeWpos L) ((List.range (treeNG1 m L)).map (s1Start T L)),
        encodeArray 1 ((List.range (treeNG1 m L)).map fun g₁ =>
          if s1IsSparse T L g₁ then 1 else 0),
        encodeArray (treeWptr L) (treeS1Ptr T L),
        encodeArray (treeWptr L) (treeS1PayPtr T L),
        (s1SparseList T L).flatten,
        (s1L2DirList T L).flatten,
        (s1L2PayListAll T L).flatten,
        encodeArray (treeWpos L) (treeMacroExc T L),
        treeMacroMinWords T L,
        encodeDense (2 * (m + 1)) (isMacroPio T (treeB1 L)),
        encodeArray (treeWpos L) (treePioTarget T L),
        popPrefixTbl L, selChildTbl L, selLeafTbl L, lastLtTbl L, bwdLeafTbl L ] := rfl

theorem treeWhdr_eq (L : ℕ) : treeWhdr L = 2 * L + 8 := rfl

theorem encodeTreeLarge_eq {m : ℕ} (T : RootedTreeDFS m) (L : ℕ) :
    encodeTreeLarge T L = encodeNat (denseHb (2 * (m + 1))) (treeWhdr L) ++
      encodeArray (treeWhdr L) (treeLargeHeader T L) ++ (treeLargeChunks T L).flatten := rfl

end Papers.arxiv_1811_01248
