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

public import Papers.arxiv_1810_02099.Periodic
public import Papers.arxiv_1810_02099.WordRAM.Compress
public import Papers.arxiv_1810_02099.WordRAM.ColorCount
public import Papers.arxiv_1810_02099.WordRAM.Runs
public import Papers.arxiv_1810_02099.WordRAM.PeriodicHelpers
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Algorithm for Theorem 2 (`LPCF`, `main.tex:259-322`)

Assembles the full linear-time Word-RAM implementation `lpcfProg` of the Section 3 Algorithm 2
for the Longest Periodic-Preserved Common Factor problem (`arXiv:1810.02099`):

1. Polynomial-alphabet radix compression (`compressAlphabetProg`) maps `xs.flatten` over
   `{1, …, N ^ c}` to dense positive ranks in `{1, …, N}`.
2. Sentinel concatenation (`buildConcatProg`) builds `T = concatSent N xs'` and `posCol[0..M)`
   where `M = N + k`.
3. Kärkkäinen–Sanders DC3 (`dc3Prog`), Kasai (`kasaiProg`), Fischer–Heun RMQ (`rmqBuildProg`),
   and the monotone-stack LCP Cartesian tree (`lcpTreeProg`) build the suffix-array/GST structure.
4. Leaf colour mapping (`buildLeafColProg`) and Hui's colour-set-size algorithm (`colorCountProg`)
   compute the nearest `k'`-good ancestor depth for every suffix leaf in `O(M)` time.
5. Bannai et al. linear-time runs computation (`runsProg`) finds all runs of `T` in `O(M)` time,
   which by `isRun_concatSent_iff` correspond 1-to-1 with the runs of all `xs'[s]`.
6. The linear scan `scoreRunsProg` evaluates Algorithm 2's score over all emitted runs and returns
   `lpcf xs k'`.

Lifted via `Realizes.exists_standard_basis_init_program_state_from_words` to a width-blind
standard-basis Word-RAM program (`Program .standard r`, `¬prog.ReadsWidth`) returning `lpcf xs k'`
in `O((c + 1) * (N + k + 1))` steps (`O(N + 1)` for fixed exponent `c` and nonempty strings).
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Input Encoding, Unflattening, and Pipeline Programs -/

/-- Canonical flat Word-RAM input encoding
`[c, k', |xs|, N] ++ xs.map List.length ++ xs.flatten` for Theorem 2 (`LPCF`). -/
@[expose] def lpcfInput (c k' : ℕ) (xs : List (List ℕ)) : List ℕ :=
  [c, k', xs.length, (xs.map List.length).sum] ++ xs.map List.length ++ xs.flatten

private def unflattenWith : List ℕ → List ℕ → List (List ℕ)
  | [], _ => []
  | len :: rest, flat => flat.take len :: unflattenWith rest (flat.drop len)

private theorem length_unflattenWith (lens flat : List ℕ) :
    (unflattenWith lens flat).length = lens.length := by
  induction lens generalizing flat with
  | nil => rfl
  | cons _ _ ih => simp [unflattenWith, ih]

private theorem getElem_length_unflattenWith {lens flat : List ℕ} (hsum : lens.sum = flat.length)
    {s : ℕ} (hs : s < lens.length) :
    ((unflattenWith lens flat)[s]'(by rw [length_unflattenWith]; exact hs)).length = lens[s] := by
  induction lens generalizing flat s with
  | nil => exact absurd hs (Nat.not_lt_zero _)
  | cons len rest ih =>
    simp only [List.sum_cons] at hsum
    cases s with
    | zero =>
      simp only [unflattenWith, List.getElem_cons_zero, List.length_take]
      omega
    | succ s =>
      simp only [unflattenWith, List.getElem_cons_succ]
      exact ih (by rw [List.length_drop]; omega) (by simpa using hs)

private theorem flatten_unflattenWith {lens flat : List ℕ} (hsum : lens.sum = flat.length) :
    (unflattenWith lens flat).flatten = flat := by
  induction lens generalizing flat with
  | nil =>
    simp only [List.sum_nil] at hsum
    simpa [unflattenWith] using (List.eq_nil_of_length_eq_zero hsum.symm).symm
  | cons len rest ih =>
    simp only [List.sum_cons] at hsum
    simp only [unflattenWith, List.flatten_cons]
    rw [ih (by rw [List.length_drop]; omega), List.take_append_drop]

private theorem map_length_unflattenWith {lens flat : List ℕ} (hsum : lens.sum = flat.length) :
    (unflattenWith lens flat).map List.length = lens := by
  refine List.ext_getElem (by simp [length_unflattenWith]) fun s h1 h2 => ?_
  rw [List.getElem_map]
  exact getElem_length_unflattenWith hsum h2

private theorem lpcf_state_mem_len {c k' : ℕ} {xs : List (List ℕ)} {j : ℕ} (hj : j < xs.length) :
    (Memory.State.init (lpcfInput c k' xs)).mem (5 + j) = xs[j].length := by
  simp only [Memory.State.init, Data.init, lpcfInput]
  have hne : 5 + j ≠ 0 := by omega
  simp only [hne, ↓reduceIte, show 5 + j - 1 = 4 + j by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  have heq : (xs.map List.length ++ xs.flatten)[4 + j - 4]'(by simp; omega) =
      (xs.map List.length ++ xs.flatten)[j]'(by simp; omega) := by congr 1; omega
  rw [heq, List.getElem_append_left (by simp only [List.length_map]; exact hj), List.getElem_map]

private theorem lpcf_state_mem_flat {c k' : ℕ} {xs : List (List ℕ)} {t : ℕ}
    (ht : t < (xs.map List.length).sum) :
    (Memory.State.init (lpcfInput c k' xs)).mem (5 + xs.length + t) =
      xs.flatten[t]'(by rw [length_flatten_eq]; exact ht) := by
  simp only [Memory.State.init, Data.init, lpcfInput]
  have hne : 5 + xs.length + t ≠ 0 := by omega
  simp only [hne, ↓reduceIte, show 5 + xs.length + t - 1 = 4 + (xs.length + t) by omega]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        length_flatten_eq]; omega)]
  simp only [Option.getD_some, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  have heq : (xs.map List.length ++ xs.flatten)[4 + (xs.length + t) - 4]'(by
      simp only [List.length_append, List.length_map, length_flatten_eq]; omega) =
      (xs.map List.length ++ xs.flatten)[xs.length + t]'(by
      simp only [List.length_append, List.length_map, length_flatten_eq]; omega) := by
    congr 1; omega
  rw [heq, List.getElem_append_right (by simp)]
  congr 1; simp

private theorem pow_lt_succ_pow_succ' {N c : ℕ} (hN : 1 ≤ N) :
    N ^ c < (N + 1) ^ (c + 1) := by
  have h1 : N ^ c ≤ (N + 1) ^ c := Nat.pow_le_pow_left (by omega) c
  have h2 : 1 ≤ (N + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ]
  nlinarith

private theorem lpcf_eq_zero_of_sum_eq_zero {xs : List (List ℕ)} {k' : ℕ} (hk' : 1 < k')
    (hsum : (xs.map List.length).sum = 0) : lpcf xs k' = 0 := by
  by_contra hne
  obtain ⟨w, hwlen, hper, S, hScard, hS⟩ := exists_lpcf_of_pos (Nat.pos_of_ne_zero hne)
  obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hlen_i : xs[i.1].length = 0 := by
    have hmem : xs[i.1].length ∈ xs.map List.length :=
      List.mem_map.mpr ⟨xs[i.1], List.getElem_mem _, rfl⟩
    exact Nat.eq_zero_of_le_zero (hsum ▸ List.le_sum_of_mem hmem)
  have hw_le : w.length ≤ xs[i.1].length := (hS i hiS).length_le
  obtain ⟨p, ⟨hp_pos, _⟩, h2p⟩ := hper
  omega

private def lpcfBuildPart1 (p : (ℕ × ℕ × ℕ) × ℕ) : Memory.Prog RMQMeta := do
  let c := p.1.1
  let k := p.1.2.1
  let N := p.1.2.2
  let base := p.2
  let M := N + k
  let m := M - 1
  let subWs := base + 48 * M + 12
  compressAlphabetProg ⟨c + 1, N, 5 + k, base, subWs⟩
  buildConcatProg ⟨5, base, base + M, base + 2 * M, k, N⟩
  dc3Prog ⟨base + M, M, M + 1, base + 3 * M, subWs⟩
  kasaiProg ⟨M, base + M, base + 3 * M, base + 4 * M, base + 5 * M⟩
  rmqBuildProg (base + 5 * M + 1, m, base + 17 * M)

private def lpcfBuildPart2 (p : (RMQMeta × (ℕ × ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let rmq := p.1.1
  let k' := p.1.2.1
  let k := p.1.2.2.1
  let N := p.1.2.2.2
  let base := p.2
  let M := N + k
  let m := M - 1
  let subWs := base + 48 * M + 12
  let _ ← lcpTreeProg ⟨base + 5 * M + 1, m, base + 6 * M, base + 7 * M, base + 8 * M, subWs⟩
  buildLeafColProg (base + 3 * M, base + 2 * M, base + 9 * M, M)
  colorCountProg ⟨rmq, base + 5 * M + 1, base + 6 * M, base + 7 * M, base + 8 * M,
    base + 9 * M, m, k, k', base + 10 * M, subWs⟩
  runsProg ⟨base + M, M, M + 1, base + 11 * M, base + 13 * M, base + 15 * M, subWs⟩

private def lpcfBuildAll (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let c := p.1.1.1
  let k' := p.1.1.2
  let k := p.1.2.1
  let N := p.1.2.2
  let base := p.2
  let rmq ← lpcfBuildPart1 ((c, k, N), base)
  lpcfBuildPart2 ((rmq, (k', k, N)), base)

/-- Linear-time Word-RAM implementation of Algorithm 2 for `LPCF` (`main.tex:288-322`).
Expects `d = ((c, k'), (k, N))` and lengths/characters in the
`Memory.State.init (lpcfInput c k' xs)` layout (`lens` at `5..5+k-1`, `flatten` at
`5+k..5+k+N-1`). -/
def lpcfProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let c := d.1.1
  let k' := d.1.2
  let k := d.2.1
  let N := d.2.2
  if k' < 2 then
    pure 0
  else if k < k' then
    pure 0
  else if N = 0 then
    pure 0
  else do
    let M := N + k
    let base ← Memory.allocDirty (145 * M + 60)
    let cnt ← lpcfBuildAll (((c, k'), (k, N)), base)
    scoreRunsProg ⟨base + 11 * M, base + 13 * M, base + 15 * M,
      base + 4 * M, base + 10 * M, cnt⟩

/-! ## Opaque 9-Stage Pipeline Definitions & Specification -/

private noncomputable def lcS1 (c k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s
    (compressAlphabetProg ⟨c + 1, N, 5 + k, base, base + 48 * (N + k) + 12⟩)

private noncomputable def lcS2 (c k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lcS1 c k N base s)
    (buildConcatProg ⟨5, base, base + (N + k), base + 2 * (N + k), k, N⟩)

private noncomputable def lcS3 (c k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lcS2 c k N base s)
    (dc3Prog ⟨base + (N + k), N + k, N + k + 1, base + 3 * (N + k), base + 48 * (N + k) + 12⟩)

private noncomputable def lcS4 (c k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lcS3 c k N base s)
    (kasaiProg ⟨N + k, base + (N + k), base + 3 * (N + k), base + 4 * (N + k),
      base + 5 * (N + k)⟩)

private noncomputable def lcRmq (c k N base : ℕ) (s : Memory.State) : RMQMeta :=
  (Memory.spec 0).clientResult (lcS4 c k N base s)
    (rmqBuildProg (base + 5 * (N + k) + 1, N + k - 1, base + 17 * (N + k)))

private noncomputable def lcS5 (c k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lcS4 c k N base s)
    (rmqBuildProg (base + 5 * (N + k) + 1, N + k - 1, base + 17 * (N + k)))

private noncomputable def lcS6 (c k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lcS5 c k N base s)
    (lcpTreeProg ⟨base + 5 * (N + k) + 1, N + k - 1, base + 6 * (N + k), base + 7 * (N + k),
      base + 8 * (N + k), base + 48 * (N + k) + 12⟩)

private noncomputable def lcS7 (c k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lcS6 c k N base s)
    (buildLeafColProg (base + 3 * (N + k), base + 2 * (N + k), base + 9 * (N + k), N + k))

private noncomputable def lcS8 (c k' k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lcS7 c k N base s)
    (colorCountProg ⟨lcRmq c k N base s, base + 5 * (N + k) + 1, base + 6 * (N + k),
      base + 7 * (N + k), base + 8 * (N + k), base + 9 * (N + k), N + k - 1, k, k',
      base + 10 * (N + k), base + 48 * (N + k) + 12⟩)

private noncomputable def lcCnt (c k' k N base : ℕ) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult (lcS8 c k' k N base s)
    (runsProg ⟨base + (N + k), N + k, N + k + 1, base + 11 * (N + k),
      base + 13 * (N + k), base + 15 * (N + k), base + 48 * (N + k) + 12⟩)

private noncomputable def lcS9 (c k' k N base : ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (lcS8 c k' k N base s)
    (runsProg ⟨base + (N + k), N + k, N + k + 1, base + 11 * (N + k),
      base + 13 * (N + k), base + 15 * (N + k), base + 48 * (N + k) + 12⟩)

private noncomputable def lcXs' (c k N base : ℕ) (xs : List (List ℕ)) (s : Memory.State) :
    List (List ℕ) :=
  unflattenWith (xs.map List.length) (memList (lcS1 c k N base s).mem base N)

private noncomputable def lcSA (c k N base : ℕ) (s : Memory.State) : List ℕ :=
  memList (lcS3 c k N base s).mem (base + 3 * (N + k)) (N + k)

private theorem lpcfBuildPart1_res_state (c k N base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (lpcfBuildPart1 ((c, k, N), base)) = lcRmq c k N base s ∧
    (Memory.spec 0).clientState s (lpcfBuildPart1 ((c, k, N), base)) = lcS5 c k N base s := by
  unfold lpcfBuildPart1; dsimp only
  constructor
  · rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind]; rfl
  · rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind]; rfl

private theorem lpcfBuildAll_res_state (c k' k N base : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (lpcfBuildAll (((c, k'), (k, N)), base)) =
      lcCnt c k' k N base s ∧
    (Memory.spec 0).clientState s (lpcfBuildAll (((c, k'), (k, N)), base)) =
      lcS9 c k' k N base s := by
  have ⟨hr1, hs1⟩ := lpcfBuildPart1_res_state c k N base s
  unfold lpcfBuildAll; dsimp only
  constructor
  · rw [clientResult_bind, hr1, hs1]
    unfold lpcfBuildPart2; dsimp only
    rw [clientResult_bind, clientResult_bind, clientResult_bind]; rfl
  · rw [clientState_bind, hr1, hs1]
    unfold lpcfBuildPart2; dsimp only
    rw [clientState_bind, clientState_bind, clientState_bind]; rfl

private theorem getElem_concatSent_bounds {N : ℕ} {xs : List (List ℕ)}
    (hbd : ∀ x ∈ xs, ∀ a ∈ x, 1 ≤ a ∧ a ≤ N) {pos : ℕ}
    (hpos : pos < (xs.map List.length).sum + xs.length) :
    1 ≤ (concatSent N xs)[pos]'(by rw [length_concatSent]; exact hpos) ∧
    (concatSent N xs)[pos]'(by rw [length_concatSent]; exact hpos) ≤ N + xs.length := by
  obtain ⟨s, hs, j, hj, rfl⟩ := exists_sentOffset_decomp hpos
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · rw [getElem_concatSent_char (N := N) hs hlt]
    have hm := hbd xs[s] (List.getElem_mem hs) xs[s][j] (List.getElem_mem hlt)
    omega
  · rw [getElem_concatSent_sentinel (N := N) hs]
    omega

private theorem posColor_lt {xs : List (List ℕ)} {pos : ℕ}
    (hpos : pos < (xs.map List.length).sum + xs.length) :
    posColor xs pos < xs.length := by
  obtain ⟨s, hs, j, hj, rfl⟩ := exists_sentOffset_decomp hpos
  rw [posColor_sentOffset hs hj]
  exact hs

private structure LpcfStagesSpec (c k' k N base : ℕ) (xs : List (List ℕ))
    (s : Memory.State) : Prop where
  hfr1 : (lcS1 c k N base s).frontier = s.frontier
  hfr2 : (lcS2 c k N base s).frontier = s.frontier
  hfr3 : (lcS3 c k N base s).frontier = s.frontier
  hfr4 : (lcS4 c k N base s).frontier = s.frontier
  hfr5 : (lcS5 c k N base s).frontier = s.frontier
  hfr6 : (lcS6 c k N base s).frontier = s.frontier
  hfr7 : (lcS7 c k N base s).frontier = s.frontier
  hfr8 : (lcS8 c k' k N base s).frontier = s.frontier
  hfr9 : (lcS9 c k' k N base s).frontier = s.frontier
  hcv : CompressValid ⟨c + 1, N, 5 + k, base, base + 48 * (N + k) + 12⟩ s.mem
  hbc_d : BuildConcatDisj ⟨5, base, base + (N + k), base + 2 * (N + k), k, N⟩
  hxs'_len : (lcXs' c k N base xs s).length = k
  hxs'_sum : ((lcXs' c k N base xs s).map List.length).sum = N
  hxs'_bd : ∀ x' ∈ lcXs' c k N base xs s, ∀ a ∈ x', 1 ≤ a ∧ a ≤ N
  hxs'_lpcf : lpcf xs k' = lpcf (lcXs' c k N base xs s) k'
  hs1_len : ∀ j (hj : j < (lcXs' c k N base xs s).length),
    (lcS1 c k N base s).mem (5 + j) = (lcXs' c k N base xs s)[j].length
  hdc3_v : DC3Valid ⟨base + (N + k), N + k, N + k + 1, base + 3 * (N + k),
    base + 48 * (N + k) + 12⟩ (lcS2 c k N base s).mem
  hk_d : KasaiDisj ⟨N + k, base + (N + k), base + 3 * (N + k), base + 4 * (N + k),
    base + 5 * (N + k)⟩
  hsa : IsSuffixArray (concatSent N (lcXs' c k N base xs s)) (lcSA c k N base s)
  hs3_T : ∀ i (hi : i < N + k), (lcS3 c k N base s).mem (base + (N + k) + i) =
    (concatSent N (lcXs' c k N base xs s))[i]'(by
      rw [length_concatSent, hxs'_sum, hxs'_len]; exact hi)
  hs3_sa : ∀ r (hr : r < N + k), (lcS3 c k N base s).mem (base + 3 * (N + k) + r) =
    (lcSA c k N base s)[r]'(by
      rw [hsa.length_eq, length_concatSent, hxs'_sum, hxs'_len]; exact hr)
  hlt_v : LCPTreeValid ⟨base + 5 * (N + k) + 1, N + k - 1, base + 6 * (N + k),
    base + 7 * (N + k), base + 8 * (N + k), base + 48 * (N + k) + 12⟩
  hs6_sa_lt : ∀ ℓ < N + k, (lcS6 c k N base s).mem (base + 3 * (N + k) + ℓ) < N + k
  hcc_v : ColorCountValid ⟨lcRmq c k N base s, base + 5 * (N + k) + 1, base + 6 * (N + k),
    base + 7 * (N + k), base + 8 * (N + k), base + 9 * (N + k), N + k - 1, k, k',
    base + 10 * (N + k), base + 48 * (N + k) + 12⟩ (lcS7 c k N base s).mem
  hrmq_bs : (lcRmq c k N base s).blkSigBase = base + 17 * (N + k)
  hrn_v : RunsValid ⟨base + (N + k), N + k, N + k + 1, base + 11 * (N + k),
    base + 13 * (N + k), base + 15 * (N + k), base + 48 * (N + k) + 12⟩ (lcS8 c k' k N base s).mem
  hcnt_le : lcCnt c k' k N base s ≤ 2 * (N + k)
  hs9_runs : ∀ idx < lcCnt c k' k N base s,
    IsRun (concatSent N (lcXs' c k N base xs s))
      ⟨(lcS9 c k' k N base s).mem (base + 11 * (N + k) + idx),
       (lcS9 c k' k N base s).mem (base + 13 * (N + k) + idx),
       (lcS9 c k' k N base s).mem (base + 15 * (N + k) + idx)⟩
  hs9_cov : ∀ run, IsRun (concatSent N (lcXs' c k N base xs s)) run →
    ∃ idx < lcCnt c k' k N base s,
      (lcS9 c k' k N base s).mem (base + 11 * (N + k) + idx) = run.l ∧
      (lcS9 c k' k N base s).mem (base + 13 * (N + k) + idx) = run.r ∧
      (lcS9 c k' k N base s).mem (base + 15 * (N + k) + idx) = run.p
  hs9_rk : ∀ r (hr : r < (lcSA c k N base s).length),
    (lcS9 c k' k N base s).mem (base + 4 * (N + k) + (lcSA c k N base s)[r]) = r
  hs9_lg : ∀ ℓ, ℓ < N + k →
    (lcS9 c k' k N base s).mem (base + 10 * (N + k) + ℓ) =
      maxGoodAncestorWeight
        (fun u => (lcpArray (concatSent N (lcXs' c k N base xs s))
          (lcSA c k N base s))[u + 1]?.getD 0)
        (fun r => posColor (lcXs' c k N base xs s) ((lcSA c k N base s)[r]?.getD 0))
        (N + k - 1) k' ℓ
  hcost : memoryCost (lpcfBuildAll (((c, k'), (k, N)), base)) s ≤
    (17 * c + 2400) * (N + k) + 900

private structure LpcfStages1Spec (c k N base : ℕ) (xs : List (List ℕ))
    (s : Memory.State) : Prop where
  hfr1 : (lcS1 c k N base s).frontier = s.frontier
  hfr2 : (lcS2 c k N base s).frontier = s.frontier
  hfr3 : (lcS3 c k N base s).frontier = s.frontier
  hfr4 : (lcS4 c k N base s).frontier = s.frontier
  hfr5 : (lcS5 c k N base s).frontier = s.frontier
  hcv : CompressValid ⟨c + 1, N, 5 + k, base, base + 48 * (N + k) + 12⟩ s.mem
  hbc_d : BuildConcatDisj ⟨5, base, base + (N + k), base + 2 * (N + k), k, N⟩
  hxs'_len : (lcXs' c k N base xs s).length = k
  hxs'_sum : ((lcXs' c k N base xs s).map List.length).sum = N
  hxs'_bd : ∀ x' ∈ lcXs' c k N base xs s, ∀ a ∈ x', 1 ≤ a ∧ a ≤ N
  hxs'_lpcf : ∀ k', 2 ≤ k' → k' ≤ k → lpcf xs k' = lpcf (lcXs' c k N base xs s) k'
  hs1_len : ∀ j (hj : j < (lcXs' c k N base xs s).length),
    (lcS1 c k N base s).mem (5 + j) = (lcXs' c k N base xs s)[j].length
  hdc3_v : DC3Valid ⟨base + (N + k), N + k, N + k + 1, base + 3 * (N + k),
    base + 48 * (N + k) + 12⟩ (lcS2 c k N base s).mem
  hk_d : KasaiDisj ⟨N + k, base + (N + k), base + 3 * (N + k), base + 4 * (N + k),
    base + 5 * (N + k)⟩
  hsa : IsSuffixArray (concatSent N (lcXs' c k N base xs s)) (lcSA c k N base s)
  hs2_pc : ∀ p < N + k, (lcS2 c k N base s).mem (base + 2 * (N + k) + p) =
    posColor (lcXs' c k N base xs s) p
  hs3_T : ∀ i (hi : i < N + k), (lcS3 c k N base s).mem (base + (N + k) + i) =
    (concatSent N (lcXs' c k N base xs s))[i]'(by
      rw [length_concatSent, hxs'_sum, hxs'_len]; exact hi)
  hs3_sa : ∀ r (hr : r < N + k), (lcS3 c k N base s).mem (base + 3 * (N + k) + r) =
    (lcSA c k N base s)[r]'(by
      rw [hsa.length_eq, length_concatSent, hxs'_sum, hxs'_len]; exact hr)
  hs3_pres : ∀ addr, (addr < base + 3 * (N + k) ∨ base + 3 * (N + k) + (N + k) ≤ addr) →
    (addr < base + 48 * (N + k) + 12 ∨
      base + 48 * (N + k) + 12 + dc3WsSize (N + k) (N + k + 1) ≤ addr) →
    (lcS3 c k N base s).mem addr = (lcS2 c k N base s).mem addr
  hs4_rk : ∀ r (hr : r < N + k), (lcS4 c k N base s).mem
    (base + 4 * (N + k) + (lcSA c k N base s)[r]'(by
      rw [hsa.length_eq, length_concatSent, hxs'_sum, hxs'_len]; exact hr)) = r
  hs4_lcp : ∀ r (hr : r < N + k), (lcS4 c k N base s).mem (base + 5 * (N + k) + r) =
    (lcpArray (concatSent N (lcXs' c k N base xs s)) (lcSA c k N base s))[r]'(by
      rw [length_lcpArray, hsa.length_eq, length_concatSent, hxs'_sum, hxs'_len]; exact hr)
  hs4_pres : ∀ addr, (addr < base + 4 * (N + k) ∨ base + 4 * (N + k) + (N + k) ≤ addr) →
    (addr < base + 5 * (N + k) ∨ base + 5 * (N + k) + (N + k) ≤ addr) →
    (lcS4 c k N base s).mem addr = (lcS3 c k N base s).mem addr
  hrmq_arr : (lcRmq c k N base s).arrBase = base + 5 * (N + k) + 1
  hrmq_n : (lcRmq c k N base s).n = N + k - 1
  hrmq_bs : (lcRmq c k N base s).blkSigBase = base + 17 * (N + k)
  hrmq_b1 : (lcRmq c k N base s).blkSigBase + (lcRmq c k N base s).M ≤
    base + 17 * (N + k) + 30 * (N + k - 1) + 12
  hrmq_b2 : (lcRmq c k N base s).microTblBase +
    (lcRmq c k N base s).S * ((lcRmq c k N base s).b * (lcRmq c k N base s).b) ≤
    base + 17 * (N + k) + 30 * (N + k - 1) + 12
  hrmq_b3 : (lcRmq c k N base s).stBase +
    (lcRmq c k N base s).K * (lcRmq c k N base s).M ≤
    base + 17 * (N + k) + 30 * (N + k - 1) + 12
  hrmq_b4 : (lcRmq c k N base s).logBase + (lcRmq c k N base s).M + 1 ≤
    base + 17 * (N + k) + 30 * (N + k - 1) + 12
  hrmq_b5 : (lcRmq c k N base s).powBase + (lcRmq c k N base s).K ≤
    base + 17 * (N + k) + 30 * (N + k - 1) + 12
  hrmq_lo1 : (lcRmq c k N base s).blkSigBase ≤ (lcRmq c k N base s).microTblBase
  hrmq_lo2 : (lcRmq c k N base s).blkSigBase ≤ (lcRmq c k N base s).stBase
  hrmq_lo3 : (lcRmq c k N base s).blkSigBase ≤ (lcRmq c k N base s).logBase
  hrmq_lo4 : (lcRmq c k N base s).blkSigBase ≤ (lcRmq c k N base s).powBase
  hrmq_v : RMQValid (lcRmq c k N base s) (lcS5 c k N base s).mem
  hs5_pres : ∀ addr,
    (addr < base + 17 * (N + k) ∨ base + 17 * (N + k) + 30 * (N + k - 1) + 12 ≤ addr) →
    (lcS5 c k N base s).mem addr = (lcS4 c k N base s).mem addr
  hcost1 : memoryCost (lpcfBuildPart1 ((c, k, N), base)) s ≤ (17 * c + 560) * (N + k) + 450

private theorem buildLpcfStages1 {c k N base : ℕ} {xs : List (List ℕ)} {s : Memory.State}
    (hk2 : 2 ≤ k) (hN : 1 ≤ N) (hxs_k : xs.length = k)
    (hxs_N : (xs.map List.length).sum = N) (hbase : 5 + k + N ≤ base)
    (hlen : ∀ j (hj : j < xs.length), s.mem (5 + j) = xs[j].length)
    (hflat : ∀ t (ht : t < N), s.mem (5 + k + t) =
      xs.flatten[t]'(by rw [length_flatten_eq, hxs_N]; exact ht))
    (hbd : ∀ t < N, s.mem (5 + k + t) < (N + 1) ^ (c + 1)) :
    LpcfStages1Spec c k N base xs s := by
  set M := N + k; set m := M - 1; set subWs := base + 48 * M + 12
  have hdc3_ws : dc3WsSize M (M + 1) = 15 * M + (M + 1) + 4 := rfl
  have hM3 : 3 ≤ M := by omega
  let ca : CompressArgs := ⟨c + 1, N, 5 + k, base, subWs⟩
  have hcv : CompressValid ca s.mem :=
    ⟨Or.inl (by dsimp [ca]; omega), Or.inl (by dsimp [ca, subWs, M]; omega),
      Or.inl (by dsimp [ca, subWs, M]; omega), hbd⟩
  have h1 := compressAlphabetProg_spec hcv
  dsimp only [ca] at h1
  have hs1_eq : (Memory.spec 0).clientState s (compressAlphabetProg ca) = lcS1 c k N base s := rfl
  rw [hs1_eq] at h1
  set xs' := lcXs' c k N base xs s
  have hflat'_len : (memList (lcS1 c k N base s).mem base N).length = N := memList_length _ _ _
  have hxs'_len : xs'.length = k := by
    rw [show xs' = unflattenWith (xs.map List.length)
      (memList (lcS1 c k N base s).mem base N) from rfl, length_unflattenWith, List.length_map,
      hxs_k]
  have hxs'_map : xs'.map List.length = xs.map List.length :=
    map_length_unflattenWith (by rw [hxs_N, hflat'_len])
  have hxs'_sum : (xs'.map List.length).sum = N := by rw [hxs'_map, hxs_N]
  have hxs'_flat : xs'.flatten = memList (lcS1 c k N base s).mem base N :=
    flatten_unflattenWith (by rw [hxs_N, hflat'_len])
  have hxs'_str_len : ∀ j (hj : j < xs.length), xs[j].length = (xs'[j]'(by omega)).length := by
    intro j hj
    have h := getElem_length_unflattenWith (lens := xs.map List.length)
      (flat := memList (lcS1 c k N base s).mem base N) (by rw [hxs_N, hflat'_len])
      (by simp only [List.length_map]; exact hj)
    rw [List.getElem_map] at h; exact h.symm
  have hxs'_bd : ∀ x' ∈ xs', ∀ a ∈ x', 1 ≤ a ∧ a ≤ N := by
    intro x' hx' a ha
    have ham : a ∈ xs'.flatten := List.mem_flatten.mpr ⟨x', hx', ha⟩
    rw [hxs'_flat, List.mem_iff_getElem] at ham
    obtain ⟨t, ht, rfl⟩ := ham
    rw [memList_length] at ht; rw [memList_getElem]; exact h1.1 t ht
  have hxs'_lpcf : ∀ k', 2 ≤ k' → k' ≤ k → lpcf xs k' = lpcf xs' k' := by
    intro k' hk' hkle
    refine lpcf_eq_of_char_equiv (by omega) (by omega) hxs'_str_len
      fun s₁ hs₁ j₁ hj₁ s₂ hs₂ j₂ hj₂ => ?_
    have hfo1 : flatOffset xs s₁ + j₁ < N := by
      rw [← hxs_N, ← flatOffset_length]
      have h := flatOffset_mono (xs := xs) (s₁ := s₁ + 1) (s₂ := xs.length) (by omega)
      rw [flatOffset_succ hs₁] at h; omega
    have hfo2 : flatOffset xs s₂ + j₂ < N := by
      rw [← hxs_N, ← flatOffset_length]
      have h := flatOffset_mono (xs := xs) (s₁ := s₂ + 1) (s₂ := xs.length) (by omega)
      rw [flatOffset_succ hs₂] at h; omega
    have hfo_eq : ∀ u, u ≤ xs.length → flatOffset xs' u = flatOffset xs u := by
      intro u; induction u with
      | zero => intro _; rw [flatOffset_zero, flatOffset_zero]
      | succ u ih =>
        intro hu; rw [flatOffset_succ (by omega), flatOffset_succ (by omega), ih (by omega),
          ← hxs'_str_len u (by omega)]
    have hg1 : xs[s₁][j₁] = s.mem (5 + k + (flatOffset xs s₁ + j₁)) := by
      rw [hflat _ hfo1, getElem_flatten_flatOffset hs₁ hj₁]
    have hg2 : xs[s₂][j₂] = s.mem (5 + k + (flatOffset xs s₂ + j₂)) := by
      rw [hflat _ hfo2, getElem_flatten_flatOffset hs₂ hj₂]
    have hg1' : (xs'[s₁]'(by omega))[j₁]'(by rw [← hxs'_str_len s₁ hs₁]; exact hj₁) =
        (lcS1 c k N base s).mem (base + (flatOffset xs s₁ + j₁)) := by
      have hget := getElem_flatten_flatOffset (xs := xs') (s := s₁) (j := j₁) (by omega)
        (by rw [← hxs'_str_len s₁ hs₁]; exact hj₁)
      have hidx_eq : flatOffset xs' s₁ + j₁ = flatOffset xs s₁ + j₁ := by
        rw [hfo_eq s₁ (le_of_lt hs₁)]
      rw [← hget]
      have hopt := congrArg (·[flatOffset xs s₁ + j₁]?) hxs'_flat
      rw [List.getElem?_eq_getElem (by rw [length_flatten_eq, hxs'_sum]; exact hfo1),
        List.getElem?_eq_getElem (by rw [memList_length]; exact hfo1), memList_getElem] at hopt
      exact (by congr 1 : xs'.flatten[flatOffset xs' s₁ + j₁]'(by
        rw [length_flatten_eq, hxs'_sum, hidx_eq]; exact hfo1) =
        xs'.flatten[flatOffset xs s₁ + j₁]'(by
          rw [length_flatten_eq, hxs'_sum]; exact hfo1)).trans (Option.some.inj hopt)
    have hg2' : (xs'[s₂]'(by omega))[j₂]'(by rw [← hxs'_str_len s₂ hs₂]; exact hj₂) =
        (lcS1 c k N base s).mem (base + (flatOffset xs s₂ + j₂)) := by
      have hget := getElem_flatten_flatOffset (xs := xs') (s := s₂) (j := j₂) (by omega)
        (by rw [← hxs'_str_len s₂ hs₂]; exact hj₂)
      have hidx_eq : flatOffset xs' s₂ + j₂ = flatOffset xs s₂ + j₂ := by
        rw [hfo_eq s₂ (le_of_lt hs₂)]
      rw [← hget]
      have hopt := congrArg (·[flatOffset xs s₂ + j₂]?) hxs'_flat
      rw [List.getElem?_eq_getElem (by rw [length_flatten_eq, hxs'_sum]; exact hfo2),
        List.getElem?_eq_getElem (by rw [memList_length]; exact hfo2), memList_getElem] at hopt
      exact (by congr 1 : xs'.flatten[flatOffset xs' s₂ + j₂]'(by
        rw [length_flatten_eq, hxs'_sum, hidx_eq]; exact hfo2) =
        xs'.flatten[flatOffset xs s₂ + j₂]'(by
          rw [length_flatten_eq, hxs'_sum]; exact hfo2)).trans (Option.some.inj hopt)
    rw [hg1, hg2, hg1', hg2']; exact (h1.2.2.1 _ hfo1 _ hfo2).symm
  have hs1_len : ∀ j (hj : j < xs'.length), (lcS1 c k N base s).mem (5 + j) = xs'[j].length := by
    intro j hj
    rw [h1.2.2.2.1 _ (by omega) (by dsimp [subWs, M]; omega), hlen j (by omega)]
    exact hxs'_str_len j (by omega)
  have hs1_comp : ∀ t (ht : t < N), (lcS1 c k N base s).mem (base + t) =
      xs'.flatten[t]'(by rw [length_flatten_eq, hxs'_sum]; exact ht) := by
    intro t ht
    have hopt := congrArg (·[t]?) hxs'_flat
    rw [List.getElem?_eq_getElem (by rw [length_flatten_eq, hxs'_sum]; exact ht),
      List.getElem?_eq_getElem (by rw [memList_length]; exact ht), memList_getElem] at hopt
    exact (Option.some.inj hopt).symm
  let bc : BuildConcatArgs := ⟨5, base, base + M, base + 2 * M, k, N⟩
  have hbc_d : BuildConcatDisj bc := by
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
      dsimp only [bc, M] <;> omega
  have h2 := buildConcatProg_spec (a := bc) (xs' := xs') (s := lcS1 c k N base s) hbc_d
    hxs'_len hxs'_sum hs1_len hs1_comp
  dsimp only [bc] at h2
  have hs2_eq : (Memory.spec 0).clientState (lcS1 c k N base s) (buildConcatProg bc) =
      lcS2 c k N base s := rfl
  rw [hs2_eq] at h2
  set T := concatSent N xs'
  have hTlen : T.length = M := by rw [length_concatSent, hxs'_sum, hxs'_len]
  let d3 : DC3Args := ⟨base + M, M, M + 1, base + 3 * M, subWs⟩
  have hdc3_v : DC3Valid d3 (lcS2 c k N base s).mem := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, Or.inl (by dsimp only [d3, M]; omega),
      Or.inl (by dsimp only [d3, subWs, M]; omega), Or.inl (by dsimp only [d3, subWs, M]; omega)⟩
    · dsimp only [d3] at hi ⊢; rw [(h2.1 i hi).1]
      exact (getElem_concatSent_bounds hxs'_bd (by rw [hxs'_sum, hxs'_len]; exact hi)).1
    · dsimp only [d3] at hi ⊢; rw [(h2.1 i hi).1]
      have hb := (getElem_concatSent_bounds hxs'_bd (by rw [hxs'_sum, hxs'_len]; exact hi)).2
      omega
  have h3 := dc3Prog_spec (a := d3) (s := lcS2 c k N base s) hdc3_v
  dsimp only [d3] at h3
  have hs3_eq : (Memory.spec 0).clientState (lcS2 c k N base s) (dc3Prog d3) =
      lcS3 c k N base s := rfl
  rw [hs3_eq] at h3
  have hmemT : memList (lcS2 c k N base s).mem (base + M) M = T := by
    refine List.ext_getElem (by rw [memList_length, hTlen]) fun i h1' h2' => ?_
    rw [memList_length] at h1'; rw [memList_getElem]; exact (h2.1 i h1').1
  have hsa : IsSuffixArray T (lcSA c k N base s) := by rw [← hmemT]; exact h3.1
  have hs3_T : ∀ i (hi : i < M), (lcS3 c k N base s).mem (base + M + i) =
      T[i]'(by omega) := fun i hi => by
    rw [h3.2.1 _ (by omega) (by dsimp [subWs, M]; omega)]; exact (h2.1 i hi).1
  have hs3_sa : ∀ r (hr : r < M), (lcS3 c k N base s).mem (base + 3 * M + r) =
      (lcSA c k N base s)[r]'(by rw [hsa.length_eq, hTlen]; exact hr) := fun r hr => by
    unfold lcSA
    exact (memList_getElem (lcS3 c k N base s).mem (base + 3 * M) (n := M)
      (by rw [memList_length]; exact hr)).symm
  let ka : KasaiArgs := ⟨M, base + M, base + 3 * M, base + 4 * M, base + 5 * M⟩
  have hk_d : KasaiDisj ka := by
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
      dsimp only [ka, M] <;> omega
  have h4 := kasaiProg_spec (a := ka) (s := lcS3 c k N base s) hk_d hTlen hsa hs3_T hs3_sa
  dsimp only [ka] at h4
  have hs4_eq : (Memory.spec 0).clientState (lcS3 c k N base s) (kasaiProg ka) =
      lcS4 c k N base s := rfl
  rw [hs4_eq] at h4
  have h5 := rmqBuildProg_spec (arrBase := base + 5 * M + 1) (n := m) (rmqBase := base + 17 * M)
    (s := lcS4 c k N base s) (by omega) (Or.inl (by omega))
  dsimp only at h5
  have hrmq_eq : (Memory.spec 0).clientResult (lcS4 c k N base s)
      (rmqBuildProg (base + 5 * M + 1, m, base + 17 * M)) = lcRmq c k N base s := rfl
  have hs5_eq : (Memory.spec 0).clientState (lcS4 c k N base s)
      (rmqBuildProg (base + 5 * M + 1, m, base + 17 * M)) = lcS5 c k N base s := rfl
  rw [hrmq_eq, hs5_eq] at h5
  have hrmq_lo := rmqBuildProg_lo_bases (base + 5 * M + 1) m (base + 17 * M) (lcS4 c k N base s)
  dsimp only at hrmq_lo; rw [hrmq_eq] at hrmq_lo
  have hfr1 : (lcS1 c k N base s).frontier = s.frontier := h1.2.2.2.2
  have hfr2 : (lcS2 c k N base s).frontier = s.frontier := h2.2.2.1.trans hfr1
  have hfr3 : (lcS3 c k N base s).frontier = s.frontier := h3.2.2.1.trans hfr2
  have hfr4 : (lcS4 c k N base s).frontier = s.frontier := h4.2.2.2.1.trans hfr3
  have hfr5 : (lcS5 c k N base s).frontier = s.frontier :=
    h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfr4
  have hcost1 : memoryCost (lpcfBuildPart1 ((c, k, N), base)) s ≤ (17 * c + 560) * M + 450 := by
    unfold lpcfBuildPart1; dsimp only
    rw [memoryCost_bind', hs1_eq, memoryCost_bind', hs2_eq, memoryCost_bind', hs3_eq,
      memoryCost_bind', hs4_eq]
    have hc1 := memoryCost_compressAlphabetProg_le ca s
    have hc2 := h2.2.2.2; have hc3 := h3.2.2.2; have hc4 := h4.2.2.2.2
    have hc5 := h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    dsimp only [ca, bc, d3, ka, m, subWs, M] at hc1 hc2 hc3 hc4 hc5 ⊢
    have hmul : (17 * (c + 1) + 6) * (N + 1) ≤ (17 * c + 23) * (N + k) := by
      rw [show 17 * (c + 1) + 6 = 17 * c + 23 by omega]
      exact Nat.mul_le_mul_left _ (by omega)
    have hmul2 : (17 * c + 560) * (N + k) = (17 * c + 23) * (N + k) + 537 * (N + k) := by ring
    clear h1 h2 h3 h4 h5 hcv hbc_d hdc3_v hk_d hrmq_lo hxs'_lpcf
    omega
  exact ⟨hfr1, hfr2, hfr3, hfr4, hfr5, hcv, hbc_d, hxs'_len, hxs'_sum, hxs'_bd, hxs'_lpcf,
    hs1_len, hdc3_v, hk_d, hsa, fun p hp => (h2.1 p hp).2, hs3_T, hs3_sa, h3.2.1, h4.1, h4.2.1,
    h4.2.2.1, h5.1, h5.2.1, h5.2.2.2.2.2.2.1,
    h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.1,
    h5.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.1,
    hrmq_lo.1, hrmq_lo.2.1, hrmq_lo.2.2.1, hrmq_lo.2.2.2,
    h5.2.2.2.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcost1⟩

private theorem buildLpcfStages {c k' k N base : ℕ} {xs : List (List ℕ)} {s : Memory.State}
    (hk' : 2 ≤ k') (hkle : k' ≤ k) (hN : 1 ≤ N) (hxs_k : xs.length = k)
    (hxs_N : (xs.map List.length).sum = N) (hbase : 5 + k + N ≤ base)
    (hlen : ∀ j (hj : j < xs.length), s.mem (5 + j) = xs[j].length)
    (hflat : ∀ t (ht : t < N), s.mem (5 + k + t) =
      xs.flatten[t]'(by rw [length_flatten_eq, hxs_N]; exact ht))
    (hbd : ∀ t < N, s.mem (5 + k + t) < (N + 1) ^ (c + 1)) :
    LpcfStagesSpec c k' k N base xs s := by
  have st1 := buildLpcfStages1 (by omega) hN hxs_k hxs_N hbase hlen hflat hbd
  set M := N + k; set m := M - 1; set subWs := base + 48 * M + 12
  have hdc3_ws : dc3WsSize M (M + 1) = 15 * M + (M + 1) + 4 := rfl
  have hcc_ws : colorCountWsSize m k = 4 * m + k := rfl
  have hrn_ws : runsWsSize M (M + 1) = 87 * M + (M + 1) + 28 := rfl
  have hM3 : 3 ≤ M := by omega
  set xs' := lcXs' c k N base xs s; set T := concatSent N xs'
  have hTlen : T.length = M := by rw [length_concatSent, st1.hxs'_sum, st1.hxs'_len]
  let lt : LCPTreeArgs := ⟨base + 5 * M + 1, m, base + 6 * M, base + 7 * M, base + 8 * M, subWs⟩
  have hlt_v : LCPTreeValid lt := by
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
      Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
      dsimp only [lt, m, subWs, M] <;> omega
  have h6 := lcpTreeProg_spec (a := lt) (s := lcS5 c k N base s) hlt_v
  dsimp only [lt] at h6
  have hs6_eq : (Memory.spec 0).clientState (lcS5 c k N base s) (lcpTreeProg lt) =
      lcS6 c k N base s := rfl
  rw [hs6_eq] at h6
  have hs6_sa_eq : ∀ ℓ < M, (lcS6 c k N base s).mem (base + 3 * M + ℓ) =
      (lcS3 c k N base s).mem (base + 3 * M + ℓ) := fun ℓ hℓ => by
    rw [h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by dsimp [subWs]; omega),
      st1.hs5_pres _ (by omega), st1.hs4_pres _ (by omega) (by omega)]
  have hs6_sa_lt : ∀ ℓ < M, (lcS6 c k N base s).mem (base + 3 * M + ℓ) < M := fun ℓ hℓ => by
    rw [hs6_sa_eq ℓ hℓ, st1.hs3_sa ℓ hℓ]
    have h := st1.hsa.getElem_lt (r := ℓ) (by rw [st1.hsa.length_eq, hTlen]; exact hℓ)
    exact lt_of_lt_of_eq h hTlen
  have hs6_pc_eq : ∀ p < M, (lcS6 c k N base s).mem (base + 2 * M + p) = posColor xs' p :=
    fun p hp => by
      rw [h6.2.2.2.2.2.2.2.1 _ (by omega) (by omega) (by omega) (by dsimp [subWs]; omega),
        st1.hs5_pres _ (by omega), st1.hs4_pres _ (by omega) (by omega),
        st1.hs3_pres _ (by omega) (by omega)]
      exact st1.hs2_pc p hp
  have h7 := buildLeafColProg_spec (saB := base + 3 * M) (posColB := base + 2 * M)
    (leafColB := base + 9 * M) (M := M) (s := lcS6 c k N base s)
    (Or.inl (by omega)) (Or.inl (by omega)) hs6_sa_lt
  dsimp only at h7
  have hs7_eq : (Memory.spec 0).clientState (lcS6 c k N base s)
      (buildLeafColProg (base + 3 * M, base + 2 * M, base + 9 * M, M)) = lcS7 c k N base s := rfl
  rw [hs7_eq] at h7
  let cc : ColorCountArgs :=
    ⟨lcRmq c k N base s, base + 5 * M + 1, base + 6 * M, base + 7 * M, base + 8 * M,
      base + 9 * M, m, k, k', base + 10 * M, subWs⟩
  have hs7_eq_s5 : ∀ addr, addr < base + 6 * M ∨
      (base + 17 * M ≤ addr ∧ addr < base + 47 * M + 12) →
      (lcS7 c k N base s).mem addr = (lcS5 c k N base s).mem addr := fun addr ha => by
    rw [h7.2.1 addr (by rcases ha with h | h <;> omega),
      h6.2.2.2.2.2.2.2.1 addr (by rcases ha with h | h <;> omega)
        (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)
        (by dsimp [subWs]; rcases ha with h | h <;> omega)]
  have hrmq_v7 : RMQValid (lcRmq c k N base s) (lcS7 c k N base s).mem :=
    rmqValid_of_mem_eq st1.hrmq_v
      (fun j hj => hs7_eq_s5 _ (Or.inl (by rw [st1.hrmq_arr]; rw [st1.hrmq_n] at hj; omega)))
      (fun j hj => hs7_eq_s5 _ (Or.inr ⟨by rw [st1.hrmq_bs]; omega,
        by have := st1.hrmq_b1; omega⟩))
      (fun j hj => hs7_eq_s5 _ (Or.inr ⟨by have := st1.hrmq_lo1; rw [st1.hrmq_bs] at this; omega,
        by have := st1.hrmq_b2; omega⟩))
      (fun j hj => hs7_eq_s5 _ (Or.inr
        ⟨by have := st1.hrmq_lo2; rw [st1.hrmq_bs] at this; omega,
         by have := st1.hrmq_b3; omega⟩))
      (fun j hj => hs7_eq_s5 _ (Or.inr
        ⟨by have := st1.hrmq_lo3; rw [st1.hrmq_bs] at this; omega,
         by have := st1.hrmq_b4; omega⟩))
      (fun j hj => hs7_eq_s5 _ (Or.inr
        ⟨by have := st1.hrmq_lo4; rw [st1.hrmq_bs] at this; omega,
         by have := st1.hrmq_b5; omega⟩))
  have hs7_w : ∀ j < m, (lcS7 c k N base s).mem (base + 5 * M + 1 + j) =
      (lcS5 c k N base s).mem (base + 5 * M + 1 + j) := fun j hj => hs7_eq_s5 _ (Or.inl (by omega))
  have hs7_l : ∀ u < m, (lcS7 c k N base s).mem (base + 6 * M + u) =
      (lcS6 c k N base s).mem (base + 6 * M + u) := fun u hu => h7.2.1 _ (by omega)
  have hs7_r : ∀ u < m, (lcS7 c k N base s).mem (base + 7 * M + u) =
      (lcS6 c k N base s).mem (base + 7 * M + u) := fun u hu => h7.2.1 _ (by omega)
  have hs7_p : ∀ p < m, (lcS7 c k N base s).mem (base + 8 * M + p) =
      (lcS6 c k N base s).mem (base + 8 * M + p) := fun p hp => h7.2.1 _ (by omega)
  have hcc_v : ColorCountValid cc (lcS7 c k N base s).mem := by
    have hbs := st1.hrmq_bs
    refine ⟨by dsimp only [cc, m]; omega, by dsimp only [cc]; omega, hrmq_v7, st1.hrmq_arr,
      st1.hrmq_n,
      by dsimp only [cc]; have := st1.hrmq_b1; rw [hbs] at this ⊢; omega,
      by dsimp only [cc]; have := st1.hrmq_b2; rw [hbs]; omega,
      by dsimp only [cc]; have := st1.hrmq_b3; rw [hbs]; omega,
      by dsimp only [cc]; have := st1.hrmq_b4; rw [hbs]; omega,
      by dsimp only [cc]; have := st1.hrmq_b5; rw [hbs]; omega,
      st1.hrmq_lo1, st1.hrmq_lo2, st1.hrmq_lo3, st1.hrmq_lo4,
      fun ℓ hℓ => by
        dsimp only [cc, m] at hℓ ⊢
        rw [h7.1 ℓ (by omega), hs6_pc_eq _ (hs6_sa_lt ℓ (by omega))]
        have hlt := posColor_lt (xs := xs') (pos := (lcS6 c k N base s).mem (base + 3 * M + ℓ))
          (by rw [st1.hxs'_sum, st1.hxs'_len]; exact hs6_sa_lt ℓ (by omega))
        rw [st1.hxs'_len] at hlt; exact hlt,
      fun p hp => by dsimp only [cc]; rw [hs7_p p hp]; exact h6.2.2.1 p hp,
      fun p₁ hp₁ p₂ hp₂ heq => by
        dsimp only [cc] at heq; rw [hs7_p p₁ hp₁, hs7_p p₂ hp₂] at heq
        exact h6.2.2.2.1 p₁ hp₁ p₂ hp₂ heq,
      fun u hu => by
        obtain ⟨p, hp, hpu⟩ := h6.2.2.2.2.1 u hu
        exact ⟨p, hp, by dsimp only [cc]; rw [hs7_p p hp]; exact hpu⟩,
      fun u hu => by
        dsimp only [cc]; rw [hs7_l u hu]
        have hL := h6.2.2.2.2.2.1 u hu
        refine ⟨hL.1, fun hlm => ?_, fun hlt' => ?_⟩
        · rw [lcpTreeL_congr hu hs7_w]; exact hL.2.1 hlm
        · obtain ⟨⟨p', hp', hpp', hall⟩, hLeq, hReq⟩ := hL.2.2 hlt'
          refine ⟨⟨p', hp', by rw [hs7_p p' hp']; exact hpp',
            fun p hp hpu => hall p hp (by rw [← hs7_p p hp]; exact hpu)⟩,
            by rw [lcpTreeL_congr hu hs7_w, lcpTreeL_congr hlt' hs7_w]; exact hLeq,
            by rw [lcpTreeR_congr hlt' hs7_w]; exact hReq⟩,
      fun p hp => by
        dsimp only [cc] at hp ⊢; rw [hs7_p p hp]
        have hu_lt := h6.2.2.1 p hp; rw [hs7_r _ hu_lt]
        have hR := h6.2.2.2.2.2.2.1 p hp
        refine ⟨hR.1, fun hrm => ?_, fun hlt' => ?_⟩
        · rw [lcpTreeR_congr hu_lt hs7_w]; exact hR.2.1 hrm
        · obtain ⟨⟨q, hqp, hqeq⟩, hLeq, hReq⟩ := hR.2.2 hlt'
          refine ⟨⟨q, hqp, by rw [hs7_p q (by omega)]; exact hqeq⟩,
            by rw [lcpTreeL_congr hlt' hs7_w]; exact hLeq,
            by rw [lcpTreeR_congr hu_lt hs7_w, lcpTreeR_congr hlt' hs7_w]; exact hReq⟩,
      Or.inl (by dsimp only [cc, m, subWs]; omega),
      fun addr ha => by
        dsimp only [cc, m] at ha ⊢; rw [hbs]
        rcases ha with h | h <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  have h8 := colorCountProg_spec (a := cc) (s := lcS7 c k N base s) hcc_v
  dsimp only [cc] at h8
  have hs8_eq : (Memory.spec 0).clientState (lcS7 c k N base s) (colorCountProg cc) =
      lcS8 c k' k N base s := rfl
  rw [hs8_eq] at h8
  let rn : RunsArgs :=
    ⟨base + M, M, M + 1, base + 11 * M, base + 13 * M, base + 15 * M, subWs⟩
  have hs8_T : ∀ i (hi : i < M), (lcS8 c k' k N base s).mem (base + M + i) =
      T[i]'(by omega) := fun i hi => by
    have hlt_mul : ∀ t, 2 ≤ t → base + M + i < base + t * M := fun t ht => by
      have : M + i < 2 * M := by omega
      have : 2 * M ≤ t * M := Nat.mul_le_mul_right M ht; omega
    rw [h8.2.1 _ (Or.inl (hlt_mul 10 (by omega)))
        (Or.inl (Nat.lt_add_right 12 (hlt_mul 48 (by omega)))),
      hs7_eq_s5 _ (Or.inl (hlt_mul 6 (by omega))),
      st1.hs5_pres _ (Or.inl (hlt_mul 17 (by omega))),
      st1.hs4_pres _ (Or.inl (hlt_mul 4 (by omega))) (Or.inl (hlt_mul 5 (by omega))),
      st1.hs3_T i hi]
  have hrn_v : RunsValid rn (lcS8 c k' k N base s).mem := by
    refine ⟨by dsimp only [rn, M]; omega,
      fun i hi => by
        dsimp only [rn] at hi ⊢; rw [hs8_T i hi]
        exact (getElem_concatSent_bounds st1.hxs'_bd
          (by rw [st1.hxs'_sum, st1.hxs'_len]; exact hi)).1,
      fun i hi => by
        dsimp only [rn] at hi ⊢; rw [hs8_T i hi]
        have hb := (getElem_concatSent_bounds st1.hxs'_bd
          (by rw [st1.hxs'_sum, st1.hxs'_len]; exact hi)).2
        exact Nat.lt_succ_of_le (le_trans hb (by rw [st1.hxs'_len])),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact Or.inl (by dsimp only [rn, subWs, M]; omega)
  have h9 := runsProg_spec (a := rn) (s := lcS8 c k' k N base s) hrn_v
  dsimp only [rn] at h9
  have hcnt_eq : (Memory.spec 0).clientResult (lcS8 c k' k N base s) (runsProg rn) =
      lcCnt c k' k N base s := rfl
  have hs9_eq : (Memory.spec 0).clientState (lcS8 c k' k N base s) (runsProg rn) =
      lcS9 c k' k N base s := rfl
  rw [hcnt_eq, hs9_eq] at h9
  have hmemT8 : memList (lcS8 c k' k N base s).mem (base + M) M = T := by
    refine List.ext_getElem (by rw [memList_length, hTlen]) fun i h1' h2' => ?_
    rw [memList_length] at h1'; rw [memList_getElem]; exact hs8_T i h1'
  rw [hmemT8] at h9
  have hs9_rk : ∀ r (hr : r < (lcSA c k N base s).length),
      (lcS9 c k' k N base s).mem (base + 4 * M + (lcSA c k N base s)[r]) = r := by
    intro r hr
    have hrM : r < M := by rw [st1.hsa.length_eq, hTlen] at hr; exact hr
    have hlt : (lcSA c k N base s)[r] < M := by
      have h := st1.hsa.getElem_lt hr
      rw [length_concatSent, st1.hxs'_sum, st1.hxs'_len] at h; exact h
    rw [h9.2.2.2.1 _ (by omega) (by omega) (by omega) (by dsimp [subWs]; omega),
      h8.2.1 _ (by omega) (by dsimp [subWs]; omega),
      hs7_eq_s5 _ (Or.inl (by omega)), st1.hs5_pres _ (by omega)]
    exact st1.hs4_rk r hrM
  have hs9_lg : ∀ ℓ (hℓ : ℓ < M),
      (lcS9 c k' k N base s).mem (base + 10 * M + ℓ) =
        maxGoodAncestorWeight
          (fun u => (lcpArray T (lcSA c k N base s))[u + 1]?.getD 0)
          (fun r => posColor xs' ((lcSA c k N base s)[r]?.getD 0))
          (M - 1) k' ℓ := by
    intro ℓ hℓ
    rw [h9.2.2.2.1 _ (by omega) (by omega) (by omega) (by dsimp [subWs]; omega),
      h8.1 ℓ (by omega)]
    apply maxGoodAncestorWeight_congr
    · intro j hj
      rw [hs7_w j hj, st1.hs5_pres _ (by omega),
        show base + 5 * M + 1 + j = base + 5 * M + (j + 1) by omega,
        st1.hs4_lcp (j + 1) (by omega)]
      rw [List.getElem?_eq_getElem (by rw [length_lcpArray, st1.hsa.length_eq, hTlen]; omega)]
      simp only [Option.getD_some]; rfl
    · intro j hj
      rw [h7.1 j (by omega), hs6_pc_eq _ (hs6_sa_lt j (by omega)), hs6_sa_eq j (by omega),
        st1.hs3_sa j (by omega)]
      rw [List.getElem?_eq_getElem (by rw [st1.hsa.length_eq, hTlen]; omega)]
      simp only [Option.getD_some]
  have hfr6 : (lcS6 c k N base s).frontier = s.frontier := h6.2.2.2.2.2.2.2.2.1.trans st1.hfr5
  have hfr7 : (lcS7 c k N base s).frontier = s.frontier := h7.2.2.1.trans hfr6
  have hfr8 : (lcS8 c k' k N base s).frontier = s.frontier := h8.2.2.1.trans hfr7
  have hfr9 : (lcS9 c k' k N base s).frontier = s.frontier := h9.2.2.2.2.1.trans hfr8
  have hcost : memoryCost (lpcfBuildAll (((c, k'), (k, N)), base)) s ≤
      (17 * c + 2400) * M + 900 := by
    unfold lpcfBuildAll; dsimp only
    rw [memoryCost_bind', (lpcfBuildPart1_res_state c k N base s).1,
      (lpcfBuildPart1_res_state c k N base s).2]
    unfold lpcfBuildPart2; dsimp only
    rw [memoryCost_bind', hs6_eq, memoryCost_bind', hs7_eq, memoryCost_bind', hs8_eq]
    have hc15 := st1.hcost1; have hc6 := h6.2.2.2.2.2.2.2.2.2; have hc7 := h7.2.2.2
    have hc8 := h8.2.2.2; have hc9 := h9.2.2.2.2.2
    dsimp only [lt, cc, rn, m, subWs, M] at hc15 hc6 hc7 hc8 hc9 ⊢
    have hmul2 : (17 * c + 2400) * (N + k) = (17 * c + 560) * (N + k) + 1840 * (N + k) := by ring
    omega
  exact ⟨st1.hfr1, st1.hfr2, st1.hfr3, st1.hfr4, st1.hfr5, hfr6, hfr7, hfr8, hfr9, st1.hcv,
    st1.hbc_d, st1.hxs'_len, st1.hxs'_sum, st1.hxs'_bd, st1.hxs'_lpcf k' hk' hkle, st1.hs1_len,
    st1.hdc3_v, st1.hk_d, st1.hsa, st1.hs3_T, st1.hs3_sa, hlt_v, hs6_sa_lt, hcc_v, st1.hrmq_bs,
    hrn_v, h9.1, h9.2.1, h9.2.2.1, hs9_rk, hs9_lg, hcost⟩

private theorem lpcfBuildPart1_realizes :
    Realizes .exact lpcfBuildPart1 (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := RMQMeta))
      (fun w p s =>
        let c := p.1.1; let k := p.1.2.1; let N := p.1.2.2; let base := p.2; let M := N + k
        2 ≤ k ∧ 1 ≤ N ∧ 5 + k + N ≤ base ∧
        (∃ (xs : List (List ℕ)), ∃ (_ : xs.length = k) (hsum : (xs.map List.length).sum = N),
          (∀ j (hj : j < xs.length), s.mem (5 + j) = xs[j].length) ∧
          (∀ t (ht : t < N), s.mem (5 + k + t) =
            xs.flatten[t]'(by rw [length_flatten_eq, hsum]; exact ht))) ∧
        (∀ t < N, s.mem (5 + k + t) < (N + 1) ^ (c + 1)) ∧
        Fits w (base + (145 * M + 60)) ∧ Fits w (c + 2))
      (fun p _ => 12 * (p.1.2.2 + p.1.2.1) + p.1.1 + 2) := by
  unfold lpcfBuildPart1
  realize [compressAlphabetProg_realizes, buildConcatProg_realizes, dc3Prog_realizes,
    kasaiProg_realizes, rmqBuildProg_realizes]
  all_goals
    obtain ⟨hk2, hN, hbase, ⟨xs, hxs_k, hxs_N, hlen, hflat⟩, hbd, hfit, hfc⟩ := h
    let c := d.1.1; let k := d.1.2.1; let N := d.1.2.2; let base := d.2; let M := N + k
    have hdc3_ws : dc3WsSize (d.1.2.2 + d.1.2.1) (d.1.2.2 + d.1.2.1 + 1) =
        15 * (d.1.2.2 + d.1.2.1) + (d.1.2.2 + d.1.2.1 + 1) + 4 := rfl
    have hfit_sub : ∀ v, v ≤ base + (145 * M + 60) → Fits w v := fun v hv => hfit.of_le hv
    try first
      | exact hfit_sub _ (by omega)
      | exact hfc.of_le (by omega)
      | exact Or.inl (by omega)
      | omega
  all_goals
    have st := buildLpcfStages (k' := 2) (by omega) hk2 hN hxs_k hxs_N hbase hlen hflat hbd
    first
      | exact st.hcv
      | exact ⟨lcXs' c k N base xs s, st.hbc_d, st.hxs'_len, st.hxs'_sum,
          st.hs1_len, hfit_sub _ (by omega), hfit_sub _ (by omega), hfit_sub _ (by omega),
          hfit_sub _ (by omega), hfit_sub _ (by omega)⟩
      | exact st.hdc3_v
      | exact st.hk_d
      | exact ⟨concatSent N (lcXs' c k N base xs s), lcSA c k N base s,
          by rw [length_concatSent, st.hxs'_sum, st.hxs'_len], st.hsa, st.hs3_T, st.hs3_sa⟩

private theorem lpcfBuildPart2_realizes :
    Realizes .exact lpcfBuildPart2 (WordEncoding.encode (α := (RMQMeta × (ℕ × ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let rmq := p.1.1; let k' := p.1.2.1; let k := p.1.2.2.1; let N := p.1.2.2.2
        let base := p.2; let M := N + k; let m := M - 1; let subWs := base + 48 * M + 12
        let lt : LCPTreeArgs :=
          ⟨base + 5 * M + 1, m, base + 6 * M, base + 7 * M, base + 8 * M, subWs⟩
        let s6 := (Memory.spec 0).clientState s (lcpTreeProg lt)
        let s7 := (Memory.spec 0).clientState s6
          (buildLeafColProg (base + 3 * M, base + 2 * M, base + 9 * M, M))
        let cc : ColorCountArgs := ⟨rmq, base + 5 * M + 1, base + 6 * M, base + 7 * M,
          base + 8 * M, base + 9 * M, m, k, k', base + 10 * M, subWs⟩
        let s8 := (Memory.spec 0).clientState s7 (colorCountProg cc)
        let rn : RunsArgs :=
          ⟨base + M, M, M + 1, base + 11 * M, base + 13 * M, base + 15 * M, subWs⟩
        2 ≤ k' ∧ k' ≤ k ∧ 1 ≤ N ∧
        LCPTreeValid lt ∧
        (∀ ℓ < M, s6.mem (base + 3 * M + ℓ) < M) ∧
        ColorCountValid cc s7.mem ∧
        RunsValid rn s8.mem ∧
        rmq.blkSigBase = base + 17 * M ∧
        Fits w (base + (145 * M + 60)))
      (fun p _ => 38 * (p.1.2.2.2 + p.1.2.2.1)) := by
  unfold lpcfBuildPart2
  realize [lcpTreeProg_realizes, buildLeafColProg_realizes, colorCountProg_realizes,
    runsProg_realizes]
  all_goals
    obtain ⟨hk', hkle, hN, hlt, hsa_lt, hcc, hrn, hrmq_bs, hfit⟩ := h
    let k' := d.1.2.1; let k := d.1.2.2.1; let N := d.1.2.2.2
    let base := d.2; let M := N + k
    have hcc_ws : colorCountWsSize (d.1.2.2.2 + d.1.2.2.1 - 1) d.1.2.2.1 =
        4 * (d.1.2.2.2 + d.1.2.2.1 - 1) + d.1.2.2.1 := rfl
    have hrn_ws : runsWsSize (d.1.2.2.2 + d.1.2.2.1) (d.1.2.2.2 + d.1.2.2.1 + 1) =
        87 * (d.1.2.2.2 + d.1.2.2.1) + (d.1.2.2.2 + d.1.2.2.1 + 1) + 28 := rfl
    have hfit_sub : ∀ v, v ≤ base + (145 * M + 60) → Fits w v := fun v hv => hfit.of_le hv
    first
      | exact hlt
      | exact hsa_lt
      | exact hcc
      | exact hrn
      | exact hfit_sub _ (by omega)
      | exact Or.inl (by omega)
      | omega

private theorem lpcfBuildAll_realizes :
    Realizes .exact lpcfBuildAll (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p s =>
        let c := p.1.1.1; let k' := p.1.1.2; let k := p.1.2.1; let N := p.1.2.2
        let base := p.2; let M := N + k
        2 ≤ k' ∧ k' ≤ k ∧ 1 ≤ N ∧ 5 + k + N ≤ base ∧
        (∃ (xs : List (List ℕ)), ∃ (_ : xs.length = k) (hsum : (xs.map List.length).sum = N),
          (∀ j (hj : j < xs.length), s.mem (5 + j) = xs[j].length) ∧
          (∀ t (ht : t < N), s.mem (5 + k + t) =
            xs.flatten[t]'(by rw [length_flatten_eq, hsum]; exact ht))) ∧
        (∀ t < N, s.mem (5 + k + t) < (N + 1) ^ (c + 1)) ∧
        Fits w (base + (145 * M + 60)) ∧ Fits w (c + 2))
      (fun p _ => 50 * (p.1.2.2 + p.1.2.1) + p.1.1.1 + 2) := by
  unfold lpcfBuildAll
  realize [lpcfBuildPart1_realizes, lpcfBuildPart2_realizes]
  all_goals
    obtain ⟨hk', hkle, hN, hbase, ⟨xs, hxs_k, hxs_N, hlen, hflat⟩, hbd, hfit, hfc⟩ := h
    let c := d.1.1.1; let k' := d.1.1.2; let k := d.1.2.1; let N := d.1.2.2; let base := d.2
    try first
      | exact ⟨xs, hxs_k, hxs_N, hlen, hflat⟩
      | exact hbd
      | exact hfit
      | exact hfc
      | omega
  all_goals
    have st := buildLpcfStages hk' hkle hN hxs_k hxs_N hbase hlen hflat hbd
    try rw [(lpcfBuildPart1_res_state c k N base s).1]
    try rw [(lpcfBuildPart1_res_state c k N base s).2]
    first
      | exact st.hlt_v
      | exact st.hs6_sa_lt
      | exact st.hcc_v
      | exact st.hrn_v
      | exact st.hrmq_bs

private theorem validHistory_lpcfBuildAll {w c k' k N base : ℕ} {xs : List (List ℕ)}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hk' : 2 ≤ k') (hkle : k' ≤ k) (hN : 1 ≤ N) (hxs_k : xs.length = k)
    (hxs_N : (xs.map List.length).sum = N) (hbase : 5 + k + N ≤ base)
    (hfr : base + (145 * (N + k) + 60) ≤ s.frontier)
    (hlen : ∀ j (hj : j < xs.length), s.mem (5 + j) = xs[j].length)
    (hflat : ∀ t (ht : t < N), s.mem (5 + k + t) =
      xs.flatten[t]'(by rw [length_flatten_eq, hxs_N]; exact ht))
    (hbd : ∀ t < N, s.mem (5 + k + t) < (N + 1) ^ (c + 1)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lpcfBuildAll (((c, k'), (k, N)), base))) := by
  have hdc3_ws : dc3WsSize (N + k) (N + k + 1) = 15 * (N + k) + (N + k + 1) + 4 := rfl
  have hcc_ws : colorCountWsSize (N + k - 1) k = 4 * (N + k - 1) + k := rfl
  have hrn_ws : runsWsSize (N + k) (N + k + 1) = 87 * (N + k) + (N + k + 1) + 28 := rfl
  have st := buildLpcfStages hk' hkle hN hxs_k hxs_N hbase hlen hflat hbd
  have hf_all : Fits w (base + (145 * (N + k) + 60)) := hwf.frontier_fits.of_le (by omega)
  have hv_p1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lpcfBuildPart1 ((c, k, N), base))) := by
    unfold lpcfBuildPart1; dsimp only
    have hv1 := validHistory_compressAlphabetProg hwf st.hcv (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
    refine validHistory_bind_step hv1 ?_
    have hwf1 : Memory.WellFormed w (lcS1 c k N base s) := wellFormed_clientState hwf hv1
    have hv2 := validHistory_buildConcatProg (xs' := lcXs' c k N base xs s) hwf1 st.hbc_d
      st.hxs'_len st.hxs'_sum st.hs1_len (by dsimp only; rw [st.hfr1]; omega)
      (by dsimp only; rw [st.hfr1]; omega) (by dsimp only; rw [st.hfr1]; omega)
      (by dsimp only; rw [st.hfr1]; omega) (hf_all.of_le (by dsimp only; omega))
    refine validHistory_bind_step hv2 ?_
    have hwf2 : Memory.WellFormed w (lcS2 c k N base s) := wellFormed_clientState hwf1 hv2
    have hv3 := validHistory_dc3Prog hwf2 st.hdc3_v (by dsimp only; rw [st.hfr2]; omega)
      (by dsimp only; rw [st.hfr2]; omega) (by dsimp only; rw [st.hfr2]; omega)
    refine validHistory_bind_step hv3 ?_
    have hwf3 : Memory.WellFormed w (lcS3 c k N base s) := wellFormed_clientState hwf2 hv3
    have hv4 := validHistory_kasaiProg hwf3 st.hk_d
      (by rw [length_concatSent, st.hxs'_sum, st.hxs'_len]) st.hsa st.hs3_sa
      (by dsimp only; rw [st.hfr3]; omega) (by dsimp only; rw [st.hfr3]; omega)
      (by dsimp only; rw [st.hfr3]; omega) (by dsimp only; rw [st.hfr3]; omega)
    refine validHistory_bind_step hv4 ?_
    have hwf4 : Memory.WellFormed w (lcS4 c k N base s) := wellFormed_clientState hwf3 hv4
    change (Memory.spec w).ValidHistory (lcS4 c k N base s) _
    exact validHistory_rmqBuildProg hwf4 (by omega) (Or.inl (by omega))
      (by rw [st.hfr4]; omega) (by rw [st.hfr4]; omega)
  unfold lpcfBuildAll; dsimp only
  refine validHistory_bind_step hv_p1 ?_
  rw [(lpcfBuildPart1_res_state c k N base s).1, (lpcfBuildPart1_res_state c k N base s).2]
  have hwf5 : Memory.WellFormed w (lcS5 c k N base s) :=
    (lpcfBuildPart1_res_state c k N base s).2 ▸ wellFormed_clientState hwf hv_p1
  unfold lpcfBuildPart2; dsimp only
  have hv6 := validHistory_lcpTreeProg hwf5 st.hlt_v (by dsimp only; rw [st.hfr5]; omega)
    (by dsimp only; rw [st.hfr5]; omega) (by dsimp only; rw [st.hfr5]; omega)
    (by dsimp only; rw [st.hfr5]; omega) (by dsimp only; rw [st.hfr5]; omega)
  refine validHistory_bind_step hv6 ?_
  have hwf6 : Memory.WellFormed w (lcS6 c k N base s) := wellFormed_clientState hwf5 hv6
  have hv7 := validHistory_buildLeafColProg (saB := base + 3 * (N + k))
    (posColB := base + 2 * (N + k)) (leafColB := base + 9 * (N + k)) (M := N + k)
    hwf6 (Or.inl (by omega)) st.hs6_sa_lt
    (by rw [st.hfr6]; omega) (by rw [st.hfr6]; omega) (by rw [st.hfr6]; omega)
  refine validHistory_bind_step hv7 ?_
  have hwf7 : Memory.WellFormed w (lcS7 c k N base s) := wellFormed_clientState hwf6 hv7
  have hv8 := validHistory_colorCountProg hwf7 st.hcc_v (by dsimp only; rw [st.hfr7]; omega)
    (by dsimp only; rw [st.hfr7]; omega) (by dsimp only; rw [st.hfr7]; omega)
    (by dsimp only; rw [st.hfr7]; omega) (by dsimp only; rw [st.hfr7]; omega)
    (by dsimp only; rw [st.hfr7]; omega)
    (by dsimp only; rw [st.hfr7]; omega)
    (by dsimp only; rw [st.hfr7, st.hrmq_bs]; omega) (hf_all.of_le (by dsimp only; omega))
  refine validHistory_bind_step hv8 ?_
  have hwf8 : Memory.WellFormed w (lcS8 c k' k N base s) := wellFormed_clientState hwf7 hv8
  change (Memory.spec w).ValidHistory (lcS8 c k' k N base s) _
  exact validHistory_runsProg hwf8 st.hrn_v (by dsimp only; rw [st.hfr8]; omega)
    (by dsimp only; rw [st.hfr8]; omega) (by dsimp only; rw [st.hfr8]; omega)
    (by dsimp only; rw [st.hfr8]; omega)
    (by dsimp only; rw [st.hfr8]; omega) (hf_all.of_le (by dsimp only; omega))

/-! ## Top-Level Specification, Realization, and Theorem 2 (`main.tex:259-322`) -/

/-- Full functional specification and linear memory-cost bound of `lpcfProg` on
`Memory.State.init (lpcfInput c k' xs)`. -/
theorem lpcfProg_spec {c k' : ℕ} {xs : List (List ℕ)}
    (hk' : 1 < k') (hkle : k' ≤ xs.length)
    (hbd : ∀ x ∈ xs, ∀ a ∈ x, 1 ≤ a ∧ a ≤ (xs.map List.length).sum ^ c) :
    let s0 := Memory.State.init (lpcfInput c k' xs)
    let N := (xs.map List.length).sum
    let prog := lpcfProg ((c, k'), (xs.length, N))
    (Memory.spec 0).clientResult s0 prog = lpcf xs k' ∧
    memoryCost prog s0 ≤ (17 * c + 2420) * (N + xs.length + 1) + 900 := by
  intro s0 N prog
  unfold prog lpcfProg; dsimp only
  have hnk' : ¬ k' < 2 := by omega
  have hnk : ¬ xs.length < k' := by omega
  rw [ite_eq_right hnk', ite_eq_right hnk]
  by_cases hN0 : N = 0
  · rw [ite_eq_left hN0, clientResult_pure, memoryCost_pure]
    exact ⟨(lpcf_eq_zero_of_sum_eq_zero hk' hN0).symm, by omega⟩
  · rw [ite_eq_right hN0]
    set k := xs.length
    set M := N + k
    set base := s0.frontier
    have hfr0 : base = 5 + k + N := by
      simp only [base, s0, Memory.State.init, lpcfInput, List.length_append, List.length_cons,
        List.length_nil, List.length_map, length_flatten_eq]; omega
    set sA : Memory.State := ⟨s0.mem, base + (145 * M + 60)⟩
    have hbdA : ∀ t < N, sA.mem (5 + k + t) < (N + 1) ^ (c + 1) := fun t ht => by
      change s0.mem (5 + k + t) < _
      rw [lpcf_state_mem_flat ht]
      have hmem := List.getElem_mem (l := xs.flatten) (n := t) (by rw [length_flatten_eq]; exact ht)
      obtain ⟨x, hx, ha⟩ := List.mem_flatten.mp hmem
      exact lt_of_le_of_lt (hbd x hx _ ha).2 (pow_lt_succ_pow_succ' (by omega))
    have st := buildLpcfStages (c := c) (k' := k') (k := k) (N := N) (base := base) (xs := xs)
      (s := sA) (by omega) hkle (by omega) rfl rfl (by omega)
      (fun j hj => lpcf_state_mem_len hj) (fun t ht => lpcf_state_mem_flat ht) hbdA
    have ⟨hres_b, hst_b⟩ := lpcfBuildAll_res_state c k' k N base sA
    let scArgs : ScoreRunsArgs :=
      ⟨base + 11 * M, base + 13 * M, base + 15 * M, base + 4 * M, base + 10 * M,
        lcCnt c k' k N base sA⟩
    have hsc := scoreRunsProg_spec scArgs (lcS9 c k' k N base sA)
    dsimp only [scArgs] at hsc
    set xs' := lcXs' c k N base xs sA
    set T := concatSent N xs'
    set saT := lcSA c k N base sA
    have hTlen : T.length = M := by rw [length_concatSent, st.hxs'_sum, st.hxs'_len]
    have hsal : saT.length = M := by rw [st.hsa.length_eq, hTlen]
    have hlg_of_run : ∀ s (hs : s < xs'.length) (l : ℕ) (hl : l < xs'[s].length),
        (lcS9 c k' k N base sA).mem
          (base + 10 * M + (lcS9 c k' k N base sA).mem (base + 4 * M + (sentOffset xs' s + l))) =
          nearestGoodDepth xs' k' s l := by
      intro s hs l hl
      have hpos_lt : sentOffset xs' s + l < T.length := by
        rw [length_concatSent, ← sentOffset_length]
        have h1 := sentOffset_mono (xs := xs') (s₁ := s + 1) (s₂ := xs'.length) (by omega)
        rw [sentOffset_succ hs] at h1; omega
      obtain ⟨ℓ, hℓ, hsa_ℓ⟩ := st.hsa.exists_getElem_eq hpos_lt
      have hℓM : ℓ < M := by rw [← hsal]; exact hℓ
      have hrk_eq : (lcS9 c k' k N base sA).mem (base + 4 * M + (sentOffset xs' s + l)) = ℓ := by
        rw [← hsa_ℓ]; exact st.hs9_rk ℓ hℓ
      rw [hrk_eq, st.hs9_lg ℓ hℓM]
      have hmg := maxGoodAncestorWeight_eq_nearestGoodDepth st.hxs'_bd hk'
        (by rw [st.hxs'_len]; exact hkle) st.hsa hs hl hℓ hsa_ℓ
      dsimp only at hmg
      rwa [length_concatSent, st.hxs'_sum, st.hxs'_len] at hmg
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty,
      clientResult_bind, hres_b, hst_b,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
      memoryCost_bind', hres_b, hst_b]
    refine ⟨?_, ?_⟩
    · set res := (Memory.spec 0).clientResult (lcS9 c k' k N base sA) (scoreRunsProg scArgs)
      rw [st.hxs'_lpcf]
      apply le_antisymm
      · by_cases hres0 : res = 0
        · rw [hres0]; exact Nat.zero_le _
        · obtain ⟨idx, hidx, hsc_eq⟩ := hsc.2.1 (Nat.pos_of_ne_zero hres0)
          have hrunT := st.hs9_runs idx hidx
          obtain ⟨s, hs, r0, hrun_loc, hrl, hrr, hrp⟩ :=
            (isRun_concatSent_iff st.hxs'_bd _).mp hrunT
          dsimp only at hrl hrr hrp
          have hl_lt : r0.l < xs'[s].length := by
            have h1 := hrun_loc.l_le_r
            have h2 : r0.r < xs'[s].length := hrun_loc.r_lt_length
            omega
          have hlg := hlg_of_run s hs r0.l hl_lt
          rw [hrl, hrr, hrp, hlg] at hsc_eq
          have hbound_d := nearestGoodDepth_spec (k' := k') (by rw [st.hxs'_len]; exact hkle) hs
            (le_of_lt hl_lt)
          set d := nearestGoodDepth xs' k' s r0.l
          have hpos_sc : 0 < runScoreVal (sentOffset xs' s + r0.l)
              (sentOffset xs' s + r0.r) r0.p d := by rw [hsc_eq]; exact Nat.pos_of_ne_zero hres0
          rcases runScoreVal_pos_cases hpos_sc with ⟨hle', heq'⟩ | ⟨hlt', h2p, heq'⟩
          · have hle : r0.r - r0.l + 1 ≤ d := by omega
            have hsc_val : r0.r - r0.l + 1 = res := by rw [← hsc_eq, heq']; omega
            have hgood_run : IsGoodNode xs' k' (xs'[s].extract r0.l (r0.r + 1)) := by
              have hlr : r0.l ≤ r0.r := hrun_loc.l_le_r
              obtain ⟨S, hScard, hS⟩ := hbound_d.2
              refine ⟨S, hScard, fun i hiS => ?_⟩
              have hpref : xs'[s].extract r0.l (r0.r + 1) <:+: xs'[s].extract r0.l (r0.l + d) := by
                have hsub : (xs'[s].extract r0.l (r0.l + d)).extract 0 (r0.r - r0.l + 1) =
                    xs'[s].extract r0.l (r0.r + 1) := by
                  rw [List.extract_extract xs'[s] (by omega), Nat.add_zero]; congr 1; omega
                rw [← hsub]; exact List.extract_isInfix _ _ _
              exact hpref.trans (hS i hiS)
            have hlen_run : (xs'[s].extract r0.l (r0.r + 1)).length = res := by
              rw [hrun_loc.length_factor, hsc_val]
            rw [← hlen_run]
            exact length_le_lpcf (by omega) hrun_loc.isPeriodic hgood_run
          · have hlt_d : d < r0.r - r0.l + 1 := by omega
            have hsc_val : d = res := by rw [← hsc_eq, heq']
            have hper_d : IsPeriodic (xs'[s].extract r0.l (r0.l + d)) := by
              refine ⟨r0.p, ?_, ?_⟩
              · have hsub : xs'[s].extract r0.l (r0.l + d) =
                    (xs'[s].extract r0.l (r0.r + 1)).extract 0 d := by
                  rw [List.extract_extract xs'[s] (by omega), Nat.add_zero]
                rw [hsub]
                exact hrun_loc.isPeriod.extract (by rw [hrun_loc.length_factor]; omega)
              · rw [length_extract_of_le xs'[s] hbound_d.1]; omega
            have hlen_d : (xs'[s].extract r0.l (r0.l + d)).length = res := by
              rw [length_extract_of_le xs'[s] hbound_d.1]; omega
            rw [← hlen_d]
            exact length_le_lpcf (by omega) hper_d hbound_d.2
      · by_cases hl0 : lpcf xs' k' = 0
        · rw [hl0]; exact Nat.zero_le _
        · obtain ⟨w, hwlen, hper, hgood⟩ := exists_lpcf_of_pos (Nat.pos_of_ne_zero hl0)
          obtain ⟨s, hs, run_loc, hrun_loc, hp_eq, hwb_run, hex_w⟩ :=
            exists_run_starting_with_lpcf (by omega : 1 ≤ k') hper hgood hwlen
          have h2p_w : 2 * run_loc.p ≤ w.length := by
            rw [hp_eq]; exact isPeriodic_iff_two_mul_minPeriod_le.mp hper
          have hrunT : IsRun T ⟨sentOffset xs' s + run_loc.l, sentOffset xs' s + run_loc.r,
              run_loc.p⟩ :=
            (isRun_concatSent_iff st.hxs'_bd _).mpr ⟨s, hs, run_loc, hrun_loc, rfl, rfl, rfl⟩
          obtain ⟨idx, hidx, eL, eR, eP⟩ := st.hs9_cov _ hrunT
          have hl_lt : run_loc.l < xs'[s].length := by
            have := hrun_loc.l_le_r; have := hrun_loc.r_lt_length; omega
          have hle_res : runScoreVal ((lcS9 c k' k N base sA).mem (base + 11 * M + idx))
              ((lcS9 c k' k N base sA).mem (base + 13 * M + idx))
              ((lcS9 c k' k N base sA).mem (base + 15 * M + idx))
              ((lcS9 c k' k N base sA).mem
                (base + 10 * M + (lcS9 c k' k N base sA).mem
                  (base + 4 * M + (lcS9 c k' k N base sA).mem (base + 11 * M + idx)))) ≤ res :=
            hsc.1 idx hidx
          rw [eL, eR, eP, hlg_of_run s hs run_loc.l hl_lt] at hle_res
          have hd_ge : w.length ≤ nearestGoodDepth xs' k' s run_loc.l := by
            have hwb : run_loc.l + w.length ≤ xs'[s].length := by
              have := hrun_loc.r_lt_length; omega
            exact le_nearestGoodDepth hs hwb (hex_w.symm ▸ hgood)
          have hlen_le_w : w.length ≤ run_loc.r - run_loc.l + 1 := by omega
          have hw_le_sc : w.length ≤ runScoreVal (sentOffset xs' s + run_loc.l)
              (sentOffset xs' s + run_loc.r) run_loc.p (nearestGoodDepth xs' k' s run_loc.l) :=
            le_runScoreVal_of_bounds h2p_w hd_ge (by omega)
          rw [← hwlen]
          exact le_trans hw_le_sc hle_res
    · have hc1 := st.hcost
      have hc2 := hsc.2.2.2
      have hcnt := st.hcnt_le
      have hsum : (17 * c + 2420) * (N + k + 1) = (17 * c + 2400) * (N + k) +
          (17 * c + 2420) + 20 * (N + k) := by ring
      dsimp only [M, sA, base] at hc1 hc2 hcnt ⊢
      omega

/-- Exact Word-RAM realization of `lpcfProg` with linear local control work. -/
theorem lpcfProg_realizes :
    Realizes .exact lpcfProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let c := d.1.1; let k' := d.1.2; let k := d.2.1; let N := d.2.2
        let M := N + k
        Fits w 2 ∧
        (2 ≤ k' → k' ≤ k → 1 ≤ N →
          5 + k + N ≤ s.frontier ∧
          (∃ (xs : List (List ℕ)), ∃ (_ : xs.length = k) (hsum : (xs.map List.length).sum = N),
            (∀ j (hj : j < xs.length), s.mem (5 + j) = xs[j].length) ∧
            (∀ t (ht : t < N), s.mem (5 + k + t) =
              xs.flatten[t]'(by rw [length_flatten_eq, hsum]; exact ht))) ∧
          (∀ t < N, s.mem (5 + k + t) < (N + 1) ^ (c + 1)) ∧
          Fits w (s.frontier + (145 * M + 60)) ∧ Fits w (c + 2)))
      (fun d _ => 50 * (d.2.2 + d.2.1) + d.1.1 + 10) := by
  unfold lpcfProg
  realize [lpcfBuildAll_realizes, scoreRunsProg_realizes]
  all_goals try first | exact h.1 | (split_ifs <;> omega) | omega
  all_goals
    obtain ⟨hfr, ⟨xs, hxs_k, hxs_N, hlen, hflat⟩, hbd, hfit, hfc⟩ :=
      h.2 (by omega) (by omega) (by omega)
    let c := d.1.1; let k' := d.1.2; let k := d.2.1; let N := d.2.2
    let M := N + k; let base := s.frontier
    let sA : Memory.State := ⟨s.mem, base + (145 * M + 60)⟩
    try first
      | exact ⟨xs, hxs_k, hxs_N, hlen, hflat⟩
      | exact hbd
      | exact hfit.of_le (by omega)
      | exact hfc
      | omega
  all_goals
    have st := buildLpcfStages (c := c) (k' := k') (k := k) (N := N) (base := base) (xs := xs)
      (s := sA) (by omega) (by omega) (by omega) hxs_k hxs_N hfr hlen hflat hbd
    have ⟨hres_b, hst_b⟩ := lpcfBuildAll_res_state c k' k N base sA
    rw [hres_b]
    try rw [hst_b]
    have hcnt := st.hcnt_le
    first
      | exact hfit.of_le (by dsimp only [M, base, sA] at hcnt ⊢; omega)
      | (intro idx hidx
         have hrun := st.hs9_runs idx hidx
         have hlr : (lcS9 c k' k N base sA).mem (base + 11 * M + idx) ≤
             (lcS9 c k' k N base sA).mem (base + 13 * M + idx) := hrun.l_le_r
         have hr_lt : (lcS9 c k' k N base sA).mem (base + 13 * M + idx) < M := by
           have h1 := hrun.r_lt_length
           dsimp only at h1
           rw [length_concatSent, st.hxs'_sum, st.hxs'_len] at h1; exact h1
         have hp_le : 2 * (lcS9 c k' k N base sA).mem (base + 15 * M + idx) ≤ M := by
           have h2 := hrun.two_mul_p_le
           dsimp only [M] at hlr hr_lt h2 ⊢
           omega
         have hl_lt : (lcS9 c k' k N base sA).mem (base + 11 * M + idx) <
             (concatSent N (lcXs' c k N base xs sA)).length := by
           rw [length_concatSent, st.hxs'_sum, st.hxs'_len]; omega
         obtain ⟨ℓ, hℓ, hsa_ℓ⟩ := st.hsa.exists_getElem_eq hl_lt
         have hrk_eq : (lcS9 c k' k N base sA).mem
             (base + 4 * M + (lcS9 c k' k N base sA).mem (base + 11 * M + idx)) = ℓ := by
           rw [← hsa_ℓ]; exact st.hs9_rk ℓ hℓ
         have hℓ_lt : ℓ < M := by
           rw [st.hsa.length_eq, length_concatSent, st.hxs'_sum, st.hxs'_len] at hℓ; exact hℓ
         dsimp only [c, k', k, N, M, base, sA] at hlr hr_lt hp_le hrk_eq hℓ_lt ⊢
         exact ⟨hlr, hfit.of_le (by omega), hfit.of_le (by rw [hrk_eq]; omega),
           hfit.of_le (by omega), hfit.of_le (by omega)⟩)

/-- Admissibility of `lpcfProg` on `Memory.State.init (lpcfInput c k' xs)`. -/
theorem validHistory_lpcfProg {w c k' : ℕ} {xs : List (List ℕ)}
    (hbd : ∀ x ∈ xs, ∀ a ∈ x, 1 ≤ a ∧ a ≤ (xs.map List.length).sum ^ c)
    (hin : InputFits w (lpcfInput c k' xs))
    (hfit : Fits w (146 * ((xs.map List.length).sum + xs.length) + 65)) :
    let s0 := Memory.State.init (lpcfInput c k' xs)
    (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0
        (lpcfProg ((c, k'), (xs.length, (xs.map List.length).sum)))) := by
  intro s0
  set k := xs.length
  set N := (xs.map List.length).sum
  set M := N + k
  have hfr0 : s0.frontier = 5 + k + N := by
    simp only [s0, Memory.State.init, lpcfInput, List.length_append, List.length_cons,
      List.length_nil, List.length_map, length_flatten_eq]; omega
  have hwf0 : Memory.WellFormed w s0 :=
    Memory.wellFormed_init hin (hfit.of_le (by simp [lpcfInput]; omega))
  unfold lpcfProg; dsimp only
  refine validHistory_ite (fun _ => validHistory_pure _ _ _) fun hnk' =>
    validHistory_ite (fun _ => validHistory_pure _ _ _) fun hnk =>
    validHistory_ite (fun _ => validHistory_pure _ _ _) fun hN0 => ?_
  set base := s0.frontier
  have halloc : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (Memory.allocDirty (145 * M + 60))) := by
    simpa [StateTransitionSpec.clientHistory, Memory.spec, Memory.valid] using
      hfit.of_le (by omega)
  refine validHistory_bind_step halloc ?_
  rw [clientResult_allocDirty, clientState_allocDirty]
  set sA : Memory.State := ⟨s0.mem, base + (145 * M + 60)⟩
  have hwfA : Memory.WellFormed w sA :=
    ⟨hfit.of_le (by dsimp only [sA]; omega), hwf0.mem_fits⟩
  have hbdA : ∀ t < N, sA.mem (5 + k + t) < (N + 1) ^ (c + 1) := fun t ht => by
    change s0.mem (5 + k + t) < _
    rw [lpcf_state_mem_flat ht]
    have hmem := List.getElem_mem (l := xs.flatten) (n := t) (by rw [length_flatten_eq]; exact ht)
    obtain ⟨x, hx, ha⟩ := List.mem_flatten.mp hmem
    exact lt_of_le_of_lt (hbd x hx _ ha).2 (pow_lt_succ_pow_succ' (by omega))
  have st := buildLpcfStages (c := c) (k' := k') (k := k) (N := N) (base := base) (xs := xs)
    (s := sA) (by omega) (by omega) (by omega) rfl rfl (by omega)
    (fun j hj => lpcf_state_mem_len hj) (fun t ht => lpcf_state_mem_flat ht) hbdA
  have hv_all := validHistory_lpcfBuildAll (c := c) (k' := k') (k := k) (N := N) (base := base)
    (xs := xs) hwfA (by omega) (by omega) (by omega) rfl rfl
    (by omega) (by dsimp only [sA]; omega)
    (fun j hj => lpcf_state_mem_len hj) (fun t ht => lpcf_state_mem_flat ht) hbdA
  refine validHistory_bind_step hv_all ?_
  have ⟨hres_b, hst_b⟩ := lpcfBuildAll_res_state c k' k N base sA
  rw [hres_b, hst_b]
  have hcnt := st.hcnt_le
  have hfr9 : (lcS9 c k' k N base sA).frontier = base + (145 * M + 60) := st.hfr9
  refine validHistory_scoreRunsProg
    (a := ⟨base + 11 * M, base + 13 * M, base + 15 * M, base + 4 * M, base + 10 * M,
      lcCnt c k' k N base sA⟩)
    (by dsimp only; rw [hfr9]; omega)
    (by dsimp only; rw [hfr9]; omega) (by dsimp only; rw [hfr9]; omega) fun idx hidx => ?_
  dsimp only at hidx
  have hrun := st.hs9_runs idx hidx
  have hl_lt : (lcS9 c k' k N base sA).mem (base + 11 * M + idx) <
      (concatSent N (lcXs' c k N base xs sA)).length := by
    have h1 := hrun.l_le_r; have h2 := hrun.r_lt_length
    dsimp only [M] at h1 h2 ⊢
    omega
  have hl_ltM : (lcS9 c k' k N base sA).mem (base + 11 * M + idx) < M := by
    rwa [length_concatSent, st.hxs'_sum, st.hxs'_len] at hl_lt
  obtain ⟨ℓ, hℓ, hsa_ℓ⟩ := st.hsa.exists_getElem_eq hl_lt
  have hrk_eq : (lcS9 c k' k N base sA).mem
      (base + 4 * M + (lcS9 c k' k N base sA).mem (base + 11 * M + idx)) = ℓ := by
    rw [← hsa_ℓ]; exact st.hs9_rk ℓ hℓ
  have hℓ_lt : ℓ < M := by
    rw [st.hsa.length_eq, length_concatSent, st.hxs'_sum, st.hxs'_len] at hℓ; exact hℓ
  exact ⟨by dsimp only; rw [hfr9]; omega, by dsimp only; rw [hrk_eq, hfr9]; omega⟩

/-- **Theorem 2 (`main.tex:259-261, 288-322`)**: there is a single uniform, width-blind
standard-basis Word-RAM program (`Program .standard r`, `¬prog.ReadsWidth`) that, given any `k`
strings `xs` of total length `N` on polynomial alphabet `{1, …, N ^ c}` and `1 < k' ≤ k` encoded as
`lpcfInput c k' xs = [c, k', k, N] ++ xs.map List.length ++ xs.flatten`, halts with `lpcf xs k'` in
`O((c + 1) * (N + k + 1))` steps. -/
theorem theorem_lpcf :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (w c k' : ℕ) (xs : List (List ℕ)),
        1 < k' → k' ≤ xs.length →
        (∀ x ∈ xs, ∀ a ∈ x, 1 ≤ a ∧ a ≤ (xs.map List.length).sum ^ c) →
        InputFits w (lpcfInput c k' xs) →
        Fits w (146 * ((xs.map List.length).sum + xs.length) + 65) →
        Fits w (c + 2) →
        ∃ t, Executes w prog (State.init (lpcfInput c k' xs)) (lpcf xs k') t ∧
          t ≤ C * (c + 1) * ((xs.map List.length).sum + xs.length + 1) := by
  obtain ⟨r, C, pc, prog, hnw, _, _, hexec⟩ :=
    lpcfProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 3500 * (C + 1), prog, hnw, fun w c k' xs hk' hkle hbd hin hfit hfc => ?_⟩
  set N := (xs.map List.length).sum
  set k := xs.length
  set words := lpcfInput c k' xs
  have hlayout : ∀ j : Fin 4,
      words.getD j.val 0 = WordEncoding.encode ((c, k'), (k, N)) j := by
    intro j; fin_cases j <;> rfl
  have hlen : 4 ≤ words.length := by simp [words, lpcfInput]
  have hfw_len : Fits w (words.length + 1) :=
    hfit.of_le (by simp [words, lpcfInput]; omega)
  have hsafe :
      Fits w 2 ∧
      (2 ≤ k' → k' ≤ k → 1 ≤ N →
        5 + k + N ≤ (Memory.State.init words).frontier ∧
        (∃ (xs₀ : List (List ℕ)), ∃ (_ : xs₀.length = k) (hsum : (xs₀.map List.length).sum = N),
          (∀ j (hj : j < xs₀.length), (Memory.State.init words).mem (5 + j) = xs₀[j].length) ∧
          (∀ t (ht : t < N), (Memory.State.init words).mem (5 + k + t) =
            xs₀.flatten[t]'(by rw [length_flatten_eq, hsum]; exact ht))) ∧
        (∀ t < N, (Memory.State.init words).mem (5 + k + t) < (N + 1) ^ (c + 1)) ∧
        Fits w ((Memory.State.init words).frontier + (145 * (N + k) + 60)) ∧
        Fits w (c + 2)) := by
    refine ⟨hfit.of_le (by omega), fun _ _ hN => ?_⟩
    have hfr : (Memory.State.init words).frontier = 5 + k + N := by
      simp [Memory.State.init, words, lpcfInput]; omega
    refine ⟨by omega, ⟨xs, rfl, rfl, fun j hj => lpcf_state_mem_len hj,
      fun t ht => lpcf_state_mem_flat ht⟩, fun t ht => ?_, hfit.of_le (by omega), hfc⟩
    rw [lpcf_state_mem_flat ht]
    have hmem := List.getElem_mem (l := xs.flatten) (n := t) (by rw [length_flatten_eq]; exact ht)
    obtain ⟨x, hx, ha⟩ := List.mem_flatten.mp hmem
    exact lt_of_le_of_lt (hbd x hx _ ha).2 (pow_lt_succ_pow_succ' (by omega))
  have hv := validHistory_lpcfProg hbd hin hfit
  obtain ⟨y_fin, steps, hrun, hhalt, _, _, hsteps⟩ :=
    hexec w ((c, k'), (k, N)) words hlayout hlen hfw_len hin hsafe hv
  have ⟨hres, hmc⟩ := lpcfProg_spec hk' hkle hbd
  rw [clientResult_width, hres] at hhalt
  change step w prog ⟨pc, y_fin⟩ = .halt (lpcf xs k') at hhalt
  refine ⟨steps + 1, ⟨⟨pc, y_fin⟩, steps, hrun, hhalt, rfl⟩, ?_⟩
  dsimp only at hsteps
  rw [show words = lpcfInput c k' xs from rfl] at hsteps
  have hmc' : memoryCost (lpcfProg ((c, k'), (k, N))) (Memory.State.init (lpcfInput c k' xs)) ≤
      (17 * c + 2420) * (N + k + 1) + 900 := hmc
  have hlin : memoryCost (lpcfProg ((c, k'), (k, N))) (Memory.State.init (lpcfInput c k' xs)) +
      (50 * (N + k) + c + 10) + 1 ≤ 3499 * (c + 1) * (N + k + 1) := by nlinarith
  have hmul : C * (memoryCost (lpcfProg ((c, k'), (k, N)))
      (Memory.State.init (lpcfInput c k' xs)) + (50 * (N + k) + c + 10) + 1) ≤
      C * (3499 * (c + 1) * (N + k + 1)) := Nat.mul_le_mul_left C hlin
  have hpos : 1 ≤ (c + 1) * (N + k + 1) :=
    Nat.mul_pos (Nat.succ_pos c) (Nat.succ_pos _)
  have hbound : C * (3499 * (c + 1) * (N + k + 1)) + 1 ≤
      3500 * (C + 1) * (c + 1) * (N + k + 1) := by
    have hsplit : 3500 * (C + 1) * (c + 1) * (N + k + 1) =
        C * (3499 * (c + 1) * (N + k + 1)) + (C + 3500) * ((c + 1) * (N + k + 1)) := by ring
    have : 1 ≤ (C + 3500) * ((c + 1) * (N + k + 1)) := Nat.mul_pos (by omega) hpos
    omega
  omega

/-- Fixed-exponent `O(N)` specialization of Theorem 2 (`main.tex:259-261`): for any fixed alphabet
exponent `c` and nonempty strings `xs` (so `k ≤ N`), the algorithm returns `lpcf xs k'` in
`O(N + 1)` Word-RAM steps. -/
theorem theorem_lpcf_fixed_exp (c : ℕ) :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∀ (w k' : ℕ) (xs : List (List ℕ)),
        1 < k' → k' ≤ xs.length →
        (∀ x ∈ xs, x ≠ []) →
        (∀ x ∈ xs, ∀ a ∈ x, 1 ≤ a ∧ a ≤ (xs.map List.length).sum ^ c) →
        InputFits w (lpcfInput c k' xs) →
        Fits w (292 * (xs.map List.length).sum + 65) →
        Fits w (c + 2) →
        ∃ t, Executes w prog (State.init (lpcfInput c k' xs)) (lpcf xs k') t ∧
          t ≤ C * ((xs.map List.length).sum + 1) := by
  obtain ⟨r, C, prog, hnw, h⟩ := theorem_lpcf
  refine ⟨r, 2 * C * (c + 1), prog, hnw, fun w k' xs hk' hkle hne hbd hin hfit hfc => ?_⟩
  have hk_le_N : xs.length ≤ (xs.map List.length).sum := by
    have haux : ∀ l : List (List ℕ), (∀ x ∈ l, x ≠ []) → l.length ≤ (l.map List.length).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hne'
        have hx : 1 ≤ x.length := List.length_pos_of_ne_nil (hne' x (by simp))
        have hrest := ih (fun y hy => hne' y (List.mem_cons_of_mem x hy))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact haux xs hne
  obtain ⟨t, hex, ht⟩ := h w c k' xs hk' hkle hbd hin (hfit.of_le (by omega)) hfc
  refine ⟨t, hex, ?_⟩
  have h1 : (xs.map List.length).sum + xs.length + 1 ≤
      2 * ((xs.map List.length).sum + 1) := by omega
  have h2 : C * (c + 1) * ((xs.map List.length).sum + xs.length + 1) ≤
      C * (c + 1) * (2 * ((xs.map List.length).sum + 1)) := Nat.mul_le_mul_left _ h1
  have h3 : C * (c + 1) * (2 * ((xs.map List.length).sum + 1)) =
      2 * C * (c + 1) * ((xs.map List.length).sum + 1) := by ring
  omega

end Papers.arxiv_1810_02099
