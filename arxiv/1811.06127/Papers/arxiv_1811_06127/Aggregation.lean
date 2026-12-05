module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Snytsar, "Vectorized Character
   Counting for Faster Pattern Matching", arXiv:1811.06127, https://arxiv.org/abs/1811.06127,
   DOI: https://doi.org/10.5220/0007258201490154. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06127.FMIndex
public import Papers.arxiv_1811_06127.FMIndexDNA
public import Papers.arxiv_1811_06127.InexactMatch
public import Papers.arxiv_1811_06127.VectorizedOcc

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Four-Way SIMD Aggregation, Bucketed DNA FM-Index, and AVX-512 Single-Pass `Occ`

This module formalizes Section 3.3 (`main.tex:190-230`, Figure 3 `fig:aggregation`), the
128-character bucketed 2-bit DNA FM-index layout (`main.tex:128, 143`), the AVX-512 single-pass
8-counter computation for `InexRecur` (`main.tex:40, 128, 191`), and the vectorized `Ψ⁻¹`
computation from the Appendix (`main.tex:273, 298-356`) of Roman Snytsar, *Vectorized Character
Counting for Faster Pattern Matching* (`arXiv:1811.06127`).

## Main definitions

- `permACGT`, `permCATG`, `permGTAC`, `permTGCA`: the four Klein-four-group lane assignments
  from Section 3.3 and Figure 3 (`main.tex:191, 200-203`).
- `swapIntra128`, `swapCross128`, `vpaddq256`, `vpsubq256`: intra-lane shuffle, single
  cross-128-bit-lane shuffle, and 4×64-bit vector addition/subtraction.
- `aggregateFourOcc256`, `vectorizedFourPrefixOcc256`: 3-addition, 3-shuffle aggregation network
  matching Figure 3 (`fig:aggregation`, `main.tex:193-230`).
- `bwtDNA`, `bucketCheckpoint`, `bucketBlock`, `bucketedVectorizedFourOcc`: sentinel-omitted
  2-bit DNA BWT and 128-character bucketed storage (`main.tex:128`).
- `vectorizedEightOcc512`: AVX-512 single-pass 8-counter register (`BitVec 512`) for one step of
  `InexRecur` (`main.tex:40, 191`).
- `vectorizedPsiInv`: fused single-character vectorized `Ψ⁻¹` (`main.tex:273, 330-352`).

## Main results

- `aggregateFourOcc256_lane_eq`: all four 64-bit lanes of `aggregateFourOcc256 w` simultaneously
  equal `8160 - blockCount256 w X` for `X ∈ {A, C, G, T}`.
- `vectorizedFourPrefixOcc256_lane_eq`: combined masking, aggregation, and `correctionBaseVec`
  subtraction recovers all four block prefix counts simultaneously in one 256-bit register.
- `bucketedVectorizedFourOcc_eq`: full-string bucketed vectorized `Occ` agrees with `occPrefix`.
- `vectorizedEightOcc512_spec`, `vectorizedInexStep_eq_backwardStep`: single-pass AVX-512
  8-counter computation matches all four `backwardStep` calls of one `InexRecur` step.
- `vectorizedPsiInv_eq_psiInv`: vectorized `Ψ⁻¹` agrees with `psiInv` on all non-sentinel rows.
- `nonvacuity_vectorized_fmindex_witness`: concrete non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_1811_06127

/-! ### Section 3.3: Four-Way SIMD Aggregation (`fig:aggregation`, `main.tex:190-230`) -/

/-- Lane assignment `(A, C, G, T)` corresponding to node `Occ14` in Figure 3 (`main.tex:203`). -/
def permACGT : Fin 4 → DNA
  | ⟨0, _⟩ => DNA.A
  | ⟨1, _⟩ => DNA.C
  | ⟨2, _⟩ => DNA.G
  | ⟨3, _⟩ => DNA.T

/-- Lane assignment `(C, A, T, G)` corresponding to node `Occ13` in Figure 3 (`main.tex:202`). -/
def permCATG : Fin 4 → DNA
  | ⟨0, _⟩ => DNA.C
  | ⟨1, _⟩ => DNA.A
  | ⟨2, _⟩ => DNA.T
  | ⟨3, _⟩ => DNA.G

/-- Lane assignment `(G, T, A, C)` corresponding to node `Occ12` in Figure 3 (`main.tex:200`). -/
def permGTAC : Fin 4 → DNA
  | ⟨0, _⟩ => DNA.G
  | ⟨1, _⟩ => DNA.T
  | ⟨2, _⟩ => DNA.A
  | ⟨3, _⟩ => DNA.C

/-- Lane assignment `(T, G, C, A)` corresponding to node `Occ11` in Figure 3 (`main.tex:201`). -/
def permTGCA : Fin 4 → DNA
  | ⟨0, _⟩ => DNA.T
  | ⟨1, _⟩ => DNA.G
  | ⟨2, _⟩ => DNA.C
  | ⟨3, _⟩ => DNA.A

/-- Intra-128-bit-lane shuffle (`vpermilpd 0x5`): swaps 64-bit lanes `0 ↔ 1` and `2 ↔ 3` without
crossing the 128-bit lane boundary (`main.tex:191`). -/
def swapIntra128 (v : BitVec 256) : BitVec 256 :=
  ofLanes64 fun q ↦
    match q with
    | ⟨0, _⟩ => getLane64 v 1
    | ⟨1, _⟩ => getLane64 v 0
    | ⟨2, _⟩ => getLane64 v 3
    | ⟨3, _⟩ => getLane64 v 2

/-- Cross-128-bit-lane shuffle (`vpermq 0x4e`): swaps the lower 128-bit lane `(0, 1)` with the
upper 128-bit lane `(2, 3)` — the single cross-lane shuffle in Figure 3 (`main.tex:191`). -/
def swapCross128 (v : BitVec 256) : BitVec 256 :=
  ofLanes64 fun q ↦
    match q with
    | ⟨0, _⟩ => getLane64 v 2
    | ⟨1, _⟩ => getLane64 v 3
    | ⟨2, _⟩ => getLane64 v 0
    | ⟨3, _⟩ => getLane64 v 1

/-- 4 × 64-bit lane addition (`vpaddq` on 256-bit registers). -/
def vpaddq256 (x y : BitVec 256) : BitVec 256 :=
  ofLanes64 fun q ↦ getLane64 x q + getLane64 y q

/-- 4 × 64-bit lane subtraction (`vpsubq` on 256-bit registers). -/
def vpsubq256 (x y : BitVec 256) : BitVec 256 :=
  ofLanes64 fun q ↦ getLane64 x q - getLane64 y q

/-- Full 4-way SIMD aggregation network (`fig:aggregation`, `main.tex:191-230`): runs four
independent extraction passes (`ACGT`, `CATG`, `GTAC`, `TGCA`) and aggregates all four character
sums using three additions and three shuffles (two intra-128-bit `swapIntra128`, one
cross-128-bit `swapCross128`). -/
def aggregateFourOcc256 (w : BitVec 256) : BitVec 256 :=
  let occ14 := extractPartialSums256 w permACGT
  let occ13 := extractPartialSums256 w permCATG
  let occ12 := extractPartialSums256 w permGTAC
  let occ11 := extractPartialSums256 w permTGCA
  let occ22 := vpaddq256 occ14 (swapIntra128 occ13)
  let occ21 := vpaddq256 occ12 (swapIntra128 occ11)
  vpaddq256 occ22 (swapCross128 occ21)

/-- Main Aggregation Theorem (`main.tex:191`, `fig:aggregation`): for every 256-bit BWT block `w`
and every DNA symbol `X`, lane `X.toNat` of `aggregateFourOcc256 w` equals
`8160 - blockCount256 w X`. -/
theorem aggregateFourOcc256_lane_eq (w : BitVec 256) (X : DNA) :
    getLane64 (aggregateFourOcc256 w) ⟨X.toNat, X.toNat_lt_four⟩ =
      BitVec.ofNat 64 (8160 - blockCount256 w X) := by
  have hsum : blockCount256 w X =
      laneCount64 (getLane64 w 0) X + laneCount64 (getLane64 w 1) X +
      laneCount64 (getLane64 w 2) X + laneCount64 (getLane64 w 3) X := by
    rw [blockCount256_eq_sum_laneCount64, Fin.sum_univ_four]
  have h0 := laneCount64_le_32 (getLane64 w 0) X
  have h1 := laneCount64_le_32 (getLane64 w 1) X
  have h2 := laneCount64_le_32 (getLane64 w 2) X
  have h3 := laneCount64_le_32 (getLane64 w 3) X
  cases X <;>
    simp only [aggregateFourOcc256, vpaddq256, swapIntra128, swapCross128,
      DNA.toNat_A, DNA.toNat_C, DNA.toNat_G, DNA.toNat_T,
      getLane64_ofLanes64, extractPartialSums256_lane_eq, permACGT, permCATG, permGTAC, permTGCA,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ← BitVec.ofNat_add] <;>
    congr 1 <;>
    omega

/-- 256-bit vector holding `[8033 + k, 8160, 8160, 8160]` for simultaneous subtraction and extra-`A`
correction (`main.tex:143, 188`, Appendix line 344). -/
def correctionBaseVec (k : Fin 128) : BitVec 256 :=
  ofLanes64 fun q ↦ BitVec.ofNat 64 (correctionBase k (DNA.ofNatMod4 q.val))

/-- Single-pass 256-bit vectorized computation of all four prefix counts
`(Occ_block(A, k), Occ_block(C, k), Occ_block(G, k), Occ_block(T, k))` (`main.tex:143, 188-191`). -/
def vectorizedFourPrefixOcc256 (w : BitVec 256) (k : Fin 128) : BitVec 256 :=
  vpsubq256 (correctionBaseVec k) (aggregateFourOcc256 (maskPrefix256 w k))

private theorem bitVec64_ofNat_sub {a b : ℕ} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := lt_of_le_of_lt hle ha
  have hsub : a - b < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le _ _) ha
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hsub]
  have hwrap : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [hwrap, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]

/-- Simultaneous four-character prefix-`Occ` correctness theorem (`main.tex:143, 188-191`):
for every 256-bit BWT block `w`, prefix position `k : Fin 128`, and DNA symbol `X`, lane `X.toNat`
of `vectorizedFourPrefixOcc256 w k` equals `prefixCount256 w X k`. -/
theorem vectorizedFourPrefixOcc256_lane_eq (w : BitVec 256) (k : Fin 128) (X : DNA) :
    getLane64 (vectorizedFourPrefixOcc256 w k) ⟨X.toNat, X.toNat_lt_four⟩ =
      BitVec.ofNat 64 (prefixCount256 w X k) := by
  unfold vectorizedFourPrefixOcc256 vpsubq256 correctionBaseVec
  rw [getLane64_ofLanes64, getLane64_ofLanes64, aggregateFourOcc256_lane_eq]
  simp only [DNA.ofNatMod4_toNat, blockCount256_maskPrefix256]
  have ⟨hle, hsub⟩ := correctionBase_sub_masked k X (prefixCount256_le_128 w X k)
  have ha : correctionBase k X < 2 ^ 64 := lt_of_le_of_lt (correctionBase_le k X) (by decide)
  rw [bitVec64_ofNat_sub hle ha, hsub]

/-! ### Sentinel-Omitted DNA BWT and 128-Character Bucket Layout (`main.tex:128`, Appendix) -/

/-- Index map skipping the unique sentinel row `primary R` (`main.tex:128`, Appendix lines
298–306). -/
def omitSentinelIdx (R : List DNA) (i : Fin R.length) : Fin (R.length + 1) :=
  if h : i.val < (primary R).val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem omitSentinelIdx_ne_primary (R : List DNA) (i : Fin R.length) :
    omitSentinelIdx R i ≠ primary R := by
  unfold omitSentinelIdx
  split_ifs with h
  · intro heq; have := congrArg Fin.val heq; simp at this; omega
  · intro heq; have := congrArg Fin.val heq; simp at this; omega

/-- The 2-bit DNA sequence obtained by omitting the single sentinel `$` at `primary R` from
`bwt R` (`main.tex:128`, Appendix lines 298–306). -/
def bwtDNA (R : List DNA) (i : Fin R.length) : DNA :=
  match h : bwt R (omitSentinelIdx R i) with
  | WithBot.some d => d
  | ⊥ => absurd ((bwt_eq_bot_iff R _).1 h) (omitSentinelIdx_ne_primary R i)

theorem bwt_omitSentinelIdx (R : List DNA) (i : Fin R.length) :
    bwt R (omitSentinelIdx R i) = WithBot.some (bwtDNA R i) := by
  unfold bwtDNA
  split
  next d hd => exact hd
  next h => exact absurd ((bwt_eq_bot_iff R _).1 h) (omitSentinelIdx_ne_primary R i)

/-- Strict prefix count of `X` in the first `m'` characters of a DNA array `S : Fin m → DNA`. -/
def dnaOccPrefix {m : ℕ} (S : Fin m → DNA) (X : DNA) (m' : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun i ↦ i.val < m' ∧ S i = X)).card

/-- Adjusted index in `bwtDNA R` corresponding to strict prefix length `m'` in `bwt R`
(Appendix lines 298–306). -/
def adjustPrefixLen (R : List DNA) (m' : ℕ) : ℕ :=
  if m' ≤ (primary R).val then m' else m' - 1

/-- Sentinel-omission `Occ` preservation: counting `X` in `bwt R[0 .. m' - 1]` agrees identically
with counting `X` in `bwtDNA R[0 .. adjustPrefixLen R m' - 1]`. -/
theorem occPrefix_eq_dnaOccPrefix (R : List DNA) (X : DNA) (m' : ℕ) :
    occPrefix R X m' = dnaOccPrefix (bwtDNA R) X (adjustPrefixLen R m') := by
  rw [occPrefix_eq_card_filter]
  unfold dnaOccPrefix
  symm
  apply Finset.card_bij (fun i _ ↦ omitSentinelIdx R i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨?_, by rw [bwt_omitSentinelIdx, hi.2]⟩
    unfold omitSentinelIdx adjustPrefixLen at *
    split_ifs at hi ⊢ <;> dsimp only <;> omega
  · intro i₁ _ i₂ _ heq
    have hval := congrArg Fin.val heq
    unfold omitSentinelIdx at hval
    split_ifs at hval <;> (dsimp only at hval; apply Fin.ext; omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : j ≠ primary R := by
      intro h; subst h
      have hbot := (bwt_eq_bot_iff R (primary R)).2 rfl
      rw [hbot] at hj
      exact WithBot.bot_ne_coe hj.2
    by_cases hlt : j.val < (primary R).val
    · refine ⟨⟨j.val, by have := (primary R).isLt; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · unfold adjustPrefixLen; split_ifs <;> omega
        · have hidx : omitSentinelIdx R ⟨j.val, by have := (primary R).isLt; omega⟩ = j := by
            apply Fin.ext; simp [omitSentinelIdx, hlt]
          have h1 := bwt_omitSentinelIdx R ⟨j.val, by have := (primary R).isLt; omega⟩
          rw [hidx, hj.2] at h1
          exact WithBot.coe_injective h1.symm
      · apply Fin.ext; simp [omitSentinelIdx, hlt]
    · have hgt : (primary R).val < j.val := by
        have hne' : j.val ≠ (primary R).val := fun h ↦ hne (Fin.ext h)
        omega
      refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · unfold adjustPrefixLen; split_ifs <;> omega
        · have hidx : omitSentinelIdx R ⟨j.val - 1, by have := j.isLt; omega⟩ = j := by
            apply Fin.ext
            unfold omitSentinelIdx
            have hnot : ¬ (j.val - 1 < (primary R).val) := by omega
            simp only [hnot, ↓reduceDIte]
            omega
          have h1 := bwt_omitSentinelIdx R ⟨j.val - 1, by have := j.isLt; omega⟩
          rw [hidx, hj.2] at h1
          exact WithBot.coe_injective h1.symm
      · apply Fin.ext
        unfold omitSentinelIdx
        have hnot : ¬ (j.val - 1 < (primary R).val) := by omega
        simp only [hnot, ↓reduceDIte]
        omega

/-- 4 × 64-bit checkpoint vector storing `Occ(*, 128 * q - 1)` at bucket `q` (`main.tex:128`). -/
def bucketCheckpoint {m : ℕ} (S : Fin m → DNA) (q : ℕ) : BitVec 256 :=
  ofLanes64 fun c ↦ BitVec.ofNat 64 (dnaOccPrefix S (DNA.ofNatMod4 c.val) (128 * q))

/-- 256-bit (32-byte) 2-bit-encoded block holding the 128 DNA characters at indices
`128 * q .. 128 * q + 127` (`main.tex:128`). -/
def bucketBlock {m : ℕ} (S : Fin m → DNA) (q : ℕ) : BitVec 256 :=
  packBlock256 fun r : Fin 128 ↦
    if h : 128 * q + r.val < m then S ⟨128 * q + r.val, h⟩ else DNA.A

/-- Decomposition of `dnaOccPrefix S X (p + 1)` into checkpoint at bucket `p / 128` plus
in-block prefix count at offset `p % 128` (`main.tex:128`). -/
theorem dnaOccPrefix_succ_eq_checkpoint_add_block {m : ℕ} (S : Fin m → DNA) (X : DNA)
    {p : ℕ} (hp : p < m) :
    dnaOccPrefix S X (p + 1) =
      dnaOccPrefix S X (128 * (p / 128)) +
        prefixCount256 (bucketBlock S (p / 128)) X ⟨p % 128, Nat.mod_lt p (by decide)⟩ := by
  set q := p / 128
  set r : Fin 128 := ⟨p % 128, Nat.mod_lt p (by decide)⟩
  have hp_eq : 128 * q + r.val = p := by dsimp only [q, r]; omega
  unfold dnaOccPrefix
  have hsplit :
      (Finset.univ.filter (fun i : Fin m ↦ i.val < p + 1 ∧ S i = X)) =
      (Finset.univ.filter (fun i : Fin m ↦ i.val < 128 * q ∧ S i = X)) ∪
      (Finset.univ.filter (fun i : Fin m ↦ 128 * q ≤ i.val ∧ i.val < p + 1 ∧ S i = X)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hlt : i.val < 128 * q
    · have hp1 : i.val < p + 1 := by omega
      have hnot : ¬ (128 * q ≤ i.val) := by omega
      simp [hlt, hp1, hnot]
    · have hge : 128 * q ≤ i.val := by omega
      simp [hlt, hge]
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin m ↦ i.val < 128 * q ∧ S i = X))
      (Finset.univ.filter (fun i : Fin m ↦ 128 * q ≤ i.val ∧ i.val < p + 1 ∧ S i = X)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  rw [prefixCount256_eq_card_filter]
  apply Finset.card_bij (fun i hi ↦ ⟨i.val - 128 * q, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨Fin.mk_le_mk.2 (by omega), ?_⟩
    unfold bucketBlock
    rw [unpackBlock256_packBlock256]
    have hidx : 128 * q + (i.val - 128 * q) = i.val := by omega
    have hlt : 128 * q + (i.val - 128 * q) < m := by rw [hidx]; exact i.isLt
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨128 * q + (i.val - 128 * q), hlt⟩ : Fin m) = i := Fin.ext hidx
    rw [hfin]
    exact hi.2.2
  · intro i₁ h1 i₂ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjle : j.val ≤ r.val := hj.1
    have hlt : 128 * q + j.val < m := by omega
    refine ⟨⟨128 * q + j.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, by omega, ?_⟩
      have h2 := hj.2
      unfold bucketBlock at h2
      rw [unpackBlock256_packBlock256] at h2
      simpa [hlt] using h2
    · apply Fin.ext; dsimp only; omega

/-- Bucketed vectorized computation of all four `dnaOccPrefix S · t` counters in one 256-bit
SIMD register, fusing checkpoint addition with `correctionBaseVec` prior to `vpsubq256`
(`main.tex:128, 143, 188-191`, Appendix lines 344–351). -/
def bucketedVectorizedFourOcc {m : ℕ} (S : Fin m → DNA) (t : ℕ) : BitVec 256 :=
  match t with
  | 0 => 0#256
  | p + 1 =>
    let q := p / 128
    let r : Fin 128 := ⟨p % 128, Nat.mod_lt p (by decide)⟩
    let base := vpaddq256 (bucketCheckpoint S q) (correctionBaseVec r)
    vpsubq256 base (aggregateFourOcc256 (maskPrefix256 (bucketBlock S q) r))

/-- Full-string bucketed vectorized `Occ` theorem (`main.tex:128, 143, 188-191`):
for any DNA sequence `S : Fin m → DNA` with `m + 8160 < 2 ^ 64` and any `t ≤ m`,
lane `X.toNat` of `bucketedVectorizedFourOcc S t` equals `BitVec.ofNat 64 (dnaOccPrefix S X t)`
simultaneously for all `X ∈ {A, C, G, T}`. -/
theorem bucketedVectorizedFourOcc_eq {m : ℕ} (S : Fin m → DNA) (hfit : m + 8160 < 2 ^ 64)
    {t : ℕ} (ht : t ≤ m) (X : DNA) :
    getLane64 (bucketedVectorizedFourOcc S t) ⟨X.toNat, X.toNat_lt_four⟩ =
      BitVec.ofNat 64 (dnaOccPrefix S X t) := by
  cases t with
  | zero =>
    unfold bucketedVectorizedFourOcc dnaOccPrefix
    simp only [Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty]
    exact getLane64_zero _
  | succ p =>
    have hp : p < m := Nat.lt_of_succ_le ht
    rw [dnaOccPrefix_succ_eq_checkpoint_add_block S X hp]
    unfold bucketedVectorizedFourOcc vpsubq256 vpaddq256 bucketCheckpoint correctionBaseVec
    simp only [getLane64_ofLanes64, DNA.ofNatMod4_toNat, ← BitVec.ofNat_add]
    rw [aggregateFourOcc256_lane_eq, blockCount256_maskPrefix256]
    set q := p / 128
    set r : Fin 128 := ⟨p % 128, Nat.mod_lt p (by decide)⟩
    have hchk_le : dnaOccPrefix S X (128 * q) ≤ m := by
      unfold dnaOccPrefix
      calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
    have ⟨hle0, hsub0⟩ :=
      correctionBase_sub_masked r X (prefixCount256_le_128 (bucketBlock S q) X r)
    have hcb_le := correctionBase_le r X
    have hle :
        8160 - (prefixCount256 (bucketBlock S q) X r + if X = DNA.A then 127 - r.val else 0) ≤
        dnaOccPrefix S X (128 * q) + correctionBase r X := by omega
    have ha : dnaOccPrefix S X (128 * q) + correctionBase r X < 2 ^ 64 := by omega
    rw [bitVec64_ofNat_sub hle ha]
    congr 1
    omega

/-! ### AVX-512 Single-Pass 8-Counter Computation for `InexRecur` (`main.tex:40, 128, 191`) -/

/-- Assemble a 512-bit AVX-512 SIMD register from two 256-bit halves (`lo` in bits `[255:0]`,
`hi` in bits `[511:256]`). -/
def ofHalves256 (lo hi : BitVec 256) : BitVec 512 :=
  hi ++ lo

/-- Extract 64-bit lane `q : Fin 8` from a 512-bit AVX-512 SIMD register. -/
def getLane64Of512 (v : BitVec 512) (q : Fin 8) : BitVec 64 :=
  (v >>> (64 * q.val)).setWidth 64

theorem getLane64Of512_lo (lo hi : BitVec 256) (q : Fin 4) :
    getLane64Of512 (ofHalves256 lo hi) ⟨q.val, by omega⟩ = getLane64 lo q := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  rw [getLsbD_getLane64 lo q hm]
  simp only [getLane64Of512, ofHalves256, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hm, decide_true, Bool.true_and]
  have hlt : 64 * q.val + m < 256 := by omega
  simp [hlt]

theorem getLane64Of512_hi (lo hi : BitVec 256) (q : Fin 4) :
    getLane64Of512 (ofHalves256 lo hi) ⟨4 + q.val, by omega⟩ = getLane64 hi q := by
  apply BitVec.eq_of_getLsbD_eq
  intro m hm
  rw [getLsbD_getLane64 hi q hm]
  simp only [getLane64Of512, ofHalves256, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hm, decide_true, Bool.true_and]
  have hge : ¬ (64 * (4 + q.val) + m < 256) := by omega
  have hsub : 64 * (4 + q.val) + m - 256 = 64 * q.val + m := by omega
  simp [hge, hsub]

/-- Single-pass AVX-512 computation of all 8 `Occ` counters required by one step of `InexRecur`
(`main.tex:40, 128, 191`): lower 256 bits hold `Occ(*, k - 1)` (`occPrefix R · k`) and upper 256
bits hold `Occ(*, l)` (`occPrefix R · (l + 1)`). -/
def vectorizedEightOcc512 (R : List DNA) (k l : ℕ) : BitVec 512 :=
  ofHalves256
    (bucketedVectorizedFourOcc (bwtDNA R) (adjustPrefixLen R k))
    (bucketedVectorizedFourOcc (bwtDNA R) (adjustPrefixLen R (l + 1)))

/-- AVX-512 8-Counter Single-Pass Theorem (`main.tex:40, 128, 191`): for every DNA reference `R`
with `R.length + 8160 < 2 ^ 64` and interval endpoints `k ≤ R.length + 1`, `l ≤ R.length`,
`vectorizedEightOcc512 R k l` simultaneously holds `occPrefix R X k` in lanes `0..3` and
`occPrefix R X (l + 1)` in lanes `4..7` for all `X ∈ {A, C, G, T}`. -/
theorem vectorizedEightOcc512_spec (R : List DNA) (hfit : R.length + 8160 < 2 ^ 64)
    {k l : ℕ} (hk : k ≤ R.length + 1) (hl : l ≤ R.length) (X : DNA) :
    getLane64Of512 (vectorizedEightOcc512 R k l) ⟨X.toNat, by have := X.toNat_lt_four; omega⟩ =
      BitVec.ofNat 64 (occPrefix R X k) ∧
    getLane64Of512 (vectorizedEightOcc512 R k l) ⟨4 + X.toNat, by have := X.toNat_lt_four; omega⟩ =
      BitVec.ofNat 64 (occPrefix R X (l + 1)) := by
  unfold vectorizedEightOcc512
  have hk_adj : adjustPrefixLen R k ≤ R.length := by
    unfold adjustPrefixLen; have := (primary R).isLt; split_ifs <;> omega
  have hl_adj : adjustPrefixLen R (l + 1) ≤ R.length := by
    unfold adjustPrefixLen; have := (primary R).isLt; split_ifs <;> omega
  constructor
  · rw [getLane64Of512_lo _ _ ⟨X.toNat, X.toNat_lt_four⟩,
      bucketedVectorizedFourOcc_eq (bwtDNA R) hfit hk_adj X, occPrefix_eq_dnaOccPrefix]
  · rw [getLane64Of512_hi _ _ ⟨X.toNat, X.toNat_lt_four⟩,
      bucketedVectorizedFourOcc_eq (bwtDNA R) hfit hl_adj X, occPrefix_eq_dnaOccPrefix]

/-- One full 4-character `InexRecur` inner-loop step computed directly from the 512-bit register
`vectorizedEightOcc512 R k l` (`main.tex:114-116, 191`). -/
def vectorizedInexStep (R : List DNA) (k l : ℕ) (b : DNA) : ℕ × ℕ :=
  let reg := vectorizedEightOcc512 R k l
  let occLo := (getLane64Of512 reg ⟨b.toNat, by have := b.toNat_lt_four; omega⟩).toNat
  let occHi := (getLane64Of512 reg ⟨4 + b.toNat, by have := b.toNat_lt_four; omega⟩).toNat
  (countLess R b + occLo + 1, countLess R b + occHi)

/-- Exact equivalence between the AVX-512 single-pass 8-counter step and `backwardStep` for every
DNA character `b ∈ {A, C, G, T}` (`main.tex:40, 114-116, 191`). -/
theorem vectorizedInexStep_eq_backwardStep (R : List DNA) (hfit : R.length + 8160 < 2 ^ 64)
    {k l : ℕ} (hk : k ≤ R.length + 1) (hl : l ≤ R.length) (b : DNA) :
    vectorizedInexStep R k l b = backwardStep R b k l := by
  have hspec := vectorizedEightOcc512_spec R hfit hk hl b
  have hlo_lt : occPrefix R b k < 2 ^ 64 := by have := occPrefix_le R b k; omega
  have hhi_lt : occPrefix R b (l + 1) < 2 ^ 64 := by have := occPrefix_le R b (l + 1); omega
  unfold vectorizedInexStep
  dsimp only
  rw [backwardStep_eq, hspec.1, hspec.2]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo_lt, Nat.mod_eq_of_lt hhi_lt]

/-! ### Vectorized Inverse Suffix Array `Ψ⁻¹` (Appendix `main.tex:273, 298-356` & `eqISA`) -/

/-- Fused single-character vectorized `Ψ⁻¹` computation matching Appendix lines 298–352:
for a non-sentinel row `i ≠ primary R`, lets `X = BWT[i]`, adjusts index past `primary R`,
extracts single-character partial sums, horizontally sums to `8160 - cnt_masked`, and subtracts
from `C[X] + checkpoint[X] + correctionBase(r, X)`. -/
def vectorizedPsiInv (R : List DNA) (i : Fin (R.length + 1)) (hne : i ≠ primary R) : BitVec 64 :=
  let X : DNA := match h : bwt R i with
    | WithBot.some d => d
    | ⊥ => absurd ((bwt_eq_bot_iff R i).1 h) hne
  let p : ℕ := if i.val < (primary R).val then i.val else i.val - 1
  let q : ℕ := p / 128
  let r : Fin 128 := ⟨p % 128, Nat.mod_lt p (by decide)⟩
  let base : BitVec 64 :=
    BitVec.ofNat 64 (countLess R X) +
      getLane64 (bucketCheckpoint (bwtDNA R) q) ⟨X.toNat, X.toNat_lt_four⟩ +
      BitVec.ofNat 64 (correctionBase r X)
  base -
    horizSum256 (extractPartialSums256 (maskPrefix256 (bucketBlock (bwtDNA R) q) r) (fun _ ↦ X))

/-- End-to-End Vectorized `Ψ⁻¹` Theorem (Appendix `main.tex:273, 298-356` & `eqISA`):
for every DNA reference `R` with `2 * R.length + 8160 < 2 ^ 64` and every non-sentinel row
`i ≠ primary R`, `vectorizedPsiInv R i hne = BitVec.ofNat 64 (psiInv R i).val`. -/
theorem vectorizedPsiInv_eq_psiInv (R : List DNA) (hfit : 2 * R.length + 8160 < 2 ^ 64)
    (i : Fin (R.length + 1)) (hne : i ≠ primary R) :
    vectorizedPsiInv R i hne = BitVec.ofNat 64 (psiInv R i).val := by
  have hbwt_some : ∃ X : DNA, bwt R i = WithBot.some X := by
    cases h : bwt R i with
    | bot => exact absurd ((bwt_eq_bot_iff R i).1 h) hne
    | coe X => exact ⟨X, rfl⟩
  obtain ⟨X, hX⟩ := hbwt_some
  have hval : (psiInv R i).val = countLess R X + occ R X i := psiInv_val_eq R hX
  rw [hval]
  unfold vectorizedPsiInv
  split
  next d hd =>
    have hdX : d = X := WithBot.coe_injective (hd.symm.trans hX)
    subst hdX
    dsimp only
    let p : ℕ := if i.val < (primary R).val then i.val else i.val - 1
    have hp_lt : p < R.length := by
      have hi := i.isLt
      have hpr := (primary R).isLt
      have hne_val : i.val ≠ (primary R).val := fun h ↦ hne (Fin.ext h)
      dsimp only [p]
      split_ifs <;> omega
    have hadj : adjustPrefixLen R (i.val + 1) = p + 1 := by
      unfold adjustPrefixLen
      have hne_val : i.val ≠ (primary R).val := fun h ↦ hne (Fin.ext h)
      dsimp only [p]
      split_ifs <;> omega
    let q := p / 128
    let r : Fin 128 := ⟨p % 128, Nat.mod_lt p (by decide)⟩
    have hocc : occ R d i =
        dnaOccPrefix (bwtDNA R) d (128 * q) + prefixCount256 (bucketBlock (bwtDNA R) q) d r := by
      rw [occ_eq_occPrefix, occPrefix_eq_dnaOccPrefix, hadj]
      exact dnaOccPrefix_succ_eq_checkpoint_add_block (bwtDNA R) d hp_lt
    rw [hocc, horizSum256_singleChar_eq, blockCount256_maskPrefix256]
    unfold bucketCheckpoint
    rw [getLane64_ofLanes64]
    simp only [DNA.ofNatMod4_toNat, ← BitVec.ofNat_add]
    have hc_le : countLess R d ≤ R.length + 1 := countLess_le R d
    have hchk_le : dnaOccPrefix (bwtDNA R) d (128 * q) ≤ R.length := by
      unfold dnaOccPrefix
      calc _ ≤ (Finset.univ : Finset (Fin R.length)).card := Finset.card_filter_le _ _
        _ = R.length := by simp
    have ⟨hle0, hsub0⟩ :=
      correctionBase_sub_masked r d (prefixCount256_le_128 (bucketBlock (bwtDNA R) q) d r)
    have hcb_le := correctionBase_le r d
    have hle : 8160 - (prefixCount256 (bucketBlock (bwtDNA R) q) d r +
          if d = DNA.A then 127 - r.val else 0) ≤
        countLess R d + dnaOccPrefix (bwtDNA R) d (128 * q) + correctionBase r d := by omega
    have ha :
        countLess R d + dnaOccPrefix (bwtDNA R) d (128 * q) + correctionBase r d < 2 ^ 64 := by
      omega
    rw [bitVec64_ofNat_sub hle ha]
    congr 1
    omega
  next h => exact absurd ((bwt_eq_bot_iff R i).1 h) hne

/-! ### Joint Non-Vacuity Witness -/

/-- Concrete non-degenerate joint-hypothesis witness on `R = "ACAG"` (`figFMIndexR`) verifying
that all FM-index, `ExactRecur`, `InexRecur`, AVX-512 8-counter, and vectorized `Ψ⁻¹` hypotheses
hold simultaneously on a non-trivial DNA reference string. -/
theorem nonvacuity_vectorized_fmindex_witness :
    let R := figFMIndexR
    let alph := [DNA.A, DNA.C, DNA.G, DNA.T]
    (2 * R.length + 8160 < 2 ^ 64) ∧
    (∀ b : DNA, b ∈ alph) ∧
    (∀ b : DNA, vectorizedInexStep R 0 R.length b = backwardStep R b 0 R.length) ∧
    (∀ i : Fin (R.length + 1), (hne : i ≠ primary R) →
      vectorizedPsiInv R i hne = BitVec.ofNat 64 (psiInv R i).val) ∧
    (∃ r : Fin (R.length + 1), InexMatched (inexRecur R alph [DNA.C, DNA.G] 1) r) := by
  have hfit2 : 2 * figFMIndexR.length + 8160 < 2 ^ 64 := by decide
  have hfit1 : figFMIndexR.length + 8160 < 2 ^ 64 := by decide
  have halph : ∀ b : DNA, b ∈ [DNA.A, DNA.C, DNA.G, DNA.T] := fun b ↦ by cases b <;> decide
  refine ⟨hfit2, halph, ?_, ?_, ?_⟩
  · intro b
    exact vectorizedInexStep_eq_backwardStep figFMIndexR hfit1 (by decide) le_rfl b
  · intro i hne
    exact vectorizedPsiInv_eq_psiInv figFMIndexR hfit2 i hne
  · rw [inexRecur_nonempty_iff figFMIndexR [DNA.A, DNA.C, DNA.G, DNA.T] halph [DNA.C, DNA.G] 1]
    refine ⟨1, by decide, [DNA.C, DNA.A, DNA.G], ?_, ?_⟩
    · exact ⟨[], by rfl⟩
    · exact LevenshteinLE.match_head
        (LevenshteinLE.ins (LevenshteinLE.match_head LevenshteinLE.nil_nil))

end Papers.arxiv_1811_06127
