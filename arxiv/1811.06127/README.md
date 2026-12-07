# Vectorized Character Counting for Faster Pattern Matching (`arXiv:1811.06127`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the FM-index data structures, exact and inexact backward search algorithms, and bit-level SIMD character-counting and aggregation algorithms from Roman Snytsar, *Vectorized Character Counting for Faster Pattern Matching* (`arXiv:1811.06127`, DOI `10.5220/0007258201490154`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Vectorized Character Counting for Faster Pattern Matching*
- **Author(s)**: Roman Snytsar
- **Copyright**: Copyright © 2018 Roman Snytsar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.06127 (`arXiv:1811.06127v2`); DOI: https://doi.org/10.5220/0007258201490154
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, FM-index correctness properties, and bit-exact SIMD character-counting algorithms in Sections 2–3 (`main.tex:48-230`), Figures 1–3 (`fig:fmindex`, `fig:example`, `fig:aggregation`), and the bitwise inverse-suffix-array (`Ψ⁻¹`) computation in the Appendix (`main.tex:273, 298-356`) under standard Lean axioms. Section 4 (`Implementation`, `Experimental Setup`, `Results`, `fig:timing`, `main.tex:231-265`) and the Intel Architecture Code Analyzer (IACA) cycle/port throughput measurements in the Appendix (`main.tex:278-296, 356-358`) report empirical hardware benchmarks on an Intel Xeon Platinum 8168 (NA12878 / hg38) and are outside the scope of mathematical formalization.

## Module Structure

All declarations live in `namespace Papers.arxiv_1811_06127` and are re-exported by `Papers/arxiv_1811_06127.lean`:

- [`FMIndex.lean`](Papers/arxiv_1811_06127/FMIndex.lean) (Section 2, `main.tex:48-138`):
  - `appendSentinel`, `suffix`, `rotation`, `suffixArray` (`eqSA`, `main.tex:51-53`), `bwmRow`, `bwt` (`eqBWT`, `main.tex:75-80`), `occPrefix`, `occ`, `countLess` (`main.tex:84`).
  - `suffixArray_strictMono`, `suffixArray_unique`, `rotation_lt_iff_suffix_lt`, `bwm_strictMono`, `suffixArray_eq_rotation_sort`, `bwt_eq_piecewise`, `countLess_eq_sum_occ_last`.
  - `backwardStep`, `exactRecur`, `initialInterval` (`eqInit`, Listing 1, `main.tex:86-102`): `backwardStep_spec`, `exactRecur_spec`, `exactRecur_matches_positions`, `initialInterval_spec`.
  - `psiInv`, `sampledSARecover` (`eqISA`, `eqSAM`, `main.tex:129-136`): `psiInv_val_eq`, `psiInv_bijective`, `sa_psiInv_add_one`, `sa_eq_sa_iterate_psiInv_add`, `sa_eq_sa_iterate_psiInv_add_mod`, `sampledSARecover_eq`, `exists_iterate_psiInv_dvd`.
- [`FMIndexDNA.lean`](Papers/arxiv_1811_06127/FMIndexDNA.lean) (Section 2, Figure 1, `main.tex:56-73, 86-88, 128, 133-135`):
  - `DNA`, `figFMIndexR`, `fig_fmindex_sa`, `fig_fmindex_verified` (Figure 1, `R = "ACAG"`).
  - `eqInit_literal_false_positive_counterexample`, `eqSAM_unbounded_wrap_counterexample`.
- [`InexactMatch.lean`](Papers/arxiv_1811_06127/InexactMatch.lean) (Section 2, Listing 2, `main.tex:104-128`):
  - `LevenshteinLE`, `InexAligned`, `inexRecur`, `inexRecurUnguarded`, `InexMatched`.
  - `inexRecur_matched_iff`, `inexRecur_sound`, `inexRecur_complete_suffix`, `inexRecur_nonempty_iff`, `inexRecur_zero_iff_exactRecur`, `inexRecur_unguarded_matched_iff`, `dna_inexRecur_occ_queries_per_step`.
- [`VectorizedOcc.lean`](Papers/arxiv_1811_06127/VectorizedOcc.lean) (Sections 3, 3.1, 3.2, `main.tex:140-189`, Figure 2):
  - `DNA.toBitVec2`, `DNA.bitVec2Equiv`, `packBlock64`, `unpackBlock64`, `packBlock256`, `unpackBlock256`, `maskPrefix256`, `lutHi`, `lutLo`, `vpshufb64`, `vpshufb256`, `vpsrlvq256`, `vpsadbw64`, `vpsadbw256`, `extractPartialSums64`, `extractPartialSums256`, `horizSum256`, `correctionBase`, `vectorizedPrefixOccSingle`.
  - `unpackBlock256_maskPrefix256`, `blockCount256_maskPrefix256` (`127 - k` extra `A` characters, `main.tex:143`).
  - `lutHi_extract_eq`, `lutLo_extract_eq`, `getByte64_extractLo64_toNat`, `getByte64_extractHi64_toNat` (`OccHi_X` and `255 - OccLo_X`, `main.tex:181, 186`).
  - `extractPartialSums64_eq`, `extractPartialSums256_lane_eq` (`2040 - ∑(OccLo_X + OccHi_X)`, `main.tex:187-188`).
  - `horizSum256_singleChar_eq`, `vectorizedPrefixOccSingle_eq` (`8160 - Occ_X` and combined extra-`A` correction, `main.tex:143, 188`).
  - `figExample_verified` (bit-for-bit verification of all 11 hex register nodes `A`–`K` in Figure 2 on `"ccacttgcgaaatttacaaggtttattaggtt"`).
- [`Aggregation.lean`](Papers/arxiv_1811_06127/Aggregation.lean) (Section 3.3, Figure 3, `main.tex:128, 190-230`, Appendix `main.tex:298-356`):
  - `permACGT`, `permCATG`, `permGTAC`, `permTGCA`, `swapIntra128`, `swapCross128`, `vpaddq256`, `vpsubq256`, `aggregateFourOcc256`, `vectorizedFourPrefixOcc256`.
  - `aggregateFourOcc256_lane_eq`, `vectorizedFourPrefixOcc256_lane_eq` (four-character aggregation via 3 additions and 3 shuffles, only one crossing the 128-bit lane boundary).
  - `bwtDNA`, `bucketCheckpoint`, `bucketBlock`, `bucketedVectorizedFourOcc`, `occPrefix_eq_dnaOccPrefix`, `bucketedVectorizedFourOcc_eq`.
  - `vectorizedEightOcc512`, `vectorizedInexStep`: `vectorizedEightOcc512_spec`, `vectorizedInexStep_eq_backwardStep` (AVX-512 single-pass 8-counter computation for `InexRecur`).
  - `vectorizedPsiInv`, `vectorizedPsiInv_eq_psiInv` (end-to-end vectorized `Ψ⁻¹` matching Appendix lines 298–352), and `nonvacuity_vectorized_fmindex_witness`.

## Formalization Notes

Three minor formula and diagram discrepancies in `arXiv:1811.06127` (`main.tex`) were identified and formalized with compiling counterexample theorems and exact statements under standard Lean axioms:

1. **Initial interval lower endpoint (`eqInit`, `main.tex:86-88`):** Using the 0-based `BWM` indexing of Figure 1 (`main.tex:56-73`, where row `0` is the sentinel `$` and `C[b]` excludes `$`) together with the closed-interval backward step `k ← C(b) + Occ(b, k - 1) + 1`, `l ← C(b) + Occ(b, l)` of Listing 1 (`ExactRecur`, `main.tex:96-97`), the exact closed interval of rows starting with `b` is `(C[b] + 1, C[b] + count(b))` (`Papers.arxiv_1811_06127.initialInterval_spec`). Equation `eqInit` writes `{C[W[i]], C[W[i]+1]}`, whose lower bound is off by 1 under the closed-interval convention: on Figure 1's `R = "ACAG"`, starting from `(C[C], C[G]) = (2, 3)` and extending backward by `C` returns the nonempty interval `(3, 3)` even though `"CC"` does not occur in `"ACAG"` (`Papers.arxiv_1811_06127.eqInit_literal_false_positive_counterexample`).
2. **Sampled suffix-array wrap-around (`eqSAM`, `main.tex:133-135`):** The identity `SA[k] = SA[(Ψ⁻¹)^j(k)] + j` holds over `ℕ` whenever `j ≤ SA[k]` (`Papers.arxiv_1811_06127.sa_eq_sa_iterate_psiInv_add`), i.e., as long as the iteration does not step past the sentinel row `primary` where `SA[primary] = 0`. If `Ψ⁻¹` is iterated past `primary` to reach a multiple of 32 (such as row `0`), `SA` wraps modulo `R.length + 1`: on `R = "ACAG"` starting from `k = 2` (`SA[2] = 2`), `j = 3` reaches row `0` with `SA[0] + 3 = 7 ≠ 2` over `ℕ`, while `(SA[0] + 3) % 5 = 2` (`Papers.arxiv_1811_06127.eqSAM_unbounded_wrap_counterexample`). The general modular identity is proved in `Papers.arxiv_1811_06127.sa_eq_sa_iterate_psiInv_add_mod`, and exact `ℕ` recovery stopping at either a sampled multiple of `s` or `primary` is proved in `Papers.arxiv_1811_06127.sampledSARecover_eq`.
3. **Swapped TikZ edge labels in Figure 2 (`fig:example`, `main.tex:169-170`):** In Figure 2, the edge `(F) → (H)` (`OccLo` high-bit fill) is labeled `vpandnot` and `(G) → (I)` (`OccHi` high-bit clear) is labeled `vpor`. As stated in Section 3.2 (`main.tex:186`), reflected in the hex node values `H = 0xfdfffefffffeffff` and `I = 0x0000000100000100` (`main.tex:157-158`), and implemented in the Appendix AVX2 code (`main.tex:334, 339`), `OccLo` uses `vpor` (fill high 6 bits with `1`s) and `OccHi` uses `vpandn` (clear high 6 bits to `0`s). Literally applying `vpandnot` to `F` or `vpor` to `G` disagrees with nodes `H` and `I` (`Papers.arxiv_1811_06127.figExample_edgeLabel_swap_counterexample`), whereas the unswapped operations reproduce all 11 hex nodes of Figure 2 bit-for-bit (`Papers.arxiv_1811_06127.figExample_verified`).

In addition, Listing 2 (`InexRecur`, `main.tex:114-122`) is formalized with fresh per-character interval bindings `(k', l') = backwardStep R b k l` inside the `for each b ∈ Σ` loop, and `Papers.arxiv_1811_06127.inexRecur_unguarded_matched_iff` verifies that guarding the match/mismatch branches by `k' ≤ l'` preserves the exact set of matched `BWM` rows.
