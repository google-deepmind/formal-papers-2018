# IoT Lotto: Utilizing IoT Devices in Brute-Force Attacks (`arXiv:1812.03314`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical and algorithmic claims in Mohammed M. Alani,
*IoT Lotto: Utilizing IoT Devices in Brute-Force Attacks* (`arXiv:1812.03314`), verified
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *IoT Lotto: Utilizing IoT Devices in Brute-Force Attacks*
- **Author(s)**: Mohammed M. Alani
- **Copyright**: Copyright © 2018 Mohammed M. Alani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.03314 (`arXiv:1812.03314v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Modules

All declarations live inside `namespace Papers.arxiv_1812_03314`, exported by
[Papers/arxiv_1812_03314.lean](Papers/arxiv_1812_03314/), reusing `Cslib.BitString`,
`Cslib.BitString.equivBitVec`, `Cslib.BitString.equivFin`, and
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.

| Module | Paper sections (`main.tex`) | Main contents |
| :--- | :--- | :--- |
| [KeyArbitration.lean](Papers/arxiv_1812_03314/KeyArbitration.lean) | §§2, 4, 4.1, 5 (`L85–90, 100–127, 135`) | `2^u` key space (`keySpace_card_bitString`, `keySpace_card_bitVec`), contiguous `KeyRange`, self-key-generation (`KeyRange.generateKeys`, `KeyRange.toFinset_generateKeys`, `KeyRange.nodup_generateKeys`), `ExclusivePartition`, `balancedPartition`, worked `u = 4, n = 4` example (`example_u4_n4_device0`, `example_u4_n4_device1`, `example_u4_n4_sizes`), and `(first, last)` memory/traffic reduction (`balancedPartition_memory_reduction`). |
| [KeySearch.lean](Papers/arxiv_1812_03314/KeySearch.lean) | §§2, 4, 4.2, 4.3 (`L85–90, 112, 128–131`) | `blockCipherScheme`, known-plaintext `keyMatches`, KAA loop `kaaSearch`/`kaaSteps`, local soundness/completeness (`kaaSearch_sound`, `kaaSearch_isSome_iff`), distributed attack completeness and unique key recovery (`iotLotto_complete`, `iotLotto_unique_recovery`), exact uniform-key expected trials (`iotLotto_balanced_avg_steps_of_dvd`), and concrete witnesses (`iotLotto_example_u4_n4`, `iotLotto_nonunique_key_witness`). |
| [TimeComplexity.lean](Papers/arxiv_1812_03314/TimeComplexity.lean) | Abstract, §§4, 5 (`L57, 110–111, 133–137`) | Parallel speedup `t / n` (`parallelTime_eq_div_devices`, `parallelTime_strictAnti_devices`, `exists_devices_for_time_budget`), discrete balanced bounds (`discreteParallelTime_eq_of_dvd`, `discreteParallelTime_bounds`, `discreteParallelTime_anti_devices`), and exact DES (`56`-bit) and `512`-bit numerical bounds (`des_keyspace_card`, `des_1m_subspace_min_max`, `des_1m_days_bounds`, `des_100m_days_bounds`, `des_100m_exhaustion_gt_eight_days`, `key512_100m_days_bounds`). |

## Formalization Notes

- **Scope of the source paper**: `arXiv:1812.03314` is a conceptual security-architecture paper
  with prose equations and worked numerical examples rather than formal theorem environments; the
  referenced figure image files (`fig1`, `fig2`, `fig3` in `main.tex:105-126`) are absent from the
  staged LaTeX source bundle, so all protocol components (KDA, KAA, decryption, stop-sign flagger,
  and incremental key generation) are formalized faithfully from the compiled prose in Sections 2,
  4, and 5.
- **Exact divisibility vs. integer key counts (`main.tex:111, 136`)**: Section 4 writes each
  device's search space as `2^u / n`. Whenever `n ∣ 2^u` (such as the `u = 4, n = 4` example),
  `balancedPartition_size_eq_of_dvd` gives exact size `2^u / n` for every device. When `n ∤ 2^u`
  (such as DES with `u = 56` and `n = 10^6` or `n = 10^8`), `balancedPartition` assigns each
  device either `⌊2^u / n⌋` or `⌈2^u / n⌉` keys (`balancedPartition_size_bounds`), matching
  Section 5's `"around 72057594038 keys"` for `n = 10^6` (`des_1m_subspace_min_max`).
- **DES `100` million devices time bound (`main.tex:136`)**: Section 5 states that for DES
  (`2^56` keys) with `10^8` devices at `1000` keys/second, `"the key will be found within 8 days"`.
  Exact arithmetic gives `2^56 / (10^8 * 1000 * 86400) ≈ 8.3399993` days (`des_100m_days_bounds`),
  so worst-case exhaustive search strictly exceeds `8` days: `des_100m_exhaustion_gt_eight_days`
  proves `(8 : ℝ) < parallelDays 56 (10 ^ 8) 1000`, and `des_100m_eight_days_keys_lt_keyspace`
  proves `8 * 86400 * 1000 * 10^8 = 69,120,000,000,000,000 < 72,057,594,037,927,936 = 2^56`.
  By contrast, the expected half-space discovery time for a uniformly random key is
  `≈ 4.17 < 8` days (`des_100m_half_space_days_bounds`).
- **Four-significant-digit truncations (`main.tex:136-137`)**: The paper reports
  `2^56 = 7.205 * 10^16` (exact value `7.2057594... * 10^16`, verified by `des_keyspace_card` and
  `des_keyspace_bounds`) and `512`-bit search time `1.551 * 10^138` days (exact value
  `1.5518296... * 10^138` days, verified by `key512_100m_days_bounds` and
  `key512_100m_discrete_days_bounds`).
- **Single-pair known-plaintext key uniqueness (`main.tex:131`)**: For a general block cipher
  `E : BitString u → Equiv.Perm D`, a single known plaintext-ciphertext pair `(p, c)` guarantees
  that the distributed search finds a key decrypting `c` to `p` (`iotLotto_complete`), and
  recovers the unique encryption key `k₀` on a unique device when `(p, c)` uniquely determines
  `k₀` (`iotLotto_unique_recovery`). Without key uniqueness, multiple devices may flag distinct
  matching keys (`iotLotto_nonunique_key_witness`).
