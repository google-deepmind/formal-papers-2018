# The Impact of Quantum Computing on Present Cryptography (`arXiv:1804.00200`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, cryptographic primitives, quantum
protocols, query-complexity bounds, worked parameter calculations, and statement-discrepancy
witnesses in *The Impact of Quantum Computing on Present Cryptography* by Vasileios Mavroeidis,
Kamer Vishi, Mateusz D. Zych, and Audun Jøsang (`arXiv:1804.00200`).

## Source & Attribution

- **Title**: *The Impact of Quantum Computing on Present Cryptography*
- **Author(s)**: Vasileios Mavroeidis, Kamer Vishi, Mateusz D. Zych, Audun Jøsang
- **Copyright**: Copyright © 2018 Vasileios Mavroeidis, Kamer Vishi, Mateusz D. Zych, Audun Jøsang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.00200 (`arXiv:1804.00200v1`); DOI: https://doi.org/10.14569/IJACSA.2018.090354
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source paper (`arXiv:1804.00200v1`, `main.tex`) is an
expository survey of the effect of quantum algorithms on classical cryptography and an introduction
to post-quantum cryptography; it contains no numbered theorem environments. This formalization
proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_1804_00200`,
every concrete mathematical construction, algebraic security reduction, quantum-mechanical
protocol analysis, query-complexity theorem, and worked numerical calculation across Sections 2–5,
building directly on canonical carriers and theorems from `Mathlib`, `TauCeti`, `Cslib`,
`CslibFrontier`, and `PaperLib`.

## Module Structure & Source Correspondence

Entrypoint umbrella: `Papers/arxiv_1804_00200.lean` (`Papers.arxiv_1804_00200`).

| Source section (`main.tex`) | Module | Key Lean declarations (`Papers.arxiv_1804_00200.*`) |
| :--- | :--- | :--- |
| §2.1 Symmetric cryptography (`main.tex:486-487`) | `PresentCrypto.lean` | `symmetric_otp_perfectly_secret`, `symmetric_perfect_secrecy_key_bound` |
| §2.2 One-way functions (`main.tex:489-493`) | `PresentCrypto.lean` | `oneWay_not_of_efficient_inverse` |
| §2.2.1 RSA & factorization (`main.tex:495-497`) | `PresentCrypto.lean` | `rsa_decryption_correct`, `rsa_eval_bijective`, `rsa_private_exponent_of_factorization`, `rsa_nonvacuity_example` |
| §2.2.2 DLP, Diffie–Hellman & ECC (`main.tex:499-502`) | `PresentCrypto.lean` | `diffieHellman_shared_secret`, `diffieHellman_key_recovery_of_dlog`, `cdh_implies_discreteLog`, `ddh_implies_discreteLog`, `shortWeierstrass`, `shortWeierstrass_equation_iff`, `shortWeierstrass_discriminant`, `shortWeierstrass_isElliptic_iff`, `ecc_diffieHellman_shared_secret`, `ecc_nonvacuity_example` |
| §3 Quantum computing & entanglement (`main.tex:505-508`) | `QuantumAlgorithms.lean` | `finrank_qubits`, `bell_entangled` |
| §4.1 Shor's algorithm & Table II (4-qubit registers, `main.tex:559-611`) | `QuantumAlgorithms.lean` | `shor_register_table_15`, `shor_period_15_base2`, `shor_example_15_factors`, `shor_order_splitting`, `shor_formula_without_gcd_counterexample` |
| §4.2, §4.4 Grover's algorithm & Table III (security levels, `main.tex:614-653`) | `QuantumAlgorithms.lean` | `grover_search_upper_bound`, `grover_search_lower_bound`, `symmetric_quantum_keyspace_rpow`, `symmetric_quantum_keyspace_even`, `aes_quantum_security_levels`, `des56_grover_exact_sqrt`, `des56_grover_query_lower_bound_refutes_185` |
| §4.5 Hash functions & quantum birthday attack (`main.tex:655-656`) | `QuantumAlgorithms.lean` | `classical_birthday_collision_bound`, `bht_quantum_birthday_achieved`, `bht_quantum_birthday_lower_bound`, `hash_quantum_birthday_output_bits` |
| §5.1.1 BB84 protocol & eavesdropping (`main.tex:663-726`) | `BB84.lean` | `BB84Basis`, `bb84State`, `bb84Basis_orthonormal`, `norm_bb84State`, `bb84_cross_basis_inner_norm`, `bb84MeasureProb`, `bb84MeasureProb_same_basis`, `bb84MeasureProb_diff_basis`, `bb84MeasureProb_sum_one`, `bb84_sifted_key_agreement`, `bb84InterceptResendProb`, `bb84_interceptResend_error_prob`, `bb84_interceptResend_agree_prob`, `bb84_eavesdropper_detection_tendsto` |
| §5.2.1 Lattice-based cryptography (`main.tex:746-762`) | `PostQuantum.lean` | `svp_exists_shortest_vector`, `svp_approx_of_lll_reduced`, `gapSVP_decide_of_svp` |
| §5.2.2 Multivariate-based cryptography — UOV (`main.tex:763-765`) | `PostQuantum.lean` | `uov_publicMap_vanishes_on_oil`, `uov_signing_linear_system`, `uov_three_to_one_ratio` |
| §5.2.3 Hash-based signatures — Lamport & Merkle (`main.tex:766-788`) | `PostQuantum.lean` | `lamport_verify_sign`, `lamport_one_time_eufcma`, `merkle_verify_path`, `merkle_position_binding`, `lamportPrivateKeyBits`, `lamportPublicKeyBits`, `lamportSignatureBits`, `lamportPrivateKeyBits_eq`, `lamportPublicKeyBits_eq`, `lamportSignatureBits_eq`, `lamportPrivateKeyBits_128`, `lamport_half_key_revealed`, `lamport_forgery_implies_collision_or_preimage` |
| §5.2.4 Code-based cryptography — Goppa & McEliece (`main.tex:790-797`) | `PostQuantum.lean` | `mcelieceN`, `mcelieceD`, `mcelieceT`, `mceliece_params_128`, `binaryGoppa_hammingNorm_ge`, `binaryGoppa_hammingMinDist_ge`, `binaryGoppa_gf8_distance_witness`, `permMatrix`, `mceliece_unique_decryption`, `niederreiter_unique_decryption` |

## Upstream Libraries Reused

- **`Mathlib`**: `WeierstrassCurve`, `WeierstrassCurve.Affine.Point`, `ZMod`, `orderOf`,
  `Nat.log`/`Nat.clog`, `hammingDist`/`hammingNorm`, `Orthonormal`, `Real.sqrt`/`Real.rpow`.
- **`TauCeti`**: `TauCeti.LinearCode`, `Matrix.generatedBy`, `Matrix.checkedBy`,
  `Set.hammingMinDist`.
- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.{EncScheme,otp,otp_perfectlySecret,EncScheme.perfectlySecret_keySpace_ge}`.
- **`CslibFrontier`**: `Cslib.Crypto.{RSADesc,rsaInvert_rsaEval,rsaEval_bijective_fin,OneWay,not_oneWay_of_inverse,PrimeOrderGroupFamily,CDH.discreteLog,DDH.discreteLog,birthdayFinder_success_book,SVP.exists_isSolution_one,SVP.isSolution_of_isReduced,GapSVP.isCorrect_decideOfSVP,UOV.BlockKeyMaterial,lamportScheme,lamportVerify_lamportSign,OneWayOn.oneTimeEUFCMA_lamport,merkleVerify_merklePath,merklePositionBinding_of_hashFamily}` and `Cslib.Quantum.{Qubits,bell,ket,grover,grover_success,card_sub_two_le}`.
- **`PaperLib`**: `InformationTheory.goppaCode`,
  `InformationTheory.goppaCode_sq_eq_self_of_binary_squarefree`,
  `InformationTheory.alternantCode_eq_subfieldSubcode_grsCode`,
  `TauCeti.hammingMinDist_grsCode`, `InformationTheory.gf8_goppaPoly_ne_zero`.

## Formalization Notes

1. **Shor's factoring expression (`main.tex:606, 609`, `arXiv:1804.00200`)**: Section 4.1 illustrates
   Shor's algorithm on `n = 15, x = 2, f = 4` with the formula `P = x^{f/2} - 1` (which happens to
   evaluate directly to `3 ∣ 15`) and remarks that if the result is not prime one repeats with
   different `f` values. In general, the multiplicative order `f` is uniquely determined by `(x, n)`,
   and `x^{f/2} - 1` need not divide `n` without taking `gcd (·, n)`. The concrete witness
   `Papers.arxiv_1804_00200.shor_formula_without_gcd_counterexample` verifies that for `n = 15`
   and `x = 7` (satisfying `1 < x < n - 1` and `gcd 7 15 = 1`), the exact period is `f = 4`, yet
   `7^(4/2) - 1 = 48` does not divide `15`, whereas `gcd (7^2 - 1, 15) = 3` and
   `gcd (7^2 + 1, 15) = 5` recover both prime factors. The full classical reduction is proved in
   `Papers.arxiv_1804_00200.shor_order_splitting`.
2. **Quoted query count for 56-bit DES (`main.tex:616`, `arXiv:1804.00200`)**: Section 4.2 quotes
   Bone and Castro (1997) as stating that Grover's algorithm needs "only 185 searches" to recover a
   56-bit DES key. For a 56-bit key space `N = 2^56`, `√N = 2^28 = 268,435,456`
   (`Papers.arxiv_1804_00200.des56_grover_exact_sqrt`). Furthermore,
   `Papers.arxiv_1804_00200.des56_grover_query_lower_bound_refutes_185` applies the BBBV quantum
   search lower bound (`Cslib.Quantum.card_sub_two_le`) directly to `N = 2^56`, proving that no
   quantum search algorithm making `T ≤ 22,369,621` oracle queries (in particular `T = 185`) can
   succeed with probability at least `2 / 3` on every 56-bit key.
3. **McEliece parameter rounding and dual/primal formulations (`main.tex:792-795`, `arXiv:1804.00200`)**:
   At security parameter `b = 128`, the formulas `n = 4b lg b`, `d = lg n`, `t = 0.5 n / d` produce
   `n = 3584` and non-integer `log₂ 3584 ≈ 11.807` and `0.5 * 3584 / 12 ≈ 149.333`; the paper's
   worked values `(3584, 12, 149)` correspond to integer ceiling `d = ⌈log₂ n⌉ = 12` and floor
   `t = ⌊n / (2d)⌋ = 149` (`Papers.arxiv_1804_00200.mceliece_params_128`). In `main.tex:795`,
   the description combines weight-`t` message multiplication by a `(dt) × n` binary matrix `K`
   (the dual Niederreiter formulation) with scrambling a generator matrix by two invertible
   matrices (the primal McEliece formulation). Both formulations are formalized with full unique
   `t`-error decodability proofs (`mceliece_unique_decryption` and `niederreiter_unique_decryption`),
   together with the `2t + 1` minimum-distance theorem for binary squarefree Goppa codes
   (`binaryGoppa_hammingNorm_ge`, `binaryGoppa_hammingMinDist_ge`).
