# Formalization of "On a Theorem of Kyureghyan and Pott" (`arXiv:1810.02599`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Minglong Qi and Shenwu Xiong (*spelled "Shengwu Xiong" in `main.tex`*),
*"On a Theorem of Kyureghyan and Pott"* (`arXiv:1810.02599`), proved unconditionally under standard
Lean axioms with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *On a Theorem of Kyureghyan and Pott*
- **Author(s)**: Minglong Qi, Shenwu Xiong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1810.02599 (`arXiv:1810.02599v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Layout

The paper analyzes the linear feedback polynomial and linear complexity of the binary
Sidel'nikov–Lempel–Cohn–Eastman (SLCE) sequence $S_q$ of period $q - 1$ over $\mathbb{F}_2$
associated with a finite field $\mathbb{F}_q$ ($q$ an odd prime power) and a primitive element
$\alpha \in \mathbb{F}_q$. It exhibits concrete counterexamples ($q = 49$ and
$q \in \{193, 769, 12289\}$) refuting Corollary 4 and Theorem 2 of Kyureghyan and Pott (*Designs,
Codes and Cryptography* 29, 2003, 149–164), explains that the error stems from replacing the
negation of Lemma 5's condition by a non-equivalent condition over $\langle \alpha^r \rangle$, and
establishes corrected versions (Corollary 2 and Theorem 1).

All declarations live strictly in `namespace Papers.arxiv_1810_02599` and build directly on
canonical `Mathlib` carriers (`Field`, `Fintype`, `ZMod 2`, `Polynomial (ZMod 2)`,
`IsPrimitiveRoot`, `quadraticChar`, `Function.Periodic`, `Submonoid.powers`, `EuclideanDomain.gcd`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1810_02599.lean` | Thin root umbrella re-exporting all submodules |
| `Papers/arxiv_1810_02599/Defs.lean` | Binary polynomial utilities, LFSR definitions and Eqs. (1)–(2), cyclotomic classes/numbers, `IsProperRep`, `jacobsthalI`/`jacobsthalH`, SLCE sequence/poly/GCD/feedback/complexity, and `foldedPoly` ($S_2(x)$) |
| `Papers/arxiv_1810_02599/QuadCharSums.lean` | Quadratic character sum identities, order-$d$ coset negation counts `cosetNegCount`, and pure-integer Brahmagupta/proper-representation uniqueness |
| `Papers/arxiv_1810_02599/Zeta12Jacobi.lean` | Cyclotomic ring $\mathbb{Z}[\zeta_{12}]$ (`Zeta12Int`) and norm/splitting identities for Jacobi sums |
| `Papers/arxiv_1810_02599/QuarticJacobi.lean` | Quartic Jacobi sums, Lucas non-divisibility, and exact order-4 coset counts (`quartic_coset_counts_of_mod_eight`) |
| `Papers/arxiv_1810_02599/DuodecicJacobi.lean` | Cubic, sextic, and duodecic Jacobi sums for primes $q = 1 + 3 \cdot 4^m$ ($m \ge 3$) (`duodecic_data_of_prime_three_four_pow`) |
| `Papers/arxiv_1810_02599/MainResults.lean` | Lemma 1(a)–(b), Lemma 2 (with $S_2(x) = 0$ equivalence), `kpCor4Condition_always_holds`, Corollary 2, Theorem 1 (sharp, exact-division, and division-free forms), and unconditional joint non-vacuity witnesses (`theorem1_witness_k2`, `theorem1_witness_k5_odd`) |
| `Papers/arxiv_1810_02599/Counterexamples.lean` | Universal Counterexamples 1 ($q = 49$) and 2 ($q \in \{193, 769, 12289\}$) with existence witnesses, refutations `not_kpCor4Condition_iff_negLemma2Condition`, `not_corollary1_kp`, and `not_theorem2_kp`, plus disproofs of the literal $I_3(1) = 0$ typo (`jacobsthalI_three_one_ne_zero_of_even_quot`, `jacobsthalI_three_one_counterexamples_disproof`) |

## Correspondence & Fidelity Table

Every compiled mathematical definition, equation, lemma, corollary, counterexample, and theorem in
`main.tex` (`arXiv:1810.02599`) maps 1:1 to public declarations in
`namespace Papers.arxiv_1810_02599`:

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| §1 LFSR, Eqs. (1)–(2) (`main.tex:210-230`) | `periodPoly`, `IsFeedbackPoly`, `linearComplexity`, `linearFeedbackPoly`, `isFeedbackPoly_linearFeedbackPoly`, `linearComplexity_eq_sub_natDegree_gcd`, `eq_linearFeedbackPoly_of_isFeedbackPoly_minimal` | Source: $N$-periodic sequence $S$ over $\mathbb{F}_q$ ($N > 0$); Lean specializes Eqs. (1)–(2) proofs to binary sequences `s : ℕ → ZMod 2` (`hN : 0 < N`, `hper : Function.Periodic s N`, matching the paper's binary SLCE setting). | Matches Eqs. (1)–(2): `linearFeedbackPoly s N = (X^N + 1) / gcd(X^N + 1, periodPoly s N)` is the unique minimal-degree feedback polynomial, and `linearComplexity s N = N - (gcd (X^N + 1) (periodPoly s N)).natDegree`. | `Polynomial (ZMod 2)`, `Function.Periodic`, `EuclideanDomain.gcd`, `sInf` | Minimal-degree LFSR characterization proved from scratch; totalized `0` sequence and `natDegree` edge cases guarded; all typeclasses infer cleanly. | `FAITHFUL` |
| §1 Cyclotomic classes & numbers (`main.tex:232-244`) | `cyclotomicClass`, `cyclotomicNumber`, `card_cyclotomicClass`, `biUnion_cyclotomicClass_eq_erase_zero` | Source: $q = df + 1$, $\alpha$ primitive in $\mathbb{F}_q$; Lean: `[Field F] [Fintype F] [DecidableEq F]`, `IsPrimitiveRoot α (Fintype.card F - 1)`, `Fintype.card F = d * f + 1`. | Matches $C_i^d = \{\alpha^{kd+i} \mid 0 \le k \le f - 1\}$, $\lvert C_i^d \rvert = f$, $\mathbb{F}_q^* = \bigcup_{i=0}^{d-1} C_i^d$, and $(l, m)_d = \lvert (C_l^d + 1) \cap C_m^d \rvert$. | `Finset.image`, `Finset.range`, `IsPrimitiveRoot` | Exact finite-field partition verified on canonical `Finset` carriers with `0 < d`, `0 < f` derived from `Fintype.one_lt_card`. | `FAITHFUL` |
| §1 Proper representation (`main.tex:246-247`) | `IsProperRep`, `isProperRep_iff`, `IsProperRep.mod_four_eq_one`, `IsProperRep.even_y_of_mod_eight`, `isProperRep_unique_prime_pow` | Source: $q = x^2 + 4y^2$, $\gcd(x, q) = 1$, $x \equiv 1 \pmod 4$ (for prime power $q = p^m$, $p \equiv 1 \pmod 4$). Lean: `IsProperRep q x y` matches the exact three conditions. | Uniqueness up to sign of $y$ (`isProperRep_unique_prime_pow`) and parity consequences proved for all prime powers $q = p^m$ ($p$ odd prime, $m \ge 1$). | `IsCoprime x (q : ℤ)`, `Int.ModEq` | Matches source definition literally; inhabited on $q \in \{13, 97, 193, 769, 12289\}$. | `FAITHFUL` |
| §1 Quadratic character, Jacobsthal sums, SLCE sequence (`main.tex:249-286`) | `jacobsthalI`, `jacobsthalH`, `slceSeq`, `slcePoly`, `slceGcd`, `slceFeedbackPoly`, `slceLinearComplexity`, `slceFeedbackPoly_eq_linearFeedbackPoly`, `slceLinearComplexity_eq_linearComplexity` | Source: $\eta$ quadratic character on $\mathbb{F}_q$, $I_n(a) = \sum_{c \in \mathbb{F}_q^*} \eta(c^n + a)$, $H_n(a) = \sum_{c \in \mathbb{F}_q^*} \eta(c)\eta(c^n + a)$, $s_i = 1$ iff $\eta(\alpha^i + 1) = -1$. Lean uses Mathlib's `quadraticChar F` directly. | Exact 1:1 definitions and verification that `slceFeedbackPoly α` and `slceLinearComplexity α` coincide with `linearFeedbackPoly (slceSeq α) (q - 1)` and `linearComplexity (slceSeq α) (q - 1)`. | `quadraticChar`, `Finset.erase`, `Polynomial (ZMod 2)` | Canonical Mathlib `quadraticChar` reused directly; `(q - 1)`-periodicity proved unconditionally via `periodic_slceSeq`. | `FAITHFUL` |
| Lemma 1(a) (`main.tex:293-296`) | `lemma1_part_a` | Source: $q \equiv 5 \pmod 8$, $\alpha$ primitive in $\mathbb{F}_q$. Lean: `[Field F] [Fintype F] [DecidableEq F]`, `hα : IsPrimitiveRoot α (Fintype.card F - 1)`, `hq8 : Fintype.card F % 8 = 5`. | Exact match: `(X + 1) ∣ slceGcd α ∧ ¬ (X + 1) ^ 2 ∣ slceGcd α` over `(ZMod 2)[X]`. | `slceGcd`, `Polynomial (ZMod 2)` | Jointly inhabited on `ZMod 13` (`theorem1_witness_k2`); zero extra hypotheses; proved via folded polynomial $S_2(x)$ mod $x^2 + 1$. | `FAITHFUL` |
| Lemma 1(b) (`main.tex:297`) | `lemma1_part_b`, `lemma1_part_b_dvd`, `lemma1_part_b_not_dvd_pow_three` | Source: $q - 1 = 8f \equiv 0 \pmod 8$, proper representation $q = x^2 + 4y^2$, $f + y/2$ odd. Lean: `hα`, `hq : Fintype.card F = 8 * f + 1`, `IsProperRep (Fintype.card F) x y`, `Odd ((f : ℤ) + y / 2)`. | `lemma1_part_b` matches literally (`(X + 1) ^ 2 ∣ slceGcd α` and `¬ (X + 1) ^ 4 ∣ slceGcd α`); `lemma1_part_b_not_dvd_pow_three` proves the sharper `¬ (X + 1) ^ 3 ∣ slceGcd α`. | `slceGcd`, `IsProperRep`, `quartic_coset_counts_of_mod_eight` | Jointly inhabited on `ZMod 97` (`theorem1_witness_k5_odd`); `y` even proved via `IsProperRep.even_y_of_mod_eight`, so integer division `y / 2` is exact. | `FAITHFUL` |
| Lemma 2 & $S_2(x)$ (`main.tex:302-325`) | `foldedPoly`, `geomPoly_dvd_slceGcd_iff_foldedPoly_eq_zero`, `lemma2` | Source: $q = df + 1$, $d$ odd, $4 \mid f$, $\alpha$ primitive. Lean: exact same four hypotheses (`hα`, `hq`, `hdodd : Odd d`, `hf4 : 4 ∣ f`). | Exact match: `geomPoly d ∣ slceGcd α ↔ foldedPoly α d f = 0 ↔ (I_d(1) ≡ -d [ZMOD 4] ∧ ∀ 1 ≤ t ≤ d - 1, I_d((α^t)⁻¹) ≡ 0 [ZMOD 4])`. | `geomPoly`, `foldedPoly`, `slceGcd`, `jacobsthalI` | Jointly inhabited on `ZMod 13`, `F49`, `ZMod 97`, `ZMod 193`; zero extra binders; uses exact `Int.ModEq` over `ℤ`. | `FAITHFUL` |
| Eq. (6), Eq. (7), & Refutation of Corollary 1 (`main.tex:327-352`) | `negLemma2Condition`, `kpCor4Condition`, `not_geomPoly_dvd_slceGcd_iff_negLemma2Condition`, `kpCor4Condition_always_holds`, `not_kpCor4Condition_iff_negLemma2Condition`, `not_corollary1_kp` | Source: negates Lemma 2 (`negLemma2Condition`), states Kyureghyan–Pott's Eq. (7) (`kpCor4Condition`), and asserts Eq. (7) is not equivalent to Eq. (6) and Corollary 1 (KP Corollary 4) is false. Lean states exact predicates and universal negations. | Proves `¬ geomPoly d ∣ slceGcd α ↔ negLemma2Condition α d`, explains unconditionally why `kpCor4Condition α r` always holds for $q = 2^k r + 1$ ($k \ge 2$, $r$ odd), and formally refutes both `kpCor4Condition ↔ negLemma2Condition` and Corollary 1. | `Submonoid.powers`, `jacobsthalI`, `slceGcd` | Explicit witnesses in $\mathbb{F}_{49}$ and $\mathbb{F}_{193}$; zero hidden assumptions. | `FAITHFUL` |
| Counterexample 1 (`main.tex:353-365`) | `counterexample1`, `counterexample1_exists`, `jacobsthalI_three_one_ne_zero_of_even_quot`, `jacobsthalI_three_one_counterexamples_disproof` | Source: $q = 2^4 \cdot 3 + 1 = 7^2 = 49$, $\alpha$ primitive in $\mathbb{F}_{49}$. Lean quantifies universally over *all* `[Field F] [Fintype F] [DecidableEq F]` with `Fintype.card F = 49` and *all* primitive elements `α` (plus unconditional existence `counterexample1_exists`). | Repairs the literal typo $I_3(1) = 0$ at `main.tex:358` to the exact value $I_3(1) = -3$ (disproved by `jacobsthalI_three_one_counterexamples_disproof`), and proves all remaining claims verbatim: $(I_3(\beta)+3) \bmod 4 \in \{0, 2\}$ on $\langle\alpha^3\rangle$ (witnessed $= 2$ at $\alpha^3$), $I_3(\beta) \equiv 0 \pmod 4$ outside, `kpCor4Condition α 3`, `¬ negLemma2Condition α 3`, and `slceGcd α = (X + 1)^6 * (X^2 + X + 1)^2`. | `jacobsthalI`, `Submonoid.powers`, `slceGcd`, `slceGcd_pow_of_coprime_three_two_pow` | Disproof of literal $I_3(1) = 0$ proved under standard Lean axioms; field isomorphism and primitive-element invariance proved so result holds for every model of $\mathbb{F}_{49}$. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Counterexample 2 (`main.tex:366-376`) | `counterexample2`, `counterexample2_exists`, `jacobsthalI_three_one_counterexamples_disproof` | Source: $q \in \{193 = 2^6 \cdot 3 + 1, 769 = 2^8 \cdot 3 + 1, 12289 = 2^{12} \cdot 3 + 1\}$, $\alpha$ primitive in $\mathbb{F}_q$. Lean quantifies universally over *all* finite fields of those three cardinalities and *all* primitive elements (plus unconditional existence `counterexample2_exists`). | Repairs the literal typo $I_3(1) = 0$ at `main.tex:370` to $I_3(1) = -3$, and proves all remaining claims verbatim via unified duodecic Jacobi sums (`duodecic_data_of_prime_three_four_pow`): $(I_3(\beta)+3) \bmod 4 \in \{0, 2\}$ on $\langle\alpha^3\rangle$, $I_3(\beta) \equiv 0 \pmod 4$ outside, `kpCor4Condition α 3`, `¬ negLemma2Condition α 3`, and `slceGcd α = (X + 1)^2 * (X^2 + X + 1)^2`. | `jacobsthalI`, `Submonoid.powers`, `slceGcd`, `duodecic_data_of_prime_three_four_pow` | Disproof of literal $I_3(1) = 0$ proved under standard Lean axioms; Proth primality of 193, 769, 12289 proved unconditionally without external axioms. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Corollary 2 (`main.tex:380-404`) | `corollary2`, `corollary2_sharp` | Source: $q = 2^k r + 1$, $k \ge 2$, $r$ odd prime, $2$ primitive root mod $r$, $\alpha$ primitive in $\mathbb{F}_q$. Lean: exact same hypotheses (`hα`, `hk : 2 ≤ k`, `hr : r.Prime`, `hrodd : Odd r`, `hprim : IsPrimitiveRoot (2 : ZMod r) (r - 1)`, `hq`). | Exact match (`corollary2`): `(∃ i, 1 ≤ i ∧ slceGcd α = (X + 1)^i) ↔ negLemma2Condition α r`, with the minor printed typo `d - 1` at `main.tex:389` corrected to `r - 1`; `corollary2_sharp` also includes `i ≤ 2^k` from the proof (`main.tex:402`). | `slceGcd`, `negLemma2Condition`, `irreducible_geomPoly_of_isPrimitiveRoot_two` | Jointly inhabited on `ZMod 13` and `ZMod 97`; irreducibility of $g(x) = \sum_{j=0}^{r-1} x^j$ over $\mathbb{F}_2$ proved directly from `IsPrimitiveRoot (2 : ZMod r) (r - 1)`. | `FAITHFUL` |
| Refutation of KP Theorem 2 (`main.tex:288, 406`) | `not_theorem2_kp` | Source: claims Theorem 2 of [4] (Theorem 1 with Eq. (7) in place of Eq. (6)) is false. Lean: negates the universally quantified statement including `1 ≤ k` and `IsProperRep`. | Formally refuted using `ZMod 193` ($193 = 2^6 \cdot 3 + 1 = (-7)^2 + 4 \cdot 6^2$) via `counterexample2` and `theorem1`. | `slceFeedbackPoly`, `kpCor4Condition`, `IsProperRep` | Concrete refutation verified under standard Lean axioms; zero extra hypotheses. | `FAITHFUL` |
| Theorem 1 (`main.tex:408-427`) | `theorem1`, `theorem1_sharp`, `theorem1_mul`, `theorem1_witness_k2`, `theorem1_witness_k5_odd` | Source: $q = 2^k r + 1$, $k \ge 1$, $r$ odd prime, proper representation $q = x^2 + 4y^2$, $2$ primitive root mod $r$, $\alpha$ primitive. Lean drops the redundant `1 ≤ k` binder because `IsProperRep` ($q \equiv 1 \pmod 4$) and `Odd r` already imply $k \ge 2$ (strict generalization). | Matches source verbatim (`theorem1`): `(if k = 2 then slceFeedbackPoly α = (X^(q-1) + 1) / (X + 1) else ∃ i, 2 ≤ i ∧ i ≤ 2^k ∧ (Odd ((2^(k-2)*r + y)/2) → i ≤ 4) ∧ slceFeedbackPoly α = (X^(q-1) + 1) / (X + 1)^i) ↔ negLemma2Condition α r`; `theorem1_sharp` sharpens `i ≤ 4` to `i = 2`; `theorem1_mul` gives the division-free form. | `slceFeedbackPoly`, `IsProperRep`, `negLemma2Condition`, `lemma1_part_a`, `lemma1_part_b`, `corollary2_sharp` | Jointly inhabited in both branches: $k = 2$ on `ZMod 13` (`theorem1_witness_k2`) and $k = 5$ with odd $(2^{k-2}r + y)/2 = 13$ on `ZMod 97` (`theorem1_witness_k5_odd`); integer division `(2^(k-2)*r + y)/2` is exact because `y` is even whenever $k \ge 3$. | `GENERALIZES` |

## Formalization Notes

1. **Value of $I_3(1)$ in Counterexamples 1 and 2 (`main.tex:358, 370` in `arXiv:1810.02599`)**:
   Both Counterexample 1 ($q = 49$, `main.tex:358`) and Counterexample 2
   ($q \in \{193, 769, 12289\}$, `main.tex:370`) display the literal equality $I_3(1) = 0$.
   Under the standing hypotheses ($q = 3f + 1$ with $f$ even), however, $I_3(1)$ is always odd and
   therefore never $0$:
   - `Papers.arxiv_1810_02599.jacobsthalI_three_one_ne_zero_of_even_quot` proves
     `jacobsthalI 3 (1 : F) ≠ 0` for every finite field of cardinality $q = 3f + 1$ with $f$ even.
   - `Papers.arxiv_1810_02599.jacobsthalI_three_one_counterexamples_disproof` proves
     `jacobsthalI 3 (1 : F) = -3 ∧ jacobsthalI 3 (1 : F) ≠ 0` for every finite field of cardinality
     $q \in \{49, 193, 769, 12289\}$.

   Evidently $(I_3(1) + 3) \bmod 4 = 0$ (i.e., $I_3(1) \equiv -3 \pmod 4$, matching the very next
   displayed line $(I_3(\beta) + 3) \bmod 4 \in \{0, 2\}$ and Lemma 2's hypothesis
   $I_3(1) \equiv -3 \pmod 4$) was intended. With the exact value $I_3(1) = -3$, every remaining
   claim of Counterexamples 1 and 2, the GCD factorizations $(x + 1)^6(x^2 + x + 1)^2$ and
   $(x + 1)^2(x^2 + x + 1)^2$, and the refutations of Kyureghyan–Pott's Corollary 4 and Theorem 2
   hold unconditionally (`counterexample1`, `counterexample2`, `not_corollary1_kp`,
   `not_theorem2_kp`).

2. **Index bound symbol in Corollary 2 (`main.tex:389` in `arXiv:1810.02599`)**:
   Line 389 of `main.tex` prints $1 \le t \le d - 1$ (retaining the letter $d$ from Lemma 2)
   instead of $1 \le t \le r - 1$ (as written in Theorem 1 at `main.tex:420`). Our formalization
   uses `r - 1` via `negLemma2Condition α r`.

3. **Author name spelling**:
   The arXiv metadata and `formalization.yaml` list the second author as *Shenwu Xiong*, whereas
   `main.tex:174, 178` prints *Shengwu Xiong*. The `## Source & Attribution` section and file
   headers follow the arXiv metadata spelling.
