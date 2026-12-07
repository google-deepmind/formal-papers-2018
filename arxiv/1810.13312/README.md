# What is the Probability that Two Elements of a Finite Ring Have Product Zero? (`arXiv:1810.13312v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sanhan M. S. Khasraw, *What is the probability that two elements of a finite ring have product zero?* (`arXiv:1810.13312v1`, `main.tex`).

## Formalization Notes

All formalizable definitions, theorems, and corollaries in Sanhan M. S. Khasraw, *What is the probability that two elements of a finite ring have product zero?* (`arXiv:1810.13312v1`, `main.tex`) hold under the paper's stated hypotheses without mathematical repairs. For traceability, one minor typographical detail in the compiled LaTeX source is noted:

- **Section 3, Corollary 3.2 (`main.tex`, line 177)**: In the displayed product formula
  $$P(\mathbb{Z}_n) = \prod_{i=1}^{r} \frac{(k_i + 1)p_i - k_i}{p^{k_i + 1}},$$
  the subscript `i` is omitted from the denominator base `p^{k_i + 1}`, where `p_i^{k_i + 1}` is intended (matching the proof $\prod_{i=1}^{r} P(\mathbb{Z}_{p_i^{k_i}})$ on line 180). Both `Papers.arxiv_1810_13312.ZMod.zeroProdProb_zmod` and `Papers.arxiv_1810_13312.ZMod.zeroProdProb_eq_prod_of_prod_prime_pow` in [`Papers/arxiv_1810_13312/ZMod.lean`](Papers/arxiv_1810_13312/ZMod.lean) formalize the formula with denominator $p_i^{k_i + 1}$.

## Source & Attribution

- **Title**: What is the probability that two elements of a finite ring have product zero?
- **Author**: Sanhan M. S. Khasraw (Department of Mathematics, College of Education, Salahaddin University-Erbil)
- **Source**: `arXiv:1810.13312` ([https://arxiv.org/abs/1810.13312](https://arxiv.org/abs/1810.13312)), `arXiv:1810.13312v1` (`arXiv math.RA`, publication date `2018-10-31`)
- **Copyright**: Copyright © 2018 Sanhan M. S. Khasraw (retained by the author under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization ([`Papers/arxiv_1810_13312/Defs.lean`](Papers/arxiv_1810_13312/Defs.lean), [`Papers/arxiv_1810_13312/Bounds.lean`](Papers/arxiv_1810_13312/Bounds.lean), [`Papers/arxiv_1810_13312/ZMod.lean`](Papers/arxiv_1810_13312/ZMod.lean), and `README.md`) is an AI-generated adaptation derived from `main.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Sanhan M. S. Khasraw or the licensor is implied.

## Scope

- **Complete coverage**: Every formalizable definition, theorem, and corollary across Sections 1–3 of `main.tex` is formalized under standard Lean axioms without `sorry`s, external axioms, or unproven conjectures.
- **Carriers & generality**: Built on `Mathlib`'s annihilator ideals `(Ideal.span ({x} : Set R)).annihilator`, `nonZeroDivisors R`, Chinese remainder ring isomorphisms `ZMod.equivPi` and `ZMod.prodEquivPi`, and `TauCeti.Data.ZMod.Count`. All paper declarations live in `namespace Papers.arxiv_1810_13312`. Where natural, hypotheses are slightly relaxed: `Papers.arxiv_1810_13312.Ring.zeroProdProb` and direct-product multiplicativity hold for any `MulZeroClass`, general lower/upper bounds hold for finite commutative semirings, and `Papers.arxiv_1810_13312.ZMod.zeroProdProb_prime_pow` holds for all `k : ℕ` (including `k = 0`).
- **Formalization notes**: One minor denominator subscript typo in Corollary 3.2 is documented in `## Formalization Notes` above.

## Section-to-Module Mapping

All declarations below are inside `namespace Papers.arxiv_1810_13312`.

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) & Section 2, Theorem 2.6 | Lines 79–91, 150–162 | [`Papers/arxiv_1810_13312/Defs.lean`](Papers/arxiv_1810_13312/Defs.lean) | `Ring.zeroProdPairs`, `Ring.zeroProdProb`, `Ring.swap_mem_zeroProdPairs_iff`, `Ring.zeroProdProb_pos`, `Ring.zeroProdProb_le_one`, `Ring.zeroProdProb_eq_one_iff`, `Ring.zeroProdProb_of_subsingleton`, `Ring.zeroProdProb_lt_one`, `MulEquiv.zeroProdProb_eq`, `RingEquiv.zeroProdProb_eq`, `Ring.card_zeroProdPairs_eq_sum_card_annihilator`, `Ring.card_zeroProdPairs_eq_finsum_card_annihilator`, `Ring.zeroProdProb_prod`, `Ring.zeroProdProb_pi`, `Ring.zeroProdProb_fun` |
| Section 2 (Theorem 2.1, Theorem 2.2, Corollary 2.3, Corollary 2.4, Corollary 2.5) | Lines 92–146 | [`Papers/arxiv_1810_13312/Bounds.lean`](Papers/arxiv_1810_13312/Bounds.lean) | `Ring.nonZeroZeroDivisors`, `Ring.maxZeroDivisorAnnihilatorCard`, `Ring.two_mul_card_annihilator_le_card`, `Ring.card_nonZeroZeroDivisors_add_two_le_card`, `Ring.card_zeroProdPairs_add_card_nonZeroZeroDivisors_add_one`, `Ring.le_card_zeroProdPairs`, `Ring.le_zeroProdProb`, `Ring.card_zeroProdPairs_le_of_max`, `Ring.zeroProdProb_le_of_max`, `Ring.zeroProdProb_le_of_forall_card_annihilator_le`, `Ring.zeroProdProb_le_half_add_inv_card_sq`, `Ring.zeroProdProb_le_three_fourths`, `Ring.zeroProdProb_of_isDomain`, `Ring.zeroProdProb_of_forall_card_annihilator_eq`, sharpness witnesses (`ZMod 2`, `ZMod 4`, `ZMod 2 × ZMod 2`) |
| Section 3 (Theorem 3.1, Corollary 3.2) | Lines 164–181 | [`Papers/arxiv_1810_13312/ZMod.lean`](Papers/arxiv_1810_13312/ZMod.lean) | `ZMod.card_annihilator_span_singleton`, `ZMod.card_zeroProdPairs_eq_sum_gcd`, `ZMod.card_zeroProdPairs_prime_pow`, `ZMod.zeroProdProb_prime_pow`, `ZMod.zeroProdProb_prime`, `ZMod.zeroProdProb_mul_of_coprime`, `ZMod.zeroProdProb_prod_of_pairwise_coprime`, `ZMod.zeroProdProb_zmod`, `ZMod.zeroProdProb_eq_prod_of_prod_prime_pow`, evaluations on `ZMod 4`, `ZMod 9`, `ZMod 6`, `ZMod 12` |

## Verification Commands

```bash
lake build Papers.arxiv_1810_13312.Defs Papers.arxiv_1810_13312.Bounds Papers.arxiv_1810_13312.ZMod
```
