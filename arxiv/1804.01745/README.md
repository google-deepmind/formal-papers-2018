# Proof of a Conjecture of Wiegold

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Skutin's preprint *Proof of a Conjecture of Wiegold* (`arXiv:1804.01745v1`).

## Source & Attribution

- **Title**: *Proof of a Conjecture of Wiegold*
- **Author(s)**: Alexander Skutin
- **Copyright**: Copyright © 2018 Alexander Skutin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.01745 (`arXiv:1804.01745v1`); arXiv math.GR (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, remark, and theorem in `main.tex` (`arXiv:1804.01745v1`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or open-conjecture assumptions. All declarations live inside `namespace Papers.arxiv_1804_01745`.

Let $p$ be a prime and $G$ a finite $p$-group (`[Group G] [Finite G] (hG : IsPGroup p G)`) with derived subgroup $G' = [G, G]$ (`commutator G`). The breadth $b(x)$ of $x \in G$ is defined by $[G : C_G(x)] = p^{b(x)}$ (`breadth p x`), and the relative breadth $b_H(g)$ with respect to a subgroup $H \le G$ is defined by $[H : C_H(g)] = p^{b_H(g)}$ (`relBreadth p H g`).

- **Wiegold's Conjecture (Theorem 1.1)**: If $|G'| > p^{n(n-1)/2}$ for $n \in \mathbb{N}$, then the elements of breadth at least $n$ generate $G$ (`closure_breadth_ge_eq_top`), recovering Vaughan-Lee's existence theorem (`exists_breadth_ge`) as an immediate corollary.
- **Two-Subgroup Non-Covering Theorems (Theorems 1.2 and 1.3)**: If $|G'| > p^{n(n-1)/2}$, then $\{x \in G \mid b(x) \ge n\}$ cannot be covered by two proper subgroups when $p \ne 2$ (`not_covered_by_two_proper_subgroups_of_ne_two`), nor when $p = 2$ if at least one of the two subgroups has index at least $4$ (`not_covered_by_two_proper_subgroups_of_two_group`).
- **Inductive Commutator Bound & Generalizations (Theorems 2.1, 2.2, and 2.3)**: If $n \le k + 1$ are integers, $\{x \in G \mid b(x) \ge n\}$ is covered by two (or more generally $p$) proper subgroups of $G$, and $\{x \in G \mid b(x) \le k\}$ generates $G$, then $\log_p |G'| \le \frac{(n-1)(n-2)}{2} + k$ (`log_card_commutator_le_of_two_subgroup_cover`, `log_card_commutator_le_of_prime_subgroup_cover`). Consequently, when $|G'| > p^{n(n-1)/2}$, the set $\{x \in G \mid b(x) \ge n\}$ cannot be covered by $p - 1$ proper subgroups (`not_covered_by_pred_prime_proper_subgroups`), nor by $p$ proper subgroups at least one of which has index at least $p^2$ (`not_covered_by_prime_proper_subgroups_with_sq_index`).
- **Concrete Non-Vacuity & Sharpness Witnesses**: Instantiated at $n = 2$ on the order-$p^6$ product `TauCeti.HeisenbergGroup (ZMod p) × TauCeti.HeisenbergGroup (ZMod p)` (`|G'| = p^2 > p^1`) for all primes $p$, and at $p = 2, n = 2, k = 2$ on `DihedralGroup 8` (`|G| = 16`, `|G'| = 4 > 2^1`), demonstrating sharpness of $p \ne 2$ in Theorem 1.2, sharpness of the index-$4$ condition in Theorem 1.3, and exact attainment of $\log_2 |G'| = \frac{(n-1)(n-2)}{2} + k = 2$ in Theorem 2.1.

## Module Structure

| Module | Source Coverage (`main.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1804_01745/Breadth.lean` | §1 (line 36), §2 (lines 66–105, 125–130), Lemmas 2.1, 2.2, 2.3 | `breadth`, `relBreadth`, commutator bound for index-$p$ subgroups (Lemma 2.1), centralizer-index bound $[G : Z(G)] \le p^2 \implies \log_p \lvert G'\rvert \le 1$ (Lemma 2.2), $p$-group proper-subgroup covering theorems and three-subgroup cover characterization (Lemma 2.3), relative-commutator centralizer `relCommCentralizer`, and maximal-subgroup selection helpers. |
| `Papers/arxiv_1804_01745/WiegoldConjecture.lean` | §1 (Theorems 1.1, 1.2, 1.3), §2 (Theorem 2.1, Remark 2.1, Theorems 2.2, 2.3) | Inductive commutator-order bounds for $p$-subgroup and two-subgroup covers, Theorems 2.2, 2.3, 1.2, 1.3, Wiegold's conjecture (Theorem 1.1), Vaughan-Lee's theorem, and concrete witnesses on Heisenberg products and `DihedralGroup 8`. |
