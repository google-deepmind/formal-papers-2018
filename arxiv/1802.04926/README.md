# A Three-Player Coherent State Embezzlement Game (`arXiv:1802.04926`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A three-player coherent state embezzlement game* by Zhengfeng Ji, Debbie
Leung, and Thomas Vidick (`arXiv:1802.04926`, DOI `10.22331/q-2020-10-26-349`).

All compiled definitions, theorems, lemmas, and facts of `arXiv:1802.04926` are formalized and
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero megatheorem or custom axioms. This includes the full rigidity proofs of
the GHZ test (Theorem 3), the Magic Square game (Theorem 4), the three-player Pauli test
(Theorem 5), the completeness construction (Lemma 6), the bipartite embezzlement rank bound
(Fact 7 — with a formal counterexample to the literal `log^2(3t)` denominator when `n > 3` and the
repaired `log_2^2(nt)` bound; see `## Formalization Notes`), the soundness lower bound `2^{Ω(ε^{-c})}`
for both `P_A` and `P_B` achieved with `c = 1/4` (Lemma 8), impossibility of a perfect
finite-dimensional strategy, and the main theorem (Theorem 1).

## Source & Attribution

- **Title**: *A three-player coherent state embezzlement game*
- **Author(s)**: Zhengfeng Ji, Debbie Leung, Thomas Vidick
- **Copyright**: Copyright © 2018 Zhengfeng Ji, Debbie Leung, Thomas Vidick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1802.04926 (`arXiv:1802.04926`); DOI: https://doi.org/10.22331/q-2020-10-26-349
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_1802_04926` and are re-exported from
`Papers.arxiv_1802_04926`.

| Paper claim (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm:main`, L259–266) | `thm_main`, `game3EMB_winProb_lt_one` | `Soundness.lean` |
| Definition 2 (`def:isometry`, L335–343) | `IsMatrixIsometry`, `IsStateIsometric3`, `IsOpIsometric3₁`, `IsOpIsometric3₂`, `IsOpIsometric3₃`, `IsPOVMIsometric3₁`, `IsPOVMIsometric3₂`, `IsPOVMIsometric3₃` | `Defs.lean` |
| Theorem 3 (`thm:ghz`, L353–367) | `thm_ghz` | `GHZTest.lean` |
| Theorem 4 (`thm:ms-rigid`, L392–433) | `thm_ms_rigid` | `MagicSquareTest.lean` |
| Theorem 5 (`thm:3pauli`, L533–574) | `thm_3pauli`, `pauliTestGame_rigidity_sqrt`, `pauliTest_ms_approx_relations₁`, `pauliTest_stab_err` | `PauliTest.lean`, `PauliTestStabilizers.lean` |
| Figure 2 (`fig:game-n`, L618–685) & Eq. (14) (`eq:emb-overlap`, L734) | `game3EMB`, `game3EMB_a`, `game3EMB_b`, `game3EMB_c`, `game3EMB_d`, `card_embQuestion`, `card_pvAnswer`, `card_pabAnswer`, `embezzleState`, `leftShiftUnitary`, `eq_emb_overlap` | `Game.lean` |
| Lemma 6 (`lem:completeness`, L727–731) | `lem_completeness`, `honestEmbStrategy`, `honestEmbStrategy_winProb_a`, `honestEmbStrategy_winProb_b`, `honestEmbStrategy_winProb_c`, `honestEmbStrategy_winProb_d` | `Completeness.lean` |
| Fact 7 (`fact:emb`, L789–791) | `fact_emb_repaired`, `fact_emb_dim_le_three`, `fact_emb_literal_counterexample`, `bipartite_embezzlement_fidelity_bound`, `bipartite_embezzlement_rank_bound` | `EmbezzlementBound.lean` |
| Lemma 8 (`lem:soundness`, L795–797) | `lem_soundness`, `part_b_proj_bounds`, `part_c_z1_bound`, `soundness_part_d_embezzle`, `dim_lower_bound_of_embezzle` | `Soundness.lean`, `SoundnessParts.lean`, `SoundnessPartD.lean` |

## Module Structure

- `Papers/arxiv_1802_04926.lean` — root export module.
- `Papers/arxiv_1802_04926/Defs.lean` — three-player nonlocal games, strategies, Naimark dilation,
  Pauli/GHZ/EPR states, and isometric equivalence (`def:isometry`).
- `Papers/arxiv_1802_04926/GHZTest.lean` — self-testing rigidity of the GHZ game (`thm:ghz`).
- `Papers/arxiv_1802_04926/MagicSquareAlgebra.lean` — Magic Square algebraic relations and
  approximate anti-commutation.
- `Papers/arxiv_1802_04926/MagicSquareTest.lean` — robust rigidity of the Magic Square game
  (`thm:ms-rigid`).
- `Papers/arxiv_1802_04926/PauliTestAlgebra.lean` — stabilizer group structure and Pauli
  observables for the three-player two-qubit Pauli test.
- `Papers/arxiv_1802_04926/PauliTestStabilizers.lean` — stabilizer error bounds
  (`pauliTest_stab_err`) for the three-player Pauli test.
- `Papers/arxiv_1802_04926/PauliTest.lean` — full rigidity of the three-player Pauli test
  (`thm:3pauli` and `pauliTestGame_rigidity_sqrt`).
- `Papers/arxiv_1802_04926/EmbezzlementBound.lean` — rank-sensitive Winter continuity inequality,
  bipartite coherent embezzlement bounds, and Fact 7 analysis (`fact:emb`).
- `Papers/arxiv_1802_04926/Game.lean` — specification of `game3EMB` (`G_{3EMB}`), the embezzlement
  state `embezzleState`, `leftShiftUnitary`, and the overlap bound `eq_emb_overlap`.
- `Papers/arxiv_1802_04926/Completeness.lean` — honest strategy `honestEmbStrategy` and proof of
  Lemma 6 (`lem:completeness`).
- `Papers/arxiv_1802_04926/SoundnessAux.lean` — register swap, `IsTwoGHZAncillaProj` Schmidt-rank
  bounds, `P_V` marginal POVMs/projectors, and ideal post-measurement state identities.
- `Papers/arxiv_1802_04926/SoundnessParts.lean` — soundness reductions for Parts (b) and (c)
  (`eq:r-1`, `eq:r-2`).
- `Papers/arxiv_1802_04926/SoundnessPartD.lean` — eigenbasis-free coherent embezzlement reduction
  for Part (d) and bipartite entropic dimension lower bound across cuts `(V, A) : B` and `(V, B) : A`.
- `Papers/arxiv_1802_04926/Soundness.lean` — Part (a) lifting, assembly of Lemma 8 (`lem:soundness`),
  `game3EMB_winProb_lt_one`, and Theorem 1 (`thm:main`).

## Formalization Notes

1. **Fact 7 (`fact:emb`, `main.tex:789-791`, `arXiv:1802.04926`)**:
   In the stated inequality of Fact 7,
   $$1 - \lvert \langle \varphi \rvert \langle \Psi \rvert (U \otimes V) \lvert 0^n 0^n \rangle \lvert \Psi \rangle \rvert^2 \ge \min\Bigl\{\frac{1}{4 e^2},\, \frac{S^2}{16 \log^2(3 t)}\Bigr\},$$
   the factor $n$ is omitted inside the logarithm in the denominator $\log^2(3 t)$ when $n$ is large
   compared to $t$. Taking $t = 1$, $n = 2^{200} + 1$, $U = V = I$, $\lvert \Psi \rangle = \lvert 0 \rangle \otimes \lvert 0 \rangle$,
   and $\lvert \varphi \rangle = \sqrt{1 - \delta}\,\lvert 00 \rangle + \sqrt{\delta / (n - 1)} \sum_{k=1}^{n-1} \lvert kk \rangle$
   with $\delta = 1/100$ gives $S(\varphi_A) > 2 \ge 1$ while
   $1 - \lvert \langle \varphi \rvert 00 \rangle \rvert^2 = 1/100 < \min\{1 / (4 e^2),\, S^2 / (16 \log^2 3)\}$
   (for both $\log_2$ and $\ln$). This literal counterexample is formally proved in
   `Papers.arxiv_1802_04926.fact_emb_literal_counterexample` (`EmbezzlementBound.lean`) under
   standard Lean axioms.

   - **Repaired bound (`fact_emb_repaired`)**: Replacing $\log^2(3 t)$ by $\log_2^2(n t)$ (or, more
     generally, $\log_2^2(r)$ where $r$ is an upper bound on the Schmidt rank of the target state,
     as in `bipartite_embezzlement_fidelity_bound` and `bipartite_embezzlement_rank_bound`) holds
     unconditionally for all $n, t \ge 1$.
   - **Original regime (`fact_emb_dim_le_three`)**: The literal $\log_2^2(3 t)$ bound is also proved
     when $n \le 3$ (the paper applies Fact 7 exclusively to embezzling a single EPR pair, $n = 2$,
     so all downstream arguments in Lemma 8 and Theorem 1 are unaffected).
