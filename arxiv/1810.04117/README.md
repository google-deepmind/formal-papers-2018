# Bijections Between Łukasiewicz Walks and Generalized Tandem Walks (`arXiv:1810.04117v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Frédéric Chyzak and Karen Yeats, *"Bijections Between Łukasiewicz Walks and Generalized Tandem Walks"* (`arXiv:1810.04117v2`).

## Formalization Notes

During the formalization of Frédéric Chyzak and Karen Yeats, *"Bijections Between Łukasiewicz Walks and Generalized Tandem Walks"* (`arXiv:1810.04117v2`, source file `sixsteps.tex`), six small statement or display discrepancies were identified in the compiled LaTeX source. Each item below is accompanied by a compiling Lean witness on genuine walk/transducer objects satisfying all standing assumptions of the paper, together with the repaired Lean formalization.

### Verified Statement and Display Discrepancies

#### 1. Example 1 suffix monotonicity: `"abscissa"` vs. `"ordinate"` (Section 2, line 1244)
- **Source location**: `sixsteps.tex`, Example 1 (Section 2), line 1244.
- **Note**: Comparing positions $i \in \{6, 7, 16, 20, 23, 24\}$ (`(L1)`) against $i \in \{10, 12, 14\}$ (`(L2)`), the text states that the suffix of the quarter-plane walk starting at time $i$ *"never goes back to a lower abscissa than that of its vertex marked $i$"* (whereas this fails for $10, 12, 14$). In fact, the property concerns the **ordinate** ($y$-coordinate), not the abscissa ($x$-coordinate): at the `(L1)` time $i = 16$ (vertex $x$-coordinate $4$), vertex $19$ reaches $x$-coordinate $3 < 4$, while at the `(L2)` time $i = 10$ (vertex $x$-coordinate $3$), every suffix vertex $10 \le j \le 25$ satisfies $x \ge 3$.
- **Lean witness & repair** ([`ThreeStep.lean`](Papers/arxiv_1810_04117/ThreeStep.lean)):
  - Counterexample: `ex1_abscissa_counterexample`
  - Corrected property on ordinates: `ex1_l1_suffix_ordinate_min` and `ex1_l2_suffix_ordinate_drops`.

#### 2. Cardinality of the stack alphabet $A_p$ (Section 3.1, line 1283)
- **Source location**: `sixsteps.tex`, Section 3.1, line 1283.
- **Note**: The third bullet defines the stack alphabet $A_p = \{ a_{\ell, m} : 0 \le \ell + m \le p - 1 \}$ and prints its size as $p(p-1)/2$, even though the next sentence notes that for $p = 1$ the alphabet consists of the single letter $a_{0,0}$. The exact cardinality is $p(p+1)/2$.
- **Lean witness & repair** ([`Defs.lean`](Papers/arxiv_1810_04117/Defs.lean)):
  - Counterexamples at $p = 1, 2$: `StackLetter.card_one_ne_zero`, `StackLetter.card_two_ne_one`
  - Corrected formula: `StackLetter.card_eq`.

#### 3. Sign of $z_{\mathrm{RL}, i}^{(\bar w)}$ in the proof of Theorem 6 (Section 3.4, line 2202)
- **Source location**: `sixsteps.tex`, Proof of Theorem 6 (Section 3.4), line 2202.
- **Note**: Using $\Delta_{k\leftarrow k+1}^{(\bar w)} z = \Delta_{k\leftarrow k+1}^{(\bar w)} \zeta + \Delta_{k\leftarrow k+1}^{(\bar w)} v$ from Proposition 5 (Equation (3)) and Figure 12, the proof states that *"$z_{\mathrm{RL}, i}^{(\bar w)}$ is a sum of nonnegative terms and so is nonnegative for all $i$"*. In Section 3.2 (lines 1846–1848), however, the RL parameter evaluation subtracts the internal stack and counter terms ($\zeta_{\mathrm{RL}, i}^{(\bar w)} = -\mathrm{wt}_\ell(H_i) \le 0$ and $v_{\mathrm{RL}, i}^{(\bar w)} = -v_i \le 0$), whereas $\Delta_\tau z$ in Figure 12 takes both signs ($+p$ on `(T1)`, $+q \ge 0$ on `(T2)`/`(T5)`, and $-1$ on `(T3)`/`(T4)`/`(T6)`/`(T7)`). Summing the variations from $i$ to $n$ gives $z_{\mathrm{RL}, i}^{(\bar w)} = \zeta_{\mathrm{RL}, i}^{(\bar w)} + v_{\mathrm{RL}, i}^{(\bar w)} = -(\mathrm{wt}_\ell(H_i) + v_i) \le 0$ — the sum of two nonpositive terms. Because the full reconstructed walk ends at height $0$, its height at vertex $i$ is $-z_{\mathrm{RL}, i}^{(\bar w)} = \mathrm{wt}_\ell(H_i) + v_i \ge 0$ (and at every subsequent vertex $j \ge i$ is $-z_{\mathrm{RL}, j}^{(\bar w)} = \mathrm{wt}_\ell(H_j) + v_j \ge 0$), leaving Theorem 6 completely intact.
- **Lean witness & repair** ([`Parameters.lean`](Papers/arxiv_1810_04117/Parameters.lean)):
  - Witness on the valid 1-tandem walk `[(0, 1), (1, -1)]`: `rlTrace_z_counterexample_at_1`
  - Corrected invariants: `rlTrace_suffix_height_eq` and `rlTrace_suffix_height_nonpos`.

#### 4. Two-stack pushdown transducer for $p = 1$ (Section 5, lines 2448 and 2475–2496)
- **Source location**: `sixsteps.tex`, Section 5, lines 2448 and 2475–2496.
- **Discrepancies**:
  1. **Accepting configuration set** (line 2448): The tuple specifies $K = F \times \{\epsilon\} \times \{\epsilon\}$, whereas line 2471 explicitly observes that neither stack ever becomes empty from the initial configuration $i = (q, o, o)$ because every rule preserves the bottom marker $o$. With $K = F \times \{\epsilon\} \times \{\epsilon\}$ the language is empty; the intended accepting set is $K = F \times \{o\} \times \{o\}$.
  2. **Order of the two stacks** (lines 2475–2476 vs. lines 2484–2496): Lines 2475–2476 state that stack 1 tracks $h$ and stack 2 tracks $v$, whereas the 11 explicit rules listed in lines 2484–2496 update stack 1 according to $v$ and stack 2 according to $h$ (while the general-$p$ transducer in lines 2509–2533 keeps stack 1 as $H$ and stack 2 as $v$).
- **Lean witnesses & repairs** ([`Automata.lean`](Papers/arxiv_1810_04117/Automata.lean)):
  - Unreachability of empty stacks: `tandemTransducer_stacks_nonempty`, `tandemTransducer_paper_accept_empty`
  - Stack-order witness: `tandemTransducer_stack_order_witness`
  - Exact realization with $K = \{((), [o], [o])\}$: `tandemTransducer_simulates_phi1RunFrom`, `tandemTransducer_realizes_phi1`.

#### 5. Pass 2 output in the Eu–Fu–Hou–Hsu worked example (Section 6.2, line 2711)
- **Source location**: `sixsteps.tex`, Section 6.2, line 2711.
- **Note**: On the 0-indexed walk `[N, N, SE, N, N, SE, W, W, SE]` of Figure 16, Pass 2 matches each `SE` (`3bb`) step right-to-left with its closest preceding `0` step via the exact pairings `[(1, 2), (3, 5), (4, 8)]`: it raises the `0` step at index 1 (matched with `3bb` at index 2) and the two `0` steps at indices 3 and 4 (matched with the two `3bb` steps at indices 5 and 8), outputting `0, 1, -1, 1, 1, -1, W, W, -1`, which Pass 3 in line 2715 transforms into `0, 1, 0, 1, 1, 0, -1, -1, -1`. Line 2711 inadvertently prints `0, 1, -1, 0, 0, -1, W, W, -1` for Pass 2 (applying Pass 3 to the printed sequence would yield `0, 1, 0, 0, 0, 0, -1, -1, -1`, disagreeing with $\psi$).
- **Lean witness & repair** ([`RaisingSmall.lean`](Papers/arxiv_1810_04117/RaisingSmall.lean)):
  - Witnesses: `figRaisingEg_efhPass2Aux`, `figRaisingEg_efh_pass2_witness`, `figRaisingEg_pairings_differ`
  - General agreement theorem: `efh_eq_psi1`.

#### 6. Transitions row in Figure 23 (Section 6.4, lines 3044–3045)
- **Source location**: `sixsteps.tex`, Figure 23 (Section 6.4), lines 3044–3045.
- **Note**: In the column `"other long step with y > 0"`, the `"transitions"` row prints only `(T3)` or `(T4)` when $m < p - 1$, omitting `(T1)` and `(T2)` for north steps $(0, p)$ ($m = 0$, $x = 0$), even though the adjacent `"case"` row explicitly lists both item `(a)` and item `(c)` with $m < p$ of Figure 20.
- **Lean witness & repair** ([`RaisingTokens.lean`](Papers/arxiv_1810_04117/RaisingTokens.lean)):
  - Counterexample at $p = 1$ showing `(T2)` occurs for $(0, 1)$: `fig_x_trichotomy_up_zero_t2`
  - Full classification theorem: `fig_x_trichotomy_rl`.

### Minor Typographical Slips in Prose

The following harmless label/notation typos in Sections 2–3.1 have no impact on the formal statements or algorithms and are resolved silently in [`Transducer.lean`](Papers/arxiv_1810_04117/Transducer.lean):
- Line 965 writes `(L3)` instead of `(L1)` for the $v_L = 0$ level-step transition (`phi1Step_level_zero`).
- Line 987 writes `(3E)` instead of `(3D)` for the range `(1L)`–`(3D)` of backward transitions in Figure 3 (`psi1Step_west`).
- Line 1422 writes $\bar w_i \in \Sigma_p$ instead of $\bar w_i \in S_p$ when checking output letters of `lrStep` (output type `PTandemStep p`).

## Source & Attribution

- **Title**: *Bijections Between Łukasiewicz Walks and Generalized Tandem Walks*
- **Author(s)**: Frédéric Chyzak, Karen Yeats
- **Copyright**: Copyright © 2018 Frédéric Chyzak, Karen Yeats (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.04117v2 (`arXiv:1810.04117v2`, submitted 2018-10-09, updated 2020-02-17); arXiv math.CO (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical definitions, algorithms, lemmas, propositions, theorems, figures, and worked examples of Sections 1–6 of `sixsteps.tex` (lines 1–3331). Section 7 (`Discussion`, lines 3332–3420) consists of comparative remarks on external work and open problems with no proofs.
- **Shared Canonical Carriers**: Bridges the paper's word representations (`IsMotzkinWord`, `IsLukasiewiczWord`) directly to the canonical lattice path types `MotzkinPath` and `LukasiewiczPath` (and `Nat.motzkin` / `card_motzkinPath`) from `PaperLib.Combinatorics.Enumerative.Lukasiewicz`.
- **Source Notes**: Verified discrepancies in `sixsteps.tex` are recorded with compiling witnesses and amended theorems in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Paper Section(s) (`sixsteps.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1810_04117/Defs.lean) | §1.1 (lines 605–716), §3.1 ($A_p$, line 1283) | Alphabets (`MotzkinStep`, `TandemStep`, `YamanouchiDigit`, `SymTandemStep`, `BicolMotzkinStep`, `LukasiewiczStep`, `PTandemStep`, `StackLetter`), walk languages, `StackLetter.card_eq`, bridges to `LukasiewiczPath` and `MotzkinPath` |
| [`Transducer.lean`](Papers/arxiv_1810_04117/Transducer.lean) | §2 (lines 857–1246), §3.1 (lines 1260–1595) | Transitions `(T1)`–`(T8)` (`lrStep`, `rlStep`), partition bijection `lrStepEquiv` (Figure 9), $\Phi_p$ & $\Psi_p$ round-trip Proposition 2 (line 1577), $p = 1$ specializations $\phi$, $\psi$, and worked examples `ex1Motzkin` (Example 1), `ex5Lukasiewicz` (Example 3) |
| [`Parameters.lean`](Papers/arxiv_1810_04117/Parameters.lean) | §3.2–§3.4 (lines 1764–2267) | Abstract `WalkParam`, LR/RL traces and variations, Proposition 4 (`prop_ways_to_be_empty`), Figure 12 (`fig_variations_gen_p`), Proposition 5 (`prop_inequalities`), main bijection Theorem 6 (`pLukasiewiczEquivPTandem`) |
| [`Observations.lean`](Papers/arxiv_1810_04117/Observations.lean) | §3.4 (lines 2268–2287) | Telescoping variation sums (`lrParam_eq_sum_lrDelta`), cumulative and per-step suffix bounds `prop_observations_y_min` and `prop_observations_x_min`, and concatenation `prop_observations_concat` (Proposition 7) |
| [`ThreeStep.lean`](Papers/arxiv_1810_04117/ThreeStep.lean) | §1.3 (Figure 1), §2 (lines 857–1246) | Decidable `Fintype` instances, $(0,0)$ characterizations, bijections `motzkinEquivTandem`, `halfPlaneTandemEquivTandem`, `motzkinEquivYamanouchi`, Motzkin enumeration `card_tandemWord` / `card_yamanouchiWord`, Example 1 |
| [`SixStep.lean`](Papers/arxiv_1810_04117/SixStep.lean) | §4 (lines 2289–2406) | Doubled transitions (Figure 13), conjugation symmetries, variation table (Figure 14), `bicolMotzkinEquivSymTandem`, $2^n$ enumeration `card_symTandemWord_eq_two_pow_mul_motzkin` (Theorem 8), forget-colour and restriction maps |
| [`Automata.lean`](Papers/arxiv_1810_04117/Automata.lean) | §5 (lines 2412–2533) | `TwoStackTransducer` model, 11-rule $p=1$ transducer (`tandemTransducer_realizes_phi1`), general-$p$ transducer (`genPTransducer_realizes_phiP`), and 6-step transducer (`symTransducer_realizes_phiSym`) |
| [`RaisingGeneral.lean`](Papers/arxiv_1810_04117/RaisingGeneral.lean) | §3.1 (Figure 11), §6.4 (lines 2774–3268) | Shared LIFO parenthesis matching engine (`parenMatchLR`, `parenMatchRL`, `parenMatchLR_perm_parenMatchRL`), general-$p$ raising algorithm (`raiseGenPStep`, `raiseGenP`, Figure 20, Figure 21), augmented RL transducer (`augRlStep`, `augRlRun_eq_rlRunTo`, `ex5_augRl_vStack_trace`) |
| [`RaisingSmall.lean`](Papers/arxiv_1810_04117/RaisingSmall.lean) | §6.1–§6.2 (lines 2600–2734) | `raise3` (Figure 15), in-place characterization, noncrossing pairings, Eu–Fu–Hou–Hsu 3-pass `efh` (Figure 17), `efh_eq_psi1`, and Figure 18 (`figRaisingEg_pairings_differ`) |
| [`RaisingSym.lean`](Papers/arxiv_1810_04117/RaisingSym.lean) | §6.3 (lines 2735–2773), §6.1 (`raise3` agreement) | 6-step raising algorithm `raiseSym` (Figure 19), `raiseSym_eq_psiSym`, specialization to `raise3_eq_psi1` |
| [`RaisingTokens.lean`](Papers/arxiv_1810_04117/RaisingTokens.lean) | §6.4 (Figures 23–24, lines 3017–3268) | Upish/leftish parenthesis encodings (`upishTokens`, `leftishTokens`), prefix balance invariants, input trichotomies (`fig_x_trichotomy_*`, `fig_y_trichotomy_*`) |
| [`RaisingRL.lean`](Papers/arxiv_1810_04117/RaisingRL.lean) | §6.4 (lines 3083–3268) | Exact coupling between `augRlRunFrom` and `parenMatchRLAux` on `upishTokens` (`vStack`, `vPoppedAt`) and `leftishTokens` (`hStackCloses`, `(T5)`, `(T6)`, `(T7)`) |
| [`RaisingLR.lean`](Papers/arxiv_1810_04117/RaisingLR.lean) | §6.4 (lines 3017–3268) | Structural LR parenthesis invariants (`upishTokens_lr_spec`, `leftishTokens_lr_spec`) and forward trace invariant `raiseGenPRun_lr_inv` |
| [`RaisingEquiv.lean`](Papers/arxiv_1810_04117/RaisingEquiv.lean) | §6.4 (lines 2927, 2990–2994, 3117–3331) | Lemma 11 (`lem_upish`), Lemma 12 (`lem_leftish`), main raising equivalence Theorem 13 (`raising_eq_psiP`), concatenation converse of Proposition 7 (`prop_observations_concat_iff`, line 3330), and intermediate prefix monotonicity (`fig_raising_prefixes_mono`, Figure 22) |
