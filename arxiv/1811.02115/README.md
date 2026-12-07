# Examples of Defining Groups by Finite Automata (`arXiv:1811.02115v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victoriia Korchemna, *Examples of defining groups by finite automata* (`arXiv:1811.02115v1`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered when formalizing Victoriia Korchemna, *Examples of defining groups by finite automata*, `arXiv:1811.02115v1` (2018-11-03, `DefGroupsByAutomata.tex`).

Throughout Section 1 (`DefGroupsByAutomata.tex`, line 24), alphabets $X$ are finite sets with $|X| > 1$, and automata defining groups are finite invertible automata. All counterexamples below are constructed on finite invertible Mealy automata over finite alphabets with $|X| > 1$ (specifically the 2-state binary adding machine over $\{0, 1\}$ from Section 1.3 and the 4-state automaton `automatonABC` over $\{1, 2, 3\}$ from Section 2), satisfying every standing and local assumption of `arXiv:1811.02115v1`.

---

### 1. Section 4 (`DefGroupsByAutomata.tex`, lines 284–295): Inactive-Step Transition in the Direct-Square Automaton $B$

#### Compiled source statement (`arXiv:1811.02115v1`)

Given a finite invertible automaton $A$ over an alphabet $X$ ($|X| = d > 1$) with states $q_1, \dots, q_n$ satisfying the wreath recursion $q_i = \pi_i(q_{N(i,1)}, \dots, q_{N(i,d)})$ and defining $G := G_A$, Section 4 defines a $2n$-state automaton $B$ over $X$ with states $q_1^1, \dots, q_n^1, q_1^2, \dots, q_n^2$ by

$$q_i^1 = \pi_i(q_{N(i,1)}^2, \dots, q_{N(i,d)}^2), \qquad q_i^2 = (q_{N(i,1)}^1, \dots, q_{N(i,d)}^1)$$

(lines 286–287), and states that for all infinite words $a, b \in X^\omega$ with interleaved product $a \times b = a_1 b_1 \dots a_n b_n \dots$,

$$q_i^1(a \times b) = q_i(a) \times b \quad (1), \qquad q_i^2(a \times b) = a \times q_i(b) \quad (2)$$

(lines 291–292), that $q_i^1$ and $q_j^2$ commute for all $i, j$, and that $G_B \simeq G \times G$ (lines 294–295).

#### Note

In the interleaved word $a \times b = a_1 b_1 a_2 b_2 \dots$, the odd positions $a_1, a_2, \dots$ belong to $a$ while the even positions $b_1, b_2, \dots$ belong to $b$. Under $q_i^2 = (q_{N(i,1)}^1, \dots, q_{N(i,d)}^1)$, reading the first letter $a_1 = x_k$ transitions $q_i^2$ to $q_{N(i,k)}^1$ rather than preserving state $q_i$ until $b_1$ is read; similarly, when $q_i^1$ transitions to $q_r^2$ ($r = N(i, u_1)$) after reading $a_1 = x_{u_1}$, reading $b_1 = x_{v_1}$ in state $q_r^2$ advances $r$ a second time to $N(r, v_1)$ before $a_2$ is reached. This couples the two interleaved coordinates:

- For the 2-state binary adding machine $A$ over $X = \{0, 1\}$ ($|X| = 2 > 1$, Section 1.3), where $q_1 = e = (e, e)$, $q_2 = q = (01)(e, q)$, and $G_A \simeq \mathbb{Z}$, the unedited automaton $B$ sets $q_2^1 = (01)(e, q_2^2)$ and $q_2^2 = (e, q_2^1)$. On $a = b = 0^\omega$, $q_2^2(0^\omega) = 0^\omega \neq 010^\omega = 0^\omega \times q_2(0^\omega)$, contradicting (2); on $a = 10^\omega$ and $b = 0^\omega$, $q_2^1(10^\omega) = 0^\omega \neq 0010^\omega = q_2(10^\omega) \times 0^\omega$, contradicting (1); on the finite prefix `01`, $q_2^1$ and $q_2^2$ do not commute; and $G_B$ is non-abelian whereas $G_A \times G_A \simeq \mathbb{Z} \times \mathbb{Z}$ is abelian, so $G_B \not\simeq G_A \times G_A$.
- Likewise, on the 4-state automaton `automatonABC` over $\{1, 2, 3\}$ from Section 2, the states $b^1$ and $c^2$ of the unedited automaton $B$ fail to commute on `[2, 0, 0]`.

Replacing line 287 by the stationary delay rule

$$q_i^2 = (q_i^1, \dots, q_i^1)$$

so that $q_i^2$ leaves the odd-positioned letter unchanged and passes $q_i$ intact to the next position restores identities (1) and (2), cross-factor commutativity, normality of $G_1$ and $G_2$, and the isomorphism $G_B \simeq G \times G$.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_1811_02115/DirectPower.lean`)**:
  - `Papers.arxiv_1811_02115.rawPaperSquareAutomaton` encodes lines 286–287 literally.
  - `Papers.arxiv_1811_02115.exists_rawPaperSquareAutomaton_addingMachine_true_smul_ne` and `Papers.arxiv_1811_02115.exists_rawPaperSquareAutomaton_addingMachine_false_smul_ne` disprove identities (2) and (1) on `addingMachineAutomaton`.
  - `Papers.arxiv_1811_02115.not_commute_rawPaperSquareAutomaton_addingMachine` and `Papers.arxiv_1811_02115.not_commute_rawPaperSquareAutomaton_automatonABC` disprove cross-state commutativity on `addingMachineAutomaton` and `automatonABC`.
  - `Papers.arxiv_1811_02115.isEmpty_rawPaperSquareAutomaton_addingMachine_mulEquiv` proves `IsEmpty ((rawPaperSquareAutomaton addingMachineAutomaton).automatonGroup ≃* addingMachineAutomaton.automatonGroup × addingMachineAutomaton.automatonGroup)`.
- **Amended statements (`Papers/arxiv_1811_02115/DirectPower.lean`)**:
  - `Papers.arxiv_1811_02115.directSquareAutomaton` defines $q_i^1 = \pi_i(q_{N(i,1)}^2, \dots, q_{N(i,d)}^2)$ and $q_i^2 = (q_i^1, \dots, q_i^1)$.
  - `Papers.arxiv_1811_02115.toTreeAut_directSquareAutomaton_false_smul_interleaveInfWord`, `Papers.arxiv_1811_02115.toTreeAut_directSquareAutomaton_true_smul_interleaveInfWord`, `Papers.arxiv_1811_02115.commute_toTreeAut_directSquareAutomaton`, `Papers.arxiv_1811_02115.firstFactorSubgroupIso`, `Papers.arxiv_1811_02115.secondFactorSubgroupIso`, and `Papers.arxiv_1811_02115.directSquareAutomatonGroupIso` prove identities (1)–(2), commutativity, normal factor decompositions, and $G_B \simeq G \times G$ for every invertible Mealy automaton `M`.

---

### 2. Section 4, Remark 1 (`DefGroupsByAutomata.tex`, lines 296–303): Inactive-Step Transitions and Phase Direction in the $L$-Fold Direct-Power Automaton

#### Compiled source statement (`arXiv:1811.02115v1`)

For a positive integer power $L \in \mathbb{N}$, Remark 1 defines an $nL$-state automaton over $X$ with states $\{q_i^j : 1 \le i \le n,\; 1 \le j \le L\}$ by

$$q_i^1 = \pi_i(q_{N(i,1)}^2, \dots, q_{N(i,d)}^2), \quad q_i^j = (q_{N(i,1)}^{j+1}, \dots, q_{N(i,d)}^{j+1}) \;\; (2 \le j \le L - 1), \quad q_i^L = (q_{N(i,1)}^1, \dots, q_{N(i,d)}^1)$$

(lines 298–300), and states that $q_i^j$ changes only letters at positions congruent to $j \pmod L$ and that the automaton defines the $L$-fold direct power $G^L$ (lines 297, 302).

#### Note

For $L \ge 3$, two issues arise in lines 298–300:
1. As in the $L = 2$ case, transitioning via $N(i, \cdot)$ during the inactive steps $2 \le j \le L$ advances the state $L$ times per $L$-letter block rather than once along the $j$-th interleaved stream.
2. Incrementing the phase $j \mapsto j + 1 \pmod L$ causes $q_i^j$ ($2 \le j \le L$) to take $L + 1 - j$ steps rather than $j - 1$ steps to reach active phase $1$, so for $L = 3$ the state $q_i^2$ first acts at 1-based position $3$ rather than position $2$.

On the 2-state binary adding machine (`addingMachineAutomaton`) with $L = 3$, the unedited construction violates the position-modulo-$3$ invariance statement and generates a non-abelian group not isomorphic to $\mathbb{Z}^3$. Setting

$$q_i^1 = \pi_i(q_{N(i,1)}^L, \dots, q_{N(i,d)}^L), \qquad q_i^j = (q_i^{j-1}, \dots, q_i^{j-1}) \quad (2 \le j \le L)$$

ensures that $q_i^j$ waits $j - 1$ steps with stationary state $q_i$, acts on the $j$-th letter of each $L$-block (positions congruent to $j \pmod L$), and generates $G^L$ over the unchanged alphabet $X$ for every $L \ge 1$.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_1811_02115/DirectPower.lean`)**:
  - `Papers.arxiv_1811_02115.rawPaperPowerAutomaton` encodes lines 298–300 literally.
  - `Papers.arxiv_1811_02115.exists_rawPaperPowerAutomaton_addingMachine_three_mod_ne` disproves the position-modulo-$3$ invariance property for $L = 3$ on `addingMachineAutomaton`.
  - `Papers.arxiv_1811_02115.not_commute_rawPaperPowerAutomaton_addingMachine_three` and `Papers.arxiv_1811_02115.isEmpty_rawPaperPowerAutomaton_addingMachine_three_mulEquiv` prove that the resulting group is non-abelian and not isomorphic to `Fin 3 → addingMachineAutomaton.automatonGroup`.
- **Amended statements (`Papers/arxiv_1811_02115/DirectPower.lean`)**:
  - `Papers.arxiv_1811_02115.directPowerAutomaton` implements the repaired $Q \times \mathrm{Fin}\,L$ Mealy automaton for every `L : ℕ` with `[NeZero L]`.
  - `Papers.arxiv_1811_02115.toTreeAut_directPowerAutomaton_smul_interleavePower`, `Papers.arxiv_1811_02115.toTreeAut_directPowerAutomaton_smul_apply_of_mod_ne`, and `Papers.arxiv_1811_02115.directPowerAutomatonGroupIso` prove coordinatewise action on $L$-interleaved infinite words, position-modulo-$L$ invariance, and `(directPowerAutomaton M L).automatonGroup ≃* (Fin L → M.automatonGroup)`.

*(Minor typographical notes on Section 1 prose in `DefGroupsByAutomata.tex`: line 27 writes $f : X \to X$ for an endomorphism $f : X^* \to X^*$, line 31 writes $g|_{v(w)}$ for $g|_v(w)$, line 41 writes $\pi : Q \times X \to X$ for the state transition map $\pi : Q \times X \to Q$, and line 58 swaps $\pi$ and $\lambda$ in the prose description of Moore diagram edge labels.)*

## Source & Attribution

- **Title**: *Examples of defining groups by finite automata*
- **Author(s)**: Victoriia Korchemna
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1811.02115v1 (`arXiv:1811.02115v1`); arXiv math.GR (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, propositions, theorems, constructions, and remarks in Sections 1–4 of `arXiv:1811.02115v1` (`DefGroupsByAutomata.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms and zero conditional hypotheses:

1. **Rooted word trees, restrictions, automata, and wreath recursion (Section 1)** (`Foundations.lean`):
   constructs the rooted word tree `wordTreeGraph X` on finite words `List X` (`isTree_wordTreeGraph`), characterizes rooted word-tree endomorphisms `IsWordTreeEndo` and shows that bijective edge-extension maps automatically fix the empty root word, establishes the canonical group isomorphism `wordTreeRootedAutMulEquiv : SimpleGraph.RootedTreeAut (isTree_wordTreeGraph X) [] ≃* TreeAut X`, develops vertex restrictions `endoRestrict` with concatenation and composition cocycle identities, defines synchronous automata `WordAutomaton` and characterizes statewise bijectivity via output permutations (`invertibleWordAutomatonEquiv`), formalizes trivial and active states (`IsTrivialState`, `IsActiveState`, `activeStateSet`, `closure_image_activeStateSet`), proves that the 2-state binary adding machine `addingMachineAutomaton` adds $1 \pmod{2^l}$ in little-endian binary (`wordToNat_odometer`), and proves Proposition 1 (`wreathRecursionIso` and `diagrammaticWreathIso`) together with unique solvability of finite wreath recursion systems (`existsUnique_treeAut_of_wreathRecursionSystem`).
2. **Three-active-state automaton defining $G_{ABC} = \langle A, B, C \mid A^2, B^2, C^2, (ABC)^2 \rangle$ (Section 2, Theorem 1)** (`GroupABC.lean`):
   defines the finitely presented group `GroupABC := PresentedGroup relsABC`, proves commutativity of $AB$ and $AC$ (`commute_genABC_AB_AC`) and the normal-form reduction `eq_pathWord_of_ne_one_groupABC` of every non-identity element to the eight reduced Cayley-graph path word families `[1]`–`[8]`, constructs the four-state (three-active-state) invertible Mealy automaton `automatonABC` over `Fin 3`, proves the defining relations $a^2 = b^2 = c^2 = (abc)^2 = 1$, infinite order of $ab, ac, bc$, and non-triviality of all eight path families, and establishes the group isomorphism `groupABCIsoAutomatonGroup : GroupABC ≃* automatonABC.automatonGroup`.
3. **Three-active-state automaton defining $G_{AB} = \langle A, B \mid A^2, B^4, (AB)^4 \rangle$ (Section 3, Theorem 2)** (`GroupAB.lean`):
   defines the finitely presented group `GroupAB := PresentedGroup relsAB`, proves commutativity of $U = AB^2$ and $V = BAB$ (`commute_transAB_U_transAB_V`) and the conjugacy reduction `exists_conj_pow_genAB_B_or_isCanonicalWordAB` of every non-identity element to $B^r$ ($r \in \{1, 2, 3\}$) or the twelve canonical word families `[1]`–`[12]`, constructs the four-state (three-active-state) invertible Mealy automaton `automatonAB` over `Fin 4`, proves $a^2 = c^2 = 1$, $b^2 = c$, $b^4 = 1$, $(ab)^4 = 1$, infinite order of $ab^2$, and non-triviality of all twelve canonical word families (including `[9.1]`–`[12.2]`), and establishes the group isomorphism `groupABIsoAutomatonGroup : GroupAB ≃* automatonAB.automatonGroup`.
4. **Direct-product and direct-power automata over an unchanged alphabet (Section 4 & Remark 1)** (`DirectPower.lean`):
   defines infinite-word interleaving `interleaveInfWord` and $L$-fold interleaving `interleavePower` (`interleaveInfWordEquiv`, `interleavePowerEquiv`), constructs the repaired direct-square automaton `directSquareAutomaton M` on `Q × Bool` and $L$-fold direct-power automaton `directPowerAutomaton M L` on `Q × Fin L` over the same alphabet `X`, proves interleaving action identities (1) and (2), position-modulo-$L$ invariance, cross-factor commutativity, normal factor subgroups $G_1, G_2 \le G_B$ with $G_1 \simeq G$, $G_2 \simeq G$, $G_1 \sqcup G_2 = \top$, and $G_1 \sqcap G_2 = \bot$, and proves `directSquareAutomatonGroupIso : (directSquareAutomaton M).automatonGroup ≃* M.automatonGroup × M.automatonGroup` and `directPowerAutomatonGroupIso : (directPowerAutomaton M L).automatonGroup ≃* (Fin L → M.automatonGroup)`, specialized concretely to `addingMachineAutomaton`, `GroupABC`, and `GroupAB`.

See `## Formalization Notes` for details on the inactive-step state transitions in Section 4 (line 287) and Remark 1 (lines 298–300) together with their formalized counterexamples in `DirectPower.lean`.

## Section-to-Module Mapping

| Paper section (`arXiv:1811.02115v1`) | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1.1–1.2 | Rooted word tree $X^*$, endomorphisms, automorphisms, vertex restrictions $g\|_v$ | `Papers/arxiv_1811_02115/Foundations.lean` | `wordTreeGraph`, `isTree_wordTreeGraph`, `IsWordTreeEndo`, `wordTreeRootedAutMulEquiv`, `endoRestrict`, `IsWordTreeEndo.endoRestrict_append`, `IsWordTreeEndo.endoRestrict_diagrammaticComp` |
| Section 1.3 | Synchronous automata, trivial/active states, binary adding machine mod $2^l$ | `Papers/arxiv_1811_02115/Foundations.lean` | `WordAutomaton`, `invertibleWordAutomatonEquiv`, `IsTrivialState`, `IsActiveState`, `activeStateSet`, `closure_image_activeStateSet`, `addingMachineAutomaton`, `wordToNat_odometer` |
| Section 1.4–1.5 | Permutational wreath products, Proposition 1 (wreath recursion), finite recursion systems | `Papers/arxiv_1811_02115/Foundations.lean` | `indexedPermWreathMk_mul`, `diagrammaticPermWreathMk_mul`, `wreathRecursionIso`, `diagrammaticWreathIso`, `wreathRecursionSystemEquivMealy`, `existsUnique_treeAut_of_wreathRecursionSystem` |
| Section 2 | Presentation $G_{ABC}$, 3-active-state automaton over $\{1,2,3\}$, families `[1]`–`[8]`, Theorem 1 | `Papers/arxiv_1811_02115/GroupABC.lean` | `GroupABC`, `eq_pathWord_of_ne_one_groupABC`, `automatonABC`, `natCard_activeStates_automatonABC`, `autABC_pathWord_one_ne_one` .. `autABC_pathWord_eight_ne_one`, `groupABCIsoAutomatonGroup`, `exists_three_active_state_automaton_groupABC` |
| Section 3 | Presentation $G_{AB}$, 3-active-state automaton over $\{1,2,3,4\}$, $b^2 = c$, families `[1]`–`[12]`, Theorem 2 | `Papers/arxiv_1811_02115/GroupAB.lean` | `GroupAB`, `exists_conj_pow_genAB_B_or_isCanonicalWordAB`, `automatonAB`, `autAB_b_sq`, `natCard_activeStates_automatonAB`, `ne_one_of_isCanonicalWordAB_autAB`, `groupABIsoAutomatonGroup`, `exists_three_active_state_automaton_groupAB` |
| Section 4 & Remark 1 | Infinite-word mixing $a \times b$, direct-square automaton $G \times G$, $L$-fold direct-power automaton $G^L$, counterexamples | `Papers/arxiv_1811_02115/DirectPower.lean` | `interleaveInfWordEquiv`, `interleavePowerEquiv`, `directSquareAutomaton`, `firstFactorSubgroupIso`, `secondFactorSubgroupIso`, `directSquareAutomatonGroupIso`, `directPowerAutomaton`, `directPowerAutomatonGroupIso`, `rawPaperSquareAutomaton`, `rawPaperPowerAutomaton` |

## Verification

From the repository root, build and verify the modules and their axioms with:

```bash
lake build --no-ansi -q Papers.arxiv_1811_02115.DirectPower
lake exe runLinter --no-build Papers.arxiv_1811_02115.DirectPower
lake exe axioms --module Papers.arxiv_1811_02115.DirectPower
```
