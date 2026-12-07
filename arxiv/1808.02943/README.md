# Coaxioms: Flexible Coinductive Definitions by Inference Systems

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francesco Dagnino's paper *Coaxioms: flexible coinductive definitions by inference systems* (`arXiv:1808.02943v5`).

## Formalization Notes

### 1. Non-first-arrival paths in Fact 6.1 (§6.3, `examples.tex:368`)

- **Source location**: `examples.tex`, Section 6.3 (*Distances and shortest paths on weighted graphs*), Fact 6.1 (line 368) and its forward proof (lines 374–380), in `arXiv:1808.02943v5` (*Logical Methods in Computer Science*, 15(1:26), 2020).
- **Note**: Fact 6.1 states: *"For all proof trees $t$ for a judgement $\textit{dist}(v, u, \delta)$, there exists a path $\alpha$ from $v$ to $u$ with $\|\alpha\| = n$ iff there exists a node in $t$ at depth $n$ labelled by $\textit{dist}(u, u, 0)$."*
  The forward implication ("if there exists a path $\alpha$ from $v$ to $u$ of edge-length $n$, then every proof tree $t$ for $\textit{dist}(v, u, \delta)$ contains a node at depth $n$ labelled $\textit{dist}(u, u, 0)$") does not hold when $n > 0$ and the path visits the target node $u$ strictly before its final step (including the case $v = u$ with $n > 0$). Under the rules of `dist` (`examples.tex:283-305`), any node labelled $\textit{dist}(u, u, \delta')$ can only be justified by the premise-free diagonal axiom $\textit{dist}(u, u, 0)$, so the proof tree terminates at that node and never unfolds further to depth $n$. Correspondingly, the inductive step of the paper's proof (`examples.tex:378-379`) infers from $\|\alpha\| = n + 1$ that $\textit{dist}(v, u, \delta)$ must have been derived by the recursive rule, which fails when $v = u$ (where only the axiom applies) and fails inductively along $\alpha$ whenever an intermediate vertex equals $u$.
- **Lean counterexamples** (`Papers/arxiv_1808_02943/ExamplesWeightedGraphs.lean`):
  On the 2-vertex directed cycle `starOneCounterGraph` (`Fin 2` with edges $0 \leftrightarrow 1$, unit weight function `starOneCounterWeight`, finite out-neighborhoods `starOneCounterGraph_finite`), which satisfies all standing assumptions of Section 6.3:
  1. **Diagonal case ($v = u$, $n = 2$)**: `[0, 1, 0]` is a path from `0` to `0` of edge-length `2` (`starOneCounterPath_isPathFromTo`), yet the proof tree `starOneCounterTree` for `(0, 0, 0)` consists of a single root node at depth `0` (`fact_starone_counterexample`), and in fact no proof tree for `(0, 0, 0)` has a node at depth `2` (`fact_starone_counterexample_all`).
  2. **Off-diagonal case ($v \ne u$, $n = 3$)**: `[0, 1, 0, 1]` is a path from `0` to `1` of edge-length `3`, yet no proof tree `t` for `(0, 1, δ)` has a node labelled `(1, 1, 0)` at depth `3` (`fact_starone_counterexample_ne`, with non-vacuity witness `starOneCounter_exists_proofTree_ne`).
- **Adjusted formulation** (`Papers/arxiv_1808_02943/ExamplesWeightedGraphs.lean`):
  Restricting paths to first-arrival paths `IsFirstArrivalPath u p` (requiring `∀ i < p.length - 1, p[i]? ≠ some u`, i.e., $u$ is reached for the first time at the end of the path) yields an exact equivalence `fact_starone_repaired_iff` (`fact_starone_right_of_firstArrival` and `fact_starone_left`), and directly implies the reachability corollary `exists_node_zero_of_reachable` used to conclude soundness of `dist` (`dist_soundness`). Similarly, the shortest-path rules `minPathRules` (`examples.tex:445-474`) inherently forbid `v = u` in recursive steps, so `IsFirstArrivalPath u p` in `minPathSpec` and `mem_gen_minPathRules_iff` characterizes the exact finite paths derivable in `minPath`.

### 2. Non-empty tail guard and finiteness condition for CFG `first` sets (§2.1, `coaxioms.tex:185-233`)

- **Source location**: `coaxioms.tex`, Section 2.1 (*A gentle introduction*), context-free grammar `first` rules (lines 195–211) and coaxioms (line 222), in `arXiv:1808.02943v5`.
- **Note**: The two recursive rules for strings of shape $A\alpha$ (`coaxioms.tex:195-211`) state side conditions $A \in N$ together with $A \not\to^\star \epsilon$ or $A \to^\star \epsilon$, without explicitly excluding $\alpha = \epsilon$. If $\alpha = \epsilon$ is permitted, a non-nullable nonterminal $A$ (for instance $A ::= a$ with $T = \{a\}$) admits the self-loop rule $\frac{\textit{first}(A, F)}{\textit{first}(A, F)}$, which together with the coaxiom $\textit{first}(A, \emptyset)$ makes the singleton $\{\textit{first}(A, \emptyset)\}$ consistent and contained in $\mathrm{Ind}(\mathcal{I} \cup \gamma)$; hence $\textit{first}(A, \emptyset)$ becomes derivable even though $\mathrm{first}(A) = \{a\} \ne \emptyset$. (An analogous self-loop arises for nullable $A$ using $\textit{first}(\epsilon, \emptyset)$.) In addition, because every well-founded proof tree in $\mathrm{Ind}(\mathcal{I} \cup \gamma)$ derives finite approximations via finitely many steps, completeness requires `firstSet α` to be finite (automatic whenever the terminal alphabet $T$ is finite, as in standard context-free grammars).
- **Adjusted formulation** (`Papers/arxiv_1808_02943/ExamplesCFG.lean`):
  In `firstRules`, both recursive `Sum.inr A :: α` rules include the explicit side condition `α ≠ []`, so single nonterminals `[Sum.inr A]` dispatch exclusively to the production rule (`coaxioms.tex:215-220`). With this guard, soundness (`first_soundness`) holds unconditionally for arbitrary grammars, completeness (`first_completeness_of_finite`, `mem_gen_firstRules_iff_of_finite`) holds whenever `(G.firstSet α).Finite`, and `mem_gen_firstRules_iff` gives the exact equivalence for every grammar with `[Finite T]`.

### 3. Finite-carrier restriction for list `elems` (§2.1, `coaxioms.tex:249-263`)

- **Source location**: `coaxioms.tex`, Section 2.1 (*A gentle introduction*), `elems` judgement on finite or infinite integer lists $\mathcal{L}^\infty$ (lines 249–263), in `arXiv:1808.02943v5`.
- **Note**: The paper introduces $\textit{elems}(l, S)$ for arbitrary $l \in \mathcal{L}^\infty$ and $S \subseteq \mathbb{Z}$ via the axiom $\textit{elems}(\Lambda, \emptyset)$, the cons rule $\frac{\textit{elems}(l, S)}{\textit{elems}(x::l, \{x\} \cup S)}$, and the coaxiom $\textit{elems}(l, \emptyset)$. Because every rule in $\mathcal{I} \cup \gamma$ either produces $\emptyset$ or inserts a single element $x$ into a premise set $S$, structural induction shows that every judgement $\textit{elems}(l, S) \in \mathrm{Ind}(\mathcal{I} \cup \gamma)$ — and hence every judgement in $\mathrm{Gen}(\mathcal{I}, \gamma)$ — satisfies `S.Finite`. Consequently, for an infinite list with an infinite carrier (such as the stream $0, 1, 2, \ldots$), its true carrier $\{x \in \mathbb{Z} \mid x \in l\}$ is not derivable in $\mathrm{Gen}(\mathcal{I}, \gamma)$, whereas every list with a finite carrier (including periodic infinite lists such as the infinite list of 1s discussed in `coaxioms.tex:260-263`) has its exact carrier derivable.
- **Adjusted formulation** (`Papers/arxiv_1808_02943/ExamplesBasic.lean`):
  `elemsRules` and `elemsCoaxioms` formalize the paper's rules and coaxioms verbatim; `mem_gen_elemsRules_iff` states the exact characterization `(l, S) ∈ elemsRules.gen elemsCoaxioms ↔ S.Finite ∧ S = {x | x ∈ l}`, and `constOneSeq_mem_gen_elemsRules_iff` recovers `(constOneSeq, S) ∈ elemsRules.gen elemsCoaxioms ↔ S = {1}`.

### 4. Finite-reachability restriction for graph `visit` (§2.1, `coaxioms.tex:25-37`)

- **Source location**: `coaxioms.tex`, Section 2.1 (*A gentle introduction*), graph reachability judgement `visit(v, S)` (lines 25–37), in `arXiv:1808.02943v5`.
- **Note**: Under the paper's finite-out-neighborhood rule presentation $\mathrm{adj}(v) = \{v_1, \ldots, v_k\}$ (`coaxioms.tex:31-36`), every rule application in $\mathcal{I} \cup \gamma$ forms a finite union $\{v\} \cup S_1 \cup \dots \cup S_k$ starting from the coaxioms $\textit{visit}(u, \emptyset)$. Hence every judgement $\textit{visit}(v, S) \in \mathrm{Ind}(\mathcal{I} \cup \gamma)$ — and therefore every judgement in $\mathrm{Gen}(\mathcal{I}, \gamma)$ — satisfies `S.Finite`. On an infinite locally finite graph with an infinite reachable component (such as the infinite chain $\mathbb{N}$ with edges $n \to n + 1$), the reachable set `Digraph.reachableSet G 0` is infinite and cannot be derived in $\mathrm{Gen}(\mathcal{I}, \gamma)$. On any finite graph (including Figure 1 in `coaxioms.tex:38-62`), finiteness holds automatically.
- **Adjusted formulation** (`Papers/arxiv_1808_02943/ExamplesBasic.lean`):
  `visitRules` and `visitCoaxioms` formalize the paper's rules and coaxioms verbatim; `mem_gen_visitRules_iff` assumes local finiteness `hfin : ∀ v, (Digraph.adjSet G v).Finite` and establishes the exact characterization `(v, S) ∈ (visitRules G).gen (visitCoaxioms V) ↔ S.Finite ∧ S = Digraph.reachableSet G v`, while `concreteVisit_gen_eq` verifies Figure 1 verbatim.

## Source & Attribution

- **Title**: *Coaxioms: flexible coinductive definitions by inference systems*
- **Author(s)**: Francesco Dagnino
- **Copyright**: Copyright © 2018 Francesco Dagnino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1808.02943v5 (`arXiv:1808.02943v5`, corrected version); DOI: https://doi.org/10.23638/LMCS-15(1:26)2019; Logical Methods in Computer Science, Volume 15, Issue 1 (February 20, 2020) lmcs:4745
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal results from Sections 1–7 of `arXiv:1808.02943v5` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) under `namespace Papers.arxiv_1808_02943` (`Papers/arxiv_1808_02943/*.lean`), with zero `sorry`s and zero external axioms:

- **Fixed-point and lattice semantics (§3, §7)**: closure and kernel collections (Definition 3.1, Proposition 3.2), closure and kernel operators (Definition 3.3), equivalence and uniqueness (Theorems 3.4–3.5), `boundedFixedPoint` (Definition 3.7, Propositions 3.6, 3.8–3.9, 3.13), `boundedCoinduction`, countable chains and continuity (`IsUpwardContinuous`, `IsDownwardContinuous` bridged to `ωScottContinuous`), Kleene-style iterate theorems (Propositions 3.10–3.11, Corollary 3.12), and `boundedFixedPointFun` for corules (§7).
- **Trees, graphs, and inference systems (§2, §3.3, §4, §5, §7)**: `TreeLanguage`, `AlphabetTree`, `AlphabetTree.root`, `CITree` (Definition 4.1), directed graphs via Mathlib's `Digraph` (`Digraph.ofAdjSet`, `Digraph.adjSet`, Definition 4.2), canonical path expansion `Digraph.pathTree` (Theorem 4.3), `InferenceRule`, `InferenceSystem`, `InferenceSystem.op`, `ind`, `coind`, `gen` (Theorem 3.14), `genCorules` (Definition 7.1), proof trees (Definition 4.4, Lemma 4.5, Theorem 4.6, Corollary 4.7), approximated proof trees (`IsApproxProofTree`, `IsApproxProofTreeCorules`, Definition 4.8, Proposition 4.9, Theorem 4.10, Corollaries 4.11–4.12), Courcelle's order, limits of approximating sequences (`limSeq`, `IsApproxSeq`, `IsStrongApproxSeq`, Theorems 4.13, 4.15, 4.17, Corollary 4.14, Definition 4.16), and the bounded-branching equivalence (`InferenceSystem.IsBounded`, Proposition 4.18, Corollary 4.19).
- **Examples and case studies (§1, §2.1–2.2, §5, §6.1–6.4)**: finite/infinite integer lists (`memberPred`, `allPosPred`, `member`, `allPos`, `maxElem`, `elems`), directed-graph reachability (`visit` and concrete 3-node iteration of Figure 1), context-free grammar `first` sets, infinite `0`/`1` trees with mutual recursion (`ZeroOneTree`), decimal-stream real addition in `[0, 1]`, weighted-graph shortest distances and shortest paths (`dist`, `minPath`, including the 5-node zero-cycle counterexamples of Figure 2, Facts 6.1–6.4, and Figure 3), and call-by-value big-step $\lambda$-calculus semantics with divergence ($e_\Delta$, Figure 4). See `## Formalization Notes` above for the four clarified guards and domain characterizations.

## Module Map

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| [FixedPointTheory.lean](Papers/arxiv_1808_02943/FixedPointTheory.lean) | §3, §7 (`fixed-point.tex`, `corules.tex`) | Closure/kernel systems & operators (Defs 3.1, 3.3; Thms 3.4–3.5), `boundedFixedPoint` (Def 3.7; Props 3.6, 3.8–3.11, 3.13; Cor 3.12), `boundedFixedPointFun` |
| [TreesAndGraphs.lean](Papers/arxiv_1808_02943/TreesAndGraphs.lean) | §4.1, §4.3 (`trees-graphs.tex`, `proof-trees.tex`) | `TreeLanguage`, `AlphabetTree`, `CITree` (Def 4.1), `Digraph.ofAdjSet`, `Digraph.adjSet` (Def 4.2), `Digraph.pathTree` (Thm 4.3), Courcelle order, `ApproxLe`, `ApproxEq`, `limSeq` (Thms 4.13, 4.15; Cor 4.14), `nonCauchyTreeSeq` |
| [InferenceSystems.lean](Papers/arxiv_1808_02943/InferenceSystems.lean) | §2.2, §3.3, §5, §7 (`coaxioms.tex`, `sem-coaxioms.tex`, `fixed-point.tex`, `reasoning.tex`, `corules.tex`) | `InferenceRule`, `InferenceSystem.op`, `ind`, `coind`, continuity, `gen` (Thm 3.14), `bounded_coinduction`, `genCorules` (Def 7.1) |
| [ProofTrees.lean](Papers/arxiv_1808_02943/ProofTrees.lean) | §4.2, §4.3, §7 (`proof-trees.tex`, `corules.tex`) | `CITree.IsProofTree` (Def 4.4; Lem 4.5; Thm 4.6; Cor 4.7), `IsApproxProofTree` (Def 4.8; Prop 4.9; Thm 4.10; Cors 4.11–4.12), `IsApproxSeq`, `IsStrongApproxSeq` (Def 4.16; Thm 4.17; Prop 4.18; Cor 4.19) |
| [ExamplesBasic.lean](Papers/arxiv_1808_02943/ExamplesBasic.lean) | §1, §2.1–2.2, §5 (`intro.tex`, `coaxioms.tex`, `sem-coaxioms.tex`, `reasoning.tex`) | List predicates & relations on `Stream'.Seq ℤ`, counterexamples on `constOneSeq`, general `visit`, concrete 3-node graph iterations (Figure 1) |
| [ExamplesCFG.lean](Papers/arxiv_1808_02943/ExamplesCFG.lean) | §2.1 (`coaxioms.tex`) | Context-free grammar derivations, `CFG.firstSet`, `firstRules`, `firstCoaxioms`, soundness & completeness |
| [ExamplesAdvanced.lean](Papers/arxiv_1808_02943/ExamplesAdvanced.lean) | §6.1–6.2 (`examples.tex`) | `ZeroOneTree`, naive `isinZero`/`pathZero` unsoundness, repaired `isin`/`pathZero`, `DigitSeq`, `realVal`, `addRules`, `{-1,0,1,2}` & `ℤ` carry counterexamples |
| [ExamplesWeightedGraphs.lean](Papers/arxiv_1808_02943/ExamplesWeightedGraphs.lean) | §6.3 (`examples.tex`) | Weighted digraph distances `distRules`, 5-node zero-cycle graph (Figure 2), Fact 6.1 counterexamples/repair, Facts 6.2–6.4, `minPathRules` (Figure 3) |
| [ExamplesLambda.lean](Papers/arxiv_1808_02943/ExamplesLambda.lean) | §6.4 (`examples.tex`) | De Bruijn CBV `λ`-calculus (`LambdaTerm`, `evalRules`, Figure 4), infinite tree & `gen` characterization of $e_\Delta$, convergent agreement |

## Core Results Map

| Paper Statement | Source Location | Lean Module | Lean Declaration(s) |
|:--- |:--- |:--- |:--- |
| Definition 3.1 | `fixed-point.tex:34-40` | `FixedPointTheory.lean` | `IsClosureCollection`, `IsKernelCollection` |
| Proposition 3.2 | `fixed-point.tex:57-64` | `FixedPointTheory.lean` | `isClosureCollection_preFixedPoints`, `isKernelCollection_postFixedPoints` |
| Definition 3.3 | `fixed-point.tex:76-90` | `FixedPointTheory.lean` | `ClosureOperator`, `KernelOperator` |
| Theorem 3.4 | `fixed-point.tex:100-114` | `FixedPointTheory.lean` | `closureOfCollection`, `fixedPoints_closureOfCollection`, `kernelOfCollection`, `fixedPoints_kernelOfCollection` |
| Theorem 3.5 | `fixed-point.tex:132-138` | `FixedPointTheory.lean` | `closureOfCollection_fixedPoints`, `kernelOfCollection_fixedPoints` |
| Proposition 3.6 | `fixed-point.tex:177-183` | `FixedPointTheory.lean` | `isFixedPt_interiorFixedPoint_of_preFixed`, `isGreatest_interiorFixedPoint_of_preFixed`, `isFixedPt_closureFixedPoint_of_postFixed`, `isLeast_closureFixedPoint_of_postFixed` |
| Definition 3.7 | `fixed-point.tex:194-197` | `FixedPointTheory.lean` | `boundedFixedPoint` |
| Proposition 3.8 | `fixed-point.tex:209-214` | `FixedPointTheory.lean` | `boundedFixedPoint_eq_self_of_isFixedPt`, `boundedFixedPoint_mono_gen`, `range_boundedFixedPoint` |
| Proposition 3.9 | `fixed-point.tex:231-236` | `FixedPointTheory.lean` | `boundedFixedPoint_top_eq_gfp`, `boundedFixedPoint_bot_eq_lfp` |
| Proposition 3.10 | `fixed-point.tex:258-264` | `FixedPointTheory.lean` | `interiorFixedPoint_iterate_eq`, `interiorFixedPoint_iInf_iterate_eq` |
| Proposition 3.11 | `fixed-point.tex:291-297` | `FixedPointTheory.lean` | `closureFixedPoint_eq_iSup_iterate`, `interiorFixedPoint_eq_iInf_iterate` |
| Corollary 3.12 | `fixed-point.tex:309-312` | `FixedPointTheory.lean` | `boundedFixedPoint_eq_iInf_iterate` |
| Proposition 3.13 | `fixed-point.tex:339-347` | `FixedPointTheory.lean` | `extendOp`, `restrictOp`, `closureFixedPoint_eq_lfp_extendOp`, `interiorFixedPoint_eq_gfp_restrictOp` |
| Theorem 3.14 | `fixed-point.tex:357-365` | `InferenceSystems.lean` | `op_extendWith`, `op_restrictTo`, `closureFixedPoint_op_eq_ind_extendWith`, `interiorFixedPoint_op_eq_coind_restrictTo`, `gen_eq_boundedFixedPoint` |
| Definition 4.1 | `trees-graphs.tex:21-25` | `TreesAndGraphs.lean` | `TreeLanguage`, `AlphabetTree`, `AlphabetTree.root`, `CITree` |
| Definition 4.2 | `trees-graphs.tex:47-50` | `TreesAndGraphs.lean` | `Digraph.ofAdjSet`, `Digraph.adjSet` |
| Theorem 4.3 | `trees-graphs.tex:137-145` | `TreesAndGraphs.lean` | `Digraph.pathTree`, `Digraph.directSubtrees_pathTree`, `Digraph.directSubtrees_comp_pathTree`, `Digraph.eq_pathTree_of_directSubtrees`, `Digraph.existsUnique_pathTree` |
| Definition 4.4 | `proof-trees.tex:13-16` | `ProofTrees.lean` | `CITree.IsProofTree`, `AlphabetTree.IsProofTree` |
| Lemma 4.5 | `proof-trees.tex:41-43` | `ProofTrees.lean` | `exists_proofTree_of_isConsistent` |
| Theorem 4.6 | `proof-trees.tex:65-72` | `ProofTrees.lean` | `mem_interiorFixedPoint_op_iff_exists_proofTree` |
| Corollary 4.7 | `proof-trees.tex:92-99` | `ProofTrees.lean` | `mem_gen_iff_exists_proofTree_wf` |
| Definition 4.8 | `proof-trees.tex:109-117` | `ProofTrees.lean` | `IsApproxProofTreeCorules`, `IsApproxProofTree` |
| Proposition 4.9 | `proof-trees.tex:127-129` | `ProofTrees.lean` | `IsApproxProofTreeCorules.subtree`, `IsApproxProofTree.subtree` |
| Theorem 4.10 | `proof-trees.tex:139-146` | `ProofTrees.lean` | `mem_iterate_op_ind_extendWith_iff_exists_approxProofTree`, `mem_iterate_op_closureFixedPoint_iff_exists_approxProofTree` |
| Corollary 4.11 | `proof-trees.tex:173-180` | `ProofTrees.lean` | `mem_gen_iff_exists_proofTree_forall_approxProofTree` |
| Corollary 4.12 | `proof-trees.tex:188-195` | `ProofTrees.lean` | `mem_gen_iff_forall_approxProofTree_of_downwardContinuous`, `mem_gen_iff_forall_approxProofTree_of_finite` |
| Theorem 4.13 | `proof-trees.tex:234-238` | `TreesAndGraphs.lean` | `AlphabetTree.limSeq`, `AlphabetTree.existsUnique_limSeq_approxLe`, `CITree.limSeq`, `CITree.existsUnique_limSeq_approxLe` |
| Corollary 4.14 | `proof-trees.tex:261-265` | `TreesAndGraphs.lean` | `AlphabetTree.isLUB_limSeq`, `CITree.isLUB_limSeq` |
| Theorem 4.15 | `proof-trees.tex:297-301` | `TreesAndGraphs.lean` | `AlphabetTree.existsUnique_limSeq_approxEq`, `CITree.existsUnique_limSeq_approxEq` |
| Definition 4.16 | `proof-trees.tex:338-344` | `ProofTrees.lean` | `IsApproxSeq`, `IsStrongApproxSeq` |
| Theorem 4.17 | `proof-trees.tex:353-361` | `ProofTrees.lean` | `mem_gen_tfae_approxSeq` |
| Proposition 4.18 | `proof-trees.tex:429-432` | `ProofTrees.lean` | `InferenceSystem.IsBounded`, `IsApproxSeq.limSeq_isProofTree_of_isBounded` |
| Corollary 4.19 | `proof-trees.tex:444-452` | `ProofTrees.lean` | `mem_gen_tfae_approxSeq_of_isBounded` |
| Fact 6.1 | `examples.tex:367-369` | `ExamplesWeightedGraphs.lean` | `fact_starone_counterexample_all`, `fact_starone_counterexample_ne`, `starOneCounter_exists_proofTree_ne`, `fact_starone_repaired_iff` |
| Fact 6.2 | `examples.tex:390-392` | `ExamplesWeightedGraphs.lean` | `fact_startwo`, `fact_startwo_exists` |
| Fact 6.3 | `examples.tex:406-408` | `ExamplesWeightedGraphs.lean` | `fact_starthree` |
| Fact 6.4 | `examples.tex:416-418` | `ExamplesWeightedGraphs.lean` | `fact_starfour` |
| Definition 7.1 | `corules.tex:13-16` | `InferenceSystems.lean` | `InferenceSystem.genCorules` |
