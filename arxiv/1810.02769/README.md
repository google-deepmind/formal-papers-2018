# Coalition and Group Announcement Logic (`arXiv:1810.02769`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Rustam Galimullin and Natasha Alechina, *Coalition and Group Announcement Logic* (`arXiv:1810.02769`). All definitions, theorems, soundness and completeness proofs, interaction properties, counterexamples, and Coalition Logic subsumption results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Coalition and Group Announcement Logic*
- **Author(s)**: Rustam Galimullin, Natasha Alechina
- **Copyright**: Copyright © 2018 Rustam Galimullin, Natasha Alechina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.02769 (`arXiv:1810.02769v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Rule `(R3)` in Definition 2.5 and Proposition 2.8 / B.1 (`main.tex:227`, `262`, `680`):**
   In `arXiv:1810.02769` (`main.tex:227`), rule `(R3)` is stated as "If $\vdash \varphi$, then $\vdash [G, \chi]\varphi$" for arbitrary $\chi \in \mathcal{L}_{CoRGAL}$, while Definition 2.4 (`main.tex:147`) defines $(M, w) \models [G, \chi]\varphi$ as $(M, w) \models \chi \wedge \forall \psi_G : (M, w) \models [\psi_G \wedge \chi]\varphi$. Because $\chi$ is not required to hold at $(M, w)$, literal `(R3)` does not preserve validity (`Papers.arxiv_1810_02769.ruleR3_not_sound` with $\varphi = \top$ and $\chi = \bot$), and the literal axiom system `LiteralProvable` derives $\bot$ via `(A0)`, `(R3)`, `(A10)`, and `(R0)` (`Papers.arxiv_1810_02769.literalProvable_bot`, `Papers.arxiv_1810_02769.literalProvable_not_sound`). Replacing `(R3)` with the sharp relativised rule `(R3')` ("If $\vdash \varphi$, then $\vdash \chi \to [G, \chi]\varphi$") preserves validity (`Papers.arxiv_1810_02769.sound_r3_repaired`), is derivable from `(A0)`, `(R0)`, `(R2)`, and `(R5)` alone (`Papers.arxiv_1810_02769.provable_r3_repaired_from_r2_r5`), and restores full soundness (`Papers.arxiv_1810_02769.soundness`), consistency (`Papers.arxiv_1810_02769.consistent_corgal`), and completeness (`Papers.arxiv_1810_02769.completeness`).
2. **Conjunction clause in `Size` for the PAL composition step (`main.tex:505`, `564-590`):**
   `main.tex:505` defines $\mathrm{Size}(\varphi \wedge \psi) = \mathrm{Size}(\varphi) + \mathrm{Size}(\psi) + 1$ alongside $\mathrm{Size}([\psi]\varphi) = \mathrm{Size}(\psi) + 3 \cdot \mathrm{Size}(\varphi)$. All four inequalities of Proposition 2.21 / B.7 (`main.tex:530-542`, `822-834`) and all four explicit cases of Proposition 2.24 (`main.tex:574-582`) hold literally for this exact `<^{Size}_{[,], [\langle\rangle]}` (`Papers.arxiv_1810_02769.measure_*` and `Papers.arxiv_1810_02769.truthHyp_imp_truthCond_*`). However, on the PAL composition reduction $[\tau][\psi]\chi \mapsto [\tau \wedge [\tau]\psi]\chi$, additive conjunction size fails to decrease when $\mathrm{Size}(\tau) \ge 6 \cdot \mathrm{Size}(\chi)$ (`Papers.arxiv_1810_02769.not_lt_pubAnn_pubAnn_counterexample`). Replacing the conjunction clause with $\mathrm{altSize}(\varphi \wedge \psi) = \max(\mathrm{altSize}(\varphi), \mathrm{altSize}(\psi)) + 1$ yields the well-founded complexity order `Formula.AltLT`, which decreases across all 13 formula shapes (`Papers.arxiv_1810_02769.altTruthHyp_imp_truthCond`) and proves the Truth Lemma (`Papers.arxiv_1810_02769.truth_lemma`) and Completeness (`Papers.arxiv_1810_02769.completeness`).
3. **Standing hypotheses:**
   Following `main.tex:72`, the agent type `A` is finite (`[Fintype A]`) and the propositional variable type `P` is countable (`[Countable P]`) and non-empty (`[Nonempty P]`, so propositional $\bot$ and $\top$ are defined as standard abbreviations). The Figure 2 invalidity results (`prop:calcounter` and Corollary at `main.tex:423-425`) are formalized uniformly for any finite agent type `A` containing three distinct agents `a, b, c` and any proposition type `P` containing three distinct variables `p, q, r`.

## Module Structure

- `Papers/arxiv_1810_02769/Syntax.lean` — Languages $\mathcal{L}_{EL}$, $\mathcal{L}_{PAL}$, $\mathcal{L}_{RGAL}$, $\mathcal{L}_{CoRGAL}$, Goldblatt necessity forms, group announcements $\mathcal{L}_{EL}^G$, propositional tautology semantics, complexity measures (`size`, `groupDepth`, `coalDepth`, `LT`, `altSize`, `AltLT`), and countability.
- `Papers/arxiv_1810_02769/Semantics.lean` — Epistemic frames, models, pointed models, updates $M^\varphi$, model isomorphisms, satisfaction, validity, dual and alternative semantic equivalences, and the Train Example (`main.tex:108-111`).
- `Papers/arxiv_1810_02769/Axiomatics.lean` — Repaired `CoRGAL` axiomatisation `Provable`, literal `LiteralProvable`, soundness of `A0`–`A11` and `R0`–`R6`, compiling disproof of literal `(R3)`, consistency, derivable PAL `[τ]` K-axiom, and necessity-form monotonicity (Lemma 2.15).
- `Papers/arxiv_1810_02769/Properties.lean` — PAL-to-EL translation `palTranslate` (Definition 2.9), Propositions 2.10–2.13, and the 4-world counterexample model (Figure 2) proving Proposition 2.14 and its Corollary.
- `Papers/arxiv_1810_02769/Completeness.lean` — Infinitary theories, closure of $x + \varphi$, $K_a x$, $[\varphi] x$ (Proposition 2.17), consistency characterization (Proposition 2.18), Lindenbaum Lemma (Lemma 2.19), Proposition 2.21, canonical model $M^C$, Truth Lemma (Propositions 2.24–2.25), and completeness (Proposition 2.26).
- `Papers/arxiv_1810_02769/CoalitionLogic.lean` — Coalition Logic `CLProvable` (`C0`–`C5`, `R0`, `R1`), validity of `CL` axioms and rules, subsumption `CL ⊆ CoRGAL` (Appendix A), and concrete intended-domain non-vacuity witnesses.
- `Papers/arxiv_1810_02769.lean` — Root export module for `Papers.arxiv_1810_02769`.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_1810_02769.*`) |
| :--- | :--- |
| Definition 2.1 (Language, L74–89) | `ELFormula`, `PALFormula`, `Formula`, `Formula.IsEL`, `Formula.IsPAL`, `Formula.IsRGAL` |
| Definition 2.2 (Necessity forms, L93–99) | `NecessityForm`, `NecessityForm.subst` |
| Train example (L108–111, Fig. 1) | `trainModel`, `train_example_pubAnn`, `train_example_coalAnn_ab` |
| Definition 2.3 (Epistemic model, L115–125) | `EpistemicFrame`, `EpistemicModel`, `PointedModel`, `Formula.update` |
| Definition 2.4 (`def:corgalsemantics`, L131–154) | `Formula.Satisfies`, `Formula.Valid`, `Formula.satisfies_groupAnn_iff`, `Formula.satisfies_coalAnn_iff` |
| Dual & alternative semantics (L158–184) | `Formula.satisfies_groupAnnDual_iff`, `Formula.satisfies_coalAnnDual_iff`, `Formula.satisfies_coalAnn_iff_groupAnnDual`, `Formula.satisfies_coalAnnDual_iff_groupAnn` |
| Definition 2.5 (`def::axiomatisation`, L192–239) | `Provable` (repaired `(R3')`), `LiteralProvable` (literal `(R3)`) |
| Definition 2.6 (Soundness & completeness, L243–245) | `IsSound`, `IsComplete` |
| Proposition 2.7 (`prop:validity`, L249–258) | `valid_a10`, `valid_a11` |
| Proposition 2.8 / B.1 (`prop::soundness` / `prop::app1`, L260–266, 678–710) | `sound_r3_repaired`, `sound_r4`, `sound_r5`, `sound_r6`, `soundness`; counterexample to literal `(R3)`: `ruleR3_not_sound`, `literalProvable_bot`, `literalProvable_not_sound` |
| Definition 2.9 (`def:translation`, L278–308) | `palTranslate`, `satisfies_palTranslate` |
| Proposition 2.10 (`prop:axiom`, L310–332) | `valid_coalAnnDual_imp_groupAnn` |
| Proposition 2.11 / B.2 (`prop:one` / `prop:oneapp`, L338–345, 712–726) | `valid_coalAnnDual_union` |
| Proposition 2.12 / B.3 (`prop:two` / `prop:twoapp`, L349–356, 728–756) | `valid_coalAnnDual_coalAnnDual_imp` |
| Proposition 2.13 (`prop::app2`, L362–368) | `valid_coalAnnDual_coalAnnDual_union_imp` |
| Proposition 2.14 (`prop:calcounter`, L383–418, Fig. 2) | `counterModel`, `counterModel_satisfies_union`, `counterModel_not_satisfies_seq`, `not_valid_coalAnnDual_union_imp_seq` |
| Corollary (L423–425) | `not_valid_coalAnn_compl_union_imp_seq` |
| Lemma 2.15 / B.4 (`lemma::2` / `lemma::2app`, L433–440, 758–775) | `necessityForm_mono` |
| Definition 2.16 (`def:theory`, L444–447) | `IsTheory`, `IsConsistent`, `IsMaximal`, `IsMaximalConsistentTheory` |
| Proposition 2.17 / B.5 (`prop::mct` / `prop::mctapp`, L451–458, 777–808) | `addFormula`, `knowTheory`, `pubAnnTheory`, `IsTheory.addFormula_isTheory`, `IsTheory.knowTheory_isTheory`, `IsTheory.pubAnnTheory_isTheory` |
| Proposition 2.18 / B.6 (`prop::consistency` / `prop::consistencyapp`, L460–467, 810–820) | `corgal_addFormula_consistent_iff` |
| Lemma 2.19 (Lindenbaum, `prop:lindenbaum`, L471–496) | `lindenbaum` |
| Definition 2.20 & Order (L500–527) | `Formula.size`, `Formula.groupDepth`, `Formula.coalDepth`, `Formula.LT`, `Formula.lt_wf`, `Formula.altSize`, `Formula.AltLT`, `Formula.altLT_wf` |
| Proposition 2.21 / B.7 (`prop:measure` / `prop:measureapp`, L530–546, 822–847) | `measure_groupAnn`, `measure_pubAnn_groupAnn`, `measure_coalAnn`, `measure_pubAnn_coalAnn` |
| Definition 2.22 (Canonical model, L548–556) | `CanonicalWorld`, `canonicalModel` |
| Definition 2.23 (`P(φ)`, `H(φ)`, L558–562) | `TruthCond`, `TruthHyp`, `AltTruthHyp` |
| Proposition 2.24 (`prop::ph`, L564–583) | `truthHyp_imp_truthCond_groupAnn`, `truthHyp_imp_truthCond_pubAnn_groupAnn`, `truthHyp_imp_truthCond_coalAnn`, `truthHyp_imp_truthCond_pubAnn_coalAnn`, `altTruthHyp_imp_truthCond`, `not_lt_pubAnn_pubAnn_counterexample` |
| Proposition 2.25 (`prop::truth`, L587–590) | `truth_lemma` |
| Proposition 2.26 (`prop::completeness`, L594–602) | `completeness`, `isComplete_corgal`, `provable_iff_valid` |
| Definition A.1 (`CL` axiomatisation, L625–649) | `CLProvable` |
| Proposition A.2 (`CoRGAL` contains `CL`, L651–674) | `valid_c1`–`valid_c5`, `sound_cl_r1`, `cl_sound`, `corgal_contains_cl` |
