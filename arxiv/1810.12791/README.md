# Logarithmic Bounds for Roth's Theorem via Almost-Periodicity (`arXiv:1810.12791`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas F. Bloom and Olof Sisask, *"Logarithmic bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`, Discrete Analysis 2019:4, 20 pp.), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Thomas F. Bloom and Olof Sisask, *"Logarithmic bounds for Roth's theorem via almost-periodicity"* (`arXiv:1810.12791`, published 10 May 2019 in *Discrete Analysis* 2019:4, `bloomsisask2019.tex`).

### 1. Unbounded Radius in Lemma 6.6 (`bloomsisask2019.tex`, lines 595–600)

- **Source statement**: Lemma 6.6 states that for $\delta, \nu \in (0, 1]$, a regular Bohr set $B = \mathrm{Bohr}(\Gamma, \rho) \subset G$ of rank $d$, and $X \subset B$, there exist $\Lambda \subset \widehat{G}$ and $\rho'$ with $|\Lambda| \ll \delta^{-2} \log(2/\mu_B(X))$ and $\rho' \gg \rho \nu \delta^2 / (d^2 \log(2/\mu_B(X)))$ such that $|1 - \gamma(t)| \le \nu$ for all $\gamma \in \mathrm{Spec}_\delta(\mu_X)$ and $t \in \mathrm{Bohr}(\Gamma \cup \Lambda, \rho')$.
- **Note**: Because $|1 - \gamma(x)| \le 2$ for every character $\gamma \in \widehat{G}$ and every $x \in G$, any Bohr set $B = \mathrm{Bohr}(\Gamma, \rho)$ with $\rho \ge 2$ equals the entire group $G$ and satisfies the regularity condition trivially for arbitrarily large $\rho > 2$ (whereas Lemma 4.2 explicitly assumed $\rho \le 2$). When $\nu < 2$ and $\mathrm{Spec}_\delta(\mu_X)$ contains a non-trivial character, any valid sub-Bohr set $B'$ must exclude points where $|1 - \gamma(t)| > \nu$, forcing $\rho' < 2$, while $\rho \nu \delta^2 / (d^2 \log(2/\mu_B(X))) \to \infty$ as $\rho \to \infty$.
- **Compiling counterexample**: `Papers.arxiv_1810_12791.not_localChang_unbounded_radius` (`Papers/arxiv_1810_12791/LocalChang.lean`), taking $G = \mathbb{Z}/2\mathbb{Z}$, $X = \{0\}$, $\delta = 1$, $\nu = 1/2$, and $B = \mathrm{Bohr}(\{\chi_{\mathrm{sgn}}\}, R)$ with $R = \max(3, 4 \log 4 / c_2 + 1)$.
- **Amended formalization**: `Papers.arxiv_1810_12791.localChang_sanders` (`Papers/arxiv_1810_12791/LocalChang.lean`) replaces $\rho$ by $\min(\rho, 2)$ (and $d$ by $\max(1, d)$) in the radius lower bound, which agrees with the chordal-radius regime $\rho \le 2$ of Lemma 4.2 and holds unconditionally for all $\rho > 0$.

### 2. Boundary Parameters and Sub-Bohr Order in Proposition 5.7 (`bloomsisask2019.tex`, lines 294, 474–475, 484)

- **Source statement**: Case (i) of Proposition 5.7 (line 474) writes $T(A) \ge \exp(-C d \log(d / \alpha)) |A|^2$ for $A \subset B$ of relative density at least $\alpha$ in a regular Bohr set $B$ of rank $d$ and radius $\rho$. Case (ii) (line 475) asserts a regular sub-Bohr set $T \le B$ of rank at most $d + C \alpha^{-1} \log(2/\alpha)^4$ and radius at least $c \rho \alpha^{C \log(2/\alpha)} / d^5$ with $\|1_A * \mu_T\|_\infty \ge \frac{9}{8}\alpha$, and the proof (line 484) applies Proposition 5.5 with $B' = 2 \cdot B^{(2)}$.
- **Discrepancies**:
  - *(a) Boundary density $\alpha = 1$ and rank $d \in \{0, 1\}$ (line 474)*: When $d = 1$ and $\alpha = 1$, $\log(d / \alpha) = \log 1 = 0$, so the stated right-hand side evaluates to $\exp(0) |A|^2 = |A|^2$, asserting that every element of $A \times A$ extends to a three-term progression in $A$. Similarly, at $d = 0$ ($B = G$), $d \log(d / \alpha) = 0$ gives $T(A) \ge |A|^2$.
  - *(b) Sub-Bohr order $T \le B$ in Case (ii) (lines 294, 475, 484)*: Under Definition 4.1 (line 294), $B' \le B$ requires $\Gamma(B) \subseteq \Gamma(B')$, whereas $2 \cdot B^{(2)} = \mathrm{Bohr}(\Gamma^{1/2}, \rho(B^{(2)}))$ has frequency set $\Gamma^{1/2}$ which need not contain $\Gamma$ (and adding $\Gamma$ would increase the rank bound from $d + d'$ to $2d + d'$). Thus applying Proposition 5.5 to $2 \cdot B^{(2)}$ at line 484 produces $T \le 2 \cdot B^{(2)}$ with $T \subseteq B$ as sets and $\rho(T) \le \rho(B)$, rather than $T \le B$.
- **Compiling counterexamples**:
  - `Papers.arxiv_1810_12791.not_mainIterator_log_div_alpha` (`Papers/arxiv_1810_12791/BoundaryCounterexamples.lean`), taking $G = \mathbb{Z}/5\mathbb{Z}$, $B = \mathrm{Bohr}(\{\chi_1\}, 3/2) = \{-1, 0, 1\}$ (regular of rank $d = 1$), and $A = B$ ($\alpha = 1$), where $T(A) = 5 < 9 = |A|^2$ and $\|1_A * \mu_T\|_\infty \le 1 < 9/8$ for every Bohr set $T$.
  - `Papers.arxiv_1810_12791.not_dilateTwo_narrow_le_self` (`Papers/arxiv_1810_12791/BoundaryCounterexamples.lean`), taking $G = \mathbb{Z}/5\mathbb{Z}$ and the regular rank-$1$ Bohr set $B = \mathrm{Bohr}(\{\chi_1\}, 3/2)$ of radius $3/2 > 0$, where $2 \cdot B_\tau \not\le B$ for every $\tau \in \mathbb{R}$.
- **Amended formalization**: `Papers.arxiv_1810_12791.mainIterator` (`Papers/arxiv_1810_12791/MainIterator.lean`) writes $\max(1, d) \log(2 \max(1, d) / \alpha)$ in place of $d \log(d / \alpha)$ (and inherits $\min(\rho, 2)$ and $\max(1, d)^5$ in the radius lower bound), and records the exact conclusion produced by the proof: `(T ≤ B ∨ ∃ B₂ ≤ B, T ≤ B₂.dilateTwo hodd) ∧ T.toFinset ⊆ B.toFinset ∧ T.radius ≤ B.radius`.

### 3. Unnormalized Logarithm $\log(1 / \alpha)^C$ in Theorem 5.8 (`bloomsisask2019.tex`, line 492)

- **Source statement**: Theorem 5.8 states $T(A) \ge \exp(-C \alpha^{-1} \log(1 / \alpha)^C) |A|^2$ for a subset $A \subset G$ of density at least $\alpha$ in an odd-order finite abelian group $G$ (whereas Theorem 2.1 at line 175 writes $\log(2 / \alpha)$, and the proof at line 498 uses $\log(2 / \alpha)^7$).
- **Note**: Whenever $\alpha > 1 / e$, $\log(1 / \alpha) < 1$, so raising $\log(1 / \alpha)$ to the $C$-th power decreases the penalty as $C$ grows. In particular, for $G = \mathbb{Z}/3\mathbb{Z}$ and $A = \{0, 1\}$ ($\alpha = 2 / 3$), only the two constant triples $(0, 0, 0)$ and $(1, 1, 1)$ satisfy $x + z = 2 y$ in $A$, giving $T(A) = 2$ and $|A|^2 = 4$, whereas for every $C > 0$ we have $C \cdot \frac{3}{2} (\log(3/2))^C \le \frac{3}{2 e (-\log\log(3/2))} < \frac{15}{22} < \log 2$, so $\exp(-C \alpha^{-1} \log(1 / \alpha)^C) |A|^2 > 2 = T(A)$.
- **Compiling counterexample**: `Papers.arxiv_1810_12791.not_rothCounting_log_one_div_alpha` (`Papers/arxiv_1810_12791/BoundaryCounterexamples.lean`), taking $G = \mathbb{Z}/3\mathbb{Z}$, $A = \{0, 1\}$, and $\alpha = 2 / 3$ for any $C > 0$.
- **Amended formalization**: `Papers.arxiv_1810_12791.rothCounting` (`Papers/arxiv_1810_12791/RothTheorem.lean`) follows Theorem 2.1 (line 175) and the proof of Theorem 5.8 (line 498) by writing $\log(2 / \alpha)$.

### 4. Small-Group Regime in Theorem 2.1 (`bloomsisask2019.tex`, lines 173–177)

- **Source statement**: Theorem 2.1 deduces that if $G$ is a finite abelian group of odd order and $A \subset G$ has density $\alpha \ge (\log\log |G|)^C / \log |G|$ (with $C \ge 1$), then $A$ contains a non-trivial three-term arithmetic progression.
- **Note**: On groups of very small order, the threshold $(\log\log |G|)^C / \log |G|$ can fall below the density of a progression-free subset: specifically, for $G = \mathbb{Z}/3\mathbb{Z}$ and $A = \{0, 1\}$ ($\alpha = 2/3$), we have $\log 3 > 1$ and $\log\log 3 > 0$, yet $(\log\log 3)^C / \log 3 \le 1/5 < 2/3$ for every $C \ge 1$ while $A$ contains no non-trivial three-term progression.
- **Compiling counterexample**: `Papers.arxiv_1810_12791.not_roth_nonTrivial_threeAP_of_card_three` ($G = \mathbb{Z}/3\mathbb{Z}$, $A = \{0, 1\}$, $C \ge 1$) in `Papers/arxiv_1810_12791/BoundaryCounterexamples.lean`.
- **Amended formalization**: `Papers.arxiv_1810_12791.roth_nonTrivial_threeAP_of_density_ge` (`Papers/arxiv_1810_12791/RothTheorem.lean`) includes the explicit lower bound $16 \le |G|$ (where $\log\log |G| > 1$).

## Source & Attribution

- **Title**: *Logarithmic bounds for Roth's theorem via almost-periodicity*
- **Author(s)**: Thomas F. Bloom, Olof Sisask
- **Copyright**: Copyright © 2019 Thomas F. Bloom, Olof Sisask (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.12791 (`arXiv:1810.12791v2`, received 30 October 2018; published 10 May 2019); DOI: https://doi.org/10.19086/da.7884; Discrete Analysis, 2019:4, 20 pp.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying formalization notes are an AI-generated mathematical formalization adapted from the published source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems from the compiled manuscript (`bloomsisask2019.tex`, `arXiv:1810.12791`, *Discrete Analysis* 2019:4) are formalized with zero `sorry`s and proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every declaration in this formalization is scoped inside `namespace Papers.arxiv_1810_12791` across the modules under `Papers/arxiv_1810_12791/`. Minor boundary-parameter adjustments needed for unconditional validity at extremal parameter values (such as $\rho > 2$, $d \in \{0, 1\}$, $|G| < 16$, and $\alpha \in \{2/3, 1\}$) are documented with compiling counterexamples in `## Formalization Notes` and formalized in `Papers/arxiv_1810_12791/BoundaryCounterexamples.lean` and `Papers/arxiv_1810_12791/LocalChang.lean`.

## Section-to-Module Mapping

| Source Section & Item | Lean Module & Declarations |
|:--- |:--- |
| Section 1, Theorem 1.1 ($r_3(N) \ll N (\log\log N)^C / \log N$) | `RothTheorem.lean`: `addRothNumber_Icc_one`, `rothNumberNat_bound`, `roth_o_one` |
| Section 2, Notation & $T(A,B,C) = \langle 1_A * 1_C, 1_{2 \cdot B} \rangle$ | `Defs.lean`: `indFn`, `normMeasFn`, `addConv`, `normEllP`, `normLP`, `finSupNorm`, `innerProd`, `setDilationTwo`, `threeAPCount`, `threeAPCountSelf`, `threeAPCount_eq_innerProd_addConv` |
| Section 2, Theorem 2.1 (Roth's theorem, counting version) | `RothTheorem.lean`: `rothCounting`, `roth_nonTrivial_threeAP_of_density_ge` |
| Section 3, Theorem 3.1 (Finite-field density increment) | `FiniteFieldAP.lean`: `densityIncrement_finiteField` |
| Section 3, Theorem 3.2 (Subspace $L^p$-almost-periodicity) | `FiniteFieldAP.lean`: `almostPeriodicity_subspace` |
| Section 3, Lemma 3.3 (Low-norm finite-field increment) | `FiniteFieldAP.lean`: `densityIncrement_finiteField_lowNorm` |
| Section 3, Lemma 3.4 (High-norm finite-field increment) | `FiniteFieldAP.lean`: `densityIncrement_finiteField_highNorm` |
| Section 4, Definition 4.1 & Lemma 4.2 (Bohr sets & size bounds) | `BohrSets.lean`: `BohrSet`, `SubBohrSet`, `BohrSet.card_ge_radius_div_two_pi_pow`, `BohrSet.card_narrow_ge` |
| Section 4, Definition 4.3 & Lemma 4.4 (Regularity) | `BohrSets.lean`: `BohrSet.IsRegular`, `BohrSet.exists_regular_narrow` |
| Section 4, Definition 4.5 & Lemma 4.6 (Set-dilation $2 \cdot B$) | `BohrSets.lean`: `BohrSet.dilateTwo`, `BohrSet.dilateTwo_narrow_eq`, `BohrSet.IsRegular.dilateTwo` |
| Section 4, Theorem 4.7 ($L^p$-almost-periodicity on Bohr sets) | `BohrAP.lean`: `almostPeriodicity_bohr`, `almostPeriodicity_bohr_avg` |
| Section 5, Proposition 5.1 (High-$L^{2m}$ Bohr density increment) | `DensityIncrement.lean`: `densityIncrement_bohr_highNorm` |
| Section 5, Proposition 5.2 (Low-$L^{2m}$ Bohr density increment) | `LowNormIncrement.lean`: `densityIncrement_bohr_lowNorm` |
| Section 5, Lemma 5.3 (Deviation to density increment) | `DensityIncrement.lean`: `deviation_to_densityIncrement` |
| Section 5, Proposition 5.5 (Two-set iterator) | `TwoSetIterator.lean`: `twoSetIterator` |
| Section 5, Lemma 5.6 (Bourgain's two-scales lemma) | `TwoSetIterator.lean`: `twoScales_bourgain` |
| Section 5, Proposition 5.7 (Main iterator) | `MainIterator.lean`: `mainIterator` |
| Section 5, Theorem 5.8 (Iterative counting bound) | `RothTheorem.lean`: `rothCounting` |
| Section 6, Lemma 6.1 & Appendix B, Lemma B.1 (Random sampling) | `RandomSampling.lean` & `MeasureAP.lean`: `lintegral_abs_empiricalIndicatorConv_sub_haarIndicatorConv_pow_two_mul_le`, `lintegral_abs_empiricalIndicatorConv_sub_haar_pow_two_mul_le`, `almostPeriodicity_randomSample` |
| Section 6, Definitions 6.2–6.4 & Theorem 6.5 (Invariant measures) | `MeasureAP.lean`: `addTranslateFn`, `addTranslateMeasure`, `IsAddSetInvariantPair`, `addPowFinset`, `almostPeriodicity_invariantMeasure`, `almostPeriodicity_invariantMeasure_finite` |
| Section 6, Lemma 6.6 (Chang–Sanders local spectrum lemma) | `LocalChang.lean`: `localChang_sanders`, `not_localChang_unbounded_radius` |
| Section 6, Theorem 6.7 (Bohr-compatible measure almost-periodicity) | `BohrCompatibleAP.lean`: `almostPeriodicity_bohrCompatible` |
| Section 6, Lemma 6.8 (Regular Bohr $\ell^p$ truncation) | `BohrAP.lean`: `normEllP_le_narrow_add_infty` |
| Appendix A, Theorem A.1 (Global $L^p$-almost-periodicity) | `GlobalAP.lean`: `almostPeriodicity_Lp_global`, `chang_dissociated_card_le` |
| Appendix B, Lemma B.2 & Proposition B.3 (Binomial central moments & polynomial bound) | `BinomialMoments.lean`: `binomialCentralMomentSum_recurrence`, `binomialCentralMomentSum_le_eval_binomMomentBoundPoly`, `centralMoment_le_eval_binomMomentBoundPoly`, `binomialCentralMomentSum_div_pow_two_mul_le`, `integral_abs_sub_pow_two_mul_le_of_hasLaw_binomial`, `integral_abs_div_sub_pow_two_mul_le_of_hasLaw_binomial` |
| Appendix B, Proposition B.4, Lemma B.5 & Proposition B.6 (Stirling recurrence & $\nu_r$ bounds) | `StirlingMoments.lean`: `binomMomentBoundPoly`, `binomMomentBoundPoly_eq_sum_stirlingSecondAssoc2`, `degree_binomMomentBoundPoly`, `natDegree_binomMomentBoundPoly`, `stirlingSecondAssoc2_eq_sum_choose`, `eval_binomMomentBoundPoly_two_mul_le` |
| Boundary parameter counterexamples | `BoundaryCounterexamples.lean`: `not_rothCounting_log_one_div_alpha`, `not_roth_nonTrivial_threeAP_of_card_three`, `not_mainIterator_log_div_alpha`, `not_dilateTwo_narrow_le_self` |
