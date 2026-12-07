# Inverter Probing for Power Distribution Network Topology Processing

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical framework and deterministic theorems of
Cavraro and Kekatos (*"Inverter Probing for Power Distribution Network Topology Processing"*,
`arXiv:1802.06027v3`).

## Formalization Notes

All items below refer strictly to the compiled LaTeX source
`Final_main.tex` of `arXiv:1802.06027v3` (submitted 2018-02-16, last revised 2019-02-20)
before `\end{document}`. Each discrepancy is accompanied by a compiling Lean 4 counterexample on
genuine network/matrix objects satisfying all standing assumptions of the paper, together with the
amended statement proved in the formalization.

---

### 1. Section II-A: Root-Depth Indexing `d_m := |A_m|` vs. `k = 0, ..., d_m`

- **Source text (`Final_main.tex`, lines 198–204)**:
  Defines node depth as `d_m := |\mcA_m|` (with `m \in \mcA_m`), while immediately indexing
  ancestors `\alpha_m^k` and level sets `\mcN_m^k` over `k = 0, \dots, d_m` (including
  `\alpha_m^{k+1}` for `k \le d_m - 1` and `\mcN_m^{d_m} = \mcD_m`).
- **Note**:
  Because `0 \in \mcA_m` and `m \in \mcA_m`, every node has `|\mcA_m| = \mathrm{dist}(0, m) + 1 \ge 1`.
  Thus no vertex has depth `0` under `|\mcA_m|`, and a path with `|\mcA_m|` vertices has only
  `|\mcA_m| - 1` positive-depth steps; indexing `0 \le k \le |\mcA_m|` outruns the `|\mcA_m|`
  elements of `\mcA_m`.
- **Lean witness**:
  `Papers.arxiv_1802_06027.exists_no_vertex_card_ancestorFinset_eq_zero` in
  [`TreeLevelSets.lean`](Papers/arxiv_1802_06027/TreeLevelSets.lean) on the 2-vertex tree `(pathGraph 2, 0)`, showing that
  no vertex has `ancestorFinset` cardinality `0`, whereas root distance `vertexLength 0` takes values
  `0` and `1`.
- **Amended form**:
  Set `d_m := \mathrm{dist}(0, m) = |\mcA_m| - 1` (`SimpleGraph.vertexLength o m`), under which the
  root has depth `0`, `\alpha_m^0 = 0`, `\alpha_m^{d_m} = m`, and Lemma 1, Lemma 3,
  Corollary 1, and Lemma 4 hold verbatim.

---

### 2. Section II-B (Lemma 2(iii)) & Section III-B (Theorem 1 proof): Direction of Resistance Increment and Proof Indices

- **Source text (`Final_main.tex`, line 250; lines 430–435)**:
  Lemma 2(iii) states that for `n \in \mcN_m^k` and `s \in \mcN_m^{k+1}`,
  `[R_o]_{mn} = [R_o]_{ms} + r_{(\alpha_m^k, \alpha_m^{k+1})} > [R_o]_{ms}`. The proof of Theorem 1
  similarly writes `r_\ell(\mcG) = [R]_{\alpha_m^k m} - [R]_{\alpha_m^{k+1} m}` for
  `k \in \{0, \dots, d_m^k\}`.
- **Note**:
  By Eq. (4), `[R_o]_{mn}` sums line resistances along
  `\mcA_m \cap \mcA_n`. For `n \in \mcN_m^k` and `s \in \mcN_m^{k+1}`, Lemma 1(ii) gives
  `\mcA_m \cap \mcA_n = \mcA_{\alpha_m^k} \subsetneq \mcA_{\alpha_m^{k+1}} = \mcA_m \cap \mcA_s`,
  which contains one fewer edge—namely `(\alpha_m^k, \alpha_m^{k+1})`. Therefore `[R_o]_{ms}` is
  strictly larger than `[R_o]_{mn}`:
  `[R_o]_{ms} = [R_o]_{mn} + r_{(\alpha_m^k, \alpha_m^{k+1})} > [R_o]_{mn}`.
  In the proof of Theorem 1, besides reversing the sign in `[R]_{\alpha_m^k m} - [R]_{\alpha_m^{k+1} m}`,
  the upper index `d_m^k` stands for `d_m - 1`, and at `k = 0` the substation root `\alpha_m^0 = 0`
  is not an index of the reduced resistance matrix `R` (so `r_{(0, \alpha_m^1)} = [R]_{\alpha_m^1, m}`).
- **Lean witness**:
  `Papers.arxiv_1802_06027.erratum_lemma2_iii_counterexample` in
  [`TreeReconstruction.lean`](Papers/arxiv_1802_06027/TreeReconstruction.lean) on the 3-bus rooted path `pathGraph 3` (root
  `0`) with unit edge resistances (`k = 1`, leaf `m = 2`, `n = 1 \in \mcN_2^1`, `s = 2 \in \mcN_2^2`),
  proving `[R_o]_{2,1} = 1 < 2 = [R_o]_{2,2}` while `[R_o]_{2,1} = 1 \neq 3 = [R_o]_{2,2} + w(1, 2)`.
- **Amended form**:
  `Papers.arxiv_1802_06027.treeResistanceMatrix_mem_levelSet_succ` and
  `Papers.arxiv_1802_06027.treeResistanceMatrix_mem_levelSet_one` in
  [`TreeReconstruction.lean`](Papers/arxiv_1802_06027/TreeReconstruction.lean), used to prove
  `Papers.arxiv_1802_06027.probing_identifiable_of_rootedLeaves_subset` (Theorem 1) in
  [`IdentifiabilityVerifiability.lean`](Papers/arxiv_1802_06027/IdentifiabilityVerifiability.lean).

---

### 3. Section III-D: Swapped Lagrange Multipliers `M_3^k` and `M_2^k` in `Θ_2^{k+1}` and `Θ_3^{k+1}`

- **Source text (`Final_main.tex`, lines 501–505, 515–527, and 559–563)**:
  In the four-copy ADMM split Eq. (24), multipliers `M_2, M_3, M_4` correspond
  respectively to `\Theta_1 = \Theta_2`, `\Theta_1 = \Theta_3`, and `\Theta_1 = \Theta_4`, as written
  in the dual updates Eq. (28) (`M_j^{k+1} = M_j^k + \Theta_1^{k+1} - \Theta_j^{k+1}`
  for `j = 2, 3, 4`). However, the displayed primal updates for `\Theta_2^{k+1}` and `\Theta_3^{k+1}`
  (Eq. (26)) swap the multipliers, placing `M_3^k` in `\Theta_2^{k+1}` and `M_2^k` in
  `\Theta_3^{k+1}`.
- **Note**:
  When `M_2^k \neq M_3^k`, evaluating the `\Theta_2`-update with `M_3^k` produces a matrix that fails
  to minimize the augmented-Lagrangian `\Theta_2`-subproblem associated with `\Theta_1 = \Theta_2`
  and `M_2^k`.
- **Lean witness**:
  `Papers.arxiv_1802_06027.erratum2_admm_multiplier_swap_counterexample` in
  [`Algorithms.lean`](Papers/arxiv_1802_06027/Algorithms.lean) for `N = 2` with `\Theta_1 = I`, `M_2 = 0`, `M_3 = I`,
  `\rho = 2`, `\mu = 1`, verifying that the swapped proximal update gives a distinct
  positive-definite matrix with strictly larger `\Theta_2`-subproblem objective.
- **Amended form**:
  Pair `M_2^k` with `\Theta_2^{k+1}` (`Papers.arxiv_1802_06027.isMinOn_logDetProx`,
  `Papers.arxiv_1802_06027.logDetProx_obj_eq_iff`) and `M_3^k` with `\Theta_3^{k+1}`
  (`Papers.arxiv_1802_06027.isMinOn_offDiagPriorProj`) in [`Algorithms.lean`](Papers/arxiv_1802_06027/Algorithms.lean).

---

### 4. Section III-D (following Eq. (26)): Missing `m \neq n` Guard in the `\Gamma_{mn} = 0` Branch of `\Theta_3^{k+1}`

- **Source text (`Final_main.tex`, lines 528–535)**:
  Defines the closed-form solution to Eq. (26) piecewise with first branch
  `[\Theta_3]_{mn}^{k+1} = 0` if `\Gamma_{mn} = 0`, and `m \neq n` only on the second branch
  `\Gamma_{mn} \neq 0, m \neq n`.
- **Note**:
  The constraint set `\mcS(\tbGamma)` constrains only off-diagonal entries `m \neq n` and places no
  restriction on diagonal entries `m = n`. When `\Gamma_{mm} = 0`, the literal piecewise formula
  zeroes diagonal entries `[\Theta_3]_{mm}^{k+1}` instead of leaving them equal to
  `[\Theta_1]_{mm}^{k+1} + [M_3]_{mm}^k`, failing to minimize the Frobenius distance over
  `\mcS(\tbGamma)`.
- **Lean witness**:
  `Papers.arxiv_1802_06027.erratum2_paperOffDiagPriorProj_counterexample` in
  [`Algorithms.lean`](Papers/arxiv_1802_06027/Algorithms.lean) with prior `Γ : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ`
  defined by `Γ u v = 0` on the diagonal (`u = v`) and `Γ u v = 1` off the diagonal (`u ≠ v`),
  and `Y = I : Matrix (Fin 2) (Fin 2) ℝ`, proving that the literal update evaluates to `0` with
  strictly larger Frobenius error than `offDiagPriorProj Γ I = I`.
- **Amended form**:
  Guard the `\Gamma_{mn} = 0` branch with `m \neq n` (equivalently place `m = n` first):
  `Papers.arxiv_1802_06027.offDiagPriorProj`, `Papers.arxiv_1802_06027.isMinOn_offDiagPriorProj`,
  and `Papers.arxiv_1802_06027.eq_offDiagPriorProj_iff` in [`Algorithms.lean`](Papers/arxiv_1802_06027/Algorithms.lean).

---

### 5. Section IV-C (Eq. (32) and Eq. (33)): Box Constraint Domain `[0, 1]^N` vs. `[0, 1]^{L_e}`

- **Source text (`Final_main.tex`, lines 634–645)**:
  Both the relaxed verification problem Eq. (32) and the PGD step Eq. (33) state
  the box constraint as `\bb \in [0, 1]^N, \mathbf{1}^\top \bb = N`.
- **Note**:
  The line-status vector `\bb` indexes the `L_e` existing lines (`\bb \in \{0, 1\}^{L_e}` in
  Eq. (30b) and gradient entries `[\bg(\bb)]_\ell` over `\ell \in \mcL_e`), not the `N`
  non-root buses. Whenever `L_e > N` (any meshed infrastructure), `[0, 1]^N` does not match the
  dimension of `\bb`; moreover, any vector in `[0, 1]^N` summing to `N` must equal `\mathbf{1}`
  identically.
- **Lean witness**:
  `Papers.arxiv_1802_06027.erratum_tv_rel_box_dim_counterexample` in
  [`VerificationExamples.lean`](Papers/arxiv_1802_06027/VerificationExamples.lean) on a 3-bus triangle (`N = 2`,
  `L_e = 3`), proving `N < L_e`, uniqueness of `\mathbf{1}` on `[0, 1]^N \cap \{\mathbf{1}^\top \bb = N\}`,
  and existence of the fractional interior point `[1, 1/2, 1/2] \in [0, 1]^{L_e}` with
  `\mathbf{1}^\top \bb = 2` and `\Theta(\bb) \succ 0`.
- **Amended form**:
  Use `\bb \in [0, 1]^{L_e}` matching Eq. (30b) (`Papers.arxiv_1802_06027.convexOn_verificationRelaxedObj`
  and `Papers.arxiv_1802_06027.hasDerivAt_verificationRelaxedObj_update` in
  [`Algorithms.lean`](Papers/arxiv_1802_06027/Algorithms.lean)).

---

### 6. Section IV-B (Example 1): Concrete Realization of Omitted Fig. 4

- **Source text (`Final_main.tex`, lines 619–630)**:
  Example 1 refers to `figure/prop3b.pdf` (Fig. 4), which is not included in the staged LaTeX
  source, and asserts a grid with two radial configurations `b₁, b₂`, four candidate leaf nodes,
  a non-leaf probing bus `m` with `\mcD_m(b₁) \neq \mcD_m(b₂)` and `\mcN_m^2(b₁) \neq \mcN_m^2(b₂)`
  yielding unique recovery of `b₁` under Eq. (30), and a probing bus `n` with
  `\mcD_n(b₁) = \mcD_n(b₂)` rendering `b₁` and `b₂` indistinguishable.
- **Formalization choice**:
  `Papers.arxiv_1802_06027.example1_verifiability_witness` in
  [`VerificationExamples.lean`](Papers/arxiv_1802_06027/VerificationExamples.lean) constructs an explicit 7-bus, 7-line
  network (`Option (Fin 6)`, `Fin 7`) with fixed non-switching lines `0, 1, 2, 5, 6` and switchable
  pair `{3, 4}` that satisfies every property asserted in Example 1 (including unique recovery of
  `b₁` over all feasible configurations when probing only non-leaf bus `m = some 1`).

## Source & Attribution

- **Title**: Inverter Probing for Power Distribution Network Topology Processing
- **Authors**: Guido Cavraro and Vassilis Kekatos
- **Source**: [`https://arxiv.org/abs/1802.06027`](https://arxiv.org/abs/1802.06027)
  (`arXiv:1802.06027v3`, submitted 2018-02-16, last revised 2019-02-20; compiled LaTeX source
  `Final_main.tex`)
- **Copyright**: Copyright © 2018 Guido Cavraro and Vassilis Kekatos (retained by the authors under
  the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties
  of any kind (see Section 5 of CC BY 4.0 at
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation & Non-Endorsement**: The Lean 4 modules in
  `Papers/arxiv_1802_06027/` (together with `README.md` and `formalization.yaml`) are an
  AI-generated formalization adapted from the source preprint. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems compile under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or external axioms.

- **Formalized**: All deterministic mathematical definitions, structural equivalences, uniqueness and
  identifiability/verifiability theorems, convex-relaxation properties, closed-form ADMM subproblem
  optimality characterizations, PGD coordinate derivatives, and a concrete realization of Example 1
  in Sections II–IV and the Appendix (Lemma 1, Lemma 2, Proposition 1, Lemma 3, Corollary 1,
  Lemma 4, Theorem 1, Lemma 5, Corollary 2, Assumption 1, Theorem 2, Example 1).
- **Outside deterministic scope**: The probabilistic zero-mean noise / Gaussian statistical
  modeling, BLUE/MLE asymptotic covariance identities (Eq. (15), Eq. (19), Eq. (20)), empirical
  convergence rates of ADMM/PGD, and Section V AC power-flow Monte Carlo tests on the IEEE 13- and
  37-bus feeders are outside the scope of this formalization.

## Section-to-Module Mapping

| Source Section | Contents | Lean Module |
|:--- |:--- |:--- |
| Section II-A, Appendix | Rooted leaves, depth-`k` ancestors, level sets, Lemma 1, Lemma 3, Corollary 1, Lemma 4 | [`TreeLevelSets.lean`](Papers/arxiv_1802_06027/TreeLevelSets.lean) |
| Section II-B, III-A | Incidence matrix (`a₀ = -A 1`), LDF model, `Θ_o⁻¹ = R_o`, positive definiteness | [`RadialPowerFlow.lean`](Papers/arxiv_1802_06027/RadialPowerFlow.lean) |
| Section II-B, III-A | Lemma 2, level-set recovery from resistance columns, `mcM(Γ) ∩ mcT` tree reconstruction | [`TreeReconstruction.lean`](Papers/arxiv_1802_06027/TreeReconstruction.lean) |
| Section III-A, III-C, III-D | Full-Laplacian lift `Φ`, `mcM(Γ)`, `mcT`, `‖Φ(Θ)‖_{1,off} = Tr(Θ Π)`, strict convexity, ADMM split | [`LaplacianRelaxation.lean`](Papers/arxiv_1802_06027/LaplacianRelaxation.lean) |
| Section III-D, IV-A, IV-C | ADMM projections, Sylvester & `log det` updates (Lemma 5), `Θ(b)`, PGD convexity & gradient | [`Algorithms.lean`](Papers/arxiv_1802_06027/Algorithms.lean) |
| Section III, III-B, IV-A, IV-B | Probing designs (`Δ₁`, `Δ₂`), Proposition 1, Theorem 1, Corollary 2, Theorem 2 | [`IdentifiabilityVerifiability.lean`](Papers/arxiv_1802_06027/IdentifiabilityVerifiability.lean) |
| Section IV-B, IV-C | Example 1 concrete realization and `[0, 1]^{L_e}` box-dimension witness | [`VerificationExamples.lean`](Papers/arxiv_1802_06027/VerificationExamples.lean) |
