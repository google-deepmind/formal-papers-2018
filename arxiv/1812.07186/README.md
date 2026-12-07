# Lean 4 Formalization of `arXiv:1812.07186`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Amritam Das, Sachin Shivakumar, Siep Weiland, and Matthew Peet,
*"Representation and Stability Analysis of PDE-ODE Coupled Systems"* (`arXiv:1812.07186`,
submitted 2018-12-18).

All results are proved in Lean 4 (`v4.36.0`, `module` system) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero extra axioms, and zero
megatheorems. Every compiled definition, lemma, and theorem in `ifacconf.tex` (up to
`\end{document}` at line 1605; numbered under `ifacconf.cls`'s shared flat counter across
`thm`, `defn`, and `lem`: Theorem 1, Definition 2, Theorem 3, Lemma 4, Lemma 5, Lemma 6,
Lemma 7, Theorem 8, Definition 9, Theorem 10) is formalized on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers, incorporating four locally repairable statement clarifications
documented with standard-Lean-axiom counterexamples in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Representation and Stability Analysis of PDE-ODE Coupled Systems*
- **Author(s)**: Amritam Das, Sachin Shivakumar, Siep Weiland, Matthew Peet
- **Copyright**: Copyright © 2018 Amritam Das, Sachin Shivakumar, Siep Weiland, Matthew Peet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.07186 (`arXiv:1812.07186v3`, submitted 2018-12-18); arXiv math.OC (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and README documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source formalized: Amritam Das, Sachin Shivakumar, Siep Weiland, Matthew Peet,
*"Representation and Stability Analysis of PDE-ODE Coupled Systems"*, `arXiv:1812.07186`
(submitted 2018-12-18). All citations below refer strictly to the compiled source in
`ifacconf.tex` prior to `\end{document}` at line 1605 (excluding commented-out drafts and
post-`\end{document}` text), using the compiled `ifacconf.cls` numbering (shared flat counter
across `thm`, `defn`, and `lem`, and flat equation numbers `(1)`–`(66)`).

Every statement discrepancy below is locally repairable: the formalization proves the sharp
amended statements together with all downstream theorems in `Papers/arxiv_1812_07186/`, and
establishes explicit counterexamples to the unamended literal statements strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
[`ErrataCounterexamples.lean`](Papers/arxiv_1812_07186/ErrataCounterexamples.lean) (§§1–3) and
[`PositivityErrata.lean`](Papers/arxiv_1812_07186/PositivityErrata.lean) (§4).

---

### 1. Invertibility of `B_c B_d` vs. Full Row Rank of `B_c`

- **Compiled locations**: Section 1–2.2 (`ifacconf.tex:164, 237`, boundary specification),
  Lemma 6 (Eqs. (23)–(32), `ifacconf.tex:513, 546`), Lemma 7 (Eqs. (33)–(35),
  `ifacconf.tex:648`), Theorem 8 (Eqs. (37)–(39), `ifacconf.tex:719`), and Theorem 10
  (Eqs. (41)–(43), `ifacconf.tex:905-926`, via Lemmas 6 and 7).
- **Note**: The compiled text states only that $B_c \in \mathbb{R}^{2n_{\mathrm{p}} \times
  4n_{\mathrm{p}}}$ has full row rank ($2 n_{\mathrm{p}}$), while Lemma 6 Eq. (31)
  (`ifacconf.tex:546`) defines
  $$B_f(\eta) = (B_c B_d)^{-1} B_c \begin{bmatrix} 0 \\ (b-\eta) I \\ 0 \\ I \end{bmatrix}.$$
  Full row rank of $B_c$ does not guarantee that the square matrix $B_c B_d \in
  \mathbb{R}^{2n_{\mathrm{p}} \times 2n_{\mathrm{p}}}$ is invertible, nor that a state
  $z \in W^{2,2}[a,b]$ satisfying $B_c z_b = 0$ is uniquely determined by $z_{ss}$.
- **Lean counterexamples** (`ErrataCounterexamples.lean`, standard Lean axioms):
  - `Papers.arxiv_1812_07186.neumannBC_rank` and
    `Papers.arxiv_1812_07186.erratum_bc_fullRowRank_not_unit`: for $[a, b] = [0, 1]$,
    $n_{\mathrm{p}} = 1$, and the pure Neumann boundary matrix `neumannBC` enforcing
    $z_s(0) = z_s(1) = 0$, `Matrix.rank neumannBC = 2` (full row rank), yet
    `¬ IsUnit (neumannBC * boundaryBd 0 1 1)` because $\det(B_c B_d) = 0$.
  - `Papers.arxiv_1812_07186.erratum_neumann_nonunique_state`: the constant profiles
    $w_0(s) \equiv 0$ and $w_1(s) \equiv 1$ in $W^{2,2}([0,1]; \mathbb{R})$ both satisfy
    `neumannBC z_b = 0` and $z_{ss} = 0$, yet represent distinct elements of $L_2^1[0,1]$, so no
    linear operator on $(x, z_{ss})$ can recover $[x; z]$.
- **Formalization**: Require `IsUnit (Bc * boundaryBd a b nₚ)` in Lemma 6
  (`fundamental_identity_state_and_deriv`, `fundamental_identity_state_and_deriv_wkp`), Lemma 7
  (`coupled_fundamental_representation`, `coupled_fundamental_representation_wkp`), Theorem 8
  (`lk_derivative`, `lk_derivative_wkp`), and Theorem 10 (`hasGrowthBound_of_lmi`,
  `exponential_stability_of_lmi`, `exponential_stability_of_lmi_wkp`). All Dirichlet and mixed
  Dirichlet–Neumann boundary matrices in Section 6 and the semigroup witness satisfy this
  invertibility hypothesis (`thermoMechanicalBC_isUnit_BcBd`,
  `reactionDiffusionDirichletBC_isUnit_BcBd`, `reactionDiffusionMixedBC_isUnit_BcBd`,
  `dirichletBC1_isUnit_BcBd`).

---

### 2. Placement of `B₁(s) L₄ C_a`, `B₁(s) L₄ C_b`, and `B₁(s) L₄ C₃` in Lemma 7

- **Compiled locations**: Lemma 7 (unnumbered operator display at `ifacconf.tex:674-686`),
  Appendix A (`ifacconf.tex:1190-1202` and Eq. (56) at `ifacconf.tex:1269-1280`).
- **Note**: In the coupled PDE dynamics (Eqs. (7) and (10), `ifacconf.tex:225-227, 267`), the
  feedback operator $\mathcal{B} L_4 \mathcal{C}$ evaluates as
  $$(\mathcal{B} L_4 \mathcal{C} \mathbf{z})(s)
    = B_1(s) L_4 \left( C_1 \mathbf{z}_b + \int_a^b \big(C_a(\eta)\mathbf{z}(\eta)
      + C_b(\eta)\mathbf{z}_s(\eta)\big)\,\mathrm{d}\eta \right),$$
  which integrates over $\eta \in [a, b]$ rather than multiplying pointwise at $s$. However, the
  literal operator decomposition in Lemma 7 (`ifacconf.tex:674-686` and Appendix A
  `ifacconf.tex:1190-1202, 1269-1280`) places $B_1(s) L_4 C_a(s)$ and $B_1(s) L_4 C_b(s)$ into
  the pointwise multiplier slot $D(s)$ of the left composition factors
  $\mathcal{P}_{\{A+B L_1 C, B L_2 C_a, B_1 L_3 C, A_0 + B_1 L_4 C_a, 0, 0\}}$ and
  $\mathcal{P}_{\{0, B L_2 C_b, 0, A_1 + B_1 L_4 C_b, 0, 0\}}$, and adds $B_1(s) L_4 C_3(s)$ to the
  pointwise multiplier $Y(s)$ of the composite PI operator. (Note also the minor typo in
  Appendix A at `ifacconf.tex:1256-1260`, which writes $[\mathcal{C}_a \mathbf{z}](s):= \int_a^b
  C_a(s) \mathbf{z}(s)\,\mathrm{d}s$.)
- **Lean counterexample** (`ErrataCounterexamples.lean`, standard Lean axioms):
  - `Papers.arxiv_1812_07186.erratum_lemma6_literal_mismatch`: on `erratumFeedbackSys`
    ($\dot{z}(s) = \int_0^1 z(\eta)\,\mathrm{d}\eta$ on $[0,1]$ with $B_1 = 1$, $L = I_2$ of full
    row rank $2$, $C_a = 1$, all other coefficients zero, and invertible Dirichlet boundary
    matrix `dirichletBC1`) and the quadratic Dirichlet profile `quadDirichletW22`
    ($z(s) = \frac{1}{2}s(s-1)$), the true coupled operator evaluates to the constant function
    $-\frac{1}{12}$, whereas `piOp zero_le_one erratumFeedbackSys.literalCoupledPIParams (0, z_{ss})`
    reduces to $z \neq -\frac{1}{12}$. By contrast, the repaired parameter bundle
    `erratumFeedbackSys.coupledPIParams` agrees identically with `erratumFeedbackSys.coupledOpApply`.
- **Formalization**: Move $B_1(s) L_4 C_a(\eta)$, $B_1(s) L_4 C_b(\eta)$, and $B_1(s) L_4 C_3(\eta)$
  out of the pointwise $D(s)$ / $Y(s)$ slots and into both integral kernel slots
  $R_1(s, \eta) = R_2(s, \eta)$ of `coupledLeftStatePIParams`, `coupledLeftDerivPIParams`, and
  `coupledDirectPIParams` (`PdeOdeSystem.coupledPIParams` in
  [`FundamentalIdentities.lean`](Papers/arxiv_1812_07186/FundamentalIdentities.lean)).

---

### 3. Unhatted `(M, N₁, N₂)` in Theorem 10 Eq. (41)

- **Compiled locations**: Theorem 10 Eq. (41) (`ifacconf.tex:908-912`, specifically line 911),
  contrasted with Theorem 8 (`ifacconf.tex:746-757`) and the proof of Theorem 10
  (`ifacconf.tex:1074`).
- **Note**: The second line of Eq. (41) (`ifacconf.tex:911`) writes the second cone membership
  condition as
  $$-\big(\hat{K}, \hat{L}, \hat{L}^{\top}, M, N_1, N_2\big)
    - \epsilon \big(I, 0, 0, 0, T_1, T_2\big) \in \Phi_{d_1, d_2},$$
  printing unhatted $(M, N_1, N_2)$ instead of the symmetrized hatted components
  $(\hat{M}, \hat{N}_1, \hat{N}_2) = (M + \bar{M}, N_1 + \bar{N}_1, N_2 + \bar{N}_2)$ appearing in
  Theorem 8 (`ifacconf.tex:746-754`) and used in the proof itself (`ifacconf.tex:1074`). Because
  the one-sided product $(K, L_1, L_2, M, N_1, N_2)$ is generally not self-adjoint, the unhatted
  operator need not be self-adjoint and therefore cannot lie in $\Phi_{d_1, d_2}$ (every operator
  in $\Phi_{d_1, d_2}$ is self-adjoint by `piOp_piAdjoint_eq_of_inPositiveCone`).
- **Lean counterexample and repaired feasibility** (`ErrataCounterexamples.lean`, standard Lean
  axioms):
  - `Papers.arxiv_1812_07186.erratum_thm8_literal_not_inPositiveCone`: for the scalar
    reaction-advection-diffusion PDE-ODE system `erratumAdvectionSys` ($\dot{x} = -x$,
    $z_t = -z + z_s + z_{ss}$ on $[0,1]$ with Dirichlet boundary conditions `dirichletBC1`,
    $L = I_2$ of full row rank $2$, and invertible $B_c B_d$) and
    $K = \text{identityPIParams } 0\ 1\ 1\ 1$, the quadratic form of
    `literalLmiDerivPIParams erratumAdvectionSys K eps` is asymmetric on the pair
    `quadDirichletW22`, `cubicDirichletW22` (evaluating to $-\frac{2}{45}$ vs. $-\frac{17}{360}$),
    proving `¬ InPositiveCone zero_le_one d₁ d₂ (literalLmiDerivPIParams ...)` for all
    $\epsilon \in \mathbb{R}$ and $d_1, d_2 \in \mathbb{N}$.
  - `Papers.arxiv_1812_07186.erratumAdvectionSys_repaired_inPositiveCone`: on the exact same
    system `erratumAdvectionSys` and $K = \text{identityPIParams } 0\ 1\ 1\ 1$ with
    $\epsilon = \frac{1}{2}$, both $K - \epsilon I$ and the repaired
    `lmiDerivPIParams erratumAdvectionSys K (1 / 2)` belong to $\Phi_{0, 2}$.
- **Formalization**: Use the full symmetrized Lyapunov derivative parameters
  `lyapunovDerivPIParams` (`(\hat{K}, \hat{L}, \hat{L}^{\top}, \hat{M}, \hat{N}_1, \hat{N}_2)`) in
  `lmiDerivPIParams` and `exponential_stability_of_lmi` / `exponential_stability_of_lmi_wkp`
  ([`LMIStability.lean`](Papers/arxiv_1812_07186/LMIStability.lean)).

---

### 4. Scaling, Transpose, and Swapped Blocks in Theorem 3 Eq. (15)

- **Compiled locations**: Theorem 3 Eq. (15) (`ifacconf.tex:383-444`), specifically lines
  `389, 392, 395` and the proof steps at `ifacconf.tex:437-440`.
- **Discrepancies**: Expanding $\langle w, T w \rangle_{\mathbb{R}^m \times L_2[a,b]}$ for the
  lifted vector $w(s) = (x_1, Z_1(s) x_2(s), \int_a^s Z_2(s, \eta) x_2(\eta)\,\mathrm{d}\eta,
  \int_s^b Z_2(s, \eta) x_2(\eta)\,\mathrm{d}\eta)$ yields a quadratic form
  $\langle (x_1, x_2), \mathcal{P}_{\{P, Q, Q^{\top}, S, R_1, R_2\}} (x_1, x_2) \rangle$ whose
  literal equations in Eq. (15) (`ifacconf.tex:389, 392, 395`) contain three local discrepancies:
  1. **Missing interval length factor $(b - a)$ in $P$ (`ifacconf.tex:389`)**: the integral
     $\int_a^b x_1^{\top} T_{11} x_1\,\mathrm{d}s$ equals $(b - a)\, x_1^{\top} T_{11} x_1$, whereas
     `ifacconf.tex:389` omits $(b - a)$ and prints $P = T_{11}$ (and the proof at
     `ifacconf.tex:437-440` confuses the pointwise $\mathbb{R}^m$ inner product with an integral
     over $[a, b]$). Whenever $b - a > 1$, literal $P = T_{11}$ can violate $\mathcal{P} \succcurlyeq 0$.
  2. **Spurious transpose $Z_1^{\top}(\eta)$ in $R_1$ and $R_2$ (`ifacconf.tex:392, 395`)**: the
     literal text prints $Z^{\top}(\eta, s) T_{42} Z^{\top}(\eta)$ in $R_1(s, \eta)$ and
     $Z^{\top}(\eta, s) T_{24} Z^{\top}(\eta)$ in $R_2(s, \eta)$. Because $Z_1(\eta) \in
     \mathbb{R}^{d_1 \times n}$ and $T_{\bullet 2}$ has $d_1$ columns, the product
     $T_{\bullet 2} Z_1^{\top}(\eta)$ is non-conformable unless $d_1 = n$, and fails positivity
     even when $d_1 = d_2 = n = 2$.
  3. **Swapped $T_{32}$ and $T_{24}$ in $R_2$ (`ifacconf.tex:395`)**: the literal text prints
     $Z^{\top}(s) T_{32} Z(s, \eta) + Z^{\top}(\eta, s) T_{24} Z^{\top}(\eta)$ in $R_2(s, \eta)$,
     interchanging $T_{32} \in \mathbb{R}^{d_2 \times d_1}$ and
     $T_{24} \in \mathbb{R}^{d_1 \times d_2}$. This is non-conformable whenever $d_1 \neq d_2$ and
     breaks positivity even when $d_1 = d_2 = n = 1$.
- **Lean counterexamples** (`PositivityErrata.lean`, using `literalPiOfGramData`, standard Lean
  axioms):
  - `Papers.arxiv_1812_07186.erratum_thm2_literal_scale_neg`: on $[0, 2]$ with
    $m = n = d_1 = d_2 = 1$, $v = (1, 1, 0, 0)^{\top}$, $T = v v^{\top} \succcurlyeq 0$,
    $Z_1 \equiv 1$, $Z_2 \equiv 0$, $x_1 = 1$, and $z \equiv -1$, the literal operator
    `literalPiOfGramData` gives quadratic form $-1 < 0$ (whereas repaired `piOfGramData` gives $0$).
  - `Papers.arxiv_1812_07186.erratum_thm2_literal_transpose_neg`: on $[0, 1]$ with $m = 1$,
    $n = d_1 = d_2 = 2$, $v = (0; e_0; e_0; e_0)$, $T = v v^{\top} \succcurlyeq 0$,
    $Z_1 = \begin{bmatrix} 0 & 1 \\ 10 & 0 \end{bmatrix}$, $Z_2 = I_2$, $x_1 = 0$, and
    $z \equiv (1, -1)^{\top}$, `literalPiOfGramData` gives quadratic form $-9 < 0$ (repaired: $0$).
  - `Papers.arxiv_1812_07186.erratum_thm2_literal_swap_neg`: on $[0, 1]$ with
    $m = n = d_1 = d_2 = 1$, $v = (0, 1, 0, -1)^{\top}$, $T = v v^{\top} \succcurlyeq 0$,
    $Z_1(s) = s(1 - s)$, $Z_2(s, \eta) = s$, $x_1 = 0$, and $z \equiv 1$, `literalPiOfGramData`
    gives quadratic form $-\frac{1}{60} < 0$ (repaired: $0$).
- **Formalization**: Define `piOfGramData` in [`PositivityDefs.lean`](Papers/arxiv_1812_07186/PositivityDefs.lean) with
  `P = (b - a) • T₁₁`, untransposed `Z₁(η)` in `R₁` and `R₂`, and `(T₂₄, T₃₂)` in `R₂`, and prove
  `inner_piOp_gramData_eq`, `inner_piOp_gramData_nonneg`, and `inner_piOp_nonneg_of_inPositiveCone`
  in [`Positivity.lean`](Papers/arxiv_1812_07186/Positivity.lean). (Note that in Section 6.1 and `SemigroupWitness.lean`,
  $b - a = 1$ and $d_1 = n = 1$, where the three repairs do not affect the constructed cones.)

---

### Notation Disambiguations

The following minor notational collisions in `ifacconf.tex` are disambiguated directly in the
formalization without affecting theorem validity:

1. Lemma 7 Eq. (35) (`ifacconf.tex:688`) and Appendix A Eqs. (52), (54) (`ifacconf.tex:1204, 1219`)
   write $B_c(s)$ in the definition of $C_3(s)$ where $B_f(s)$ from Lemma 6 Eq. (31)
   (`ifacconf.tex:546`) is meant (since $B_c$ is the constant boundary matrix).
2. Theorem 8 (`ifacconf.tex:753-760`, Eq. (39)) and Theorem 10 (`ifacconf.tex:915-922`, Eq. (42))
   reuse $L_1, L_2$ for blocks of the intermediate composition product $(K, L_1, L_2, M, N_1, N_2)$
   (overloading the interconnection blocks $L_1, L_2$ in Eq. (9), `ifacconf.tex:249`), and write
   $U_1$ for the matrix block $U$ of Lemma 7 (`ifacconf.tex:675`).
3. Theorem 10 (`ifacconf.tex:907`) prints $P \in \mathbb{R}^{n_{\mathrm{o}}}$ (intended as
   $\mathbb{R}^{n_{\mathrm{o}} \times n_{\mathrm{o}}}$) and $d_1, d_2 \in \mathbb{Z}$ (taken as
   nonnegative polynomial degrees $d_1, d_2 \in \mathbb{N}$).
4. Section 2.2 (`ifacconf.tex:237`) prints $C_a(s), C_b(s) \in \mathbb{R}^{m_{\mathrm{p}} \times
   n_{\mathrm{p}}}$ and $C_1 \in \mathbb{R}^{m_{\mathrm{p}} \times 4n_{\mathrm{p}}}$ instead of the
   PDE output dimension $p_{\mathrm{p}}$ (`ifacconf.tex:222, 227, 259`); `PdeOdeSystem`
   (`FundamentalIdentities.lean`) types $C_1, C_a, C_b$ with output dimension $p_{\mathrm{p}}$.
5. Lemma 5 (`ifacconf.tex:485`) writes $x \in \mathbb{R}^m, y \in L_2^n([a, b])$ in prose before
   displaying the inner product Eq. (20) on $\mathbb{R}^m \times L_2^n[a, b]$; `inner_piOp_eq` and
   `inner_piOp_left_eq` quantify over $u, v \in \mathbb{R}^m \times L_2^n[a, b]$ matching Eq. (20)
   and Appendix D.

## Canonical Carriers & Imported Infrastructure

- **State spaces**: `StateVec n := EuclideanSpace ℝ (Fin n)`,
  `L2State a b n := MeasureTheory.Lp (StateVec n) 2 (volume.restrict (Icc a b))`, and
  `CoupledState a b m n := WithLp 2 (StateVec m × L2State a b n)`.
- **Sobolev & semigroup carriers**:
  - `TauCeti.Semigroups.StronglyContinuousSemigroup` and bounded-perturbation / similarity /
    product semigroup API (`TauCeti.Analysis.Semigroups.*`), together with
    `PaperLib.Analysis.Semigroups.Spectral` and
    `PaperLib.Analysis.Semigroups.CommutingPerturbation`.
  - `TauCeti.Wkp` and `PaperLib.Analysis.Sobolev.OneDimensionalHigher` (`W22Vec` bridge in
    `SobolevBridge.lean`).
  - `TauCeti.PDE.dirichletSemigroupL2` / `dirichletLaplacianL2` and
    `PaperLib.Analysis.PDE.DirichletSemigroup.Basic` (`SemigroupWitness.lean`).
  - `PaperLib.LinearAlgebra.Matrix.DiagDominant` (`Examples.lean`).

## Module Map

Lean namespace: `Papers.arxiv_1812_07186` (`Papers/arxiv_1812_07186/*.lean`).

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1812_07186/Defs.lean) | `StateVec`, `L2State`, `CoupledState`, `PIParams` (`ContinuousOn` kernels, Definition 2), `piEvalFst`, `piEvalSnd`, `PIParams.selfAdjoint`, `PIParams.id`, `PIParams.ofPolynomial` |
| [`OperatorBounds.lean`](Papers/arxiv_1812_07186/OperatorBounds.lean) | Bounded linear PI operator `piOp hab K : CoupledState a b m n →L[ℝ] CoupledState a b m n`, evaluation (`piOp_apply_fst`, `piOp_apply_snd_ae`), linearity |
| [`OperatorAlgebra.lean`](Papers/arxiv_1812_07186/OperatorAlgebra.lean) | Entrywise matrix interval integrals, triangular/rectangular Fubini lemmas, `piCompose` (Lemma 4), `piAdjoint` (Lemma 5) |
| [`OperatorIdentities.lean`](Papers/arxiv_1812_07186/OperatorIdentities.lean) | `piOp_eq_of_eqOn`, Hilbert-space adjoint identities `inner_piOp_eq` and `inner_piOp_left_eq` (Lemma 5), `piOp_selfAdjoint_symmetric` |
| [`OperatorComposition.lean`](Papers/arxiv_1812_07186/OperatorComposition.lean) | Operator composition identity `piOp_comp` (Lemma 4) |
| [`SemigroupStability.lean`](Papers/arxiv_1812_07186/SemigroupStability.lean) | `hasGrowthBound_of_lyapunov` and `isUniformlyExponentiallyStable_of_lyapunov` (Theorem 1 / Curtain–Zwart Lyapunov criterion) |
| [`PositivityDefs.lean`](Papers/arxiv_1812_07186/PositivityDefs.lean) | `GramIdx`, `PositivityGramData`, `piOfGramData` (Theorem 3), `IsPolynomialBasis`, positive cone `InPositiveCone` ($\Phi_{d_1, d_2}$, Definition 9), `gramLift` |
| [`Positivity.lean`](Papers/arxiv_1812_07186/Positivity.lean) | Quadratic form identity `inner_piOp_gramData_eq`, positivity `inner_piOp_gramData_nonneg`, and `inner_piOp_nonneg_of_inPositiveCone` (Theorem 3) |
| [`PositivityErrata.lean`](Papers/arxiv_1812_07186/PositivityErrata.lean) | Literal Eq. (15) (`ifacconf.tex:389-398`) parameterization `literalPiOfGramData` and standard-Lean-axiom counterexamples for Theorem 3 (`erratum_thm2_literal_scale_neg`, `erratum_thm2_literal_transpose_neg`, `erratum_thm2_literal_swap_neg`) |
| [`FundamentalIdentities.lean`](Papers/arxiv_1812_07186/FundamentalIdentities.lean) | `PdeOdeSystem`, `W22Function`, Lemma 6 (`fundamental_identity_state_and_deriv`), amended Lemma 7 (`coupled_fundamental_representation`), and literal `literalCoupledPIParams` |
| [`SobolevBridge.lean`](Papers/arxiv_1812_07186/SobolevBridge.lean) | Canonical `W22Vec` carrier (`Fin nₚ → TauCeti.Wkp ... 2 2`), `W22Function.ofWkp`, `W22Vec.ofContDiffOn`, and `_wkp` versions of Lemmas 6 and 7 |
| [`LMIStability.lean`](Papers/arxiv_1812_07186/LMIStability.lean) | `identityPIParams`, `fundamentalGramPIParams`, `lyapunovDerivAsymPIParams`, `lyapunovDerivPIParams`, `lmiDerivPIParams`, Theorem 8 (`lk_derivative` / `_wkp`), and amended Theorem 10 (`exponential_stability_of_lmi` / `_wkp`) |
| [`Examples.lean`](Papers/arxiv_1812_07186/Examples.lean) | Section 6.1 thermo-mechanical LMI proof (`thermoMechanical_exponential_stable`) and Section 6.2 chemical diffusion-reaction model (`odeAhmadi_exponentially_stable`, `reactionDiffusionCoupledSystem`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_1812_07186/ErrataCounterexamples.lean) | Standard-Lean-axiom counterexamples for discrepancies 1–3 (`erratum_bc_fullRowRank_not_unit`, `erratum_neumann_nonunique_state`, `erratum_lemma6_literal_mismatch`, `erratum_thm8_literal_not_inPositiveCone`, `erratumAdvectionSys_repaired_inPositiveCone`) |
| [`SemigroupWitness.lean`](Papers/arxiv_1812_07186/SemigroupWitness.lean) | Concrete unbounded Dirichlet PDE-ODE semigroup (`dirichletCoupledWitnessSemigroup`) satisfying every hypothesis of Theorem 10 (`dirichletCoupledWitnessSemigroup_stable`) |

## Source Correspondence

| Source item (`ifacconf.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Fig. 1 (`ifacconf.tex:140-146`), Eqs. (5)–(12) (`ifacconf.tex:205-289`) | `PdeOdeSystem`, `PdeOdeSystem.pdeOutput`, `PdeOdeSystem.coupledOpApply` | Input-output feedback interconnection `v = L₁ w + L₂ y`, `u = L₃ w + L₄ y` matching `Figure/PDE-ODE.eps` / `Figure/PDE-ODE.eps.png` |
| Theorem 1 (Eq. (13), `ifacconf.tex:313-350`) | `hasGrowthBound_of_lyapunov`, `isUniformlyExponentiallyStable_of_lyapunov` | Universe-polymorphic real Hilbert-space stability theorem |
| Definition 2 (Eq. (14), `ifacconf.tex:369-378`) | `PIParams`, `piEvalFst`, `piEvalSnd`, `piOp` | `ContinuousOn` kernel regularity generalizes bounded polynomial kernels on `[a, b]` |
| Theorem 3 (Eq. (15), `ifacconf.tex:383-444`) | `PositivityGramData`, `piOfGramData`, `inner_piOp_gramData_eq`, `inner_piOp_nonneg_of_inPositiveCone` | Exact Gram-matrix quadratic form factorization with `P = (b - a) • T₁₁`, `Z₁(η)` in `R₁, R₂`, and `(T₂₄, T₃₂)` in `R₂` per `## Formalization Notes` §4 |
| Lemma 4 (Eqs. (16)–(17), `ifacconf.tex:447-469`, App. C `1478-1557`) | `piCompose`, `piOp_comp` | Closed under composition with explicit six-kernel formula |
| Lemma 5 (Eqs. (20)–(21), `ifacconf.tex:484-497`, App. D `1558-1603`) | `piAdjoint`, `inner_piOp_eq`, `inner_piOp_left_eq` | Exact Hilbert-space adjoint on `ℝ^m × L₂^n[a, b]` |
| Lemma 6 (Eqs. (23)–(32), `ifacconf.tex:512-559`) | `fundamentalStatePIParams`, `fundamentalDerivPIParams`, `fundamental_identity_state_and_deriv`, `fundamental_identity_state_and_deriv_wkp` | Strengthened boundary hypothesis `IsUnit (Bc * boundaryBd a b nₚ)` per `## Formalization Notes` §1 |
| Lemma 7 (Eqs. (33)–(35), `ifacconf.tex:647-696`, App. A `1162-1314`) | `PdeOdeSystem.coupledPIParams`, `coupled_fundamental_representation`, `coupled_fundamental_representation_wkp` | Places `B₁ L₄ C_*` feedback into integral kernels `R₁, R₂` per `## Formalization Notes` §2 |
| Theorem 8 (Eqs. (37)–(39), `ifacconf.tex:717-888`, App. B `1316-1477`) | `lyapunovDerivAsymPIParams`, `lyapunovDerivPIParams`, `lk_derivative`, `lk_derivative_wkp` | Exact Lyapunov derivative PI form |
| Definition 9 (Eq. (40), `ifacconf.tex:897-904`) & Theorem 10 (Eqs. (41)–(43), `ifacconf.tex:905-1097`) | `IsPolynomialBasis`, `InPositiveCone`, `lmiDerivPIParams`, `hasGrowthBound_of_lmi`, `exponential_stability_of_lmi`, `exponential_stability_of_lmi_wkp` | Uses hatted `(\hat{M}, \hat{N}_1, \hat{N}_2)` per `## Formalization Notes` §3 and `IsUnit (Bc * boundaryBd a b nₚ)` |
| Section 6.1 (Eqs. (44)–(47), `ifacconf.tex:1102-1115`) | `thermoMechanicalBC`, `thermoMechanicalSystem`, `thermoLyapunovK`, `thermo_pos_cone`, `thermo_deriv_cone`, `thermoMechanical_exponential_stable` | Exact rational LMI certificate in `\Phi_{0, 1}` with `\epsilon = 1/2` |
| Section 6.2 (Eqs. (48)–(49), `ifacconf.tex:1117-1150`) | `odeAhmadiA`, `odeAhmadiB`, `odeAhmadiC`, `odeAhmadi_exponentially_stable`, `reactionDiffusionDirichletBC`, `reactionDiffusionMixedBC`, `reactionDiffusionCoupledSystem`, `reactionDiffusion_coupledOpApply` | Proves ODE exponential stability (`odeAhmadi_exponentially_stable`), boundary invertibility, and coupled PDE-ODE equations; numerical MATLAB/SOSTOOLS sweeps over `\lambda` in the text supply no closed-form SOS Gram matrices |

## Notes on Section 6 and Non-Vacuity

- **Section 6 numerical implementations (`ifacconf.tex:1099-1151`)**: Section 6 reports MATLAB/SOSTOOLS
  feasibility tests without printing explicit Gram matrices or Lyapunov parameters. For Section 6.1,
  [`Examples.lean`](Papers/arxiv_1812_07186/Examples.lean) constructs an explicit exact rational Lyapunov certificate
  (`thermoLyapunovK`) and Gram matrices in $\Phi_{0, 1}$ and proves `thermoMechanical_exponential_stable`.
  For Section 6.2, `Examples.lean` formalizes the full 4-state molecular transport ODE and coupled
  reaction-diffusion system, proves ODE exponential stability via diagonal dominance (`odeAhmadi_exponentially_stable`),
  and verifies invertibility of both Dirichlet and mixed boundary matrices.
- **Unbounded semigroup witness**: [`SemigroupWitness.lean`](Papers/arxiv_1812_07186/SemigroupWitness.lean) builds a concrete
  unbounded strongly continuous semigroup `dirichletCoupledWitnessSemigroup` on
  $\mathbb{R}^1 \times L_2^1[0, 1]$ from `TauCeti.PDE.dirichletSemigroupL2` and bounded perturbation,
  proving `W^{2,2}` domain regularity, exact generator coincidence with `coupledOpApply`, explicit
  rational LMI certificates in $\Phi_{0, 2}$, and unconditional Theorem 10 exponential stability
  (`dirichletCoupledWitnessSemigroup_stable`).
- **Scope**: Formalized in `Papers/arxiv_1812_07186/` (`namespace Papers.arxiv_1812_07186`),
  building on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. See
  [Formalization Notes](#formalization-notes) for the four amended statement discrepancies and
  counterexamples.
