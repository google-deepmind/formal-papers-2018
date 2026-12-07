# Formalization of `arxiv-1804.09847`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Allysa Lumley, *"Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class Numbers"*, `arXiv:1804.09847v1` (*Mathematika* 65 (2019), 236–271).

## Formalization Notes

Source pinned: Allysa Lumley, *"Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class Numbers"*, `arXiv:1804.09847v1` (`L-functionsFFields-s=1-March2018.tex`, *Mathematika* 65 (2019), 236–271).

Items 1 and 2 below document minor mathematical discrepancies in the compiled preprint (`arXiv:1804.09847v1`), each accompanied by a formal counterexample over the canonical finite field $\mathbb{F}_5 = \mathrm{ZMod}\ 5$ (`|ZMod 5| = 5 ≡ 1 (mod 4)`) proved under standard Lean axioms in `Papers/arxiv_1804_09847/ErrataCounterexamples.lean`, together with the sharp amended theorem and all downstream results. Items 3 and 4 document two technical statement refinements needed to close the complex-moment and large-parameter tail theorems cleanly.

---

### 1. Base-$e$ versus base-$q$ scale in the tail-shift and distribution error bounds

- **Source locations (`arXiv:1804.09847v1`)**:
  - Theorem 1.3, Eq. (1.11) (`L-functionsFFields-s=1-March2018.tex`, lines 206–209): claims that for $0 < \lambda < e^{-\tau}$,
    $$\Phi_{\mathbb{X}}(e^{-\lambda}\tau) = \Phi_{\mathbb{X}}(\tau)(1 + O(\lambda e^{\tau})) \quad\text{and}\quad \Psi_{\mathbb{X}}(e^{-\lambda}\tau) = \Psi_{\mathbb{X}}(\tau)(1 + O(\lambda e^{\tau})).$$
  - Theorem 1.2 (`L-functionsFFields-s=1-March2018.tex`, lines 191–197) and its proof (lines 1482–1495, plus the specialization in Corollary 1.8 at lines 286–295 and 1500–1505): carry the same base-$e$ error factor $e^\tau (\log_q n)^2 \log_2 n / n$ inherited from Eq. (1.11).
- **Reason**: In the function field setting over $\mathbb{F}_q[X]$, the saddle point $\kappa(\tau)$ satisfies $\kappa(\tau) \asymp q^{\tau}$ (as proved in the paper itself via Eq. (4.2) and Theorem 4.1, where the shift error is correctly written $O(\lambda \kappa(\tau))$ for $0 < \lambda < \kappa(\tau)^{-1}$). Because $\ln \Phi_{\mathbb{X}}(e^{-\lambda}\tau) - \ln \Phi_{\mathbb{X}}(\tau) \gtrsim \lambda \kappa(\tau) \asymp \lambda q^{\tau}$ while $q \ge 5 > e$ whenever $q \equiv 1 \pmod 4$, the base-$e$ factor $e^\tau$ (a typographical carryover from the number-field analogues) is strictly too small for large $\tau$ and $\lambda \sim q^{-\tau}$ (or $\lambda = \frac{1}{2} e^{-\tau}$).
- **Formalized counterexamples (standard Lean axioms)**:
  - Non-vacuity of the carrier: `Papers.arxiv_1804_09847.card_zmod_five_mod_four` (`Nat.card (ZMod 5) = 5 ∧ Nat.card (ZMod 5) % 4 = 1`).
  - Upper tail refutation: `Papers.arxiv_1804_09847.counterexample_PhiX_shift_exp_tau` shows that over $\mathbb{F}_5$, for every threshold $\tau_0$ and constant $C > 0$, there exist $\tau \ge \tau_0$ and $0 < \lambda < e^{-\tau}$ with
    $$|\Phi_{\mathbb{X}}(e^{-\lambda}\tau) - \Phi_{\mathbb{X}}(\tau)| > C (\lambda e^\tau) \Phi_{\mathbb{X}}(\tau).$$
  - Lower tail refutation: `Papers.arxiv_1804_09847.counterexample_PsiX_shift_exp_tau` establishes the analogous refutation for $\Psi_{\mathbb{X}}$.
- **Adjusted formulations and downstream proofs**:
  - `Papers.arxiv_1804_09847.PhiX_shift_repaired` and `Papers.arxiv_1804_09847.PsiX_shift_repaired` (`ModelDistribution.lean`): replace $e^\tau$ by $q^\tau$ in Eq. (1.11), proving the $O(\lambda q^\tau)$ shift bound for $0 \le \lambda \le q^{-\tau}$ (complementing `distnsig1X_PhiX_shift` and `distnsig1X_PsiX_shift` with the exact $\kappa(\tau)$ scale).
  - `Papers.arxiv_1804_09847.distfuncchi_upper` and `Papers.arxiv_1804_09847.distfuncchi_lower` (`DistributionAndApps.lean`): prove Theorem 1.2 across $1 \le \tau \le \log_q n - 2\log_2 n - \log_3 n$ with the sharp error term $O(q^\tau (\log_q n)^2 \log_2 n / n)$, matching the upper boundary where $q^\tau (\log_q n)^2 \log_2 n / n \le 1$.
  - `Papers.arxiv_1804_09847.disthD_upper` and `Papers.arxiv_1804_09847.disthD_lower` (`DistributionAndApps.lean`) prove the doubly-exponential class-number tail estimate $\exp(-C_1(\cdot)\, q^{\tau - C_0(\cdot)} / \tau \cdot (1 + O(\log_q \tau / \tau)))$ on $\tau_0 \le \tau \le \log_q g - 2\log_2 g - \log_3 g$ (for an existential threshold $\tau_0 > q$ and genus $n = 2g + 1$), while `Papers.arxiv_1804_09847.disthD_upper_all_tau` and `Papers.arxiv_1804_09847.disthD_lower_all_tau` establish the comparison against $\Phi_{\mathbb{X}}$ and $\Psi_{\mathbb{X}}$ across the full range $1 \le \tau \le \log_q g - 2\log_2 g - \log_3 g$ with error $O(q^\tau (\log_q g)^2 \log_2 g / g)$.

---

### 2. Unquantified $f$-dependence in the square case of Lemma 2.4

- **Source location (`arXiv:1804.09847v1`)**:
  - Lemma 2.4 (`L-functionsFFields-s=1-March2018.tex`, lines 559–564): states for a monic square polynomial $f \in \mathbb{F}_q[X]$,
    $$\sum_{D \in \mathcal{H}_n} \chi_D(f) = |\mathcal{H}_n| \cdot \prod_{P \mid f}\left(1 + \frac{1}{|P|}\right)^{-1} + O\left(\sqrt{|\mathcal{H}_n|}\right),$$
    without displaying an $f$-dependent factor in the error term (or explicitly restricting the implied constant to depend on $f$).
- **Reason**: For a fixed monic square $f$, the error is indeed $O_f(\sqrt{|\mathcal{H}_n|})$ as $n \to \infty$. However, if interpreted uniformly over all monic squares $f \in \mathbb{F}_q[X]$, the claim fails: taking $f = \bigl(\prod_{P \in \mathcal{I}_n} P\bigr)^2$ to be the square of the product of all monic irreducible polynomials of degree at most $n$ forces $\chi_D(f) = 0$ for every $D \in \mathcal{H}_n$, so the left-hand side vanishes identically while the main term $|\mathcal{H}_n| \prod_{\deg P \le n}(1 + |P|^{-1})^{-1} \asymp |\mathcal{H}_n| / n$ exceeds $C \sqrt{|\mathcal{H}_n|}$ for every constant $C > 0$ once $n$ is large.
- **Formalized counterexample (standard Lean axioms)**:
  - `Papers.arxiv_1804_09847.counterexample_orthogonality_isSquare_uniform` (`ErrataCounterexamples.lean`) proves over $\mathbb{F}_5$ that for every $C > 0$ and $n_0 \in \mathbb{N}$, there exist $n \ge n_0$ and a monic square $f \in (\mathrm{ZMod}\ 5)[X]$ such that
    $$\left|\sum_{D \in \mathcal{H}_n} \chi_D(f) - |\mathcal{H}_n| \prod_{P \mid f}\left(1 + \frac{1}{|P|}\right)^{-1}\right| > C \sqrt{|\mathcal{H}_n|}.$$
- **Adjusted formulations and downstream proofs**:
  - `Papers.arxiv_1804_09847.orthogonality_isSquare` (`PrelimAndGRH.lean`, backed by `Polynomial.sum_squarefreeMonicPolysOfNatDegree_quadDirichletChar_of_isSquare_le_sharp` in `PaperLib/NumberTheory/FunctionField/PolyQuadEnsemble.lean`): establishes the explicit uniform bound with the sharp factor $\prod_{P \mid f}(1 - |P|^{-1/2})^{-1}$ and error `Real.sqrt ((Hn Fq n).card : ℝ)` ($\sqrt{|\mathcal{H}_n|}$), which yields the exact fixed-$f$ asymptotic `Papers.arxiv_1804_09847.orthogonality_isSquare_fixed_isBigO` (backed by `Polynomial.isBigO_sum_quadDirichletChar_of_isSquare`) and suffices for all downstream moment calculations (`ComplexMoments.lean`, `MomentsMain.lean`).

---

### 3. Complex-moment error scaling and lower degree cutoffs (`Theorem 1.1`, `Lemma 3.4`, `Corollary 1.7`, `Corollary 1.9`)

- **Source locations (`arXiv:1804.09847v1`)**:
  - Theorem 1.1 (`L-functionsFFields-s=1-March2018.tex`, lines 163–172), Lemma 3.4 (lines 754–762), Corollary 1.7 (lines 275–284), and Corollary 1.9 (lines 340–349).
- **Refinement**:
  - For complex exponents $z \in \mathbb{C}$ with large $|\mathrm{Im}\, z|$, the complex moment $|M(z)| = |\mathbb{E}[L(1, \mathbb{X})^z]|$ can decay rapidly or vanish relative to $\mathbb{E}[L(1, \mathbb{X})^{\mathrm{Re}\, z}]$, so a purely multiplicative error $O(|M(z)| / n^{11})$ cannot hold uniformly across $|z| \le n / (260 \log_q n \ln \log_q n)$. Accordingly, the complex Lean theorems `momLthm`, `relatechitoX`, `momhDthm`, and `momhDRD` scale the $O(n^{-11})$ (or $O(g^{-11})$) error by `momentMainTermReal Fq z.re` ($\mathbb{E}[L(1, \mathbb{X})^{\mathrm{Re}\, z}]$, multiplied by $(q^g)^{\mathrm{Re}\, z}$ in Corollary 1.7 and $(q^{g+1}/(q-1))^{\mathrm{Re}\, z}$ in Corollary 1.9), matching how Section 5 of the preprint applies the moment asymptotic inside Perron contour integrals. For real exponents $r \in \mathbb{R}$, `momentMainTermReal Fq r > 0`, and the paired declarations `momLthm_real`, `relatechitoX_real`, `momhDthm_real`, and `momhDRD_real` retain the literal multiplicative relative error.
  - Each statement also records the explicit threshold $n_0 \ge q + 2$ (or $g_0 \ge q + 2$) so that $\ln(\log_q n) > 0$ in the uniform $z$-range denominator.

---

### 4. Large-$\tau$ lower threshold in the doubly-exponential class-number tail (`Corollary 1.8`)

- **Source location (`arXiv:1804.09847v1`)**:
  - Corollary 1.8 (`L-functionsFFields-s=1-March2018.tex`, lines 286–295).
- **Refinement**:
  - At $\tau = 1$, $\log_q \tau = 0$, and the doubly-exponential $\exp(-C_1(\cdot) q^{\tau - C_0(\cdot)} / \tau \cdot (1 + O(\log_q \tau / \tau)))$ tail expansion relies on the large-$\tau$ saddle-point asymptotic of Theorem 1.3. Thus `Papers.arxiv_1804_09847.disthD_upper` and `Papers.arxiv_1804_09847.disthD_lower` state the doubly-exponential formula for $\tau_0 \le \tau \le \log_q g - 2\log_2 g - \log_3 g$ with an existential lower threshold $\tau_0 > q$, while `disthD_upper_all_tau` and `disthD_lower_all_tau` cover the entire range $1 \le \tau \le \log_q g - 2\log_2 g - \log_3 g$ via direct comparison with $\Phi_{\mathbb{X}}(\tau)$ and $\Psi_{\mathbb{X}}(\tau)$.

## Source & Attribution

- **Title**: *Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class Numbers*
- **Author(s)**: Allysa Lumley
- **Copyright**: Copyright © 2018 Allysa Lumley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.09847 (`arXiv:1804.09847v1`); DOI: https://doi.org/10.1112/S0025579318000396; Mathematika 65 (2019) 236-271
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 27 compiled mathematical items in `L-functionsFFields-s=1-March2018.tex` (1 conjecture statement, 3 corollaries, 15 lemmas, 3 propositions, and 5 theorems) are formalized across the submodules of `Papers.arxiv_1804_09847` (`Papers/arxiv_1804_09847/`). Source-statement discrepancies and technical parameter refinements (including the base-$e$ vs. base-$q$ error factor in Theorem 1.3 / Theorem 1.2 / Corollary 1.8 and the unquantified $f$-dependence in the square case of Lemma 2.4) are documented in [Formalization Notes](#formalization-notes) with formalized counterexamples over $\mathbb{F}_5$ and adjusted formulations proved together with all downstream results.

The four PNG figures in the preprint (`talk_G2_q_equals_5.png`, `talk_G2_q_equals_9.png`, `talk_G_2_minus_G_1_q_equals_5.png`, `talk_G_2_minus_G_1_q_equals_9.png`) are illustrative plots of $G_2$ and $G_2 - G_1$ for $q = 5, 9$ and do not enter any definition or proof.

## Reusable Library Modules (`PaperLib/NumberTheory/FunctionField/`)

Seven paper-independent modules in `PaperLib/NumberTheory/FunctionField/` supply the canonical function-field infrastructure used throughout the paper:

- `PolyMoebius.lean`: polynomial Möbius function $\mu$ on $\mathbb{F}_q[X]$, divisor sums, and squarefree indicator identities.
- `PolyPrimeSums.lean`: polynomial prime-counting function $\pi_q(d)$, Prime Polynomial Theorem, Mertens product asymptotics, and $\Pi_q(M)$.
- `PolyDirichletChar.lean`: Dirichlet characters on $\mathbb{F}_q[X]/(M)$ and quadratic characters $\chi_D$ with quadratic reciprocity.
- `PolyDirichletL.lean`: polynomial Dirichlet $L$-functions $L(s, \chi)$, degree truncation, Euler product, and Weil Riemann Hypothesis bounds.
- `PolyQuadEnsemble.lean`: the squarefree monic ensemble $\mathcal{H}_n$, its cardinality $q^{n-1}(q-1)$, and character-sum orthogonality bounds.
- `QuadraticZeta.lean`: Dedekind zeta functions of quadratic function fields $K_D = \mathbb{F}_q(x)(\sqrt{D})$.
- `QuadraticClassNumber.lean`: Artin's class number formulas for ramified ($\deg D = 2g + 1$) and real ($\deg D = 2g + 2$) quadratic function fields.

## Paper Module Map (`Papers/arxiv_1804_09847/`)

- `Basic.lean`: base-$q$ logarithms (`logQ`, `logQ2`, `logQ3`), $\zeta_{\mathbb{A}}$, $\mathcal{H}_n$, $\chi_D$, $L(1, \chi_D)$, Artin class-number/regulator bridges, `hDConjecture` (Conjecture 1.5), and `basic_zmod_five_witness`.
- `PrelimAndGRH.lean`: Lemma 2.1, Lemma 2.3, Lemma 2.2, Proposition 1.4, and Lemma 2.4.
- `RandomModelBase.lean`, `RandomModelEuler.lean`, `RandomModelMoments.lean`, `RandomModel.lean`: infinite product probability space for $\mathbb{X}(P)$, Lemma 3.5, Euler product $L(1, \mathbb{X})$, $E_P(z)$, $\Phi_{\mathbb{X}}$, $\Psi_{\mathbb{X}}$, moment-Dirichlet identity, and `witness_F5_randomModel`.
- `ComplexMomentsTrunc.lean`, `ComplexMoments.lean`: Lemma 3.2, Lemma 3.1, and Lemma 3.3 (Section 3.1 $S_2$ non-square sum estimate).
- `MomentsMain.lean`: Lemma 3.4, Theorem 1.1, Corollary 1.7, and Corollary 1.9.
- `ModelOscillatory.lean`, `ModelSaddleCrit.lean`: Lemma 4.3, periodic functions $G_1, G_2, C_0, C_1$, critical point `saddleCritC0` ($c \approx 1.28377$), and tight bounds on $-C_1(q^{\{\log_q r\}})$.
- `ModelLogMGF.lean`, `ModelLogMGFDeriv.lean`, `ModelLogMGFAsymp.lean`, `ModelLogMGFScale.lean`, `ModelLogMGFExpansionShell.lean`, `ModelLogMGFExpansionCore.lean`: $\mathcal{L}(r)$ and $\mathcal{L}_{\Psi}(r)$ with $C^3$ regularity, strict convexity, Lemma 4.4, and Proposition 4.2.
- `ModelCharDecay.lean`: Lemma 4.5 and Lemma 4.6.
- `SmoothPerron.lean`: smooth Perron kernels and Lemma 4.7.
- `ModelKappa.lean`, `ModelSaddleTaylor.lean`: unique saddle points $\kappa(\tau), \kappa_{\Psi}(\tau)$, their asymptotics, and local saddle-point Taylor expansions.
- `ModelDistributionCore.lean`, `ModelDistributionSaddle.lean`, `ModelDistribution.lean`: Theorem 4.1 and Theorem 1.3 (including the sharp $q^\tau$ shift repair).
- `DistributionAndAppsCore.lean`, `DistributionAndApps.lean`: Theorem 1.2 and Corollary 1.8 (with the sharp $q^\tau$ error factor and positive ratio bounds).
- `OmegaPrimes.lean`, `OmegaResults.lean`: Lemma 6.1, Proposition 6.2, Theorem 1.6 (plus ramified/real class-number $\Omega$-corollaries), and `omega_zmod_five_witness`.
- `ErrataCounterexamples.lean`: $\mathbb{F}_5$ non-vacuity witness (`card_zmod_five_mod_four`) and counterexamples for Notes 1 and 2 in `## Formalization Notes`.

## Statement Correspondence

| Source Item (`L-functionsFFields-s=1-March2018.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_1804_09847.*`) |
| --- | --- |
| Theorem 1.1 (lines 163–172) | `momLthm`, `momLthm_real` (`MomentsMain.lean`) |
| Theorem 1.2 (lines 191–197, repaired $q^\tau$) | `distfuncchi_upper`, `distfuncchi_lower`, `distfuncchi_upper_ratio_bounds`, `distfuncchi_lower_ratio_bounds` (`DistributionAndApps.lean`) |
| Theorem 1.3 (lines 199–210, repaired $q^\tau$ in Eq. (1.11)) | `PhiX_asymp`, `PsiX_asymp`, `distfuncX_C1_bounds`, `PhiX_shift_repaired`, `PsiX_shift_repaired` (`ModelDistribution.lean`) |
| Proposition 1.4 (lines 221–231) | `dirichletL_re_one_bounds` (`PrelimAndGRH.lean`) |
| Conjecture 1.5 (lines 235–244) | `hDConjecture` (`Basic.lean`) |
| Theorem 1.6 (lines 247–264) | `omega_results`, `omega_quadClassNumber_ramified`, `omega_quadClassNumber_real` (`OmegaResults.lean`) |
| Corollary 1.7 (lines 275–284) | `momhDthm`, `momhDthm_real` (`MomentsMain.lean`) |
| Corollary 1.8 (lines 286–295, repaired $q^\tau$) | `disthD_upper`, `disthD_lower`, `disthD_upper_all_tau`, `disthD_lower_all_tau` (`DistributionAndApps.lean`) |
| Corollary 1.9 (lines 340–349) | `momhDRD`, `momhDRD_real` (`MomentsMain.lean`) |
| Lemma 2.1 (lines 441–456) | `PiPoly_asymp_effective`, `PiPoly_isBigO` (`PrelimAndGRH.lean`) |
| Lemma 2.2 (lines 487–493) | `dirichletL_truncation_edge` (`PrelimAndGRH.lean`) |
| Lemma 2.3 (lines 523–527) | `mertens_poly_effective` (`PrelimAndGRH.lean`) |
| Lemma 2.4 (lines 559–564, repaired uniform factor) | `orthogonality_isSquare`, `orthogonality_isSquare_fixed_isBigO`, `orthogonality_not_isSquare` (`PrelimAndGRH.lean`) |
| Lemma 3.1 (lines 638–643) | `keylemma_nine`, `keylemma` (`ComplexMoments.lean`) |
| Lemma 3.2 (lines 646–658) | `truncation_part2_term`, `truncation_part2_prod` (`ComplexMomentsTrunc.lean`) |
| Lemma 3.3 (Section 3.1 $S_2$ estimate, lines 724–728) | `s2Sum_bound` (`ComplexMoments.lean`) |
| Lemma 3.4 (lines 754–762) | `relatechitoX`, `relatechitoX_real` (`MomentsMain.lean`) |
| Lemma 3.5 (lines 780–786) | `integral_randPolyVar`, `integral_randPolyVar_sq` (`RandomModelBase.lean`) |
| Theorem 4.1 (lines 938–947) | `distnsig1X_PhiX`, `distnsig1X_PsiX` (`ModelDistributionSaddle.lean`), `distnsig1X_PhiX_shift`, `distnsig1X_PsiX_shift` (`ModelDistribution.lean`) |
| Proposition 4.2 (lines 949–971) | `curlyLReal_asymp`, `curlyLRealDeriv1_asymp` (`ModelLogMGFExpansionCore.lean`), `curlyLRealDeriv2_asymp`, `curlyLRealDeriv3_isBigO`, `curlyLPsiRealDeriv2_asymp`, `curlyLPsiRealDeriv3_isBigO` (`ModelLogMGFAsymp.lean`), `curlyLPsiReal_asymp`, `curlyLPsiRealDeriv1_asymp` (`ModelKappa.lean`) |
| Lemma 4.3 (lines 1012–1018) | `abs_modelF_sub_half_sq_le`, `modelF_bound_on_nonneg`, `abs_modelFDeriv_sub_self_le`, `abs_modelFDeriv_le_two_exp` (`ModelOscillatory.lean`) |
| Lemma 4.4 (lines 1022–1038) | `abs_log_EPReal_sub_of_le_rpow`, `abs_log_EPReal_sub_log_cosh_of_gt_rpow`, `abs_logEPRealDeriv1_sub_of_le_rpow`, `abs_logEPRealDeriv1_sub_tanh_of_gt_rpow` (`ModelLogMGFDeriv.lean`) |
| Lemma 4.5 (lines 1183–1188) | `norm_EP_div_EPReal_le`, `norm_EPPsi_div_EPPsiReal_le` (`ModelCharDecay.lean`) |
| Lemma 4.6 (lines 1196–1204) | `norm_moment_div_real_decay`, `norm_momentPsi_div_real_decay` (`ModelCharDecay.lean`) |
| Lemma 4.7 (lines 1221–1231) | `perron_smooth_ineq_one_integral`, `perron_smooth_ineq_two_integral` (`SmoothPerron.lean`) |
| Lemma 6.1 (lines 1518–1521) | `setPrimes_asymp` (`OmegaPrimes.lean`) |
| Proposition 6.2 (lines 1542–1551) | `omega_sum_L1ChiD` (`OmegaPrimes.lean`) |
| Formalization notes counterexamples (`## Formalization Notes`) | `card_zmod_five_mod_four`, `counterexample_PhiX_shift_exp_tau`, `counterexample_PsiX_shift_exp_tau`, `counterexample_orthogonality_isSquare_uniform` (`ErrataCounterexamples.lean`) |
