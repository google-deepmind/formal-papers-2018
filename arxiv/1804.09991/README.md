# Directional Sinogram Inpainting for Limited Angle Tomography (`arXiv:1804.09991v2`)

Lean 4 formalization of *Directional Sinogram Inpainting for Limited Angle Tomography* by
Robert Tovey, Martin Benning, Christoph Brune, Marinus J. Lagerwerf, Sean M. Collins,
Rowan K. Leary, Paul A. Midgley, and Carola-Bibiane Schönlieb (`arXiv:1804.09991v2`, `math.OC`,
DOI `10.1088/1361-6420/aaf2fe`).

## Scope

All definitions, intermediate lemmas, propositions, theorems, and examples across Sections 2, 3,
4, 5.1, Appendix A, and Appendix B are formalized under standard Lean axioms. As detailed in
`## Formalization Notes` below, two source-paper claims are corrected or sharpened with formal
counterexamples (the unique critical point of Example 4.2 and the higher-order `C^{2k-1}`
regularity claim of Theorem 2.1 for `k ≥ 2`, with sharp `C¹ / C^{1,1}` regularity proved), and
three additional formalization hypotheses are recorded explicitly (domain and data hypotheses in
Theorem 3.1 / Section 2.2 BV–Poincaré, the lower-bound shift `- m` in Lemma 4.3, and step-size /
Lipschitz / finite-dimensionality hypotheses in Theorem 4.1 and Lemma 4.6). Numerical
image-reconstruction experiments in Sections 5.2–5.4 (Concentric Rings phantom, Shepp–Logan
phantom, and STEM experimental data) are computational benchmarks and are not executed in Lean;
the discretized objective functional and the Table 1 Concentric Rings hyperparameter regime from
Section 5.1 are instantiated and verified in [`DiscretizedBridge.lean`](Papers/arxiv_1804_09991/DiscretizedBridge.lean).

## Paper-to-Module Mapping

| Paper Reference | Formalized Results | Lean Module |
| --- | --- | --- |
| Section 2, Eq. (2.6), Appendix A | `symmEigenval₁`, `symmEigenval₂`, `symmCoherence`, `symmEigenvec₁`, `symmEigenvec₂`, `spectral_decomp_of_isSymm`, eigenvector discontinuity at `Δ = 0` (`discontinuousEigenvecFamily`), algebraic formula `directionTensor_eq_algebraic` | [`StructureTensor.lean`](Papers/arxiv_1804_09991/StructureTensor.lean) |
| Section 2, Theorem 2.1, Remark 2.2 | `tracelessPart`, `contDiff_one_directionTensor` (Theorem 2.1), `contDiffOn_one_directionTensor`, `contDiff_one_directionTensor_of_sq_param` (Remark 2.2) | [`StructureTensorRegularity.lean`](Papers/arxiv_1804_09991/StructureTensorRegularity.lean) |
| Section 5.1 (`c₁, c₂` display, `master.tex:483`) | `paperWeight₁`, `paperWeight₂`, `paperWeight₁_ge_pos`, `paperWeight₂_ge_pos`, `contDiff_one_directionTensor_paperWeights` | [`StructureTensorRegularity.lean`](Papers/arxiv_1804_09991/StructureTensorRegularity.lean) |
| Section 2.3, Theorem 2.1 (`k ≥ 2` matrix sharpness), Section 4 (`C^{1,1}` remainder) | `not_contDiffAt_two_directionTensor_sq_coherence`, `normSmulSelf`, `lipschitz_fderiv_directionTensor_paperWeights`, `quad_bound_directionTensor_paperWeights` | [`DirectionTensorField.lean`](Papers/arxiv_1804_09991/DirectionTensorField.lean) |
| Section 2.3, Theorem 2.1 (`d ↦ A_d` on `L¹(ℝ²)` with Gaussian heat kernel, `ρ > 0, σ ≥ 0`) | `heatKernel`, `gradHeatKernel`, `mollifiedImage`, `mollifiedGrad`, `heatStructureTensor`, `heatDirectionTensor`, `contDiff_top_heatStructureTensor_eval`, `contDiff_one_heatDirectionTensor` (Theorem 2.1, `k = 1`), `not_contDiffAt_two_heatDirectionTensor_sq_coherence`, `not_contDiff_two_mul_sub_one_heatDirectionTensor_sq_coherence` (`L¹(ℝ²)` `k ≥ 2` disproof) | [`HeatStructureTensor.lean`](Papers/arxiv_1804_09991/HeatStructureTensor.lean) |
| Section 3, Appendix B (spatial `C¹` regularity & compact `C¹` convergence of `A_{w_n}`) | `contDiff_one_heatStructureTensor_space`, `contDiff_one_heatDirectionTensor_space`, `tendstoUniformlyOn_heatDirectionTensor_C1_of_weak_L2` | [`HeatStructureTensorConvergence.lean`](Papers/arxiv_1804_09991/HeatStructureTensorConvergence.lean) |
| Section 2.1, Eq. (2.1), Section 3 (bounded sinogram operators) | `xrayTransform2D`, `sinoStrip`, `xraySinogram`, `xraySinogramL2CLM`, `xraySinogramL1CLM`, `restrictL2CLM`, `weightedSinoCLM`, `xrayTransform2D_indicator_ball_pos` | [`XRayOperators.lean`](Papers/arxiv_1804_09991/XRayOperators.lean) |
| Section 2.2 (`BV ↪ L²` Poincaré inequality on `ℝ²` and bounded convex `Ω ⊆ ℝ²`) | `eLpNorm_two_le_totalVariationOn_of_memLp`, `exists_bv_poincare_l2_of_convex` | [`BVPoincare.lean`](Papers/arxiv_1804_09991/BVPoincare.lean) |
| Section 2.2–2.3, Section 3, Eq. (3.1), Appendix B Lemma B.1 (`C⁰`) | `bv_l2_embedding_2d`, `dtvIntegrand`, `dtvOn`, `dtvOn_one_eq_totalVariationOn`, `mul_totalVariationOn_le_dtvOn`, `tendstoUniformlyOn_convolution_of_tendsto_apply`, `JointModelParams`, `jointEnergy`, `hilbert_bounded_has_weak_subseq`, `jointEnergy_le_liminf` | [`JointModel.lean`](Papers/arxiv_1804_09991/JointModel.lean) |
| Appendix B Lemma B.1 (`C^k`, `k : ℕ`) & weak-limit lower semicontinuity helpers | `dirDerivFun`, `iterDirDerivFun`, `iteratedFDeriv_convolution_apply`, `tendstoUniformlyOn_iteratedFDeriv_convolution` (Lemma B.1 for all `k : ℕ`), `tendstoUniformlyOn_weightedDiv_of_tendstoUniformlyOn_C1`, `dtvOn_le_liminf_of_tendsto_weightedDiv_L2`, `weak_limit_nonneg_of_frequently_nonneg`, `weak_limit_totalVariationOn_le_liminf` | [`JointModelConvergence.lean`](Papers/arxiv_1804_09991/JointModelConvergence.lean) |
| Section 3, Theorem 3.1 (genuine coupled functional) | `coupledJointEnergy`, `hilbert_weak_tendsto_bounded`, `norm_xray_one_pos`, `coupledJointEnergy_sublevel_isWeaklySeqCompact` (Part I coercivity & weak sequential compactness), `coupledJointEnergy_le_liminf_of_weak` (Part II weak lsc), `theorem_3_1_coupledJointEnergy`, `coupledJointEnergy_theorem31_nonvacuous` | [`CoupledJointModel.lean`](Papers/arxiv_1804_09991/CoupledJointModel.lean) |
| Section 4, Definition 4.4, Example 4.5, Figure 7 | `metricSlope` (via `TauCeti.descendingSlope`), `IsCriticalPoint`, `IsCoordCriticalPoint`, `isCriticalPoint_of_isLocalMin`, `HasFDerivAt.isCriticalPoint_iff`, `ConvexOn.isCriticalPoint_iff_forall_le`, `not_isCriticalPoint_neg_norm_zero` (Example 4.5), `powerCuspFun` (Figure 7) | [`MetricSlope.lean`](Papers/arxiv_1804_09991/MetricSlope.lean) |
| Section 4, Algorithm 1, Theorem 4.1, Example 4.2, Lemma 4.3, Lemma 4.6 | `CompositeObjective`, `IsAlternatingDescentSeq`, `sufficient_decrease` (Lemma 4.3), `limit_point_isCoordCriticalPoint` (Lemma 4.6), `alternating_descent_convergence_banach` (general Banach weak compactness), `alternating_descent_convergence_finiteDimensional`, `exists_step_bounds_alternating_descent_finiteDimensional` (Theorem 4.1 with `0 < τX, 0 ≤ τY`), `twoAxisObj` (Example 4.2) | [`AlternatingDescent.lean`](Papers/arxiv_1804_09991/AlternatingDescent.lean) |
| Sections 4–5.1, Table 1 | `jointFidelity`, `discreteDtvSeminorm`, `discreteStructureTensor`, `discreteCouplingJ`, `discreteJointCompositeObj`, `discreteJoint_alternating_descent_convergence`, `concentricRings_jointModelParams`, `concentricRings_joint_domain_nonvacuous` | [`DiscretizedBridge.lean`](Papers/arxiv_1804_09991/DiscretizedBridge.lean) |
| Section 4.1, Example 4.2 (`master.tex:324`) & Section 2.3, Theorem 2.1 (`master.tex:212, 616`) | Correction of the unique critical point of $E(x, y) = \max(x, y) + x^2 + y^2$ from $(-1/2, -1/2)$ to $(-1/4, -1/4)$; sharp $C^1 / C^{1,1}$ regularity of $d \mapsto A_d$ across $\Delta = 0$ (counterexample on both `Sym₂` and `L¹(ℝ²)` for $C^{2k-1}$ when $k \ge 2$) | `## Formalization Notes` |

## Formalization Notes

### 1. Unique Critical Point in Example 4.2 (`master.tex`, lines 318–325)

- **Source Location**: `arXiv:1804.09991v2`, Section 4.1 (*Sketch Proof*), Example 4.2 (`master.tex`, lines 318–325).
- **Statement in Source**: For the uniformly convex function $E(x, y) = \max(x, y) + x^2 + y^2$ on $\mathbb{R}^2$, Example 4.2 notes that $(0, 0)$ is a limit point of Algorithm 1 that is not a critical point, and states that $E$ has a unique critical point $(-1/2, -1/2)$.
- **Note**: At $(-1/2, -1/2)$, the subdifferential of $E$ is $\partial E(-1/2, -1/2) = \operatorname{conv}\{(1, 0), (0, 1)\} + (-1, -1)$, which does not contain $(0, 0)$; along the diagonal perturbation $t \mapsto (-1/2 + t, -1/2 + t)$ for $t > 0$, $E(-1/2 + t, -1/2 + t) = -t + 2t^2 < 0 = E(-1/2, -1/2)$, giving a strictly positive metric slope $|\partial E|(-1/2, -1/2) = 1 > 0$ under Lean's `Prod` sup-norm $\|(x, y)\|_\infty = \max(|x|, |y|)$ (and $1/\sqrt{2} > 0$ under the Euclidean norm). The unique critical point (and global minimizer) of $E$ is instead $(-1/4, -1/4)$, where $E(-1/4, -1/4) = -1/8$ and $(0, 0) = (1/2, 1/2) + (-1/2, -1/2) \in \partial E(-1/4, -1/4)$. The qualitative conclusion of Example 4.2—that $(0, 0)$ is a coordinatewise critical point without being a joint critical point—remains completely unaffected.
- **Lean 4 Verification** (in [`AlternatingDescent.lean`](Papers/arxiv_1804_09991/AlternatingDescent.lean)):
  - `twoAxisObj_not_isCriticalPoint_neg_half`: proves `¬ IsCriticalPoint twoAxisObj.eval (-(1 / 2 : ℝ), -(1 / 2 : ℝ))`.
  - `twoAxisObj_isCriticalPoint_iff`: proves `IsCriticalPoint twoAxisObj.eval p ↔ p = (-(1 / 4 : ℝ), -(1 / 4 : ℝ))`.
  - `twoAxisObj_isCoordCriticalPoint_zero` and `twoAxisObj_not_isCriticalPoint_zero`: verify that $(0, 0)$ is coordinatewise critical (`IsCoordCriticalPoint`) but not jointly critical (`IsCriticalPoint`).

### 2. Higher-Order Regularity $C^{2k-1}$ in Theorem 2.1 (`master.tex`, lines 205–213 and 614–617)

- **Source Location**: `arXiv:1804.09991v2`, Section 2.3, Theorem 2.1 (`master.tex`, lines 205–213) and Appendix A (lines 614–617).
- **Statement in Source**: Theorem 2.1 states that if for some $k \ge 1$:
  1. $c_1, c_2$ are $2k$ times continuously differentiable in $\Delta$ and $\Sigma$,
  2. $c_1(x \mid 0, \Sigma) = c_2(x \mid 0, \Sigma)$ for all $x$ and $\Sigma \ge 0$, and
  3. $\partial_\Delta^{2j-1} c_1(x \mid 0, \Sigma) = \partial_\Delta^{2j-1} c_2(x \mid 0, \Sigma) = 0$ for all $x$, $\Sigma \ge 0$, and $j = 1, \dots, k$,
  then $A_d$ is $C^{2k-1}$ with respect to $d$ for all $\rho > 0$ and $\sigma \ge 0$ (in particular, $C^3$ when $c_1, c_2 \in C^4$ or $C^\infty$).
- **Note**: Even when $c_1, c_2 \in C^\infty$ satisfy both $c_1(0, \Sigma) = c_2(0, \Sigma)$ and $\partial_\Delta^{2j-1} c_i(0, \Sigma) = 0$ for every $j \ge 1$ (for instance $c_1(\Delta, \Sigma) = \Delta^2$ and $c_2(\Delta, \Sigma) = 0$, which depend only on $\Delta^2$), the algebraic decomposition
  $$A(M) = \frac{c_1(\Delta, \Sigma) + c_2(\Delta, \Sigma)}{2} I + \frac{c_1(\Delta, \Sigma) - c_2(\Delta, \Sigma)}{2 \Delta} \begin{pmatrix} M_{00} - M_{11} & 2 M_{01} \\ 2 M_{01} & M_{11} - M_{00} \end{pmatrix}$$
  still involves $\Delta = \sqrt{(M_{00} - M_{11})^2 + 4 M_{01}^2}$ through the factor $(c_1(\Delta, \Sigma) - c_2(\Delta, \Sigma)) / (2\Delta) = \Delta / 2$. Along the smooth symmetric curve $M(t) = \operatorname{diag}(1 + t, 1 - t)$ through the isotropic matrix $M(0) = I_2$, we have $\Sigma(M(t)) = 2$, $M_{00}(t) - M_{11}(t) = 2t$, and $\Delta(M(t)) = 2\lvert t\rvert$, so the $(0, 0)$-entry is $2t^2 + 2t\lvert t\rvert \in C^{1,1}(\mathbb{R}) \setminus C^2(\mathbb{R})$. Moreover, this non-$C^2$ singularity occurs on genuine images $d \in L^1(\mathbb{R}^2)$ for every $\rho > 0$ and $\sigma > 0$: taking the radially symmetric Gaussian $d_1(x, y) = e^{-(x^2+y^2)/2}$ and the antisymmetric anisotropic Gaussian perturbation $d_2(x, y) = e^{-x^2/4 - y^2/2} - e^{-x^2/2 - y^2/4}$ in $L^1(\mathbb{R}^2)$, the heat-kernel structure tensor $M_{d_1 + t d_2}(0)$ has $M_{01}(0) = 0$ and $M_{00}(0) - M_{11}(0) = 4 B t$ with $B < 0$, so $A_{d_1 + t d_2}(0)_{0,0} = 8 B^2 t^2 + 8\lvert B\rvert B\, t\lvert t\rvert \notin C^2(\mathbb{R})$ at $t = 0$. Consequently, $d \mapsto A_d$ is in general $C^{1,1}$ (hence $C^1$) rather than $C^{2k-1}$ for $k \ge 2$. Every downstream theorem in the paper (Theorem 3.1 and Theorem 4.1) uses only $C^1$ / $C^{1,1}$ regularity of $d \mapsto A_d$.
- **Lean 4 Verification**:
  - [`StructureTensorRegularity.lean`](Papers/arxiv_1804_09991/StructureTensorRegularity.lean): `contDiff_one_directionTensor` and `contDiff_one_directionTensor_of_sq_param` prove the sharp $C^1$ regularity across $\Delta = 0$ for any $c_1, c_2 \in C^2$ agreeing on $\Delta = 0$ with $\partial_\Delta c_1(0, \Sigma) = \partial_\Delta c_2(0, \Sigma) = 0$.
  - [`HeatStructureTensor.lean`](Papers/arxiv_1804_09991/HeatStructureTensor.lean): `contDiff_one_heatDirectionTensor` proves the sharp $C^1$ regularity ($k = 1$) of $d \mapsto A_d(x)$ on $L^1(\mathbb{R}^2)$ for all $\rho > 0$ and $\sigma \ge 0$; `not_contDiffAt_two_heatDirectionTensor_sq_coherence` and `not_contDiff_two_mul_sub_one_heatDirectionTensor_sq_coherence` prove for the $C^\infty$ weights $c_1(\Delta, \Sigma) = \Delta^2, c_2(\Delta, \Sigma) = 0$ (which satisfy all three hypotheses of Theorem 2.1 for every $k \ge 1$) that $d \mapsto A_d(0)$ on $L^1(\mathbb{R}^2)$ is not $C^{2k-1}$ for any $k \ge 2$ and any $\rho > 0, \sigma > 0$.
  - [`DirectionTensorField.lean`](Papers/arxiv_1804_09991/DirectionTensorField.lean): `not_contDiffAt_two_directionTensor_sq_coherence` gives the matrix-level counterexample along $M(t) = \operatorname{diag}(1 + t, 1 - t)$, and `quad_bound_directionTensor_paperWeights` establishes the global $C^{1,1}$ quadratic Taylor remainder bound needed by Theorem 4.1.

### 3. Domain, Data, and Weight Hypotheses in Theorem 3.1 and Section 2.2 BV–Poincaré (`master.tex`, lines 163, 231–247, 619–658)

- **Source Location**: `arXiv:1804.09991v2`, Section 2.2 (`master.tex`, line 163), Section 3, Eq. (3.1) and Theorem 3.1 (`master.tex`, lines 231–247), and Appendix B (`master.tex`, lines 619–658).
- **Note**: To make the Poincaré–Sobolev embedding and weak compactness proof in Theorem 3.1 completely rigorous, the formalization states four explicit hypotheses that are left implicit or stated slightly differently in the source text:
  1. **Domain regularity (`Convex ℝ Ω`)**: Section 2.2 invokes the Poincaré embedding $BV(\Omega) \hookrightarrow L^2(\Omega)$ assuming only compactness of $\Omega$, which can fail on disconnected or cusped domains; [`BVPoincare.lean`](Papers/arxiv_1804_09991/BVPoincare.lean) (`exists_bv_poincare_l2_of_convex`) and [`CoupledJointModel.lean`](Papers/arxiv_1804_09991/CoupledJointModel.lean) (`theorem_3_1_coupledJointEnergy`) assume a nonempty bounded convex open domain $\Omega \subseteq \mathbb{R}^2$ (which has Lipschitz boundary and supports the planar BV–Poincaré inequality).
  2. **Ray-intersection condition (`hΩ'_hit`)**: In Theorem 3.1, coercivity of the reconstruction $u$ in $L^2(\Omega)$ requires the sinogram observation set $\Omega'$ to contain at least one ray intersecting $\Omega$ (`∃ y ∈ Ω', ∃ x₀ ∈ Ω, y 1 = ⟪x₀, θ⊥(y 0)⟫`); otherwise constant images $u_n \equiv n$ have zero TV and zero projected sinogram on $\Omega'$ (allowing unbounded $u_n$ in a sublevel set when $\alpha_1 = 0$).
  3. **Data integrability (`b ∈ L²(Ω')`)**: Eq. (3.1) writes $b \in L^1(\Omega')$ while minimizing $\frac{1}{2}\|Sv - b\|_{L^2(\Omega')}^2$; the formalization requires $b \in L^2(\Omega')$ (`hb : MemLp P.b 2 (volume.restrict P.Ω')`) so the quadratic fidelity term is finite on $v \in L^2(\mathbb{R}^2)$.
  4. **Explicit Theorem 2.1 (`k = 1`) weight conditions**: Rather than assuming abstract differentiability of $A_d$ in $d$, `theorem_3_1_coupledJointEnergy` takes the explicit $k = 1$ hypotheses of Theorem 2.1 ($c_1, c_2 \in C^2$, $c_1(0, \Sigma) = c_2(0, \Sigma)$, $\partial_\Delta c_i(0, \Sigma) = 0$, $\rho > 0$, $\sigma \ge 0$, and $c_i \ge c_{\min} > 0$), from which spatial $C^1$ regularity and compact $C^1$ convergence of $A_{\mathcal{R}u_n}$ are proved end-to-end.

### 4. Lower-Bound Shift in Lemma 4.3 (`master.tex`, lines 329–357)

- **Source Location**: `arXiv:1804.09991v2`, Section 4.2, Lemma 4.3 (`master.tex`, lines 329–357).
- **Note**: Under assumption (4.2), $f$ is bounded below by some $m \in \mathbb{R}$ (not necessarily $m = 0$). Consequently, telescoping the per-step descent inequality yields $\sum_{n=0}^{\infty} (\tau_X \|x_{n+1} - x_n\|_X^2 + \tau_Y \|y_{n+1} - y_n\|_Y^2) \le E(x_0, y_0) - m$, rather than the literal $\le E(x_0, y_0)$ printed in Lemma 4.3 (which can fail whenever $E(x_0, y_0) < 0$, e.g. when $m < 0$). When $m = 0$ (as for nonnegative energies such as Eq. (3.1)), the two bounds coincide.
- **Lean 4 Verification**: [`AlternatingDescent.lean`](Papers/arxiv_1804_09991/AlternatingDescent.lean) (`sufficient_decrease`, `tendsto_step_norm_zero_of_isAlternatingDescentSeq`).

### 5. Step-Size, Lipschitz, and Finite-Dimensionality Hypotheses in Theorem 4.1 and Lemma 4.6 (`master.tex`, lines 258–317 and 407–455)

- **Source Location**: `arXiv:1804.09991v2`, Section 4, Eqs. (4.1)–(4.5), Theorem 4.1 (`master.tex`, lines 258–317), and Section 4.3, Lemma 4.6 (`master.tex`, lines 407–455).
- **Note**: In formalizing the supporting-quadratic limit argument of Lemma 4.6 and the convergence statement of Theorem 4.1, four hypotheses that are needed to pass to the limit in Eq. (4.12) are stated explicitly:
  1. **Lipschitz continuity of $g$ (`g_lip`)**: Bundled in `CompositeObjective` so the $O(\|x_{n+1} - x_n\|)$ linearization error in the $x$-update vanishes along a convergent subsequence.
  2. **Strict proximal margin in $x$ (`0 < τX`)**: Used to deduce $\|x_{n+1} - x_n\| \to 0$ from Lemma 4.3 so that $(x_{\varphi(k)+1}, y_{\varphi(k)})$ and $(x_{\varphi(k)}, y_{\varphi(k)})$ share the same limit point (while $\tau_Y \ge 0$ may vanish).
  3. **Uniform step-size upper bounds (`τx n ≤ τx_hi`, `τy n ≤ τy_hi`)**: Needed to bound the proximal quadratic terms $\tau_x \|x - x_n\|^2$ and $\tau_y \|y - y_n\|^2$ uniformly when passing to the limit $k \to \infty$ in Lemma 4.6.
  4. **Finite-dimensional ambient spaces (`[FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]`)**: As noted in Remark 4.8 of the source paper, weak convergence does not suffice to pass to the limit in Eq. (4.12); `alternating_descent_convergence_banach` proves weak sequential compactness in general Banach spaces, while `limit_point_isCoordCriticalPoint`, `alternating_descent_convergence_finiteDimensional`, and `exists_step_bounds_alternating_descent_finiteDimensional` state the finite-dimensional limit-point convergence explicitly.

## Source & Attribution

- **Title**: *Directional Sinogram Inpainting for Limited Angle Tomography*
- **Author(s)**: Robert Tovey, Martin Benning, Christoph Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane Schoenlieb
- **Copyright**: Copyright © 2018 Robert Tovey, Martin Benning, Christoph Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane Schoenlieb (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/1804.09991> (`arXiv:1804.09991v2`); DOI <https://doi.org/10.1088/1361-6420/aaf2fe>; arXiv math.OC (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
