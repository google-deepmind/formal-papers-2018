# Two Dimensional Plane, Modified Symplectic Structure and Quantization (`arXiv:1802.02330v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohd Faudzi Umar, Nurisya Mohd Shah, and Hishamuddin Zainuddin, *Two Dimensional Plane, Modified Symplectic Structure and Quantization* (`arXiv:1802.02330v1`), carrying out Isham's canonical group quantization for the two-dimensional noncommutative plane.

## Formalization Notes

All line and label references below refer to the compiled source file `Two_Dimensional_Plane,_Modified_Symplectic_Structure_and_Quantization_v2.tex` of `arXiv:1802.02330v1`. Each discrepancy between the literal equations printed in the preprint and the underlying symplectic/quantum identities is accompanied by a compiling counterexample on the genuine carriers and a sharp amended theorem.

### 1. Contraction Observable Factor in Eq. (9) (lines 108–110)

- **Source statement**: With modified symplectic form $\Omega_\theta = dq^i \wedge dp_i + \frac{1}{2}\theta^{ij} dp_i \wedge dp_j$ (Eq. (6)) and Hamiltonian vector field $\xi^{(A,B)} = A^i \partial_{q^i} - B_i \partial_{p_i}$ (Eq. (7)), Eq. (9) writes the contracted observable as
  $$f^{(A,B)}(q, p) = A^i p_i + B_i\left(q^i - \frac{1}{2}\theta^{ij} p_j\right).$$
- **Discrepancy & counterexample**: Contracting $\xi^{(A,B)}$ with $\Omega_\theta$ gives $i_{\xi^{(A,B)}}\Omega_\theta = A^i dp_i + B_i dq^i - \theta^{ij} B_i dp_j$, so the exact differential requires coefficient $1$ rather than $\frac{1}{2}$ on $\theta^{ij} p_j$ (or equivalently replacing $\theta$ by $\frac{1}{2}\theta$ in $\Omega$). In `ModifiedSymplectic.lean`, `paperObservableEq9_contraction_counterexample` shows that at $\theta = \mathrm{skewMatrix2D}(1)$, $(A, B) = (0, e_0)$, and $v = (0, e_1)$,
  $$\Omega_\theta(\xi^{(A,B)}, v) = -1 \neq -\frac{1}{2} = df^{(A,B)}(v).$$
- **Repairs**:
  - Keeping $\Omega_\theta$ fixed, `contractionObservable θ AB qp` ($A \cdot p + B \cdot (q - \theta p)$ when $\theta^T = -\theta$) satisfies `modifiedSymplecticForm_translationDir_eq_fderiv`: $\Omega_\theta(\xi^{(A,B)}, v) = d(\mathtt{contractionObservable}\,\theta\,(A,B))_{qp}(v)$.
  - Keeping $f^{(A,B)}$ (`paperObservableEq9`) fixed, `modifiedSymplecticForm_half_translationDir_eq_fderiv_paperObservableEq9` proves it contracts with $\Omega_{\frac{1}{2}\theta}$.

### 2. Modified Poisson Bracket in Eq. (10) and Bopp-Shift Bracket in Eq. (13) (lines 112–127)

- **Source statement**: Eq. (10) defines the modified Poisson bracket with $+\frac{1}{2}\theta^{ij} \partial_{q^i} F\,\partial_{q^j} G$, Eqs. (11)–(12) define the Bopp shift $q^{\prime i} = q^i - \frac{1}{2}\theta^{ij} p_j$, $p'_i = p_i$, and Eq. (13) claims $\{q^{\prime i}, q^{\prime j}\} = \theta^{ij}$, $\{p'_i, p'_j\} = 0$, $\{q^{\prime i}, p'_i\} = 1$.
- **Discrepancies & counterexamples**:
  1. Inverting $\Omega_\theta$ (Eq. (6)) yields Poisson bracket `{F, G}_{Ω_θ}` with noncommutative term $-\theta^{ij} \partial_{q^i} F\,\partial_{q^j} G$ (`poissonBracket_modifiedSymplecticForm`), whereas Eq. (10) (`paperPoissonBracketEq10`) corresponds to $\Omega_{-\theta/2}$ (`paperPoissonBracketEq10_eq`).
  2. Evaluated on the Bopp-shifted position coordinates `boppPos` (Eq. (11)) at $\theta = \mathrm{skewMatrix2D}(1)$, neither `paperPoissonBracketEq10` nor `{·, ·}_{Ω_θ}` equals $\theta^{01} = 1$: `paperPoissonBracketEq10_boppPos_counterexample` proves $\{q^{\prime 0}, q^{\prime 1}\}_{\text{Eq. (10)}} = \frac{3}{2} \neq 1$, and `modifiedSymplecticForm_boppPos_counterexample` proves $\{q^{\prime 0}, q^{\prime 1}\}_{\Omega_\theta} = 0 \neq 1$.
- **Repairs**:
  - Under $\Omega_\theta$, using `shiftedPos θ i` ($q^i - (\theta p)^i$) yields `poissonBracket_modifiedSymplecticForm_shiftedPos_shiftedPos` ($=\theta^{ij}$), `poissonBracket_modifiedSymplecticForm_boppMom_boppMom` ($=0$), and `poissonBracket_modifiedSymplecticForm_shiftedPos_boppMom` ($=\delta^i_j$).
  - Under the standard symplectic form $\omega_0 = \Omega_0$, the literal Bopp shift `boppPos θ` (`boppShift` pulls $\omega_0$ back to $\Omega_\theta$, `stdSymplecticForm_boppShift`) satisfies `poissonBracket_stdSymplecticForm_boppPos_boppPos` ($=\theta^{ij}$), `poissonBracket_stdSymplecticForm_boppMom_boppMom` ($=0$), and `poissonBracket_stdSymplecticForm_boppPos_boppMom` ($=\delta^i_j$).

### 3. Group Law in Eq. `(18)`, Cocycle Normalization in Eqs. `(16)`–`(17)`, and Semidirect Structure (lines 140–150, 164)

- **Source statements & discrepancies**:
  1. In Eq. (18) (line 149), the fourth component of the group product in $H^2_\theta$ is written as $d + d' + \frac{1}{2}(b_i b'_j - b'_i b_j)$ with $\theta^{ij}$ omitted. Without $\theta^{ij}$, the uncontracted sum $\sum_{i,j} (b_i b'_j - b'_i b_j)$ vanishes identically for all $b, b' \in \mathbb{R}^2$ (`paperEq18_uncontracted_sum_eq_zero`), collapsing the fourth coordinate to an abelian direct factor. Restoring $\theta^{ij}$ produces $\frac{1}{2}\sum_{i,j} \theta^{ij} b_i b'_j = \frac{1}{2}\,\mathtt{skewThetaPairing}\,\theta\,b\,b'$, making `DeformedHeisenbergGroup θ` integrate `DeformedHeisenbergLieAlgebra θ` via `expMap_mul`.
  2. In Eqs. (16)–(17) (lines 141, 145), the antisymmetrized double sum $\sum_{i,j}\theta^{ij}(B_i B'_j - B'_i B_j)$ equals $2\,\mathtt{skewThetaPairing}\,\theta\,B\,B'$ (`double_sum_skew_eq_two_skewThetaPairing`) when $\theta^T = -\theta$, reflecting a factor of $2$ relative to the single matrix contraction $\sum_{i,j}\theta^{ij} B_i B'_j$ and the $\frac{1}{2}$ coefficient in Eq. (18).
  3. Line 164 describes $H^2_\theta$ as "$H^2 \rtimes \mathbb{R}$ by the element, $b_i$". Formally, `projHeisenberg5D θ : DeformedHeisenbergGroup θ →* HeisenbergGroup2D` is a **central** extension (`isCentralExtension_projHeisenberg5D`) that admits **no** group-homomorphism section (`not_exists_section_projHeisenberg5D`) and satisfies `¬ Nonempty (DeformedHeisenbergGroup θ ≃* HeisenbergGroup2D × Multiplicative ℝ)` (`not_nonempty_mulEquiv_heisenbergGroup2D_prod`) whenever $\theta^T = -\theta$ and $\theta \neq 0$ (since $[H^2_\theta, H^2_\theta] = Z(H^2_\theta)$ whereas $[H^2 \times \mathbb{R}, H^2 \times \mathbb{R}] \subsetneq Z(H^2 \times \mathbb{R})$). The genuine Isham semidirect product decomposition is $N_\theta \rtimes \mathbb{R}^2 \simeq^* H^2_\theta$ where $N_\theta = \{(0, b, c, d)\}$ (`deformedHeisenbergSemidirectEquiv`).

### 4. Quantum Position Sign in Eq. (23) and Derivative Index in Eq. (24) (lines 188–192)

- **Source statements**: Eq. (23) writes $\hat{q}^{\prime i}\psi(q) = \left(q^i - \frac{i}{2}\theta^{ij}\frac{\partial}{\partial q^j}\right)\psi(q)$, and Eq. (24) writes $\hat{p}'_i\psi(q) = -i\hbar\frac{\partial}{\partial q^j}\psi(q)$.
- **Discrepancies & counterexamples**:
  1. Substituting $\hat{p}_j = -i\hbar\partial_{q^j}$ ($\hbar = 1$) into $q^i - \frac{1}{2}\theta^{ij}\hat{p}_j$ yields $+ \frac{i}{2}\theta^{ij}\partial_{q^j}$ (`quantumBoppPosOp`), whereas the literal minus sign in Eq. (23) (`paperPosOpEq23`) produces $[\hat{q}^{\prime i}, \hat{q}^{\prime j}] = -i\theta^{ij}$ (`commutator_paperPosOpEq23`). On the unit Gaussian `gaussianSchwartz` at $q = 0$ with $\theta = \mathrm{skewMatrix2D}(1)$, `discrepancy_E4_eq23_sign` proves $[\hat{q}^{\prime 0}_{\text{Eq. (23)}}, \hat{q}^{\prime 1}_{\text{Eq. (23)}}]\psi(0) = -i \neq +i$. (Differentiating $V(tB)$ in Eq. (22) with $+i B_i q^i$ gives $+i B_i\,\mathtt{paperPosOpEq23}$, `hasDerivAt_boppModulation_schwartz`, while $e^{-i B_i \hat{q}^{\prime i}}$ in line 168 requires `hasDerivAt_signedBoppModulation_schwartz` for `quantumBoppPosOp`.)
  2. In Eq. (24), the derivative index on the right-hand side is printed as $j$ rather than $i$. With $i = 0, j = 1, \hbar = 1$, `discrepancy_E4_eq24_index` proves $[\hat{q}^{\prime 0}, \hat{p}'_{\text{Eq. (24)}, 1}]\psi(0) = 0 \neq i$. Replacing $\partial/\partial q^j$ by $\partial/\partial q^i$ (`momentumOp ħ i`) satisfies all NCQM CCR relations of Eq. (20) (`commutator_quantumBoppPosOp`, `commutator_momentumOp`, `commutator_quantumBoppPosOp_momentumOp`).

### 5. Exact-Sequence Cohomology Term and Representation Normalizations

- **Diagram (2) trailing cohomology term (lines 70–74)**: The preprint's Diagram (2) writes the rightmost nontrivial term of the exact sequence as $\to \mathbb{R} \to 0$. In `ModifiedSymplectic.lean` (`exact_negHamiltonianₗ_interiorClass`, `interiorClass_surjective_modifiedSymplecticForm`, `negHamiltonianₗ_surjective_phaseSpace`), this is formalized using the first de Rham cohomology group $H^1_{\mathrm{dR}}(\mathrm{PhaseSpace}) \to 0$, which vanishes for $\mathrm{PhaseSpace} \simeq \mathbb{R}^4$ ($H^1_{\mathrm{dR}}(\mathbb{R}^4) = 0$), yielding surjectivity of `negHamiltonianₗ` onto symplectic vector fields.
- **General $\hbar$ scaling in Eq. (21) vs. Eq. (19) (lines 168–175, 182)**: Eq. (21) states $U(a^i)\psi(q^i) = \psi(q^i - a^i)$ (corresponding to $\hbar = 1$), whereas the third Weyl relation in Eq. (19) carries the factor $e^{i\hbar B_i A^i}$. To reconcile both for arbitrary $\hbar$, `deformedHeisenbergRep` (`QuantumRepresentation.lean`) acts on $(a, 0, 0, 0)$ by `positionShiftUnitary (ħ • a)` (`deformedHeisenbergRep_position`), matching `boppModulationUnitary_mul_positionShiftUnitary`.
- **Central $\vartheta = 1$ and sign normalization in `deformedHeisenbergRep_central` and `quantizeObservable_bracket` (lines 145–150, 168–179)**: Because the fourth component $D$ of `DeformedHeisenbergLieAlgebra θ` and $d$ of `DeformedHeisenbergGroup θ` already absorb the tensor $\theta^{ij}$ via `skewThetaPairing θ` in Eqs. (17)–(18), `quantizeObservable_bracket` sets $\vartheta = 1$ (avoiding double-counting $\theta$ already present in `⁅X, Y⁆.d`) and `deformedHeisenbergRep_central` evaluates `⟨0, 0, -c, -d⟩` to match the sign convention $W(c, d) = e^{-i(c\hbar + d\vartheta)}$ of `centralPhaseUnitary` (line 168).

## Source & Attribution

- **Title**: *Two Dimensional Plane, Modified Symplectic Structure and Quantization*
- **Author(s)**: Mohd Faudzi Umar, Nurisya Mohd Shah, Hishamuddin Zainuddin
- **Copyright**: Copyright © 2018 Mohd Faudzi Umar, Nurisya Mohd Shah, Hishamuddin Zainuddin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1802.02330 (`arXiv:1802.02330v1`); arXiv math-ph (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results, definitions, constructions, and proofs in `Papers.arxiv_1802_02330` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external theorem pillars. The formalization proves every mathematical statement in the source preprint up to `\end{document}` (`Two_Dimensional_Plane,_Modified_Symplectic_Structure_and_Quantization_v2.tex`), including an explicit proof of topological irreducibility on $L^2(\mathbb{R}^2, \mathbb{C})$ and self-contained repairs (with compiling counterexamples on the genuine carriers) for the sign, factor, and index discrepancies noted in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-1802.02330.lean](Papers/arxiv_1802_02330/) | Public entry module re-exporting all submodules under `Papers.arxiv_1802_02330`. |
| [Defs.lean](Papers/arxiv_1802_02330/Defs.lean) | Euclidean configuration plane `ConfigPlane`, phase space `PhaseSpace`, skew-symmetric noncommutativity matrix `skewMatrix2D`, `thetaShift`, `skewThetaPairing`, `DeformedHeisenbergLieAlgebra θ`, `DeformedHeisenbergGroup θ`, and the Baker–Campbell–Hausdorff exponential map `expMap`. |
| [ModifiedSymplectic.lean](Papers/arxiv_1802_02330/ModifiedSymplectic.lean) | Modified symplectic form `modifiedSymplecticForm θ` (Eq. 6) and its $\theta \to 0$ recovery of `TauCeti.stdSymplecticForm`, Diagram (2) exactness on `PhaseSpace`, symplectic translation action `phaseTranslation`, infinitesimal generator `translationDir` (Eqs. 3, 7), contraction observable `contractionObservable` (Eqs. 4, 8), modified Poisson bracket formulas, Leibniz rule, Jacobi identity (Eq. 10), linear symplectomorphism `boppShift` (Eqs. 11–12), and counterexamples/repairs for Eqs. (9), (10), and (13). |
| [CanonicalGroup.lean](Papers/arxiv_1802_02330/CanonicalGroup.lean) | Moment-map obstruction cocycles `heisenbergCocycleZ1` and `noncommCocycleZ2` (Eqs. 14–17), smooth Lie group structure on `DeformedHeisenbergGroup θ`, central extension `projHeisenberg5D` over the 5D Heisenberg group `HeisenbergGroup2D`, non-splitting and non-isomorphism with $H^2 \times \mathbb{R}$ when $\theta^T = -\theta \ne 0$, Isham semidirect product `deformedHeisenbergSemidirectEquiv`, and the main **Proposition** (`isCanonicalGroup_deformedHeisenberg`) plus non-vacuity checks. |
| [QuantumRepresentation.lean](Papers/arxiv_1802_02330/QuantumRepresentation.lean) | Hilbert space `WaveSpace` ($L^2(\mathbb{R}^2, \mathbb{C})$), unitary Weyl operators `positionShiftUnitary`, `boppModulationUnitary`, and `centralPhaseUnitary` (Eqs. 21–22), all five Weyl relations (Eq. 19), unitary group representation `deformedHeisenbergRep` and topological irreducibility (`isIrreducible_deformedHeisenbergRep`), dense Schwartz core `SchwartzCore` and $C^2$ differential operators, quantization map `quantizeObservable`, conventional and NCQM CCR (Eqs. 1, 20), Stone-generator derivative links, and Gaussian Schwartz counterexamples for Eqs. (23)–(24). |
