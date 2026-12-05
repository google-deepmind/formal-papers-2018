# McShane-Whitney Extensions in Constructive Analysis (`arXiv:1804.06757v5`)

Lean 4 formalization of Iosif Petrakis, *"McShane-Whitney extensions in constructive analysis"*
(`arXiv:1804.06757v5`, *Logical Methods in Computer Science*, Vol. 16, Issue 1, Paper 18,
Feb. 17, 2020).

## Formalization Notes

The notes below record minor boundary conditions and notation notes encountered while formalizing
Iosif Petrakis, *"McShane-Whitney extensions in constructive analysis"* (`arXiv:1804.06757v5`,
`submission.tex`). Each boundary condition in Items 1 and 2 is accompanied by a verified
counterexample on standard metric carriers inside `namespace Papers.arxiv_1804_06757`.

---

### 1. Nonnegativity and Nontriviality in Proposition 1.8 (`submission.tex` lines 617–620)

#### Source statement (`arXiv:1804.06757v5`, Definition 1.7 & Proposition 1.8)

For $f : X \to Y$ between metric spaces $(X, d)$ and $(Y, \rho)$, Definition 1.7
(`submission.tex` lines 608–614) defines:
$$\Lambda(f) := \{\sigma \ge 0 \mid \forall x, y \in X,\ \rho(f(x), f(y)) \le \sigma\, d(x, y)\},$$
$$\Xi(f) := \{\sigma \ge 0 \mid \forall x, y \in X,\ \rho(f(x), f(y)) \ge \sigma\, d(x, y)\},$$
$$M_0(f) := \left\{\frac{\rho(f(x), f(y))}{d(x, y)} \;\middle|\; d(x, y) > 0\right\},$$
while Definition 1.1 (`submission.tex` lines 378–383) defines the upper-bound and lower-bound
sets in $\mathbb{R}$ without a nonnegativity restriction:
$$[A) := \{c \in \mathbb{R} \mid \forall a \in A,\ c \ge a\}, \qquad
  (A] := \{c \in \mathbb{R} \mid \forall a \in A,\ c \le a\}.$$
Proposition 1.8 (`submission.tex` lines 617–620) states:
$$\Lambda(f) = [M_0(f)) \quad \text{and} \quad \Xi(f) = (M_0(f)].$$

#### Boundary conditions and verified counterexamples

1. **Lower-bound set $(M_0(f)]$ vs. $\Xi(f)$**: Because every difference quotient in $M_0(f)$ is
   nonnegative, every negative real number $c < 0$ satisfies $c \le r$ for all $r \in M_0(f)$ and
   hence belongs to $(M_0(f)]$, whereas $\Xi(f) \subseteq [0, \infty)$ by Definition 1.7. For
   $X = Y = \mathbb{R}$ and $f = \mathrm{id}_{\mathbb{R}}$, $-1 \in (M_0(\mathrm{id}_{\mathbb{R}})]$
   while $-1 \notin \Xi(\mathrm{id}_{\mathbb{R}})$; this is verified in
   `Papers.arxiv_1804_06757.coLipConstSet_id_real_ne_lowerBounds_slopeSet`
   (`LipschitzConstants.lean`).
2. **Upper-bound set $[M_0(f))$ vs. $\Lambda(f)$ on subsingleton spaces**: When $X$ has at most one
   point (for instance $X = \{0\} \subseteq \mathbb{R}$), the positive-distance pair set $X_0$ is
   empty, so $M_0(f) = \emptyset$ and $[M_0(f)) = \mathbb{R}$, whereas
   $\Lambda(f) = [0, \infty)$. Thus $-1 \in [M_0(f)) \setminus \Lambda(f)$ on $X = \{0\}$; this is
   verified in `Papers.arxiv_1804_06757.lipConstSet_singleton_zero_ne_upperBounds_slopeSet`
   (`LipschitzConstants.lean`). Notice that in the proof of Proposition 1.8
   (`submission.tex` line 627), the text tacitly writes *"Since $b \ge 0$..."*, which holds
   automatically from $b \in [M_0(f))$ whenever $X_0$ is inhabited (`[Nontrivial X]`).

#### Formalized resolution

In `LipschitzConstants.lean`, we prove the exact identities valid on all metric spaces:
* `coLipConstSet_eq_lowerBounds_slopeSet_inter_Ici`:
  `coLipConstSet f = lowerBounds (slopeSet f) ∩ Set.Ici 0`,
* `lipConstSet_eq_upperBounds_slopeSet_inter_Ici`:
  `lipConstSet f = upperBounds (slopeSet f) ∩ Set.Ici 0`,

together with the unconditional identity `lipConstSet_eq_upperBounds_slopeSet`
(`lipConstSet f = upperBounds (slopeSet f)`) on any nontrivial metric space `[Nontrivial X]`.

---

### 2. Nontriviality of the Domain in Proposition 1.9(ii) (`submission.tex` lines 667–668)

#### Source statement (`arXiv:1804.06757v5`, Proposition 1.9(ii))

Let $f \in \mathrm{Lip}(X, Y)$. Proposition 1.9(ii) states:
> *If $\inf \Lambda(f)$ exists, then $\mathrm{lub}\, M_0(f)$ exists and
> $\mathrm{lub}\, M_0(f) = \inf \Lambda(f)$.*

#### Boundary condition and verified counterexample

When $X$ has fewer than two distinct points — for example $X = \{0\} \subseteq \mathbb{R}$ with
$Y = \mathbb{R}$ and $f(0) = 0$ — the function $f$ belongs to $\mathrm{Lip}(X, \mathbb{R})$ with
$\Lambda(f) = [0, \infty)$, so $\inf \Lambda(f) = 0$ exists constructively
(`isConstructiveInf_lipConstSet_singleton_zero`). However, $X_0 = \emptyset$ and hence
$M_0(f) = \emptyset$, which has no least upper bound in $\mathbb{R}$ because every real number is
an upper bound of $\emptyset$ (`not_exists_isLUB_slopeSet_singleton_zero`). (By contrast, parts (i)
and (iii) of Proposition 1.9 hold without any nontriviality assumption because existence of
$\sup M_0(f)$ or $\mathrm{lub}\, M_0(f)$ in $\mathbb{R}$ already forces $M_0(f)$ to be nonempty.)

#### Formalized resolution

In `LipschitzConstants.lean`, Proposition 1.9(i) and (iii) are proved for arbitrary metric spaces
(`isConstructiveInf_lipConstSet_of_isConstructiveSup_slopeSet` and
`isConstructiveInf_lipConstSet_of_isLUB_slopeSet`), while Proposition 1.9(ii) is proved under
`[Nontrivial X]` (`isLUB_slopeSet_of_isConstructiveInf_lipConstSet`), where $X_0$ is nonempty and
$\Lambda(f) = [M_0(f))$.

---

### 3. Minor Typographical Conventions in `arXiv:1804.06757v5`

The following minor typographical points in `submission.tex` are noted for completeness (none
requires altering any mathematical theorem):

* **Proposition 1.12(i) (`submission.tex` line 781) & Theorem 2.16(i) (`submission.tex` line 1294)**:
  Line 781 writes $g|_A = f$ for the dense subset $D \subseteq X$ introduced on line 779, and line
  1294 writes $g^*_\nu, {}^*g_\nu \in S(X, \lambda)$ for the modulus $\nu$ introduced on line 1292.
  Both are formalized with the intended symbols $D$ and $\nu$ in `existsUnique_extension_of_dense`
  and `modulusMcShaneWhitney_extension`.
* **Section 4 seminorm remarks (`submission.tex` lines 1841 & 1859–1861)**: Line 1841 writes
  $f \in \mathbb{F}(X, Y)$ in the definition of $p\text{-}\mathrm{Lip}(X, \sigma)$ for real-valued
  maps ($|f(x) - f(y)| \le \sigma\, p(x - y)$), which is typed as `f : X → ℝ` in
  `seminormLipWithSet`. In the italicized McShane--Whitney analytic Hahn--Banach remark on lines
  1859–1861, the second branch assumes $\forall a \in A,\ g(a) \ge p(a)$ for a linear map
  $g : A \to \mathbb{R}$ and seminorm $p$; by linearity and $p \ge 0$, that hypothesis implies
  $g = 0$ and $p|_A = 0$, under which ${}^*g(x) = p(x) \ge p(x)$ holds literally
  (`seminormMWUpperExt_hahnBanach_of_ge_literal` and `seminormHahnBanach_mw_literal`, witnessed on
  $X = \mathbb{R}^2$, $p(x, y) = |y|$, $A = \mathbb{R} \times \{0\}$ in
  `prodFirstAxis_seminormHahnBanach_witness`). Alongside the literal statement,
  `ApproximateExtension.lean` also proves the symmetric lower-bound formulation under
  $\forall a \in A,\ -p(a) \le g(a)$ (`seminormMWUpperExt_hahnBanach_of_neg_le` and
  `seminormHahnBanach_mw_dual`).

## Source & Attribution

- **Title**: *McShane-Whitney extensions in constructive analysis*
- **Author(s)**: Iosif Petrakis
- **Copyright**: Copyright © 2020 Iosif Petrakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.06757 (`arXiv:1804.06757v5`); DOI: https://doi.org/10.23638/LMCS-16(1:18)2020; Logical Methods in Computer Science, Volume 16, Issue 1 (February 17, 2020) lmcs:4455
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All definitions, lemmas, propositions, theorems, corollaries, Brouwerian reverse-mathematics
cotransitivity arguments, and explicit remarks in Sections 1–4 of `arXiv:1804.06757v5` are
formalized inside `namespace Papers.arxiv_1804_06757` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

Because Lean's `Mathlib` real numbers and metric spaces operate under standard Lean axioms, the
paper's constructive distinctions (such as Bishop locatedness `IsLocated`, constructive suprema and
infima `IsConstructiveSup` and `IsConstructiveInf`, strong vs. weak Lipschitz constants
`HasLipschitzConst` vs. `HasWeakLipschitzConst`, and McShane–Whitney pairs `IsMcShaneWhitneyPair`)
are defined with their exact Bishop-style existential and $\epsilon$-approximation predicates and
bridged to `Mathlib` and `TauCeti` carriers (`IsLUB`, `IsGLB`, `LipschitzWith`, `HolderWith`,
`Subadditive`, `ConvexOn`, `ConcaveOn`, and `Seminorm`, together with local `IsLipschitz`,
`lipschitzSeminorm`, `paschHausdorffLower`, `paschHausdorffUpper`, `uniformNorm`, and
`IsSublinear`). In addition, the Brouwerian reverse-mathematics remarks (Definition 1.1 footnote,
Section 1 $\inf \Lambda(f)$ remark, and Remark 2.2) are proved constructively from explicit real
cotransitivity hypotheses without invoking `Classical.em` on the witness proposition, and the
approximate McShane–Whitney theorem (Theorem 3.5) is proved by formalizing the paper's
finite-dimensional compact closed-ball reduction (`approxRadius` and `K_r`) rather than bypassing
it classically.

## Module Structure

The formalization consists of seven Lean 4 modules under `namespace Papers.arxiv_1804_06757`:

- `Papers.arxiv_1804_06757.ConstructiveExtrema` (`ConstructiveExtrema.lean`) — Section 1
  (Definitions 1.1–1.3, Proposition 1.4, Theorem 1.5, Corollary 1.6): constructive suprema/infima,
  Mandelkern duality, Brouwerian cotransitivity witnesses, real moduli of uniform continuity,
  real-parameterized Lipschitz spaces, discrete-metric counterexample $\mathrm{id} : \mathbb{N} \to \mathbb{R}$,
  Lipschitz algebra, and extremal Lipschitz sandwich & uniform density on totally bounded spaces.
- `Papers.arxiv_1804_06757.LipschitzConstants` (`LipschitzConstants.lean`) — Section 1
  (Definition 1.7, Propositions 1.8–1.9, Definition 1.10, Propositions 1.11–1.12): slope sets
  $M_0(f)$, Lipschitz and co-Lipschitz constant sets $\Lambda(f)$ and $\Xi(f)$, strong and weak
  Lipschitz constants $L(f)$ and $L^*(f)$, unit-sphere representation of linear functionals on
  normed spaces, and unique constant-preserving Lipschitz extensions from dense subsets into
  complete metric spaces.
- `Papers.arxiv_1804_06757.McShaneWhitneyPairs` (`McShaneWhitneyPairs.lean`) — Section 2.1
  (Definition 2.1, Remark 2.2, Theorem 2.3, Definition 2.4, Proposition 2.5): lower and upper
  McShane–Whitney extensions $g^*$ and ${}^*g$, `1`-Lipschitz reduction for McShane–Whitney pairs,
  Brouwerian witness evaluation at $x = 2$, the McShane–Whitney extension and uniqueness theorem,
  Bishop compactness, local compactness, local total boundedness, locatedness, and sufficient
  conditions for McShane–Whitney pairs.
- `Papers.arxiv_1804_06757.ExtensionProperties` (`ExtensionProperties.lean`) — Sections 2.1–2.2
  (Propositions 2.6–2.9, Definition 2.10, Lemma 2.11, Proposition 2.12): locatedness of
  McShane–Whitney pairs, preservation of bounds and constructive extrema, two-step extension
  invariance, preservation of strong Lipschitz constants, subadditivity and scalar homogeneity, and
  local McShane–Whitney pairs.
- `Papers.arxiv_1804_06757.HolderAndModulus` (`HolderAndModulus.lean`) — Section 2.3
  (Definitions 2.13–2.15, Theorem 2.16): $\alpha$-Hölder spaces for $\alpha \in (0, 1]$,
  subadditive strictly increasing moduli of continuity $\nu$, spaces $S(X, Y, \nu)$ of
  $\nu$-continuous maps, linear and concave power moduli, $\nu$-McShane–Whitney pairs, and
  $\nu$-continuous and Hölder McShane–Whitney extension theorems.
- `Papers.arxiv_1804_06757.NormedSpaces` (`NormedSpaces.lean`) — Section 3.1
  (Definition 3.1, Propositions 3.2–3.3, Theorem 3.4): convexity and concavity preservation of
  ${}^*g$ and $g^*$, sublinearity and superlinearity of extensions of Lipschitz linear functionals
  on subspaces, compact unit-segment construction $\mathbb{I}x_0$, and the Lipschitz Hahn–Banach
  corollary on $\mathbb{R}x_0$.
- `Papers.arxiv_1804_06757.ApproximateExtension` (`ApproximateExtension.lean`) — Section 3.2
  (Theorem 3.5) and Section 4: coercivity radius $r = \frac{2(1+\epsilon)}{\epsilon}\lVert x\rVert$,
  closed-ball compactness reduction on finite-dimensional subspaces, shift reduction
  $h(a) = g(a) - g(0)$, the approximate McShane–Whitney theorem for normed spaces, and Section 4's
  seminorm $p$-Lipschitz spaces, $p$-McShane–Whitney theorem, and analytic Hahn–Banach extensions.
