# On Hom-Leibniz and Hom-Lie-Yamaguti Superalgebras (`arXiv:1805.04998v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of Donatien Gaparayi, Sylvain Attan, and A. Nourou Issa, *On Hom-Leibniz and Hom-Lie-Yamaguti Superalgebras* (`arXiv:1805.04998v1`).

## Formalization Notes

Notes on three minor sign omissions in `main.tex` (`arXiv:1805.04998v1`) resolved during formalization.

### 1. Missing `(-1)^{|x||z|}` Factor on `J_α(x, y, z)` in the Hom-Super Akivis Identities

- **Source location**: `main.tex`, Definition 2.5 (Eq. (8), lines 181–182) and Proposition 3.1 (Eq. (11), line 256).
- **Statement in source**: With the Hom-super-Jacobian defined in Definition 2.2 `(iii)` (`main.tex:146`) as
  $$J_\alpha(x, y, z) := (x \ast y) \ast \alpha(z) + (-1)^{|x|(|y|+|z|)}(y \ast z) \ast \alpha(x) + (-1)^{|z|(|x|+|y|)}(z \ast x) \ast \alpha(y),$$
  Eq. (8) writes
  $$J_\alpha(x, y, z) = \circlearrowleft_{(x,y,z)} (-1)^{|x||z|} \{x, y, z\} - \circlearrowleft_{(x,y,z)} (-1)^{(|y|+|z|)|x|} \{y, x, z\},$$
  and Eq. (11) writes
  $$J_\alpha(x, y, z) = \circlearrowleft_{(x,y,z)} (-1)^{|x||z|} (x \ast y) \ast \alpha(z).$$
- **Note**: Expanding $[[x, y], \alpha(z)]$ shows that the leading term $(x \ast y) \ast \alpha(z)$ carries coefficient $+1$ in $J_\alpha(x, y, z)$ and coefficient $(-1)^{|x||z|}$ on the right-hand sides of Eq. (8) and Eq. (11). Multiplying $J_\alpha(x, y, z)$ by $(-1)^{|x||z|}$ aligns all six cyclic signs (matching `(SHLY5)` in Definition 2.7, `main.tex:224`). When $|x| = |z| = 1$ and $|y| = 0$, $(-1)^{|x||z|} = -1$, so the unscaled equality fails whenever $J_\alpha(x, y, z) \neq 0$ (assuming $2 \neq 0$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1805_04998.erratum_missing_koszul_sign_counterexample` in `Papers/arxiv_1805_04998/Characterizations.lean` constructs the `(3|3)`-dimensional multiplicative left Hom-Leibniz superalgebra over `ℚ` on `Fin 6 → ℚ` with even basis $e_0, e_1, e_5 \in L_0$, odd basis $e_2, e_3, e_4 \in L_1$, products $e_0 \ast e_2 = e_3$, $e_2 \ast e_0 = -e_3$, $e_3 \ast e_4 = e_1$, $e_2 \ast e_4 = e_5$, $e_0 \ast e_5 = e_1$ (all other basis products zero), and $\alpha = \mathrm{id}$, where $J_\alpha(e_2, e_0, e_4) = -e_1 \neq e_1 = \circlearrowleft_{(e_2,e_0,e_4)} (-1)^{|x||z|}(x \ast y) \ast \alpha(z)$.
  - Amended statements: `HomSuperalgebra.IsHomAkivisSuperalgebra` (`PaperLib/Algebra/HomSuperalgebra/Defs.lean`) and `Papers.arxiv_1805_04998.leftHomLeibniz_homSuperJacobian_eq` (`Characterizations.lean`), which include the `koszulSign i k` (`(-1)^{|x||z|}`) factor on `HomSuperalgebra.homSuperJacobianHom i j k`.

### 2. Missing Minus Sign in Graded Skew-Symmetry of Hom-Akivis Superalgebras

- **Source location**: `main.tex`, Definition 2.5 (unnumbered first display at line 180, preceding Eq. (8)).
- **Statement in source**: Writes `[x, y] = (-1)^{|x||y|}[y, x]` (and `[x, y, z]` for `{x, y, z}` on line 181).
- **Discrepancy & repair**: Super-skew-symmetry requires `[x, y] = -(-1)^{|x||y|}[y, x]`, as written in Definition 2.2 `(iv)` (`main.tex:150`) and Definition 2.7 (`main.tex:222`) and satisfied by the supercommutator `[x, y] := x * y - (-1)^{|x||y|} y * x` in Proposition 2.6 (`main.tex:197`). `HomSuperalgebra.IsHomAkivisSuperalgebra` (`PaperLib/Algebra/HomSuperalgebra/Defs.lean`) uses `IsSuperSkewBilin 𝒜 br`.

### 3. Missing `(-1)^{|x||y|}` Factor in the Yamaguti Ternary Associator Formula

- **Source location**: `main.tex`, Section 4, Eq. (16) (line 345).
- **Statement in source**: Writes
  $$\{x, y, z\} := as_\alpha(y, x, z) - as_\alpha(x, y, z)$$
  for homogeneous elements $x, y, z \in L$, and immediately deduces Eq. (17) (`{x, y, z} = -(x * y) * α(z)`, line 349).
- **Note**: In a left Hom-Leibniz superalgebra, `as_α(y, x, z) = -(-1)^{|x||y|} α(x) * (y * z)` and `as_α(x, y, z) = -(-1)^{|x||y|} α(y) * (x * z)` (Eq. (7)), so `(-1)^{|x||y|} as_α(y, x, z) - as_α(x, y, z) = -(x * y) * α(z)`. Without the Koszul sign `(-1)^{|x||y|}` on `as_α(y, x, z)`, for odd elements $|x| = |y| = 1$ with $x = y$, `as_α(x, x, z) - as_α(x, x, z) = 0 ≠ -(x * x) * α(z)`.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_1805_04998.erratum_tlsr2_missing_koszul_sign_counterexample` in `Papers/arxiv_1805_04998/HomLieYamaguti.lean` evaluates on the `(1|2)`-graded multiplicative left Hom-Leibniz superalgebra `witnessGrading ℚ` (`x = e₁ ∈ L₁`, `y = e₂ ∈ L₁`), showing `as_α(x, x, x) - as_α(x, x, x) = 0 ≠ 2 • y = -(x * x) * α(x)`.
  - Amended statement: `Papers.arxiv_1805_04998.yamagutiAssociatorDiff` and `Papers.arxiv_1805_04998.yamagutiAssociatorDiff_eq_yamagutiTernary` (`HomLieYamaguti.lean`), which define `(-1)^{|x||y|} as_α(y, x, z) - as_α(x, y, z)`.

## Source & Attribution

- **Title**: *On Hom-Leibniz and Hom-Lie-Yamaguti Superalgebras*
- **Author(s)**: Donatien Gaparayi, Sylvain Attan, A. Nourou Issa
- **Copyright**: Copyright © 2018 Donatien Gaparayi, Sylvain Attan, A. Nourou Issa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1805.04998 (`arXiv:1805.04998v1`); arXiv math.RA (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, corollaries, remarks, and theorems in Sections 1–4 of `main.tex` (`arXiv:1805.04998v1`), generalized from vector spaces over a field to modules over an arbitrary commutative ring `R` (`ZMod 2`-graded via `ZMod 2 → Submodule R A` with `[DirectSum.Decomposition 𝒜]` where decomposition is used), and verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Section 2 (`Preliminaries.lean`)**:
  - Even and odd graded linear maps (`evenGradedMap_iff`, `oddGradedMap_iff` via `TauCeti.LinearMap.IsHomogeneous`, Definition 2.1 `(i)`).
  - Multiplicative `n`-ary, binary, ternary, and binary-ternary Hom-superalgebras (`multiplicativeBinaryHomSuperalgebra_iff_nary`, `multiplicativeTernaryHomSuperalgebra_iff_nary`, and `HomSuperalgebra.{IsNaryHomSuperalgebra, IsHomSuperalgebra, IsTernaryHomSuperalgebra, IsBinaryTernaryHomSuperalgebra}`, Definition 2.1 `(ii)`).
  - Hom-associator `as_α`, Hom-associative superalgebras, Hom-super-Jacobian `J_α`, Hom-Lie superalgebras, and specializations at `α = LinearMap.id` (Definition 2.2, Eqs. (3)–(4)).
  - Left and right Hom-Leibniz superalgebras, flip duality `x · y = y * x`, and the Hom-associator identity `as_α(x, y, z) = -(-1)^{|x||y|} α(y) * (x * z)` (Definition 2.3, Eq. (5); Remark 2.4, Eq. (6); and Eq. (7)).
  - Hom-Akivis superalgebras and the supercommutator-Hom-associator construction on any multiplicative non-Hom-associative superalgebra (Definition 2.5, unnumbered line 180 display and Eq. (8); Proposition 2.6).
  - Hom-Lie-Yamaguti superalgebras `(SHLY1)`–`(SHLY8)` and reductions to Hom-Lie superalgebras (`tern = 0`) and ordinary Hom-Lie-Yamaguti algebras (`purelyEvenGrading`) (Definition 2.7 and Section 1).
- **Section 3 (`Characterizations.lean`)**:
  - Associated Hom-Akivis superalgebra `(L, [·,·], as_α, α)` and the Koszul-signed Hom-super-Jacobian identity `(-1)^{|x||z|} J_α(x, y, z) = ↺_{(x,y,z)} (-1)^{|x||z|} (x * y) * α(z)` (Proposition 3.1, Eqs. (9)–(11); see `## Formalization Notes` for the `(-1)^{|x||z|}` factor on `J_α(x, y, z)`).
  - Necessary and sufficient condition for Hom-super Lie admissibility of a left Hom-Leibniz superalgebra (Corollary 3.2).
  - Derived identities `(x * y + (-1)^{|x||y|} y * x) * α(z) = 0` and `α(x) * [y, z] = [x * y, α(z)] + (-1)^{|x||y|} [α(y), x * z]`, together with their purely even specializations (Proposition 3.3, Eqs. (12)–(13), and Remark 3.4).
- **Section 4 (`HomLieYamaguti.lean`)**:
  - Left translation operators `Λ_a b = a * b` and their twisted derivation identities (Eqs. (14)–(15)).
  - The Yamaguti ternary bracket `{x, y, z} = (-1)^{|x||y|} as_α(y, x, z) - as_α(x, y, z) = -(x * y) * α(z)` and its `2`-multiple / half-supercommutator forms (Eqs. (16)–(19); see `## Formalization Notes` for the `(-1)^{|x||y|}` Koszul sign in Eq. (16)).
  - Verification of `(SHLY1)`–`(SHLY8)` and the main theorem that every multiplicative left Hom-Leibniz superalgebra carries a natural Hom-Lie-Yamaguti superalgebra structure (Theorem 4.1), instantiated on a concrete non-degenerate `(1|2)`-graded left Hom-Leibniz superalgebra with `α ≠ id` (`witness_isHomLieYamagutiSuperalgebra`).

## Module Map

- `Papers/arxiv_1805_04998/Preliminaries.lean`: graded maps, Hom-superalgebras, Hom-associative, Hom-Lie, left/right Hom-Leibniz, Hom-Akivis, Proposition 2.6, and Hom-Lie-Yamaguti superalgebras.
- `Papers/arxiv_1805_04998/Characterizations.lean`: Proposition 3.1, Corollary 3.2, Proposition 3.3, Remark 3.4, and the sign-factor counterexample (`erratum_missing_koszul_sign_counterexample`).
- `Papers/arxiv_1805_04998/HomLieYamaguti.lean`: left translations, Yamaguti ternary bracket identities, `(SHLY1)`–`(SHLY8)`, Theorem 4.1 (`leftHomLeibniz_has_homLieYamagutiSuperalgebra`), the `(1|2)`-graded witness (`witness_isHomLieYamagutiSuperalgebra`), and the Eq. (16) sign counterexample (`erratum_tlsr2_missing_koszul_sign_counterexample`).
