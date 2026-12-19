# Formalization of `arXiv:1808.05060v3`

> This formalization is of v3 of the paper on arXiv; see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Angus Gruen and Kim Morrison, *Computing Modular Data for Pointed Fusion Categories* (`arXiv:1808.05060v3`).

For a finite group `G` and a unitary 3-cocycle `ω`, the paper gives explicit formulas for the `S` and `T` matrices of the Drinfeld center `Z(Vec_G^ω)` in terms of projective characters of centralizers. The formalization proves those formulas (Theorem 2.1), the ribbon equivalence `Rep(D^ω G) ≃ Z(Vec_G^{ω⁻¹})` with the representations of the twisted quantum double that underlies them (Theorem 2.4 and Appendix B), the classification of simple objects, modularity, and the supporting results on projective representations (Section 3 and Appendix A). Everything lives in `namespace Papers.arxiv_1808_05060` and is proved without `sorry` under the standard Lean axioms.

Section, theorem and equation numbers follow the compiled PDF of `arXiv:1808.05060v3`: Section 1 is the introduction, and Sections 2, 3 and 4 are `.source/chap1.tex`, `.source/chap2.tex` and `.source/chap3.tex`.

## Source & Attribution

- **Title**: *Computing Modular Data for Pointed Fusion Categories*
- **Author(s)**: Angus Gruen, Kim Morrison
- **Source**: <https://arxiv.org/abs/1808.05060v3> (`arXiv:1808.05060v3`, math.QA, 2018)
- **Source Paper License**: arXiv.org perpetual, non-exclusive license 1.0 (`LicenseRef-arXiv-nonexclusive-distrib-1.0`, <https://arxiv.org/licenses/nonexclusive-distrib/1.0/>)
- **Formalization License**: Apache-2.0

## Scope

Every numbered definition, theorem, lemma and corollary, and every key equation, of Sections 2 and 3 and Appendices A and B is formalized, on carriers from `Mathlib`, `TauCeti` and `PaperLib` (`NormalizedThreeCocycle`, `PointedGradedVec`, `Center`, `BraidedRev`, `IsModularCategory`, `categoricalSMatrix`, `TauCeti.IsFactorSet`, `TauCeti.IsIrreducibleProjectiveRep`).

The following unnumbered remarks are not formalized:

- the reduction "without loss of generality `ω` is unitary" (every 3-cocycle is cohomologous to a unitary one, and cohomologous cocycles give equivalent categories);
- the Flannery-O'Brien finite presentation of `G_β` in Section 3.1;
- the `(ℤ/2)^5` footnote;
- the containment `Gal(ℚ[S_x]/ℚ) ⊂ Gal(ℚ[T]/ℚ)`;
- the remark that `{ω_i⁻¹}` is again a set of orbit representatives;
- Section 4 (`.source/chap3.tex`), which reports GAP and `nauty` computations for groups of order up to 63 and contains no numbered statements.

Universes and finiteness: `Cocycles.lean`, `PointedPivotal.lean`, `PointedSpherical.lean`, `Automorphisms.lean`, `ProjectiveReps.lean` and `ProjectiveDecomp.lean` are universe-polymorphic where that is natural. From `TwistedDouble.lean` onwards the group is `G : Type` with `[Fintype G] [DecidableEq G]`, and representations are carried by modules in `Type`.

## Reading the Formalization

Start with [Main.lean](Papers/arxiv_1808_05060/Main.lean), which lists the headline theorems and checks them on two examples, and then [ModularData.lean](Papers/arxiv_1808_05060/ModularData.lean), which states Theorem 2.1 in the paper's notation: `ρ` and `ψ` are irreducible projective representations of the centralizers of the class representatives `a` and `b`, `χ` is the projective character, and `a_`, `b_` are the conjugating elements `a_g`, `b_h` of the paper.

The paper's many "by the cocycle condition" steps are identities between products of values of `ω` (and of the derived 2-cochains `θ_g` and `γ_g`) in the abelian group `ℂˣ`. All of them are collected in [Cocycles.lean](Papers/arxiv_1808_05060/Cocycles.lean) as named lemmas, each with a docstring saying which axiom it verifies, and each proved by one call to the `cocycle` tactic defined (locally) in that file: `cocycle [h₁, …, hₙ]` proves such an identity from the listed instances `hᵢ` of the 3-cocycle condition (or of Equations (2.7) to (2.9)) by linear arithmetic over the exponents, and `cocycle [...] using [w₁, …]` first rewrites along the group-word identities `wⱼ` (for example commutation relations in a centralizer). Each proof therefore records exactly which instances of the cocycle condition the identity needs.

## Module Inventory

| Module | Contents | Source Correspondence |
| :--- | :--- | :--- |
| [Cocycles.lean](Papers/arxiv_1808_05060/Cocycles.lean) | Normalized 3-cocycle operations (`invThreeCocycle`, `pullbackThreeCocycle`), derived 2-cochains `theta` and `gamma`, the `cocycle` tactic, all scalar cocycle identities used by the other modules, the conjugation scalar `conjScalar`, unitary 3-cocycles | Eq. (2.1), Section 2.2, Eqs. (2.7), (2.8), (2.9) |
| [ProjectiveReps.lean](Papers/arxiv_1808_05060/ProjectiveReps.lean) | Projective representations, projective characters, finite central extension lifting (general, unitary, and root-of-unity cocycles), character identities | Defs. 2.2, 2.3; Eqs. (2.4) to (2.6); Thm. 3.1 / A.7; Cor. 3.2 / A.8; Defs. A.1, A.2, A.4 |
| [ProjectiveDecomp.lean](Papers/arxiv_1808_05060/ProjectiveDecomp.lean) | Complete reducibility, unique irreducible decomposition, character uniqueness, orthogonality relations, cyclic group projective representations | Thms. A.3, A.5, A.6; Section 3.1 cyclic remark |
| [TwistedDouble.lean](Papers/arxiv_1808_05060/TwistedDouble.lean) | Twisted quantum double `D^ω G` as a ribbon quasi-Hopf algebra (`Δ`, `ε`, `Φ`, `S`, `α`, `β`, `R`, `v`) | Section 2.2 |
| [PointedPivotal.lean](Papers/arxiv_1808_05060/PointedPivotal.lean) | Canonical pivotal structure on `PointedGradedVec ℂ G ω` | Section 2.1, Section 2.2 |
| [PointedSpherical.lean](Papers/arxiv_1808_05060/PointedSpherical.lean) | Canonical spherical structure on `PointedGradedVec ℂ G ω` and Drinfeld center carrier `DrinfeldCenter G ω := BraidedRev (Center (PointedGradedVec ℂ G ω))` | Section 2.1, Section 2.2 |
| [Automorphisms.lean](Papers/arxiv_1808_05060/Automorphisms.lean) | `k`-linear strong monoidal equivalences `Vec_G^{θ^*(ω)} ≃ Vec_G^ω` induced by group automorphisms `θ : G ≃* G` | Lemma 3.4 |
| [RepTwistedDouble.lean](Papers/arxiv_1808_05060/RepTwistedDouble.lean) | Finite-dimensional representation category `RepDouble G ω` with linear, monoidal, and braided structures | Section 2.2, Appendix B |
| [RepTwistedDoubleRibbon.lean](Papers/arxiv_1808_05060/RepTwistedDoubleRibbon.lean) | Rigid, pivotal, spherical, balanced, and ribbon structures on `RepDouble G ω` | Section 2.2, Appendix B |
| [CenterEquivalence.lean](Papers/arxiv_1808_05060/CenterEquivalence.lean) | Equivalence of `ℂ`-linear abelian categories `RepDouble G ω ≌ DrinfeldCenter G (invThreeCocycle ω)` (`instAdditiveRepDoubleToCenter`, `instLinearRepDoubleToCenter`) | Lemmas B.1 and B.5 |
| [CenterEquivalenceMonoidal.lean](Papers/arxiv_1808_05060/CenterEquivalenceMonoidal.lean) | Braided ribbon monoidal equivalence `Rep(D^ω G) ≃ Z(Vec_G^{ω⁻¹})` and preservation of twists, traces, quantum dimensions, and Hopf links | Theorem 2.4, Corollary 2.5, Lemmas B.2 to B.4 |
| [SimpleObjects.lean](Papers/arxiv_1808_05060/SimpleObjects.lean) | Conjugacy-class block decomposition, restriction and induction from centralizers, finite semisimplicity of `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})` | Section 2.3.1 |
| [SimpleClassification.lean](Papers/arxiv_1808_05060/SimpleClassification.lean) | Ribbon category structure on `Z(Vec_G^{ω⁻¹})` (`ribbonCategory_drinfeldCenter`) and bijection between simple isomorphism classes of `Rep(D^ω G)` / `Z(Vec_G^{ω⁻¹})` and pairs `(K, [ρ])` | Section 2.3.1, Theorem 2.4 |
| [ModularData.lean](Papers/arxiv_1808_05060/ModularData.lean) | Character conjugation formula, twist scalar and `T`-matrix (Eq. 2.2), Hopf link and normalized `S`-matrix (Eq. 2.3), assembled Theorem 2.1, matrix-level Corollary 2.5, and abelian simplification | Theorem 2.1, Corollary 2.5, Eqs. (2.2), (2.3), (2.10), Section 3.2 |
| [Modularity.lean](Papers/arxiv_1808_05060/Modularity.lean) | Completeness of irreducible projective characters on twisted class functions, unitarity and non-degeneracy of the `S`-matrix, `IsModularCategory` for `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})` | Section 1, Section 2.1, Section 2.3.3 |
| [GaloisSymmetry.lean](Papers/arxiv_1808_05060/GaloisSymmetry.lean) | Central character elements in `D^ω G`, Verlinde character law, right duality on simple classes, and Coste-Gannon Galois symmetry on `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})` | Lemma 3.3 |
| [Main.lean](Papers/arxiv_1808_05060/Main.lean) | Entry point, and the headline theorems checked on two examples: `Multiplicative (ZMod 2)` with the nontrivial cocycle `zmodTwoTwistedOmega ℂ` (the semion, with twist `i` and `S`-matrix entry `-1/2`), and `Equiv.Perm (Fin 3)` with the trivial cocycle | Non-vacuity of Theorems 2.1 and 3.1, Corollary 2.5, Lemmas 3.3 and 3.4 |

## Paper-to-Lean Correspondence

| Source Result | Lean Declaration (`Papers.arxiv_1808_05060.*`) |
| :--- | :--- |
| Eq. (2.1) (`θ_g(x, y)`) | `theta`, `theta_def`, `thetaOnCentralizer` |
| Theorem 2.1 (assembled modular data, Eqs. 2.2 and 2.3) | `drinfeldCenter_modularData`, `repDouble_modularData` |
| Theorem 2.1, Eq. (2.2) (`T`-matrix) | `twistScalar`, `drinfeldTwistScalar`, `tMatrix`, `drinfeldTMatrix`, `twistScalar_induceFromCentralizer_eq`, `twist_induceFromCentralizer_eq_smul`, `drinfeldCenter_twist_induce_eq_smul` |
| Theorem 2.1, Eq. (2.3) (`S`-matrix) | `hopfLink_dual_induceFromCentralizer_eq_smul`, `sMatrixNorm`, `drinfeldSMatrixNorm`, `sMatrixNorm_induceFromCentralizer_eq`, `drinfeldCenter_hopfLink_dual_induce_eq_smul` |
| Definition 2.2 (`β`-projective rep) | `IsBetaProjectiveRep` |
| Definition 2.3 (projective character) | `projectiveCharacter` |
| Eq. (2.4) (1D character multiplicativity) | `projectiveCharacter_mul_of_finrank_eq_one`, `not_projectiveCharacter_mul_general` |
| Eq. (2.5) (character conjugation) | `projectiveCharacter_conj` |
| Eq. (2.6) (character of inverse) | `projectiveCharacter_inv` |
| Theorem 2.4 (braided ribbon equivalence) | `repDoubleEquivCenter`, `instAdditiveRepDoubleToCenter`, `instLinearRepDoubleToCenter`, `instBraidedRepDoubleToCenter`, `instIsPivotalRepDoubleToCenter`, `repDoubleToCenter_preserves_twist`, `ribbonCategory_drinfeldCenter` |
| Corollary 2.5 (modular data equality) | `categoricalSMatrix_drinfeldCenter_reindex`, `drinfeldSMatrixNorm_reindex`, `drinfeldTwistScalar_reindex`, `drinfeldTMatrix_reindex`, `repDoubleToCenter_preserves_trace`, `repDoubleToCenter_preserves_quantumDim`, `repDoubleToCenter_preserves_hopfLink` |
| Eqs. (2.7), (2.8), (2.9) (cocycle identities) | `theta_cocycle`, `theta_gamma_rel`, `gamma_cocycle` |
| Section 2.3.1 (simple object classification) | `simpleClassesEquivIrreps`, `simpleClassesEquivIrreps_symm_mk`, `drinfeldSimpleClassesEquivIrreps`, `drinfeldSimpleClassesEquivIrreps_symm_mk` |
| Modularity (Section 1, Section 2.1, Section 2.3.3) | `sMatrixNorm_mul_conjTranspose`, `isModularCategory_repDouble`, `isModularCategory_drinfeldCenter` |
| Eq. (2.10) (conjugate character formula) | `conjugate_projectiveCharacter` |
| Theorem 3.1 / Theorem A.7 (group extension lifting) | `exists_finiteGroupExtension_of_unitary`, `exists_finiteGroupExtension`, `FiniteRescaledExtension`, `FiniteGroupExtension`, `liftToFiniteExtension`, `restrictFromFiniteExtension`, `liftToFiniteExtension_injective`, `liftToFiniteExtension_mem_range_iff` |
| Corollary 3.2 / Corollary A.8 (irreducibility correspondence) | `exists_finiteGroupExtension_of_unitary`, `isIrreducible_iff_liftToRescaledExtension`, `isIrreducible_iff_liftToFiniteExtension` |
| Section 3.1 (cyclic group remark) | `cyclic_irreducible_finrank_eq_one`, `cyclic_generator_pow_eq`, `cyclic_root_gives_irreducible` |
| Section 3.2 (abelian simplification) | `sMatrixNorm_abelian_eq`, `drinfeldSMatrixNorm_abelian_eq` |
| Lemma 3.3 (Coste-Gannon Galois symmetry) | `galois_symmetry_sMatrix_intermediateField`, `galois_symmetry_sMatrix`, `galois_symmetry_drinfeldSMatrixNorm`, `galoisPerm`, `galoisPerm_spec` |
| Lemma 3.4 (automorphism pullback equivalence) | `pointedGradedVecAutEquiv`, `instAdditivePointedGradedVecAutFunctor`, `instLinearPointedGradedVecAutFunctor`, `instMonoidalPointedGradedVecAutFunctor` |
| Definitions A.1 and A.2 | Upstream `TauCeti.ProjectiveLinearEquiv` and `TauCeti.IsProjectiveRep.prod` (character lemmas `projectiveCharacter_eq_of_equiv`, `projectiveCharacter_prod`) |
| Theorem A.3 (complete reducibility) | `projective_complete_reducibility` |
| Definition A.4 (irreducible projective rep) | Upstream `TauCeti.IsIrreducibleProjectiveRep` |
| Theorem A.5 (unique decomposition) | `exists_decomp_irreducible`, `decomp_irreducible_unique` |
| Theorem A.6 (character determines rep) | `projective_rep_determined_by_character` |
| Lemmas B.1 to B.5 | `repDoubleEquivCenter`, `repDoubleToCenterCoreMonoidal`, `instBraidedRepDoubleToCenter`, `instIsPivotalRepDoubleToCenter`, `halfBraidingOfRepDouble` |

## Formalization Notes

The formalization found the following discrepancies and local slips in `arXiv:1808.05060v3`. None affects the main results once the indicated repair is made. Items are cited by the numbering of the compiled PDF.

1. **Equation (2.4) (dimension restriction, `.source/chap1.tex:51`)**: The paper displays `χ_ρ(g) χ_ρ(h) = β(g, h) χ_ρ(gh)` for an arbitrary `β`-projective representation `(V, ρ)`. This identity holds for 1-dimensional projective representations (`projectiveCharacter_mul_of_finrank_eq_one`), where `χ_ρ` coincides with the scalar action, but fails in every dimension greater than 1 (at `g = h = e` with normalized `β(e, e) = 1`, the left-hand side is `(dim V)^2` while the right-hand side is `dim V`). Both the 1-dimensional theorem and a 2-dimensional counterexample with unitary 2-cocycle `β = 1` (`not_projectiveCharacter_mul_general`) are formalized in `ProjectiveReps.lean`.
2. **Proof of Lemma B.4 (inverted `β` factor in coevaluation of `Rep(D^ω G)`, `.source/appendixB.tex:162, 166`)**: Appendix B writes `(1 ⊗ ρ^*(β)) ∘ η_V` for the coevaluation map `ℂ → V ⊗ V^*` and argues that `S(β) = β⁻¹` scales the `g`-th graded piece by `ω⁻¹(g, g⁻¹, g)` to match `Z(Vec_G^{ω⁻¹})`. Under the forward associator `ω⁻¹(g, g⁻¹, g)` of `Vec_G^{ω⁻¹}` and plain evaluation `ε_V`, the right-dual zigzag identity requires coevaluation scalar `(ω⁻¹(g, g⁻¹, g))⁻¹ = ω(g, g⁻¹, g)` on `V_g`, i.e. `(ρ(β) ⊗ 1) ∘ η_V = (1 ⊗ ρ^*(β⁻¹)) ∘ η_V`. This corrected coevaluation is formalized and verified against the zigzag identities in `RepTwistedDoubleRibbon.lean`.
3. **Theorem 3.1 / Theorem A.7 and Definitions 2.2 and 2.3 (roots-of-unity rescaling, finiteness of `G`, and normalization of `β`, `.source/chap1.tex:29-36`, `.source/chap2.tex:17, 22`, `.source/appendixA.tex:8-11, 62, 65`)**:
   - Appendix A (`appendixA.tex:65`) states that a unitary 2-cocycle takes values in `|G|`-th roots of unity (and Section 3.1, `chap2.tex:22`, treats it as mapping into integers mod `m`). Strictly speaking, multiplying by the coboundary of a non-torsion `1`-cochain `c : G → U(1)` yields a normalized unitary 2-cocycle whose values are not roots of unity. Every cohomology class of 2-cocycles on a finite group `G` does admit a cohomologous `|G|`-th roots-of-unity representative (`exists_rescale_to_rootsOfUnity` in `ProjectiveReps.lean`). Rescaling along this cochain yields a finite central extension `FiniteRescaledExtension` for any normalized 2-cocycle (and in particular any unitary 2-cocycle), stated directly in `exists_finiteGroupExtension_of_unitary` and `exists_finiteGroupExtension` (Theorem 3.1 / A.7 and Corollary 3.2 / A.8), and also suffices for Equation (2.6) (`projectiveCharacter_inv`).
   - Theorem 3.1 and Theorem A.7 state "Let `G` be a group" without explicitly assuming `G` is finite, even though the proof immediately uses `|G|`; our theorems assume `[Finite G]`.
   - Section 2 (`chap1.tex:29-36`) and Appendix A (`appendixA.tex:8-11`) omit that `β` is normalized (`β(e, g) = β(g, e) = 1`), mentioning normalization only inside the proof of Theorem A.7 (`appendixA.tex:69`), though normalization is needed for `ρ(e) = id`, Equation (2.6), and `(e, 1)` being the identity of `G_β`. Our formalization works with normalized factor sets (`TauCeti.IsFactorSet β`).
4. **Section 3.2 abelian S-matrix normalization (and intermediate unnormalized `S`/`T` notation in Sections 2.3.2 and 2.3.3, `.source/chap2.tex:77`, `.source/chap1.tex:234-296`)**: The displayed abelian simplification in Section 3.2 omits the `1 / |G|` normalization factor present in Theorem 2.1 (Equation (2.3)), without which `S_{1, 1} = 1` instead of `1 / |G|` and `S Sᴴ = |G|² I`; `sMatrixNorm_abelian_eq` and `drinfeldSMatrixNorm_abelian_eq` (`ModularData.lean`) retain the exact `1 / |G|` factor so that the normalized S-matrix remains unitary (`sMatrixNorm_mul_conjTranspose`). Relatedly, intermediate derivation lines in Section 2.3.2 drop the tilde on unnormalized `S̃` before dividing by `|G|`, and Section 2.3.3 (`chap1.tex:296`) writes `T_V` instead of `|V| T_V` before dividing by `|V|`.
5. **Definition A.4 (`V ≠ {0}`) and finite-dimensionality of `V` (`.source/chap1.tex:29, 40-46`, `.source/appendixA.tex:8, 36-38, 40-42, 52-54`)**: Definition A.4 defines irreducibility via invariant subspaces without requiring `V ≠ {0}` (allowing `{0}` would violate uniqueness in Theorem A.5 and yield `χ_{ρ_a}(e) = 0` in Equation (2.2)), and Section 2 / Appendix A introduce `V` as a complex vector space without assuming `dim_ℂ V < ∞` (needed for traces in Definition 2.3 and Theorems A.5 and A.6). The formalization uses upstream `TauCeti.IsIrreducibleProjectiveRep` (which includes `Nontrivial V`) and explicit `[FiniteDimensional ℂ V]` hypotheses wherever a proof needs them. (A few character identities, such as `projectiveCharacter_inv` for Equation (2.6), hold without the hypothesis, because Mathlib's trace is `0` in infinite dimensions; they are stated without it.)
6. **Multiplicative cohomology coefficients `H³(G, ℂˣ)` vs. `H³(G, ℂ)` (`.source/chap1.tex:92`, `.source/chap2.tex:108-113`)**: Sections 2.2 and 3.3 write `H³(G, ℂ)` where multiplicative coefficients `ℂˣ` (or `U(1)`) are intended (with additive coefficients `ℂ`, `H³(G, ℂ) = 0` for every finite group `G`). The formalization uses multiplicative `ℂˣ`-valued `NormalizedThreeCocycle G ℂ`.
7. **Proof of Lemma B.1 (inverse functor formula, `.source/appendixB.tex:77`)**: The proof writes `ρ(δ_g x̄) = (β̄_x) ∘ P(x⁻¹ g x)` for the reconstructed `D^ω G`-action on `(V, β̄) ∈ Z(Vec_G^{ω⁻¹})`, where `β̄_x = β̄_{W_x}` is a morphism `W_x ⊗ V → V ⊗ W_x` rather than an endomorphism of `V`. In `CenterEquivalence.lean`, the inverse functor explicitly identifies `V_{x⁻¹ g x} ≅ W_x ⊗ V_{x⁻¹ g x}` and `V_g ⊗ W_x ≅ V_g` via the canonical basis vector of `W_x`.
8. **Proof of Lemma B.3 (projection index typo and omitted projector, `.source/appendixB.tex:150-152`)**: In the proof of Lemma B.3, line 150 omits the projector `ρ(δ_g ē)` onto `V_g`, and lines 151 to 152 write `ψ(δ_h ḡ) ⊗ ρ(δ_h ē)` and `ρ(δ_h ē) ⊗ ψ(δ_h ḡ)` where the `ρ`-factor should read `ρ(δ_g ē)` to match the R-matrix `R = ∑ δ_g ē ⊗ δ_h ḡ`; the corresponding braiding is formalized in `RepTwistedDouble.lean` (`braidingHomLinear`).
9. **Local slips in derivations (Sections 2.3.2 and 2.3.3, Appendices A and B)**: The following index and notation slips occur inside proofs. They do not affect any theorem statement, and the Lean proofs use the corrected forms.
   - Section 2.3.2: `KL ∩ C(g)` for `L ∩ C(g)` (`chap1.tex:255`); `a = a_g h a_g⁻¹` for `a = a_g g a_g⁻¹` (`chap1.tex:275`); minor subscript, parenthesis and sign slips in the expansion of the double braiding (`chap1.tex:205, 207, 230, 239, 245, 296`).
   - Section 2.3.3: the substitution `y = a_g⁻¹` should be `y = a_g` (`chap1.tex:307`); stray commas inside `a_g g` produce four-argument calls of `ω` (`chap1.tex:314, 315, 319`).
   - Appendix A (proofs of Theorem A.7 and Corollary A.8): `β` for `β̃`, with a missing parenthesis (`appendixA.tex:69`); `(g, m) × (h, m)` for `(g, x^m) × (h, x^n)` (`appendixA.tex:82`); a missing `i` in `e^{-2mπ/|G|}` (`appendixA.tex:95`).
   - Appendix B (proofs of Lemmas B.2, B.4 and B.5): missing arguments `(g, h)` on `θ_{ghk(gh)⁻¹}` (`appendixB.tex:65-66`); a duplicated line and the out-of-scope index `w_{g⁻¹kh}` for `w_{g⁻¹mg}` (`appendixB.tex:128-129`); `F(ℂ, ε) = (V_e, 1)` for `Eq(ℂ, ε) = (W_e, 1)` (`appendixB.tex:135`); unbraced `^**` (`appendixB.tex:177`); a misplaced or omitted `G` in `Z(Vec^{ω⁻¹}) G` (`appendixB.tex:2`, `chap2.tex:117`).
