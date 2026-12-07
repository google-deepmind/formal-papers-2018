# The principle of pointfree continuity (`arXiv:1802.04512v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tatsuji Kawai and Giovanni Sambin, *The principle of pointfree continuity* (`arXiv:1802.04512v4`, Logical Methods in Computer Science, Volume 15, Issue 1, March 5, 2019, `ContMF_lmcs_arXiv_20190219.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `PaperLib.Order.FormalTopology`.

## Source & Attribution

- **Title**: *The principle of pointfree continuity*
- **Author(s)**: Tatsuji Kawai, Giovanni Sambin
- **Copyright**: Copyright © 2018 Tatsuji Kawai, Giovanni Sambin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1802.04512 (`arXiv:1802.04512v4`, submitted 2018-02-13, revised 2019-03-04); DOI: https://doi.org/10.23638/LMCS-15(1:22)2019; Logical Methods in Computer Science, Volume 15, Issue 1 (received Feb. 14, 2018; published March 5, 2019) `lmcs:4280`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems across Sections 2, 3, and 4 of the paper are formalized faithfully inside `namespace Papers.arxiv_1802_04512` under standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`). In particular, every declaration in `ConcreteSpaces`, `PositiveTopologies`, `PointfreeContinuity`, `ImageFactorisation`, `BaireContinuityVariants`, and `Spreads`, and all declarations in `FormalBaire` except `choiceSequenceEquivFun`, `choiceSequenceEquivFun_symm_apply`, and `monotoneBarInduction_classical`, are proved without `Classical.choice`. Modules importing Mathlib's `ℚ` (`FormalReal`) depend on `[propext, Classical.choice, Quot.sound]` through Mathlib's rational field/order instances (plus `Exists.choose_spec` / `Set.Finite.exists_finset_coe`), while following the constructive proof structure of Cederquist–Negri compactness (`formalUnitInterval_compact`) and Section 4 (`spatiality_formalReal_equivalences`, reserving `by_contra` exclusively for `isCompactFormalUnitInterval_classical`). Unnumbered historical exposition in Section 1 and the parenthetical remark on weakly sober spaces citing Sambin's forthcoming monograph are prose background rather than numbered claims of the paper.

## Module Map

| Module | Sections / Topics | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1802_04512/ConcreteSpaces.lean` | Sec. 2.1: concrete spaces and `CSpa` | `ConcreteSpace`, `CSpa`, `IsConvergentRelPair`, `CSpa.instCategory`, `ConcreteSpace.toPositiveTopology` |
| `Papers/arxiv_1802_04512/PositiveTopologies.lean` | Sec. 2.2: `PTop` and `Fs : CSpa ⥤ PTop` | `HasMaxPositivity`, `IsFormalMap`, `PTop.instCategory`, `IsRepresentable`, `fsFunctor`, `fsFullyFaithful` |
| `Papers/arxiv_1802_04512/PointfreeContinuity.lean` | Sec. 2.3–2.4: ideal points and `PoPC` | `IdealPoint`, `idealPointSpace`, `IsContinuousMap`, `continuity_theorem`, `equiContOp_iff`, `IsBiSpatial`, `PointfreeContinuity`, `emptyPosUnitTopology` |
| `Papers/arxiv_1802_04512/ImageFactorisation.lean` | Sec. 2.4 & 3.2: surjections, `Im[s]`, `𝒟 S` | `surjectionPositiveTopology`, `formalMapImage`, `formalMapImage_factorisation`, `PointfreeContinuity.of_formalMapImage`, `IsSpatial.pointfreeContinuity`, `discretePositiveTopology`, `formalNat` |
| `Papers/arxiv_1802_04512/FormalBaire.lean` | Sec. 3.1–3.2: formal Baire space and `BI_M` | `formalBaire`, `baireCov_iff_baireStepCov_baireDown`, `ChoiceSequence`, `choiceSequenceEquivRel`, `isSingleValuedRel_tfae_of_isBaireMonotoneRel`, `MonotoneBarInduction`, `monotoneBarInduction_equivalences` |
| `Papers/arxiv_1802_04512/BaireContinuityVariants.lean` | Sec. 3.3: `D`, `Σ⁰₁`, and `Π⁰₁` variants | `DecidableBarInduction`, `decidableBarInduction_equivalences`, `Sigma01BarInduction`, `sigma01BarInduction_iff_decidableBarInduction`, `Pi01BarInduction`, `pi01BarInduction_iff_induced_by_formalMap` |
| `Papers/arxiv_1802_04512/Spreads.lean` | Sec. 3.4: spreads, retracts, and `2*` | `IsSpread`, `spreadPositiveTopology`, `idealPointSpreadEquiv`, `SpreadRetractRel`, `spreadCategoryRetract`, `PointfreeContinuity.of_isSpread`, `formalCantor`, `MonotoneFanPrinciple` |
| `Papers/arxiv_1802_04512/FormalReal.lean` | Sec. 4: formal reals and `ℐ[0,1]` | `RatInterval`, `formalReal`, `formalUnitInterval`, `formalUnitInterval_compact`, `idealPointCov_formalReal_finset_iff`, `PoPCFormalUnitInterval`, `spatiality_formalReal_equivalences`, `isCompactFormalUnitInterval_classical` |
