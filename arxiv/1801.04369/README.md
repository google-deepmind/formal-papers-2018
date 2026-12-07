# Is Profile Likelihood a True Likelihood? An Argument in Favor (`arXiv:1801.04369v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical content of Oliver J. Maclaren, *"Is profile likelihood a
true likelihood? An argument in favor"* (`arXiv:1801.04369v4`), developed in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

No statement discrepancies were identified in this formalization.

## Source & Attribution

- **Title**: *Is profile likelihood a true likelihood? An argument in favor*
- **Author**: Oliver J. Maclaren (Department of Engineering Science, The University of Auckland,
  Auckland 1142, New Zealand)
- **Copyright**: Copyright © 2018 Oliver J. Maclaren, retained under the Creative Commons
  Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/1801.04369 (`arXiv:1801.04369v4`, submitted 2018-01-12,
  `math.ST`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical
  URL https://creativecommons.org/licenses/by/4.0/, full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties or
  representations of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of
  Liability) of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1801_04369/*.lean`) and
  companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:1801.04369v4` by translating and proving its mathematical definitions, equations,
  structural claims, and worked examples in Lean 4. No endorsement by, or affiliation with, the
  original author or copyright holder is implied.

## Mathematical Scope

`arXiv:1801.04369v4` combines formal mathematical definitions, numbered equations, structural claims,
and an explicit discrete counterexample with methodological and philosophical discussion on
statistical inference.

- **Formalized under standard Lean axioms**: Every compiled mathematical definition, numbered
  equation (`(2.1)`, `(2.2)`, `(3.1)`, `(3.2)`, `(4.1)`, `(4.2)`, `(6.1)`, `(6.2)`, `(7.1)`),
  structural property, and worked example across Sections 2, 3, 4, 5, 6, 7.4, and 7.5:
  1. Elementary and completely maxitive possibility measures vs. finitely additive and
     measure-theoretic probabilities, including why disjointness is strictly necessary for
     additivity (`(2.2)`) whereas union maxitivity (`(2.1)`) holds unconditionally.
  2. Measure-theoretic pushforwards `Measure.map T`, indicator/test-function and discrete
     Kronecker-delta pushforward representations (`(3.1)`), and product-measure marginal densities
     under coordinate projections (`(3.2)`).
  3. Profile likelihood (`T ⋆_p L`) and coordinate-projection marginal possibility as supremum
     integration against point-mass indicators and fiber suprema (`(4.1)`–`(4.2)`), proving closure
     of normalized possibility distributions and induced possibility measures under arbitrary
     reparameterizations, alongside a continuous bivariate Gaussian nuisance-parameter model.
  4. The three-suspect / two-hat-color mode-reversal example (`0.4, 0.3, 0.3` pushing forward to
     `0.4 < 0.6` probabilistically vs. `0.4 > 0.3` possibilistically) and its arbitrary-$n$
     amplification family concentrating probabilistic mass arbitrarily close to `1` on the
     non-modal hat color (Section 5).
  5. Qualitative likelihood preference strict weak orders (`(6.1)`), the log-likelihood ratio
     distance `D_L(θ₁, θ₂) = |log(L(θ₁)/L(θ₂))|` (`(6.2)`) with symmetry, positivity/indiscernibility
     on positive likelihoods, triangle inequality, Tarantola 1D quality-space segment additivity on
     monotone triples, scale invariance, logarithm-base scaling, minimum distance to a saturated
     model, and Tropical Bayes / Maslov negative-log-likelihood cost duality over `MinTropical` and
     `MaxTropical` semifields (Section 6).
  6. Preservation of flat prior likelihoods under arbitrary surjective transformations vs.
     non-preservation of discrete uniform prior probabilities whenever fibers have unequal
     cardinalities (Section 7.4).
  7. Extension of likelihood to the supremum set function `L_p(A) = sup_{x ∈ A} L(x)` (`(7.1)`),
     sublevel inequality-constraint reduction, and active equality-constraint attainment
     (Section 7.5).
- **Outside formal scope**: Qualitative philosophical, frequentist repeated-sampling, evidential,
  and causal-inference commentary in Sections 1, 7.1–7.3, 7.6, and 8 contains no additional
  mathematical theorems and is not modeled artificially.

## Section-to-Module Mapping

All paper-specific declarations below live in namespace `Papers.arxiv_1801_04369`, building on
shared possibility-theory infrastructure in `PaperLib.Probability.Possibility`
(`ProbabilityTheory`).

| Paper Section (`profile-likelihood-ojm-jstp.tex`) | Module(s) | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Eqs. `(2.1)`–`(2.2)`) | `PaperLib.Probability.Possibility.Basic`, `Papers.arxiv_1801_04369.ProfileLikelihood` | `IsPossibilityMeasure`, `PossibilityMeasure`, `not_exists_unrestricted_additive_setFun`, `isPossibilityMeasure_axioms`, `measureReal_empty_univ_union_disjoint`, `measureReal_self_union_ne_add_of_pos` |
| Section 3 (Eqs. `(3.1)`–`(3.2)`) | `Papers.arxiv_1801_04369.ProfileLikelihood` | `isProbabilityMeasure_map_euclidean`, `map_withDensity_apply_indicator`, `lintegral_map_withDensity`, `pmf_map_eq_tsum_diracIndicator`, `map_fst_prod_withDensity`, `integral_marginalProbDensityFst_eq_one` |
| Section 4 (Eqs. `(4.1)`–`(4.2)`) | `PaperLib.Probability.Possibility.Pushforward`, `Papers.arxiv_1801_04369.ProfileLikelihood` | `possPushforward`, `possPushforwardReal`, `profileLikelihoodReal_eq_sup_diracDeltaReal`, `marginalProfileLikelihoodReal_eq_sup_diracDeltaReal`, `isRealPossibilityDist_profileLikelihoodReal`, `marginalProfileLikelihoodReal_bivariateGaussianLikelihood` |
| Section 5 (Three-suspect & $N$-suspect examples) | `Papers.arxiv_1801_04369.SuspectExample` | `suspectPMF`, `suspectPossibilityDist`, `three_suspect_probabilistic_vs_possibilistic_contrast`, `manySuspect_probabilistic_vs_possibilistic_reversal`, `exists_manySuspect_arbitrary_probabilistic_concentration` |
| Section 6 (Eqs. `(6.1)`–`(6.2)` & Tropical Bayes) | `PaperLib.Probability.Possibility.CostDuality`, `PaperLib.Probability.Possibility.TropicalSemifield`, `Papers.arxiv_1801_04369.TropicalBayes` | `LikelihoodPrefers`, `isStrictWeakOrder_likelihoodPrefers`, `likelihoodDist`, `likelihoodDist_eq_zero_iff`, `likelihoodDist_add_iff_between`, `possBayesPosterior`, `tropicalBayesCostReal`, `negLogCost_possBayesPosterior`, `nnrealMulEquivMinTropical_possBayesPosterior` |
| Section 7.4 (Ignorance & flat priors) | `Papers.arxiv_1801_04369.SuspectExample` | `possPushforwardReal_flat_prior_of_surjective`, `uniformPMF_map_const_on_range_iff`, `not_const_uniformPMF_map_of_surjective_not_dvd`, `suspectHatColor_flat_prior_ignorance_contrast` |
| Section 7.5 (Eq. `(7.1)` & inequality constraints) | `Papers.arxiv_1801_04369.ProfileLikelihood` | `setProfileLikelihoodReal`, `setProfileLikelihoodReal_fiber_eq`, `setProfileLikelihoodReal_sublevel_eq`, `setProfileLikelihoodReal_sublevel_eq_profileLikelihoodReal_of_active` |
