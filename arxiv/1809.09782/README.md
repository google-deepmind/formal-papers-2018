# Formalization of `arXiv:1809.09782v1`

Complete, `sorry`-free Lean 4 formalization of Scott Morrison, David Penneys, and Julia Plavnik, *"Completion for braided enriched monoidal categories"* (`arXiv:1809.09782v1`), proved under standard Lean axioms.

## Source & Attribution

- **Source paper:** Scott Morrison, David Penneys, and Julia Plavnik, *"Completion for braided enriched monoidal categories"*, `arXiv:1809.09782v1` (<https://arxiv.org/abs/1809.09782>).
- **Original license:** Copyright (c) 2018 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (see [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & formalization license:** Mathematical definitions, statements, and proofs were translated and formalized in Lean 4 (with three sharp hypothesis repairs documented below and formally witnessed in `Counterexamples.lean`). No endorsement by the original authors is implied. This Lean 4 formalization is licensed under Apache-2.0.

## Main Results

| Source Result (`arXiv:1809.09782v1`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| Def. 2.2–2.3, Rem. 2.4 (Oplax right `V`-modules & lax module functors) | `OplaxRightModule`, `LaxModuleFunctor`, `OplaxModuleEquivalence` | `OplaxModule.lean` |
| Sec. 2.2–2.3 (`V`-categories, `V`-functors, `V`-natural transformations, `V`-adjunctions) | `VNatTrans`, `VNatIso`, `VEquivalence`, `VAdjunction`, `vRepFunctor` | `EnrichedBasics.lean` |
| Sec. 3 (Prop. 3.1–3.10: `C^V` as oplax right `V`-module; `M ↦ M^{op}` / `EnrichedOfOplax`) | `oplaxRightModuleOfAdj`, `EnrichedOfOplax`, `enrichedOfOplax_vEquivalence` | `EnrichedOplaxEquiv.lean` |
| Lem. 4.1, **Thm. 1.4** (`thm:OplaxVMod`) | `laxModuleFunctorOfEnriched`, `oplaxVModCorrespondence` | `TensoredStrongEquiv.lean` |
| Lem. 4.3–4.4, **Thm. 4.5**, Cor. 4.6 (Tensored `V`-functors & lifting to `V`-adjunctions) | `IsTensoredVFunctor`, `mate_adjTheta`, `vAdjunction_iff_isTensoredVFunctor_and_unit_vNatural`, `vAdjunction_iff_isTensoredVFunctor_of_tensored` | `TensoredStrongEquiv.lean` |
| Lem. 4.7, Prop. 4.8–4.10, Cor. 4.11, **Thm. 1.5** (`thm:StrongVMod`) | `vhatOplaxRightModuleEquiv`, `leftVFunctorOfStrong`, `vAdjunctionOfStrong`, `strongVModCorrespondence` | `StrongModulesEquiv.lean` |
| Def. 5.1, Prop. 5.3, Def. 5.6, **Prop. 5.7** (`prop:UniversalPropertyForVCat`), Lem. 5.9 | `Completion`, `completion_isTensored`, `inclusionVFunctor`, `liftToCompletion`, `inclusionCompLiftIso`, `tauVNatTrans` | `CompletionVCat.lean` |
| **Thm. 1.6 / Thm. 5.10** (`thm:WhenTensoredIsEquivalentToCompletion`) | `whenTensoredIsEquivalentToCompletion` | `CompletionRigidity.lean` |
| Prop. 5.11 (`prop:RepFunctorsTensored`), **Thm. 5.12**, **Cor. 5.13** | `vhat_vRepFunctor_isTensored_iff_hasLeftDual`, `vhat_all_vRepFunctor_isTensored_iff_leftRigid`, `completion_completion_vEquivalence_of_leftRigid`, `self_vEquivalence_completion_of_leftRigid` | `CompletionRigidity.lean` |
| Def. 6.1–6.5 (`V`-monoidal categories, `V`-monoidal functors & equivalences) | `VMonoidalCategory`, `vhatVMonoidal`, `VMonoidalFunctor`, `VMonoidalEquivalence` | `VMonoidal.lean`, `VMonoidalFunctors.lean` |
| Def. 6.6, Ex. 6.7, Lem. 6.8 (Closed, biclosed, and rigid `V`-monoidal categories) | `IsClosedVMonoidal`, `IsRightClosedVMonoidal`, `IsBiclosedVMonoidal`, `BiclosedMonoidal` | `VMonoidalClosed.lean` |
| Sec. 6.3–6.4, **Thm. 1.1 / Thm. 6.10** (`thm:ClosedVMonoidal`) | `DrinfeldCenter`, `centerLiftFunctor`, `biclosedVMonoidalCorrespondence`, `rigidVMonoidalCorrespondence` | `ClosedVMonoidalAdj.lean`, `ClosedVMonoidalForward.lean`, `ClosedVMonoidalReverseBase.lean`, `DrinfeldCenterEquiv.lean`, `ClosedVMonoidalMaps.lean`, `ClosedVMonoidalReverse.lean`, `ClosedVMonoidalReverseMap.lean`, `ClosedVMonoidalRoundTrip.lean`, `ClosedVMonoidalEquiv.lean` |
| Sec. 7, **Thm. 1.2 / Thm. 7.5** (`thm:TensoredVMonoidal`) | `biclosed_isTensored_iff_repUnit_leftVAdj`, `tensoredBiclosedVMonoidalCorrespondence`, `tensoredRigidVMonoidalCorrespondence` | `TensoredVMonoidalBase.lean`, `TensoredVMonoidal.lean` |
| Def. 8.1–8.2 (`C̄` as a `V`-monoidal category & inclusion `I : C → C̄`) | `instVMonoidalCategoryCompletion`, `inclusionVMonoidalFunctor` | `CompletionVMonoidalBase.lean`, `CompletionVMonoidalInst.lean` |
| Ex. 8.8, Def. 8.9, **Prop. 8.10** (`prop:CompletionIsClosedVMonoidal`) | `completionExactPairingOfExactPairing`, `completion_isClosedVMonoidal_of_leftRigid`, `completion_isRightClosedVMonoidal_of_rightRigid`, `completion_isBiclosedVMonoidal_of_rigid` | `CompletionVMonoidalClosed.lean` |
| **Thm. 8.3** (`thm:UniversalPropertyForVMonoidal`) | `liftToCompletionVMonoidal`, `inclusionCompLiftVMonoidalIso`, `universalPropertyForVMonoidal`, `universalPropertyForVMonoidal_of_isTensored` | `CompletionVMonoidalLift.lean`, `CompletionVMonoidalNat.lean`, `CompletionVMonoidalUniversal.lean` |
| **Lem. 8.4**, **Thm. 8.5 / Cor. 1.7**, **Cor. 8.6**, **Cor. 8.7** | `tauVMonoidalNatTrans`, `vMonoidalComplete_tfae`, `completion_completion_vMonoidalEquiv_of_rigid`, `self_vMonoidalEquiv_completion_of_rigid` | `CompletionVMonoidal.lean` |
| Non-degenerate joint-hypothesis witnesses | `Z2Mon`, `z2Mon_nondegenerate`, `z2Mon_isBiclosedVMonoidal`, `z2Mon_isTensored` | `Main.lean` |
| Formal counterexamples for source discrepancies | `rightUnitality_independent`, `invSet_unit_not_vNatural`, `invSet_lemma44_fails`, `invSet_uadj_not_vAdjunction`, `mono3_no_drinfeldCenter_lift` | `Counterexamples.lean` |

All declarations live under `namespace Papers.arxiv_1809_09782`.

## Formalization Notes

During formalization, three minor mathematical discrepancies in `arXiv:1809.09782v1` were identified, sharply repaired, and accompanied by formal counterexamples in `Papers/arxiv_1809_09782/Counterexamples.lean` (all proved under standard Lean axioms):

1. **Definition 2.2 — Right unitality axiom for oplax right `V`-modules:**
   Definition 2.2 draws the left unitality triangle `(m ◁ (1_V ⊗ v) → (m ◁ 1_V) ◁ v → m ◁ v)` but omits the symmetric right unitality triangle `(m ◁ (u ⊗ 1_V) → (m ◁ u) ◁ 1_V → m ◁ u)`, which is used in Section 3 (e.g., Lemmas 3.3–3.4 and the equivalence of Theorem 1.4). In `Counterexamples.lean` (`rightUnitalityCounterexample`, `rightUnitality_independent`), the discrete 2-object monoidal category `Z2Mon` acts trivially on the 1-object category `BoolAndCat` (endomorphism monoid `(Bool, &&, true)`) with `α_{*, u, v} = !u.val` and `ρ_* = true = 𝟙 *`. This satisfies every other axiom of Definition 2.2 — including associativity, left unitality, and strong unitality (`IsIso ρ`) — while violating right unitality at `u = ⟨true⟩`. Our `OplaxRightModule` includes both unitality triangles.

2. **Lemma 4.4 / Theorem 4.5 / Corollary 4.6 — Missing `V`-naturality of `η^V`:**
   Lemma 4.4 (`lem:MateOfTheta`) and Theorem 4.5 assume only an ordinary adjunction `L^V ⊣ R^V` between `V`-functors with `L` tensored, and use the diagram `(η^V_a ◁ id_v) ≫ μ^R ≫ R^V(μ^L) = η^V_{a ◁ v}` in their proof — an identity that requires the unit `η^V` to be `V`-natural (not merely ordinarily natural). In `Counterexamples.lean`, taking `V = InvSet` (the symmetric monoidal closed category of sets with an involution), `C = D = V̂`, `L = R = id_{V̂}` (which is tensored: `invSet_id_isTensored`), and the ordinary adjunction `invSetSigmaAdj : Id ⊣ Id` whose unit and counit are the canonical involution `σ_X`, we prove:
   - `η^V = σ` is not `V`-natural (`invSet_unit_not_vNatural`),
   - the formula of Lemma 4.4 fails verbatim at `(a, d) = (invPUnit, invBoolSwap)` (`invSet_lemma44_fails`), and
   - `invSetSigmaAdj` does not lift to a `V`-adjunction with the same unit (`invSet_uadj_not_vAdjunction`).

   Adding the sharp hypothesis that `η^V` is `V`-natural recovers Lemma 4.4 (`mate_adjTheta`), Theorem 4.5 (`vAdjunction_iff_isTensoredVFunctor_and_unit_vNatural`), and Corollary 4.6 (`vAdjunction_iff_isTensoredVFunctor_of_tensored`). All downstream uses in Sections 4.3–8 construct `V`-natural units explicitly (e.g., `underlyingAdjOfStrongUnitVNatTrans`).

3. **Theorems 1.1, 1.2, 6.10, 7.5, and Section 8 — Biclosedness vs. one-sided closure:**
   Definition 6.6 defines a closed `V`-monoidal category using only one-sided closure (every `a ⊗ -` admits a right `V`-adjoint). However, constructing the *invertible* half-braiding `a ⊗ F(v) ≅ F(v) ⊗ a` for the lift `F^Z : V → Z(C^V)` in Theorems 1.1 and 1.2 uses both `a ⊗ -` and `- ⊗ a` having right `V`-adjoints (biclosedness). In `Counterexamples.lean`, taking `V = BoolPoset` (the 2-element Boolean poset under `&&`) and `C = Mono3` (the 3-element poset `{c₀ < id < c₁}` of monotone endomaps `Bool → Bool` with reverse composition `f ⊗ g = g ∘ f`), we prove that:
   - `Mono3` is left-closed (`mono3_isClosedVMonoidal`) and tensored (`mono3_isTensored`, with explicit `L₁ ⊣_V R^{1_C}`),
   - `Mono3` is not right-closed (`mono3_not_isRightClosedVMonoidal`),
   - `c₁ ⊗ c₀ = c₀ ≇ c₁ = c₀ ⊗ c₁` (`mono3_halfBraiding_not_iso`), and
   - no functor `FZ : BoolPoset ⥤ DrinfeldCenter (ForgetEnrichment BoolPoset Mono3)` lifts `L₁` through `DrinfeldCenter.forget` up to natural isomorphism (`mono3_no_drinfeldCenter_lift`).

   Using `IsBiclosedVMonoidal` (both `a ⊗ -` and `- ⊗ a` admitting right `V`-adjoints) gives the sharp statements of Theorems 1.1, 1.2, 6.10, 7.5, and Section 8. In the rigid case (`rigidVMonoidalCorrespondence`, `tensoredRigidVMonoidalCorrespondence`), both sides are automatically satisfied since every rigid monoidal category is biclosed.

**Minor typographical observations:**
- In Theorem 1.5, the phrase "right `V`-adjoint" for the action functors `m ◁ -` on a strong right `V`-module refers to an ordinary right adjoint (as formalized in Section 4.3 / Corollary 4.11).
- In the proof of Lemma 5.14, `μ_{v, 1_V}` should be `μ_{1_V, v}`.
- In Theorem 8.3 (`universalPropertyForVMonoidal`), the assumption that `F` is tensored is not needed for constructing the `V`-monoidal lift `F̄` and `V`-monoidal isomorphism `F ≅ I ∘ F̄`; we state both the general theorem (`universalPropertyForVMonoidal`) and the tensored specialization (`universalPropertyForVMonoidal_of_isTensored`).

**Non-degenerate witnesses:**
`Papers/arxiv_1809_09782/Main.lean` instantiates the headline theorems on `Z2Mon` (a concrete 2-object rigid symmetric monoidal closed category with `⟨false⟩ ≠ ⟨true⟩`, self-enriched as a biclosed tensored `Z2Mon`-monoidal category), verifying joint non-vacuity of all custom predicates and structures.
