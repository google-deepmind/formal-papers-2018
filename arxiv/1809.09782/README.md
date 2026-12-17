# Formalization of `arXiv:1809.09782v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Scott Morrison, David Penneys, and Julia Plavnik, *"Completion for braided enriched monoidal categories"* (`arXiv:1809.09782v1`), proved under standard Lean axioms.

## Source & Attribution

- **Source paper:** Scott Morrison, David Penneys, and Julia Plavnik, *"Completion for braided enriched monoidal categories"*, `arXiv:1809.09782v1` (<https://arxiv.org/abs/1809.09782v1>).
- **Original license:** Copyright (c) 2018 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (see [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & formalization license:** Mathematical definitions, statements, and proofs were translated and formalized in Lean 4 (with the hypothesis repairs and conventions documented under Formalization Notes, and formal counterexamples in `Counterexamples.lean`). No endorsement by the original authors is implied. This Lean 4 formalization is licensed under Apache-2.0.

## Main Results

Numbers follow the paper, which numbers definitions, lemmas, propositions, theorems, corollaries, examples and remarks with a single counter per section.

| Source Result (`arXiv:1809.09782v1`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| Def. 2.2–2.3, Rem. 2.4 (oplax right `V`-modules, lax module functors, equivalences) | `OplaxRightModule`, `LaxModuleFunctor`, `OplaxModuleEquivalence` | `OplaxModule.lean` |
| Def. 2.9–2.16, Lem. 2.14, Rem. 2.19, Lem. 2.21, Ex. 2.22, Def. 2.23 (`V`-natural transformations, representables, `V`-adjunctions, tensored `V`-categories) | `VNatTrans`, `VNatIso`, `VEquivalence`, `vRepFunctor`, `VAdjunction`, `promoteToVAdjunction`, `tensorLeftVAdj`, `IsTensored` | `EnrichedBasics.lean` |
| Def. 3.1, Lem. 3.2–3.4 (`C^V` as an oplax right `V`-module, and back) | `IsOplaxTensored`, `oplaxRightModuleOfAdj`, `enrichedOfOplaxRightModule`, `roundTripEnriched`, `roundTripOplaxModule` | `EnrichedBasics.lean`, `EnrichedOplaxEquiv.lean` |
| Lem. 4.1, **Thm. 1.4** | `laxModuleFunctorOfEnriched`, `oplaxVModCorrespondence`, `oplaxVModCorrespondence_mk` | `TensoredStrongEquiv.lean` |
| Def. 4.2, Lem. 4.3–4.4, **Thm. 4.5**, Cor. 4.6 | `IsTensoredVFunctor`, `mate_adjKappa`, `mate_adjTheta`, `vAdjunction_iff_isTensoredVFunctor_and_unit_vNatural`, `vAdjunction_iff_isTensoredVFunctor_of_tensored` | `TensoredStrongEquiv.lean` |
| Lem. 4.7, Prop. 4.8, Lem. 4.9, Prop. 4.10, Cor. 4.11, **Thm. 1.5** | `vhatOplaxRightModuleEquiv`, `leftVFunctorOfStrong`, `vAdjunctionOfStrong`, `strongVModCorrespondence`, `oplaxVModCorrespondence_toOplax` | `StrongModulesEquiv.lean` |
| Def. 5.1, Lem. 5.2, Prop. 5.3, Cor. 5.4, Def. 5.5, **Prop. 5.7**, Lem. 5.9 | `Completion`, `completionLeftVFunctor`, `completionLeftAdj`, `completion_isTensored`, `inclusionVFunctor`, `liftToCompletion`, `inclusionCompLiftIso`, `tauVNatTrans` | `CompletionVCat.lean` |
| Lem. 5.10, Prop. 5.11, **Thm. 5.12 = Thm. 1.6** | `enrichedLaxitor_vRepFunctor_naturality`, `completionCoyonedaIso`, `whenTensoredIsEquivalentToCompletion` | `CompletionRigidity.lean` |
| Lem. 5.14, Cor. 5.16, Cor. 5.17 | `vhat_vRepFunctor_isTensored_iff_hasLeftDual`, `vhat_all_vRepFunctor_isTensored_iff_leftRigid`, `completion_vRepFunctor_isTensored_of_leftRigid`, `completion_completion_vEquivalence_of_leftRigid`, `inclusion_isTensored_of_leftRigid`, `self_vEquivalence_completion_of_leftRigid` | `CompletionRigidity.lean` |
| Def. 6.1, Ex. 6.2, Def. 6.3–6.4 (`V`-monoidal categories, functors, natural transformations) | `VMonoidalCategory`, `vhatVMonoidal`, `VMonoidalFunctor`, `VMonoidalNatTrans`, `VMonoidalEquivalence` | `VMonoidal.lean`, `VMonoidalFunctors.lean` |
| Ex. 6.5, Def. 6.6, Ex. 6.7, Lem. 6.8 | `vTensorLeft`, `IsClosedVMonoidal`, `IsRightClosedVMonoidal`, `IsBiclosedVMonoidal`, `rigid_isBiclosedVMonoidal`, `closed_isOplaxTensored_iff` | `VMonoidalClosed.lean` |
| **Thm. 6.9** (rigid classification) | `rigidVMonoidalCorrespondence`, `rigidVMonoidalCorrespondence_mk` | `ClosedVMonoidalEquiv.lean` |
| Sec. 6.4, **Thm. 1.1** (sharp form, see Note 3) | `IsCentralClosedVMonoidal`, `DrinfeldCenter`, `centerLiftFunctor`, `CenterQuotient`, `centerQuotient_isCentralClosed`, `closedVMonoidalCorrespondence`, `closedVMonoidalCorrespondence_mk`, `isCentralClosedVMonoidal_iff_exists_centerQuotient`, `diamond_isCentralClosedVMonoidal` | `ClosedVMonoidalAdj.lean`, `ClosedVMonoidalForward.lean`, `ClosedVMonoidalReverseBase.lean`, `ClosedVMonoidalReverse.lean`, `ClosedVMonoidalReverseMap.lean`, `ClosedVMonoidalMaps.lean`, `ClosedVMonoidalRoundTrip.lean`, `DrinfeldCenterEquiv.lean`, `ClosedVMonoidalEquiv.lean`, `ClosedVMonoidalSharpness.lean`, `CentralClosedExample.lean` |
| Def. 7.1, Lem. 7.2, Cor. 7.3, **Thm. 1.2** (sharp and rigid forms) | `centerLiftFunctorBraidedOfLeftVAdj`, `isTensored_of_repUnit_leftVAdj`, `biclosed_isTensored_iff_repUnit_leftVAdj`, `tensoredClosedVMonoidalCorrespondence`, `closedVMonoidalCorrespondence_toOplax`, `tensoredRigidVMonoidalCorrespondence` | `TensoredVMonoidalBase.lean`, `TensoredVMonoidal.lean` |
| Def. 8.1–8.2 (`C̄` as a `V`-monoidal category, `I : C → C̄`) | `instVMonoidalCategoryCompletion`, `inclusionVMonoidalFunctor` | `CompletionVMonoidalBase.lean`, `CompletionVMonoidalInst.lean` |
| **Thm. 8.3** | `liftToCompletionVMonoidal`, `inclusionCompLiftVMonoidalIso`, `universalPropertyForVMonoidal`, `universalPropertyForVMonoidal_of_isTensored` | `CompletionVMonoidalLift.lean`, `CompletionVMonoidalNat.lean`, `CompletionVMonoidalUniversal.lean` |
| Lem. 8.4, **Thm. 8.5 = Cor. 1.7**, Cor. 8.6, Cor. 8.7 | `tauVMonoidalNatTrans`, `vMonoidalComplete_tfae`, `completion_completion_vMonoidalEquiv_of_rigid`, `self_vMonoidalEquiv_completion_of_rigid` | `CompletionVMonoidal.lean` |
| Ex. 8.8, Def. 8.9, **Prop. 8.10** | `completionExactPairingOfExactPairing`, `completion_isClosedVMonoidal_of_leftRigid`, `completion_isRightClosedVMonoidal_of_rightRigid`, `completion_isBiclosedVMonoidal_of_rigid` | `CompletionVMonoidalClosed.lean` |
| Non-degenerate joint-hypothesis witnesses | `Z2Mon`, `z2Mon_nondegenerate`, `z2Mon_isBiclosedVMonoidal`, `z2Mon_isCentralClosed`, `z2Mon_isTensored` | `Main.lean` |
| Counterexamples and repairs for the source discrepancies | `rightUnitality_independent`, `OplaxRightModuleWithoutRightUnit.right_unitality_of_isIso`, `invSet_unit_not_vNatural`, `invSet_lemma44_fails`, `invSet_uadj_not_vAdjunction`, `mono3_isClosedVMonoidal`, `mono3_not_isRightClosedVMonoidal`, `mono3_no_drinfeldCenter_lift`, `mono3_not_isCentralClosedVMonoidal`, `mono3_universalProperty_fails` | `Counterexamples.lean`, `CompletionCounterexample.lean` |

All declarations live under `namespace Papers.arxiv_1809_09782`. Examples 5.13 and 8.8's explicit rigid formulas, the remarks, and the open questions of Remark 5.8 and Section 8.3 are not formalized.

## Formalization Notes

### Conventions

- **Composition order.** The paper composes left to right; Lean's `≫` is also diagrammatic, so formulas transcribe directly.
- **Weak `V`-monoidal categories.** Definition 6.1 is the *strict* notion (`a(bc) = (ab)c`, `1_C a = a = a 1_C`). `VMonoidalCategory` is the weak notion: associator and unitors are `V`-natural isomorphisms in `C^V` satisfying the pentagon and triangle identities. Strict `V`-monoidal categories are instances with identity coherence data, and the weak notion is what is needed for the reverse construction `T // F^Z` when `T` is not strict. Likewise `VMonoidalFunctor` (Definition 6.3) has a unit isomorphism `F(1_C) ≅ 1_D` rather than an equality.
- **Bijective correspondences.** Theorems 1.1, 1.2, 1.4, 1.5 and 6.9 are stated as `Equiv`s between quotients of bundled data: on the categorical side by `V`-equivalence (`VEquivalence`, `VMonoidalEquivalence`) or equivalence of module categories (`OplaxModuleEquivalence`); on the functor side by a monoidal equivalence `E : T₁ ≌ T₂` together with an oplax monoidal (resp. monoidal) natural isomorphism `F₁^Z ⋙ Z(E) ≅ F₂^Z`. The `_mk` and `_symm_mk` lemmas record that the bijections are induced by the paper's constructions (`C ↦ (C^V, F^Z)` and `(T, F^Z) ↦ T // F^Z`, and `C ↦ C^V`, `M ↦ C_M`), and `oplaxVModCorrespondence_toOplax` and `biclosedVMonoidalCorrespondence_toOplax` record that Theorems 1.5 and 1.2 are the restrictions of Theorems 1.4 and 1.1. The functor-side category `T` is required to have morphisms in the same universe as `V`.
- **Strong unitality of `F^Z`.** The paper requires `F^Z(1_V) = 1_T` and `ν_{u,v}` invertible when `u` or `v` is `1_V`. The bundled data require `IsIso (η F^Z)`; invertibility of `δ` at the unit then follows from the oplax unitality axioms.
- **Duals.** The paper's duals (`ev_v : v v* → 1_V`, `coev_v : 1_V → v* v`, called *right* duals in Lemma 5.14) are Mathlib's *left* duals (`HasLeftDual`, `ExactPairing (ᘁv) v`), so "every object has a right dual" becomes `LeftRigidCategory V`. Corollaries 5.16 and 5.17 and the left-closed half of Proposition 8.10 are proved under `LeftRigidCategory V`, which is weaker than the paper's rigidity hypothesis.
- **Drinfeld center.** `DrinfeldCenter T` wraps Mathlib's `Center T` with the reverse braiding, so that its braiding is the paper's half-braiding `e_{a,X} : aX → Xa`.
- **Theorem 1.6 (3).** "`I` witnesses a `V`-equivalence" is formalized in the form of Theorem 5.12 (4), with the inverse fixed to `id̄^C : C̄ → C`.

### Source discrepancies

1. **Definition 2.2 omits the right unitality triangle.**
   Definition 2.2 draws the left unitality triangle `α_{m,1,v} ∘ (ρ_m ◁ id_v) = id` but not its mirror `α_{m,u,1} ∘ ρ_{m◁u} = id_m ◁ ρ_u`. Lemma 3.4 builds a `V`-category from an oplax module "only assuming `M` is oplax and not strongly unital" and checks one identity law, saying "the other equation is similar"; that other equation needs the right triangle. `rightUnitality_independent` shows the right triangle does not follow from the remaining axioms of Definition 2.2, even when every `ρ_m` is invertible (Definition 2.2's notion of strongly unital): `Z2Mon` acts trivially on the one-object category with endomorphism monoid `(Bool, &&, true)`, with `α_{*,u,v} = !u.val`.
   The gap does not affect Theorem 1.4: the introduction's stronger notion of strongly unital also asks `α_{m,u,1}` and `α_{m,1,v}` to be invertible, and under that notion the right triangle follows from the others (`OplaxRightModuleWithoutRightUnit.right_unitality_of_isIso`). `OplaxRightModule` includes both triangles, and `IsStronglyUnital` only asks for invertible `ρ`; the invertibility of `α` at the unit is then derived (Lemma 3.3).

2. **Lemma 4.4 and Theorem 4.5 need the unit `η^V` to be `V`-natural.**
   The proof of Lemma 4.4 uses `(η^V_a ◁ id_v) ∘ μ^R ∘ R^V(μ^L) = η^V_{a◁v}`, which is `V`-naturality of `η^V` applied to a `v`-graded morphism; ordinary naturality only covers morphisms out of `1_V`. In `Counterexamples.lean`, with `V = InvSet` (sets with an involution), `C = D = V̂`, `L = R = id` (tensored, `invSet_id_isTensored`) and the ordinary adjunction `invSetSigmaAdj : id ⊣ id` with unit and counit the involution `σ`:
   - `η^V = σ` is not `V`-natural (`invSet_unit_not_vNatural`);
   - the formula of Lemma 4.4 fails at `(a, d) = (invPUnit, invBoolSwap)` (`invSet_lemma44_fails`);
   - `invSetSigmaAdj` is not the underlying adjunction of any `V`-adjunction `id ⊣_V id` (`invSet_uadj_not_vAdjunction`).

   This refutes Theorem 4.5 read as "the given adjunction `L^V ⊣ R^V` lifts to a `V`-adjunction with the same unit", which is how Remark 2.24 and the proof (via Lemma 2.21) use it. It does not refute the weaker reading "`L` tensored implies `L` has some right `V`-adjoint": here `id ⊣_V id` with identity unit exists. The repaired statements add the hypothesis that `η^V` is `V`-natural: `mate_adjTheta` (Lemma 4.4) and `vAdjunction_iff_isTensoredVFunctor_and_unit_vNatural` (Theorem 4.5, an equivalence, so the added hypothesis is necessary). Downstream uses in Sections 4.3 to 8 construct `V`-natural units explicitly (for example `underlyingAdjOfStrongUnitVNatTrans`).

3. **Theorem 1.1 needs more than one-sided closure.**
   Definition 6.6 calls `C` closed when every `a ⊗ -` has a right `V`-adjoint. The construction of `F^Z : V → Z(C^V)` in Section 6.4 needs the canonical half-braiding `e_{a,F(v)} : aF(v) → F(v)a` to be invertible, and one-sided closure does not guarantee this. With `V = BoolPoset` (the poset `false < true` under `&&`) and `C = Mono3` (the monotone maps `Bool → Bool`, ordered `c₀ < id < c₁`, with `f ⊗ g = g ∘ f`):
   - `Mono3` is closed (`mono3_isClosedVMonoidal`) and tensored (`mono3_isTensored`, so `R_{1_C}` has a left adjoint `L₁`), but not right closed (`mono3_not_isRightClosedVMonoidal`);
   - `c₁ ⊗ c₀ = c₀` is not isomorphic to `c₀ ⊗ c₁ = c₁` (`mono3_halfBraiding_not_iso`);
   - no functor `V ⥤ DrinfeldCenter (Mono3^V)` lifts `L₁` along the forgetful functor, even up to isomorphism (`mono3_no_drinfeldCenter_lift`).

   So `Mono3` satisfies the left-hand side of Theorem 1.1 as stated but corresponds to no pair `(T, F^Z)`.

   The formalization proves Theorem 1.1 in sharp form (`closedVMonoidalCorrespondence`). On the left, `C` is closed and *centrally closed*: for every left adjoint `F ⊣ R_{1_C}` the canonical morphisms `e_{a,F(v)}` (the mates of `η_v` followed by `- ⊗ a`) are invertible (`IsCentralClosedVMonoidal`). On the right, `T` is closed (`MonoidalClosed T`), exactly as in the paper. The condition is independent of the chosen left adjoint (`halfBraidingMate_isIso_transport`), holds for biclosed and in particular rigid `C` (`IsBiclosedVMonoidal.isCentralClosed`, `rigid_isCentralClosedVMonoidal`), holds for every `T // F^Z` (`centerQuotient_isCentralClosed`, so the correspondence needs no extra hypothesis on the right), and fails for `Mono3` (`mono3_not_isCentralClosedVMonoidal`). Theorem 6.9 (the rigid case) is formalized verbatim.

   The hypothesis is best possible for the paper's right-hand side: closedness and central closedness are invariant under `V`-monoidal equivalence, so for `C` with a left adjoint to `R_{1_C}`, `C` is centrally closed if and only if it is `V`-monoidally equivalent to some `T // F^Z` with `T` closed (`isCentralClosedVMonoidal_iff_exists_centerQuotient`); in particular `Mono3` is equivalent to no `T // F^Z` (`mono3_closed_not_centerQuotient`). It is strictly weaker than biclosedness: the four-element poset `Diamond` (`⊥ < u, z < ⊤` with unit `u`, `⊥` absorbing, and `x ⊗ y = x` for `x, y ∈ {z, ⊤}`) is closed, tensored and centrally closed but not right closed (`diamond_isCentralClosedVMonoidal`, `diamond_not_isRightClosedVMonoidal`). A computer search shows no such example over `BoolPoset` has fewer than four objects.

   Theorem 1.2, Lemma 7.2 (4), Corollary 7.3, Theorems 8.3 and 8.5 and Corollary 8.7 are formalized for centrally closed `C` (resp. `D`). Theorem 8.3 is false for merely closed `D`: with `C = D = Mono3` and `F = id`, tensoredness of the lift `F̄` forces `F̄(c₁ ◀ false) ≅ c₀` while `F̄(c₁ ◀ false) ⊗ F̄(c₁ ◀ true) ≅ c₁`, so no tensored strong `V`-monoidal `F̄ : C̄ → Mono3` with `id ≅ I ∘ F̄` exists (`mono3_universalProperty_fails`). Corollary 8.6 is formalized for biclosed `C`, since Proposition 8.10 (closedness of `C̄`) is only available in that form; whether central closedness passes to `C̄` is not settled here.

### Minor observations

- The introduction writes `ρ_m ∈ M(m → m ◁ 1_V)`, while Definition 2.2 has `ρ_m ∈ M(m ◁ 1_V → m)`; the formalization follows Definition 2.2.
- In Theorem 1.5, "right `V`-adjoint" for the action functors `m ◁ -` of a strong right `V`-module means an ordinary right adjoint, as in Corollary 4.11.
- In Corollary 4.6, "`L^V ⊣_V R^V`" should read "`L^V ⊣ R^V`".
- In the proof of Lemma 5.14, `μ_{v, 1_V}` should be `μ_{1_V, v}`.
- In Theorem 8.3, the hypothesis that `F` is tensored is not needed to construct the `V`-monoidal lift `F̄` and the isomorphism `F ≅ I ∘ F̄`; both `universalPropertyForVMonoidal` and its tensored specialization `universalPropertyForVMonoidal_of_isTensored` are provided.

### Non-degenerate witnesses

`Main.lean` instantiates the hypotheses of the headline theorems on `Z2Mon`, a 2-object rigid symmetric monoidal closed category with `⟨false⟩ ≠ ⟨true⟩`, self-enriched as a biclosed (hence centrally closed) tensored `Z2Mon`-monoidal category. Since `Z2Mon` is rigid, all the conditions in Theorems 1.6 and 8.5 hold for it; `Counterexamples.lean` supplies non-rigid instances of the hypotheses of Theorem 4.5 (over `InvSet`) and of the one-sided form of Theorem 1.1 (over `BoolPoset`).
