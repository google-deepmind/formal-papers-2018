module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Aleks Kissinger, Fabio Zanasi,
   "Causal Inference by String Diagram Surgery", arXiv:1811.08338 (v1),
   https://arxiv.org/abs/1811.08338. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_08338.SmokingMediated

/-!
# Worked Mediated Smoking Example and Causal Regimes (`arXiv:1811.08338v1`, Section 7)

Formalization of the concrete numerical analysis in Section 7 (`lines 1171-1250`) of *Causal
Inference by String Diagram Surgery* (`arXiv:1811.08338v1`), under standard Lean axioms:

1. **Universal realizability and surgical operator**: every full-support tripartite state
   `ω : 𝟙_ FinStoch ⟶ S ⊗ T ⊗ C` arises as `smokingObsState bn` for an explicit Bayesian network
   `realizeSmokingBN ω hω` on `smokingMediatedDAG`, and for every network realizing `ω` its
   post-cut interventional state `smokingCutState bn` equals `smokingSurgicalState ω hω`.
2. **Primary Section 7 calculation (`smokingOmega1`)**: exact rational evaluation and `< 1/200`
   (`≤ 1/200` at tie entries) two-decimal rounding bounds for the observational channel `c`, comb
   factors `(f, g)`, interventional state `ω'`, and interventional channel `c'`.
3. **Alternative causal regimes (`lines 1246-1250`)**: full-support states exhibiting strong
   positive observational correlation between smoking and cancer while interventional surgery shows
   negligible (`smokingOmega2`), strictly zero (`smokingOmegaNull`), or strictly negative
   (`smokingOmega3`) causal effect.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v1`):
- Section 7, Eq. (14) (`lines 1171-1244`, `figures/omega_SC.tikz`, `figures/omega1_SC.tikz`):
  `marginalSC`, `obsCancerGivenSmoking`, `smokingSurgicalState`, `cutCancerGivenSmoking`,
  `realizeSmokingBN`, `smokingOmega1`, `smokingOmega1_obsC_exact`, `smokingOmega1_g_exact`,
  `smokingOmega1_f_exact`, `smokingOmega1_cut_exact`, `smokingOmega1_cutC_exact`.
- Section 7 (`lines 1246-1250`): `smokingOmega2_negligible_effect`,
  `smokingOmegaNull_zero_causal_effect`, `smokingOmega3_reverses_correlation`.

## Formalization notes

In `causal-strings.tex:1230`, the first entry of the rounded interventional distribution `ω'` is
printed as `0.38` (making the displayed 8-vector sum to `1.02`), whereas the exact value is
`463/1260 ≈ 0.3675`, which rounds to `0.37` (proved in `smokingOmega1Cut_first_entry_erratum`; all
remaining printed quantities in `lines 1221-1235` agree with exact values within `≤ 1/200`; see
`README.md`, `## Formalization Notes`).
-/

public section

universe w

namespace Papers.arxiv_1811_08338

open CategoryTheory MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

/-! ### 1. General `(S, C)` Marginalization, Surgical Operator, and Realizability -/

section GeneralMediatedOperator

private lemma finStoch_sum_tensor {X Y : FinStoch.{w}} {M : Type*} [AddCommMonoid M]
    (f : ↥(X ⊗ Y) → M) :
    (∑ p : ↥(X ⊗ Y), f p) = ∑ x : X, ∑ y : Y, f (x, y) :=
  Fintype.sum_prod_type f

private lemma comp_tensor_val {W X Y Z : FinStoch.{w}} (f : W ⟶ X ⊗ Y) (g : X ⊗ Y ⟶ Z)
    (z : Z) (w : W) :
    (f ≫ g).toMat.val z w = ∑ x : X, ∑ y : Y, g.toMat.val z (x, y) * f.toMat.val (x, y) w :=
  (FinStoch.comp_val f g z w).trans (Fintype.sum_prod_type _)

/-- Marginalize out the middle mediator wire `T` from a tripartite state
`ω : 𝟙_ FinStoch ⟶ S ⊗ T ⊗ C` (`figures/omega_SC.tikz`, `figures/omega1_SC.tikz`). -/
@[expose] noncomputable def marginalSC {S T C : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C) : 𝟙_ FinStoch.{w} ⟶ S ⊗ C :=
  ω ≫ (S ◁ ((ε[T] ⊗ₘ 𝟙 C) ≫ (λ_ C).hom))

/-- Entrywise formula for `marginalSC ω`. -/
@[simp] theorem marginalSC_val {S T C : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C) (s₀ : S) (c₀ : C) (u : ↥(𝟙_ FinStoch.{w})) :
    (marginalSC ω).toMat.val (s₀, c₀) u = ∑ t₀ : T, ω.toMat.val (s₀, (t₀, c₀)) u := by
  dsimp only [marginalSC]
  rw [comp_tensor_val]
  simp_rw [finStoch_sum_tensor]
  have hdisc : ∀ (s₁ : S) (t₁ : T) (c₁ : C),
      (S ◁ ((ε[T] ⊗ₘ 𝟙 C) ≫ (λ_ C).hom)).toMat.val (s₀, c₀) (s₁, (t₁, c₁)) =
        if s₁ = s₀ then (if c₁ = c₀ then 1 else 0) else 0 := fun s₁ t₁ c₁ ↦ by
    rw [FinStoch.whiskerLeft_toMat, MatNNReal.whiskerLeft_val, finStoch_discard_left_val,
      FinStoch.id_val]
    by_cases hs : s₀ = s₁ <;> by_cases hc : c₀ = c₁
    · subst hs hc; simp
    · subst hs; simp [hc, Ne.symm hc]
    · simp [hs, Ne.symm hs]
    · simp [hs, Ne.symm hs]
  simp_rw [hdisc]
  simp

/-- `marginalSC` preserves `FinStoch.FullSupport`. -/
theorem marginalSC_fullSupport {S T C : FinStoch.{w}}
    {ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C} (hω : FinStoch.FullSupport ω) :
    FinStoch.FullSupport (marginalSC ω) := by
  intro ⟨(s₀ : S), (c₀ : C)⟩ u
  rw [marginalSC_val]
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hω (s₀, (t₀, c₀)) u))
    (Finset.single_le_sum (f := fun t ↦ ω.toMat.val (s₀, (t, c₀)) u)
      (fun _ _ ↦ zero_le) (Finset.mem_univ t₀)))

/-- Naive conditional channel `S ⟶ C` obtained by disintegrating `marginalSC ω`
(`figures/omega_SC.tikz`). -/
@[expose] noncomputable def obsCancerGivenSmoking {S T C : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C) (hω : FinStoch.FullSupport ω) : S ⟶ C :=
  FinStoch.disintChannel (marginalSC ω) (marginalSC_fullSupport hω)

/-- Surgical interventional state `ω' : 𝟙_ FinStoch ⟶ S ⊗ T ⊗ C` obtained by comb-disintegrating
`ω` and applying `cutCombS` (Eq. (14)). -/
@[expose] noncomputable def smokingSurgicalState {S T C : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C) (hω : FinStoch.FullSupport ω) :
    𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C :=
  combComposeB (cutCombS (combDisintFstB ω hω))
    (isCombTwo_cutCombS (combDisintFstB_isCombTwo ω hω))
    (combDisintSndB ω hω)

/-- Entrywise formula for `smokingSurgicalState ω hω`. -/
@[simp] theorem smokingSurgicalState_val {S T C : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C) (hω : FinStoch.FullSupport ω)
    (s₀ : S) (t₀ : T) (c₀ : C) (u : ↥(𝟙_ FinStoch.{w})) :
    (smokingSurgicalState ω hω).toMat.val (s₀, (t₀, c₀)) u =
      (Fintype.card S : ℝ≥0)⁻¹ *
        ((∑ s' : S, (combDisintFstB ω hω).toMat.val (s', c₀) t₀) *
          (combDisintSndB ω hω).toMat.val t₀ s₀) := by
  rw [smokingSurgicalState, combComposeB_val, cutCombS_val, mul_assoc]

/-- `smokingSurgicalState ω hω` has full support whenever `ω` has full support. -/
theorem smokingSurgicalState_fullSupport {S T C : FinStoch.{w}}
    {ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C} (hω : FinStoch.FullSupport ω) :
    FinStoch.FullSupport (smokingSurgicalState ω hω) := by
  intro ⟨(s₀ : S), ⟨(t₀ : T), (c₀ : C)⟩⟩ u
  rw [smokingSurgicalState_val]
  have hcard : (Fintype.card S : ℝ≥0)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsum : (∑ s' : S, (combDisintFstB ω hω).toMat.val (s', c₀) t₀) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le
      (pos_iff_ne_zero.mpr (combDisintFstB_fullSupport ω hω (s₀, c₀) t₀))
      (Finset.single_le_sum (f := fun s' ↦ (combDisintFstB ω hω).toMat.val (s', c₀) t₀)
        (fun _ _ ↦ zero_le) (Finset.mem_univ s₀)))
  exact mul_ne_zero hcard (mul_ne_zero hsum (combDisintSndB_fullSupport ω hω t₀ s₀))

/-- Interventional conditional channel `c' : S ⟶ C` obtained by disintegrating
`marginalSC (smokingSurgicalState ω hω)` (`figures/omega1_SC.tikz`). -/
@[expose] noncomputable def cutCancerGivenSmoking {S T C : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C) (hω : FinStoch.FullSupport ω) : S ⟶ C :=
  FinStoch.disintChannel (marginalSC (smokingSurgicalState ω hω))
    (marginalSC_fullSupport (smokingSurgicalState_fullSupport hω))

/-- Canonical Bayesian network on `smokingMediatedDAG` realizing an arbitrary full-support
tripartite state `ω : 𝟙_ FinStoch ⟶ S ⊗ T ⊗ C`. -/
@[expose] noncomputable def realizeSmokingBN {S T C : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C) (hω : FinStoch.FullSupport ω) :
    FiniteBayesianNetwork smokingMediatedDAG :=
  smokingMediatedBN S S T C (FinStoch.marginalFst ω) (𝟙 S)
    (combDisintSndB ω hω) ((β_ T S).hom ≫ doubleDisintChanC ω hω)

private lemma combComposeB_congr_fst {A B C : FinStoch.{w}} {f₁ f₂ : B ⟶ A ⊗ C}
    {hf₁ : IsCombTwo f₁} {hf₂ : IsCombTwo f₂} (hf : f₁ = f₂) (g : A ⟶ B) :
    combComposeB f₁ hf₁ g = combComposeB f₂ hf₂ g := by
  subst hf; rfl

/-- `realizeSmokingBN ω hω` has observational `(S, T, C)` distribution equal to `ω`. -/
theorem smokingObsState_realizeSmokingBN {S T C : FinStoch.{w}}
    (ω : 𝟙_ FinStoch.{w} ⟶ S ⊗ T ⊗ C) (hω : FinStoch.FullSupport ω) :
    smokingObsState (realizeSmokingBN ω hω) = ω := by
  have hf : smokingCombF (FinStoch.marginalFst ω) (𝟙 S)
      ((β_ T S).hom ≫ doubleDisintChanC ω hω) = combDisintFstB ω hω := by
    refine FinStoch.hom_ext fun ⟨(s₀ : S), (c₀ : C)⟩ t₀ ↦ ?_
    rw [smokingCombF_val]
    have hbraid : ∀ h₀ : S,
        ((β_ T S).hom ≫ doubleDisintChanC ω hω).toMat.val c₀ (t₀, h₀) =
          (doubleDisintChanC ω hω).toMat.val c₀ (h₀, t₀) := fun h₀ ↦ by
      rw [finStoch_braiding_hom_eq_ofEquiv, FinStoch.comp_toMat, FinStoch.ofEquiv_toMat,
        MatNNReal.ofEquiv_comp_val]
      rfl
    simp_rw [FinStoch.id_val, hbraid, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [combDisintFstB_val, combDisintSndB_val, doubleDisintChanC_val,
      div_div_eq_mul_div, mul_comm]
    exact div_mul_eq_mul_div
      (ω.toMat.val (s₀, (t₀, c₀)) PUnit.unit)
      ((FinStoch.combMarginalAB ω).toMat.val (s₀, t₀) PUnit.unit)
      ((FinStoch.marginalFst ω).toMat.val s₀ PUnit.unit)
  refine (smokingObsState_eq_combComposeB (FinStoch.marginalFst ω) (𝟙 S)
    (combDisintSndB ω hω) ((β_ T S).hom ≫ doubleDisintChanC ω hω)).trans ?_
  exact (combComposeB_congr_fst hf (combDisintSndB ω hω)).trans (combComposeB_combDisint ω hω)

/-- Every Bayesian network `bn` on `smokingMediatedDAG` whose observational distribution equals `ω`
has interventional distribution `smokingCutState bn = smokingSurgicalState ω hω`. -/
theorem smokingCutState_eq_smokingSurgicalState
    (bn : FiniteBayesianNetwork.{0, w} smokingMediatedDAG)
    {ω : 𝟙_ FinStoch.{w} ⟶ bn.stateSpace .S ⊗ bn.stateSpace .T ⊗ bn.stateSpace .C}
    (hobs : smokingObsState bn = ω) (hω : FinStoch.FullSupport ω) :
    smokingCutState bn = smokingSurgicalState ω hω := by
  subst hobs
  exact smokingCutState_identifiable bn hω

end GeneralMediatedOperator

/-! ### 2. Closed-Form Binary Evaluation Helpers -/

section BinaryTripartiteHelpers

/-- Shorthand for the binary state space `{0, 1}` in `FinStoch`. -/
abbrev BitStoch : FinStoch.{0} := FinStoch.of (Fin 2)

/-- Construct a tripartite binary state `𝟙_ FinStoch ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch` from its 8
joint probabilities `(p000, p001, p010, p011, p100, p101, p110, p111)`. -/
def mkBitState3 (p000 p001 p010 p011 p100 p101 p110 p111 : ℝ≥0)
    (hsum : p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 = 1) :
    𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch where
  toMat := ⟨Matrix.of fun (stc : ↥(BitStoch ⊗ BitStoch ⊗ BitStoch)) _ ↦
    match stc with
    | (0, (0, 0)) => p000
    | (0, (0, 1)) => p001
    | (0, (1, 0)) => p010
    | (0, (1, 1)) => p011
    | (1, (0, 0)) => p100
    | (1, (0, 1)) => p101
    | (1, (1, 0)) => p110
    | (1, (1, 1)) => p111⟩
  colSum_eq_one u := by
    have h1 : (∑ stc : ↥(BitStoch ⊗ BitStoch ⊗ BitStoch),
        (match stc with
        | (0, (0, 0)) => p000 | (0, (0, 1)) => p001
        | (0, (1, 0)) => p010 | (0, (1, 1)) => p011
        | (1, (0, 0)) => p100 | (1, (0, 1)) => p101
        | (1, (1, 0)) => p110 | (1, (1, 1)) => p111)) =
      p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 := by
      refine (Fintype.sum_prod_type _).trans ?_
      change (∑ s : Fin 2, ∑ tc : Fin 2 × Fin 2, _) = _
      rw [Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      ring
    exact h1.trans hsum

private lemma mkBitState3_fullSupport {p000 p001 p010 p011 p100 p101 p110 p111 : ℝ≥0}
    {hsum : p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 = 1}
    (h000 : p000 ≠ 0) (h001 : p001 ≠ 0) (h010 : p010 ≠ 0) (h011 : p011 ≠ 0)
    (h100 : p100 ≠ 0) (h101 : p101 ≠ 0) (h110 : p110 ≠ 0) (h111 : p111 ≠ 0) :
    FinStoch.FullSupport (mkBitState3 p000 p001 p010 p011 p100 p101 p110 p111 hsum) := by
  intro ⟨(s : Fin 2), ⟨(t : Fin 2), (c : Fin 2)⟩⟩ u
  fin_cases s <;> fin_cases t <;> fin_cases c
  · exact h000
  · exact h001
  · exact h010
  · exact h011
  · exact h100
  · exact h101
  · exact h110
  · exact h111

private lemma sum_bit (f : BitStoch → ℝ≥0) :
    (∑ x : BitStoch, f x) = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two f

private lemma obsCancerGivenSmoking_bit_val
    (ω : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch) (hω : FinStoch.FullSupport ω)
    (c s : BitStoch) :
    (obsCancerGivenSmoking ω hω).toMat.val c s =
      (ω.toMat.val (s, ((0 : Fin 2), c)) PUnit.unit +
        ω.toMat.val (s, ((1 : Fin 2), c)) PUnit.unit) /
      ((ω.toMat.val (s, ((0 : Fin 2), (0 : Fin 2))) PUnit.unit +
          ω.toMat.val (s, ((1 : Fin 2), (0 : Fin 2))) PUnit.unit) +
        (ω.toMat.val (s, ((0 : Fin 2), (1 : Fin 2))) PUnit.unit +
          ω.toMat.val (s, ((1 : Fin 2), (1 : Fin 2))) PUnit.unit)) := by
  rw [obsCancerGivenSmoking, FinStoch.disintChannel_val, FinStoch.marginalFst_val,
    marginalSC_val, sum_bit, sum_bit, marginalSC_val ω s (0 : BitStoch) PUnit.unit,
    marginalSC_val ω s (1 : BitStoch) PUnit.unit, sum_bit, sum_bit]

private lemma combDisintSndB_bit_val
    (ω : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch) (hω : FinStoch.FullSupport ω)
    (t s : BitStoch) :
    (combDisintSndB ω hω).toMat.val t s =
      (ω.toMat.val (s, (t, (0 : Fin 2))) PUnit.unit +
        ω.toMat.val (s, (t, (1 : Fin 2))) PUnit.unit) /
      ((ω.toMat.val (s, ((0 : Fin 2), (0 : Fin 2))) PUnit.unit +
          ω.toMat.val (s, ((0 : Fin 2), (1 : Fin 2))) PUnit.unit) +
        (ω.toMat.val (s, ((1 : Fin 2), (0 : Fin 2))) PUnit.unit +
          ω.toMat.val (s, ((1 : Fin 2), (1 : Fin 2))) PUnit.unit)) := by
  rw [combDisintSndB_val, FinStoch.combMarginalAB_val, FinStoch.marginalFst_val, sum_bit]
  have h2 : (∑ tc : ↥(BitStoch ⊗ BitStoch), ω.toMat.val (s, tc) PUnit.unit) =
      (ω.toMat.val (s, ((0 : Fin 2), (0 : Fin 2))) PUnit.unit +
          ω.toMat.val (s, ((0 : Fin 2), (1 : Fin 2))) PUnit.unit) +
        (ω.toMat.val (s, ((1 : Fin 2), (0 : Fin 2))) PUnit.unit +
          ω.toMat.val (s, ((1 : Fin 2), (1 : Fin 2))) PUnit.unit) := by
    refine (Fintype.sum_prod_type _).trans ?_
    rw [sum_bit, sum_bit, sum_bit]
  rw [h2]

private lemma smokingSurgicalState_bit_val
    (ω : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch) (hω : FinStoch.FullSupport ω)
    (s t c : BitStoch) :
    (smokingSurgicalState ω hω).toMat.val (s, (t, c)) PUnit.unit =
      (2 : ℝ≥0)⁻¹ *
        (((combDisintFstB ω hω).toMat.val ((0 : BitStoch), c) t +
            (combDisintFstB ω hω).toMat.val ((1 : BitStoch), c) t) *
          (combDisintSndB ω hω).toMat.val t s) := by
  rw [smokingSurgicalState_val, sum_bit]
  have hcard : Fintype.card BitStoch = 2 := Fintype.card_fin 2
  rw [hcard]; norm_num

private lemma cutCancerGivenSmoking_bit_val
    (ω : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch) (hω : FinStoch.FullSupport ω)
    (c s : BitStoch) :
    (cutCancerGivenSmoking ω hω).toMat.val c s =
      ((smokingSurgicalState ω hω).toMat.val (s, ((0 : BitStoch), c)) PUnit.unit +
        (smokingSurgicalState ω hω).toMat.val (s, ((1 : BitStoch), c)) PUnit.unit) /
      (((smokingSurgicalState ω hω).toMat.val (s, ((0 : BitStoch), (0 : BitStoch))) PUnit.unit +
          (smokingSurgicalState ω hω).toMat.val (s, ((1 : BitStoch), (0 : BitStoch))) PUnit.unit) +
        ((smokingSurgicalState ω hω).toMat.val (s, ((0 : BitStoch), (1 : BitStoch))) PUnit.unit +
          (smokingSurgicalState ω hω).toMat.val (s, ((1 : BitStoch), (1 : BitStoch)))
            PUnit.unit)) := by
  rw [cutCancerGivenSmoking, FinStoch.disintChannel_val, FinStoch.marginalFst_val,
    marginalSC_val, sum_bit, sum_bit,
    marginalSC_val _ s (0 : BitStoch) PUnit.unit,
    marginalSC_val _ s (1 : BitStoch) PUnit.unit, sum_bit, sum_bit]

private lemma smokingSurgicalState_closed_val
    (ω : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch) (hω : FinStoch.FullSupport ω)
    (s t c : BitStoch) :
    (smokingSurgicalState ω hω).toMat.val (s, (t, c)) PUnit.unit =
      (2 : ℝ≥0)⁻¹ *
        ((ω.toMat.val ((0 : BitStoch), (t, c)) PUnit.unit /
            (combDisintSndB ω hω).toMat.val t (0 : BitStoch) +
          ω.toMat.val ((1 : BitStoch), (t, c)) PUnit.unit /
            (combDisintSndB ω hω).toMat.val t (1 : BitStoch)) *
          (combDisintSndB ω hω).toMat.val t s) := by
  rw [smokingSurgicalState_bit_val, combDisintFstB_val, combDisintFstB_val]

end BinaryTripartiteHelpers

/-! ### 3. Section 7 Primary Numerical Example (`smokingOmega1`, `lines 1174-1244`) -/

section PrimaryNumericalExample

/-- The joint observational distribution `ω = (0.5, 0.1, 0.01, 0.02, 0.1, 0.05, 0.02, 0.2)ᵀ`
from Section 7 (`causal-strings.tex:1174-1185`). -/
noncomputable def smokingOmega1 : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch :=
  mkBitState3 (1/2) (1/10) (1/100) (1/50) (1/10) (1/20) (1/50) (1/5) (by norm_num)

/-- `smokingOmega1` has full support. -/
theorem smokingOmega1_fullSupport : FinStoch.FullSupport smokingOmega1 :=
  mkBitState3_fullSupport (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit Bayesian network on `smokingMediatedDAG` realizing `smokingOmega1`. -/
@[expose, reducible] noncomputable def smokingOmega1BN : FiniteBayesianNetwork smokingMediatedDAG :=
  realizeSmokingBN smokingOmega1 smokingOmega1_fullSupport

/-- `smokingOmega1BN` realizes `smokingOmega1` as its observational state and
`smokingSurgicalState smokingOmega1` as its post-cut interventional state. -/
theorem smokingOmega1BN_states :
    smokingObsState smokingOmega1BN = smokingOmega1 ∧
      smokingCutState smokingOmega1BN =
        smokingSurgicalState smokingOmega1 smokingOmega1_fullSupport :=
  ⟨smokingObsState_realizeSmokingBN smokingOmega1 smokingOmega1_fullSupport,
    smokingCutState_eq_smokingSurgicalState smokingOmega1BN
      (smokingObsState_realizeSmokingBN smokingOmega1 smokingOmega1_fullSupport)
      smokingOmega1_fullSupport⟩

/-- Exact rational entries of the naive observational channel `c : S ⟶ C` (`line 1221`), together
with `< 1/200` rounding bounds to `![![0.81, 0.32], ![0.19, 0.68]]` and exact relative risk
`(25/37) / (4/21) = 525/148 ≈ 3.55`. -/
theorem smokingOmega1_obsC_exact :
    let c := obsCancerGivenSmoking smokingOmega1 smokingOmega1_fullSupport
    c.toMat.val (0 : Fin 2) (0 : Fin 2) = 17 / 21 ∧
    c.toMat.val (0 : Fin 2) (1 : Fin 2) = 12 / 37 ∧
    c.toMat.val (1 : Fin 2) (0 : Fin 2) = 4 / 21 ∧
    c.toMat.val (1 : Fin 2) (1 : Fin 2) = 25 / 37 ∧
    |((c.toMat.val (0 : Fin 2) (0 : Fin 2) : ℝ≥0) : ℝ) - 81 / 100| < 1 / 200 ∧
    |((c.toMat.val (0 : Fin 2) (1 : Fin 2) : ℝ≥0) : ℝ) - 32 / 100| < 1 / 200 ∧
    |((c.toMat.val (1 : Fin 2) (0 : Fin 2) : ℝ≥0) : ℝ) - 19 / 100| < 1 / 200 ∧
    |((c.toMat.val (1 : Fin 2) (1 : Fin 2) : ℝ≥0) : ℝ) - 68 / 100| < 1 / 200 ∧
    ((c.toMat.val (1 : Fin 2) (1 : Fin 2) : ℝ≥0) : ℝ) /
      ((c.toMat.val (1 : Fin 2) (0 : Fin 2) : ℝ≥0) : ℝ) = 525 / 148 := by
  intro c
  have h00 : c.toMat.val (0 : Fin 2) (0 : Fin 2) = 17 / 21 := by
    dsimp only [c]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmega1, mkBitState3]; norm_num
  have h01 : c.toMat.val (0 : Fin 2) (1 : Fin 2) = 12 / 37 := by
    dsimp only [c]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmega1, mkBitState3]; norm_num
  have h10 : c.toMat.val (1 : Fin 2) (0 : Fin 2) = 4 / 21 := by
    dsimp only [c]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmega1, mkBitState3]; norm_num
  have h11 : c.toMat.val (1 : Fin 2) (1 : Fin 2) = 25 / 37 := by
    dsimp only [c]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmega1, mkBitState3]; norm_num
  refine ⟨h00, h01, h10, h11, ?_⟩
  rw [h00, h01, h10, h11]
  push_cast
  norm_num

/-- Exact rational entries of the extracted channel `g : S ⟶ T` (`line 1228`) and `< 1/200`
rounding bounds to `![![0.95, 0.41], ![0.05, 0.59]]`. -/
theorem smokingOmega1_g_exact :
    let g := combDisintSndB smokingOmega1 smokingOmega1_fullSupport
    g.toMat.val (0 : Fin 2) (0 : Fin 2) = 20 / 21 ∧
    g.toMat.val (0 : Fin 2) (1 : Fin 2) = 15 / 37 ∧
    g.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 21 ∧
    g.toMat.val (1 : Fin 2) (1 : Fin 2) = 22 / 37 ∧
    |((g.toMat.val (0 : Fin 2) (0 : Fin 2) : ℝ≥0) : ℝ) - 95 / 100| < 1 / 200 ∧
    |((g.toMat.val (0 : Fin 2) (1 : Fin 2) : ℝ≥0) : ℝ) - 41 / 100| < 1 / 200 ∧
    |((g.toMat.val (1 : Fin 2) (0 : Fin 2) : ℝ≥0) : ℝ) - 5 / 100| < 1 / 200 ∧
    |((g.toMat.val (1 : Fin 2) (1 : Fin 2) : ℝ≥0) : ℝ) - 59 / 100| < 1 / 200 := by
  intro g
  have h00 : g.toMat.val (0 : Fin 2) (0 : Fin 2) = 20 / 21 := by
    dsimp only [g]; rw [combDisintSndB_bit_val]; simp [smokingOmega1, mkBitState3]; norm_num
  have h01 : g.toMat.val (0 : Fin 2) (1 : Fin 2) = 15 / 37 := by
    dsimp only [g]; rw [combDisintSndB_bit_val]; simp [smokingOmega1, mkBitState3]; norm_num
  have h10 : g.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 21 := by
    dsimp only [g]; rw [combDisintSndB_bit_val]; simp [smokingOmega1, mkBitState3]; norm_num
  have h11 : g.toMat.val (1 : Fin 2) (1 : Fin 2) = 22 / 37 := by
    dsimp only [g]; rw [combDisintSndB_bit_val]; simp [smokingOmega1, mkBitState3]; norm_num
  refine ⟨h00, h01, h10, h11, ?_⟩
  rw [h00, h01, h10, h11]
  push_cast
  norm_num

/-- Exact rational entries of the extracted `2`-comb `f : T ⟶ S ⊗ C` (`line 1225`) and `≤ 1/200`
rounding bounds to the displayed `4 × 2` matrix (`0.525` and `0.105` rounded half-up to `0.53` and
`0.11`). -/
theorem smokingOmega1_f_exact :
    let f := combDisintFstB smokingOmega1 smokingOmega1_fullSupport
    f.toMat.val ((0 : Fin 2), (0 : Fin 2)) (0 : Fin 2) = 21 / 40 ∧
    f.toMat.val ((0 : Fin 2), (1 : Fin 2)) (0 : Fin 2) = 21 / 200 ∧
    f.toMat.val ((1 : Fin 2), (0 : Fin 2)) (0 : Fin 2) = 37 / 150 ∧
    f.toMat.val ((1 : Fin 2), (1 : Fin 2)) (0 : Fin 2) = 37 / 300 ∧
    f.toMat.val ((0 : Fin 2), (0 : Fin 2)) (1 : Fin 2) = 21 / 100 ∧
    f.toMat.val ((0 : Fin 2), (1 : Fin 2)) (1 : Fin 2) = 21 / 50 ∧
    f.toMat.val ((1 : Fin 2), (0 : Fin 2)) (1 : Fin 2) = 37 / 1100 ∧
    f.toMat.val ((1 : Fin 2), (1 : Fin 2)) (1 : Fin 2) = 37 / 110 ∧
    |((f.toMat.val ((0 : Fin 2), (0 : Fin 2)) (0 : Fin 2) : ℝ≥0) : ℝ) - 53 / 100| ≤ 1 / 200 ∧
    |((f.toMat.val ((0 : Fin 2), (1 : Fin 2)) (0 : Fin 2) : ℝ≥0) : ℝ) - 11 / 100| ≤ 1 / 200 ∧
    |((f.toMat.val ((1 : Fin 2), (0 : Fin 2)) (0 : Fin 2) : ℝ≥0) : ℝ) - 25 / 100| ≤ 1 / 200 ∧
    |((f.toMat.val ((1 : Fin 2), (1 : Fin 2)) (0 : Fin 2) : ℝ≥0) : ℝ) - 12 / 100| ≤ 1 / 200 ∧
    |((f.toMat.val ((0 : Fin 2), (0 : Fin 2)) (1 : Fin 2) : ℝ≥0) : ℝ) - 21 / 100| ≤ 1 / 200 ∧
    |((f.toMat.val ((0 : Fin 2), (1 : Fin 2)) (1 : Fin 2) : ℝ≥0) : ℝ) - 42 / 100| ≤ 1 / 200 ∧
    |((f.toMat.val ((1 : Fin 2), (0 : Fin 2)) (1 : Fin 2) : ℝ≥0) : ℝ) - 3 / 100| ≤ 1 / 200 ∧
    |((f.toMat.val ((1 : Fin 2), (1 : Fin 2)) (1 : Fin 2) : ℝ≥0) : ℝ) - 34 / 100| ≤ 1 / 200 := by
  intro f
  rcases smokingOmega1_g_exact with ⟨hg00, hg01, hg10, hg11, _⟩
  have hf000 : f.toMat.val ((0 : Fin 2), (0 : Fin 2)) (0 : Fin 2) = 21 / 40 := by
    dsimp only [f]; rw [combDisintFstB_val, hg00]; simp [smokingOmega1, mkBitState3]; norm_num
  have hf010 : f.toMat.val ((0 : Fin 2), (1 : Fin 2)) (0 : Fin 2) = 21 / 200 := by
    dsimp only [f]; rw [combDisintFstB_val, hg00]; simp [smokingOmega1, mkBitState3]; norm_num
  have hf100 : f.toMat.val ((1 : Fin 2), (0 : Fin 2)) (0 : Fin 2) = 37 / 150 := by
    dsimp only [f]; rw [combDisintFstB_val, hg01]; simp [smokingOmega1, mkBitState3]; norm_num
  have hf110 : f.toMat.val ((1 : Fin 2), (1 : Fin 2)) (0 : Fin 2) = 37 / 300 := by
    dsimp only [f]; rw [combDisintFstB_val, hg01]; simp [smokingOmega1, mkBitState3]; norm_num
  have hf001 : f.toMat.val ((0 : Fin 2), (0 : Fin 2)) (1 : Fin 2) = 21 / 100 := by
    dsimp only [f]; rw [combDisintFstB_val, hg10]; simp [smokingOmega1, mkBitState3]; norm_num
  have hf011 : f.toMat.val ((0 : Fin 2), (1 : Fin 2)) (1 : Fin 2) = 21 / 50 := by
    dsimp only [f]; rw [combDisintFstB_val, hg10]; simp [smokingOmega1, mkBitState3]; norm_num
  have hf101 : f.toMat.val ((1 : Fin 2), (0 : Fin 2)) (1 : Fin 2) = 37 / 1100 := by
    dsimp only [f]; rw [combDisintFstB_val, hg11]; simp [smokingOmega1, mkBitState3]; norm_num
  have hf111 : f.toMat.val ((1 : Fin 2), (1 : Fin 2)) (1 : Fin 2) = 37 / 110 := by
    dsimp only [f]; rw [combDisintFstB_val, hg11]; simp [smokingOmega1, mkBitState3]; norm_num
  refine ⟨hf000, hf010, hf100, hf110, hf001, hf011, hf101, hf111, ?_⟩
  rw [hf000, hf010, hf100, hf110, hf001, hf011, hf101, hf111]
  push_cast
  norm_num

/-- Exact rational entries of the post-cut interventional distribution `ω'` (`line 1230`). -/
theorem smokingOmega1_cut_exact :
    let ω' := smokingSurgicalState smokingOmega1 smokingOmega1_fullSupport
    ω'.toMat.val ((0 : Fin 2), ((0 : Fin 2), (0 : Fin 2))) PUnit.unit = 463 / 1260 ∧
    ω'.toMat.val ((0 : Fin 2), ((0 : Fin 2), (1 : Fin 2))) PUnit.unit = 137 / 1260 ∧
    ω'.toMat.val ((0 : Fin 2), ((1 : Fin 2), (0 : Fin 2))) PUnit.unit = 67 / 11550 ∧
    ω'.toMat.val ((0 : Fin 2), ((1 : Fin 2), (1 : Fin 2))) PUnit.unit = 104 / 5775 ∧
    ω'.toMat.val ((1 : Fin 2), ((0 : Fin 2), (0 : Fin 2))) PUnit.unit = 463 / 2960 ∧
    ω'.toMat.val ((1 : Fin 2), ((0 : Fin 2), (1 : Fin 2))) PUnit.unit = 137 / 2960 ∧
    ω'.toMat.val ((1 : Fin 2), ((1 : Fin 2), (0 : Fin 2))) PUnit.unit = 67 / 925 ∧
    ω'.toMat.val ((1 : Fin 2), ((1 : Fin 2), (1 : Fin 2))) PUnit.unit = 208 / 925 := by
  intro ω'
  rcases smokingOmega1_g_exact with ⟨hg00, hg01, hg10, hg11, _⟩
  rcases smokingOmega1_f_exact with
    ⟨hf000, hf010, hf100, hf110, hf001, hf011, hf101, hf111, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    { dsimp only [ω']
      rw [smokingSurgicalState_bit_val]
      simp only [hg00, hg01, hg10, hg11, hf000, hf010, hf100, hf110, hf001, hf011, hf101, hf111]
      norm_num }

/-- Source erratum verification for `causal-strings.tex:1230`: for ANY latent confounder space `H`
and mechanisms `(h, s, t, c)` on `smokingMediatedDAG` realizing `smokingOmega1` on binary
`(S, T, C)`, the `(0, 0, 0)`-entry of `smokingCutState` equals `463/1260` (`|463/1260 - 0.37| <
1/200`), whereas the printed `0.38` differs by `79/6300 > 1/100` and makes the printed 8-tuple sum
to `102/100 ≠ 1`. All remaining 7 entries match the printed values within `< 1/200`. -/
theorem smokingOmega1Cut_first_entry_erratum
    (H : FinStoch.{0}) (h : 𝟙_ FinStoch.{0} ⟶ H) (s : H ⟶ BitStoch)
    (t : BitStoch ⟶ BitStoch) (c : BitStoch ⊗ H ⟶ BitStoch)
    (hobs : smokingObsState (smokingMediatedBN H BitStoch BitStoch BitStoch h s t c) =
      smokingOmega1) :
    let ω' := smokingCutState (smokingMediatedBN H BitStoch BitStoch BitStoch h s t c)
    ω'.toMat.val ((0 : BitStoch), ((0 : BitStoch), (0 : BitStoch))) PUnit.unit = 463 / 1260 ∧
    |((ω'.toMat.val ((0 : BitStoch), ((0 : BitStoch), (0 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      37 / 100| < 1 / 200 ∧
    |((ω'.toMat.val ((0 : BitStoch), ((0 : BitStoch), (0 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      38 / 100| = 79 / 6300 ∧
    (79 / 6300 : ℝ) > 1 / 100 ∧
    ((38 / 100 : ℝ) + 11 / 100 + 1 / 100 + 2 / 100 + 16 / 100 + 5 / 100 + 7 / 100 + 22 / 100) =
      102 / 100 ∧
    |((ω'.toMat.val ((0 : BitStoch), ((0 : BitStoch), (1 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      11 / 100| < 1 / 200 ∧
    |((ω'.toMat.val ((0 : BitStoch), ((1 : BitStoch), (0 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      1 / 100| < 1 / 200 ∧
    |((ω'.toMat.val ((0 : BitStoch), ((1 : BitStoch), (1 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      2 / 100| < 1 / 200 ∧
    |((ω'.toMat.val ((1 : BitStoch), ((0 : BitStoch), (0 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      16 / 100| < 1 / 200 ∧
    |((ω'.toMat.val ((1 : BitStoch), ((0 : BitStoch), (1 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      5 / 100| < 1 / 200 ∧
    |((ω'.toMat.val ((1 : BitStoch), ((1 : BitStoch), (0 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      7 / 100| < 1 / 200 ∧
    |((ω'.toMat.val ((1 : BitStoch), ((1 : BitStoch), (1 : BitStoch))) PUnit.unit : ℝ≥0) : ℝ) -
      22 / 100| < 1 / 200 := by
  intro ω'
  have hω'_eq : ω' = smokingSurgicalState smokingOmega1 smokingOmega1_fullSupport :=
    smokingCutState_eq_smokingSurgicalState
      (smokingMediatedBN H BitStoch BitStoch BitStoch h s t c) hobs smokingOmega1_fullSupport
  rcases smokingOmega1_cut_exact with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  change _ at h0 h1 h2 h3 h4 h5 h6 h7
  rw [hω'_eq, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  norm_num

/-- Exact rational entries of the interventional channel `c' : S ⟶ C` (`line 1235`), `< 1/200`
rounding bounds to `![![0.75, 0.46], ![0.25, 0.54]]`, and comparison `P_cut(C=1|S=0) <
P_cut(C=1|S=1) < P_obs(C=1|S=1)` (`25% < 54% < 68%`). -/
theorem smokingOmega1_cutC_exact :
    let cObs := obsCancerGivenSmoking smokingOmega1 smokingOmega1_fullSupport
    let c' := cutCancerGivenSmoking smokingOmega1 smokingOmega1_fullSupport
    c'.toMat.val (0 : Fin 2) (0 : Fin 2) = 25867 / 34650 ∧
    c'.toMat.val (0 : Fin 2) (1 : Fin 2) = 3387 / 7400 ∧
    c'.toMat.val (1 : Fin 2) (0 : Fin 2) = 8783 / 34650 ∧
    c'.toMat.val (1 : Fin 2) (1 : Fin 2) = 4013 / 7400 ∧
    |((c'.toMat.val (0 : Fin 2) (0 : Fin 2) : ℝ≥0) : ℝ) - 75 / 100| < 1 / 200 ∧
    |((c'.toMat.val (0 : Fin 2) (1 : Fin 2) : ℝ≥0) : ℝ) - 46 / 100| < 1 / 200 ∧
    |((c'.toMat.val (1 : Fin 2) (0 : Fin 2) : ℝ≥0) : ℝ) - 25 / 100| < 1 / 200 ∧
    |((c'.toMat.val (1 : Fin 2) (1 : Fin 2) : ℝ≥0) : ℝ) - 54 / 100| < 1 / 200 ∧
    c'.toMat.val (1 : Fin 2) (0 : Fin 2) < c'.toMat.val (1 : Fin 2) (1 : Fin 2) ∧
    c'.toMat.val (1 : Fin 2) (1 : Fin 2) < cObs.toMat.val (1 : Fin 2) (1 : Fin 2) := by
  intro cObs c'
  rcases smokingOmega1_cut_exact with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rcases smokingOmega1_obsC_exact with ⟨_, _, _, hcObs11, _⟩
  have hc00 : c'.toMat.val (0 : Fin 2) (0 : Fin 2) = 25867 / 34650 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val, h0, h1, h2, h3]; norm_num
  have hc01 : c'.toMat.val (0 : Fin 2) (1 : Fin 2) = 3387 / 7400 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val, h4, h5, h6, h7]; norm_num
  have hc10 : c'.toMat.val (1 : Fin 2) (0 : Fin 2) = 8783 / 34650 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val, h0, h1, h2, h3]; norm_num
  have hc11 : c'.toMat.val (1 : Fin 2) (1 : Fin 2) = 4013 / 7400 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val, h4, h5, h6, h7]; norm_num
  refine ⟨hc00, hc01, hc10, hc11, ?_⟩
  rw [hc00, hc01, hc10, hc11, hcObs11]
  push_cast
  norm_num

end PrimaryNumericalExample

/-! ### 4. Alternative Causal Regimes (`causal-strings.tex:1246-1250`, `demo.py`) -/

section AlternativeRegimes

/-- Scenario 2 from `demo.py`: `(0.14, 0.05, 0.16, 0.05, 0.10, 0.21, 0.10, 0.19)ᵀ`, showing strong
observational correlation (`67%` vs `25%`) yet negligible causal effect (`< 0.1%` difference). -/
noncomputable def smokingOmega2 : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch :=
  mkBitState3 (14/100) (5/100) (16/100) (5/100) (10/100) (21/100) (10/100) (19/100) (by norm_num)

theorem smokingOmega2_fullSupport : FinStoch.FullSupport smokingOmega2 :=
  mkBitState3_fullSupport (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Under `smokingOmega2`, naive observational cancer risk jumps from `1/4` to `2/3`, whereas
post-cut interventional risk differs by `< 1/1000` (`449/899` vs `599/1197`). -/
theorem smokingOmega2_negligible_effect :
    let cObs := obsCancerGivenSmoking smokingOmega2 smokingOmega2_fullSupport
    let c' := cutCancerGivenSmoking smokingOmega2 smokingOmega2_fullSupport
    cObs.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 4 ∧
    cObs.toMat.val (1 : Fin 2) (1 : Fin 2) = 2 / 3 ∧
    c'.toMat.val (1 : Fin 2) (0 : Fin 2) = 449 / 899 ∧
    c'.toMat.val (1 : Fin 2) (1 : Fin 2) = 599 / 1197 ∧
    |((c'.toMat.val (1 : Fin 2) (1 : Fin 2) : ℝ≥0) : ℝ) -
      ((c'.toMat.val (1 : Fin 2) (0 : Fin 2) : ℝ≥0) : ℝ)| < 1 / 1000 := by
  intro cObs c'
  have hcObs0 : cObs.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 4 := by
    dsimp only [cObs]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmega2, mkBitState3]
    norm_num
  have hcObs1 : cObs.toMat.val (1 : Fin 2) (1 : Fin 2) = 2 / 3 := by
    dsimp only [cObs]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmega2, mkBitState3]
    norm_num
  have hg00 : (combDisintSndB smokingOmega2 smokingOmega2_fullSupport).toMat.val
      (0 : BitStoch) (0 : BitStoch) = 19 / 40 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmega2, mkBitState3]; norm_num
  have hg01 : (combDisintSndB smokingOmega2 smokingOmega2_fullSupport).toMat.val
      (0 : BitStoch) (1 : BitStoch) = 31 / 60 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmega2, mkBitState3]; norm_num
  have hg10 : (combDisintSndB smokingOmega2 smokingOmega2_fullSupport).toMat.val
      (1 : BitStoch) (0 : BitStoch) = 21 / 40 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmega2, mkBitState3]; norm_num
  have hg11 : (combDisintSndB smokingOmega2 smokingOmega2_fullSupport).toMat.val
      (1 : BitStoch) (1 : BitStoch) = 29 / 60 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmega2, mkBitState3]; norm_num
  have hc0 : c'.toMat.val (1 : BitStoch) (0 : BitStoch) = 449 / 899 := by
    dsimp only [c']
    rw [cutCancerGivenSmoking_bit_val]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]
    simp [smokingOmega2, mkBitState3]
    norm_num
  have hc1 : c'.toMat.val (1 : BitStoch) (1 : BitStoch) = 599 / 1197 := by
    dsimp only [c']
    rw [cutCancerGivenSmoking_bit_val]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]
    simp [smokingOmega2, mkBitState3]
    norm_num
  refine ⟨hcObs0, hcObs1, hc0, hc1, ?_⟩
  change _ at hc0 hc1
  rw [hc0, hc1]
  push_cast
  norm_num

/-- Full-support observational distribution `(0.14, 0.06, 0.14, 0.06, 0.10, 0.20, 0.10, 0.20)ᵀ`
where smoking has strong positive observational correlation with cancer (`2/3 > 3/10`) yet
strictly zero causal connection (`P_cut(C=1|S=1) = P_cut(C=1|S=0) = 13/25`). -/
noncomputable def smokingOmegaNull : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch :=
  mkBitState3 (7/50) (3/50) (7/50) (3/50) (1/10) (1/5) (1/10) (1/5) (by norm_num)

theorem smokingOmegaNull_fullSupport : FinStoch.FullSupport smokingOmegaNull :=
  mkBitState3_fullSupport (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact zero causal connection (`causal-strings.tex:1248`) despite strong positive observational
correlation. -/
theorem smokingOmegaNull_zero_causal_effect :
    let cObs := obsCancerGivenSmoking smokingOmegaNull smokingOmegaNull_fullSupport
    let c' := cutCancerGivenSmoking smokingOmegaNull smokingOmegaNull_fullSupport
    cObs.toMat.val (1 : Fin 2) (0 : Fin 2) = 3 / 10 ∧
    cObs.toMat.val (1 : Fin 2) (1 : Fin 2) = 2 / 3 ∧
    cObs.toMat.val (1 : Fin 2) (0 : Fin 2) < cObs.toMat.val (1 : Fin 2) (1 : Fin 2) ∧
    c' = ε[BitStoch] ≫
      FinStoch.marginalSnd (marginalSC (smokingSurgicalState smokingOmegaNull
        smokingOmegaNull_fullSupport)) ∧
    c'.toMat.val (1 : Fin 2) (0 : Fin 2) = 13 / 25 ∧
    c'.toMat.val (1 : Fin 2) (1 : Fin 2) = 13 / 25 := by
  intro cObs c'
  have hcObs0 : cObs.toMat.val (1 : Fin 2) (0 : Fin 2) = 3 / 10 := by
    dsimp only [cObs]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmegaNull, mkBitState3]
    norm_num
  have hcObs1 : cObs.toMat.val (1 : Fin 2) (1 : Fin 2) = 2 / 3 := by
    dsimp only [cObs]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmegaNull, mkBitState3]
    norm_num
  have hg00 : (combDisintSndB smokingOmegaNull smokingOmegaNull_fullSupport).toMat.val
      (0 : BitStoch) (0 : BitStoch) = 1 / 2 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmegaNull, mkBitState3]; norm_num
  have hg01 : (combDisintSndB smokingOmegaNull smokingOmegaNull_fullSupport).toMat.val
      (0 : BitStoch) (1 : BitStoch) = 1 / 2 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmegaNull, mkBitState3]; norm_num
  have hg10 : (combDisintSndB smokingOmegaNull smokingOmegaNull_fullSupport).toMat.val
      (1 : BitStoch) (0 : BitStoch) = 1 / 2 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmegaNull, mkBitState3]; norm_num
  have hg11 : (combDisintSndB smokingOmegaNull smokingOmegaNull_fullSupport).toMat.val
      (1 : BitStoch) (1 : BitStoch) = 1 / 2 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmegaNull, mkBitState3]; norm_num
  have hc00 : c'.toMat.val (0 : BitStoch) (0 : BitStoch) = 12 / 25 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]; simp [smokingOmegaNull, mkBitState3]; norm_num
  have hc01 : c'.toMat.val (0 : BitStoch) (1 : BitStoch) = 12 / 25 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]; simp [smokingOmegaNull, mkBitState3]; norm_num
  have hc10 : c'.toMat.val (1 : BitStoch) (0 : BitStoch) = 13 / 25 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]; simp [smokingOmegaNull, mkBitState3]; norm_num
  have hc11 : c'.toMat.val (1 : BitStoch) (1 : BitStoch) = 13 / 25 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]; simp [smokingOmegaNull, mkBitState3]; norm_num
  have hdisc : c' = ε[BitStoch] ≫
      FinStoch.marginalSnd (marginalSC (smokingSurgicalState smokingOmegaNull
        smokingOmegaNull_fullSupport)) := by
    refine FinStoch.hom_ext fun (c₀ : BitStoch) (s₀ : BitStoch) ↦ ?_
    rw [FinStoch.comp_val, Fintype.sum_unique,
      Subsingleton.elim (default : ↥(𝟙_ FinStoch.{0})) PUnit.unit,
      FinStoch.counit_toMat, MatNNReal.counit_val, mul_one,
      FinStoch.marginalSnd_val, sum_bit, marginalSC_val, marginalSC_val, sum_bit, sum_bit]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]
    fin_cases c₀ <;> fin_cases s₀ <;>
      simp [hc00, hc01, hc10, hc11, smokingOmegaNull, mkBitState3] <;> norm_num
  refine ⟨hcObs0, hcObs1, ?_, hdisc, hc10, hc11⟩
  rw [hcObs0, hcObs1]; norm_num

/-- Scenario 3 from `demo.py` (`causal-strings.tex:1248-1249`):
`(0.30, 0.05, 0.20, 0.05, 0.05, 0.05, 0.25, 0.05)ᵀ`, where observational data shows smokers have
higher cancer prevalence (`1/4 > 1/6`) yet interventional surgery shows smoking strictly decreases
cancer risk (`37/175 < 11/45`). -/
noncomputable def smokingOmega3 : 𝟙_ FinStoch.{0} ⟶ BitStoch ⊗ BitStoch ⊗ BitStoch :=
  mkBitState3 (30/100) (5/100) (20/100) (5/100) (5/100) (5/100) (25/100) (5/100) (by norm_num)

theorem smokingOmega3_fullSupport : FinStoch.FullSupport smokingOmega3 :=
  mkBitState3_fullSupport (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Simpson-type reversal in the mediated smoking model (`causal-strings.tex:1248-1249`):
`P_obs(C=1|S=0) < P_obs(C=1|S=1)` while `P_cut(C=1|S=1) < P_cut(C=1|S=0)`. -/
theorem smokingOmega3_reverses_correlation :
    let cObs := obsCancerGivenSmoking smokingOmega3 smokingOmega3_fullSupport
    let c' := cutCancerGivenSmoking smokingOmega3 smokingOmega3_fullSupport
    cObs.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 6 ∧
    cObs.toMat.val (1 : Fin 2) (1 : Fin 2) = 1 / 4 ∧
    cObs.toMat.val (1 : Fin 2) (0 : Fin 2) < cObs.toMat.val (1 : Fin 2) (1 : Fin 2) ∧
    c'.toMat.val (1 : Fin 2) (0 : Fin 2) = 11 / 45 ∧
    c'.toMat.val (1 : Fin 2) (1 : Fin 2) = 37 / 175 ∧
    c'.toMat.val (1 : Fin 2) (1 : Fin 2) < c'.toMat.val (1 : Fin 2) (0 : Fin 2) := by
  intro cObs c'
  have hcObs0 : cObs.toMat.val (1 : Fin 2) (0 : Fin 2) = 1 / 6 := by
    dsimp only [cObs]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmega3, mkBitState3]
    norm_num
  have hcObs1 : cObs.toMat.val (1 : Fin 2) (1 : Fin 2) = 1 / 4 := by
    dsimp only [cObs]; rw [obsCancerGivenSmoking_bit_val]; simp [smokingOmega3, mkBitState3]
    norm_num
  have hg00 : (combDisintSndB smokingOmega3 smokingOmega3_fullSupport).toMat.val
      (0 : BitStoch) (0 : BitStoch) = 7 / 12 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmega3, mkBitState3]; norm_num
  have hg01 : (combDisintSndB smokingOmega3 smokingOmega3_fullSupport).toMat.val
      (0 : BitStoch) (1 : BitStoch) = 1 / 4 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmega3, mkBitState3]; norm_num
  have hg10 : (combDisintSndB smokingOmega3 smokingOmega3_fullSupport).toMat.val
      (1 : BitStoch) (0 : BitStoch) = 5 / 12 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmega3, mkBitState3]; norm_num
  have hg11 : (combDisintSndB smokingOmega3 smokingOmega3_fullSupport).toMat.val
      (1 : BitStoch) (1 : BitStoch) = 3 / 4 := by
    rw [combDisintSndB_bit_val]; simp [smokingOmega3, mkBitState3]; norm_num
  have hc0 : c'.toMat.val (1 : BitStoch) (0 : BitStoch) = 11 / 45 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]; simp [smokingOmega3, mkBitState3]; norm_num
  have hc1 : c'.toMat.val (1 : BitStoch) (1 : BitStoch) = 37 / 175 := by
    dsimp only [c']; rw [cutCancerGivenSmoking_bit_val]
    repeat rw [smokingSurgicalState_closed_val]
    rw [hg00, hg01, hg10, hg11]; simp [smokingOmega3, mkBitState3]; norm_num
  refine ⟨hcObs0, hcObs1, ?_, hc0, hc1, ?_⟩
  · rw [hcObs0, hcObs1]; norm_num
  · change _ at hc0 hc1; rw [hc0, hc1]; norm_num

end AlternativeRegimes

end Papers.arxiv_1811_08338
