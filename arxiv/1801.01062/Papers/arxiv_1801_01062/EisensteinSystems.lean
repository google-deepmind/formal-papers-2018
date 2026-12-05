module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1801_01062.CanonicalNumberSystems
public import Papers.arxiv_1801_01062.Defs

import Mathlib.Data.Set.Card
import Papers.arxiv_1801_01062.CongruenceBounds
import Papers.arxiv_1801_01062.IntegerSystems

/-!
# Eisenstein Numeration Systems, Rotational Symmetry, and `3`-Block Alphabets

Algebraic properties of the Eisenstein base `β_E = -1 + ω` (`ω = (-1 + i√3) / 2`), Canonical Number
System instantiation (`N(β_E) = 3`) and `k`-block parallel-addition corollaries on
`{-2, -1, 0, 1, 2}` and `{0, 1, 2, 3, 4}`, minimal `1`-block alphabet symmetries, congruence
covering, and orbit decomposition (`#A_E = 7`, `#(A_E + A_E) = 19`), `6`-fold rotational
equivariance, `3`-block alphabet cardinalities (`#A_{E3} = 5`, `#\widetilde{A_{E3}} = 72`,
`#(\widetilde{A_{E3}} + \widetilde{A_{E3}}) = 280`), and Table 6 sign/alphabet disproofs from Jan
Legerský and Milena Svobodová, *Construction of Algorithms for Parallel Addition*
(`arXiv:1801.01062v2`, Sections 7.3.3 and 7.5), proved under standard Lean axioms.

## Main declarations

- **Eisenstein base, Canonical Number System, and `k`-block corollaries**: `eisensteinOmega`,
  `eisensteinBase`, `eisensteinOmega_sq`, `eisensteinOmega_pow_three`, `eisensteinBase_pow_three`,
  `minpoly_int_eisensteinOmega`, `minpoly_int_eisensteinBase`, `isExpanding_eisensteinBase`,
  `natAbs_eval_zero_minpoly_eisensteinBase`, `natAbs_eval_one_minpoly_eisensteinBase`,
  `max_eval_minpoly_eisensteinBase`, `adjoin_int_eisensteinBase_eq_adjoin_omega`,
  `isCanonicalNumberSystem_eisensteinBase`,
  `eisensteinBase_exists_allowsKBlockParallelAddition_intIcc_symm`,
  `eisensteinBase_exists_allowsKBlockParallelAddition_symm`,
  `eisensteinBase_exists_allowsKBlockParallelAddition_intIcc_nonneg`,
  `eisensteinBase_exists_allowsKBlockParallelAddition_nonneg`.
- **Eisenstein `1`-block symmetries, covering, and rotational equivariance**: `eisensteinAlphabet`,
  `eisensteinRotations`, `card_eisensteinAlphabet`, `card_eisensteinRotations`,
  `neg_eisensteinAlphabet`, `eisensteinAlphabet_mul_self`, `coversMod_eisensteinAlphabet`,
  `smul_eisensteinAlphabet`, `smul_eisensteinAlphabet_add_self`,
  `card_eisensteinAlphabet_add_self`, `eisensteinRotations_mul_orbitReps`,
  `localConversionOfWeight_eisenstein_smul`.
- **Eisenstein `3`-block alphabets and Table 6 disproofs**: `eisenstein3BlockSub`,
  `eisenstein3BlockTilde`, `coe_eisenstein3BlockTilde`, `card_eisenstein3BlockSub`,
  `card_eisenstein3BlockTilde`, `natCard_eisensteinThreeBlockAlphabet`,
  `card_eisenstein3BlockTilde_add_self`, `one_sub_eisensteinOmega_eval_minpoly_ne_zero`,
  `minpoly_int_one_sub_eisensteinOmega`, `eisenstein3BlockTabSub`, `eisenstein3BlockTabTilde`,
  `coe_eisenstein3BlockTabTilde`, `card_eisenstein3BlockTabTilde`,
  `card_eisenstein3BlockTabTilde_add_self`, `not_coversMod_sub_one_eisenstein3BlockTabTilde`,
  `not_allowsKBlockParallelAddition_eisenstein3BlockTabSub`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 7.3.3 (Remark 7.1, Table 6)**:
  `natAbs_eval_zero_minpoly_eisensteinBase`, `isCanonicalNumberSystem_eisensteinBase`,
  `eisensteinBase_exists_allowsKBlockParallelAddition_intIcc_symm`,
  `eisensteinBase_exists_allowsKBlockParallelAddition_symm`,
  `eisensteinBase_exists_allowsKBlockParallelAddition_intIcc_nonneg`,
  `eisensteinBase_exists_allowsKBlockParallelAddition_nonneg`, and Table 6 disproofs.
- **Section 7.5 (Eqs. (11)–(13), Figures 1–2)**: Eisenstein integers `ℤ[β_E] = ℤ[ω]`,
  `1`-block alphabet `#A_E = 7` (`coversMod_eisensteinAlphabet`), `#(A_E + A_E) = 19`, `6`-fold
  rotational equivariance, and `3`-block cardinalities `5`, `72`, and `280`.

## Formalization Notes

Table 6 (lines 1100–1101) of `arXiv:1801.01062v2` prints `β = 1 - ω` alongside
`m_β = X^2 + 3X + 3` and lists the `3`-block Eisenstein alphabet `{0, 1, ±ω, ω^2}` instead of
Section 7.5's `β_E = -1 + ω` and `{0, 1, ω, -ω, -ω^2}`. We prove `(1 - ω)^2 + 3(1 - ω) + 3 ≠ 0`
(`one_sub_eisensteinOmega_eval_minpoly_ne_zero`), `minpoly ℤ (1 - ω) = X^2 - 3X + 3`
(`minpoly_int_one_sub_eisensteinOmega`), and that `{0, 1, ω, -ω, ω^2}` yields
`#(\widetilde{A_{tab}} + \widetilde{A_{tab}}) = 319 ≠ 280`
(`card_eisenstein3BlockTabTilde_add_self`), misses `2ω` modulo `β_E^3 - 1`
(`not_coversMod_sub_one_eisenstein3BlockTabTilde`), and cannot admit `3`-block parallel addition
in base `β_E` (`not_allowsKBlockParallelAddition_eisenstein3BlockTabSub`). See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open Polynomial
open scoped Pointwise

/-! ### Computable Coordinate Combinatorics for Eisenstein Alphabets -/

private def sAE : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)}
private def sRot : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)}
private def sOrbitReps : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (2, 1)}
private def lSub3 : List (ℤ × ℤ) := [(0, 0), (1, 0), (0, 1), (0, -1), (1, 1)]
private def lSub3Tab : List (ℤ × ℤ) := [(0, 0), (1, 0), (0, 1), (0, -1), (-1, -1)]
private def sSub3 : Finset (ℤ × ℤ) := lSub3.toFinset
private def sSub3Tab : Finset (ℤ × ℤ) := lSub3Tab.toFinset
private def eisensteinMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
private def eisensteinPow (p : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => eisensteinMul p (eisensteinPow p n)
private def finsetEisensteinMul (S T : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S ×ˢ T).image fun pq ↦ eisensteinMul pq.1 pq.2
private def lAdd (L₁ L₂ : List (ℤ × ℤ)) : List (ℤ × ℤ) := L₁.flatMap fun a ↦ L₂.map (a + ·)
private def sP01Of (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := S.image (eisensteinMul · (-1, 1)) + S
private def sBeta2Of (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := S.image (eisensteinMul · (0, -3))
private def sTildeOf (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := sBeta2Of S + sP01Of S
private def sTilde3 : Finset (ℤ × ℤ) := sTildeOf sSub3
private def sTilde3Tab : Finset (ℤ × ℤ) := sTildeOf sSub3Tab
private def lTildeOf (L : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  lAdd (L.map (eisensteinMul · (0, -3))) (lAdd (L.map (eisensteinMul · (-1, 1))) L)
private def lUOf (L : List (ℤ × ℤ)) : List (ℤ × ℤ) := (lAdd L L).dedup
private def lU01RawOf (L : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  lAdd ((lUOf L).map (eisensteinMul · (-1, 1))) (lUOf L)
private def lSliceOf (L : List (ℤ × ℤ)) (r₁ r₂ : ℤ) : List (ℤ × ℤ) :=
  lAdd ((lUOf L).map (eisensteinMul · (0, -3)))
    (((lU01RawOf L).filter fun p ↦ decide (p.1 % 3 = r₁ ∧ p.2 % 3 = r₂)).dedup)

private def splitCard (P : ℤ × ℤ → Bool) (f : List (ℤ × ℤ) → ℕ) (L : List (ℤ × ℤ)) : ℕ :=
  f (L.filter P) + f (L.filter fun x ↦ !P x)

private def fastCard : List (ℤ × ℤ) → ℕ :=
  splitCard (fun x ↦ decide (x.1 ≤ 0)) <|
    splitCard (fun x ↦ decide (x.2 ≤ 0)) <|
      splitCard (fun x ↦ decide (x.1 - x.2 ≤ 0)) fun L ↦ L.dedup.length

private lemma card_toFinset_splitCard (P : ℤ × ℤ → Bool) {f : List (ℤ × ℤ) → ℕ}
    (hf : ∀ M, M.toFinset.card = f M) (L : List (ℤ × ℤ)) :
    L.toFinset.card = splitCard P f L := by
  rw [← Finset.card_filter_add_card_filter_not (fun x ↦ P x = true)]
  have h1 : L.toFinset.filter (fun x ↦ P x = true) = (L.filter P).toFinset := by ext; simp
  have h2 : L.toFinset.filter (fun x ↦ ¬P x = true) = (L.filter fun x ↦ !P x).toFinset := by
    ext; simp
  rw [h1, h2, hf, hf]; rfl

private lemma card_toFinset_eq_fastCard (L : List (ℤ × ℤ)) : L.toFinset.card = fastCard L :=
  card_toFinset_splitCard _ (card_toFinset_splitCard _
    (card_toFinset_splitCard _ List.card_toFinset)) L

private lemma card_sAE : sAE.card = 7 := by decide
private lemma card_sRot : sRot.card = 6 := by decide
private lemma card_sAE_add_self : (sAE + sAE).card = 19 := by decide
private lemma sRot_mul_sOrbitReps : finsetEisensteinMul sRot sOrbitReps = sAE + sAE := by decide
private lemma sAE_mul_sAE : finsetEisensteinMul sAE sAE = sAE := by decide
private lemma sRot_pow_six_and_five :
    ∀ p ∈ sRot, eisensteinPow p 6 = (1, 0) ∧ eisensteinPow p 5 ∈ sRot := by decide
private lemma card_sSub3 : sSub3.card = 5 := by decide

private lemma toFinset_map (L : List (ℤ × ℤ)) (f : ℤ × ℤ → ℤ × ℤ) :
    (L.map f).toFinset = L.toFinset.image f := by ext; simp

private lemma toFinset_lAdd (L₁ L₂ : List (ℤ × ℤ)) :
    (lAdd L₁ L₂).toFinset = L₁.toFinset + L₂.toFinset := by
  ext z; simp only [lAdd, List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_add]

private lemma toFinset_lTildeOf (L : List (ℤ × ℤ)) :
    (lTildeOf L).toFinset = sTildeOf L.toFinset := by
  simp [lTildeOf, sTildeOf, sBeta2Of, sP01Of, toFinset_lAdd, toFinset_map]

private lemma card_sTilde3 : sTilde3.card = 72 := by
  rw [sTilde3, sSub3, ← toFinset_lTildeOf, card_toFinset_eq_fastCard]; decide

private lemma card_sTilde3Tab : sTilde3Tab.card = 72 := by
  rw [sTilde3Tab, sSub3Tab, ← toFinset_lTildeOf, card_toFinset_eq_fastCard]; decide

private lemma eisensteinMul_add_left (p₁ p₂ q : ℤ × ℤ) :
    eisensteinMul (p₁ + p₂) q = eisensteinMul p₁ q + eisensteinMul p₂ q := by
  ext <;> dsimp [eisensteinMul] <;> ring

private lemma image_eisensteinMul_add (S T : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    (S + T).image (eisensteinMul · c) =
      S.image (eisensteinMul · c) + T.image (eisensteinMul · c) := by
  ext z; simp only [Finset.mem_image, Finset.mem_add]; constructor
  · rintro ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, rfl⟩
    exact ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, (eisensteinMul_add_left p₁ p₂ c).symm⟩
  · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, rfl⟩
    exact ⟨p₁ + p₂, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, eisensteinMul_add_left p₁ p₂ c⟩

private lemma card_sTildeOf_add_self (L : List (ℤ × ℤ)) :
    (sTildeOf L.toFinset + sTildeOf L.toFinset).card =
      ∑ r₁ ∈ ({0, 1, 2} : Finset ℤ), ∑ r₂ ∈ ({0, 1, 2} : Finset ℤ),
        fastCard (lSliceOf L r₁ r₂) := by
  let S := L.toFinset
  let uSub := S + S
  let u01 := uSub.image (eisensteinMul · (-1, 1)) + uSub
  let uBeta2 := uSub.image (eisensteinMul · (0, -3))
  have hlU : (lUOf L).toFinset = uSub := by simp [lUOf, uSub, S, toFinset_lAdd]
  have hlU01 : (lU01RawOf L).toFinset = u01 := by
    simp [lU01RawOf, u01, ← hlU, toFinset_lAdd, toFinset_map]
  have h01 : sP01Of S + sP01Of S = u01 := by
    calc sP01Of S + sP01Of S = (S.image (eisensteinMul · (-1, 1)) +
          S.image (eisensteinMul · (-1, 1))) + (S + S) := by dsimp [sP01Of]; ac_rfl
      _ = u01 := by dsimp [u01, uSub]; rw [image_eisensteinMul_add]
  have htt : sTildeOf S + sTildeOf S = uBeta2 + u01 := by
    calc sTildeOf S + sTildeOf S = (sBeta2Of S + sBeta2Of S) + (sP01Of S + sP01Of S) := by
          dsimp [sTildeOf]; ac_rfl
      _ = uBeta2 + u01 := by dsimp [sBeta2Of, uBeta2, uSub]; rw [h01, image_eisensteinMul_add]
  let residues : Finset (ℤ × ℤ) := ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)
  have hmem : ∀ p ∈ uBeta2 + u01, (p.1 % 3, p.2 % 3) ∈ residues := fun p _ ↦ by
    have := Int.emod_nonneg p.1 (by omega : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos p.1 (by omega : (0 : ℤ) < 3)
    have := Int.emod_nonneg p.2 (by omega : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos p.2 (by omega : (0 : ℤ) < 3)
    simp only [residues, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]; omega
  have hslice : ∀ r₁ r₂ : ℤ,
      ((uBeta2 + u01).filter fun p ↦ (p.1 % 3, p.2 % 3) = (r₁, r₂)).card =
        fastCard (lSliceOf L r₁ r₂) := fun r₁ r₂ ↦ by
    suffices h : ((uBeta2 + u01).filter fun p ↦ (p.1 % 3, p.2 % 3) = (r₁, r₂)) =
        (lSliceOf L r₁ r₂).toFinset by rw [h, card_toFinset_eq_fastCard]
    have hmod : ∀ q ∈ uBeta2, ∀ p : ℤ × ℤ,
        ((q + p).1 % 3 = r₁ ∧ (q + p).2 % 3 = r₂) ↔ (p.1 % 3 = r₁ ∧ p.2 % 3 = r₂) := by
      intro q hq p; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      have e1 : (c.1 * 0 - c.2 * (-3) + p.1) % 3 = p.1 % 3 := by omega
      have e2 : (c.1 * (-3) + c.2 * 0 - c.2 * (-3) + p.2) % 3 = p.2 % 3 := by omega
      exact ⟨fun ⟨a, b⟩ ↦ ⟨e1 ▸ a, e2 ▸ b⟩, fun ⟨a, b⟩ ↦ ⟨e1.symm ▸ a, e2.symm ▸ b⟩⟩
    have hf : (((lU01RawOf L).filter fun p ↦ decide (p.1 % 3 = r₁ ∧ p.2 % 3 = r₂)).dedup).toFinset =
        u01.filter fun p ↦ p.1 % 3 = r₁ ∧ p.2 % 3 = r₂ := by ext p; simp [← hlU01]
    simp only [lSliceOf, toFinset_lAdd, toFinset_map, hlU, hf]
    ext z; simp only [uBeta2, Finset.mem_filter, Finset.mem_add, Prod.mk.injEq]; constructor
    · rintro ⟨⟨q, hq, p, hp, rfl⟩, hz⟩; exact ⟨q, hq, p, ⟨hp, (hmod q hq p).mp hz⟩, rfl⟩
    · rintro ⟨q, hq, p, ⟨hp, hpr⟩, rfl⟩; exact ⟨⟨q, hq, p, hp, rfl⟩, (hmod q hq p).mpr hpr⟩
  rw [htt, Finset.card_eq_sum_card_fiberwise hmem, Finset.sum_product]
  exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ hslice r₁ r₂

private lemma hsum3_eq (g : ℤ → ℕ) :
    ∑ x ∈ ({0, 1, 2} : Finset ℤ), g x = g 0 + g 1 + g 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; omega

private lemma card_sTilde3_add_self : (sTilde3 + sTilde3).card = 280 := by
  rw [sTilde3, sSub3, card_sTildeOf_add_self]
  simp only [hsum3_eq]
  have c00 : fastCard (lSliceOf lSub3 0 0) = 28 := by decide
  have c01 : fastCard (lSliceOf lSub3 0 1) = 30 := by decide
  have c02 : fastCard (lSliceOf lSub3 0 2) = 34 := by decide
  have c10 : fastCard (lSliceOf lSub3 1 0) = 34 := by decide
  have c11 : fastCard (lSliceOf lSub3 1 1) = 35 := by decide
  have c12 : fastCard (lSliceOf lSub3 1 2) = 30 := by decide
  have c20 : fastCard (lSliceOf lSub3 2 0) = 29 := by decide
  have c21 : fastCard (lSliceOf lSub3 2 1) = 32 := by decide
  have c22 : fastCard (lSliceOf lSub3 2 2) = 28 := by decide
  omega

private lemma card_sTilde3Tab_add_self : (sTilde3Tab + sTilde3Tab).card = 319 := by
  rw [sTilde3Tab, sSub3Tab, card_sTildeOf_add_self]
  simp only [hsum3_eq]
  have c00 : fastCard (lSliceOf lSub3Tab 0 0) = 34 := by decide
  have c01 : fastCard (lSliceOf lSub3Tab 0 1) = 34 := by decide
  have c02 : fastCard (lSliceOf lSub3Tab 0 2) = 41 := by decide
  have c10 : fastCard (lSliceOf lSub3Tab 1 0) = 37 := by decide
  have c11 : fastCard (lSliceOf lSub3Tab 1 1) = 37 := by decide
  have c12 : fastCard (lSliceOf lSub3Tab 1 2) = 30 := by decide
  have c20 : fastCard (lSliceOf lSub3Tab 2 0) = 40 := by decide
  have c21 : fastCard (lSliceOf lSub3Tab 2 1) = 33 := by decide
  have c22 : fastCard (lSliceOf lSub3Tab 2 2) = 33 := by decide
  omega

private lemma lTildeOf_tab_no_two_omega_nil :
    ((lTildeOf lSub3Tab).filter fun p ↦ decide (p.1 % 2 = 0 ∧ (p.2 - 3 * p.1) % 14 = 2)) = [] := by
  decide

private lemma lTildeOf_tab_no_two_omega :
    ∀ p ∈ lTildeOf lSub3Tab, ¬ (p.1 % 2 = 0 ∧ (p.2 - 3 * p.1) % 14 = 2) := by
  intro p hp hbad
  have hmem : p ∈ (lTildeOf lSub3Tab).filter
      fun p ↦ decide (p.1 % 2 = 0 ∧ (p.2 - 3 * p.1) % 14 = 2) :=
    List.mem_filter.mpr ⟨hp, decide_eq_true hbad⟩
  rw [lTildeOf_tab_no_two_omega_nil] at hmem
  exact List.not_mem_nil hmem

/-! ### Sections 7.3.3 & 7.5: Eisenstein Base, Minimal Polynomials, and Eisenstein CNS -/

/-- The primitive cube root of unity `ω = (-1 + i√3) / 2`. -/
noncomputable def eisensteinOmega : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
theorem eisensteinOmega_def : eisensteinOmega = (-1 + Complex.I * Real.sqrt 3) / 2 := rfl

/-- The Eisenstein base `β_E = -1 + ω = (-3 + i√3) / 2`. -/
noncomputable def eisensteinBase : ℂ := -1 + eisensteinOmega
theorem eisensteinBase_def : eisensteinBase = -1 + eisensteinOmega := rfl

/-- Quadratic relation `ω^2 = -1 - ω`. -/
theorem eisensteinOmega_sq : eisensteinOmega ^ 2 = -1 - eisensteinOmega := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hIsq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by rw [mul_pow, Complex.I_sq, hsq3]; ring
  rw [eisensteinOmega_def]; linear_combination (1 / 4 : ℂ) * hIsq

/-- Cube of `eisensteinOmega`: `ω^3 = 1`. -/
theorem eisensteinOmega_pow_three : eisensteinOmega ^ 3 = 1 := by
  calc eisensteinOmega ^ 3 = eisensteinOmega * eisensteinOmega ^ 2 := by ring
    _ = eisensteinOmega * (-1 - eisensteinOmega) := by rw [eisensteinOmega_sq]
    _ = -eisensteinOmega - eisensteinOmega ^ 2 := by ring
    _ = -eisensteinOmega - (-1 - eisensteinOmega) := by rw [eisensteinOmega_sq]
    _ = 1 := by ring

private lemma eisensteinBase_sq : eisensteinBase ^ 2 = -3 * eisensteinOmega := by
  rw [eisensteinBase_def]; linear_combination eisensteinOmega_sq

/-- Cube of the Eisenstein base: `β_E^3 = (ω - 1)^3 = 6ω + 3`. -/
theorem eisensteinBase_pow_three : eisensteinBase ^ 3 = 6 * eisensteinOmega + 3 := by
  calc eisensteinBase ^ 3 = eisensteinBase ^ 2 * eisensteinBase := by ring
    _ = (-3 * eisensteinOmega) * (-1 + eisensteinOmega) := by
      rw [eisensteinBase_sq, eisensteinBase_def]
    _ = 3 * eisensteinOmega - 3 * eisensteinOmega ^ 2 := by ring
    _ = 3 * eisensteinOmega - 3 * (-1 - eisensteinOmega) := by rw [eisensteinOmega_sq]
    _ = 6 * eisensteinOmega + 3 := by ring

private lemma eisensteinOmega_im_ne_zero : eisensteinOmega.im ≠ 0 := by
  have him : eisensteinOmega.im = Real.sqrt 3 / 2 := by simp [eisensteinOmega_def]
  rw [him]; positivity

/-- The minimal polynomial of `eisensteinOmega` over `ℤ` is `X^2 + X + 1`. -/
theorem minpoly_int_eisensteinOmega : minpoly ℤ eisensteinOmega = X ^ 2 + X + 1 := by
  have hroot : eisensteinOmega ^ 2 + (1 : ℤ) * eisensteinOmega + (1 : ℤ) = 0 := by
    rw [eisensteinOmega_sq]; push_cast; ring
  simpa using (minpoly_int_and_isExpanding_of_quadratic_nonreal eisensteinOmega_im_ne_zero hroot).1

private lemma eisensteinBase_quadratic_root :
    eisensteinBase ^ 2 + (3 : ℤ) * eisensteinBase + (3 : ℤ) = 0 := by
  rw [eisensteinBase_sq, eisensteinBase_def]; push_cast; ring

/-- The minimal polynomial of `eisensteinBase` over `ℤ` is `X^2 + 3X + 3`. -/
theorem minpoly_int_eisensteinBase : minpoly ℤ eisensteinBase = X ^ 2 + 3 * X + 3 := by
  have him : eisensteinBase.im ≠ 0 := by
    simpa [eisensteinBase_def] using eisensteinOmega_im_ne_zero
  simpa using (minpoly_int_and_isExpanding_of_quadratic_nonreal him eisensteinBase_quadratic_root).1

/-- The Eisenstein base `β_E = -1 + ω` is an expanding algebraic integer (`|β_E| = √3 > 1`). -/
theorem isExpanding_eisensteinBase : IsExpanding eisensteinBase :=
  (minpoly_int_and_isExpanding_of_quadratic_nonreal
    (by simpa [eisensteinBase_def] using eisensteinOmega_im_ne_zero)
    eisensteinBase_quadratic_root).2 (by omega)

/-- Absolute constant term `|(minpoly ℤ eisensteinBase)(0)| = 3` (algebraic norm of `β_E`). -/
theorem natAbs_eval_zero_minpoly_eisensteinBase :
    ((minpoly ℤ eisensteinBase).eval 0).natAbs = 3 := by
  rw [minpoly_int_eisensteinBase]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  decide

/-- Absolute evaluation `|(minpoly ℤ eisensteinBase)(1)| = 7`. -/
theorem natAbs_eval_one_minpoly_eisensteinBase :
    ((minpoly ℤ eisensteinBase).eval 1).natAbs = 7 := by
  rw [minpoly_int_eisensteinBase]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  decide

/-- Minimal `1`-block alphabet bound `max |m(0)| |m(1)| = 7` for `eisensteinBase`. -/
theorem max_eval_minpoly_eisensteinBase :
    max ((minpoly ℤ eisensteinBase).eval 0).natAbs ((minpoly ℤ eisensteinBase).eval 1).natAbs =
      7 := by
  rw [natAbs_eval_zero_minpoly_eisensteinBase, natAbs_eval_one_minpoly_eisensteinBase]; decide

private noncomputable def eisensteinEmb : ℤ × ℤ ↪ ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * eisensteinOmega
  inj' p q h := by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_add,
      zero_mul, add_zero] at him
    have h2 : p.2 = q.2 := Int.cast_injective (mul_right_cancel₀ eisensteinOmega_im_ne_zero him)
    have h1 : (p.1 : ℂ) = (q.1 : ℂ) := add_right_cancel (by dsimp at h; rwa [h2] at h)
    exact Prod.ext (Int.cast_injective h1) h2

private lemma eisensteinEmb_apply (p : ℤ × ℤ) :
    eisensteinEmb p = (p.1 : ℂ) + (p.2 : ℂ) * eisensteinOmega := rfl
private lemma eisensteinEmb_add (p q : ℤ × ℤ) :
    eisensteinEmb (p + q) = eisensteinEmb p + eisensteinEmb q := by
  simp only [eisensteinEmb_apply, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
private lemma eisensteinEmb_mul (p q : ℤ × ℤ) :
    eisensteinEmb (eisensteinMul p q) = eisensteinEmb p * eisensteinEmb q := by
  simp only [eisensteinEmb_apply, eisensteinMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -((p.2 : ℂ) * (q.2 : ℂ)) * eisensteinOmega_sq
private lemma eisensteinEmb_pow (p : ℤ × ℤ) (n : ℕ) :
    eisensteinEmb (eisensteinPow p n) = eisensteinEmb p ^ n := by
  induction n with
  | zero => simp [eisensteinPow, eisensteinEmb_apply]
  | succ n ih => rw [eisensteinPow, eisensteinEmb_mul, ih, pow_succ']

/-- `ℤ[eisensteinBase]` coincides with the Eisenstein integer subalgebra `ℤ[eisensteinOmega]`. -/
theorem adjoin_int_eisensteinBase_eq_adjoin_omega :
    Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ) = Algebra.adjoin ℤ ({eisensteinOmega} : Set ℂ) := by
  refine le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_))
  · rw [eisensteinBase_def]
    exact Subalgebra.add_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _))
      (Algebra.self_mem_adjoin_singleton ℤ eisensteinOmega)
  · rw [show eisensteinOmega = eisensteinBase + 1 by rw [eisensteinBase_def]; ring]
    exact Subalgebra.add_mem _ (Algebra.self_mem_adjoin_singleton ℤ eisensteinBase)
      (Subalgebra.one_mem _)

private def eisensteinStep (p : ℤ × ℤ) : ℤ × ℤ :=
  let d := (p.1 + p.2) % 3
  let q₂ := -((p.1 + p.2 - d) / 3)
  (p.2 + 2 * q₂, q₂)

private lemma eisensteinStep_box_terminates :
    ∀ a ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ), ∀ b ∈ ([-2, -1, 0, 1, 2] : List ℤ),
      eisensteinStep^[6] (a, b) = (0, 0) := by decide

private lemma mem_adjoin_eisensteinBase_iff (x : ℂ) :
    x ∈ Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ) ↔ ∃ p : ℤ × ℤ, eisensteinEmb p = x := by
  constructor
  · intro hx
    let S : Subalgebra ℤ ℂ :=
      { carrier := {z | ∃ p : ℤ × ℤ, eisensteinEmb p = z}
        mul_mem' := by
          rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨eisensteinMul p q, eisensteinEmb_mul p q⟩
        one_mem' := ⟨(1, 0), by simp [eisensteinEmb_apply]⟩
        add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, eisensteinEmb_add p q⟩
        zero_mem' := ⟨(0, 0), by simp [eisensteinEmb_apply]⟩
        algebraMap_mem' := fun n ↦ ⟨(n, 0), by simp [eisensteinEmb_apply]⟩ }
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      (show eisensteinBase ∈ S from ⟨(-1, 1), by simp [eisensteinEmb_apply, eisensteinBase_def]⟩))
      hx
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [adjoin_int_eisensteinBase_eq_adjoin_omega, eisensteinEmb_apply]
    let R := Algebra.adjoin ℤ ({eisensteinOmega} : Set ℂ)
    exact R.add_mem (R.intCast_mem a)
      (R.mul_mem (R.intCast_mem b) (Algebra.self_mem_adjoin_singleton ℤ eisensteinOmega))

/-- The Eisenstein base `β_E = -1 + ω` forms a Canonical Number System on `{0, 1, 2}`. -/
theorem isCanonicalNumberSystem_eisensteinBase : IsCanonicalNumberSystem eisensteinBase := by
  let digit : ℤ × ℤ → ℕ := fun p ↦ ((p.1 + p.2) % 3).toNat
  have hN := natAbs_eval_zero_minpoly_eisensteinBase
  have hβ_emb : eisensteinBase = eisensteinEmb (-1, 1) := by
    simp [eisensteinEmb_apply, eisensteinBase_def]
  have hsurj : ∀ x ∈ Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ),
      ∃ p : ℤ × ℤ, eisensteinEmb p = x := fun x hx ↦ (mem_adjoin_eisensteinBase_iff x).mp hx
  have hdiv_coord : ∀ p : ℤ × ℤ,
      p.1 - ((p.1 + p.2) % 3) = -(eisensteinStep p).1 - (eisensteinStep p).2 ∧
        p.2 = (eisensteinStep p).1 - 2 * (eisensteinStep p).2 := fun p ↦ by
    dsimp only [eisensteinStep]; omega
  have hterm : ∀ p : ℤ × ℤ, ∃ m : ℕ, eisensteinStep^[m] p = (0, 0) := by
    let normZ : ℤ × ℤ → ℤ := fun p ↦ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2
    have hnorm_nn : ∀ p : ℤ × ℤ, 0 ≤ normZ p := fun p ↦ by
      have : 0 ≤ (2 * p.1 - p.2) ^ 2 + 3 * p.2 ^ 2 := by positivity
      dsimp only [normZ]; nlinarith
    let normE : ℤ × ℤ → ℕ := fun p ↦ (normZ p).toNat
    suffices h : ∀ n : ℕ, ∀ p : ℤ × ℤ, normE p ≤ n → ∃ m : ℕ, eisensteinStep^[m] p = (0, 0) from
      fun p ↦ h (normE p) p le_rfl
    intro n; induction n with
    | zero =>
      intro p hp; refine ⟨0, ?_⟩; have h0 : normZ p ≤ 0 := Int.toNat_le.mp hp
      have hsq0 : (2 * p.1 - p.2) ^ 2 + 3 * p.2 ^ 2 ≤ 0 := by dsimp only [normZ] at h0; nlinarith
      have hb0 : p.2 = 0 := by nlinarith
      dsimp only [Function.iterate_zero_apply]; exact Prod.ext (by rw [hb0] at hsq0; nlinarith) hb0
    | succ n ih =>
      intro p hp
      by_cases hbox : -3 ≤ p.1 ∧ p.1 ≤ 3 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2
      · have ha : p.1 ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hb : p.2 ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        exact ⟨6, eisensteinStep_box_terminates p.1 ha p.2 hb⟩
      · obtain ⟨hc1, hc2⟩ := hdiv_coord p
        let d := (p.1 + p.2) % 3
        have hd_bounds : 0 ≤ d ∧ d ≤ 2 := ⟨Int.emod_nonneg _ (by omega : (3 : ℤ) ≠ 0),
          by have := Int.emod_lt_of_pos (p.1 + p.2) (by omega : (0 : ℤ) < 3); dsimp [d]; omega⟩
        have hstep_norm : 3 * normZ (eisensteinStep p) =
            (p.1 - d) ^ 2 - (p.1 - d) * p.2 + p.2 ^ 2 := by
          dsimp only [normZ, d] at hc1 ⊢; rw [hc1, hc2]; ring
        have hdiff : 2 * (3 * normZ p - 3 * normZ (eisensteinStep p)) =
            (2 * p.1 - p.2 + d) ^ 2 + 3 * p.2 ^ 2 - 3 * d ^ 2 := by
          rw [hstep_norm]; dsimp only [normZ]; ring
        have hgt : 3 * d ^ 2 < (2 * p.1 - p.2 + d) ^ 2 + 3 * p.2 ^ 2 := by
          by_contra hle
          have hd12 : 3 * d ^ 2 ≤ 12 := by nlinarith
          have hb_bd : -2 ≤ p.2 ∧ p.2 ≤ 2 := ⟨by nlinarith, by nlinarith⟩
          have hlin_bd : -3 ≤ 2 * p.1 - p.2 + d ∧ 2 * p.1 - p.2 + d ≤ 3 :=
            ⟨by nlinarith, by nlinarith⟩
          exact hbox ⟨by omega, by omega, hb_bd.1, hb_bd.2⟩
        have hlt_int : normZ (eisensteinStep p) < normZ p := by linarith
        have hlt_nat : normE (eisensteinStep p) < normE p := by
          dsimp only [normE]; have := hnorm_nn (eisensteinStep p); have := hnorm_nn p; omega
        obtain ⟨m, hm⟩ := ih (eisensteinStep p) (by omega)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  refine isCanonicalNumberSystem_of_radixStep eisensteinEmb (0, 0) digit eisensteinStep
    isExpanding_eisensteinBase.isIntegral isExpanding_eisensteinBase.ne_zero (by rw [hN]; omega)
    (by simp [eisensteinEmb_apply]) (by decide) hsurj (fun p ↦ ?_) (fun p ↦ ?_)
    (fun {d₁ d₂ q₁ q₂} hd₁ hd₂ heq ↦ ?_) hterm
  · rw [hN, ← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.emod_lt_of_pos _ (by omega)
  · have hd_emb : ((digit p : ℕ) : ℂ) = eisensteinEmb ((p.1 + p.2) % 3, 0) := by
      simp only [digit, eisensteinEmb_apply, Int.cast_zero, zero_mul, add_zero]
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [hd_emb, hβ_emb, ← eisensteinEmb_mul, ← eisensteinEmb_add]
    exact congrArg eisensteinEmb (Prod.ext (by dsimp [eisensteinMul, eisensteinStep]; omega)
      (by dsimp [eisensteinMul, eisensteinStep]; omega))
  · rw [hN] at hd₁ hd₂
    have h1 : ((d₁ : ℕ) : ℂ) + eisensteinBase * eisensteinEmb q₁ =
        eisensteinEmb ((d₁ : ℤ), 0) + eisensteinEmb (-1, 1) * eisensteinEmb q₁ := by
      simp [eisensteinEmb_apply, hβ_emb]
    have h2 : ((d₂ : ℕ) : ℂ) + eisensteinBase * eisensteinEmb q₂ =
        eisensteinEmb ((d₂ : ℤ), 0) + eisensteinEmb (-1, 1) * eisensteinEmb q₂ := by
      simp [eisensteinEmb_apply, hβ_emb]
    rw [h1, h2, ← eisensteinEmb_mul, ← eisensteinEmb_mul, ← eisensteinEmb_add,
      ← eisensteinEmb_add] at heq
    have hinj := eisensteinEmb.injective heq
    have hc1 := congrArg Prod.fst hinj; have hc2 := congrArg Prod.snd hinj
    dsimp only [Prod.fst_add, Prod.snd_add, eisensteinMul] at hc1 hc2; omega

/-- Block parallel addition in `eisensteinBase` is possible on the symmetric consecutive integer
alphabet `Int.cast '' Set.Icc (-2) 2`. -/
theorem eisensteinBase_exists_allowsKBlockParallelAddition_intIcc_symm :
    ∃ k : ℕ, AllowsKBlockParallelAddition eisensteinBase (((↑) : ℤ → ℂ) '' Set.Icc (-2) 2) k := by
  have h := isCanonicalNumberSystem_eisensteinBase.exists_allowsKBlockParallelAddition.2
  have h1 : -(((minpoly ℤ eisensteinBase).eval 0).natAbs : ℤ) + 1 = -2 := by
    rw [natAbs_eval_zero_minpoly_eisensteinBase]; norm_num
  have h2 : (((minpoly ℤ eisensteinBase).eval 0).natAbs : ℤ) - 1 = 2 := by
    rw [natAbs_eval_zero_minpoly_eisensteinBase]; norm_num
  simpa only [h1, h2] using h

/-- Block parallel addition in `eisensteinBase` is possible on the `5`-digit symmetric integer
alphabet `{-2, -1, 0, 1, 2}`. -/
theorem eisensteinBase_exists_allowsKBlockParallelAddition_symm :
    ∃ k : ℕ, AllowsKBlockParallelAddition eisensteinBase {(-2 : ℂ), -1, 0, 1, 2} k := by
  have hset : (((↑) : ℤ → ℂ) '' Set.Icc (-2) 2) = {(-2 : ℂ), -1, 0, 1, 2} := by
    rw [← Finset.coe_Icc, show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} by decide]
    simp [Set.image_insert_eq]
  rw [← hset]
  exact eisensteinBase_exists_allowsKBlockParallelAddition_intIcc_symm

/-- Block parallel addition in `eisensteinBase` is possible on the nonnegative consecutive integer
alphabet `Int.cast '' Set.Icc 0 4`. -/
theorem eisensteinBase_exists_allowsKBlockParallelAddition_intIcc_nonneg :
    ∃ k : ℕ, AllowsKBlockParallelAddition eisensteinBase (((↑) : ℤ → ℂ) '' Set.Icc 0 4) k := by
  have h := isCanonicalNumberSystem_eisensteinBase.exists_allowsKBlockParallelAddition.1
  have h1 : 2 * (((minpoly ℤ eisensteinBase).eval 0).natAbs : ℤ) - 2 = 4 := by
    rw [natAbs_eval_zero_minpoly_eisensteinBase]; norm_num
  simpa only [h1] using h

/-- Block parallel addition in `eisensteinBase` is possible on the `5`-digit nonnegative integer
alphabet `{0, 1, 2, 3, 4}`. -/
theorem eisensteinBase_exists_allowsKBlockParallelAddition_nonneg :
    ∃ k : ℕ, AllowsKBlockParallelAddition eisensteinBase {(0 : ℂ), 1, 2, 3, 4} k := by
  have hset : (((↑) : ℤ → ℂ) '' Set.Icc 0 4) = {(0 : ℂ), 1, 2, 3, 4} := by
    rw [← Finset.coe_Icc, show Finset.Icc (0 : ℤ) 4 = {0, 1, 2, 3, 4} by decide]
    simp [Set.image_insert_eq]
  rw [← hset]
  exact eisensteinBase_exists_allowsKBlockParallelAddition_intIcc_nonneg

/-! ### Section 7.5: Eisenstein `1`-Block and `3`-Block Alphabets and Symmetries -/

private lemma map_eisensteinEmb_add (S T : Finset (ℤ × ℤ)) :
    (S + T).map eisensteinEmb = S.map eisensteinEmb + T.map eisensteinEmb := by
  ext z; simp only [Finset.mem_map, Finset.mem_add]; constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨eisensteinEmb p, ⟨p, hp, rfl⟩, eisensteinEmb q, ⟨q, hq, rfl⟩,
      (eisensteinEmb_add p q).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨p + q, ⟨p, hp, q, hq, rfl⟩, eisensteinEmb_add p q⟩

private lemma map_eisensteinEmb_mul (S T : Finset (ℤ × ℤ)) :
    (finsetEisensteinMul S T).map eisensteinEmb = S.map eisensteinEmb * T.map eisensteinEmb := by
  ext z; simp only [finsetEisensteinMul, Finset.mem_map, Finset.mem_image, Finset.mem_product,
    Finset.mem_mul]; constructor
  · rintro ⟨_, ⟨pq, ⟨hp, hq⟩, rfl⟩, rfl⟩
    exact ⟨eisensteinEmb pq.1, ⟨pq.1, hp, rfl⟩, eisensteinEmb pq.2, ⟨pq.2, hq, rfl⟩,
      (eisensteinEmb_mul pq.1 pq.2).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨eisensteinMul p q, ⟨(p, q), ⟨hp, hq⟩, rfl⟩, eisensteinEmb_mul p q⟩

/-- The `7`-element minimal-size complex Eisenstein alphabet `{0, ±1, ±ω, ±ω^2}`. -/
noncomputable def eisensteinAlphabet : Finset ℂ :=
  {0, 1, -1, eisensteinOmega, -eisensteinOmega, eisensteinOmega ^ 2, -(eisensteinOmega ^ 2)}
theorem eisensteinAlphabet_def : eisensteinAlphabet =
    {0, 1, -1, eisensteinOmega, -eisensteinOmega, eisensteinOmega ^ 2, -(eisensteinOmega ^ 2)} :=
  rfl

/-- The `6`-element group of Eisenstein sixth-root-of-unity rotations `{±1, ±ω, ±ω^2}`. -/
noncomputable def eisensteinRotations : Finset ℂ :=
  {1, -1, eisensteinOmega, -eisensteinOmega, eisensteinOmega ^ 2, -(eisensteinOmega ^ 2)}
theorem eisensteinRotations_def : eisensteinRotations =
    {1, -1, eisensteinOmega, -eisensteinOmega, eisensteinOmega ^ 2, -(eisensteinOmega ^ 2)} := rfl

private lemma map_sAE_eq : sAE.map eisensteinEmb = eisensteinAlphabet := by
  simp only [sAE, eisensteinAlphabet_def, Finset.map_insert, Finset.map_singleton,
    eisensteinEmb_apply, eisensteinOmega_sq]; norm_num; ring_nf

private lemma map_sRot_eq : sRot.map eisensteinEmb = eisensteinRotations := by
  simp only [sRot, eisensteinRotations_def, Finset.map_insert, Finset.map_singleton,
    eisensteinEmb_apply, eisensteinOmega_sq]; norm_num; ring_nf

private lemma map_sOrbitReps_eq :
    sOrbitReps.map eisensteinEmb = ({0, 1, 2, 1 - eisensteinOmega ^ 2} : Finset ℂ) := by
  simp only [sOrbitReps, Finset.map_insert, Finset.map_singleton, eisensteinEmb_apply,
    eisensteinOmega_sq]; norm_num; ring_nf

/-- `eisensteinAlphabet` has cardinality `7`. -/
theorem card_eisensteinAlphabet : eisensteinAlphabet.card = 7 := by
  rw [← map_sAE_eq, Finset.card_map]; exact card_sAE

/-- `eisensteinRotations` has cardinality `6`. -/
theorem card_eisensteinRotations : eisensteinRotations.card = 6 := by
  rw [← map_sRot_eq, Finset.card_map]; exact card_sRot

/-- `eisensteinAlphabet` is centrally symmetric: `-A_E = A_E`. -/
theorem neg_eisensteinAlphabet : -(eisensteinAlphabet : Set ℂ) = eisensteinAlphabet := by
  have hcl : ∀ y ∈ (eisensteinAlphabet : Set ℂ), -y ∈ (eisensteinAlphabet : Set ℂ) := by
    simp only [eisensteinAlphabet_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  exact Set.Subset.antisymm (fun x hx ↦ by simpa using hcl (-x) hx) fun x hx ↦ hcl x hx

/-- `eisensteinAlphabet` is closed under multiplication: `A_E * A_E = A_E`. -/
theorem eisensteinAlphabet_mul_self :
    (eisensteinAlphabet : Set ℂ) * (eisensteinAlphabet : Set ℂ) = eisensteinAlphabet := by
  have hfin : eisensteinAlphabet * eisensteinAlphabet = eisensteinAlphabet := by
    rw [← map_sAE_eq, ← map_eisensteinEmb_mul, sAE_mul_sAE]
  exact_mod_cast hfin

/-- `eisensteinAlphabet` covers all congruence classes modulo `eisensteinBase` and modulo
`eisensteinBase - 1` in `ℤ[eisensteinBase]`. -/
theorem coversMod_eisensteinAlphabet :
    CoversMod eisensteinBase (Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ)).toSubring
      (eisensteinAlphabet : Set ℂ) ∧
    CoversMod (eisensteinBase - 1) (Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ)).toSubring
      (eisensteinAlphabet : Set ℂ) := by
  have hmemA : ∀ c ∈ sAE, eisensteinEmb c ∈ (eisensteinAlphabet : Set ℂ) := fun c hc ↦ by
    rw [← map_sAE_eq]; exact Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hc)
  constructor
  · intro x hx; obtain ⟨⟨a, b⟩, rfl⟩ := (mem_adjoin_eisensteinBase_iff x).mp hx
    let c : ℤ × ℤ :=
      if (a + b) % 3 = 0 then (0, 0) else if (a + b) % 3 = 1 then (1, 0) else (-1, 0)
    let v : ℤ := -((a - c.1) + (b - c.2)) / 3; let u : ℤ := (b - c.2) + 2 * v
    refine ⟨eisensteinEmb c, hmemA c (by dsimp [c]; split_ifs <;> decide), eisensteinEmb (u, v),
      (mem_adjoin_eisensteinBase_iff _).mpr ⟨(u, v), rfl⟩, ?_⟩
    have hdiv : ((a - c.1) + (b - c.2)) % 3 = 0 := by dsimp [c]; split_ifs <;> omega
    rw [show eisensteinBase = eisensteinEmb (-1, 1) by
        simp [eisensteinEmb_apply, eisensteinBase_def],
      ← eisensteinEmb_mul, ← eisensteinEmb_add]
    exact congrArg eisensteinEmb (Prod.ext (by dsimp [eisensteinMul, u, v]; omega)
      (by dsimp [eisensteinMul, u]; omega))
  · intro x hx; obtain ⟨⟨a, b⟩, rfl⟩ := (mem_adjoin_eisensteinBase_iff x).mp hx
    let m := (a + 2 * b) % 7
    let c : ℤ × ℤ := if m = 0 then (0, 0) else if m = 1 then (1, 0) else if m = 2 then (0, 1)
      else if m = 3 then (1, 1) else if m = 4 then (-1, -1)
      else if m = 5 then (0, -1) else (-1, 0)
    let v : ℤ := -((a - c.1) + 2 * (b - c.2)) / 7; let u : ℤ := (b - c.2) + 3 * v
    refine ⟨eisensteinEmb c, hmemA c (by dsimp [c]; split_ifs <;> decide), eisensteinEmb (u, v),
      (mem_adjoin_eisensteinBase_iff _).mpr ⟨(u, v), rfl⟩, ?_⟩
    have hdiv : ((a - c.1) + 2 * (b - c.2)) % 7 = 0 := by dsimp [c, m]; split_ifs <;> omega
    rw [show eisensteinBase - 1 = eisensteinEmb (-2, 1) by
        simp [eisensteinEmb_apply, eisensteinBase_def]; ring,
      ← eisensteinEmb_mul, ← eisensteinEmb_add]
    exact congrArg eisensteinEmb (Prod.ext (by dsimp [eisensteinMul, u, v]; omega)
      (by dsimp [eisensteinMul, u]; omega))

/-- Six-fold rotational invariance of `eisensteinAlphabet`: `ρ • A_E = A_E` for every
`ρ ∈ eisensteinRotations`. -/
theorem smul_eisensteinAlphabet {ρ : ℂ} (hρ : ρ ∈ eisensteinRotations) :
    ρ • (eisensteinAlphabet : Set ℂ) = eisensteinAlphabet := by
  have hsub : ∀ μ ∈ eisensteinRotations,
      μ • (eisensteinAlphabet : Set ℂ) ⊆ (eisensteinAlphabet : Set ℂ) := by
    intro μ hμ _ ⟨x, hx, heq⟩; rw [← heq]; dsimp only [smul_eq_mul]
    have hμA : μ ∈ (eisensteinAlphabet : Set ℂ) := by
      simp only [eisensteinRotations_def, Finset.mem_insert, Finset.mem_singleton] at hμ
      rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [eisensteinAlphabet_def]
    rw [← eisensteinAlphabet_mul_self]; exact Set.mul_mem_mul hμA hx
  rw [← map_sRot_eq, Finset.mem_map] at hρ; obtain ⟨p, hp, rfl⟩ := hρ
  obtain ⟨hp6, hp5⟩ := sRot_pow_six_and_five p hp
  have hρ6 : eisensteinEmb p ^ 6 = 1 := by
    rw [← eisensteinEmb_pow, hp6]; simp [eisensteinEmb_apply]
  have hρ5 : eisensteinEmb p ^ 5 ∈ eisensteinRotations := by
    rw [← eisensteinEmb_pow, ← map_sRot_eq]; exact Finset.mem_map_of_mem _ hp5
  have hρ0 : eisensteinEmb p ∈ eisensteinRotations := by
    rw [← map_sRot_eq]; exact Finset.mem_map_of_mem _ hp
  refine Set.Subset.antisymm (hsub _ hρ0) fun x hx ↦
    ⟨eisensteinEmb p ^ 5 * x, hsub _ hρ5 (Set.smul_mem_smul_set hx), ?_⟩
  dsimp only [smul_eq_mul]
  calc eisensteinEmb p * (eisensteinEmb p ^ 5 * x) = eisensteinEmb p ^ 6 * x := by ring
    _ = x := by rw [hρ6, one_mul]

/-- Six-fold rotational invariance of `A_E + A_E`. -/
theorem smul_eisensteinAlphabet_add_self {ρ : ℂ} (hρ : ρ ∈ eisensteinRotations) :
    ρ • ((eisensteinAlphabet : Set ℂ) + (eisensteinAlphabet : Set ℂ)) =
      (eisensteinAlphabet : Set ℂ) + (eisensteinAlphabet : Set ℂ) := by
  rw [smul_add, smul_eisensteinAlphabet hρ]

/-- The summed input alphabet `eisensteinAlphabet + eisensteinAlphabet` has cardinality `19`. -/
theorem card_eisensteinAlphabet_add_self :
    (eisensteinAlphabet + eisensteinAlphabet).card = 19 := by
  rw [← map_sAE_eq, ← map_eisensteinEmb_add, Finset.card_map]; exact card_sAE_add_self

/-- Orbit decomposition of `A_E + A_E` into `6`-fold rotations of `{0, 1, 2, 1 - ω^2}`. -/
theorem eisensteinRotations_mul_orbitReps :
    eisensteinRotations * ({0, 1, 2, 1 - eisensteinOmega ^ 2} : Finset ℂ) =
      eisensteinAlphabet + eisensteinAlphabet := by
  rw [← map_sRot_eq, ← map_sOrbitReps_eq, ← map_eisensteinEmb_mul, ← map_sAE_eq,
    ← map_eisensteinEmb_add, sRot_mul_sOrbitReps]

/-- Rotational equivariance of `localConversionOfWeight` in base `eisensteinBase`: if the weight
function `q` is `eisensteinRotations`-equivariant, then so is the induced local conversion. -/
theorem localConversionOfWeight_eisenstein_smul {r : ℕ} {q : (Fin r → ℂ) → ℂ}
    (hq : ∀ ρ ∈ eisensteinRotations, ∀ u, q (ρ • u) = ρ * q u) {ρ : ℂ}
    (hρ : ρ ∈ eisensteinRotations) (w : ℤ → ℂ) (j : ℤ) :
    localConversionOfWeight eisensteinBase r q (ρ • w) j =
      ρ * localConversionOfWeight eisensteinBase r q w j := by
  simp only [localConversionOfWeight_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (fun i : Fin r ↦ ρ * w (j - 1 - i.1)) = ρ • fun i : Fin r ↦ w (j - 1 - i.1) := rfl
  have h2 : (fun i : Fin r ↦ ρ * w (j - i.1)) = ρ • fun i : Fin r ↦ w (j - i.1) := rfl
  rw [h1, h2, hq ρ hρ, hq ρ hρ]; ring

/-- Five-digit subset `{0, 1, ω, -ω, -ω^2} ⊂ A_E` used for `3`-block parallel addition. -/
noncomputable def eisenstein3BlockSub : Finset ℂ :=
  {0, 1, eisensteinOmega, -eisensteinOmega, -(eisensteinOmega ^ 2)}
theorem eisenstein3BlockSub_def :
    eisenstein3BlockSub = {0, 1, eisensteinOmega, -eisensteinOmega, -(eisensteinOmega ^ 2)} := rfl

/-- The `3`-block Eisenstein alphabet `{a₂ β_E^2 + a₁ β_E + a₀ | a_i ∈ eisenstein3BlockSub}`. -/
noncomputable def eisenstein3BlockTilde : Finset ℂ :=
  ((eisenstein3BlockSub ×ˢ eisenstein3BlockSub) ×ˢ eisenstein3BlockSub).image
    fun p ↦ p.1.1 * eisensteinBase ^ 2 + p.1.2 * eisensteinBase + p.2
theorem eisenstein3BlockTilde_def :
    eisenstein3BlockTilde =
      ((eisenstein3BlockSub ×ˢ eisenstein3BlockSub) ×ˢ eisenstein3BlockSub).image
        fun p ↦ p.1.1 * eisensteinBase ^ 2 + p.1.2 * eisensteinBase + p.2 := rfl

private lemma map_sSub3_eq : sSub3.map eisensteinEmb = eisenstein3BlockSub := by
  have hs : sSub3 = {(0, 0), (1, 0), (0, 1), (0, -1), (1, 1)} := by decide
  simp only [hs, eisenstein3BlockSub_def, Finset.map_insert, Finset.map_singleton,
    eisensteinEmb_apply, eisensteinOmega_sq]; norm_num; ring_nf

private lemma map_sTildeOf_eq {S : Finset (ℤ × ℤ)} {A : Finset ℂ}
    (hA : S.map eisensteinEmb = A) :
    (sTildeOf S).map eisensteinEmb =
      ((A ×ˢ A) ×ˢ A).image fun p ↦ p.1.1 * eisensteinBase ^ 2 + p.1.2 * eisensteinBase + p.2 := by
  have hβ1 : eisensteinEmb (-1, 1) = eisensteinBase := by
    simp [eisensteinEmb_apply, eisensteinBase_def]
  have hβ2 : eisensteinEmb (0, -3) = eisensteinBase ^ 2 := by
    rw [eisensteinBase_sq]; simp [eisensteinEmb_apply]
  ext z
  simp only [sTildeOf, sBeta2Of, sP01Of, ← hA, map_eisensteinEmb_add, Finset.mem_add,
    Finset.mem_image, Finset.mem_product, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨p₂, h₂, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨p₁, h₁, rfl⟩, rfl⟩,
      _, ⟨p₀, h₀, rfl⟩, rfl⟩, rfl⟩
    refine ⟨((eisensteinEmb p₂, eisensteinEmb p₁), eisensteinEmb p₀),
      ⟨⟨⟨p₂, h₂, rfl⟩, ⟨p₁, h₁, rfl⟩⟩, ⟨p₀, h₀, rfl⟩⟩, ?_⟩
    dsimp only; rw [eisensteinEmb_mul, eisensteinEmb_mul, hβ1, hβ2, add_assoc]
  · rintro ⟨⟨⟨_, _⟩, _⟩, ⟨⟨⟨p₂, h₂, rfl⟩, ⟨p₁, h₁, rfl⟩⟩, ⟨p₀, h₀, rfl⟩⟩, rfl⟩
    refine ⟨eisensteinEmb (eisensteinMul p₂ (0, -3)), ⟨_, ⟨p₂, h₂, rfl⟩, rfl⟩,
      eisensteinEmb (eisensteinMul p₁ (-1, 1)) + eisensteinEmb p₀,
      ⟨_, ⟨_, ⟨p₁, h₁, rfl⟩, rfl⟩, _, ⟨p₀, h₀, rfl⟩, rfl⟩, ?_⟩
    dsimp only; rw [eisensteinEmb_mul, eisensteinEmb_mul, hβ1, hβ2, add_assoc]

private lemma coe_tilde3_eq (A : Finset ℂ) :
    ((((A ×ˢ A) ×ˢ A).image
        fun p ↦ p.1.1 * eisensteinBase ^ 2 + p.1.2 * eisensteinBase + p.2 : Finset ℂ) : Set ℂ) =
      kBlockAlphabet eisensteinBase (A : Set ℂ) 3 := by
  ext x; simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
    mem_kBlockAlphabet_iff, Prod.exists]
  exact ⟨fun ⟨a₂, a₁, a₀, ⟨⟨ha₂, ha₁⟩, ha₀⟩, hx⟩ ↦
      ⟨fun j ↦ if j = 0 then a₀ else if j = 1 then a₁ else a₂,
        fun j hj ↦ by interval_cases j <;> simp [ha₀, ha₁, ha₂],
        by simp [Finset.sum_range_succ, ← hx]; ring⟩,
    fun ⟨a, ha, hx⟩ ↦ ⟨a 2, a 1, a 0, ⟨⟨ha 2 (by omega), ha 1 (by omega)⟩, ha 0 (by omega)⟩,
      by simp [Finset.sum_range_succ, hx]; ring⟩⟩

/-- Coercing `eisenstein3BlockTilde` to `Set ℂ` yields `kBlockAlphabet eisensteinBase A_{E3} 3`. -/
theorem coe_eisenstein3BlockTilde :
    (eisenstein3BlockTilde : Set ℂ) =
      kBlockAlphabet eisensteinBase (eisenstein3BlockSub : Set ℂ) 3 :=
  coe_tilde3_eq eisenstein3BlockSub

/-- `eisenstein3BlockSub` has cardinality `5`. -/
theorem card_eisenstein3BlockSub : eisenstein3BlockSub.card = 5 := by
  rw [← map_sSub3_eq, Finset.card_map]; exact card_sSub3

/-- The `3`-block Eisenstein alphabet `eisenstein3BlockTilde` has cardinality `72`. -/
theorem card_eisenstein3BlockTilde : eisenstein3BlockTilde.card = 72 := by
  rw [eisenstein3BlockTilde_def, ← map_sTildeOf_eq map_sSub3_eq, Finset.card_map]
  exact card_sTilde3

/-- Cardinality of `kBlockAlphabet eisensteinBase (eisenstein3BlockSub : Set ℂ) 3` as `Nat.card`. -/
theorem natCard_eisensteinThreeBlockAlphabet :
    Nat.card (kBlockAlphabet eisensteinBase (eisenstein3BlockSub : Set ℂ) 3) = 72 := by
  rw [← coe_eisenstein3BlockTilde, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    card_eisenstein3BlockTilde]

/-- The summed `3`-block input alphabet `eisenstein3BlockTilde + eisenstein3BlockTilde` has
cardinality `280`. -/
theorem card_eisenstein3BlockTilde_add_self :
    (eisenstein3BlockTilde + eisenstein3BlockTilde).card = 280 := by
  rw [eisenstein3BlockTilde_def, ← map_sTildeOf_eq map_sSub3_eq, ← map_eisensteinEmb_add,
    Finset.card_map]
  exact card_sTilde3_add_self

/-- Disproof for Table 6's `β = 1 - ω`: `(1 - ω)^2 + 3(1 - ω) + 3 = 6 - 6ω ≠ 0`. -/
theorem one_sub_eisensteinOmega_eval_minpoly_ne_zero :
    (1 - eisensteinOmega) ^ 2 + 3 * (1 - eisensteinOmega) + 3 ≠ 0 := by
  intro h
  have heq : 6 - 6 * eisensteinOmega = 0 := by linear_combination h - eisensteinOmega_sq
  have him : eisensteinOmega.im = 0 := by
    have h' := congrArg Complex.im heq
    rw [Complex.sub_im, Complex.mul_im, Complex.im_ofNat, Complex.re_ofNat, Complex.zero_im] at h'
    linarith
  exact eisensteinOmega_im_ne_zero him

/-- The integer minimal polynomial of `1 - ω` is `X^2 - 3X + 3`, distinct from `X^2 + 3X + 3`. -/
theorem minpoly_int_one_sub_eisensteinOmega :
    minpoly ℤ (1 - eisensteinOmega) = X ^ 2 - 3 * X + 3 := by
  have him : (1 - eisensteinOmega).im ≠ 0 := by simpa using eisensteinOmega_im_ne_zero
  have hroot : (1 - eisensteinOmega) ^ 2 + (-3 : ℤ) * (1 - eisensteinOmega) + (3 : ℤ) = 0 := by
    push_cast; linear_combination eisensteinOmega_sq
  simpa [sub_eq_add_neg, add_assoc] using
    (minpoly_int_and_isExpanding_of_quadratic_nonreal him hroot).1

/-- Five-digit subset `{0, 1, ω, -ω, ω^2}` printed in Table 6 for `3`-block Eisenstein addition. -/
noncomputable def eisenstein3BlockTabSub : Finset ℂ :=
  {0, 1, eisensteinOmega, -eisensteinOmega, eisensteinOmega ^ 2}
theorem eisenstein3BlockTabSub_def :
    eisenstein3BlockTabSub = {0, 1, eisensteinOmega, -eisensteinOmega, eisensteinOmega ^ 2} := rfl

/-- The `3`-block alphabet generated by `eisenstein3BlockTabSub` in base `eisensteinBase`. -/
noncomputable def eisenstein3BlockTabTilde : Finset ℂ :=
  ((eisenstein3BlockTabSub ×ˢ eisenstein3BlockTabSub) ×ˢ eisenstein3BlockTabSub).image
    fun p ↦ p.1.1 * eisensteinBase ^ 2 + p.1.2 * eisensteinBase + p.2
theorem eisenstein3BlockTabTilde_def :
    eisenstein3BlockTabTilde =
      ((eisenstein3BlockTabSub ×ˢ eisenstein3BlockTabSub) ×ˢ eisenstein3BlockTabSub).image
        fun p ↦ p.1.1 * eisensteinBase ^ 2 + p.1.2 * eisensteinBase + p.2 := rfl

private lemma map_sSub3Tab_eq : sSub3Tab.map eisensteinEmb = eisenstein3BlockTabSub := by
  have hs : sSub3Tab = {(0, 0), (1, 0), (0, 1), (0, -1), (-1, -1)} := by decide
  simp only [hs, eisenstein3BlockTabSub_def, Finset.map_insert, Finset.map_singleton,
    eisensteinEmb_apply, eisensteinOmega_sq]; norm_num; ring_nf

/-- Coercing `eisenstein3BlockTabTilde` to `Set ℂ` yields
`kBlockAlphabet eisensteinBase A_{tab} 3`. -/
theorem coe_eisenstein3BlockTabTilde :
    (eisenstein3BlockTabTilde : Set ℂ) =
      kBlockAlphabet eisensteinBase (eisenstein3BlockTabSub : Set ℂ) 3 :=
  coe_tilde3_eq eisenstein3BlockTabSub

/-- The Table 6 `3`-block alphabet `eisenstein3BlockTabTilde` has cardinality `72`. -/
theorem card_eisenstein3BlockTabTilde : eisenstein3BlockTabTilde.card = 72 := by
  rw [eisenstein3BlockTabTilde_def, ← map_sTildeOf_eq map_sSub3Tab_eq, Finset.card_map]
  exact card_sTilde3Tab

/-- The summed Table 6 `3`-block input alphabet has cardinality `319 ≠ 280`. -/
theorem card_eisenstein3BlockTabTilde_add_self :
    (eisenstein3BlockTabTilde + eisenstein3BlockTabTilde).card = 319 := by
  rw [eisenstein3BlockTabTilde_def, ← map_sTildeOf_eq map_sSub3Tab_eq, ← map_eisensteinEmb_add,
    Finset.card_map]
  exact card_sTilde3Tab_add_self

private lemma not_exists_mod_sub_one_two_omega :
    ¬ ∃ a ∈ kBlockAlphabet eisensteinBase (eisenstein3BlockTabSub : Set ℂ) 3,
        ∃ q ∈ Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ),
          2 * eisensteinOmega = a + (eisensteinBase ^ 3 - 1) * q := by
  rintro ⟨a, ha, q, hq, heq⟩
  rw [← coe_eisenstein3BlockTabTilde, eisenstein3BlockTabTilde_def,
    ← map_sTildeOf_eq map_sSub3Tab_eq, Finset.coe_map, Set.mem_image] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨⟨u, v⟩, rfl⟩ := (mem_adjoin_eisensteinBase_iff q).mp hq
  have h2w : 2 * eisensteinOmega = eisensteinEmb (0, 2) := by simp [eisensteinEmb_apply]
  have hm : eisensteinBase ^ 3 - 1 = eisensteinEmb (2, 6) := by
    rw [eisensteinBase_pow_three]; simp [eisensteinEmb_apply]; ring
  rw [h2w, hm, ← eisensteinEmb_mul, ← eisensteinEmb_add] at heq
  have hinj := eisensteinEmb.injective heq
  have hc1 := congrArg Prod.fst hinj; have hc2 := congrArg Prod.snd hinj
  dsimp only [Prod.fst_add, Prod.snd_add, eisensteinMul] at hc1 hc2
  rw [sSub3Tab, ← toFinset_lTildeOf, Finset.mem_coe, List.mem_toFinset] at hp
  exact lTildeOf_tab_no_two_omega p hp ⟨by omega, by omega⟩

/-- The Table 6 `3`-block alphabet `eisenstein3BlockTabTilde` fails congruence covering modulo
`β_E^3 - 1` in `ℤ[β_E]`. -/
theorem not_coversMod_sub_one_eisenstein3BlockTabTilde :
    ¬ CoversMod (eisensteinBase ^ 3 - 1)
        (Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ)).toSubring
        (kBlockAlphabet eisensteinBase (eisenstein3BlockTabSub : Set ℂ) 3) := by
  intro hcov
  have hx : 2 * eisensteinOmega ∈ Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ) :=
    (mem_adjoin_eisensteinBase_iff _).mpr ⟨(0, 2), by simp [eisensteinEmb_apply]⟩
  obtain ⟨a, ha, q, hq, heq⟩ := hcov (2 * eisensteinOmega) hx
  exact not_exists_mod_sub_one_two_omega ⟨a, ha, q, hq, heq⟩

/-- In base `eisensteinBase = -1 + ω`, Table 6's `5`-digit set `{0, 1, ω, -ω, ω^2}` does not
allow `3`-block parallel addition. -/
theorem not_allowsKBlockParallelAddition_eisenstein3BlockTabSub :
    ¬ AllowsKBlockParallelAddition eisensteinBase (eisenstein3BlockTabSub : Set ℂ) 3 := by
  rintro ⟨_, hpar⟩
  let R := (Algebra.adjoin ℤ ({eisensteinBase} : Set ℂ)).toSubring
  have hβR : eisensteinBase ^ 3 ∈ R :=
    R.pow_mem (Algebra.self_mem_adjoin_singleton ℤ eisensteinBase) 3
  have hA_sub : kBlockAlphabet eisensteinBase (eisenstein3BlockTabSub : Set ℂ) 3 ⊆ (R : Set ℂ) := by
    intro z hz
    rw [← coe_eisenstein3BlockTabTilde, eisenstein3BlockTabTilde_def,
      ← map_sTildeOf_eq map_sSub3Tab_eq, Finset.coe_map, Set.mem_image] at hz
    obtain ⟨p, _, rfl⟩ := hz
    exact (mem_adjoin_eisensteinBase_iff _).mpr ⟨p, rfl⟩
  have hw : eisensteinOmega ∈ kBlockAlphabet eisensteinBase (eisenstein3BlockTabSub : Set ℂ) 3 := by
    rw [← coe_eisenstein3BlockTabTilde, eisenstein3BlockTabTilde_def, Finset.mem_coe,
      Finset.mem_image]
    refine ⟨((0, 0), eisensteinOmega), ?_, by simp⟩
    simp [eisenstein3BlockTabSub_def]
  have h2w : 2 * eisensteinOmega ∈
      kBlockAlphabet eisensteinBase (eisenstein3BlockTabSub : Set ℂ) 3 +
        kBlockAlphabet eisensteinBase (eisenstein3BlockTabSub : Set ℂ) 3 :=
    Set.mem_add.mpr ⟨eisensteinOmega, hw, eisensteinOmega, hw, by ring⟩
  obtain ⟨a, ha, q, hq, heq⟩ :=
    exists_mod_sub_one_of_allowsParallelAddition_of_subset hβR hA_sub hpar (2 * eisensteinOmega) h2w
  exact not_exists_mod_sub_one_two_omega ⟨a, ha, q, hq, heq⟩

end Papers.arxiv_1801_01062
