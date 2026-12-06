module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amritam Das, Sachin Shivakumar, Siep
   Weiland, Matthew Peet, "Representation and Stability Analysis of PDE-ODE Coupled Systems",
   arXiv:1812.07186, https://arxiv.org/abs/1812.07186. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_07186.PositivityDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Theorem 3 Literal Statement Discrepancies in arXiv:1812.07186

Formalizes standard-Lean-axiom counterexamples to the literal Gram parameterization printed in
Theorem 3 (Eq. (15), `ifacconf.tex:383-444`, specifically lines `389, 392, 395`), documented in
`README.md` (`## Formalization Notes` §4) and repaired by `piOfGramData` in `PositivityDefs.lean`:

1. Missing `(b - a)` scaling on `T₁₁` in `P` (`erratum_thm2_literal_scale_neg`).
2. Spurious transpose `Z₁ᵀ(η)` in `R₁` and `R₂` (`erratum_thm2_literal_transpose_neg`).
3. Swapped `(T₃₂, T₂₄)` in `R₂` (`erratum_thm2_literal_swap_neg`).

## Main declarations

- `literalPiOfGramData`: literal Eq. (15) (`ifacconf.tex:389-398`) Gram parameterization for
  `d₁ = d₂ = n`.
- `erratum_thm2_literal_scale_neg`: `-1 < 0` counterexample to omitted `(b - a)` scaling.
- `erratum_thm2_literal_transpose_neg`: `-9 < 0` counterexample to spurious `Z₁ᵀ(η)`.
- `erratum_thm2_literal_swap_neg`: `-(1 / 60) < 0` counterexample to swapped `(T₃₂, T₂₄)`.

## Source correspondence

- Theorem 3 (Eq. (15), `ifacconf.tex:383-444`, lines `389, 392, 395, 437-440`).
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped InnerProductSpace Matrix

public section

private noncomputable def constToL2 (a b : ℝ) {n : ℕ} (c : StateVec n) : L2State a b n :=
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  (memLp_const c).toLp _

private lemma constToL2_ae_eq (a b : ℝ) {n : ℕ} (c : StateVec n) :
    ∀ᵐ s ∂volume.restrict (Icc a b), (constToL2 a b c : ℝ → StateVec n) s = c := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  exact (memLp_const c).coeFn_toLp

private lemma inner_constToL2_piOp {a b : ℝ} (hab : a ≤ b) {m n : ℕ}
    (K : PIParams a b m n) (x : StateVec m) (c : StateVec n) :
    ⟪WithLp.toLp 2 (x, constToL2 a b c),
        piOp hab K (WithLp.toLp 2 (x, constToL2 a b c))⟫_ℝ =
      ⟪x, K.P.toEuclideanLin x + ∫ s in a..b, (K.Q1 s).toEuclideanLin c⟫_ℝ +
        ∫ s in a..b, ⟪c, (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin c +
          (∫ η in a..s, (K.R1 s η).toEuclideanLin c) +
          (∫ η in s..b, (K.R2 s η).toEuclideanLin c)⟫_ℝ := by
  let z := constToL2 a b c
  have hz : ∀ᵐ s ∂volume.restrict (Icc a b), z s = c := constToL2_ae_eq a b c
  have hz_icc : ∀ᵐ s, s ∈ Icc a b → z s = c :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hz
  rw [WithLp.prod_inner_apply]
  congr 1
  · rw [piOp_apply_fst, piEvalFst_def]
    congr 2
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hz_icc] with s hs hs_ioc
    rw [hs (Ioc_subset_Icc_self hs_ioc)]
  · rw [MeasureTheory.L2.inner_def,
      MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioc_ae_eq_Icc (a := a) (b := b)).symm,
      ← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hsnd := (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp
      (piOp_apply_snd_ae hab K (WithLp.toLp 2 (x, z)))
    filter_upwards [hz_icc, hsnd] with s hs_z hs_snd hs_ioc
    have hs_mem : s ∈ Icc a b := Ioc_subset_Icc_self hs_ioc
    rw [hs_z hs_mem, hs_snd hs_mem, piEvalSnd_def, hs_z hs_mem]
    have hR1 : (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) =
        ∫ η in a..s, (K.R1 s η).toEuclideanLin c := by
      rw [intervalIntegral.integral_of_le hs_mem.1, intervalIntegral.integral_of_le hs_mem.1]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hz_icc] with η hη hη_ioc
      rw [hη (Ioc_subset_Icc_self (Ioc_subset_Ioc_right hs_mem.2 hη_ioc))]
    have hR2 : (∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) =
        ∫ η in s..b, (K.R2 s η).toEuclideanLin c := by
      rw [intervalIntegral.integral_of_le hs_mem.2, intervalIntegral.integral_of_le hs_mem.2]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hz_icc] with η hη hη_ioc
      rw [hη (Ioc_subset_Icc_self (Ioc_subset_Ioc_left hs_mem.1 hη_ioc))]
    rw [hR1, hR2]

private lemma integral_poly4 (c₀ c₁ c₂ c₃ c₄ u v : ℝ) :
    ∫ s in u..v, (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) =
      (c₀ * v + c₁ / 2 * v ^ 2 + c₂ / 3 * v ^ 3 + c₃ / 4 * v ^ 4 + c₄ / 5 * v ^ 5) -
        (c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4 + c₄ / 5 * u ^ 5) := by
  let F : ℝ → ℝ := fun s ↦
    c₀ * s + c₁ / 2 * s ^ 2 + c₂ / 3 * s ^ 3 + c₃ / 4 * s ^ 4 + c₄ / 5 * s ^ 5
  have hd : ∀ s ∈ uIcc u v,
      HasDerivAt F (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) s := by
    intro s _
    have h0 := (hasDerivAt_id s).const_mul c₀
    have h1 := (hasDerivAt_pow 2 s).const_mul (c₁ / 2)
    have h2 := (hasDerivAt_pow 3 s).const_mul (c₂ / 3)
    have h3 := (hasDerivAt_pow 4 s).const_mul (c₃ / 4)
    have h4 := (hasDerivAt_pow 5 s).const_mul (c₄ / 5)
    convert (((h0.fun_add h1).fun_add h2).fun_add h3).fun_add h4 using 1
    · funext i
      dsimp only [F, id_eq]
    · ring
  have hint : IntervalIntegrable
      (fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) volume u v :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma continuousOn_literal_Q1 {a b : ℝ} {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) :
    ContinuousOn (fun s ↦
      G.block gramBlk1 gramBlk2 * G.Z1 s +
        matrixIntervalIntegral s b (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s) +
        matrixIntervalIntegral a s (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s))
      (Icc a b) := by
  have hZ2_swap : ContinuousOn (Function.uncurry fun s η ↦ G.Z2 η s) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z2.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have h1 : ContinuousOn (fun s ↦ G.block gramBlk1 gramBlk2 * G.Z1 s) (Icc a b) :=
    continuousOn_matrix_mul continuousOn_const G.continuousOn_Z1
  have h2 : ContinuousOn
      (fun s ↦ matrixIntervalIntegral s b (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s))
      (Icc a b) :=
    continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_id
      continuousOn_const (fun _ hs ↦ ⟨hs.1, hs.2, le_rfl⟩)
      (continuousOn_matrix_mul continuousOn_const hZ2_swap)
  have h3 : ContinuousOn
      (fun s ↦ matrixIntervalIntegral a s (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s))
      (Icc a b) :=
    continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
      continuousOn_id (fun _ hs ↦ ⟨le_rfl, hs.1, hs.2⟩)
      (continuousOn_matrix_mul continuousOn_const hZ2_swap)
  exact (h1.add h2).add h3

private lemma continuousOn_literal_R1 {a b : ℝ} {m n : ℕ}
    (G : PositivityGramData a b m n n n) :
    ContinuousOn (Function.uncurry fun s η ↦
      (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η +
        (G.Z2 η s)ᵀ * G.block gramBlk4 gramBlk2 * (G.Z1 η)ᵀ +
        matrixIntervalIntegral s b
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) +
        matrixIntervalIntegral η s
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk3 * G.Z2 θ η) +
        matrixIntervalIntegral a η
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η))
      (Icc a b ×ˢ Icc a b) := by
  have hZ1_fst : ContinuousOn (fun p : ℝ × ℝ ↦ G.Z1 p.1) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)
  have hZ1_snd : ContinuousOn (fun p : ℝ × ℝ ↦ G.Z1 p.2) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z1.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2)
  have hZ2_swap : ContinuousOn (Function.uncurry fun s η ↦ G.Z2 η s) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z2.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have ht1 : ContinuousOn
      (fun p : ℝ × ℝ ↦ (G.Z1 p.1)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 p.1 p.2)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst) continuousOn_const)
      G.continuousOn_Z2
  have ht2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ (G.Z2 p.2 p.1)ᵀ * G.block gramBlk4 gramBlk2 * (G.Z1 p.2)ᵀ)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_swap) continuousOn_const)
      (continuousOn_transpose_pos hZ1_snd)
  have ht3 := continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
    continuousOn_fst continuousOn_const (fun _ hp ↦ ⟨hp.1.1, hp.1.2, le_rfl⟩)
    (continuousOn_gram_Z2_quad G (G.block gramBlk3 gramBlk3))
  have ht4 := continuousOn_gram_mid_integral G (G.block gramBlk4 gramBlk3)
    Prod.snd Prod.fst continuousOn_snd continuousOn_fst
    (fun _ hp ↦ ⟨hp.2.1, hp.2.2, hp.1.1, hp.1.2⟩)
  have ht5 := continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
    continuousOn_const continuousOn_snd (fun _ hp ↦ ⟨le_rfl, hp.2.1, hp.2.2⟩)
    (continuousOn_gram_Z2_quad G (G.block gramBlk4 gramBlk4))
  exact (((ht1.add ht2).add ht3).add ht4).add ht5

private lemma continuousOn_literal_R2 {a b : ℝ} {m n : ℕ}
    (G : PositivityGramData a b m n n n) :
    ContinuousOn (Function.uncurry fun s η ↦
      (G.Z1 s)ᵀ * G.block gramBlk3 gramBlk2 * G.Z2 s η +
        (G.Z2 η s)ᵀ * G.block gramBlk2 gramBlk4 * (G.Z1 η)ᵀ +
        matrixIntervalIntegral η b
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) +
        matrixIntervalIntegral s η
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk4 * G.Z2 θ η) +
        matrixIntervalIntegral a s
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η))
      (Icc a b ×ˢ Icc a b) := by
  have hZ1_fst : ContinuousOn (fun p : ℝ × ℝ ↦ G.Z1 p.1) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)
  have hZ1_snd : ContinuousOn (fun p : ℝ × ℝ ↦ G.Z1 p.2) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z1.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2)
  have hZ2_swap : ContinuousOn (Function.uncurry fun s η ↦ G.Z2 η s) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z2.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have ht1 : ContinuousOn
      (fun p : ℝ × ℝ ↦ (G.Z1 p.1)ᵀ * G.block gramBlk3 gramBlk2 * G.Z2 p.1 p.2)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst) continuousOn_const)
      G.continuousOn_Z2
  have ht2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ (G.Z2 p.2 p.1)ᵀ * G.block gramBlk2 gramBlk4 * (G.Z1 p.2)ᵀ)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_swap) continuousOn_const)
      (continuousOn_transpose_pos hZ1_snd)
  have ht3 := continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
    continuousOn_snd continuousOn_const (fun _ hp ↦ ⟨hp.2.1, hp.2.2, le_rfl⟩)
    (continuousOn_gram_Z2_quad G (G.block gramBlk3 gramBlk3))
  have ht4 := continuousOn_gram_mid_integral G (G.block gramBlk3 gramBlk4)
    Prod.fst Prod.snd continuousOn_fst continuousOn_snd
    (fun _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)
  have ht5 := continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
    continuousOn_const continuousOn_fst (fun _ hp ↦ ⟨le_rfl, hp.1.1, hp.1.2⟩)
    (continuousOn_gram_Z2_quad G (G.block gramBlk4 gramBlk4))
  exact (((ht1.add ht2).add ht3).add ht4).add ht5

/-- Literal Eq. (15) (`ifacconf.tex:389-398`) PI parameterization of Gram data `(T, Z₁, Z₂)` for
`d₁ = d₂ = n`, omitting `(b - a)` on `T₁₁`, transposing `Z₁(η)` in `R₁, R₂`, and swapping `T₃₂`
with `T₂₄` in `R₂` (see `README.md` `## Formalization Notes` §4). -/
noncomputable def literalPiOfGramData (a b : ℝ) {m n : ℕ}
    (G : PositivityGramData a b m n n n) : PIParams a b m n where
  P := G.block gramBlk1 gramBlk1
  Q1 := fun s ↦
    G.block gramBlk1 gramBlk2 * G.Z1 s +
      matrixIntervalIntegral s b (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s) +
      matrixIntervalIntegral a s (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s)
  Q2 := fun s ↦
    (G.block gramBlk1 gramBlk2 * G.Z1 s +
      matrixIntervalIntegral s b (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s) +
      matrixIntervalIntegral a s (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s))ᵀ
  S := fun s ↦ (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk2 * G.Z1 s
  R1 := fun s η ↦
    (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η +
      (G.Z2 η s)ᵀ * G.block gramBlk4 gramBlk2 * (G.Z1 η)ᵀ +
      matrixIntervalIntegral s b
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) +
      matrixIntervalIntegral η s
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk3 * G.Z2 θ η) +
      matrixIntervalIntegral a η
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η)
  R2 := fun s η ↦
    (G.Z1 s)ᵀ * G.block gramBlk3 gramBlk2 * G.Z2 s η +
      (G.Z2 η s)ᵀ * G.block gramBlk2 gramBlk4 * (G.Z1 η)ᵀ +
      matrixIntervalIntegral η b
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) +
      matrixIntervalIntegral s η
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk4 * G.Z2 θ η) +
      matrixIntervalIntegral a s
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η)
  continuousOn_Q1 := continuousOn_literal_Q1 G
  continuousOn_Q2 := continuousOn_transpose_pos (continuousOn_literal_Q1 G)
  continuousOn_S :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos G.continuousOn_Z1) continuousOn_const)
      G.continuousOn_Z1
  continuousOn_R1 := continuousOn_literal_R1 G
  continuousOn_R2 := continuousOn_literal_R2 G

/-- Counterexample to the missing `(b - a)` scaling in literal Theorem 3 Eq. (15)
(`ifacconf.tex:389`): on `[0, 2]` with `m = n = d₁ = d₂ = 1`, `T = v vᵀ ≽ 0` (`v = (1, 1, 0, 0)ᵀ`),
`Z₁ ≡ 1`, `Z₂ ≡ 0`, `x₁ = 1`, `z ≡ -1`, `literalPiOfGramData` gives quadratic form `-1 < 0` while
`piOfGramData` gives `0`. -/
theorem erratum_thm2_literal_scale_neg :
    ∃ (G : PositivityGramData 0 2 1 1 1 1) (u : CoupledState 0 2 1 1),
      G.T.PosSemidef ∧
        IsPolynomialBasis 0 0 G ∧
        ⟪u, piOp (by norm_num : (0 : ℝ) ≤ 2) (literalPiOfGramData 0 2 G) u⟫_ℝ = -1 ∧
        ⟪u, piOp (by norm_num : (0 : ℝ) ≤ 2) (literalPiOfGramData 0 2 G) u⟫_ℝ < 0 ∧
        ⟪u, piOp (by norm_num : (0 : ℝ) ≤ 2) (piOfGramData 0 2 G) u⟫_ℝ = 0 := by
  let T : Matrix (GramIdx 1 1 1) (GramIdx 1 1 1) ℝ :=
    Matrix.of fun i j ↦
      if (i = gramBlk1 0 ∨ i = gramBlk2 0) ∧ (j = gramBlk1 0 ∨ j = gramBlk2 0) then 1 else 0
  let G : PositivityGramData 0 2 1 1 1 1 :=
    { T := T
      Z1 := fun _ ↦ 1
      Z2 := fun _ _ ↦ 0
      continuousOn_Z1 := continuousOn_const
      continuousOn_Z2 := continuousOn_const }
  let x₁ : StateVec 1 := WithLp.toLp 2 (fun _ ↦ 1)
  let c : StateVec 1 := WithLp.toLp 2 (fun _ ↦ -1)
  let u : CoupledState 0 2 1 1 := WithLp.toLp 2 (x₁, constToL2 0 2 c)
  have hT : G.T.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, G, T, Matrix.of_apply]
      aesop
    · have hquad : star v ⬝ᵥ G.T *ᵥ v = (v (gramBlk1 0) + v (gramBlk2 0)) ^ 2 := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
          Fin.sum_univ_one, G, T, Matrix.of_apply, gramBlk1_def, gramBlk2_def]
        norm_num
        ring
      rw [hquad]
      positivity
  have hpoly : IsPolynomialBasis 0 0 G := by
    refine (isPolynomialBasis_iff 0 0 G).mpr ⟨⟨1, fun i j ↦ ?_, funext fun s ↦ ?_⟩,
      ⟨0, fun i j ↦ by simp, funext fun s ↦ funext fun η ↦ ?_⟩⟩
    · fin_cases i; fin_cases j; simp
    · ext i j; fin_cases i; fin_cases j; simp [G]
    · ext i j; fin_cases i; fin_cases j; simp [G]
  have hlit : ⟪u, piOp (by norm_num : (0 : ℝ) ≤ 2) (literalPiOfGramData 0 2 G) u⟫_ℝ = -1 := by
    rw [inner_constToL2_piOp (by norm_num : (0 : ℝ) ≤ 2) (literalPiOfGramData 0 2 G) x₁ c]
    have hfst : ⟪x₁, (literalPiOfGramData 0 2 G).P.toEuclideanLin x₁ +
        ∫ s in (0 : ℝ)..2, ((literalPiOfGramData 0 2 G).Q1 s).toEuclideanLin c⟫_ℝ = -1 := by
      have hQ1 : ∀ s, ((literalPiOfGramData 0 2 G).Q1 s).toEuclideanLin c = c := fun s ↦ by
        ext i; fin_cases i
        simp [literalPiOfGramData, G, T, PositivityGramData.block_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      simp_rw [hQ1, intervalIntegral.integral_const]
      simp only [Matrix.toEuclideanLin, literalPiOfGramData, Fin.isValue, gramBlk1_def,
        gramBlk2_def, mul_one, mul_zero, matrixIntervalIntegral_zero, add_zero,
        Matrix.transpose_one, one_mul, Matrix.transpose_zero, zero_mul, Matrix.toLpLin_apply,
        sub_zero, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, PiLp.add_apply,
        Matrix.mulVec, dotProduct, PositivityGramData.block_apply, Matrix.of_apply, Sum.inl.injEq,
        reduceCtorEq, or_false, Finset.sum_boole, PiLp.smul_apply, smul_eq_mul, mul_neg,
        RCLike.inner_apply, conj_trivial, Finset.sum_singleton, true_and, x₁, G, T, c]
      rw [show ({x ∈ ({0} : Finset (Fin 1)) | x = 0} : Finset (Fin 1)).card = 1 from by decide]
      norm_num
    have hsnd : ∫ s in (0 : ℝ)..2, ⟪c, ((literalPiOfGramData 0 2 G).Q2 s).toEuclideanLin x₁ +
        ((literalPiOfGramData 0 2 G).S s).toEuclideanLin c +
        (∫ η in (0 : ℝ)..s, ((literalPiOfGramData 0 2 G).R1 s η).toEuclideanLin c) +
        (∫ η in s..2, ((literalPiOfGramData 0 2 G).R2 s η).toEuclideanLin c)⟫_ℝ = 0 := by
      have h0 : ∀ s : ℝ, ⟪c, ((literalPiOfGramData 0 2 G).Q2 s).toEuclideanLin x₁ +
          ((literalPiOfGramData 0 2 G).S s).toEuclideanLin c +
          (∫ η in (0 : ℝ)..s, ((literalPiOfGramData 0 2 G).R1 s η).toEuclideanLin c) +
          (∫ η in s..2, ((literalPiOfGramData 0 2 G).R2 s η).toEuclideanLin c)⟫_ℝ = 0 :=
        fun s ↦ by
          have hR1 : ∀ η, ((literalPiOfGramData 0 2 G).R1 s η).toEuclideanLin c = 0 := fun η ↦ by
            ext i; fin_cases i
            simp [literalPiOfGramData, G, T, Matrix.toEuclideanLin]
          have hR2 : ∀ η, ((literalPiOfGramData 0 2 G).R2 s η).toEuclideanLin c = 0 := fun η ↦ by
            ext i; fin_cases i
            simp [literalPiOfGramData, G, T, Matrix.toEuclideanLin]
          simp_rw [hR1, hR2, intervalIntegral.integral_zero, add_zero]
          simp [literalPiOfGramData, G, T, PositivityGramData.block_apply, x₁, c, PiLp.inner_apply,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      simp_rw [h0, intervalIntegral.integral_zero]
    rw [hfst, hsnd, add_zero]
  refine ⟨G, u, hT, hpoly, hlit, by linarith, ?_⟩
  rw [inner_constToL2_piOp (by norm_num : (0 : ℝ) ≤ 2) (piOfGramData 0 2 G) x₁ c]
  have hfst : ⟪x₁, (piOfGramData 0 2 G).P.toEuclideanLin x₁ +
      ∫ s in (0 : ℝ)..2, ((piOfGramData 0 2 G).Q1 s).toEuclideanLin c⟫_ℝ = 0 := by
    have hQ1 : ∀ s, ((piOfGramData 0 2 G).Q1 s).toEuclideanLin c = c := fun s ↦ by
      ext i; fin_cases i
      simp [piOfGramData_Q1, G, T, PositivityGramData.block_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [hQ1, intervalIntegral.integral_const]
    simp only [Matrix.toEuclideanLin, Fin.isValue, gramBlk1_def, gramBlk2_def, piOfGramData_P,
      sub_zero, map_smul, LinearMap.smul_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
      Finset.univ_unique, Fin.default_eq_zero, PiLp.add_apply, PiLp.smul_apply, Matrix.mulVec,
      dotProduct, PositivityGramData.block_apply, Matrix.of_apply, Sum.inl.injEq, reduceCtorEq,
      or_false, Finset.sum_boole, mul_one, smul_eq_mul, mul_neg, RCLike.inner_apply, conj_trivial,
      Finset.sum_singleton, true_and, x₁, G, T, c]
    rw [show ({x ∈ ({0} : Finset (Fin 1)) | x = 0} : Finset (Fin 1)).card = 1 from by decide]
    norm_num
  have hsnd : ∫ s in (0 : ℝ)..2, ⟪c, ((piOfGramData 0 2 G).Q2 s).toEuclideanLin x₁ +
      ((piOfGramData 0 2 G).S s).toEuclideanLin c +
      (∫ η in (0 : ℝ)..s, ((piOfGramData 0 2 G).R1 s η).toEuclideanLin c) +
      (∫ η in s..2, ((piOfGramData 0 2 G).R2 s η).toEuclideanLin c)⟫_ℝ = 0 := by
    have h0 : ∀ s : ℝ, ⟪c, ((piOfGramData 0 2 G).Q2 s).toEuclideanLin x₁ +
        ((piOfGramData 0 2 G).S s).toEuclideanLin c +
        (∫ η in (0 : ℝ)..s, ((piOfGramData 0 2 G).R1 s η).toEuclideanLin c) +
        (∫ η in s..2, ((piOfGramData 0 2 G).R2 s η).toEuclideanLin c)⟫_ℝ = 0 :=
      fun s ↦ by
        have hR1 : ∀ η, ((piOfGramData 0 2 G).R1 s η).toEuclideanLin c = 0 := fun η ↦ by
          ext i; fin_cases i
          simp [piOfGramData_R1, G, T, Matrix.toEuclideanLin]
        have hR2 : ∀ η, ((piOfGramData 0 2 G).R2 s η).toEuclideanLin c = 0 := fun η ↦ by
          ext i; fin_cases i
          simp [piOfGramData_R2, G, T, Matrix.toEuclideanLin]
        simp_rw [hR1, hR2, intervalIntegral.integral_zero, add_zero]
        simp [piOfGramData_Q2, piOfGramData_Q1, piOfGramData_S, G, T,
          PositivityGramData.block_apply, x₁, c, PiLp.inner_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [h0, intervalIntegral.integral_zero]
  rw [hfst, hsnd, add_zero]

/-- Counterexample to the spurious `Z₁ᵀ(η)` transpose in literal Theorem 3 Eq. (15)
(`ifacconf.tex:392, 395`): on `[0, 1]` with `m = 1`, `n = d₁ = d₂ = 2`, `T = v vᵀ ≽ 0`
(`v = (0; e₀; e₀; e₀)`), `Z₁ = !![0, 1; 10, 0]`, `Z₂ = I₂`, `x₁ = 0`, `z ≡ (1, -1)ᵀ`,
`literalPiOfGramData` gives `-9 < 0` while `piOfGramData` gives `0`. -/
theorem erratum_thm2_literal_transpose_neg :
    ∃ (G : PositivityGramData 0 1 1 2 2 2) (u : CoupledState 0 1 1 2),
      G.T.PosSemidef ∧
        IsPolynomialBasis 0 0 G ∧
        ⟪u, piOp zero_le_one (literalPiOfGramData 0 1 G) u⟫_ℝ = -9 ∧
        ⟪u, piOp zero_le_one (literalPiOfGramData 0 1 G) u⟫_ℝ < 0 ∧
        ⟪u, piOp zero_le_one (piOfGramData 0 1 G) u⟫_ℝ = 0 := by
  let T : Matrix (GramIdx 1 2 2) (GramIdx 1 2 2) ℝ :=
    Matrix.of fun i j ↦
      if (i = gramBlk2 0 ∨ i = gramBlk3 0 ∨ i = gramBlk4 0) ∧
         (j = gramBlk2 0 ∨ j = gramBlk3 0 ∨ j = gramBlk4 0) then 1 else 0
  let Z1mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![10, 0]]
  let G : PositivityGramData 0 1 1 2 2 2 :=
    { T := T
      Z1 := fun _ ↦ Z1mat
      Z2 := fun _ _ ↦ 1
      continuousOn_Z1 := continuousOn_const
      continuousOn_Z2 := continuousOn_const }
  let c : StateVec 2 := WithLp.toLp 2 ![1, -1]
  let u : CoupledState 0 1 1 2 := WithLp.toLp 2 (0, constToL2 0 1 c)
  have hT : G.T.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, G, T, Matrix.of_apply]
      aesop
    · have hquad : star v ⬝ᵥ G.T *ᵥ v =
          (v (gramBlk2 0) + v (gramBlk3 0) + v (gramBlk4 0)) ^ 2 := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
          Fin.sum_univ_one, Fin.sum_univ_two, G, T, Matrix.of_apply, gramBlk2_def,
          gramBlk3_def, gramBlk4_def]
        norm_num
        ring
      rw [hquad]
      positivity
  have hpoly : IsPolynomialBasis 0 0 G := by
    refine (isPolynomialBasis_iff 0 0 G).mpr
      ⟨⟨Matrix.of ![![0, 1], ![10, 0]], fun i j ↦ ?_, funext fun s ↦ ?_⟩,
        ⟨1, fun i j ↦ ?_, funext fun s ↦ funext fun η ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [G, Z1mat]
    · fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hS_eq : ∀ s, (literalPiOfGramData 0 1 G).S s = Matrix.of ![![0, 0], ![0, 1]] := fun s ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [literalPiOfGramData, G, T, PositivityGramData.block_apply, Z1mat, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hR_int : ∀ s η u v : ℝ,
      matrixIntervalIntegral u v
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) =
        (v - u) • (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      matrixIntervalIntegral u v
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk3 * G.Z2 θ η) =
        (v - u) • (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      matrixIntervalIntegral u v
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk4 * G.Z2 θ η) =
        (v - u) • (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      matrixIntervalIntegral u v
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η) =
        (v - u) • (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro s η u v
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [G, T, PositivityGramData.block_apply, matrixIntervalIntegral_apply,
            intervalIntegral.integral_const, smul_eq_mul]
  have hlit : ⟪u, piOp zero_le_one (literalPiOfGramData 0 1 G) u⟫_ℝ = -9 := by
    rw [inner_constToL2_piOp zero_le_one (literalPiOfGramData 0 1 G) 0 c, inner_zero_left,
      zero_add]
    have hR1 : ∀ s η, (literalPiOfGramData 0 1 G).R1 s η = Matrix.of ![![1, 10], ![1, 0]] := by
      intro s η
      dsimp only [literalPiOfGramData]
      rw [(hR_int s η s 1).1, (hR_int s η η s).2.1, (hR_int s η 0 η).2.2.2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, T, PositivityGramData.block_apply, Z1mat, Matrix.mul_apply]
    have hR2 : ∀ s η, (literalPiOfGramData 0 1 G).R2 s η = Matrix.of ![![1, 10], ![1, 0]] := by
      intro s η
      dsimp only [literalPiOfGramData]
      rw [(hR_int s η η 1).1, (hR_int s η s η).2.2.1, (hR_int s η 0 s).2.2.2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, T, PositivityGramData.block_apply, Z1mat, Matrix.mul_apply]
    have hin : ∀ s : ℝ, ⟪c, ((literalPiOfGramData 0 1 G).Q2 s).toEuclideanLin 0 +
        ((literalPiOfGramData 0 1 G).S s).toEuclideanLin c +
        (∫ η in (0 : ℝ)..s, ((literalPiOfGramData 0 1 G).R1 s η).toEuclideanLin c) +
        (∫ η in s..1, ((literalPiOfGramData 0 1 G).R2 s η).toEuclideanLin c)⟫_ℝ = -9 := by
      intro s
      simp_rw [map_zero, zero_add, hS_eq, hR1, hR2, intervalIntegral.integral_const]
      simp [c, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        smul_eq_mul]
      ring
    simp_rw [hin, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  refine ⟨G, u, hT, hpoly, hlit, by linarith, ?_⟩
  rw [inner_constToL2_piOp zero_le_one (piOfGramData 0 1 G) 0 c, inner_zero_left, zero_add]
  have hS' : ∀ s, (piOfGramData 0 1 G).S s = Matrix.of ![![0, 0], ![0, 1]] := fun s ↦ by
    simpa [piOfGramData_S, literalPiOfGramData] using hS_eq s
  have hR1' : ∀ s η, (piOfGramData 0 1 G).R1 s η = Matrix.of ![![1, 1], ![1, 0]] := by
    intro s η
    rw [piOfGramData_R1, (hR_int s η s 1).1, (hR_int s η η s).2.1, (hR_int s η 0 η).2.2.2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, T, PositivityGramData.block_apply, Z1mat, Matrix.mul_apply]
  have hR2' : ∀ s η, (piOfGramData 0 1 G).R2 s η = Matrix.of ![![1, 1], ![1, 0]] := by
    intro s η
    rw [piOfGramData_R2, (hR_int s η η 1).1, (hR_int s η s η).2.2.1, (hR_int s η 0 s).2.2.2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, T, PositivityGramData.block_apply, Z1mat, Matrix.mul_apply]
  have hin : ∀ s : ℝ, ⟪c, ((piOfGramData 0 1 G).Q2 s).toEuclideanLin 0 +
      ((piOfGramData 0 1 G).S s).toEuclideanLin c +
      (∫ η in (0 : ℝ)..s, ((piOfGramData 0 1 G).R1 s η).toEuclideanLin c) +
      (∫ η in s..1, ((piOfGramData 0 1 G).R2 s η).toEuclideanLin c)⟫_ℝ = 0 := by
    intro s
    simp_rw [map_zero, zero_add, hS', hR1', hR2', intervalIntegral.integral_const]
    simp [c, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      smul_eq_mul]
  simp_rw [hin, intervalIntegral.integral_zero]

/-- Counterexample to swapped `(T₃₂, T₂₄)` in literal Theorem 3 Eq. (15) (`ifacconf.tex:395`): on
`[0, 1]` with `m = n = d₁ = d₂ = 1`, `T = v vᵀ ≽ 0` (`v = (0, 1, 0, -1)ᵀ`), `Z₁(s) = s(1 - s)`,
`Z₂(s, η) = s`, `x₁ = 0`, `z ≡ 1`, `literalPiOfGramData` gives `-(1 / 60) < 0` while
`piOfGramData` gives `0`. -/
theorem erratum_thm2_literal_swap_neg :
    ∃ (G : PositivityGramData 0 1 1 1 1 1) (u : CoupledState 0 1 1 1),
      G.T.PosSemidef ∧
        IsPolynomialBasis 2 1 G ∧
        ⟪u, piOp zero_le_one (literalPiOfGramData 0 1 G) u⟫_ℝ = -(1 / 60 : ℝ) ∧
        ⟪u, piOp zero_le_one (literalPiOfGramData 0 1 G) u⟫_ℝ < 0 ∧
        ⟪u, piOp zero_le_one (piOfGramData 0 1 G) u⟫_ℝ = 0 := by
  let T : Matrix (GramIdx 1 1 1) (GramIdx 1 1 1) ℝ :=
    Matrix.of fun i j ↦
      if i = gramBlk2 0 ∧ j = gramBlk2 0 then 1
      else if i = gramBlk4 0 ∧ j = gramBlk4 0 then 1
      else if (i = gramBlk2 0 ∧ j = gramBlk4 0) ∨ (i = gramBlk4 0 ∧ j = gramBlk2 0) then -1
      else 0
  let G : PositivityGramData 0 1 1 1 1 1 :=
    { T := T
      Z1 := fun s ↦ Matrix.of ![![s * (1 - s)]]
      Z2 := fun s _ ↦ Matrix.of ![![s]]
      continuousOn_Z1 := continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
      continuousOn_Z2 := continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop }
  let c : StateVec 1 := WithLp.toLp 2 (fun _ ↦ 1)
  let u : CoupledState 0 1 1 1 := WithLp.toLp 2 (0, constToL2 0 1 c)
  have hT : G.T.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, G, T, Matrix.of_apply]
      aesop
    · have hquad : star v ⬝ᵥ G.T *ᵥ v = (v (gramBlk2 0) - v (gramBlk4 0)) ^ 2 := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
          Fin.sum_univ_one, G, T, Matrix.of_apply, gramBlk2_def, gramBlk4_def]
        norm_num
        ring
      rw [hquad]
      positivity
  have hpoly : IsPolynomialBasis 2 1 G := by
    let p1 : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X)
    let p2 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    have hp1 : p1.natDegree ≤ 2 := by
      calc p1.natDegree ≤ Polynomial.X.natDegree + (1 - Polynomial.X : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 1 := by
            have h1 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
              rw [sub_eq_add_neg]
              exact (Polynomial.natDegree_add_le _ _).trans (by simp)
            simp [Polynomial.natDegree_X]; omega
        _ = 2 := by norm_num
    have hp2 : p2.totalDegree ≤ 1 := by simp [p2, MvPolynomial.totalDegree_X]
    refine (isPolynomialBasis_iff 2 1 G).mpr
      ⟨⟨Matrix.of fun _ _ ↦ p1, fun i j ↦ hp1, ?_⟩,
        ⟨Matrix.of fun _ _ ↦ p2, fun i j ↦ hp2, ?_⟩⟩
    · funext s; ext i j; fin_cases i; fin_cases j; simp [G, p1]
    · funext s η; ext i j; fin_cases i; fin_cases j; simp [G, p2]
  have hθ2 : ∀ a' b' : ℝ,
      matrixIntervalIntegral a' b'
        (fun θ ↦ (G.Z2 θ 0)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ 0) =
        Matrix.of ![![(b' ^ 3 - a' ^ 3) / 3]] := by
    intro a' b'
    ext i j; fin_cases i; fin_cases j
    simp only [Fin.isValue, gramBlk2_def, gramBlk4_def, Fin.zero_eta, matrixIntervalIntegral_apply,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, PositivityGramData.block_apply,
      Sum.inr.injEq, reduceCtorEq, and_self, ↓reduceIte, false_and, and_false, or_self, mul_ite,
      mul_one, mul_zero, Finset.sum_singleton, true_and, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_singleton, Nat.succ_eq_add_one, Nat.reduceAdd, G, T]
    rw [show (fun x : ℝ ↦ x * x) = fun x ↦ 0 + 0 * x + 1 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 by
      funext x; ring, integral_poly4]
    ring
  have hS_val : ∀ s : ℝ, ((literalPiOfGramData 0 1 G).S s).toEuclideanLin c =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (s * (1 - s)) ^ 2) := fun s ↦ by
    ext i; fin_cases i
    simp [literalPiOfGramData, G, T, PositivityGramData.block_apply, c, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    ring
  have hR1_val : ∀ s η : ℝ, ((literalPiOfGramData 0 1 G).R1 s η).toEuclideanLin c =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ -(η * (η * (1 - η))) + η ^ 3 / 3) := fun s η ↦ by
    ext i; fin_cases i
    have h44 : matrixIntervalIntegral 0 η
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η) =
        Matrix.of ![![η ^ 3 / 3]] := by
      simpa using hθ2 0 η
    dsimp only [literalPiOfGramData]
    rw [h44]
    simp [G, T, PositivityGramData.block_apply, c, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hlit : ⟪u, piOp zero_le_one (literalPiOfGramData 0 1 G) u⟫_ℝ = -(1 / 60 : ℝ) := by
    rw [inner_constToL2_piOp zero_le_one (literalPiOfGramData 0 1 G) 0 c, inner_zero_left,
      zero_add]
    have hR2_val : ∀ s η : ℝ, ((literalPiOfGramData 0 1 G).R2 s η).toEuclideanLin c =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -(η * (η * (1 - η))) + s ^ 3 / 3) := fun s η ↦ by
      ext i; fin_cases i
      have h44 : matrixIntervalIntegral 0 s
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η) =
          Matrix.of ![![s ^ 3 / 3]] := by
        simpa using hθ2 0 s
      dsimp only [literalPiOfGramData]
      rw [h44]
      simp [G, T, PositivityGramData.block_apply, c, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hin : ∀ s : ℝ, ⟪c, ((literalPiOfGramData 0 1 G).Q2 s).toEuclideanLin 0 +
        ((literalPiOfGramData 0 1 G).S s).toEuclideanLin c +
        (∫ η in (0 : ℝ)..s, ((literalPiOfGramData 0 1 G).R1 s η).toEuclideanLin c) +
        (∫ η in s..1, ((literalPiOfGramData 0 1 G).R2 s η).toEuclideanLin c)⟫_ℝ =
        -(1 / 12) + 0 * s + 1 * s ^ 2 + -(5 / 3) * s ^ 3 + (3 / 4) * s ^ 4 := by
      intro s
      have hev1 :
          (∫ η in (0 : ℝ)..s, ((literalPiOfGramData 0 1 G).R1 s η).toEuclideanLin c).ofLp 0 =
            ∫ η in (0 : ℝ)..s, -(η * (η * (1 - η))) + η ^ 3 / 3 := by
        have hint : IntervalIntegrable
            (fun η ↦ ((literalPiOfGramData 0 1 G).R1 s η).toEuclideanLin c) volume 0 s :=
          Continuous.intervalIntegrable (by
            simp_rw [hR1_val]
            exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
              (continuous_pi fun _ ↦ by fun_prop)) 0 s
        have h := ContinuousLinearMap.intervalIntegral_comp_comm
          (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : StateVec 1 →L[ℝ] ℝ) hint
        rw [PiLp.proj_apply] at h
        rw [← h]
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        simp [hR1_val]
      have hev2 : (∫ η in s..1, ((literalPiOfGramData 0 1 G).R2 s η).toEuclideanLin c).ofLp 0 =
          ∫ η in s..1, -(η * (η * (1 - η))) + s ^ 3 / 3 := by
        have hint : IntervalIntegrable
            (fun η ↦ ((literalPiOfGramData 0 1 G).R2 s η).toEuclideanLin c) volume s 1 :=
          Continuous.intervalIntegrable (by
            simp_rw [hR2_val]
            exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
              (continuous_pi fun _ ↦ by fun_prop)) s 1
        have h := ContinuousLinearMap.intervalIntegral_comp_comm
          (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : StateVec 1 →L[ℝ] ℝ) hint
        rw [PiLp.proj_apply] at h
        rw [← h]
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        simp [hR2_val]
      have hi1 : (∫ η in (0 : ℝ)..s, -(η * (η * (1 - η))) + η ^ 3 / 3) =
          -(1 / 3) * s ^ 3 + 1 / 3 * s ^ 4 := by
        have hfn : (fun η : ℝ ↦ -(η * (η * (1 - η))) + η ^ 3 / 3) =
            fun η ↦ 0 + 0 * η + (-1) * η ^ 2 + (4 / 3) * η ^ 3 + 0 * η ^ 4 := by
          funext η; ring
        rw [hfn, integral_poly4]; ring
      have hi2 : (∫ η in s..1, -(η * (η * (1 - η))) + s ^ 3 / 3) =
          -(1 / 12) + 2 / 3 * s ^ 3 - 7 / 12 * s ^ 4 := by
        have hfn : (fun η : ℝ ↦ -(η * (η * (1 - η))) + s ^ 3 / 3) =
            fun η ↦ (s ^ 3 / 3) + 0 * η + (-1) * η ^ 2 + 1 * η ^ 3 + 0 * η ^ 4 := by
          funext η; ring
        rw [hfn, integral_poly4]; ring
      simp only [map_zero, zero_add, PiLp.inner_apply, Fin.sum_univ_one, Fin.isValue,
        RCLike.inner_apply, conj_trivial, WithLp.ofLp_add, Pi.add_apply, hS_val, c, hev1, hev2,
        hi1, hi2]
      ring
    simp_rw [hin, integral_poly4]
    norm_num
  refine ⟨G, u, hT, hpoly, hlit, by linarith, ?_⟩
  rw [inner_constToL2_piOp zero_le_one (piOfGramData 0 1 G) 0 c, inner_zero_left, zero_add]
  have hS' : ∀ s : ℝ, ((piOfGramData 0 1 G).S s).toEuclideanLin c =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (s * (1 - s)) ^ 2) := fun s ↦ by
    simpa [piOfGramData_S, literalPiOfGramData] using hS_val s
  have hR1' : ∀ s η : ℝ, ((piOfGramData 0 1 G).R1 s η).toEuclideanLin c =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ -(η * (η * (1 - η))) + η ^ 3 / 3) := fun s η ↦ by
    ext i; fin_cases i
    have h44 : matrixIntervalIntegral 0 η
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η) =
        Matrix.of ![![η ^ 3 / 3]] := by
      simpa using hθ2 0 η
    rw [piOfGramData_R1, h44]
    simp [G, T, PositivityGramData.block_apply, c, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hR2' : ∀ s η : ℝ, ((piOfGramData 0 1 G).R2 s η).toEuclideanLin c =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ -(s * (1 - s) * s) + s ^ 3 / 3) := fun s η ↦ by
    ext i; fin_cases i
    have h44 : matrixIntervalIntegral 0 s
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η) =
        Matrix.of ![![s ^ 3 / 3]] := by
      simpa using hθ2 0 s
    rw [piOfGramData_R2, h44]
    simp [G, T, PositivityGramData.block_apply, c, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hin : ∀ s : ℝ, ⟪c, ((piOfGramData 0 1 G).Q2 s).toEuclideanLin 0 +
      ((piOfGramData 0 1 G).S s).toEuclideanLin c +
      (∫ η in (0 : ℝ)..s, ((piOfGramData 0 1 G).R1 s η).toEuclideanLin c) +
      (∫ η in s..1, ((piOfGramData 0 1 G).R2 s η).toEuclideanLin c)⟫_ℝ = 0 := by
    intro s
    have hev1 : (∫ η in (0 : ℝ)..s, ((piOfGramData 0 1 G).R1 s η).toEuclideanLin c).ofLp 0 =
        ∫ η in (0 : ℝ)..s, -(η * (η * (1 - η))) + η ^ 3 / 3 := by
      have hint : IntervalIntegrable
          (fun η ↦ ((piOfGramData 0 1 G).R1 s η).toEuclideanLin c) volume 0 s :=
        Continuous.intervalIntegrable (by
          simp_rw [hR1']
          exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
            (continuous_pi fun _ ↦ by fun_prop)) 0 s
      have h := ContinuousLinearMap.intervalIntegral_comp_comm
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : StateVec 1 →L[ℝ] ℝ) hint
      rw [PiLp.proj_apply] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      rw [hR1']
      simp
    have hev2 : (∫ η in s..1, ((piOfGramData 0 1 G).R2 s η).toEuclideanLin c).ofLp 0 =
        (1 - s) * (-(s * (1 - s) * s) + s ^ 3 / 3) := by
      simp_rw [hR2', intervalIntegral.integral_const, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
    have hi1 : (∫ η in (0 : ℝ)..s, -(η * (η * (1 - η))) + η ^ 3 / 3) =
        -(1 / 3) * s ^ 3 + 1 / 3 * s ^ 4 := by
      have hfn : (fun η : ℝ ↦ -(η * (η * (1 - η))) + η ^ 3 / 3) =
          fun η ↦ 0 + 0 * η + (-1) * η ^ 2 + (4 / 3) * η ^ 3 + 0 * η ^ 4 := by
        funext η; ring
      rw [hfn, integral_poly4]; ring
    simp only [map_zero, zero_add, PiLp.inner_apply, Fin.sum_univ_one, Fin.isValue,
      RCLike.inner_apply, conj_trivial, WithLp.ofLp_add, Pi.add_apply, hS', c, hev1, hev2, hi1]
    ring
  simp_rw [hin, intervalIntegral.integral_zero]

end

end Papers.arxiv_1812_07186
