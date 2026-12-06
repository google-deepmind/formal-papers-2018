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

/-!
# Positive Semidefiniteness of Partial Integral Operators (Theorem 3)

Proves the Gram-matrix quadratic form identity `inner_piOp_gramData_eq` and the positivity
theorems `inner_piOp_gramData_nonneg` and `inner_piOp_nonneg_of_inPositiveCone` for operators in
`\Phi_{d_1, d_2}` (Theorem 3, Eq. (15)).

## Main declarations

- `inner_piOp_gramData_eq`: exact identity
  `⟪u, 𝒫_{piOfGramData G} u⟫ = ∫_a^b w(s)ᵀ T w(s) ds`.
- `inner_piOp_gramData_nonneg`: positive semidefiniteness `⟪u, 𝒫_{piOfGramData G} u⟫ ≥ 0`
  whenever `G.T.PosSemidef`.
- `inner_piOp_nonneg_of_inPositiveCone`: positive semidefiniteness `⟪u, 𝒫_K u⟫ ≥ 0` for every
  `K` in `InPositiveCone hab d₁ d₂` (`\Phi_{d_1, d_2}`).

## Source correspondence

- Theorem 3 (Eq. (15), `ifacconf.tex:383-444`): sum-of-squares / Gram-matrix proof of
  `𝒫_{\{P, Q, Qᵀ, S, R₁, R₂\}} ≽ 0`.

## Formalization notes

- Proved for the repaired Gram parameterization `piOfGramData` (`P = (b - a) • T₁₁`, `Z₁(η)` in
  `R₁, R₂`, and unswapped `(T₂₄, T₃₂)` in `R₂`); see `README.md` (`## Formalization Notes` §4) and
  `PositivityErrata.lean` for counterexamples to literal Eq. (15) (`ifacconf.tex:389, 392, 395`).
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped InnerProductSpace Matrix

public section

private lemma inner_toEuclideanLin_left_pos {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℝ)
    (u : StateVec p) (x : StateVec q) :
    ⟪A.toEuclideanLin u, x⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin x⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_transpose_pos, real_inner_comm]

private lemma inner_mat_left_mat_mat {p q r s : ℕ} (A : Matrix (Fin q) (Fin p) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (C : Matrix (Fin r) (Fin s) ℝ)
    (u : StateVec p) (v : StateVec s) :
    ⟪A.toEuclideanLin u, B.toEuclideanLin (C.toEuclideanLin v)⟫_ℝ =
      ⟪u, (Aᵀ * B * C).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_left_pos, ← toEuclideanLin_mul_apply_pos,
    ← toEuclideanLin_mul_apply_pos]

private lemma inner_transpose_mul_self_pos {p q r s : ℕ} (A : Matrix (Fin q) (Fin p) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (C : Matrix (Fin r) (Fin s) ℝ)
    (u : StateVec p) (v : StateVec s) :
    ⟪Bᵀ.toEuclideanLin (A.toEuclideanLin u), C.toEuclideanLin v⟫_ℝ =
      ⟪u, (Aᵀ * B * C).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_left_pos, Matrix.transpose_transpose, inner_mat_left_mat_mat]

private lemma matrixIntervalIntegral_self (c : ℝ) {p q : ℕ}
    (M : ℝ → Matrix (Fin p) (Fin q) ℝ) :
    matrixIntervalIntegral c c M = 0 := by
  ext i j
  rw [matrixIntervalIntegral_apply, intervalIntegral.integral_same, Matrix.zero_apply]

private lemma gram_swap_13 {a b : ℝ} (hab : a ≤ b) {m n d₂ : ℕ}
    (B : Matrix (Fin m) (Fin d₂) ℝ) (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (x₁ : StateVec m) (z : L2State a b n) :
    (∫ s in a..b, ⟪x₁, B.toEuclideanLin (∫ η in a..s, (Z2 s η).toEuclideanLin (z η))⟫_ℝ) =
      ⟪x₁, ∫ s in a..b,
        (matrixIntervalIntegral s b (fun η ↦ B * Z2 η s)).toEuclideanLin (z s)⟫_ℝ := by
  have hBZ : ContinuousOn (Function.uncurry fun s η ↦ B * Z2 s η) (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul continuousOn_const hZ2
  have hBZ_swap : ContinuousOn (Function.uncurry fun s η ↦ B * Z2 η s) (Icc a b ×ˢ Icc a b) :=
    hBZ.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hL : (∫ s in a..b, ⟪x₁, B.toEuclideanLin (∫ η in a..s, (Z2 s η).toEuclideanLin (z η))⟫_ℝ) =
      ∫ s in a..b, ∫ η in a..s, ⟪x₁, (B * Z2 s η).toEuclideanLin (z η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    rw [inner_toEuclideanLin_transpose_pos,
      real_inner_intervalIntegral_right_pos _
        (intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 hZ2 z)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [← inner_toEuclideanLin_transpose_pos, ← toEuclideanLin_mul_apply_pos]
  have hR : ⟪x₁, ∫ s in a..b,
      (matrixIntervalIntegral s b (fun η ↦ B * Z2 η s)).toEuclideanLin (z s)⟫_ℝ =
      ∫ s in a..b, ∫ η in s..b, ⟪x₁, (B * Z2 η s).toEuclideanLin (z s)⟫_ℝ := by
    have hcont : ContinuousOn (fun s ↦ matrixIntervalIntegral s b (fun η ↦ B * Z2 η s)) (Icc a b) :=
      continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_id continuousOn_const
        (fun _ hs ↦ ⟨hs.1, hs.2, le_rfl⟩) hBZ_swap
    rw [real_inner_intervalIntegral_right_pos x₁
      (intervalIntegrable_1d_slice_pos le_rfl hab le_rfl hcont z)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    have hslice : ContinuousOn (fun η ↦ B * Z2 η s) (Icc s b) :=
      (hBZ_swap.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hη ↦ ⟨hs, hη⟩)).mono (Icc_subset_Icc_left hs.1)
    rw [matrixIntervalIntegral_toEuclideanLin (M := fun η ↦ B * Z2 η s)
      (fun i j ↦ ((continuous_apply_apply i j).comp_continuousOn hslice).intervalIntegrable_of_Icc
        hs.2) (z s)]
    exact real_inner_intervalIntegral_right_pos x₁
      ((ContinuousOn.clm_apply
        (continuous_toEuclideanCLM_pos.comp_continuousOn hslice)
        continuousOn_const).intervalIntegrable_of_Icc hs.2)
  rw [hL, hR]
  exact intervalIntegral_swap_le hab (integrableOn_vec_matVec_2d_pos x₁ hBZ z)

private lemma gram_swap_14 {a b : ℝ} (hab : a ≤ b) {m n d₂ : ℕ}
    (B : Matrix (Fin m) (Fin d₂) ℝ) (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (x₁ : StateVec m) (z : L2State a b n) :
    (∫ s in a..b, ⟪x₁, B.toEuclideanLin (∫ η in s..b, (Z2 s η).toEuclideanLin (z η))⟫_ℝ) =
      ⟪x₁, ∫ s in a..b,
        (matrixIntervalIntegral a s (fun η ↦ B * Z2 η s)).toEuclideanLin (z s)⟫_ℝ := by
  have hBZ : ContinuousOn (Function.uncurry fun s η ↦ B * Z2 s η) (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul continuousOn_const hZ2
  have hBZ_swap : ContinuousOn (Function.uncurry fun s η ↦ B * Z2 η s) (Icc a b ×ˢ Icc a b) :=
    hBZ.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hL : (∫ s in a..b, ⟪x₁, B.toEuclideanLin (∫ η in s..b, (Z2 s η).toEuclideanLin (z η))⟫_ℝ) =
      ∫ s in a..b, ∫ η in s..b, ⟪x₁, (B * Z2 s η).toEuclideanLin (z η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    rw [inner_toEuclideanLin_transpose_pos,
      real_inner_intervalIntegral_right_pos _
        (intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl hZ2 z)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [← inner_toEuclideanLin_transpose_pos, ← toEuclideanLin_mul_apply_pos]
  have hR : ⟪x₁, ∫ s in a..b,
      (matrixIntervalIntegral a s (fun η ↦ B * Z2 η s)).toEuclideanLin (z s)⟫_ℝ =
      ∫ s in a..b, ∫ η in a..s, ⟪x₁, (B * Z2 η s).toEuclideanLin (z s)⟫_ℝ := by
    have hcont : ContinuousOn (fun s ↦ matrixIntervalIntegral a s (fun η ↦ B * Z2 η s)) (Icc a b) :=
      continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const continuousOn_id
        (fun _ hs ↦ ⟨le_rfl, hs.1, hs.2⟩) hBZ_swap
    rw [real_inner_intervalIntegral_right_pos x₁
      (intervalIntegrable_1d_slice_pos le_rfl hab le_rfl hcont z)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    have hslice : ContinuousOn (fun η ↦ B * Z2 η s) (Icc a s) :=
      (hBZ_swap.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hη ↦ ⟨hs, hη⟩)).mono (Icc_subset_Icc_right hs.2)
    rw [matrixIntervalIntegral_toEuclideanLin (M := fun η ↦ B * Z2 η s)
      (fun i j ↦ ((continuous_apply_apply i j).comp_continuousOn hslice).intervalIntegrable_of_Icc
        hs.1) (z s)]
    exact real_inner_intervalIntegral_right_pos x₁
      ((ContinuousOn.clm_apply
        (continuous_toEuclideanCLM_pos.comp_continuousOn hslice)
        continuousOn_const).intervalIntegrable_of_Icc hs.1)
  rw [hL, hR]
  exact (intervalIntegral_swap_le hab
    (integrableOn_vec_matVec_2d_fst_pos x₁ hBZ_swap z)).symm

private lemma gram_swap_42 {a b : ℝ} (hab : a ≤ b) {n d₁ d₂ : ℕ}
    (B : Matrix (Fin d₂) (Fin d₁) ℝ)
    (Z1 : ℝ → Matrix (Fin d₁) (Fin n) ℝ) (hZ1 : ContinuousOn Z1 (Icc a b))
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (z : L2State a b n) :
    (∫ s in a..b, ⟪∫ η in s..b, (Z2 s η).toEuclideanLin (z η),
        B.toEuclideanLin ((Z1 s).toEuclideanLin (z s))⟫_ℝ) =
      ∫ s in a..b, ⟪z s, ∫ η in a..s,
        ((Z2 η s)ᵀ * B * Z1 η).toEuclideanLin (z η)⟫_ℝ := by
  have hK : ContinuousOn (Function.uncurry fun s η ↦ (Z2 η s)ᵀ * B * Z1 η)
      (Icc a b ×ˢ Icc a b) := by
    have hZ2_swap : ContinuousOn (Function.uncurry fun s η ↦ Z2 η s) (Icc a b ×ˢ Icc a b) :=
      hZ2.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
    have hZ1_snd : ContinuousOn (fun p : ℝ × ℝ ↦ Z1 p.2) (Icc a b ×ˢ Icc a b) :=
      hZ1.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2)
    exact continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_swap) continuousOn_const) hZ1_snd
  have hL : (∫ s in a..b, ⟪∫ η in s..b, (Z2 s η).toEuclideanLin (z η),
        B.toEuclideanLin ((Z1 s).toEuclideanLin (z s))⟫_ℝ) =
      ∫ s in a..b, ∫ η in s..b, ⟪z η, ((Z2 s η)ᵀ * B * Z1 s).toEuclideanLin (z s)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    rw [real_inner_intervalIntegral_left_pos
      (intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl hZ2 z)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    exact inner_mat_left_mat_mat _ _ _ _ _
  have hR : (∫ s in a..b, ⟪z s, ∫ η in a..s,
        ((Z2 η s)ᵀ * B * Z1 η).toEuclideanLin (z η)⟫_ℝ) =
      ∫ s in a..b, ∫ η in a..s, ⟪z s, ((Z2 η s)ᵀ * B * Z1 η).toEuclideanLin (z η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    exact real_inner_intervalIntegral_right_pos (z s)
      (intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 hK z)
  rw [hL, hR]
  exact (intervalIntegral_swap_le hab (integrableOn_inner_matVec_2d_pos hK z)).symm

private lemma gram_swap_32 {a b : ℝ} (hab : a ≤ b) {n d₁ d₂ : ℕ}
    (B : Matrix (Fin d₂) (Fin d₁) ℝ)
    (Z1 : ℝ → Matrix (Fin d₁) (Fin n) ℝ) (hZ1 : ContinuousOn Z1 (Icc a b))
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (z : L2State a b n) :
    (∫ s in a..b, ⟪∫ η in a..s, (Z2 s η).toEuclideanLin (z η),
        B.toEuclideanLin ((Z1 s).toEuclideanLin (z s))⟫_ℝ) =
      ∫ s in a..b, ⟪z s, ∫ η in s..b,
        ((Z2 η s)ᵀ * B * Z1 η).toEuclideanLin (z η)⟫_ℝ := by
  have hZ2_swap : ContinuousOn (Function.uncurry fun s η ↦ Z2 η s) (Icc a b ×ˢ Icc a b) :=
    hZ2.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hZ1_fst : ContinuousOn (fun p : ℝ × ℝ ↦ Z1 p.1) (Icc a b ×ˢ Icc a b) :=
    hZ1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)
  have hZ1_snd : ContinuousOn (fun p : ℝ × ℝ ↦ Z1 p.2) (Icc a b ×ˢ Icc a b) :=
    hZ1.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2)
  have hK : ContinuousOn (Function.uncurry fun s η ↦ (Z2 η s)ᵀ * B * Z1 η)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_swap) continuousOn_const) hZ1_snd
  have hK_swap : ContinuousOn (Function.uncurry fun s η ↦ ((Z2 s η)ᵀ * B * Z1 s)ᵀ)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_transpose_pos
      (continuousOn_matrix_mul
        (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2) continuousOn_const) hZ1_fst)
  have hL : (∫ s in a..b, ⟪∫ η in a..s, (Z2 s η).toEuclideanLin (z η),
        B.toEuclideanLin ((Z1 s).toEuclideanLin (z s))⟫_ℝ) =
      ∫ s in a..b, ∫ η in a..s, ⟪z η, ((Z2 s η)ᵀ * B * Z1 s).toEuclideanLin (z s)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    rw [real_inner_intervalIntegral_left_pos
      (intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 hZ2 z)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    exact inner_mat_left_mat_mat _ _ _ _ _
  have hR : (∫ s in a..b, ⟪z s, ∫ η in s..b,
        ((Z2 η s)ᵀ * B * Z1 η).toEuclideanLin (z η)⟫_ℝ) =
      ∫ s in a..b, ∫ η in s..b, ⟪z s, ((Z2 η s)ᵀ * B * Z1 η).toEuclideanLin (z η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    exact real_inner_intervalIntegral_right_pos (z s)
      (intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl hK z)
  have hint : IntegrableOn
      (Function.uncurry fun s η ↦ ⟪z η, ((Z2 s η)ᵀ * B * Z1 s).toEuclideanLin (z s)⟫_ℝ)
      (Icc a b ×ˢ Icc a b) := by
    refine (integrableOn_inner_matVec_2d_pos hK_swap z).congr_fun (fun p _ ↦ ?_)
      (measurableSet_Icc.prod measurableSet_Icc)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      inner_toEuclideanLin_transpose_pos, Matrix.transpose_transpose, real_inner_comm]
  rw [hL, hR]
  exact intervalIntegral_swap_le hab hint

private lemma gram_triple_quad_rew {a b : ℝ} (hab : a ≤ b) {n d₂ : ℕ}
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b)) (z : L2State a b n)
    (u₁ w₁ u₂ w₂ : ℝ → ℝ)
    (hb₁ : ∀ θ ∈ Icc a b, a ≤ u₁ θ ∧ u₁ θ ≤ w₁ θ ∧ w₁ θ ≤ b)
    (hb₂ : ∀ θ ∈ Icc a b, a ≤ u₂ θ ∧ u₂ θ ≤ w₂ θ ∧ w₂ θ ≤ b)
    (S : Set (ℝ × (ℝ × ℝ)))
    (hS_iff : ∀ θ ∈ Ioc a b, ∀ s ∈ Ioc a b, ∀ η ∈ Ioc a b, s ≠ θ → η ≠ θ →
      ((θ, (s, η)) ∈ S ↔ s ∈ Ioc (u₁ θ) (w₁ θ) ∧ η ∈ Ioc (u₂ θ) (w₂ θ))) :
    (∫ θ in a..b, ⟪∫ s in (u₁ θ)..(w₁ θ), (Z2 θ s).toEuclideanLin (z s),
        B.toEuclideanLin (∫ η in (u₂ θ)..(w₂ θ), (Z2 θ η).toEuclideanLin (z η))⟫_ℝ) =
      ∫ θ in a..b, ∫ s in Ioc a b, ∫ η in Ioc a b,
        S.indicator (fun q ↦ ⟪z q.2.1,
          ((Z2 q.1 q.2.1)ᵀ * B * Z2 q.1 q.2.2).toEuclideanLin (z q.2.2)⟫_ℝ) (θ, (s, η)) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with θ hθ
  have hθ_ioc : θ ∈ Ioc a b := by rwa [Set.uIoc_of_le hab] at hθ
  have hθ_icc : θ ∈ Icc a b := Ioc_subset_Icc_self hθ_ioc
  obtain ⟨hau₁, huw₁, hw₁b⟩ := hb₁ θ hθ_icc
  obtain ⟨hau₂, huw₂, hw₂b⟩ := hb₂ θ hθ_icc
  rw [real_inner_intervalIntegral_left_pos
    (intervalIntegrable_2d_slice_pos hθ_icc hau₁ huw₁ hw₁b hZ2 z)]
  have hinner : (∫ s in (u₁ θ)..(w₁ θ), ⟪(Z2 θ s).toEuclideanLin (z s),
        B.toEuclideanLin (∫ η in (u₂ θ)..(w₂ θ), (Z2 θ η).toEuclideanLin (z η))⟫_ℝ) =
      ∫ s in (u₁ θ)..(w₁ θ), ∫ η in (u₂ θ)..(w₂ θ), ⟪z s,
        ((Z2 θ s)ᵀ * B * Z2 θ η).toEuclideanLin (z η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [inner_toEuclideanLin_transpose_pos,
      real_inner_intervalIntegral_right_pos _
        (intervalIntegrable_2d_slice_pos hθ_icc hau₂ huw₂ hw₂b hZ2 z)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    exact inner_transpose_mul_self_pos (Z2 θ s) B (Z2 θ η) (z s) (z η)
  rw [hinner, quad_rect_eq_indicator hau₁ huw₁ hw₁b hau₂ huw₂ hw₂b
    (fun s η ↦ (Z2 θ s)ᵀ * B * Z2 θ η) z]
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton θ)] with s hs_ne hs
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton θ)] with η hη_ne hη
  by_cases hmem : (θ, (s, η)) ∈ S
  · have hp := (hS_iff θ hθ_ioc s hs η hη hs_ne hη_ne).mp hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
  · have hp : ¬ (s ∈ Ioc (u₁ θ) (w₁ θ) ∧ η ∈ Ioc (u₂ θ) (w₂ θ)) :=
      mt (hS_iff θ hθ_ioc s hs η hη hs_ne hη_ne).mpr hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hp]

private lemma intervalIntegrable_triple_quad_pos' {a b : ℝ} (hab : a ≤ b) {n d₂ : ℕ}
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b)) (z : L2State a b n)
    (u₁ w₁ u₂ w₂ : ℝ → ℝ)
    (hb₁ : ∀ θ ∈ Icc a b, a ≤ u₁ θ ∧ u₁ θ ≤ w₁ θ ∧ w₁ θ ≤ b)
    (hb₂ : ∀ θ ∈ Icc a b, a ≤ u₂ θ ∧ u₂ θ ≤ w₂ θ ∧ w₂ θ ≤ b)
    (hM : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ (Z2 q.1 q.2.1)ᵀ * B * Z2 q.1 q.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)))
    (hS : MeasurableSet
      {q : ℝ × (ℝ × ℝ) | q.2.1 ∈ Ioc (u₁ q.1) (w₁ q.1) ∧ q.2.2 ∈ Ioc (u₂ q.1) (w₂ q.1)}) :
    IntervalIntegrable (fun θ ↦ ⟪∫ s in (u₁ θ)..(w₁ θ), (Z2 θ s).toEuclideanLin (z s),
        B.toEuclideanLin (∫ η in (u₂ θ)..(w₂ θ), (Z2 θ η).toEuclideanLin (z η))⟫_ℝ)
      volume a b := by
  refine (intervalIntegrable_triple_quad_pos (M := fun θ s η ↦ (Z2 θ s)ᵀ * B * Z2 θ η)
    hab hM z u₁ w₁ u₂ w₂
    (fun θ hθ ↦ hb₁ θ (Ioc_subset_Icc_self hθ))
    (fun θ hθ ↦ hb₂ θ (Ioc_subset_Icc_self hθ)) hS).congr fun θ hθ ↦ ?_
  have hθ_icc : θ ∈ Icc a b := Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hab] at hθ)
  obtain ⟨hau₁, huw₁, hw₁b⟩ := hb₁ θ hθ_icc
  obtain ⟨hau₂, huw₂, hw₂b⟩ := hb₂ θ hθ_icc
  rw [real_inner_intervalIntegral_left_pos
    (intervalIntegrable_2d_slice_pos hθ_icc hau₁ huw₁ hw₁b hZ2 z)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [inner_toEuclideanLin_transpose_pos,
    real_inner_intervalIntegral_right_pos _
      (intervalIntegrable_2d_slice_pos hθ_icc hau₂ huw₂ hw₂b hZ2 z)]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  exact (inner_transpose_mul_self_pos (Z2 θ s) B (Z2 θ η) (z s) (z η)).symm

private lemma intervalIntegrable_inner_transpose_pos {a b : ℝ} {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} (x₁ : StateVec m) (x₂ : L2State a b n)
    (hM : IntervalIntegrable (fun s ↦ (M s).toEuclideanLin (x₂ s)) volume a b) :
    IntervalIntegrable (fun s ↦ ⟪x₂ s, (M s)ᵀ.toEuclideanLin x₁⟫_ℝ) volume a b := by
  have h1 := intervalIntegrable_clm_comp (innerSL ℝ x₁) hM
  have hfn : (fun s ↦ (innerSL ℝ x₁) ((M s).toEuclideanLin (x₂ s))) =
      fun s ↦ ⟪x₂ s, (M s)ᵀ.toEuclideanLin x₁⟫_ℝ := by
    ext s
    rw [innerSL_apply_apply, inner_toEuclideanLin_transpose_pos, real_inner_comm]
  rwa [hfn] at h1

private lemma gramLift_quadForm_integral_eq {a b : ℝ} (hab : a ≤ b) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (u : CoupledState a b m n) :
    (∫ s in a..b, star (gramLift a b G u s) ⬝ᵥ (G.T *ᵥ gramLift a b G u s)) =
      (∫ _ in a..b, ⟪(WithLp.ofLp u).1,
        (G.block gramBlk1 gramBlk1).toEuclideanLin (WithLp.ofLp u).1⟫_ℝ) +
      (∫ s in a..b, ⟪(WithLp.ofLp u).1, (G.block gramBlk1 gramBlk2).toEuclideanLin
        ((G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s))⟫_ℝ) +
      (∫ s in a..b, ⟪(WithLp.ofLp u).1, (G.block gramBlk1 gramBlk3).toEuclideanLin
        (∫ η in a..s, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η))⟫_ℝ) +
      (∫ s in a..b, ⟪(WithLp.ofLp u).1, (G.block gramBlk1 gramBlk4).toEuclideanLin
        (∫ η in s..b, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η))⟫_ℝ) +
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s),
        (G.block gramBlk2 gramBlk1).toEuclideanLin (WithLp.ofLp u).1⟫_ℝ) +
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s),
        (G.block gramBlk2 gramBlk2).toEuclideanLin
          ((G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s))⟫_ℝ) +
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s),
        (G.block gramBlk2 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η))⟫_ℝ) +
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s),
        (G.block gramBlk2 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η))⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η),
        (G.block gramBlk3 gramBlk1).toEuclideanLin (WithLp.ofLp u).1⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η),
        (G.block gramBlk3 gramBlk2).toEuclideanLin
          ((G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s))⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in a..θ, (G.Z2 θ s).toEuclideanLin ((WithLp.ofLp u).2 s),
        (G.block gramBlk3 gramBlk3).toEuclideanLin
          (∫ η in a..θ, (G.Z2 θ η).toEuclideanLin ((WithLp.ofLp u).2 η))⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in a..θ, (G.Z2 θ s).toEuclideanLin ((WithLp.ofLp u).2 s),
        (G.block gramBlk3 gramBlk4).toEuclideanLin
          (∫ η in θ..b, (G.Z2 θ η).toEuclideanLin ((WithLp.ofLp u).2 η))⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η),
        (G.block gramBlk4 gramBlk1).toEuclideanLin (WithLp.ofLp u).1⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η),
        (G.block gramBlk4 gramBlk2).toEuclideanLin
          ((G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s))⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in θ..b, (G.Z2 θ s).toEuclideanLin ((WithLp.ofLp u).2 s),
        (G.block gramBlk4 gramBlk3).toEuclideanLin
          (∫ η in a..θ, (G.Z2 θ η).toEuclideanLin ((WithLp.ofLp u).2 η))⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in θ..b, (G.Z2 θ s).toEuclideanLin ((WithLp.ofLp u).2 s),
        (G.block gramBlk4 gramBlk4).toEuclideanLin
          (∫ η in θ..b, (G.Z2 θ η).toEuclideanLin ((WithLp.ofLp u).2 η))⟫_ℝ) := by
  let x₁ : StateVec m := (WithLp.ofLp u).1
  let x₂ : L2State a b n := (WithLp.ofLp u).2
  have hZ1_fst : ContinuousOn (fun p : ℝ × ℝ ↦ G.Z1 p.1) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)
  have hpt : (fun s ↦ star (gramLift a b G u s) ⬝ᵥ (G.T *ᵥ gramLift a b G u s)) =
      fun s ↦
        ⟪x₁, (G.block gramBlk1 gramBlk1).toEuclideanLin x₁⟫_ℝ +
        ⟪x₁, (G.block gramBlk1 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
        ⟪x₁, (G.block gramBlk1 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪x₁, (G.block gramBlk1 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk1).toEuclideanLin x₁⟫_ℝ +
        ⟪(G.Z1 s).toEuclideanLin (x₂ s),
          (G.block gramBlk2 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
        ⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk1).toEuclideanLin x₁⟫_ℝ +
        ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
        ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk3).toEuclideanLin
            (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk4).toEuclideanLin
            (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk1).toEuclideanLin x₁⟫_ℝ +
        ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
        ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk3).toEuclideanLin
            (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk4).toEuclideanLin
            (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ := by
    ext s
    exact block_quadForm_gramLift a b G u s
  have hmeas_le : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc a p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hmeas_ge : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc p.1 b} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hb_le : ∀ s ∈ Ioc a b, a ≤ a ∧ a ≤ s ∧ s ≤ b := fun _ hs ↦ ⟨le_rfl, hs.1.le, hs.2⟩
  have hb_ge : ∀ s ∈ Ioc a b, a ≤ s ∧ s ≤ b ∧ b ≤ b := fun _ hs ↦ ⟨hs.1.le, hs.2, le_rfl⟩
  have h11_int : IntervalIntegrable
      (fun _ : ℝ ↦ ⟪x₁, (G.block gramBlk1 gramBlk1).toEuclideanLin x₁⟫_ℝ) volume a b :=
    intervalIntegrable_const
  have h12_int : IntervalIntegrable (fun s ↦ ⟪x₁, (G.block gramBlk1 gramBlk2).toEuclideanLin
      ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) volume a b := by
    have hc : ContinuousOn (fun s ↦ G.block gramBlk1 gramBlk2 * G.Z1 s) (Icc a b) :=
      continuousOn_matrix_mul continuousOn_const G.continuousOn_Z1
    exact (intervalIntegrable_clm_comp (innerSL ℝ x₁)
      (intervalIntegrable_1d_slice_pos le_rfl hab le_rfl hc x₂)).congr fun s _ ↦ by
      rw [innerSL_apply_apply, ← toEuclideanLin_mul_apply_pos]
  have h21_int : IntervalIntegrable (fun s ↦ ⟪(G.Z1 s).toEuclideanLin (x₂ s),
      (G.block gramBlk2 gramBlk1).toEuclideanLin x₁⟫_ℝ) volume a b := by
    have h1 := intervalIntegrable_clm_comp
      (innerSL ℝ ((G.block gramBlk2 gramBlk1).toEuclideanLin x₁))
      (intervalIntegrable_1d_slice_pos le_rfl hab le_rfl G.continuousOn_Z1 x₂)
    have hfn : (fun s ↦ (innerSL ℝ ((G.block gramBlk2 gramBlk1).toEuclideanLin x₁))
        ((G.Z1 s).toEuclideanLin (x₂ s))) =
        fun s ↦ ⟪(G.Z1 s).toEuclideanLin (x₂ s),
          (G.block gramBlk2 gramBlk1).toEuclideanLin x₁⟫_ℝ := by
      ext s; rw [innerSL_apply_apply, real_inner_comm]
    rwa [hfn] at h1
  have h22_int : IntervalIntegrable (fun s ↦ ⟪(G.Z1 s).toEuclideanLin (x₂ s),
      (G.block gramBlk2 gramBlk2).toEuclideanLin
        ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) volume a b := by
    have h := (integrableOn_inner_matVec_1d_pos
      (continuousOn_matrix_mul
        (continuousOn_matrix_mul (continuousOn_transpose_pos G.continuousOn_Z1)
          (continuousOn_const : ContinuousOn (fun _ ↦ G.block gramBlk2 gramBlk2) (Icc a b)))
        G.continuousOn_Z1) x₂).mono_set (by rw [Set.uIcc_of_le hab]) |>.intervalIntegrable
    refine h.congr fun s _ ↦ ?_
    exact (inner_mat_left_mat_mat _ _ _ _ _).symm
  have h13_int : IntervalIntegrable (fun s ↦ ⟪x₁, (G.block gramBlk1 gramBlk3).toEuclideanLin
      (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) volume a b := by
    have h := intervalIntegrable_1d_inner_int_pos hab
      ((G.block gramBlk1 gramBlk3)ᵀ.toEuclideanLin x₁) G.continuousOn_Z2 x₂
      (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le
    refine h.congr fun s _ ↦ ?_
    rw [inner_toEuclideanLin_transpose_pos]
  have h14_int : IntervalIntegrable (fun s ↦ ⟪x₁, (G.block gramBlk1 gramBlk4).toEuclideanLin
      (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) volume a b := by
    have h := intervalIntegrable_1d_inner_int_pos hab
      ((G.block gramBlk1 gramBlk4)ᵀ.toEuclideanLin x₁) G.continuousOn_Z2 x₂
      (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge
    refine h.congr fun s _ ↦ ?_
    rw [inner_toEuclideanLin_transpose_pos]
  have h31_int : IntervalIntegrable (fun s ↦ ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
      (G.block gramBlk3 gramBlk1).toEuclideanLin x₁⟫_ℝ) volume a b := by
    have h := intervalIntegrable_1d_inner_int_pos hab
      ((G.block gramBlk3 gramBlk1).toEuclideanLin x₁) G.continuousOn_Z2 x₂
      (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le
    refine h.congr fun s _ ↦ ?_
    rw [real_inner_comm]
  have h41_int : IntervalIntegrable (fun s ↦ ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
      (G.block gramBlk4 gramBlk1).toEuclideanLin x₁⟫_ℝ) volume a b := by
    have h := intervalIntegrable_1d_inner_int_pos hab
      ((G.block gramBlk4 gramBlk1).toEuclideanLin x₁) G.continuousOn_Z2 x₂
      (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge
    refine h.congr fun s _ ↦ ?_
    rw [real_inner_comm]
  have h23_int : IntervalIntegrable (fun s ↦ ⟪(G.Z1 s).toEuclideanLin (x₂ s),
      (G.block gramBlk2 gramBlk3).toEuclideanLin
        (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) volume a b := by
    have hK : ContinuousOn (Function.uncurry fun s η ↦
        (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η) (Icc a b ×ˢ Icc a b) :=
      continuousOn_matrix_mul
        (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst)
          (continuousOn_const : ContinuousOn
            (fun _ : ℝ × ℝ ↦ G.block gramBlk2 gramBlk3) (Icc a b ×ˢ Icc a b)))
        G.continuousOn_Z2
    refine (intervalIntegrable_2d_inner_int_pos hab hK x₂
      (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le hab] at hs
    have hs_icc := Ioc_subset_Icc_self hs
    rw [real_inner_intervalIntegral_right_pos (x₂ s)
        (intervalIntegrable_2d_slice_pos hs_icc le_rfl hs_icc.1 hs_icc.2 hK x₂),
      inner_toEuclideanLin_transpose_pos,
      real_inner_intervalIntegral_right_pos _
        (intervalIntegrable_2d_slice_pos hs_icc le_rfl hs_icc.1 hs_icc.2 G.continuousOn_Z2 x₂)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    exact (inner_transpose_mul_self_pos (G.Z1 s) (G.block gramBlk2 gramBlk3) (G.Z2 s η)
      (x₂ s) (x₂ η)).symm
  have h24_int : IntervalIntegrable (fun s ↦ ⟪(G.Z1 s).toEuclideanLin (x₂ s),
      (G.block gramBlk2 gramBlk4).toEuclideanLin
        (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) volume a b := by
    have hK : ContinuousOn (Function.uncurry fun s η ↦
        (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 s η) (Icc a b ×ˢ Icc a b) :=
      continuousOn_matrix_mul
        (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst)
          (continuousOn_const : ContinuousOn
            (fun _ : ℝ × ℝ ↦ G.block gramBlk2 gramBlk4) (Icc a b ×ˢ Icc a b)))
        G.continuousOn_Z2
    refine (intervalIntegrable_2d_inner_int_pos hab hK x₂
      (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le hab] at hs
    have hs_icc := Ioc_subset_Icc_self hs
    rw [real_inner_intervalIntegral_right_pos (x₂ s)
        (intervalIntegrable_2d_slice_pos hs_icc hs_icc.1 hs_icc.2 le_rfl hK x₂),
      inner_toEuclideanLin_transpose_pos,
      real_inner_intervalIntegral_right_pos _
        (intervalIntegrable_2d_slice_pos hs_icc hs_icc.1 hs_icc.2 le_rfl G.continuousOn_Z2 x₂)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    exact (inner_transpose_mul_self_pos (G.Z1 s) (G.block gramBlk2 gramBlk4) (G.Z2 s η)
      (x₂ s) (x₂ η)).symm
  have h32_int : IntervalIntegrable (fun s ↦ ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
      (G.block gramBlk3 gramBlk2).toEuclideanLin
        ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) volume a b := by
    have hK : ContinuousOn (Function.uncurry fun s η ↦
        (G.Z1 s)ᵀ * (G.block gramBlk3 gramBlk2)ᵀ * G.Z2 s η) (Icc a b ×ˢ Icc a b) :=
      continuousOn_matrix_mul
        (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst)
          (continuousOn_const : ContinuousOn
            (fun _ : ℝ × ℝ ↦ (G.block gramBlk3 gramBlk2)ᵀ) (Icc a b ×ˢ Icc a b)))
        G.continuousOn_Z2
    refine (intervalIntegrable_2d_inner_int_pos hab hK x₂
      (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le hab] at hs
    have hs_icc := Ioc_subset_Icc_self hs
    rw [real_inner_intervalIntegral_left_pos
        (intervalIntegrable_2d_slice_pos hs_icc le_rfl hs_icc.1 hs_icc.2 G.continuousOn_Z2 x₂),
      real_inner_intervalIntegral_right_pos (x₂ s)
        (intervalIntegrable_2d_slice_pos hs_icc le_rfl hs_icc.1 hs_icc.2 hK x₂)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [inner_toEuclideanLin_transpose_pos, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc, real_inner_comm]
    exact (inner_mat_left_mat_mat _ _ _ _ _).symm
  have h42_int : IntervalIntegrable (fun s ↦ ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
      (G.block gramBlk4 gramBlk2).toEuclideanLin
        ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) volume a b := by
    have hK : ContinuousOn (Function.uncurry fun s η ↦
        (G.Z1 s)ᵀ * (G.block gramBlk4 gramBlk2)ᵀ * G.Z2 s η) (Icc a b ×ˢ Icc a b) :=
      continuousOn_matrix_mul
        (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst)
          (continuousOn_const : ContinuousOn
            (fun _ : ℝ × ℝ ↦ (G.block gramBlk4 gramBlk2)ᵀ) (Icc a b ×ˢ Icc a b)))
        G.continuousOn_Z2
    refine (intervalIntegrable_2d_inner_int_pos hab hK x₂
      (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le hab] at hs
    have hs_icc := Ioc_subset_Icc_self hs
    rw [real_inner_intervalIntegral_left_pos
        (intervalIntegrable_2d_slice_pos hs_icc hs_icc.1 hs_icc.2 le_rfl G.continuousOn_Z2 x₂),
      real_inner_intervalIntegral_right_pos (x₂ s)
        (intervalIntegrable_2d_slice_pos hs_icc hs_icc.1 hs_icc.2 le_rfl hK x₂)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [inner_toEuclideanLin_transpose_pos, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc, real_inner_comm]
    exact (inner_mat_left_mat_mat _ _ _ _ _).symm
  have hmeas_lt_fst : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ∈ Ioc a q.1 ∧ q.2.2 ∈ Ioc a q.1} :=
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst measurable_fst)).inter
      ((measurableSet_lt measurable_const measurable_snd.snd).inter
        (measurableSet_le measurable_snd.snd measurable_fst))
  have hmeas_gt_fst : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ∈ Ioc q.1 b ∧ q.2.2 ∈ Ioc q.1 b} :=
    ((measurableSet_lt measurable_fst measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst measurable_const)).inter
      ((measurableSet_lt measurable_fst measurable_snd.snd).inter
        (measurableSet_le measurable_snd.snd measurable_const))
  have hmeas_34 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ∈ Ioc a q.1 ∧ q.2.2 ∈ Ioc q.1 b} :=
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst measurable_fst)).inter
      ((measurableSet_lt measurable_fst measurable_snd.snd).inter
        (measurableSet_le measurable_snd.snd measurable_const))
  have hmeas_43 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ∈ Ioc q.1 b ∧ q.2.2 ∈ Ioc a q.1} :=
    ((measurableSet_lt measurable_fst measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst measurable_const)).inter
      ((measurableSet_lt measurable_const measurable_snd.snd).inter
        (measurableSet_le measurable_snd.snd measurable_fst))
  have h33_int := intervalIntegrable_triple_quad_pos' hab (G.block gramBlk3 gramBlk3)
    G.Z2 G.continuousOn_Z2 x₂ (fun _ ↦ a) (fun s ↦ s) (fun _ ↦ a) (fun s ↦ s)
    (fun _ hθ ↦ ⟨le_rfl, hθ.1, hθ.2⟩) (fun _ hθ ↦ ⟨le_rfl, hθ.1, hθ.2⟩)
    (continuousOn_Z2_quad_triple_pos G.Z2 G.continuousOn_Z2 (G.block gramBlk3 gramBlk3))
    hmeas_lt_fst
  have h34_int := intervalIntegrable_triple_quad_pos' hab (G.block gramBlk3 gramBlk4)
    G.Z2 G.continuousOn_Z2 x₂ (fun _ ↦ a) (fun s ↦ s) (fun s ↦ s) (fun _ ↦ b)
    (fun _ hθ ↦ ⟨le_rfl, hθ.1, hθ.2⟩) (fun _ hθ ↦ ⟨hθ.1, hθ.2, le_rfl⟩)
    (continuousOn_Z2_quad_triple_pos G.Z2 G.continuousOn_Z2 (G.block gramBlk3 gramBlk4))
    hmeas_34
  have h43_int := intervalIntegrable_triple_quad_pos' hab (G.block gramBlk4 gramBlk3)
    G.Z2 G.continuousOn_Z2 x₂ (fun s ↦ s) (fun _ ↦ b) (fun _ ↦ a) (fun s ↦ s)
    (fun _ hθ ↦ ⟨hθ.1, hθ.2, le_rfl⟩) (fun _ hθ ↦ ⟨le_rfl, hθ.1, hθ.2⟩)
    (continuousOn_Z2_quad_triple_pos G.Z2 G.continuousOn_Z2 (G.block gramBlk4 gramBlk3))
    hmeas_43
  have h44_int := intervalIntegrable_triple_quad_pos' hab (G.block gramBlk4 gramBlk4)
    G.Z2 G.continuousOn_Z2 x₂ (fun s ↦ s) (fun _ ↦ b) (fun s ↦ s) (fun _ ↦ b)
    (fun _ hθ ↦ ⟨hθ.1, hθ.2, le_rfl⟩) (fun _ hθ ↦ ⟨hθ.1, hθ.2, le_rfl⟩)
    (continuousOn_Z2_quad_triple_pos G.Z2 G.continuousOn_Z2 (G.block gramBlk4 gramBlk4))
    hmeas_gt_fst
  have hg1_int := ((h11_int.add h12_int).add h13_int).add h14_int
  have hg2_int := ((h21_int.add h22_int).add h23_int).add h24_int
  have hg3_int := ((h31_int.add h32_int).add h33_int).add h34_int
  have hg4_int := ((h41_int.add h42_int).add h43_int).add h44_int
  have hg1_eq : (∫ s in a..b,
      (⟪x₁, (G.block gramBlk1 gramBlk1).toEuclideanLin x₁⟫_ℝ +
        ⟪x₁, (G.block gramBlk1 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
        ⟪x₁, (G.block gramBlk1 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪x₁, (G.block gramBlk1 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ)) =
      (∫ _ in a..b, ⟪x₁, (G.block gramBlk1 gramBlk1).toEuclideanLin x₁⟫_ℝ) +
      (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk2).toEuclideanLin
        ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) +
      (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk3).toEuclideanLin
        (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk4).toEuclideanLin
        (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) := by
    rw [intervalIntegral.integral_add ((h11_int.add h12_int).add h13_int) h14_int,
      intervalIntegral.integral_add (h11_int.add h12_int) h13_int,
      intervalIntegral.integral_add h11_int h12_int]
  have hg2_eq : (∫ s in a..b,
      (⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk1).toEuclideanLin x₁⟫_ℝ +
        ⟪(G.Z1 s).toEuclideanLin (x₂ s),
          (G.block gramBlk2 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
        ⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ)) =
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk1).toEuclideanLin x₁⟫_ℝ) +
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) +
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) := by
    rw [intervalIntegral.integral_add ((h21_int.add h22_int).add h23_int) h24_int,
      intervalIntegral.integral_add (h21_int.add h22_int) h23_int,
      intervalIntegral.integral_add h21_int h22_int]
  have hg3_eq : (∫ s in a..b,
      (⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk1).toEuclideanLin x₁⟫_ℝ +
        ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
        ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk3).toEuclideanLin
            (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk4).toEuclideanLin
            (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ)) =
      (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk3 gramBlk1).toEuclideanLin x₁⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk3 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in a..θ, (G.Z2 θ s).toEuclideanLin (x₂ s),
        (G.block gramBlk3 gramBlk3).toEuclideanLin
          (∫ η in a..θ, (G.Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in a..θ, (G.Z2 θ s).toEuclideanLin (x₂ s),
        (G.block gramBlk3 gramBlk4).toEuclideanLin
          (∫ η in θ..b, (G.Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) := by
    rw [intervalIntegral.integral_add ((h31_int.add h32_int).add h33_int) h34_int,
      intervalIntegral.integral_add (h31_int.add h32_int) h33_int,
      intervalIntegral.integral_add h31_int h32_int]
  have hg4_eq : (∫ s in a..b,
      (⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk1).toEuclideanLin x₁⟫_ℝ +
        ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
        ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk3).toEuclideanLin
            (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
        ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk4).toEuclideanLin
            (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ)) =
      (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk4 gramBlk1).toEuclideanLin x₁⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk4 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in θ..b, (G.Z2 θ s).toEuclideanLin (x₂ s),
        (G.block gramBlk4 gramBlk3).toEuclideanLin
          (∫ η in a..θ, (G.Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in θ..b, (G.Z2 θ s).toEuclideanLin (x₂ s),
        (G.block gramBlk4 gramBlk4).toEuclideanLin
          (∫ η in θ..b, (G.Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) := by
    rw [intervalIntegral.integral_add ((h41_int.add h42_int).add h43_int) h44_int,
      intervalIntegral.integral_add (h41_int.add h42_int) h43_int,
      intervalIntegral.integral_add h41_int h42_int]
  have hpt_grp : (fun s ↦ star (gramLift a b G u s) ⬝ᵥ (G.T *ᵥ gramLift a b G u s)) =
      fun s ↦
        (⟪x₁, (G.block gramBlk1 gramBlk1).toEuclideanLin x₁⟫_ℝ +
          ⟪x₁, (G.block gramBlk1 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
          ⟪x₁, (G.block gramBlk1 gramBlk3).toEuclideanLin
            (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
          ⟪x₁, (G.block gramBlk1 gramBlk4).toEuclideanLin
            (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) +
        (⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk1).toEuclideanLin x₁⟫_ℝ +
          ⟪(G.Z1 s).toEuclideanLin (x₂ s),
            (G.block gramBlk2 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
          ⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk3).toEuclideanLin
            (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
          ⟪(G.Z1 s).toEuclideanLin (x₂ s), (G.block gramBlk2 gramBlk4).toEuclideanLin
            (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) +
        (⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
            (G.block gramBlk3 gramBlk1).toEuclideanLin x₁⟫_ℝ +
          ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
            (G.block gramBlk3 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
          ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
            (G.block gramBlk3 gramBlk3).toEuclideanLin
              (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
          ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
            (G.block gramBlk3 gramBlk4).toEuclideanLin
              (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) +
        (⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
            (G.block gramBlk4 gramBlk1).toEuclideanLin x₁⟫_ℝ +
          ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
            (G.block gramBlk4 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ +
          ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
            (G.block gramBlk4 gramBlk3).toEuclideanLin
              (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ +
          ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
            (G.block gramBlk4 gramBlk4).toEuclideanLin
              (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) := by
    rw [hpt]
    ext s
    simp only [add_assoc]
  rw [hpt_grp, intervalIntegral.integral_add ((hg1_int.add hg2_int).add hg3_int) hg4_int,
    intervalIntegral.integral_add (hg1_int.add hg2_int) hg3_int,
    intervalIntegral.integral_add hg1_int hg2_int, hg1_eq, hg2_eq, hg3_eq, hg4_eq]
  dsimp only [x₁, x₂]
  simp only [add_assoc]

private lemma inner_piOp_quad_expand {a b : ℝ} (hab : a ≤ b) {m n : ℕ}
    (K : PIParams a b m n) (u : CoupledState a b m n) :
    ⟪u, piOp hab K u⟫_ℝ =
      ⟪(WithLp.ofLp u).1, K.P.toEuclideanLin (WithLp.ofLp u).1⟫_ℝ +
      ⟪(WithLp.ofLp u).1, ∫ s in a..b, (K.Q1 s).toEuclideanLin ((WithLp.ofLp u).2 s)⟫_ℝ +
      (∫ s in a..b, ⟪(WithLp.ofLp u).2 s, (K.Q2 s).toEuclideanLin (WithLp.ofLp u).1⟫_ℝ) +
      (∫ s in a..b, ⟪(WithLp.ofLp u).2 s, (K.S s).toEuclideanLin ((WithLp.ofLp u).2 s)⟫_ℝ) +
      (∫ s in a..b, ⟪(WithLp.ofLp u).2 s,
        ∫ η in a..s, (K.R1 s η).toEuclideanLin ((WithLp.ofLp u).2 η)⟫_ℝ) +
      (∫ s in a..b, ⟪(WithLp.ofLp u).2 s,
        ∫ η in s..b, (K.R2 s η).toEuclideanLin ((WithLp.ofLp u).2 η)⟫_ℝ) := by
  let x₁ : StateVec m := (WithLp.ofLp u).1
  let x₂ : L2State a b n := (WithLp.ofLp u).2
  have hsnd : ⟪x₂, (WithLp.ofLp (piOp hab K u)).2⟫_ℝ =
      ∫ s in a..b, ⟪x₂ s, piEvalSnd a b K x₁ x₂ s⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
      intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hae := piOp_apply_snd_ae hab K u
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with s hs_ae hs_ioc
    exact congrArg (inner ℝ (x₂ s)) (hs_ae (Ioc_subset_Icc_self hs_ioc))
  have hmeas_le : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc a p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hmeas_ge : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc p.1 b} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hb_le : ∀ s ∈ Ioc a b, a ≤ a ∧ a ≤ s ∧ s ≤ b := fun _ hs ↦ ⟨le_rfl, hs.1.le, hs.2⟩
  have hb_ge : ∀ s ∈ Ioc a b, a ≤ s ∧ s ≤ b ∧ b ≤ b := fun _ hs ↦ ⟨hs.1.le, hs.2, le_rfl⟩
  have hi_q2 : IntervalIntegrable
      (fun s ↦ ⟪x₂ s, (K.Q2 s).toEuclideanLin x₁⟫_ℝ) volume a b := by
    have h1 := intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
      (continuousOn_transpose_pos K.continuousOn_Q2) x₂
    have h2 : IntervalIntegrable
        (fun s ↦ (innerSL ℝ x₁) ((K.Q2 s)ᵀ.toEuclideanLin (x₂ s))) volume a b :=
      intervalIntegrable_clm_comp (innerSL ℝ x₁) h1
    have hfn : (fun s ↦ (innerSL ℝ x₁) ((K.Q2 s)ᵀ.toEuclideanLin (x₂ s))) =
        fun s ↦ ⟪x₂ s, (K.Q2 s).toEuclideanLin x₁⟫_ℝ := by
      ext s
      rw [innerSL_apply_apply, inner_toEuclideanLin_transpose_pos,
        Matrix.transpose_transpose, real_inner_comm]
    rwa [hfn] at h2
  have hi_s : IntervalIntegrable
      (fun s ↦ ⟪x₂ s, (K.S s).toEuclideanLin (x₂ s)⟫_ℝ) volume a b :=
    ((integrableOn_inner_matVec_1d_pos K.continuousOn_S x₂).mono_set
      (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hi_r1 : IntervalIntegrable
      (fun s ↦ ⟪x₂ s, ∫ η in a..s, (K.R1 s η).toEuclideanLin (x₂ η)⟫_ℝ) volume a b :=
    intervalIntegrable_2d_inner_int_pos hab K.continuousOn_R1 x₂ (fun _ ↦ a) (fun s ↦ s)
      hb_le hmeas_le
  have hi_r2 : IntervalIntegrable
      (fun s ↦ ⟪x₂ s, ∫ η in s..b, (K.R2 s η).toEuclideanLin (x₂ η)⟫_ℝ) volume a b :=
    intervalIntegrable_2d_inner_int_pos hab K.continuousOn_R2 x₂ (fun s ↦ s) (fun _ ↦ b)
      hb_ge hmeas_ge
  rw [WithLp.prod_inner_apply, piOp_apply_fst, piEvalFst_def, inner_add_right, hsnd]
  have hfn : (fun s ↦ ⟪x₂ s, piEvalSnd a b K x₁ x₂ s⟫_ℝ) =
      fun s ↦ ⟪x₂ s, (K.Q2 s).toEuclideanLin x₁⟫_ℝ +
        ⟪x₂ s, (K.S s).toEuclideanLin (x₂ s)⟫_ℝ +
        ⟪x₂ s, ∫ η in a..s, (K.R1 s η).toEuclideanLin (x₂ η)⟫_ℝ +
        ⟪x₂ s, ∫ η in s..b, (K.R2 s η).toEuclideanLin (x₂ η)⟫_ℝ := by
    ext s
    rw [piEvalSnd_def, inner_add_right, inner_add_right, inner_add_right]
  rw [hfn, intervalIntegral.integral_add ((hi_q2.add hi_s).add hi_r1) hi_r2,
    intervalIntegral.integral_add (hi_q2.add hi_s) hi_r1,
    intervalIntegral.integral_add hi_q2 hi_s]
  dsimp only [x₁, x₂]
  ring

private lemma gram_triple_33 {a b : ℝ} (hab : a ≤ b) {n d₂ : ℕ}
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) (x₂ : L2State a b n) :
    (∫ θ in a..b, ⟪∫ s in a..θ, (Z2 θ s).toEuclideanLin (x₂ s),
        B.toEuclideanLin (∫ η in a..θ, (Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) =
      (∫ s in a..b, ⟪x₂ s, ∫ η in a..s,
        (matrixIntervalIntegral s b
          (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ) +
      (∫ s in a..b, ⟪x₂ s, ∫ η in s..b,
        (matrixIntervalIntegral η b
          (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ) := by
  let S₃₃ : Set (ℝ × (ℝ × ℝ)) := {q | q.2.1 < q.1 ∧ q.2.2 < q.1}
  have hS₃₃ : MeasurableSet S₃₃ :=
    (measurableSet_lt measurable_snd.fst measurable_fst).inter
      (measurableSet_lt measurable_snd.snd measurable_fst)
  have hpair := continuousOn_Z2_quad_pair_pos Z2 hZ2 B
  have h_outer₁ := continuousOn_param_matrixIntervalIntegral (a := a) (b := b)
    (S := Icc a b ×ˢ Icc a b) (isCompact_Icc.prod isCompact_Icc)
    (u := Prod.fst) (v := fun _ ↦ b) continuousOn_fst continuousOn_const
    (fun _ hp ↦ ⟨hp.1.1, hp.1.2, le_rfl⟩) hpair
  have hc₁ : ∀ s ∈ Icc a b, ContinuousOn
      (fun η ↦ matrixIntervalIntegral s b (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)) (Icc a b) :=
    fun s hs ↦ by
      simpa only [Function.comp_def, id_eq] using
        h_outer₁.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
          (fun _ hη ↦ ⟨hs, hη⟩)
  have h_outer₂ := continuousOn_param_matrixIntervalIntegral (a := a) (b := b)
    (S := Icc a b ×ˢ Icc a b) (isCompact_Icc.prod isCompact_Icc)
    (u := Prod.snd) (v := fun _ ↦ b) continuousOn_snd continuousOn_const
    (fun _ hp ↦ ⟨hp.2.1, hp.2.2, le_rfl⟩) hpair
  have hc₂ : ∀ s ∈ Icc a b, ContinuousOn
      (fun η ↦ matrixIntervalIntegral η b (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)) (Icc a b) :=
    fun s hs ↦ by
      simpa only [Function.comp_def, id_eq] using
        h_outer₂.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
          (fun _ hη ↦ ⟨hs, hη⟩)
  rw [gram_triple_quad_rew hab B Z2 hZ2 x₂
    (fun _ ↦ a) (fun θ ↦ θ) (fun _ ↦ a) (fun θ ↦ θ)
    (fun _ hθ ↦ ⟨le_rfl, hθ.1, hθ.2⟩) (fun _ hθ ↦ ⟨le_rfl, hθ.1, hθ.2⟩)
    S₃₃ (fun _ _ s hs η hη hs_ne hη_ne ↦
      ⟨fun h ↦ ⟨⟨hs.1, h.1.le⟩, ⟨hη.1, h.2.le⟩⟩,
       fun h ↦ ⟨lt_of_le_of_ne h.1.2 hs_ne, lt_of_le_of_ne h.2.2 hη_ne⟩⟩)]
  exact triple_fubini_kernel
    (M := fun θ s η ↦ (Z2 θ s)ᵀ * B * Z2 θ η)
    hab (continuousOn_Z2_quad_triple_pos Z2 hZ2 B) x₂
    S₃₃ hS₃₃ (fun s _ ↦ s) (fun _ _ ↦ b) (fun _ η ↦ η) (fun _ _ ↦ b)
    (fun _ hs _ hη _ ↦ ⟨hs.1, hs.2, le_rfl⟩)
    (fun _ _ _ hη _ ↦ ⟨hη.1, hη.2, le_rfl⟩)
    hc₁ hc₂
    (fun _ _ _ _ hηs _ hθ ↦ ⟨fun h ↦ ⟨h.1, hθ.2⟩, fun h ↦ ⟨h.1, hηs.trans h.1⟩⟩)
    (fun _ _ _ _ hsη _ hθ ↦ ⟨fun h ↦ ⟨h.2, hθ.2⟩, fun h ↦ ⟨hsη.trans h.1, h.1⟩⟩)

private lemma gram_triple_44 {a b : ℝ} (hab : a ≤ b) {n d₂ : ℕ}
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) (x₂ : L2State a b n) :
    (∫ θ in a..b, ⟪∫ s in θ..b, (Z2 θ s).toEuclideanLin (x₂ s),
        B.toEuclideanLin (∫ η in θ..b, (Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) =
      (∫ s in a..b, ⟪x₂ s, ∫ η in a..s,
        (matrixIntervalIntegral a η
          (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ) +
      (∫ s in a..b, ⟪x₂ s, ∫ η in s..b,
        (matrixIntervalIntegral a s
          (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ) := by
  let S₄₄ : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2}
  have hS₄₄ : MeasurableSet S₄₄ :=
    (measurableSet_le measurable_fst measurable_snd.fst).inter
      (measurableSet_le measurable_fst measurable_snd.snd)
  have hpair := continuousOn_Z2_quad_pair_pos Z2 hZ2 B
  have h_outer₁ := continuousOn_param_matrixIntervalIntegral (a := a) (b := b)
    (S := Icc a b ×ˢ Icc a b) (isCompact_Icc.prod isCompact_Icc)
    (u := fun _ ↦ a) (v := Prod.snd) continuousOn_const continuousOn_snd
    (fun _ hp ↦ ⟨le_rfl, hp.2.1, hp.2.2⟩) hpair
  have hc₁ : ∀ s ∈ Icc a b, ContinuousOn
      (fun η ↦ matrixIntervalIntegral a η (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)) (Icc a b) :=
    fun s hs ↦ by
      simpa only [Function.comp_def, id_eq] using
        h_outer₁.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
          (fun _ hη ↦ ⟨hs, hη⟩)
  have h_outer₂ := continuousOn_param_matrixIntervalIntegral (a := a) (b := b)
    (S := Icc a b ×ˢ Icc a b) (isCompact_Icc.prod isCompact_Icc)
    (u := fun _ ↦ a) (v := Prod.fst) continuousOn_const continuousOn_fst
    (fun _ hp ↦ ⟨le_rfl, hp.1.1, hp.1.2⟩) hpair
  have hc₂ : ∀ s ∈ Icc a b, ContinuousOn
      (fun η ↦ matrixIntervalIntegral a s (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)) (Icc a b) :=
    fun s hs ↦ by
      simpa only [Function.comp_def, id_eq] using
        h_outer₂.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
          (fun _ hη ↦ ⟨hs, hη⟩)
  rw [gram_triple_quad_rew hab B Z2 hZ2 x₂
    (fun θ ↦ θ) (fun _ ↦ b) (fun θ ↦ θ) (fun _ ↦ b)
    (fun _ hθ ↦ ⟨hθ.1, hθ.2, le_rfl⟩) (fun _ hθ ↦ ⟨hθ.1, hθ.2, le_rfl⟩)
    S₄₄ (fun _ _ s hs η hη hs_ne hη_ne ↦
      ⟨fun h ↦ ⟨⟨lt_of_le_of_ne h.1 hs_ne.symm, hs.2⟩,
         ⟨lt_of_le_of_ne h.2 hη_ne.symm, hη.2⟩⟩,
       fun h ↦ ⟨h.1.1.le, h.2.1.le⟩⟩)]
  exact triple_fubini_kernel
    (M := fun θ s η ↦ (Z2 θ s)ᵀ * B * Z2 θ η)
    hab (continuousOn_Z2_quad_triple_pos Z2 hZ2 B) x₂
    S₄₄ hS₄₄ (fun _ _ ↦ a) (fun _ η ↦ η) (fun _ _ ↦ a) (fun s _ ↦ s)
    (fun _ _ _ hη _ ↦ ⟨le_rfl, hη.1, hη.2⟩)
    (fun _ hs _ _ _ ↦ ⟨le_rfl, hs.1, hs.2⟩)
    hc₁ hc₂
    (fun _ _ _ _ hηs _ hθ ↦ ⟨fun h ↦ ⟨hθ.1, h.2⟩, fun h ↦ ⟨h.2.trans hηs.le, h.2⟩⟩)
    (fun _ _ _ _ hsη _ hθ ↦ ⟨fun h ↦ ⟨hθ.1, h.1⟩, fun h ↦ ⟨h.2, h.2.trans hsη.le⟩⟩)

private lemma gram_triple_43 {a b : ℝ} (hab : a ≤ b) {n d₂ : ℕ}
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) (x₂ : L2State a b n) :
    (∫ θ in a..b, ⟪∫ s in θ..b, (Z2 θ s).toEuclideanLin (x₂ s),
        B.toEuclideanLin (∫ η in a..θ, (Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, ∫ η in a..s,
        (matrixIntervalIntegral η s
          (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ := by
  let S₄₃ : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ≤ q.2.1 ∧ q.2.2 < q.1}
  have hS₄₃ : MeasurableSet S₄₃ :=
    (measurableSet_le measurable_fst measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.snd measurable_fst)
  have hzero : (∫ s in a..b, ⟪x₂ s, ∫ η in s..b,
      (matrixIntervalIntegral b b
        (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ) =
      0 := by
    have h0 : ∀ s η, matrixIntervalIntegral b b
        (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η) = 0 :=
      fun s η ↦ matrixIntervalIntegral_self b _
    simp [h0]
  have hmid : ContinuousOn (fun p : ℝ × ℝ ↦
      matrixIntervalIntegral p.2 p.1 (fun θ ↦ (Z2 θ p.1)ᵀ * B * Z2 θ p.2))
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_Z2_mid_integral_pos Z2 hZ2 B Prod.snd Prod.fst continuousOn_snd
      continuousOn_fst (fun _ hp ↦ ⟨hp.2.1, hp.2.2, hp.1.1, hp.1.2⟩)
  have hc₁ : ∀ s ∈ Icc a b, ContinuousOn
      (fun η ↦ matrixIntervalIntegral η s (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)) (Icc a b) :=
    fun s hs ↦ by
      simpa only [Function.comp_def, id_eq] using
        hmid.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
          (fun _ hη ↦ ⟨hs, hη⟩)
  have hc₂ : ∀ s ∈ Icc a b, ContinuousOn
      (fun η ↦ matrixIntervalIntegral b b (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)) (Icc a b) :=
    fun s _ ↦ (continuousOn_const : ContinuousOn
      (fun _ : ℝ ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) (Icc a b)).congr
        fun _ _ ↦ matrixIntervalIntegral_self b _
  rw [gram_triple_quad_rew hab B Z2 hZ2 x₂
    (fun θ ↦ θ) (fun _ ↦ b) (fun _ ↦ a) (fun θ ↦ θ)
    (fun _ hθ ↦ ⟨hθ.1, hθ.2, le_rfl⟩) (fun _ hθ ↦ ⟨le_rfl, hθ.1, hθ.2⟩)
    S₄₃ (fun _ _ s hs η hη hs_ne hη_ne ↦
      ⟨fun h ↦ ⟨⟨lt_of_le_of_ne h.1 hs_ne.symm, hs.2⟩, ⟨hη.1, h.2.le⟩⟩,
       fun h ↦ ⟨h.1.1.le, lt_of_le_of_ne h.2.2 hη_ne⟩⟩)]
  have hfub := triple_fubini_kernel
    (M := fun θ s η ↦ (Z2 θ s)ᵀ * B * Z2 θ η)
    hab (continuousOn_Z2_quad_triple_pos Z2 hZ2 B) x₂
    S₄₃ hS₄₃ (fun _ η ↦ η) (fun s _ ↦ s) (fun _ _ ↦ b) (fun _ _ ↦ b)
    (fun _ hs _ hη hηs ↦ ⟨hη.1, hηs, hs.2⟩)
    (fun _ _ _ _ _ ↦ ⟨hab, le_rfl, le_rfl⟩)
    hc₁ hc₂
    (fun _ _ _ _ _ _ _ ↦ ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩)
    (fun _ _ _ _ hsη _ _ ↦
      ⟨fun h ↦ absurd (h.1.trans_lt hsη) (not_lt.mpr h.2.le),
       fun h ↦ absurd h.1 (not_lt.mpr h.2)⟩)
  rw [hfub, hzero, add_zero]

private lemma gram_triple_34 {a b : ℝ} (hab : a ≤ b) {n d₂ : ℕ}
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) (x₂ : L2State a b n) :
    (∫ θ in a..b, ⟪∫ s in a..θ, (Z2 θ s).toEuclideanLin (x₂ s),
        B.toEuclideanLin (∫ η in θ..b, (Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, ∫ η in s..b,
        (matrixIntervalIntegral s η
          (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ := by
  let S₃₄ : Set (ℝ × (ℝ × ℝ)) := {q | q.2.1 < q.1 ∧ q.1 ≤ q.2.2}
  have hS₃₄ : MeasurableSet S₃₄ :=
    (measurableSet_lt measurable_snd.fst measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd.snd)
  have hzero : (∫ s in a..b, ⟪x₂ s, ∫ η in a..s,
      (matrixIntervalIntegral b b
        (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ) =
      0 := by
    have h0 : ∀ s η, matrixIntervalIntegral b b
        (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η) = 0 :=
      fun s η ↦ matrixIntervalIntegral_self b _
    simp [h0]
  have hmid : ContinuousOn (fun p : ℝ × ℝ ↦
      matrixIntervalIntegral p.1 p.2 (fun θ ↦ (Z2 θ p.1)ᵀ * B * Z2 θ p.2))
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_Z2_mid_integral_pos Z2 hZ2 B Prod.fst Prod.snd continuousOn_fst
      continuousOn_snd (fun _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)
  have hc₁ : ∀ s ∈ Icc a b, ContinuousOn
      (fun η ↦ matrixIntervalIntegral b b (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)) (Icc a b) :=
    fun s _ ↦ (continuousOn_const : ContinuousOn
      (fun _ : ℝ ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) (Icc a b)).congr
        fun _ _ ↦ matrixIntervalIntegral_self b _
  have hc₂ : ∀ s ∈ Icc a b, ContinuousOn
      (fun η ↦ matrixIntervalIntegral s η (fun θ ↦ (Z2 θ s)ᵀ * B * Z2 θ η)) (Icc a b) :=
    fun s hs ↦ by
      simpa only [Function.comp_def, id_eq] using
        hmid.comp ((continuous_const (y := s)).prodMk continuous_id).continuousOn
          (fun _ hη ↦ ⟨hs, hη⟩)
  rw [gram_triple_quad_rew hab B Z2 hZ2 x₂
    (fun _ ↦ a) (fun θ ↦ θ) (fun θ ↦ θ) (fun _ ↦ b)
    (fun _ hθ ↦ ⟨le_rfl, hθ.1, hθ.2⟩) (fun _ hθ ↦ ⟨hθ.1, hθ.2, le_rfl⟩)
    S₃₄ (fun _ _ s hs η hη hs_ne hη_ne ↦
      ⟨fun h ↦ ⟨⟨hs.1, h.1.le⟩, ⟨lt_of_le_of_ne h.2 hη_ne.symm, hη.2⟩⟩,
       fun h ↦ ⟨lt_of_le_of_ne h.1.2 hs_ne, h.2.1.le⟩⟩)]
  have hfub := triple_fubini_kernel
    (M := fun θ s η ↦ (Z2 θ s)ᵀ * B * Z2 θ η)
    hab (continuousOn_Z2_quad_triple_pos Z2 hZ2 B) x₂
    S₃₄ hS₃₄ (fun _ _ ↦ b) (fun _ _ ↦ b) (fun s _ ↦ s) (fun _ η ↦ η)
    (fun _ _ _ _ _ ↦ ⟨hab, le_rfl, le_rfl⟩)
    (fun _ hs _ hη hsη ↦ ⟨hs.1, hsη, hη.2⟩)
    hc₁ hc₂
    (fun _ _ _ _ hηs _ _ ↦
      ⟨fun h ↦ absurd (h.1.trans_le h.2) (not_lt.mpr hηs.le),
       fun h ↦ absurd h.1 (not_lt.mpr h.2)⟩)
    (fun _ _ _ _ _ _ _ ↦ Iff.rfl)
  rw [hfub, hzero, zero_add]

/-- **Theorem 3 (Eq. (15), quadratic form identity)**:
For any symmetric `G = (T, Z₁, Z₂)` and `u = (x, z) ∈ ℝ^m × L₂^n([a, b])`,
`⟪u, 𝒫_{piOfGramData G} u⟫ = ∫_a^b w(s)ᵀ T w(s) ds` where `w(s) = gramLift a b G u s`. -/
theorem inner_piOp_gramData_eq {a b : ℝ} (hab : a ≤ b) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (hT : G.T.IsSymm) (u : CoupledState a b m n) :
    ⟪u, piOp hab (piOfGramData a b G) u⟫_ℝ =
      ∫ s in a..b, star (gramLift a b G u s) ⬝ᵥ (G.T *ᵥ gramLift a b G u s) := by
  let x₁ : StateVec m := (WithLp.ofLp u).1
  let x₂ : L2State a b n := (WithLp.ofLp u).2
  let K := piOfGramData a b G
  have hZ2_swap : ContinuousOn (Function.uncurry fun s η ↦ G.Z2 η s) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z2.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hZ1_fst : ContinuousOn (fun p : ℝ × ℝ ↦ G.Z1 p.1) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)
  have hZ1_snd : ContinuousOn (fun p : ℝ × ℝ ↦ G.Z1 p.2) (Icc a b ×ˢ Icc a b) :=
    G.continuousOn_Z1.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2)
  have hLHS := inner_piOp_quad_expand hab K u
  have h11 : (∫ _ in a..b, ⟪x₁, (G.block gramBlk1 gramBlk1).toEuclideanLin x₁⟫_ℝ) =
      ⟪x₁, K.P.toEuclideanLin x₁⟫_ℝ := by
    dsimp only [K]
    rw [intervalIntegral.integral_const, smul_eq_mul, piOfGramData_P,
      toEuclideanLin_smul_apply_pos, real_inner_smul_right]
  have h12 : (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk2).toEuclideanLin
        ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) =
      ⟪x₁, ∫ s in a..b, (G.block gramBlk1 gramBlk2 * G.Z1 s).toEuclideanLin (x₂ s)⟫_ℝ := by
    have hcont : ContinuousOn (fun s ↦ G.block gramBlk1 gramBlk2 * G.Z1 s) (Icc a b) :=
      continuousOn_matrix_mul continuousOn_const G.continuousOn_Z1
    rw [real_inner_intervalIntegral_right_pos x₁
      (intervalIntegrable_1d_slice_pos le_rfl hab le_rfl hcont x₂)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← toEuclideanLin_mul_apply_pos]
  have h21 : (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk1).toEuclideanLin x₁⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, (G.block gramBlk1 gramBlk2 * G.Z1 s)ᵀ.toEuclideanLin x₁⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [real_inner_comm, inner_toEuclideanLin_transpose_pos, ← toEuclideanLin_mul_apply_pos,
      Matrix.transpose_mul, PositivityGramData.block_transpose G hT, real_inner_comm]
  have h13 : (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk3).toEuclideanLin
        (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) =
      ⟪x₁, ∫ s in a..b, (matrixIntervalIntegral s b
        (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s)).toEuclideanLin (x₂ s)⟫_ℝ :=
    gram_swap_13 hab (G.block gramBlk1 gramBlk3) G.Z2 G.continuousOn_Z2 x₁ x₂
  have h31 : (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk3 gramBlk1).toEuclideanLin x₁⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, (matrixIntervalIntegral s b
        (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s))ᵀ.toEuclideanLin x₁⟫_ℝ := by
    have hsym : (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk3 gramBlk1).toEuclideanLin x₁⟫_ℝ) =
        ∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [real_inner_comm, inner_toEuclideanLin_transpose_pos,
        PositivityGramData.block_transpose G hT]
    rw [hsym, h13, real_inner_intervalIntegral_right_pos x₁]
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [real_inner_comm, inner_toEuclideanLin_transpose_pos, Matrix.transpose_transpose]
    · have hcont : ContinuousOn (fun s ↦ matrixIntervalIntegral s b
          (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s)) (Icc a b) :=
        continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_id continuousOn_const
          (fun _ hs ↦ ⟨hs.1, hs.2, le_rfl⟩)
          (continuousOn_matrix_mul continuousOn_const hZ2_swap)
      exact intervalIntegrable_1d_slice_pos le_rfl hab le_rfl hcont x₂
  have h14 : (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk4).toEuclideanLin
        (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) =
      ⟪x₁, ∫ s in a..b, (matrixIntervalIntegral a s
        (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s)).toEuclideanLin (x₂ s)⟫_ℝ :=
    gram_swap_14 hab (G.block gramBlk1 gramBlk4) G.Z2 G.continuousOn_Z2 x₁ x₂
  have h41 : (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk4 gramBlk1).toEuclideanLin x₁⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, (matrixIntervalIntegral a s
        (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s))ᵀ.toEuclideanLin x₁⟫_ℝ := by
    have hsym : (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
          (G.block gramBlk4 gramBlk1).toEuclideanLin x₁⟫_ℝ) =
        ∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [real_inner_comm, inner_toEuclideanLin_transpose_pos,
        PositivityGramData.block_transpose G hT]
    rw [hsym, h14, real_inner_intervalIntegral_right_pos x₁]
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [real_inner_comm, inner_toEuclideanLin_transpose_pos, Matrix.transpose_transpose]
    · have hcont : ContinuousOn (fun s ↦ matrixIntervalIntegral a s
          (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s)) (Icc a b) :=
        continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const continuousOn_id
          (fun _ hs ↦ ⟨le_rfl, hs.1, hs.2⟩)
          (continuousOn_matrix_mul continuousOn_const hZ2_swap)
      exact intervalIntegrable_1d_slice_pos le_rfl hab le_rfl hcont x₂
  have h22 : (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, (K.S s).toEuclideanLin (x₂ s)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [K]
    conv_lhs =>
      arg 2
      rw [← Matrix.transpose_transpose (G.Z1 s)]
    rw [← inner_toEuclideanLin_transpose_pos, ← toEuclideanLin_mul_apply_pos,
      ← toEuclideanLin_mul_apply_pos, piOfGramData_S]
  have h23 : (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, ∫ η in a..s,
        ((G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η).toEuclideanLin (x₂ η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    have hcont : ContinuousOn (fun η ↦ (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η)
        (Icc a b) :=
      continuousOn_matrix_mul continuousOn_const
        (G.continuousOn_Z2.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hη ↦ ⟨hs, hη⟩))
    rw [inner_toEuclideanLin_transpose_pos,
      real_inner_intervalIntegral_right_pos
        ((G.block gramBlk2 gramBlk3)ᵀ.toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s)))
        (intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 G.continuousOn_Z2 x₂),
      real_inner_intervalIntegral_right_pos (x₂ s)
        (intervalIntegrable_1d_slice_pos le_rfl hs.1 hs.2 hcont x₂)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [← toEuclideanLin_mul_apply_pos,
      ← Matrix.transpose_transpose ((G.block gramBlk2 gramBlk3)ᵀ * G.Z1 s),
      ← inner_toEuclideanLin_transpose_pos, ← toEuclideanLin_mul_apply_pos,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have h42 : (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk4 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, ∫ η in a..s,
        ((G.Z2 η s)ᵀ * G.block gramBlk4 gramBlk2 * G.Z1 η).toEuclideanLin (x₂ η)⟫_ℝ :=
    gram_swap_42 hab (G.block gramBlk4 gramBlk2) G.Z1 G.continuousOn_Z1 G.Z2 G.continuousOn_Z2 x₂
  have h24 : (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, ∫ η in s..b,
        ((G.Z1 s)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 s η).toEuclideanLin (x₂ η)⟫_ℝ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    have hcont : ContinuousOn (fun η ↦ (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 s η)
        (Icc a b) :=
      continuousOn_matrix_mul continuousOn_const
        (G.continuousOn_Z2.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hη ↦ ⟨hs, hη⟩))
    rw [inner_toEuclideanLin_transpose_pos,
      real_inner_intervalIntegral_right_pos
        ((G.block gramBlk2 gramBlk4)ᵀ.toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s)))
        (intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl G.continuousOn_Z2 x₂),
      real_inner_intervalIntegral_right_pos (x₂ s)
        (intervalIntegrable_1d_slice_pos hs.1 hs.2 le_rfl hcont x₂)]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [← toEuclideanLin_mul_apply_pos,
      ← Matrix.transpose_transpose ((G.block gramBlk2 gramBlk4)ᵀ * G.Z1 s),
      ← inner_toEuclideanLin_transpose_pos, ← toEuclideanLin_mul_apply_pos,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have h32 : (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk3 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) =
      ∫ s in a..b, ⟪x₂ s, ∫ η in s..b,
        ((G.Z2 η s)ᵀ * G.block gramBlk3 gramBlk2 * G.Z1 η).toEuclideanLin (x₂ η)⟫_ℝ :=
    gram_swap_32 hab (G.block gramBlk3 gramBlk2) G.Z1 G.continuousOn_Z1 G.Z2 G.continuousOn_Z2 x₂
  have h33 := gram_triple_33 hab G.Z2 G.continuousOn_Z2 (G.block gramBlk3 gramBlk3) x₂
  have h44 := gram_triple_44 hab G.Z2 G.continuousOn_Z2 (G.block gramBlk4 gramBlk4) x₂
  have h43 := gram_triple_43 hab G.Z2 G.continuousOn_Z2 (G.block gramBlk4 gramBlk3) x₂
  have h34 := gram_triple_34 hab G.Z2 G.continuousOn_Z2 (G.block gramBlk3 gramBlk4) x₂
  have hQ1 : (⟪x₁, ∫ s in a..b, (K.Q1 s).toEuclideanLin (x₂ s)⟫_ℝ) =
      (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk2).toEuclideanLin
        ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) +
      (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk3).toEuclideanLin
        (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ s in a..b, ⟪x₁, (G.block gramBlk1 gramBlk4).toEuclideanLin
        (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) := by
    rw [h12, h13, h14]
    have hi1 : IntervalIntegrable
        (fun s ↦ (G.block gramBlk1 gramBlk2 * G.Z1 s).toEuclideanLin (x₂ s)) volume a b :=
      intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
        (continuousOn_matrix_mul continuousOn_const G.continuousOn_Z1) x₂
    have hi2 : IntervalIntegrable (fun s ↦ (matrixIntervalIntegral s b
        (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s)).toEuclideanLin (x₂ s)) volume a b :=
      intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
        (continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_id
          continuousOn_const (fun _ hs ↦ ⟨hs.1, hs.2, le_rfl⟩)
          (continuousOn_matrix_mul continuousOn_const hZ2_swap)) x₂
    have hi3 : IntervalIntegrable (fun s ↦ (matrixIntervalIntegral a s
        (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s)).toEuclideanLin (x₂ s)) volume a b :=
      intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
        (continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
          continuousOn_id (fun _ hs ↦ ⟨le_rfl, hs.1, hs.2⟩)
          (continuousOn_matrix_mul continuousOn_const hZ2_swap)) x₂
    have hfn : (fun s ↦ (K.Q1 s).toEuclideanLin (x₂ s)) =
        fun s ↦ (G.block gramBlk1 gramBlk2 * G.Z1 s).toEuclideanLin (x₂ s) +
          (matrixIntervalIntegral s b
            (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s)).toEuclideanLin (x₂ s) +
          (matrixIntervalIntegral a s
            (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s)).toEuclideanLin (x₂ s) := by
      ext s; simp only [K, piOfGramData_Q1, toEuclideanLin_add_apply_pos]
    rw [hfn, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      inner_add_right, inner_add_right]
  have hQ2 : (∫ s in a..b, ⟪x₂ s, (K.Q2 s).toEuclideanLin x₁⟫_ℝ) =
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk1).toEuclideanLin x₁⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk3 gramBlk1).toEuclideanLin x₁⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk4 gramBlk1).toEuclideanLin x₁⟫_ℝ) := by
    rw [h21, h31, h41]
    have hi1 := intervalIntegrable_inner_transpose_pos
      (M := fun s ↦ G.block gramBlk1 gramBlk2 * G.Z1 s) x₁ x₂
      (intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
        (continuousOn_matrix_mul
          (continuousOn_const : ContinuousOn
            (fun _ : ℝ ↦ G.block gramBlk1 gramBlk2) (Icc a b))
          G.continuousOn_Z1) x₂)
    have hi2 := intervalIntegrable_inner_transpose_pos
      (M := fun s ↦ matrixIntervalIntegral s b
        (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s)) x₁ x₂
      (intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
        (continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_id
          continuousOn_const (fun _ hs ↦ ⟨hs.1, hs.2, le_rfl⟩)
          (continuousOn_matrix_mul
            (continuousOn_const : ContinuousOn
              (fun _ : ℝ × ℝ ↦ G.block gramBlk1 gramBlk3) (Icc a b ×ˢ Icc a b))
            hZ2_swap)) x₂)
    have hi3 := intervalIntegrable_inner_transpose_pos
      (M := fun s ↦ matrixIntervalIntegral a s
        (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s)) x₁ x₂
      (intervalIntegrable_1d_slice_pos le_rfl hab le_rfl
        (continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
          continuousOn_id (fun _ hs ↦ ⟨le_rfl, hs.1, hs.2⟩)
          (continuousOn_matrix_mul
            (continuousOn_const : ContinuousOn
              (fun _ : ℝ × ℝ ↦ G.block gramBlk1 gramBlk4) (Icc a b ×ˢ Icc a b))
            hZ2_swap)) x₂)
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [K, piOfGramData_Q2, piOfGramData_Q1, Matrix.transpose_add,
      toEuclideanLin_add_apply_pos, inner_add_right]
  have hR1 : (∫ s in a..b, ⟪x₂ s, ∫ η in a..s, (K.R1 s η).toEuclideanLin (x₂ η)⟫_ℝ) =
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk3).toEuclideanLin
          (∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk4 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) +
      (∫ s in a..b, ⟪x₂ s, ∫ η in a..s,
        (matrixIntervalIntegral s b
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in θ..b, (G.Z2 θ s).toEuclideanLin (x₂ s),
        (G.block gramBlk4 gramBlk3).toEuclideanLin
          (∫ η in a..θ, (G.Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ s in a..b, ⟪x₂ s, ∫ η in a..s,
        (matrixIntervalIntegral a η
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η)).toEuclideanLin
            (x₂ η)⟫_ℝ) := by
    rw [h23, h42, h43]
    have hK₁ : ContinuousOn
        (Function.uncurry fun s η ↦ (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η)
        (Icc a b ×ˢ Icc a b) := continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst)
        (continuousOn_const : ContinuousOn
          (fun _ : ℝ × ℝ ↦ G.block gramBlk2 gramBlk3) (Icc a b ×ˢ Icc a b)))
      G.continuousOn_Z2
    have hK₂ : ContinuousOn
        (Function.uncurry fun s η ↦ (G.Z2 η s)ᵀ * G.block gramBlk4 gramBlk2 * G.Z1 η)
        (Icc a b ×ˢ Icc a b) := continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_swap)
        (continuousOn_const : ContinuousOn
          (fun _ : ℝ × ℝ ↦ G.block gramBlk4 gramBlk2) (Icc a b ×ˢ Icc a b)))
      hZ1_snd
    have hK₃ : ContinuousOn
        (Function.uncurry fun s η ↦
          matrixIntervalIntegral s b
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η))
        (Icc a b ×ˢ Icc a b) :=
      continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
        continuousOn_fst continuousOn_const (fun _ hp ↦ ⟨hp.1.1, hp.1.2, le_rfl⟩)
        (continuousOn_gram_Z2_quad G (G.block gramBlk3 gramBlk3))
    have hK₄ : ContinuousOn
        (Function.uncurry fun s η ↦
          matrixIntervalIntegral η s
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk3 * G.Z2 θ η))
        (Icc a b ×ˢ Icc a b) :=
      continuousOn_gram_mid_integral G (G.block gramBlk4 gramBlk3)
        Prod.snd Prod.fst continuousOn_snd continuousOn_fst
        (fun _ hp ↦ ⟨hp.2.1, hp.2.2, hp.1.1, hp.1.2⟩)
    have hK₅ : ContinuousOn
        (Function.uncurry fun s η ↦
          matrixIntervalIntegral a η
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η))
        (Icc a b ×ˢ Icc a b) :=
      continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
        continuousOn_const continuousOn_snd (fun _ hp ↦ ⟨le_rfl, hp.2.1, hp.2.2⟩)
        (continuousOn_gram_Z2_quad G (G.block gramBlk4 gramBlk4))
    have hmeas_le : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc a p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have hb_le : ∀ s ∈ Ioc a b, a ≤ a ∧ a ≤ s ∧ s ≤ b := fun _ hs ↦ ⟨le_rfl, hs.1.le, hs.2⟩
    have hi1 :=
      intervalIntegrable_2d_inner_int_pos hab hK₁ x₂ (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le
    have hi2 :=
      intervalIntegrable_2d_inner_int_pos hab hK₂ x₂ (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le
    have hi3 :=
      intervalIntegrable_2d_inner_int_pos hab hK₃ x₂ (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le
    have hi4 :=
      intervalIntegrable_2d_inner_int_pos hab hK₄ x₂ (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le
    have hi5 :=
      intervalIntegrable_2d_inner_int_pos hab hK₅ x₂ (fun _ ↦ a) (fun s ↦ s) hb_le hmeas_le
    rw [← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) hi3,
      ← intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      ← intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    have hs1 := intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 hK₁ x₂
    have hs2 := intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 hK₂ x₂
    have hs3 := intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 hK₃ x₂
    have hs4 := intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 hK₄ x₂
    have hs5 := intervalIntegrable_2d_slice_pos hs le_rfl hs.1 hs.2 hK₅ x₂
    have hfn : (fun η ↦ (K.R1 s η).toEuclideanLin (x₂ η)) =
        fun η ↦ ((G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η).toEuclideanLin (x₂ η) +
          ((G.Z2 η s)ᵀ * G.block gramBlk4 gramBlk2 * G.Z1 η).toEuclideanLin (x₂ η) +
          (matrixIntervalIntegral s b
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η)).toEuclideanLin (x₂ η) +
          (matrixIntervalIntegral η s
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk3 * G.Z2 θ η)).toEuclideanLin (x₂ η) +
          (matrixIntervalIntegral a η
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η)).toEuclideanLin
              (x₂ η) := by
      ext η; simp only [K, piOfGramData_R1, toEuclideanLin_add_apply_pos]
    rw [hfn, intervalIntegral.integral_add (((hs1.add hs2).add hs3).add hs4) hs5,
      intervalIntegral.integral_add ((hs1.add hs2).add hs3) hs4,
      intervalIntegral.integral_add (hs1.add hs2) hs3,
      intervalIntegral.integral_add hs1 hs2,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  have hR2 : (∫ s in a..b, ⟪x₂ s, ∫ η in s..b, (K.R2 s η).toEuclideanLin (x₂ η)⟫_ℝ) =
      (∫ s in a..b, ⟪(G.Z1 s).toEuclideanLin (x₂ s),
        (G.block gramBlk2 gramBlk4).toEuclideanLin
          (∫ η in s..b, (G.Z2 s η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ s in a..b, ⟪∫ η in a..s, (G.Z2 s η).toEuclideanLin (x₂ η),
        (G.block gramBlk3 gramBlk2).toEuclideanLin ((G.Z1 s).toEuclideanLin (x₂ s))⟫_ℝ) +
      (∫ s in a..b, ⟪x₂ s, ∫ η in s..b,
        (matrixIntervalIntegral η b
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η)).toEuclideanLin (x₂ η)⟫_ℝ) +
      (∫ θ in a..b, ⟪∫ s in a..θ, (G.Z2 θ s).toEuclideanLin (x₂ s),
        (G.block gramBlk3 gramBlk4).toEuclideanLin
          (∫ η in θ..b, (G.Z2 θ η).toEuclideanLin (x₂ η))⟫_ℝ) +
      (∫ s in a..b, ⟪x₂ s, ∫ η in s..b,
        (matrixIntervalIntegral a s
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η)).toEuclideanLin
            (x₂ η)⟫_ℝ) := by
    rw [h24, h32, h34]
    have hK₁ : ContinuousOn
        (Function.uncurry fun s η ↦ (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 s η)
        (Icc a b ×ˢ Icc a b) := continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst)
        (continuousOn_const : ContinuousOn
          (fun _ : ℝ × ℝ ↦ G.block gramBlk2 gramBlk4) (Icc a b ×ˢ Icc a b)))
      G.continuousOn_Z2
    have hK₂ : ContinuousOn
        (Function.uncurry fun s η ↦ (G.Z2 η s)ᵀ * G.block gramBlk3 gramBlk2 * G.Z1 η)
        (Icc a b ×ˢ Icc a b) := continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_swap)
        (continuousOn_const : ContinuousOn
          (fun _ : ℝ × ℝ ↦ G.block gramBlk3 gramBlk2) (Icc a b ×ˢ Icc a b)))
      hZ1_snd
    have hK₃ : ContinuousOn
        (Function.uncurry fun s η ↦
          matrixIntervalIntegral η b
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η))
        (Icc a b ×ˢ Icc a b) :=
      continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
        continuousOn_snd continuousOn_const (fun _ hp ↦ ⟨hp.2.1, hp.2.2, le_rfl⟩)
        (continuousOn_gram_Z2_quad G (G.block gramBlk3 gramBlk3))
    have hK₄ : ContinuousOn
        (Function.uncurry fun s η ↦
          matrixIntervalIntegral s η
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk4 * G.Z2 θ η))
        (Icc a b ×ˢ Icc a b) :=
      continuousOn_gram_mid_integral G (G.block gramBlk3 gramBlk4)
        Prod.fst Prod.snd continuousOn_fst continuousOn_snd
        (fun _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)
    have hK₅ : ContinuousOn
        (Function.uncurry fun s η ↦
          matrixIntervalIntegral a s
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η))
        (Icc a b ×ˢ Icc a b) :=
      continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
        continuousOn_const continuousOn_fst (fun _ hp ↦ ⟨le_rfl, hp.1.1, hp.1.2⟩)
        (continuousOn_gram_Z2_quad G (G.block gramBlk4 gramBlk4))
    have hmeas_ge : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc p.1 b} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hb_ge : ∀ s ∈ Ioc a b, a ≤ s ∧ s ≤ b ∧ b ≤ b := fun _ hs ↦ ⟨hs.1.le, hs.2, le_rfl⟩
    have hi1 :=
      intervalIntegrable_2d_inner_int_pos hab hK₁ x₂ (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge
    have hi2 :=
      intervalIntegrable_2d_inner_int_pos hab hK₂ x₂ (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge
    have hi3 :=
      intervalIntegrable_2d_inner_int_pos hab hK₃ x₂ (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge
    have hi4 :=
      intervalIntegrable_2d_inner_int_pos hab hK₄ x₂ (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge
    have hi5 :=
      intervalIntegrable_2d_inner_int_pos hab hK₅ x₂ (fun s ↦ s) (fun _ ↦ b) hb_ge hmeas_ge
    rw [← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) hi3,
      ← intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      ← intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    have hs1 := intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl hK₁ x₂
    have hs2 := intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl hK₂ x₂
    have hs3 := intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl hK₃ x₂
    have hs4 := intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl hK₄ x₂
    have hs5 := intervalIntegrable_2d_slice_pos hs hs.1 hs.2 le_rfl hK₅ x₂
    have hfn : (fun η ↦ (K.R2 s η).toEuclideanLin (x₂ η)) =
        fun η ↦ ((G.Z1 s)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 s η).toEuclideanLin (x₂ η) +
          ((G.Z2 η s)ᵀ * G.block gramBlk3 gramBlk2 * G.Z1 η).toEuclideanLin (x₂ η) +
          (matrixIntervalIntegral η b
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η)).toEuclideanLin (x₂ η) +
          (matrixIntervalIntegral s η
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk4 * G.Z2 θ η)).toEuclideanLin (x₂ η) +
          (matrixIntervalIntegral a s
            (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η)).toEuclideanLin
              (x₂ η) := by
      ext η; simp only [K, piOfGramData_R2, toEuclideanLin_add_apply_pos]
    rw [hfn, intervalIntegral.integral_add (((hs1.add hs2).add hs3).add hs4) hs5,
      intervalIntegral.integral_add ((hs1.add hs2).add hs3) hs4,
      intervalIntegral.integral_add (hs1.add hs2) hs3,
      intervalIntegral.integral_add hs1 hs2,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  have hRHS := gramLift_quadForm_integral_eq hab G u
  dsimp only [x₁, x₂, K] at *
  linarith [hLHS, h11, hQ1, hQ2, h22, hR1, hR2, hRHS]

/-- **Theorem 3 (Eq. (15), positive semidefiniteness for Gram data)**:
If `T ≽ 0`, then `⟪u, 𝒫_{piOfGramData G} u⟫ ≥ 0` for all `u ∈ ℝ^m × L₂^n([a, b])`. -/
theorem inner_piOp_gramData_nonneg {a b : ℝ} (hab : a ≤ b) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (hT : G.T.PosSemidef) (u : CoupledState a b m n) :
    0 ≤ ⟪u, piOp hab (piOfGramData a b G) u⟫_ℝ := by
  rw [inner_piOp_gramData_eq hab G hT.isHermitian u]
  exact intervalIntegral.integral_nonneg hab fun s _ ↦ hT.dotProduct_mulVec_nonneg _

/-- **Theorem 3 (Eq. (15), positive semidefiniteness on `\Phi_{d_1, d_2}`)**:
Every partial integral operator `𝒫_K ∈ \Phi_{d_1, d_2}` satisfies `⟪u, 𝒫_K u⟫ ≥ 0` for all
`u ∈ ℝ^m × L₂^n([a, b])`. -/
theorem inner_piOp_nonneg_of_inPositiveCone {a b : ℝ} (hab : a ≤ b) {m n d₁ d₂ : ℕ}
    {K : PIParams a b m n} (hK : InPositiveCone hab d₁ d₂ K) (u : CoupledState a b m n) :
    0 ≤ ⟪u, piOp hab K u⟫_ℝ := by
  obtain ⟨_, _, G, hT, _, hEq⟩ := (inPositiveCone_def hab d₁ d₂ K).mp hK
  rw [hEq]
  exact inner_piOp_gramData_nonneg hab G hT u

end

end Papers.arxiv_1812_07186
