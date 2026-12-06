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

public import Papers.arxiv_1812_07186.OperatorIdentities
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Gram-Matrix Parameterization and Positive Operator Cone (`\Phi_{d₁, d₂}`)

Defines the block Gram-matrix parameterization `PositivityGramData`, the induced self-adjoint PI
kernel `piOfGramData`, the degree-bounded polynomial cone `InPositiveCone` (`\Phi_{d_1, d_2}` in
Definition 9), the lifted block vector `gramLift`, and Fubini/integrability infrastructure for
Theorem 3 (Eq. (15)).

## Main declarations

- `GramIdx`, `gramBlk1`, `gramBlk2`, `gramBlk3`, `gramBlk4`: block index decomposition
  `Fin m ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₂`.
- `PositivityGramData`, `piOfGramData`: Gram-matrix representation `(T, Z₁(s), Z₂(s, η))` of a
  positive partial integral kernel (Theorem 3, Eq. (15)).
- `IsPolynomialBasis`, `InPositiveCone`: degree-bounded polynomial cone `\Phi_{d_1, d_2}`
  (Definition 9, Eq. (40)).
- `gramLift`: lifted vector
  `w(s) = (x, Z₁(s) z(s), ∫_a^s Z₂(s, η) z(η) dη, ∫_s^b Z₂(s, η) z(η) dη)`.

## Source correspondence

- Theorem 3 (Eq. (15), `ifacconf.tex:383-411`): Gram-matrix characterization of positive PI
  operators.
- Definition 9 (Eq. (40), `ifacconf.tex:897-904`): polynomial positive cone `\Phi_{d_1, d_2}`.

## Formalization notes

- `piOfGramData` applies three local repairs to literal Eq. (15) (`ifacconf.tex:389, 392, 395`):
  (1) `P = (b - a) • T₁₁` instead of `T₁₁`; (2) `Z₁(η)` instead of `Z₁ᵀ(η)` in `R₁` and `R₂`; and
  (3) `(T₂₄, T₃₂)` instead of swapped `(T₃₂, T₂₄)` in `R₂`. See `README.md`
  (`## Formalization Notes` §4) and `PositivityErrata.lean`.
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped InnerProductSpace Matrix

public section

/-- Block index type `Fin m ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₂` for the Gram matrix `T` in Theorem 3. -/
abbrev GramIdx (m d₁ d₂ : ℕ) : Type := Fin m ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₂

/-- Injection of the first block `Fin m` into `GramIdx m d₁ d₂`. -/
def gramBlk1 {m d₁ d₂ : ℕ} (i : Fin m) : GramIdx m d₁ d₂ := Sum.inl i

/-- Injection of the second block `Fin d₁` into `GramIdx m d₁ d₂`. -/
def gramBlk2 {m d₁ d₂ : ℕ} (i : Fin d₁) : GramIdx m d₁ d₂ := Sum.inr (Sum.inl i)

/-- Injection of the third block `Fin d₂` into `GramIdx m d₁ d₂`. -/
def gramBlk3 {m d₁ d₂ : ℕ} (i : Fin d₂) : GramIdx m d₁ d₂ := Sum.inr (Sum.inr (Sum.inl i))

/-- Injection of the fourth block `Fin d₂` into `GramIdx m d₁ d₂`. -/
def gramBlk4 {m d₁ d₂ : ℕ} (i : Fin d₂) : GramIdx m d₁ d₂ := Sum.inr (Sum.inr (Sum.inr i))

@[simp]
theorem gramBlk1_def {m d₁ d₂ : ℕ} (i : Fin m) :
    (gramBlk1 i : GramIdx m d₁ d₂) = Sum.inl i := by rfl

@[simp]
theorem gramBlk2_def {m d₁ d₂ : ℕ} (i : Fin d₁) :
    (gramBlk2 i : GramIdx m d₁ d₂) = Sum.inr (Sum.inl i) := by rfl

@[simp]
theorem gramBlk3_def {m d₁ d₂ : ℕ} (i : Fin d₂) :
    (gramBlk3 i : GramIdx m d₁ d₂) = Sum.inr (Sum.inr (Sum.inl i)) := by rfl

@[simp]
theorem gramBlk4_def {m d₁ d₂ : ℕ} (i : Fin d₂) :
    (gramBlk4 i : GramIdx m d₁ d₂) = Sum.inr (Sum.inr (Sum.inr i)) := by rfl

/-- Gram-matrix data `(T, Z₁, Z₂)` parameterizing a positive partial integral operator on
`ℝ^m × L₂^n([a, b])` as in Theorem 3 (Eq. (15)). -/
structure PositivityGramData (a b : ℝ) (m n d₁ d₂ : ℕ) : Type where
  /-- Symmetric block matrix `T = [T_{ij}]_{i,j=1}^4`. -/
  T : Matrix (GramIdx m d₁ d₂) (GramIdx m d₁ d₂) ℝ
  /-- Basis matrix function `Z₁(s) ∈ ℝ^{d₁ × n}` on `[a, b]`. -/
  Z1 : ℝ → Matrix (Fin d₁) (Fin n) ℝ
  /-- Two-variable basis matrix function `Z₂(s, η) ∈ ℝ^{d₂ × n}` on `[a, b] × [a, b]`. -/
  Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ
  /-- Continuity of `Z₁` on `[a, b]`. -/
  continuousOn_Z1 : ContinuousOn Z1 (Icc a b)
  /-- Joint continuity of `Z₂` on `[a, b] × [a, b]`. -/
  continuousOn_Z2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b)

/-- Extract the `(α, β)` matrix block of `G.T`. -/
def PositivityGramData.block {a b : ℝ} {m n d₁ d₂ : ℕ} (G : PositivityGramData a b m n d₁ d₂)
    {p q : ℕ} (f : Fin p → GramIdx m d₁ d₂) (g : Fin q → GramIdx m d₁ d₂) :
    Matrix (Fin p) (Fin q) ℝ :=
  G.T.submatrix f g

@[simp]
theorem PositivityGramData.block_apply {a b : ℝ} {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) {p q : ℕ} (f : Fin p → GramIdx m d₁ d₂)
    (g : Fin q → GramIdx m d₁ d₂) (i : Fin p) (j : Fin q) :
    G.block f g i j = G.T (f i) (g j) := by rfl

lemma PositivityGramData.block_transpose {a b : ℝ} {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (hT : G.T.IsSymm)
    {p q : ℕ} (f : Fin p → GramIdx m d₁ d₂) (g : Fin q → GramIdx m d₁ d₂) :
    (G.block f g)ᵀ = G.block g f := by
  ext i j
  simp only [PositivityGramData.block, Matrix.transpose_apply, Matrix.submatrix_apply]
  exact congrFun (congrFun hT.eq (g i)) (f j)

lemma continuousOn_transpose_pos {T : Type*} [TopologicalSpace T] {p q : ℕ} {S : Set T}
    {A : T → Matrix (Fin p) (Fin q) ℝ} (hA : ContinuousOn A S) :
    ContinuousOn (fun t ↦ (A t)ᵀ) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (continuous_apply_apply j i).comp_continuousOn hA

private lemma continuousOn_gram_Q1 {a b : ℝ} {m n d₁ d₂ : ℕ}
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

lemma continuousOn_gram_Z2_quad {a b : ℝ} {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (B : Matrix (Fin d₂) (Fin d₂) ℝ) :
    ContinuousOn (Function.uncurry fun (p : ℝ × ℝ) θ ↦ (G.Z2 θ p.1)ᵀ * B * G.Z2 θ p.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) := by
  have hZ2_θs : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ G.Z2 q.2 q.1.1)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
    G.continuousOn_Z2.comp (continuous_snd.prodMk continuous_fst.fst).continuousOn
      (fun _ hq ↦ ⟨hq.2, hq.1.1⟩)
  have hZ2_θη : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ G.Z2 q.2 q.1.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
    G.continuousOn_Z2.comp (continuous_snd.prodMk continuous_fst.snd).continuousOn
      (fun _ hq ↦ ⟨hq.2, hq.1.2⟩)
  exact continuousOn_matrix_mul
    (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_θs) continuousOn_const) hZ2_θη

private lemma continuousOn_param_mid_matrixIntervalIntegral {a b : ℝ} {n : ℕ}
    {f : ℝ × ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : ContinuousOn (Function.uncurry f) ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b))
    (α β : ℝ × ℝ → ℝ) (hα : ContinuousOn α (Icc a b ×ˢ Icc a b))
    (hβ : ContinuousOn β (Icc a b ×ˢ Icc a b))
    (hbounds : ∀ p ∈ Icc a b ×ˢ Icc a b, a ≤ α p ∧ α p ≤ b ∧ a ≤ β p ∧ β p ≤ b) :
    ContinuousOn (fun p : ℝ × ℝ ↦ matrixIntervalIntegral (α p) (β p) (f p))
      (Icc a b ×ˢ Icc a b) := by
  have ha_β := continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
    continuousOn_const hβ (fun p hp ↦ ⟨le_rfl, (hbounds p hp).2.2.1, (hbounds p hp).2.2.2⟩) hf
  have ha_α := continuousOn_param_matrixIntervalIntegral (isCompact_Icc.prod isCompact_Icc)
    continuousOn_const hα (fun p hp ↦ ⟨le_rfl, (hbounds p hp).1, (hbounds p hp).2.1⟩) hf
  refine (ha_β.sub ha_α).congr fun p hp ↦ ?_
  ext i j
  dsimp only [Pi.sub_apply, Matrix.sub_apply, matrixIntervalIntegral_apply]
  have hc : ContinuousOn (fun θ ↦ f p θ i j) (Icc a b) :=
    (continuous_apply_apply i j).comp_continuousOn
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ ↦ ⟨hp, hθ⟩))
  obtain ⟨haα, hαb, haβ, hβb⟩ := hbounds p hp
  have h1 : IntervalIntegrable (fun θ ↦ f p θ i j) volume a (α p) :=
    ContinuousOn.intervalIntegrable_of_Icc haα (hc.mono (Icc_subset_Icc_right hαb))
  have h2 : IntervalIntegrable (fun θ ↦ f p θ i j) volume (α p) (β p) := by
    by_cases hαβ : α p ≤ β p
    · exact ContinuousOn.intervalIntegrable_of_Icc hαβ (hc.mono (Icc_subset_Icc haα hβb))
    · push Not at hαβ
      exact (ContinuousOn.intervalIntegrable_of_Icc hαβ.le
        (hc.mono (Icc_subset_Icc haβ hαb))).symm
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)

lemma continuousOn_gram_mid_integral {a b : ℝ} {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (B : Matrix (Fin d₂) (Fin d₂) ℝ)
    (α β : ℝ × ℝ → ℝ) (hα : ContinuousOn α (Icc a b ×ˢ Icc a b))
    (hβ : ContinuousOn β (Icc a b ×ˢ Icc a b))
    (hbounds : ∀ p ∈ Icc a b ×ˢ Icc a b, a ≤ α p ∧ α p ≤ b ∧ a ≤ β p ∧ β p ≤ b) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      matrixIntervalIntegral (α p) (β p) (fun θ ↦ (G.Z2 θ p.1)ᵀ * B * G.Z2 θ p.2))
      (Icc a b ×ˢ Icc a b) :=
  continuousOn_param_mid_matrixIntervalIntegral (continuousOn_gram_Z2_quad G B) α β hα hβ hbounds

lemma continuousOn_Z2_quad_pair_pos {a b : ℝ} {n d₂ : ℕ}
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) :
    ContinuousOn (Function.uncurry fun (p : ℝ × ℝ) θ ↦ (Z2 θ p.1)ᵀ * B * Z2 θ p.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) := by
  have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Z2 q.2 q.1.1)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
    hZ2.comp (Continuous.prodMk continuous_snd (Continuous.fst continuous_fst)).continuousOn
      (fun _ hq ↦ ⟨hq.2, hq.1.1⟩)
  have h2 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Z2 q.2 q.1.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
    hZ2.comp (Continuous.prodMk continuous_snd (Continuous.snd continuous_fst)).continuousOn
      (fun _ hq ↦ ⟨hq.2, hq.1.2⟩)
  exact continuousOn_matrix_mul
    (continuousOn_matrix_mul (continuousOn_transpose_pos h1) continuousOn_const) h2

lemma continuousOn_Z2_mid_integral_pos {a b : ℝ} {n d₂ : ℕ}
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (B : Matrix (Fin d₂) (Fin d₂) ℝ)
    (α β : ℝ × ℝ → ℝ) (hα : ContinuousOn α (Icc a b ×ˢ Icc a b))
    (hβ : ContinuousOn β (Icc a b ×ˢ Icc a b))
    (hbounds : ∀ p ∈ Icc a b ×ˢ Icc a b, a ≤ α p ∧ α p ≤ b ∧ a ≤ β p ∧ β p ≤ b) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      matrixIntervalIntegral (α p) (β p) (fun θ ↦ (Z2 θ p.1)ᵀ * B * Z2 θ p.2))
      (Icc a b ×ˢ Icc a b) :=
  continuousOn_param_mid_matrixIntervalIntegral
    (continuousOn_Z2_quad_pair_pos Z2 hZ2 B) α β hα hβ hbounds

lemma continuousOn_Z2_quad_triple_pos {a b : ℝ} {n d₂ : ℕ}
    (Z2 : ℝ → ℝ → Matrix (Fin d₂) (Fin n) ℝ)
    (hZ2 : ContinuousOn (Function.uncurry Z2) (Icc a b ×ˢ Icc a b))
    (B : Matrix (Fin d₂) (Fin d₂) ℝ) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ (Z2 q.1 q.2.1)ᵀ * B * Z2 q.1 q.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) := by
  have h1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Z2 q.1 q.2.1)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
    hZ2.comp (Continuous.prodMk continuous_fst (Continuous.fst continuous_snd)).continuousOn
      (fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  have h2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ Z2 q.1 q.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
    hZ2.comp (Continuous.prodMk continuous_fst (Continuous.snd continuous_snd)).continuousOn
      (fun _ hp ↦ ⟨hp.1, hp.2.2⟩)
  exact continuousOn_matrix_mul
    (continuousOn_matrix_mul (continuousOn_transpose_pos h1) continuousOn_const) h2

private lemma continuousOn_gram_R1 {a b : ℝ} {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) :
    ContinuousOn (Function.uncurry fun s η ↦
      (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η +
        (G.Z2 η s)ᵀ * G.block gramBlk4 gramBlk2 * G.Z1 η +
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
      (fun p : ℝ × ℝ ↦ (G.Z2 p.2 p.1)ᵀ * G.block gramBlk4 gramBlk2 * G.Z1 p.2)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_swap) continuousOn_const)
      hZ1_snd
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

private lemma continuousOn_gram_R2 {a b : ℝ} {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) :
    ContinuousOn (Function.uncurry fun s η ↦
      (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 s η +
        (G.Z2 η s)ᵀ * G.block gramBlk3 gramBlk2 * G.Z1 η +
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
      (fun p : ℝ × ℝ ↦ (G.Z1 p.1)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 p.1 p.2)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ1_fst) continuousOn_const)
      G.continuousOn_Z2
  have ht2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ (G.Z2 p.2 p.1)ᵀ * G.block gramBlk3 gramBlk2 * G.Z1 p.2)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos hZ2_swap) continuousOn_const)
      hZ1_snd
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

/-- Construct the self-adjoint PI kernel parameters `(P, Q, Qᵀ, S, R₁, R₂)` generated by
Gram-matrix data `G = (T, Z₁, Z₂)` according to Theorem 3 (Eq. (15)). -/
noncomputable def piOfGramData (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) : PIParams a b m n where
  P := (b - a) • G.block gramBlk1 gramBlk1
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
      (G.Z2 η s)ᵀ * G.block gramBlk4 gramBlk2 * G.Z1 η +
      matrixIntervalIntegral s b
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) +
      matrixIntervalIntegral η s
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk3 * G.Z2 θ η) +
      matrixIntervalIntegral a η
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η)
  R2 := fun s η ↦
    (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 s η +
      (G.Z2 η s)ᵀ * G.block gramBlk3 gramBlk2 * G.Z1 η +
      matrixIntervalIntegral η b
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) +
      matrixIntervalIntegral s η
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk4 * G.Z2 θ η) +
      matrixIntervalIntegral a s
        (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η)
  continuousOn_Q1 := continuousOn_gram_Q1 G
  continuousOn_Q2 := continuousOn_transpose_pos (continuousOn_gram_Q1 G)
  continuousOn_S :=
    continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_transpose_pos G.continuousOn_Z1) continuousOn_const)
      G.continuousOn_Z1
  continuousOn_R1 := continuousOn_gram_R1 G
  continuousOn_R2 := continuousOn_gram_R2 G

@[simp]
theorem piOfGramData_P (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) :
    (piOfGramData a b G).P = (b - a) • G.block gramBlk1 gramBlk1 := by
  rfl

@[simp]
theorem piOfGramData_Q1 (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (s : ℝ) :
    (piOfGramData a b G).Q1 s =
      G.block gramBlk1 gramBlk2 * G.Z1 s +
        matrixIntervalIntegral s b (fun η ↦ G.block gramBlk1 gramBlk3 * G.Z2 η s) +
        matrixIntervalIntegral a s (fun η ↦ G.block gramBlk1 gramBlk4 * G.Z2 η s) := by
  rfl

@[simp]
theorem piOfGramData_Q2 (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (s : ℝ) :
    (piOfGramData a b G).Q2 s = ((piOfGramData a b G).Q1 s)ᵀ := by
  rfl

@[simp]
theorem piOfGramData_S (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (s : ℝ) :
    (piOfGramData a b G).S s = (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk2 * G.Z1 s := by
  rfl

@[simp]
theorem piOfGramData_R1 (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (s η : ℝ) :
    (piOfGramData a b G).R1 s η =
      (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk3 * G.Z2 s η +
        (G.Z2 η s)ᵀ * G.block gramBlk4 gramBlk2 * G.Z1 η +
        matrixIntervalIntegral s b
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) +
        matrixIntervalIntegral η s
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk3 * G.Z2 θ η) +
        matrixIntervalIntegral a η
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η) := by
  rfl

@[simp]
theorem piOfGramData_R2 (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (s η : ℝ) :
    (piOfGramData a b G).R2 s η =
      (G.Z1 s)ᵀ * G.block gramBlk2 gramBlk4 * G.Z2 s η +
        (G.Z2 η s)ᵀ * G.block gramBlk3 gramBlk2 * G.Z1 η +
        matrixIntervalIntegral η b
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk3 * G.Z2 θ η) +
        matrixIntervalIntegral s η
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk3 gramBlk4 * G.Z2 θ η) +
        matrixIntervalIntegral a s
          (fun θ ↦ (G.Z2 θ s)ᵀ * G.block gramBlk4 gramBlk4 * G.Z2 θ η) := by
  rfl

/-- Polynomial degree bound (`deg Z₁ ≤ d₁`, `deg Z₂ ≤ d₂`) on basis matrices with row counts
`(r₁, r₂)` defining the cone `\Phi_{d_1, d_2}` (Definition 9). -/
def IsPolynomialBasis {a b : ℝ} {m n r₁ r₂ : ℕ} (d₁ d₂ : ℕ)
    (G : PositivityGramData a b m n r₁ r₂) : Prop :=
  (∃ Z1Poly : Matrix (Fin r₁) (Fin n) (Polynomial ℝ),
    (∀ i j, (Z1Poly i j).natDegree ≤ d₁) ∧
    G.Z1 = fun s ↦ Z1Poly.map (fun p ↦ p.eval s)) ∧
  (∃ Z2Poly : Matrix (Fin r₂) (Fin n) (MvPolynomial (Fin 2) ℝ),
    (∀ i j, (Z2Poly i j).totalDegree ≤ d₂) ∧
    G.Z2 = fun s η ↦ Z2Poly.map (fun p ↦ MvPolynomial.eval ![s, η] p))

theorem isPolynomialBasis_iff {a b : ℝ} {m n r₁ r₂ : ℕ} (d₁ d₂ : ℕ)
    (G : PositivityGramData a b m n r₁ r₂) :
    IsPolynomialBasis d₁ d₂ G ↔
      (∃ Z1Poly : Matrix (Fin r₁) (Fin n) (Polynomial ℝ),
        (∀ i j, (Z1Poly i j).natDegree ≤ d₁) ∧
        G.Z1 = fun s ↦ Z1Poly.map (fun p ↦ p.eval s)) ∧
      (∃ Z2Poly : Matrix (Fin r₂) (Fin n) (MvPolynomial (Fin 2) ℝ),
        (∀ i j, (Z2Poly i j).totalDegree ≤ d₂) ∧
        G.Z2 = fun s η ↦ Z2Poly.map (fun p ↦ MvPolynomial.eval ![s, η] p)) := by
  rfl

/-- The positive cone `\Phi_{d_1, d_2}` of partial integral operators induced by positive
semidefinite Gram matrices of polynomial basis degrees `(d₁, d₂)` (Definition 9, Eq. (40)). -/
def InPositiveCone {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (d₁ d₂ : ℕ)
    (K : PIParams a b m n) : Prop :=
  ∃ (r₁ r₂ : ℕ) (G : PositivityGramData a b m n r₁ r₂),
    G.T.PosSemidef ∧ IsPolynomialBasis d₁ d₂ G ∧ piOp hab K = piOp hab (piOfGramData a b G)

theorem inPositiveCone_def {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (d₁ d₂ : ℕ)
    (K : PIParams a b m n) :
    InPositiveCone hab d₁ d₂ K ↔
      ∃ (r₁ r₂ : ℕ) (G : PositivityGramData a b m n r₁ r₂),
        G.T.PosSemidef ∧ IsPolynomialBasis d₁ d₂ G ∧
          piOp hab K = piOp hab (piOfGramData a b G) := by
  rfl

/-- Lifted block vector `w(s) = (x, Z₁(s) z(s), ∫_a^s Z₂(s, η) z(η) dη, ∫_s^b Z₂(s, η) z(η) dη)`
in `ℝ^{m + d₁ + 2 d₂}` used in the Gram quadratic form of Theorem 3. -/
noncomputable def gramLift (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (u : CoupledState a b m n) (s : ℝ) :
    EuclideanSpace ℝ (GramIdx m d₁ d₂) :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl i => (WithLp.ofLp u).1.ofLp i
    | Sum.inr (Sum.inl i) => ((G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s)).ofLp i
    | Sum.inr (Sum.inr (Sum.inl i)) =>
        (∫ η in a..s, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η)).ofLp i
    | Sum.inr (Sum.inr (Sum.inr i)) =>
        (∫ η in s..b, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η)).ofLp i

private noncomputable def toEuclideanCLM_pos (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] (StateVec q →L[ℝ] StateVec p) where
  toFun M := M.toEuclideanLin.toContinuousLinearMap
  map_add' M₁ M₂ :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.add_mulVec M₁ M₂ (WithLp.ofLp x))
  map_smul' c M :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.smul_mulVec c M (WithLp.ofLp x))

lemma continuous_toEuclideanCLM_pos {p q : ℕ} :
    Continuous (fun M : Matrix (Fin p) (Fin q) ℝ ↦ M.toEuclideanLin.toContinuousLinearMap) :=
  (toEuclideanCLM_pos p q).continuous_of_finiteDimensional

lemma inner_toEuclideanLin_transpose_pos {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (x : StateVec p) (y : StateVec q) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply]
  ring

lemma real_inner_intervalIntegral_right_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} (x : E) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) :
    ⟪x, ∫ s in a..b, f s⟫_ℝ = ∫ s in a..b, ⟪x, f s⟫_ℝ :=
  ((innerSL ℝ x).intervalIntegral_comp_comm hf).symm

lemma real_inner_intervalIntegral_left_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) (x : E) :
    ⟪∫ s in a..b, f s, x⟫_ℝ = ∫ s in a..b, ⟪f s, x⟫_ℝ := by
  rw [real_inner_comm, real_inner_intervalIntegral_right_pos x hf]
  simp_rw [real_inner_comm]

lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {μ : Measure ℝ} {f : ℝ → E}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f μ a b) :
    IntervalIntegrable (fun s ↦ L (f s)) μ a b :=
  ⟨L.integrableOn_comp hf.1, L.integrableOn_comp hf.2⟩

lemma toEuclideanLin_mul_apply_pos {p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ) (v : StateVec r) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec (WithLp.ofLp v) A B).symm

lemma toEuclideanLin_add_apply_pos {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (v : StateVec q) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v :=
  WithLp.ofLp_injective 2 (Matrix.add_mulVec A B (WithLp.ofLp v))

lemma toEuclideanLin_smul_apply_pos {p q : ℕ} (c : ℝ)
    (A : Matrix (Fin p) (Fin q) ℝ) (v : StateVec q) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v :=
  WithLp.ofLp_injective 2 (Matrix.smul_mulVec c A (WithLp.ofLp v))

lemma block_quadForm_expand {m d₁ d₂ : ℕ}
    (T : Matrix (GramIdx m d₁ d₂) (GramIdx m d₁ d₂) ℝ)
    (v₁ : StateVec m) (v₂ : StateVec d₁) (v₃ v₄ : StateVec d₂) :
    let w : EuclideanSpace ℝ (GramIdx m d₁ d₂) :=
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl i => v₁.ofLp i
        | Sum.inr (Sum.inl i) => v₂.ofLp i
        | Sum.inr (Sum.inr (Sum.inl i)) => v₃.ofLp i
        | Sum.inr (Sum.inr (Sum.inr i)) => v₄.ofLp i
    star w ⬝ᵥ (T *ᵥ w) =
      ⟪v₁, (T.submatrix gramBlk1 gramBlk1).toEuclideanLin v₁⟫_ℝ +
      ⟪v₁, (T.submatrix gramBlk1 gramBlk2).toEuclideanLin v₂⟫_ℝ +
      ⟪v₁, (T.submatrix gramBlk1 gramBlk3).toEuclideanLin v₃⟫_ℝ +
      ⟪v₁, (T.submatrix gramBlk1 gramBlk4).toEuclideanLin v₄⟫_ℝ +
      ⟪v₂, (T.submatrix gramBlk2 gramBlk1).toEuclideanLin v₁⟫_ℝ +
      ⟪v₂, (T.submatrix gramBlk2 gramBlk2).toEuclideanLin v₂⟫_ℝ +
      ⟪v₂, (T.submatrix gramBlk2 gramBlk3).toEuclideanLin v₃⟫_ℝ +
      ⟪v₂, (T.submatrix gramBlk2 gramBlk4).toEuclideanLin v₄⟫_ℝ +
      ⟪v₃, (T.submatrix gramBlk3 gramBlk1).toEuclideanLin v₁⟫_ℝ +
      ⟪v₃, (T.submatrix gramBlk3 gramBlk2).toEuclideanLin v₂⟫_ℝ +
      ⟪v₃, (T.submatrix gramBlk3 gramBlk3).toEuclideanLin v₃⟫_ℝ +
      ⟪v₃, (T.submatrix gramBlk3 gramBlk4).toEuclideanLin v₄⟫_ℝ +
      ⟪v₄, (T.submatrix gramBlk4 gramBlk1).toEuclideanLin v₁⟫_ℝ +
      ⟪v₄, (T.submatrix gramBlk4 gramBlk2).toEuclideanLin v₂⟫_ℝ +
      ⟪v₄, (T.submatrix gramBlk4 gramBlk3).toEuclideanLin v₃⟫_ℝ +
      ⟪v₄, (T.submatrix gramBlk4 gramBlk4).toEuclideanLin v₄⟫_ℝ := by
  dsimp only
  simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.submatrix_apply, gramBlk1, gramBlk2, gramBlk3, gramBlk4,
    mul_add, Finset.sum_add_distrib]
  simp_rw [mul_comm (v₁.ofLp _), mul_comm (v₂.ofLp _), mul_comm (v₃.ofLp _), mul_comm (v₄.ofLp _)]
  abel

theorem block_quadForm_gramLift (a b : ℝ) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (u : CoupledState a b m n) (s : ℝ) :
    let x₁ := (WithLp.ofLp u).1
    let x₂ := (WithLp.ofLp u).2
    star (gramLift a b G u s) ⬝ᵥ (G.T *ᵥ gramLift a b G u s) =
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
  exact block_quadForm_expand G.T (WithLp.ofLp u).1
    ((G.Z1 s).toEuclideanLin ((WithLp.ofLp u).2 s))
    (∫ η in a..s, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η))
    (∫ η in s..b, (G.Z2 s η).toEuclideanLin ((WithLp.ofLp u).2 η))

lemma intervalIntegrable_1d_slice_pos {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) {p q : ℕ} {F : ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hF : ContinuousOn F (Icc a b)) (z : L2State a b q) :
    IntervalIntegrable (fun s ↦ (F s).toEuclideanLin (z s)) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  have hF_op : ContinuousOn (fun s ↦ (F s).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
    continuous_toEuclideanCLM_pos.comp_continuousOn hF
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_op
  set C₀ := max C 0
  have hz_int : IntegrableOn (⇑z) (Icc a b) := (Lp.memLp z).integrable one_le_two
  have hdom : IntegrableOn (fun s ↦ C₀ * ‖z s‖) (Icc a b) := hz_int.norm.const_mul C₀
  refine (hdom.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hau hvb))).mono' ?_ ?_
  · exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hF_op.aestronglyMeasurable measurableSet_Icc).prodMk
        (Lp.aestronglyMeasurable z))).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hau hvb))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_ab : s ∈ Icc a b := Icc_subset_Icc hau hvb (Ioc_subset_Icc_self hs)
    calc ‖(F s).toEuclideanLin (z s)‖
        ≤ ‖(F s).toEuclideanLin.toContinuousLinearMap‖ * ‖z s‖ :=
          (F s).toEuclideanLin.toContinuousLinearMap.le_opNorm (z s)
      _ ≤ C₀ * ‖z s‖ :=
          mul_le_mul_of_nonneg_right ((hC s hs_ab).trans (le_max_left C 0)) (norm_nonneg _)

lemma intervalIntegrable_2d_slice_pos {a b s u v : ℝ} (hs : s ∈ Icc a b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) {p q : ℕ}
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntervalIntegrable (fun η ↦ (K s η).toEuclideanLin (z η)) volume u v :=
  intervalIntegrable_1d_slice_pos hau huv hvb
    (hK.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hη ↦ ⟨hs, hη⟩)) z

lemma integrableOn_inner_matVec_1d_pos {a b : ℝ} {n : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin n) ℝ} (hF : ContinuousOn F (Icc a b)) (z : L2State a b n) :
    IntegrableOn (fun s ↦ ⟪z s, (F s).toEuclideanLin (z s)⟫_ℝ) (Icc a b) := by
  have hF_op : ContinuousOn (fun s ↦ (F s).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
    continuous_toEuclideanCLM_pos.comp_continuousOn hF
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_op
  set C₀ := max C 0
  have hz2 : IntegrableOn (fun s ↦ ‖z s‖ ^ 2) (Icc a b) := by
    have h := (Lp.memLp z).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  refine (hz2.const_mul C₀).mono' ?_ ?_
  · have hFz : AEStronglyMeasurable (fun s ↦ (F s).toEuclideanLin (z s))
        (volume.restrict (Icc a b)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hF_op.aestronglyMeasurable measurableSet_Icc).prodMk (Lp.aestronglyMeasurable z))
    exact continuous_inner.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable z).prodMk hFz)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖⟪z s, (F s).toEuclideanLin (z s)⟫_ℝ‖
        ≤ ‖z s‖ * ‖(F s).toEuclideanLin (z s)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z s‖ * (C₀ * ‖z s‖) :=
          mul_le_mul_of_nonneg_left
            (((F s).toEuclideanLin.toContinuousLinearMap.le_opNorm (z s)).trans
              (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _)))
            (norm_nonneg _)
      _ = C₀ * ‖z s‖ ^ 2 := by ring

private lemma integrableOn_inner_matVec_prod_pos {a b : ℝ} {p q : ℕ}
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b))
    (f : ℝ × ℝ → StateVec p) (g : ℝ × ℝ → StateVec q)
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b ×ˢ Icc a b)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a b ×ˢ Icc a b)))
    (hdom : ∀ C₀ : ℝ, 0 ≤ C₀ →
      IntegrableOn (fun x : ℝ × ℝ ↦ ‖f x‖ * (C₀ * ‖g x‖)) (Icc a b ×ˢ Icc a b)) :
    IntegrableOn (fun x : ℝ × ℝ ↦ ⟪f x, (K x.1 x.2).toEuclideanLin (g x)⟫_ℝ)
      (Icc a b ×ˢ Icc a b) := by
  have hK_op : ContinuousOn
      (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
    continuous_toEuclideanCLM_pos.comp_continuousOn hK
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_op
  set C₀ := max C 0
  refine (hdom C₀ (le_max_right C 0)).mono' ?_ ?_
  · have hKg : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin (g x))
        (volume.restrict (Icc a b ×ˢ Icc a b)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hK_op.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).prodMk hg)
    exact continuous_inner.comp_aestronglyMeasurable (hf.prodMk hKg)
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
    calc ‖⟪f x, (K x.1 x.2).toEuclideanLin (g x)⟫_ℝ‖
        ≤ ‖f x‖ * ‖(K x.1 x.2).toEuclideanLin (g x)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f x‖ * (C₀ * ‖g x‖) :=
          mul_le_mul_of_nonneg_left
            (((K x.1 x.2).toEuclideanLin.toContinuousLinearMap.le_opNorm (g x)).trans
              (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)))
            (norm_nonneg _)

lemma integrableOn_inner_matVec_2d_pos {a b : ℝ} {n : ℕ}
    {K : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b n) :
    IntegrableOn (Function.uncurry fun s η ↦ ⟪z s, (K s η).toEuclideanLin (z η)⟫_ℝ)
      (Icc a b ×ˢ Icc a b) := by
  have hz_int : IntegrableOn (⇑z) (Icc a b) := (Lp.memLp z).integrable one_le_two
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  have hz1 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ z x.1)
      (volume.restrict (Icc a b ×ˢ Icc a b)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (Lp.aestronglyMeasurable z).comp_fst
  have hz2 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ z x.2)
      (volume.restrict (Icc a b ×ˢ Icc a b)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (Lp.aestronglyMeasurable z).comp_snd
  change IntegrableOn (fun x : ℝ × ℝ ↦ ⟪z x.1, (K x.1 x.2).toEuclideanLin (z x.2)⟫_ℝ)
    (Icc a b ×ˢ Icc a b)
  refine integrableOn_inner_matVec_prod_pos hK (fun x ↦ z x.1) (fun x ↦ z x.2) hz1 hz2
    fun C₀ _ ↦ ?_
  have hdom : IntegrableOn (fun x : ℝ × ℝ ↦ C₀ * (‖z x.1‖ * ‖z x.2‖)) (Icc a b ×ˢ Icc a b) := by
    rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (hz_int.norm.mul_prod hz_int.norm).const_mul C₀
  refine hdom.congr_fun (fun x _ ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
  ring

lemma integrableOn_triple_inner_pos {a b : ℝ} {n : ℕ}
    {M : ℝ → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ M q.1 q.2.1 q.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) (z : L2State a b n) :
    IntegrableOn (fun q : ℝ × (ℝ × ℝ) ↦ ⟪z q.2.1, (M q.1 q.2.1 q.2.2).toEuclideanLin (z q.2.2)⟫_ℝ)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) := by
  have hM_op : ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ (M q.1 q.2.1 q.2.2).toEuclideanLin.toContinuousLinearMap)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) :=
    continuous_toEuclideanCLM_pos.comp_continuousOn hM
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hM_op
  set C₀ := max C 0
  have hz_int : IntegrableOn (⇑z) (Icc a b) := (Lp.memLp z).integrable one_le_two
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  let μ := volume.restrict (Icc a b)
  have hdom : IntegrableOn (fun q : ℝ × (ℝ × ℝ) ↦ C₀ * (‖z q.2.1‖ * ‖z q.2.2‖))
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)) := by
    rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.prod_restrict]
    exact ((hz_int.norm.mul_prod hz_int.norm).comp_snd μ).const_mul C₀
  refine hdom.mono' ?_ ?_
  · have hz1 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ z q.2.1)
        (volume.restrict (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod,
        ← MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.prod_restrict]
      exact (Lp.aestronglyMeasurable z).comp_fst.comp_snd
    have hz2 : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ z q.2.2)
        (volume.restrict (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod,
        ← MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.prod_restrict]
      exact (Lp.aestronglyMeasurable z).comp_snd.comp_snd
    have hMz2 : AEStronglyMeasurable
        (fun q : ℝ × (ℝ × ℝ) ↦ (M q.1 q.2.1 q.2.2).toEuclideanLin (z q.2.2))
        (volume.restrict (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hM_op.aestronglyMeasurable
          (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).prodMk hz2)
    exact continuous_inner.comp_aestronglyMeasurable (hz1.prodMk hMz2)
  · filter_upwards [ae_restrict_mem
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))] with q hq
    calc ‖⟪z q.2.1, (M q.1 q.2.1 q.2.2).toEuclideanLin (z q.2.2)⟫_ℝ‖
        ≤ ‖z q.2.1‖ * ‖(M q.1 q.2.1 q.2.2).toEuclideanLin (z q.2.2)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖z q.2.1‖ * (C₀ * ‖z q.2.2‖) :=
          mul_le_mul_of_nonneg_left
            (((M q.1 q.2.1 q.2.2).toEuclideanLin.toContinuousLinearMap.le_opNorm (z q.2.2)).trans
              (mul_le_mul_of_nonneg_right ((hC q hq).trans (le_max_left C 0)) (norm_nonneg _)))
            (norm_nonneg _)
      _ = C₀ * (‖z q.2.1‖ * ‖z q.2.2‖) := by ring

theorem triple_fubini_kernel {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {M : ℝ → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ M q.1 q.2.1 q.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) (z : L2State a b n)
    (S : Set (ℝ × (ℝ × ℝ))) (hS : MeasurableSet S)
    (α₁ β₁ α₂ β₂ : ℝ → ℝ → ℝ)
    (hbounds₁ : ∀ s ∈ Icc a b, ∀ η ∈ Icc a b, η ≤ s →
      a ≤ α₁ s η ∧ α₁ s η ≤ β₁ s η ∧ β₁ s η ≤ b)
    (hbounds₂ : ∀ s ∈ Icc a b, ∀ η ∈ Icc a b, s ≤ η →
      a ≤ α₂ s η ∧ α₂ s η ≤ β₂ s η ∧ β₂ s η ≤ b)
    (hcont₁ : ∀ s ∈ Icc a b,
      ContinuousOn (fun η ↦ matrixIntervalIntegral (α₁ s η) (β₁ s η) (fun θ ↦ M θ s η)) (Icc a b))
    (hcont₂ : ∀ s ∈ Icc a b,
      ContinuousOn (fun η ↦ matrixIntervalIntegral (α₂ s η) (β₂ s η) (fun θ ↦ M θ s η)) (Icc a b))
    (hmem₁ : ∀ s ∈ Ioc a b, ∀ η ∈ Ioc a b, η < s → ∀ θ ∈ Ioc a b,
      (θ, (s, η)) ∈ S ↔ θ ∈ Ioc (α₁ s η) (β₁ s η))
    (hmem₂ : ∀ s ∈ Ioc a b, ∀ η ∈ Ioc a b, s < η → ∀ θ ∈ Ioc a b,
      (θ, (s, η)) ∈ S ↔ θ ∈ Ioc (α₂ s η) (β₂ s η)) :
    (∫ θ in a..b, ∫ s in Ioc a b, ∫ η in Ioc a b,
        S.indicator (fun q ↦ ⟪z q.2.1, (M q.1 q.2.1 q.2.2).toEuclideanLin (z q.2.2)⟫_ℝ)
          (θ, (s, η))) =
      (∫ s in a..b, ⟪z s, ∫ η in a..s,
        (matrixIntervalIntegral (α₁ s η) (β₁ s η) (fun θ ↦ M θ s η)).toEuclideanLin (z η)⟫_ℝ) +
      (∫ s in a..b, ⟪z s, ∫ η in s..b,
        (matrixIntervalIntegral (α₂ s η) (β₂ s η) (fun θ ↦ M θ s η)).toEuclideanLin (z η)⟫_ℝ) := by
  let μ := volume.restrict (Ioc a b)
  let F : ℝ × (ℝ × ℝ) → ℝ :=
    fun q ↦ ⟪z q.2.1, (M q.1 q.2.1 q.2.2).toEuclideanLin (z q.2.2)⟫_ℝ
  have hF_int : Integrable (S.indicator F) (μ.prod (μ.prod μ)) := by
    rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact ((integrableOn_triple_inner_pos hM z).mono_set
      (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))).indicator
      hS
  have hslice_θ : ∀ θ ∈ Ioc a b, Integrable (fun p : ℝ × ℝ ↦ S.indicator F (θ, p)) (μ.prod μ) := by
    intro θ hθ
    have hMθ : ContinuousOn (Function.uncurry fun s η ↦ M θ s η) (Icc a b ×ˢ Icc a b) :=
      hM.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hp ↦ ⟨Ioc_subset_Icc_self hθ, hp⟩)
    have h2d : Integrable (fun p : ℝ × ℝ ↦ F (θ, p)) (μ.prod μ) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (integrableOn_inner_matVec_2d_pos hMθ z).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hmeas : MeasurableSet {p : ℝ × ℝ | (θ, p) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have heq : (fun p : ℝ × ℝ ↦ S.indicator F (θ, p)) =
        {p : ℝ × ℝ | (θ, p) ∈ S}.indicator (fun p ↦ F (θ, p)) := by
      ext p; by_cases hp : (θ, p) ∈ S <;> simp [hp]
    rw [heq]
    exact h2d.indicator hmeas
  have hstep1 : (∫ θ in a..b, ∫ s in Ioc a b, ∫ η in Ioc a b, S.indicator F (θ, (s, η))) =
      ∫ s in Ioc a b, ∫ η in Ioc a b, ∫ θ in Ioc a b, S.indicator F (θ, (s, η)) := by
    rw [intervalIntegral.integral_of_le hab]
    have h1 : (∫ θ in Ioc a b, ∫ s in Ioc a b, ∫ η in Ioc a b, S.indicator F (θ, (s, η))) =
        ∫ θ, ∫ p : ℝ × ℝ, S.indicator F (θ, p) ∂(μ.prod μ) ∂μ := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      exact (MeasureTheory.integral_prod
        (fun p : ℝ × ℝ ↦ S.indicator F (θ, p)) (hslice_θ θ hθ)).symm
    have h2 : (∫ θ, ∫ p : ℝ × ℝ, S.indicator F (θ, p) ∂(μ.prod μ) ∂μ) =
        ∫ p : ℝ × ℝ, ∫ θ, S.indicator F (θ, p) ∂μ ∂(μ.prod μ) :=
      MeasureTheory.integral_integral_swap (f := fun (θ : ℝ) (p : ℝ × ℝ) ↦ S.indicator F (θ, p))
        hF_int
    rw [h1, h2]
    exact MeasureTheory.integral_prod
      (fun p : ℝ × ℝ ↦ ∫ θ, S.indicator F (θ, p) ∂μ) hF_int.integral_prod_right
  have hslice_sη : ∀ s ∈ Ioc a b, ∀ η ∈ Ioc a b,
      Integrable (fun θ ↦ S.indicator F (θ, (s, η))) μ := by
    intro s hs η hη
    have hMsη : ContinuousOn (fun θ ↦ M θ s η) (Icc a b) :=
      hM.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        (fun _ hθ ↦ ⟨hθ, ⟨Ioc_subset_Icc_self hs, Ioc_subset_Icc_self hη⟩⟩)
    have h1d : Integrable (fun θ ↦ F (θ, (s, η))) μ := by
      have hcont : ContinuousOn (fun θ ↦ ⟪z s, (M θ s η).toEuclideanLin (z η)⟫_ℝ) (Icc a b) :=
        ContinuousOn.inner continuousOn_const
          (ContinuousOn.clm_apply
            (continuous_toEuclideanCLM_pos.comp_continuousOn hMsη) continuousOn_const)
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmeas : MeasurableSet {θ : ℝ | (θ, (s, η)) ∈ S} :=
      hS.preimage (measurable_id.prodMk measurable_const)
    have heq : (fun θ ↦ S.indicator F (θ, (s, η))) =
        {θ : ℝ | (θ, (s, η)) ∈ S}.indicator (fun θ ↦ F (θ, (s, η))) := by
      ext θ; by_cases hθ : (θ, (s, η)) ∈ S <;> simp [hθ]
    rw [heq]
    exact h1d.indicator hmeas
  have hinner₁ : ∀ s ∈ Ioc a b, ∀ η ∈ Ioc a b, η < s →
      (∫ θ in Ioc a b, S.indicator F (θ, (s, η))) =
        ⟪z s, (matrixIntervalIntegral (α₁ s η) (β₁ s η) (fun θ ↦ M θ s η)).toEuclideanLin
          (z η)⟫_ℝ := by
    intro s hs η hη hηs
    obtain ⟨haα, hαβ, hβb⟩ := hbounds₁ s (Ioc_subset_Icc_self hs) η (Ioc_subset_Icc_self hη) hηs.le
    have hMsη : ContinuousOn (fun θ ↦ M θ s η) (Icc a b) :=
      hM.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        (fun _ hθ ↦ ⟨hθ, ⟨Ioc_subset_Icc_self hs, Ioc_subset_Icc_self hη⟩⟩)
    have hcongr : (∫ θ in Ioc a b, S.indicator F (θ, (s, η))) =
        ∫ θ in Ioc a b, (Ioc (α₁ s η) (β₁ s η)).indicator (fun θ ↦ F (θ, (s, η))) θ := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      by_cases hθS : (θ, (s, η)) ∈ S
      · have hθI : θ ∈ Ioc (α₁ s η) (β₁ s η) := (hmem₁ s hs η hη hηs θ hθ).mp hθS
        simp [hθS, hθI]
      · have hθI : θ ∉ Ioc (α₁ s η) (β₁ s η) := mt (hmem₁ s hs η hη hηs θ hθ).mpr hθS
        simp [hθS, hθI]
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc haα hβb), ← intervalIntegral.integral_of_le hαβ]
    have hint : IntervalIntegrable (fun θ ↦ (M θ s η).toEuclideanLin (z η)) volume
        (α₁ s η) (β₁ s η) :=
      (ContinuousOn.clm_apply
        (continuous_toEuclideanCLM_pos.comp_continuousOn
          (hMsη.mono (Icc_subset_Icc haα hβb))) continuousOn_const).intervalIntegrable_of_Icc hαβ
    rw [← real_inner_intervalIntegral_right_pos (z s) hint,
      ← matrixIntervalIntegral_toEuclideanLin (M := fun θ ↦ M θ s η)
        (fun i j ↦ ((continuous_apply_apply i j).comp_continuousOn
          (hMsη.mono (Icc_subset_Icc haα hβb))).intervalIntegrable_of_Icc hαβ) (z η)]
  have hinner₂ : ∀ s ∈ Ioc a b, ∀ η ∈ Ioc a b, s < η →
      (∫ θ in Ioc a b, S.indicator F (θ, (s, η))) =
        ⟪z s, (matrixIntervalIntegral (α₂ s η) (β₂ s η) (fun θ ↦ M θ s η)).toEuclideanLin
          (z η)⟫_ℝ := by
    intro s hs η hη hsη
    obtain ⟨haα, hαβ, hβb⟩ := hbounds₂ s (Ioc_subset_Icc_self hs) η (Ioc_subset_Icc_self hη) hsη.le
    have hMsη : ContinuousOn (fun θ ↦ M θ s η) (Icc a b) :=
      hM.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        (fun _ hθ ↦ ⟨hθ, ⟨Ioc_subset_Icc_self hs, Ioc_subset_Icc_self hη⟩⟩)
    have hcongr : (∫ θ in Ioc a b, S.indicator F (θ, (s, η))) =
        ∫ θ in Ioc a b, (Ioc (α₂ s η) (β₂ s η)).indicator (fun θ ↦ F (θ, (s, η))) θ := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      by_cases hθS : (θ, (s, η)) ∈ S
      · have hθI : θ ∈ Ioc (α₂ s η) (β₂ s η) := (hmem₂ s hs η hη hsη θ hθ).mp hθS
        simp [hθS, hθI]
      · have hθI : θ ∉ Ioc (α₂ s η) (β₂ s η) := mt (hmem₂ s hs η hη hsη θ hθ).mpr hθS
        simp [hθS, hθI]
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc haα hβb), ← intervalIntegral.integral_of_le hαβ]
    have hint : IntervalIntegrable (fun θ ↦ (M θ s η).toEuclideanLin (z η)) volume
        (α₂ s η) (β₂ s η) :=
      (ContinuousOn.clm_apply
        (continuous_toEuclideanCLM_pos.comp_continuousOn
          (hMsη.mono (Icc_subset_Icc haα hβb))) continuousOn_const).intervalIntegrable_of_Icc hαβ
    rw [← real_inner_intervalIntegral_right_pos (z s) hint,
      ← matrixIntervalIntegral_toEuclideanLin (M := fun θ ↦ M θ s η)
        (fun i j ↦ ((continuous_apply_apply i j).comp_continuousOn
          (hMsη.mono (Icc_subset_Icc haα hβb))).intervalIntegrable_of_Icc hαβ) (z η)]
  have houter : (∫ s in Ioc a b, ∫ η in Ioc a b, ∫ θ in Ioc a b, S.indicator F (θ, (s, η))) =
      (∫ s in Ioc a b, ⟪z s, ∫ η in a..s,
        (matrixIntervalIntegral (α₁ s η) (β₁ s η) (fun θ ↦ M θ s η)).toEuclideanLin (z η)⟫_ℝ) +
      (∫ s in Ioc a b, ⟪z s, ∫ η in s..b,
        (matrixIntervalIntegral (α₂ s η) (β₂ s η) (fun θ ↦ M θ s η)).toEuclideanLin (z η)⟫_ℝ) := by
    let S₁ : Set (ℝ × (ℝ × ℝ)) := S ∩ {q | q.2.2 ≤ q.2.1}
    let S₂ : Set (ℝ × (ℝ × ℝ)) := S ∩ {q | q.2.1 < q.2.2}
    have hS₁ : MeasurableSet S₁ := hS.inter (measurableSet_le measurable_snd.snd measurable_snd.fst)
    have hS₂ : MeasurableSet S₂ := hS.inter (measurableSet_lt measurable_snd.fst measurable_snd.snd)
    have hF₁ : Integrable (S₁.indicator F) (μ.prod (μ.prod μ)) := by
      have h := hF_int.indicator hS₁
      rwa [Set.indicator_indicator, inter_eq_left.mpr inter_subset_left] at h
    have hF₂ : Integrable (S₂.indicator F) (μ.prod (μ.prod μ)) := by
      have h := hF_int.indicator hS₂
      rwa [Set.indicator_indicator, inter_eq_left.mpr inter_subset_left] at h
    have hG₁ : Integrable (fun p : ℝ × ℝ ↦ ∫ θ, S₁.indicator F (θ, p) ∂μ) (μ.prod μ) :=
      hF₁.integral_prod_right
    have hG₂ : Integrable (fun p : ℝ × ℝ ↦ ∫ θ, S₂.indicator F (θ, p) ∂μ) (μ.prod μ) :=
      hF₂.integral_prod_right
    have hI₁ : Integrable (fun s ↦ ∫ η, ∫ θ, S₁.indicator F (θ, (s, η)) ∂μ ∂μ) μ :=
      hG₁.integral_prod_left
    have hI₂ : Integrable (fun s ↦ ∫ η, ∫ θ, S₂.indicator F (θ, (s, η)) ∂μ ∂μ) μ :=
      hG₂.integral_prod_left
    have hsplit_ae : ∀ᵐ s ∂μ,
        (∫ η in Ioc a b, ∫ θ in Ioc a b, S.indicator F (θ, (s, η))) =
          (∫ η in Ioc a b, ∫ θ in Ioc a b, S₁.indicator F (θ, (s, η))) +
          (∫ η in Ioc a b, ∫ θ in Ioc a b, S₂.indicator F (θ, (s, η))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hG₁.prod_right_ae,
        hG₂.prod_right_ae] with s hs hi1 hi2
      rw [← MeasureTheory.integral_add hi1 hi2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      have h1 : Integrable (fun θ ↦ S₁.indicator F (θ, (s, η))) μ := by
        by_cases hηs : η ≤ s
        · have heq : (fun θ ↦ S₁.indicator F (θ, (s, η))) =
              (fun θ ↦ S.indicator F (θ, (s, η))) := by
            ext θ; by_cases hθS : (θ, (s, η)) ∈ S <;> simp [S₁, hθS, hηs]
          rw [heq]; exact hslice_sη s hs η hη
        · have heq : (fun θ ↦ S₁.indicator F (θ, (s, η))) = 0 := by
            ext θ; simp [S₁, hηs]
          rw [heq]; exact integrable_zero _ _ _
      have h2 : Integrable (fun θ ↦ S₂.indicator F (θ, (s, η))) μ := by
        by_cases hsη : s < η
        · have heq : (fun θ ↦ S₂.indicator F (θ, (s, η))) =
              (fun θ ↦ S.indicator F (θ, (s, η))) := by
            ext θ; by_cases hθS : (θ, (s, η)) ∈ S <;> simp [S₂, hθS, hsη]
          rw [heq]; exact hslice_sη s hs η hη
        · have heq : (fun θ ↦ S₂.indicator F (θ, (s, η))) = 0 := by
            ext θ; simp [S₂, hsη]
          rw [heq]; exact integrable_zero _ _ _
      rw [← MeasureTheory.integral_add h1 h2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      by_cases hθS : (θ, (s, η)) ∈ S <;> by_cases hηs : η ≤ s
      · have hnot : ¬ s < η := not_lt.mpr hηs
        simp [S₁, S₂, hθS, hηs, hnot]
      · have hlt : s < η := lt_of_not_ge hηs
        simp [S₁, S₂, hθS, hηs, hlt]
      · simp [S₁, S₂, hθS]
      · simp [S₁, S₂, hθS]
    rw [MeasureTheory.integral_congr_ae hsplit_ae, MeasureTheory.integral_add hI₁ hI₂]
    congr 1
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_mem := Set.mem_Ioc.mp hs
      have hs_ab := Ioc_subset_Icc_self hs
      have hae : (fun η ↦ ∫ θ in Ioc a b, S₁.indicator F (θ, (s, η))) =ᵐ[μ]
          (Ioc a s).indicator (fun η ↦ ⟪z s,
            (matrixIntervalIntegral (α₁ s η) (β₁ s η) (fun θ ↦ M θ s η)).toEuclideanLin
              (z η)⟫_ℝ) := by
        have hne : ∀ᵐ η ∂μ, η ≠ s := ae_iff.mpr (by simp [measure_singleton])
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with η hη hη_ne
        by_cases hηs : η ≤ s
        · have hlt : η < s := lt_of_le_of_ne hηs hη_ne
          have hmem : η ∈ Ioc a s := ⟨(Set.mem_Ioc.mp hη).1, hηs⟩
          rw [indicator_of_mem hmem]
          have heq : (∫ θ in Ioc a b, S₁.indicator F (θ, (s, η))) =
              ∫ θ in Ioc a b, S.indicator F (θ, (s, η)) := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
            by_cases hθS : (θ, (s, η)) ∈ S <;> simp [S₁, hθS, hηs]
          rw [heq, hinner₁ s hs η hη hlt]
        · have hmem : η ∉ Ioc a s := fun h ↦ hηs h.2
          rw [indicator_of_notMem hmem]
          have heq : (fun θ ↦ S₁.indicator F (θ, (s, η))) = 0 := by
            ext θ; simp [S₁, hηs]
          rw [heq]; simp
      have hint₁ : IntervalIntegrable
          (fun η ↦ (matrixIntervalIntegral (α₁ s η) (β₁ s η) (fun θ ↦ M θ s η)).toEuclideanLin
            (z η)) volume a s :=
        intervalIntegrable_1d_slice_pos le_rfl hs_mem.1.le hs_mem.2 (hcont₁ s hs_ab) z
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hs_mem.2),
        ← intervalIntegral.integral_of_le hs_mem.1.le,
        real_inner_intervalIntegral_right_pos (z s) hint₁]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_mem := Set.mem_Ioc.mp hs
      have hs_ab := Ioc_subset_Icc_self hs
      have hae : (fun η ↦ ∫ θ in Ioc a b, S₂.indicator F (θ, (s, η))) =ᵐ[μ]
          (Ioc s b).indicator (fun η ↦ ⟪z s,
            (matrixIntervalIntegral (α₂ s η) (β₂ s η) (fun θ ↦ M θ s η)).toEuclideanLin
              (z η)⟫_ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
        by_cases hsη : s < η
        · have hmem : η ∈ Ioc s b := ⟨hsη, (Set.mem_Ioc.mp hη).2⟩
          rw [indicator_of_mem hmem]
          have heq : (∫ θ in Ioc a b, S₂.indicator F (θ, (s, η))) =
              ∫ θ in Ioc a b, S.indicator F (θ, (s, η)) := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
            by_cases hθS : (θ, (s, η)) ∈ S <;> simp [S₂, hθS, hsη]
          rw [heq, hinner₂ s hs η hη hsη]
        · have hmem : η ∉ Ioc s b := fun h ↦ hsη h.1
          rw [indicator_of_notMem hmem]
          have heq : (fun θ ↦ S₂.indicator F (θ, (s, η))) = 0 := by
            ext θ; simp [S₂, hsη]
          rw [heq]; simp
      have hint₂ : IntervalIntegrable
          (fun η ↦ (matrixIntervalIntegral (α₂ s η) (β₂ s η) (fun θ ↦ M θ s η)).toEuclideanLin
            (z η)) volume s b :=
        intervalIntegrable_1d_slice_pos hs_mem.1.le hs_mem.2 le_rfl (hcont₂ s hs_ab) z
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_left hs_mem.1.le),
        ← intervalIntegral.integral_of_le hs_mem.2,
        real_inner_intervalIntegral_right_pos (z s) hint₂]
  rw [hstep1, houter, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]

lemma integrableOn_vec_matVec_2d_pos {a b : ℝ} {p q : ℕ} (v : StateVec p)
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntegrableOn (Function.uncurry fun s η ↦ ⟪v, (K s η).toEuclideanLin (z η)⟫_ℝ)
      (Icc a b ×ˢ Icc a b) := by
  have hz_int : IntegrableOn (⇑z) (Icc a b) := (Lp.memLp z).integrable one_le_two
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  have hz2 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ z x.2)
      (volume.restrict (Icc a b ×ˢ Icc a b)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (Lp.aestronglyMeasurable z).comp_snd
  change IntegrableOn (fun x : ℝ × ℝ ↦ ⟪v, (K x.1 x.2).toEuclideanLin (z x.2)⟫_ℝ)
    (Icc a b ×ˢ Icc a b)
  refine integrableOn_inner_matVec_prod_pos hK (fun _ ↦ v) (fun x ↦ z x.2)
    aestronglyMeasurable_const hz2 fun C₀ _ ↦ ?_
  have hdom : IntegrableOn (fun x : ℝ × ℝ ↦ (‖v‖ * C₀) * ‖z x.2‖) (Icc a b ×ˢ Icc a b) := by
    rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (hz_int.norm.comp_snd (volume.restrict (Icc a b))).const_mul (‖v‖ * C₀)
  refine hdom.congr_fun (fun x _ ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
  ring

lemma integrableOn_vec_matVec_2d_fst_pos {a b : ℝ} {p q : ℕ} (v : StateVec p)
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntegrableOn (Function.uncurry fun s η ↦ ⟪v, (K s η).toEuclideanLin (z s)⟫_ℝ)
      (Icc a b ×ˢ Icc a b) := by
  have hz_int : IntegrableOn (⇑z) (Icc a b) := (Lp.memLp z).integrable one_le_two
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  have hz1 : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ z x.1)
      (volume.restrict (Icc a b ×ˢ Icc a b)) := by
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (Lp.aestronglyMeasurable z).comp_fst
  change IntegrableOn (fun x : ℝ × ℝ ↦ ⟪v, (K x.1 x.2).toEuclideanLin (z x.1)⟫_ℝ)
    (Icc a b ×ˢ Icc a b)
  refine integrableOn_inner_matVec_prod_pos hK (fun _ ↦ v) (fun x ↦ z x.1)
    aestronglyMeasurable_const hz1 fun C₀ _ ↦ ?_
  have hdom : IntegrableOn (fun x : ℝ × ℝ ↦ (‖v‖ * C₀) * ‖z x.1‖) (Icc a b ×ˢ Icc a b) := by
    rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (hz_int.norm.comp_fst (volume.restrict (Icc a b))).const_mul (‖v‖ * C₀)
  refine hdom.congr_fun (fun x _ ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
  ring

lemma intervalIntegrable_1d_inner_int_pos {a b : ℝ} (hab : a ≤ b) {p q : ℕ}
    (v : StateVec p) {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q)
    (u w : ℝ → ℝ) (huw : ∀ s ∈ Ioc a b, a ≤ u s ∧ u s ≤ w s ∧ w s ≤ b)
    (hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc (u p.1) (w p.1)}) :
    IntervalIntegrable
      (fun s ↦ ⟪v, ∫ η in (u s)..(w s), (K s η).toEuclideanLin (z η)⟫_ℝ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  let μ := volume.restrict (Ioc a b)
  let F : ℝ × ℝ → ℝ := fun p ↦ ⟪v, (K p.1 p.2).toEuclideanLin (z p.2)⟫_ℝ
  have hF_int : Integrable ({p : ℝ × ℝ | p.2 ∈ Ioc (u p.1) (w p.1)}.indicator F) (μ.prod μ) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact ((integrableOn_vec_matVec_2d_pos v hK z).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hmeas
  refine hF_int.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨hau, huw_s, hwb⟩ := huw s hs
  have hs_ab := Ioc_subset_Icc_self hs
  have heq : (fun η ↦ {p : ℝ × ℝ | p.2 ∈ Ioc (u p.1) (w p.1)}.indicator F (s, η)) =
      (Ioc (u s) (w s)).indicator (fun η ↦ F (s, η)) := by
    ext η
    by_cases hη : η ∈ Ioc (u s) (w s)
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hη, ↓reduceIte]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hη, ↓reduceIte]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hau hwb), ← intervalIntegral.integral_of_le huw_s,
    real_inner_intervalIntegral_right_pos v
      (intervalIntegrable_2d_slice_pos hs_ab hau huw_s hwb hK z)]

lemma intervalIntegrable_2d_inner_int_pos {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {K : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b n)
    (u w : ℝ → ℝ) (huw : ∀ s ∈ Ioc a b, a ≤ u s ∧ u s ≤ w s ∧ w s ≤ b)
    (hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc (u p.1) (w p.1)}) :
    IntervalIntegrable
      (fun s ↦ ⟪z s, ∫ η in (u s)..(w s), (K s η).toEuclideanLin (z η)⟫_ℝ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  let μ := volume.restrict (Ioc a b)
  let F : ℝ × ℝ → ℝ := fun p ↦ ⟪z p.1, (K p.1 p.2).toEuclideanLin (z p.2)⟫_ℝ
  have hF_int : Integrable ({p : ℝ × ℝ | p.2 ∈ Ioc (u p.1) (w p.1)}.indicator F) (μ.prod μ) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact ((integrableOn_inner_matVec_2d_pos hK z).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hmeas
  refine hF_int.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨hau, huw_s, hwb⟩ := huw s hs
  have hs_ab := Ioc_subset_Icc_self hs
  have heq : (fun η ↦ {p : ℝ × ℝ | p.2 ∈ Ioc (u p.1) (w p.1)}.indicator F (s, η)) =
      (Ioc (u s) (w s)).indicator (fun η ↦ F (s, η)) := by
    ext η
    by_cases hη : η ∈ Ioc (u s) (w s)
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hη, ↓reduceIte]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hη, ↓reduceIte]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hau hwb), ← intervalIntegral.integral_of_le huw_s,
    real_inner_intervalIntegral_right_pos (z s)
      (intervalIntegrable_2d_slice_pos hs_ab hau huw_s hwb hK z)]

lemma quad_rect_eq_indicator {a b u₁ w₁ u₂ w₂ : ℝ} (hau₁ : a ≤ u₁) (huw₁ : u₁ ≤ w₁)
    (hw₁b : w₁ ≤ b) (hau₂ : a ≤ u₂) (huw₂ : u₂ ≤ w₂) (hw₂b : w₂ ≤ b) {n : ℕ}
    (K : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (z : L2State a b n) :
    (∫ s in u₁..w₁, ∫ η in u₂..w₂, ⟪z s, (K s η).toEuclideanLin (z η)⟫_ℝ) =
      ∫ s in Ioc a b, ∫ η in Ioc a b,
        {p : ℝ × ℝ | p.1 ∈ Ioc u₁ w₁ ∧ p.2 ∈ Ioc u₂ w₂}.indicator
          (fun p ↦ ⟪z p.1, (K p.1 p.2).toEuclideanLin (z p.2)⟫_ℝ) (s, η) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ ⟪z p.1, (K p.1 p.2).toEuclideanLin (z p.2)⟫_ℝ
  have hRHS : (∫ s in Ioc a b, ∫ η in Ioc a b,
      {p : ℝ × ℝ | p.1 ∈ Ioc u₁ w₁ ∧ p.2 ∈ Ioc u₂ w₂}.indicator F (s, η)) =
      ∫ s in Ioc a b,
        (Ioc u₁ w₁).indicator (fun s ↦ ∫ η in u₂..w₂, F (s, η)) s := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    by_cases hs : s ∈ Ioc u₁ w₁
    · rw [indicator_of_mem hs]
      have heq : (fun η ↦ {p : ℝ × ℝ | p.1 ∈ Ioc u₁ w₁ ∧ p.2 ∈ Ioc u₂ w₂}.indicator F (s, η)) =
          (Ioc u₂ w₂).indicator (fun η ↦ F (s, η)) := by
        ext η
        by_cases hη : η ∈ Ioc u₂ w₂
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hs, hη, and_self, ↓reduceIte]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hs, hη, and_false, ↓reduceIte]
      rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc hau₂ hw₂b), ← intervalIntegral.integral_of_le huw₂]
    · rw [indicator_of_notMem hs]
      have heq :
          (fun η ↦ {p : ℝ × ℝ | p.1 ∈ Ioc u₁ w₁ ∧ p.2 ∈ Ioc u₂ w₂}.indicator F (s, η)) = 0 := by
        ext η
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hs, false_and, ↓reduceIte,
          Pi.zero_apply]
      rw [heq]; simp
  rw [hRHS, MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hau₁ hw₁b), ← intervalIntegral.integral_of_le huw₁]

lemma intervalIntegrable_triple_quad_pos {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {M : ℝ → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ M q.1 q.2.1 q.2.2)
      (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) (z : L2State a b n)
    (u₁ w₁ u₂ w₂ : ℝ → ℝ)
    (hb₁ : ∀ θ ∈ Ioc a b, a ≤ u₁ θ ∧ u₁ θ ≤ w₁ θ ∧ w₁ θ ≤ b)
    (hb₂ : ∀ θ ∈ Ioc a b, a ≤ u₂ θ ∧ u₂ θ ≤ w₂ θ ∧ w₂ θ ≤ b)
    (hS : MeasurableSet
      {q : ℝ × (ℝ × ℝ) | q.2.1 ∈ Ioc (u₁ q.1) (w₁ q.1) ∧ q.2.2 ∈ Ioc (u₂ q.1) (w₂ q.1)}) :
    IntervalIntegrable
      (fun θ ↦ ∫ s in (u₁ θ)..(w₁ θ), ∫ η in (u₂ θ)..(w₂ θ),
        ⟪z s, (M θ s η).toEuclideanLin (z η)⟫_ℝ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  let μ := volume.restrict (Ioc a b)
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {q : ℝ × (ℝ × ℝ) | q.2.1 ∈ Ioc (u₁ q.1) (w₁ q.1) ∧ q.2.2 ∈ Ioc (u₂ q.1) (w₂ q.1)}
  let F : ℝ × (ℝ × ℝ) → ℝ :=
    fun q ↦ ⟪z q.2.1, (M q.1 q.2.1 q.2.2).toEuclideanLin (z q.2.2)⟫_ℝ
  have hF_int : Integrable (S.indicator F) (μ.prod (μ.prod μ)) := by
    rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    exact ((integrableOn_triple_inner_pos hM z).mono_set
      (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))).indicator
      hS
  have hG_int : IntegrableOn (fun θ ↦ ∫ p : ℝ × ℝ, S.indicator F (θ, p) ∂(μ.prod μ)) (Ioc a b) :=
    hF_int.integral_prod_left
  refine hG_int.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hθ_ab := Ioc_subset_Icc_self hθ
  obtain ⟨hau₁, huw₁, hw₁b⟩ := hb₁ θ hθ
  obtain ⟨hau₂, huw₂, hw₂b⟩ := hb₂ θ hθ
  have hKθ : ContinuousOn (Function.uncurry fun s η ↦ M θ s η) (Icc a b ×ˢ Icc a b) :=
    hM.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hp ↦ ⟨hθ_ab, hp⟩)
  have h2d : Integrable (fun p : ℝ × ℝ ↦ F (θ, p)) (μ.prod μ) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (integrableOn_inner_matVec_2d_pos hKθ z).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hmeas_θ : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc (u₁ θ) (w₁ θ) ∧ p.2 ∈ Ioc (u₂ θ) (w₂ θ)} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  have heq : (fun p : ℝ × ℝ ↦ S.indicator F (θ, p)) =
      {p : ℝ × ℝ | p.1 ∈ Ioc (u₁ θ) (w₁ θ) ∧ p.2 ∈ Ioc (u₂ θ) (w₂ θ)}.indicator
        (fun p ↦ F (θ, p)) := by
    ext p
    by_cases hp : p.1 ∈ Ioc (u₁ θ) (w₁ θ) ∧ p.2 ∈ Ioc (u₂ θ) (w₂ θ)
    · simp only [S, Set.indicator_apply, Set.mem_ofPred_eq, hp]
    · simp only [S, Set.indicator_apply, Set.mem_ofPred_eq, hp]
  rw [heq, MeasureTheory.integral_prod _ (h2d.indicator hmeas_θ),
    ← quad_rect_eq_indicator hau₁ huw₁ hw₁b hau₂ huw₂ hw₂b (M θ) z]

end

end Papers.arxiv_1812_07186
