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

public import Papers.arxiv_1812_07186.SemigroupStability
public import Papers.arxiv_1812_07186.SobolevBridge
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Lyapunov Derivative Representation and LMI Stability Conditions (Theorems 8 & 10)

Formalizes the PI representation of the quadratic Lyapunov functional derivative along solutions of
the PDE-ODE coupled system `\bar{\mathbf{A}}` (Theorem 8, Eqs. (37)–(39) and Appendix B) and the
resulting linear matrix inequality / positive-operator-cone exponential stability criterion
(Theorem 10, Eqs. (41)–(43)).

## Main declarations

- `identityPIParams`: PI parameter tuple `(I, 0, 0, I, 0, 0)` inducing the identity operator on
  `CoupledState a b m n`.
- `fundamentalGramPIParams`: PI parameter tuple `(I, 0, 0, 0, T₁, T₂)` equal to
  `(I, 0, 0, 0, G₁, G₂)* × (I, 0, 0, 0, G₁, G₂)`.
- `lyapunovDerivAsymPIParams`: asymmetric composition product `(K, L₁, L₂, M, N₁, N₂)` of Eq. (39).
- `lyapunovDerivPIParams`: self-adjoint derivative kernel tuple
  `(\hat{K}, \hat{L}, \hat{L}ᵀ, \hat{M}, \hat{N}₁, \hat{N}₂)`.
- `lmiDerivPIParams`, `literalLmiDerivPIParams`: repaired LMI derivative constraint (matching the
  proof display at `ifacconf.tex:1071-1093`) and the literal unhatted variant from Eq. (41)
  (`ifacconf.tex:911`) for formalization-note counterexample verification.
- `lk_derivative`, `lk_derivative_wkp`: Theorem 8 (Eqs. (37)–(39)).
- `hasGrowthBound_of_lmi`, `exponential_stability_of_lmi`,
  `exponential_stability_of_lmi_wkp`: Theorem 10 (Eqs. (41)–(43)).

## Source correspondence

- Theorem 8 (Eqs. (37)–(39), `ifacconf.tex:717-762`, Appendix B): PI representation of the
  Lyapunov derivative `⟪[x; z], 𝒫 \bar{\mathbf{A}} [x; z]⟫ + ⟪\bar{\mathbf{A}} [x; z], 𝒫 [x; z]⟫`.
- Theorem 10 (Eqs. (41)–(43), `ifacconf.tex:905-1097`): exponential stability from
  `(P - ε I, Q, Qᵀ, S - ε I, R₁, R₂) ∈ Φ_{d₁, d₂}` and
  `-(\hat{K}, \hat{L}, \hat{L}ᵀ, \hat{M}, \hat{N}₁, \hat{N}₂) - ε (I, 0, 0, 0, T₁, T₂)` in
  `\Phi_{d₁, d₂}`.

## Formalization notes

- Theorems 8 and 10 require invertibility `IsUnit (sys.Bc * boundaryBd a b nₚ)` inherited from
  Lemmas 6 and 7 rather than merely full row rank of `B_c`.
- Theorem 10 (Eq. (41), `ifacconf.tex:911`) prints unhatted `M, N₁, N₂` inside
  `-(\hat{K}, \hat{L}, \hat{L}ᵀ, M, N₁, N₂) - ε (I, 0, 0, 0, T₁, T₂) ∈ Φ_{d₁, d₂}`, whereas the
  proof (`ifacconf.tex:1074`) and Theorem 8 use `\hat{M}, \hat{N}₁, \hat{N}₂`. `lmiDerivPIParams`
  uses the repaired hatted kernels, while `literalLmiDerivPIParams` records the literal Eq. (41)
  expression (see `README.md` `## Formalization Notes` §3).
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped InnerProductSpace Matrix

public section

/-- Identity PI parameter tuple `(I, 0, 0, I, 0, 0)` acting as the identity operator on
`CoupledState a b m n = ℝ^m × L₂^n[a, b]`. -/
def identityPIParams (a b : ℝ) (m n : ℕ) : PIParams a b m n where
  P := 1
  Q1 := fun _ ↦ 0
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 1
  R1 := fun _ _ ↦ 0
  R2 := fun _ _ ↦ 0
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 := continuousOn_const
  continuousOn_R2 := continuousOn_const

@[simp]
theorem identityPIParams_P (a b : ℝ) (m n : ℕ) : (identityPIParams a b m n).P = 1 := by rfl

@[simp]
theorem identityPIParams_Q1 (a b : ℝ) (m n : ℕ) (s : ℝ) :
    (identityPIParams a b m n).Q1 s = 0 := by rfl

@[simp]
theorem identityPIParams_Q2 (a b : ℝ) (m n : ℕ) (s : ℝ) :
    (identityPIParams a b m n).Q2 s = 0 := by rfl

@[simp]
theorem identityPIParams_S (a b : ℝ) (m n : ℕ) (s : ℝ) :
    (identityPIParams a b m n).S s = 1 := by rfl

@[simp]
theorem identityPIParams_R1 (a b : ℝ) (m n : ℕ) (s η : ℝ) :
    (identityPIParams a b m n).R1 s η = 0 := by rfl

@[simp]
theorem identityPIParams_R2 (a b : ℝ) (m n : ℕ) (s η : ℝ) :
    (identityPIParams a b m n).R2 s η = 0 := by rfl

/-- `piOp hab (identityPIParams a b m n)` is the identity operator on `CoupledState a b m n`. -/
@[simp]
theorem piOp_identityPIParams {a b : ℝ} (hab : a ≤ b) (m n : ℕ) :
    piOp hab (identityPIParams a b m n) = ContinuousLinearMap.id ℝ (CoupledState a b m n) := by
  refine ContinuousLinearMap.ext fun ξ ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · rw [ContinuousLinearMap.id_apply, piOp_apply_fst, piEvalFst_def]
    simp [identityPIParams_P, identityPIParams_Q1]
  · rw [ContinuousLinearMap.id_apply, Lp.ext_iff]
    filter_upwards [piOp_apply_snd_ae hab (identityPIParams a b m n) ξ,
      ae_restrict_mem measurableSet_Icc] with s h1 _
    rw [h1, piEvalSnd_def]
    simp [identityPIParams_Q2, identityPIParams_S, identityPIParams_R1, identityPIParams_R2]

theorem piAdjoint_identityPIParams (a b : ℝ) (m n : ℕ) :
    piAdjoint (identityPIParams a b m n) = identityPIParams a b m n := by
  refine PIParams.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp [piAdjoint_P, identityPIParams_P]
  · funext s; simp [piAdjoint_Q1, identityPIParams_Q1, identityPIParams_Q2]
  · funext s; simp [piAdjoint_Q2, identityPIParams_Q1, identityPIParams_Q2]
  · funext s; simp [piAdjoint_S, identityPIParams_S]
  · funext s η; simp [piAdjoint_R1, identityPIParams_R1, identityPIParams_R2]
  · funext s η; simp [piAdjoint_R2, identityPIParams_R1, identityPIParams_R2]

/-- For any dimensions `m, n : ℕ` and non-trivial interval `a < b`, `identityPIParams a b m n`
belongs to `\Phi_{0, 0}`, demonstrating that polynomial degree bounds decouple from row counts. -/
theorem identityPIParams_inPositiveCone {a b : ℝ} (hab : a < b) (m n : ℕ) :
    InPositiveCone hab.le 0 0 (identityPIParams a b m n) := by
  let T : Matrix (GramIdx m n 0) (GramIdx m n 0) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | Sum.inl i₁, Sum.inl j₁ => if i₁ = j₁ then (b - a)⁻¹ else 0
      | Sum.inr (Sum.inl i₁), Sum.inr (Sum.inl j₁) => if i₁ = j₁ then 1 else 0
      | _, _ => 0
  let G : PositivityGramData a b m n n 0 :=
    { T := T
      Z1 := fun _ ↦ 1
      Z2 := fun _ _ ↦ 0
      continuousOn_Z1 := continuousOn_const
      continuousOn_Z2 := continuousOn_const }
  have hT : G.T.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      rcases i with i₁ | i₁ | i₂ | i₂ <;> rcases j with j₁ | j₁ | j₂ | j₂ <;>
        simp [G, T, Matrix.conjTranspose_apply, eq_comm]
    · have hinv : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hab).le
      have hquad : star x ⬝ᵥ G.T *ᵥ x =
          (b - a)⁻¹ * ∑ i : Fin m, x (gramBlk1 i) ^ 2 +
            ∑ i : Fin n, x (gramBlk2 i) ^ 2 := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero, G, T, Matrix.of_apply, gramBlk1_def,
          gramBlk2_def, zero_mul, one_mul, ite_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Finset.sum_const_zero]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      rw [hquad]
      positivity
  refine (inPositiveCone_def hab.le 0 0 _).mpr ⟨n, 0, G, hT, ?_, ?_⟩
  · refine (isPolynomialBasis_iff 0 0 G).mpr
      ⟨⟨1, fun i j ↦ ?_, funext fun s ↦ ?_⟩,
        ⟨0, fun i ↦ Fin.elim0 i, funext fun s ↦ funext fun η ↦ ?_⟩⟩
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · ext i j
      by_cases hij : i = j <;> simp [G, Matrix.one_apply, hij]
    · ext i j
      exact Fin.elim0 i
  · refine piOp_eq_of_eqOn hab.le ?_ (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
      (fun _ _ _ _ ↦ ?_) (fun _ _ _ _ ↦ ?_)
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp [G, T, (sub_pos.mpr hab).ne']
      · simp [G, T, hij]
    · ext i j
      simp [G, T]
    · ext i j
      simp [G, T]
    · ext i j
      by_cases hij : i = j <;> simp [G, T, hij]
    · ext i j
      simp [G, T]
    · ext i j
      simp [G, T]

/-- Fundamental Gram PI parameters `(I, 0, 0, 0, T₁, T₂) = (I, 0, 0, 0, G₁, G₂)* ×
(I, 0, 0, 0, G₁, G₂)` used to lower-bound the state norm in terms of `(x, z_{ss})` (Eq. (42) and
`ifacconf.tex:978-982`). -/
noncomputable def fundamentalGramPIParams (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) : PIParams a b nₒ nₚ :=
  piCompose a b (piAdjoint (fundamentalStatePIParams a b nₒ nₚ Bc))
    (fundamentalStatePIParams a b nₒ nₚ Bc)

theorem fundamentalGramPIParams_def (a b : ℝ) (nₒ nₚ : ℕ)
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) :
    fundamentalGramPIParams a b nₒ nₚ Bc =
      piCompose a b (piAdjoint (fundamentalStatePIParams a b nₒ nₚ Bc))
        (fundamentalStatePIParams a b nₒ nₚ Bc) := by rfl

theorem piOp_fundamentalGramPIParams {a b : ℝ} (hab : a ≤ b) {nₒ nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) :
    piOp hab (fundamentalGramPIParams a b nₒ nₚ Bc) =
      (piOp hab (piAdjoint (fundamentalStatePIParams a b nₒ nₚ Bc))).comp
        (piOp hab (fundamentalStatePIParams a b nₒ nₚ Bc)) :=
  (piOp_comp hab _ _).symm

theorem piOp_piAdjoint_fundamentalGramPIParams {a b : ℝ} (hab : a ≤ b) {nₒ nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) :
    piOp hab (piAdjoint (fundamentalGramPIParams a b nₒ nₚ Bc)) =
      piOp hab (fundamentalGramPIParams a b nₒ nₚ Bc) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [← inner_piOp_left_eq hab (fundamentalGramPIParams a b nₒ nₚ Bc) u v,
    real_inner_comm, piOp_fundamentalGramPIParams, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    ← inner_piOp_left_eq hab (fundamentalStatePIParams a b nₒ nₚ Bc),
    ← inner_piOp_left_eq hab (fundamentalStatePIParams a b nₒ nₚ Bc), real_inner_comm]

theorem inner_piOp_fundamentalGramPIParams {a b : ℝ} (hab : a ≤ b) {nₒ nₚ : ℕ}
    (Bc : Matrix (Fin (2 * nₚ)) (Fin (4 * nₚ)) ℝ) (ξ : CoupledState a b nₒ nₚ) :
    ⟪ξ, piOp hab (fundamentalGramPIParams a b nₒ nₚ Bc) ξ⟫_ℝ =
      ‖piOp hab (fundamentalStatePIParams a b nₒ nₚ Bc) ξ‖ ^ 2 := by
  rw [piOp_fundamentalGramPIParams, ContinuousLinearMap.comp_apply,
    ← inner_piOp_left_eq hab (fundamentalStatePIParams a b nₒ nₚ Bc), real_inner_self_eq_norm_sq]

/-- Asymmetric product `(K, L₁, L₂, M, N₁, N₂) = (I, 0, 0, 0, G₁, G₂)* × (P, Q, Qᵀ, S, R₁, R₂) ×
(U, V₁, V₂, Y, W₁, W₂)` from Theorem 8 (Eq. (39)). -/
noncomputable def lyapunovDerivAsymPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) :
    PIParams a b nₒ nₚ :=
  piCompose a b
    (piCompose a b (piAdjoint (fundamentalStatePIParams a b nₒ nₚ sys.Bc)) K)
    sys.coupledPIParams

theorem lyapunovDerivAsymPIParams_def {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) :
    lyapunovDerivAsymPIParams sys K =
      piCompose a b
        (piCompose a b (piAdjoint (fundamentalStatePIParams a b nₒ nₚ sys.Bc)) K)
        sys.coupledPIParams := by rfl

theorem piOp_lyapunovDerivAsymPIParams {a b : ℝ} (hab : a ≤ b) {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) :
    piOp hab (lyapunovDerivAsymPIParams sys K) =
      ((piOp hab (piAdjoint (fundamentalStatePIParams a b nₒ nₚ sys.Bc))).comp
        (piOp hab K)).comp (piOp hab sys.coupledPIParams) := by
  rw [lyapunovDerivAsymPIParams, ← piOp_comp hab, ← piOp_comp hab]

/-- Self-adjoint Lyapunov derivative PI parameters
`(\hat{K}, \hat{L}, \hat{L}ᵀ, \hat{M}, \hat{N}₁, \hat{N}₂) =
(K, L₁, L₂, M, N₁, N₂) + (K, L₁, L₂, M, N₁, N₂)*` from Theorem 8 (Eq. (39) and
`ifacconf.tex:752-755`). -/
noncomputable def lyapunovDerivPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) :
    PIParams a b nₒ nₚ :=
  lyapunovDerivAsymPIParams sys K + piAdjoint (lyapunovDerivAsymPIParams sys K)

theorem lyapunovDerivPIParams_def {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) :
    lyapunovDerivPIParams sys K =
      lyapunovDerivAsymPIParams sys K + piAdjoint (lyapunovDerivAsymPIParams sys K) := by rfl

/-- Repaired LMI derivative constraint parameters
`-(\hat{K}, \hat{L}, \hat{L}ᵀ, \hat{M}, \hat{N}₁, \hat{N}₂) - ε (I, 0, 0, 0, T₁, T₂)`
matching the proof of Theorem 10 (`ifacconf.tex:1074`). -/
noncomputable def lmiDerivPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps : ℝ) :
    PIParams a b nₒ nₚ :=
  -(lyapunovDerivPIParams sys K) - eps • fundamentalGramPIParams a b nₒ nₚ sys.Bc

theorem lmiDerivPIParams_def {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps : ℝ) :
    lmiDerivPIParams sys K eps =
      -(lyapunovDerivPIParams sys K) - eps • fundamentalGramPIParams a b nₒ nₚ sys.Bc := by rfl

/-- Literal expression `-(\hat{K}, \hat{L}, \hat{L}ᵀ, M, N₁, N₂) - ε (I, 0, 0, 0, T₁, T₂)`
printed in Theorem 10 Eq. (41) (`ifacconf.tex:911`, substituting unhatted `M, N₁, N₂` for
`\hat{M}, \hat{N}₁, \hat{N}₂`), recorded for counterexample verification in
`ErrataCounterexamples.lean`. -/
noncomputable def literalLmiDerivPIParams {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps : ℝ) :
    PIParams a b nₒ nₚ :=
  let asym := lyapunovDerivAsymPIParams sys K
  let hat := lyapunovDerivPIParams sys K
  let mixed : PIParams a b nₒ nₚ :=
    { P := hat.P
      Q1 := hat.Q1
      Q2 := hat.Q2
      S := asym.S
      R1 := asym.R1
      R2 := asym.R2
      continuousOn_Q1 := hat.continuousOn_Q1
      continuousOn_Q2 := hat.continuousOn_Q2
      continuousOn_S := asym.continuousOn_S
      continuousOn_R1 := asym.continuousOn_R1
      continuousOn_R2 := asym.continuousOn_R2 };
  -mixed - eps • fundamentalGramPIParams a b nₒ nₚ sys.Bc

@[simp]
theorem literalLmiDerivPIParams_P {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps : ℝ) :
    (literalLmiDerivPIParams sys K eps).P =
      -(lyapunovDerivPIParams sys K).P -
        eps • (fundamentalGramPIParams a b nₒ nₚ sys.Bc).P := by
  exact (sub_eq_add_neg _ _).symm

@[simp]
theorem literalLmiDerivPIParams_Q1 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps s : ℝ) :
    (literalLmiDerivPIParams sys K eps).Q1 s =
      -(lyapunovDerivPIParams sys K).Q1 s -
        eps • (fundamentalGramPIParams a b nₒ nₚ sys.Bc).Q1 s := by
  exact (sub_eq_add_neg _ _).symm

@[simp]
theorem literalLmiDerivPIParams_Q2 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps s : ℝ) :
    (literalLmiDerivPIParams sys K eps).Q2 s =
      -(lyapunovDerivPIParams sys K).Q2 s -
        eps • (fundamentalGramPIParams a b nₒ nₚ sys.Bc).Q2 s := by
  exact (sub_eq_add_neg _ _).symm

@[simp]
theorem literalLmiDerivPIParams_S {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps s : ℝ) :
    (literalLmiDerivPIParams sys K eps).S s =
      -(lyapunovDerivAsymPIParams sys K).S s -
        eps • (fundamentalGramPIParams a b nₒ nₚ sys.Bc).S s := by
  exact (sub_eq_add_neg _ _).symm

@[simp]
theorem literalLmiDerivPIParams_R1 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps s η : ℝ) :
    (literalLmiDerivPIParams sys K eps).R1 s η =
      -(lyapunovDerivAsymPIParams sys K).R1 s η -
        eps • (fundamentalGramPIParams a b nₒ nₚ sys.Bc).R1 s η := by
  exact (sub_eq_add_neg _ _).symm

@[simp]
theorem literalLmiDerivPIParams_R2 {a b : ℝ} {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps s η : ℝ) :
    (literalLmiDerivPIParams sys K eps).R2 s η =
      -(lyapunovDerivAsymPIParams sys K).R2 s η -
        eps • (fundamentalGramPIParams a b nₒ nₚ sys.Bc).R2 s η := by
  exact (sub_eq_add_neg _ _).symm

private lemma piOp_piOfGramData_selfAdjoint {a b : ℝ} (hab : a ≤ b) {m n d₁ d₂ : ℕ}
    (G : PositivityGramData a b m n d₁ d₂) (hT : G.T.IsSymm) :
    piOp hab (piAdjoint (piOfGramData a b G)) = piOp hab (piOfGramData a b G) := by
  let K := piOfGramData a b G
  have hP : K.Pᵀ = K.P := by
    simp only [K, piOfGramData_P, Matrix.transpose_smul, G.block_transpose hT]
  have hQ : ∀ s ∈ Icc a b, K.Q2 s = (K.Q1 s)ᵀ := fun s _ ↦ piOfGramData_Q2 a b G s
  have hS : ∀ s ∈ Icc a b, (K.S s)ᵀ = K.S s := fun s _ ↦ by
    simp only [K, piOfGramData_S, Matrix.transpose_mul, Matrix.transpose_transpose,
      G.block_transpose hT, Matrix.mul_assoc]
  have hmat_T : ∀ (u v : ℝ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (matrixIntervalIntegral u v M)ᵀ = matrixIntervalIntegral u v fun θ ↦ (M θ)ᵀ := by
    intro u v M
    ext i j
    simp [Matrix.transpose_apply, matrixIntervalIntegral_apply]
  have hR : ∀ s ∈ Icc a b, ∀ η ∈ Icc a b, K.R2 s η = (K.R1 η s)ᵀ := fun s _ η _ ↦ by
    simp only [K, piOfGramData_R1, piOfGramData_R2, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, G.block_transpose hT, hmat_T, Matrix.mul_assoc]
    abel
  have hsymm : ∀ u v : CoupledState a b m n,
      ⟪u, piOp hab K v⟫_ℝ = ⟪piOp hab K u, v⟫_ℝ :=
    piOp_selfAdjoint_symmetric hab hP hQ hS hR
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine ext_inner_left ℝ fun u ↦ ?_
  change ⟪u, piOp hab (piAdjoint K) v⟫_ℝ = ⟪u, piOp hab K v⟫_ℝ
  rw [← inner_piOp_left_eq hab K u v]
  exact (hsymm u v).symm

theorem piOp_piAdjoint_eq_of_piOp_eq {a b : ℝ} (hab : a ≤ b) {m n : ℕ}
    {K L : PIParams a b m n} (h : piOp hab K = piOp hab L) :
    piOp hab (piAdjoint K) = piOp hab (piAdjoint L) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [← inner_piOp_eq hab K u v, ← inner_piOp_eq hab L u v, h]

/-- Congruence for `lmiDerivPIParams` allowing concrete polynomial surrogates for the fundamental
state and coupled operator parameters to be substituted before positivity verification. -/
theorem piOp_lmiDerivPIParams_eq_of_eq {a b : ℝ} (hab : a ≤ b) {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ) (K : PIParams a b nₒ nₚ) (eps : ℝ)
    {Gexp Uexp : PIParams a b nₒ nₚ}
    (hG : piOp hab (fundamentalStatePIParams a b nₒ nₚ sys.Bc) = piOp hab Gexp)
    (hU : piOp hab sys.coupledPIParams = piOp hab Uexp) :
    let asymExp := piCompose a b (piCompose a b (piAdjoint Gexp) K) Uexp
    let gramExp := piCompose a b (piAdjoint Gexp) Gexp
    piOp hab (lmiDerivPIParams sys K eps) =
      piOp hab (-(asymExp + piAdjoint asymExp) - eps • gramExp) := by
  have hGadj : piOp hab (piAdjoint (fundamentalStatePIParams a b nₒ nₚ sys.Bc)) =
      piOp hab (piAdjoint Gexp) :=
    piOp_piAdjoint_eq_of_piOp_eq hab hG
  have hasym : piOp hab (lyapunovDerivAsymPIParams sys K) =
      piOp hab (piCompose a b (piCompose a b (piAdjoint Gexp) K) Uexp) := by
    rw [piOp_lyapunovDerivAsymPIParams, hGadj, hU, piOp_comp hab, piOp_comp hab]
  have hasymAdj : piOp hab (piAdjoint (lyapunovDerivAsymPIParams sys K)) =
      piOp hab (piAdjoint (piCompose a b (piCompose a b (piAdjoint Gexp) K) Uexp)) :=
    piOp_piAdjoint_eq_of_piOp_eq hab hasym
  have hgram : piOp hab (fundamentalGramPIParams a b nₒ nₚ sys.Bc) =
      piOp hab (piCompose a b (piAdjoint Gexp) Gexp) := by
    rw [piOp_fundamentalGramPIParams, hGadj, hG, piOp_comp hab]
  simp only [lmiDerivPIParams, lyapunovDerivPIParams, piOp_sub, piOp_neg, piOp_add, piOp_smul,
    hasym, hasymAdj, hgram]

/-- Any operator whose `- ε I` shift belongs to `\Phi_{d_1, d_2}` has symmetric (self-adjoint)
operator action `piOp hab (piAdjoint K) = piOp hab K`. -/
theorem piOp_piAdjoint_eq_of_inPositiveCone_shift {a b : ℝ} (hab : a ≤ b) {m n d₁ d₂ : ℕ}
    {K : PIParams a b m n} {eps : ℝ}
    (hpos : InPositiveCone hab d₁ d₂ (K - eps • identityPIParams a b m n)) :
    piOp hab (piAdjoint K) = piOp hab K := by
  obtain ⟨_, _, G, hT, _, hEq⟩ := (inPositiveCone_def hab d₁ d₂ _).mp hpos
  have hadj_shift : piOp hab (piAdjoint (K - eps • identityPIParams a b m n)) =
      piOp hab (K - eps • identityPIParams a b m n) := by
    rw [piOp_piAdjoint_eq_of_piOp_eq hab hEq,
      piOp_piOfGramData_selfAdjoint hab G hT.isHermitian, ← hEq]
  have hsplit : K - eps • identityPIParams a b m n =
      K + (-eps) • identityPIParams a b m n := by
    change K + -(eps • identityPIParams a b m n) = K + (-eps) • identityPIParams a b m n
    congr 1
    exact PIParams.ext (neg_smul eps _).symm (funext fun _ ↦ (neg_smul eps _).symm)
      (funext fun _ ↦ (neg_smul eps _).symm) (funext fun _ ↦ (neg_smul eps _).symm)
      (funext fun _ ↦ funext fun _ ↦ (neg_smul eps _).symm)
      (funext fun _ ↦ funext fun _ ↦ (neg_smul eps _).symm)
  rw [hsplit, piAdjoint_add, piAdjoint_smul, piAdjoint_identityPIParams,
    piOp_add, piOp_add, piOp_smul hab (-eps)] at hadj_shift
  exact add_right_cancel hadj_shift

/-- **Theorem 8 (Eqs. (37)–(39))**:
For any `(x, w) ∈ ℝ^{n_o} × W^{2,2}[a, b]` satisfying `B_c z_b = 0` with `B_c B_d` invertible and
any self-adjoint PI operator `𝒫_K`, the quadratic Lyapunov derivative satisfies
`⟪[x; w], 𝒫_K \bar{\mathbf{A}} [x; w]⟫ + ⟪\bar{\mathbf{A}} [x; w], 𝒫_K [x; w]⟫ =
⟪[x; w_{ss}], 𝒫_{\hat{K}, \hat{L}, \hat{L}ᵀ, \hat{M}, \hat{N}₁, \hat{N}₂} [x; w_{ss}]⟫`. -/
theorem lk_derivative {a b : ℝ} (hab : a ≤ b) {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (hBd : IsUnit (sys.Bc * boundaryBd a b nₚ))
    (K : PIParams a b nₒ nₚ) (hK : piOp hab (piAdjoint K) = piOp hab K)
    (x : StateVec nₒ) (w : W22Function a b nₚ)
    (hbc : sys.Bc.toEuclideanLin w.boundaryTrace = 0) :
    ⟪WithLp.toLp 2 (x, w.toL2), piOp hab K (sys.coupledOpApply x w)⟫_ℝ +
        ⟪sys.coupledOpApply x w, piOp hab K (WithLp.toLp 2 (x, w.toL2))⟫_ℝ =
      ⟪WithLp.toLp 2 (x, w.zss),
        piOp hab (lyapunovDerivPIParams sys K) (WithLp.toLp 2 (x, w.zss))⟫_ℝ := by
  have hstate :=
    (fundamental_identity_state_and_deriv hab sys.Bc hBd x w hbc).1
  have hgen := coupled_fundamental_representation hab sys hBd x w hbc
  set ξ : CoupledState a b nₒ nₚ := WithLp.toLp 2 (x, w.zss)
  set G_op := piOp hab (fundamentalStatePIParams a b nₒ nₚ sys.Bc)
  set U_op := piOp hab sys.coupledPIParams
  set K_op := piOp hab K
  set M_op := piOp hab (lyapunovDerivAsymPIParams sys K)
  have hM_eq : M_op = (piOp hab (piAdjoint (fundamentalStatePIParams a b nₒ nₚ sys.Bc))).comp
      (K_op.comp U_op) := by
    simp only [M_op, lyapunovDerivAsymPIParams, ← piOp_comp hab, K_op, U_op]
    rfl
  have hΓ2 : ⟪WithLp.toLp 2 (x, w.toL2), K_op (sys.coupledOpApply x w)⟫_ℝ = ⟪ξ, M_op ξ⟫_ℝ := by
    rw [hstate, hgen]
    dsimp only [G_op, K_op, U_op]
    rw [hM_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← inner_piOp_left_eq hab (fundamentalStatePIParams a b nₒ nₚ sys.Bc)]
  have hΓ1 : ⟪sys.coupledOpApply x w, K_op (WithLp.toLp 2 (x, w.toL2))⟫_ℝ =
      ⟪ξ, piOp hab (piAdjoint (lyapunovDerivAsymPIParams sys K)) ξ⟫_ℝ := by
    rw [hstate, hgen]
    calc ⟪U_op ξ, K_op (G_op ξ)⟫_ℝ
        = ⟪K_op (G_op ξ), U_op ξ⟫_ℝ := real_inner_comm _ _
      _ = ⟪G_op ξ, piOp hab (piAdjoint K) (U_op ξ)⟫_ℝ := inner_piOp_left_eq hab K _ _
      _ = ⟪G_op ξ, K_op (U_op ξ)⟫_ℝ := by rw [hK]
      _ = ⟪ξ, piOp hab (piAdjoint (fundamentalStatePIParams a b nₒ nₚ sys.Bc))
          (K_op (U_op ξ))⟫_ℝ :=
          inner_piOp_left_eq hab (fundamentalStatePIParams a b nₒ nₚ sys.Bc) _ _
      _ = ⟪ξ, M_op ξ⟫_ℝ := by
          rw [hM_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      _ = ⟪M_op ξ, ξ⟫_ℝ := real_inner_comm _ _
      _ = ⟪ξ, piOp hab (piAdjoint (lyapunovDerivAsymPIParams sys K)) ξ⟫_ℝ :=
          inner_piOp_left_eq hab (lyapunovDerivAsymPIParams sys K) ξ ξ
  rw [hΓ2, hΓ1, lyapunovDerivPIParams, piOp_add, add_apply, inner_add_right]

/-- **Theorem 8 (Eqs. (37)–(39)) on canonical `TauCeti.Wkp`**:
PI representation of the Lyapunov derivative directly on `u : W22Vec a b nₚ`. -/
theorem lk_derivative_wkp {a b : ℝ} (hab : a < b) {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (hBd : IsUnit (sys.Bc * boundaryBd a b nₚ))
    (K : PIParams a b nₒ nₚ) (hK : piOp hab.le (piAdjoint K) = piOp hab.le K)
    (x : StateVec nₒ) (u : W22Vec a b nₚ)
    (hbc : sys.Bc.toEuclideanLin (W22Vec.boundaryTrace hab u) = 0) :
    ⟪WithLp.toLp 2 (x, W22Vec.toL2 u),
        piOp hab.le K (sys.coupledOpApply x (W22Function.ofWkp hab u))⟫_ℝ +
        ⟪sys.coupledOpApply x (W22Function.ofWkp hab u),
          piOp hab.le K (WithLp.toLp 2 (x, W22Vec.toL2 u))⟫_ℝ =
      ⟪WithLp.toLp 2 (x, W22Vec.zss u),
        piOp hab.le (lyapunovDerivPIParams sys K) (WithLp.toLp 2 (x, W22Vec.zss u))⟫_ℝ := by
  have hbc' : sys.Bc.toEuclideanLin (W22Function.ofWkp hab u).boundaryTrace = 0 := by
    rwa [W22Function.ofWkp_boundaryTrace]
  simpa only [W22Function.ofWkp_toL2, W22Function.ofWkp_zss] using
    lk_derivative hab.le sys hBd K hK x (W22Function.ofWkp hab u) hbc'

/-- Quantitative exponential growth bound induced by Theorem 10 (Eqs. (41)–(43)). -/
theorem hasGrowthBound_of_lmi {a b : ℝ} (hab : a ≤ b) {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (hBd : IsUnit (sys.Bc * boundaryBd a b nₚ))
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (CoupledState a b nₒ nₚ))
    (hgen : ∀ u : S.domain, ∃ (x : StateVec nₒ) (w : W22Function a b nₚ),
      (u : CoupledState a b nₒ nₚ) = WithLp.toLp 2 (x, w.toL2) ∧
        sys.Bc.toEuclideanLin w.boundaryTrace = 0 ∧
        S.generator ⟨(u : CoupledState a b nₒ nₚ), by rw [S.generator_domain]; exact u.property⟩ =
          sys.coupledOpApply x w)
    {eps : ℝ} (heps : 0 < eps) (d₁ d₂ : ℕ) (K : PIParams a b nₒ nₚ)
    (hPos : InPositiveCone hab d₁ d₂ (K - eps • identityPIParams a b nₒ nₚ))
    (hNeg : InPositiveCone hab d₁ d₂ (lmiDerivPIParams sys K eps)) :
    S.HasGrowthBound (-(eps / (2 * (‖piOp hab K‖ + 1))))
      (max 1 (Real.sqrt ((‖piOp hab K‖ + 1) / eps))) := by
  set β := ‖piOp hab K‖ + 1
  have hβ : 0 < β := by positivity
  have hK_sa : piOp hab (piAdjoint K) = piOp hab K :=
    piOp_piAdjoint_eq_of_inPositiveCone_shift hab hPos
  have hbounds : ∀ u : CoupledState a b nₒ nₚ,
      eps * ‖u‖ ^ 2 ≤ ⟪u, piOp hab K u⟫_ℝ ∧ ⟪u, piOp hab K u⟫_ℝ ≤ β * ‖u‖ ^ 2 := by
    intro u
    refine ⟨?_, ?_⟩
    · have hnonneg := inner_piOp_nonneg_of_inPositiveCone hab hPos u
      rw [piOp_sub, piOp_smul, piOp_identityPIParams, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq] at hnonneg
      linarith
    · calc ⟪u, piOp hab K u⟫_ℝ
          ≤ ‖u‖ * ‖piOp hab K u‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖piOp hab K‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left ((piOp hab K).le_opNorm u) (norm_nonneg u)
        _ = ‖piOp hab K‖ * ‖u‖ ^ 2 := by ring
        _ ≤ β * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (by simp [β]) (sq_nonneg _)
  have hderiv : ∀ u : S.domain,
      ⟪(u : CoupledState a b nₒ nₚ), piOp hab K (S.generator
          ⟨(u : CoupledState a b nₒ nₚ), by rw [S.generator_domain]; exact u.property⟩)⟫_ℝ +
        ⟪S.generator ⟨(u : CoupledState a b nₒ nₚ), by rw [S.generator_domain]; exact u.property⟩,
          piOp hab K (u : CoupledState a b nₒ nₚ)⟫_ℝ ≤
          -eps * ‖(u : CoupledState a b nₒ nₚ)‖ ^ 2 := by
    intro u
    obtain ⟨x, w, hu_eq, hbc, hgen_eq⟩ := hgen u
    rw [hgen_eq, hu_eq, lk_derivative hab sys hBd K hK_sa x w hbc]
    set ξ : CoupledState a b nₒ nₚ := WithLp.toLp 2 (x, w.zss)
    have hnonneg := inner_piOp_nonneg_of_inPositiveCone hab hNeg ξ
    simp only [lmiDerivPIParams, piOp_sub, piOp_neg, piOp_smul, sub_apply, neg_apply,
      smul_apply, inner_sub_right, inner_neg_right, inner_smul_right,
      inner_piOp_fundamentalGramPIParams] at hnonneg
    have hstate := (fundamental_identity_state_and_deriv hab sys.Bc hBd x w hbc).1
    rw [← hstate] at hnonneg
    linarith
  exact hasGrowthBound_of_lyapunov S (piOp hab K) heps hβ heps hbounds hderiv

/-- **Theorem 10 (Eqs. (41)–(43), repaired)**:
If `(P - ε I, Q, Qᵀ, S - ε I, R₁, R₂) ∈ \Phi_{d_1, d_2}` and
`-(\hat{K}, \hat{L}, \hat{L}ᵀ, \hat{M}, \hat{N}₁, \hat{N}₂) - ε (I, 0, 0, 0, T₁, T₂)` belongs to
`\Phi_{d_1, d_2}` for some `ε > 0`, and `\bar{\mathbf{A}}` generates a strongly continuous
semigroup `S` on `ℝ^{n_o} × L₂^{n_p}[a, b]`, then `S` is uniformly exponentially stable. -/
theorem exponential_stability_of_lmi {a b : ℝ} (hab : a ≤ b) {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (hBd : IsUnit (sys.Bc * boundaryBd a b nₚ))
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (CoupledState a b nₒ nₚ))
    (hgen : ∀ u : S.domain, ∃ (x : StateVec nₒ) (w : W22Function a b nₚ),
      (u : CoupledState a b nₒ nₚ) = WithLp.toLp 2 (x, w.toL2) ∧
        sys.Bc.toEuclideanLin w.boundaryTrace = 0 ∧
        S.generator ⟨(u : CoupledState a b nₒ nₚ), by rw [S.generator_domain]; exact u.property⟩ =
          sys.coupledOpApply x w)
    {eps : ℝ} (heps : 0 < eps) (d₁ d₂ : ℕ) (K : PIParams a b nₒ nₚ)
    (hPos : InPositiveCone hab d₁ d₂ (K - eps • identityPIParams a b nₒ nₚ))
    (hNeg : InPositiveCone hab d₁ d₂ (lmiDerivPIParams sys K eps)) :
    S.IsUniformlyExponentiallyStable := by
  refine S.isUniformlyExponentiallyStable_iff.mpr
    ⟨eps / (2 * (‖piOp hab K‖ + 1)), by positivity,
      max 1 (Real.sqrt ((‖piOp hab K‖ + 1) / eps)), ?_⟩
  simpa only [neg_div] using hasGrowthBound_of_lmi hab sys hBd S hgen heps d₁ d₂ K hPos hNeg

/-- **Theorem 10 (Eqs. (41)–(43)) on canonical `TauCeti.Wkp`**:
Uniform exponential stability from the LMI cone conditions when the generator domain is
parameterized directly by `W22Vec a b nₚ` with `B_c z_b = 0`. -/
theorem exponential_stability_of_lmi_wkp {a b : ℝ} (hab : a < b) {nₒ mₒ pₒ nₚ mₚ pₚ : ℕ}
    (sys : PdeOdeSystem a b nₒ mₒ pₒ nₚ mₚ pₚ)
    (hBd : IsUnit (sys.Bc * boundaryBd a b nₚ))
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (CoupledState a b nₒ nₚ))
    (hgen : ∀ u : S.domain, ∃ (x : StateVec nₒ) (v : W22Vec a b nₚ),
      (u : CoupledState a b nₒ nₚ) = WithLp.toLp 2 (x, W22Vec.toL2 v) ∧
        sys.Bc.toEuclideanLin (W22Vec.boundaryTrace hab v) = 0 ∧
        S.generator ⟨(u : CoupledState a b nₒ nₚ), by rw [S.generator_domain]; exact u.property⟩ =
          sys.coupledOpApply x (W22Function.ofWkp hab v))
    {eps : ℝ} (heps : 0 < eps) (d₁ d₂ : ℕ) (K : PIParams a b nₒ nₚ)
    (hPos : InPositiveCone hab.le d₁ d₂ (K - eps • identityPIParams a b nₒ nₚ))
    (hNeg : InPositiveCone hab.le d₁ d₂ (lmiDerivPIParams sys K eps)) :
    S.IsUniformlyExponentiallyStable := by
  refine exponential_stability_of_lmi hab.le sys hBd S ?_ heps d₁ d₂ K hPos hNeg
  intro u
  obtain ⟨x, v, huv, hbc, hact⟩ := hgen u
  exact ⟨x, W22Function.ofWkp hab v,
    by simpa only [W22Function.ofWkp_toL2] using huv,
    by simpa only [W22Function.ofWkp_boundaryTrace] using hbc,
    hact⟩

end

end Papers.arxiv_1812_07186
