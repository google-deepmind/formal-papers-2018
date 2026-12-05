module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RoughPath.RoughIntegral
public import Papers.arxiv_1803_11039.ItoCorrection

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Joint fOU RDE Rough Path Enhancement, Shifts, Chain Rule, and Rough Integral Consistency

Formalizes the 9-block joint RDE rough path enhancement `fouJointStepTwo` and fOU step-two rough
area `fouStepTwo`, Stratonovich–Itô shifts, orthogonal equivariance, the stationary fOU bridge,
the rough chain rule (Lemma 4.1), and Gubinelli `RoughPath.roughIntegral` consistency from
Sections 2.1–2.4, 3.2, and 4.2.1 of Zhongmin Qian and Xingcheng Xu (`arXiv:1803.11039v3`), proved
under standard Lean axioms.

## Source correspondence

* `arXiv:1803.11039v3`, Sections 2.3–2.4 & 3.2 (Eq. (2.7), `fOU_ActaMS.tex:301–331`):
  `fouCrossBD`, `fouCrossDB`, `fouCrossDD`, `fouStepTwo`, `fouCrossXB`, `fouCrossBX`,
  `fouCrossBT`, `fouCrossXT`, `fouCrossTB`, `fouCrossTX`, `fouCrossTT`, `fouJointPath`,
  `fouJointStepTwo`, `isChenMultiplicativeOn_fouStepTwo`, `isChenMultiplicativeOn_fouJointStepTwo`,
  `fouStepTwo_add_transpose`, `isPRoughPathOn_fouStepTwo`, `fouRoughIntegralX`,
  `fouRoughIntegralXDB`, `fouRoughIntegralXDB_fbmItoStepTwo`, `fouStepTwo_fbmItoStepTwo`,
  `fouRoughIntegralX_fbmItoStepTwo_smul_one`, `fouStepTwo_orthogonal`,
  `fouRoughIntegralX_fouStepTwo_orthogonal`, `fouStationary_eq_fouProcess_of_nonneg`,
  `fouRoughIntegralX_zero_eq_stationary_four_terms`.
* `arXiv:1803.11039v3`, Section 4.2.1 (Lemma 4.1, Eq. (4.13), `fOU_ActaMS.tex:1300–1306`):
  `fou_rough_chain_rule`,
  `fou_rough_chain_rule_smul_one`.
* `arXiv:1803.11039v3`, Section 2.1 (`Gubinelli rough integral consistency`):
  `matrixSelfControlledPath`, `fouRoughIntegralX_eq_roughIntegral`,
  `fouRoughIntegralX_entry_eq_roughIntegral`.

-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter Matrix MeasureTheory RoughPath Set
open scoped ENNReal Matrix.Norms.Frobenius NNReal Topology

section FrobeniusTopology

/-- Local Frobenius `ENormedAddCommMonoid` instance on `d × d` real matrices. -/
noncomputable local instance instFrobeniusENormedAddCommMonoid {d : ℕ} :
    ENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ)
    Matrix.frobeniusNormedAddCommGroup

/-- Local low-priority Frobenius `ContinuousENorm` instance on `d × d` real matrices. -/
noncomputable local instance (priority := low) instFrobeniusContinuousENorm {d : ℕ} :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  (instFrobeniusENormedAddCommMonoid (d := d)).toContinuousENorm

noncomputable local instance instFrobeniusCompleteSpace {d : ℕ} :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))

noncomputable local instance instMatrixPseudoMetrizableSpace {d : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

noncomputable local instance instMatrixIsNormableSpace {d : ℕ} :
    IsNormableSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (IsNormableSpace ℝ (Fin d → Fin d → ℝ))

/-- Local `NormedAddCommGroup` instance on `(Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable local instance instVecMatrixCLMNormedAddCommGroup {d : ℕ} :
    NormedAddCommGroup ((Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Local `NormedSpace` instance on `(Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable local instance instVecMatrixCLMNormedSpace {d : ℕ} :
    NormedSpace ℝ ((Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ) :=
  ContinuousLinearMap.toNormedSpace

private noncomputable def matEntryCLM {d : ℕ} (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma intervalIntegral_matrix_apply {d : ℕ} {a b : ℝ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℝ} (hf : IntervalIntegrable f volume a b) (i j : Fin d) :
    (∫ r in a..b, f r) i j = ∫ r in a..b, f r i j :=
  ((matEntryCLM i j).intervalIntegral_comp_comm hf).symm

/-! ### 1. Joint fOU RDE Rough Path Enhancement (Eq. (2.7), Section 2.3) -/

private noncomputable def fouPath {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (t : ℝ) : Fin d → ℝ :=
  fouProcess Γ S x₀ (fun u _ ↦ b u) t ()

private noncomputable def fouDriftPart {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (t : ℝ) : Fin d → ℝ :=
  fouPath Γ S x₀ b t - S.mulVec (b t)

/-- Cross block `∫_s^t B_{s,u} ⊗ dD_u = -∫_s^t (B_u - B_s) ⊗ (Γ X_u) du`. -/
noncomputable def fouCrossBD {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(∫ u in st.1..st.2, matrixOuterProd (Fin d) (b u - b st.1)
    (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ())))

/-- Cross block `∫_s^t D_{s,u} ⊗ dB_u` defined pathwise via integration by parts. -/
noncomputable def fouCrossDB {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  matrixOuterProd (Fin d)
      ((fouProcess Γ S x₀ (fun r _ ↦ b r) st.2 () - S.mulVec (b st.2)) -
        (fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 () - S.mulVec (b st.1))) (b st.2 - b st.1) +
    ∫ u in st.1..st.2, matrixOuterProd (Fin d)
      (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ())) (b u - b st.1)

/-- Drift-drift block `∫_s^t D_{s,u} ⊗ dD_u = -∫_s^t (D_u - D_s) ⊗ (Γ X_u) du`. -/
noncomputable def fouCrossDD {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(∫ u in st.1..st.2, matrixOuterProd (Fin d)
    ((fouProcess Γ S x₀ (fun r _ ↦ b r) u () - S.mulVec (b u)) -
      (fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 () - S.mulVec (b st.1)))
    (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ())))

/-- Induced step-two rough area `𝕏_{s,t}` of the fOU solution (Eq. (2.11)). -/
noncomputable def fouStepTwo {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  S * 𝔹 st * Sᵀ + S * fouCrossBD Γ S x₀ b st + fouCrossDB Γ S x₀ b st * Sᵀ +
    fouCrossDD Γ S x₀ b st

/-- Joint off-diagonal block `ℤ^{21}_{s,t} = ∫_s^t X_{s,u} ⊗ dB_u`. -/
noncomputable def fouCrossXB {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) :
    Matrix (Fin d) (Fin d) ℝ := S * 𝔹 st + fouCrossDB Γ S x₀ b st

/-- Joint off-diagonal block `ℤ^{12}_{s,t} = ∫_s^t B_{s,u} ⊗ dX_u`. -/
noncomputable def fouCrossBX {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) :
    Matrix (Fin d) (Fin d) ℝ := 𝔹 st * Sᵀ + fouCrossBD Γ S x₀ b st

/-- Time-cross block `∫_s^t (B_u - B_s) du`. -/
noncomputable def fouCrossBT {d : ℕ} (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : Fin d → ℝ :=
  ∫ u in st.1..st.2, (b u - b st.1)

/-- Time-cross block `∫_s^t (X_u - X_s) du`. -/
noncomputable def fouCrossXT {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : Fin d → ℝ :=
  ∫ u in st.1..st.2, (fouProcess Γ S x₀ (fun r _ ↦ b r) u () -
    fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 ())

/-- Time-cross block `∫_s^t (u - s) dB_u`. -/
noncomputable def fouCrossTB {d : ℕ} (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : Fin d → ℝ :=
  (st.2 - st.1) • (b st.2 - b st.1) - fouCrossBT b st

/-- Time-cross block `∫_s^t (u - s) dX_u`. -/
noncomputable def fouCrossTX {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : Fin d → ℝ :=
  (st.2 - st.1) • (fouProcess Γ S x₀ (fun r _ ↦ b r) st.2 () -
    fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 ()) - fouCrossXT Γ S x₀ b st

/-- Time-time block `(1 / 2) * (t - s)^2`. -/
noncomputable def fouCrossTT (st : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * (st.2 - st.1) ^ 2

/-- Joint path `Z_t = (B_t, X_t, t)` (`arXiv:1803.11039v3`, Section 2.3,
`fOU_ActaMS.tex:308–314`). -/
noncomputable def fouJointPath {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (t : ℝ) : Fin d ⊕ Fin d ⊕ Unit → ℝ
  | Sum.inl i => b t i
  | Sum.inr (Sum.inl i) => fouProcess Γ S x₀ (fun r _ ↦ b r) t () i
  | Sum.inr (Sum.inr ()) => t

/-- Full `3 × 3` block step-two matrix `ℤ_{s,t}` of the joint RDE (Eq. (2.11)). -/
noncomputable def fouJointStepTwo {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) :
    Matrix (Fin d ⊕ Fin d ⊕ Unit) (Fin d ⊕ Fin d ⊕ Unit) ℝ :=
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl i, Sum.inl j => 𝔹 st i j
    | Sum.inl i, Sum.inr (Sum.inl j) => fouCrossBX Γ S x₀ b 𝔹 st i j
    | Sum.inl i, Sum.inr (Sum.inr ()) => fouCrossBT b st i
    | Sum.inr (Sum.inl i), Sum.inl j => fouCrossXB Γ S x₀ b 𝔹 st i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => fouStepTwo Γ S x₀ b 𝔹 st i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => fouCrossXT Γ S x₀ b st i
    | Sum.inr (Sum.inr ()), Sum.inl j => fouCrossTB b st j
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl j) => fouCrossTX Γ S x₀ b st j
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => fouCrossTT st

theorem fouCrossBD_def {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) : fouCrossBD Γ S x₀ b = fun st ↦
      -(∫ u in st.1..st.2, matrixOuterProd (Fin d) (b u - b st.1)
        (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ()))) := rfl

@[grind =] theorem fouCrossBD_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : fouCrossBD Γ S x₀ b st =
      -(∫ u in st.1..st.2, matrixOuterProd (Fin d) (b u - b st.1)
        (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ()))) := rfl

theorem fouCrossDB_def {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) : fouCrossDB Γ S x₀ b = fun st ↦
      matrixOuterProd (Fin d)
          ((fouProcess Γ S x₀ (fun r _ ↦ b r) st.2 () - S.mulVec (b st.2)) -
            (fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 () - S.mulVec (b st.1)))
          (b st.2 - b st.1) +
        ∫ u in st.1..st.2, matrixOuterProd (Fin d)
          (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ())) (b u - b st.1) := rfl

@[grind =] theorem fouCrossDB_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : fouCrossDB Γ S x₀ b st =
      matrixOuterProd (Fin d)
          ((fouProcess Γ S x₀ (fun r _ ↦ b r) st.2 () - S.mulVec (b st.2)) -
            (fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 () - S.mulVec (b st.1)))
          (b st.2 - b st.1) +
        ∫ u in st.1..st.2, matrixOuterProd (Fin d)
          (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ())) (b u - b st.1) := rfl

theorem fouCrossDD_def {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) : fouCrossDD Γ S x₀ b = fun st ↦
      -(∫ u in st.1..st.2, matrixOuterProd (Fin d)
        ((fouProcess Γ S x₀ (fun r _ ↦ b r) u () - S.mulVec (b u)) -
          (fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 () - S.mulVec (b st.1)))
        (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ()))) := rfl

@[grind =] theorem fouCrossDD_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : fouCrossDD Γ S x₀ b st =
      -(∫ u in st.1..st.2, matrixOuterProd (Fin d)
        ((fouProcess Γ S x₀ (fun r _ ↦ b r) u () - S.mulVec (b u)) -
          (fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 () - S.mulVec (b st.1)))
        (Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ()))) := rfl

theorem fouStepTwo_def {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) :
    fouStepTwo Γ S x₀ b 𝔹 = fun st ↦
      S * 𝔹 st * Sᵀ + S * fouCrossBD Γ S x₀ b st + fouCrossDB Γ S x₀ b st * Sᵀ +
        fouCrossDD Γ S x₀ b st := rfl

@[grind =] theorem fouStepTwo_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) :
    fouStepTwo Γ S x₀ b 𝔹 st =
      S * 𝔹 st * Sᵀ + S * fouCrossBD Γ S x₀ b st + fouCrossDB Γ S x₀ b st * Sᵀ +
        fouCrossDD Γ S x₀ b st := rfl

theorem fouCrossXB_def {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) :
    fouCrossXB Γ S x₀ b 𝔹 = fun st ↦ S * 𝔹 st + fouCrossDB Γ S x₀ b st := rfl

@[grind =] theorem fouCrossXB_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) :
    fouCrossXB Γ S x₀ b 𝔹 st = S * 𝔹 st + fouCrossDB Γ S x₀ b st := rfl

theorem fouCrossBX_def {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) :
    fouCrossBX Γ S x₀ b 𝔹 = fun st ↦ 𝔹 st * Sᵀ + fouCrossBD Γ S x₀ b st := rfl

@[grind =] theorem fouCrossBX_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (st : ℝ × ℝ) :
    fouCrossBX Γ S x₀ b 𝔹 st = 𝔹 st * Sᵀ + fouCrossBD Γ S x₀ b st := rfl

@[grind =] theorem fouCrossBT_apply {d : ℕ} (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) :
    fouCrossBT b st = ∫ u in st.1..st.2, (b u - b st.1) := rfl

@[grind =] theorem fouCrossXT_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : fouCrossXT Γ S x₀ b st =
      ∫ u in st.1..st.2, (fouProcess Γ S x₀ (fun r _ ↦ b r) u () -
        fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 ()) := rfl

@[grind =] theorem fouCrossTB_apply {d : ℕ} (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) :
    fouCrossTB b st = (st.2 - st.1) • (b st.2 - b st.1) - fouCrossBT b st := rfl

@[grind =] theorem fouCrossTX_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (st : ℝ × ℝ) : fouCrossTX Γ S x₀ b st =
      (st.2 - st.1) • (fouProcess Γ S x₀ (fun r _ ↦ b r) st.2 () -
        fouProcess Γ S x₀ (fun r _ ↦ b r) st.1 ()) - fouCrossXT Γ S x₀ b st := rfl

@[grind =] theorem fouCrossTT_apply (st : ℝ × ℝ) :
    fouCrossTT st = (1 / 2 : ℝ) * (st.2 - st.1) ^ 2 := rfl

private lemma continuous_outerProd {d : ℕ} {f g : ℝ → (Fin d → ℝ)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun r ↦ matrixOuterProd (Fin d) (f r) (g r)) :=
  (matrixOuterProdCLM d).continuous₂.comp (hf.prodMk hg)

private lemma intervalIntegral_outerProd_apply {d : ℕ} {f g : ℝ → (Fin d → ℝ)}
    (hf : Continuous f) (hg : Continuous g) (a b : ℝ) (i j : Fin d) :
    (∫ r in a..b, matrixOuterProd (Fin d) (f r) (g r)) i j = ∫ r in a..b, f r i * g r j :=
  intervalIntegral_matrix_apply ((continuous_outerProd hf hg).intervalIntegrable a b) i j

private lemma mul_matrixOuterProd {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    A * matrixOuterProd (Fin d) u v * B = matrixOuterProd (Fin d) (A.mulVec u) (Bᵀ.mulVec v) := by
  ext i j; simp only [Matrix.mul_apply, matrixOuterProd_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_integral_outerProd {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    {f g : ℝ → (Fin d → ℝ)} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    A * (∫ r in a..b, matrixOuterProd (Fin d) (f r) (g r)) * B =
      ∫ r in a..b, matrixOuterProd (Fin d) (A.mulVec (f r)) (Bᵀ.mulVec (g r)) := by
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip B).comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) A)
  have hL := L.intervalIntegral_comp_comm
    ((continuous_outerProd hf hg).intervalIntegrable (μ := volume) a b)
  change (∫ r in a..b, A * matrixOuterProd (Fin d) (f r) (g r) * B) =
      A * (∫ r in a..b, matrixOuterProd (Fin d) (f r) (g r)) * B at hL
  rw [← hL]; exact intervalIntegral.integral_congr fun r _ ↦ mul_matrixOuterProd A B (f r) (g r)

private lemma transpose_integral_outerProd {d : ℕ} {f g : ℝ → (Fin d → ℝ)}
    (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    (∫ r in a..b, matrixOuterProd (Fin d) (f r) (g r))ᵀ =
      ∫ r in a..b, matrixOuterProd (Fin d) (g r) (f r) := by
  have htr : (∫ r in a..b, (matrixOuterProd (Fin d) (f r) (g r))ᵀ) =
      (∫ r in a..b, matrixOuterProd (Fin d) (f r) (g r))ᵀ :=
    (matrixTransposeCLM d).intervalIntegral_comp_comm
      ((continuous_outerProd hf hg).intervalIntegrable a b)
  rw [← htr]; exact intervalIntegral.integral_congr fun r _ ↦ by
    ext i j; simp [matrixOuterProd_apply, mul_comm]

private lemma continuous_mulVec_of_cont {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {f : ℝ → (Fin d → ℝ)} (hf : Continuous f) : Continuous (fun r ↦ M.mulVec (f r)) :=
  (Matrix.mulVecLin M).toContinuousLinearMap.continuous.comp hf

private lemma continuous_fouPath {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) : Continuous (fouPath Γ S x₀ b) :=
  continuous_fouProcess Γ S x₀ (B := fun r _ ↦ b r) (ω := ()) hb

private lemma continuous_fouDriftPart {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) : Continuous (fouDriftPart Γ S x₀ b) :=
  (continuous_fouPath Γ S x₀ hb).sub (continuous_mulVec_of_cont S hb)

private lemma fouDriftPart_sub {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (s t : ℝ) :
    fouDriftPart Γ S x₀ b t - fouDriftPart Γ S x₀ b s =
      -(∫ u in s..t, Γ.mulVec (fouPath Γ S x₀ b u)) := by
  have hx := continuous_mulVec_of_cont Γ (continuous_fouPath Γ S x₀ hb)
  have hs := fouProcess_integral_sde Γ S x₀ (B := fun r _ ↦ b r) (ω := ()) hb s
  have ht := fouProcess_integral_sde Γ S x₀ (B := fun r _ ↦ b r) (ω := ()) hb t
  have hsub := intervalIntegral.integral_add_adjacent_intervals
    (hx.intervalIntegrable (μ := volume) 0 s) (hx.intervalIntegrable (μ := volume) s t)
  ext i; have hsi := congrFun hs i; have hti := congrFun ht i; have hsubi := congrFun hsub i
  simp only [fouDriftPart, fouPath, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hsi hti hsubi ⊢
  linarith

private lemma fouCross_left_chen {d : ℕ} {f g : ℝ → (Fin d → ℝ)} (hf : Continuous f)
    (hg : Continuous g) (s u t : ℝ) :
    -(∫ r in s..t, matrixOuterProd (Fin d) (f r - f s) (g r)) =
      -(∫ r in s..u, matrixOuterProd (Fin d) (f r - f s) (g r)) +
      -(∫ r in u..t, matrixOuterProd (Fin d) (f r - f u) (g r)) +
      matrixOuterProd (Fin d) (f u - f s) (-(∫ r in u..t, g r)) := by
  have hfs : Continuous (fun r ↦ f r - f s) := hf.sub continuous_const
  have hfu : Continuous (fun r ↦ f r - f u) := hf.sub continuous_const
  have hsu := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_outerProd hfs hg).intervalIntegrable (μ := volume) s u)
    ((continuous_outerProd hfs hg).intervalIntegrable (μ := volume) u t)
  have hut : (∫ r in u..t, matrixOuterProd (Fin d) (f r - f s) (g r)) =
      (∫ r in u..t, matrixOuterProd (Fin d) (f r - f u) (g r)) +
        matrixOuterProd (Fin d) (f u - f s) (∫ r in u..t, g r) := by
    have hL : (∫ r in u..t, matrixOuterProd (Fin d) (f u - f s) (g r)) =
        matrixOuterProd (Fin d) (f u - f s) (∫ r in u..t, g r) :=
      (matrixOuterProdCLM d (f u - f s)).intervalIntegral_comp_comm
        (hg.intervalIntegrable (μ := volume) u t)
    rw [intervalIntegral.integral_congr fun r _ ↦ show matrixOuterProd (Fin d) (f r - f s) (g r) =
        matrixOuterProd (Fin d) (f r - f u) (g r) + matrixOuterProd (Fin d) (f u - f s) (g r) by
          ext i j; simp only [Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply]; ring,
      intervalIntegral.integral_add ((continuous_outerProd hfu hg).intervalIntegrable u t)
        ((continuous_outerProd continuous_const hg).intervalIntegrable u t), hL]
  rw [← hsu, hut, map_neg]; abel

private lemma fouCrossDB_chen {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (s u t : ℝ) :
    fouCrossDB Γ S x₀ b (s, t) = fouCrossDB Γ S x₀ b (s, u) + fouCrossDB Γ S x₀ b (u, t) +
      matrixOuterProd (Fin d) (fouDriftPart Γ S x₀ b u - fouDriftPart Γ S x₀ b s) (b t - b u) := by
  let g (r : ℝ) := Γ.mulVec (fouPath Γ S x₀ b r)
  have hg : Continuous g := continuous_mulVec_of_cont Γ (continuous_fouPath Γ S x₀ hb)
  have hbs : Continuous (fun r ↦ b r - b s) := hb.sub continuous_const
  have hbu : Continuous (fun r ↦ b r - b u) := hb.sub continuous_const
  have hsu := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_outerProd hg hbs).intervalIntegrable (μ := volume) s u)
    ((continuous_outerProd hg hbs).intervalIntegrable (μ := volume) u t)
  have hut : (∫ r in u..t, matrixOuterProd (Fin d) (g r) (b r - b s)) =
      (∫ r in u..t, matrixOuterProd (Fin d) (g r) (b r - b u)) +
        matrixOuterProd (Fin d) (∫ r in u..t, g r) (b u - b s) := by
    have hL : (∫ r in u..t, matrixOuterProd (Fin d) (g r) (b u - b s)) =
        matrixOuterProd (Fin d) (∫ r in u..t, g r) (b u - b s) :=
      ((matrixOuterProdCLM d).flip (b u - b s)).intervalIntegral_comp_comm
        (hg.intervalIntegrable (μ := volume) u t)
    rw [intervalIntegral.integral_congr fun r _ ↦ show matrixOuterProd (Fin d) (g r) (b r - b s) =
        matrixOuterProd (Fin d) (g r) (b r - b u) + matrixOuterProd (Fin d) (g r) (b u - b s) by
          ext i j; simp only [Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply]; ring,
      intervalIntegral.integral_add ((continuous_outerProd hg hbu).intervalIntegrable u t)
        ((continuous_outerProd hg continuous_const).intervalIntegrable u t), hL]
  have hD : ∫ r in u..t, g r = -(fouDriftPart Γ S x₀ b t - fouDriftPart Γ S x₀ b u) := by
    rw [fouDriftPart_sub Γ S x₀ hb u t, neg_neg]
  simp only [fouCrossDB]
  change matrixOuterProd (Fin d) (fouDriftPart Γ S x₀ b t - fouDriftPart Γ S x₀ b s) (b t - b s) +
      (∫ r in s..t, matrixOuterProd (Fin d) (g r) (b r - b s)) =
    matrixOuterProd (Fin d) (fouDriftPart Γ S x₀ b u - fouDriftPart Γ S x₀ b s) (b u - b s) +
      (∫ r in s..u, matrixOuterProd (Fin d) (g r) (b r - b s)) +
    (matrixOuterProd (Fin d) (fouDriftPart Γ S x₀ b t - fouDriftPart Γ S x₀ b u) (b t - b u) +
      (∫ r in u..t, matrixOuterProd (Fin d) (g r) (b r - b u))) + _
  rw [← hsu, hut, hD]; ext i j
  simp only [Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply, Pi.neg_apply]; ring

/-- **Exact Chen's identity for `fouStepTwo`** (`arXiv:1803.11039v3`, Section 2.3). -/
theorem isChenMultiplicativeOn_fouStepTwo {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b)
    {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} {Tset : Set ℝ}
    (h𝔹 : IsChenMultiplicativeOn (matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (chordalIncrement b st, 𝔹 st)) Tset) :
    IsChenMultiplicativeOn (matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (chordalIncrement (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ()) st,
        fouStepTwo Γ S x₀ b 𝔹 st)) Tset := by
  rw [isChenMultiplicativeOn_iff] at h𝔹 ⊢; intro s u t hs hu ht
  have h𝔹_st : 𝔹 (s, t) = 𝔹 (s, u) + 𝔹 (u, t) + matrixOuterProd (Fin d) (b u - b s) (b t - b u) :=
    by simpa [snd_chenMul, chordalIncrement_apply] using congrArg Prod.snd (h𝔹 hs hu ht)
  have hg := continuous_mulVec_of_cont Γ (continuous_fouPath Γ S x₀ hb)
  have hBD : fouCrossBD Γ S x₀ b (s, t) = fouCrossBD Γ S x₀ b (s, u) + fouCrossBD Γ S x₀ b (u, t) +
      matrixOuterProd (Fin d) (b u - b s) (fouDriftPart Γ S x₀ b t - fouDriftPart Γ S x₀ b u) := by
    rw [fouDriftPart_sub Γ S x₀ hb u t]; exact fouCross_left_chen hb hg s u t
  have hDD : fouCrossDD Γ S x₀ b (s, t) = fouCrossDD Γ S x₀ b (s, u) + fouCrossDD Γ S x₀ b (u, t) +
      matrixOuterProd (Fin d) (fouDriftPart Γ S x₀ b u - fouDriftPart Γ S x₀ b s)
        (fouDriftPart Γ S x₀ b t - fouDriftPart Γ S x₀ b u) := by
    rw [fouDriftPart_sub Γ S x₀ hb u t]
    exact fouCross_left_chen (continuous_fouDriftPart Γ S x₀ hb) hg s u t
  have hDB := fouCrossDB_chen Γ S x₀ hb s u t
  have hSL (u v : Fin d → ℝ) : S * matrixOuterProd (Fin d) u v =
      matrixOuterProd (Fin d) (S.mulVec u) v := by simpa using mul_matrixOuterProd S 1 u v
  have hSR (u v : Fin d → ℝ) : matrixOuterProd (Fin d) u v * Sᵀ =
      matrixOuterProd (Fin d) u (S.mulVec v) := by simpa using mul_matrixOuterProd 1 Sᵀ u v
  ext i j
  · simp [chordalIncrement_apply]
  · simp only [snd_chenMul, fouStepTwo, chordalIncrement_apply, h𝔹_st, hBD, hDD, hDB, mul_add,
      add_mul, hSL, hSR, Matrix.add_apply, toLinearMap₁₂_matrixOuterProdCLM, matrixOuterProd_apply,
      fouDriftPart, fouPath, Matrix.mulVec_sub, Pi.sub_apply]; ring

private lemma intervalIntegral_sub_base_chen {d : ℕ} {f : ℝ → (Fin d → ℝ)} (hf : Continuous f)
    (s u t : ℝ) : (∫ r in s..t, (f r - f s)) =
      (∫ r in s..u, (f r - f s)) + (∫ r in u..t, (f r - f u)) + (t - u) • (f u - f s) := by
  have hfs : Continuous (fun r ↦ f r - f s) := hf.sub continuous_const
  have hfu : Continuous (fun r ↦ f r - f u) := hf.sub continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfs.intervalIntegrable s u)
      (hfs.intervalIntegrable u t),
    intervalIntegral.integral_congr (a := u) (b := t) fun r _ ↦ show f r - f s =
      (f r - f u) + (f u - f s) by abel,
    intervalIntegral.integral_add (hfu.intervalIntegrable u t)
      (continuous_const.intervalIntegrable u t), intervalIntegral.integral_const, add_assoc]

/-- **Blockwise Chen's identity for `fouJointStepTwo`** (`arXiv:1803.11039v3`, Section 2.3,
`fOU_ActaMS.tex:308–314`). -/
theorem isChenMultiplicativeOn_fouJointStepTwo {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b)
    {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} {Tset : Set ℝ}
    (h𝔹 : IsChenMultiplicativeOn (matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (chordalIncrement b st, 𝔹 st)) Tset) :
    IsChenMultiplicativeOn (matrixOuterProd (Fin d ⊕ Fin d ⊕ Unit))
      (fun st ↦ (chordalIncrement (fouJointPath Γ S x₀ b) st,
        fouJointStepTwo Γ S x₀ b 𝔹 st)) Tset := by
  have hX := isChenMultiplicativeOn_fouStepTwo Γ S x₀ hb h𝔹
  rw [isChenMultiplicativeOn_iff] at h𝔹 hX ⊢; intro s u t hs hu ht
  have h𝔹_st : 𝔹 (s, t) = 𝔹 (s, u) + 𝔹 (u, t) + matrixOuterProd (Fin d) (b u - b s) (b t - b u) :=
    by simpa [snd_chenMul, chordalIncrement_apply] using congrArg Prod.snd (h𝔹 hs hu ht)
  have hX_st : fouStepTwo Γ S x₀ b 𝔹 (s, t) = fouStepTwo Γ S x₀ b 𝔹 (s, u) +
      fouStepTwo Γ S x₀ b 𝔹 (u, t) + matrixOuterProd (Fin d)
        (fouPath Γ S x₀ b u - fouPath Γ S x₀ b s) (fouPath Γ S x₀ b t - fouPath Γ S x₀ b u) := by
    simpa [snd_chenMul, chordalIncrement_apply, fouPath] using congrArg Prod.snd (hX hs hu ht)
  have hg := continuous_mulVec_of_cont Γ (continuous_fouPath Γ S x₀ hb)
  have hBD : fouCrossBD Γ S x₀ b (s, t) = fouCrossBD Γ S x₀ b (s, u) + fouCrossBD Γ S x₀ b (u, t) +
      matrixOuterProd (Fin d) (b u - b s) (fouDriftPart Γ S x₀ b t - fouDriftPart Γ S x₀ b u) := by
    rw [fouDriftPart_sub Γ S x₀ hb u t]; exact fouCross_left_chen hb hg s u t
  have hDB := fouCrossDB_chen Γ S x₀ hb s u t
  have hbt := intervalIntegral_sub_base_chen hb s u t
  have hxt := intervalIntegral_sub_base_chen (continuous_fouPath Γ S x₀ hb) s u t
  have hSL (u v : Fin d → ℝ) : S * matrixOuterProd (Fin d) u v =
      matrixOuterProd (Fin d) (S.mulVec u) v := by simpa using mul_matrixOuterProd S 1 u v
  have hSR (u v : Fin d → ℝ) : matrixOuterProd (Fin d) u v * Sᵀ =
      matrixOuterProd (Fin d) u (S.mulVec v) := by simpa using mul_matrixOuterProd 1 Sᵀ u v
  ext p q
  · simp [chordalIncrement_apply]
  · simp only [snd_chenMul, chordalIncrement_apply, Matrix.add_apply]
    rcases p with i | (i | ⟨⟩) <;> rcases q with j | (j | ⟨⟩)
    · simpa [fouJointStepTwo, fouJointPath, matrixOuterProd_apply] using
        congrFun (congrFun h𝔹_st i) j
    · simp only [fouJointStepTwo, Matrix.of_apply, fouCrossBX, h𝔹_st, hBD, add_mul, hSR,
        Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply, fouJointPath, fouDriftPart, fouPath,
        Matrix.mulVec_sub]; ring
    · simp only [fouJointStepTwo, Matrix.of_apply, matrixOuterProd_apply]
      change (∫ r in s..t, b r - b s) i =
        (∫ r in s..u, b r - b s) i + (∫ r in u..t, b r - b u) i + (b u i - b s i) * (t - u)
      have hi := congrFun hbt i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi, Pi.sub_apply]; ring
    · simp only [fouJointStepTwo, Matrix.of_apply, fouCrossXB, h𝔹_st, hDB, mul_add, hSL,
        Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply, fouJointPath, fouDriftPart, fouPath,
        Matrix.mulVec_sub]; ring
    · simpa [fouJointStepTwo, fouJointPath, matrixOuterProd_apply, fouPath] using
        congrFun (congrFun hX_st i) j
    · simp only [fouJointStepTwo, Matrix.of_apply, matrixOuterProd_apply]
      have hi := congrFun hxt i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      change (∫ r in s..t, fouPath Γ S x₀ b r - fouPath Γ S x₀ b s) i =
        (∫ r in s..u, fouPath Γ S x₀ b r - fouPath Γ S x₀ b s) i +
        (∫ r in u..t, fouPath Γ S x₀ b r - fouPath Γ S x₀ b u) i +
        (fouPath Γ S x₀ b u i - fouPath Γ S x₀ b s i) * (t - u)
      rw [hi, Pi.sub_apply]; ring
    · simp only [fouJointStepTwo, Matrix.of_apply, fouCrossTB, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, matrixOuterProd_apply, fouJointPath]
      have hj := congrFun hbt j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      change (t - s) * (b t j - b s j) - (∫ r in s..t, b r - b s) j =
        ((u - s) * (b u j - b s j) - (∫ r in s..u, b r - b s) j) +
        ((t - u) * (b t j - b u j) - (∫ r in u..t, b r - b u) j) + (u - s) * (b t j - b u j)
      rw [hj, Pi.sub_apply]; ring
    · simp only [fouJointStepTwo, Matrix.of_apply, fouCrossTX, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, matrixOuterProd_apply, fouJointPath]
      have hj := congrFun hxt j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      change (t - s) * (fouPath Γ S x₀ b t j - fouPath Γ S x₀ b s j) -
          (∫ r in s..t, fouPath Γ S x₀ b r - fouPath Γ S x₀ b s) j =
        ((u - s) * (fouPath Γ S x₀ b u j - fouPath Γ S x₀ b s j) -
          (∫ r in s..u, fouPath Γ S x₀ b r - fouPath Γ S x₀ b s) j) +
        ((t - u) * (fouPath Γ S x₀ b t j - fouPath Γ S x₀ b u j) -
          (∫ r in u..t, fouPath Γ S x₀ b r - fouPath Γ S x₀ b u) j) +
        (u - s) * (fouPath Γ S x₀ b t j - fouPath Γ S x₀ b u j)
      rw [hj, Pi.sub_apply]; ring
    · simp only [fouJointStepTwo, Matrix.of_apply, fouCrossTT, matrixOuterProd_apply, Pi.sub_apply,
        fouJointPath]; ring

private lemma intervalIntegral_outerProd_ibp {d : ℕ} {f g : ℝ → (Fin d → ℝ)}
    (hf : Continuous f) (hg : Continuous g) {df dg : ℝ → (Fin d → ℝ)}
    (hdf_cont : Continuous df) (hdg_cont : Continuous dg)
    (hdf : ∀ k : Fin d, ∀ u : ℝ, HasDerivAt (fun r ↦ f r k) (df u k) u)
    (hdg : ∀ k : Fin d, ∀ u : ℝ, HasDerivAt (fun r ↦ g r k) (dg u k) u) (s t : ℝ) :
    (∫ u in s..t, matrixOuterProd (Fin d) (f u) (dg u)) +
      (∫ u in s..t, matrixOuterProd (Fin d) (df u) (g u)) =
      matrixOuterProd (Fin d) (f t) (g t) - matrixOuterProd (Fin d) (f s) (g s) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, matrixOuterProd_apply,
    intervalIntegral_outerProd_apply hf hdg_cont, intervalIntegral_outerProd_apply hdf_cont hg]
  have hfi : Continuous (fun r ↦ f r i) := (continuous_apply i).comp hf
  have hgj : Continuous (fun r ↦ g r j) := (continuous_apply j).comp hg
  have hdfi : Continuous (fun r ↦ df r i) := (continuous_apply i).comp hdf_cont
  have hdgj : Continuous (fun r ↦ dg r j) := (continuous_apply j).comp hdg_cont
  have hadd := intervalIntegral.integral_add
    ((hfi.mul hdgj).intervalIntegrable (μ := volume) s t)
    ((hdfi.mul hgj).intervalIntegrable (μ := volume) s t)
  change (∫ u in s..t, ((fun r ↦ f r i) * (fun r ↦ dg r j)) u) +
      (∫ u in s..t, ((fun r ↦ df r i) * (fun r ↦ g r j)) u) = _
  rw [← hadd]
  exact (intervalIntegral.integral_congr fun u _ ↦ add_comm (f u i * dg u j) (df u i * g u j)).trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hdf i u).mul (hdg j u))
      (((hdfi.mul hgj).add (hfi.mul hdgj)).intervalIntegrable s t))

/-- **Geometric shuffle preservation for `fouStepTwo`**: if `𝔹 + 𝔹ᵀ = B_{s,t} ⊗ B_{s,t}`, then
`𝕏 + 𝕏ᵀ = X_{s,t} ⊗ X_{s,t}`. -/
theorem fouStepTwo_add_transpose {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    {s t : ℝ} (hgeom : 𝔹 (s, t) + (𝔹 (s, t))ᵀ = matrixOuterProd (Fin d) (b t - b s) (b t - b s)) :
    fouStepTwo Γ S x₀ b 𝔹 (s, t) + (fouStepTwo Γ S x₀ b 𝔹 (s, t))ᵀ =
      matrixOuterProd (Fin d)
        (fouProcess Γ S x₀ (fun r _ ↦ b r) t () - fouProcess Γ S x₀ (fun r _ ↦ b r) s ())
        (fouProcess Γ S x₀ (fun r _ ↦ b r) t () - fouProcess Γ S x₀ (fun r _ ↦ b r) s ()) := by
  let g (r : ℝ) := Γ.mulVec (fouPath Γ S x₀ b r); let D := fouDriftPart Γ S x₀ b
  have hg : Continuous g := continuous_mulVec_of_cont Γ (continuous_fouPath Γ S x₀ hb)
  have hD : Continuous D := continuous_fouDriftPart Γ S x₀ hb
  have hbs : Continuous (fun r ↦ b r - b s) := hb.sub continuous_const
  have hDs : Continuous (fun r ↦ D r - D s) := hD.sub continuous_const
  have hBD_tr : (fouCrossBD Γ S x₀ b (s, t))ᵀ =
      -(∫ u in s..t, matrixOuterProd (Fin d) (g u) (b u - b s)) := by
    change (-(∫ u in s..t, matrixOuterProd (Fin d) (b u - b s) (g u)))ᵀ = _
    rw [Matrix.transpose_neg, transpose_integral_outerProd hbs hg]
  have hDD_sym : fouCrossDD Γ S x₀ b (s, t) + (fouCrossDD Γ S x₀ b (s, t))ᵀ =
      matrixOuterProd (Fin d) (D t - D s) (D t - D s) := by
    have hderiv (k : Fin d) (u : ℝ) : HasDerivAt (fun r ↦ D r k - D s k) ((-g u) k) u := by
      simpa [D, g, fouDriftPart, fouPath] using
        (hasDerivAt_fouProcess_sub_mulVec Γ S x₀ (B := fun r _ ↦ b r) (ω := ()) hb u k).sub_const
          (D s k)
    have hibp := intervalIntegral_outerProd_ibp hDs hDs hg.neg hg.neg hderiv hderiv s t
    have hneg1 : (∫ u in s..t, matrixOuterProd (Fin d) (D u - D s) (-g u)) =
        fouCrossDD Γ S x₀ b (s, t) := by
      rw [fouCrossDD, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        ext i j
        simp only [Matrix.neg_apply, matrixOuterProd_apply, D, fouDriftPart, fouPath, g,
          Pi.sub_apply, Pi.neg_apply]; ring
    have hneg2 : (∫ u in s..t, matrixOuterProd (Fin d) (-g u) (D u - D s)) =
        (fouCrossDD Γ S x₀ b (s, t))ᵀ := by
      rw [fouCrossDD, Matrix.transpose_neg]
      change _ = -(∫ u in s..t, matrixOuterProd (Fin d) (D u - D s) (g u))ᵀ
      rw [transpose_integral_outerProd hDs hg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by ext i j; simp [matrixOuterProd_apply]
    have h0mat : matrixOuterProd (Fin d) (D s - D s) (D s - D s) = 0 := by ext i j; simp
    change (∫ u in s..t, matrixOuterProd (Fin d) (D u - D s) (-g u)) +
        (∫ u in s..t, matrixOuterProd (Fin d) (-g u) (D u - D s)) =
      matrixOuterProd (Fin d) (D t - D s) (D t - D s) -
        matrixOuterProd (Fin d) (D s - D s) (D s - D s) at hibp
    rwa [hneg1, hneg2, h0mat, sub_zero] at hibp
  have hD_tr : (fouCrossBD Γ S x₀ b (s, t))ᵀ + fouCrossDB Γ S x₀ b (s, t) =
      matrixOuterProd (Fin d) (D t - D s) (b t - b s) := by
    rw [hBD_tr, fouCrossDB]
    change -(∫ u in s..t, matrixOuterProd (Fin d) (g u) (b u - b s)) +
        (matrixOuterProd (Fin d) (D t - D s) (b t - b s) +
          ∫ u in s..t, matrixOuterProd (Fin d) (g u) (b u - b s)) = _
    abel
  have hD_tr2 : fouCrossBD Γ S x₀ b (s, t) + (fouCrossDB Γ S x₀ b (s, t))ᵀ =
      matrixOuterProd (Fin d) (b t - b s) (D t - D s) := by
    have h := congrArg Matrix.transpose hD_tr
    rw [Matrix.transpose_add, Matrix.transpose_transpose] at h
    exact h.trans (by ext i j; simp [matrixOuterProd_apply]; ring)
  have hSL (u v : Fin d → ℝ) : S * matrixOuterProd (Fin d) u v =
      matrixOuterProd (Fin d) (S.mulVec u) v := by simpa using mul_matrixOuterProd S 1 u v
  have hSR (u v : Fin d → ℝ) : matrixOuterProd (Fin d) u v * Sᵀ =
      matrixOuterProd (Fin d) u (S.mulVec v) := by simpa using mul_matrixOuterProd 1 Sᵀ u v
  have hrearr : fouStepTwo Γ S x₀ b 𝔹 (s, t) + (fouStepTwo Γ S x₀ b 𝔹 (s, t))ᵀ =
      S * (𝔹 (s, t) + (𝔹 (s, t))ᵀ) * Sᵀ +
      S * (fouCrossBD Γ S x₀ b (s, t) + (fouCrossDB Γ S x₀ b (s, t))ᵀ) +
      ((fouCrossBD Γ S x₀ b (s, t))ᵀ + fouCrossDB Γ S x₀ b (s, t)) * Sᵀ +
      (fouCrossDD Γ S x₀ b (s, t) + (fouCrossDD Γ S x₀ b (s, t))ᵀ) := by
    simp only [fouStepTwo, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      mul_add, add_mul, Matrix.mul_assoc]; abel
  rw [hrearr, hgeom, hD_tr, hD_tr2, hDD_sym, mul_matrixOuterProd, hSL, hSR,
    Matrix.transpose_transpose]
  ext i j; simp only [Matrix.add_apply, matrixOuterProd_apply, D, fouDriftPart, fouPath,
    Matrix.mulVec_sub, Pi.sub_apply]; ring

private lemma hasFiniteTwoParamPVar_young_cross {d : ℕ} {p T : ℝ} (hp : 2 ≤ p) (hT : 0 ≤ T)
    {g₁ g₂ : ℝ → (Fin d → ℝ)}
    (hg₁ : HasFinitePVariationOn p g₁ (Icc 0 T)) (hg₂_cont : ContinuousOn g₂ (Icc 0 T)) :
    HasFiniteTwoParamPVar (p / 2)
      (fun st : ℝ × ℝ ↦ ∫ u in st.1..st.2, matrixOuterProd (Fin d) (g₁ u - g₁ st.1) (g₂ u)) 0 T ∧
    HasFiniteTwoParamPVar (p / 2)
      (fun st : ℝ × ℝ ↦ ∫ u in st.1..st.2, matrixOuterProd (Fin d) (g₂ u) (g₁ u - g₁ st.1))
      0 T := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hg₂_cont
  let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0; have hp0 : 0 < p := by linarith
  let ω₁ : ℝ × ℝ → ℝ≥0 := pVariationControl p g₁
  let ω : ℝ × ℝ → ℝ≥0 := fun st ↦ ω₁ st ^ (1 / 2 : ℝ) * timeControl st ^ (1 - (1 / 2 : ℝ))
  let C : ℝ := (d : ℝ) * M * (T + 1)
  have hω : IsControlOn ω (Icc 0 T) :=
    (isControlOn_pVariationControl hp0 hg₁).rpow_mul_rpow (isControlOn_timeControl (Icc 0 T))
      (by norm_num) (by norm_num)
  have hbd (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
      (F : ℝ → Matrix (Fin d) (Fin d) ℝ)
      (hF : ∀ u ∈ Ioc s t, ‖F u‖ ≤ (d : ℝ) * (ω₁ (s, t) : ℝ) ^ (1 / p) * M) :
      ‖∫ u in s..t, F u‖ ≤ C * (ω (s, t) : ℝ) ^ (1 / (p / 2)) := by
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (C := (d : ℝ) * (ω₁ (s, t) : ℝ) ^ (1 / p) * M) fun u hu ↦ hF u (uIoc_of_le hst ▸ hu)
    rw [abs_of_nonneg hts] at hint
    have h12 : (ω (s, t) : ℝ) ^ (1 / (p / 2)) = (ω₁ (s, t) : ℝ) ^ (1 / p) * (t - s) ^ (1 / p) := by
      simp only [ω, NNReal.coe_mul, NNReal.coe_rpow, timeControl_of_le hst]
      rw [Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (Real.rpow_nonneg hts _),
        ← Real.rpow_mul (NNReal.coe_nonneg _), ← Real.rpow_mul hts,
        show (1 / 2 : ℝ) * (1 / (p / 2)) = 1 / p by field_simp,
        show (1 - (1 / 2 : ℝ)) * (1 / (p / 2)) = 1 / p by field_simp; ring]
    have hts_le : t - s ≤ (T + 1) * (t - s) ^ (1 / p) := by
      have hrpow : (t - s) ^ (1 - 1 / p) ≤ T + 1 := by
        rcases le_or_gt (t - s) 1 with hle1 | hgt1
        · exact (Real.rpow_le_one hts hle1 (sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))))
            |>.trans (by linarith)
        · exact (Real.rpow_le_self_of_one_le hgt1.le
            (by linarith [div_nonneg zero_le_one hp0.le])).trans (by linarith [hs.1, ht.2])
      rcases eq_or_ne (t - s) 0 with hz | hz
      · rw [hz, Real.zero_rpow (div_ne_zero one_ne_zero hp0.ne'), mul_zero]
      · calc t - s = (t - s) ^ (1 - 1 / p) * (t - s) ^ (1 / p) := by
              rw [← Real.rpow_add (lt_of_le_of_ne hts (Ne.symm hz)), sub_add_cancel, Real.rpow_one]
          _ ≤ (T + 1) * (t - s) ^ (1 / p) :=
              mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hts _)
    calc _ ≤ (d : ℝ) * (ω₁ (s, t) : ℝ) ^ (1 / p) * M * (t - s) := hint
      _ ≤ (d : ℝ) * (ω₁ (s, t) : ℝ) ^ (1 / p) * M * ((T + 1) * (t - s) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hts_le (by positivity)
      _ = C * (ω (s, t) : ℝ) ^ (1 / (p / 2)) := by rw [h12]; dsimp [C]; ring
  have hpt (s t u : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) (hu : u ∈ Ioc s t) :
      ‖g₁ u - g₁ s‖ ≤ (ω₁ (s, t) : ℝ) ^ (1 / p) ∧ ‖g₂ u‖ ≤ M :=
    ⟨by rw [pVariationControl_rpow_one_div hp0 g₁ hst, ← dist_eq_norm]
        exact (hg₁.mono (Icc_subset_Icc hs.1 ht.2)).dist_le_pVariationSeminorm hp0
          ⟨hu.1.le, hu.2⟩ (left_mem_Icc.mpr hst),
      (hM₀ u ⟨hs.1.trans hu.1.le, hu.2.trans ht.2⟩).trans (le_max_left M₀ 0)⟩
  exact ⟨(hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control (C := C) (half_pos hp0)
      (by positivity) hω fun s t hs ht hst ↦ hbd s t hs ht hst _ fun u hu ↦
        (norm_matrixOuterProdCLM_apply_le d _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (hpt s t u hs ht hst hu).1 (Nat.cast_nonneg d))
            (hpt s t u hs ht hst hu).2 (norm_nonneg _) (by positivity))).1,
    (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control (C := C) (half_pos hp0)
      (by positivity) hω fun s t hs ht hst ↦ hbd s t hs ht hst _ fun u hu ↦
        ((norm_matrixOuterProdCLM_apply_le d _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (hpt s t u hs ht hst hu).2 (Nat.cast_nonneg d))
            (hpt s t u hs ht hst hu).1 (norm_nonneg _) (by positivity))).trans_eq (by ring)).1⟩

private lemma fou_pVar_one_integral {d : ℕ} (T : ℝ) {g : ℝ → (Fin d → ℝ)}
    (hg : ContinuousOn g (Icc 0 T)) :
    HasFinitePVariationOn 1 (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hg
    refine (hasFinitePVariationOn_iff_exists_control zero_lt_one).mpr
      ⟨timeControl, max M₀ 0, isControlOn_timeControl (Icc 0 T), le_max_right M₀ 0,
        fun s t hs ht hst ↦ ?_⟩
    have hdiff : (∫ u in (0 : ℝ)..t, g u) - (∫ u in (0 : ℝ)..s, g u) = ∫ u in s..t, g u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hg.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
        ((hg.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hst)]; abel
    rw [hdiff, timeControl_of_le hst, div_one, Real.rpow_one]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := max M₀ 0)
      fun u hu ↦ (hM₀ u ⟨hs.1.trans (uIoc_of_le hst ▸ hu).1.le, (uIoc_of_le hst ▸ hu).2.trans ht.2⟩)
        |>.trans (le_max_left M₀ 0)
    rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at hle
  · rw [Icc_eq_empty hT]; exact hasFinitePVariationOn_empty _ _

private lemma mem_Icc_of_mem_uIcc_Icc {T s t u : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hu : u ∈ uIcc s t) : u ∈ Icc 0 T := by
  rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hs.1.trans h1, h2.trans ht.2⟩
  · exact ⟨ht.1.trans h1, h2.trans hs.2⟩

private lemma continuousOn_joint_integral_diff {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {g₁ g₂ : ℝ → (Fin d → ℝ)} (hg₁ : ContinuousOn g₁ (Icc 0 T)) (hg₂ : ContinuousOn g₂ (Icc 0 T)) :
    ContinuousOn
        (fun st : ℝ × ℝ ↦ ∫ u in st.1..st.2, matrixOuterProd (Fin d) (g₁ u - g₁ st.1) (g₂ u))
        (Icc 0 T ×ˢ Icc 0 T) ∧
      ContinuousOn
        (fun st : ℝ × ℝ ↦ ∫ u in st.1..st.2, matrixOuterProd (Fin d) (g₂ u) (g₁ u - g₁ st.1))
        (Icc 0 T ×ˢ Icc 0 T) := by
  let p₁ (u : ℝ) : Fin d → ℝ := g₁ (Set.projIcc 0 T hT u)
  let p₂ (u : ℝ) : Fin d → ℝ := g₂ (Set.projIcc 0 T hT u)
  have hp₁ : Continuous p₁ := hg₁.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun u ↦ (Set.projIcc 0 T hT u).2
  have hp₂ : Continuous p₂ := hg₂.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun u ↦ (Set.projIcc 0 T hT u).2
  have hcontA := continuous_outerProd hp₁ hp₂
  have hFA := intervalIntegral.continuous_primitive
    (fun a b ↦ hcontA.intervalIntegrable (μ := volume) a b) 0
  have hF₂ := intervalIntegral.continuous_primitive
    (fun a b ↦ hp₂.intervalIntegrable (μ := volume) a b) 0
  have hcongr (st : ℝ × ℝ) : (∫ u in st.1..st.2, matrixOuterProd (Fin d) (p₁ u - p₁ st.1) (p₂ u)) =
      ((∫ u in (0 : ℝ)..st.2, matrixOuterProd (Fin d) (p₁ u) (p₂ u)) -
        ∫ u in (0 : ℝ)..st.1, matrixOuterProd (Fin d) (p₁ u) (p₂ u)) -
      matrixOuterProd (Fin d) (p₁ st.1)
        ((∫ u in (0 : ℝ)..st.2, p₂ u) - ∫ u in (0 : ℝ)..st.1, p₂ u) := by
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hcontA.intervalIntegrable (μ := volume) 0 st.1)
      (hcontA.intervalIntegrable (μ := volume) st.1 st.2)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hp₂.intervalIntegrable (μ := volume) 0 st.1)
      (hp₂.intervalIntegrable (μ := volume) st.1 st.2)
    have hL : (∫ u in st.1..st.2, matrixOuterProd (Fin d) (p₁ st.1) (p₂ u)) =
        matrixOuterProd (Fin d) (p₁ st.1) (∫ u in st.1..st.2, p₂ u) :=
      (matrixOuterProdCLM d (p₁ st.1)).intervalIntegral_comp_comm
        (hp₂.intervalIntegrable (μ := volume) st.1 st.2)
    rw [intervalIntegral.integral_congr fun u _ ↦ show matrixOuterProd (Fin d) (p₁ u - p₁ st.1)
        (p₂ u) = matrixOuterProd (Fin d) (p₁ u) (p₂ u) - matrixOuterProd (Fin d) (p₁ st.1) (p₂ u)
          by ext i j; simp only [Matrix.sub_apply, matrixOuterProd_apply, Pi.sub_apply]; ring,
      intervalIntegral.integral_sub (hcontA.intervalIntegrable st.1 st.2)
        ((continuous_outerProd continuous_const hp₂).intervalIntegrable st.1 st.2), hL,
      show (∫ u in st.1..st.2, matrixOuterProd (Fin d) (p₁ u) (p₂ u)) = _ from
        eq_sub_of_add_eq' hsp1,
      show (∫ u in st.1..st.2, p₂ u) = _ from eq_sub_of_add_eq' hsp2]
  have h1 : Continuous (fun st : ℝ × ℝ ↦
      ∫ u in st.1..st.2, matrixOuterProd (Fin d) (p₁ u - p₁ st.1) (p₂ u)) := by
    simp_rw [hcongr]
    exact ((hFA.comp continuous_snd).sub (hFA.comp continuous_fst)).sub
      ((matrixOuterProdCLM d).continuous₂.comp ((hp₁.comp continuous_fst).prodMk
        ((hF₂.comp continuous_snd).sub (hF₂.comp continuous_fst))))
  have h2 : Continuous (fun st : ℝ × ℝ ↦
      ∫ u in st.1..st.2, matrixOuterProd (Fin d) (p₂ u) (p₁ u - p₁ st.1)) := by
    rw [show (fun st : ℝ × ℝ ↦ ∫ u in st.1..st.2, matrixOuterProd (Fin d) (p₂ u) (p₁ u - p₁ st.1)) =
        fun st ↦ (∫ u in st.1..st.2, matrixOuterProd (Fin d) (p₁ u - p₁ st.1) (p₂ u))ᵀ from
      funext fun st ↦ (transpose_integral_outerProd (hp₁.sub continuous_const) hp₂ st.1 st.2).symm]
    exact (matrixTransposeCLM d).continuous.comp h1
  refine ⟨h1.continuousOn.congr fun st hst ↦ ?_, h2.continuousOn.congr fun st hst ↦ ?_⟩ <;>
    refine intervalIntegral.integral_congr fun u hu ↦ ?_ <;>
    simp only [p₁, p₂, Set.projIcc_of_mem hT (mem_Icc_of_mem_uIcc_Icc hst.1 hst.2 hu),
      Set.projIcc_of_mem hT hst.1]

/-- **Step-two `p`-rough path preservation for `fouStepTwo`** (Section 2.3). -/
theorem isPRoughPathOn_fouStepTwo {d : ℕ} {p T : ℝ} (hT : 0 ≤ T)
    (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hb : IsPRoughPathOn (matrixOuterProdCLM d) p b 𝔹 0 T) :
    IsPRoughPathOn (matrixOuterProdCLM d) p
      (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ()) (fouStepTwo Γ S x₀ b 𝔹) 0 T := by
  rcases hb with ⟨hp2, hp3, hchen, hcB, hc𝔹, hvB, hv𝔹⟩
  have hp0 : 0 < p := by linarith
  have hp2_ge : 1 ≤ p / 2 := by linarith
  let b1 (u : ℝ) : Fin d → ℝ := b (Set.projIcc 0 T hT u)
  have hb1_cont : Continuous b1 := hcB.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun u ↦ (Set.projIcc 0 T hT u).2
  have hb1_eq (u : ℝ) (hu : u ∈ Icc 0 T) : b1 u = b u := by simp only [b1, Set.projIcc_of_mem hT hu]
  have hx_eq (u : ℝ) (hu : u ∈ Icc 0 T) : fouPath Γ S x₀ b1 u = fouPath Γ S x₀ b u := by
    simp only [fouPath, fouProcess_apply, hb1_eq u hu]
    congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [hb1_eq s (mem_Icc_of_mem_uIcc_Icc (left_mem_Icc.mpr hT) hu hs)]
  have hD_eq (u : ℝ) (hu : u ∈ Icc 0 T) : fouDriftPart Γ S x₀ b1 u = fouDriftPart Γ S x₀ b u := by
    simp only [fouDriftPart, hx_eq u hu, hb1_eq u hu]
  have hstep_eq (st : ℝ × ℝ) (hst : st ∈ Icc 0 T ×ˢ Icc 0 T) :
      fouStepTwo Γ S x₀ b1 𝔹 st = fouStepTwo Γ S x₀ b 𝔹 st := by
    have h1 : fouCrossBD Γ S x₀ b1 st = fouCrossBD Γ S x₀ b st := by
      simp only [fouCrossBD]; congr 1; exact intervalIntegral.integral_congr fun u hu ↦ by
        have hm := mem_Icc_of_mem_uIcc_Icc hst.1 hst.2 hu
        have hxu : fouProcess Γ S x₀ (fun r _ ↦ b1 r) u () =
            fouProcess Γ S x₀ (fun r _ ↦ b r) u () := hx_eq u hm
        rw [hb1_eq u hm, hb1_eq st.1 hst.1, hxu]
    have h2 : fouCrossDB Γ S x₀ b1 st = fouCrossDB Γ S x₀ b st := by
      simp only [fouCrossDB]; congr 1
      · change matrixOuterProd (Fin d) (fouDriftPart Γ S x₀ b1 st.2 - fouDriftPart Γ S x₀ b1 st.1)
            (b1 st.2 - b1 st.1) = _
        rw [hD_eq st.2 hst.2, hD_eq st.1 hst.1, hb1_eq st.2 hst.2, hb1_eq st.1 hst.1]; rfl
      · exact intervalIntegral.integral_congr fun u hu ↦ by
          have hm := mem_Icc_of_mem_uIcc_Icc hst.1 hst.2 hu
          have hxu : fouProcess Γ S x₀ (fun r _ ↦ b1 r) u () =
              fouProcess Γ S x₀ (fun r _ ↦ b r) u () := hx_eq u hm
          rw [hb1_eq u hm, hb1_eq st.1 hst.1, hxu]
    have h3 : fouCrossDD Γ S x₀ b1 st = fouCrossDD Γ S x₀ b st := by
      simp only [fouCrossDD]; congr 1; exact intervalIntegral.integral_congr fun u hu ↦ by
        have hm := mem_Icc_of_mem_uIcc_Icc hst.1 hst.2 hu
        change matrixOuterProd (Fin d) (fouDriftPart Γ S x₀ b1 u - fouDriftPart Γ S x₀ b1 st.1)
            (Γ.mulVec (fouPath Γ S x₀ b1 u)) = _
        rw [hD_eq u hm, hD_eq st.1 hst.1, hx_eq u hm]; rfl
    simp only [fouStepTwo, h1, h2, h3]
  have hchen_x : IsChenMultiplicativeOn (matrixOuterProdCLM d).toLinearMap₁₂
      (fun st ↦ (chordalIncrement (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ()) st,
        fouStepTwo Γ S x₀ b 𝔹 st)) (Icc 0 T) := by
    have hchen_b1 : IsChenMultiplicativeOn (matrixOuterProdCLM d).toLinearMap₁₂
        (fun st ↦ (chordalIncrement b1 st, 𝔹 st)) (Icc 0 T) := by
      rw [isChenMultiplicativeOn_iff] at hchen ⊢; intro s u t hs hu ht
      have hs' := hchen hs hu ht
      simp only [chordalIncrement_apply] at hs' ⊢
      rw [hb1_eq s hs, hb1_eq u hu, hb1_eq t ht]; exact hs'
    have hx' := isChenMultiplicativeOn_fouStepTwo Γ S x₀ hb1_cont hchen_b1
    rw [isChenMultiplicativeOn_iff] at hx' ⊢; intro s u t hs hu ht
    have h' := hx' hs hu ht
    simp only [chordalIncrement_apply] at h' ⊢
    change (fouPath Γ S x₀ b1 t - fouPath Γ S x₀ b1 s, fouStepTwo Γ S x₀ b1 𝔹 (s, t)) =
      chenMul _ (fouPath Γ S x₀ b1 u - fouPath Γ S x₀ b1 s, fouStepTwo Γ S x₀ b1 𝔹 (s, u))
        (fouPath Γ S x₀ b1 t - fouPath Γ S x₀ b1 u, fouStepTwo Γ S x₀ b1 𝔹 (u, t)) at h'
    rwa [hx_eq s hs, hx_eq u hu, hx_eq t ht, hstep_eq (s, t) ⟨hs, ht⟩, hstep_eq (s, u) ⟨hs, hu⟩,
      hstep_eq (u, t) ⟨hu, ht⟩] at h'
  have hx_cont : ContinuousOn (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ()) (Icc 0 T) :=
    (continuous_fouPath Γ S x₀ hb1_cont).continuousOn.congr fun u hu ↦ (hx_eq u hu).symm
  have hΓx_cont : ContinuousOn (fun u ↦ Γ.mulVec (fouPath Γ S x₀ b u)) (Icc 0 T) :=
    (continuous_mulVec_of_cont Γ (continuous_fouPath Γ S x₀ hb1_cont)).continuousOn.congr
      fun u hu ↦ congrArg Γ.mulVec (hx_eq u hu).symm
  have hD_cont : ContinuousOn (fouDriftPart Γ S x₀ b) (Icc 0 T) :=
    (continuous_fouDriftPart Γ S x₀ hb1_cont).continuousOn.congr fun u hu ↦ (hD_eq u hu).symm
  have hD_var : HasFinitePVariationOn p (fouDriftPart Γ S x₀ b) (Icc 0 T) := by
    have hconst : HasFinitePVariationOn 1 (fun _ : ℝ ↦ fouDriftPart Γ S x₀ b 0) (Icc 0 T) :=
      (hasFinitePVariationOn_iff_exists_control zero_lt_one).mpr
        ⟨timeControl, 0, isControlOn_timeControl _, le_rfl, fun _ _ _ _ _ ↦ by simp⟩
    refine (((fou_pVar_one_integral T hΓx_cont).neg.add hconst le_rfl).congr fun t ht ↦ ?_).of_le
      zero_lt_one (by linarith)
    have hst := fouDriftPart_sub Γ S x₀ hb1_cont 0 t
    have hInt_eq : (∫ u in (0 : ℝ)..t, Γ.mulVec (fouPath Γ S x₀ b1 u)) =
        ∫ u in (0 : ℝ)..t, Γ.mulVec (fouPath Γ S x₀ b u) :=
      intervalIntegral.integral_congr fun u hu ↦
        congrArg Γ.mulVec (hx_eq u (mem_Icc_of_mem_uIcc_Icc (left_mem_Icc.mpr hT) ht hu))
    rw [hD_eq t ht, hD_eq 0 (left_mem_Icc.mpr hT), hInt_eq] at hst
    ext k; have hk := congrFun hst k; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hk ⊢
    linarith
  have hx_var : HasFinitePVariationOn p (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ())
      (Icc 0 T) :=
    (((Matrix.mulVecLin S).toContinuousLinearMap.hasFinitePVariationOn_comp (by linarith) hvB).add
      hD_var (by linarith)).congr fun r _ ↦ by simp [fouDriftPart, fouPath]
  obtain ⟨hcBD_joint, hcBD_t⟩ := continuousOn_joint_integral_diff hT hcB hΓx_cont
  obtain ⟨hcDD_joint, _⟩ := continuousOn_joint_integral_diff hT hD_cont hΓx_cont
  let LS := ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) S
  let RS := (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip Sᵀ
  have hcDB_joint : ContinuousOn (fouCrossDB Γ S x₀ b) (Icc 0 T ×ˢ Icc 0 T) :=
    (((matrixOuterProdCLM d).continuous₂.continuousOn.comp
      (((hD_cont.comp (continuousOn_snd (s := Icc 0 T ×ˢ Icc 0 T)) fun _ h ↦ h.2).sub
        (hD_cont.comp (continuousOn_fst (s := Icc 0 T ×ˢ Icc 0 T)) fun _ h ↦ h.1)).prodMk
        ((hcB.comp (continuousOn_snd (s := Icc 0 T ×ˢ Icc 0 T)) fun _ h ↦ h.2).sub
          (hcB.comp (continuousOn_fst (s := Icc 0 T ×ˢ Icc 0 T)) fun _ h ↦ h.1)))
      (mapsTo_univ _ _)).add hcBD_t).congr fun _ _ ↦ rfl
  have hc_step2 : ContinuousOn (fouStepTwo Γ S x₀ b 𝔹) (Icc 0 T ×ˢ Icc 0 T) :=
    (((RS.continuous.comp_continuousOn (LS.continuous.comp_continuousOn hc𝔹)).add
      (LS.continuous.comp_continuousOn hcBD_joint.neg)).add
      (RS.continuous.comp_continuousOn hcDB_joint)).add hcDD_joint.neg
  obtain ⟨hvBD, hvDB_int⟩ := hasFiniteTwoParamPVar_young_cross hp2 hT hvB hΓx_cont
  obtain ⟨hvDD, _⟩ := hasFiniteTwoParamPVar_young_cross hp2 hT hD_var hΓx_cont
  have hvDB : HasFiniteTwoParamPVar (p / 2) (fouCrossDB Γ S x₀ b) 0 T := by
    let ω : ℝ × ℝ → ℝ≥0 := fun st ↦ pVariationControl p (fouDriftPart Γ S x₀ b) st ^ (1 / 2 : ℝ) *
      pVariationControl p b st ^ (1 - (1 / 2 : ℝ))
    have hω := (isControlOn_pVariationControl hp0 hD_var).rpow_mul_rpow (θ := (1 / 2 : ℝ))
      (isControlOn_pVariationControl hp0 hvB) (by norm_num) (by norm_num)
    have hprod : HasFiniteTwoParamPVar (p / 2)
        (fun st : ℝ × ℝ ↦ matrixOuterProd (Fin d)
          (fouDriftPart Γ S x₀ b st.2 - fouDriftPart Γ S x₀ b st.1) (b st.2 - b st.1)) 0 T := by
      refine (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control (C := (d : ℝ)) (by positivity)
        (Nat.cast_nonneg d) hω fun u v hu hv huv ↦ ?_).1
      have hD_le : ‖fouDriftPart Γ S x₀ b v - fouDriftPart Γ S x₀ b u‖ ≤
          (pVariationControl p (fouDriftPart Γ S x₀ b) (u, v) : ℝ) ^ (1 / p) := by
        rw [pVariationControl_rpow_one_div hp0 _ huv, ← dist_eq_norm]
        exact (hD_var.mono (Icc_subset_Icc hu.1 hv.2)).dist_le_pVariationSeminorm hp0
          (right_mem_Icc.mpr huv) (left_mem_Icc.mpr huv)
      have hB_le : ‖b v - b u‖ ≤ (pVariationControl p b (u, v) : ℝ) ^ (1 / p) := by
        rw [pVariationControl_rpow_one_div hp0 _ huv, ← dist_eq_norm]
        exact (hvB.mono (Icc_subset_Icc hu.1 hv.2)).dist_le_pVariationSeminorm hp0
          (right_mem_Icc.mpr huv) (left_mem_Icc.mpr huv)
      have h12 : (ω (u, v) : ℝ) ^ (1 / (p / 2)) =
          (pVariationControl p (fouDriftPart Γ S x₀ b) (u, v) : ℝ) ^ (1 / p) *
            (pVariationControl p b (u, v) : ℝ) ^ (1 / p) := by
        simp only [ω, NNReal.coe_mul, NNReal.coe_rpow]
        rw [Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
            (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
          ← Real.rpow_mul (NNReal.coe_nonneg _), ← Real.rpow_mul (NNReal.coe_nonneg _),
          show (1 / 2 : ℝ) * (1 / (p / 2)) = 1 / p by field_simp,
          show (1 - (1 / 2 : ℝ)) * (1 / (p / 2)) = 1 / p by field_simp; ring]
      refine (norm_matrixOuterProdCLM_apply_le d _ _).trans ?_
      rw [h12, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hD_le hB_le (norm_nonneg _) (by positivity))
        (Nat.cast_nonneg d)
    exact hprod.add hvDB_int hp2_ge
  have hv_clm (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
      {R : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} (hR : HasFiniteTwoParamPVar (p / 2) R 0 T) :
      HasFiniteTwoParamPVar (p / 2) (fun st ↦ L (R st)) 0 T :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top) hR)
      (twoParamEPVar_comp_clm_le L R (by positivity) 0 T)
  exact ⟨hp2, hp3, hchen_x, hx_cont, hc_step2, hx_var,
    (((hv_clm RS (hv_clm LS hv𝔹)).add (hv_clm LS hvBD.neg) hp2_ge).add
      (hv_clm RS hvDB) hp2_ge).add hvDD.neg hp2_ge⟩

/-! ### 2. First-Level Rough Integrals, Stratonovich–Itô Shifts, Equivariance, and Lemma 4.1 -/

/-- First-level rough integral `∫_s^t X_u ⊗ d_{R_1} 𝕏_u = X_s ⊗ X_{s,t} + 𝕏_{s,t}` (Sec. 2.1). -/
noncomputable def fouRoughIntegralX {d : ℕ} (x : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  matrixOuterProd (Fin d) (x s) (x t - x s) + 𝕏 (s, t)

@[simp, grind =] theorem fouRoughIntegralX_apply {d : ℕ} (x : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) :
    fouRoughIntegralX x 𝕏 s t = matrixOuterProd (Fin d) (x s) (x t - x s) + 𝕏 (s, t) := rfl

/-- First-level rough integral `∫_0^t X_s ⊗ d_{R_1} 𝔹 = X_0 ⊗ (B_t - B_0) + ℤ^{21}_{0,t}`. -/
noncomputable def fouRoughIntegralXDB {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  matrixOuterProd (Fin d) (fouProcess Γ S x₀ (fun r _ ↦ b r) 0 ()) (b t - b 0) +
    fouCrossXB Γ S x₀ b 𝔹 (0, t)

@[simp, grind =] theorem fouRoughIntegralXDB_apply {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouRoughIntegralXDB Γ S x₀ b 𝔹 t =
      matrixOuterProd (Fin d) (fouProcess Γ S x₀ (fun r _ ↦ b r) 0 ()) (b t - b 0) +
        fouCrossXB Γ S x₀ b 𝔹 (0, t) := rfl

/-- Pathwise Stratonovich–Itô shift for `∫_0^t X_s ⊗ d_{R_1} B^{H,Itô}` (`H ≠ 0`, line 431). -/
theorem fouRoughIntegralXDB_fbmItoStepTwo {d : ℕ} {H : ℝ} (hH : H ≠ 0)
    (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (b : ℝ → (Fin d → ℝ))
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouRoughIntegralXDB Γ S x₀ b (fbmItoStepTwo H Γ 𝔹) t =
      fouRoughIntegralXDB Γ S x₀ b 𝔹 t - S * fouItoCorrection H Γ t := by
  simp [fouRoughIntegralXDB_apply, fouCrossXB, fbmItoStepTwo_apply, fouItoCorrection_zero hH,
    mul_sub]; abel

/-- Pathwise Stratonovich–Itô shift for `fouStepTwo` (`arXiv:1803.11039v3`, Section 2.3). -/
theorem fouStepTwo_fbmItoStepTwo {d : ℕ} (H : ℝ) (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (b : ℝ → (Fin d → ℝ)) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (s t : ℝ) :
    fouStepTwo Γ S x₀ b (fbmItoStepTwo H Γ 𝔹) (s, t) = fouStepTwo Γ S x₀ b 𝔹 (s, t) -
      S * (fouItoCorrection H Γ t - fouItoCorrection H Γ s) * Sᵀ := by
  simp only [fouStepTwo, fbmItoStepTwo_apply, mul_sub, sub_mul]; abel

/-- Pathwise Stratonovich–Itô shift for `∫_0^t X_s ⊗ d_{R_1} X` when `S = σ • 1` (line 1580). -/
theorem fouRoughIntegralX_fbmItoStepTwo_smul_one {d : ℕ} {H : ℝ} (hH : H ≠ 0) (σ : ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (b : ℝ → (Fin d → ℝ))
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ (σ • 1) x₀ b (fbmItoStepTwo H Γ 𝔹)) 0 t =
      fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ (σ • 1) x₀ b 𝔹) 0 t - σ ^ 2 • fouItoCorrection H Γ t := by
  rw [fouRoughIntegralX_apply, fouRoughIntegralX_apply, fouStepTwo_fbmItoStepTwo]
  simp only [fouItoCorrection_zero hH, sub_zero, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq]; abel

/-- **Orthogonal equivariance of `fouStepTwo`** (`arXiv:1803.11039v3`, Section 3.2,
`fOU_ActaMS.tex:1008`). -/
theorem fouStepTwo_orthogonal {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) (st : ℝ × ℝ) :
    fouStepTwo (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun r ↦ U.mulVec (b r))
        (fun pq ↦ U * 𝔹 pq * Uᵀ) st = U * fouStepTwo Γ (σ • 1) x₀ b 𝔹 st * Uᵀ := by
  have hUt : Uᵀ * U = 1 := (Matrix.mul_eq_one_comm_of_equiv (.refl _)).mp hU
  have hx_ort (r : ℝ) : fouPath (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u ↦ U.mulVec (b u)) r =
      U.mulVec (fouPath Γ (σ • 1) x₀ b r) :=
    (mulVec_fouProcess_orthogonal Γ σ x₀ (fun u _ ↦ b u) hU r ()).symm
  have hΓx_ort (r : ℝ) : (U * Γ * Uᵀ).mulVec
      (fouPath (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u ↦ U.mulVec (b u)) r) =
      U.mulVec (Γ.mulVec (fouPath Γ (σ • 1) x₀ b r)) := by
    rw [hx_ort, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUt, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hD_ort (r : ℝ) :
      fouDriftPart (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u ↦ U.mulVec (b u)) r =
      U.mulVec (fouDriftPart Γ (σ • 1) x₀ b r) := by
    simp only [fouDriftPart, hx_ort, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_sub]
  have hx := continuous_mulVec_of_cont Γ (continuous_fouPath Γ (σ • 1) x₀ hb)
  have hD := continuous_fouDriftPart Γ (σ • 1) x₀ hb
  have hb1 : Continuous (fun r ↦ b r - b st.1) := hb.sub continuous_const
  have hD1 :
      Continuous (fun r ↦ fouDriftPart Γ (σ • 1) x₀ b r - fouDriftPart Γ (σ • 1) x₀ b st.1) :=
    hD.sub continuous_const
  have hconj_int {f g : ℝ → (Fin d → ℝ)} (hf : Continuous f) (hg : Continuous g) :
      (∫ r in st.1..st.2, matrixOuterProd (Fin d) (U.mulVec (f r)) (U.mulVec (g r))) =
        U * (∫ r in st.1..st.2, matrixOuterProd (Fin d) (f r) (g r)) * Uᵀ := by
    rw [mul_integral_outerProd U Uᵀ hf hg, Matrix.transpose_transpose]
  have hBD : fouCrossBD (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun r ↦ U.mulVec (b r)) st =
      U * fouCrossBD Γ (σ • 1) x₀ b st * Uᵀ := by
    rw [fouCrossBD, fouCrossBD, Matrix.mul_neg, Matrix.neg_mul]
    change -(∫ r in st.1..st.2, matrixOuterProd (Fin d) (U.mulVec (b r) - U.mulVec (b st.1))
        ((U * Γ * Uᵀ).mulVec
          (fouPath (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u ↦ U.mulVec (b u)) r))) =
      -((U * ∫ r in st.1..st.2,
          matrixOuterProd (Fin d) (b r - b st.1) (Γ.mulVec (fouPath Γ (σ • 1) x₀ b r))) * Uᵀ)
    rw [← hconj_int hb1 hx]
    congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by rw [← Matrix.mulVec_sub, hΓx_ort]
  have hDB : fouCrossDB (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun r ↦ U.mulVec (b r)) st =
      U * fouCrossDB Γ (σ • 1) x₀ b st * Uᵀ := by
    simp only [fouCrossDB, Matrix.mul_add, Matrix.add_mul]; congr 1
    · change matrixOuterProd (Fin d) (fouDriftPart (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀)
            (fun u ↦ U.mulVec (b u)) st.2 - fouDriftPart (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀)
            (fun u ↦ U.mulVec (b u)) st.1) (U.mulVec (b st.2) - U.mulVec (b st.1)) = _
      rw [hD_ort, hD_ort, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, mul_matrixOuterProd,
        Matrix.transpose_transpose]; rfl
    · change (∫ r in st.1..st.2, matrixOuterProd (Fin d)
          ((U * Γ * Uᵀ).mulVec
            (fouPath (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u ↦ U.mulVec (b u)) r))
          (U.mulVec (b r) - U.mulVec (b st.1))) =
        U * (∫ r in st.1..st.2,
          matrixOuterProd (Fin d) (Γ.mulVec (fouPath Γ (σ • 1) x₀ b r)) (b r - b st.1)) * Uᵀ
      rw [← hconj_int hx hb1]
      exact intervalIntegral.integral_congr fun r _ ↦ by rw [hΓx_ort, ← Matrix.mulVec_sub]
  have hDD : fouCrossDD (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun r ↦ U.mulVec (b r)) st =
      U * fouCrossDD Γ (σ • 1) x₀ b st * Uᵀ := by
    rw [fouCrossDD, fouCrossDD, Matrix.mul_neg, Matrix.neg_mul]
    change -(∫ r in st.1..st.2, matrixOuterProd (Fin d)
          (fouDriftPart (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u ↦ U.mulVec (b u)) r -
            fouDriftPart (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u ↦ U.mulVec (b u)) st.1)
          ((U * Γ * Uᵀ).mulVec
            (fouPath (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u ↦ U.mulVec (b u)) r))) =
      -((U * ∫ r in st.1..st.2, matrixOuterProd (Fin d)
          (fouDriftPart Γ (σ • 1) x₀ b r - fouDriftPart Γ (σ • 1) x₀ b st.1)
          (Γ.mulVec (fouPath Γ (σ • 1) x₀ b r))) * Uᵀ)
    rw [← hconj_int hD1 hx]
    congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [hD_ort, hD_ort, ← Matrix.mulVec_sub, hΓx_ort]
  rw [fouStepTwo, fouStepTwo, hBD, hDB, hDD]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- **Orthogonal equivariance of `fouRoughIntegralX`** (`arXiv:1803.11039v3`,
`fOU_ActaMS.tex:1008`). -/
theorem fouRoughIntegralX_fouStepTwo_orthogonal {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x₀ : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1)
    (s t : ℝ) :
    fouRoughIntegralX
        (fun r ↦ fouProcess (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u _ ↦ U.mulVec (b u)) r ())
        (fouStepTwo (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun r ↦ U.mulVec (b r))
          (fun pq ↦ U * 𝔹 pq * Uᵀ)) s t =
      U * fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ (σ • 1) x₀ b 𝔹) s t * Uᵀ := by
  have hx (r : ℝ) : fouProcess (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun u _ ↦ U.mulVec (b u)) r () =
      U.mulVec (fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) r ()) :=
    (mulVec_fouProcess_orthogonal Γ σ x₀ (fun u _ ↦ b u) hU r ()).symm
  rw [fouRoughIntegralX_apply, fouRoughIntegralX_apply, hx s, hx t, ← Matrix.mulVec_sub,
    fouStepTwo_orthogonal Γ σ x₀ hb 𝔹 hU (s, t), Matrix.mul_add, Matrix.add_mul,
    mul_matrixOuterProd, Matrix.transpose_transpose]

/-- **Stationary fOU bridge** (`arXiv:1803.11039v3`, `fOU_ActaMS.tex:1158–1164`): on `t ≥ 0`,
the stationary
fOU path coincides with `fouProcess Γ S xbar0 b` started at `xbar0 = fouStationary Γ S b 0 ()`. -/
theorem fouStationary_eq_fouProcess_of_nonneg {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (hint0 : IntegrableOn (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * S).mulVec (b s)) (Iic 0))
    {t : ℝ} (ht : 0 ≤ t) : fouStationary Γ S (fun r _ ↦ b r) t () =
      fouProcess Γ S (fouStationary Γ S (fun r _ ↦ b r) 0 ()) (fun r _ ↦ b r) t () := by
  have hbr := fouProcess_zero_eq_stationary_sub Γ S (B := fun r _ ↦ b r) (ω := ()) hb hb0 hint0 ht
  ext i; have hi := congrFun hbr i
  simp only [fouProcess_apply, Matrix.mulVec_zero, zero_add, Pi.sub_apply, Pi.add_apply] at hi ⊢
  linarith

/-- **Lemma 4.1 (general `S`)**: rough integration chain rule for the
fOU SDE (`arXiv:1803.11039v3`, Section 4.2.1, `fOU_ActaMS.tex:1300–1367`). -/
theorem fou_rough_chain_rule {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouRoughIntegralX (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ S x₀ b 𝔹) 0 t =
      -(∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d)
        (fouProcess Γ S x₀ (fun u _ ↦ b u) s ())
        (fouProcess Γ S x₀ (fun u _ ↦ b u) s ())) * Γᵀ +
        fouRoughIntegralXDB Γ S x₀ b 𝔹 t * Sᵀ := by
  let x := fouPath Γ S x₀ b; let D := fouDriftPart Γ S x₀ b
  have hx := continuous_fouPath Γ S x₀ hb; have hD := continuous_fouDriftPart Γ S x₀ hb
  have hΓx := continuous_mulVec_of_cont Γ hx
  have hx0 : x 0 = x₀ := fouProcess_zero_time Γ S x₀ (ω := ()) hb0
  have hD0 : D 0 = x₀ := by simp [D, fouDriftPart, fouPath, hb0]
  have hD_ftc : D t - x₀ = -(∫ s in (0 : ℝ)..t, Γ.mulVec (x s)) := by
    simpa [D, hD0] using fouDriftPart_sub Γ S x₀ hb 0 t
  have hLS : S * fouCrossBD Γ S x₀ b (0, t) =
      -(∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (S.mulVec (b s)) (Γ.mulVec (x s))) := by
    change S * -(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (b u - b 0) (Γ.mulVec (x u))) = _
    have hmul := mul_integral_outerProd S 1 (f := fun r ↦ b r - b 0)
      (hb.sub continuous_const) hΓx 0 t
    rw [mul_neg, ← Matrix.mul_one (S * _), hmul]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [hb0, sub_zero, Matrix.transpose_one, Matrix.one_mulVec]
  have hint_Γ : (∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (x s) (x s)) * Γᵀ =
      ∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (x s) (Γ.mulVec (x s)) := by
    simpa using mul_integral_outerProd 1 Γᵀ hx hx 0 t
  have hSR (u v : Fin d → ℝ) : matrixOuterProd (Fin d) u v * Sᵀ =
      matrixOuterProd (Fin d) u (S.mulVec v) := by simpa using mul_matrixOuterProd 1 Sᵀ u v
  rw [fouRoughIntegralX_apply, fouStepTwo, fouRoughIntegralXDB_apply, fouCrossXB,
    Matrix.neg_mul, add_mul, add_mul, hSR]
  change matrixOuterProd (Fin d) (x 0) (x t - x 0) + (S * 𝔹 (0, t) * Sᵀ +
      S * fouCrossBD Γ S x₀ b (0, t) + fouCrossDB Γ S x₀ b (0, t) * Sᵀ +
      fouCrossDD Γ S x₀ b (0, t)) =
    -((∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (x s) (x s)) * Γᵀ) +
      (matrixOuterProd (Fin d) (x 0) (S.mulVec (b t - b 0)) +
        (S * 𝔹 (0, t) * Sᵀ + fouCrossDB Γ S x₀ b (0, t) * Sᵀ))
  rw [hx0, hb0, sub_zero, hLS, hint_Γ, fouCrossDD]
  have hcomb : (∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (S.mulVec (b s)) (Γ.mulVec (x s))) +
      (∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (D s - D 0) (Γ.mulVec (x s))) +
      matrixOuterProd (Fin d) x₀ (∫ s in (0 : ℝ)..t, Γ.mulVec (x s)) =
      ∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (x s) (Γ.mulVec (x s)) := by
    have hL : matrixOuterProd (Fin d) x₀ (∫ s in (0 : ℝ)..t, Γ.mulVec (x s)) =
        ∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) x₀ (Γ.mulVec (x s)) :=
      ((matrixOuterProdCLM d x₀).intervalIntegral_comp_comm
        (hΓx.intervalIntegrable (μ := volume) 0 t)).symm
    have hI₁ := (continuous_outerProd (continuous_mulVec_of_cont S hb) hΓx).intervalIntegrable
      (μ := volume) 0 t
    have hI₂ := (continuous_outerProd (f := fun r ↦ D r - D 0)
      (hD.sub continuous_const) hΓx).intervalIntegrable (μ := volume) 0 t
    have hI₃ := (continuous_outerProd (f := fun _ ↦ x₀) continuous_const hΓx).intervalIntegrable
      (μ := volume) 0 t
    rw [hL, ← intervalIntegral.integral_add hI₁ hI₂,
      ← intervalIntegral.integral_add (hI₁.add hI₂) hI₃]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      have hxs : (x s) = fun i ↦ (S.mulVec (b s)) i + D s i := by
        ext k; dsimp only [x, D, fouDriftPart, Pi.sub_apply]; ring
      ext i j
      simp only [Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply, hD0]
      rw [show fouPath Γ S x₀ b s = x s from rfl, congrFun hxs i]; ring
  have hxt : x t - x₀ = S.mulVec (b t) + (D t - x₀) := by
    dsimp only [x, D, fouDriftPart]; abel
  have hmat : matrixOuterProd (Fin d) x₀ (x t - x₀) =
      matrixOuterProd (Fin d) x₀ (S.mulVec (b t)) -
        matrixOuterProd (Fin d) x₀ (∫ s in (0 : ℝ)..t, Γ.mulVec (x s)) := by
    rw [hxt, hD_ftc]; ext i j; simp [matrixOuterProd_apply]; ring
  change matrixOuterProd (Fin d) x₀ (x t - x₀) + (S * 𝔹 (0, t) * Sᵀ -
      (∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (S.mulVec (b s)) (Γ.mulVec (x s))) +
      fouCrossDB Γ S x₀ b (0, t) * Sᵀ -
      (∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (D s - D 0) (Γ.mulVec (x s)))) = _
  rw [hmat, ← hcomb]; abel

/-- **Lemma 4.1 (`S = σ • 1`)**: Eq. (4.13) of `arXiv:1803.11039v3`. -/
theorem fou_rough_chain_rule_smul_one {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x₀ : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ (σ • 1) x₀ b 𝔹) 0 t =
      -(∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d)
        (fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) s ())
        (fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) s ())) * Γᵀ +
        σ • fouRoughIntegralXDB Γ (σ • 1) x₀ b 𝔹 t := by
  rw [fou_rough_chain_rule Γ (σ • 1) x₀ hb hb0 𝔹 t]
  simp [Matrix.transpose_smul, Matrix.transpose_one]

/-- **Four-term stationary-to-zero rough integral bridge** (`arXiv:1803.11039v3`,
`fOU_ActaMS.tex:1161–1163`). -/
theorem fouRoughIntegralX_zero_eq_stationary_four_terms {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (xbar0 : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    let e : ℝ → Fin d → ℝ := fun u ↦ (NormedSpace.exp (-u • Γ)).mulVec xbar0
    fouRoughIntegralX (fun r ↦ fouProcess Γ S 0 (fun u _ ↦ b u) r ())
        (fouStepTwo Γ S 0 b 𝔹) 0 t =
      fouRoughIntegralX (fun r ↦ fouProcess Γ S xbar0 (fun u _ ↦ b u) r ())
        (fouStepTwo Γ S xbar0 b 𝔹) 0 t +
        (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d)
          (fouProcess Γ S xbar0 (fun r _ ↦ b r) u ()) (Γ.mulVec (e u))) -
        (matrixOuterProd (Fin d) (e t) (fouProcess Γ S xbar0 (fun r _ ↦ b r) t ()) -
          matrixOuterProd (Fin d) xbar0 xbar0 +
          ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d)
            (Γ.mulVec (e u)) (fouProcess Γ S xbar0 (fun r _ ↦ b r) u ())) -
        ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (Γ.mulVec (e u)) := by
  intro e
  let x0 := fouPath Γ S 0 b; let xbar := fouPath Γ S xbar0 b
  let Dbar := fouDriftPart Γ S xbar0 b
  have hdiff (u : ℝ) : x0 u = xbar u - e u := by
    ext k; simp only [x0, xbar, e, fouPath, fouProcess_apply, Matrix.mulVec_zero, zero_add,
      Pi.sub_apply, Pi.add_apply]; abel
  have he_cont : Continuous e :=
    (continuous_fouPath Γ S xbar0 (b := fun _ ↦ (0 : Fin d → ℝ)) continuous_const).congr
      fun u ↦ by simp [e, fouPath, fouProcess_apply]
  have hΓe := continuous_mulVec_of_cont Γ he_cont
  have hxbar := continuous_fouPath Γ S xbar0 hb; have hΓxbar := continuous_mulVec_of_cont Γ hxbar
  have hDbar := continuous_fouDriftPart Γ S xbar0 hb
  have he0 : e 0 = xbar0 := by simp [e]
  have hDbar0 : Dbar 0 = xbar0 := by simp [Dbar, fouDriftPart, fouPath, hb0]
  have he_deriv (k : Fin d) (u : ℝ) : HasDerivAt (fun r ↦ e r k) ((-Γ.mulVec (e u)) k) u := by
    simpa [e, fouProcess_apply] using hasDerivAt_fouProcess_sub_mulVec Γ S xbar0
      (B := fun _ _ ↦ (0 : Fin d → ℝ)) (ω := ()) continuous_const u k
  have hDbar_deriv (k : Fin d) (u : ℝ) :
      HasDerivAt (fun r ↦ Dbar r k) ((-Γ.mulVec (xbar u)) k) u := by
    simpa [Dbar, fouDriftPart, fouPath, xbar] using
      hasDerivAt_fouProcess_sub_mulVec Γ S xbar0 (B := fun r _ ↦ b r) (ω := ()) hb u k
  have hibp :=
    intervalIntegral_outerProd_ibp he_cont hDbar hΓe.neg hΓxbar.neg he_deriv hDbar_deriv 0 t
  have hcr0 := fou_rough_chain_rule Γ S 0 hb hb0 𝔹 t
  have hcrb := fou_rough_chain_rule Γ S xbar0 hb hb0 𝔹 t
  have hXDB_diff : (fouRoughIntegralXDB Γ S 0 b 𝔹 t - fouRoughIntegralXDB Γ S xbar0 b 𝔹 t) * Sᵀ =
      -(matrixOuterProd (Fin d) (e t) (S.mulVec (b t)) +
        ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (S.mulVec (b u))) := by
    have hXDB : fouRoughIntegralXDB Γ S xbar0 b 𝔹 t - fouRoughIntegralXDB Γ S 0 b 𝔹 t =
        matrixOuterProd (Fin d) (e t) (b t) +
          ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (b u) := by
      have hxb0 : fouProcess Γ S xbar0 (fun r _ ↦ b r) 0 () = xbar0 :=
        fouProcess_zero_time Γ S xbar0 (ω := ()) hb0
      have hx00 : fouProcess Γ S 0 (fun r _ ↦ b r) 0 () = 0 :=
        fouProcess_zero_time Γ S 0 (ω := ()) hb0
      have hD_diff (u : ℝ) : fouDriftPart Γ S 0 b u = Dbar u - e u := by
        ext k; have hk := congrFun (hdiff u) k
        dsimp only [fouDriftPart, fouPath, Dbar, x0, xbar, Pi.sub_apply] at hk ⊢; linarith
      have hInt : (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (xbar u)) (b u)) -
          (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (x0 u)) (b u)) =
          ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (b u) := by
        rw [← intervalIntegral.integral_sub
          ((continuous_outerProd hΓxbar hb).intervalIntegrable 0 t)
          ((continuous_outerProd (continuous_mulVec_of_cont Γ (continuous_fouPath Γ S 0 hb)) hb)
            |>.intervalIntegrable 0 t)]
        exact intervalIntegral.integral_congr fun u _ ↦ by
          have hΓ_diff : Γ.mulVec (xbar u) - Γ.mulVec (x0 u) = Γ.mulVec (e u) := by
            rw [← Matrix.mulVec_sub]; congr 1; ext k
            have hk := congrFun (hdiff u) k; dsimp only [Pi.sub_apply] at hk ⊢; linarith
          ext i j
          simp only [Matrix.sub_apply, matrixOuterProd_apply]
          have hi := congrFun hΓ_diff i
          dsimp only [Pi.sub_apply] at hi
          linear_combination b u j * hi
      rw [fouRoughIntegralXDB_apply, fouRoughIntegralXDB_apply, fouCrossXB, fouCrossXB, hxb0, hx00,
        hb0, sub_zero, show matrixOuterProd (Fin d) 0 (b t) = 0 by ext i j; simp, zero_add]
      simp only [fouCrossDB, hxb0, hx00, hb0, sub_zero]
      have hDbt : fouProcess Γ S xbar0 (fun r _ ↦ b r) t () - S.mulVec (b t) = Dbar t := rfl
      have hDb0 : xbar0 - S.mulVec (0 : Fin d → ℝ) = Dbar 0 := by
        simp [Dbar, fouDriftPart, fouPath, hb0]
      have hDx0t : fouProcess Γ S 0 (fun r _ ↦ b r) t () - S.mulVec (b t) =
          fouDriftPart Γ S 0 b t := rfl
      have hDx00 : (0 : Fin d → ℝ) - S.mulVec (0 : Fin d → ℝ) = fouDriftPart Γ S 0 b 0 := by
        simp [fouDriftPart, fouPath, hx00, hb0]
      rw [hDbt, hDb0, hDx0t, hDx00, hD_diff t, hD_diff 0, hDbar0, he0, sub_self, sub_zero]
      change matrixOuterProd (Fin d) xbar0 (b t) + (S * 𝔹 (0, t) +
          (matrixOuterProd (Fin d) (Dbar t - xbar0) (b t) +
            ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (xbar u)) (b u))) -
        (S * 𝔹 (0, t) + (matrixOuterProd (Fin d) (Dbar t - e t) (b t) +
          ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (x0 u)) (b u))) = _
      rw [← hInt]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, matrixOuterProd_apply, Pi.sub_apply]
      ring
    have h1 : fouRoughIntegralXDB Γ S 0 b 𝔹 t - fouRoughIntegralXDB Γ S xbar0 b 𝔹 t =
        -(matrixOuterProd (Fin d) (e t) (b t) +
          ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (b u)) := by
      rw [← hXDB]; abel
    rw [h1, Matrix.neg_mul, add_mul, show matrixOuterProd (Fin d) (e t) (b t) * Sᵀ =
        matrixOuterProd (Fin d) (e t) (S.mulVec (b t)) by
          simpa using mul_matrixOuterProd 1 Sᵀ (e t) (b t)]
    have hmul_int : (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (b u)) * Sᵀ =
        ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (S.mulVec (b u)) := by
      simpa using mul_integral_outerProd 1 Sᵀ hΓe hb 0 t
    rw [hmul_int]
  have hquad : -(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (x0 u) (x0 u)) * Γᵀ +
      (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (xbar u) (xbar u)) * Γᵀ =
      (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (xbar u) (Γ.mulVec (e u))) +
        (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (Γ.mulVec (xbar u))) -
        ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (Γ.mulVec (e u)) := by
    rw [Matrix.neg_mul, ← Matrix.one_mul (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (x0 u) (x0 u)),
      ← Matrix.one_mul (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (xbar u) (xbar u)),
      mul_integral_outerProd 1 Γᵀ (continuous_fouPath Γ S 0 hb) (continuous_fouPath Γ S 0 hb) 0 t,
      mul_integral_outerProd 1 Γᵀ hxbar hxbar 0 t, Matrix.transpose_transpose]
    simp only [Matrix.one_mulVec]
    have hx0_int := (continuous_outerProd (continuous_fouPath Γ S 0 hb)
      (continuous_mulVec_of_cont Γ (continuous_fouPath Γ S 0 hb))).intervalIntegrable
        (μ := volume) 0 t
    have hxb_int := (continuous_outerProd hxbar hΓxbar).intervalIntegrable (μ := volume) 0 t
    have h1_int := (continuous_outerProd hxbar hΓe).intervalIntegrable (μ := volume) 0 t
    have h2_int := (continuous_outerProd he_cont hΓxbar).intervalIntegrable (μ := volume) 0 t
    have h3_int := (continuous_outerProd he_cont hΓe).intervalIntegrable (μ := volume) 0 t
    rw [neg_add_eq_sub, ← intervalIntegral.integral_sub hxb_int hx0_int,
      ← intervalIntegral.integral_add h1_int h2_int,
      ← intervalIntegral.integral_sub (h1_int.add h2_int) h3_int]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      have h0_diff : fouPath Γ S 0 b u = fouPath Γ S xbar0 b u - e u := hdiff u
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, matrixOuterProd_apply]
      rw [h0_diff, Matrix.mulVec_sub]
      simp only [Pi.sub_apply]
      ring
  have hhib : matrixOuterProd (Fin d) (e t) (Dbar t) - matrixOuterProd (Fin d) xbar0 xbar0 =
      -(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (Γ.mulVec (xbar u))) -
        ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (Dbar u) := by
    have h1 : (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (-Γ.mulVec (xbar u))) =
        -(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (Γ.mulVec (xbar u))) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun u _ ↦ by
        ext i j; simp [matrixOuterProd_apply]
    have h2 : (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (-Γ.mulVec (e u)) (Dbar u)) =
        -(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (Dbar u)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun u _ ↦ by
        ext i j; simp [matrixOuterProd_apply]
    have he0' : matrixOuterProd (Fin d) (e 0) (Dbar 0) = matrixOuterProd (Fin d) xbar0 xbar0 := by
      rw [he0, hDbar0]
    change (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (-Γ.mulVec (xbar u))) +
        (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (-Γ.mulVec (e u)) (Dbar u)) =
      matrixOuterProd (Fin d) (e t) (Dbar t) - matrixOuterProd (Fin d) (e 0) (Dbar 0) at hibp
    rw [h1, h2, he0'] at hibp; rw [← hibp]; abel
  have hSb_int : (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (S.mulVec (b u))) =
      (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (xbar u)) -
        ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (Dbar u) := by
    rw [← intervalIntegral.integral_sub (continuous_outerProd hΓe hxbar |>.intervalIntegrable 0 t)
      (continuous_outerProd hΓe hDbar |>.intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      ext i j; simp [Matrix.sub_apply, matrixOuterProd_apply, fouDriftPart]
  have hmat_t : matrixOuterProd (Fin d) (e t) (xbar t) - matrixOuterProd (Fin d) (e t) (Dbar t) =
      matrixOuterProd (Fin d) (e t) (S.mulVec (b t)) := by
    ext i j; simp [matrixOuterProd_apply, Dbar, fouDriftPart, xbar]
  have hdiff_cr : fouRoughIntegralX (fun r ↦ fouProcess Γ S 0 (fun u _ ↦ b u) r ())
        (fouStepTwo Γ S 0 b 𝔹) 0 t -
      fouRoughIntegralX (fun r ↦ fouProcess Γ S xbar0 (fun u _ ↦ b u) r ())
        (fouStepTwo Γ S xbar0 b 𝔹) 0 t =
      (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (xbar u) (Γ.mulVec (e u))) -
        (matrixOuterProd (Fin d) (e t) (xbar t) - matrixOuterProd (Fin d) xbar0 xbar0 +
          ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (xbar u)) -
        ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (Γ.mulVec (e u)) := by
    rw [hcr0, hcrb]
    change -(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (x0 u) (x0 u)) * Γᵀ +
        fouRoughIntegralXDB Γ S 0 b 𝔹 t * Sᵀ -
      (-(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (xbar u) (xbar u)) * Γᵀ +
        fouRoughIntegralXDB Γ S xbar0 b 𝔹 t * Sᵀ) = _
    have hsplit : -(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (x0 u) (x0 u)) * Γᵀ +
        fouRoughIntegralXDB Γ S 0 b 𝔹 t * Sᵀ -
        (-(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (xbar u) (xbar u)) * Γᵀ +
          fouRoughIntegralXDB Γ S xbar0 b 𝔹 t * Sᵀ) =
        (-(∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (x0 u) (x0 u)) * Γᵀ +
          (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (xbar u) (xbar u)) * Γᵀ) +
        (fouRoughIntegralXDB Γ S 0 b 𝔹 t - fouRoughIntegralXDB Γ S xbar0 b 𝔹 t) * Sᵀ := by
      rw [sub_mul]; simp only [Matrix.neg_mul]; abel
    rw [hsplit, hquad, hXDB_diff, hSb_int, ← hmat_t]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    have hhib_ij := congrFun (congrFun hhib i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply] at hhib_ij
    linarith
  dsimp only [xbar, fouPath] at hdiff_cr
  exact (eq_add_of_sub_eq' hdiff_cr).trans (by abel)

/-! ### 3. Gubinelli `RoughPath.roughIntegral` Consistency -/

/-- Controlled path `(x ⊗ ·, matrixOuterProdCLM d)` driven by a step-two Hölder rough path `X`. -/
noncomputable def matrixSelfControlledPath {d : ℕ} {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (matrixOuterProdCLM d) α (Set.Icc a b))
    (x : ℝ → (Fin d → ℝ)) (hx_inc : ∀ p q : Set.Icc a b, X.1.1 (p, q) = x q - x p) :
    ControlledPath α a b hab X.1.1 ((Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ) :=
  ControlledPath.ofIsControlledPath
    (fun s ↦ matrixOuterProdCLM d (x s)) (fun _ ↦ matrixOuterProdCLM d)
    ⟨⟨0, fun s t ↦ by
        refine (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_).trans (by simp)
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        have hz : ((matrixOuterProdCLM d - matrixOuterProdCLM d) v w) = 0 := by
          ext i j; simp
        erw [hz]; rw [norm_zero]; positivity⟩,
      ⟨0, fun s t ↦ by
        refine (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_).trans (by simp)
        have hz : (controlledRemainder (X.1.1 : Set.Icc a b × Set.Icc a b → Fin d → ℝ)
            (fun s ↦ matrixOuterProdCLM d (x s)) (fun _ ↦ matrixOuterProdCLM d) (s, t) v) = 0 := by
          erw [controlledRemainder_apply]
          ext i j
          change (matrixOuterProdCLM d (x t) v - matrixOuterProdCLM d (x s) v -
            matrixOuterProdCLM d (X.1.1 (s, t)) v) i j = 0
          rw [hx_inc s t]
          simp only [Matrix.sub_apply, matrixOuterProdCLM_apply, Pi.sub_apply]; ring
        erw [hz]; rw [norm_zero]; positivity⟩⟩

/-- **Gubinelli rough integral consistency (matrix-valued)**: `fouRoughIntegralX x 𝕏 s t` equals
`RoughPath.roughIntegral` of `matrixSelfControlledPath hab X x hx_inc` against `X`. -/
theorem fouRoughIntegralX_eq_roughIntegral {d : ℕ} {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (matrixOuterProdCLM d) α (Set.Icc a b))
    {x : ℝ → (Fin d → ℝ)} {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hx_inc : ∀ p q : Set.Icc a b, X.1.1 (p, q) = x q - x p)
    (h𝕏_eq : ∀ p q : Set.Icc a b, X.1.2 (p, q) = 𝕏 (p, q)) (s t : Set.Icc a b) :
    roughIntegral hab X (matrixContractionCLM d (Matrix (Fin d) (Fin d) ℝ))
        (matrixSelfControlledPath hab X x hx_inc) (s, t) = fouRoughIntegralX x 𝕏 s t := by
  let Λ := matrixContractionCLM d (Matrix (Fin d) (Fin d) ℝ)
  let Y := matrixSelfControlledPath hab X x hx_inc
  have hΛ : ∀ (Φ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
      (u v : Fin d → ℝ), Λ Φ (matrixOuterProdCLM d u v) = Φ u v :=
    fun Φ u v ↦ matrixContractionCLM_matrixOuterProdCLM d Φ u v
  have hcontr (A : Matrix (Fin d) (Fin d) ℝ) : Λ (matrixOuterProdCLM d) A = A := by
    ext i j
    change (∑ a : Fin d, ∑ b : Fin d,
      A a b • matrixOuterProdCLM d (Pi.single a 1) (Pi.single b 1)) i j = A i j
    simp [Matrix.sum_apply, Matrix.smul_apply, Pi.single_apply]
  have hdyad (p q : Set.Icc a b) (hpq : (p : ℝ) ≤ (q : ℝ)) (n : ℕ) :
      dyadicGermSum n (@roughGerm _ _ _ _ _ _ _ _ _ a b (matrixOuterProdCLM d) α hab X Λ Y)
          ((p : ℝ), (q : ℝ)) = fouRoughIntegralX x 𝕏 p q := by
    have hsub : Set.Icc (p : ℝ) (q : ℝ) ⊆ Set.Icc a b := (convex_Icc a b).ordConnected.out p.2 q.2
    induction n with
    | zero =>
      rw [dyadicGermSum_zero,
        @roughGerm_coe _ _ _ _ _ _ _ _ _ a b (matrixOuterProdCLM d) α hab X Λ Y,
        hx_inc p q, h𝕏_eq p q, fouRoughIntegralX_apply]
      change matrixOuterProdCLM d (x p) (x q - x p) + Λ (matrixOuterProdCLM d) (𝕏 (p, q)) = _
      rw [hcontr (𝕏 (p, q))]; rfl
    | succ n ih =>
      have hdiff := dyadicGermSum_sub_succ_eq_sum_germCoboundary n
        (@roughGerm _ _ _ _ _ _ _ _ _ a b (matrixOuterProdCLM d) α hab X Λ Y) p q
      have hsum0 : ∑ k : Fin (2 ^ n), germCoboundary
          (@roughGerm _ _ _ _ _ _ _ _ _ a b (matrixOuterProdCLM d) α hab X Λ Y)
          (dyadicInterpNode n p q k.castSucc,
            (dyadicInterpNode n p q k.castSucc + dyadicInterpNode n p q k.succ) / 2,
            dyadicInterpNode n p q k.succ) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hu := hsub (dyadicInterpNode_mem_Icc n hpq k.castSucc)
        have hw := hsub (dyadicInterpNode_mem_Icc n hpq k.succ)
        have hv : (dyadicInterpNode n p q k.castSucc + dyadicInterpNode n p q k.succ) / 2 ∈
            Set.Icc a b := ⟨by linarith [hu.1, hw.1], by linarith [hu.2, hw.2]⟩
        let u' : Set.Icc a b := ⟨_, hu⟩; let v' : Set.Icc a b := ⟨_, hv⟩
        let w' : Set.Icc a b := ⟨_, hw⟩
        change germCoboundary _ ((u' : ℝ), (v' : ℝ), (w' : ℝ)) = 0
        rw [@germCoboundary_roughGerm_coe _ _ _ _ _ _ _ _ _ a b
          (matrixOuterProdCLM d) α hab X Λ hΛ Y u' v' w']
        have hrem : Y.remainder (u', v') (X.1.1 (v', w')) = 0 := by
          ext i j
          change ((matrixOuterProdCLM d (x v') - matrixOuterProdCLM d (x u') -
            matrixOuterProdCLM d (X.1.1 (u', v'))) (X.1.1 (v', w'))) i j = 0
          rw [hx_inc u' v']
          simp only [FunLike.coe_sub, Pi.sub_apply, Matrix.sub_apply,
            matrixOuterProdCLM_apply]; ring
        have hder : Λ (Y.deriv v' - Y.deriv u') (X.1.2 (v', w')) = 0 := by
          ext i j
          change (∑ a : Fin d, ∑ b : Fin d,
            (X.1.2 (v', w')) a b • ((matrixOuterProdCLM d : (Fin d → ℝ) →L[ℝ]
              (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ) - matrixOuterProdCLM d)
              (Pi.single a 1) (Pi.single b 1)) i j = 0
          simp
        erw [hrem, hder]
        rw [neg_zero, sub_zero]
      rw [hsum0, sub_eq_zero] at hdiff; rw [← hdiff, ih]
  rw [@roughIntegral_apply _ _ _ _ _ _ _ _ _ a b (matrixOuterProdCLM d) α hab X Λ Y]
  rcases le_or_gt (s : ℝ) (t : ℝ) with hst | hts
  · refine sewingMap_of_tendsto_of_le hst ?_
    simp_rw [hdyad s t hst]; exact tendsto_const_nhds
  · rw [sewingMap_swap_of_lt _ hts, sewingMap_of_tendsto_of_le hts.le (by
      simp_rw [hdyad t s hts.le]; exact tendsto_const_nhds)]
    have hswap := X.2.swap_eq_chenInv s t
    have h1 : x s - x t = -(x t - x s) := by
      simpa only [hx_inc t s, hx_inc s t, fst_chenInv] using congrArg Prod.fst hswap
    have h2 : 𝕏 (t, s) = -𝕏 (s, t) + matrixOuterProd (Fin d) (x t - x s) (x t - x s) := by
      have h2' := congrArg Prod.snd hswap
      simp only [h𝕏_eq t s, h𝕏_eq s t, hx_inc s t, snd_chenInv] at h2'
      exact h2'
    rw [fouRoughIntegralX_apply, fouRoughIntegralX_apply, h1, h2]
    ext i j; simp [matrixOuterProd_apply]; ring

/-- Entrywise Gubinelli rough integral consistency for `fouRoughIntegralX x 𝕏 s t i j`. -/
theorem fouRoughIntegralX_entry_eq_roughIntegral {d : ℕ} {a b : ℝ} (hab : a ≤ b) {α : ℝ≥0}
    (X : HolderRoughPath (matrixOuterProdCLM d) α (Set.Icc a b))
    {x : ℝ → (Fin d → ℝ)} {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hx_inc : ∀ p q : Set.Icc a b, X.1.1 (p, q) = x q - x p)
    (h𝕏_eq : ∀ p q : Set.Icc a b, X.1.2 (p, q) = 𝕏 (p, q)) (s t : Set.Icc a b) (i j : Fin d) :
    fouRoughIntegralX x 𝕏 s t i j =
      roughIntegral hab X (matrixContractionCLM d (Matrix (Fin d) (Fin d) ℝ))
        (matrixSelfControlledPath hab X x hx_inc) (s, t) i j :=
  congrFun (congrFun (fouRoughIntegralX_eq_roughIntegral hab X hx_inc h𝕏_eq s t).symm i) j

end FrobeniusTopology

end Papers.arxiv_1803_11039
