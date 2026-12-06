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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_1812_07186.LMIStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6 Coupled PDE-ODE Examples (`arXiv:1812.07186`)

Formalizes the two numerical implementation examples in Section 6 (`ifacconf.tex:1099-1151`):

1. **Thermo-mechanical coupled system** (§6.1, `ifacconf.tex:1102-1115`):
   `\dot{X}(t) = -3 X(t) + w(0, t)`, `w_t = w_{ss}` on `[0, 1]` with `w_s(0, t) = 0`,
   `w(1, t) = 0`. Constructs an exact rational LMI certificate `(K, T_K, T_D)` in `\Phi_{0, 1}`
   for `ε = 1/2` and proves exponential stability via Theorem 10 (`exponential_stability_of_lmi`).
2. **ODE coupled with diffusion-reaction PDE** (§6.2, `ifacconf.tex:1117-1150`):
   Constructs the 4-state molecular-transport ODE `(A, B, C)` of Eq. (49), proves
   exponential stability of the uncoupled ODE semigroup via strict diagonal dominance of
   `-(A + Aᵀ)` (`PaperLib.LinearAlgebra.Matrix.DiagDominant`) and Theorem 1, verifies
   invertibility of `B_c B_d` for both Dirichlet (`z(0) = z(1) = 0`) and mixed
   (`z(0) = z_s(1) = 0`) boundary conditions, and defines `reactionDiffusionCoupledSystem`.

## Main declarations

- `thermoMechanicalBC`, `thermoMechanicalBC_isUnit_BcBd`, `thermoMechanicalSystem`,
  `thermoMechanical_coupledOpApply`: Section 6.1 thermo-mechanical coupled PDE-ODE model.
- `thermoLyapunovK`, `thermo_pos_cone`, `thermo_deriv_cone`, `thermoMechanical_exponential_stable`:
  verified exact LMI certificates in `\Phi_{0, 1}` (`ε = 1/2`) and Theorem 10 stability proof.
- `odeAhmadiA`, `odeAhmadiB`, `odeAhmadiC`, `odeAhmadi_exponentially_stable`: Section 6.2 ODE
  model of Eq. (49) and Lyapunov exponential stability certificate via Theorem 1.
- `reactionDiffusionDirichletBC`, `reactionDiffusionMixedBC`, `reactionDiffusionCoupledSystem`,
  `reactionDiffusion_coupledOpApply`: Section 6.2 coupled diffusion-reaction PDE-ODE system.

## Source correspondence

- Section 6.1 (`ifacconf.tex:1102-1115`, Eqs. (44)–(47)): boundary-controlled thermo-mechanical
  system.
- Section 6.2 (`ifacconf.tex:1117-1150`, Eqs. (48)–(49)): chemical diffusion-reaction PDE coupled
  with 4-state molecular transport ODE.
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped InnerProductSpace Matrix

public section

private lemma integral_const_mul_id (c u v : ℝ) :
    (∫ x in u..v, c * x) = c * ((v ^ 2 - u ^ 2) / 2) := by
  rw [intervalIntegral.integral_const_mul, integral_id]

private lemma integral_mul_const_id (c u v : ℝ) :
    (∫ x in u..v, x * c) = c * ((v ^ 2 - u ^ 2) / 2) := by
  rw [intervalIntegral.integral_mul_const, integral_id, mul_comm]

private lemma integral_const_mul_sq (c u v : ℝ) :
    (∫ x in u..v, c * x ^ 2) = c * ((v ^ 3 - u ^ 3) / 3) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private lemma integral_mul_const_sq (c u v : ℝ) :
    (∫ x in u..v, x ^ 2 * c) = c * ((v ^ 3 - u ^ 3) / 3) := by
  rw [intervalIntegral.integral_mul_const, integral_pow, mul_comm]
  norm_num

private lemma toEuclideanLin_zero_ex {p q : ℕ} (v : StateVec q) :
    (0 : Matrix (Fin p) (Fin q) ℝ).toEuclideanLin v = 0 := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_one_ex {p : ℕ} (v : StateVec p) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin]

/-! ### Section 6.1: Boundary-Controlled Thermo-Mechanical Coupled System -/

/-- Boundary condition matrix `B_c = [[0, 0, 1, 0], [0, 1, 0, 0]]` encoding
`w_s(0, t) = 0` and `w(1, t) = 0` for the thermo-mechanical system of Section 6.1. -/
def thermoMechanicalBC : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 1, 0, 0]]

private lemma thermoMechanicalBC_mul_Bd :
    thermoMechanicalBC * boundaryBd 0 1 1 = Matrix.of ![![0, 1], ![1, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [thermoMechanicalBC, boundaryBd_apply, Matrix.mul_apply, Fin.sum_univ_four]

/-- Invertibility of `thermoMechanicalBC * boundaryBd 0 1 1` (determinant `-1`). -/
theorem thermoMechanicalBC_isUnit_BcBd : IsUnit (thermoMechanicalBC * boundaryBd 0 1 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, thermoMechanicalBC_mul_Bd, Matrix.det_fin_two]
  norm_num

private lemma thermoMechanicalBC_inv_Bd :
    Ring.inverse (thermoMechanicalBC * boundaryBd 0 1 1) = Matrix.of ![![-1, 1], ![1, 0]] := by
  let invM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, 0]]
  have hmul : invM * (thermoMechanicalBC * boundaryBd 0 1 1) = 1 := by
    rw [thermoMechanicalBC_mul_Bd]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invM, Matrix.mul_apply, Fin.sum_univ_two]
  have h := congrArg (fun M ↦ M * Ring.inverse (thermoMechanicalBC * boundaryBd 0 1 1)) hmul
  simpa [Matrix.mul_assoc, Ring.mul_inverse_cancel _ thermoMechanicalBC_isUnit_BcBd] using h.symm

/-- Boundary-controlled thermo-mechanical coupled PDE-ODE system of Section 6.1
(`ifacconf.tex:1103-1114`): `\dot{X} = -3 X + w(0)`, `w_t = w_{ss}`, `w_s(0) = w(1) = 0`. -/
def thermoMechanicalSystem : PdeOdeSystem 0 1 1 1 1 1 1 1 where
  A := Matrix.of ![![-3]]
  B := 1
  C := 0
  A0 := fun _ ↦ 0
  A1 := fun _ ↦ 0
  A2 := fun _ ↦ 1
  B1 := fun _ ↦ 0
  C1 := Matrix.of ![![1, 0, 0, 0]]
  Ca := fun _ ↦ 0
  Cb := fun _ ↦ 0
  Bc := thermoMechanicalBC
  L1 := 0
  L2 := 1
  L3 := 1
  L4 := 0
  continuousOn_A0 := continuousOn_const
  continuousOn_A1 := continuousOn_const
  continuousOn_A2 := continuousOn_const
  continuousOn_B1 := continuousOn_const
  continuousOn_Ca := continuousOn_const
  continuousOn_Cb := continuousOn_const

/-- Action of `thermoMechanicalSystem.coupledOpApply` matching Eqs. (44)–(47):
`\dot{x} = -3 x + w(0)` and `\dot{w} = w_{ss}` a.e. on `[0, 1]`. -/
theorem thermoMechanical_coupledOpApply (x : StateVec 1) (w : W22Function 0 1 1) :
    (WithLp.ofLp (thermoMechanicalSystem.coupledOpApply x w)).1 = (-3 : ℝ) • x + w.z 0 ∧
      (WithLp.ofLp (thermoMechanicalSystem.coupledOpApply x w)).2 = w.zss := by
  have hpde : thermoMechanicalSystem.pdeOutput w = w.z 0 := by
    rw [PdeOdeSystem.pdeOutput_def]
    have hCa : thermoMechanicalSystem.Ca = fun _ ↦ 0 := rfl
    have hCb : thermoMechanicalSystem.Cb = fun _ ↦ 0 := rfl
    have hC1 : thermoMechanicalSystem.C1 = Matrix.of ![![1, 0, 0, 0]] := rfl
    simp only [hCa, hCb, toEuclideanLin_zero_ex, add_zero, intervalIntegral.integral_zero, hC1]
    ext i
    fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four,
      W22Function.boundaryTrace_apply]
  refine ⟨?_, ?_⟩
  · rw [PdeOdeSystem.coupledOpApply_fst, hpde]
    have hA : thermoMechanicalSystem.A = Matrix.of ![![-3]] := rfl
    have hB : thermoMechanicalSystem.B = 1 := rfl
    have hL1 : thermoMechanicalSystem.L1 = 0 := rfl
    have hL2 : thermoMechanicalSystem.L2 = 1 := rfl
    have hC : thermoMechanicalSystem.C = 0 := rfl
    rw [hA, hB, hL1, hL2, hC, Matrix.mul_zero, add_zero, Matrix.one_mul, toEuclideanLin_one_ex]
    ext i
    fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  · rw [Lp.ext_iff]
    filter_upwards [thermoMechanicalSystem.coupledOpApply_snd_ae x w] with s hs
    have hB1 : thermoMechanicalSystem.B1 = fun _ ↦ 0 := rfl
    have hA0 : thermoMechanicalSystem.A0 = fun _ ↦ 0 := rfl
    have hA1 : thermoMechanicalSystem.A1 = fun _ ↦ 0 := rfl
    have hA2 : thermoMechanicalSystem.A2 = fun _ ↦ 1 := rfl
    rw [hs, hB1, hA0, hA1, hA2]
    simp

private lemma thermo_fundamentalBf (η : ℝ) :
    fundamentalBf (a := 0) (b := 1) (nₚ := 1) thermoMechanicalBC η =
      Matrix.of ![![1 - η], ![0]] := by
  rw [fundamentalBf_def, thermoMechanicalBC_inv_Bd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [thermoMechanicalBC, boundaryKernelCol_apply, Matrix.mul_apply, Fin.sum_univ_four]

private lemma thermo_fundamentalG1 (s η : ℝ) :
    fundamentalG1 (a := 0) (b := 1) thermoMechanicalBC s η = Matrix.of ![![s - 1]] := by
  rw [fundamentalG1_def, fundamentalBa_def, thermo_fundamentalBf]
  ext i j
  fin_cases i; fin_cases j
  simp [boundaryRowSelA_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma thermo_fundamentalG2 (s η : ℝ) :
    fundamentalG2 (a := 0) (b := 1) thermoMechanicalBC s η = Matrix.of ![![η - 1]] := by
  rw [fundamentalG2_def, fundamentalBa_def, thermo_fundamentalBf]
  ext i j
  fin_cases i; fin_cases j
  simp [boundaryRowSelA_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma thermo_boundaryOutputKernel (s : ℝ) :
    thermoMechanicalSystem.boundaryOutputKernel s = Matrix.of ![![s - 1]] := by
  have hBc : thermoMechanicalSystem.Bc = thermoMechanicalBC := rfl
  have hC1 : thermoMechanicalSystem.C1 = Matrix.of ![![1, 0, 0, 0]] := rfl
  rw [PdeOdeSystem.boundaryOutputKernel_def, hBc, thermo_fundamentalBf, hC1]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.vecMul, dotProduct, boundaryBd_apply, boundaryKernelCol_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_four]

private noncomputable def thermoGexp : PIParams 0 1 1 1 where
  P := 1
  Q1 := fun _ ↦ 0
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 0
  R1 := fun s _ ↦ Matrix.of fun _ _ ↦ s - 1
  R2 := fun _ η ↦ Matrix.of fun _ _ ↦ η - 1
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
  continuousOn_R2 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop

private lemma thermo_fundamentalState_eq :
    piOp zero_le_one (fundamentalStatePIParams 0 1 1 1 thermoMechanicalBC) =
      piOp zero_le_one thermoGexp := by
  refine piOp_eq_of_eqOn zero_le_one (by simp [thermoGexp])
    (fun _ _ ↦ by simp [thermoGexp]) (fun _ _ ↦ by simp [thermoGexp])
    (fun _ _ ↦ by simp [thermoGexp]) (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · ext i j; fin_cases i; fin_cases j
    simpa [thermoGexp] using congrFun (congrFun (thermo_fundamentalG1 s η) 0) 0
  · ext i j; fin_cases i; fin_cases j
    simpa [thermoGexp] using congrFun (congrFun (thermo_fundamentalG2 s η) 0) 0

private noncomputable def thermoUexp : PIParams 0 1 1 1 where
  P := Matrix.of ![![-3]]
  Q1 := fun s ↦ Matrix.of fun _ _ ↦ s - 1
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 1
  R1 := fun _ _ ↦ 0
  R2 := fun _ _ ↦ 0
  continuousOn_Q1 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 := continuousOn_const
  continuousOn_R2 := continuousOn_const

private lemma thermo_coupledPIParams_eq :
    piOp zero_le_one thermoMechanicalSystem.coupledPIParams = piOp zero_le_one thermoUexp := by
  have hCa : thermoMechanicalSystem.Ca = fun _ ↦ 0 := rfl
  have hCb : thermoMechanicalSystem.Cb = fun _ ↦ 0 := rfl
  have hA0 : thermoMechanicalSystem.A0 = fun _ ↦ 0 := rfl
  have hA1 : thermoMechanicalSystem.A1 = fun _ ↦ 0 := rfl
  have hA2 : thermoMechanicalSystem.A2 = fun _ ↦ 1 := rfl
  have hB1 : thermoMechanicalSystem.B1 = fun _ ↦ 0 := rfl
  have hA : thermoMechanicalSystem.A = Matrix.of ![![-3]] := rfl
  have hB : thermoMechanicalSystem.B = 1 := rfl
  have hC : thermoMechanicalSystem.C = 0 := rfl
  have hL2 : thermoMechanicalSystem.L2 = 1 := rfl
  refine piOp_eq_of_eqOn zero_le_one ?_ (fun s _ ↦ ?_) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · simp [hA, hC, thermoUexp]
  · simp only [PdeOdeSystem.coupledPIParams_Q1, hCa, hCb, hB, hL2, Matrix.mul_zero,
      zero_mul, matrixIntervalIntegral_zero, add_zero, Matrix.one_mul,
      thermo_boundaryOutputKernel, thermoUexp]
    ext i j; fin_cases i; fin_cases j; simp
  · simp [hB1, hC, thermoUexp]
  · simp [hA2, thermoUexp]
  · simp [hA0, hA1, hB1, thermoUexp]
  · simp [hA0, hA1, hB1, thermoUexp]

/-- Quadratic Lyapunov PI parameters `K = (1, 0, 0, 1, 1 - s, 1 - η)` corresponding to
`V(x, w) = x² + ‖w‖² + ∫₀¹ (∫₀^θ w(s) ds)² dθ` certifying Section 6.1 exponential stability. -/
noncomputable def thermoLyapunovK : PIParams 0 1 1 1 where
  P := 1
  Q1 := fun _ ↦ 0
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 1
  R1 := fun s _ ↦ Matrix.of fun _ _ ↦ 1 - s
  R2 := fun _ η ↦ Matrix.of fun _ _ ↦ 1 - η
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
  continuousOn_R2 :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop

private def thermoZ1 (_s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

private def thermoZ2 (s η : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.val = 0 then 1 else if i.val = 1 then s - 1 else η - 1

private lemma continuousOn_thermoZ2 :
    ContinuousOn (Function.uncurry thermoZ2) (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun _ ↦ ?_
  fin_cases i
  · simp only [Function.uncurry, thermoZ2, Matrix.of_apply, ↓reduceIte]
    exact continuousOn_const
  · simp only [Function.uncurry, thermoZ2, Matrix.of_apply, one_ne_zero, ↓reduceIte]
    fun_prop
  · simp only [Function.uncurry, thermoZ2, Matrix.of_apply, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, ↓reduceIte]
    fun_prop

private lemma thermo_isPolynomialBasis (T : Matrix (GramIdx 1 1 3) (GramIdx 1 1 3) ℝ) :
    IsPolynomialBasis 0 1
      ({ T := T
         Z1 := thermoZ1
         Z2 := thermoZ2
         continuousOn_Z1 := continuousOn_const
         continuousOn_Z2 := continuousOn_thermoZ2 } : PositivityGramData 0 1 1 1 1 3) := by
  refine (isPolynomialBasis_iff 0 1 _).mpr ⟨⟨Matrix.of fun _ _ ↦ (1 : Polynomial ℝ),
    fun i j ↦ by simp, ?_⟩,
    ⟨Matrix.of fun i _ ↦
      if i.val = 0 then (1 : MvPolynomial (Fin 2) ℝ)
      else if i.val = 1 then MvPolynomial.X 0 - 1
      else MvPolynomial.X 1 - 1, fun i j ↦ ?_, ?_⟩⟩
  · funext s
    ext i j
    fin_cases i; fin_cases j
    simp [thermoZ1]
  · fin_cases i <;> fin_cases j
    · simp
    · simp only [Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      have h1 : (MvPolynomial.X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤
          max (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree
            (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree := by
        rw [sub_eq_add_neg, ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C]
        exact MvPolynomial.totalDegree_add _ _
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at h1
      omega
    · simp only [Matrix.of_apply, Fin.isValue, OfNat.ofNat_ne_zero, ↓reduceIte,
        Nat.reduceEqDiff]
      have h1 : (MvPolynomial.X (1 : Fin 2) - 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤
          max (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree
            (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree := by
        rw [sub_eq_add_neg, ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C]
        exact MvPolynomial.totalDegree_add _ _
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at h1
      omega
  · funext s η
    ext i j
    fin_cases i <;> fin_cases j <;> simp [thermoZ2]

private noncomputable def thermoGramPosT : Matrix (GramIdx 1 1 3) (GramIdx 1 1 3) ℝ :=
  Matrix.of fun i j ↦
    if i = gramBlk1 0 ∧ j = gramBlk1 0 then 1 / 2
    else if i = gramBlk2 0 ∧ j = gramBlk2 0 then 1 / 2
    else if i = gramBlk3 0 ∧ j = gramBlk3 0 then 1
    else 0

private noncomputable def thermoGramPosData : PositivityGramData 0 1 1 1 1 3 where
  T := thermoGramPosT
  Z1 := thermoZ1
  Z2 := thermoZ2
  continuousOn_Z1 := continuousOn_const
  continuousOn_Z2 := continuousOn_thermoZ2

private lemma thermoGramPosData_T : thermoGramPosData.T = thermoGramPosT := rfl
private lemma thermoGramPosData_Z1 : thermoGramPosData.Z1 = thermoZ1 := rfl
private lemma thermoGramPosData_Z2 : thermoGramPosData.Z2 = thermoZ2 := rfl

private lemma thermoGramPosT_posSemidef : thermoGramPosT.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, thermoGramPosT, Matrix.of_apply]
    aesop
  · have hquad : star x ⬝ᵥ thermoGramPosT *ᵥ x =
        (1 / 2 : ℝ) * x (gramBlk1 0) ^ 2 + (1 / 2 : ℝ) * x (gramBlk2 0) ^ 2 +
          x (gramBlk3 0) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_three, thermoGramPosT, Matrix.of_apply,
        gramBlk1_def, gramBlk2_def, gramBlk3_def]
      norm_num
      ring
    rw [hquad]
    positivity

/-- Lower coercivity LMI certificate `thermoLyapunovK - (1/2) I ∈ \Phi_{0, 1}`. -/
theorem thermo_pos_cone :
    InPositiveCone (a := (0 : ℝ)) (b := 1) zero_le_one 0 1
      (thermoLyapunovK - (1 / 2 : ℝ) • identityPIParams 0 1 1 1) := by
  refine (inPositiveCone_def zero_le_one 0 1 _).mpr
    ⟨1, 3, thermoGramPosData, thermoGramPosT_posSemidef, thermo_isPolynomialBasis _, ?_⟩
  refine piOp_eq_of_eqOn zero_le_one ?_ (fun s _ ↦ ?_) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · ext i j; fin_cases i; fin_cases j
    simp [thermoLyapunovK, thermoGramPosData_T, thermoGramPosT]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [thermoLyapunovK, thermoGramPosData_T, thermoGramPosData_Z1, thermoGramPosData_Z2,
      thermoGramPosT, matrixIntervalIntegral_apply, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp [thermoLyapunovK, thermoGramPosData_T, thermoGramPosData_Z1, thermoGramPosData_Z2,
      thermoGramPosT, matrixIntervalIntegral_apply, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp [thermoLyapunovK, thermoGramPosData_T, thermoGramPosData_Z1, thermoGramPosT, thermoZ1]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [thermoLyapunovK, thermoGramPosData_T, thermoGramPosData_Z1, thermoGramPosData_Z2,
      thermoGramPosT, thermoZ2, matrixIntervalIntegral_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Function.swap]
  · ext i j; fin_cases i; fin_cases j
    simp [thermoLyapunovK, thermoGramPosData_T, thermoGramPosData_Z1, thermoGramPosData_Z2,
      thermoGramPosT, thermoZ2, matrixIntervalIntegral_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Function.swap]

private noncomputable def thermoGramDerivT : Matrix (GramIdx 1 1 3) (GramIdx 1 1 3) ℝ :=
  Matrix.of fun i j ↦
    if i = gramBlk1 0 ∧ j = gramBlk1 0 then 11 / 2
    else if (i = gramBlk1 0 ∧ j = gramBlk3 0) ∨ (i = gramBlk3 0 ∧ j = gramBlk1 0) then 1
    else if i = gramBlk3 0 ∧ j = gramBlk3 0 then 2
    else if i = gramBlk3 1 ∧ j = gramBlk3 1 then 3 / 2
    else if (i = gramBlk3 1 ∧ j = gramBlk4 2) ∨ (i = gramBlk4 2 ∧ j = gramBlk3 1) then 3 / 2
    else if i = gramBlk4 2 ∧ j = gramBlk4 2 then 3 / 2
    else 0

private noncomputable def thermoGramDerivData : PositivityGramData 0 1 1 1 1 3 where
  T := thermoGramDerivT
  Z1 := thermoZ1
  Z2 := thermoZ2
  continuousOn_Z1 := continuousOn_const
  continuousOn_Z2 := continuousOn_thermoZ2

private lemma thermoGramDerivData_T : thermoGramDerivData.T = thermoGramDerivT := rfl
private lemma thermoGramDerivData_Z1 : thermoGramDerivData.Z1 = thermoZ1 := rfl
private lemma thermoGramDerivData_Z2 : thermoGramDerivData.Z2 = thermoZ2 := rfl

private lemma thermoGramDerivT_posSemidef : thermoGramDerivT.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, thermoGramDerivT, Matrix.of_apply]
    aesop
  · have hquad : star x ⬝ᵥ thermoGramDerivT *ᵥ x =
        5 * x (gramBlk1 0) ^ 2 +
          (1 / 2 : ℝ) * (x (gramBlk1 0) + 2 * x (gramBlk3 0)) ^ 2 +
          (3 / 2 : ℝ) * (x (gramBlk3 1) + x (gramBlk4 2)) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_three, thermoGramDerivT, Matrix.of_apply,
        gramBlk1_def, gramBlk3_def, gramBlk4_def]
      norm_num
      ring
    rw [hquad]
    positivity

private lemma thermo_lmi_LHS_eval (s η : ℝ) :
    let asymExp := piCompose 0 1
      (piCompose 0 1 (piAdjoint thermoGexp) thermoLyapunovK) thermoUexp
    let gramExp := piCompose 0 1 (piAdjoint thermoGexp) thermoGexp
    let lhs := -(asymExp + piAdjoint asymExp) - (1 / 2 : ℝ) • gramExp
    lhs.P = Matrix.of ![![11 / 2]] ∧
      lhs.Q1 s = Matrix.of ![![1 - s]] ∧
      lhs.Q2 s = Matrix.of ![![1 - s]] ∧
      lhs.S s = 0 ∧
      lhs.R1 s η = Matrix.of
        ![![3 * η ^ 2 * s / 4 - 3 * η ^ 2 / 4 + s ^ 3 / 4 - 3 * s ^ 2 / 4 - 2 * s + 5 / 2]] ∧
      lhs.R2 s η = Matrix.of
        ![![η ^ 3 / 4 - 3 * η ^ 2 / 4 + 3 * η * s ^ 2 / 4 - 2 * η - 3 * s ^ 2 / 4 + 5 / 2]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [thermoGexp, thermoLyapunovK, thermoUexp, Matrix.vecHead, Function.swap]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [thermoGexp, thermoLyapunovK, thermoUexp]
  · ext i j; fin_cases i; fin_cases j
    simp [thermoGexp, thermoLyapunovK, thermoUexp]
  · ext i j; fin_cases i; fin_cases j
    simp [thermoGexp, thermoLyapunovK, thermoUexp]
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_R1, PIParams.neg_R1, PIParams.add_R1, PIParams.smul_R1,
      piCompose_R1, piCompose_R2, piCompose_Q2, piCompose_S, piAdjoint_R1, piAdjoint_R2,
      piAdjoint_Q2, piAdjoint_S, thermoGexp, thermoLyapunovK, thermoUexp, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.zero_apply, zero_mul, mul_zero, mul_one, add_zero, zero_add,
      matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg, pow_two,
        intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [← pow_two, integral_const_mul_id, integral_id, integral_pow]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_R2, PIParams.neg_R2, PIParams.add_R2, PIParams.smul_R2,
      piCompose_R1, piCompose_R2, piCompose_Q2, piCompose_S, piAdjoint_R1, piAdjoint_R2,
      piAdjoint_Q2, piAdjoint_S, thermoGexp, thermoLyapunovK, thermoUexp, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.zero_apply, zero_mul, mul_zero, mul_one, add_zero, zero_add,
      matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg, pow_two,
        intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [← pow_two, integral_const_mul_id, integral_id, integral_pow]
    ring

private lemma thermoDeriv_blk23 : thermoGramDerivData.block gramBlk2 gramBlk3 = 0 := by
  ext i j; fin_cases i; fin_cases j <;> simp [thermoGramDerivData_T, thermoGramDerivT]

private lemma thermoDeriv_blk42 : thermoGramDerivData.block gramBlk4 gramBlk2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [thermoGramDerivData_T, thermoGramDerivT]

private lemma thermoDeriv_blk32 : thermoGramDerivData.block gramBlk3 gramBlk2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [thermoGramDerivData_T, thermoGramDerivT]

private lemma thermoDeriv_blk24 : thermoGramDerivData.block gramBlk2 gramBlk4 = 0 := by
  ext i j; fin_cases i; fin_cases j <;> simp [thermoGramDerivData_T, thermoGramDerivT]

private lemma thermoDeriv_quad33 (θ s η : ℝ) :
    ((thermoZ2 θ s).transpose * thermoGramDerivData.block gramBlk3 gramBlk3 * thermoZ2 θ η) 0 0 =
      2 + (3 / 2 : ℝ) * (θ - 1) ^ 2 := by
  conv_lhs =>
    simp [thermoGramDerivData_T, thermoGramDerivT, thermoZ2, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma thermoDeriv_quad43 (θ s η : ℝ) :
    ((thermoZ2 θ s).transpose * thermoGramDerivData.block gramBlk4 gramBlk3 * thermoZ2 θ η) 0 0 =
      (3 / 2 : ℝ) * (s - 1) * (θ - 1) := by
  conv_lhs =>
    simp [thermoGramDerivData_T, thermoGramDerivT, thermoZ2, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma thermoDeriv_quad34 (θ s η : ℝ) :
    ((thermoZ2 θ s).transpose * thermoGramDerivData.block gramBlk3 gramBlk4 * thermoZ2 θ η) 0 0 =
      (3 / 2 : ℝ) * (θ - 1) * (η - 1) := by
  conv_lhs =>
    simp [thermoGramDerivData_T, thermoGramDerivT, thermoZ2, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma thermoDeriv_quad44 (θ s η : ℝ) :
    ((thermoZ2 θ s).transpose * thermoGramDerivData.block gramBlk4 gramBlk4 * thermoZ2 θ η) 0 0 =
      (3 / 2 : ℝ) * (s - 1) * (η - 1) := by
  conv_lhs =>
    simp [thermoGramDerivData_T, thermoGramDerivT, thermoZ2, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma thermo_lmi_RHS_eval (s η : ℝ) :
    let rhs := piOfGramData 0 1 thermoGramDerivData
    rhs.P = Matrix.of ![![11 / 2]] ∧
      rhs.Q1 s = Matrix.of ![![1 - s]] ∧
      rhs.Q2 s = Matrix.of ![![1 - s]] ∧
      rhs.S s = 0 ∧
      rhs.R1 s η = Matrix.of
        ![![3 * η ^ 2 * s / 4 - 3 * η ^ 2 / 4 + s ^ 3 / 4 - 3 * s ^ 2 / 4 - 2 * s + 5 / 2]] ∧
      rhs.R2 s η = Matrix.of
        ![![η ^ 3 / 4 - 3 * η ^ 2 / 4 + 3 * η * s ^ 2 / 4 - 2 * η - 3 * s ^ 2 / 4 + 5 / 2]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [thermoGramDerivData_T, thermoGramDerivT]
  · ext i j; fin_cases i; fin_cases j
    simp [thermoGramDerivData_T, thermoGramDerivData_Z1, thermoGramDerivData_Z2,
      thermoGramDerivT, thermoZ2, matrixIntervalIntegral_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
  · ext i j; fin_cases i; fin_cases j
    simp [thermoGramDerivData_T, thermoGramDerivData_Z1, thermoGramDerivData_Z2,
      thermoGramDerivT, thermoZ2, matrixIntervalIntegral_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
  · ext i j; fin_cases i; fin_cases j
    simp [thermoGramDerivData_T, thermoGramDerivData_Z1, thermoGramDerivT, thermoZ1]
  · ext i j; fin_cases i; fin_cases j
    simp only [piOfGramData_R1, thermoGramDerivData_Z2, thermoDeriv_blk23, thermoDeriv_blk42,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_apply,
      matrixIntervalIntegral_apply, Fin.zero_eta, thermoDeriv_quad33, thermoDeriv_quad43,
      thermoDeriv_quad44, Matrix.of_apply, Matrix.cons_val_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, sub_eq_add_neg, pow_two, intervalIntegral.integral_add,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul]
    simp only [← pow_two, integral_const_mul_id, integral_id, integral_pow]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp only [piOfGramData_R2, thermoGramDerivData_Z2, thermoDeriv_blk32, thermoDeriv_blk24,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_apply,
      matrixIntervalIntegral_apply, Fin.zero_eta, thermoDeriv_quad33, thermoDeriv_quad34,
      thermoDeriv_quad44, Matrix.of_apply, Matrix.cons_val_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, sub_eq_add_neg, pow_two, intervalIntegral.integral_add,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul]
    simp only [← pow_two, integral_const_mul_id, integral_id, integral_pow]
    ring

/-- Derivative LMI certificate
`lmiDerivPIParams thermoMechanicalSystem thermoLyapunovK (1/2) ∈ \Phi_{0, 1}`. -/
theorem thermo_deriv_cone :
    InPositiveCone (a := (0 : ℝ)) (b := 1) zero_le_one 0 1
      (lmiDerivPIParams thermoMechanicalSystem thermoLyapunovK (1 / 2)) := by
  refine (inPositiveCone_def zero_le_one 0 1 _).mpr
    ⟨1, 3, thermoGramDerivData, thermoGramDerivT_posSemidef, thermo_isPolynomialBasis _, ?_⟩
  rw [piOp_lmiDerivPIParams_eq_of_eq zero_le_one thermoMechanicalSystem thermoLyapunovK (1 / 2)
    thermo_fundamentalState_eq thermo_coupledPIParams_eq]
  refine piOp_eq_of_eqOn zero_le_one ?_ (fun s _ ↦ ?_) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · exact (thermo_lmi_LHS_eval 0 0).1.trans (thermo_lmi_RHS_eval 0 0).1.symm
  · exact (thermo_lmi_LHS_eval s 0).2.1.trans (thermo_lmi_RHS_eval s 0).2.1.symm
  · exact (thermo_lmi_LHS_eval s 0).2.2.1.trans (thermo_lmi_RHS_eval s 0).2.2.1.symm
  · exact (thermo_lmi_LHS_eval s 0).2.2.2.1.trans (thermo_lmi_RHS_eval s 0).2.2.2.1.symm
  · exact (thermo_lmi_LHS_eval s η).2.2.2.2.1.trans (thermo_lmi_RHS_eval s η).2.2.2.2.1.symm
  · exact (thermo_lmi_LHS_eval s η).2.2.2.2.2.trans (thermo_lmi_RHS_eval s η).2.2.2.2.2.symm

/-- **Section 6.1 stability theorem (`ifacconf.tex:1115`)**:
Any strongly continuous semigroup `S` on `ℝ × L₂[0, 1]` generated by `thermoMechanicalSystem`
under `thermoMechanicalBC` is uniformly exponentially stable, certified by Theorem 10 with
`thermoLyapunovK` and `ε = 1 / 2` in `\Phi_{0, 1}`. -/
theorem thermoMechanical_exponential_stable
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (CoupledState 0 1 1 1))
    (hgen : ∀ u : S.domain, ∃ (x : StateVec 1) (w : W22Function 0 1 1),
      (u : CoupledState 0 1 1 1) = WithLp.toLp 2 (x, w.toL2) ∧
        thermoMechanicalBC.toEuclideanLin w.boundaryTrace = 0 ∧
        S.generator ⟨(u : CoupledState 0 1 1 1), by rw [S.generator_domain]; exact u.property⟩ =
          thermoMechanicalSystem.coupledOpApply x w) :
    S.IsUniformlyExponentiallyStable :=
  exponential_stability_of_lmi zero_le_one thermoMechanicalSystem thermoMechanicalBC_isUnit_BcBd S
    hgen (by norm_num : (0 : ℝ) < 1 / 2) 0 1 thermoLyapunovK thermo_pos_cone thermo_deriv_cone

/-! ### Section 6.2: Molecular Transport ODE Coupled with Diffusion-Reaction PDE -/

/-- State matrix `A ∈ ℝ^{4 × 4}` of the molecular-transport ODE model in Section 6.2
(Eq. `(ode_ahmadi)`, `ifacconf.tex:1132-1137`). -/
def odeAhmadiA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-1.2142, 1.9649, 0.2232, 0.5616],
      ![-1.8042, -0.7260, -0.3479, 5.4355],
      ![-0.2898, 0.7381, -1.7606, 0.8294],
      ![-0.9417, -5.3399, -1.0704, -0.7590]]

/-- Input matrix `B ∈ ℝ^{4 × 2}` of Eq. `(ode_ahmadi)` (`ifacconf.tex:1138-1143`). -/
def odeAhmadiB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![-1.5368, 0], ![0, 0.8871], ![1.0656, 0], ![1.1882, 0]]

/-- Output matrix `C ∈ ℝ^{2 × 4}` of Eq. `(ode_ahmadi)` (`ifacconf.tex:1144-1147`). -/
def odeAhmadiC : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![-2.5575, 0, 1.0368, 0], ![-1.8067, 0.4630, 1.3621, 0]]

/-- Coercive quadratic Lyapunov dissipation bound for `odeAhmadiA` proved via strict diagonal
dominance of `-(odeAhmadiA + odeAhmadiAᵀ)`
(`PaperLib.LinearAlgebra.Matrix.DiagDominant`). -/
theorem odeAhmadi_lyapunov_dissipative (x : StateVec 4) :
    (4 / 5 : ℝ) * ‖x‖ ^ 2 ≤
      -(⟪x, odeAhmadiA.toEuclideanLin.toContinuousLinearMap x⟫_ℝ +
        ⟪odeAhmadiA.toEuclideanLin.toContinuousLinearMap x, x⟫_ℝ) := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := -(odeAhmadiA + odeAhmadiAᵀ)
  have hS_herm : S.IsHermitian := by
    ext i j
    simp [S, Matrix.conjTranspose_apply, star_trivial, add_comm]
  have hmargin : ∀ i : Fin 4, (4 / 5 : ℝ) ≤ RCLike.re (S i i) - S.offDiagRowSum i := by
    intro i
    rw [Matrix.offDiagRowSum_def, RCLike.re_to_real]
    have hsub : (∑ j ∈ Finset.univ.erase i, ‖S i j‖) =
        (∑ j : Fin 4, |S i j|) - |S i i| := by
      have h := Finset.sum_erase_eq_sub (s := Finset.univ) (f := fun j : Fin 4 ↦ |S i j|)
        (Finset.mem_univ i)
      simpa only [Real.norm_eq_abs] using h
    rw [hsub]
    fin_cases i <;>
      simp only [S, Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply, odeAhmadiA,
        Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      norm_num
  have hdom := hS_herm.sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct x.ofLp
  have h1 : (4 / 5 : ℝ) * ‖x‖ ^ 2 ≤
      ∑ i : Fin 4, (RCLike.re (S i i) - S.offDiagRowSum i) * ‖x.ofLp i‖ ^ 2 := by
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin 4, ‖x.ofLp i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hmargin i) (sq_nonneg _)
  have h2 : RCLike.re (star x.ofLp ⬝ᵥ S *ᵥ x.ofLp) =
      -(⟪x, odeAhmadiA.toEuclideanLin.toContinuousLinearMap x⟫_ℝ +
        ⟪odeAhmadiA.toEuclideanLin.toContinuousLinearMap x, x⟫_ℝ) := by
    rw [RCLike.re_to_real, real_inner_comm (odeAhmadiA.toEuclideanLin.toContinuousLinearMap x) x]
    simp only [S, dotProduct, star_trivial, Matrix.mulVec, Matrix.neg_apply, Matrix.add_apply,
      Matrix.transpose_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp only [neg_add, add_mul, mul_add, mul_neg, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.mul_sum]
    have hswap : (∑ i : Fin 4, ∑ j : Fin 4, x.ofLp i * (odeAhmadiA j i * x.ofLp j)) =
        ∑ j : Fin 4, ∑ i : Fin 4, x.ofLp j * (odeAhmadiA j i * x.ofLp i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hswap]
  exact h1.trans (hdom.trans_eq h2)

/-- Exponential stability of the unforced 4-state molecular transport ODE of Eq. (49)
via Theorem 1 (`isUniformlyExponentiallyStable_of_lyapunov`) with `P = I`. -/
theorem odeAhmadi_exponentially_stable :
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      odeAhmadiA.toEuclideanLin.toContinuousLinearMap).IsUniformlyExponentiallyStable := by
  refine isUniformlyExponentiallyStable_of_lyapunov _ (ContinuousLinearMap.id ℝ (StateVec 4))
    one_pos one_pos (by norm_num : (0 : ℝ) < 4 / 5) ?_ ?_
  · intro x
    simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul, le_refl,
      and_self]
  · intro x
    have hsub : ∀ (g₁ g₂ : StateVec 4 →ₗ.[ℝ] StateVec 4)
        (h₁ : (x : StateVec 4) ∈ g₁.domain) (h₂ : (x : StateVec 4) ∈ g₂.domain),
        g₁ = g₂ → g₁ ⟨x, h₁⟩ = g₂ ⟨x, h₂⟩ := by
      rintro g₁ _ h₁ h₂ rfl
      rfl
    have hact : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
        odeAhmadiA.toEuclideanLin.toContinuousLinearMap).generator
          ⟨(x : StateVec 4), by
            rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
            exact x.property⟩ =
        odeAhmadiA.toEuclideanLin.toContinuousLinearMap (x : StateVec 4) := by
      exact (hsub _ _ _ trivial (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator
        odeAhmadiA.toEuclideanLin.toContinuousLinearMap)).trans rfl
    simp only [hact, ContinuousLinearMap.id_apply]
    linarith [odeAhmadi_lyapunov_dissipative (x : StateVec 4)]

/-- Homogeneous Dirichlet boundary condition matrix `B_c ∈ ℝ^{4 × 8}` enforcing
`z(0) = z(1) = 0` for `n_p = 2` (Section 6.2(a)). -/
def reactionDiffusionDirichletBC : Matrix (Fin 4) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Mixed Dirichlet–Neumann boundary condition matrix `B_c ∈ ℝ^{4 × 8}` enforcing
`z(0) = z_s(1) = 0` for `n_p = 2` (Section 6.2(b)). -/
def reactionDiffusionMixedBC : Matrix (Fin 4) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if i.val < 2 then (if j.val = i.val then 1 else 0)
    else (if j.val = i.val + 4 then 1 else 0)

/-- Invertibility of `reactionDiffusionDirichletBC * boundaryBd 0 1 2`. -/
theorem reactionDiffusionDirichletBC_isUnit_BcBd :
    IsUnit (reactionDiffusionDirichletBC * boundaryBd 0 1 2) := by
  let invM : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, 0, 1, 0], ![0, -1, 0, 1]]
  have hL : reactionDiffusionDirichletBC * boundaryBd 0 1 2 * invM = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reactionDiffusionDirichletBC, boundaryBd_apply, invM, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.sum_univ_eight]
  have hR : invM * (reactionDiffusionDirichletBC * boundaryBd 0 1 2) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reactionDiffusionDirichletBC, boundaryBd_apply, invM, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.sum_univ_eight]
  exact ⟨⟨reactionDiffusionDirichletBC * boundaryBd 0 1 2, invM, hL, hR⟩, rfl⟩

/-- Invertibility of `reactionDiffusionMixedBC * boundaryBd 0 1 2` (equals `1`). -/
theorem reactionDiffusionMixedBC_isUnit_BcBd :
    IsUnit (reactionDiffusionMixedBC * boundaryBd 0 1 2) := by
  have hid : reactionDiffusionMixedBC * boundaryBd 0 1 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reactionDiffusionMixedBC, boundaryBd_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  rw [hid]
  exact isUnit_one

/-- Section 6.2 coupled reaction-diffusion PDE-ODE system (`ifacconf.tex:1118-1150`) with
reaction rate `lam : ℝ` and boundary condition matrix `Bc : Matrix (Fin 4) (Fin 8) ℝ`,
measuring boundary flux `y(t) = z_s(0, t)` (`C₁` selects `z_s(0)`). -/
def reactionDiffusionCoupledSystem (lam : ℝ) (Bc : Matrix (Fin 4) (Fin 8) ℝ) :
    PdeOdeSystem 0 1 4 2 2 2 2 2 where
  A := odeAhmadiA
  B := odeAhmadiB
  C := odeAhmadiC
  A0 := fun _ ↦ lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  A1 := fun _ ↦ 0
  A2 := fun _ ↦ 1
  B1 := fun _ ↦ 1
  C1 := Matrix.of fun i j ↦ if j.val = i.val + 4 then 1 else 0
  Ca := fun _ ↦ 0
  Cb := fun _ ↦ 0
  Bc := Bc
  L1 := 0
  L2 := 1
  L3 := 1
  L4 := 0
  continuousOn_A0 := continuousOn_const
  continuousOn_A1 := continuousOn_const
  continuousOn_A2 := continuousOn_const
  continuousOn_B1 := continuousOn_const
  continuousOn_Ca := continuousOn_const
  continuousOn_Cb := continuousOn_const

/-- Action of `(reactionDiffusionCoupledSystem lam Bc).coupledOpApply`:
`\dot{x} = odeAhmadiA x + odeAhmadiB z_s(0)` and
`\dot{z}(s) = odeAhmadiC x + lam • z(s) + z_{ss}(s)` a.e. on `[0, 1]`. -/
theorem reactionDiffusion_coupledOpApply (lam : ℝ) (Bc : Matrix (Fin 4) (Fin 8) ℝ)
    (x : StateVec 4) (w : W22Function 0 1 2) :
    (WithLp.ofLp ((reactionDiffusionCoupledSystem lam Bc).coupledOpApply x w)).1 =
        odeAhmadiA.toEuclideanLin x + odeAhmadiB.toEuclideanLin (w.zs 0) ∧
      (WithLp.ofLp ((reactionDiffusionCoupledSystem lam Bc).coupledOpApply x w)).2 =ᵐ[
          volume.restrict (Icc (0 : ℝ) 1)]
        fun s ↦ odeAhmadiC.toEuclideanLin x + lam • w.z s + w.zss s := by
  have hpde : (reactionDiffusionCoupledSystem lam Bc).pdeOutput w = w.zs 0 := by
    rw [PdeOdeSystem.pdeOutput_def]
    have hCa : (reactionDiffusionCoupledSystem lam Bc).Ca = fun _ ↦ 0 := rfl
    have hCb : (reactionDiffusionCoupledSystem lam Bc).Cb = fun _ ↦ 0 := rfl
    have hC1 : (reactionDiffusionCoupledSystem lam Bc).C1 =
        Matrix.of fun (i : Fin 2) (j : Fin 8) ↦ if j.val = i.val + 4 then 1 else 0 := rfl
    simp only [hCa, hCb, toEuclideanLin_zero_ex, add_zero, intervalIntegral.integral_zero,
      hC1]
    ext i
    fin_cases i <;>
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight, W22Function.boundaryTrace_apply]
  refine ⟨?_, ?_⟩
  · rw [PdeOdeSystem.coupledOpApply_fst, hpde]
    have hA : (reactionDiffusionCoupledSystem lam Bc).A = odeAhmadiA := rfl
    have hB : (reactionDiffusionCoupledSystem lam Bc).B = odeAhmadiB := rfl
    have hL1 : (reactionDiffusionCoupledSystem lam Bc).L1 = 0 := rfl
    have hL2 : (reactionDiffusionCoupledSystem lam Bc).L2 = 1 := rfl
    rw [hA, hB, hL1, hL2, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one]
  · filter_upwards [(reactionDiffusionCoupledSystem lam Bc).coupledOpApply_snd_ae x w] with s hs
    have hB1 : (reactionDiffusionCoupledSystem lam Bc).B1 = fun _ ↦ 1 := rfl
    have hL3 : (reactionDiffusionCoupledSystem lam Bc).L3 = 1 := rfl
    have hL4 : (reactionDiffusionCoupledSystem lam Bc).L4 = 0 := rfl
    have hC : (reactionDiffusionCoupledSystem lam Bc).C = odeAhmadiC := rfl
    have hA0 : (reactionDiffusionCoupledSystem lam Bc).A0 =
        fun _ ↦ lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    have hA1 : (reactionDiffusionCoupledSystem lam Bc).A1 = fun _ ↦ 0 := rfl
    have hA2 : (reactionDiffusionCoupledSystem lam Bc).A2 = fun _ ↦ 1 := rfl
    rw [hs, hB1, hL3, hL4, hC, hA0, hA1, hA2]
    simp only [Matrix.one_mul, Matrix.mul_zero, toEuclideanLin_zero_ex, toEuclideanLin_one_ex,
      add_zero]
    have hsmul : (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (w.z s) = lam • w.z s := by
      ext i
      fin_cases i <;>
        simp [Matrix.toEuclideanLin]
    rw [hsmul]

end

end Papers.arxiv_1812_07186
