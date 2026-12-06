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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_1812_07186.LMIStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Statement Discrepancies in arXiv:1812.07186

Formalizes standard-Lean-axiom counterexamples for statement discrepancies 1–3 documented in
`README.md` (`## Formalization Notes`) and repaired in `FundamentalIdentities.lean` and
`LMIStability.lean` (counterexamples for Theorem 3 literal Eq. (15), `ifacconf.tex:389-395`, are in
`PositivityErrata.lean`):

1. **Boundary rank vs. invertibility of `B_c B_d`**: `neumannBC` has full row rank `2`, yet
   `B_c B_d` is singular (`erratum_bc_fullRowRank_not_unit`) and `z ≡ 0` vs. `z ≡ 1` both satisfy
   `B_c z_b = 0` and `z_{ss} = 0` (`erratum_neumann_nonunique_state`).
2. **Lemma 7 literal formula**: placing `B₁ L₄ C_a` in pointwise `S` rather than integral kernels
   `R₁ = R₂` yields an operator strictly distinct from `\bar{\mathbf{A}}`
   (`erratum_lemma6_literal_mismatch`).
3. **Theorem 10 literal Eq. (41) (`ifacconf.tex:911`)**: substituting unhatted `(M, N₁, N₂)` for
   `(\hat{M}, \hat{N}₁, \hat{N}₂)` breaks self-adjointness, so `literalLmiDerivPIParams` cannot
   lie in `InPositiveCone` for any `eps`, `d₁`, or `d₂` (`erratum_thm8_literal_not_inPositiveCone`),
   whereas the repaired condition holds on the exact same system
   (`erratumAdvectionSys_repaired_inPositiveCone`).

## Main declarations

- `piOp_piAdjoint_eq_of_inPositiveCone`: self-adjointness of every PI operator in `\Phi_{d_1, d_2}`.
- `neumannBC`, `neumannBC_rank`, `erratum_bc_fullRowRank_not_unit`,
  `erratum_neumann_nonunique_state`.
- `dirichletBC1`, `dirichletBC1_isUnit_BcBd`, `erratumFeedbackSys`,
  `erratum_lemma6_literal_mismatch`.
- `erratumAdvectionSys`, `erratum_thm8_literal_not_inPositiveCone`,
  `erratumAdvectionSys_repaired_inPositiveCone`.

## Source correspondence

- Lemma 6 (Eqs. (23)–(32), `ifacconf.tex:513`), Lemma 7 (Eqs. (33)–(35),
  `ifacconf.tex:648, 674-686, 1190-1202, 1269-1280`), Theorem 8 (Eqs. (37)–(39),
  `ifacconf.tex:719`), and Theorem 10 (Eq. (41), `ifacconf.tex:906-911`).
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped InnerProductSpace Matrix

public section

/-- Every partial integral operator belonging to the polynomial positive cone `\Phi_{d_1, d_2}`
is self-adjoint. -/
theorem piOp_piAdjoint_eq_of_inPositiveCone {a b : ℝ} (hab : a ≤ b) {m n d₁ d₂ : ℕ}
    {K : PIParams a b m n} (hpos : InPositiveCone hab d₁ d₂ K) :
    piOp hab (piAdjoint K) = piOp hab K := by
  refine piOp_piAdjoint_eq_of_inPositiveCone_shift (d₁ := d₁) (d₂ := d₂) (eps := 0) hab ?_
  obtain ⟨r₁, r₂, G, hT, hpoly, hEq⟩ := (inPositiveCone_def hab d₁ d₂ K).mp hpos
  refine (inPositiveCone_def hab d₁ d₂ _).mpr ⟨r₁, r₂, G, hT, hpoly, ?_⟩
  have hzero : (0 : ℝ) • piOp hab (identityPIParams a b m n) = 0 := by ext x; simp
  rw [piOp_sub, hEq, piOp_smul, hzero, sub_zero]

private lemma toEuclideanLin_zero_mat {p q : ℕ} (v : StateVec q) :
    (0 : Matrix (Fin p) (Fin q) ℝ).toEuclideanLin v = 0 := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_one_mat {p : ℕ} (v : StateVec p) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin]

private noncomputable def scalarToL2 (a b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) : L2State a b 1 :=
  have hmem : MemLp (fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f s)) 2
      (volume.restrict (Icc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine MemLp.of_bound ?_ (max C 0) ?_
    · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun _ ↦ hf)).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ f s)‖ = |f s| := by
        rw [PiLp.norm_eq_of_L2]
        simp [Real.sqrt_sq_eq_abs]
      rw [hnorm]
      exact (hC s hs).trans (le_max_left C 0)
  hmem.toLp _

private lemma scalarToL2_ae_eq {a b : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      (scalarToL2 a b f hf s).ofLp 0 = f s := by
  have hmem : MemLp (fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f s)) 2
      (volume.restrict (Icc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine MemLp.of_bound ?_ (max C 0) ?_
    · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun _ ↦ hf)).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ f s)‖ = |f s| := by
        rw [PiLp.norm_eq_of_L2]
        simp [Real.sqrt_sq_eq_abs]
      rw [hnorm]
      exact (hC s hs).trans (le_max_left C 0)
  filter_upwards [hmem.coeFn_toLp] with s hs
  change ((hmem.toLp _) s).ofLp 0 = f s
  rw [hs]

private lemma integral_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ u v : ℝ) :
    ∫ s in u..v, (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 + c₅ * s ^ 5) =
      (c₀ * v + c₁ / 2 * v ^ 2 + c₂ / 3 * v ^ 3 + c₃ / 4 * v ^ 4 + c₄ / 5 * v ^ 5 +
          c₅ / 6 * v ^ 6) -
        (c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4 + c₄ / 5 * u ^ 5 +
          c₅ / 6 * u ^ 6) := by
  let F : ℝ → ℝ := fun s ↦
    c₀ * s + c₁ / 2 * s ^ 2 + c₂ / 3 * s ^ 3 + c₃ / 4 * s ^ 4 + c₄ / 5 * s ^ 5 +
      c₅ / 6 * s ^ 6
  have hd : ∀ s ∈ uIcc u v,
      HasDerivAt F
        (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 + c₅ * s ^ 5) s := by
    intro s _
    have h0 := (hasDerivAt_id s).const_mul c₀
    have h1 := (hasDerivAt_pow 2 s).const_mul (c₁ / 2)
    have h2 := (hasDerivAt_pow 3 s).const_mul (c₂ / 3)
    have h3 := (hasDerivAt_pow 4 s).const_mul (c₃ / 4)
    have h4 := (hasDerivAt_pow 5 s).const_mul (c₄ / 5)
    have h5 := (hasDerivAt_pow 6 s).const_mul (c₅ / 6)
    convert ((((h0.fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add h5 using 1
    · funext i
      dsimp only [F, id_eq]
    · ring
  have hint : IntervalIntegrable
      (fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4 + c₅ * s ^ 5)
      volume u v :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma integral_poly4 (c₀ c₁ c₂ c₃ c₄ u v : ℝ) :
    ∫ s in u..v, (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 + c₄ * s ^ 4) =
      (c₀ * v + c₁ / 2 * v ^ 2 + c₂ / 3 * v ^ 3 + c₃ / 4 * v ^ 4 + c₄ / 5 * v ^ 5) -
        (c₀ * u + c₁ / 2 * u ^ 2 + c₂ / 3 * u ^ 3 + c₃ / 4 * u ^ 4 + c₄ / 5 * u ^ 5) := by
  have h := integral_poly5 c₀ c₁ c₂ c₃ c₄ 0 u v
  simpa using h

private lemma rank_fromBlocks_one :
    Matrix.rank (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 2 := by
  have h1 : Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  rw [h1, Matrix.rank_one]
  norm_num

/-- Homogeneous Neumann boundary matrix `[0 0 1 0; 0 0 0 1]` on `[a, b]` for `n_p = 1`,
enforcing `z_s(a) = z_s(b) = 0`. -/
def neumannBC : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) then 1 else 0

/-- `neumannBC` has full row rank `2`. -/
theorem neumannBC_rank : Matrix.rank neumannBC = 2 := by
  have hmul : neumannBC * neumannBCᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [neumannBC, Matrix.mul_apply, Fin.sum_univ_four]
  refine le_antisymm ?_ ?_
  · simpa using Matrix.rank_le_height neumannBC
  · calc 2 = Matrix.rank (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp
      _ = Matrix.rank (neumannBC * neumannBCᵀ) := by rw [hmul]
      _ ≤ Matrix.rank neumannBC := Matrix.rank_mul_le_left neumannBC neumannBCᵀ

/-- Counterexample to the rank-only boundary-condition assumption: `neumannBC` has full row rank
`2`, yet `neumannBC * boundaryBd 0 1 1` is not invertible (`det = 0`). -/
theorem erratum_bc_fullRowRank_not_unit :
    Matrix.rank neumannBC = 2 ∧ ¬ IsUnit (neumannBC * boundaryBd 0 1 1) := by
  refine ⟨neumannBC_rank, ?_⟩
  have hdet : (neumannBC * boundaryBd 0 1 1).det = 0 := by
    have hprod : neumannBC * boundaryBd 0 1 1 =
        Matrix.of fun (_ : Fin 2) (j : Fin 2) ↦ if j.val = 1 then 1 else 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [neumannBC, boundaryBd_apply, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hprod, Matrix.det_fin_two]
    simp
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  exact not_isUnit_zero

/-- Constant scalar function `z(s) = c` viewed as an element of `W^{2,2}([0, 1]; ℝ^1)`. -/
noncomputable def constW22Function (c : ℝ) : W22Function 0 1 1 where
  z := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
  zs := fun _ ↦ 0
  zss := 0
  continuousOn_z := continuousOn_const
  continuousOn_zs := continuousOn_const
  hasDerivAt_z := fun _ _ ↦ hasDerivAt_const _ _
  ac_zs := (LipschitzWith.const (0 : StateVec 1)).lipschitzOnWith.absolutelyContinuousOnInterval
  ae_hasDerivAt_zs := by
    have h0 : ((0 : L2State 0 1 1) : ℝ → StateVec 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact Lp.coeFn_zero (StateVec 1) 2 (volume.restrict (Icc (0 : ℝ) 1))
    filter_upwards [h0] with s hs
    rw [hs]
    exact hasDerivAt_const s (0 : StateVec 1)

/-- Under Neumann boundary conditions `neumannBC`, the zero and unit constant profiles `w₀` and
`w₁` both satisfy `neumannBC z_b = 0` and share `z_{ss} = 0`, yet represent distinct `L₂` states,
so no operator on `(x, z_{ss})` can uniquely recover `[x; z]`. -/
theorem erratum_neumann_nonunique_state :
    ∃ w₀ w₁ : W22Function 0 1 1,
      neumannBC.toEuclideanLin w₀.boundaryTrace = 0 ∧
      neumannBC.toEuclideanLin w₁.boundaryTrace = 0 ∧
      w₀.zss = w₁.zss ∧
      w₀.toL2 ≠ w₁.toL2 ∧
      ∀ P : CoupledState 0 1 1 1 →L[ℝ] CoupledState 0 1 1 1,
        ¬ (WithLp.toLp 2 (0, w₀.toL2) = P (WithLp.toLp 2 (0, w₀.zss)) ∧
          WithLp.toLp 2 (0, w₁.toL2) = P (WithLp.toLp 2 (0, w₁.zss))) := by
  let w₀ := constW22Function 0
  let w₁ := constW22Function 1
  have hbc : ∀ c : ℝ, neumannBC.toEuclideanLin (constW22Function c).boundaryTrace = 0 := by
    intro c
    ext i
    fin_cases i <;>
      simp [neumannBC, constW22Function, W22Function.boundaryTrace_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hne : w₀.toL2 ≠ w₁.toL2 := by
    intro heq
    have hae : w₀.z =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] w₁.z :=
      w₀.toL2_ae_eq.symm.trans (by rw [heq]; exact w₁.toL2_ae_eq)
    have hcont : EqOn w₀.z w₁.z (Icc (0 : ℝ) 1) :=
      Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae w₀.continuousOn_z w₁.continuousOn_z
    have hpt := congrArg (fun v : StateVec 1 ↦ v.ofLp 0)
      (hcont ⟨zero_le_one, le_rfl⟩)
    simp [w₀, w₁, constW22Function] at hpt
  refine ⟨w₀, w₁, hbc 0, hbc 1, rfl, hne, fun P ⟨h0, h1⟩ ↦ ?_⟩
  apply hne
  have h0' := congrArg (fun ξ : CoupledState 0 1 1 1 ↦ (WithLp.ofLp ξ).2) h0
  have h1' := congrArg (fun ξ : CoupledState 0 1 1 1 ↦ (WithLp.ofLp ξ).2) h1
  dsimp [w₀, w₁, constW22Function] at h0' h1'
  exact h0'.trans h1'.symm

/-- Homogeneous Dirichlet boundary matrix `[1 0 0 0; 0 1 0 0]` on `[a, b]` for `n_p = 1`,
enforcing `z(a) = z(b) = 0`. -/
def dirichletBC1 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

@[simp]
theorem dirichletBC1_apply (i : Fin 2) (j : Fin 4) :
    dirichletBC1 i j = if i.val = j.val then 1 else 0 := by rfl

/-- `dirichletBC1 * boundaryBd 0 1 1` is invertible with determinant `1`. -/
theorem dirichletBC1_isUnit_BcBd : IsUnit (dirichletBC1 * boundaryBd 0 1 1) := by
  have hprod : dirichletBC1 * boundaryBd 0 1 1 =
      Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 0 else 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dirichletBC1, boundaryBd_apply, Matrix.mul_apply, Fin.sum_univ_four]
  rw [Matrix.isUnit_iff_isUnit_det, hprod, Matrix.det_fin_two]
  norm_num

/-- Feedback-coupled scalar system `z_t = ∫_0^1 z(η) dη` (`B₁ = 1, L₁ = L₄ = 1, C_a = 1`,
`rank L = 2`, all other matrices zero, Dirichlet boundary conditions `dirichletBC1`) isolating the
`B₁ L₄ 𝒞 z` feedback term omitted from integral kernels in literal Lemma 7. -/
def erratumFeedbackSys : PdeOdeSystem 0 1 1 1 1 1 1 1 where
  A := 0
  B := 0
  C := 0
  A0 := fun _ ↦ 0
  A1 := fun _ ↦ 0
  A2 := fun _ ↦ 0
  B1 := fun _ ↦ 1
  C1 := 0
  Ca := fun _ ↦ 1
  Cb := fun _ ↦ 0
  Bc := dirichletBC1
  L1 := 1
  L2 := 0
  L3 := 0
  L4 := 1
  continuousOn_A0 := continuousOn_const
  continuousOn_A1 := continuousOn_const
  continuousOn_A2 := continuousOn_const
  continuousOn_B1 := continuousOn_const
  continuousOn_Ca := continuousOn_const
  continuousOn_Cb := continuousOn_const

private noncomputable def smoothScalarW22 (z zs zss : ℝ → ℝ)
    (hz_cont : Continuous z) (hzs_cont : Continuous zs) (hzss_cont : Continuous zss)
    (hd1 : ∀ s : ℝ, HasDerivAt z (zs s) s)
    (hd2 : ∀ s : ℝ, HasDerivAt zs (zss s) s) : W22Function 0 1 1 where
  z := fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z s)
  zs := fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ zs s)
  zss := scalarToL2 0 1 zss hzss_cont.continuousOn
  continuousOn_z := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun _ ↦ hz_cont.continuousOn)
  continuousOn_zs := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun _ ↦ hzs_cont.continuousOn)
  hasDerivAt_z := fun s _ ↦ by
    have hfun : (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z t)) =
        fun t ↦ z t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext t; ext i; fin_cases i; simp
    have hval : WithLp.toLp 2 (fun _ : Fin 1 ↦ zs s) =
        zs s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i; fin_cases i; simp
    rw [hfun, hval]
    exact (hd1 s).smul_const _
  ac_zs := by
    have hzss_icc : ContinuousOn zss (Icc (0 : ℝ) 1) := hzss_cont.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hzss_icc
    set K : NNReal := ⟨max C 0, le_max_right C 0⟩
    have hlip : LipschitzOnWith K zs (Icc (0 : ℝ) 1) := by
      refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun s _ ↦ (hd2 s).hasDerivWithinAt) fun s hs ↦ ?_
      exact Subtype.mk_le_mk.mpr ((hC s hs).trans (le_max_left C 0))
    have hvec : (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ zs t)) =
        fun t ↦ zs t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext t; ext i; fin_cases i; simp
    rw [hvec]
    have hac : AbsolutelyContinuousOnInterval zs 0 1 := by
      rw [show (Icc (0 : ℝ) 1) = uIcc 0 1 from (uIcc_of_le zero_le_one).symm] at hlip
      exact hlip.absolutelyContinuousOnInterval
    exact (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).lipschitzWith.comp_absolutelyContinuousOnInterval
        hac
  ae_hasDerivAt_zs := by
    have hae : (scalarToL2 0 1 zss hzss_cont.continuousOn : ℝ → StateVec 1) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ zss s) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [scalarToL2_ae_eq zss hzss_cont.continuousOn] with s hs
      ext i; fin_cases i; exact hs
    filter_upwards [hae] with s hs
    rw [hs]
    have hfun : (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ zs t)) =
        fun t ↦ zs t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext t; ext i; fin_cases i; simp
    have hval : WithLp.toLp 2 (fun _ : Fin 1 ↦ zss s) =
        zss s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i; fin_cases i; simp
    rw [hfun, hval]
    exact (hd2 s).smul_const _

/-- Quadratic Dirichlet test profile `z(s) = (1/2) s (s - 1)` in `W^{2,2}([0, 1]; ℝ^1)`. -/
noncomputable def quadDirichletW22 : W22Function 0 1 1 :=
  smoothScalarW22 (fun s ↦ 1 / 2 * s * (s - 1)) (fun s ↦ s - 1 / 2) (fun _ ↦ 1)
    (by fun_prop) (by fun_prop) continuous_const
    (fun s ↦ by
      have h := ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).fun_mul ((hasDerivAt_id s).sub_const 1)
      convert h using 1
      · funext i
        dsimp only [id_eq]
      · dsimp only [id_eq]
        ring)
    (fun s ↦ by simpa using (hasDerivAt_id s).sub_const (1 / 2 : ℝ))

/-- Cubic Dirichlet test profile `z(s) = (1/6) (s^3 - s)` in `W^{2,2}([0, 1]; ℝ^1)`. -/
noncomputable def cubicDirichletW22 : W22Function 0 1 1 :=
  smoothScalarW22 (fun s ↦ 1 / 6 * (s ^ 3 - s)) (fun s ↦ 1 / 2 * s ^ 2 - 1 / 6) (fun s ↦ s)
    (by fun_prop) (by fun_prop) continuous_id
    (fun s ↦ by
      have h := ((hasDerivAt_pow 3 s).fun_sub (hasDerivAt_id s)).const_mul (1 / 6 : ℝ)
      convert h using 1
      · funext i
        dsimp only [id_eq]
      · ring)
    (fun s ↦ by
      have h := ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).sub_const (1 / 6 : ℝ)
      convert h using 1
      ring)

theorem dirichletBC1_quadDirichletW22 :
    dirichletBC1.toEuclideanLin quadDirichletW22.boundaryTrace = 0 := by
  ext i
  fin_cases i <;>
    simp [dirichletBC1, quadDirichletW22, smoothScalarW22, W22Function.boundaryTrace_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem dirichletBC1_cubicDirichletW22 :
    dirichletBC1.toEuclideanLin cubicDirichletW22.boundaryTrace = 0 := by
  ext i
  fin_cases i <;>
    simp [dirichletBC1, cubicDirichletW22, smoothScalarW22, W22Function.boundaryTrace_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma quadDirichletW22_z_apply (s : ℝ) :
    (quadDirichletW22.z s).ofLp 0 = 1 / 2 * s * (s - 1) := rfl

private lemma quadDirichletW22_zs_apply (s : ℝ) :
    (quadDirichletW22.zs s).ofLp 0 = s - 1 / 2 := rfl

private lemma quadDirichletW22_zss_ae :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      (quadDirichletW22.zss s).ofLp 0 = 1 :=
  scalarToL2_ae_eq (fun _ ↦ 1) continuousOn_const

private lemma cubicDirichletW22_z_apply (s : ℝ) :
    (cubicDirichletW22.z s).ofLp 0 = 1 / 6 * (s ^ 3 - s) := rfl

private lemma cubicDirichletW22_zs_apply (s : ℝ) :
    (cubicDirichletW22.zs s).ofLp 0 = 1 / 2 * s ^ 2 - 1 / 6 := rfl

private lemma cubicDirichletW22_zss_ae :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      (cubicDirichletW22.zss s).ofLp 0 = s :=
  scalarToL2_ae_eq (fun s ↦ s) continuousOn_id

/-- Counterexample to the literal formula of Lemma 7 (`ifacconf.tex:674-686`): for
`erratumFeedbackSys` (`B₁ = 1, L = I₂` with full row rank `2`, `C_a = 1`, invertible `B_c B_d`),
the literal PI parameterization disagrees with `\bar{\mathbf{A}}` on `quadDirichletW22`, whereas
the repaired `coupledPIParams` matches it exactly. -/
theorem erratum_lemma6_literal_mismatch :
    Matrix.rank (Matrix.fromBlocks erratumFeedbackSys.L1 erratumFeedbackSys.L2
        erratumFeedbackSys.L3 erratumFeedbackSys.L4) = 2 ∧
      IsUnit (erratumFeedbackSys.Bc * boundaryBd 0 1 1) ∧
      erratumFeedbackSys.Bc.toEuclideanLin quadDirichletW22.boundaryTrace = 0 ∧
      erratumFeedbackSys.coupledOpApply 0 quadDirichletW22 =
        piOp zero_le_one erratumFeedbackSys.coupledPIParams
          (WithLp.toLp 2 (0, quadDirichletW22.zss)) ∧
      erratumFeedbackSys.coupledOpApply 0 quadDirichletW22 ≠
        piOp zero_le_one erratumFeedbackSys.literalCoupledPIParams
          (WithLp.toLp 2 (0, quadDirichletW22.zss)) := by
  refine ⟨rank_fromBlocks_one, dirichletBC1_isUnit_BcBd, dirichletBC1_quadDirichletW22,
    coupled_fundamental_representation zero_le_one erratumFeedbackSys dirichletBC1_isUnit_BcBd 0
      quadDirichletW22 dirichletBC1_quadDirichletW22, ?_⟩
  intro heq
  have hC1 : erratumFeedbackSys.C1 = 0 := rfl
  have hCa : erratumFeedbackSys.Ca = fun _ ↦ 1 := rfl
  have hCb : erratumFeedbackSys.Cb = fun _ ↦ 0 := rfl
  have hA0 : erratumFeedbackSys.A0 = fun _ ↦ 0 := rfl
  have hA1 : erratumFeedbackSys.A1 = fun _ ↦ 0 := rfl
  have hA2 : erratumFeedbackSys.A2 = fun _ ↦ 0 := rfl
  have hB1 : erratumFeedbackSys.B1 = fun _ ↦ 1 := rfl
  have hC : erratumFeedbackSys.C = 0 := rfl
  have hL3 : erratumFeedbackSys.L3 = 0 := rfl
  have hL4 : erratumFeedbackSys.L4 = 1 := rfl
  have hpdeOut : (erratumFeedbackSys.pdeOutput quadDirichletW22).ofLp 0 = -(1 / 12 : ℝ) := by
    rw [PdeOdeSystem.pdeOutput_def, WithLp.ofLp_add, Pi.add_apply, hC1, toEuclideanLin_zero_mat,
      WithLp.ofLp_zero, Pi.zero_apply, zero_add]
    have hint_fn :
        (fun s ↦ (erratumFeedbackSys.Ca s).toEuclideanLin (quadDirichletW22.z s) +
          (erratumFeedbackSys.Cb s).toEuclideanLin (quadDirichletW22.zs s)) =
          quadDirichletW22.z := by
      funext s
      rw [hCa, hCb, toEuclideanLin_one_mat, toEuclideanLin_zero_mat, add_zero]
    rw [hint_fn]
    have hev := ContinuousLinearMap.intervalIntegral_comp_comm
      (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 : StateVec 1 →L[ℝ] ℝ)
      (quadDirichletW22.continuousOn_z.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    simp only [PiLp.proj_apply] at hev
    rw [← hev]
    have hpoly : (fun s ↦ (quadDirichletW22.z s).ofLp 0) =
        fun s ↦ 0 + (-1 / 2) * s + (1 / 2) * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
      funext s
      rw [quadDirichletW22_z_apply]
      ring
    rw [hpoly, integral_poly4 0 (-1 / 2) (1 / 2) 0 0 0 1]
    norm_num
  have hlhs_ae :
      (WithLp.ofLp (erratumFeedbackSys.coupledOpApply 0 quadDirichletW22)).2 =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)]
        fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 12 : ℝ)) := by
    filter_upwards [erratumFeedbackSys.coupledOpApply_snd_ae 0 quadDirichletW22] with s hs
    rw [hs, hB1, hL3, hC, hA0, hA1, hA2, hL4]
    simp only [Matrix.mul_zero, Matrix.one_mul, toEuclideanLin_zero_mat, toEuclideanLin_one_mat,
      add_zero, zero_add]
    ext i
    fin_cases i
    simp [hpdeOut]
  have hker_zero : ∀ s : ℝ, erratumFeedbackSys.boundaryOutputKernel s = 0 := fun s ↦ by
    rw [PdeOdeSystem.boundaryOutputKernel_def, hC1, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul, neg_zero, zero_add]
  have hlit_snd :
      (WithLp.ofLp (piOp zero_le_one erratumFeedbackSys.literalCoupledPIParams
        (WithLp.toLp 2 (0, quadDirichletW22.zss)))).2 =
        (WithLp.ofLp (piOp zero_le_one (fundamentalStatePIParams 0 1 1 1 dirichletBC1)
          (WithLp.toLp 2 (0, quadDirichletW22.zss)))).2 := by
    rw [Lp.ext_iff]
    filter_upwards [piOp_apply_snd_ae zero_le_one erratumFeedbackSys.literalCoupledPIParams
        (WithLp.toLp 2 (0, quadDirichletW22.zss)),
      piOp_apply_snd_ae zero_le_one (fundamentalStatePIParams 0 1 1 1 dirichletBC1)
        (WithLp.toLp 2 (0, quadDirichletW22.zss))] with s hs1 hs2
    rw [hs1, hs2, piEvalSnd_def, piEvalSnd_def]
    simp only [fundamentalStatePIParams_Q2, fundamentalStatePIParams_S, fundamentalStatePIParams_R1,
      fundamentalStatePIParams_R2, PdeOdeSystem.literalCoupledPIParams_Q2,
      PdeOdeSystem.literalCoupledPIParams_S, PdeOdeSystem.literalCoupledPIParams_R1,
      PdeOdeSystem.literalCoupledPIParams_R2, hB1, hL3, hC, hA2, hL4, hker_zero s, hA0, hCa, hA1,
      hCb, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
    rfl
  have hid := (fundamental_identity_state_and_deriv zero_le_one dirichletBC1
    dirichletBC1_isUnit_BcBd (0 : StateVec 1) quadDirichletW22 dirichletBC1_quadDirichletW22).1
  have hrhs_eq :
      (WithLp.ofLp (piOp zero_le_one erratumFeedbackSys.literalCoupledPIParams
        (WithLp.toLp 2 (0, quadDirichletW22.zss)))).2 = quadDirichletW22.toL2 := by
    rw [hlit_snd]
    exact congrArg (fun ξ : CoupledState 0 1 1 1 ↦ (WithLp.ofLp ξ).2) hid.symm
  have hlhs_rhs := congrArg (fun ξ : CoupledState 0 1 1 1 ↦ (WithLp.ofLp ξ).2) heq
  have hae_final :
      (fun _ : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 12 : ℝ))) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)] quadDirichletW22.z := by
    refine hlhs_ae.symm.trans ?_
    rw [hlhs_rhs, hrhs_eq]
    exact quadDirichletW22.toL2_ae_eq
  have hcont := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae_final
    continuousOn_const quadDirichletW22.continuousOn_z
  have hpt := congrArg (fun v : StateVec 1 ↦ v.ofLp 0) (hcont ⟨le_rfl, zero_le_one⟩)
  simp only [quadDirichletW22_z_apply] at hpt
  norm_num at hpt

/-- Exponentially stable reaction-advection-diffusion PDE-ODE system `\dot{x} = -x`,
`z_t = -z + z_s + z_{ss}` (`A = -1, A₀ = -1, A₁ = 1, A₂ = 1, L = I₂` with full row rank `2`,
Dirichlet boundary conditions `dirichletBC1`) witnessing non-self-adjointness of literal
Theorem 10 Eq. (41) (`ifacconf.tex:911`) while satisfying the repaired LMI cone conditions. -/
def erratumAdvectionSys : PdeOdeSystem 0 1 1 1 1 1 1 1 where
  A := -1
  B := 0
  C := 0
  A0 := fun _ ↦ -1
  A1 := fun _ ↦ 1
  A2 := fun _ ↦ 1
  B1 := fun _ ↦ 0
  C1 := 0
  Ca := fun _ ↦ 0
  Cb := fun _ ↦ 0
  Bc := dirichletBC1
  L1 := 1
  L2 := 0
  L3 := 0
  L4 := 1
  continuousOn_A0 := continuousOn_const
  continuousOn_A1 := continuousOn_const
  continuousOn_A2 := continuousOn_const
  continuousOn_B1 := continuousOn_const
  continuousOn_Ca := continuousOn_const
  continuousOn_Cb := continuousOn_const

private lemma inner_zero_piOp_eq {a b : ℝ} (hab : a ≤ b) {m n : ℕ}
    {K₁ K₂ : PIParams a b m n} (hS : K₁.S = K₂.S) (hR1 : K₁.R1 = K₂.R1)
    (hR2 : K₁.R2 = K₂.R2) (z₁ z₂ : L2State a b n) :
    ⟪WithLp.toLp 2 ((0 : StateVec m), z₁),
        piOp hab K₁ (WithLp.toLp 2 ((0 : StateVec m), z₂))⟫_ℝ =
      ⟪WithLp.toLp 2 ((0 : StateVec m), z₁),
        piOp hab K₂ (WithLp.toLp 2 ((0 : StateVec m), z₂))⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, inner_zero_left, inner_zero_left,
    zero_add, zero_add]
  congr 1
  rw [Lp.ext_iff]
  filter_upwards [piOp_apply_snd_ae hab K₁ (WithLp.toLp 2 ((0 : StateVec m), z₂)),
    piOp_apply_snd_ae hab K₂ (WithLp.toLp 2 ((0 : StateVec m), z₂))] with s hs1 hs2
  rw [hs1, hs2, piEvalSnd_def, piEvalSnd_def, map_zero, map_zero, hS, hR1, hR2]

private lemma inner_zero_advection_quad_cubic :
    ⟪WithLp.toLp 2 ((0 : StateVec 1), quadDirichletW22.toL2),
      erratumAdvectionSys.coupledOpApply 0 cubicDirichletW22⟫_ℝ = -(2 / 45 : ℝ) := by
  have hB1 : erratumAdvectionSys.B1 = fun _ ↦ 0 := rfl
  have hA0 : erratumAdvectionSys.A0 = fun _ ↦ -1 := rfl
  have hA1 : erratumAdvectionSys.A1 = fun _ ↦ 1 := rfl
  have hA2 : erratumAdvectionSys.A2 = fun _ ↦ 1 := rfl
  rw [WithLp.prod_inner_apply, inner_zero_left, zero_add, MeasureTheory.L2.inner_def,
    MeasureTheory.setIntegral_congr_set
      (MeasureTheory.Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm]
  have hae : (fun s ↦ ⟪quadDirichletW22.toL2 s,
      (WithLp.ofLp (erratumAdvectionSys.coupledOpApply 0 cubicDirichletW22)).2 s⟫_ℝ) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) 1)]
      fun s ↦ -(1 / 12) * s ^ 5 + 1 / 3 * s ^ 4 + 1 / 3 * s ^ 3 -
        2 / 3 * s ^ 2 + 1 / 12 * s := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have h1 := quadDirichletW22.toL2_ae_eq
    have h2 := erratumAdvectionSys.coupledOpApply_snd_ae 0 cubicDirichletW22
    have h3 := cubicDirichletW22_zss_ae
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc] at h1
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at h2 h3
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3 hs_ioc
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs_ioc
    rw [hs1 hs_icc, hs2 hs_icc, hB1, hA0, hA1, hA2]
    simp only [Matrix.zero_mul, toEuclideanLin_zero_mat, zero_add, toEuclideanLin_one_mat, add_zero,
      map_neg, LinearMap.neg_apply, PiLp.inner_apply, Fin.sum_univ_one, Fin.isValue,
      RCLike.inner_apply, conj_trivial, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply,
      Pi.neg_apply]
    rw [quadDirichletW22_z_apply, cubicDirichletW22_z_apply, cubicDirichletW22_zs_apply, hs3 hs_icc]
    ring
  rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mp hae),
    ← intervalIntegral.integral_of_le zero_le_one]
  have hpoly : (fun s : ℝ ↦ -(1 / 12) * s ^ 5 + 1 / 3 * s ^ 4 + 1 / 3 * s ^ 3 -
      2 / 3 * s ^ 2 + 1 / 12 * s) =
      fun s ↦ 0 + (1 / 12) * s + (-2 / 3) * s ^ 2 + (1 / 3) * s ^ 3 + (1 / 3) * s ^ 4 +
        (-1 / 12) * s ^ 5 := by
    funext s; ring
  rw [hpoly, integral_poly5]
  norm_num

private lemma inner_zero_advection_cubic_quad :
    ⟪WithLp.toLp 2 ((0 : StateVec 1), cubicDirichletW22.toL2),
      erratumAdvectionSys.coupledOpApply 0 quadDirichletW22⟫_ℝ = -(17 / 360 : ℝ) := by
  have hB1 : erratumAdvectionSys.B1 = fun _ ↦ 0 := rfl
  have hA0 : erratumAdvectionSys.A0 = fun _ ↦ -1 := rfl
  have hA1 : erratumAdvectionSys.A1 = fun _ ↦ 1 := rfl
  have hA2 : erratumAdvectionSys.A2 = fun _ ↦ 1 := rfl
  rw [WithLp.prod_inner_apply, inner_zero_left, zero_add, MeasureTheory.L2.inner_def,
    MeasureTheory.setIntegral_congr_set
      (MeasureTheory.Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm]
  have hae : (fun s ↦ ⟪cubicDirichletW22.toL2 s,
      (WithLp.ofLp (erratumAdvectionSys.coupledOpApply 0 quadDirichletW22)).2 s⟫_ℝ) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) 1)]
      fun s ↦ -(1 / 12) * s ^ 5 + 1 / 4 * s ^ 4 + 1 / 6 * s ^ 3 -
        1 / 4 * s ^ 2 - 1 / 12 * s := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have h1 := cubicDirichletW22.toL2_ae_eq
    have h2 := erratumAdvectionSys.coupledOpApply_snd_ae 0 quadDirichletW22
    have h3 := quadDirichletW22_zss_ae
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc] at h1
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at h2 h3
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3 hs_ioc
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs_ioc
    rw [hs1 hs_icc, hs2 hs_icc, hB1, hA0, hA1, hA2]
    simp only [Matrix.zero_mul, toEuclideanLin_zero_mat, zero_add, toEuclideanLin_one_mat, add_zero,
      map_neg, LinearMap.neg_apply, PiLp.inner_apply, Fin.sum_univ_one, Fin.isValue,
      RCLike.inner_apply, conj_trivial, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply,
      Pi.neg_apply]
    rw [cubicDirichletW22_z_apply, quadDirichletW22_z_apply, quadDirichletW22_zs_apply, hs3 hs_icc]
    ring
  rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mp hae),
    ← intervalIntegral.integral_of_le zero_le_one]
  have hpoly : (fun s : ℝ ↦ -(1 / 12) * s ^ 5 + 1 / 4 * s ^ 4 + 1 / 6 * s ^ 3 -
      1 / 4 * s ^ 2 - 1 / 12 * s) =
      fun s ↦ 0 + (-1 / 12) * s + (-1 / 4) * s ^ 2 + (1 / 6) * s ^ 3 + (1 / 4) * s ^ 4 +
        (-1 / 12) * s ^ 5 := by
    funext s; ring
  rw [hpoly, integral_poly5]
  norm_num

/-- Counterexample to the literal Theorem 10 Eq. (41) (`ifacconf.tex:911`) condition: substituting
unhatted `(M, N₁, N₂)` for `(\hat{M}, \hat{N}₁, \hat{N}₂)` breaks self-adjointness on the stable
coupled system `erratumAdvectionSys` (`\dot{x} = -x`, `z_t = -z + z_s + z_{ss}`, `rank L = 2`,
invertible `B_c B_d`), so `literalLmiDerivPIParams` cannot belong to `\Phi_{d_1, d_2}` for any
`eps : ℝ` and `d₁ d₂ : ℕ`. -/
theorem erratum_thm8_literal_not_inPositiveCone (eps : ℝ) (d₁ d₂ : ℕ) :
    Matrix.rank (Matrix.fromBlocks erratumAdvectionSys.L1 erratumAdvectionSys.L2
        erratumAdvectionSys.L3 erratumAdvectionSys.L4) = 2 ∧
      IsUnit (erratumAdvectionSys.Bc * boundaryBd 0 1 1) ∧
      ¬ InPositiveCone (a := (0 : ℝ)) (b := 1) zero_le_one d₁ d₂
          (literalLmiDerivPIParams erratumAdvectionSys (identityPIParams 0 1 1 1) eps) := by
  refine ⟨rank_fromBlocks_one, dirichletBC1_isUnit_BcBd, fun hpos ↦ ?_⟩
  let K := identityPIParams 0 1 1 1
  let Mlit := literalLmiDerivPIParams erratumAdvectionSys K eps
  let Masym := lyapunovDerivAsymPIParams erratumAdvectionSys K
  let Mgram := fundamentalGramPIParams 0 1 1 1 erratumAdvectionSys.Bc
  let Mlin := -Masym - eps • Mgram
  let u : CoupledState 0 1 1 1 := WithLp.toLp 2 (0, quadDirichletW22.zss)
  let v : CoupledState 0 1 1 1 := WithLp.toLp 2 (0, cubicDirichletW22.zss)
  have hMlit_sa : piOp zero_le_one (piAdjoint Mlit) = piOp zero_le_one Mlit :=
    piOp_piAdjoint_eq_of_inPositiveCone zero_le_one hpos
  have hsymm_lit : ⟪u, piOp zero_le_one Mlit v⟫_ℝ = ⟪v, piOp zero_le_one Mlit u⟫_ℝ := by
    calc ⟪u, piOp zero_le_one Mlit v⟫_ℝ
        = ⟪piOp zero_le_one (piAdjoint Mlit) u, v⟫_ℝ := inner_piOp_eq zero_le_one Mlit u v
      _ = ⟪piOp zero_le_one Mlit u, v⟫_ℝ := by rw [hMlit_sa]
      _ = ⟪v, piOp zero_le_one Mlit u⟫_ℝ := real_inner_comm _ _
  have hS : Mlit.S = Mlin.S := by
    funext s; dsimp only [Mlit, Mlin, Masym, Mgram, K]; simp
  have hR1 : Mlit.R1 = Mlin.R1 := by
    funext s η; dsimp only [Mlit, Mlin, Masym, Mgram, K]; simp
  have hR2 : Mlit.R2 = Mlin.R2 := by
    funext s η; dsimp only [Mlit, Mlin, Masym, Mgram, K]; simp
  have huv_eq : ⟪u, piOp zero_le_one Mlit v⟫_ℝ = ⟪u, piOp zero_le_one Mlin v⟫_ℝ :=
    inner_zero_piOp_eq zero_le_one hS hR1 hR2 quadDirichletW22.zss cubicDirichletW22.zss
  have hvu_eq : ⟪v, piOp zero_le_one Mlit u⟫_ℝ = ⟪v, piOp zero_le_one Mlin u⟫_ℝ :=
    inner_zero_piOp_eq zero_le_one hS hR1 hR2 cubicDirichletW22.zss quadDirichletW22.zss
  have hgram_sa : ⟪u, piOp zero_le_one Mgram v⟫_ℝ = ⟪v, piOp zero_le_one Mgram u⟫_ℝ := by
    calc ⟪u, piOp zero_le_one Mgram v⟫_ℝ
        = ⟪piOp zero_le_one (piAdjoint Mgram) u, v⟫_ℝ := inner_piOp_eq zero_le_one Mgram u v
      _ = ⟪piOp zero_le_one Mgram u, v⟫_ℝ := by rw [piOp_piAdjoint_fundamentalGramPIParams]
      _ = ⟪v, piOp zero_le_one Mgram u⟫_ℝ := real_inner_comm _ _
  have hasym_symm : ⟪u, piOp zero_le_one Masym v⟫_ℝ = ⟪v, piOp zero_le_one Masym u⟫_ℝ := by
    rw [huv_eq, hvu_eq] at hsymm_lit
    simp only [Mlin, piOp_sub, piOp_neg, piOp_smul, sub_apply, neg_apply, smul_apply,
      inner_sub_right, inner_neg_right, inner_smul_right, hgram_sa] at hsymm_lit
    linarith
  have hasym_eval : ∀ w₁ w₂ : W22Function 0 1 1,
      dirichletBC1.toEuclideanLin w₁.boundaryTrace = 0 →
      dirichletBC1.toEuclideanLin w₂.boundaryTrace = 0 →
      ⟪WithLp.toLp 2 (0, w₁.zss),
          piOp zero_le_one Masym (WithLp.toLp 2 (0, w₂.zss))⟫_ℝ =
        ⟪WithLp.toLp 2 (0, w₁.toL2), erratumAdvectionSys.coupledOpApply 0 w₂⟫_ℝ := by
    intro w₁ w₂ hbc₁ hbc₂
    have hs1 := (fundamental_identity_state_and_deriv zero_le_one erratumAdvectionSys.Bc
      dirichletBC1_isUnit_BcBd (0 : StateVec 1) w₁ hbc₁).1
    have hc2 := coupled_fundamental_representation zero_le_one erratumAdvectionSys
      dirichletBC1_isUnit_BcBd 0 w₂ hbc₂
    calc ⟪WithLp.toLp 2 (0, w₁.zss),
            piOp zero_le_one Masym (WithLp.toLp 2 (0, w₂.zss))⟫_ℝ
        = ⟪WithLp.toLp 2 (0, w₁.zss),
            piOp zero_le_one (piAdjoint (fundamentalStatePIParams 0 1 1 1 erratumAdvectionSys.Bc))
              ((piOp zero_le_one K) (piOp zero_le_one erratumAdvectionSys.coupledPIParams
                (WithLp.toLp 2 (0, w₂.zss))))⟫_ℝ := by
          rw [piOp_lyapunovDerivAsymPIParams zero_le_one erratumAdvectionSys K]
          rfl
      _ = ⟪piOp zero_le_one (fundamentalStatePIParams 0 1 1 1 erratumAdvectionSys.Bc)
              (WithLp.toLp 2 (0, w₁.zss)),
            piOp zero_le_one erratumAdvectionSys.coupledPIParams
              (WithLp.toLp 2 (0, w₂.zss))⟫_ℝ := by
          rw [← inner_piOp_left_eq zero_le_one
              (fundamentalStatePIParams 0 1 1 1 erratumAdvectionSys.Bc),
            piOp_identityPIParams, ContinuousLinearMap.id_apply]
      _ = ⟪WithLp.toLp 2 (0, w₁.toL2), erratumAdvectionSys.coupledOpApply 0 w₂⟫_ℝ := by
          rw [← hs1, ← hc2]
  rw [hasym_eval quadDirichletW22 cubicDirichletW22 dirichletBC1_quadDirichletW22
      dirichletBC1_cubicDirichletW22,
    hasym_eval cubicDirichletW22 quadDirichletW22 dirichletBC1_cubicDirichletW22
      dirichletBC1_quadDirichletW22,
    inner_zero_advection_quad_cubic, inner_zero_advection_cubic_quad] at hasym_symm
  norm_num at hasym_symm

private lemma dirichletBC1_inv_Bd :
    Ring.inverse (dirichletBC1 * boundaryBd 0 1 1) = Matrix.of ![![1, 0], ![-1, 1]] := by
  let invM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]
  have hmul : invM * (dirichletBC1 * boundaryBd 0 1 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invM, dirichletBC1_apply, boundaryBd_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_four]
  have h := congrArg (fun M ↦ M * Ring.inverse (dirichletBC1 * boundaryBd 0 1 1)) hmul
  simpa [Matrix.mul_assoc, Ring.mul_inverse_cancel _ dirichletBC1_isUnit_BcBd] using h.symm

private lemma advection_fundamentalG1 (s η : ℝ) :
    fundamentalG1 (a := 0) (b := 1) dirichletBC1 s η = Matrix.of ![![η * (s - 1)]] := by
  rw [fundamentalG1_def, fundamentalBa_def, fundamentalBf_def, dirichletBC1_inv_Bd]
  ext i j; fin_cases i; fin_cases j
  simp [dirichletBC1_apply, boundaryRowSelA_apply, boundaryKernelCol_apply, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  ring

private lemma advection_fundamentalG2 (s η : ℝ) :
    fundamentalG2 (a := 0) (b := 1) dirichletBC1 s η = Matrix.of ![![s * (η - 1)]] := by
  rw [fundamentalG2_def, fundamentalBa_def, fundamentalBf_def, dirichletBC1_inv_Bd]
  ext i j; fin_cases i; fin_cases j
  simp [dirichletBC1_apply, boundaryRowSelA_apply, boundaryKernelCol_apply, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  ring

private lemma advection_fundamentalG3 (s η : ℝ) :
    fundamentalG3 (a := 0) (b := 1) dirichletBC1 s η = Matrix.of ![![η]] := by
  rw [fundamentalG3_def, fundamentalBb_def, fundamentalBf_def, dirichletBC1_inv_Bd]
  ext i j; fin_cases i; fin_cases j
  simp [dirichletBC1_apply, boundaryRowSelB_apply, boundaryKernelCol_apply, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]

private lemma advection_fundamentalG4 (s η : ℝ) :
    fundamentalG4 (a := 0) (b := 1) dirichletBC1 s η = Matrix.of ![![η - 1]] := by
  rw [fundamentalG4_def, fundamentalBb_def, fundamentalBf_def, dirichletBC1_inv_Bd]
  ext i j; fin_cases i; fin_cases j
  simp [dirichletBC1_apply, boundaryRowSelB_apply, boundaryKernelCol_apply, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]

private noncomputable def advectionGexp : PIParams 0 1 1 1 where
  P := 1
  Q1 := fun _ ↦ 0
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 0
  R1 := fun s η ↦ Matrix.of fun _ _ ↦ η * (s - 1)
  R2 := fun s η ↦ Matrix.of fun _ _ ↦ s * (η - 1)
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 := continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
  continuousOn_R2 := continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop

private noncomputable def advectionUexp : PIParams 0 1 1 1 where
  P := -1
  Q1 := fun _ ↦ 0
  Q2 := fun _ ↦ 0
  S := fun _ ↦ 1
  R1 := fun s η ↦ Matrix.of fun _ _ ↦ -(η * (s - 1)) + η
  R2 := fun s η ↦ Matrix.of fun _ _ ↦ -(s * (η - 1)) + (η - 1)
  continuousOn_Q1 := continuousOn_const
  continuousOn_Q2 := continuousOn_const
  continuousOn_S := continuousOn_const
  continuousOn_R1 := continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop
  continuousOn_R2 := continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop

private lemma advection_fundamentalState_eq :
    piOp zero_le_one (fundamentalStatePIParams 0 1 1 1 dirichletBC1) =
      piOp zero_le_one advectionGexp := by
  refine piOp_eq_of_eqOn zero_le_one (by simp [advectionGexp])
    (fun _ _ ↦ by simp [advectionGexp]) (fun _ _ ↦ by simp [advectionGexp])
    (fun _ _ ↦ by simp [advectionGexp]) (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · ext i j; fin_cases i; fin_cases j
    simpa [advectionGexp] using congrFun (congrFun (advection_fundamentalG1 s η) 0) 0
  · ext i j; fin_cases i; fin_cases j
    simpa [advectionGexp] using congrFun (congrFun (advection_fundamentalG2 s η) 0) 0

private lemma advection_coupledPIParams_eq :
    piOp zero_le_one erratumAdvectionSys.coupledPIParams = piOp zero_le_one advectionUexp := by
  have hA : erratumAdvectionSys.A = -1 := rfl
  have hB : erratumAdvectionSys.B = 0 := rfl
  have hC : erratumAdvectionSys.C = 0 := rfl
  have hA0 : erratumAdvectionSys.A0 = fun _ ↦ -1 := rfl
  have hA1 : erratumAdvectionSys.A1 = fun _ ↦ 1 := rfl
  have hA2 : erratumAdvectionSys.A2 = fun _ ↦ 1 := rfl
  have hB1 : erratumAdvectionSys.B1 = fun _ ↦ 0 := rfl
  have hC1 : erratumAdvectionSys.C1 = 0 := rfl
  have hCa : erratumAdvectionSys.Ca = fun _ ↦ 0 := rfl
  have hCb : erratumAdvectionSys.Cb = fun _ ↦ 0 := rfl
  have hBc : erratumAdvectionSys.Bc = dirichletBC1 := rfl
  have hker : ∀ s : ℝ, erratumAdvectionSys.boundaryOutputKernel s = 0 := fun s ↦ by
    rw [PdeOdeSystem.boundaryOutputKernel_def, hC1]; simp
  refine piOp_eq_of_eqOn zero_le_one ?_ (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
    (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
  · simp [hA, hB, hC, advectionUexp]
  · simp [hB, hCa, hCb, hker, advectionUexp]
  · simp [hB1, hC, advectionUexp]
  · simp [hA2, advectionUexp]
  · ext i j; fin_cases i; fin_cases j
    simp [hA0, hA1, hB1, hCa, hCb, hker, hBc, advection_fundamentalG1, advection_fundamentalG3,
      advectionUexp]
  · ext i j; fin_cases i; fin_cases j
    simp [hA0, hA1, hB1, hCa, hCb, hker, hBc, advection_fundamentalG2, advection_fundamentalG4,
      advectionUexp]

private lemma advection_integral_const_mul_id (c u v : ℝ) :
    (∫ x in u..v, c * x) = c * ((v ^ 2 - u ^ 2) / 2) := by
  rw [intervalIntegral.integral_const_mul, integral_id]

private lemma advection_integral_const_mul_sq (c u v : ℝ) :
    (∫ x in u..v, c * x ^ 2) = c * ((v ^ 3 - u ^ 3) / 3) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

private lemma advection_integral_xa_bx (a b u v : ℝ) :
    (∫ x in u..v, x * a * (b * x)) = a * b * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ x * a * (b * x)) = fun x ↦ (a * b) * x ^ 2 := by funext x; ring
  rw [h, advection_integral_const_mul_sq]

private lemma advection_integral_xa_xb (a b u v : ℝ) :
    (∫ x in u..v, x * a * (x * b)) = a * b * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ x * a * (x * b)) = fun x ↦ (a * b) * x ^ 2 := by funext x; ring
  rw [h, advection_integral_const_mul_sq]

private lemma advection_integral_ax_bx (a b u v : ℝ) :
    (∫ x in u..v, a * x * (b * x)) = a * b * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ a * x * (b * x)) = fun x ↦ (a * b) * x ^ 2 := by funext x; ring
  rw [h, advection_integral_const_mul_sq]

private lemma advection_integral_ax_xb (a b u v : ℝ) :
    (∫ x in u..v, a * x * (x * b)) = a * b * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ a * x * (x * b)) = fun x ↦ (a * b) * x ^ 2 := by funext x; ring
  rw [h, advection_integral_const_mul_sq]

private lemma advection_integral_xax (a u v : ℝ) :
    (∫ x in u..v, x * a * x) = a * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ x * a * x) = fun x ↦ a * x ^ 2 := by funext x; ring
  rw [h, advection_integral_const_mul_sq]

private lemma advection_integral_axx (a u v : ℝ) :
    (∫ x in u..v, a * x * x) = a * ((v ^ 3 - u ^ 3) / 3) := by
  have h : (fun x : ℝ ↦ a * x * x) = fun x ↦ a * x ^ 2 := by funext x; ring
  rw [h, advection_integral_const_mul_sq]

private def advectionZ1 (_s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

private def advectionZ2 (s η : ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if i.val = 0 then η
    else if i.val = 1 then η - 1
    else if i.val = 2 then (s - 1) * η
    else s * (η - 1)

private lemma continuousOn_advectionZ2 :
    ContinuousOn (Function.uncurry advectionZ2) (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun _ ↦ ?_
  fin_cases i <;> simp only [Function.uncurry, advectionZ2, Matrix.of_apply, one_ne_zero,
    OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;> fun_prop

private lemma advection_isPolynomialBasis (T : Matrix (GramIdx 1 1 4) (GramIdx 1 1 4) ℝ) :
    IsPolynomialBasis 0 2
      ({ T := T
         Z1 := advectionZ1
         Z2 := advectionZ2
         continuousOn_Z1 := continuousOn_const
         continuousOn_Z2 := continuousOn_advectionZ2 } : PositivityGramData 0 1 1 1 1 4) := by
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hX0 : X0.totalDegree ≤ 1 := by simp [X0, MvPolynomial.totalDegree_X]
  have hX1 : X1.totalDegree ≤ 1 := by simp [X1, MvPolynomial.totalDegree_X]
  refine (isPolynomialBasis_iff 0 2 _).mpr ⟨⟨Matrix.of fun _ _ ↦ (1 : Polynomial ℝ),
    fun i j ↦ by simp, ?_⟩,
    ⟨Matrix.of fun i _ ↦
      if i.val = 0 then X1
      else if i.val = 1 then X1 - 1
      else if i.val = 2 then (X0 - 1) * X1
      else X0 * (X1 - 1), fun i j ↦ ?_, ?_⟩⟩
  · funext s; ext i j; fin_cases i; fin_cases j; simp [advectionZ1]
  · have hdeg_sub : ∀ X : MvPolynomial (Fin 2) ℝ, X.totalDegree ≤ 1 →
        (X - 1).totalDegree ≤ 1 := fun X hX ↦ by
      have hd : (X - 1).totalDegree ≤
          max X.totalDegree (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree := by
        rw [sub_eq_add_neg, ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C]
        exact MvPolynomial.totalDegree_add _ _
      rw [MvPolynomial.totalDegree_C] at hd
      omega
    fin_cases i <;> fin_cases j
    · simp only [Matrix.of_apply, ↓reduceIte]; omega
    · simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte]; exact (hdeg_sub X1 hX1).trans (by omega)
    · simp only [Matrix.of_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      have hd1 := hdeg_sub X0 hX0
      have hd2 := MvPolynomial.totalDegree_mul (X0 - 1) X1
      omega
    · simp only [Matrix.of_apply, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      have hd1 := hdeg_sub X1 hX1
      have hd2 := MvPolynomial.totalDegree_mul X0 (X1 - 1)
      omega
  · funext s η; ext i j; fin_cases i <;> fin_cases j <;> simp [advectionZ2, X0, X1]

private noncomputable def advectionGramDerivT : Matrix (GramIdx 1 1 4) (GramIdx 1 1 4) ℝ :=
  Matrix.of fun i j ↦
    if i = gramBlk1 0 ∧ j = gramBlk1 0 then 3 / 2
    else if (i = gramBlk3 2 ∨ i = gramBlk4 3) ∧ (j = gramBlk3 2 ∨ j = gramBlk4 3) then 3 / 2
    else if (i = gramBlk3 0 ∨ i = gramBlk4 1) ∧ (j = gramBlk3 0 ∨ j = gramBlk4 1) then 2
    else 0

private noncomputable def advectionGramDerivData : PositivityGramData 0 1 1 1 1 4 where
  T := advectionGramDerivT
  Z1 := advectionZ1
  Z2 := advectionZ2
  continuousOn_Z1 := continuousOn_const
  continuousOn_Z2 := continuousOn_advectionZ2

private lemma advectionGramDerivT_posSemidef : advectionGramDerivT.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, advectionGramDerivT, Matrix.of_apply]
    aesop
  · have hquad : star x ⬝ᵥ advectionGramDerivT *ᵥ x =
        (3 / 2 : ℝ) * x (gramBlk1 0) ^ 2 +
          (3 / 2 : ℝ) * (x (gramBlk3 2) + x (gramBlk4 3)) ^ 2 +
          (2 : ℝ) * (x (gramBlk3 0) + x (gramBlk4 1)) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_four, advectionGramDerivT, Matrix.of_apply,
        gramBlk1_def, gramBlk3_def, gramBlk4_def]
      norm_num
      ring
    rw [hquad]
    positivity

private lemma advection_lmi_LHS_eval (s η : ℝ) :
    let K := identityPIParams 0 1 1 1
    let asymExp := piCompose 0 1 (piCompose 0 1 (piAdjoint advectionGexp) K) advectionUexp
    let gramExp := piCompose 0 1 (piAdjoint advectionGexp) advectionGexp
    let lhs := -(asymExp + piAdjoint asymExp) - (1 / 2 : ℝ) • gramExp
    lhs.P = Matrix.of ![![3 / 2]] ∧
      lhs.Q1 s = 0 ∧
      lhs.Q2 s = 0 ∧
      lhs.S s = 0 ∧
      lhs.R1 s η = Matrix.of
        ![![η * (η ^ 2 * s - η ^ 2 + s ^ 3 - 3 * s ^ 2 - 6 * s + 8) / 4]] ∧
      lhs.R2 s η = Matrix.of
        ![![s * (η ^ 3 - 3 * η ^ 2 + η * s ^ 2 - 6 * η - s ^ 2 + 8) / 4]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [advectionGexp, advectionUexp]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [advectionGexp, advectionUexp]
  · ext i j; fin_cases i; fin_cases j
    simp [advectionGexp, advectionUexp]
  · ext i j; fin_cases i; fin_cases j
    simp [advectionGexp, advectionUexp]
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_R1, PIParams.neg_R1, PIParams.add_R1, PIParams.smul_R1,
      piCompose_R1, piCompose_R2, piCompose_Q2, piCompose_S, piAdjoint_R1, piAdjoint_R2,
      piAdjoint_Q2, piAdjoint_S, identityPIParams_P, identityPIParams_Q1, identityPIParams_Q2,
      identityPIParams_S, identityPIParams_R1, identityPIParams_R2, advectionGexp, advectionUexp,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply, zero_mul, mul_zero, mul_one,
      add_zero, zero_add, matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg, pow_two,
        intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [advection_integral_const_mul_id, advection_integral_xa_bx, advection_integral_xa_xb,
      advection_integral_ax_bx, advection_integral_ax_xb, integral_id]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp only [PIParams.sub_R2, PIParams.neg_R2, PIParams.add_R2, PIParams.smul_R2,
      piCompose_R1, piCompose_R2, piCompose_Q2, piCompose_S, piAdjoint_R1, piAdjoint_R2,
      piAdjoint_Q2, piAdjoint_S, identityPIParams_P, identityPIParams_Q1, identityPIParams_Q2,
      identityPIParams_S, identityPIParams_R1, identityPIParams_R2, advectionGexp, advectionUexp,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.zero_apply, zero_mul, mul_zero, mul_one,
      add_zero, zero_add, matrixIntervalIntegral_apply, intervalIntegral.integral_zero]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg, pow_two,
        intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [advection_integral_const_mul_id, advection_integral_xa_bx, advection_integral_xa_xb,
      advection_integral_ax_bx, advection_integral_ax_xb, integral_id]
    ring

private lemma advection_lmi_RHS_eval (s η : ℝ) :
    let rhs := piOfGramData 0 1 advectionGramDerivData
    rhs.P = Matrix.of ![![3 / 2]] ∧
      rhs.Q1 s = 0 ∧
      rhs.Q2 s = 0 ∧
      rhs.S s = 0 ∧
      rhs.R1 s η = Matrix.of
        ![![η * (η ^ 2 * s - η ^ 2 + s ^ 3 - 3 * s ^ 2 - 6 * s + 8) / 4]] ∧
      rhs.R2 s η = Matrix.of
        ![![s * (η ^ 3 - 3 * η ^ 2 + η * s ^ 2 - 6 * η - s ^ 2 + 8) / 4]] := by
  have hT : advectionGramDerivData.T = advectionGramDerivT := rfl
  have hZ2 : advectionGramDerivData.Z2 = advectionZ2 := rfl
  have hQ1 : (piOfGramData 0 1 advectionGramDerivData).Q1 s = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [hT, advectionGramDerivT, matrixIntervalIntegral_apply, Matrix.mul_apply]
  have hq33 : ∀ θ : ℝ, ((advectionZ2 θ s)ᵀ * advectionGramDerivData.block gramBlk3 gramBlk3 *
      advectionZ2 θ η) 0 0 =
      (7 / 2 : ℝ) * s * η - 3 * s * η * θ + (3 / 2 : ℝ) * s * η * θ ^ 2 := fun θ ↦ by
    conv_lhs =>
      simp [hT, advectionGramDerivT, advectionZ2, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  have hq43 : ∀ θ : ℝ, ((advectionZ2 θ s)ᵀ * advectionGramDerivData.block gramBlk4 gramBlk3 *
      advectionZ2 θ η) 0 0 =
      2 * (s - 1) * η - (3 / 2 : ℝ) * (s - 1) * η * θ +
        (3 / 2 : ℝ) * (s - 1) * η * θ ^ 2 := fun θ ↦ by
    conv_lhs =>
      simp [hT, advectionGramDerivT, advectionZ2, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  have hq34 : ∀ θ : ℝ, ((advectionZ2 θ s)ᵀ * advectionGramDerivData.block gramBlk3 gramBlk4 *
      advectionZ2 θ η) 0 0 =
      2 * s * (η - 1) - (3 / 2 : ℝ) * s * (η - 1) * θ +
        (3 / 2 : ℝ) * s * (η - 1) * θ ^ 2 := fun θ ↦ by
    conv_lhs =>
      simp [hT, advectionGramDerivT, advectionZ2, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  have hq44 : ∀ θ : ℝ, ((advectionZ2 θ s)ᵀ * advectionGramDerivData.block gramBlk4 gramBlk4 *
      advectionZ2 θ η) 0 0 =
      2 * (s - 1) * (η - 1) + (3 / 2 : ℝ) * (s - 1) * (η - 1) * θ ^ 2 := fun θ ↦ by
    conv_lhs =>
      simp [hT, advectionGramDerivT, advectionZ2, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  refine ⟨?_, hQ1, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [hT, advectionGramDerivT]
  · rw [piOfGramData_Q2, hQ1]; simp
  · ext i j; fin_cases i; fin_cases j
    simp [hT, advectionGramDerivT, Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j
    simp only [piOfGramData_R1, hZ2, Matrix.add_apply, matrixIntervalIntegral_apply, Fin.zero_eta,
      hq33, hq43, hq44, Matrix.of_apply, Matrix.cons_val_zero]
    have hb23 : advectionGramDerivData.block gramBlk2 gramBlk3 = 0 := by
      ext a c; fin_cases a; fin_cases c <;> simp [hT, advectionGramDerivT]
    have hb42 : advectionGramDerivData.block gramBlk4 gramBlk2 = 0 := by
      ext a c; fin_cases a <;> fin_cases c <;> simp [hT, advectionGramDerivT]
    rw [hb23, hb42]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, zero_add]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [sub_eq_add_neg, intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    simp only [advection_integral_const_mul_id, integral_pow]
    ring
  · ext i j; fin_cases i; fin_cases j
    simp only [piOfGramData_R2, hZ2, Matrix.add_apply, matrixIntervalIntegral_apply, Fin.zero_eta,
      hq33, hq34, hq44, Matrix.of_apply, Matrix.cons_val_zero]
    have hb32 : advectionGramDerivData.block gramBlk3 gramBlk2 = 0 := by
      ext a c; fin_cases a <;> fin_cases c <;> simp [hT, advectionGramDerivT]
    have hb24 : advectionGramDerivData.block gramBlk2 gramBlk4 = 0 := by
      ext a c; fin_cases a; fin_cases c <;> simp [hT, advectionGramDerivT]
    rw [hb32, hb24]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, zero_add]
    simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
      [sub_eq_add_neg, intervalIntegral.integral_add, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    simp only [advection_integral_const_mul_id, integral_pow]
    ring

/-- On the exact same `erratumAdvectionSys` and `K = identityPIParams 0 1 1 1` with `ε = 1 / 2`
where literal Eq. (41) fails, the repaired Theorem 10 cone conditions hold in `\Phi_{0, 2}`. -/
theorem erratumAdvectionSys_repaired_inPositiveCone :
    Matrix.rank (Matrix.fromBlocks erratumAdvectionSys.L1 erratumAdvectionSys.L2
        erratumAdvectionSys.L3 erratumAdvectionSys.L4) = 2 ∧
      IsUnit (erratumAdvectionSys.Bc * boundaryBd 0 1 1) ∧
      InPositiveCone (a := (0 : ℝ)) (b := 1) zero_le_one 0 2
        (identityPIParams 0 1 1 1 - (1 / 2 : ℝ) • identityPIParams 0 1 1 1) ∧
      InPositiveCone (a := (0 : ℝ)) (b := 1) zero_le_one 0 2
        (lmiDerivPIParams erratumAdvectionSys (identityPIParams 0 1 1 1) (1 / 2)) := by
  refine ⟨rank_fromBlocks_one, dirichletBC1_isUnit_BcBd, ?_, ?_⟩
  · obtain ⟨r₁, r₂, G, hT, hpoly, hEq⟩ :=
      (inPositiveCone_def zero_le_one 0 0 (identityPIParams 0 1 1 1)).mp
        (identityPIParams_inPositiveCone zero_lt_one 1 1)
    let G' : PositivityGramData 0 1 1 1 r₁ r₂ :=
      { T := (1 / 2 : ℝ) • G.T
        Z1 := G.Z1
        Z2 := G.Z2
        continuousOn_Z1 := G.continuousOn_Z1
        continuousOn_Z2 := G.continuousOn_Z2 }
    have hT' : G'.T.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hT ⊢
      refine ⟨?_, fun v ↦ ?_⟩
      · calc G'.Tᴴ = ((1 / 2 : ℝ) • G.T)ᴴ := rfl
          _ = (1 / 2 : ℝ) • G.Tᴴ := by ext i j; simp
          _ = G'.T := by rw [hT.1]
      · change 0 ≤ star v ⬝ᵥ ((1 / 2 : ℝ) • G.T) *ᵥ v
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (by norm_num) (hT.2 v)
    refine (inPositiveCone_def zero_le_one 0 2 _).mpr ⟨r₁, r₂, G', hT', ?_, ?_⟩
    · obtain ⟨⟨Z1P, hZ1d, hZ1e⟩, ⟨Z2P, hZ2d, hZ2e⟩⟩ := (isPolynomialBasis_iff 0 0 G).mp hpoly
      exact (isPolynomialBasis_iff 0 2 G').mpr
        ⟨⟨Z1P, hZ1d, hZ1e⟩, ⟨Z2P, fun i j ↦ (hZ2d i j).trans (by omega), hZ2e⟩⟩
    · have hhalf : piOp zero_le_one (piOfGramData 0 1 G') =
          (1 / 2 : ℝ) • piOp zero_le_one (piOfGramData 0 1 G) := by
        have hblk : ∀ {p q : ℕ} (f : Fin p → GramIdx 1 r₁ r₂) (g : Fin q → GramIdx 1 r₁ r₂),
            G'.block f g = (1 / 2 : ℝ) • G.block f g := fun f g ↦ by
          ext i j; simp [PositivityGramData.block_apply, G']
        have hZ1 : G'.Z1 = G.Z1 := rfl
        have hZ2 : G'.Z2 = G.Z2 := rfl
        have hint_smul : ∀ u v (f : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
            matrixIntervalIntegral u v (fun θ ↦ (1 / 2 : ℝ) • f θ) =
              (1 / 2 : ℝ) • matrixIntervalIntegral u v f := fun u v f ↦ by
          ext i j; simp [matrixIntervalIntegral_apply]
        have hQ1 : ∀ s, (piOfGramData 0 1 G').Q1 s =
            ((1 / 2 : ℝ) • piOfGramData 0 1 G).Q1 s := fun s ↦ by
          simp only [PIParams.smul_Q1, piOfGramData_Q1, hblk, hZ1, hZ2, Matrix.smul_mul, hint_smul,
            smul_add]
        rw [← piOp_smul]
        refine piOp_eq_of_eqOn zero_le_one ?_ (fun s _ ↦ hQ1 s) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
          (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
        · rw [PIParams.smul_P, piOfGramData_P, piOfGramData_P, hblk, smul_comm]
        · simp only [PIParams.smul_Q2, piOfGramData_Q2]
          rw [hQ1 s, PIParams.smul_Q1, Matrix.transpose_smul]
        · simp only [PIParams.smul_S, piOfGramData_S, hblk, hZ1, Matrix.mul_smul, Matrix.smul_mul]
        · simp only [PIParams.smul_R1, piOfGramData_R1, hblk, hZ1, hZ2, Matrix.mul_smul,
            Matrix.smul_mul, hint_smul, smul_add]
        · simp only [PIParams.smul_R2, piOfGramData_R2, hblk, hZ1, hZ2, Matrix.mul_smul,
            Matrix.smul_mul, hint_smul, smul_add]
      rw [hhalf, ← hEq, piOp_sub, piOp_smul]
      ext x; simp; module
  · refine (inPositiveCone_def zero_le_one 0 2 _).mpr
      ⟨1, 4, advectionGramDerivData, advectionGramDerivT_posSemidef,
        advection_isPolynomialBasis _, ?_⟩
    rw [piOp_lmiDerivPIParams_eq_of_eq zero_le_one erratumAdvectionSys
      (identityPIParams 0 1 1 1) (1 / 2) advection_fundamentalState_eq
      advection_coupledPIParams_eq]
    refine piOp_eq_of_eqOn zero_le_one ?_ (fun s _ ↦ ?_) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
      (fun s _ η _ ↦ ?_) (fun s _ η _ ↦ ?_)
    · exact (advection_lmi_LHS_eval 0 0).1.trans (advection_lmi_RHS_eval 0 0).1.symm
    · exact (advection_lmi_LHS_eval s 0).2.1.trans (advection_lmi_RHS_eval s 0).2.1.symm
    · exact (advection_lmi_LHS_eval s 0).2.2.1.trans (advection_lmi_RHS_eval s 0).2.2.1.symm
    · exact (advection_lmi_LHS_eval s 0).2.2.2.1.trans (advection_lmi_RHS_eval s 0).2.2.2.1.symm
    · exact (advection_lmi_LHS_eval s η).2.2.2.2.1.trans (advection_lmi_RHS_eval s η).2.2.2.2.1.symm
    · exact (advection_lmi_LHS_eval s η).2.2.2.2.2.trans (advection_lmi_RHS_eval s η).2.2.2.2.2.symm

end

end Papers.arxiv_1812_07186
