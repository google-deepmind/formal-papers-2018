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

public import PaperLib.Probability.RoughPath.GaussianAreaMoments
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.GarsiaRodemichRumsey
public import Papers.arxiv_1803_11039.ItoRoughPath
public import Papers.arxiv_1803_11039.SamplePathRegularity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Garsia–Rodemich–Rumsey Recall, On-Diagonal Lévy Area Asymptotics, and Four-Term Bridge

Formalizes from Section 3 of Zhongmin Qian and Xingcheng Xu (*"Lévy Area Analysis and Parameter
Estimation for fOU Processes via Non-Geometric Rough Path Theory"*, `arXiv:1803.11039v3`) under
standard Lean axioms: (1) `garsia_rodemich_rumsey` (Lemma 3.5, Sec. 3.1.2,
`fOU_ActaMS.tex:652–667`); (2) Lemma 3.11
(Sec. 3.2, `fOU_ActaMS.tex:1033–1065`); (3) the four-term stationary-to-one-sided
asymptotic bridge (Sec. 3.2, `fOU_ActaMS.tex:1155–1207`).

-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory RoughPath Set
open scoped ENNReal NNReal Real Topology

section FrobeniusHelpers

open scoped Matrix.Norms.Frobenius

private noncomputable local instance instFrobENormedAddCommMonoid {d : ℕ} :
    ENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  @NormedAddCommGroup.toENormedAddCommMonoid _ Matrix.frobeniusNormedAddCommGroup

private noncomputable local instance (priority := low) instFrobContinuousENorm {d : ℕ} :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  (instFrobENormedAddCommMonoid (d := d)).toContinuousENorm

private noncomputable local instance instFrobCompleteSpace {d : ℕ} :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))

private noncomputable def matEntryCLM' {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma intervalIntegral_matrix_apply' {d : ℕ} {a b : ℝ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℝ} (hf : IntervalIntegrable f volume a b) (i j : Fin d) :
    (∫ r in a..b, f r) i j = ∫ r in a..b, f r i j :=
  ((matEntryCLM' i j).intervalIntegral_comp_comm hf).symm

private lemma exp_smul_diagonal' {d : ℕ} (lam : Fin d → ℝ) (r : ℝ) :
    NormedSpace.exp (r • Matrix.diagonal lam) = Matrix.diagonal (fun i ↦ Real.exp (r * lam i)) := by
  have hd : r • Matrix.diagonal lam = Matrix.diagonal (fun i ↦ r * lam i) := by
    ext i j; simp [Matrix.diagonal_apply, mul_ite]
  rw [hd, Matrix.exp_diagonal]; simp [Pi.exp_def, Real.exp_eq_exp_ℝ]

private lemma ae_fouStationaryCont_eq_fouProcess_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : Γ.PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, ∀ u : ℝ, 0 ≤ u → fouStationaryCont hB Γ hΓ σ u ω =
      fouProcess Γ (σ • 1) (fouStationaryCont hB Γ hΓ σ 0 ω) (fun r _ ↦ B r ω) u () := by
  filter_upwards [ae_fouStationaryCont_eq hB Γ hΓ σ,
    hB.ae_integrableOn_fouStationary_Iic hΓ σ] with ω hstat hint u hu
  have hint0 : IntegrableOn (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * (σ • 1)).mulVec (B s ω))
      (Iic 0) :=
    (hint 0).congr_fun (fun s _ ↦ by dsimp only; simp only [zero_sub, neg_neg]) measurableSet_Iic
  rw [hstat u, hstat 0]
  exact fouStationary_eq_fouProcess_of_nonneg Γ (σ • 1) (hB.continuous_paths ω)
    (hB.eval_zero ω) hint0 hu

private lemma fouRoughIntegralX_zero_sub_diag_entry {d : ℕ} (lam : Fin d → ℝ) (σ : ℝ)
    (xbar0 : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (i j : Fin d) :
    let xp : ℝ → Fin d → ℝ :=
      fun u ↦ fouProcess (Matrix.diagonal lam) (σ • 1) xbar0 (fun r _ ↦ b r) u ()
    (fouRoughIntegralX
        (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 (fun u _ ↦ b u) r ())
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) 0 b 𝔹) 0 t -
      fouRoughIntegralX (fun r ↦ xp r)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) xbar0 b 𝔹) 0 t) i j =
      (∫ u in (0 : ℝ)..t, xp u i * ((lam j * xbar0 j) * Real.exp (-lam j * u))) -
        (Real.exp (-lam i * t) * xbar0 i * xp t j - xbar0 i * xbar0 j +
          ∫ u in (0 : ℝ)..t, xp u j * ((lam i * xbar0 i) * Real.exp (-lam i * u))) -
        ∫ u in (0 : ℝ)..t, (xbar0 i * (lam j * xbar0 j)) * Real.exp (-(lam i + lam j) * u) := by
  intro xp
  let Γ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  let e : ℝ → Fin d → ℝ := fun u ↦ (NormedSpace.exp (-u • Γ)).mulVec xbar0
  have he_eq (u : ℝ) (k : Fin d) : e u k = Real.exp (-lam k * u) * xbar0 k := by
    dsimp only [e, Γ]; rw [exp_smul_diagonal', Matrix.mulVec_diagonal]; ring_nf
  have hΓe_eq (u : ℝ) (k : Fin d) : Γ.mulVec (e u) k = lam k * Real.exp (-lam k * u) * xbar0 k := by
    simp only [Γ, Matrix.mulVec_diagonal, he_eq u k]; ring
  have hxp_cont : Continuous xp := continuous_fouProcess Γ (σ • 1) xbar0 hb
  have he_cont : Continuous e := continuous_pi fun k ↦ by simp_rw [he_eq _ k]; fun_prop
  have hΓe_cont : Continuous (fun u ↦ Γ.mulVec (e u)) :=
    (Matrix.mulVecLin Γ).toContinuousLinearMap.continuous.comp he_cont
  have intOuter (f g : ℝ → Fin d → ℝ) (hf : Continuous f) (hg : Continuous g) :
      IntervalIntegrable (fun u ↦ matrixOuterProd (Fin d) (f u) (g u)) volume 0 t :=
    ((matrixOuterProdCLM d).continuous₂.comp (hf.prodMk hg)).intervalIntegrable 0 t
  have h4 := fouRoughIntegralX_zero_eq_stationary_four_terms Γ (σ • 1) xbar0 hb hb0 𝔹 t
  have h4' : fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) 0 (fun u _ ↦ b u) r ())
        (fouStepTwo Γ (σ • 1) 0 b 𝔹) 0 t -
      fouRoughIntegralX (fun r ↦ xp r) (fouStepTwo Γ (σ • 1) xbar0 b 𝔹) 0 t =
      (∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (xp u) (Γ.mulVec (e u))) -
        (matrixOuterProd (Fin d) (e t) (xp t) - matrixOuterProd (Fin d) xbar0 xbar0 +
          ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (Γ.mulVec (e u)) (xp u)) -
        ∫ u in (0 : ℝ)..t, matrixOuterProd (Fin d) (e u) (Γ.mulVec (e u)) := by rw [h4]; abel
  have hij := congrFun (congrFun h4' i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, matrixOuterProd_apply] at hij
  rw [intervalIntegral_matrix_apply' (intOuter _ _ hxp_cont hΓe_cont) i j,
    intervalIntegral_matrix_apply' (intOuter _ _ hΓe_cont hxp_cont) i j,
    intervalIntegral_matrix_apply' (intOuter _ _ he_cont hΓe_cont) i j] at hij
  rw [Matrix.sub_apply, hij, he_eq t i]
  congr 1
  · congr 1
    · exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [matrixOuterProd_apply, hΓe_eq]; ring
    · congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [matrixOuterProd_apply, hΓe_eq]; ring
  · exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [matrixOuterProd_apply, he_eq, hΓe_eq,
        show -(lam i + lam j) * u = -lam i * u + -lam j * u by ring, Real.exp_add]; ring

end FrobeniusHelpers

/-! ### 1. Garsia–Rodemich–Rumsey Inequality Recall (Section 3.1.2) -/

section GarsiaRodemichRumseyRecall

/-- **Garsia–Rodemich–Rumsey inequality** (`arXiv:1803.11039v3`, Lemma 3.5, Section 3.1.2,
`fOU_ActaMS.tex:652–667`). -/
theorem garsia_rodemich_rumsey {E : Type*} [SeminormedAddCommGroup E] {Ψ p : ℝ → ℝ}
    (hΨ : IsGarsiaGauge Ψ) (hp : IsGarsiaModulus p) {φ : ℝ → E} {T B : ℝ}
    (hφ : ContinuousOn φ (Icc 0 T))
    (hIntLHS : IntegrableOn (fun z : ℝ × ℝ ↦ Ψ (‖φ z.1 - φ z.2‖ / p |z.1 - z.2|))
      (Icc 0 T ×ˢ Icc 0 T))
    (hBound : ∫ t in Icc 0 T, ∫ s in Icc 0 T, Ψ (‖φ t - φ s‖ / p |t - s|) ≤ B)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hIntRHS : IntegrableOn (fun u ↦ garsiaInv Ψ (4 * B / u ^ 2)) (Ioc 0 |t - s|)
      (garsiaStieltjes p hp).measure) :
    ‖φ t - φ s‖ ≤
      8 * ∫ u in Ioc 0 |t - s|, garsiaInv Ψ (4 * B / u ^ 2) ∂(garsiaStieltjes p hp).measure := by
  have hB : 0 ≤ B := le_trans (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      hΨ.apply_nonneg (div_nonneg (norm_nonneg _) (hp.apply_nonneg (abs_nonneg _)))) hBound
  exact garsia_rodemich_rumsey_stieltjes hΨ hp hB hφ hIntLHS hBound
    ⟨hs0, hst.trans htT⟩ ⟨hs0.trans hst, htT⟩ hIntRHS

end GarsiaRodemichRumseyRecall

/-! ### 2. Lemma 3.11: On-Diagonal Identities and Asymptotics -/

section OnDiagonal

/-- Exact diagonal entry of `fouStepTwo Γ S x₀ b 𝔹 (s, t)` for any geometric lift `𝔹` of `b`. -/
theorem fouStepTwo_diag {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} {s t : ℝ}
    (hgeom : 𝔹 (s, t) + (𝔹 (s, t))ᵀ = matrixOuterProd (Fin d) (b t - b s) (b t - b s))
    (i : Fin d) :
    fouStepTwo Γ S x₀ b 𝔹 (s, t) i i = (1 / 2 : ℝ) *
      (fouProcess Γ S x₀ (fun u _ ↦ b u) t () i -
        fouProcess Γ S x₀ (fun u _ ↦ b u) s () i) ^ 2 := by
  have h := congrFun (congrFun (fouStepTwo_add_transpose Γ S x₀ hb hgeom) i) i
  simp only [Matrix.add_apply, Matrix.transpose_apply, matrixOuterProd_apply, Pi.sub_apply] at h
  linarith [sq (fouProcess Γ S x₀ (fun u _ ↦ b u) t () i -
    fouProcess Γ S x₀ (fun u _ ↦ b u) s () i)]

/-- On-diagonal rough integral identity for general matrices `Γ, S`. -/
theorem fouRoughIntegralX_fouStepTwo_diag_of_matrix {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b)
    {𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} {s t : ℝ}
    (hgeom : 𝔹 (s, t) + (𝔹 (s, t))ᵀ = matrixOuterProd (Fin d) (b t - b s) (b t - b s))
    (i : Fin d) :
    fouRoughIntegralX (fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ S x₀ b 𝔹) s t i i = (1 / 2 : ℝ) *
      (fouProcess Γ S x₀ (fun u _ ↦ b u) t () i ^ 2 -
        fouProcess Γ S x₀ (fun u _ ↦ b u) s () i ^ 2) := by
  rw [fouRoughIntegralX_apply, Matrix.add_apply, matrixOuterProd_apply, Pi.sub_apply,
    fouStepTwo_diag Γ S x₀ hb hgeom i]
  ring

/-- **On-diagonal identity for `fouStepTwo` with `S = σ • 1`** (`arXiv:1803.11039v3`, Sec. 3.2). -/
theorem fouRoughIntegralX_fouStepTwo_diag {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x₀ : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hgeom : ∀ s t : ℝ, 𝔹 (s, t) + (𝔹 (s, t))ᵀ = matrixOuterProd (Fin d) (b t - b s) (b t - b s))
    (s t : ℝ) (i : Fin d) :
    fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) r ())
        (fouStepTwo Γ (σ • 1) x₀ b 𝔹) s t i i = (1 / 2 : ℝ) *
      (fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) t () i ^ 2 -
        fouProcess Γ (σ • 1) x₀ (fun u _ ↦ b u) s () i ^ 2) :=
  fouRoughIntegralX_fouStepTwo_diag_of_matrix Γ (σ • 1) x₀ hb (hgeom s t) i

private lemma tendsto_inv_mul_half_sq_sub_of_rpow_neg_quarter {Y : ℝ → ℝ}
    (hY : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) * |Y t|) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 / 2 : ℝ) * (Y t ^ 2 - Y 0 ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) *
      (t ^ (-(1 / 2 : ℝ)) * (t ^ (-(1 / 4 : ℝ)) * |Y t|) ^ 2 - t⁻¹ * Y 0 ^ 2)) atTop
      (𝓝 ((1 / 2 : ℝ) * (0 * 0 ^ 2 - 0 * Y 0 ^ 2))) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul (hY.pow 2)).sub
      (tendsto_inv_atTop_zero.mul_const (Y 0 ^ 2)) |>.const_mul (1 / 2 : ℝ)
  rw [sq, zero_mul, zero_mul, sub_zero, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [mul_pow, sq_abs, ← Real.rpow_natCast (t ^ (-(1 / 4 : ℝ))) 2, Nat.cast_ofNat,
    ← Real.rpow_mul ht.le, ← mul_assoc, ← Real.rpow_add ht,
    show -(1 / 2 : ℝ) + -(1 / 4 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  ring

/-- **Stationary on-diagonal asymptotic** (`arXiv:1803.11039v3`, Section 3.2, Lemma 3.11). -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_stationary_diag {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) (hΓ : (Matrix.diagonal lam).PosDef)
    (σ : ℝ) (i : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ * fouRoughIntegralX
      (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
      (fouStepTwo (Matrix.diagonal lam) (σ • 1)
        (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω)) 0 t i i)
      atTop (𝓝 0) := by
  let Γ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  filter_upwards [ae_fouStationaryCont_eq_fouProcess_of_nonneg hB Γ hΓ σ,
    ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ,
    tendsto_rpow_neg_mul_abs_fouStationary1DCont hH0 hH1 (hB.coord i) σ (hlam i)
      (by norm_num : (0 : ℝ) < 1 / 4)] with ω hproc hdiag hlim
  have hlim_stat : Tendsto (fun t : ℝ ↦
      t ^ (-(1 / 4 : ℝ)) * |fouStationaryCont hB Γ hΓ σ t ω i|) atTop (𝓝 0) :=
    hlim.congr fun t ↦ by rw [hdiag t i]
  refine (tendsto_inv_mul_half_sq_sub_of_rpow_neg_quarter hlim_stat).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hdiag_id := fouRoughIntegralX_fouStepTwo_diag Γ σ
    (fouStationaryCont hB Γ hΓ σ 0 ω) (hB.continuous_paths ω) (𝔹 · ω)
    (fun s r ↦ h𝔹.isGeometric ω s r) 0 t i
  have hri : fouRoughIntegralX (fun r ↦ fouStationaryCont hB Γ hΓ σ r ω)
      (fouStepTwo Γ (σ • 1) (fouStationaryCont hB Γ hΓ σ 0 ω) (B · ω) (𝔹 · ω)) 0 t =
      fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1)
          (fouStationaryCont hB Γ hΓ σ 0 ω) (fun u _ ↦ B u ω) r ())
        (fouStepTwo Γ (σ • 1) (fouStationaryCont hB Γ hΓ σ 0 ω) (B · ω) (𝔹 · ω)) 0 t := by
    rw [fouRoughIntegralX_apply, fouRoughIntegralX_apply, ← hproc 0 le_rfl, ← hproc t ht]
  rw [hri, hdiag_id, ← hproc 0 le_rfl, ← hproc t ht]

/-- **Lemma 3.11 (one-sided fOU with arbitrary `x₀`)**:
`t⁻¹ * A_{ii}(t) → 0` `P`-almost surely as `t → ∞` across `0 < H ≤ 1 / 2`. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_diag {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) (σ : ℝ) (x₀ : Fin d → ℝ) (i : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
      t⁻¹ * fouRoughIntegralX (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) x₀ B r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) x₀ (B · ω) (𝔹 · ω)) 0 t i i)
      atTop (𝓝 0) := by
  filter_upwards [tendsto_rpow_neg_mul_abs_fouOneSided1D hH0 hH1 (hB.coord i) σ (hlam i)
    (x₀ i) (by norm_num : (0 : ℝ) < 1 / 4)] with ω hlim
  have hlim_proc : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) *
      |fouProcess (Matrix.diagonal lam) (σ • 1) x₀ B t ω i|) atTop (𝓝 0) :=
    hlim.congr fun t ↦ by rw [fouProcess_diagonal_apply lam σ x₀ (hB.continuous_paths ω) t i]
  refine (tendsto_inv_mul_half_sq_sub_of_rpow_neg_quarter hlim_proc).congr fun t ↦ ?_
  congr 1
  exact (fouRoughIntegralX_fouStepTwo_diag (Matrix.diagonal lam) σ x₀
    (hB.continuous_paths ω) (𝔹 · ω) (fun s r ↦ h𝔹.isGeometric ω s r) 0 t i).symm

/-- **Lemma 3.11 (`x₀ = 0` specialization)**:
`t⁻¹ * A_{ii}(t) → 0` `P`-almost surely as `t → ∞` for zero-initialized one-sided fOU. -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_zero_diag {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) (σ : ℝ) (i : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦
      t⁻¹ * fouRoughIntegralX (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 B r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) 0 (B · ω) (𝔹 · ω)) 0 t i i)
      atTop (𝓝 0) :=
  ae_tendsto_inv_smul_fouRoughIntegralX_diag hH0 hH1 hB h𝔹 hlam σ 0 i

end OnDiagonal

/-! ### 3. Four-Term Stationary-to-One-Sided Asymptotic Bridge (Section 3.2,
`fOU_ActaMS.tex:1155–1207`) -/

section FourTermBridge

private lemma integrableOn_exp_neg_mul_add_rpow {c M : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u) * (M + u ^ (1 / 4 : ℝ))) (Ioi 0) := by
  have hexp := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul M
  have hrpow : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u) * u ^ (1 / 4 : ℝ)) (Ioi 0) :=
    IntegrableOn.congr_fun
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 4) hc)
      (fun u _ ↦ by rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num, mul_comm, neg_mul])
      measurableSet_Ioi
  exact IntegrableOn.congr_fun (hexp.add hrpow)
    (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma tendsto_inv_mul_intervalIntegral_bounded {f dom : ℝ → ℝ} (hf : Continuous f)
    (hdom_int : IntegrableOn dom (Ioi 0)) (hdom_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ dom u)
    (hf_le : ∀ u ∈ Ioi (0 : ℝ), |f u| ≤ dom u) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (∫ u in Ioi (0 : ℝ), dom u))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
  calc |∫ u in (0 : ℝ)..t, f u|
      ≤ ∫ u in (0 : ℝ)..t, |f u| := intervalIntegral.abs_integral_le_integral_abs ht.le
    _ = ∫ u in Ioc (0 : ℝ) t, |f u| := intervalIntegral.integral_of_le ht.le
    _ ≤ ∫ u in Ioc (0 : ℝ) t, dom u :=
        setIntegral_mono_on (hf.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (hdom_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ hf_le u hu.1
    _ ≤ ∫ u in Ioi (0 : ℝ), dom u :=
        setIntegral_mono_set hdom_int ((ae_restrict_mem measurableSet_Ioi).mono hdom_nn)
          (Eventually.of_forall fun _ hu ↦ Ioc_subset_Ioi_self hu)

private lemma exists_rpow_quarter_bound_of_tendsto {Y : ℝ → ℝ} (hY_cont : Continuous Y)
    (hlim : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) * |Y t|) atTop (𝓝 0)) :
    ∃ M ≥ 0, ∀ u : ℝ, 0 ≤ u → |Y u| ≤ M + u ^ (1 / 4 : ℝ) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY_cont.abs.continuousOn (s := Icc 0 (max R 1)))
  refine ⟨max M₀ 0, le_max_right _ _, fun u hu ↦ ?_⟩
  rcases le_or_gt u (max R 1) with huR | huR
  · have h1 := hM₀ u ⟨hu, huR⟩; rw [Real.norm_of_nonneg (abs_nonneg _)] at h1
    exact h1.trans (le_add_of_le_of_nonneg (le_max_left M₀ 0) (Real.rpow_nonneg hu _))
  · have hu1 : 0 < u := lt_of_lt_of_le (by positivity) huR.le
    have hmul := (mul_lt_mul_of_pos_left (hR u (le_trans (le_max_left R 1) huR.le))
      (Real.rpow_pos_of_pos hu1 (1 / 4))).le
    rw [← mul_assoc, ← Real.rpow_add hu1, add_neg_cancel, Real.rpow_zero, one_mul, mul_one] at hmul
    exact hmul.trans (le_add_of_nonneg_left (le_max_right _ _))

private lemma tendsto_inv_mul_integral_mul_exp_bounded {g : ℝ → ℝ} (hg : Continuous g)
    {M c : ℝ} (hM0 : 0 ≤ M) (hc : 0 < c) (a : ℝ)
    (hg_bd : ∀ u : ℝ, 0 ≤ u → |g u| ≤ M + u ^ (1 / 4 : ℝ)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t, g u * (a * Real.exp (-c * u))) atTop (𝓝 0) :=
  tendsto_inv_mul_intervalIntegral_bounded
    (hg.mul (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
    ((integrableOn_exp_neg_mul_add_rpow hc).const_mul |a|)
    (fun u hu ↦ mul_nonneg (abs_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (add_nonneg hM0 (Real.rpow_nonneg hu.out.le _))))
    (fun u hu ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |g u|, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hg_bd u hu.out.le) (Real.exp_pos _).le) (abs_nonneg _))

private lemma tendsto_inv_smul_fouRoughIntegralX_zero_sub_diag_of_bound {d : ℕ}
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) (σ : ℝ) (xbar0 : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hbound : ∀ k : Fin d, ∃ M ≥ 0, ∀ u : ℝ, 0 ≤ u →
      |fouProcess (Matrix.diagonal lam) (σ • 1) xbar0 (fun r _ ↦ b r) u () k| ≤
        M + u ^ (1 / 4 : ℝ)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (
      fouRoughIntegralX
        (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 (fun u _ ↦ b u) r ())
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) 0 b 𝔹) 0 t -
      fouRoughIntegralX
        (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) xbar0 (fun u _ ↦ b u) r ())
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) xbar0 b 𝔹) 0 t))
      atTop (𝓝 0) := by
  let xp : ℝ → Fin d → ℝ :=
    fun u ↦ fouProcess (Matrix.diagonal lam) (σ • 1) xbar0 (fun r _ ↦ b r) u ()
  have hxp_cont : Continuous xp := continuous_fouProcess (Matrix.diagonal lam) (σ • 1) xbar0 hb
  have hentry : ∀ i j : Fin d, Tendsto (fun t : ℝ ↦ (t⁻¹ • (
      fouRoughIntegralX
        (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 (fun u _ ↦ b u) r ())
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) 0 b 𝔹) 0 t -
      fouRoughIntegralX
        (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) xbar0 (fun u _ ↦ b u) r ())
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) xbar0 b 𝔹) 0 t)) i j) atTop (𝓝 0) := by
    intro i j
    obtain ⟨_, hMi0, hMi⟩ := hbound i
    obtain ⟨Mj, hMj0, hMj⟩ := hbound j
    have hT1 : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t,
        xp u i * ((lam j * xbar0 j) * Real.exp (-lam j * u))) atTop (𝓝 0) :=
      tendsto_inv_mul_integral_mul_exp_bounded ((continuous_apply i).comp hxp_cont)
        hMi0 (hlam j) (lam j * xbar0 j) hMi
    have hT2 : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t,
        xp u j * ((lam i * xbar0 i) * Real.exp (-lam i * u))) atTop (𝓝 0) :=
      tendsto_inv_mul_integral_mul_exp_bounded ((continuous_apply j).comp hxp_cont)
        hMj0 (hlam i) (lam i * xbar0 i) hMj
    have hT3 : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ u in (0 : ℝ)..t,
        (xbar0 i * (lam j * xbar0 j)) * Real.exp (-(lam i + lam j) * u)) atTop (𝓝 0) :=
      tendsto_inv_mul_intervalIntegral_bounded (by fun_prop)
        ((integrableOn_exp_mul_Ioi (by linarith [hlam i, hlam j] : -(lam i +
          lam j) < 0) 0).const_mul
          |xbar0 i * (lam j * xbar0 j)|)
        (fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        (fun _ _ ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)])
    have hTB : Tendsto (fun t : ℝ ↦
        t⁻¹ * (Real.exp (-lam i * t) * xbar0 i * xp t j - xbar0 i * xbar0 j)) atTop (𝓝 0) := by
      have hlim_dom : Tendsto (fun t : ℝ ↦ |xbar0 i| * (Mj * t⁻¹ + t ^ (-(3 / 4 : ℝ))) +
          |xbar0 i * xbar0 j| * t⁻¹) atTop (𝓝 0) := by
        simpa using (((tendsto_inv_atTop_zero.const_mul Mj).add
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4))).const_mul |xbar0 i|).add
          (tendsto_inv_atTop_zero.const_mul |xbar0 i * xbar0 j|)
      refine squeeze_zero_norm' ?_ hlim_dom
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
      have het : |Real.exp (-lam i * t) * xbar0 i| ≤ |xbar0 i| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hlam i]))
      have hmul_et : |Real.exp (-lam i * t) * xbar0 i * xp t j| ≤
          |xbar0 i| * (Mj + t ^ (1 / 4 : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul het (hMj t ht.le) (abs_nonneg _) (abs_nonneg _)
      have hpow : t⁻¹ * t ^ (1 / 4 : ℝ) = t ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
      refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hmul_et le_rfl))
        (inv_nonneg.mpr ht.le)).trans_eq ?_
      rw [show t⁻¹ * (|xbar0 i| * (Mj + t ^ (1 / 4 : ℝ)) + |xbar0 i * xbar0 j|) =
        |xbar0 i| * (Mj * t⁻¹ + t⁻¹ * t ^ (1 / 4 : ℝ)) + |xbar0 i * xbar0 j| * t⁻¹ by ring, hpow]
    have hcomb := (hT1.sub (hTB.add hT2)).sub hT3
    rw [add_zero, sub_zero, sub_zero] at hcomb
    refine hcomb.congr fun t ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul,
      fouRoughIntegralX_zero_sub_diag_entry lam σ xbar0 hb hb0 𝔹 t i j]; ring
  exact ((continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)).tendsto
    (fun _ _ ↦ (0 : ℝ))).comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j)

/-- **Four-term stationary-to-zero rough integral asymptotic bridge** (`arXiv:1803.11039v3`,
Section 3.2, `fOU_ActaMS.tex:1155–1207`). -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_zero_sub_stationary {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    (𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • (
      fouRoughIntegralX (fun r ↦ fouProcess (Matrix.diagonal lam) (σ • 1) 0 B r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1) 0 (B · ω) (𝔹 · ω)) 0 t -
      fouRoughIntegralX (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω)
        (fouStepTwo (Matrix.diagonal lam) (σ • 1)
          (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (B · ω) (𝔹 · ω)) 0 t))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Γ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  have hlim_all : ∀ᵐ ω ∂P, ∀ k : Fin d, Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) *
      |fouStationary1DCont (hB.coord k) σ (hlam k) t ω|) atTop (𝓝 0) :=
    ae_all_iff.mpr fun k ↦
      tendsto_rpow_neg_mul_abs_fouStationary1DCont hH0 hH1 (hB.coord k) σ (hlam k)
        (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [ae_fouStationaryCont_eq_fouProcess_of_nonneg hB Γ hΓ σ,
    ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ, hlim_all] with ω hproc hdiag hlim
  have hbd : ∀ k : Fin d, ∃ M ≥ 0, ∀ u : ℝ, 0 ≤ u →
      |fouProcess Γ (σ • 1) (fouStationaryCont hB Γ hΓ σ 0 ω) (fun r _ ↦ B r ω) u () k| ≤
        M + u ^ (1 / 4 : ℝ) := fun k ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_rpow_quarter_bound_of_tendsto
      (continuous_fouStationary1DCont (hB.coord k) σ (hlam k) ω) (hlim k)
    exact ⟨M, hM0, fun u hu ↦ by rw [← hproc u hu, hdiag u k]; exact hM u hu⟩
  refine (tendsto_inv_smul_fouRoughIntegralX_zero_sub_diag_of_bound hlam σ
    (fouStationaryCont hB Γ hΓ σ 0 ω) (hB.continuous_paths ω) (hB.eval_zero ω)
    (𝔹 · ω) hbd).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  congr 1; congr 1
  rw [fouRoughIntegralX_apply, fouRoughIntegralX_apply, ← hproc 0 le_rfl, ← hproc t ht]

/-- **General-drift, arbitrary-initial-state asymptotic bridge** (`0 < H ≤ 1 / 2`, `Γ.PosDef`). -/
theorem ae_tendsto_inv_smul_fouRoughIntegralX_sub_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (σ : ℝ) (x₀ : Fin d → ℝ) (𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ t⁻¹ • (
      fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω)
        (fouStepTwo Γ (σ • 1) x₀ (B · ω) (𝔹 · ω)) 0 t -
      fouRoughIntegralX (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω)
        (fouStepTwo Γ (σ • 1) 0 (B · ω) (𝔹 · ω)) 0 t))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let B' : ℝ → Ω → (Fin d → ℝ) := fun s ω ↦ U.mulVec (B s ω)
  let 𝔹' : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ := fun pq ω ↦ U * 𝔹 pq ω * Uᵀ
  have hB' : IsMultiDimTwoSidedFBM d H B' P := hB.mulVec_orthogonal hU
  let y₀ : Fin d → ℝ := U.mulVec x₀
  have hlim_all : ∀ᵐ ω ∂P, ∀ k : Fin d, Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) *
      |fouOneSided1D σ (lam k) (y₀ k) (fun r ω' ↦ B' r ω' k) t ω|) atTop (𝓝 0) :=
    ae_all_iff.mpr fun k ↦
      tendsto_rpow_neg_mul_abs_fouOneSided1D hH0 hH1 (hB'.coord k) σ (hlam k) (y₀ k)
        (by norm_num : (0 : ℝ) < 1 / 4)
  have hconj_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ Uᵀ * A * U) :=
    continuous_matrix fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun q _ ↦ (continuous_finsetSum _ fun p _ ↦
        continuous_const.mul ((continuous_apply q).comp (continuous_apply p))).mul continuous_const
  filter_upwards [hlim_all] with ω hlim
  have hbd : ∀ k : Fin d, ∃ M ≥ 0, ∀ u : ℝ, 0 ≤ u →
      |fouProcess (Matrix.diagonal lam) (σ • 1) y₀ (fun r _ ↦ B' r ω) u () k| ≤
        M + u ^ (1 / 4 : ℝ) := fun k ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_rpow_quarter_bound_of_tendsto
      (continuous_fouOneSided1D (hB'.coord k) σ (lam k) (y₀ k) ω) (hlim k)
    refine ⟨M, hM0, fun u hu ↦ ?_⟩
    change |fouProcess (Matrix.diagonal lam) (σ • 1) y₀ B' u ω k| ≤ M + u ^ (1 / 4 : ℝ)
    rw [fouProcess_diagonal_apply lam σ y₀ (hB'.continuous_paths ω) u k]
    exact hM u hu
  have hdiag_lim := (tendsto_inv_smul_fouRoughIntegralX_zero_sub_diag_of_bound hlam σ y₀
    (hB'.continuous_paths ω) (hB'.eval_zero ω) (𝔹' · ω) hbd).neg
  rw [neg_zero] at hdiag_lim
  have hrot_lim := (hconj_cont.tendsto 0).comp hdiag_lim
  rw [Matrix.mul_zero, Matrix.zero_mul] at hrot_lim
  refine hrot_lim.congr fun t ↦ ?_
  have hpe (Γ' : Matrix (Fin d) (Fin d) ℝ) (z₀ : Fin d → ℝ) (W : ℝ → Ω → Fin d → ℝ) :
      (fun r ↦ fouProcess Γ' (σ • 1) z₀ (fun u _ ↦ W u ω) r ()) =
        fun r ↦ fouProcess Γ' (σ • 1) z₀ W r ω := funext fun r ↦ by simp only [fouProcess_apply]
  have hx0 := fouRoughIntegralX_fouStepTwo_orthogonal Γ σ x₀ (hB.continuous_paths ω) (𝔹 · ω) hU 0 t
  have h00 := fouRoughIntegralX_fouStepTwo_orthogonal Γ σ 0 (hB.continuous_paths ω) (𝔹 · ω) hU 0 t
  rw [hdiag, Matrix.mulVec_zero] at h00; rw [hdiag] at hx0
  rw [hpe _ _ B] at hx0 h00
  have hconj (M N : Matrix (Fin d) (Fin d) ℝ) (hM : N = U * M * Uᵀ) : Uᵀ * N * U = M := by
    rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUt, Matrix.one_mul,
      Matrix.mul_assoc, hUt, Matrix.mul_one]
  dsimp only [Function.comp_def, B', 𝔹', y₀]
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, hconj _ _ hx0, hconj _ _ h00, ← smul_neg, neg_sub]

end FourTermBridge

end Papers.arxiv_1803_11039
