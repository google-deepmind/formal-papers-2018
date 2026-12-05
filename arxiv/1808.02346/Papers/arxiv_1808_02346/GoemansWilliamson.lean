module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Mário de Oliveira Filho, Frank
   Vallentin, "On the integrality gap of the maximum-cut semidefinite programming relaxation in
   fixed dimension", arXiv:1808.02346v3, https://arxiv.org/abs/1808.02346, DOI:
   https://doi.org/10.19086/da.14164. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_1808_02346.Defs
public import Papers.arxiv_1808_02346.Reynolds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Grothendieck's Identity and the Goemans–Williamson Constant

This module formalizes the half-space cut function $f_{\mathrm{GW}}(x) = \mathrm{sgn}(\langle e,
x \rangle)$, the Goemans–Williamson kernel $K_{\mathrm{GW}}(x, y) = \frac{2}{\pi} \arcsin
\langle x, y \rangle$, Grothendieck's identity $R(f_{\mathrm{GW}} \otimes f_{\mathrm{GW}}^*) =
K_{\mathrm{GW}}$ for $n \ge 2$, the analytic properties of the Goemans–Williamson constant
$\alpha_{\mathrm{GW}}$ and its unique minimizer $t_{\mathrm{GW}} \in (-1, 1)$, feasibility of
$(K_{\mathrm{GW}}, \alpha_{\mathrm{GW}})$ in the factor-revealing problem, and the lower bound
$\alpha_{\mathrm{GW}} \le \alpha_n$ for $n \ge 2$.

## Main declarations

* `gwCutFn`, `gwKernel`, `reynoldsOp_gwCutFn_eq_gwKernel`: the half-space cut function
  $f_{\mathrm{GW}}(x) = \mathrm{sgn}(\langle e, x \rangle)$, the Goemans–Williamson kernel
  $K_{\mathrm{GW}}(x, y) = \frac{2}{\pi} \arcsin \langle x, y \rangle$, and Grothendieck's
  identity $R(f_{\mathrm{GW}} \otimes f_{\mathrm{GW}}^*) = K_{\mathrm{GW}}$ for $n \ge 2$.
* `gwRatio`, `alphaGW`, `alphaGW_le_gwRatio`, `two_div_pi_lt_alphaGW`, `alphaGW_pos`,
  `alphaGW_lt_one`, `one_sub_gwKernel_ge_alphaGW`, `exists_unique_tGW`, `tGW`, `tGW_mem_Ioo`,
  `gwRatio_tGW_eq_alphaGW`: the Goemans–Williamson ratio
  $(1 - \frac{2}{\pi}\arcsin t)/(1 - t)$, its infimum $\alpha_{\mathrm{GW}} \in (2/\pi, 1)$,
  the Goemans–Williamson inequality, and the unique minimizer $t_{\mathrm{GW}} \in (-1, 1)$.
* `gwKernel_mem_sphereCutPolytope`, `gwKernel_isOrthoInvariant`, `kernelProfile_gwKernel`,
  `isMainFeasible_gwKernel`, `alphaGW_le_integralityRatio`: membership of $K_{\mathrm{GW}}$ in
  $\mathrm{CUT}_\square(S^{n-1})$, orthogonal invariance, feasibility of
  $(K_{\mathrm{GW}}, \alpha_{\mathrm{GW}})$, and $\alpha_{\mathrm{GW}} \le \alpha_n$ for $n \ge 2$.

## Source correspondence

* Section 1 (`oliveira2020.tex`, `arXiv:1808.02346v3`, *Discrete Analysis* 2020:10,
  lines 235–258): definition of $\alpha_{\mathrm{GW}}$ and the Goemans–Williamson inequality.
* Subsection 1.1 (`oliveira2020.tex`, lines 307–319): half-space cut function $f_{\mathrm{GW}}$,
  kernel $K_{\mathrm{GW}}$, and Grothendieck's identity.
* Section 3 (`oliveira2020.tex`, lines 777–796, Eq. (13)): Grothendieck's identity in $R$-notation,
  feasibility of $(K_{\mathrm{GW}}, \alpha_{\mathrm{GW}})$ giving $\alpha_{\mathrm{GW}} \le
  \alpha_n$, and the unique minimizer $t_{\mathrm{GW}}$.
-/

public section
noncomputable section
open MeasureTheory Metric Set Real Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace
namespace Papers.arxiv_1808_02346

/-! ### Half-space cut function, Goemans–Williamson kernel, and Grothendieck's identity -/

/-- Half-space cut function $f_{\mathrm{GW}}(x) = 1$ if $\langle e, x \rangle \ge 0$ and $-1$
otherwise. -/
@[expose] def gwCutFn {n : ℕ} (e x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  if 0 ≤ ⟪(e : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫ then 1 else -1

/-- The Goemans–Williamson kernel $K_{\mathrm{GW}}(x, y) = \frac{2}{\pi}\arcsin\langle x, y\rangle$
on $S^{n-1} \times S^{n-1}$. -/
@[expose] def gwKernel {n : ℕ} (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (2 / Real.pi) * Real.arcsin ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫

private theorem norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have hSq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))]
private theorem euclideanSpace_single_one_ne_zero {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  intro h; have := norm_euclideanSpace_single_one i; rw [h, norm_zero] at this; norm_num at this
private theorem measurable_gwCutFn_left {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ gwCutFn u x) := by
  unfold gwCutFn
  exact Measurable.ite (isClosed_le continuous_const
    (continuous_subtype_val.inner continuous_const)).measurableSet
    measurable_const measurable_const
private theorem reynoldsOp_outerSelf_gwCutFn_eq_sphere {n : ℕ} (hn : 1 ≤ n)
    (e x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    reynoldsOp n (outerSelf (gwCutFn e)) x y =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, gwCutFn u x * gwCutFn u y
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hSymm : ∀ (T : Matrix.orthogonalGroup (Fin n) ℝ)
      (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      gwCutFn e ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv z) =
        gwCutFn ((Matrix.UnitaryGroup.toLinearIsometryEquiv T⁻¹).unitSphereEquiv e) z := by
    intro T z
    simp only [gwCutFn, LinearIsometryEquiv.coe_unitSphereEquiv_apply, map_inv,
      LinearIsometryEquiv.coe_inv]
    have hIn :
        ⟪(e : EuclideanSpace ℝ (Fin n)),
          Matrix.UnitaryGroup.toLinearIsometryEquiv T (z : EuclideanSpace ℝ (Fin n))⟫ =
        ⟪(Matrix.UnitaryGroup.toLinearIsometryEquiv T).symm (e : EuclideanSpace ℝ (Fin n)),
          (z : EuclideanSpace ℝ (Fin n))⟫ := by
      calc ⟪(e : EuclideanSpace ℝ (Fin n)),
              Matrix.UnitaryGroup.toLinearIsometryEquiv T (z : EuclideanSpace ℝ (Fin n))⟫
          = ⟪Matrix.UnitaryGroup.toLinearIsometryEquiv T
              ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).symm (e : EuclideanSpace ℝ (Fin n))),
              Matrix.UnitaryGroup.toLinearIsometryEquiv T (z : EuclideanSpace ℝ (Fin n))⟫ := by
            rw [LinearIsometryEquiv.apply_symm_apply]
        _ = ⟪(Matrix.UnitaryGroup.toLinearIsometryEquiv T).symm (e : EuclideanSpace ℝ (Fin n)),
              (z : EuclideanSpace ℝ (Fin n))⟫ :=
            LinearIsometryEquiv.inner_map_map _ _ _
    rw [hIn]
  rw [reynoldsOp_def]
  change (∫ T : Matrix.orthogonalGroup (Fin n) ℝ,
      gwCutFn e ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv x) *
        gwCutFn e ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv y)
      ∂orthoHaar n) = _
  simp_rw [hSymm]
  rw [integral_inv_eq_self
    (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
      gwCutFn ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv e) x *
        gwCutFn ((Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv e) y)]
  have hAct : Measurable (fun T : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv T).unitSphereEquiv e) :=
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
      (continuous_id.prodMk continuous_const)).measurable
  have hProdMeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      gwCutFn u x * gwCutFn u y) :=
    (measurable_gwCutFn_left x).mul (measurable_gwCutFn_left y)
  rw [← map_orthoHaar_apply_sphere hn e,
    integral_map hAct.aemeasurable hProdMeas.aestronglyMeasurable]
private theorem norm_smul_single_add_smul_single {n : ℕ}
    {i₀ i₁ : Fin n} (hi01 : i₀ ≠ i₁) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) +
      b • EuclideanSpace.single i₁ 1‖ = 1 := by
  have hSq :
      ‖a • (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) +
        b • EuclideanSpace.single i₁ 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    simp only [RCLike.conj_to_real, EuclideanSpace.inner_single_left, PiLp.single_apply,
      hi01, hi01.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    nlinarith
  nlinarith [norm_nonneg (a • (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) +
    b • EuclideanSpace.single i₁ 1)]
private theorem exists_linearIsometryEquiv_pair {n : ℕ} (hn : 2 ≤ n)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U (EuclideanSpace.single ⟨0, by omega⟩ 1) = (x : EuclideanSpace ℝ (Fin n)) ∧
        U (Real.cos ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫.arccos •
              EuclideanSpace.single ⟨0, by omega⟩ 1 +
            Real.sin ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫.arccos •
              EuclideanSpace.single ⟨1, by omega⟩ 1) =
          (y : EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let e₀ : E := EuclideanSpace.single i₀ 1; let e₁ : E := EuclideanSpace.single i₁ 1
  set c := ⟪(x : E), (y : E)⟫; set θ := Real.arccos c
  have hxNorm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hyNorm : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hcBounds : -1 ≤ c ∧ c ≤ 1 :=
    abs_le.mp (by simpa [hxNorm, hyNorm] using abs_real_inner_le_norm (x : E) (y : E))
  have hCos : Real.cos θ = c := Real.cos_arccos hcBounds.1 hcBounds.2
  have hSinNonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hSinSq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ; rw [hCos] at h1; linarith
  let w : E := (y : E) - c • (x : E)
  have hxw : ⟪(x : E), w⟫ = 0 := by simp [w, inner_sub_right, inner_smul_right, hxNorm, c]
  have hwNormSq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have h2 : ⟪w, w⟫ = 1 - c ^ 2 := by
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hxNorm, hyNorm, real_inner_comm (y : E) (x : E), c]; ring
    linarith
  have hwNorm : ‖w‖ = Real.sin θ := by nlinarith [norm_nonneg w]
  by_cases hw0 : w = 0
  · have hyEq : (y : E) = c • (x : E) := sub_eq_zero.mp hw0
    have hSin0 : Real.sin θ = 0 := by rw [← hwNorm, hw0, norm_zero]
    let e₀S : sphere (0 : E) 1 :=
      ⟨e₀, mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one i₀)⟩
    obtain ⟨U, hUx⟩ := MulAction.exists_smul_eq (E ≃ₗᵢ[ℝ] E) e₀S x
    have hUe₀ : U e₀ = (x : E) := by simpa [e₀S] using congrArg Subtype.val hUx
    exact ⟨U, hUe₀, by simp [e₀, i₀, hCos, hSin0, map_smul, hUe₀, hyEq]⟩
  · have hwPos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let v₁ : E := ‖w‖⁻¹ • w
    have hv₁Norm : ‖v₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwPos.le), inv_mul_cancel₀ hwPos.ne']
    have hxv₁ : ⟪(x : E), v₁⟫ = 0 := by simp [v₁, inner_smul_right, hxw]
    have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
    let s : Set (Fin n) := {i₀, i₁}
    let v : Fin n → E := fun i ↦ if i = i₀ then (x : E) else v₁
    have hv : Orthonormal ℝ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]; rintro ⟨ai, hai⟩ ⟨bi, hbi⟩
      simp only [Set.domRestrict_apply, Subtype.mk.injEq, s, mem_insert_iff,
        mem_singleton_iff] at hai hbi ⊢
      by_cases hab : ai = bi
      · subst hab; simp only [↓reduceIte]
        rcases hai with rfl | rfl <;> simp [v, hi01.symm, hxNorm, hv₁Norm]
      · simp only [hab, ↓reduceIte]
        rcases hai with rfl | rfl <;> rcases hbi with rfl | rfl
        · exact absurd rfl hab
        · simp [v, hi01.symm, hxv₁]
        · rw [real_inner_comm]; simp [v, hi01.symm, hxv₁]
        · exact absurd rfl hab
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (by simp [E] : Module.finrank ℝ E = Fintype.card (Fin n))
    let U : E ≃ₗᵢ[ℝ] E := (EuclideanSpace.basisFun (Fin n) ℝ).repr.trans b.repr.symm
    have hRep : ∀ k : Fin n,
        (EuclideanSpace.basisFun (Fin n) ℝ).repr (EuclideanSpace.single k (1 : ℝ)) =
          EuclideanSpace.single k 1 := fun k ↦ by ext j; simp [PiLp.single_apply]
    have hUe₀ : U e₀ = (x : E) := by
      have hbi0 : b i₀ = (x : E) := by simpa [v] using hb i₀ (by simp [s])
      dsimp [U, e₀]; rw [hRep, b.repr_symm_single, hbi0]
    have hUe₁ : U e₁ = v₁ := by
      have hbi1 : b i₁ = v₁ := by simpa [v, hi01.symm] using hb i₁ (by simp [s])
      dsimp [U, e₁]; rw [hRep, b.repr_symm_single, hbi1]
    refine ⟨U, hUe₀, ?_⟩
    simp only [e₀, e₁, i₀, i₁, map_add, map_smul, hUe₀, hUe₁, hCos, ← hwNorm, v₁]
    rw [smul_smul, mul_inv_cancel₀ hwPos.ne', one_smul]; simp [w]
private theorem map_stdGaussian_proj2 {n : ℕ} (hn : 2 ≤ n) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun w : EuclideanSpace ℝ (Fin n) ↦
          (WithLp.toLp 2 ![w ⟨0, by omega⟩, w ⟨1, by omega⟩] : EuclideanSpace ℝ (Fin 2))) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let μn := Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
  let μ2 := Measure.pi (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)
  let πf : (Fin n → ℝ) → (Fin 2 → ℝ) := fun f ↦ ![f i₀, f i₁]
  have hMeasπf : Measurable πf := measurable_pi_iff.mpr fun j ↦ by
    fin_cases j <;> [exact measurable_pi_apply i₀; exact measurable_pi_apply i₁]
  have hPiMap : μn.map πf = μ2 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hPre : πf ⁻¹' (univ.pi s) =
        univ.pi (fun i : Fin n ↦ if i = i₀ then s 0 else if i = i₁ then s 1 else univ) := by
      ext f
      simp only [mem_preimage, mem_univ_pi, πf, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨fun ⟨h0, h1⟩ i ↦ ?_, fun h ↦ ⟨by simpa using h i₀, by simpa [hi01.symm] using h i₁⟩⟩
      split_ifs with hi0 hi1 <;> [exact hi0 ▸ h0; exact hi1 ▸ h1; exact mem_univ _]
    rw [Measure.map_apply hMeasπf (MeasurableSet.univ_pi hs), hPre, Measure.pi_pi]
    have hProd :
        (∏ i : Fin n, ProbabilityTheory.gaussianReal 0 1
          (if i = i₀ then s 0 else if i = i₁ then s 1 else univ)) =
        ProbabilityTheory.gaussianReal 0 1 (s 0) * ProbabilityTheory.gaussianReal 0 1 (s 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]; congr 1
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩)]
      simp only [hi01.symm, ↓reduceIte]
      have hRest : (∏ i ∈ (Finset.univ.erase i₀).erase i₁, ProbabilityTheory.gaussianReal 0 1
          (if i = i₀ then s 0 else if i = i₁ then s 1 else univ)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
      rw [hRest, mul_one]
    rw [hProd, Fin.prod_univ_two]
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable]
  have hComp :
      (fun w : EuclideanSpace ℝ (Fin n) ↦
          (WithLp.toLp 2 ![w i₀, w i₁] : EuclideanSpace ℝ (Fin 2))) ∘
        (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘ πf := by funext f; rfl
  rw [hComp, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable hMeasπf, hPiMap]
local instance factTwoPiPosGW : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private theorem stdGaussian_ae_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ w ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)), w ≠ 0 := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨_, 0, euclideanSpace_single_one_ne_zero ⟨0, by omega⟩⟩⟩
  rw [ae_iff]; simp only [ne_eq, Classical.not_not, Set.ofPred_eq_eq_singleton]
  rw [TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n),
    withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero _ _ (measure_singleton 0)
private theorem sphere_gwCutFn_e₀_y₀_eq_circle {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let e₀S : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single i₀ 1,
        mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one i₀)⟩
    let y₀Vec : EuclideanSpace ℝ (Fin n) :=
      Real.cos θ • EuclideanSpace.single i₀ 1 + Real.sin θ • EuclideanSpace.single i₁ 1
    let y₀S : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨y₀Vec, by
      rw [mem_sphere_zero_iff_norm]
      have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
      exact norm_smul_single_add_smul_single hi01 (by
        calc Real.cos θ ^ 2 + Real.sin θ ^ 2
            = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
          _ = 1 := Real.sin_sq_add_cos_sq θ)⟩
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, gwCutFn u e₀S * gwCutFn u y₀S
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      ∫ t : AddCircle (2 * Real.pi),
        (if 0 ≤ Real.cos_periodic.lift t then (1 : ℝ) else -1) *
          (if 0 ≤ Real.cos_periodic.lift (t - θ) then (1 : ℝ) else -1)
        ∂AddCircle.haarAddCircle := by
  intro i₀ i₁ e₀S y₀Vec y₀S
  let En := EuclideanSpace ℝ (Fin n); let E2 := EuclideanSpace ℝ (Fin 2)
  have hNontrivN : Nontrivial En := ⟨⟨_, 0, euclideanSpace_single_one_ne_zero i₀⟩⟩
  have hNontriv2 : Nontrivial E2 := ⟨⟨_, 0, euclideanSpace_single_one_ne_zero (0 : Fin 2)⟩⟩
  let fn : En → ℝ := fun w ↦ (if 0 ≤ w i₀ then (1 : ℝ) else -1) *
    (if 0 ≤ Real.cos θ * w i₀ + Real.sin θ * w i₁ then 1 else -1)
  have hAeN : (fun w : En ↦ gwCutFn (TauCeti.sphereDirection e₀S w) e₀S *
      gwCutFn (TauCeti.sphereDirection e₀S w) y₀S) =ᵐ[ProbabilityTheory.stdGaussian En] fn := by
    filter_upwards [stdGaussian_ae_ne_zero (by omega : 1 ≤ n)] with w hw
    have hDir : (TauCeti.sphereDirection e₀S w : En) = ‖w‖⁻¹ • w :=
      TauCeti.coe_sphereDirection_of_ne_zero e₀S hw
    have hInvPos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
    have h1 : 0 ≤ ⟪‖w‖⁻¹ • w, (e₀S : En)⟫ ↔ 0 ≤ w i₀ := by
      rw [inner_smul_left, RCLike.conj_to_real, mul_nonneg_iff_of_pos_left hInvPos, real_inner_comm]
      dsimp [e₀S]; rw [EuclideanSpace.inner_single_left]; simp
    have h2 : 0 ≤ ⟪‖w‖⁻¹ • w, (y₀S : En)⟫ ↔ 0 ≤ Real.cos θ * w i₀ + Real.sin θ * w i₁ := by
      rw [inner_smul_left, RCLike.conj_to_real, mul_nonneg_iff_of_pos_left hInvPos]
      change 0 ≤ ⟪w, Real.cos θ • EuclideanSpace.single i₀ (1 : ℝ) +
        Real.sin θ • EuclideanSpace.single i₁ 1⟫ ↔ _
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp
    simp only [gwCutFn, hDir, h1, h2, fn]
  have hIntN : (∫ u : sphere (0 : En) 1, gwCutFn u e₀S * gwCutFn u y₀S
      ∂TauCeti.Probability.uniformSphereMeasure En) =
      ∫ w : En, fn w ∂ProbabilityTheory.stdGaussian En := by
    have hProdMeas : Measurable (fun u : sphere (0 : En) 1 ↦ gwCutFn u e₀S * gwCutFn u y₀S) :=
      (measurable_gwCutFn_left e₀S).mul (measurable_gwCutFn_left y₀S)
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e₀S,
      integral_map (TauCeti.measurable_sphereDirection e₀S).aemeasurable
        hProdMeas.aestronglyMeasurable, integral_congr_ae hAeN]
  let f2 : E2 → ℝ := fun z ↦ (if 0 ≤ z 0 then (1 : ℝ) else -1) *
    (if 0 ≤ Real.cos θ * z 0 + Real.sin θ * z 1 then 1 else -1)
  have hf2Meas : Measurable f2 :=
    (Measurable.ite (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
      measurable_const measurable_const).mul
      (Measurable.ite (isClosed_le continuous_const
        ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
          (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))).measurableSet
        measurable_const measurable_const)
  let proj2 : En → E2 := fun w ↦ WithLp.toLp 2 ![w i₀, w i₁]
  have hProj2Cont : Continuous proj2 := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
    fin_cases j <;> [exact PiLp.continuous_apply 2 _ i₀; exact PiLp.continuous_apply 2 _ i₁])
  have hInt2 : (∫ w : En, fn w ∂ProbabilityTheory.stdGaussian En) =
      ∫ z : E2, f2 z ∂ProbabilityTheory.stdGaussian E2 := by
    have hComp : fn = f2 ∘ proj2 := by dsimp [fn, f2, proj2]; rfl
    rw [hComp]; dsimp only [Function.comp_apply]
    rw [← map_stdGaussian_proj2 hn,
      integral_map hProj2Cont.measurable.aemeasurable hf2Meas.aestronglyMeasurable]
  let e2₀ : sphere (0 : E2) 1 := ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one (0 : Fin 2))⟩
  let g2 : sphere (0 : E2) 1 → ℝ := fun u ↦ (if 0 ≤ (u : E2) 0 then (1 : ℝ) else -1) *
    (if 0 ≤ Real.cos θ * (u : E2) 0 + Real.sin θ * (u : E2) 1 then 1 else -1)
  have hg2Meas : Measurable g2 :=
    (Measurable.ite (isClosed_le continuous_const
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).measurableSet
      measurable_const measurable_const).mul
      (Measurable.ite (isClosed_le continuous_const
        ((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
          (continuous_const.mul
            ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)))).measurableSet
        measurable_const measurable_const)
  have hAe2 : (fun z : E2 ↦ g2 (TauCeti.sphereDirection e2₀ z))
      =ᵐ[ProbabilityTheory.stdGaussian E2] f2 := by
    filter_upwards [stdGaussian_ae_ne_zero (by omega : 1 ≤ 2)] with z hz
    have hDir : (TauCeti.sphereDirection e2₀ z : E2) = ‖z‖⁻¹ • z :=
      TauCeti.coe_sphereDirection_of_ne_zero e2₀ hz
    have hInvPos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
    have h1 : 0 ≤ ‖z‖⁻¹ * z 0 ↔ 0 ≤ z 0 := mul_nonneg_iff_of_pos_left hInvPos
    have h2 : 0 ≤ Real.cos θ * (‖z‖⁻¹ * z 0) + Real.sin θ * (‖z‖⁻¹ * z 1) ↔
        0 ≤ Real.cos θ * z 0 + Real.sin θ * z 1 := by
      have hEq : Real.cos θ * (‖z‖⁻¹ * z 0) + Real.sin θ * (‖z‖⁻¹ * z 1) =
          ‖z‖⁻¹ * (Real.cos θ * z 0 + Real.sin θ * z 1) := by ring
      rw [hEq, mul_nonneg_iff_of_pos_left hInvPos]
    dsimp [g2, f2]; rw [hDir]
    change (if 0 ≤ ‖z‖⁻¹ * z.ofLp 0 then (1 : ℝ) else -1) *
        (if 0 ≤ Real.cos θ * (‖z‖⁻¹ * z.ofLp 0) + Real.sin θ * (‖z‖⁻¹ * z.ofLp 1) then 1 else -1) =
      (if 0 ≤ z.ofLp 0 then (1 : ℝ) else -1) *
        (if 0 ≤ Real.cos θ * z.ofLp 0 + Real.sin θ * z.ofLp 1 then 1 else -1)
    simp only [h1, h2]
  have hSphere2 : (∫ z : E2, f2 z ∂ProbabilityTheory.stdGaussian E2) =
      ∫ u : sphere (0 : E2) 1, g2 u ∂TauCeti.Probability.uniformSphereMeasure E2 := by
    rw [← integral_congr_ae hAe2,
      ← integral_map (TauCeti.measurable_sphereDirection e2₀).aemeasurable
        hg2Meas.aestronglyMeasurable, TauCeti.Probability.stdGaussian_map_sphereDirection e2₀]
  rw [hIntN, hInt2, hSphere2, ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable
      hg2Meas.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  induction t using QuotientAddGroup.induction_on with | H t =>
  have hCoe : (TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi)) : E2) =
      WithLp.toLp 2 ![Real.cos t, Real.sin t] := TauCeti.circleSphereHomeomorph_coe t
  have hCosSub : Real.cos θ * Real.cos t + Real.sin θ * Real.sin t = Real.cos (t - θ) := by
    rw [Real.cos_sub]; ring
  dsimp [g2]
  simp only [hCoe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hCosSub, ← AddCircle.coe_sub, Function.Periodic.lift_coe]
  rfl

private theorem integral_haarAddCircle_sign_prod {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    (∫ t : AddCircle (2 * Real.pi),
        (if 0 ≤ Real.cos_periodic.lift t then (1 : ℝ) else -1) *
          (if 0 ≤ Real.cos_periodic.lift (t - θ) then (1 : ℝ) else -1)
        ∂AddCircle.haarAddCircle) = (2 / Real.pi) * (Real.pi / 2 - θ) := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.integral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hLift : ∀ t : ℝ,
      (if 0 ≤ Real.cos_periodic.lift (t : AddCircle (2 * Real.pi)) then (1 : ℝ) else -1) *
        (if 0 ≤ Real.cos_periodic.lift ((t : AddCircle (2 * Real.pi)) - θ) then (1 : ℝ) else -1) =
      (if 0 ≤ Real.cos t then (1 : ℝ) else -1) *
        (if 0 ≤ Real.cos (t - θ) then (1 : ℝ) else -1) := fun t ↦ by
    rw [← AddCircle.coe_sub, Function.Periodic.lift_coe, Function.Periodic.lift_coe]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ hLift t)]
  let A1 := Ioo (-Real.pi) (θ - 3 * Real.pi / 2); let A2 := Ioo (-Real.pi / 2) (θ - Real.pi / 2)
  let A3 := Ioo (Real.pi / 2) (min Real.pi (θ + Real.pi / 2)); let D := (A1 ∪ A2) ∪ A3
  let S : Set ℝ :=
    {-Real.pi / 2, Real.pi / 2, θ - 3 * Real.pi / 2, θ - Real.pi / 2, θ + Real.pi / 2, Real.pi}
  have hSNull : volume S = 0 := (by simp [S] : S.Finite).measure_zero volume
  have hDSub : D ⊆ Ioc (-Real.pi) Real.pi := by
    intro t ht; dsimp only [D, A1, A2, A3, mem_union, mem_Ioo] at ht
    rcases ht with (ht1 | ht2) | ht3
    · exact ⟨ht1.1, by linarith [ht1.2, hθ.2, Real.pi_pos]⟩
    · exact ⟨by linarith [ht2.1, Real.pi_pos], by linarith [ht2.2, hθ.2, Real.pi_pos]⟩
    · exact ⟨by linarith [ht3.1, Real.pi_pos], le_trans ht3.2.le (min_le_left _ _)⟩
  have hDisj12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
    dsimp only [A1, A2, mem_Ioo] at ht1 ht2; linarith [ht1.2, ht2.1, hθ.2]
  have hDisj123 : Disjoint (A1 ∪ A2) A3 := Set.disjoint_left.mpr fun t ht12 ht3 ↦ by
    dsimp only [A1, A2, A3, mem_union, mem_Ioo] at ht12 ht3
    rcases ht12 with ht1 | ht2
    · linarith [ht1.2, ht3.1, hθ.2, Real.pi_pos]
    · linarith [ht2.2, ht3.1, hθ.2]
  have hCosIoo : ∀ t ∈ Ioc (-Real.pi) Real.pi, t ≠ -Real.pi / 2 → t ≠ Real.pi / 2 →
      (0 ≤ Real.cos t ↔ -Real.pi / 2 < t ∧ t < Real.pi / 2) := by
    intro t ht h1 h2
    refine ⟨fun h ↦ ?_, fun h ↦ Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], h.2.le⟩⟩
    by_contra hNot
    rcases le_or_gt t (-Real.pi / 2) with hLe | hGt
    · have hNeg := Real.cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [lt_of_le_of_ne hLe h1] : Real.pi / 2 < -t) (by linarith [ht.1])
      rw [Real.cos_neg] at hNeg; linarith
    · have hGt' : Real.pi / 2 < t :=
        lt_of_le_of_ne (by by_contra hLe2; exact hNot ⟨hGt, not_le.mp hLe2⟩) h2.symm
      rcases eq_or_lt_of_le ht.2 with rfl | hLtPi
      · simp at h; linarith
      · have hNeg := Real.cos_neg_of_pi_div_two_lt_of_lt hGt' (by linarith [Real.pi_pos]); linarith
  have hCosShift : ∀ t ∈ Ioc (-Real.pi) Real.pi, t ∉ S →
      (0 ≤ Real.cos (t - θ) ↔
        -Real.pi < t ∧ t < θ - 3 * Real.pi / 2 ∨
          θ - Real.pi / 2 < t ∧ t < min Real.pi (θ + Real.pi / 2)) := by
    intro t ht htS
    simp only [S, mem_insert_iff, mem_singleton_iff, not_or] at htS; rw [lt_min_iff]
    by_cases hLow : t ≤ θ - Real.pi
    · have hu : t - θ + 2 * Real.pi ∈ Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [ht.1, hθ.2, Real.pi_pos], by linarith⟩
      rw [← Real.cos_add_two_pi (t - θ), hCosIoo _ hu
        (by intro hEq; linarith [ht.1, hθ.2, Real.pi_pos])
        (by intro hEq; exact htS.2.2.1 (by linarith))]
      refine ⟨fun h ↦ Or.inl ⟨ht.1, by linarith [h.2]⟩, ?_⟩
      rintro (h1 | h2)
      · exact ⟨by linarith [ht.1, hθ.2, Real.pi_pos], by linarith [h1.2]⟩
      · exfalso; linarith [h2.1, Real.pi_pos]
    · push Not at hLow
      have hu : t - θ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith [ht.2, hθ.1]⟩
      rw [hCosIoo _ hu
        (by intro hEq; exact htS.2.2.2.1 (by linarith))
        (by intro hEq; exact htS.2.2.2.2.1 (by linarith))]
      refine ⟨fun h ↦ Or.inr ⟨by linarith [h.1],
        lt_of_le_of_ne ht.2 htS.2.2.2.2.2, by linarith [h.2]⟩, ?_⟩
      rintro (h1 | h2)
      · exfalso; linarith [h1.2, Real.pi_pos]
      · exact ⟨by linarith [h2.1], by linarith [h2.2.2]⟩
  have hPwAe : ∀ᵐ t ∂volume, t ∈ Ioc (-Real.pi) Real.pi →
      (if 0 ≤ Real.cos t then (1 : ℝ) else -1) *
        (if 0 ≤ Real.cos (t - θ) then (1 : ℝ) else -1) =
      1 - 2 * D.indicator (fun _ ↦ (1 : ℝ)) t := by
    have hAeNotS : ∀ᵐ t ∂volume, t ∉ S := by rw [ae_iff]; simpa using hSNull
    filter_upwards [hAeNotS] with t htS ht
    have htS' := htS; simp only [S, mem_insert_iff, mem_singleton_iff, not_or] at htS'
    have hMemD : t ∈ D ↔ ¬((0 ≤ Real.cos t) ↔ (0 ≤ Real.cos (t - θ))) := by
      rw [hCosIoo t ht htS'.1 htS'.2.1, hCosShift t ht htS]
      simp only [D, A1, A2, A3, mem_union, mem_Ioo, lt_min_iff]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩)
        · intro hIff; have hL := hIff.mpr (Or.inl ⟨h1, h2⟩); linarith [hL.1, h2, hθ.2]
        · intro hIff
          rcases hIff.mp ⟨h1, by linarith [h2, hθ.2]⟩ with hR1 | hR2
          · linarith [h1, hR1.2, hθ.2]
          · linarith [h2, hR2.1]
        · intro hIff
          have hL := hIff.mpr (Or.inr ⟨by linarith [h1, hθ.2], h2, h3⟩); linarith [h1, hL.2]
      · intro hNot
        by_cases hL : -Real.pi / 2 < t ∧ t < Real.pi / 2
        · have hNotR : ¬(-Real.pi < t ∧ t < θ - 3 * Real.pi / 2 ∨
              θ - Real.pi / 2 < t ∧ t < Real.pi ∧ t < θ + Real.pi / 2) :=
            fun hR ↦ hNot ⟨fun _ ↦ hR, fun _ ↦ hL⟩
          simp only [not_or, not_and_or, not_lt] at hNotR
          left; right; refine ⟨hL.1, ?_⟩
          rcases hNotR.2 with hLe | hGe
          · exact lt_of_le_of_ne hLe htS'.2.2.2.1
          · exfalso; rcases hGe with hGePi | hGeSum <;> linarith [ht.2, hL.2, hθ.1]
        · have hR : -Real.pi < t ∧ t < θ - 3 * Real.pi / 2 ∨
              θ - Real.pi / 2 < t ∧ t < Real.pi ∧ t < θ + Real.pi / 2 := by
            by_contra hNotR; exact hNot ⟨fun h ↦ absurd h hL, fun h ↦ absurd h hNotR⟩
          rcases hR with hR1 | hR2
          · exact Or.inl (Or.inl hR1)
          · right; rw [not_and_or, not_lt, not_lt] at hL
            rcases hL with hLe | hGe
            · exfalso; linarith [hR2.1, hθ.1]
            · exact ⟨lt_of_le_of_ne hGe (Ne.symm htS'.2.1), hR2.2.1, hR2.2.2⟩
    by_cases htD : t ∈ D
    · have hNotIff := hMemD.mp htD; rw [indicator_of_mem htD, mul_one]
      by_cases h1 : 0 ≤ Real.cos t
      · have h2 : ¬(0 ≤ Real.cos (t - θ)) := fun h2 ↦ hNotIff ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        simp only [h1, ↓reduceIte, h2, mul_neg, mul_one]; norm_num
      · have h2 : 0 ≤ Real.cos (t - θ) := by
          by_contra h2; exact hNotIff ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
        simp only [h1, ↓reduceIte, h2, neg_mul, one_mul]; norm_num
    · have hIff := not_not.mp (mt hMemD.mpr htD)
      rw [indicator_of_notMem htD, mul_zero, sub_zero]
      by_cases h1 : 0 ≤ Real.cos t
      · simp [h1, hIff.mp h1]
      · have h2 : ¬(0 ≤ Real.cos (t - θ)) := fun h2 ↦ h1 (hIff.mpr h2)
        simp [h1, h2]
  have hMeasD : MeasurableSet D :=
    (measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo
  have hFin12 : volume (A1 ∪ A2) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_Ioo_lt_top.ne, measure_Ioo_lt_top.ne⟩)
      (measure_union_le A1 A2)
  have hVolD : volume.real D = 2 * θ := by
    rw [measureReal_union hDisj123 measurableSet_Ioo hFin12 measure_Ioo_lt_top.ne,
      measureReal_union hDisj12 measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne]
    simp only [A1, A2, A3, Real.volume_real_Ioo]
    rw [show max ((θ - 3 * Real.pi / 2) - (-Real.pi)) 0 = max (θ - Real.pi / 2) 0 by congr 1; ring]
    have hMax2 : max ((θ - Real.pi / 2) - (-Real.pi / 2)) 0 = θ := by
      rw [max_eq_left (by linarith [hθ.1])]; ring
    have hMax3 : max (min Real.pi (θ + Real.pi / 2) - Real.pi / 2) 0 = min (Real.pi / 2) θ := by
      rcases le_total θ (Real.pi / 2) with hLe | hGe
      · rw [min_eq_right (by linarith), min_eq_right hLe, max_eq_left (by linarith [hθ.1])]; ring
      · rw [min_eq_left (by linarith), min_eq_left hGe, max_eq_left (by linarith [Real.pi_pos])]
        ring
    rw [hMax2, hMax3]
    rcases le_total θ (Real.pi / 2) with hLe | hGe
    · rw [max_eq_right (by linarith), min_eq_right hLe]; ring
    · rw [max_eq_left (by linarith), min_eq_left hGe]; ring
  have hInt1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (-Real.pi) Real.pi) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hInt2 : IntegrableOn (fun x : ℝ ↦ 2 * D.indicator (fun _ ↦ (1 : ℝ)) x)
      (Ioc (-Real.pi) Real.pi) volume := (hInt1.indicator hMeasD).const_mul 2
  rw [setIntegral_congr_ae measurableSet_Ioc hPwAe, integral_sub hInt1 hInt2,
    setIntegral_const, smul_eq_mul, mul_one, integral_const_mul,
    setIntegral_indicator hMeasD, inter_eq_right.mpr hDSub,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc,
    max_eq_left (by linarith [Real.pi_pos]), hVolD]
  have hPiNe : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- **Grothendieck's identity**: for $n \ge 2$, the Reynolds average of the rank-one cut kernel
$f_{\mathrm{GW}} \otimes f_{\mathrm{GW}}^*$ equals the Goemans–Williamson kernel
$K_{\mathrm{GW}}(x, y) = \frac{2}{\pi} \arcsin \langle x, y \rangle$. -/
theorem reynoldsOp_gwCutFn_eq_gwKernel {n : ℕ} (hn : 2 ≤ n)
    (e x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    reynoldsOp n (outerSelf (gwCutFn e)) x y = gwKernel x y := by
  let E := EuclideanSpace ℝ (Fin n)
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let e₀ : E := EuclideanSpace.single i₀ 1; let e₁ : E := EuclideanSpace.single i₁ 1
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  let y₀ : E := Real.cos θ • e₀ + Real.sin θ • e₁
  have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let e₀S : sphere (0 : E) 1 :=
    ⟨e₀, mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one i₀)⟩
  let y₀S : sphere (0 : E) 1 :=
    ⟨y₀, mem_sphere_zero_iff_norm.mpr (norm_smul_single_add_smul_single hi01 (by
      calc Real.cos θ ^ 2 + Real.sin θ ^ 2 = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
        _ = 1 := Real.sin_sq_add_cos_sq θ))⟩
  obtain ⟨U, hUe₀, hUy₀⟩ := exists_linearIsometryEquiv_pair hn x y
  have hUe₀S : U.unitSphereEquiv e₀S = x :=
    Subtype.ext (by simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply, e₀S, e₀] using hUe₀)
  have hUy₀S : U.unitSphereEquiv y₀S = y := Subtype.ext (by
    simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply, y₀S, y₀, e₀, e₁, i₀, i₁, θ] using hUy₀)
  have hθMem : θ ∈ Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  calc reynoldsOp n (outerSelf (gwCutFn e)) x y
      = reynoldsOp n (outerSelf (gwCutFn e)) (U.unitSphereEquiv e₀S) (U.unitSphereEquiv y₀S) := by
        rw [hUe₀S, hUy₀S]
    _ = reynoldsOp n (outerSelf (gwCutFn e)) e₀S y₀S :=
        reynoldsOp_ortho_invariant n (outerSelf (gwCutFn e)) U e₀S y₀S
    _ = ∫ u : sphere (0 : E) 1, gwCutFn u e₀S * gwCutFn u y₀S
          ∂TauCeti.Probability.uniformSphereMeasure E :=
        reynoldsOp_outerSelf_gwCutFn_eq_sphere (by omega : 1 ≤ n) e e₀S y₀S
    _ = ∫ t : AddCircle (2 * Real.pi),
          (if 0 ≤ Real.cos_periodic.lift t then (1 : ℝ) else -1) *
            (if 0 ≤ Real.cos_periodic.lift (t - θ) then (1 : ℝ) else -1)
          ∂AddCircle.haarAddCircle := sphere_gwCutFn_e₀_y₀_eq_circle hn θ
    _ = (2 / Real.pi) * (Real.pi / 2 - θ) := integral_haarAddCircle_sign_prod hθMem
    _ = gwKernel x y := by simp only [gwKernel, θ]; rw [Real.arcsin_eq_pi_div_two_sub_arccos]

/-! ### The Goemans–Williamson constant $\alpha_{\mathrm{GW}}$ and minimizer $t_{\mathrm{GW}}$ -/

/-- The Goemans–Williamson ratio $t \mapsto \frac{1 - (2/\pi)\arcsin t}{1 - t}$. -/
@[expose] def gwRatio (t : ℝ) : ℝ :=
  (1 - (2 / Real.pi) * Real.arcsin t) / (1 - t)

/-- The Goemans–Williamson approximation constant
$\alpha_{\mathrm{GW}} = \inf_{t \in [-1, 1)} \frac{1 - (2/\pi)\arcsin t}{1 - t}$. -/
@[expose] def alphaGW : ℝ :=
  sInf (gwRatio '' Ico (-1 : ℝ) 1)

private theorem gwRatio_eq_two_div_pi_mul_arccos_div {t : ℝ} (_ht : t ∈ Icc (-1 : ℝ) 1) :
    gwRatio t = (2 / Real.pi) * (Real.arccos t / (1 - t)) := by
  simp only [gwRatio]; rw [Real.arcsin_eq_pi_div_two_sub_arccos]
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
private theorem one_sub_cos_eq_two_sin_sq_half (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
  have hsq := Real.sin_sq_add_cos_sq (θ / 2); linarith
private theorem two_div_pi_lt_gwRatio {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 1) :
    2 / Real.pi < gwRatio t := by
  rw [gwRatio_eq_two_div_pi_mul_arccos_div ⟨ht.1, ht.2.le⟩]; set θ := Real.arccos t
  have hθPos : 0 < θ := Real.arccos_pos.mpr ht.2
  have hSub : 1 - t = 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_arccos ht.1 ht.2.le]; exact one_sub_cos_eq_two_sin_sq_half θ
  have hHalfPos : 0 < θ / 2 := half_pos hθPos
  have hSinPos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hHalfPos (by linarith [Real.pi_pos, Real.arccos_le_pi t])
  have hSinLeOne : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one (θ / 2)
  have hSinLt : Real.sin (θ / 2) < θ / 2 := Real.sin_lt hHalfPos
  have hRatioGtOne : 1 < θ / (1 - t) := by rw [hSub, one_lt_div (by positivity)]; nlinarith
  calc 2 / Real.pi = (2 / Real.pi) * 1 := (mul_one _).symm
    _ < (2 / Real.pi) * (θ / (1 - t)) := mul_lt_mul_of_pos_left hRatioGtOne (by positivity)
private theorem gwRatio_ge_of_near_one {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 1)
    (htClose : 1 - 8 / Real.pi ^ 4 ≤ t) : 1 ≤ gwRatio t := by
  rw [gwRatio_eq_two_div_pi_mul_arccos_div ⟨ht.1, ht.2.le⟩]; set θ := Real.arccos t
  have hθPos : 0 < θ := Real.arccos_pos.mpr ht.2
  have hSub : 1 - t = 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_arccos ht.1 ht.2.le]; exact one_sub_cos_eq_two_sin_sq_half θ
  have hHalfPos : 0 < θ / 2 := half_pos hθPos
  have hSinPos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hHalfPos (by linarith [Real.pi_pos, Real.arccos_le_pi t])
  have hSinLt : Real.sin (θ / 2) < θ / 2 := Real.sin_lt hHalfPos
  have hJordan : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin hHalfPos.le (by linarith [Real.arccos_le_pi t])
  have hSubGe : 2 * θ ^ 2 / Real.pi ^ 2 ≤ 1 - t := by
    rw [hSub]
    have hSq : ((2 / Real.pi) * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
      sq_le_sq' (by linarith [show 0 ≤ (2 / Real.pi) * (θ / 2) by positivity]) hJordan
    have hAlg : 2 * ((2 / Real.pi) * (θ / 2)) ^ 2 = 2 * θ ^ 2 / Real.pi ^ 2 := by ring
    linarith
  have hθSqLe : θ ^ 2 ≤ (2 / Real.pi) ^ 2 := by
    have hPiSq : 0 < Real.pi ^ 2 := by positivity
    have h1 : 2 * θ ^ 2 / Real.pi ^ 2 ≤ (8 / Real.pi ^ 2) / Real.pi ^ 2 := by
      rw [← show 8 / Real.pi ^ 4 = (8 / Real.pi ^ 2) / Real.pi ^ 2 by ring]
      exact hSubGe.trans (by linarith)
    have h2 : 2 * θ ^ 2 ≤ 8 / Real.pi ^ 2 := (div_le_div_iff_of_pos_right hPiSq).mp h1
    have hAlg : 2 * (2 / Real.pi) ^ 2 = 8 / Real.pi ^ 2 := by ring
    linarith
  have hθLe : θ ≤ 2 / Real.pi := by nlinarith [show 0 ≤ 2 / Real.pi by positivity]
  have hSubLt : 1 - t < θ ^ 2 / 2 := by rw [hSub]; nlinarith
  rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr ht.2)]
  have hPiPos : 0 < Real.pi := Real.pi_pos
  have h2 : θ * Real.pi ≤ 2 := (le_div_iff₀ hPiPos).mp hθLe
  have hProd : (1 - t) * Real.pi < 2 * θ := by
    have h1 : (1 - t) * Real.pi < (θ ^ 2 / 2) * Real.pi := mul_lt_mul_of_pos_right hSubLt hPiPos
    nlinarith
  rw [show 2 / Real.pi * θ = 2 * θ / Real.pi by ring, le_div_iff₀ hPiPos]; linarith
private theorem gwRatio_neg_seven_tenths_lt : gwRatio (-7 / 10) < 89 / 100 := by
  have hSqrt : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
    have hSq : ((7 / 10 : ℝ)) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hSinLt : Real.sin (-Real.pi / 4) < -7 / 10 := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]; linarith
  have hArcsinGt : -Real.pi / 4 < Real.arcsin (-7 / 10) := by
    have h1 := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hSinLt (by norm_num)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
  simp only [gwRatio]; have hPi : 0 < Real.pi := Real.pi_pos
  have hMul : -(1 / 2 : ℝ) < (2 / Real.pi) * Real.arcsin (-7 / 10) := by
    have h1 := mul_lt_mul_of_pos_left hArcsinGt (by positivity : 0 < 2 / Real.pi)
    have h2 : (2 / Real.pi) * (-Real.pi / 4) = -(1 / 2) := by field_simp; ring
    linarith
  rw [show (1 - (-7 / 10 : ℝ)) = 17 / 10 by norm_num]; linarith
private theorem continuousOn_gwRatio : ContinuousOn gwRatio (Ico (-1 : ℝ) 1) := by
  intro t ht; refine ContinuousAt.continuousWithinAt ?_; unfold gwRatio
  exact (continuousAt_const.sub (continuousAt_const.mul Real.continuous_arcsin.continuousAt)).div
    (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr ht.2.ne')
private theorem bddBelow_gwRatio_Ico : BddBelow (gwRatio '' Ico (-1 : ℝ) 1) :=
  ⟨2 / Real.pi, by rintro _ ⟨t, ht, rfl⟩; exact (two_div_pi_lt_gwRatio ht).le⟩

/-- For every $t \in [-1, 1)$, $\alpha_{\mathrm{GW}} \le \frac{1 - (2/\pi)\arcsin t}{1 - t}$. -/
theorem alphaGW_le_gwRatio {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 1) : alphaGW ≤ gwRatio t :=
  csInf_le bddBelow_gwRatio_Ico (mem_image_of_mem gwRatio ht)

/-- Strict lower bound $\frac{2}{\pi} < \alpha_{\mathrm{GW}}$. -/
theorem two_div_pi_lt_alphaGW : 2 / Real.pi < alphaGW := by
  let b : ℝ := 1 - 8 / Real.pi ^ 4
  have hPiGtThree : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hPi4 : (81 : ℝ) < Real.pi ^ 4 := by
    have h2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    rw [show Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 by ring]; nlinarith
  have hbSmall : 8 / Real.pi ^ 4 < 1 / 10 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hbGtNegOne : -1 < b := by simp only [b]; linarith
  have hbLtOne : b < 1 := by simp only [b]; linarith [show 0 < 8 / Real.pi ^ 4 by positivity]
  obtain ⟨t₀, ht₀Mem, ht₀Min⟩ := isCompact_Icc.exists_isMinOn
    ⟨-1, left_mem_Icc.mpr hbGtNegOne.le⟩ (continuousOn_gwRatio.mono (Icc_subset_Ico_right hbLtOne))
  have ht₀Ico : t₀ ∈ Ico (-1 : ℝ) 1 := Icc_subset_Ico_right hbLtOne ht₀Mem
  have hLeAll : ∀ t ∈ Ico (-1 : ℝ) 1, gwRatio t₀ ≤ gwRatio t := fun t ht ↦ by
    by_cases htb : t ≤ b
    · exact ht₀Min ⟨ht.1, htb⟩
    · have hNear := gwRatio_ge_of_near_one ht (le_of_not_ge htb)
      have h70 := (ht₀Min ⟨by norm_num, by simp only [b]; linarith⟩).trans
        gwRatio_neg_seven_tenths_lt.le
      linarith
  have hAlphaEq : alphaGW = gwRatio t₀ := le_antisymm (alphaGW_le_gwRatio ht₀Ico)
    (le_csInf ⟨gwRatio (-1), mem_image_of_mem gwRatio ⟨le_rfl, by norm_num⟩⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hLeAll t ht))
  rw [hAlphaEq]; exact two_div_pi_lt_gwRatio ht₀Ico

/-- Positivity $0 < \alpha_{\mathrm{GW}}$. -/
theorem alphaGW_pos : 0 < alphaGW := lt_trans (by positivity) two_div_pi_lt_alphaGW

/-- Upper bound $\alpha_{\mathrm{GW}} < 1$. -/
theorem alphaGW_lt_one : alphaGW < 1 :=
  lt_of_le_of_lt (alphaGW_le_gwRatio ⟨by norm_num, by norm_num⟩)
    (lt_trans gwRatio_neg_seven_tenths_lt (by norm_num))

/-- **Goemans–Williamson inequality**:
$1 - \frac{2}{\pi}\arcsin t \ge \alpha_{\mathrm{GW}}(1 - t)$ for all $t \in [-1, 1]$. -/
theorem one_sub_gwKernel_ge_alphaGW {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    1 - (2 / Real.pi) * Real.arcsin t ≥ alphaGW * (1 - t) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hLt
  · simp [Real.arcsin_one]
  · have hLe := alphaGW_le_gwRatio ⟨ht.1, hLt⟩
    simp only [gwRatio] at hLe; exact (le_div_iff₀ (sub_pos.mpr hLt)).mp hLe

private def gwDerivNum (t : ℝ) : ℝ :=
  1 - (2 / Real.pi) * Real.arcsin t - (2 / Real.pi) * Real.sqrt ((1 - t) / (1 + t))
private theorem hasDerivAt_gwRatio {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt gwRatio (gwDerivNum t / (1 - t) ^ 2) t := by
  have h1SubPos : 0 < 1 - t := sub_pos.mpr ht.2; have h1AddPos : 0 < 1 + t := by linarith [ht.1]
  have hQuot := (((Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne).const_mul (2 / Real.pi)).const_sub
    (1 : ℝ)).div ((hasDerivAt_id' t).const_sub (1 : ℝ)) h1SubPos.ne'
  have hSqrtId : (1 - t) / Real.sqrt (1 - t ^ 2) = Real.sqrt ((1 - t) / (1 + t)) := by
    have hS1Pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1SubPos
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.sqrt_mul h1SubPos.le,
      Real.sqrt_div h1SubPos.le, div_eq_div_iff
        (mul_ne_zero hS1Pos.ne' (Real.sqrt_pos.mpr h1AddPos).ne') (Real.sqrt_pos.mpr h1AddPos).ne']
    calc (1 - t) * Real.sqrt (1 + t)
        = Real.sqrt (1 - t) ^ 2 * Real.sqrt (1 + t) := by rw [Real.sq_sqrt h1SubPos.le]
      _ = Real.sqrt (1 - t) * (Real.sqrt (1 - t) * Real.sqrt (1 + t)) := by ring
  have hDerivEq : (-((2 / Real.pi) * (1 / Real.sqrt (1 - t ^ 2))) * (1 - t) -
        (1 - (2 / Real.pi) * Real.arcsin t) * (-1)) / (1 - t) ^ 2 =
      gwDerivNum t / (1 - t) ^ 2 := by
    dsimp only [gwDerivNum]; rw [← hSqrtId]; ring
  rw [← hDerivEq]; exact hQuot
private theorem hasDerivAt_gwDerivNum {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt gwDerivNum (-(2 / Real.pi) * t / (Real.sqrt (1 - t ^ 2) * (1 + t))) t := by
  have h1SubPos : 0 < 1 - t := sub_pos.mpr ht.2; have h1AddPos : 0 < 1 + t := by linarith [ht.1]
  have hSqPos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hQuotPos : 0 < (1 - t) / (1 + t) := div_pos h1SubPos h1AddPos
  have hRat : HasDerivAt (fun s : ℝ ↦ (1 - s) / (1 + s)) (-2 / (1 + t) ^ 2) t := by
    have hDiv := ((hasDerivAt_id' t).const_sub (1 : ℝ)).div
      ((hasDerivAt_id' t).const_add (1 : ℝ)) h1AddPos.ne'
    have hAlg : (-1 * (1 + t) - (1 - t) * 1) / (1 + t) ^ 2 = -2 / (1 + t) ^ 2 := by ring
    rwa [hAlg] at hDiv
  have hFull := (((Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne).const_mul (2 / Real.pi)).const_sub
    (1 : ℝ)).sub ((hRat.sqrt hQuotPos.ne').const_mul (2 / Real.pi))
  have hProdSqrt : Real.sqrt ((1 - t) / (1 + t)) * (1 + t) = Real.sqrt (1 - t ^ 2) := by
    rw [Real.sqrt_div h1SubPos.le, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
      Real.sqrt_mul h1SubPos.le, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr h1AddPos).ne']
    calc Real.sqrt (1 - t) * (1 + t)
        = Real.sqrt (1 - t) * Real.sqrt (1 + t) ^ 2 := by rw [Real.sq_sqrt h1AddPos.le]
      _ = Real.sqrt (1 - t) * Real.sqrt (1 + t) * Real.sqrt (1 + t) := by ring
  have hS2 : Real.sqrt ((1 - t) / (1 + t)) ≠ 0 := (Real.sqrt_pos.mpr hQuotPos).ne'
  have hA1 : 1 + t ≠ 0 := h1AddPos.ne'
  have hDerivEq : -((2 / Real.pi) * (1 / Real.sqrt (1 - t ^ 2))) -
        (2 / Real.pi) * ((-2 / (1 + t) ^ 2) / (2 * Real.sqrt ((1 - t) / (1 + t)))) =
      -(2 / Real.pi) * t / (Real.sqrt (1 - t ^ 2) * (1 + t)) := by
    rw [← hProdSqrt]; field_simp; ring
  rw [← hDerivEq]; exact hFull
private theorem continuousOn_gwDerivNum : ContinuousOn gwDerivNum (Ioc (-1 : ℝ) 1) := by
  intro t ht; refine ContinuousAt.continuousWithinAt ?_; unfold gwDerivNum
  exact (continuousAt_const.sub (continuousAt_const.mul Real.continuous_arcsin.continuousAt)).sub
    (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by linarith [ht.1]))))
private theorem strictMonoOn_gwDerivNum_Ioc : StrictMonoOn gwDerivNum (Ioc (-1 : ℝ) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc (-1) 0)
    (continuousOn_gwDerivNum.mono fun _ h ↦ ⟨h.1, by linarith [h.2]⟩) ?_
  intro s hs; rw [interior_Ioc] at hs; rw [(hasDerivAt_gwDerivNum ⟨hs.1, by linarith [hs.2]⟩).deriv]
  exact div_pos (by nlinarith [hs.2, show 0 < 2 / Real.pi by positivity])
    (mul_pos (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])) (by linarith [hs.1]))
private theorem gwDerivNum_pos_of_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 < gwDerivNum t := by
  have hAnti : StrictAntiOn gwDerivNum (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (continuousOn_gwDerivNum.mono fun _ h ↦ ⟨by linarith [h.1], h.2⟩) ?_
    intro s hs; rw [interior_Icc] at hs
    rw [(hasDerivAt_gwDerivNum ⟨by linarith [hs.1], hs.2⟩).deriv, neg_mul, neg_div,
      Left.neg_neg_iff]
    exact div_pos (mul_pos (by positivity) hs.1)
      (mul_pos (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])) (by linarith [hs.1]))
  have h1Val : gwDerivNum 1 = 0 := by simp [gwDerivNum, Real.arcsin_one]
  rw [← h1Val]; exact hAnti ⟨ht.1, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2
private theorem exists_unique_root_gwDerivNum :
    ∃! tStar ∈ Ioo (-1 : ℝ) 0, gwDerivNum tStar = 0 := by
  have hZeroPos : 0 < gwDerivNum 0 := by
    simp only [gwDerivNum, Real.arcsin_zero, mul_zero, sub_zero, add_zero, div_one, Real.sqrt_one,
      mul_one]
    rw [sub_pos, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  let a : ℝ := -1 + 1 / (Real.pi ^ 2 + 1)
  have haMem : a ∈ Ioo (-1 : ℝ) 0 := by
    have hPi : 0 < Real.pi := Real.pi_pos; have hDen : 1 < Real.pi ^ 2 + 1 := by nlinarith
    have hFracPos : 0 < 1 / (Real.pi ^ 2 + 1) := by positivity
    have hFracLt : 1 / (Real.pi ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr hDen
    simp only [a, mem_Ioo]; constructor <;> linarith
  have haNeg : gwDerivNum a < 0 := by
    have hRatio : (1 - a) / (1 + a) = 2 * Real.pi ^ 2 + 1 := by
      simp only [a]; have hNe : Real.pi ^ 2 + 1 ≠ 0 := by positivity
      field_simp; ring
    have hSqrtGt : Real.pi < Real.sqrt ((1 - a) / (1 + a)) := by
      calc Real.pi = Real.sqrt (Real.pi ^ 2) := (Real.sqrt_sq Real.pi_pos.le).symm
        _ < Real.sqrt ((1 - a) / (1 + a)) := by
          rw [hRatio]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [Real.pi_pos])
    have hTerm1 : 1 - (2 / Real.pi) * Real.arcsin a ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (Real.neg_pi_div_two_le_arcsin a)
        (by positivity : 0 ≤ 2 / Real.pi)
      have h2 : (2 / Real.pi) * -(Real.pi / 2) = -1 := by field_simp
      linarith
    have hTerm2 : 2 < (2 / Real.pi) * Real.sqrt ((1 - a) / (1 + a)) := by
      have h1 := mul_lt_mul_of_pos_left hSqrtGt (by positivity : 0 < 2 / Real.pi)
      have h2 : (2 / Real.pi) * Real.pi = 2 := div_mul_cancel₀ 2 Real.pi_ne_zero
      linarith
    simp only [gwDerivNum]; linarith
  obtain ⟨tStar, htStarIcc, htStarRoot⟩ := intermediate_value_Icc haMem.2.le
    (continuousOn_gwDerivNum.mono fun _ h ↦ ⟨lt_of_lt_of_le haMem.1 h.1, by linarith [h.2]⟩)
    ⟨haNeg.le, hZeroPos.le⟩
  have htStarIoo : tStar ∈ Ioo (-1 : ℝ) 0 :=
    ⟨lt_of_lt_of_le haMem.1 htStarIcc.1, lt_of_le_of_ne htStarIcc.2 (by rintro rfl; linarith)⟩
  refine ⟨tStar, ⟨htStarIoo, htStarRoot⟩, fun t ⟨htIoo, htRoot⟩ ↦ ?_⟩
  exact strictMonoOn_gwDerivNum_Ioc.injOn (Ioo_subset_Ioc_self htIoo)
    (Ioo_subset_Ioc_self htStarIoo) (htRoot.trans htStarRoot.symm)

/-- There exists a unique minimizer $t_{\mathrm{GW}} \in [-1, 1)$ of the Goemans–Williamson
ratio, and this minimizer lies strictly in the interior $(-1, 1)$. -/
theorem exists_unique_tGW :
    ∃! t ∈ Ico (-1 : ℝ) 1, gwRatio t = alphaGW ∧ t ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨tStar, ⟨htStarIoo, htStarRoot⟩, _⟩ := exists_unique_root_gwDerivNum
  have hAntiRatio : StrictAntiOn gwRatio (Icc (-1 : ℝ) tStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1) tStar)
      (continuousOn_gwRatio.mono (Icc_subset_Ico_right (by linarith [htStarIoo.2]))) ?_
    intro s hs; rw [interior_Icc] at hs
    rw [(hasDerivAt_gwRatio ⟨hs.1, by linarith [hs.2, htStarIoo.2]⟩).deriv]
    have hNumNeg : gwDerivNum s < 0 := by
      rw [← htStarRoot]; exact strictMonoOn_gwDerivNum_Ioc ⟨hs.1, by linarith [hs.2, htStarIoo.2]⟩
        (Ioo_subset_Ioc_self htStarIoo) hs.2
    exact div_neg_of_neg_of_pos hNumNeg (sq_pos_of_pos (by linarith [hs.2, htStarIoo.2]))
  have hMonoRatio : StrictMonoOn gwRatio (Ico tStar 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico tStar 1)
      (continuousOn_gwRatio.mono (Ico_subset_Ico_left htStarIoo.1.le)) ?_
    intro s hs; rw [interior_Ico] at hs
    rw [(hasDerivAt_gwRatio ⟨by linarith [htStarIoo.1, hs.1], hs.2⟩).deriv]
    have hNumPos : 0 < gwDerivNum s := by
      by_cases hs0 : s < 0
      · rw [← htStarRoot]; exact strictMonoOn_gwDerivNum_Ioc (Ioo_subset_Ioc_self htStarIoo)
          ⟨by linarith [htStarIoo.1, hs.1], hs0.le⟩ hs.1
      · exact gwDerivNum_pos_of_nonneg ⟨le_of_not_gt hs0, hs.2⟩
    exact div_pos hNumPos (sq_pos_of_pos (sub_pos.mpr hs.2))
  have htStarIco : tStar ∈ Ico (-1 : ℝ) 1 := ⟨htStarIoo.1.le, by linarith [htStarIoo.2]⟩
  have hMinAll : ∀ t ∈ Ico (-1 : ℝ) 1, gwRatio tStar ≤ gwRatio t := fun t ht ↦ by
    rcases le_total t tStar with hLe | hGe
    · exact hAntiRatio.antitoneOn ⟨ht.1, hLe⟩ (right_mem_Icc.mpr htStarIoo.1.le) hLe
    · exact hMonoRatio.monotoneOn (left_mem_Ico.mpr (by linarith [htStarIoo.2])) ⟨hGe, ht.2⟩ hGe
  have hEqAlpha : gwRatio tStar = alphaGW := le_antisymm
    (le_csInf ⟨gwRatio tStar, mem_image_of_mem gwRatio htStarIco⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hMinAll t ht))
    (alphaGW_le_gwRatio htStarIco)
  refine ⟨tStar, ⟨htStarIco, hEqAlpha, ⟨htStarIoo.1, by linarith [htStarIoo.2]⟩⟩, ?_⟩
  rintro t ⟨htIco, htEq, _⟩
  by_contra hNe
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · have hStrict := hAntiRatio ⟨htIco.1, hLt.le⟩ (right_mem_Icc.mpr htStarIoo.1.le) hLt; linarith
  · have hStrict := hMonoRatio (left_mem_Ico.mpr (by linarith [htStarIoo.2]))
      ⟨hGt.le, htIco.2⟩ hGt; linarith

/-- The unique minimizer $t_{\mathrm{GW}} \in (-1, 1)$ achieving $\alpha_{\mathrm{GW}}$. -/
def tGW : ℝ := Classical.choose exists_unique_tGW

/-- The Goemans–Williamson minimizer lies strictly in $(-1, 1)$. -/
theorem tGW_mem_Ioo : tGW ∈ Ioo (-1 : ℝ) 1 := (Classical.choose_spec exists_unique_tGW).1.2.2

/-- The Goemans–Williamson ratio attains $\alpha_{\mathrm{GW}}$ at $t_{\mathrm{GW}}$. -/
theorem gwRatio_tGW_eq_alphaGW : gwRatio tGW = alphaGW :=
  (Classical.choose_spec exists_unique_tGW).1.2.1

/-! ### Feasibility of $K_{\mathrm{GW}}$ and the lower bound $\alpha_{\mathrm{GW}} \le \alpha_n$ -/

/-- For $n \ge 2$, the Goemans–Williamson kernel $K_{\mathrm{GW}}$ belongs to the spherical cut
polytope $\mathrm{CUT}_\square(S^{n-1})$. -/
theorem gwKernel_mem_sphereCutPolytope {n : ℕ} (hn : 2 ≤ n) :
    gwKernel ∈ sphereCutPolytope n := by
  obtain ⟨e⟩ := UnitSphere.nonempty (by omega : 1 ≤ n)
  have hEq : reynoldsOp n (outerSelf (gwCutFn e)) = gwKernel := by
    funext x y; exact reynoldsOp_gwCutFn_eq_gwKernel hn e x y
  rw [← hEq]
  refine mem_sphereCutPolytope_reynoldsOp_outerSelf (by omega : 1 ≤ n) ?_ (fun x ↦ ?_)
  · unfold gwCutFn
    exact Measurable.ite (isClosed_le continuous_const
      (continuous_const.inner continuous_subtype_val)).measurableSet
      measurable_const measurable_const
  · simp only [gwCutFn]; split_ifs <;> simp

/-- For every $n$, the Goemans–Williamson kernel $K_{\mathrm{GW}}$ is orthogonally invariant. -/
theorem gwKernel_isOrthoInvariant (n : ℕ) : IsOrthoInvariant n (gwKernel (n := n)) := fun T x y ↦ by
  simp only [gwKernel, LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.inner_map_map]

/-- Univariate inner-product profile of the Goemans–Williamson kernel on $[-1, 1]$ for
$n \ge 2$. -/
theorem kernelProfile_gwKernel {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    kernelProfile n gwKernel t = (2 / Real.pi) * Real.arcsin t := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let x₀ : UnitSphere n := ⟨EuclideanSpace.single i₀ 1,
    mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one i₀)⟩
  let yₜ : UnitSphere n :=
    ⟨t • EuclideanSpace.single i₀ 1 + Real.sqrt (1 - t ^ 2) • EuclideanSpace.single i₁ 1,
      mem_sphere_zero_iff_norm.mpr (norm_smul_single_add_smul_single hi01 (by
        rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; ring))⟩
  have hInner : ⟪(x₀ : EuclideanSpace ℝ (Fin n)), (yₜ : EuclideanSpace ℝ (Fin n))⟫ = t := by
    simp only [x₀, yₜ, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left,
      PiLp.single_apply, hi01, ↓reduceIte, RCLike.conj_to_real, mul_one, mul_zero, add_zero]
  rw [← hInner, ← kernelProfile_inner_eq hn (gwKernel_isOrthoInvariant n) x₀ yₜ]
  simp only [gwKernel, hInner]

/-- For $n \ge 2$, the pair $(K_{\mathrm{GW}}, \alpha_{\mathrm{GW}})$ is feasible for the
factor-revealing optimization problem for $\alpha_n$. -/
theorem isMainFeasible_gwKernel {n : ℕ} (hn : 2 ≤ n) : IsMainFeasible n gwKernel alphaGW := by
  refine ⟨gwKernel_mem_sphereCutPolytope hn, gwKernel_isOrthoInvariant n, fun t ht ↦ ?_⟩
  rw [kernelProfile_gwKernel hn ht]; exact one_sub_gwKernel_ge_alphaGW ht

/-- **Goemans–Williamson lower bound on the integrality ratio**: for every $n \ge 2$,
$\alpha_{\mathrm{GW}} \le \alpha_n$. -/
theorem alphaGW_le_integralityRatio {n : ℕ} (hn : 2 ≤ n) : alphaGW ≤ integralityRatio n :=
  main_upper_bound hn (isMainFeasible_gwKernel hn)

end Papers.arxiv_1808_02346
