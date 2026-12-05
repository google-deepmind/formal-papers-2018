module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manor Mendel, "A Simple proof of
   Johnson-Lindenstrauss extension theorem", arXiv:1803.03606, https://arxiv.org/abs/1803.03606,
   DOI: https://doi.org/10.1080/00029890.2019.1642071. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_1803_03606.GaussianMaxSq
import Papers.arxiv_1803_03606.LipschitzFinite
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Johnson--Lindenstrauss Lipschitz Extension Theorem

Formalizes Manor Mendel's proof of the Johnson--Lindenstrauss Lipschitz extension theorem via
Gaussian linear isometric embeddings into $L^2(\Omega)$, pointwise finite-domain McShane extensions,
orthogonal projection onto the Gaussian image, and the logarithmic upper bound on the expected
maximum of arbitrarily dependent squared standard Gaussians.

## Main declarations

* `Papers.arxiv_1803_03606.stdGaussianPiMeasure`,
  `Papers.arxiv_1803_03606.gaussianLinearRV`,
  `Papers.arxiv_1803_03606.gaussianLinearIsometry`: product standard Gaussian space
  $\Omega = \mathbb{R}^n$ and linear isometric embedding
  $k : \mathbb{R}^n \to_{\mathrm{li}} L^2(\Omega)$ given by $x \mapsto \sum_{i=1}^n x_i g_i$.
* `Papers.arxiv_1803_03606.exists_extension_euclidean`: Johnson--Lindenstrauss extension into
  $\mathbb{R}^n$ with explicit constant $4 \sqrt{\log n}$.
* `Papers.arxiv_1803_03606.johnson_lindenstrauss_extension`: main theorem for any finite subset
  $T \subset X$ of a metric space and any real Hilbert space $\mathcal{H}$, producing an extension
  $F : X \to \mathcal{H}$ with $F|_T = f$ and
  $\mathrm{Lip}(F) \le 4 \sqrt{\log |T|} \cdot \mathrm{Lip}(f)$.
* `Papers.arxiv_1803_03606.exists_const_johnson_lindenstrauss_extension`: existential-constant
  formulation $\exists C > 0$ across arbitrary metric spaces and real Hilbert spaces.
* `Papers.arxiv_1803_03606.exists_nontrivial_johnson_lindenstrauss_extension_witness`:
  intended-domain non-vacuity witness on a non-collinear $3$-point subset of $\mathbb{R}^3$.

## Source correspondence

* `main.tex` (`arXiv:1803.03606`):
  - Lines 37–39 (Theorem 1): `johnson_lindenstrauss_extension`,
    `exists_const_johnson_lindenstrauss_extension`.
  - Lines 49–102 (Proof of Theorem 1): `gaussianLinearIsometry`,
    `exists_extension_euclidean`, `johnson_lindenstrauss_extension`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1803_03606

section GaussianIsometry

/-- Product standard Gaussian probability measure on `Fin n → ℝ`. -/
noncomputable def stdGaussianPiMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1

private instance instIsProbabilityMeasureStdGaussianPi (n : ℕ) :
    IsProbabilityMeasure (stdGaussianPiMeasure n) := by
  dsimp only [stdGaussianPiMeasure]
  infer_instance

private lemma continuous_finset_sum_real {Ω ι : Type*} [TopologicalSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sup'_real {Ω ι : Type*} [TopologicalSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i t hi ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf i (Finset.mem_singleton_self i)
    · simp_rw [Finset.sup'_insert ht]
      exact (hf i (Finset.mem_insert_self i t)).max
        (ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Random variable `ω ↦ ∑ i, x i * ω i` associated with `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gaussianLinearRV {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ω : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * ω i

private lemma continuous_gaussianLinearRV {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (gaussianLinearRV x) :=
  continuous_finset_sum_real Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma hasLaw_gaussianLinearRV {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasLaw (gaussianLinearRV x) (gaussianReal 0 (‖x‖₊ ^ 2)) (stdGaussianPiMeasure n) := by
  let μ := stdGaussianPiMeasure n
  have hindep : iIndepFun (fun (j : Fin n) (ω : Fin n → ℝ) ↦ x j * ω j) μ := by
    have hpi : iIndepFun (fun (j : Fin n) (ω : Fin n → ℝ) ↦ ω j) μ :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    simpa [Function.comp_def] using hpi.comp (fun j (t : ℝ) ↦ x j * t) (fun _ ↦ by fun_prop)
  have hlaw : ∀ j : Fin n,
      HasLaw (fun ω : Fin n → ℝ ↦ x j * ω j) (gaussianReal 0 (‖x j‖₊ ^ 2)) μ := fun j ↦ by
    have hcoord : HasLaw (fun ω : Fin n → ℝ ↦ ω j) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    have hm := gaussianReal_const_mul hcoord (x j)
    have hvj : NNReal.mk ((x j) ^ 2) (sq_nonneg _) * 1 = ‖x j‖₊ ^ 2 := by
      apply NNReal.coe_injective
      simp [coe_nnNorm, Real.norm_eq_abs, sq_abs]
    simpa only [mul_zero, hvj] using hm
  have hsum : ∀ s : Finset (Fin n),
      HasLaw (∑ j ∈ s, fun ω : Fin n → ℝ ↦ x j * ω j)
        (gaussianReal (∑ _j ∈ s, (0 : ℝ)) (∑ j ∈ s, ‖x j‖₊ ^ 2)) μ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
    | @insert j t hj ih =>
      have hadd :=
        (hindep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hlaw i).aemeasurable) hj).symm.hasLaw_add
          (hlaw j) ih
      rw [gaussianReal_conv_gaussianReal] at hadd
      simpa only [Finset.sum_insert hj] using hadd
  have heq : gaussianLinearRV x = ∑ j : Fin n, fun ω : Fin n → ℝ ↦ x j * ω j := by
    ext ω
    simp [gaussianLinearRV]
  have hvar : (∑ j : Fin n, ‖x j‖₊ ^ 2) = ‖x‖₊ ^ 2 := by
    apply NNReal.coe_injective
    push_cast
    simp only [EuclideanSpace.norm_sq_eq]
  rw [heq]
  simpa only [Finset.sum_const_zero, hvar] using hsum Finset.univ

private lemma hasLaw_gaussianLinearRV_div_norm {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    HasLaw (fun ω ↦ gaussianLinearRV x ω / ‖x‖) (gaussianReal 0 1) (stdGaussianPiMeasure n) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hunit : ‖‖x‖⁻¹ • x‖₊ ^ 2 = (1 : ℝ≥0) := by
    ext
    simp only [NNReal.coe_pow, coe_nnNorm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      NNReal.coe_one]
    field_simp [hnorm_pos.ne']
  have heq : (fun ω ↦ gaussianLinearRV x ω / ‖x‖) = gaussianLinearRV (‖x‖⁻¹ • x) := by
    ext ω
    simp only [gaussianLinearRV, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  simpa only [hunit] using hasLaw_gaussianLinearRV (‖x‖⁻¹ • x)

private lemma memLp_gaussianLinearRV {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    MemLp (gaussianLinearRV x) 2 (stdGaussianPiMeasure n) := by
  have hlaw := hasLaw_gaussianLinearRV x
  have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (‖x‖₊ ^ 2)) := memLp_id_gaussianReal 2
  rw [← hlaw.map_eq] at hid
  exact (memLp_map_measure_iff hid.aestronglyMeasurable hlaw.aemeasurable).mp hid

private lemma integral_sq_gaussianLinearRV {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, (gaussianLinearRV x ω) ^ 2 ∂(stdGaussianPiMeasure n) = ‖x‖ ^ 2 := by
  have hlaw := hasLaw_gaussianLinearRV x
  have hint :
      ∫ ω, (gaussianLinearRV x ω) ^ 2 ∂(stdGaussianPiMeasure n) =
        ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 (‖x‖₊ ^ 2)) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2) (Measure.map (gaussianLinearRV x)
        (stdGaussianPiMeasure n)) := by
      rw [hlaw.map_eq]
      exact (continuous_pow 2).aestronglyMeasurable
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hmeas]
  rw [hint, TauCeti.Probability.integral_sq_gaussianReal]
  simp

/-- Linear isometric embedding `k : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] Lp ℝ 2 (stdGaussianPiMeasure n)`
sending `(x_1, …, x_n)` to `∑ i, x_i g_i`. -/
noncomputable def gaussianLinearIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] Lp ℝ 2 (stdGaussianPiMeasure n) where
  toFun x := (memLp_gaussianLinearRV x).toLp (gaussianLinearRV x)
  map_add' x y := by
    have hfun : gaussianLinearRV (x + y) = gaussianLinearRV x + gaussianLinearRV y := by
      ext ω
      simp [gaussianLinearRV, add_mul, Finset.sum_add_distrib]
    have hlp :
        (memLp_gaussianLinearRV (x + y)).toLp (gaussianLinearRV (x + y)) =
          ((memLp_gaussianLinearRV x).add (memLp_gaussianLinearRV y)).toLp
            (gaussianLinearRV x + gaussianLinearRV y) := by
      simp_rw [hfun]
    rw [hlp, MemLp.toLp_add]
  map_smul' c x := by
    have hfun : gaussianLinearRV (c • x) = c • gaussianLinearRV x := by
      ext ω
      simp only [gaussianLinearRV, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hlp :
        (memLp_gaussianLinearRV (c • x)).toLp (gaussianLinearRV (c • x)) =
          ((memLp_gaussianLinearRV x).const_smul c).toLp (c • gaussianLinearRV x) := by
      simp_rw [hfun]
    rw [hlp, MemLp.toLp_const_smul]
    rfl
  norm_map' x := by
    change ‖(memLp_gaussianLinearRV x).toLp (gaussianLinearRV x)‖ = ‖x‖
    have hsq : ‖(memLp_gaussianLinearRV x).toLp (gaussianLinearRV x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [MeasureTheory.MemLp.norm_toLp_sq]
      simpa only [Real.norm_eq_abs, sq_abs] using integral_sq_gaussianLinearRV x
    nlinarith [norm_nonneg ((memLp_gaussianLinearRV x).toLp (gaussianLinearRV x)), norm_nonneg x]

end GaussianIsometry

section EuclideanCase

private lemma completeSpace_of_linearIsometryEquiv {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [CompleteSpace E] (e : E ≃ₗᵢ[ℝ] F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have huE : CauchySeq (fun n ↦ e.symm (u n)) := by
    rw [cauchySeq_iff_le_tendsto_0] at hu ⊢
    simpa only [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] using hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete huE
  refine ⟨e x, ?_⟩
  have hcomp : Tendsto (fun n ↦ e (e.symm (u n))) atTop (𝓝 (e x)) :=
    (e.continuous.tendsto x).comp hx
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hcomp

private lemma offDiag_card_ge_two {T : Type*} [Fintype T] (hT : 2 ≤ Fintype.card T) :
    2 ≤ (Finset.univ : Finset T).offDiag.card := by
  rw [Finset.offDiag_card, Finset.card_univ]
  have hmul : 2 * Fintype.card T ≤ Fintype.card T * Fintype.card T :=
    Nat.mul_le_mul_right _ hT
  omega

private lemma offDiag_card_le_sq {T : Type*} [Fintype T] :
    (Finset.univ : Finset T).offDiag.card ≤ Fintype.card T ^ 2 := by
  rw [Finset.offDiag_card, sq]
  exact Nat.sub_le _ _

private lemma exists_extension_euclidean_of_card_ge_two {X : Type*} [MetricSpace X]
    (T : Set X) [Fintype T] (hT : 2 ≤ Fintype.card T)
    (f : T → EuclideanSpace ℝ (Fin (Fintype.card T))) (hf : Metric.lipschitzSeminorm f ≤ 1) :
    ∃ F : X → EuclideanSpace ℝ (Fin (Fintype.card T)),
      (∀ t : T, F t = f t) ∧ Metric.IsLipschitz F ∧
        Metric.lipschitzSeminorm F ≤ 4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) := by
  let n : ℕ := Fintype.card T
  let μ : Measure (Fin n → ℝ) := stdGaussianPiMeasure n
  let uω : (Fin n → ℝ) → T → ℝ := fun ω t ↦ gaussianLinearRV (f t) ω
  let Lω : (Fin n → ℝ) → ℝ := fun ω ↦ Metric.lipschitzSeminorm (uω ω)
  let Uω : (Fin n → ℝ) → X → ℝ := fun ω x ↦ mcshaneExt T (uω ω) (Lω ω) x
  have hLω_eq : ∀ ω, Lω ω =
      (Finset.univ : Finset T).offDiag.sup' (offDiag_univ_nonempty hT)
        (fun p ↦ dist (uω ω p.1) (uω ω p.2) / dist p.1 p.2) :=
    fun ω ↦ lipschitzSeminorm_eq_finset_sup'_of_finite hT (uω ω)
  have hLω_cont : Continuous Lω := by
    have hcont : Continuous fun ω : Fin n → ℝ ↦
        (Finset.univ : Finset T).offDiag.sup' (offDiag_univ_nonempty hT)
          (fun p ↦ dist (uω ω p.1) (uω ω p.2) / dist p.1 p.2) :=
      continuous_finset_sup'_real (offDiag_univ_nonempty hT) fun p _ ↦
        ((continuous_gaussianLinearRV (f p.1)).dist
          (continuous_gaussianLinearRV (f p.2))).div_const _
    simpa only [← hLω_eq] using hcont
  have hUω_cont : ∀ x : X, Continuous (fun ω ↦ Uω ω x) := fun x ↦
    continuous_mcshaneExt T (fun t ↦ continuous_gaussianLinearRV (f t)) hLω_cont x
  let Pair := {p : T × T // p ∈ (Finset.univ : Finset T).offDiag}
  have hPair_card_eq : Fintype.card Pair = (Finset.univ : Finset T).offDiag.card :=
    Fintype.card_coe _
  have hPair_card_ge : 2 ≤ Fintype.card Pair := by
    rw [hPair_card_eq]
    exact offDiag_card_ge_two hT
  have hPair_nonempty : Nonempty Pair := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by omega
  let G : Pair → (Fin n → ℝ) → ℝ := fun p ω ↦
    if h : f p.1.1 ≠ f p.1.2 then
      gaussianLinearRV (f p.1.1 - f p.1.2) ω / ‖f p.1.1 - f p.1.2‖
    else
      ω ⟨0, hn_pos⟩
  have hG_law : ∀ p : Pair, HasLaw (G p) (gaussianReal 0 1) μ := by
    intro p
    dsimp only [G]
    split_ifs with hne
    · exact hasLaw_gaussianLinearRV_div_norm (sub_ne_zero.mpr hne)
    · let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn_pos⟩ (1 : ℝ))
      have he0_norm : ‖e0‖₊ ^ 2 = (1 : ℝ≥0) := by
        ext
        simp [e0]
      have h0 : HasLaw (gaussianLinearRV e0) (gaussianReal 0 1) μ := by
        simpa only [he0_norm] using hasLaw_gaussianLinearRV e0
      have heq : (fun ω : Fin n → ℝ ↦ ω ⟨0, hn_pos⟩) = gaussianLinearRV e0 := by
        ext ω
        simp [gaussianLinearRV, Pi.single_apply, e0]
      rwa [heq]
  let Gmax : (Fin n → ℝ) → ℝ := fun ω ↦
    Finset.univ.sup' Finset.univ_nonempty (fun p : Pair ↦ G p ω ^ 2)
  have hLω_sq_le_Gmax : ∀ ω, (Lω ω) ^ 2 ≤ Gmax ω := by
    intro ω
    have hL_nonneg : 0 ≤ Lω ω := Metric.lipschitzSeminorm_nonneg (uω ω)
    rw [hLω_eq ω]
    have hsup_le :
        (Finset.univ : Finset T).offDiag.sup' (offDiag_univ_nonempty hT)
          (fun p ↦ dist (uω ω p.1) (uω ω p.2) / dist p.1 p.2) ≤ √(Gmax ω) := by
      refine Finset.sup'_le _ _ fun p hp ↦ ?_
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hdist_pos : 0 < dist p.1 p.2 := dist_pos.mpr hp_ne
      let p' : Pair := ⟨p, hp⟩
      have hGp_le : G p' ω ^ 2 ≤ Gmax ω :=
        Finset.le_sup' (fun q : Pair ↦ G q ω ^ 2) (Finset.mem_univ p')
      have habs_Gp : |G p' ω| ≤ √(Gmax ω) := by
        calc |G p' ω| = √(G p' ω ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ √(Gmax ω) := Real.sqrt_le_sqrt hGp_le
      refine le_trans ?_ habs_Gp
      by_cases hfp : f p.1 = f p.2
      · have hzero : uω ω p.1 = uω ω p.2 := by simp [uω, hfp]
        simp [hzero]
      · have hfp_pos : 0 < ‖f p.1 - f p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hfp)
        have hfp_le_dist : ‖f p.1 - f p.2‖ ≤ dist p.1 p.2 := by
          have h1 := dist_le_lipschitzSeminorm_mul_of_finite f p.1 p.2
          rw [dist_eq_norm] at h1
          exact h1.trans (mul_le_of_le_one_left dist_nonneg hf)
        have hnum_eq : dist (uω ω p.1) (uω ω p.2) =
            |gaussianLinearRV (f p.1 - f p.2) ω| := by
          rw [Real.dist_eq]
          congr 1
          simp [uω, gaussianLinearRV, sub_mul, Finset.sum_sub_distrib]
        have hGp_eq : |G p' ω| =
            |gaussianLinearRV (f p.1 - f p.2) ω| / ‖f p.1 - f p.2‖ := by
          dsimp only [p', G]
          rw [dite_eq_left hfp, abs_div, abs_norm]
        rw [hnum_eq, hGp_eq]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hfp_pos hfp_le_dist
    have hsq := mul_self_le_mul_self (by rwa [← hLω_eq ω]) hsup_le
    have hGmax_nn : 0 ≤ Gmax ω := by
      obtain ⟨p₀⟩ := hPair_nonempty
      exact le_trans (sq_nonneg _) (Finset.le_sup' (fun q : Pair ↦ G q ω ^ 2) (Finset.mem_univ p₀))
    rwa [← sq, ← sq, Real.sq_sqrt hGmax_nn] at hsq
  have hGmax_int : Integrable Gmax μ := integrable_sup'_sq_of_hasLaw_gaussianReal hG_law
  have hLω_sq_int : Integrable (fun ω ↦ (Lω ω) ^ 2) μ := by
    refine hGmax_int.mono' (hLω_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hLω_sq_le_Gmax ω
  have hLω_sq_integral_le : ∫ ω, (Lω ω) ^ 2 ∂μ ≤ 16 * Real.log (n : ℝ) := by
    have hle1 : ∫ ω, (Lω ω) ^ 2 ∂μ ≤ ∫ ω, Gmax ω ∂μ :=
      integral_mono hLω_sq_int hGmax_int hLω_sq_le_Gmax
    have hle2 : ∫ ω, Gmax ω ∂μ ≤ 8 * Real.log (Fintype.card Pair : ℝ) :=
      integral_sup'_sq_le_mul_log hG_law hPair_card_ge
    have hcard_le : (Fintype.card Pair : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [hPair_card_eq]
      exact_mod_cast offDiag_card_le_sq (T := T)
    have hcard_pos : (0 : ℝ) < (Fintype.card Pair : ℝ) := by
      have : 0 < Fintype.card Pair := by omega
      exact_mod_cast this
    have hlog_le : Real.log (Fintype.card Pair : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log (Fintype.card Pair : ℝ)
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hcard_pos hcard_le
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    linarith
  have hT_nonempty : Nonempty T := Fintype.card_pos_iff.mp hn_pos
  obtain ⟨t₀⟩ := hT_nonempty
  have hUω_memLp : ∀ x : X, MemLp (fun ω ↦ Uω ω x) 2 μ := by
    intro x
    have hae : AEStronglyMeasurable (fun ω ↦ Uω ω x) (stdGaussianPiMeasure n) :=
      (hUω_cont x).aestronglyMeasurable
    have hlt : eLpNorm (fun ω ↦ Uω ω x) 2 μ < ∞ := by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) (hf := hae)]
      have hdom_int : Integrable (fun ω ↦
          2 * (gaussianLinearRV (f t₀) ω) ^ 2 + 2 * (dist x t₀.1) ^ 2 * (Lω ω) ^ 2) μ :=
        ((memLp_gaussianLinearRV (f t₀)).integrable_sq.const_mul 2).add
          (hLω_sq_int.const_mul (2 * (dist x t₀.1) ^ 2))
      have hsq_int : Integrable (fun ω ↦ ‖Uω ω x‖ ^ 2) μ := by
        refine hdom_int.mono' ((hUω_cont x).norm.pow 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        have hL_nn : 0 ≤ Lω ω := Metric.lipschitzSeminorm_nonneg (uω ω)
        have hq : ∀ s t : T, |uω ω s - uω ω t| ≤ Lω ω * dist s t := fun s t ↦ by
          simpa [Real.dist_eq] using dist_le_lipschitzSeminorm_mul_of_finite (uω ω) s t
        have habs := abs_mcshaneExt_le hL_nn hq t₀ x
        have hnonneg : 0 ≤ |Uω ω x| := abs_nonneg _
        have h1 : |Uω ω x| ^ 2 ≤ (|uω ω t₀| + Lω ω * dist x t₀.1) ^ 2 :=
          pow_le_pow_left₀ hnonneg habs 2
        have h2 : (|uω ω t₀| + Lω ω * dist x t₀.1) ^ 2 ≤
            2 * |uω ω t₀| ^ 2 + 2 * (Lω ω * dist x t₀.1) ^ 2 := by
          nlinarith [sq_nonneg (|uω ω t₀| - Lω ω * dist x t₀.1)]
        calc |Uω ω x| ^ 2
            ≤ 2 * |uω ω t₀| ^ 2 + 2 * (Lω ω * dist x t₀.1) ^ 2 := h1.trans h2
          _ = 2 * (gaussianLinearRV (f t₀) ω) ^ 2 + 2 * (dist x t₀.1) ^ 2 * (Lω ω) ^ 2 := by
              rw [sq_abs]
              ring
      have hfin := hsq_int.hasFiniteIntegral
      simp only [HasFiniteIntegral, ENNReal.toReal_ofNat] at hfin ⊢
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hfin
      simp
    exact hlt
  let U : X → Lp ℝ 2 μ := fun x ↦ (hUω_memLp x).toLp (fun ω ↦ Uω ω x)
  have hU_on : ∀ t : T, U t.1 = gaussianLinearIsometry n (f t) := by
    intro t
    have hfun : (fun ω ↦ Uω ω t.1) = gaussianLinearRV (f t) := by
      ext ω
      have hq : ∀ s r : T, |uω ω s - uω ω r| ≤ Lω ω * dist s r := fun s r ↦ by
        simpa [Real.dist_eq] using dist_le_lipschitzSeminorm_mul_of_finite (uω ω) s r
      exact mcshaneExt_eq_on hq t
    dsimp only [U, gaussianLinearIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [hfun]
  have hU_lip : ∀ x y : X, ‖U x - U y‖ ≤ 4 * Real.sqrt (Real.log (n : ℝ)) * dist x y := by
    intro x y
    have hsub : U x - U y =
        ((hUω_memLp x).sub (hUω_memLp y)).toLp (fun ω ↦ Uω ω x - Uω ω y) :=
      (MemLp.toLp_sub (hUω_memLp x) (hUω_memLp y)).symm
    have hsub_int : Integrable (fun ω ↦ ‖Uω ω x - Uω ω y‖ ^ 2) μ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
        ((hUω_memLp x).sub (hUω_memLp y)).integrable_sq
    have hsq : ‖U x - U y‖ ^ 2 ≤ (4 * Real.sqrt (Real.log (n : ℝ)) * dist x y) ^ 2 := by
      rw [hsub, MeasureTheory.MemLp.norm_toLp_sq]
      have hint_le :
          ∫ ω, ‖Uω ω x - Uω ω y‖ ^ 2 ∂μ ≤ ∫ ω, (dist x y) ^ 2 * (Lω ω) ^ 2 ∂μ := by
        refine integral_mono hsub_int (hLω_sq_int.const_mul _) fun ω ↦ ?_
        rw [Real.norm_eq_abs]
        have hL_nn : 0 ≤ Lω ω := Metric.lipschitzSeminorm_nonneg (uω ω)
        have h1 : |Uω ω x - Uω ω y| ≤ Lω ω * dist x y := by
          dsimp only [Uω]
          rw [← Real.dist_eq]
          exact (lipschitzWith_mcshaneExt T (uω ω) hL_nn).dist_le_mul x y
        calc |Uω ω x - Uω ω y| ^ 2
            ≤ (Lω ω * dist x y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (dist x y) ^ 2 * (Lω ω) ^ 2 := by ring
      rw [integral_const_mul] at hint_le
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      calc ∫ ω, ‖Uω ω x - Uω ω y‖ ^ 2 ∂μ
          ≤ (dist x y) ^ 2 * ∫ ω, (Lω ω) ^ 2 ∂μ := hint_le
        _ ≤ (dist x y) ^ 2 * (16 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hLω_sq_integral_le (sq_nonneg _)
        _ = (4 * Real.sqrt (Real.log (n : ℝ)) * dist x y) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn]
            ring
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hrhs_nn : 0 ≤ 4 * Real.sqrt (Real.log (n : ℝ)) * dist x y := by positivity
    nlinarith [norm_nonneg (U x - U y)]
  let k := gaussianLinearIsometry n
  let K : Submodule ℝ (Lp ℝ 2 μ) := LinearMap.range k.toLinearMap
  let kRange : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] K :=
    { toLinearMap := k.toLinearMap.rangeRestrict
      norm_map' := fun x ↦ k.norm_map x }
  have hkRange_surj : Function.Surjective kRange := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let eK : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] K :=
    LinearIsometryEquiv.ofSurjective kRange hkRange_surj
  have : CompleteSpace K := completeSpace_of_linearIsometryEquiv eK
  let P : Lp ℝ 2 μ →L[ℝ] K := K.orthogonalProjectionOnto
  let F : X → EuclideanSpace ℝ (Fin n) := fun x ↦ eK.symm (P (U x))
  have hF_lip : ∀ x y : X, dist (F x) (F y) ≤ 4 * Real.sqrt (Real.log (n : ℝ)) * dist x y := by
    intro x y
    rw [dist_eq_norm]
    have hstep : ‖F x - F y‖ = ‖P (U x - U y)‖ := by
      dsimp only [F]
      rw [← map_sub, LinearIsometryEquiv.norm_map, ← map_sub]
    have hproj : ‖P (U x - U y)‖ ≤ ‖U x - U y‖ := by
      simpa only [one_mul] using
        ContinuousLinearMap.le_of_opNorm_le P (Submodule.orthogonalProjectionOnto_norm_le K)
          (U x - U y)
    rw [hstep]
    exact hproj.trans (hU_lip x y)
  refine ⟨F, ?_, Metric.isLipschitz_iff_exists_real.mpr
    ⟨4 * Real.sqrt (Real.log (n : ℝ)), by positivity, hF_lip⟩,
    Metric.lipschitzSeminorm_le_of_forall (by positivity) hF_lip⟩
  intro t
  have hPU : P (U t.1) = eK (f t) := by
    have heq : U t.1 = (eK (f t) : Lp ℝ 2 μ) := hU_on t
    rw [heq]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (eK (f t))
  simp [F, hPU]

private lemma exists_extension_euclidean_unit {X : Type*} [MetricSpace X]
    (T : Set X) [Fintype T]
    (f : T → EuclideanSpace ℝ (Fin (Fintype.card T))) (hf : Metric.lipschitzSeminorm f ≤ 1) :
    ∃ F : X → EuclideanSpace ℝ (Fin (Fintype.card T)),
      (∀ t : T, F t = f t) ∧ Metric.IsLipschitz F ∧
        Metric.lipschitzSeminorm F ≤ 4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) := by
  by_cases hcard : 2 ≤ Fintype.card T
  · exact exists_extension_euclidean_of_card_ge_two T hcard f hf
  · have hle1 : Fintype.card T ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (Fintype.card T) with h0 | hpos
    · have : IsEmpty T := Fintype.card_eq_zero_iff.mp h0
      refine ⟨fun _ ↦ 0, fun t ↦ IsEmpty.elim this t, Metric.isLipschitz_const 0, ?_⟩
      simp
    · have h1 : Fintype.card T = 1 := by omega
      have : Subsingleton T := Fintype.card_le_one_iff_subsingleton.mp hle1
      obtain ⟨t₀⟩ := Fintype.card_pos_iff.mp hpos
      refine ⟨fun _ ↦ f t₀, fun t ↦ congrArg f (Subsingleton.elim t₀ t),
        Metric.isLipschitz_const (f t₀), ?_⟩
      simp [h1]

/-- Johnson--Lindenstrauss extension into `EuclideanSpace ℝ (Fin (Fintype.card T))` with explicit
constant `4 * √(log (Fintype.card T))`. -/
theorem exists_extension_euclidean {X : Type*} [MetricSpace X]
    (T : Set X) [Fintype T] (f : T → EuclideanSpace ℝ (Fin (Fintype.card T))) :
    ∃ F : X → EuclideanSpace ℝ (Fin (Fintype.card T)),
      (∀ t : T, F t = f t) ∧ Metric.IsLipschitz F ∧
        Metric.lipschitzSeminorm F ≤
          4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * Metric.lipschitzSeminorm f := by
  let L : ℝ := Metric.lipschitzSeminorm f
  have hL_nn : 0 ≤ L := Metric.lipschitzSeminorm_nonneg f
  rcases eq_or_lt_of_le hL_nn with hL0 | hLpos
  · have hconst : ∀ s t : T, f s = f t :=
      (Metric.lipschitzSeminorm_eq_zero_iff_const (isLipschitz_of_finite f)).mp hL0.symm
    by_cases hne : Nonempty T
    · obtain ⟨t₀⟩ := hne
      refine ⟨fun _ ↦ f t₀, fun t ↦ hconst t₀ t, Metric.isLipschitz_const (f t₀), ?_⟩
      change Metric.lipschitzSeminorm (fun _ : X ↦ f t₀) ≤
        4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * L
      rw [← hL0]
      simp
    · have : IsEmpty T := not_nonempty_iff.mp hne
      refine ⟨fun _ ↦ 0, fun t ↦ IsEmpty.elim this t, Metric.isLipschitz_const 0, ?_⟩
      change Metric.lipschitzSeminorm (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin (Fintype.card T)))) ≤
        4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * L
      rw [← hL0]
      simp
  · let f₁ : T → EuclideanSpace ℝ (Fin (Fintype.card T)) := L⁻¹ • f
    have hf₁_lip : Metric.lipschitzSeminorm f₁ ≤ 1 := by
      dsimp only [f₁]
      rw [Metric.lipschitzSeminorm_smul, abs_inv, abs_of_pos hLpos]
      have hmul : L⁻¹ * L = 1 := inv_mul_cancel₀ hLpos.ne'
      exact hmul.le
    obtain ⟨F₁, hF₁_on, hF₁_isLip, hF₁_seminorm⟩ := exists_extension_euclidean_unit T f₁ hf₁_lip
    refine ⟨L • F₁, ?_, hF₁_isLip.smul L, ?_⟩
    · intro t
      simp only [Pi.smul_apply, hF₁_on t, f₁, smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
    · rw [Metric.lipschitzSeminorm_smul, abs_of_pos hLpos]
      calc L * Metric.lipschitzSeminorm F₁
          ≤ L * (4 * Real.sqrt (Real.log (Fintype.card T : ℝ))) :=
            mul_le_mul_of_nonneg_left hF₁_seminorm hL_nn
        _ = 4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * L := by ring

end EuclideanCase

section GeneralHilbertSpace

private noncomputable def padEuclidean {k n : ℕ} (hk : k ≤ n) :
    EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun j : Fin n ↦ if hj : j.1 < k then y ⟨j.1, hj⟩ else 0
  map_add' x y := by
    ext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' y := by
    change ‖WithLp.toLp 2 (fun j : Fin n ↦ if hj : j.1 < k then y ⟨j.1, hj⟩ else 0)‖ = ‖y‖
    have hsq :
        ‖WithLp.toLp 2 (fun j : Fin n ↦ if hj : j.1 < k then y ⟨j.1, hj⟩ else 0)‖ ^ 2 =
          ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      let emb : Fin k → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩
      have hemb_inj : Function.Injective emb := fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
      have hsub :
          ∑ j ∈ Finset.univ.image emb, (if hj : j.1 < k then y ⟨j.1, hj⟩ else 0) ^ 2 =
            ∑ j : Fin n, (if hj : j.1 < k then y ⟨j.1, hj⟩ else 0) ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not_mem ↦ ?_
        have hnot_lt : ¬ j.1 < k := fun hlt ↦
          hj_not_mem (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot_lt]
      rw [← hsub, Finset.sum_image (fun a _ b _ hab ↦ hemb_inj hab)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [emb, i.2]
    nlinarith [norm_nonneg y,
      norm_nonneg (WithLp.toLp 2 (fun j : Fin n ↦ if hj : j.1 < k then y ⟨j.1, hj⟩ else 0))]

/-- Johnson--Lindenstrauss Lipschitz extension theorem: every map `f : T → H` from a finite
subset `T` of a metric space `X` into a real inner product space `H` (in particular, any real
Hilbert space) extends to `F : X → H` satisfying `∀ t : T, F t = f t` and
`Metric.lipschitzSeminorm F ≤
  4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * Metric.lipschitzSeminorm f`. -/
theorem johnson_lindenstrauss_extension
    {X H : Type*} [MetricSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : Set X) [Fintype T] (f : T → H) :
    ∃ F : X → H, (∀ t : T, F t = f t) ∧ Metric.IsLipschitz F ∧
      Metric.lipschitzSeminorm F ≤
        4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * Metric.lipschitzSeminorm f := by
  classical
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have hfinrank_le : Module.finrank ℝ V ≤ Fintype.card T := by
    calc Module.finrank ℝ V
        ≤ (Set.range f).toFinset.card := finrank_span_le_card (Set.range f)
      _ ≤ Fintype.card T := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
  let ι : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card T)) :=
    (padEuclidean hfinrank_le).comp (stdOrthonormalBasis ℝ V).repr.toLinearIsometry
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (Fintype.card T))) :=
    LinearMap.range ι.toLinearMap
  let ιRange : V →ₗᵢ[ℝ] W :=
    { toLinearMap := ι.toLinearMap.rangeRestrict
      norm_map' := fun v ↦ ι.norm_map v }
  have hιRange_surj : Function.Surjective ιRange := fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩
  let eW : V ≃ₗᵢ[ℝ] W := LinearIsometryEquiv.ofSurjective ιRange hιRange_surj
  have : CompleteSpace W := completeSpace_of_linearIsometryEquiv eW
  let PW : EuclideanSpace ℝ (Fin (Fintype.card T)) →L[ℝ] W := W.orthogonalProjectionOnto
  let fV : T → V := fun t ↦ ⟨f t, Submodule.subset_span ⟨t, rfl⟩⟩
  let fEuc : T → EuclideanSpace ℝ (Fin (Fintype.card T)) := fun t ↦ ι (fV t)
  have hfEuc_seminorm : Metric.lipschitzSeminorm fEuc = Metric.lipschitzSeminorm f := by
    refine le_antisymm ?_ ?_
    · refine Metric.lipschitzSeminorm_le_of_forall (Metric.lipschitzSeminorm_nonneg f) fun s t ↦ ?_
      have hdist : dist (fEuc s) (fEuc t) = dist (f s) (f t) := by
        dsimp only [fEuc]
        rw [dist_eq_norm, ← map_sub, ι.norm_map]
        change ‖(f s - f t : H)‖ = dist (f s) (f t)
        exact (dist_eq_norm (f s) (f t)).symm
      rw [hdist]
      exact dist_le_lipschitzSeminorm_mul_of_finite f s t
    · refine Metric.lipschitzSeminorm_le_of_forall (Metric.lipschitzSeminorm_nonneg fEuc)
        fun s t ↦ ?_
      have hdist : dist (f s) (f t) = dist (fEuc s) (fEuc t) := by
        dsimp only [fEuc]
        rw [dist_eq_norm]
        change ‖fV s - fV t‖ = dist (ι (fV s)) (ι (fV t))
        rw [← ι.norm_map, map_sub, ← dist_eq_norm]
      rw [hdist]
      exact dist_le_lipschitzSeminorm_mul_of_finite fEuc s t
  obtain ⟨FEuc, hFEuc_on, hFEuc_isLip, hFEuc_seminorm⟩ := exists_extension_euclidean T fEuc
  let F : X → H := fun x ↦ (eW.symm (PW (FEuc x)) : H)
  have hF_lip_bound : ∀ x y : X,
      dist (F x) (F y) ≤
        (4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * Metric.lipschitzSeminorm f) *
          dist x y := by
    intro x y
    have hstep : dist (F x) (F y) = ‖PW (FEuc x - FEuc y)‖ := by
      dsimp only [F]
      rw [dist_eq_norm]
      change ‖eW.symm (PW (FEuc x)) - eW.symm (PW (FEuc y))‖ = ‖PW (FEuc x - FEuc y)‖
      rw [← map_sub, LinearIsometryEquiv.norm_map, ← map_sub]
    have hproj : ‖PW (FEuc x - FEuc y)‖ ≤ ‖FEuc x - FEuc y‖ := by
      simpa only [one_mul] using
        ContinuousLinearMap.le_of_opNorm_le PW (Submodule.orthogonalProjectionOnto_norm_le W)
          (FEuc x - FEuc y)
    rw [hstep, ← hfEuc_seminorm]
    calc ‖PW (FEuc x - FEuc y)‖
        ≤ ‖FEuc x - FEuc y‖ := hproj
      _ = dist (FEuc x) (FEuc y) := (dist_eq_norm _ _).symm
      _ ≤ Metric.lipschitzSeminorm FEuc * dist x y :=
          Metric.dist_le_lipschitzSeminorm_mul_dist hFEuc_isLip x y
      _ ≤ (4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * Metric.lipschitzSeminorm fEuc) *
            dist x y :=
          mul_le_mul_of_nonneg_right hFEuc_seminorm dist_nonneg
  have hconst_nn :
      0 ≤ 4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * Metric.lipschitzSeminorm f := by
    have := Metric.lipschitzSeminorm_nonneg f
    positivity
  refine ⟨F, ?_, Metric.isLipschitz_iff_exists_real.mpr ⟨_, hconst_nn, hF_lip_bound⟩,
    Metric.lipschitzSeminorm_le_of_forall hconst_nn hF_lip_bound⟩
  intro t
  have hPW : PW (FEuc t.1) = eW (fV t) := by
    have heq : FEuc t.1 = (eW (fV t) : EuclideanSpace ℝ (Fin (Fintype.card T))) := hFEuc_on t
    rw [heq]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (eW (fV t))
  simp [F, hPW, fV]

universe u v

/-- Existential-constant formulation of the Johnson--Lindenstrauss extension theorem across
arbitrary metric spaces and real inner product spaces: there exists a universal constant `C > 0`
(realized by `C = 4`) such that every `f : T → H` on a finite subset `T` of a metric space `X`
extends to `F : X → H` with
`Metric.lipschitzSeminorm F ≤ C * √(log (card T)) * Metric.lipschitzSeminorm f`. -/
theorem exists_const_johnson_lindenstrauss_extension :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type u} {H : Type v} [MetricSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (T : Set X) [Fintype T] (f : T → H),
        ∃ F : X → H, (∀ t : T, F t = f t) ∧ Metric.IsLipschitz F ∧
          Metric.lipschitzSeminorm F ≤
            C * Real.sqrt (Real.log (Fintype.card T : ℝ)) * Metric.lipschitzSeminorm f :=
  ⟨4, by norm_num, fun {X H} _ _ _ T _ f ↦ johnson_lindenstrauss_extension T f⟩

/-- Intended-domain non-vacuity witness: on `X = EuclideanSpace ℝ (Fin 3)` with a non-collinear
`3`-point subset `T` and a non-constant map `f : T → EuclideanSpace ℝ (Fin 2)`, all hypotheses of
`johnson_lindenstrauss_extension` hold jointly with `2 < Fintype.card T` and
`0 < Metric.lipschitzSeminorm f`, yielding a non-constant Lipschitz extension `F`. -/
theorem exists_nontrivial_johnson_lindenstrauss_extension_witness :
    ∃ (T : Set (EuclideanSpace ℝ (Fin 3))) (_ : Fintype T)
      (f : T → EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      3 ≤ Fintype.card T ∧ 0 < Metric.lipschitzSeminorm f ∧
        (∀ t : T, F t = f t) ∧ Metric.IsLipschitz F ∧
        Metric.lipschitzSeminorm F ≤
          4 * Real.sqrt (Real.log (Fintype.card T : ℝ)) * Metric.lipschitzSeminorm f := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 3) := 0
  let p₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let p₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁, p₂}
  let T : Set (EuclideanSpace ℝ (Fin 3)) := ↑S
  have hp₀₁ : p₀ ≠ p₁ := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [p₀, p₁] at this
  have hp₀₂ : p₀ ≠ p₂ := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp [p₀, p₂] at this
  have hp₁₂ : p₁ ≠ p₂ := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [p₁, p₂] at this
  have hcard : Fintype.card T = 3 := by
    change Fintype.card S = 3
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [hp₀₁, hp₀₂]),
      Finset.card_insert_of_notMem (by simp [hp₁₂]), Finset.card_singleton]
  let f : T → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![t.1 0, t.1 1]
  have hf_pos : 0 < Metric.lipschitzSeminorm f := by
    let t₀ : T := ⟨p₀, by simp [T, S]⟩
    let t₁ : T := ⟨p₁, by simp [T, S]⟩
    have ht₀₁ : t₀ ≠ t₁ := fun h ↦ hp₀₁ (congrArg Subtype.val h)
    have hdist_T : dist t₀ t₁ = 1 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      simp [t₀, t₁, p₀, p₁]
    have hdist_f : dist (f t₀) (f t₁) = 1 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp [f, t₀, t₁, p₀, p₁, Fin.sum_univ_two]
    refine lt_of_lt_of_le zero_lt_one ?_
    refine Metric.le_lipschitzSeminorm_of_mul_dist_le (isLipschitz_of_finite f)
      (dist_pos.mpr ht₀₁) ?_
    rw [hdist_T, hdist_f, one_mul]
  obtain ⟨F, hF_on, hF_isLip, hF_seminorm⟩ := johnson_lindenstrauss_extension T f
  exact ⟨T, inferInstance, f, F, by omega, hf_pos, hF_on, hF_isLip, hF_seminorm⟩

end GeneralHilbertSpace

end Papers.arxiv_1803_03606
