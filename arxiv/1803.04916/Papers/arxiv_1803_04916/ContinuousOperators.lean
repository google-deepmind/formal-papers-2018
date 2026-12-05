module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1803_04916.ContinuousModel

/-!
# Continuous-Spectrum Operators and Ehrenfest Weak Limit (Sections 4.D–4.E)

This module formalizes the continuous-spectrum Hilbert-space operator framework of Model B from
Sections 4.D–4.E of Luca Curcuraci, *"On non-commutativity in quantum theory (II): toy models for
non-commutative kinematics"* (`arXiv:1803.04916v1`, `b2.tex`, lines
1101–1163), on the canonical separable Hilbert space $L^2(\mathbb{R}, \mathbb{C})$
(`MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)`):

- **Spectral projections $\hat{P}_\Lambda$ and shrinking-partition limit (`b2.tex`, Eq. (33),
  lines 1102–1105)**: `spectralProjOp`, idempotency, self-adjointness,
  Born probability identity $\mathrm{Re}\langle \psi, \hat{P}_\Lambda \psi \rangle =
  \int_\Lambda \|\psi(x)\|^2\,dx$, and the universal shrinking-interval limit
  $\lim_{N \to \infty} \mathrm{Re}\langle \psi, \hat{P}_{[x, x + L/(N+1)]} \psi \rangle = 0$ for
  every $\psi \in L^2(\mathbb{R})$.
- **Bounded continuous-spectrum position operator $\hat{X}_t(\Lambda)$ (`b2.tex`, lines
  1105–1113)**: `boundedPositionOp`, self-adjointness, absence of eigenvalues on
  $\mathrm{ran}(\hat{P}_\Lambda)$, and membership of every positive-density point $x \in \Lambda$
  in `spectrum ℂ (boundedPositionOp Λ ...)`.
- **Unbounded position operator $\hat{X}_t$ and compression (`b2.tex`, lines 1117–1121)**:
  `unboundedPositionOp : ModelBL2 →ₗ.[ℂ] ModelBL2` on `positionDomain`, symmetry, unboundedness,
  absence of eigenvalues, and the compression identity $\hat{X}_t(\Lambda) = \hat{P}_\Lambda
  \hat{X}_t \hat{P}_\Lambda$ (`boundedPositionOp_eq_spectralProjOp_comp_unboundedPositionOp`).
- **Continuous-spectrum velocity operators $\hat{V}_t(\Gamma)$, $\hat{V}_t$, and Equation (34)
  (`b2.tex`, lines 1113–1121)**: unitary conjugation `boundedVelocityOp`, `unboundedVelocityOp`,
  parity-mixing unitary `parityMixUnitary`, bounded non-commutativity
  $[\hat{X}_t(\Lambda), \hat{V}_t(\Gamma)] \neq 0$, and Equation (34) $[\hat{X}_t, \hat{V}_t]
  \neq 0$ on a common domain vector.
- **Section 4.E Hilbert-space Ehrenfest weak limit (`b2.tex`, lines 1155–1163)**:
  `hilbertMeanVelocityOp` and $\lim_{t' \to t} \mathrm{Re}\langle \psi, \hat{V}_t(t') \psi \rangle
  = \frac{1}{m} \mathrm{Re}\langle \psi, \hat{P}_t \psi \rangle$.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_1803_04916

/-! ### Canonical Hilbert space $L^2(\mathbb{R})$ and spectral projections $\hat{P}_\Lambda$ -/

/-- The canonical separable Hilbert space $L^2(\mathbb{R}, \mathbb{C})$ with respect to Lebesgue
measure, representing $\mathcal{H}(X_t)$ in Sections 4.D–4.E. -/
noncomputable abbrev ModelBL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- Every equal-width partition bin `equalWidthBin x L N` is measurable. -/
theorem measurableSet_equalWidthBin (x L : ℝ) (N : ℕ) :
    MeasurableSet (equalWidthBin x L N) := by
  rw [equalWidthBin_def]
  exact measurableSet_Icc

private lemma memLp_indicator_of_memLp {Λ : Set ℝ} (hΛ : MeasurableSet Λ) (f : ModelBL2) :
    MemLp (Λ.indicator (f : ℝ → ℂ)) 2 (volume : Measure ℝ) :=
  (Lp.memLp f).indicator hΛ.nullMeasurableSet

private lemma norm_toLp_indicator_le {Λ : Set ℝ} (hΛ : MeasurableSet Λ) (f : ModelBL2) :
    ‖(memLp_indicator_of_memLp hΛ f).toLp (Λ.indicator (f : ℝ → ℂ))‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
  refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable f).indicator hΛ) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Λ
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Spectral projection operator $\hat{P}_\Lambda : L^2(\mathbb{R}) \to L^2(\mathbb{R})$ given by
multiplication by the indicator $\mathbf{1}_\Lambda$ of a measurable set $\Lambda \subseteq
\mathbb{R}$. -/
noncomputable def spectralProjOp (Λ : Set ℝ) (hΛ : MeasurableSet Λ) :
    ModelBL2 →L[ℂ] ModelBL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_indicator_of_memLp hΛ f).toLp (Λ.indicator (f : ℝ → ℂ))
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_indicator_of_memLp hΛ (f + g)).coeFn_toLp,
          (memLp_indicator_of_memLp hΛ f).coeFn_toLp,
          (memLp_indicator_of_memLp hΛ g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_indicator_of_memLp hΛ f).toLp _)
            ((memLp_indicator_of_memLp hΛ g).toLp _)] with x hfg hf hg hadd1 hadd2
        rw [hfg, hadd2, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ Λ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
            hadd1, Pi.add_apply]
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_indicator_of_memLp hΛ (c • f)).coeFn_toLp,
          (memLp_indicator_of_memLp hΛ f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_indicator_of_memLp hΛ f).toLp _)] with x hcf hf hsm1 hsm2
        rw [RingHom.id_apply, hcf, hsm2, Pi.smul_apply, hf]
        by_cases hx : x ∈ Λ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hsm1, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hx] }
    1 (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [one_mul] using norm_toLp_indicator_le hΛ f)

/-- Almost-everywhere pointwise action of `spectralProjOp Λ hΛ`. -/
theorem spectralProjOp_coeFn {Λ : Set ℝ} (hΛ : MeasurableSet Λ) (f : ModelBL2) :
    (spectralProjOp Λ hΛ f : ℝ → ℂ) =ᵐ[volume] Λ.indicator (f : ℝ → ℂ) :=
  (memLp_indicator_of_memLp hΛ f).coeFn_toLp

/-- The spectral projection $\hat{P}_\Lambda$ is idempotent: $\hat{P}_\Lambda^2 =
\hat{P}_\Lambda$. -/
theorem spectralProjOp_idempotent {Λ : Set ℝ} (hΛ : MeasurableSet Λ) :
    spectralProjOp Λ hΛ ∘L spectralProjOp Λ hΛ = spectralProjOp Λ hΛ := by
  ext1 f
  apply Lp.ext
  filter_upwards [spectralProjOp_coeFn hΛ (spectralProjOp Λ hΛ f),
    spectralProjOp_coeFn hΛ f] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1]
  by_cases hx : x ∈ Λ
  · simp [Set.indicator_of_mem hx, h2]
  · simp [Set.indicator_of_notMem hx, h2]

/-- The spectral projection $\hat{P}_\Lambda$ is self-adjoint on $L^2(\mathbb{R})$. -/
theorem isSelfAdjoint_spectralProjOp {Λ : Set ℝ} (hΛ : MeasurableSet Λ) :
    IsSelfAdjoint (spectralProjOp Λ hΛ) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun f g ↦ ?_
  change ⟪spectralProjOp Λ hΛ f, g⟫_ℂ = ⟪f, spectralProjOp Λ hΛ g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [spectralProjOp_coeFn hΛ f, spectralProjOp_coeFn hΛ g] with x hf hg
  rw [hf, hg]
  by_cases hx : x ∈ Λ
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Born expectation identity for the spectral projection:
$\mathrm{Re}\langle \psi, \hat{P}_\Lambda \psi \rangle = \int_\Lambda \|\psi(x)\|^2\,dx$. -/
theorem re_inner_spectralProjOp_eq_setIntegral_norm_sq {Λ : Set ℝ} (hΛ : MeasurableSet Λ)
    (ψ : ModelBL2) :
    RCLike.re ⟪ψ, spectralProjOp Λ hΛ ψ⟫_ℂ = ∫ x in Λ, ‖(ψ : ℝ → ℂ) x‖ ^ 2 := by
  rw [L2.inner_def, ← integral_re (L2.integrable_inner ψ (spectralProjOp Λ hΛ ψ)),
    ← integral_indicator hΛ]
  refine integral_congr_ae ?_
  filter_upwards [spectralProjOp_coeFn hΛ ψ] with x hx
  rw [hx]
  by_cases hmem : x ∈ Λ
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, inner_self_eq_norm_sq]
  · simp [Set.indicator_of_notMem hmem]

/-- **Section 4.D, Equation (33)**: for every wave function
$\psi \in L^2(\mathbb{R})$, every point $x \in \mathbb{R}$, and any initial bin width $L \in
\mathbb{R}$, the spectral projection probability on the shrinking bin
$\Delta_{N,k} = [x, x + L / (N + 1)]$ converges to $0$ as $N \to \infty$. -/
theorem tendsto_re_inner_spectralProjOp_equalWidthBin_zero (ψ : ModelBL2) (x L : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        RCLike.re ⟪ψ, spectralProjOp (equalWidthBin x L N)
          (measurableSet_equalWidthBin x L N) ψ⟫_ℂ)
      atTop (𝓝 0) := by
  simp_rw [re_inner_spectralProjOp_eq_setIntegral_norm_sq (measurableSet_equalWidthBin x L _) ψ,
    ← integral_indicator (measurableSet_equalWidthBin x L _)]
  have h_bound_int : Integrable (fun y : ℝ ↦ ‖(ψ : ℝ → ℂ) y‖ ^ 2) (volume : Measure ℝ) := by
    simpa only [inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re
  have h_zero : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [h_zero]
  refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ ‖(ψ : ℝ → ℂ) y‖ ^ 2)
    (fun N ↦ h_bound_int.aestronglyMeasurable.indicator (measurableSet_equalWidthBin x L N))
    h_bound_int (fun N ↦ ae_of_all _ fun y ↦ ?_) ?_
  · by_cases hy : y ∈ equalWidthBin x L N
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  · have h_ne_ae : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), y ≠ x := by
      rw [ae_iff]; simp
    filter_upwards [h_ne_ae] with y hy
    have h_ev : ∀ᶠ N : ℕ in atTop, y ∉ equalWidthBin x L N := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · exact Eventually.of_forall fun N hmem ↦ by
          rw [equalWidthBin_def] at hmem
          exact not_le_of_gt hlt hmem.1
      · have h_tend : Tendsto (fun N : ℕ ↦ x + L / ((N : ℝ) + 1)) atTop (𝓝 x) := by
          have h_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add (h_inv.const_mul L)
        filter_upwards [h_tend.eventually (gt_mem_nhds hgt)] with N hN hmem
        rw [equalWidthBin_def] at hmem
        exact not_le_of_gt hN hmem.2
    exact tendsto_const_nhds.congr' (h_ev.mono fun N hN ↦ (Set.indicator_of_notMem hN _).symm)

/-! ### Bounded continuous-spectrum position operator $\hat{X}_t(\Lambda)$ -/

private lemma exists_abs_le_of_isBounded {Λ : Set ℝ} (hΛ : Bornology.IsBounded Λ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ Λ, |x| ≤ R := by
  obtain ⟨C, hC⟩ := hΛ.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have h1 : |x| ≤ C := by simpa [Real.dist_eq] using hC hx
  exact h1.trans (le_max_left _ _)

private lemma memLp_mul_indicator_of_isBounded {Λ : Set ℝ} (hΛ : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) (f : ModelBL2) :
    MemLp (Λ.indicator (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x)) 2 (volume : Measure ℝ) := by
  obtain ⟨R, hR0, hR⟩ := exists_abs_le_of_isBounded hΛ_bdd
  have hmeas : AEStronglyMeasurable
      (Λ.indicator (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x)) (volume : Measure ℝ) :=
    ((Complex.continuous_ofReal.measurable.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)).indicator hΛ
  have hdom : MemLp (fun x : ℝ ↦ R * ‖(f : ℝ → ℂ) x‖) 2 (volume : Measure ℝ) :=
    (Lp.memLp f).norm.const_mul R
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Λ
  · simp only [Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg _)
  · simp only [Set.indicator_of_notMem hx, norm_zero]
    exact mul_nonneg hR0 (norm_nonneg _)

/-- Bounded multiplication position operator $\hat{X}_t(\Lambda) : L^2(\mathbb{R}) \to
L^2(\mathbb{R})$ associated with a bounded measurable region $\Lambda \subseteq \mathbb{R}$,
acting a.e. as $(\hat{X}_t(\Lambda) f)(x) = x \mathbf{1}_\Lambda(x) f(x)$. -/
noncomputable def boundedPositionOp (Λ : Set ℝ) (hΛ : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) : ModelBL2 →L[ℂ] ModelBL2 :=
  let R := (exists_abs_le_of_isBounded hΛ_bdd).choose
  have hR_nonneg : 0 ≤ R := (exists_abs_le_of_isBounded hΛ_bdd).choose_spec.1
  have hR_le : ∀ x ∈ Λ, |x| ≤ R := (exists_abs_le_of_isBounded hΛ_bdd).choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_mul_indicator_of_isBounded hΛ hΛ_bdd f).toLp
          (Λ.indicator (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x))
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_indicator_of_isBounded hΛ hΛ_bdd (f + g)).coeFn_toLp,
          (memLp_mul_indicator_of_isBounded hΛ hΛ_bdd f).coeFn_toLp,
          (memLp_mul_indicator_of_isBounded hΛ hΛ_bdd g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mul_indicator_of_isBounded hΛ hΛ_bdd f).toLp _)
            ((memLp_mul_indicator_of_isBounded hΛ hΛ_bdd g).toLp _)]
          with x hfg hf hg hadd1 hadd2
        rw [hfg, hadd2, Pi.add_apply, hf, hg]
        by_cases hx : x ∈ Λ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
            hadd1, Pi.add_apply, mul_add]
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_indicator_of_isBounded hΛ hΛ_bdd (c • f)).coeFn_toLp,
          (memLp_mul_indicator_of_isBounded hΛ hΛ_bdd f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul_indicator_of_isBounded hΛ hΛ_bdd f).toLp _)]
          with x hcf hf hsm1 hsm2
        rw [RingHom.id_apply, hcf, hsm2, Pi.smul_apply, hf]
        by_cases hx : x ∈ Λ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hsm1, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul]
          ring
        · simp [Set.indicator_of_notMem hx] }
    R fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have h_eLp : eLpNorm (Λ.indicator (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x)) 2
            (volume : Measure ℝ) ≤
          ENNReal.ofReal R * eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ) := by
        have h_eq : ENNReal.ofReal R * eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ) =
            eLpNorm (R • (f : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hR_nonneg]
        rw [h_eq]
        refine eLpNorm_mono_ae (memLp_mul_indicator_of_isBounded hΛ hΛ_bdd f).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ Λ
        · simp only [Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Pi.smul_apply, norm_smul]
          rw [abs_of_nonneg hR_nonneg]
          exact mul_le_mul_of_nonneg_right (hR_le x hx) (norm_nonneg _)
        · simp only [Set.indicator_of_notMem hx, norm_zero, Pi.smul_apply, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg hR_nonneg]
          exact mul_nonneg hR_nonneg (norm_nonneg _)
      have h_fin : ENNReal.ofReal R * eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne
      calc (eLpNorm (Λ.indicator (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x)) 2
              (volume : Measure ℝ)).toReal
          ≤ (ENNReal.ofReal R * eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ)).toReal :=
            ENNReal.toReal_mono h_fin h_eLp
        _ = R * (eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_nonneg]

/-- Almost-everywhere pointwise action of `boundedPositionOp Λ hΛ hΛ_bdd`. -/
theorem boundedPositionOp_coeFn {Λ : Set ℝ} (hΛ : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) (f : ModelBL2) :
    (boundedPositionOp Λ hΛ hΛ_bdd f : ℝ → ℂ) =ᵐ[volume]
      Λ.indicator (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) :=
  (memLp_mul_indicator_of_isBounded hΛ hΛ_bdd f).coeFn_toLp

/-- The bounded position operator $\hat{X}_t(\Lambda)$ is self-adjoint on $L^2(\mathbb{R})$. -/
theorem isSelfAdjoint_boundedPositionOp {Λ : Set ℝ} (hΛ : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) :
    IsSelfAdjoint (boundedPositionOp Λ hΛ hΛ_bdd) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun f g ↦ ?_
  change ⟪boundedPositionOp Λ hΛ hΛ_bdd f, g⟫_ℂ = ⟪f, boundedPositionOp Λ hΛ hΛ_bdd g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [boundedPositionOp_coeFn hΛ hΛ_bdd f,
    boundedPositionOp_coeFn hΛ hΛ_bdd g] with x hf hg
  rw [hf, hg]
  by_cases hx : x ∈ Λ
  · simp only [Set.indicator_of_mem hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · simp [Set.indicator_of_notMem hx]

private lemma ae_ofReal_ne_complex (μ : ℂ) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ), (x : ℂ) ≠ μ := by
  rw [ae_iff]
  have h_sub : {x : ℝ | ¬ (x : ℂ) ≠ μ} ⊆ {μ.re} := by
    intro x hx
    have hxeq : (x : ℂ) = μ := not_not.mp hx
    rw [Set.mem_singleton_iff, ← hxeq, Complex.ofReal_re]
  exact measure_mono_null h_sub (by simp)

/-- On the spectral subspace $\mathcal{H}(X_t \mid \Lambda) = \mathrm{ran}(\hat{P}_\Lambda)$,
the bounded position operator $\hat{X}_t(\Lambda)$ has **no eigenvalues** (purely continuous
spectrum): if $\hat{P}_\Lambda f = f$ and $\hat{X}_t(\Lambda) f = \lambda f$, then $f = 0$. -/
theorem eq_zero_of_boundedPositionOp_eq_smul {Λ : Set ℝ} (hΛ : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) {f : ModelBL2} (hfΛ : spectralProjOp Λ hΛ f = f)
    {μ : ℂ} (heig : boundedPositionOp Λ hΛ hΛ_bdd f = μ • f) :
    f = 0 := by
  apply Lp.ext
  have h_ae_proj : (f : ℝ → ℂ) =ᵐ[volume] Λ.indicator (f : ℝ → ℂ) := by
    have := spectralProjOp_coeFn hΛ f
    rwa [hfΛ] at this
  have h_ae_mul : Λ.indicator (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) =ᵐ[volume]
      fun x : ℝ ↦ μ * (f : ℝ → ℂ) x := by
    filter_upwards [boundedPositionOp_coeFn hΛ hΛ_bdd f, Lp.coeFn_smul μ f] with x h1 h2
    rw [← h1, heig, h2, Pi.smul_apply, smul_eq_mul]
  filter_upwards [h_ae_proj, h_ae_mul, ae_ofReal_ne_complex μ,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hproj hmul hne hzero
  rw [hzero, Pi.zero_apply]
  by_cases hx : x ∈ Λ
  · rw [Set.indicator_of_mem hx] at hmul
    have hsub : ((x : ℂ) - μ) * (f : ℝ → ℂ) x = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  · rw [hproj, Set.indicator_of_notMem hx]

/-- Every point $x_0 \in \mathbb{R}$ such that $\Lambda \cap (x_0 - \varepsilon, x_0 + \varepsilon)$
has positive Lebesgue measure for all $\varepsilon > 0$ (in particular, every interior point of
$\Lambda$) belongs to `spectrum ℂ (boundedPositionOp Λ hΛ hΛ_bdd)`. Combined with
`eq_zero_of_boundedPositionOp_eq_smul`, this proves that $\hat{X}_t(\Lambda)$ has purely
continuous spectrum on $\mathcal{H}(X_t \mid \Lambda)$. -/
theorem mem_spectrum_boundedPositionOp {Λ : Set ℝ} (hΛ : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) {x₀ : ℝ}
    (hx₀ : ∀ ε : ℝ, 0 < ε → 0 < volume (Λ ∩ Set.Ioo (x₀ - ε) (x₀ + ε))) :
    (x₀ : ℂ) ∈ spectrum ℂ (boundedPositionOp Λ hΛ hΛ_bdd) := by
  rw [spectrum.mem_iff]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  let S : ModelBL2 →L[ℂ] ModelBL2 := ↑(u⁻¹)
  have hS_left : ∀ f : ModelBL2,
      S (((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) - boundedPositionOp Λ hΛ hΛ_bdd) f) = f := by
    intro f
    have h1 : S * ((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) -
        boundedPositionOp Λ hΛ hΛ_bdd) = 1 := by
      have hu' : (u : ModelBL2 →L[ℂ] ModelBL2) =
          (x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) - boundedPositionOp Λ hΛ hΛ_bdd := hu
      dsimp only [S]; rw [← hu']; exact u.inv_mul
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : ModelBL2 →L[ℂ] ModelBL2 ↦ T f) h1
  let ε : ℝ := 1 / (‖S‖ + 2)
  have hε_pos : 0 < ε := by positivity
  let E : Set ℝ := Λ ∩ Set.Ioo (x₀ - ε) (x₀ + ε)
  have hE_meas : MeasurableSet E := hΛ.inter measurableSet_Ioo
  have hE_pos : 0 < volume E := hx₀ ε hε_pos
  have hE_fin : volume E ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioo_lt_top).ne
  let f : ModelBL2 := indicatorConstLp 2 hE_meas hE_fin (1 : ℂ)
  have hf_norm_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    have h1 : 0 < volume.real E := ENNReal.toReal_pos hE_pos.ne' hE_fin
    exact Real.rpow_pos_of_pos h1 _
  have h_op_le : ‖(((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) -
      boundedPositionOp Λ hΛ hΛ_bdd) f)‖ ≤ ε * ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have h_ae : ((((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) -
        boundedPositionOp Λ hΛ hΛ_bdd) f : ModelBL2) : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ ((x₀ : ℂ) - Λ.indicator (fun y : ℝ ↦ (y : ℂ)) x) * (f : ℝ → ℂ) x := by
      filter_upwards [Lp.coeFn_sub ((x₀ : ℂ) • f) (boundedPositionOp Λ hΛ hΛ_bdd f),
        Lp.coeFn_smul (x₀ : ℂ) f, boundedPositionOp_coeFn hΛ hΛ_bdd f] with x hsub hsm hmul
      have h_app : ((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) -
          boundedPositionOp Λ hΛ hΛ_bdd) f = (x₀ : ℂ) • f - boundedPositionOp Λ hΛ hΛ_bdd f := by
        simp only [sub_apply, smul_apply, one_apply_eq_self]
      rw [h_app, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hmul]
      by_cases hx : x ∈ Λ
      · simp [Set.indicator_of_mem hx]; ring
      · simp [Set.indicator_of_notMem hx]
    have h_eLp : eLpNorm ((((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) -
          boundedPositionOp Λ hΛ hΛ_bdd) f : ModelBL2) : ℝ → ℂ) 2 (volume : Measure ℝ) ≤
        ENNReal.ofReal ε * eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ) := by
      have h_eq : ENNReal.ofReal ε * eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ) =
          eLpNorm (ε • (f : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le]
      rw [h_eq]
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [h_ae, indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := hE_fin)
        (c := (1 : ℂ))] with x hx hfx
      rw [hx]
      by_cases hxE : x ∈ E
      · have hxΛ : x ∈ Λ := hxE.1
        have hxI : x ∈ Set.Ioo (x₀ - ε) (x₀ + ε) := hxE.2
        rw [Set.indicator_of_mem hxΛ, norm_mul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        have hdiff : ‖(x₀ : ℂ) - (x : ℂ)‖ ≤ ε := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hxI.1, hxI.2]
        exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      · have hfx0 : (f : ℝ → ℂ) x = 0 := by
          change (indicatorConstLp 2 hE_meas hE_fin (1 : ℂ) : ℝ → ℂ) x = 0
          rw [hfx, Set.indicator_of_notMem hxE]
        simp [hfx0]
    have h_fin : ENNReal.ofReal ε * eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne
    calc (eLpNorm ((((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) -
            boundedPositionOp Λ hΛ hΛ_bdd) f : ModelBL2) : ℝ → ℂ) 2 (volume : Measure ℝ)).toReal
        ≤ (ENNReal.ofReal ε * eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ)).toReal :=
          ENNReal.toReal_mono h_fin h_eLp
      _ = ε * (eLpNorm (f : ℝ → ℂ) 2 (volume : Measure ℝ)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_pos.le]
  have h_le : ‖f‖ ≤ ‖S‖ * ε * ‖f‖ := by
    calc ‖f‖ = ‖S (((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) -
            boundedPositionOp Λ hΛ hΛ_bdd) f)‖ := by rw [hS_left f]
      _ ≤ ‖S‖ * ‖(((x₀ : ℂ) • (1 : ModelBL2 →L[ℂ] ModelBL2) -
            boundedPositionOp Λ hΛ hΛ_bdd) f)‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (ε * ‖f‖) := mul_le_mul_of_nonneg_left h_op_le (norm_nonneg S)
      _ = ‖S‖ * ε * ‖f‖ := by ring
  have h1 : 1 ≤ ‖S‖ * ε := by
    by_contra hlt; push Not at hlt
    have : ‖S‖ * ε * ‖f‖ < 1 * ‖f‖ := mul_lt_mul_of_pos_right hlt hf_norm_pos
    linarith
  have h2 : ‖S‖ * ε < 1 := by
    dsimp only [ε]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

/-! ### Unbounded position operator $\hat{X}_t$ and compression $\hat{X}_t(\Lambda) =
\hat{P}_\Lambda \hat{X}_t \hat{P}_\Lambda$ -/

/-- Natural domain $D(\hat{X}_t) = \{f \in L^2(\mathbb{R}) \mid x \cdot f(x) \in L^2(\mathbb{R})\}$
of the unbounded multiplication position operator $\hat{X}_t$ on $L^2(\mathbb{R})$. -/
noncomputable def positionDomain : Submodule ℂ ModelBL2 where
  carrier := {f : ModelBL2 | MemLp (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) 2 (volume : Measure ℝ)}
  zero_mem' := by
    have h0 : MemLp (fun _ : ℝ ↦ (0 : ℂ)) 2 (volume : Measure ℝ) := MemLp.zero
    refine h0.ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  add_mem' := fun {f g} hf hg ↦ by
    have hadd : MemLp (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x + (x : ℂ) * (g : ℝ → ℂ) x) 2
        (volume : Measure ℝ) := MemLp.add hf hg
    refine hadd.ae_eq ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, mul_add]
  smul_mem' := fun c {f} hf ↦ by
    have hsm : MemLp (fun x : ℝ ↦ c * ((x : ℂ) * (f : ℝ → ℂ) x)) 2 (volume : Measure ℝ) :=
      MemLp.const_mul hf c
    refine hsm.ae_eq ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring

/-- Membership characterization for `positionDomain`. -/
theorem mem_positionDomain_iff (f : ModelBL2) :
    f ∈ positionDomain ↔
      MemLp (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) 2 (volume : Measure ℝ) := Iff.rfl

/-- Unbounded position operator $\hat{X}_t : D(\hat{X}_t) \to L^2(\mathbb{R})$ (`LinearPMap`),
acting a.e. by $(\hat{X}_t f)(x) = x f(x)$. -/
noncomputable def unboundedPositionOp : ModelBL2 →ₗ.[ℂ] ModelBL2 where
  domain := positionDomain
  toFun :=
    { toFun := fun f ↦ ((mem_positionDomain_iff f.1).mp f.2).toLp
        (fun x : ℝ ↦ (x : ℂ) * (f.1 : ℝ → ℂ) x)
      map_add' := fun f g ↦ by
        have hfg_m : MemLp (fun x : ℝ ↦ (x : ℂ) * ((f + g).1 : ℝ → ℂ) x) 2 (volume : Measure ℝ) :=
          (mem_positionDomain_iff (f + g).1).mp (f + g).2
        have hf_m : MemLp (fun x : ℝ ↦ (x : ℂ) * (f.1 : ℝ → ℂ) x) 2 (volume : Measure ℝ) :=
          (mem_positionDomain_iff f.1).mp f.2
        have hg_m : MemLp (fun x : ℝ ↦ (x : ℂ) * (g.1 : ℝ → ℂ) x) 2 (volume : Measure ℝ) :=
          (mem_positionDomain_iff g.1).mp g.2
        apply Lp.ext
        filter_upwards [hfg_m.coeFn_toLp, hf_m.coeFn_toLp, hg_m.coeFn_toLp,
          Lp.coeFn_add f.1 g.1,
          Lp.coeFn_add (hf_m.toLp _) (hg_m.toLp _)] with x hfg hf hg hadd1 hadd2
        rw [hfg, hadd2, Pi.add_apply, hf, hg, Submodule.coe_add, hadd1, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        have hcf_m : MemLp (fun x : ℝ ↦ (x : ℂ) * ((c • f).1 : ℝ → ℂ) x) 2 (volume : Measure ℝ) :=
          (mem_positionDomain_iff (c • f).1).mp (c • f).2
        have hf_m : MemLp (fun x : ℝ ↦ (x : ℂ) * (f.1 : ℝ → ℂ) x) 2 (volume : Measure ℝ) :=
          (mem_positionDomain_iff f.1).mp f.2
        apply Lp.ext
        filter_upwards [hcf_m.coeFn_toLp, hf_m.coeFn_toLp,
          Lp.coeFn_smul c f.1, Lp.coeFn_smul c (hf_m.toLp _)] with x hcf hf hsm1 hsm2
        rw [RingHom.id_apply, hcf, hsm2, Pi.smul_apply, hf, Submodule.coe_smul, hsm1,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }

/-- The domain of `unboundedPositionOp` is `positionDomain`. -/
theorem unboundedPositionOp_domain : unboundedPositionOp.domain = positionDomain := by
  exact Eq.symm rfl

/-- Membership characterization for `unboundedPositionOp.domain`. -/
theorem mem_unboundedPositionOp_domain_iff (f : ModelBL2) :
    f ∈ unboundedPositionOp.domain ↔
      MemLp (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) 2 (volume : Measure ℝ) := by
  rw [unboundedPositionOp_domain, mem_positionDomain_iff]

/-- Almost-everywhere pointwise action of `unboundedPositionOp`. -/
theorem unboundedPositionOp_coeFn (f : unboundedPositionOp.domain) :
    (unboundedPositionOp f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (x : ℂ) * (f.1 : ℝ → ℂ) x :=
  ((mem_positionDomain_iff f.1).mp f.2).coeFn_toLp

/-- Symmetry of the unbounded position operator $\hat{X}_t$ on $D(\hat{X}_t)$:
$\langle f, \hat{X}_t g \rangle = \langle \hat{X}_t f, g \rangle$. -/
theorem unboundedPositionOp_isSymmetric (f g : unboundedPositionOp.domain) :
    ⟪f.1, unboundedPositionOp g⟫_ℂ = ⟪unboundedPositionOp f, g.1⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [unboundedPositionOp_coeFn f, unboundedPositionOp_coeFn g] with x hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Every spectrally projected vector $\hat{P}_\Lambda f$ with bounded measurable $\Lambda$ lies
in the domain $D(\hat{X}_t)$ of the unbounded position operator $\hat{X}_t$. -/
theorem spectralProjOp_mem_positionDomain {Λ : Set ℝ} (hΛ : MeasurableSet Λ)
    (hΛ_bdd : Bornology.IsBounded Λ) (f : ModelBL2) :
    spectralProjOp Λ hΛ f ∈ unboundedPositionOp.domain := by
  rw [mem_unboundedPositionOp_domain_iff]
  refine (memLp_mul_indicator_of_isBounded hΛ hΛ_bdd f).ae_eq ?_
  filter_upwards [spectralProjOp_coeFn hΛ f] with x hx
  rw [hx]
  by_cases hmem : x ∈ Λ
  · simp [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem]

/-- **Section 4.D compression identity (`b2.tex`, line 1121)**: for every bounded measurable
$\Lambda \subseteq \mathbb{R}$ and every $f \in L^2(\mathbb{R})$,
$$\hat{X}_t(\Lambda) f = \hat{P}_\Lambda \big(\hat{X}_t (\hat{P}_\Lambda f)\big).$$ -/
theorem boundedPositionOp_eq_spectralProjOp_comp_unboundedPositionOp {Λ : Set ℝ}
    (hΛ : MeasurableSet Λ) (hΛ_bdd : Bornology.IsBounded Λ) (f : ModelBL2) :
    boundedPositionOp Λ hΛ hΛ_bdd f =
      spectralProjOp Λ hΛ
        (unboundedPositionOp ⟨spectralProjOp Λ hΛ f,
          spectralProjOp_mem_positionDomain hΛ hΛ_bdd f⟩) := by
  apply Lp.ext
  filter_upwards [boundedPositionOp_coeFn hΛ hΛ_bdd f,
    spectralProjOp_coeFn hΛ
      (unboundedPositionOp ⟨spectralProjOp Λ hΛ f,
        spectralProjOp_mem_positionDomain hΛ hΛ_bdd f⟩),
    unboundedPositionOp_coeFn ⟨spectralProjOp Λ hΛ f,
      spectralProjOp_mem_positionDomain hΛ hΛ_bdd f⟩,
    spectralProjOp_coeFn hΛ f] with x h1 h2 h3 h4
  rw [h1, h2]
  by_cases hmem : x ∈ Λ
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, h3, h4, Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

/-- The unbounded position operator $\hat{X}_t$ has no nonzero eigenvectors for any
$\mu \in \mathbb{C}$ (purely continuous spectrum). -/
theorem eq_zero_of_unboundedPositionOp_eq_smul (f : unboundedPositionOp.domain) {μ : ℂ}
    (heig : unboundedPositionOp f = μ • f.1) : f.1 = 0 := by
  apply Lp.ext
  filter_upwards [unboundedPositionOp_coeFn f, Lp.coeFn_smul μ f.1, ae_ofReal_ne_complex μ,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2 hne hzero
  rw [hzero, Pi.zero_apply]
  have hmul : (x : ℂ) * (f.1 : ℝ → ℂ) x = μ * (f.1 : ℝ → ℂ) x := by
    rw [← h1, heig, h2, Pi.smul_apply, smul_eq_mul]
  have hsub : ((x : ℂ) - μ) * (f.1 : ℝ → ℂ) x = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Genuine unboundedness of $\hat{X}_t$: for every real constant $C$, there exists a unit-norm
vector $f \in D(\hat{X}_t)$ with $C < \|\hat{X}_t f\|$. -/
theorem unboundedPositionOp_unbounded (C : ℝ) :
    ∃ f : unboundedPositionOp.domain, ‖f.1‖ = 1 ∧ C < ‖unboundedPositionOp f‖ := by
  let R : ℝ := max C 0 + 1
  have hR_pos : 0 < R := by positivity
  let I : Set ℝ := Set.Icc R (R + 1)
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_bdd : Bornology.IsBounded I := Metric.isBounded_Icc R (R + 1)
  have hI_vol : volume I = 1 := by simp [I]
  have hI_fin : volume I ≠ ∞ := by rw [hI_vol]; exact ENNReal.one_ne_top
  let f₀ : ModelBL2 := indicatorConstLp 2 hI_meas hI_fin (1 : ℂ)
  have hf₀_proj : spectralProjOp I hI_meas f₀ = f₀ := by
    apply Lp.ext
    filter_upwards [spectralProjOp_coeFn hI_meas f₀,
      indicatorConstLp_coeFn (p := 2) (hs := hI_meas) (hμs := hI_fin) (c := (1 : ℂ))]
      with x h1 h2
    have h2' : (f₀ : ℝ → ℂ) x = I.indicator (fun _ ↦ (1 : ℂ)) x := h2
    rw [h1]
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h2', Set.indicator_of_notMem hx]
  have hf₀_dom : f₀ ∈ unboundedPositionOp.domain := by
    rw [← hf₀_proj]
    exact spectralProjOp_mem_positionDomain hI_meas hI_bdd f₀
  refine ⟨⟨f₀, hf₀_dom⟩, ?_, ?_⟩
  · change ‖indicatorConstLp 2 hI_meas hI_fin (1 : ℂ)‖ = 1
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      Measure.real, hI_vol]
    simp
  · have hnorm_sq : ‖unboundedPositionOp ⟨f₀, hf₀_dom⟩‖ ^ 2 = ∫ x in I, (x : ℝ) ^ 2 := by
      have hre : ‖unboundedPositionOp ⟨f₀, hf₀_dom⟩‖ ^ 2 =
          RCLike.re ⟪unboundedPositionOp ⟨f₀, hf₀_dom⟩, unboundedPositionOp ⟨f₀, hf₀_dom⟩⟫_ℂ :=
        (inner_self_eq_norm_sq _).symm
      rw [hre, L2.inner_def,
        ← integral_re (L2.integrable_inner (unboundedPositionOp ⟨f₀, hf₀_dom⟩)
          (unboundedPositionOp ⟨f₀, hf₀_dom⟩)),
        ← integral_indicator hI_meas]
      refine integral_congr_ae ?_
      filter_upwards [unboundedPositionOp_coeFn ⟨f₀, hf₀_dom⟩,
        indicatorConstLp_coeFn (p := 2) (hs := hI_meas) (hμs := hI_fin) (c := (1 : ℂ))]
        with x hX hfx
      have hfx' : (f₀ : ℝ → ℂ) x = I.indicator (fun _ ↦ (1 : ℂ)) x := hfx
      rw [hX, hfx']
      by_cases hx : x ∈ I
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one, inner_self_eq_norm_sq,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp [Set.indicator_of_notMem hx]
    have h_int_ge : R ^ 2 ≤ ∫ x in I, (x : ℝ) ^ 2 := by
      have h_const : ∫ _ in I, R ^ 2 = R ^ 2 := by
        rw [setIntegral_const, Measure.real, hI_vol]; simp
      rw [← h_const]
      refine setIntegral_mono_on (integrableOn_const hI_fin)
        ((continuous_pow 2).continuousOn.integrableOn_Icc) hI_meas fun x hx ↦ ?_
      nlinarith [hx.1, hR_pos]
    have h_norm_ge : R ≤ ‖unboundedPositionOp ⟨f₀, hf₀_dom⟩‖ := by
      have hsq : R ^ 2 ≤ ‖unboundedPositionOp ⟨f₀, hf₀_dom⟩‖ ^ 2 := by linarith [hnorm_sq]
      nlinarith [norm_nonneg (unboundedPositionOp ⟨f₀, hf₀_dom⟩), hR_pos]
    have hCR : C < R := by dsimp only [R]; linarith [le_max_left C 0]
    linarith

/-! ### Continuous-spectrum velocity operators $\hat{V}_t(\Gamma)$, $\hat{V}_t$, and Eq. (34) -/

/-- Bounded continuous-spectrum velocity operator $\hat{V}_t(\Gamma) = U \hat{X}_t(\Gamma) U^{-1}$
induced by a unitary equivalence $U : L^2(\mathbb{R}) \simeq_{\ell_i} L^2(\mathbb{R})$. -/
noncomputable def boundedVelocityOp (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2)
    (Γ : Set ℝ) (hΓ : MeasurableSet Γ) (hΓ_bdd : Bornology.IsBounded Γ) :
    ModelBL2 →L[ℂ] ModelBL2 :=
  U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    boundedPositionOp Γ hΓ hΓ_bdd ∘L
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Action of `boundedVelocityOp U Γ hΓ hΓ_bdd` on a vector `f`. -/
@[simp]
theorem boundedVelocityOp_apply (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2)
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (hΓ_bdd : Bornology.IsBounded Γ) (f : ModelBL2) :
    boundedVelocityOp U Γ hΓ hΓ_bdd f = U (boundedPositionOp Γ hΓ hΓ_bdd (U.symm f)) := by
  simp only [boundedVelocityOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- The bounded continuous-spectrum velocity operator $\hat{V}_t(\Gamma)$ is self-adjoint. -/
theorem isSelfAdjoint_boundedVelocityOp (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2)
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (hΓ_bdd : Bornology.IsBounded Γ) :
    IsSelfAdjoint (boundedVelocityOp U Γ hΓ hΓ_bdd) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun f g ↦ ?_
  change ⟪boundedVelocityOp U Γ hΓ hΓ_bdd f, g⟫_ℂ = ⟪f, boundedVelocityOp U Γ hΓ hΓ_bdd g⟫_ℂ
  rw [boundedVelocityOp_apply, boundedVelocityOp_apply]
  have hsym := (isSelfAdjoint_boundedPositionOp hΓ hΓ_bdd).isSymmetric
  calc ⟪U (boundedPositionOp Γ hΓ hΓ_bdd (U.symm f)), g⟫_ℂ
      = ⟪U (boundedPositionOp Γ hΓ hΓ_bdd (U.symm f)), U (U.symm g)⟫_ℂ := by
        rw [U.apply_symm_apply]
    _ = ⟪boundedPositionOp Γ hΓ hΓ_bdd (U.symm f), U.symm g⟫_ℂ :=
        U.inner_map_map _ _
    _ = ⟪U.symm f, boundedPositionOp Γ hΓ hΓ_bdd (U.symm g)⟫_ℂ :=
        hsym (U.symm f) (U.symm g)
    _ = ⟪U (U.symm f), U (boundedPositionOp Γ hΓ hΓ_bdd (U.symm g))⟫_ℂ :=
        (U.inner_map_map _ _).symm
    _ = ⟪f, U (boundedPositionOp Γ hΓ hΓ_bdd (U.symm g))⟫_ℂ := by
        rw [U.apply_symm_apply]

/-- Unitary-conjugated spectral projection $U \hat{P}_\Gamma U^{-1}$ on $L^2(\mathbb{R})$. -/
noncomputable def conjSpectralProjOp (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2)
    (Γ : Set ℝ) (hΓ : MeasurableSet Γ) : ModelBL2 →L[ℂ] ModelBL2 :=
  U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    spectralProjOp Γ hΓ ∘L
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Action of `conjSpectralProjOp U Γ hΓ` on a vector `f`. -/
@[simp]
theorem conjSpectralProjOp_apply (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2)
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) (f : ModelBL2) :
    conjSpectralProjOp U Γ hΓ f = U (spectralProjOp Γ hΓ (U.symm f)) := by
  simp only [conjSpectralProjOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- Unbounded velocity operator $\hat{V}_t = U \hat{X}_t U^{-1}$ (`LinearPMap`) on the unitarily
mapped domain $\{f \in L^2(\mathbb{R}) \mid U^{-1} f \in D(\hat{X}_t)\}$. -/
noncomputable def unboundedVelocityOp (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2) :
    ModelBL2 →ₗ.[ℂ] ModelBL2 where
  domain := unboundedPositionOp.domain.comap U.symm.toLinearEquiv.toLinearMap
  toFun :=
    { toFun := fun f ↦ U (unboundedPositionOp ⟨U.symm f.1, f.2⟩)
      map_add' := fun f g ↦ by
        have hsum : (⟨U.symm (f + g).1, (f + g).2⟩ : unboundedPositionOp.domain) =
            ⟨U.symm f.1, f.2⟩ + ⟨U.symm g.1, g.2⟩ := by
          ext1; exact map_add U.symm f.1 g.1
        rw [hsum, LinearPMap.map_add, map_add]
      map_smul' := fun c f ↦ by
        have hsc : (⟨U.symm (c • f).1, (c • f).2⟩ : unboundedPositionOp.domain) =
            c • ⟨U.symm f.1, f.2⟩ := by
          ext1; exact map_smul U.symm c f.1
        rw [RingHom.id_apply, hsc, LinearPMap.map_smul, map_smul] }

/-- Membership in the domain of `unboundedVelocityOp U`. -/
theorem mem_unboundedVelocityOp_domain_iff (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2) (f : ModelBL2) :
    f ∈ (unboundedVelocityOp U).domain ↔ U.symm f ∈ unboundedPositionOp.domain := Iff.rfl

/-- Evaluation formula for `unboundedVelocityOp U`. -/
theorem unboundedVelocityOp_apply (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2)
    (f : (unboundedVelocityOp U).domain) :
    unboundedVelocityOp U f =
      U (unboundedPositionOp ⟨U.symm f.1, (mem_unboundedVelocityOp_domain_iff U f.1).mp f.2⟩) := by
  exact Eq.symm rfl

/-- Symmetry of the unbounded velocity operator $\hat{V}_t = U \hat{X}_t U^{-1}$ on its domain. -/
theorem unboundedVelocityOp_isSymmetric (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2)
    (f g : (unboundedVelocityOp U).domain) :
    ⟪f.1, unboundedVelocityOp U g⟫_ℂ = ⟪unboundedVelocityOp U f, g.1⟫_ℂ := by
  have hf := (mem_unboundedVelocityOp_domain_iff U f.1).mp f.2
  have hg := (mem_unboundedVelocityOp_domain_iff U g.1).mp g.2
  rw [unboundedVelocityOp_apply U g, unboundedVelocityOp_apply U f]
  calc ⟪f.1, U (unboundedPositionOp ⟨U.symm g.1, hg⟩)⟫_ℂ
      = ⟪U (U.symm f.1), U (unboundedPositionOp ⟨U.symm g.1, hg⟩)⟫_ℂ := by
        rw [U.apply_symm_apply]
    _ = ⟪U.symm f.1, unboundedPositionOp ⟨U.symm g.1, hg⟩⟫_ℂ :=
        U.inner_map_map _ _
    _ = ⟪unboundedPositionOp ⟨U.symm f.1, hf⟩, U.symm g.1⟫_ℂ :=
        unboundedPositionOp_isSymmetric ⟨U.symm f.1, hf⟩ ⟨U.symm g.1, hg⟩
    _ = ⟪U (unboundedPositionOp ⟨U.symm f.1, hf⟩), U (U.symm g.1)⟫_ℂ :=
        (U.inner_map_map _ _).symm
    _ = ⟪U (unboundedPositionOp ⟨U.symm f.1, hf⟩), g.1⟫_ℂ := by
        rw [U.apply_symm_apply]

/-- Compression identity for the continuous-spectrum velocity operator:
$\hat{V}_t(\Gamma) f = \hat{P}'_\Gamma \hat{V}_t (\hat{P}'_\Gamma f)$, where
$\hat{P}'_\Gamma = U \hat{P}_\Gamma U^{-1}$. -/
theorem boundedVelocityOp_eq_conjSpectralProj_comp_unboundedVelocityOp
    (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2) {Γ : Set ℝ} (hΓ : MeasurableSet Γ)
    (hΓ_bdd : Bornology.IsBounded Γ) (f : ModelBL2) :
    have hmem : conjSpectralProjOp U Γ hΓ f ∈ (unboundedVelocityOp U).domain := by
      rw [mem_unboundedVelocityOp_domain_iff, conjSpectralProjOp_apply, U.symm_apply_apply]
      exact spectralProjOp_mem_positionDomain hΓ hΓ_bdd (U.symm f)
    boundedVelocityOp U Γ hΓ hΓ_bdd f =
      conjSpectralProjOp U Γ hΓ (unboundedVelocityOp U ⟨_, hmem⟩) := by
  intro hmem
  rw [boundedVelocityOp_apply, conjSpectralProjOp_apply, unboundedVelocityOp_apply,
    U.symm_apply_apply]
  congr 1
  have h1 : U.symm (conjSpectralProjOp U Γ hΓ f) = spectralProjOp Γ hΓ (U.symm f) := by
    rw [conjSpectralProjOp_apply, U.symm_apply_apply]
  have hsub : (⟨U.symm (conjSpectralProjOp U Γ hΓ f),
      (mem_unboundedVelocityOp_domain_iff U _).mp hmem⟩ : unboundedPositionOp.domain) =
      ⟨spectralProjOp Γ hΓ (U.symm f), spectralProjOp_mem_positionDomain hΓ hΓ_bdd (U.symm f)⟩ :=
    Subtype.ext h1
  rw [hsub]
  exact boundedPositionOp_eq_spectralProjOp_comp_unboundedPositionOp hΓ hΓ_bdd (U.symm f)

/-! ### Explicit Parity-Mixing Unitary Witness for Continuous-Spectrum Non-Commutativity -/

/-- Parity reflection operator $(R f)(x) = f(-x)$ on $L^2(\mathbb{R})$. -/
noncomputable def parityReflection : ModelBL2 →ₗᵢ[ℂ] ModelBL2 :=
  Lp.compMeasurePreservingₗᵢ (E := ℂ) (𝕜 := ℂ) (p := 2)
    (fun x : ℝ ↦ -x) (Measure.measurePreserving_neg (volume : Measure ℝ))

/-- Almost-everywhere pointwise action of `parityReflection`: $(R f)(x) = f(-x)$. -/
theorem parityReflection_coeFn (f : ModelBL2) :
    (parityReflection f : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (f : ℝ → ℂ) (-x) :=
  Lp.coeFn_compMeasurePreserving (E := ℂ) (p := 2) f
    (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma parityReflection_involutive (f : ModelBL2) :
    parityReflection (parityReflection f) = f := by
  apply Lp.ext
  have h1 := parityReflection_coeFn (parityReflection f)
  have h2 := parityReflection_coeFn f
  have h2' : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      (parityReflection f : ℝ → ℂ) (-x) = (f : ℝ → ℂ) x := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h2
    filter_upwards [hcomp] with x hx
    simpa using hx
  filter_upwards [h1, h2'] with x hx1 hx2
  exact hx1.trans hx2

private lemma parityReflection_inner (f g : ModelBL2) :
    ⟪parityReflection f, g⟫_ℂ = ⟪f, parityReflection g⟫_ℂ := by
  calc ⟪parityReflection f, g⟫_ℂ
      = ⟪parityReflection (parityReflection f), parityReflection g⟫_ℂ :=
        (parityReflection.inner_map_map _ _).symm
    _ = ⟪f, parityReflection g⟫_ℂ := by rw [parityReflection_involutive]

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The explicit unitary operator $U = \frac{1}{\sqrt{2}} (I + i R)$ on $L^2(\mathbb{R})$, where
$(R f)(x) = f(-x)$ is parity reflection. -/
noncomputable def parityMixUnitary : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2 :=
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let fwd : ModelBL2 →ₗ[ℂ] ModelBL2 :=
    c • (LinearMap.id + Complex.I • parityReflection.toLinearMap)
  let bwd : ModelBL2 →ₗ[ℂ] ModelBL2 :=
    c • (LinearMap.id - Complex.I • parityReflection.toLinearMap)
  have hc2 : c * c = (2 : ℂ)⁻¹ := inv_sqrt_two_mul_self
  have hcoeff1 : c * (Complex.I * c) = (2 : ℂ)⁻¹ * Complex.I := by
    calc c * (Complex.I * c) = (c * c) * Complex.I := by ring
      _ = (2 : ℂ)⁻¹ * Complex.I := by rw [hc2]
  have hcoeff2 : c * (Complex.I * (c * Complex.I)) = -(2 : ℂ)⁻¹ := by
    calc c * (Complex.I * (c * Complex.I)) = (c * c) * (Complex.I * Complex.I) := by ring
      _ = -(2 : ℂ)⁻¹ := by rw [hc2, Complex.I_mul_I]; ring
  have hcoeff3 : c * (c * Complex.I) = (2 : ℂ)⁻¹ * Complex.I := by
    calc c * (c * Complex.I) = (c * c) * Complex.I := by ring
      _ = (2 : ℂ)⁻¹ * Complex.I := by rw [hc2]
  have hfb : fwd.comp bwd = LinearMap.id := by
    ext1 f
    change c • ((c • (f - Complex.I • parityReflection f)) +
      Complex.I • parityReflection (c • (f - Complex.I • parityReflection f))) = f
    rw [map_smul, map_sub, map_smul, parityReflection_involutive]
    set y := parityReflection f
    simp only [smul_add, smul_sub, smul_smul]
    rw [hc2, hcoeff1, hcoeff2, hcoeff3]
    calc (2 : ℂ)⁻¹ • f - ((2 : ℂ)⁻¹ * Complex.I) • y +
          (((2 : ℂ)⁻¹ * Complex.I) • y - (-(2 : ℂ)⁻¹) • f)
        = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • f := by
          rw [neg_smul, sub_neg_eq_add, add_smul]; abel
      _ = f := by norm_num
  have hbf : bwd.comp fwd = LinearMap.id := by
    ext1 f
    change c • ((c • (f + Complex.I • parityReflection f)) -
      Complex.I • parityReflection (c • (f + Complex.I • parityReflection f))) = f
    rw [map_smul, map_add, map_smul, parityReflection_involutive]
    set y := parityReflection f
    simp only [smul_add, smul_sub, smul_smul]
    rw [hc2, hcoeff1, hcoeff2, hcoeff3]
    calc (2 : ℂ)⁻¹ • f + ((2 : ℂ)⁻¹ * Complex.I) • y -
          (((2 : ℂ)⁻¹ * Complex.I) • y + (-(2 : ℂ)⁻¹) • f)
        = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • f := by
          rw [neg_smul, add_smul]; abel
      _ = f := by norm_num
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd bwd hfb hbf
    norm_map' := fun f ↦ by
      change ‖fwd f‖ = ‖f‖
      have hnorm_sq : ‖fwd f‖ ^ 2 = ‖f‖ ^ 2 := by
        have h_inner : (‖fwd f‖ ^ 2 : ℂ) = ⟪fwd f, fwd f⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        have h_inner_f : (‖f‖ ^ 2 : ℂ) = ⟪f, f⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        apply Complex.ofReal_injective
        rw [Complex.ofReal_pow, Complex.ofReal_pow, h_inner, h_inner_f]
        simp only [fwd, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
          LinearIsometry.coe_toLinearMap, inner_smul_left, inner_smul_right, inner_add_left,
          inner_add_right]
        have hconj_c : (starRingEnd ℂ) c = c := by simp [c]
        rw [hconj_c, parityReflection.inner_map_map, parityReflection_inner f f, Complex.conj_I]
        have h_calc : c * (c * (⟪f, f⟫_ℂ + -Complex.I * ⟪f, parityReflection f⟫_ℂ) +
            Complex.I * (c * (⟪f, parityReflection f⟫_ℂ + -Complex.I * ⟪f, f⟫_ℂ))) =
            (c * c) * ((1 - Complex.I * Complex.I) * ⟪f, f⟫_ℂ) := by ring
        rw [h_calc, hc2, Complex.I_mul_I]
        ring
      nlinarith [norm_nonneg (fwd f), norm_nonneg f] }

/-- Forward formula for `parityMixUnitary`. -/
theorem parityMixUnitary_apply (f : ModelBL2) :
    parityMixUnitary f =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (f + Complex.I • parityReflection f) := by
  exact Eq.symm rfl

/-- Inverse formula for `parityMixUnitary`. -/
theorem parityMixUnitary_symm_apply (f : ModelBL2) :
    parityMixUnitary.symm f =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (f - Complex.I • parityReflection f) := by
  exact Eq.symm rfl

private lemma parityMix_conj_anti {A : ModelBL2 → ModelBL2}
    (hsub : ∀ x y, A (x - y) = A x - A y)
    (hsmul : ∀ (a : ℂ) x, A (a • x) = a • A x)
    (hanti : ∀ x, A (parityReflection x) = -parityReflection (A x)) (f : ModelBL2) :
    parityMixUnitary (A (parityMixUnitary.symm f)) = Complex.I • parityReflection (A f) := by
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc2 : c * c = (2 : ℂ)⁻¹ := inv_sqrt_two_mul_self
  rw [parityMixUnitary_apply, parityMixUnitary_symm_apply]
  change c • (A (c • (f - Complex.I • parityReflection f)) +
    Complex.I • parityReflection (A (c • (f - Complex.I • parityReflection f)))) = _
  rw [hsmul, hsub, hsmul, hanti]
  simp only [smul_neg, sub_neg_eq_add, map_smul, map_add, parityReflection_involutive]
  set x := A f
  set y := parityReflection x
  simp only [smul_add, smul_smul]
  have hcoeff1 : c * (Complex.I * c) = (2 : ℂ)⁻¹ * Complex.I := by
    calc c * (Complex.I * c) = (c * c) * Complex.I := by ring
      _ = (2 : ℂ)⁻¹ * Complex.I := by rw [hc2]
  have hcoeff2 : c * (Complex.I * (c * Complex.I)) = -(2 : ℂ)⁻¹ := by
    calc c * (Complex.I * (c * Complex.I)) = (c * c) * (Complex.I * Complex.I) := by ring
      _ = -(2 : ℂ)⁻¹ := by rw [hc2, Complex.I_mul_I]; ring
  have hcoeff3 : c * (c * Complex.I) = (2 : ℂ)⁻¹ * Complex.I := by
    calc c * (c * Complex.I) = (c * c) * Complex.I := by ring
      _ = (2 : ℂ)⁻¹ * Complex.I := by rw [hc2]
  rw [hc2, hcoeff1, hcoeff2, hcoeff3]
  calc (2 : ℂ)⁻¹ • x + ((2 : ℂ)⁻¹ * Complex.I) • y +
        (((2 : ℂ)⁻¹ * Complex.I) • y + (-(2 : ℂ)⁻¹) • x)
      = ((2 : ℂ)⁻¹ + -(2 : ℂ)⁻¹) • x +
        ((2 : ℂ)⁻¹ * Complex.I + (2 : ℂ)⁻¹ * Complex.I) • y := by
          rw [add_smul, add_smul]; abel
    _ = (0 : ℂ) • x + Complex.I • y := by
          congr 1
          · congr 1; ring
          · congr 1; ring
    _ = Complex.I • y := by simp

private lemma boundedPositionOp_parityReflection_symm {L : ℝ} (f : ModelBL2) :
    let Λ : Set ℝ := Set.Icc (-L) L
    let hΛ : MeasurableSet Λ := measurableSet_Icc
    let hΛ_bdd : Bornology.IsBounded Λ := Metric.isBounded_Icc (-L) L
    boundedPositionOp Λ hΛ hΛ_bdd (parityReflection f) =
      -parityReflection (boundedPositionOp Λ hΛ hΛ_bdd f) := by
  intro Λ hΛ hΛ_bdd
  apply Lp.ext
  have hXneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (boundedPositionOp_coeFn hΛ hΛ_bdd f)
  filter_upwards [boundedPositionOp_coeFn hΛ hΛ_bdd (parityReflection f),
    Lp.coeFn_neg (parityReflection (boundedPositionOp Λ hΛ hΛ_bdd f)),
    parityReflection_coeFn (boundedPositionOp Λ hΛ hΛ_bdd f),
    hXneg, parityReflection_coeFn f] with x h1 hneg h2 h3 h4
  rw [h1, hneg, Pi.neg_apply, h2, h3]
  have hiff : -x ∈ Λ ↔ x ∈ Λ := by
    simp only [Λ, Set.mem_Icc]
    constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Λ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mpr hx), h4]
    simp only [Complex.ofReal_neg]; ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mp hx), neg_zero]

private lemma boundedPositionOp_sq_indicator_ne_zero {L : ℝ} (hL : 0 < L) :
    let Λ : Set ℝ := Set.Icc (-L) L
    let hΛ : MeasurableSet Λ := measurableSet_Icc
    let hΛ_bdd : Bornology.IsBounded Λ := Metric.isBounded_Icc (-L) L
    let E : Set ℝ := Set.Icc (0 : ℝ) L
    let f : ModelBL2 :=
      indicatorConstLp 2 (measurableSet_Icc : MeasurableSet E) measure_Icc_lt_top.ne (1 : ℂ)
    boundedPositionOp Λ hΛ hΛ_bdd (boundedPositionOp Λ hΛ hΛ_bdd f) ≠ 0 := by
  intro Λ hΛ hΛ_bdd E f h_XXf_zero
  let XΛ := boundedPositionOp Λ hΛ hΛ_bdd
  have h_ae : (fun x : ℝ ↦ (XΛ (XΛ f) : ℝ → ℂ) x) =ᵐ[volume] fun _ : ℝ ↦ (0 : ℂ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    rw [h_XXf_zero, hx, Pi.zero_apply]
  have h_ae2 : (fun x : ℝ ↦ (XΛ (XΛ f) : ℝ → ℂ) x) =ᵐ[volume]
      fun x : ℝ ↦ if x ∈ E then (x : ℂ) ^ 2 else 0 := by
    filter_upwards [boundedPositionOp_coeFn hΛ hΛ_bdd (XΛ f),
      boundedPositionOp_coeFn hΛ hΛ_bdd f,
      indicatorConstLp_coeFn (p := 2) (hs := (measurableSet_Icc : MeasurableSet E))
        (hμs := measure_Icc_lt_top.ne) (c := (1 : ℂ))] with x h1 h2 h3
    have h3' : (f : ℝ → ℂ) x = E.indicator (fun _ ↦ (1 : ℂ)) x := h3
    rw [h1]
    by_cases hxE : x ∈ E
    · have hxΛ : x ∈ Λ := ⟨by linarith [hxE.1], hxE.2⟩
      rw [Set.indicator_of_mem hxΛ, h2, Set.indicator_of_mem hxΛ, h3', Set.indicator_of_mem hxE]
      simp only [hxE, ↓reduceIte]; ring
    · simp only [hxE, ↓reduceIte]
      by_cases hxΛ : x ∈ Λ
      · rw [Set.indicator_of_mem hxΛ, h2, Set.indicator_of_mem hxΛ, h3',
          Set.indicator_of_notMem hxE, mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem hxΛ]
  have h_null : volume (Set.Ioo (0 : ℝ) L) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (h_ae.symm.trans h_ae2))
    intro heq
    have hxE : x ∈ E := ⟨hx.1.le, hx.2.le⟩
    simp only [hxE, ↓reduceIte] at heq
    exact hx.1.ne' (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp heq.symm))
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h_null
  linarith

private lemma boundedPositionOp_boundedVelocityOp_apply_ne_comm {L : ℝ} (hL : 0 < L) :
    let Λ : Set ℝ := Set.Icc (-L) L
    let hΛ : MeasurableSet Λ := measurableSet_Icc
    let hΛ_bdd : Bornology.IsBounded Λ := Metric.isBounded_Icc (-L) L
    let f : ModelBL2 :=
      indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) L))
        measure_Icc_lt_top.ne (1 : ℂ)
    boundedPositionOp Λ hΛ hΛ_bdd (boundedVelocityOp parityMixUnitary Λ hΛ hΛ_bdd f) ≠
      boundedVelocityOp parityMixUnitary Λ hΛ hΛ_bdd (boundedPositionOp Λ hΛ hΛ_bdd f) := by
  intro Λ hΛ hΛ_bdd f h_eq
  let XΛ := boundedPositionOp Λ hΛ hΛ_bdd
  let VΛ := boundedVelocityOp parityMixUnitary Λ hΛ hΛ_bdd
  have hV_eq : ∀ g : ModelBL2, VΛ g = Complex.I • parityReflection (XΛ g) := fun g ↦ by
    rw [show VΛ g = parityMixUnitary (XΛ (parityMixUnitary.symm g)) from
      boundedVelocityOp_apply parityMixUnitary hΛ hΛ_bdd g]
    exact parityMix_conj_anti (fun x y ↦ map_sub XΛ x y) (fun a x ↦ map_smul XΛ a x)
      (boundedPositionOp_parityReflection_symm (L := L)) g
  have h_lhs : XΛ (VΛ f) = (-Complex.I) • parityReflection (XΛ (XΛ f)) := by
    rw [hV_eq f, map_smul, boundedPositionOp_parityReflection_symm (L := L) (XΛ f),
      smul_neg, neg_smul]
  have h_rhs : VΛ (XΛ f) = Complex.I • parityReflection (XΛ (XΛ f)) := hV_eq (XΛ f)
  have h_zero : parityReflection (XΛ (XΛ f)) = 0 := by
    have h1 : (2 * Complex.I) • parityReflection (XΛ (XΛ f)) = 0 := by
      have h_eq' : (-Complex.I) • parityReflection (XΛ (XΛ f)) =
          Complex.I • parityReflection (XΛ (XΛ f)) := h_lhs.symm.trans (h_eq.trans h_rhs)
      calc (2 * Complex.I) • parityReflection (XΛ (XΛ f))
          = Complex.I • parityReflection (XΛ (XΛ f)) -
              (-Complex.I) • parityReflection (XΛ (XΛ f)) := by
                rw [neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul]
        _ = 0 := sub_eq_zero.mpr h_eq'.symm
    exact (smul_eq_zero.mp h1).resolve_left (by simp [Complex.I_ne_zero])
  have h_XXf_zero : XΛ (XΛ f) = 0 := by
    rw [← parityReflection_involutive (XΛ (XΛ f)), h_zero, map_zero]
  exact boundedPositionOp_sq_indicator_ne_zero hL h_XXf_zero

/-- **Section 4.D (`b2.tex`, line 1115)**: for every $L > 0$, on $\Lambda = [-L, L]$, the bounded
continuous-spectrum position operator $\hat{X}_t(\Lambda)$ and velocity operator
$\hat{V}_t(\Lambda) = U \hat{X}_t(\Lambda) U^{-1}$ (for $U = \mathrm{parityMixUnitary}$) do not
commute: $[\hat{X}_t(\Lambda), \hat{V}_t(\Lambda)] \neq 0$. -/
theorem boundedPositionOp_boundedVelocityOp_ne_comm {L : ℝ} (hL : 0 < L) :
    let Λ : Set ℝ := Set.Icc (-L) L
    let hΛ : MeasurableSet Λ := measurableSet_Icc
    let hΛ_bdd : Bornology.IsBounded Λ := Metric.isBounded_Icc (-L) L
    boundedPositionOp Λ hΛ hΛ_bdd ∘L boundedVelocityOp parityMixUnitary Λ hΛ hΛ_bdd ≠
      boundedVelocityOp parityMixUnitary Λ hΛ hΛ_bdd ∘L boundedPositionOp Λ hΛ hΛ_bdd := by
  intro Λ hΛ hΛ_bdd hcomm
  let f : ModelBL2 :=
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) L))
      measure_Icc_lt_top.ne (1 : ℂ)
  exact boundedPositionOp_boundedVelocityOp_apply_ne_comm hL
    (congrArg (fun T : ModelBL2 →L[ℂ] ModelBL2 ↦ T f) hcomm)

/-- **Section 4.D, Equation (34) (`b2.tex`, line 1119)**: $[\hat{X}_t, \hat{V}_t] \neq 0$ on a
common domain vector $f \in D(\hat{X}_t \hat{V}_t) \cap D(\hat{V}_t \hat{X}_t)$ in
$L^2(\mathbb{R})$. -/
theorem unboundedPositionOp_unboundedVelocityOp_ne_comm :
    ∃ (U : ModelBL2 ≃ₗᵢ[ℂ] ModelBL2) (f : ModelBL2)
      (hfX : f ∈ unboundedPositionOp.domain)
      (hfV : f ∈ (unboundedVelocityOp U).domain)
      (hXfV : unboundedPositionOp ⟨f, hfX⟩ ∈ (unboundedVelocityOp U).domain)
      (hVfX : unboundedVelocityOp U ⟨f, hfV⟩ ∈ unboundedPositionOp.domain),
      unboundedPositionOp ⟨unboundedVelocityOp U ⟨f, hfV⟩, hVfX⟩ ≠
        unboundedVelocityOp U ⟨unboundedPositionOp ⟨f, hfX⟩, hXfV⟩ := by
  let Λ : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hΛ : MeasurableSet Λ := measurableSet_Icc
  have hΛ_bdd : Bornology.IsBounded Λ := Metric.isBounded_Icc (-1) 1
  let XΛ := boundedPositionOp Λ hΛ hΛ_bdd
  let VΛ := boundedVelocityOp parityMixUnitary Λ hΛ hΛ_bdd
  have hPΛ_parity : ∀ g : ModelBL2,
      spectralProjOp Λ hΛ (parityReflection g) = parityReflection (spectralProjOp Λ hΛ g) := by
    intro g
    apply Lp.ext
    have hPneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (spectralProjOp_coeFn hΛ g)
    filter_upwards [spectralProjOp_coeFn hΛ (parityReflection g),
      parityReflection_coeFn (spectralProjOp Λ hΛ g), hPneg, parityReflection_coeFn g]
      with x h1 h2 h3 h4
    rw [h1, h2, h3]
    have hiff : -x ∈ Λ ↔ x ∈ Λ := by
      simp only [Λ, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    by_cases hx : x ∈ Λ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mpr hx), h4]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mp hx)]
  have hPΛ_mix : ∀ g : ModelBL2,
      spectralProjOp Λ hΛ (parityMixUnitary g) = parityMixUnitary (spectralProjOp Λ hΛ g) := by
    intro g
    rw [parityMixUnitary_apply, parityMixUnitary_apply, map_smul, map_add, map_smul, hPΛ_parity]
  have hPΛ_mix_symm : ∀ g : ModelBL2,
      spectralProjOp Λ hΛ (parityMixUnitary.symm g) =
        parityMixUnitary.symm (spectralProjOp Λ hΛ g) := by
    intro g
    rw [parityMixUnitary_symm_apply, parityMixUnitary_symm_apply, map_smul, map_sub, map_smul,
      hPΛ_parity]
  let E : Set ℝ := Set.Icc (0 : ℝ) 1
  have hE_meas : MeasurableSet E := measurableSet_Icc
  have hE_fin : volume E ≠ ∞ := measure_Icc_lt_top.ne
  let f : ModelBL2 := indicatorConstLp 2 hE_meas hE_fin (1 : ℂ)
  have hf_proj : spectralProjOp Λ hΛ f = f := by
    apply Lp.ext
    filter_upwards [spectralProjOp_coeFn hΛ f,
      indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := hE_fin) (c := (1 : ℂ))]
      with x h1 h2
    have h2' : (f : ℝ → ℂ) x = E.indicator (fun _ ↦ (1 : ℂ)) x := h2
    rw [h1]
    by_cases hxΛ : x ∈ Λ
    · rw [Set.indicator_of_mem hxΛ]
    · have hxE : x ∉ E := fun h ↦ hxΛ ⟨by linarith [h.1], h.2⟩
      rw [Set.indicator_of_notMem hxΛ, h2', Set.indicator_of_notMem hxE]
  have hdom_of_proj : ∀ g : ModelBL2, spectralProjOp Λ hΛ g = g →
      g ∈ unboundedPositionOp.domain := fun g hg ↦ by
    rw [← hg]; exact spectralProjOp_mem_positionDomain hΛ hΛ_bdd g
  have hX_eq_XΛ : ∀ (g : ModelBL2) (hg : spectralProjOp Λ hΛ g = g),
      unboundedPositionOp ⟨g, hdom_of_proj g hg⟩ = XΛ g := fun g hg ↦ by
    have h1 := boundedPositionOp_eq_spectralProjOp_comp_unboundedPositionOp hΛ hΛ_bdd g
    have hproj_X : spectralProjOp Λ hΛ (unboundedPositionOp ⟨g, hdom_of_proj g hg⟩) =
        unboundedPositionOp ⟨g, hdom_of_proj g hg⟩ := by
      apply Lp.ext
      have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] Λ.indicator (g : ℝ → ℂ) := by
        have := spectralProjOp_coeFn hΛ g; rwa [hg] at this
      filter_upwards [spectralProjOp_coeFn hΛ (unboundedPositionOp ⟨g, hdom_of_proj g hg⟩),
        unboundedPositionOp_coeFn ⟨g, hdom_of_proj g hg⟩, hg_ae] with x h1' h2' h3'
      rw [h1']
      by_cases hxΛ : x ∈ Λ
      · rw [Set.indicator_of_mem hxΛ]
      · rw [Set.indicator_of_notMem hxΛ, h2', h3', Set.indicator_of_notMem hxΛ, mul_zero]
    rw [h1]
    have hsub : (⟨spectralProjOp Λ hΛ g, spectralProjOp_mem_positionDomain hΛ hΛ_bdd g⟩ :
        unboundedPositionOp.domain) = ⟨g, hdom_of_proj g hg⟩ := Subtype.ext hg
    rw [hsub, hproj_X]
  have hXΛ_proj : ∀ g : ModelBL2, spectralProjOp Λ hΛ (XΛ g) = XΛ g := fun g ↦ by
    rw [boundedPositionOp_eq_spectralProjOp_comp_unboundedPositionOp hΛ hΛ_bdd g]
    exact congrArg (fun T : ModelBL2 →L[ℂ] ModelBL2 ↦ T _) (spectralProjOp_idempotent hΛ)
  have hVΛ_proj : ∀ g : ModelBL2, spectralProjOp Λ hΛ (VΛ g) = VΛ g := fun g ↦ by
    rw [show VΛ g = parityMixUnitary (XΛ (parityMixUnitary.symm g)) from
      boundedVelocityOp_apply parityMixUnitary hΛ hΛ_bdd g, hPΛ_mix, hXΛ_proj]
  have hV_dom_of_proj : ∀ g : ModelBL2, spectralProjOp Λ hΛ g = g →
      g ∈ (unboundedVelocityOp parityMixUnitary).domain := fun g hg ↦ by
    rw [mem_unboundedVelocityOp_domain_iff]
    exact hdom_of_proj (parityMixUnitary.symm g) (by rw [hPΛ_mix_symm, hg])
  have hV_eq_VΛ : ∀ (g : ModelBL2) (hg : spectralProjOp Λ hΛ g = g),
      unboundedVelocityOp parityMixUnitary ⟨g, hV_dom_of_proj g hg⟩ = VΛ g := fun g hg ↦ by
    rw [unboundedVelocityOp_apply, boundedVelocityOp_apply]
    congr 1
    exact hX_eq_XΛ (parityMixUnitary.symm g) (by rw [hPΛ_mix_symm, hg])
  have hfX : f ∈ unboundedPositionOp.domain := hdom_of_proj f hf_proj
  have hfV : f ∈ (unboundedVelocityOp parityMixUnitary).domain := hV_dom_of_proj f hf_proj
  have hXf_proj : spectralProjOp Λ hΛ (unboundedPositionOp ⟨f, hfX⟩) =
      unboundedPositionOp ⟨f, hfX⟩ := by
    rw [hX_eq_XΛ f hf_proj]; exact hXΛ_proj f
  have hVf_proj : spectralProjOp Λ hΛ (unboundedVelocityOp parityMixUnitary ⟨f, hfV⟩) =
      unboundedVelocityOp parityMixUnitary ⟨f, hfV⟩ := by
    rw [hV_eq_VΛ f hf_proj]; exact hVΛ_proj f
  have hXfV : unboundedPositionOp ⟨f, hfX⟩ ∈ (unboundedVelocityOp parityMixUnitary).domain :=
    hV_dom_of_proj _ hXf_proj
  have hVfX : unboundedVelocityOp parityMixUnitary ⟨f, hfV⟩ ∈ unboundedPositionOp.domain :=
    hdom_of_proj _ hVf_proj
  refine ⟨parityMixUnitary, f, hfX, hfV, hXfV, hVfX, fun hcomm ↦ ?_⟩
  have h1 : unboundedPositionOp ⟨unboundedVelocityOp parityMixUnitary ⟨f, hfV⟩, hVfX⟩ =
      XΛ (VΛ f) := by
    rw [hX_eq_XΛ _ hVf_proj, hV_eq_VΛ f hf_proj]
  have h2 : unboundedVelocityOp parityMixUnitary ⟨unboundedPositionOp ⟨f, hfX⟩, hXfV⟩ =
      VΛ (XΛ f) := by
    rw [hV_eq_VΛ _ hXf_proj, hX_eq_XΛ f hf_proj]
  exact boundedPositionOp_boundedVelocityOp_apply_ne_comm (L := 1) one_pos
    (h1.symm.trans (hcomm.trans h2))

/-! ### Section 4.E: Hilbert-Space Ehrenfest Weak Limit -/

section HilbertEhrenfest

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Difference-quotient velocity operator $\hat{V}_t(t') = (t' - t)^{-1} (\hat{X}_{t'} -
\hat{X}_t)$ on a complex Hilbert space $H$ (Section 4.E, `b2.tex`, line 1157). -/
noncomputable def hilbertMeanVelocityOp (X : ℝ → H →L[ℂ] H) (t t' : ℝ) : H →L[ℂ] H :=
  (((t' - t : ℝ)⁻¹ : ℝ) : ℂ) • (X t' - X t)

/-- Hilbert-space expectation linearity (Section 4.E, `b2.tex`, line 1157):
$\mathrm{Re}\langle \psi, \hat{V}_t(t') \psi \rangle =
(\mathrm{Re}\langle \psi, \hat{X}_{t'} \psi \rangle -
\mathrm{Re}\langle \psi, \hat{X}_t \psi \rangle) / (t' - t)$. -/
theorem re_inner_hilbertMeanVelocityOp (X : ℝ → H →L[ℂ] H) (ψ : H) (t t' : ℝ) :
    RCLike.re ⟪ψ, hilbertMeanVelocityOp X t t' ψ⟫_ℂ =
      (RCLike.re ⟪ψ, X t' ψ⟫_ℂ - RCLike.re ⟪ψ, X t ψ⟫_ℂ) / (t' - t) := by
  simp only [hilbertMeanVelocityOp, smul_apply, sub_apply, inner_smul_right, inner_sub_right,
    RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re]
  ring

/-- **Section 4.E Hilbert-space Ehrenfest weak limit (`b2.tex`, line 1161)**: under Ehrenfest's
equation $\frac{d}{dt} \mathrm{Re}\langle \psi, \hat{X}_t \psi \rangle = \frac{1}{m}
\mathrm{Re}\langle \psi, \hat{P}_t \psi \rangle$, the weak limit of the Model B velocity
operator as $t' \to t$ equals $\frac{1}{m} \mathrm{Re}\langle \psi, \hat{P}_t \psi \rangle$. -/
theorem tendsto_re_inner_hilbertMeanVelocityOp_ehrenfest (X : ℝ → H →L[ℂ] H) (P_t : H →L[ℂ] H)
    (ψ : H) {t m : ℝ}
    (hEhrenfest : HasDerivAt (fun τ ↦ RCLike.re ⟪ψ, X τ ψ⟫_ℂ)
      (RCLike.re ⟪ψ, P_t ψ⟫_ℂ / m) t) :
    Tendsto (fun t' : ℝ ↦ RCLike.re ⟪ψ, hilbertMeanVelocityOp X t t' ψ⟫_ℂ)
      (𝓝[≠] t) (𝓝 (RCLike.re ⟪ψ, P_t ψ⟫_ℂ / m)) := by
  simpa only [re_inner_hilbertMeanVelocityOp X ψ t] using
    tendsto_expectation_meanVelocity_ehrenfest hEhrenfest

end HilbertEhrenfest

end Papers.arxiv_1803_04916
