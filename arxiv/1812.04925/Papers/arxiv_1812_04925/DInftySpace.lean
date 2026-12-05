module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_1812_04925.BohrCahen
public import Papers.arxiv_1812_04925.RieszApprox

/-!
# Almost Periodicity and Normed Space Structure on $\mathcal{D}_\infty^{ext}(\lambda)$

Formalization of Corollary 3.9 (`main.tex:532–544`) and the normed space structures on
$(\mathcal{D}_\infty^{ext}(\lambda), \|\cdot\|_\infty)$ and
$(\mathcal{D}_\infty(\lambda), \|\cdot\|_\infty)$ (`main.tex:536, 730`) of Ingo Schoolmann,
*On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v1`).

## Main declarations

- `isUniformlyAlmostPeriodic_extFun_verticalLine`, `tendsto_mean_extFun_mul_exp`,
  `norm_coeff_le_norm`
- `DInftyExt.ofBoundedHolomorphicExtOn`, `dInftyExtSubmodule`,
  `normedAddCommGroupDInftyExt`, `normedSpaceDInftyExt`
- `DInfty.toDInftyExt`, `DInfty.norm`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v1`), Sections 3 and 5 (Corollary 3.9, lines 531–544 and 730).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology Interval

/-! ### Almost periodicity on vertical lines and coefficient formula (Corollary 3.9) -/

private lemma norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) θ,
      HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    simpa [Function.comp_def, mul_comm] using
      (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t hlin
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have h1 : ∀ t ∈ uIoc (0 : ℝ) θ,
      ‖Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; simp
  exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans_eq (by simp)

private lemma isUniformlyAlmostPeriodic_finset_exp_sum {F : Finset ℕ} (c : ℕ → ℂ)
    (lam : ℕ → ℝ) :
    IsUniformlyAlmostPeriodic (fun t : ℝ ↦
      ∑ n ∈ F, c n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I)) := by
  refine (isUniformlyAlmostPeriodic_iff _).mpr ⟨by fun_prop, fun ε hε ↦ ?_⟩
  classical
  let S_coeff : ℝ := ∑ n ∈ F, ‖c n‖ + 1
  have hS_pos : 0 < S_coeff := by positivity
  let M : ℕ := ⌈(2 * Real.pi * S_coeff) / ε⌉₊ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let cell : ℝ → (F → Fin M) := fun t i ↦
    ⟨min (M - 1) ⌊Int.fract (t * lam i.1 / (2 * Real.pi)) * (M : ℝ)⌋₊, by omega⟩
  let visited : Finset (F → Fin M) := Finset.univ.filter fun k ↦ ∃ t : ℝ, cell t = k
  have hvis_ne : visited.Nonempty :=
    ⟨cell 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩⟩
  let rep : (F → Fin M) → ℝ := fun k ↦
    if hk : ∃ t : ℝ, cell t = k then Classical.choose hk else 0
  have hrep_spec : ∀ k ∈ visited, cell (rep k) = k := by
    intro k hk
    have hex : ∃ t : ℝ, cell t = k := (Finset.mem_filter.mp hk).2
    dsimp [rep]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  let L : ℝ := visited.sup' hvis_ne (fun k ↦ |rep k|) + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ visited.sup' hvis_ne (fun k ↦ |rep k|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |rep k|) hvis_ne.choose_spec)
    dsimp [L]; linarith
  refine ⟨2 * L, by linarith, fun a ↦ ?_⟩
  let b : ℝ := a + L
  let k : F → Fin M := cell (-b)
  have hk_vis : k ∈ visited := Finset.mem_filter.mpr ⟨Finset.mem_univ _, -b, rfl⟩
  have hrep_le : |rep k| ≤ L := by
    have h1 := Finset.le_sup' (fun j ↦ |rep j|) hk_vis
    dsimp [L]; linarith
  let τ : ℝ := b + rep k
  refine ⟨τ, ⟨by linarith [neg_abs_le (rep k)], by linarith [le_abs_self (rep k)]⟩, fun t ↦ ?_⟩
  have hcell_eq : cell (rep k) = cell (-b) := hrep_spec k hk_vis
  have hterm : ∀ i : F,
      ‖c i.1 * Complex.exp (-(lam i.1 : ℂ) * ((t + τ : ℝ) : ℂ) * Complex.I) -
        c i.1 * Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I)‖ ≤
      ‖c i.1‖ * (2 * Real.pi / (M : ℝ)) := by
    intro i
    let u₁ : ℝ := -b * lam i.1 / (2 * Real.pi)
    let u₂ : ℝ := rep k * lam i.1 / (2 * Real.pi)
    have hci : (cell (rep k) i).1 = (cell (-b) i).1 := congr_arg (fun f ↦ (f i).1) hcell_eq
    have hfrac_diff : |Int.fract u₂ - Int.fract u₁| ≤ 1 / (M : ℝ) := by
      have hf₁0 := Int.fract_nonneg u₁
      have hf₁1 := Int.fract_lt_one u₁
      have hf₂0 := Int.fract_nonneg u₂
      have hf₂1 := Int.fract_lt_one u₂
      have hm1 : Int.fract u₁ * (M : ℝ) < (M : ℝ) := (mul_lt_iff_lt_one_left hM_pos).mpr hf₁1
      have hm2 : Int.fract u₂ * (M : ℝ) < (M : ℝ) := (mul_lt_iff_lt_one_left hM_pos).mpr hf₂1
      have hfl1 : ⌊Int.fract u₁ * (M : ℝ)⌋₊ ≤ M - 1 :=
        Nat.le_sub_one_of_lt ((Nat.floor_lt (by positivity)).mpr hm1)
      have hfl2 : ⌊Int.fract u₂ * (M : ℝ)⌋₊ ≤ M - 1 :=
        Nat.le_sub_one_of_lt ((Nat.floor_lt (by positivity)).mpr hm2)
      dsimp [cell, u₁, u₂] at hci
      rw [min_eq_right hfl2, min_eq_right hfl1] at hci
      set m : ℕ := ⌊Int.fract u₁ * (M : ℝ)⌋₊
      have h1a : (m : ℝ) ≤ Int.fract u₁ * (M : ℝ) := Nat.floor_le (by positivity)
      have h1b : Int.fract u₁ * (M : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2a : (m : ℝ) ≤ Int.fract u₂ * (M : ℝ) := hci ▸ Nat.floor_le (by positivity)
      have h2b : Int.fract u₂ * (M : ℝ) < (m : ℝ) + 1 := hci ▸ Nat.lt_floor_add_one _
      rw [abs_le]
      constructor
      · rw [neg_le, le_div_iff₀ hM_pos]; nlinarith
      · rw [le_div_iff₀ hM_pos]; nlinarith
    let z : ℤ := ⌊u₂⌋ - ⌊u₁⌋
    have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hτ_diff : |τ * lam i.1 - (z : ℝ) * (2 * Real.pi)| ≤ 2 * Real.pi / (M : ℝ) := by
      have hu_eq : u₂ - u₁ - (z : ℝ) = Int.fract u₂ - Int.fract u₁ := by
        dsimp [z]; unfold Int.fract; push_cast; ring
      have hτ_eq : τ * lam i.1 - (z : ℝ) * (2 * Real.pi) =
          (2 * Real.pi) * (u₂ - u₁ - (z : ℝ)) := by
        dsimp [τ, u₁, u₂]; field_simp [h2π]; ring
      rw [hτ_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), hu_eq]
      calc (2 * Real.pi) * |Int.fract u₂ - Int.fract u₁|
          ≤ (2 * Real.pi) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hfrac_diff (by positivity)
        _ = 2 * Real.pi / (M : ℝ) := by ring
    let θ : ℝ := -(τ * lam i.1 - (z : ℝ) * (2 * Real.pi))
    have hexp_per : Complex.exp (-(lam i.1 : ℂ) * ((t + τ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) := by
      have hz_per : Complex.exp ((-z : ℤ) * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I (-z)
      have hsum_arg : -(lam i.1 : ℂ) * ((t + τ : ℝ) : ℂ) * Complex.I =
          (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I + (θ : ℂ) * Complex.I) +
            ((-z : ℤ) * (2 * Real.pi * Complex.I)) := by
        dsimp [θ]; push_cast; ring
      rw [hsum_arg, Complex.exp_add, Complex.exp_add, hz_per, mul_one]
    rw [hexp_per, ← mul_assoc, ← mul_sub_one, norm_mul, norm_mul, Complex.norm_exp]
    have hre0 : (-(lam i.1 : ℂ) * (t : ℂ) * Complex.I).re = 0 := by simp
    rw [hre0, Real.exp_zero, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hθ_abs : |θ| ≤ 2 * Real.pi / (M : ℝ) := by
      dsimp [θ]; rw [abs_neg]; exact hτ_diff
    exact (norm_cexp_ofReal_mul_I_sub_one_le θ).trans hθ_abs
  have hM_ge : (2 * Real.pi * S_coeff) / ε ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil ((2 * Real.pi * S_coeff) / ε)
    have h2 : (⌈(2 * Real.pi * S_coeff) / ε⌉₊ : ℝ) ≤ (M : ℝ) := by
      dsimp [M]; push_cast; linarith
    exact h1.trans h2
  calc ‖(∑ n ∈ F, c n * Complex.exp (-(lam n : ℂ) * ((t + τ : ℝ) : ℂ) * Complex.I)) -
          (∑ n ∈ F, c n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I))‖
      = ‖∑ n ∈ F, (c n * Complex.exp (-(lam n : ℂ) * ((t + τ : ℝ) : ℂ) * Complex.I) -
          c n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I))‖ := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ F, ‖c n * Complex.exp (-(lam n : ℂ) * ((t + τ : ℝ) : ℂ) * Complex.I) -
          c n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ F, ‖c n‖ * (2 * Real.pi / (M : ℝ)) :=
        Finset.sum_le_sum fun n hn ↦ hterm ⟨n, hn⟩
    _ = (∑ n ∈ F, ‖c n‖) * (2 * Real.pi / (M : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ S_coeff * (2 * Real.pi / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (by dsimp [S_coeff]; linarith) (by positivity)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hM_pos]
        have := (div_le_iff₀ hε).mp hM_ge
        nlinarith

private lemma isUniformlyAlmostPeriodic_of_tendstoUniformly {f_seq : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (h_ap : ∀ x : ℝ, IsUniformlyAlmostPeriodic (f_seq x))
    (hunif : TendstoUniformly f_seq g atTop) :
    IsUniformlyAlmostPeriodic g := by
  refine ⟨hunif.continuous (Filter.Eventually.of_forall fun x ↦ (h_ap x).1).frequently,
    fun ε hε ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by linarith)).exists
  obtain ⟨l, hl, hτ⟩ := (h_ap x₀).2 (ε / 3) (by linarith)
  refine ⟨l, hl, fun a ↦ ?_⟩
  obtain ⟨τ, hτ_mem, hτ_bd⟩ := hτ a
  refine ⟨τ, hτ_mem, fun t ↦ ?_⟩
  have h1 : ‖g (t + τ) - f_seq x₀ (t + τ)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hx₀ (t + τ)
  have h2 : ‖f_seq x₀ (t + τ) - f_seq x₀ t‖ ≤ ε / 3 := hτ_bd t
  have h3 : ‖f_seq x₀ t - g t‖ < ε / 3 := by
    simpa [dist_eq_norm, norm_sub_rev] using hx₀ t
  calc ‖g (t + τ) - g t‖
      = ‖(g (t + τ) - f_seq x₀ (t + τ)) +
          ((f_seq x₀ (t + τ) - f_seq x₀ t) + (f_seq x₀ t - g t))‖ := by
        congr 1; ring
    _ ≤ ‖g (t + τ) - f_seq x₀ (t + τ)‖ +
          ‖(f_seq x₀ (t + τ) - f_seq x₀ t) + (f_seq x₀ t - g t)‖ := norm_add_le _ _
    _ ≤ ‖g (t + τ) - f_seq x₀ (t + τ)‖ +
          (‖f_seq x₀ (t + τ) - f_seq x₀ t‖ + ‖f_seq x₀ t - g t‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ ≤ ε := by linarith

/-- **Corollary 3.9, Part 1 (`main.tex:532`)**: for every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$ and every $\sigma > 0$, the vertical-line restriction
$t \mapsto D.\mathrm{extFun}(\sigma + i t)$ is uniformly almost periodic on $\mathbb{R}$. -/
theorem isUniformlyAlmostPeriodic_extFun_verticalLine {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (D : DInftyExt lam) {σ : ℝ} (hσ : 0 < σ) :
    IsUniformlyAlmostPeriodic (fun t : ℝ ↦ D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hunif := rieszMean_tendstoUniformlyOn hlam D zero_lt_one (half_pos hσ)
  refine isUniformlyAlmostPeriodic_of_tendstoUniformly
    (f_seq := fun x t ↦ rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) ?_ ?_
  · intro x
    by_cases hx : x ≤ 0
    · have h0 : (fun t : ℝ ↦ rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
        ext t; simp [hx]
      rw [h0]
      exact ⟨continuous_const, fun ε hε ↦
        ⟨1, zero_lt_one, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, fun _ ↦ by simpa using hε.le⟩⟩⟩
    · push Not at hx
      let F := (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x)
      let c : ℕ → ℂ := fun n ↦
        D.1 n * (((1 - lam n / x) ^ (1 : ℝ) : ℝ) : ℂ) * Complex.exp (-(lam n : ℂ) * (σ : ℂ))
      have heq : (fun t : ℝ ↦ rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦ ∑ n ∈ F, c n * Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I) := by
        ext t; rw [rieszMean_of_pos _ _ _ hx]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [c, dirichletTerm_def]
        have hexp_n : Complex.exp (-(lam n : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) =
            Complex.exp (-(lam n : ℂ) * (σ : ℂ)) *
              Complex.exp (-(lam n : ℂ) * (t : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp_n]; ring
      rw [heq]; exact isUniformlyAlmostPeriodic_finset_exp_sum c lam
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with x hx t
    exact hx ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ])

private lemma tendsto_mean_cexp_mul_I_sub {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have heval : ∀ T : ℝ, 0 < T →
      (∫ t in (-T)..T, Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)) =
        (Complex.exp ((ω : ℂ) * (T : ℂ) * Complex.I) -
          Complex.exp ((ω : ℂ) * ((-T : ℝ) : ℂ) * Complex.I)) / ((ω : ℂ) * Complex.I) := by
    intro T _
    have h1 : (fun t : ℝ ↦ Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) := by
      ext t; congr 1; ring
    rw [h1, integral_cexp_mul_ofReal_sub (mul_ne_zero (Complex.ofReal_ne_zero.mpr hω)
      Complex.I_ne_zero)]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun T : ℝ ↦ (|ω|)⁻¹ * T⁻¹) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [norm_norm]
    rw [heval T hT, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hnum : ‖Complex.exp ((ω : ℂ) * (T : ℂ) * Complex.I) -
        Complex.exp ((ω : ℂ) * ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp, Complex.norm_exp]
      have hre1 : ((ω : ℂ) * (T : ℂ) * Complex.I).re = 0 := by simp
      have hre2 : ((ω : ℂ) * ((-T : ℝ) : ℂ) * Complex.I).re = 0 := by simp
      rw [hre1, hre2, Real.exp_zero]; norm_num
    calc (2 * T)⁻¹ * (‖_‖ / |ω|) ≤ (2 * T)⁻¹ * (2 / |ω|) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg ω)) (by positivity)
      _ = |ω|⁻¹ * T⁻¹ := by field_simp [hT.ne', abs_ne_zero.mpr hω]
  · simpa using tendsto_inv_atTop_zero.const_mul |ω|⁻¹

/-- **Corollary 3.9, Part 2 (`main.tex:534`)**: for every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$, every $\sigma > 0$, and every $n \in \mathbb{N}$,
$$a_n = \lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T D.\mathrm{extFun}(\sigma + it)
  e^{(\sigma + it)\lambda_n}\,dt.$$ -/
theorem tendsto_mean_extFun_mul_exp {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) atTop (𝓝 (D.1 n)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif := rieszMean_tendstoUniformlyOn hlam D zero_lt_one (half_pos hσ)
  let C_exp : ℝ := Real.exp (σ * lam n)
  have hC_pos : 0 < C_exp := Real.exp_pos _
  let δ : ℝ := min (ε / (3 * C_exp)) ((‖D.1 n‖ + 1)⁻¹ * (ε / 3))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif δ hδ_pos)
  let x : ℝ := max (max X₀ (lam n + 1)) (lam n / δ + 1)
  have hx_ge_X0 : X₀ ≤ x := (le_max_left _ _).trans (le_max_left _ _)
  have hlam_lt_x : lam n < x := by
    have : lam n + 1 ≤ x := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hx_pos : 0 < x := lt_of_le_of_lt (hlam.nonneg n) hlam_lt_x
  have h_coeff_close : ‖D.1 n * (((1 - lam n / x) : ℝ) : ℂ) - D.1 n‖ < ε / 3 := by
    have heq : D.1 n * (((1 - lam n / x) : ℝ) : ℂ) - D.1 n =
        D.1 n * ((-(lam n / x) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg (hlam.nonneg n) hx_pos.le)]
    have hdiv : lam n / x < δ := by
      rw [div_lt_iff₀ hx_pos]
      have h1 : lam n / δ + 1 ≤ x := le_max_right _ _
      have h2 : lam n < δ * (lam n / δ + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hδ_pos.ne']; linarith
      nlinarith
    calc ‖D.1 n‖ * (lam n / x) ≤ (‖D.1 n‖ + 1) * (lam n / x) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (hlam.nonneg n) hx_pos.le)
      _ < (‖D.1 n‖ + 1) * δ := mul_lt_mul_of_pos_left hdiv (by positivity)
      _ ≤ (‖D.1 n‖ + 1) * ((‖D.1 n‖ + 1)⁻¹ * (ε / 3)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 3 := by field_simp [show ‖D.1 n‖ + 1 ≠ 0 by positivity]
  let F := (Finset.range (rieszIndexBound lam x)).filter (fun m ↦ lam m < x)
  have hn_mem : n ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (rieszIndexBound_spec hlam x hlam_lt_x), hlam_lt_x⟩
  have hpoly_lim : Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)))
      atTop (𝓝 (D.1 n * (((1 - lam n / x) : ℝ) : ℂ))) := by
    have h_rewrite : ∀ T : ℝ, ((2 * T : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)) =
        ∑ m ∈ F, (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
          Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) *
          (((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
            Complex.exp (((lam n - lam m : ℝ) : ℂ) * (t : ℂ) * Complex.I)) := by
      intro T
      have h_in : ∀ t : ℝ,
          rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)) =
          ∑ m ∈ F, (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
            Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) *
            Complex.exp (((lam n - lam m : ℝ) : ℂ) * (t : ℂ) * Complex.I) := fun t ↦ by
        rw [rieszMean_of_pos _ _ _ hx_pos, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [dirichletTerm_def]
        rw [Real.rpow_one]
        have hexp_eq : Complex.exp (-(lam m : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)) =
            Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ) *
            Complex.exp (((lam n - lam m : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc (((1 - lam m / x) : ℝ) : ℂ) *
                (D.1 m * Complex.exp (-(lam m : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) *
                Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))
            = D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
                (Complex.exp (-(lam m : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) *
                  Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) := by ring
          _ = D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
                Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ) *
                Complex.exp (((lam n - lam m : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
              rw [hexp_eq]; ring
      simp_rw [h_in]
      rw [intervalIntegral_finset_sum F (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; ring
    simp_rw [h_rewrite]
    have htarget : D.1 n * (((1 - lam n / x) : ℝ) : ℂ) =
        ∑ m ∈ F, if m = n then (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
          Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) * 1 else 0 := by
      rw [Finset.sum_ite_eq' F n]
      simp [hn_mem]
    rw [htarget]
    have h_term_lim : ∀ m ∈ F,
        Tendsto (fun T : ℝ ↦ (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
          Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) *
          (((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
            Complex.exp (((lam n - lam m : ℝ) : ℂ) * (t : ℂ) * Complex.I)))
        atTop (𝓝 (if m = n then (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
          Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) * 1 else 0)) := by
      intro m _
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte, sub_self, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
        have h1 : ∀ᶠ T : ℝ in atTop,
            ((2 * T : ℝ) : ℂ)⁻¹ * ∫ _ in (-T)..T, (1 : ℂ) = 1 := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          rw [intervalIntegral.integral_const, Complex.real_smul, mul_one,
            show T - -T = 2 * T by ring, Complex.ofReal_mul, Complex.ofReal_ofNat]
          exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne'))
        simpa only [mul_one] using
          (tendsto_const_nhds (x := D.1 m * (((1 - lam m / x) : ℝ) : ℂ))).mul
            (tendsto_nhds_of_eventually_eq h1)
      · simp only [hmn, ↓reduceIte]
        have hne : lam n - lam m ≠ 0 := sub_ne_zero.mpr (hlam.strictMono.injective.ne (Ne.symm hmn))
        simpa only [mul_zero] using (tendsto_mean_cexp_mul_I_sub hne).const_mul
          (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
            Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ))
    have h_ind : ∀ S : Finset ℕ,
        (∀ m ∈ S, Tendsto (fun T : ℝ ↦ (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
          Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) *
          (((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
            Complex.exp (((lam n - lam m : ℝ) : ℂ) * (t : ℂ) * Complex.I)))
          atTop (𝓝 (if m = n then (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
            Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) * 1 else 0))) →
        Tendsto (fun T : ℝ ↦ ∑ m ∈ S, (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
          Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) *
          (((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
            Complex.exp (((lam n - lam m : ℝ) : ℂ) * (t : ℂ) * Complex.I)))
          atTop (𝓝 (∑ m ∈ S, if m = n then (D.1 m * (((1 - lam m / x) : ℝ) : ℂ) *
            Complex.exp (((lam n - lam m) * σ : ℝ) : ℂ)) * 1 else 0)) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert m s hm ih =>
        intro hS
        simp_rw [Finset.sum_insert hm]
        exact (hS m (Finset.mem_insert_self m s)).add
          (ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))
    exact h_ind F h_term_lim
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hpoly_lim (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
  have h_diff_mean : ‖((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, (D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
        rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))‖ ≤ ε / 3 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbnd : ‖∫ t in (-T)..T, (D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
        rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))‖ ≤
        (δ * C_exp) * (2 * T) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := δ * C_exp) fun t _ ↦ ?_).trans_eq ?_
      · rw [norm_mul, Complex.norm_exp]
        have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)).re = σ * lam n := by simp
        rw [hre]
        have hd_t : ‖D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
            rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ δ := by
          have := hX₀ x hx_ge_X0 ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ])
          rw [dist_eq_norm] at this; exact this.le
        exact mul_le_mul_of_nonneg_right hd_t (Real.exp_pos _).le
      · rw [show T - -T = 2 * T by ring, abs_of_pos (by positivity)]
    calc (2 * T)⁻¹ * ‖_‖ ≤ (2 * T)⁻¹ * ((δ * C_exp) * (2 * T)) :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = δ * C_exp := by field_simp [hT_pos.ne']
      _ ≤ (ε / (3 * C_exp)) * C_exp := mul_le_mul_of_nonneg_right (min_le_left _ _) hC_pos.le
      _ = ε / 3 := by field_simp [hC_pos.ne']
  have h1 : Continuous (fun t : ℝ ↦ D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) *
      Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) :=
    (D.isBoundedHolomorphicOn_extFun.1.continuousOn.comp_continuous (by fun_prop)
      fun _ ↦ by simp [hσ]).mul (by fun_prop)
  have h2 : Continuous (fun t : ℝ ↦ rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
      Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) :=
    ((differentiable_rieszMean lam D.1 1 x).continuous.comp (by fun_prop)).mul (by fun_prop)
  have h_split : ((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)) =
      (((2 * T : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, (D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
          rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) +
      (((2 * T : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) := by
    have hsub_fn : (fun t : ℝ ↦ (D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
        rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) =
        fun t : ℝ ↦ D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)) -
        rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)) := by ext t; ring
    rw [hsub_fn, intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
      (h2.intervalIntegrable _ _)]
    ring
  rw [dist_eq_norm, h_split]
  have hpoly_d : dist (((2 * T : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)))
      (D.1 n * (((1 - lam n / x) : ℝ) : ℂ)) < ε / 3 :=
    hT₀ T ((le_max_left _ _).trans hT)
  rw [dist_eq_norm] at hpoly_d
  have hsub2 : (((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
      rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) - D.1 n =
      ((((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
        rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) -
        D.1 n * (((1 - lam n / x) : ℝ) : ℂ)) +
      (D.1 n * (((1 - lam n / x) : ℝ) : ℂ) - D.1 n) := by ring
  calc ‖(((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          (D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
            rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) +
        (((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) - D.1 n‖
      = ‖(((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          (D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
            rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) +
        ((((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) - D.1 n)‖ := by
        rw [add_sub_assoc]
    _ ≤ ‖((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          (D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) -
            rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))‖ +
        ‖(((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) - D.1 n‖ :=
        norm_add_le _ _
    _ ≤ ε / 3 + (‖(((2 * T : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          rieszMean lam D.1 1 x ((σ : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))) -
          D.1 n * (((1 - lam n / x) : ℝ) : ℂ)‖ +
        ‖D.1 n * (((1 - lam n / x) : ℝ) : ℂ) - D.1 n‖) := by
        refine add_le_add h_diff_mean ?_
        rw [hsub2]
        exact norm_add_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) :=
        add_lt_add_right (add_lt_add hpoly_d h_coeff_close) (ε / 3)
    _ = ε := by ring

/-- **Corollary 3.9, Part 3 (`main.tex:536`)**: for every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$ and every $n \in \mathbb{N}$,
$$|a_n| \le \|D\|_\infty.$$ -/
theorem norm_coeff_le_norm {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam) (n : ℕ) :
    ‖D.1 n‖ ≤ D.norm := by
  have hσ_le : ∀ σ : ℝ, 0 < σ → ‖D.1 n‖ ≤ D.norm * Real.exp (σ * lam n) := by
    intro σ hσ
    have hlim := (tendsto_mean_extFun_mul_exp hlam D hσ n).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbnd : ‖∫ t in (-T)..T, D.extFun ((σ : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ))‖ ≤
        (D.norm * Real.exp (σ * lam n)) * (2 * T) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := D.norm * Real.exp (σ * lam n)) fun t _ ↦ ?_).trans_eq ?_
      · rw [norm_mul, Complex.norm_exp]
        have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) * (lam n : ℂ)).re = σ * lam n := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (D.norm_extFun_apply_le (by simp [hσ]))
          (Real.exp_pos _).le
      · rw [show T - -T = 2 * T by ring, abs_of_pos (by positivity)]
    calc (2 * T)⁻¹ * ‖_‖ ≤ (2 * T)⁻¹ * ((D.norm * Real.exp (σ * lam n)) * (2 * T)) :=
          mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = D.norm * Real.exp (σ * lam n) := by field_simp [hT.ne']
  have hlim0 : Tendsto (fun σ : ℝ ↦ D.norm * Real.exp (σ * lam n)) (𝓝[>] 0) (𝓝 D.norm) := by
    have hc : Continuous fun σ : ℝ ↦ D.norm * Real.exp (σ * lam n) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim0
    (eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall fun σ hσ ↦ hσ_le σ (Set.mem_Ioi.mp hσ)))

/-! ### Normed space structure on $\mathcal{D}_\infty^{ext}(\lambda)$ and
$\mathcal{D}_\infty(\lambda)$ -/

/-- Construct an element of $\mathcal{D}_\infty^{ext}(\lambda)$ from a coefficient sequence
and a bounded holomorphic extension on $[\mathrm{Re} > 0]$. -/
noncomputable def DInftyExt.ofBoundedHolomorphicExtOn {lam : ℕ → ℝ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : HasBoundedHolomorphicExtOn lam a 0 f) : DInftyExt lam :=
  ⟨a, ⟨⟨((hf.2.choose + 1 : ℝ) : ℂ), f _, hf.2.choose_spec.2 _ (by simp)⟩, f, hf⟩⟩

lemma DInftyExt.ofBoundedHolomorphicExtOn_def {lam : ℕ → ℝ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : HasBoundedHolomorphicExtOn lam a 0 f) :
    DInftyExt.ofBoundedHolomorphicExtOn hf =
      ⟨a, ⟨⟨((hf.2.choose + 1 : ℝ) : ℂ), f _, hf.2.choose_spec.2 _ (by simp)⟩, f, hf⟩⟩ := rfl

lemma DInftyExt.extFun_ofBoundedHolomorphicExtOn {lam : ℕ → ℝ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : HasBoundedHolomorphicExtOn lam a 0 f) :
    EqOn (DInftyExt.ofBoundedHolomorphicExtOn hf).extFun f rightHalfPlane :=
  ((DInftyExt.ofBoundedHolomorphicExtOn hf).eqOn_extFun hf).symm

lemma inDInftyExt_zero (lam : ℕ → ℝ) : InDInftyExt lam 0 := by
  refine ⟨⟨0, 0, tendsto_atTop_of_eventually_const (i₀ := 0) fun _ _ ↦ by simp [partialSum_def]⟩,
    fun _ ↦ 0, ⟨differentiableOn_const 0, 0, le_rfl, fun _ _ ↦ by simp⟩,
    0, le_rfl, fun _ _ ↦
      tendsto_atTop_of_eventually_const (i₀ := 0) fun _ _ ↦ by simp [partialSum_def]⟩

lemma inDInftyExt_add {lam : ℕ → ℝ} {a b : ℕ → ℂ}
    (ha : InDInftyExt lam a) (hb : InDInftyExt lam b) : InDInftyExt lam (a + b) := by
  obtain ⟨_, f₁, ⟨hd₁, M₁, hM₁0, hM₁⟩, σ₁, hσ₁0, hsum₁⟩ := ha
  obtain ⟨_, f₂, ⟨hd₂, M₂, hM₂0, hM₂⟩, σ₂, hσ₂0, hsum₂⟩ := hb
  have hps_add : ∀ N s,
      partialSum lam (a + b) N s = partialSum lam a N s + partialSum lam b N s := by
    intro N s; simp [partialSum_def, add_mul, Finset.sum_add_distrib]
  let s₀ : ℂ := ((max σ₁ σ₂ + 1 : ℝ) : ℂ)
  have hs₀₁ : s₀ ∈ shiftedRightHalfPlane σ₁ := by
    change σ₁ < s₀.re; simp only [s₀, ofReal_re]; linarith [le_max_left σ₁ σ₂]
  have hs₀₂ : s₀ ∈ shiftedRightHalfPlane σ₂ := by
    change σ₂ < s₀.re; simp only [s₀, ofReal_re]; linarith [le_max_right σ₁ σ₂]
  refine ⟨⟨s₀, f₁ s₀ + f₂ s₀, ?_⟩,
    f₁ + f₂, ⟨hd₁.add hd₂, M₁ + M₂, by positivity, fun s hs ↦
      (norm_add_le _ _).trans (add_le_add (hM₁ s hs) (hM₂ s hs))⟩,
    max σ₁ σ₂, le_trans hσ₁0 (le_max_left _ _), fun s hs ↦ ?_⟩
  · simp_rw [hps_add]; exact (hsum₁ s₀ hs₀₁).add (hsum₂ s₀ hs₀₂)
  · simp_rw [hps_add]
    exact (hsum₁ s (lt_of_le_of_lt (le_max_left σ₁ σ₂) hs)).add
      (hsum₂ s (lt_of_le_of_lt (le_max_right σ₁ σ₂) hs))

lemma inDInftyExt_smul {lam : ℕ → ℝ} (c : ℂ) {a : ℕ → ℂ}
    (ha : InDInftyExt lam a) : InDInftyExt lam (c • a) := by
  obtain ⟨⟨s₀, L₀, hs₀⟩, f, ⟨hd, M, hM0, hM⟩, σ₀, hσ₀0, hsum⟩ := ha
  have hps_smul : ∀ N s, partialSum lam (c • a) N s = c * partialSum lam a N s := by
    intro N s; simp [partialSum_def, mul_assoc, Finset.mul_sum]
  refine ⟨⟨s₀, c * L₀, ?_⟩, fun s ↦ c * f s,
    ⟨hd.const_mul c, ‖c‖ * M, by positivity, fun s hs ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg c)⟩,
    σ₀, hσ₀0, fun s hs ↦ ?_⟩
  · simp_rw [hps_smul]; exact tendsto_const_nhds.mul hs₀
  · simp_rw [hps_smul]; exact tendsto_const_nhds.mul (hsum s hs)

/-- The $\mathbb{C}$-submodule of sequences in $\mathcal{D}_\infty^{ext}(\lambda)$. -/
def dInftyExtSubmodule (lam : ℕ → ℝ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | InDInftyExt lam a}
  zero_mem' := inDInftyExt_zero lam
  add_mem' ha hb := inDInftyExt_add ha hb
  smul_mem' c _ ha := inDInftyExt_smul c ha

noncomputable instance instAddCommGroupDInftyExt (lam : ℕ → ℝ) : AddCommGroup (DInftyExt lam) :=
  inferInstanceAs (AddCommGroup ↥(dInftyExtSubmodule lam))

noncomputable instance instModuleDInftyExt (lam : ℕ → ℝ) : Module ℂ (DInftyExt lam) :=
  inferInstanceAs (Module ℂ ↥(dInftyExtSubmodule lam))

noncomputable instance instNormDInftyExt (lam : ℕ → ℝ) : Norm (DInftyExt lam) where
  norm := DInftyExt.norm

@[simp] lemma DInftyExt.norm_eq {lam : ℕ → ℝ} (D : DInftyExt lam) : ‖D‖ = D.norm := rfl

@[simp] lemma DInftyExt.coe_zero (lam : ℕ → ℝ) : (0 : DInftyExt lam).1 = 0 := rfl

@[simp] lemma DInftyExt.coe_add {lam : ℕ → ℝ} (D₁ D₂ : DInftyExt lam) :
    (D₁ + D₂).1 = D₁.1 + D₂.1 := rfl

@[simp] lemma DInftyExt.coe_smul {lam : ℕ → ℝ} (c : ℂ) (D : DInftyExt lam) :
    (c • D).1 = c • D.1 := rfl

@[simp] lemma DInftyExt.coe_neg {lam : ℕ → ℝ} (D : DInftyExt lam) :
    (-D).1 = -D.1 := rfl

@[simp] lemma DInftyExt.coe_sub {lam : ℕ → ℝ} (D₁ D₂ : DInftyExt lam) :
    (D₁ - D₂).1 = D₁.1 - D₂.1 := rfl

theorem DInftyExt.extFun_zero (lam : ℕ → ℝ) :
    EqOn (0 : DInftyExt lam).extFun 0 rightHalfPlane := by
  have h : HasBoundedHolomorphicExtOn lam (0 : ℕ → ℂ) 0 0 :=
    ⟨⟨differentiableOn_const 0, 0, le_rfl, fun _ _ ↦ by simp⟩,
      0, le_rfl, fun _ _ ↦
        tendsto_atTop_of_eventually_const (i₀ := 0) fun _ _ ↦ by simp [partialSum_def]⟩
  exact ((0 : DInftyExt lam).eqOn_extFun h).symm

theorem DInftyExt.extFun_add {lam : ℕ → ℝ} (D₁ D₂ : DInftyExt lam) :
    EqOn (D₁ + D₂).extFun (D₁.extFun + D₂.extFun) rightHalfPlane := by
  obtain ⟨⟨hd₁, M₁, hM₁0, hM₁⟩, σ₁, hσ₁0, hsum₁⟩ := D₁.hasBoundedHolomorphicExtOn_extFun
  obtain ⟨⟨hd₂, M₂, hM₂0, hM₂⟩, σ₂, hσ₂0, hsum₂⟩ := D₂.hasBoundedHolomorphicExtOn_extFun
  have hps_add : ∀ N s, partialSum lam (D₁ + D₂).1 N s =
      partialSum lam D₁.1 N s + partialSum lam D₂.1 N s := by
    intro N s; simp [partialSum_def, add_mul, Finset.sum_add_distrib]
  have h : HasBoundedHolomorphicExtOn lam (D₁ + D₂).1 0 (D₁.extFun + D₂.extFun) :=
    ⟨⟨hd₁.add hd₂, M₁ + M₂, by positivity, fun s hs ↦
      (norm_add_le _ _).trans (add_le_add (hM₁ s hs) (hM₂ s hs))⟩,
      max σ₁ σ₂, le_trans hσ₁0 (le_max_left _ _), fun s hs ↦ by
        simp_rw [hps_add]
        exact (hsum₁ s (lt_of_le_of_lt (le_max_left σ₁ σ₂) hs)).add
          (hsum₂ s (lt_of_le_of_lt (le_max_right σ₁ σ₂) hs))⟩
  exact ((D₁ + D₂).eqOn_extFun h).symm

theorem DInftyExt.extFun_smul {lam : ℕ → ℝ} (c : ℂ) (D : DInftyExt lam) :
    EqOn (c • D).extFun (fun s ↦ c * D.extFun s) rightHalfPlane := by
  obtain ⟨⟨hd, M, hM0, hM⟩, σ₀, hσ₀0, hsum⟩ := D.hasBoundedHolomorphicExtOn_extFun
  have hps_smul : ∀ N s, partialSum lam (c • D).1 N s = c * partialSum lam D.1 N s := by
    intro N s; simp [partialSum_def, mul_assoc, Finset.mul_sum]
  have h : HasBoundedHolomorphicExtOn lam (c • D).1 0 (fun s ↦ c * D.extFun s) :=
    ⟨⟨hd.const_mul c, ‖c‖ * M, by positivity, fun s hs ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM s hs) (_root_.norm_nonneg c)⟩,
      σ₀, hσ₀0, fun s hs ↦ by simp_rw [hps_smul]; exact tendsto_const_nhds.mul (hsum s hs)⟩
  exact ((c • D).eqOn_extFun h).symm

@[simp] lemma DInftyExt.norm_zero (lam : ℕ → ℝ) : (0 : DInftyExt lam).norm = 0 := by
  refine le_antisymm ?_ (0 : DInftyExt lam).norm_nonneg
  exact (0 : DInftyExt lam).norm_le_of_forall_norm_le le_rfl fun s hs ↦ by
    rw [DInftyExt.extFun_zero lam hs]; simp

lemma DInftyExt.norm_add_le {lam : ℕ → ℝ} (D₁ D₂ : DInftyExt lam) :
    (D₁ + D₂).norm ≤ D₁.norm + D₂.norm :=
  (D₁ + D₂).norm_le_of_forall_norm_le (add_nonneg D₁.norm_nonneg D₂.norm_nonneg) fun s hs ↦ by
    rw [DInftyExt.extFun_add D₁ D₂ hs, Pi.add_apply]
    exact (_root_.norm_add_le _ _).trans (add_le_add (D₁.norm_extFun_apply_le hs)
      (D₂.norm_extFun_apply_le hs))

lemma DInftyExt.norm_smul {lam : ℕ → ℝ} (c : ℂ) (D : DInftyExt lam) :
    (c • D).norm = ‖c‖ * D.norm := by
  have h_le : (c • D).norm ≤ ‖c‖ * D.norm :=
    (c • D).norm_le_of_forall_norm_le
      (mul_nonneg (_root_.norm_nonneg c) D.norm_nonneg) fun s hs ↦ by
        rw [DInftyExt.extFun_smul c D hs, _root_.norm_mul]
        exact mul_le_mul_of_nonneg_left (D.norm_extFun_apply_le hs) (_root_.norm_nonneg c)
  by_cases hc : c = 0
  · subst hc; simp
  · refine le_antisymm h_le ?_
    have hinv : (c⁻¹ • (c • D)) = D := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    have h1 : D.norm ≤ ‖c⁻¹‖ * (c • D).norm := by
      conv_lhs => rw [← hinv]
      exact (c⁻¹ • (c • D)).norm_le_of_forall_norm_le
        (mul_nonneg (_root_.norm_nonneg c⁻¹) (c • D).norm_nonneg) fun s hs ↦ by
          rw [DInftyExt.extFun_smul c⁻¹ (c • D) hs, _root_.norm_mul]
          exact mul_le_mul_of_nonneg_left ((c • D).norm_extFun_apply_le hs)
            (_root_.norm_nonneg c⁻¹)
    rw [_root_.norm_inv] at h1
    calc ‖c‖ * D.norm ≤ ‖c‖ * (‖c‖⁻¹ * (c • D).norm) :=
          mul_le_mul_of_nonneg_left h1 (_root_.norm_nonneg c)
      _ = (c • D).norm := by field_simp [norm_ne_zero_iff.mpr hc]

lemma DInftyExt.norm_neg {lam : ℕ → ℝ} (D : DInftyExt lam) : (-D).norm = D.norm := by
  have h : (-D : DInftyExt lam) = (-1 : ℂ) • D := neg_one_smul ℂ D |>.symm
  rw [h, DInftyExt.norm_smul]; simp

theorem DInftyExt.eq_zero_of_norm_eq_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {D : DInftyExt lam} (hD : D.norm = 0) : D = 0 := by
  apply Subtype.ext; ext n
  have h1 := norm_coeff_le_norm hlam D n
  rw [hD] at h1
  rw [DInftyExt.coe_zero]
  exact norm_le_zero_iff.mp h1

/-- Normed $\mathbb{C}$-space core on $(\mathcal{D}_\infty^{ext}(\lambda), \|\cdot\|_\infty)$. -/
lemma dInftyExtNormedSpaceCore {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    NormedSpace.Core ℂ (DInftyExt lam) where
  norm_eq_zero_iff _D :=
    ⟨DInftyExt.eq_zero_of_norm_eq_zero hlam, fun h ↦ h ▸ DInftyExt.norm_zero lam⟩
  norm_smul := DInftyExt.norm_smul
  norm_triangle := DInftyExt.norm_add_le
  norm_nonneg D := D.norm_nonneg

/-- **Corollary 3.9, Part 3 (`main.tex:536`)**: for any frequency $\lambda$,
$(\mathcal{D}_\infty^{ext}(\lambda), \|\cdot\|_\infty)$ is a normed $\mathbb{C}$-vector space. -/
@[instance_reducible]
noncomputable def normedAddCommGroupDInftyExt {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    NormedAddCommGroup (DInftyExt lam) :=
  NormedAddCommGroup.ofCore (dInftyExtNormedSpaceCore hlam)

/-- Normed $\mathbb{C}$-space structure on $\mathcal{D}_\infty^{ext}(\lambda)$. -/
@[instance_reducible]
noncomputable def normedSpaceDInftyExt {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    let := normedAddCommGroupDInftyExt hlam
    NormedSpace ℂ (DInftyExt lam) :=
  let := normedAddCommGroupDInftyExt hlam
  NormedSpace.ofCore (dInftyExtNormedSpaceCore hlam)

lemma differentiableOn_seriesSum_of_convergesOnRightHalfPlane {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {a : ℕ → ℂ} (ha : ConvergesOnRightHalfPlane lam a 0) :
    DifferentiableOn ℂ (seriesSum lam a) rightHalfPlane := by
  intro z₀ hz₀
  rw [mem_rightHalfPlane] at hz₀
  let σ₁ : ℝ := z₀.re / 2
  have hσ₁ : 0 < σ₁ := half_pos hz₀
  have hconv₁ : ConvergesAt lam a (σ₁ : ℂ) := ha (σ₁ : ℂ) (by simp [hσ₁])
  obtain ⟨C, hC0, hC⟩ := norm_rieszSum_le_of_convergesAt hlam a hσ₁.le hconv₁
  have heq : EqOn (seriesSum lam a)
      (fun s : ℂ ↦ s * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * rieszSum lam a 0 t)
      (shiftedRightHalfPlane σ₁) := by
    intro s hs
    have hz1 : σ₁ < s.re := hs
    have hz_ne : s ≠ 0 := fun h ↦ by simp [h] at hz1; linarith
    have hconv_s : ConvergesAt lam a s := ha s (lt_of_lt_of_le hσ₁ (le_of_lt hs))
    have hint_z := integrableOn_cexp_neg_mul_rieszSum_Ioi hlam a hσ₁.le hconv₁ le_rfl hz1
    have ht_lim : Tendsto (fun N : ℕ ↦
        s * ∫ t in (0 : ℝ)..lam (N + 1), Complex.exp (-s * (t : ℂ)) * rieszSum lam a 0 t)
        atTop (𝓝 (s * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * rieszSum lam a 0 t)) :=
      ((intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_z
        (hlam.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).const_mul s).congr fun _ ↦ rfl
    have h_eval_N : ∀ N : ℕ,
        s * ∫ t in (0 : ℝ)..lam (N + 1), Complex.exp (-s * (t : ℂ)) * rieszSum lam a 0 t =
          partialSum lam a N s -
            rieszSum lam a 0 (lam (N + 1)) * Complex.exp (-s * (lam (N + 1) : ℂ)) := by
      intro N
      have hlam_pos : 0 < lam (N + 1) := hlam.succ_pos N
      have h_inner : ∀ t ∈ uIcc (0 : ℝ) (lam (N + 1)),
          Complex.exp (-s * (t : ℂ)) * rieszSum lam a 0 t =
            ∑ n ∈ Finset.range (N + 1),
              a n * (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))) t := by
        intro t ht; rw [uIcc_of_le hlam_pos.le] at ht
        rw [rieszSum_zero_eq_sum_of_le hlam a t (fun n hn ↦
          ht.2.trans (hlam.strictMono.monotone (Nat.succ_le_of_lt hn))), Finset.mul_sum,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hnt : lam n < t <;> simp [hnt, mul_comm]
      have hsum_int :
          (∫ t in (0 : ℝ)..lam (N + 1), ∑ n ∈ Finset.range (N + 1),
            a n * (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))) t) =
          ∑ n ∈ Finset.range (N + 1), ∫ t in (0 : ℝ)..lam (N + 1),
            a n * (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))) t := by
        refine intervalIntegral_finset_sum (Finset.range (N + 1)) fun n _ ↦
          IntervalIntegrable.const_mul ?_ _
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlam_pos.le]
        exact (Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Ioi
      rw [intervalIntegral.integral_congr h_inner, hsum_int]
      simp only [intervalIntegral.integral_const_mul]
      have h_term : ∀ n ∈ Finset.range (N + 1),
          s * (a n * ∫ t in (0 : ℝ)..lam (N + 1),
            (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))) t) =
          dirichletTerm lam a n s - a n * Complex.exp (-s * (lam (N + 1) : ℂ)) := by
        intro n hn
        have hlt : lam n < lam (N + 1) := hlam.strictMono (Finset.mem_range.mp hn)
        rw [integral_indicator_Ioi_of_le (hlam.nonneg n) hlt,
          integral_cexp_mul_ofReal_sub (neg_ne_zero.mpr hz_ne), dirichletTerm_def]
        have hmul1 : -(lam n : ℂ) * s = -s * (lam n : ℂ) := by ring
        rw [hmul1]; field_simp [hz_ne]; ring
      have hA0_lam : rieszSum lam a 0 (lam (N + 1)) = ∑ n ∈ Finset.range (N + 1), a n := by
        rw [rieszSum_zero_eq_sum_of_le hlam a (lam (N + 1)) (fun n hn ↦
          hlam.strictMono.monotone hn), Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp [hlam.strictMono (Finset.mem_range.mp hn)]
      rw [Finset.mul_sum, Finset.sum_congr rfl h_term, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← hA0_lam]; rfl
    have htail_lim : Tendsto (fun N : ℕ ↦
        rieszSum lam a 0 (lam (N + 1)) * Complex.exp (-s * (lam (N + 1) : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ ↦ 2 * C * Real.exp (-(s.re - σ₁) * lam (N + 1)))
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      · rw [norm_mul, Complex.norm_exp]; simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im,
          mul_zero, sub_zero]
        have hA0 : ‖rieszSum lam a 0 (lam (N + 1))‖ ≤ 2 * C * Real.exp (σ₁ * lam (N + 1)) := by
          simpa using hC 0 le_rfl (lam (N + 1)) (hlam.succ_pos N)
        calc ‖rieszSum lam a 0 (lam (N + 1))‖ * Real.exp (-s.re * lam (N + 1))
            ≤ (2 * C * Real.exp (σ₁ * lam (N + 1))) * Real.exp (-s.re * lam (N + 1)) :=
              mul_le_mul_of_nonneg_right hA0 (Real.exp_pos _).le
          _ = 2 * C * (Real.exp (σ₁ * lam (N + 1)) * Real.exp (-s.re * lam (N + 1))) := by ring
          _ = 2 * C * Real.exp (-(s.re - σ₁) * lam (N + 1)) := by rw [← Real.exp_add]; congr 3; ring
      · have hT : Tendsto (fun N : ℕ ↦ lam (N + 1)) atTop atTop :=
          hlam.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
        have hlin : Tendsto (fun N : ℕ ↦ lam (N + 1) * (-(s.re - σ₁))) atTop atBot :=
          hT.atTop_mul_const_of_neg (by linarith : -(s.re - σ₁) < 0)
        simpa using (Real.tendsto_exp_atBot.comp (hlin.congr fun N ↦ by ring)).const_mul (2 * C)
    have hps_lim := hconv_s.tendsto_partialSum.sub htail_lim
    rw [sub_zero] at hps_lim
    exact tendsto_nhds_unique hps_lim (ht_lim.congr h_eval_N)
  have hdiff_lap : DifferentiableOn ℂ
      (fun s : ℂ ↦ s * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * rieszSum lam a 0 t)
      (shiftedRightHalfPlane σ₁) := by
    refine differentiableOn_id.mul fun w hw ↦ ?_
    let r : ℝ := (w.re - σ₁) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hw)
    have hball : ∀ s ∈ Metric.ball w r, σ₁ + r < s.re := by
      intro s hs; rw [Metric.mem_ball, Complex.dist_eq] at hs
      have hre : w.re - s.re ≤ ‖s - w‖ := by
        rw [norm_sub_rev]; simpa [sub_re] using Complex.re_le_norm (w - s)
      dsimp [r] at hs ⊢; linarith
    have hmeas : ∀ s : ℂ, AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * rieszSum lam a 0 t)
        (volume.restrict (Ioi (0 : ℝ))) := fun s ↦
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))).aestronglyMeasurable).mul
        (aestronglyMeasurable_rieszSum hlam a 0).restrict
    have hdom_int : IntegrableOn
        (fun t : ℝ ↦ t * (2 * C * Real.exp (-r * t))) (Ioi (0 : ℝ)) volume := by
      have heq_p : (fun t : ℝ ↦ t * (2 * C * Real.exp (-r * t))) =
          fun t : ℝ ↦ (2 * C) * (Real.exp (-r * t) * t ^ ((2 : ℝ) - 1)) := by
        ext t; norm_num; ring
      rw [heq_p]
      exact (integrableOn_exp_neg_mul_rpow_Ioi hr (by norm_num : (0 : ℝ) < 2)).const_mul _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hr)
      (F' := fun z t ↦ (-(t : ℂ) * Complex.exp (-z * (t : ℂ))) * rieszSum lam a 0 t)
      (bound := fun t : ℝ ↦ t * (2 * C * Real.exp (-r * t)))
      (Filter.Eventually.of_forall hmeas)
      (integrableOn_cexp_neg_mul_rieszSum_Ioi hlam a hσ₁.le hconv₁ le_rfl hw)
      (((by fun_prop : Continuous fun t : ℝ ↦
          -(t : ℂ) * Complex.exp (-w * (t : ℂ))).aestronglyMeasurable).mul
        (aestronglyMeasurable_rieszSum hlam a 0).restrict)
      ?_ hdom_int ?_).2.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have hsr := hball s hs
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.out.le,
        Complex.norm_exp]
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [hre]
      have h1 := hC 0 le_rfl t ht.out
      rw [Real.rpow_zero, mul_one] at h1
      calc t * Real.exp (-s.re * t) * ‖rieszSum lam a 0 t‖
          ≤ t * Real.exp (-s.re * t) * (2 * C * Real.exp (σ₁ * t)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg ht.out.le (Real.exp_pos _).le)
        _ = t * (2 * C * (Real.exp (-s.re * t) * Real.exp (σ₁ * t))) := by ring
        _ ≤ t * (2 * C * Real.exp (-r * t)) := by
            rw [← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [ht.out])) (mul_nonneg zero_le_two hC0)) ht.out.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ s _
      have hd : HasDerivAt (fun u : ℂ ↦ -u * (t : ℂ)) (-(t : ℂ)) s := by
        simpa using ((hasDerivAt_id s).neg.mul_const (t : ℂ))
      simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
        ((Complex.hasDerivAt_exp (-s * (t : ℂ))).comp s hd).mul_const (rieszSum lam a 0 t)
  have hmem : z₀ ∈ shiftedRightHalfPlane σ₁ := by
    change σ₁ < z₀.re; dsimp [σ₁]; linarith
  have hnhds : shiftedRightHalfPlane σ₁ ∈ 𝓝 z₀ :=
    (isOpen_shiftedRightHalfPlane σ₁).mem_nhds hmem
  exact ((hdiff_lap.congr heq).differentiableAt hnhds).differentiableWithinAt

lemma differentiableOn_seriesSum_of_bounded {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {a : ℕ → ℂ} (ha : BoundedOnRightHalfPlane lam a 0) :
    DifferentiableOn ℂ (seriesSum lam a) rightHalfPlane :=
  differentiableOn_seriesSum_of_convergesOnRightHalfPlane hlam ha.1

/-- Canonical isometric embedding $\mathcal{D}_\infty(\lambda) \hookrightarrow
\mathcal{D}_\infty^{ext}(\lambda)$ (`main.tex:730`). -/
def DInfty.toDInftyExt {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInfty lam) : DInftyExt lam :=
  ⟨D.1, ⟨⟨1, seriesSum lam D.1 1, (D.2.1 1 (by simp)).tendsto_partialSum⟩,
    seriesSum lam D.1, ⟨⟨differentiableOn_seriesSum_of_bounded hlam D.2, D.2.2⟩,
      0, le_rfl, fun s hs ↦ (D.2.1 s hs).tendsto_partialSum⟩⟩⟩

lemma DInfty.toDInftyExt_def {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInfty lam) :
    D.toDInftyExt hlam =
      ⟨D.1, ⟨⟨1, seriesSum lam D.1 1, (D.2.1 1 (by simp)).tendsto_partialSum⟩,
        seriesSum lam D.1, ⟨⟨differentiableOn_seriesSum_of_bounded hlam D.2, D.2.2⟩,
          0, le_rfl, fun s hs ↦ (D.2.1 s hs).tendsto_partialSum⟩⟩⟩ := rfl

@[simp]
lemma DInfty.coe_toDInftyExt {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInfty lam) :
    (D.toDInftyExt hlam).1 = D.1 := rfl

/-- The supremum norm $\|D\|_\infty = \sup_{\mathrm{Re}(s) > 0} |D(s)|$ on
$\mathcal{D}_\infty(\lambda)$. -/
noncomputable def DInfty.norm {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInfty lam) : ℝ :=
  (D.toDInftyExt hlam).norm

lemma DInfty.norm_def {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInfty lam) :
    DInfty.norm hlam D = (D.toDInftyExt hlam).norm := rfl

private lemma partialSum_shift_apply (lam : ℕ → ℝ) (a : ℕ → ℂ) (σ : ℝ) (N : ℕ) (z : ℂ) :
    partialSum lam (fun n ↦ a n * Complex.exp (-(lam n : ℂ) * (σ : ℂ))) N z =
      partialSum lam a N (z + (σ : ℂ)) := by
  simp only [partialSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma convergesAt_shift_iff (lam : ℕ → ℝ) (a : ℕ → ℂ) (σ : ℝ) (z : ℂ) :
    ConvergesAt lam (fun n ↦ a n * Complex.exp (-(lam n : ℂ) * (σ : ℂ))) z ↔
      ConvergesAt lam a (z + (σ : ℂ)) := by
  simp only [convergesAt_def, partialSum_shift_apply]

private lemma seriesSum_shift_apply (lam : ℕ → ℝ) (a : ℕ → ℂ) (σ : ℝ) (z : ℂ) :
    seriesSum lam (fun n ↦ a n * Complex.exp (-(lam n : ℂ) * (σ : ℂ))) z =
      seriesSum lam a (z + (σ : ℂ)) := by
  simp only [seriesSum_def, partialSum_shift_apply]

/-- Abscissa inequality $\sigma_b^{ext}(D) \le \sigma_b(D)$ (`main.tex:208`). -/
theorem abscissaBoundedExt_le_abscissaBounded {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) : abscissaBoundedExt lam a ≤ abscissaBounded lam a := by
  refine sInf_le_sInf ?_
  rintro x ⟨σ, rfl, hconv, M, hM0, hM⟩
  let a_sh : ℕ → ℂ := fun n ↦ a n * Complex.exp (-(lam n : ℂ) * (σ : ℂ))
  have hconv_sh : ConvergesOnRightHalfPlane lam a_sh 0 := fun z hz ↦
    (convergesAt_shift_iff lam a σ z).mpr (hconv (z + (σ : ℂ)) (by
      change σ < (z + (σ : ℂ)).re; simpa using hz))
  have hdiff_sh : DifferentiableOn ℂ (seriesSum lam a_sh) rightHalfPlane :=
    differentiableOn_seriesSum_of_convergesOnRightHalfPlane hlam hconv_sh
  have hdiff : DifferentiableOn ℂ (seriesSum lam a) (shiftedRightHalfPlane σ) := by
    have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ seriesSum lam a_sh (s - (σ : ℂ)))
        (shiftedRightHalfPlane σ) :=
      hdiff_sh.comp (differentiableOn_id.sub (differentiableOn_const _))
        fun s hs ↦ by change 0 < (s - (σ : ℂ)).re; simpa using hs
    refine h1.congr fun s hs ↦ ?_
    rw [seriesSum_shift_apply, sub_add_cancel]
  exact ⟨σ, rfl, seriesSum lam a, ⟨⟨hdiff, M, hM0, hM⟩, σ, le_rfl, fun s hs ↦
    (hconv s hs).tendsto_partialSum⟩⟩

/-- **Section 2 (`main.tex:219`)**: a frequency $\lambda$ satisfies Bohr's theorem
(`HasBohrProperty lam`) if and only if $\sigma_b^{ext}(D) = \sigma_u(D)$ for every
somewhere convergent $\lambda$-Dirichlet series $D$. -/
theorem hasBohrProperty_iff_abscissaBoundedExt_eq_abscissaUnifConv {lam : ℕ → ℝ}
    (hlam : IsFrequency lam) :
    HasBohrProperty lam ↔
      ∀ a : ℕ → ℂ, (∃ s₀ : ℂ, ConvergesAt lam a s₀) →
        abscissaBoundedExt lam a = abscissaUnifConv lam a := by
  constructor
  · intro hbohr a ⟨s₀, hs₀⟩
    refine le_antisymm
      ((abscissaBoundedExt_le_abscissaBounded hlam a).trans
        (abscissaBounded_le_abscissaUnifConv hlam a)) ?_
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := EReal.exists_between_coe_real hr
    obtain ⟨x, ⟨σ, rfl, f, hf_bh, σ₀, hσ₀, hsum⟩, hx_lt⟩ := sInf_lt_iff.mp hr₁_gt
    have hσ_lt : σ < r₁ := EReal.coe_lt_coe_iff.mp hx_lt
    let ε : ℝ := (r₁ - σ) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hσ_lt)
    let b : ℕ → ℂ := fun n ↦ a n * Complex.exp (-(lam n : ℂ) * (σ : ℂ))
    let f_sh : ℂ → ℂ := fun z ↦ f (z + (σ : ℂ))
    have hb_in : InDInftyExt lam b := by
      refine ⟨⟨s₀ - (σ : ℂ), (convergesAt_shift_iff lam a σ (s₀ - (σ : ℂ))).mpr (by
        simpa using hs₀)⟩, f_sh, ⟨⟨hf_bh.1.comp
          (differentiableOn_id.add (differentiableOn_const _))
          fun z hz ↦ by change σ < (z + (σ : ℂ)).re; simpa using hz, ?_⟩,
        σ₀ - σ, sub_nonneg.mpr hσ₀, fun z hz ↦ ?_⟩⟩
      · obtain ⟨M, hM0, hM⟩ := hf_bh.2
        exact ⟨M, hM0, fun z hz ↦ hM (z + (σ : ℂ)) (by
          change σ < (z + (σ : ℂ)).re; simpa using hz)⟩
      · rw [mem_shiftedRightHalfPlane] at hz
        have hz' : z + (σ : ℂ) ∈ shiftedRightHalfPlane σ₀ := by
          rw [mem_shiftedRightHalfPlane, add_re, ofReal_re]
          linarith
        exact (hsum (z + (σ : ℂ)) hz').congr (fun N ↦ (partialSum_shift_apply lam a σ N z).symm)
    obtain ⟨g, hg⟩ := hbohr b hb_in ε hε
    have hunif : UniformlyConvergesOnRightHalfPlane lam a (σ + ε) := by
      refine ⟨fun s ↦ g (s - (σ : ℂ)), ?_⟩
      rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
      intro δ hδ
      filter_upwards [hg δ hδ] with N hN s hs
      rw [mem_shiftedRightHalfPlane] at hs
      have hs' : s - (σ : ℂ) ∈ shiftedRightHalfPlane ε := by
        rw [mem_shiftedRightHalfPlane, sub_re, ofReal_re]
        linarith
      have h1 := hN (s - (σ : ℂ)) hs'
      rwa [partialSum_shift_apply, sub_add_cancel] at h1
    refine (sInf_le (s := {x : EReal | ∃ σ' : ℝ, x = (σ' : EReal) ∧
      UniformlyConvergesOnRightHalfPlane lam a σ'}) ⟨σ + ε, rfl, hunif⟩).trans ?_
    exact (EReal.coe_le_coe_iff.mpr (by dsimp [ε]; linarith)).trans hr₁_lt.le
  · intro heq a ha ε hε
    have h_ext_le : abscissaBoundedExt lam a ≤ 0 :=
      sInf_le ⟨0, rfl, ha.2⟩
    have h_unif_le : abscissaUnifConv lam a ≤ 0 := (heq a ha.1).symm.trans_le h_ext_le
    obtain ⟨x, ⟨σ, rfl, g, hg⟩, hx⟩ :=
      sInf_lt_iff.mp (h_unif_le.trans_lt (EReal.coe_pos.mpr hε))
    exact ⟨g, hg.mono fun s hs ↦ lt_of_le_of_lt (EReal.coe_lt_coe_iff.mp hx).le hs⟩

/-- **Section 4 (Eq. (25), `main.tex:569–571`)**: if $L(\lambda) = 0$, then $\lambda$ satisfies
Bohr's theorem. -/
theorem hasBohrProperty_of_bohrExponent_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (hL0 : bohrExponent lam = 0) : HasBohrProperty lam :=
  hasBohrProperty_of_bohrExponent_eq_zero hlam hL0 (norm_coeff_le_norm hlam)

end Papers.arxiv_1812_04925
