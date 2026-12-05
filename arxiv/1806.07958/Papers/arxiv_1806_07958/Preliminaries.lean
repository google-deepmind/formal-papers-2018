module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, "Analyzing stability of a
   delay differential equation involving two delays", arXiv:1806.07958 (v1),
   https://arxiv.org/abs/1806.07958, DOI: https://doi.org/10.1007/s12043-019-1783-6. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Fractional Calculus Preliminaries ($C_\alpha$, $C_\alpha^m$, Riemann–Liouville, and Caputo)

Formalizes Section 2 of Sachin Bhalekar, *Analyzing stability of a delay differential equation
involving two delays* (`arXiv:1806.07958v1`, *Pramana - J. Phys.* 93, 24, 2019).

## Main declarations

- `Papers.arxiv_1806_07958.IsInCAlpha`: function space $C_\alpha$ ($\alpha \in \mathbb{R}$) of
  real functions $f(t) = t^p f_1(t)$ ($t > 0$) with $p > \alpha$ and $f_1 \in C[0, \infty)$
  (Definition 2.1).
- `Papers.arxiv_1806_07958.IsInCAlphaM`: function space $C_\alpha^m$ ($m \in \mathbb{N}$) of
  functions whose $m$-th derivative belongs to $C_\alpha$ (Definition 2.2).
- `Papers.arxiv_1806_07958.rlIntegral`: left-sided Riemann–Liouville fractional integral
  $I^\mu f(t)$ (Definition 2.3, Eq. (1)), backed by `MeasureTheory.riemannLiouvilleIntegral`.
- `Papers.arxiv_1806_07958.caputoDerivOrderM`: Caputo fractional derivative $D^\mu f(t)$ of order
  $m - 1 < \mu \le m$ (Definition 2.4, Eq. (2)), backed by
  `MeasureTheory.riemannLiouvilleIntegral` and `iteratedDeriv`.
- `Papers.arxiv_1806_07958.rlIntegral_caputoDerivOrderM_one`: first-order inversion identity
  $I^\mu D^\mu f(t) = f(t) - f(0)$ for $0 < \mu \le 1$ (Definition 2.4, Eq. (3) for $m = 1$).
- `Papers.arxiv_1806_07958.rlIntegral_caputoDerivOrderM`: general-order inversion identity
  $I^\mu D^\mu f(t) = f(t) - \sum_{k=0}^{m-1} f^{(k)}(0) t^k / k!$ for $m - 1 < \mu \le m$
  (Definition 2.4, Eq. (3), proved under `ContDiff ℝ m f`).
- `Papers.arxiv_1806_07958.rlIntegral_rpow`: power-function formula
  $I^\mu (t \mapsto t^\nu)(t) = \frac{\Gamma(\nu+1)}{\Gamma(\mu+\nu+1)} t^{\mu+\nu}$
  (Definition 2.4, Eq. (4)).

## Source correspondence

- Section 2, Definitions 2.1–2.4, and Eqs. (1)–(4) of `arXiv:1806.07958v1`.
-/

public section

namespace Papers.arxiv_1806_07958

open MeasureTheory Set

/-- Function space $C_\alpha$ ($\alpha \in \mathbb{R}$): a real function $f(t)$ ($t > 0$) belongs
to $C_\alpha$ if there exist $p > \alpha$ and $f_1 \in C([0, \infty), \mathbb{R})$ such that
$f(t) = t^p f_1(t)$ for all $t > 0$. -/
@[expose] def IsInCAlpha (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (p : ℝ) (f₁ : ℝ → ℝ), α < p ∧ ContinuousOn f₁ (Ici 0) ∧ ∀ t > 0, f t = t ^ p * f₁ t

/-- Unfolding lemma for `IsInCAlpha`. -/
lemma isInCAlpha_def (α : ℝ) (f : ℝ → ℝ) :
    IsInCAlpha α f =
      ∃ (p : ℝ) (f₁ : ℝ → ℝ), α < p ∧ ContinuousOn f₁ (Ici 0) ∧ ∀ t > 0, f t = t ^ p * f₁ t :=
  rfl

/-- Characterization of membership in $C_\alpha$. -/
@[simp, grind =]
theorem isInCAlpha_iff {α : ℝ} {f : ℝ → ℝ} :
    IsInCAlpha α f ↔
      ∃ (p : ℝ) (f₁ : ℝ → ℝ), α < p ∧ ContinuousOn f₁ (Ici 0) ∧ ∀ t > 0, f t = t ^ p * f₁ t :=
  Iff.rfl

/-- Monotonicity of the spaces $C_\alpha$: if $\alpha_1 \le \alpha_2$ then
$C_{\alpha_2} \subseteq C_{\alpha_1}$. -/
theorem IsInCAlpha.mono {α₁ α₂ : ℝ} {f : ℝ → ℝ} (hα : α₁ ≤ α₂) (hf : IsInCAlpha α₂ f) :
    IsInCAlpha α₁ f := by
  rcases hf with ⟨p, f₁, hp, hf₁, hrepr⟩
  exact ⟨p, f₁, lt_of_le_of_lt hα hp, hf₁, hrepr⟩

/-- Any power function $t \mapsto t^\nu$ with $\nu > \alpha$ belongs to $C_\alpha$. -/
theorem isInCAlpha_rpow {α ν : ℝ} (hν : α < ν) : IsInCAlpha α (fun t : ℝ ↦ t ^ ν) := by
  refine ⟨ν, fun _ ↦ 1, hν, continuousOn_const, fun t _ ↦ ?_⟩
  ring

/-- Any function continuous on $[0, \infty)$ belongs to $C_\alpha$ for every $\alpha < 0$, and in
particular to $C_{-1}$. -/
theorem isInCAlpha_of_continuousOn {α : ℝ} {f : ℝ → ℝ} (hα : α < 0)
    (hf : ContinuousOn f (Ici 0)) : IsInCAlpha α f := by
  refine ⟨0, f, hα, hf, fun t _ ↦ ?_⟩
  simp

/-- The zero function belongs to $C_\alpha$ for every $\alpha \in \mathbb{R}$. -/
theorem isInCAlpha_zero (α : ℝ) : IsInCAlpha α (0 : ℝ → ℝ) := by
  refine ⟨α + 1, 0, by linarith, continuousOn_const, fun t _ ↦ ?_⟩
  simp

/-- Scalar multiples preserve $C_\alpha$. -/
theorem IsInCAlpha.smul {α : ℝ} {f : ℝ → ℝ} (c : ℝ) (hf : IsInCAlpha α f) :
    IsInCAlpha α (fun t ↦ c * f t) := by
  rcases hf with ⟨p, f₁, hp, hf₁, hrepr⟩
  refine ⟨p, fun t ↦ c * f₁ t, hp, continuousOn_const.mul hf₁, fun t ht ↦ ?_⟩
  dsimp only
  rw [hrepr t ht]
  ring

/-- Pointwise products preserve $C_{\alpha_1 + \alpha_2}$: if $f \in C_{\alpha_1}$ and
$g \in C_{\alpha_2}$, then $f \cdot g \in C_{\alpha_1 + \alpha_2}$. -/
theorem IsInCAlpha.mul {α₁ α₂ : ℝ} {f g : ℝ → ℝ} (hf : IsInCAlpha α₁ f)
    (hg : IsInCAlpha α₂ g) : IsInCAlpha (α₁ + α₂) (fun t ↦ f t * g t) := by
  rcases hf with ⟨p₁, f₁, hp₁, hf₁, hrepr₁⟩
  rcases hg with ⟨p₂, g₁, hp₂, hg₁, hrepr₂⟩
  refine ⟨p₁ + p₂, fun t ↦ f₁ t * g₁ t, add_lt_add hp₁ hp₂, hf₁.mul hg₁, fun t ht ↦ ?_⟩
  dsimp only
  rw [hrepr₁ t ht, hrepr₂ t ht, Real.rpow_add ht]
  ring

/-- Every function in $C_\alpha$ is continuous on $(0, \infty)$. -/
theorem IsInCAlpha.continuousOn_Ioi {α : ℝ} {f : ℝ → ℝ} (hf : IsInCAlpha α f) :
    ContinuousOn f (Ioi 0) := by
  rcases hf with ⟨p, f₁, _, hf₁, hrepr⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p * f₁ t) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id (fun t ht ↦ Or.inl (ne_of_gt ht))).mul
      (hf₁.mono Ioi_subset_Ici_self)
  exact hcont.congr (fun t ht ↦ hrepr t ht)

/-- Function space $C_\alpha^m$ ($m \in \mathbb{N}$): $f$ is $m$-times differentiable on
$(0, \infty)$ and its $m$-th derivative $f^{(m)}$ belongs to $C_\alpha$. -/
@[expose] def IsInCAlphaM (α : ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ m f (Ioi 0) ∧ IsInCAlpha α (iteratedDeriv m f)

/-- Unfolding lemma for `IsInCAlphaM`. -/
lemma isInCAlphaM_def (α : ℝ) (m : ℕ) (f : ℝ → ℝ) :
    IsInCAlphaM α m f = (ContDiffOn ℝ m f (Ioi 0) ∧ IsInCAlpha α (iteratedDeriv m f)) :=
  rfl

/-- Characterization of membership in $C_\alpha^m$. -/
@[simp, grind =]
theorem isInCAlphaM_iff {α : ℝ} {m : ℕ} {f : ℝ → ℝ} :
    IsInCAlphaM α m f ↔ ContDiffOn ℝ m f (Ioi 0) ∧ IsInCAlpha α (iteratedDeriv m f) :=
  Iff.rfl

/-- Every $C^m$ function on $\mathbb{R}$ belongs to $C_{-1}^m$. -/
theorem isInCAlphaM_neg_one_of_contDiff {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) :
    IsInCAlphaM (-1) m f := by
  refine ⟨hf.contDiffOn, isInCAlpha_of_continuousOn (by norm_num) ?_⟩
  exact (hf.continuous_iteratedDeriv m le_rfl).continuousOn

/-- Left-sided Riemann–Liouville fractional integral $I^\mu f(t)$ of order $\mu > 0$ at $t > 0$
(Definition 2.3, Eq. (1)), instantiated on `MeasureTheory.riemannLiouvilleIntegral` with
basepoint $0$. -/
@[expose] noncomputable def rlIntegral (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  riemannLiouvilleIntegral μ 0 f t

/-- Unfolding lemma for `rlIntegral`. -/
lemma rlIntegral_def (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegral μ f t = riemannLiouvilleIntegral μ 0 f t :=
  rfl

/-- Integral representation (Definition 2.3, Eq. (1)):
$I^\mu f(t) = \frac{1}{\Gamma(\mu)} \int_0^t (t - \tau)^{\mu - 1} f(\tau)\, d\tau$. -/
theorem rlIntegral_eq_integral (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegral μ f t = ∫ τ in Ioo 0 t, ((t - τ) ^ (μ - 1) / Real.Gamma μ) * f τ := by
  simp [rlIntegral_def, riemannLiouvilleIntegral_def]

/-- Power rule (Definition 2.4, Eq. (4)): for $\mu > 0$, $\nu > -1$, and $t > 0$,
$I^\mu (\tau \mapsto \tau^\nu)(t) = \frac{\Gamma(\nu + 1)}{\Gamma(\mu + \nu + 1)} t^{\mu + \nu}$. -/
theorem rlIntegral_rpow {μ ν t : ℝ} (hμ : 0 < μ) (hν : -1 < ν) (ht : 0 < t) :
    rlIntegral μ (fun τ : ℝ ↦ τ ^ ν) t =
      Real.Gamma (ν + 1) / Real.Gamma (μ + ν + 1) * t ^ (μ + ν) := by
  have h := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) hμ hν ht
  simpa [rlIntegral_def] using h

/-- Caputo fractional derivative $D^\mu f(t)$ of order $\mu$ with $m - 1 < \mu \le m$,
$m \in \mathbb{N}$ (Definition 2.4, Eq. (2)): equals $f^{(m)}(t)$ when $\mu = m$ and
$I^{m - \mu} f^{(m)}(t)$ when $m - 1 < \mu < m$. -/
@[expose] noncomputable def caputoDerivOrderM (m : ℕ) (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if μ = (m : ℝ) then iteratedDeriv m f t
  else rlIntegral ((m : ℝ) - μ) (iteratedDeriv m f) t

/-- Unfolding lemma for `caputoDerivOrderM`. -/
lemma caputoDerivOrderM_def (m : ℕ) (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivOrderM m μ f t =
      if μ = (m : ℝ) then iteratedDeriv m f t
      else rlIntegral ((m : ℝ) - μ) (iteratedDeriv m f) t :=
  rfl

/-- At integer order $\mu = m$, the Caputo derivative reduces to the ordinary $m$-th derivative
(Definition 2.4, Eq. (2), top branch). -/
@[simp]
theorem caputoDerivOrderM_self (m : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivOrderM m (m : ℝ) f t = iteratedDeriv m f t := by
  simp [caputoDerivOrderM_def]

/-- For $m - 1 < \mu < m$, the Caputo derivative equals $I^{m - \mu} f^{(m)}(t)$
(Definition 2.4, Eq. (2), bottom branch). -/
theorem caputoDerivOrderM_of_lt {m : ℕ} {μ : ℝ} (hμ : μ < (m : ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivOrderM m μ f t = rlIntegral ((m : ℝ) - μ) (iteratedDeriv m f) t := by
  rw [caputoDerivOrderM_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hμ))]

/-- For $m = 1$ and $0 < \mu < 1$, `caputoDerivOrderM 1 μ` agrees with
`MeasureTheory.caputoDeriv μ 0`. -/
theorem caputoDerivOrderM_one_of_lt_one {μ : ℝ} (hμ : μ < 1) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivOrderM 1 μ f t = caputoDeriv μ 0 f t := by
  rw [caputoDerivOrderM_def, Nat.cast_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hμ)),
    rlIntegral_def, caputoDeriv_def, iteratedDeriv_one]

/-- Repeated integer-order Riemann–Liouville integral identity: for $m \ge 1$, $t \ge 0$, and
$f \in C^m(\mathbb{R}, \mathbb{R})$,
$I^m f^{(m)}(t) = f(t) - \sum_{k=0}^{m-1} f^{(k)}(0) t^k / k!$. -/
theorem rlIntegral_nat_iteratedDeriv {m : ℕ} {t : ℝ} {f : ℝ → ℝ} (hm : 1 ≤ m)
    (ht : 0 ≤ t) (hf : ContDiff ℝ m f) :
    rlIntegral (m : ℝ) (iteratedDeriv m f) t =
      f t - ∑ k ∈ Finset.range m, iteratedDeriv k f 0 * t ^ k / (k.factorial : ℝ) := by
  induction m, hm using Nat.le_induction generalizing f t with
  | base =>
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [rlIntegral_def, riemannLiouvilleIntegral_same]
    · rw [Nat.cast_one, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, div_one, rlIntegral_def,
        riemannLiouvilleIntegral_one, integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le ht]
      have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (iteratedDeriv 1 f s) s := by
        intro s _
        rw [iteratedDeriv_one]
        exact (hf.differentiable one_ne_zero s).hasDerivAt
      have hderiv_cont : ContinuousOn (iteratedDeriv 1 f) (Icc 0 t) :=
        (hf.continuous_iteratedDeriv 1 le_rfl).continuousOn
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf.continuous.continuousOn
        hf_deriv (hderiv_cont.intervalIntegrable_of_Icc ht)
  | succ k hk ih =>
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [rlIntegral_def, riemannLiouvilleIntegral_same, Finset.sum_range_succ']
    · have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
      have hderiv_cd : ContDiff ℝ k (iteratedDeriv 1 f) := by
        rw [iteratedDeriv_one]
        have h1 : ContDiff ℝ (k + 1) f := by simpa using hf
        exact (contDiff_succ_iff_deriv.mp h1).2.2
      have hderiv_cont : ContinuousOn (iteratedDeriv (k + 1) f) (Icc 0 t) :=
        (hf.continuous_iteratedDeriv (k + 1) le_rfl).continuousOn
      have hsplit : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hiter_eq :
          ∀ s : ℝ, iteratedDeriv k (iteratedDeriv 1 f) s = iteratedDeriv (k + 1) f s := by
        intro s
        rw [iteratedDeriv_one, ← iteratedDeriv_succ', Nat.add_comm]
      have hcongr : EqOn (iteratedDeriv k (iteratedDeriv 1 f)) (iteratedDeriv (k + 1) f)
          (Ioo 0 t) := fun s _ ↦ hiter_eq s
      have hcont_k : ContinuousOn (iteratedDeriv k (iteratedDeriv 1 f)) (Icc 0 t) :=
        (hderiv_cd.continuous_iteratedDeriv k le_rfl).continuousOn
      rw [rlIntegral_def, hsplit, add_comm (k : ℝ) 1,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral (f := iteratedDeriv (k + 1) f) (x := t)
          zero_lt_one hk_pos hderiv_cont (right_mem_Icc.mpr ht),
        riemannLiouvilleIntegral_one,
        integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le ht]
      have hinner_cont :
          ContinuousOn (riemannLiouvilleIntegral (k : ℝ) 0 (iteratedDeriv (k + 1) f)) (Icc 0 t) :=
        continuousOn_riemannLiouvilleIntegral hk_pos ht hderiv_cont
      have hinner_eq : ∀ s ∈ Icc 0 t,
          riemannLiouvilleIntegral (k : ℝ) 0 (iteratedDeriv (k + 1) f) s =
            iteratedDeriv 1 f s - ∑ j ∈ Finset.range k,
              iteratedDeriv (j + 1) f 0 * s ^ j / (j.factorial : ℝ) := by
        intro s hs
        have hcongr_s : EqOn (iteratedDeriv k (iteratedDeriv 1 f)) (iteratedDeriv (k + 1) f)
            (Ioo 0 s) := fun x _ ↦ hiter_eq x
        have hih := ih hs.1 hderiv_cd
        rw [rlIntegral_def, riemannLiouvilleIntegral_congr hcongr_s] at hih
        rw [hih]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iteratedDeriv_one, ← iteratedDeriv_succ', Nat.add_comm]
      rw [intervalIntegral.integral_congr (uIcc_of_le ht ▸ hinner_eq)]
      let P : ℝ → ℝ := fun s ↦ f s - ∑ j ∈ Finset.range (k + 1),
        iteratedDeriv j f 0 * s ^ j / (j.factorial : ℝ)
      have hP_cont : ContinuousOn P (Icc 0 t) := by
        have hsum_cont : ContinuousOn (fun s ↦ ∑ j ∈ Finset.range (k + 1),
            iteratedDeriv j f 0 * s ^ j / (j.factorial : ℝ)) (Icc 0 t) := by
          classical
          induction Finset.range (k + 1) using Finset.induction with
          | empty => simpa using continuousOn_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ((continuousOn_const.mul (continuousOn_id.pow a)).div_const _).add ih
        exact hf.continuous.continuousOn.sub hsum_cont
      have hP_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt P
          (iteratedDeriv 1 f s - ∑ j ∈ Finset.range k,
            iteratedDeriv (j + 1) f 0 * s ^ j / (j.factorial : ℝ)) s := by
        intro s _
        have hfd : HasDerivAt f (iteratedDeriv 1 f s) s := by
          rw [iteratedDeriv_one]
          exact ((hf.of_le (by exact_mod_cast Nat.le_add_left 1 k)).differentiable
            one_ne_zero s).hasDerivAt
        have hsum_d : HasDerivAt (fun x ↦ ∑ j ∈ Finset.range (k + 1),
            iteratedDeriv j f 0 * x ^ j / (j.factorial : ℝ))
            (∑ j ∈ Finset.range k,
              iteratedDeriv (j + 1) f 0 * s ^ j / (j.factorial : ℝ)) s := by
          have h0 :
              HasDerivAt (fun _ : ℝ ↦ iteratedDeriv 0 f 0 * (1 : ℝ) / (Nat.factorial 0 : ℝ))
                0 s := hasDerivAt_const s _
          have hrest : HasDerivAt (fun x ↦ ∑ j ∈ Finset.range k,
              iteratedDeriv (j + 1) f 0 * x ^ (j + 1) / ((j + 1).factorial : ℝ))
              (∑ j ∈ Finset.range k,
                iteratedDeriv (j + 1) f 0 * s ^ j / (j.factorial : ℝ)) s := by
            refine HasDerivAt.fun_sum fun j _ ↦ ?_
            have hp : HasDerivAt (fun x : ℝ ↦ x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * s ^ j) s := by
              simpa using hasDerivAt_pow (j + 1) s
            have hsc := (hp.const_mul (iteratedDeriv (j + 1) f 0)).div_const
              ((j + 1).factorial : ℝ)
            convert hsc using 1
            rw [Nat.factorial_succ]
            push_cast
            field_simp
          convert hrest.add h0 using 1
          · ext x
            simp [Finset.sum_range_succ']
          · simp
        exact hfd.sub hsum_d
      have hP_int : IntervalIntegrable (fun s ↦ iteratedDeriv 1 f s - ∑ j ∈ Finset.range k,
          iteratedDeriv (j + 1) f 0 * s ^ j / (j.factorial : ℝ)) volume 0 t :=
        (hinner_cont.congr (fun s hs ↦ (hinner_eq s hs).symm)).intervalIntegrable_of_Icc ht
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hP_cont hP_deriv hP_int]
      simp [P, Finset.sum_range_succ']

/-- General-order inversion formula (Definition 2.4, Eq. (3)): for $m \in \mathbb{N}$ ($m \ge 1$),
$m - 1 < \mu \le m$, $t \ge 0$, and $f \in C^m(\mathbb{R}, \mathbb{R})$,
$I^\mu D^\mu f(t) = f(t) - \sum_{k=0}^{m-1} \frac{f^{(k)}(0)}{k!} t^k$. -/
theorem rlIntegral_caputoDerivOrderM {m : ℕ} {μ t : ℝ} {f : ℝ → ℝ} (hm : 1 ≤ m)
    (hμ_lo : (m : ℝ) - 1 < μ) (hμ_hi : μ ≤ (m : ℝ)) (ht : 0 ≤ t) (hf : ContDiff ℝ m f) :
    rlIntegral μ (caputoDerivOrderM m μ f) t =
      f t - ∑ k ∈ Finset.range m, iteratedDeriv k f 0 * t ^ k / (k.factorial : ℝ) := by
  rcases eq_or_lt_of_le hμ_hi with rfl | hμlt
  · have hcongr : EqOn (caputoDerivOrderM m (m : ℝ) f) (iteratedDeriv m f) (Ioo 0 t) :=
      fun s _ ↦ caputoDerivOrderM_self m f s
    rw [rlIntegral_def, riemannLiouvilleIntegral_congr hcongr, ← rlIntegral_def]
    exact rlIntegral_nat_iteratedDeriv hm ht hf
  · have hμ_pos : 0 < μ := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    have hmμ_pos : 0 < (m : ℝ) - μ := sub_pos.mpr hμlt
    have hcont_m : ContinuousOn (iteratedDeriv m f) (Icc 0 t) :=
      (hf.continuous_iteratedDeriv m le_rfl).continuousOn
    have hcongr : EqOn (caputoDerivOrderM m μ f)
        (riemannLiouvilleIntegral ((m : ℝ) - μ) 0 (iteratedDeriv m f)) (Ioo 0 t) := by
      intro s _
      rw [caputoDerivOrderM_of_lt hμlt, rlIntegral_def]
    rw [rlIntegral_def, riemannLiouvilleIntegral_congr hcongr,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (x := t) hμ_pos hmμ_pos hcont_m
        (right_mem_Icc.mpr ht),
      add_sub_cancel, ← rlIntegral_def]
    exact rlIntegral_nat_iteratedDeriv hm ht hf

/-- First-order inversion formula (Definition 2.4, Eq. (3) for $m = 1$): for $0 < \mu \le 1$,
$t \ge 0$, and $f \in C^1([0, t])$, $I^\mu D^\mu f(t) = f(t) - f(0)$. -/
theorem rlIntegral_caputoDerivOrderM_one {μ t : ℝ} {f : ℝ → ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (ht : 0 ≤ t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    rlIntegral μ (caputoDerivOrderM 1 μ f) t = f t - f 0 := by
  rcases eq_or_lt_of_le hμ1 with rfl | hμlt
  · rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [rlIntegral_def, riemannLiouvilleIntegral_same]
    · rw [rlIntegral_def, riemannLiouvilleIntegral_one]
      have hcongr : EqOn (caputoDerivOrderM 1 1 f) (derivWithin f (Icc 0 t)) (Ioo 0 t) := by
        intro s hs
        rw [← Nat.cast_one (R := ℝ), caputoDerivOrderM_self, iteratedDeriv_one,
          ← derivWithin_of_isOpen isOpen_Ioo hs]
        exact derivWithin_subset Ioo_subset_Icc_self (uniqueDiffWithinAt_Ioo hs)
          (hf.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs))
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le ht]
      have hd_cont : ContinuousOn (derivWithin f (Icc 0 t)) (Icc 0 t) :=
        hf.continuousOn_derivWithin (uniqueDiffOn_Icc hpos) le_rfl
      have hd_at : ∀ s ∈ Ioo 0 t, HasDerivAt f (derivWithin f (Icc 0 t) s) s := by
        intro s hs
        exact (hf.differentiableOn one_ne_zero s
          (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf.continuousOn
        hd_at (hd_cont.intervalIntegrable_of_Icc ht)
  · have hcongr : EqOn (caputoDerivOrderM 1 μ f) (caputoDeriv μ 0 f) (Ioo 0 t) :=
      fun s _ ↦ caputoDerivOrderM_one_of_lt_one hμlt f s
    rw [rlIntegral_def, riemannLiouvilleIntegral_congr hcongr]
    exact riemannLiouvilleIntegral_caputoDeriv (x := t) hμ0 hμlt hf (right_mem_Icc.mpr ht)

end Papers.arxiv_1806_07958
