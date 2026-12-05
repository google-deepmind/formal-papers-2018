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

public import Papers.arxiv_1806_07958.StabilityAnalysis
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Volterra Integral Equivalence and Product Trapezoidal Numerical Scheme

Formalizes Section 4 of Sachin Bhalekar, *Analyzing stability of a delay differential equation
involving two delays* (`arXiv:1806.07958v1`, *Pramana - J. Phys.* 93, 24, 2019).

## Main declarations

- `Papers.arxiv_1806_07958.IsVolterraTwoDelaySol`: Volterra integral equation formulation
  (Eq. (17)) equivalent to the initial value problem for Eq. (5).
- `Papers.arxiv_1806_07958.gdde_ivp_iff_volterra`: exact equivalence between the Caputo
  two-delay initial value problem and the Volterra integral equation (Eq. (17)) for
  $C^1([0, T])$ trajectories.
- `Papers.arxiv_1806_07958.gridPoint`: uniform grid points $t_j = j h$ ($j \in \mathbb{Z}$).
- `Papers.arxiv_1806_07958.prodTrapWeight`: product trapezoidal quadrature weights $a_{j, n+1}$
  defined in Section 4 (Eq. (18)).
- `Papers.arxiv_1806_07958.IsProdTrapDiscreteSol`: discrete predictor-corrector product
  trapezoidal recurrence on the uniform grid (Eq. (18)).
- `Papers.arxiv_1806_07958.sum_prodTrapWeight` and
  `Papers.arxiv_1806_07958.sum_mul_prodTrapWeight`: exact zeroth and first discrete moment
  identities $\sum_{j=0}^{n+1} a_{j, n+1} = (\alpha + 1)(n + 1)^\alpha$ and
  $\sum_{j=0}^{n+1} j a_{j, n+1} = (n + 1)^{\alpha + 1}$.
- `Papers.arxiv_1806_07958.prodTrapQuad_const` and
  `Papers.arxiv_1806_07958.prodTrapQuad_linear`: exact integration of constant and linear
  functions by the product trapezoidal quadrature rule.
- `Papers.arxiv_1806_07958.prodTrapWeight_pos`: strict positivity of the product trapezoidal
  weights $a_{j, n+1} > 0$ for $\alpha > 0$ and $0 \le j \le n + 1$.

## Source correspondence

- Section 4, Eqs. (17)–(18) of `arXiv:1806.07958v1`.
-/

public section

namespace Papers.arxiv_1806_07958

open MeasureTheory Set

/-- Volterra integral formulation (Eq. (17)) of the two-delay Caputo initial value problem
$D^\alpha x(t) = f(x(t - \tau_1), x(t - \tau_2))$ ($t \in [0, T]$) with history
$x(t) = \phi(t)$ ($t \le 0$):
$$x(t) = \phi(0) + \frac{1}{\Gamma(\alpha)} \int_0^t (t - \zeta)^{\alpha - 1}
  f(x(\zeta - \tau_1), x(\zeta - \tau_2))\, d\zeta.$$ -/
@[expose] def IsVolterraTwoDelaySol (α : ℝ) (f : ℝ → ℝ → ℝ) (τ₁ τ₂ : ℝ)
    (φ : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ τ₁ ∧ 0 ≤ τ₂ ∧ 0 < T ∧
    (∀ t ≤ 0, x t = φ t) ∧
    ∀ t ∈ Icc 0 T, x t = φ 0 + rlIntegral α (fun ζ ↦ f (x (ζ - τ₁)) (x (ζ - τ₂))) t

/-- Equivalence between the Caputo two-delay initial value problem (Eq. (5)) and the
Volterra integral equation (Eq. (17)) for $C^1([0, T])$ functions matching the continuous
history $\phi$ on $(-\infty, 0]$ with continuous right-hand side $f$. -/
theorem gdde_ivp_iff_volterra {α : ℝ} {f : ℝ → ℝ → ℝ} {τ₁ τ₂ T : ℝ} {φ x : ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hφ : ContinuousOn φ (Iic 0))
    (hx_hist : ∀ t ≤ 0, x t = φ t) (hx_cd : ContDiffOn ℝ 1 x (Icc 0 T)) :
    IsTwoDelayGDDESolOn α f τ₁ τ₂ T x ↔ IsVolterraTwoDelaySol α f τ₁ τ₂ φ T x := by
  have hx0 : x 0 = φ 0 := hx_hist 0 le_rfl
  constructor
  · rintro ⟨hα0, hα1, hτ₁, hτ₂, hT, hsol⟩
    refine ⟨hα0, hα1, hτ₁, hτ₂, hT, hx_hist, fun t ht ↦ ?_⟩
    have hinv := rlIntegral_caputoDerivOrderM_one hα0 hα1 ht.1
      (hx_cd.mono (Icc_subset_Icc_right ht.2))
    have hcongr : EqOn (caputoDerivOrderM 1 α x)
        (fun ζ ↦ f (x (ζ - τ₁)) (x (ζ - τ₂))) (Ioo 0 t) := by
      intro ζ hζ
      exact hsol ζ ⟨hζ.1, lt_of_lt_of_le hζ.2 ht.2⟩
    rw [rlIntegral_def, riemannLiouvilleIntegral_congr hcongr, ← rlIntegral_def] at hinv
    linarith
  · rintro ⟨hα0, hα1, hτ₁, hτ₂, hT, _, hvol⟩
    refine ⟨hα0, hα1, hτ₁, hτ₂, hT, fun t ht ↦ ?_⟩
    let F : ℝ → ℝ := fun ζ ↦ f (x (ζ - τ₁)) (x (ζ - τ₂))
    have hx_IicT : ContinuousOn x (Iic T) := by
      have hunion : Iic 0 ∪ Icc 0 T = Iic T := by
        ext s
        simp only [mem_union, mem_Iic, mem_Icc]
        constructor
        · rintro (hs | ⟨_, hs⟩) <;> linarith
        · intro hs
          rcases le_or_gt s 0 with hs0 | hs0
          · exact Or.inl hs0
          · exact Or.inr ⟨le_of_lt hs0, hs⟩
      rw [← hunion]
      exact (hφ.congr (fun s hs ↦ hx_hist s hs)).union_of_isClosed hx_cd.continuousOn
        isClosed_Iic isClosed_Icc
    have hF_cont : ContinuousOn F (Icc 0 T) := by
      have h1 : ContinuousOn (fun ζ : ℝ ↦ x (ζ - τ₁)) (Icc 0 T) :=
        hx_IicT.comp (continuous_id.sub continuous_const).continuousOn
          (fun ζ hζ ↦ by simp only [mem_Iic, mem_Icc] at *; linarith)
      have h2 : ContinuousOn (fun ζ : ℝ ↦ x (ζ - τ₂)) (Icc 0 T) :=
        hx_IicT.comp (continuous_id.sub continuous_const).continuousOn
          (fun ζ hζ ↦ by simp only [mem_Iic, mem_Icc] at *; linarith)
      exact hf.comp_continuousOn (h1.prodMk h2)
    rcases eq_or_lt_of_le hα1 with rfl | hαlt
    · rw [← Nat.cast_one (R := ℝ), caputoDerivOrderM_self, iteratedDeriv_one]
      have hev : x =ᶠ[nhds t] fun s ↦ φ 0 + ∫ ζ in (0 : ℝ)..s, F ζ := by
        refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
        rw [hvol s (Ioo_subset_Icc_self hs), rlIntegral_def, riemannLiouvilleIntegral_one,
          integral_Ioc_eq_integral_Ioo.symm, intervalIntegral.integral_of_le (le_of_lt hs.1)]
      have hd_int : HasDerivAt (fun s ↦ φ 0 + ∫ ζ in (0 : ℝ)..s, F ζ) (F t) t := by
        have hF_int : IntervalIntegrable F volume 0 t :=
          (hF_cont.mono (Icc_subset_Icc_right (le_of_lt ht.2))).intervalIntegrable_of_Icc
            (le_of_lt ht.1)
        have hF_at : ContinuousAt F t := hF_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
        simpa using (intervalIntegral.integral_hasDerivAt_right hF_int
          ((hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          hF_at).const_add (φ 0)
      exact (hd_int.congr_of_eventuallyEq hev).deriv
    · rw [caputoDerivOrderM_one_of_lt_one hαlt]
      have hrl_eq := riemannLiouvilleDeriv_eq_caputoDeriv_add hαlt hx_cd ht
      have hsub0 : t - 0 = t := sub_zero t
      rw [hsub0, hx0, smul_eq_mul] at hrl_eq
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hαlt
      have hev_rl : riemannLiouvilleIntegral (1 - α) 0 x =ᶠ[nhds t]
          fun s ↦ ((s ^ (1 - α) / Real.Gamma (2 - α)) * φ 0) +
            ∫ ζ in (0 : ℝ)..s, F ζ := by
        refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
        have hs_mem : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hcongr_s : EqOn x (fun u ↦ φ 0 + riemannLiouvilleIntegral α 0 F u) (Ioo 0 s) := by
          intro u hu
          have hu_mem : u ∈ Icc 0 T := ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) hs_mem.2⟩
          simpa [rlIntegral_def] using hvol u hu_mem
        have hint1 : RiemannLiouvilleIntegrable (1 - α) 0 (fun _ : ℝ ↦ φ 0) s :=
          continuousOn_const.riemannLiouvilleIntegrable h1α_pos
        have hF_cont_s : ContinuousOn F (Icc 0 s) :=
          hF_cont.mono (Icc_subset_Icc_right hs_mem.2)
        have hint2 : RiemannLiouvilleIntegrable (1 - α) 0 (riemannLiouvilleIntegral α 0 F) s :=
          (continuousOn_riemannLiouvilleIntegral hα0 (le_of_lt hs.1)
            hF_cont_s).riemannLiouvilleIntegrable h1α_pos
        rw [riemannLiouvilleIntegral_congr hcongr_s]
        change riemannLiouvilleIntegral (1 - α) 0
            ((fun _ : ℝ ↦ φ 0) + riemannLiouvilleIntegral α 0 F) s =
          (s ^ (1 - α) / Real.Gamma (2 - α)) * φ 0 + ∫ ζ in (0 : ℝ)..s, F ζ
        rw [riemannLiouvilleIntegral_add hint1 hint2,
          riemannLiouvilleIntegral_const h1α_pos (le_of_lt hs.1),
          riemannLiouvilleIntegral_riemannLiouvilleIntegral (x := s) h1α_pos hα0 hF_cont hs_mem,
          sub_add_cancel, riemannLiouvilleIntegral_one, integral_Ioc_eq_integral_Ioo.symm,
          intervalIntegral.integral_of_le (le_of_lt hs.1)]
        have hsub_s : s - 0 = s := sub_zero s
        have h1α1 : 1 - α + 1 = 2 - α := by ring
        rw [hsub_s, h1α1, smul_eq_mul]
      have hd_pow : HasDerivAt (fun s : ℝ ↦ (s ^ (1 - α) / Real.Gamma (2 - α)) * φ 0)
          ((t ^ (-α) / Real.Gamma (1 - α)) * φ 0) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ (1 - α)) ((1 - α) * t ^ (1 - α - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht.1))
        have hsc := (hp.div_const (Real.Gamma (2 - α))).mul_const (φ 0)
        convert hsc using 1
        have h2α : 2 - α = (1 - α) + 1 := by ring
        have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
        have hexp : 1 - α - 1 = -α := by ring
        rw [h2α, Real.Gamma_add_one h1α_ne, hexp]
        field_simp [h1α_ne, ne_of_gt (Real.Gamma_pos_of_pos h1α_pos)]
      have hd_int : HasDerivAt (fun s ↦ ∫ ζ in (0 : ℝ)..s, F ζ) (F t) t := by
        have hF_int : IntervalIntegrable F volume 0 t :=
          (hF_cont.mono (Icc_subset_Icc_right (le_of_lt ht.2))).intervalIntegrable_of_Icc
            (le_of_lt ht.1)
        have hF_at : ContinuousAt F t := hF_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
        exact intervalIntegral.integral_hasDerivAt_right hF_int
          ((hF_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hF_at
      have hd_rl : riemannLiouvilleDeriv α 0 x t =
          (t ^ (-α) / Real.Gamma (1 - α)) * φ 0 + F t := by
        rw [riemannLiouvilleDeriv_def]
        exact ((hd_pow.add hd_int).congr_of_eventuallyEq hev_rl).deriv
      linarith

/-- Uniform grid point $t_j = j h$ ($j \in \mathbb{Z}$, step size $h > 0$) from Section 4. -/
def gridPoint (h : ℝ) (j : ℤ) : ℝ :=
  (j : ℝ) * h

/-- Product trapezoidal quadrature weights $a_{j, n+1}$ (`0 ≤ j ≤ n + 1`) from Section 4
(Eq. (18)):
$$a_{j, n+1} = \begin{cases}
  n^{\alpha + 1} - (n - \alpha)(n + 1)^\alpha, & j = 0, \\
  (n - j + 2)^{\alpha + 1} + (n - j)^{\alpha + 1} - 2(n - j + 1)^{\alpha + 1}, & 1 \le j \le n, \\
  1, & j = n + 1.
\end{cases}$$ -/
noncomputable def prodTrapWeight (α : ℝ) (j n : ℕ) : ℝ :=
  if j = 0 then
    (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n + 1 : ℕ) : ℝ) ^ α
  else if j ≤ n then
    ((n - j + 2 : ℕ) : ℝ) ^ (α + 1) + ((n - j : ℕ) : ℝ) ^ (α + 1) -
      2 * ((n - j + 1 : ℕ) : ℝ) ^ (α + 1)
  else if j = n + 1 then
    1
  else
    0

/-- Discrete product trapezoidal numerical scheme from Section 4 (Eq. (18)):
$x_j = \phi(t_j)$ for $j \le 0$, and for $0 \le n < N$,
$$x_{n+1} = \phi(0) + \frac{h^\alpha}{\Gamma(\alpha + 2)}
  \sum_{j=0}^{n+1} a_{j, n+1} f(x_{j - k_1}, x_{j - k_2}).$$ -/
@[expose] def IsProdTrapDiscreteSol (α h : ℝ) (f : ℝ → ℝ → ℝ) (k₁ k₂ N : ℕ)
    (φ : ℝ → ℝ) (x : ℤ → ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 < h ∧
    (∀ j : ℤ, j ≤ 0 → x j = φ (gridPoint h j)) ∧
    ∀ n : ℕ, n < N →
      x ((n + 1 : ℕ) : ℤ) = φ 0 + h ^ α / Real.Gamma (α + 2) *
        ∑ j ∈ Finset.range (n + 2),
          prodTrapWeight α j n * f (x ((j : ℤ) - (k₁ : ℤ))) (x ((j : ℤ) - (k₂ : ℤ)))

private noncomputable def diffPow (α : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) ^ (α + 1) - (k : ℝ) ^ (α + 1)

private lemma sum_diffPow_sub (α : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (diffPow α (k + 1) - diffPow α k) =
      diffPow α m - diffPow α 0 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_mul_diffPow_sub (α : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) * (diffPow α (k + 1) - diffPow α k) =
      ((m + 1 : ℕ) : ℝ) ^ (α + 1) - (1 : ℝ) ^ (α + 1) - (m : ℝ) * diffPow α 0 := by
  induction m with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ k ∈ Finset.range r, ((r + 1 - k : ℕ) : ℝ) * (diffPow α (k + 1) - diffPow α k) =
        (∑ k ∈ Finset.range r, ((r - k : ℕ) : ℝ) * (diffPow α (k + 1) - diffPow α k)) +
          ∑ k ∈ Finset.range r, (diffPow α (k + 1) - diffPow α k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hsub : ((r + 1 - k : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) + 1 := by
        have : r + 1 - k = (r - k) + 1 := by omega
        rw [this]
        push_cast
        ring
      rw [hsub]
      ring
    have hr1 : r + 1 - r = 1 := by omega
    rw [hsplit, ih, sum_diffPow_sub, hr1]
    simp only [Nat.cast_one, one_mul, diffPow]
    push_cast
    ring_nf

private lemma sum_Ico_prodTrapWeight (α : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 (n + 1), prodTrapWeight α j n =
      diffPow α n - diffPow α 0 := by
  have hbij : ∑ j ∈ Finset.Ico 1 (n + 1), prodTrapWeight α j n =
      ∑ k ∈ Finset.range n, (diffPow α (k + 1) - diffPow α k) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      simp only [prodTrapWeight, Nat.ne_of_gt hj.1, ↓reduceIte, show j ≤ n by omega, diffPow]
      have h1 : n - j + 2 = (n - j + 1) + 1 := by omega
      rw [h1]
      ring
  rw [hbij, sum_diffPow_sub]

/-- Zeroth discrete moment identity: for every $\alpha > -1$ and $n \in \mathbb{N}$,
$\sum_{j=0}^{n+1} a_{j, n+1} = (\alpha + 1)(n + 1)^\alpha$. -/
theorem sum_prodTrapWeight {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), prodTrapWeight α j n = (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α := by
  have hsplit : ∑ j ∈ Finset.range (n + 2), prodTrapWeight α j n =
      prodTrapWeight α 0 n +
        (∑ j ∈ Finset.Ico 1 (n + 1), prodTrapWeight α j n) +
        prodTrapWeight α (n + 1) n := by
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ n + 1)]
  rw [hsplit, sum_Ico_prodTrapWeight]
  have hw0 : prodTrapWeight α 0 n = (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n + 1 : ℕ) : ℝ) ^ α := by
    simp [prodTrapWeight]
  have hwn1 : prodTrapWeight α (n + 1) n = 1 := by
    simp [prodTrapWeight]
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hrpow : ((n + 1 : ℕ) : ℝ) ^ (α + 1) = ((n + 1 : ℕ) : ℝ) ^ α * ((n + 1 : ℕ) : ℝ) :=
    Real.rpow_add_one (ne_of_gt hn1_pos) α
  have h0_rpow : (0 : ℝ) ^ (α + 1) = 0 := Real.zero_rpow (by linarith)
  rw [hw0, hwn1]
  simp only [diffPow, Nat.cast_zero, h0_rpow]
  rw [hrpow]
  push_cast
  simp only [Real.one_rpow]
  ring_nf

/-- First discrete moment identity: for every $\alpha > -1$ and $n \in \mathbb{N}$,
$\sum_{j=0}^{n+1} j a_{j, n+1} = (n + 1)^{\alpha + 1}$. -/
theorem sum_mul_prodTrapWeight {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), (j : ℝ) * prodTrapWeight α j n = ((n + 1 : ℕ) : ℝ) ^ (α + 1) := by
  have hsplit : ∑ j ∈ Finset.range (n + 2), (j : ℝ) * prodTrapWeight α j n =
      (0 : ℝ) * prodTrapWeight α 0 n +
        (∑ j ∈ Finset.Ico 1 (n + 1), (j : ℝ) * prodTrapWeight α j n) +
        ((n + 1 : ℕ) : ℝ) * prodTrapWeight α (n + 1) n := by
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ n + 1)]
    simp
  rw [hsplit]
  have hbij : ∑ j ∈ Finset.Ico 1 (n + 1), (j : ℝ) * prodTrapWeight α j n =
      ∑ k ∈ Finset.range n, ((n - k : ℕ) : ℝ) * (diffPow α (k + 1) - diffPow α k) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      simp only [prodTrapWeight, Nat.ne_of_gt hj.1, ↓reduceIte, show j ≤ n by omega, diffPow]
      have h1 : n - j + 2 = (n - j + 1) + 1 := by omega
      have h2 : ((n - (n - j) : ℕ) : ℝ) = (j : ℝ) := by
        have : n - (n - j) = j := by omega
        rw [this]
      rw [h1, h2]
      ring
  have hwn1 : prodTrapWeight α (n + 1) n = 1 := by
    simp [prodTrapWeight]
  have h0_rpow : (0 : ℝ) ^ (α + 1) = 0 := Real.zero_rpow (by linarith)
  rw [hbij, sum_mul_diffPow_sub, hwn1]
  simp only [diffPow, Nat.cast_zero, h0_rpow, zero_mul]
  push_cast
  simp only [Real.one_rpow]
  ring_nf

/-- Exact integration of constant functions by the product trapezoidal rule: for $\alpha > 0$,
$h > 0$, $n \in \mathbb{N}$, and $c \in \mathbb{R}$,
$$\frac{h^\alpha}{\Gamma(\alpha + 2)} \sum_{j=0}^{n+1} a_{j, n+1} c =
  I^\alpha (t \mapsto c)(t_{n+1}).$$ -/
theorem prodTrapQuad_const {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (n : ℕ) (c : ℝ) :
    h ^ α / Real.Gamma (α + 2) * ∑ j ∈ Finset.range (n + 2), prodTrapWeight α j n * c =
      rlIntegral α (fun _ : ℝ ↦ c) (gridPoint h ((n + 1 : ℕ) : ℤ)) := by
  rw [← Finset.sum_mul, sum_prodTrapWeight (by linarith), rlIntegral_def,
    riemannLiouvilleIntegral_const hα (by dsimp [gridPoint]; positivity), smul_eq_mul]
  have hgrid : gridPoint h ((n + 1 : ℕ) : ℤ) - 0 = ((n + 1 : ℕ) : ℝ) * h := by
    simp [gridPoint]
  rw [hgrid, Real.mul_rpow (by positivity) (le_of_lt hh)]
  have hα1 : α + 1 ≠ 0 := by linarith
  have hα2 : α + 2 = (α + 1) + 1 := by ring
  rw [hα2, Real.Gamma_add_one hα1]
  field_simp [hα1, ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1))]

/-- Exact integration of linear functions by the product trapezoidal rule: for $\alpha > 0$,
$h > 0$, $n \in \mathbb{N}$, and $c \in \mathbb{R}$,
$$\frac{h^\alpha}{\Gamma(\alpha + 2)} \sum_{j=0}^{n+1} a_{j, n+1} (c t_j) =
  I^\alpha (t \mapsto c t)(t_{n+1}).$$ -/
theorem prodTrapQuad_linear {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (n : ℕ) (c : ℝ) :
    h ^ α / Real.Gamma (α + 2) *
        ∑ j ∈ Finset.range (n + 2), prodTrapWeight α j n * (c * gridPoint h j) =
      rlIntegral α (fun t : ℝ ↦ c * t) (gridPoint h ((n + 1 : ℕ) : ℤ)) := by
  have hsum : ∑ j ∈ Finset.range (n + 2), prodTrapWeight α j n * (c * gridPoint h j) =
      (c * h) * ∑ j ∈ Finset.range (n + 2), (j : ℝ) * prodTrapWeight α j n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [gridPoint, Int.cast_natCast]
    ring
  rw [hsum, sum_mul_prodTrapWeight (by linarith), rlIntegral_def]
  change h ^ α / Real.Gamma (α + 2) * (c * h * ((n + 1 : ℕ) : ℝ) ^ (α + 1)) =
    riemannLiouvilleIntegral α 0 (c • (id : ℝ → ℝ)) (gridPoint h ((n + 1 : ℕ) : ℤ))
  rw [riemannLiouvilleIntegral_const_smul, ← rlIntegral_def]
  have hgrid : gridPoint h ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℝ) * h := by
    simp [gridPoint]
  have ht_pos : 0 < gridPoint h ((n + 1 : ℕ) : ℤ) := by
    rw [hgrid]
    positivity
  have hpow1 : EqOn (id : ℝ → ℝ) (fun t : ℝ ↦ t ^ (1 : ℝ))
      (Ioo 0 (gridPoint h ((n + 1 : ℕ) : ℤ))) := by
    intro t _
    simp
  rw [rlIntegral_def, riemannLiouvilleIntegral_congr hpow1, ← rlIntegral_def,
    rlIntegral_rpow hα (by norm_num) ht_pos, hgrid]
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11.symm, add_assoc α 1 1, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    Real.mul_rpow (by positivity) (le_of_lt hh),
    Real.rpow_add_one (ne_of_gt hh) α, smul_eq_mul]
  push_cast
  ring

private lemma rpow_succ_sub_lt_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (x + 1) ^ (α + 1) - x ^ (α + 1) < (α + 1) * (x + 1) ^ α := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (α + 1)) (Icc x (x + 1)) :=
    ContinuousOn.rpow_const continuousOn_id (fun t ht ↦ Or.inr (by linarith [ht.1]))
  have hderiv : ∀ t ∈ Ioo x (x + 1),
      HasDerivAt (fun s : ℝ ↦ s ^ (α + 1)) ((α + 1) * t ^ α) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    simpa using Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl ht0)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (α + 1))
    (fun t : ℝ ↦ (α + 1) * t ^ α) (by linarith) hcont hderiv
  have hsub : x + 1 - x = 1 := by ring
  rw [hsub, div_one] at hslope
  rw [← hslope]
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hξ_lt : ξ ^ α < (x + 1) ^ α := Real.rpow_lt_rpow (le_of_lt hξ_pos) hξ.2 hα
  nlinarith

private lemma gt_rpow_succ_sub_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (α + 1) * x ^ α < (x + 1) ^ (α + 1) - x ^ (α + 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (α + 1)) (Icc x (x + 1)) :=
    ContinuousOn.rpow_const continuousOn_id (fun t ht ↦ Or.inr (by linarith [ht.1]))
  have hderiv : ∀ t ∈ Ioo x (x + 1),
      HasDerivAt (fun s : ℝ ↦ s ^ (α + 1)) ((α + 1) * t ^ α) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    simpa using Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl ht0)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (α + 1))
    (fun t : ℝ ↦ (α + 1) * t ^ α) (by linarith) hcont hderiv
  have hsub : x + 1 - x = 1 := by ring
  rw [hsub, div_one] at hslope
  rw [← hslope]
  have hξ_gt : x ^ α < ξ ^ α := Real.rpow_lt_rpow hx hξ.1 hα
  nlinarith

/-- Strict positivity of the product trapezoidal weights: for every $\alpha > 0$,
$n \in \mathbb{N}$, and $0 \le j \le n + 1$, $a_{j, n+1} > 0$. -/
theorem prodTrapWeight_pos {α : ℝ} (hα : 0 < α) {j n : ℕ} (hj : j ≤ n + 1) :
    0 < prodTrapWeight α j n := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [prodTrapWeight, ↓reduceIte]
    have hlt := rpow_succ_sub_lt_of_pos hα (Nat.cast_nonneg n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hrpow := Real.rpow_add_one (ne_of_gt hn1_pos) α
    push_cast at hrpow
    rw [hrpow] at hlt
    push_cast
    linarith
  · by_cases hjn : j ≤ n
    · simp only [prodTrapWeight, hj0, ↓reduceIte, hjn]
      let k : ℕ := n - j
      have h1 : ((n - j + 2 : ℕ) : ℝ) = (k : ℝ) + 1 + 1 := by
        dsimp only [k]; push_cast; ring
      have h2 : ((n - j + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        dsimp only [k]; push_cast; ring
      have h3 : ((n - j : ℕ) : ℝ) = (k : ℝ) := rfl
      rw [h1, h2, h3]
      have hlo := rpow_succ_sub_lt_of_pos hα (Nat.cast_nonneg k)
      have hhi := gt_rpow_succ_sub_of_pos hα (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      linarith
    · have hjn1 : j = n + 1 := by omega
      simp [prodTrapWeight, hjn1]

end Papers.arxiv_1806_07958
