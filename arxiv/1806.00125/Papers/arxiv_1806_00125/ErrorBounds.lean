module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Wei Shi, Cesar A. Uribe,
   Angelia Nedich, Anna Scaglione, "Accelerating Incremental Gradient Optimization with
   Curvature Information", arXiv:1806.00125v2, https://arxiv.org/abs/1806.00125. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_00125.Defs
public import Papers.arxiv_1806_00125.NonlinearRecurrences

/-!
# Gradient Tracking Error Bounds for CIAG and A-CIAG

Delayed optimality-gap bounds on the curvature-aided gradient tracking errors
`ciagGradError` and `aciagGradError` for Curvature-Aided Incremental
Aggregated Gradient (`CIAG`) and Accelerated `CIAG` (`A-CIAG`) optimization on arbitrary real
Hilbert spaces `H`.

All iteration counters use 0-based `ℕ` indexing (`ℓ : ℕ` corresponds to the 1-based index `ℓ + 1`
in `arXiv:1806.00125`). Finite-window maxima over delayed optimality gaps are expressed via
`windowMax` on manifestly nonempty closed intervals, handling `ℓ = 0`, `K = 0`, and
zero-curvature quadratic objectives (`∑ i, L_Hi i = 0`) uniformly.

## Main declarations

* Exact vanishing at initial step, zero delay, and zero Hessian Lipschitz sum:
  `ciagGradError_zero_step`, `aciagGradError_zero_step`,
  `ciagGradError_of_zero_delay`, `aciagGradError_of_zero_delay`,
  `ciagGradError_eq_zero_of_sum_eq_zero`,
  `norm_ciagGradError_eq_zero_of_sum_eq_zero`,
  `aciagGradError_eq_zero_of_sum_eq_zero`,
  `norm_aciagGradError_eq_zero_of_sum_eq_zero`.
* `CIAG` gradient tracking error bounds:
  `norm_ciagGradError_le_two_mul_windowMax`,
  `norm_ciagGradError_le_sum_Ico`,
  `norm_ciagGradError_le_iterGap_of_gradient_eq_zero`,
  `norm_ciagGradError_le_iterGap`,
  `norm_ciagGradError_le_iterGap_of_pos`,
  `norm_ciagGradError_le_iterGap_widened`,
  `norm_ciagGradError_sq_le_iterGap`,
  `norm_ciagGradError_sq_le_iterGap_widened`.
* `A-CIAG` extrapolation displacement and `K`-free gradient error bounds:
  `norm_aciagIter_sub_aciagExtrap_sq_le_mul_funcGap`,
  `norm_aciagIter_sub_aciagExtrap_sq_le_funcGap`,
  `norm_aciagGradError_le_eight_mul_windowMax`,
  `norm_aciagGradError_le_forty_mul_windowMax`.
* `A-CIAG` delayed gradient tracking error bounds:
  `norm_aciagGradError_le_sum_Ico`,
  `norm_aciagGradError_le_funcGap`,
  `norm_aciagGradError_le_funcGap_widened`,
  `norm_aciagGradError_sq_le_funcGap`,
  `norm_aciagGradError_sq_le_funcGap_widened`.

## Source correspondence

Read against `ciag_journal_Final.tex` (`arXiv:1806.00125v2`), with 0-based `ℓ : ℕ` corresponding
to 1-based `ℓ + 1`:

* Section 4 quadratic-component remark (`L_H = 0`) and `ℓ = 0` / `K = 0` boundary identities:
  `ciagGradError_zero_step`, `aciagGradError_zero_step`,
  `ciagGradError_of_zero_delay`, `aciagGradError_of_zero_delay`,
  `ciagGradError_eq_zero_of_sum_eq_zero`,
  `norm_ciagGradError_eq_zero_of_sum_eq_zero`,
  `aciagGradError_eq_zero_of_sum_eq_zero`,
  `norm_aciagGradError_eq_zero_of_sum_eq_zero`.
* Proposition 3, Eq. (42), Appendix A, Eq. (59), and Eq. (63):
  `norm_ciagGradError_le_two_mul_windowMax`,
  `norm_ciagGradError_le_sum_Ico`,
  `norm_ciagGradError_le_iterGap_of_gradient_eq_zero`,
  `norm_ciagGradError_le_iterGap`,
  `norm_ciagGradError_le_iterGap_of_pos`,
  `norm_ciagGradError_le_iterGap_widened`,
  `norm_ciagGradError_sq_le_iterGap`,
  `norm_ciagGradError_sq_le_iterGap_widened`.
* Proposition 4, Eq. (43), Appendix E (Eqs. (86)–(88), Eq. (90), Eq. (92)), and Appendix F
  (Eq. (93) and extrapolation-step bound):
  `norm_aciagIter_sub_aciagExtrap_sq_le_mul_funcGap`,
  `norm_aciagIter_sub_aciagExtrap_sq_le_funcGap`,
  `norm_aciagGradError_le_eight_mul_windowMax`,
  `norm_aciagGradError_le_forty_mul_windowMax`,
  `norm_aciagGradError_le_sum_Ico`,
  `norm_aciagGradError_le_funcGap`,
  `norm_aciagGradError_le_funcGap_widened`,
  `norm_aciagGradError_sq_le_funcGap`,
  `norm_aciagGradError_sq_le_funcGap_widened`.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_1806_00125

/-! ### 1. Private norm, telescoping, and discrete-window helpers -/

private lemma norm_sub_sq_le_two_mul_add_sq {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  nlinarith [norm_sub_le u v, norm_nonneg (u - v), norm_nonneg u, norm_nonneg v,
    sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_add_sq_le_two_mul_add_sq {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simpa only [sub_neg_eq_add, norm_neg] using norm_sub_sq_le_two_mul_add_sq u (-v)

private lemma norm_sub_sq_le_two_mul_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E]
    (u v x : E) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u - x‖ ^ 2 + ‖v - x‖ ^ 2) := by
  simpa only [sub_sub_sub_cancel_right] using norm_sub_sq_le_two_mul_add_sq (u - x) (v - x)

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have htr : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
  nlinarith [htr, norm_nonneg (u + v + w), norm_nonneg u, norm_nonneg v, norm_nonneg w,
    sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

private lemma norm_smul_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v : E) :
    ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma sq_sum_Ico_le (g : ℕ → ℝ) {t ℓ : ℕ} (ht : t ≤ ℓ) :
    (∑ j ∈ Finset.Ico t ℓ, g j) ^ 2 ≤ ((ℓ - t : ℕ) : ℝ) * ∑ j ∈ Finset.Ico t ℓ, g j ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : t ≤ t + d := Nat.le_add_right t d
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hle, Finset.sum_Ico_succ_top hle, Nat.cast_succ]
    set S := ∑ j ∈ Finset.Ico t (t + d), g j
    set Q := ∑ j ∈ Finset.Ico t (t + d), g j ^ 2
    set x := g (t + d)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [S, Q]
    · have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hident :
          (d : ℝ) * (((d : ℝ) + 1) * (Q + x ^ 2) - (S + x) ^ 2) =
            ((d : ℝ) + 1) * ((d : ℝ) * Q - S ^ 2) + (S - (d : ℝ) * x) ^ 2 := by ring
      nlinarith [sq_nonneg (S - (d : ℝ) * x)]

private lemma sq_sum_Ico_sub_le {K ℓ : ℕ} (g : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico (ℓ - K) ℓ, g j) ^ 2 ≤ (K : ℝ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ, g j ^ 2 := by
  refine (sq_sum_Ico_le g (Nat.sub_le ℓ K)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sub_eq_sum_Ico {E : Type*} [AddCommGroup E] (y : ℕ → E) {t ℓ : ℕ} (ht : t ≤ ℓ) :
    y ℓ - y t = ∑ j ∈ Finset.Ico t ℓ, (y (j + 1) - y j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right t d), ← ih]
    abel

private lemma norm_sub_sq_le_mul_sum_Ico {E : Type*} [SeminormedAddCommGroup E] (y : ℕ → E)
    {t ℓ : ℕ} (ht : t ≤ ℓ) :
    ‖y ℓ - y t‖ ^ 2 ≤ ((ℓ - t : ℕ) : ℝ) * ∑ j ∈ Finset.Ico t ℓ, ‖y (j + 1) - y j‖ ^ 2 := by
  have hnorm : ‖y ℓ - y t‖ ≤ ∑ j ∈ Finset.Ico t ℓ, ‖y (j + 1) - y j‖ := by
    rw [sub_eq_sum_Ico y ht]
    exact norm_sum_le _ _
  have hsq : ‖y ℓ - y t‖ ^ 2 ≤ (∑ j ∈ Finset.Ico t ℓ, ‖y (j + 1) - y j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact hsq.trans (sq_sum_Ico_le (fun j ↦ ‖y (j + 1) - y j‖) ht)

private lemma sum_lipschitz_delay_sq_le {E : Type*} [SeminormedAddCommGroup E] {m K : ℕ}
    {L_Hi : Fin m → ℝ} {τ : ℕ → Fin m → ℕ} (hL0 : ∀ i : Fin m, 0 ≤ L_Hi i)
    (hτ : IsBoundedDelay K τ) (y : ℕ → E) (ℓ : ℕ) :
    ∑ i : Fin m, L_Hi i / 2 * ‖y ℓ - y (τ ℓ i)‖ ^ 2 ≤
      (K : ℝ) * (∑ i : Fin m, L_Hi i) / 2 *
        ∑ j ∈ Finset.Ico (ℓ - K) ℓ, ‖y (j + 1) - y j‖ ^ 2 := by
  set S := ∑ j ∈ Finset.Ico (ℓ - K) ℓ, ‖y (j + 1) - y j‖ ^ 2
  have hterm : ∀ i : Fin m,
      L_Hi i / 2 * ‖y ℓ - y (τ ℓ i)‖ ^ 2 ≤ L_Hi i / 2 * ((K : ℝ) * S) := fun i ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hL0 i) zero_le_two)
    have htel := norm_sub_sq_le_mul_sum_Ico y (hτ.le ℓ i)
    have hsub : ∑ j ∈ Finset.Ico (τ ℓ i) ℓ, ‖y (j + 1) - y j‖ ^ 2 ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (hτ.sub_le ℓ i))
        fun _ _ _ ↦ sq_nonneg _
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (τ ℓ i) ℓ, ‖y (j + 1) - y j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact htel.trans
      (mul_le_mul (Nat.cast_le.mpr (hτ.dist_le ℓ i)) hsub hsum_nn (Nat.cast_nonneg K))
  calc
    ∑ i : Fin m, L_Hi i / 2 * ‖y ℓ - y (τ ℓ i)‖ ^ 2
      ≤ ∑ i : Fin m, L_Hi i / 2 * ((K : ℝ) * S) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin m, L_Hi i / 2) * ((K : ℝ) * S) := (Finset.sum_mul _ _ _).symm
    _ = (K : ℝ) * (∑ i : Fin m, L_Hi i) / 2 * S := by
      rw [← Finset.sum_div]
      ring

private lemma sum_Ico_le_mul_of_nonneg {K ℓ : ℕ} {g : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ j ∈ Finset.Ico (ℓ - K) ℓ, g j ≤ B) :
    ∑ j ∈ Finset.Ico (ℓ - K) ℓ, g j ≤ (K : ℝ) * B := by
  calc
    ∑ j ∈ Finset.Ico (ℓ - K) ℓ, g j
      ≤ ∑ _j ∈ Finset.Ico (ℓ - K) ℓ, B := Finset.sum_le_sum hg
    _ = ((Finset.Ico (ℓ - K) ℓ).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * B := by
      refine mul_le_mul_of_nonneg_right ?_ hB
      rw [Nat.card_Ico]
      exact Nat.cast_le.mpr (by omega)

private lemma windowMax_subset {R : ℕ → ℝ} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    windowMax R lo₁ hi₁ h₁ ≤ windowMax R lo₂ hi₂ h₂ := by
  rw [windowMax_le_iff h₁]
  intro q hq₁ hq₂
  exact le_windowMax h₂ ⟨hlo.trans hq₁, hq₂.trans hhi⟩

private lemma sq_windowMax_eq {R : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi)
    (hR : ∀ q, lo ≤ q → q ≤ hi → 0 ≤ R q) :
    windowMax R lo hi h ^ 2 = windowMax (fun q ↦ R q ^ 2) lo hi h := by
  simpa only [Real.rpow_two] using rpow_windowMax_eq h hR (by norm_num : (0 : ℝ) ≤ 2)

private lemma sq_windowMax_sq_eq (R : ℕ → ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    windowMax (fun q ↦ R q ^ 2) lo hi h ^ 2 = windowMax (fun q ↦ R q ^ 4) lo hi h := by
  rw [sq_windowMax_eq h (fun q _ _ ↦ sq_nonneg (R q))]
  exact windowMax_congr h h rfl rfl fun q _ _ ↦ by ring

/-! ### 2. Vanishing of gradient tracking error at initial step, zero delay, and zero curvature -/

section ZeroError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At initial step `0`, the `CIAG` gradient tracking error vanishes whenever all component
functions are differentiable at `θ₀`. -/
theorem ciagGradError_zero_step {m : ℕ} {f : Fin m → H → ℝ} {θ₀ : H}
    (hf : ∀ i : Fin m, DifferentiableAt ℝ (f i) θ₀) (τ : ℕ → Fin m → ℕ) (γ : ℝ) :
    ciagGradError f τ γ θ₀ 0 = 0 := by
  rw [ciagGradError_def, ciagGrad_zero, ciagIter_zero, gradient_finiteSumObj hf, sub_self]

/-- At initial step `0`, the `A-CIAG` gradient tracking error vanishes whenever all component
functions are differentiable at `θ₀`. -/
theorem aciagGradError_zero_step {m : ℕ} {f : Fin m → H → ℝ} {θ₀ : H}
    (hf : ∀ i : Fin m, DifferentiableAt ℝ (f i) θ₀) (τ : ℕ → Fin m → ℕ) (γ α : ℝ) :
    aciagGradError f τ γ α θ₀ 0 = 0 := by
  rw [aciagGradError_def, aciagGrad_zero, aciagExtrap_zero, gradient_finiteSumObj hf, sub_self]

/-- Under zero delay (`IsBoundedDelay 0 τ`), the `CIAG` gradient tracking error at step `ℓ`
vanishes whenever all components are differentiable at `ciagIter f τ γ θ₀ ℓ`. -/
theorem ciagGradError_of_zero_delay {m : ℕ} {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hτ : IsBoundedDelay 0 τ) {γ : ℝ} {θ₀ : H} {ℓ : ℕ}
    (hf : ∀ i : Fin m, DifferentiableAt ℝ (f i) (ciagIter f τ γ θ₀ ℓ)) :
    ciagGradError f τ γ θ₀ ℓ = 0 := by
  have hmem : (fun i : Fin m ↦ ciagIter f τ γ θ₀ (τ ℓ i)) = fun _ ↦ ciagIter f τ γ θ₀ ℓ := by
    ext i
    have hle := hτ.le ℓ i
    have hge := hτ.sub_le ℓ i
    congr 1
    omega
  rw [ciagGradError_def, ciagGrad_eq_of_isBoundedDelay hτ, hmem, curvatureGradSurrogate_const_mem,
    gradient_finiteSumObj hf, sub_self]

/-- Under zero delay (`IsBoundedDelay 0 τ`), the `A-CIAG` gradient tracking error at step `ℓ`
vanishes whenever all components are differentiable at `aciagExtrap f τ γ α θ₀ ℓ`. -/
theorem aciagGradError_of_zero_delay {m : ℕ} {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hτ : IsBoundedDelay 0 τ) {γ α : ℝ} {θ₀ : H} {ℓ : ℕ}
    (hf : ∀ i : Fin m, DifferentiableAt ℝ (f i) (aciagExtrap f τ γ α θ₀ ℓ)) :
    aciagGradError f τ γ α θ₀ ℓ = 0 := by
  have hmem :
      (fun i : Fin m ↦ aciagExtrap f τ γ α θ₀ (τ ℓ i)) = fun _ ↦ aciagExtrap f τ γ α θ₀ ℓ := by
    ext i
    have hle := hτ.le ℓ i
    have hge := hτ.sub_le ℓ i
    congr 1
    omega
  rw [aciagGradError_def, aciagGrad_eq_of_isBoundedDelay hτ, hmem,
    curvatureGradSurrogate_const_mem, gradient_finiteSumObj hf, sub_self]

/-- When each component has `L_Hi i`-Lipschitz Hessian with `∑ i, L_Hi i = 0` (quadratic
components), the `CIAG` gradient tracking error vanishes identically under bounded delay. -/
theorem ciagGradError_eq_zero_of_sum_eq_zero {m K : ℕ} {L_Hi : Fin m → ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hτ : IsBoundedDelay K τ) (hsum : ∑ i : Fin m, L_Hi i = 0) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    ciagGradError f τ γ θ₀ ℓ = 0 := by
  have hzero : ∀ i : Fin m, L_Hi i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hH j).nonneg).1 hsum i (Finset.mem_univ i)
  have hle := norm_ciagGradError_le hH hτ γ θ₀ ℓ
  simp only [hzero, zero_div, zero_mul, Finset.sum_const_zero, norm_le_zero_iff] at hle
  exact hle

/-- Norm form of `ciagGradError_eq_zero_of_sum_eq_zero`. -/
theorem norm_ciagGradError_eq_zero_of_sum_eq_zero {m K : ℕ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (hτ : IsBoundedDelay K τ)
    (hsum : ∑ i : Fin m, L_Hi i = 0) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    ‖ciagGradError f τ γ θ₀ ℓ‖ = 0 := by
  rw [ciagGradError_eq_zero_of_sum_eq_zero hH hτ hsum γ θ₀ ℓ, norm_zero]

/-- When each component has `L_Hi i`-Lipschitz Hessian with `∑ i, L_Hi i = 0` (quadratic
components), the `A-CIAG` gradient tracking error vanishes identically under bounded delay. -/
theorem aciagGradError_eq_zero_of_sum_eq_zero {m K : ℕ} {L_Hi : Fin m → ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hτ : IsBoundedDelay K τ) (hsum : ∑ i : Fin m, L_Hi i = 0) (γ α : ℝ) (θ₀ : H) (ℓ : ℕ) :
    aciagGradError f τ γ α θ₀ ℓ = 0 := by
  have hzero : ∀ i : Fin m, L_Hi i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hH j).nonneg).1 hsum i (Finset.mem_univ i)
  have hle := norm_aciagGradError_le hH hτ γ α θ₀ ℓ
  simp only [hzero, zero_div, zero_mul, Finset.sum_const_zero, norm_le_zero_iff] at hle
  exact hle

/-- Norm form of `aciagGradError_eq_zero_of_sum_eq_zero`. -/
theorem norm_aciagGradError_eq_zero_of_sum_eq_zero {m K : ℕ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (hτ : IsBoundedDelay K τ)
    (hsum : ∑ i : Fin m, L_Hi i = 0) (γ α : ℝ) (θ₀ : H) (ℓ : ℕ) :
    ‖aciagGradError f τ γ α θ₀ ℓ‖ = 0 := by
  rw [aciagGradError_eq_zero_of_sum_eq_zero hH hτ hsum γ α θ₀ ℓ, norm_zero]

end ZeroError

/-! ### 3. CIAG gradient tracking error bounds -/

section CIAGErrorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Direct `K`-free quadratic bound on `‖ciagGradError‖` in terms of the delayed squared-distance
window maximum `windowMax (ciagIterGap f τ γ θ₀ θStar) (ℓ - K) ℓ` relative to any reference point
`θStar : H`. -/
theorem norm_ciagGradError_le_two_mul_windowMax {m K : ℕ} {L_Hi : Fin m → ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ)
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ : ℝ) (θ₀ θStar : H)
    (ℓ : ℕ) :
    ‖ciagGradError f τ γ θ₀ ℓ‖ ≤
      2 * (∑ i : Fin m, L_Hi i) * windowMax (ciagIterGap f τ γ θ₀ θStar) (ℓ - K) ℓ := by
  set V := ciagIterGap f τ γ θ₀ θStar
  set W := windowMax V (ℓ - K) ℓ
  have hle0 := norm_ciagGradError_le hH hτ γ θ₀ ℓ
  have hterm : ∀ i : Fin m,
      L_Hi i / 2 * ‖ciagIter f τ γ θ₀ ℓ - ciagIter f τ γ θ₀ (τ ℓ i)‖ ^ 2 ≤
        L_Hi i * (2 * W) := fun i ↦ by
    have hdist :
        ‖ciagIter f τ γ θ₀ ℓ - ciagIter f τ γ θ₀ (τ ℓ i)‖ ^ 2 ≤ 2 * (V ℓ + V (τ ℓ i)) := by
      dsimp only [V]
      rw [ciagIterGap_def, ciagIterGap_def]
      exact norm_sub_sq_le_two_mul_norm_sub_sq
        (ciagIter f τ γ θ₀ ℓ) (ciagIter f τ γ θ₀ (τ ℓ i)) θStar
    have hVℓ : V ℓ ≤ W := le_windowMax (Nat.sub_le ℓ K) ⟨Nat.sub_le ℓ K, le_rfl⟩
    have hVτ : V (τ ℓ i) ≤ W := le_windowMax (Nat.sub_le ℓ K) ⟨hτ.sub_le ℓ i, hτ.le ℓ i⟩
    have hL0 : 0 ≤ L_Hi i := (hH i).nonneg
    nlinarith
  calc
    ‖ciagGradError f τ γ θ₀ ℓ‖
      ≤ ∑ i : Fin m, L_Hi i * (2 * W) :=
        hle0.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = (∑ i : Fin m, L_Hi i) * (2 * W) := (Finset.sum_mul _ _ _).symm
    _ = 2 * (∑ i : Fin m, L_Hi i) * W := by ring

/-- Telescoping step-difference bound on `‖ciagGradError‖` over the delayed window
`Finset.Ico (ℓ - K) ℓ` in terms of past squared gradient errors and full gradient norms. -/
theorem norm_ciagGradError_le_sum_Ico {m K : ℕ} {L_Hi : Fin m → ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ)
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    ‖ciagGradError f τ γ θ₀ ℓ‖ ≤
      γ ^ 2 * (K : ℝ) * (∑ i : Fin m, L_Hi i) *
        ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
          (‖ciagGradError f τ γ θ₀ j‖ ^ 2 +
            ‖gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j)‖ ^ 2) := by
  set L_H := ∑ i : Fin m, L_Hi i
  have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  have h1 := (norm_ciagGradError_le hH hτ γ θ₀ ℓ).trans
    (sum_lipschitz_delay_sq_le (fun i ↦ (hH i).nonneg) hτ (ciagIter f τ γ θ₀) ℓ)
  have hstep : ∀ j : ℕ,
      ‖ciagIter f τ γ θ₀ (j + 1) - ciagIter f τ γ θ₀ j‖ ^ 2 ≤
        2 * γ ^ 2 *
          (‖ciagGradError f τ γ θ₀ j‖ ^ 2 +
            ‖gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j)‖ ^ 2) := fun j ↦ by
    have hdiff :
        ciagIter f τ γ θ₀ (j + 1) - ciagIter f τ γ θ₀ j =
          -(γ • (ciagGradError f τ γ θ₀ j +
            gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j))) := by
      rw [ciagIter_succ_eq_sub_grad_add_err, smul_add, smul_add]
      abel
    rw [hdiff, norm_neg, norm_smul_sq]
    have h2 := norm_add_sq_le_two_mul_add_sq (ciagGradError f τ γ θ₀ j)
      (gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j))
    nlinarith [sq_nonneg γ]
  calc
    ‖ciagGradError f τ γ θ₀ ℓ‖
      ≤ (K : ℝ) * L_H / 2 *
          ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            2 * γ ^ 2 *
              (‖ciagGradError f τ γ θ₀ j‖ ^ 2 +
                ‖gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j)‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hstep j) (by positivity))
    _ = γ ^ 2 * (K : ℝ) * L_H *
          ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            (‖ciagGradError f τ γ θ₀ j‖ ^ 2 +
              ‖gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j)‖ ^ 2) := by
        rw [← Finset.mul_sum]
        ring

/-- Delayed squared-distance bound on `‖ciagGradError‖` relative to any stationary point `θStar`
(`gradient (finiteSumObj f) θStar = 0`) under bounded delay, `L`-smoothness of `finiteSumObj f`,
and `L_Hi i`-Lipschitz component Hessians. -/
theorem norm_ciagGradError_le_iterGap_of_gradient_eq_zero {m K : ℕ} {L : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ)
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) {θStar : H}
    (hθStar : gradient (finiteSumObj f) θStar = 0) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    ‖ciagGradError f τ γ θ₀ ℓ‖ ≤
      γ ^ 2 * (K : ℝ) ^ 2 * (∑ i : Fin m, L_Hi i) *
        (L ^ 2 * windowMax (ciagIterGap f τ γ θ₀ θStar) (min (ℓ - K) (ℓ - 1)) (ℓ - 1) +
          4 * (∑ i : Fin m, L_Hi i) ^ 2 *
            windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2)
              (min (ℓ - 2 * K) (ℓ - 1)) (ℓ - 1)) := by
  set L_H := ∑ i : Fin m, L_Hi i
  set V := ciagIterGap f τ γ θ₀ θStar
  set W₁ := windowMax V (min (ℓ - K) (ℓ - 1)) (ℓ - 1)
  set W₂ := windowMax (fun q ↦ V q ^ 2) (min (ℓ - 2 * K) (ℓ - 1)) (ℓ - 1)
  set B := L ^ 2 * W₁ + 4 * L_H ^ 2 * W₂
  have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  have hL0 : 0 ≤ L := hsmooth.nonneg
  have hW₁0 : 0 ≤ W₁ := windowMax_nonneg _ (ciagIterGap_nonneg f τ γ θ₀ θStar (ℓ - 1))
  have hW₂0 : 0 ≤ W₂ := windowMax_nonneg _ (sq_nonneg _)
  have hB0 : 0 ≤ B := by positivity
  have hsum_bound :
      ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
          (‖ciagGradError f τ γ θ₀ j‖ ^ 2 +
            ‖gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j)‖ ^ 2) ≤
        (K : ℝ) * B := by
    refine sum_Ico_le_mul_of_nonneg hB0 fun j hj ↦ ?_
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.1 hj
    have herr_j : ‖ciagGradError f τ γ θ₀ j‖ ≤ 2 * L_H * windowMax V (j - K) j :=
      norm_ciagGradError_le_two_mul_windowMax hτ hH γ θ₀ θStar j
    have herr_sq : ‖ciagGradError f τ γ θ₀ j‖ ^ 2 ≤ 4 * L_H ^ 2 * W₂ := by
      have hwm_nn : 0 ≤ windowMax V (j - K) j :=
        windowMax_nonneg (Nat.sub_le j K) (ciagIterGap_nonneg f τ γ θ₀ θStar j)
      have hsq1 : ‖ciagGradError f τ γ θ₀ j‖ ^ 2 ≤ (2 * L_H * windowMax V (j - K) j) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) herr_j 2
      have hsq2 : windowMax V (j - K) j ^ 2 ≤ W₂ := by
        rw [sq_windowMax_eq (Nat.sub_le j K) (fun q _ _ ↦ ciagIterGap_nonneg f τ γ θ₀ θStar q)]
        exact windowMax_subset (Nat.sub_le j K) (Nat.min_le_right _ _) (by omega) (by omega)
      calc
        ‖ciagGradError f τ γ θ₀ j‖ ^ 2
          ≤ 4 * L_H ^ 2 * windowMax V (j - K) j ^ 2 := by linarith
        _ ≤ 4 * L_H ^ 2 * W₂ := mul_le_mul_of_nonneg_left hsq2 (by positivity)
    have hgrad_sq : ‖gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j)‖ ^ 2 ≤ L ^ 2 * W₁ := by
      have hlip :
          ‖gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j)‖ ≤
            L * ‖ciagIter f τ γ θ₀ j - θStar‖ := by
        simpa only [hθStar, sub_zero] using hsmooth.lipschitz (ciagIter f τ γ θ₀ j) θStar
      have hsq1 :
          ‖gradient (finiteSumObj f) (ciagIter f τ γ θ₀ j)‖ ^ 2 ≤ L ^ 2 * V j := by
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        dsimp only [V]
        rw [ciagIterGap_def, ← mul_pow]
        exact hpow
      have hVj : V j ≤ W₁ :=
        le_windowMax (Nat.min_le_right _ _) ⟨by omega, by omega⟩
      exact hsq1.trans (mul_le_mul_of_nonneg_left hVj (sq_nonneg L))
    dsimp only [B]
    linarith
  calc
    ‖ciagGradError f τ γ θ₀ ℓ‖
      ≤ γ ^ 2 * (K : ℝ) * L_H * ((K : ℝ) * B) :=
        (norm_ciagGradError_le_sum_Ico hτ hH γ θ₀ ℓ).trans
          (mul_le_mul_of_nonneg_left hsum_bound (by positivity))
    _ = γ ^ 2 * (K : ℝ) ^ 2 * L_H * B := by ring

/-- Delayed optimality-gap bound on the `CIAG` gradient tracking error at step `ℓ` relative to
`optMinimizer (finiteSumObj f)` under bounded staleness, `μ`-strong convexity, `L`-smoothness, and
`L_Hi i`-Lipschitz component Hessians, valid for all `ℓ, K : ℕ`. -/
theorem norm_ciagGradError_le_iterGap {m K : ℕ} {μ L : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖ciagGradError f τ γ θ₀ ℓ‖ ≤
      γ ^ 2 * (K : ℝ) ^ 2 * L_H *
        (L ^ 2 * windowMax (ciagIterGap f τ γ θ₀ θStar) (min (ℓ - K) (ℓ - 1)) (ℓ - 1) +
          4 * L_H ^ 2 *
            windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2)
              (min (ℓ - 2 * K) (ℓ - 1)) (ℓ - 1)) :=
  norm_ciagGradError_le_iterGap_of_gradient_eq_zero hτ hsmooth hH
    (gradient_optMinimizer_eq_zero hμ hL hconv hsmooth) γ θ₀ ℓ

/-- Specialization of `norm_ciagGradError_le_iterGap` to positive delay bound `1 ≤ K`,
where `ℓ - K ≤ ℓ - 1` and `ℓ - 2 * K ≤ ℓ - 1` hold for every `ℓ : ℕ` without `min`. -/
theorem norm_ciagGradError_le_iterGap_of_pos {m K : ℕ} {μ L : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hK : 1 ≤ K) (hτ : IsBoundedDelay K τ)
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖ciagGradError f τ γ θ₀ ℓ‖ ≤
      γ ^ 2 * (K : ℝ) ^ 2 * L_H *
        (L ^ 2 * windowMax (ciagIterGap f τ γ θ₀ θStar) (ℓ - K) (ℓ - 1) (by omega) +
          4 * L_H ^ 2 *
            windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2)
              (ℓ - 2 * K) (ℓ - 1) (by omega)) := by
  intro L_H θStar
  have hlo₁ : ℓ - K ≤ ℓ - 1 := by omega
  have hlo₂ : ℓ - 2 * K ≤ ℓ - 1 := by omega
  have hbase :
      ‖ciagGradError f τ γ θ₀ ℓ‖ ≤
        γ ^ 2 * (K : ℝ) ^ 2 * L_H *
          (L ^ 2 * windowMax (ciagIterGap f τ γ θ₀ θStar) (min (ℓ - K) (ℓ - 1)) (ℓ - 1) +
            4 * L_H ^ 2 *
              windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2)
                (min (ℓ - 2 * K) (ℓ - 1)) (ℓ - 1)) :=
    norm_ciagGradError_le_iterGap hτ hμ hL hconv hsmooth hH γ θ₀ ℓ
  rwa [windowMax_min_left _ hlo₁, windowMax_min_left _ hlo₂] at hbase

/-- Widened-window form of `norm_ciagGradError_le_iterGap` over `[ℓ - K, ℓ]` and
`[ℓ - 2 * K, ℓ]`, valid for all `ℓ, K : ℕ` without `min`. -/
theorem norm_ciagGradError_le_iterGap_widened {m K : ℕ} {μ L : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖ciagGradError f τ γ θ₀ ℓ‖ ≤
      γ ^ 2 * (K : ℝ) ^ 2 * L_H *
        (L ^ 2 * windowMax (ciagIterGap f τ γ θ₀ θStar) (ℓ - K) ℓ +
          4 * L_H ^ 2 *
            windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2) (ℓ - 2 * K) ℓ) := by
  intro L_H θStar
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have herr0 : ciagGradError f τ γ θ₀ ℓ = 0 :=
      ciagGradError_of_zero_delay hτ fun i ↦ (hH i).differentiable _
    simp [herr0]
  · have hpos := norm_ciagGradError_le_iterGap_of_pos hK hτ hμ hL hconv hsmooth hH γ θ₀ ℓ
    have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
    have hsub₁ :
        windowMax (ciagIterGap f τ γ θ₀ θStar) (ℓ - K) (ℓ - 1) (by omega) ≤
          windowMax (ciagIterGap f τ γ θ₀ θStar) (ℓ - K) ℓ :=
      windowMax_subset _ _ le_rfl (Nat.sub_le ℓ 1)
    have hsub₂ :
        windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2) (ℓ - 2 * K) (ℓ - 1) (by omega) ≤
          windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2) (ℓ - 2 * K) ℓ :=
      windowMax_subset _ _ le_rfl (Nat.sub_le ℓ 1)
    refine hpos.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · exact mul_le_mul_of_nonneg_left hsub₁ (sq_nonneg L)
    · exact mul_le_mul_of_nonneg_left hsub₂ (by positivity)

private lemma sq_ciag_bound_priv {x γ L L_H : ℝ} {K lo₁ lo₂ hi : ℕ} {V : ℕ → ℝ}
    (hx : 0 ≤ x) (h₁ : lo₁ ≤ hi) (h₂ : lo₂ ≤ hi) (hV : ∀ q, 0 ≤ V q)
    (hbase : x ≤ γ ^ 2 * (K : ℝ) ^ 2 * L_H *
      (L ^ 2 * windowMax V lo₁ hi h₁ + 4 * L_H ^ 2 * windowMax (fun q ↦ V q ^ 2) lo₂ hi h₂)) :
    x ^ 2 ≤ 2 * γ ^ 4 * (K : ℝ) ^ 4 * L_H ^ 2 *
      (L ^ 4 * windowMax (fun q ↦ V q ^ 2) lo₁ hi h₁ +
        16 * L_H ^ 4 * windowMax (fun q ↦ V q ^ 4) lo₂ hi h₂) := by
  set W₁ := windowMax V lo₁ hi h₁
  set W₂ := windowMax (fun q ↦ V q ^ 2) lo₂ hi h₂
  have hsq1 : x ^ 2 ≤ (γ ^ 2 * (K : ℝ) ^ 2 * L_H * (L ^ 2 * W₁ + 4 * L_H ^ 2 * W₂)) ^ 2 :=
    pow_le_pow_left₀ hx hbase 2
  have htwo : (L ^ 2 * W₁ + 4 * L_H ^ 2 * W₂) ^ 2 ≤ 2 * (L ^ 4 * W₁ ^ 2 + 16 * L_H ^ 4 * W₂ ^ 2) :=
    by nlinarith [sq_nonneg (L ^ 2 * W₁ - 4 * L_H ^ 2 * W₂)]
  calc
    x ^ 2
      ≤ (γ ^ 2 * (K : ℝ) ^ 2 * L_H) ^ 2 * (L ^ 2 * W₁ + 4 * L_H ^ 2 * W₂) ^ 2 := by
        linarith [show (γ ^ 2 * (K : ℝ) ^ 2 * L_H * (L ^ 2 * W₁ + 4 * L_H ^ 2 * W₂)) ^ 2 =
          (γ ^ 2 * (K : ℝ) ^ 2 * L_H) ^ 2 * (L ^ 2 * W₁ + 4 * L_H ^ 2 * W₂) ^ 2 by ring]
    _ ≤ (γ ^ 2 * (K : ℝ) ^ 2 * L_H) ^ 2 * (2 * (L ^ 4 * W₁ ^ 2 + 16 * L_H ^ 4 * W₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left htwo (sq_nonneg _)
    _ = 2 * γ ^ 4 * (K : ℝ) ^ 4 * L_H ^ 2 *
          (L ^ 4 * windowMax (fun q ↦ V q ^ 2) lo₁ hi h₁ +
            16 * L_H ^ 4 * windowMax (fun q ↦ V q ^ 4) lo₂ hi h₂) := by
        rw [sq_windowMax_eq h₁ fun q _ _ ↦ hV q, sq_windowMax_sq_eq V h₂]
        ring

/-- Squared `CIAG` gradient tracking error bound obtained by squaring
`norm_ciagGradError_le_iterGap`. -/
theorem norm_ciagGradError_sq_le_iterGap {m K : ℕ} {μ L : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖ciagGradError f τ γ θ₀ ℓ‖ ^ 2 ≤
      2 * γ ^ 4 * (K : ℝ) ^ 4 * L_H ^ 2 *
        (L ^ 4 *
            windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2)
              (min (ℓ - K) (ℓ - 1)) (ℓ - 1) +
          16 * L_H ^ 4 *
            windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 4)
              (min (ℓ - 2 * K) (ℓ - 1)) (ℓ - 1)) :=
  sq_ciag_bound_priv (norm_nonneg _) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    (ciagIterGap_nonneg f τ γ θ₀ _) (norm_ciagGradError_le_iterGap hτ hμ hL hconv hsmooth hH γ θ₀ ℓ)

/-- Widened-window squared `CIAG` gradient tracking error bound over `[ℓ - K, ℓ]` and
`[ℓ - 2 * K, ℓ]`, valid for all `ℓ, K : ℕ` without `min`. -/
theorem norm_ciagGradError_sq_le_iterGap_widened {m K : ℕ} {μ L : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖ciagGradError f τ γ θ₀ ℓ‖ ^ 2 ≤
      2 * γ ^ 4 * (K : ℝ) ^ 4 * L_H ^ 2 *
        (L ^ 4 * windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 2) (ℓ - K) ℓ +
          16 * L_H ^ 4 * windowMax (fun q ↦ ciagIterGap f τ γ θ₀ θStar q ^ 4) (ℓ - 2 * K) ℓ) :=
  sq_ciag_bound_priv (norm_nonneg _) (Nat.sub_le ℓ K) (Nat.sub_le ℓ (2 * K))
    (ciagIterGap_nonneg f τ γ θ₀ _)
    (norm_ciagGradError_le_iterGap_widened hτ hμ hL hconv hsmooth hH γ θ₀ ℓ)

end CIAGErrorBounds

/-! ### 4. A-CIAG extrapolation displacement and gradient tracking error bounds -/

section ACIAGErrorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma aciagPrevIter_eq_aciagIter_sub_one {m : ℕ} (f : Fin m → H → ℝ)
    (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    aciagPrevIter f τ γ α θ₀ k = aciagIter f τ γ α θ₀ (k - 1) := by
  rcases k with _ | n <;> simp

private lemma aciagFuncGap_nonneg_priv {m : ℕ} {μ L : ℝ} {f : Fin m → H → ℝ} (hμ : 0 < μ)
    (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    0 ≤ aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) k := by
  rw [aciagFuncGap_def]
  exact sub_nonneg.2 (apply_optMinimizer_le hμ hL hconv hsmooth _)

private lemma norm_aciagIter_sub_optMinimizer_sq_le_priv {m : ℕ} {μ L : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (k : ℕ) :
    ‖aciagIter f τ γ α θ₀ k - optMinimizer (finiteSumObj f)‖ ^ 2 ≤
      2 / μ * aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) k := by
  have hquad :=
    half_mul_norm_sub_optMinimizer_sq_le hμ hL hconv hsmooth (aciagIter f τ γ α θ₀ k)
  rw [← aciagFuncGap_def] at hquad
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  linarith

private lemma norm_aciagIter_sub_sq_le_four_div_mu {m : ℕ} {μ L : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (a b : ℕ) :
    ‖aciagIter f τ γ α θ₀ a - aciagIter f τ γ α θ₀ b‖ ^ 2 ≤
      4 / μ *
        (aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) a +
          aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) b) := by
  set θStar := optMinimizer (finiteSumObj f)
  have h2 := norm_sub_sq_le_two_mul_norm_sub_sq
    (aciagIter f τ γ α θ₀ a) (aciagIter f τ γ α θ₀ b) θStar
  have ha := norm_aciagIter_sub_optMinimizer_sq_le_priv hμ hL hconv hsmooth τ γ α θ₀ a
  have hb := norm_aciagIter_sub_optMinimizer_sq_le_priv hμ hL hconv hsmooth τ γ α θ₀ b
  calc
    ‖aciagIter f τ γ α θ₀ a - aciagIter f τ γ α θ₀ b‖ ^ 2
      ≤ 2 * (2 / μ * aciagFuncGap f τ γ α θ₀ θStar a +
          2 / μ * aciagFuncGap f τ γ α θ₀ θStar b) := by linarith
    _ = 4 / μ * (aciagFuncGap f τ γ α θ₀ θStar a + aciagFuncGap f τ γ α θ₀ θStar b) := by ring

/-- Exact-`α` squared extrapolation displacement bound
`‖θ^ℓ - θ_ex^ℓ‖ ^ 2 ≤ α ^ 2 * (4 / μ) * (h^{(ℓ)} + h^{(ℓ - 1)})` under `μ`-strong convexity and
`L`-smoothness, valid for every `α : ℝ` and every `ℓ : ℕ` (including `ℓ = 0`). -/
theorem norm_aciagIter_sub_aciagExtrap_sq_le_mul_funcGap {m : ℕ} {μ L : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (τ : ℕ → Fin m → ℕ) (γ α : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let θStar := optMinimizer (finiteSumObj f)
    ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2 ≤
      α ^ 2 * (4 / μ) *
        (aciagFuncGap f τ γ α θ₀ θStar ℓ + aciagFuncGap f τ γ α θ₀ θStar (ℓ - 1)) := by
  intro θStar
  rw [norm_sub_rev, aciagExtrap_sub_aciagIter, norm_smul_sq, aciagPrevIter_eq_aciagIter_sub_one]
  have hstep := norm_aciagIter_sub_sq_le_four_div_mu hμ hL hconv hsmooth τ γ α θ₀ ℓ (ℓ - 1)
  calc
    α ^ 2 * ‖aciagIter f τ γ α θ₀ ℓ - aciagIter f τ γ α θ₀ (ℓ - 1)‖ ^ 2
      ≤ α ^ 2 * (4 / μ * (aciagFuncGap f τ γ α θ₀ θStar ℓ +
          aciagFuncGap f τ γ α θ₀ θStar (ℓ - 1))) :=
        mul_le_mul_of_nonneg_left hstep (sq_nonneg α)
    _ = α ^ 2 * (4 / μ) *
          (aciagFuncGap f τ γ α θ₀ θStar ℓ + aciagFuncGap f τ γ α θ₀ θStar (ℓ - 1)) := by ring

/-- Squared extrapolation displacement bound
`‖θ^ℓ - θ_ex^ℓ‖ ^ 2 ≤ (4 / μ) * (h^{(ℓ)} + h^{(ℓ - 1)})` for momentum `0 ≤ α ≤ 1`, valid for
all `ℓ : ℕ` (including `ℓ = 0`). -/
theorem norm_aciagIter_sub_aciagExtrap_sq_le_funcGap {m : ℕ} {μ L α : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let θStar := optMinimizer (finiteSumObj f)
    ‖aciagIter f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ ℓ‖ ^ 2 ≤
      4 / μ * (aciagFuncGap f τ γ α θ₀ θStar ℓ + aciagFuncGap f τ γ α θ₀ θStar (ℓ - 1)) := by
  intro θStar
  have hmul := norm_aciagIter_sub_aciagExtrap_sq_le_mul_funcGap hμ hL hconv hsmooth τ γ α θ₀ ℓ
  have hα_sq : α ^ 2 ≤ 1 := by nlinarith
  have hgap_nn :
      0 ≤ 4 / μ * (aciagFuncGap f τ γ α θ₀ θStar ℓ + aciagFuncGap f τ γ α θ₀ θStar (ℓ - 1)) := by
    have h1 := aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ ℓ
    have h2 := aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ (ℓ - 1)
    positivity
  exact hmul.trans (by nlinarith)

/-- Exact-`α` `K`-free bound on `‖aciagGradError‖` in terms of
`((1 + α) ^ 2 + α ^ 2)` and the delayed function-gap window maximum over `[ℓ - (K + 1), ℓ]`,
valid for all `α : ℝ` and all `ℓ, K : ℕ`. -/
theorem norm_aciagGradError_le_eight_mul_windowMax {m K : ℕ} {μ L : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ α : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤
      8 * L_H / μ * ((1 + α) ^ 2 + α ^ 2) *
        windowMax (aciagFuncGap f τ γ α θ₀ θStar) (ℓ - (K + 1)) ℓ := by
  intro L_H θStar
  set h := aciagFuncGap f τ γ α θ₀ θStar
  set W := windowMax h (ℓ - (K + 1)) ℓ
  have hle0 := norm_aciagGradError_le hH hτ γ α θ₀ ℓ
  have hterm : ∀ i : Fin m,
      L_Hi i / 2 * ‖aciagExtrap f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ (τ ℓ i)‖ ^ 2 ≤
        L_Hi i * (8 / μ * ((1 + α) ^ 2 + α ^ 2) * W) := fun i ↦ by
    set t := τ ℓ i
    have hex_diff :
        aciagExtrap f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ t =
          (1 + α) • (aciagIter f τ γ α θ₀ ℓ - aciagIter f τ γ α θ₀ t) -
            α • (aciagIter f τ γ α θ₀ (ℓ - 1) - aciagIter f τ γ α θ₀ (t - 1)) := by
      rw [aciagExtrap_eq_add_smul_sub_prev f τ γ α θ₀ ℓ,
        aciagExtrap_eq_add_smul_sub_prev f τ γ α θ₀ t,
        aciagPrevIter_eq_aciagIter_sub_one, aciagPrevIter_eq_aciagIter_sub_one]
      simp only [add_smul, one_smul, smul_sub]
      abel
    have hex_sq :
        ‖aciagExtrap f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ t‖ ^ 2 ≤
          2 * ((1 + α) ^ 2 * ‖aciagIter f τ γ α θ₀ ℓ - aciagIter f τ γ α θ₀ t‖ ^ 2 +
            α ^ 2 * ‖aciagIter f τ γ α θ₀ (ℓ - 1) - aciagIter f τ γ α θ₀ (t - 1)‖ ^ 2) := by
      rw [hex_diff]
      refine (norm_sub_sq_le_two_mul_add_sq _ _).trans ?_
      rw [norm_smul_sq, norm_smul_sq]
    have hd1 := norm_aciagIter_sub_sq_le_four_div_mu hμ hL hconv hsmooth τ γ α θ₀ ℓ t
    have hd2 := norm_aciagIter_sub_sq_le_four_div_mu hμ hL hconv hsmooth τ γ α θ₀ (ℓ - 1) (t - 1)
    have ht_lo : ℓ - K ≤ t := hτ.sub_le ℓ i
    have ht_hi : t ≤ ℓ := hτ.le ℓ i
    have hhℓ : h ℓ ≤ W := le_windowMax (Nat.sub_le ℓ (K + 1)) ⟨Nat.sub_le ℓ (K + 1), le_rfl⟩
    have hht : h t ≤ W := le_windowMax (Nat.sub_le ℓ (K + 1)) ⟨by omega, ht_hi⟩
    have hhℓ1 : h (ℓ - 1) ≤ W := le_windowMax (Nat.sub_le ℓ (K + 1)) ⟨by omega, by omega⟩
    have hht1 : h (t - 1) ≤ W := le_windowMax (Nat.sub_le ℓ (K + 1)) ⟨by omega, by omega⟩
    have hcomb1 : ‖aciagIter f τ γ α θ₀ ℓ - aciagIter f τ γ α θ₀ t‖ ^ 2 ≤ 4 / μ * (2 * W) :=
      hd1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hcomb2 :
        ‖aciagIter f τ γ α θ₀ (ℓ - 1) - aciagIter f τ γ α θ₀ (t - 1)‖ ^ 2 ≤ 4 / μ * (2 * W) :=
      hd2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hsum_sq :
        ‖aciagExtrap f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ t‖ ^ 2 ≤
          2 * ((1 + α) ^ 2 * (4 / μ * (2 * W)) + α ^ 2 * (4 / μ * (2 * W))) :=
      hex_sq.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hcomb1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hcomb2 (sq_nonneg _))) zero_le_two)
    have hL0 : 0 ≤ L_Hi i := (hH i).nonneg
    calc
      L_Hi i / 2 * ‖aciagExtrap f τ γ α θ₀ ℓ - aciagExtrap f τ γ α θ₀ t‖ ^ 2
        ≤ L_Hi i / 2 * (2 * ((1 + α) ^ 2 * (4 / μ * (2 * W)) + α ^ 2 * (4 / μ * (2 * W)))) :=
          mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hL0 zero_le_two)
      _ = L_Hi i * (8 / μ * ((1 + α) ^ 2 + α ^ 2) * W) := by ring
  calc
    ‖aciagGradError f τ γ α θ₀ ℓ‖
      ≤ ∑ i : Fin m, L_Hi i * (8 / μ * ((1 + α) ^ 2 + α ^ 2) * W) :=
        hle0.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = L_H * (8 / μ * ((1 + α) ^ 2 + α ^ 2) * W) := (Finset.sum_mul _ _ _).symm
    _ = 8 * L_H / μ * ((1 + α) ^ 2 + α ^ 2) * W := by ring

/-- `K`-free bound on the `A-CIAG` gradient tracking error at step `ℓ` for momentum `0 ≤ α ≤ 1`,
valid for all `ℓ, K : ℕ`:
`‖aciagGradError f τ γ α θ₀ ℓ‖ ≤ 40 * L_H / μ * windowMax h (ℓ - (K + 1)) ℓ`. -/
theorem norm_aciagGradError_le_forty_mul_windowMax {m K : ℕ} {μ L α : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤
      40 * L_H / μ * windowMax (aciagFuncGap f τ γ α θ₀ θStar) (ℓ - (K + 1)) ℓ := by
  intro L_H θStar
  set W := windowMax (aciagFuncGap f τ γ α θ₀ θStar) (ℓ - (K + 1)) ℓ
  have h8 := norm_aciagGradError_le_eight_mul_windowMax hτ hμ hL hconv hsmooth hH γ α θ₀ ℓ
  have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  have hW0 : 0 ≤ W :=
    windowMax_nonneg (Nat.sub_le ℓ (K + 1))
      (aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ ℓ)
  have hα5 : (1 + α) ^ 2 + α ^ 2 ≤ 5 := by nlinarith
  have hcoeff : 8 * L_H / μ * ((1 + α) ^ 2 + α ^ 2) ≤ 40 * L_H / μ := by
    have h80 : 0 ≤ 8 * L_H / μ := by positivity
    calc
      8 * L_H / μ * ((1 + α) ^ 2 + α ^ 2)
        ≤ 8 * L_H / μ * 5 := mul_le_mul_of_nonneg_left hα5 h80
      _ = 40 * L_H / μ := by ring
  exact h8.trans (mul_le_mul_of_nonneg_right hcoeff hW0)

/-- Telescoping step-difference bound on `‖aciagGradError‖` over `Finset.Ico (ℓ - K) ℓ` in terms
of extrapolation displacements, full gradient norms at `θ_ex^j`, and past squared gradient
errors. -/
theorem norm_aciagGradError_le_sum_Ico {m K : ℕ} {L_Hi : Fin m → ℝ} {f : Fin m → H → ℝ}
    {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ)
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (γ α : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤
      3 * (K : ℝ) * L_H / 2 *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2) +
        γ ^ 2 * (3 * (K : ℝ) * L_H / 2) *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2) +
        γ ^ 2 * (3 * (K : ℝ) * L_H / 2) *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ, ‖aciagGradError f τ γ α θ₀ j‖ ^ 2) := by
  intro L_H
  have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  have h1 := (norm_aciagGradError_le hH hτ γ α θ₀ ℓ).trans
    (sum_lipschitz_delay_sq_le (fun i ↦ (hH i).nonneg) hτ (aciagExtrap f τ γ α θ₀) ℓ)
  have hstep : ∀ j : ℕ,
      ‖aciagExtrap f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ j‖ ^ 2 ≤
        3 * (‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2 +
          γ ^ 2 * ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2 +
          γ ^ 2 * ‖aciagGradError f τ γ α θ₀ j‖ ^ 2) := fun j ↦ by
    have hdiff :
        aciagExtrap f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ j =
          -(aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)) +
            (-(γ • gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j))) +
            (-(γ • aciagGradError f τ γ α θ₀ j)) := by
      rw [aciagIter_succ_eq_sub_grad_add_err, smul_add]
      abel
    rw [hdiff]
    refine (norm_add_three_sq_le _ _ _).trans_eq ?_
    rw [norm_neg, norm_neg, norm_neg, norm_smul_sq, norm_smul_sq]
  calc
    ‖aciagGradError f τ γ α θ₀ ℓ‖
      ≤ (K : ℝ) * L_H / 2 *
          ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            3 * (‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2 +
              γ ^ 2 * ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2 +
              γ ^ 2 * ‖aciagGradError f τ γ α θ₀ j‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hstep j) (by positivity))
    _ = 3 * (K : ℝ) * L_H / 2 *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2) +
        γ ^ 2 * (3 * (K : ℝ) * L_H / 2) *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2) +
        γ ^ 2 * (3 * (K : ℝ) * L_H / 2) *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ, ‖aciagGradError f τ γ α θ₀ j‖ ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

private lemma norm_gradient_aciagExtrap_sq_le_priv {m : ℕ} {μ L α : ℝ} {f : Fin m → H → ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (τ : ℕ → Fin m → ℕ) (γ : ℝ) (θ₀ : H) (j : ℕ) :
    let θStar := optMinimizer (finiteSumObj f)
    ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2 ≤
      4 * L ^ 2 / μ *
        (3 * aciagFuncGap f τ γ α θ₀ θStar j + 2 * aciagFuncGap f τ γ α θ₀ θStar (j - 1)) := by
  intro θStar
  have hlip :=
    norm_gradient_le_mul_norm_sub_optMinimizer hμ hL hconv hsmooth (aciagExtrap f τ γ α θ₀ j)
  have hgrad_sq :
      ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2 ≤
        L ^ 2 * ‖aciagExtrap f τ γ α θ₀ j - θStar‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    simpa only [mul_pow] using hpow
  have hex_sub :
      aciagExtrap f τ γ α θ₀ j - θStar =
        (aciagIter f τ γ α θ₀ j - θStar) +
          α • (aciagIter f τ γ α θ₀ j - aciagIter f τ γ α θ₀ (j - 1)) := by
    rw [aciagExtrap_eq_add_smul_sub_prev, aciagPrevIter_eq_aciagIter_sub_one]
    abel
  have hα_sq : α ^ 2 ≤ 1 := by nlinarith
  have hex_sq :
      ‖aciagExtrap f τ γ α θ₀ j - θStar‖ ^ 2 ≤
        2 * (3 * ‖aciagIter f τ γ α θ₀ j - θStar‖ ^ 2 +
          2 * ‖aciagIter f τ γ α θ₀ (j - 1) - θStar‖ ^ 2) := by
    rw [hex_sub]
    have h1 := norm_add_sq_le_two_mul_add_sq (aciagIter f τ γ α θ₀ j - θStar)
      (α • (aciagIter f τ γ α θ₀ j - aciagIter f τ γ α θ₀ (j - 1)))
    rw [norm_smul_sq] at h1
    have h2 :
        α ^ 2 * ‖aciagIter f τ γ α θ₀ j - aciagIter f τ γ α θ₀ (j - 1)‖ ^ 2 ≤
          ‖aciagIter f τ γ α θ₀ j - aciagIter f τ γ α θ₀ (j - 1)‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hα_sq
    have h3 := norm_sub_sq_le_two_mul_norm_sub_sq
      (aciagIter f τ γ α θ₀ j) (aciagIter f τ γ α θ₀ (j - 1)) θStar
    linarith
  have hj0 := norm_aciagIter_sub_optMinimizer_sq_le_priv hμ hL hconv hsmooth τ γ α θ₀ j
  have hj1 := norm_aciagIter_sub_optMinimizer_sq_le_priv hμ hL hconv hsmooth τ γ α θ₀ (j - 1)
  have hex_gap :
      ‖aciagExtrap f τ γ α θ₀ j - θStar‖ ^ 2 ≤
        4 / μ *
          (3 * aciagFuncGap f τ γ α θ₀ θStar j + 2 * aciagFuncGap f τ γ α θ₀ θStar (j - 1)) := by
    calc
      ‖aciagExtrap f τ γ α θ₀ j - θStar‖ ^ 2
        ≤ 2 * (3 * (2 / μ * aciagFuncGap f τ γ α θ₀ θStar j) +
            2 * (2 / μ * aciagFuncGap f τ γ α θ₀ θStar (j - 1))) := by linarith
      _ = 4 / μ *
            (3 * aciagFuncGap f τ γ α θ₀ θStar j + 2 * aciagFuncGap f τ γ α θ₀ θStar (j - 1)) := by
          ring
  calc
    ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2
      ≤ L ^ 2 * (4 / μ *
          (3 * aciagFuncGap f τ γ α θ₀ θStar j + 2 * aciagFuncGap f τ γ α θ₀ θStar (j - 1))) :=
        hgrad_sq.trans (mul_le_mul_of_nonneg_left hex_gap (sq_nonneg L))
    _ = 4 * L ^ 2 / μ *
          (3 * aciagFuncGap f τ γ α θ₀ θStar j + 2 * aciagFuncGap f τ γ α θ₀ θStar (j - 1)) := by
        ring

/-- Delayed function-gap and extrapolation-displacement bound on the `A-CIAG` gradient tracking
error at step `ℓ` under bounded staleness, `μ`-strong convexity, `L`-smoothness,
`L_Hi i`-Lipschitz component Hessians, and momentum `0 ≤ α ≤ 1`, valid for all `ℓ, K : ℕ` (note
that `ℓ - (K + 1) ≤ ℓ - 1` and `ℓ - (2 * K + 1) ≤ ℓ - 1` hold for all `ℓ, K : ℕ`). -/
theorem norm_aciagGradError_le_funcGap {m K : ℕ} {μ L α : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤
      3 * (K : ℝ) * L_H / 2 *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2) +
        γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ) *
          windowMax (aciagFuncGap f τ γ α θ₀ θStar) (ℓ - (K + 1)) (ℓ - 1) +
        γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2 *
          windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 2) (ℓ - (2 * K + 1)) (ℓ - 1) := by
  intro L_H θStar
  set h := aciagFuncGap f τ γ α θ₀ θStar
  set W₁ := windowMax h (ℓ - (K + 1)) (ℓ - 1)
  set W₂ := windowMax (fun q ↦ h q ^ 2) (ℓ - (2 * K + 1)) (ℓ - 1)
  have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  have hW₁0 : 0 ≤ W₁ :=
    windowMax_nonneg _ (aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ (ℓ - 1))
  have hW₂0 : 0 ≤ W₂ := windowMax_nonneg _ (sq_nonneg _)
  have hgrad_sum :
      ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
          ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2 ≤
        (K : ℝ) * (20 * L ^ 2 / μ * W₁) := by
    refine sum_Ico_le_mul_of_nonneg (by positivity) fun j hj ↦ ?_
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.1 hj
    have hj_grad :=
      norm_gradient_aciagExtrap_sq_le_priv hμ hL hconv hsmooth hα0 hα1 τ γ θ₀ j
    have hhj : h j ≤ W₁ := le_windowMax _ ⟨by omega, by omega⟩
    have hhj1 : h (j - 1) ≤ W₁ := le_windowMax _ ⟨by omega, by omega⟩
    calc
      ‖gradient (finiteSumObj f) (aciagExtrap f τ γ α θ₀ j)‖ ^ 2
        ≤ 4 * L ^ 2 / μ * (3 * W₁ + 2 * W₁) :=
          hj_grad.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 20 * L ^ 2 / μ * W₁ := by ring
  have herr_sum :
      ∑ j ∈ Finset.Ico (ℓ - K) ℓ, ‖aciagGradError f τ γ α θ₀ j‖ ^ 2 ≤
        (K : ℝ) * ((40 * L_H / μ) ^ 2 * W₂) := by
    refine sum_Ico_le_mul_of_nonneg (by positivity) fun j hj ↦ ?_
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.1 hj
    have h40 :=
      norm_aciagGradError_le_forty_mul_windowMax hτ hμ hL hconv hsmooth hH hα0 hα1 γ θ₀ j
    have hsq1 :
        ‖aciagGradError f τ γ α θ₀ j‖ ^ 2 ≤
          (40 * L_H / μ * windowMax h (j - (K + 1)) j) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h40 2
    have hwm_sq : windowMax h (j - (K + 1)) j ^ 2 ≤ W₂ := by
      rw [sq_windowMax_eq (Nat.sub_le j (K + 1))
        (fun q _ _ ↦ aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ q)]
      exact windowMax_subset (Nat.sub_le j (K + 1)) _ (by omega) (by omega)
    calc
      ‖aciagGradError f τ γ α θ₀ j‖ ^ 2
        ≤ (40 * L_H / μ) ^ 2 * windowMax h (j - (K + 1)) j ^ 2 := by
          linarith [show (40 * L_H / μ * windowMax h (j - (K + 1)) j) ^ 2 =
            (40 * L_H / μ) ^ 2 * windowMax h (j - (K + 1)) j ^ 2 by ring]
      _ ≤ (40 * L_H / μ) ^ 2 * W₂ := mul_le_mul_of_nonneg_left hwm_sq (sq_nonneg _)
  have hbase := norm_aciagGradError_le_sum_Ico hτ hH γ α θ₀ ℓ
  have hc_nn : 0 ≤ γ ^ 2 * (3 * (K : ℝ) * L_H / 2) := by positivity
  calc
    ‖aciagGradError f τ γ α θ₀ ℓ‖
      ≤ 3 * (K : ℝ) * L_H / 2 *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2) +
        γ ^ 2 * (3 * (K : ℝ) * L_H / 2) * ((K : ℝ) * (20 * L ^ 2 / μ * W₁)) +
        γ ^ 2 * (3 * (K : ℝ) * L_H / 2) * ((K : ℝ) * ((40 * L_H / μ) ^ 2 * W₂)) := by
        refine hbase.trans (add_le_add (add_le_add le_rfl ?_) ?_)
        · exact mul_le_mul_of_nonneg_left hgrad_sum hc_nn
        · exact mul_le_mul_of_nonneg_left herr_sum hc_nn
    _ = 3 * (K : ℝ) * L_H / 2 *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2) +
        γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ) * W₁ +
        γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2 * W₂ := by ring

/-- Widened-window form of `norm_aciagGradError_le_funcGap` over `[ℓ - (K + 1), ℓ]`
and `[ℓ - (2 * K + 1), ℓ]`, valid for all `ℓ, K : ℕ`. -/
theorem norm_aciagGradError_le_funcGap_widened {m K : ℕ} {μ L α : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤
      3 * (K : ℝ) * L_H / 2 *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2) +
        γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ) *
          windowMax (aciagFuncGap f τ γ α θ₀ θStar) (ℓ - (K + 1)) ℓ +
        γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2 *
          windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 2) (ℓ - (2 * K + 1)) ℓ := by
  intro L_H θStar
  have hbase := norm_aciagGradError_le_funcGap hτ hμ hL hconv hsmooth hH hα0 hα1 γ θ₀ ℓ
  have hL_H0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  have hsub₁ :
      windowMax (aciagFuncGap f τ γ α θ₀ θStar) (ℓ - (K + 1)) (ℓ - 1) ≤
        windowMax (aciagFuncGap f τ γ α θ₀ θStar) (ℓ - (K + 1)) ℓ :=
    windowMax_subset _ _ le_rfl (Nat.sub_le ℓ 1)
  have hsub₂ :
      windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 2) (ℓ - (2 * K + 1)) (ℓ - 1) ≤
        windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 2) (ℓ - (2 * K + 1)) ℓ :=
    windowMax_subset _ _ le_rfl (Nat.sub_le ℓ 1)
  refine hbase.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact mul_le_mul_of_nonneg_left hsub₁ (by positivity)
  · exact mul_le_mul_of_nonneg_left hsub₂ (by positivity)

/-- Squared `A-CIAG` gradient tracking error bound obtained by squaring
`norm_aciagGradError_le_funcGap` and applying Cauchy–Schwarz on
`Finset.Ico (ℓ - K) ℓ`. -/
theorem norm_aciagGradError_sq_le_funcGap {m K : ℕ} {μ L α : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 ≤
      27 * (K : ℝ) ^ 3 * L_H ^ 2 / 4 *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4) +
        γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2 *
          windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 2) (ℓ - (K + 1)) (ℓ - 1) +
        γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4 *
          windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 4) (ℓ - (2 * K + 1)) (ℓ - 1) := by
  intro L_H θStar
  set h := aciagFuncGap f τ γ α θ₀ θStar
  set S₂ := ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
    ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2
  set W₁ := windowMax h (ℓ - (K + 1)) (ℓ - 1)
  set W₂ := windowMax (fun q ↦ h q ^ 2) (ℓ - (2 * K + 1)) (ℓ - 1)
  set A₁ := 3 * (K : ℝ) * L_H / 2 * S₂
  set A₂ := γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (20 * L ^ 2 / μ) * W₁
  set A₃ := γ ^ 2 * (3 * (K : ℝ) ^ 2 * L_H / 2) * (40 * L_H / μ) ^ 2 * W₂
  have hbase : ‖aciagGradError f τ γ α θ₀ ℓ‖ ≤ A₁ + A₂ + A₃ :=
    norm_aciagGradError_le_funcGap hτ hμ hL hconv hsmooth hH hα0 hα1 γ θ₀ ℓ
  have hsq : ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 ≤ 3 * (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hbase 2
    nlinarith [sq_nonneg (A₁ - A₂), sq_nonneg (A₁ - A₃), sq_nonneg (A₂ - A₃)]
  have hcs :
      S₂ ^ 2 ≤
        (K : ℝ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
          ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4 := by
    refine (sq_sum_Ico_sub_le
      (fun j ↦ ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 2)).trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hA₁_sq :
      3 * A₁ ^ 2 ≤
        27 * (K : ℝ) ^ 3 * L_H ^ 2 / 4 *
          ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4 := by
    calc
      3 * A₁ ^ 2 = 27 * (K : ℝ) ^ 2 * L_H ^ 2 / 4 * S₂ ^ 2 := by dsimp only [A₁]; ring
      _ ≤ 27 * (K : ℝ) ^ 2 * L_H ^ 2 / 4 *
            ((K : ℝ) * ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
              ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 27 * (K : ℝ) ^ 3 * L_H ^ 2 / 4 *
            ∑ j ∈ Finset.Ico (ℓ - K) ℓ,
              ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4 := by ring
  have hW₁_sq : W₁ ^ 2 = windowMax (fun q ↦ h q ^ 2) (ℓ - (K + 1)) (ℓ - 1) :=
    sq_windowMax_eq _ fun q _ _ ↦ aciagFuncGap_nonneg_priv hμ hL hconv hsmooth τ γ α θ₀ q
  have hW₂_sq : W₂ ^ 2 = windowMax (fun q ↦ h q ^ 4) (ℓ - (2 * K + 1)) (ℓ - 1) :=
    sq_windowMax_sq_eq h _
  have hA₂_sq :
      3 * A₂ ^ 2 =
        γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2 *
          windowMax (fun q ↦ h q ^ 2) (ℓ - (K + 1)) (ℓ - 1) := by
    dsimp only [A₂]
    rw [mul_pow, hW₁_sq]
    ring
  have hA₃_sq :
      3 * A₃ ^ 2 =
        γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4 *
          windowMax (fun q ↦ h q ^ 4) (ℓ - (2 * K + 1)) (ℓ - 1) := by
    dsimp only [A₃]
    rw [mul_pow, hW₂_sq]
    ring
  linarith

/-- Widened-window squared `A-CIAG` gradient tracking error bound over `[ℓ - (K + 1), ℓ]` and
`[ℓ - (2 * K + 1), ℓ]`, valid for all `ℓ, K : ℕ`. -/
theorem norm_aciagGradError_sq_le_funcGap_widened {m K : ℕ} {μ L α : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (γ : ℝ) (θ₀ : H) (ℓ : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    ‖aciagGradError f τ γ α θ₀ ℓ‖ ^ 2 ≤
      27 * (K : ℝ) ^ 3 * L_H ^ 2 / 4 *
          (∑ j ∈ Finset.Ico (ℓ - K) ℓ,
            ‖aciagIter f τ γ α θ₀ (j + 1) - aciagExtrap f τ γ α θ₀ (j + 1)‖ ^ 4) +
        γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (20 * L ^ 2 / μ) ^ 2 *
          windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 2) (ℓ - (K + 1)) ℓ +
        γ ^ 4 * (27 * (K : ℝ) ^ 4 * L_H ^ 2 / 4) * (40 * L_H / μ) ^ 4 *
          windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 4) (ℓ - (2 * K + 1)) ℓ := by
  intro L_H θStar
  have hbase := norm_aciagGradError_sq_le_funcGap hτ hμ hL hconv hsmooth hH hα0 hα1 γ θ₀ ℓ
  have hsub₁ :
      windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 2) (ℓ - (K + 1)) (ℓ - 1) ≤
        windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 2) (ℓ - (K + 1)) ℓ :=
    windowMax_subset _ _ le_rfl (Nat.sub_le ℓ 1)
  have hsub₂ :
      windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 4) (ℓ - (2 * K + 1)) (ℓ - 1) ≤
        windowMax (fun q ↦ aciagFuncGap f τ γ α θ₀ θStar q ^ 4) (ℓ - (2 * K + 1)) ℓ :=
    windowMax_subset _ _ le_rfl (Nat.sub_le ℓ 1)
  refine hbase.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact mul_le_mul_of_nonneg_left hsub₁ (by positivity)
  · exact mul_le_mul_of_nonneg_left hsub₂ (by positivity)

end ACIAGErrorBounds

end Papers.arxiv_1806_00125

end
