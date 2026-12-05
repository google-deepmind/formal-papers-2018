module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Ming
   Chen, "Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding
   Power", arXiv:1803.04651 (v1), https://arxiv.org/abs/1803.04651, DOI:
   https://doi.org/10.1109/LSP.2018.2817181. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1803_04651.SystemModel
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Penalty Reformulation, Logarithmic Smoothing, and MM Surrogate for NOMA Clustering

Formalizes Section III-B and Appendix B of Zhaohui Yang, Cunhua Pan, Wei Xu, and Ming Chen,
*Compressive Sensing Based User Clustering for Downlink NOMA Systems with Decoding Power*
(`arXiv:1803.04651v1`), under standard Lean axioms: Eq. (12) ($\ell_0$-penalty reformulation and
$K \to +\infty$ asymptotic limits), Eqs. (13)–(14) (logarithmic $\ell_0$-approximation, smoothed
objective, and convex compact feasible set), and Eqs. (16)–(19) with Appendix B (reweighted-$\ell_1$
plus bilinear-quadratic MM surrogate, tight majorization, convexity, strict convexity, continuity,
and Fréchet derivative tangency).
-/

public section

namespace Papers.arxiv_1803_04651

open Filter Topology PaperLib

private theorem continuousOn_finset_sum {ι X : Type*} [TopologicalSpace X] {s : Set X}
    (I : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a I ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem convexOn_finset_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (I : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a I ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem convex_nonnegOrthant {M N : ℕ} :
    Convex ℝ {r : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r m n} :=
  fun _ hr₁ _ hr₂ _ _ ha hb _ m n ↦ add_nonneg (mul_nonneg ha (hr₁ m n)) (mul_nonneg hb (hr₂ m n))

private theorem convexOn_affine {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (L : E →ₗ[ℝ] ℝ) (c : ℝ) : ConvexOn ℝ s (fun x ↦ L x + c) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  have heq : a * L x + b * L y + c = a * (L x + c) + b * (L y + c) - c * (a + b - 1) := by ring
  rw [heq, sub_eq_zero.mpr hab, mul_zero, sub_zero]

private theorem hasFDerivAt_finset_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : Finset ι) {f : ι → E → F}
    {f' : ι → E →L[ℝ] F} {x₀ : E} (hf : ∀ i ∈ I, HasFDerivAt (f i) (f' i) x₀) :
    HasFDerivAt (fun x ↦ ∑ i ∈ I, f i x) (∑ i ∈ I, f' i) x₀ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x₀
  | @insert a I ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def coordProj {M N : ℕ} (m : Fin M) (n : Fin N) :
    (Fin M → Fin N → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Fin N → ℝ) m)

private theorem hasFDerivAt_coordProj {M N : ℕ} (m : Fin M) (n : Fin N) (r₀ : Fin M → Fin N → ℝ) :
    HasFDerivAt (fun r : Fin M → Fin N → ℝ ↦ r m n) (coordProj m n) r₀ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n).hasFDerivAt).comp r₀
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Fin N → ℝ) m).hasFDerivAt)

/-! ### 1. Penalty Problem (12) and Asymptotic Penalty Limits -/

section PenaltyProblem

private noncomputable def invGainTail {M N : ℕ} (σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (m : Fin M) (n : Fin N) : ℝ :=
  if h : m.val + 1 < M then σSq / H m n - σSq / H ⟨m.val + 1, h⟩ n else σSq / H m n

private theorem invGainTail_nonneg {M N : ℕ} {σSq : ℝ} {H : Fin M → Fin N → ℝ}
    (hσ : 0 ≤ σSq) (hH : ∀ m n, 0 < H m n) (hMono : ∀ n, Monotone (fun m ↦ H m n))
    (m : Fin M) (n : Fin N) : 0 ≤ invGainTail σSq H m n := by
  unfold invGainTail; split_ifs with h
  · linarith [div_le_div_of_nonneg_left hσ (hH m n)
      (hMono n (show m ≤ ⟨m.val + 1, h⟩ from Nat.le_succ m.val))]
  · exact div_nonneg hσ (hH m n).le

private theorem invGainTail_pos {M N : ℕ} {σSq : ℝ} {H : Fin M → Fin N → ℝ}
    (hσ : 0 < σSq) (hH : ∀ m n, 0 < H m n) (hStrict : ∀ n, StrictMono (fun m ↦ H m n))
    (m : Fin M) (n : Fin N) : 0 < invGainTail σSq H m n := by
  unfold invGainTail; split_ifs with h
  · linarith [div_lt_div_of_pos_left hσ (hH m n)
      (hStrict n (show m < ⟨m.val + 1, h⟩ from Nat.lt_succ_self m.val))]
  · exact div_pos hσ (hH m n)

private noncomputable def rateTxCost {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (r : Fin M → Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ m : Fin M, invGainTail σSq H m n * (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B)

private theorem continuous_rateTxCost {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ) :
    Continuous (rateTxCost B σSq H) := by
  rw [← continuousOn_univ]; unfold rateTxCost
  refine continuousOn_finset_sum _ fun n _ ↦ continuousOn_finset_sum _ fun m _ ↦ ?_
  have hsum : Continuous (fun r : Fin M → Fin N → ℝ ↦ ∑ s ∈ Finset.Iic m, r s n) :=
    continuousOn_univ.mp (continuousOn_finset_sum _ fun s _ ↦
      ((continuous_apply n).comp (continuous_apply s)).continuousOn)
  exact (continuous_const.mul ((Real.continuous_const_rpow (by norm_num)).comp
    (hsum.div_const B))).continuousOn

variable {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
  (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (L K : ℕ)

/-- Objective function of the $\ell_0$-penalized rate-domain Problem (12a) (Eq. (12a)). -/
noncomputable def penaltyObjective (r : Fin M → Fin N → ℝ) : ℝ :=
  rateTxCost B σSq H r +
    (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
      lam u * r s n * scalarL0 (r (rankOn n u) n)) +
    ∑ n : Fin N, ((subcarrierL0 r n : ℝ) / ((L : ℝ) + 0.5)) ^ K

/-- Definitional expansion of `penaltyObjective` matching Eq. (12a). -/
theorem penaltyObjective_def (r : Fin M → Fin N → ℝ) :
    penaltyObjective B σSq H rankOn lam L K r =
      (∑ n : Fin N, ∑ m : Fin M,
        (if h : m.val + 1 < M then σSq / H m n - σSq / H ⟨m.val + 1, h⟩ n else σSq / H m n) *
          (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B)) +
      (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
        lam u * r s n * scalarL0 (r (rankOn n u) n)) +
      ∑ n : Fin N, ((subcarrierL0 r n : ℝ) / ((L : ℝ) + 0.5)) ^ K := by
  dsimp only [penaltyObjective, rateTxCost, invGainTail]

/-- When `‖r_n‖₀ ≤ L`, the penalty term `(‖r_n‖₀ / (L + 0.5))^K` converges to `0` as `K → ∞`. -/
theorem tendsto_penaltyTerm_zero_of_le {r : Fin M → Fin N → ℝ} {n : Fin N} {L : ℕ}
    (hL : subcarrierL0 r n ≤ L) :
    Tendsto (fun K : ℕ ↦ ((subcarrierL0 r n : ℝ) / ((L : ℝ) + 0.5)) ^ K) atTop (nhds 0) := by
  have hden : (0 : ℝ) < (L : ℝ) + 0.5 := by positivity
  have hcast : (subcarrierL0 r n : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hden).mpr (by linarith))

/-- When `L < ‖r_n‖₀`, the penalty term `(‖r_n‖₀ / (L + 0.5))^K` diverges to `+∞` as `K → ∞`. -/
theorem tendsto_penaltyTerm_atTop_of_gt {r : Fin M → Fin N → ℝ} {n : Fin N} {L : ℕ}
    (hL : L < subcarrierL0 r n) :
    Tendsto (fun K : ℕ ↦ ((subcarrierL0 r n : ℝ) / ((L : ℝ) + 0.5)) ^ K) atTop atTop := by
  have hden : (0 : ℝ) < (L : ℝ) + 0.5 := by positivity
  have hcast : (L : ℝ) + 1 ≤ (subcarrierL0 r n : ℝ) := by exact_mod_cast hL
  exact tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hden).mpr (by linarith))

end PenaltyProblem

/-! ### 2. Logarithmic $\ell_0$-Approximation (13), Smoothed Problem (14), and Feasible Set -/

section SmoothedProblem

/-- Smooth logarithmic approximation `ln(1 + x τ⁻¹) / ln(1 + τ⁻¹)` to `‖x‖₀` (Eq. (13)). -/
noncomputable def logL0Approx (τ x : ℝ) : ℝ := Real.log (1 + x * τ⁻¹) / Real.log (1 + τ⁻¹)

/-- Definitional formula for `logL0Approx`. -/
theorem logL0Approx_def (τ x : ℝ) :
    logL0Approx τ x = Real.log (1 + x * τ⁻¹) / Real.log (1 + τ⁻¹) := by rw [logL0Approx]

@[simp] theorem logL0Approx_zero (τ : ℝ) : logL0Approx τ 0 = 0 := by simp [logL0Approx_def]

@[simp] theorem logL0Approx_one {τ : ℝ} (hτ : 0 < τ) : logL0Approx τ 1 = 1 := by
  have hne : Real.log (1 + τ⁻¹) ≠ 0 := (Real.log_pos (by linarith [inv_pos.mpr hτ])).ne'
  simp [logL0Approx_def, hne]

theorem logL0Approx_nonneg {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) : 0 ≤ logL0Approx τ x := by
  rw [logL0Approx_def]
  exact div_nonneg (Real.log_nonneg (by linarith [mul_nonneg hx (inv_nonneg.mpr hτ.le)]))
    (Real.log_pos (by linarith [inv_pos.mpr hτ])).le

theorem logL0Approx_le_one {τ x : ℝ} (hτ : 0 < τ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    logL0Approx τ x ≤ 1 := by
  rw [logL0Approx_def, div_le_one (Real.log_pos (by linarith [inv_pos.mpr hτ]))]
  exact Real.log_le_log (by positivity) (by nlinarith [inv_pos.mpr hτ])

/-- Pointwise convergence `lim_{τ → 0⁺} logL0Approx τ x = scalarL0 x` for `x ≥ 0` (Eq. (13)). -/
theorem tendsto_logL0Approx_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun τ : ℝ ↦ logL0Approx τ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (scalarL0 x)) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [logL0Approx_zero, scalarL0_zero]; exact tendsto_const_nhds
  · rw [scalarL0_of_ne_zero hxpos.ne']
    suffices h : Tendsto (fun t : ℝ ↦ Real.log (1 + x * t) / Real.log (1 + t)) atTop (nhds 1) from
      h.comp tendsto_inv_nhdsGT_zero
    have hratio : ∀ c : ℝ, c ≠ 0 →
        Tendsto (fun t : ℝ ↦ Real.log (c + t⁻¹) / Real.log t) atTop (nhds 0) := by
      intro c hc
      have harg : Tendsto (fun t : ℝ ↦ c + t⁻¹) atTop (nhds (c + 0)) :=
        (tendsto_const_nhds (x := c)).add tendsto_inv_atTop_zero
      rw [add_zero] at harg
      exact ((Real.continuousAt_log hc).tendsto.comp harg).div_atTop Real.tendsto_log_atTop
    have hdiv : Tendsto (fun t : ℝ ↦
        (1 + Real.log (x + t⁻¹) / Real.log t) / (1 + Real.log (1 + t⁻¹) / Real.log t))
        atTop (nhds ((1 + 0) / (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hratio x hxpos.ne')).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hratio 1 one_ne_zero)) (by norm_num)
    rw [add_zero, div_one] at hdiv; refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop x⁻¹] with t ht1 htx
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have h1 : Real.log (1 + x * t) = Real.log t + Real.log (x + t⁻¹) := by
      rw [show 1 + x * t = t * (x + t⁻¹) by field_simp; ring, Real.log_mul ht0.ne' (by positivity)]
    have h2 : Real.log (1 + t) = Real.log t + Real.log (1 + t⁻¹) := by
      rw [show 1 + t = t * (1 + t⁻¹) by field_simp; ring, Real.log_mul ht0.ne' (by positivity)]
    rw [h1, h2]; field_simp [(Real.log_pos ht1).ne']

variable {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
  (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (L K : ℕ) (τ : ℝ)

/-- Objective function of the smoothed rate-domain Problem (14a) (Eq. (14a)). -/
noncomputable def smoothedObjective (r : Fin M → Fin N → ℝ) : ℝ :=
  rateTxCost B σSq H r +
    (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
      lam u * r s n * logL0Approx τ (r (rankOn n u) n)) +
    ∑ n : Fin N, (∑ m : Fin M, logL0Approx τ (r m n)) ^ K / ((L : ℝ) + 0.5) ^ K

/-- Definitional expansion of `smoothedObjective` matching Eq. (14a). -/
theorem smoothedObjective_def (r : Fin M → Fin N → ℝ) :
    smoothedObjective B σSq H rankOn lam L K τ r =
      (∑ n : Fin N, ∑ m : Fin M,
        (if h : m.val + 1 < M then σSq / H m n - σSq / H ⟨m.val + 1, h⟩ n else σSq / H m n) *
          (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B)) +
      (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
        lam u * r s n * logL0Approx τ (r (rankOn n u) n)) +
      ∑ n : Fin N, (∑ m : Fin M, logL0Approx τ (r m n)) ^ K / ((L : ℝ) + 0.5) ^ K := by
  dsimp only [smoothedObjective, rateTxCost, invGainTail]

/-- Linearly constrained rate-domain feasible set `{r ≥ 0 | ∀ u, ∑_n r_{u_n, n} = R_u}`. -/
def rateLinearFeasibleSet (R : Fin M → ℝ) : Set (Fin M → Fin N → ℝ) :=
  {r | (∀ m n, 0 ≤ r m n) ∧ (∀ u : Fin M, ∑ n : Fin N, r (rankOn n u) n = R u)}

/-- Definitional formula for `rateLinearFeasibleSet`. -/
theorem rateLinearFeasibleSet_def (R : Fin M → ℝ) :
    rateLinearFeasibleSet rankOn R =
      {r | (∀ m n, 0 ≤ r m n) ∧ (∀ u : Fin M, ∑ n : Fin N, r (rankOn n u) n = R u)} := by
  rw [rateLinearFeasibleSet]

@[simp, grind =] theorem mem_rateLinearFeasibleSet {rankOn : Fin N → Equiv.Perm (Fin M)}
    {R : Fin M → ℝ} {r : Fin M → Fin N → ℝ} :
    r ∈ rateLinearFeasibleSet rankOn R ↔
      (∀ m n, 0 ≤ r m n) ∧ (∀ u : Fin M, ∑ n : Fin N, r (rankOn n u) n = R u) := Iff.rfl

/-- Convexity of `rateLinearFeasibleSet`. -/
theorem convex_rateLinearFeasibleSet (R : Fin M → ℝ) :
    Convex ℝ (rateLinearFeasibleSet rankOn R) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab
  refine ⟨fun m n ↦ convex_nonnegOrthant hr₁.1 hr₂.1 ha hb hab m n, fun u ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hr₁.2 u, hr₂.2 u]; linear_combination R u * hab

/-- Compactness of `rateLinearFeasibleSet` in the finite-dimensional rate space. -/
theorem isCompact_rateLinearFeasibleSet (R : Fin M → ℝ) :
    IsCompact (rateLinearFeasibleSet rankOn R) := by
  rw [Metric.isCompact_iff_isClosed_bounded]; refine ⟨?_, ?_⟩
  · have h1 : IsClosed {r : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r m n} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
        isClosed_le continuous_const ((continuous_apply n).comp (continuous_apply m))
    have h2 : IsClosed
        {r : Fin M → Fin N → ℝ | ∀ u : Fin M, ∑ n : Fin N, r (rankOn n u) n = R u} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_eq (continuousOn_univ.mp (continuousOn_finset_sum _
        fun n _ ↦ ((continuous_apply n).comp (continuous_apply _)).continuousOn)) continuous_const
    exact h1.inter h2
  · rw [isBounded_iff_forall_norm_le]; refine ⟨∑ u : Fin M, |R u|, fun r hr ↦ ?_⟩
    have hsum_nn : 0 ≤ ∑ u : Fin M, |R u| := Finset.sum_nonneg fun u _ ↦ abs_nonneg (R u)
    rw [pi_norm_le_iff_of_nonneg hsum_nn]; intro m
    rw [pi_norm_le_iff_of_nonneg hsum_nn]; intro n; rw [Real.norm_of_nonneg (hr.1 m n)]
    set u := (rankOn n).symm m
    calc
      r m n = r (rankOn n u) n := by rw [(rankOn n).apply_symm_apply m]
      _ ≤ ∑ n' : Fin N, r (rankOn n' u) n' :=
        Finset.single_le_sum (fun n' _ ↦ hr.1 (rankOn n' u) n') (Finset.mem_univ n)
      _ = R u := hr.2 u
      _ ≤ |R u| := le_abs_self (R u)
      _ ≤ ∑ u' : Fin M, |R u'| :=
        Finset.single_le_sum (fun u' _ ↦ abs_nonneg (R u')) (Finset.mem_univ u)

/-- Nonemptiness of `rateLinearFeasibleSet` when `0 < N` and `∀ u, 0 ≤ R u`. -/
theorem nonempty_rateLinearFeasibleSet (hN : 0 < N) {R : Fin M → ℝ} (hR : ∀ u, 0 ≤ R u) :
    (rateLinearFeasibleSet rankOn R).Nonempty := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun m n ↦ R ((rankOn n).symm m) / (N : ℝ), fun m n ↦ div_nonneg (hR _) hNpos.le,
    fun u ↦ ?_⟩
  simp only [Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; exact mul_div_cancel₀ (R u) hNpos.ne'

end SmoothedProblem

/-! ### 3. Reweighted-$\ell_1$ + MM Surrogate (16)–(19) -/

section SurrogateDefinition

/-- Iterative reweighting factor `w_{mn}^{(t)} = ((r_{mn}^{(t)} + τ) ln(1 + τ⁻¹))⁻¹` (Eq. (16)). -/
noncomputable def reweightW (τ r₀ : ℝ) : ℝ := ((r₀ + τ) * Real.log (1 + τ⁻¹))⁻¹

/-- Definitional formula for `reweightW`. -/
theorem reweightW_def (τ r₀ : ℝ) : reweightW τ r₀ = ((r₀ + τ) * Real.log (1 + τ⁻¹))⁻¹ := by
  rw [reweightW]

theorem reweightW_pos {τ r₀ : ℝ} (hτ : 0 < τ) (hr₀ : 0 ≤ r₀) : 0 < reweightW τ r₀ := by
  rw [reweightW_def]
  exact inv_pos.mpr (mul_pos (by linarith) (Real.log_pos (by linarith [inv_pos.mpr hτ])))

/-- Iterative affine offset `α_{mn}^{(t)}` in the tangent upper bound to `logL0Approx` (Eq. (17)).
-/
noncomputable def reweightAlpha (τ r₀ : ℝ) : ℝ :=
  ((r₀ + τ) * Real.log (1 + τ⁻¹ * r₀) - r₀) / ((r₀ + τ) * Real.log (1 + τ⁻¹))

/-- Definitional formula for `reweightAlpha`. -/
theorem reweightAlpha_def (τ r₀ : ℝ) : reweightAlpha τ r₀ =
    ((r₀ + τ) * Real.log (1 + τ⁻¹ * r₀) - r₀) / ((r₀ + τ) * Real.log (1 + τ⁻¹)) := by
  rw [reweightAlpha]

/-- Bilinear-quadratic majorizer `f_{s, u, n}^{(t)}(r_s, r_u)` upper-bounding
`r_s · logL0Approx τ r_u` around `(r0_s, r0_u)` (Eq. (18)). -/
noncomputable def bilinearQuadraticMajorizer (τ r0_s r0_u r_s r_u : ℝ) : ℝ :=
  0.25 * reweightW τ r0_u * (r_s + r_u) ^ 2 -
    0.25 * reweightW τ r0_u *
      ((r0_s - r0_u) ^ 2 + 2 * (r0_s - r0_u) * (r_s - r0_s - r_u + r0_u)) +
    reweightAlpha τ r0_u * r_s

/-- Definitional formula for `bilinearQuadraticMajorizer`. -/
theorem bilinearQuadraticMajorizer_def (τ r0_s r0_u r_s r_u : ℝ) :
    bilinearQuadraticMajorizer τ r0_s r0_u r_s r_u =
      0.25 * reweightW τ r0_u * (r_s + r_u) ^ 2 -
        0.25 * reweightW τ r0_u *
          ((r0_s - r0_u) ^ 2 + 2 * (r0_s - r0_u) * (r_s - r0_s - r_u + r0_u)) +
        reweightAlpha τ r0_u * r_s := by rw [bilinearQuadraticMajorizer]

@[simp] theorem bilinearQuadraticMajorizer_self {τ r0_s r0_u : ℝ} (hτ : 0 < τ) (hr0_u : 0 ≤ r0_u) :
    bilinearQuadraticMajorizer τ r0_s r0_u r0_s r0_u = r0_s * logL0Approx τ r0_u := by
  rw [bilinearQuadraticMajorizer_def, reweightW_def, reweightAlpha_def, logL0Approx_def]
  have h1 : r0_u + τ ≠ 0 := by linarith
  have h2 : Real.log (1 + τ⁻¹) ≠ 0 := (Real.log_pos (by linarith [inv_pos.mpr hτ])).ne'
  field_simp [h1, h2]; ring

variable {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
  (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (L K : ℕ) (τ : ℝ)

/-- Convex MM surrogate objective (Eq. (19a)) anchored at `r₀` and evaluated at `r`. -/
noncomputable def mmSurrogateObjective (r₀ r : Fin M → Fin N → ℝ) : ℝ :=
  rateTxCost B σSq H r +
    (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
      lam u * bilinearQuadraticMajorizer τ (r₀ s n) (r₀ (rankOn n u) n)
        (r s n) (r (rankOn n u) n)) +
    ∑ n : Fin N,
      (∑ m : Fin M, (reweightW τ (r₀ m n) * r m n + reweightAlpha τ (r₀ m n))) ^ K /
        ((L : ℝ) + 0.5) ^ K

/-- Definitional expansion of `mmSurrogateObjective` matching Eq. (19a). -/
theorem mmSurrogateObjective_def (r₀ r : Fin M → Fin N → ℝ) :
    mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r =
      (∑ n : Fin N, ∑ m : Fin M,
        (if h : m.val + 1 < M then σSq / H m n - σSq / H ⟨m.val + 1, h⟩ n else σSq / H m n) *
          (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B)) +
      (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
        lam u * bilinearQuadraticMajorizer τ (r₀ s n) (r₀ (rankOn n u) n)
          (r s n) (r (rankOn n u) n)) +
      ∑ n : Fin N,
        (∑ m : Fin M, (reweightW τ (r₀ m n) * r m n + reweightAlpha τ (r₀ m n))) ^ K /
          ((L : ℝ) + 0.5) ^ K := by
  dsimp only [mmSurrogateObjective, rateTxCost, invGainTail]

end SurrogateDefinition

/-! ### 4. Tight Majorization, Convexity, Continuity, and Fréchet Tangency -/

section MajorizationAndConvexity

private theorem logL0Approx_sub_affine_eq {τ x x₀ : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀) :
    logL0Approx τ x - (reweightW τ x₀ * x + reweightAlpha τ x₀) =
      (Real.log ((1 + x * τ⁻¹) / (1 + x₀ * τ⁻¹)) -
        ((1 + x * τ⁻¹) / (1 + x₀ * τ⁻¹) - 1)) / Real.log (1 + τ⁻¹) := by
  rw [logL0Approx_def, reweightW_def, reweightAlpha_def]
  have hx₀τ_ne : x₀ + τ ≠ 0 := by linarith
  have hu₀_pos : 0 < 1 + x₀ * τ⁻¹ := by positivity
  rw [Real.log_div (by positivity : (0 : ℝ) < 1 + x * τ⁻¹).ne' hu₀_pos.ne']
  have hratio : (1 + x * τ⁻¹) / (1 + x₀ * τ⁻¹) - 1 = (x - x₀) / (x₀ + τ) := by
    field_simp [hτ.ne', hx₀τ_ne, hu₀_pos.ne']; ring
  rw [hratio, show 1 + τ⁻¹ * x₀ = 1 + x₀ * τ⁻¹ by ring]
  have hlog_ne : Real.log (1 + τ⁻¹) ≠ 0 := (Real.log_pos (by linarith [inv_pos.mpr hτ])).ne'
  field_simp [hx₀τ_ne, hlog_ne]; ring

/-- Concave-logarithm affine upper bound `logL0Approx τ x ≤ reweightW τ x₀ * x + reweightAlpha τ x₀`
for `0 < τ`, `0 ≤ x`, `0 ≤ x₀` (Appendix B, line 760). -/
theorem logL0Approx_le_affine {τ x x₀ : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀) :
    logL0Approx τ x ≤ reweightW τ x₀ * x + reweightAlpha τ x₀ := by
  rw [← sub_nonpos, logL0Approx_sub_affine_eq hτ hx hx₀]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Real.log_le_sub_one_of_pos (div_pos (by positivity) (by positivity))))
    (Real.log_pos (by linarith [inv_pos.mpr hτ])).le

/-- Equality in `logL0Approx_le_affine` holds if and only if `x = x₀` (Appendix B, line 760). -/
theorem logL0Approx_eq_affine_iff {τ x x₀ : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀) :
    logL0Approx τ x = reweightW τ x₀ * x + reweightAlpha τ x₀ ↔ x = x₀ := by
  rw [← sub_eq_zero, logL0Approx_sub_affine_eq hτ hx hx₀]
  have hlog_ne : Real.log (1 + τ⁻¹) ≠ 0 := (Real.log_pos (by linarith [inv_pos.mpr hτ])).ne'
  rw [div_eq_zero_iff, or_iff_left hlog_ne, sub_eq_zero]
  have hu₀ : 0 < 1 + x₀ * τ⁻¹ := by positivity
  have hpos : 0 < (1 + x * τ⁻¹) / (1 + x₀ * τ⁻¹) := div_pos (by positivity) hu₀
  have hlog_iff : Real.log ((1 + x * τ⁻¹) / (1 + x₀ * τ⁻¹)) =
      (1 + x * τ⁻¹) / (1 + x₀ * τ⁻¹) - 1 ↔ (1 + x * τ⁻¹) / (1 + x₀ * τ⁻¹) = 1 :=
    ⟨fun h ↦ by by_contra hne; exact (Real.log_lt_sub_one_of_pos hpos hne).ne h,
     fun h ↦ by simp [h]⟩
  rw [hlog_iff, div_eq_one_iff_eq hu₀.ne']
  exact ⟨fun h ↦ mul_right_cancel₀ (inv_ne_zero hτ.ne') (by linarith), by rintro rfl; rfl⟩

private theorem mul_affine_le_bilinearQuadraticMajorizer {τ r0_s r0_u r_s r_u : ℝ}
    (hτ : 0 < τ) (hr0_u : 0 ≤ r0_u) :
    r_s * (reweightW τ r0_u * r_u + reweightAlpha τ r0_u) ≤
      bilinearQuadraticMajorizer τ r0_s r0_u r_s r_u := by
  have hw := reweightW_pos hτ hr0_u
  have hdiff : bilinearQuadraticMajorizer τ r0_s r0_u r_s r_u -
      r_s * (reweightW τ r0_u * r_u + reweightAlpha τ r0_u) =
      0.25 * reweightW τ r0_u * ((r_s - r_u) - (r0_s - r0_u)) ^ 2 := by
    rw [bilinearQuadraticMajorizer_def]; ring
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.25) hw.le)
    (sq_nonneg ((r_s - r_u) - (r0_s - r0_u)))]

/-- Bilinear-quadratic majorization bound `r_s · logL0Approx τ r_u ≤ bilinearQuadraticMajorizer`
(Eq. (18)). -/
theorem mul_logL0Approx_le_bilinearQuadraticMajorizer {τ r0_s r0_u r_s r_u : ℝ}
    (hτ : 0 < τ) (hr0_u : 0 ≤ r0_u) (hr_s : 0 ≤ r_s) (hr_u : 0 ≤ r_u) :
    r_s * logL0Approx τ r_u ≤ bilinearQuadraticMajorizer τ r0_s r0_u r_s r_u :=
  (mul_le_mul_of_nonneg_left (logL0Approx_le_affine hτ hr_u hr0_u) hr_s).trans
    (mul_affine_le_bilinearQuadraticMajorizer hτ hr0_u)

/-- Characterization of equality in `mul_logL0Approx_le_bilinearQuadraticMajorizer`. -/
theorem mul_logL0Approx_eq_bilinearQuadraticMajorizer_iff {τ r0_s r0_u r_s r_u : ℝ}
    (hτ : 0 < τ) (hr0_u : 0 ≤ r0_u) (hr_s : 0 ≤ r_s) (hr_u : 0 ≤ r_u) :
    r_s * logL0Approx τ r_u = bilinearQuadraticMajorizer τ r0_s r0_u r_s r_u ↔
      (r_s = 0 ∨ r_u = r0_u) ∧ r_s - r_u = r0_s - r0_u := by
  have h1 := mul_le_mul_of_nonneg_left (logL0Approx_le_affine hτ hr_u hr0_u) hr_s
  have h2 := mul_affine_le_bilinearQuadraticMajorizer (r0_s := r0_s) (r_s := r_s) (r_u := r_u)
    hτ hr0_u
  have hw := reweightW_pos hτ hr0_u
  constructor
  · intro heq
    have heq1 : r_s * logL0Approx τ r_u = r_s * (reweightW τ r0_u * r_u + reweightAlpha τ r0_u) :=
      le_antisymm h1 (heq ▸ h2)
    have hsq : 0.25 * reweightW τ r0_u * ((r_s - r_u) - (r0_s - r0_u)) ^ 2 = 0 := by
      have : bilinearQuadraticMajorizer τ r0_s r0_u r_s r_u -
          r_s * (reweightW τ r0_u * r_u + reweightAlpha τ r0_u) = 0 := by linarith
      rw [bilinearQuadraticMajorizer_def] at this; linarith
    have hdiff0 : r_s - r_u = r0_s - r0_u := by
      have hsq0 := (mul_eq_zero.mp hsq).resolve_left (by positivity : (0.25 * reweightW τ r0_u) ≠ 0)
      linarith [sq_eq_zero_iff.mp hsq0]
    rcases eq_or_lt_of_le hr_s with rfl | hspos
    · exact ⟨Or.inl rfl, hdiff0⟩
    · exact ⟨Or.inr ((logL0Approx_eq_affine_iff hτ hr_u hr0_u).1
        (mul_left_cancel₀ hspos.ne' heq1)), hdiff0⟩
  · rintro ⟨hs_or_u, hdiff⟩
    have heq2 : bilinearQuadraticMajorizer τ r0_s r0_u r_s r_u =
        r_s * (reweightW τ r0_u * r_u + reweightAlpha τ r0_u) := by
      rw [bilinearQuadraticMajorizer_def, show r_s = r_u + (r0_s - r0_u) by linarith]; ring
    rw [heq2]; rcases hs_or_u with rfl | rfl
    · simp
    · rw [(logL0Approx_eq_affine_iff hτ hr0_u hr0_u).2 rfl]

/-- Upper-bound inequality `smoothedObjective ≤ mmSurrogateObjective` on the nonnegative orthant
(Appendix B, line 761). -/
theorem smoothedObjective_le_mmSurrogateObjective {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) {lam : Fin M → ℝ} (hlam : ∀ u, 0 ≤ lam u)
    (L K : ℕ) {τ : ℝ} (hτ : 0 < τ) {r₀ r : Fin M → Fin N → ℝ}
    (hr₀ : ∀ m n, 0 ≤ r₀ m n) (hr : ∀ m n, 0 ≤ r m n) :
    smoothedObjective B σSq H rankOn lam L K τ r ≤
      mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r := by
  unfold smoothedObjective mmSurrogateObjective; refine add_le_add (add_le_add (le_refl _) ?_) ?_
  · refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (mul_logL0Approx_le_bilinearQuadraticMajorizer hτ (hr₀ _ n) (hr s n) (hr _ n)) (hlam u)
  · refine Finset.sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ logL0Approx_nonneg hτ (hr m n))
      (Finset.sum_le_sum fun m _ ↦ logL0Approx_le_affine hτ (hr m n) (hr₀ m n)) K

/-- Tightness equivalence: `smoothedObjective = mmSurrogateObjective` holds if and only if
`r = r₀` when `1 ≤ K` (Appendix B, line 765). -/
theorem smoothedObjective_eq_mmSurrogateObjective_iff {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) {lam : Fin M → ℝ} (hlam : ∀ u, 0 ≤ lam u)
    (L : ℕ) {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) {r₀ r : Fin M → Fin N → ℝ}
    (hr₀ : ∀ m n, 0 ≤ r₀ m n) (hr : ∀ m n, 0 ≤ r m n) :
    smoothedObjective B σSq H rankOn lam L K τ r =
      mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r ↔ r = r₀ := by
  constructor
  · intro heq
    have h2_le : (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
        lam u * r s n * logL0Approx τ (r (rankOn n u) n)) ≤
      (∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
        lam u * bilinearQuadraticMajorizer τ (r₀ s n) (r₀ (rankOn n u) n)
          (r s n) (r (rankOn n u) n)) := by
      refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        (mul_logL0Approx_le_bilinearQuadraticMajorizer hτ (hr₀ _ n) (hr s n) (hr _ n)) (hlam u)
    have h3_le : ∀ n : Fin N,
        (∑ m : Fin M, logL0Approx τ (r m n)) ^ K / ((L : ℝ) + 0.5) ^ K ≤
        (∑ m : Fin M, (reweightW τ (r₀ m n) * r m n + reweightAlpha τ (r₀ m n))) ^ K /
          ((L : ℝ) + 0.5) ^ K := fun n ↦ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ logL0Approx_nonneg hτ (hr m n))
        (Finset.sum_le_sum fun m _ ↦ logL0Approx_le_affine hτ (hr m n) (hr₀ m n)) K)
      (by positivity)
    unfold smoothedObjective mmSurrogateObjective at heq
    have h3_eq : (∑ n : Fin N, (∑ m : Fin M, logL0Approx τ (r m n)) ^ K / ((L : ℝ) + 0.5) ^ K) =
        (∑ n : Fin N, (∑ m : Fin M, (reweightW τ (r₀ m n) * r m n + reweightAlpha τ (r₀ m n))) ^ K /
          ((L : ℝ) + 0.5) ^ K) := by
      have := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ h3_le n; linarith
    have h3_term := (Finset.sum_eq_sum_iff_of_le fun n _ ↦ h3_le n).1 h3_eq
    funext m n
    have hn_eq : (∑ m' : Fin M, logL0Approx τ (r m' n)) ^ K =
        (∑ m' : Fin M, (reweightW τ (r₀ m' n) * r m' n + reweightAlpha τ (r₀ m' n))) ^ K :=
      (div_left_inj₀ (by positivity : (((L : ℝ) + 0.5) ^ K) ≠ 0)).1
        (h3_term n (Finset.mem_univ n))
    have hsum_eq : (∑ m' : Fin M, logL0Approx τ (r m' n)) =
        ∑ m' : Fin M, (reweightW τ (r₀ m' n) * r m' n + reweightAlpha τ (r₀ m' n)) := by
      by_contra hne
      have hlt := lt_of_le_of_ne
        (Finset.sum_le_sum fun m' _ ↦ logL0Approx_le_affine hτ (hr m' n) (hr₀ m' n)) hne
      exact (pow_lt_pow_left₀ hlt (Finset.sum_nonneg fun m' _ ↦ logL0Approx_nonneg hτ (hr m' n))
        (by omega : K ≠ 0)).ne hn_eq
    exact (logL0Approx_eq_affine_iff hτ (hr m n) (hr₀ m n)).1
      ((Finset.sum_eq_sum_iff_of_le fun m' _ ↦
        logL0Approx_le_affine hτ (hr m' n) (hr₀ m' n)).1 hsum_eq m (Finset.mem_univ m))
  · rintro rfl; unfold smoothedObjective mmSurrogateObjective; congr 1
    · congr 1
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun s _ ↦ ?_
      rw [bilinearQuadraticMajorizer_self hτ (hr₀ _ n), mul_assoc]
    · refine Finset.sum_congr rfl fun n _ ↦ congrArg (· / ((L : ℝ) + 0.5) ^ K)
        (congrArg (· ^ K) (Finset.sum_congr rfl fun m _ ↦ ?_))
      exact (logL0Approx_eq_affine_iff hτ (hr₀ m n) (hr₀ m n)).2 rfl

/-- `mmSurrogateObjective` is a majorizer of `smoothedObjective` on the nonnegative orthant
`{r | ∀ m n, 0 ≤ r m n}` in the sense of `Optimization.IsMajorizerOn`. -/
theorem isMajorizerOn_smoothedObjective {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) {lam : Fin M → ℝ} (hlam : ∀ u, 0 ≤ lam u)
    (L : ℕ) {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) :
    Optimization.IsMajorizerOn (smoothedObjective B σSq H rankOn lam L K τ)
      (fun r r₀ ↦ mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r) {r | ∀ m n, 0 ≤ r m n} := by
  rw [Optimization.isMajorizerOn_iff]
  refine fun r₀ hr₀ ↦ ⟨?_,
    fun r hr ↦ smoothedObjective_le_mmSurrogateObjective B σSq H rankOn hlam L K hτ hr₀ hr⟩
  exact
    ((smoothedObjective_eq_mmSurrogateObjective_iff B σSq H rankOn hlam L hK hτ hr₀ hr₀).2 rfl).symm

/-- Convexity of the anchored MM surrogate `r ↦ mmSurrogateObjective ... r₀ r` on the
nonnegative orthant `{r | ∀ m n, 0 ≤ r m n}` (Section III-B, line 413). -/
theorem convexOn_mmSurrogateObjective {M N : ℕ} {B σSq : ℝ} (hσ : 0 ≤ σSq)
    {H : Fin M → Fin N → ℝ} (hH : ∀ m n, 0 < H m n) (hMono : ∀ n, Monotone (fun m ↦ H m n))
    (rankOn : Fin N → Equiv.Perm (Fin M)) {lam : Fin M → ℝ} (hlam : ∀ u, 0 ≤ lam u)
    (L : ℕ) {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) {r₀ : Fin M → Fin N → ℝ}
    (hr₀ : ∀ m n, 0 ≤ r₀ m n) :
    ConvexOn ℝ {r : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r m n}
      (fun r ↦ mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r) := by
  unfold mmSurrogateObjective; refine ConvexOn.add (ConvexOn.add ?_ ?_) ?_
  · unfold rateTxCost
    refine convexOn_finset_sum convex_nonnegOrthant _ fun n _ ↦
      convexOn_finset_sum convex_nonnegOrthant _ fun m _ ↦ ?_
    let Lmn : (Fin M → Fin N → ℝ) →ₗ[ℝ] ℝ :=
      B⁻¹ • ∑ s ∈ Finset.Iic m, (coordProj s n).toLinearMap
    have hcomp : ConvexOn ℝ {r : Fin M → Fin N → ℝ | ∀ m' n', 0 ≤ r m' n'}
        (fun r ↦ (2 : ℝ) ^ Lmn r) := by
      refine ⟨convex_nonnegOrthant, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
      have hle := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2
        (Set.mem_univ (Lmn r₁)) (Set.mem_univ (Lmn r₂)) ha hb hab
      have hlin : Lmn (a • r₁ + b • r₂) = a * Lmn r₁ + b * Lmn r₂ := by
        simp [map_add, map_smul, smul_eq_mul]
      simpa [hlin, smul_eq_mul] using hle
    have heq : (fun r : Fin M → Fin N → ℝ ↦
        invGainTail σSq H m n * (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B)) =
        invGainTail σSq H m n • (fun r ↦ (2 : ℝ) ^ Lmn r) := by
      ext r; simp [Lmn, coordProj, div_eq_inv_mul, smul_eq_mul]
    rw [heq]; exact hcomp.smul (invGainTail_nonneg hσ hH hMono m n)
  · refine convexOn_finset_sum convex_nonnegOrthant _ fun n _ ↦
      convexOn_finset_sum convex_nonnegOrthant _ fun u _ ↦
        convexOn_finset_sum convex_nonnegOrthant _ fun s _ ↦ ConvexOn.smul (hlam u) ?_
    simp_rw [bilinearQuadraticMajorizer_def]
    let Lsum : (Fin M → Fin N → ℝ) →ₗ[ℝ] ℝ :=
      (coordProj s n).toLinearMap + (coordProj (rankOn n u) n).toLinearMap
    have hquad : ConvexOn ℝ {r : Fin M → Fin N → ℝ | ∀ m' n', 0 ≤ r m' n'}
        (fun r ↦ 0.25 * reweightW τ (r₀ (rankOn n u) n) * (r s n + r (rankOn n u) n) ^ 2) := by
      refine ⟨convex_nonnegOrthant, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
      have hle := (Even.convexOn_pow (by decide : Even 2)).2
        (Set.mem_univ (Lsum r₁)) (Set.mem_univ (Lsum r₂)) ha hb hab
      dsimp only [Lsum, LinearMap.add_apply, ContinuousLinearMap.coe_coe, coordProj,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
        Pi.smul_apply] at hle ⊢
      simp only [smul_eq_mul] at hle ⊢
      have := reweightW_pos hτ (hr₀ (rankOn n u) n); nlinarith
    let Laff : (Fin M → Fin N → ℝ) →ₗ[ℝ] ℝ :=
      (-(0.5 * reweightW τ (r₀ (rankOn n u) n) * (r₀ s n - r₀ (rankOn n u) n))) •
        ((coordProj s n).toLinearMap - (coordProj (rankOn n u) n).toLinearMap) +
        (reweightAlpha τ (r₀ (rankOn n u) n)) • (coordProj s n).toLinearMap
    let caff : ℝ := -(0.25 * reweightW τ (r₀ (rankOn n u) n) *
      ((r₀ s n - r₀ (rankOn n u) n) ^ 2 +
        2 * (r₀ s n - r₀ (rankOn n u) n) * (-r₀ s n + r₀ (rankOn n u) n)))
    have hsum_fn :
        (fun r : Fin M → Fin N → ℝ ↦
          0.25 * reweightW τ (r₀ (rankOn n u) n) * (r s n + r (rankOn n u) n) ^ 2 -
            0.25 * reweightW τ (r₀ (rankOn n u) n) *
              ((r₀ s n - r₀ (rankOn n u) n) ^ 2 +
                2 * (r₀ s n - r₀ (rankOn n u) n) *
                  (r s n - r₀ s n - r (rankOn n u) n + r₀ (rankOn n u) n)) +
            reweightAlpha τ (r₀ (rankOn n u) n) * r s n) =
        (fun r : Fin M → Fin N → ℝ ↦
          0.25 * reweightW τ (r₀ (rankOn n u) n) * (r s n + r (rankOn n u) n) ^ 2) +
        (fun r : Fin M → Fin N → ℝ ↦ Laff r + caff) := by
      ext r
      dsimp only [Pi.add_apply, Laff, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, coordProj,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, caff, smul_eq_mul]
      ring
    rw [hsum_fn]; exact hquad.add (convexOn_affine convex_nonnegOrthant Laff caff)
  · refine convexOn_finset_sum convex_nonnegOrthant _ fun n _ ↦ ?_
    have hpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ ↦ y ^ K) :=
      (convexOn_rpow (Nat.one_le_cast.mpr hK)).congr fun y _ ↦ Real.rpow_natCast y K
    let LA : (Fin M → Fin N → ℝ) →ₗ[ℝ] ℝ :=
      ∑ m : Fin M, (reweightW τ (r₀ m n)) • (coordProj m n).toLinearMap
    let cA : ℝ := ∑ m : Fin M, reweightAlpha τ (r₀ m n)
    have hnum : ConvexOn ℝ {r : Fin M → Fin N → ℝ | ∀ m' n', 0 ≤ r m' n'}
        (fun r ↦ (∑ m : Fin M, (reweightW τ (r₀ m n) * r m n + reweightAlpha τ (r₀ m n))) ^ K) := by
      refine ⟨convex_nonnegOrthant, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
      have hA_eq : ∀ r : Fin M → Fin N → ℝ,
          ∑ m : Fin M, (reweightW τ (r₀ m n) * r m n + reweightAlpha τ (r₀ m n)) = LA r + cA := by
        intro r; rw [Finset.sum_add_distrib]; congr 1
        simp [LA, LinearMap.sum_apply, LinearMap.smul_apply, coordProj, smul_eq_mul]
      have hA_nn : ∀ r ∈ {r : Fin M → Fin N → ℝ | ∀ m' n', 0 ≤ r m' n'}, 0 ≤ LA r + cA := by
        intro r hr; rw [← hA_eq r]
        exact Finset.sum_nonneg fun m _ ↦
          (logL0Approx_nonneg hτ (hr m n)).trans (logL0Approx_le_affine hτ (hr m n) (hr₀ m n))
      dsimp only; rw [hA_eq, hA_eq, hA_eq]
      have hlin := (convexOn_affine convex_nonnegOrthant LA cA).2 hr₁ hr₂ ha hb hab
      simp only [smul_eq_mul] at hlin
      exact (pow_le_pow_left₀ (hA_nn _ (convex_nonnegOrthant hr₁ hr₂ ha hb hab)) hlin K).trans
        (hpow.2 (hA_nn r₁ hr₁) (hA_nn r₂ hr₂) ha hb hab)
    simpa [div_eq_inv_mul] using
      hnum.smul (inv_nonneg.mpr (by positivity : (0 : ℝ) < ((L : ℝ) + 0.5) ^ K).le)

/-- Strict convexity of `r ↦ mmSurrogateObjective ... r₀ r` on `{r | ∀ m n, 0 ≤ r m n}` when
channel gains on every subcarrier are strictly increasing and `0 < σSq`, `0 < τ`. -/
theorem strictConvexOn_mmSurrogateObjective {M N : ℕ} {B σSq : ℝ} (hB : 0 < B) (hσ : 0 < σSq)
    {H : Fin M → Fin N → ℝ} (hH : ∀ m n, 0 < H m n)
    (hStrict : ∀ n, StrictMono (fun m ↦ H m n))
    (rankOn : Fin N → Equiv.Perm (Fin M)) {lam : Fin M → ℝ} (hlam : ∀ u, 0 ≤ lam u)
    (L : ℕ) {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) {r₀ : Fin M → Fin N → ℝ}
    (hr₀ : ∀ m n, 0 ≤ r₀ m n) :
    StrictConvexOn ℝ {r : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r m n}
      (fun r ↦ mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r) := by
  refine ⟨convex_nonnegOrthant, fun r₁ hr₁ r₂ hr₂ hne a b ha hb hab ↦ ?_⟩
  have h2_strict : StrictConvexOn ℝ Set.univ (fun y : ℝ ↦ (2 : ℝ) ^ y) := by
    have heq : (fun y : ℝ ↦ (2 : ℝ) ^ y) = fun y : ℝ ↦ Real.exp (Real.log 2 * y) := by
      ext y; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]; refine ⟨convex_univ, fun x _ y _ hxy a' b' ha' hb' hab' ↦ ?_⟩
    have hstep := strictConvexOn_exp.2 (Set.mem_univ (Real.log 2 * x))
      (Set.mem_univ (Real.log 2 * y))
      (fun h ↦ hxy (mul_left_cancel₀ (Real.log_pos one_lt_two).ne' h)) ha' hb' hab'
    simp only [smul_eq_mul] at hstep ⊢; convert hstep using 2; ring
  have h2_le : ∀ x y : ℝ, (2 : ℝ) ^ (a * x + b * y) ≤ a * (2 : ℝ) ^ x + b * (2 : ℝ) ^ y := by
    intro x y
    simpa [smul_eq_mul] using (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2
      (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
  have hex : ∃ m n, (∑ s ∈ Finset.Iic m, r₁ s n) / B ≠ (∑ s ∈ Finset.Iic m, r₂ s n) / B := by
    by_contra! hall; apply hne; funext m n
    have hsum_eq : ∀ m' : Fin M, ∑ s ∈ Finset.Iic m', r₁ s n = ∑ s ∈ Finset.Iic m', r₂ s n :=
      fun m' ↦ (div_left_inj₀ hB.ne').1 (hall m' n)
    obtain ⟨k, hk⟩ : ∃ k, m.val = k := ⟨m.val, rfl⟩
    induction k using Nat.strong_induction_on generalizing m with
    | ind k _ =>
      rcases k with _ | k'
      · have hIic0 : Finset.Iic m = {m} := by
          ext s
          simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, hk]; omega
        simpa [hIic0] using hsum_eq m
      · let m' : Fin M := ⟨k', by omega⟩
        have hIic_split : Finset.Iic m = insert m (Finset.Iic m') := by
          ext s
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, m', hk]; omega
        have hm_not : m ∉ Finset.Iic m' := by simp [Finset.mem_Iic, Fin.le_def, m', hk]
        have h1 := hsum_eq m
        rw [hIic_split, Finset.sum_insert hm_not, Finset.sum_insert hm_not, hsum_eq m'] at h1
        exact add_right_cancel h1
  rcases hex with ⟨m₀, n₀, hne_mn⟩
  have harg : ∀ m n, (∑ s ∈ Finset.Iic m, (a • r₁ + b • r₂) s n) / B =
      a * ((∑ s ∈ Finset.Iic m, r₁ s n) / B) + b * ((∑ s ∈ Finset.Iic m, r₂ s n) / B) :=
    fun m n ↦ by simp [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  have htx_strict : rateTxCost B σSq H (a • r₁ + b • r₂) <
      a * rateTxCost B σSq H r₁ + b * rateTxCost B σSq H r₂ := by
    simp only [rateTxCost, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum ?_ ⟨n₀, Finset.mem_univ n₀, ?_⟩
    · intro n _; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [harg]; have hle := h2_le ((∑ s ∈ Finset.Iic m, r₁ s n) / B)
        ((∑ s ∈ Finset.Iic m, r₂ s n) / B)
      nlinarith [invGainTail_pos hσ hH hStrict m n]
    · refine Finset.sum_lt_sum ?_ ⟨m₀, Finset.mem_univ m₀, ?_⟩
      · intro m _; rw [harg]
        have hle := h2_le ((∑ s ∈ Finset.Iic m, r₁ s n₀) / B) ((∑ s ∈ Finset.Iic m, r₂ s n₀) / B)
        nlinarith [invGainTail_pos hσ hH hStrict m n₀]
      · rw [harg]
        have hlt := h2_strict.2 (Set.mem_univ ((∑ s ∈ Finset.Iic m₀, r₁ s n₀) / B))
          (Set.mem_univ ((∑ s ∈ Finset.Iic m₀, r₂ s n₀) / B)) hne_mn ha hb hab
        simp only [smul_eq_mul] at hlt; nlinarith [invGainTail_pos hσ hH hStrict m₀ n₀]
  have hconv0 := (convexOn_mmSurrogateObjective (B := B) le_rfl (fun _ _ ↦ zero_lt_one)
    (fun _ _ _ _ ↦ le_rfl) rankOn hlam L hK hτ hr₀).2 hr₁ hr₂ ha.le hb.le hab
  have htx0 : ∀ r : Fin M → Fin N → ℝ, rateTxCost B 0 (fun _ _ ↦ (1 : ℝ)) r = 0 :=
    fun r ↦ by simp [rateTxCost, invGainTail]
  dsimp only at hconv0 ⊢
  simp only [mmSurrogateObjective, htx0, zero_add, smul_eq_mul, mul_add] at hconv0 ⊢; linarith

/-- MM Convergence Condition 1 (Appendix B, line 775): continuity of `smoothedObjective` on
`{r | ∀ m n, 0 ≤ r m n}` for `0 < τ`. -/
theorem continuousOn_smoothedObjective {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (L K : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (smoothedObjective B σSq H rankOn lam L K τ)
      {r : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r m n} := by
  unfold smoothedObjective
  have hcoord : ∀ m n, Continuous (fun r : Fin M → Fin N → ℝ ↦ r m n) :=
    fun m n ↦ (continuous_apply n).comp (continuous_apply m)
  have hlog : ∀ m n, ContinuousOn (fun r : Fin M → Fin N → ℝ ↦ logL0Approx τ (r m n))
      {r : Fin M → Fin N → ℝ | ∀ m' n', 0 ≤ r m' n'} := fun m n ↦ by
    simp_rw [logL0Approx_def]
    exact ContinuousOn.div_const (ContinuousOn.log
      (continuous_const.add ((hcoord m n).mul continuous_const)).continuousOn fun r hr ↦
        (by positivity [hr m n] : (0 : ℝ) < 1 + r m n * τ⁻¹).ne') _
  refine ContinuousOn.add (ContinuousOn.add (continuous_rateTxCost B σSq H).continuousOn ?_) ?_
  · exact continuousOn_finset_sum _ fun n _ ↦ continuousOn_finset_sum _ fun u _ ↦
      continuousOn_finset_sum _ fun s _ ↦
        ((continuous_const.mul (hcoord s n)).continuousOn).mul (hlog _ n)
  · exact continuousOn_finset_sum _ fun n _ ↦
      ((continuousOn_finset_sum _ fun m _ ↦ hlog m n).pow K).div_const _

/-- MM Convergence Condition 1 (Appendix B, line 775): continuity of
`r ↦ mmSurrogateObjective ... r₀ r` on the nonnegative orthant. -/
theorem continuousOn_mmSurrogateObjective {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (L K : ℕ) (τ : ℝ)
    (r₀ : Fin M → Fin N → ℝ) :
    ContinuousOn (fun r ↦ mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r)
      {r : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r m n} := by
  simp_rw [mmSurrogateObjective, bilinearQuadraticMajorizer_def]
  have hcoord : ∀ m n, Continuous (fun r : Fin M → Fin N → ℝ ↦ r m n) :=
    fun m n ↦ (continuous_apply n).comp (continuous_apply m)
  refine ContinuousOn.add (ContinuousOn.add (continuous_rateTxCost B σSq H).continuousOn ?_) ?_
  · refine continuousOn_finset_sum _ fun n _ ↦ continuousOn_finset_sum _ fun u _ ↦
      continuousOn_finset_sum _ fun s _ ↦ ?_
    refine Continuous.continuousOn (continuous_const.mul (Continuous.add (Continuous.sub ?_ ?_) ?_))
    · exact continuous_const.mul (((hcoord s n).add (hcoord _ n)).pow 2)
    · exact continuous_const.mul (continuous_const.add (continuous_const.mul
        ((((hcoord s n).sub continuous_const).sub (hcoord _ n)).add continuous_const)))
    · exact continuous_const.mul (hcoord s n)
  · exact continuousOn_finset_sum _ fun n _ ↦ ((continuousOn_finset_sum _ fun m _ ↦
      ((continuous_const.mul (hcoord m n)).add continuous_const).continuousOn).pow K).div_const _

/-- Joint continuity of `mmSurrogateObjective` in `(r, r₀)` on the product of nonnegative
orthants for `0 < τ`. -/
theorem continuousOn_mmSurrogateObjective_prod {M N : ℕ} (B σSq : ℝ) (H : Fin M → Fin N → ℝ)
    (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ) (L K : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn
      (fun p : (Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ) ↦
        mmSurrogateObjective B σSq H rankOn lam L K τ p.2 p.1)
      ({r : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r m n} ×ˢ
        {r₀ : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r₀ m n}) := by
  let S := {r : Fin M → Fin N → ℝ | ∀ m n, 0 ≤ r m n}
  have hr : ∀ m n, Continuous (fun p : (Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ) ↦ p.1 m n) :=
    fun m n ↦ (continuous_apply n).comp ((continuous_apply m).comp continuous_fst)
  have hr₀ : ∀ m n, Continuous (fun p : (Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ) ↦ p.2 m n) :=
    fun m n ↦ (continuous_apply n).comp ((continuous_apply m).comp continuous_snd)
  have hden : ∀ m n, ∀ p ∈ S ×ˢ S, (p.2 m n + τ) * Real.log (1 + τ⁻¹) ≠ 0 := fun m n p hp ↦
    (mul_pos (by linarith [hp.2 m n]) (Real.log_pos (by linarith [inv_pos.mpr hτ]))).ne'
  have hw : ∀ m n, ContinuousOn
      (fun p : (Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ) ↦ reweightW τ (p.2 m n)) (S ×ˢ S) := by
    intro m n; simp_rw [reweightW_def]
    exact ContinuousOn.inv₀ (((hr₀ m n).add continuous_const).mul continuous_const).continuousOn
      (hden m n)
  have halpha : ∀ m n, ContinuousOn
      (fun p : (Fin M → Fin N → ℝ) × (Fin M → Fin N → ℝ) ↦ reweightAlpha τ (p.2 m n)) (S ×ˢ S) := by
    intro m n; simp_rw [reweightAlpha_def]
    refine ContinuousOn.div (ContinuousOn.sub
      (((hr₀ m n).add continuous_const).continuousOn.mul
        (ContinuousOn.log (continuous_const.add (continuous_const.mul (hr₀ m n))).continuousOn
          fun p hp ↦ (by positivity [hp.2 m n] : (0 : ℝ) < 1 + τ⁻¹ * p.2 m n).ne'))
      (hr₀ m n).continuousOn)
      (((hr₀ m n).add continuous_const).mul continuous_const).continuousOn (hden m n)
  simp_rw [mmSurrogateObjective, bilinearQuadraticMajorizer_def]
  refine ContinuousOn.add (ContinuousOn.add
    ((continuous_rateTxCost B σSq H).comp continuous_fst).continuousOn ?_) ?_
  · refine continuousOn_finset_sum _ fun n _ ↦ continuousOn_finset_sum _ fun u _ ↦
      continuousOn_finset_sum _ fun s _ ↦ ?_
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_)
    · exact (continuousOn_const.mul (hw _ n)).mul (((hr s n).add (hr _ n)).pow 2).continuousOn
    · exact (continuousOn_const.mul (hw _ n)).mul (((((hr₀ s n).sub (hr₀ _ n)).pow 2).add
        ((continuous_const.mul ((hr₀ s n).sub (hr₀ _ n))).mul
          ((((hr s n).sub (hr₀ s n)).sub (hr _ n)).add (hr₀ _ n))))).continuousOn
    · exact (halpha _ n).mul (hr s n).continuousOn
  · exact continuousOn_finset_sum _ fun n _ ↦ ((continuousOn_finset_sum _ fun m _ ↦
      ((hw m n).mul (hr m n).continuousOn).add (halpha m n)).pow K).div_const _

private theorem hasFDerivAt_logL0Approx_coord {M N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {r₀ : Fin M → Fin N → ℝ} (hr₀ : ∀ m n, 0 ≤ r₀ m n) (m : Fin M) (n : Fin N) :
    HasFDerivAt (fun r : Fin M → Fin N → ℝ ↦ logL0Approx τ (r m n))
      (reweightW τ (r₀ m n) • coordProj m n) r₀ := by
  have h1 : HasFDerivAt (fun r : Fin M → Fin N → ℝ ↦ 1 + r m n * τ⁻¹)
      (τ⁻¹ • coordProj m n) r₀ := by
    simpa [smul_eq_mul, mul_comm] using
      (((hasFDerivAt_coordProj m n r₀).mul_const τ⁻¹).const_add (1 : ℝ))
  have h2 := h1.log (by positivity [hr₀ m n] : (0 : ℝ) < 1 + r₀ m n * τ⁻¹).ne'
  have h3 : HasFDerivAt (fun r : Fin M → Fin N → ℝ ↦ logL0Approx τ (r m n))
      ((Real.log (1 + τ⁻¹))⁻¹ • ((1 + r₀ m n * τ⁻¹)⁻¹ • (τ⁻¹ • coordProj m n))) r₀ := by
    simpa [logL0Approx_def, div_eq_inv_mul] using h2.const_mul (Real.log (1 + τ⁻¹))⁻¹
  have hcoeff : (Real.log (1 + τ⁻¹))⁻¹ * ((1 + r₀ m n * τ⁻¹)⁻¹ * τ⁻¹) =
      reweightW τ (r₀ m n) := by
    rw [reweightW_def]
    have hmul : (1 + r₀ m n * τ⁻¹) * τ = r₀ m n + τ := by field_simp [hτ.ne']; ring
    calc
      (Real.log (1 + τ⁻¹))⁻¹ * ((1 + r₀ m n * τ⁻¹)⁻¹ * τ⁻¹) =
          (((1 + r₀ m n * τ⁻¹) * τ) * Real.log (1 + τ⁻¹))⁻¹ := by
        rw [mul_inv, mul_inv, mul_comm (Real.log (1 + τ⁻¹))⁻¹]
      _ = ((r₀ m n + τ) * Real.log (1 + τ⁻¹))⁻¹ := by rw [hmul]
  simpa [smul_smul, hcoeff] using h3

/-- MM Convergence Condition 3 (Appendix B, line 778): at any anchor `r₀` in the nonnegative
orthant, `smoothedObjective` and `r ↦ mmSurrogateObjective ... r₀ r` have the exact same
Fréchet derivative at `r₀`. -/
theorem hasFDerivAt_smoothedObjective_eq_mmSurrogateObjective {M N : ℕ} (B σSq : ℝ)
    (H : Fin M → Fin N → ℝ) (rankOn : Fin N → Equiv.Perm (Fin M)) (lam : Fin M → ℝ)
    (L K : ℕ) {τ : ℝ} (hτ : 0 < τ) {r₀ : Fin M → Fin N → ℝ} (hr₀ : ∀ m n, 0 ≤ r₀ m n) :
    ∃ f' : (Fin M → Fin N → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (smoothedObjective B σSq H rankOn lam L K τ) f' r₀ ∧
      HasFDerivAt (fun r ↦ mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r) f' r₀ := by
  have htx : ∃ ftx' : (Fin M → Fin N → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (rateTxCost B σSq H) ftx' r₀ := by
    refine ⟨∑ n : Fin N, ∑ m : Fin M, (invGainTail σSq H m n *
      ((2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r₀ s n) / B) * Real.log 2 * B⁻¹)) •
      (∑ s ∈ Finset.Iic m, coordProj s n), ?_⟩
    unfold rateTxCost
    refine hasFDerivAt_finset_sum _ fun n _ ↦ hasFDerivAt_finset_sum _ fun m _ ↦ ?_
    have hsum : HasFDerivAt (fun r : Fin M → Fin N → ℝ ↦ (∑ s ∈ Finset.Iic m, r s n) / B)
        (B⁻¹ • (∑ s ∈ Finset.Iic m, coordProj s n)) r₀ := by
      simpa [div_eq_inv_mul] using
        (hasFDerivAt_finset_sum _ fun s _ ↦ hasFDerivAt_coordProj s n r₀).const_mul B⁻¹
    have hexp : HasFDerivAt (fun r : Fin M → Fin N → ℝ ↦
        Real.exp (Real.log 2 * ((∑ s ∈ Finset.Iic m, r s n) / B)))
        ((Real.exp (Real.log 2 * ((∑ s ∈ Finset.Iic m, r₀ s n) / B)) * Real.log 2 * B⁻¹) •
          (∑ s ∈ Finset.Iic m, coordProj s n)) r₀ := by
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using (hsum.const_mul (Real.log 2)).exp
    have heq : (fun r : Fin M → Fin N → ℝ ↦
        invGainTail σSq H m n * (2 : ℝ) ^ ((∑ s ∈ Finset.Iic m, r s n) / B)) =
        fun r ↦ invGainTail σSq H m n * Real.exp (Real.log 2 * ((∑ s ∈ Finset.Iic m, r s n) / B)) :=
      by ext r; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]; simpa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), smul_smul, mul_assoc] using
      hexp.const_mul (invGainTail σSq H m n)
  let f2' : (Fin M → Fin N → ℝ) →L[ℝ] ℝ :=
    ∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
      lam u • (logL0Approx τ (r₀ (rankOn n u) n) • coordProj s n +
        (r₀ s n * reweightW τ (r₀ (rankOn n u) n)) • coordProj (rankOn n u) n)
  have hf2_smooth : HasFDerivAt
      (fun r : Fin M → Fin N → ℝ ↦ ∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
        lam u * r s n * logL0Approx τ (r (rankOn n u) n)) f2' r₀ := by
    refine hasFDerivAt_finset_sum _ fun n _ ↦ hasFDerivAt_finset_sum _ fun u _ ↦
      hasFDerivAt_finset_sum _ fun s _ ↦ ?_
    have hprod :=
      (hasFDerivAt_coordProj s n r₀).mul (hasFDerivAt_logL0Approx_coord hτ hr₀ (rankOn n u) n)
    convert hprod.const_mul (lam u) using 1
    · ext r; simp [mul_assoc]
    · ext v; simp; ring
  have hf2_mm : HasFDerivAt
      (fun r : Fin M → Fin N → ℝ ↦ ∑ n : Fin N, ∑ u : Fin M, ∑ s ∈ Finset.Iic (rankOn n u),
        lam u * bilinearQuadraticMajorizer τ (r₀ s n) (r₀ (rankOn n u) n)
          (r s n) (r (rankOn n u) n)) f2' r₀ := by
    refine hasFDerivAt_finset_sum _ fun n _ ↦ hasFDerivAt_finset_sum _ fun u _ ↦
      hasFDerivAt_finset_sum _ fun s _ ↦ ?_
    have hsum_sq : HasFDerivAt (fun r : Fin M → Fin N → ℝ ↦ (r s n + r (rankOn n u) n) ^ 2)
        ((2 * (r₀ s n + r₀ (rankOn n u) n)) • (coordProj s n + coordProj (rankOn n u) n)) r₀ := by
      have hp :=
        ((hasFDerivAt_coordProj s n r₀).add (hasFDerivAt_coordProj (rankOn n u) n r₀)).pow 2
      convert hp using 1; ext v; simp [smul_eq_mul]; ring
    have hlin : HasFDerivAt
        (fun r : Fin M → Fin N → ℝ ↦ (r₀ s n - r₀ (rankOn n u) n) ^ 2 +
          2 * (r₀ s n - r₀ (rankOn n u) n) *
            (r s n - r₀ s n - r (rankOn n u) n + r₀ (rankOn n u) n))
        ((2 * (r₀ s n - r₀ (rankOn n u) n)) • (coordProj s n - coordProj (rankOn n u) n)) r₀ := by
      have hd := (((hasFDerivAt_coordProj s n r₀).sub_const (r₀ s n)).sub
        (hasFDerivAt_coordProj (rankOn n u) n r₀)).add_const (r₀ (rankOn n u) n)
      simpa using (hd.const_mul (2 * (r₀ s n - r₀ (rankOn n u) n))).const_add
        ((r₀ s n - r₀ (rankOn n u) n) ^ 2)
    have hbqm := ((hsum_sq.const_mul (0.25 * reweightW τ (r₀ (rankOn n u) n))).sub
      (hlin.const_mul (0.25 * reweightW τ (r₀ (rankOn n u) n)))).add
      ((hasFDerivAt_coordProj s n r₀).const_mul (reweightAlpha τ (r₀ (rankOn n u) n)))
    convert hbqm.const_mul (lam u) using 1
    · ext r; simp [bilinearQuadraticMajorizer_def]
    · ext v; simp only [smul_apply, add_apply, sub_apply, smul_add, smul_eq_mul]
      rw [(logL0Approx_eq_affine_iff hτ (hr₀ _ n) (hr₀ _ n)).2 rfl]; ring
  let f3' : (Fin M → Fin N → ℝ) →L[ℝ] ℝ := ∑ n : Fin N,
    (((K : ℝ) * (∑ m : Fin M, logL0Approx τ (r₀ m n)) ^ (K - 1)) / ((L : ℝ) + 0.5) ^ K) •
      (∑ m : Fin M, reweightW τ (r₀ m n) • coordProj m n)
  have hf3_smooth : HasFDerivAt
      (fun r : Fin M → Fin N → ℝ ↦
        ∑ n : Fin N, (∑ m : Fin M, logL0Approx τ (r m n)) ^ K / ((L : ℝ) + 0.5) ^ K) f3' r₀ := by
    refine hasFDerivAt_finset_sum _ fun n _ ↦ ?_
    have hpow :=
      (hasFDerivAt_finset_sum Finset.univ fun m _ ↦ hasFDerivAt_logL0Approx_coord hτ hr₀ m n).pow K
    simpa [div_eq_inv_mul, smul_smul] using hpow.const_mul (((L : ℝ) + 0.5) ^ K)⁻¹
  have hf3_mm : HasFDerivAt
      (fun r : Fin M → Fin N → ℝ ↦ ∑ n : Fin N,
        (∑ m : Fin M, (reweightW τ (r₀ m n) * r m n + reweightAlpha τ (r₀ m n))) ^ K /
          ((L : ℝ) + 0.5) ^ K) f3' r₀ := by
    refine hasFDerivAt_finset_sum _ fun n _ ↦ ?_
    have hsum : HasFDerivAt
        (fun r : Fin M → Fin N → ℝ ↦
          ∑ m : Fin M, (reweightW τ (r₀ m n) * r m n + reweightAlpha τ (r₀ m n)))
        (∑ m : Fin M, reweightW τ (r₀ m n) • coordProj m n) r₀ :=
      hasFDerivAt_finset_sum _ fun m _ ↦
        ((hasFDerivAt_coordProj m n r₀).const_mul (reweightW τ (r₀ m n))).add_const _
    convert (hsum.pow K).const_mul (((L : ℝ) + 0.5) ^ K)⁻¹ using 1
    · ext r; rw [div_eq_inv_mul, mul_comm]
    · ext v
      have hsum_eq : (∑ m : Fin M, (reweightW τ (r₀ m n) * r₀ m n + reweightAlpha τ (r₀ m n))) =
          ∑ m : Fin M, logL0Approx τ (r₀ m n) :=
        Finset.sum_congr rfl fun m _ ↦
          ((logL0Approx_eq_affine_iff hτ (hr₀ m n) (hr₀ m n)).2 rfl).symm
      simp only [FunLike.coe_smul, sum_apply, Pi.smul_apply, smul_eq_mul, hsum_eq]; ring
  rcases htx with ⟨ftx', hftx⟩
  refine ⟨ftx' + f2' + f3', ?_, ?_⟩
  · unfold smoothedObjective; exact (hftx.add hf2_smooth).add hf3_smooth
  · unfold mmSurrogateObjective; exact (hftx.add hf2_mm).add hf3_mm

/-- Uniqueness corollary: any Fréchet derivatives `f₁'` of `smoothedObjective` and `f₂'` of
`r ↦ mmSurrogateObjective ... r₀ r` at `r₀ ∈ {r | ∀ m n, 0 ≤ r m n}` are equal. -/
theorem fderiv_smoothedObjective_eq_mmSurrogateObjective {M N : ℕ} {B σSq : ℝ}
    {H : Fin M → Fin N → ℝ} {rankOn : Fin N → Equiv.Perm (Fin M)} {lam : Fin M → ℝ}
    {L K : ℕ} {τ : ℝ} (hτ : 0 < τ) {r₀ : Fin M → Fin N → ℝ} (hr₀ : ∀ m n, 0 ≤ r₀ m n)
    {f₁' f₂' : (Fin M → Fin N → ℝ) →L[ℝ] ℝ}
    (hf₁ : HasFDerivAt (smoothedObjective B σSq H rankOn lam L K τ) f₁' r₀)
    (hf₂ : HasFDerivAt (fun r ↦ mmSurrogateObjective B σSq H rankOn lam L K τ r₀ r) f₂' r₀) :
    f₁' = f₂' := by
  rcases hasFDerivAt_smoothedObjective_eq_mmSurrogateObjective B σSq H rankOn lam L K hτ hr₀ with
    ⟨f', hf'₁, hf'₂⟩
  exact (hf₁.unique hf'₁).trans (hf₂.unique hf'₂).symm

end MajorizationAndConvexity

end Papers.arxiv_1803_04651
