module

public import Papers.arxiv_1806_06060.Interpolative

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Instances.Nat

/-!
# Properties, Counterexamples, and Two-Ideal Generalization of the Interpolative Procedure

Properties of Matter's interpolative nonlinear ideal procedure `NormedNonlinearIdeal.interp`:
monotonicity in $\theta$, injective hull inclusion $\mathfrak{A}^L_{\mathrm{inj}} \le
\mathfrak{A}^L_\theta$, iteration law, $\theta = 0$ comparison with the injective hull (Banach
counterexample on $\mathfrak{G}^L$ and equality under `HasLipLeftIdeal`), completeness
counterexample on $\mathfrak{F}^L$, and the two-ideal procedure
$(\mathfrak{A}^L, \mathfrak{B}^L)_\theta$.

## Main declarations

- `NormedNonlinearIdeal.interp_mono`,
  `NormedNonlinearIdeal.interp_pnorm_anti`,
  `NormedNonlinearIdeal.inj_le_interp`,
  `NormedNonlinearIdeal.interp_pnorm_le_inj`,
  `NormedNonlinearIdeal.interp_interp_le`,
  `NormedNonlinearIdeal.interp_interp_pnorm_le`.
- `NormedNonlinearIdeal.inj_le_interp_zero`,
  `NormedNonlinearIdeal.interp_zero_pnorm_le_inj`,
  `not_interp_zero_le_inj_approximable`,
  `LipOp.compLipOp`, `NormedNonlinearIdeal.HasLipLeftIdeal`,
  `NormedNonlinearIdeal.interp_zero_mem_iff_of_hasLipLeftIdeal`,
  `NormedNonlinearIdeal.interp_zero_pnorm_eq_of_hasLipLeftIdeal`.
- `not_isComplete_finiteRankNonlinearIdeal_interp_zero`.
- `IsTwoIdealInterpFactor`, `twoIdealInterpMem`,
  `twoIdealInterpValueSet`, `twoIdealInterpNorm`,
  `twoIdealInterpNorm_le_of_factor`, `le_twoIdealInterpNorm_iff`,
  `twoIdealInterpNorm_nonneg`, `norm_le_twoIdealInterpNorm`,
  `allLipIdeal`, `kuratowskiEmb`,
  `norm_kuratowskiEmb_sub`, `norm_kuratowskiEmb_le_one`,
  `twoIdealInterp_allLip_mem_iff`, `twoIdealInterpNorm_allLip_eq`.

## Source correspondence

- `main.tex` (`arXiv:1806.06060v1`), Subsections 3.3–3.4:
  - Proposition 20 (line 769):
    `not_isComplete_finiteRankNonlinearIdeal_interp_zero`.
  - Remark 5 (lines 834–836): `inj_le_interp_zero`, `interp_zero_pnorm_le_inj`,
    `not_interp_zero_le_inj_approximable`, `HasLipLeftIdeal`,
    `interp_zero_mem_iff_of_hasLipLeftIdeal`, `interp_zero_pnorm_eq_of_hasLipLeftIdeal`.
  - Proposition 21 (lines 839–889, Eqs. (16)–(17)):
    `interp_mono`, `interp_pnorm_anti`, `inj_le_interp`, `interp_pnorm_le_inj`,
    `interp_interp_le`, `interp_interp_pnorm_le`.
  - Remark 7 (lines 1140–1152, Eq. (27)): `IsTwoIdealInterpFactor`
    through `twoIdealInterpNorm_allLip_eq`.

## Formalization notes

- Proposition 20 (`main.tex:769–771`) requires the starting ideal to be complete;
  `not_isComplete_finiteRankNonlinearIdeal_interp_zero` refutes completeness on
  `finiteRankNonlinearIdeal.withLipNorm`.
- Remark 5 (`main.tex:834–836`) asserts $\mathfrak{A}^L_0 = \mathfrak{A}^L_{\mathrm{inj}}$
  unconditionally; `not_interp_zero_le_inj_approximable` gives a Banach nonlinear ideal
  counterexample on `approximableNonlinearIdeal`, and `HasLipLeftIdeal` provides the sharp
  sufficient condition.
-/

public section

noncomputable section

open Filter Finset Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1806_06060

/-! ### 1. Monotonicity, injective hull inclusion, and iteration -/

private lemma isInterpolativeFactor_mono {A : NormedNonlinearIdeal}
    {θ₁ θ₂ : ℝ} (hθ₁1 : θ₁ < 1) (hθ₂1 : θ₂ < 1) (hθ : θ₁ ≤ θ₂)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    {G : RealBanachSpace} {S : LipOp X G} (hw : IsInterpolativeFactor A θ₁ T G S) :
    ∃ S' : LipOp X G, IsInterpolativeFactor A θ₂ T G S' ∧
      A.pnorm S' ^ (1 - θ₂) ≤ A.pnorm S ^ (1 - θ₁) := by
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.2 hθ₁1
  have h1θ₂ : 0 < 1 - θ₂ := sub_pos.2 hθ₂1
  obtain ⟨hS, hdom⟩ := hw
  by_cases hS0 : ‖S‖ = 0
  · refine ⟨0, ⟨A.zero_mem X G, fun x' x'' ↦ ?_⟩, ?_⟩
    · simpa [norm_eq_zero.1 hS0, Real.zero_rpow h1θ₁.ne', Real.zero_rpow h1θ₂.ne'] using hdom x' x''
    · simp only [A.pnorm_zero, Real.zero_rpow h1θ₂.ne']
      exact Real.rpow_nonneg (A.pnorm_nonneg hS) _
  · have hApos : 0 < A.pnorm S :=
      (lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS0)).trans_le (A.norm_le_pnorm hS)
    let c : ℝ := ‖S‖ ^ ((θ₂ - θ₁) / (1 - θ₂))
    let S' : LipOp X G := c • S
    have hc0 : 0 ≤ c := Real.rpow_nonneg (norm_nonneg S) _
    have hc_pow : c ^ (1 - θ₂) = ‖S‖ ^ (θ₂ - θ₁) := by
      dsimp [c]; rw [← Real.rpow_mul (norm_nonneg S), div_mul_cancel₀ _ h1θ₂.ne']
    refine ⟨S', ⟨A.smul_mem c hS, fun x' x'' ↦ ?_⟩, ?_⟩
    · have hS'_diff : ‖S' x' - S' x''‖ = c * ‖S x' - S x''‖ := by
        simp only [S', LipOp.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      by_cases hdiff0 : ‖S x' - S x''‖ = 0
      · have hd := hdom x' x''; rw [hdiff0, Real.zero_rpow h1θ₁.ne', zero_mul] at hd
        simpa [hS'_diff, hdiff0, Real.zero_rpow h1θ₂.ne'] using hd
      · have hdiff_pos : 0 < ‖S x' - S x''‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdiff0)
        have hdist_pos : 0 < dist x' x'' := by
          have hle := S.norm_sub_le_norm_mul_dist x' x''; by_contra! hnp
          rw [le_antisymm hnp dist_nonneg, mul_zero] at hle; linarith
        have hSdiff_le : ‖S x' - S x''‖ ^ (θ₂ - θ₁) ≤
            ‖S‖ ^ (θ₂ - θ₁) * dist x' x'' ^ (θ₂ - θ₁) := by
          rw [← Real.mul_rpow (norm_nonneg S) dist_nonneg]
          exact Real.rpow_le_rpow (norm_nonneg _) (S.norm_sub_le_norm_mul_dist x' x'')
            (sub_nonneg.2 hθ)
        calc ‖T x' - T x''‖ ≤ ‖S x' - S x''‖ ^ (1 - θ₁) * dist x' x'' ^ θ₁ := hdom x' x''
          _ = (‖S x' - S x''‖ ^ (1 - θ₂) * ‖S x' - S x''‖ ^ (θ₂ - θ₁)) * dist x' x'' ^ θ₁ := by
            rw [← Real.rpow_add hdiff_pos, show (1 - θ₂) + (θ₂ - θ₁) = 1 - θ₁ by ring]
          _ ≤ (‖S x' - S x''‖ ^ (1 - θ₂) * (‖S‖ ^ (θ₂ - θ₁) * dist x' x'' ^ (θ₂ - θ₁))) *
              dist x' x'' ^ θ₁ := by gcongr
          _ = ‖S' x' - S' x''‖ ^ (1 - θ₂) * dist x' x'' ^ θ₂ := by
            rw [hS'_diff, Real.mul_rpow hc0 (norm_nonneg _), hc_pow]
            calc _ = (‖S‖ ^ (θ₂ - θ₁) * ‖S x' - S x''‖ ^ (1 - θ₂)) *
                    (dist x' x'' ^ (θ₂ - θ₁) * dist x' x'' ^ θ₁) := by ring
              _ = _ := by rw [← Real.rpow_add hdist_pos, sub_add_cancel]
    · rw [A.pnorm_smul c hS, abs_of_nonneg hc0, Real.mul_rpow hc0 (A.pnorm_nonneg hS), hc_pow]
      calc ‖S‖ ^ (θ₂ - θ₁) * A.pnorm S ^ (1 - θ₂)
          ≤ A.pnorm S ^ (θ₂ - θ₁) * A.pnorm S ^ (1 - θ₂) := by gcongr; exact A.norm_le_pnorm hS
        _ = A.pnorm S ^ (1 - θ₁) := by
          rw [← Real.rpow_add hApos, show (θ₂ - θ₁) + (1 - θ₂) = 1 - θ₁ by ring]

/-- Proposition 21 `(a)` (`main.tex:839-846`): monotonicity of the interpolative ideal in the
parameter $\theta$: $\mathfrak{A}^L_{\theta_1} \le \mathfrak{A}^L_{\theta_2}$ for
$0 \le \theta_1 \le \theta_2 < 1$. -/
theorem NormedNonlinearIdeal.interp_mono (A : NormedNonlinearIdeal)
    {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1) (hθ₂0 : 0 ≤ θ₂) (hθ₂1 : θ₂ < 1)
    (hθ : θ₁ ≤ θ₂) :
    (A.interp θ₁ hθ₁0 hθ₁1).toNonlinearIdeal ≤ (A.interp θ₂ hθ₂0 hθ₂1).toNonlinearIdeal := by
  intro X F T hT; rw [NormedNonlinearIdeal.interp_mem_iff] at hT ⊢
  obtain ⟨G, S, hw⟩ := hT
  obtain ⟨S', hw', -⟩ := isInterpolativeFactor_mono hθ₁1 hθ₂1 hθ hw
  exact ⟨G, S', hw'⟩

/-- Proposition 21 `(a)` (`main.tex:839-855`): antitonicity of the interpolative norm in the
parameter $\theta$: $\mathbf{A}^L_{\theta_2}(T) \le \mathbf{A}^L_{\theta_1}(T)$ for
$T \in \mathfrak{A}^L_{\theta_1}(X, F)$ and $0 \le \theta_1 \le \theta_2 < 1$. -/
theorem NormedNonlinearIdeal.interp_pnorm_anti (A : NormedNonlinearIdeal)
    {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1) (hθ₂0 : 0 ≤ θ₂) (hθ₂1 : θ₂ < 1)
    (hθ : θ₁ ≤ θ₂) {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : (A.interp θ₁ hθ₁0 hθ₁1).mem T) :
    (A.interp θ₂ hθ₂0 hθ₂1).pnorm T ≤ (A.interp θ₁ hθ₁0 hθ₁1).pnorm T := by
  rw [NormedNonlinearIdeal.interp_mem_iff] at hT
  rw [NormedNonlinearIdeal.interp_pnorm_eq, NormedNonlinearIdeal.interp_pnorm_eq,
    le_interpNorm_iff hT]
  intro G S hw; obtain ⟨S', hw', hle⟩ := isInterpolativeFactor_mono hθ₁1 hθ₂1 hθ hw
  exact (interpNorm_le_of_factor hw').trans hle

private lemma isInterpolativeFactor_of_inj (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : A.inj.mem T) :
    ∃ (G : RealBanachSpace) (S : LipOp X G),
      IsInterpolativeFactor A θ T G S ∧ A.pnorm S ^ (1 - θ) ≤ A.inj.pnorm T := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  let Tinj : LipOp X (banachInj F) := T.compLeft (injEmb F).toContinuousLinearMap
  have hTinj_mem : A.mem Tinj := (A.toNonlinearIdeal.mem_inj_iff T).1 hT
  have hTinj_diff : ∀ x' x'' : X, ‖Tinj x' - Tinj x''‖ = ‖T x' - T x''‖ := fun x' x'' ↦ by
    simp only [Tinj, LipOp.compLeft_apply, LinearIsometry.coe_toContinuousLinearMap,
      ← map_sub, (injEmb F).norm_map]
  by_cases hT0 : ‖T‖ = 0
  · refine ⟨realBanach, 0, ⟨A.zero_mem X realBanach, fun x' x'' ↦ ?_⟩, ?_⟩
    · simp [norm_eq_zero.1 hT0, Real.zero_rpow h1θ.ne']
    · simp only [A.pnorm_zero, Real.zero_rpow h1θ.ne']; exact A.inj.pnorm_nonneg hT
  · have hAinj_pos : 0 < A.inj.pnorm T :=
      (lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)).trans_le (A.inj.norm_le_pnorm hT)
    let c : ℝ := ‖T‖ ^ (θ / (1 - θ))
    let S : LipOp X (banachInj F) := c • Tinj
    have hc0 : 0 ≤ c := Real.rpow_nonneg (norm_nonneg T) _
    have hc_pow : c ^ (1 - θ) = ‖T‖ ^ θ := by
      dsimp [c]; rw [← Real.rpow_mul (norm_nonneg T), div_mul_cancel₀ θ h1θ.ne']
    refine ⟨banachInj F, S, ⟨A.smul_mem c hTinj_mem, fun x' x'' ↦ ?_⟩, ?_⟩
    · have hS_diff : ‖S x' - S x''‖ = c * ‖T x' - T x''‖ := by
        simp only [S, LipOp.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hc0, hTinj_diff]
      by_cases hdiff0 : ‖T x' - T x''‖ = 0
      · rw [hdiff0]
        exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg dist_nonneg _)
      · have hdiff_pos : 0 < ‖T x' - T x''‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdiff0)
        have hTle : ‖T x' - T x''‖ ≤ ‖T‖ * dist x' x'' := T.norm_sub_le_norm_mul_dist x' x''
        calc
          ‖T x' - T x''‖ = ‖T x' - T x''‖ ^ θ * ‖T x' - T x''‖ ^ (1 - θ) := by
            rw [← Real.rpow_add hdiff_pos, add_sub_cancel, Real.rpow_one]
          _ ≤ (‖T‖ * dist x' x'') ^ θ * ‖T x' - T x''‖ ^ (1 - θ) := by gcongr
          _ = ‖S x' - S x''‖ ^ (1 - θ) * dist x' x'' ^ θ := by
            rw [Real.mul_rpow (norm_nonneg T) dist_nonneg, hS_diff,
              Real.mul_rpow hc0 (norm_nonneg _), hc_pow]; ring
    · rw [A.pnorm_smul c hTinj_mem, abs_of_nonneg hc0,
        Real.mul_rpow hc0 (A.pnorm_nonneg hTinj_mem), hc_pow, (A.inj_pnorm_eq T).symm]
      calc
        ‖T‖ ^ θ * A.inj.pnorm T ^ (1 - θ)
          ≤ A.inj.pnorm T ^ θ * A.inj.pnorm T ^ (1 - θ) := by gcongr; exact A.inj.norm_le_pnorm hT
        _ = A.inj.pnorm T := by rw [← Real.rpow_add hAinj_pos, add_sub_cancel, Real.rpow_one]

/-- Proposition 21 `(b)` (`main.tex:839-846`): every operator in the injective hull
$\mathfrak{A}^L_{\mathrm{inj}}$ belongs to the interpolative ideal $\mathfrak{A}^L_\theta$ for
$0 \le \theta < 1$. -/
theorem NormedNonlinearIdeal.inj_le_interp (A : NormedNonlinearIdeal)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    A.inj.toNonlinearIdeal ≤ (A.interp θ hθ0 hθ1).toNonlinearIdeal := by
  intro X F T hT; rw [NormedNonlinearIdeal.interp_mem_iff]
  obtain ⟨G, S, hw, -⟩ := isInterpolativeFactor_of_inj A hθ0 hθ1 hT; exact ⟨G, S, hw⟩

/-- Proposition 21 `(b)` (`main.tex:839-868`): on $\mathfrak{A}^L_{\mathrm{inj}}(X, F)$, the
interpolative norm satisfies $\mathbf{A}^L_\theta(T) \le \mathbf{A}^L_{\mathrm{inj}}(T)$ for
$0 \le \theta < 1$. -/
theorem NormedNonlinearIdeal.interp_pnorm_le_inj (A : NormedNonlinearIdeal)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F} (hT : A.inj.mem T) :
    (A.interp θ hθ0 hθ1).pnorm T ≤ A.inj.pnorm T := by
  rw [NormedNonlinearIdeal.interp_pnorm_eq]
  obtain ⟨G, S, hw, hle⟩ := isInterpolativeFactor_of_inj A hθ0 hθ1 hT
  exact (interpNorm_le_of_factor hw).trans hle

private lemma isInterpolativeFactor_iter {A : NormedNonlinearIdeal}
    {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1) (_hθ₂0 : 0 ≤ θ₂) (hθ₂1 : θ₂ < 1)
    {X : PointedMetricSpace} {F G G' : RealBanachSpace}
    {T : LipOp X F} {S : LipOp X G} {R : LipOp X G'}
    (hT : IsInterpolativeFactor (A.interp θ₁ hθ₁0 hθ₁1) θ₂ T G S)
    (hS : IsInterpolativeFactor A θ₁ S G' R) :
    IsInterpolativeFactor A (θ₁ + θ₂ - θ₁ * θ₂) T G' R := by
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.2 hθ₁1
  have h1θ₂ : 0 < 1 - θ₂ := sub_pos.2 hθ₂1
  refine ⟨hS.1, fun x' x'' ↦ ?_⟩
  by_cases hd0 : dist x' x'' = 0
  · have hR0 : ‖R x' - R x''‖ = 0 :=
      le_antisymm ((R.norm_sub_le_norm_mul_dist x' x'').trans_eq (by rw [hd0, mul_zero]))
        (norm_nonneg _)
    have hS0 : ‖S x' - S x''‖ = 0 :=
      le_antisymm ((hS.2 x' x'').trans_eq (by rw [hR0, Real.zero_rpow h1θ₁.ne', zero_mul]))
        (norm_nonneg _)
    have hT0 : ‖T x' - T x''‖ = 0 :=
      le_antisymm ((hT.2 x' x'').trans_eq (by rw [hS0, Real.zero_rpow h1θ₂.ne', zero_mul]))
        (norm_nonneg _)
    rw [hT0]; exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg dist_nonneg _)
  · have hdpos : 0 < dist x' x'' := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    calc ‖T x' - T x''‖ ≤ ‖S x' - S x''‖ ^ (1 - θ₂) * dist x' x'' ^ θ₂ := hT.2 x' x''
      _ ≤ (‖R x' - R x''‖ ^ (1 - θ₁) * dist x' x'' ^ θ₁) ^ (1 - θ₂) * dist x' x'' ^ θ₂ := by
        gcongr; exact hS.2 x' x''
      _ = ‖R x' - R x''‖ ^ (1 - (θ₁ + θ₂ - θ₁ * θ₂)) * dist x' x'' ^ (θ₁ + θ₂ - θ₁ * θ₂) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg dist_nonneg _),
          mul_assoc, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul dist_nonneg,
          ← Real.rpow_add hdpos, show (1 - θ₁) * (1 - θ₂) = 1 - (θ₁ + θ₂ - θ₁ * θ₂) by ring,
          show θ₁ * (1 - θ₂) + θ₂ = θ₁ + θ₂ - θ₁ * θ₂ by ring]

/-- Proposition 21 `(c)` (`main.tex:839-846,869-889`, Eqs. (16)–(17)): iteration inclusion
for the interpolative ideal:
$(\mathfrak{A}^L_{\theta_1})_{\theta_2} \le \mathfrak{A}^L_{\theta_1+\theta_2-\theta_1\theta_2}$
for $0 \le \theta_1, \theta_2 < 1$. -/
theorem NormedNonlinearIdeal.interp_interp_le (A : NormedNonlinearIdeal)
    {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1) (hθ₂0 : 0 ≤ θ₂) (hθ₂1 : θ₂ < 1) :
    ((A.interp θ₁ hθ₁0 hθ₁1).interp θ₂ hθ₂0 hθ₂1).toNonlinearIdeal ≤
      (A.interp (θ₁ + θ₂ - θ₁ * θ₂) (by nlinarith) (by nlinarith)).toNonlinearIdeal := by
  intro X F T hT; rw [NormedNonlinearIdeal.interp_mem_iff] at hT ⊢
  obtain ⟨G, S, hT_wit⟩ := hT
  obtain ⟨G', R, hS_wit⟩ := (A.interp_mem_iff hθ₁0 hθ₁1 S).1 hT_wit.1
  exact ⟨G', R, isInterpolativeFactor_iter hθ₁0 hθ₁1 hθ₂0 hθ₂1 hT_wit hS_wit⟩

/-- Proposition 21 `(c)` (`main.tex:839-889`, Eqs. (16)–(17)): iteration norm inequality
$\mathbf{A}^L_{\theta_1+\theta_2-\theta_1\theta_2}(T) \le
(\mathbf{A}^L_{\theta_1})_{\theta_2}(T)$ on
$(\mathfrak{A}^L_{\theta_1})_{\theta_2}(X, F)$. -/
theorem NormedNonlinearIdeal.interp_interp_pnorm_le (A : NormedNonlinearIdeal)
    {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1) (hθ₂0 : 0 ≤ θ₂) (hθ₂1 : θ₂ < 1)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : ((A.interp θ₁ hθ₁0 hθ₁1).interp θ₂ hθ₂0 hθ₂1).mem T) :
    (A.interp (θ₁ + θ₂ - θ₁ * θ₂) (by nlinarith) (by nlinarith)).pnorm T ≤
      ((A.interp θ₁ hθ₁0 hθ₁1).interp θ₂ hθ₂0 hθ₂1).pnorm T := by
  have h1θ₂ : 0 < 1 - θ₂ := sub_pos.2 hθ₂1
  rw [NormedNonlinearIdeal.interp_mem_iff] at hT
  rw [NormedNonlinearIdeal.interp_pnorm_eq, NormedNonlinearIdeal.interp_pnorm_eq,
    le_interpNorm_iff hT]
  intro G S hT_wit; rw [NormedNonlinearIdeal.interp_pnorm_eq]
  have hS_mem : interpMem A θ₁ S := (A.interp_mem_iff hθ₁0 hθ₁1 S).1 hT_wit.1
  have hnn : 0 ≤ interpNorm A (θ₁ + θ₂ - θ₁ * θ₂) T := interpNorm_nonneg A _ T
  rw [← Real.rpow_inv_le_iff_of_pos hnn (interpNorm_nonneg A θ₁ S) h1θ₂,
    le_interpNorm_iff hS_mem]
  intro G' R hS_wit
  rw [Real.rpow_inv_le_iff_of_pos hnn (Real.rpow_nonneg (A.pnorm_nonneg hS_wit.1) _) h1θ₂,
    ← Real.rpow_mul (A.pnorm_nonneg hS_wit.1),
    show (1 - θ₁) * (1 - θ₂) = 1 - (θ₁ + θ₂ - θ₁ * θ₂) by ring]
  exact interpNorm_le_of_factor (isInterpolativeFactor_iter hθ₁0 hθ₁1 hθ₂0 hθ₂1 hT_wit hS_wit)

/-! ### 2. Comparison at $\theta = 0$: inclusion, Banach counterexample, and sharp repair -/

/-- Remark 5 (`main.tex:834-836`): unconditional inclusion
$\mathfrak{A}^L_{\mathrm{inj}} \le \mathfrak{A}^L_0$. -/
theorem NormedNonlinearIdeal.inj_le_interp_zero (A : NormedNonlinearIdeal) :
    A.inj.toNonlinearIdeal ≤ (A.interp 0 le_rfl zero_lt_one).toNonlinearIdeal :=
  A.inj_le_interp le_rfl zero_lt_one

/-- Remark 5 (`main.tex:834-836`): unconditional norm inequality
$\mathbf{A}^L_0(T) \le \mathbf{A}^L_{\mathrm{inj}}(T)$ on $\mathfrak{A}^L_{\mathrm{inj}}(X, F)$. -/
theorem NormedNonlinearIdeal.interp_zero_pnorm_le_inj (A : NormedNonlinearIdeal)
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F} (hT : A.inj.mem T) :
    (A.interp 0 le_rfl zero_lt_one).pnorm T ≤ A.inj.pnorm T :=
  A.interp_pnorm_le_inj le_rfl zero_lt_one hT

private lemma finiteRank_nat_diff_totallyBounded {E : RealBanachSpace}
    {U : LipOp (PointedMetricSpace.of ℕ 0) E} (hU : finiteRankNonlinearIdeal.mem U) :
    TotallyBounded (Set.range fun n : ℕ ↦ U (n + 1) - U n) := by
  rw [mem_finiteRankNonlinearIdeal_iff] at hU; obtain ⟨m, g, e, rfl⟩ := hU
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (-‖g j‖) ‖g j‖
  let Φ : (Fin m → ℝ) → E := fun c ↦ ∑ j : Fin m, c j • e j
  have hΦ : Continuous Φ := by
    have hsum : ∀ s : Finset (Fin m), Continuous (fun c : Fin m → ℝ ↦ ∑ j ∈ s, c j • e j) :=
      fun s ↦ Finset.induction_on s (by simpa using continuous_const)
        fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact
          ((continuous_apply a).smul continuous_const).add ih
    exact hsum Finset.univ
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine ((hK.image hΦ).totallyBounded).subset ?_
  rintro _ ⟨n, rfl⟩; refine ⟨fun j ↦ g j (n + 1) - g j n, fun j _ ↦ ?_, ?_⟩
  · rw [Set.mem_Icc, ← abs_le]
    have hdist : dist (n + 1 : ℕ) n = 1 := by rw [Nat.dist_eq]; push_cast; norm_num
    simpa [Real.norm_eq_abs, hdist] using (g j).norm_sub_le_norm_mul_dist (n + 1) n
  · have h1 : (∑ j : Fin m, rankOne (g j) (e j)) (n + 1) = ∑ j : Fin m, g j (n + 1) • e j := by
      rw [LipOp.finsetSum_apply]; rfl
    have h2 : (∑ j : Fin m, rankOne (g j) (e j)) n = ∑ j : Fin m, g j n • e j := by
      rw [LipOp.finsetSum_apply]; rfl
    dsimp only; rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _

private lemma approximable_nat_diff_totallyBounded {E : RealBanachSpace}
    {U : LipOp (PointedMetricSpace.of ℕ 0) E} (hU : approximableNonlinearIdeal.mem U) :
    TotallyBounded (Set.range fun n : ℕ ↦ U (n + 1) - U n) := by
  rw [Metric.totallyBounded_iff]; intro ε hε
  rw [mem_approximableNonlinearIdeal_iff_seq] at hU; obtain ⟨u, hu_fin, hu_lim⟩ := hU
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hu_lim (ε / 2) (half_pos hε)
  have hUk : ‖U - u k‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hk k le_rfl
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    (Metric.totallyBounded_iff.1 (finiteRank_nat_diff_totallyBounded (hu_fin k)))
      (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩; rintro _ ⟨n, rfl⟩
  have hmem := ht_cov ⟨n, rfl⟩; rw [Set.mem_iUnion₂] at hmem ⊢
  obtain ⟨y, hy_t, hy_ball⟩ := hmem; refine ⟨y, hy_t, ?_⟩; rw [Metric.mem_ball] at hy_ball ⊢
  have hdist : dist (n + 1 : ℕ) n = 1 := by rw [Nat.dist_eq]; push_cast; norm_num
  have hdiff : dist (U (n + 1) - U n) (u k (n + 1) - u k n) < ε / 2 := by
    rw [dist_eq_norm]
    have hpt1 : (U - u k) (n + 1) = U (n + 1) - (u k) (n + 1) := LipOp.sub_apply U (u k) (n + 1)
    have hpt2 : (U - u k) n = U n - (u k) n := LipOp.sub_apply U (u k) n
    rw [show (U (n + 1) - U n) - (u k (n + 1) - u k n) =
      (U - u k) (n + 1) - (U - u k) n by rw [hpt1, hpt2]; abel]
    calc ‖(U - u k) (n + 1) - (U - u k) n‖ ≤ ‖U - u k‖ * dist (n + 1 : ℕ) n :=
        (U - u k).norm_sub_le_norm_mul_dist (n + 1) n
      _ = ‖U - u k‖ := by rw [hdist, mul_one]
      _ < ε / 2 := hUk
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Counterexample to Remark 5 (`main.tex:834-836`) on the Banach nonlinear ideal
$[\mathfrak{G}^L, \mathrm{Lip}]$: the reverse inclusion
$\mathfrak{G}^L_0 \le \mathfrak{G}^L_{\mathrm{inj}}$ fails even though $\mathfrak{G}^L$ satisfies
every axiom of a Banach nonlinear ideal. -/
theorem not_interp_zero_le_inj_approximable :
    let G := approximableNonlinearIdeal.toBanachOfIsClosed isClosed_approximableNonlinearIdeal
    ¬ (NormedNonlinearIdeal.interp G.toPNormedNonlinearIdeal 0 le_rfl
        zero_lt_one).toNonlinearIdeal ≤ G.toNonlinearIdeal.inj := by
  intro G hle
  let tfun : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun n ↦ ∑ k ∈ Finset.range n, lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)
  have htfun_lip : ∀ m n : ℕ, ‖tfun m - tfun n‖ ≤ dist m n := by
    have hdiff : ∀ a b : ℕ, a ≤ b → ‖tfun b - tfun a‖ ≤ ((b - a : ℕ) : ℝ) := fun a b hab ↦ by
      have hsub : tfun b - tfun a =
          ∑ k ∈ Finset.Ico a b, lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) :=
        (Finset.sum_Ico_eq_sub _ hab).symm
      have hnorm_sq : ‖tfun b - tfun a‖ ^ 2 = ((b - a : ℕ) : ℝ) := by
        have h1 := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ)
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (fun _ ↦ (1 : ℝ)) (Finset.Ico a b)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_one, one_pow, Finset.sum_const,
          Nat.card_Ico, nsmul_eq_mul, mul_one] at h1; rwa [hsub]
      have hsq : ((b - a : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Nat.le_mul_self (b - a)
      exact le_of_sq_le_sq (hnorm_sq.symm ▸ hsq) (Nat.cast_nonneg (b - a))
    intro m n; rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]; have hdist : dist m n = ((n - m : ℕ) : ℝ) := by
        rw [Nat.dist_eq, abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 hmn)), neg_sub,
          ← Nat.cast_sub hmn]
      simpa [hdist] using hdiff m n hmn
    · have hdist : dist m n = ((m - n : ℕ) : ℝ) := by
        rw [Nat.dist_eq, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hnm)), ← Nat.cast_sub hnm]
      simpa [hdist] using hdiff n m hnm
  let F := RealBanachSpace.of (lp (fun _ : ℕ ↦ ℝ) 2)
  let T : LipOp (PointedMetricSpace.of ℕ 0) F := LipOp.mkOfFun tfun
    ⟨1, LipschitzWith.of_dist_le_mul fun m n ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm]; exact htfun_lip m n⟩
    (by change tfun 0 = 0; simp [tfun])
  let S : LipOp (PointedMetricSpace.of ℕ 0) realBanach := LipOp.mkOfFun (fun n : ℕ ↦ (n : ℝ))
    ⟨1, LipschitzWith.of_dist_le_mul fun m n ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Nat.dist_eq]⟩ (by change ((0 : ℕ) : ℝ) = 0; simp)
  have hT_mem :
      (NormedNonlinearIdeal.interp G.toPNormedNonlinearIdeal 0 le_rfl zero_lt_one).mem T := by
    rw [NormedNonlinearIdeal.interp_mem_iff]
    refine ⟨realBanach, S, ?_, fun m n ↦ ?_⟩
    · change approximableNonlinearIdeal.mem S; exact approximableNonlinearIdeal.mem_realBanach S
    · have hSdiff : ‖S m - S n‖ = dist m n := by
        change |(m : ℝ) - n| = dist m n; rw [Nat.dist_eq]
      change ‖tfun m - tfun n‖ ≤ _; simpa [hSdiff] using htfun_lip m n
  have hT_inj : G.toNonlinearIdeal.inj.mem T := hle hT_mem
  change approximableNonlinearIdeal.mem (T.compLeft (injEmb F).toContinuousLinearMap) at hT_inj
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.1 (approximable_nat_diff_totallyBounded hT_inj)
      (1 / 2 : ℝ) (by norm_num)
  choose f hf using fun n : ℕ ↦ show ∃ y : t, dist ((T.compLeft
      (injEmb F).toContinuousLinearMap) (n + 1) -
      (T.compLeft (injEmb F).toContinuousLinearMap) n) y.1 < 1 / 2 by
    have hmem := ht_cov ⟨n, rfl⟩; rw [Set.mem_iUnion₂] at hmem
    obtain ⟨y, hyt, hyb⟩ := hmem; exact ⟨⟨y, hyt⟩, Metric.mem_ball.1 hyb⟩
  have ht_finite : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hdist_lt : dist ((T.compLeft (injEmb F).toContinuousLinearMap) (m + 1) -
        (T.compLeft (injEmb F).toContinuousLinearMap) m)
      ((T.compLeft (injEmb F).toContinuousLinearMap) (n + 1) -
        (T.compLeft (injEmb F).toContinuousLinearMap) n) < 1 := by
    have h1 := hf m; have h2 := hf n; rw [← hfeq, dist_comm] at h2
    exact (dist_triangle _ (f m).1 _).trans_lt (by linarith)
  have hstep : ∀ k : ℕ, (T.compLeft (injEmb F).toContinuousLinearMap) (k + 1) -
      (T.compLeft (injEmb F).toContinuousLinearMap) k =
      injEmb F (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) := fun k ↦ by
    have hcl : ∀ r : ℕ, (T.compLeft (injEmb F).toContinuousLinearMap) r = injEmb F (tfun r) :=
      fun _ ↦ rfl
    rw [hcl (k + 1), hcl k, ← map_sub]; congr 1
    dsimp [tfun]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [hstep m, hstep n, dist_eq_norm, ← map_sub, (injEmb F).norm_map] at hdist_lt
  have hsum_eq : lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) -
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) = ∑ i ∈ ({m, n} : Finset ℕ),
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (if i = m then (1 : ℝ) else -1) := by
    rw [Finset.sum_pair hne]; simp [hne.symm, sub_eq_add_neg]
  have hnorm_sq : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) -
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ ^ 2 = 2 := by
    have h1 := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ)
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (fun i ↦ if i = m then (1 : ℝ) else -1) ({m, n} : Finset ℕ)
    rw [← hsum_eq] at h1
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Finset.sum_pair hne, ↓reduceIte,
      hne.symm, norm_one, norm_neg, one_pow] at h1; linarith
  have hsq_lt : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) -
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) -
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))]
  linarith

/-- Pointed composition $B \circ S \in \mathrm{Lip}_0(X, F)$ of Lipschitz operators
$S \in \mathrm{Lip}_0(X, G)$ and $B \in \mathrm{Lip}_0(G, F)$. -/
@[expose]
def LipOp.compLipOp {X : PointedMetricSpace} {G F : RealBanachSpace}
    (B : LipOp G.toPointed F) (S : LipOp X G) : LipOp X F :=
  ⟨B.toLipMap.comp S.toLipMap⟩

@[simp, grind =]
theorem LipOp.compLipOp_apply {X : PointedMetricSpace} {G F : RealBanachSpace}
    (B : LipOp G.toPointed F) (S : LipOp X G) (x : X) :
    B.compLipOp S x = B (S x) := rfl

/-- Submultiplicativity $\mathrm{Lip}(B \circ S) \le \mathrm{Lip}(B) \mathrm{Lip}(S)$ for
pointed Lipschitz composition. -/
theorem LipOp.norm_compLipOp_le {X : PointedMetricSpace} {G F : RealBanachSpace}
    (B : LipOp G.toPointed F) (S : LipOp X G) :
    ‖B.compLipOp S‖ ≤ ‖B‖ * ‖S‖ := by
  refine ((B.compLipOp S).norm_le_iff (mul_nonneg (norm_nonneg B) (norm_nonneg S))).2 fun x y ↦ ?_
  calc ‖B (S x) - B (S y)‖ ≤ ‖B‖ * dist (S x) (S y) := B.norm_sub_le_norm_mul_dist (S x) (S y)
    _ ≤ ‖B‖ * (‖S‖ * dist x y) := by
      rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left (S.norm_sub_le_norm_mul_dist x y)
        (norm_nonneg B)
    _ = (‖B‖ * ‖S‖) * dist x y := (mul_assoc _ _ _).symm

/-- Sharp hypothesis for Remark 5 (`main.tex:834-836`): a normed nonlinear ideal has the
Lipschitz left-ideal property if postcomposing any $S \in \mathfrak{A}^L(X, G)$ with a Lipschitz
operator $B \in \mathrm{Lip}_0(G, F)$ remains in $\mathfrak{A}^L(X, F)$ with
$\mathbf{A}^L(B \circ S) \le \mathrm{Lip}(B) \mathbf{A}^L(S)$. -/
@[expose]
def NormedNonlinearIdeal.HasLipLeftIdeal (A : NormedNonlinearIdeal) : Prop :=
  ∀ {X : PointedMetricSpace} {G F : RealBanachSpace}
    (B : LipOp G.toPointed F) {S : LipOp X G},
    A.mem S → A.mem (B.compLipOp S) ∧ A.pnorm (B.compLipOp S) ≤ ‖B‖ * A.pnorm S

/-- Definitional characterization of `NormedNonlinearIdeal.HasLipLeftIdeal`. -/
theorem NormedNonlinearIdeal.hasLipLeftIdeal_def (A : NormedNonlinearIdeal) :
    A.HasLipLeftIdeal ↔
      ∀ {X : PointedMetricSpace} {G F : RealBanachSpace}
        (B : LipOp G.toPointed F) {S : LipOp X G},
        A.mem S → A.mem (B.compLipOp S) ∧ A.pnorm (B.compLipOp S) ≤ ‖B‖ * A.pnorm S :=
  Iff.rfl

private lemma exists_mcShane_banachInj {X : PointedMetricSpace} {G F : RealBanachSpace}
    (T : LipOp X F) (S : LipOp X G) (hdom : ∀ x' x'' : X, ‖T x' - T x''‖ ≤ ‖S x' - S x''‖) :
    ∃ B : LipOp G.toPointed (banachInj F),
      ‖B‖ ≤ 1 ∧ B.compLipOp S = T.compLeft (injEmb F).toContinuousLinearMap := by
  have : Nonempty X := ⟨X.basepoint⟩
  let I := Metric.closedBall (0 : StrongDual ℝ F) 1
  let φ : I → G → ℝ := fun b y ↦ sInf (Set.range fun x : X ↦ b.1 (T x) + ‖y - S x‖)
  have hlower : ∀ (b : I) (y : G) (x x' : X), b.1 (T x) - ‖y - S x‖ ≤ b.1 (T x') + ‖y - S x'‖ := by
    intro b y x x'
    have h1 : b.1 (T x) - b.1 (T x') ≤ ‖S x - S x'‖ := by
      calc b.1 (T x) - b.1 (T x') = b.1 (T x - T x') := (map_sub b.1 (T x) (T x')).symm
        _ ≤ |b.1 (T x - T x')| := le_abs_self _
        _ ≤ ‖b.1‖ * ‖T x - T x'‖ := by simpa [Real.norm_eq_abs] using b.1.le_opNorm (T x - T x')
        _ ≤ 1 * ‖T x - T x'‖ :=
          mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 b.2) (norm_nonneg _)
        _ ≤ ‖S x - S x'‖ := (one_mul _).trans_le (hdom x x')
    have h2 : ‖S x - S x'‖ ≤ ‖y - S x'‖ + ‖y - S x‖ := by
      rw [show S x - S x' = (y - S x') - (y - S x) by abel]; exact norm_sub_le _ _
    linarith
  have hbdd : ∀ (b : I) (y : G), BddBelow (Set.range fun x : X ↦ b.1 (T x) + ‖y - S x‖) :=
    fun b y ↦ ⟨-‖y‖, by rintro _ ⟨x', rfl⟩; simpa using hlower b y X.basepoint x'⟩
  have hφ_val : ∀ (b : I) (x : X), φ b (S x) = b.1 (T x) := fun b x ↦
    le_antisymm (by simpa using csInf_le (hbdd b (S x)) ⟨x, rfl⟩)
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨x', rfl⟩; simpa using hlower b (S x) x x'))
  have hφ_zero : ∀ b : I, φ b 0 = 0 := fun b ↦ by simpa using hφ_val b X.basepoint
  have hφ_lip : ∀ (b : I) (y₁ y₂ : G), |φ b y₁ - φ b y₂| ≤ ‖y₁ - y₂‖ := by
    have hle : ∀ (b : I) (y₁ y₂ : G), φ b y₁ - φ b y₂ ≤ ‖y₁ - y₂‖ := fun b y₁ y₂ ↦ by
      have h : φ b y₁ - ‖y₁ - y₂‖ ≤ φ b y₂ := by
        refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
        have h1 := csInf_le (hbdd b y₁) ⟨x, rfl⟩
        have h2 : ‖y₁ - S x‖ ≤ ‖y₁ - y₂‖ + ‖y₂ - S x‖ := by
          rw [show y₁ - S x = (y₁ - y₂) + (y₂ - S x) by abel]; exact norm_add_le _ _
        linarith
      linarith
    intro b y₁ y₂; exact abs_le.2 ⟨by linarith [hle b y₂ y₁, norm_sub_rev y₁ y₂], hle b y₁ y₂⟩
  let Bfun : G → banachInj F := fun y ↦ ⟨fun b ↦ φ b y,
    memℓp_infty ⟨‖y‖, by rintro _ ⟨b, rfl⟩; simpa [hφ_zero b] using hφ_lip b y 0⟩⟩
  have hB_diff : ∀ y₁ y₂ : G, ‖Bfun y₁ - Bfun y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦
    lp.norm_le_of_forall_le (norm_nonneg (y₁ - y₂)) fun b ↦ hφ_lip b y₁ y₂
  let B : LipOp G.toPointed (banachInj F) := LipOp.mkOfFun Bfun
    ⟨1, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; exact hB_diff y₁ y₂⟩
    (by ext b; exact hφ_zero b)
  refine ⟨B, (B.norm_le_iff zero_le_one).2 fun y₁ y₂ ↦ ?_, by ext x b; exact hφ_val b x⟩
  rw [one_mul, dist_eq_norm]; exact hB_diff y₁ y₂

/-- Remark 5 (`main.tex:834-836`) under `HasLipLeftIdeal`: the $\theta = 0$ interpolative ideal
coincides with the injective hull:
$\mathfrak{A}^L_0(X, F) = \mathfrak{A}^L_{\mathrm{inj}}(X, F)$. -/
theorem NormedNonlinearIdeal.interp_zero_mem_iff_of_hasLipLeftIdeal (A : NormedNonlinearIdeal)
    (hA : A.HasLipLeftIdeal) {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    (A.interp 0 le_rfl zero_lt_one).mem T ↔ A.inj.mem T := by
  constructor
  · intro hT; rw [NormedNonlinearIdeal.interp_mem_iff] at hT
    obtain ⟨G, S, hS_mem, hdom⟩ := hT
    obtain ⟨B, -, hBeq⟩ := exists_mcShane_banachInj T S fun x' x'' ↦ by simpa using hdom x' x''
    have hBS_mem : A.mem (B.compLipOp S) := (hA B hS_mem).1
    rw [hBeq] at hBS_mem; exact (A.toNonlinearIdeal.mem_inj_iff T).2 hBS_mem
  · exact fun hT ↦ A.inj_le_interp_zero hT

/-- Remark 5 (`main.tex:834-836`) under `HasLipLeftIdeal`: the $\theta = 0$ interpolative norm
coincides with the injective hull norm on $\mathfrak{A}^L_{\mathrm{inj}}(X, F)$. -/
theorem NormedNonlinearIdeal.interp_zero_pnorm_eq_of_hasLipLeftIdeal (A : NormedNonlinearIdeal)
    (hA : A.HasLipLeftIdeal) {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : A.inj.mem T) :
    (A.interp 0 le_rfl zero_lt_one).pnorm T = A.inj.pnorm T := by
  refine le_antisymm (A.interp_zero_pnorm_le_inj hT) ?_
  have hmem : interpMem A 0 T := (A.interp_mem_iff le_rfl zero_lt_one T).1 (A.inj_le_interp_zero hT)
  rw [NormedNonlinearIdeal.interp_pnorm_eq, le_interpNorm_iff hmem]
  intro G S ⟨hS_mem, hdom⟩
  obtain ⟨B, hB_norm, hBeq⟩ := exists_mcShane_banachInj T S fun x' x'' ↦ by simpa using hdom x' x''
  have hBS_le : A.pnorm (B.compLipOp S) ≤ ‖B‖ * A.pnorm S := (hA B hS_mem).2
  rw [hBeq, ← A.inj_pnorm_eq T] at hBS_le
  exact by simpa using hBS_le.trans (mul_le_mul_of_nonneg_right hB_norm (A.pnorm_nonneg hS_mem))

/-! ### 3. Completeness counterexample for $\mathfrak{F}^L_0$ -/

private abbrev seqL2Space : Type := lp (fun _ : ℕ ↦ ℝ) 2
private abbrev seqL2 : RealBanachSpace := RealBanachSpace.of seqL2Space

private def coordDual (k : ℕ) : StrongDual ℝ seqL2Space :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun x ↦ by change ‖x k‖ ≤ 1 * ‖x‖; rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero x k

private lemma memℓp_diagHalfTail (N : ℕ) (x : seqL2Space) :
    Memℓp (fun k : ℕ ↦ if k < N then 0 else (1 / 2 : ℝ) ^ k * x k) 2 := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp2]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((memℓp_gen_iff hp2).1 (lp.memℓp x))
  split_ifs
  · simp only [norm_zero, Real.zero_rpow hp2.ne']; positivity
  · have hc : |(1 / 2 : ℝ) ^ k| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by positivity) (by norm_num)
    exact Real.rpow_le_rpow (norm_nonneg _) (by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc) hp2.le

private def diagHalfTail (N : ℕ) (x : seqL2Space) : seqL2Space :=
  ⟨fun k ↦ if k < N then 0 else (1 / 2 : ℝ) ^ k * x k, memℓp_diagHalfTail N x⟩

private lemma norm_diagHalfTail_le (N : ℕ) (x : seqL2Space) :
    ‖diagHalfTail N x‖ ≤ (1 / 2 : ℝ) ^ N * ‖x‖ := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp2 (diagHalfTail N x)
  have h2 := lp.norm_rpow_eq_tsum hp2 x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hterm : ∀ k : ℕ, ‖diagHalfTail N x k‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 * ‖x k‖ ^ 2 :=
    fun k ↦ by
      change ‖if k < N then (0 : ℝ) else (1 / 2 : ℝ) ^ k * x k‖ ^ 2 ≤ _
      split_ifs with hk
      · have h0 : ‖(0 : ℝ)‖ ^ 2 = 0 := by norm_num
        rw [h0]; positivity
      · have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_of_not_lt hk)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k),
          mul_pow, Real.norm_eq_abs]
        gcongr
  have hs1 : Summable fun k ↦ ‖diagHalfTail N x k‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff hp2).1 (lp.memℓp (diagHalfTail N x))
  have hs2 : Summable fun k ↦ ((1 / 2 : ℝ) ^ N) ^ 2 * ‖x k‖ ^ 2 :=
    ((by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff hp2).1 (lp.memℓp x) :
      Summable fun k ↦ ‖x k‖ ^ 2)).mul_left _
  have hsum : ‖diagHalfTail N x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ N * ‖x‖) ^ 2 := by
    rw [h1]
    calc ∑' k, ‖diagHalfTail N x k‖ ^ 2
        ≤ ∑' k, ((1 / 2 : ℝ) ^ N) ^ 2 * ‖x k‖ ^ 2 := Summable.tsum_le_tsum hterm hs1 hs2
      _ = ((1 / 2 : ℝ) ^ N * ‖x‖) ^ 2 := by rw [tsum_mul_left, ← h2]; ring
  exact le_of_sq_le_sq hsum (mul_nonneg (by positivity) (norm_nonneg x))

private def diagHalfLinear : seqL2 →L[ℝ] seqL2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ diagHalfTail 0 x
      map_add' := fun x y ↦ by
        ext k; change (if k < 0 then 0 else (1 / 2 : ℝ) ^ k * (x + y : seqL2Space) k) =
          (if k < 0 then 0 else (1 / 2 : ℝ) ^ k * (x : seqL2Space) k) +
          (if k < 0 then 0 else (1 / 2 : ℝ) ^ k * (y : seqL2Space) k)
        simp [mul_add]
      map_smul' := fun c x ↦ by
        ext k; change (if k < 0 then 0 else (1 / 2 : ℝ) ^ k * (c • (x : seqL2Space)) k) =
          c * (if k < 0 then 0 else (1 / 2 : ℝ) ^ k * (x : seqL2Space) k)
        simp; ring } 1 fun x ↦ by simpa using norm_diagHalfTail_le 0 x

private def diagHalfOp : LipOp seqL2.toPointed seqL2 := ofLinear diagHalfLinear

private def diagHalfPartial (N : ℕ) : LipOp seqL2.toPointed seqL2 :=
  ∑ k ∈ Finset.range N,
    rankOne ((1 / 2 : ℝ) ^ k • ofLinear (coordDual k)) (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ))

private lemma diagHalfPartial_mem (N : ℕ) : finiteRankNonlinearIdeal.mem (diagHalfPartial N) :=
  finiteRankNonlinearIdeal.sum_mem _ fun _ _ ↦ finiteRankNonlinearIdeal.rankOne_mem _ _

private lemma diagHalfPartial_coord (N : ℕ) (x : seqL2Space) (k : ℕ) :
    (diagHalfPartial N x : seqL2Space) k = if k < N then (1 / 2 : ℝ) ^ k * x k else 0 := by
  have hev : (diagHalfPartial N x : seqL2Space) =
      ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ i * coordDual i x) •
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ) := by
    rw [diagHalfPartial, LipOp.finsetSum_apply]; rfl
  rw [hev, lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ i ∈ Finset.range N,
      (((1 / 2 : ℝ) ^ i * coordDual i x) •
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) k =
        if i = k then (1 / 2 : ℝ) ^ k * x k else 0 := fun i _ ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
    by_cases hik : i = k
    · subst hik; have hc : coordDual i x = x i := rfl; rw [hc]; simp
    · simp [hik, Ne.symm hik]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) k]; simp

private lemma norm_diagHalfOp_sub_partial_le (N : ℕ) :
    ‖diagHalfOp - diagHalfPartial N‖ ≤ (1 / 2 : ℝ) ^ N := by
  refine ((diagHalfOp - diagHalfPartial N).norm_le_iff (by positivity)).2 fun x y ↦ ?_
  have heq : ((diagHalfOp - diagHalfPartial N) x - (diagHalfOp - diagHalfPartial N) y :
      seqL2Space) = diagHalfTail N ((x : seqL2Space) - y) := by
    ext k
    have hsub : ((diagHalfOp - diagHalfPartial N) x - (diagHalfOp - diagHalfPartial N) y :
        seqL2Space) k = (diagHalfOp x : seqL2Space) k - (diagHalfPartial N x : seqL2Space) k -
          ((diagHalfOp y : seqL2Space) k - (diagHalfPartial N y : seqL2Space) k) := rfl
    have h1 : (diagHalfOp x : seqL2Space) k = (1 / 2 : ℝ) ^ k * (x : seqL2Space) k := by
      change (if k < 0 then 0 else (1 / 2 : ℝ) ^ k * (x : seqL2Space) k) = _; simp
    have h2 : (diagHalfOp y : seqL2Space) k = (1 / 2 : ℝ) ^ k * (y : seqL2Space) k := by
      change (if k < 0 then 0 else (1 / 2 : ℝ) ^ k * (y : seqL2Space) k) = _; simp
    rw [hsub, h1, h2, diagHalfPartial_coord, diagHalfPartial_coord]
    change _ = if k < N then 0 else (1 / 2 : ℝ) ^ k * ((x : seqL2Space) - y) k
    rw [lp.coeFn_sub, Pi.sub_apply]; split_ifs <;> ring
  change ‖((diagHalfOp - diagHalfPartial N) x - (diagHalfOp - diagHalfPartial N) y :
      seqL2Space)‖ ≤ _
  rw [heq]; exact (norm_diagHalfTail_le N ((x : seqL2Space) - y)).trans_eq (by rw [dist_eq_norm])

private lemma not_mem_finiteRank_interp_zero_diagHalfOp :
    ¬ (NormedNonlinearIdeal.interp finiteRankNonlinearIdeal.withLipNorm 0 le_rfl zero_lt_one).mem
        diagHalfOp := by
  intro hmem; rw [NormedNonlinearIdeal.interp_mem_iff] at hmem
  obtain ⟨G, S, hS_mem, hdom⟩ := hmem
  rw [NonlinearIdeal.withLipNorm_mem_iff, mem_finiteRankNonlinearIdeal_iff] at hS_mem
  obtain ⟨m, g, v, rfl⟩ := hS_mem
  let M : Fin m → ℝ := fun j ↦ ‖v j‖ + 1
  let δ : Fin m → ℝ := fun j ↦ (1 / 2 : ℝ) ^ m / (2 * (m + 1) * M j)
  have hM_pos : ∀ j, 0 < M j := fun j ↦ by positivity
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ by positivity
  let Sbound : ℝ := ∑ j : Fin m, ‖g j‖ * ((m : ℝ) + 1) / δ j
  let K : ℕ := ⌈Sbound⌉₊ + 1; let C : ℕ := 2 * K + 1; let N : ℕ := C ^ m + 1
  let x : (Fin (m + 1) → Fin N) → seqL2Space :=
    fun p ↦ ∑ i : Fin (m + 1), ((p i : ℕ) : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)
  have hx_coord : ∀ p (i₀ : Fin (m + 1)), x p i₀.1 = (p i₀ : ℝ) := fun p i₀ ↦ by
    dsimp [x]; rw [lp.coeFn_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin (m + 1),
        (((p i : ℕ) : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)) i₀.1 =
          if i = i₀ then (p i₀ : ℝ) else 0 := fun i ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
      by_cases hii₀ : i = i₀
      · subst hii₀; simp
      · simp [Pi.single_eq_of_ne (fun h ↦ hii₀ (Fin.ext h.symm)), hii₀]
    simp [hterm]
  have hx_norm : ∀ p : Fin (m + 1) → Fin N, ‖x p‖ ≤ (m + 1 : ℝ) * (N : ℝ) := fun p ↦ by
    calc ‖x p‖ ≤ ∑ i : Fin (m + 1),
          ‖((p i : ℕ) : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)‖ := _root_.norm_sum_le _ _
      _ ≤ ∑ _i : Fin (m + 1), (N : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
          norm_one, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.2 (p i).isLt.le
      _ = (m + 1 : ℝ) * (N : ℝ) := by simp
  have hK_ge : ∀ j : Fin m, ‖g j‖ * ((m : ℝ) + 1) / δ j ≤ (K : ℝ) := fun j ↦ by
    have h1 : ‖g j‖ * ((m : ℝ) + 1) / δ j ≤ Sbound :=
      Finset.single_le_sum (f := fun i : Fin m ↦ ‖g i‖ * ((m : ℝ) + 1) / δ i)
        (fun i _ ↦ by positivity) (Finset.mem_univ j)
    have h2 : Sbound ≤ (⌈Sbound⌉₊ : ℝ) := Nat.le_ceil Sbound
    have h3 : (⌈Sbound⌉₊ : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    exact h1.trans (h2.trans h3)
  have hr_abs : ∀ p (j : Fin m), |g j (x p) / δ j| ≤ (K : ℝ) * (N : ℝ) := fun p j ↦ by
    have hg_abs : |g j (x p)| ≤ ‖g j‖ * ((m + 1 : ℝ) * (N : ℝ)) := by
      have h1 : ‖g j (x p)‖ ≤ ‖g j‖ * dist (x p) (0 : seqL2Space) :=
        (g j).norm_apply_le_norm_mul_dist (x p)
      rw [Real.norm_eq_abs, dist_zero_right] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hx_norm p) (norm_nonneg _))
    rw [abs_div, abs_of_pos (hδ_pos j), div_le_iff₀ (hδ_pos j)]
    calc |g j (x p)| ≤ (‖g j‖ * (m + 1)) * (N : ℝ) := by linarith
      _ = (‖g j‖ * (m + 1) / δ j) * (N : ℝ) * δ j := by
        rw [mul_assoc (‖g j‖ * (m + 1) / δ j), mul_comm (N : ℝ) (δ j),
          ← mul_assoc, div_mul_cancel₀ _ (hδ_pos j).ne']
      _ ≤ (K : ℝ) * (N : ℝ) * δ j := by gcongr; exact hK_ge j
  have hbin_lt : ∀ p (j : Fin m), ⌊g j (x p) / δ j + (K : ℝ) * (N : ℝ)⌋₊ < C * N := fun p j ↦ by
    have hle_top : g j (x p) / δ j + (K : ℝ) * (N : ℝ) ≤ ((2 * K * N : ℕ) : ℝ) := by
      have h1 := (abs_le.1 (hr_abs p j)).2; push_cast; linarith
    have hfl := Nat.floor_mono hle_top; rw [Nat.floor_natCast] at hfl
    have hNpos : 0 < N := Nat.succ_pos _; have hC : C = 2 * K + 1 := rfl; rw [hC]; nlinarith
  let code : (Fin (m + 1) → Fin N) → (Fin m → Fin (C * N)) :=
    fun p j ↦ ⟨⌊g j (x p) / δ j + (K : ℝ) * (N : ℝ)⌋₊, hbin_lt p j⟩
  have hcode_inj : Function.Injective code := by
    intro p q hpq; by_contra hne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), p i₀ ≠ q i₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hT_low : (1 / 2 : ℝ) ^ m ≤ ‖diagHalfOp (x p) - diagHalfOp (x q)‖ := by
      let dT : seqL2Space := diagHalfOp (x p) - diagHalfOp (x q)
      have h1 : |dT i₀.1| ≤ ‖dT‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm two_ne_zero dT i₀.1
      have hval : dT i₀.1 = (1 / 2 : ℝ) ^ i₀.1 * ((p i₀ : ℝ) - (q i₀ : ℝ)) := by
        have hpx : (diagHalfOp (x p) : seqL2Space) i₀.1 = (1 / 2 : ℝ) ^ i₀.1 * x p i₀.1 := by
          change (if i₀.1 < 0 then 0 else (1 / 2 : ℝ) ^ i₀.1 * x p i₀.1) = _; simp
        have hqx : (diagHalfOp (x q) : seqL2Space) i₀.1 = (1 / 2 : ℝ) ^ i₀.1 * x q i₀.1 := by
          change (if i₀.1 < 0 then 0 else (1 / 2 : ℝ) ^ i₀.1 * x q i₀.1) = _; simp
        change (diagHalfOp (x p) : seqL2Space) i₀.1 - (diagHalfOp (x q) : seqL2Space) i₀.1 = _
        rw [hpx, hqx, hx_coord p i₀, hx_coord q i₀]; ring
      have hnat_diff : (1 : ℝ) ≤ |(p i₀ : ℝ) - (q i₀ : ℝ)| := by
        exact_mod_cast Int.one_le_abs
          (sub_ne_zero.2 (Int.ofNat_inj.ne.2 (fun h ↦ hi₀ (Fin.ext h))))
      have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ i₀.1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_of_lt_succ i₀.isLt)
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ i₀.1 := pow_nonneg (by norm_num) _
      calc (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ i₀.1 * 1 := by linarith
        _ ≤ (1 / 2 : ℝ) ^ i₀.1 * |(p i₀ : ℝ) - (q i₀ : ℝ)| :=
          mul_le_mul_of_nonneg_left hnat_diff hpow_nn
        _ = |dT i₀.1| := by rw [hval, abs_mul, abs_of_nonneg hpow_nn]
        _ ≤ ‖dT‖ := h1
    have hS_bound : (1 / 2 : ℝ) ^ m ≤ ∑ j : Fin m, |g j (x p) - g j (x q)| * M j := by
      have hdom_pq := hdom (x p) (x q)
      simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at hdom_pq
      refine hT_low.trans (hdom_pq.trans ?_)
      rw [LipOp.finsetSum_apply, LipOp.finsetSum_apply, ← Finset.sum_sub_distrib]
      refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [rankOne_apply, rankOne_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (abs_nonneg _)
    obtain ⟨j, hj⟩ : ∃ j : Fin m, (1 / 2 : ℝ) ^ m / (m + 1) ≤ |g j (x p) - g j (x q)| * M j := by
      by_contra hnone; push Not at hnone
      have hsum_lt : ∑ j : Fin m, |g j (x p) - g j (x q)| * M j < (1 / 2 : ℝ) ^ m := by
        calc ∑ j : Fin m, |g j (x p) - g j (x q)| * M j
            ≤ ∑ _j : Fin m, (1 / 2 : ℝ) ^ m / (m + 1) :=
              Finset.sum_le_sum fun j _ ↦ (hnone j).le
          _ = (m : ℝ) * ((1 / 2 : ℝ) ^ m / (m + 1)) := by simp
          _ < (m + 1 : ℝ) * ((1 / 2 : ℝ) ^ m / (m + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = (1 / 2 : ℝ) ^ m := mul_div_cancel₀ _ (by positivity)
      linarith
    have hr_diff_ge : 2 ≤ |g j (x p) / δ j - g j (x q) / δ j| := by
      rw [← sub_div, abs_div, abs_of_pos (hδ_pos j), le_div_iff₀ (hδ_pos j)]
      have h2 : 2 * δ j = ((1 / 2 : ℝ) ^ m / (m + 1)) / M j := by dsimp [δ]; field_simp
      rw [h2, div_le_iff₀ (hM_pos j)]; exact hj
    have hbin_eq : ⌊g j (x p) / δ j + (K : ℝ) * (N : ℝ)⌋₊ =
        ⌊g j (x q) / δ j + (K : ℝ) * (N : ℝ)⌋₊ := congrArg Fin.val (congrFun hpq j)
    have hp_lo := Nat.floor_le (show 0 ≤ g j (x p) / δ j + (K : ℝ) * (N : ℝ) by
      linarith [(abs_le.1 (hr_abs p j)).1])
    have hp_hi := Nat.lt_floor_add_one (g j (x p) / δ j + (K : ℝ) * (N : ℝ))
    have hq_lo := Nat.floor_le (show 0 ≤ g j (x q) / δ j + (K : ℝ) * (N : ℝ) by
      linarith [(abs_le.1 (hr_abs q j)).1])
    have hq_hi := Nat.lt_floor_add_one (g j (x q) / δ j + (K : ℝ) * (N : ℝ))
    rw [← hbin_eq] at hq_lo hq_hi
    have hr_diff_lt : |g j (x p) / δ j - g j (x q) / δ j| < 1 :=
      abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  have hcard := Fintype.card_le_of_injective code hcode_inj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hlt : (C * N) ^ m < N ^ (m + 1) := by
    rw [mul_pow, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (C ^ m)) (pow_pos (Nat.succ_pos _) m)
  exact absurd hcard hlt.not_ge

/-- Counterexample to dropping completeness from the starting ideal (`main.tex:769-771, 822-832`,
Proposition 20): $[(\mathfrak{F}^L)_0, \mathrm{Lip}_0]$ is not complete. -/
theorem not_isComplete_finiteRankNonlinearIdeal_interp_zero :
    ¬ (NormedNonlinearIdeal.interp finiteRankNonlinearIdeal.withLipNorm
        0 le_rfl zero_lt_one).IsComplete := by
  intro hcomp
  let A₀ := NormedNonlinearIdeal.interp finiteRankNonlinearIdeal.withLipNorm 0 le_rfl zero_lt_one
  have hu_mem : ∀ n : ℕ, A₀.mem (diagHalfPartial n) := fun n ↦
    finiteRankNonlinearIdeal.withLipNorm.inj_le_interp_zero
      (isHullProcedure_inj.le_self _ (diagHalfPartial_mem n))
  have hpow_lim : Tendsto (fun N : ℕ ↦ 2 * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  have hu_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      A₀.pnorm (diagHalfPartial m - diagHalfPartial n) < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hpow_lim ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_mem : finiteRankNonlinearIdeal.withLipNorm.inj.mem
        (diagHalfPartial m - diagHalfPartial n) :=
      isHullProcedure_inj.le_self _
        (finiteRankNonlinearIdeal.sub_mem (diagHalfPartial_mem m) (diagHalfPartial_mem n))
    have hinj_le : finiteRankNonlinearIdeal.withLipNorm.inj.pnorm
        (diagHalfPartial m - diagHalfPartial n) ≤ ‖diagHalfPartial m - diagHalfPartial n‖ := by
      rw [PNormedNonlinearIdeal.inj_pnorm_eq, NonlinearIdeal.withLipNorm_pnorm]
      exact ((diagHalfPartial m - diagHalfPartial n).norm_compLeft_le _).trans
        ((mul_le_mul_of_nonneg_right
          (LinearIsometry.norm_toContinuousLinearMap_le (injEmb seqL2))
          (norm_nonneg _)).trans_eq (one_mul _))
    have hlip_le : ‖diagHalfPartial m - diagHalfPartial n‖ ≤ 2 * (1 / 2 : ℝ) ^ N := by
      rw [show diagHalfPartial m - diagHalfPartial n =
        (diagHalfOp - diagHalfPartial n) - (diagHalfOp - diagHalfPartial m) by abel]
      have h1 := (norm_diagHalfOp_sub_partial_le n).trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hn)
      have h2 := (norm_diagHalfOp_sub_partial_le m).trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hm)
      exact (norm_sub_le _ _).trans (by linarith)
    have hN' := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact ((finiteRankNonlinearIdeal.withLipNorm.interp_zero_pnorm_le_inj hdiff_mem).trans
      (hinj_le.trans hlip_le)).trans_lt hN'
  obtain ⟨T', hT'_mem, hT'_lim⟩ := hcomp seqL2.toPointed seqL2 diagHalfPartial hu_mem hu_cauchy
  have hlim_T' : Tendsto diagHalfPartial atTop (𝓝 T') := by
    rw [Metric.tendsto_atTop] at hT'_lim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hT'_lim ε hε; refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (A₀.pnorm_nonneg (A₀.sub_mem hT'_mem (hu_mem n)))]
      at h
    rw [dist_eq_norm, norm_sub_rev]
    exact (A₀.norm_le_pnorm (A₀.sub_mem hT'_mem (hu_mem n))).trans_lt h
  have hlim_T : Tendsto diagHalfPartial atTop (𝓝 diagHalfOp) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpow_lim) ε hε; refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have h2 := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have h3 : (1 / 2 : ℝ) ^ n ≤ 2 * (1 / 2 : ℝ) ^ n := by
      have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    exact ((norm_diagHalfOp_sub_partial_le n).trans h3).trans_lt h2
  have hTeq : T' = diagHalfOp := tendsto_nhds_unique hlim_T' hlim_T
  rw [hTeq] at hT'_mem; exact not_mem_finiteRank_interp_zero_diagHalfOp hT'_mem

/-! ### 4. Two-ideal interpolative procedure and Kuratowski specialization -/

/-- Two-ideal interpolative domination witness (`main.tex:1140-1152`, Remark 7,
Eq. (27)): $S_1 \in \mathfrak{A}^L(X, G_1)$ and $S_2 \in \mathfrak{B}^L(X, G_2)$ dominate
$T : X \to F$ with exponent $\theta$ via
$\|T x' - T x''\|_F \le \|S_1 x' - S_1 x''\|_{G_1}^{1-\theta} \|S_2 x' - S_2 x''\|_{G_2}^\theta$
for all $x', x'' \in X$. -/
@[expose]
def IsTwoIdealInterpFactor (A B : NormedNonlinearIdeal) (θ : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F)
    (G₁ G₂ : RealBanachSpace) (S₁ : LipOp X G₁) (S₂ : LipOp X G₂) : Prop :=
  A.mem S₁ ∧ B.mem S₂ ∧ ∀ x' x'' : X,
    ‖T x' - T x''‖ ≤ ‖S₁ x' - S₁ x''‖ ^ (1 - θ) * ‖S₂ x' - S₂ x''‖ ^ θ

/-- Membership predicate for $(\mathfrak{A}^L, \mathfrak{B}^L)_\theta(X, F)$
(`main.tex:1140-1152`, Remark 7, Eq. (27)). -/
@[expose]
def twoIdealInterpMem (A B : NormedNonlinearIdeal) (θ : ℝ) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) : Prop :=
  ∃ (G₁ G₂ : RealBanachSpace) (S₁ : LipOp X G₁) (S₂ : LipOp X G₂),
    IsTwoIdealInterpFactor A B θ T G₁ G₂ S₁ S₂

/-- Admissible witness values $\mathbf{A}^L(S_1)^{1-\theta} \mathbf{B}^L(S_2)^\theta$ for
$T$ (`main.tex:1140-1152`, Remark 7). -/
@[expose]
def twoIdealInterpValueSet (A B : NormedNonlinearIdeal) (θ : ℝ) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) : Set ℝ :=
  {v : ℝ | ∃ (G₁ G₂ : RealBanachSpace) (S₁ : LipOp X G₁) (S₂ : LipOp X G₂),
    IsTwoIdealInterpFactor A B θ T G₁ G₂ S₁ S₂ ∧
    v = A.pnorm S₁ ^ (1 - θ) * B.pnorm S₂ ^ θ}

/-- Two-ideal interpolative norm
$(\mathbf{A}^L, \mathbf{B}^L)_\theta(T) := \inf \mathbf{A}^L(S_1)^{1-\theta}
\mathbf{B}^L(S_2)^\theta$ (`main.tex:1140-1152`, Remark 7, Eq. (27)). -/
@[expose]
def twoIdealInterpNorm (A B : NormedNonlinearIdeal) (θ : ℝ) {X : PointedMetricSpace}
    {F : RealBanachSpace} (T : LipOp X F) : ℝ :=
  sInf (twoIdealInterpValueSet A B θ T)

private lemma twoIdealInterpValueSet_bddBelow (A B : NormedNonlinearIdeal) (θ : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    BddBelow (twoIdealInterpValueSet A B θ T) := by
  refine ⟨0, ?_⟩; rintro _ ⟨G₁, G₂, S₁, S₂, ⟨hS₁, hS₂, -⟩, rfl⟩
  exact mul_nonneg (Real.rpow_nonneg (A.pnorm_nonneg hS₁) _)
    (Real.rpow_nonneg (B.pnorm_nonneg hS₂) _)

private lemma twoIdealInterpValueSet_nonempty {A B : NormedNonlinearIdeal} {θ : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : twoIdealInterpMem A B θ T) : (twoIdealInterpValueSet A B θ T).Nonempty := by
  obtain ⟨G₁, G₂, S₁, S₂, hw⟩ := hT
  exact ⟨A.pnorm S₁ ^ (1 - θ) * B.pnorm S₂ ^ θ, G₁, G₂, S₁, S₂, hw, rfl⟩

/-- Upper bound on $(\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$ from any two-ideal witness
(`main.tex:1140-1152`, Remark 7). -/
theorem twoIdealInterpNorm_le_of_factor {A B : NormedNonlinearIdeal} {θ : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    {G₁ G₂ : RealBanachSpace} {S₁ : LipOp X G₁} {S₂ : LipOp X G₂}
    (h : IsTwoIdealInterpFactor A B θ T G₁ G₂ S₁ S₂) :
    twoIdealInterpNorm A B θ T ≤ A.pnorm S₁ ^ (1 - θ) * B.pnorm S₂ ^ θ :=
  csInf_le (twoIdealInterpValueSet_bddBelow A B θ T) ⟨G₁, G₂, S₁, S₂, h, rfl⟩

/-- Lower bound characterization for $(\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$ when
$T \in (\mathfrak{A}^L, \mathfrak{B}^L)_\theta(X, F)$ (`main.tex:1140-1152`,
Remark 7). -/
theorem le_twoIdealInterpNorm_iff {A B : NormedNonlinearIdeal} {θ : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : twoIdealInterpMem A B θ T) {c : ℝ} :
    c ≤ twoIdealInterpNorm A B θ T ↔
      ∀ (G₁ G₂ : RealBanachSpace) (S₁ : LipOp X G₁) (S₂ : LipOp X G₂),
        IsTwoIdealInterpFactor A B θ T G₁ G₂ S₁ S₂ →
        c ≤ A.pnorm S₁ ^ (1 - θ) * B.pnorm S₂ ^ θ := by
  rw [twoIdealInterpNorm,
    le_csInf_iff (twoIdealInterpValueSet_bddBelow A B θ T) (twoIdealInterpValueSet_nonempty hT)]
  constructor
  · intro h G₁ G₂ S₁ S₂ hw; exact h _ ⟨G₁, G₂, S₁, S₂, hw, rfl⟩
  · rintro h _ ⟨G₁, G₂, S₁, S₂, hw, rfl⟩; exact h G₁ G₂ S₁ S₂ hw

/-- Nonnegativity of $(\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$. -/
theorem twoIdealInterpNorm_nonneg (A B : NormedNonlinearIdeal) (θ : ℝ)
    {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    0 ≤ twoIdealInterpNorm A B θ T := by
  by_cases hT : twoIdealInterpMem A B θ T
  · exact (le_twoIdealInterpNorm_iff hT).2 fun G₁ G₂ S₁ S₂ hw ↦
      mul_nonneg (Real.rpow_nonneg (A.pnorm_nonneg hw.1) _)
        (Real.rpow_nonneg (B.pnorm_nonneg hw.2.1) _)
  · have hemp : twoIdealInterpValueSet A B θ T = ∅ := by
      ext v; simp only [twoIdealInterpValueSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨G₁, G₂, S₁, S₂, hw, -⟩; exact hT ⟨G₁, G₂, S₁, S₂, hw⟩
    simp [twoIdealInterpNorm, hemp]

/-- Every operator $T \in (\mathfrak{A}^L, \mathfrak{B}^L)_\theta(X, F)$ satisfies
$\mathrm{Lip}(T) \le (\mathbf{A}^L, \mathbf{B}^L)_\theta(T)$ for $0 \le \theta < 1$
(`main.tex:1140-1152`, Remark 7). -/
theorem norm_le_twoIdealInterpNorm {A B : NormedNonlinearIdeal} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    {T : LipOp X F} (hT : twoIdealInterpMem A B θ T) :
    ‖T‖ ≤ twoIdealInterpNorm A B θ T := by
  refine (le_twoIdealInterpNorm_iff hT).2 fun G₁ G₂ S₁ S₂ ⟨hS₁, hS₂, hdom⟩ ↦ ?_
  refine (T.norm_le_iff (mul_nonneg (Real.rpow_nonneg (A.pnorm_nonneg hS₁) _)
    (Real.rpow_nonneg (B.pnorm_nonneg hS₂) _))).2 fun x' x'' ↦ ?_
  calc
    ‖T x' - T x''‖ ≤ ‖S₁ x' - S₁ x''‖ ^ (1 - θ) * ‖S₂ x' - S₂ x''‖ ^ θ := hdom x' x''
    _ ≤ (A.pnorm S₁ * dist x' x'') ^ (1 - θ) * (B.pnorm S₂ * dist x' x'') ^ θ := by
      refine mul_le_mul
        (Real.rpow_le_rpow (norm_nonneg _) ((S₁.norm_sub_le_norm_mul_dist x' x'').trans
          (mul_le_mul_of_nonneg_right (A.norm_le_pnorm hS₁) dist_nonneg)) (sub_nonneg.2 hθ1.le))
        (Real.rpow_le_rpow (norm_nonneg _) ((S₂.norm_sub_le_norm_mul_dist x' x'').trans
          (mul_le_mul_of_nonneg_right (B.norm_le_pnorm hS₂) dist_nonneg)) hθ0)
        (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (mul_nonneg (A.pnorm_nonneg hS₁) dist_nonneg) _)
    _ = (A.pnorm S₁ ^ (1 - θ) * B.pnorm S₂ ^ θ) * (dist x' x'' ^ (1 - θ) * dist x' x'' ^ θ) := by
      rw [Real.mul_rpow (A.pnorm_nonneg hS₁) dist_nonneg,
        Real.mul_rpow (B.pnorm_nonneg hS₂) dist_nonneg]; ring
    _ = (A.pnorm S₁ ^ (1 - θ) * B.pnorm S₂ ^ θ) * dist x' x'' := by
      congr 1; by_cases hd : dist x' x'' = 0
      · rw [hd, Real.zero_rpow (sub_pos.2 hθ1).ne', zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm hd)), sub_add_cancel,
          Real.rpow_one]

/-- The largest normed nonlinear ideal $[\mathrm{Lip}_0, \mathrm{Lip}]$ consisting of all
pointed Lipschitz operators equipped with the ordinary Lipschitz norm. -/
@[expose]
def allLipIdeal : NormedNonlinearIdeal :=
  ({ memSet := Set.univ, rankOne_mem := fun _ _ ↦ trivial,
     add_mem := fun _ _ ↦ trivial, comp_mem := fun _ _ _ _ ↦ trivial } :
    NonlinearIdeal).withLipNorm

@[simp]
theorem allLipIdeal_mem {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    allLipIdeal.mem T ↔ True := Iff.rfl

@[simp]
theorem allLipIdeal_pnorm {X : PointedMetricSpace} {F : RealBanachSpace} (T : LipOp X F) :
    allLipIdeal.pnorm T = ‖T‖ := rfl

/-- The full Lipschitz ideal `allLipIdeal` satisfies `HasLipLeftIdeal`. -/
theorem hasLipLeftIdeal_allLipIdeal : allLipIdeal.HasLipLeftIdeal := fun B S _ ↦
  ⟨trivial, B.norm_compLipOp_le S⟩

/-- The pointed Kuratowski isometric embedding
$\kappa_X : X \to \ell_\infty(X)$, $\kappa_X(x)(y) = d_X(x, y) - d_X(o, y)$. -/
@[expose]
def kuratowskiEmb (X : PointedMetricSpace) : LipOp X (RealBanachSpace.of (lp (fun _ : X ↦ ℝ) ⊤)) :=
  let f : X → lp (fun _ : X ↦ ℝ) ⊤ := fun x ↦ ⟨fun y ↦ dist x y - dist X.basepoint y,
    memℓp_infty ⟨dist x X.basepoint, by rintro _ ⟨y, rfl⟩; exact abs_dist_sub_le x X.basepoint y⟩⟩
  have hdiff : ∀ x' x'' : X, ‖f x' - f x''‖ ≤ dist x' x'' := fun x' x'' ↦ by
    refine lp.norm_le_of_forall_le dist_nonneg fun y ↦ ?_
    change |dist x' y - dist X.basepoint y - (dist x'' y - dist X.basepoint y)| ≤ dist x' x''
    simpa [sub_sub_sub_cancel_right] using abs_dist_sub_le x' x'' y
  LipOp.mkOfFun f ⟨1, LipschitzWith.of_dist_le_mul fun x' x'' ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]; exact hdiff x' x''⟩
    (by ext y; change dist X.basepoint y - dist X.basepoint y = 0; exact sub_self _)

@[simp]
theorem kuratowskiEmb_apply (X : PointedMetricSpace) (x y : X) :
    (kuratowskiEmb X x : X → ℝ) y = dist x y - dist X.basepoint y := rfl

/-- The pointed Kuratowski embedding is an isometric embedding:
$\|\kappa_X(x') - \kappa_X(x'')\|_{\ell_\infty(X)} = d_X(x', x'')$. -/
theorem norm_kuratowskiEmb_sub (X : PointedMetricSpace) (x' x'' : X) :
    ‖kuratowskiEmb X x' - kuratowskiEmb X x''‖ = dist x' x'' := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le dist_nonneg fun y ↦ ?_
    change |(kuratowskiEmb X x' : X → ℝ) y - (kuratowskiEmb X x'' : X → ℝ) y| ≤ dist x' x''
    rw [kuratowskiEmb_apply, kuratowskiEmb_apply, sub_sub_sub_cancel_right]
    exact abs_dist_sub_le x' x'' y
  · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (kuratowskiEmb X x' - kuratowskiEmb X x'') x''
    have heval : ‖((kuratowskiEmb X x' - kuratowskiEmb X x'' : lp (fun _ : X ↦ ℝ) ⊤) :
        X → ℝ) x''‖ = dist x' x'' := by
      change |(kuratowskiEmb X x' : X → ℝ) x'' - (kuratowskiEmb X x'' : X → ℝ) x''| = dist x' x''
      rw [kuratowskiEmb_apply, kuratowskiEmb_apply, sub_sub_sub_cancel_right, dist_self, sub_zero,
        abs_of_nonneg dist_nonneg]
    rwa [heval] at h

/-- The Lipschitz constant of the Kuratowski embedding is at most $1$. -/
theorem norm_kuratowskiEmb_le_one (X : PointedMetricSpace) : ‖kuratowskiEmb X‖ ≤ 1 :=
  ((kuratowskiEmb X).norm_le_iff zero_le_one).2 fun x' x'' ↦ by
    rw [one_mul, norm_kuratowskiEmb_sub]

private lemma factor_of_twoIdeal_allLip {A : NormedNonlinearIdeal} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    {G₁ G₂ : RealBanachSpace} {S₁ : LipOp X G₁} {S₂ : LipOp X G₂}
    (hw : IsTwoIdealInterpFactor A allLipIdeal θ T G₁ G₂ S₁ S₂) :
    ∃ S : LipOp X G₁, IsInterpolativeFactor A θ T G₁ S ∧
      A.pnorm S ^ (1 - θ) ≤ A.pnorm S₁ ^ (1 - θ) * allLipIdeal.pnorm S₂ ^ θ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1; obtain ⟨hS₁, -, hdom⟩ := hw
  let c : ℝ := ‖S₂‖ ^ (θ / (1 - θ)); let S : LipOp X G₁ := c • S₁
  have hc0 : 0 ≤ c := Real.rpow_nonneg (norm_nonneg S₂) _
  have hc_pow : c ^ (1 - θ) = ‖S₂‖ ^ θ := by
    by_cases hS20 : ‖S₂‖ = 0
    · by_cases hθz : θ = 0
      · simp [c, hS20, hθz]
      · simp [c, hS20, Real.zero_rpow (div_pos (lt_of_le_of_ne hθ0 (Ne.symm hθz)) h1θ).ne',
          Real.zero_rpow h1θ.ne', Real.zero_rpow hθz]
    · dsimp [c]; rw [← Real.rpow_mul (norm_nonneg S₂), div_mul_cancel₀ θ h1θ.ne']
  refine ⟨S, ⟨A.smul_mem c hS₁, fun x' x'' ↦ ?_⟩, ?_⟩
  · have hS_diff : ‖S x' - S x''‖ = c * ‖S₁ x' - S₁ x''‖ := by
      simp only [S, LipOp.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    have hS2_pow : ‖S₂ x' - S₂ x''‖ ^ θ ≤ ‖S₂‖ ^ θ * dist x' x'' ^ θ := by
      rw [← Real.mul_rpow (norm_nonneg S₂) dist_nonneg]
      exact Real.rpow_le_rpow (norm_nonneg _) (S₂.norm_sub_le_norm_mul_dist x' x'') hθ0
    calc ‖T x' - T x''‖ ≤ ‖S₁ x' - S₁ x''‖ ^ (1 - θ) * ‖S₂ x' - S₂ x''‖ ^ θ := hdom x' x''
      _ ≤ ‖S₁ x' - S₁ x''‖ ^ (1 - θ) * (‖S₂‖ ^ θ * dist x' x'' ^ θ) := by gcongr
      _ = ‖S x' - S x''‖ ^ (1 - θ) * dist x' x'' ^ θ := by
        rw [hS_diff, Real.mul_rpow hc0 (norm_nonneg _), hc_pow]; ring
  · rw [A.pnorm_smul c hS₁, abs_of_nonneg hc0, Real.mul_rpow hc0 (A.pnorm_nonneg hS₁), hc_pow,
      allLipIdeal_pnorm]; ring_nf; rfl

/-- Equivalence between the two-ideal procedure $(\mathfrak{A}^L, \mathrm{Lip}_0)_\theta$ and
Matter's interpolative procedure $\mathfrak{A}^L_\theta$ for $0 \le \theta < 1$
(`main.tex:1140-1152`, Remark 7). -/
theorem twoIdealInterp_allLip_mem_iff (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    (T : LipOp X F) :
    twoIdealInterpMem A allLipIdeal θ T ↔ interpMem A θ T := by
  constructor
  · rintro ⟨G₁, G₂, S₁, S₂, hw⟩
    obtain ⟨S, hw', -⟩ := factor_of_twoIdeal_allLip hθ0 hθ1 hw; exact ⟨G₁, S, hw'⟩
  · rintro ⟨G, S, hS, hdom⟩
    refine ⟨G, RealBanachSpace.of (lp (fun _ : X ↦ ℝ) ⊤), S, kuratowskiEmb X,
      hS, trivial, fun x' x'' ↦ (hdom x' x'').trans_eq (by rw [norm_kuratowskiEmb_sub X x' x''])⟩

private lemma interpNorm_eq_zero_of_not_mem {A : NormedNonlinearIdeal} {θ : ℝ}
    {X : PointedMetricSpace} {F : RealBanachSpace} {T : LipOp X F}
    (hT : ¬ interpMem A θ T) : interpNorm A θ T = 0 := by
  have hemp : interpValueSet A θ T = ∅ := by
    ext v; refine ⟨fun hv ↦ ?_, fun h ↦ h.elim⟩
    rcases hv with ⟨G, S, hw, -⟩; exact hT ⟨G, S, hw⟩
  change sInf (interpValueSet A θ T) = 0; rw [hemp, Real.sInf_empty]

/-- Norm identity $(\mathbf{A}^L, \mathrm{Lip})_\theta(T) = \mathbf{A}^L_\theta(T)$ for
$0 \le \theta < 1$ (`main.tex:1140-1152`, Remark 7). -/
theorem twoIdealInterpNorm_allLip_eq (A : NormedNonlinearIdeal) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {X : PointedMetricSpace} {F : RealBanachSpace}
    (T : LipOp X F) :
    twoIdealInterpNorm A allLipIdeal θ T = interpNorm A θ T := by
  by_cases hT : interpMem A θ T
  · have hT2 : twoIdealInterpMem A allLipIdeal θ T :=
      (twoIdealInterp_allLip_mem_iff A hθ0 hθ1 T).2 hT
    refine le_antisymm ?_ ?_
    · rw [le_interpNorm_iff hT]; intro G S hS_wit
      have hw2 : IsTwoIdealInterpFactor A allLipIdeal θ T
          G (RealBanachSpace.of (lp (fun _ : X ↦ ℝ) ⊤)) S (kuratowskiEmb X) :=
        ⟨hS_wit.1, trivial, fun x' x'' ↦
          (hS_wit.2 x' x'').trans_eq (by rw [norm_kuratowskiEmb_sub X x' x''])⟩
      have hK : allLipIdeal.pnorm (kuratowskiEmb X) ^ θ ≤ 1 := by
        rw [allLipIdeal_pnorm]
        simpa using Real.rpow_le_rpow (norm_nonneg _) (norm_kuratowskiEmb_le_one X) hθ0
      calc twoIdealInterpNorm A allLipIdeal θ T
          ≤ A.pnorm S ^ (1 - θ) * allLipIdeal.pnorm (kuratowskiEmb X) ^ θ :=
            twoIdealInterpNorm_le_of_factor hw2
        _ ≤ A.pnorm S ^ (1 - θ) * 1 := by
          gcongr; exact Real.rpow_nonneg (A.pnorm_nonneg hS_wit.1) _
        _ = A.pnorm S ^ (1 - θ) := mul_one _
    · rw [le_twoIdealInterpNorm_iff hT2]; intro G₁ G₂ S₁ S₂ hw
      obtain ⟨S, hw', hle⟩ := factor_of_twoIdeal_allLip hθ0 hθ1 hw
      exact (interpNorm_le_of_factor hw').trans hle
  · have hT2 : ¬ twoIdealInterpMem A allLipIdeal θ T :=
      fun h ↦ hT ((twoIdealInterp_allLip_mem_iff A hθ0 hθ1 T).1 h)
    have hemp2 : twoIdealInterpValueSet A allLipIdeal θ T = ∅ := by
      ext v; simp only [twoIdealInterpValueSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨G₁, G₂, S₁, S₂, hw, -⟩; exact hT2 ⟨G₁, G₂, S₁, S₂, hw⟩
    rw [interpNorm_eq_zero_of_not_mem hT]; simp [twoIdealInterpNorm, hemp2]

end Papers.arxiv_1806_06060
