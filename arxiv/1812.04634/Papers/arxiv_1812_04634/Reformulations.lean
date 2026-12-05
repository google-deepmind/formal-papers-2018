module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, "On the Curved Geometry of
   Accelerated Optimization", arXiv:1812.04634, https://arxiv.org/abs/1812.04634 (NeurIPS 2019).
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04634.PrimalDualAcceleration
public import Mathlib.Analysis.Real.Sqrt

/-!
# Reformulations of Nesterov's Accelerated Gradient Method

Formalization of Table 1 (`tab:nes`) and Appendix A ("Reformulations of the accelerated gradient
method") of Aaron Defazio, *On the Curved Geometry of Accelerated Optimization*
(`arXiv:1812.04634`, NeurIPS 2019 camera-ready), over an arbitrary real vector space `(E : Type*)
[AddCommGroup E] [Module ℝ E]`, under standard Lean axioms.

## Main declarations

- Parameter constants: `nesterovAlpha`, `nesterovGamma`, `nesterovBeta`, and parameter identities
  `nesterovAlpha_pos`, `nesterovAlpha_sq`, `one_sub_div_one_add_nesterovAlpha`,
  `one_sub_nesterovBeta`, `one_sub_nesterovBeta_ne_zero`.
- Nesterov Form I: `nesterovFormIStep`, `nesterovFormIIter`, `nesterovFormIX`, `nesterovFormIV`,
  `nesterovFormIY`.
- Nesterov Form II: `nesterovFormIIStep`, `nesterovFormIIIter`, `nesterovFormIIX`,
  `nesterovFormIIY`.
- Sutskever momentum form: `sutskeverStep`, `sutskeverIter`, `sutskeverX`, `sutskeverP`.
- Modern momentum form: `modernMomentumStep`, `modernMomentumIter`, `modernMomentumX`,
  `modernMomentumP`.
- Auslender–Teboulle (AT) form: `auslenderTeboulleStep`, `auslenderTeboulleIter`,
  `auslenderTeboulleXHat`, `auslenderTeboulleZ`, `auslenderTeboulleY`.
- Lan form: `lanStep`, `lanIter`, `lanXPrev`, `lanX`, `lanXBar`, `lanXTilde`.
- Pairwise exact algebraic equivalences (Appendix A):
  - `nesterovGamma_eq_of_req`, `nesterovFormI_gamma_eq_mu_of_cond`,
    `nesterovFormI_step_eq_formII_of_params`, `nesterovFormI_step_eq_formII`,
    `nesterovFormI_eq_formII`;
  - `sutskeverStep_eq_nesterovFormII`, `sutskever_eq_nesterovFormII`;
  - `modernMomentumStep_eq_sutskever`, `modernMomentum_eq_sutskever`;
  - `auslenderTeboulleStep_eq_nesterovFormII`, `auslenderTeboulle_eq_nesterovFormII`;
  - `lanStep_eq_bregmanAGMStep`, `lan_eq_bregmanAGM`, `auslenderTeboulle_y_eliminated`,
    `auslenderTeboulle_param_constraints`, `auslenderTeboulle_eq_bregmanAGM`;
  - Master seven-form equivalence summaries `all_agm_forms_equivalent` and
    `all_agm_forms_equivalent_zero_momentum`.

## Source correspondence

- `curved_geom2019.tex`, Table 1 (`tab:nes`, lines 250–321) and Appendix A
  ("Reformulations of the accelerated gradient method", lines 770–1018).

## Formalization notes

* Table 1 (line 298): prints `\hat{x}^k = (1 - \theta)\hat{x}^k + \theta z^{k+1}` on the
  left-hand side instead of `\hat{x}^{k+1}`; Appendix A (line 926) gives the intended
  `\hat{x}_{\mathrm{AT}}^{k+1}`, formalized in `auslenderTeboulleStep` and
  `auslenderTeboulleXHat_succ`.
* Table 1 (line 314): prints `\eta_{\mathrm{Lan}} = \gamma_{\mathrm{AT}} / \theta_{\mathrm{AT}}`,
  whereas Appendix A (line 1017) derives `1 / \eta_{\mathrm{Lan}} = \gamma_{\mathrm{AT}} /
  \theta_{\mathrm{AT}}` (i.e. `\eta_{\mathrm{Lan}} = \theta_{\mathrm{AT}} / \gamma_{\mathrm{AT}}`).
  `auslenderTeboulle_param_constraints` and `auslenderTeboulle_eq_bregmanAGM` formalize the
  Appendix A relation.
* Table 1 (line 312) and Appendix A (line 988): print `x_{\mathrm{Lan}}^k = z_{\mathrm{AT}}^k`
  alongside `\underline{x}_{\mathrm{Lan}}^k = y_{\mathrm{AT}}^k`. Under the recursive indexing
  where `x_{\mathrm{Lan}}^k = x_{\mathrm{Lan}}^{k-1} - \eta_{\mathrm{Lan}}^{-1}
  \nabla f(\underline{x}_{\mathrm{Lan}}^k)` and `z_{\mathrm{AT}}^{k+1} = z_{\mathrm{AT}}^k -
  (\gamma_{\mathrm{AT}} / \theta_{\mathrm{AT}}) \nabla f(y_{\mathrm{AT}}^k)`, the exact match
  aligns `bregmanAGMY ... k = lanXBar ... k = auslenderTeboulleY ... k`,
  `bregmanAGMX ... k = lanX ... k = auslenderTeboulleZ ... (k + 1)`, and
  `lanXPrev ... k = auslenderTeboulleZ ... k` for all `k : ℕ`, as proved in
  `auslenderTeboulle_eq_bregmanAGM`. See also `README.md` (`## Formalization Notes`) and
  `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_1812_04634

/-! ### Parameter Constants and Algebraic Identities -/

section Parameters

/-- Nesterov Form I step parameter `α = √(μ / L)`. -/
noncomputable def nesterovAlpha (μ L : ℝ) : ℝ :=
  Real.sqrt (μ / L)

/-- Definitional unfolding of `nesterovAlpha`. -/
theorem nesterovAlpha_def (μ L : ℝ) :
    nesterovAlpha μ L = Real.sqrt (μ / L) := by
  rfl

/-- Nesterov Form I constant parameter `γ = μ`. -/
def nesterovGamma (μ : ℝ) : ℝ :=
  μ

/-- Definitional unfolding of `nesterovGamma`. -/
theorem nesterovGamma_def (μ : ℝ) :
    nesterovGamma μ = μ := by
  rfl

/-- Nesterov momentum parameter `β = (√L - √μ) / (√L + √μ)`. -/
noncomputable def nesterovBeta (μ L : ℝ) : ℝ :=
  (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)

/-- Definitional unfolding of `nesterovBeta`. -/
theorem nesterovBeta_def (μ L : ℝ) :
    nesterovBeta μ L = (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ) := by
  rfl

/-- Positivity of `nesterovAlpha μ L` for `0 < μ` and `0 < L`. -/
theorem nesterovAlpha_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    0 < nesterovAlpha μ L :=
  Real.sqrt_pos.mpr (div_pos hμ hL)

/-- Square identity `nesterovAlpha μ L ^ 2 = μ / L` for `0 ≤ μ` and `0 ≤ L`. -/
theorem nesterovAlpha_sq {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) :
    nesterovAlpha μ L ^ 2 = μ / L := by
  rw [nesterovAlpha_def, Real.sq_sqrt (div_nonneg hμ hL)]

/-- Algebraic identity `(1 - nesterovAlpha μ L) / (1 + nesterovAlpha μ L) = nesterovBeta μ L`
for `0 ≤ μ` and `0 < L`. -/
theorem one_sub_div_one_add_nesterovAlpha {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    (1 - nesterovAlpha μ L) / (1 + nesterovAlpha μ L) = nesterovBeta μ L := by
  rw [nesterovAlpha_def, nesterovBeta_def, Real.sqrt_div hμ L]
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsμ_nn : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
  have hsum_ne : Real.sqrt L + Real.sqrt μ ≠ 0 := by linarith
  have hden_ne : 1 + Real.sqrt μ / Real.sqrt L ≠ 0 := by
    have hdiv : 0 ≤ Real.sqrt μ / Real.sqrt L := div_nonneg hsμ_nn hsL_pos.le
    linarith
  field_simp [hsL_pos.ne', hsum_ne, hden_ne]

/-- Closed form `1 - nesterovBeta μ L = 2 * √μ / (√L + √μ)` for `0 < L`. -/
theorem one_sub_nesterovBeta (μ : ℝ) {L : ℝ} (hL : 0 < L) :
    1 - nesterovBeta μ L = 2 * Real.sqrt μ / (Real.sqrt L + Real.sqrt μ) := by
  rw [nesterovBeta_def]
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsμ_nn : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
  have hsum_ne : Real.sqrt L + Real.sqrt μ ≠ 0 := by linarith
  field_simp [hsum_ne]
  ring

/-- Nonvanishing of `1 - nesterovBeta μ L` for `0 < μ` and `0 < L`. -/
theorem one_sub_nesterovBeta_ne_zero {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    1 - nesterovBeta μ L ≠ 0 := by
  rw [one_sub_nesterovBeta μ hL]
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  exact div_ne_zero (by positivity) (by linarith)

end Parameters

/-! ### Algorithms and State-Sequence Recurrences -/

section Algorithms

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! #### Nesterov Form I -/

/-- Single step of Nesterov's accelerated gradient method (Form I), updating `(x, v)` to
`(x', v')` via `y = (1 / (α * μ + γ)) • ((α * γ) • v + γ • x)`, `x' = y - (1 / L) • gradF y`,
and `v' = (1 - α) • v + (α * μ / γ) • y - (α / γ) • gradF y`. -/
noncomputable def nesterovFormIStep (gradF : E → E) (L μ α γ : ℝ) (s : E × E) : E × E :=
  let x := s.1
  let v := s.2
  let y := (1 / (α * μ + γ)) • ((α * γ) • v + γ • x)
  let g := gradF y
  let x' := y - (1 / L) • g
  let v' := (1 - α) • v + (α * μ / γ) • y - (α / γ) • g
  (x', v')

/-- Definitional unfolding of `nesterovFormIStep`. -/
theorem nesterovFormIStep_def (gradF : E → E) (L μ α γ : ℝ) (s : E × E) :
    nesterovFormIStep gradF L μ α γ s =
      let y := (1 / (α * μ + γ)) • ((α * γ) • s.2 + γ • s.1)
      let g := gradF y
      (y - (1 / L) • g, (1 - α) • s.2 + (α * μ / γ) • y - (α / γ) • g) := by
  rfl

/-- State pair `(x_k, v_k)` generated by `k` steps of `nesterovFormIStep` from `s₀`. -/
noncomputable def nesterovFormIIter (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E)
    (k : ℕ) : E × E :=
  (nesterovFormIStep gradF L μ α γ)^[k] s₀

/-- Primal iterate `x_k` of Nesterov Form I. -/
noncomputable def nesterovFormIX (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (nesterovFormIIter gradF L μ α γ s₀ k).1

/-- Estimate-sequence iterate `v_k` of Nesterov Form I. -/
noncomputable def nesterovFormIV (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (nesterovFormIIter gradF L μ α γ s₀ k).2

/-- Gradient-evaluation point `y_k` of Nesterov Form I. -/
noncomputable def nesterovFormIY (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  let s := nesterovFormIIter gradF L μ α γ s₀ k
  (1 / (α * μ + γ)) • ((α * γ) • s.2 + γ • s.1)

/-- Base case `k = 0` of `nesterovFormIIter`. -/
@[simp, grind =]
theorem nesterovFormIIter_zero (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) :
    nesterovFormIIter gradF L μ α γ s₀ 0 = s₀ := by
  rfl

/-- Inductive step `k + 1` of `nesterovFormIIter`. -/
theorem nesterovFormIIter_succ (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) (k : ℕ) :
    nesterovFormIIter gradF L μ α γ s₀ (k + 1) =
      nesterovFormIStep gradF L μ α γ (nesterovFormIIter gradF L μ α γ s₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Base case `k = 0` of `nesterovFormIX`. -/
@[simp, grind =]
theorem nesterovFormIX_zero (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) :
    nesterovFormIX gradF L μ α γ s₀ 0 = s₀.1 := by
  rfl

/-- Base case `k = 0` of `nesterovFormIV`. -/
@[simp, grind =]
theorem nesterovFormIV_zero (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) :
    nesterovFormIV gradF L μ α γ s₀ 0 = s₀.2 := by
  rfl

/-- Definitional expression for `nesterovFormIY` in terms of `nesterovFormIV` and
`nesterovFormIX`. -/
theorem nesterovFormIY_def (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) (k : ℕ) :
    nesterovFormIY gradF L μ α γ s₀ k =
      (1 / (α * μ + γ)) •
        ((α * γ) • nesterovFormIV gradF L μ α γ s₀ k +
          γ • nesterovFormIX gradF L μ α γ s₀ k) := by
  rfl

/-- Step recurrence for `nesterovFormIX` at `k + 1`. -/
theorem nesterovFormIX_succ (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) (k : ℕ) :
    nesterovFormIX gradF L μ α γ s₀ (k + 1) =
      nesterovFormIY gradF L μ α γ s₀ k -
        (1 / L) • gradF (nesterovFormIY gradF L μ α γ s₀ k) :=
  by simp only [nesterovFormIX, nesterovFormIY, nesterovFormIIter_succ, nesterovFormIStep]

/-- Step recurrence for `nesterovFormIV` at `k + 1`. -/
theorem nesterovFormIV_succ (gradF : E → E) (L μ α γ : ℝ) (s₀ : E × E) (k : ℕ) :
    nesterovFormIV gradF L μ α γ s₀ (k + 1) =
      (1 - α) • nesterovFormIV gradF L μ α γ s₀ k +
        (α * μ / γ) • nesterovFormIY gradF L μ α γ s₀ k -
        (α / γ) • gradF (nesterovFormIY gradF L μ α γ s₀ k) :=
  by simp only [nesterovFormIV, nesterovFormIY, nesterovFormIIter_succ, nesterovFormIStep]

/-! #### Nesterov Form II -/

/-- Single step of Nesterov's accelerated gradient method (Form II), updating `(x, y)` to
`(x', y')` via `x' = y - (1 / L) • gradF y` and `y' = x' + β • (x' - x)`. -/
noncomputable def nesterovFormIIStep (gradF : E → E) (L β : ℝ) (s : E × E) : E × E :=
  let x := s.1
  let y := s.2
  let x' := y - (1 / L) • gradF y
  let y' := x' + β • (x' - x)
  (x', y')

/-- Definitional unfolding of `nesterovFormIIStep`. -/
theorem nesterovFormIIStep_def (gradF : E → E) (L β : ℝ) (s : E × E) :
    nesterovFormIIStep gradF L β s =
      let x' := s.2 - (1 / L) • gradF s.2
      (x', x' + β • (x' - s.1)) := by
  rfl

/-- State pair `(x_k, y_k)` generated by `k` steps of `nesterovFormIIStep` from `s₀`. -/
noncomputable def nesterovFormIIIter (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    E × E :=
  (nesterovFormIIStep gradF L β)^[k] s₀

/-- Primal sequence `x_k` of Nesterov Form II. -/
noncomputable def nesterovFormIIX (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (nesterovFormIIIter gradF L β s₀ k).1

/-- Extrapolated sequence `y_k` of Nesterov Form II. -/
noncomputable def nesterovFormIIY (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (nesterovFormIIIter gradF L β s₀ k).2

/-- Base case `k = 0` of `nesterovFormIIIter`. -/
@[simp, grind =]
theorem nesterovFormIIIter_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    nesterovFormIIIter gradF L β s₀ 0 = s₀ := by
  rfl

/-- Inductive step `k + 1` of `nesterovFormIIIter`. -/
theorem nesterovFormIIIter_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    nesterovFormIIIter gradF L β s₀ (k + 1) =
      nesterovFormIIStep gradF L β (nesterovFormIIIter gradF L β s₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Base case `k = 0` of `nesterovFormIIX`. -/
@[simp, grind =]
theorem nesterovFormIIX_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    nesterovFormIIX gradF L β s₀ 0 = s₀.1 := by
  rfl

/-- Base case `k = 0` of `nesterovFormIIY`. -/
@[simp, grind =]
theorem nesterovFormIIY_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    nesterovFormIIY gradF L β s₀ 0 = s₀.2 := by
  rfl

/-- Step recurrence for `nesterovFormIIX` at `k + 1`. -/
theorem nesterovFormIIX_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    nesterovFormIIX gradF L β s₀ (k + 1) =
      nesterovFormIIY gradF L β s₀ k - (1 / L) • gradF (nesterovFormIIY gradF L β s₀ k) :=
  by simp only [nesterovFormIIX, nesterovFormIIY, nesterovFormIIIter_succ, nesterovFormIIStep]

/-- Step recurrence for `nesterovFormIIY` at `k + 1`. -/
theorem nesterovFormIIY_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    nesterovFormIIY gradF L β s₀ (k + 1) =
      nesterovFormIIX gradF L β s₀ (k + 1) +
        β • (nesterovFormIIX gradF L β s₀ (k + 1) - nesterovFormIIX gradF L β s₀ k) :=
  by simp only [nesterovFormIIY, nesterovFormIIX, nesterovFormIIIter_succ, nesterovFormIIStep]

/-! #### Sutskever Momentum Form -/

/-- Single step of Sutskever's momentum form, updating `(x, p)` to `(x', p')` via
`p' = β • p - (1 / L) • gradF (x + β • p)` and `x' = x + p'`. -/
noncomputable def sutskeverStep (gradF : E → E) (L β : ℝ) (s : E × E) : E × E :=
  let x := s.1
  let p := s.2
  let p' := β • p - (1 / L) • gradF (x + β • p)
  let x' := x + p'
  (x', p')

/-- Definitional unfolding of `sutskeverStep`. -/
theorem sutskeverStep_def (gradF : E → E) (L β : ℝ) (s : E × E) :
    sutskeverStep gradF L β s =
      let p' := β • s.2 - (1 / L) • gradF (s.1 + β • s.2)
      (s.1 + p', p') := by
  rfl

/-- State pair `(x_k, p_k)` generated by `k` steps of `sutskeverStep` from `s₀`. -/
noncomputable def sutskeverIter (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) : E × E :=
  (sutskeverStep gradF L β)^[k] s₀

/-- Primal iterate `x_k` of Sutskever's form. -/
noncomputable def sutskeverX (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (sutskeverIter gradF L β s₀ k).1

/-- Momentum iterate `p_k` of Sutskever's form. -/
noncomputable def sutskeverP (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (sutskeverIter gradF L β s₀ k).2

/-- Base case `k = 0` of `sutskeverIter`. -/
@[simp, grind =]
theorem sutskeverIter_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    sutskeverIter gradF L β s₀ 0 = s₀ := by
  rfl

/-- Inductive step `k + 1` of `sutskeverIter`. -/
theorem sutskeverIter_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    sutskeverIter gradF L β s₀ (k + 1) =
      sutskeverStep gradF L β (sutskeverIter gradF L β s₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Base case `k = 0` of `sutskeverX`. -/
@[simp, grind =]
theorem sutskeverX_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    sutskeverX gradF L β s₀ 0 = s₀.1 := by
  rfl

/-- Base case `k = 0` of `sutskeverP`. -/
@[simp, grind =]
theorem sutskeverP_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    sutskeverP gradF L β s₀ 0 = s₀.2 := by
  rfl

/-- Step recurrence for `sutskeverP` at `k + 1`. -/
theorem sutskeverP_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    sutskeverP gradF L β s₀ (k + 1) =
      β • sutskeverP gradF L β s₀ k -
        (1 / L) • gradF (sutskeverX gradF L β s₀ k + β • sutskeverP gradF L β s₀ k) :=
  by simp only [sutskeverP, sutskeverX, sutskeverIter_succ, sutskeverStep]

/-- Step recurrence for `sutskeverX` at `k + 1`. -/
theorem sutskeverX_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    sutskeverX gradF L β s₀ (k + 1) =
      sutskeverX gradF L β s₀ k + sutskeverP gradF L β s₀ (k + 1) :=
  by simp only [sutskeverX, sutskeverP, sutskeverIter_succ, sutskeverStep]

/-! #### Modern Momentum Form -/

/-- Single step of the modern momentum form, updating `(x, p)` to `(x', p')` via
`p' = β • p + gradF x` and `x' = x - (1 / L) • (gradF x + β • p')`. -/
noncomputable def modernMomentumStep (gradF : E → E) (L β : ℝ) (s : E × E) : E × E :=
  let x := s.1
  let p := s.2
  let p' := β • p + gradF x
  let x' := x - (1 / L) • (gradF x + β • p')
  (x', p')

/-- Definitional unfolding of `modernMomentumStep`. -/
theorem modernMomentumStep_def (gradF : E → E) (L β : ℝ) (s : E × E) :
    modernMomentumStep gradF L β s =
      let p' := β • s.2 + gradF s.1
      (s.1 - (1 / L) • (gradF s.1 + β • p'), p') := by
  rfl

/-- State pair `(x_k, p_k)` generated by `k` steps of `modernMomentumStep` from `s₀`. -/
noncomputable def modernMomentumIter (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    E × E :=
  (modernMomentumStep gradF L β)^[k] s₀

/-- Iterate sequence `x_k` of the modern momentum form. -/
noncomputable def modernMomentumX (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (modernMomentumIter gradF L β s₀ k).1

/-- Momentum buffer `p_k` of the modern momentum form. -/
noncomputable def modernMomentumP (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (modernMomentumIter gradF L β s₀ k).2

/-- Base case `k = 0` of `modernMomentumIter`. -/
@[simp, grind =]
theorem modernMomentumIter_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    modernMomentumIter gradF L β s₀ 0 = s₀ := by
  rfl

/-- Inductive step `k + 1` of `modernMomentumIter`. -/
theorem modernMomentumIter_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    modernMomentumIter gradF L β s₀ (k + 1) =
      modernMomentumStep gradF L β (modernMomentumIter gradF L β s₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Base case `k = 0` of `modernMomentumX`. -/
@[simp, grind =]
theorem modernMomentumX_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    modernMomentumX gradF L β s₀ 0 = s₀.1 := by
  rfl

/-- Base case `k = 0` of `modernMomentumP`. -/
@[simp, grind =]
theorem modernMomentumP_zero (gradF : E → E) (L β : ℝ) (s₀ : E × E) :
    modernMomentumP gradF L β s₀ 0 = s₀.2 := by
  rfl

/-- Step recurrence for `modernMomentumP` at `k + 1`. -/
theorem modernMomentumP_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    modernMomentumP gradF L β s₀ (k + 1) =
      β • modernMomentumP gradF L β s₀ k + gradF (modernMomentumX gradF L β s₀ k) :=
  by simp only [modernMomentumP, modernMomentumX, modernMomentumIter_succ, modernMomentumStep]

/-- Step recurrence for `modernMomentumX` at `k + 1`. -/
theorem modernMomentumX_succ (gradF : E → E) (L β : ℝ) (s₀ : E × E) (k : ℕ) :
    modernMomentumX gradF L β s₀ (k + 1) =
      modernMomentumX gradF L β s₀ k -
        (1 / L) • (gradF (modernMomentumX gradF L β s₀ k) +
          β • modernMomentumP gradF L β s₀ (k + 1)) :=
  by simp only [modernMomentumX, modernMomentumP, modernMomentumIter_succ, modernMomentumStep]

/-! #### Auslender & Teboulle (AT) Form -/

/-- Single step of the Auslender–Teboulle form, updating `(xHat, z)` to `(xHat', z')` via
`y = (1 - θ) • xHat + θ • z`, `z' = z - (γ / θ) • gradF y`, and
`xHat' = (1 - θ) • xHat + θ • z'`. -/
noncomputable def auslenderTeboulleStep (gradF : E → E) (γ θ : ℝ) (s : E × E) : E × E :=
  let xHat := s.1
  let z := s.2
  let y := (1 - θ) • xHat + θ • z
  let z' := z - (γ / θ) • gradF y
  let xHat' := (1 - θ) • xHat + θ • z'
  (xHat', z')

/-- Definitional unfolding of `auslenderTeboulleStep`. -/
theorem auslenderTeboulleStep_def (gradF : E → E) (γ θ : ℝ) (s : E × E) :
    auslenderTeboulleStep gradF γ θ s =
      let y := (1 - θ) • s.1 + θ • s.2
      let z' := s.2 - (γ / θ) • gradF y
      ((1 - θ) • s.1 + θ • z', z') := by
  rfl

/-- State pair `(xHat_k, z_k)` generated by `k` steps of `auslenderTeboulleStep` from `s₀`. -/
noncomputable def auslenderTeboulleIter (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) :
    E × E :=
  (auslenderTeboulleStep gradF γ θ)^[k] s₀

/-- Primal sequence `xHat_k` of the Auslender–Teboulle form. -/
noncomputable def auslenderTeboulleXHat (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (auslenderTeboulleIter gradF γ θ s₀ k).1

/-- Auxiliary dual-mirror sequence `z_k` of the Auslender–Teboulle form. -/
noncomputable def auslenderTeboulleZ (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (auslenderTeboulleIter gradF γ θ s₀ k).2

/-- Extrapolated evaluation point `y_k = (1 - θ) • xHat_k + θ • z_k` of the
Auslender–Teboulle form. -/
noncomputable def auslenderTeboulleY (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) : E :=
  (1 - θ) • auslenderTeboulleXHat gradF γ θ s₀ k +
    θ • auslenderTeboulleZ gradF γ θ s₀ k

/-- Base case `k = 0` of `auslenderTeboulleIter`. -/
@[simp, grind =]
theorem auslenderTeboulleIter_zero (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) :
    auslenderTeboulleIter gradF γ θ s₀ 0 = s₀ := by
  rfl

/-- Inductive step `k + 1` of `auslenderTeboulleIter`. -/
theorem auslenderTeboulleIter_succ (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) :
    auslenderTeboulleIter gradF γ θ s₀ (k + 1) =
      auslenderTeboulleStep gradF γ θ (auslenderTeboulleIter gradF γ θ s₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Base case `k = 0` of `auslenderTeboulleXHat`. -/
@[simp, grind =]
theorem auslenderTeboulleXHat_zero (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) :
    auslenderTeboulleXHat gradF γ θ s₀ 0 = s₀.1 := by
  rfl

/-- Base case `k = 0` of `auslenderTeboulleZ`. -/
@[simp, grind =]
theorem auslenderTeboulleZ_zero (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) :
    auslenderTeboulleZ gradF γ θ s₀ 0 = s₀.2 := by
  rfl

/-- Definitional unfolding of `auslenderTeboulleY`. -/
theorem auslenderTeboulleY_def (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) :
    auslenderTeboulleY gradF γ θ s₀ k =
      (1 - θ) • auslenderTeboulleXHat gradF γ θ s₀ k +
        θ • auslenderTeboulleZ gradF γ θ s₀ k := by
  rfl

/-- Step recurrence for `auslenderTeboulleZ` at `k + 1`. -/
theorem auslenderTeboulleZ_succ (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) :
    auslenderTeboulleZ gradF γ θ s₀ (k + 1) =
      auslenderTeboulleZ gradF γ θ s₀ k -
        (γ / θ) • gradF (auslenderTeboulleY gradF γ θ s₀ k) :=
  by simp only [auslenderTeboulleZ, auslenderTeboulleY, auslenderTeboulleXHat,
    auslenderTeboulleIter_succ, auslenderTeboulleStep]

/-- Step recurrence for `auslenderTeboulleXHat` at `k + 1`. -/
theorem auslenderTeboulleXHat_succ (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) :
    auslenderTeboulleXHat gradF γ θ s₀ (k + 1) =
      (1 - θ) • auslenderTeboulleXHat gradF γ θ s₀ k +
        θ • auslenderTeboulleZ gradF γ θ s₀ (k + 1) :=
  by simp only [auslenderTeboulleXHat, auslenderTeboulleZ, auslenderTeboulleIter_succ,
    auslenderTeboulleStep]

/-! #### Lan Form -/

/-- Single step of Lan's three-point form, updating `(xPrev, x, xBar)` to `(x, x', xBar')`
via `xTilde = α • (x - xPrev) + x`, `xBar' = (1 / (1 + τ)) • (xTilde + τ • xBar)`, and
`x' = x - (1 / η) • gradF xBar'`. -/
noncomputable def lanStep (gradF : E → E) (η τ α : ℝ) (s : E × E × E) : E × E × E :=
  let xPrev := s.1
  let x := s.2.1
  let xBar := s.2.2
  let xTilde := α • (x - xPrev) + x
  let xBar' := (1 / (1 + τ)) • (xTilde + τ • xBar)
  let x' := x - (1 / η) • gradF xBar'
  (x, x', xBar')

/-- Definitional unfolding of `lanStep`. -/
theorem lanStep_def (gradF : E → E) (η τ α : ℝ) (s : E × E × E) :
    lanStep gradF η τ α s =
      let xTilde := α • (s.2.1 - s.1) + s.2.1
      let xBar' := (1 / (1 + τ)) • (xTilde + τ • s.2.2)
      (s.2.1, s.2.1 - (1 / η) • gradF xBar', xBar') := by
  rfl

/-- State triple `(x_{k-1}, x_k, xBar_k)` generated by `k` steps of `lanStep` from `s₀`. -/
noncomputable def lanIter (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) :
    E × E × E :=
  (lanStep gradF η τ α)^[k] s₀

/-- Delayed iterate `x_{k-1}` of Lan's form. -/
noncomputable def lanXPrev (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) : E :=
  (lanIter gradF η τ α s₀ k).1

/-- Current iterate `x_k` of Lan's form. -/
noncomputable def lanX (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) : E :=
  (lanIter gradF η τ α s₀ k).2.1

/-- Averaged gradient-evaluation sequence `xBar_k` of Lan's form. -/
noncomputable def lanXBar (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) : E :=
  (lanIter gradF η τ α s₀ k).2.2

/-- Extrapolated point `α • (x_k - x_{k-1}) + x_k` used to form `xBar_{k+1}`. -/
noncomputable def lanXTilde (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) : E :=
  α • (lanX gradF η τ α s₀ k - lanXPrev gradF η τ α s₀ k) + lanX gradF η τ α s₀ k

/-- Base case `k = 0` of `lanIter`. -/
@[simp, grind =]
theorem lanIter_zero (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) :
    lanIter gradF η τ α s₀ 0 = s₀ := by
  rfl

/-- Inductive step `k + 1` of `lanIter`. -/
theorem lanIter_succ (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) :
    lanIter gradF η τ α s₀ (k + 1) =
      lanStep gradF η τ α (lanIter gradF η τ α s₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Base case `k = 0` of `lanXPrev`. -/
@[simp, grind =]
theorem lanXPrev_zero (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) :
    lanXPrev gradF η τ α s₀ 0 = s₀.1 := by
  rfl

/-- Base case `k = 0` of `lanX`. -/
@[simp, grind =]
theorem lanX_zero (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) :
    lanX gradF η τ α s₀ 0 = s₀.2.1 := by
  rfl

/-- Base case `k = 0` of `lanXBar`. -/
@[simp, grind =]
theorem lanXBar_zero (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) :
    lanXBar gradF η τ α s₀ 0 = s₀.2.2 := by
  rfl

/-- Definitional unfolding of `lanXTilde`. -/
theorem lanXTilde_def (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) :
    lanXTilde gradF η τ α s₀ k =
      α • (lanX gradF η τ α s₀ k - lanXPrev gradF η τ α s₀ k) +
        lanX gradF η τ α s₀ k := by
  rfl

/-- Delayed iterate identity `lanXPrev ... (k + 1) = lanX ... k`. -/
theorem lanXPrev_succ (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) :
    lanXPrev gradF η τ α s₀ (k + 1) = lanX gradF η τ α s₀ k :=
  by simp only [lanXPrev, lanX, lanIter_succ, lanStep]

/-- Step recurrence for `lanXBar` at `k + 1`. -/
theorem lanXBar_succ (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) :
    lanXBar gradF η τ α s₀ (k + 1) =
      (1 / (1 + τ)) • (lanXTilde gradF η τ α s₀ k + τ • lanXBar gradF η τ α s₀ k) :=
  by simp only [lanXBar, lanXTilde, lanX, lanXPrev, lanIter_succ, lanStep]

/-- Step recurrence for `lanX` at `k + 1`. -/
theorem lanX_succ (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) :
    lanX gradF η τ α s₀ (k + 1) =
      lanX gradF η τ α s₀ k - (1 / η) • gradF (lanXBar gradF η τ α s₀ (k + 1)) :=
  by simp only [lanX, lanXBar, lanIter_succ, lanStep]

/-- Eliminated `lanXBar` update expressing `lanXBar ... (k + 1)` directly in terms of
`lanXBar ... k`, `lanX ... k`, and `lanXPrev ... k`. -/
theorem lanXBar_succ_eliminated (gradF : E → E) (η τ α : ℝ) (s₀ : E × E × E) (k : ℕ) :
    lanXBar gradF η τ α s₀ (k + 1) =
      (1 / (1 + τ)) •
        (τ • lanXBar gradF η τ α s₀ k + lanX gradF η τ α s₀ k +
          α • (lanX gradF η τ α s₀ k - lanXPrev gradF η τ α s₀ k)) := by
  rw [lanXBar_succ, lanXTilde_def]
  congr 1
  abel

end Algorithms

/-! ### Pairwise Exact Algebraic Equivalences -/

section PairwiseEquivalences

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! #### 1. Nesterov Form I and Form II -/

/-- Solving Nesterov's compatibility requirement `γ = (1 - α) * γ + α * μ` yields `γ = μ`
whenever `α ≠ 0`. -/
theorem nesterovGamma_eq_of_req {α γ μ : ℝ} (hα : α ≠ 0)
    (hreq : γ = (1 - α) * γ + α * μ) : γ = μ := by
  have h : α * (γ - μ) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hα)

/-- Specialization of `nesterovGamma_eq_of_req` to `α = nesterovAlpha μ L` for `0 < μ` and
`0 < L`, yielding `γ = nesterovGamma μ`. -/
theorem nesterovFormI_gamma_eq_mu_of_cond {μ L γ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hreq : γ = (1 - nesterovAlpha μ L) * γ + nesterovAlpha μ L * μ) :
    γ = nesterovGamma μ := by
  rw [nesterovGamma_def]
  exact nesterovGamma_eq_of_req (nesterovAlpha_pos hμ hL).ne' hreq

private lemma formI_step_eq_formII_aux
    {L μ α γ β : ℝ} (hγ : γ = μ) (hα0 : α ≠ 0) (hα1 : α + 1 ≠ 0) (hα_sq : α ^ 2 = μ / L)
    (hβ : β = (1 - α) / (1 + α)) (hμ0 : μ ≠ 0) (hL0 : L ≠ 0) (x v y g : E)
    (hy : y = (1 / (α + 1)) • (α • v + x)) :
    let x' := y - (1 / L) • g
    let v' := (1 - α) • v + (α * μ / γ) • y - (α / γ) • g
    (1 / (α + 1)) • (α • v' + x') = x' + β • (x' - x) ∧
      v' = x + (1 / α) • (x' - x) := by
  have h1α : 1 + α ≠ 0 := by rwa [add_comm]
  have hv_eq : v = ((α + 1) / α) • y - (1 / α) • x := by
    rw [hy]
    simp only [smul_add, smul_smul]
    have hc1 : ((α + 1) / α) * ((1 / (α + 1)) * α) = 1 := by field_simp [hα0, hα1]
    have hc2 : ((α + 1) / α) * (1 / (α + 1)) = 1 / α := by field_simp [hα0, hα1]
    rw [hc1, hc2, one_smul, add_sub_cancel_right]
  have hv' : (1 - α) • v + (α * μ / γ) • y - (α / γ) • g =
      x + (1 / α) • ((y - (1 / L) • g) - x) := by
    have ha_y : (1 - α) * ((α + 1) / α) + α * μ / γ = 1 / α := by
      subst hγ; field_simp [hα0, hμ0]; ring
    have ha_x : -((1 - α) * (1 / α)) = 1 - 1 / α := by
      field_simp [hα0]; ring
    have ha_g : α / γ = (1 / α) * (1 / L) := by
      subst hγ
      have hsq : α ^ 2 * L = γ := by rw [hα_sq, div_mul_cancel₀ _ hL0]
      calc
        α / γ = α / (α ^ 2 * L) := by rw [hsq]
        _ = (1 / α) * (1 / L) := by field_simp [hα0, hL0]
    have hlhs : (1 - α) • (((α + 1) / α) • y - (1 / α) • x) + (α * μ / γ) • y -
        (α / γ) • g =
        ((1 - α) * ((α + 1) / α) + α * μ / γ) • y + (-((1 - α) * (1 / α))) • x -
          (α / γ) • g := by
      rw [smul_sub, smul_smul, smul_smul, add_smul, neg_smul]
      abel
    have hrhs : x + (1 / α) • ((y - (1 / L) • g) - x) =
        (1 / α) • y + (1 - 1 / α) • x - ((1 / α) * (1 / L)) • g := by
      rw [smul_sub, smul_sub, smul_smul, sub_smul, one_smul]
      abel
    rw [hv_eq, hlhs, hrhs, ha_y, ha_x, ha_g]
  refine ⟨?_, hv'⟩
  rw [hv']
  have hy_aux : ∀ u : E,
      (1 / (α + 1)) • (α • (x + (1 / α) • (u - x)) + u) = u + β • (u - x) := by
    intro u
    have hc_u : (1 / (α + 1)) * (α * (1 / α)) + 1 / (α + 1) = 1 + β := by
      rw [hβ]; field_simp [hα0, h1α]; ring
    have hc_x : (1 / (α + 1)) * α - (1 / (α + 1)) * (α * (1 / α)) = -β := by
      rw [hβ]; field_simp [hα0, h1α]; ring
    have hlhs : (1 / (α + 1)) • (α • (x + (1 / α) • (u - x)) + u) =
        ((1 / (α + 1)) * (α * (1 / α)) + 1 / (α + 1)) • u +
          ((1 / (α + 1)) * α - (1 / (α + 1)) * (α * (1 / α))) • x := by
      simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]
      abel
    have hrhs : u + β • (u - x) = (1 + β) • u + (-β) • x := by
      rw [smul_sub, add_smul, one_smul, neg_smul]
      abel
    rw [hlhs, hrhs, hc_u, hc_x]
  exact hy_aux (y - (1 / L) • g)

/-- One-step semi-conjugacy from `nesterovFormIStep` to `nesterovFormIIStep` under the map
`(x, v) ↦ (x, (1 / (α + 1)) • (α • v + x))`, together with the velocity identity
`v' = x + (1 / α) • (x' - x)`, for parameters satisfying `γ = μ`, `α ≠ 0`, `α + 1 ≠ 0`,
`α ^ 2 = μ / L`, and `β = (1 - α) / (1 + α)`. -/
theorem nesterovFormI_step_eq_formII_of_params (gradF : E → E) {L μ α γ β : ℝ}
    (hγ : γ = μ) (hα0 : α ≠ 0) (hα1 : α + 1 ≠ 0) (hα_sq : α ^ 2 = μ / L)
    (hβ : β = (1 - α) / (1 + α)) (s : E × E) :
    let s' := nesterovFormIStep gradF L μ α γ s
    (s'.1, (1 / (α + 1)) • (α • s'.2 + s'.1)) =
        nesterovFormIIStep gradF L β (s.1, (1 / (α + 1)) • (α • s.2 + s.1)) ∧
      s'.2 = s.1 + (1 / α) • (s'.1 - s.1) := by
  have hμ0 : μ ≠ 0 := by
    intro h
    apply hα0
    rw [← sq_eq_zero_iff, hα_sq, h, zero_div]
  have hL0 : L ≠ 0 := by
    intro h
    apply hα0
    rw [← sq_eq_zero_iff, hα_sq, h, div_zero]
  have hy_eq : (1 / (α * μ + γ)) • ((α * γ) • s.2 + γ • s.1) =
      (1 / (α + 1)) • (α • s.2 + s.1) := by
    subst hγ
    simp only [smul_add, smul_smul]
    congr 1
    · congr 1; field_simp [hμ0, hα1]
    · congr 1; field_simp [hμ0, hα1]
  have haux := formI_step_eq_formII_aux hγ hα0 hα1 hα_sq hβ hμ0 hL0 s.1 s.2
    ((1 / (α + 1)) • (α • s.2 + s.1)) (gradF ((1 / (α + 1)) • (α • s.2 + s.1))) rfl
  rw [nesterovFormIStep_def, nesterovFormIIStep_def]
  dsimp only
  rw [hy_eq]
  exact ⟨Prod.ext rfl haux.1, haux.2⟩

/-- One-step semi-conjugacy from `nesterovFormIStep` to `nesterovFormIIStep` at the standard
strongly convex parameters `α = nesterovAlpha μ L`, `γ = nesterovGamma μ`, and
`β = nesterovBeta μ L` for `0 < μ` and `0 < L`. -/
theorem nesterovFormI_step_eq_formII (gradF : E → E) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (s : E × E) :
    let α := nesterovAlpha μ L
    let γ := nesterovGamma μ
    let β := nesterovBeta μ L
    let s' := nesterovFormIStep gradF L μ α γ s
    (s'.1, (1 / (α + 1)) • (α • s'.2 + s'.1)) =
        nesterovFormIIStep gradF L β (s.1, (1 / (α + 1)) • (α • s.2 + s.1)) ∧
      s'.2 = s.1 + (1 / α) • (s'.1 - s.1) := by
  have hα_pos : 0 < nesterovAlpha μ L := nesterovAlpha_pos hμ hL
  exact nesterovFormI_step_eq_formII_of_params gradF (nesterovGamma_def μ) hα_pos.ne'
    (by linarith) (nesterovAlpha_sq hμ.le hL.le)
    (one_sub_div_one_add_nesterovAlpha hμ.le hL).symm s

/-- Equivalence of all iterates of Nesterov Form I and Form II for `0 < μ` and `0 < L`:
starting Form I at `(x₀, v₀)` and Form II at `(x₀, (1 / (α + 1)) • (α • v₀ + x₀))`, the
sequences `x_k` and `y_k` coincide for all `k : ℕ`, and `v_{k+1} = x_k + (1 / α) • (x_{k+1} -
x_k)`. -/
theorem nesterovFormI_eq_formII (gradF : E → E) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (x₀ v₀ : E) (k : ℕ) :
    let α := nesterovAlpha μ L
    let γ := nesterovGamma μ
    let β := nesterovBeta μ L
    let y₀ := (1 / (α + 1)) • (α • v₀ + x₀)
    nesterovFormIX gradF L μ α γ (x₀, v₀) k = nesterovFormIIX gradF L β (x₀, y₀) k ∧
      nesterovFormIY gradF L μ α γ (x₀, v₀) k = nesterovFormIIY gradF L β (x₀, y₀) k ∧
      nesterovFormIV gradF L μ α γ (x₀, v₀) (k + 1) =
        nesterovFormIIX gradF L β (x₀, y₀) k +
          (1 / α) •
            (nesterovFormIIX gradF L β (x₀, y₀) (k + 1) -
              nesterovFormIIX gradF L β (x₀, y₀) k) := by
  intro α γ β y₀
  have hpair : ∀ m : ℕ,
      let sI := nesterovFormIIter gradF L μ α γ (x₀, v₀) m
      (sI.1, (1 / (α + 1)) • (α • sI.2 + sI.1)) =
        nesterovFormIIIter gradF L β (x₀, y₀) m := by
    intro m
    induction m with
    | zero => simp [y₀]
    | succ m ih =>
      rw [nesterovFormIIter_succ, nesterovFormIIIter_succ, ← ih]
      exact (nesterovFormI_step_eq_formII gradF hμ hL _).1
  have hk := hpair k
  have hx : nesterovFormIX gradF L μ α γ (x₀, v₀) k =
      nesterovFormIIX gradF L β (x₀, y₀) k := by
    simpa only [nesterovFormIX, nesterovFormIIX] using congrArg Prod.fst hk
  have hy : nesterovFormIY gradF L μ α γ (x₀, v₀) k =
      nesterovFormIIY gradF L β (x₀, y₀) k := by
    have hy_snd := congrArg Prod.snd hk
    have hy_eq : nesterovFormIY gradF L μ α γ (x₀, v₀) k =
        (1 / (α + 1)) •
          (α • nesterovFormIV gradF L μ α γ (x₀, v₀) k +
            nesterovFormIX gradF L μ α γ (x₀, v₀) k) := by
      rw [nesterovFormIY_def]
      simp only [nesterovFormIX, nesterovFormIV, γ, nesterovGamma_def, smul_add, smul_smul]
      have hα1 : α + 1 ≠ 0 := by linarith [nesterovAlpha_pos hμ hL]
      congr 1
      · congr 1; field_simp [hμ.ne', hα1]
      · congr 1; field_simp [hμ.ne', hα1]
    rw [hy_eq]
    simpa only [nesterovFormIX, nesterovFormIV, nesterovFormIIY] using hy_snd
  have hv : nesterovFormIV gradF L μ α γ (x₀, v₀) (k + 1) =
      nesterovFormIIX gradF L β (x₀, y₀) k +
        (1 / α) •
          (nesterovFormIIX gradF L β (x₀, y₀) (k + 1) -
            nesterovFormIIX gradF L β (x₀, y₀) k) := by
    have hstep := (nesterovFormI_step_eq_formII gradF hμ hL
      (nesterovFormIIter gradF L μ α γ (x₀, v₀) k)).2
    have hxk1 : nesterovFormIX gradF L μ α γ (x₀, v₀) (k + 1) =
        nesterovFormIIX gradF L β (x₀, y₀) (k + 1) := by
      simpa only [nesterovFormIX, nesterovFormIIX] using congrArg Prod.fst (hpair (k + 1))
    rw [← hx, ← hxk1]
    simpa only [nesterovFormIV, nesterovFormIX, nesterovFormIIter_succ] using hstep
  exact ⟨hx, hy, hv⟩

/-! #### 2. Sutskever Momentum Form and Nesterov Form II -/

/-- One-step conjugacy from `sutskeverStep` to `nesterovFormIIStep` under `(x, p) ↦
(x, x + β • p)`, together with `p' = x' - x`. -/
theorem sutskeverStep_eq_nesterovFormII (gradF : E → E) (L β : ℝ) (s : E × E) :
    let s' := sutskeverStep gradF L β s
    (s'.1, s'.1 + β • s'.2) = nesterovFormIIStep gradF L β (s.1, s.1 + β • s.2) ∧
      s'.2 = s'.1 - s.1 := by
  rw [sutskeverStep_def, nesterovFormIIStep_def]
  dsimp only
  have hx' : s.1 + (β • s.2 - (1 / L) • gradF (s.1 + β • s.2)) =
      s.1 + β • s.2 - (1 / L) • gradF (s.1 + β • s.2) := by
    abel
  refine ⟨Prod.ext hx' ?_, by abel⟩
  rw [hx']
  have hp' : (s.1 + β • s.2 - (1 / L) • gradF (s.1 + β • s.2)) - s.1 =
      β • s.2 - (1 / L) • gradF (s.1 + β • s.2) := by
    abel
  rw [hp']

/-- Equivalence of iterates of Sutskever's momentum form and Nesterov Form II: starting
Sutskever at `(x₀, p₀)` and Form II at `(x₀, x₀ + β • p₀)`, for all `k : ℕ`,
`sutskeverX ... k = nesterovFormIIX ... k`,
`sutskeverX ... k + β • sutskeverP ... k = nesterovFormIIY ... k`, and
`sutskeverP ... (k + 1) = nesterovFormIIX ... (k + 1) - nesterovFormIIX ... k`. -/
theorem sutskever_eq_nesterovFormII (gradF : E → E) (L β : ℝ) (x₀ p₀ : E) (k : ℕ) :
    let sII₀ := (x₀, x₀ + β • p₀)
    sutskeverX gradF L β (x₀, p₀) k = nesterovFormIIX gradF L β sII₀ k ∧
      sutskeverX gradF L β (x₀, p₀) k + β • sutskeverP gradF L β (x₀, p₀) k =
        nesterovFormIIY gradF L β sII₀ k ∧
      sutskeverP gradF L β (x₀, p₀) (k + 1) =
        nesterovFormIIX gradF L β sII₀ (k + 1) - nesterovFormIIX gradF L β sII₀ k := by
  intro sII₀
  have hpair : ∀ m : ℕ,
      let s := sutskeverIter gradF L β (x₀, p₀) m
      (s.1, s.1 + β • s.2) = nesterovFormIIIter gradF L β sII₀ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sutskeverIter_succ, nesterovFormIIIter_succ, ← ih]
      exact (sutskeverStep_eq_nesterovFormII gradF L β _).1
  have hk := hpair k
  have hk1 := hpair (k + 1)
  have hx : sutskeverX gradF L β (x₀, p₀) k = nesterovFormIIX gradF L β sII₀ k := by
    simpa only [sutskeverX, nesterovFormIIX] using congrArg Prod.fst hk
  have hy : sutskeverX gradF L β (x₀, p₀) k + β • sutskeverP gradF L β (x₀, p₀) k =
      nesterovFormIIY gradF L β sII₀ k := by
    simpa only [sutskeverX, sutskeverP, nesterovFormIIY] using congrArg Prod.snd hk
  have hp : sutskeverP gradF L β (x₀, p₀) (k + 1) =
      nesterovFormIIX gradF L β sII₀ (k + 1) - nesterovFormIIX gradF L β sII₀ k := by
    have hstep := (sutskeverStep_eq_nesterovFormII gradF L β
      (sutskeverIter gradF L β (x₀, p₀) k)).2
    have hxk1 : sutskeverX gradF L β (x₀, p₀) (k + 1) =
        nesterovFormIIX gradF L β sII₀ (k + 1) := by
      simpa only [sutskeverX, nesterovFormIIX] using congrArg Prod.fst hk1
    rw [← hx, ← hxk1]
    simpa only [sutskeverP, sutskeverX, sutskeverIter_succ] using hstep
  exact ⟨hx, hy, hp⟩

/-! #### 3. Modern Momentum Form and Sutskever Form -/

/-- One-step conjugacy from `sutskeverStep` to `modernMomentumStep` under `(x, p) ↦
(x + β • p, (-L) • p)` whenever `L ≠ 0`. -/
theorem modernMomentumStep_eq_sutskever (gradF : E → E) {L : ℝ} (hL : L ≠ 0) (β : ℝ)
    (s : E × E) :
    let s' := sutskeverStep gradF L β s
    (s'.1 + β • s'.2, (-L) • s'.2) =
      modernMomentumStep gradF L β (s.1 + β • s.2, (-L) • s.2) := by
  rw [sutskeverStep_def, modernMomentumStep_def]
  dsimp only
  have hp_eq : (-L) • (β • s.2 - (1 / L) • gradF (s.1 + β • s.2)) =
      β • ((-L) • s.2) + gradF (s.1 + β • s.2) := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul]
    have h1 : (-L) * β = β * (-L) := mul_comm _ _
    have h2 : (-L) * (1 / L) = -1 := by field_simp [hL]
    rw [h1, h2, neg_smul, one_smul, sub_neg_eq_add]
  refine Prod.ext ?_ hp_eq
  rw [← hp_eq]
  have h3 : (1 / L) * β * (-L) = -β := by field_simp [hL]
  have hneg : (-β) • (β • s.2 - (1 / L) • gradF (s.1 + β • s.2)) =
      -(β • (β • s.2 - (1 / L) • gradF (s.1 + β • s.2))) :=
    neg_smul _ _
  rw [smul_add, smul_smul, smul_smul, h3, hneg]
  abel

/-- Equivalence of iterates of the modern momentum form and Sutskever's form for `L ≠ 0`:
starting Sutskever at `(x₀, p₀)` and Modern Momentum at `(x₀ + β • p₀, (-L) • p₀)`,
for all `k : ℕ`, `modernMomentumX ... k = sutskeverX ... k + β • sutskeverP ... k` and
`modernMomentumP ... k = (-L) • sutskeverP ... k`. -/
theorem modernMomentum_eq_sutskever (gradF : E → E) {L : ℝ} (hL : L ≠ 0) (β : ℝ)
    (x₀ p₀ : E) (k : ℕ) :
    let sMod₀ := (x₀ + β • p₀, (-L) • p₀)
    modernMomentumX gradF L β sMod₀ k =
        sutskeverX gradF L β (x₀, p₀) k + β • sutskeverP gradF L β (x₀, p₀) k ∧
      modernMomentumP gradF L β sMod₀ k =
        (-L) • sutskeverP gradF L β (x₀, p₀) k := by
  intro sMod₀
  have hpair : ∀ m : ℕ,
      let s := sutskeverIter gradF L β (x₀, p₀) m
      (s.1 + β • s.2, (-L) • s.2) = modernMomentumIter gradF L β sMod₀ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sutskeverIter_succ, modernMomentumIter_succ, ← ih]
      exact modernMomentumStep_eq_sutskever gradF hL β _
  have hk := hpair k
  exact ⟨by simpa only [modernMomentumX, sutskeverX, sutskeverP] using (congrArg Prod.fst hk).symm,
    by simpa only [modernMomentumP, sutskeverP] using (congrArg Prod.snd hk).symm⟩

/-! #### 4. Auslender & Teboulle Form and Nesterov Form II -/

/-- One-step conjugacy from `auslenderTeboulleStep` to `nesterovFormIIStep` under `(xHat, z) ↦
(xHat, (1 - θ) • xHat + θ • z)`, together with `θ • z' = xHat' - (1 - θ) • xHat`, for
`γ = 1 / L`, `θ = 1 - β`, and `θ ≠ 0`. -/
theorem auslenderTeboulleStep_eq_nesterovFormII (gradF : E → E) {L β γ θ : ℝ}
    (hγ : γ = 1 / L) (hθ : θ = 1 - β) (hθ_ne : θ ≠ 0) (s : E × E) :
    let s' := auslenderTeboulleStep gradF γ θ s
    (s'.1, (1 - θ) • s'.1 + θ • s'.2) =
        nesterovFormIIStep gradF L β (s.1, (1 - θ) • s.1 + θ • s.2) ∧
      θ • s'.2 = s'.1 - (1 - θ) • s.1 := by
  rw [auslenderTeboulleStep_def, nesterovFormIIStep_def]
  dsimp only
  have hxHat' : (1 - θ) • s.1 + θ • (s.2 - (γ / θ) • gradF ((1 - θ) • s.1 + θ • s.2)) =
      ((1 - θ) • s.1 + θ • s.2) -
        (1 / L) • gradF ((1 - θ) • s.1 + θ • s.2) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ γ hθ_ne, hγ]
    abel
  have hz'_rel : θ • (s.2 - (γ / θ) • gradF ((1 - θ) • s.1 + θ • s.2)) =
      ((1 - θ) • s.1 + θ • (s.2 - (γ / θ) • gradF ((1 - θ) • s.1 + θ • s.2))) -
        (1 - θ) • s.1 := by
    abel
  refine ⟨Prod.ext hxHat' ?_, hz'_rel⟩
  rw [hz'_rel, hxHat', show 1 - θ = β by linarith, smul_sub]
  abel

/-- Equivalence of iterates of the Auslender–Teboulle form and Nesterov Form II: for `γ = 1 / L`,
`θ = 1 - β`, and `θ ≠ 0`, starting AT at `(xHat₀, z₀)` and Form II at `(xHat₀, (1 - θ) • xHat₀
+ θ • z₀)`, for all `k : ℕ`, `auslenderTeboulleXHat ... k = nesterovFormIIX ... k`,
`auslenderTeboulleY ... k = nesterovFormIIY ... k`, and
`θ • auslenderTeboulleZ ... (k + 1) = xHat_{k+1} - (1 - θ) • xHat_k`. -/
theorem auslenderTeboulle_eq_nesterovFormII (gradF : E → E) {L β γ θ : ℝ}
    (hγ : γ = 1 / L) (hθ : θ = 1 - β) (hθ_ne : θ ≠ 0) (xHat₀ z₀ : E) (k : ℕ) :
    let sII₀ := (xHat₀, (1 - θ) • xHat₀ + θ • z₀)
    auslenderTeboulleXHat gradF γ θ (xHat₀, z₀) k = nesterovFormIIX gradF L β sII₀ k ∧
      auslenderTeboulleY gradF γ θ (xHat₀, z₀) k = nesterovFormIIY gradF L β sII₀ k ∧
      θ • auslenderTeboulleZ gradF γ θ (xHat₀, z₀) (k + 1) =
        auslenderTeboulleXHat gradF γ θ (xHat₀, z₀) (k + 1) -
          (1 - θ) • auslenderTeboulleXHat gradF γ θ (xHat₀, z₀) k := by
  intro sII₀
  have hpair : ∀ m : ℕ,
      let s := auslenderTeboulleIter gradF γ θ (xHat₀, z₀) m
      (s.1, (1 - θ) • s.1 + θ • s.2) = nesterovFormIIIter gradF L β sII₀ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [auslenderTeboulleIter_succ, nesterovFormIIIter_succ, ← ih]
      exact (auslenderTeboulleStep_eq_nesterovFormII gradF hγ hθ hθ_ne _).1
  have hk := hpair k
  have hx : auslenderTeboulleXHat gradF γ θ (xHat₀, z₀) k =
      nesterovFormIIX gradF L β sII₀ k := by
    simpa only [auslenderTeboulleXHat, nesterovFormIIX] using congrArg Prod.fst hk
  have hy : auslenderTeboulleY gradF γ θ (xHat₀, z₀) k =
      nesterovFormIIY gradF L β sII₀ k := by
    rw [auslenderTeboulleY_def]
    simpa only [auslenderTeboulleXHat, auslenderTeboulleZ, nesterovFormIIY] using
      congrArg Prod.snd hk
  have hz : θ • auslenderTeboulleZ gradF γ θ (xHat₀, z₀) (k + 1) =
      auslenderTeboulleXHat gradF γ θ (xHat₀, z₀) (k + 1) -
        (1 - θ) • auslenderTeboulleXHat gradF γ θ (xHat₀, z₀) k := by
    rw [auslenderTeboulleXHat_succ]
    abel
  exact ⟨hx, hy, hz⟩

/-! #### 5. Lan Form, Bregman AGM, and Auslender & Teboulle Form -/

/-- One-step projection from `lanStep` to `bregmanAGMStep`: whenever the momentum invariant
`x - xPrev = -(1 / η) • gradF xBar` holds, `lanStep gradF η τ α (xPrev, x, xBar)` projects via
`(a, b, c) ↦ (b, c)` to `bregmanAGMStep gradF η τ α (x, xBar)` and preserves the invariant. -/
theorem lanStep_eq_bregmanAGMStep (gradF : E → E) (η τ α : ℝ) {xPrev x xBar : E}
    (hinv : x - xPrev = -(1 / η) • gradF xBar) :
    let s' := lanStep gradF η τ α (xPrev, x, xBar)
    (s'.2.1, s'.2.2) = bregmanAGMStep gradF η τ α (x, xBar) ∧
      s'.2.1 - s'.1 = -(1 / η) • gradF s'.2.2 := by
  rw [lanStep_def, bregmanAGMStep_def]
  dsimp only
  have hxTilde : α • (x - xPrev) + x = x - (α / η) • gradF xBar := by
    rw [hinv, smul_smul, show α * -(1 / η) = -(α / η) by ring, neg_smul]
    abel
  rw [hxTilde]
  exact ⟨rfl, by rw [neg_smul]; abel⟩

/-- Equivalence of iterates of Lan's form and Bregman AGM (`PrimalDualAcceleration.lean`):
whenever `x₀ - xNeg1 = -(1 / η) • gradF xBar₀`, for all `k : ℕ`,
`lanX ... k = bregmanAGMX ... k`, `lanXBar ... k = bregmanAGMY ... k`, and the invariant
`lanX ... k - lanXPrev ... k = -(1 / η) • gradF (lanXBar ... k)` holds. -/
theorem lan_eq_bregmanAGM (gradF : E → E) (η τ α : ℝ) {xNeg1 x₀ xBar₀ : E}
    (hinit : x₀ - xNeg1 = -(1 / η) • gradF xBar₀) (k : ℕ) :
    lanX gradF η τ α (xNeg1, x₀, xBar₀) k = bregmanAGMX gradF η τ α (x₀, xBar₀) k ∧
      lanXBar gradF η τ α (xNeg1, x₀, xBar₀) k = bregmanAGMY gradF η τ α (x₀, xBar₀) k ∧
      lanX gradF η τ α (xNeg1, x₀, xBar₀) k - lanXPrev gradF η τ α (xNeg1, x₀, xBar₀) k =
        -(1 / η) • gradF (lanXBar gradF η τ α (xNeg1, x₀, xBar₀) k) := by
  have hpair : ∀ m : ℕ,
      let s := lanIter gradF η τ α (xNeg1, x₀, xBar₀) m
      (s.2.1, s.2.2) = bregmanAGMIter gradF η τ α (x₀, xBar₀) m ∧
        s.2.1 - s.1 = -(1 / η) • gradF s.2.2 := by
    intro m
    induction m with
    | zero => exact ⟨rfl, hinit⟩
    | succ m ih =>
      rw [lanIter_succ, bregmanAGMIter_succ, ← ih.1]
      exact lanStep_eq_bregmanAGMStep gradF η τ α ih.2
  have hk := hpair k
  exact ⟨congrArg Prod.fst hk.1, congrArg Prod.snd hk.1, hk.2⟩

/-- Eliminated recurrence for `auslenderTeboulleY` with `xHat` eliminated:
`y_{k+1} = (1 - θ) • y_k + θ • z_{k+1} + ((1 - θ) * θ) • (z_{k+1} - z_k)`. -/
theorem auslenderTeboulle_y_eliminated (gradF : E → E) (γ θ : ℝ) (s₀ : E × E) (k : ℕ) :
    auslenderTeboulleY gradF γ θ s₀ (k + 1) =
      (1 - θ) • auslenderTeboulleY gradF γ θ s₀ k +
        θ • auslenderTeboulleZ gradF γ θ s₀ (k + 1) +
        ((1 - θ) * θ) •
          (auslenderTeboulleZ gradF γ θ s₀ (k + 1) -
            auslenderTeboulleZ gradF γ θ s₀ k) := by
  rw [auslenderTeboulleY_def, auslenderTeboulleXHat_succ, auslenderTeboulleY_def]
  simp only [smul_add, smul_sub, smul_smul]
  abel

/-- Parameter constraint verification matching Lan / Bregman AGM to Auslender–Teboulle: for
`θ ≠ 0`, `η = θ / γ`, `τ = (1 - θ) / θ`, and `α = 1 - θ`, we have `τ / (1 + τ) = 1 - θ`,
`(1 + α) / (1 + τ) = θ + θ - θ ^ 2`, `α / (1 + τ) = (1 - θ) * θ`, and `1 / η = γ / θ`. -/
theorem auslenderTeboulle_param_constraints {γ θ η τ α : ℝ} (hθ : θ ≠ 0)
    (hη : η = θ / γ) (hτ : τ = (1 - θ) / θ) (hα : α = 1 - θ) :
    τ / (1 + τ) = 1 - θ ∧
      (1 + α) / (1 + τ) = θ + θ - θ ^ 2 ∧
      α / (1 + τ) = (1 - θ) * θ ∧
      1 / η = γ / θ := by
  subst hη hτ hα
  have h1τ : 1 + (1 - θ) / θ ≠ 0 := by
    have : 1 + (1 - θ) / θ = 1 / θ := by field_simp [hθ]; ring
    rw [this]
    exact one_div_ne_zero hθ
  refine ⟨?_, ?_, ?_, one_div_div θ γ⟩
  · field_simp [hθ, h1τ]; ring
  · field_simp [hθ, h1τ]; ring
  · field_simp [hθ, h1τ]; ring

private lemma auslenderTeboulle_bregmanAGMStep (gradF : E → E) {γ θ η τ α : ℝ}
    (hθ : θ ≠ 0) (hη : η = θ / γ) (hτ : τ = (1 - θ) / θ) (hα : α = 1 - θ)
    (s₀ : E × E) (k : ℕ) :
    bregmanAGMStep gradF η τ α
        (auslenderTeboulleZ gradF γ θ s₀ (k + 1),
          auslenderTeboulleY gradF γ θ s₀ k) =
      (auslenderTeboulleZ gradF γ θ s₀ (k + 2),
        auslenderTeboulleY gradF γ θ s₀ (k + 1)) := by
  rw [bregmanAGMStep_def]
  dsimp only
  have h1τ_inv : 1 / (1 + τ) = θ := by
    rw [hτ]; field_simp [hθ]; ring
  have hc1 : θ * τ = 1 - θ := by
    rw [hτ]; field_simp [hθ]
  have hc2 : θ * (α / η) = (1 - θ) * θ * (γ / θ) := by
    rw [hα, hη]
    calc
      θ * ((1 - θ) / (θ / γ)) = θ * ((1 - θ) * (γ / θ)) := by rw [div_eq_mul_inv, inv_div]
      _ = (1 - θ) * θ * (γ / θ) := by ring
  have hz_diff : -((γ / θ) • gradF (auslenderTeboulleY gradF γ θ s₀ k)) =
      auslenderTeboulleZ gradF γ θ s₀ (k + 1) - auslenderTeboulleZ gradF γ θ s₀ k := by
    rw [auslenderTeboulleZ_succ]
    abel
  have hy_eq : (1 / (1 + τ)) •
      (auslenderTeboulleZ gradF γ θ s₀ (k + 1) -
        (α / η) • gradF (auslenderTeboulleY gradF γ θ s₀ k) +
        τ • auslenderTeboulleY gradF γ θ s₀ k) =
      auslenderTeboulleY gradF γ θ s₀ (k + 1) := by
    rw [auslenderTeboulle_y_eliminated gradF γ θ s₀ k, ← hz_diff]
    simp only [smul_add, smul_sub, smul_smul, smul_neg, h1τ_inv, hc1, hc2]
    abel
  rw [hy_eq]
  refine Prod.ext ?_ rfl
  rw [auslenderTeboulleZ_succ gradF γ θ s₀ (k + 1), hη, one_div_div]

/-- Equivalence of Bregman AGM, Lan's form, and the Auslender–Teboulle form: for `θ ≠ 0`,
`η = θ / γ`, `τ = (1 - θ) / θ`, and `α = 1 - θ`, initializing AT at `(xHat₀, z₀)`,
Bregman AGM at `(z₁, y₀)` (where `z₁ = auslenderTeboulleZ ... 1` and
`y₀ = auslenderTeboulleY ... 0`), and Lan at `(z₀, z₁, y₀)`, we have for all `k : ℕ`:
`bregmanAGMX ... k = lanX ... k = auslenderTeboulleZ ... (k + 1)`,
`lanXPrev ... k = auslenderTeboulleZ ... k`, and
`bregmanAGMY ... k = lanXBar ... k = auslenderTeboulleY ... k`. -/
theorem auslenderTeboulle_eq_bregmanAGM (gradF : E → E) {γ θ η τ α : ℝ}
    (hθ : θ ≠ 0) (hη : η = θ / γ) (hτ : τ = (1 - θ) / θ) (hα : α = 1 - θ)
    (xHat₀ z₀ : E) (k : ℕ) :
    let sAT₀ := (xHat₀, z₀)
    let y₀ := auslenderTeboulleY gradF γ θ sAT₀ 0
    let z₁ := auslenderTeboulleZ gradF γ θ sAT₀ 1
    bregmanAGMX gradF η τ α (z₁, y₀) k = auslenderTeboulleZ gradF γ θ sAT₀ (k + 1) ∧
      bregmanAGMY gradF η τ α (z₁, y₀) k = auslenderTeboulleY gradF γ θ sAT₀ k ∧
      lanX gradF η τ α (z₀, z₁, y₀) k = auslenderTeboulleZ gradF γ θ sAT₀ (k + 1) ∧
      lanXPrev gradF η τ α (z₀, z₁, y₀) k = auslenderTeboulleZ gradF γ θ sAT₀ k ∧
      lanXBar gradF η τ α (z₀, z₁, y₀) k = auslenderTeboulleY gradF γ θ sAT₀ k := by
  intro sAT₀ y₀ z₁
  have hpair : ∀ m : ℕ,
      bregmanAGMIter gradF η τ α (z₁, y₀) m =
        (auslenderTeboulleZ gradF γ θ sAT₀ (m + 1), auslenderTeboulleY gradF γ θ sAT₀ m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [bregmanAGMIter_succ, ih]
      exact auslenderTeboulle_bregmanAGMStep gradF hθ hη hτ hα sAT₀ m
  have hk := hpair k
  have hx_agm : bregmanAGMX gradF η τ α (z₁, y₀) k =
      auslenderTeboulleZ gradF γ θ sAT₀ (k + 1) :=
    congrArg Prod.fst hk
  have hy_agm : bregmanAGMY gradF η τ α (z₁, y₀) k =
      auslenderTeboulleY gradF γ θ sAT₀ k :=
    congrArg Prod.snd hk
  have hinit : z₁ - z₀ = -(1 / η) • gradF y₀ := by
    dsimp only [z₁, y₀, sAT₀]
    rw [auslenderTeboulleZ_succ, auslenderTeboulleZ_zero, hη, one_div_div, neg_smul]
    abel
  have hlan := lan_eq_bregmanAGM gradF η τ α hinit k
  have hxPrev : lanXPrev gradF η τ α (z₀, z₁, y₀) k =
      auslenderTeboulleZ gradF γ θ sAT₀ k := by
    cases k with
    | zero => rfl
    | succ j =>
      rw [lanXPrev_succ]
      have hjx : bregmanAGMX gradF η τ α (z₁, y₀) j =
          auslenderTeboulleZ gradF γ θ sAT₀ (j + 1) :=
        congrArg Prod.fst (hpair j)
      exact (lan_eq_bregmanAGM gradF η τ α hinit j).1.trans hjx
  exact ⟨hx_agm, hy_agm, hlan.1.trans hx_agm, hxPrev, hlan.2.1.trans hy_agm⟩

end PairwiseEquivalences

/-! ### Master Seven-Form Equivalence Summary -/

section MasterEquivalence

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Master algebraic equivalence connecting all seven reformulations of Nesterov's accelerated
gradient method (Nesterov Form I, Nesterov Form II, Sutskever momentum, Modern momentum,
Auslender–Teboulle, Lan, and Bregman AGM) for `0 < μ` and `0 < L` and arbitrary initial
position-momentum pair `(x₀, p₀)`. -/
theorem all_agm_forms_equivalent (gradF : E → E) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (x₀ p₀ : E) (k : ℕ) :
    let α := nesterovAlpha μ L
    let γI := nesterovGamma μ
    let β := nesterovBeta μ L
    let γAT := 1 / L
    let θ := 1 - β
    let ηLan := θ / γAT
    let τLan := (1 - θ) / θ
    let αLan := 1 - θ
    let y₀ := x₀ + β • p₀
    let v₀ := x₀ + ((α + 1) / α) • (β • p₀)
    let z₀ := x₀ + (β / θ) • p₀
    let z₁ := z₀ - (γAT / θ) • gradF y₀
    let sI := (x₀, v₀)
    let sII := (x₀, y₀)
    let sSut := (x₀, p₀)
    let sMod := (y₀, (-L) • p₀)
    let sAT := (x₀, z₀)
    let sAGM := (z₁, y₀)
    let sLan := (z₀, z₁, y₀)
    (nesterovFormIX gradF L μ α γI sI k = nesterovFormIIX gradF L β sII k ∧
      sutskeverX gradF L β sSut k = nesterovFormIIX gradF L β sII k ∧
      auslenderTeboulleXHat gradF γAT θ sAT k = nesterovFormIIX gradF L β sII k) ∧
    (nesterovFormIY gradF L μ α γI sI k = nesterovFormIIY gradF L β sII k ∧
      sutskeverX gradF L β sSut k + β • sutskeverP gradF L β sSut k =
        nesterovFormIIY gradF L β sII k ∧
      modernMomentumX gradF L β sMod k = nesterovFormIIY gradF L β sII k ∧
      auslenderTeboulleY gradF γAT θ sAT k = nesterovFormIIY gradF L β sII k ∧
      bregmanAGMY gradF ηLan τLan αLan sAGM k = nesterovFormIIY gradF L β sII k ∧
      lanXBar gradF ηLan τLan αLan sLan k = nesterovFormIIY gradF L β sII k) ∧
    (bregmanAGMX gradF ηLan τLan αLan sAGM k =
        auslenderTeboulleZ gradF γAT θ sAT (k + 1) ∧
      lanX gradF ηLan τLan αLan sLan k =
        auslenderTeboulleZ gradF γAT θ sAT (k + 1) ∧
      lanXPrev gradF ηLan τLan αLan sLan k =
        auslenderTeboulleZ gradF γAT θ sAT k) ∧
    (nesterovFormIV gradF L μ α γI sI (k + 1) =
        nesterovFormIIX gradF L β sII k +
          (1 / α) •
            (nesterovFormIIX gradF L β sII (k + 1) - nesterovFormIIX gradF L β sII k) ∧
      sutskeverP gradF L β sSut (k + 1) =
        nesterovFormIIX gradF L β sII (k + 1) - nesterovFormIIX gradF L β sII k ∧
      modernMomentumP gradF L β sMod k = (-L) • sutskeverP gradF L β sSut k ∧
      θ • auslenderTeboulleZ gradF γAT θ sAT (k + 1) =
        auslenderTeboulleXHat gradF γAT θ sAT (k + 1) -
          (1 - θ) • auslenderTeboulleXHat gradF γAT θ sAT k) := by
  intro α γI β γAT θ ηLan τLan αLan y₀ v₀ z₀ z₁ sI sII sSut sMod sAT sAGM sLan
  have hα_pos : 0 < α := nesterovAlpha_pos hμ hL
  have hα1 : α + 1 ≠ 0 := by linarith
  have hθ_ne : θ ≠ 0 := one_sub_nesterovBeta_ne_zero hμ hL
  have hy₀_I : (1 / (α + 1)) • (α • v₀ + x₀) = y₀ := by
    dsimp only [v₀, y₀]
    have h1 : 1 / (α + 1) * (α * ((α + 1) / α * β)) = β := by field_simp [hα_pos.ne', hα1]
    have h2 : 1 / (α + 1) * α + 1 / (α + 1) = 1 := by field_simp [hα1]
    simp only [smul_add, smul_smul]
    rw [h1, add_assoc, add_comm (β • p₀), ← add_assoc, ← add_smul, h2, one_smul]
  have hy₀_AT : (1 - θ) • x₀ + θ • z₀ = y₀ := by
    dsimp only [z₀, y₀]
    have h1θ : 1 - θ = β := by simp only [θ]; ring
    have hβθ : β + θ = 1 := by simp only [θ]; ring
    rw [h1θ, smul_add, smul_smul, mul_div_cancel₀ β hθ_ne, ← add_assoc, ← add_smul, hβθ,
      one_smul]
  have hy₀_AT_eq : auslenderTeboulleY gradF γAT θ sAT 0 = y₀ := by
    rw [auslenderTeboulleY_def, auslenderTeboulleXHat_zero, auslenderTeboulleZ_zero]
    exact hy₀_AT
  have hz₁_AT_eq : auslenderTeboulleZ gradF γAT θ sAT 1 = z₁ := by
    rw [auslenderTeboulleZ_succ, auslenderTeboulleZ_zero, hy₀_AT_eq]
  have hI := nesterovFormI_eq_formII gradF hμ hL x₀ v₀ k
  dsimp only at hI
  rw [hy₀_I] at hI
  have hSut := sutskever_eq_nesterovFormII gradF L β x₀ p₀ k
  have hMod := modernMomentum_eq_sutskever gradF hL.ne' β x₀ p₀ k
  have hAT := auslenderTeboulle_eq_nesterovFormII gradF (L := L) (β := β) rfl rfl hθ_ne x₀ z₀ k
  dsimp only at hAT
  rw [hy₀_AT] at hAT
  have hAT_AGM := auslenderTeboulle_eq_bregmanAGM gradF (γ := γAT) hθ_ne rfl rfl rfl x₀ z₀ k
  dsimp only at hAT_AGM
  rw [hy₀_AT_eq, hz₁_AT_eq] at hAT_AGM
  refine ⟨⟨hI.1, hSut.1, hAT.1⟩, ?_, ⟨hAT_AGM.1, hAT_AGM.2.2.1, hAT_AGM.2.2.2.1⟩,
    ⟨hI.2.2, hSut.2.2, hMod.2, hAT.2.2⟩⟩
  refine ⟨hI.2.1, hSut.2.1, ?_, hAT.2.1, hAT_AGM.2.1.trans hAT.2.1,
    hAT_AGM.2.2.2.2.trans hAT.2.1⟩
  exact hMod.1.trans hSut.2.1

/-- Zero-momentum specialization (`v₀ = x₀`, `p₀ = 0`, `z₀ = x₀`, `y₀ = x₀`) of
`all_agm_forms_equivalent`. -/
theorem all_agm_forms_equivalent_zero_momentum (gradF : E → E) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (x₀ : E) (k : ℕ) :
    let α := nesterovAlpha μ L
    let γI := nesterovGamma μ
    let β := nesterovBeta μ L
    let γAT := 1 / L
    let θ := 1 - β
    let ηLan := θ / γAT
    let τLan := (1 - θ) / θ
    let αLan := 1 - θ
    let z₁ := x₀ - (γAT / θ) • gradF x₀
    let sI := (x₀, x₀)
    let sII := (x₀, x₀)
    let sSut := (x₀, (0 : E))
    let sMod := (x₀, (0 : E))
    let sAT := (x₀, x₀)
    let sAGM := (z₁, x₀)
    let sLan := (x₀, z₁, x₀)
    (nesterovFormIX gradF L μ α γI sI k = nesterovFormIIX gradF L β sII k ∧
      sutskeverX gradF L β sSut k = nesterovFormIIX gradF L β sII k ∧
      auslenderTeboulleXHat gradF γAT θ sAT k = nesterovFormIIX gradF L β sII k) ∧
    (nesterovFormIY gradF L μ α γI sI k = nesterovFormIIY gradF L β sII k ∧
      sutskeverX gradF L β sSut k + β • sutskeverP gradF L β sSut k =
        nesterovFormIIY gradF L β sII k ∧
      modernMomentumX gradF L β sMod k = nesterovFormIIY gradF L β sII k ∧
      auslenderTeboulleY gradF γAT θ sAT k = nesterovFormIIY gradF L β sII k ∧
      bregmanAGMY gradF ηLan τLan αLan sAGM k = nesterovFormIIY gradF L β sII k ∧
      lanXBar gradF ηLan τLan αLan sLan k = nesterovFormIIY gradF L β sII k) ∧
    (bregmanAGMX gradF ηLan τLan αLan sAGM k =
        auslenderTeboulleZ gradF γAT θ sAT (k + 1) ∧
      lanX gradF ηLan τLan αLan sLan k =
        auslenderTeboulleZ gradF γAT θ sAT (k + 1) ∧
      lanXPrev gradF ηLan τLan αLan sLan k =
        auslenderTeboulleZ gradF γAT θ sAT k) := by
  have hall := all_agm_forms_equivalent gradF hμ hL x₀ 0 k
  simp only [smul_zero, add_zero] at hall
  exact ⟨hall.1, hall.2.1, hall.2.2.1⟩

end MasterEquivalence

end Papers.arxiv_1812_04634
