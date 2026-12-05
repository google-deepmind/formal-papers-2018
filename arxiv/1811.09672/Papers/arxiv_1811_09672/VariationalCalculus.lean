module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Malzer, Hubert Rams, Markus
   Schöberl, "Energy-Based In-Domain Control of a Piezo-Actuated Euler-Bernoulli Beam",
   arXiv:1811.09672v1, https://arxiv.org/abs/1811.09672, DOI:
   https://doi.org/10.1016/j.ifacol.2019.08.025. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Variational.FourthOrderIBP
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Second-Order Jet Bundles, Variational Calculus, and Space-Time Euler-Lagrange Operators

Formalizes the 1D second- and fourth-order jet bundle coordinates, total spatial derivative,
second-order variational derivative, boundary operators, integral variation formula, and
space-time second-order Euler-Lagrange operators used in Sections 2 and 3 of Malzer, Rams, and
Schöberl (`arXiv:1811.09672v1`).

## Main declarations

- `Papers.arxiv_1811_09672.Jet2Space`, `Papers.arxiv_1811_09672.Jet4Space`,
  `Papers.arxiv_1811_09672.jet2Eval`, `Papers.arxiv_1811_09672.jet4Eval`:
  second- and fourth-order 1D jet coordinates and prolongation evaluation maps.
- `Papers.arxiv_1811_09672.partialSpace`, `Papers.arxiv_1811_09672.partialVal`,
  `Papers.arxiv_1811_09672.partialDeriv1`, `Papers.arxiv_1811_09672.partialDeriv2`,
  `Papers.arxiv_1811_09672.totalDerivJet2`: partial derivatives on `Jet2Space` and line 223.
- `Papers.arxiv_1811_09672.boundaryOp1`, `Papers.arxiv_1811_09672.boundaryOp2`,
  `Papers.arxiv_1811_09672.variationalDeriv2`,
  `Papers.arxiv_1811_09672.hamiltonianFunctional`,
  `Papers.arxiv_1811_09672.hasDerivAt_hamiltonianFunctional`: boundary and variational
  derivatives (Eq. (4) and Section 3, line 283) and exact time-derivative IBP formula.
- `Papers.arxiv_1811_09672.JetST2Space`, `Papers.arxiv_1811_09672.jetST2Eval`,
  `Papers.arxiv_1811_09672.stBoundaryOp1`, `Papers.arxiv_1811_09672.stBoundaryOp2`,
  `Papers.arxiv_1811_09672.eulerLagrange2ST`,
  `Papers.arxiv_1811_09672.eulerLagrange2ST_beamLagrangian`: space-time second-order
  Euler-Lagrange and boundary operators (Eqs. (11)-(12)) and beam-Lagrangian expansion.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_1811_09672

private lemma iteratedDeriv_two_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma contDiffAt_iteratedDeriv2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} {f : ℝ → F} {z : ℝ} (hf : ContDiffAt ℝ (k + 2) f z) :
    ContDiffAt ℝ k (iteratedDeriv 2 f) z := by
  have hk1 : k + 1 + 1 ≤ k + 2 := by rw [add_assoc, one_add_one_eq_two]
  rw [iteratedDeriv_two_eq]
  exact (hf.derivWithin (m := k + 1) hk1).derivWithin (m := k) le_rfl

private lemma eventually_differentiableAt_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (k + 1) f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ ((1 : ℕ) : ℕ∞ω) f x := hf.of_le (le_add_of_nonneg_left bot_le)
  obtain ⟨u, hu, h'u⟩ := h1.contDiffOn (m := 1) le_rfl (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, hv_u, hv_open, hxv⟩
  filter_upwards [hv_open.mem_nhds hxv] with y hy
  exact ((h'u.mono hv_u).contDiffAt (hv_open.mem_nhds hy)).differentiableAt one_ne_zero

/-! ### 1. Second- and fourth-order 1D jet spaces and prolongations -/

/-- Second-order 1D jet coordinates `(z, q, q₁, q₂)` for `Fin n → ℝ`-valued fields. -/
abbrev Jet2Space (n : ℕ) := ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- Fourth-order 1D jet coordinates `(z, q, q₁, q₂, q₃, q₄)` for `Fin n → ℝ`-valued fields. -/
abbrev Jet4Space (n : ℕ) :=
  ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- Second-order jet evaluation `z ↦ (z, q z, q' z, q'' z)`. -/
noncomputable def jet2Eval {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) : Jet2Space n :=
  (z, q z, deriv q z, iteratedDeriv 2 q z)

/-- Definitional expansion of `jet2Eval`. -/
theorem jet2Eval_def {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    jet2Eval q z = (z, q z, deriv q z, iteratedDeriv 2 q z) := by rfl

@[simp] theorem jet2Eval_fst {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet2Eval q z).1 = z := by rfl
@[simp] theorem jet2Eval_snd_fst {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet2Eval q z).2.1 = q z := by rfl
@[simp] theorem jet2Eval_snd_snd_fst {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet2Eval q z).2.2.1 = deriv q z := by rfl
@[simp] theorem jet2Eval_snd_snd_snd {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet2Eval q z).2.2.2 = iteratedDeriv 2 q z := by rfl

/-- Fourth-order jet evaluation `z ↦ (z, q z, q' z, q'' z, q''' z, q'''' z)`. -/
noncomputable def jet4Eval {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) : Jet4Space n :=
  (z, q z, deriv q z, iteratedDeriv 2 q z, iteratedDeriv 3 q z, iteratedDeriv 4 q z)

/-- Definitional expansion of `jet4Eval`. -/
theorem jet4Eval_def {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    jet4Eval q z =
      (z, q z, deriv q z, iteratedDeriv 2 q z, iteratedDeriv 3 q z, iteratedDeriv 4 q z) := by
  rfl

@[simp] theorem jet4Eval_fst {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet4Eval q z).1 = z := by rfl
@[simp] theorem jet4Eval_snd_fst {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet4Eval q z).2.1 = q z := by rfl
@[simp] theorem jet4Eval_snd_snd_fst {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet4Eval q z).2.2.1 = deriv q z := by rfl
@[simp] theorem jet4Eval_snd_snd_snd_fst {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet4Eval q z).2.2.2.1 = iteratedDeriv 2 q z := by rfl
@[simp] theorem jet4Eval_snd_snd_snd_snd_fst {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet4Eval q z).2.2.2.2.1 = iteratedDeriv 3 q z := by rfl
@[simp] theorem jet4Eval_snd_snd_snd_snd_snd {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) :
    (jet4Eval q z).2.2.2.2.2 = iteratedDeriv 4 q z := by rfl

/-- Local equality of fields implies local equality of their second-order jet evaluations. -/
theorem jet2Eval_congr_eventuallyEq {n : ℕ} {q₁ q₂ : ℝ → Fin n → ℝ} {z : ℝ}
    (h : q₁ =ᶠ[𝓝 z] q₂) : jet2Eval q₁ =ᶠ[𝓝 z] jet2Eval q₂ := by
  filter_upwards [h, h.deriv, h.iteratedDeriv 2] with w hw hdw hd2w
  simp only [jet2Eval_def, hw, hdw, hd2w]

/-- Pointwise regularity of `jet2Eval q`. -/
theorem contDiffAt_jet2Eval {n : ℕ} {k : ℕ∞ω} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (hq : ContDiffAt ℝ (k + 2) q z) : ContDiffAt ℝ k (jet2Eval q) z := by
  have hk2 : k ≤ k + 2 := le_add_of_nonneg_right bot_le
  have hk1 : k + 1 + 1 ≤ k + 2 := by rw [add_assoc, one_add_one_eq_two]
  have hq0 : ContDiffAt ℝ k q z := hq.of_le (m := k) hk2
  have hq1 : ContDiffAt ℝ k (deriv q) z := (hq.derivWithin (m := k + 1) hk1).of_le le_self_add
  exact contDiffAt_id.prodMk (hq0.prodMk (hq1.prodMk (contDiffAt_iteratedDeriv2 hq)))

/-- Open-set regularity of `jet2Eval q`. -/
theorem contDiffOn_jet2Eval_of_isOpen {n : ℕ} {k : ℕ∞ω} {q : ℝ → Fin n → ℝ} {I_z : Set ℝ}
    (hI_z : IsOpen I_z) (hq : ContDiffOn ℝ (k + 2) q I_z) :
    ContDiffOn ℝ k (jet2Eval q) I_z := fun _ hz ↦
  (contDiffAt_jet2Eval (hq.contDiffAt (hI_z.mem_nhds hz))).contDiffWithinAt

/-- Global regularity of `jet2Eval q`. -/
theorem contDiff_jet2Eval {n : ℕ} {k : ℕ∞ω} {q : ℝ → Fin n → ℝ} (hq : ContDiff ℝ (k + 2) q) :
    ContDiff ℝ k (jet2Eval q) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_jet2Eval hq.contDiffAt

/-! ### 2. Partial derivatives on `Jet2Space` and total spatial derivative -/

/-- Spatial base partial derivative `∂₁ H` of a second-order density `H : Jet2Space n → ℝ`. -/
noncomputable def partialSpace {n : ℕ} (H : Jet2Space n → ℝ) (p : Jet2Space n) : ℝ :=
  deriv (fun z ↦ H (z, p.2.1, p.2.2.1, p.2.2.2)) p.1

/-- Fiber partial derivative `∂_α H` of a second-order density `H : Jet2Space n → ℝ`. -/
noncomputable def partialVal {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n)
    (p : Jet2Space n) : ℝ :=
  fderiv ℝ (fun v ↦ H (p.1, v, p.2.2.1, p.2.2.2)) p.2.1 (Pi.single α 1)

/-- First-jet partial derivative `∂_α^1 H` of a second-order density `H : Jet2Space n → ℝ`. -/
noncomputable def partialDeriv1 {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n)
    (p : Jet2Space n) : ℝ :=
  fderiv ℝ (fun v ↦ H (p.1, p.2.1, v, p.2.2.2)) p.2.2.1 (Pi.single α 1)

/-- Second-jet partial derivative `∂_α^{11} H` of a second-order density `H : Jet2Space n → ℝ`. -/
noncomputable def partialDeriv2 {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n)
    (p : Jet2Space n) : ℝ :=
  fderiv ℝ (fun v ↦ H (p.1, p.2.1, p.2.2.1, v)) p.2.2.2 (Pi.single α 1)

theorem partialSpace_def {n : ℕ} (H : Jet2Space n → ℝ) (p : Jet2Space n) :
    partialSpace H p = deriv (fun z ↦ H (z, p.2.1, p.2.2.1, p.2.2.2)) p.1 := by rfl

theorem partialVal_def {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n) (p : Jet2Space n) :
    partialVal H α p = fderiv ℝ (fun v ↦ H (p.1, v, p.2.2.1, p.2.2.2)) p.2.1 (Pi.single α 1) := by
  rfl

theorem partialDeriv1_def {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n) (p : Jet2Space n) :
    partialDeriv1 H α p =
      fderiv ℝ (fun v ↦ H (p.1, p.2.1, v, p.2.2.2)) p.2.2.1 (Pi.single α 1) := by rfl

theorem partialDeriv2_def {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n) (p : Jet2Space n) :
    partialDeriv2 H α p =
      fderiv ℝ (fun v ↦ H (p.1, p.2.1, p.2.2.1, v)) p.2.2.2 (Pi.single α 1) := by rfl

private noncomputable def clmVal {n : ℕ} : (Fin n → ℝ) →L[ℝ] Jet2Space n :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ _) 0)

private noncomputable def clmDeriv1 {n : ℕ} : (Fin n → ℝ) →L[ℝ] Jet2Space n :=
  ContinuousLinearMap.prod 0
    (ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ _) 0))

private noncomputable def clmDeriv2 {n : ℕ} : (Fin n → ℝ) →L[ℝ] Jet2Space n :=
  ContinuousLinearMap.prod 0
    (ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ _)))

/-- Express `partialSpace` in terms of `fderiv ℝ H p` when `H` is differentiable at `p`. -/
theorem partialSpace_eq_fderiv {n : ℕ} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : DifferentiableAt ℝ H p) :
    partialSpace H p = fderiv ℝ H p (1, 0, 0, 0) := by
  have hd : HasDerivAt (fun z ↦ ((z, p.2.1, p.2.2.1, p.2.2.2) : Jet2Space n)) (1, 0, 0, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (p.2.1, p.2.2.1, p.2.2.2))
  exact (hH.hasFDerivAt.comp_hasDerivAt p.1 hd).deriv

/-- Express `partialVal` in terms of `fderiv ℝ H p` when `H` is differentiable at `p`. -/
theorem partialVal_eq_fderiv {n : ℕ} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : DifferentiableAt ℝ H p) (α : Fin n) :
    partialVal H α p = fderiv ℝ H p (0, Pi.single α 1, 0, 0) := by
  have hf : HasFDerivAt (fun v ↦ ((p.1, v, p.2.2.1, p.2.2.2) : Jet2Space n)) clmVal p.2.1 :=
    (hasFDerivAt_const p.1 p.2.1).prodMk
      ((hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const (p.2.2.1, p.2.2.2) p.2.1))
  have h := (hH.hasFDerivAt.comp p.2.1 hf).fderiv
  rw [partialVal_def]
  change (fderiv ℝ (H ∘ fun v ↦ (p.1, v, p.2.2.1, p.2.2.2)) p.2.1) (Pi.single α 1) = _
  rw [h]; simp [clmVal]; rfl

/-- Express `partialDeriv1` in terms of `fderiv ℝ H p` when `H` is differentiable at `p`. -/
theorem partialDeriv1_eq_fderiv {n : ℕ} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : DifferentiableAt ℝ H p) (α : Fin n) :
    partialDeriv1 H α p = fderiv ℝ H p (0, 0, Pi.single α 1, 0) := by
  have hf : HasFDerivAt (fun v ↦ ((p.1, p.2.1, v, p.2.2.2) : Jet2Space n)) clmDeriv1 p.2.2.1 :=
    (hasFDerivAt_const p.1 p.2.2.1).prodMk
      ((hasFDerivAt_const p.2.1 p.2.2.1).prodMk
        ((hasFDerivAt_id p.2.2.1).prodMk (hasFDerivAt_const p.2.2.2 p.2.2.1)))
  have h := (hH.hasFDerivAt.comp p.2.2.1 hf).fderiv
  rw [partialDeriv1_def]
  change (fderiv ℝ (H ∘ fun v ↦ (p.1, p.2.1, v, p.2.2.2)) p.2.2.1) (Pi.single α 1) = _
  rw [h]; simp [clmDeriv1]

/-- Express `partialDeriv2` in terms of `fderiv ℝ H p` when `H` is differentiable at `p`. -/
theorem partialDeriv2_eq_fderiv {n : ℕ} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : DifferentiableAt ℝ H p) (α : Fin n) :
    partialDeriv2 H α p = fderiv ℝ H p (0, 0, 0, Pi.single α 1) := by
  have hf : HasFDerivAt (fun v ↦ ((p.1, p.2.1, p.2.2.1, v) : Jet2Space n)) clmDeriv2 p.2.2.2 :=
    (hasFDerivAt_const p.1 p.2.2.2).prodMk
      ((hasFDerivAt_const p.2.1 p.2.2.2).prodMk
        ((hasFDerivAt_const p.2.2.1 p.2.2.2).prodMk (hasFDerivAt_id p.2.2.2)))
  have h := (hH.hasFDerivAt.comp p.2.2.2 hf).fderiv
  rw [partialDeriv2_def]
  change (fderiv ℝ (H ∘ fun v ↦ (p.1, p.2.1, p.2.2.1, v)) p.2.2.2) (Pi.single α 1) = _
  rw [h]; simp [clmDeriv2]

private lemma finVec_eq_sum_single {n : ℕ} (u : Fin n → ℝ) :
    u = ∑ α : Fin n, u α • Pi.single α (1 : ℝ) := by
  ext β; simp [Finset.sum_apply, Pi.single_apply]

private lemma jet2Space_decomp {n : ℕ} (v : Jet2Space n) :
    v = v.1 • ((1 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)) +
      (∑ α : Fin n, v.2.1 α • ((0 : ℝ), Pi.single α (1 : ℝ), 0, 0)) +
      (∑ α : Fin n, v.2.2.1 α • ((0 : ℝ), 0, Pi.single α (1 : ℝ), 0)) +
      (∑ α : Fin n, v.2.2.2 α • ((0 : ℝ), 0, 0, Pi.single α (1 : ℝ))) := by
  have h1 := finVec_eq_sum_single v.2.1
  have h2 := finVec_eq_sum_single v.2.2.1
  have h3 := finVec_eq_sum_single v.2.2.2
  refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Prod.fst_add, Prod.fst_sum] using h1
  · simpa [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Prod.fst_add, Prod.fst_sum] using h2
  · simpa [Prod.snd_add, Prod.smul_snd, Prod.snd_sum] using h3

/-- Expansion of `fderiv ℝ H p v` into jet partial derivatives. -/
theorem fderiv_jet2Space_apply {n : ℕ} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : DifferentiableAt ℝ H p) (v : Jet2Space n) :
    fderiv ℝ H p v =
      v.1 * partialSpace H p +
        ∑ α : Fin n, (v.2.1 α * partialVal H α p +
          v.2.2.1 α * partialDeriv1 H α p +
          v.2.2.2 α * partialDeriv2 H α p) := by
  conv_lhs => rw [jet2Space_decomp v]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, ← partialSpace_eq_fderiv hH,
    ← partialVal_eq_fderiv hH, ← partialDeriv1_eq_fderiv hH, ← partialDeriv2_eq_fderiv hH,
    Finset.sum_add_distrib, add_assoc]

/-! #### Linearity and regularity of `Jet2Space` partial derivatives -/

@[simp] theorem partialSpace_zero {n : ℕ} (p : Jet2Space n) :
    partialSpace (0 : Jet2Space n → ℝ) p = 0 := by simp [partialSpace_def]
@[simp] theorem partialVal_zero {n : ℕ} (α : Fin n) (p : Jet2Space n) :
    partialVal (0 : Jet2Space n → ℝ) α p = 0 := by simp [partialVal_def]
@[simp] theorem partialDeriv1_zero {n : ℕ} (α : Fin n) (p : Jet2Space n) :
    partialDeriv1 (0 : Jet2Space n → ℝ) α p = 0 := by simp [partialDeriv1_def]
@[simp] theorem partialDeriv2_zero {n : ℕ} (α : Fin n) (p : Jet2Space n) :
    partialDeriv2 (0 : Jet2Space n → ℝ) α p = 0 := by simp [partialDeriv2_def]

@[simp] theorem partialSpace_neg {n : ℕ} (H : Jet2Space n → ℝ) (p : Jet2Space n) :
    partialSpace (-H) p = -partialSpace H p := by simp [partialSpace_def]

@[simp] theorem partialVal_neg {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n) (p : Jet2Space n) :
    partialVal (-H) α p = -partialVal H α p := by
  rw [partialVal_def, partialVal_def]
  change fderiv ℝ (-(fun v ↦ H (p.1, v, p.2.2.1, p.2.2.2))) p.2.1 (Pi.single α 1) = _
  rw [fderiv_neg]; rfl

@[simp] theorem partialDeriv1_neg {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n) (p : Jet2Space n) :
    partialDeriv1 (-H) α p = -partialDeriv1 H α p := by
  rw [partialDeriv1_def, partialDeriv1_def]
  change fderiv ℝ (-(fun v ↦ H (p.1, p.2.1, v, p.2.2.2))) p.2.2.1 (Pi.single α 1) = _
  rw [fderiv_neg]; rfl

@[simp] theorem partialDeriv2_neg {n : ℕ} (H : Jet2Space n → ℝ) (α : Fin n) (p : Jet2Space n) :
    partialDeriv2 (-H) α p = -partialDeriv2 H α p := by
  rw [partialDeriv2_def, partialDeriv2_def]
  change fderiv ℝ (-(fun v ↦ H (p.1, p.2.1, p.2.2.1, v))) p.2.2.2 (Pi.single α 1) = _
  rw [fderiv_neg]; rfl

@[simp] theorem partialSpace_smul {n : ℕ} (c : ℝ) (H : Jet2Space n → ℝ) (p : Jet2Space n) :
    partialSpace (c • H) p = c * partialSpace H p := by
  simp [partialSpace_def, deriv_const_mul_field]

@[simp] theorem partialVal_smul {n : ℕ} (c : ℝ) (H : Jet2Space n → ℝ) (α : Fin n)
    (p : Jet2Space n) : partialVal (c • H) α p = c * partialVal H α p := by
  rw [partialVal_def, partialVal_def]
  change fderiv ℝ (c • fun v ↦ H (p.1, v, p.2.2.1, p.2.2.2)) p.2.1 (Pi.single α 1) = _
  rw [fderiv_const_smul_field]; rfl

@[simp] theorem partialDeriv1_smul {n : ℕ} (c : ℝ) (H : Jet2Space n → ℝ) (α : Fin n)
    (p : Jet2Space n) : partialDeriv1 (c • H) α p = c * partialDeriv1 H α p := by
  rw [partialDeriv1_def, partialDeriv1_def]
  change fderiv ℝ (c • fun v ↦ H (p.1, p.2.1, v, p.2.2.2)) p.2.2.1 (Pi.single α 1) = _
  rw [fderiv_const_smul_field]; rfl

@[simp] theorem partialDeriv2_smul {n : ℕ} (c : ℝ) (H : Jet2Space n → ℝ) (α : Fin n)
    (p : Jet2Space n) : partialDeriv2 (c • H) α p = c * partialDeriv2 H α p := by
  rw [partialDeriv2_def, partialDeriv2_def]
  change fderiv ℝ (c • fun v ↦ H (p.1, p.2.1, p.2.2.1, v)) p.2.2.2 (Pi.single α 1) = _
  rw [fderiv_const_smul_field]; rfl

theorem partialSpace_add {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {p : Jet2Space n}
    (h₁ : DifferentiableAt ℝ H₁ p) (h₂ : DifferentiableAt ℝ H₂ p) :
    partialSpace (H₁ + H₂) p = partialSpace H₁ p + partialSpace H₂ p := by
  rw [partialSpace_eq_fderiv (h₁.add h₂), fderiv_add h₁ h₂, add_apply,
    partialSpace_eq_fderiv h₁, partialSpace_eq_fderiv h₂]

theorem partialVal_add {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {p : Jet2Space n}
    (h₁ : DifferentiableAt ℝ H₁ p) (h₂ : DifferentiableAt ℝ H₂ p) (α : Fin n) :
    partialVal (H₁ + H₂) α p = partialVal H₁ α p + partialVal H₂ α p := by
  rw [partialVal_eq_fderiv (h₁.add h₂), fderiv_add h₁ h₂, add_apply,
    partialVal_eq_fderiv h₁, partialVal_eq_fderiv h₂]

theorem partialDeriv1_add {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {p : Jet2Space n}
    (h₁ : DifferentiableAt ℝ H₁ p) (h₂ : DifferentiableAt ℝ H₂ p) (α : Fin n) :
    partialDeriv1 (H₁ + H₂) α p = partialDeriv1 H₁ α p + partialDeriv1 H₂ α p := by
  rw [partialDeriv1_eq_fderiv (h₁.add h₂), fderiv_add h₁ h₂, add_apply,
    partialDeriv1_eq_fderiv h₁, partialDeriv1_eq_fderiv h₂]

theorem partialDeriv2_add {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {p : Jet2Space n}
    (h₁ : DifferentiableAt ℝ H₁ p) (h₂ : DifferentiableAt ℝ H₂ p) (α : Fin n) :
    partialDeriv2 (H₁ + H₂) α p = partialDeriv2 H₁ α p + partialDeriv2 H₂ α p := by
  rw [partialDeriv2_eq_fderiv (h₁.add h₂), fderiv_add h₁ h₂, add_apply,
    partialDeriv2_eq_fderiv h₁, partialDeriv2_eq_fderiv h₂]

theorem partialSpace_sub {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {p : Jet2Space n}
    (h₁ : DifferentiableAt ℝ H₁ p) (h₂ : DifferentiableAt ℝ H₂ p) :
    partialSpace (H₁ - H₂) p = partialSpace H₁ p - partialSpace H₂ p := by
  rw [sub_eq_add_neg, partialSpace_add h₁ h₂.neg, partialSpace_neg, sub_eq_add_neg]

theorem partialVal_sub {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {p : Jet2Space n}
    (h₁ : DifferentiableAt ℝ H₁ p) (h₂ : DifferentiableAt ℝ H₂ p) (α : Fin n) :
    partialVal (H₁ - H₂) α p = partialVal H₁ α p - partialVal H₂ α p := by
  rw [sub_eq_add_neg, partialVal_add h₁ h₂.neg, partialVal_neg, sub_eq_add_neg]

theorem partialDeriv1_sub {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {p : Jet2Space n}
    (h₁ : DifferentiableAt ℝ H₁ p) (h₂ : DifferentiableAt ℝ H₂ p) (α : Fin n) :
    partialDeriv1 (H₁ - H₂) α p = partialDeriv1 H₁ α p - partialDeriv1 H₂ α p := by
  rw [sub_eq_add_neg, partialDeriv1_add h₁ h₂.neg, partialDeriv1_neg, sub_eq_add_neg]

theorem partialDeriv2_sub {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {p : Jet2Space n}
    (h₁ : DifferentiableAt ℝ H₁ p) (h₂ : DifferentiableAt ℝ H₂ p) (α : Fin n) :
    partialDeriv2 (H₁ - H₂) α p = partialDeriv2 H₁ α p - partialDeriv2 H₂ α p := by
  rw [sub_eq_add_neg, partialDeriv2_add h₁ h₂.neg, partialDeriv2_neg, sub_eq_add_neg]

theorem contDiffAt_partialSpace {n : ℕ} {k : ℕ∞ω} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : ContDiffAt ℝ (k + 1) H p) : ContDiffAt ℝ k (partialSpace H) p := by
  have hc : ContDiffAt ℝ k (fun _ : Jet2Space n ↦ ((1, 0, 0, 0) : Jet2Space n)) p :=
    contDiffAt_const
  refine ((hH.fderiv_right le_rfl).clm_apply hc).congr_of_eventuallyEq ?_
  filter_upwards [eventually_differentiableAt_of_contDiffAt hH] with y hy
  exact partialSpace_eq_fderiv hy

theorem contDiffAt_partialVal {n : ℕ} {k : ℕ∞ω} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : ContDiffAt ℝ (k + 1) H p) (α : Fin n) : ContDiffAt ℝ k (partialVal H α) p := by
  have hc : ContDiffAt ℝ k (fun _ : Jet2Space n ↦ ((0, Pi.single α 1, 0, 0) : Jet2Space n)) p :=
    contDiffAt_const
  refine ((hH.fderiv_right le_rfl).clm_apply hc).congr_of_eventuallyEq ?_
  filter_upwards [eventually_differentiableAt_of_contDiffAt hH] with y hy
  exact partialVal_eq_fderiv hy α

theorem contDiffAt_partialDeriv1 {n : ℕ} {k : ℕ∞ω} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : ContDiffAt ℝ (k + 1) H p) (α : Fin n) : ContDiffAt ℝ k (partialDeriv1 H α) p := by
  have hc : ContDiffAt ℝ k (fun _ : Jet2Space n ↦ ((0, 0, Pi.single α 1, 0) : Jet2Space n)) p :=
    contDiffAt_const
  refine ((hH.fderiv_right le_rfl).clm_apply hc).congr_of_eventuallyEq ?_
  filter_upwards [eventually_differentiableAt_of_contDiffAt hH] with y hy
  exact partialDeriv1_eq_fderiv hy α

theorem contDiffAt_partialDeriv2 {n : ℕ} {k : ℕ∞ω} {H : Jet2Space n → ℝ} {p : Jet2Space n}
    (hH : ContDiffAt ℝ (k + 1) H p) (α : Fin n) : ContDiffAt ℝ k (partialDeriv2 H α) p := by
  have hc : ContDiffAt ℝ k (fun _ : Jet2Space n ↦ ((0, 0, 0, Pi.single α 1) : Jet2Space n)) p :=
    contDiffAt_const
  refine ((hH.fderiv_right le_rfl).clm_apply hc).congr_of_eventuallyEq ?_
  filter_upwards [eventually_differentiableAt_of_contDiffAt hH] with y hy
  exact partialDeriv2_eq_fderiv hy α

theorem contDiff_partialSpace {n : ℕ} {k : ℕ∞ω} {H : Jet2Space n → ℝ}
    (hH : ContDiff ℝ (k + 1) H) : ContDiff ℝ k (partialSpace H) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialSpace hH.contDiffAt

theorem contDiff_partialVal {n : ℕ} {k : ℕ∞ω} {H : Jet2Space n → ℝ}
    (hH : ContDiff ℝ (k + 1) H) (α : Fin n) : ContDiff ℝ k (partialVal H α) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialVal hH.contDiffAt α

theorem contDiff_partialDeriv1 {n : ℕ} {k : ℕ∞ω} {H : Jet2Space n → ℝ}
    (hH : ContDiff ℝ (k + 1) H) (α : Fin n) : ContDiff ℝ k (partialDeriv1 H α) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialDeriv1 hH.contDiffAt α

theorem contDiff_partialDeriv2 {n : ℕ} {k : ℕ∞ω} {H : Jet2Space n → ℝ}
    (hH : ContDiff ℝ (k + 1) H) (α : Fin n) : ContDiff ℝ k (partialDeriv2 H α) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialDeriv2 hH.contDiffAt α

/-! #### Simplifications for zero-order and pure second-order densities -/

theorem partialVal_of_indep {n : ℕ} {H : Jet2Space n → ℝ}
    (h : ∀ z q v w, H (z, q, v, w) = H (z, 0, v, w)) (α : Fin n) (p : Jet2Space n) :
    partialVal H α p = 0 := by
  have hc : (fun v ↦ H (p.1, v, p.2.2.1, p.2.2.2)) = fun _ ↦ H (p.1, 0, p.2.2.1, p.2.2.2) :=
    funext fun v ↦ h p.1 v p.2.2.1 p.2.2.2
  rw [partialVal_def, hc]; simp

theorem partialDeriv1_of_indep {n : ℕ} {H : Jet2Space n → ℝ}
    (h : ∀ z q v w, H (z, q, v, w) = H (z, q, 0, w)) (α : Fin n) (p : Jet2Space n) :
    partialDeriv1 H α p = 0 := by
  have hc : (fun v ↦ H (p.1, p.2.1, v, p.2.2.2)) = fun _ ↦ H (p.1, p.2.1, 0, p.2.2.2) :=
    funext fun v ↦ h p.1 p.2.1 v p.2.2.2
  rw [partialDeriv1_def, hc]; simp

theorem partialDeriv2_of_indep {n : ℕ} {H : Jet2Space n → ℝ}
    (h : ∀ z q v w, H (z, q, v, w) = H (z, q, v, 0)) (α : Fin n) (p : Jet2Space n) :
    partialDeriv2 H α p = 0 := by
  have hc : (fun v ↦ H (p.1, p.2.1, p.2.2.1, v)) = fun _ ↦ H (p.1, p.2.1, p.2.2.1, 0) :=
    funext fun v ↦ h p.1 p.2.1 p.2.2.1 v
  rw [partialDeriv2_def, hc]; simp

theorem partialVal_zeroOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ) (α : Fin n) (p : Jet2Space n) :
    partialVal (fun x ↦ G x.1 x.2.1) α p = fderiv ℝ (G p.1) p.2.1 (Pi.single α 1) := by rfl

@[simp] theorem partialDeriv1_zeroOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ) (α : Fin n)
    (p : Jet2Space n) : partialDeriv1 (fun x ↦ G x.1 x.2.1) α p = 0 :=
  partialDeriv1_of_indep (fun _ _ _ _ ↦ rfl) α p

@[simp] theorem partialDeriv2_zeroOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ) (α : Fin n)
    (p : Jet2Space n) : partialDeriv2 (fun x ↦ G x.1 x.2.1) α p = 0 :=
  partialDeriv2_of_indep (fun _ _ _ _ ↦ rfl) α p

@[simp] theorem partialVal_secondOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ) (α : Fin n)
    (p : Jet2Space n) : partialVal (fun x ↦ G x.1 x.2.2.2) α p = 0 :=
  partialVal_of_indep (fun _ _ _ _ ↦ rfl) α p

@[simp] theorem partialDeriv1_secondOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ) (α : Fin n)
    (p : Jet2Space n) : partialDeriv1 (fun x ↦ G x.1 x.2.2.2) α p = 0 :=
  partialDeriv1_of_indep (fun _ _ _ _ ↦ rfl) α p

theorem partialDeriv2_secondOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ) (α : Fin n)
    (p : Jet2Space n) :
    partialDeriv2 (fun x ↦ G x.1 x.2.2.2) α p = fderiv ℝ (G p.1) p.2.2.2 (Pi.single α 1) := by
  rfl

/-! #### Total spatial derivative `d₁` on `Jet2Space` (Section 2, line 223) -/

/-- Total spatial derivative `d₁ f = ∂₁ f + ∑ α, (q₁ α ∂_α f + q₂ α ∂_α^1 f + q₃ α ∂_α^{11} f)`
for `f : Jet2Space n → ℝ` evaluated at `p : Jet4Space n` (Section 2, line 223). -/
noncomputable def totalDerivJet2 {n : ℕ} (f : Jet2Space n → ℝ) (p : Jet4Space n) : ℝ :=
  let p2 : Jet2Space n := (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
  partialSpace f p2 +
    ∑ α : Fin n, (p.2.2.1 α * partialVal f α p2 +
      p.2.2.2.1 α * partialDeriv1 f α p2 +
      p.2.2.2.2.1 α * partialDeriv2 f α p2)

theorem totalDerivJet2_def {n : ℕ} (f : Jet2Space n → ℝ) (p : Jet4Space n) :
    totalDerivJet2 f p =
      partialSpace f (p.1, p.2.1, p.2.2.1, p.2.2.2.1) +
        ∑ α : Fin n, (p.2.2.1 α * partialVal f α (p.1, p.2.1, p.2.2.1, p.2.2.2.1) +
          p.2.2.2.1 α * partialDeriv1 f α (p.1, p.2.1, p.2.2.1, p.2.2.2.1) +
          p.2.2.2.2.1 α * partialDeriv2 f α (p.1, p.2.1, p.2.2.1, p.2.2.2.1)) := by rfl

/-- Total spatial derivative chain rule along `z ↦ f (jet2Eval q z)` (Section 2, line 223). -/
theorem hasDerivAt_comp_jet2Eval {n : ℕ} {f : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (hf : DifferentiableAt ℝ f (jet2Eval q z)) (hq : ContDiffAt ℝ 3 q z) :
    HasDerivAt (fun w ↦ f (jet2Eval q w)) (totalDerivJet2 f (jet4Eval q z)) z := by
  have h1 : ContDiffAt ℝ (1 + 2 : ℕ∞ω) q z := by
    simpa only [show (1 + 2 : ℕ∞ω) = 3 by norm_num] using hq
  have hd0 : HasDerivAt q (deriv q z) z := (hq.differentiableAt (by norm_num)).hasDerivAt
  have hd1 : HasDerivAt (deriv q) (iteratedDeriv 2 q z) z := by
    rw [iteratedDeriv_two_eq]
    exact ((hq.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (iteratedDeriv 2 q) (iteratedDeriv 3 q z) z :=
    (((contDiffAt_iteratedDeriv2 (k := 1) h1).differentiableAt one_ne_zero).hasDerivAt
      ).congr_deriv (congrFun (iteratedDeriv_succ (n := 2) (f := q)).symm z)
  have hj : HasDerivAt (jet2Eval q)
      (1, deriv q z, iteratedDeriv 2 q z, iteratedDeriv 3 q z) z :=
    (hasDerivAt_id z).prodMk (hd0.prodMk (hd1.prodMk hd2))
  refine (hf.hasFDerivAt.comp_hasDerivAt z hj).congr_deriv ?_
  rw [fderiv_jet2Space_apply hf]
  simp [totalDerivJet2_def, jet2Eval_def, jet4Eval_def]

theorem deriv_comp_jet2Eval {n : ℕ} {f : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (hf : DifferentiableAt ℝ f (jet2Eval q z)) (hq : ContDiffAt ℝ 3 q z) :
    deriv (fun w ↦ f (jet2Eval q w)) z = totalDerivJet2 f (jet4Eval q z) :=
  (hasDerivAt_comp_jet2Eval hf hq).deriv

/-! ### 3. Variational derivative, boundary operators, and integral variation -/

/-- First second-order boundary operator `δ_α^{∂,1} H = ∂_α^1 H - d₁(∂_α^{11} H)` (Eq. (4)). -/
noncomputable def boundaryOp1 {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) : ℝ :=
  partialDeriv1 H α (jet2Eval q z) - deriv (fun w ↦ partialDeriv2 H α (jet2Eval q w)) z

/-- Second second-order boundary operator `δ_α^{∂,2} H = ∂_α^{11} H` (Eq. (4)). -/
noncomputable def boundaryOp2 {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) : ℝ :=
  partialDeriv2 H α (jet2Eval q z)

/-- Second-order variational derivative
`δ_α H = ∂_α H - d₁(∂_α^1 H) + d₁₁(∂_α^{11} H)` (Section 3, line 283). -/
noncomputable def variationalDeriv2 {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) : ℝ :=
  partialVal H α (jet2Eval q z) -
    deriv (fun w ↦ partialDeriv1 H α (jet2Eval q w)) z +
    iteratedDeriv 2 (fun w ↦ partialDeriv2 H α (jet2Eval q w)) z

theorem boundaryOp1_def {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) :
    boundaryOp1 H q z α =
      partialDeriv1 H α (jet2Eval q z) -
        deriv (fun w ↦ partialDeriv2 H α (jet2Eval q w)) z := by rfl

theorem boundaryOp2_def {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) :
    boundaryOp2 H q z α = partialDeriv2 H α (jet2Eval q z) := by rfl

theorem variationalDeriv2_def {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) :
    variationalDeriv2 H q z α =
      partialVal H α (jet2Eval q z) -
        deriv (fun w ↦ partialDeriv1 H α (jet2Eval q w)) z +
        iteratedDeriv 2 (fun w ↦ partialDeriv2 H α (jet2Eval q w)) z := by rfl

theorem boundaryOp1_congr_eventuallyEq {n : ℕ} (H : Jet2Space n → ℝ)
    {q₁ q₂ : ℝ → Fin n → ℝ} {z : ℝ} (h : q₁ =ᶠ[𝓝 z] q₂) (α : Fin n) :
    boundaryOp1 H q₁ z α = boundaryOp1 H q₂ z α := by
  have hj := jet2Eval_congr_eventuallyEq h
  have h2 : (fun w ↦ partialDeriv2 H α (jet2Eval q₁ w)) =ᶠ[𝓝 z]
      fun w ↦ partialDeriv2 H α (jet2Eval q₂ w) := hj.fun_comp (partialDeriv2 H α)
  rw [boundaryOp1_def, boundaryOp1_def, hj.eq_of_nhds, h2.deriv_eq]

theorem boundaryOp2_congr_eventuallyEq {n : ℕ} (H : Jet2Space n → ℝ)
    {q₁ q₂ : ℝ → Fin n → ℝ} {z : ℝ} (h : q₁ =ᶠ[𝓝 z] q₂) (α : Fin n) :
    boundaryOp2 H q₁ z α = boundaryOp2 H q₂ z α := by
  rw [boundaryOp2_def, boundaryOp2_def, (jet2Eval_congr_eventuallyEq h).eq_of_nhds]

theorem variationalDeriv2_congr_eventuallyEq {n : ℕ} (H : Jet2Space n → ℝ)
    {q₁ q₂ : ℝ → Fin n → ℝ} {z : ℝ} (h : q₁ =ᶠ[𝓝 z] q₂) (α : Fin n) :
    variationalDeriv2 H q₁ z α = variationalDeriv2 H q₂ z α := by
  have hj := jet2Eval_congr_eventuallyEq h
  have h1 : (fun w ↦ partialDeriv1 H α (jet2Eval q₁ w)) =ᶠ[𝓝 z]
      fun w ↦ partialDeriv1 H α (jet2Eval q₂ w) := hj.fun_comp (partialDeriv1 H α)
  have h2 : (fun w ↦ partialDeriv2 H α (jet2Eval q₁ w)) =ᶠ[𝓝 z]
      fun w ↦ partialDeriv2 H α (jet2Eval q₂ w) := hj.fun_comp (partialDeriv2 H α)
  rw [variationalDeriv2_def, variationalDeriv2_def, hj.eq_of_nhds, h1.deriv_eq,
    h2.iteratedDeriv_eq 2]

@[simp] theorem boundaryOp1_zero {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    boundaryOp1 (0 : Jet2Space n → ℝ) q z α = 0 := by simp [boundaryOp1_def]
@[simp] theorem boundaryOp2_zero {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    boundaryOp2 (0 : Jet2Space n → ℝ) q z α = 0 := by simp [boundaryOp2_def]
@[simp] theorem variationalDeriv2_zero {n : ℕ} (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    variationalDeriv2 (0 : Jet2Space n → ℝ) q z α = 0 := by simp [variationalDeriv2_def]

@[simp] theorem boundaryOp1_neg {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) : boundaryOp1 (-H) q z α = -boundaryOp1 H q z α := by
  simp only [boundaryOp1_def, partialDeriv1_neg, partialDeriv2_neg]; rw [deriv.fun_neg]; ring
@[simp] theorem boundaryOp2_neg {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) : boundaryOp2 (-H) q z α = -boundaryOp2 H q z α := by
  simp [boundaryOp2_def]
@[simp] theorem variationalDeriv2_neg {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) : variationalDeriv2 (-H) q z α = -variationalDeriv2 H q z α := by
  simp only [variationalDeriv2_def, partialVal_neg, partialDeriv1_neg, partialDeriv2_neg]
  rw [deriv.fun_neg, iteratedDeriv_fun_neg]; ring

@[simp] theorem boundaryOp1_smul {n : ℕ} (c : ℝ) (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) : boundaryOp1 (c • H) q z α = c * boundaryOp1 H q z α := by
  simp only [boundaryOp1_def, partialDeriv1_smul, partialDeriv2_smul]
  rw [deriv_const_mul_field]; ring
@[simp] theorem boundaryOp2_smul {n : ℕ} (c : ℝ) (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (z : ℝ) (α : Fin n) : boundaryOp2 (c • H) q z α = c * boundaryOp2 H q z α := by
  simp [boundaryOp2_def]
@[simp] theorem variationalDeriv2_smul {n : ℕ} (c : ℝ) (H : Jet2Space n → ℝ)
    (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    variationalDeriv2 (c • H) q z α = c * variationalDeriv2 H q z α := by
  simp only [variationalDeriv2_def, partialVal_smul, partialDeriv1_smul, partialDeriv2_smul]
  rw [deriv_const_mul_field, iteratedDeriv_const_mul_field]; ring

theorem boundaryOp2_add {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (h₁ : DifferentiableAt ℝ H₁ (jet2Eval q z)) (h₂ : DifferentiableAt ℝ H₂ (jet2Eval q z))
    (α : Fin n) :
    boundaryOp2 (H₁ + H₂) q z α = boundaryOp2 H₁ q z α + boundaryOp2 H₂ q z α := by
  simp only [boundaryOp2_def, partialDeriv2_add h₁ h₂]

theorem boundaryOp2_sub {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (h₁ : DifferentiableAt ℝ H₁ (jet2Eval q z)) (h₂ : DifferentiableAt ℝ H₂ (jet2Eval q z))
    (α : Fin n) :
    boundaryOp2 (H₁ - H₂) q z α = boundaryOp2 H₁ q z α - boundaryOp2 H₂ q z α := by
  simp only [boundaryOp2_def, partialDeriv2_sub h₁ h₂]

theorem boundaryOp1_add {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (h₁ : ContDiffAt ℝ 2 H₁ (jet2Eval q z)) (h₂ : ContDiffAt ℝ 2 H₂ (jet2Eval q z))
    (hq : ContDiffAt ℝ 3 q z) (α : Fin n) :
    boundaryOp1 (H₁ + H₂) q z α = boundaryOp1 H₁ q z α + boundaryOp1 H₂ q z α := by
  have hj1 : ContDiffAt ℝ 1 (jet2Eval q) z := contDiffAt_jet2Eval (k := 1) hq
  have hd1 : DifferentiableAt ℝ (fun w ↦ partialDeriv2 H₁ α (jet2Eval q w)) z :=
    ((contDiffAt_partialDeriv2 (k := 1) h₁ α).comp z hj1).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (fun w ↦ partialDeriv2 H₂ α (jet2Eval q w)) z :=
    ((contDiffAt_partialDeriv2 (k := 1) h₂ α).comp z hj1).differentiableAt one_ne_zero
  have hev : (fun w ↦ partialDeriv2 (H₁ + H₂) α (jet2Eval q w)) =ᶠ[𝓝 z]
      fun w ↦ partialDeriv2 H₁ α (jet2Eval q w) + partialDeriv2 H₂ α (jet2Eval q w) := by
    filter_upwards [hj1.continuousAt
      ((eventually_differentiableAt_of_contDiffAt (k := 1) h₁).and
        (eventually_differentiableAt_of_contDiffAt (k := 1) h₂))] with w ⟨hw1, hw2⟩
    exact partialDeriv2_add hw1 hw2 α
  rw [boundaryOp1_def, boundaryOp1_def, boundaryOp1_def,
    partialDeriv1_add (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num)),
    hev.deriv_eq, deriv_fun_add hd1 hd2]
  ring

theorem boundaryOp1_sub {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (h₁ : ContDiffAt ℝ 2 H₁ (jet2Eval q z)) (h₂ : ContDiffAt ℝ 2 H₂ (jet2Eval q z))
    (hq : ContDiffAt ℝ 3 q z) (α : Fin n) :
    boundaryOp1 (H₁ - H₂) q z α = boundaryOp1 H₁ q z α - boundaryOp1 H₂ q z α := by
  have h2n : ContDiffAt ℝ 2 (-H₂) (jet2Eval q z) := h₂.neg
  rw [sub_eq_add_neg, boundaryOp1_add h₁ h2n hq, boundaryOp1_neg, sub_eq_add_neg]

theorem variationalDeriv2_add {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (h₁ : ContDiffAt ℝ 3 H₁ (jet2Eval q z)) (h₂ : ContDiffAt ℝ 3 H₂ (jet2Eval q z))
    (hq : ContDiffAt ℝ 4 q z) (α : Fin n) :
    variationalDeriv2 (H₁ + H₂) q z α =
      variationalDeriv2 H₁ q z α + variationalDeriv2 H₂ q z α := by
  have hj2 : ContDiffAt ℝ 2 (jet2Eval q) z := contDiffAt_jet2Eval (k := 2) hq
  have hc1_1 : ContDiffAt ℝ 2 (fun w ↦ partialDeriv1 H₁ α (jet2Eval q w)) z :=
    (contDiffAt_partialDeriv1 (k := 2) h₁ α).comp z hj2
  have hc1_2 : ContDiffAt ℝ 2 (fun w ↦ partialDeriv1 H₂ α (jet2Eval q w)) z :=
    (contDiffAt_partialDeriv1 (k := 2) h₂ α).comp z hj2
  have hc2_1 : ContDiffAt ℝ 2 (fun w ↦ partialDeriv2 H₁ α (jet2Eval q w)) z :=
    (contDiffAt_partialDeriv2 (k := 2) h₁ α).comp z hj2
  have hc2_2 : ContDiffAt ℝ 2 (fun w ↦ partialDeriv2 H₂ α (jet2Eval q w)) z :=
    (contDiffAt_partialDeriv2 (k := 2) h₂ α).comp z hj2
  have hdiff : ∀ᶠ y in 𝓝 (jet2Eval q z), DifferentiableAt ℝ H₁ y ∧ DifferentiableAt ℝ H₂ y :=
    (eventually_differentiableAt_of_contDiffAt (k := 2) h₁).and
      (eventually_differentiableAt_of_contDiffAt (k := 2) h₂)
  have hev1 : (fun w ↦ partialDeriv1 (H₁ + H₂) α (jet2Eval q w)) =ᶠ[𝓝 z]
      fun w ↦ partialDeriv1 H₁ α (jet2Eval q w) + partialDeriv1 H₂ α (jet2Eval q w) := by
    filter_upwards [hj2.continuousAt hdiff] with w ⟨hw1, hw2⟩
    exact partialDeriv1_add hw1 hw2 α
  have hev2 : (fun w ↦ partialDeriv2 (H₁ + H₂) α (jet2Eval q w)) =ᶠ[𝓝 z]
      fun w ↦ partialDeriv2 H₁ α (jet2Eval q w) + partialDeriv2 H₂ α (jet2Eval q w) := by
    filter_upwards [hj2.continuousAt hdiff] with w ⟨hw1, hw2⟩
    exact partialDeriv2_add hw1 hw2 α
  rw [variationalDeriv2_def, variationalDeriv2_def, variationalDeriv2_def,
    partialVal_add (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num)),
    hev1.deriv_eq, hev2.iteratedDeriv_eq 2,
    deriv_fun_add (hc1_1.differentiableAt (by norm_num)) (hc1_2.differentiableAt (by norm_num)),
    iteratedDeriv_fun_add hc2_1 hc2_2]
  ring

theorem variationalDeriv2_sub {n : ℕ} {H₁ H₂ : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ}
    (h₁ : ContDiffAt ℝ 3 H₁ (jet2Eval q z)) (h₂ : ContDiffAt ℝ 3 H₂ (jet2Eval q z))
    (hq : ContDiffAt ℝ 4 q z) (α : Fin n) :
    variationalDeriv2 (H₁ - H₂) q z α =
      variationalDeriv2 H₁ q z α - variationalDeriv2 H₂ q z α := by
  have h2n : ContDiffAt ℝ 3 (-H₂) (jet2Eval q z) := h₂.neg
  rw [sub_eq_add_neg, variationalDeriv2_add h₁ h2n hq, variationalDeriv2_neg, sub_eq_add_neg]

theorem boundaryOp1_eq_zero_of_zeroOrder {n : ℕ} {H : Jet2Space n → ℝ}
    (h : ∀ z q v w, H (z, q, v, w) = H (z, q, 0, 0)) (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    boundaryOp1 H q z α = 0 := by
  have h1 : ∀ w, partialDeriv1 H α (jet2Eval q w) = 0 := fun w ↦
    partialDeriv1_of_indep (fun a b c d ↦ (h a b c d).trans (h a b 0 d).symm) α (jet2Eval q w)
  have h2 : ∀ w, partialDeriv2 H α (jet2Eval q w) = 0 := fun w ↦
    partialDeriv2_of_indep (fun a b c d ↦ (h a b c d).trans (h a b c 0).symm) α (jet2Eval q w)
  simp [boundaryOp1_def, h1, h2]

theorem boundaryOp2_eq_zero_of_zeroOrder {n : ℕ} {H : Jet2Space n → ℝ}
    (h : ∀ z q v w, H (z, q, v, w) = H (z, q, 0, 0)) (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    boundaryOp2 H q z α = 0 := by
  rw [boundaryOp2_def]
  exact partialDeriv2_of_indep (fun a b c d ↦ (h a b c d).trans (h a b c 0).symm) α (jet2Eval q z)

theorem variationalDeriv2_eq_partialVal_of_zeroOrder {n : ℕ} {H : Jet2Space n → ℝ}
    (h : ∀ z q v w, H (z, q, v, w) = H (z, q, 0, 0)) (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    variationalDeriv2 H q z α = partialVal H α (jet2Eval q z) := by
  have h1 : ∀ w, partialDeriv1 H α (jet2Eval q w) = 0 := fun w ↦
    partialDeriv1_of_indep (fun a b c d ↦ (h a b c d).trans (h a b 0 d).symm) α (jet2Eval q w)
  have h2 : ∀ w, partialDeriv2 H α (jet2Eval q w) = 0 := fun w ↦
    partialDeriv2_of_indep (fun a b c d ↦ (h a b c d).trans (h a b c 0).symm) α (jet2Eval q w)
  simp [variationalDeriv2_def, h1, h2]

@[simp] theorem boundaryOp1_zeroOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    boundaryOp1 (fun x ↦ G x.1 x.2.1) q z α = 0 :=
  boundaryOp1_eq_zero_of_zeroOrder (fun _ _ _ _ ↦ rfl) q z α

@[simp] theorem boundaryOp2_zeroOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    boundaryOp2 (fun x ↦ G x.1 x.2.1) q z α = 0 :=
  boundaryOp2_eq_zero_of_zeroOrder (fun _ _ _ _ ↦ rfl) q z α

@[simp] theorem variationalDeriv2_zeroOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    variationalDeriv2 (fun x ↦ G x.1 x.2.1) q z α =
      partialVal (fun x ↦ G x.1 x.2.1) α (jet2Eval q z) :=
  variationalDeriv2_eq_partialVal_of_zeroOrder (fun _ _ _ _ ↦ rfl) q z α

theorem boundaryOp1_secondOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    boundaryOp1 (fun x ↦ G x.1 x.2.2.2) q z α =
      -deriv (fun w ↦ partialDeriv2 (fun x ↦ G x.1 x.2.2.2) α (jet2Eval q w)) z := by
  simp [boundaryOp1_def]

theorem variationalDeriv2_secondOrder {n : ℕ} (G : ℝ → (Fin n → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (z : ℝ) (α : Fin n) :
    variationalDeriv2 (fun x ↦ G x.1 x.2.2.2) q z α =
      iteratedDeriv 2 (fun w ↦ partialDeriv2 (fun x ↦ G x.1 x.2.2.2) α (jet2Eval q w)) z := by
  simp [variationalDeriv2_def]

/-! #### Hamiltonian / integral functional and exact time-derivative IBP formula -/

/-- Integral functional `∫ z in a..b, H (jet2Eval q z)` of a second-order density `H`. -/
noncomputable def hamiltonianFunctional {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (a b : ℝ) : ℝ :=
  ∫ z in a..b, H (jet2Eval q z)

theorem hamiltonianFunctional_def {n : ℕ} (H : Jet2Space n → ℝ) (q : ℝ → Fin n → ℝ)
    (a b : ℝ) : hamiltonianFunctional H q a b = ∫ z in a..b, H (jet2Eval q z) := by rfl

private lemma schwarz_deriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {t z : ℝ} (hg : ContDiffAt ℝ 2 (Function.uncurry g) (t, z)) :
    HasDerivAt (fun τ ↦ deriv (fun w ↦ g τ w) z)
      (deriv (fun w ↦ deriv (fun τ ↦ g τ w) t) z) t := by
  let G := Function.uncurry g
  have h2 : ContDiffAt ℝ (1 + 1 : ℕ∞ω) G (t, z) := by
    simpa only [show (1 + 1 : ℕ∞ω) = 2 by norm_num] using hg
  have hG_diff : ∀ᶠ p in 𝓝 (t, z), DifferentiableAt ℝ G p :=
    eventually_differentiableAt_of_contDiffAt (k := 1) h2
  have hz_eq : (fun τ ↦ deriv (fun w ↦ g τ w) z) =ᶠ[𝓝 t]
      fun τ ↦ fderiv ℝ G (τ, z) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const : ContinuousAt (·, z) t) hG_diff]
      with τ hτ
    exact (hτ.hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z τ).prodMk (hasDerivAt_id z))).deriv
  have ht_eq : (fun w ↦ deriv (fun τ ↦ g τ w) t) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ G (t, w) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id : ContinuousAt (t, ·) z) hG_diff]
      with w hw
    exact (hw.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))).deriv
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ G) (t, z) :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hτ_fderiv : HasDerivAt (fun τ ↦ fderiv ℝ G (τ, z))
      (fderiv ℝ (fderiv ℝ G) (t, z) (1, 0)) t :=
    hf_diff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  have hw_fderiv : HasDerivAt (fun w ↦ fderiv ℝ G (t, w))
      (fderiv ℝ (fderiv ℝ G) (t, z) (0, 1)) z :=
    hf_diff.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z t).prodMk (hasDerivAt_id z))
  have hd_τ : HasDerivAt (fun τ ↦ fderiv ℝ G (τ, z) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (t, z) (1, 0) (0, 1)) t :=
    (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hτ_fderiv
  have hd_w : HasDerivAt (fun w ↦ fderiv ℝ G (t, w) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (t, z) (0, 1) (1, 0)) z :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt z hw_fderiv
  have hsymm : fderiv ℝ (fderiv ℝ G) (t, z) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ G) (t, z) (0, 1) (1, 0) :=
    (hg.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  refine (hd_τ.congr_of_eventuallyEq hz_eq).congr_deriv ?_
  rw [hsymm, ← hd_w.deriv, ht_eq.deriv_eq]

private lemma contDiffOn_uncurry_deriv_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {g : ℝ → ℝ → E} {I_t I_z : Set ℝ} (hI_z : IsOpen I_z)
    (hg : ContDiffOn ℝ (k + 1) (Function.uncurry g) (I_t ×ˢ I_z)) :
    ContDiffOn ℝ k (Function.uncurry fun t z ↦ deriv (g t) z) (I_t ×ˢ I_z) :=
  (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.comp_contDiffOn (hg.fderiv_right hI_z)

private lemma contDiffOn_uncurry_deriv_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {g : ℝ → ℝ → E} {I_t I_z : Set ℝ} (hI_t : IsOpen I_t)
    (hg : ContDiffOn ℝ (k + 1) (Function.uncurry g) (I_t ×ˢ I_z)) :
    ContDiffOn ℝ k (Function.uncurry fun t z ↦ deriv (fun τ ↦ g τ z) t) (I_t ×ˢ I_z) :=
  (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.comp_contDiffOn (hg.fderiv_left hI_t)

private lemma hamiltonian_ibp_coord {n : ℕ} {H : Jet2Space n → ℝ} {q : ℝ → Fin n → ℝ}
    (v_vec : ℝ → Fin n → ℝ) {I_z : Set ℝ} {a b : ℝ}
    (hI_z : IsOpen I_z) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hq : ContDiffOn ℝ 4 q I_z) (hv_cd : ContDiffOn ℝ 3 v_vec I_z) (α : Fin n) :
    (∫ z in a..b,
      (v_vec z α * partialVal H α (jet2Eval q z) +
       deriv v_vec z α * partialDeriv1 H α (jet2Eval q z) +
       iteratedDeriv 2 v_vec z α * partialDeriv2 H α (jet2Eval q z))) =
    (∫ z in a..b, v_vec z α * variationalDeriv2 H q z α) +
      ((v_vec b α * boundaryOp1 H q b α + deriv v_vec b α * boundaryOp2 H q b α) -
       (v_vec a α * boundaryOp1 H q a α + deriv v_vec a α * boundaryOp2 H q a α)) := by
  have huIcc : uIcc a b ⊆ I_z := by rwa [uIcc_of_le hab]
  have hjet : ContDiffOn ℝ 2 (jet2Eval q) I_z := contDiffOn_jet2Eval_of_isOpen hI_z hq
  let v : ℝ → ℝ := fun z ↦ v_vec z α
  let v1 : ℝ → ℝ := fun z ↦ deriv v_vec z α
  let v2 : ℝ → ℝ := fun z ↦ iteratedDeriv 2 v_vec z α
  let p0 : ℝ → ℝ := fun z ↦ partialVal H α (jet2Eval q z)
  let p1 : ℝ → ℝ := fun z ↦ partialDeriv1 H α (jet2Eval q z)
  let p1' : ℝ → ℝ := deriv p1
  let p2 : ℝ → ℝ := fun z ↦ partialDeriv2 H α (jet2Eval q z)
  let p2' : ℝ → ℝ := deriv p2
  let p2'' : ℝ → ℝ := iteratedDeriv 2 p2
  have hv_1_cd : ContDiffOn ℝ 2 (deriv v_vec) I_z := hv_cd.deriv_of_isOpen hI_z (by norm_num)
  have hv_2_cd : ContDiffOn ℝ 1 (iteratedDeriv 2 v_vec) I_z := by
    have heq : iteratedDeriv 2 v_vec = deriv (deriv v_vec) := iteratedDeriv_two_eq v_vec
    rw [heq]; exact hv_1_cd.deriv_of_isOpen hI_z (by norm_num)
  have hv0 : ∀ z ∈ uIcc a b, HasDerivAt v (v1 z) z := fun z hz ↦
    (hasDerivAt_pi.mp ((hv_cd.contDiffAt (hI_z.mem_nhds (huIcc hz))).differentiableAt
      (by norm_num)).hasDerivAt) α
  have hv1 : ∀ z ∈ uIcc a b, HasDerivAt v1 (v2 z) z := fun z hz ↦ by
    have hd := (hasDerivAt_pi.mp ((hv_1_cd.contDiffAt (hI_z.mem_nhds (huIcc hz))).differentiableAt
      (by norm_num)).hasDerivAt) α
    simpa [v2, iteratedDeriv_two_eq] using hd
  have hv_c : ContinuousOn v (uIcc a b) :=
    ((continuous_apply α).comp_continuousOn hv_cd.continuousOn).mono huIcc
  have hv1_c : ContinuousOn v1 (uIcc a b) :=
    ((continuous_apply α).comp_continuousOn hv_1_cd.continuousOn).mono huIcc
  have hv2_c : ContinuousOn v2 (uIcc a b) :=
    ((continuous_apply α).comp_continuousOn hv_2_cd.continuousOn).mono huIcc
  have hp0_cd : ContDiffOn ℝ 2 p0 I_z := (contDiff_partialVal (k := 2) hH α).comp_contDiffOn hjet
  have hp1_cd : ContDiffOn ℝ 2 p1 I_z :=
    (contDiff_partialDeriv1 (k := 2) hH α).comp_contDiffOn hjet
  have hp2_cd : ContDiffOn ℝ 2 p2 I_z :=
    (contDiff_partialDeriv2 (k := 2) hH α).comp_contDiffOn hjet
  have hp0_c : ContinuousOn p0 (uIcc a b) := hp0_cd.continuousOn.mono huIcc
  have hp1_c : ContinuousOn p1 (uIcc a b) := hp1_cd.continuousOn.mono huIcc
  have hp2_c : ContinuousOn p2 (uIcc a b) := hp2_cd.continuousOn.mono huIcc
  have hp1_d : ∀ z ∈ uIcc a b, HasDerivAt p1 (p1' z) z := fun z hz ↦
    ((hp1_cd.contDiffAt (hI_z.mem_nhds (huIcc hz))).differentiableAt (by norm_num)).hasDerivAt
  have hp1'_c : ContinuousOn p1' (uIcc a b) :=
    (hp1_cd.continuousOn_deriv_of_isOpen hI_z (by norm_num)).mono huIcc
  have hp2_d : ∀ z ∈ uIcc a b, HasDerivAt p2 (p2' z) z := fun z hz ↦
    ((hp2_cd.contDiffAt (hI_z.mem_nhds (huIcc hz))).differentiableAt (by norm_num)).hasDerivAt
  have hp2'_cd : ContDiffOn ℝ 1 p2' I_z := hp2_cd.deriv_of_isOpen hI_z (by norm_num)
  have hp2'_d : ∀ z ∈ uIcc a b, HasDerivAt p2' (p2'' z) z := fun z hz ↦ by
    have hd := (hp2'_cd.contDiffAt (hI_z.mem_nhds (huIcc hz))).differentiableAt one_ne_zero
    simpa [p2'', p2', iteratedDeriv_two_eq] using hd.hasDerivAt
  have hp2''_c : ContinuousOn p2'' (uIcc a b) := by
    have heq : deriv p2' = p2'' := (iteratedDeriv_two_eq p2).symm
    rw [← heq]; exact (hp2'_cd.continuousOn_deriv_of_isOpen hI_z le_rfl).mono huIcc
  have hibp1 := TauCeti.integral_mul_deriv_eq_sub_integral_deriv_mul hp1_d hv0 hp1'_c hv1_c
  have hibp2 := TauCeti.integral_mul_secondDeriv_eq_of_hasDerivWithinAt
    (fun z hz ↦ (hp2_d z hz).hasDerivWithinAt) (fun z hz ↦ (hp2'_d z hz).hasDerivWithinAt)
    (fun z hz ↦ (hv0 z hz).hasDerivWithinAt) (fun z hz ↦ (hv1 z hz).hasDerivWithinAt)
    hp2''_c.intervalIntegrable hv2_c.intervalIntegrable
  have hlhs_split : (∫ z in a..b, (v z * p0 z + v1 z * p1 z + v2 z * p2 z)) =
      (∫ z in a..b, v z * p0 z) + (∫ z in a..b, p1 z * v1 z) + (∫ z in a..b, p2 z * v2 z) := by
    have i0 : IntervalIntegrable (fun z ↦ v z * p0 z) volume a b :=
      (hv_c.mul hp0_c).intervalIntegrable
    have i1 : IntervalIntegrable (fun z ↦ v1 z * p1 z) volume a b :=
      (hv1_c.mul hp1_c).intervalIntegrable
    have i2 : IntervalIntegrable (fun z ↦ v2 z * p2 z) volume a b :=
      (hv2_c.mul hp2_c).intervalIntegrable
    rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1]
    congr 1
    · congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    · exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hrhs_split : (∫ z in a..b, v z * variationalDeriv2 H q z α) =
      (∫ z in a..b, v z * p0 z) - (∫ z in a..b, p1' z * v z) + (∫ z in a..b, p2'' z * v z) := by
    have i0 : IntervalIntegrable (fun z ↦ v z * p0 z) volume a b :=
      (hv_c.mul hp0_c).intervalIntegrable
    have i1 : IntervalIntegrable (fun z ↦ v z * p1' z) volume a b :=
      (hv_c.mul hp1'_c).intervalIntegrable
    have i2 : IntervalIntegrable (fun z ↦ v z * p2'' z) volume a b :=
      (hv_c.mul hp2''_c).intervalIntegrable
    have hcongr : (∫ z in a..b, v z * variationalDeriv2 H q z α) =
        ∫ z in a..b, (v z * p0 z - v z * p1' z + v z * p2'' z) :=
      intervalIntegral.integral_congr fun z _ ↦ by
        simp only [variationalDeriv2_def, p0, p1', p2'', p1, p2]; ring
    rw [hcongr, intervalIntegral.integral_add (i0.sub i1) i2, intervalIntegral.integral_sub i0 i1]
    congr 1
    · congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    · exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hlhs_split, hrhs_split, hibp1, hibp2]
  simp only [boundaryOp1_def, boundaryOp2_def, v, v1, p1, p2, p2']
  ring

private lemma leibniz_jet2_sum {n : ℕ} {H : Jet2Space n → ℝ}
    {x x_z x_zz x_t x_tz x_tzz : ℝ → ℝ → Fin n → ℝ} {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hI_t : IsOpen I_t) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hx_z_cd : ContDiffOn ℝ 3 (Function.uncurry x_z) (I_t ×ˢ I_z))
    (hx_zz_cd : ContDiffOn ℝ 2 (Function.uncurry x_zz) (I_t ×ˢ I_z))
    (hx_t_cd : ContDiffOn ℝ 3 (Function.uncurry x_t) (I_t ×ˢ I_z))
    (hx_tz_cd : ContDiffOn ℝ 2 (Function.uncurry x_tz) (I_t ×ˢ I_z))
    (hx_tzz_cd : ContDiffOn ℝ 1 (Function.uncurry x_tzz) (I_t ×ˢ I_z))
    (h_jet_eq : ∀ t z, jet2Eval (x t) z = (z, x t z, x_z t z, x_zz t z))
    (h_xt_deriv : ∀ t ∈ I_t, ∀ z ∈ I_z, HasDerivAt (fun τ ↦ x τ z) (x_t t z) t)
    (h_xz_deriv : ∀ t ∈ I_t, ∀ z ∈ I_z, HasDerivAt (fun τ ↦ x_z τ z) (x_tz t z) t)
    (h_xzz_deriv : ∀ t ∈ I_t, ∀ z ∈ I_z, HasDerivAt (fun τ ↦ x_zz τ z) (x_tzz t z) t) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      (∑ α : Fin n, ∫ z in a..b,
        (x_t t₀ z α * partialVal H α (jet2Eval (x t₀) z) +
          x_tz t₀ z α * partialDeriv1 H α (jet2Eval (x t₀) z) +
          x_tzz t₀ z α * partialDeriv2 H α (jet2Eval (x t₀) z))) t₀ := by
  let j : ℝ → ℝ → Jet2Space n := fun t z ↦ (z, x t z, x_z t z, x_zz t z)
  let F : ℝ → ℝ → ℝ := fun z t ↦ H (j t z)
  let Ft : ℝ → ℝ → ℝ := fun z t ↦
    ∑ α : Fin n, (x_t t z α * partialVal H α (j t z) +
      x_tz t z α * partialDeriv1 H α (j t z) +
      x_tzz t z α * partialDeriv2 H α (j t z))
  have hjet_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ j p.1 p.2) (I_t ×ˢ I_z) :=
    contDiffOn_snd.prodMk ((hx.of_le (by norm_num)).prodMk
      ((hx_z_cd.of_le (by norm_num)).prodMk hx_zz_cd))
  have hF_deriv : ∀ z ∈ Icc a b, ∀ t ∈ I_t, HasDerivAt (fun τ ↦ F z τ) (Ft z t) t :=
    fun z hz t ht ↦ by
      have hj : HasDerivAt (fun τ ↦ j τ z) (0, x_t t z, x_tz t z, x_tzz t z) t :=
        (hasDerivAt_const t z).prodMk ((h_xt_deriv t ht z (hIcc hz)).prodMk
          ((h_xz_deriv t ht z (hIcc hz)).prodMk (h_xzz_deriv t ht z (hIcc hz))))
      have hH_diff : DifferentiableAt ℝ H (j t z) := hH.differentiable (by norm_num) _
      refine (hH_diff.hasFDerivAt.comp_hasDerivAt t hj).congr_deriv ?_
      rw [fderiv_jet2Space_apply hH_diff]; simp [Ft, j]
  rcases Metric.isOpen_iff.mp hI_t t₀ ht₀ with ⟨ε, hε, hball⟩
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_eq : δ = ε / 2 := rfl
  have hIcc_t : Icc (t₀ - δ) (t₀ + δ) ⊆ I_t := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hδ_eq])
  have hmaps : MapsTo Prod.swap (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)) (I_t ×ˢ I_z) :=
    fun ⟨z, t⟩ ⟨hz, ht⟩ ↦ ⟨hIcc_t ht, hIcc hz⟩
  have hjet_cont : ContinuousOn (fun p : ℝ × ℝ ↦ j p.2 p.1) (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hjet_cd.continuousOn.comp continuous_swap.continuousOn hmaps
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hH.continuous.comp_continuousOn hjet_cont
  have hxt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ x_t p.2 p.1) (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hx_t_cd.continuousOn.comp continuous_swap.continuousOn hmaps
  have hxtz_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ x_tz p.2 p.1) (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hx_tz_cd.continuousOn.comp continuous_swap.continuousOn hmaps
  have hxtzz_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ x_tzz p.2 p.1) (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    hx_tzz_cd.continuousOn.comp continuous_swap.continuousOn hmaps
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ)) := by
    refine continuousOn_finsetSum Finset.univ fun α _ ↦ ?_
    have hc0 := (continuous_apply α).comp_continuousOn hxt_cont
    have hc1 := (continuous_apply α).comp_continuousOn hxtz_cont
    have hc2 := (continuous_apply α).comp_continuousOn hxtzz_cont
    have hp0 := (contDiff_partialVal (k := 2) hH α).continuous.comp_continuousOn hjet_cont
    have hp1 := (contDiff_partialDeriv1 (k := 2) hH α).continuous.comp_continuousOn hjet_cont
    have hp2 := (contDiff_partialDeriv2 (k := 2) hH α).continuous.comp_continuousOn hjet_cont
    exact ((hc0.mul hp0).add (hc1.mul hp1)).add (hc2.mul hp2)
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF_cont hFt_cont
    (fun z hz t ht ↦ hF_deriv z hz t (hIcc_t ht))
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, hab⟩)
    (Eventually.of_forall fun _ ↦ ⟨hab, le_rfl⟩)
    (hasDerivAt_const t₀ a) (hasDerivAt_const t₀ b)
  simp only [mul_zero, sub_self, zero_add] at hleib
  have huIcc : uIcc a b ⊆ I_z := by rwa [uIcc_of_le hab]
  have hsub_t0 : MapsTo (fun z ↦ (t₀, z)) I_z (I_t ×ˢ I_z) := fun _ hz ↦ ⟨ht₀, hz⟩
  have hjet_t0 : ContDiffOn ℝ 2 (j t₀) I_z :=
    hjet_cd.comp (contDiffOn_const.prodMk contDiffOn_id) hsub_t0
  have hxt_t0 : ContDiffOn ℝ 3 (x_t t₀) I_z :=
    hx_t_cd.comp (contDiffOn_const.prodMk contDiffOn_id) hsub_t0
  have hxtz_t0 : ContDiffOn ℝ 2 (x_tz t₀) I_z :=
    hx_tz_cd.comp (contDiffOn_const.prodMk contDiffOn_id) hsub_t0
  have hxtzz_t0 : ContDiffOn ℝ 1 (x_tzz t₀) I_z :=
    hx_tzz_cd.comp (contDiffOn_const.prodMk contDiffOn_id) hsub_t0
  have hsum_int : ∀ α ∈ Finset.univ, IntervalIntegrable
      (fun z ↦ x_t t₀ z α * partialVal H α (j t₀ z) +
        x_tz t₀ z α * partialDeriv1 H α (j t₀ z) +
        x_tzz t₀ z α * partialDeriv2 H α (j t₀ z)) volume a b := fun α _ ↦
    (((((continuous_apply α).comp_continuousOn hxt_t0.continuousOn).mono huIcc).mul
      (((contDiff_partialVal (k := 2) hH α).comp_contDiffOn hjet_t0).continuousOn.mono huIcc)).add
      ((((continuous_apply α).comp_continuousOn hxtz_t0.continuousOn).mono huIcc).mul
      (((contDiff_partialDeriv1 (k := 2) hH α).comp_contDiffOn hjet_t0).continuousOn.mono
        huIcc))).add
      ((((continuous_apply α).comp_continuousOn hxtzz_t0.continuousOn).mono huIcc).mul
      (((contDiff_partialDeriv2 (k := 2) hH α).comp_contDiffOn hjet_t0).continuousOn.mono
        huIcc)) |>.intervalIntegrable
  have hfun_eq : (fun t ↦ ∫ z in a..b, F z t) = fun t ↦ hamiltonianFunctional H (x t) a b :=
    funext fun t ↦ by simp only [F, j, ← h_jet_eq, hamiltonianFunctional_def]
  have hsum_eq : (∫ z in a..b, Ft z t₀) =
      ∑ α : Fin n, ∫ z in a..b,
        (x_t t₀ z α * partialVal H α (jet2Eval (x t₀) z) +
          x_tz t₀ z α * partialDeriv1 H α (jet2Eval (x t₀) z) +
          x_tzz t₀ z α * partialDeriv2 H α (jet2Eval (x t₀) z)) := by
    rw [intervalIntegral.integral_finsetSum hsum_int]
    simp only [j, ← h_jet_eq]
  rw [hfun_eq] at hleib
  exact hleib.congr_deriv hsum_eq

private lemma hamiltonianFunctional_hasDerivAt_sum {n : ℕ} {H : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z)) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      (∑ α : Fin n, ∫ z in a..b,
        (deriv (fun τ ↦ x τ z) t₀ α * partialVal H α (jet2Eval (x t₀) z) +
          deriv (fun w ↦ deriv (fun τ ↦ x τ w) t₀) z α *
            partialDeriv1 H α (jet2Eval (x t₀) z) +
          iteratedDeriv 2 (fun w ↦ deriv (fun τ ↦ x τ w) t₀) z α *
            partialDeriv2 H α (jet2Eval (x t₀) z))) t₀ := by
  let x_z : ℝ → ℝ → Fin n → ℝ := fun t z ↦ deriv (x t) z
  let x_zz : ℝ → ℝ → Fin n → ℝ := fun t z ↦ iteratedDeriv 2 (x t) z
  let x_t : ℝ → ℝ → Fin n → ℝ := fun t z ↦ deriv (fun τ ↦ x τ z) t
  let x_tz : ℝ → ℝ → Fin n → ℝ := fun t z ↦ deriv (x_t t) z
  let x_tzz : ℝ → ℝ → Fin n → ℝ := fun t z ↦ iteratedDeriv 2 (x_t t) z
  have hx_z_cd : ContDiffOn ℝ 3 (Function.uncurry x_z) (I_t ×ˢ I_z) :=
    contDiffOn_uncurry_deriv_right hI_z hx
  have hx_zz_cd : ContDiffOn ℝ 2 (Function.uncurry x_zz) (I_t ×ˢ I_z) := by
    have heq : Function.uncurry x_zz = Function.uncurry fun t z ↦ deriv (x_z t) z := by
      ext ⟨t, z⟩; simp only [Function.uncurry_apply_pair, x_zz, x_z, iteratedDeriv_two_eq]
    rw [heq]; exact contDiffOn_uncurry_deriv_right hI_z hx_z_cd
  have hx_t_cd : ContDiffOn ℝ 3 (Function.uncurry x_t) (I_t ×ˢ I_z) :=
    contDiffOn_uncurry_deriv_left hI_t hx
  have hx_tz_cd : ContDiffOn ℝ 2 (Function.uncurry x_tz) (I_t ×ˢ I_z) :=
    contDiffOn_uncurry_deriv_right hI_z hx_t_cd
  have hx_tzz_cd : ContDiffOn ℝ 1 (Function.uncurry x_tzz) (I_t ×ˢ I_z) := by
    have heq : Function.uncurry x_tzz = Function.uncurry fun t z ↦ deriv (x_tz t) z := by
      ext ⟨t, z⟩; simp only [Function.uncurry_apply_pair, x_tzz, x_tz, iteratedDeriv_two_eq]
    rw [heq]; exact contDiffOn_uncurry_deriv_right hI_z hx_tz_cd
  have hopen_tz : IsOpen (I_t ×ˢ I_z) := hI_t.prod hI_z
  have h_xt_deriv : ∀ t ∈ I_t, ∀ z ∈ I_z,
      HasDerivAt (fun τ ↦ x τ z) (x_t t z) t := fun t ht z hz ↦ by
    have hat := hx.contDiffAt (hopen_tz.mem_nhds (mk_mem_prod ht hz))
    exact ((hat.differentiableAt (by norm_num)).comp t
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z))).hasDerivAt
  have h_xz_deriv : ∀ t ∈ I_t, ∀ z ∈ I_z,
      HasDerivAt (fun τ ↦ x_z τ z) (x_tz t z) t := fun t ht z hz ↦
    schwarz_deriv_comm
      ((hx.contDiffAt (hopen_tz.mem_nhds (mk_mem_prod ht hz))).of_le (by norm_num))
  have h_xzz_deriv : ∀ t ∈ I_t, ∀ z ∈ I_z,
      HasDerivAt (fun τ ↦ x_zz τ z) (x_tzz t z) t := fun t ht z hz ↦ by
    have hs := schwarz_deriv_comm
      ((hx_z_cd.contDiffAt (hopen_tz.mem_nhds (mk_mem_prod ht hz))).of_le (by norm_num))
    have heq_t : (fun w ↦ deriv (fun τ ↦ x_z τ w) t) =ᶠ[𝓝 z] x_tz t := by
      filter_upwards [hI_z.mem_nhds hz] with w hw; exact (h_xz_deriv t ht w hw).deriv
    have hLHS : (fun τ ↦ x_zz τ z) = fun τ ↦ deriv (fun w ↦ x_z τ w) z := by
      ext τ; simp only [x_zz, x_z, iteratedDeriv_two_eq]
    rw [hLHS]; refine hs.congr_deriv ?_; rw [heq_t.deriv_eq]
    simp only [x_tzz, x_tz, iteratedDeriv_two_eq]
  have res := leibniz_jet2_sum hI_t ht₀ hab hIcc hH hx hx_z_cd hx_zz_cd hx_t_cd hx_tz_cd hx_tzz_cd
    (fun _ _ ↦ rfl) h_xt_deriv h_xz_deriv h_xzz_deriv
  exact res

/-- **Integral variation / time-derivative IBP formula**: for `H ∈ C³(Jet2Space n)` and
`x ∈ C⁴(I_t × I_z, Fin n → ℝ)` on open sets `I_t, I_z` with `t₀ ∈ I_t`, `a ≤ b`, and
`[a, b] ⊆ I_z`, differentiating `t ↦ hamiltonianFunctional H (x t) a b` at `t₀` gives the
interior pairing `∫ z in a..b, ∂_t x ⬝ᵥ variationalDeriv2 H (x t₀) z` plus the boundary terms
with `boundaryOp1` and `boundaryOp2` at `a` and `b`. -/
theorem hasDerivAt_hamiltonianFunctional {n : ℕ} {H : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {I_t I_z : Set ℝ} {a b t₀ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht₀ : t₀ ∈ I_t) (hab : a ≤ b)
    (hIcc : Icc a b ⊆ I_z) (hH : ContDiff ℝ 3 H)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z)) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      ((∫ z in a..b,
          deriv (fun τ ↦ x τ z) t₀ ⬝ᵥ variationalDeriv2 H (x t₀) z) +
        (((deriv (fun τ ↦ x τ b) t₀) ⬝ᵥ boundaryOp1 H (x t₀) b +
          (deriv (fun w ↦ deriv (fun τ ↦ x τ w) t₀) b) ⬝ᵥ boundaryOp2 H (x t₀) b) -
         ((deriv (fun τ ↦ x τ a) t₀) ⬝ᵥ boundaryOp1 H (x t₀) a +
          (deriv (fun w ↦ deriv (fun τ ↦ x τ w) t₀) a) ⬝ᵥ boundaryOp2 H (x t₀) a))) t₀ := by
  have hleib := hamiltonianFunctional_hasDerivAt_sum hI_t hI_z ht₀ hab hIcc hH hx
  have hsub_t0 : MapsTo (fun z ↦ (t₀, z)) I_z (I_t ×ˢ I_z) := fun _ hz ↦ ⟨ht₀, hz⟩
  have hx_t0 : ContDiffOn ℝ 4 (x t₀) I_z :=
    hx.comp (contDiffOn_const.prodMk contDiffOn_id) hsub_t0
  have hxt_t0 : ContDiffOn ℝ 3 (fun z ↦ deriv (fun τ ↦ x τ z) t₀) I_z :=
    (contDiffOn_uncurry_deriv_left hI_t hx).comp (contDiffOn_const.prodMk contDiffOn_id) hsub_t0
  have hjet_t0 : ContDiffOn ℝ 2 (jet2Eval (x t₀)) I_z := contDiffOn_jet2Eval_of_isOpen hI_z hx_t0
  have huIcc : uIcc a b ⊆ I_z := by rwa [uIcc_of_le hab]
  have hvar_int : ∀ α ∈ Finset.univ, IntervalIntegrable
      (fun z ↦ deriv (fun τ ↦ x τ z) t₀ α * variationalDeriv2 H (x t₀) z α) volume a b :=
    fun α _ ↦ by
      have hp1_cd : ContDiffOn ℝ 2 (fun z ↦ partialDeriv1 H α (jet2Eval (x t₀) z)) I_z :=
        (contDiff_partialDeriv1 (k := 2) hH α).comp_contDiffOn hjet_t0
      have hp2_cd : ContDiffOn ℝ 2 (fun z ↦ partialDeriv2 H α (jet2Eval (x t₀) z)) I_z :=
        (contDiff_partialDeriv2 (k := 2) hH α).comp_contDiffOn hjet_t0
      have hp2''_c : ContinuousOn
          (iteratedDeriv 2 (fun z ↦ partialDeriv2 H α (jet2Eval (x t₀) z))) (uIcc a b) := by
        have hc :=
          (hp2_cd.deriv_of_isOpen hI_z (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen
            hI_z le_rfl
        have heq : deriv (deriv (fun z ↦ partialDeriv2 H α (jet2Eval (x t₀) z))) =
            iteratedDeriv 2 (fun z ↦ partialDeriv2 H α (jet2Eval (x t₀) z)) :=
          (iteratedDeriv_two_eq _).symm
        rw [← heq]; exact hc.mono huIcc
      have hvd_c : ContinuousOn (fun z ↦ variationalDeriv2 H (x t₀) z α) (uIcc a b) := by
        simp only [variationalDeriv2_def]
        exact ((((contDiff_partialVal (k := 2) hH α).comp_contDiffOn hjet_t0).continuousOn.mono
          huIcc).sub ((hp1_cd.continuousOn_deriv_of_isOpen hI_z (by norm_num)).mono huIcc)).add
          hp2''_c
      exact ((((continuous_apply α).comp_continuousOn hxt_t0.continuousOn).mono huIcc).mul
        hvd_c).intervalIntegrable
  refine hleib.congr_deriv ?_
  have hsum_ibp := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun α _ ↦
    hamiltonian_ibp_coord (fun z ↦ deriv (fun τ ↦ x τ z) t₀) hI_z hab hIcc hH hx_t0 hxt_t0 α
  rw [hsum_ibp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum hvar_int]
  simp only [dotProduct]

/-- Global `ContDiff ℝ 4` specialization of `hasDerivAt_hamiltonianFunctional`. -/
theorem hasDerivAt_hamiltonianFunctional_of_contDiff {n : ℕ} {H : Jet2Space n → ℝ}
    {x : ℝ → ℝ → Fin n → ℝ} {a b t₀ : ℝ} (hab : a ≤ b) (hH : ContDiff ℝ 3 H)
    (hx : ContDiff ℝ 4 (Function.uncurry x)) :
    HasDerivAt (fun t ↦ hamiltonianFunctional H (x t) a b)
      ((∫ z in a..b,
          deriv (fun τ ↦ x τ z) t₀ ⬝ᵥ variationalDeriv2 H (x t₀) z) +
        (((deriv (fun τ ↦ x τ b) t₀) ⬝ᵥ boundaryOp1 H (x t₀) b +
          (deriv (fun w ↦ deriv (fun τ ↦ x τ w) t₀) b) ⬝ᵥ boundaryOp2 H (x t₀) b) -
         ((deriv (fun τ ↦ x τ a) t₀) ⬝ᵥ boundaryOp1 H (x t₀) a +
          (deriv (fun w ↦ deriv (fun τ ↦ x τ w) t₀) a) ⬝ᵥ boundaryOp2 H (x t₀) a))) t₀ :=
  hasDerivAt_hamiltonianFunctional isOpen_univ isOpen_univ (mem_univ t₀) hab (subset_univ _) hH
    hx.contDiffOn

/-! ### 4. Scalar space-time second-order Euler-Lagrange operator (Eqs. (11)-(12)) -/

/-- Space-time second-order jet coordinates `(t, z, w, w_t, w_1, w_11)` for scalar fields. -/
abbrev JetST2Space := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Space-time second-order jet evaluation. -/
noncomputable def jetST2Eval (w : ℝ → ℝ → ℝ) (t z : ℝ) : JetST2Space :=
  (t, z, w t z, deriv (fun τ ↦ w τ z) t, deriv (fun ζ ↦ w t ζ) z,
    iteratedDeriv 2 (fun ζ ↦ w t ζ) z)

theorem jetST2Eval_def (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    jetST2Eval w t z = (t, z, w t z, deriv (fun τ ↦ w τ z) t, deriv (fun ζ ↦ w t ζ) z,
      iteratedDeriv 2 (fun ζ ↦ w t ζ) z) := by rfl

@[simp] theorem jetST2Eval_fst (w : ℝ → ℝ → ℝ) (t z : ℝ) : (jetST2Eval w t z).1 = t := by rfl
@[simp] theorem jetST2Eval_snd_fst (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    (jetST2Eval w t z).2.1 = z := by rfl
@[simp] theorem jetST2Eval_snd_snd_fst (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    (jetST2Eval w t z).2.2.1 = w t z := by rfl
@[simp] theorem jetST2Eval_snd_snd_snd_fst (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    (jetST2Eval w t z).2.2.2.1 = deriv (fun τ ↦ w τ z) t := by rfl
@[simp] theorem jetST2Eval_snd_snd_snd_snd_fst (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    (jetST2Eval w t z).2.2.2.2.1 = deriv (fun ζ ↦ w t ζ) z := by rfl
@[simp] theorem jetST2Eval_snd_snd_snd_snd_snd (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    (jetST2Eval w t z).2.2.2.2.2 = iteratedDeriv 2 (fun ζ ↦ w t ζ) z := by rfl

/-- Partial derivative `∂_w L`. -/
noncomputable def stPartialVal (L : JetST2Space → ℝ) (p : JetST2Space) : ℝ :=
  deriv (fun u ↦ L (p.1, p.2.1, u, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) p.2.2.1

/-- Partial derivative `∂_w^t L`. -/
noncomputable def stPartialT (L : JetST2Space → ℝ) (p : JetST2Space) : ℝ :=
  deriv (fun u ↦ L (p.1, p.2.1, p.2.2.1, u, p.2.2.2.2.1, p.2.2.2.2.2)) p.2.2.2.1

/-- Partial derivative `∂_w^1 L`. -/
noncomputable def stPartialZ1 (L : JetST2Space → ℝ) (p : JetST2Space) : ℝ :=
  deriv (fun u ↦ L (p.1, p.2.1, p.2.2.1, p.2.2.2.1, u, p.2.2.2.2.2)) p.2.2.2.2.1

/-- Partial derivative `∂_w^{11} L`. -/
noncomputable def stPartialZ2 (L : JetST2Space → ℝ) (p : JetST2Space) : ℝ :=
  deriv (fun u ↦ L (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, u)) p.2.2.2.2.2

theorem stPartialVal_def (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialVal L p =
      deriv (fun u ↦ L (p.1, p.2.1, u, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) p.2.2.1 := by rfl
theorem stPartialT_def (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialT L p =
      deriv (fun u ↦ L (p.1, p.2.1, p.2.2.1, u, p.2.2.2.2.1, p.2.2.2.2.2)) p.2.2.2.1 := by rfl
theorem stPartialZ1_def (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialZ1 L p =
      deriv (fun u ↦ L (p.1, p.2.1, p.2.2.1, p.2.2.2.1, u, p.2.2.2.2.2)) p.2.2.2.2.1 := by rfl
theorem stPartialZ2_def (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialZ2 L p =
      deriv (fun u ↦ L (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, u)) p.2.2.2.2.2 := by rfl

@[simp] theorem stPartialVal_zero (p : JetST2Space) : stPartialVal 0 p = 0 := by
  simp [stPartialVal_def]
@[simp] theorem stPartialT_zero (p : JetST2Space) : stPartialT 0 p = 0 := by
  simp [stPartialT_def]
@[simp] theorem stPartialZ1_zero (p : JetST2Space) : stPartialZ1 0 p = 0 := by
  simp [stPartialZ1_def]
@[simp] theorem stPartialZ2_zero (p : JetST2Space) : stPartialZ2 0 p = 0 := by
  simp [stPartialZ2_def]

@[simp] theorem stPartialVal_neg (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialVal (-L) p = -stPartialVal L p := by simp [stPartialVal_def]
@[simp] theorem stPartialT_neg (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialT (-L) p = -stPartialT L p := by simp [stPartialT_def]
@[simp] theorem stPartialZ1_neg (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialZ1 (-L) p = -stPartialZ1 L p := by simp [stPartialZ1_def]
@[simp] theorem stPartialZ2_neg (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialZ2 (-L) p = -stPartialZ2 L p := by simp [stPartialZ2_def]

@[simp] theorem stPartialVal_smul (c : ℝ) (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialVal (c • L) p = c * stPartialVal L p := by
  simp [stPartialVal_def, deriv_const_mul_field]
@[simp] theorem stPartialT_smul (c : ℝ) (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialT (c • L) p = c * stPartialT L p := by
  simp [stPartialT_def, deriv_const_mul_field]
@[simp] theorem stPartialZ1_smul (c : ℝ) (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialZ1 (c • L) p = c * stPartialZ1 L p := by
  simp [stPartialZ1_def, deriv_const_mul_field]
@[simp] theorem stPartialZ2_smul (c : ℝ) (L : JetST2Space → ℝ) (p : JetST2Space) :
    stPartialZ2 (c • L) p = c * stPartialZ2 L p := by
  simp [stPartialZ2_def, deriv_const_mul_field]

/-- First space-time boundary operator `δ_w^{∂,1} L = ∂_w^1 L - d₁(∂_w^{11} L)` (Eq. (12a)). -/
noncomputable def stBoundaryOp1 (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  stPartialZ1 L (jetST2Eval w t z) - deriv (fun ζ ↦ stPartialZ2 L (jetST2Eval w t ζ)) z

/-- Second space-time boundary operator `δ_w^{∂,2} L = ∂_w^{11} L` (Eq. (12b)). -/
noncomputable def stBoundaryOp2 (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  stPartialZ2 L (jetST2Eval w t z)

/-- Space-time second-order Euler-Lagrange operator
`δ_w L = ∂_w L - d_t(∂_w^t L) - d₁(∂_w^1 L) + d₁₁(∂_w^{11} L)` (generalizing Eq. (11)). -/
noncomputable def eulerLagrange2ST (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  stPartialVal L (jetST2Eval w t z) -
    deriv (fun τ ↦ stPartialT L (jetST2Eval w τ z)) t -
    deriv (fun ζ ↦ stPartialZ1 L (jetST2Eval w t ζ)) z +
    iteratedDeriv 2 (fun ζ ↦ stPartialZ2 L (jetST2Eval w t ζ)) z

theorem stBoundaryOp1_def (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp1 L w t z =
      stPartialZ1 L (jetST2Eval w t z) -
        deriv (fun ζ ↦ stPartialZ2 L (jetST2Eval w t ζ)) z := by rfl

theorem stBoundaryOp2_def (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp2 L w t z = stPartialZ2 L (jetST2Eval w t z) := by rfl

theorem eulerLagrange2ST_def (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    eulerLagrange2ST L w t z =
      stPartialVal L (jetST2Eval w t z) -
        deriv (fun τ ↦ stPartialT L (jetST2Eval w τ z)) t -
        deriv (fun ζ ↦ stPartialZ1 L (jetST2Eval w t ζ)) z +
        iteratedDeriv 2 (fun ζ ↦ stPartialZ2 L (jetST2Eval w t ζ)) z := by rfl

@[simp] theorem stBoundaryOp1_zero (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp1 0 w t z = 0 := by simp [stBoundaryOp1_def]
@[simp] theorem stBoundaryOp2_zero (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp2 0 w t z = 0 := by simp [stBoundaryOp2_def]
@[simp] theorem eulerLagrange2ST_zero (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    eulerLagrange2ST 0 w t z = 0 := by simp [eulerLagrange2ST_def]

@[simp] theorem stBoundaryOp1_neg (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp1 (-L) w t z = -stBoundaryOp1 L w t z := by
  simp only [stBoundaryOp1_def, stPartialZ1_neg, stPartialZ2_neg]; rw [deriv.fun_neg]; ring
@[simp] theorem stBoundaryOp2_neg (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp2 (-L) w t z = -stBoundaryOp2 L w t z := by simp [stBoundaryOp2_def]
@[simp] theorem eulerLagrange2ST_neg (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    eulerLagrange2ST (-L) w t z = -eulerLagrange2ST L w t z := by
  simp only [eulerLagrange2ST_def, stPartialVal_neg, stPartialT_neg, stPartialZ1_neg,
    stPartialZ2_neg]
  rw [deriv.fun_neg, deriv.fun_neg, iteratedDeriv_fun_neg]; ring

@[simp] theorem stBoundaryOp1_smul (c : ℝ) (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp1 (c • L) w t z = c * stBoundaryOp1 L w t z := by
  simp only [stBoundaryOp1_def, stPartialZ1_smul, stPartialZ2_smul]
  rw [deriv_const_mul_field]; ring
@[simp] theorem stBoundaryOp2_smul (c : ℝ) (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp2 (c • L) w t z = c * stBoundaryOp2 L w t z := by simp [stBoundaryOp2_def]
@[simp] theorem eulerLagrange2ST_smul (c : ℝ) (L : JetST2Space → ℝ) (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    eulerLagrange2ST (c • L) w t z = c * eulerLagrange2ST L w t z := by
  simp only [eulerLagrange2ST_def, stPartialVal_smul, stPartialT_smul, stPartialZ1_smul,
    stPartialZ2_smul]
  rw [deriv_const_mul_field, deriv_const_mul_field, iteratedDeriv_const_mul_field]; ring

/-- Eq. (11) form of `eulerLagrange2ST` when `L` does not depend on `w₁`. -/
theorem eulerLagrange2ST_of_indepZ1 {L : JetST2Space → ℝ}
    (h : ∀ t z q qt q₁ q₂, L (t, z, q, qt, q₁, q₂) = L (t, z, q, qt, 0, q₂))
    (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    eulerLagrange2ST L w t z =
      stPartialVal L (jetST2Eval w t z) -
        deriv (fun τ ↦ stPartialT L (jetST2Eval w τ z)) t +
        iteratedDeriv 2 (fun ζ ↦ stPartialZ2 L (jetST2Eval w t ζ)) z := by
  have hz1 : ∀ p : JetST2Space, stPartialZ1 L p = 0 := fun p ↦ by
    have hc : (fun u ↦ L (p.1, p.2.1, p.2.2.1, p.2.2.2.1, u, p.2.2.2.2.2)) =
        fun _ ↦ L (p.1, p.2.1, p.2.2.1, p.2.2.2.1, 0, p.2.2.2.2.2) :=
      funext fun u ↦ h p.1 p.2.1 p.2.2.1 p.2.2.2.1 u p.2.2.2.2.2
    rw [stPartialZ1_def, hc]; simp
  simp [eulerLagrange2ST_def, hz1]

/-- Second-order Leibniz rule for `iteratedDeriv 2` of a scalar product `f * g`. -/
theorem iteratedDeriv_two_mul {f g : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    iteratedDeriv 2 (fun ζ ↦ f ζ * g ζ) z =
      f z * iteratedDeriv 2 g z + 2 * deriv f z * deriv g z + iteratedDeriv 2 f z * g z := by
  change iteratedDeriv 2 (f * g) z = _
  rw [iteratedDeriv_mul hf hg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

/-- Expansion of `stBoundaryOp2` for the piezo-actuated Euler-Bernoulli beam Lagrangian. -/
theorem stBoundaryOp2_beamLagrangian (κ Θ Γ : ℝ → ℝ) (Δ_p : ℝ) (u : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (t z : ℝ) :
    stBoundaryOp2
      (fun p ↦ (1 / 2 : ℝ) * κ p.2.1 * p.2.2.2.1 ^ 2 -
        (1 / 2 : ℝ) * Θ p.2.1 * p.2.2.2.2.2 ^ 2 -
        2 * Γ p.2.1 * Δ_p * p.2.2.2.2.2 * u p.1) w t z =
      -(Θ z * iteratedDeriv 2 (w t) z + 2 * Δ_p * u t * Γ z) := by
  rw [stBoundaryOp2_def, stPartialZ2_def]
  set c0 := (1 / 2 : ℝ) * κ z * (jetST2Eval w t z).2.2.2.1 ^ 2
  set y := (jetST2Eval w t z).2.2.2.2.2
  have hd : HasDerivAt (fun v ↦ c0 - (1 / 2 : ℝ) * Θ z * v ^ 2 - 2 * Γ z * Δ_p * v * u t)
      (-(Θ z * y + 2 * Δ_p * u t * Γ z)) y := by
    have h1 := ((hasDerivAt_pow 2 y).const_mul ((1 / 2 : ℝ) * Θ z)).const_sub c0
    have h2 := ((hasDerivAt_id y).const_mul (2 * Γ z * Δ_p)).mul_const (u t)
    exact (h1.sub h2).congr_deriv (by ring)
  simpa [c0, y] using hd.deriv

/-- Expansion of `stBoundaryOp1` for the piezo-actuated Euler-Bernoulli beam Lagrangian. -/
theorem stBoundaryOp1_beamLagrangian {κ Θ Γ : ℝ → ℝ} {Δ_p : ℝ} {u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hΘ : DifferentiableAt ℝ Θ z) (hΓ : DifferentiableAt ℝ Γ z)
    (hw : ContDiffAt ℝ 3 (w t) z) :
    stBoundaryOp1
      (fun p ↦ (1 / 2 : ℝ) * κ p.2.1 * p.2.2.2.1 ^ 2 -
        (1 / 2 : ℝ) * Θ p.2.1 * p.2.2.2.2.2 ^ 2 -
        2 * Γ p.2.1 * Δ_p * p.2.2.2.2.2 * u p.1) w t z =
      deriv Θ z * iteratedDeriv 2 (w t) z + Θ z * iteratedDeriv 3 (w t) z +
        2 * Δ_p * u t * deriv Γ z := by
  let L : JetST2Space → ℝ := fun p ↦
    (1 / 2 : ℝ) * κ p.2.1 * p.2.2.2.1 ^ 2 -
      (1 / 2 : ℝ) * Θ p.2.1 * p.2.2.2.2.2 ^ 2 -
      2 * Γ p.2.1 * Δ_p * p.2.2.2.2.2 * u p.1
  have hz1 : stPartialZ1 L (jetST2Eval w t z) = 0 := by simp [stPartialZ1_def, L]
  have hz2_fun : (fun ζ ↦ stPartialZ2 L (jetST2Eval w t ζ)) =
      fun ζ ↦ -(Θ ζ * iteratedDeriv 2 (w t) ζ + 2 * Δ_p * u t * Γ ζ) :=
    funext fun ζ ↦ stBoundaryOp2_beamLagrangian κ Θ Γ Δ_p u w t ζ
  have hw2_cd : ContDiffAt ℝ 1 (iteratedDeriv 2 (w t)) z :=
    contDiffAt_iteratedDeriv2 (k := 1)
      (by simpa only [show (1 + 2 : ℕ∞ω) = 3 by norm_num] using hw)
  have hd : HasDerivAt (fun ζ ↦ -(Θ ζ * iteratedDeriv 2 (w t) ζ + 2 * Δ_p * u t * Γ ζ))
      (-(deriv Θ z * iteratedDeriv 2 (w t) z + Θ z * iteratedDeriv 3 (w t) z +
        2 * Δ_p * u t * deriv Γ z)) z := by
    have hm := (hΘ.hasDerivAt.mul (hw2_cd.differentiableAt one_ne_zero).hasDerivAt).add
      (hΓ.hasDerivAt.const_mul (2 * Δ_p * u t))
    have h3 : deriv (iteratedDeriv 2 (w t)) z = iteratedDeriv 3 (w t) z :=
      (congrFun (iteratedDeriv_succ (n := 2) (f := w t)) z).symm
    refine hm.neg.congr_deriv ?_
    rw [h3]
  rw [stBoundaryOp1_def, hz1, hz2_fun, hd.deriv]
  ring

/-- Expansion of `eulerLagrange2ST` for the piezo-actuated Euler-Bernoulli beam Lagrangian density
`L = ½ κ(z) w_t^2 - ½ Θ(z) w_{11}^2 - 2 Γ(z) Δ_p w_{11} u(t)` (Eq. (13)). -/
theorem eulerLagrange2ST_beamLagrangian {κ Θ Γ : ℝ → ℝ} {Δ_p : ℝ} {u : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {t z : ℝ} (hΘ : ContDiffAt ℝ 2 Θ z) (hΓ : ContDiffAt ℝ 2 Γ z)
    (hw : ContDiffAt ℝ 4 (w t) z) :
    eulerLagrange2ST
      (fun p ↦ (1 / 2 : ℝ) * κ p.2.1 * p.2.2.2.1 ^ 2 -
        (1 / 2 : ℝ) * Θ p.2.1 * p.2.2.2.2.2 ^ 2 -
        2 * Γ p.2.1 * Δ_p * p.2.2.2.2.2 * u p.1) w t z =
      -(κ z * iteratedDeriv 2 (fun τ ↦ w τ z) t + Θ z * iteratedDeriv 4 (w t) z +
        2 * deriv Θ z * iteratedDeriv 3 (w t) z + iteratedDeriv 2 Θ z * iteratedDeriv 2 (w t) z +
        2 * Δ_p * u t * iteratedDeriv 2 Γ z) := by
  let L : JetST2Space → ℝ := fun p ↦
    (1 / 2 : ℝ) * κ p.2.1 * p.2.2.2.1 ^ 2 -
      (1 / 2 : ℝ) * Θ p.2.1 * p.2.2.2.2.2 ^ 2 -
      2 * Γ p.2.1 * Δ_p * p.2.2.2.2.2 * u p.1
  have hind : ∀ t' z' q qt q₁ q₂, L (t', z', q, qt, q₁, q₂) = L (t', z', q, qt, 0, q₂) :=
    fun _ _ _ _ _ _ ↦ rfl
  have hval : stPartialVal L (jetST2Eval w t z) = 0 := by simp [stPartialVal_def, L]
  have hpt : ∀ τ, stPartialT L (jetST2Eval w τ z) = κ z * deriv (fun s ↦ w s z) τ := fun τ ↦ by
    rw [stPartialT_def]
    set c1 := (1 / 2 : ℝ) * Θ z * (jetST2Eval w τ z).2.2.2.2.2 ^ 2 +
      2 * Γ z * Δ_p * (jetST2Eval w τ z).2.2.2.2.2 * u τ
    set y := deriv (fun s ↦ w s z) τ
    have hd : HasDerivAt (fun v ↦ (1 / 2 : ℝ) * κ z * v ^ 2 -
        (1 / 2 : ℝ) * Θ z * (jetST2Eval w τ z).2.2.2.2.2 ^ 2 -
        2 * Γ z * Δ_p * (jetST2Eval w τ z).2.2.2.2.2 * u τ) (κ z * y) y := by
      have h1 := ((hasDerivAt_pow 2 y).const_mul ((1 / 2 : ℝ) * κ z)).sub_const c1
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_deriv (by ring)
      dsimp only [c1]; ring
    simpa [L, y] using hd.deriv
  have hdt : deriv (fun τ ↦ stPartialT L (jetST2Eval w τ z)) t =
      κ z * iteratedDeriv 2 (fun s ↦ w s z) t := by
    simp_rw [hpt, deriv_const_mul_field, iteratedDeriv_two_eq]
  have hz2_fun : (fun ζ ↦ stPartialZ2 L (jetST2Eval w t ζ)) =
      fun ζ ↦ -(Θ ζ * iteratedDeriv 2 (w t) ζ + 2 * Δ_p * u t * Γ ζ) :=
    funext fun ζ ↦ stBoundaryOp2_beamLagrangian κ Θ Γ Δ_p u w t ζ
  have hw2_cd : ContDiffAt ℝ 2 (iteratedDeriv 2 (w t)) z :=
    contDiffAt_iteratedDeriv2 (k := 2)
      (by simpa only [show (2 + 2 : ℕ∞ω) = 4 by norm_num] using hw)
  have hd2_add : iteratedDeriv 2 (fun ζ ↦ stPartialZ2 L (jetST2Eval w t ζ)) z =
      -(iteratedDeriv 2 (fun ζ ↦ Θ ζ * iteratedDeriv 2 (w t) ζ) z +
        2 * Δ_p * u t * iteratedDeriv 2 Γ z) := by
    rw [hz2_fun, iteratedDeriv_fun_neg,
      iteratedDeriv_fun_add (hΘ.mul hw2_cd) (contDiffAt_const.mul hΓ),
      iteratedDeriv_const_mul_field]
  have hd3 : deriv (iteratedDeriv 2 (w t)) z = iteratedDeriv 3 (w t) z :=
    (congrFun (iteratedDeriv_succ (n := 2) (f := w t)) z).symm
  have hd4 : iteratedDeriv 2 (iteratedDeriv 2 (w t)) z = iteratedDeriv 4 (w t) z := by
    rw [iteratedDeriv_two_eq]; simp only [← iteratedDeriv_succ]
  rw [eulerLagrange2ST_of_indepZ1 hind, hval, hdt, hd2_add, iteratedDeriv_two_mul hΘ hw2_cd,
    hd3, hd4]
  ring

end Papers.arxiv_1811_09672
