module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Timothy Johnson, "Low
   Ply Drawings of Trees and 2-Trees", arXiv:1808.03139, https://arxiv.org/abs/1808.03139.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_1808_03139.Defs

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# 1-Ply Fractal Drawings of Bounded-Degree Trees

This module formalizes Section 2 of Goodrich and Johnson, *Low Ply Drawings of Trees and 2-Trees*
(`arXiv:1808.03139`):

- `onePlyRatio` and `onePlyAlphaBound`: the edge-length decay ratio
  `f = sin(π / Δ) / (1 + sin(π / Δ))` and the explicit upper bound on `α` from Theorem 1
  (`main.tex:135-142`).
- `exists_onePly_drawing` (Theorem 1, `main.tex:135-142`): every finite tree `T` with maximum
  degree at most `Δ` admits an injective planar straight-line drawing with `α`-ply number at most
  `1` whenever `α ≤ onePlyAlphaBound Δ`.
- `tendsto_mul_onePlyRatio`, `tendsto_mul_onePlyAlphaBound`, `onePlyAlphaBound_isTheta`, and
  `exists_onePly_drawing_theta` (Corollary 1, `main.tex:144-166`): `Δ * f(Δ) → π`,
  `Δ * onePlyAlphaBound Δ → π`, `onePlyAlphaBound =Θ(1 / Δ)`, and every tree of maximum degree
  `Δ ≥ 2` admits an injective `1`-ply drawing at `α = onePlyAlphaBound Δ > 0`.
-/

public section

namespace Papers.arxiv_1808_03139

open Filter Topology SimpleGraph

section Parameters

/-- The fractal edge-length decay ratio `f(Δ) = sin(π / Δ) / (1 + sin(π / Δ))` from Section 2
(`main.tex:112-113`, `main.tex:137-138`). -/
noncomputable def onePlyRatio (Δ : ℕ) : ℝ :=
  Real.sin (Real.pi / Δ) / (1 + Real.sin (Real.pi / Δ))

/-- The explicit threshold on `α` from Theorem 1 (`main.tex:141`):
`min (f / (1 + f)) (f * √(1 - 2 f cos(2π / Δ) + f²) - f³ / (1 - f))`. -/
noncomputable def onePlyAlphaBound (Δ : ℕ) : ℝ :=
  let f := onePlyRatio Δ
  min (f / (1 + f))
    (f * Real.sqrt (1 - 2 * f * Real.cos (2 * Real.pi / Δ) + f ^ 2) - f ^ 3 / (1 - f))

/-- For `Δ ≥ 2`, `sin(π / Δ)` is strictly positive. -/
theorem sin_pi_div_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < Real.sin (Real.pi / Δ) := by
  have hΔpos : (0 : ℝ) < Δ := by positivity
  have hlt : Real.pi / Δ < Real.pi := by
    rw [div_lt_iff₀ hΔpos]
    have h2 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hΔpos) hlt

/-- For `Δ ≥ 2`, `0 < onePlyRatio Δ`. -/
theorem onePlyRatio_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < onePlyRatio Δ := by
  unfold onePlyRatio
  have hs := sin_pi_div_pos hΔ
  positivity

/-- For `Δ ≥ 2`, `onePlyRatio Δ ≤ 1 / 2`. -/
theorem onePlyRatio_le_half {Δ : ℕ} (hΔ : 2 ≤ Δ) : onePlyRatio Δ ≤ 1 / 2 := by
  unfold onePlyRatio
  have hs0 := sin_pi_div_pos hΔ
  have hs1 : Real.sin (Real.pi / Δ) ≤ 1 := Real.sin_le_one _
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- For `Δ ≥ 2`, `onePlyRatio Δ < 1`. -/
theorem onePlyRatio_lt_one {Δ : ℕ} (hΔ : 2 ≤ Δ) : onePlyRatio Δ < 1 :=
  lt_of_le_of_lt (onePlyRatio_le_half hΔ) (by norm_num)

/-- Exact Condition 2 identity: `f / (1 - f) = sin(π / Δ)` for `Δ ≥ 2`. -/
theorem onePlyRatio_div_one_sub {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    onePlyRatio Δ / (1 - onePlyRatio Δ) = Real.sin (Real.pi / Δ) := by
  unfold onePlyRatio
  have hs := sin_pi_div_pos hΔ
  have h1 : (1 : ℝ) + Real.sin (Real.pi / Δ) ≠ 0 := by linarith
  field_simp [h1]
  ring

/-- For `Δ ≥ 2`, the Theorem 1 bound `onePlyAlphaBound Δ` is strictly positive. -/
theorem onePlyAlphaBound_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < onePlyAlphaBound Δ := by
  unfold onePlyAlphaBound
  dsimp only
  have hfpos : 0 < onePlyRatio Δ := onePlyRatio_pos hΔ
  have hflt : onePlyRatio Δ < 1 := onePlyRatio_lt_one hΔ
  refine lt_min (by positivity) ?_
  by_cases hΔ2 : Δ = 2
  · subst hΔ2
    have hsin : Real.sin (Real.pi / (2 : ℕ)) = 1 := by simp
    have hf : onePlyRatio 2 = 1 / 2 := by
      unfold onePlyRatio
      rw [hsin]
      norm_num
    have hcos : Real.cos (2 * Real.pi / (2 : ℕ)) = -1 := by
      have harg : (2 * Real.pi / (2 : ℕ) : ℝ) = Real.pi := by norm_num
      rw [harg, Real.cos_pi]
    rw [hf, hcos]
    have hsq : Real.sqrt (1 - 2 * (1 / 2) * (-1) + (1 / 2) ^ 2) = 3 / 2 := by
      rw [show (1 - 2 * (1 / 2) * (-1) + (1 / 2) ^ 2 : ℝ) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  · have hΔ3 : 3 ≤ Δ := by omega
    have hsin_lt : Real.sin (Real.pi / Δ) < 1 := by
      have hΔpos : (0 : ℝ) < Δ := by positivity
      have hle : Real.pi / Δ ≤ Real.pi / 3 := by
        rw [div_le_div_iff₀ hΔpos (by norm_num)]
        have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ3
        nlinarith [Real.pi_pos]
      have hlt_half : Real.pi / Δ < Real.pi / 2 :=
        lt_of_le_of_lt hle (by linarith [Real.pi_pos])
      have hmono : Real.sin (Real.pi / Δ) < Real.sin (Real.pi / 2) :=
        Real.strictMonoOn_sin ⟨by linarith [div_pos Real.pi_pos hΔpos, Real.pi_pos],
          le_of_lt hlt_half⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt_half
      simpa [Real.sin_pi_div_two] using hmono
    have hfhalf : onePlyRatio Δ < 1 / 2 := by
      unfold onePlyRatio
      have hs0 := sin_pi_div_pos hΔ
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hrad : (1 - onePlyRatio Δ) ^ 2 ≤
        1 - 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ) + onePlyRatio Δ ^ 2 := by
      have hcos : Real.cos (2 * Real.pi / Δ) ≤ 1 := Real.cos_le_one _
      nlinarith [hfpos]
    have hsqrt : 1 - onePlyRatio Δ ≤
        Real.sqrt (1 - 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ) + onePlyRatio Δ ^ 2) := by
      calc
        1 - onePlyRatio Δ = Real.sqrt ((1 - onePlyRatio Δ) ^ 2) :=
          (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (1 - 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ) + onePlyRatio Δ ^ 2) :=
          Real.sqrt_le_sqrt hrad
    have hstep1 : onePlyRatio Δ * (1 - onePlyRatio Δ) - onePlyRatio Δ ^ 3 / (1 - onePlyRatio Δ) ≤
        onePlyRatio Δ * Real.sqrt
          (1 - 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ) + onePlyRatio Δ ^ 2) -
          onePlyRatio Δ ^ 3 / (1 - onePlyRatio Δ) := by
      nlinarith
    have hpos : 0 < onePlyRatio Δ * (1 - onePlyRatio Δ) -
        onePlyRatio Δ ^ 3 / (1 - onePlyRatio Δ) := by
      have hden : 0 < 1 - onePlyRatio Δ := by linarith
      rw [sub_pos, div_lt_iff₀ hden]
      nlinarith [hfpos, hfhalf]
    exact lt_of_lt_of_le hpos hstep1

end Parameters

section TrigHelpers

private lemma cos_mul_two_pi_div_le {Δ k : ℕ} (hΔ : 2 ≤ Δ) (hk1 : 1 ≤ k) (hk2 : k ≤ Δ - 1) :
    Real.cos (2 * Real.pi * k / Δ) ≤ Real.cos (2 * Real.pi / Δ) := by
  have hΔpos : (0 : ℝ) < Δ := by positivity
  have hθ0 : 0 ≤ 2 * Real.pi / Δ := by positivity
  have hθpi : 2 * Real.pi / Δ ≤ Real.pi := by
    rw [div_le_iff₀ hΔpos]
    have h2 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    nlinarith [Real.pi_pos]
  have hk_ge : 2 * Real.pi / Δ ≤ 2 * Real.pi * k / Δ := by
    refine div_le_div_of_nonneg_right ?_ hΔpos.le
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith [Real.pi_pos]
  have hk_le : 2 * Real.pi * k / Δ ≤ 2 * Real.pi - 2 * Real.pi / Δ := by
    have hle : (k : ℝ) ≤ (Δ : ℝ) - 1 := by
      have : k + 1 ≤ Δ := by omega
      have hcast : (k : ℝ) + 1 ≤ Δ := by exact_mod_cast this
      linarith
    have h1 : 2 * Real.pi * k / Δ ≤ 2 * Real.pi * (Δ - 1) / Δ := by
      refine div_le_div_of_nonneg_right ?_ hΔpos.le
      nlinarith [Real.pi_pos]
    calc
      2 * Real.pi * k / Δ ≤ 2 * Real.pi * (Δ - 1) / Δ := h1
      _ = 2 * Real.pi - 2 * Real.pi / Δ := by field_simp [hΔpos.ne']
  by_cases hlepi : 2 * Real.pi * k / Δ ≤ Real.pi
  · exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθpi⟩ ⟨by linarith, hlepi⟩ hk_ge
  · push Not at hlepi
    have hy_ge : 2 * Real.pi / Δ ≤ 2 * Real.pi - 2 * Real.pi * k / Δ := by linarith
    have hy_le : 2 * Real.pi - 2 * Real.pi * k / Δ ≤ Real.pi := by linarith
    rw [← Real.cos_two_pi_sub]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθpi⟩ ⟨by linarith, hy_le⟩ hy_ge

private lemma sin_mul_pi_div_ge {Δ d : ℕ} (hΔ : 2 ≤ Δ) (hd1 : 1 ≤ d) (hd2 : d ≤ Δ - 1) :
    Real.sin (Real.pi / Δ) ≤ Real.sin (Real.pi * d / Δ) := by
  have hΔpos : (0 : ℝ) < Δ := by positivity
  have hθ0 : 0 ≤ Real.pi / Δ := by positivity
  have hθhalf : Real.pi / Δ ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hΔpos (by norm_num)]
    have h2 : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    nlinarith [Real.pi_pos]
  have hd_ge : Real.pi / Δ ≤ Real.pi * d / Δ := by
    refine div_le_div_of_nonneg_right ?_ hΔpos.le
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    nlinarith [Real.pi_pos]
  have hd_le : Real.pi * d / Δ ≤ Real.pi - Real.pi / Δ := by
    have hle : (d : ℝ) ≤ (Δ : ℝ) - 1 := by
      have : d + 1 ≤ Δ := by omega
      have hcast : (d : ℝ) + 1 ≤ Δ := by exact_mod_cast this
      linarith
    calc
      Real.pi * d / Δ ≤ Real.pi * (Δ - 1) / Δ := by
        refine div_le_div_of_nonneg_right ?_ hΔpos.le
        nlinarith [Real.pi_pos]
      _ = Real.pi - Real.pi / Δ := by field_simp [hΔpos.ne']
  have hneg_le : -(Real.pi / 2) ≤ Real.pi / Δ := by linarith [Real.pi_pos]
  by_cases hhalf : Real.pi * d / Δ ≤ Real.pi / 2
  · exact Real.strictMonoOn_sin.monotoneOn ⟨hneg_le, hθhalf⟩ ⟨by linarith, hhalf⟩ hd_ge
  · push Not at hhalf
    have hy_ge : Real.pi / Δ ≤ Real.pi - Real.pi * d / Δ := by linarith
    have hy_le : Real.pi - Real.pi * d / Δ ≤ Real.pi / 2 := by linarith
    rw [← Real.sin_pi_sub (Real.pi * d / Δ)]
    exact Real.strictMonoOn_sin.monotoneOn ⟨hneg_le, hθhalf⟩ ⟨by linarith, hy_le⟩ hy_ge

private lemma norm_one_sub_mul_exp_I (f θ : ℝ) :
    ‖(1 : ℂ) - (f : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ =
      Real.sqrt (1 - 2 * f * Real.cos θ + f ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  rw [Complex.exp_mul_I]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma norm_exp_I_sub_exp_I (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  have hsq : ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    rw [Complex.sq_norm]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
      Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im]
    have hca := Real.cos_sq_add_sin_sq a
    have hcb := Real.cos_sq_add_sin_sq b
    have hsub := Real.cos_sub a b
    have hhalf : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul ((a - b) / 2)
      have hsc := Real.sin_sq_add_cos_sq ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring] at h2
      linarith
    rw [mul_pow, sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ :=
    norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin ((a - b) / 2)| := by positivity
  nlinarith

private lemma geom_sum_tail {f α : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (hα : α ≤ f / (1 - f))
    (m : ℕ) :
    (∑ i ∈ Finset.range m, f ^ (i + 1)) + α * f ^ m ≤ f / (1 - f) := by
  have h1 : ∑ i ∈ Finset.range m, f ^ (i + 1) = f * (1 - f ^ m) / (1 - f) := by
    have hsum : ∑ i ∈ Finset.range m, f ^ i = (1 - f ^ m) / (1 - f) := by
      rw [geom_sum_eq (ne_of_lt hf1)]
      have hne : f - 1 ≠ 0 := by linarith
      have hne' : 1 - f ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    calc
      ∑ i ∈ Finset.range m, f ^ (i + 1) = ∑ i ∈ Finset.range m, f * f ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      _ = f * ∑ i ∈ Finset.range m, f ^ i := by rw [← Finset.mul_sum]
      _ = f * ((1 - f ^ m) / (1 - f)) := by rw [hsum]
      _ = f * (1 - f ^ m) / (1 - f) := by ring
  have h2 : α * f ^ m ≤ (f / (1 - f)) * f ^ m :=
    mul_le_mul_of_nonneg_right hα (pow_nonneg hf0 m)
  calc
    (∑ i ∈ Finset.range m, f ^ (i + 1)) + α * f ^ m
        ≤ f * (1 - f ^ m) / (1 - f) + (f / (1 - f)) * f ^ m := by linarith [h1, h2]
    _ = f / (1 - f) := by
      have hne : 1 - f ≠ 0 := by linarith
      field_simp [hne]
      ring

end TrigHelpers

section FractalConstruction

variable {V : Type*} [Fintype V]

private noncomputable def treeChildren {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ hT.IsChild r u v)

private lemma mem_treeChildren_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    v ∈ treeChildren hT r u ↔ hT.IsChild r u v := by
  classical
  simp [treeChildren]

private lemma card_treeChildren_root_le {T : SimpleGraph V} (hT : T.IsTree) (r : V) {Δ : ℕ}
    [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) :
    (treeChildren hT r r).card ≤ Δ := by
  have hsub : treeChildren hT r r ⊆ T.neighborFinset r := by
    intro v hv
    exact (mem_neighborFinset T r v).mpr ((mem_treeChildren_iff hT).mp hv).adj
  exact (Finset.card_le_card hsub).trans
    ((card_neighborFinset_eq_degree (G := T) (v := r)).le.trans
      ((T.degree_le_maxDegree r).trans hΔ))

private lemma card_treeChildren_nonroot_le {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : u ≠ r) {Δ : ℕ} [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) :
    (treeChildren hT r u).card ≤ Δ - 1 := by
  classical
  have hpar_mem : hT.treeParent r u ∈ T.neighborFinset u :=
    (mem_neighborFinset T u _).mpr (hT.adj_treeParent hu).symm
  have hpar_not_child : hT.treeParent r u ∉ treeChildren hT r u := by
    rw [mem_treeChildren_iff]
    intro hc
    have h1 := hc.vertexLength_eq
    have h2 := hT.vertexLength_treeParent_add_one hu
    omega
  have hsub : treeChildren hT r u ⊆ (T.neighborFinset u).erase (hT.treeParent r u) := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hveq
      subst hveq
      exact hpar_not_child hv
    · exact (mem_neighborFinset T u v).mpr ((mem_treeChildren_iff hT).mp hv).adj
  have hcard_erase : ((T.neighborFinset u).erase (hT.treeParent r u)).card =
      (T.neighborFinset u).card - 1 :=
    Finset.card_erase_of_mem hpar_mem
  have hdeg : (T.neighborFinset u).card ≤ Δ := by
    rw [card_neighborFinset_eq_degree]
    exact (T.degree_le_maxDegree u).trans hΔ
  have hle := Finset.card_le_card hsub
  omega

private noncomputable def childSlot {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : ℕ := by
  classical
  by_cases h : hT.IsChild r u v
  · let e := (treeChildren hT r u).equivFin
    let idx := (e ⟨v, (mem_treeChildren_iff hT).mpr h⟩).val
    exact if u = r then idx else idx + 1
  · exact 0

private lemma childSlot_lt_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) {Δ : ℕ}
    [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) {v : V} (hv : hT.IsChild r r v) :
    childSlot hT r r v < Δ := by
  classical
  simp only [childSlot, hv, ↓reduceDIte, ↓reduceIte]
  have hlt := ((treeChildren hT r r).equivFin ⟨v, (mem_treeChildren_iff hT).mpr hv⟩).isLt
  exact lt_of_lt_of_le hlt (card_treeChildren_root_le hT r hΔ)

private lemma childSlot_nonroot_bounds {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hu : u ≠ r) {Δ : ℕ} [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) (hv : hT.IsChild r u v) :
    1 ≤ childSlot hT r u v ∧ childSlot hT r u v ≤ Δ - 1 := by
  classical
  simp only [childSlot, hv, ↓reduceDIte, hu, ↓reduceIte]
  have hlt : ((treeChildren hT r u).equivFin ⟨v, (mem_treeChildren_iff hT).mpr hv⟩).val <
      (treeChildren hT r u).card :=
    ((treeChildren hT r u).equivFin ⟨v, (mem_treeChildren_iff hT).mpr hv⟩).isLt
  have hcard := card_treeChildren_nonroot_le hT hu hΔ
  omega

private lemma childSlot_inj {T : SimpleGraph V} (hT : T.IsTree) (r : V) {u v₁ v₂ : V}
    (h₁ : hT.IsChild r u v₁) (h₂ : hT.IsChild r u v₂)
    (heq : childSlot hT r u v₁ = childSlot hT r u v₂) :
    v₁ = v₂ := by
  classical
  simp only [childSlot, h₁, h₂, ↓reduceDIte] at heq
  split_ifs at heq with hur
  · have hfin : (treeChildren hT r u).equivFin ⟨v₁, (mem_treeChildren_iff hT).mpr h₁⟩ =
        (treeChildren hT r u).equivFin ⟨v₂, (mem_treeChildren_iff hT).mpr h₂⟩ :=
      Fin.ext heq
    exact congrArg Subtype.val ((treeChildren hT r u).equivFin.injective hfin)
  · have hval : ((treeChildren hT r u).equivFin ⟨v₁, (mem_treeChildren_iff hT).mpr h₁⟩).val =
        ((treeChildren hT r u).equivFin ⟨v₂, (mem_treeChildren_iff hT).mpr h₂⟩).val := by
      omega
    have hfin := Fin.ext hval
    exact congrArg Subtype.val ((treeChildren hT r u).equivFin.injective hfin)

/-- Complex-plane fractal layout `(pos v, dir v)` for a rooted finite tree `(T, r)` with radial
branching factor `Δ` and geometric edge-length decay ratio `f`. -/
noncomputable def fractalLayout {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (Δ : ℕ) (f : ℝ) : V → ℂ × ℂ :=
  WellFounded.fix (measure (T.vertexLength r)).wf fun v rec ↦ by
    classical
    by_cases hv : v = r
    · exact (0, 1)
    · have hlt : T.vertexLength r (hT.treeParent r v) < T.vertexLength r v := by
        have := hT.vertexLength_treeParent_add_one hv
        omega
      let p := hT.treeParent r v
      let pd := rec p hlt
      let baseDir : ℂ := if p = r then 1 else -pd.2
      let k := childSlot hT r p v
      let dirV : ℂ :=
        baseDir * Complex.exp (((2 * Real.pi * (k : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)
      let posV : ℂ := pd.1 + ((f ^ T.vertexLength r p : ℝ) : ℂ) * dirV
      exact (posV, dirV)

/-- The planar straight-line drawing corresponding to `fractalLayout` via the canonical isometry
`ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fractalDrawing {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (Δ : ℕ) (f : ℝ) (v : V) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (fractalLayout hT r Δ f v).1

private lemma fractalLayout_root {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (Δ : ℕ) (f : ℝ) :
    fractalLayout hT r Δ f r = (0, 1) := by
  classical
  rw [fractalLayout, WellFounded.fix_eq]
  simp

private lemma fractalLayout_child_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ) (f : ℝ)
    {v : V} (hc : hT.IsChild r r v) :
    let dirV : ℂ :=
      Complex.exp (((2 * Real.pi * (childSlot hT r r v : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)
    fractalLayout hT r Δ f v =
      ((fractalLayout hT r Δ f r).1 + ((f ^ T.vertexLength r r : ℝ) : ℂ) * dirV, dirV) := by
  classical
  dsimp only
  have hne : v ≠ r := hc.ne_root
  have hpar : hT.treeParent r v = r := hT.isAncestor_treeParent_of_isChild hc
  conv_lhs => rw [fractalLayout, WellFounded.fix_eq]
  split_ifs with h1
  · exact (hne h1).elim
  · dsimp only
    change ((fractalLayout hT r Δ f (hT.treeParent r v)).1 +
      ((f ^ T.vertexLength r (hT.treeParent r v) : ℝ) : ℂ) *
        ((if hT.treeParent r v = r then 1 else -(fractalLayout hT r Δ f (hT.treeParent r v)).2) *
          Complex.exp (((2 * Real.pi * (childSlot hT r (hT.treeParent r v) v : ℝ) / (Δ : ℝ) : ℝ) :
            ℂ) * Complex.I)),
      (if hT.treeParent r v = r then 1 else -(fractalLayout hT r Δ f (hT.treeParent r v)).2) *
        Complex.exp (((2 * Real.pi * (childSlot hT r (hT.treeParent r v) v : ℝ) / (Δ : ℝ) : ℝ) :
          ℂ) * Complex.I)) = _
    simp only [hpar, ↓reduceIte, one_mul]

private lemma fractalLayout_child_nonroot {T : SimpleGraph V} (hT : T.IsTree) {r p v : V}
    (hp : p ≠ r) (Δ : ℕ) (f : ℝ) (hc : hT.IsChild r p v) :
    let pd := fractalLayout hT r Δ f p
    let dirV : ℂ := -pd.2 *
      Complex.exp (((2 * Real.pi * (childSlot hT r p v : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)
    fractalLayout hT r Δ f v = (pd.1 + ((f ^ T.vertexLength r p : ℝ) : ℂ) * dirV, dirV) := by
  classical
  dsimp only
  have hne : v ≠ r := hc.ne_root
  have hpar : hT.treeParent r v = p := hT.isAncestor_treeParent_of_isChild hc
  conv_lhs => rw [fractalLayout, WellFounded.fix_eq]
  split_ifs with h1
  · exact (hne h1).elim
  · dsimp only
    change ((fractalLayout hT r Δ f (hT.treeParent r v)).1 +
      ((f ^ T.vertexLength r (hT.treeParent r v) : ℝ) : ℂ) *
        ((if hT.treeParent r v = r then 1 else -(fractalLayout hT r Δ f (hT.treeParent r v)).2) *
          Complex.exp (((2 * Real.pi * (childSlot hT r (hT.treeParent r v) v : ℝ) / (Δ : ℝ) : ℝ) :
            ℂ) * Complex.I)),
      (if hT.treeParent r v = r then 1 else -(fractalLayout hT r Δ f (hT.treeParent r v)).2) *
        Complex.exp (((2 * Real.pi * (childSlot hT r (hT.treeParent r v) v : ℝ) / (Δ : ℝ) : ℝ) :
          ℂ) * Complex.I)) = _
    simp only [hpar, hp, ↓reduceIte]

private lemma norm_fractalLayout_snd {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (Δ : ℕ) (f : ℝ) (v : V) :
    ‖(fractalLayout hT r Δ f v).2‖ = 1 := by
  induction hn : T.vertexLength r v generalizing v with
  | zero =>
    have hvr : v = r := (hT.vertexLength_eq_zero_iff).mp hn
    subst hvr
    rw [fractalLayout_root]
    simp
  | succ n ih =>
    have hne : v ≠ r := by
      rintro rfl
      simp [vertexLength_self] at hn
    have hc : hT.IsChild r (hT.treeParent r v) v := hT.isChild_treeParent hne
    have hplen : T.vertexLength r (hT.treeParent r v) = n := by
      have := hT.vertexLength_treeParent_add_one hne
      omega
    have ihp := ih (hT.treeParent r v) hplen
    by_cases hpr : hT.treeParent r v = r
    · have hc' : hT.IsChild r r v := by rwa [hpr] at hc
      rw [fractalLayout_child_root hT r Δ f hc']
      exact Complex.norm_exp_ofReal_mul_I _
    · rw [fractalLayout_child_nonroot hT hpr Δ f hc]
      dsimp only
      rw [norm_mul, norm_neg, ihp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_fractalLayout_child_sub {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (Δ : ℕ) {f : ℝ} (hf0 : 0 ≤ f) {p v : V} (hc : hT.IsChild r p v) :
    ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f p).1‖ = f ^ T.vertexLength r p := by
  have hunit : ‖(fractalLayout hT r Δ f v).2‖ = 1 := norm_fractalLayout_snd hT r Δ f v
  by_cases hpr : p = r
  · rw [hpr] at hc ⊢
    rw [fractalLayout_child_root hT r Δ f hc] at hunit ⊢
    dsimp only at hunit ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hf0 _), hunit, mul_one]
  · rw [fractalLayout_child_nonroot hT hpr Δ f hc] at hunit ⊢
    dsimp only at hunit ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hf0 _), hunit, mul_one]

private lemma dist_fractalDrawing {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (Δ : ℕ) (f : ℝ) (u v : V) :
    dist (fractalDrawing hT r Δ f u) (fractalDrawing hT r Δ f v) =
      ‖(fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1‖ := by
  unfold fractalDrawing
  rw [Complex.orthonormalBasisOneI.repr.isometry.dist_eq, dist_eq_norm]

private lemma maxIncidentEdgeLength_fractalDrawing_root_le {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (Δ : ℕ) {f : ℝ} (hf0 : 0 ≤ f) :
    maxIncidentEdgeLength T (fractalDrawing hT r Δ f) r ≤ 1 := by
  refine maxIncidentEdgeLength_le (by norm_num) ?_
  intro w hw
  have hc : hT.IsChild r r w := ⟨hw, hT.isAncestor_root r w⟩
  rw [dist_fractalDrawing, norm_sub_rev,
    norm_fractalLayout_child_sub hT r Δ hf0 hc, vertexLength_self, pow_zero]

private lemma maxIncidentEdgeLength_fractalDrawing_nonroot_le {T : SimpleGraph V} (hT : T.IsTree)
    {r u : V} (hu : u ≠ r) (Δ : ℕ) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    maxIncidentEdgeLength T (fractalDrawing hT r Δ f) u ≤ f ^ (T.vertexLength r u - 1) := by
  refine maxIncidentEdgeLength_le (pow_nonneg hf0 _) ?_
  intro w hw
  rw [dist_fractalDrawing]
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hw with hchild | hpar
  · rw [norm_sub_rev, norm_fractalLayout_child_sub hT r Δ hf0 hchild]
    have hpos : 1 ≤ T.vertexLength r u := hT.vertexLength_pos_of_ne hu
    exact pow_le_pow_of_le_one hf0 hf1 (by omega)
  · rw [norm_fractalLayout_child_sub hT r Δ hf0 hpar]
    have hlen := hpar.vertexLength_eq
    have hsub : T.vertexLength r u - 1 = T.vertexLength r w := by omega
    rw [hsub]

private lemma descendant_disp_le {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {f : ℝ} (hf0 : 0 ≤ f) {u x : V} (hanc : hT.IsAncestor r u x) :
    ‖(fractalLayout hT r Δ f x).1 - (fractalLayout hT r Δ f u).1‖ ≤
      ∑ i ∈ Finset.range (T.vertexLength r x - T.vertexLength r u),
        f ^ (T.vertexLength r u + i) := by
  induction hm : T.vertexLength r x - T.vertexLength r u generalizing x with
  | zero =>
    have hle : T.vertexLength r u ≤ T.vertexLength r x := hT.vertexLength_le_of_isAncestor hanc
    have hxu : x = u := by
      by_contra hne
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hanc (Ne.symm hne)
      omega
    subst hxu
    simp
  | succ m ih =>
    have hxu : x ≠ u := by
      rintro rfl
      omega
    have hxr : x ≠ r := by
      rintro rfl
      have := (hT.isAncestor_root_iff).mp hanc
      exact hxu this.symm
    have hpar_anc : hT.IsAncestor r u (hT.treeParent r x) := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hanc with h | h
      · exact (hxu h.symm).elim
      · exact h
    have hplen := hT.vertexLength_treeParent_add_one hxr
    have hle : T.vertexLength r u ≤ T.vertexLength r (hT.treeParent r x) :=
      hT.vertexLength_le_of_isAncestor hpar_anc
    have hm' : T.vertexLength r (hT.treeParent r x) - T.vertexLength r u = m := by omega
    have ihp := ih hpar_anc hm'
    have hstep := norm_fractalLayout_child_sub hT r Δ hf0 (hT.isChild_treeParent hxr)
    have htri : ‖(fractalLayout hT r Δ f x).1 - (fractalLayout hT r Δ f u).1‖ ≤
        ‖(fractalLayout hT r Δ f x).1 - (fractalLayout hT r Δ f (hT.treeParent r x)).1‖ +
          ‖(fractalLayout hT r Δ f (hT.treeParent r x)).1 - (fractalLayout hT r Δ f u).1‖ := by
      have heq : (fractalLayout hT r Δ f x).1 - (fractalLayout hT r Δ f u).1 =
          ((fractalLayout hT r Δ f x).1 - (fractalLayout hT r Δ f (hT.treeParent r x)).1) +
            ((fractalLayout hT r Δ f (hT.treeParent r x)).1 - (fractalLayout hT r Δ f u).1) := by
        ring
      rw [heq]
      exact norm_add_le _ _
    rw [Finset.sum_range_succ]
    have hpow : T.vertexLength r (hT.treeParent r x) = T.vertexLength r u + m := by omega
    rw [hpow] at hstep
    linarith

private lemma subtree_disp_add_plyRadius_le {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {f α : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (hα0 : 0 ≤ α) (hα : α ≤ f / (1 - f))
    {c x : V} (hc : c ≠ r) (hanc : hT.IsAncestor r c x) :
    ‖(fractalLayout hT r Δ f x).1 - (fractalLayout hT r Δ f c).1‖ +
      plyRadius T (fractalDrawing hT r Δ f) α x ≤
        f ^ (T.vertexLength r c - 1) * (f / (1 - f)) := by
  have hdisp := descendant_disp_le hT r Δ hf0 hanc
  have hxr : x ≠ r := by
    rintro rfl
    exact hc ((hT.isAncestor_root_iff).mp hanc)
  have hrad_le : plyRadius T (fractalDrawing hT r Δ f) α x ≤ α * f ^ (T.vertexLength r x - 1) :=
    plyRadius_le_mul hα0
      (maxIncidentEdgeLength_fractalDrawing_nonroot_le hT hxr Δ hf0 (le_of_lt hf1))
  set m := T.vertexLength r x - T.vertexLength r c
  have hclen : 1 ≤ T.vertexLength r c := hT.vertexLength_pos_of_ne hc
  have hxlen : T.vertexLength r x - 1 = (T.vertexLength r c - 1) + m := by
    have hle := hT.vertexLength_le_of_isAncestor hanc
    omega
  have hsum_eq : ∑ i ∈ Finset.range m, f ^ (T.vertexLength r c + i) =
      f ^ (T.vertexLength r c - 1) * ∑ i ∈ Finset.range m, f ^ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_add]
    congr 1
    omega
  rw [hxlen, pow_add] at hrad_le
  have hgeom := geom_sum_tail hf0 hf1 hα m
  have hmul := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hf0 (T.vertexLength r c - 1))
  calc
    ‖(fractalLayout hT r Δ f x).1 - (fractalLayout hT r Δ f c).1‖ +
        plyRadius T (fractalDrawing hT r Δ f) α x
      ≤ (∑ i ∈ Finset.range m, f ^ (T.vertexLength r c + i)) +
          α * (f ^ (T.vertexLength r c - 1) * f ^ m) := by linarith
    _ = f ^ (T.vertexLength r c - 1) * ((∑ i ∈ Finset.range m, f ^ (i + 1)) + α * f ^ m) := by
      rw [hsum_eq]; ring
    _ ≤ f ^ (T.vertexLength r c - 1) * (f / (1 - f)) := hmul

private lemma plyRadius_le_div_f {T : SimpleGraph V} (hT : T.IsTree) (r : V) (Δ : ℕ)
    {f α : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) (hα0 : 0 ≤ α) (u : V) :
    plyRadius T (fractalDrawing hT r Δ f) α u ≤ f ^ T.vertexLength r u * (α / f) := by
  by_cases hur : u = r
  · rw [hur]
    have hmax := maxIncidentEdgeLength_fractalDrawing_root_le hT r Δ (le_of_lt hf0)
    have hrad : plyRadius T (fractalDrawing hT r Δ f) α r ≤ α := by
      simpa using plyRadius_le_mul hα0 hmax
    rw [vertexLength_self, pow_zero, one_mul, le_div_iff₀ hf0]
    nlinarith
  · have hmax := maxIncidentEdgeLength_fractalDrawing_nonroot_le hT hur Δ (le_of_lt hf0) hf1
    have hpos : 1 ≤ T.vertexLength r u := hT.vertexLength_pos_of_ne hur
    have hpow : f ^ (T.vertexLength r u - 1) = f ^ T.vertexLength r u / f := by
      rw [eq_div_iff hf0.ne', ← pow_succ, Nat.sub_add_cancel hpos]
    calc
      plyRadius T (fractalDrawing hT r Δ f) α u
          ≤ α * f ^ (T.vertexLength r u - 1) := plyRadius_le_mul hα0 hmax
      _ = α * (f ^ T.vertexLength r u / f) := by rw [hpow]
      _ = f ^ T.vertexLength r u * (α / f) := by ring

private lemma disjoint_plyDisk_of_dist_ge {G : SimpleGraph V}
    {Γ : V → EuclideanSpace ℝ (Fin 2)} {α : ℝ} {u v : V}
    (h : plyRadius G Γ α u + plyRadius G Γ α v ≤ dist (Γ u) (Γ v)) :
    Disjoint (plyDisk G Γ α u) (plyDisk G Γ α v) := by
  rw [Set.disjoint_left]
  intro q hqu hqv
  rw [mem_plyDisk_iff] at hqu hqv
  have htri : dist (Γ u) (Γ v) ≤ dist (Γ u) q + dist q (Γ v) := dist_triangle _ _ _
  rw [dist_comm (Γ u) q] at htri
  linarith

omit [Fintype V] in
private lemma exists_lca {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    ∃ a : V, hT.IsAncestor r a u ∧ hT.IsAncestor r a v ∧
      ∀ b : V, hT.IsAncestor r b u → hT.IsAncestor r b v →
        T.vertexLength r b ≤ T.vertexLength r a := by
  classical
  let common : Finset V := hT.ancestorFinset r u ∩ hT.ancestorFinset r v
  have hne : common.Nonempty := by
    refine ⟨r, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u)
    · exact (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r v)
  obtain ⟨a, ha_mem, ha_max⟩ := common.exists_max_image (T.vertexLength r) hne
  refine ⟨a, ?_, ?_, ?_⟩
  · exact (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).1
  · exact (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp ha_mem).2
  · intro b hbu hbv
    have hb_mem : b ∈ common := Finset.mem_inter.mpr
      ⟨(hT.mem_ancestorFinset_iff).mpr hbu, (hT.mem_ancestorFinset_iff).mpr hbv⟩
    exact ha_max b hb_mem

private lemma disjoint_plyDisk_ancestor {T : SimpleGraph V} (hT : T.IsTree) (r : V) {Δ : ℕ}
    (hΔ2 : 2 ≤ Δ) [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ onePlyAlphaBound Δ) {u v : V} (hanc : hT.IsAncestor r u v) (huv : u ≠ v) :
    Disjoint (plyDisk T (fractalDrawing hT r Δ (onePlyRatio Δ)) α u)
      (plyDisk T (fractalDrawing hT r Δ (onePlyRatio Δ)) α v) := by
  set f := onePlyRatio Δ
  have hfpos : 0 < f := onePlyRatio_pos hΔ2
  have hflt : f < 1 := onePlyRatio_lt_one hΔ2
  have hcond1 : α ≤ f / (1 + f) := le_trans hα (min_le_left _ _)
  have hcond3 : α ≤ f * Real.sqrt (1 - 2 * f * Real.cos (2 * Real.pi / Δ) + f ^ 2) -
      f ^ 3 / (1 - f) := le_trans hα (min_le_right _ _)
  have hα_tail : α ≤ f / (1 - f) :=
    hcond1.trans (div_le_div_of_nonneg_left hfpos.le (by linarith) (by linarith))
  obtain ⟨c, ⟨huc, hvc⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := v)).mp ⟨hanc, huv.symm⟩
  refine disjoint_plyDisk_of_dist_ge ?_
  rw [dist_fractalDrawing]
  by_cases hveqc : v = c
  · -- Condition 1: adjacent vertices
    subst hveqc
    have hdist : ‖(fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1‖ =
        f ^ T.vertexLength r u := by
      rw [norm_sub_rev]
      exact norm_fractalLayout_child_sub hT r Δ hfpos.le huc
    have hru := plyRadius_le_div_f hT r Δ hfpos hflt.le hα0 u
    have hrv : plyRadius T (fractalDrawing hT r Δ f) α v ≤ f ^ T.vertexLength r u * α := by
      have hmax := maxIncidentEdgeLength_fractalDrawing_nonroot_le hT huc.ne_root Δ hfpos.le hflt.le
      have hlen : T.vertexLength r v - 1 = T.vertexLength r u := by
        have := huc.vertexLength_eq
        omega
      rw [hlen] at hmax
      have := plyRadius_le_mul hα0 hmax
      linarith
    have h1 : α / f + α ≤ 1 := by
      have h1' : α * (1 + f) ≤ f := (le_div_iff₀ (by linarith)).mp hcond1
      rw [div_add' _ _ _ hfpos.ne', div_le_one hfpos]
      linarith
    rw [hdist]
    calc
      plyRadius T (fractalDrawing hT r Δ f) α u + plyRadius T (fractalDrawing hT r Δ f) α v
          ≤ f ^ T.vertexLength r u * (α / f) + f ^ T.vertexLength r u * α := by linarith
      _ = f ^ T.vertexLength r u * (α / f + α) := by ring
      _ ≤ f ^ T.vertexLength r u * 1 :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hfpos.le _)
      _ = f ^ T.vertexLength r u := mul_one _
  · -- Condition 3: v is a descendant of u at depth >= 2
    obtain ⟨w, ⟨hcw, hvw⟩, -⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := c) (v := v)).mp ⟨hvc, hveqc⟩
    have hcr : c ≠ r := huc.ne_root
    have hwr : w ≠ r := hcw.ne_root
    set k := childSlot hT r c w
    have hk_bounds := childSlot_nonroot_bounds hT hcr hΔ hcw
    have hclen : T.vertexLength r c = T.vertexLength r u + 1 := huc.vertexLength_eq
    have hwlen : T.vertexLength r w - 1 = T.vertexLength r c := by
      have := hcw.vertexLength_eq
      omega
    have hc1 : (fractalLayout hT r Δ f c).1 - (fractalLayout hT r Δ f u).1 =
        ((f ^ T.vertexLength r u : ℝ) : ℂ) * (fractalLayout hT r Δ f c).2 := by
      by_cases hur : u = r
      · rw [hur] at huc ⊢
        rw [fractalLayout_child_root hT r Δ f huc]
        dsimp only
        ring
      · rw [fractalLayout_child_nonroot hT hur Δ f huc]
        dsimp only
        ring
    have hw1 : (fractalLayout hT r Δ f w).1 - (fractalLayout hT r Δ f c).1 =
        ((f ^ T.vertexLength r c : ℝ) : ℂ) *
          (-(fractalLayout hT r Δ f c).2 *
            Complex.exp (((2 * Real.pi * (k : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      rw [fractalLayout_child_nonroot hT hcr Δ f hcw]
      dsimp only
      ring
    have hwu_diff : (fractalLayout hT r Δ f w).1 - (fractalLayout hT r Δ f u).1 =
        ((f ^ T.vertexLength r u : ℝ) : ℂ) * (fractalLayout hT r Δ f c).2 *
          (1 - (f : ℂ) *
            Complex.exp (((2 * Real.pi * (k : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      calc
        (fractalLayout hT r Δ f w).1 - (fractalLayout hT r Δ f u).1
            = ((fractalLayout hT r Δ f c).1 - (fractalLayout hT r Δ f u).1) +
                ((fractalLayout hT r Δ f w).1 - (fractalLayout hT r Δ f c).1) := by ring
        _ = ((f ^ T.vertexLength r u : ℝ) : ℂ) * (fractalLayout hT r Δ f c).2 +
              ((f ^ (T.vertexLength r u + 1) : ℝ) : ℂ) *
                (-(fractalLayout hT r Δ f c).2 *
                  Complex.exp (((2 * Real.pi * (k : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)) := by
          rw [hc1, hw1, hclen]
        _ = ((f ^ T.vertexLength r u : ℝ) : ℂ) * (fractalLayout hT r Δ f c).2 *
              (1 - (f : ℂ) *
                Complex.exp (((2 * Real.pi * (k : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)) := by
          rw [pow_succ, Complex.ofReal_mul]
          ring
    have hwu_norm : f ^ T.vertexLength r u *
        Real.sqrt (1 - 2 * f * Real.cos (2 * Real.pi / Δ) + f ^ 2) ≤
        ‖(fractalLayout hT r Δ f w).1 - (fractalLayout hT r Δ f u).1‖ := by
      rw [hwu_diff, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hfpos.le _),
        norm_fractalLayout_snd hT r Δ f c, mul_one, norm_one_sub_mul_exp_I]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (pow_nonneg hfpos.le _)
      have hcos := cos_mul_two_pi_div_le hΔ2 hk_bounds.1 hk_bounds.2
      nlinarith [hfpos]
    have hsub_v := subtree_disp_add_plyRadius_le hT r Δ hfpos.le hflt hα0 hα_tail hwr hvw
    rw [hwlen, hclen, pow_succ] at hsub_v
    have hru := plyRadius_le_div_f hT r Δ hfpos hflt.le hα0 u
    have h3 : α / f + f ^ 2 / (1 - f) ≤
        Real.sqrt (1 - 2 * f * Real.cos (2 * Real.pi / Δ) + f ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right hcond3 hfpos.le
      have heq1 : (f * Real.sqrt (1 - 2 * f * Real.cos (2 * Real.pi / Δ) + f ^ 2) -
          f ^ 3 / (1 - f)) / f =
          Real.sqrt (1 - 2 * f * Real.cos (2 * Real.pi / Δ) + f ^ 2) - f ^ 2 / (1 - f) := by
        have h1 : 1 - f ≠ 0 := by linarith
        field_simp [hfpos.ne', h1]
      rw [heq1] at hdiv
      linarith
    have htri : ‖(fractalLayout hT r Δ f w).1 - (fractalLayout hT r Δ f u).1‖ ≤
        ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f u).1‖ +
          ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f w).1‖ := by
      have heq : (fractalLayout hT r Δ f w).1 - (fractalLayout hT r Δ f u).1 =
          ((fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f u).1) -
            ((fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f w).1) := by ring
      rw [heq]
      exact norm_sub_le _ _
    have hsub_v' : ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f w).1‖ +
        plyRadius T (fractalDrawing hT r Δ f) α v ≤
          f ^ T.vertexLength r u * (f ^ 2 / (1 - f)) := by
      calc
        ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f w).1‖ +
            plyRadius T (fractalDrawing hT r Δ f) α v
          ≤ f ^ T.vertexLength r u * f * (f / (1 - f)) := hsub_v
        _ = f ^ T.vertexLength r u * (f ^ 2 / (1 - f)) := by ring
    rw [norm_sub_rev]
    have hmul3 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hfpos.le (T.vertexLength r u))
    linarith

private lemma sin_abs_diff_ge {Δ k₁ k₂ : ℕ} (hΔ2 : 2 ≤ Δ) (hne : k₁ ≠ k₂)
    (hk1 : k₁ < Δ) (hk2 : k₂ < Δ) :
    Real.sin (Real.pi / Δ) ≤
      |Real.sin ((2 * Real.pi * k₁ / Δ - 2 * Real.pi * k₂ / Δ) / 2)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set d := k₂ - k₁
    have hd1 : 1 ≤ d := by omega
    have hd2 : d ≤ Δ - 1 := by omega
    have hcast : (k₁ : ℝ) - k₂ = -(d : ℝ) := by
      have : k₁ + d = k₂ := by omega
      have h' : (k₁ : ℝ) + d = k₂ := by exact_mod_cast this
      linarith
    have harg : (2 * Real.pi * (k₁ : ℝ) / Δ - 2 * Real.pi * (k₂ : ℝ) / Δ) / 2 =
        -(Real.pi * d / Δ) := by
      have : (2 * Real.pi * (k₁ : ℝ) / Δ - 2 * Real.pi * (k₂ : ℝ) / Δ) / 2 =
          Real.pi * ((k₁ : ℝ) - k₂) / Δ := by ring
      rw [this, hcast]
      ring
    rw [harg, Real.sin_neg, abs_neg]
    have hge := sin_mul_pi_div_ge hΔ2 hd1 hd2
    have hpos := (sin_pi_div_pos hΔ2).le.trans hge
    rwa [abs_of_nonneg hpos]
  · set d := k₁ - k₂
    have hd1 : 1 ≤ d := by omega
    have hd2 : d ≤ Δ - 1 := by omega
    have hcast : (k₁ : ℝ) - k₂ = (d : ℝ) := by
      have : k₂ + d = k₁ := by omega
      have h' : (k₂ : ℝ) + d = k₁ := by exact_mod_cast this
      linarith
    have harg : (2 * Real.pi * (k₁ : ℝ) / Δ - 2 * Real.pi * (k₂ : ℝ) / Δ) / 2 =
        Real.pi * d / Δ := by
      have : (2 * Real.pi * (k₁ : ℝ) / Δ - 2 * Real.pi * (k₂ : ℝ) / Δ) / 2 =
          Real.pi * ((k₁ : ℝ) - k₂) / Δ := by ring
      rw [this, hcast]
    rw [harg]
    have hge := sin_mul_pi_div_ge hΔ2 hd1 hd2
    have hpos := (sin_pi_div_pos hΔ2).le.trans hge
    rwa [abs_of_nonneg hpos]

private lemma disjoint_plyDisk_incomparable {T : SimpleGraph V} (hT : T.IsTree) (r : V) {Δ : ℕ}
    (hΔ2 : 2 ≤ Δ) [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ onePlyAlphaBound Δ) {u v : V}
    (hnuv : ¬hT.IsAncestor r u v) (hnvu : ¬hT.IsAncestor r v u) :
    Disjoint (plyDisk T (fractalDrawing hT r Δ (onePlyRatio Δ)) α u)
      (plyDisk T (fractalDrawing hT r Δ (onePlyRatio Δ)) α v) := by
  set f := onePlyRatio Δ
  have hfpos : 0 < f := onePlyRatio_pos hΔ2
  have hflt : f < 1 := onePlyRatio_lt_one hΔ2
  have hcond1 : α ≤ f / (1 + f) := le_trans hα (min_le_left _ _)
  have hα_tail : α ≤ f / (1 - f) :=
    hcond1.trans (div_le_div_of_nonneg_left hfpos.le (by linarith) (by linarith))
  obtain ⟨a, hau, hav, ha_max⟩ := exists_lca hT r u v
  have hua : u ≠ a := fun h ↦ hnuv (h ▸ hav)
  have hva : v ≠ a := fun h ↦ hnvu (h ▸ hau)
  obtain ⟨c₁, ⟨hac₁, huc₁⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := u)).mp ⟨hau, hua⟩
  obtain ⟨c₂, ⟨hac₂, hvc₂⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := a) (v := v)).mp ⟨hav, hva⟩
  have hcne : c₁ ≠ c₂ := by
    intro hceq
    subst hceq
    have hle := ha_max c₁ huc₁ hvc₂
    have hlen := hac₁.vertexLength_eq
    omega
  set k₁ := childSlot hT r a c₁
  set k₂ := childSlot hT r a c₂
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hcne (childSlot_inj hT r hac₁ hac₂ h)
  have hk_lt : k₁ < Δ ∧ k₂ < Δ := by
    by_cases har : a = r
    · refine ⟨?_, ?_⟩
      · have h1 := childSlot_lt_root hT r hΔ (by rwa [har] at hac₁)
        simpa only [k₁, har] using h1
      · have h2 := childSlot_lt_root hT r hΔ (by rwa [har] at hac₂)
        simpa only [k₂, har] using h2
    · have hb1 := childSlot_nonroot_bounds hT har hΔ hac₁
      have hb2 := childSlot_nonroot_bounds hT har hΔ hac₂
      omega
  have hc_dist : f ^ T.vertexLength r a * (2 * Real.sin (Real.pi / Δ)) ≤
      ‖(fractalLayout hT r Δ f c₁).1 - (fractalLayout hT r Δ f c₂).1‖ := by
    have hdiff_norm : ‖(fractalLayout hT r Δ f c₁).1 - (fractalLayout hT r Δ f c₂).1‖ =
        f ^ T.vertexLength r a *
          ‖Complex.exp (((2 * Real.pi * (k₁ : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((2 * Real.pi * (k₂ : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)‖ := by
      by_cases har : a = r
      · rw [har] at hac₁ hac₂ ⊢
        have hp1 := fractalLayout_child_root hT r Δ f hac₁
        have hp2 := fractalLayout_child_root hT r Δ f hac₂
        have hdiff : (fractalLayout hT r Δ f c₁).1 - (fractalLayout hT r Δ f c₂).1 =
            ((f ^ T.vertexLength r r : ℝ) : ℂ) *
              (Complex.exp (((2 * Real.pi * (childSlot hT r r c₁ : ℝ) / (Δ : ℝ) : ℝ) : ℂ) *
                Complex.I) -
              Complex.exp (((2 * Real.pi * (childSlot hT r r c₂ : ℝ) / (Δ : ℝ) : ℝ) : ℂ) *
                Complex.I)) := by
          rw [hp1, hp2]
          dsimp only
          ring
        rw [hdiff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hfpos.le _)]
        simp only [k₁, k₂, har]
      · have hp1 := fractalLayout_child_nonroot hT har Δ f hac₁
        have hp2 := fractalLayout_child_nonroot hT har Δ f hac₂
        have hdiff : (fractalLayout hT r Δ f c₁).1 - (fractalLayout hT r Δ f c₂).1 =
            ((f ^ T.vertexLength r a : ℝ) : ℂ) * -(fractalLayout hT r Δ f a).2 *
              (Complex.exp (((2 * Real.pi * (k₁ : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I) -
                Complex.exp (((2 * Real.pi * (k₂ : ℝ) / (Δ : ℝ) : ℝ) : ℂ) * Complex.I)) := by
          rw [hp1, hp2]
          dsimp only
          ring
        rw [hdiff, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hfpos.le _), norm_neg,
          norm_fractalLayout_snd hT r Δ f a, mul_one]
    rw [hdiff_norm, norm_exp_I_sub_exp_I]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hfpos.le _)
    have hsin := sin_abs_diff_ge hΔ2 hk_ne hk_lt.1 hk_lt.2
    linarith
  have hsub1 := subtree_disp_add_plyRadius_le hT r Δ hfpos.le hflt hα0 hα_tail hac₁.ne_root huc₁
  have hsub2 := subtree_disp_add_plyRadius_le hT r Δ hfpos.le hflt hα0 hα_tail hac₂.ne_root hvc₂
  have hlen1 : T.vertexLength r c₁ - 1 = T.vertexLength r a := by
    have := hac₁.vertexLength_eq; omega
  have hlen2 : T.vertexLength r c₂ - 1 = T.vertexLength r a := by
    have := hac₂.vertexLength_eq; omega
  rw [hlen1, onePlyRatio_div_one_sub hΔ2] at hsub1
  rw [hlen2, onePlyRatio_div_one_sub hΔ2] at hsub2
  refine disjoint_plyDisk_of_dist_ge ?_
  rw [dist_fractalDrawing]
  have htri : ‖(fractalLayout hT r Δ f c₁).1 - (fractalLayout hT r Δ f c₂).1‖ ≤
      ‖(fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f c₁).1‖ +
        ‖(fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1‖ +
        ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f c₂).1‖ := by
    have heq : (fractalLayout hT r Δ f c₁).1 - (fractalLayout hT r Δ f c₂).1 =
        -((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f c₁).1) +
          ((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1) +
          ((fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f c₂).1) := by ring
    rw [heq]
    calc
      ‖-((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f c₁).1) +
          ((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1) +
          ((fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f c₂).1)‖
        ≤ ‖-((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f c₁).1) +
            ((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1)‖ +
          ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f c₂).1‖ := norm_add_le _ _
      _ ≤ ‖-((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f c₁).1)‖ +
          ‖(fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1‖ +
          ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f c₂).1‖ := by
        linarith [norm_add_le (-((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f c₁).1))
          ((fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1)]
      _ = ‖(fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f c₁).1‖ +
          ‖(fractalLayout hT r Δ f u).1 - (fractalLayout hT r Δ f v).1‖ +
          ‖(fractalLayout hT r Δ f v).1 - (fractalLayout hT r Δ f c₂).1‖ := by rw [norm_neg]
  linarith

private lemma fractalDrawing_plyNumber_le_one {T : SimpleGraph V} (hT : T.IsTree) (r : V) {Δ : ℕ}
    (hΔ2 : 2 ≤ Δ) [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ onePlyAlphaBound Δ) :
    plyNumber T (fractalDrawing hT r Δ (onePlyRatio Δ)) α ≤ 1 := by
  rw [plyNumber_le_one_iff_pairwise_disjoint]
  intro u v huv
  by_cases huv_anc : hT.IsAncestor r u v
  · exact disjoint_plyDisk_ancestor hT r hΔ2 hΔ hα0 hα huv_anc huv
  · by_cases hvu_anc : hT.IsAncestor r v u
    · exact (disjoint_plyDisk_ancestor hT r hΔ2 hΔ hα0 hα hvu_anc huv.symm).symm
    · exact disjoint_plyDisk_incomparable hT r hΔ2 hΔ hα0 hα huv_anc hvu_anc

private lemma fractalDrawing_injective {T : SimpleGraph V} (hT : T.IsTree) (r : V) {Δ : ℕ}
    (hΔ2 : 2 ≤ Δ) [DecidableRel T.Adj] (hΔ : T.maxDegree ≤ Δ) :
    Function.Injective (fractalDrawing hT r Δ (onePlyRatio Δ)) := by
  by_cases hsub : Subsingleton V
  · intro u v _
    exact Subsingleton.elim u v
  · rw [not_subsingleton_iff_nontrivial] at hsub
    set α := onePlyAlphaBound Δ
    have hαpos : 0 < α := onePlyAlphaBound_pos hΔ2
    have hdisj := plyNumber_le_one_iff_pairwise_disjoint.mp
      (fractalDrawing_plyNumber_le_one hT r hΔ2 hΔ hαpos.le le_rfl)
    intro u v heq
    by_contra huv
    have hrad_pos : ∀ w : V, 0 < plyRadius T (fractalDrawing hT r Δ (onePlyRatio Δ)) α w := by
      intro w
      obtain ⟨z, hz⟩ := exists_ne w
      have hne_nil : ¬(hT.uniquePath w z).Nil := Walk.not_nil_of_ne hz.symm
      let nb := (hT.uniquePath w z).snd
      have hadj : T.Adj w nb := (hT.uniquePath w z).adj_snd hne_nil
      have hdist_pos : 0 < dist (fractalDrawing hT r Δ (onePlyRatio Δ) w)
          (fractalDrawing hT r Δ (onePlyRatio Δ) nb) := by
        rw [dist_fractalDrawing]
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hp
        · rw [norm_sub_rev, norm_fractalLayout_child_sub hT r Δ (onePlyRatio_pos hΔ2).le hc]
          exact pow_pos (onePlyRatio_pos hΔ2) _
        · rw [norm_fractalLayout_child_sub hT r Δ (onePlyRatio_pos hΔ2).le hp]
          exact pow_pos (onePlyRatio_pos hΔ2) _
      exact plyRadius_pos_of_dist_pos hαpos hadj hdist_pos
    have hu_mem : fractalDrawing hT r Δ (onePlyRatio Δ) u ∈
        plyDisk T (fractalDrawing hT r Δ (onePlyRatio Δ)) α u := by
      rw [mem_plyDisk_iff, _root_.dist_self]
      exact hrad_pos u
    have hv_mem : fractalDrawing hT r Δ (onePlyRatio Δ) u ∈
        plyDisk T (fractalDrawing hT r Δ (onePlyRatio Δ)) α v := by
      rw [heq, mem_plyDisk_iff, _root_.dist_self]
      exact hrad_pos v
    exact Set.disjoint_left.mp (hdisj huv) hu_mem hv_mem

/-- **Theorem 1** (`main.tex:135-142`): Let `T` be a finite tree with maximum degree at most `Δ`,
and let `f = onePlyRatio Δ = sin(π / Δ) / (1 + sin(π / Δ))`. Whenever
`α ≤ onePlyAlphaBound Δ`, `T` admits an injective planar straight-line drawing with `α`-ply
number at most `1`. -/
theorem exists_onePly_drawing {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {Δ : ℕ} (hΔ : T.maxDegree ≤ Δ) {α : ℝ} (hα : α ≤ onePlyAlphaBound Δ) :
    ∃ Γ : V → EuclideanSpace ℝ (Fin 2), Function.Injective Γ ∧ plyNumber T Γ α ≤ 1 := by
  by_cases hΔ2 : 2 ≤ Δ
  · obtain ⟨r⟩ := hT.connected.nonempty
    refine ⟨fractalDrawing hT r Δ (onePlyRatio Δ), fractalDrawing_injective hT r hΔ2 hΔ, ?_⟩
    exact (plyNumber_mono_alpha T _ hα).trans
      (fractalDrawing_plyNumber_le_one hT r hΔ2 hΔ (onePlyAlphaBound_pos hΔ2).le le_rfl)
  · have hα_nonpos : α ≤ 0 := by
      have hbd0 : onePlyAlphaBound Δ = 0 := by
        have hΔcases : Δ = 0 ∨ Δ = 1 := by omega
        rcases hΔcases with rfl | rfl <;>
          simp [onePlyAlphaBound, onePlyRatio, Real.sin_pi]
      linarith
    classical
    let e := Fintype.equivFin V
    let Γ : V → EuclideanSpace ℝ (Fin 2) := fun v ↦
      WithLp.toLp 2 ![((e v).val : ℝ), 0]
    refine ⟨Γ, ?_, ?_⟩
    · intro u v h
      have h0 : Γ u 0 = Γ v 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      have hval : (e u).val = (e v).val := by
        simpa [Γ] using h0
      exact e.injective (Fin.ext hval)
    · rw [plyNumber_eq_zero_of_nonpos hα_nonpos]
      exact Nat.zero_le 1

end FractalConstruction

section Asymptotics

/-- As `Δ → ∞`, `Δ * onePlyRatio Δ → π` (`main.tex:153`). -/
theorem tendsto_mul_onePlyRatio :
    Tendsto (fun Δ : ℕ ↦ (Δ : ℝ) * onePlyRatio Δ) atTop (𝓝 Real.pi) := by
  have hpi_div : Tendsto (fun Δ : ℕ ↦ Real.pi / (Δ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpi_div_ne : Tendsto (fun Δ : ℕ ↦ Real.pi / (Δ : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hpi_div, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with Δ hΔ
    have hΔpos : (0 : ℝ) < Δ := by positivity
    exact (div_pos Real.pi_pos hΔpos).ne'
  have hsinc : Tendsto (fun Δ : ℕ ↦ Real.sin (Real.pi / Δ) / (Real.pi / Δ)) atTop (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hpi_div_ne
  have hsin0 : Tendsto (fun Δ : ℕ ↦ Real.sin (Real.pi / Δ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sin.tendsto 0).comp hpi_div
    rw [Real.sin_zero] at h
    exact h
  have hlim : Tendsto (fun Δ : ℕ ↦ Real.pi * (Real.sin (Real.pi / Δ) / (Real.pi / Δ)) /
      (1 + Real.sin (Real.pi / Δ))) atTop (𝓝 (Real.pi * 1 / (1 + 0))) :=
    (tendsto_const_nhds.mul hsinc).div (tendsto_const_nhds.add hsin0) (by norm_num)
  rw [mul_one, add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Δ hΔ
  have hΔne : (Δ : ℝ) ≠ 0 := by positivity
  have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold onePlyRatio
  field_simp [hΔne, hpine]

/-- As `Δ → ∞`, `onePlyRatio Δ → 0` (`main.tex:155`). -/
theorem tendsto_onePlyRatio_zero :
    Tendsto onePlyRatio atTop (𝓝 0) := by
  have h1 : Tendsto (fun Δ : ℕ ↦ ((Δ : ℝ) * onePlyRatio Δ) / (Δ : ℝ)) atTop (𝓝 0) :=
    tendsto_mul_onePlyRatio.div_atTop tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Δ hΔ
  have hΔne : (Δ : ℝ) ≠ 0 := by positivity
  field_simp [hΔne]

private lemma min_div_of_pos {a b c : ℝ} (hc : 0 < c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

/-- As `Δ → ∞`, `onePlyAlphaBound Δ / onePlyRatio Δ → 1` (`main.tex:160-165`). -/
theorem tendsto_onePlyAlphaBound_div_ratio :
    Tendsto (fun Δ : ℕ ↦ onePlyAlphaBound Δ / onePlyRatio Δ) atTop (𝓝 1) := by
  have hf0 := tendsto_onePlyRatio_zero
  have hterm1 : Tendsto (fun Δ : ℕ ↦ (1 : ℝ) / (1 + onePlyRatio Δ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hf0) (by norm_num)
    rw [add_zero, div_one] at h
    exact h
  have hcos_mul : Tendsto (fun Δ : ℕ ↦ 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ))
      atTop (𝓝 0) := by
    have hlow : Tendsto (fun Δ : ℕ ↦ -(2 * onePlyRatio Δ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ)).mul hf0).neg
    have hhigh : Tendsto (fun Δ : ℕ ↦ 2 * onePlyRatio Δ) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := (2 : ℝ)).mul hf0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with Δ hΔ
      have hfpos := onePlyRatio_pos hΔ
      have hc := Real.neg_one_le_cos (2 * Real.pi / Δ)
      nlinarith
    · filter_upwards [eventually_ge_atTop 2] with Δ hΔ
      have hfpos := onePlyRatio_pos hΔ
      have hc := Real.cos_le_one (2 * Real.pi / Δ)
      nlinarith
  have hrad : Tendsto (fun Δ : ℕ ↦ 1 - 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ) +
      onePlyRatio Δ ^ 2) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos_mul).add (hf0.pow 2)
    simpa using h
  have hsqrt : Tendsto (fun Δ : ℕ ↦
      Real.sqrt (1 - 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ) + onePlyRatio Δ ^ 2))
      atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hrad
    rw [Real.sqrt_one] at h
    exact h
  have htail : Tendsto (fun Δ : ℕ ↦ onePlyRatio Δ ^ 2 / (1 - onePlyRatio Δ)) atTop (𝓝 0) := by
    have h := (hf0.pow 2).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hf0) (by norm_num)
    rw [zero_pow two_ne_zero, sub_zero, zero_div] at h
    exact h
  have hterm2 : Tendsto (fun Δ : ℕ ↦
      Real.sqrt (1 - 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ) + onePlyRatio Δ ^ 2) -
        onePlyRatio Δ ^ 2 / (1 - onePlyRatio Δ)) atTop (𝓝 1) := by
    have h := hsqrt.sub htail
    simpa using h
  have hmin : Tendsto (fun Δ : ℕ ↦ min ((1 : ℝ) / (1 + onePlyRatio Δ))
      (Real.sqrt (1 - 2 * onePlyRatio Δ * Real.cos (2 * Real.pi / Δ) + onePlyRatio Δ ^ 2) -
        onePlyRatio Δ ^ 2 / (1 - onePlyRatio Δ))) atTop (𝓝 1) := by
    simpa [min_self] using hterm1.min hterm2
  refine hmin.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with Δ hΔ
  have hfpos := onePlyRatio_pos hΔ
  have hflt := onePlyRatio_lt_one hΔ
  unfold onePlyAlphaBound
  dsimp only
  rw [min_div_of_pos hfpos]
  congr 1
  · have h1 : 1 + onePlyRatio Δ ≠ 0 := by linarith
    field_simp [hfpos.ne', h1]
  · have h1 : 1 - onePlyRatio Δ ≠ 0 := by linarith
    field_simp [hfpos.ne', h1]

/-- As `Δ → ∞`, `Δ * onePlyAlphaBound Δ → π`. -/
theorem tendsto_mul_onePlyAlphaBound :
    Tendsto (fun Δ : ℕ ↦ (Δ : ℝ) * onePlyAlphaBound Δ) atTop (𝓝 Real.pi) := by
  have hprod := tendsto_mul_onePlyRatio.mul tendsto_onePlyAlphaBound_div_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with Δ hΔ
  have hfne := (onePlyRatio_pos hΔ).ne'
  field_simp [hfne]

/-- **Corollary 1 (asymptotic rate)** (`main.tex:144-166`): `onePlyAlphaBound Δ = Θ(1 / Δ)`
as `Δ → ∞`. -/
theorem onePlyAlphaBound_isTheta :
    Asymptotics.IsTheta atTop onePlyAlphaBound (fun Δ : ℕ ↦ (1 : ℝ) / Δ) := by
  have hequiv : Asymptotics.IsEquivalent atTop onePlyAlphaBound (fun Δ : ℕ ↦ Real.pi / Δ) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have hdiv := tendsto_mul_onePlyAlphaBound.div_const Real.pi
      rw [div_self Real.pi_pos.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with Δ hΔ
      have hΔne : (Δ : ℝ) ≠ 0 := by positivity
      have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
      simp only [Pi.div_apply]
      field_simp [hΔne, hpine]
    · filter_upwards [eventually_ge_atTop 1] with Δ hΔ
      have hΔpos : (0 : ℝ) < Δ := by positivity
      exact (div_pos Real.pi_pos hΔpos).ne'
  have htheta1 : Asymptotics.IsTheta atTop onePlyAlphaBound (fun Δ : ℕ ↦ Real.pi / Δ) :=
    hequiv.isTheta
  have htheta2 : Asymptotics.IsTheta atTop (fun Δ : ℕ ↦ Real.pi / Δ) (fun Δ : ℕ ↦ (1 : ℝ) / Δ) := by
    refine ⟨Asymptotics.isBigO_iff.mpr ⟨Real.pi, ?_⟩,
      Asymptotics.isBigO_iff.mpr ⟨1 / Real.pi, ?_⟩⟩
    · filter_upwards [eventually_ge_atTop 1] with Δ hΔ
      have hΔpos : (0 : ℝ) < Δ := by positivity
      rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le hΔpos.le),
        Real.norm_of_nonneg (div_nonneg zero_le_one hΔpos.le)]
      ring_nf
      exact le_rfl
    · filter_upwards [eventually_ge_atTop 1] with Δ hΔ
      have hΔpos : (0 : ℝ) < Δ := by positivity
      rw [Real.norm_of_nonneg (div_nonneg zero_le_one hΔpos.le),
        Real.norm_of_nonneg (div_nonneg Real.pi_pos.le hΔpos.le)]
      have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpine, hΔpos.ne']
      exact le_rfl
  exact htheta1.trans htheta2

/-- **Corollary 1** (`main.tex:144-166`): There is a function `α : ℕ → ℝ` with `α = Θ(1 / Δ)`
and `α Δ > 0` for all `Δ ≥ 2` such that every finite tree with maximum degree at most `Δ` has an
injective `α Δ`-ply drawing of ply number at most `1`. -/
theorem exists_onePly_drawing_theta :
    ∃ α : ℕ → ℝ,
      Asymptotics.IsTheta atTop α (fun Δ : ℕ ↦ (1 : ℝ) / Δ) ∧
      (∀ Δ, 2 ≤ Δ → 0 < α Δ) ∧
      (∀ {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → ∀ Δ, T.maxDegree ≤ Δ →
          ∃ Γ : V → EuclideanSpace ℝ (Fin 2), Function.Injective Γ ∧ plyNumber T Γ (α Δ) ≤ 1) :=
  ⟨onePlyAlphaBound, onePlyAlphaBound_isTheta, fun _ hΔ ↦ onePlyAlphaBound_pos hΔ,
    fun _ _ hT _ hΔ ↦ exists_onePly_drawing hT hΔ le_rfl⟩

end Asymptotics

end Papers.arxiv_1808_03139
