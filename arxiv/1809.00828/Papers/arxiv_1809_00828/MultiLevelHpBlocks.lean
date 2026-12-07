module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_00828.MultiLevelHpDefs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level $hp$ Truncated Additive-Schwarz Blocks and Overlap Multiplicity

Formalizes block cardinalities (`(p + 1)^d`), cut-cell linear independence and linear span of the
truncated two-hat pair, uniform `≤ 2^d` overlap multiplicity versus unbounded `2^(d K)` full-block
multiplicity, and the concrete Figure 3 five-element witness (`k = 2, p = 3`).

## Main declarations

- **Block cardinalities**: `card_truncatedBlock1D`, `card_truncatedBlock`.
- **Leaf linear slopes & cut-cell span**: `hatBasis1D_eq_left_slope`,
  `hatBasis1D_eq_right_slope`, `hatBasis1D_leftVertex_eq`, `hatBasis1D_rightVertex_eq`,
  `truncatedLinearPair_endpoint_values`, `linearIndependent_truncatedLinearPair_on_cut`,
  `linearIndependent_truncatedLinearPair_on_leaf`, `affine_span_truncatedLinearPair_on_leaf`,
  `fullBlock1D_linear_span_on_leaf`.
- **Overlap multiplicity bounds**: `leftCoord_injective_on_leaves1D`,
  `rightCoord_injective_on_leaves1D`, `blockMultiplicity1D_truncated_le_two`,
  `blockMultiplicity_truncated_le_pow`, `blockMultiplicity_truncated_threeD_le_eight`,
  `uniformTree`, `uniformTree_def`, `uniformTree_zero`, `uniformTree_succ`,
  `exists_fullBlock_unbounded_multiplicity`.
- **Figure 3 witness**: `fig3Mesh`, `fig3T₁`, `fig3T₂`, `fig3T₃`, `fig3T₄`, `fig3T₅`,
  `fig3_truncatedBlocks_witness`.

## Source correspondence

- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  Section 3.2 (lines 65–87, Figure 3, Table 3).
-/

public section

namespace Papers.arxiv_1809_00828

/-! ### 1. Truncated Block Cardinalities -/

/-- For `1 ≤ p`, every 1D truncated block has cardinality `p + 1`. -/
theorem card_truncatedBlock1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) {p : ℕ} (hp : 1 ≤ p)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    (truncatedBlock1D mesh p hp T).card = p + 1 := by
  rw [truncatedBlock1D_def]
  set vL := leftVertex mesh T; set vR := rightVertex mesh T
  set bubbles : Finset (BasisId1D N₀ p) :=
    (Finset.univ : Finset (Fin (p - 1))).image (BasisId1D.bubble T)
  have hne : BasisId1D.linear (N₀ := N₀) (p := p) vL.1 vL.2 ≠ BasisId1D.linear vR.1 vR.2 := by
    intro h; obtain ⟨h1, h2⟩ := BasisId1D.linear.inj h
    exact leftVertex_ne_rightVertex mesh hT (Prod.ext h1 h2)
  have hnotL : BasisId1D.linear (N₀ := N₀) (p := p) vL.1 vL.2 ∉ bubbles := by simp [bubbles]
  have hnotR : BasisId1D.linear (N₀ := N₀) (p := p) vR.1 vR.2 ∉ bubbles := by simp [bubbles]
  have hcardB : bubbles.card = p - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_fin]
  rw [Finset.card_insert_of_notMem (by simp [hne, hnotL]), Finset.card_insert_of_notMem hnotR,
    hcardB]
  omega

/-- For `1 ≤ p`, every `d`-dimensional truncated block has cardinality `(p + 1) ^ d`. -/
theorem card_truncatedBlock {d N₀ : ℕ} (mesh : MlhpMesh d N₀) {p : ℕ} (hp : 1 ≤ p)
    {T : LeafCell d N₀} (hT : T ∈ leaves mesh) :
    (truncatedBlock mesh p hp T).card = (p + 1) ^ d := by
  rw [leaves_def, Fintype.mem_piFinset] at hT
  rw [truncatedBlock_def, Fintype.card_piFinset]
  have hfac : ∀ k : Fin d, (truncatedBlock1D (mesh k) p hp (T k)).card = p + 1 :=
    fun k ↦ card_truncatedBlock1D (mesh k) hp (hT k)
  simp [hfac]

/-! ### 2. Cut-Cell Linear Independence & Local Affine Span -/

/-- On a leaf cell `T = [a, b]` lying in the right half of hat `(r, v)`, `hatBasis1D r v` is
the affine function `1 + v - 2^r * x`. -/
theorem hatBasis1D_eq_left_slope {N₀ : ℕ} (T : LeafCell1D N₀) {r v : ℕ}
    (hr : r ≤ T.level) (hle : v * 2 ^ (T.level - r) ≤ T.idx)
    (hv2 : T.idx < (v + 1) * 2 ^ (T.level - r)) :
    ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      hatBasis1D r v x = 1 + (v : ℝ) - (2 : ℝ) ^ r * x := by
  intro x hx
  have hpow : (2 : ℝ) ^ T.level = (2 : ℝ) ^ r * (2 : ℝ) ^ (T.level - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hr]
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (T.level - r) := by positivity
  have ha : (v : ℝ) ≤ (2 : ℝ) ^ r * leftCoord T.level T.idx := by
    rw [leftCoord_def, hpow, mul_div_assoc', mul_div_mul_left _ _ h2r.ne', le_div_iff₀ h2d]
    exact_mod_cast hle
  have hb : (2 : ℝ) ^ r * rightCoord T.level T.idx ≤ (v : ℝ) + 1 := by
    rw [rightCoord_def, hpow, mul_div_assoc', mul_div_mul_left _ _ h2r.ne', div_le_iff₀ h2d]
    have hnat : ((T.idx + 1 : ℕ) : ℝ) ≤ ((v + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (T.level - r) := by
      exact_mod_cast hv2
    push_cast at hnat ⊢; linarith
  have h0 : 0 ≤ (2 : ℝ) ^ r * x - (v : ℝ) := by nlinarith [hx.1]
  have h1 : (2 : ℝ) ^ r * x - (v : ℝ) ≤ 1 := by nlinarith [hx.2]
  rw [hatBasis1D_def,
    hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, h1⟩),
    abs_of_nonneg h0]
  ring

/-- On a leaf cell `T = [a, b]` lying in the left half of hat `(r, v)`, `hatBasis1D r v` is
the affine function `1 - v + 2^r * x`. -/
theorem hatBasis1D_eq_right_slope {N₀ : ℕ} (T : LeafCell1D N₀) {r v : ℕ}
    (hr : r ≤ T.level) (hgt : T.idx + 1 ≤ v * 2 ^ (T.level - r))
    (hv1 : v * 2 ^ (T.level - r) < T.idx + 1 + 2 ^ (T.level - r)) :
    ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      hatBasis1D r v x = 1 - (v : ℝ) + (2 : ℝ) ^ r * x := by
  intro x hx
  have hpow : (2 : ℝ) ^ T.level = (2 : ℝ) ^ r * (2 : ℝ) ^ (T.level - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hr]
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (T.level - r) := by positivity
  have hb : (2 : ℝ) ^ r * rightCoord T.level T.idx ≤ (v : ℝ) := by
    rw [rightCoord_def, hpow, mul_div_assoc', mul_div_mul_left _ _ h2r.ne', div_le_iff₀ h2d]
    exact_mod_cast hgt
  have ha : (v : ℝ) - 1 ≤ (2 : ℝ) ^ r * leftCoord T.level T.idx := by
    rw [leftCoord_def, hpow, mul_div_assoc', mul_div_mul_left _ _ h2r.ne', le_div_iff₀ h2d]
    have hnat : (v : ℝ) * (2 : ℝ) ^ (T.level - r) ≤ (T.idx : ℝ) + (2 : ℝ) ^ (T.level - r) := by
      exact_mod_cast (show v * 2 ^ (T.level - r) ≤ T.idx + 2 ^ (T.level - r) by omega)
    linarith
  have h0 : 0 ≤ (v : ℝ) - (2 : ℝ) ^ r * x := by nlinarith [hx.2]
  have h1 : (v : ℝ) - (2 : ℝ) ^ r * x ≤ 1 := by nlinarith [hx.1]
  rw [hatBasis1D_def, ← hat1D_neg, neg_sub,
    hat1D_eq_one_sub_abs_of_abs_le_one (abs_le.mpr ⟨by linarith, h1⟩),
    abs_of_nonneg h0]
  ring

/-- Exact affine formula for the left selected linear hat function on leaf `T = [a, b]`. -/
theorem hatBasis1D_leftVertex_eq {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 x =
        1 - (2 : ℝ) ^ (leftVertex mesh T).1 * (x - leftCoord T.level T.idx) := by
  obtain ⟨hr1, hv1, hcoord, _⟩ := leftVertex_spec mesh hT
  have : 1 ≤ 2 ^ (T.level - (leftVertex mesh T).1) := Nat.one_le_two_pow
  have hlin := hatBasis1D_eq_left_slope T (r := (leftVertex mesh T).1)
    (v := (leftVertex mesh T).2) hr1 (by omega) (by nlinarith)
  intro x hx
  rw [hlin x hx, ← hcoord, leftCoord_def]
  have : (2 : ℝ) ^ (leftVertex mesh T).1 ≠ 0 := by positivity
  field_simp; ring

/-- Exact affine formula for the right selected linear hat function on leaf `T = [a, b]`. -/
theorem hatBasis1D_rightVertex_eq {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 x =
        1 - (2 : ℝ) ^ (rightVertex mesh T).1 * (rightCoord T.level T.idx - x) := by
  obtain ⟨hr2, hv2, hcoord, _⟩ := rightVertex_spec mesh hT
  have : 1 ≤ 2 ^ (T.level - (rightVertex mesh T).1) := Nat.one_le_two_pow
  have hlin := hatBasis1D_eq_right_slope T (r := (rightVertex mesh T).1)
    (v := (rightVertex mesh T).2) hr2 (by omega) (by omega)
  intro x hx
  rw [hlin x hx, ← hcoord, leftCoord_def]
  have : (2 : ℝ) ^ (rightVertex mesh T).1 ≠ 0 := by positivity
  field_simp; ring

/-- Endpoint values and `2 × 2` determinant `1` for the two selected linear hat functions
`(r₁, v₁)` and `(r₂, v₂)` on leaf `T = [a, b]`. -/
theorem truncatedLinearPair_endpoint_values {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 (leftCoord T.level T.idx) = 1 ∧
      hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 (rightCoord T.level T.idx) = 1 ∧
      (0 ≤ hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 (rightCoord T.level T.idx) ∧
        hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 (rightCoord T.level T.idx) < 1) ∧
      (0 ≤ hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 (leftCoord T.level T.idx) ∧
        hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 (leftCoord T.level T.idx) < 1) ∧
      hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 (rightCoord T.level T.idx) *
        hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 (leftCoord T.level T.idx) = 0 ∧
      hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 (leftCoord T.level T.idx) *
        hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 (rightCoord T.level T.idx) -
      hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 (rightCoord T.level T.idx) *
        hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 (leftCoord T.level T.idx) = 1 := by
  obtain ⟨hr1, _, _, _⟩ := leftVertex_spec mesh hT
  obtain ⟨hr2, _, _, _⟩ := rightVertex_spec mesh hT
  set r₁ := (leftVertex mesh T).1; set r₂ := (rightVertex mesh T).1
  set a := leftCoord T.level T.idx; set b := rightCoord T.level T.idx
  have hab : a ≤ b := (leftCoord_lt_rightCoord T.level T.idx).le
  have h1_eq := hatBasis1D_leftVertex_eq mesh hT
  have h2_eq := hatBasis1D_rightVertex_eq mesh hT
  have h1a : hatBasis1D r₁ (leftVertex mesh T).2 a = 1 := by rw [h1_eq a ⟨le_rfl, hab⟩]; ring
  have h2b : hatBasis1D r₂ (rightVertex mesh T).2 b = 1 := by rw [h2_eq b ⟨hab, le_rfl⟩]; ring
  have hba : b - a = 1 / (2 : ℝ) ^ T.level := by
    dsimp only [a, b]; rw [rightCoord_def, leftCoord_def]; push_cast; ring
  have hpow2 : ∀ k ≤ T.level, (2 : ℝ) ^ T.level = (2 : ℝ) ^ k * (2 : ℝ) ^ (T.level - k) :=
    fun k hk ↦ by rw [← pow_add, Nat.add_sub_cancel' hk]
  have h1b_val : hatBasis1D r₁ (leftVertex mesh T).2 b = 1 - 1 / (2 : ℝ) ^ (T.level - r₁) := by
    rw [h1_eq b ⟨hab, le_rfl⟩, hba, hpow2 r₁ hr1]
    have := pow_ne_zero r₁ (two_ne_zero : (2 : ℝ) ≠ 0)
    have := pow_ne_zero (T.level - r₁) (two_ne_zero : (2 : ℝ) ≠ 0); field_simp; ring
  have h2a_val : hatBasis1D r₂ (rightVertex mesh T).2 a = 1 - 1 / (2 : ℝ) ^ (T.level - r₂) := by
    rw [h2_eq a ⟨le_rfl, hab⟩, hba, hpow2 r₂ hr2]
    have := pow_ne_zero r₂ (two_ne_zero : (2 : ℝ) ≠ 0)
    have := pow_ne_zero (T.level - r₂) (two_ne_zero : (2 : ℝ) ≠ 0); field_simp; ring
  have hbd (k : ℕ) : (0 : ℝ) < 1 / (2 : ℝ) ^ k ∧ (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.one_le_two_pow)⟩
  have ⟨h1b_pos, h1b_le⟩ := hbd (T.level - r₁); have ⟨h2a_pos, h2a_le⟩ := hbd (T.level - r₂)
  have hprod : hatBasis1D r₁ (leftVertex mesh T).2 b *
      hatBasis1D r₂ (rightVertex mesh T).2 a = 0 := by
    have hmax := max_leftVertex_rightVertex_level mesh hT
    rcases le_total r₁ r₂ with hle | hle
    · rw [h2a_val, show r₂ = T.level by simpa [r₁, r₂, max_eq_right hle] using hmax,
        Nat.sub_self]; norm_num
    · rw [h1b_val, show r₁ = T.level by simpa [r₁, r₂, max_eq_left hle] using hmax,
        Nat.sub_self]; norm_num
  refine ⟨h1a, h2b, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    hprod, by rw [h1a, h2b, hprod]; norm_num⟩

private theorem linearCombo_truncatedLinearPair_eq {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) (c₁ c₂ : ℝ) :
    ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      c₁ * hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 x +
        c₂ * hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 x =
        ((c₁ + c₂ * hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2
            (leftCoord T.level T.idx)) * (rightCoord T.level T.idx - x) +
          (c₁ * hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2
            (rightCoord T.level T.idx) + c₂) * (x - leftCoord T.level T.idx)) /
          (rightCoord T.level T.idx - leftCoord T.level T.idx) := by
  have hab := leftCoord_lt_rightCoord T.level T.idx
  have hne : rightCoord T.level T.idx - leftCoord T.level T.idx ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h1_eq := hatBasis1D_leftVertex_eq mesh hT
  have h2_eq := hatBasis1D_rightVertex_eq mesh hT
  intro x hx
  rw [h1_eq x hx, h2_eq x hx, h1_eq (rightCoord T.level T.idx) ⟨hab.le, le_rfl⟩,
    h2_eq (leftCoord T.level T.idx) ⟨le_rfl, hab.le⟩]
  field_simp; ring

/-- On any non-degenerate cut sub-interval `[c, d] ⊆ [a, b]` (`c < d`), the two selected
linear hat functions `φ₁` and `φ₂` are linearly independent. -/
theorem linearIndependent_truncatedLinearPair_on_cut {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) {c d : ℝ}
    (hc : leftCoord T.level T.idx ≤ c) (hcd : c < d) (hd : d ≤ rightCoord T.level T.idx) :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      Set.domRestrict (Set.Icc c d)
        (if i = 0 then hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2
          else hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2)) := by
  set a := leftCoord T.level T.idx; set b := rightCoord T.level T.idx
  set φ₁ := hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2
  set φ₂ := hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2
  obtain ⟨_, _, _, _, hprod, _⟩ := truncatedLinearPair_endpoint_values mesh hT
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (leftCoord_lt_rightCoord T.level T.idx).ne'
  rw [Fintype.linearIndependent_iff]; intro g hg
  have eval_pt : ∀ x ∈ Set.Icc c d, g 0 * φ₁ x + g 1 * φ₂ x = 0 := by
    intro x hx; have hx0 := congr_fun hg ⟨x, hx⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_one] at hx0
    simpa [Set.domRestrict_apply, smul_eq_mul, φ₁, φ₂] using hx0
  have huc : (g 0 + g 1 * φ₂ a) * (b - c) + (g 0 * φ₁ b + g 1) * (c - a) = 0 := by
    have h := linearCombo_truncatedLinearPair_eq mesh hT (g 0) (g 1) c ⟨hc, hcd.le.trans hd⟩
    change g 0 * φ₁ c + g 1 * φ₂ c = _ at h; rw [eval_pt c ⟨le_rfl, hcd.le⟩] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right hba_ne
  have hud : (g 0 + g 1 * φ₂ a) * (b - d) + (g 0 * φ₁ b + g 1) * (d - a) = 0 := by
    have h := linearCombo_truncatedLinearPair_eq mesh hT (g 0) (g 1) d ⟨hc.trans hcd.le, hd⟩
    change g 0 * φ₁ d + g 1 * φ₂ d = _ at h; rw [eval_pt d ⟨hcd.le, le_rfl⟩] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right hba_ne
  set u := g 0 + g 1 * φ₂ a; set w := g 0 * φ₁ b + g 1
  have huw : (w - u) * (d - c) = 0 := by linarith
  have hw_eq_u : w = u :=
    sub_eq_zero.mp ((mul_eq_zero.mp huw).resolve_right (sub_ne_zero.mpr hcd.ne'))
  have hu0 : u = 0 :=
    (mul_eq_zero.mp (show u * (b - a) = 0 by rw [hw_eq_u] at huc; linarith)).resolve_right hba_ne
  have hw0 : w = 0 := hw_eq_u.trans hu0
  have hg0 : g 0 = 0 := by
    calc g 0 = u - φ₂ a * w + g 0 * (φ₁ b * φ₂ a) := by simp only [u, w]; ring
      _ = 0 := by rw [hu0, hw0, hprod]; ring
  have hg1 : g 1 = 0 := by
    have : g 0 * φ₁ b + g 1 = 0 := hw0; rw [hg0, zero_mul, zero_add] at this; exact this
  intro i; match i with | ⟨0, _⟩ => exact hg0 | ⟨1, _⟩ => exact hg1

/-- Linear independence of the two selected linear hat functions on the full leaf `[a, b]`. -/
theorem linearIndependent_truncatedLinearPair_on_leaf {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      Set.domRestrict (Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx))
        (if i = 0 then hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2
          else hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2)) :=
  linearIndependent_truncatedLinearPair_on_cut mesh hT le_rfl
    (leftCoord_lt_rightCoord T.level T.idx) le_rfl

/-- Every affine-linear function `x ↦ α₀ + α₁ * x` on `[a, b]` is a unique linear
combination of the two selected linear hat functions `(r₁, v₁)` and `(r₂, v₂)`. -/
theorem affine_span_truncatedLinearPair_on_leaf {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) (α₀ α₁ : ℝ) :
    ∃! c : ℝ × ℝ, ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      c.1 * hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 x +
        c.2 * hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 x = α₀ + α₁ * x := by
  set a := leftCoord T.level T.idx; set b := rightCoord T.level T.idx
  set φ₁ := hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2
  set φ₂ := hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2
  obtain ⟨_, _, _, _, hprod, _⟩ := truncatedLinearPair_endpoint_values mesh hT
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (leftCoord_lt_rightCoord T.level T.idx).ne'
  set ya := α₀ + α₁ * a; set yb := α₀ + α₁ * b
  have hex : ∀ x ∈ Set.Icc a b,
      (ya - φ₂ a * yb) * φ₁ x + (yb - φ₁ b * ya) * φ₂ x = α₀ + α₁ * x := by
    intro x hx; rw [linearCombo_truncatedLinearPair_eq mesh hT _ _ x hx]
    have hu : (ya - φ₂ a * yb) + (yb - φ₁ b * ya) * φ₂ a = ya := by
      rw [show (ya - φ₂ a * yb) + (yb - φ₁ b * ya) * φ₂ a = ya - ya * (φ₁ b * φ₂ a) by ring,
        hprod]; ring
    have hw : (ya - φ₂ a * yb) * φ₁ b + (yb - φ₁ b * ya) = yb := by
      rw [show (ya - φ₂ a * yb) * φ₁ b + (yb - φ₁ b * ya) = yb - yb * (φ₁ b * φ₂ a) by ring,
        hprod]; ring
    change (((ya - φ₂ a * yb) + (yb - φ₁ b * ya) * φ₂ a) * (b - x) +
      ((ya - φ₂ a * yb) * φ₁ b + (yb - φ₁ b * ya)) * (x - a)) / (b - a) = α₀ + α₁ * x
    rw [hu, hw]; dsimp only [ya, yb]; field_simp; ring
  refine ⟨(ya - φ₂ a * yb, yb - φ₁ b * ya), hex, ?_⟩
  rintro ⟨c₁, c₂⟩ hc
  have hli := linearIndependent_truncatedLinearPair_on_leaf mesh hT
  rw [Fintype.linearIndependent_iff] at hli
  let g : Fin 2 → ℝ := fun i ↦ if i.val = 0 then c₁ - (ya - φ₂ a * yb) else c₂ - (yb - φ₁ b * ya)
  have hg : ∑ i : Fin 2, g i • Set.domRestrict (Set.Icc a b) (if i = 0 then φ₁ else φ₂) = 0 := by
    ext ⟨x, hx⟩; have h1 := hc x hx; have h2 := hex x hx
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Pi.add_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply, g,
      Fin.val_zero, ↓reduceIte, Fin.isValue, Fin.succ_zero_eq_one, Fin.val_one, Nat.one_ne_zero]
    change (c₁ - (ya - φ₂ a * yb)) * φ₁ x + (c₂ - (yb - φ₁ b * ya)) * φ₂ x = 0
    linarith
  have h0 := hli g hg 0; have h1 := hli g hg 1
  simp only [g, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, sub_eq_zero] at h0 h1
  exact Prod.ext h0 h1

/-- Every active ancestor hat function in `fullBlock1D mesh p hp T` agrees on `[a, b]`
with a unique linear combination of the two truncated linear hat functions. -/
theorem fullBlock1D_linear_span_on_leaf {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) (hp : 1 ≤ p)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) {r v : ℕ}
    (hmem : BasisId1D.linear r v ∈ fullBlock1D mesh p hp T) :
    ∃! c : ℝ × ℝ, ∀ x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx),
      c.1 * hatBasis1D (leftVertex mesh T).1 (leftVertex mesh T).2 x +
        c.2 * hatBasis1D (rightVertex mesh T).1 (rightVertex mesh T).2 x = hatBasis1D r v x := by
  rw [fullBlock1D_def, Finset.mem_union] at hmem
  rcases hmem with hlin | hbub
  · rw [Finset.mem_image] at hlin
    rcases hlin with ⟨⟨r', v'⟩, hrv, heq⟩
    obtain ⟨hr_eq, hv_eq⟩ := BasisId1D.linear.inj heq; subst hr_eq hv_eq
    obtain ⟨_, hov⟩ := (mem_fullLinearIds1D_iff mesh T r' v').mp hrv
    simp only [overlapsLeaf_def, decide_eq_true_eq] at hov
    rcases hov with ⟨hr, hv1, hv2⟩
    rcases le_or_gt (v' * 2 ^ (T.level - r')) T.idx with hle | hgt
    · have hhat := hatBasis1D_eq_left_slope T hr hle hv2
      obtain ⟨c, hc, hu⟩ :=
        affine_span_truncatedLinearPair_on_leaf mesh hT (1 + (v' : ℝ)) (-(2 : ℝ) ^ r')
      exact ⟨c, fun x hx ↦ (hc x hx).trans (by rw [hhat x hx]; ring),
        fun c' hc' ↦ hu c' fun x hx ↦ (hc' x hx).trans (by rw [hhat x hx]; ring)⟩
    · have hhat := hatBasis1D_eq_right_slope T hr hgt hv1
      obtain ⟨c, hc, hu⟩ :=
        affine_span_truncatedLinearPair_on_leaf mesh hT (1 - (v' : ℝ)) ((2 : ℝ) ^ r')
      exact ⟨c, fun x hx ↦ (hc x hx).trans (by rw [hhat x hx]),
        fun c' hc' ↦ hu c' fun x hx ↦ (hc' x hx).trans (by rw [hhat x hx])⟩
  · simp at hbub

/-! ### 3. Overlap Multiplicity Bounds (`≤ 2^d` vs. Unbounded Full-Block Overlap) -/

private theorem foldl_bin_replicate_false (k acc : ℕ) :
    (List.replicate k false).foldl (fun a (b : Bool) ↦ 2 * a + if b then 1 else 0) acc =
      acc * 2 ^ k := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.foldl_cons, ih]; simp [pow_succ]; ring

private theorem foldl_bin_replicate_true (k acc : ℕ) :
    (List.replicate k true).foldl (fun a (b : Bool) ↦ 2 * a + if b then 1 else 0) acc + 1 =
      (acc + 1) * 2 ^ k := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.foldl_cons]; simp only [↓reduceIte, ih]; ring

private theorem leaf_eq_of_dyadic_eq {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T₁ T₂ : LeafCell1D N₀} (h1 : T₁ ∈ leaves1D mesh) (h2 : T₂ ∈ leaves1D mesh)
    (b : Bool) (hle : T₁.level ≤ T₂.level)
    (hidx : T₂.idx = (T₁.path ++ List.replicate (T₂.level - T₁.level) b).foldl
      (fun a (c : Bool) ↦ 2 * a + if c then 1 else 0) T₁.base.val) : T₁ = T₂ := by
  set k := T₂.level - T₁.level
  let T' : LeafCell1D N₀ := ⟨T₁.base, T₁.path ++ List.replicate k b⟩
  have hlen : T'.level = T₂.level := by
    simp only [T', LeafCell1D.level_mk, List.length_append, List.length_replicate]
    rw [← LeafCell1D.level_def]; omega
  have hidx' : T'.idx = T₂.idx := by rw [LeafCell1D.idx_def]; exact hidx.symm
  have hbase : T₁.base = T₂.base := by
    ext; have hd1 := T'.idx_div; have hd2 := T₂.idx_div
    rw [hlen, hidx', hd2] at hd1; exact hd1.symm
  have hpath : T₂.path = T₁.path ++ List.replicate k b := by
    have hp1 := T'.dyadicPath_idx; have hp2 := T₂.dyadicPath_idx
    rw [hlen, hidx', hp2] at hp1; exact hp1
  rw [mem_leaves1D_iff] at h1 h2; rw [← hbase, hpath] at h2
  have hk0 : List.replicate k b = [] := CellTree1D.isLeafPath_prefix h1 h2
  exact LeafCell1D.ext hbase (by rw [hpath, hk0, List.append_nil])

private theorem mul_pow_eq_of_div_eq (m₁ m₂ ℓ₁ ℓ₂ : ℕ) (hle : ℓ₁ ≤ ℓ₂)
    (heq : (m₁ : ℝ) / (2 : ℝ) ^ ℓ₁ = (m₂ : ℝ) / (2 : ℝ) ^ ℓ₂) : m₁ * 2 ^ (ℓ₂ - ℓ₁) = m₂ := by
  have hreal : (m₁ : ℝ) * (2 : ℝ) ^ (ℓ₂ - ℓ₁) = (m₂ : ℝ) := by
    rw [show (2 : ℝ) ^ ℓ₂ = (2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ (ℓ₂ - ℓ₁) by
      rw [← pow_add, Nat.add_sub_cancel' hle]] at heq
    have : (2 : ℝ) ^ ℓ₁ ≠ 0 := by positivity
    have : (2 : ℝ) ^ (ℓ₂ - ℓ₁) ≠ 0 := by positivity
    field_simp at heq ⊢; linarith
  exact_mod_cast hreal

/-- On a 1D multi-level `hp` mesh, no two distinct active leaves share a left endpoint. -/
theorem leftCoord_injective_on_leaves1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T₁ T₂ : LeafCell1D N₀} (h1 : T₁ ∈ leaves1D mesh) (h2 : T₂ ∈ leaves1D mesh)
    (heq : leftCoord T₁.level T₁.idx = leftCoord T₂.level T₂.idx) : T₁ = T₂ := by
  rw [leftCoord_def, leftCoord_def] at heq
  rcases le_total T₁.level T₂.level with hle | hle
  · have hmul := mul_pow_eq_of_div_eq T₁.idx T₂.idx T₁.level T₂.level hle heq
    refine leaf_eq_of_dyadic_eq mesh h1 h2 false hle ?_
    rw [List.foldl_append, foldl_bin_replicate_false, ← LeafCell1D.idx_def]; exact hmul.symm
  · have hmul := mul_pow_eq_of_div_eq T₂.idx T₁.idx T₂.level T₁.level hle heq.symm
    refine (leaf_eq_of_dyadic_eq mesh h2 h1 false hle ?_).symm
    rw [List.foldl_append, foldl_bin_replicate_false, ← LeafCell1D.idx_def]; exact hmul.symm

/-- On a 1D multi-level `hp` mesh, no two distinct active leaves share a right endpoint. -/
theorem rightCoord_injective_on_leaves1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T₁ T₂ : LeafCell1D N₀} (h1 : T₁ ∈ leaves1D mesh) (h2 : T₂ ∈ leaves1D mesh)
    (heq : rightCoord T₁.level T₁.idx = rightCoord T₂.level T₂.idx) : T₁ = T₂ := by
  rw [rightCoord_def, rightCoord_def] at heq
  rcases le_total T₁.level T₂.level with hle | hle
  · have hmul := mul_pow_eq_of_div_eq (T₁.idx + 1) (T₂.idx + 1)
      T₁.level T₂.level hle (by simpa using heq)
    have hrep := foldl_bin_replicate_true (T₂.level - T₁.level) T₁.idx
    refine leaf_eq_of_dyadic_eq mesh h1 h2 true hle ?_
    rw [List.foldl_append, ← LeafCell1D.idx_def]; omega
  · have hmul := mul_pow_eq_of_div_eq (T₂.idx + 1) (T₁.idx + 1)
      T₂.level T₁.level hle (by simpa using heq.symm)
    have hrep := foldl_bin_replicate_true (T₁.level - T₂.level) T₂.idx
    refine (leaf_eq_of_dyadic_eq mesh h2 h1 true hle ?_).symm
    rw [List.foldl_append, ← LeafCell1D.idx_def]; omega

/-- In 1D, every basis function `φ` belongs to at most `2` truncated Additive-Schwarz blocks. -/
theorem blockMultiplicity1D_truncated_le_two {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) (hp : 1 ≤ p)
    (φ : BasisId1D N₀ p) :
    ((leaves1D mesh).filter fun T ↦ φ ∈ truncatedBlock1D mesh p hp T).card ≤ 2 := by
  cases φ with
  | bubble T₀ deg =>
    have hsub : ((leaves1D mesh).filter
        fun T ↦ BasisId1D.bubble T₀ deg ∈ truncatedBlock1D mesh p hp T) ⊆ {T₀} := by
      intro T hT; rw [Finset.mem_filter] at hT; have hmem := hT.2
      rw [truncatedBlock1D_def] at hmem
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        BasisId1D.bubble.injEq, exists_eq_right, false_or, reduceCtorEq] at hmem
      exact Finset.mem_singleton.mpr hmem
    exact (Finset.card_le_card hsub).trans (by simp)
  | linear r v =>
    set L := (leaves1D mesh).filter fun T ↦ leftVertex mesh T = (r, v)
    set R := (leaves1D mesh).filter fun T ↦ rightVertex mesh T = (r, v)
    have hsub : ((leaves1D mesh).filter
        fun T ↦ BasisId1D.linear r v ∈ truncatedBlock1D mesh p hp T) ⊆ L ∪ R := by
      intro T hT; rw [Finset.mem_filter] at hT; have hmem := hT.2
      rw [truncatedBlock1D_def] at hmem
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        BasisId1D.linear.injEq, reduceCtorEq, exists_false, or_false] at hmem
      rw [Finset.mem_union]
      rcases hmem with h1 | h2
      · left; exact Finset.mem_filter.mpr ⟨hT.1, Prod.ext h1.1.symm h1.2.symm⟩
      · right; exact Finset.mem_filter.mpr ⟨hT.1, Prod.ext h2.1.symm h2.2.symm⟩
    have hL : L.card ≤ 1 := Finset.card_le_one.mpr fun T₁ h1 T₂ h2 ↦ by
      rw [Finset.mem_filter] at h1 h2
      have hc1 := (leftVertex_spec mesh h1.1).2.2.1; have hc2 := (leftVertex_spec mesh h2.1).2.2.1
      rw [h1.2] at hc1; rw [h2.2] at hc2
      exact leftCoord_injective_on_leaves1D mesh h1.1 h2.1 (hc1.symm.trans hc2)
    have hR : R.card ≤ 1 := Finset.card_le_one.mpr fun T₁ h1 T₂ h2 ↦ by
      rw [Finset.mem_filter] at h1 h2
      have hc1 := (rightVertex_spec mesh h1.1).2.2.1; have hc2 := (rightVertex_spec mesh h2.1).2.2.1
      rw [h1.2] at hc1; rw [h2.2] at hc2
      exact rightCoord_injective_on_leaves1D mesh h1.1 h2.1 (hc1.symm.trans hc2)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le L R).trans (by omega))

/-- On Cartesian tensor-product multi-level `hp` grids (`MlhpMesh d N₀`) in `d` dimensions, every
tensor-product basis function `Φ` belongs to at most `2 ^ d` truncated Additive-Schwarz blocks,
independent of refinement depth. (Contrast general locally refined overlay meshes in
`MultiLevelHpOverlay`, where hanging-node compatibility forces `> 2 ^ d` block overlap.) -/
theorem blockMultiplicity_truncated_le_pow {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (hp : 1 ≤ p)
    (Φ : BasisId d N₀ p) :
    ((leaves mesh).filter fun T ↦ Φ ∈ truncatedBlock mesh p hp T).card ≤ 2 ^ d := by
  let S : Fin d → Finset (LeafCell1D N₀) :=
    fun k ↦ (leaves1D (mesh k)).filter fun t ↦ Φ k ∈ truncatedBlock1D (mesh k) p hp t
  have heq : (leaves mesh).filter (fun T ↦ Φ ∈ truncatedBlock mesh p hp T) =
      Fintype.piFinset S := by
    ext T
    simp only [Finset.mem_filter, leaves_def, truncatedBlock_def, Fintype.mem_piFinset, S]
    exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨h1 k, h2 k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩
  rw [heq, Fintype.card_piFinset]
  calc ∏ k : Fin d, (S k).card
      ≤ ∏ _ : Fin d, 2 :=
        Finset.prod_le_prod fun k _ ↦ blockMultiplicity1D_truncated_le_two (mesh k) p hp (Φ k)
    _ = 2 ^ d := by simp

/-- On 3D Cartesian tensor-product multi-level `hp` grids (`MlhpMesh 3 N₀`, Table 3), every
tensor-product basis function belongs to at most `2 ^ 3 = 8` truncated blocks for any refinement
depth. (Does not hold on general locally refined 3D overlay meshes with hanging faces; see
`MultiLevelHpOverlay`.) -/
theorem blockMultiplicity_truncated_threeD_le_eight {N₀ : ℕ} (mesh : MlhpMesh 3 N₀) (p : ℕ)
    (hp : 1 ≤ p) (Φ : BasisId 3 N₀ p) :
    ((leaves mesh).filter fun T ↦ Φ ∈ truncatedBlock mesh p hp T).card ≤ 8 :=
  (blockMultiplicity_truncated_le_pow mesh p hp Φ).trans (by norm_num)

/-- Complete binary refinement tree of uniform depth `K`. -/
def uniformTree : ℕ → CellTree1D
  | 0 => .leaf
  | K + 1 => .node (uniformTree K) (uniformTree K)

/-- Definitional expansion of `uniformTree`. -/
theorem uniformTree_def (K : ℕ) :
    uniformTree K = match K with
      | 0 => .leaf
      | K' + 1 => .node (uniformTree K') (uniformTree K') := by
  cases K <;> rfl

/-- Base case `uniformTree 0 = .leaf`. -/
@[simp] theorem uniformTree_zero : uniformTree 0 = .leaf := by rw [uniformTree_def]

/-- Recursive step `uniformTree (K + 1) = .node (uniformTree K) (uniformTree K)`. -/
@[simp] theorem uniformTree_succ (K : ℕ) :
    uniformTree (K + 1) = .node (uniformTree K) (uniformTree K) := by rw [uniformTree_def]

private theorem card_leafPaths_uniformTree (K : ℕ) : (uniformTree K).leafPaths.length = 2 ^ K := by
  induction K with
  | zero => simp [uniformTree]
  | succ K ih => simp [uniformTree, ih, pow_succ, mul_two]

private theorem nodup_leafPaths (t : CellTree1D) : t.leafPaths.Nodup := by
  induction t with
  | leaf => simp
  | node l r ihl ihr =>
    rw [CellTree1D.leafPaths_node, List.nodup_append]
    refine ⟨ihl.map (fun _ _ h ↦ by cases h; rfl), ihr.map (fun _ _ h ↦ by cases h; rfl), ?_⟩
    intro p hp1 q hp2 heq
    rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hp2 with ⟨_, _, rfl⟩
    cases heq

private theorem level_of_mem_uniformTree {K : ℕ} {p : List Bool}
    (hp : p ∈ (uniformTree K).leafPaths) : p.length = K := by
  induction K generalizing p with
  | zero => rw [uniformTree, CellTree1D.leafPaths_leaf, List.mem_singleton] at hp; rw [hp]; rfl
  | succ K ih =>
    simp only [uniformTree, CellTree1D.leafPaths_node, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> simp [ih hq]

/-- Unbounded full-block overlap multiplicity: for every refinement depth `K`, dimension `d`,
and polynomial degree `p ≥ 1`, there exist a 1D mesh of depth `K` and a `d`D tensor mesh where an
active coarse level-`0` linear hat function belongs to `2 ^ K` (1D) and `(2 ^ K) ^ d` (`d`D)
full blocks. -/
theorem exists_fullBlock_unbounded_multiplicity (d K p : ℕ) (hp : 1 ≤ p) :
    ∃ (mesh1 : MlhpMesh1D 1) (φ : BasisId1D 1 p) (meshD : MlhpMesh d 1) (Φ : BasisId d 1 p),
      (∀ T ∈ leaves1D mesh1, T.level = K) ∧ isActiveVertex mesh1 0 1 = true ∧
      φ = BasisId1D.linear 0 1 ∧
      ((leaves1D mesh1).filter fun T ↦ φ ∈ fullBlock1D mesh1 p hp T).card = 2 ^ K ∧
      ((leaves meshD).filter fun T ↦ Φ ∈ fullBlock meshD p hp T).card = (2 ^ K) ^ d := by
  let mesh1 : MlhpMesh1D 1 := ⟨Nat.one_pos, fun _ ↦ uniformTree K⟩
  let φ : BasisId1D 1 p := .linear 0 1
  let meshD : MlhpMesh d 1 := fun _ ↦ mesh1
  let Φ : BasisId d 1 p := fun _ ↦ φ
  have hcard1 : (leaves1D mesh1).card = 2 ^ K := by
    have hlist : leafList1D mesh1 = (uniformTree K).leafPaths.map fun q ↦ ⟨0, q⟩ := by
      simp [leafList1D_def, mesh1, List.finRange_succ, List.finRange_zero]
    have hnodup : (leafList1D mesh1).Nodup := by
      rw [hlist]; exact (nodup_leafPaths (uniformTree K)).map fun _ _ h ↦ by cases h; rfl
    rw [leaves1D_def, List.toFinset_card_of_nodup hnodup, hlist, List.length_map,
      card_leafPaths_uniformTree]
  have hlev : ∀ T ∈ leaves1D mesh1, T.level = K := by
    intro T hT; rw [mem_leaves1D_iff] at hT; rw [LeafCell1D.level_def]
    exact level_of_mem_uniformTree ((CellTree1D.mem_leafPaths_iff _ _).mpr hT)
  have hact : isActiveVertex mesh1 0 1 = true := by simp
  have hmem1 : ∀ T ∈ leaves1D mesh1, φ ∈ fullBlock1D mesh1 p hp T := by
    intro T _; rw [fullBlock1D_def, Finset.mem_union]; left
    refine Finset.mem_image.mpr ⟨(0, 1), (mem_fullLinearIds1D_iff mesh1 T 0 1).mpr ⟨hact, ?_⟩, rfl⟩
    simp only [overlapsLeaf_def, decide_eq_true_eq, Nat.zero_le, Nat.sub_zero, one_mul, true_and]
    have hlt := T.idx_lt; simp only [one_mul] at hlt; exact ⟨by omega, by omega⟩
  have hmemD : ∀ T ∈ leaves meshD, Φ ∈ fullBlock meshD p hp T := by
    intro T hT; rw [leaves_def, Fintype.mem_piFinset] at hT
    rw [fullBlock_def, Fintype.mem_piFinset]; exact fun k ↦ hmem1 (T k) (hT k)
  exact ⟨mesh1, φ, meshD, Φ, hlev, hact, rfl,
    by rw [Finset.filter_true_of_mem hmem1, hcard1],
    by rw [Finset.filter_true_of_mem hmemD, leaves_def, Fintype.card_piFinset]
       simp [meshD, hcard1]⟩

/-! ### 4. Figure 3 Five-Element Multi-Level `hp` Witness (`k = 2, p = 3`) -/

/-- Five-element 2-level (`k = 2`) 1D mesh from Figure 3. -/
def fig3Mesh : MlhpMesh1D 3 where
  hN₀ := by omega
  trees b := if b.val = 1 then .node (.node .leaf .leaf) .leaf else .leaf
/-- Element `T₁ = [0, 1]` in Figure 3 (level 0, unrefined). -/
def fig3T₁ : LeafCell1D 3 := ⟨0, []⟩
/-- Element `T₂ = [1, 5/4]` in Figure 3 (level 2). -/
def fig3T₂ : LeafCell1D 3 := ⟨1, [false, false]⟩
/-- Element `T₃ = [5/4, 3/2]` in Figure 3 (level 2). -/
def fig3T₃ : LeafCell1D 3 := ⟨1, [false, true]⟩
/-- Element `T₄ = [3/2, 2]` in Figure 3 (level 1). -/
def fig3T₄ : LeafCell1D 3 := ⟨1, [true]⟩
/-- Element `T₅ = [2, 3]` in Figure 3 (level 0, unrefined). -/
def fig3T₅ : LeafCell1D 3 := ⟨2, []⟩

private theorem fig3_leafList :
    leafList1D fig3Mesh = [fig3T₁, fig3T₂, fig3T₃, fig3T₄, fig3T₅] := by
  simp [leafList1D_def, fig3Mesh, fig3T₁, fig3T₂, fig3T₃, fig3T₄, fig3T₅,
    List.finRange_succ, List.finRange_zero]
private theorem fig3_leaves1D :
    leaves1D fig3Mesh = {fig3T₁, fig3T₂, fig3T₃, fig3T₄, fig3T₅} := by
  rw [leaves1D_def, fig3_leafList]; simp
private theorem hasPath_nil (t : CellTree1D) : t.hasPath [] = true := by rw [CellTree1D.hasPath_def]
private theorem hasPath_leaf_cons (b : Bool) (p : List Bool) :
    CellTree1D.leaf.hasPath (b :: p) = false := by rw [CellTree1D.hasPath_def]
private theorem hasPath_node_false (l r : CellTree1D) (p : List Bool) :
    (CellTree1D.node l r).hasPath (false :: p) = l.hasPath p := by rw [CellTree1D.hasPath_def]
private theorem hasPath_node_true (l r : CellTree1D) (p : List Bool) :
    (CellTree1D.node l r).hasPath (true :: p) = r.hasPath p := by rw [CellTree1D.hasPath_def]
private theorem hasCell_fig3 (ℓ j : ℕ) : hasCell fig3Mesh ℓ j =
    if j / 2 ^ ℓ < 3 then
      if j / 2 ^ ℓ = 1 then (CellTree1D.node (.node .leaf .leaf) .leaf).hasPath (dyadicPath ℓ j)
      else CellTree1D.leaf.hasPath (dyadicPath ℓ j)
    else false := by
  rw [hasCell_def]; split_ifs with h <;> simp [fig3Mesh, *]
private theorem fig3_vertices :
    leftVertex fig3Mesh fig3T₁ = (0, 0) ∧ rightVertex fig3Mesh fig3T₁ = (0, 1) ∧
    leftVertex fig3Mesh fig3T₂ = (0, 1) ∧ rightVertex fig3Mesh fig3T₂ = (2, 5) ∧
    leftVertex fig3Mesh fig3T₃ = (2, 5) ∧ rightVertex fig3Mesh fig3T₃ = (1, 3) ∧
    leftVertex fig3Mesh fig3T₄ = (1, 3) ∧ rightVertex fig3Mesh fig3T₄ = (0, 2) ∧
    leftVertex fig3Mesh fig3T₅ = (0, 2) ∧ rightVertex fig3Mesh fig3T₅ = (0, 3) := by
  simp [leftVertex_def, rightVertex_def, LeafCell1D.level_def, LeafCell1D.idx_def, fig3T₁, fig3T₂,
    fig3T₃, fig3T₄, fig3T₅, findActiveAncestor_succ, findActiveAncestor_zero, hasCell_fig3,
    hasPath_nil, hasPath_leaf_cons, hasPath_node_false, hasPath_node_true]

/-- Exact verification of Figure 3 (`k = 2, p = 3`). -/
theorem fig3_truncatedBlocks_witness :
    leaves1D fig3Mesh = {fig3T₁, fig3T₂, fig3T₃, fig3T₄, fig3T₅} ∧
    (leaves1D fig3Mesh).card = 5 ∧
    ((leftVertex fig3Mesh fig3T₁).1 = fig3T₁.level ∧
      (rightVertex fig3Mesh fig3T₁).1 = fig3T₁.level) ∧
    ((leftVertex fig3Mesh fig3T₅).1 = fig3T₅.level ∧
      (rightVertex fig3Mesh fig3T₅).1 = fig3T₅.level) ∧
    ((leftVertex fig3Mesh fig3T₃).1 = fig3T₃.level ∧
      (rightVertex fig3Mesh fig3T₃).1 + 1 = fig3T₃.level ∧
      (rightVertex fig3Mesh fig3T₃).1 = 1) ∧
    ((leftVertex fig3Mesh fig3T₄).1 = fig3T₄.level ∧
      (rightVertex fig3Mesh fig3T₄).1 + 1 = fig3T₄.level) ∧
    ((rightVertex fig3Mesh fig3T₂).1 = fig3T₂.level ∧
      (leftVertex fig3Mesh fig3T₂).1 + 1 < fig3T₂.level ∧
      (leftVertex fig3Mesh fig3T₂).1 = 0) ∧
    (fullBlock1D fig3Mesh 3 (by omega) fig3T₃).card = 6 ∧
    (truncatedBlock1D fig3Mesh 3 (by omega) fig3T₃).card = 4 ∧
    (∀ φ : BasisId1D 3 3,
      ((leaves1D fig3Mesh).filter fun T ↦
        φ ∈ truncatedBlock1D fig3Mesh 3 (by omega) T).card ≤ 2) ∧
    ((leaves1D fig3Mesh).filter fun T ↦
      BasisId1D.linear 1 3 ∈ truncatedBlock1D fig3Mesh 3 (by omega) T).card = 2 ∧
    ((leaves1D fig3Mesh).filter fun T ↦
      BasisId1D.linear 0 1 ∈ fullBlock1D fig3Mesh 3 (by omega) T).card = 4 := by
  obtain ⟨hL1, hR1, hL2, hR2, hL3, hR3, hL4, hR4, hL5, hR5⟩ := fig3_vertices
  have hleaves := fig3_leaves1D
  have hT3 : fig3T₃ ∈ leaves1D fig3Mesh := by rw [hleaves]; simp
  have hcard5 : (leaves1D fig3Mesh).card = 5 := by
    rw [leaves1D_def, fig3_leafList, List.toFinset_card_of_nodup (by
      simp [fig3T₁, fig3T₂, fig3T₃, fig3T₄, fig3T₅, LeafCell1D.ext_iff])]; rfl
  have hfull3_lin : fullLinearIds1D fig3Mesh fig3T₃ = {(0, 1), (0, 2), (1, 3), (2, 5)} := by
    have hlev : fig3T₃.level = 2 := by simp [LeafCell1D.level_def, fig3T₃]
    have hidx : fig3T₃.idx = 5 := by simp [LeafCell1D.idx_def, fig3T₃]
    ext ⟨r, v⟩
    rw [mem_fullLinearIds1D_iff, overlapsLeaf_def, decide_eq_true_eq, hlev, hidx]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hact, hr, hv1, hv2⟩
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · rcases (by omega : v = 1 ∨ v = 2) with rfl | rfl <;> simp
      · rcases (by omega : v = 2 ∨ v = 3) with rfl | rfl
        · simp [hasCell_fig3, hasPath_nil, hasPath_node_false] at hact
        · simp
      · rcases (by omega : v = 5 ∨ v = 6) with rfl | rfl
        · simp
        · simp [hasCell_fig3, hasPath_nil, hasPath_node_false, hasPath_node_true] at hact
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [hasCell_fig3, hasPath_nil, hasPath_node_false, hasPath_node_true]
  have hfull3_card : (fullBlock1D fig3Mesh 3 (by omega) fig3T₃).card = 6 := by
    rw [fullBlock1D_def, hfull3_lin, Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]),
      Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_fin]
    decide
  refine ⟨hleaves, hcard5,
    by rw [hL1, hR1]; simp [LeafCell1D.level_def, fig3T₁],
    by rw [hL5, hR5]; simp [LeafCell1D.level_def, fig3T₅],
    by rw [hL3, hR3]; simp [LeafCell1D.level_def, fig3T₃],
    by rw [hL4, hR4]; simp [LeafCell1D.level_def, fig3T₄],
    by rw [hL2, hR2]; simp [LeafCell1D.level_def, fig3T₂],
    hfull3_card, card_truncatedBlock1D fig3Mesh (by omega) hT3,
    fun φ ↦ blockMultiplicity1D_truncated_le_two fig3Mesh 3 (by omega) φ, ?_, ?_⟩
  · have hfilt : ((leaves1D fig3Mesh).filter fun T ↦
        BasisId1D.linear 1 3 ∈ truncatedBlock1D fig3Mesh 3 (by omega) T) = {fig3T₃, fig3T₄} := by
      rw [hleaves]; simp [Finset.filter_insert, Finset.filter_singleton, truncatedBlock1D_def,
        hL1, hR1, hL2, hR2, hL3, hR3, hL4, hR4, hL5, hR5, BasisId1D.linear.injEq]
    rw [hfilt, Finset.card_pair (by simp [fig3T₃, fig3T₄, LeafCell1D.ext_iff])]
  · have hmem : ∀ T : LeafCell1D 3,
        BasisId1D.linear 0 1 ∈ fullBlock1D fig3Mesh 3 (by omega) T ↔ overlapsLeaf T 0 1 = true := by
      intro T; simp [fullBlock1D_def, mem_fullLinearIds1D_iff]
    rw [hleaves]; simp [Finset.filter_insert, Finset.filter_singleton, hmem, overlapsLeaf_def,
      LeafCell1D.level_def, LeafCell1D.idx_def, fig3T₁, fig3T₂, fig3T₃, fig3T₄, fig3T₅,
      LeafCell1D.ext_iff]

end Papers.arxiv_1809_00828
end
