module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1806_04636.LocalDimension

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Example 3.1: Deranged Cantor Sets and Multifractal Dimensions

Formalization of Example 3.1 from Bilel Selmi, *Multifractal dimensions for projections of
measures* (`arXiv:1806.04636v2`, `main.tex`, lines 682–757), proved
directly under standard Lean axioms without external axioms.

## Source correspondence

- `main.tex:686-710`: `DerangedCantorConfig`, `cantorIntervalBounds`, `cantorIntervalLength`,
  `cantorInterval`, `derangedCantorLevel`, `derangedCantorSet`, nestedness, gap separation,
  compactness, and unique infinite coding (`cantorWord`, `cantorDigit`, `cantorCylinder`,
  `existsUnique_coding_of_mem_derangedCantorSet`).
- `main.tex:728-737` (Baek's Lemma, `[BB, Lemma 1]`): `lower_ball_dim_eq_cylinder_derangedCantor`,
  `upper_ball_dim_eq_cylinder_derangedCantor`.
- `main.tex:742-756` (general `DerangedCantorConfig`): `lowerLocalMultifractalDim_derangedCantor`,
  `upperLocalMultifractalDim_derangedCantor`, `lowerMultifractalHausdorffDim_derangedCantor`,
  `upperMultifractalHausdorffDim_derangedCantor`, `lowerMultifractalPackingDim_derangedCantor`,
  `upperMultifractalPackingDim_derangedCantor`.
- `main.tex:721-727, 742-756` (`c = 1 / 3` specialization): `middleThirdConfig`,
  `cantorIncrement`, `cantorAverage`, `cantorAverage_middleThird_eq_log_div_log`,
  `lowerMultifractalHausdorffDim_middleThird`, `upperMultifractalHausdorffDim_middleThird`,
  `lowerMultifractalPackingDim_middleThird`, `upperMultifractalPackingDim_middleThird`.

## Formalization notes

See `README.md` (`## Formalization Notes`, item 1) regarding the uniform regularity bounds
(`cMin > 0`, `gMin > 0`) in `DerangedCantorConfig` and the separation between general deranged
Cantor sets (`log ν(I_n(x)) / log |I_n(x)|`) and the middle-third `c = 1/3` specialization
(`S_n(x)/n`).
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1806_04636

/-! ### 1. Deranged Cantor Set Construction and Symbolic Coding -/

section DerangedCantorConstruction

/-- Configuration data for a deranged Cantor set construction on `[0, 1]`, specifying left
(`false`) and right (`true`) contraction ratios `ratios w b` with uniform lower contraction bound
`cMin > 0` and uniform relative middle gap bound `gMin > 0`. These uniform regularity hypotheses
match the standing assumptions in `[B11, B1, B12, BB]` (`main.tex:683-684, 728`), without which
`|I_n(x)| → 0` and Baek's lemma (`[BB, Lemma 1]`) need not hold. -/
structure DerangedCantorConfig where
  /-- Left (`false`) and right (`true`) contraction ratios at word `w`. -/
  ratios : List Bool → Bool → ℝ
  /-- Uniform lower bound on contraction ratios. -/
  cMin : ℝ
  /-- Uniform lower bound on the relative length of each deleted middle gap. -/
  gMin : ℝ
  hcMin : 0 < cMin
  hgMin : 0 < gMin
  hratio_ge : ∀ w b, cMin ≤ ratios w b
  hsum_le : ∀ w, ratios w false + ratios w true + gMin ≤ 1

lemma DerangedCantorConfig.ratios_pos (cfg : DerangedCantorConfig) (w : List Bool) (b : Bool) :
    0 < cfg.ratios w b := cfg.hcMin.trans_le (cfg.hratio_ge w b)

lemma DerangedCantorConfig.ratios_le_one_sub_gMin (cfg : DerangedCantorConfig) (w : List Bool)
    (b : Bool) : cfg.ratios w b ≤ 1 - cfg.gMin := by
  have h1 := cfg.hsum_le w; have h2 := cfg.ratios_pos w (!b)
  cases b <;> simp at h2 <;> linarith

lemma DerangedCantorConfig.ratios_lt_one (cfg : DerangedCantorConfig) (w : List Bool) (b : Bool) :
    cfg.ratios w b < 1 := (cfg.ratios_le_one_sub_gMin w b).trans_lt (sub_lt_self 1 cfg.hgMin)

lemma DerangedCantorConfig.cMin_lt_one (cfg : DerangedCantorConfig) : cfg.cMin < 1 :=
  (cfg.hratio_ge [] false).trans_lt (cfg.ratios_lt_one [] false)

lemma DerangedCantorConfig.gMin_lt_one (cfg : DerangedCantorConfig) : cfg.gMin < 1 := by
  linarith [cfg.hsum_le [], cfg.ratios_pos [] false, cfg.ratios_pos [] true]

private lemma cantorFold_fst (cfg : DerangedCantorConfig) (p w : List Bool) (ab : ℝ × ℝ) :
    (w.foldl (fun (st : List Bool × ℝ × ℝ) b ↦ (st.1 ++ [b],
      if b then (st.2.2 - cfg.ratios st.1 true * (st.2.2 - st.2.1), st.2.2)
      else (st.2.1, st.2.1 + cfg.ratios st.1 false * (st.2.2 - st.2.1)))) (p, ab)).1 =
      p ++ w := by
  induction w generalizing p ab with
  | nil => simp
  | cons b ws ih => simpa [List.foldl_cons] using ih (p ++ [b]) _

/-- Endpoints `(a_w, b_w)` of the basic interval `I_w` in the deranged Cantor construction. -/
noncomputable def cantorIntervalBounds (cfg : DerangedCantorConfig) (w : List Bool) : ℝ × ℝ :=
  (w.foldl (fun (st : List Bool × ℝ × ℝ) b ↦ (st.1 ++ [b],
    if b then (st.2.2 - cfg.ratios st.1 true * (st.2.2 - st.2.1), st.2.2)
    else (st.2.1, st.2.1 + cfg.ratios st.1 false * (st.2.2 - st.2.1)))) ([], (0, 1))).2

/-- Definitional unfolding of `cantorIntervalBounds`. -/
theorem cantorIntervalBounds_def (cfg : DerangedCantorConfig) (w : List Bool) :
    cantorIntervalBounds cfg w = (w.foldl (fun (st : List Bool × ℝ × ℝ) b ↦ (st.1 ++ [b],
      if b then (st.2.2 - cfg.ratios st.1 true * (st.2.2 - st.2.1), st.2.2)
      else (st.2.1, st.2.1 + cfg.ratios st.1 false * (st.2.2 - st.2.1)))) ([], (0, 1))).2 := by
  have _ := cfg.hcMin; rfl

@[simp]
theorem cantorIntervalBounds_nil (cfg : DerangedCantorConfig) :
    cantorIntervalBounds cfg [] = (0, 1) := by rfl

private lemma cantorIntervalBounds_append (cfg : DerangedCantorConfig) (w : List Bool) (b : Bool) :
    cantorIntervalBounds cfg (w ++ [b]) = let ab := cantorIntervalBounds cfg w
      if b then (ab.2 - cfg.ratios w true * (ab.2 - ab.1), ab.2)
      else (ab.1, ab.1 + cfg.ratios w false * (ab.2 - ab.1)) := by
  have hfst : (w.foldl (fun (st : List Bool × ℝ × ℝ) c ↦ (st.1 ++ [c],
      if c then (st.2.2 - cfg.ratios st.1 true * (st.2.2 - st.2.1), st.2.2)
      else (st.2.1, st.2.1 + cfg.ratios st.1 false * (st.2.2 - st.2.1)))) ([], (0, 1))).1 = w :=
    by simpa using cantorFold_fst cfg [] w (0, 1)
  cases b <;> simp [cantorIntervalBounds_def, List.foldl_append, hfst]

theorem cantorIntervalBounds_append_false (cfg : DerangedCantorConfig) (w : List Bool) :
    cantorIntervalBounds cfg (w ++ [false]) = ((cantorIntervalBounds cfg w).1,
      (cantorIntervalBounds cfg w).1 + cfg.ratios w false *
        ((cantorIntervalBounds cfg w).2 - (cantorIntervalBounds cfg w).1)) := by
  simp [cantorIntervalBounds_append cfg]

theorem cantorIntervalBounds_append_true (cfg : DerangedCantorConfig) (w : List Bool) :
    cantorIntervalBounds cfg (w ++ [true]) = ((cantorIntervalBounds cfg w).2 -
      cfg.ratios w true * ((cantorIntervalBounds cfg w).2 - (cantorIntervalBounds cfg w).1),
      (cantorIntervalBounds cfg w).2) := by
  simp [cantorIntervalBounds_append cfg]

/-- Length `|I_w| = b_w - a_w` of the basic interval `I_w`. -/
noncomputable def cantorIntervalLength (cfg : DerangedCantorConfig) (w : List Bool) : ℝ :=
  (cantorIntervalBounds cfg w).2 - (cantorIntervalBounds cfg w).1

/-- Definitional unfolding of `cantorIntervalLength`. -/
theorem cantorIntervalLength_def (cfg : DerangedCantorConfig) (w : List Bool) :
    cantorIntervalLength cfg w =
      (cantorIntervalBounds cfg w).2 - (cantorIntervalBounds cfg w).1 := by rfl

@[simp]
theorem cantorIntervalLength_nil (cfg : DerangedCantorConfig) :
    cantorIntervalLength cfg [] = 1 := by simp [cantorIntervalLength_def cfg]

theorem cantorIntervalLength_append (cfg : DerangedCantorConfig) (w : List Bool) (b : Bool) :
    cantorIntervalLength cfg (w ++ [b]) = cfg.ratios w b * cantorIntervalLength cfg w := by
  cases b <;> simp [cantorIntervalLength_def cfg, cantorIntervalBounds_append_false cfg,
    cantorIntervalBounds_append_true cfg]

theorem cantorIntervalLength_pos (cfg : DerangedCantorConfig) (w : List Bool) :
    0 < cantorIntervalLength cfg w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      rw [cantorIntervalLength_append]; exact mul_pos (cfg.ratios_pos w b) ih

theorem cMin_pow_le_cantorIntervalLength (cfg : DerangedCantorConfig) (w : List Bool) :
    cfg.cMin ^ w.length ≤ cantorIntervalLength cfg w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      rw [List.length_append, List.length_singleton, pow_succ', cantorIntervalLength_append]
      exact mul_le_mul (cfg.hratio_ge w b) ih (pow_nonneg cfg.hcMin.le _) (cfg.ratios_pos w b).le

theorem cantorIntervalLength_le_one_sub_gMin_pow (cfg : DerangedCantorConfig) (w : List Bool) :
    cantorIntervalLength cfg w ≤ (1 - cfg.gMin) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      rw [List.length_append, List.length_singleton, pow_succ', cantorIntervalLength_append]
      exact mul_le_mul (cfg.ratios_le_one_sub_gMin w b) ih
        (cantorIntervalLength_pos cfg w).le (sub_nonneg.mpr cfg.gMin_lt_one.le)

theorem cantorIntervalLength_lt_one (cfg : DerangedCantorConfig) {w : List Bool}
    (hw : 0 < w.length) : cantorIntervalLength cfg w < 1 :=
  (cantorIntervalLength_le_one_sub_gMin_pow cfg w).trans_lt
    (pow_lt_one₀ (sub_nonneg.mpr cfg.gMin_lt_one.le) (sub_lt_self 1 cfg.hgMin) hw.ne')

/-- Basic closed interval `I_w` in the deranged Cantor construction. -/
noncomputable def cantorInterval (cfg : DerangedCantorConfig) (w : List Bool) : Set ℝ :=
  Set.Icc (cantorIntervalBounds cfg w).1 (cantorIntervalBounds cfg w).2

/-- Definitional unfolding of `cantorInterval`. -/
theorem cantorInterval_def (cfg : DerangedCantorConfig) (w : List Bool) :
    cantorInterval cfg w =
      Set.Icc (cantorIntervalBounds cfg w).1 (cantorIntervalBounds cfg w).2 := by rfl

@[simp]
theorem mem_cantorInterval_iff (cfg : DerangedCantorConfig) (w : List Bool) (x : ℝ) :
    x ∈ cantorInterval cfg w ↔
      (cantorIntervalBounds cfg w).1 ≤ x ∧ x ≤ (cantorIntervalBounds cfg w).2 := by
  rw [cantorInterval_def cfg, Set.mem_Icc]

@[simp]
theorem cantorInterval_nil (cfg : DerangedCantorConfig) :
    cantorInterval cfg [] = Set.Icc (0 : ℝ) 1 := by simp [cantorInterval_def cfg]

theorem cantorInterval_append_subset (cfg : DerangedCantorConfig) (w : List Bool) (b : Bool) :
    cantorInterval cfg (w ++ [b]) ⊆ cantorInterval cfg w := by
  have hlt := sub_pos.mp (cantorIntervalLength_pos cfg w)
  have hpos := cfg.ratios_pos w b; have hlt1 := cfg.ratios_lt_one w b
  intro x hx; rw [mem_cantorInterval_iff] at hx ⊢
  cases b
  · rw [cantorIntervalBounds_append_false] at hx
    exact ⟨hx.1, hx.2.trans (by nlinarith [hx.1, hx.2])⟩
  · rw [cantorIntervalBounds_append_true] at hx
    exact ⟨by nlinarith [hx.1, hx.2], hx.2⟩

theorem cantorInterval_subset_of_prefix {cfg : DerangedCantorConfig} {u v : List Bool}
    (huv : u <+: v) : cantorInterval cfg v ⊆ cantorInterval cfg u := by
  obtain ⟨t, rfl⟩ := huv
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
      rw [← List.append_assoc]; exact (cantorInterval_append_subset cfg (u ++ t) b).trans ih

theorem cantorIntervalLength_le_of_prefix {cfg : DerangedCantorConfig} {u v : List Bool}
    (huv : u <+: v) : cantorIntervalLength cfg v ≤ cantorIntervalLength cfg u := by
  obtain ⟨t, rfl⟩ := huv
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
      rw [← List.append_assoc, cantorIntervalLength_append]
      exact (mul_le_of_le_one_left (cantorIntervalLength_pos cfg _).le
        (cfg.ratios_lt_one _ _).le).trans ih

theorem cantorIntervalBounds_false_snd_add_gap_le_true_fst (cfg : DerangedCantorConfig)
    (w : List Bool) :
    (cantorIntervalBounds cfg (w ++ [false])).2 + cfg.gMin * cantorIntervalLength cfg w ≤
      (cantorIntervalBounds cfg (w ++ [true])).1 := by
  rw [cantorIntervalBounds_append_false, cantorIntervalBounds_append_true, cantorIntervalLength_def]
  have hsum := cfg.hsum_le w; have hlen := cantorIntervalLength_pos cfg w
  rw [cantorIntervalLength_def] at hlen; nlinarith

private lemma exists_prefix_split {u v : List Bool} (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ p : List Bool, ∃ b₁ b₂ : Bool, b₁ ≠ b₂ ∧ p ++ [b₁] <+: u ∧ p ++ [b₂] <+: v := by
  induction u generalizing v with
  | nil => exact absurd (List.eq_nil_of_length_eq_zero hlen.symm).symm hne
  | cons a u ih =>
      cases v with
      | nil => simp at hlen
      | cons b v =>
          by_cases hab : a = b
          · subst hab
            obtain ⟨p, b₁, b₂, hb, ⟨tu, htu⟩, ⟨tv, htv⟩⟩ :=
              ih (by simpa using hlen) (fun h ↦ hne (by simp [h]))
            exact ⟨a :: p, b₁, b₂, hb, ⟨tu, by simpa using congrArg (a :: ·) htu⟩,
              ⟨tv, by simpa using congrArg (a :: ·) htv⟩⟩
          · exact ⟨[], a, b, hab, by simp, by simp⟩

theorem dist_ge_of_mem_cantorInterval_of_ne {cfg : DerangedCantorConfig} {u v : List Bool}
    (hlen : u.length = v.length) (hne : u ≠ v) {x y : ℝ}
    (hx : x ∈ cantorInterval cfg u) (hy : y ∈ cantorInterval cfg v) :
    cfg.gMin * cantorIntervalLength cfg u ≤ dist x y := by
  obtain ⟨p, b₁, b₂, hb, hu, hv⟩ := exists_prefix_split hlen hne
  have hxp := cantorInterval_subset_of_prefix hu hx
  have hyp := cantorInterval_subset_of_prefix hv hy
  have hpu := cantorIntervalLength_le_of_prefix (cfg := cfg) ((List.prefix_append p [b₁]).trans hu)
  have hgap := cantorIntervalBounds_false_snd_add_gap_le_true_fst cfg p
  have hlen_p : cfg.gMin * cantorIntervalLength cfg u ≤ cfg.gMin * cantorIntervalLength cfg p :=
    mul_le_mul_of_nonneg_left hpu cfg.hgMin.le
  rw [mem_cantorInterval_iff] at hxp hyp
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · exact hlen_p.trans ((by linarith [hxp.2, hyp.1, hgap] : cfg.gMin * _ ≤ y - x).trans
      (by rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _))
  · exact hlen_p.trans ((by linarith [hxp.1, hyp.2, hgap] : cfg.gMin * _ ≤ x - y).trans
      (by rw [Real.dist_eq]; exact le_abs_self _))
  · exact absurd rfl hb

theorem disjoint_cantorInterval_of_length_eq_of_ne {cfg : DerangedCantorConfig} {u v : List Bool}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    Disjoint (cantorInterval cfg u) (cantorInterval cfg v) := by
  rw [Set.disjoint_left]; intro x hxu hxv
  have hsep := dist_ge_of_mem_cantorInterval_of_ne hlen hne hxu hxv
  rw [dist_self] at hsep; linarith [mul_pos cfg.hgMin (cantorIntervalLength_pos cfg u)]

/-- The `n`-th level union `C_n = ⋃_{|w| = n} I_w` of the deranged Cantor construction. -/
noncomputable def derangedCantorLevel (cfg : DerangedCantorConfig) (n : ℕ) : Set ℝ :=
  ⋃ (w : List Bool) (_ : w.length = n), cantorInterval cfg w

/-- Definitional unfolding of `derangedCantorLevel`. -/
theorem derangedCantorLevel_def (cfg : DerangedCantorConfig) (n : ℕ) :
    derangedCantorLevel cfg n =
      ⋃ (w : List Bool) (_ : w.length = n), cantorInterval cfg w := by rfl

@[simp]
theorem mem_derangedCantorLevel_iff (cfg : DerangedCantorConfig) (n : ℕ) (x : ℝ) :
    x ∈ derangedCantorLevel cfg n ↔
      ∃ w : List Bool, w.length = n ∧ x ∈ cantorInterval cfg w := by
  rw [derangedCantorLevel_def cfg, Set.mem_iUnion₂]; simp only [exists_prop]

theorem derangedCantorLevel_antitone (cfg : DerangedCantorConfig) :
    Antitone (derangedCantorLevel cfg) :=
  antitone_nat_of_succ_le fun n x hx ↦ by
    rw [mem_derangedCantorLevel_iff] at hx ⊢
    obtain ⟨w, hw, hxw⟩ := hx
    rcases List.eq_nil_or_concat w with rfl | ⟨u, b, rfl⟩
    · simp at hw
    · rw [List.concat_eq_append] at hw hxw
      exact ⟨u, by simpa using hw, cantorInterval_append_subset cfg u b hxw⟩

theorem isClosed_derangedCantorLevel (cfg : DerangedCantorConfig) (n : ℕ) :
    IsClosed (derangedCantorLevel cfg n) := by
  have heq : derangedCantorLevel cfg n =
      ⋃ v : Fin n → Bool, cantorInterval cfg (List.ofFn v) := by
    ext x; rw [mem_derangedCantorLevel_iff, Set.mem_iUnion]
    exact ⟨fun ⟨w, hw, hxw⟩ ↦ by subst hw; exact ⟨fun i ↦ w[i.1], by simpa using hxw⟩,
      fun ⟨v, hxv⟩ ↦ ⟨List.ofFn v, List.length_ofFn, hxv⟩⟩
  rw [heq]; exact isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc

/-- The deranged Cantor set `C = ⋂ n, C_n`. -/
noncomputable def derangedCantorSet (cfg : DerangedCantorConfig) : Set ℝ :=
  ⋂ n : ℕ, derangedCantorLevel cfg n

/-- Definitional unfolding of `derangedCantorSet`. -/
theorem derangedCantorSet_def (cfg : DerangedCantorConfig) :
    derangedCantorSet cfg = ⋂ n : ℕ, derangedCantorLevel cfg n := by rfl

@[simp]
theorem mem_derangedCantorSet_iff (cfg : DerangedCantorConfig) (x : ℝ) :
    x ∈ derangedCantorSet cfg ↔
      ∀ n : ℕ, ∃ w : List Bool, w.length = n ∧ x ∈ cantorInterval cfg w := by
  simp [derangedCantorSet_def cfg, mem_derangedCantorLevel_iff]

theorem derangedCantorSet_subset_Icc (cfg : DerangedCantorConfig) :
    derangedCantorSet cfg ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ by
  obtain ⟨w, _, hxw⟩ := (mem_derangedCantorSet_iff cfg _).mp hx 0
  exact cantorInterval_subset_of_prefix (List.nil_prefix (l := w)) hxw

theorem isClosed_derangedCantorSet (cfg : DerangedCantorConfig) :
    IsClosed (derangedCantorSet cfg) :=
  isClosed_iInter fun n ↦ isClosed_derangedCantorLevel cfg n

theorem isCompact_derangedCantorSet (cfg : DerangedCantorConfig) :
    IsCompact (derangedCantorSet cfg) :=
  isCompact_Icc.of_isClosed_subset (isClosed_derangedCantorSet cfg)
    (derangedCantorSet_subset_Icc cfg)

theorem exists_cantorWord_spec (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ (x ∈ derangedCantorSet cfg → x ∈ cantorInterval cfg w) := by
  by_cases hx : x ∈ derangedCantorSet cfg
  · obtain ⟨w, hw, hxw⟩ := (mem_derangedCantorSet_iff cfg x).mp hx n; exact ⟨w, hw, fun _ ↦ hxw⟩
  · exact ⟨List.replicate n false, List.length_replicate, fun h ↦ absurd h hx⟩

/-- Canonical length-`n` binary prefix word locating `x` in `derangedCantorLevel cfg n`. -/
noncomputable def cantorWord (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) : List Bool :=
  (exists_cantorWord_spec cfg x n).choose

/-- Definitional unfolding of `cantorWord`. -/
theorem cantorWord_def (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) :
    cantorWord cfg x n = (exists_cantorWord_spec cfg x n).choose := by rfl

theorem cantorWord_length (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) :
    (cantorWord cfg x n).length = n := (exists_cantorWord_spec cfg x n).choose_spec.1

@[simp]
theorem cantorWord_zero (cfg : DerangedCantorConfig) (x : ℝ) : cantorWord cfg x 0 = [] :=
  List.eq_nil_of_length_eq_zero (cantorWord_length cfg x 0)

theorem mem_cantorInterval_cantorWord {cfg : DerangedCantorConfig} {x : ℝ}
    (hx : x ∈ derangedCantorSet cfg) (n : ℕ) :
    x ∈ cantorInterval cfg (cantorWord cfg x n) :=
  (exists_cantorWord_spec cfg x n).choose_spec.2 hx

theorem eq_cantorWord_of_mem {cfg : DerangedCantorConfig} {x : ℝ}
    (hx : x ∈ derangedCantorSet cfg) {w : List Bool} {n : ℕ} (hw : w.length = n)
    (hxw : x ∈ cantorInterval cfg w) : w = cantorWord cfg x n := by
  by_contra hne
  exact (Set.disjoint_left.mp (disjoint_cantorInterval_of_length_eq_of_ne
    (hw.trans (cantorWord_length cfg x n).symm) hne) hxw) (mem_cantorInterval_cantorWord hx n)

theorem cantorWord_take {cfg : DerangedCantorConfig} {x : ℝ}
    (hx : x ∈ derangedCantorSet cfg) {m n : ℕ} (hmn : m ≤ n) :
    (cantorWord cfg x n).take m = cantorWord cfg x m := by
  refine eq_cantorWord_of_mem hx (by rw [List.length_take, cantorWord_length, min_eq_left hmn]) ?_
  exact cantorInterval_subset_of_prefix (List.take_prefix m _) (mem_cantorInterval_cantorWord hx n)

/-- Canonical `n`-th digit of `x ∈ derangedCantorSet cfg`. -/
noncomputable def cantorDigit (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) : Bool :=
  (cantorWord cfg x (n + 1))[n]'(by rw [cantorWord_length]; omega)

/-- Definitional unfolding of `cantorDigit`. -/
theorem cantorDigit_def (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) :
    cantorDigit cfg x n = (cantorWord cfg x (n + 1))[n]'(by rw [cantorWord_length]; omega) := by rfl

theorem cantorWord_succ {cfg : DerangedCantorConfig} {x : ℝ} (hx : x ∈ derangedCantorSet cfg)
    (n : ℕ) : cantorWord cfg x (n + 1) = cantorWord cfg x n ++ [cantorDigit cfg x n] := by
  have hlen : (cantorWord cfg x (n + 1)).length = n + 1 := cantorWord_length cfg x (n + 1)
  have htake := (List.take_append_getElem (l := cantorWord cfg x (n + 1)) (i := n)
    (by rw [hlen]; omega)).trans (List.take_of_length_le hlen.le)
  rw [← htake, cantorWord_take hx (Nat.le_succ n), cantorDigit_def]

theorem cantorWord_eq_ofFn {cfg : DerangedCantorConfig} {x : ℝ} (hx : x ∈ derangedCantorSet cfg)
    (n : ℕ) : cantorWord cfg x n = List.ofFn (fun i : Fin n ↦ cantorDigit cfg x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [cantorWord_succ hx n, ih, List.ofFn_succ', List.concat_eq_append]
      simp

/-- Existence and uniqueness of the infinite binary coding of any point in `derangedCantorSet`. -/
theorem existsUnique_coding_of_mem_derangedCantorSet (cfg : DerangedCantorConfig) {x : ℝ}
    (hx : x ∈ derangedCantorSet cfg) :
    ∃! seq : ℕ → Bool, ∀ n : ℕ, x ∈ cantorInterval cfg (List.ofFn fun i : Fin n ↦ seq i) := by
  refine ⟨cantorDigit cfg x, fun n ↦ ?_, fun seq hseq ↦ funext fun n ↦ ?_⟩
  · simpa [← cantorWord_eq_ofFn hx n] using mem_cantorInterval_cantorWord hx n
  · have hweq : List.ofFn (fun i : Fin (n + 1) ↦ seq i) = cantorWord cfg x (n + 1) :=
      eq_cantorWord_of_mem hx List.length_ofFn (hseq (n + 1))
    have hi := congrArg (fun l : List Bool ↦ l[n]?) hweq
    rw [List.getElem?_eq_getElem (by simp),
      List.getElem?_eq_getElem (by rw [cantorWord_length]; omega), List.getElem_ofFn] at hi
    exact Option.some.inj hi

/-- The `n`-th cylinder interval `I_n(x)` containing `x` when `x ∈ derangedCantorSet cfg`. -/
noncomputable def cantorCylinder (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) : Set ℝ :=
  cantorInterval cfg (cantorWord cfg x n)

/-- Definitional unfolding of `cantorCylinder`. -/
theorem cantorCylinder_def (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) :
    cantorCylinder cfg x n = cantorInterval cfg (cantorWord cfg x n) := by rfl

@[simp]
theorem cantorCylinder_zero (cfg : DerangedCantorConfig) (x : ℝ) :
    cantorCylinder cfg x 0 = Set.Icc (0 : ℝ) 1 := by simp [cantorCylinder_def cfg]

theorem measurableSet_cantorCylinder (cfg : DerangedCantorConfig) (x : ℝ) (n : ℕ) :
    MeasurableSet (cantorCylinder cfg x n) := by
  rw [cantorCylinder_def cfg, cantorInterval_def cfg]; exact measurableSet_Icc

theorem cantorIntervalLength_cantorWord_antitone {cfg : DerangedCantorConfig} {x : ℝ}
    (hx : x ∈ derangedCantorSet cfg) :
    Antitone (fun n ↦ cantorIntervalLength cfg (cantorWord cfg x n)) := fun m _ hmn ↦ by
  dsimp only; rw [← cantorWord_take hx hmn]
  exact cantorIntervalLength_le_of_prefix (List.take_prefix m _)

theorem cantorIntervalLength_cantorWord_tendsto_zero (cfg : DerangedCantorConfig) (x : ℝ) :
    Tendsto (fun n ↦ cantorIntervalLength cfg (cantorWord cfg x n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (cantorIntervalLength_pos cfg _).le) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr cfg.gMin_lt_one.le)
      (sub_lt_self 1 cfg.hgMin))
  simpa [cantorWord_length] using
    cantorIntervalLength_le_one_sub_gMin_pow cfg (cantorWord cfg x n)

theorem cantorCylinder_subset_closedBall {cfg : DerangedCantorConfig} {x : ℝ}
    (hx : x ∈ derangedCantorSet cfg) {n : ℕ} {r : ℝ}
    (hr : cantorIntervalLength cfg (cantorWord cfg x n) ≤ r) :
    cantorCylinder cfg x n ⊆ Metric.closedBall x r := fun y hy ↦ by
  have hxm := mem_cantorInterval_cantorWord hx n
  rw [cantorCylinder_def, mem_cantorInterval_iff] at hy; rw [mem_cantorInterval_iff] at hxm
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff]; rw [cantorIntervalLength_def] at hr
  constructor <;> linarith

theorem derangedCantorSet_inter_closedBall_subset_cantorCylinder {cfg : DerangedCantorConfig}
    {x : ℝ} (hx : x ∈ derangedCantorSet cfg) {n : ℕ} {r : ℝ}
    (hr : r < cfg.gMin * cantorIntervalLength cfg (cantorWord cfg x n)) :
    derangedCantorSet cfg ∩ Metric.closedBall x r ⊆ cantorCylinder cfg x n := fun y hy ↦ by
  by_cases hword : cantorWord cfg y n = cantorWord cfg x n
  · simpa [cantorCylinder_def, ← hword] using mem_cantorInterval_cantorWord hy.1 n
  · have hsep := dist_ge_of_mem_cantorInterval_of_ne
      ((cantorWord_length cfg x n).trans (cantorWord_length cfg y n).symm) (Ne.symm hword)
      (mem_cantorInterval_cantorWord hx n) (mem_cantorInterval_cantorWord hy.1 n)
    have hdist : dist x y ≤ r := by simpa [dist_comm] using hy.2
    linarith

end DerangedCantorConstruction

/-! ### 2. Baek's Lemma (`[BB, Lemma 1]`) and Support Equivalence -/

section BaeksLemma

private lemma measure_le_of_inter_subset {ν : Measure ℝ} {C A B : Set ℝ}
    (hC : ν Cᶜ = 0) (hsub : C ∩ A ⊆ B) : ν A ≤ ν B := by
  classical
  have hcov : A ⊆ B ∪ Cᶜ := fun z hz ↦ if hzC : z ∈ C then Or.inl (hsub ⟨hzC, hz⟩) else Or.inr hzC
  calc ν A ≤ ν (B ∪ Cᶜ) := measure_mono hcov
    _ ≤ ν B + ν Cᶜ := measure_union_le _ _
    _ = ν B := by simp [hC]

private lemma mem_support_iff_forall_cantorCylinder_pos {cfg : DerangedCantorConfig}
    {ν : Measure ℝ} (hνC : ν (derangedCantorSet cfg)ᶜ = 0)
    {x : ℝ} (hx : x ∈ derangedCantorSet cfg) :
    x ∈ ν.support ↔ ∀ n : ℕ, 0 < ν (cantorCylinder cfg x n) := by
  constructor
  · intro hx_supp n
    let r : ℝ := (cfg.gMin * cantorIntervalLength cfg (cantorWord cfg x n)) / 2
    have hr_pos : 0 < r := half_pos (mul_pos cfg.hgMin (cantorIntervalLength_pos cfg _))
    have hsub := derangedCantorSet_inter_closedBall_subset_cantorCylinder hx (n := n) (r := r)
      (half_lt_self (mul_pos cfg.hgMin (cantorIntervalLength_pos cfg _)))
    have hball_pos : 0 < ν (Metric.closedBall x r) :=
      ((Measure.mem_support_iff_forall x).mp hx_supp (Metric.ball x r)
        (Metric.ball_mem_nhds x hr_pos)).trans_le (measure_mono Metric.ball_subset_closedBall)
    exact hball_pos.trans_le (measure_le_of_inter_subset hνC hsub)
  · intro hpos
    rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨t, htU, htopen, hxt⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp htopen x hxt
    obtain ⟨n, hn⟩ :=
      ((cantorIntervalLength_cantorWord_tendsto_zero cfg x).eventually (gt_mem_nhds hr)).exists
    refine (hpos n).trans_le (measure_mono fun y hy ↦ htU (hrU (Metric.mem_ball.mpr ?_)))
    exact (Metric.mem_closedBall.mp (cantorCylinder_subset_closedBall hx le_rfl hy)).trans_lt hn

private lemma liminf_le_liminf_of_le_mul_tendsto_one {α : Type*} {F : Filter α} [NeBot F]
    {a b c : α → ℝ} (hb : ∀ᶠ x in F, 0 ≤ b x)
    (hc_pos : ∀ᶠ x in F, 0 ≤ c x) (hc_tend : Tendsto c F (𝓝 1))
    (hle : ∀ᶠ x in F, a x ≤ b x * c x) :
    Filter.liminf (fun x ↦ (a x : EReal)) F ≤ Filter.liminf (fun x ↦ (b x : EReal)) F := by
  have hcE : Tendsto (fun x ↦ (c x : EReal)) F (𝓝 (1 : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hc_tend
  have hcs : Filter.limsup (fun x ↦ (c x : EReal)) F = (1 : EReal) := hcE.limsup_eq
  have h1 : Filter.liminf (fun x ↦ (a x : EReal)) F ≤
      Filter.liminf (fun x ↦ (c x : EReal) * (b x : EReal)) F := by
    refine Filter.liminf_le_liminf ?_
    filter_upwards [hle] with x hx
    simpa [EReal.coe_mul, mul_comm] using EReal.coe_le_coe_iff.mpr hx
  have h2 := EReal.liminf_mul_le (hc_pos.mono fun _ h ↦ EReal.coe_nonneg.mpr h)
    (hb.mono fun _ h ↦ EReal.coe_nonneg.mpr h)
    (Or.inl (by rw [hcs]; simp)) (Or.inl (by rw [hcs, ← EReal.coe_one]; exact EReal.coe_ne_top 1))
  rw [hcs] at h2; simpa using h1.trans h2

private lemma limsup_le_limsup_of_le_mul_tendsto_one {α : Type*} {F : Filter α} [NeBot F]
    {a b c : α → ℝ} (hb : ∀ᶠ x in F, 0 ≤ b x) (hc_pos : ∀ᶠ x in F, 0 ≤ c x)
    (hc_tend : Tendsto c F (𝓝 1)) (hle : ∀ᶠ x in F, a x ≤ b x * c x) :
    Filter.limsup (fun x ↦ (a x : EReal)) F ≤ Filter.limsup (fun x ↦ (b x : EReal)) F := by
  have hcE : Tendsto (fun x ↦ (c x : EReal)) F (𝓝 (1 : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hc_tend
  have hcs : Filter.limsup (fun x ↦ (c x : EReal)) F = (1 : EReal) := hcE.limsup_eq
  have h1 : Filter.limsup (fun x ↦ (a x : EReal)) F ≤
      Filter.limsup (fun x ↦ (b x : EReal) * (c x : EReal)) F := by
    refine Filter.limsup_le_limsup ?_
    filter_upwards [hle] with x hx
    simpa [EReal.coe_mul] using EReal.coe_le_coe_iff.mpr hx
  have h2 := EReal.limsup_mul_le ((hb.mono fun _ h ↦ EReal.coe_nonneg.mpr h).frequently)
    (hc_pos.mono fun _ h ↦ EReal.coe_nonneg.mpr h)
    (Or.inr (by rw [hcs, ← EReal.coe_one]; exact EReal.coe_ne_top 1)) (Or.inr (by rw [hcs]; simp))
  rw [hcs] at h2; simpa using h1.trans h2

private lemma baek_ball_dim_bounds {cfg : DerangedCantorConfig} (μ : Measure ℝ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0)
    {x : ℝ} (hx : x ∈ derangedCantorSet cfg)
    (hνpos : ∀ n : ℕ, 0 < ν (cantorCylinder cfg x n)) :
    Filter.liminf (localMultifractalRatio μ ν 0 x) (𝓝[>] (0 : ℝ)) =
      Filter.liminf (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop ∧
    Filter.limsup (localMultifractalRatio μ ν 0 x) (𝓝[>] (0 : ℝ)) =
      Filter.limsup (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop := by
  classical
  let l : ℕ → ℝ := fun n ↦ cantorIntervalLength cfg (cantorWord cfg x n)
  let f : ℕ → ℝ := fun n ↦ Real.log (ν.real (cantorCylinder cfg x n)) / Real.log (l n)
  let g : ℝ → ℝ := fun r ↦ Real.log (ν.real (Metric.closedBall x r)) / Real.log r
  have hsupp : x ∈ ν.support := (mem_support_iff_forall_cantorCylinder_pos hνC hx).mpr hνpos
  have hball_pos : ∀ r : ℝ, 0 < r → 0 < ν (Metric.closedBall x r) := fun r hr ↦
    ((Measure.mem_support_iff_forall x).mp hsupp (Metric.ball x r)
      (Metric.ball_mem_nhds x hr)).trans_le (measure_mono Metric.ball_subset_closedBall)
  have hg_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ), localMultifractalRatio μ ν 0 x r = (g r : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact localMultifractalRatio_zero_of_pos_ne_top μ (hball_pos r hr) (measure_ne_top ν _)
  have hltend : Tendsto l atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨cantorIntervalLength_cantorWord_tendsto_zero cfg x,
      Filter.Eventually.of_forall fun n ↦ cantorIntervalLength_pos cfg _⟩
  have hl_anti : Antitone l := cantorIntervalLength_cantorWord_antitone hx
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    rcases n with _ | n
    · simp [f, l]
    · exact div_nonneg_of_nonpos
        (Real.log_nonpos (ENNReal.toReal_pos (hνpos _).ne' (measure_ne_top ν _)).le
          measureReal_le_one)
        (Real.log_neg (cantorIntervalLength_pos cfg _)
          (cantorIntervalLength_lt_one cfg (by rw [cantorWord_length]; omega))).le
  have hg_nn : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ g r := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact div_nonneg_of_nonpos
      (Real.log_nonpos (ENNReal.toReal_pos (hball_pos r hr.1).ne' (measure_ne_top ν _)).le
        measureReal_le_one)
      (Real.log_neg hr.1 hr.2).le
  have hlogr := Real.tendsto_log_nhdsGT_zero
  have h1 : Filter.liminf (fun r ↦ (g r : EReal)) (𝓝[>] (0 : ℝ)) ≤
      Filter.liminf (fun n ↦ (f n : EReal)) atTop := by
    refine (hltend.liminf_le_liminf_comp (u := fun r ↦ (g r : EReal))).trans
      (Filter.liminf_le_liminf ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlneg := Real.log_neg (cantorIntervalLength_pos cfg (cantorWord cfg x n))
      (cantorIntervalLength_lt_one cfg (by rw [cantorWord_length]; exact hn))
    have hmr := ENNReal.toReal_mono (measure_ne_top ν _)
      (measure_mono (cantorCylinder_subset_closedBall hx (n := n) le_rfl))
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonpos_of_le hlneg.le
      (Real.log_le_log (ENNReal.toReal_pos (hνpos n).ne' (measure_ne_top ν _)) hmr))
  have h2 : Filter.limsup (fun n ↦ (f n : EReal)) atTop ≤
      Filter.limsup (fun r ↦ (g r : EReal)) (𝓝[>] (0 : ℝ)) := by
    let r₂ : ℕ → ℝ := fun n ↦ (cfg.gMin / 2) * l n
    have hr₂_tend : Tendsto r₂ atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦
        mul_pos (half_pos cfg.hgMin) (cantorIntervalLength_pos cfg _)⟩
      simpa [r₂] using (tendsto_const_nhds (x := cfg.gMin / 2)).mul
        (cantorIntervalLength_cantorWord_tendsto_zero cfg x)
    refine le_trans ?_ (hr₂_tend.limsup_comp_le_limsup (u := fun r ↦ (g r : EReal)))
    let c₂ : ℕ → ℝ := fun n ↦ 1 + Real.log (cfg.gMin / 2) / Real.log (l n)
    refine limsup_le_limsup_of_le_mul_tendsto_one (c := c₂) (hr₂_tend.eventually hg_nn) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact add_nonneg zero_le_one (div_nonneg_of_nonpos
        (Real.log_neg (half_pos cfg.hgMin) (by linarith [cfg.gMin_lt_one])).le
        (Real.log_neg (cantorIntervalLength_pos cfg _)
          (cantorIntervalLength_lt_one cfg (by rw [cantorWord_length]; exact hn))).le)
    · simpa [c₂] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := Real.log (cfg.gMin / 2))).div_atBot (hlogr.comp hltend))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hlpos := cantorIntervalLength_pos cfg (cantorWord cfg x n)
      have hl1 : l n < 1 := cantorIntervalLength_lt_one cfg (w := cantorWord cfg x n)
        (by rw [cantorWord_length]; exact hn)
      have hlneg := Real.log_neg hlpos hl1
      have hr₂_pos : 0 < r₂ n := mul_pos (half_pos cfg.hgMin) hlpos
      have hr₂_lt1 : r₂ n < 1 := by
        dsimp [r₂, l] at *; nlinarith [cfg.hgMin, cfg.gMin_lt_one, hl1, hlpos]
      have hνr := ENNReal.toReal_mono (measure_ne_top ν _) (measure_le_of_inter_subset hνC
        (derangedCantorSet_inter_closedBall_subset_cantorCylinder hx (n := n) (r := r₂ n)
          (mul_lt_mul_of_pos_right (half_lt_self cfg.hgMin) hlpos)))
      have hc₂_eq : c₂ n = Real.log (r₂ n) / Real.log (l n) := by
        dsimp [c₂, r₂]
        rw [Real.log_mul (half_pos cfg.hgMin).ne' hlpos.ne', add_div, div_self hlneg.ne, add_comm]
      rw [hc₂_eq]; dsimp [g]; rw [div_mul_div_cancel₀ (Real.log_neg hr₂_pos hr₂_lt1).ne]
      exact div_le_div_of_nonpos_of_le hlneg.le (Real.log_le_log
        (ENNReal.toReal_pos (hball_pos _ hr₂_pos).ne' (measure_ne_top ν _)) hνr)
  have hgc_pos : 0 < cfg.gMin * cfg.cMin := mul_pos cfg.hgMin cfg.hcMin
  have hgc_lt1 : cfg.gMin * cfg.cMin < 1 := by
    nlinarith [cfg.hgMin, cfg.gMin_lt_one, cfg.hcMin, cfg.cMin_lt_one]
  have hP₃_ex : ∀ r ∈ Set.Ioo (0 : ℝ) (cfg.gMin * cfg.cMin), ∃ j, cfg.gMin * l j ≤ r :=
      fun r hr ↦ by
    have ht : Tendsto (fun j ↦ cfg.gMin * l j) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := cfg.gMin)).mul
        (cantorIntervalLength_cantorWord_tendsto_zero cfg x)
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hr.1)).exists
    exact ⟨j, hj.le⟩
  let m : ℝ → ℕ := fun r ↦
    if hr : r ∈ Set.Ioo (0 : ℝ) (cfg.gMin * cfg.cMin) then Nat.find (hP₃_ex r hr) - 1 else 0
  have hm_tend : Tendsto m (𝓝[>] (0 : ℝ)) atTop := by
    rw [Filter.tendsto_atTop]; intro N
    filter_upwards [Ioo_mem_nhdsGT (lt_min hgc_pos
      (mul_pos cfg.hgMin (cantorIntervalLength_pos cfg (cantorWord cfg x (N + 1)))))] with r hr
    have hr' : r ∈ Set.Ioo (0 : ℝ) (cfg.gMin * cfg.cMin) := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hgt : N + 1 < Nat.find (hP₃_ex r hr') := (Nat.lt_find_iff (hP₃_ex r hr') (N + 1)).mpr
      fun k hk ↦ not_le.mpr ((hr.2.trans_le (min_le_right _ _)).trans_le
        (mul_le_mul_of_nonneg_left (hl_anti hk) cfg.hgMin.le))
    dsimp [m]; rw [dite_eq_left hr']; omega
  have h3 : Filter.liminf (fun n ↦ (f n : EReal)) atTop ≤
      Filter.liminf (fun r ↦ (g r : EReal)) (𝓝[>] (0 : ℝ)) := by
    refine (hm_tend.liminf_le_liminf_comp (u := fun n ↦ (f n : EReal))).trans ?_
    let c₃ : ℝ → ℝ := fun r ↦ (1 - Real.log (cfg.gMin * cfg.cMin) / Real.log r)⁻¹
    have hc₃_tend : Tendsto c₃ (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hsub : Tendsto (fun r ↦ 1 - Real.log (cfg.gMin * cfg.cMin) / Real.log r)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_const_nhds (x := Real.log (cfg.gMin * cfg.cMin))).div_atBot hlogr)
      simpa [c₃] using hsub.inv₀ one_ne_zero
    refine liminf_le_liminf_of_le_mul_tendsto_one (c := c₃) hg_nn ?_ hc₃_tend ?_
    · filter_upwards [Ioo_mem_nhdsGT hgc_pos] with r hr
      have hdiv := (div_lt_one_of_neg (Real.log_neg hr.1 (hr.2.trans hgc_lt1))).mpr
        (Real.log_lt_log hr.1 hr.2)
      exact inv_nonneg.mpr (by linarith)
    · filter_upwards [Ioo_mem_nhdsGT hgc_pos] with r hr
      have hj0 : 0 < Nat.find (hP₃_ex r hr) := Nat.pos_of_ne_zero fun h0 ↦ by
        have hfind := Nat.find_spec (hP₃_ex r hr); rw [h0] at hfind
        simp only [l, cantorWord_zero, cantorIntervalLength_nil, mul_one] at hfind
        have hle := mul_le_of_le_one_right cfg.hgMin.le cfg.cMin_lt_one.le; linarith [hr.2]
      have hm_succ : m r + 1 = Nat.find (hP₃_ex r hr) := by
        dsimp [m]; rw [dite_eq_left hr]; omega
      have hfind_le : cfg.gMin * l (m r + 1) ≤ r := by
        simpa [← hm_succ] using Nat.find_spec (hP₃_ex r hr)
      have hfind_gt : r < cfg.gMin * l (m r) :=
        not_le.mp (Nat.find_min (hP₃_ex r hr) (by omega))
      have hl_succ : cfg.cMin * l (m r) ≤ l (m r + 1) := by
        dsimp [l]; rw [cantorWord_succ hx (m r), cantorIntervalLength_append]
        exact mul_le_mul_of_nonneg_right (cfg.hratio_ge _ _) (cantorIntervalLength_pos cfg _).le
      have hl_upper : l (m r) ≤ r / (cfg.gMin * cfg.cMin) :=
        (le_div_iff₀ hgc_pos).mpr (by nlinarith [cfg.hgMin, hfind_le, hl_succ])
      have hl_pos := cantorIntervalLength_pos cfg (cantorWord cfg x (m r))
      have hl_neg := Real.log_neg hl_pos (hl_upper.trans_lt ((div_lt_one hgc_pos).mpr hr.2))
      have hr_neg := Real.log_neg hr.1 (hr.2.trans hgc_lt1)
      have hc₃_bound : Real.log r / Real.log (l (m r)) ≤ c₃ r := by
        have hsub_neg : Real.log r - Real.log (cfg.gMin * cfg.cMin) < 0 := by
          linarith [Real.log_lt_log hr.1 hr.2]
        have h1 : Real.log r / Real.log (l (m r)) ≤
            Real.log r / (Real.log r - Real.log (cfg.gMin * cfg.cMin)) := by
          rw [← neg_div_neg_eq (Real.log r), ← neg_div_neg_eq (Real.log r)]
          refine div_le_div_of_nonneg_left (neg_nonneg.mpr hr_neg.le) (neg_pos.mpr hsub_neg)
            (neg_le_neg ?_)
          rw [← Real.log_div hr.1.ne' hgc_pos.ne']; exact Real.log_le_log hl_pos hl_upper
        exact h1.trans_eq (by dsimp [c₃]; field_simp [hr_neg.ne])
      have hνr := ENNReal.toReal_mono (measure_ne_top ν _) (measure_le_of_inter_subset hνC
        (derangedCantorSet_inter_closedBall_subset_cantorCylinder hx hfind_gt))
      have hf_le : f (m r) ≤ g r * (Real.log r / Real.log (l (m r))) := by
        dsimp [f, g]; rw [div_mul_div_cancel₀ hr_neg.ne]
        exact div_le_div_of_nonpos_of_le hl_neg.le (Real.log_le_log
          (ENNReal.toReal_pos (hball_pos r hr.1).ne' (measure_ne_top ν _)) hνr)
      have hg_nn' : 0 ≤ g r := div_nonneg_of_nonpos (Real.log_nonpos
        (ENNReal.toReal_pos (hball_pos r hr.1).ne' (measure_ne_top ν _)).le measureReal_le_one)
        hr_neg.le
      exact hf_le.trans (mul_le_mul_of_nonneg_left hc₃_bound hg_nn')
  have hP₄_ex : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ j, l j ≤ r := fun r hr ↦ by
    obtain ⟨j, hj⟩ :=
      ((cantorIntervalLength_cantorWord_tendsto_zero cfg x).eventually (gt_mem_nhds hr.1)).exists
    exact ⟨j, hj.le⟩
  let n : ℝ → ℕ := fun r ↦ if hr : r ∈ Set.Ioo (0 : ℝ) 1 then Nat.find (hP₄_ex r hr) else 0
  have hn_tend : Tendsto n (𝓝[>] (0 : ℝ)) atTop := by
    rw [Filter.tendsto_atTop]; intro N
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (cantorIntervalLength_pos cfg _))] with r hr
    have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hle : N ≤ Nat.find (hP₄_ex r hr') := by
      by_contra hlt; push Not at hlt
      exact not_le.mpr ((hr.2.trans_le (min_le_right _ _)).trans_le (hl_anti hlt.le))
        (Nat.find_spec (hP₄_ex r hr'))
    dsimp [n]; rw [dite_eq_left hr']; exact hle
  have h4 : Filter.limsup (fun r ↦ (g r : EReal)) (𝓝[>] (0 : ℝ)) ≤
      Filter.limsup (fun k ↦ (f k : EReal)) atTop := by
    let c₄ : ℝ → ℝ := fun r ↦ 1 + Real.log cfg.cMin / Real.log r
    have hc₄_tend : Tendsto c₄ (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [c₄] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := Real.log cfg.cMin)).div_atBot hlogr)
    refine (limsup_le_limsup_of_le_mul_tendsto_one (c := c₄)
      (Filter.Eventually.of_forall fun r ↦ hf_nn (n r)) ?_ hc₄_tend ?_).trans
      (hn_tend.limsup_comp_le_limsup (u := fun k ↦ (f k : EReal)))
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      exact add_nonneg zero_le_one (div_nonneg_of_nonpos
        (Real.log_neg cfg.hcMin cfg.cMin_lt_one).le (Real.log_neg hr.1 hr.2).le)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
      have hn0 : 0 < n r := Nat.pos_of_ne_zero fun h0 ↦ by
        have hfind := Nat.find_spec (hP₄_ex r hr)
        dsimp [n] at h0; rw [dite_eq_left hr] at h0
        rw [h0] at hfind; simp only [l, cantorWord_zero, cantorIntervalLength_nil] at hfind
        linarith [hr.2]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      have hn_le : l (n r) ≤ r := by
        have hfind := Nat.find_spec (hP₄_ex r hr)
        dsimp [n] at hk ⊢; rw [dite_eq_left hr] at hk ⊢
        simpa [hk] using hfind
      have hk_gt : r < l k := by
        have hlt : k < Nat.find (hP₄_ex r hr) := by
          dsimp [n] at hk; rw [dite_eq_left hr] at hk; omega
        exact not_le.mp (Nat.find_min (hP₄_ex r hr) hlt)
      have hl_lower : cfg.cMin * r ≤ l (n r) := by
        rw [hk]; dsimp [l]; rw [cantorWord_succ hx k, cantorIntervalLength_append]
        exact (mul_le_mul_of_nonneg_left hk_gt.le cfg.hcMin.le).trans
          (mul_le_mul_of_nonneg_right (cfg.hratio_ge _ _) (cantorIntervalLength_pos cfg _).le)
      have hr_neg := Real.log_neg hr.1 hr.2
      have hln_neg := Real.log_neg (cantorIntervalLength_pos cfg _) (hn_le.trans_lt hr.2)
      have hc₄_bound : Real.log (l (n r)) / Real.log r ≤ c₄ r := by
        dsimp [c₄]; rw [← div_self hr_neg.ne, ← add_div]
        refine div_le_div_of_nonpos_of_le hr_neg.le ?_
        rw [add_comm, ← Real.log_mul cfg.hcMin.ne' hr.1.ne']
        exact Real.log_le_log (mul_pos cfg.hcMin hr.1) hl_lower
      have hνsub := ENNReal.toReal_mono (measure_ne_top ν _)
        (measure_mono (cantorCylinder_subset_closedBall hx (n := n r) hn_le))
      have hg_le : g r ≤ f (n r) * (Real.log (l (n r)) / Real.log r) := by
        dsimp [f, g]; rw [div_mul_div_cancel₀ hln_neg.ne]
        exact div_le_div_of_nonpos_of_le hr_neg.le
          (Real.log_le_log (ENNReal.toReal_pos (hνpos _).ne' (measure_ne_top ν _)) hνsub)
      exact hg_le.trans (mul_le_mul_of_nonneg_left hc₄_bound (hf_nn (n r)))
  rw [Filter.liminf_congr hg_eq, Filter.limsup_congr hg_eq]
  exact ⟨le_antisymm h1 h3, le_antisymm h4 h2⟩

/-- **Example 3.1, Baek's Lemma (`[BB, Lemma 1]`) — lower index** (`main.tex:728-737`): for a
Borel probability measure `ν` supported on `derangedCantorSet cfg`, any reference measure `μ`,
and any `x ∈ derangedCantorSet cfg` with positive cylinder measures, the lower cylinder scaling
exponent equals `lowerLocalMultifractalDim μ ν 0 x`. -/
theorem lower_ball_dim_eq_cylinder_derangedCantor (cfg : DerangedCantorConfig) (μ ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0)
    {x : ℝ} (hx : x ∈ derangedCantorSet cfg)
    (hνpos : ∀ n : ℕ, 0 < ν (cantorCylinder cfg x n)) :
    Filter.liminf (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
      Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop =
      lowerLocalMultifractalDim μ ν 0 x := by
  rw [lowerLocalMultifractalDim_def]
  exact (baek_ball_dim_bounds (cfg := cfg) μ hνC hx hνpos).1.symm

/-- **Example 3.1, Baek's Lemma (`[BB, Lemma 1]`) — upper index** (`main.tex:728-737`): for a
Borel probability measure `ν` supported on `derangedCantorSet cfg`, any reference measure `μ`,
and any `x ∈ derangedCantorSet cfg` with positive cylinder measures, the upper cylinder scaling
exponent equals `upperLocalMultifractalDim μ ν 0 x`. -/
theorem upper_ball_dim_eq_cylinder_derangedCantor (cfg : DerangedCantorConfig) (μ ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0)
    {x : ℝ} (hx : x ∈ derangedCantorSet cfg)
    (hνpos : ∀ n : ℕ, 0 < ν (cantorCylinder cfg x n)) :
    Filter.limsup (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
      Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop =
      upperLocalMultifractalDim μ ν 0 x := by
  rw [upperLocalMultifractalDim_def]
  exact (baek_ball_dim_bounds (cfg := cfg) μ hνC hx hνpos).2.symm

end BaeksLemma

/-! ### 3. General Multifractal Dimension Formulas on Deranged Cantor Sets -/

section GeneralDimensionFormulas

/-- Normalized Lebesgue measure `volume.restrict (Set.Icc (0 : ℝ) 1)` on `I_∅ = [0, 1]` is a Borel
probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma ofReal_half_le_volume_restrict_Icc_closedBall {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (r / 2) ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.closedBall x r) := by
  rw [Measure.restrict_apply measurableSet_closedBall]
  by_cases hx_half : x ≤ 1 / 2
  · have hsub : Set.Icc x (x + r / 2) ⊆ Metric.closedBall x r ∩ Set.Icc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨Metric.mem_closedBall.mpr (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]),
        ⟨hx.1.trans ht.1, by linarith [ht.2]⟩⟩
    calc ENNReal.ofReal (r / 2) = volume (Set.Icc x (x + r / 2)) := by
          rw [Real.volume_Icc, add_sub_cancel_left]
      _ ≤ volume (Metric.closedBall x r ∩ Set.Icc (0 : ℝ) 1) := measure_mono hsub
  · have hsub : Set.Icc (x - r / 2) x ⊆ Metric.closedBall x r ∩ Set.Icc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨Metric.mem_closedBall.mpr (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]; linarith [ht.1]),
        ⟨by linarith [ht.1], ht.2.trans hx.2⟩⟩
    calc ENNReal.ofReal (r / 2) = volume (Set.Icc (x - r / 2) x) := by
          rw [Real.volume_Icc, sub_sub_cancel]
      _ ≤ volume (Metric.closedBall x r ∩ Set.Icc (0 : ℝ) 1) := measure_mono hsub

private lemma volume_restrict_Icc_closedBall_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.closedBall x r) := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact (ENNReal.ofReal_pos.mpr (half_pos hr.1)).trans_le
    (ofReal_half_le_volume_restrict_Icc_closedBall hx hr.1 hr.2)

/-- For every `x ∈ [0, 1]`, the Lebesgue probability measure `μ = volume.restrict (Set.Icc 0 1)`
satisfies `log (μ.real (closedBall x r)) / log r → 1` as `r → 0⁺`. -/
theorem tendsto_log_volume_restrict_Icc_closedBall_div_log {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun r : ℝ ↦
      Real.log ((volume.restrict (Set.Icc (0 : ℝ) 1)).real (Metric.closedBall x r)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hlow_lim : Tendsto (fun r : ℝ ↦ 1 + Real.log 2 / Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := Real.log 2)).div_atBot Real.tendsto_log_nhdsGT_zero)
  have hhigh_lim :
      Tendsto (fun r : ℝ ↦ 1 + Real.log (1 / 2 : ℝ) / Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := Real.log (1 / 2 : ℝ))).div_atBot Real.tendsto_log_nhdsGT_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hlogr := Real.log_neg hr.1 hr.2
    have hpos := ENNReal.toReal_pos
      ((ENNReal.ofReal_pos.mpr (half_pos hr.1)).trans_le
        (ofReal_half_le_volume_restrict_Icc_closedBall hx hr.1 hr.2)).ne' (measure_ne_top μ₀ _)
    have hle : μ₀.real (Metric.closedBall x r) ≤ 2 * r := by
      rw [← Real.volume_real_closedBall hr.1.le]
      exact ENNReal.toReal_mono (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
        (Measure.restrict_le_self _)
    have h1 := Real.log_le_log hpos hle
    rw [Real.log_mul two_ne_zero hr.1.ne'] at h1
    have h2 := div_le_div_of_nonpos_of_le hlogr.le h1
    rwa [add_div, div_self hlogr.ne, add_comm] at h2
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hlogr := Real.log_neg hr.1 hr.2
    have hlow : r / 2 ≤ μ₀.real (Metric.closedBall x r) := by
      have hm := ENNReal.toReal_mono (measure_ne_top μ₀ _)
        (ofReal_half_le_volume_restrict_Icc_closedBall hx hr.1 hr.2)
      rwa [ENNReal.toReal_ofReal (half_pos hr.1).le] at hm
    have h1 := Real.log_le_log (half_pos hr.1) hlow
    rw [div_eq_mul_inv, ← one_div, mul_comm, Real.log_mul (by norm_num) hr.1.ne'] at h1
    have h2 := div_le_div_of_nonpos_of_le hlogr.le h1
    rwa [add_div, div_self hlogr.ne, add_comm] at h2

private lemma tendsto_log_volume_closedBall_div_log (x : ℝ) :
    Tendsto (fun r : ℝ ↦ Real.log (volume.real (Metric.closedBall x r)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlog_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Real.log (volume.real (Metric.closedBall x r)) / Real.log r =
        1 + Real.log 2 / Real.log r := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    rw [Real.volume_real_closedBall hr.1.le, Real.log_mul two_ne_zero hr.1.ne', add_div,
      div_self (Real.log_neg hr.1 hr.2).ne, add_comm]
  rw [tendsto_congr' hlog_eq]
  simpa using tendsto_const_nhds.add
    ((tendsto_const_nhds (x := Real.log 2)).div_atBot Real.tendsto_log_nhdsGT_zero)

private lemma liminf_add_tendsto_coe {α : Type*} {F : Filter α} [NeBot F]
    {u v : α → EReal} {c : ℝ} (hv : Tendsto v F (𝓝 (c : EReal))) :
    Filter.liminf (fun x ↦ u x + v x) F = Filter.liminf u F + (c : EReal) := by
  refine le_antisymm ?_ ?_
  · have h := EReal.liminf_add_le (u := v) (v := u) (f := F)
      (by rw [hv.limsup_eq]; exact Or.inl (EReal.coe_ne_bot c))
      (by rw [hv.limsup_eq]; exact Or.inl (EReal.coe_ne_top c))
    rw [hv.limsup_eq] at h; simpa [Pi.add_def, add_comm] using h
  · have h := EReal.le_liminf_add (u := u) (v := v) (f := F); rwa [hv.liminf_eq] at h

private lemma limsup_add_tendsto_coe {α : Type*} {F : Filter α} [NeBot F]
    {u v : α → EReal} {c : ℝ} (hv : Tendsto v F (𝓝 (c : EReal))) :
    Filter.limsup (fun x ↦ u x + v x) F = Filter.limsup u F + (c : EReal) := by
  refine le_antisymm ?_ ?_
  · have h := EReal.limsup_add_le (u := u) (v := v) (f := F)
      (by rw [hv.limsup_eq]; exact Or.inr (EReal.coe_ne_top c))
      (by rw [hv.limsup_eq]; exact Or.inr (EReal.coe_ne_bot c))
    rwa [hv.limsup_eq] at h
  · have h := EReal.le_limsup_add (u := u) (v := v) (f := F); rwa [hv.liminf_eq] at h

private lemma localMultifractalDim_shift_of_tendsto_log {μ ν : Measure ℝ}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν] (q : ℝ) {x : ℝ} (hx : x ∈ ν.support)
    (hμpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.closedBall x r))
    (hμlog : Tendsto (fun r ↦ Real.log (μ.real (Metric.closedBall x r)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    lowerLocalMultifractalDim μ ν q x = lowerLocalMultifractalDim μ ν 0 x - (q : EReal) ∧
    upperLocalMultifractalDim μ ν q x = upperLocalMultifractalDim μ ν 0 x - (q : EReal) := by
  let v : ℝ → EReal := fun r ↦
    ((-q * (Real.log (μ.real (Metric.closedBall x r)) / Real.log r) : ℝ) : EReal)
  have hv_tend : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 ((-q : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp
      (by simpa using (tendsto_const_nhds (x := -q)).mul hμlog)
  have hcongr : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      localMultifractalRatio μ ν q x r = localMultifractalRatio μ ν 0 x r + v r := by
    have hball_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < ν (Metric.closedBall x r) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((Measure.mem_support_iff_forall x).mp hx (Metric.ball x r)
        (Metric.ball_mem_nhds x hr)).trans_le (measure_mono Metric.ball_subset_closedBall)
    filter_upwards [hball_pos, hμpos] with r hνr hμr
    rw [localMultifractalRatio_eq_real_of_pos_ne_top q hνr (measure_ne_top ν _) hμr
        measure_closedBall_lt_top.ne,
      localMultifractalRatio_zero_of_pos_ne_top μ hνr (measure_ne_top ν _)]
    dsimp [v]; norm_cast; ring
  rw [lowerLocalMultifractalDim_def, upperLocalMultifractalDim_def, lowerLocalMultifractalDim_def,
    upperLocalMultifractalDim_def, Filter.liminf_congr hcongr, Filter.limsup_congr hcongr,
    liminf_add_tendsto_coe hv_tend, limsup_add_tendsto_coe hv_tend]
  simp [sub_eq_add_neg]

/-- Local lower multifractal dimension at `x ∈ ν.support ∩ derangedCantorSet cfg` relative to
the Lebesgue probability measure `μ = volume.restrict (Set.Icc (0 : ℝ) 1)` on `I_∅ = [0, 1]`. -/
theorem lowerLocalMultifractalDim_derangedCantor (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0)
    (q : ℝ) {x : ℝ} (hx : x ∈ ν.support ∩ derangedCantorSet cfg) :
    lowerLocalMultifractalDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q x =
      Filter.liminf (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal) := by
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := derangedCantorSet_subset_Icc cfg hx.2
  have hshift := (localMultifractalDim_shift_of_tendsto_log
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) q hx.1
    (volume_restrict_Icc_closedBall_pos hxIcc)
    (tendsto_log_volume_restrict_Icc_closedBall_div_log hxIcc)).1
  have hνpos := (mem_support_iff_forall_cantorCylinder_pos hνC hx.2).mp hx.1
  rwa [← lower_ball_dim_eq_cylinder_derangedCantor cfg
    (volume.restrict (Set.Icc (0 : ℝ) 1)) ν hνC hx.2 hνpos] at hshift

/-- Local upper multifractal dimension at `x ∈ ν.support ∩ derangedCantorSet cfg` relative to
the Lebesgue probability measure `μ = volume.restrict (Set.Icc (0 : ℝ) 1)` on `I_∅ = [0, 1]`. -/
theorem upperLocalMultifractalDim_derangedCantor (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0)
    (q : ℝ) {x : ℝ} (hx : x ∈ ν.support ∩ derangedCantorSet cfg) :
    upperLocalMultifractalDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q x =
      Filter.limsup (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal) := by
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := derangedCantorSet_subset_Icc cfg hx.2
  have hshift := (localMultifractalDim_shift_of_tendsto_log
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) q hx.1
    (volume_restrict_Icc_closedBall_pos hxIcc)
    (tendsto_log_volume_restrict_Icc_closedBall_div_log hxIcc)).2
  have hνpos := (mem_support_iff_forall_cantorCylinder_pos hνC hx.2).mp hx.1
  rwa [← upper_ball_dim_eq_cylinder_derangedCantor cfg
    (volume.restrict (Set.Icc (0 : ℝ) 1)) ν hνC hx.2 hνpos] at hshift

/-- Ambient `volume` variant of `lowerLocalMultifractalDim_derangedCantor`. -/
theorem lowerLocalMultifractalDim_derangedCantor_volume (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0)
    (q : ℝ) {x : ℝ} (hx : x ∈ ν.support ∩ derangedCantorSet cfg) :
    lowerLocalMultifractalDim volume ν q x =
      Filter.liminf (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal) := by
  have hμpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < volume (Metric.closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.volume_closedBall]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hshift := (localMultifractalDim_shift_of_tendsto_log (μ := volume) q hx.1 hμpos
    (tendsto_log_volume_closedBall_div_log x)).1
  have hνpos := (mem_support_iff_forall_cantorCylinder_pos hνC hx.2).mp hx.1
  rwa [← lower_ball_dim_eq_cylinder_derangedCantor cfg volume ν hνC hx.2 hνpos] at hshift

/-- Ambient `volume` variant of `upperLocalMultifractalDim_derangedCantor`. -/
theorem upperLocalMultifractalDim_derangedCantor_volume (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0)
    (q : ℝ) {x : ℝ} (hx : x ∈ ν.support ∩ derangedCantorSet cfg) :
    upperLocalMultifractalDim volume ν q x =
      Filter.limsup (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal) := by
  have hμpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < volume (Metric.closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.volume_closedBall]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hshift := (localMultifractalDim_shift_of_tendsto_log (μ := volume) q hx.1 hμpos
    (tendsto_log_volume_closedBall_div_log x)).2
  have hνpos := (mem_support_iff_forall_cantorCylinder_pos hνC hx.2).mp hx.1
  rwa [← upper_ball_dim_eq_cylinder_derangedCantor cfg volume ν hνC hx.2 hνpos] at hshift

private lemma ae_mem_support_inter_derangedCantorSet {cfg : DerangedCantorConfig}
    {ν : Measure ℝ} (hνC : ν (derangedCantorSet cfg)ᶜ = 0) :
    ∀ᵐ x ∂ν, x ∈ ν.support ∩ derangedCantorSet cfg := by
  filter_upwards [Measure.support_mem_ae (μ := ν), ae_iff.mpr hνC] with x hx1 hx2
  exact ⟨hx1, hx2⟩

/-- **Example 3.1** (`main.tex:742-749`): lower $q$-multifractal Hausdorff dimension of a
probability measure supported on a deranged Cantor set relative to Lebesgue measure
`volume.restrict (Set.Icc (0 : ℝ) 1)` on `I_∅ = [0, 1]`. -/
theorem lowerMultifractalHausdorffDim_derangedCantor (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0) (q : ℝ) :
    lowerMultifractalHausdorffDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q =
      essInf (fun x ↦ Filter.liminf (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal)) ν := by
  rw [lowerMultifractalHausdorffDim_eq_essInf]
  exact essInf_congr_ae ((ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx ↦
    lowerLocalMultifractalDim_derangedCantor cfg ν hνC q hx)

/-- **Example 3.1** (`main.tex:742-749`): upper $q$-multifractal Hausdorff dimension of a
probability measure supported on a deranged Cantor set relative to Lebesgue measure
`volume.restrict (Set.Icc (0 : ℝ) 1)` on `I_∅ = [0, 1]`. -/
theorem upperMultifractalHausdorffDim_derangedCantor (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0) (q : ℝ) :
    upperMultifractalHausdorffDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q =
      essSup (fun x ↦ Filter.liminf (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal)) ν := by
  rw [upperMultifractalHausdorffDim_eq_essSup]
  exact essSup_congr_ae ((ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx ↦
    lowerLocalMultifractalDim_derangedCantor cfg ν hνC q hx)

/-- **Example 3.1** (`main.tex:750-756`): lower $q$-multifractal packing dimension of a
probability measure supported on a deranged Cantor set relative to Lebesgue measure
`volume.restrict (Set.Icc (0 : ℝ) 1)` on `I_∅ = [0, 1]`. -/
theorem lowerMultifractalPackingDim_derangedCantor (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0) (q : ℝ) :
    lowerMultifractalPackingDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q =
      essInf (fun x ↦ Filter.limsup (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal)) ν := by
  rw [lowerMultifractalPackingDim_eq_essInf]
  exact essInf_congr_ae ((ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx ↦
    upperLocalMultifractalDim_derangedCantor cfg ν hνC q hx)

/-- **Example 3.1** (`main.tex:750-756`): upper $q$-multifractal packing dimension of a
probability measure supported on a deranged Cantor set relative to Lebesgue measure
`volume.restrict (Set.Icc (0 : ℝ) 1)` on `I_∅ = [0, 1]`. -/
theorem upperMultifractalPackingDim_derangedCantor (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0) (q : ℝ) :
    upperMultifractalPackingDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q =
      essSup (fun x ↦ Filter.limsup (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal)) ν := by
  rw [upperMultifractalPackingDim_eq_essSup]
  exact essSup_congr_ae ((ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx ↦
    upperLocalMultifractalDim_derangedCantor cfg ν hνC q hx)

/-- Ambient `volume` variant of `lowerMultifractalHausdorffDim_derangedCantor`. -/
theorem lowerMultifractalHausdorffDim_derangedCantor_volume (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0) (q : ℝ) :
    lowerMultifractalHausdorffDim volume ν q =
      essInf (fun x ↦ Filter.liminf (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal)) ν := by
  rw [lowerMultifractalHausdorffDim_eq_essInf]
  exact essInf_congr_ae ((ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx ↦
    lowerLocalMultifractalDim_derangedCantor_volume cfg ν hνC q hx)

/-- Ambient `volume` variant of `upperMultifractalHausdorffDim_derangedCantor`. -/
theorem upperMultifractalHausdorffDim_derangedCantor_volume (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0) (q : ℝ) :
    upperMultifractalHausdorffDim volume ν q =
      essSup (fun x ↦ Filter.liminf (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal)) ν := by
  rw [upperMultifractalHausdorffDim_eq_essSup]
  exact essSup_congr_ae ((ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx ↦
    lowerLocalMultifractalDim_derangedCantor_volume cfg ν hνC q hx)

/-- Ambient `volume` variant of `lowerMultifractalPackingDim_derangedCantor`. -/
theorem lowerMultifractalPackingDim_derangedCantor_volume (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0) (q : ℝ) :
    lowerMultifractalPackingDim volume ν q =
      essInf (fun x ↦ Filter.limsup (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal)) ν := by
  rw [lowerMultifractalPackingDim_eq_essInf]
  exact essInf_congr_ae ((ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx ↦
    upperLocalMultifractalDim_derangedCantor_volume cfg ν hνC q hx)

/-- Ambient `volume` variant of `upperMultifractalPackingDim_derangedCantor`. -/
theorem upperMultifractalPackingDim_derangedCantor_volume (cfg : DerangedCantorConfig)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hνC : ν (derangedCantorSet cfg)ᶜ = 0) (q : ℝ) :
    upperMultifractalPackingDim volume ν q =
      essSup (fun x ↦ Filter.limsup (fun n ↦ ((Real.log (ν.real (cantorCylinder cfg x n)) /
        Real.log (cantorIntervalLength cfg (cantorWord cfg x n)) : ℝ) : EReal)) atTop -
        (q : EReal)) ν := by
  rw [upperMultifractalPackingDim_eq_essSup]
  exact essSup_congr_ae ((ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx ↦
    upperLocalMultifractalDim_derangedCantor_volume cfg ν hνC q hx)

end GeneralDimensionFormulas

/-! ### 4. Uniform Ratio `c = 1 / 3` Specialization (`main.tex:721-727, 742-756`) -/

section MiddleThirdSpecialization

/-- Uniform middle-third Cantor configuration (`c_{w,0} = c_{w,1} = 1 / 3`, `gMin = 1 / 3`). -/
noncomputable def middleThirdConfig : DerangedCantorConfig where
  ratios _ _ := 1 / 3
  cMin := 1 / 3
  gMin := 1 / 3
  hcMin := by norm_num
  hgMin := by norm_num
  hratio_ge _ _ := le_rfl
  hsum_le _ := by norm_num

@[simp]
theorem middleThirdConfig_ratios (w : List Bool) (b : Bool) :
    middleThirdConfig.ratios w b = 1 / 3 := by rfl

@[simp]
theorem middleThirdConfig_cMin : middleThirdConfig.cMin = 1 / 3 := by rfl

@[simp]
theorem middleThirdConfig_gMin : middleThirdConfig.gMin = 1 / 3 := by rfl

theorem cantorIntervalLength_middleThirdConfig (w : List Bool) :
    cantorIntervalLength middleThirdConfig w = (1 / 3 : ℝ) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      rw [cantorIntervalLength_append, middleThirdConfig_ratios, ih, List.length_append,
        List.length_singleton, pow_succ']

/-- Increment `X_{k+1}(x) = -\log_3 (\nu(I_{k+1}(x)) / \nu(I_k(x)))` (`main.tex:721`). -/
noncomputable def cantorIncrement (cfg : DerangedCantorConfig) (ν : Measure ℝ) (x : ℝ) (k : ℕ) :
    ℝ :=
  -Real.logb 3 (ν.real (cantorCylinder cfg x (k + 1)) / ν.real (cantorCylinder cfg x k))

/-- Definitional unfolding of `cantorIncrement`. -/
theorem cantorIncrement_def (cfg : DerangedCantorConfig) (ν : Measure ℝ) (x : ℝ) (k : ℕ) :
    cantorIncrement cfg ν x k =
      -Real.logb 3 (ν.real (cantorCylinder cfg x (k + 1)) / ν.real (cantorCylinder cfg x k)) := by
  have _ := cfg.hcMin; rfl

/-- Cesàro average `S_n(x) / n = (X_1(x) + ... + X_n(x)) / n` (`main.tex:725`). -/
noncomputable def cantorAverage (cfg : DerangedCantorConfig) (ν : Measure ℝ) (x : ℝ) (n : ℕ) :
    ℝ :=
  (∑ k ∈ Finset.range n, cantorIncrement cfg ν x k) / n

/-- Definitional unfolding of `cantorAverage`. -/
theorem cantorAverage_def (cfg : DerangedCantorConfig) (ν : Measure ℝ) (x : ℝ) (n : ℕ) :
    cantorAverage cfg ν x n = (∑ k ∈ Finset.range n, cantorIncrement cfg ν x k) / n := by rfl

/-- Telescoping identity `S_n(x) / n = \log \nu(I_n(x)) / \log |I_n(x)|` for `middleThirdConfig`
(`main.tex:725-727`). -/
theorem cantorAverage_middleThird_eq_log_div_log (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (x : ℝ) (n : ℕ)
    (hpos : ∀ k ≤ n, 0 < ν (cantorCylinder middleThirdConfig x k)) :
    (∑ k ∈ Finset.range n, cantorIncrement middleThirdConfig ν x k) / n =
      Real.log (ν.real (cantorCylinder middleThirdConfig x n)) /
        Real.log (cantorIntervalLength middleThirdConfig (cantorWord middleThirdConfig x n)) := by
  rw [cantorIntervalLength_middleThirdConfig, cantorWord_length]
  rcases n with _ | n
  · simp
  · have hm_pos : ∀ k ≤ n + 1, 0 < ν.real (cantorCylinder middleThirdConfig x k) := fun k hk ↦
      ENNReal.toReal_pos (hpos k hk).ne' (measure_ne_top ν _)
    have hsum : ∑ k ∈ Finset.range (n + 1), cantorIncrement middleThirdConfig ν x k =
        ∑ k ∈ Finset.range (n + 1),
          (Real.logb 3 (ν.real (cantorCylinder middleThirdConfig x k)) -
            Real.logb 3 (ν.real (cantorCylinder middleThirdConfig x (k + 1)))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [cantorIncrement_def, Real.logb_div (hm_pos (k + 1) hk).ne' (hm_pos k hk.le).ne', neg_sub]
    rw [hsum, Finset.sum_range_sub'
      (fun k ↦ Real.logb 3 (ν.real (cantorCylinder middleThirdConfig x k)))]
    have hIcc1 : ν (Set.Icc (0 : ℝ) 1) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Icc).mp
        (measure_mono_null (Set.compl_subset_compl.mpr (derangedCantorSet_subset_Icc _)) hνC)
    have hm0 : ν.real (cantorCylinder middleThirdConfig x 0) = 1 := by
      rw [cantorCylinder_zero, measureReal_def, hIcc1, ENNReal.toReal_one]
    rw [hm0, Real.logb_one, zero_sub, Real.logb, Real.log_pow, one_div, Real.log_inv]
    have hlog3 : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hlog3, hn0]

private lemma middleThird_ae_log_eq_average (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) :
    ∀ᵐ x ∂ν, ∀ n : ℕ,
      ((Real.log (ν.real (cantorCylinder middleThirdConfig x n)) /
        Real.log (cantorIntervalLength middleThirdConfig (cantorWord middleThirdConfig x n)) : ℝ) :
        EReal) = (cantorAverage middleThirdConfig ν x n : EReal) := by
  refine (ae_mem_support_inter_derangedCantorSet hνC).mono fun x hx n ↦ ?_
  have hνpos := (mem_support_iff_forall_cantorCylinder_pos hνC hx.2).mp hx.1
  rw [cantorAverage_def, cantorAverage_middleThird_eq_log_div_log ν hνC x n (fun k _ ↦ hνpos k)]

/-- **Example 3.1** (`main.tex:742-749`): specialized lower $q$-multifractal Hausdorff dimension
formula in terms of `S_n / n` relative to `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem lowerMultifractalHausdorffDim_middleThird (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (q : ℝ) :
    lowerMultifractalHausdorffDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q =
      essInf (fun x ↦ Filter.liminf (fun n ↦ (cantorAverage middleThirdConfig ν x n : EReal))
        atTop - (q : EReal)) ν := by
  rw [lowerMultifractalHausdorffDim_derangedCantor middleThirdConfig ν hνC q]
  exact essInf_congr_ae ((middleThird_ae_log_eq_average ν hνC).mono fun x hx ↦
    congrArg (· - (q : EReal)) (Filter.liminf_congr (Filter.Eventually.of_forall hx)))

/-- **Example 3.1** (`main.tex:742-749`): specialized upper $q$-multifractal Hausdorff dimension
formula in terms of `S_n / n` relative to `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem upperMultifractalHausdorffDim_middleThird (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (q : ℝ) :
    upperMultifractalHausdorffDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q =
      essSup (fun x ↦ Filter.liminf (fun n ↦ (cantorAverage middleThirdConfig ν x n : EReal))
        atTop - (q : EReal)) ν := by
  rw [upperMultifractalHausdorffDim_derangedCantor middleThirdConfig ν hνC q]
  exact essSup_congr_ae ((middleThird_ae_log_eq_average ν hνC).mono fun x hx ↦
    congrArg (· - (q : EReal)) (Filter.liminf_congr (Filter.Eventually.of_forall hx)))

/-- **Example 3.1** (`main.tex:750-756`): specialized lower $q$-multifractal packing dimension
formula in terms of `S_n / n` relative to `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem lowerMultifractalPackingDim_middleThird (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (q : ℝ) :
    lowerMultifractalPackingDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q =
      essInf (fun x ↦ Filter.limsup (fun n ↦ (cantorAverage middleThirdConfig ν x n : EReal))
        atTop - (q : EReal)) ν := by
  rw [lowerMultifractalPackingDim_derangedCantor middleThirdConfig ν hνC q]
  exact essInf_congr_ae ((middleThird_ae_log_eq_average ν hνC).mono fun x hx ↦
    congrArg (· - (q : EReal)) (Filter.limsup_congr (Filter.Eventually.of_forall hx)))

/-- **Example 3.1** (`main.tex:750-756`): specialized upper $q$-multifractal packing dimension
formula in terms of `S_n / n` relative to `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem upperMultifractalPackingDim_middleThird (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (q : ℝ) :
    upperMultifractalPackingDim (volume.restrict (Set.Icc (0 : ℝ) 1)) ν q =
      essSup (fun x ↦ Filter.limsup (fun n ↦ (cantorAverage middleThirdConfig ν x n : EReal))
        atTop - (q : EReal)) ν := by
  rw [upperMultifractalPackingDim_derangedCantor middleThirdConfig ν hνC q]
  exact essSup_congr_ae ((middleThird_ae_log_eq_average ν hνC).mono fun x hx ↦
    congrArg (· - (q : EReal)) (Filter.limsup_congr (Filter.Eventually.of_forall hx)))

/-- Ambient `volume` variant of `lowerMultifractalHausdorffDim_middleThird`. -/
theorem lowerMultifractalHausdorffDim_middleThird_volume (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (q : ℝ) :
    lowerMultifractalHausdorffDim volume ν q =
      essInf (fun x ↦ Filter.liminf (fun n ↦ (cantorAverage middleThirdConfig ν x n : EReal))
        atTop - (q : EReal)) ν := by
  rw [lowerMultifractalHausdorffDim_derangedCantor_volume middleThirdConfig ν hνC q]
  exact essInf_congr_ae ((middleThird_ae_log_eq_average ν hνC).mono fun x hx ↦
    congrArg (· - (q : EReal)) (Filter.liminf_congr (Filter.Eventually.of_forall hx)))

/-- Ambient `volume` variant of `upperMultifractalHausdorffDim_middleThird`. -/
theorem upperMultifractalHausdorffDim_middleThird_volume (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (q : ℝ) :
    upperMultifractalHausdorffDim volume ν q =
      essSup (fun x ↦ Filter.liminf (fun n ↦ (cantorAverage middleThirdConfig ν x n : EReal))
        atTop - (q : EReal)) ν := by
  rw [upperMultifractalHausdorffDim_derangedCantor_volume middleThirdConfig ν hνC q]
  exact essSup_congr_ae ((middleThird_ae_log_eq_average ν hνC).mono fun x hx ↦
    congrArg (· - (q : EReal)) (Filter.liminf_congr (Filter.Eventually.of_forall hx)))

/-- Ambient `volume` variant of `lowerMultifractalPackingDim_middleThird`. -/
theorem lowerMultifractalPackingDim_middleThird_volume (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (q : ℝ) :
    lowerMultifractalPackingDim volume ν q =
      essInf (fun x ↦ Filter.limsup (fun n ↦ (cantorAverage middleThirdConfig ν x n : EReal))
        atTop - (q : EReal)) ν := by
  rw [lowerMultifractalPackingDim_derangedCantor_volume middleThirdConfig ν hνC q]
  exact essInf_congr_ae ((middleThird_ae_log_eq_average ν hνC).mono fun x hx ↦
    congrArg (· - (q : EReal)) (Filter.limsup_congr (Filter.Eventually.of_forall hx)))

/-- Ambient `volume` variant of `upperMultifractalPackingDim_middleThird`. -/
theorem upperMultifractalPackingDim_middleThird_volume (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνC : ν (derangedCantorSet middleThirdConfig)ᶜ = 0) (q : ℝ) :
    upperMultifractalPackingDim volume ν q =
      essSup (fun x ↦ Filter.limsup (fun n ↦ (cantorAverage middleThirdConfig ν x n : EReal))
        atTop - (q : EReal)) ν := by
  rw [upperMultifractalPackingDim_derangedCantor_volume middleThirdConfig ν hνC q]
  exact essSup_congr_ae ((middleThird_ae_log_eq_average ν hνC).mono fun x hx ↦
    congrArg (· - (q : EReal)) (Filter.limsup_congr (Filter.Eventually.of_forall hx)))

end MiddleThirdSpecialization

/-! ### 5. Non-`c = 1 / 3` Divergence of `S_n / n` and Joint Non-Vacuity Witness -/

section WitnessesAndCounterexamples

private lemma cantorIntervalBounds_replicate_false_fst (cfg : DerangedCantorConfig) (n : ℕ) :
    (cantorIntervalBounds cfg (List.replicate n false)).fst = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ', cantorIntervalBounds_append_false]
      exact ih

private lemma cantorIntervalBounds_replicate_true_snd (cfg : DerangedCantorConfig) (n : ℕ) :
    (cantorIntervalBounds cfg (List.replicate n true)).snd = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ', cantorIntervalBounds_append_true]
      exact ih

private lemma zero_mem_derangedCantorSet (cfg : DerangedCantorConfig) :
    (0 : ℝ) ∈ derangedCantorSet cfg := by
  rw [mem_derangedCantorSet_iff]
  refine fun n ↦ ⟨List.replicate n false, List.length_replicate, ?_⟩
  rw [mem_cantorInterval_iff]
  have hfst := cantorIntervalBounds_replicate_false_fst cfg n
  have hlen := cantorIntervalLength_pos cfg (List.replicate n false)
  rw [cantorIntervalLength_def] at hlen
  exact ⟨hfst.le, by linarith⟩

private lemma one_mem_derangedCantorSet (cfg : DerangedCantorConfig) :
    (1 : ℝ) ∈ derangedCantorSet cfg := by
  rw [mem_derangedCantorSet_iff]
  refine fun n ↦ ⟨List.replicate n true, List.length_replicate, ?_⟩
  rw [mem_cantorInterval_iff]
  have hsnd := cantorIntervalBounds_replicate_true_snd cfg n
  have hlen := cantorIntervalLength_pos cfg (List.replicate n true)
  rw [cantorIntervalLength_def] at hlen
  exact ⟨by linarith, hsnd.ge⟩

/-- Symmetric two-point probability measure `((1/2) δ_0 + (1/2) δ_1)` supported on `{0, 1} ⊆ C`. -/
noncomputable def twoPointCantorMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private lemma twoPointCantorMeasure_def :
    twoPointCantorMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := rfl

private lemma isProbabilityMeasure_twoPointCantorMeasure :
    IsProbabilityMeasure twoPointCantorMeasure := by
  refine ⟨?_⟩
  simp [twoPointCantorMeasure_def, ENNReal.inv_two_add_inv_two]

private lemma twoPointCantorMeasure_compl_derangedCantorSet_eq_zero (cfg : DerangedCantorConfig) :
    twoPointCantorMeasure (derangedCantorSet cfg)ᶜ = 0 := by
  have h0 : (0 : ℝ) ∉ (derangedCantorSet cfg)ᶜ := by simp [zero_mem_derangedCantorSet cfg]
  have h1 : (1 : ℝ) ∉ (derangedCantorSet cfg)ᶜ := by simp [one_mem_derangedCantorSet cfg]
  simp [twoPointCantorMeasure_def, h0, h1]

/-- Uniform quarter-contraction Cantor configuration (`c_{w,0} = c_{w,1} = 1 / 4`, `gMin = 1 / 2`)
witnessing that the `-log_3` average `S_n / n` does not equal `log ν(I_n) / log |I_n|` when
`c ≠ 1 / 3`. -/
noncomputable def quarterConfig : DerangedCantorConfig where
  ratios _ _ := 1 / 4
  cMin := 1 / 4
  gMin := 1 / 2
  hcMin := by norm_num
  hgMin := by norm_num
  hratio_ge _ _ := le_rfl
  hsum_le _ := by norm_num

private lemma quarterConfig_ratios (w : List Bool) (b : Bool) : quarterConfig.ratios w b = 1 / 4 :=
  rfl

/-- When `c ≠ 1 / 3` (specifically `quarterConfig` with `c = 1 / 4` and `twoPointCantorMeasure`),
the `-log_3` Cesàro average `S_1(0) / 1` differs from `log ν(I_1(0)) / log |I_1(0)|`, explaining
why Example 3.1 separates general `cfg` from the `c = 1 / 3` `middleThirdConfig` specialization. -/
theorem example3_1_cantorAverage_ne_of_quarterConfig :
    cantorAverage quarterConfig twoPointCantorMeasure 0 1 ≠
      Real.log (twoPointCantorMeasure.real (cantorCylinder quarterConfig 0 1)) /
        Real.log (cantorIntervalLength quarterConfig (cantorWord quarterConfig 0 1)) := by
  have hw1 : cantorWord quarterConfig 0 1 = [false] := by
    refine (eq_cantorWord_of_mem (zero_mem_derangedCantorSet quarterConfig)
      List.length_singleton ?_).symm
    rw [mem_cantorInterval_iff]
    have hb : cantorIntervalBounds quarterConfig [false] = (0, 1 / 4) := by
      simpa [quarterConfig_ratios] using cantorIntervalBounds_append_false quarterConfig []
    rw [hb]; norm_num
  have hcyl1 : cantorCylinder quarterConfig 0 1 = Set.Icc (0 : ℝ) (1 / 4) := by
    rw [cantorCylinder_def, hw1, cantorInterval_def]
    have hb : cantorIntervalBounds quarterConfig [false] = (0, 1 / 4) := by
      simpa [quarterConfig_ratios] using cantorIntervalBounds_append_false quarterConfig []
    rw [hb]
  have hm0 : twoPointCantorMeasure.real (cantorCylinder quarterConfig 0 0) = 1 := by
    rw [cantorCylinder_zero, measureReal_def, twoPointCantorMeasure_def]
    simp [ENNReal.inv_two_add_inv_two]
  have hm1 : twoPointCantorMeasure.real (cantorCylinder quarterConfig 0 1) = 1 / 2 := by
    rw [hcyl1, measureReal_def, twoPointCantorMeasure_def]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc]
    rw [Set.indicator_of_mem (by norm_num), Set.indicator_of_notMem (by norm_num)]
    norm_num
  have hlen1 : cantorIntervalLength quarterConfig (cantorWord quarterConfig 0 1) = 1 / 4 := by
    rw [hw1, show ([false] : List Bool) = [] ++ [false] from rfl, cantorIntervalLength_append,
      cantorIntervalLength_nil, quarterConfig_ratios, mul_one]
  have havg : cantorAverage quarterConfig twoPointCantorMeasure 0 1 = Real.log 2 / Real.log 3 := by
    rw [cantorAverage_def, Finset.sum_range_one, cantorIncrement_def, hm0, hm1, div_one,
      Nat.cast_one, div_one, Real.logb, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, neg_div,
      neg_neg]
  have hrhs : Real.log (twoPointCantorMeasure.real (cantorCylinder quarterConfig 0 1)) /
      Real.log (cantorIntervalLength quarterConfig (cantorWord quarterConfig 0 1)) = 1 / 2 := by
    rw [hm1, hlen1, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have hlog2 : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    field_simp [hlog2]
  rw [havg, hrhs]
  intro h
  have hlog3 : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmul : (2 : ℝ) * Real.log 2 = Real.log 3 := by
    have hmul_eq := congrArg (· * (2 * Real.log 3)) h
    field_simp [hlog3] at hmul_eq
    linarith
  rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow] at hmul
  have hinj : ((2 : ℝ) ^ 2) = (3 : ℝ) := Real.log_injOn_pos (by norm_num) (by norm_num) hmul
  norm_num at hinj

/-- Joint non-vacuity witness for Example 3.1 (`middleThirdConfig` and `quarterConfig`), verifying
simultaneously that `twoPointCantorMeasure` satisfies all hypotheses of
`lowerMultifractalHausdorffDim_middleThird`, `upperMultifractalPackingDim_middleThird`,
`lowerMultifractalHausdorffDim_derangedCantor`, and `upperMultifractalPackingDim_derangedCantor`
for every `q : ℝ`. -/
theorem example3_1_joint_nonvacuity_witness (q : ℝ) :
    IsProbabilityMeasure twoPointCantorMeasure ∧
      twoPointCantorMeasure (derangedCantorSet middleThirdConfig)ᶜ = 0 ∧
      twoPointCantorMeasure (derangedCantorSet quarterConfig)ᶜ = 0 ∧
      lowerMultifractalHausdorffDim (volume.restrict (Set.Icc (0 : ℝ) 1))
        twoPointCantorMeasure q =
        essInf (fun x ↦ Filter.liminf (fun n ↦
          (cantorAverage middleThirdConfig twoPointCantorMeasure x n : EReal)) atTop -
          (q : EReal)) twoPointCantorMeasure ∧
      upperMultifractalPackingDim (volume.restrict (Set.Icc (0 : ℝ) 1))
        twoPointCantorMeasure q =
        essSup (fun x ↦ Filter.limsup (fun n ↦
          (cantorAverage middleThirdConfig twoPointCantorMeasure x n : EReal)) atTop -
          (q : EReal)) twoPointCantorMeasure ∧
      lowerMultifractalHausdorffDim (volume.restrict (Set.Icc (0 : ℝ) 1))
        twoPointCantorMeasure q =
        essInf (fun x ↦ Filter.liminf (fun n ↦
          ((Real.log (twoPointCantorMeasure.real (cantorCylinder quarterConfig x n)) /
            Real.log (cantorIntervalLength quarterConfig
              (cantorWord quarterConfig x n)) : ℝ) : EReal)) atTop -
          (q : EReal)) twoPointCantorMeasure := by
  have hprob : IsProbabilityMeasure twoPointCantorMeasure :=
    isProbabilityMeasure_twoPointCantorMeasure
  exact ⟨hprob,
    twoPointCantorMeasure_compl_derangedCantorSet_eq_zero middleThirdConfig,
    twoPointCantorMeasure_compl_derangedCantorSet_eq_zero quarterConfig,
    lowerMultifractalHausdorffDim_middleThird twoPointCantorMeasure
      (twoPointCantorMeasure_compl_derangedCantorSet_eq_zero middleThirdConfig) q,
    upperMultifractalPackingDim_middleThird twoPointCantorMeasure
      (twoPointCantorMeasure_compl_derangedCantorSet_eq_zero middleThirdConfig) q,
    lowerMultifractalHausdorffDim_derangedCantor quarterConfig twoPointCantorMeasure
      (twoPointCantorMeasure_compl_derangedCantorSet_eq_zero quarterConfig) q⟩

end WitnessesAndCounterexamples

end Papers.arxiv_1806_04636

end
