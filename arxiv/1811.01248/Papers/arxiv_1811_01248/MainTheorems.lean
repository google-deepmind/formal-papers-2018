module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01248.MainTheoremsEnc
public import Papers.arxiv_1811_01248.TrieLowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Compressed Multiple Pattern Matching (Theorems 1 and 2)

This module proves the two headline theorems of Dmitry Kosolobov and Nikita Sivukhin,
*Compressed Multiple Pattern Matching* (`arXiv:1811.01248`), together with unconditional
non-degenerate joint-hypothesis witnesses:

* **Theorem 1** (`theorem_compact_tree`, `main.tex:337-344`): for any constants `ε ∈ (0, 2)`,
  `δ < 1`, `α ∈ (0, 1)`, and any dictionary `D` of `d` distinct patterns over `[0..σ)` with
  `σ ≤ m^δ` (`m = trieEdgeCount D` sufficiently large), `encodeAhoCore true` occupies at most
  `m · H_k(T(D)) + 1.443 · m + ε · m + O(d · log₂(2m / d) + d)` bits (and `O(d · log₂(m / d))`
  when `2 · d ≤ m`) simultaneously for all `0 ≤ k ≤ max 0 (α · log_σ m - 2)`, while the fixed
  Word-RAM program `ahoCompactStmt` finds all occurrences in any text `T` in `O(|T| + occ)` time
  using `3 · max 1 ⌊√m⌋ + 5` scratch words.
* **Theorem 2** (`theorem_main_theorem2`, `main.tex:352-358`): for any constant `ε ∈ (0, 2)` and
  `d = o(m)` (with `σ ≤ 2^m`; plus `theorem_main_theorem2_unconditional` for arbitrary `σ ≥ 2`
  with the explicit self-delimiting `+ O(log₂ log₂ σ)` header term), `encodeAhoCore false`
  occupies at most `L(σ, m) + ε · m` bits where `L(σ, m) = trieLowerBound σ m` is a proven
  worst-case lower bound (`trie_mpm_space_lower_bound`), while `ahoOptimalStmt` finds all
  occurrences in `O(|T| + occ)` Word-RAM time.
* Concrete Figure 1 dictionary witness (`fig1Dict`) and unconditional asymptotic joint-hypothesis
  witnesses for Theorems 1 and 2 (`theorem_compact_tree_nonvacuous_witness`,
  `theorem_main_theorem2_nonvacuous_witness`).

## Main definitions

* `Papers.arxiv_1811_01248.fig1Dict`: the concrete 6-pattern, 12-edge binary dictionary
  `{aaba, aabb, aba, b, ba, bbbb}` from Figure 1 (`main.tex:160`).

## Main results

* `Papers.arxiv_1811_01248.theorem_compact_tree`: Theorem 1 (`main.tex:337-344`).
* `Papers.arxiv_1811_01248.theorem_compact_tree_of_two_mul_le`: Corollary with exact
  `O(d · log₂(m / d))` bound when `2 · d ≤ m`.
* `Papers.arxiv_1811_01248.theorem_main_theorem2`: Theorem 2 (`main.tex:352-358`).
* `Papers.arxiv_1811_01248.theorem_main_theorem2_unconditional`: arbitrary-`σ` variant with
  explicit `+ O(log₂ log₂ σ)` self-delimiting header term.
* `Papers.arxiv_1811_01248.theorem_compact_tree_nonvacuous_witness` and
  `Papers.arxiv_1811_01248.theorem_main_theorem2_nonvacuous_witness`: unconditional
  non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_1811_01248

open Finset Cslib.WordRAM Cslib.Algorithms.Lean.AhoCorasick

/-! ## Elementary real-logarithm and dictionary-cardinality bounds -/

private theorem logb_two_le_two_mul {u : ℝ} (hu : 0 < u) : Real.logb 2 u ≤ 2 * u := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h1; exact h1
  have hln : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu]
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  nlinarith

private theorem logb_two_le_four_sqrt {u : ℝ} (hu : 0 < u) :
    Real.logb 2 u ≤ 4 * Real.sqrt u := by
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have h1 : Real.logb 2 u = 2 * Real.logb 2 (Real.sqrt u) := by
    conv_lhs => rw [← hsq]
    rw [Real.logb_pow]; norm_num
  have h2 := logb_two_le_two_mul hs_pos
  linarith

private theorem nat_log2_le_logb (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast two_pow_log_le hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

private theorem logb_le_nat_log2_succ (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hlt.le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact_mod_cast hlog

private theorem logb_sublinear_nat {ε : ℝ} (hε : 0 < ε) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → C * (Real.logb 2 ((m : ℝ) + 16) + 1) ≤ ε * (m : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((8 * C + 1) / ε)
  refine ⟨max (K ^ 2) 16, fun m hm => ?_⟩
  have hm16 : 16 ≤ m := (le_max_right _ _).trans hm
  have hmK2 : K ^ 2 ≤ m := (le_max_left _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm16_le : (m : ℝ) + 16 ≤ 2 * (m : ℝ) := by
    have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
    linarith
  have hlog_le : Real.logb 2 ((m : ℝ) + 16) + 1 ≤ 8 * Real.sqrt (m : ℝ) := by
    have h1 := logb_two_le_four_sqrt (show (0 : ℝ) < (m : ℝ) + 16 by linarith)
    have h2 : Real.sqrt ((m : ℝ) + 16) ≤ Real.sqrt (2 * (m : ℝ)) := Real.sqrt_le_sqrt hm16_le
    have h3 : Real.sqrt (2 * (m : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    have h4 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hm_pos.le]
      have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
      linarith
    have h3' : Real.sqrt (2 * (m : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    linarith
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) hm_pos.le]
    exact_mod_cast hmK2
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hK_gt : (8 * C + 1) / ε < Real.sqrt (m : ℝ) := lt_of_lt_of_le hK hK_le_sqrt
  have hmul : 8 * C < ε * Real.sqrt (m : ℝ) := by
    have h1 := (div_lt_iff₀ hε).mp hK_gt
    linarith
  calc C * (Real.logb 2 ((m : ℝ) + 16) + 1)
      ≤ C * (8 * Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hC
    _ = (8 * C) * Real.sqrt (m : ℝ) := by ring
    _ ≤ (ε * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_right hmul.le hsqrt_pos.le
    _ = ε * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
    _ = ε * (m : ℝ) := by rw [Real.mul_self_sqrt hm_pos.le]

private theorem r_mul_logb_div_le_d_mul_logb {r d m : ℕ}
    (hr : 1 ≤ r) (hrd : r ≤ d) (hdm : d ≤ m + 1) (hm : 1 ≤ m) :
    (r : ℝ) * Real.logb 2 (((m : ℝ) + 1) / (r : ℝ)) ≤
      (d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) + 2 * (d : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hr.trans hrd)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have h2md_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos, one_mul]
    have : d ≤ 2 * m := by omega
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) :=
    Real.logb_nonneg (by norm_num) h2md_ge1
  have hfac : ((m : ℝ) + 1) / (r : ℝ) =
      (2 * (m : ℝ) / (d : ℝ)) * (((m : ℝ) + 1) * (d : ℝ) / (2 * (m : ℝ) * (r : ℝ))) := by
    field_simp [hr_pos.ne', hd_pos.ne', hm_pos.ne']
  rw [hfac, Real.logb_mul (by positivity) (by positivity)]
  have h2 := logb_two_le_two_mul
    (show (0 : ℝ) < ((m : ℝ) + 1) * (d : ℝ) / (2 * (m : ℝ) * (r : ℝ)) by positivity)
  have hmul_r : (r : ℝ) * Real.logb 2 (((m : ℝ) + 1) * (d : ℝ) / (2 * (m : ℝ) * (r : ℝ))) ≤
      2 * (d : ℝ) := by
    have h3 : (r : ℝ) * (2 * (((m : ℝ) + 1) * (d : ℝ) / (2 * (m : ℝ) * (r : ℝ)))) =
        (((m : ℝ) + 1) / (m : ℝ)) * (d : ℝ) := by
      field_simp [hr_pos.ne', hm_pos.ne']
    have h4 : ((m : ℝ) + 1) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_pos]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 hr_pos.le
    rw [h3] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right h4 hd_pos.le)
  have hrd_R : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrd
  have hmul_1 : (r : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) ≤
      (d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) :=
    mul_le_mul_of_nonneg_right hrd_R hlog_nn
  nlinarith

private theorem toFinset_card_bounds {σ : ℕ} (D : List (List (Fin σ)))
    (hm : 1 ≤ trieEdgeCount D) :
    1 ≤ D.toFinset.card ∧ D.toFinset.card ≤ trieEdgeCount D + 1 := by
  have hne : D ≠ [] := by
    intro h; subst h; rw [trieEdgeCount_nil] at hm; omega
  have h1 : 1 ≤ D.toFinset.card := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil D hne
    exact Finset.card_pos.mpr ⟨p, List.mem_toFinset.mpr hp⟩
  have hsub : D.toFinset ⊆ trieNodes D := fun p hp =>
    (mem_trieNodes_iff (D := D)).mpr (isNode_of_mem (List.mem_toFinset.mp hp))
  have h2 : D.toFinset.card ≤ trieEdgeCount D + 1 :=
    (Finset.card_le_card hsub).trans_eq (card_trieNodes_eq_succ D)
  exact ⟨h1, h2⟩

private theorem popcount_flagBit_le_toFinset {σ : ℕ} (D : List (List (Fin σ))) :
    popcount (flagBit D) ≤ D.toFinset.card := by
  rw [popcount_eq_card_filter]
  let S := Finset.univ.filter fun v : Fin (trieEdgeCount D + 1) => flagBit D v = true
  have hsub : S.image (istr D) ⊆ D.toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    exact List.mem_toFinset.mpr ((flagBit_eq_true_iff D v).mp (Finset.mem_filter.mp hv).2).2
  have hinj : Set.InjOn (istr D) (S : Set (Fin (trieEdgeCount D + 1))) :=
    fun _ _ _ _ h => istr_injective D h
  calc S.card = (S.image (istr D)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ D.toFinset.card := Finset.card_le_card hsub

private theorem reportTree_internalVertices_card_le_toFinset {σ : ℕ} (D : List (List (Fin σ))) :
    (reportTree D).internalVertices.card ≤ D.toFinset.card := by
  by_cases hD : D = []
  · subst hD
    have hle := reportTree_internalVertices_card_le ([] : List (List (Fin σ)))
    have h0 : (reportTree ([] : List (List (Fin σ)))).internalVertices.card = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using hle)
    rw [h0]; exact Nat.zero_le _
  · have hD_ne : D.toFinset.Nonempty := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil D hD
      exact ⟨p, List.mem_toFinset.mpr hp⟩
    obtain ⟨pMax, hpMax_mem, hpMax_ge⟩ := Finset.exists_max_image D.toFinset List.length hD_ne
    have hsub : (reportTree D).internalVertices ⊆
        insert 0 ((D.toFinset.erase pMax).attach.image fun p =>
          num D p.val (isNode_of_mem (List.mem_toFinset.mp (Finset.mem_of_mem_erase p.2)))) := by
      intro u hu
      obtain ⟨v, hv_pos, hv_eq⟩ := ((reportTree D).mem_internalVertices_iff u).mp hu
      have hv_ne : istr D v ≠ [] := fun hnil => by
        have hv0 : v = 0 := istr_injective D (by rw [hnil, istr_zero])
        rw [hv0] at hv_pos; exact lt_irrefl 0 hv_pos
      have hu_eq : istr D u = reportLink D (istr D v) := by
        rw [← hv_eq, reportTree_parent, istr_num]
      rcases reportLink_mem_or_nil D (istr D v) with hnil | hmemD
      · rw [hnil] at hu_eq
        have hu0 : u = 0 := istr_injective D (by rw [hu_eq, istr_zero])
        exact hu0 ▸ Finset.mem_insert_self _ _
      · have hne_max : istr D u ≠ pMax := by
          intro heq
          have hlt := length_reportLink_lt D hv_ne
          rw [← hu_eq, heq] at hlt
          have hle : (istr D v).length ≤ pMax.length := by
            rcases isNode_istr D v with h0 | ⟨q, hqD, hpre⟩
            · exact absurd h0 hv_ne
            · exact hpre.length_le.trans (hpMax_ge q (List.mem_toFinset.mpr hqD))
          omega
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
        refine ⟨⟨istr D u, Finset.mem_erase.mpr ⟨hne_max, List.mem_toFinset.mpr (hu_eq ▸ hmemD)⟩⟩,
          Finset.mem_attach _ _, num_istr D u⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (0 : Fin (trieEdgeCount D + 1))
      ((D.toFinset.erase pMax).attach.image fun p =>
        num D p.val (isNode_of_mem (List.mem_toFinset.mp (Finset.mem_of_mem_erase p.2))))
    have h3 : ((D.toFinset.erase pMax).attach.image fun p =>
        num D p.val (isNode_of_mem (List.mem_toFinset.mp (Finset.mem_of_mem_erase p.2)))).card ≤
        (D.toFinset.erase pMax).card := by
      simpa [Finset.card_attach] using Finset.card_image_le
        (s := (D.toFinset.erase pMax).attach)
        (f := fun p => num D p.val
          (isNode_of_mem (List.mem_toFinset.mp (Finset.mem_of_mem_erase p.2))))
    rw [Finset.card_erase_of_mem hpMax_mem] at h3
    have hpos := Finset.card_pos.mpr hD_ne
    omega

/-! ## Component asymptotic space bounds (`flag`, `reportTree`, `failureTree`) -/

private theorem rrrOverhead_flag_sublinear {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m r : ℕ, M₀ ≤ m → r ≤ m + 1 → rrrOverhead (m + 1) r ≤ ε * (m : ℝ) := by
  obtain ⟨M₁, hM₁⟩ := rrrOverhead_sublinear (ε / 4) (by linarith)
  set C_small : ℝ :=
    700000000 * (M₁ : ℝ) * (Real.logb 2 ((Nat.log 2 M₁ : ℝ) + 4)) ^ 2 + (rrrConst : ℝ)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 * (C_small + 1) / ε)
  obtain ⟨M₃, hM₃⟩ := logb_sublinear_nat (ε := ε / 4) (by linarith) 60 (by norm_num)
  refine ⟨max (max M₁ M₂) (max M₃ 4), fun m r hm hr => ?_⟩
  have hm4 : 4 ≤ m := (le_max_right M₃ 4).trans ((le_max_right _ _).trans hm)
  have hmM2 : M₂ ≤ m := (le_max_right M₁ M₂).trans ((le_max_left _ _).trans hm)
  have hmM3 : M₃ ≤ m := (le_max_left M₃ 4).trans ((le_max_right _ _).trans hm)
  have hll : 60 * Real.logb 2 (Real.logb 2 (((m + 1 : ℕ) : ℝ) + 16) + 4) ≤ (ε / 4) * (m : ℝ) := by
    have h1 : Real.logb 2 (((m + 1 : ℕ) : ℝ) + 16) + 4 ≤ (m : ℝ) + 16 := by
      have hx : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 16) / 16 := by positivity
      have heq : ((m + 1 : ℕ) : ℝ) + 16 = 16 * ((((m + 1 : ℕ) : ℝ) + 16) / 16) := by ring
      have h16 : Real.logb 2 (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
      have hlog16 : Real.logb 2 (((m + 1 : ℕ) : ℝ) + 16) ≤
          4 + 2 * ((((m + 1 : ℕ) : ℝ) + 16) / 16) := by
        have hle := logb_two_le_two_mul hx
        conv_lhs => rw [heq, Real.logb_mul (by norm_num) hx.ne', h16]
        linarith only [hle]
      push_cast at hlog16 ⊢
      have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      linarith only [hlog16, hm4R]
    have h2 : Real.logb 2 (Real.logb 2 (((m + 1 : ℕ) : ℝ) + 16) + 4) ≤
        Real.logb 2 ((m : ℝ) + 16) + 1 := by
      have hpos : 0 < Real.logb 2 (((m + 1 : ℕ) : ℝ) + 16) + 4 := by
        have : 0 ≤ Real.logb 2 (((m + 1 : ℕ) : ℝ) + 16) :=
          Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)])
        linarith
      linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos h1]
    have h3 := hM₃ m hmM3
    linarith
  have hmain : 700000000 * (r : ℝ) * (Real.logb 2 ((Nat.log 2 r : ℝ) + 4)) ^ 2 /
      Real.sqrt ((Nat.log 2 r : ℝ) + 4) + (rrrConst : ℝ) ≤ (3 * ε / 4) * (m : ℝ) := by
    by_cases hrM1 : M₁ ≤ r
    · have h1 := hM₁ r hrM1
      have hr_le : (r : ℝ) ≤ 2 * (m : ℝ) := by
        have : r ≤ 2 * m := by omega
        exact_mod_cast this
      nlinarith
    · have hr_le : r ≤ M₁ := by omega
      have hlog_mono : Nat.log 2 r ≤ Nat.log 2 M₁ := Nat.log_mono_right hr_le
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((Nat.log 2 r : ℝ) + 4) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)]
      have hnum_le : 700000000 * (r : ℝ) * (Real.logb 2 ((Nat.log 2 r : ℝ) + 4)) ^ 2 ≤
          700000000 * (M₁ : ℝ) * (Real.logb 2 ((Nat.log 2 M₁ : ℝ) + 4)) ^ 2 := by
        have h1 : (r : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hr_le
        have h2 : (Nat.log 2 r : ℝ) + 4 ≤ (Nat.log 2 M₁ : ℝ) + 4 := by
          have : (Nat.log 2 r : ℝ) ≤ (Nat.log 2 M₁ : ℝ) := by exact_mod_cast hlog_mono
          linarith
        have h3 : Real.logb 2 ((Nat.log 2 r : ℝ) + 4) ≤ Real.logb 2 ((Nat.log 2 M₁ : ℝ) + 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
        have h4 : 0 ≤ Real.logb 2 ((Nat.log 2 r : ℝ) + 4) :=
          Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)])
        have h5 : (Real.logb 2 ((Nat.log 2 r : ℝ) + 4)) ^ 2 ≤
            (Real.logb 2 ((Nat.log 2 M₁ : ℝ) + 4)) ^ 2 := pow_le_pow_left₀ h4 h3 2
        gcongr
      have hdiv_le : 700000000 * (r : ℝ) * (Real.logb 2 ((Nat.log 2 r : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 r : ℝ) + 4) ≤
          700000000 * (r : ℝ) * (Real.logb 2 ((Nat.log 2 r : ℝ) + 4)) ^ 2 :=
        div_le_self (by positivity) hsq_ge1
      have hC_le : C_small ≤ (ε / 4) * (m : ℝ) := by
        have hm_gt : 4 * (C_small + 1) / ε < (m : ℝ) :=
          lt_of_lt_of_le hM₂ (by exact_mod_cast hmM2)
        have hmul := (div_lt_iff₀ hε).mp hm_gt
        linarith
      have hC_nn : 0 ≤ C_small := by dsimp [C_small]; positivity
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      dsimp only [C_small] at hC_le
      nlinarith
  rw [rrrOverhead_eq]
  linarith

private theorem flag_and_rep_space_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ {σ : ℕ} (D : List (List (Fin σ))), M₀ ≤ trieEdgeCount D →
      ((ahoFlagPayload D).length : ℝ) + ((ahoRepPayload D).length : ℝ) ≤
        800000020 * ((D.toFinset.card : ℝ) *
          Real.logb 2 (2 * (trieEdgeCount D : ℝ) / (D.toFinset.card : ℝ)) +
          (D.toFinset.card : ℝ)) + ε * (trieEdgeCount D : ℝ) := by
  obtain ⟨M₁, hM₁⟩ := rrrOverhead_flag_sublinear (ε := ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := ultraTreeOverhead_sublinear (ε / 4) (by linarith)
  refine ⟨max (max M₁ M₂) 2, fun {σ} D hm => ?_⟩
  set m := trieEdgeCount D
  set d := D.toFinset.card
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := by omega
  have hmM1 : M₁ ≤ m := (le_max_left M₁ M₂).trans ((le_max_left _ _).trans hm)
  have hmM2 : M₂ ≤ m := (le_max_right M₁ M₂).trans ((le_max_left _ _).trans hm)
  obtain ⟨hd1, hdm1⟩ := toFinset_card_bounds D hm1
  have h2md_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd1), one_mul]
    have : d ≤ 2 * m := by omega
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) :=
    Real.logb_nonneg (by norm_num) h2md_ge1
  -- Flag bitvector bound
  have hfl_raw := ahoFlagPayload_length_le D
  set r₁ := popcount (flagBit D)
  have hr₁_le_d : r₁ ≤ d := popcount_flagBit_le_toFinset D
  have hr₁_le_m1 : r₁ ≤ m + 1 := hr₁_le_d.trans hdm1
  have hfl_ch : Real.logb 2 (Nat.choose (m + 1) r₁ : ℝ) ≤
      (d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) + 4 * (d : ℝ) := by
    by_cases hr0 : r₁ = 0
    · rw [hr0, Nat.choose_zero_right, Nat.cast_one, Real.logb_one]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hr1 : 1 ≤ r₁ := Nat.pos_of_ne_zero hr0
      have h1 := logb_two_choose_le hr1 hr₁_le_m1
      have h2 := r_mul_logb_div_le_d_mul_logb hr1 hr₁_le_d hdm1 hm1
      have h3 := logb_two_exp_one_lt
      have hr_le_d : (r₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr₁_le_d
      push_cast at h1
      nlinarith
  have hfl_ov : rrrOverhead (m + 1) r₁ ≤ (ε / 2) * (m : ℝ) := hM₁ m r₁ hmM1 hr₁_le_m1
  -- Report-link tree bound
  have hrep_raw := ahoRepPayload_length_le D hm1
  set r₂ := (reportTree D).internalVertices.card
  have hr₂_pos : 1 ≤ r₂ := Finset.card_pos.mpr ⟨0, zero_mem_internalVertices_of_pos _ hm1⟩
  have hr₂_le_d : r₂ ≤ d := reportTree_internalVertices_card_le_toFinset D
  have hrep_log : (r₂ : ℝ) * Real.logb 2 ((m : ℝ) / (r₂ : ℝ)) ≤
      (d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) + 2 * (d : ℝ) := by
    have hle : (m : ℝ) / (r₂ : ℝ) ≤ ((m : ℝ) + 1) / (r₂ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (div_pos (by exact_mod_cast hm1) (by exact_mod_cast hr₂_pos)) hle
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
      (r_mul_logb_div_le_d_mul_logb hr₂_pos hr₂_le_d hdm1 hm1)
  have hrep_ov : 2 * ultraTreeOverhead m ≤ (ε / 2) * (m : ℝ) := by
    have := hM₂ m hmM2; linarith
  have hr₂_R : (r₂ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr₂_le_d
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem fail_tree_space_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (t M₀ : ℕ) (ht : 1 ≤ t), ∀ {σ : ℕ} (D : List (List (Fin σ))), M₀ ≤ trieEdgeCount D →
      ((ahoFailPayload D ht).length : ℝ) ≤ ε * (trieEdgeCount D : ℝ) := by
  set K : ℝ := 2 * 800000010 + 20
  set R : ℕ := Nat.ceil (16 * K / ε) + 2
  set t : ℕ := R ^ 2
  have ht4 : 4 ≤ t := by
    have hR : 2 ≤ R := by dsimp [R]; omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ R ^ 2 := Nat.pow_le_pow_left hR 2
  have ht1 : 1 ≤ t := by omega
  obtain ⟨M₁, hM₁⟩ := ultraTreeOverhead_sublinear (ε / 4) (by linarith)
  refine ⟨t, max (max M₁ t) 4, ht1, fun {σ} D hm => ?_⟩
  set m := trieEdgeCount D
  have hmM1 : M₁ ≤ m := (le_max_left M₁ t).trans ((le_max_left _ _).trans hm)
  have hmt : t ≤ m := (le_max_right M₁ t).trans ((le_max_left _ _).trans hm)
  have hm4 : 4 ≤ m := (le_max_right _ _).trans hm
  set W := ahoTDenseSet D ht1
  have hW_spec := ahoTDenseSet_spec D ht1
  have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr ⟨0, hW_spec.2.1⟩
  have hraw := ahoFailPayload_length_le D ht1
  have hW_le : (W.card : ℝ) ≤ 2 * ((m : ℝ) + 1) / (t : ℝ) := by
    have hdiv_nat : W.card * t ≤ m + t :=
      (Nat.mul_le_mul_right t hW_spec.2.2).trans (Nat.div_mul_le_self (m + t) t)
    have h1 : (W.card : ℝ) * (t : ℝ) ≤ (m : ℝ) + (t : ℝ) := by exact_mod_cast hdiv_nat
    have h2 : (m : ℝ) + (t : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
      have : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmt
      linarith
    exact (le_div_iff₀ (by exact_mod_cast ht1)).mpr (h1.trans h2)
  have hW_log : (W.card : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (W.card : ℝ)) ≤
      (2 * ((m : ℝ) + 1) / (t : ℝ)) * Real.logb 2 (t : ℝ) + 2 * ((m : ℝ) + 1) / (t : ℝ) := by
    have hW_R_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_pos
    have ht_R_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hfac : ((m + 1 : ℕ) : ℝ) / (W.card : ℝ) =
        (t : ℝ) * (((m : ℝ) + 1) / ((t : ℝ) * (W.card : ℝ))) := by
      push_cast; field_simp [hW_R_pos.ne', ht_R_pos.ne']
    rw [hfac, Real.logb_mul ht_R_pos.ne' (by positivity)]
    have h1 := logb_two_le_two_mul
      (show (0 : ℝ) < ((m : ℝ) + 1) / ((t : ℝ) * (W.card : ℝ)) by positivity)
    have h2 : (W.card : ℝ) * (2 * (((m : ℝ) + 1) / ((t : ℝ) * (W.card : ℝ)))) =
        2 * ((m : ℝ) + 1) / (t : ℝ) := by field_simp [hW_R_pos.ne', ht_R_pos.ne']
    have hlogt_nn : 0 ≤ Real.logb 2 (t : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast ht1)
    have h3 := mul_le_mul_of_nonneg_right hW_le hlogt_nn
    have h4 := mul_le_mul_of_nonneg_left h1 hW_R_pos.le
    rw [h2] at h4
    nlinarith
  have hsqrt_t : Real.sqrt (t : ℝ) = (R : ℝ) := by
    rw [show (t : ℝ) = (R : ℝ) ^ 2 by exact_mod_cast rfl, Real.sqrt_sq (Nat.cast_nonneg R)]
  have hlogt_le : Real.logb 2 (t : ℝ) ≤ 4 * (R : ℝ) := by
    have h1 := logb_two_le_four_sqrt (show (0 : ℝ) < (t : ℝ) by exact_mod_cast ht1)
    rwa [hsqrt_t] at h1
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by
    have : 1 ≤ R := by dsimp [R]; omega
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hR_gt : 16 * K / ε ≤ (R : ℝ) := by
    have h1 : 16 * K / ε ≤ (Nat.ceil (16 * K / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (16 * K / ε) : ℝ) ≤ (R : ℝ) := by
      dsimp [R]; push_cast; linarith
    exact h1.trans h2
  have hK_div_R : K / (R : ℝ) ≤ ε / 16 := by
    have h1 := (div_le_iff₀ hε).mp hR_gt
    rw [div_le_iff₀ hR_pos]; linarith
  have hmain_part : 2 * (W.card : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (W.card : ℝ)) +
      800000010 * (W.card : ℝ) ≤ (ε / 2) * (m : ℝ) := by
    have h1 : 2 * ((2 * ((m : ℝ) + 1) / (t : ℝ)) * Real.logb 2 (t : ℝ) +
        2 * ((m : ℝ) + 1) / (t : ℝ)) + 800000010 * (2 * ((m : ℝ) + 1) / (t : ℝ)) =
        (4 * Real.logb 2 (t : ℝ) + 2 * 800000010 + 4) * (((m : ℝ) + 1) / (t : ℝ)) := by ring
    have h2 : 4 * Real.logb 2 (t : ℝ) + 2 * 800000010 + 4 ≤ K * (R : ℝ) := by
      dsimp only [K]; nlinarith
    have h3 : (K * (R : ℝ)) * (((m : ℝ) + 1) / (t : ℝ)) =
        (K / (R : ℝ)) * ((m : ℝ) + 1) := by
      rw [show (t : ℝ) = (R : ℝ) * (R : ℝ) by
        change ((R ^ 2 : ℕ) : ℝ) = _; push_cast; ring]
      field_simp [hR_pos.ne']
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have h4 : (K / (R : ℝ)) * ((m : ℝ) + 1) ≤ (ε / 16) * (2 * (m : ℝ)) :=
      mul_le_mul hK_div_R hm1_le (by positivity) (by linarith)
    have hpos_mt : (0 : ℝ) ≤ ((m : ℝ) + 1) / (t : ℝ) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h2 hpos_mt
    rw [h3] at h5
    have h6 : 800000010 * (W.card : ℝ) ≤ 800000010 * (2 * ((m : ℝ) + 1) / (t : ℝ)) := by
      linarith [hW_le]
    nlinarith
  have hov : 2 * ultraTreeOverhead m ≤ (ε / 2) * (m : ℝ) := by
    have := hM₁ m hmM1; linarith
  linarith

/-! ## Theorem 1 (`theorem:compact_tree`, `main.tex:337-344`) -/

private theorem compact_header_bound {σ m pay : ℕ} (hσ : 2 ≤ σ) (hm16 : 16 ≤ m) (hσ_le : σ ≤ m)
    (hpay : pay ≤ 2 ^ 60 * (σ * (m + 1) + 16) ^ 4) :
    (denseHb (σ * (m + 1)) : ℝ) +
      11 * ((Nat.log 2 (pay + 4 * (m + 1) + denseHb (σ * (m + 1)) + 16) + 1 : ℕ) : ℝ) ≤
      500 * (Real.logb 2 ((m : ℝ) + 16) + 1) := by
  have hN_le : σ * (m + 1) + 16 ≤ (m + 16) ^ 2 := by nlinarith
  have hltm : m + 16 < 2 ^ (Nat.log 2 (m + 16) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlogN : Nat.log 2 (σ * (m + 1) + 16) ≤ 2 * Nat.log 2 (m + 16) + 2 := by
    have hlt2 : (m + 16) ^ 2 < 2 ^ (2 * Nat.log 2 (m + 16) + 2) := by
      calc (m + 16) ^ 2 < (2 ^ (Nat.log 2 (m + 16) + 1)) ^ 2 := Nat.pow_lt_pow_left hltm (by decide)
        _ = 2 ^ ((Nat.log 2 (m + 16) + 1) * 2) := (Nat.pow_mul _ _ _).symm
        _ = 2 ^ (2 * Nat.log 2 (m + 16) + 2) := by congr 1; omega
    exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr
      (lt_of_le_of_lt hN_le hlt2))
  have hhb_le : denseHb (σ * (m + 1)) ≤ 2 * Nat.log 2 (m + 16) + 14 := by
    have := denseHb_le_log_add (σ * (m + 1)); omega
  have h1 : 4 * (m + 1) + denseHb (σ * (m + 1)) + 16 ≤ 2 ^ 60 * (σ * (m + 1) + 16) ^ 4 := by
    have ha : 4 * (m + 1) + denseHb (σ * (m + 1)) + 16 ≤ 6 * (σ * (m + 1) + 16) := by
      have : Nat.log 2 (m + 16) ≤ m + 16 := Nat.log_le_self 2 _
      nlinarith
    have h6 : 6 ≤ 2 ^ 60 := by norm_num
    exact ha.trans (Nat.mul_le_mul h6 (Nat.le_self_pow (by decide) _))
  have hpow8 : (σ * (m + 1) + 16) ^ 4 < 2 ^ (8 * (Nat.log 2 (m + 16) + 1)) := by
    calc (σ * (m + 1) + 16) ^ 4 ≤ ((m + 16) ^ 2) ^ 4 := Nat.pow_le_pow_left hN_le 4
      _ = (m + 16) ^ 8 := (Nat.pow_mul _ _ _).symm
      _ < (2 ^ (Nat.log 2 (m + 16) + 1)) ^ 8 := Nat.pow_lt_pow_left hltm (by decide)
      _ = 2 ^ ((Nat.log 2 (m + 16) + 1) * 8) := (Nat.pow_mul _ _ _).symm
      _ = 2 ^ (8 * (Nat.log 2 (m + 16) + 1)) := by congr 1; omega
  have htot : pay + 4 * (m + 1) + denseHb (σ * (m + 1)) + 16 <
      2 ^ (8 * Nat.log 2 (m + 16) + 75) := by
    calc pay + 4 * (m + 1) + denseHb (σ * (m + 1)) + 16
        ≤ 2 * (2 ^ 60 * (σ * (m + 1) + 16) ^ 4) := by omega
      _ < 2 * (2 ^ 60 * 2 ^ (8 * (Nat.log 2 (m + 16) + 1))) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_left hpow8 (by positivity)) (by decide)
      _ = 2 ^ (61 + 8 * (Nat.log 2 (m + 16) + 1)) := by
          have h61 : (2 : ℕ) ^ 61 = 2 * 2 ^ 60 := by
            rw [show (61 : ℕ) = 60 + 1 by decide, Nat.pow_succ, Nat.mul_comm]
          rw [Nat.pow_add, h61, Nat.mul_assoc]
      _ ≤ 2 ^ (8 * Nat.log 2 (m + 16) + 75) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw_le : Nat.log 2 (pay + 4 * (m + 1) + denseHb (σ * (m + 1)) + 16) + 1 ≤
      8 * Nat.log 2 (m + 16) + 76 := by
    have hlog := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr htot
    omega
  have hlogm_le : (Nat.log 2 (m + 16) : ℝ) ≤ Real.logb 2 ((m : ℝ) + 16) := by
    simpa using nat_log2_le_logb (m + 16) (by omega)
  have hlogm_ge4 : (4 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 16) := by
    have : (2 : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h; exact h
  have h1R : (denseHb (σ * (m + 1)) : ℝ) ≤ 2 * (Nat.log 2 (m + 16) : ℝ) + 14 := by
    exact_mod_cast hhb_le
  have h2R : ((Nat.log 2 (pay + 4 * (m + 1) + denseHb (σ * (m + 1)) + 16) + 1 : ℕ) : ℝ) ≤
      8 * (Nat.log 2 (m + 16) : ℝ) + 76 := by exact_mod_cast hw_le
  linarith only [h1R, h2R, hlogm_le, hlogm_ge4]

/-- **Theorem 1 (`theorem:compact_tree`, `main.tex:337-344`)**:
For any constants `ε ∈ (0, 2)`, `δ < 1`, and `α ∈ (0, 1)`, there exist constants `C_time`, `C_d`,
and `M₀` such that for every alphabet size `σ ≥ 2` and dictionary `D` with `M₀ ≤ m`
(`m = trieEdgeCount D`, `d = D.toFinset.card`) and `σ ≤ m^δ`, there is a single bit-arena
encoding `enc` occupying at most
`m · H_k(T(D)) + 1.443 · m + ε · m + C_d · (d · log₂(2m / d) + d)` bits simultaneously for all
`k ∈ [0 .. max 0 (α · log_σ m - 2)]`, while the fixed Word-RAM program `ahoCompactStmt` finds all
occurrences of patterns from `D` in any text `T` in `≤ C_time · (|T| + occ + 1)` Word-RAM steps
using `3 · max 1 ⌊√m⌋ + 5` (`O(√m)`) scratch words. -/
theorem theorem_compact_tree (ε δ α : ℝ) (hε0 : 0 < ε) (_hε2 : ε < 2)
    (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (C_time C_d M₀ : ℕ),
      ∀ {σ : ℕ}, 2 ≤ σ → ∀ (D : List (List (Fin σ))),
        M₀ ≤ trieEdgeCount D → (σ : ℝ) ≤ (trieEdgeCount D : ℝ) ^ δ →
        let m := trieEdgeCount D
        let d := D.toFinset.card
        ∃ enc : List Bool,
          (∀ k : ℕ,
            (k : ℝ) ≤ max 0 (α * Real.logb (σ : ℝ) (m : ℝ) - 2) →
            (enc.length : ℝ) ≤
              (m : ℝ) * trieEntropy D k + 1.443 * (m : ℝ) + ε * (m : ℝ) +
                (C_d : ℝ) * ((d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) + (d : ℝ))) ∧
          (∀ {w : ℕ} (T : List (Fin σ)), 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 ≤ 2 ^ w →
            T.length + enc.length + 4 * (m + 1) + 16 < 2 ^ w → ∀ {s₀ : RamState},
            s₀.env regTopHb = denseHb (σ * (m + 1)) → s₀.env regAhoLenT = T.length →
            s₀.output = [] → ∃ s' steps,
              ExecStmt w enc (ahoScratchWords m) (T.map Fin.val) s₀ ahoCompactStmt s' steps ∧
              s'.env regAhoV = (num D (longestNodeSuffix D T) (isNode_longestNodeSuffix D T)).val ∧
              s'.output.map (fun p => (p.1, if h : p.2 < m + 1 then istr D ⟨p.2, h⟩ else [])) =
                occurrences D T ∧
              steps ≤ C_time * (T.length + (occurrences D T).length + 1)) := by
  obtain ⟨M_cb, hM_cb⟩ := cbOverhead_sublinear hδ1 hα1 (ε / 4) (by linarith)
  obtain ⟨M_fr, hM_fr⟩ := flag_and_rep_space_bound (ε := ε / 4) (by linarith)
  obtain ⟨t, M_fl, ht1, hM_fl⟩ := fail_tree_space_bound (ε := ε / 4) (by linarith)
  obtain ⟨M_hdr, hM_hdr⟩ := logb_sublinear_nat (ε := ε / 4) (by linarith) 500 (by norm_num)
  refine ⟨ahoCoreStepConst true * t, 800000020,
    max (max M_cb M_fr) (max M_fl (max M_hdr 16)), ?_⟩
  intro σ hσ D hm hσm m d
  have hσ_pos : 0 < σ := by omega
  have hm16 : 16 ≤ m := (le_max_right M_hdr 16).trans
    ((le_max_right M_fl _).trans ((le_max_right _ _).trans hm))
  have hm1 : 1 ≤ m := by omega
  have hmM_cb : M_cb ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmM_fr : M_fr ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hmM_fl : M_fl ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmM_hdr : M_hdr ≤ m := (le_max_left M_hdr 16).trans
    ((le_max_right M_fl _).trans ((le_max_right _ _).trans hm))
  have hσ_le_m : σ ≤ m := (cb_two_le_m_and_sigma_le_m hσ hδ1 hσm).2
  have hcb_ov : cbOverhead α σ m ≤ (ε / 4) * (m : ℝ) := hM_cb σ m hσ hmM_cb hσm
  have hfr_le := hM_fr D hmM_fr
  have hfl_le := hM_fl D hmM_fl
  obtain ⟨hd1, hdm1⟩ := toFinset_card_bounds D hm1
  -- Bound `payLen` by `2 ^ 60 * (σ * (m + 1) + 16) ^ 4` to bound header size and `wTop`
  have hpay_at_k : ∀ k : ℕ,
      (k : ℝ) ≤ max 0 (α * Real.logb (σ : ℝ) (m : ℝ) - 2) →
      (ahoCorePayLen true D hσ_pos ht1 : ℝ) ≤
        (m : ℝ) * trieEntropy D k + 1.443 * (m : ℝ) + (3 * ε / 4) * (m : ℝ) +
          (800000020 : ℝ) * ((d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) + (d : ℝ)) := by
    intro k hk
    have htr := ahoTransPayload_cb_length_le hσ D (hσ_le_m.trans (Nat.le_succ m)) hα0 hα1 k hk
    rw [ahoCorePayLen_eq]
    push_cast
    linarith
  have hpay_coarse : ahoCorePayLen true D hσ_pos ht1 ≤ 2 ^ 60 * (σ * (m + 1) + 16) ^ 4 := by
    have h0 := hpay_at_k 0 (by simp)
    have hent : trieEntropy D 0 ≤ Real.logb 2 (σ : ℝ) := trieEntropy_le_logb D hσ_pos 0
    have hlogσ : Real.logb 2 (σ : ℝ) ≤ 2 * (σ : ℝ) :=
      logb_two_le_two_mul (by exact_mod_cast hσ_pos)
    have hlogd : (d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) ≤ 4 * (m : ℝ) := by
      have h1 := logb_two_le_two_mul
        (show (0 : ℝ) < 2 * (m : ℝ) / (d : ℝ) by positivity)
      have h2 : (d : ℝ) * (2 * (2 * (m : ℝ) / (d : ℝ))) = 4 * (m : ℝ) := by
        field_simp [(by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ)).ne']; ring
      linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d), h2]
    have hpay_R : (ahoCorePayLen true D hσ_pos ht1 : ℝ) ≤
        2 ^ 40 * ((σ * (m + 1) + 16 : ℕ) : ℝ) ^ 2 := by
      have hm_ent : (m : ℝ) * trieEntropy D 0 ≤ 2 * (m : ℝ) * (σ : ℝ) := by
        have := mul_le_mul_of_nonneg_left (hent.trans hlogσ) (Nat.cast_nonneg (α := ℝ) m)
        linarith only [this]
      have hd_R : (d : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hdm1
      have hσ_R : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
      have hm_R : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
      set S : ℝ := ((σ * (m + 1) + 16 : ℕ) : ℝ)
      have hS_eq : S = (σ : ℝ) * ((m : ℝ) + 1) + 16 := by dsimp [S]; push_cast; ring
      have hSm : (m : ℝ) ≤ S := by rw [hS_eq]; nlinarith only [hσ_R, hm_R]
      have hSσm : (m : ℝ) * (σ : ℝ) ≤ S := by rw [hS_eq]; nlinarith only [hσ_R, hm_R]
      have hS_ge1 : (1 : ℝ) ≤ S := by linarith only [hSm, hm_R]
      have hS_sq : S ≤ S ^ 2 := by nlinarith only [hS_ge1]
      have h3e : (3 * ε / 4) * (m : ℝ) ≤ 2 * (m : ℝ) := by nlinarith only [_hε2, hm_R]
      linarith only [h0, hm_ent, hlogd, hd_R, hSm, hSσm, hS_sq, h3e, hm_R]
    have hpay_nat : ahoCorePayLen true D hσ_pos ht1 ≤ 2 ^ 40 * (σ * (m + 1) + 16) ^ 2 := by
      exact_mod_cast hpay_R
    have hpow : (σ * (m + 1) + 16) ^ 2 ≤ (σ * (m + 1) + 16) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    exact hpay_nat.trans (Nat.mul_le_mul (by norm_num) hpow)
  have hwTop_lt := ahoCoreWTop_lt_two_pow_denseHb true D hσ_pos ht1 hpay_coarse
  have hhdr_le : (denseHb (σ * (m + 1)) : ℝ) + 11 * (ahoCoreWTop true D hσ_pos ht1 : ℝ) ≤
      (ε / 4) * (m : ℝ) := by
    rw [ahoCoreWTop_eq]
    exact (compact_header_bound hσ hm16 hσ_le_m hpay_coarse).trans (hM_hdr m hmM_hdr)
  refine ⟨encodeAhoCore true D hσ_pos ht1, fun k hk => ?_,
    fun {w} T hw hw_bd {s₀} hHb hLen hout => ?_⟩
  · rw [length_encodeAhoCore]
    push_cast
    linarith [hpay_at_k k hk, hhdr_le]
  · obtain ⟨s', steps, hex, hv, ho, hst⟩ := exec_ahoCoreStmt true hσ D T hm1 ht1
      (fun _ => hσ_le_m.trans (Nat.le_succ m)) hwTop_lt hw hw_bd hHb hLen hout
    refine ⟨s', steps, ahoCompactStmt_eq ▸ hex, hv, ho, ?_⟩
    have htm : t * T.length + (occurrences D T).length + 1 ≤
        t * (T.length + (occurrences D T).length + 1) := by
      rw [Nat.add_assoc (t * T.length), Nat.add_assoc T.length, Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ht1) _
    calc steps ≤ ahoCoreStepConst true * (t * T.length + (occurrences D T).length + 1) := hst
      _ ≤ ahoCoreStepConst true * (t * (T.length + (occurrences D T).length + 1)) :=
          Nat.mul_le_mul_left _ htm
      _ = (ahoCoreStepConst true * t) * (T.length + (occurrences D T).length + 1) := by ring

/-- Corollary of Theorem 1 giving the literal `O(d · log₂(m / d))` term whenever `2 · d ≤ m`. -/
theorem theorem_compact_tree_of_two_mul_le (ε δ α : ℝ) (hε0 : 0 < ε) (hε2 : ε < 2)
    (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (C_time C_d M₀ : ℕ),
      ∀ {σ : ℕ}, 2 ≤ σ → ∀ (D : List (List (Fin σ))),
        M₀ ≤ trieEdgeCount D → (σ : ℝ) ≤ (trieEdgeCount D : ℝ) ^ δ →
        2 * D.toFinset.card ≤ trieEdgeCount D →
        let m := trieEdgeCount D
        let d := D.toFinset.card
        ∃ enc : List Bool,
          (∀ k : ℕ,
            (k : ℝ) ≤ max 0 (α * Real.logb (σ : ℝ) (m : ℝ) - 2) →
            (enc.length : ℝ) ≤
              (m : ℝ) * trieEntropy D k + 1.443 * (m : ℝ) + ε * (m : ℝ) +
                (C_d : ℝ) * ((d : ℝ) * Real.logb 2 ((m : ℝ) / (d : ℝ)))) ∧
          (∀ {w : ℕ} (T : List (Fin σ)), 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 ≤ 2 ^ w →
            T.length + enc.length + 4 * (m + 1) + 16 < 2 ^ w → ∀ {s₀ : RamState},
            s₀.env regTopHb = denseHb (σ * (m + 1)) → s₀.env regAhoLenT = T.length →
            s₀.output = [] → ∃ s' steps,
              ExecStmt w enc (ahoScratchWords m) (T.map Fin.val) s₀ ahoCompactStmt s' steps ∧
              s'.env regAhoV = (num D (longestNodeSuffix D T) (isNode_longestNodeSuffix D T)).val ∧
              s'.output.map (fun p => (p.1, if h : p.2 < m + 1 then istr D ⟨p.2, h⟩ else [])) =
                occurrences D T ∧
              steps ≤ C_time * (T.length + (occurrences D T).length + 1)) := by
  obtain ⟨C_time, C_d, M₀, hT1⟩ := theorem_compact_tree ε δ α hε0 hε2 hδ1 hα0 hα1
  refine ⟨C_time, 3 * C_d, max M₀ 2, ?_⟩
  intro σ hσ D hm hσm h2d m d
  obtain ⟨enc, hsp, hex⟩ := hT1 hσ D ((le_max_left _ _).trans hm) hσm
  have hm1 : 1 ≤ m := by have := (le_max_right M₀ 2).trans hm; omega
  obtain ⟨hd1, _⟩ := toFinset_card_bounds D hm1
  have hmd_ge2 : (2 : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd1)]
    exact_mod_cast h2d
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((m : ℝ) / (d : ℝ)) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hmd_ge2
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
  have hlog2 : Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) = Real.logb 2 ((m : ℝ) / (d : ℝ)) + 1 := by
    rw [mul_div_assoc, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), add_comm]
  refine ⟨enc, fun k hk => ?_, hex⟩
  have h1 := hsp k hk
  rw [hlog2] at h1
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hCd_nn : (0 : ℝ) ≤ (C_d : ℝ) := Nat.cast_nonneg _
  have h3 : (d : ℝ) * (Real.logb 2 ((m : ℝ) / (d : ℝ)) + 1) + (d : ℝ) ≤
      3 * ((d : ℝ) * Real.logb 2 ((m : ℝ) / (d : ℝ))) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hCd_nn
  push_cast
  linarith

/-! ## Theorem 2 (`theorem:main_theorem2`, `main.tex:352-358`) -/

private theorem logb_logb_sigma_m_split {σ m : ℕ} (hσ : 2 ≤ σ) (hm : 1 ≤ m) :
    Real.logb 2 (Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 4) ≤
      Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) +
      Real.logb 2 (Real.logb 2 ((m : ℝ) + 16) + 4) := by
  have hprod : ((σ * (m + 1) : ℕ) : ℝ) + 16 ≤ ((σ : ℝ) + 16) * ((m : ℝ) + 16) := by
    push_cast; nlinarith
  have h1 : Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) ≤
      Real.logb 2 ((σ : ℝ) + 16) + Real.logb 2 ((m : ℝ) + 16) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
    rwa [Real.logb_mul (by positivity) (by positivity)] at h
  have hls : (4 : ℝ) ≤ Real.logb 2 ((σ : ℝ) + 16) := by
    have : (2 : ℝ) ^ (4 : ℕ) ≤ (σ : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) σ]
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  have hlm : (4 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 16) := by
    have : (2 : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  have h2 : Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 4 ≤
      (Real.logb 2 ((σ : ℝ) + 16) + 4) * (Real.logb 2 ((m : ℝ) + 16) + 4) := by
    nlinarith
  have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by
      have : 0 ≤ Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (σ * (m + 1))])
      linarith) h2
  rwa [Real.logb_mul (by linarith) (by linarith)] at h3

private theorem optimal_header_and_coarse {σ m pay : ℕ} (hσ : 2 ≤ σ) (hm64 : 64 ≤ m)
    (hpay_poly : (pay : ℝ) ≤
      100 * ((m : ℝ) + 16) * (Real.logb 2 ((σ : ℝ) + 16) + 4) *
        (Real.logb 2 ((m : ℝ) + 16) + 4)) :
    pay ≤ 2 ^ 60 * (σ * (m + 1) + 16) ^ 4 ∧
    (denseHb (σ * (m + 1)) : ℝ) +
      11 * ((Nat.log 2 (pay + 4 * (m + 1) + denseHb (σ * (m + 1)) + 16) + 1 : ℕ) : ℝ) ≤
      200 * (Real.logb 2 ((m : ℝ) + 16) + 1) +
        60 * Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) := by
  have hm1 : 1 ≤ m := by omega
  have hsplit := logb_logb_sigma_m_split hσ hm1
  have hls_ge4 : (4 : ℝ) ≤ Real.logb 2 ((σ : ℝ) + 16) := by
    have : (2 : ℝ) ^ (4 : ℕ) ≤ (σ : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) σ]
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h; exact h
  have hlm_ge6 : (6 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 16) := by
    have : (2 : ℝ) ^ (6 : ℕ) ≤ (m : ℝ) + 16 := by
      have : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm64
      norm_num; linarith only [this]
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h; exact h
  have hll_le : ∀ x : ℝ, 4 ≤ x → Real.logb 2 (x + 4) ≤ 4 + x / 2 := fun x hx => by
    have hu : 0 < (x + 4) / 4 := by linarith only [hx]
    have heq : x + 4 = 4 * ((x + 4) / 4) := by ring
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
    have h2 := logb_two_le_two_mul hu
    conv_lhs => rw [heq, Real.logb_mul (by norm_num) hu.ne', h4]
    linarith only [h2]
  have hlls_le : Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) ≤
      Real.logb 2 ((σ : ℝ) + 16) + 4 := by
    have := hll_le _ hls_ge4; linarith only [this, hls_ge4]
  have hllm_le : Real.logb 2 (Real.logb 2 ((m : ℝ) + 16) + 4) ≤
      Real.logb 2 ((m : ℝ) + 16) + 1 := by
    have := hll_le _ (by linarith only [hlm_ge6] : 4 ≤ Real.logb 2 ((m : ℝ) + 16))
    linarith only [this, hlm_ge6]
  have hpay_coarse : pay ≤ 2 ^ 60 * (σ * (m + 1) + 16) ^ 4 := by
    have hls_le : Real.logb 2 ((σ : ℝ) + 16) ≤ 2 * ((σ : ℝ) + 16) :=
      logb_two_le_two_mul (by positivity)
    have hlm_le : Real.logb 2 ((m : ℝ) + 16) ≤ 2 * ((m : ℝ) + 16) :=
      logb_two_le_two_mul (by positivity)
    set N_R : ℝ := ((σ * (m + 1) + 16 : ℕ) : ℝ)
    have hm16_le : (m : ℝ) + 16 ≤ N_R := by
      have : m + 16 ≤ σ * (m + 1) + 16 := by nlinarith
      dsimp only [N_R]; exact_mod_cast this
    have hσ16_le : (σ : ℝ) + 16 ≤ N_R := by
      have : σ + 16 ≤ σ * (m + 1) + 16 := by nlinarith
      dsimp only [N_R]; exact_mod_cast this
    have hN_ge16 : (16 : ℝ) ≤ N_R := by
      have : 16 ≤ σ * (m + 1) + 16 := by omega
      dsimp only [N_R]; exact_mod_cast this
    have ha : Real.logb 2 ((σ : ℝ) + 16) + 4 ≤ 4 * N_R := by
      linarith only [hls_le, hσ16_le, hN_ge16]
    have hb : Real.logb 2 ((m : ℝ) + 16) + 4 ≤ 4 * N_R := by
      linarith only [hlm_le, hm16_le, hN_ge16]
    have h1a := mul_le_mul (mul_le_mul_of_nonneg_left hm16_le (by norm_num : (0 : ℝ) ≤ 100))
      ha (by linarith only [hls_ge4]) (by linarith only [hN_ge16])
    have h1b := mul_le_mul h1a hb (by linarith only [hlm_ge6]) (by nlinarith only [hN_ge16])
    have h34 : 1600 * N_R ^ 3 ≤ 2 ^ 60 * N_R ^ 4 := by
      have hN3_nn : (0 : ℝ) ≤ N_R ^ 3 := pow_nonneg (by linarith only [hN_ge16]) 3
      have h1 : N_R ^ 4 = N_R * N_R ^ 3 := by ring
      rw [h1]; nlinarith only [hN_ge16, hN3_nn]
    have hR : (pay : ℝ) ≤ 2 ^ 60 * N_R ^ 4 := by linarith only [hpay_poly, h1b, h34]
    dsimp only [N_R] at hR; exact_mod_cast hR
  have hhb_R : (denseHb (σ * (m + 1)) : ℝ) ≤
      Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) +
      Real.logb 2 (Real.logb 2 ((m : ℝ) + 16) + 4) + 10 := by
    rw [denseHb_eq]
    have hlog_le : (Nat.log 2 (4 * Nat.log 2 (σ * (m + 1) + 16) + 64) : ℝ) ≤
        Real.logb 2 (4 * Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 64) := by
      have h1 := nat_log2_le_logb (4 * Nat.log 2 (σ * (m + 1) + 16) + 64) (by omega)
      have h2 : ((4 * Nat.log 2 (σ * (m + 1) + 16) + 64 : ℕ) : ℝ) ≤
          4 * Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 64 := by
        have h3 := nat_log2_le_logb (σ * (m + 1) + 16) (by omega)
        push_cast at h3 ⊢; linarith only [h3]
      exact h1.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) h2)
    have hnn : 0 ≤ Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (σ * (m + 1))])
    have h16_eq : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
    have hlog16 : Real.logb 2 (4 * Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 64) ≤
        4 + Real.logb 2 (Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 4) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith only [hnn])
        (show 4 * Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 64 ≤
          16 * (Real.logb 2 (((σ * (m + 1) : ℕ) : ℝ) + 16) + 4) by linarith only [hnn])
      rw [Real.logb_mul (by norm_num) (by linarith only [hnn]), h16_eq] at h
      exact h
    push_cast; linarith only [hlog_le, hlog16, hsplit]
  have hw_R : ((Nat.log 2 (pay + 4 * (m + 1) + denseHb (σ * (m + 1)) + 16) + 1 : ℕ) : ℝ) ≤
      Real.logb 2 ((m : ℝ) + 16) +
      Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) +
      Real.logb 2 (Real.logb 2 ((m : ℝ) + 16) + 4) + 10 := by
    have htot_R : ((pay + 4 * (m + 1) + denseHb (σ * (m + 1)) + 16 : ℕ) : ℝ) ≤
        256 * ((m : ℝ) + 16) * (Real.logb 2 ((σ : ℝ) + 16) + 4) *
          (Real.logb 2 ((m : ℝ) + 16) + 4) := by
      push_cast
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hhb_lin : (denseHb (σ * (m + 1)) : ℝ) ≤
          (Real.logb 2 ((σ : ℝ) + 16) + 4) + (Real.logb 2 ((m : ℝ) + 16) + 4) + 10 := by
        linarith only [hhb_R, hlls_le, hllm_le]
      set A : ℝ := Real.logb 2 ((σ : ℝ) + 16) + 4
      set B : ℝ := Real.logb 2 ((m : ℝ) + 16) + 4
      have hAB_ge : (1 : ℝ) ≤ A * B := by nlinarith only [hls_ge4, hlm_ge6]
      have hsum_le : A + B ≤ A * B := by nlinarith only [hls_ge4, hlm_ge6]
      have hm16_pos : (0 : ℝ) ≤ (m : ℝ) + 16 := by linarith only [hm_nn]
      have h4m : 4 * ((m : ℝ) + 1) + 26 ≤ 10 * ((m : ℝ) + 16) * (A * B) := by
        have h1 : 4 * ((m : ℝ) + 1) + 26 ≤ 10 * ((m : ℝ) + 16) := by linarith only [hm_nn]
        have h2 := mul_le_mul_of_nonneg_left hAB_ge (show (0 : ℝ) ≤ 10 * ((m : ℝ) + 16) by
          linarith only [hm_nn])
        linarith only [h1, h2]
      have hab_m : A + B ≤ ((m : ℝ) + 16) * (A * B) := by
        have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (m : ℝ) + 16 by linarith only [hm_nn])
          (show (0 : ℝ) ≤ A * B by linarith only [hAB_ge])
        linarith only [hsum_le, h1]
      have hgoal : 100 * ((m : ℝ) + 16) * A * B + 10 * ((m : ℝ) + 16) * (A * B) +
          ((m : ℝ) + 16) * (A * B) ≤ 256 * ((m : ℝ) + 16) * A * B := by
        have hAB_nn : (0 : ℝ) ≤ A * B := by linarith only [hAB_ge]
        have hmAB_nn : (0 : ℝ) ≤ ((m : ℝ) + 16) * (A * B) := mul_nonneg hm16_pos hAB_nn
        have hr : 256 * ((m : ℝ) + 16) * A * B = 256 * (((m : ℝ) + 16) * (A * B)) := by ring
        have hl : 100 * ((m : ℝ) + 16) * A * B = 100 * (((m : ℝ) + 16) * (A * B)) := by ring
        rw [hr, hl]; linarith only [hmAB_nn]
      have hpay_AB : (pay : ℝ) ≤ 100 * ((m : ℝ) + 16) * A * B := hpay_poly
      linarith only [hpay_AB, hhb_lin, h4m, hab_m, hgoal]
    have h256 : Real.logb 2 (256 : ℝ) = 8 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
    have hlog := (nat_log2_le_logb _ (by omega)).trans
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) htot_R)
    rw [Real.logb_mul (by positivity) (by linarith only [hlm_ge6]),
      Real.logb_mul (by positivity) (by linarith only [hls_ge4]),
      Real.logb_mul (by norm_num) (by positivity), h256] at hlog
    push_cast at hlog ⊢
    linarith only [hlog]
  have hlls_nn : 0 ≤ Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) :=
    Real.logb_nonneg (by norm_num) (by linarith only [hls_ge4])
  exact ⟨hpay_coarse, by linarith only [hhb_R, hw_R, hllm_le, hlls_nn, hlm_ge6]⟩

/-- **Unconditional (Arbitrary-`σ`) Form of Theorem 2 (`main.tex:352-358`)**:
For any `ε ∈ (0, 2)`, there exist `η > 0` and constants `M₀, C_time` such that for EVERY
alphabet size `σ ≥ 2` (with no upper bound on `σ`) and dictionary `D` with `M₀ ≤ m` and
`d ≤ η · m`, `encodeAhoCore false` occupies at most
`trieLowerBound σ m + ε · m + 120 · log₂(log₂(σ + 16) + 4)` bits and `ahoOptimalStmt` answers
multiple pattern matching in `≤ C_time · (|T| + occ + 1)` Word-RAM steps. -/
theorem theorem_main_theorem2_unconditional (ε : ℝ) (hε0 : 0 < ε) (_hε2 : ε < 2) :
    ∃ (η : ℝ) (M₀ C_time : ℕ), 0 < η ∧
      ∀ {σ : ℕ}, 2 ≤ σ → ∀ (D : List (List (Fin σ))),
        M₀ ≤ trieEdgeCount D → (D.toFinset.card : ℝ) ≤ η * (trieEdgeCount D : ℝ) →
        let m := trieEdgeCount D
        ∃ enc : List Bool,
          (enc.length : ℝ) ≤
            trieLowerBound σ m + ε * (m : ℝ) +
              120 * Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) ∧
          (∀ {w : ℕ} (T : List (Fin σ)), 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 ≤ 2 ^ w →
            T.length + enc.length + 4 * (m + 1) + 16 < 2 ^ w → ∀ {s₀ : RamState},
            s₀.env regTopHb = denseHb (σ * (m + 1)) → s₀.env regAhoLenT = T.length →
            s₀.output = [] → ∃ s' steps,
              ExecStmt w enc (ahoScratchWords m) (T.map Fin.val) s₀ ahoOptimalStmt s' steps ∧
              s'.env regAhoV = (num D (longestNodeSuffix D T) (isNode_longestNodeSuffix D T)).val ∧
              s'.output.map (fun p => (p.1, if h : p.2 < m + 1 then istr D ⟨p.2, h⟩ else [])) =
                occurrences D T ∧
              steps ≤ C_time * (T.length + (occurrences D T).length + 1)) := by
  set C_d : ℝ := 800000020
  set η : ℝ := min 1 ((ε / (8 * (9 * C_d + 1))) ^ 2)
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hsqrt_η : Real.sqrt η ≤ ε / (8 * (9 * C_d + 1)) := by
    have h1 : η ≤ (ε / (8 * (9 * C_d + 1))) ^ 2 := min_le_right _ _
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  obtain ⟨M_rrr, hM_rrr⟩ := rrrOverhead_sublinear (ε / 8) (by linarith)
  obtain ⟨M_fr, hM_fr⟩ := flag_and_rep_space_bound (ε := ε / 8) (by linarith)
  obtain ⟨t, M_fl, ht1, hM_fl⟩ := fail_tree_space_bound (ε := ε / 8) (by linarith)
  obtain ⟨M_log, hM_log⟩ := logb_sublinear_nat (ε := ε / 8) (by linarith) 500 (by norm_num)
  refine ⟨η, max (max M_rrr M_fr) (max M_fl (max M_log 64)), ahoCoreStepConst false * t,
    hη_pos, ?_⟩
  intro σ hσ D hm hdη m
  have hσ_pos : 0 < σ := by omega
  have hm64 : 64 ≤ m := (le_max_right M_log 64).trans
    ((le_max_right M_fl _).trans ((le_max_right _ _).trans hm))
  have hm1 : 1 ≤ m := by omega
  have hmM_rrr : M_rrr ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmM_fr : M_fr ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hmM_fl : M_fl ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmM_log : M_log ≤ m := (le_max_left M_log 64).trans
    ((le_max_right M_fl _).trans ((le_max_right _ _).trans hm))
  set d := D.toFinset.card
  obtain ⟨hd1, _⟩ := toFinset_card_bounds D hm1
  -- Bound the `O(d log(2m/d) + d)` term by `(ε / 8) * m` using `d ≤ η * m`
  have hd_small : C_d * ((d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) + (d : ℝ)) ≤
      (ε / 8) * (m : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlog := logb_two_le_four_sqrt (show (0 : ℝ) < 2 * (m : ℝ) / (d : ℝ) by positivity)
    have h1 : (d : ℝ) * (4 * Real.sqrt (2 * (m : ℝ) / (d : ℝ))) ≤ 8 * Real.sqrt η * (m : ℝ) := by
      have hsq : Real.sqrt (2 * (m : ℝ) / (d : ℝ)) =
          Real.sqrt 2 * Real.sqrt (m : ℝ) / Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      rw [hsq]
      have hd_eq : (d : ℝ) / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hd_pos).ne', Real.mul_self_sqrt hd_pos.le]
      have hrew : (d : ℝ) * (4 * (Real.sqrt 2 * Real.sqrt (m : ℝ) / Real.sqrt (d : ℝ))) =
          4 * Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ) := by
        calc (d : ℝ) * (4 * (Real.sqrt 2 * Real.sqrt (m : ℝ) / Real.sqrt (d : ℝ)))
            = 4 * Real.sqrt 2 * ((d : ℝ) / Real.sqrt (d : ℝ)) * Real.sqrt (m : ℝ) := by ring
          _ = 4 * Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ) := by rw [hd_eq]
      rw [hrew]
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsqd : Real.sqrt (d : ℝ) ≤ Real.sqrt η * Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_mul hη_pos.le]; exact Real.sqrt_le_sqrt hdη
      calc 4 * Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ)
          ≤ 4 * 2 * (Real.sqrt η * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) := by
            have : 4 * Real.sqrt 2 ≤ 4 * 2 := by linarith only [hsq2]
            have ha := mul_le_mul this hsqd (Real.sqrt_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
        _ = 8 * Real.sqrt η * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = 8 * Real.sqrt η * (m : ℝ) := by rw [Real.mul_self_sqrt hm_pos.le]
    have hη_le_sqrt : η ≤ Real.sqrt η := by
      have : η * η ≤ η := by nlinarith only [hη_pos, hη_le1]
      rw [Real.le_sqrt hη_pos.le hη_pos.le]; linarith only [this]
    have h2 : (d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) + (d : ℝ) ≤
        9 * Real.sqrt η * (m : ℝ) := by
      have h3 := (mul_le_mul_of_nonneg_left hlog hd_pos.le).trans h1
      nlinarith only [h3, hdη, hη_le_sqrt, hm_pos]
    have h3 : C_d * (9 * Real.sqrt η) ≤ ε / 8 := by
      have h4 : 9 * C_d * Real.sqrt η ≤ 9 * C_d * (ε / (8 * (9 * C_d + 1))) :=
        mul_le_mul_of_nonneg_left hsqrt_η (by dsimp [C_d]; positivity)
      have h5 : 9 * C_d * (ε / (8 * (9 * C_d + 1))) ≤ ε / 8 := by
        rw [show 9 * C_d * (ε / (8 * (9 * C_d + 1))) = (9 * C_d / (9 * C_d + 1)) * (ε / 8) by ring]
        have : 9 * C_d / (9 * C_d + 1) ≤ 1 := by
          rw [div_le_one (by dsimp [C_d]; positivity)]; linarith
        nlinarith only [this, hε0]
      linarith only [h4, h5]
    calc C_d * ((d : ℝ) * Real.logb 2 (2 * (m : ℝ) / (d : ℝ)) + (d : ℝ))
        ≤ C_d * (9 * Real.sqrt η * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by dsimp [C_d]; positivity)
      _ = (C_d * (9 * Real.sqrt η)) * (m : ℝ) := by ring
      _ ≤ (ε / 8) * (m : ℝ) := mul_le_mul_of_nonneg_right h3 hm_pos.le
  -- Bound `pTrans` (RRR on `bitArrayB D`), `pFlag + pRep`, and `pFail`
  have htr_raw := ahoTransPayload_rrr_length_le hσ_pos D
  have htr_ov := hM_rrr m hmM_rrr
  have hsplit := logb_logb_sigma_m_split hσ hm1
  have hfr_le := hM_fr D hmM_fr
  have hfl_le := hM_fl D hmM_fl
  have hlog_m_le : 500 * (Real.logb 2 ((m : ℝ) + 16) + 1) ≤ (ε / 8) * (m : ℝ) := hM_log m hmM_log
  have hlm_ge6 : (6 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 16) := by
    have : (2 : ℝ) ^ (6 : ℕ) ≤ (m : ℝ) + 16 := by
      have : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm64
      norm_num; linarith only [this]
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h; exact h
  have hll_m : Real.logb 2 (Real.logb 2 ((m : ℝ) + 16) + 4) ≤ Real.logb 2 ((m : ℝ) + 16) + 1 := by
    have hu : (0 : ℝ) < (Real.logb 2 ((m : ℝ) + 16) + 4) / 4 := by linarith only [hlm_ge6]
    have h1 := logb_two_le_two_mul hu
    have h2 : Real.logb 2 ((m : ℝ) + 16) + 4 = 4 * ((Real.logb 2 ((m : ℝ) + 16) + 4) / 4) := by ring
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
    have h3 : Real.logb 2 (Real.logb 2 ((m : ℝ) + 16) + 4) ≤
        2 + 2 * ((Real.logb 2 ((m : ℝ) + 16) + 4) / 4) := by
      conv_lhs => rw [h2, Real.logb_mul (by norm_num) hu.ne', h4]
      linarith only [h1]
    linarith only [h3, hlm_ge6]
  have htr_le : ((ahoTransPayload false D hσ_pos).length : ℝ) ≤
      trieLowerBound σ m + (ε / 4) * (m : ℝ) +
        60 * Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) := by
    have hch_eq : Real.logb 2 (Nat.choose (σ * (m + 1)) m : ℝ) =
        trieLowerBound σ m + Real.logb 2 ((m : ℝ) + 1) + 1 := by
      rw [trieLowerBound_eq]; push_cast; ring
    have hlog_m1 : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 ((m : ℝ) + 16) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    change ((ahoTransPayload false D hσ_pos).length : ℝ) ≤
      Real.logb 2 (Nat.choose (σ * (m + 1)) m : ℝ) + rrrOverhead (σ * (m + 1)) m at htr_raw
    rw [rrrOverhead_eq, hch_eq] at htr_raw
    linarith only [htr_raw, htr_ov, hsplit, hll_m, hlog_m1, hlog_m_le, hlm_ge6]
  have hpay_le : (ahoCorePayLen false D hσ_pos ht1 : ℝ) ≤
      trieLowerBound σ m + (5 * ε / 8) * (m : ℝ) +
        60 * Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) := by
    rw [ahoCorePayLen_eq]; push_cast; linarith only [htr_le, hfr_le, hd_small, hfl_le]
  have hlb_le : trieLowerBound σ m ≤ (m : ℝ) * (Real.logb 2 ((σ : ℝ) + 16) +
      Real.logb 2 ((m : ℝ) + 16)) := by
    have hch_le : (Nat.choose (σ * (m + 1)) m : ℝ) ≤ ((σ * (m + 1) : ℕ) : ℝ) ^ m := by
      exact_mod_cast choose_le_pow (σ * (m + 1)) m
    have hch_pos : (0 : ℝ) < (Nat.choose (σ * (m + 1)) m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith))
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hch_pos hch_le
    rw [Real.logb_pow] at hlog
    have hprod : ((σ * (m + 1) : ℕ) : ℝ) ≤ ((σ : ℝ) + 16) * ((m : ℝ) + 16) := by
      push_cast; nlinarith
    have hlog2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (by nlinarith : 0 < σ * (m + 1))) hprod
    rw [Real.logb_mul (by positivity) (by positivity)] at hlog2
    have hm1_nn : 0 ≤ Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m + 1))
    rw [trieLowerBound_eq]
    have := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hlog, this, hm1_nn]
  have hls_ge4 : (4 : ℝ) ≤ Real.logb 2 ((σ : ℝ) + 16) := by
    have : (2 : ℝ) ^ (4 : ℕ) ≤ (σ : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) σ]
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h; exact h
  have hlls_le : Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) ≤ Real.logb 2 ((σ : ℝ) + 16) + 4 := by
    have hu : (0 : ℝ) < (Real.logb 2 ((σ : ℝ) + 16) + 4) / 4 := by linarith only [hls_ge4]
    have h1 := logb_two_le_two_mul hu
    have h2 : Real.logb 2 ((σ : ℝ) + 16) + 4 = 4 * ((Real.logb 2 ((σ : ℝ) + 16) + 4) / 4) := by ring
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
    conv_lhs => rw [h2, Real.logb_mul (by norm_num) hu.ne', h4]
    linarith only [h1, hls_ge4]
  have hpay_poly : (ahoCorePayLen false D hσ_pos ht1 : ℝ) ≤
      100 * ((m : ℝ) + 16) * (Real.logb 2 ((σ : ℝ) + 16) + 4) *
        (Real.logb 2 ((m : ℝ) + 16) + 4) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have h1 : (5 * ε / 8) * (m : ℝ) ≤ 2 * (m : ℝ) := by nlinarith only [_hε2, hm_nn]
    set A : ℝ := Real.logb 2 ((σ : ℝ) + 16) + 4
    set B : ℝ := Real.logb 2 ((m : ℝ) + 16) + 4
    have hAB : A + B ≤ A * B := by nlinarith only [hls_ge4, hlm_ge6]
    have hA_le : A ≤ A * B := by nlinarith only [hls_ge4, hlm_ge6]
    have h1_le : (1 : ℝ) ≤ A * B := by nlinarith only [hls_ge4, hlm_ge6]
    have hm_AB : (m : ℝ) * (Real.logb 2 ((σ : ℝ) + 16) + Real.logb 2 ((m : ℝ) + 16)) ≤
        (m : ℝ) * (A * B) := by
      have : Real.logb 2 ((σ : ℝ) + 16) + Real.logb 2 ((m : ℝ) + 16) ≤ A * B := by
        dsimp [A, B] at hAB ⊢; linarith only [hAB]
      exact mul_le_mul_of_nonneg_left this hm_nn
    have hA_nn : 0 ≤ A := by dsimp [A]; linarith only [hls_ge4]
    have h60A : 60 * A ≤ 100 * 16 * (A * B) := by linarith only [hA_le, hA_nn]
    have h2m : 2 * (m : ℝ) ≤ 2 * (m : ℝ) * (A * B) := by
      have := mul_le_mul_of_nonneg_left h1_le hm_nn; linarith only [this]
    have hAB_nn : 0 ≤ A * B := by linarith only [h1_le]
    have hgoal : (m : ℝ) * (A * B) + 2 * (m : ℝ) * (A * B) + 100 * 16 * (A * B) ≤
        100 * ((m : ℝ) + 16) * A * B := by
      have : 100 * ((m : ℝ) + 16) * A * B = 100 * (m : ℝ) * (A * B) + 100 * 16 * (A * B) := by ring
      rw [this]; nlinarith only [hm_nn, hAB_nn]
    have hpay' : (ahoCorePayLen false D hσ_pos ht1 : ℝ) ≤
        (m : ℝ) * (Real.logb 2 ((σ : ℝ) + 16) + Real.logb 2 ((m : ℝ) + 16)) +
          2 * (m : ℝ) + 60 * A := by
      dsimp only [A]; linarith only [hpay_le, hlb_le, hlls_le, h1]
    linarith only [hpay', hm_AB, h2m, h60A, hgoal]
  obtain ⟨hpay_coarse, hhdr_raw⟩ := optimal_header_and_coarse hσ hm64 hpay_poly
  have hwTop_lt := ahoCoreWTop_lt_two_pow_denseHb false D hσ_pos ht1 hpay_coarse
  have hhdr_le : (denseHb (σ * (m + 1)) : ℝ) + 11 * (ahoCoreWTop false D hσ_pos ht1 : ℝ) ≤
      (3 * ε / 8) * (m : ℝ) + 60 * Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) := by
    rw [ahoCoreWTop_eq]
    have hlm_pos : 0 ≤ Real.logb 2 ((m : ℝ) + 16) + 1 := by linarith only [hlm_ge6]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith only [hhdr_raw, hlog_m_le, hlm_pos, hε0, hm_nn]
  refine ⟨encodeAhoCore false D hσ_pos ht1, ?_, fun {w} T hw hw_bd {s₀} hHb hLen hout => ?_⟩
  · rw [length_encodeAhoCore]
    push_cast
    linarith only [hpay_le, hhdr_le]
  · obtain ⟨s', steps, hex, hv, ho, hst⟩ := exec_ahoCoreStmt false hσ D T hm1 ht1
      (fun h => by cases h) hwTop_lt hw hw_bd hHb hLen hout
    refine ⟨s', steps, ahoOptimalStmt_eq ▸ hex, hv, ho, ?_⟩
    have htm : t * T.length + (occurrences D T).length + 1 ≤
        t * (T.length + (occurrences D T).length + 1) := by
      rw [Nat.add_assoc (t * T.length), Nat.add_assoc T.length, Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ht1) _
    calc steps ≤ ahoCoreStepConst false * (t * T.length + (occurrences D T).length + 1) := hst
      _ ≤ ahoCoreStepConst false * (t * (T.length + (occurrences D T).length + 1)) :=
          Nat.mul_le_mul_left _ htm
      _ = (ahoCoreStepConst false * t) * (T.length + (occurrences D T).length + 1) := by ring

/-- **Theorem 2 (`theorem:main_theorem2`, `main.tex:352-358`)**:
For any constant `ε ∈ (0, 2)`, `trieLowerBound σ m` is a worst-case space lower bound for every
multiple pattern matching data structure, and there exist `η > 0`, `M₀`, and `C_time` such that
for every alphabet size `2 ≤ σ ≤ 2^m` and dictionary `D` with `M₀ ≤ m` and `d ≤ η · m`, there is
a bit-arena encoding `enc` occupying at most `trieLowerBound σ m + ε · m` bits while
`ahoOptimalStmt` finds all occurrences in any text `T` in `≤ C_time · (|T| + occ + 1)` Word-RAM
steps using `3 · max 1 ⌊√m⌋ + 5` scratch words. -/
theorem theorem_main_theorem2 (ε : ℝ) (hε0 : 0 < ε) (hε2 : ε < 2) :
    (∀ {σ m B : ℕ}, 1 ≤ σ →
      ∀ (enc_any : List (List (Fin σ)) → List Bool),
        (∀ D, trieEdgeCount D = m → (enc_any D).length ≤ B) →
        (∀ D₁ D₂, trieEdgeCount D₁ = m → trieEdgeCount D₂ = m →
          enc_any D₁ = enc_any D₂ → ∀ T, occurrences D₁ T = occurrences D₂ T) →
        trieLowerBound σ m ≤ (B : ℝ)) ∧
    ∃ (η : ℝ) (M₀ C_time : ℕ), 0 < η ∧
      ∀ {σ : ℕ}, 2 ≤ σ → ∀ (D : List (List (Fin σ))),
        M₀ ≤ trieEdgeCount D → (D.toFinset.card : ℝ) ≤ η * (trieEdgeCount D : ℝ) →
        σ ≤ 2 ^ trieEdgeCount D →
        let m := trieEdgeCount D
        ∃ enc : List Bool,
          (enc.length : ℝ) ≤ trieLowerBound σ m + ε * (m : ℝ) ∧
          (∀ {w : ℕ} (T : List (Fin σ)), 2 ^ 50 * (σ * (m + 1) + 16) ^ 6 ≤ 2 ^ w →
            T.length + enc.length + 4 * (m + 1) + 16 < 2 ^ w → ∀ {s₀ : RamState},
            s₀.env regTopHb = denseHb (σ * (m + 1)) → s₀.env regAhoLenT = T.length →
            s₀.output = [] → ∃ s' steps,
              ExecStmt w enc (ahoScratchWords m) (T.map Fin.val) s₀ ahoOptimalStmt s' steps ∧
              s'.env regAhoV = (num D (longestNodeSuffix D T) (isNode_longestNodeSuffix D T)).val ∧
              s'.output.map (fun p => (p.1, if h : p.2 < m + 1 then istr D ⟨p.2, h⟩ else [])) =
                occurrences D T ∧
              steps ≤ C_time * (T.length + (occurrences D T).length + 1)) := by
  refine ⟨fun hσ enc_any hlen hdet => trie_mpm_space_lower_bound hσ enc_any hlen hdet, ?_⟩
  obtain ⟨η, M₁, C_time, hη, hU⟩ :=
    theorem_main_theorem2_unconditional (ε / 2) (by linarith) (by linarith)
  obtain ⟨M₂, hM₂⟩ := logb_sublinear_nat (ε := ε / 2) (by linarith) 120 (by norm_num)
  refine ⟨η, max (max M₁ M₂) 16, C_time, hη, ?_⟩
  intro σ hσ D hm hdη hσ2 m
  have hmM1 : M₁ ≤ m := (le_max_left M₁ M₂).trans ((le_max_left _ _).trans hm)
  have hmM2 : M₂ ≤ m := (le_max_right M₁ M₂).trans ((le_max_left _ _).trans hm)
  have hm16 : 16 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨enc, hsp, hex⟩ := hU hσ D hmM1 hdη
  have hll_le : 120 * Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) ≤ (ε / 2) * (m : ℝ) := by
    have hσ16 : (σ : ℝ) + 16 ≤ (2 : ℝ) ^ (m + 1) := by
      have h1 : σ ≤ 2 ^ m := hσ2
      have h2 : 16 ≤ 2 ^ m :=
        (by decide : 16 ≤ 2 ^ 16).trans (Nat.pow_le_pow_right (by decide) hm16)
      have h3 : σ + 16 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      exact_mod_cast h3
    have hlog1 : Real.logb 2 ((σ : ℝ) + 16) ≤ (m : ℝ) + 1 := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hσ16
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
      push_cast at h; exact h
    have hlog2 : Real.logb 2 (Real.logb 2 ((σ : ℝ) + 16) + 4) ≤
        Real.logb 2 ((m : ℝ) + 16) + 1 := by
      have hpos : 0 < Real.logb 2 ((σ : ℝ) + 16) + 4 := by
        have : 0 ≤ Real.logb 2 ((σ : ℝ) + 16) :=
          Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) σ])
        linarith
      linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos
        (show Real.logb 2 ((σ : ℝ) + 16) + 4 ≤ (m : ℝ) + 16 by linarith)]
    linarith [hM₂ m hmM2]
  exact ⟨enc, by linarith, hex⟩

/-! ## Unconditional non-degenerate joint-hypothesis witnesses -/

/-- The 6-pattern, 12-edge binary dictionary `{aaba, aabb, aba, b, ba, bbbb}` from Figure 1
(`main.tex:160`, with `0 = a`, `1 = b`). -/
def fig1Dict : List (List (Fin 2)) :=
  [[0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0], [1], [1, 0], [1, 1, 1, 1]]

/-- Concrete verification of Figure 1 (`main.tex:160`): 6 distinct patterns, 12 trie edges, and
nonempty occurrences on text `baababa`. -/
theorem fig1Dict_witness :
    fig1Dict.length = 6 ∧
    fig1Dict.toFinset.card = 6 ∧
    trieEdgeCount fig1Dict = 12 ∧
    0 < (occurrences fig1Dict [1, 0, 0, 1, 0, 1, 0]).length := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · have hsub : ∀ u : List (Fin 2), IsNode fig1Dict u ↔
        u ∈ ({ [], [0], [0, 0], [0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1],
               [0, 1], [0, 1, 0], [1], [1, 0], [1, 1], [1, 1, 1], [1, 1, 1, 1] } :
             Finset (List (Fin 2))) := by
      intro u
      constructor
      · rintro (rfl | ⟨p, hp, hpre⟩)
        · decide
        · have hlen : u.length ≤ p.length := hpre.length_le
          have hu_eq : u = p.take u.length := by rcases hpre with ⟨t, rfl⟩; simp
          rw [hu_eq]
          set k := u.length
          simp only [fig1Dict, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · have hk : k ≤ 4 := hlen; interval_cases k <;> decide
          · have hk : k ≤ 4 := hlen; interval_cases k <;> decide
          · have hk : k ≤ 3 := hlen; interval_cases k <;> decide
          · have hk : k ≤ 1 := hlen; interval_cases k <;> decide
          · have hk : k ≤ 2 := hlen; interval_cases k <;> decide
          · have hk : k ≤ 4 := hlen; interval_cases k <;> decide
      · intro hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [IsNode, fig1Dict, List.mem_cons, List.not_mem_nil, or_false]
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨[0, 0, 1, 0], Or.inl rfl, by decide⟩
        · exact Or.inr ⟨[0, 0, 1, 0], Or.inl rfl, by decide⟩
        · exact Or.inr ⟨[0, 0, 1, 0], Or.inl rfl, by decide⟩
        · exact Or.inr ⟨[0, 0, 1, 0], Or.inl rfl, by decide⟩
        · exact Or.inr ⟨[0, 0, 1, 1], Or.inr (Or.inl rfl), by decide⟩
        · exact Or.inr ⟨[0, 1, 0], Or.inr (Or.inr (Or.inl rfl)), by decide⟩
        · exact Or.inr ⟨[0, 1, 0], Or.inr (Or.inr (Or.inl rfl)), by decide⟩
        · exact Or.inr ⟨[1], Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
        · exact Or.inr ⟨[1, 0], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide⟩
        · exact Or.inr ⟨[1, 1, 1, 1], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩
        · exact Or.inr ⟨[1, 1, 1, 1], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩
        · exact Or.inr ⟨[1, 1, 1, 1], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩
    have hnodes : trieNodes fig1Dict =
        ({[], [0], [0, 0], [0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1],
          [0, 1], [0, 1, 0], [1], [1, 0], [1, 1], [1, 1, 1], [1, 1, 1, 1]} :
          Finset (List (Fin 2))) := by
      ext u; rw [mem_trieNodes_iff, hsub]
    have h13 : (trieNodes fig1Dict).card = 13 := by rw [hnodes]; decide
    have hsucc := card_trieNodes_eq_succ fig1Dict
    omega
  · have hmem : (1, ([1] : List (Fin 2))) ∈ occurrences fig1Dict [1, 0, 0, 1, 0, 1, 0] := by
      rw [mem_occurrences_iff]
      refine ⟨by decide, by decide, by decide, by decide⟩
    exact List.length_pos_of_mem hmem

private theorem trieEdgeCount_singleton_replicate (m : ℕ) :
    trieEdgeCount ([List.replicate m (0 : Fin 2)] : List (List (Fin 2))) = m := by
  have hnodes : trieNodes ([List.replicate m (0 : Fin 2)] : List (List (Fin 2))) =
      (Finset.range (m + 1)).image (fun k => List.replicate k (0 : Fin 2)) := by
    ext u
    rw [mem_trieNodes_iff, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨p, hp, hpre⟩)
      · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), rfl⟩
      · simp only [List.mem_singleton] at hp; subst hp
        refine ⟨u.length, Finset.mem_range.mpr (Nat.lt_succ_of_le
          (by simpa [List.length_replicate] using hpre.length_le)), ?_⟩
        apply List.ext_getElem (by simp)
        intro i hi _
        have hget := hpre.getElem (by simpa using hi)
        simp only [List.getElem_replicate] at hget ⊢
        exact hget.symm
    · rintro ⟨k, hk, rfl⟩
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      refine Or.inr ⟨List.replicate m 0, List.mem_singleton_self _, ⟨List.replicate (m - k) 0, ?_⟩⟩
      rw [← List.replicate_add, Nat.add_sub_cancel' hkm]
  have hinj : Set.InjOn (fun k => List.replicate k (0 : Fin 2))
      (Finset.range (m + 1) : Set ℕ) := fun a _ b _ h => by
    simpa [List.length_replicate] using congrArg List.length h
  have hcard : (trieNodes ([List.replicate m (0 : Fin 2)] : List (List (Fin 2)))).card = m + 1 := by
    rw [hnodes, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsucc := card_trieNodes_eq_succ ([List.replicate m (0 : Fin 2)] : List (List (Fin 2)))
  omega

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1**:
for the parameters `(ε, δ, α) = (1/2, 1/2, 1/2)` and `σ = 2`, there exist a dictionary `D` of
size `m ≥ M₀` (`m ≥ 16`), a text `T` with at least one occurrence, an encoding `enc`, a word size
`w`, and a clean initial state `s₀` satisfying every hypothesis and conclusion of
`theorem_compact_tree` and `theorem_compact_tree_of_two_mul_le`. -/
theorem theorem_compact_tree_nonvacuous_witness :
    ∃ (C_time C_d M₀ : ℕ) (D : List (List (Fin 2))) (T : List (Fin 2)) (enc : List Bool)
      (w : ℕ) (s₀ s' : RamState) (steps : ℕ),
      M₀ ≤ trieEdgeCount D ∧ 16 ≤ trieEdgeCount D ∧
      (2 : ℝ) ≤ (trieEdgeCount D : ℝ) ^ ((1 / 2 : ℝ)) ∧
      2 * D.toFinset.card ≤ trieEdgeCount D ∧
      0 < (occurrences D T).length ∧
      (enc.length : ℝ) ≤
        (trieEdgeCount D : ℝ) * trieEntropy D 0 + 1.443 * (trieEdgeCount D : ℝ) +
          (1 / 2 : ℝ) * (trieEdgeCount D : ℝ) +
          (C_d : ℝ) * ((D.toFinset.card : ℝ) *
            Real.logb 2 ((trieEdgeCount D : ℝ) / (D.toFinset.card : ℝ))) ∧
      ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) s₀
        ahoCompactStmt s' steps ∧
      s'.output.map (fun p =>
        (p.1, if h : p.2 < trieEdgeCount D + 1 then istr D ⟨p.2, h⟩ else [])) =
        occurrences D T ∧
      steps ≤ C_time * (T.length + (occurrences D T).length + 1) := by
  obtain ⟨C_time, C_d, M₀, hT1⟩ := theorem_compact_tree_of_two_mul_le (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set m := max M₀ 16
  let D : List (List (Fin 2)) := [List.replicate m 0]
  have hm_eq : trieEdgeCount D = m := trieEdgeCount_singleton_replicate m
  have hm16 : 16 ≤ m := le_max_right M₀ 16
  have hσm : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]
    have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
    linarith
  have hd_eq : D.toFinset.card = 1 := by simp [D]
  obtain ⟨enc, hsp, hex⟩ := hT1 (by decide : 2 ≤ 2) D (hm_eq ▸ le_max_left M₀ 16)
    (hm_eq ▸ hσm) (by rw [hm_eq, hd_eq]; omega)
  let T : List (Fin 2) := List.replicate m 0
  set w := Nat.log 2 (2 ^ 50 * (2 * (m + 1) + 16) ^ 6 + T.length + enc.length +
    4 * (m + 1) + 16) + 2
  have hw_gt : 2 ^ 50 * (2 * (m + 1) + 16) ^ 6 + T.length + enc.length + 4 * (m + 1) + 16 <
      2 ^ w := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (2 ^ 50 * (2 * (m + 1) + 16) ^ 6 + T.length + enc.length + 4 * (m + 1) + 16)
    have h2 : 2 ^ (Nat.log 2 (2 ^ 50 * (2 * (m + 1) + 16) ^ 6 + T.length + enc.length +
        4 * (m + 1) + 16) + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let s₀ : RamState :=
    { env := Function.update (Function.update (fun _ => 0) regTopHb (denseHb (2 * (m + 1))))
        regAhoLenT T.length
      scratch := fun _ => 0
      output := [] }
  obtain ⟨s', steps, hexec, _, hout, hst⟩ := hex (w := w) T
    (by rw [hm_eq]; omega) (by rw [hm_eq]; omega)
    (s₀ := s₀)
    (by simp [s₀, hm_eq, Function.update_of_ne (by decide : regTopHb ≠ regAhoLenT)])
    (by simp [s₀]) rfl
  have hocc_pos : 0 < (occurrences D T).length := by
    have hmem : (m, List.replicate m (0 : Fin 2)) ∈ occurrences D T := by
      rw [mem_occurrences_iff]
      refine ⟨by simp [T], by intro h; have := congrArg List.length h; simp at this; omega,
        List.mem_singleton_self _, by simp [T]⟩
    exact List.length_pos_of_mem hmem
  exact ⟨C_time, C_d, M₀, D, T, enc, w, s₀, s', steps,
    hm_eq ▸ le_max_left M₀ 16, hm_eq ▸ hm16, hm_eq ▸ hσm, by rw [hm_eq, hd_eq]; omega,
    hocc_pos, hsp 0 (by simp), hexec, hout, hst⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 2**:
for `ε = 1/2` and `σ = 2`, there exist a dictionary `D` with `M₀ ≤ m`, `d ≤ η · m`, `2 ≤ 2^m`,
a text `T` with at least one occurrence, an encoding `enc` achieving `enc.length ≤ L(2, m) + m/2`,
and a complete `ahoOptimalStmt` Word-RAM execution matching `occurrences D T`. -/
theorem theorem_main_theorem2_nonvacuous_witness :
    ∃ (η : ℝ) (M₀ C_time : ℕ) (D : List (List (Fin 2))) (T : List (Fin 2)) (enc : List Bool)
      (w : ℕ) (s₀ s' : RamState) (steps : ℕ),
      0 < η ∧ M₀ ≤ trieEdgeCount D ∧ 16 ≤ trieEdgeCount D ∧
      (D.toFinset.card : ℝ) ≤ η * (trieEdgeCount D : ℝ) ∧
      2 ≤ 2 ^ trieEdgeCount D ∧
      0 < (occurrences D T).length ∧
      (enc.length : ℝ) ≤ trieLowerBound 2 (trieEdgeCount D) + (1 / 2 : ℝ) * (trieEdgeCount D : ℝ) ∧
      ExecStmt w enc (ahoScratchWords (trieEdgeCount D)) (T.map Fin.val) s₀
        ahoOptimalStmt s' steps ∧
      s'.output.map (fun p =>
        (p.1, if h : p.2 < trieEdgeCount D + 1 then istr D ⟨p.2, h⟩ else [])) =
        occurrences D T ∧
      steps ≤ C_time * (T.length + (occurrences D T).length + 1) := by
  obtain ⟨_, η, M₀, C_time, hη, hT2⟩ := theorem_main_theorem2 (1 / 2) (by norm_num) (by norm_num)
  set m := max (max M₀ (Nat.ceil (1 / η) + 1)) 16
  let D : List (List (Fin 2)) := [List.replicate m 0]
  have hm_eq : trieEdgeCount D = m := trieEdgeCount_singleton_replicate m
  have hm16 : 16 ≤ m := le_max_right _ 16
  have hd_eq : D.toFinset.card = 1 := by simp [D]
  have hdη : (D.toFinset.card : ℝ) ≤ η * (trieEdgeCount D : ℝ) := by
    rw [hd_eq, hm_eq, Nat.cast_one]
    have h1 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / η) : ℝ) ≤ (m : ℝ) := by
      have : Nat.ceil (1 / η) ≤ m :=
        (Nat.le_succ _).trans ((le_max_right M₀ _).trans (le_max_left _ 16))
      exact_mod_cast this
    exact (div_le_iff₀ hη).mp (h1.trans h2) |> fun h => by linarith
  have h2pow : 2 ≤ 2 ^ m := (by decide : 2 ≤ 2 ^ 16).trans (Nat.pow_le_pow_right (by decide) hm16)
  obtain ⟨enc, hsp, hex⟩ := hT2 (by decide : 2 ≤ 2) D
    (hm_eq ▸ (le_max_left M₀ _).trans (le_max_left _ 16)) hdη (hm_eq ▸ h2pow)
  let T : List (Fin 2) := List.replicate m 0
  set w := Nat.log 2 (2 ^ 50 * (2 * (m + 1) + 16) ^ 6 + T.length + enc.length +
    4 * (m + 1) + 16) + 2
  have hw_gt : 2 ^ 50 * (2 * (m + 1) + 16) ^ 6 + T.length + enc.length + 4 * (m + 1) + 16 <
      2 ^ w := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (2 ^ 50 * (2 * (m + 1) + 16) ^ 6 + T.length + enc.length + 4 * (m + 1) + 16)
    have h2 : 2 ^ (Nat.log 2 (2 ^ 50 * (2 * (m + 1) + 16) ^ 6 + T.length + enc.length +
        4 * (m + 1) + 16) + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let s₀ : RamState :=
    { env := Function.update (Function.update (fun _ => 0) regTopHb (denseHb (2 * (m + 1))))
        regAhoLenT T.length
      scratch := fun _ => 0
      output := [] }
  obtain ⟨s', steps, hexec, _, hout, hst⟩ := hex (w := w) T
    (by rw [hm_eq]; omega) (by rw [hm_eq]; omega)
    (s₀ := s₀)
    (by simp [s₀, hm_eq, Function.update_of_ne (by decide : regTopHb ≠ regAhoLenT)])
    (by simp [s₀]) rfl
  have hocc_pos : 0 < (occurrences D T).length := by
    have hmem : (m, List.replicate m (0 : Fin 2)) ∈ occurrences D T := by
      rw [mem_occurrences_iff]
      refine ⟨by simp [T], by intro h; have := congrArg List.length h; simp at this; omega,
        List.mem_singleton_self _, by simp [T]⟩
    exact List.length_pos_of_mem hmem
  exact ⟨η, M₀, C_time, D, T, enc, w, s₀, s', steps, hη,
    hm_eq ▸ (le_max_left M₀ _).trans (le_max_left _ 16), hm_eq ▸ hm16,
    hdη, hm_eq ▸ h2pow, hocc_pos, hsp, hexec, hout, hst⟩

end Papers.arxiv_1811_01248
