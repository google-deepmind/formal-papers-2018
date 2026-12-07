module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v2,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.RareEventsBipartite

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Heavy Subsets in Equal-Sided Bipartite Graphs

This module proves the bipartite heavy-subset lemma underlying the base case `k = 2` of Lemma 3.12
(`lem:seq`) in Bienvenu–Csima–Harrison-Trainor (`arXiv:1806.05936v2`, Section 3.3, lines 704–762).

## Main declarations

- `Papers.arxiv_1806_05936.exists_bipartite_heavy_subset`: for `β ∈ (0, 1)`, any `C : ℝ`, and
  any `D : ℕ`, for all sufficiently large `n'`, every simple equal-sided bipartite graph `(L, R, S)`
  on `Fin (2 ^ n')` (`#L = #R = 2 ^ (n' - 1)`) with `#S ≥ 2 ^ ((2 - β) * n' - C)` admits a vertex
  subset `U` with `#U ≤ 2 ^ (β * n')` inducing at least `2 ^ (β * n' + D)` edges of `S`.

## Source correspondence

- `dimension_extractors_6.tex` (`arXiv:1806.05936v2`, Section 3.3,
  lines 704–762, Cases 1 and 2 of the `k = 2` base case of Lemma 3.12).
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1806_05936

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Finset Nat NNReal ProbabilityTheory Topology unitInterval

section BipartiteHeavy

private lemma natCast_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ (m - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((m : ℝ) - 1) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hm, Nat.cast_one]

/-- Bipartite heavy-subset existence: for `β ∈ (0, 1)`, `C : ℝ`, and `D : ℕ`, there exists `N₀`
such that for every `n' ≥ N₀` and every equal-sided simple bipartite graph `(L, R, S)` on
`Fin (2 ^ n')` with `#L = #R = 2 ^ (n' - 1)` and `#S ≥ 2 ^ ((2 - β) * n' - C)`, there is a vertex
subset `U ⊆ Fin (2 ^ n')` with `#U ≤ 2 ^ (β * n')` and `#(S.filter (· ⊆ U)) ≥ 2 ^ (β * n' + D)`. -/
theorem exists_bipartite_heavy_subset {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {C : ℝ} {D : ℕ} :
    ∃ N₀ : ℕ, ∀ n' ≥ N₀,
      ∀ (L R : Finset (Fin (2 ^ n'))) (S : Finset (Finset (Fin (2 ^ n')))),
        Disjoint L R → #L = 2 ^ (n' - 1) → #R = 2 ^ (n' - 1) →
        (∀ e ∈ S, #e = 2 ∧ (e ∩ L).Nonempty ∧ (e ∩ R).Nonempty) →
        (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C) ≤ (#S : ℝ) →
        ∃ U : Finset (Fin (2 ^ n')), (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n' : ℝ)) ∧
          (2 : ℝ) ^ (β * (n' : ℝ) + (D : ℝ)) ≤
            (#(S.filter fun e ↦ e ⊆ U) : ℝ) := by
  classical
  -- Constants independent of n'
  let M : ℕ := 2 ^ (D + 2)
  let c₀ : ℝ := (2 : ℝ) ^ (-C - 6)
  let C₀ : ℝ := (2 : ℝ) ^ ((D : ℝ) + 1)
  have hc₀_pos : 0 < c₀ := by positivity
  let eps : ℝ := ((c₀ / 2) ^ M / (M ! : ℝ)) * Real.exp (-2 * C₀)
  have heps_pos : 0 < eps := by positivity
  -- Threshold N₀ large enough for all asymptotic bounds in Case 1 and Case 2
  have hlin1 : ∃ N₁ : ℕ, ∀ m ≥ N₁,
      (4 : ℝ) ≤ (2 : ℝ) ^ (β * (m : ℝ) - 1) ∧
      (2 : ℝ) ^ ((m : ℝ) + (D : ℝ) + 2) ≤ (2 : ℝ) ^ ((2 - β) * (m : ℝ) - C) ∧
      (2 : ℝ) ^ (β * (m : ℝ) - 1) ≤ (2 : ℝ) ^ ((m : ℝ) - 2) ∧
      (2 * M : ℝ) ≤ (2 : ℝ) ^ ((1 - β) * (m : ℝ) - C - 2) ∧
      (2 : ℝ) ^ ((β - 1) * (m : ℝ) - 3) ≤ 1 / 2 ∧
      (2 : ℝ) ^ (-(2 : ℝ) ^ (β * (m : ℝ) - 1)) < eps / 2 ∧
      (2 : ℝ) ^ (β * (m : ℝ)) ≤ eps * (2 : ℝ) ^ ((m : ℝ) - C - (D : ℝ) - 6) := by
    have h1 : ∀ᶠ m : ℕ in atTop, (4 : ℝ) ≤ (2 : ℝ) ^ (β * (m : ℝ) - 1) := by
      have ht : Tendsto (fun m : ℕ ↦ β * (m : ℝ) - 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop hβ0).atTop_add tendsto_const_nhds
      exact (ht.eventually (eventually_ge_atTop (2 : ℝ))).mono fun m hm ↦ by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (β * (m : ℝ) - 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    have h2 : ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ ((m : ℝ) + (D : ℝ) + 2) ≤ (2 : ℝ) ^ ((2 - β) * (m : ℝ) - C) := by
      have ht : Tendsto (fun m : ℕ ↦ (1 - β) * (m : ℝ) - (C + (D : ℝ) + 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hβ1)).atTop_add tendsto_const_nhds
      exact (ht.eventually (eventually_ge_atTop 0)).mono fun m hm ↦
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (β * (m : ℝ) - 1) ≤ (2 : ℝ) ^ ((m : ℝ) - 2) := by
      have ht : Tendsto (fun m : ℕ ↦ (1 - β) * (m : ℝ) - 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hβ1)).atTop_add tendsto_const_nhds
      exact (ht.eventually (eventually_ge_atTop 0)).mono fun m hm ↦
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : ∀ᶠ m : ℕ in atTop,
        (2 * M : ℝ) ≤ (2 : ℝ) ^ ((1 - β) * (m : ℝ) - C - 2) := by
      have ht : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((1 - β) * (m : ℝ) - C - 2)) atTop atTop :=
        (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
          (((tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hβ1)).atTop_add
            tendsto_const_nhds).atTop_add tendsto_const_nhds)
      exact ht.eventually (eventually_ge_atTop (2 * M : ℝ))
    have h5 : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ ((β - 1) * (m : ℝ) - 3) ≤ 1 / 2 := by
      have ht : Tendsto (fun m : ℕ ↦ (1 - β) * (m : ℝ) + 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hβ1)).atTop_add tendsto_const_nhds
      exact (ht.eventually (eventually_ge_atTop 0)).mono fun m hm ↦ by
        calc (2 : ℝ) ^ ((β - 1) * (m : ℝ) - 3)
            ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
    have h6 : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (-(2 : ℝ) ^ (β * (m : ℝ) - 1)) < eps / 2 := by
      have ht1 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (β * (m : ℝ) - 1)) atTop atTop :=
        (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
          ((tendsto_natCast_atTop_atTop.const_mul_atTop hβ0).atTop_add tendsto_const_nhds)
      have ht2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((2 : ℝ) ^ (β * (m : ℝ) - 1))) atTop atTop :=
        (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp ht1
      exact (ht2.eventually (eventually_gt_atTop (2 / eps))).mono fun m hm ↦ by
        rw [Real.rpow_neg (by norm_num), inv_eq_one_div]
        have hpos : 0 < (2 : ℝ) ^ ((2 : ℝ) ^ (β * (m : ℝ) - 1)) := by positivity
        rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        have hmul := mul_lt_mul_of_pos_left hm heps_pos
        rw [mul_div_cancel₀ 2 heps_pos.ne'] at hmul
        linarith
    have h7 : ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (β * (m : ℝ)) ≤ eps * (2 : ℝ) ^ ((m : ℝ) - C - (D : ℝ) - 6) := by
      have ht : Tendsto
          (fun m : ℕ ↦ (2 : ℝ) ^ ((1 - β) * (m : ℝ) - C - (D : ℝ) - 6)) atTop atTop :=
        (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
          ((((tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hβ1)).atTop_add
            tendsto_const_nhds).atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
      exact (ht.eventually (eventually_ge_atTop (eps⁻¹))).mono fun m hm ↦ by
        have hmul := mul_le_mul_of_nonneg_left hm heps_pos.le
        rw [mul_inv_cancel₀ heps_pos.ne'] at hmul
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (β * (m : ℝ)) := by positivity
        have hmul2 := mul_le_mul_of_nonneg_right hmul hpow_pos.le
        rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num)] at hmul2
        have hexp : (1 - β) * (m : ℝ) - C - (D : ℝ) - 6 + β * (m : ℝ) =
            (m : ℝ) - C - (D : ℝ) - 6 := by ring
        rwa [hexp] at hmul2
    have hall := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7)))))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hall
    exact ⟨max N₁ 3, fun m hm ↦ hN₁ m ((le_max_left N₁ 3).trans hm)⟩
  obtain ⟨N₀, hN₀⟩ := hlin1
  refine ⟨max N₀ 3, fun n' hn' L R S hdisj hLcard hRcard hS_bip hScard ↦ ?_⟩
  have hn3 : 3 ≤ n' := (le_max_right N₀ 3).trans hn'
  obtain ⟨h_4le, h_sub_edges, h_A_le_L, h_2M_le, h_p_half, h_ch_eps, h_eps_dom⟩ :=
    hN₀ n' ((le_max_left N₀ 3).trans hn')
  let degL (x : Fin (2 ^ n')) : ℕ := #(S.filter fun e ↦ x ∈ e)
  let degLR (A : Finset (Fin (2 ^ n'))) (y : Fin (2 ^ n')) : ℕ :=
    #(S.filter fun e ↦ y ∈ e ∧ (e ∩ A).Nonempty)
  have hS_unique : ∀ e ∈ S, ∃ x ∈ L, ∃ y ∈ R, e = {x, y} := by
    intro e he
    obtain ⟨h2, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hS_bip e he
    have hx_e : x ∈ e := (Finset.mem_inter.mp hx).1
    have hx_L : x ∈ L := (Finset.mem_inter.mp hx).2
    have hy_e : y ∈ e := (Finset.mem_inter.mp hy).1
    have hy_R : y ∈ R := (Finset.mem_inter.mp hy).2
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hx_L (h ▸ hy_R)
    have hsub : ({x, y} : Finset (Fin (2 ^ n'))) ⊆ e := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx_e
      · rw [Finset.mem_singleton.mp hz']; exact hy_e
    have hcard_pair : #({x, y} : Finset (Fin (2 ^ n'))) = 2 := Finset.card_pair hxy
    exact ⟨x, hx_L, y, hy_R, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
  have hsum_degL : ∑ x ∈ L, degL x = #S := by
    calc
      ∑ x ∈ L, degL x = ∑ x ∈ L, ∑ e ∈ S, if x ∈ e then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.card_filter _ _
      _ = ∑ e ∈ S, ∑ x ∈ L, if x ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ _e ∈ S, 1 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        obtain ⟨x, hxL, y, hyR, rfl⟩ := hS_unique e he
        have hy_notL : y ∉ L := Finset.disjoint_right.mp hdisj hyR
        have hfil : L.filter (fun z ↦ z ∈ ({x, y} : Finset (Fin (2 ^ n')))) = {x} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hzL, rfl | rfl⟩
            · rfl
            · exact absurd hzL hy_notL
          · rintro rfl
            exact ⟨hxL, Or.inl rfl⟩
        rw [← Finset.card_filter, hfil, Finset.card_singleton]
      _ = #S := by simp
  let a : ℕ := Nat.floor ((2 : ℝ) ^ (β * (n' : ℝ) - 1))
  have ha_ge4 : 4 ≤ a := Nat.le_floor h_4le
  have ha_le_pow : (a : ℝ) ≤ (2 : ℝ) ^ (β * (n' : ℝ) - 1) := Nat.floor_le (by positivity)
  have ha_ge_half : (2 : ℝ) ^ (β * (n' : ℝ) - 2) ≤ (a : ℝ) := by
    have hlt : (2 : ℝ) ^ (β * (n' : ℝ) - 1) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (2 : ℝ) ^ (β * (n' : ℝ) - 1) = 2 * (2 : ℝ) ^ (β * (n' : ℝ) - 2) := by
      rw [show β * (n' : ℝ) - 1 = (β * (n' : ℝ) - 2) + 1 by ring, Real.rpow_add (by norm_num),
        Real.rpow_one]
      ring
    linarith
  have ha_le_L : a ≤ #L := by
    rw [hLcard]
    have hleR : (a : ℝ) ≤ ((2 ^ (n' - 1) : ℕ) : ℝ) := by
      rw [natCast_two_pow_sub_one (by omega)]
      exact ha_le_pow.trans (h_A_le_L.trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
    exact_mod_cast hleR
  have ha_le_R : a ≤ #R := by rwa [hRcard, ← hLcard]
  obtain ⟨A, hAL, hAcard, hAord, _⟩ := exists_subset_largest_sum L degL a ha_le_L
  by_cases hCase1 : (2 : ℝ) ^ ((n' : ℝ) + (D : ℝ) + 1) ≤ (∑ x ∈ A, (degL x : ℝ))
  · -- Case 1 (L711–713)
    obtain ⟨B, hBR, hBcard, _, hBavg⟩ := exists_subset_largest_sum R (degLR A) a ha_le_R
    have hsum_degLR : ∑ y ∈ R, degLR A y = ∑ x ∈ A, degL x := by
      have hLHS : ∑ y ∈ R, degLR A y = #(S.filter fun e ↦ (e ∩ A).Nonempty) := by
        calc
          ∑ y ∈ R, degLR A y
            = ∑ y ∈ R, ∑ e ∈ S, if y ∈ e ∧ (e ∩ A).Nonempty then 1 else 0 := by
              refine Finset.sum_congr rfl fun y _ ↦ Finset.card_filter _ _
          _ = ∑ e ∈ S, ∑ y ∈ R, if y ∈ e ∧ (e ∩ A).Nonempty then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ S, if (e ∩ A).Nonempty then 1 else 0 := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              obtain ⟨x, hxL, y, hyR, rfl⟩ := hS_unique e he
              have hx_notR : x ∉ R := Finset.disjoint_left.mp hdisj hxL
              by_cases hA : (({x, y} : Finset (Fin (2 ^ n'))) ∩ A).Nonempty
              · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hA))]
                have hfil : R.filter (fun z ↦ z ∈ ({x, y} : Finset (Fin (2 ^ n'))) ∧
                    (({x, y} : Finset (Fin (2 ^ n'))) ∩ A).Nonempty) = {y} := by
                  ext z
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hA,
                    and_true]
                  constructor
                  · rintro ⟨hzR, rfl | rfl⟩
                    · exact absurd hzR hx_notR
                    · rfl
                  · rintro rfl
                    exact ⟨hyR, Or.inr rfl⟩
                rw [← Finset.card_filter, hfil, Finset.card_singleton]
              · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h))]
                simp [hA]
          _ = #(S.filter fun e ↦ (e ∩ A).Nonempty) := (Finset.card_filter _ _).symm
      have hRHS : ∑ x ∈ A, degL x = #(S.filter fun e ↦ (e ∩ A).Nonempty) := by
        calc
          ∑ x ∈ A, degL x = ∑ x ∈ A, ∑ e ∈ S, if x ∈ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.card_filter _ _
          _ = ∑ e ∈ S, ∑ x ∈ A, if x ∈ e then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ S, if (e ∩ A).Nonempty then 1 else 0 := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            obtain ⟨x, hxL, y, hyR, rfl⟩ := hS_unique e he
            have hy_notA : y ∉ A := fun hyA ↦ Finset.disjoint_right.mp hdisj hyR (hAL hyA)
            by_cases hxA : x ∈ A
            · have hne : (({x, y} : Finset (Fin (2 ^ n'))) ∩ A).Nonempty :=
                ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x {y}, hxA⟩⟩
              rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hne))]
              have hfil : A.filter (fun z ↦ z ∈ ({x, y} : Finset (Fin (2 ^ n')))) = {x} := by
                ext z
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hzA, rfl | rfl⟩
                  · rfl
                  · exact absurd hzA hy_notA
                · rintro rfl
                  exact ⟨hxA, Or.inl rfl⟩
              rw [← Finset.card_filter, hfil, Finset.card_singleton]
            · have hne : ¬(({x, y} : Finset (Fin (2 ^ n'))) ∩ A).Nonempty := by
                rintro ⟨z, hz⟩
                obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
                rcases Finset.mem_insert.mp hz1 with rfl | hz'
                · exact hxA hz2
                · rw [Finset.mem_singleton.mp hz'] at hz2
                  exact hy_notA hz2
              rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
              refine Finset.sum_eq_zero fun z hzA ↦ ?_
              have hzn : z ∉ ({x, y} : Finset (Fin (2 ^ n'))) := by
                intro hz1
                rcases Finset.mem_insert.mp hz1 with rfl | hz'
                · exact hxA hzA
                · rw [Finset.mem_singleton.mp hz'] at hzA
                  exact hy_notA hzA
              simp [hzn]
          _ = #(S.filter fun e ↦ (e ∩ A).Nonempty) := (Finset.card_filter _ _).symm
      rw [hLHS, hRHS]
    have hAB_edges : ∑ y ∈ B, degLR A y ≤ #(S.filter fun e ↦ e ⊆ A ∪ B) := by
      have h1 : ∑ y ∈ B, degLR A y =
          #(S.filter fun e ↦ (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty) := by
        calc
          ∑ y ∈ B, degLR A y
            = ∑ y ∈ B, ∑ e ∈ S, if y ∈ e ∧ (e ∩ A).Nonempty then 1 else 0 := by
              refine Finset.sum_congr rfl fun y _ ↦ Finset.card_filter _ _
          _ = ∑ e ∈ S, ∑ y ∈ B, if y ∈ e ∧ (e ∩ A).Nonempty then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ S, if (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty then 1 else 0 := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              obtain ⟨x, hxL, y, hyR, rfl⟩ := hS_unique e he
              have hx_notB : x ∉ B := fun hxB ↦ Finset.disjoint_left.mp hdisj hxL (hBR hxB)
              by_cases hcond : (({x, y} : Finset (Fin (2 ^ n'))) ∩ A).Nonempty ∧
                  (({x, y} : Finset (Fin (2 ^ n'))) ∩ B).Nonempty
              · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
                have hyB : y ∈ B := by
                  obtain ⟨z, hz⟩ := hcond.2
                  obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
                  rcases Finset.mem_insert.mp hz1 with rfl | hz'
                  · exact absurd hz2 hx_notB
                  · rwa [← Finset.mem_singleton.mp hz']
                have hfil : B.filter (fun z ↦ z ∈ ({x, y} : Finset (Fin (2 ^ n'))) ∧
                    (({x, y} : Finset (Fin (2 ^ n'))) ∩ A).Nonempty) = {y} := by
                  ext z
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                    hcond.1, and_true]
                  constructor
                  · rintro ⟨hzB, rfl | rfl⟩
                    · exact absurd hzB hx_notB
                    · rfl
                  · rintro rfl
                    exact ⟨hyB, Or.inr rfl⟩
                rw [← Finset.card_filter, hfil, Finset.card_singleton]
              · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))]
                refine Finset.sum_eq_zero fun z hzB ↦ ?_
                have hze : ¬(z ∈ ({x, y} : Finset (Fin (2 ^ n'))) ∧
                    (({x, y} : Finset (Fin (2 ^ n'))) ∩ A).Nonempty) := fun h ↦
                  hcond ⟨h.2, ⟨z, Finset.mem_inter.mpr ⟨h.1, hzB⟩⟩⟩
                exact ite_eq_right_iff.mpr fun h ↦ False.elim (hze h)
          _ = #(S.filter fun e ↦ (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty) :=
            (Finset.card_filter _ _).symm
      rw [h1]
      refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨heS, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Finset.mem_filter.mp he
      obtain ⟨x, hxL, y, hyR, rfl⟩ := hS_unique e heS
      have hxA : x ∈ A := by
        obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
        rcases Finset.mem_insert.mp hu1 with rfl | hu'
        · exact hu2
        · rw [Finset.mem_singleton.mp hu'] at hu2
          exact absurd (hAL hu2) (Finset.disjoint_right.mp hdisj hyR)
      have hyB : y ∈ B := by
        obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_insert.mp hv1 with rfl | hv'
        · exact absurd (hBR hv2) (Finset.disjoint_left.mp hdisj hxL)
        · rwa [← Finset.mem_singleton.mp hv']
      refine Finset.mem_filter.mpr ⟨heS, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_union_left B hxA
      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_union_right A hyB
    refine ⟨A ∪ B, ?_, ?_⟩
    · have hcardU : #(A ∪ B) ≤ 2 * a := by
        calc #(A ∪ B) ≤ #A + #B := Finset.card_union_le A B
          _ = 2 * a := by rw [hAcard, hBcard]; ring
      have h2a : (2 : ℝ) * (a : ℝ) ≤ (2 : ℝ) ^ (β * (n' : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left ha_le_pow (by norm_num : (0 : ℝ) ≤ 2)
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (β * (n' : ℝ) - 1) = (2 : ℝ) ^ (β * (n' : ℝ)) := by
          rw [show β * (n' : ℝ) = (β * (n' : ℝ) - 1) + 1 by ring, Real.rpow_add (by norm_num),
            Real.rpow_one]
          ring
        linarith
      exact (by exact_mod_cast hcardU : (#(A ∪ B) : ℝ) ≤ 2 * (a : ℝ)).trans h2a
    · have hBavgR : (a : ℝ) * (∑ x ∈ A, (degL x : ℝ)) ≤
          ((2 ^ (n' - 1) : ℕ) : ℝ) * (∑ y ∈ B, (degLR A y : ℝ)) := by
        rw [hsum_degLR, hRcard] at hBavg
        exact_mod_cast hBavg
      rw [natCast_two_pow_sub_one (by omega)] at hBavgR
      have hprod_ge : (2 : ℝ) ^ ((n' : ℝ) - 1) * (2 : ℝ) ^ (β * (n' : ℝ) + (D : ℝ)) ≤
          (a : ℝ) * (∑ x ∈ A, (degL x : ℝ)) := by
        have h1 : (2 : ℝ) ^ ((n' : ℝ) - 1) * (2 : ℝ) ^ (β * (n' : ℝ) + (D : ℝ)) =
            (2 : ℝ) ^ (β * (n' : ℝ) - 2) * (2 : ℝ) ^ ((n' : ℝ) + (D : ℝ) + 1) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
        rw [h1]
        exact mul_le_mul ha_ge_half hCase1 (by positivity) (by positivity)
      have hle_sum : (2 : ℝ) ^ (β * (n' : ℝ) + (D : ℝ)) ≤ (∑ y ∈ B, (degLR A y : ℝ)) :=
        le_of_mul_le_mul_left (hprod_ge.trans hBavgR)
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n' : ℝ) - 1))
      exact hle_sum.trans (by exact_mod_cast hAB_edges)
  · -- Case 2 (L717–760)
    push Not at hCase1
    have hdeg_LA : ∀ x ∈ L \ A, (degL x : ℝ) < (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
      have hmin_ex : ∃ u ∈ A, (degL u : ℝ) < (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
        by_contra hall
        push Not at hall
        have hsum_ge : (#A : ℝ) * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) ≤
            (∑ u ∈ A, (degL u : ℝ)) := by
          calc
            (#A : ℝ) * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3)
              = ∑ _u ∈ A, (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ u ∈ A, (degL u : ℝ) := Finset.sum_le_sum hall
        rw [hAcard] at hsum_ge
        have hmul : (2 : ℝ) ^ ((n' : ℝ) + (D : ℝ) + 1) ≤
            (a : ℝ) * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
          have e1 : (2 : ℝ) ^ ((n' : ℝ) + (D : ℝ) + 1) =
              (2 : ℝ) ^ (β * (n' : ℝ) - 2) * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          rw [e1]
          exact mul_le_mul_of_nonneg_right ha_ge_half (by positivity)
        linarith
      obtain ⟨u, huA, hu_lt⟩ := hmin_ex
      intro x hx
      have hle : degL x ≤ degL u := hAord u huA x hx
      exact (by exact_mod_cast hle : (degL x : ℝ) ≤ (degL u : ℝ)).trans_lt hu_lt
    have hLA_sum : (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 1) ≤ (∑ x ∈ L \ A, (degL x : ℝ)) := by
      have hsplit : ∑ x ∈ L, degL x = (∑ x ∈ A, degL x) + (∑ x ∈ L \ A, degL x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAL]
      have hsplitR : (#S : ℝ) = (∑ x ∈ A, (degL x : ℝ)) + (∑ x ∈ L \ A, (degL x : ℝ)) := by
        rw [← hsum_degL, hsplit]
        push_cast
        rfl
      have hhalf : (2 : ℝ) ^ ((n' : ℝ) + (D : ℝ) + 1) ≤
          (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 1) := by
        have h1 : (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C) =
            2 * (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 1) := by
          rw [show (2 - β) * (n' : ℝ) - C = ((2 - β) * (n' : ℝ) - C - 1) + 1 by ring,
            Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        have h2 : (2 : ℝ) ^ ((n' : ℝ) + (D : ℝ) + 2) =
            2 * (2 : ℝ) ^ ((n' : ℝ) + (D : ℝ) + 1) := by
          rw [show (n' : ℝ) + (D : ℝ) + 2 = ((n' : ℝ) + (D : ℝ) + 1) + 1 by ring,
            Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        linarith
      have hS_split : (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C) =
          2 * (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 1) := by
        rw [show (2 - β) * (n' : ℝ) - C = ((2 - β) * (n' : ℝ) - C - 1) + 1 by ring,
          Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      linarith
    have hLA_card_le : (#(L \ A) : ℝ) ≤ (2 : ℝ) ^ ((n' : ℝ) - 1) := by
      have h1 : #(L \ A) ≤ #L := Finset.card_le_card Finset.sdiff_subset
      rw [hLcard] at h1
      rw [← natCast_two_pow_sub_one (by omega)]
      exact_mod_cast h1
    have hLA_card_ge : (2 : ℝ) ^ ((n' : ℝ) - 2) ≤ (#(L \ A) : ℝ) := by
      have h1 : #(L \ A) = #L - #A := Finset.card_sdiff_of_subset hAL
      rw [hLcard, hAcard] at h1
      have h1R : (#(L \ A) : ℝ) = ((2 ^ (n' - 1) : ℕ) : ℝ) - (a : ℝ) := by
        rw [h1, Nat.cast_sub (by rwa [← hLcard])]
      have h2 : ((2 ^ (n' - 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ ((n' : ℝ) - 2) := by
        rw [natCast_two_pow_sub_one (by omega),
          show (n' : ℝ) - 1 = ((n' : ℝ) - 2) + 1 by ring, Real.rpow_add (by norm_num),
          Real.rpow_one]
        ring
      linarith
    have hLA_pos : (0 : ℝ) < (#(L \ A) : ℝ) := lt_of_lt_of_le (by positivity) hLA_card_ge
    let δ : ℝ := (∑ x ∈ L \ A, (degL x : ℝ)) / (#(L \ A) : ℝ)
    have hδ_ge : (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C) ≤ δ := by
      rw [le_div_iff₀ hLA_pos]
      calc
        (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C) * (#(L \ A) : ℝ)
          ≤ (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C) * (2 : ℝ) ^ ((n' : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hLA_card_le (by positivity)
        _ = (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 1) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (∑ x ∈ L \ A, (degL x : ℝ)) := hLA_sum
    let Q : Finset (Fin (2 ^ n')) := (L \ A).filter fun x ↦ δ / 2 ≤ (degL x : ℝ)
    have hQ_card : (2 : ℝ) ^ ((n' : ℝ) - C - (D : ℝ) - 5) ≤ (#Q : ℝ) := by
      have hsum_up : (∑ x ∈ L \ A, (degL x : ℝ)) ≤
          (#(L \ A) : ℝ) * (δ / 2) + (#Q : ℝ) * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
        have hpart : (∑ x ∈ L \ A, (degL x : ℝ)) =
            (∑ x ∈ Q, (degL x : ℝ)) + (∑ x ∈ (L \ A) \ Q, (degL x : ℝ)) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        rw [hpart]
        have h1 : ∑ x ∈ Q, (degL x : ℝ) ≤
            (#Q : ℝ) * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
          calc
            ∑ x ∈ Q, (degL x : ℝ)
              ≤ ∑ _x ∈ Q, (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) :=
                Finset.sum_le_sum fun x hx ↦ (hdeg_LA x (Finset.mem_filter.mp hx).1).le
            _ = (#Q : ℝ) * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x ∈ (L \ A) \ Q, (degL x : ℝ) ≤ (#(L \ A) : ℝ) * (δ / 2) := by
          have hsub_le : (#((L \ A) \ Q) : ℝ) ≤ (#(L \ A) : ℝ) := by
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset
          calc
            ∑ x ∈ (L \ A) \ Q, (degL x : ℝ)
              ≤ ∑ _x ∈ (L \ A) \ Q, (δ / 2) := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                obtain ⟨hxLA, hxnotQ⟩ := Finset.mem_sdiff.mp hx
                have hnot : ¬(δ / 2 ≤ (degL x : ℝ)) := fun h ↦
                  hxnotQ (Finset.mem_filter.mpr ⟨hxLA, h⟩)
                linarith
            _ = (#((L \ A) \ Q) : ℝ) * (δ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (#(L \ A) : ℝ) * (δ / 2) := by
                have hδ0 : 0 ≤ δ / 2 := by
                  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C) := by positivity
                  linarith [hδ_ge]
                exact mul_le_mul_of_nonneg_right hsub_le hδ0
        linarith
      have hhalf_sum : (∑ x ∈ L \ A, (degL x : ℝ)) / 2 ≤
          (#Q : ℝ) * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := by
        have heq : (#(L \ A) : ℝ) * (δ / 2) = (∑ x ∈ L \ A, (degL x : ℝ)) / 2 := by
          dsimp only [δ]; field_simp [hLA_pos.ne']
        linarith
      have hLHS : (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 2) ≤ (∑ x ∈ L \ A, (degL x : ℝ)) / 2 := by
        have e1 : (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 1) =
            2 * (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 2) := by
          rw [show (2 - β) * (n' : ℝ) - C - 1 = ((2 - β) * (n' : ℝ) - C - 2) + 1 by ring,
            Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        linarith
      have hprod : (2 : ℝ) ^ ((n' : ℝ) - C - (D : ℝ) - 5) *
          (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) =
          (2 : ℝ) ^ ((2 - β) * (n' : ℝ) - C - 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      exact le_of_mul_le_mul_right (by linarith [hLHS.trans hhalf_sum])
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3))
    let pVal : ℝ := (2 : ℝ) ^ ((β - 1) * (n' : ℝ) - 3)
    have hp_mem : pVal ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, h_p_half.trans (by norm_num)⟩
    let p : unitInterval := ⟨pVal, hp_mem⟩
    let μ : Measure (R → ℕ) := Measure.pi (fun _ : R ↦ Ber((1 : ℕ), 0, p))
    have : IsProbabilityMeasure μ := inferInstance
    let Bset (ω : R → ℕ) : Finset (Fin (2 ^ n')) :=
      (R.attach.filter fun y ↦ ω y = 1).image Subtype.val
    have hBset_sub : ∀ ω, Bset ω ⊆ R := by
      intro ω z hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      exact y.2
    have hP_B_big : μ.real {ω | (2 : ℝ) ^ (β * (n' : ℝ) - 1) ≤ ∑ y : R, (ω y : ℝ)} < eps / 2 := by
      have hmean_eq : (p : ℝ) * (#(Finset.univ : Finset R) : ℝ) =
          (2 : ℝ) ^ (β * (n' : ℝ) - 4) := by
        rw [Finset.card_univ, Fintype.card_coe, hRcard, natCast_two_pow_sub_one (by omega)]
        change (2 : ℝ) ^ ((β - 1) * (n' : ℝ) - 3) * (2 : ℝ) ^ ((n' : ℝ) - 1) = _
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h8 : (2 : ℝ) ^ (β * (n' : ℝ) - 1) =
          (8 : ℝ) * ((p : ℝ) * (#(Finset.univ : Finset R) : ℝ)) := by
        rw [hmean_eq]
        rw [show β * (n' : ℝ) - 1 = (β * (n' : ℝ) - 4) + 3 by ring, Real.rpow_add (by norm_num)]
        norm_num; ring
      have hch := chernoff_upper_six_pi_bernoulli (ι := R) p (Finset.univ : Finset R)
        (δ := 8) (by norm_num)
      rw [neg_mul, ← h8] at hch
      exact hch.trans_lt h_ch_eps
    let nbr (x : Fin (2 ^ n')) : Finset R :=
      R.attach.filter fun y ↦ ({x, y.1} : Finset (Fin (2 ^ n'))) ∈ S
    have hnbr_card : ∀ x ∈ L, #(nbr x) = degL x := by
      intro x hxL
      refine Finset.card_bij (fun y _ ↦ ({x, y.1} : Finset (Fin (2 ^ n')))) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, Finset.mem_insert_self x _⟩
      · intro y₁ _ y₂ _ heq
        have hx_notR : x ∉ R := Finset.disjoint_left.mp hdisj hxL
        have hy₁_mem : y₁.1 ∈ ({x, y₂.1} : Finset (Fin (2 ^ n'))) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hy₁_mem with hxy | h12
        · exact absurd (hxy ▸ y₁.2) hx_notR
        · exact Subtype.ext (Finset.mem_singleton.mp h12)
      · intro e he
        obtain ⟨heS, hxe⟩ := Finset.mem_filter.mp he
        obtain ⟨x', hx'L, y', hy'R, rfl⟩ := hS_unique e heS
        have hxx' : x = x' := by
          rcases Finset.mem_insert.mp hxe with rfl | hxy
          · rfl
          · rw [Finset.mem_singleton.mp hxy] at hxL
            exact absurd hxL (Finset.disjoint_right.mp hdisj hy'R)
        subst hxx'
        exact ⟨⟨y', hy'R⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach R _, heS⟩, rfl⟩
    have hP_x_good : ∀ x ∈ Q, eps ≤ μ.real {ω | M ≤ ∑ y ∈ nbr x, ω y} := by
      intro x hxQ
      have hxLA : x ∈ L \ A := (Finset.mem_filter.mp hxQ).1
      have hxL : x ∈ L := (Finset.mem_sdiff.mp hxLA).1
      have hdeg_ge : δ / 2 ≤ (degL x : ℝ) := (Finset.mem_filter.mp hxQ).2
      have hdeg_lt : (degL x : ℝ) < (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) := hdeg_LA x hxLA
      have hcard_eq : #(nbr x) = degL x := hnbr_card x hxL
      have h2M : 2 * M ≤ #(nbr x) := by
        rw [hcard_eq]
        have h1 : (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C - 1) ≤ δ / 2 := by
          have e1 : (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C) =
              2 * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C - 1) := by
            rw [show (1 - β) * (n' : ℝ) - C = ((1 - β) * (n' : ℝ) - C - 1) + 1 by ring,
              Real.rpow_add (by norm_num), Real.rpow_one]
            ring
          linarith
        have h2 :
            (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C - 2) ≤ (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact_mod_cast h_2M_le.trans (h2.trans (h1.trans hdeg_ge))
      have hmean_ge : c₀ ≤ (#(nbr x) : ℝ) * (p : ℝ) := by
        rw [hcard_eq]
        have h1 : (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C - 1) ≤ (degL x : ℝ) := by
          have e1 : (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C) =
              2 * (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C - 1) := by
            rw [show (1 - β) * (n' : ℝ) - C = ((1 - β) * (n' : ℝ) - C - 1) + 1 by ring,
              Real.rpow_add (by norm_num), Real.rpow_one]
            ring
          linarith
        have h2 : (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C - 1) * (p : ℝ) = (2 : ℝ) ^ (-C - 4) := by
          change (2 : ℝ) ^ ((1 - β) * (n' : ℝ) - C - 1) *
              (2 : ℝ) ^ ((β - 1) * (n' : ℝ) - 3) = _
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        have h3 : c₀ ≤ (2 : ℝ) ^ (-C - 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact h3.trans (by rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity))
      have hmean_le : (#(nbr x) : ℝ) * (p : ℝ) ≤ C₀ := by
        rw [hcard_eq]
        have h1 : (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) * (p : ℝ) =
            (2 : ℝ) ^ ((D : ℝ) : ℝ) := by
          change (2 : ℝ) ^ ((1 - β) * (n' : ℝ) + (D : ℝ) + 3) *
              (2 : ℝ) ^ ((β - 1) * (n' : ℝ) - 3) = _
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        have h2 : (2 : ℝ) ^ ((D : ℝ) : ℝ) ≤ C₀ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact (mul_le_mul_of_nonneg_right hdeg_lt.le (by positivity)).trans (h1.le.trans h2)
      have hlaw := hasLaw_subsum_pi_bernoulliMeasure (ι := R) p (nbr x)
      have hmap_eq : μ.real {ω | M ≤ ∑ y ∈ nbr x, ω y} =
          (binomial #(nbr x) p).real {k : ℕ | M ≤ k} :=
        hlaw.measureReal_eq (p := fun k : ℕ ↦ M ≤ k) MeasurableSet.of_discrete
      rw [hmap_eq]
      exact binomial_ge_lower_of_mean_bounds h2M h_p_half hc₀_pos hmean_ge hmean_le
    let Egood : Set (R → ℕ) := {ω | ∑ y : R, (ω y : ℝ) < (2 : ℝ) ^ (β * (n' : ℝ) - 1)}
    let Zx (x : Fin (2 ^ n')) (ω : R → ℕ) : ℝ :=
      if M ≤ ∑ y ∈ nbr x, ω y then 1 else 0
    have hEgood_meas : MeasurableSet Egood := MeasurableSet.of_discrete
    have hZx_meas : ∀ x, Measurable (Zx x) := fun _ ↦ Measurable.of_discrete
    have hZx_int : ∀ x, Integrable (Zx x) μ := fun x ↦
      Integrable.of_bound (hZx_meas x).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        dsimp only [Zx]; split_ifs <;> norm_num)
    have hsum_int : Integrable (fun ω ↦ ∑ x ∈ Q, Zx x ω) μ :=
      integrable_finsetSum Q fun x _ ↦ hZx_int x
    have hE_sum : eps * (#Q : ℝ) ≤ ∫ ω, (∑ x ∈ Q, Zx x ω) ∂μ := by
      rw [integral_finsetSum Q fun x _ ↦ hZx_int x]
      calc
        eps * (#Q : ℝ) = ∑ _x ∈ Q, eps := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ x ∈ Q, μ.real {ω | M ≤ ∑ y ∈ nbr x, ω y} := Finset.sum_le_sum hP_x_good
        _ = ∑ x ∈ Q, ∫ ω, Zx x ω ∂μ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hmeas : MeasurableSet {ω : R → ℕ | M ≤ ∑ y ∈ nbr x, ω y} :=
            MeasurableSet.of_discrete
          have hind : Zx x = Set.indicator {ω | M ≤ ∑ y ∈ nbr x, ω y} (fun _ ↦ (1 : ℝ)) := by
            funext ω; simp [Zx, Set.indicator]
          rw [hind, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
    have hE_compl_le : ∫ ω in Egoodᶜ, (∑ x ∈ Q, Zx x ω) ∂μ ≤ (eps / 2) * (#Q : ℝ) := by
      have hbd : ∀ ω, ∑ x ∈ Q, Zx x ω ≤ (#Q : ℝ) := fun ω ↦ by
        calc
          ∑ x ∈ Q, Zx x ω ≤ ∑ _x ∈ Q, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ ↦ by dsimp only [Zx]; split_ifs <;> norm_num
          _ = (#Q : ℝ) := by simp
      have h1 : ∫ ω in Egoodᶜ, (∑ x ∈ Q, Zx x ω) ∂μ ≤ ∫ _ω in Egoodᶜ, (#Q : ℝ) ∂μ :=
        setIntegral_mono_on hsum_int.integrableOn integrableOn_const hEgood_meas.compl
          fun ω _ ↦ hbd ω
      rw [setIntegral_const, smul_eq_mul] at h1
      have hcompl_eq :
          Egoodᶜ = {ω : R → ℕ | (2 : ℝ) ^ (β * (n' : ℝ) - 1) ≤ ∑ y : R, (ω y : ℝ)} := by
        ext ω; simp [Egood]
      have hμ_compl : μ.real Egoodᶜ < eps / 2 := by rwa [hcompl_eq]
      exact h1.trans (mul_le_mul_of_nonneg_right hμ_compl.le (Nat.cast_nonneg _))
    have hE_good_ge : (eps / 2) * (#Q : ℝ) ≤ ∫ ω in Egood, (∑ x ∈ Q, Zx x ω) ∂μ := by
      have hadd := integral_add_compl hEgood_meas hsum_int
      linarith
    have hE_good_gt_a : (a : ℝ) < ∫ ω in Egood, (∑ x ∈ Q, Zx x ω) ∂μ := by
      have hQ_eps : (2 : ℝ) ^ (β * (n' : ℝ)) ≤ eps * (#Q : ℝ) / 2 := by
        have h1 : (2 : ℝ) ^ ((n' : ℝ) - C - (D : ℝ) - 5) =
            2 * (2 : ℝ) ^ ((n' : ℝ) - C - (D : ℝ) - 6) := by
          rw [show (n' : ℝ) - C - (D : ℝ) - 5 = ((n' : ℝ) - C - (D : ℝ) - 6) + 1 by ring,
            Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        have h2 := mul_le_mul_of_nonneg_left hQ_card heps_pos.le
        rw [h1] at h2
        linarith
      have ha_lt : (a : ℝ) < (2 : ℝ) ^ (β * (n' : ℝ)) := by
        have hpow_lt : (2 : ℝ) ^ (β * (n' : ℝ) - 1) < (2 : ℝ) ^ (β * (n' : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        exact ha_le_pow.trans_lt hpow_lt
      linarith
    have hω_ex : ∃ ω : R → ℕ, (∀ y : R, ω y = 0 ∨ ω y = 1) ∧ ω ∈ Egood ∧
        (a : ℝ) ≤ ∑ x ∈ Q, Zx x ω := by
      by_contra hnone
      push Not at hnone
      have hae01 := ae_mem_zero_one_pi_bernoulliMeasure (ι := R) p
      have hbound : ∀ᵐ ω ∂(μ.restrict Egood), (∑ x ∈ Q, Zx x ω) ≤ (a : ℝ) := by
        have hae_rest : ∀ᵐ ω ∂(μ.restrict Egood), ∀ y : R, ω y = 0 ∨ ω y = 1 :=
          ae_restrict_of_ae hae01
        have hae_mem : ∀ᵐ ω ∂(μ.restrict Egood), ω ∈ Egood := ae_restrict_mem hEgood_meas
        filter_upwards [hae_rest, hae_mem] with ω h01 hmem
        exact (hnone ω h01 hmem).le
      have hle : ∫ ω in Egood, (∑ x ∈ Q, Zx x ω) ∂μ ≤ ∫ _ω in Egood, (a : ℝ) ∂μ :=
        integral_mono_ae hsum_int.integrableOn integrableOn_const hbound
      rw [setIntegral_const, smul_eq_mul] at hle
      have hμ_le : μ.real Egood ≤ 1 := by
        have := measureReal_mono (Set.subset_univ Egood) (μ := μ)
        simpa [Measure.real] using this
      have hprod : μ.real Egood * (a : ℝ) ≤ (a : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) a]
      linarith
    obtain ⟨ω, hω01, hω_good, hω_sum⟩ := hω_ex
    let Bn : Finset (Fin (2 ^ n')) := Bset ω
    have hBn_card : (#Bn : ℝ) < (2 : ℝ) ^ (β * (n' : ℝ) - 1) := by
      have hcard : #Bn = #(R.attach.filter fun y ↦ ω y = 1) :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hsum_eq : (#Bn : ℝ) = ∑ y : R, (ω y : ℝ) := by
        rw [hcard, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rcases hω01 y with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum_eq]
      exact hω_good
    have hBn_le_a : #Bn ≤ a := Nat.le_floor hBn_card.le
    let Qgood : Finset (Fin (2 ^ n')) := Q.filter fun x ↦ M ≤ ∑ y ∈ nbr x, ω y
    have hQgood_ge_a : a ≤ #Qgood := by
      have heq : (#Qgood : ℝ) = ∑ x ∈ Q, Zx x ω := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [Zx]
        split_ifs <;> norm_num
      rw [← heq] at hω_sum
      exact_mod_cast hω_sum
    obtain ⟨Q', hQ'_sub, hQ'_card⟩ := Finset.exists_subset_card_eq hQgood_ge_a
    have hQ'_L : Q' ⊆ L := fun x hx ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hQ'_sub hx)).1).1).1
    refine ⟨Q' ∪ Bn, ?_, ?_⟩
    · have hcardU : #(Q' ∪ Bn) ≤ 2 * a := by
        calc #(Q' ∪ Bn) ≤ #Q' + #Bn := Finset.card_union_le Q' Bn
          _ ≤ a + a := Nat.add_le_add hQ'_card.le hBn_le_a
          _ = 2 * a := by ring
      have h2a : (2 : ℝ) * (a : ℝ) ≤ (2 : ℝ) ^ (β * (n' : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left ha_le_pow (by norm_num : (0 : ℝ) ≤ 2)
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (β * (n' : ℝ) - 1) = (2 : ℝ) ^ (β * (n' : ℝ)) := by
          rw [show β * (n' : ℝ) = (β * (n' : ℝ) - 1) + 1 by ring, Real.rpow_add (by norm_num),
            Real.rpow_one]
          ring
        linarith
      exact (by exact_mod_cast hcardU : (#(Q' ∪ Bn) : ℝ) ≤ 2 * (a : ℝ)).trans h2a
    · have hper_x : ∀ x ∈ Q', M ≤ #(S.filter fun e ↦ x ∈ e ∧ e ⊆ Q' ∪ Bn) := by
        intro x hxQ'
        have hx_good : M ≤ ∑ y ∈ nbr x, ω y := (Finset.mem_filter.mp (hQ'_sub hxQ')).2
        have hsum_card : ∑ y ∈ nbr x, ω y = #((nbr x).filter fun y ↦ ω y = 1) := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rcases hω01 y with h0 | h1
          · simp [h0]
          · simp [h1]
        have hM_le : M ≤ #((nbr x).filter fun y ↦ ω y = 1) := hsum_card ▸ hx_good
        refine hM_le.trans ?_
        refine Finset.card_le_card_of_injOn (fun y : R ↦ ({x, y.1} : Finset (Fin (2 ^ n'))))
          ?_ ?_
        · intro y hy
          obtain ⟨hy_nbr, hy1⟩ := Finset.mem_filter.mp hy
          have heS : ({x, y.1} : Finset (Fin (2 ^ n'))) ∈ S := (Finset.mem_filter.mp hy_nbr).2
          have hyBn : y.1 ∈ Bn :=
            Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_attach R _, hy1⟩, rfl⟩
          refine Finset.mem_filter.mpr ⟨heS, Finset.mem_insert_self x _, fun z hz ↦ ?_⟩
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_union_left Bn hxQ'
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_union_right Q' hyBn
        · intro y₁ _ y₂ _ heq
          dsimp only at heq
          have hx_notR : x ∉ R := Finset.disjoint_left.mp hdisj (hQ'_L hxQ')
          have hy₁_mem : y₁.1 ∈ ({x, y₂.1} : Finset (Fin (2 ^ n'))) := by
            rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hy₁_mem with hxy | h12
          · exact absurd (hxy ▸ y₁.2) hx_notR
          · exact Subtype.ext (Finset.mem_singleton.mp h12)
      have htot_edges : M * #Q' ≤ #(S.filter fun e ↦ e ⊆ Q' ∪ Bn) := by
        have hsum_eq : ∑ x ∈ Q', #(S.filter fun e ↦ x ∈ e ∧ e ⊆ Q' ∪ Bn) ≤
            #(S.filter fun e ↦ e ⊆ Q' ∪ Bn) := by
          calc
            ∑ x ∈ Q', #(S.filter fun e ↦ x ∈ e ∧ e ⊆ Q' ∪ Bn)
              = ∑ x ∈ Q', ∑ e ∈ S.filter (fun e ↦ e ⊆ Q' ∪ Bn), if x ∈ e then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.card_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun e _ ↦ ?_
                by_cases h1 : x ∈ e <;> by_cases h2 : e ⊆ Q' ∪ Bn <;> simp [h1, h2]
            _ = ∑ e ∈ S.filter (fun e ↦ e ⊆ Q' ∪ Bn), ∑ x ∈ Q', if x ∈ e then 1 else 0 :=
                Finset.sum_comm
            _ ≤ ∑ _e ∈ S.filter (fun e ↦ e ⊆ Q' ∪ Bn), 1 := by
                refine Finset.sum_le_sum fun e he ↦ ?_
                have heS : e ∈ S := (Finset.mem_filter.mp he).1
                obtain ⟨x, hxL, y, hyR, rfl⟩ := hS_unique e heS
                have hy_notQ' : y ∉ Q' := fun hyQ' ↦
                  Finset.disjoint_right.mp hdisj hyR (hQ'_L hyQ')
                rw [← Finset.card_filter]
                have hsub : Q'.filter (fun z ↦ z ∈ ({x, y} : Finset (Fin (2 ^ n')))) ⊆ {x} := by
                  intro z hz
                  obtain ⟨hzQ', hze⟩ := Finset.mem_filter.mp hz
                  rcases Finset.mem_insert.mp hze with rfl | hzy
                  · exact Finset.mem_singleton_self z
                  · rw [Finset.mem_singleton.mp hzy] at hzQ'
                    exact absurd hzQ' hy_notQ'
                exact (Finset.card_le_card hsub).trans (by simp)
            _ = #(S.filter fun e ↦ e ⊆ Q' ∪ Bn) := by simp
        calc
          M * #Q' = ∑ _x ∈ Q', M := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ ∑ x ∈ Q', #(S.filter fun e ↦ x ∈ e ∧ e ⊆ Q' ∪ Bn) := Finset.sum_le_sum hper_x
          _ ≤ #(S.filter fun e ↦ e ⊆ Q' ∪ Bn) := hsum_eq
      rw [hQ'_card] at htot_edges
      have hMa : (2 : ℝ) ^ (β * (n' : ℝ) + (D : ℝ)) ≤ (M : ℝ) * (a : ℝ) := by
        have hM_eq : (M : ℝ) = (2 : ℝ) ^ ((D : ℝ) + 2) := by
          dsimp only [M]
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          push_cast
          rfl
        have hprod2 : (2 : ℝ) ^ (β * (n' : ℝ) + (D : ℝ)) =
            (2 : ℝ) ^ ((D : ℝ) + 2) * (2 : ℝ) ^ (β * (n' : ℝ) - 2) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rw [hM_eq, hprod2]
        exact mul_le_mul_of_nonneg_left ha_ge_half (by positivity)
      exact hMa.trans (by exact_mod_cast htot_edges)

end BipartiteHeavy

end Papers.arxiv_1806_05936

end
