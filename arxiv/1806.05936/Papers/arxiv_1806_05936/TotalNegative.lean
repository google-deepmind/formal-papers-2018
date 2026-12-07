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

public import Papers.arxiv_1806_05936.ControllingF
public import Papers.arxiv_1806_05936.LemSeqBase

import PaperLib.Computability.ComputableAnalysis.CauchyReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-!
# Inductive Hypergraph Concentration and Total-Extractor Impossibility on the Threshold Curve

This module completes Section 3.3 (lines 674–794) of
`arXiv:1806.05936v2`, proving Lemma 3.12 (`lem:seq`) for all `k ≥ 2` by induction from
`lem_seq_base` (`k = 2`), and deducing Theorem 3.11 (`thm:neg-tot`): for `k ≥ 2` and computable
`α, β ∈ (0, 1)` on the critical curve `β = thresholdRatio k α`, `(α, β) ∉ EXT k`.

## Main declarations

- `Papers.arxiv_1806_05936.lem_seq`: Lemma 3.12 (`lem:seq`) for all `k ≥ 2`, proved by induction
  on `k` from `lem_seq_base` (`k = 2`) using random `⌊2 ^ (β * n)⌋`-subset vertex hitting,
  shrinkage to `(k - 1)`-uniform multi-hypergraphs, and `lem_subset_edgeCount`.
- `Papers.arxiv_1806_05936.thm_neg_tot`: Theorem 3.11 (`thm:neg-tot`), `(α, β) ∉ EXT k` for
  `k ≥ 2` and computable `α, β ∈ (0, 1)` with `β = thresholdRatio k α`.
- `Papers.arxiv_1806_05936.thm_neg_tot_sanity_witness`: non-vacuity witness at `k = 2`,
  `α = 1 / 2`, `β = 2 / 3` and `β' = 3 / 4`.

## Source correspondence

- `dimension_extractors_6.tex` (`arXiv:1806.05936v2`, Section 3.3):
  - Theorem 3.11 (lines 674–692, 791–793):
    `Papers.arxiv_1806_05936.thm_neg_tot`.
  - Lemma 3.12 (lines 690–792): `Papers.arxiv_1806_05936.lem_seq`.
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Filter
open scoped BigOperators Finset Nat

section LemmaSeqAndThmNegTot

private lemma choose_disjoint_le_pow {N k a : ℕ} (hka : k + a ≤ N) :
    ((N - k).choose a : ℝ) * ((N : ℝ) ^ k) ≤ (N.choose a : ℝ) * ((N - a : ℕ) : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hsub1 : N - (k + 1) + 1 = N - k := by omega
    have hid_nat : (N - k) * (N - (k + 1)).choose a = (N - k - a) * (N - k).choose a := by
      have hsym1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ N - k by omega)
      have hsym2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ N - (k + 1) by omega)
      have hfac1 : (N - k)! = (N - k) * (N - (k + 1))! := by
        conv_lhs => rw [← hsub1]
        rw [Nat.factorial_succ, hsub1]
      have hsub3 : N - (k + 1) - a + 1 = N - k - a := by omega
      have hfac2 : (N - k - a)! = (N - k - a) * (N - (k + 1) - a)! := by
        conv_lhs => rw [← hsub3]
        rw [Nat.factorial_succ, hsub3]
      have hposF : 0 < a ! * (N - (k + 1) - a)! := by positivity
      have hmul_eq :
          (N - k) * (N - (k + 1)).choose a * (a ! * (N - (k + 1) - a)!) =
            (N - k - a) * (N - k).choose a * (a ! * (N - (k + 1) - a)!) := by
        calc
          (N - k) * (N - (k + 1)).choose a * (a ! * (N - (k + 1) - a)!)
            = (N - k) * ((N - (k + 1)).choose a * a ! * (N - (k + 1) - a)!) := by ring
          _ = (N - k) * (N - (k + 1))! := by rw [hsym2]
          _ = (N - k)! := hfac1.symm
          _ = (N - k).choose a * a ! * (N - k - a)! := hsym1.symm
          _ = (N - k).choose a * a ! * ((N - k - a) * (N - (k + 1) - a)!) := by rw [hfac2]
          _ = (N - k - a) * (N - k).choose a * (a ! * (N - (k + 1) - a)!) := by ring
      exact Nat.eq_of_mul_eq_mul_right hposF hmul_eq
    have hcross_nat : (N - k - a) * N ≤ (N - a) * (N - k) := by
      have ha : a ≤ N := by omega
      have hk_le : k ≤ N := by omega
      have ha_sub : a ≤ N - k := by omega
      zify [ha, hk_le, ha_sub]
      nlinarith
    have hid_R : ((N - k : ℕ) : ℝ) * ((N - (k + 1)).choose a : ℝ) =
        ((N - k - a : ℕ) : ℝ) * ((N - k).choose a : ℝ) := by exact_mod_cast hid_nat
    have hcross_R : ((N - k - a : ℕ) : ℝ) * (N : ℝ) ≤
        ((N - a : ℕ) : ℝ) * ((N - k : ℕ) : ℝ) := by exact_mod_cast hcross_nat
    have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k)
    have hmul1 :
        ((N - k : ℕ) : ℝ) * (((N - (k + 1)).choose a : ℝ) * (N : ℝ) ^ (k + 1)) ≤
          ((N - k : ℕ) : ℝ) * ((N.choose a : ℝ) * ((N - a : ℕ) : ℝ) ^ (k + 1)) := by
      calc
        ((N - k : ℕ) : ℝ) * (((N - (k + 1)).choose a : ℝ) * (N : ℝ) ^ (k + 1))
          = (((N - k : ℕ) : ℝ) * ((N - (k + 1)).choose a : ℝ)) * (N : ℝ) * (N : ℝ) ^ k := by
            rw [pow_succ']; ring
        _ = (((N - k - a : ℕ) : ℝ) * (N : ℝ)) * (((N - k).choose a : ℝ) * (N : ℝ) ^ k) := by
            rw [hid_R]; ring
        _ ≤ (((N - a : ℕ) : ℝ) * ((N - k : ℕ) : ℝ)) *
              ((N.choose a : ℝ) * ((N - a : ℕ) : ℝ) ^ k) :=
            mul_le_mul hcross_R ih' (by positivity) (by positivity)
        _ = ((N - k : ℕ) : ℝ) * ((N.choose a : ℝ) * ((N - a : ℕ) : ℝ) ^ (k + 1)) := by
            rw [pow_succ']; ring
    exact le_of_mul_le_mul_left hmul1 hNk_pos

private lemma one_sub_pow_ge_linear {x : ℝ} (hx0 : 0 ≤ x) (k : ℕ) (hkx : (k : ℝ) * x ≤ 1 / 2) :
    ((k : ℝ) / 2) * x ≤ 1 - (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkx' : (k : ℝ) * x ≤ 1 / 2 := by
      push_cast at hkx
      nlinarith
    have ih' := ih hkx'
    have hx1 : x ≤ 1 := by
      push_cast at hkx
      nlinarith
    have hbern : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
      clear ih ih' hkx hkx'
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have hm := mul_le_mul_of_nonneg_right ihm (by linarith : 0 ≤ 1 - x)
        have hsq : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
        nlinarith
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hstep : x * (1 - (k : ℝ) * x) ≤ x * (1 - x) ^ k :=
      mul_le_mul_of_nonneg_left hbern hx0
    have hhalf : x / 2 ≤ x * (1 - (k : ℝ) * x) := by nlinarith
    linarith

private lemma card_disjoint_powersetCard {V : Type*} [DecidableEq V]
    {S e : Finset V} {k a : ℕ} (heS : e ⊆ S) (hek : #e = k) :
    #(S.powersetCard a |>.filter (fun A ↦ ¬(e ∩ A).Nonempty)) = (#S - k).choose a := by
  have hbij : #(S.powersetCard a |>.filter (fun A ↦ ¬(e ∩ A).Nonempty)) =
      #((S \ e).powersetCard a) := by
    refine Finset.card_bij (fun A _ ↦ A) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro A hA
      obtain ⟨hAS, hdisj⟩ := Finset.mem_filter.mp hA
      obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hAS
      refine Finset.mem_powersetCard.mpr ⟨fun v hv ↦ Finset.mem_sdiff.mpr ⟨hA_sub hv, ?_⟩, hA_card⟩
      intro hve
      exact hdisj ⟨v, Finset.mem_inter.mpr ⟨hve, hv⟩⟩
    · intro A hA
      obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hA_sub.trans Finset.sdiff_subset, hA_card⟩, ?_⟩, rfl⟩
      rintro ⟨v, hv⟩
      obtain ⟨hve, hvA⟩ := Finset.mem_inter.mp hv
      exact (Finset.mem_sdiff.mp (hA_sub hvA)).2 hve
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset heS, hek]

/-- Inductive subset-concentration theorem for `k`-uniform multi-hypergraphs: for every `k ≥ 2`,
`β ∈ (0, 1)`, `C : ℝ`, `N : ℕ`, and any sequence `(G_n)` of `k`-uniform multi-hypergraphs on
`Fin (2 ^ n)` with `#G_n.edges ≥ 2 ^ ((k - (k - 1) * β) * n - C)` for all `n ≥ N`, for every
constant `D : ℕ` there exist `n ≥ N` and `U ⊆ (G n).verts` with `#U ≤ 2 ^ (β * n)` and
`edgeCount (G n) U ≥ 2 ^ (β * n + D)`. -/
theorem lem_seq.{u} {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ {C : ℝ} {N : ℕ} {E : ℕ → Type u} (G : ∀ n : ℕ, MultiHypergraph (Fin (2 ^ n)) (E n)),
      (∀ n ≥ N, (G n).verts = Finset.univ) →
      (∀ n ≥ N, (G n).IsUniform k) →
      (∀ n ≥ N, (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) - C) ≤ (#(G n).edges : ℝ)) →
      ∀ D : ℕ, ∃ n ≥ N, ∃ U ⊆ (G n).verts,
        (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) ∧
        (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) ≤ (edgeCount (G n) U : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro C N E G hverts hunif hedges D
    refine lem_seq_base hβ0 hβ1 (C := C) G hverts hunif (fun n hn ↦ ?_) D
    have heq : ((2 : ℝ) - ((2 : ℝ) - 1) * β) * (n : ℝ) - C = (2 - β) * (n : ℝ) - C := by ring
    simpa [heq] using hedges n hn
  | succ k hk2 ih =>
    classical
    intro C N E G hverts hunif hedges D
    obtain ⟨c_next, hkc_next, hc_next⟩ := lem_subset_edgeCount (Nat.le_succ_of_le hk2)
    have hev : ∀ᶠ n : ℕ in atTop,
        ((k + 1 : ℕ) : ℝ) + (2 : ℝ) ^ (β * (n : ℝ)) ≤ (2 : ℝ) ^ (n : ℝ) ∧
        (2 : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) ∧
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((β - 1) * (n : ℝ) - 1) ≤ 1 / 2 ∧
        (2 * c_next : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
      have h1 : ∀ᶠ n : ℕ in atTop,
          ((k + 1 : ℕ) : ℝ) + (2 : ℝ) ^ (β * (n : ℝ)) ≤ (2 : ℝ) ^ (n : ℝ) := by
        have ht1 : Tendsto (fun n : ℕ ↦ (1 - β) * (n : ℝ) - 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hβ1)).atTop_add
            tendsto_const_nhds
        have ht2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) - 1)) atTop atTop :=
          (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        filter_upwards [ht1.eventually (eventually_ge_atTop 0),
          ht2.eventually (eventually_ge_atTop ((k + 1 : ℕ) : ℝ))] with n hn1 hn2
        have hpow_le : (2 : ℝ) ^ (β * (n : ℝ)) ≤ (2 : ℝ) ^ ((n : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hsplit : (2 : ℝ) ^ (n : ℝ) = 2 * (2 : ℝ) ^ ((n : ℝ) - 1) := by
          conv_lhs => rw [show (n : ℝ) = ((n : ℝ) - 1) + 1 by ring]
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        linarith
      have h2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
        have ht : Tendsto (fun n : ℕ ↦ β * (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop hβ0
        exact (ht.eventually (eventually_ge_atTop 1)).mono fun n hn ↦ by
          simpa using Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hn
      have h3 : ∀ᶠ n : ℕ in atTop,
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((β - 1) * (n : ℝ) - 1) ≤ 1 / 2 := by
        have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((1 - β) * (n : ℝ) + 1)) atTop atTop :=
          (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
            ((tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hβ1)).atTop_add
              tendsto_const_nhds)
        exact (ht.eventually (eventually_ge_atTop (2 * ((k + 1 : ℕ) : ℝ)))).mono fun n hn ↦ by
          have heq : (β - 1) * (n : ℝ) - 1 = -((1 - β) * (n : ℝ) + 1) := by ring
          rw [heq, Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 - β) * (n : ℝ) + 1) := by positivity
          rw [div_le_iff₀ hpos]
          linarith
      have h4 : ∀ᶠ n : ℕ in atTop, (2 * c_next : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
        have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (β * (n : ℝ))) atTop atTop :=
          (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop hβ0)
        exact ht.eventually (eventually_ge_atTop (2 * c_next : ℝ))
      exact h1.and (h2.and (h3.and h4))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
    let N' : ℕ := max N N₁
    have hex_A : ∀ n ≥ N',
        ∃ A : Finset (Fin (2 ^ n)),
          (#A : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) ∧
          (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) - (C + 2)) ≤
            (#((G n).edges.filter fun id ↦ ((G n).inc id ∩ A).Nonempty) : ℝ) := by
      intro n hn
      have hnN : N ≤ n := (le_max_left N N₁).trans hn
      have hn1 : N₁ ≤ n := (le_max_right N N₁).trans hn
      obtain ⟨hka_le, h2_le_βn, hk_prod_half, _⟩ := hN₁ n hn1
      let a : ℕ := Nat.floor ((2 : ℝ) ^ (β * (n : ℝ)))
      have ha_le_pow : (a : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := Nat.floor_le (by positivity)
      have ha_ge_half : (2 : ℝ) ^ (β * (n : ℝ) - 1) ≤ (a : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (β * (n : ℝ)))
        change (2 : ℝ) ^ (β * (n : ℝ)) < (a : ℝ) + 1 at hlt
        have hsplit : (2 : ℝ) ^ (β * (n : ℝ)) = 2 * (2 : ℝ) ^ (β * (n : ℝ) - 1) := by
          conv_lhs => rw [show β * (n : ℝ) = (β * (n : ℝ) - 1) + 1 by ring]
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        linarith
      have hka_nat : (k + 1) + a ≤ 2 ^ n := by
        have hR : (((k + 1) + a : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
          have hlhs : (((k + 1) + a : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + (a : ℝ) := Nat.cast_add _ _
          have hrhs : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
          rw [hlhs, hrhs]
          linarith
        exact_mod_cast hR
      let V : Finset (Fin (2 ^ n)) := Finset.univ
      have hV_card : #V = 2 ^ n := by simp [V]
      let P := V.powersetCard a
      have hP_card : #P = (2 ^ n).choose a := by simp [P, hV_card]
      have ha_le_2n : a ≤ 2 ^ n := by omega
      have hP_pos : 0 < #P := hP_card ▸ Nat.choose_pos ha_le_2n
      let hitCnt (A : Finset (Fin (2 ^ n))) : ℕ :=
        #((G n).edges.filter fun id ↦ ((G n).inc id ∩ A).Nonempty)
      have hper_edge : ∀ id ∈ (G n).edges,
          #(P.filter fun A ↦ ((G n).inc id ∩ A).Nonempty) =
            (2 ^ n).choose a - (2 ^ n - (k + 1)).choose a := by
        intro id hid
        have hunif_id : #((G n).inc id) = k + 1 := hunif n hnN id hid
        have hdisj_cnt : #(P.filter fun A ↦ ¬((G n).inc id ∩ A).Nonempty) =
            (2 ^ n - (k + 1)).choose a := by
          have h := card_disjoint_powersetCard (S := V) (a := a)
            (Finset.subset_univ ((G n).inc id)) hunif_id
          simpa [P, hV_card] using h
        have hadd := Finset.card_filter_add_card_filter_not
          (s := P) (fun A ↦ ((G n).inc id ∩ A).Nonempty)
        rw [hdisj_cnt, hP_card] at hadd
        omega
      have hsum_hit : ∑ A ∈ P, hitCnt A =
          #(G n).edges * ((2 ^ n).choose a - (2 ^ n - (k + 1)).choose a) := by
        have hs1 : ∑ A ∈ P, hitCnt A =
            ∑ A ∈ P, ∑ id ∈ (G n).edges,
              if ((G n).inc id ∩ A).Nonempty then 1 else 0 :=
          Finset.sum_congr rfl fun A _ ↦ Finset.card_filter _ _
        have hs2 : ∑ id ∈ (G n).edges, ∑ A ∈ P,
              (if ((G n).inc id ∩ A).Nonempty then 1 else 0) =
            ∑ id ∈ (G n).edges, #(P.filter fun A ↦ ((G n).inc id ∩ A).Nonempty) :=
          Finset.sum_congr rfl fun id _ ↦ (Finset.card_filter _ _).symm
        rw [hs1, Finset.sum_comm, hs2, Finset.sum_congr rfl hper_edge, Finset.sum_const,
          nsmul_eq_mul, Nat.cast_id]
      obtain ⟨A, hAP, hA_max⟩ := Finset.exists_max_image P hitCnt (Finset.card_pos.mp hP_pos)
      have hA_card : #A = a := (Finset.mem_powersetCard.mp hAP).2
      have hsum_le : ∑ A' ∈ P, hitCnt A' ≤ #P * hitCnt A := by
        calc
          ∑ A' ∈ P, hitCnt A' ≤ ∑ _A' ∈ P, hitCnt A := Finset.sum_le_sum hA_max
          _ = #P * hitCnt A := by rw [Finset.sum_const, smul_eq_mul]
      have hprob_ge :
          (2 : ℝ) ^ ((β - 1) * (n : ℝ) - 2) * ((2 ^ n).choose a : ℝ) ≤
            (((2 ^ n).choose a - (2 ^ n - (k + 1)).choose a : ℕ) : ℝ) := by
        have hch_le : (2 ^ n - (k + 1)).choose a ≤ (2 ^ n).choose a :=
          Nat.choose_le_choose a (Nat.sub_le _ _)
        rw [Nat.cast_sub hch_le]
        have hch_pow := choose_disjoint_le_pow hka_nat
        have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
        have h2n_eq : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        let x : ℝ := (2 : ℝ) ^ ((β - 1) * (n : ℝ) - 1)
        have hx0 : 0 ≤ x := by positivity
        have hratio_le : ((2 ^ n - a : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ 1 - x := by
          rw [Nat.cast_sub ha_le_2n, sub_div, div_self h2n_pos.ne']
          have hx_eq : (2 : ℝ) ^ (β * (n : ℝ) - 1) / ((2 ^ n : ℕ) : ℝ) = x := by
            rw [h2n_eq, ← Real.rpow_sub (by norm_num)]
            congr 1; ring
          have hdiv_ge := div_le_div_of_nonneg_right ha_ge_half h2n_pos.le
          linarith
        have hpow_le : (((2 ^ n - a : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ^ (k + 1) ≤ (1 - x) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hratio_le (k + 1)
        have hlin_ge : (((k + 1 : ℕ) : ℝ) / 2) * x ≤ 1 - (1 - x) ^ (k + 1) :=
          one_sub_pow_ge_linear hx0 (k + 1) hk_prod_half
        have hk4_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 := by
          have hk_ge : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ hk2)
          linarith
        have hx_half : (2 : ℝ) ^ ((β - 1) * (n : ℝ) - 2) ≤ (((k + 1 : ℕ) : ℝ) / 2) * x := by
          have hx2 : x / 2 = (2 : ℝ) ^ ((β - 1) * (n : ℝ) - 2) := by
            dsimp only [x]
            conv_lhs => rw [show (β - 1) * (n : ℝ) - 1 = ((β - 1) * (n : ℝ) - 2) + 1 by ring]
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
            ring
          nlinarith
        have h1sub_pow :
            (2 : ℝ) ^ ((β - 1) * (n : ℝ) - 2) ≤
              1 - (((2 ^ n - a : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ^ (k + 1) := by linarith
        have hmul_ch := mul_le_mul_of_nonneg_right h1sub_pow
          (Nat.cast_nonneg ((2 ^ n).choose a))
        have hch_div :
            (((2 ^ n - (k + 1)).choose a : ℝ)) ≤
              ((2 ^ n).choose a : ℝ) * (((2 ^ n - a : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ^ (k + 1) := by
          rw [div_pow, mul_div_assoc']
          exact (le_div_iff₀ (pow_pos h2n_pos (k + 1))).mpr hch_pow
        linarith
      refine ⟨A, hA_card ▸ ha_le_pow, ?_⟩
      have hP_posR : (0 : ℝ) < (#P : ℝ) := by exact_mod_cast hP_pos
      have hhit_R : (#(G n).edges : ℝ) *
          (((2 ^ n).choose a - (2 ^ n - (k + 1)).choose a : ℕ) : ℝ) ≤
          (#P : ℝ) * (hitCnt A : ℝ) := by
        rw [hsum_hit] at hsum_le
        exact_mod_cast hsum_le
      rw [hP_card] at hhit_R hP_posR
      have hprod_le :
          (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) - (C + 2)) *
            ((2 ^ n).choose a : ℝ) ≤ ((2 ^ n).choose a : ℝ) * (hitCnt A : ℝ) := by
        have hedges_n := hedges n hnN
        have hexp_eq :
            (((k + 1 : ℕ) : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) * β) * (n : ℝ) - C +
              ((β - 1) * (n : ℝ) - 2) =
            ((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) - (C + 2) := by
          push_cast; ring
        calc
          (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) - (C + 2)) *
              ((2 ^ n).choose a : ℝ)
            = (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) * β) * (n : ℝ) - C) *
                ((2 : ℝ) ^ ((β - 1) * (n : ℝ) - 2) * ((2 ^ n).choose a : ℝ)) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num), hexp_eq]
          _ ≤ (#(G n).edges : ℝ) *
                (((2 ^ n).choose a - (2 ^ n - (k + 1)).choose a : ℕ) : ℝ) :=
              mul_le_mul hedges_n hprob_ge (by positivity) (by positivity)
          _ ≤ ((2 ^ n).choose a : ℝ) * (hitCnt A : ℝ) := hhit_R
      exact le_of_mul_le_mul_left (by linarith) hP_posR
    let A_seq (n : ℕ) : Finset (Fin (2 ^ n)) :=
      if hn : N' ≤ n then Classical.choose (hex_A n hn) else ∅
    have hA_seq_spec : ∀ n (hn : N' ≤ n),
        (#(A_seq n) : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) ∧
        (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) - (C + 2)) ≤
          (#((G n).edges.filter fun id ↦ ((G n).inc id ∩ A_seq n).Nonempty) : ℝ) := by
      intro n hn
      have heq : A_seq n = Classical.choose (hex_A n hn) := by simp [A_seq, hn]
      rw [heq]
      exact Classical.choose_spec (hex_A n hn)
    let E' (n : ℕ) : Type u := E n
    let H (n : ℕ) : MultiHypergraph (Fin (2 ^ n)) (E' n) :=
      if hn : N' ≤ n then
        let Fn := (G n).edges.filter fun id ↦ ((G n).inc id ∩ A_seq n).Nonempty
        { verts := Finset.univ
          edges := Fn
          inc := fun id ↦
            if hmem : id ∈ Fn then
              let hne : ((G n).inc id ∩ A_seq n).Nonempty := (Finset.mem_filter.mp hmem).2
              ((G n).inc id).erase (((G n).inc id ∩ A_seq n).min' hne)
            else ∅
          inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
          inc_eq_empty_of_notMem := fun id hnot ↦ by simp [hnot] }
      else
        { verts := Finset.univ
          edges := ∅
          inc := fun _ ↦ ∅
          inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
          inc_eq_empty_of_notMem := fun _ _ ↦ rfl }
    have hH_verts : ∀ n ≥ N', (H n).verts = Finset.univ := by
      intro n hn; simp [H, hn]
    have hH_unif : ∀ n ≥ N', (H n).IsUniform k := by
      intro n hn id hid
      have hnN : N ≤ n := (le_max_left N N₁).trans hn
      have hid' : id ∈ (G n).edges.filter fun id ↦ ((G n).inc id ∩ A_seq n).Nonempty := by
        simpa [H, hn] using hid
      have hinc : (H n).inc id =
          ((G n).inc id).erase (((G n).inc id ∩ A_seq n).min' (Finset.mem_filter.mp hid').2) := by
        dsimp only [H]
        simp only [hn, hid', ↓reduceDIte]
      rw [hinc]
      have hmin_mem : ((G n).inc id ∩ A_seq n).min' (Finset.mem_filter.mp hid').2 ∈ (G n).inc id :=
        (Finset.mem_inter.mp (Finset.min'_mem _ _)).1
      rw [Finset.card_erase_of_mem hmin_mem, hunif n hnN id (Finset.mem_filter.mp hid').1]
      omega
    have hH_edges : ∀ n ≥ N',
        (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) - (C + 2)) ≤ (#(H n).edges : ℝ) := by
      intro n hn
      have hed : (H n).edges =
          (G n).edges.filter fun id ↦ ((G n).inc id ∩ A_seq n).Nonempty := by
        simp [H, hn]
      rw [hed]
      exact (hA_seq_spec n hn).2
    let D' : ℕ := D + 2 * (k + 1) + 2
    obtain ⟨n, hnN', B, _, hB_card, hB_edges⟩ :=
      ih (C := C + 2) (N := N') H hH_verts hH_unif hH_edges D'
    have hnN : N ≤ n := (le_max_left N N₁).trans hnN'
    have hn1 : N₁ ≤ n := (le_max_right N N₁).trans hnN'
    obtain ⟨_, _, _, h2c_le⟩ := hN₁ n hn1
    have hA_card : (#(A_seq n) : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := (hA_seq_spec n hnN').1
    have hAB_edges_nat : edgeCount (H n) B ≤ edgeCount (G n) (A_seq n ∪ B) := by
      rw [edgeCount_def, edgeCount_def]
      refine Finset.card_le_card fun id hid ↦ ?_
      rw [mem_inducedEdges_iff] at hid ⊢
      obtain ⟨hidH, hincB⟩ := hid
      have hidFn : id ∈ (G n).edges.filter fun id ↦ ((G n).inc id ∩ A_seq n).Nonempty := by
        simpa [H, hnN'] using hidH
      have hidG : id ∈ (G n).edges := (Finset.mem_filter.mp hidFn).1
      have hne : ((G n).inc id ∩ A_seq n).Nonempty := (Finset.mem_filter.mp hidFn).2
      have hinc_eq : (H n).inc id = ((G n).inc id).erase (((G n).inc id ∩ A_seq n).min' hne) := by
        dsimp only [H]
        simp only [hnN', hidFn, ↓reduceDIte]
      rw [hinc_eq] at hincB
      refine ⟨hidG, fun v hv ↦ ?_⟩
      by_cases hv_eq : v = ((G n).inc id ∩ A_seq n).min' hne
      · rw [hv_eq]
        exact Finset.mem_union_left B (Finset.mem_inter.mp (Finset.min'_mem _ hne)).2
      · exact Finset.mem_union_right (A_seq n) (hincB (Finset.mem_erase.mpr ⟨hv_eq, hv⟩))
    have hAB_edges : (2 : ℝ) ^ (β * (n : ℝ) + (D' : ℝ)) ≤ (edgeCount (G n) (A_seq n ∪ B) : ℝ) :=
      hB_edges.trans (by exact_mod_cast hAB_edges_nat)
    let W : Finset (Fin (2 ^ n)) := A_seq n ∪ B
    by_cases hW_small : (#W : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ))
    · refine ⟨n, hnN, W, hverts n hnN ▸ Finset.subset_univ W, hW_small, ?_⟩
      have hle_D : (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) ≤ (2 : ℝ) ^ (β * (n : ℝ) + (D' : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by dsimp [D']; push_cast; linarith)
      exact hle_D.trans hAB_edges
    · push Not at hW_small
      let u : ℕ := #W / 2
      have hu_le_βn : (u : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) := by
        have h1 : (#W : ℝ) ≤ (#(A_seq n) : ℝ) + (#B : ℝ) := by
          exact_mod_cast Finset.card_union_le (A_seq n) B
        have h2u : 2 * u ≤ #W := Nat.mul_div_le #W 2
        have h2uR : 2 * (u : ℝ) ≤ (#W : ℝ) := by exact_mod_cast h2u
        linarith
      have hc_le_u : c_next ≤ u := by
        have hW_ge : 2 * c_next ≤ #W := by exact_mod_cast (h2c_le.trans hW_small.le)
        omega
      have hu_le_W : u ≤ #W := Nat.div_le_self #W 2
      have hu_ge_quarter : (#W : ℝ) / 4 ≤ (u : ℝ) := by
        have h2c_ge : 4 ≤ #W := by
          have : 2 ≤ c_next := le_trans (by omega) hkc_next
          omega
        have h4u : #W ≤ 4 * u := by omega
        have h4uR : (#W : ℝ) ≤ 4 * (u : ℝ) := by exact_mod_cast h4u
        linarith
      let GW : MultiHypergraph (Fin (2 ^ n)) (E n) :=
        { verts := W
          edges := inducedEdges (G n) W
          inc := fun id ↦ if id ∈ inducedEdges (G n) W then (G n).inc id else ∅
          inc_subset_verts := fun id hid ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hid h]
            exact (mem_inducedEdges_iff.mp hid).2
          inc_eq_empty_of_notMem := fun id hid ↦
            ite_eq_right_iff.mpr fun h ↦ False.elim (hid h) }
      have hGW_unif : GW.IsUniform (k + 1) := by
        intro id hid
        change #(if id ∈ inducedEdges (G n) W then (G n).inc id else ∅) = k + 1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hid h]
        exact hunif n hnN id (mem_inducedEdges_iff.mp hid).1
      obtain ⟨U, hUW, hU_card, hU_GW⟩ := hc_next GW hGW_unif hc_le_u hu_le_W
      have hed_eq : edgeCount GW U = edgeCount (G n) U := by
        rw [edgeCount_def, edgeCount_def]
        congr 1
        ext id
        rw [mem_inducedEdges_iff (G := GW) (U := U),
          mem_inducedEdges_iff (G := G n) (U := U)]
        constructor
        · rintro ⟨hidW, hincU⟩
          have hinc_eq : GW.inc id = (G n).inc id :=
            ite_eq_left_iff.mpr fun h ↦ absurd hidW h
          exact ⟨(mem_inducedEdges_iff.mp hidW).1, hinc_eq ▸ hincU⟩
        · rintro ⟨hidG, hincU⟩
          have hidW : id ∈ inducedEdges (G n) W :=
            mem_inducedEdges_iff.mpr ⟨hidG, hincU.trans hUW⟩
          have hinc_eq : GW.inc id = (G n).inc id :=
            ite_eq_left_iff.mpr fun h ↦ absurd hidW h
          exact ⟨hidW, hinc_eq.symm ▸ hincU⟩
      refine ⟨n, hnN, U, hverts n hnN ▸ Finset.subset_univ U, hU_card ▸ hu_le_βn, ?_⟩
      rw [← hed_eq]
      have hW_pos : (0 : ℝ) < (#W : ℝ) := lt_trans (by positivity) hW_small
      have hrat_pow :
          (1 / 4 : ℝ) ^ (k + 1) ≤ (u : ℝ) ^ (k + 1) / (#W : ℝ) ^ (k + 1) := by
        rw [← div_pow]
        have h14 : (1 / 4 : ℝ) ≤ (u : ℝ) / (#W : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hW_pos]
          linarith
        exact pow_le_pow_left₀ (by norm_num) h14 (k + 1)
      have hGW_edges_eq : (#GW.edges : ℝ) = (edgeCount (G n) W : ℝ) := by
        simp [GW, edgeCount_def]
      have hrhs_ge :
          (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (β * (n : ℝ) + (D' : ℝ)) ≤
            (99 / 100 : ℝ) * pseudoDensity GW (k + 1) * (u : ℝ) ^ (k + 1) := by
        rw [pseudoDensity_def, show GW.verts = W from rfl, hGW_edges_eq]
        have h99 : (1 / 2 : ℝ) ≤ 99 / 100 := by norm_num
        have hm1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (β * (n : ℝ) + (D' : ℝ)) ≤
            (99 / 100 : ℝ) * (edgeCount (G n) W : ℝ) :=
          mul_le_mul h99 hAB_edges (by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 hrat_pow (by positivity) (by positivity)
        have hrhs_eq :
            (99 / 100 : ℝ) * ((edgeCount (G n) W : ℝ) / (#W : ℝ) ^ (k + 1)) * (u : ℝ) ^ (k + 1) =
              ((99 / 100 : ℝ) * (edgeCount (G n) W : ℝ)) *
                ((u : ℝ) ^ (k + 1) / (#W : ℝ) ^ (k + 1)) := by ring
        have hlhs_eq :
            (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (β * (n : ℝ) + (D' : ℝ)) =
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (β * (n : ℝ) + (D' : ℝ))) * (1 / 4 : ℝ) ^ (k + 1) := by
          ring
        linarith
      have hpow_simp :
          (2 : ℝ) ^ (β * (n : ℝ) + (D : ℝ)) ≤
            (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (β * (n : ℝ) + (D' : ℝ)) := by
        have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        have hquarter : (1 / 4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-2 * ((k + 1 : ℕ) : ℝ)) := by
          have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
          rw [h4, ← Real.rpow_natCast ((2 : ℝ) ^ (-2 : ℝ)) (k + 1), ← Real.rpow_mul (by norm_num)]
        rw [hhalf, hquarter, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        dsimp only [D']
        push_cast
        linarith
      exact (hpow_simp.trans hrhs_ge).trans hU_GW

/-- Total-extractor impossibility on the critical curve: for `k ≥ 2` and computable
`α, β ∈ (0, 1)`, if `β = thresholdRatio k α = k * α / (1 + (k - 1) * α)`, then
`(α, β) ∉ EXT k`. -/
theorem thm_neg_tot {k : ℕ} (hk : 2 ≤ k) {α β : ℝ}
    (hα : cauchyRepReal.IsComputablePoint α) (hβ : cauchyRepReal.IsComputablePoint β)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (heq : β = thresholdRatio k α) : (α, β) ∉ EXT k := by
  classical
  intro hext
  have hcorr := thm_graph_correspondence hk hα hβ hα0.le hα1.le hβ0.le hβ1.le
  obtain ⟨f, d, hC_wit⟩ := hcorr.2.mp (hcorr.1.mp hext)
  obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := prop_controlling_f hk hα1 hβ0 hC_wit
  have hden_pos := one_add_sub_one_mul_pos (by omega : 1 ≤ k) hα0.le
  have h1subα : 0 < 1 - α := sub_pos.mpr hα1
  have hcross : β * (1 + ((k : ℝ) - 1) * α) = (k : ℝ) * α := by
    rw [heq, thresholdRatio_def]
    exact div_mul_cancel₀ _ hden_pos.ne'
  have hγ_eq1 : β / α = (k : ℝ) - ((k : ℝ) - 1) * β := by
    rw [div_eq_iff hα0.ne']
    linarith
  have hγ_eq2 : ((1 - β) / (1 - α)) * (k : ℝ) = (k : ℝ) - ((k : ℝ) - 1) * β := by
    field_simp [h1subα.ne']
    linarith
  rw [HasHypergraphWitnessC_def] at hC_wit
  rcases hC_wit with ⟨_, _, _, hG_ex⟩
  let N₀ : ℕ := k
  have hk2n : ∀ n ≥ N₀, k ≤ 2 ^ n := fun n hn ↦ hn.trans Nat.lt_two_pow_self.le
  let EG_fam (n : ℕ) : Σ E : Type, MultiHypergraph (Fin (2 ^ n)) E :=
    if hn : N₀ ≤ n then
      ⟨Classical.choose (hG_ex n (hk2n n hn)),
        Classical.choose (Classical.choose_spec (hG_ex n (hk2n n hn)))⟩
    else
      ⟨PUnit,
        { verts := Finset.univ
          edges := ∅
          inc := fun _ ↦ ∅
          inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
          inc_eq_empty_of_notMem := fun _ _ ↦ rfl }⟩
  let E_fam (n : ℕ) : Type := (EG_fam n).1
  let G_fam (n : ℕ) : MultiHypergraph (Fin (2 ^ n)) (E_fam n) := (EG_fam n).2
  have hEG_eq : ∀ n (hn : N₀ ≤ n), EG_fam n =
      ⟨Classical.choose (hG_ex n (hk2n n hn)),
        Classical.choose (Classical.choose_spec (hG_ex n (hk2n n hn)))⟩ := by
    intro n hn; simp [EG_fam, hn]
  have hG_verts : ∀ n ≥ N₀, (G_fam n).verts = Finset.univ := by
    intro n hn
    change (EG_fam n).2.verts = Finset.univ
    rw [hEG_eq n hn]
    exact (Classical.choose_spec (Classical.choose_spec (hG_ex n (hk2n n hn)))).1
  have hG_unif : ∀ n ≥ N₀, (G_fam n).IsUniform k := by
    intro n hn
    change (EG_fam n).2.IsUniform k
    rw [hEG_eq n hn]
    exact (Classical.choose_spec (Classical.choose_spec (hG_ex n (hk2n n hn)))).2.1
  have hG_edges : ∀ n ≥ N₀,
      (2 : ℝ) ^ (((k : ℝ) - ((k : ℝ) - 1) * β) * (n : ℝ) - C₁) ≤ (#(G_fam n).edges : ℝ) := by
    intro n hn
    change _ ≤ (#(EG_fam n).2.edges : ℝ)
    rw [hEG_eq n hn]
    have hed := (Classical.choose_spec (Classical.choose_spec (hG_ex n (hk2n n hn)))).2.2.1
    dsimp only at hed ⊢
    rw [hed, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hlo := hC₁ n
    rw [hγ_eq1] at hlo
    exact hlo
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (α * |C₂| + (d : ℝ) + 1)
  have hG_upper : ∀ n ≥ N₀, ∀ U : Finset (Fin (2 ^ n)),
      (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ)) →
      (edgeCount (G_fam n) U : ℝ) < (2 : ℝ) ^ (β * (n : ℝ) + (D₀ : ℝ)) := by
    intro n hn U hU_le
    change (edgeCount (EG_fam n).2 U : ℝ) < _
    rw [hEG_eq n hn]
    have hlt := (Classical.choose_spec (Classical.choose_spec (hG_ex n (hk2n n hn)))).2.2.2 U hU_le
    refine hlt.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hhi := hC₂ n
    rw [hγ_eq2, ← hγ_eq1] at hhi
    have hmul := mul_le_mul_of_nonneg_left hhi hα0.le
    have hα_cancel : α * ((β / α) * (n : ℝ) + C₂) = β * (n : ℝ) + α * C₂ := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hα0.ne']
    rw [hα_cancel] at hmul
    have hC2_le : α * C₂ ≤ α * |C₂| := mul_le_mul_of_nonneg_left (le_abs_self C₂) hα0.le
    linarith
  obtain ⟨n, hnN₀, U, _, hU_card, hU_ge⟩ :=
    lem_seq hk hβ0 hβ1 (C := C₁) G_fam hG_verts hG_unif hG_edges D₀
  linarith [hG_upper n hnN₀ U hU_card]

/-- Non-vacuity witness for `thm_neg_tot` and `cor_not_ext_of_gt` at `k = 2`, `α = 1 / 2`,
`β = thresholdRatio 2 (1 / 2) = 2 / 3` and `β' = 3 / 4 > 2 / 3`. -/
theorem thm_neg_tot_sanity_witness :
    (2 : ℕ) ≤ 2 ∧
      cauchyRepReal.IsComputablePoint (1 / 2 : ℝ) ∧
      cauchyRepReal.IsComputablePoint (2 / 3 : ℝ) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (0 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) < 1 ∧
      (2 / 3 : ℝ) = thresholdRatio 2 (1 / 2) ∧
      ((1 / 2 : ℝ), (2 / 3 : ℝ)) ∉ EXT 2 ∧
      ((1 / 2 : ℝ), (3 / 4 : ℝ)) ∉ EXT 2 := by
  have hcomp_half : cauchyRepReal.IsComputablePoint (1 / 2 : ℝ) := by
    have hq : (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) := by push_cast; rfl
    exact hq ▸ isComputablePoint_cauchyRepReal_rat (1 / 2 : ℚ)
  have hcomp_23 : cauchyRepReal.IsComputablePoint (2 / 3 : ℝ) := by
    have hq : (2 / 3 : ℝ) = ((2 / 3 : ℚ) : ℝ) := by push_cast; rfl
    exact hq ▸ isComputablePoint_cauchyRepReal_rat (2 / 3 : ℚ)
  have hthr : (2 / 3 : ℝ) = thresholdRatio 2 (1 / 2) := by
    rw [thresholdRatio_def]; norm_num
  have hneg1 : ((1 / 2 : ℝ), (2 / 3 : ℝ)) ∉ EXT 2 :=
    thm_neg_tot le_rfl hcomp_half hcomp_23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hthr
  have hneg2 : ((1 / 2 : ℝ), (3 / 4 : ℝ)) ∉ EXT 2 :=
    cor_not_ext_of_gt (by omega) (by rw [← hthr]; norm_num)
  exact ⟨le_rfl, hcomp_half, hcomp_23, by norm_num, by norm_num, by norm_num, by norm_num,
    hthr, hneg1, hneg2⟩

end LemmaSeqAndThmNegTot

end Papers.arxiv_1806_05936

end
