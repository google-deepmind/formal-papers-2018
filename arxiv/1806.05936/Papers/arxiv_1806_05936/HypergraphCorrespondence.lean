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

public import Papers.arxiv_1806_05936.HypergraphCorrespondenceAux
public import Papers.arxiv_1806_05936.RandomHypergraphs

import PaperLib.Computability.AlgorithmicRandomness.Schnorr
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.ComputableAnalysis.OracleReal
import PaperLib.Computability.Halting.Completeness
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RE

/-!
# Hypergraph Correspondence and Total Extractor Sufficiency

This module completes the proof of Theorem 3.5 (`thm:graph-correspondence`) and proves Corollary 3.8
(`cor_ext_of_lt`) of `arXiv:1806.05936v2`, re-exporting `HypergraphCorrespondenceAux` (and
transitively `SubsetPseudoDensity`) so that downstream importers of
`Papers.arxiv_1806_05936.HypergraphCorrespondence` have full access to Lemma 3.4,
`HasHypergraphWitnessB`, `HasHypergraphWitnessC`, `thm_graph_correspondence_witness_f`,
Theorem 3.5, and Corollary 3.8.

## Main declarations

- `Papers.arxiv_1806_05936.ext_of_hasHypergraphWitnessB`: direction `(b) ⇒ (a)` of Theorem 3.5.
- `Papers.arxiv_1806_05936.thm_graph_correspondence`: Theorem 3.5 (`thm:graph-correspondence`),
  equivalence of `(α, β) ∈ EXT k`, `(b)`, and `(c)` for computable `α, β ∈ [0, 1]`.
- `Papers.arxiv_1806_05936.cor_ext_of_lt`: Corollary 3.8, `(α, β) ∈ EXT k` whenever
  `β < thresholdRatio k α`.
- `Papers.arxiv_1806_05936.cor_ext_of_lt_sanity_witness`: non-vacuity witness at
  `(k = 2, α = 1 / 2, β = 3 / 5)`.

## Source correspondence

- `dimension_extractors_6.tex`:
  - Theorem 3.5 (lines 426–462):
    `Papers.arxiv_1806_05936.thm_graph_correspondence`,
    `Papers.arxiv_1806_05936.ext_of_hasHypergraphWitnessB`.
  - Corollary 3.8 (lines 521–534): `Papers.arxiv_1806_05936.cor_ext_of_lt`.
- Adapted from `arXiv:1806.05936v2`.

## Formalization Notes

- In Theorem 3.5 (lines 427, 435–436):
  1. A `k`-uniform hypergraph on `2 ^ n` vertices exists only when `k ≤ 2 ^ n`, so conditions `(b)`
     and `(c)` quantify over `n` satisfying `k ≤ 2 ^ n`.
  2. Line 451 explicitly invokes injectivity of `f` ("using the fact that the function `f` is
     one-to-one"), matching `Function.Injective f` in `(b)` and `(c)`.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable
open scoped Finset

section Theorem32AndCorollary34

private lemma exists_validHypergraphCodePred {k : ℕ} {α β : ℝ} {f : ℕ → ℕ} {d : ℕ}
    {qU qE : ℕ → ℚ} (hB : HasHypergraphWitnessB k α β f d)
    (hqU_hi : ∀ n, (qU n : ℝ) < (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)))
    (hqE_lo : ∀ n, (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ)) < (qE n : ℝ))
    {n : ℕ} (hkn : k ≤ 2 ^ n) :
    ∃ w : ℕ, validHypergraphCodePred k f qU qE n w := by
  classical
  rw [HasHypergraphWitnessB_def] at hB
  obtain ⟨E, G, _, hu, he, hU_bnd⟩ := hB.2.2.2 n hkn
  let L : List ℕ := G.edges.toList.map fun e ↦
    Finset.equivBitIndices.symm ((G.inc e).map ⟨Fin.val, Fin.val_injective⟩)
  refine ⟨Encodable.encode L, ?_⟩
  rw [validHypergraphCodePred_def, Denumerable.ofNat_encode]
  refine ⟨?_, fun u_code hu_lt hqU_le ↦ ?_⟩
  · rw [isUniformHypergraphCodeList_def]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
    refine ⟨by rw [List.length_map, Finset.length_toList, he], fun c hc ↦ ?_⟩
    rw [List.mem_map] at hc
    obtain ⟨e, he_mem, rfl⟩ := hc
    have he_edges : e ∈ G.edges := Finset.mem_toList.mp he_mem
    let S : Finset ℕ := (G.inc e).map ⟨Fin.val, Fin.val_injective⟩
    have hsub : S ⊆ Finset.range (2 ^ n) := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_range.mpr v.2
    have hlt_pow : Finset.equivBitIndices.symm S < 2 ^ (2 ^ n) :=
      calc
        Finset.equivBitIndices.symm S
          ≤ ∑ x ∈ Finset.range (2 ^ n), 2 ^ x := by
            rw [Finset.equivBitIndices_symm_apply]
            exact Finset.sum_le_sum_of_subset hsub
        _ < 2 ^ (2 ^ n) := Nat.geomSum_lt (by decide) fun _ hx ↦ Finset.mem_range.mp hx
    have hcard_S : (Finset.equivBitIndices.symm S).bitIndices.length = k := by
      have h1 : (Finset.equivBitIndices.symm S).bitIndices.toFinset = S := by
        have happ := Finset.equivBitIndices.apply_symm_apply S
        rwa [Finset.equivBitIndices_apply] at happ
      rw [← List.toFinset_card_of_nodup (Finset.equivBitIndices.symm S).bitIndices_nodup, h1,
        Finset.card_map, hu e he_edges]
    exact ⟨hlt_pow, hcard_S⟩
  · have hu_bit_lt : ∀ x ∈ u_code.bitIndices, x < 2 ^ n := by
      intro x hx
      have hpow := Nat.ge_two_pow_of_testBit (Nat.mem_bitIndices.mp hx)
      by_contra hge
      push Not at hge
      have hle : 2 ^ (2 ^ n) ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) hge
      omega
    let U : Finset (Fin (2 ^ n)) :=
      (u_code.bitIndices.pmap (fun x hx ↦ (⟨x, hx⟩ : Fin (2 ^ n))) hu_bit_lt).toFinset
    have hU_card : #U = u_code.bitIndices.length := by
      have hnodup : (u_code.bitIndices.pmap
          (fun x hx ↦ (⟨x, hx⟩ : Fin (2 ^ n))) hu_bit_lt).Nodup :=
        u_code.bitIndices_nodup.pmap fun _ _ _ _ hab ↦ congrArg Fin.val hab
      rw [List.toFinset_card_of_nodup hnodup, List.length_pmap]
    have hU_le : (#U : ℝ) ≤ (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) := by
      rw [hU_card]
      exact (by exact_mod_cast hqU_le : (u_code.bitIndices.length : ℝ) ≤ (qU n : ℝ)).trans
        (hqU_hi n).le
    have hed_lt := hU_bnd U hU_le
    have hcount_le : countBitCodeEdges L u_code ≤ edgeCount G U := by
      rw [countBitCodeEdges_def]
      dsimp only [L]
      rw [List.filter_map, List.length_map, edgeCount_def]
      dsimp only [Function.comp_def]
      have hnodup_f : (G.edges.toList.filter (fun e ↦
          Nat.land (Finset.equivBitIndices.symm ((G.inc e).map ⟨Fin.val, Fin.val_injective⟩))
            u_code ==
              Finset.equivBitIndices.symm ((G.inc e).map ⟨Fin.val, Fin.val_injective⟩))).Nodup :=
        G.edges.nodup_toList.filter _
      rw [← List.toFinset_card_of_nodup hnodup_f]
      refine Finset.card_le_card fun e he_f ↦ ?_
      rw [List.mem_toFinset, List.mem_filter, Finset.mem_toList, beq_iff_eq] at he_f
      rw [mem_inducedEdges_iff]
      refine ⟨he_f.1, fun v hv ↦ ?_⟩
      have hland : Finset.equivBitIndices
          (Finset.equivBitIndices.symm ((G.inc e).map ⟨Fin.val, Fin.val_injective⟩) &&& u_code) =
          Finset.equivBitIndices
            (Finset.equivBitIndices.symm ((G.inc e).map ⟨Fin.val, Fin.val_injective⟩)) :=
        congrArg Finset.equivBitIndices he_f.2
      rw [Finset.equivBitIndices_land, Finset.equivBitIndices.apply_symm_apply] at hland
      have hv_mem : v.1 ∈ (G.inc e).map ⟨Fin.val, Fin.val_injective⟩ :=
        Finset.mem_map.mpr ⟨v, hv, rfl⟩
      have hv_inter : v.1 ∈ (G.inc e).map ⟨Fin.val, Fin.val_injective⟩ ∩
          Finset.equivBitIndices u_code := hland.symm ▸ hv_mem
      have hv_bit : v.1 ∈ u_code.bitIndices := by
        have h2 := (Finset.mem_inter.mp hv_inter).2
        rwa [Finset.equivBitIndices_apply, List.mem_toFinset] at h2
      rw [List.mem_toFinset, List.mem_pmap]
      exact ⟨v.1, hv_bit, Fin.ext rfl⟩
    have hle_R : (countBitCodeEdges L u_code : ℝ) ≤ (qE n : ℝ) :=
      ((by exact_mod_cast hcount_le : (countBitCodeEdges L u_code : ℝ) ≤
        (edgeCount G U : ℝ)).trans_lt hed_lt).le.trans (hqE_lo n).le
    exact_mod_cast hle_R

private lemma rePred_forall_fin {α : Type*} [Primcodable α] {k : ℕ}
    {P : Fin k → α → Prop} (hP : ∀ i : Fin k, REPred (P i)) :
    REPred (fun a : α ↦ ∀ i : Fin k, P i a) := by
  induction k with
  | zero =>
    have htrue : ComputablePred (fun _ : α ↦ true = true) :=
      (Primrec.eq.comp (Primrec.const true) (Primrec.const true)).computablePred
    exact htrue.to_re.of_eq fun _ ↦ by simp
  | succ k ih =>
    have htail := ih (P := fun j : Fin k ↦ P j.succ) (fun j ↦ hP j.succ)
    exact ((hP 0).and htail).of_eq fun a ↦ (Fin.forall_fin_succ (P := fun i ↦ P i a)).symm

private lemma card_range_filter_getD_eq_length_filter (p : ℕ → Bool) :
    ∀ l : List ℕ,
      ((Finset.range l.length).filter (fun idx ↦ p (l.getD idx 0))).card =
        (l.filter p).length
  | [] => by simp
  | a :: tl => by
    have hrange : Finset.range (a :: tl).length =
        insert 0 ((Finset.range tl.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext x
      simp only [List.length_cons, Finset.mem_range, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rcases x with _ | j
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Nat.zero_lt_succ _⟩
      · exact ⟨fun h ↦ Or.inr ⟨j, by omega, rfl⟩,
          fun h ↦ h.elim (fun h0 ↦ absurd h0 (Nat.succ_ne_zero _)) fun ⟨j', hj', heq⟩ ↦ by omega⟩
    have h0_not :
        (0 : ℕ) ∉ (Finset.range tl.length).map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
    have hmap_f : ((Finset.range tl.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
        (fun idx ↦ p ((a :: tl).getD idx 0)) =
        ((Finset.range tl.length).filter (fun j ↦ p (tl.getD j 0))).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hc⟩
        exact ⟨j, ⟨hj, by simpa using hc⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hc⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, by simpa using hc⟩
    rw [hrange, Finset.filter_insert]
    split_ifs with ha
    · have h0_not' : (0 : ℕ) ∉ ((Finset.range tl.length).map
          ⟨Nat.succ, Nat.succ_injective⟩).filter (fun idx ↦ p ((a :: tl).getD idx 0)) :=
        fun h ↦ h0_not (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem h0_not', hmap_f, Finset.card_map,
        card_range_filter_getD_eq_length_filter p tl]
      simp only [List.getD_cons_zero] at ha
      simp [ha]
    · rw [hmap_f, Finset.card_map, card_range_filter_getD_eq_length_filter p tl]
      simp only [List.getD_cons_zero] at ha
      simp [ha]

/-- Hypergraph-to-extractor construction: for `k ≥ 2` and computable `α ∈ (0, 1]` and
`β ∈ [0, 1]`, a witness `HasHypergraphWitnessB k α β f d` yields `(α, β) ∈ EXT k`. -/
theorem ext_of_hasHypergraphWitnessB {k : ℕ} (hk : 2 ≤ k)
    {α β : ℝ} (hα : cauchyRepReal.IsComputablePoint α) (hβ : cauchyRepReal.IsComputablePoint β)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {f : ℕ → ℕ} {d : ℕ} (hB : HasHypergraphWitnessB k α β f d) :
    (α, β) ∈ EXT k := by
  classical
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · exact ext_zero_right (by omega) ⟨hα0.le, hα1⟩
  rcases hα1.eq_or_lt with rfl | hα_lt1
  · exact ext_one_left (by omega) ⟨hβ0, hβ1⟩
  have hB' : HasHypergraphWitnessB k α β f d := hB
  rw [HasHypergraphWitnessB_def] at hB
  rcases hB with ⟨hf, hinj, ⟨C_lb, hC_lb⟩, hG_ex⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (α / β)
  obtain ⟨B, hB_nat⟩ := exists_nat_gt ((α / β) * |C_lb|)
  have hn_bound : ∀ n : ℕ, n ≤ A * f n + B := by
    intro n
    have h1 := hC_lb n
    have h2 : (n : ℝ) ≤ (α / β) * (f n : ℝ) + (α / β) * |C_lb| := by
      have hm := mul_le_mul_of_nonneg_left h1 (div_nonneg hα0.le hβ0)
      have hcancel : (α / β) * (β / α) = 1 := by field_simp [hα0.ne', hβ_pos.ne']
      have h3 : (α / β) * C_lb ≤ (α / β) * |C_lb| :=
        mul_le_mul_of_nonneg_left (le_abs_self C_lb) (div_nonneg hα0.le hβ0)
      nlinarith
    have h3 : (α / β) * (f n : ℝ) + (α / β) * |C_lb| < (A : ℝ) * (f n : ℝ) + (B : ℝ) := by
      have hmA : (α / β) * (f n : ℝ) ≤ (A : ℝ) * (f n : ℝ) :=
        mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg _)
      linarith
    have hlt : (n : ℝ) < ((A * f n + B : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast (show (n : ℝ) < (A * f n + B + 1 : ℝ) by linarith))
  obtain ⟨qU, hqU_comp, hqU_bnd⟩ := exists_computable_rat_two_pow_Ioo hβ (-(d : ℤ))
  obtain ⟨Qα, hQα_comp, hQα_bnd⟩ := exists_computable₂_rat_two_pow_Ioo hα
  let qE (n : ℕ) : ℚ := Qα ((d : ℤ) + 1) (f n)
  have hqE_comp : Computable qE := hQα_comp.comp (Computable.const ((d : ℤ) + 1)) hf
  have hqU_lo : ∀ n : ℕ, (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ) - 1) < (qU n : ℝ) := by
    intro n; simpa [sub_eq_add_neg] using (hqU_bnd n).1
  have hqU_hi : ∀ n : ℕ, (qU n : ℝ) < (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ)) := by
    intro n; simpa [sub_eq_add_neg] using (hqU_bnd n).2
  have hqE_lo : ∀ n : ℕ, (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ)) < (qE n : ℝ) := by
    intro n
    have h := (hQα_bnd ((d : ℤ) + 1) (f n)).1
    have heq : α * (f n : ℝ) + (((d : ℤ) + 1 : ℤ) : ℝ) - 1 = α * (f n : ℝ) + (d : ℝ) := by
      push_cast; ring
    rwa [heq] at h
  have hqE_hi : ∀ n : ℕ, (qE n : ℝ) < (2 : ℝ) ^ (α * (f n : ℝ) + (d : ℝ) + 1) := by
    intro n
    have h := (hQα_bnd ((d : ℤ) + 1) (f n)).2
    have heq : α * (f n : ℝ) + (((d : ℤ) + 1 : ℤ) : ℝ) = α * (f n : ℝ) + (d : ℝ) + 1 := by
      push_cast; ring
    rwa [heq] at h
  let P_code (n w : ℕ) : Prop := k ≤ 2 ^ n → validHypergraphCodePred k f qU qE n w
  have hP_comp : ComputablePred (fun nw : ℕ × ℕ ↦ P_code nw.1 nw.2) := by
    have hk2n : ComputablePred (fun nw : ℕ × ℕ ↦ k ≤ 2 ^ nw.1) :=
      (Primrec.nat_le.comp (Primrec.const k)
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst)).computablePred
    exact (hk2n.and (computablePred_validHypergraphCodePred k hf hqU_comp hqE_comp).not).not.of_eq
      fun ⟨n, w⟩ ↦ by simp [P_code, not_and]
  have hP_ex : ∀ n : ℕ, ∃ w : ℕ, P_code n w := by
    intro n
    by_cases hkn : k ≤ 2 ^ n
    · obtain ⟨w, hw⟩ := exists_validHypergraphCodePred hB' hqU_hi hqE_lo hkn
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ absurd h hkn⟩
  let w_code (n : ℕ) : ℕ := Nat.find (hP_ex n)
  have hw_comp : Computable w_code := Computable.find hP_comp hP_ex
  let edgeListAt (n : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) (w_code n)
  have hedgeList_comp : Computable edgeListAt := (Primrec.ofNat (List ℕ)).to_comp.comp hw_comp
  let Γ (i : Fin k) (σ : List Bool) : List Bool :=
    Option.casesOn (boundedInverseF f A B σ.length) [] fun n ↦
      if k ≤ 2 ^ n then
        padBits n (((edgeListAt n).getD (ofBits σ) 0).bitIndices.getD i.1 0)
      else
        List.replicate n false
  have hΓ_comp : ∀ i : Fin k, Computable (Γ i) := by
    intro i
    have hinv : Computable (fun σ : List Bool ↦ boundedInverseF f A B σ.length) :=
      (computable_boundedInverseF hf A B).comp Primrec.list_length.to_comp
    have hsome : Computable₂ (fun (σ : List Bool) (n : ℕ) ↦
        if k ≤ 2 ^ n then
          padBits n (((edgeListAt n).getD (ofBits σ) 0).bitIndices.getD i.1 0)
        else
          List.replicate n false) := by
      have hk_cond : Computable (fun p : List Bool × ℕ ↦ decide (k ≤ 2 ^ p.2)) :=
        (Primrec.nat_le.comp (Primrec.const k)
          (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)).computablePred.decide
      have hc_val : Computable (fun p : List Bool × ℕ ↦ (edgeListAt p.2).getD (ofBits p.1) 0) :=
        (Primrec.list_getD 0).to_comp.comp
          (hedgeList_comp.comp Computable.snd)
          (primrec_ofBits.to_comp.comp Computable.fst)
      have hv_val : Computable (fun p : List Bool × ℕ ↦
          ((edgeListAt p.2).getD (ofBits p.1) 0).bitIndices.getD i.1 0) :=
        (Primrec.list_getD 0).to_comp.comp
          (Primrec.nat_bitIndices.to_comp.comp hc_val) (Computable.const i.1)
      have hthen : Computable (fun p : List Bool × ℕ ↦
          padBits p.2 (((edgeListAt p.2).getD (ofBits p.1) 0).bitIndices.getD i.1 0)) :=
        primrec_padBits.to_comp.comp Computable.snd hv_val
      have helse : Computable (fun p : List Bool × ℕ ↦ List.replicate p.2 false) :=
        (primrec_natAsString.to_comp.comp Computable.snd).of_eq fun p ↦ natAsString_def p.2
      exact Computable₂.mk <| (Computable.cond hk_cond hthen helse).of_eq fun ⟨σ, n⟩ ↦ by
        by_cases h : k ≤ 2 ^ n <;> simp [h]
    exact Computable.option_casesOn hinv (Computable.const []) hsome
  let g_floor (n : ℕ) : ℕ := Nat.floor (β * (n : ℝ))
  have hg_comp : Computable g_floor := computable_natFloor_mul hβ hβ0
  let N₁ : ℕ := Nat.ceil (((d : ℝ) + 2) / β)
  let r_thresh (n : ℕ) : ℕ := g_floor n - (d + 2)
  have hr_comp : Computable r_thresh :=
    Primrec.nat_sub.to_comp.comp hg_comp (Computable.const (d + 2))
  let V_bad (m : ℕ) : Set (List Bool) :=
    {σ | σ.length = m ∧ ∃ n : ℕ, boundedInverseF f A B m = some n ∧ k ≤ 2 ^ n ∧ N₁ ≤ n ∧
      ∀ i : Fin k, plainComplexity (Γ i σ) ≤ r_thresh n}
  have hV_re : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ V_bad p.1) := by
    let n_guess (m : ℕ) : ℕ := (boundedInverseF f A B m).getD 0
    have hng_comp : Computable n_guess :=
      Computable.option_getD (computable_boundedInverseF hf A B) (Computable.const 0)
    have hbase : ComputablePred (fun p : ℕ × List Bool ↦
        p.2.length = p.1 ∧ boundedInverseF f A B p.1 = some (n_guess p.1) ∧
          k ≤ 2 ^ n_guess p.1 ∧ N₁ ≤ n_guess p.1) := by
      have hp1 : ComputablePred (fun p : ℕ × List Bool ↦ p.2.length = p.1) :=
        ComputablePred.computable_of_manyOneReducible
          ⟨_, (Primrec.list_length.to_comp.comp Computable.snd).pair Computable.fst,
            fun _ ↦ Iff.rfl⟩ Primrec.eq.computablePred
      have hp2 : ComputablePred (fun p : ℕ × List Bool ↦
          boundedInverseF f A B p.1 = some (n_guess p.1)) :=
        ComputablePred.computable_of_manyOneReducible
          ⟨_, ((computable_boundedInverseF hf A B).comp Computable.fst).pair
            (Primrec.option_some.to_comp.comp (hng_comp.comp Computable.fst)),
            fun _ ↦ Iff.rfl⟩ Primrec.eq.computablePred
      have hp3 : ComputablePred (fun p : ℕ × List Bool ↦ k ≤ 2 ^ n_guess p.1) :=
        ComputablePred.computable_of_manyOneReducible
          ⟨_, (Computable.const k).pair ((Primrec.nat_pow.comp (Primrec.const 2)
            Primrec.id).to_comp.comp (hng_comp.comp Computable.fst)), fun _ ↦ Iff.rfl⟩
          Primrec.nat_le.computablePred
      have hp4 : ComputablePred (fun p : ℕ × List Bool ↦ N₁ ≤ n_guess p.1) :=
        ComputablePred.computable_of_manyOneReducible
          ⟨_, (Computable.const N₁).pair (hng_comp.comp Computable.fst), fun _ ↦ Iff.rfl⟩
          Primrec.nat_le.computablePred
      exact hp1.and (hp2.and (hp3.and hp4))
    have hall_re : REPred (fun p : ℕ × List Bool ↦
        ∀ i : Fin k, plainComplexity (Γ i p.2) ≤ r_thresh (n_guess p.1)) :=
      rePred_forall_fin fun i ↦ REPred.of_manyOneReducible
        ⟨fun p ↦ (Γ i p.2, r_thresh (n_guess p.1)),
          ((hΓ_comp i).comp Computable.snd).pair (hr_comp.comp (hng_comp.comp Computable.fst)),
          fun _ ↦ Iff.rfl⟩ rePred_plainComplexity_le
    refine (hbase.to_re.and hall_re).of_eq fun ⟨m, σ⟩ ↦ ?_
    dsimp only [V_bad, n_guess]
    constructor
    · rintro ⟨⟨hlen, hsome, hk2, hN1⟩, hall⟩
      exact ⟨hlen, (boundedInverseF f A B m).getD 0, hsome, hk2, hN1, hall⟩
    · rintro ⟨hlen, n, hsome, hk2, hN1, hall⟩
      have hget : (boundedInverseF f A B m).getD 0 = n := by rw [hsome]; rfl
      rw [hget]
      exact ⟨⟨hlen, hsome, hk2, hN1⟩, hall⟩
  have hV_fin_card : ∀ m ≥ 1, (V_bad m).Finite ∧
      (Nat.card (V_bad m) : ℝ) ≤ (2 : ℝ) ^ (α * (m : ℝ) + ((d + 1 : ℕ) : ℝ)) := by
    intro m _
    have hsub_len : V_bad m ⊆ ((wordsOfLength m).toFinset : Set (List Bool)) := by
      intro σ hσ
      rw [Finset.mem_coe, List.mem_toFinset, mem_wordsOfLength]
      exact hσ.1
    refine ⟨(wordsOfLength m).toFinset.finite_toSet.subset hsub_len, ?_⟩
    by_cases hex_n : ∃ n : ℕ, boundedInverseF f A B m = some n ∧ k ≤ 2 ^ n ∧ N₁ ≤ n
    · obtain ⟨n, hsome, hk2, hN1⟩ := hex_n
      have hfm : f n = m := boundedInverseF_eq_some_imp_apply hsome
      subst hfm
      have hvalid := Nat.find_spec (hP_ex n) hk2
      rw [validHypergraphCodePred_def] at hvalid
      obtain ⟨hL_uni, hvalid_bnd⟩ := hvalid
      rw [isUniformHypergraphCodeList_def] at hL_uni
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hL_uni
      let U_low : Finset (List Bool) :=
        (wordsOfLength n).toFinset.filter (fun τ ↦ plainComplexity τ ≤ r_thresh n)
      have hU_low_card : U_low.card < 2 ^ (r_thresh n + 1) :=
        fact_measureC fun τ hτ ↦ (Finset.mem_filter.mp hτ).2
      have hβn_ge : (d : ℝ) + 2 ≤ β * (n : ℝ) := by
        have h1 : ((d : ℝ) + 2) / β ≤ (N₁ : ℝ) := Nat.le_ceil _
        have h2 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN1
        have h3 := (div_le_iff₀ hβ_pos).mp (h1.trans h2)
        linarith
      have hg_ge : d + 2 ≤ g_floor n := Nat.le_floor (by exact_mod_cast hβn_ge)
      have hr1_le : ((r_thresh n + 1 : ℕ) : ℝ) ≤ β * (n : ℝ) - (d : ℝ) - 1 := by
        have hfl : (g_floor n : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (by positivity)
        have hsub : ((r_thresh n + 1 : ℕ) : ℝ) = (g_floor n : ℝ) - (d : ℝ) - 1 := by
          dsimp only [r_thresh]
          rw [Nat.cast_add, Nat.cast_sub hg_ge]
          push_cast; ring
        linarith
      let S_low : Finset ℕ := U_low.image ofBits
      let u_low : ℕ := Finset.equivBitIndices.symm S_low
      have hu_low_lt : u_low < 2 ^ (2 ^ n) := by
        have hsub_r : S_low ⊆ Finset.range (2 ^ n) := by
          intro x hx
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hx
          have hlen_τ : τ.length = n :=
            mem_wordsOfLength.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hτ).1)
          exact Finset.mem_range.mpr (hlen_τ ▸ ofBits_lt_two_pow_length τ)
        calc
          u_low ≤ ∑ x ∈ Finset.range (2 ^ n), 2 ^ x := by
            dsimp only [u_low]; rw [Finset.equivBitIndices_symm_apply]
            exact Finset.sum_le_sum_of_subset hsub_r
          _ < 2 ^ (2 ^ n) := Nat.geomSum_lt (by decide) fun _ hx ↦ Finset.mem_range.mp hx
      have hu_low_len : (u_low.bitIndices.length : ℚ) ≤ qU n := by
        have h1 : u_low.bitIndices.toFinset = S_low := by
          have happ := Finset.equivBitIndices.apply_symm_apply S_low
          rwa [Finset.equivBitIndices_apply] at happ
        have hcard_S : u_low.bitIndices.length ≤ U_low.card := by
          rw [← List.toFinset_card_of_nodup u_low.bitIndices_nodup, h1]; exact Finset.card_image_le
        have hlt_pow : (u_low.bitIndices.length : ℝ) < (2 : ℝ) ^ (β * (n : ℝ) - (d : ℝ) - 1) := by
          have hc1 : (u_low.bitIndices.length : ℝ) < (2 : ℝ) ^ ((r_thresh n + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast hcard_S.trans_lt hU_low_card
          exact hc1.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1_le)
        exact_mod_cast hlt_pow.le.trans (hqU_lo n).le
      have hcount_le_qE := hvalid_bnd u_low hu_low_lt hu_low_len
      let W_good : Finset (List Bool) :=
        ((wordsOfLength (f n)).filter (fun σ ↦
          Nat.land ((edgeListAt n).getD (ofBits σ) 0) u_low ==
            (edgeListAt n).getD (ofBits σ) 0)).toFinset
      have hV_sub_W : V_bad (f n) ⊆ (W_good : Set (List Bool)) := by
        intro σ ⟨hσ_len, n', hsome', _, _, hall_C⟩
        obtain rfl : n = n' := Option.some.inj (hsome.symm.trans hsome')
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLength, beq_iff_eq]
        refine ⟨hσ_len, ?_⟩
        have hidx_lt : ofBits σ < (edgeListAt n).length := by
          rw [hL_uni.1, ← hσ_len]; exact ofBits_lt_two_pow_length σ
        let c_σ : ℕ := (edgeListAt n).getD (ofBits σ) 0
        have hc_mem : c_σ ∈ edgeListAt n := by
          dsimp only [c_σ]; rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
        obtain ⟨hc_lt, hc_k⟩ := hL_uni.2 c_σ hc_mem
        change c_σ &&& u_low = c_σ
        apply Finset.equivBitIndices.injective
        rw [Finset.equivBitIndices_land, Finset.inter_eq_left]
        intro x hx
        rw [Finset.equivBitIndices_apply, List.mem_toFinset] at hx
        obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hx
        let i_fin : Fin k := ⟨j, hc_k ▸ hj_lt⟩
        have hΓ_eq : Γ i_fin σ = padBits n (c_σ.bitIndices[j]'hj_lt) := by
          dsimp only [Γ]
          rw [hσ_len, hsome]
          dsimp only
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hk2 h]
          exact congrArg (padBits n) (List.getD_eq_getElem _ 0 hj_lt)
        have hx_lt_2n : c_σ.bitIndices[j] < 2 ^ n := by
          have hpow := Nat.ge_two_pow_of_testBit (Nat.mem_bitIndices.mp (List.getElem_mem hj_lt))
          by_contra hge; push Not at hge
          have : 2 ^ (2 ^ n) ≤ 2 ^ c_σ.bitIndices[j] := Nat.pow_le_pow_right (by decide) hge
          omega
        have hτ_in_U : Γ i_fin σ ∈ U_low := by
          refine Finset.mem_filter.mpr ⟨?_, hall_C i_fin⟩
          rw [List.mem_toFinset, mem_wordsOfLength, hΓ_eq, length_padBits]
        have hmem_S : c_σ.bitIndices[j] ∈ S_low :=
          Finset.mem_image.mpr ⟨Γ i_fin σ, hτ_in_U, by rw [hΓ_eq, ofBits_padBits_of_lt hx_lt_2n]⟩
        simpa [u_low] using hmem_S
      have : Finite (W_good : Set (List Bool)) := W_good.finite_toSet.to_subtype
      have hncard_le : Nat.card (V_bad (f n)) ≤ W_good.card := by
        have h1 := Nat.card_le_card_of_injective (Set.inclusion hV_sub_W)
          (Set.inclusion_injective hV_sub_W)
        have h2 : Nat.card (W_good : Set (List Bool)) = W_good.card := by
          rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
        exact h2 ▸ h1
      have hW_le_count : W_good.card ≤ countBitCodeEdges (edgeListAt n) u_low := by
        have hnodup_w : ((wordsOfLength (f n)).filter (fun σ ↦
            Nat.land ((edgeListAt n).getD (ofBits σ) 0) u_low ==
              (edgeListAt n).getD (ofBits σ) 0)).Nodup := (nodup_wordsOfLength (f n)).filter _
        rw [List.toFinset_card_of_nodup hnodup_w, countBitCodeEdges_def]
        let idxFinset : Finset ℕ :=
          (Finset.range (edgeListAt n).length).filter (fun idx ↦
            Nat.land ((edgeListAt n).getD idx 0) u_low == (edgeListAt n).getD idx 0)
        have hcard1 : ((wordsOfLength (f n)).filter (fun σ ↦
            Nat.land ((edgeListAt n).getD (ofBits σ) 0) u_low ==
              (edgeListAt n).getD (ofBits σ) 0)).length ≤ idxFinset.card := by
          rw [← List.toFinset_card_of_nodup hnodup_w]
          refine Finset.card_le_card_of_injOn ofBits (fun σ hσ ↦ ?_) (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_)
          · rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLength] at hσ
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hσ.2⟩)
            rw [hL_uni.1, ← hσ.1]; exact ofBits_lt_two_pow_length σ
          · rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLength] at hσ₁ hσ₂
            calc
              σ₁ = padBits (f n) (ofBits σ₁) := by rw [← hσ₁.1, padBits_ofBits_length]
              _ = padBits (f n) (ofBits σ₂) := by rw [heq]
              _ = σ₂ := by rw [← hσ₂.1, padBits_ofBits_length]
        have hcard2 : idxFinset.card =
            ((edgeListAt n).filter (fun c ↦ Nat.land c u_low == c)).length :=
          card_range_filter_getD_eq_length_filter (fun c ↦ Nat.land c u_low == c) (edgeListAt n)
        exact hcard1.trans_eq hcard2
      calc
        (Nat.card (V_bad (f n)) : ℝ)
          ≤ (countBitCodeEdges (edgeListAt n) u_low : ℝ) := by
            exact_mod_cast hncard_le.trans hW_le_count
        _ ≤ (qE n : ℝ) := by exact_mod_cast hcount_le_qE
        _ ≤ (2 : ℝ) ^ (α * (f n : ℝ) + ((d + 1 : ℕ) : ℝ)) := by
            refine (hqE_hi n).le.trans_eq ?_
            push_cast; congr 1; ring
    · have hempty : V_bad m = ∅ := by
        ext σ
        simp only [V_bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, n, hsome, hk2, hN1, _⟩
        exact hex_n ⟨n, hsome, hk2, hN1⟩
      rw [hempty, Nat.card_coe_set_eq, Set.ncard_empty, Nat.cast_zero]
      positivity
  obtain ⟨c_ce, hc_ce⟩ := cor_seq_ceC_add hα hα0 (d + 1) hV_re
    (fun m hm ↦ (hV_fin_card m hm).1) (fun m hm ↦ (hV_fin_card m hm).2)
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  let N_max : ℕ := max k N₁
  let M_fin : ℕ := ∑ n ∈ Finset.range N_max, (f n + c_len + 1)
  let d_out : ℕ := max (d + c_ce + 3) (max M_fin (c_len + 1))
  rw [mem_EXT_iff]
  refine ⟨by omega, ⟨hα0.le, hα1⟩, ⟨hβ0, hβ1⟩, f, Γ, d_out, hf, hinj, hΓ_comp,
    fun n σ hσ_len ↦ ⟨fun i ↦ ?_, fun hC_high ↦ ?_⟩⟩
  · dsimp only [Γ]
    rw [hσ_len, boundedInverseF_eq_some hinj (hn_bound n)]
    dsimp only
    split_ifs
    · exact length_padBits _ _
    · exact List.length_replicate
  · rw [hσ_len] at hC_high
    by_cases hn_small : n < N_max
    · exfalso
      have hf_le : f n + c_len + 1 ≤ M_fin :=
        Finset.single_le_sum (f := fun j ↦ f j + c_len + 1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr hn_small)
      have hd_ge : (f n : ℝ) + (c_len : ℝ) + 1 ≤ (d_out : ℝ) := by
        exact_mod_cast hf_le.trans ((le_max_left M_fin _).trans (le_max_right _ _))
      have hC_ub : (plainComplexity σ : ℝ) ≤ (f n : ℝ) + (c_len : ℝ) := by
        have h := hc_len σ; rw [hσ_len] at h; exact_mod_cast h
      have hαfn_nn : 0 ≤ α * (f n : ℝ) := by positivity
      linarith
    · push Not at hn_small
      have hk2 : k ≤ 2 ^ n :=
        ((le_max_left k N₁).trans hn_small).trans Nat.lt_two_pow_self.le
      have hN1_le : N₁ ≤ n := (le_max_right k N₁).trans hn_small
      have hfn_pos : 1 ≤ f n := by
        by_contra hfn0
        have h0 : f n = 0 := by omega
        have hC_ub : plainComplexity σ ≤ c_len := by
          have h := hc_len σ; rw [hσ_len, h0, zero_add] at h; exact h
        have hd_ge : c_len + 1 ≤ d_out := (le_max_right M_fin _).trans (le_max_right _ _)
        have hCR : (plainComplexity σ : ℝ) ≤ (c_len : ℝ) := by exact_mod_cast hC_ub
        have hdR : (c_len : ℝ) + 1 ≤ (d_out : ℝ) := by exact_mod_cast hd_ge
        rw [h0, Nat.cast_zero, mul_zero, zero_add] at hC_high; linarith
      have hnot_in_V : σ ∉ V_bad (f n) := by
        intro hmem
        have hC_le := hc_ce (f n) hfn_pos σ hmem
        have hd_ge : (d : ℝ) + (c_ce : ℝ) + 3 ≤ (d_out : ℝ) := by
          exact_mod_cast le_max_left (d + c_ce + 3) _
        push_cast at hC_le; linarith
      have hex_i : ∃ i : Fin k, r_thresh n < plainComplexity (Γ i σ) := by
        by_contra hall_le; push Not at hall_le
        exact hnot_in_V ⟨hσ_len, n, boundedInverseF_eq_some hinj (hn_bound n), hk2, hN1_le, hall_le⟩
      obtain ⟨i, hi_gt⟩ := hex_i
      refine ⟨i, ?_⟩
      have hlen_i : (Γ i σ).length = n := by
        dsimp only [Γ]
        rw [hσ_len, boundedInverseF_eq_some hinj (hn_bound n)]
        dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk2 h, length_padBits]
      rw [hlen_i]
      have hβn_ge : (d : ℝ) + 2 ≤ β * (n : ℝ) := by
        have h1 : ((d : ℝ) + 2) / β ≤ (N₁ : ℝ) := Nat.le_ceil _
        have h2 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN1_le
        linarith [(div_le_iff₀ hβ_pos).mp (h1.trans h2)]
      have hg_ge : d + 2 ≤ g_floor n := Nat.le_floor (by exact_mod_cast hβn_ge)
      have hfl_gt : β * (n : ℝ) - 1 < (g_floor n : ℝ) := by
        linarith [Nat.lt_floor_add_one (β * (n : ℝ))]
      have hr_ge : (r_thresh n : ℝ) + 1 ≤ (plainComplexity (Γ i σ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hi_gt)
      have hr_cast : (r_thresh n : ℝ) = (g_floor n : ℝ) - (d : ℝ) - 2 := by
        dsimp only [r_thresh]; rw [Nat.cast_sub hg_ge]; push_cast; ring
      have hd_ge : (d : ℝ) + 3 ≤ (d_out : ℝ) := by
        exact_mod_cast (show d + 3 ≤ d + c_ce + 3 by omega).trans (le_max_left _ _)
      linarith

/-- Combinatorial characterization of total single-source Kolmogorov extractors: for `k ≥ 2` and
computable `α, β ∈ [0, 1]`, `(α, β) ∈ EXT k` is equivalent both to
`∃ f d, HasHypergraphWitnessB k α β f d` and to `∃ f d, HasHypergraphWitnessC k α β f d`. -/
theorem thm_graph_correspondence {k : ℕ} (hk : 2 ≤ k)
    {α β : ℝ} (hα : cauchyRepReal.IsComputablePoint α) (hβ : cauchyRepReal.IsComputablePoint β)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ((α, β) ∈ EXT k ↔ ∃ f d, HasHypergraphWitnessB k α β f d) ∧
      ((∃ f d, HasHypergraphWitnessB k α β f d) ↔ ∃ f d, HasHypergraphWitnessC k α β f d) := by
  rcases hα0.eq_or_lt with rfl | hα0
  · have hB0 := exists_hasHypergraphWitnessB_zero_iff hk hβ0
    have hC0 := exists_hasHypergraphWitnessC_zero_iff hk hβ0
    have hE0 : ((0 : ℝ), β) ∈ EXT k ↔ β = 0 :=
      ⟨fun h ↦ by by_contra hne; exact not_mem_EXT_zero_of_pos (lt_of_le_of_ne hβ0 (Ne.symm hne)) h,
        fun h ↦ h ▸ ext_zero_right (Nat.le_of_succ_le hk) ⟨le_rfl, zero_le_one⟩⟩
    exact ⟨hE0.trans hB0.symm, hB0.trans hC0.symm⟩
  have hBC : (∃ f d, HasHypergraphWitnessB k α β f d) ↔ ∃ f d, HasHypergraphWitnessC k α β f d :=
    ⟨fun ⟨f, d, hB⟩ ↦ ⟨f, exists_hasHypergraphWitnessC_of_B hk hα0.le hβ0 hB⟩,
      fun ⟨f, d, hC⟩ ↦ ⟨f, d, hasHypergraphWitnessB_of_C hC⟩⟩
  refine ⟨⟨fun hext ↦ ?_, fun ⟨f, d, hB⟩ ↦
    ext_of_hasHypergraphWitnessB hk hα hβ hα0 hα1 hβ0 hβ1 hB⟩, hBC⟩
  rcases hα1.eq_or_lt with rfl | hα_lt1
  · refine ⟨id, 1, ?_⟩
    rw [HasHypergraphWitnessB_def]
    refine ⟨Computable.id, Function.injective_id, ⟨0, fun n ↦ ?_⟩, fun n hkn ↦ ?_⟩
    · simp only [div_one, sub_zero, id_eq]
      exact mul_le_of_le_one_left (Nat.cast_nonneg n) hβ1
    · have hcard_univ : k ≤ #(Finset.univ : Finset (Fin (2 ^ n))) := by
        simpa [Finset.card_univ, Fintype.card_fin] using hkn
      obtain ⟨e₀, _, he₀_card⟩ := Finset.exists_subset_card_eq hcard_univ
      let G : MultiHypergraph (Fin (2 ^ n)) (Fin (2 ^ n)) :=
        { verts := Finset.univ, edges := Finset.univ, inc := fun _ ↦ e₀
          inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
          inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }
      refine ⟨Fin (2 ^ n), G, rfl, fun _ _ ↦ he₀_card, by simp [G], fun U _ ↦ ?_⟩
      have hed_le : edgeCount G U ≤ 2 ^ n := by
        simpa [G, Finset.card_univ, Fintype.card_fin] using edgeCount_le_card_edges G U
      have hlt_nat : 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
      have hpow_eq :
          ((2 ^ (n + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (1 * ((id n : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; congr 1; simp
      rw [← hpow_eq]
      exact_mod_cast hed_le.trans_lt hlt_nat
  · rw [mem_EXT_iff] at hext
    obtain ⟨_, _, _, f, Γ, d₀, hf, hinj, hΓ, hspec⟩ := hext
    exact ⟨f, exists_hasHypergraphWitnessB_of_ext_witness hα hβ hα0 hα_lt1
      hf hinj hΓ hspec⟩

/-- Sub-threshold achievability for total extractors: for `k ≥ 2`, `α ∈ (0, 1]`, and `β ∈ [0, 1]`,
if `β < thresholdRatio k α = k * α / (1 + (k - 1) * α)`, then `(α, β) ∈ EXT k`. -/
theorem cor_ext_of_lt {k : ℕ} {α β : ℝ} (hk : 2 ≤ k)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlt : β < thresholdRatio k α) : (α, β) ∈ EXT k := by
  classical
  rcases hα1.eq_or_lt with rfl | hα_lt1
  · exact ext_one_left (by omega) ⟨hβ0, hβ1⟩
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · exact ext_zero_right (by omega) ⟨hα0.le, hα1⟩
  have hden_pos := one_add_sub_one_mul_pos (by omega : 1 ≤ k) hα0.le
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hβ_lt1 : β < 1 :=
    hlt.trans (thresholdRatio_mem_Ioo (by omega) hα0 hα_lt1).2
  have hcross : β * (1 + ((k : ℝ) - 1) * α) < (k : ℝ) * α := by
    rw [thresholdRatio_def] at hlt
    exact (lt_div_iff₀ hden_pos).mp hlt
  have hinv_lt_α : β / ((k : ℝ) - ((k : ℝ) - 1) * β) < α := by
    have hγ_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * β := by nlinarith
    rw [div_lt_iff₀ hγ_pos]
    nlinarith
  obtain ⟨qα, hqα_gt, hqα_lt⟩ := exists_rat_btwn hinv_lt_α
  have hqα_pos : (0 : ℝ) < (qα : ℝ) :=
    (div_pos hβ_pos (by nlinarith)).trans hqα_gt
  have hqα_lt1 : (qα : ℝ) < 1 := hqα_lt.trans hα_lt1
  have hβ_lt_thr_qα : β < thresholdRatio k (qα : ℝ) := by
    have hden_qα := one_add_sub_one_mul_pos (by omega : 1 ≤ k) hqα_pos.le
    rw [thresholdRatio_def, lt_div_iff₀ hden_qα]
    have hγ_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * β := by nlinarith
    have hmul := (div_lt_iff₀ hγ_pos).mp hqα_gt
    nlinarith
  obtain ⟨qβ, hqβ_gt, hqβ_lt⟩ := exists_rat_btwn hβ_lt_thr_qα
  have hqβ_pos : (0 : ℝ) < (qβ : ℝ) := hβ_pos.trans hqβ_gt
  have hqβ_lt1 : (qβ : ℝ) < 1 :=
    hqβ_lt.trans (thresholdRatio_mem_Ioo (by omega) hqα_pos hqα_lt1).2
  obtain ⟨d₀, hd₀⟩ := thm_main_pos (by omega) hqα_pos hqα_lt1 hqβ_pos hqβ_lt1 hqβ_lt
  let γ : ℝ := (k : ℝ) - ((k : ℝ) - 1) * (qβ : ℝ)
  have hγ_gt1 : 1 < γ := by dsimp only [γ]; nlinarith
  have hγ_comp : cauchyRepReal.IsComputablePoint γ := by
    have hγ_rat : γ = (((k : ℚ) - ((k : ℚ) - 1) * qβ : ℚ) : ℝ) := by push_cast [γ]; rfl
    rw [hγ_rat]
    exact isComputablePoint_cauchyRepReal_rat _
  let f (n : ℕ) : ℕ := Nat.floor (γ * (n : ℝ))
  have hf_comp : Computable f := computable_natFloor_mul hγ_comp (by linarith)
  have hf_strict : StrictMono f := by
    intro n₁ n₂ hn₁₂
    have hn_le : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn₁₂)
    have h1 : (f n₁ : ℝ) + 1 = ((f n₁ + 1 : ℕ) : ℝ) := by push_cast; rfl
    have hfl : (f n₁ : ℝ) ≤ γ * (n₁ : ℝ) := Nat.floor_le (by positivity)
    have hstep : (f n₁ : ℝ) + 1 < γ * (n₂ : ℝ) := by nlinarith
    have hle_fl : f n₁ + 1 ≤ f n₂ := Nat.le_floor (h1 ▸ hstep.le)
    omega
  have hqβ_div_lt_γ : (qβ : ℝ) / (qα : ℝ) ≤ γ := by
    have hden_qα := one_add_sub_one_mul_pos (by omega : 1 ≤ k) hqα_pos.le
    have hcross_q := (lt_div_iff₀ hden_qα).mp (thresholdRatio_def k (qα : ℝ) ▸ hqβ_lt)
    rw [div_le_iff₀ hqα_pos]
    dsimp only [γ]
    nlinarith
  have hf_lb : ∃ C : ℝ, ∀ n : ℕ, ((qβ : ℝ) / (qα : ℝ)) * (n : ℝ) - C ≤ (f n : ℝ) := by
    refine ⟨1, fun n ↦ ?_⟩
    have hfl_gt := Nat.lt_floor_add_one (γ * (n : ℝ))
    have hmul : ((qβ : ℝ) / (qα : ℝ)) * (n : ℝ) ≤ γ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hqβ_div_lt_γ (Nat.cast_nonneg n)
    change γ * (n : ℝ) < (f n : ℝ) + 1 at hfl_gt
    linarith
  have hC_wit : HasHypergraphWitnessC k (qα : ℝ) (qβ : ℝ) f (d₀ + 1) := by
    rw [HasHypergraphWitnessC_def]
    refine ⟨hf_comp, hf_strict.injective, hf_lb, fun n hkn ↦ ?_⟩
    obtain ⟨E, G, hv, hu, he_ge, hU_bnd⟩ := hd₀ n hkn
    have hfn_le : 2 ^ f n ≤ #G.edges := by
      have hfl : (f n : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
      have hpow : ((2 ^ f n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (γ * (n : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
      exact_mod_cast hpow.trans he_ge
    obtain ⟨E', hE'_sub, hE'_card⟩ := Finset.exists_subset_card_eq hfn_le
    let G' : MultiHypergraph (Fin (2 ^ n)) E :=
      { verts := Finset.univ
        edges := E'
        inc := fun e ↦ if e ∈ E' then G.inc e else ∅
        inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
        inc_eq_empty_of_notMem := fun _ h ↦ ite_eq_right_iff.mpr fun hm ↦ False.elim (h hm) }
    refine ⟨E, G', rfl, ?_, hE'_card, fun U hU_le ↦ ?_⟩
    · intro e he
      change #(if e ∈ E' then G.inc e else ∅) = k
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
      exact hu e (hE'_sub he)
    · have hed_sub : edgeCount G' U ≤ edgeCount G U := by
        rw [edgeCount_def, edgeCount_def]
        refine Finset.card_le_card fun e he ↦ ?_
        rw [mem_inducedEdges_iff] at he ⊢
        refine ⟨hE'_sub he.1, ?_⟩
        have hinc : G'.inc e = G.inc e :=
          ite_eq_left_iff.mpr fun h ↦ absurd he.1 h
        exact hinc ▸ he.2
      have hed_lt := (by exact_mod_cast hed_sub : (edgeCount G' U : ℝ) ≤
        (edgeCount G U : ℝ)).trans_lt (hU_bnd U hU_le)
      have hexp_le : (qα : ℝ) * γ * (n : ℝ) + (d₀ : ℝ) ≤
          (qα : ℝ) * (f n : ℝ) + ((d₀ + 1 : ℕ) : ℝ) := by
        have hfl_gt := Nat.lt_floor_add_one (γ * (n : ℝ))
        change γ * (n : ℝ) < (f n : ℝ) + 1 at hfl_gt
        have hm := mul_lt_mul_of_pos_left hfl_gt hqα_pos
        push_cast
        nlinarith
      exact hed_lt.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  have hB_wit : HasHypergraphWitnessB k (qα : ℝ) (qβ : ℝ) f (d₀ + 1) :=
    hasHypergraphWitnessB_of_C hC_wit
  have hext_q : ((qα : ℝ), (qβ : ℝ)) ∈ EXT k :=
    ext_of_hasHypergraphWitnessB hk (isComputablePoint_cauchyRepReal_rat qα)
      (isComputablePoint_cauchyRepReal_rat qβ) hqα_pos hqα_lt1.le hqβ_pos.le hqβ_lt1.le hB_wit
  exact EXT.mono hext_q hqα_lt.le hα1 hβ0 hqβ_gt.le

/-- Sub-threshold achievability for all `k ≥ 1`: if `α ∈ (0, 1]`, `β ∈ [0, 1]`, and
`β < thresholdRatio k α`, then `(α, β) ∈ EXT k`. -/
theorem cor_ext_of_lt_of_one_le {k : ℕ} {α β : ℝ} (hk : 1 ≤ k)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlt : β < thresholdRatio k α) : (α, β) ∈ EXT k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [thresholdRatio_one] at hlt
    exact ext_of_le le_rfl ⟨hα0.le, hα1⟩ ⟨hβ0, hβ1⟩ hlt.le
  · exact cor_ext_of_lt hk2 hα0 hα1 hβ0 hβ1 hlt

/-- Non-vacuity witness for `thm_graph_correspondence` and `cor_ext_of_lt` at `k = 2`,
`α = 1 / 2`, `β = 3 / 5` (strictly exceeding the identity bound `β ≤ α` since `1 / 2 < 3 / 5 <
thresholdRatio 2 (1 / 2) = 2 / 3`). -/
theorem cor_ext_of_lt_sanity_witness :
    (2 : ℕ) ≤ 2 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ 3 / 5 ∧ (3 / 5 : ℝ) ≤ 1 ∧
      (1 / 2 : ℝ) < 3 / 5 ∧
      (3 / 5 : ℝ) < thresholdRatio 2 (1 / 2) ∧
      ((1 / 2 : ℝ), (3 / 5 : ℝ)) ∈ EXT 2 ∧
      (∃ f d, HasHypergraphWitnessC 2 (1 / 2) (3 / 5) f d) := by
  have hthr : (3 / 5 : ℝ) < thresholdRatio 2 (1 / 2) := by
    rw [thresholdRatio_def]; norm_num
  have hext : ((1 / 2 : ℝ), (3 / 5 : ℝ)) ∈ EXT 2 :=
    cor_ext_of_lt le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hthr
  have hcomp_half : cauchyRepReal.IsComputablePoint (1 / 2 : ℝ) := by
    have hq : (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) := by push_cast; rfl
    exact hq ▸ isComputablePoint_cauchyRepReal_rat (1 / 2 : ℚ)
  have hcomp_35 : cauchyRepReal.IsComputablePoint (3 / 5 : ℝ) := by
    have hq : (3 / 5 : ℝ) = ((3 / 5 : ℚ) : ℝ) := by push_cast; rfl
    exact hq ▸ isComputablePoint_cauchyRepReal_rat (3 / 5 : ℚ)
  have hcorr := thm_graph_correspondence (k := 2) le_rfl hcomp_half hcomp_35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hthr, hext,
    hcorr.2.mp (hcorr.1.mp hext)⟩

end Theorem32AndCorollary34

end Papers.arxiv_1806_05936

end
