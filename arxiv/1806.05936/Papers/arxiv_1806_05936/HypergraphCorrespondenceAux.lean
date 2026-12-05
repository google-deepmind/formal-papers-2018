module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bienvenu, Barbara F. Csima, Matthew
   Harrison-Trainor, "Optimal bounds for single-source Kolmogorov extractors", arXiv:1806.05936v1,
   https://arxiv.org/abs/1806.05936. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_05936.SubsetPseudoDensity
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import PaperLib.Computability.KolmogorovComplexity.Symmetry
public import Mathlib.Data.Nat.BitIndices

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Computability.Reduce
import Mathlib.Tactic.Positivity
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RE

/-!
# Computable Hypergraph Encoding and Extractor-to-Hypergraph Direction

This module provides the computable bit-vector encoding of `k`-uniform multi-hypergraphs on
`Fin (2 ^ n)` together with the forward direction `(a) ⇒ (b)` of Theorem 3.5
(`thm:graph-correspondence`) of `arXiv:1806.05936v1`, preserving the witness length function `f` via
`thm_graph_correspondence_witness_f`.

## Main declarations

- `Papers.arxiv_1806_05936.extendToK`: deterministic completion of a vertex list `< N` of length
  `≤ k` to a duplicate-free `k`-element vertex list `< N`.
- `Papers.arxiv_1806_05936.validHypergraphCodePred`: decidable validity predicate for an encoded
  `k`-uniform multi-hypergraph witnessing rationalized edge-count bounds.
- `Papers.arxiv_1806_05936.exists_hasHypergraphWitnessB_of_ext_witness`: forward direction
  `(a) ⇒ (b)` of Theorem 3.5 for `α ∈ (0, 1)`.
- `Papers.arxiv_1806_05936.thm_graph_correspondence_witness_f`: fixed-`f` witness extraction
  `(a) → (b) → (c)` for `α ∈ (0, 1)`.

## Source correspondence

- `dimension_extractors_6.tex`:
  - Theorem 3.5 (lines 426–446):
    `Papers.arxiv_1806_05936.exists_hasHypergraphWitnessB_of_ext_witness`,
    `Papers.arxiv_1806_05936.thm_graph_correspondence_witness_f`.
- Adapted from `arXiv:1806.05936v1`.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability Encodable Denumerable
open scoped Finset

section ComputableHypergraphEncoding

private lemma list_length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases h : p a <;> simp [h] <;> omega

/-- Deterministically extends a list `L` of vertices `< N` of length `≤ k` to a duplicate-free list
of `k` vertices `< N` containing all vertices of `L` (when `k ≤ N`). -/
def extendToK (N k : ℕ) (L : List ℕ) : List ℕ :=
  let s := (Finset.equivBitIndices.symm L.toFinset).bitIndices.filter (· < N)
  s ++ ((List.range N).filter (fun x ↦ !(Finset.equivBitIndices.symm L.toFinset).testBit x)).take
    (k - s.length)

lemma primrec₂_extendToK (k : ℕ) :
    Primrec₂ (fun (N : ℕ) (L : List ℕ) ↦ extendToK N k L) := by
  have hcode : Primrec (fun p : ℕ × List ℕ ↦ Finset.equivBitIndices.symm p.2.toFinset) :=
    Primrec.equivBitIndices_symm_toFinset.comp Primrec.snd
  have hs_rel : PrimrecRel (fun (x : ℕ) (p : ℕ × List ℕ) ↦ x < p.1) :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).primrecRel
  have hs : Primrec (fun p : ℕ × List ℕ ↦
      (Finset.equivBitIndices.symm p.2.toFinset).bitIndices.filter (· < p.1)) :=
    hs_rel.listFilter.comp (Primrec.nat_bitIndices.comp hcode) Primrec.id
  have hrest_rel : PrimrecRel (fun (x : ℕ) (p : ℕ × List ℕ) ↦
      !(Finset.equivBitIndices.symm p.2.toFinset).testBit x = true) :=
    Primrec.eq.comp (Primrec.not.comp (Primrec.nat_testBit.comp (hcode.comp Primrec.snd)
      Primrec.fst)) (Primrec.const true)
  have hrest : Primrec (fun p : ℕ × List ℕ ↦
      (List.range p.1).filter (fun x ↦ !(Finset.equivBitIndices.symm p.2.toFinset).testBit x)) :=
    hrest_rel.listFilter.comp (Primrec.list_range.comp Primrec.fst) Primrec.id
  have htake : Primrec (fun p : ℕ × List ℕ ↦
      ((List.range p.1).filter
        (fun x ↦ !(Finset.equivBitIndices.symm p.2.toFinset).testBit x)).take
        (k - ((Finset.equivBitIndices.symm p.2.toFinset).bitIndices.filter (· < p.1)).length)) :=
    Primrec.list_take.comp
      (Primrec.nat_sub.comp (Primrec.const k) (Primrec.list_length.comp hs)) hrest
  exact (Primrec.list_append.comp hs htake).to₂

lemma extendToK_spec {N k : ℕ} (hkN : k ≤ N) {L : List ℕ}
    (hL_len : L.length ≤ k) (hL_lt : ∀ x ∈ L, x < N) :
    (extendToK N k L).Nodup ∧ (extendToK N k L).length = k ∧
      (∀ x ∈ extendToK N k L, x < N) ∧ ∀ x ∈ L, x ∈ extendToK N k L := by
  let c := Finset.equivBitIndices.symm L.toFinset
  let s := c.bitIndices.filter (· < N)
  let r := (List.range N).filter (fun x ↦ !c.testBit x)
  have hmem_c : ∀ x : ℕ, c.testBit x = true ↔ x ∈ L := by
    intro x
    have h := Finset.equivBitIndices.apply_symm_apply L.toFinset
    have hx := Finset.ext_iff.mp h x
    simp [c] at hx ⊢
  have hs_mem : ∀ x : ℕ, x ∈ s ↔ x ∈ L := by
    intro x
    simp only [s, List.mem_filter, Nat.mem_bitIndices, hmem_c, decide_eq_true_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hL_lt x h⟩⟩
  have hs_nodup : s.Nodup := c.bitIndices_nodup.filter _
  have hr_nodup : r.Nodup := List.nodup_range.filter _
  have hs_len_le : s.length ≤ k := by
    have h1 : s.toFinset = L.toFinset := by ext x; simp [hs_mem]
    rw [← List.toFinset_card_of_nodup hs_nodup, h1]
    exact List.toFinset_card_le L |>.trans hL_len
  have hpart : s.length + r.length = N := by
    have hs_eq : s = (List.range N).filter (fun x ↦ c.testBit x) := by
      apply (c.bitIndices_sorted.pairwise.filter _ |>.sortedLT).eq_of_mem_iff
        ((List.sortedLT_range N).pairwise.filter _ |>.sortedLT)
      intro x
      rw [hs_mem]
      simp only [List.mem_filter, List.mem_range, hmem_c]
      exact ⟨fun h ↦ ⟨hL_lt x h, h⟩, fun h ↦ h.2⟩
    rw [hs_eq]
    simpa [r] using list_length_filter_add_not (fun x ↦ c.testBit x) (List.range N)
  have htake_len : (r.take (k - s.length)).length = k - s.length :=
    List.length_take_of_le (by omega)
  have hdisj : ∀ x ∈ s, ∀ y ∈ r.take (k - s.length), x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    have hxL := (hmem_c x).mpr ((hs_mem x).mp hx)
    have hyR := List.mem_of_mem_take hy
    simp [r, hxL] at hyR
  refine ⟨List.nodup_append.mpr ⟨hs_nodup, hr_nodup.take, hdisj⟩, ?_, ?_, ?_⟩
  · change (s ++ r.take (k - s.length)).length = k
    rw [List.length_append, htake_len]
    omega
  · intro x hx
    change x ∈ s ++ r.take (k - s.length) at hx
    rcases List.mem_append.mp hx with hxs | hxr
    · exact hL_lt x ((hs_mem x).mp hxs)
    · exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hxr)).1
  · intro x hxL
    change x ∈ s ++ r.take (k - s.length)
    exact List.mem_append_left _ ((hs_mem x).mpr hxL)

/-- Two-variable computable rational dyadic-window family `Q c n ∈ (2 ^ (a * n + c - 1),
2 ^ (a * n + c))` for computable `a : ℝ`. -/
lemma exists_computable₂_rat_two_pow_Ioo {a : ℝ} (ha : cauchyRepReal.IsComputablePoint a) :
    ∃ Q : ℤ → ℕ → ℚ, Computable₂ Q ∧
      ∀ (c : ℤ) (n : ℕ),
        (2 : ℝ) ^ (a * (n : ℝ) + (c : ℝ) - 1) < (Q c n : ℝ) ∧
          (Q c n : ℝ) < (2 : ℝ) ^ (a * (n : ℝ) + (c : ℝ)) := by
  obtain ⟨q₀, hq₀_comp, hq₀_bnd⟩ := exists_computable_rat_two_pow_Ioo ha 0
  let Q (c : ℤ) (n : ℕ) : ℚ := (2 : ℚ) ^ c * q₀ n
  have hQ_comp : Computable₂ Q :=
    (computable_rat_mul.comp
      (computable_rat_zpow.comp (Computable.const (2 : ℚ)) Computable.fst)
      (hq₀_comp.comp Computable.snd)).to₂
  refine ⟨Q, hQ_comp, fun c n ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hq₀_bnd n
  simp only [Int.cast_zero, add_zero] at hlo hhi
  have hQR : (Q c n : ℝ) = (2 : ℝ) ^ (c : ℝ) * (q₀ n : ℝ) := by
    push_cast [Q]
    rw [Real.rpow_intCast]
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ (c : ℝ) := by positivity
  rw [hQR]
  constructor
  · calc
      (2 : ℝ) ^ (a * (n : ℝ) + (c : ℝ) - 1)
        = (2 : ℝ) ^ (c : ℝ) * (2 : ℝ) ^ (a * (n : ℝ) - 1) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ < (2 : ℝ) ^ (c : ℝ) * (q₀ n : ℝ) := mul_lt_mul_of_pos_left hlo hc_pos
  · calc
      (2 : ℝ) ^ (c : ℝ) * (q₀ n : ℝ)
        < (2 : ℝ) ^ (c : ℝ) * (2 : ℝ) ^ (a * (n : ℝ)) := mul_lt_mul_of_pos_left hhi hc_pos
      _ = (2 : ℝ) ^ (a * (n : ℝ) + (c : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring

lemma computable_list_ofFn {α β : Type*} [Primcodable α] [Primcodable β] {k : ℕ}
    {g : Fin k → α → β} (hg : ∀ i : Fin k, Computable (g i)) :
    Computable (fun a : α ↦ List.ofFn (fun i : Fin k ↦ g i a)) := by
  induction k with
  | zero => exact Computable.const []
  | succ k ih =>
    have htail := ih (g := fun j : Fin k ↦ g j.succ) (fun j ↦ hg j.succ)
    exact (Primrec.list_cons.to_comp.comp (hg 0) htail).of_eq fun a ↦
      (List.ofFn_succ (f := fun i : Fin (k + 1) ↦ g i a)).symm

lemma ofBits_lt_two_pow_length (w : List Bool) : ofBits w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b tl ih =>
    rw [ofBits_cons, List.length_cons, pow_succ']
    have hb : Nat.bit b (ofBits tl) = 2 * ofBits tl + b.toNat := by cases b <;> rfl
    have hbt : b.toNat ≤ 1 := by cases b <;> decide
    omega

lemma padBits_ofBits_length (w : List Bool) : padBits w.length (ofBits w) = w := by
  induction w with
  | nil => simp
  | cons b tl ih =>
    rw [List.length_cons, padBits_succ, ofBits_cons]
    cases b
    · simp [Nat.bit, ih]
    · simp [Nat.bit, show (2 * ofBits tl + 1) / 2 = ofBits tl by omega, ih]

lemma primrec_boolListFilterId : Primrec (fun l : List Bool ↦ (l.filter id).length) :=
  Primrec.list_length.comp
    ((Primrec.eq.comp Primrec.fst (Primrec.const true)).primrecRel.listFilter.comp
      Primrec.id Primrec.id)

lemma primrec_boolListAllId : Primrec (fun l : List Bool ↦ l.all id) :=
  (Primrec.list_foldr Primrec.id (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l ↦ by
    dsimp only [id_eq]
    induction l with
    | nil => rfl
    | cons b tl ih =>
      change (b && List.foldr (fun x s ↦ x && s) true tl) = (b && tl.all id)
      rw [ih]

/-- Number of bit-coded `k`-hyperedges in `L : List ℕ` all of whose vertices lie in `u_code`. -/
def countBitCodeEdges (L : List ℕ) (u_code : ℕ) : ℕ :=
  (L.filter (fun c ↦ Nat.land c u_code == c)).length

theorem countBitCodeEdges_def (L : List ℕ) (u_code : ℕ) :
    countBitCodeEdges L u_code = (L.filter (fun c ↦ Nat.land c u_code == c)).length := by rfl

lemma primrec₂_countBitCodeEdges : Primrec₂ countBitCodeEdges := by
  have hrel : PrimrecRel (fun (c : ℕ) (u_code : ℕ) ↦ (Nat.land c u_code == c) = true) :=
    Primrec.eq.comp
      (Primrec.eq.comp Primrec.nat_land Primrec.fst).decide
      (Primrec.const true)
  exact (Primrec.list_length.comp (hrel.listFilter.comp Primrec.fst Primrec.snd)).to₂

/-- Decidable check that `L : List ℕ` codes `2 ^ m` `k`-subsets of `Fin (2 ^ n)`. -/
def isUniformHypergraphCodeList (k n m : ℕ) (L : List ℕ) : Bool :=
  (L.length == 2 ^ m) && L.all (fun c ↦ decide (c < 2 ^ (2 ^ n)) && (c.bitIndices.length == k))

theorem isUniformHypergraphCodeList_def (k n m : ℕ) (L : List ℕ) :
    isUniformHypergraphCodeList k n m L =
      ((L.length == 2 ^ m) &&
        L.all (fun c ↦ decide (c < 2 ^ (2 ^ n)) && (c.bitIndices.length == k))) := by rfl

lemma primrec_isUniformHypergraphCodeList (k : ℕ) :
    Primrec (fun p : (ℕ × ℕ) × List ℕ ↦ isUniformHypergraphCodeList k p.1.1 p.1.2 p.2) := by
  have h2pow : Primrec (fun x : ℕ ↦ 2 ^ x) :=
    Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have h2m : Primrec (fun p : (ℕ × ℕ) × List ℕ ↦ 2 ^ p.1.2) :=
    h2pow.comp (Primrec.snd.comp Primrec.fst)
  have h22n : Primrec (fun p : (ℕ × ℕ) × List ℕ ↦ 2 ^ (2 ^ p.1.1)) :=
    h2pow.comp (h2pow.comp (Primrec.fst.comp Primrec.fst))
  have hlen_eq : Primrec (fun p : (ℕ × ℕ) × List ℕ ↦ p.2.length == 2 ^ p.1.2) :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) h2m).decide
  have hitem : Primrec₂ (fun (p : (ℕ × ℕ) × List ℕ) (c : ℕ) ↦
      decide (c < 2 ^ (2 ^ p.1.1)) && (c.bitIndices.length == k)) := by
    have hc1 : Primrec (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ decide (q.2 < 2 ^ (2 ^ q.1.1.1))) :=
      (Primrec.nat_lt.comp Primrec.snd (h22n.comp Primrec.fst)).decide
    have hc2 : Primrec (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.2.bitIndices.length == k) :=
      (Primrec.eq.comp (Primrec.list_length.comp (Primrec.nat_bitIndices.comp Primrec.snd))
        (Primrec.const k)).decide
    exact (Primrec.and.comp hc1 hc2).to₂
  have hall : Primrec (fun p : (ℕ × ℕ) × List ℕ ↦
      p.2.all (fun c ↦ decide (c < 2 ^ (2 ^ p.1.1)) && (c.bitIndices.length == k))) :=
    (primrec_boolListAllId.comp (Primrec.list_map Primrec.snd hitem)).of_eq fun _ ↦ by
      simp [List.all_map]
  exact Primrec.and.comp hlen_eq hall

/-- Bounded search for `n ≤ A * m + B` satisfying `f n = m`. -/
def boundedInverseF (f : ℕ → ℕ) (A B m : ℕ) : Option ℕ :=
  let idx := (List.range (A * m + B + 1)).findIdx (fun n ↦ f n == m)
  if idx < A * m + B + 1 then some idx else none

lemma computable_boundedInverseF {f : ℕ → ℕ} (hf : Computable f) (A B : ℕ) :
    Computable (boundedInverseF f A B) := by
  have hbound : Primrec (fun m : ℕ ↦ A * m + B + 1) :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const A) Primrec.id)
      (Primrec.const B))
  have hrange : Computable (fun m : ℕ ↦ List.range (A * m + B + 1)) :=
    (Primrec.list_range.comp hbound).to_comp
  have hp : Computable₂ (fun (m n : ℕ) ↦ f n == m) := by
    have hpred : ComputablePred (fun p : ℕ × ℕ ↦ f p.2 = p.1) :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, (hf.comp Computable.snd).pair Computable.fst, fun _ ↦ Iff.rfl⟩
        Primrec.eq.computablePred
    exact Computable₂.mk (hpred.decide.of_eq fun ⟨m, n⟩ ↦ by rw [Bool.eq_iff_iff]; simp)
  have hmarked : Computable (fun m : ℕ ↦ (List.range (A * m + B + 1)).map (fun n ↦ f n == m)) :=
    Computable.list_map hrange hp
  have hidx : Computable (fun m : ℕ ↦
      (List.range (A * m + B + 1)).findIdx (fun n ↦ f n == m)) :=
    ((Primrec.list_findIdx Primrec.id Primrec.snd.to₂).to_comp.comp hmarked).of_eq fun m ↦ by
      simp [List.findIdx_map, Function.comp_def]
  have hlt : Computable (fun m : ℕ ↦
      decide ((List.range (A * m + B + 1)).findIdx (fun n ↦ f n == m) < A * m + B + 1)) :=
    (ComputablePred.computable_of_manyOneReducible
      ⟨_, hidx.pair hbound.to_comp, fun _ ↦ Iff.rfl⟩ Primrec.nat_lt.computablePred).decide
  refine (Computable.cond hlt (Primrec.option_some.to_comp.comp hidx)
    (Computable.const none)).of_eq fun m ↦ ?_
  dsimp only [boundedInverseF]
  split_ifs with h <;> simp [h]

private lemma list_findIdx_pred_of_lt {α : Type*} (p : α → Bool) :
    ∀ {l : List α} (h : l.findIdx p < l.length), p (l[l.findIdx p]'h) = true
  | [], h => absurd h (Nat.not_lt_zero _)
  | a :: tl, h => by
    cases hpa : p a
    · have hcons : (a :: tl).findIdx p = tl.findIdx p + 1 := by simp [List.findIdx_cons, hpa]
      have htl : tl.findIdx p < tl.length := by rw [hcons, List.length_cons] at h; omega
      simpa [hcons] using list_findIdx_pred_of_lt p htl
    · simp [List.findIdx_cons, hpa]

lemma boundedInverseF_eq_some {f : ℕ → ℕ} (hinj : Function.Injective f) {A B n : ℕ}
    (hn : n ≤ A * f n + B) : boundedInverseF f A B (f n) = some n := by
  dsimp only [boundedInverseF]
  have hex : ∃ x ∈ List.range (A * f n + B + 1), (f x == f n) = true :=
    ⟨n, List.mem_range.mpr (by omega), by simp⟩
  have hlt_len := List.findIdx_lt_length_of_exists hex
  have hsat := list_findIdx_pred_of_lt (fun x ↦ f x == f n) hlt_len
  simp only [List.getElem_range, beq_iff_eq] at hsat
  rw [List.length_range] at hlt_len
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_len h]
  exact congrArg some (hinj hsat)

lemma boundedInverseF_eq_some_imp_apply {f : ℕ → ℕ} {A B m n : ℕ}
    (h : boundedInverseF f A B m = some n) : f n = m := by
  dsimp only [boundedInverseF] at h
  split_ifs at h with hlt_idx
  obtain rfl := Option.some.inj h
  have hlt_len : (List.range (A * m + B + 1)).findIdx (fun x ↦ f x == m) <
      (List.range (A * m + B + 1)).length := by simpa using hlt_idx
  simpa using list_findIdx_pred_of_lt (fun x ↦ f x == m) hlt_len

/-- Decidable validity predicate for an encoded `k`-uniform multi-hypergraph `w : ℕ` at `n : ℕ`. -/
def validHypergraphCodePred (k : ℕ) (f : ℕ → ℕ) (qU qE : ℕ → ℚ) (n w : ℕ) : Prop :=
  isUniformHypergraphCodeList k n (f n) (Denumerable.ofNat (List ℕ) w) = true ∧
    ∀ u_code < 2 ^ (2 ^ n), (u_code.bitIndices.length : ℚ) ≤ qU n →
      (countBitCodeEdges (Denumerable.ofNat (List ℕ) w) u_code : ℚ) ≤ qE n

theorem validHypergraphCodePred_def (k : ℕ) (f : ℕ → ℕ) (qU qE : ℕ → ℚ) (n w : ℕ) :
    validHypergraphCodePred k f qU qE n w =
      (isUniformHypergraphCodeList k n (f n) (Denumerable.ofNat (List ℕ) w) = true ∧
        ∀ u_code < 2 ^ (2 ^ n), (u_code.bitIndices.length : ℚ) ≤ qU n →
          (countBitCodeEdges (Denumerable.ofNat (List ℕ) w) u_code : ℚ) ≤ qE n) := by rfl

lemma computablePred_validHypergraphCodePred (k : ℕ) {f : ℕ → ℕ} {qU qE : ℕ → ℚ}
    (hf : Computable f) (hqU : Computable qU) (hqE : Computable qE) :
    ComputablePred (fun nw : ℕ × ℕ ↦ validHypergraphCodePred k f qU qE nw.1 nw.2) := by
  have hL : Computable (fun nw : ℕ × ℕ ↦ Denumerable.ofNat (List ℕ) nw.2) :=
    (Primrec.ofNat (List ℕ)).to_comp.comp Computable.snd
  have h1 : ComputablePred (fun nw : ℕ × ℕ ↦
      isUniformHypergraphCodeList k nw.1 (f nw.1) (Denumerable.ofNat (List ℕ) nw.2) = true) :=
    ((primrec_isUniformHypergraphCodeList k).to_comp.comp
      ((Computable.fst.pair (hf.comp Computable.fst)).pair hL)).computablePred
  let badRel (nw : ℕ × ℕ) (u_code : ℕ) : Prop :=
    (u_code.bitIndices.length : ℚ) ≤ qU nw.1 ∧
      ¬ ((countBitCodeEdges (Denumerable.ofNat (List ℕ) nw.2) u_code : ℚ) ≤ qE nw.1)
  have hbad_u : ComputablePred (fun nwu : (ℕ × ℕ) × ℕ ↦ badRel nwu.1 nwu.2) := by
    have hc1 : ComputablePred (fun nwu : (ℕ × ℕ) × ℕ ↦
        (nwu.2.bitIndices.length : ℚ) ≤ qU nwu.1.1) :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, (computable_rat_ofNat.comp (Primrec.list_length.to_comp.comp
          (Primrec.nat_bitIndices.to_comp.comp Computable.snd))).pair
          (hqU.comp (Computable.fst.comp Computable.fst)), fun _ ↦ Iff.rfl⟩ computablePred_rat_le
    have hc2 : ComputablePred (fun nwu : (ℕ × ℕ) × ℕ ↦
        (countBitCodeEdges (Denumerable.ofNat (List ℕ) nwu.1.2) nwu.2 : ℚ) ≤ qE nwu.1.1) :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, (computable_rat_ofNat.comp (primrec₂_countBitCodeEdges.to_comp.comp
          (hL.comp Computable.fst) Computable.snd)).pair
          (hqE.comp (Computable.fst.comp Computable.fst)), fun _ ↦ Iff.rfl⟩ computablePred_rat_le
    exact hc1.and hc2.not
  have h2pow : Primrec (fun x : ℕ ↦ 2 ^ x) := Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have hex_bad : ComputablePred (fun nw : ℕ × ℕ ↦ ∃ u_code < 2 ^ (2 ^ nw.1), badRel nw u_code) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun nw ↦ (nw, 2 ^ (2 ^ nw.1)),
        Computable.id.pair (h2pow.comp (h2pow.comp Primrec.fst)).to_comp,
        fun _ ↦ Iff.rfl⟩ (ComputablePred.exists_lt (p := badRel) hbad_u)
  refine (h1.and hex_bad.not).of_eq fun ⟨n, w⟩ ↦ ?_
  dsimp only [validHypergraphCodePred, badRel]
  constructor
  · rintro ⟨h_uni, hno⟩
    exact ⟨h_uni, fun u_code hu hq ↦ by_contra fun hn ↦ hno ⟨u_code, hu, hq, hn⟩⟩
  · rintro ⟨h_uni, hall⟩
    exact ⟨h_uni, fun ⟨u_code, hu, hq, hn⟩ ↦ hn (hall u_code hu hq)⟩

private def extractorEdgeList (k : ℕ) (Γ : Fin k → List Bool → List Bool)
    (n : ℕ) (σ : List Bool) : List ℕ :=
  extendToK (2 ^ n) k (List.ofFn (fun i : Fin k ↦ ofBits (Γ i σ) % 2 ^ n))

private lemma computable₂_extractorEdgeList (k : ℕ) {Γ : Fin k → List Bool → List Bool}
    (hΓ : ∀ i : Fin k, Computable (Γ i)) :
    Computable₂ (extractorEdgeList k Γ) := by
  have h2pow : Primrec (fun n : ℕ ↦ 2 ^ n) :=
    Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have hraw : Computable (fun p : ℕ × List Bool ↦
      List.ofFn (fun i : Fin k ↦ ofBits (Γ i p.2) % 2 ^ p.1)) :=
    computable_list_ofFn (fun i ↦ Primrec.nat_mod.to_comp.comp
      (primrec_ofBits.to_comp.comp ((hΓ i).comp Computable.snd))
      (h2pow.to_comp.comp Computable.fst))
  exact ((primrec₂_extendToK k).to_comp.comp (h2pow.to_comp.comp Computable.fst) hraw).to₂

private lemma extractorEdgeList_spec {k : ℕ} (Γ : Fin k → List Bool → List Bool)
    {n : ℕ} (hkn : k ≤ 2 ^ n) (σ : List Bool) :
    (extractorEdgeList k Γ n σ).Nodup ∧
      (extractorEdgeList k Γ n σ).length = k ∧
      (∀ x ∈ extractorEdgeList k Γ n σ, x < 2 ^ n) ∧
      ∀ i : Fin k, ofBits (Γ i σ) % 2 ^ n ∈ extractorEdgeList k Γ n σ := by
  have h := extendToK_spec hkn
    (L := List.ofFn (fun i : Fin k ↦ ofBits (Γ i σ) % 2 ^ n))
    (by simp)
    (fun y hy ↦ by
      rw [List.mem_ofFn] at hy
      obtain ⟨_, rfl⟩ := hy
      exact Nat.mod_lt _ (by positivity))
  exact ⟨h.1, h.2.1, h.2.2.1, fun i ↦ h.2.2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩

private def extractorHypergraph {k : ℕ} (Γ : Fin k → List Bool → List Bool)
    (f : ℕ → ℕ) (n : ℕ) (hkn : k ≤ 2 ^ n) :
    MultiHypergraph (Fin (2 ^ n)) ↥(stringsOfLength (f n)) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := ((extractorEdgeList k Γ n e.1).pmap
    (fun x hx ↦ (⟨x, hx⟩ : Fin (2 ^ n)))
    (fun x hx ↦ (extractorEdgeList_spec Γ hkn e.1).2.2.1 x hx)).toFinset
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private lemma extractorHypergraph_isUniform {k : ℕ} (Γ : Fin k → List Bool → List Bool)
    (f : ℕ → ℕ) (n : ℕ) (hkn : k ≤ 2 ^ n) :
    (extractorHypergraph Γ f n hkn).IsUniform k := by
  intro e _
  dsimp only [extractorHypergraph]
  have hspec := extractorEdgeList_spec Γ hkn e.1
  have hnodup : ((extractorEdgeList k Γ n e.1).pmap
      (fun x hx ↦ (⟨x, hx⟩ : Fin (2 ^ n)))
      (fun x hx ↦ hspec.2.2.1 x hx)).Nodup := by
    refine hspec.1.pmap fun _ _ _ _ hab ↦ ?_
    exact congrArg Fin.val hab
  rw [List.toFinset_card_of_nodup hnodup, List.length_pmap, hspec.2.1]

private lemma mem_inc_extractorHypergraph_iff {k : ℕ} (Γ : Fin k → List Bool → List Bool)
    (f : ℕ → ℕ) (n : ℕ) (hkn : k ≤ 2 ^ n) (e : ↥(stringsOfLength (f n))) (v : Fin (2 ^ n)) :
    v ∈ (extractorHypergraph Γ f n hkn).inc e ↔ v.1 ∈ extractorEdgeList k Γ n e.1 := by
  dsimp only [extractorHypergraph]
  rw [List.mem_toFinset, List.mem_pmap]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hv ↦ ⟨v.1, hv, Fin.ext rfl⟩⟩

private def countExtractorEdges (k : ℕ) (Γ : Fin k → List Bool → List Bool)
    (f : ℕ → ℕ) (n u_code : ℕ) : ℕ :=
  ((wordsOfLength (f n)).filter (fun σ ↦
    (extractorEdgeList k Γ n σ).all (fun x ↦ u_code.testBit x))).length

private lemma computable₂_countExtractorEdges (k : ℕ) {Γ : Fin k → List Bool → List Bool}
    {f : ℕ → ℕ} (hΓ : ∀ i : Fin k, Computable (Γ i)) (hf : Computable f) :
    Computable₂ (countExtractorEdges k Γ f) := by
  have hel_comp : Computable₂ (extractorEdgeList k Γ) := computable₂_extractorEdgeList k hΓ
  have hwords : Computable (fun p : ℕ × ℕ ↦ wordsOfLength (f p.1)) :=
    primrec_wordsOfLength.to_comp.comp (hf.comp Computable.fst)
  have htest : Computable₂ (fun (p : ℕ × ℕ) (σ : List Bool) ↦
      (extractorEdgeList k Γ p.1 σ).all (fun x ↦ p.2.testBit x)) := by
    have hel : Computable (fun q : (ℕ × ℕ) × List Bool ↦ extractorEdgeList k Γ q.1.1 q.2) :=
      hel_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
    have hmap : Computable (fun q : (ℕ × ℕ) × List Bool ↦
        (extractorEdgeList k Γ q.1.1 q.2).map (fun x ↦ q.1.2.testBit x)) :=
      Computable.list_map hel
        (Primrec.nat_testBit.to_comp.comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst))
          Computable.snd).to₂
    exact Computable₂.mk <| (primrec_boolListAllId.to_comp.comp hmap).of_eq fun ⟨_, _⟩ ↦ by
      simp [List.all_map]
  have hmarked : Computable (fun p : ℕ × ℕ ↦
      (wordsOfLength (f p.1)).map (fun σ ↦
        (extractorEdgeList k Γ p.1 σ).all (fun x ↦ p.2.testBit x))) :=
    Computable.list_map hwords htest
  refine Computable₂.mk <| (primrec_boolListFilterId.to_comp.comp hmarked).of_eq
    fun ⟨n, u_code⟩ ↦ ?_
  dsimp only [countExtractorEdges]
  induction wordsOfLength (f n) with
  | nil => simp
  | cons σ tl ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    cases h : (extractorEdgeList k Γ n σ).all (fun x ↦ u_code.testBit x) <;> simp [ih]

private lemma countExtractorEdges_eq_edgeCount {k : ℕ} (Γ : Fin k → List Bool → List Bool)
    (f : ℕ → ℕ) {n : ℕ} (hkn : k ≤ 2 ^ n) (U : Finset (Fin (2 ^ n))) :
    countExtractorEdges k Γ f n
        (Finset.equivBitIndices.symm (U.map ⟨Fin.val, Fin.val_injective⟩)) =
      edgeCount (extractorHypergraph Γ f n hkn) U := by
  let u_code := Finset.equivBitIndices.symm (U.map ⟨Fin.val, Fin.val_injective⟩)
  have hbit : ∀ x (hx : x < 2 ^ n), u_code.testBit x = true ↔ (⟨x, hx⟩ : Fin (2 ^ n)) ∈ U := by
    intro x hx
    have h1 := Finset.ext_iff.mp (Finset.equivBitIndices.apply_symm_apply
      (U.map ⟨Fin.val, Fin.val_injective⟩)) x
    simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices,
      Finset.mem_map, Function.Embedding.coeFn_mk] at h1
    rw [h1]
    refine ⟨fun ⟨v, hv, hvx⟩ ↦ ?_, fun hv ↦ ⟨⟨x, hx⟩, hv, rfl⟩⟩
    have hv_eq : (⟨x, hx⟩ : Fin (2 ^ n)) = v := Fin.ext hvx.symm
    rwa [hv_eq]
  have hnodup : ((wordsOfLength (f n)).filter (fun σ ↦
      (extractorEdgeList k Γ n σ).all (fun x ↦ u_code.testBit x))).Nodup :=
    (nodup_wordsOfLength (f n)).filter _
  rw [countExtractorEdges, ← List.toFinset_card_of_nodup hnodup, edgeCount_def]
  refine Finset.card_bij (fun σ hσ ↦ ⟨σ, by
      rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLength] at hσ
      exact mem_stringsOfLength.mpr hσ.1⟩)
    (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun e he ↦ ?_)
  · rw [List.mem_toFinset, List.mem_filter, List.all_eq_true] at hσ
    rw [mem_inducedEdges_iff]
    refine ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
    rw [mem_inc_extractorHypergraph_iff] at hv
    exact (hbit v.1 v.2).mp (hσ.2 v.1 hv)
  · rw [mem_inducedEdges_iff] at he
    refine ⟨e.1, ?_, Subtype.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLength, List.all_eq_true]
    refine ⟨mem_stringsOfLength.mp e.2, fun x hx ↦ ?_⟩
    have hx_lt := (extractorEdgeList_spec Γ hkn e.1).2.2.1 x hx
    exact (hbit x hx_lt).mpr
      (he.2 ((mem_inc_extractorHypergraph_iff Γ f n hkn e ⟨x, hx_lt⟩).mpr hx))

/-- Extractor-to-hypergraph implication for `α ∈ (0, 1)`, producing a `HasHypergraphWitnessB`
witness with the same input-length function `f`. -/
lemma exists_hasHypergraphWitnessB_of_ext_witness {k : ℕ}
    {α β : ℝ} (hα : cauchyRepReal.IsComputablePoint α) (hβ : cauchyRepReal.IsComputablePoint β)
    (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℕ → ℕ} {Γ : Fin k → List Bool → List Bool} {d₀ : ℕ}
    (hf : Computable f) (hinj : Function.Injective f) (hΓ : ∀ i : Fin k, Computable (Γ i))
    (hspec : ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
      (∀ i : Fin k, (Γ i σ).length = n) ∧
      (α * (σ.length : ℝ) + (d₀ : ℝ) ≤ (plainComplexity σ : ℝ) →
        ∃ i : Fin k, β * ((Γ i σ).length : ℝ) - (d₀ : ℝ) ≤ (plainComplexity (Γ i σ) : ℝ))) :
    ∃ d : ℕ, HasHypergraphWitnessB k α β f d := by
  have hlb := rem_lower_bound_for_f hα0 hα1 hinj hΓ hspec
  by_contra hnotB
  push Not at hnotB
  obtain ⟨Qβ, hQβ_comp, hQβ_bnd⟩ := exists_computable₂_rat_two_pow_Ioo hβ
  obtain ⟨Qα, hQα_comp, hQα_bnd⟩ := exists_computable₂_rat_two_pow_Ioo hα
  let qU (m n : ℕ) : ℚ := Qβ (1 - (m : ℤ)) n
  let qE (m n : ℕ) : ℚ := Qα (m : ℤ) (f n)
  have hqU_comp : Computable₂ qU :=
    (hQβ_comp.comp
      (primrec_int_sub.to_comp.comp (Computable.const (1 : ℤ))
        (primrec_int_ofNat.to_comp.comp Computable.fst))
      Computable.snd).to₂
  have hqE_comp : Computable₂ qE :=
    (hQα_comp.comp (primrec_int_ofNat.to_comp.comp Computable.fst)
      (hf.comp Computable.snd)).to₂
  have hcount_comp := computable₂_countExtractorEdges k hΓ hf
  have hpred_bad : ComputablePred (fun mw : ℕ × ℕ ↦
      k ≤ 2 ^ mw.2.unpair.1 ∧
        mw.2.unpair.2 < 2 ^ (2 ^ mw.2.unpair.1) ∧
        (mw.2.unpair.2.bitIndices.length : ℚ) ≤ qU mw.1 mw.2.unpair.1 ∧
        qE mw.1 mw.2.unpair.1 ≤
          (countExtractorEdges k Γ f mw.2.unpair.1 mw.2.unpair.2 : ℚ)) := by
    have hn : Primrec (fun mw : ℕ × ℕ ↦ mw.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hu : Primrec (fun mw : ℕ × ℕ ↦ mw.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have h2n : Primrec (fun mw : ℕ × ℕ ↦ 2 ^ mw.2.unpair.1) :=
      Primrec.nat_pow.comp (Primrec.const 2) hn
    have h22n : Primrec (fun mw : ℕ × ℕ ↦ 2 ^ (2 ^ mw.2.unpair.1)) :=
      Primrec.nat_pow.comp (Primrec.const 2) h2n
    have hp1 : ComputablePred (fun mw : ℕ × ℕ ↦ k ≤ 2 ^ mw.2.unpair.1) :=
      (Primrec.nat_le.comp (Primrec.const k) h2n).computablePred
    have hp2 : ComputablePred (fun mw : ℕ × ℕ ↦ mw.2.unpair.2 < 2 ^ (2 ^ mw.2.unpair.1)) :=
      (Primrec.nat_lt.comp hu h22n).computablePred
    have hp3 : ComputablePred (fun mw : ℕ × ℕ ↦
        (mw.2.unpair.2.bitIndices.length : ℚ) ≤ qU mw.1 mw.2.unpair.1) :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, (computable_rat_ofNat.comp (Primrec.list_length.to_comp.comp
          (Primrec.nat_bitIndices.to_comp.comp hu.to_comp))).pair
          (hqU_comp.comp Computable.fst hn.to_comp), fun _ ↦ Iff.rfl⟩
        computablePred_rat_le
    have hp4 : ComputablePred (fun mw : ℕ × ℕ ↦
        qE mw.1 mw.2.unpair.1 ≤
          (countExtractorEdges k Γ f mw.2.unpair.1 mw.2.unpair.2 : ℚ)) :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, (hqE_comp.comp Computable.fst hn.to_comp).pair
          (computable_rat_ofNat.comp (hcount_comp.comp hn.to_comp hu.to_comp)),
          fun _ ↦ Iff.rfl⟩
        computablePred_rat_le
    exact hp1.and (hp2.and (hp3.and hp4))
  have hex_bad : ∀ m : ℕ, ∃ w : ℕ,
      k ≤ 2 ^ w.unpair.1 ∧
        w.unpair.2 < 2 ^ (2 ^ w.unpair.1) ∧
        (w.unpair.2.bitIndices.length : ℚ) ≤ qU m w.unpair.1 ∧
        qE m w.unpair.1 ≤
          (countExtractorEdges k Γ f w.unpair.1 w.unpair.2 : ℚ) := by
    intro m
    have hnot_m := hnotB m
    rw [HasHypergraphWitnessB_def] at hnot_m
    push Not at hnot_m
    obtain ⟨n, hkn, hall⟩ := hnot_m hf hinj hlb
    have hcard_edges : #(extractorHypergraph Γ f n hkn).edges = 2 ^ f n := by
      dsimp only [extractorHypergraph]
      rw [Finset.card_univ, Fintype.card_coe, card_stringsOfLength]
    obtain ⟨U, hU_le, hU_ge⟩ := hall ↥(stringsOfLength (f n)) (extractorHypergraph Γ f n hkn)
      rfl (extractorHypergraph_isUniform Γ f n hkn) hcard_edges
    let S : Finset ℕ := U.map ⟨Fin.val, Fin.val_injective⟩
    let u_code : ℕ := Finset.equivBitIndices.symm S
    have hu_lt : u_code < 2 ^ (2 ^ n) := by
      have hsum : u_code = ∑ x ∈ S, 2 ^ x := Finset.equivBitIndices_symm_apply S
      have hsub : S ⊆ Finset.range (2 ^ n) := by
        intro x hx
        rw [Finset.mem_map] at hx
        obtain ⟨v, _, rfl⟩ := hx
        exact Finset.mem_range.mpr v.2
      calc
        u_code ≤ ∑ x ∈ Finset.range (2 ^ n), 2 ^ x := by
          rw [hsum]
          exact Finset.sum_le_sum_of_subset hsub
        _ < 2 ^ (2 ^ n) := Nat.geomSum_lt (by decide) fun _ hx ↦ Finset.mem_range.mp hx
    have hlen_bit : u_code.bitIndices.length = #U := by
      have h1 : u_code.bitIndices.toFinset = S := by
        have happ := Finset.equivBitIndices.apply_symm_apply S
        rwa [Finset.equivBitIndices_apply] at happ
      rw [← List.toFinset_card_of_nodup u_code.bitIndices_nodup, h1, Finset.card_map]
    refine ⟨Nat.pair n u_code, ?_⟩
    simp only [Nat.unpair_pair]
    refine ⟨hkn, hu_lt, ?_, ?_⟩
    · rw [hlen_bit]
      have hqb := (hQβ_bnd (1 - (m : ℤ)) n).1
      have hexp_eq : β * (n : ℝ) + ((1 - (m : ℤ) : ℤ) : ℝ) - 1 = β * (n : ℝ) - (m : ℝ) := by
        push_cast; ring
      rw [hexp_eq] at hqb
      have hle_R : (#U : ℝ) ≤ (qU m n : ℝ) := hU_le.trans hqb.le
      exact_mod_cast hle_R
    · rw [countExtractorEdges_eq_edgeCount Γ f hkn U]
      have hqa := (hQα_bnd (m : ℤ) (f n)).2
      have hle_R : (qE m n : ℝ) ≤ (edgeCount (extractorHypergraph Γ f n hkn) U : ℝ) :=
        hqa.le.trans hU_ge
      exact_mod_cast hle_R
  let w_m (m : ℕ) : ℕ := Nat.find (hex_bad m)
  have hw_comp : Computable w_m := Computable.find hpred_bad hex_bad
  let U_set (m : ℕ) : Set (List Bool) :=
    {τ | τ.length = (w_m m).unpair.1 ∧ (w_m m).unpair.2.testBit (ofBits τ) = true}
  have hU_re : REPred (fun p : ℕ × List Bool ↦ p.2 ∈ U_set p.1) := by
    have hmem_comp : ComputablePred (fun p : ℕ × List Bool ↦
        p.2.length = (w_m p.1).unpair.1 ∧ (w_m p.1).unpair.2.testBit (ofBits p.2) = true) := by
      have hw1 : Computable (fun p : ℕ × List Bool ↦ (w_m p.1).unpair.1) :=
        Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp (hw_comp.comp Computable.fst))
      have hw2 : Computable (fun p : ℕ × List Bool ↦ (w_m p.1).unpair.2) :=
        Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp (hw_comp.comp Computable.fst))
      have hlen_p : ComputablePred (fun p : ℕ × List Bool ↦ p.2.length = (w_m p.1).unpair.1) :=
        ComputablePred.computable_of_manyOneReducible
          ⟨_, (Primrec.list_length.to_comp.comp Computable.snd).pair hw1, fun _ ↦ Iff.rfl⟩
          Primrec.eq.computablePred
      have hbit_p : ComputablePred (fun p : ℕ × List Bool ↦
          (w_m p.1).unpair.2.testBit (ofBits p.2) = true) :=
        (Primrec.nat_testBit.to_comp.comp hw2
          (primrec_ofBits.to_comp.comp Computable.snd)).computablePred
      exact hlen_p.and hbit_p
    exact hmem_comp.to_re
  let k_m (m : ℕ) : ℕ := Nat.ceil (β * ((w_m m).unpair.1 : ℝ) - (m : ℝ) + 1)
  have hU_fin_card : ∀ m ≥ 1, (U_set m).Finite ∧ Nat.card (U_set m) ≤ 2 ^ k_m m := by
    intro m _
    have hspec_m := Nat.find_spec (hex_bad m)
    let L : List (List Bool) := (w_m m).unpair.2.bitIndices.map (padBits (w_m m).unpair.1)
    have hsub_L : U_set m ⊆ (L.toFinset : Set (List Bool)) := by
      intro τ hτ
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      refine ⟨ofBits τ, Nat.mem_bitIndices.mpr hτ.2, ?_⟩
      rw [← hτ.1, padBits_ofBits_length]
    refine ⟨L.toFinset.finite_toSet.subset hsub_L, ?_⟩
    have : Finite (L.toFinset : Set (List Bool)) := L.toFinset.finite_toSet.to_subtype
    have hncard : Nat.card (U_set m) ≤ L.toFinset.card := by
      have h1 := Nat.card_le_card_of_injective (Set.inclusion hsub_L)
        (Set.inclusion_injective hsub_L)
      have h2 : Nat.card (L.toFinset : Set (List Bool)) = L.toFinset.card := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact h2 ▸ h1
    have hcard_le : L.toFinset.card ≤ (w_m m).unpair.2.bitIndices.length :=
      (List.toFinset_card_le L).trans_eq (List.length_map _)
    have hqU_lt := (hQβ_bnd (1 - (m : ℤ)) (w_m m).unpair.1).2
    have hexp_eq : β * ((w_m m).unpair.1 : ℝ) + ((1 - (m : ℤ) : ℤ) : ℝ) =
        β * ((w_m m).unpair.1 : ℝ) - (m : ℝ) + 1 := by push_cast; ring
    rw [hexp_eq] at hqU_lt
    have hlen_le_qU : ((w_m m).unpair.2.bitIndices.length : ℝ) ≤
        (qU m (w_m m).unpair.1 : ℝ) := by exact_mod_cast hspec_m.2.2.1
    have hlen_lt : ((w_m m).unpair.2.bitIndices.length : ℝ) <
        (2 : ℝ) ^ (β * ((w_m m).unpair.1 : ℝ) - (m : ℝ) + 1) :=
      hlen_le_qU.trans_lt hqU_lt
    have hpow_le : (2 : ℝ) ^ (β * ((w_m m).unpair.1 : ℝ) - (m : ℝ) + 1) ≤ (2 : ℝ) ^ (k_m m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at hpow_le
    have hnat : (w_m m).unpair.2.bitIndices.length ≤ 2 ^ k_m m := by
      exact_mod_cast hlen_lt.le.trans hpow_le
    exact hncard.trans (hcard_le.trans hnat)
  obtain ⟨c', hc'⟩ := (prop_small_ce_sets hU_re (fun m hm ↦ (hU_fin_card m hm).1)
    (fun m hm ↦ (hU_fin_card m hm).2)).2
  let s : ℕ := d₀ + c' + 6
  let m : ℕ := 2 ^ s
  have hm_ge1 : 1 ≤ m := Nat.one_le_pow s 2 (by decide)
  have hlog_m : Nat.log2 m = s := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_pow (by decide) s
  have hs_pow : 2 * s + (d₀ + c' + 4) < 2 ^ s := by
    have h4 : ∀ r ≥ 4, 3 * r < 2 ^ r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => decide
      | succ r hr ih => rw [pow_succ']; omega
    have hs_ge : 6 ≤ s := by dsimp [s]; omega
    have h3s := h4 s (by omega)
    dsimp [s] at h3s ⊢; omega
  have hm_gap : 2 * Nat.log2 m + (d₀ + c' + 4) < m := hlog_m ▸ hs_pow
  have hspec_m := Nat.find_spec (hex_bad m)
  let n : ℕ := (w_m m).unpair.1
  let u_code : ℕ := (w_m m).unpair.2
  have hkn : k ≤ 2 ^ n := hspec_m.1
  let E_fin : Finset (List Bool) :=
    ((wordsOfLength (f n)).filter (fun σ ↦
      (extractorEdgeList k Γ n σ).all (fun x ↦ u_code.testBit x))).toFinset
  have hE_card : E_fin.card = countExtractorEdges k Γ f n u_code :=
    List.toFinset_card_of_nodup ((nodup_wordsOfLength (f n)).filter _)
  have hqE_gt : (2 : ℝ) ^ (α * (f n : ℝ) + (m : ℝ) - 1) < (E_fin.card : ℝ) := by
    rw [hE_card]
    exact (hQα_bnd (m : ℤ) (f n)).1.trans_le (by exact_mod_cast hspec_m.2.2.2)
  have hE_nonempty : E_fin.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (E_fin.card : ℝ) := lt_trans (by positivity) hqE_gt
    exact_mod_cast hpos
  have hdm_ge : α * (f n : ℝ) + (d₀ : ℝ) + 1 ≤ α * (f n : ℝ) + (m : ℝ) - 1 := by
    have hmR : (d₀ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (show d₀ + 2 ≤ m by omega)
    linarith
  have h2pow_le_E : (2 : ℝ) ^ (α * (f n : ℝ) + (d₀ : ℝ) + 1) ≤ (E_fin.card : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdm_ge).trans hqE_gt.le
  obtain ⟨σ, hσ_mem, hσ_C⟩ := exists_mem_gt_plainComplexity_real hE_nonempty h2pow_le_E
  rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLength, List.all_eq_true] at hσ_mem
  obtain ⟨hlenΓ, himp⟩ := hspec n σ hσ_mem.1
  have hC_ge : α * (σ.length : ℝ) + (d₀ : ℝ) ≤ (plainComplexity σ : ℝ) := by
    rw [hσ_mem.1]; linarith
  obtain ⟨i, hi_C⟩ := himp hC_ge
  have hlen_i : (Γ i σ).length = n := hlenΓ i
  rw [hlen_i] at hi_C
  let x_i : ℕ := ofBits (Γ i σ)
  have hx_lt : x_i < 2 ^ n := hlen_i ▸ ofBits_lt_two_pow_length (Γ i σ)
  have hx_in_el : x_i ∈ extractorEdgeList k Γ n σ := by
    have hmem := (extractorEdgeList_spec Γ hkn σ).2.2.2 i
    rwa [Nat.mod_eq_of_lt hx_lt] at hmem
  have hx_bit : u_code.testBit x_i = true := hσ_mem.2 x_i hx_in_el
  have hbits_nonempty : (1 : ℝ) ≤ (u_code.bitIndices.length : ℝ) := by
    exact_mod_cast List.length_pos_of_mem (Nat.mem_bitIndices.mpr hx_bit)
  have hexp_pos : 0 < β * (n : ℝ) - (m : ℝ) + 1 := by
    have hqU_lt := (hQβ_bnd (1 - (m : ℤ)) n).2
    have hexp_eq : β * (n : ℝ) + ((1 - (m : ℤ) : ℤ) : ℝ) = β * (n : ℝ) - (m : ℝ) + 1 := by
      push_cast; ring
    rw [hexp_eq] at hqU_lt
    have hlen_le_qU : (u_code.bitIndices.length : ℝ) ≤ (qU m n : ℝ) := by
      exact_mod_cast hspec_m.2.2.1
    have h1_lt : (1 : ℝ) < (2 : ℝ) ^ (β * (n : ℝ) - (m : ℝ) + 1) :=
      hbits_nonempty.trans_lt (hlen_le_qU.trans_lt hqU_lt)
    by_contra hle0; push Not at hle0
    have hle1 := Real.rpow_le_one_of_one_le_of_nonpos (x := (2 : ℝ)) (by norm_num) hle0
    linarith
  have hC_upper_nat : plainComplexity (Γ i σ) ≤ k_m m + 2 * Nat.log2 m + c' :=
    hc' m hm_ge1 (Γ i σ) ⟨hlen_i, hx_bit⟩
  have hkm_lt : (k_m m : ℝ) < β * (n : ℝ) - (m : ℝ) + 2 := by
    have hlt := Nat.ceil_lt_add_one (a := β * (n : ℝ) - (m : ℝ) + 1) hexp_pos.le
    change (k_m m : ℝ) < _ at hlt; linarith
  have hC_upper_R : (plainComplexity (Γ i σ) : ℝ) ≤
      (k_m m : ℝ) + 2 * (Nat.log2 m : ℝ) + (c' : ℝ) := by exact_mod_cast hC_upper_nat
  have hm_gapR : 2 * (Nat.log2 m : ℝ) + ((d₀ : ℝ) + (c' : ℝ) + 4) < (m : ℝ) := by
    exact_mod_cast hm_gap
  linarith

/-- Fixed-`f` witness extraction: when `k ≥ 2`, `α ∈ (0, 1)`, `β ≥ 0`, and `f, Γ, d₀` witness
`(α, β) ∈ EXT k` for computable `(α, β)`, the same function `f` satisfies both
`HasHypergraphWitnessB k α β f dB` and `HasHypergraphWitnessC k α β f dC` for suitable constants
`dB, dC : ℕ`. -/
theorem thm_graph_correspondence_witness_f {k : ℕ} (hk : 2 ≤ k)
    {α β : ℝ} (hα : cauchyRepReal.IsComputablePoint α) (hβ : cauchyRepReal.IsComputablePoint β)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 ≤ β)
    {f : ℕ → ℕ} {Γ : Fin k → List Bool → List Bool} {d₀ : ℕ}
    (hf : Computable f) (hinj : Function.Injective f) (hΓ : ∀ i : Fin k, Computable (Γ i))
    (hspec : ∀ (n : ℕ) (σ : List Bool), σ.length = f n →
      (∀ i : Fin k, (Γ i σ).length = n) ∧
      (α * (σ.length : ℝ) + (d₀ : ℝ) ≤ (plainComplexity σ : ℝ) →
        ∃ i : Fin k, β * ((Γ i σ).length : ℝ) - (d₀ : ℝ) ≤ (plainComplexity (Γ i σ) : ℝ))) :
    (∃ dB : ℕ, HasHypergraphWitnessB k α β f dB) ∧
      (∃ dC : ℕ, HasHypergraphWitnessC k α β f dC) := by
  obtain ⟨dB, hB⟩ :=
    exists_hasHypergraphWitnessB_of_ext_witness hα hβ hα0 hα1 hf hinj hΓ hspec
  exact ⟨⟨dB, hB⟩, exists_hasHypergraphWitnessC_of_B hk hα0.le hβ0 hB⟩

end ComputableHypergraphEncoding

end Papers.arxiv_1806_05936

end
