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

public import Papers.arxiv_1806_05936.Defs
public import Papers.arxiv_1806_05936.HypergraphCorrespondenceAux
public import PaperLib.Computability.KolmogorovComplexity.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.PartrecCode

import Papers.arxiv_1806_05936.RandomHypergraphs
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.Primrec.NormalForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Random Tuple Hypergraphs and Computable Search for Unbounded-Advice Extractors

This module formalizes the combinatorial core and effective finite search underlying Theorem 5.3
(Section 5, lines 1115–1137) of `arXiv:1806.05936v1`:

- Fixed-width binary bitstring round-trip lemmas (`ofBits_lt_two_pow_length`,
  `padBits_length_ofBits`) and computable bounded-quantifier / search combinators.
- `k`-tuple hypergraphs `G : Fin M → Fin k → V` and their induced edge count `tupleEdgeCount`.
- Exact natural-number reformulation `nat_lt_iff_rpow_advice_threshold` of the real vertex-subset
  size bound `#U < 2 ^ (n - (fn - n) / 2 ^ hn)`.
- Existence (`exists_good_tupleGraph`) of `2 ^ hn`-tuple hypergraphs on `Fin (2 ^ n)` with
  `2 ^ fn` edges whose induced edge counts satisfy `e(U) ≤ 2 ^ (n + 6)` on all small subsets `U`,
  combining a deterministic balanced quotient construction in the high-density regime
  `n * 2 ^ hn ≤ fn + 3` with the Bernoulli product Chernoff construction in the sparse regime
  `fn + 3 < n * 2 ^ hn`.
- Effective enumeration and computable selection (`exists_computable_good_tupleGraph`) of such a
  sequence of `2 ^ (h n)`-tuple hypergraphs for arbitrary computable `f, h : ℕ → ℕ` with `n ≤ f n`.

## Main declarations

- `Papers.arxiv_1806_05936.ofBits_lt_two_pow_length`,
  `Papers.arxiv_1806_05936.padBits_length_ofBits`,
  `Papers.arxiv_1806_05936.advice_to_partrec_family`,
  `Papers.arxiv_1806_05936.total_family_to_advice`: fixed-width binary encoding bijections and
  computable equivalence between `h`-bit advice extractors and `2 ^ h`-element extractor families.
- `Papers.arxiv_1806_05936.tupleEdgeCount`: induced edge count `e(U)` of a `k`-tuple hypergraph.
- `Papers.arxiv_1806_05936.nat_lt_iff_rpow_advice_threshold`: exact `ℕ` ↔ `ℝ` threshold
  equivalence for `#U < 2 ^ (n - (fn - n) / 2 ^ hn)`.
- `Papers.arxiv_1806_05936.exists_good_tupleGraph`: combinatorial existence of sparse
  `2 ^ hn`-tuple hypergraphs for all `n ≤ fn`.
- `Papers.arxiv_1806_05936.exists_computable_good_tupleGraph`: computable sequence of good
  `2 ^ (h n)`-tuple hypergraphs for Theorem 5.3.

## Source correspondence

- `dimension_extractors_6.tex`, Section 5, proof of Theorem 5.3
  (lines 1115–1137).
- Adapted from `arXiv:1806.05936v1`.

## Formalization Notes

- In Theorem 5.3 (line 1128), the random edge probability `2 ^ (f(n) - n * k(n) + 3)` exceeds `1`
  whenever `n * k(n) ≤ f(n) + 3` (for instance when `h(n) = 0`, i.e. `k(n) = 1`, or for small `n`);
  `exists_good_tupleGraph_dense` handles `n * 2 ^ hn ≤ fn + 3` deterministically via balanced
  base-`2 ^ n` quotients so that `exists_good_tupleGraph` holds unconditionally for every `n : ℕ`.
-/

public section

namespace Papers.arxiv_1806_05936

open Computability MeasureTheory ProbabilityTheory
open scoped Finset ProbabilityTheory

section EncodingAndComputability

/-- Fixed-width binary encoding `padBits s.length (ofBits s)` recovers every bitstring `s`. -/
lemma padBits_length_ofBits (s : List Bool) : padBits s.length (ofBits s) = s := by
  induction s with
  | nil => simp
  | cons b tl ih =>
    have hcons : ofBits (b :: tl) = 2 * ofBits tl + b.toNat := Nat.bit_val b (ofBits tl)
    cases b
    · rw [List.length_cons, hcons, Bool.toNat_false, add_zero, padBits_succ]
      simp [ih]
    · rw [List.length_cons, hcons, Bool.toNat_true, padBits_succ,
        show (2 * ofBits tl + 1) / 2 = ofBits tl by omega,
        show (2 * ofBits tl + 1) % 2 = 1 by omega]
      simp [ih]

/-- Natural-number exponentiation `(· ^ ·)` is primitive recursive. -/
lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have hrec := Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
  exact hrec.to₂.of_eq fun a b ↦ by
    induction b with
    | zero => rfl
    | succ b ih => dsimp only at ih ⊢; rw [pow_succ, ih]

/-- Counting elements below `bound a` satisfying a primitive-recursive boolean predicate `q`. -/
lemma primrec_countLt {α : Type*} [Primcodable α] {bound : α → ℕ} {q : α → ℕ → Bool}
    (hb : Primrec bound) (hq : Primrec₂ q) :
    Primrec (fun a ↦ ((List.range (bound a)).filter (q a)).length) := by
  have hstep : Primrec₂ (fun (a : α) (p : ℕ × ℕ) ↦ if q a p.1 then p.2 + 1 else p.2) :=
    (Primrec.ite (Primrec.eq.comp (hq.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_rec' hb (Primrec.const 0) hstep).of_eq fun a ↦ ?_
  generalize bound a = M
  induction M with
  | zero => simp
  | succ M ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    cases h : q a M <;> simp [h]

/-- Unbounded search `Nat.find` for a total computable predicate `p` with `∀ a, ∃ m, p a m = true`
is total computable. -/
lemma computable_find {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) (hex : ∀ a, ∃ m, p a m = true) :
    Computable (fun a ↦ Nat.find (hex a)) := by
  have hr : Partrec (fun a ↦ Nat.rfind ↑(p a)) := Partrec.rfind hp.partrec₂
  refine hr.of_eq fun a ↦ Part.ext fun m ↦ ?_
  rw [Nat.mem_rfind]
  change (true ∈ Part.some (p a m) ∧ ∀ {k : ℕ}, k < m → false ∈ Part.some (p a k)) ↔
    m ∈ Part.some (Nat.find (hex a))
  simp only [Part.mem_some_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ((Nat.find_eq_iff (hex a)).mpr
      ⟨h1.symm, fun k hk ↦ by simp [h2 hk]⟩).symm,
    fun hm ↦ by
      subst hm
      exact ⟨(Nat.find_spec (hex a)).symm,
        fun {k} hk ↦ (Bool.eq_false_iff.mpr (Nat.find_min (hex a) hk)).symm⟩⟩

lemma filter_range_length_eq_card (M : ℕ) (P : ℕ → Bool) :
    ((List.range M).filter P).length = #((Finset.range M).filter fun m ↦ P m = true) := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter P)]
  congr 1; ext m; simp

lemma filter_range_length_eq_iff (M : ℕ) (P : ℕ → Bool) :
    ((List.range M).filter P).length = M ↔ ∀ m < M, P m = true := by
  rw [filter_range_length_eq_card]
  have hsub : ((Finset.range M).filter fun m ↦ P m = true) ⊆ Finset.range M :=
    Finset.filter_subset _ _
  refine ⟨fun heq m hm ↦ ?_, fun hall ↦ ?_⟩
  · have hall := Finset.eq_of_subset_of_card_le hsub (by simp [heq])
    have hmem : m ∈ (Finset.range M).filter fun m ↦ P m = true := by
      rw [hall]; exact Finset.mem_range.mpr hm
    exact (Finset.mem_filter.mp hmem).2
  · have heq : ((Finset.range M).filter fun m ↦ P m = true) = Finset.range M := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; exact hall m
    simp [heq]

/-- Base-2 integer logarithm `Nat.log2` is total computable. -/
lemma computable_log2 : Computable Nat.log2 := by
  let p : ℕ → ℕ → Bool := fun n r ↦ decide (n = 0 ∨ (2 ^ r ≤ n ∧ n < 2 ^ (r + 1)))
  have hp : Computable₂ p := by
    have hpFst : Primrec (fun x : ℕ × ℕ ↦ x.1) := Primrec.fst
    have hpSnd : Primrec (fun x : ℕ × ℕ ↦ x.2) := Primrec.snd
    have h0 := Primrec.eq.comp hpFst (Primrec.const (0 : ℕ))
    have h1 := Primrec.nat_le.comp (primrec_pow.comp (Primrec.const (2 : ℕ)) hpSnd) hpFst
    have h2 := Primrec.nat_lt.comp hpFst
      (primrec_pow.comp (Primrec.const (2 : ℕ)) (Primrec.succ.comp hpSnd))
    exact ((h0.or (h1.and h2)).decide).to_comp.to₂
  have hex : ∀ n : ℕ, ∃ r : ℕ, p n r = true := fun n ↦
    if hn : n = 0 then ⟨0, by simp [p, hn]⟩
    else ⟨Nat.log2 n, decide_eq_true (Or.inr ⟨Nat.log2_self_le hn, Nat.lt_log2_self⟩)⟩
  refine (computable_find hp hex).of_eq fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.log2_zero]
    exact (Nat.find_eq_iff (hex 0)).mpr ⟨by simp [p], fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  · refine (Nat.find_eq_iff (hex n)).mpr
      ⟨decide_eq_true (Or.inr ⟨Nat.log2_self_le hn.ne', Nat.lt_log2_self⟩), fun k hk ↦ ?_⟩
    simp only [p, decide_eq_true_iff, not_or, not_and]
    exact ⟨hn.ne', fun _ ↦ not_lt.mpr ((Nat.le_log2 hn.ne').mp (Nat.succ_le_of_lt hk))⟩

/-- Converting a binary partial computable extractor `E` with `h`-bit advice into `2 ^ h` partial
computable extractors `Γ i σ = E σ (padBits h i)`. -/
theorem advice_to_partrec_family {E : List Bool → List Bool →. List Bool} (hE : Partrec₂ E)
    (h : ℕ) :
    ∃ Γ : Fin (2 ^ h) → List Bool →. List Bool,
      (∀ i : Fin (2 ^ h), Partrec (Γ i)) ∧
      (∀ (i : Fin (2 ^ h)) (σ : List Bool), Γ i σ = E σ (padBits h i.1)) ∧
      ∀ (σ a : List Bool), a.length = h → ∃ i : Fin (2 ^ h), Γ i σ = E σ a := by
  refine ⟨fun i σ ↦ E σ (padBits h i.1),
    fun i ↦ Partrec₂.comp hE Computable.id (Computable.const (padBits h i.1)),
    fun _ _ ↦ rfl, fun σ a ha ↦ ?_⟩
  refine ⟨⟨ofBits a, ha ▸ ofBits_lt_two_pow_length a⟩, ?_⟩
  dsimp only; rw [← ha, padBits_length_ofBits]

private lemma computable_fin_lookup :
    ∀ (K : ℕ) {Γ : Fin K → List Bool → List Bool}, (∀ i : Fin K, Computable (Γ i)) →
      Computable (fun p : List Bool × ℕ ↦ if hidx : p.2 < K then Γ ⟨p.2, hidx⟩ p.1 else [])
  | 0, _, _ => (Computable.const ([] : List Bool)).of_eq fun _ ↦ by simp
  | K + 1, Γ, hΓ => by
    have ih := computable_fin_lookup K (Γ := fun i : Fin K ↦ Γ i.castSucc) (fun i ↦ hΓ i.castSucc)
    have hc : Computable (fun p : List Bool × ℕ ↦ decide (p.2 = K)) :=
      Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const K)
    refine (Computable.cond hc ((hΓ (Fin.last K)).comp Computable.fst) ih).of_eq fun ⟨σ, idx⟩ ↦ ?_
    by_cases heq : idx = K
    · subst heq; simp [Fin.last]
    · by_cases hlt : idx < K
      · have hlt' : idx < K + 1 := Nat.lt_succ_of_lt hlt
        simp [heq, hlt, hlt', Fin.castSucc]
      · have hlt' : ¬ idx < K + 1 := by omega
        simp [heq, hlt, hlt']

/-- Converting a `2 ^ h`-tuple of total computable extractors `Γ` into a single binary computable
extractor `E` taking `h` bits of advice. -/
theorem total_family_to_advice (h : ℕ) {Γ : Fin (2 ^ h) → List Bool → List Bool}
    (hΓ : ∀ i : Fin (2 ^ h), Computable (Γ i)) :
    ∃ E : List Bool → List Bool → List Bool,
      Computable₂ E ∧
      (∀ (i : Fin (2 ^ h)) (σ : List Bool), E σ (padBits h i.1) = Γ i σ) ∧
      ∀ (σ a : List Bool), a.length = h → ∃ i : Fin (2 ^ h), E σ a = Γ i σ := by
  let E : List Bool → List Bool → List Bool :=
    fun σ a ↦ if hidx : ofBits a < 2 ^ h then Γ ⟨ofBits a, hidx⟩ σ else []
  have hcomp : Computable₂ E :=
    ((computable_fin_lookup (2 ^ h) hΓ).comp
      (Computable.fst.pair (primrec_ofBits.to_comp.comp Computable.snd))).to₂
  refine ⟨E, hcomp, fun i σ ↦ ?_, fun σ a ha ↦ ?_⟩
  · dsimp only [E]; rw [ofBits_padBits_of_lt i.2]; simp [i.2]
  · have hlt : ofBits a < 2 ^ h := ha ▸ ofBits_lt_two_pow_length a
    exact ⟨⟨ofBits a, hlt⟩, by simp [E, hlt]⟩

end EncodingAndComputability

section TupleHypergraphs

/-- Induced edge count `e(U)` of a `k`-tuple hypergraph `G : Fin M → Fin k → V`: the number of
edge indices `e : Fin M` all of whose `k` coordinates belong to `U`. -/
def tupleEdgeCount {V : Type*} [DecidableEq V] {M k : ℕ}
    (G : Fin M → Fin k → V) (U : Finset V) : ℕ :=
  #(Finset.univ.filter fun e : Fin M ↦ ∀ j : Fin k, G e j ∈ U)

/-- Definitional unfolding for `tupleEdgeCount`. -/
theorem tupleEdgeCount_def {V : Type*} [DecidableEq V] {M k : ℕ}
    (G : Fin M → Fin k → V) (U : Finset V) :
    tupleEdgeCount G U = #(Finset.univ.filter fun e : Fin M ↦ ∀ j : Fin k, G e j ∈ U) := by rfl

private lemma exists_nat_code_digits (B : ℕ) (hB : 1 ≤ B) :
    ∀ (L : ℕ) (g : Fin L → Fin B),
      ∃ code < B ^ L, ∀ i : Fin L, (code / B ^ i.1) % B = (g i).1
  | 0, _ => ⟨0, by simp, fun i ↦ Fin.elim0 i⟩
  | L + 1, g => by
    obtain ⟨c₀, hc₀_lt, hc₀_dig⟩ := exists_nat_code_digits B hB L (fun i ↦ g i.castSucc)
    let d : ℕ := (g (Fin.last L)).1
    have hd_lt : d < B := (g (Fin.last L)).2
    refine ⟨c₀ + d * B ^ L, ?_, fun i ↦ ?_⟩
    · calc
        c₀ + d * B ^ L < B ^ L + d * B ^ L := Nat.add_lt_add_right hc₀_lt _
        _ = (1 + d) * B ^ L := by ring
        _ ≤ B * B ^ L := Nat.mul_le_mul_right _ (by omega)
        _ = B ^ (L + 1) := by rw [pow_succ']
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have hsplit : B ^ L = B ^ j.1 * (B * B ^ (L - (j.1 + 1))) := by
          rw [← mul_assoc, ← pow_succ, ← pow_add, show j.1 + 1 + (L - (j.1 + 1)) = L by omega]
        have hdiv : (c₀ + d * B ^ L) / B ^ j.1 =
            c₀ / B ^ j.1 + d * (B * B ^ (L - (j.1 + 1))) := by
          rw [hsplit, show d * (B ^ j.1 * (B * B ^ (L - (j.1 + 1)))) =
              B ^ j.1 * (d * (B * B ^ (L - (j.1 + 1)))) by ring,
            Nat.add_mul_div_left _ _ (pow_pos (by omega) j.1)]
        rw [Fin.val_castSucc, hdiv,
          show d * (B * B ^ (L - (j.1 + 1))) = B * (d * B ^ (L - (j.1 + 1))) by ring,
          Nat.add_mul_mod_self_left, hc₀_dig j]
      · simp only [Fin.val_last]
        rw [Nat.add_mul_div_right _ _ (pow_pos (by omega) L), Nat.div_eq_of_lt hc₀_lt, zero_add]
        exact Nat.mod_eq_of_lt hd_lt

private lemma eq_of_digits_eq (B : ℕ) (hB : 1 ≤ B) :
    ∀ (L a b : ℕ), a < B ^ L → b < B ^ L →
      (∀ i : Fin L, (a / B ^ i.1) % B = (b / B ^ i.1) % B) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | L + 1, a, b, ha, hb, hdig => by
    have h0 := hdig ⟨0, Nat.zero_lt_succ L⟩
    simp only [pow_zero, Nat.div_one] at h0
    have hq := eq_of_digits_eq B hB L (a / B) (b / B)
      (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using ha))
      (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hb)) fun j ↦ by
        simpa [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using hdig j.succ
    rw [← Nat.div_add_mod a B, ← Nat.div_add_mod b B, hq, h0]

/-- Exact `ℕ` equivalence for the real vertex-threshold `#U < 2 ^ (n - (fn - n) / 2 ^ hn)`. -/
lemma nat_lt_iff_rpow_advice_threshold (n fn hn u : ℕ) :
    u ^ (2 ^ hn) * 2 ^ (fn - n) < 2 ^ (n * 2 ^ hn) ↔
      (u : ℝ) < (2 : ℝ) ^ ((n : ℝ) - ((fn - n : ℕ) : ℝ) / ((2 ^ hn : ℕ) : ℝ)) := by
  set k : ℕ := 2 ^ hn
  have hk_pos : 0 < k := pow_pos (by norm_num) hn
  set ψ : ℝ := (n : ℝ) - ((fn - n : ℕ) : ℝ) / (k : ℝ)
  have hpow_iff : (u : ℝ) < (2 : ℝ) ^ ψ ↔ (u : ℝ) ^ k < ((2 : ℝ) ^ ψ) ^ k :=
    ⟨fun h ↦ pow_lt_pow_left₀ h (Nat.cast_nonneg u) hk_pos.ne',
      fun h ↦ lt_of_pow_lt_pow_left₀ k (Real.rpow_pos_of_pos (by norm_num) ψ).le h⟩
  have hrhs : ((2 : ℝ) ^ ψ) ^ k * (2 : ℝ) ^ (fn - n) = (2 : ℝ) ^ (n * k) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ψ) k, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) (fn - n), ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) (n * k)]
    congr 1; dsimp [ψ]; push_cast; field_simp [show (k : ℝ) ≠ 0 by positivity]; ring
  rw [hpow_iff, ← mul_lt_mul_iff_left₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (fn - n)), hrhs]
  norm_cast

private lemma exists_good_tupleGraph_dense (n fn hn : ℕ) (hge : n ≤ fn)
    (hdense : n * 2 ^ hn ≤ fn + 3) :
    ∃ G : Fin (2 ^ fn) → Fin (2 ^ hn) → Fin (2 ^ n),
      ∀ U : Finset (Fin (2 ^ n)),
        (#U) ^ (2 ^ hn) * 2 ^ (fn - n) < 2 ^ (n * 2 ^ hn) →
        tupleEdgeCount G U ≤ 2 ^ (n + 6) := by
  classical
  set k : ℕ := 2 ^ hn
  set B : ℕ := 2 ^ n
  have hB : 1 ≤ B := Nat.one_le_pow n 2 (by norm_num)
  let G : Fin (2 ^ fn) → Fin k → Fin B := fun e j ↦ ⟨(e.1 / B ^ j.1) % B, Nat.mod_lt _ (by omega)⟩
  refine ⟨G, fun U hU ↦ ?_⟩
  set M : ℕ := B ^ k
  have hM_eq : M = 2 ^ (n * k) := by dsimp [M, B]; rw [← pow_mul]
  set Q : ℕ := 2 ^ (fn - n * k)
  have hfn_le : 2 ^ fn ≤ Q * M := by
    rw [hM_eq, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  let S : Finset (Fin (2 ^ fn)) := Finset.univ.filter fun e ↦ ∀ j : Fin k, G e j ∈ U
  let φ : {e : Fin (2 ^ fn) // e ∈ S} → Fin Q × (Fin k → {v : Fin B // v ∈ U}) := fun e ↦
    (⟨e.1.1 / M, Nat.div_lt_of_lt_mul (by linarith [e.1.2])⟩,
      fun j ↦ ⟨G e.1 j, (Finset.mem_filter.mp e.2).2 j⟩)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hφ
    have hdiv : e₁.1 / M = e₂.1 / M := congrArg (fun p ↦ p.1.1) hφ
    have hcoord : ∀ j : Fin k, (G e₁ j).1 = (G e₂ j).1 := fun j ↦
      congrArg Fin.val (by simpa [φ] using congrArg Subtype.val (congrFun (congrArg Prod.snd hφ) j))
    have hmod_dig : ∀ (e : Fin (2 ^ fn)) (j : Fin k),
        ((e.1 % M) / B ^ j.1) % B = (e.1 / B ^ j.1) % B := fun e j ↦ by
      have hsplit : M = B ^ j.1 * (B * B ^ (k - (j.1 + 1))) := by
        dsimp [M]
        rw [← mul_assoc, ← pow_succ, ← pow_add, show j.1 + 1 + (k - (j.1 + 1)) = k by omega]
      have hmul_M : M * (e.1 / M) = B ^ j.1 * (B * (B ^ (k - (j.1 + 1)) * (e.1 / M))) := by
        rw [hsplit]; ring
      have hrearr : e.1 = e.1 % M + B ^ j.1 * (B * (B ^ (k - (j.1 + 1)) * (e.1 / M))) := by
        conv_lhs => rw [← Nat.div_add_mod e.1 M]
        rw [hmul_M, add_comm]
      have h1 : e.1 / B ^ j.1 =
          (e.1 % M) / B ^ j.1 + B * (B ^ (k - (j.1 + 1)) * (e.1 / M)) := by
        conv_lhs => rw [hrearr]
        exact Nat.add_mul_div_left _ _ (pow_pos (by omega) j.1)
      rw [h1, Nat.add_mul_mod_self_left]
    have hmod := eq_of_digits_eq B hB k (e₁.1 % M) (e₂.1 % M)
      (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) fun j ↦ by
        rw [hmod_dig e₁ j, hmod_dig e₂ j]; exact hcoord j
    apply Subtype.ext; apply Fin.ext
    rw [← Nat.div_add_mod e₁.1 M, ← Nat.div_add_mod e₂.1 M, hdiv, hmod]
  have hcard_le : #S ≤ Q * (#U) ^ k := by
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using
      Fintype.card_le_of_injective φ hφ_inj
  have hprod_lt : (Q * (#U) ^ k) * 2 ^ (fn - n) < 2 ^ (n + 3) * 2 ^ (fn - n) :=
    calc (Q * (#U) ^ k) * 2 ^ (fn - n) = Q * ((#U) ^ k * 2 ^ (fn - n)) := by ring
      _ < Q * 2 ^ (n * k) := Nat.mul_lt_mul_of_pos_left hU (by positivity)
      _ = 2 ^ ((fn - n * k) + n * k) := by dsimp [Q]; rw [← pow_add]
      _ ≤ 2 ^ ((n + 3) + (fn - n)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (n + 3) * 2 ^ (fn - n) := pow_add 2 (n + 3) (fn - n)
  have hlt_n3 : #S < 2 ^ (n + 3) :=
    lt_of_le_of_lt hcard_le
      ((Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ (fn - n))).mp hprod_lt)
  have hle_n6 : 2 ^ (n + 3) ≤ 2 ^ (n + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  change #S ≤ 2 ^ (n + 6); omega

private lemma exp_neg_two_lt_quarter : Real.exp (-2 : ℝ) < 1 / 4 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; nlinarith
  rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hexp2

private lemma exists_good_tupleGraph_sparse (n fn hn : ℕ) (hge : n ≤ fn)
    (hsparse : fn + 3 < n * 2 ^ hn) :
    ∃ G : Fin (2 ^ fn) → Fin (2 ^ hn) → Fin (2 ^ n),
      ∀ U : Finset (Fin (2 ^ n)),
        (#U) ^ (2 ^ hn) * 2 ^ (fn - n) < 2 ^ (n * 2 ^ hn) →
        tupleEdgeCount G U ≤ 2 ^ (n + 6) := by
  classical
  set k : ℕ := 2 ^ hn
  let E := Fin k → Fin (2 ^ n)
  have hcardE : Fintype.card E = 2 ^ (n * k) := by
    dsimp [E]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  let p_val : ℝ := (2 : ℝ) ^ ((fn : ℝ) - ((n * k : ℕ) : ℝ) + 3)
  have hp0 : 0 < p_val := Real.rpow_pos_of_pos (by norm_num) _
  have hp1 : p_val ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    have hlt_r : ((fn + 3 : ℕ) : ℝ) < ((n * k : ℕ) : ℝ) := by exact_mod_cast hsparse
    push_cast at hlt_r ⊢; linarith
  let p : unitInterval := ⟨p_val, hp0.le, hp1⟩
  let μ : Measure (E → ℕ) := Measure.pi fun _ : E ↦ Ber((1 : ℕ), 0, p)
  have : IsProbabilityMeasure μ := inferInstance
  let A₀ : Set (E → ℕ) := {ω | ∀ t : E, ω t = 0 ∨ ω t = 1}
  have hA₀_real : μ.real A₀ᶜ = 0 := by
    have hnull : μ A₀ᶜ = 0 := ae_iff.mp (ae_mem_zero_one_pi_bernoulliMeasure E p)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  let B₁ : Set (E → ℕ) := {ω | ∑ t : E, (ω t : ℝ) < (2 : ℝ) ^ fn}
  have hmean : (p : ℝ) * #(Finset.univ : Finset E) = 8 * (2 : ℝ) ^ fn := by
    rw [Finset.card_univ, hcardE, Nat.cast_pow, Nat.cast_ofNat]
    change p_val * (2 : ℝ) ^ (n * k) = _
    dsimp [p_val]
    rw [← Real.rpow_natCast (2 : ℝ) (n * k), ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) fn, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hB₁_prob : μ.real B₁ < 1 / 4 := by
    have h2fn : (1 : ℝ) ≤ (2 : ℝ) ^ fn := one_le_pow₀ (by norm_num)
    have hsub : B₁ ⊆ {ω : E → ℕ | ∑ t ∈ Finset.univ, (ω t : ℝ) ≤
        (1 - 3 / 4) * ((p : ℝ) * #(Finset.univ : Finset E))} := fun ω hω ↦ by
      simp only [B₁, Set.mem_ofPred_eq] at hω ⊢; linarith
    have hch := chernoff_lower_sq_pi_bernoulli p (Finset.univ : Finset E)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have hexp_le : Real.exp (-(3 / 4 : ℝ) ^ 2 * ((p : ℝ) * #(Finset.univ : Finset E)) / 2) ≤
        Real.exp (-2 : ℝ) := by rw [hmean]; exact Real.exp_le_exp.mpr (by linarith)
    exact (((measureReal_mono hsub).trans hch).trans hexp_le).trans_lt exp_neg_two_lt_quarter
  let M_n : ℝ := (2 : ℝ) ^ (n + 6)
  let 𝒰 : Finset (Finset (Fin (2 ^ n))) :=
    Finset.univ.filter fun U ↦ (#U) ^ k * 2 ^ (fn - n) < 2 ^ (n * k)
  let T_U : Finset (Fin (2 ^ n)) → Finset E :=
    fun U ↦ Finset.univ.filter fun t : E ↦ ∀ j : Fin k, t j ∈ U
  let B₂ : Set (E → ℕ) := ⋃ U ∈ 𝒰, {ω : E → ℕ | M_n < ∑ t ∈ T_U U, (ω t : ℝ)}
  have hU_bound :
      ∀ U ∈ 𝒰, μ.real {ω : E → ℕ | M_n < ∑ t ∈ T_U U, (ω t : ℝ)} ≤ (2 : ℝ) ^ (-M_n) := by
    intro U hU
    by_cases hTU : (T_U U).Nonempty
    · set μ_U : ℝ := (p : ℝ) * #(T_U U)
      have hμU_pos : 0 < μ_U := mul_pos hp0 (by exact_mod_cast hTU.card_pos)
      have hcard_TU : #(T_U U) ≤ (#U) ^ k := by
        let ψ_inj : {t : E // t ∈ T_U U} → (Fin k → {v : Fin (2 ^ n) // v ∈ U}) :=
          fun t j ↦ ⟨t.1 j, (Finset.mem_filter.mp t.2).2 j⟩
        simpa [Fintype.card_coe, Fintype.card_fun] using Fintype.card_le_of_injective ψ_inj
          (fun a b hab ↦ Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun hab j)))
      have hμU_le : μ_U ≤ (2 : ℝ) ^ (n + 3) := by
        have h1 : (#(T_U U) : ℝ) * (2 : ℝ) ^ (fn - n) ≤ (2 : ℝ) ^ (n * k) := by
          exact_mod_cast (Nat.mul_le_mul_right _ hcard_TU).trans (Finset.mem_filter.mp hU).2.le
        have hmul := mul_le_mul_of_nonneg_left h1 hp0.le
        have hp_id : (p : ℝ) * (2 : ℝ) ^ (n * k) = (2 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (fn - n) := by
          change p_val * (2 : ℝ) ^ (n * k) = _; dsimp [p_val]
          rw [← Real.rpow_natCast (2 : ℝ) (n * k), ← Real.rpow_add (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) (n + 3), ← Real.rpow_natCast (2 : ℝ) (fn - n),
            ← Real.rpow_add (by norm_num)]
          congr 1; rw [Nat.cast_sub hge]; push_cast; ring
        rw [← mul_assoc, hp_id] at hmul
        exact le_of_mul_le_mul_right hmul (by positivity)
      have h6_le : 6 ≤ M_n / μ_U := by
        rw [le_div_iff₀ hμU_pos]
        have : M_n = 8 * (2 : ℝ) ^ (n + 3) := by dsimp [M_n]; ring
        linarith
      have hsub_ev : {ω : E → ℕ | M_n < ∑ t ∈ T_U U, (ω t : ℝ)} ⊆
          {ω : E → ℕ | (M_n / μ_U) * ((p : ℝ) * #(T_U U)) ≤ ∑ t ∈ T_U U, (ω t : ℝ)} :=
        fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [div_mul_cancel₀ _ hμU_pos.ne']; linarith
      have hch := chernoff_upper_six_pi_bernoulli p (T_U U) h6_le
      rw [show -(M_n / μ_U) * ((p : ℝ) * #(T_U U)) = -M_n by
        linarith [div_mul_cancel₀ M_n hμU_pos.ne']] at hch
      exact (measureReal_mono hsub_ev).trans hch
    · rw [Finset.not_nonempty_iff_eq_empty] at hTU
      have hempty : {ω : E → ℕ | M_n < ∑ t ∈ T_U U, (ω t : ℝ)} = ∅ := by
        ext ω; simp [hTU, not_lt_of_ge (by positivity : (0 : ℝ) ≤ M_n)]
      rw [hempty, measureReal_empty]; positivity
  have hB₂_prob : μ.real B₂ ≤ 1 / 4 := by
    have hunion := measureReal_biUnion_finset_le (μ := μ) 𝒰
      (fun U ↦ {ω : E → ℕ | M_n < ∑ t ∈ T_U U, (ω t : ℝ)})
    have hsum_le : (∑ U ∈ 𝒰, μ.real {ω : E → ℕ | M_n < ∑ t ∈ T_U U, (ω t : ℝ)}) ≤
        (#𝒰 : ℝ) * (2 : ℝ) ^ (-M_n) := by
      calc ∑ U ∈ 𝒰, μ.real {ω : E → ℕ | M_n < ∑ t ∈ T_U U, (ω t : ℝ)}
          ≤ ∑ _U ∈ 𝒰, (2 : ℝ) ^ (-M_n) := Finset.sum_le_sum hU_bound
        _ = (#𝒰 : ℝ) * (2 : ℝ) ^ (-M_n) := by simp
    have hcard_𝒰 : (#𝒰 : ℝ) ≤ (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) := by
      have h1 : #𝒰 ≤ #(Finset.univ : Finset (Finset (Fin (2 ^ n)))) :=
        Finset.card_le_card (Finset.subset_univ 𝒰)
      rw [Real.rpow_natCast]
      exact_mod_cast (by simpa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using h1 :
        #𝒰 ≤ 2 ^ (2 ^ n))
    refine (hunion.trans hsum_le).trans
      ((mul_le_mul_of_nonneg_right hcard_𝒰 (by positivity)).trans ?_)
    have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hexp_le : ((2 ^ n : ℕ) : ℝ) + (-M_n) ≤ -2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; have : M_n = 64 * (2 : ℝ) ^ n := by dsimp [M_n]; ring
      linarith
    calc (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-M_n)
        = (2 : ℝ) ^ (((2 ^ n : ℕ) : ℝ) + (-M_n)) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 1 / 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
  have hbad_lt : μ.real (A₀ᶜ ∪ B₁ ∪ B₂) < 1 := by
    linarith [measureReal_union_le (μ := μ) (A₀ᶜ ∪ B₁) B₂, measureReal_union_le (μ := μ) A₀ᶜ B₁]
  have hexists : ∃ ω : E → ℕ, ω ∉ A₀ᶜ ∪ B₁ ∪ B₂ := by
    by_contra hnone; push Not at hnone
    rw [Set.eq_univ_iff_forall.mpr hnone, measureReal_def, measure_univ, ENNReal.toReal_one]
      at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨ω, hω⟩ := hexists
  have hω_A₀ : ω ∈ A₀ := by by_contra hnot; exact hω (Or.inl (Or.inl hnot))
  have hω_B₁ : ω ∉ B₁ := fun h ↦ hω (Or.inl (Or.inr h))
  have hω_B₂ : ω ∉ B₂ := fun h ↦ hω (Or.inr h)
  let S_edges : Finset E := Finset.univ.filter fun t ↦ ω t = 1
  have hω_ind : ∀ t : E, (ω t : ℝ) = if ω t = 1 then 1 else 0 := fun t ↦ by
    rcases hω_A₀ t with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcard_S : 2 ^ fn ≤ #S_edges := by
    simp only [B₁, Set.mem_ofPred_eq, not_lt] at hω_B₁
    simp_rw [hω_ind] at hω_B₁
    rw [← Finset.sum_filter (p := fun t : E ↦ ω t = 1)] at hω_B₁
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hω_B₁
    exact_mod_cast hω_B₁
  let emb : Fin (2 ^ fn) ↪ {t : E // t ∈ S_edges} :=
    (Fin.castLEEmb hcard_S).trans (Finset.equivFin S_edges).symm.toEmbedding
  refine ⟨fun e ↦ (emb e).1, fun U hU ↦ ?_⟩
  have hnot : ¬ M_n < ∑ t ∈ T_U U, (ω t : ℝ) := fun hlt ↦
    hω_B₂ (Set.mem_iUnion₂.mpr ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩, hlt⟩)
  push Not at hnot
  have hsum_nat : #(S_edges ∩ T_U U) ≤ 2 ^ (n + 6) := by
    have hfilt : S_edges ∩ T_U U = (T_U U).filter (fun t ↦ ω t = 1) := by
      ext t; simp [S_edges, T_U, and_comm]
    simp_rw [hω_ind] at hnot
    rw [← Finset.sum_filter (p := fun t : E ↦ ω t = 1), ← hfilt] at hnot
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, M_n] at hnot
    exact_mod_cast hnot
  refine le_trans ?_ hsum_nat
  refine Finset.card_le_card_of_injOn (fun e : Fin (2 ^ fn) ↦ (emb e).1)
    (fun e he ↦ Finset.mem_inter.mpr ⟨(emb e).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩)
    fun a _ b _ hab ↦ emb.injective (Subtype.ext hab)

/-- Combinatorial core of unbounded-advice extraction: for all `n, fn, hn` with `n ≤ fn`, there
exists a `2 ^ hn`-tuple hypergraph `G` on `Fin (2 ^ n)` with `2 ^ fn` edges such that every subset
`U` of size `< 2 ^ (n - (fn - n) / 2 ^ hn)` spans at most `2 ^ (n + 6)` edges. -/
theorem exists_good_tupleGraph (n fn hn : ℕ) (hge : n ≤ fn) :
    ∃ G : Fin (2 ^ fn) → Fin (2 ^ hn) → Fin (2 ^ n),
      ∀ U : Finset (Fin (2 ^ n)),
        (#U) ^ (2 ^ hn) * 2 ^ (fn - n) < 2 ^ (n * 2 ^ hn) →
        tupleEdgeCount G U ≤ 2 ^ (n + 6) := by
  by_cases hdense : n * 2 ^ hn ≤ fn + 3
  · exact exists_good_tupleGraph_dense n fn hn hge hdense
  · exact exists_good_tupleGraph_sparse n fn hn hge (Nat.lt_of_not_ge hdense)

end TupleHypergraphs

section ComputableGraphSearch

private def decodeCoord (n hn code e j : ℕ) : ℕ :=
  (code / (2 ^ n) ^ (e * 2 ^ hn + j)) % 2 ^ n

private def maskMem (mask v : ℕ) : Bool := decide ((mask / 2 ^ v) % 2 = 1)

private def isGoodCode (p : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  let n := p.1.1; let fn := p.1.2; let hn := p.2.1; let code := p.2.2
  let numMasks := 2 ^ (2 ^ n)
  let goodMasks := ((List.range numMasks).filter fun mask ↦
    let uCard := ((List.range (2 ^ n)).filter (maskMem mask)).length
    let edgesInU := ((List.range (2 ^ fn)).filter fun e ↦
      decide ((((List.range (2 ^ hn)).filter fun j ↦
        maskMem mask (decodeCoord n hn code e j)).length) = 2 ^ hn)).length
    decide (¬ (uCard ^ (2 ^ hn) * 2 ^ (fn - n) < 2 ^ (n * 2 ^ hn)) ∨
      edgesInU ≤ 2 ^ (n + 6))).length
  decide (goodMasks = numMasks)

private lemma primrec_isGoodCode : Primrec isGoodCode := by
  let P4 := (ℕ × ℕ) × (ℕ × ℕ)
  have hpN : Primrec (fun p : P4 ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have hpFn : Primrec (fun p : P4 ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hpHn : Primrec (fun p : P4 ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hpCode : Primrec (fun p : P4 ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have hpow2 : ∀ {α : Type} [Primcodable α] {g : α → ℕ}, Primrec g → Primrec (fun a ↦ 2 ^ g a) :=
    fun hg ↦ primrec_pow.comp (Primrec.const (2 : ℕ)) hg
  have hmaskMem : Primrec₂ maskMem :=
    (Primrec.eq.comp (Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fst (hpow2 Primrec.snd)) (Primrec.const (2 : ℕ)))
      (Primrec.const (1 : ℕ))).decide.to₂
  let Q := ((P4 × ℕ) × ℕ) × ℕ
  have hqP4 : Primrec (fun q : Q ↦ q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst : Primrec (fun q : Q ↦ q.1)))
  have hdec : Primrec (fun q : Q ↦
      decodeCoord q.1.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2 q.2) := by
    have he_q : Primrec (fun q : Q ↦ q.1.2) := Primrec.snd.comp Primrec.fst
    have hexp := Primrec.nat_add.comp
      (Primrec.nat_mul.comp he_q (hpow2 (hpHn.comp hqP4))) Primrec.snd
    exact Primrec.nat_mod.comp
      (Primrec.nat_div.comp (hpCode.comp hqP4) (primrec_pow.comp (hpow2 (hpN.comp hqP4)) hexp))
      (hpow2 (hpN.comp hqP4))
  have hqMask : Primrec (fun q : Q ↦ q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst : Primrec (fun q : Q ↦ q.1)))
  have hallCoords : Primrec₂ (fun (pm : P4 × ℕ) (e : ℕ) ↦
      decide ((((List.range (2 ^ pm.1.2.1)).filter fun j ↦
        maskMem pm.2 (decodeCoord pm.1.1.1 pm.1.2.1 pm.1.2.2 e j)).length) = 2 ^ pm.1.2.1)) := by
    have hhn_r : Primrec (fun r : (P4 × ℕ) × ℕ ↦ 2 ^ r.1.1.2.1) :=
      hpow2 (hpHn.comp (Primrec.fst.comp Primrec.fst))
    exact (Primrec.eq.comp (primrec_countLt hhn_r (hmaskMem.comp hqMask hdec).to₂)
      hhn_r).decide.to₂
  have hpFst : Primrec (fun pm : P4 × ℕ ↦ pm.1) := Primrec.fst
  have hedgesInU := primrec_countLt (hpow2 (hpFn.comp hpFst)) hallCoords
  have huCard := primrec_countLt (hpow2 (hpN.comp hpFst))
    (hmaskMem.comp (Primrec.snd.comp
      (Primrec.fst : Primrec (fun x : (P4 × ℕ) × ℕ ↦ x.1))) Primrec.snd).to₂
  have hmaskOk : Primrec₂ (fun (p : P4) (mask : ℕ) ↦
      let pm := (p, mask)
      decide (¬ ((((List.range (2 ^ pm.1.1.1)).filter (maskMem pm.2)).length) ^ (2 ^ pm.1.2.1) *
          2 ^ (pm.1.1.2 - pm.1.1.1) < 2 ^ (pm.1.1.1 * 2 ^ pm.1.2.1)) ∨
        ((List.range (2 ^ pm.1.1.2)).filter fun e ↦
          decide ((((List.range (2 ^ pm.1.2.1)).filter fun j ↦
            maskMem pm.2 (decodeCoord pm.1.1.1 pm.1.2.1 pm.1.2.2 e j)).length) =
              2 ^ pm.1.2.1)).length ≤ 2 ^ (pm.1.1.1 + 6))) := by
    have hlhs := Primrec.nat_mul.comp (primrec_pow.comp huCard (hpow2 (hpHn.comp hpFst)))
      (hpow2 (Primrec.nat_sub.comp (hpFn.comp hpFst) (hpN.comp hpFst)))
    have hrhs := hpow2 (Primrec.nat_mul.comp (hpN.comp hpFst) (hpow2 (hpHn.comp hpFst)))
    exact ((Primrec.nat_lt.comp hlhs hrhs).not.or (Primrec.nat_le.comp hedgesInU
      (hpow2 (Primrec.nat_add.comp (hpN.comp hpFst) (Primrec.const (6 : ℕ)))))).decide.to₂
  exact (Primrec.eq.comp (primrec_countLt (hpow2 (hpow2 hpN)) hmaskOk)
    (hpow2 (hpow2 hpN))).decide.of_eq fun _ ↦ rfl

private lemma isGoodCode_spec (n fn hn code : ℕ) :
    isGoodCode ((n, fn), (hn, code)) = true ↔
      ∀ U : Finset (Fin (2 ^ n)),
        (#U) ^ (2 ^ hn) * 2 ^ (fn - n) < 2 ^ (n * 2 ^ hn) →
        tupleEdgeCount (fun (e : Fin (2 ^ fn)) (j : Fin (2 ^ hn)) ↦
          (⟨decodeCoord n hn code e.1 j.1, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n))) U ≤
            2 ^ (n + 6) := by
  classical
  let G : Fin (2 ^ fn) → Fin (2 ^ hn) → Fin (2 ^ n) :=
    fun e j ↦ ⟨decodeCoord n hn code e.1 j.1, Nat.mod_lt _ (by positivity)⟩
  let UOfMask (mask : ℕ) : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter fun v : Fin (2 ^ n) ↦ maskMem mask v.1 = true
  have huCard_eq : ∀ mask : ℕ,
      ((List.range (2 ^ n)).filter (maskMem mask)).length = #(UOfMask mask) := fun mask ↦ by
    rw [filter_range_length_eq_card]
    exact Finset.card_bij (fun m hm ↦ ⟨m, Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩)
      (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext_iff.mp h) fun v hv ↦
        ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have hedges_eq : ∀ mask : ℕ,
      ((List.range (2 ^ fn)).filter fun e ↦
        decide ((((List.range (2 ^ hn)).filter fun j ↦
          maskMem mask (decodeCoord n hn code e j)).length) = 2 ^ hn)).length =
        tupleEdgeCount G (UOfMask mask) := fun mask ↦ by
    rw [filter_range_length_eq_card, tupleEdgeCount_def]
    have hinner : ∀ e : Fin (2 ^ fn),
        (decide ((((List.range (2 ^ hn)).filter fun j ↦
          maskMem mask (decodeCoord n hn code e.1 j)).length) = 2 ^ hn) = true) ↔
          ∀ j : Fin (2 ^ hn), G e j ∈ UOfMask mask := fun e ↦ by
      rw [decide_eq_true_iff, filter_range_length_eq_iff]
      exact ⟨fun h j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j.1 j.2⟩,
        fun h j hj ↦ (Finset.mem_filter.mp (h ⟨j, hj⟩)).2⟩
    exact Finset.card_bij (fun e he ↦ ⟨e, Finset.mem_range.mp (Finset.mem_filter.mp he).1⟩)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hinner ⟨e, Finset.mem_range.mp (Finset.mem_filter.mp he).1⟩).mp
          (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext_iff.mp h) fun e he ↦
        ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.2,
          (hinner e).mpr (Finset.mem_filter.mp he).2⟩, rfl⟩
  dsimp only [isGoodCode]
  rw [decide_eq_true_iff, filter_range_length_eq_iff]
  refine ⟨fun hall U hU ↦ ?_, fun hall mask _ ↦ ?_⟩
  · obtain ⟨mask, hmask_lt, hmask_dig⟩ := exists_nat_code_digits 2 (by norm_num) (2 ^ n)
      (fun v : Fin (2 ^ n) ↦ if v ∈ U then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    have hU_eq : UOfMask mask = U := by
      ext v
      simp only [UOfMask, Finset.mem_filter, Finset.mem_univ, true_and, maskMem,
        decide_eq_true_iff, hmask_dig v]
      split_ifs with hv <;> simp [hv]
    have hm := hall mask hmask_lt
    rw [decide_eq_true_iff, huCard_eq, hedges_eq, hU_eq] at hm
    exact hm.resolve_left (not_not.mpr hU)
  · rw [decide_eq_true_iff, huCard_eq, hedges_eq]
    exact if hlt : #(UOfMask mask) ^ (2 ^ hn) * 2 ^ (fn - n) < 2 ^ (n * 2 ^ hn) then
      Or.inr (hall (UOfMask mask) hlt) else Or.inl hlt

private lemma exists_isGoodCode (n fn hn : ℕ) (hge : n ≤ fn) :
    ∃ code : ℕ, isGoodCode ((n, fn), (hn, code)) = true := by
  obtain ⟨G, hG⟩ := exists_good_tupleGraph n fn hn hge
  let g : Fin (2 ^ fn * 2 ^ hn) → Fin (2 ^ n) :=
    fun idx ↦ G ⟨idx.1 / 2 ^ hn, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩
      ⟨idx.1 % 2 ^ hn, Nat.mod_lt _ (by positivity)⟩
  obtain ⟨code, _, hdig⟩ := exists_nat_code_digits (2 ^ n)
    (Nat.one_le_pow n 2 (by norm_num)) (2 ^ fn * 2 ^ hn) g
  refine ⟨code, (isGoodCode_spec n fn hn code).mpr ?_⟩
  have heq : (fun (e : Fin (2 ^ fn)) (j : Fin (2 ^ hn)) ↦
      (⟨decodeCoord n hn code e.1 j.1, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n))) = G := by
    funext e j; ext
    have hlt : e.1 * 2 ^ hn + j.1 < 2 ^ fn * 2 ^ hn :=
      calc e.1 * 2 ^ hn + j.1 < e.1 * 2 ^ hn + 2 ^ hn := Nat.add_lt_add_left j.2 _
        _ = (e.1 + 1) * 2 ^ hn := by ring
        _ ≤ 2 ^ fn * 2 ^ hn := Nat.mul_le_mul_right _ e.2
    have hd := hdig ⟨e.1 * 2 ^ hn + j.1, hlt⟩
    dsimp only [decodeCoord, g] at hd ⊢; rw [hd]
    have hdiv : (e.1 * 2 ^ hn + j.1) / 2 ^ hn = e.1 := by
      rw [mul_comm e.1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (e.1 * 2 ^ hn + j.1) % 2 ^ hn = j.1 := by
      rw [mul_comm e.1, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    simp [hdiv, hmod]
  rwa [heq]

/-- Effective sequence version of `exists_good_tupleGraph`: for computable `f, h : ℕ → ℕ` with
`n ≤ f n`, there exists a computable coordinate map `coord : ℕ → ℕ → ℕ → ℕ` defining a sequence of
`2 ^ (h n)`-tuple hypergraphs on `Fin (2 ^ n)` with `2 ^ (f n)` edges whose induced edge counts
satisfy `e(U) ≤ 2 ^ (n + 6)` on all subsets `U` below the advice threshold. -/
theorem exists_computable_good_tupleGraph {f h : ℕ → ℕ}
    (hf : Computable f) (hh : Computable h) (hge : ∀ n, n ≤ f n) :
    ∃ coord : ℕ → ℕ → ℕ → ℕ,
      Computable (fun q : (ℕ × ℕ) × ℕ ↦ coord q.1.1 q.1.2 q.2) ∧
      ∃ hlt : ∀ n e j, coord n e j < 2 ^ n,
        ∀ (n : ℕ) (U : Finset (Fin (2 ^ n))),
          (#U) ^ (2 ^ h n) * 2 ^ (f n - n) < 2 ^ (n * 2 ^ h n) →
          tupleEdgeCount (fun (e : Fin (2 ^ f n)) (j : Fin (2 ^ h n)) ↦
            ⟨coord n e.1 j.1, hlt n e.1 j.1⟩) U ≤ 2 ^ (n + 6) := by
  have hgood_comp : Computable₂ (fun (n : ℕ) (code : ℕ) ↦ isGoodCode ((n, f n), (h n, code))) :=
    (primrec_isGoodCode.to_comp.comp
      ((Computable.fst.pair (hf.comp Computable.fst)).pair
        ((hh.comp Computable.fst).pair Computable.snd))).to₂
  have hex_code : ∀ n : ℕ, ∃ code : ℕ, isGoodCode ((n, f n), (h n, code)) = true :=
    fun n ↦ exists_isGoodCode n (f n) (h n) (hge n)
  let goodCode : ℕ → ℕ := fun n ↦ Nat.find (hex_code n)
  have hcode_comp : Computable goodCode := computable_find hgood_comp hex_code
  let coord : ℕ → ℕ → ℕ → ℕ := fun n e j ↦ decodeCoord n (h n) (goodCode n) e j
  have hcoord_comp : Computable (fun q : (ℕ × ℕ) × ℕ ↦ coord q.1.1 q.1.2 q.2) := by
    have hn_q : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := Computable.fst.comp Computable.fst
    have he_q : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := Computable.snd.comp Computable.fst
    have h2hn_q := primrec_pow.to_comp.comp (Computable.const 2) (hh.comp hn_q)
    have h2n_q := primrec_pow.to_comp.comp (Computable.const 2) hn_q
    have hexp_q := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp he_q h2hn_q) Computable.snd
    exact Primrec.nat_mod.to_comp.comp
      (Primrec.nat_div.to_comp.comp (hcode_comp.comp hn_q) (primrec_pow.to_comp.comp h2n_q hexp_q))
      h2n_q
  refine ⟨coord, hcoord_comp, fun n _ _ ↦ Nat.mod_lt _ (by positivity), fun n U hU ↦ ?_⟩
  exact (isGoodCode_spec n (f n) (h n) (goodCode n)).mp (Nat.find_spec (hex_code n)) U hU

end ComputableGraphSearch

end Papers.arxiv_1806_05936

end
