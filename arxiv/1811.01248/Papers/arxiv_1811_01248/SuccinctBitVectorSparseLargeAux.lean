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

public import Papers.arxiv_1811_01248.SuccinctBitVectorMphfQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Popcount Sparse Regime Data Structure and Space Bound (Lemma 2)

This module constructs the combinatorial data structure and proves the sharp entropy-plus-overhead
bit bound for the large-popcount sparse regime (`denseThresholdL ≤ Nat.log 2 (popcount f)` and
`popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n`) of Lemma 2 (`lemma:rrr`, `main.tex:171-174`)
in Dmitry Kosolobov & Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main definitions

* `Papers.arxiv_1811_01248.unaryMonotone`: unary encoding of a weakly increasing sequence in
  `[0, M)` occupying `vals.length + M` bits.
* `Papers.arxiv_1811_01248.SparseLargeData`: full bucket-split, unary-top, low-bit, directory,
  and concatenated multi-table MPHF structure for a large-popcount sparse bitvector.

## Main results

* `Papers.arxiv_1811_01248.sparseLarge_entropy_surplus`: exact bucket-collision entropy surplus
  `log₂ C(M, m') + m · q ≤ log₂ C(n, m) - 17 · d · log₂(L + 2) + d + 1`.
* `Papers.arxiv_1811_01248.exists_sparseLargeData`: existence of a valid `SparseLargeData` with
  all lookup invariants and space bounded by
  `log₂ C(n, m) + 6·10⁸ · m · (log₂(L + 4))² / √(L + 4) + 10·C₀` (with helper `pairwise_filter`).
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## Unary encoding of weakly increasing sequences -/

private theorem flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.flatten_cons, ih]

theorem take_range_of_le {m n : ℕ} (h : m ≤ n) : (List.range n).take m = List.range m := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  simp

private theorem sum_range_eq_zero_of_le {M a : ℕ} (ha : M ≤ a) :
    ((List.range M).map fun v => if a == v then 1 else 0).sum = 0 := by
  apply List.sum_eq_zero; intro y hy
  rw [List.mem_map] at hy; obtain ⟨v, hv, rfl⟩ := hy
  rw [List.mem_range] at hv; simp [show (a == v) = false by simp; omega]

private theorem sum_range_eq_one {M a : ℕ} (ha : a < M) :
    ((List.range M).map fun v => if a == v then 1 else 0).sum = 1 := by
  induction M with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hak : a = k
    · subst hak; rw [sum_range_eq_zero_of_le le_rfl]; simp
    · rw [ih (by omega)]; simp [show (a == k) = false by simp; omega]

/-- Unary encoding of a weakly increasing sequence `vals` in `[0, M)`: for each `v ∈ [0, M)`,
emit `vals.count v` copies of `true` followed by one `false` separator. -/
@[expose] def unaryMonotone (M : ℕ) (vals : List ℕ) : List Bool :=
  (List.range M).flatMap fun v => List.replicate (vals.count v) true ++ [false]

theorem length_unaryMonotone {M : ℕ} {vals : List ℕ} (hvals : ∀ x ∈ vals, x < M) :
    (unaryMonotone M vals).length = vals.length + M := by
  unfold unaryMonotone
  rw [List.length_flatMap]
  have hmap : ((List.range M).map fun v => (List.replicate (vals.count v) true ++ [false]).length) =
      (List.range M).map fun v => vals.count v + 1 := by
    apply List.map_congr_left; intro v _; simp
  rw [hmap]
  have hsum_add : ∀ l : List ℕ, (l.map fun v => vals.count v + 1).sum =
      (l.map fun v => vals.count v).sum + l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  rw [hsum_add, List.length_range]
  have hcnt : ((List.range M).map fun v => vals.count v).sum = vals.length := by
    clear hmap hsum_add
    induction vals with
    | nil => simp
    | cons a t ih =>
      have ha : a < M := hvals a (by simp)
      have ht : ∀ x ∈ t, x < M := fun x hx => hvals x (by simp [hx])
      have hsplit : ((List.range M).map fun v => (a :: t).count v).sum =
          ((List.range M).map fun v => (if a == v then 1 else 0) + t.count v).sum := by
        congr 1; apply List.map_congr_left; intro v _
        rw [List.count_cons]; split_ifs <;> omega
      rw [hsplit]
      have hadd : ∀ l : List ℕ, (l.map fun v => (if a == v then 1 else 0) + t.count v).sum =
          (l.map fun v => if a == v then 1 else 0).sum + (l.map fun v => t.count v).sum := by
        intro l; induction l with
        | nil => simp
        | cons x l ih' => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, ih']; omega
      rw [hadd, ih ht, sum_range_eq_one ha]; simp; omega
  rw [hcnt]

theorem count_unaryMonotone {M : ℕ} {vals : List ℕ} (hvals : ∀ x ∈ vals, x < M) :
    (unaryMonotone M vals).count true = vals.length := by
  unfold unaryMonotone
  rw [flatMap_eq_flatten_map, count_flatten_eq_sum, List.map_map]
  have h1 : ((List.range M).map
      ((fun l => l.count true) ∘ fun v => List.replicate (vals.count v) true ++ [false])).sum =
      ((List.range M).map fun v => vals.count v).sum := by
    congr 1; apply List.map_congr_left; intro v _
    simp [Function.comp_apply, List.count_append]
  rw [h1]
  have hlen := length_unaryMonotone hvals
  unfold unaryMonotone at hlen
  rw [List.length_flatMap] at hlen
  have hmap : ((List.range M).map fun v => (List.replicate (vals.count v) true ++ [false]).length) =
      (List.range M).map fun v => vals.count v + 1 := by
    apply List.map_congr_left; intro v _; simp
  rw [hmap] at hlen
  have hsum_add : ∀ l : List ℕ, (l.map fun v => vals.count v + 1).sum =
      (l.map fun v => vals.count v).sum + l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  rw [hsum_add, List.length_range] at hlen
  omega

private theorem count_lt_sum_range (vals : List ℕ) (v : ℕ) :
    ((List.range v).map fun t => vals.count t).sum = (vals.filter (· < v)).length := by
  induction vals with
  | nil => simp
  | cons a t ih =>
    have hsplit : ((List.range v).map fun x => (a :: t).count x).sum =
        ((List.range v).map fun x => (if a == x then 1 else 0) + t.count x).sum := by
      congr 1; apply List.map_congr_left; intro x _
      rw [List.count_cons]; split_ifs <;> omega
    have hadd : ∀ l : List ℕ, (l.map fun x => (if a == x then 1 else 0) + t.count x).sum =
        (l.map fun x => if a == x then 1 else 0).sum + (l.map fun x => t.count x).sum := by
      intro l; induction l with
      | nil => simp
      | cons x l ih' => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, ih']; omega
    rw [hsplit, hadd, ih, List.filter_cons]
    by_cases hav : a < v
    · rw [sum_range_eq_one hav]; simp [hav]; omega
    · rw [sum_range_eq_zero_of_le (by omega)]; simp [hav]

private theorem sorted_lt_count_le {vals : List ℕ} (hsort : vals.Pairwise (· ≤ ·))
    {δ : ℕ} (hδ : δ < vals.length) :
    (vals.filter (· < vals[δ]'hδ)).length ≤ δ ∧
      δ < (vals.filter (· < vals[δ]'hδ)).length + vals.count (vals[δ]'hδ) := by
  set v := vals[δ]'hδ
  have hsplit : vals = vals.take δ ++ v :: vals.drop (δ + 1) := by
    have h1 := List.take_append_getElem hδ
    have h2 := List.take_append_drop (δ + 1) vals
    rw [← h1, List.append_assoc, List.singleton_append] at h2; exact h2.symm
  have hpw_le : ∀ j (hj : j < vals.length), δ ≤ j → v ≤ vals[j]'hj := by
    intro j hj hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort δ j hδ hj hlt
  have hpw_ge : ∀ j (hj : j < vals.length), j < δ → vals[j]'hj ≤ v := by
    intro j hj hlt
    exact List.pairwise_iff_getElem.mp hsort j δ hj hδ hlt
  have hdrop_no_lt : (vals.drop (δ + 1)).filter (· < v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]
    have hle := hpw_le (δ + 1 + j) (by simp at hj; omega) (by omega)
    simp; omega
  have hfilt_eq : vals.filter (· < v) = (vals.take δ).filter (· < v) := by
    have hf := congrArg (List.filter (· < v)) hsplit
    rw [List.filter_append, List.filter_cons, hdrop_no_lt] at hf
    simpa using hf
  have hle_δ : (vals.filter (· < v)).length ≤ δ := by
    rw [hfilt_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  have htake_eq : ((vals.take δ).filter (· < v)).length + (vals.take δ).count v = δ := by
    have hsub : ∀ x ∈ vals.take δ, x < v ∨ x = v := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      have hlen_tk : (vals.take δ).length = δ := by simp; omega
      have hle := hpw_ge j (by omega) (by omega)
      omega
    have hpart : ∀ l : List ℕ, (∀ x ∈ l, x < v ∨ x = v) →
        (l.filter (· < v)).length + l.count v = l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.filter_cons, List.count_cons, List.length_cons]
        have ha := hl a (by simp)
        have ih' := ih (fun x hx => hl x (by simp [hx]))
        rcases ha with hlt | heq
        · simp [hlt, show (a == v) = false by simp; omega]; omega
        · simp [heq]; omega
    have hlen_tk : (vals.take δ).length = δ := by simp; omega
    rw [hpart _ hsub, hlen_tk]
  have hcnt_ge : (vals.take δ).count v + 1 ≤ vals.count v := by
    have hc := congrArg (List.count v) hsplit
    rw [List.count_append, List.count_cons] at hc; simp at hc; omega
  rw [hfilt_eq]; omega

theorem unaryMonotone_spec {M : ℕ} {vals : List ℕ} (hvals : ∀ x ∈ vals, x < M)
    (hsort : vals.Pairwise (· ≤ ·)) {δ : ℕ} (hδ : δ < vals.length) :
    let pos := δ + vals[δ]'hδ
    ∃ hpos : pos < (unaryMonotone M vals).length,
      (unaryMonotone M vals)[pos]'hpos = true ∧
      ((unaryMonotone M vals).take pos).count true = δ := by
  set v := vals[δ]'hδ
  have hv : v < M := hvals v (List.getElem_mem hδ)
  have hpos_lt : δ + v < (unaryMonotone M vals).length := by
    rw [length_unaryMonotone hvals]; omega
  let chunks : List (List Bool) :=
    (List.range M).map fun t => List.replicate (vals.count t) true ++ [false]
  have hum : unaryMonotone M vals = chunks.flatten := by
    unfold unaryMonotone; exact flatMap_eq_flatten_map _ _
  set before := (vals.filter (· < v)).length
  have hbefore_sum : ((List.range v).map fun t => vals.count t).sum = before :=
    count_lt_sum_range vals v
  obtain ⟨hb_le, hδ_lt⟩ := sorted_lt_count_le hsort hδ
  change before ≤ δ at hb_le
  change δ < before + vals.count v at hδ_lt
  set loc := δ - before
  have hloc_lt : loc < vals.count v := by omega
  have hpre_len : ((chunks.take v).map List.length).sum = before + v := by
    have htk : chunks.take v =
        (List.range v).map fun t => List.replicate (vals.count t) true ++ [false] := by
      dsimp only [chunks]; rw [← List.map_take, take_range_of_le hv.le]
    rw [htk, List.map_map]
    have h1 : ((List.range v).map
        (List.length ∘ fun t => List.replicate (vals.count t) true ++ [false])) =
        (List.range v).map fun t => vals.count t + 1 := by
      apply List.map_congr_left; intro t _; simp [Function.comp_apply]
    rw [h1]
    have hsum_add : ∀ l : List ℕ, (l.map fun t => vals.count t + 1).sum =
        (l.map fun t => vals.count t).sum + l.length := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp [ih]; omega
    rw [hsum_add, hbefore_sum, List.length_range]
  have hidx_eq : ((chunks.take v).map List.length).sum + loc = δ + v := by
    rw [hpre_len]; omega
  have hchunk_v_len : (chunks[v]'(by simp [chunks, hv])).length = vals.count v + 1 := by
    simp [chunks]
  refine ⟨hpos_lt, ?_, ?_⟩
  · have hloc_chunk : loc < (chunks[v]'(by simp [chunks, hv])).length := by omega
    have hg := flatten_getElem_at chunks (t := v) (pos := loc) (by simp [chunks, hv]) hloc_chunk
      (by rw [hidx_eq, ← hum]; exact hpos_lt)
    have hval : (chunks[v]'(by simp [chunks, hv]))[loc]'hloc_chunk = true := by
      simp only [chunks, List.getElem_map, List.getElem_range]
      rw [List.getElem_append_left (by simp [hloc_lt]), List.getElem_replicate]
    rw [hval] at hg
    have hsome : some ((unaryMonotone M vals)[δ + v]'hpos_lt) = some true := by
      rw [← List.getElem?_eq_getElem hpos_lt, hum, ← hidx_eq,
        List.getElem?_eq_getElem (by rw [hidx_eq, ← hum]; exact hpos_lt), hg]
    exact Option.some.inj hsome
  · have hloc_le : loc ≤ (chunks[v]'(by simp [chunks, hv])).length := by omega
    have htk := flatten_take_at chunks (t := v) (pos := loc) (by simp [chunks, hv]) hloc_le
    rw [hidx_eq, ← hum] at htk
    rw [htk, List.count_append, count_flatten_eq_sum]
    have hpre_cnt : ((chunks.take v).map fun l => l.count true).sum = before := by
      have htk' : chunks.take v =
          (List.range v).map fun t => List.replicate (vals.count t) true ++ [false] := by
        dsimp only [chunks]; rw [← List.map_take, take_range_of_le hv.le]
      rw [htk', List.map_map]
      have h1 : ((List.range v).map
          ((fun l => l.count true) ∘ fun t => List.replicate (vals.count t) true ++ [false])) =
          (List.range v).map fun t => vals.count t := by
        apply List.map_congr_left; intro t _
        simp [Function.comp_apply, List.count_append]
      rw [h1, hbefore_sum]
    have hloc_cnt : ((chunks[v]'(by simp [chunks, hv])).take loc).count true = loc := by
      simp only [chunks, List.getElem_map, List.getElem_range]
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left hloc_lt.le, List.count_replicate]; simp
    rw [hpre_cnt, hloc_cnt]; omega

/-! ## Bucket-collision entropy surplus and auxiliary binomial bounds -/

private theorem choose_eq_descFactorial_div (n k : ℕ) :
    (Nat.choose n k : ℝ) =
      (∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) / (Nat.factorial k : ℝ) := by
  have hnat : Nat.choose n k * Nat.factorial k = ∏ j ∈ Finset.range k, (n - j) := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range]
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [eq_div_iff hfac_pos.ne']
  have hR : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) =
      ((∏ j ∈ Finset.range k, (n - j) : ℕ) : ℝ) := by exact_mod_cast hnat
  rwa [Nat.cast_prod] at hR

private theorem factorial_eq_mul_prod_Ico {m' m : ℕ} (h : m' ≤ m) :
    Nat.factorial m = Nat.factorial m' * ∏ j ∈ Finset.Ico m' m, (j + 1) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.factorial_succ, ih, Finset.prod_Ico_succ_top hk]; ring

private theorem finset_prod_le_const {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (c : ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hac := hfc a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfc i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hac ih' hs0 (ha0.trans hac)

/-- Exact bucket-collision entropy surplus: splitting `m` ones across `M` buckets of width `2^q`
with `m'` nonempty buckets (`d = m - m'`) and `m · K · 2^q ≤ n ≤ M · 2^q < n + 2^q` yields
`log₂ C(M, m') + m · q ≤ log₂ C(n, m) - 17 · d · log₂(L + 2) + d + 1`. -/
theorem sparseLarge_entropy_surplus {n m m' L q M : ℕ}
    (hL : 2 ^ 26 ≤ L) (hm_pos : 1 ≤ m) (hm'_pos : 1 ≤ m') (hm'_le : m' ≤ m)
    (hK_le : m * (L + 2) ^ 17 * 2 ^ q ≤ n)
    (hn_le : n ≤ M * 2 ^ q) (hM_lt : M * 2 ^ q < n + 2 ^ q) :
    Real.logb 2 (Nat.choose M m' : ℝ) + (m : ℝ) * (q : ℝ) ≤
      Real.logb 2 (Nat.choose n m : ℝ) -
        17 * ((m - m' : ℕ) : ℝ) * Real.logb 2 ((L : ℝ) + 2) +
        ((m - m' : ℕ) : ℝ) + 1 := by
  set K := (L + 2) ^ 17
  set d := m - m'
  have hK_ge : 8 ≤ K := by
    have h1 : 2 ≤ L + 2 := by omega
    have h2 : 2 ^ 17 ≤ (L + 2) ^ 17 := Nat.pow_le_pow_left h1 17
    have h3 : 8 ≤ 2 ^ 17 := by norm_num
    exact h3.trans h2
  have h2q_pos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hM_ge : m * K ≤ M := by
    have : m * K * 2 ^ q ≤ M * 2 ^ q := hK_le.trans hn_le
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hm_le_M : m ≤ M := (Nat.le_mul_of_pos_right m (by omega : 0 < K)).trans hM_ge
  have hm'_le_M : m' ≤ M := hm'_le.trans hm_le_M
  have hm_le_n : m ≤ n := by
    have : m ≤ m * K * 2 ^ q :=
      (Nat.le_mul_of_pos_right m (by omega : 0 < K)).trans (Nat.le_mul_of_pos_right _ h2q_pos)
    exact this.trans hK_le
  have hn_ge_2m : 2 * m ≤ n := by
    have h1 : 2 * m ≤ m * K := by
      calc 2 * m = m * 2 := by ring
        _ ≤ m * K := Nat.mul_le_mul_left m (by omega)
    exact (h1.trans (Nat.le_mul_of_pos_right _ h2q_pos)).trans hK_le
  -- Prove multiplicative inequality `C(M, m') * (2^q)^m ≤ 2 * (2 / K)^d * C(n, m)`
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h2q_posR : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ q)
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hchM_pos : (0 : ℝ) < (Nat.choose M m' : ℝ) := by exact_mod_cast Nat.choose_pos hm'_le_M
  have hchN_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := by exact_mod_cast Nat.choose_pos hm_le_n
  have hfac_m_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hfac_m'_pos : (0 : ℝ) < (Nat.factorial m' : ℝ) := by exact_mod_cast Nat.factorial_pos m'
  -- Express `m! / m'!` as `∏ j ∈ Ico m' m, (j + 1)`
  have hfac_ratio : (Nat.factorial m : ℝ) / (Nat.factorial m' : ℝ) =
      ∏ j ∈ Finset.Ico m' m, ((j + 1 : ℕ) : ℝ) := by
    have hnat := factorial_eq_mul_prod_Ico hm'_le
    rw [div_eq_iff hfac_m'_pos.ne']
    have hR : (Nat.factorial m : ℝ) =
        (Nat.factorial m' : ℝ) * ∏ j ∈ Finset.Ico m' m, ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- Split `∏ j ∈ range m, (n - j)` into `range m'` and `Ico m' m`
  have hprod_split : (∏ j ∈ Finset.range m, ((n - j : ℕ) : ℝ)) =
      (∏ j ∈ Finset.range m', ((n - j : ℕ) : ℝ)) *
        (∏ j ∈ Finset.Ico m' m, ((n - j : ℕ) : ℝ)) := by
    have h1 : Finset.range m = Finset.range m' ∪ Finset.Ico m' m := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m') (Finset.Ico m' m) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [h1, Finset.prod_union hdisj]
  have hden1_pos : (0 : ℝ) < ∏ j ∈ Finset.range m', ((n - j : ℕ) : ℝ) :=
    Finset.prod_pos fun j hj => by
      have := Finset.mem_range.mp hj; exact_mod_cast (by omega : 0 < n - j)
  have hden2_pos : (0 : ℝ) < ∏ j ∈ Finset.Ico m' m, ((n - j : ℕ) : ℝ) :=
    Finset.prod_pos fun j hj => by
      have := Finset.mem_Ico.mp hj; exact_mod_cast (by omega : 0 < n - j)
  -- Bound first product: `∏_{j < m'} ((M - j) * 2^q) / (n - j) ≤ 2`
  have hP1 : (∏ j ∈ Finset.range m', (((M - j : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ))) /
      (∏ j ∈ Finset.range m', ((n - j : ℕ) : ℝ)) ≤ 2 := by
    rw [← Finset.prod_div_distrib]
    have hterm : ∀ j ∈ Finset.range m',
        (((M - j : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ)) / ((n - j : ℕ) : ℝ) ≤
          1 + 2 / ((m : ℝ) * (K : ℝ)) := by
      intro j hj
      have hj_lt : j < m' := Finset.mem_range.mp hj
      have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - j)
      have hnum_le : (M - j) * 2 ^ q ≤ (n - j) + 2 ^ q := by
        have h1 : M * 2 ^ q ≤ n + 2 ^ q := hM_lt.le
        have h2 : j ≤ j * 2 ^ q := Nat.le_mul_of_pos_right j h2q_pos
        rw [Nat.sub_mul]
        have : j * 2 ^ q ≤ M * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
        omega
      have hnumR : (((M - j : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ)) ≤
          ((n - j : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast hnum_le
      have hnj_ge : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * (n - j))
      have h2q_div : ((2 ^ q : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) ≤
          2 / ((m : ℝ) * (K : ℝ)) := by
        rw [div_le_div_iff₀ hnj_pos (mul_pos hm_posR hK_posR)]
        have hK_R : (m : ℝ) * (K : ℝ) * ((2 ^ q : ℕ) : ℝ) ≤ (n : ℝ) :=
          by exact_mod_cast hK_le
        linarith
      calc (((M - j : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ)) / ((n - j : ℕ) : ℝ)
          ≤ (((n - j : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ)) / ((n - j : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnumR hnj_pos.le
        _ = 1 + ((2 ^ q : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) := by
              rw [add_div, div_self hnj_pos.ne']
        _ ≤ 1 + 2 / ((m : ℝ) * (K : ℝ)) := by linarith
    have hprod_le : ∏ j ∈ Finset.range m',
        (((M - j : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ)) / ((n - j : ℕ) : ℝ) ≤
        (1 + 2 / ((m : ℝ) * (K : ℝ))) ^ m' := by
      have h := finset_prod_le_const (Finset.range m')
        (fun j => (((M - j : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ)) / ((n - j : ℕ) : ℝ))
        (1 + 2 / ((m : ℝ) * (K : ℝ)))
        (fun j _ => by positivity) hterm
      rwa [Finset.card_range] at h
    have hexp_bound : (1 + 2 / ((m : ℝ) * (K : ℝ))) ^ m' ≤ 2 := by
      have h1 : 1 + 2 / ((m : ℝ) * (K : ℝ)) ≤ Real.exp (2 / ((m : ℝ) * (K : ℝ))) := by
        linarith [Real.add_one_le_exp (2 / ((m : ℝ) * (K : ℝ)))]
      have h2 : (1 + 2 / ((m : ℝ) * (K : ℝ))) ^ m' ≤
          Real.exp ((m' : ℝ) * (2 / ((m : ℝ) * (K : ℝ)))) := by
        calc (1 + 2 / ((m : ℝ) * (K : ℝ))) ^ m'
            ≤ (Real.exp (2 / ((m : ℝ) * (K : ℝ)))) ^ m' :=
              pow_le_pow_left₀ (by positivity) h1 m'
          _ = Real.exp ((m' : ℝ) * (2 / ((m : ℝ) * (K : ℝ)))) := (Real.exp_nat_mul _ _).symm
      have harg : (m' : ℝ) * (2 / ((m : ℝ) * (K : ℝ))) ≤ 1 / 2 := by
        have hm'm : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le
        have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 4 ≤ K)
        have hdiv : (m' : ℝ) * (2 / ((m : ℝ) * (K : ℝ))) ≤
            (m : ℝ) * (2 / ((m : ℝ) * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hm'm (by positivity)
        have hsimp : (m : ℝ) * (2 / ((m : ℝ) * (K : ℝ))) = 2 / (K : ℝ) := by
          field_simp [hm_posR.ne', hK_posR.ne']
        have h2K : 2 / (K : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hK_posR (by norm_num)]; linarith
        linarith
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he_le : Real.exp 1 ≤ 4 := by
          have hlt := logb_two_exp_one_lt
          have h2 : Real.logb 2 (Real.exp 1) ≤ Real.logb 2 (4 : ℝ) := by
            have : Real.logb 2 (4 : ℝ) = 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
            linarith
          exact (Real.logb_le_logb (by norm_num) (Real.exp_pos 1) (by norm_num)).mp h2
        have hsq_le : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [hsq]; linarith
        exact (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp hsq_le
      exact h2.trans ((Real.exp_le_exp.mpr harg).trans hexp_half)
    exact hprod_le.trans hexp_bound
  -- Bound second product: `∏_{j ∈ Ico m' m} ((j + 1) * 2^q) / (n - j) ≤ (2 / K)^d`
  have hP2 : (∏ j ∈ Finset.Ico m' m, (((j + 1 : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ))) /
      (∏ j ∈ Finset.Ico m' m, ((n - j : ℕ) : ℝ)) ≤ (2 / (K : ℝ)) ^ d := by
    rw [← Finset.prod_div_distrib]
    have hterm : ∀ j ∈ Finset.Ico m' m,
        (((j + 1 : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ)) / ((n - j : ℕ) : ℝ) ≤
          2 / (K : ℝ) := by
      intro j hj
      have hj_lt : j < m := (Finset.mem_Ico.mp hj).2
      have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - j)
      rw [div_le_div_iff₀ hnj_pos hK_posR]
      have hj1 : j + 1 ≤ m := hj_lt
      have hnj_ge : n ≤ 2 * (n - j) := by omega
      have hnat : (j + 1) * 2 ^ q * K ≤ 2 * (n - j) := by
        calc (j + 1) * 2 ^ q * K ≤ m * 2 ^ q * K :=
              Nat.mul_le_mul_right K (Nat.mul_le_mul_right _ hj1)
          _ = m * K * 2 ^ q := by ring
          _ ≤ n := hK_le
          _ ≤ 2 * (n - j) := hnj_ge
      exact_mod_cast hnat
    have h := finset_prod_le_const (Finset.Ico m' m)
      (fun j => (((j + 1 : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ)) / ((n - j : ℕ) : ℝ))
      (2 / (K : ℝ)) (fun j _ => by positivity) hterm
    rwa [Nat.card_Ico] at h
  -- Combine `hP1` and `hP2`
  have hcomb : (Nat.choose M m' : ℝ) * ((2 ^ q : ℕ) : ℝ) ^ m ≤
      2 * (2 / (K : ℝ)) ^ d * (Nat.choose n m : ℝ) := by
    have hratio : (Nat.choose M m' : ℝ) * ((2 ^ q : ℕ) : ℝ) ^ m / (Nat.choose n m : ℝ) =
        ((∏ j ∈ Finset.range m', (((M - j : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ))) /
          (∏ j ∈ Finset.range m', ((n - j : ℕ) : ℝ))) *
        ((∏ j ∈ Finset.Ico m' m, (((j + 1 : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ))) /
          (∏ j ∈ Finset.Ico m' m, ((n - j : ℕ) : ℝ))) := by
      rw [choose_eq_descFactorial_div M m', choose_eq_descFactorial_div n m, hprod_split]
      have hpow_split : ((2 ^ q : ℕ) : ℝ) ^ m =
          ((2 ^ q : ℕ) : ℝ) ^ m' * ((2 ^ q : ℕ) : ℝ) ^ d := by
        rw [← pow_add, show m' + d = m by omega]
      have hp1_eq : (∏ j ∈ Finset.range m', (((M - j : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ))) =
          (∏ j ∈ Finset.range m', ((M - j : ℕ) : ℝ)) * ((2 ^ q : ℕ) : ℝ) ^ m' := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hp2_eq : (∏ j ∈ Finset.Ico m' m, (((j + 1 : ℕ) : ℝ) * ((2 ^ q : ℕ) : ℝ))) =
          (∏ j ∈ Finset.Ico m' m, ((j + 1 : ℕ) : ℝ)) * ((2 ^ q : ℕ) : ℝ) ^ d := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
      rw [hp1_eq, hp2_eq, ← hfac_ratio, hpow_split]
      field_simp [hfac_m_pos.ne', hfac_m'_pos.ne', hden1_pos.ne', hden2_pos.ne']
    rw [← div_le_iff₀ hchN_pos, hratio]
    exact mul_le_mul hP1 hP2 (by positivity) (by norm_num)
  -- Take `logb 2`
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcomb
  have h2q_cast : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q := by push_cast; rfl
  have hK_cast : (K : ℝ) = ((L : ℝ) + 2) ^ (17 : ℕ) := by dsimp [K]; push_cast; rfl
  rw [Real.logb_mul hchM_pos.ne' (by positivity), h2q_cast, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  rw [Real.logb_mul (by positivity) hchN_pos.ne', Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num), Real.logb_pow,
    Real.logb_div (by norm_num) hK_posR.ne', Real.logb_self_eq_one (by norm_num),
    hK_cast, Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- Upper bound `log₂ C(m + 1, m' + 1) ≤ 2 · d · log₂(L + 2) + 3 · d + m / (L + 2)` where
`d = m - m'` and `L = Nat.log 2 m ≥ 2^26`. -/
theorem logb_two_choose_cExt_le {m m' : ℕ} (hm_large : denseThresholdL ≤ Nat.log 2 m)
    (hm'_le : m' ≤ m) :
    Real.logb 2 (Nat.choose (m + 1) (m' + 1) : ℝ) ≤
      2 * ((m - m' : ℕ) : ℝ) * Real.logb 2 ((Nat.log 2 m : ℝ) + 2) +
        3 * ((m - m' : ℕ) : ℝ) + (m : ℝ) / ((Nat.log 2 m : ℝ) + 2) := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0] at hm_large; simp [denseThresholdL_eq] at hm_large
  set L := Nat.log 2 m
  set d := m - m'
  have hsymm : Nat.choose (m + 1) (m' + 1) = Nat.choose (m + 1) d := by
    have h1 := Nat.choose_symm (show m' + 1 ≤ m + 1 by omega)
    rw [show m + 1 - (m' + 1) = d by omega] at h1
    exact h1.symm
  rw [hsymm]
  by_cases hd0 : d = 0
  · simp only [hd0, Nat.choose_zero_right, Nat.cast_one, Real.logb_one, Nat.cast_zero, mul_zero,
      zero_mul, add_zero, zero_add]
    positivity
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hd_le : d ≤ m + 1 := by omega
  by_cases hsmall : d * (L + 2) ^ 2 ≤ m
  · -- Small `d`: `C(m + 1, d) ≤ (m + 1)^d ≤ (2^(L + 2))^d`
    have hm1_lt : m + 1 ≤ 2 ^ (L + 2) := by
      have h1 : m < 2 ^ (L + 1) := lt_two_pow_log_succ m
      have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      omega
    have hch_le : (Nat.choose (m + 1) d : ℝ) ≤ ((2 : ℝ) ^ (L + 2)) ^ d := by
      have hnat : Nat.choose (m + 1) d ≤ (m + 1) ^ d := by
        calc Nat.choose (m + 1) d ≤ (m + 1).descFactorial d := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
          _ ≤ (m + 1) ^ d := Nat.descFactorial_le_pow (m + 1) d
      have h2 : (m + 1) ^ d ≤ (2 ^ (L + 2)) ^ d := Nat.pow_le_pow_left hm1_lt d
      exact_mod_cast hnat.trans h2
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast Nat.choose_pos hd_le) hch_le
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hd_bound : (d : ℝ) * ((L : ℝ) + 2) ≤ (m : ℝ) / ((L : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hR : (d : ℝ) * (((L : ℝ) + 2) ^ 2) ≤ (m : ℝ) := by exact_mod_cast hsmall
      nlinarith
    have hlog_nn : 0 ≤ Real.logb 2 ((L : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hcast : ((L + 2 : ℕ) : ℝ) = (L : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hlog
    nlinarith
  · -- Large `d`: `(m + 1) / d ≤ 2 * (L + 2)^2`
    have hch := logb_two_choose_le hd_pos hd_le
    have hdiv_le : ((m + 1 : ℕ) : ℝ) / (d : ℝ) ≤ 2 * ((L : ℝ) + 2) ^ 2 := by
      rw [div_le_iff₀ (by exact_mod_cast hd_pos)]
      have hnat : m + 1 ≤ 2 * (d * (L + 2) ^ 2) := by
        have hlt : m < d * (L + 2) ^ 2 := by omega
        omega
      have hR : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((d : ℝ) * ((L : ℝ) + 2) ^ 2) :=
        by exact_mod_cast hnat
      linarith
    have hlog_div : Real.logb 2 (((m + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
        1 + 2 * Real.logb 2 ((L : ℝ) + 2) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv_le
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        Real.logb_pow] at h1
      linarith
    have hexp := logb_two_exp_one_lt
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hm_div_nn : 0 ≤ (m : ℝ) / ((L : ℝ) + 2) := by positivity
    have hmul : (d : ℝ) * Real.logb 2 (((m + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
        (d : ℝ) * (1 + 2 * Real.logb 2 ((L : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left hlog_div hd_nn
    have hmul2 : (d : ℝ) * Real.logb 2 (Real.exp 1) ≤ (d : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hd_nn
    linarith

/-- Overhead bound for `encodeDense (m + 1) (listToFinBoolNE cExt)` at scale `L = Nat.log 2 m`. -/
theorem encodeDense_cExt_le {m m' : ℕ} (hm_large : denseThresholdL ≤ Nat.log 2 m)
    (hm'_le : m' ≤ m) (cExt : List Bool) (hlen : cExt.length = m + 1)
    (hcnt : cExt.count true = m' + 1) :
    ((encodeDense (m + 1) (listToFinBoolNE cExt)).length : ℝ) ≤
      2 * ((m - m' : ℕ) : ℝ) * Real.logb 2 ((Nat.log 2 m : ℝ) + 2) +
        3 * ((m - m' : ℕ) : ℝ) +
        5000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
        (denseSmallConst : ℝ) := by
  have hm_pos : 1 ≤ m := by
    by_contra h; have h0 : m = 0 := by omega
    rw [h0] at hm_large; simp [denseThresholdL_eq] at hm_large
  set L := Nat.log 2 m
  have hL : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hm_large
  have hmax : max 1 cExt.length = m + 1 := by omega
  have hpop_eq : popcount (listToFinBoolNE cExt) = m' + 1 := by
    rw [popcount_listToFinBoolNE, hcnt]
  have hpop_le : popcount (listToFinBoolNE cExt) ≤ m + 1 := by omega
  have hN_le : max 1 cExt.length ≤ (m + 1) * (Nat.log 2 (m + 1) + 2) ^ 18 := by
    rw [hmax]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  have hdense : ((encodeDense (m + 1) (listToFinBoolNE cExt)).length : ℝ) ≤
      Real.logb 2 (Nat.choose (m + 1) (m' + 1) : ℝ) +
        1000000 * ((m + 1 : ℕ) : ℝ) * (Real.logb 2 ((Nat.log 2 (m + 1) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) +
        (denseSmallConst : ℝ) := by
    have h1 := length_encodeDense_le (M_ref := m + 1) (listToFinBoolNE cExt) hpop_le hN_le
    rw [hpop_eq] at h1
    have hch_eq : Nat.choose (max 1 cExt.length) (m' + 1) = Nat.choose (m + 1) (m' + 1) := by
      rw [hmax]
    rwa [hch_eq] at h1
  have hch := logb_two_choose_cExt_le hm_large hm'_le
  -- Compare `Nat.log 2 (m + 1)` with `L = Nat.log 2 m`: `L ≤ L' ≤ L + 1`
  set L' := Nat.log 2 (m + 1)
  have hL'_ge : L ≤ L' := Nat.log_mono_right (by omega)
  have hL'_le : L' ≤ L + 1 := by
    have h1 : m + 1 < 2 ^ (L + 2) := by
      have hm1 : m < 2 ^ (L + 1) := lt_two_pow_log_succ m
      have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      omega
    exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr h1)
  have hsqrt_ge : Real.sqrt ((L : ℝ) + 4) ≤ Real.sqrt ((L' : ℝ) + 4) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : L + 4 ≤ L' + 4))
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((L : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    push_cast; linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]
  have hlog_add1 : Real.logb 2 ((L' : ℝ) + 4) ≤ Real.logb 2 ((L : ℝ) + 4) + 1 := by
    have h1 : (L' : ℝ) + 4 ≤ 2 * ((L : ℝ) + 4) := by
      have hL1 : (L' : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hL'_le
      linarith [Nat.cast_nonneg (α := ℝ) L]
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h2
    linarith
  have hlog_ge26 : (26 : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) := by
    have h2 : (2 : ℝ) ^ (26 : ℕ) ≤ (L : ℝ) + 4 := by
      have hL26 : (2 ^ 26 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3; norm_num at h3; exact h3
  have hsq_tight : (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 ≤
      2 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
    have h1 : Real.logb 2 ((L' : ℝ) + 4) ≤ 1.1 * Real.logb 2 ((L : ℝ) + 4) := by linarith
    have hnn : 0 ≤ Real.logb 2 ((L' : ℝ) + 4) := Real.logb_nonneg (by norm_num) (by
      linarith [Nat.cast_nonneg (α := ℝ) L'])
    have hsq : (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 ≤ (1.1 * Real.logb 2 ((L : ℝ) + 4)) ^ 2 :=
      pow_le_pow_left₀ hnn h1 2
    have h121 : (1.1 * Real.logb 2 ((L : ℝ) + 4)) ^ 2 =
        1.21 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by ring
    have hnn2 : 0 ≤ (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := sq_nonneg _
    linarith
  have hterm_tight : 1000000 * ((m + 1 : ℕ) : ℝ) * (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 /
      Real.sqrt ((L' : ℝ) + 4) ≤
      4000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
    have hnum : 1000000 * ((m + 1 : ℕ) : ℝ) * (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 ≤
        4000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
      have ha : ((m + 1 : ℕ) : ℝ) * (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 ≤
          (2 * (m : ℝ)) * (2 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2) :=
        mul_le_mul hm1_le hsq_tight (by positivity) (by positivity)
      linarith
    exact (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_ge)
  have hm_div_le : (m : ℝ) / ((L : ℝ) + 2) ≤
      1000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
    have h1 : Real.sqrt ((L : ℝ) + 4) ≤ (L : ℝ) + 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hL26 : (2 ^ 26 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith only [hL26]
    have h2 : (m : ℝ) / ((L : ℝ) + 2) ≤ (m : ℝ) / Real.sqrt ((L : ℝ) + 4) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg m) hsqrt_pos h1
    have h3 : (m : ℝ) ≤ 1000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by nlinarith only [hlog_ge26]
      have hmul : (m : ℝ) * 1 ≤ (m : ℝ) * (1000000 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
      linarith
    exact h2.trans (div_le_div_of_nonneg_right h3 hsqrt_pos.le)
  have hcomb : 4000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) +
      1000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) =
      5000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by ring
  linarith

/-- Overhead bound for `encodeDense (max 1 m') (listToFinBoolNE isBig)` when `1 ≤ m' ≤ m` and
`isBig.count true * L ^ 2 ≤ m`. -/
theorem encodeDense_isBig_le {m m' : ℕ} (hm_large : denseThresholdL ≤ Nat.log 2 m)
    (hm'_pos : 1 ≤ m') (hm'_le : m' ≤ m) (isBig : List Bool) (hlen : isBig.length = m')
    (hbig_le : isBig.count true * (Nat.log 2 m) ^ 2 ≤ m) :
    ((encodeDense (max 1 isBig.length) (listToFinBoolNE isBig)).length : ℝ) ≤
      10000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
      (denseSmallConst : ℝ) := by
  set L := Nat.log 2 m
  set k := isBig.count true
  have hL : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hm_large
  have hm_pos : 1 ≤ m := hm'_pos.trans hm'_le
  have hmax : max 1 isBig.length = m' := by omega
  have hpop_eq : popcount (listToFinBoolNE isBig) = k := by
    rw [popcount_listToFinBoolNE]
  have hpop_le : popcount (listToFinBoolNE isBig) ≤ max 1 isBig.length := by
    rw [hpop_eq, hmax, ← hlen]; exact List.count_le_length
  have hN_le : max 1 isBig.length ≤
      max 1 isBig.length * (Nat.log 2 (max 1 isBig.length) + 2) ^ 18 :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  have hdense : ((encodeDense (max 1 isBig.length) (listToFinBoolNE isBig)).length : ℝ) ≤
      Real.logb 2 (Nat.choose m' k : ℝ) +
        1000000 * (m' : ℝ) * (Real.logb 2 ((Nat.log 2 m' : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 m' : ℝ) + 4) +
        (denseSmallConst : ℝ) := by
    have h1 := length_encodeDense_le (M_ref := max 1 isBig.length)
      (listToFinBoolNE isBig) hpop_le hN_le
    rw [hpop_eq] at h1
    have hch_eq : Nat.choose (max 1 isBig.length) k = Nat.choose m' k := by rw [hmax]
    have hm'_eq : ((max 1 isBig.length : ℕ) : ℝ) = (m' : ℝ) := congrArg Nat.cast hmax
    have hlog_eq : Nat.log 2 (max 1 isBig.length) = Nat.log 2 m' := by rw [hmax]
    rw [hch_eq, hlog_eq, hm'_eq] at h1; exact h1
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((L : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
  have hlog_ge26 : (26 : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) := by
    have h2 : (2 : ℝ) ^ (26 : ℕ) ≤ (L : ℝ) + 4 := by
      have hL26 : (2 ^ 26 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3; norm_num at h3; exact h3
  -- Bound `log₂ C(m', k) ≤ k * (L + 1) ≤ 2 * m / L`
  have hch_le : Real.logb 2 (Nat.choose m' k : ℝ) ≤ 2 * (m : ℝ) / (L : ℝ) := by
    have hk_le : k ≤ m' := by rw [← hlen]; exact List.count_le_length
    have hm'_lt : m' ≤ 2 ^ (L + 1) := (hm'_le.trans (lt_two_pow_log_succ m).le)
    have hnat : Nat.choose m' k ≤ (2 ^ (L + 1)) ^ k := by
      calc Nat.choose m' k ≤ m'.descFactorial k := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
        _ ≤ m' ^ k := Nat.descFactorial_le_pow m' k
        _ ≤ (2 ^ (L + 1)) ^ k := Nat.pow_le_pow_left hm'_lt k
    have hR : (Nat.choose m' k : ℝ) ≤ ((2 : ℝ) ^ (L + 1)) ^ k := by exact_mod_cast hnat
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast Nat.choose_pos hk_le) hR
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hk_bound : (k : ℝ) * ((L : ℝ) + 1) ≤ 2 * (m : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hbR : (k : ℝ) * (L : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hbig_le
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have h1 : (k : ℝ) * ((L : ℝ) + 1) * (L : ℝ) ≤
          (k : ℝ) * (2 * (L : ℝ)) * (L : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hk0)
          (Nat.cast_nonneg L)
      linarith
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlog
    linarith
  -- Bound the dense overhead term for `m'` against scale `L`
  set L' := Nat.log 2 m'
  have hL'_le : L' ≤ L := Nat.log_mono_right hm'_le
  have hlog'_le : Real.logb 2 ((L' : ℝ) + 4) ≤ Real.logb 2 ((L : ℝ) + 4) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast (by omega : L' + 4 ≤ L + 4))
  have hlog'_nn : 0 ≤ Real.logb 2 ((L' : ℝ) + 4) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) L'])
  have hsq'_le : (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 ≤ (Real.logb 2 ((L : ℝ) + 4)) ^ 2 :=
    pow_le_pow_left₀ hlog'_nn hlog'_le 2
  have haux : 1000000 * (m' : ℝ) * (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 /
      Real.sqrt ((L' : ℝ) + 4) ≤
      5000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
    by_cases hhalf : L / 2 ≤ L'
    · -- `L' + 4 ≥ (L + 4) / 2`, so `√(L' + 4) ≥ √(L + 4) / 2`
      have hsqrt_cmp : Real.sqrt ((L : ℝ) + 4) ≤ 2 * Real.sqrt ((L' : ℝ) + 4) := by
        have h1 : (L : ℝ) + 4 ≤ 4 * ((L' : ℝ) + 4) := by
          exact_mod_cast (by omega : L + 4 ≤ 4 * (L' + 4))
        calc Real.sqrt ((L : ℝ) + 4) ≤ Real.sqrt (4 * ((L' : ℝ) + 4)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt 4 * Real.sqrt ((L' : ℝ) + 4) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt ((L' : ℝ) + 4) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt'_pos : (0 : ℝ) < Real.sqrt ((L' : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
      have hm'_R : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le
      have hnum : 1000000 * (m' : ℝ) * (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 ≤
          1000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
        have := mul_le_mul hm'_R hsq'_le (by positivity) (by positivity)
        linarith
      rw [div_le_div_iff₀ hsqrt'_pos hsqrt_pos]
      have hmul := mul_le_mul hnum hsqrt_cmp (Real.sqrt_nonneg _) (by positivity)
      have hnn : 0 ≤ (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 *
          Real.sqrt ((L' : ℝ) + 4) := by positivity
      linarith
    · -- `L' < L / 2`, so `m' < 2 ^ (L / 2) ≤ m / (L + 4)`
      have hm'_small : m' * (L + 4) ≤ m := by
        have hm'_lt : m' < 2 ^ (L / 2) :=
          lt_of_lt_of_le (lt_two_pow_log_succ m')
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hL4 : L + 4 ≤ 2 ^ (L - L / 2) := by
          have h1 : L - L / 2 ≥ 2 ^ 25 := by omega
          have h2 : L + 4 < 2 ^ (L - L / 2) := by
            have hlt : L - L / 2 < 2 ^ (L - L / 2) := Nat.lt_two_pow_self
            have hhalf_ge : L + 4 ≤ 3 * (L - L / 2) := by omega
            have hpow3 : 2 ^ (L - L / 2) = 4 * 2 ^ (L - L / 2 - 2) := by
              rw [show L - L / 2 = 2 + (L - L / 2 - 2) by omega, Nat.pow_add]; norm_num
            have hlt2 : L - L / 2 - 2 < 2 ^ (L - L / 2 - 2) := Nat.lt_two_pow_self
            omega
          exact h2.le
        calc m' * (L + 4) ≤ 2 ^ (L / 2) * 2 ^ (L - L / 2) := Nat.mul_le_mul hm'_lt.le hL4
          _ = 2 ^ L := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.div_le_self L 2)]
          _ ≤ m := two_pow_log_le hm_pos
      have hsqrt'_ge1 : (1 : ℝ) ≤ Real.sqrt ((L' : ℝ) + 4) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) L']
      have hm'_div : (m' : ℝ) ≤ (m : ℝ) / Real.sqrt ((L : ℝ) + 4) := by
        have h1 : Real.sqrt ((L : ℝ) + 4) ≤ (L : ℝ) + 4 := by
          rw [Real.sqrt_le_left (by positivity)]
          have : (1 : ℝ) ≤ (L : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) L]
          nlinarith only [this]
        have h2 : (m' : ℝ) * Real.sqrt ((L : ℝ) + 4) ≤ (m : ℝ) := by
          have hR : (m' : ℝ) * ((L : ℝ) + 4) ≤ (m : ℝ) := by exact_mod_cast hm'_small
          exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m')).trans hR
        exact (le_div_iff₀ hsqrt_pos).mpr h2
      have hstep1 : 1000000 * (m' : ℝ) * (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L' : ℝ) + 4) ≤
          1000000 * (m' : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
        have hnum : 1000000 * (m' : ℝ) * (Real.logb 2 ((L' : ℝ) + 4)) ^ 2 ≤
            1000000 * (m' : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq'_le
            (by positivity : (0 : ℝ) ≤ 1000000 * (m' : ℝ))
          linarith
        exact (div_le_self (by positivity) hsqrt'_ge1).trans hnum
      have hstep2 : 1000000 * (m' : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 ≤
          5000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
        have hmul := mul_le_mul_of_nonneg_right hm'_div
          (by positivity : (0 : ℝ) ≤ 1000000 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2)
        have h1 : 1000000 * (m' : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 ≤
            1000000 * ((m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
              Real.sqrt ((L : ℝ) + 4)) := by
          have : (m : ℝ) / Real.sqrt ((L : ℝ) + 4) *
              (1000000 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2) =
              1000000 * ((m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
                Real.sqrt ((L : ℝ) + 4)) := by ring
          linarith
        have h5 : 5000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
            Real.sqrt ((L : ℝ) + 4) =
            5000000 * ((m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
              Real.sqrt ((L : ℝ) + 4)) := by ring
        have hnn : 0 ≤ (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
            Real.sqrt ((L : ℝ) + 4) := by positivity
        linarith
      exact hstep1.trans hstep2
  have h2mL : 2 * (m : ℝ) / (L : ℝ) ≤
      5000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) := by
    have hsqrt_le : Real.sqrt ((L : ℝ) + 4) ≤ (L : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg L)]
      have hL26 : (2 ^ 26 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith only [hL26]
    have h1 : 2 * (m : ℝ) / (L : ℝ) ≤ 2 * (m : ℝ) / Real.sqrt ((L : ℝ) + 4) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    have h2 : 2 * (m : ℝ) ≤ 5000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ (Real.logb 2 ((L : ℝ) + 4)) ^ 2 := by nlinarith only [hlog_ge26]
      have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤
        5000000 * (Real.logb 2 ((L : ℝ) + 4)) ^ 2) (Nat.cast_nonneg m)
      linarith
    exact h1.trans (div_le_div_of_nonneg_right h2 hsqrt_pos.le)
  have hcomb : 5000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) +
      5000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) =
      10000000 * (m : ℝ) * (Real.logb 2 ((L : ℝ) + 4)) ^ 2 /
        Real.sqrt ((L : ℝ) + 4) := by ring
  linarith

/-! ## Bucket decomposition and `SparseLargeData` bundle -/

/-- Complete combinatorial data for the large-popcount sparse bitvector representation
(`denseThresholdL ≤ Nat.log 2 m`, `m * (Nat.log 2 m + 2)^18 < n`). -/
@[ext]
structure SparseLargeData (n m : ℕ) where
  /-- Scale `L = Nat.log 2 m ≥ 2^26`. -/
  L : ℕ
  /-- Low-bit width `q = Nat.log 2 (n / (m * (L + 2)^17))`. -/
  q : ℕ
  /-- Number of buckets `M = (n + 2^q - 1) / 2^q`. -/
  M : ℕ
  /-- Number of nonempty buckets `m'`. -/
  m' : ℕ
  /-- Nonempty-bucket bitmap `H : Fin M → Bool` (popcount `m'`). -/
  H : Fin M → Bool
  /-- Bucket-start indicator `cExt` (length `m + 1`, `m' + 1` ones, sentinel `cExt[m]=true`). -/
  cExt : List Bool
  /-- Big-bucket indicator `isBig` of length `m'` (`c_r ≥ L^2`). -/
  isBig : List Bool
  /-- Concatenated unary top-bits `uBig` across all big buckets. -/
  uBig : List Bool
  /-- Concatenated `q`-bit low parts of all non-big-bucket elements. -/
  nonBigLow : List Bool
  /-- Concatenated `(q - j_u)`-bit bottom parts of all big-bucket elements. -/
  bigLow : List Bool
  /-- Cumulative big-bucket element counts (length `nBig + 1`). -/
  bigPrefCount : List ℕ
  /-- Cumulative saved bits `∑ c_u * j_u` (length `nBig`). -/
  bigSaved : List ℕ
  /-- Cumulative bit offsets into `uBig` (length `nBig`). -/
  bigUOff : List ℕ
  /-- Per-big-bucket top-bit count `j_u = Nat.log 2 c_u` (length `nBig`). -/
  bigJ : List ℕ
  /-- Global Chebyshev injective prime `p` on the `m` 1-positions. -/
  p : ℕ
  /-- Global Level-1 injective multiplier `a₀ ∈ [1, p)` into `U = m^2 + 1`. -/
  a₀ : ℕ
  /-- Bertrand prime `p₂ ∈ (m^2 + 1, 2*(m^2 + 1)]`. -/
  p₂ : ℕ
  /-- Multi-table MPHF specs (`table 0` = small colliding, `table 1 + u` = big bucket `u`). -/
  specs : List (MphfSpec (m ^ 2 + 1))
  /-- Multi-table MPHF single-table data (length `1 + nBig`). -/
  tables : List SingleMphfData

/-- Validity and query-correctness invariants for `SparseLargeData`. -/
structure SparseLargeValid {n : ℕ} (f : Fin n → Bool)
    (D : SparseLargeData n (popcount f)) : Prop where
  hL_eq : D.L = Nat.log 2 (popcount f)
  hL_large : denseThresholdL ≤ D.L
  hq_ge : 26 ≤ D.q
  hmK2q_le : popcount f * (D.L + 2) ^ 17 * 2 ^ D.q ≤ n
  hn_le_M2q : n ≤ D.M * 2 ^ D.q
  hM2q_lt : D.M * 2 ^ D.q < n + 2 ^ D.q
  hM_le_18 : D.M ≤ popcount f * (D.L + 2) ^ 18
  hm'_pos : 1 ≤ D.m'
  hm'_le : D.m' ≤ popcount f
  hm_le_M : popcount f ≤ D.M
  hpopH : popcount D.H = D.m'
  hcExt_len : D.cExt.length = popcount f + 1
  hcExt_cnt : D.cExt.count true = D.m' + 1
  hisBig_len : D.isBig.length = D.m'
  huBig_len : D.uBig.length ≤ 2 * popcount f
  hbigPref_len : D.bigPrefCount.length = D.isBig.count true + 1
  hbigSaved_len : D.bigSaved.length = D.isBig.count true
  hbigUOff_len : D.bigUOff.length = D.isBig.count true
  hbigJ_len : D.bigJ.length = D.isBig.count true
  hbigPref_le : ∀ x ∈ D.bigPrefCount, x ≤ popcount f
  hbigSaved_le : ∀ x ∈ D.bigSaved, x ≤ popcount f * D.L
  hbigUOff_le : ∀ x ∈ D.bigUOff, x ≤ 2 * popcount f
  hbigJ_le : ∀ x ∈ D.bigJ, x ≤ D.L ∧ x ≤ D.q
  hp_prime : Nat.Prime D.p
  hp_le : D.p ≤ max (2 ^ 20) (2 * ((popcount f) ^ 2 * (Nat.log 2 n + 1) + 2))
  ha0_pos : 1 ≤ D.a₀
  ha0_lt : D.a₀ < D.p
  hp2_prime : Nat.Prime D.p₂
  hU_lt_p2 : (popcount f) ^ 2 + 1 < D.p₂
  hp2_le : D.p₂ ≤ 2 * ((popcount f) ^ 2 + 1)
  htables_len : D.tables.length = 1 + D.isBig.count true
  hspecs_len : D.specs.length = 1 + D.isBig.count true
  htables_valid : ∀ t (ht : t < D.tables.length),
    SingleMphfValid ((popcount f) ^ 2 + 1) D.p₂ D.L
      (D.specs[t]'(by omega)) D.tables[t]
  hMoff_le : (mkMultiMphfData D.tables).offBits.length ≤ 16 * popcount f
  hMocc_le : (mkMultiMphfData D.tables).occBits.length ≤ 16 * popcount f
  hMhp_le : (mkMultiMphfData D.tables).hasPair.length ≤ 16 * popcount f
  hMih_le : (mkMultiMphfData D.tables).isHeavy.length ≤ 16 * popcount f
  hdirSize_lt : ∀ x ∈ (mkMultiMphfData D.tables).dirSize, x < 2 ^ (2 * D.L + 5)
  hdirMult_lt : ∀ x ∈ (mkMultiMphfData D.tables).dirMult, x < 2 ^ (2 * D.L + 5)
  hdirOffOne_lt : ∀ x ∈ (mkMultiMphfData D.tables).dirOffOneBase, x < 2 ^ (2 * D.L + 5)
  hdirOccRk_lt : ∀ x ∈ (mkMultiMphfData D.tables).dirOccRankBase, x < 2 ^ (2 * D.L + 5)
  hdirBkt_lt : ∀ x ∈ (mkMultiMphfData D.tables).dirBucketBase, x < 2 ^ (2 * D.L + 5)
  hdirDOff_lt : ∀ x ∈ (mkMultiMphfData D.tables).dirDeltaOff, x < 2 ^ (2 * D.L + 5)
  hdirDW_le : ∀ x ∈ (mkMultiMphfData D.tables).dirDeltaW, x ≤ 2 * D.L + 2
  hlow_len_le : D.nonBigLow.length + D.bigLow.length +
    (mkMultiMphfData D.tables).deltaAll.length ≤ popcount f * D.q + 8 * popcount f * (D.L + 1)
  /-- `select` / bucket correspondence for every 0-based index `i < popcount f`. -/
  hselect : ∀ i (_hi : i < popcount f),
    1 ≤ rank1 (listToFinBoolNE D.cExt) i ∧
    rank1 (listToFinBoolNE D.cExt) i ≤ D.m' ∧
    selPos D.H (rank1 (listToFinBoolNE D.cExt) i) = selPos f (i + 1) / 2 ^ D.q ∧
    selPos (listToFinBoolNE D.cExt) (rank1 (listToFinBoolNE D.cExt) i) ≤ i ∧
    i < selPos (listToFinBoolNE D.cExt) (rank1 (listToFinBoolNE D.cExt) i + 1) ∧
    selPos (listToFinBoolNE D.cExt) (rank1 (listToFinBoolNE D.cExt) i + 1) ≤ popcount f ∧
    (selPos (listToFinBoolNE D.cExt) (rank1 (listToFinBoolNE D.cExt) i + 1) -
        selPos (listToFinBoolNE D.cExt) (rank1 (listToFinBoolNE D.cExt) i) < D.L ^ 2 →
      ∃ hrk : rank1 (listToFinBoolNE D.isBig) (rank1 (listToFinBoolNE D.cExt) i - 1) <
          D.bigPrefCount.length,
        D.bigPrefCount[rank1 (listToFinBoolNE D.isBig)
            (rank1 (listToFinBoolNE D.cExt) i - 1)]'hrk ≤ i ∧
        (i - D.bigPrefCount[rank1 (listToFinBoolNE D.isBig)
            (rank1 (listToFinBoolNE D.cExt) i - 1)]'hrk) * D.q + D.q ≤ D.nonBigLow.length ∧
        readBits D.nonBigLow ((i - D.bigPrefCount[rank1 (listToFinBoolNE D.isBig)
            (rank1 (listToFinBoolNE D.cExt) i - 1)]'hrk) * D.q) D.q =
          selPos f (i + 1) % 2 ^ D.q) ∧
    (D.L ^ 2 ≤ selPos (listToFinBoolNE D.cExt) (rank1 (listToFinBoolNE D.cExt) i + 1) -
        selPos (listToFinBoolNE D.cExt) (rank1 (listToFinBoolNE D.cExt) i) →
      1 ≤ rank1 (listToFinBoolNE D.isBig) (rank1 (listToFinBoolNE D.cExt) i - 1) ∧
      ∃ hu : rank1 (listToFinBoolNE D.isBig) (rank1 (listToFinBoolNE D.cExt) i - 1) - 1 <
          D.isBig.count true,
        let u := rank1 (listToFinBoolNE D.isBig) (rank1 (listToFinBoolNE D.cExt) i - 1) - 1
        let δ := i - selPos (listToFinBoolNE D.cExt) (rank1 (listToFinBoolNE D.cExt) i)
        let pref := D.bigPrefCount[u]'(by omega)
        let saved := D.bigSaved[u]'(by omega)
        let uOff := D.bigUOff[u]'(by omega)
        let ju := D.bigJ[u]'(by omega)
        pref + δ + 1 ≤ popcount (listToFinBoolNE D.uBig) ∧
        uOff + δ ≤ selPos (listToFinBoolNE D.uBig) (pref + δ + 1) ∧
        selPos (listToFinBoolNE D.uBig) (pref + δ + 1) - (uOff + δ) < 2 ^ ju ∧
        saved ≤ pref * D.q ∧
        (pref * D.q - saved) + δ * (D.q - ju) + (D.q - ju) ≤ D.bigLow.length ∧
        (selPos (listToFinBoolNE D.uBig) (pref + δ + 1) - (uOff + δ)) * 2 ^ (D.q - ju) +
          readBits D.bigLow ((pref * D.q - saved) + δ * (D.q - ju)) (D.q - ju) =
          selPos f (i + 1) % 2 ^ D.q)
  /-- `partialRank` bucket-membership and MPHF specification for every `pos < n`. -/
  hpartialRank : ∀ pos (hpos : pos < n),
    ∃ hh : pos / 2 ^ D.q < D.M,
      (partialRankVal D.H ⟨pos / 2 ^ D.q, hh⟩ = 0 → f ⟨pos, hpos⟩ = false) ∧
      (∀ r1, partialRankVal D.H ⟨pos / 2 ^ D.q, hh⟩ = r1 → 1 ≤ r1 →
        r1 ≤ D.m' ∧
        selPos (listToFinBoolNE D.cExt) r1 < selPos (listToFinBoolNE D.cExt) (r1 + 1) ∧
        selPos (listToFinBoolNE D.cExt) (r1 + 1) ≤ popcount f ∧
        (∀ i, selPos (listToFinBoolNE D.cExt) r1 ≤ i →
          i < selPos (listToFinBoolNE D.cExt) (r1 + 1) →
          selPos f (i + 1) / 2 ^ D.q = pos / 2 ^ D.q) ∧
        (f ⟨pos, hpos⟩ = true →
          ∃ δ < selPos (listToFinBoolNE D.cExt) (r1 + 1) - selPos (listToFinBoolNE D.cExt) r1,
            selPos f (selPos (listToFinBoolNE D.cExt) r1 + δ + 1) = pos) ∧
        (2 ≤ selPos (listToFinBoolNE D.cExt) (r1 + 1) - selPos (listToFinBoolNE D.cExt) r1 →
          selPos (listToFinBoolNE D.cExt) (r1 + 1) -
            selPos (listToFinBoolNE D.cExt) r1 < D.L ^ 2 →
          1 ≤ (D.tables[0]'(by omega)).size ∧
          (∀ δ < selPos (listToFinBoolNE D.cExt) (r1 + 1) - selPos (listToFinBoolNE D.cExt) r1,
            selPos f (selPos (listToFinBoolNE D.cExt) r1 + δ + 1) = pos →
            (((D.a₀ * (pos % D.p)) % D.p) % ((popcount f) ^ 2 + 1), δ) ∈
              (D.specs[0]'(by omega)).pairs)) ∧
        (D.L ^ 2 ≤ selPos (listToFinBoolNE D.cExt) (r1 + 1) -
            selPos (listToFinBoolNE D.cExt) r1 →
          1 ≤ rank1 (listToFinBoolNE D.isBig) (r1 - 1) ∧
          ∃ hu : rank1 (listToFinBoolNE D.isBig) (r1 - 1) - 1 < D.isBig.count true,
            1 ≤ (D.tables[1 + (rank1 (listToFinBoolNE D.isBig) (r1 - 1) - 1)]'(by omega)).size ∧
            (∀ δ < selPos (listToFinBoolNE D.cExt) (r1 + 1) - selPos (listToFinBoolNE D.cExt) r1,
              selPos f (selPos (listToFinBoolNE D.cExt) r1 + δ + 1) = pos →
              (((D.a₀ * (pos % D.p)) % D.p) % ((popcount f) ^ 2 + 1), δ) ∈
                (D.specs[1 + (rank1 (listToFinBoolNE D.isBig) (r1 - 1) - 1)]'(by omega)).pairs)))

/-- Total serialized bit-length of all `SparseLargeData` components (excluding outer header). -/
@[expose] noncomputable def sparseLargePayloadBits {n m : ℕ} (D : SparseLargeData n m) : ℕ :=
  let Mmphf := mkMultiMphfData D.tables
  let B_p2 := 2 * D.L + 4
  let B_dir := 2 * D.L + 5
  (encodeDense m D.H).length +
  (encodeDense (m + 1) (listToFinBoolNE D.cExt)).length +
  (encodeDense (max 1 D.isBig.length) (listToFinBoolNE D.isBig)).length +
  (encodeDense (max 1 D.uBig.length) (listToFinBoolNE D.uBig)).length +
  D.nonBigLow.length +
  D.bigLow.length +
  (D.bigPrefCount.length + D.bigSaved.length + D.bigUOff.length + D.bigJ.length) * B_dir +
  (encodeDense (max 1 Mmphf.offBits.length) (listToFinBoolNE Mmphf.offBits)).length +
  (encodeDense (max 1 Mmphf.occBits.length) (listToFinBoolNE Mmphf.occBits)).length +
  (encodeDense (max 1 Mmphf.hasPair.length) (listToFinBoolNE Mmphf.hasPair)).length +
  (encodeDense (max 1 Mmphf.isHeavy.length) (listToFinBoolNE Mmphf.isHeavy)).length +
  Mmphf.smallSeeds.length * (2 * mphfSeedW D.L) +
  Mmphf.heavySeeds.length * B_p2 +
  Mmphf.deltaAll.length +
  (Mmphf.dirSize.length + Mmphf.dirMult.length + Mmphf.dirOffOneBase.length +
    Mmphf.dirOccRankBase.length + Mmphf.dirBucketBase.length +
    Mmphf.dirDeltaOff.length + Mmphf.dirDeltaW.length) * B_dir

/-! ## Helper lemmas for monotone bucket decomposition -/

theorem rank1_mono {n : ℕ} (f : Fin n → Bool) {a b : ℕ} (hab : a ≤ b) :
    rank1 f a ≤ rank1 f b := by
  rw [rank1_eq_card_filter, rank1_eq_card_filter]
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1.trans hab, hx.2⟩

theorem selPos_strictMono {n : ℕ} (f : Fin n → Bool) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hj2 : j ≤ popcount f) :
    selPos f i < selPos f j := by
  have h1 := (select1_eq_some_iff f i ⟨selPos f i, selPos_lt f hi1 (by omega)⟩).mp
    (select1_eq_some_selPos f hi1 (by omega))
  have h2 := (select1_eq_some_iff f j ⟨selPos f j, selPos_lt f (by omega) hj2⟩).mp
    (select1_eq_some_selPos f (by omega) hj2)
  dsimp only at h1 h2
  by_contra hge
  push Not at hge
  have hrk := rank1_mono f hge
  omega

theorem list_count_true_take_succ (l : List Bool) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).count true = (l.take i).count true + if l[i]'hi = true then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi, List.count_append, List.count_singleton]
  cases l[i]'hi <;> simp

theorem sum_map_ge_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ l, B ≤ f x) : l.length * B ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    omega

theorem list_sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    omega

theorem list_sum_filter_le {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    cases p a <;> simp <;> omega

theorem list_sum_filter_add_not {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p a <;> simp <;> omega

theorem count_true_map_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).map p).count true = ((List.range n).filter p).length := by
  have hgen : ∀ l : List ℕ, (l.map p).count true = (l.filter p).length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.count_cons, List.filter_cons]
      cases p a
      · simp [ih]
      · simp [ih]
  exact hgen (List.range n)

theorem sum_range_sub_start (m' : ℕ) (st : ℕ → ℕ)
    (hmono : ∀ r < m', st r ≤ st (r + 1)) :
    ((List.range m').map fun r => st (r + 1) - st r).sum + st 0 = st m' := by
  induction m' with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hk := hmono k (by omega)
    have ih' := ih (fun r hr => hmono r (by omega))
    omega

theorem getElem_filter_at_count {α : Type*} (l : List α) (p : α → Bool)
    {r : ℕ} (hr : r < l.length) (hp : p (l[r]'hr) = true)
    (hcnt : ((l.take r).filter p).length < (l.filter p).length) :
    (l.filter p)[((l.take r).filter p).length]'hcnt = l[r]'hr := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a l ih =>
    cases r with
    | zero =>
      simp only [List.take_zero, List.filter_nil, List.length_nil, List.getElem_cons_zero] at hp ⊢
      simp [hp]
    | succ r =>
      simp only [List.getElem_cons_succ] at hp ⊢
      have htk : (a :: l).take (r + 1) = a :: l.take r := List.take_succ_cons
      cases hpa : p a
      · have hfl : (a :: l).filter p = l.filter p := by simp [hpa]
        have hfl_tk : ((a :: l).take (r + 1)).filter p = (l.take r).filter p := by
          rw [htk, List.filter_cons, hpa]; simp
        have hcnt' : ((l.take r).filter p).length < (l.filter p).length := by
          simpa only [hfl, hfl_tk] using hcnt
        have hih := ih (by simp at hr; omega) hp hcnt'
        have hsome : some (((a :: l).filter p)[(((a :: l).take (r + 1)).filter p).length]'hcnt) =
            some (l[r]'(by simp at hr; omega)) := by
          rw [← List.getElem?_eq_getElem hcnt, hfl, hfl_tk, List.getElem?_eq_getElem hcnt', hih]
        exact Option.some.inj hsome
      · have hfl : (a :: l).filter p = a :: l.filter p := by simp [hpa]
        have hfl_tk : ((a :: l).take (r + 1)).filter p = a :: (l.take r).filter p := by
          rw [htk, List.filter_cons, hpa]; simp
        have hcnt' : ((l.take r).filter p).length < (l.filter p).length := by
          simp only [hfl, hfl_tk, List.length_cons] at hcnt; omega
        have hih := ih (by simp at hr; omega) hp hcnt'
        have hsome : some (((a :: l).filter p)[(((a :: l).take (r + 1)).filter p).length]'hcnt) =
            some (l[r]'(by simp at hr; omega)) := by
          rw [← List.getElem?_eq_getElem hcnt, hfl, hfl_tk, List.length_cons,
            List.getElem?_cons_succ, List.getElem?_eq_getElem hcnt', hih]
        exact Option.some.inj hsome

theorem take_filter_at_take {α : Type*} (l : List α) (p : α → Bool) (r : ℕ) :
    (l.filter p).take ((l.take r).filter p).length = (l.take r).filter p := by
  have h1 : l = l.take r ++ l.drop r := (List.take_append_drop r l).symm
  have h2 : l.filter p = (l.take r).filter p ++ (l.drop r).filter p := by
    have := congrArg (List.filter p) h1; rwa [List.filter_append] at this
  rw [h2, List.take_append, List.take_of_length_le le_rfl, Nat.sub_self, List.take_zero,
    List.append_nil]

theorem pairwise_filter {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) (p : α → Bool) : (l.filter p).Pairwise R :=
  List.Pairwise.filter p h

theorem hasSlice_encodeArray_get {enc : List Bool} {base k : ℕ} {vals : List ℕ}
    (hs : HasSlice enc base (encodeArray k vals)) {i : ℕ} (hi : i < vals.length)
    (hlt : vals[i]'hi < 2 ^ k) :
    readBits enc (base + i * k) k = vals[i]'hi :=
  hasSlice_readBits_encodeArray hs hi hlt

/-! ## Construction of `SparseLargeData` and master space theorem -/

theorem nat_log_le_logb_two (k : ℕ) (hk : 0 < k) :
    (Nat.log 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  have h1 : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by exact_mod_cast two_pow_log_le hk
  calc (Nat.log 2 k : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ Real.logb 2 (k : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h1

private theorem encodeDense_aux_list_le {m : ℕ} (bs : List Bool)
    (hL : denseThresholdL ≤ Nat.log 2 m) (hbs : bs.length ≤ 16 * m) :
    ((encodeDense (max 1 bs.length) (listToFinBoolNE bs)).length : ℝ) ≤
      (bs.length : ℝ) + 1 +
        100000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
        (denseSmallConst : ℝ) := by
  have hm_pos : 1 ≤ m := by
    by_contra h; have h0 : m = 0 := by omega
    rw [h0] at hL; simp [denseThresholdL_eq] at hL
  have h1 := encodeDense_aux_bitvec_le (listToFinBoolNE bs) (le_max_left 1 bs.length)
    (by omega) hL
  have hmax : ((max 1 bs.length : ℕ) : ℝ) ≤ (bs.length : ℝ) + 1 := by
    exact_mod_cast (by omega : max 1 bs.length ≤ bs.length + 1)
  linarith

/-- Master bit-length bound for a large-popcount sparse bitvector structure from its
component cardinality and length inequalities. -/
theorem sparseLarge_space_bound {n m m' L q M nBig smallLen bigElemSum : ℕ}
    (D : SparseLargeData n m)
    (hL_eq : D.L = L) (hm_large : denseThresholdL ≤ L) (hL_log : L = Nat.log 2 m)
    (hm_pos : 1 ≤ m) (hm'_pos : 1 ≤ m') (hm'_le_m : m' ≤ m)
    (hq_eq : D.q = q) (hM_eq : D.M = M)
    (hmK2q_le : m * (L + 2) ^ 17 * 2 ^ q ≤ n)
    (hn_le_M2q : n ≤ M * 2 ^ q) (hM2q_lt : M * 2 ^ q < n + 2 ^ q)
    (hM_le_18 : M ≤ m * (L + 2) ^ 18)
    (hpopH : popcount D.H = m')
    (hcExt_len : D.cExt.length = m + 1) (hcExt_cnt : D.cExt.count true = m' + 1)
    (hisBig_len : D.isBig.length = m') (hnBig_eq : D.isBig.count true = nBig)
    (hnBig_L2_le : nBig * L ^ 2 ≤ m)
    (huBig_len_le : D.uBig.length ≤ 2 * bigElemSum)
    (huBig_len_le_2m : D.uBig.length ≤ 2 * m)
    (hbigSum_2d : bigElemSum ≤ 2 * (m - m'))
    (hsmall_2d : smallLen ≤ 2 * (m - m'))
    (hMoff_le : (mkMultiMphfData D.tables).offBits.length ≤ 12 * (m - m') + 1 + nBig)
    (hMoff_16m : (mkMultiMphfData D.tables).offBits.length ≤ 16 * m)
    (hMocc_le : (mkMultiMphfData D.tables).occBits.length ≤ 4 * (m - m'))
    (hMocc_16m : (mkMultiMphfData D.tables).occBits.length ≤ 16 * m)
    (hMhp_le : (mkMultiMphfData D.tables).hasPair.length ≤ 8 * (m - m'))
    (hMhp_16m : (mkMultiMphfData D.tables).hasPair.length ≤ 16 * m)
    (hMih_le : (mkMultiMphfData D.tables).isHeavy.length ≤ 8 * (m - m'))
    (hMih_16m : (mkMultiMphfData D.tables).isHeavy.length ≤ 16 * m)
    (hMss_le : (mkMultiMphfData D.tables).smallSeeds.length * 4 ≤ 2 * (m - m'))
    (hMhs_le : (mkMultiMphfData D.tables).heavySeeds.length * (2 * L ^ 2) ≤ m)
    (hdir_len : D.bigPrefCount.length + D.bigSaved.length + D.bigUOff.length + D.bigJ.length +
      ((mkMultiMphfData D.tables).dirSize.length + (mkMultiMphfData D.tables).dirMult.length +
        (mkMultiMphfData D.tables).dirOffOneBase.length +
        (mkMultiMphfData D.tables).dirOccRankBase.length +
        (mkMultiMphfData D.tables).dirBucketBase.length +
        (mkMultiMphfData D.tables).dirDeltaOff.length +
        (mkMultiMphfData D.tables).dirDeltaW.length) = 11 * nBig + 8)
    (hlow_delta : D.nonBigLow.length + D.bigLow.length +
      (mkMultiMphfData D.tables).deltaAll.length =
      m * q + bigElemSum + smallLen * (2 * (Nat.log 2 L + 1))) :
    ((sparseLargePayloadBits D : ℝ) ≤
      Real.logb 2 (Nat.choose n m : ℝ) +
        600000000 * (m : ℝ) * (Real.logb 2 ((Nat.log 2 m : ℝ) + 4)) ^ 2 /
          Real.sqrt ((Nat.log 2 m : ℝ) + 4) +
        10 * (denseSmallConst : ℝ)) := by
  subst hL_eq hq_eq hM_eq
  set d := m - m'
  set Mmphf := mkMultiMphfData D.tables
  have hL : 2 ^ 26 ≤ D.L := by rwa [denseThresholdL_eq] at hm_large
  have hL26 : (2 ^ 26 : ℝ) ≤ (D.L : ℝ) := by exact_mod_cast hL
  have hm_ge_pow : 2 ^ D.L ≤ m := hL_log ▸ two_pow_log_le hm_pos
  set L_R := (D.L : ℝ)
  set E := (m : ℝ) * (Real.logb 2 (L_R + 4)) ^ 2 / Real.sqrt (L_R + 4)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (L_R + 4) := Real.sqrt_pos.mpr (by positivity)
  have hlog_ge26 : (26 : ℝ) ≤ Real.logb 2 (L_R + 2) := by
    have h2 : (2 : ℝ) ^ (26 : ℕ) ≤ L_R + 2 := by dsimp only [L_R]; linarith
    have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3
    norm_num at h3; exact h3
  have hlog4_ge26 : (26 : ℝ) ≤ Real.logb 2 (L_R + 4) :=
    hlog_ge26.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
  have hE_ge_mL : (m : ℝ) / L_R ≤ E := by
    have hsqrt_le : Real.sqrt (L_R + 4) ≤ L_R := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg D.L)]
      have hL26' : (2 ^ 26 : ℝ) ≤ L_R := hL26
      nlinarith only [hL26']
    have h1 : (m : ℝ) / L_R ≤ (m : ℝ) / Real.sqrt (L_R + 4) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg m) hsqrt_pos hsqrt_le
    have h2 : (m : ℝ) ≤ (m : ℝ) * (Real.logb 2 (L_R + 4)) ^ 2 := by
      have : (1 : ℝ) ≤ (Real.logb 2 (L_R + 4)) ^ 2 := by nlinarith only [hlog4_ge26]
      exact le_mul_of_one_le_right (Nat.cast_nonneg m) this
    exact h1.trans (div_le_div_of_nonneg_right h2 hsqrt_pos.le)
  have hE_ge_L : L_R ≤ E := by
    have h1 : L_R ^ 2 ≤ (m : ℝ) := by
      have hL2 : D.L ^ 2 ≤ m := by
        have h2L : D.L ^ 2 < 2 ^ D.L := by
          have hlt : D.L < 2 ^ (D.L / 2) := by
            have h2 : 2 ^ (D.L / 2) = 4 * 2 ^ (D.L / 2 - 2) := by
              rw [show D.L / 2 = 2 + (D.L / 2 - 2) by omega, Nat.pow_add]; norm_num
            have h3 : D.L / 2 - 2 < 2 ^ (D.L / 2 - 2) := Nat.lt_two_pow_self
            omega
          calc D.L ^ 2 < (2 ^ (D.L / 2)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
            _ = 2 ^ (2 * (D.L / 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
            _ ≤ 2 ^ D.L := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact h2L.le.trans hm_ge_pow
      dsimp only [L_R]; exact_mod_cast hL2
    have h2 : L_R ≤ (m : ℝ) / L_R := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [h1]
    exact h2.trans hE_ge_mL
  have hE_nn : (0 : ℝ) ≤ E := by positivity
  have hm_large' : denseThresholdL ≤ Nat.log 2 m := hL_log ▸ hm_large
  have hH_len : ((encodeDense m D.H).length : ℝ) ≤
      Real.logb 2 (Nat.choose D.M m' : ℝ) + 1000000 * E + (denseSmallConst : ℝ) := by
    have h1 := length_encodeDense_le (M_ref := m) D.H (by rw [hpopH]; exact hm'_le_m)
      (hL_log ▸ hM_le_18)
    rw [hpopH, ← hL_log] at h1
    have hE_eq : 1000000 * (m : ℝ) * (Real.logb 2 (L_R + 4)) ^ 2 / Real.sqrt (L_R + 4) =
        1000000 * E := by dsimp only [E]; ring
    simpa only [L_R, hE_eq] using h1
  have hsurp := sparseLarge_entropy_surplus hL hm_pos hm'_pos hm'_le_m
    hmK2q_le hn_le_M2q hM2q_lt
  have hcExt_bound := encodeDense_cExt_le hm_large' hm'_le_m D.cExt hcExt_len hcExt_cnt
  have hisBig_bound := encodeDense_isBig_le hm_large' hm'_pos hm'_le_m D.isBig hisBig_len
    (by rw [hnBig_eq, ← hL_log]; exact hnBig_L2_le)
  have haux_uBig := encodeDense_aux_list_le D.uBig hm_large' (by omega)
  have haux_off := encodeDense_aux_list_le Mmphf.offBits hm_large' hMoff_16m
  have haux_occ := encodeDense_aux_list_le Mmphf.occBits hm_large' hMocc_16m
  have haux_hp := encodeDense_aux_list_le Mmphf.hasPair hm_large' hMhp_16m
  have haux_ih := encodeDense_aux_list_le Mmphf.isHeavy hm_large' hMih_16m
  have hlogL_le : (Nat.log 2 D.L : ℝ) ≤ Real.logb 2 (L_R + 2) :=
    (nat_log_le_logb_two D.L (by omega)).trans
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
  have hss_bound : (Mmphf.smallSeeds.length : ℝ) * (2 * (mphfSeedW D.L : ℝ)) ≤
      3 * (d : ℝ) * Real.logb 2 (L_R + 2) + 6 * (d : ℝ) := by
    have h1 : (Mmphf.smallSeeds.length : ℝ) ≤ (d : ℝ) / 2 := by
      have hR : (Mmphf.smallSeeds.length : ℝ) * 4 ≤ 2 * (d : ℝ) := by exact_mod_cast hMss_le
      linarith
    have h2 : 2 * (mphfSeedW D.L : ℝ) ≤ 6 * Real.logb 2 (L_R + 2) + 12 := by
      have hw : mphfSeedW D.L = 3 * Nat.log 2 D.L + 6 := by rw [mphfSeedW_eq]; omega
      rw [hw]; push_cast; linarith
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hhs_bound : (Mmphf.heavySeeds.length : ℝ) * (2 * L_R + 4) ≤ 2 * E := by
    have h1 : (Mmphf.heavySeeds.length : ℝ) * (2 * L_R ^ 2) ≤ (m : ℝ) := by
      dsimp only [L_R]; exact_mod_cast hMhs_le
    have h2 : (Mmphf.heavySeeds.length : ℝ) ≤ (m : ℝ) / (2 * L_R ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; exact h1
    have hL4 : 2 * L_R + 4 ≤ 4 * L_R := by dsimp only [L_R]; linarith
    have h3 := mul_le_mul h2 hL4 (by positivity) (by positivity)
    have h4 : (m : ℝ) / (2 * L_R ^ 2) * (4 * L_R) = 2 * ((m : ℝ) / L_R) := by
      have hLpos : L_R ≠ 0 := ne_of_gt (by positivity)
      field_simp [hLpos]; ring
    linarith
  have hds_bound : (smallLen : ℝ) * (2 * ((Nat.log 2 D.L : ℝ) + 1)) ≤
      4 * (d : ℝ) * Real.logb 2 (L_R + 2) + 4 * (d : ℝ) := by
    have h1 : (smallLen : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hsmall_2d
    have h2 : 2 * ((Nat.log 2 D.L : ℝ) + 1) ≤ 2 * Real.logb 2 (L_R + 2) + 2 := by linarith
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hdir_bound : ((D.bigPrefCount.length : ℝ) + (D.bigSaved.length : ℝ) +
      (D.bigUOff.length : ℝ) + (D.bigJ.length : ℝ) +
      ((Mmphf.dirSize.length : ℝ) + (Mmphf.dirMult.length : ℝ) +
        (Mmphf.dirOffOneBase.length : ℝ) + (Mmphf.dirOccRankBase.length : ℝ) +
        (Mmphf.dirBucketBase.length : ℝ) + (Mmphf.dirDeltaOff.length : ℝ) +
        (Mmphf.dirDeltaW.length : ℝ))) * (2 * L_R + 5) ≤ 100 * E := by
    have hlenR : (D.bigPrefCount.length : ℝ) + (D.bigSaved.length : ℝ) +
        (D.bigUOff.length : ℝ) + (D.bigJ.length : ℝ) +
        ((Mmphf.dirSize.length : ℝ) + (Mmphf.dirMult.length : ℝ) +
          (Mmphf.dirOffOneBase.length : ℝ) + (Mmphf.dirOccRankBase.length : ℝ) +
          (Mmphf.dirBucketBase.length : ℝ) + (Mmphf.dirDeltaOff.length : ℝ) +
          (Mmphf.dirDeltaW.length : ℝ)) = 11 * (nBig : ℝ) + 8 := by exact_mod_cast hdir_len
    rw [hlenR]
    have hnBig_R : (nBig : ℝ) ≤ (m : ℝ) / L_R ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; dsimp only [L_R]; exact_mod_cast hnBig_L2_le
    have h2L5 : 2 * L_R + 5 ≤ 3 * L_R := by dsimp only [L_R]; linarith
    have h1 := mul_le_mul (by linarith : 11 * (nBig : ℝ) + 8 ≤ 11 * ((m : ℝ) / L_R ^ 2) + 8)
      h2L5 (by positivity) (by positivity)
    have h2 : (11 * ((m : ℝ) / L_R ^ 2) + 8) * (3 * L_R) = 33 * ((m : ℝ) / L_R) + 24 * L_R := by
      have hLpos : L_R ≠ 0 := ne_of_gt (by positivity)
      field_simp [hLpos]; ring
    linarith
  have huBig_4d : (D.uBig.length : ℝ) ≤ 4 * (d : ℝ) := by
    exact_mod_cast (huBig_len_le.trans (by omega : 2 * bigElemSum ≤ 4 * d))
  have hMoff_12d : (Mmphf.offBits.length : ℝ) ≤ 12 * (d : ℝ) + E := by
    have h1 : (Mmphf.offBits.length : ℝ) ≤ 12 * (d : ℝ) + 1 + (nBig : ℝ) := by
      exact_mod_cast hMoff_le
    have hnBig_R : (nBig : ℝ) ≤ (m : ℝ) / L_R ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; dsimp only [L_R]; exact_mod_cast hnBig_L2_le
    have hnB_half : (nBig : ℝ) ≤ E / 2 := by
      have h2 : (m : ℝ) / L_R ^ 2 ≤ ((m : ℝ) / L_R) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hmul : (m : ℝ) / L_R * L_R ^ 2 = (m : ℝ) * L_R := by
          have hLpos : L_R ≠ 0 := ne_of_gt (by positivity)
          field_simp [hLpos]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hL26' : (2 ^ 26 : ℝ) ≤ L_R := hL26
        nlinarith only [hmul, hm0, hL26']
      linarith
    have hL26' : (2 ^ 26 : ℝ) ≤ L_R := hL26
    linarith
  have hMocc_4d : (Mmphf.occBits.length : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast hMocc_le
  have hMhp_8d : (Mmphf.hasPair.length : ℝ) ≤ 8 * (d : ℝ) := by exact_mod_cast hMhp_le
  have hMih_8d : (Mmphf.isHeavy.length : ℝ) ≤ 8 * (d : ℝ) := by exact_mod_cast hMih_le
  have hbigSum_R : (bigElemSum : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hbigSum_2d
  have hd_crush : 52 * (d : ℝ) - 8 * (d : ℝ) * Real.logb 2 (L_R + 2) ≤ 0 := by
    have h1 : 8 * (d : ℝ) * 26 ≤ 8 * (d : ℝ) * Real.logb 2 (L_R + 2) :=
      mul_le_mul_of_nonneg_left hlog_ge26 (by positivity)
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have h1_le_E : (1 : ℝ) ≤ E := by have hL26' : (2 ^ 26 : ℝ) ≤ L_R := hL26; linarith
  have hconst_nn : (0 : ℝ) ≤ (denseSmallConst : ℝ) := Nat.cast_nonneg _
  rw [← hL_log]
  have hE_mul : ∀ c : ℝ,
      c * (m : ℝ) * (Real.logb 2 (L_R + 4)) ^ 2 / Real.sqrt (L_R + 4) = c * E := fun c => by
    dsimp only [E]; ring
  have hcExt_b : ((encodeDense (m + 1) (listToFinBoolNE D.cExt)).length : ℝ) ≤
      2 * (d : ℝ) * Real.logb 2 (L_R + 2) + 3 * (d : ℝ) + 5000000 * E +
        (denseSmallConst : ℝ) := by
    rw [← hL_log] at hcExt_bound; simpa only [L_R, d, hE_mul] using hcExt_bound
  have hisBig_b : ((encodeDense (max 1 D.isBig.length) (listToFinBoolNE D.isBig)).length : ℝ) ≤
      10000000 * E + (denseSmallConst : ℝ) := by
    rw [← hL_log] at hisBig_bound; simpa only [L_R, hE_mul] using hisBig_bound
  have huBig_b : ((encodeDense (max 1 D.uBig.length) (listToFinBoolNE D.uBig)).length : ℝ) ≤
      (D.uBig.length : ℝ) + 1 + 100000000 * E + (denseSmallConst : ℝ) := by
    rw [← hL_log] at haux_uBig; simpa only [L_R, hE_mul] using haux_uBig
  have hoff_b : ((encodeDense (max 1 Mmphf.offBits.length)
      (listToFinBoolNE Mmphf.offBits)).length : ℝ) ≤
      (Mmphf.offBits.length : ℝ) + 1 + 100000000 * E + (denseSmallConst : ℝ) := by
    rw [← hL_log] at haux_off; simpa only [L_R, hE_mul] using haux_off
  have hocc_b : ((encodeDense (max 1 Mmphf.occBits.length)
      (listToFinBoolNE Mmphf.occBits)).length : ℝ) ≤
      (Mmphf.occBits.length : ℝ) + 1 + 100000000 * E + (denseSmallConst : ℝ) := by
    rw [← hL_log] at haux_occ; simpa only [L_R, hE_mul] using haux_occ
  have hhp_b : ((encodeDense (max 1 Mmphf.hasPair.length)
      (listToFinBoolNE Mmphf.hasPair)).length : ℝ) ≤
      (Mmphf.hasPair.length : ℝ) + 1 + 100000000 * E + (denseSmallConst : ℝ) := by
    rw [← hL_log] at haux_hp; simpa only [L_R, hE_mul] using haux_hp
  have hih_b : ((encodeDense (max 1 Mmphf.isHeavy.length)
      (listToFinBoolNE Mmphf.isHeavy)).length : ℝ) ≤
      (Mmphf.isHeavy.length : ℝ) + 1 + 100000000 * E + (denseSmallConst : ℝ) := by
    rw [← hL_log] at haux_ih; simpa only [L_R, hE_mul] using haux_ih
  have hlowR : (D.nonBigLow.length : ℝ) + (D.bigLow.length : ℝ) +
      (Mmphf.deltaAll.length : ℝ) =
      (m : ℝ) * (D.q : ℝ) + (bigElemSum : ℝ) +
        (smallLen : ℝ) * (2 * ((Nat.log 2 D.L : ℝ) + 1)) := by exact_mod_cast hlow_delta
  have htot : (sparseLargePayloadBits D : ℝ) =
      ((encodeDense m D.H).length : ℝ) +
      ((encodeDense (m + 1) (listToFinBoolNE D.cExt)).length : ℝ) +
      ((encodeDense (max 1 D.isBig.length) (listToFinBoolNE D.isBig)).length : ℝ) +
      ((encodeDense (max 1 D.uBig.length) (listToFinBoolNE D.uBig)).length : ℝ) +
      ((D.nonBigLow.length : ℝ) + (D.bigLow.length : ℝ) + (Mmphf.deltaAll.length : ℝ)) +
      ((encodeDense (max 1 Mmphf.offBits.length)
        (listToFinBoolNE Mmphf.offBits)).length : ℝ) +
      ((encodeDense (max 1 Mmphf.occBits.length)
        (listToFinBoolNE Mmphf.occBits)).length : ℝ) +
      ((encodeDense (max 1 Mmphf.hasPair.length)
        (listToFinBoolNE Mmphf.hasPair)).length : ℝ) +
      ((encodeDense (max 1 Mmphf.isHeavy.length)
        (listToFinBoolNE Mmphf.isHeavy)).length : ℝ) +
      (Mmphf.smallSeeds.length : ℝ) * (2 * (mphfSeedW D.L : ℝ)) +
      (Mmphf.heavySeeds.length : ℝ) * (2 * L_R + 4) +
      ((D.bigPrefCount.length : ℝ) + (D.bigSaved.length : ℝ) +
        (D.bigUOff.length : ℝ) + (D.bigJ.length : ℝ) +
        ((Mmphf.dirSize.length : ℝ) + (Mmphf.dirMult.length : ℝ) +
          (Mmphf.dirOffOneBase.length : ℝ) + (Mmphf.dirOccRankBase.length : ℝ) +
          (Mmphf.dirBucketBase.length : ℝ) + (Mmphf.dirDeltaOff.length : ℝ) +
          (Mmphf.dirDeltaW.length : ℝ))) * (2 * L_R + 5) := by
    dsimp only [sparseLargePayloadBits, Mmphf, L_R]; push_cast; ring
  rw [htot, hlowR, hE_mul 600000000]
  have hsurp' : Real.logb 2 (Nat.choose D.M m' : ℝ) + (m : ℝ) * (D.q : ℝ) ≤
      Real.logb 2 (Nat.choose n m : ℝ) - 17 * (d : ℝ) * Real.logb 2 (L_R + 2) +
        (d : ℝ) + 1 := by simpa only [L_R, d] using hsurp
  linarith

end Papers.arxiv_1811_01248
