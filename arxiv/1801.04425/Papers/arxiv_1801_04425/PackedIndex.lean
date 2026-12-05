module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04425.Expectations
public import Papers.arxiv_1801_04425.YFastTrie
public import Papers.arxiv_1801_04425.LandauVishkin

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Generic Packed-Word Index, Redirected $y$-Fast Query Engine, and Joint Expectation

This module provides the shared algorithmic and analytic infrastructure for Sections 3, 5, and 6:

- `stringExpect_const`, `stringExpect_add`, `stringExpect_const_mul`, and `jointExpect`: joint
  expectation over a uniform random string `x : Fin n → Fin σ` and an independent uniform random
  2-universal multiply-shift hash seed `seed : Fin (2 ^ (W - 1))`.
- `buildSortedPacked`, `buildRankOf`, `queryBestOutside`: radix-sorted packed-word index and
  redirected static $y$-fast trie query engine, deterministically exact for every seed
  (`queryBestOutside_spec`) with expected step count `≤ 5 * Nat.clog 2 (W + 1) + 10`
  (`expected_queryBestOutside_cost_le`).
- `radixPasses_le_const`, `queryCost_le_const_mul_loglog`, `regime_factorial_domination`:
  logarithmic and radix-pass complexity bounds reused across `PLCPAlgorithm`,
  `PLCPEditAlgorithm`, and `Applications`.
-/

public section

namespace Papers.arxiv_1801_04425

section JointExpectation

theorem stringExpect_const (σ n : ℕ) [NeZero σ] (c : ℝ) :
    stringExpect σ n (fun _ => c) = c := by
  rw [stringExpect_eq_sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hne : ((σ : ℝ) ^ n) ≠ 0 := by
    have : 0 < σ := NeZero.pos σ
    positivity
  exact mul_div_cancel_left₀ c hne

theorem stringExpect_add (σ n : ℕ) [NeZero σ] (f g : (Fin n → Fin σ) → ℝ) :
    stringExpect σ n (fun x => f x + g x) = stringExpect σ n f + stringExpect σ n g := by
  rw [stringExpect_eq_sum_div, stringExpect_eq_sum_div, stringExpect_eq_sum_div,
    Finset.sum_add_distrib, add_div]

theorem stringExpect_const_mul (σ n : ℕ) [NeZero σ] (c : ℝ) (f : (Fin n → Fin σ) → ℝ) :
    stringExpect σ n (fun x => c * f x) = c * stringExpect σ n f := by
  rw [stringExpect_eq_sum_div, stringExpect_eq_sum_div, ← Finset.mul_sum, mul_div_assoc]

/-- Joint expectation over a uniform random string `x : Fin n → Fin σ` and an independent
uniform random multiply-shift hash seed `seed : Fin (2 ^ (W - 1))`. -/
noncomputable def jointExpect (σ n W : ℕ) [NeZero σ]
    (f : (Fin n → Fin σ) → Fin (2 ^ (W - 1)) → ℝ) : ℝ :=
  stringExpect σ n fun x =>
    (∑ seed : Fin (2 ^ (W - 1)), f x seed) / ((2 ^ (W - 1) : ℕ) : ℝ)

theorem jointExpect_seed_indep (σ n W : ℕ) [NeZero σ] (g : (Fin n → Fin σ) → ℝ) :
    jointExpect σ n W (fun x _ => g x) = stringExpect σ n g := by
  unfold jointExpect
  congr 1
  funext x
  have hden : ((2 ^ (W - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hden]

theorem jointExpect_const (σ n W : ℕ) [NeZero σ] (c : ℝ) :
    jointExpect σ n W (fun _ _ => c) = c := by
  rw [jointExpect_seed_indep, stringExpect_const]

theorem jointExpect_add (σ n W : ℕ) [NeZero σ]
    (f g : (Fin n → Fin σ) → Fin (2 ^ (W - 1)) → ℝ) :
    jointExpect σ n W (fun x s => f x s + g x s) =
      jointExpect σ n W f + jointExpect σ n W g := by
  unfold jointExpect
  have hfn : (fun x => (∑ s : Fin (2 ^ (W - 1)), (f x s + g x s)) / ((2 ^ (W - 1) : ℕ) : ℝ)) =
      fun x => (∑ s : Fin (2 ^ (W - 1)), f x s) / ((2 ^ (W - 1) : ℕ) : ℝ) +
        (∑ s : Fin (2 ^ (W - 1)), g x s) / ((2 ^ (W - 1) : ℕ) : ℝ) := by
    funext x
    rw [Finset.sum_add_distrib, add_div]
  rw [hfn, stringExpect_add]

theorem jointExpect_le (σ n W : ℕ) [NeZero σ]
    {f g : (Fin n → Fin σ) → Fin (2 ^ (W - 1)) → ℝ}
    (h : ∀ x s, f x s ≤ g x s) :
    jointExpect σ n W f ≤ jointExpect σ n W g := by
  unfold jointExpect
  refine stringExpect_mono fun x => ?_
  gcongr with s _
  exact h x s

theorem jointExpect_list_sum {α : Type*} (σ n W : ℕ) [NeZero σ]
    (qs : (Fin n → Fin σ) → List α)
    (cost : (Fin n → Fin σ) → Fin (2 ^ (W - 1)) → α → ℝ)
    {B : ℝ}
    (hB : ∀ x, ∀ q ∈ qs x,
      (∑ s : Fin (2 ^ (W - 1)), cost x s q) / ((2 ^ (W - 1) : ℕ) : ℝ) ≤ B) :
    jointExpect σ n W (fun x s => ((qs x).map (cost x s)).sum) ≤
      stringExpect σ n (fun x => ((qs x).length : ℝ) * B) := by
  unfold jointExpect
  refine stringExpect_mono fun x => ?_
  have hswap : ∀ (ls : List α),
      (∑ s : Fin (2 ^ (W - 1)), (ls.map (cost x s)).sum) / ((2 ^ (W - 1) : ℕ) : ℝ) =
        (ls.map fun q =>
          (∑ s : Fin (2 ^ (W - 1)), cost x s q) / ((2 ^ (W - 1) : ℕ) : ℝ)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div, ih]
  have hsum_le : ∀ (ls : List α),
      (∀ q ∈ ls, (∑ s : Fin (2 ^ (W - 1)), cost x s q) / ((2 ^ (W - 1) : ℕ) : ℝ) ≤ B) →
      (ls.map fun q =>
        (∑ s : Fin (2 ^ (W - 1)), cost x s q) / ((2 ^ (W - 1) : ℕ) : ℝ)).sum ≤
        (ls.length : ℝ) * B := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hls a List.mem_cons_self
      have h2 := ih fun q hq => hls q (List.mem_cons_of_mem _ hq)
      linarith
  rw [hswap (qs x)]
  exact hsum_le (qs x) (hB x)

end JointExpectation

section GenericPackedIndex

/-- Packed `(key, id)` pairs for a list of words over `Fin σ`, padded to length `lam'`. -/
def packedWordPairs (σ lam' : ℕ) (words : List (List (Fin σ))) : List (ℕ × ℕ) :=
  (List.range words.length).map fun j => (packPadded σ lam' (words.getD j []), j)

/-- Number of LSD radix-sort passes in base `max n 2` to sort `W`-bit keys. -/
@[expose] def radixPasses (n W : ℕ) : ℕ :=
  Nat.clog (max n 2) (2 ^ W) + 1

/-- `radixPasses m W` never exceeds `W + 1` since `max m 2 ≥ 2`. -/
theorem radixPasses_le_add_one (m W : ℕ) : radixPasses m W ≤ W + 1 := by
  unfold radixPasses
  refine Nat.add_le_add_right ?_ 1
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < max m 2)]
  exact Nat.pow_le_pow_left (by omega) W

/-- When `n ≤ (max m 2) ^ 2` and `4 ≤ n`, `radixPasses m W ≤ 2 * (C + 1)` whenever
`radixPasses n W ≤ C + 1`. -/
theorem radixPasses_le_two_mul_of_le_sq {n m W C : ℕ} (hn : 4 ≤ n)
    (hbig : n ≤ max m 2 * max m 2) (hpn : radixPasses n W ≤ C + 1) :
    radixPasses m W ≤ 2 * (C + 1) := by
  unfold radixPasses at hpn ⊢
  have hmax : max n 2 = n := by omega
  rw [hmax] at hpn
  have h1 : 2 ^ W ≤ n ^ C := (Nat.clog_le_iff_le_pow (by omega : 1 < n)).mp (by omega)
  have h2 : n ^ C ≤ (max m 2 * max m 2) ^ C := Nat.pow_le_pow_left hbig _
  have h3 : (max m 2 * max m 2) ^ C = (max m 2) ^ (2 * C) := by rw [← sq, ← pow_mul]
  have h4 : Nat.clog (max m 2) (2 ^ W) ≤ 2 * C :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < max m 2)).mpr (by omega)
  omega

/-- Radix-sorted array of `(packPadded σ lam' (words[j]), j)` pairs. -/
def buildSortedPacked (σ lam' : ℕ) (words : List (List (Fin σ))) : Array (ℕ × ℕ) :=
  let base := max words.length 2
  let W := Nat.clog 2 (σ + 1) * lam'
  (radixSort base (radixPasses words.length W) (packedWordPairs σ lam' words)).toArray

theorem buildSortedPacked_perm (σ lam' : ℕ) (words : List (List (Fin σ))) :
    (buildSortedPacked σ lam' words).toList.Perm (packedWordPairs σ lam' words) := by
  unfold buildSortedPacked
  exact radixSort_perm (by omega : 0 < max words.length 2) _ _

theorem buildSortedPacked_size (σ lam' : ℕ) (words : List (List (Fin σ))) :
    (buildSortedPacked σ lam' words).size = words.length := by
  have h := (buildSortedPacked_perm σ lam' words).length_eq
  simpa [packedWordPairs] using h

theorem buildSortedPacked_bound (σ lam' : ℕ) (words : List (List (Fin σ))) :
    ∀ i (hi : i < (buildSortedPacked σ lam' words).size),
      ((buildSortedPacked σ lam' words)[i]'hi).1 < 2 ^ (Nat.clog 2 (σ + 1) * lam') := by
  intro i hi
  have hmem : (buildSortedPacked σ lam' words)[i]'hi ∈ packedWordPairs σ lam' words :=
    (buildSortedPacked_perm σ lam' words).subset (Array.getElem_mem_toList hi)
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
  rw [← hj]
  exact packPadded_lt_two_pow σ lam' _

theorem buildSortedPacked_sorted (σ lam' : ℕ) (words : List (List (Fin σ))) :
    (buildSortedPacked σ lam' words).toList.Pairwise fun a b => a.1 ≤ b.1 := by
  unfold buildSortedPacked
  have hbase : 1 < max words.length 2 := by omega
  refine radixSort_sorted (by omega) fun x hx => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  have hlt := packPadded_lt_two_pow σ lam' (words.getD j [])
  have hpow : 2 ^ (Nat.clog 2 (σ + 1) * lam') ≤
      (max words.length 2) ^ radixPasses words.length (Nat.clog 2 (σ + 1) * lam') := by
    have h1 : 2 ^ (Nat.clog 2 (σ + 1) * lam') ≤
        (max words.length 2) ^ Nat.clog (max words.length 2) (2 ^ (Nat.clog 2 (σ + 1) * lam')) :=
      Nat.le_pow_clog hbase _
    exact h1.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  exact lt_of_lt_of_le hlt hpow

theorem buildSortedPacked_getElem_spec (σ lam' : ℕ) (words : List (List (Fin σ)))
    (r : ℕ) (hr : r < (buildSortedPacked σ lam' words).size) :
    let e := (buildSortedPacked σ lam' words)[r]'hr
    e.2 < words.length ∧ e.1 = packPadded σ lam' (words.getD e.2 []) := by
  have hmem : (buildSortedPacked σ lam' words)[r]'hr ∈ packedWordPairs σ lam' words :=
    (buildSortedPacked_perm σ lam' words).subset (Array.getElem_mem_toList hr)
  obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hmem
  rw [← hjeq]
  exact ⟨List.mem_range.mp hj, rfl⟩

theorem buildSortedPacked_snd_nodup (σ lam' : ℕ) (words : List (List (Fin σ))) :
    ((buildSortedPacked σ lam' words).toList.map Prod.snd).Nodup := by
  have hperm := (buildSortedPacked_perm σ lam' words).map Prod.snd
  have hmap : (packedWordPairs σ lam' words).map Prod.snd = List.range words.length := by
    simp [packedWordPairs, Function.comp_def]
  rw [hmap] at hperm
  exact hperm.nodup_iff.mpr List.nodup_range

/-- Build the inverse rank array `rankOf` (`rankOf[j] = r` iff `sorted[r].2 = j`) in `O(n)`. -/
def buildRankOf (n : ℕ) (sorted : Array (ℕ × ℕ)) : Array ℕ :=
  (List.range sorted.size).foldl
    (fun acc r =>
      if hr : r < sorted.size then
        let j := (sorted[r]'hr).2
        if hj : j < acc.size then acc.set j r hj else acc
      else acc)
    (Array.replicate n 0)

theorem buildRankOf_size (n : ℕ) (sorted : Array (ℕ × ℕ)) :
    (buildRankOf n sorted).size = n := by
  unfold buildRankOf
  have h : ∀ (rs : List ℕ) (init : Array ℕ), init.size = n →
      (rs.foldl (fun acc r =>
        if hr : r < sorted.size then
          let j := (sorted[r]'hr).2
          if hj : j < acc.size then acc.set j r hj else acc
        else acc) init).size = n := by
    intro rs
    induction rs with
    | nil => intro init hsz; exact hsz
    | cons r rs ih =>
      intro init hsz
      simp only [List.foldl_cons]
      refine ih _ ?_
      split_ifs <;> simp [hsz]
  exact h _ _ (by simp)

theorem buildRankOf_spec (n : ℕ) (sorted : Array (ℕ × ℕ))
    (hnd : (sorted.toList.map Prod.snd).Nodup)
    (hb : ∀ r (hr : r < sorted.size), (sorted[r]'hr).2 < n) :
    ∀ r (hr : r < sorted.size),
      (buildRankOf n sorted)[(sorted[r]'hr).2]'(by rw [buildRankOf_size]; exact hb r hr) = r := by
  unfold buildRankOf
  let step : Array ℕ → ℕ → Array ℕ := fun acc r =>
    if hr : r < sorted.size then
      let j := (sorted[r]'hr).2
      if hj : j < acc.size then acc.set j r hj else acc
    else acc
  have hstep_sz : ∀ acc r, (step acc r).size = acc.size := by
    intro acc r; dsimp only [step]; split_ifs <;> simp
  have hfold_sz : ∀ (rs : List ℕ) (acc : Array ℕ), (rs.foldl step acc).size = acc.size := by
    intro rs; induction rs with
    | nil => intro _; rfl
    | cons r rs ih => intro acc; simp only [List.foldl_cons, ih, hstep_sz]
  have hinj : ∀ r₁ r₂ (h₁ : r₁ < sorted.size) (h₂ : r₂ < sorted.size),
      (sorted[r₁]'h₁).2 = (sorted[r₂]'h₂).2 → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂ heq
    have hnd_get := List.pairwise_iff_getElem.mp hnd
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnd_get r₁ r₂ (by simpa using h₁) (by simpa using h₂) hlt (by simpa using heq)
    · exact hnd_get r₂ r₁ (by simpa using h₂) (by simpa using h₁) hgt (by simpa using heq.symm)
  have hfold_get : ∀ (rs : List ℕ) (acc : Array ℕ) (hsz : acc.size = n),
      (∀ r ∈ rs, r < sorted.size) → rs.Nodup →
      ∀ r (hr : r < sorted.size),
        (r ∈ rs →
          (rs.foldl step acc)[(sorted[r]'hr).2]'(by rw [hfold_sz, hsz]; exact hb r hr) = r) ∧
        (r ∉ rs →
          (rs.foldl step acc)[(sorted[r]'hr).2]'(by rw [hfold_sz, hsz]; exact hb r hr) =
            acc[(sorted[r]'hr).2]'(by rw [hsz]; exact hb r hr)) := by
    intro rs
    induction rs with
    | nil =>
      intro acc hsz _ _ r _
      exact ⟨fun h => by simp at h, fun _ => rfl⟩
    | cons r0 rs ih =>
      intro acc hsz hlt hnd_rs r hr
      have hr0_lt : r0 < sorted.size := hlt r0 List.mem_cons_self
      have hnd_pair := List.nodup_cons.mp hnd_rs
      have hstep_eq : step acc r0 =
          acc.set (sorted[r0]'hr0_lt).2 r0 (by rw [hsz]; exact hb r0 hr0_lt) := by
        simp only [step, hr0_lt, ↓reduceDIte]
        have hlt_sz : (sorted[r0]'hr0_lt).2 < acc.size := by rw [hsz]; exact hb r0 hr0_lt
        simp only [hlt_sz, ↓reduceDIte]
      have hih := ih (step acc r0) (by rw [hstep_sz, hsz])
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hnd_pair.2 r hr
      constructor
      · intro hmem
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · rw [hih.2 hnd_pair.1]
          simp [hstep_eq]
        · exact hih.1 hmem'
      · intro hnmem
        simp only [List.foldl_cons]
        have hne : r ≠ r0 := fun h => hnmem (h ▸ List.mem_cons_self)
        have hnot_rs : r ∉ rs := fun h => hnmem (List.mem_cons_of_mem _ h)
        rw [hih.2 hnot_rs]
        have hne_j : (sorted[r0]'hr0_lt).2 ≠ (sorted[r]'hr).2 :=
          fun hEq => hne (hinj r0 r hr0_lt hr hEq).symm
        simp only [hstep_eq]
        exact Array.getElem_set_ne (by rw [hsz]; exact hb r0 hr0_lt)
          (by rw [hsz]; exact hb r hr) hne_j
  intro r hr
  exact (hfold_get (List.range sorted.size) (Array.replicate n 0) (by simp)
    (fun _ h => List.mem_range.mp h) List.nodup_range r hr).1 (List.mem_range.mpr hr)

theorem buildRankOf_bijective (σ lam' : ℕ) (words : List (List (Fin σ))) :
    let sorted := buildSortedPacked σ lam' words
    let rankOf := buildRankOf words.length sorted
    (∀ r (hr : r < sorted.size),
      rankOf[(sorted[r]'hr).2]'(by
        rw [buildRankOf_size]; exact (buildSortedPacked_getElem_spec σ lam' words r hr).1) = r) ∧
    (∀ j (hj : j < words.length),
      ∃ r, ∃ hr : r < sorted.size,
        (sorted[r]'hr).2 = j ∧
        rankOf[j]'(by rw [buildRankOf_size]; exact hj) = r) := by
  dsimp only
  set sorted := buildSortedPacked σ lam' words
  set rankOf := buildRankOf words.length sorted
  have hspec := buildRankOf_spec words.length sorted (buildSortedPacked_snd_nodup σ lam' words)
    (fun r hr => (buildSortedPacked_getElem_spec σ lam' words r hr).1)
  refine ⟨hspec, fun j hj => ?_⟩
  have hmem : (packPadded σ lam' (words.getD j []), j) ∈ sorted.toList :=
    (buildSortedPacked_perm σ lam' words).symm.subset
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
  have hr' : r < sorted.size := by simpa using hr
  have hsnd : (sorted[r]'hr').2 = j := by
    have : sorted[r]'hr' = (packPadded σ lam' (words.getD j []), j) := hget
    rw [this]
  have hrank : rankOf[j]'(by rw [buildRankOf_size]; exact hj) = r := by
    have := hspec r hr'
    simpa [hsnd] using this
  exact ⟨r, hr', hsnd, hrank⟩

/-- Combine two optional `(matchLen, wordId)` candidates by preferring the larger `matchLen`. -/
@[expose] def bestOptCand (a b : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some p, some q => if q.1 > p.1 then some q else some p

/-- Combining `none` on the left returns the right candidate. -/
@[simp] theorem bestOptCand_none_left (b : Option (ℕ × ℕ)) : bestOptCand none b = b := rfl

/-- Combining `none` on the right returns the left candidate. -/
@[simp] theorem bestOptCand_none_right (a : Option (ℕ × ℕ)) : bestOptCand a none = a := by
  cases a <;> rfl

/-- Any `some` output of `bestOptCand a b` comes from either `a` or `b`. -/
theorem bestOptCand_mem {a b : Option (ℕ × ℕ)} {p : ℕ × ℕ} (h : bestOptCand a b = some p) :
    a = some p ∨ b = some p := by
  cases a with
  | none => exact Or.inr h
  | some p0 =>
    cases b with
    | none => exact Or.inl h
    | some q0 =>
      dsimp only [bestOptCand] at h
      split_ifs at h
      · exact Or.inr h
      · exact Or.inl h

/-- `bestOptCand a b` preserves or improves the score of any `some` left argument. -/
theorem bestOptCand_ge_left {a b : Option (ℕ × ℕ)} {p : ℕ × ℕ} (ha : a = some p) :
    ∃ q, bestOptCand a b = some q ∧ p.1 ≤ q.1 := by
  subst ha
  cases b with
  | none => exact ⟨p, rfl, le_rfl⟩
  | some q0 =>
    dsimp only [bestOptCand]
    split_ifs with hgt
    · exact ⟨q0, rfl, by omega⟩
    · exact ⟨p, rfl, le_rfl⟩

/-- `bestOptCand a b` preserves or improves the score of any `some` right argument. -/
theorem bestOptCand_ge_right {a b : Option (ℕ × ℕ)} {p : ℕ × ℕ} (hb : b = some p) :
    ∃ q, bestOptCand a b = some q ∧ p.1 ≤ q.1 := by
  subst hb
  cases a with
  | none => exact ⟨p, rfl, le_rfl⟩
  | some p0 =>
    dsimp only [bestOptCand]
    split_ifs with hgt
    · exact ⟨p, rfl, le_rfl⟩
    · exact ⟨p0, rfl, by omega⟩

/-- Folding `bestOptCand` over a list preserves soundness, maximizes score, and sums step counts. -/
theorem foldl_bestOptCand_spec {α : Type*} (eval : α → Option (ℕ × ℕ) × ℕ)
    (P : ℕ × ℕ → Prop) :
    ∀ (ls : List α) (init : Option (ℕ × ℕ) × ℕ),
      (∀ p, init.1 = some p → P p) →
      (∀ a ∈ ls, ∀ p, (eval a).1 = some p → P p) →
      let out := ls.foldl (fun acc a =>
        let r := eval a; (bestOptCand acc.1 r.1, acc.2 + r.2)) init
      (∀ p, out.1 = some p → P p) ∧
      (∀ p, init.1 = some p → ∃ q, out.1 = some q ∧ p.1 ≤ q.1) ∧
      (∀ a ∈ ls, ∀ p, (eval a).1 = some p → ∃ q, out.1 = some q ∧ p.1 ≤ q.1) ∧
      out.2 = init.2 + (ls.map fun a => (eval a).2).sum := by
  intro ls
  induction ls with
  | nil =>
    intro init hinit _
    exact ⟨hinit, fun p hp => ⟨p, hp, le_rfl⟩, fun _ ha => by simp at ha, by simp⟩
  | cons a as ih =>
    intro init hinit hall
    have ha_sound : ∀ p, (eval a).1 = some p → P p := hall a List.mem_cons_self
    have hnext_sound : ∀ p, bestOptCand init.1 (eval a).1 = some p → P p := by
      intro p hp
      cases hi0 : init.1 with
      | none =>
        rw [hi0] at hp; exact ha_sound p (by simpa [bestOptCand] using hp)
      | some p0 =>
        cases he : (eval a).1 with
        | none =>
          rw [hi0, he] at hp
          simp only [bestOptCand, Option.some.injEq] at hp
          subst hp; exact hinit p0 hi0
        | some pa =>
          rw [hi0, he] at hp; dsimp only [bestOptCand] at hp
          split_ifs at hp
          · simp only [Option.some.injEq] at hp; subst hp; exact ha_sound pa he
          · simp only [Option.some.injEq] at hp; subst hp; exact hinit p0 hi0
    have hih := ih (bestOptCand init.1 (eval a).1, init.2 + (eval a).2) hnext_sound
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine ⟨hih.1, ?_, ?_, ?_⟩
    · intro p hp
      have h1 : ∃ p', bestOptCand init.1 (eval a).1 = some p' ∧ p.1 ≤ p'.1 := by
        rw [hp]
        cases he : (eval a).1 with
        | none => exact ⟨p, rfl, le_rfl⟩
        | some pa =>
          dsimp only [bestOptCand]; split_ifs with hgt
          · exact ⟨pa, rfl, by omega⟩
          · exact ⟨p, rfl, le_rfl⟩
      obtain ⟨p', hp', hle1⟩ := h1
      obtain ⟨q, hq, hle2⟩ := hih.2.1 p' hp'
      exact ⟨q, hq, le_trans hle1 hle2⟩
    · intro x hx p hp
      rcases List.mem_cons.mp hx with rfl | hx'
      · have h1 : ∃ p', bestOptCand init.1 (eval x).1 = some p' ∧ p.1 ≤ p'.1 := by
          rw [hp]
          cases hi0 : init.1 with
          | none => exact ⟨p, rfl, le_rfl⟩
          | some p0 =>
            dsimp only [bestOptCand]; split_ifs with hgt
            · exact ⟨p, rfl, le_rfl⟩
            · exact ⟨p0, rfl, by omega⟩
        obtain ⟨p', hp', hle1⟩ := h1
        obtain ⟨q, hq, hle2⟩ := hih.2.1 p' hp'
        exact ⟨q, hq, le_trans hle1 hle2⟩
      · exact hih.2.2.1 x hx' p hp
    · simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hih.2.2.2]; omega

/-- Query the static $y$-fast trie for the longest prefix match (up to `lam'`) of `z` against
all indexed words whose ranks lie outside `redir.excl`, returning `(best (len, wordId), steps)`. -/
def queryBestOutside (σ lam' : ℕ) (sorted : Array (ℕ × ℕ))
    (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * lam'))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam' - 1)))
    (redir : RedirectTable) (z : List (Fin σ)) : Option (ℕ × ℕ) × ℕ :=
  let b := Nat.clog 2 (σ + 1)
  let q := packPadded σ lam' z
  let res := yFastQuerySplit trie seed q
  let rSplit := res.1
  let evalRank : Option ℕ → Option (ℕ × ℕ) := fun opt =>
    match opt with
    | none => none
    | some r =>
      if hr : r < sorted.size then
        let e := sorted[r]'hr
        some (min (xorLcp b lam' q e.1) (min z.length lam'), e.2)
      else none
  let leftCand := if 0 < rSplit then evalRank (redir.leftMap (rSplit - 1)) else none
  let rightCand := evalRank (redir.rightMap rSplit)
  (bestOptCand leftCand rightCand, res.2 + 4)

/-- Deterministic soundness and optimality of `queryBestOutside` for EVERY seed `seed`. -/
theorem queryBestOutside_spec {σ lam' : ℕ} (hσ : 1 ≤ σ) (hlam' : 1 ≤ lam')
    (words : List (List (Fin σ)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam' - 1)))
    (excl : Finset ℕ) (z : List (Fin σ)) :
    let sorted := buildSortedPacked σ lam' words
    let rankOf := buildRankOf words.length sorted
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam') sorted seed
    let redir := buildRedirectTable words.length excl
    let out := (queryBestOutside σ lam' sorted trie seed redir z).1
    (∀ p j, out = some (p, j) →
      ∃ hj : j < words.length,
        rankOf[j]'(by rw [buildRankOf_size]; exact hj) ∉ excl ∧
        p = min (List.lcpLen z (words.getD j [])) lam') ∧
    (∀ j (hj : j < words.length),
      rankOf[j]'(by rw [buildRankOf_size]; exact hj) ∉ excl →
      ∃ p bestJ, out = some (p, bestJ) ∧
        min (List.lcpLen z (words.getD j [])) lam' ≤ p) := by
  dsimp only
  let b := Nat.clog 2 (σ + 1)
  have hb : 0 < b := Nat.clog_pos (by norm_num) (by omega)
  let W := b * lam'
  have hW : 1 ≤ W := Nat.mul_pos hb hlam'
  let sorted := buildSortedPacked σ lam' words
  let rankOf := buildRankOf words.length sorted
  let trie := buildYFastTrie W sorted seed
  let redir := buildRedirectTable words.length excl
  have hbij := buildRankOf_bijective σ lam' words
  have hsorted_pw := buildSortedPacked_sorted σ lam' words
  have hsorted_bd := buildSortedPacked_bound σ lam' words
  have hsorted_sz : sorted.size = words.length := buildSortedPacked_size σ lam' words
  set q := packPadded σ lam' z
  have hq_lt : q < 2 ^ W := packPadded_lt_two_pow σ lam' z
  have hsplit := yFastQuerySplit_spec hW sorted hsorted_pw hsorted_bd seed q
  set rSplit := (yFastQuerySplit trie seed q).1
  have hrSplit_le : rSplit ≤ sorted.size := hsplit.1
  let evalRank : Option ℕ → Option (ℕ × ℕ) := fun opt =>
    match opt with
    | none => none
    | some r =>
      if hr : r < sorted.size then
        let e := sorted[r]'hr
        some (min (xorLcp b lam' q e.1) (min z.length lam'), e.2)
      else none
  let leftCand := if 0 < rSplit then evalRank (redir.leftMap (rSplit - 1)) else none
  let rightCand := evalRank (redir.rightMap rSplit)
  have hout_eq : (queryBestOutside σ lam' sorted trie seed redir z).1 =
      bestOptCand leftCand rightCand := rfl
  have heval_sound : ∀ opt, (∀ r, opt = some r → r < sorted.size ∧ r ∉ excl) →
      ∀ p j, evalRank opt = some (p, j) →
        ∃ hj : j < words.length,
          rankOf[j]'(by rw [buildRankOf_size]; exact hj) ∉ excl ∧
          p = min (List.lcpLen z (words.getD j [])) lam' := by
    intro opt hopt p j hEq
    cases opt with
    | none => simp [evalRank] at hEq
    | some r =>
      obtain ⟨hr, hrexcl⟩ := hopt r rfl
      simp only [evalRank, hr, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hsp := buildSortedPacked_getElem_spec σ lam' words r hr
      refine ⟨hsp.1, ?_, ?_⟩
      · have hrk : rankOf[(sorted[r]'hr).2]'(by rw [buildRankOf_size]; exact hsp.1) = r :=
          hbij.1 r hr
        rw [hrk]; exact hrexcl
      · rw [hsp.2]
        exact min_xorLcp_packPadded_eq hσ lam' z (words.getD (sorted[r]'hr).2 [])
  have hleft_opt : ∀ r, (if 0 < rSplit then redir.leftMap (rSplit - 1) else none) = some r →
      r < sorted.size ∧ r ∉ excl := by
    intro r hr
    by_cases hpos : 0 < rSplit
    · simp only [hpos, ↓reduceIte] at hr
      have hsp := leftOutside_spec excl (rSplit - 1)
      have hEq : leftOutside excl (rSplit - 1) = some r := by
        rw [← buildRedirectTable_left_eq words.length excl (rSplit - 1)]; exact hr
      rw [hEq] at hsp
      exact ⟨by omega, hsp.2.1⟩
    · simp only [hpos, ↓reduceIte] at hr
      exact absurd hr (by simp)
  have hright_opt : ∀ r, redir.rightMap rSplit = some r → r < sorted.size ∧ r ∉ excl := by
    intro r hr
    have hsp := rightOutside_spec excl words.length rSplit
    have hEq : rightOutside excl words.length rSplit = some r := by
      rw [← buildRedirectTable_right_eq words.length excl rSplit]; exact hr
    rw [hEq] at hsp
    exact ⟨by omega, hsp.2.2.1⟩
  have hleft_sound : ∀ p j, leftCand = some (p, j) →
      ∃ hj : j < words.length,
        rankOf[j]'(by rw [buildRankOf_size]; exact hj) ∉ excl ∧
        p = min (List.lcpLen z (words.getD j [])) lam' := by
    intro p j hEq
    have hlc : leftCand = evalRank (if 0 < rSplit then redir.leftMap (rSplit - 1) else none) := by
      dsimp only [leftCand]; split_ifs <;> rfl
    rw [hlc] at hEq
    exact heval_sound _ hleft_opt p j hEq
  have hright_sound := heval_sound (redir.rightMap rSplit) hright_opt
  constructor
  · intro p j hEq
    have hEq' : bestOptCand leftCand rightCand = some (p, j) := by
      rw [← hout_eq]; exact hEq
    cases hl : leftCand with
    | none =>
      rw [hl] at hEq'
      exact hright_sound p j (by simpa [bestOptCand] using hEq')
    | some pl =>
      cases hr : rightCand with
      | none =>
        rw [hl, hr] at hEq'
        have hpl : pl = (p, j) := Option.some.inj (by simpa [bestOptCand] using hEq')
        exact hleft_sound p j (hpl ▸ hl)
      | some pr =>
        rw [hl, hr] at hEq'
        dsimp only [bestOptCand] at hEq'
        split_ifs at hEq'
        · have hpr : pr = (p, j) := Option.some.inj hEq'
          exact hright_sound p j (hpr ▸ hr)
        · have hpl : pl = (p, j) := Option.some.inj hEq'
          exact hleft_sound p j (hpl ▸ hl)
  · intro j hj hj_out
    obtain ⟨r, hr, hsnd, hrank⟩ := hbij.2 j hj
    have hr_out : r ∉ excl := by rwa [← hrank]
    let keys : Array ℕ := sorted.map Prod.fst
    have hkeys_sz : keys.size = sorted.size := by simp [keys]
    have hkeys_sorted : ∀ i₁ i₂ (h12 : i₁ ≤ i₂) (hi₂ : i₂ < keys.size),
        keys[i₁]'(by omega) ≤ keys[i₂]'hi₂ := by
      intro i₁ i₂ h12 hi₂
      simp only [keys, Array.getElem_map]
      by_cases heq : i₁ = i₂
      · subst heq; exact le_rfl
      · have h1 : i₁ < sorted.toList.length := by rw [Array.length_toList, ← hkeys_sz]; omega
        have h2 : i₂ < sorted.toList.length := by rw [Array.length_toList, ← hkeys_sz]; omega
        exact (List.pairwise_iff_getElem.mp hsorted_pw) i₁ i₂ h1 h2 (by omega)
    have hkeys_bd : ∀ i (hi : i < keys.size), keys[i]'hi < 2 ^ W := by
      intro i hi; simp only [keys, Array.getElem_map]
      exact hsorted_bd i (by rw [← hkeys_sz]; exact hi)
    have hred := redirection_attains_max_outside (r_split := rSplit) hb keys hkeys_sorted hkeys_bd
      excl hq_lt (by rw [hkeys_sz]; exact hrSplit_le)
      (fun i hi => by
        simp only [keys, Array.getElem_map]
        exact le_of_lt (hsplit.2.1 i (lt_of_lt_of_le hi hrSplit_le) hi))
      (fun i hi hge => by
        simp only [keys, Array.getElem_map]
        exact hsplit.2.2 i (by rw [← hkeys_sz]; exact hi) hge)
      r (by rw [hkeys_sz]; exact hr) hr_out
    have hr_k : r < keys.size := by rw [hkeys_sz]; exact hr
    have hxor_r : min (xorLcp b lam' q (keys[r]'hr_k)) (min z.length lam') =
        min (List.lcpLen z (words.getD j [])) lam' := by
      simp only [keys, Array.getElem_map]
      have hsp := buildSortedPacked_getElem_spec σ lam' words r hr
      rw [hsp.2, hsnd]
      exact min_xorLcp_packPadded_eq hσ lam' z (words.getD j [])
    have hcand_val : (∀ p, leftCand = some p →
        ∃ best, bestOptCand leftCand rightCand = some best ∧ p.1 ≤ best.1) ∧
        (∀ p, rightCand = some p →
        ∃ best, bestOptCand leftCand rightCand = some best ∧ p.1 ≤ best.1) := by
      constructor
      · intro p hp
        rw [hp]
        cases hr' : rightCand with
        | none => exact ⟨p, rfl, le_rfl⟩
        | some pr =>
          dsimp only [bestOptCand]
          split_ifs with hgt
          · exact ⟨pr, rfl, by omega⟩
          · exact ⟨p, rfl, le_rfl⟩
      · intro p hp
        rw [hp]
        cases hl' : leftCand with
        | none => exact ⟨p, rfl, le_rfl⟩
        | some pl =>
          dsimp only [bestOptCand]
          split_ifs with hgt
          · exact ⟨p, rfl, le_rfl⟩
          · exact ⟨pl, rfl, by omega⟩
    have hzero_case : xorLcp b lam' q (keys[r]'hr_k) = 0 →
        ∃ p bestJ, bestOptCand leftCand rightCand = some (p, bestJ) ∧
          min (List.lcpLen z (words.getD j [])) lam' ≤ p := by
      intro h0
      by_cases hrr : r < rSplit
      · have hpos : 0 < rSplit := by omega
        have hspL := leftOutside_spec excl (rSplit - 1)
        cases hlo : leftOutside excl (rSplit - 1) with
        | none => rw [hlo] at hspL; exact absurd (hspL r (by omega)) hr_out
        | some l =>
          rw [hlo] at hspL
          have hl_lt : l < sorted.size := by omega
          have hlc : leftCand =
              some (min (xorLcp b lam' q (sorted[l]'hl_lt).1) (min z.length lam'),
                (sorted[l]'hl_lt).2) := by
            dsimp only [leftCand, evalRank]; simp only [hpos, ↓reduceIte]
            rw [buildRedirectTable_left_eq, hlo]; simp [hl_lt]
          obtain ⟨best, hbest, _⟩ := hcand_val.1 _ hlc
          exact ⟨best.1, best.2, hbest, by rw [← hxor_r, h0]; simp⟩
      · have hspR := rightOutside_spec excl words.length rSplit
        cases hro : rightOutside excl words.length rSplit with
        | none => rw [hro] at hspR; exact absurd (hspR r (by omega) (by omega)) hr_out
        | some u =>
          rw [hro] at hspR
          have hu_lt : u < sorted.size := by omega
          have hrc : rightCand =
              some (min (xorLcp b lam' q (sorted[u]'hu_lt).1) (min z.length lam'),
                (sorted[u]'hu_lt).2) := by
            dsimp only [rightCand, evalRank]
            rw [buildRedirectTable_right_eq, hro]; simp [hu_lt]
          obtain ⟨best, hbest, _⟩ := hcand_val.2 _ hrc
          exact ⟨best.1, best.2, hbest, by rw [← hxor_r, h0]; simp⟩
    rcases le_max_iff.mp hred with hredL | hredR
    · by_cases hpos : 0 < rSplit
      · cases hlo : leftOutside excl (rSplit - 1) with
        | none =>
          simp only [hpos, ↓reduceIte, hlo] at hredL
          change ∃ p bestJ, bestOptCand leftCand rightCand = some (p, bestJ) ∧ _
          exact hzero_case (Nat.eq_zero_of_le_zero hredL)
        | some l =>
          have hspL := leftOutside_spec excl (rSplit - 1)
          rw [hlo] at hspL
          have hl_lt : l < sorted.size := by omega
          have hlc : leftCand =
              some (min (xorLcp b lam' q (sorted[l]'hl_lt).1) (min z.length lam'),
                (sorted[l]'hl_lt).2) := by
            dsimp only [leftCand, evalRank]; simp only [hpos, ↓reduceIte]
            rw [buildRedirectTable_left_eq, hlo]; simp [hl_lt]
          obtain ⟨best, hbest, hle⟩ := hcand_val.1 _ hlc
          have hred' : xorLcp b lam' q (sorted[r]'hr).1 ≤ xorLcp b lam' q (sorted[l]'hl_lt).1 := by
            have hl_k : l < keys.size := by omega
            simp only [hpos, ↓reduceIte, hlo, hl_k, ↓reduceDIte, keys, Array.getElem_map] at hredL
            exact hredL
          refine ⟨best.1, best.2, by rw [hout_eq]; exact hbest, ?_⟩
          have hxor_r' : min (xorLcp b lam' q (sorted[r]'hr).1) (min z.length lam') =
              min (List.lcpLen z (words.getD j [])) lam' := by
            simpa [keys, Array.getElem_map] using hxor_r
          rw [← hxor_r']
          exact le_trans (min_le_min_right _ hred') hle
      · simp only [hpos, ↓reduceIte] at hredL
        change ∃ p bestJ, bestOptCand leftCand rightCand = some (p, bestJ) ∧ _
        exact hzero_case (Nat.eq_zero_of_le_zero hredL)
    · have hro_eq : rightOutside excl keys.size rSplit = rightOutside excl words.length rSplit := by
        rw [hkeys_sz, hsorted_sz]
      rw [hro_eq] at hredR
      cases hro : rightOutside excl words.length rSplit with
      | none =>
        rw [hro] at hredR
        change ∃ p bestJ, bestOptCand leftCand rightCand = some (p, bestJ) ∧ _
        exact hzero_case (Nat.eq_zero_of_le_zero hredR)
      | some u =>
        have hspR := rightOutside_spec excl words.length rSplit
        rw [hro] at hspR
        have hu_lt : u < sorted.size := by omega
        have hrc : rightCand =
            some (min (xorLcp b lam' q (sorted[u]'hu_lt).1) (min z.length lam'),
              (sorted[u]'hu_lt).2) := by
          dsimp only [rightCand, evalRank]
          rw [buildRedirectTable_right_eq, hro]; simp [hu_lt]
        obtain ⟨best, hbest, hle⟩ := hcand_val.2 _ hrc
        have hred' : xorLcp b lam' q (sorted[r]'hr).1 ≤ xorLcp b lam' q (sorted[u]'hu_lt).1 := by
          have hu_k : u < keys.size := by omega
          simp only [hro, hu_k, ↓reduceDIte, keys, Array.getElem_map] at hredR
          exact hredR
        refine ⟨best.1, best.2, by rw [hout_eq]; exact hbest, ?_⟩
        have hxor_r' : min (xorLcp b lam' q (sorted[r]'hr).1) (min z.length lam') =
            min (List.lcpLen z (words.getD j [])) lam' := by
          simpa [keys, Array.getElem_map] using hxor_r
        rw [← hxor_r']
        exact le_trans (min_le_min_right _ hred') hle

/-- Seed-average step bound for `queryBestOutside`: `≤ 5 * Nat.clog 2 (W + 1) + 10`. -/
theorem expected_queryBestOutside_cost_le {σ lam' : ℕ} (hσ : 1 ≤ σ) (hlam' : 1 ≤ lam')
    (words : List (List (Fin σ))) (redir : RedirectTable) (z : List (Fin σ)) :
    let W := Nat.clog 2 (σ + 1) * lam'
    let sorted := buildSortedPacked σ lam' words
    (∑ seed : Fin (2 ^ (W - 1)),
      ((queryBestOutside σ lam' sorted (buildYFastTrie W sorted seed) seed redir z).2 : ℝ)) /
      ((2 ^ (W - 1) : ℕ) : ℝ) ≤
      5 * (Nat.clog 2 (W + 1) : ℝ) + 10 := by
  dsimp only
  set W := Nat.clog 2 (σ + 1) * lam'
  have hb : 0 < Nat.clog 2 (σ + 1) := Nat.clog_pos (by norm_num) (by omega)
  have hW : 1 ≤ W := Nat.mul_pos hb hlam'
  set sorted := buildSortedPacked σ lam' words
  have hden : ((2 ^ (W - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hstep : ∀ seed : Fin (2 ^ (W - 1)),
      ((queryBestOutside σ lam' sorted (buildYFastTrie W sorted seed) seed redir z).2 : ℝ) =
      ((yFastQuerySplit (buildYFastTrie W sorted seed) seed (packPadded σ lam' z)).2 : ℝ) + 4 := by
    intro seed
    dsimp only [queryBestOutside]
    push_cast
    rfl
  change (∑ seed : Fin (2 ^ (W - 1)),
      ((queryBestOutside σ lam' sorted (buildYFastTrie W sorted seed) seed redir z).2 : ℝ)) /
      ((2 ^ (W - 1) : ℕ) : ℝ) ≤ 5 * (Nat.clog 2 (W + 1) : ℝ) + 10
  simp_rw [hstep]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hden]
  have hy := expected_yFastQuerySplit_cost_le hW sorted (buildSortedPacked_sorted σ lam' words)
    (buildSortedPacked_bound σ lam' words) (packPadded σ lam' z)
  linarith

end GenericPackedIndex

section ComplexityHelpers

/-- For `n ≥ 4`, `2 ≤ Real.logb 2 n`. -/
theorem two_le_logb_two {n : ℕ} (hn : 4 ≤ n) : (2 : ℝ) ≤ Real.logb 2 n := by
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    (2 : ℝ) = Real.logb 2 4 := h4.symm
    _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn4

/-- For `n ≥ 4`, `1 ≤ Real.logb 2 (Real.logb 2 n)`. -/
theorem one_le_loglog_two {n : ℕ} (hn : 4 ≤ n) : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
  have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [← h2]
  exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (two_le_logb_two hn)

/-- For `n ≥ 4` and `σ ≥ 2`, `Real.logb σ n ≤ Real.logb 2 n`. -/
theorem logb_sigma_le_logb_two {σ n : ℕ} (hσ : 2 ≤ σ) (hn : 4 ≤ n) :
    Real.logb σ n ≤ Real.logb 2 n := by
  have hσR : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogσ_ge : Real.log 2 ≤ Real.log σ := Real.log_le_log (by norm_num) hσR
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hnR
  simp only [Real.logb]
  exact div_le_div_of_nonneg_left hlogn_nn hlog2_pos hlogσ_ge

/-- For `n ≥ 4` and `W ≤ C_W * log_2 n`, `radixPasses n W ≤ Nat.ceil C_W + 1 = O(1)`. -/
theorem radixPasses_le_const {n W : ℕ} {CW : ℝ} (hn : 4 ≤ n)
    (hW : (W : ℝ) ≤ CW * Real.logb 2 n) :
    radixPasses n W ≤ Nat.ceil CW + 1 := by
  unfold radixPasses
  have hmax : max n 2 = n := by omega
  rw [hmax]
  refine Nat.add_le_add_right ?_ 1
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < n)]
  have h1 : (W : ℝ) ≤ (Nat.ceil CW : ℝ) * Real.logb 2 n := by
    have hlogn : 0 ≤ Real.logb 2 n := by linarith [two_le_logb_two hn]
    exact hW.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil CW) hlogn)
  have h2 : ((2 ^ W : ℕ) : ℝ) ≤ ((n ^ Nat.ceil CW : ℕ) : ℝ) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmul : (W : ℝ) * Real.log 2 ≤ (Nat.ceil CW : ℝ) * Real.log n := by
      have hlb : Real.logb 2 n = Real.log n / Real.log 2 := rfl
      rw [hlb] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 hlog2.le
      rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at h3
      exact h3
    calc
      ((2 ^ W : ℕ) : ℝ) = Real.exp ((W : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        ring_nf
      _ ≤ Real.exp ((Nat.ceil CW : ℝ) * Real.log n) := Real.exp_le_exp.mpr hmul
      _ = ((n ^ Nat.ceil CW : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]
        ring_nf
  exact_mod_cast h2

/-- For `n ≥ 4` and `W ≤ C_W * log_2 n` (`C_W ≥ 1`),
`5 * Nat.clog 2 (W + 1) + 10 ≤ (5 * Real.logb 2 (CW + 1) + 20) * log_2(log_2 n)`. -/
theorem queryCost_le_const_mul_loglog {n W : ℕ} {CW : ℝ} (hn : 4 ≤ n) (hCW : 1 ≤ CW)
    (hW : (W : ℝ) ≤ CW * Real.logb 2 n) :
    5 * (Nat.clog 2 (W + 1) : ℝ) + 10 ≤
      (5 * Real.logb 2 (CW + 1) + 20) * Real.logb 2 (Real.logb 2 n) := by
  have hlogn : (2 : ℝ) ≤ Real.logb 2 n := two_le_logb_two hn
  have hloglog : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := one_le_loglog_two hn
  have hclog_le : (Nat.clog 2 (W + 1) : ℝ) ≤ Real.logb 2 (W + 1) + 1 := by
    by_cases h0 : W = 0
    · subst h0; simp
    · have hgt : 1 < W + 1 := by omega
      have hpow : 2 ^ (Nat.clog 2 (W + 1) - 1) < W + 1 :=
        Nat.pow_pred_clog_lt_self 2 hgt
      have hpowR : ((2 : ℝ) ^ (Nat.clog 2 (W + 1) - 1)) < (W + 1 : ℝ) := by exact_mod_cast hpow
      have hlb : ((Nat.clog 2 (W + 1) - 1 : ℕ) : ℝ) < Real.logb 2 (W + 1) := by
        have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpowR
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      have hpos_c : 1 ≤ Nat.clog 2 (W + 1) := Nat.clog_pos (by norm_num) hgt
      have hsub : ((Nat.clog 2 (W + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (W + 1) : ℝ) - 1 := by
        rw [Nat.cast_sub hpos_c, Nat.cast_one]
      linarith
  have hW1 : (W + 1 : ℝ) ≤ (CW + 1) * Real.logb 2 n := by linarith
  have hlogW1 : Real.logb 2 (W + 1) ≤ Real.logb 2 (CW + 1) + Real.logb 2 (Real.logb 2 n) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hW1
    rwa [Real.logb_mul (by linarith) (by linarith)] at h
  have hlogCW_nn : 0 ≤ Real.logb 2 (CW + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have h1 : 5 * Real.logb 2 (CW + 1) + 15 ≤
      (5 * Real.logb 2 (CW + 1) + 15) * Real.logb 2 (Real.logb 2 n) :=
    le_mul_of_one_le_right (by positivity) hloglog
  linarith

/-- For `n ≥ 4` and `1 ≤ k ≤ log_2 n / log_2(log_2 n)`, `k ≤ log_2 n` and
`1 ≤ (log_2 n)^k / k!`. -/
theorem regime_factorial_domination {n k : ℕ} (hn : 4 ≤ n) (_hk : 1 ≤ k)
    (hk_le : (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) :
    (k : ℝ) ≤ Real.logb 2 n ∧
      (1 : ℝ) ≤ (Real.logb 2 n) ^ k / (k.factorial : ℝ) := by
  have hlogn : (2 : ℝ) ≤ Real.logb 2 n := two_le_logb_two hn
  have hloglog : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := one_le_loglog_two hn
  have hk_log : (k : ℝ) ≤ Real.logb 2 n :=
    hk_le.trans (div_le_self (by linarith) hloglog)
  refine ⟨hk_log, ?_⟩
  rw [one_le_div (by positivity)]
  have hfac_le : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  exact hfac_le.trans (pow_le_pow_left₀ (by positivity) hk_log k)

/-- For `n ≥ 4`, `Real.logb 2 n ≤ n`. -/
theorem logb_two_le_self {n : ℕ} (hn : 4 ≤ n) : Real.logb 2 n ≤ (n : ℝ) := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hltR : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hlt
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity : (0 : ℝ) < n) hltR
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  exact h.le

/-- `hammingPrefixCount` is non-increasing when taking prefixes of length `p`. -/
theorem hammingPrefixCount_take_le {α : Type*} [DecidableEq α] :
    ∀ (u v : List α) (p : ℕ), hammingPrefixCount (u.take p) (v.take p) ≤ hammingPrefixCount u v
  | [], _, _ => by simp [hammingPrefixCount]
  | _, [], _ => by simp
  | a :: u, b :: v, 0 => by simp [hammingPrefixCount]
  | a :: u, b :: v, p + 1 => by
    simp only [List.take_succ_cons, hammingPrefixCount]
    have ih := hammingPrefixCount_take_le u v p
    split_ifs <;> omega

/-- `hammingPrefixCount` splits additively across `++` when the left prefixes have equal length. -/
theorem hammingPrefixCount_append_of_length_eq {α : Type*} [DecidableEq α] :
    ∀ {u₁ v₁ : List α}, u₁.length = v₁.length → ∀ (u₂ v₂ : List α),
      hammingPrefixCount (u₁ ++ u₂) (v₁ ++ v₂) =
        hammingPrefixCount u₁ v₁ + hammingPrefixCount u₂ v₂
  | [], [], _, u₂, v₂ => by simp [hammingPrefixCount]
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | a :: u₁, b :: v₁, h, u₂, v₂ => by
    simp only [List.cons_append, hammingPrefixCount]
    have hlen : u₁.length = v₁.length := by simpa using h
    rw [hammingPrefixCount_append_of_length_eq hlen u₂ v₂]
    split_ifs <;> omega

end ComplexityHelpers

end Papers.arxiv_1801_04425
