module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.Periodic
public import Papers.arxiv_1810_02099.WordRAM.RunsMath
public import Papers.arxiv_1810_02099.WordRAM.ColorCountMath

/-!
# Combinatorial Bridges for Theorem 2 (`LPCF`)

Provides the pure combinatorial equivalences connecting Algorithm 2 (`alg2Lpcf`, `Periodic.lean`)
to `runsProg` and `colorCountProg`:

1. **Sentinel concatenation (`concatSent`)**: concatenates compressed strings `xs'` with pairwise
   distinct sentinels `N + 1 + s`, preserving runs 1-to-1 (`isRun_concatSent_iff`) and matching
   `maxGoodAncestorWeight` on `LCPTree` to `nearestGoodDepth`
   (`maxGoodAncestorWeight_eq_nearestGoodDepth`).
2. **Alphabet-compression invariance (`lpcf_eq_of_char_equiv`)**: equality-preserving symbol
   compression preserves `lpcf` for `1 ≤ k'`, using the flattening length identity
   `length_flatten_eq`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.Algorithms.Lean.SuffixArray

private theorem getElem_extract_eq {α : Type*} (l : List α) {a b k : ℕ}
    (hb : b ≤ l.length) (hk : k < (l.extract a b).length) :
    (l.extract a b)[k] = l[a + k]'(by rw [length_extract_of_le l hb] at hk; omega) := by
  have hlen : (l.extract a b).length = b - a := length_extract_of_le l hb
  have h := List.getElem?_extract l (a := a) (b := b) (k := k) (by omega)
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at h
  exact Option.some.inj h

private theorem getElem_eq_of_lt_lcpLen' {α : Type*} [DecidableEq α] {u v : List α} {k : ℕ}
    (hk : k < List.lcpLen u v) :
    u[k]'(lt_of_lt_of_le hk (List.lcpLen_le_length_left u v)) =
    v[k]'(lt_of_lt_of_le hk (List.lcpLen_le_length_right u v)) := by
  have htake := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt hk)).2.2
  have h1 : (u.take (k + 1))[k]'(by
      rw [List.length_take]; have := List.lcpLen_le_length_left u v; omega) =
      (v.take (k + 1))[k]'(by
      rw [List.length_take]; have := List.lcpLen_le_length_right u v; omega) := by
    have h := congrArg (·[k]?) htake
    rw [List.getElem?_eq_getElem (by
          rw [List.length_take]; have := List.lcpLen_le_length_left u v; omega),
        List.getElem?_eq_getElem (by
          rw [List.length_take]; have := List.lcpLen_le_length_right u v; omega)] at h
    exact Option.some.inj h
  simpa only [List.getElem_take] using h1

private theorem le_lcpLen_of_prefix' {α : Type*} [DecidableEq α] {p u v : List α}
    (hu : p <+: u) (hv : p <+: v) : p.length ≤ List.lcpLen u v := by
  obtain ⟨u', rfl⟩ := hu
  exact List.length_le_lcpLen_append_iff.mpr hv

/-! ## Sentinel Concatenation & Offsets -/

/-- Starting offset of string `xs[s]` in `concatSent N xs`. -/
def sentOffset (xs : List (List ℕ)) (s : ℕ) : ℕ :=
  ((xs.take s).map (fun x => x.length + 1)).sum

/-- Starting offset of string `xs[s]` in `xs.flatten`. -/
def flatOffset (xs : List (List ℕ)) (s : ℕ) : ℕ :=
  ((xs.take s).map List.length).sum

/-- Auxiliary helper concatenating `xs` with distinct sentinels `N + 1 + s, N + 2 + s, …`. -/
def concatSentAux (N : ℕ) : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | s, x :: rest => x ++ [N + 1 + s] ++ concatSentAux N (s + 1) rest

/-- Concatenation of `xs` separated and terminated by unique sentinels `N + 1 + s`. -/
def concatSent (N : ℕ) (xs : List (List ℕ)) : List ℕ :=
  concatSentAux N 0 xs

/-- `sentOffset` at `0` is `0`. -/
theorem sentOffset_zero (xs : List (List ℕ)) : sentOffset xs 0 = 0 := by
  unfold sentOffset; rfl

/-- `flatOffset` at `0` is `0`. -/
theorem flatOffset_zero (xs : List (List ℕ)) : flatOffset xs 0 = 0 := by
  unfold flatOffset; rfl

/-- Step recurrence for `sentOffset`. -/
theorem sentOffset_succ {xs : List (List ℕ)} {s : ℕ} (hs : s < xs.length) :
    sentOffset xs (s + 1) = sentOffset xs s + xs[s].length + 1 := by
  unfold sentOffset
  rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  omega

/-- Step recurrence for `flatOffset`. -/
theorem flatOffset_succ {xs : List (List ℕ)} {s : ℕ} (hs : s < xs.length) :
    flatOffset xs (s + 1) = flatOffset xs s + xs[s].length := by
  unfold flatOffset
  rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

/-- Relation `sentOffset xs s = flatOffset xs s + s` for `s ≤ xs.length`. -/
theorem sentOffset_eq_flatOffset_add {xs : List (List ℕ)} {s : ℕ} (hs : s ≤ xs.length) :
    sentOffset xs s = flatOffset xs s + s := by
  induction s with
  | zero => rw [sentOffset_zero, flatOffset_zero]
  | succ s ih =>
    rw [sentOffset_succ (by omega), flatOffset_succ (by omega), ih (by omega)]; omega

/-- `flatOffset xs xs.length = (xs.map List.length).sum`. -/
theorem flatOffset_length (xs : List (List ℕ)) :
    flatOffset xs xs.length = (xs.map List.length).sum := by
  unfold flatOffset; rw [List.take_length]

/-- `sentOffset xs xs.length = (xs.map List.length).sum + xs.length`. -/
theorem sentOffset_length (xs : List (List ℕ)) :
    sentOffset xs xs.length = (xs.map List.length).sum + xs.length := by
  rw [sentOffset_eq_flatOffset_add le_rfl, flatOffset_length]

/-- Monotonicity of `sentOffset`. -/
theorem sentOffset_mono {xs : List (List ℕ)} {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    sentOffset xs s₁ ≤ sentOffset xs s₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [Nat.succ_eq_add_one]
    by_cases hml : m < xs.length
    · have h1 := sentOffset_succ hml; omega
    · have heq : sentOffset xs (m + 1) = sentOffset xs m := by
        unfold sentOffset
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      omega

/-- Monotonicity of `flatOffset`. -/
theorem flatOffset_mono {xs : List (List ℕ)} {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    flatOffset xs s₁ ≤ flatOffset xs s₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [Nat.succ_eq_add_one]
    by_cases hml : m < xs.length
    · have h1 := flatOffset_succ hml; omega
    · have heq : flatOffset xs (m + 1) = flatOffset xs m := by
        unfold flatOffset
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      omega

/-- Length of `xs.flatten`. -/
theorem length_flatten_eq (xs : List (List ℕ)) :
    xs.flatten.length = (xs.map List.length).sum := List.length_flatten

/-- Indexing into `xs.flatten` at `flatOffset xs s + j`. -/
theorem getElem_flatten_flatOffset {xs : List (List ℕ)} {s j : ℕ} (hs : s < xs.length)
    (hj : j < xs[s].length) :
    xs.flatten[flatOffset xs s + j]'(by
      rw [length_flatten_eq, ← flatOffset_length]
      have h1 := flatOffset_mono (xs := xs) (s₁ := s + 1) (s₂ := xs.length) (by omega)
      rw [flatOffset_succ hs] at h1; omega) = xs[s][j] := by
  induction xs generalizing s with
  | nil => simp at hs
  | cons x rest ih =>
    cases s with
    | zero =>
      simp only [flatOffset_zero, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using hj)]
    | succ s =>
      have hs' : s < rest.length := by simpa using hs
      have hj' : j < rest[s].length := by simpa using hj
      have hoff : flatOffset (x :: rest) (s + 1) = x.length + flatOffset rest s := by
        unfold flatOffset; simp
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      have hidx : flatOffset (x :: rest) (s + 1) + j - x.length = flatOffset rest s + j := by omega
      simp only [hidx]
      exact ih hs' hj'

private theorem length_concatSentAux (N k0 : ℕ) (xs : List (List ℕ)) :
    (concatSentAux N k0 xs).length = (xs.map List.length).sum + xs.length := by
  induction xs generalizing k0 with
  | nil => simp [concatSentAux]
  | cons x rest ih =>
    simp [concatSentAux, ih (k0 + 1)]; omega

/-- Length of `concatSent N xs`. -/
theorem length_concatSent (N : ℕ) (xs : List (List ℕ)) :
    (concatSent N xs).length = (xs.map List.length).sum + xs.length :=
  length_concatSentAux N 0 xs

private theorem getElem_concatSentAux {N k0 : ℕ} {xs : List (List ℕ)} {s j : ℕ}
    (hs : s < xs.length) (hj : j ≤ xs[s].length) :
    (concatSentAux N k0 xs)[sentOffset xs s + j]'(by
      rw [length_concatSentAux, ← sentOffset_length]
      have h1 := sentOffset_mono (xs := xs) (s₁ := s + 1) (s₂ := xs.length) (by omega)
      rw [sentOffset_succ hs] at h1; omega) =
      if h : j < xs[s].length then xs[s][j] else N + 1 + (k0 + s) := by
  induction xs generalizing k0 s with
  | nil => simp at hs
  | cons x rest ih =>
    cases s with
    | zero =>
      simp only [List.getElem_cons_zero] at hj ⊢
      simp only [sentOffset_zero, Nat.zero_add, concatSentAux]
      rw [List.getElem_append_left (by simp; omega)]
      split_ifs with h
      · exact List.getElem_append_left h
      · have hjeq : j = x.length := by omega
        subst hjeq
        rw [List.getElem_append_right le_rfl]; simp
    | succ s =>
      have hs' : s < rest.length := by simpa using hs
      have hj' : j ≤ rest[s].length := by simpa using hj
      have hoff : sentOffset (x :: rest) (s + 1) = x.length + 1 + sentOffset rest s := by
        unfold sentOffset; simp
      simp only [concatSentAux, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : sentOffset (x :: rest) (s + 1) + j - (x ++ [N + 1 + k0]).length =
          sentOffset rest s + j := by simp; omega
      simp only [hidx]
      rw [ih (k0 := k0 + 1) hs' hj']
      split_ifs <;> first | rfl | omega

/-- Character read from `concatSent N xs` at `sentOffset xs s + j` (`j < xs[s].length`). -/
theorem getElem_concatSent_char {N : ℕ} {xs : List (List ℕ)} {s j : ℕ}
    (hs : s < xs.length) (hj : j < xs[s].length) :
    (concatSent N xs)[sentOffset xs s + j]'(by
      rw [length_concatSent, ← sentOffset_length]
      have h1 := sentOffset_mono (xs := xs) (s₁ := s + 1) (s₂ := xs.length) (by omega)
      rw [sentOffset_succ hs] at h1; omega) = xs[s][j] := by
  simpa [concatSent, hj, ↓reduceDIte] using
    getElem_concatSentAux (N := N) (k0 := 0) hs (le_of_lt hj)

/-- Sentinel read from `concatSent N xs` at `sentOffset xs s + xs[s].length`. -/
theorem getElem_concatSent_sentinel {N : ℕ} {xs : List (List ℕ)} {s : ℕ} (hs : s < xs.length) :
    (concatSent N xs)[sentOffset xs s + xs[s].length]'(by
      rw [length_concatSent, ← sentOffset_length]
      have h1 := sentOffset_mono (xs := xs) (s₁ := s + 1) (s₂ := xs.length) (by omega)
      rw [sentOffset_succ hs] at h1; omega) = N + 1 + s := by
  simpa [concatSent] using getElem_concatSentAux (N := N) (k0 := 0) hs le_rfl

/-- Every position `pos < (concatSent N xs).length` decomposes uniquely as `sentOffset xs s + j`
with `s < xs.length` and `j ≤ xs[s].length`. -/
theorem exists_sentOffset_decomp {xs : List (List ℕ)} {pos : ℕ}
    (hpos : pos < (xs.map List.length).sum + xs.length) :
    ∃ (s : ℕ) (hs : s < xs.length) (j : ℕ), j ≤ xs[s].length ∧ pos = sentOffset xs s + j := by
  induction xs generalizing pos with
  | nil => simp at hpos
  | cons x rest ih =>
    by_cases hlt : pos ≤ x.length
    · exact ⟨0, Nat.zero_lt_succ _, pos, hlt, by simp [sentOffset_zero]⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons] at hpos
      obtain ⟨s, hs, j, hj, heq⟩ := ih (pos := pos - (x.length + 1)) (by omega)
      refine ⟨s + 1, Nat.succ_lt_succ hs, j, hj, ?_⟩
      have hoff : sentOffset (x :: rest) (s + 1) = x.length + 1 + sentOffset rest s := by
        unfold sentOffset; simp
      omega

/-- Uniqueness of the `(s, j)` decomposition in `concatSent`. -/
theorem sentOffset_decomp_unique {xs : List (List ℕ)} {s₁ s₂ j₁ j₂ : ℕ}
    (hs₁ : s₁ < xs.length) (hs₂ : s₂ < xs.length)
    (hj₁ : j₁ ≤ xs[s₁].length) (hj₂ : j₂ ≤ xs[s₂].length)
    (heq : sentOffset xs s₁ + j₁ = sentOffset xs s₂ + j₂) :
    s₁ = s₂ ∧ j₁ = j₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · have h1 := sentOffset_mono (xs := xs) (s₁ := s₁ + 1) (s₂ := s₂) (by omega)
    rw [sentOffset_succ hs₁] at h1; omega
  · exact ⟨rfl, by omega⟩
  · have h1 := sentOffset_mono (xs := xs) (s₁ := s₂ + 1) (s₂ := s₁) (by omega)
    rw [sentOffset_succ hs₂] at h1; omega

/-- Every sentinel value `N + 1 + s` occurs at a unique position in `concatSent N xs`. -/
theorem concatSent_sentinel_unique {N : ℕ} {xs : List (List ℕ)}
    (hbd : ∀ x ∈ xs, ∀ a ∈ x, 1 ≤ a ∧ a ≤ N)
    {s : ℕ} (hs : s < xs.length) {pos : ℕ} (hpos : pos < (concatSent N xs).length)
    (heq : (concatSent N xs)[pos] = N + 1 + s) :
    pos = sentOffset xs s + xs[s].length := by
  rw [length_concatSent] at hpos
  obtain ⟨s', hs', j', hj', rfl⟩ := exists_sentOffset_decomp hpos
  by_cases hjlt : j' < xs[s'].length
  · rw [getElem_concatSent_char hs' hjlt] at heq
    have := (hbd _ (List.getElem_mem hs') _ (List.getElem_mem hjlt)).2
    omega
  · have hjeq : j' = xs[s'].length := by omega
    subst hjeq
    rw [getElem_concatSent_sentinel hs'] at heq
    have : s' = s := by omega
    subst this; rfl

/-! ## Exact 1-to-1 Run Correspondence -/

/-- Exact 1-to-1 run correspondence between `concatSent N xs` and the individual strings `xs[s]`. -/
theorem isRun_concatSent_iff {N : ℕ} {xs : List (List ℕ)}
    (hbd : ∀ x ∈ xs, ∀ a ∈ x, 1 ≤ a ∧ a ≤ N) (run : Run) :
    IsRun (concatSent N xs) run ↔
      ∃ (s : ℕ) (hs : s < xs.length) (r0 : Run),
        IsRun xs[s] r0 ∧
        run.l = sentOffset xs s + r0.l ∧
        run.r = sentOffset xs s + r0.r ∧
        run.p = r0.p := by
  set T := concatSent N xs
  have hTlen : T.length = (xs.map List.length).sum + xs.length := length_concatSent N xs
  constructor
  · intro hrun
    have hlt_l : run.l < (xs.map List.length).sum + xs.length := by
      have := hrun.l_le_r; have := hrun.r_lt_length; omega
    obtain ⟨s, hs, j0, hj0, hleq⟩ := exists_sentOffset_decomp hlt_l
    have hno_sent : ∀ q, run.l ≤ q → q ≤ run.r →
        ∀ s' (hs' : s' < xs.length), q ≠ sentOffset xs s' + xs[s'].length := by
      intro q hq1 hq2 s' hs' hqeq
      have hp_pos := hrun.p_pos; have h2p := hrun.two_mul_p_le
      have hr_lt := hrun.r_lt_length
      have hper := hrun.isPeriod
      have hlen_ext : (T.extract run.l (run.r + 1)).length = run.r - run.l + 1 := hrun.length_factor
      have hq_val : T[q]'(by omega) = N + 1 + s' := by
        simpa only [hqeq] using getElem_concatSent_sentinel (N := N) hs'
      by_cases hright : q + run.p ≤ run.r
      · have h1 := hper.eq_shift (q - run.l) (by rw [hlen_ext]; omega)
        rw [List.getElem?_extract T (by omega), List.getElem?_extract T (by omega),
          show run.l + (q - run.l) = q by omega,
          show run.l + (q - run.l + run.p) = q + run.p by omega,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
        have hval : (concatSent N xs)[q + run.p]'(by change _ < T.length; omega) = N + 1 + s' :=
          (Option.some.inj h1).symm.trans hq_val
        have := concatSent_sentinel_unique hbd hs' (by change _ < T.length; omega) hval
        omega
      · have h1 := hper.eq_shift (q - run.p - run.l) (by rw [hlen_ext]; omega)
        rw [List.getElem?_extract T (by omega), List.getElem?_extract T (by omega),
          show run.l + (q - run.p - run.l) = q - run.p by omega,
          show run.l + (q - run.p - run.l + run.p) = q by omega,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
        have hval : (concatSent N xs)[q - run.p]'(by change _ < T.length; omega) = N + 1 + s' :=
          (Option.some.inj h1).trans hq_val
        have := concatSent_sentinel_unique hbd hs' (by change _ < T.length; omega) hval
        omega
    have hj0_lt : j0 < xs[s].length := by
      by_contra hge
      exact hno_sent run.l le_rfl hrun.l_le_r s hs (by omega)
    have hr_lt_end : run.r < sentOffset xs s + xs[s].length := by
      by_contra hge
      exact hno_sent (sentOffset xs s + xs[s].length) (by omega) (by omega) s hs rfl
    set r0 : Run := ⟨j0, run.r - sentOffset xs s, run.p⟩
    have hext : T.extract run.l (run.r + 1) = xs[s].extract r0.l (r0.r + 1) := by
      refine List.ext_getElem (by
        rw [length_extract_of_le T (by have := hrun.r_lt_length; omega),
          length_extract_of_le xs[s] (by dsimp [r0]; omega)]
        dsimp [r0]; have := hrun.l_le_r; omega) fun t ht1 ht2 => ?_
      rw [getElem_extract_eq T (by have := hrun.r_lt_length; omega) ht1,
        getElem_extract_eq xs[s] (by dsimp [r0]; omega) ht2]
      have hidx : run.l + t = sentOffset xs s + (r0.l + t) := by dsimp [r0]; omega
      simp only [hidx]
      rw [length_extract_of_le xs[s] (by dsimp [r0]; omega)] at ht2
      exact getElem_concatSent_char hs (by dsimp [r0] at ht2 ⊢; omega)
    refine ⟨s, hs, r0, ?_, hleq, by dsimp [r0]; have := hrun.l_le_r; omega, rfl⟩
    refine ⟨by dsimp [r0]; have := hrun.l_le_r; omega, by dsimp [r0]; omega,
      by rw [← hext]; exact hrun.p_eq_minPeriod,
      by dsimp [r0]; have := hrun.two_mul_p_le; have := hrun.l_le_r; omega, ?_, ?_⟩
    · by_cases hl0 : r0.l = 0
      · exact Or.inl hl0
      · right
        have hne := hrun.left_max.resolve_left (by dsimp [r0] at hl0; omega)
        have hp_pos := hrun.p_pos; have h2p := hrun.two_mul_p_le
        have hlT : run.l - 1 = sentOffset xs s + (r0.l - 1) := by dsimp [r0] at hl0 ⊢; omega
        have hlpT : run.l + run.p - 1 = sentOffset xs s + (r0.l + r0.p - 1) := by
          dsimp [r0] at hl0 ⊢; omega
        rw [List.getElem?_eq_getElem (by dsimp [r0] at hl0 ⊢; omega),
          List.getElem?_eq_getElem (by dsimp [r0] at hl0 ⊢; omega)]
        intro heq
        apply hne
        rw [List.getElem?_eq_getElem (by have := hrun.r_lt_length; omega),
          List.getElem?_eq_getElem (by have := hrun.r_lt_length; omega)]
        congr 1
        simp only [hlT, hlpT]
        rw [getElem_concatSent_char hs (by dsimp [r0] at hl0 ⊢; omega),
          getElem_concatSent_char hs (by dsimp [r0] at hl0 ⊢; omega)]
        exact Option.some.inj heq
    · by_cases hrn : r0.r + 1 = xs[s].length
      · exact Or.inl hrn
      · right
        have hne := hrun.right_max.resolve_left (by
          dsimp [r0] at hrn
          have hoff_end : sentOffset xs s + xs[s].length < T.length := by
            rw [hTlen, ← sentOffset_length]
            have h1 := sentOffset_mono (xs := xs) (s₁ := s + 1) (s₂ := xs.length) (by omega)
            rw [sentOffset_succ hs] at h1; omega
          omega)
        have hp_pos := hrun.p_pos; have h2p := hrun.two_mul_p_le
        have hrpT : run.r + 1 - run.p = sentOffset xs s + (r0.r + 1 - r0.p) := by
          dsimp [r0]; have := hrun.l_le_r; omega
        have hr1T : run.r + 1 = sentOffset xs s + (r0.r + 1) := by
          dsimp [r0]; have := hrun.l_le_r; omega
        rw [List.getElem?_eq_getElem (by dsimp [r0] at hrn ⊢; omega),
          List.getElem?_eq_getElem (by dsimp [r0] at hrn ⊢; omega)]
        intro heq
        apply hne
        have hoff_end : sentOffset xs s + xs[s].length < T.length := by
          rw [hTlen, ← sentOffset_length]
          have h1 := sentOffset_mono (xs := xs) (s₁ := s + 1) (s₂ := xs.length) (by omega)
          rw [sentOffset_succ hs] at h1; omega
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        congr 1
        simp only [hrpT]; simp only [hr1T]
        rw [getElem_concatSent_char hs (by dsimp [r0] at hrn ⊢; omega),
          getElem_concatSent_char hs (by dsimp [r0] at hrn ⊢; omega)]
        exact Option.some.inj heq
  · rintro ⟨s, hs, r0, hr0, hleq, hreq, hpeq⟩
    have hr0_lr := hr0.l_le_r; have hr0_lt := hr0.r_lt_length
    have hp_pos := hr0.p_pos; have h2p := hr0.two_mul_p_le
    have hoff_end : sentOffset xs s + xs[s].length < T.length := by
      rw [hTlen, ← sentOffset_length]
      have h1 := sentOffset_mono (xs := xs) (s₁ := s + 1) (s₂ := xs.length) (by omega)
      rw [sentOffset_succ hs] at h1; omega
    have hext : T.extract run.l (run.r + 1) = xs[s].extract r0.l (r0.r + 1) := by
      refine List.ext_getElem (by
        rw [length_extract_of_le T (by omega), length_extract_of_le xs[s] (by omega)]; omega)
        fun t ht1 ht2 => ?_
      rw [getElem_extract_eq T (by omega) ht1, getElem_extract_eq xs[s] (by omega) ht2]
      have hidx : run.l + t = sentOffset xs s + (r0.l + t) := by omega
      simp only [hidx]
      rw [length_extract_of_le xs[s] (by omega)] at ht2
      exact getElem_concatSent_char hs (by omega)
    refine ⟨by omega, by omega, by rw [hext, hpeq]; exact hr0.p_eq_minPeriod, by omega, ?_, ?_⟩
    · by_cases hlT : run.l = 0
      · exact Or.inl hlT
      · right
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        intro heq
        have hval := Option.some.inj heq
        by_cases hl0 : r0.l = 0
        · have hs0 : 0 < s := by
            by_contra h0
            have hs_eq : s = 0 := by omega
            subst hs_eq; rw [sentOffset_zero] at hleq; omega
          have hprev : run.l - 1 = sentOffset xs (s - 1) + xs[s - 1].length := by
            have := sentOffset_succ (xs := xs) (s := s - 1) (by omega)
            rw [show s - 1 + 1 = s by omega] at this; omega
          have hright : run.l + run.p - 1 = sentOffset xs s + (r0.l + r0.p - 1) := by omega
          simp only [hprev, hright] at hval
          rw [getElem_concatSent_sentinel (by omega),
            getElem_concatSent_char hs (by omega)] at hval
          have hch := (hbd _ (List.getElem_mem hs) (xs[s][r0.l + r0.p - 1]'(by omega))
            (List.getElem_mem (by omega))).2
          omega
        · have hne := hr0.left_max.resolve_left hl0
          apply hne
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
          congr 1
          have h1 : run.l - 1 = sentOffset xs s + (r0.l - 1) := by omega
          have h2 : run.l + run.p - 1 = sentOffset xs s + (r0.l + r0.p - 1) := by omega
          simp only [h1, h2] at hval
          rwa [getElem_concatSent_char hs (by omega), getElem_concatSent_char hs (by omega)] at hval
    · right
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      intro heq
      have hval := Option.some.inj heq
      by_cases hrn : r0.r + 1 = xs[s].length
      · have h1 : run.r + 1 - run.p = sentOffset xs s + (r0.r + 1 - r0.p) := by omega
        have h2 : run.r + 1 = sentOffset xs s + xs[s].length := by omega
        simp only [h1] at hval; simp only [h2] at hval
        rw [getElem_concatSent_char hs (by omega), getElem_concatSent_sentinel hs] at hval
        have hch := (hbd _ (List.getElem_mem hs) (xs[s][r0.r + 1 - r0.p]'(by omega))
          (List.getElem_mem (by omega))).2
        omega
      · have hne := hr0.right_max.resolve_left hrn
        apply hne
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        congr 1
        have h1 : run.r + 1 - run.p = sentOffset xs s + (r0.r + 1 - r0.p) := by omega
        have h2 : run.r + 1 = sentOffset xs s + (r0.r + 1) := by omega
        simp only [h1] at hval; simp only [h2] at hval
        rwa [getElem_concatSent_char hs (by omega), getElem_concatSent_char hs (by omega)] at hval

/-! ## Colours and Nearest Good Ancestor Equivalence -/

/-- Colour (string index `s < xs.length`) owning position `pos` in `concatSent N xs`. -/
def posColor (xs : List (List ℕ)) (pos : ℕ) : ℕ :=
  match xs with
  | [] => 0
  | x :: rest => if pos ≤ x.length then 0 else 1 + posColor rest (pos - (x.length + 1))

/-- Exact value of `posColor` on `sentOffset xs s + j` (`j ≤ xs[s].length`). -/
theorem posColor_sentOffset {xs : List (List ℕ)} {s j : ℕ}
    (hs : s < xs.length) (hj : j ≤ xs[s].length) :
    posColor xs (sentOffset xs s + j) = s := by
  induction xs generalizing s with
  | nil => simp at hs
  | cons x rest ih =>
    cases s with
    | zero =>
      simp only [List.getElem_cons_zero] at hj
      unfold posColor
      simp [sentOffset_zero, hj]
    | succ s =>
      have hs' : s < rest.length := by simpa using hs
      have hj' : j ≤ rest[s].length := by simpa using hj
      have hoff : sentOffset (x :: rest) (s + 1) = x.length + 1 + sentOffset rest s := by
        unfold sentOffset; simp
      unfold posColor
      rw [ite_eq_right (by omega), show sentOffset (x :: rest) (s + 1) + j - (x.length + 1) =
        sentOffset rest s + j by omega, ih hs' hj']
      omega

/-- Exact equality between Hui's `maxGoodAncestorWeight` on the LCP tree of `concatSent N xs'` and
`nearestGoodDepth xs' k' s j` for every `1 < k' ≤ xs'.length`. -/
theorem maxGoodAncestorWeight_eq_nearestGoodDepth {N k' : ℕ}
    {xs' : List (List ℕ)} {saT : List ℕ}
    (hbd : ∀ x ∈ xs', ∀ a ∈ x, 1 ≤ a ∧ a ≤ N)
    (hk' : 1 < k') (hkle : k' ≤ xs'.length)
    (hsa : IsSuffixArray (concatSent N xs') saT)
    {s j ℓ : ℕ} (hs : s < xs'.length) (hj : j < xs'[s].length)
    (hℓ : ℓ < saT.length) (hsa_ℓ : saT[ℓ] = sentOffset xs' s + j) :
    let T := concatSent N xs'
    let M := T.length
    let w : ℕ → ℕ := fun u => (lcpArray T saT)[u + 1]?.getD 0
    let col : ℕ → ℕ := fun r => posColor xs' (saT[r]?.getD 0)
    maxGoodAncestorWeight w col (M - 1) k' ℓ = nearestGoodDepth xs' k' s j := by
  classical
  set T := concatSent N xs'
  set M := T.length
  set w : ℕ → ℕ := fun u => (lcpArray T saT)[u + 1]?.getD 0
  set col : ℕ → ℕ := fun r => posColor xs' (saT[r]?.getD 0)
  have hM_eq : M = (xs'.map List.length).sum + xs'.length := length_concatSent N xs'
  have hM_ge2 : 2 ≤ M := by omega
  have hsal : saT.length = M := hsa.length_eq
  have hlcp_len : (lcpArray T saT).length = M := by rw [length_lcpArray, hsal]
  have hw_eq : ∀ u (hu : u < M - 1), w u = (lcpArray T saT)[u + 1]'(by omega) := fun u hu => by
    dsimp only [w]; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hcol_eq : ∀ r (hr : r < M), col r = posColor xs' (saT[r]'(by omega)) := fun r hr => by
    dsimp only [col]; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hrmq_lcp : ∀ r₁ r₂ (h12 : r₁ < r₂) (h2M : r₂ < M) d,
      (∀ u, r₁ ≤ u → u < r₂ → d ≤ w u) →
      d ≤ List.lcpLen (T.drop (saT[r₁]'(by omega))) (T.drop (saT[r₂]'(by omega))) := by
    intro r₁ r₂ h12 h2M d hd
    exact le_lcpLen_of_forall_le_lcpArray h12 (by omega) fun u hu1 hu2 => by
      rw [← hw_eq u (by omega)]; exact hd u hu1 hu2
  apply le_antisymm
  · by_cases h0 : maxGoodAncestorWeight w col (M - 1) k' ℓ = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨u, hu, hLu, hRu, hcard, hwu⟩ :=
        (maxGoodAncestorWeight_spec w col (M - 1) k' ℓ).2 (Nat.pos_of_ne_zero h0)
      set d := maxGoodAncestorWeight w col (M - 1) k' ℓ
      have hRlt : lcpTreeR w (M - 1) u < M - 1 := lcpTreeR_lt hu
      have hmin_w : ∀ v, lcpTreeL w u ≤ v → v ≤ lcpTreeR w (M - 1) u → d ≤ w v := fun v hv1 hv2 =>
        hwu ▸ lcpTree_min_on_interval hv1 hv2
      have hlcp_pair : ∀ r₁ r₂ (h1a : lcpTreeL w u ≤ r₁) (h1b : r₁ ≤ lcpTreeR w (M - 1) u + 1)
          (h2a : lcpTreeL w u ≤ r₂) (h2b : r₂ ≤ lcpTreeR w (M - 1) u + 1), r₁ ≠ r₂ →
          d ≤ List.lcpLen (T.drop (saT[r₁]'(by omega))) (T.drop (saT[r₂]'(by omega))) := by
        intro r₁ r₂ h1a h1b h2a h2b hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hrmq_lcp r₁ r₂ hlt (by omega) d (fun v hv1 hv2 => hmin_w v (by omega) (by omega))
        · rw [List.lcpLen_comm]
          exact hrmq_lcp r₂ r₁ hgt (by omega) d (fun v hv1 hv2 => hmin_w v (by omega) (by omega))
      have hex_ne : ∃ r' ∈ Finset.Icc (lcpTreeL w u) (lcpTreeR w (M - 1) u + 1), r' ≠ ℓ := by
        have h2le : 2 ≤ (Finset.Icc (lcpTreeL w u) (lcpTreeR w (M - 1) u + 1)).card := by
          have h1 := Finset.card_image_le (f := col)
            (s := Finset.Icc (lcpTreeL w u) (lcpTreeR w (M - 1) u + 1))
          rw [distinctColorsCount_eq_card] at hcard; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 <
          (Finset.Icc (lcpTreeL w u) (lcpTreeR w (M - 1) u + 1)).card)
        by_cases h1 : a = ℓ
        · exact ⟨b, hb, by omega⟩
        · exact ⟨a, ha, h1⟩
      obtain ⟨r', hr'mem, hr'ne⟩ := hex_ne
      have hr'Icc := Finset.mem_Icc.mp hr'mem
      have hfactor : ∀ r (hr1 : lcpTreeL w u ≤ r) (hr2 : r ≤ lcpTreeR w (M - 1) u + 1),
          ∃ (sr : ℕ) (hsr : sr < xs'.length) (jr : ℕ),
            sr = col r ∧ jr + d ≤ xs'[sr].length ∧
            saT[r]'(by omega) = sentOffset xs' sr + jr ∧
            xs'[sr].extract jr (jr + d) = (T.drop (saT[ℓ]'(by omega))).take d := by
        intro r hr1 hr2
        have hpos_r : saT[r]'(by omega) < (xs'.map List.length).sum + xs'.length := by
          have := hsa.getElem_lt (r := r) (by omega); omega
        obtain ⟨sr, hsr, jr, hjr, hreq⟩ := exists_sentOffset_decomp hpos_r
        have ⟨r2, hr2_1, hr2_2, hr2_ne⟩ :
            ∃ r2, lcpTreeL w u ≤ r2 ∧ r2 ≤ lcpTreeR w (M - 1) u + 1 ∧ r2 ≠ r := by
          by_cases hrl : r = ℓ
          · exact ⟨r', hr'Icc.1, hr'Icc.2, by omega⟩
          · exact ⟨ℓ, hLu, hRu, fun h => hrl h.symm⟩
        have hlcp_r2 := hlcp_pair r r2 hr1 hr2 hr2_1 hr2_2 hr2_ne.symm
        have hd_le_drop : d ≤ (T.drop (saT[r]'(by omega))).length :=
          le_trans hlcp_r2 (List.lcpLen_le_length_left _ _)
        have hno_sent_r : jr + d ≤ xs'[sr].length := by
          by_contra hgt
          have ht_lt : xs'[sr].length - jr < d := by omega
          have heq_t := getElem_eq_of_lt_lcpLen' (lt_of_lt_of_le ht_lt hlcp_r2)
          simp only [List.getElem_drop] at heq_t
          have hval : (concatSent N xs')[saT[r2]'(by omega) + (xs'[sr].length - jr)]'(by
              have := le_trans hlcp_r2 (List.lcpLen_le_length_right _ _)
              rw [List.length_drop] at this; change _ < T.length; omega) = N + 1 + sr := by
            rw [← heq_t]
            have hidx : saT[r]'(by omega) + (xs'[sr].length - jr) =
                sentOffset xs' sr + xs'[sr].length := by omega
            simpa only [hidx] using getElem_concatSent_sentinel (N := N) hsr
          have huniq := concatSent_sentinel_unique hbd hsr (by
            have := le_trans hlcp_r2 (List.lcpLen_le_length_right _ _)
            rw [List.length_drop] at this; change _ < T.length; omega) hval
          have hsa_eq : saT[r]'(by omega) = saT[r2]'(by omega) := by omega
          exact hr2_ne (hsa.nodup.getElem_inj_iff.mp hsa_eq).symm
        refine ⟨sr, hsr, jr, ?_, hno_sent_r, hreq, ?_⟩
        · rw [hcol_eq r (by omega), hreq, posColor_sentOffset hsr hjr]
        · refine List.ext_getElem (by
            rw [length_extract_of_le xs'[sr] hno_sent_r, List.length_take]
            have hdl : d ≤ (T.drop (saT[ℓ]'(by omega))).length := by
              by_cases hrl : r = ℓ
              · subst hrl; exact hd_le_drop
              · exact le_trans (hlcp_pair r ℓ hr1 hr2 hLu hRu hrl)
                  (List.lcpLen_le_length_right _ _)
            omega) fun t ht1 ht2 => ?_
          rw [getElem_extract_eq xs'[sr] hno_sent_r ht1]
          rw [length_extract_of_le xs'[sr] hno_sent_r] at ht1
          simp only [List.getElem_take, List.getElem_drop]
          rw [← getElem_concatSent_char (N := N) hsr (by omega)]
          have hidx : sentOffset xs' sr + (jr + t) = saT[r]'(by omega) + t := by omega
          simp only [hidx]
          by_cases hrl : r = ℓ
          · subst hrl; rfl
          · have hlt_lcp : t < List.lcpLen (T.drop (saT[r]'(by omega)))
                (T.drop (saT[ℓ]'(by omega))) :=
              lt_of_lt_of_le (by omega) (hlcp_pair r ℓ hr1 hr2 hLu hRu hrl)
            simpa only [List.getElem_drop] using getElem_eq_of_lt_lcpLen' hlt_lcp
      obtain ⟨s0, hs0, j0, _, hjd0, hreq0, hext0⟩ := hfactor ℓ hLu hRu
      have ⟨hs0_eq, hj0_eq⟩ := sentOffset_decomp_unique hs0 hs (by omega) (le_of_lt hj)
        (hreq0.symm.trans hsa_ℓ)
      subst hs0_eq; subst hj0_eq
      apply le_nearestGoodDepth hs hjd0
      let Cset := (Finset.Icc (lcpTreeL w u) (lcpTreeR w (M - 1) u + 1)).image col
      have hC_lt : ∀ c ∈ Cset, c < xs'.length := fun c hc => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
        have hrIcc := Finset.mem_Icc.mp hr
        obtain ⟨sr, hsr, _, hcol_sr, _, _, _⟩ := hfactor r hrIcc.1 hrIcc.2
        omega
      refine ⟨Finset.univ.filter (fun i : Fin xs'.length => i.1 ∈ Cset), ?_, fun i hi => ?_⟩
      · have hbij : (Finset.univ.filter (fun i : Fin xs'.length => i.1 ∈ Cset)).card =
            Cset.card := by
          refine Finset.card_bij (fun i _ => i.1) (fun _ hi => (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ heq => Fin.ext heq) (fun c hc =>
              ⟨⟨c, hC_lt c hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)
        rw [hbij]; rw [distinctColorsCount_eq_card] at hcard; exact hcard
      · have hiC : i.1 ∈ Cset := (Finset.mem_filter.mp hi).2
        obtain ⟨r, hr, hcol_r⟩ := Finset.mem_image.mp hiC
        have hrIcc := Finset.mem_Icc.mp hr
        obtain ⟨sr, hsr, jr, hsr_eq, _, _, hext_r⟩ := hfactor r hrIcc.1 hrIcc.2
        have hsi : sr = i.1 := hsr_eq.trans hcol_r
        subst hsi
        rw [hext0, ← hext_r]
        exact List.extract_isInfix _ _ _
  · set d := nearestGoodDepth xs' k' s j
    by_cases hd0 : d = 0
    · rw [hd0]; exact Nat.zero_le _
    · have ⟨hbound, hgood⟩ := nearestGoodDepth_spec hkle hs (le_of_lt hj)
      obtain ⟨S, hScard, hS⟩ := hgood
      set P := xs'[s].extract j (j + d)
      have hPlen : P.length = d := by rw [length_extract_of_le xs'[s] hbound]; omega
      have hleaf_of : ∀ i ∈ S, ∃ (r : ℕ) (hr : r < M),
          col r = i.1 ∧ P <+: T.drop (saT[r]'(by omega)) := by
        intro i hi
        obtain ⟨a, hab, haeq⟩ := isInfix_iff_exists_extract.mp (hS i hi)
        rw [hPlen] at hab haeq
        have hpos_lt : sentOffset xs' i.1 + a < T.length := by
          change sentOffset xs' i.1 + a < M
          rw [hM_eq, ← sentOffset_length]
          have h1 := sentOffset_mono (xs := xs') (s₁ := i.1 + 1) (s₂ := xs'.length) (by omega)
          rw [sentOffset_succ i.2] at h1; omega
        obtain ⟨r, hr, hsar⟩ := hsa.exists_getElem_eq hpos_lt
        refine ⟨r, by omega, ?_, ?_⟩
        · rw [hcol_eq r (by omega), hsar, posColor_sentOffset i.2 (by omega)]
        · rw [List.prefix_iff_eq_take]
          refine List.ext_getElem (by
            rw [hPlen, List.length_take, List.length_drop, hsar]
            have : sentOffset xs' i.1 + a + d ≤ M := by
              rw [hM_eq, ← sentOffset_length]
              have h1 := sentOffset_mono (xs := xs') (s₁ := i.1 + 1) (s₂ := xs'.length) (by omega)
              rw [sentOffset_succ i.2] at h1; omega
            change d = min d (M - (sentOffset xs' i.1 + a)); omega) fun t ht1 ht2 => ?_
          rw [hPlen] at ht1
          simp only [List.getElem_take, List.getElem_drop, hsar]
          have hch := getElem_concatSent_char (N := N) i.2 (j := a + t) (by omega)
          have hidx : sentOffset xs' i.1 + a + t = sentOffset xs' i.1 + (a + t) := by omega
          have hT_eq : T[sentOffset xs' i.1 + a + t]'(by
              change sentOffset xs' i.1 + a + t < M
              rw [hM_eq, ← sentOffset_length]
              have h1 := sentOffset_mono (xs := xs') (s₁ := i.1 + 1) (s₂ := xs'.length) (by omega)
              rw [sentOffset_succ i.2] at h1; omega) = xs'[i.1][a + t]'(by omega) := by
            simpa only [hidx] using hch
          rw [hT_eq]
          have hgt := congrArg (·[t]?) haeq.symm
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_extract xs'[i.1] (by omega),
            List.getElem?_eq_getElem (by omega)] at hgt
          exact Option.some.inj hgt
      have hP_ℓ : P <+: T.drop (saT[ℓ]'(by omega)) := by
        rw [List.prefix_iff_eq_take]
        refine List.ext_getElem (by
          rw [hPlen, List.length_take, List.length_drop, hsa_ℓ]
          have : sentOffset xs' s + j + d ≤ M := by
            rw [hM_eq, ← sentOffset_length]
            have h1 := sentOffset_mono (xs := xs') (s₁ := s + 1) (s₂ := xs'.length) (by omega)
            rw [sentOffset_succ hs] at h1; omega
          change d = min d (M - (sentOffset xs' s + j)); omega) fun t ht1 ht2 => ?_
        rw [getElem_extract_eq xs'[s] hbound ht1]
        rw [hPlen] at ht1
        simp only [List.getElem_take, List.getElem_drop, hsa_ℓ]
        have hch := getElem_concatSent_char (N := N) hs (j := j + t) (by omega)
        have hidx : sentOffset xs' s + j + t = sentOffset xs' s + (j + t) := by omega
        have hT_lt : sentOffset xs' s + j + t < T.length := by
          rw [hidx, length_concatSent, ← sentOffset_length]
          have h1 := sentOffset_mono (xs := xs') (s₁ := s + 1) (s₂ := xs'.length) (by omega)
          rw [sentOffset_succ hs] at h1; omega
        have hT_eq : T[sentOffset xs' s + j + t]'hT_lt = xs'[s][j + t]'(by omega) := by
          simpa only [hidx] using hch
        exact hT_eq.symm
      set R := (Finset.range M).filter (fun r => P <+: T.drop (saT[r]?.getD 0))
      have hℓR : ℓ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        simpa [List.getElem?_eq_getElem hℓ] using hP_ℓ⟩
      have hneR : R.Nonempty := ⟨ℓ, hℓR⟩
      set A := R.min' hneR
      set B := R.max' hneR
      have hAR := Finset.mem_filter.mp (Finset.min'_mem R hneR)
      have hBR := Finset.mem_filter.mp (Finset.max'_mem R hneR)
      have hA_lt : A < M := Finset.mem_range.mp hAR.1
      have hB_lt : B < M := Finset.mem_range.mp hBR.1
      have hA_le_ℓ : A ≤ ℓ := Finset.min'_le R ℓ hℓR
      have hℓ_le_B : ℓ ≤ B := Finset.le_max' R ℓ hℓR
      have hcard_AB : k' ≤ distinctColorsCount col A B := by
        rw [distinctColorsCount_eq_card]
        have hsub : S.image (fun i : Fin xs'.length => i.1) ⊆ (Finset.Icc A B).image col := by
          intro c hc
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨r, hrM, hcolr, hPr⟩ := hleaf_of i hiS
          have hrR : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrM, by
            simpa [List.getElem?_eq_getElem (by omega : r < saT.length)] using hPr⟩
          exact Finset.mem_image.mpr
            ⟨r, Finset.mem_Icc.mpr ⟨Finset.min'_le R r hrR, Finset.le_max' R r hrR⟩, hcolr⟩
        have hcard_img : (S.image (fun i : Fin xs'.length => i.1)).card = S.card :=
          Finset.card_image_of_injective S Fin.val_injective
        exact le_trans hScard (hcard_img ▸ Finset.card_le_card hsub)
      have hA_lt_B : A < B := by
        by_contra hge
        have hAB : A = B := by omega
        rw [hAB, distinctColorsCount_eq_card] at hcard_AB
        have : ((Finset.Icc B B).image col).card ≤ 1 := by simp
        omega
      have hd_le_w : ∀ u, A ≤ u → u ≤ B - 1 → d ≤ w u := by
        intro u hu1 hu2
        have hPA : P <+: T.drop (saT[A]'(by omega)) := by
          have h := hAR.2
          change P <+: T.drop (saT[A]?.getD 0) at h
          simpa [List.getElem?_eq_getElem (by omega : A < saT.length)] using h
        have hPB : P <+: T.drop (saT[B]'(by omega)) := by
          have h := hBR.2
          change P <+: T.drop (saT[B]?.getD 0) at h
          simpa [List.getElem?_eq_getElem (by omega : B < saT.length)] using h
        have hlcp_AB : d ≤ List.lcpLen (T.drop (saT[A]'(by omega)))
            (T.drop (saT[B]'(by omega))) := by
          rw [← hPlen]; exact le_lcpLen_of_prefix' hPA hPB
        have hle := lcpLen_le_getElem_lcpArray hsa (a := A) (b := B) (k := u) hu1
          (by omega) (by omega)
        rw [hw_eq u (by omega)]; exact le_trans hlcp_AB hle
      have hne_Icc : (Finset.Icc A (B - 1)).Nonempty := ⟨A, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (Finset.Icc A (B - 1)) w hne_Icc
      set Mset := (Finset.Icc A (B - 1)).filter (fun v => w v = w x)
      have hneM : Mset.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      set u := Mset.min' hneM
      have huM := Finset.mem_filter.mp (Finset.min'_mem Mset hneM)
      have huIcc := Finset.mem_Icc.mp huM.1
      have hlm : IsLeftmostMin w A (B - 1) u := by
        refine ⟨huIcc.1, huIcc.2, fun v hv1 hv2 => ?_, fun v hv1 hv2 => ?_⟩
        · rw [huM.2]; exact hxmin v (Finset.mem_Icc.mpr ⟨hv1, hv2⟩)
        · have hle := hxmin v (Finset.mem_Icc.mpr ⟨hv1, by omega⟩)
          by_contra hge; rw [huM.2] at hge
          have := Finset.min'_le Mset v
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv1, by omega⟩, by omega⟩)
          omega
      have hu_lt : u < M - 1 := by omega
      have hLR := (rmq_argmin_mem_lcpTree_iff (by omega) hlm hA_lt_B hu_lt).mp
        ⟨lcpTreeL_le w u, le_lcpTreeR w (M - 1) u⟩
      have hcard_u : k' ≤ distinctColorsCount col (lcpTreeL w u) (lcpTreeR w (M - 1) u + 1) := by
        rw [distinctColorsCount_eq_card] at hcard_AB ⊢
        exact le_trans hcard_AB (Finset.card_le_card (Finset.image_subset_image
          (Finset.Icc_subset_Icc hLR.1 hLR.2)))
      exact le_trans (hd_le_w u huIcc.1 huIcc.2)
        ((maxGoodAncestorWeight_spec w col (M - 1) k' ℓ).1 u hu_lt
          (by omega) (by omega) hcard_u)

/-! ## Alphabet Compression Invariance for `lpcf` -/

/-- Equality-preserving alphabet compression on `xs.flatten` preserves `lpcf` for `1 ≤ k'`. -/
theorem lpcf_eq_of_char_equiv {xs xs' : List (List ℕ)} {k' : ℕ} (hk' : 1 ≤ k')
    (hlen : xs.length = xs'.length)
    (hstr_len : ∀ s (hs : s < xs.length), xs[s].length = (xs'[s]'(by omega)).length)
    (hiff : ∀ s₁ (hs₁ : s₁ < xs.length) j₁ (hj₁ : j₁ < xs[s₁].length)
              s₂ (hs₂ : s₂ < xs.length) j₂ (hj₂ : j₂ < xs[s₂].length),
      xs[s₁][j₁] = xs[s₂][j₂] ↔
        (xs'[s₁]'(by omega))[j₁]'(by rw [← hstr_len s₁ hs₁]; exact hj₁) =
        (xs'[s₂]'(by omega))[j₂]'(by rw [← hstr_len s₂ hs₂]; exact hj₂)) :
    lpcf xs k' = lpcf xs' k' := by
  have hle : ∀ (A B : List (List ℕ)) (hAB : A.length = B.length)
      (hSL : ∀ s (hs : s < A.length), A[s].length = (B[s]'(by omega)).length),
      (∀ s₁ (hs₁ : s₁ < A.length) j₁ (hj₁ : j₁ < A[s₁].length)
         s₂ (hs₂ : s₂ < A.length) j₂ (hj₂ : j₂ < A[s₂].length),
        A[s₁][j₁] = A[s₂][j₂] ↔
          (B[s₁]'(by omega))[j₁]'(by rw [← hSL s₁ hs₁]; exact hj₁) =
          (B[s₂]'(by omega))[j₂]'(by rw [← hSL s₂ hs₂]; exact hj₂)) →
      lpcf A k' ≤ lpcf B k' := by
    intro A B hAB hSL hEq
    by_cases h0 : lpcf A k' = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨w, hwlen, hper, S, hScard, hS⟩ := exists_lpcf_of_pos (Nat.pos_of_ne_zero h0)
      have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀S⟩ := hneS
      obtain ⟨a₀, ha₀_bd, ha₀_eq⟩ := isInfix_iff_exists_extract.mp (hS i₀ hi₀S)
      set w' := (B[i₀.1]'(by omega)).extract a₀ (a₀ + w.length)
      have hw'len : w'.length = w.length := by
        rw [length_extract_of_le _ (by rw [← hSL i₀.1 i₀.2]; exact ha₀_bd)]; omega
      have get_w : ∀ t (ht : t < w.length), w[t] = A[i₀.1][a₀ + t]'(by omega) := fun t ht => by
        have h := congrArg (·[t]?) ha₀_eq.symm
        rw [List.getElem?_eq_getElem ht, List.getElem?_extract A[i₀.1] (by omega),
          List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have hper' : IsPeriodic w' := by
        obtain ⟨p, ⟨hp_pos, hp_per⟩, h2p⟩ := hper
        refine ⟨p, ⟨hp_pos, fun t ht => ?_⟩, by rw [hw'len]; exact h2p⟩
        rw [hw'len] at ht
        have h1 := hp_per t ht
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
        have heq1 : A[i₀.1][a₀ + t]'(by omega) = A[i₀.1][a₀ + (t + p)]'(by omega) := by
          rw [← get_w t (by omega), ← get_w (t + p) (by omega)]; exact Option.some.inj h1
        have heq2 := (hEq i₀.1 i₀.2 (a₀ + t) (by omega) i₀.1 i₀.2 (a₀ + (t + p)) (by omega)).mp heq1
        rw [List.getElem?_extract (B[i₀.1]'(by omega)) (by omega),
          List.getElem?_extract (B[i₀.1]'(by omega)) (by omega),
          List.getElem?_eq_getElem (by rw [← hSL i₀.1 i₀.2]; omega),
          List.getElem?_eq_getElem (by rw [← hSL i₀.1 i₀.2]; omega)]
        exact congrArg some heq2
      have hcom' : IsCommonFactorAtLeast B k' w' := by
        refine ⟨S.map ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩,
          by simpa using hScard, fun j hj => ?_⟩
        obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hj
        obtain ⟨a, ha_bd, ha_eq⟩ := isInfix_iff_exists_extract.mp (hS i hiS)
        have heq_ext : w' = (B[i.1]'(by omega)).extract a (a + w.length) := by
          refine List.ext_getElem (by
            rw [hw'len, length_extract_of_le _ (by rw [← hSL i.1 i.2]; exact ha_bd)]; omega)
            fun t ht1 ht2 => ?_
          rw [getElem_extract_eq (B[i₀.1]'(by omega)) (by rw [← hSL i₀.1 i₀.2]; exact ha₀_bd) ht1,
            getElem_extract_eq (B[i.1]'(by omega)) (by rw [← hSL i.1 i.2]; exact ha_bd) ht2]
          rw [hw'len] at ht1
          have get_wi : w[t] = A[i.1][a + t]'(by omega) := by
            have h := congrArg (·[t]?) ha_eq.symm
            rw [List.getElem?_eq_getElem ht1, List.getElem?_extract A[i.1] (by omega),
              List.getElem?_eq_getElem (by omega)] at h
            exact Option.some.inj h
          exact (hEq i₀.1 i₀.2 (a₀ + t) (by omega) i.1 i.2 (a + t) (by omega)).mp
            ((get_w t ht1).symm.trans get_wi)
        rw [heq_ext]; exact List.extract_isInfix _ _ _
      exact hwlen ▸ hw'len ▸ length_le_lpcf hk' hper' hcom'
  exact le_antisymm (hle xs xs' hlen hstr_len hiff)
    (hle xs' xs hlen.symm (fun s hs => (hstr_len s (by omega)).symm)
      (fun s₁ hs₁ j₁ hj₁ s₂ hs₂ j₂ hj₂ =>
        (hiff s₁ (by omega) j₁ (by rw [hstr_len s₁ (by omega)]; exact hj₁)
          s₂ (by omega) j₂ (by rw [hstr_len s₂ (by omega)]; exact hj₂)).symm))

end Papers.arxiv_1810_02099
