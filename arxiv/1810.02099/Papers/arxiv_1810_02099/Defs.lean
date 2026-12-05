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

public import CslibFrontier.Algorithms.Lean.Palindrome.Basic
public import CslibFrontier.Foundations.Data.List.Extract
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Find

/-!
# Core Definitions for Longest Property-Preserved Common Factor (`arXiv:1810.02099`)

This module defines the fundamental string-combinatorial notions from Section 1.1–1.2 and
Sections 2–4 of Ayad, Bernardini, Grossi, Iliopoulos, Pisanti, Pissis, and Rosone,
*Longest Property-Preserved Common Factor* (`arXiv:1810.02099`):

* Squares and square-free strings (`IsSquare`, `IsSquareFree`).
* Periods, smallest period `minPeriod`, periodic strings (`IsPeriodic`), and runs (`IsRun`, `Run`).
* Matching statistics (`IsMatchingStatsAt`, `IsMatchingStats`) and square-free-preserved matching
  statistics (`longestSqFreeAt`, `sqmsAt`, `sqms`, `longestCommonSqFreeLen`).
* Longest periodic-preserved common factor (`IsCommonFactorAtLeast`, `lpcf`).
* Longest palindromic-preserved common factor (`lpalcf`, `lpalcfOdd`, `lpalcfEven`), building on
  Mathlib's `List.Palindrome` and CslibFrontier's `Cslib.Algorithms.Lean.Palindrome.radius` and
  `maxPalindrome`.

Following standard stringology convention (implicit in Section 1.1 of `arXiv:1810.02099`), a square
`uu` requires `u` to be non-empty (`u ≠ []`). All positional substrings `x[i..j]` use half-open
`List.extract x i (j + 1)`.
-/

public section

namespace Papers.arxiv_1810_02099

variable {α : Type*}

/-! ## Factors and Positional Extracts -/

/-- A string `w` is a factor (`List.IsInfix`) of `x` iff it equals `x.extract i (i + w.length)`
for some starting position `i` with `i + w.length ≤ x.length`. -/
theorem isInfix_iff_exists_extract {w x : List α} :
    w <:+: x ↔ ∃ i, i + w.length ≤ x.length ∧ x.extract i (i + w.length) = w := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp, ?_⟩
    rw [List.extract_eq_take_drop, List.append_assoc,
      List.drop_append_of_le_length (le_refl _),
      List.drop_length, List.nil_append, Nat.add_sub_cancel_left,
      List.take_append_of_le_length (le_refl _), List.take_length]
  · rintro ⟨i, _, hw⟩
    rw [← hw]
    exact List.extract_isInfix x i _

/-- Length of an in-bounds `List.extract`. -/
theorem length_extract_of_le (x : List α) {a b : ℕ} (hb : b ≤ x.length) :
    (x.extract a b).length = b - a := by
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

/-- Character-level equality criterion for `List.extract`. -/
theorem extract_eq_extract_iff {x y : List α} {a b c d : ℕ}
    (hb : b ≤ x.length) (hd : d ≤ y.length) :
    x.extract a b = y.extract c d ↔
      b - a = d - c ∧ ∀ k < b - a, x[a + k]? = y[c + k]? := by
  constructor
  · intro h
    have hlen : (x.extract a b).length = (y.extract c d).length := congrArg List.length h
    rw [length_extract_of_le x hb, length_extract_of_le y hd] at hlen
    refine ⟨hlen, fun k hk => ?_⟩
    have hget : (x.extract a b)[k]? = (y.extract c d)[k]? := congrArg (·[k]?) h
    rwa [List.getElem?_extract x hk, List.getElem?_extract y (hlen ▸ hk)] at hget
  · rintro ⟨hlen, hget⟩
    apply List.ext_getElem?
    intro k
    by_cases hk : k < b - a
    · rw [List.getElem?_extract x hk, List.getElem?_extract y (hlen ▸ hk)]
      exact hget k hk
    · have h1 : (x.extract a b).length ≤ k := by rw [length_extract_of_le x hb]; omega
      have h2 : (y.extract c d).length ≤ k := by rw [length_extract_of_le y hd]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-! ## Squares and Square-Free Strings -/

/-- A string `w` is a *square* if `w = u ++ u` for some non-empty string `u`
(`arXiv:1810.02099`, Section 1.1). -/
inductive IsSquare (w : List α) : Prop where
  | mk (root : List α) (root_ne_nil : root ≠ []) (eq_append : w = root ++ root)

/-- A string `x` is *square-free* if no factor of `x` is a square
(`arXiv:1810.02099`, Section 1.1). -/
structure IsSquareFree (x : List α) : Prop where
  /-- No infix of `x` is a square. -/
  no_square_infix : ∀ w, w <:+: x → ¬ IsSquare w

/-- Characterization of `IsSquare` in terms of length and halving. -/
theorem isSquare_iff {w : List α} :
    IsSquare w ↔ 0 < w.length ∧ w.length % 2 = 0 ∧
      w.take (w.length / 2) = w.drop (w.length / 2) := by
  constructor
  · rintro ⟨u, hne, rfl⟩
    have hu : 0 < u.length := List.length_pos_iff.mpr hne
    have hlen : (u ++ u).length = 2 * u.length := by simp; omega
    have hhalf : (u ++ u).length / 2 = u.length := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hhalf, List.take_append_of_le_length (le_refl _), List.take_length,
      List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
  · rintro ⟨hpos, heven, hhalves⟩
    refine ⟨w.take (w.length / 2), ?_, ?_⟩
    · intro h
      have hlen := congrArg List.length h
      rw [List.length_take, List.length_nil] at hlen
      omega
    · conv_lhs => rw [← List.take_append_drop (w.length / 2) w]
      rw [hhalves]

/-- Decidability of `IsSquare` on types with decidable equality. -/
instance instDecidableIsSquare [DecidableEq α] (w : List α) : Decidable (IsSquare w) :=
  decidable_of_iff _ isSquare_iff.symm

/-- A square has positive even length (`≥ 2`). -/
theorem IsSquare.two_le_length {w : List α} (h : IsSquare w) : 2 ≤ w.length := by
  obtain ⟨hpos, heven, _⟩ := isSquare_iff.mp h
  omega

/-- A square `w` at positions `[i, i + 2 * k)` means its two halves agree. -/
theorem isSquare_extract_iff {x : List α} {i k : ℕ} (hk : 0 < k) (hbound : i + 2 * k ≤ x.length) :
    IsSquare (x.extract i (i + 2 * k)) ↔
      x.extract i (i + k) = x.extract (i + k) (i + 2 * k) := by
  rw [isSquare_iff, length_extract_of_le x hbound]
  have hlen : i + 2 * k - i = 2 * k := by omega
  have hhalf : (i + 2 * k - i) / 2 = k := by omega
  rw [hhalf]
  have htake : (x.extract i (i + 2 * k)).take k = x.extract i (i + k) := by
    simpa [Nat.add_sub_cancel_left] using
      List.take_extract x (a := i) (b := i + k) (c := i + 2 * k) (by omega) (by omega)
  have hdrop : (x.extract i (i + 2 * k)).drop k = x.extract (i + k) (i + 2 * k) := by
    have happ := List.extract_append_extract x (a := i) (b := i + k) (c := i + 2 * k)
      (by omega) (by omega)
    have hlen1 : (x.extract i (i + k)).length = k := by
      rw [length_extract_of_le x (by omega)]; omega
    rw [← happ, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [htake, hdrop]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨by omega, by omega, h⟩

/-- Positional characterization of `IsSquareFree`. -/
theorem isSquareFree_iff_forall_extract {x : List α} :
    IsSquareFree x ↔ ∀ i < x.length, ∀ k, 0 < k → i + 2 * k ≤ x.length →
      x.extract i (i + k) ≠ x.extract (i + k) (i + 2 * k) := by
  constructor
  · intro hsf i _ k hk hbound heq
    have hsq : IsSquare (x.extract i (i + 2 * k)) :=
      (isSquare_extract_iff hk hbound).mpr heq
    exact hsf.no_square_infix _ (List.extract_isInfix x i (i + 2 * k)) hsq
  · intro h
    refine ⟨fun w hinf hsq => ?_⟩
    obtain ⟨u, hne, rfl⟩ := hsq
    obtain ⟨i, hbound, hex⟩ := isInfix_iff_exists_extract.mp hinf
    have hu : 0 < u.length := List.length_pos_iff.mpr hne
    have hlen : (u ++ u).length = 2 * u.length := by simp; omega
    rw [hlen] at hbound hex
    have hsq' : IsSquare (x.extract i (i + 2 * u.length)) := by
      rw [hex]; exact ⟨u, hne, rfl⟩
    exact h i (by omega) u.length hu hbound ((isSquare_extract_iff hu hbound).mp hsq')

/-- Decidability of `IsSquareFree` on types with decidable equality. -/
instance instDecidableIsSquareFree [DecidableEq α] (x : List α) : Decidable (IsSquareFree x) := by
  refine decidable_of_iff
    (∀ i : Fin x.length, ∀ k : Fin (x.length + 1),
      0 < k.1 → i.1 + 2 * k.1 ≤ x.length →
      x.extract i.1 (i.1 + k.1) ≠ x.extract (i.1 + k.1) (i.1 + 2 * k.1)) ?_
  rw [isSquareFree_iff_forall_extract]
  constructor
  · intro h i hi k hk hb
    exact h ⟨i, hi⟩ ⟨k, by omega⟩ hk hb
  · intro h i k hk hb
    exact h i.1 i.2 k.1 hk hb

/-- The empty string is square-free. -/
@[simp] theorem isSquareFree_nil : IsSquareFree ([] : List α) := by
  rw [isSquareFree_iff_forall_extract]
  intro i hi
  simp at hi

/-- Every singleton string is square-free. -/
@[simp] theorem isSquareFree_singleton (a : α) : IsSquareFree [a] := by
  rw [isSquareFree_iff_forall_extract]
  intro i hi k hk hbound
  simp at hi hbound
  omega

/-! ## Periods, Periodic Strings, and Runs -/

/-- A positive integer `p` is a *period* of string `x` if `x[i] = x[i + p]` for all
`0 ≤ i < |x| - p` (`arXiv:1810.02099`, Section 1.1). -/
structure IsPeriod (x : List α) (p : ℕ) : Prop where
  /-- The period is strictly positive. -/
  pos : 0 < p
  /-- Characters separated by `p` agree within `x`. -/
  eq_shift : ∀ i, i + p < x.length → x[i]? = x[i + p]?

/-- Bounded characterization of `IsPeriod` for decidability. -/
theorem isPeriod_iff_fin (x : List α) (p : ℕ) :
    IsPeriod x p ↔ 0 < p ∧ ∀ i : Fin x.length, i.1 + p < x.length → x[i.1]? = x[i.1 + p]? := by
  constructor
  · intro h; exact ⟨h.pos, fun i hi => h.eq_shift i.1 hi⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, fun i hi => h ⟨i, by omega⟩ hi⟩

/-- Decidability of `IsPeriod` on types with decidable equality. -/
instance instDecidableIsPeriod [DecidableEq α] (x : List α) (p : ℕ) : Decidable (IsPeriod x p) :=
  decidable_of_iff _ (isPeriod_iff_fin x p).symm

/-- `max 1 x.length` is always a period of `x`. -/
theorem isPeriod_max_one_length (x : List α) : IsPeriod x (max 1 x.length) := by
  refine ⟨by omega, fun i hi => ?_⟩
  omega

/-- Every string admits at least one period. -/
theorem exists_isPeriod (x : List α) : ∃ p, IsPeriod x p :=
  ⟨max 1 x.length, isPeriod_max_one_length x⟩

/-- Any period of a string is also a period of every factor of that string. -/
theorem IsPeriod.extract {x : List α} {p : ℕ} (hp : IsPeriod x p) {a b : ℕ}
    (hb : b ≤ x.length) : IsPeriod (x.extract a b) p := by
  refine ⟨hp.pos, fun i hi => ?_⟩
  rw [length_extract_of_le x hb] at hi
  rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)]
  have h := hp.eq_shift (a + i) (by omega)
  rwa [Nat.add_assoc] at h

/-- Any period of `x` is also a period of every infix `w <:+: x`. -/
theorem IsPeriod.of_isInfix {w x : List α} {p : ℕ} (hp : IsPeriod x p) (hinf : w <:+: x) :
    IsPeriod w p := by
  obtain ⟨i, hb, hw⟩ := isInfix_iff_exists_extract.mp hinf
  rw [← hw]
  exact hp.extract hb

/-- Shifting by any multiple of a period preserves characters within bounds. -/
theorem IsPeriod.getElem?_add_mul {x : List α} {p : ℕ} (hp : IsPeriod x p)
    {i m : ℕ} (hi : i + m * p < x.length) : x[i]? = x[i + m * p]? := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : i + m * p < x.length := by
      have : (m + 1) * p = m * p + p := Nat.succ_mul m p
      omega
    have h2 : (i + m * p) + p < x.length := by
      have : (m + 1) * p = m * p + p := Nat.succ_mul m p
      omega
    rw [ih h1, hp.eq_shift (i + m * p) h2]
    congr 1
    rw [Nat.succ_mul, Nat.add_assoc]

/-- The smallest period `per(x)` of a string `x` (`arXiv:1810.02099`, Section 1.1). -/
noncomputable def minPeriod (x : List α) : ℕ := by
  classical
  exact Nat.find (exists_isPeriod x)

/-- `minPeriod x` is a period of `x`. -/
theorem isPeriod_minPeriod (x : List α) : IsPeriod x (minPeriod x) := by
  classical
  exact Nat.find_spec (exists_isPeriod x)

/-- `minPeriod x` is positive. -/
theorem minPeriod_pos (x : List α) : 0 < minPeriod x :=
  (isPeriod_minPeriod x).pos

/-- `minPeriod x` is at most any period of `x`. -/
theorem minPeriod_le {x : List α} {p : ℕ} (hp : IsPeriod x p) : minPeriod x ≤ p := by
  classical
  exact Nat.find_min' (exists_isPeriod x) hp

/-- `minPeriod x ≤ x.length` for any non-empty string `x`. -/
theorem minPeriod_le_length {x : List α} (hx : x ≠ []) : minPeriod x ≤ x.length := by
  have hpos : 0 < x.length := List.length_pos_iff.mpr hx
  have hmax : max 1 x.length = x.length := by omega
  simpa only [hmax] using minPeriod_le (isPeriod_max_one_length x)

/-- `minPeriod` of any factor is at most `minPeriod` of the whole string. -/
theorem minPeriod_le_of_isInfix {w x : List α} (hinf : w <:+: x) :
    minPeriod w ≤ minPeriod x :=
  minPeriod_le ((isPeriod_minPeriod x).of_isInfix hinf)

/-- Exact characterization of `minPeriod x = p`. -/
theorem minPeriod_eq_iff {x : List α} {p : ℕ} :
    minPeriod x = p ↔ IsPeriod x p ∧ ∀ q < p, ¬ IsPeriod x q := by
  constructor
  · rintro rfl
    exact ⟨isPeriod_minPeriod x, fun q hq hqp => Nat.not_lt_of_ge (minPeriod_le hqp) hq⟩
  · rintro ⟨hp, hmin⟩
    have hle : minPeriod x ≤ p := minPeriod_le hp
    by_contra hne
    exact hmin (minPeriod x) (by omega) (isPeriod_minPeriod x)

/-- A string `u` is *periodic* iff `per(u) ≤ |u| / 2`, equivalently `2 * p ≤ |u|` for some period
`p` (`arXiv:1810.02099`, Section 1.1). -/
inductive IsPeriodic (u : List α) : Prop where
  | mk (period : ℕ) (isPeriod : IsPeriod u period) (two_mul_le : 2 * period ≤ u.length)

/-- Equivalence with the paper's definition `2 * per(u) ≤ |u|`. -/
theorem isPeriodic_iff_two_mul_minPeriod_le {u : List α} :
    IsPeriodic u ↔ 2 * minPeriod u ≤ u.length := by
  constructor
  · rintro ⟨p, hp, h2p⟩
    have := minPeriod_le hp
    omega
  · intro h
    exact ⟨minPeriod u, isPeriod_minPeriod u, h⟩

/-- Bounded characterization of `IsPeriodic` for decidability. -/
theorem isPeriodic_iff_fin (u : List α) :
    IsPeriodic u ↔ ∃ p : Fin (u.length + 1), IsPeriod u p.1 ∧ 2 * p.1 ≤ u.length := by
  constructor
  · rintro ⟨p, hp, h2p⟩; exact ⟨⟨p, by omega⟩, hp, h2p⟩
  · rintro ⟨p, hp, h2p⟩; exact ⟨p.1, hp, h2p⟩

/-- Decidability of `IsPeriodic` on types with decidable equality. -/
instance instDecidableIsPeriodic [DecidableEq α] (u : List α) : Decidable (IsPeriodic u) :=
  decidable_of_iff _ (isPeriodic_iff_fin u).symm

/-- Every periodic string has length at least `2`. -/
theorem IsPeriodic.two_le_length {u : List α} (h : IsPeriodic u) : 2 ≤ u.length := by
  obtain ⟨p, hp, h2p⟩ := h
  have := hp.pos
  omega

/-- A *run* (maximal periodicity) of a string `x` is a triple `(l, r, p)` where `0 ≤ l ≤ r < |x|`,
`p = per(x[l..r])`, `2 * p ≤ r - l + 1`, and periodicity with period `p` cannot be extended to
the left or right (`arXiv:1810.02099`, Section 1.1). -/
@[ext]
structure Run where
  /-- Left endpoint `l` (0-indexed inclusive). -/
  l : ℕ
  /-- Right endpoint `r` (0-indexed inclusive). -/
  r : ℕ
  /-- Smallest period `p = per(x[l..r])`. -/
  p : ℕ
  deriving DecidableEq, Repr

/-- Predicate asserting that `run = ⟨l, r, p⟩` is a run of `x` (`arXiv:1810.02099`, Section 1.1). -/
structure IsRun (x : List α) (run : Run) : Prop where
  /-- Left endpoint does not exceed right endpoint. -/
  l_le_r : run.l ≤ run.r
  /-- Right endpoint lies inside `x`. -/
  r_lt_length : run.r < x.length
  /-- `run.p` is the smallest period of `x[l..r]`. -/
  p_eq_minPeriod : run.p = minPeriod (x.extract run.l (run.r + 1))
  /-- The run spans at least two full periods. -/
  two_mul_p_le : 2 * run.p ≤ run.r - run.l + 1
  /-- Periodicity with period `p` cannot be extended to the left. -/
  left_max : run.l = 0 ∨ x[run.l - 1]? ≠ x[run.l + run.p - 1]?
  /-- Periodicity with period `p` cannot be extended to the right. -/
  right_max : run.r + 1 = x.length ∨ x[run.r + 1 - run.p]? ≠ x[run.r + 1]?

/-- The factor `x[l..r]` of a run has length `r - l + 1`. -/
theorem IsRun.length_factor {x : List α} {run : Run} (h : IsRun x run) :
    (x.extract run.l (run.r + 1)).length = run.r - run.l + 1 := by
  have hl : run.l ≤ run.r := h.l_le_r
  have hr : run.r < x.length := h.r_lt_length
  rw [length_extract_of_le x (by omega)]
  omega

/-- The period of a run is positive. -/
theorem IsRun.p_pos {x : List α} {run : Run} (h : IsRun x run) : 0 < run.p := by
  rw [h.p_eq_minPeriod]
  exact minPeriod_pos _

/-- The factor `x[l..r]` of a run has period `run.p`. -/
theorem IsRun.isPeriod {x : List α} {run : Run} (h : IsRun x run) :
    IsPeriod (x.extract run.l (run.r + 1)) run.p := by
  rw [h.p_eq_minPeriod]
  exact isPeriod_minPeriod _

/-- The factor `x[l..r]` of a run is periodic. -/
theorem IsRun.isPeriodic {x : List α} {run : Run} (h : IsRun x run) :
    IsPeriodic (x.extract run.l (run.r + 1)) :=
  ⟨run.p, h.isPeriod, by rw [h.length_factor]; exact h.two_mul_p_le⟩

/-- Every length-`2p` factor starting at `i` inside a run `[l, r]` (`l ≤ i` and `i + 2p ≤ r + 1`)
is a square. -/
theorem IsRun.isSquare_of_mem {x : List α} {run : Run} (h : IsRun x run) {i : ℕ}
    (hil : run.l ≤ i) (hir : i + 2 * run.p ≤ run.r + 1) :
    IsSquare (x.extract i (i + 2 * run.p)) := by
  have hp : 0 < run.p := h.p_pos
  have hbound : i + 2 * run.p ≤ x.length := by have := h.r_lt_length; omega
  rw [isSquare_extract_iff hp hbound,
    extract_eq_extract_iff (by omega) (by omega)]
  refine ⟨by omega, fun k hk => ?_⟩
  have hper := h.isPeriod
  have hlen := h.length_factor
  have h1 := hper.eq_shift (i - run.l + k) (by omega)
  rw [List.getElem?_extract x (by omega), List.getElem?_extract x (by omega)] at h1
  convert h1 using 2 <;> omega

/-- Bounded characterization of `IsRun` for decidability. -/
theorem isRun_iff_fin (x : List α) (run : Run) :
    IsRun x run ↔
      run.l ≤ run.r ∧ run.r < x.length ∧
      (IsPeriod (x.extract run.l (run.r + 1)) run.p ∧
        ∀ q : Fin run.p, ¬ IsPeriod (x.extract run.l (run.r + 1)) q.1) ∧
      2 * run.p ≤ run.r - run.l + 1 ∧
      (run.l = 0 ∨ x[run.l - 1]? ≠ x[run.l + run.p - 1]?) ∧
      (run.r + 1 = x.length ∨ x[run.r + 1 - run.p]? ≠ x[run.r + 1]?) := by
  have hmin : run.p = minPeriod (x.extract run.l (run.r + 1)) ↔
      IsPeriod (x.extract run.l (run.r + 1)) run.p ∧
      ∀ q : Fin run.p, ¬ IsPeriod (x.extract run.l (run.r + 1)) q.1 := by
    rw [eq_comm, minPeriod_eq_iff]
    constructor
    · rintro ⟨hp, hlt⟩; exact ⟨hp, fun q => hlt q.1 q.2⟩
    · rintro ⟨hp, hlt⟩; exact ⟨hp, fun q hq => hlt ⟨q, hq⟩⟩
  constructor
  · intro h
    exact ⟨h.l_le_r, h.r_lt_length, hmin.mp h.p_eq_minPeriod, h.two_mul_p_le,
      h.left_max, h.right_max⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, hmin.mpr h3, h4, h5, h6⟩

/-- Decidability of `IsRun` on types with decidable equality. -/
instance instDecidableIsRun [DecidableEq α] (x : List α) (run : Run) : Decidable (IsRun x run) :=
  decidable_of_iff _ (isRun_iff_fin x run).symm

/-! ## Matching Statistics and Square-Free-Preserved Matching Statistics -/

/-- `longestSqFreeAt x i` (`L_x[i]` in `arXiv:1810.02099`, Section 2): the length of the longest
square-free factor starting at position `i` of `x`. -/
noncomputable def longestSqFreeAt (x : List α) (i : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => i + k ≤ x.length ∧ IsSquareFree (x.extract i (i + k))) x.length

/-- `i + longestSqFreeAt x i ≤ x.length` whenever `i ≤ x.length`. -/
theorem add_longestSqFreeAt_le {x : List α} {i : ℕ} (hi : i ≤ x.length) :
    i + longestSqFreeAt x i ≤ x.length := by
  classical
  unfold longestSqFreeAt
  have h0 : i + 0 ≤ x.length ∧ IsSquareFree (x.extract i (i + 0)) := by
    simp [hi]
  have hspec := Nat.findGreatest_spec (P := fun k => i + k ≤ x.length ∧
    IsSquareFree (x.extract i (i + k))) (Nat.zero_le x.length) h0
  exact hspec.1

/-- The factor of length `longestSqFreeAt x i` starting at `i` is square-free. -/
theorem isSquareFree_extract_longestSqFreeAt {x : List α} {i : ℕ} (hi : i ≤ x.length) :
    IsSquareFree (x.extract i (i + longestSqFreeAt x i)) := by
  classical
  unfold longestSqFreeAt
  have h0 : i + 0 ≤ x.length ∧ IsSquareFree (x.extract i (i + 0)) := by
    simp [hi]
  have hspec := Nat.findGreatest_spec (P := fun k => i + k ≤ x.length ∧
    IsSquareFree (x.extract i (i + k))) (Nat.zero_le x.length) h0
  exact hspec.2

/-- Any square-free factor starting at `i` has length at most `longestSqFreeAt x i`. -/
theorem le_longestSqFreeAt {x : List α} {i k : ℕ} (hbound : i + k ≤ x.length)
    (hsf : IsSquareFree (x.extract i (i + k))) : k ≤ longestSqFreeAt x i := by
  classical
  exact Nat.le_findGreatest (by omega) ⟨hbound, hsf⟩

/-- `longestSqFreeAt x i ≤ x.length - i`. -/
theorem longestSqFreeAt_le_sub {x : List α} {i : ℕ} (hi : i ≤ x.length) :
    longestSqFreeAt x i ≤ x.length - i := by
  have := add_longestSqFreeAt_le hi
  omega

/-- Specification of the matching statistics entry `MS_y[j] = (len, pos)` of `y` with respect to
`x` (`arXiv:1810.02099`, Section 1.2). -/
structure IsMatchingStatsAt (x y : List α) (j len pos : ℕ) : Prop where
  /-- The matched prefix stays within `y`. -/
  j_add_le : j + len ≤ y.length
  /-- The witness occurrence stays within `x`. -/
  pos_add_le : pos + len ≤ x.length
  /-- The factors match character-for-character. -/
  extract_eq : x.extract pos (pos + len) = y.extract j (j + len)
  /-- Maximality: no longer prefix of `y[j..|y|-1]` occurs in `x`. -/
  maximality : ∀ k, j + k ≤ y.length → y.extract j (j + k) <:+: x → k ≤ len

/-- Specification of the full matching statistics array `MS_y[0..|y|-1]` of `y` w.r.t. `x`. -/
structure IsMatchingStats (x y : List α) (ms : List (ℕ × ℕ)) : Prop where
  /-- `MS_y` has length `|y|`. -/
  length_eq : ms.length = y.length
  /-- Each entry satisfies `IsMatchingStatsAt`. -/
  entry_spec : ∀ j (hjm : j < ms.length), IsMatchingStatsAt x y j ms[j].1 ms[j].2

/-- `sqmsAt x y j` (`SQMS_y[j]` in `arXiv:1810.02099`, Section 2): the length of the longest
square-free prefix of `y[j..|y|-1]` that is a factor of `x`. -/
noncomputable def sqmsAt (x y : List α) (j : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => j + k ≤ y.length ∧ y.extract j (j + k) <:+: x ∧ IsSquareFree (y.extract j (j + k)))
    y.length

/-- The square-free-preserved matching statistics array `SQMS_y[0..|y|-1]`. -/
noncomputable def sqms (x y : List α) : List ℕ :=
  (List.range y.length).map (sqmsAt x y)

/-- Length of `sqms x y` equals `y.length`. -/
@[simp] theorem length_sqms (x y : List α) : (sqms x y).length = y.length := by
  simp [sqms]

/-- `j`-th entry of `sqms x y` is `sqmsAt x y j`. -/
theorem getElem_sqms (x y : List α) {j : ℕ} (hj : j < (sqms x y).length) :
    (sqms x y)[j] = sqmsAt x y j := by
  simp only [sqms, List.getElem_map, List.getElem_range]

/-- Specification of `sqmsAt x y j`: it achieves a valid common square-free prefix at `j`. -/
theorem sqmsAt_spec {x y : List α} {j : ℕ} (hj : j ≤ y.length) :
    j + sqmsAt x y j ≤ y.length ∧
      y.extract j (j + sqmsAt x y j) <:+: x ∧
      IsSquareFree (y.extract j (j + sqmsAt x y j)) := by
  classical
  unfold sqmsAt
  have h0 : j + 0 ≤ y.length ∧ y.extract j (j + 0) <:+: x ∧
      IsSquareFree (y.extract j (j + 0)) := by
    simp [hj]
  exact Nat.findGreatest_spec
    (P := fun k => j + k ≤ y.length ∧ y.extract j (j + k) <:+: x ∧
      IsSquareFree (y.extract j (j + k)))
    (Nat.zero_le y.length) h0

/-- Maximality of `sqmsAt x y j`. -/
theorem le_sqmsAt {x y : List α} {j k : ℕ} (hb : j + k ≤ y.length)
    (hinf : y.extract j (j + k) <:+: x) (hsf : IsSquareFree (y.extract j (j + k))) :
    k ≤ sqmsAt x y j := by
  classical
  exact Nat.le_findGreatest (by omega) ⟨hb, hinf, hsf⟩

/-- Length of a longest square-free factor common to `x` and `y`. -/
noncomputable def longestCommonSqFreeLen (x y : List α) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => ∃ w : List α, w.length = k ∧ w <:+: x ∧ w <:+: y ∧ IsSquareFree w)
    (min x.length y.length)

/-- Existence of a square-free common factor achieving `longestCommonSqFreeLen x y`. -/
theorem exists_longestCommonSqFree (x y : List α) :
    ∃ w : List α, w.length = longestCommonSqFreeLen x y ∧
      w <:+: x ∧ w <:+: y ∧ IsSquareFree w := by
  classical
  unfold longestCommonSqFreeLen
  exact Nat.findGreatest_spec
    (P := fun k => ∃ w : List α, w.length = k ∧ w <:+: x ∧ w <:+: y ∧ IsSquareFree w)
    (Nat.zero_le _) ⟨[], rfl, List.nil_infix, List.nil_infix, isSquareFree_nil⟩

/-- Maximality of `longestCommonSqFreeLen x y`. -/
theorem length_le_longestCommonSqFreeLen {x y w : List α}
    (hx : w <:+: x) (hy : w <:+: y) (hsf : IsSquareFree w) :
    w.length ≤ longestCommonSqFreeLen x y := by
  classical
  exact Nat.le_findGreatest (le_min hx.length_le hy.length_le) ⟨w, rfl, hx, hy, hsf⟩

/-! ## Longest Periodic-Preserved Common Factor (`LPCF_{k'}`) -/

/-- `w` is a common factor of at least `k'` strings in the collection `xs`
(`arXiv:1810.02099`, Section 3). -/
inductive IsCommonFactorAtLeast (xs : List (List α)) (k' : ℕ) (w : List α) : Prop where
  | mk (indices : Finset (Fin xs.length)) (card_ge : k' ≤ indices.card)
      (isInfix_mem : ∀ i ∈ indices, w <:+: xs[i.1])

/-- Maximum length of a string in a list of strings (`0` if the list is empty). -/
def maxStrLen (xs : List (List α)) : ℕ :=
  xs.foldl (fun m x => max m x.length) 0

/-- Every string in `xs` has length at most `maxStrLen xs`. -/
theorem length_le_maxStrLen {xs : List (List α)} {x : List α} (hx : x ∈ xs) :
    x.length ≤ maxStrLen xs := by
  have hgen : ∀ (l : List (List α)) (init : ℕ),
      init ≤ l.foldl (fun m s => max m s.length) init ∧
      ∀ s ∈ l, s.length ≤ l.foldl (fun m t => max m t.length) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_refl _, by simp⟩
    | cons a l ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init a.length)
      refine ⟨(le_max_left _ _).trans h1, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact (le_max_right _ _).trans h1
      · exact h2 s hs'
  exact (hgen xs 0).2 x hx

/-- `lpcf xs k'` (`LPCF_{k'}` in `arXiv:1810.02099`, Section 3): the maximal length of a periodic
factor common to at least `k'` strings in `xs`, or `0` if none exists. -/
noncomputable def lpcf (xs : List (List α)) (k' : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun len => ∃ w : List α, w.length = len ∧ IsPeriodic w ∧ IsCommonFactorAtLeast xs k' w)
    (maxStrLen xs)

/-- If `lpcf xs k' > 0`, there exists a periodic common factor of at least `k'` strings in `xs`
achieving length `lpcf xs k'`. -/
theorem exists_lpcf_of_pos {xs : List (List α)} {k' : ℕ} (hpos : 0 < lpcf xs k') :
    ∃ w : List α, w.length = lpcf xs k' ∧ IsPeriodic w ∧ IsCommonFactorAtLeast xs k' w := by
  classical
  exact Nat.findGreatest_of_ne_zero (m := lpcf xs k') rfl (Nat.ne_of_gt hpos)

/-- Every periodic factor common to at least `k'` strings (with `1 ≤ k'`) has length at most
`lpcf xs k'`. -/
theorem length_le_lpcf {xs : List (List α)} {k' : ℕ} {w : List α}
    (hk' : 1 ≤ k') (hper : IsPeriodic w) (hcom : IsCommonFactorAtLeast xs k' w) :
    w.length ≤ lpcf xs k' := by
  classical
  obtain ⟨S, hScard, hS⟩ := hcom
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  have hle : w.length ≤ maxStrLen xs :=
    (hS i hi).length_le.trans (length_le_maxStrLen (List.getElem_mem i.2))
  exact Nat.le_findGreatest hle ⟨w, rfl, hper, ⟨S, hScard, hS⟩⟩

/-! ## Longest Palindromic-Preserved Common Factor (`LPALCF`) -/

/-- `lpalcf x y` (`LPALCF` in `arXiv:1810.02099`, Section 4): the maximal length of a palindromic
factor common to `x` and `y`. -/
noncomputable def lpalcf (x y : List α) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => ∃ w : List α, w.length = k ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome)
    (min x.length y.length)

/-- Length of a longest odd-length palindromic factor common to `x` and `y` (`0` if none). -/
noncomputable def lpalcfOdd (x y : List α) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => k % 2 = 1 ∧ ∃ w : List α, w.length = k ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome)
    (min x.length y.length)

/-- Length of a longest even-length palindromic factor common to `x` and `y`. -/
noncomputable def lpalcfEven (x y : List α) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => k % 2 = 0 ∧ ∃ w : List α, w.length = k ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome)
    (min x.length y.length)

/-- Existence of a common palindromic factor achieving `lpalcf x y`. -/
theorem exists_lpalcf (x y : List α) :
    ∃ w : List α, w.length = lpalcf x y ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome := by
  classical
  unfold lpalcf
  exact Nat.findGreatest_spec
    (P := fun k => ∃ w : List α, w.length = k ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome)
    (Nat.zero_le _) ⟨[], rfl, List.nil_infix, List.nil_infix, List.Palindrome.nil⟩

/-- Maximality of `lpalcf x y`. -/
theorem length_le_lpalcf {x y w : List α}
    (hx : w <:+: x) (hy : w <:+: y) (hpal : w.Palindrome) : w.length ≤ lpalcf x y := by
  classical
  exact Nat.le_findGreatest (le_min hx.length_le hy.length_le) ⟨w, rfl, hx, hy, hpal⟩

/-- If `lpalcfOdd x y > 0`, there is an odd-length common palindrome achieving it. -/
theorem exists_lpalcfOdd_of_pos {x y : List α} (hpos : 0 < lpalcfOdd x y) :
    lpalcfOdd x y % 2 = 1 ∧
      ∃ w : List α, w.length = lpalcfOdd x y ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome := by
  classical
  exact Nat.findGreatest_of_ne_zero (m := lpalcfOdd x y) rfl (Nat.ne_of_gt hpos)

/-- Every odd-length common palindrome of `x` and `y` has length at most `lpalcfOdd x y`. -/
theorem length_le_lpalcfOdd {x y w : List α} (hodd : w.length % 2 = 1)
    (hx : w <:+: x) (hy : w <:+: y) (hpal : w.Palindrome) : w.length ≤ lpalcfOdd x y := by
  classical
  exact Nat.le_findGreatest (le_min hx.length_le hy.length_le) ⟨hodd, w, rfl, hx, hy, hpal⟩

/-- If `lpalcfEven x y > 0`, there is an even-length common palindrome achieving it. -/
theorem exists_lpalcfEven_of_pos {x y : List α} (hpos : 0 < lpalcfEven x y) :
    lpalcfEven x y % 2 = 0 ∧
      ∃ w : List α, w.length = lpalcfEven x y ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome := by
  classical
  exact Nat.findGreatest_of_ne_zero (m := lpalcfEven x y) rfl (Nat.ne_of_gt hpos)

/-- Every even-length common palindrome of `x` and `y` has length at most `lpalcfEven x y`. -/
theorem length_le_lpalcfEven {x y w : List α} (heven : w.length % 2 = 0)
    (hx : w <:+: x) (hy : w <:+: y) (hpal : w.Palindrome) : w.length ≤ lpalcfEven x y := by
  classical
  exact Nat.le_findGreatest (le_min hx.length_le hy.length_le) ⟨heven, w, rfl, hx, hy, hpal⟩

/-- `lpalcf x y` equals the maximum of `lpalcfOdd x y` and `lpalcfEven x y`. -/
theorem lpalcf_eq_max_odd_even (x y : List α) :
    lpalcf x y = max (lpalcfOdd x y) (lpalcfEven x y) := by
  classical
  apply le_antisymm
  · obtain ⟨w, hwlen, hx, hy, hpal⟩ := exists_lpalcf x y
    rw [← hwlen]
    by_cases hpar : w.length % 2 = 1
    · exact le_trans (Nat.le_findGreatest (le_min hx.length_le hy.length_le)
        ⟨hpar, w, rfl, hx, hy, hpal⟩) (le_max_left _ _)
    · have hev : w.length % 2 = 0 := by omega
      exact le_trans (Nat.le_findGreatest (le_min hx.length_le hy.length_le)
        ⟨hev, w, rfl, hx, hy, hpal⟩) (le_max_right _ _)
  · apply max_le
    · by_cases h0 : lpalcfOdd x y = 0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨_, w, hwlen, hx, hy, hpal⟩ :=
          Nat.findGreatest_of_ne_zero (m := lpalcfOdd x y) rfl h0
        rw [← hwlen]; exact length_le_lpalcf hx hy hpal
    · have hspec : lpalcfEven x y % 2 = 0 ∧
          ∃ w : List α, w.length = lpalcfEven x y ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome := by
        unfold lpalcfEven
        exact Nat.findGreatest_spec
          (P := fun k => k % 2 = 0 ∧
            ∃ w : List α, w.length = k ∧ w <:+: x ∧ w <:+: y ∧ w.Palindrome)
          (Nat.zero_le (min x.length y.length))
          ⟨by decide, [], rfl, List.nil_infix, List.nil_infix, List.Palindrome.nil⟩
      obtain ⟨_, w, hwlen, hx, hy, hpal⟩ := hspec
      rw [← hwlen]; exact length_le_lpalcf hx hy hpal

end Papers.arxiv_1810_02099
