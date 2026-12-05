module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Bartek Klin, "A
   non-regular language of infinite trees that is recognizable by a sort-wise finite algebra",
   arXiv:1804.06667, https://arxiv.org/abs/1804.06667, DOI:
   https://doi.org/10.23638/LMCS-15(4:11)2019. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_06667.OmegaClone
public import Papers.arxiv_1804_06667.ParityAutomata
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Range

/-!
# Run Profiles and the Composition Parity Game

Formalizes Theorem 1 (`thm:regular-algebra-languages`, Bojańczyk and Klin, `arXiv:1804.06667`,
Section 3): every regular tree language is recognized by a finitely generated, rank-wise finite
$\omega$-clone.

Given a nondeterministic parity tree automaton `A` with state priorities bounded by `N`, we assign
to each term `t : Clone S n` its upward-closed run profile `termProfile A hN n t`, consisting of
pairs `(q, R)` where `q : A.State` and `R : Set (A.State × Fin N × Fin n)` upper-bounds the triples
`(state, max priority on path, port)` at all port leaves of some parity run of `A` on `t` starting
in `q`. Using a two-player composition parity game (`compGame`), we prove that
`termProfile A hN n (Clone.mu n t)` depends only on `Clone.map (termProfile A hN) n t`, inducing a
finitely generated, rank-wise finite quotient $\omega$-clone `profileOmegaClone A hN` recognizing
`A.language`.

## Main definitions

* `ParityTreeAutomaton.TermRun` : a run of `A` on a term `t : Clone S n` with `n` ports.
* `ParityTreeAutomaton.Profile`, `ParityTreeAutomaton.termProfile` : upward-closed run profiles
  for terms of arbitrary rank `n`.
* `ParityTreeAutomaton.profileOmegaClone` : the rank-wise finite, finitely generated profile
  $\omega$-clone of `A`.

## Main results

* `ParityTreeAutomaton.profileOmegaClone_rankWiseFinite` : `profileOmegaClone A hN` is rank-wise
  finite.
* `ParityTreeAutomaton.profileOmegaClone_isFinitelyGenerated` : `profileOmegaClone A hN` is
  finitely generated.
* `ParityTreeAutomaton.profileOmegaClone_recognizes` : `profileOmegaClone A hN` recognizes
  `A.language`.
* `regular_recognized_by_rankWiseFinite_finitelyGenerated_omegaClone` : Theorem 1
  (`thm:regular-algebra-languages`).
-/

public section

namespace Papers.arxiv_1804_06667

universe u

/-! ### Path Maxima and Sequence Parity Utilities -/

/-- Maximum value of `f` along all prefixes of `u` (inclusive of `[]` and `u`). -/
def maxPrioPath (f : List ℕ → ℕ) (u : List ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (u.length + 1))).sup (fun i ↦ f (u.take i.1))

/-- `maxPrioPath` on the empty path equals `f []`. -/
theorem maxPrioPath_nil (f : List ℕ → ℕ) : maxPrioPath f [] = f [] := by
  unfold maxPrioPath
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    simp
  · exact Finset.le_sup (f := fun i : Fin 1 ↦ f ([].take i.1))
      (Finset.mem_univ (⟨0, Nat.zero_lt_one⟩ : Fin 1))

/-- Every prefix value is bounded by `maxPrioPath`. -/
theorem le_maxPrioPath (f : List ℕ → ℕ) (u : List ℕ) {i : ℕ} (hi : i ≤ u.length) :
    f (u.take i) ≤ maxPrioPath f u :=
  Finset.le_sup (f := fun j : Fin (u.length + 1) ↦ f (u.take j.1))
    (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (u.length + 1)))

/-- `maxPrioPath` is attained at some prefix. -/
theorem exists_eq_maxPrioPath (f : List ℕ → ℕ) (u : List ℕ) :
    ∃ i ≤ u.length, maxPrioPath f u = f (u.take i) := by
  unfold maxPrioPath
  have hne : (Finset.univ : Finset (Fin (u.length + 1))).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup _ hne (fun i : Fin (u.length + 1) ↦ f (u.take i.1)) with
    ⟨i, _, hi⟩
  exact ⟨i.1, Nat.le_of_lt_succ i.2, hi⟩

/-- `maxPrioPath` respects a uniform strict upper bound. -/
theorem maxPrioPath_lt {N : ℕ} {f : List ℕ → ℕ} (hN : ∀ v, f v < N) (u : List ℕ) :
    maxPrioPath f u < N := by
  rcases exists_eq_maxPrioPath f u with ⟨i, _, hi⟩
  rw [hi]
  exact hN _

/-- Congruence of `maxPrioPath` on matching prefixes. -/
theorem maxPrioPath_congr {f g : List ℕ → ℕ} {u : List ℕ}
    (h : ∀ i ≤ u.length, f (u.take i) = g (u.take i)) :
    maxPrioPath f u = maxPrioPath g u := by
  unfold maxPrioPath
  congr 1
  funext i
  exact h i.1 (Nat.le_of_lt_succ i.2)

/-- `maxPrioPath` decomposes across path concatenation. -/
theorem maxPrioPath_append (f : List ℕ → ℕ) (u w : List ℕ) :
    maxPrioPath f (u ++ w) =
      max (maxPrioPath f u) (maxPrioPath (fun x ↦ f (u ++ x)) w) := by
  apply le_antisymm
  · unfold maxPrioPath
    refine Finset.sup_le fun i _ ↦ ?_
    by_cases hle : i.1 ≤ u.length
    · rw [List.take_append_of_le_length hle]
      exact le_trans (le_maxPrioPath f u hle) (le_max_left _ _)
    · have hgt : u.length ≤ i.1 := by omega
      have hsub : i.1 - u.length ≤ w.length := by
        have := i.2
        simp only [List.length_append] at this
        omega
      rw [List.take_append, List.take_of_length_le hgt]
      exact le_trans (le_maxPrioPath (fun x ↦ f (u ++ x)) w hsub) (le_max_right _ _)
  · refine max_le ?_ ?_
    · unfold maxPrioPath
      refine Finset.sup_le fun i _ ↦ ?_
      have hi : i.1 ≤ u.length := Nat.le_of_lt_succ i.2
      have hle : i.1 ≤ (u ++ w).length := by simp only [List.length_append]; omega
      have htake : (u ++ w).take i.1 = u.take i.1 := List.take_append_of_le_length hi
      rw [← htake]
      exact le_maxPrioPath f (u ++ w) hle
    · unfold maxPrioPath
      refine Finset.sup_le fun j _ ↦ ?_
      have hj : j.1 ≤ w.length := Nat.le_of_lt_succ j.2
      have hle : u.length + j.1 ≤ (u ++ w).length := by simp only [List.length_append]; omega
      have htake : (u ++ w).take (u.length + j.1) = u ++ w.take j.1 := by
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right u.length j.1),
          Nat.add_sub_cancel_left]
      dsimp only
      rw [← htake]
      exact le_maxPrioPath f (u ++ w) hle

/-- Interleaving zeros at odd positions preserves `MaxInfOften`. -/
theorem maxInfOften_interleave_zero_iff (a b : ℕ → ℕ)
    (heven : ∀ k, b (2 * k) = a k) (hodd : ∀ k, b (2 * k + 1) = 0) (m : ℕ) :
    MaxInfOften b m ↔ MaxInfOften a m := by
  rw [maxInfOften_iff, maxInfOften_iff]
  constructor
  · rintro ⟨hinf, ⟨N, hbd⟩⟩
    refine ⟨fun M ↦ ?_, ⟨N, fun k hk ↦ ?_⟩⟩
    · by_cases hm : m = 0
      · subst hm
        refine ⟨max M N, le_max_left _ _, ?_⟩
        have hle : a (max M N) ≤ 0 := by
          rw [← heven (max M N)]
          exact hbd (2 * max M N) (by omega)
        omega
      · rcases hinf (2 * M) with ⟨n, hn, hbn⟩
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact ⟨k, by omega, by rwa [← heven k]⟩
        · rw [hodd k] at hbn
          exact absurd hbn.symm hm
    · rw [← heven k]
      exact hbd (2 * k) (by omega)
  · rintro ⟨hinf, ⟨K, hbd⟩⟩
    refine ⟨fun M ↦ ?_, ⟨2 * K, fun n hn ↦ ?_⟩⟩
    · rcases hinf M with ⟨k, hk, hak⟩
      exact ⟨2 * k, by omega, by rw [heven k, hak]⟩
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [heven k]
        exact hbd k (by omega)
      · rw [hodd k]
        exact Nat.zero_le m

private theorem strictMono_add_le {idx : ℕ → ℕ} (hinc : ∀ k, idx k < idx (k + 1)) (k : ℕ) :
    idx 0 + k ≤ idx k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hinc k
    omega

private theorem strictMono_of_step {idx : ℕ → ℕ} (hinc : ∀ k, idx k < idx (k + 1)) :
    StrictMono idx :=
  strictMono_nat_of_lt_succ hinc

private theorem exists_idx_between {idx : ℕ → ℕ} (hinc : ∀ k, idx k < idx (k + 1))
    {n : ℕ} (hn : idx 0 ≤ n) : ∃ k : ℕ, idx k ≤ n ∧ n < idx (k + 1) := by
  classical
  have hex : ∃ j : ℕ, n < idx j := by
    refine ⟨n + 1, ?_⟩
    have := strictMono_add_le hinc (n + 1)
    omega
  let j := Nat.find hex
  have hj : n < idx j := Nat.find_spec hex
  have hj_ne : j ≠ 0 := by
    intro h0
    rw [h0] at hj
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
  rw [hk] at hj
  refine ⟨k, ?_, hj⟩
  have hmin : ¬ (n < idx k) := Nat.find_min hex (by omega)
  omega

/-- Segment maxima over consecutive intervals preserve `MaxInfOften`. -/
theorem maxInfOften_segMax_iff (g : ℕ → ℕ) (idx : ℕ → ℕ)
    (hinc : ∀ k, idx k < idx (k + 1)) (m : ℕ) :
    MaxInfOften (fun k ↦ (Finset.Icc (idx k) (idx (k + 1))).sup g) m ↔ MaxInfOften g m := by
  have hmono := strictMono_of_step hinc
  rw [maxInfOften_iff, maxInfOften_iff]
  constructor
  · rintro ⟨hinf, ⟨K, hbd⟩⟩
    refine ⟨fun M ↦ ?_, ⟨idx K, fun n hn ↦ ?_⟩⟩
    · rcases hinf M with ⟨k, hk, hkm⟩
      have hne : (Finset.Icc (idx k) (idx (k + 1))).Nonempty :=
        ⟨idx k, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_of_lt (hinc k)⟩⟩
      rcases Finset.exists_mem_eq_sup _ hne g with ⟨n, hnI, hgn⟩
      have hge : idx k ≤ n := (Finset.mem_Icc.mp hnI).1
      have hadd := strictMono_add_le hinc k
      exact ⟨n, by omega, hgn.symm.trans hkm⟩
    · have h0 : idx 0 ≤ n := le_trans (hmono.monotone (Nat.zero_le K)) hn
      rcases exists_idx_between hinc h0 with ⟨k, hk1, hk2⟩
      have hKk : K ≤ k := by
        have hlt : idx K < idx (k + 1) := lt_of_le_of_lt hn hk2
        have := hmono.lt_iff_lt.mp hlt
        omega
      have hmem : n ∈ Finset.Icc (idx k) (idx (k + 1)) :=
        Finset.mem_Icc.mpr ⟨hk1, Nat.le_of_lt hk2⟩
      exact le_trans (Finset.le_sup (f := g) hmem) (hbd k hKk)
  · rintro ⟨hinf, ⟨N, hbd⟩⟩
    refine ⟨fun M ↦ ?_, ⟨N, fun k hk ↦ ?_⟩⟩
    · let K₀ := max M N
      have hK₀ : N ≤ idx K₀ := by
        have := strictMono_add_le hinc K₀
        omega
      rcases hinf (idx K₀) with ⟨n, hn, hgn⟩
      have h0 : idx 0 ≤ n := le_trans (hmono.monotone (Nat.zero_le K₀)) hn
      rcases exists_idx_between hinc h0 with ⟨k, hk1, hk2⟩
      have hKk : K₀ ≤ k := by
        have hlt : idx K₀ < idx (k + 1) := lt_of_le_of_lt hn hk2
        have := hmono.lt_iff_lt.mp hlt
        omega
      refine ⟨k, le_trans (le_max_left M N) hKk, le_antisymm ?_ ?_⟩
      · refine Finset.sup_le fun r hr ↦ ?_
        have hr1 : idx k ≤ r := (Finset.mem_Icc.mp hr).1
        have hrN : N ≤ r := le_trans hK₀ (le_trans (hmono.monotone hKk) hr1)
        exact hbd r hrN
      · rw [← hgn]
        exact Finset.le_sup (f := g) (Finset.mem_Icc.mpr ⟨hk1, Nat.le_of_lt hk2⟩)
    · refine Finset.sup_le fun r hr ↦ ?_
      have hr1 : idx k ≤ r := (Finset.mem_Icc.mp hr).1
      have hadd := strictMono_add_le hinc k
      exact hbd r (by omega)

/-- Prepending a finite path `x` to an infinite branch `b`. -/
def prependBranch (x : List ℕ) (b : ℕ → ℕ) (m : ℕ) : ℕ :=
  if h : m < x.length then x[m] else b (m - x.length)

/-- Prefixes of `prependBranch x b` up to `x.length` are prefixes of `x`. -/
theorem branchPrefix_prependBranch_le (x : List ℕ) (b : ℕ → ℕ)
    {m : ℕ} (hm : m ≤ x.length) :
    RankedTree.branchPrefix (prependBranch x b) m = x.take m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [RankedTree.branchPrefix_succ, ih (Nat.le_of_succ_le hm)]
    have hlt : m < x.length := hm
    simp only [prependBranch, hlt, ↓reduceDIte]
    rw [List.take_succ_eq_append_getElem hlt]

/-- Prefixes of `prependBranch x b` past `x.length` append `branchPrefix b`. -/
theorem branchPrefix_prependBranch_add (x : List ℕ) (b : ℕ → ℕ) (m : ℕ) :
    RankedTree.branchPrefix (prependBranch x b) (x.length + m) =
      x ++ RankedTree.branchPrefix b m := by
  induction m with
  | zero =>
    simpa [List.take_length] using branchPrefix_prependBranch_le x b le_rfl
  | succ m ih =>
    rw [show x.length + (m + 1) = (x.length + m) + 1 by omega,
      RankedTree.branchPrefix_succ, ih, RankedTree.branchPrefix_succ, List.append_assoc]
    have hnot : ¬ (x.length + m < x.length) := by omega
    simp only [prependBranch, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- `maxPrioPath` along a branch segment equals the interval supremum. -/
theorem maxPrioPath_eq_sup_Icc (g : List ℕ → ℕ) (b : ℕ → ℕ)
    {a c : ℕ} (hac : a ≤ c) {w : List ℕ}
    (hw : RankedTree.branchPrefix b c = RankedTree.branchPrefix b a ++ w) :
    maxPrioPath (fun y ↦ g (RankedTree.branchPrefix b a ++ y)) w =
      (Finset.Icc a c).sup (fun r ↦ g (RankedTree.branchPrefix b r)) := by
  have hwlen : w.length = c - a := by
    have hlen := congrArg List.length hw
    simp only [List.length_append, RankedTree.branchPrefix_length] at hlen
    omega
  have htake_eq : ∀ i ≤ w.length,
      RankedTree.branchPrefix b a ++ w.take i = RankedTree.branchPrefix b (a + i) := by
    intro i hi
    have htake := congrArg (fun l ↦ l.take (a + i)) hw
    have hleft :
        (RankedTree.branchPrefix b c).take (a + i) = RankedTree.branchPrefix b (a + i) := by
      apply List.ext_getElem
      · simp [RankedTree.branchPrefix_length]; omega
      · intro j hj1 hj2
        simp [RankedTree.branchPrefix_getElem]
    have hright : (RankedTree.branchPrefix b a ++ w).take (a + i) =
        RankedTree.branchPrefix b a ++ w.take i := by
      rw [List.take_append, RankedTree.branchPrefix_length, List.take_of_length_le
        (by rw [RankedTree.branchPrefix_length]; omega), Nat.add_sub_cancel_left]
    rw [hleft, hright] at htake
    exact htake.symm
  apply le_antisymm
  · unfold maxPrioPath
    refine Finset.sup_le fun i _ ↦ ?_
    have hi : i.1 ≤ w.length := Nat.le_of_lt_succ i.2
    dsimp only
    rw [htake_eq i.1 hi]
    exact Finset.le_sup (f := fun r ↦ g (RankedTree.branchPrefix b r))
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · refine Finset.sup_le fun r hr ↦ ?_
    rcases Finset.mem_Icc.mp hr with ⟨har, hrc⟩
    have hsub : r - a ≤ w.length := by omega
    have hr_eq : a + (r - a) = r := by omega
    rw [← hr_eq, ← htake_eq (r - a) hsub]
    exact le_maxPrioPath (fun y ↦ g (RankedTree.branchPrefix b a ++ y)) w hsub

namespace ParityTreeAutomaton

variable {S : ℕ → Type u}

/-! ### Runs on Terms and Upward-Closed Run Profiles -/

/-- A run of a parity tree automaton `A` on a term `t : Clone S n` with `n` ports: transitions
are valid at every non-port node of `t`, while port leaves carry arbitrary states. -/
structure TermRun (A : ParityTreeAutomaton S) {n : ℕ} (t : Clone S n) : Type u where
  /-- State assigned to each node path. -/
  state : List ℕ → A.State
  /-- Transition validity at every non-port node of `t`. -/
  valid : ∀ (u : List ℕ) (k : ℕ) (σ : S k),
    t.tree.label u = some ⟨k, .sym σ⟩ →
    A.trans σ (state u) (fun i : Fin k ↦ state (u ++ [i.1]))

/-- A term run satisfies the parity condition if every infinite branch of `t` is winning for
Even. -/
def TermRun.IsParity {A : ParityTreeAutomaton S} {n : ℕ} {t : Clone S n}
    (ρ : A.TermRun t) : Prop :=
  ∀ b : ℕ → ℕ, t.tree.IsInfBranch b →
    ParitySeqWins .even (fun m ↦ A.prio (ρ.state (RankedTree.branchPrefix b m)))

/-- Characterization of `TermRun.IsParity`. -/
theorem TermRun.isParity_iff {A : ParityTreeAutomaton S} {n : ℕ} {t : Clone S n}
    (ρ : A.TermRun t) :
    ρ.IsParity ↔
      ∀ b : ℕ → ℕ, t.tree.IsInfBranch b →
        ParitySeqWins .even (fun m ↦ A.prio (ρ.state (RankedTree.branchPrefix b m))) :=
  Iff.rfl

/-- A single profile element at rank `n` for an automaton `A` with priorities `< N`: a root state
`q` together with a set `R` of `(leaf state, path maximum priority, port index)` triples. -/
abbrev Profile (A : ParityTreeAutomaton S) (N n : ℕ) : Type u :=
  A.State × Set (A.State × Fin N × Fin n)

/-- The upward-closed run profile of a term `t : Clone S n`: `(q, R) ∈ termProfile A hN n t` iff
there exists a parity run `ρ` of `A` on `t` starting at `q` whose port-leaf triples lie in `R`. -/
def termProfile (A : ParityTreeAutomaton S) {N : ℕ} (hN : ∀ q : A.State, A.prio q < N)
    (n : ℕ) (t : Clone S n) : Set (Profile A N n) :=
  { p | ∃ ρ : A.TermRun t,
      ρ.state [] = p.1 ∧ ρ.IsParity ∧
      ∀ (u : List ℕ) (i : Fin n),
        t.tree.label u = some ⟨0, .port i⟩ →
        (ρ.state u, ⟨maxPrioPath (fun v ↦ A.prio (ρ.state v)) u,
          maxPrioPath_lt (fun v ↦ hN (ρ.state v)) u⟩, i) ∈ p.2 }

/-- Membership characterization for `termProfile`. -/
theorem mem_termProfile_iff (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (n : ℕ) (t : Clone S n) (q : A.State)
    (R : Set (A.State × Fin N × Fin n)) :
    (q, R) ∈ termProfile A hN n t ↔
      ∃ ρ : A.TermRun t,
        ρ.state [] = q ∧ ρ.IsParity ∧
        ∀ (u : List ℕ) (i : Fin n),
          t.tree.label u = some ⟨0, .port i⟩ →
          (ρ.state u, ⟨maxPrioPath (fun v ↦ A.prio (ρ.state v)) u,
            maxPrioPath_lt (fun v ↦ hN (ρ.state v)) u⟩, i) ∈ R :=
  Iff.rfl

/-- At rank `0`, `(A.init, ∅)` belongs to the profile of a tree `t` iff `A` accepts `t`. -/
theorem init_mem_termProfile_zero_iff (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (t : RankedTree S) :
    (A.init, (∅ : Set (A.State × Fin N × Fin 0))) ∈
        termProfile A hN 0 (rankedTreeEquivCloneZero S t) ↔
      A.Accepts t := by
  rw [mem_termProfile_iff, accepts_iff]
  constructor
  · rintro ⟨ρ, hinit, hpar, _⟩
    refine ⟨{
      state := ρ.state
      valid := fun u k σ hu ↦ by
        apply ρ.valid u k σ
        rw [rankedTreeEquivCloneZero_tree, PreTerm.ofRankedTree_label, hu]
        rfl
    }, hinit, ?_⟩
    rw [Run.isParity_iff]
    intro b hb
    apply hpar b
    rw [RankedTree.isInfBranch_iff] at hb ⊢
    intro m
    rw [rankedTreeEquivCloneZero_tree, RankedTree.isNode_iff_isSome, PreTerm.ofRankedTree_label]
    have hbm := (t.isNode_iff_isSome _).mp (hb m)
    cases h : t.label (RankedTree.branchPrefix b m) with
    | none => simp [h] at hbm
    | some _ => simp
  · rintro ⟨ρ, hinit, hpar⟩
    refine ⟨{
      state := ρ.state
      valid := fun u k σ hu ↦ by
        rw [rankedTreeEquivCloneZero_tree, PreTerm.ofRankedTree_label] at hu
        cases h : t.label u with
        | none => simp [h] at hu
        | some x =>
          rcases x with ⟨k', σ'⟩
          simp only [h, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff] at hu
          rcases hu with ⟨rfl, hσ⟩
          cases hσ
          exact ρ.valid u k' σ' h
    }, hinit, ?_, fun _ i _ ↦ Fin.elim0 i⟩
    rw [TermRun.isParity_iff]
    rw [Run.isParity_iff] at hpar
    intro b hb
    apply hpar b
    rw [RankedTree.isInfBranch_iff] at hb ⊢
    intro m
    have hbm := hb m
    rw [rankedTreeEquivCloneZero_tree, RankedTree.isNode_iff_isSome,
      PreTerm.ofRankedTree_label] at hbm
    rw [RankedTree.isNode_iff_isSome]
    cases h : t.label (RankedTree.branchPrefix b m) with
    | none => simp [h] at hbm
    | some _ => rfl

/-! ### Composition Parity Game for Flattening Profiles -/

/-- Maximum of two bounded priorities in `Fin N`. -/
@[expose]
def finMax {N : ℕ} (a b : Fin N) : Fin N :=
  ⟨max a.1 b.1, max_lt a.2 b.2⟩

/-- Vertices of the composition parity game `compGame`. -/
inductive CompVertex (A : ParityTreeAutomaton S) (N : ℕ) : Type u
  /-- Even's decision vertex at macro-node `v`, current state `q`, cumulative max priority `mCum`,
  and incoming segment max priority `mStep`. -/
  | even (v : List ℕ) (q : A.State) (mCum mStep : Fin N) : CompVertex A N
  /-- Odd's challenge vertex after Even chooses a profile pair `(q, R)` at macro-node `v`. -/
  | odd (v : List ℕ) (q : A.State) (mCum : Fin N) (k : ℕ)
      (R : Set (A.State × Fin N × Fin k)) : CompVertex A N
  /-- Dead-end vertex owned by Odd representing an immediate win for Even at a valid port leaf. -/
  | winEven : CompVertex A N

/-- The composition parity game on a term `T : Clone (fun k ↦ Set (Profile A N k)) n` with
target port-triple set `R_tgt`. -/
@[expose]
def compGame (A : ParityTreeAutomaton S) {N n : ℕ}
    (T : Clone (fun k ↦ Set (Profile A N k)) n)
    (R_tgt : Set (A.State × Fin N × Fin n)) : ParityGame (CompVertex A N) where
  owner
    | .even _ _ _ _ => .even
    | .odd _ _ _ _ _ => .odd
    | .winEven => .odd
  edge u w :=
    match u, w with
    | .even v q mCum _, .odd v' q' mCum' k R =>
        v' = v ∧ q' = q ∧ mCum' = mCum ∧
          ∃ P : Set (Profile A N k), T.tree.label v = some ⟨k, .sym P⟩ ∧ (q, R) ∈ P
    | .even v q mCum _, .winEven =>
        ∃ i : Fin n, T.tree.label v = some ⟨0, .port i⟩ ∧ (q, mCum, i) ∈ R_tgt
    | .odd v _ mCum k R, .even v' q' mCum' mStep' =>
        ∃ j : Fin k, v' = v ++ [j.1] ∧ mCum' = finMax mCum mStep' ∧ (q', mStep', j) ∈ R
    | _, _ => False
  prio
    | .even _ _ _ mStep => mStep.1
    | .odd _ _ _ _ _ => 0
    | .winEven => 0

/-- Acceptance predicate of `compGame` from `(q₀, R_tgt)`: Even has a history-dependent winning
strategy from `.even [] q₀ (prio q₀) (prio q₀)`. -/
def compAccepts (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) {n : ℕ}
    (T : Clone (fun k ↦ Set (Profile A N k)) n) (p : Profile A N n) : Prop :=
  ∃ τ : List (CompVertex A N) → CompVertex A N,
    (compGame A T p.2).IsHistWinningFrom .even τ
      (.even [] p.1 ⟨A.prio p.1, hN p.1⟩ ⟨A.prio p.1, hN p.1⟩)

/-- Characterization of `compAccepts`. -/
theorem compAccepts_iff (A : ParityTreeAutomaton S) {N : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) {n : ℕ}
    (T : Clone (fun k ↦ Set (Profile A N k)) n) (p : Profile A N n) :
    compAccepts A hN T p ↔
      ∃ τ : List (CompVertex A N) → CompVertex A N,
        (compGame A T p.2).IsHistWinningFrom .even τ
          (.even [] p.1 ⟨A.prio p.1, hN p.1⟩ ⟨A.prio p.1, hN p.1⟩) :=
  Iff.rfl

/-! #### Direction `(⇒)`: Run on `Clone.mu n t` yields a winning strategy in `compGame` -/

/-- Exact set of port-leaf triples realized by a run `ρ` of `A` on `Clone.mu n t` shifted to `x`,
inside the copy of `s` at macro-node `v`. -/
private def exactPortSet (A : ParityTreeAutomaton S) {N n : ℕ}
    {t : Clone (Clone S) n} (ρ : A.TermRun (Clone.mu n t)) (x : List ℕ)
    {k : ℕ} (s : Clone S k) : Set (A.State × Fin N × Fin k) :=
  { tr | ∃ w : List ℕ,
      s.tree.label w = some ⟨0, .port tr.2.2⟩ ∧
      ρ.state (x ++ w) = tr.1 ∧
      maxPrioPath (fun y ↦ A.prio (ρ.state (x ++ y))) w = tr.2.1.1 }

/-- Restricting a parity run on `Clone.mu n t` to a macro-node `x` with `flatPos t.tree x = some
(.inside v [])` produces a parity run on the term `s` labeling `v`. -/
private theorem exactPortSet_mem_termProfile (A : ParityTreeAutomaton S) {N n : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) {t : Clone (Clone S) n}
    (ρ : A.TermRun (Clone.mu n t)) (hpar : ρ.IsParity)
    {x v : List ℕ} {k : ℕ} {s : Clone S k}
    (hx : PreTerm.flatPos t.tree x = some (.inside v []))
    (hv : t.tree.label v = some ⟨k, .sym s⟩) :
    (ρ.state x, exactPortSet A (N := N) ρ x s) ∈ termProfile A hN k s := by
  rw [mem_termProfile_iff]
  refine ⟨{
    state := fun w ↦ ρ.state (x ++ w)
    valid := fun w r σ hw ↦ by
      have hpos : PreTerm.flatPos t.tree (x ++ w) = some (.inside v w) := by
        rw [PreTerm.flatPos_append, hx, Option.bind_some]
        simpa using PreTerm.foldlM_flatStep_inside (w := []) hv (by simpa using hw)
      have hlab : (Clone.mu n t).tree.label (x ++ w) = some ⟨r, .sym σ⟩ := by
        rw [Clone.mu_tree, PreTerm.flatten_label, hpos, Option.bind_some,
          PreTerm.flatRead_inside_sym hv hw]
      have hval := ρ.valid (x ++ w) r σ hlab
      simpa [List.append_assoc] using hval
  }, by simp, ?_, ?_⟩
  · rw [TermRun.isParity_iff]
    intro b hb
    have hbr : (Clone.mu n t).tree.IsInfBranch (prependBranch x b) := by
      rw [RankedTree.isInfBranch_iff]
      intro m
      by_cases hle : m ≤ x.length
      · rw [branchPrefix_prependBranch_le x b hle]
        have hxnode : (Clone.mu n t).tree.IsNode x := by
          rw [Clone.mu_tree, PreTerm.flatten_isNode_iff, hx]
          rfl
        have hsplit : x = x.take m ++ x.drop m := (List.take_append_drop m x).symm
        rw [hsplit] at hxnode
        exact RankedTree.isNode_of_append hxnode
      · have hm : m = x.length + (m - x.length) := by omega
        rw [hm, branchPrefix_prependBranch_add]
        let w := RankedTree.branchPrefix b (m - x.length)
        have hwnode : s.tree.IsNode w := (RankedTree.isInfBranch_iff _ _).mp hb (m - x.length)
        have hwchild : s.tree.IsNode (w ++ [b (m - x.length)]) := by
          rw [← RankedTree.branchPrefix_succ]
          exact (RankedTree.isInfBranch_iff _ _).mp hb (m - x.length + 1)
        rcases (s.tree.isNode_iff_exists w).mp hwnode with ⟨r, sym, hw⟩
        cases sym with
        | port j =>
          have hnone := RankedTree.label_append_cons_of_rank_zero hw (b (m - x.length)) []
          exact absurd hwchild (RankedTree.not_isNode_of_label_eq_none hnone)
        | sym σ =>
          have hpos : PreTerm.flatPos t.tree (x ++ w) = some (.inside v w) := by
            rw [PreTerm.flatPos_append, hx, Option.bind_some]
            simpa using PreTerm.foldlM_flatStep_inside (w := []) hv (by simpa using hw)
          rw [Clone.mu_tree, PreTerm.flatten_isNode_iff, hpos]
          rfl
    have hwin := hpar (prependBranch x b) hbr
    rw [paritySeqWins_iff] at hwin ⊢
    rcases hwin with ⟨m, hm, hev⟩
    refine ⟨m, ?_, hev⟩
    have hshift := (maxInfOften_shift_iff
      (fun r ↦ A.prio (ρ.state (RankedTree.branchPrefix (prependBranch x b) r))) x.length m).mpr hm
    convert hshift using 1
    funext r
    rw [Nat.add_comm r x.length, branchPrefix_prependBranch_add]
  · intro w j hw
    exact ⟨w, hw, rfl, rfl⟩

/-- Tracking step along a conforming play in `compGame` from a run `ρ` on `Clone.mu n t`. -/
private noncomputable def compTrackStep' (A : ParityTreeAutomaton S) {N n : ℕ}
    (t : Clone (Clone S) n) (ρ : A.TermRun (Clone.mu n t))
    (x : List ℕ) (ver : CompVertex A N) : List ℕ := by
  classical
  exact match ver with
    | .odd _ _ _ _ _ => x
    | .winEven => x
    | .even v' q' _ mStep' =>
      match PreTerm.flatPos t.tree x with
      | some (.inside v []) =>
        match t.tree.label v with
        | some ⟨k, .sym s⟩ =>
          if h : ∃ (z : List ℕ) (j : Fin k),
              v' = v ++ [j.1] ∧
              s.tree.label z = some ⟨0, .port j⟩ ∧
              ρ.state (x ++ z) = q' ∧
              maxPrioPath (fun y ↦ A.prio (ρ.state (x ++ y))) z = mStep'.1 then
            x ++ Classical.choose h
          else x
        | _ => x
      | _ => x

private theorem compTrackStep'_even_of_exists (A : ParityTreeAutomaton S) {N n : ℕ}
    (t : Clone (Clone S) n) (ρ : A.TermRun (Clone.mu n t))
    {x v v' : List ℕ} {k : ℕ} {s : Clone S k} {q' : A.State} {mCum' mStep' : Fin N}
    (hx : PreTerm.flatPos t.tree x = some (.inside v []))
    (hv : t.tree.label v = some ⟨k, .sym s⟩)
    (hex : ∃ (z : List ℕ) (j : Fin k),
      v' = v ++ [j.1] ∧
      s.tree.label z = some ⟨0, .port j⟩ ∧
      ρ.state (x ++ z) = q' ∧
      maxPrioPath (fun y ↦ A.prio (ρ.state (x ++ y))) z = mStep'.1) :
    ∃ (z : List ℕ) (j : Fin k),
      compTrackStep' A t ρ x (.even v' q' mCum' mStep') = x ++ z ∧
      v' = v ++ [j.1] ∧
      s.tree.label z = some ⟨0, .port j⟩ ∧
      ρ.state (x ++ z) = q' ∧
      maxPrioPath (fun y ↦ A.prio (ρ.state (x ++ y))) z = mStep'.1 := by
  unfold compTrackStep'
  dsimp only
  rw [hx]
  dsimp only
  rw [hv]
  dsimp only
  simp only [hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨j, hv', hz, hq', hm'⟩
  exact ⟨Classical.choose hex, j, rfl, hv', hz, hq', hm'⟩

private noncomputable def compTrackHist (A : ParityTreeAutomaton S) {N n : ℕ}
    (t : Clone (Clone S) n) (ρ : A.TermRun (Clone.mu n t))
    (l : List (CompVertex A N)) : List ℕ :=
  match l with
  | [] => []
  | _ :: tail => tail.foldl (compTrackStep' A t ρ) []

private theorem compTrackHist_append_singleton (A : ParityTreeAutomaton S) {N n : ℕ}
    (t : Clone (Clone S) n) (ρ : A.TermRun (Clone.mu n t))
    (v₀ : CompVertex A N) (xs : List (CompVertex A N)) (y : CompVertex A N) :
    compTrackHist A t ρ ((v₀ :: xs) ++ [y]) =
      compTrackStep' A t ρ (compTrackHist A t ρ (v₀ :: xs)) y := by
  simp [compTrackHist, List.foldl_append]

/-- Direction `(⇒)`: a run on `Clone.mu n t` yields a winning strategy in `compGame`. -/
theorem compAccepts_of_mem_termProfile_mu (A : ParityTreeAutomaton S) {N n : ℕ}
    (hN : ∀ q : A.State, A.prio q < N) (t : Clone (Clone S) n)
    (q₀ : A.State) (R_tgt : Set (A.State × Fin N × Fin n))
    (hmem : (q₀, R_tgt) ∈ termProfile A hN n (Clone.mu n t)) :
    compAccepts A hN (Clone.map (termProfile A hN) n t) (q₀, R_tgt) := by
  classical
  rcases (mem_termProfile_iff A hN n (Clone.mu n t) q₀ R_tgt).mp hmem with
    ⟨ρ, hinit, hpar, hport⟩
  let T := Clone.map (termProfile A hN) n t
  let v₀ : CompVertex A N := .even [] q₀ ⟨A.prio q₀, hN q₀⟩ ⟨A.prio q₀, hN q₀⟩
  let τ : List (CompVertex A N) → CompVertex A N := fun l ↦
    let x := compTrackHist A t ρ l
    match l.getLast? with
    | some (.even v q mCum _) =>
      match t.tree.label v with
      | some ⟨k, .sym s⟩ => .odd v q mCum k (exactPortSet A (N := N) ρ x s)
      | some ⟨0, .port _⟩ => .winEven
      | none => .winEven
    | _ => .winEven
  refine ⟨τ, (ParityGame.isHistWinningFrom_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · -- Legal Even moves on every finite conforming play.
    intro l hne hhead hchain hconf howner
    have hinv : ∀ (m : ℕ) (hm : m < l.length),
        let pre := l.take (m + 1)
        let x := compTrackHist A t ρ pre
        match l[m] with
        | .winEven => True
        | .even v q mCum _ =>
            ρ.state x = q ∧
            mCum.1 = maxPrioPath (fun y ↦ A.prio (ρ.state y)) x ∧
            match t.tree.label v with
            | some ⟨_, .sym _⟩ => PreTerm.flatPos t.tree x = some (.inside v [])
            | some ⟨0, .port i⟩ => PreTerm.flatPos t.tree x = some (.portLeaf v i)
            | none => False
        | .odd v q mCum k R =>
            ρ.state x = q ∧
            mCum.1 = maxPrioPath (fun y ↦ A.prio (ρ.state y)) x ∧
            ∃ s : Clone S k,
              t.tree.label v = some ⟨k, .sym s⟩ ∧
              PreTerm.flatPos t.tree x = some (.inside v []) ∧
              R = exactPortSet A (N := N) ρ x s := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 : l[0] = v₀ := by
          rw [← List.head_eq_getElem_zero hne]
          exact hhead
        have hpre : l.take 1 = [l[0]] := by
          cases l with
          | nil => exact absurd rfl hne
          | cons a as => rfl
        dsimp only
        rw [hpre, h0]
        rcases t.root_label_exists_sym with ⟨k₀, s₀, hs₀⟩
        refine ⟨by simp [compTrackHist, hinit], ?_, ?_⟩
        · simp [compTrackHist, maxPrioPath_nil, hinit]
        · rw [hs₀]
          simp only [compTrackHist, List.foldl_nil, PreTerm.flatPos_nil]
          exact PreTerm.flatInit_of_sym hs₀
      | succ m ih =>
        intro hm
        have hm' : m < l.length := Nat.lt_of_succ_lt hm
        have hih := ih hm'
        have hpre_split : l.take (m + 1 + 1) = l.take (m + 1) ++ [l[m + 1]] :=
          List.take_succ_eq_append_getElem hm
        have hpre_ne : l.take (m + 1) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_take, List.length_nil] at this
          omega
        have htrack : compTrackHist A t ρ (l.take (m + 1 + 1)) =
            compTrackStep' A t ρ (compTrackHist A t ρ (l.take (m + 1))) l[m + 1] := by
          rw [hpre_split]
          cases htk : l.take (m + 1) with
          | nil => exact absurd htk hpre_ne
          | cons a as => rw [compTrackHist_append_singleton]
        have hedge := hchain m hm
        cases hlm : l[m] with
        | winEven =>
          rw [hlm] at hedge
          exact False.elim hedge
        | even v q mCum mStep =>
          rw [hlm] at hih hedge
          rcases hih with ⟨hqx, hmcx, hpos⟩
          have hstep : l[m + 1] = τ (l.take (m + 1)) :=
            hconf m hm (by simp [compGame, hlm])
          have hlast_pre : (l.take (m + 1)).getLast? = some (.even v q mCum mStep) := by
            rw [List.getLast?_eq_some_getLast hpre_ne]
            congr 1
            rw [List.getLast_eq_getElem hpre_ne]
            simp [Nat.min_eq_left (Nat.succ_le_of_lt hm'), hlm]
          cases hv : t.tree.label v with
          | none =>
            rw [hv] at hpos
            exact False.elim hpos
          | some symv =>
            rcases symv with ⟨k, sv⟩
            cases sv with
            | port i =>
              rw [hv] at hpos
              have hτv : τ (l.take (m + 1)) = .winEven := by
                dsimp only [τ]
                rw [hlast_pre]
                dsimp only
                rw [hv]
              dsimp only
              rw [hstep, hτv]
              trivial
            | sym s =>
              rw [hv] at hpos
              have hτv : τ (l.take (m + 1)) =
                  .odd v q mCum k
                    (exactPortSet A (N := N) ρ (compTrackHist A t ρ (l.take (m + 1))) s) := by
                dsimp only [τ]
                rw [hlast_pre]
                dsimp only
                rw [hv]
              dsimp only
              rw [htrack, hstep, hτv]
              dsimp only [compTrackStep']
              exact ⟨hqx, hmcx, s, hv, hpos, rfl⟩
        | odd v q mCum k R =>
          rw [hlm] at hih hedge
          rcases hih with ⟨hqx, hmcx, s, hv, hpos, rfl⟩
          cases hlm1 : l[m + 1] with
          | winEven =>
            rw [hlm1] at hedge
            exact False.elim hedge
          | odd _ _ _ _ _ =>
            rw [hlm1] at hedge
            exact False.elim hedge
          | even v' q' mCum' mStep' =>
            rw [hlm1] at hedge
            rcases hedge with ⟨j, hv', hmCum', hjR⟩
            rcases hjR with ⟨z, hz_port, hqz, hmz⟩
            have hex : ∃ (z' : List ℕ) (j' : Fin k),
                v' = v ++ [j'.1] ∧
                s.tree.label z' = some ⟨0, .port j'⟩ ∧
                ρ.state (compTrackHist A t ρ (l.take (m + 1)) ++ z') = q' ∧
                maxPrioPath (fun y ↦ A.prio (ρ.state (compTrackHist A t ρ (l.take (m + 1)) ++ y)))
                  z' = mStep'.1 :=
              ⟨z, j, hv', hz_port, hqz, hmz⟩
            rcases compTrackStep'_even_of_exists A t ρ hpos hv hex with
              ⟨z₁, j₁, hts, hv'₁, hz₁, hq₁, hm₁⟩
            dsimp only
            rw [htrack, hlm1, hts]
            refine ⟨hq₁, ?_, ?_⟩
            · rw [hmCum']
              change max mCum.1 mStep'.1 = _
              rw [hmcx, ← hm₁, maxPrioPath_append]
            · have hz₁_ne : z₁ ≠ [] := by
                intro hnil
                subst hnil
                exact (PreTerm.rootNotPort_iff s.tree).mp s.root_not_port j₁ hz₁
              have hjump := PreTerm.foldlM_flatStep_to_port (w := []) hv (by simpa using hz₁) hz₁_ne
              have hfp : PreTerm.flatPos t.tree
                  (compTrackHist A t ρ (l.take (m + 1)) ++ z₁) =
                  match t.tree.label (v ++ [j₁.1]) with
                  | some ⟨_, .sym _⟩ => some (.inside (v ++ [j₁.1]) [])
                  | some ⟨0, .port i⟩ => some (.portLeaf (v ++ [j₁.1]) i)
                  | none => none := by
                rw [PreTerm.flatPos_append, hpos, Option.bind_some]
                exact hjump
              rw [hv'₁]
              have hv'node : t.tree.IsNode (v ++ [j₁.1]) :=
                (t.tree.isNode_append_singleton_iff v j₁.1).mpr ⟨k, .sym s, hv, j₁.2⟩
              rcases (t.tree.isNode_iff_exists (v ++ [j₁.1])).mp hv'node with ⟨k', s', hs'⟩
              rw [hs'] at hfp ⊢
              cases s' <;> exact hfp
    -- Apply `hinv` to the last vertex of `l` (which is owned by Even).
    have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
    have hlast_idx : l.length - 1 < l.length := Nat.sub_lt hlen_pos Nat.zero_lt_one
    have hlast_take : l.take (l.length - 1 + 1) = l := by
      rw [Nat.sub_add_cancel hlen_pos, List.take_length]
    have hlast_eq : l[l.length - 1] = l.getLast hne := (List.getLast_eq_getElem hne).symm
    have hinv_last := hinv (l.length - 1) hlast_idx
    rw [hlast_take, hlast_eq] at hinv_last
    cases hlast : l.getLast hne with
    | winEven =>
      rw [hlast] at howner
      simp [compGame] at howner
    | odd _ _ _ _ _ =>
      rw [hlast] at howner
      simp [compGame] at howner
    | even v q mCum mStep =>
      rw [hlast] at hinv_last
      rcases hinv_last with ⟨hqx, hmcx, hpos⟩
      have hgetLast : l.getLast? = some (.even v q mCum mStep) := by
        rw [List.getLast?_eq_some_getLast hne, hlast]
      cases hv : t.tree.label v with
      | none =>
        rw [hv] at hpos
        exact False.elim hpos
      | some symv =>
        rcases symv with ⟨k, sv⟩
        cases sv with
        | port i =>
          rw [hv] at hpos
          have hτval : τ l = .winEven := by
            dsimp only [τ]
            rw [hgetLast]
            dsimp only
            rw [hv]
          rw [hτval]
          refine ⟨i, ?_, ?_⟩
          · rw [Clone.map_tree, PreTerm.map_label, hv]
            simp
          · have hmu_port : (Clone.mu n t).tree.label (compTrackHist A t ρ l) =
                some ⟨0, .port i⟩ := by
              rw [Clone.mu_tree, PreTerm.flatten_label_port_iff]
              exact ⟨v, hpos⟩
            have hmemR := hport (compTrackHist A t ρ l) i hmu_port
            have heq_m : mCum = ⟨maxPrioPath (fun y ↦ A.prio (ρ.state y)) (compTrackHist A t ρ l),
                maxPrioPath_lt (fun y ↦ hN (ρ.state y)) (compTrackHist A t ρ l)⟩ :=
              Fin.ext hmcx
            rwa [hqx, ← heq_m] at hmemR
        | sym s =>
          rw [hv] at hpos
          have hτval : τ l =
              .odd v q mCum k (exactPortSet A (N := N) ρ (compTrackHist A t ρ l) s) := by
            dsimp only [τ]
            rw [hgetLast]
            dsimp only
            rw [hv]
          rw [hτval]
          refine ⟨rfl, rfl, rfl, termProfile A hN k s, ?_, ?_⟩
          · rw [Clone.map_tree, PreTerm.map_label, hv]
            simp
          · rw [← hqx]
            exact exactPortSet_mem_termProfile A hN ρ hpar hpos hv
  · -- Infinite conforming play satisfies Even's parity condition.
    intro f hf0 hedge hconf
    let hist : ℕ → List (CompVertex A N) := fun m ↦ List.ofFn (fun i : Fin (m + 1) ↦ f i.1)
    have hhist_succ : ∀ m, hist (m + 1) = hist m ++ [f (m + 1)] := by
      intro m
      apply List.ext_getElem
      · simp [hist]
      · intro i hi₁ hi₂
        simp only [hist, List.length_ofFn] at hi₁
        by_cases hlt : i < m + 1
        · rw [List.getElem_append_left (by simp [hist, hlt]),
            List.getElem_ofFn, List.getElem_ofFn]
        · have hi_eq : i = m + 1 := by omega
          subst i
          rw [List.getElem_append_right (by simp [hist]), List.getElem_ofFn]
          simp [hist]
    have htrack_succ : ∀ m,
        compTrackHist A t ρ (hist (m + 1)) =
          compTrackStep' A t ρ (compTrackHist A t ρ (hist m)) (f (m + 1)) := by
      intro m
      have hne_h : hist m ≠ [] := by simp [hist]
      cases h : hist m with
      | nil => exact absurd h hne_h
      | cons a as => rw [hhist_succ m, h, compTrackHist_append_singleton]
    have hinv_inf : ∀ m : ℕ,
        let x := compTrackHist A t ρ (hist m)
        match f m with
        | .winEven => False
        | .even v q mCum _ =>
            ρ.state x = q ∧
            mCum.1 = maxPrioPath (fun y ↦ A.prio (ρ.state y)) x ∧
            ∃ (k : ℕ) (s : Clone S k),
              t.tree.label v = some ⟨k, .sym s⟩ ∧
              PreTerm.flatPos t.tree x = some (.inside v [])
        | .odd v q mCum k R =>
            ρ.state x = q ∧
            mCum.1 = maxPrioPath (fun y ↦ A.prio (ρ.state y)) x ∧
            ∃ s : Clone S k,
              t.tree.label v = some ⟨k, .sym s⟩ ∧
              PreTerm.flatPos t.tree x = some (.inside v []) ∧
              R = exactPortSet A (N := N) ρ x s := by
      intro m
      induction m with
      | zero =>
        dsimp only
        rw [hf0]
        rcases t.root_label_exists_sym with ⟨k₀, s₀, hs₀⟩
        refine ⟨by simp [hist, compTrackHist, hinit], ?_, k₀, s₀, hs₀, ?_⟩
        · simp [hist, compTrackHist, maxPrioPath_nil, hinit]
        · simp only [hist, List.ofFn_succ, Fin.val_zero, List.ofFn_zero, compTrackHist,
            List.foldl_nil, PreTerm.flatPos_nil]
          exact PreTerm.flatInit_of_sym hs₀
      | succ m ih =>
        have he := hedge m
        cases hfm : f m with
        | winEven =>
          rw [hfm] at ih
          exact False.elim ih
        | even v q mCum mStep =>
          rw [hfm] at ih he
          rcases ih with ⟨hqx, hmcx, k, s, hv, hpos⟩
          have hstep : f (m + 1) = τ (hist m) := hconf m (by simp [compGame, hfm])
          have hlast_h : (hist m).getLast? = some (.even v q mCum mStep) := by
            have hne_h : hist m ≠ [] := by
              intro hnil
              have := congrArg List.length hnil
              simp [hist] at this
            rw [List.getLast?_eq_some_getLast hne_h]
            congr 1
            rw [List.getLast_eq_getElem hne_h]
            dsimp only [hist]
            rw [List.getElem_ofFn]
            simpa using hfm
          have hτval : τ (hist m) =
              .odd v q mCum k (exactPortSet A (N := N) ρ (compTrackHist A t ρ (hist m)) s) := by
            dsimp only [τ]
            rw [hlast_h]
            dsimp only
            rw [hv]
          dsimp only
          rw [htrack_succ m, hstep, hτval]
          dsimp only [compTrackStep']
          exact ⟨hqx, hmcx, s, hv, hpos, rfl⟩
        | odd v q mCum k R =>
          rw [hfm] at ih he
          rcases ih with ⟨hqx, hmcx, s, hv, hpos, rfl⟩
          cases hfm1 : f (m + 1) with
          | winEven =>
            rw [hfm1] at he
            exact False.elim he
          | odd _ _ _ _ _ =>
            rw [hfm1] at he
            exact False.elim he
          | even v' q' mCum' mStep' =>
            rw [hfm1] at he
            rcases he with ⟨j, hv', hmCum', hjR⟩
            rcases hjR with ⟨z, hz_port, hqz, hmz⟩
            have hex : ∃ (z' : List ℕ) (j' : Fin k),
                v' = v ++ [j'.1] ∧
                s.tree.label z' = some ⟨0, .port j'⟩ ∧
                ρ.state (compTrackHist A t ρ (hist m) ++ z') = q' ∧
                maxPrioPath (fun y ↦ A.prio (ρ.state (compTrackHist A t ρ (hist m) ++ y)))
                  z' = mStep'.1 :=
              ⟨z, j, hv', hz_port, hqz, hmz⟩
            rcases compTrackStep'_even_of_exists A t ρ hpos hv hex with
              ⟨z₁, j₁, hts, hv'₁, hz₁, hq₁, hm₁⟩
            dsimp only
            rw [htrack_succ m, hfm1, hts]
            refine ⟨hq₁, ?_, ?_⟩
            · rw [hmCum']
              change max mCum.1 mStep'.1 = _
              rw [hmcx, ← hm₁, maxPrioPath_append]
            · have hz₁_ne : z₁ ≠ [] := by
                intro hnil
                subst hnil
                exact (PreTerm.rootNotPort_iff s.tree).mp s.root_not_port j₁ hz₁
              have hjump := PreTerm.foldlM_flatStep_to_port (w := []) hv (by simpa using hz₁) hz₁_ne
              have hv'node : t.tree.IsNode (v ++ [j₁.1]) :=
                (t.tree.isNode_append_singleton_iff v j₁.1).mpr ⟨k, .sym s, hv, j₁.2⟩
              rcases (t.tree.isNode_iff_exists (v ++ [j₁.1])).mp hv'node with ⟨k', s', hs'⟩
              cases s' with
              | sym s' =>
                refine ⟨k', s', hv'₁ ▸ hs', ?_⟩
                rw [PreTerm.flatPos_append, hpos, Option.bind_some, hjump, hs', hv'₁]
              | port i =>
                -- Impossible because `f (m + 2)` cannot leave `.winEven`!
                exfalso
                have he1 := hedge (m + 1)
                have hstep2 : f (m + 2) = τ (hist (m + 1)) :=
                  hconf (m + 1) (by simp [compGame, hfm1])
                have hlast_h1 : (hist (m + 1)).getLast? = some (.even v' q' mCum' mStep') := by
                  have hne_h : hist (m + 1) ≠ [] := by
                    intro hnil
                    have := congrArg List.length hnil
                    simp [hist] at this
                  rw [List.getLast?_eq_some_getLast hne_h]
                  congr 1
                  rw [List.getLast_eq_getElem hne_h]
                  dsimp only [hist]
                  rw [List.getElem_ofFn]
                  simpa using hfm1
                have hτ2 : τ (hist (m + 1)) = .winEven := by
                  dsimp only [τ]
                  rw [hlast_h1]
                  dsimp only
                  rw [hv'₁, hs']
                have he2 := hedge (m + 2)
                rw [hstep2, hτ2] at he2
                exact he2
    -- Extract parity alternation and strictly growing macro-node prefixes `x_k`.
    have halt : ∀ r : ℕ,
        (∃ v q mCum mStep, f (2 * r) = .even v q mCum mStep) ∧
        (∃ v q mCum k R, f (2 * r + 1) = .odd v q mCum k R) := by
      intro r
      induction r with
      | zero =>
        have h0 : f 0 = v₀ := hf0
        have he0 := hedge 0
        rw [h0] at he0
        cases h1 : f 1 with
        | even _ _ _ _ => rw [h1] at he0; exact False.elim he0
        | winEven =>
          have he1 := hedge 1
          rw [h1] at he1
          exact False.elim he1
        | odd v q mCum k R =>
          exact ⟨⟨[], q₀, ⟨A.prio q₀, hN q₀⟩, ⟨A.prio q₀, hN q₀⟩, h0⟩,
            ⟨v, q, mCum, k, R, rfl⟩⟩
      | succ r ihr =>
        rcases ihr.2 with ⟨v, q, mCum, k, R, h2r1⟩
        have he1 := hedge (2 * r + 1)
        rw [h2r1] at he1
        cases h2r2 : f (2 * (r + 1)) with
        | odd _ _ _ _ _ =>
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, h2r2] at he1
          exact False.elim he1
        | winEven =>
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, h2r2] at he1
          exact False.elim he1
        | even v' q' mCum' mStep' =>
          have he2 := hedge (2 * (r + 1))
          rw [h2r2] at he2
          cases h2r3 : f (2 * (r + 1) + 1) with
          | even _ _ _ _ =>
            rw [h2r3] at he2
            exact False.elim he2
          | winEven =>
            have he3 := hedge (2 * (r + 1) + 1)
            rw [h2r3] at he3
            exact False.elim he3
          | odd v'' q'' mCum'' k'' R'' =>
            exact ⟨⟨v', q', mCum', mStep', rfl⟩, ⟨v'', q'', mCum'', k'', R'', rfl⟩⟩
    let xSeq : ℕ → List ℕ := fun r ↦ compTrackHist A t ρ (hist (2 * r))
    have hx_step : ∀ r : ℕ,
        ∃ z : List ℕ, z ≠ [] ∧ xSeq (r + 1) = xSeq r ++ z ∧
          (compGame A T R_tgt).prio (f (2 * (r + 1))) =
            maxPrioPath (fun y ↦ A.prio (ρ.state (xSeq r ++ y))) z := by
      intro r
      rcases (halt r).2 with ⟨v, q, mCum, k, R, h2r1⟩
      rcases (halt (r + 1)).1 with ⟨v', q', mCum', mStep', h2r2⟩
      have hmid : compTrackHist A t ρ (hist (2 * r + 1)) = xSeq r := by
        dsimp only [xSeq]
        rw [htrack_succ (2 * r), h2r1]
        rfl
      have hinv1 := hinv_inf (2 * r + 1)
      rw [h2r1, hmid] at hinv1
      rcases hinv1 with ⟨_, _, s, hv, hpos, rfl⟩
      have he := hedge (2 * r + 1)
      rw [h2r1, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, h2r2] at he
      rcases he with ⟨j, hv', _, ⟨z, hz_port, hqz, hmz⟩⟩
      have hex : ∃ (z' : List ℕ) (j' : Fin k),
          v' = v ++ [j'.1] ∧
          s.tree.label z' = some ⟨0, .port j'⟩ ∧
          ρ.state (xSeq r ++ z') = q' ∧
          maxPrioPath (fun y ↦ A.prio (ρ.state (xSeq r ++ y))) z' = mStep'.1 :=
        ⟨z, j, hv', hz_port, hqz, hmz⟩
      rcases compTrackStep'_even_of_exists A t ρ hpos hv hex with
        ⟨z₁, j₁, hts, _, hz₁, _, hm₁⟩
      have hz₁_ne : z₁ ≠ [] := by
        intro hnil
        subst hnil
        exact (PreTerm.rootNotPort_iff s.tree).mp s.root_not_port j₁ hz₁
      have hx_eq : xSeq (r + 1) = xSeq r ++ z₁ := by
        dsimp only [xSeq]
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, htrack_succ (2 * r + 1), hmid,
          show 2 * r + 1 + 1 = 2 * (r + 1) by omega, h2r2, hts]
      refine ⟨z₁, hz₁_ne, hx_eq, ?_⟩
      rw [h2r2]
      exact hm₁.symm
    let idx : ℕ → ℕ := fun r ↦ (xSeq r).length
    have hidx0 : idx 0 = 0 := by simp [idx, xSeq, hist, compTrackHist]
    have hidx_inc : ∀ r, idx r < idx (r + 1) := by
      intro r
      rcases hx_step r with ⟨z, hzne, hxeq, _⟩
      dsimp only [idx]
      rw [hxeq, List.length_append]
      have := List.length_pos_of_ne_nil hzne
      omega
    have hx_prefix : ∀ r₁ r₂, r₁ ≤ r₂ → xSeq r₁ <+: xSeq r₂ := by
      intro r₁ r₂ hle
      induction hle with
      | refl => exact List.prefix_refl _
      | step _ ih =>
        rcases hx_step _ with ⟨z, _, hxeq, _⟩
        exact ih.trans ⟨z, hxeq.symm⟩
    have hdir_exists : ∀ n : ℕ, ∃ r, n < (xSeq r).length := by
      intro n
      refine ⟨n + 1, ?_⟩
      have := strictMono_add_le hidx_inc (n + 1)
      rw [hidx0] at this
      dsimp only [idx] at this
      omega
    let b : ℕ → ℕ := fun n ↦
      let r := Classical.choose (hdir_exists n)
      (xSeq r)[n]'(Classical.choose_spec (hdir_exists n))
    have hb_eq : ∀ (r n : ℕ) (hn : n < (xSeq r).length), b n = (xSeq r)[n]'hn := by
      intro r n hn
      dsimp only [b]
      set r₀ := Classical.choose (hdir_exists n)
      have hr₀ : n < (xSeq r₀).length := Classical.choose_spec (hdir_exists n)
      rcases le_total r₀ r with hle | hle
      · rcases hx_prefix r₀ r hle with ⟨suf, hsuf⟩
        have hget : (xSeq r₀ ++ suf)[n]'(by rw [hsuf]; exact hn) = (xSeq r₀)[n]'hr₀ :=
          List.getElem_append_left hr₀
        simpa [hsuf] using hget.symm
      · rcases hx_prefix r r₀ hle with ⟨suf, hsuf⟩
        have hget : (xSeq r ++ suf)[n]'(by rw [hsuf]; exact hr₀) = (xSeq r)[n]'hn :=
          List.getElem_append_left hn
        simpa [hsuf] using hget
    have hx_eq_pref : ∀ r : ℕ, xSeq r = RankedTree.branchPrefix b (idx r) := by
      intro r
      apply List.ext_getElem
      · simp [idx, RankedTree.branchPrefix_length]
      · intro i hi₁ hi₂
        rw [RankedTree.branchPrefix_getElem]
        exact (hb_eq r i hi₁).symm
    have hbr : (Clone.mu n t).tree.IsInfBranch b := by
      rw [RankedTree.isInfBranch_iff]
      intro m
      rcases hdir_exists m with ⟨r, hr⟩
      have hxnode : (Clone.mu n t).tree.IsNode (xSeq r) := by
        rcases (halt r).1 with ⟨v, q, mCum, mStep, h2r⟩
        have hinvr := hinv_inf (2 * r)
        rw [h2r] at hinvr
        rcases hinvr with ⟨_, _, k, s, hv, hpos⟩
        rw [Clone.mu_tree, PreTerm.flatten_isNode_iff]
        dsimp only [xSeq]
        rw [hpos]
        rfl
      have htake : (xSeq r).take m = RankedTree.branchPrefix b m := by
        apply List.ext_getElem
        · simp [RankedTree.branchPrefix_length]; omega
        · intro i hi₁ hi₂
          rw [List.getElem_take, RankedTree.branchPrefix_getElem]
          have him : i < m := by simpa [RankedTree.branchPrefix_length] using hi₂
          exact (hb_eq r i (by omega)).symm
      have hsplit : xSeq r = RankedTree.branchPrefix b m ++ (xSeq r).drop m := by
        rw [← htake, List.take_append_drop]
      rw [hsplit] at hxnode
      exact RankedTree.isNode_of_append hxnode
    have hwin := hpar b hbr
    rw [paritySeqWins_iff] at hwin ⊢
    rcases hwin with ⟨m, hm, hev⟩
    refine ⟨m, ?_, hev⟩
    have hseg := (maxInfOften_segMax_iff
      (fun r ↦ A.prio (ρ.state (RankedTree.branchPrefix b r))) idx hidx_inc m).mpr hm
    let a : ℕ → ℕ := fun r ↦ (compGame A T R_tgt).prio (f (2 * (r + 1)))
    have ha_eq : a = fun r ↦ (Finset.Icc (idx r) (idx (r + 1))).sup
        (fun j ↦ A.prio (ρ.state (RankedTree.branchPrefix b j))) := by
      funext r
      rcases hx_step r with ⟨z, _, hxeq, hprio⟩
      dsimp only [a]
      rw [hprio, hx_eq_pref r]
      have hxeq' : RankedTree.branchPrefix b (idx (r + 1)) =
          RankedTree.branchPrefix b (idx r) ++ z := by
        rw [← hx_eq_pref (r + 1), ← hx_eq_pref r]
        exact hxeq
      exact maxPrioPath_eq_sup_Icc (fun y ↦ A.prio (ρ.state y)) b
        (Nat.le_of_lt (hidx_inc r)) hxeq'
    have ha_max : MaxInfOften a m := by rwa [ha_eq]
    have hshift_play : MaxInfOften (fun r ↦ (compGame A T R_tgt).prio (f (r + 2))) m := by
      rw [maxInfOften_interleave_zero_iff a (fun r ↦ (compGame A T R_tgt).prio (f (r + 2)))
        (fun k ↦ by
          dsimp only [a]
          have hk : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [hk])
        (fun k ↦ by
          have hk : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
          rw [hk]
          rcases (halt (k + 1)).2 with ⟨v, q, mCum, k', R, hodd⟩
          rw [hodd]
          rfl) m]
      exact ha_max
    exact (maxInfOften_shift_iff (fun r ↦ (compGame A T R_tgt).prio (f r)) 2 m).mp hshift_play


end ParityTreeAutomaton

end Papers.arxiv_1804_06667
