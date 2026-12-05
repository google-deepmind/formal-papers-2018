module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Rudi, Leonard Wossnig, Carlo
   Ciliberto, Andrea Rocchetto, Massimiliano Pontil, Simone Severini, "Approximating Hamiltonian
   dynamics with the Nyström method", arXiv:1804.02484, https://arxiv.org/abs/1804.02484, DOI:
   https://doi.org/10.22331/q-2020-02-20-234. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1804_02484.Defs

/-!
# Section 3: Row-Searchability and Binary-Tree Inverse-CDF Sampling

This module formalizes Section 3 (`sec:sampling`, Definition `cond:row-search`, Eq. `norm_diag`,
Algorithm `alg:sampling`, and Remark 1) of `arXiv:1804.02484`:

* Partition and additivity properties of the binary prefix sets `prefixSet` and marginal weights
  `prefixWeight`.
* Exact inverse-CDF characterization of `binaryTreeSample` on `[0, T)` (`T = ∑ x, w x`), showing
  that for every nonnegative weight function `w : QubitIdx n → ℝ` with `T > 0`, the Lebesgue
  measure of `{q ∈ [0, T) | binaryTreeSample w q = j}` is `ENNReal.ofReal (w j)`. Hence a uniform
  draw `q ∈ [0, T)` outputs index `j` with exact probability `w j / T`, matching both
  `psdDiagSamplePMF` (`w j = H_{j,j}`) and `hermitianRowSamplePMF` (`w j = ‖H_{:,j}‖^2`).
* Exact query complexity: `binaryTreeSample` performs `n` binary-tree branch queries to
  `prefixWeight` (plus one root total query `w(S([]))`, i.e. `n + 1` evaluations total).
* Remark 1 (`invDiagHamiltonian`): the diagonal Hamiltonian `H_{ii} = 1 / (i + 1)` on `2^n`
  basis states is positive definite and has `2^n` nonzero entries (not polynomially sparse).
-/

public section

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_1804_02484

/-! ### Prefix sets, prefix weights, and lexicographic order on `{0, 1}^n` -/

/-- Strict lexicographic order on `n`-bit strings `QubitIdx n = Fin n → Bool` (`false < true`). -/
@[expose] def qubitLexLt {n : ℕ} (x y : QubitIdx n) : Prop :=
  ∃ k : Fin n, (∀ i : Fin n, i < k → x i = y i) ∧ x k = false ∧ y k = true

instance instDecidableQubitLexLt {n : ℕ} (x y : QubitIdx n) : Decidable (qubitLexLt x y) :=
  inferInstanceAs (Decidable (∃ k : Fin n,
    (∀ i : Fin n, i < k → x i = y i) ∧ x k = false ∧ y k = true))

theorem qubitLexLt_irrefl {n : ℕ} (x : QubitIdx n) : ¬ qubitLexLt x x := by
  rintro ⟨k, _, h0, h1⟩
  rw [h0] at h1
  exact Bool.false_ne_true h1

theorem qubitLexLt_trans {n : ℕ} {x y z : QubitIdx n}
    (hxy : qubitLexLt x y) (hyz : qubitLexLt y z) : qubitLexLt x z := by
  rcases hxy with ⟨k₁, h1, hx1, hy1⟩
  rcases hyz with ⟨k₂, h2, hy2, hz2⟩
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · refine ⟨k₁, fun i hi => (h1 i hi).trans (h2 i (hi.trans hlt)), hx1, ?_⟩
    rw [← h2 k₁ hlt, hy1]
  · subst heq
    rw [hy1] at hy2
    exact absurd hy2 Bool.false_ne_true.symm
  · refine ⟨k₂, fun i hi => (h1 i (hi.trans hgt)).trans (h2 i hi), ?_, hz2⟩
    rw [h1 k₂ hgt, hy2]

theorem qubitLexLt_trichotomy {n : ℕ} (x y : QubitIdx n) :
    qubitLexLt x y ∨ x = y ∨ qubitLexLt y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    classical
    let s : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ y i
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let k := s.min' hs
    have hk_mem : k ∈ s := Finset.min'_mem s hs
    have hk_ne : x k ≠ y k := (Finset.mem_filter.mp hk_mem).2
    have hlt : ∀ i : Fin n, i < k → x i = y i := by
      intro i hi
      by_contra hne
      have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact not_le_of_gt hi (Finset.min'_le s i hi_mem)
    cases hx : x k <;> cases hy : y k
    · exact absurd (hx.trans hy.symm) hk_ne
    · exact Or.inl ⟨k, hlt, hx, hy⟩
    · exact Or.inr (Or.inr ⟨k, fun i hi => (hlt i hi).symm, hy, hx⟩)
    · exact absurd (hx.trans hy.symm) hk_ne

/-- Extract the length-`k` prefix of an `n`-bit string `x` (`k ≤ n`). -/
def takePrefix {n k : ℕ} (hk : k ≤ n) (x : QubitIdx n) : Fin k → Bool :=
  fun i => x ⟨i.1, lt_of_lt_of_le i.2 hk⟩

theorem mem_prefixSet_iff {n k : ℕ} (hk : k ≤ n) (L : Fin k → Bool) (x : QubitIdx n) :
    x ∈ prefixSet n hk L ↔ takePrefix hk x = L := by
  rw [mem_prefixSet, funext_iff]
  rfl

theorem prefixSet_zero (n : ℕ) :
    prefixSet n (Nat.zero_le n) Fin.elim0 = Finset.univ := by
  ext x
  simp only [mem_prefixSet, Finset.mem_univ, iff_true]
  intro i
  exact Fin.elim0 i

/-- Prefix weight at depth `0` equals the total weight sum. -/
theorem prefixWeight_zero {n : ℕ} (w : QubitIdx n → ℝ) :
    prefixWeight w (Nat.zero_le n) Fin.elim0 = ∑ x : QubitIdx n, w x := by
  rw [prefixWeight_eq_sum, prefixSet_zero]

/-- Prefix set at full depth `n` is the singleton `{L}`. -/
theorem prefixSet_self {n : ℕ} (L : QubitIdx n) :
    prefixSet n (le_refl n) L = {L} := by
  ext x
  rw [mem_prefixSet_iff, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    exact congrFun h i
  · intro h
    subst h
    funext i
    rfl

/-- Prefix weight at full depth `n` equals `w L`. -/
theorem prefixWeight_self {n : ℕ} (w : QubitIdx n → ℝ) (L : QubitIdx n) :
    prefixWeight w (le_refl n) L = w L := by
  rw [prefixWeight_eq_sum, prefixSet_self, Finset.sum_singleton]

/-- Appending the `k`-th bit of `x` to its `k`-prefix gives its `(k+1)`-prefix. -/
theorem snocBool_takePrefix {n k : ℕ} (hlt : k < n) (x : QubitIdx n) :
    snocBool (takePrefix (le_of_lt hlt) x) (x ⟨k, hlt⟩) = takePrefix hlt x := by
  ext i
  rw [snocBool_apply, Fin.snoc]
  split_ifs with h
  · simp [takePrefix, Fin.castLT]
  · have hi : i.1 = k := by omega
    simp only [takePrefix, cast_eq]
    congr 1
    exact Fin.ext hi.symm

/-- Disjoint union split of a prefix set by the next bit `false`/`true`. -/
theorem prefixSet_split {n k : ℕ} (hlt : k < n) (L : Fin k → Bool) :
    prefixSet n (le_of_lt hlt) L =
      prefixSet n hlt (snocBool L false) ∪ prefixSet n hlt (snocBool L true) := by
  ext x
  simp only [Finset.mem_union, mem_prefixSet_iff]
  constructor
  · intro h
    cases hx : x ⟨k, hlt⟩
    · left
      rw [← h, ← hx]
      exact (snocBool_takePrefix hlt x).symm
    · right
      rw [← h, ← hx]
      exact (snocBool_takePrefix hlt x).symm
  · rintro (h | h) <;>
    · ext i
      have hi := congrFun h i.castSucc
      rw [snocBool_castSucc] at hi
      exact hi

theorem prefixSet_disjoint {n k : ℕ} (hlt : k < n) (L : Fin k → Bool) :
    Disjoint (prefixSet n hlt (snocBool L false)) (prefixSet n hlt (snocBool L true)) := by
  rw [Finset.disjoint_left]
  intro x h0 h1
  rw [mem_prefixSet_iff] at h0 h1
  have h0k := congrFun h0 (Fin.last k)
  have h1k := congrFun h1 (Fin.last k)
  rw [snocBool_last] at h0k h1k
  rw [h0k] at h1k
  exact Bool.false_ne_true h1k

theorem prefixWeight_split {n k : ℕ} (w : QubitIdx n → ℝ) (hlt : k < n) (L : Fin k → Bool) :
    prefixWeight w (le_of_lt hlt) L =
      prefixWeight w hlt (snocBool L false) + prefixWeight w hlt (snocBool L true) := by
  rw [prefixWeight_eq_sum, prefixWeight_eq_sum, prefixWeight_eq_sum,
    prefixSet_split hlt L, Finset.sum_union (prefixSet_disjoint hlt L)]

theorem prefixWeight_nonneg {n k : ℕ} {w : QubitIdx n → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hk : k ≤ n) (L : Fin k → Bool) :
    0 ≤ prefixWeight w hk L := by
  rw [prefixWeight_eq_sum]
  exact Finset.sum_nonneg fun x _ => hw x

/-- Cumulative weight strictly preceding `x` in lexicographic order on `{0, 1}^n`. -/
def cumWeight {n : ℕ} (w : QubitIdx n → ℝ) (x : QubitIdx n) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => qubitLexLt y x), w y

/-- Local cumulative weight strictly preceding `x` within its length-`k` prefix block. -/
private def localCumWeight {n k : ℕ} (w : QubitIdx n → ℝ) (hk : k ≤ n) (x : QubitIdx n) : ℝ :=
  ∑ y ∈ (prefixSet n hk (takePrefix hk x)).filter (fun y => qubitLexLt y x), w y

private theorem localCumWeight_zero {n : ℕ} (w : QubitIdx n → ℝ) (x : QubitIdx n) :
    localCumWeight w (Nat.zero_le n) x = cumWeight w x := by
  unfold localCumWeight cumWeight
  have hL : takePrefix (Nat.zero_le n) x = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [hL, prefixSet_zero]

private theorem localCumWeight_add_le_prefixWeight {n k : ℕ} {w : QubitIdx n → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hk : k ≤ n) (x : QubitIdx n) :
    localCumWeight w hk x + w x ≤ prefixWeight w hk (takePrefix hk x) := by
  unfold localCumWeight
  rw [prefixWeight_eq_sum]
  let S := prefixSet n hk (takePrefix hk x)
  have hxS : x ∈ S := (mem_prefixSet_iff hk _ x).mpr rfl
  have hx_not_lt : x ∉ S.filter (fun y => qubitLexLt y x) := by
    simp [qubitLexLt_irrefl]
  have hsub : insert x (S.filter (fun y => qubitLexLt y x)) ⊆ S := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hxS
    · exact (Finset.mem_filter.mp hy').1
  have hsum : ∑ y ∈ insert x (S.filter (fun y => qubitLexLt y x)), w y =
      w x + ∑ y ∈ S.filter (fun y => qubitLexLt y x), w y :=
    Finset.sum_insert hx_not_lt
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hw y)]

private theorem localCumWeight_step_false {n k : ℕ} (w : QubitIdx n → ℝ) (hlt : k < n)
    (x : QubitIdx n) (hx : x ⟨k, hlt⟩ = false) :
    localCumWeight w (le_of_lt hlt) x = localCumWeight w hlt x := by
  unfold localCumWeight
  congr 1
  ext y
  simp only [Finset.mem_filter, mem_prefixSet_iff]
  constructor
  · rintro ⟨hyL, hlt_yx⟩
    refine ⟨?_, hlt_yx⟩
    have hyk : y ⟨k, hlt⟩ = false := by
      rcases hlt_yx with ⟨m, hm, hym, hxm⟩
      rcases lt_trichotomy m ⟨k, hlt⟩ with hm_lt | hm_eq | hm_gt
      · have hagree := congrFun hyL ⟨m.1, hm_lt⟩
        simp only [takePrefix] at hagree
        rw [hagree, hxm] at hym
        exact absurd hym Bool.false_ne_true.symm
      · subst hm_eq
        exact hym
      · exact (hm ⟨k, hlt⟩ hm_gt).trans hx
    rw [← snocBool_takePrefix hlt x, hx, ← snocBool_takePrefix hlt y, hyk, hyL]
  · rintro ⟨hyL, hlt_yx⟩
    refine ⟨?_, hlt_yx⟩
    ext i
    have hi := congrFun hyL i.castSucc
    exact hi

private theorem localCumWeight_step_true {n k : ℕ} (w : QubitIdx n → ℝ) (hlt : k < n)
    (x : QubitIdx n) (hx : x ⟨k, hlt⟩ = true) :
    localCumWeight w (le_of_lt hlt) x =
      prefixWeight w hlt (snocBool (takePrefix (le_of_lt hlt) x) false) +
        localCumWeight w hlt x := by
  unfold localCumWeight
  rw [prefixWeight_eq_sum]
  let L := takePrefix (le_of_lt hlt) x
  have hS0 : (prefixSet n hlt (snocBool L false)).filter (fun y => qubitLexLt y x) =
      prefixSet n hlt (snocBool L false) := by
    rw [Finset.filter_eq_self]
    intro y hy
    rw [mem_prefixSet_iff] at hy
    refine ⟨⟨k, hlt⟩, ?_, ?_, hx⟩
    · intro i hi
      have h1 := congrFun hy (Fin.castSucc ⟨i.1, hi⟩)
      rw [snocBool_castSucc] at h1
      exact h1
    · have h2 := congrFun hy (Fin.last k)
      rw [snocBool_last] at h2
      exact h2
  have hR_eq : snocBool L true = takePrefix hlt x := by
    rw [← hx]
    exact snocBool_takePrefix hlt x
  rw [prefixSet_split hlt L, Finset.filter_union,
    Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (prefixSet_disjoint hlt L)), hS0, hR_eq]

private theorem binaryTreeLoop_eq_of_mem_localIco {n : ℕ} {w : QubitIdx n → ℝ}
    (hw : ∀ y, 0 ≤ w y) (x : QubitIdx n) :
    ∀ (k : ℕ) (hk : k ≤ n) (q : ℝ),
      localCumWeight w hk x ≤ q → q < localCumWeight w hk x + w x →
      binaryTreeLoop w k hk (takePrefix hk x) q = x := by
  intro k hk q hlo hhi
  induction hn : n - k generalizing k q with
  | zero =>
    have hkeq : k = n := by omega
    subst hkeq
    rw [binaryTreeLoop_of_eq]
    rfl
  | succ d ih =>
    have hlt : k < n := by omega
    rw [binaryTreeLoop_of_lt w hlt]
    set leftW := prefixWeight w hlt (snocBool (takePrefix (le_of_lt hlt) x) false)
    cases hx : x ⟨k, hlt⟩
    · have hleft_eq : snocBool (takePrefix (le_of_lt hlt) x) false = takePrefix hlt x := by
        rw [← hx]; exact snocBool_takePrefix hlt x
      have hlocal := localCumWeight_step_false w hlt x hx
      have hbound : localCumWeight w hlt x + w x ≤ leftW := by
        simpa [leftW, hleft_eq] using localCumWeight_add_le_prefixWeight hw hlt x
      have hq_lt : q < leftW := by linarith
      dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hq_lt h]
      have hlo' : localCumWeight w hlt x ≤ q := by linarith
      have hhi' : q < localCumWeight w hlt x + w x := by linarith
      have hsub_d : n - (k + 1) = d := by omega
      simpa only [hleft_eq] using ih (k + 1) hlt q hlo' hhi' hsub_d
    · have hright_eq : snocBool (takePrefix (le_of_lt hlt) x) true = takePrefix hlt x := by
        rw [← hx]; exact snocBool_takePrefix hlt x
      have hlocal := localCumWeight_step_true w hlt x hx
      have hnn : 0 ≤ localCumWeight w hlt x := Finset.sum_nonneg fun y _ => hw y
      have hq_ge : leftW ≤ q := by linarith
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hq_ge)]
      have hlo' : localCumWeight w hlt x ≤ q - leftW := by linarith
      have hhi' : q - leftW < localCumWeight w hlt x + w x := by linarith
      have hsub_d : n - (k + 1) = d := by omega
      simpa only [hright_eq] using ih (k + 1) hlt (q - leftW) hlo' hhi' hsub_d

/-- Every threshold `q ∈ [cumWeight w x, cumWeight w x + w x)` maps to `x` under
`binaryTreeSample` (`main.tex`, Algorithm `alg:sampling`, line 392). -/
theorem binaryTreeSample_eq_of_mem_Ico {n : ℕ} {w : QubitIdx n → ℝ}
    (hw : ∀ y, 0 ≤ w y) (x : QubitIdx n) {q : ℝ}
    (hlo : cumWeight w x ≤ q) (hhi : q < cumWeight w x + w x) :
    binaryTreeSample w q = x := by
  rw [binaryTreeSample_eq]
  have hL : takePrefix (Nat.zero_le n) x = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [← hL]
  refine binaryTreeLoop_eq_of_mem_localIco hw x 0 (Nat.zero_le n) q ?_ ?_
  · rwa [localCumWeight_zero]
  · rwa [localCumWeight_zero]

theorem cumWeight_nonneg {n : ℕ} {w : QubitIdx n → ℝ} (hw : ∀ y, 0 ≤ w y) (x : QubitIdx n) :
    0 ≤ cumWeight w x :=
  Finset.sum_nonneg fun y _ => hw y

theorem cumWeight_add_le_total {n : ℕ} {w : QubitIdx n → ℝ} (hw : ∀ y, 0 ≤ w y)
    (x : QubitIdx n) :
    cumWeight w x + w x ≤ ∑ y : QubitIdx n, w y := by
  have h := localCumWeight_add_le_prefixWeight hw (Nat.zero_le n) x
  have hL : takePrefix (Nat.zero_le n) x = Fin.elim0 := funext fun i => Fin.elim0 i
  rwa [localCumWeight_zero, hL, prefixWeight_zero] at h

theorem cumWeight_add_le_of_qubitLexLt {n : ℕ} {w : QubitIdx n → ℝ} (hw : ∀ y, 0 ≤ w y)
    {x y : QubitIdx n} (hxy : qubitLexLt x y) :
    cumWeight w x + w x ≤ cumWeight w y := by
  unfold cumWeight
  have hx_mem : x ∈ Finset.univ.filter (fun z => qubitLexLt z y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
  have hx_not_mem : x ∉ Finset.univ.filter (fun z => qubitLexLt z x) := by
    simp [qubitLexLt_irrefl]
  have hsub : insert x (Finset.univ.filter (fun z => qubitLexLt z x)) ⊆
      Finset.univ.filter (fun z => qubitLexLt z y) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx_mem
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, qubitLexLt_trans (Finset.mem_filter.mp hz').2 hxy⟩
  have hsum : ∑ z ∈ insert x (Finset.univ.filter (fun z => qubitLexLt z x)), w z =
      w x + ∑ z ∈ Finset.univ.filter (fun z => qubitLexLt z x), w z :=
    Finset.sum_insert hx_not_mem
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z)]

/-- Every `q ∈ [0, ∑ y, w y)` falls into the unique half-open interval
`[cumWeight w x, cumWeight w x + w x)` of some `x : QubitIdx n`. -/
theorem exists_mem_Ico_cumWeight {n : ℕ} {w : QubitIdx n → ℝ}
    {q : ℝ} (hq0 : 0 ≤ q) (hqT : q < ∑ y : QubitIdx n, w y) :
    ∃ x : QubitIdx n, cumWeight w x ≤ q ∧ q < cumWeight w x + w x := by
  let S : Finset (QubitIdx n) := Finset.univ.filter fun x => cumWeight w x ≤ q
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0 : cumWeight w (fun _ => false) = 0 := by
      unfold cumWeight
      have hemp : (Finset.univ : Finset (QubitIdx n)).filter
          (fun y => qubitLexLt y (fun _ => false)) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨k, _, _, htrue⟩
        exact Bool.false_ne_true htrue
      rw [hemp, Finset.sum_empty]
    linarith
  have hex_max : ∃ x ∈ S, ∀ y ∈ S, ¬ qubitLexLt x y := by
    suffices ∀ m : ℕ, ∀ x ∈ S, (S.filter fun y => qubitLexLt x y).card ≤ m →
        ∃ z ∈ S, ∀ y ∈ S, ¬ qubitLexLt z y by
      obtain ⟨x₀, hx₀⟩ := hS_ne
      exact this S.card x₀ hx₀ (Finset.card_filter_le _ _)
    intro m
    induction m with
    | zero =>
      intro x hx hcard
      refine ⟨x, hx, fun y hy hlt => ?_⟩
      have hpos : 0 < (S.filter fun y => qubitLexLt x y).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩⟩
      omega
    | succ k ih =>
      intro x hx hcard
      by_cases hmax : ∀ y ∈ S, ¬ qubitLexLt x y
      · exact ⟨x, hx, hmax⟩
      · push Not at hmax
        obtain ⟨y, hyS, hxy⟩ := hmax
        have hsub : S.filter (fun z => qubitLexLt y z) ⊂ S.filter (fun z => qubitLexLt x z) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hxy⟩, by simp [qubitLexLt_irrefl]⟩
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzS, hyz⟩
            exact Finset.mem_filter.mpr ⟨hzS, qubitLexLt_trans hxy hyz⟩
        have hlt_card : (S.filter fun z => qubitLexLt y z).card ≤ k := by
          have := Finset.card_lt_card hsub
          omega
        exact ih y hyS hlt_card
  obtain ⟨x, hxS, hx_max⟩ := hex_max
  refine ⟨x, (Finset.mem_filter.mp hxS).2, ?_⟩
  by_contra hnot
  push Not at hnot
  have hge_all : ∀ y : QubitIdx n, qubitLexLt x y → q < cumWeight w y := by
    intro y hxy
    by_contra hle
    push Not at hle
    exact hx_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle⟩) hxy
  let T : Finset (QubitIdx n) := Finset.univ.filter fun y => qubitLexLt x y
  by_cases hT : T.Nonempty
  · have hex_min : ∃ y ∈ T, ∀ z ∈ T, ¬ qubitLexLt z y := by
      suffices ∀ m : ℕ, ∀ y ∈ T, (T.filter fun z => qubitLexLt z y).card ≤ m →
          ∃ u ∈ T, ∀ z ∈ T, ¬ qubitLexLt z u by
        obtain ⟨y₀, hy₀⟩ := hT
        exact this T.card y₀ hy₀ (Finset.card_filter_le _ _)
      intro m
      induction m with
      | zero =>
        intro y hy hcard
        refine ⟨y, hy, fun z hz hlt => ?_⟩
        have hpos : 0 < (T.filter fun z => qubitLexLt z y).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hlt⟩⟩
        omega
      | succ k ih =>
        intro y hy hcard
        by_cases hmin : ∀ z ∈ T, ¬ qubitLexLt z y
        · exact ⟨y, hy, hmin⟩
        · push Not at hmin
          obtain ⟨z, hzT, hzy⟩ := hmin
          have hsub : T.filter (fun u => qubitLexLt u z) ⊂
              T.filter (fun u => qubitLexLt u y) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨z, Finset.mem_filter.mpr ⟨hzT, hzy⟩, by simp [qubitLexLt_irrefl]⟩
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huT, huz⟩
              exact Finset.mem_filter.mpr ⟨huT, qubitLexLt_trans huz hzy⟩
          have hlt_card : (T.filter fun u => qubitLexLt u z).card ≤ k := by
            have := Finset.card_lt_card hsub
            omega
          exact ih z hzT hlt_card
    obtain ⟨y, hyT, hy_min⟩ := hex_min
    have hxy : qubitLexLt x y := (Finset.mem_filter.mp hyT).2
    have hset : Finset.univ.filter (fun z => qubitLexLt z y) =
        insert x (Finset.univ.filter fun z => qubitLexLt z x) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hzy
        rcases qubitLexLt_trichotomy z x with hzx | rfl | hxz
        · exact Or.inr hzx
        · exact Or.inl rfl
        · exfalso
          exact hy_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz⟩) hzy
      · rintro (rfl | hzx)
        · exact hxy
        · exact qubitLexLt_trans hzx hxy
    have hcum_y : cumWeight w y = cumWeight w x + w x := by
      unfold cumWeight
      rw [hset, Finset.sum_insert (by simp [qubitLexLt_irrefl])]
      ring
    have hlt_y := hge_all y hxy
    linarith
  · have hset : insert x (Finset.univ.filter fun z => qubitLexLt z x) = Finset.univ := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases qubitLexLt_trichotomy z x with hzx | rfl | hxz
      · exact Or.inr hzx
      · exact Or.inl rfl
      · exfalso
        exact hT ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz⟩⟩
    have htot : cumWeight w x + w x = ∑ z : QubitIdx n, w z := by
      unfold cumWeight
      conv_rhs => rw [← hset, Finset.sum_insert (by simp [qubitLexLt_irrefl])]
      ring
    linarith

/-- Exact fiber characterization of `binaryTreeSample` on `[0, ∑ y, w y)`:
`{q ∈ [0, T) | binaryTreeSample w q = x} = [cumWeight w x, cumWeight w x + w x)`. -/
theorem binaryTreeSample_fiber_eq_Ico {n : ℕ} {w : QubitIdx n → ℝ} (hw : ∀ y, 0 ≤ w y)
    (x : QubitIdx n) :
    {q ∈ Set.Ico (0 : ℝ) (∑ y : QubitIdx n, w y) | binaryTreeSample w q = x} =
      Set.Ico (cumWeight w x) (cumWeight w x + w x) := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · rintro ⟨⟨hq0, hqT⟩, hsample⟩
    obtain ⟨y, hylo, hyhi⟩ := exists_mem_Ico_cumWeight hq0 hqT
    have hy_eq : binaryTreeSample w q = y := binaryTreeSample_eq_of_mem_Ico hw y hylo hyhi
    have hxy : y = x := hy_eq.symm.trans hsample
    subst hxy
    exact ⟨hylo, hyhi⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨(cumWeight_nonneg hw x).trans hlo,
      lt_of_lt_of_le hhi (cumWeight_add_le_total hw x)⟩,
      binaryTreeSample_eq_of_mem_Ico hw x hlo hhi⟩

/-- **Correctness of Algorithm 1 (`alg:sampling`, `main.tex`, Section 3, lines 390–394)**:
For any nonnegative weight function `w : QubitIdx n → ℝ` with total weight `T = ∑ y, w y`,
the Lebesgue measure of thresholds `q ∈ [0, T)` yielding index `x` under `binaryTreeSample`
equals `w x`. -/
theorem volume_binaryTreeSample_eq {n : ℕ} {w : QubitIdx n → ℝ} (hw : ∀ y, 0 ≤ w y)
    (x : QubitIdx n) :
    volume {q ∈ Set.Ico (0 : ℝ) (∑ y : QubitIdx n, w y) | binaryTreeSample w q = x} =
      ENNReal.ofReal (w x) := by
  rw [binaryTreeSample_fiber_eq_Ico hw x, Real.volume_Ico]
  simp

/-- Normalized probability corollary for Algorithm 1 (`alg:sampling`): a uniform draw on `[0, T)`
induces the exact probability `w x / T`. -/
theorem prob_binaryTreeSample_eq {n : ℕ} {w : QubitIdx n → ℝ} (hw : ∀ y, 0 ≤ w y)
    (x : QubitIdx n) :
    (volume {q ∈ Set.Ico (0 : ℝ) (∑ y : QubitIdx n, w y) | binaryTreeSample w q = x}).toReal /
        (∑ y : QubitIdx n, w y) =
      w x / (∑ y : QubitIdx n, w y) := by
  rw [volume_binaryTreeSample_eq hw x, ENNReal.toReal_ofReal (hw x)]

/-- Specialization of Algorithm 1 to PSD diagonal weights `w(i) = H_{i,i}`, matching
`psdDiagSamplePMF` (`main.tex`, Definition `cond:row-search`, Eq. `eq:probabilities`). -/
theorem prob_binaryTreeSample_psd {n : ℕ} {H : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hH : H.PosSemidef) (hTr : 0 < H.trace.re) (x : QubitIdx n) :
    (volume {q ∈ Set.Ico (0 : ℝ) H.trace.re |
        binaryTreeSample (fun i => (H i i).re) q = x}).toReal / H.trace.re =
      (psdDiagSamplePMF H hH hTr x).toReal := by
  have hsum : ∑ y : QubitIdx n, (H y y).re = H.trace.re := by
    simp [Matrix.trace, Matrix.diag]
  rw [psdDiagSamplePMF_apply_toReal, ← hsum]
  exact prob_binaryTreeSample_eq (fun y => posSemidef_diag_re_nonneg hH y) x

/-- Specialization of Algorithm 1 to Hermitian column-norm weights `w(i) = ‖H_{:,i}‖^2`,
matching `hermitianRowSamplePMF` (`main.tex`, Definition `cond:row-search`, Section 5). -/
theorem prob_binaryTreeSample_hermitian {n : ℕ} {H : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hH : H ≠ 0) (x : QubitIdx n) :
    (volume {q ∈ Set.Ico (0 : ℝ) (frobeniusNormSq H) |
        binaryTreeSample (colNormSq H) q = x}).toReal / frobeniusNormSq H =
      (hermitianRowSamplePMF H hH x).toReal := by
  have hsum : ∑ y : QubitIdx n, colNormSq H y = frobeniusNormSq H := sum_colNormSq H
  rw [hermitianRowSamplePMF_apply_toReal, ← hsum]
  exact prob_binaryTreeSample_eq (colNormSq_nonneg H) x

/-! ### Query count and Remark 1 (row-searchability vs. sparsity) -/

/-- Number of `prefixWeight` oracle evaluations performed by `binaryTreeLoop` from depth `k` to
depth `n` (one query `w(S([L, 0]))` at each of the `n - k` bit positions). -/
def binaryTreeLoopQueries (n k : ℕ) : ℕ :=
  n - k

/-- Total `prefixWeight` oracle queries of Algorithm 1: `1` root query `w(S([]))` plus `n`
binary-tree descent queries (`main.tex`, Section 3, line 393: `O(n Q(n))`). -/
def binaryTreeTotalQueries (n : ℕ) : ℕ :=
  1 + binaryTreeLoopQueries n 0

/-- Exact query count of Algorithm 1 is `n + 1`. -/
theorem binaryTreeTotalQueries_eq (n : ℕ) : binaryTreeTotalQueries n = n + 1 := by
  unfold binaryTreeTotalQueries binaryTreeLoopQueries
  omega

/-- Big-endian binary integer value of an `n`-bit string `x : QubitIdx n`. -/
def qubitToNat {n : ℕ} (x : QubitIdx n) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.1) else 0

/-- Diagonal Hamiltonian `H_{i,i} = 1 / (i + 1)` from Remark 1 (`main.tex`, Section 3, line 396),
illustrating a non-polynomially-sparse Hamiltonian with `2^n` nonzero entries. -/
noncomputable def invDiagHamiltonian (n : ℕ) : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
  diagonal fun x => (((qubitToNat x + 1 : ℕ) : ℝ)⁻¹ : ℂ)

/-- The Remark 1 diagonal Hamiltonian `H_{i,i} = 1 / (i + 1)` is positive definite. -/
theorem invDiagHamiltonian_posDef (n : ℕ) : (invDiagHamiltonian n).PosDef := by
  unfold invDiagHamiltonian
  rw [Matrix.posDef_diagonal_iff]
  intro x
  have hpos : (0 : ℝ) < ((qubitToNat x + 1 : ℕ) : ℝ)⁻¹ := by positivity
  exact_mod_cast hpos

/-- **Remark 1 (`main.tex`, Section 3, line 396)**: `invDiagHamiltonian n` has `2^n` nonzero
entries (exponentially many in `n`, hence not polynomially sparse). -/
theorem invDiagHamiltonian_nnz_eq (n : ℕ) :
    (Finset.univ.filter fun p : QubitIdx n × QubitIdx n =>
      invDiagHamiltonian n p.1 p.2 ≠ 0).card = 2 ^ n := by
  have hset : (Finset.univ.filter fun p : QubitIdx n × QubitIdx n =>
      invDiagHamiltonian n p.1 p.2 ≠ 0) =
      Finset.univ.image (fun x : QubitIdx n => (x, x)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hne
      by_cases hij : i = j
      · exact ⟨i, rfl, hij⟩
      · exfalso
        exact hne (by simp [invDiagHamiltonian, Matrix.diagonal_apply_ne _ hij])
    · rintro ⟨x, rfl, rfl⟩
      simp only [invDiagHamiltonian, Matrix.diagonal_apply_eq, ne_eq, Complex.ofReal_eq_zero,
        inv_eq_zero, Nat.cast_eq_zero]
      omega
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_univ, card_qubitIdx]

end Papers.arxiv_1804_02484
