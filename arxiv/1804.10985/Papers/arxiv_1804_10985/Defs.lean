module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for VASS Termination Complexity

Formalizes Section 2 (`sec-prelim`, `def-VASS`, `def-VASS-compl`) and the linear-map /
quasi-ranking-function definitions of Section 4 (`sec-poly`) from `arXiv:1804.10985`:
*Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS*.

## Main definitions

* `Papers.arxiv_1804_10985.Transition`, `Papers.arxiv_1804_10985.VASS`: `d`-dimensional
  vector addition systems with states (`def-VASS`), update matrix `U`, oriented incidence matrix
  `F`, and maximum update magnitude `maxUpdate`.
* `Papers.arxiv_1804_10985.VPath`: finite paths, cycles, simple cycles, path effects, increment
  set `Inc`, cones, cone dimension, and open/closed half-spaces.
* `Papers.arxiv_1804_10985.VASS.StronglyConnected`, `Papers.arxiv_1804_10985.VASS.IsSCC`:
  sub-VASSs, strong connectivity, and strongly connected components (SCCs).
* `Papers.arxiv_1804_10985.VASS.IsValidComp`, `Papers.arxiv_1804_10985.VASS.pathLen`,
  `Papers.arxiv_1804_10985.VASS.termComplexity`, `Papers.arxiv_1804_10985.VASS.IsTerminating`:
  configurations, zero-avoiding computations, and termination complexity (`def-VASS-compl`).
* `Papers.arxiv_1804_10985.IsBigO`, `Papers.arxiv_1804_10985.IsOmega`,
  `Papers.arxiv_1804_10985.IsTheta`, `Papers.arxiv_1804_10985.IsBigOENat`,
  `Papers.arxiv_1804_10985.IsOmegaENat`: asymptotic bounds on `ℕ → ℕ∞`.
* `Papers.arxiv_1804_10985.LinearMapVASS`: linear maps, ranked/neutral transitions,
  quasi-ranking functions (QRFs), ranking functions (RFs), and positive QRFs.
-/

public section

namespace Papers.arxiv_1804_10985

open Finset Matrix

/-! ### Half-spaces and Cones -/

/-- The open half-space `ℋ_n = {x ∈ ℝ^d | x · n < 0}` determined by normal `n`. -/
@[expose] def openHalfSpace {d : ℕ} (n : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | x ⬝ᵥ n < 0}

/-- The closed half-space `ℋ̂_n = {x ∈ ℝ^d | x · n ≤ 0}` determined by normal `n`. -/
@[expose] def closedHalfSpace {d : ℕ} (n : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | x ⬝ᵥ n ≤ 0}

/-- The conic hull `cone(U)` of all finite nonnegative real linear combinations of vectors in
`U`. -/
@[expose] def cone {d : ℕ} (U : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {v | ∃ (s : Finset (Fin d → ℝ)) (c : (Fin d → ℝ) → ℝ),
    (∀ u ∈ s, u ∈ U) ∧ (∀ u ∈ s, 0 ≤ c u) ∧ v = ∑ u ∈ s, c u • u}

/-- The dimension `dim(C)` of a set/cone `C ⊆ ℝ^d` as the dimension of its linear span. -/
@[expose] noncomputable def coneDim {d : ℕ} (C : Set (Fin d → ℝ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ C)

theorem zero_mem_cone {d : ℕ} (U : Set (Fin d → ℝ)) : (0 : Fin d → ℝ) ∈ cone U :=
  ⟨∅, fun _ => 0, by simp, by simp, by simp⟩

theorem subset_cone {d : ℕ} (U : Set (Fin d → ℝ)) : U ⊆ cone U := by
  intro u hu
  classical
  refine ⟨{u}, fun _ => 1, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_singleton.mp hx]
    exact hu
  · intro _ _
    norm_num
  · simp

theorem cone_mono {d : ℕ} {U V : Set (Fin d → ℝ)} (h : U ⊆ V) : cone U ⊆ cone V := by
  rintro v ⟨s, c, hs, hc, rfl⟩
  exact ⟨s, c, fun u hu => h (hs u hu), hc, rfl⟩

theorem add_mem_cone {d : ℕ} {U : Set (Fin d → ℝ)} {x y : Fin d → ℝ}
    (hx : x ∈ cone U) (hy : y ∈ cone U) : x + y ∈ cone U := by
  classical
  rcases hx with ⟨s₁, c₁, hs₁, hc₁, rfl⟩
  rcases hy with ⟨s₂, c₂, hs₂, hc₂, rfl⟩
  refine ⟨s₁ ∪ s₂, fun u => (if u ∈ s₁ then c₁ u else 0) + (if u ∈ s₂ then c₂ u else 0),
    ?_, ?_, ?_⟩
  · intro u hu
    rcases mem_union.mp hu with h₁ | h₂
    · exact hs₁ u h₁
    · exact hs₂ u h₂
  · intro u _
    have h1 : 0 ≤ if u ∈ s₁ then c₁ u else 0 := by
      split_ifs with h
      · exact hc₁ u h
      · exact le_rfl
    have h2 : 0 ≤ if u ∈ s₂ then c₂ u else 0 := by
      split_ifs with h
      · exact hc₂ u h
      · exact le_rfl
    exact add_nonneg h1 h2
  · simp_rw [add_smul, sum_add_distrib]
    congr 1
    · rw [← sum_subset subset_union_left]
      · refine sum_congr rfl fun u hu => ?_
        simp [hu]
      · intro u _ hu
        simp [hu]
    · rw [← sum_subset subset_union_right]
      · refine sum_congr rfl fun u hu => ?_
        simp [hu]
      · intro u _ hu
        simp [hu]

theorem smul_mem_cone {d : ℕ} {U : Set (Fin d → ℝ)} {a : ℝ} (ha : 0 ≤ a) {x : Fin d → ℝ}
    (hx : x ∈ cone U) : a • x ∈ cone U := by
  rcases hx with ⟨s, c, hs, hc, rfl⟩
  refine ⟨s, fun u => a * c u, hs, fun u hu => mul_nonneg ha (hc u hu), ?_⟩
  rw [smul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [smul_smul]

theorem sum_mem_cone {d : ℕ} {ι : Type*} {U : Set (Fin d → ℝ)} (s : Finset ι)
    {f : ι → Fin d → ℝ} (hf : ∀ i ∈ s, f i ∈ cone U) : (∑ i ∈ s, f i) ∈ cone U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_cone U
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact add_mem_cone (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem span_cone_eq_span {d : ℕ} (U : Set (Fin d → ℝ)) :
    Submodule.span ℝ (cone U) = Submodule.span ℝ U := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨s, c, hs, _, rfl⟩
    exact Submodule.sum_mem _ fun u hu =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hs u hu))
  · exact Submodule.span_mono (subset_cone U)

theorem coneDim_cone_eq {d : ℕ} (U : Set (Fin d → ℝ)) : coneDim (cone U) = coneDim U := by
  rw [coneDim, coneDim, span_cone_eq_span]

theorem coneDim_le_dim {d : ℕ} (C : Set (Fin d → ℝ)) : coneDim C ≤ d := by
  have h := Submodule.finrank_le (Submodule.span ℝ C)
  simpa [coneDim] using h

/-! ### Asymptotics on `ℕ → ℕ∞` -/

/-- Big-O asymptotic bound `g(n) ∈ O(f(n))` for `g : ℕ → ℕ∞` and `f : ℕ → ℕ`. -/
@[expose] def IsBigO (g : ℕ → ℕ∞) (f : ℕ → ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ k : ℕ, g n = k ∧ (k : ℝ) ≤ a * (f n : ℝ)

/-- Big-Omega asymptotic bound `g(n) ∈ Ω(f(n))` for `g : ℕ → ℕ∞` and `f : ℕ → ℕ`.
Note that `g n = ⊤` satisfies any lower bound. -/
@[expose] def IsOmega (g : ℕ → ℕ∞) (f : ℕ → ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, g n = k → b * (f n : ℝ) ≤ (k : ℝ)

/-- Big-Theta asymptotic bound `g(n) ∈ Θ(f(n))`. -/
@[expose] def IsTheta (g : ℕ → ℕ∞) (f : ℕ → ℕ) : Prop :=
  IsBigO g f ∧ IsOmega g f

/-- Big-O asymptotic bound `g(n) ∈ O(f(n))` when both `g` and `f` take values in `ℕ∞`. -/
@[expose] def IsBigOENat (g f : ℕ → ℕ∞) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, f n = k →
    ∃ m : ℕ, g n = m ∧ (m : ℝ) ≤ a * (k : ℝ)

/-- Big-Omega asymptotic bound `g(n) ∈ Ω(f(n))` when both `g` and `f` take values in `ℕ∞`. -/
@[expose] def IsOmegaENat (g f : ℕ → ℕ∞) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, g n = m →
    ∃ k : ℕ, f n = k ∧ b * (k : ℝ) ≤ (m : ℝ)

theorem isBigO_iff_isBigOENat {g : ℕ → ℕ∞} {f : ℕ → ℕ} :
    IsBigO g f ↔ IsBigOENat g (fun n => (f n : ℕ∞)) := by
  constructor
  · rintro ⟨a, ha, N, h⟩
    refine ⟨a, ha, N, fun n hn k hk => ?_⟩
    have hkf : f n = k := Nat.cast_injective hk
    subst hkf
    exact h n hn
  · rintro ⟨a, ha, N, h⟩
    exact ⟨a, ha, N, fun n hn => h n hn (f n) rfl⟩

theorem isOmega_iff_isOmegaENat {g : ℕ → ℕ∞} {f : ℕ → ℕ} :
    IsOmega g f ↔ IsOmegaENat g (fun n => (f n : ℕ∞)) := by
  constructor
  · rintro ⟨b, hb, N, h⟩
    exact ⟨b, hb, N, fun n hn m hm => ⟨f n, rfl, h n hn m hm⟩⟩
  · rintro ⟨b, hb, N, h⟩
    refine ⟨b, hb, N, fun n hn m hm => ?_⟩
    rcases h n hn m hm with ⟨k, hk, hle⟩
    have hkf : f n = k := Nat.cast_injective hk
    rwa [hkf]

/-! ### VASS Syntax, Matrices, and Paths -/

/-- A VASS transition `(src, update, dst)` in dimension `d` over state type `Q`. -/
@[ext]
structure Transition (d : ℕ) (Q : Type*) where
  /-- Source control state. -/
  src : Q
  /-- Integer counter update vector `u ∈ ℤ^d`. -/
  update : Fin d → ℤ
  /-- Target control state. -/
  dst : Q
  deriving DecidableEq

/-- A `d`-dimensional vector addition system with states (VASS) (`def-VASS` in `main.tex:523-530`):
a finite nonempty set of control states `states` and a finite set of transitions `transitions`
such that every state has at least one outgoing transition. -/
@[ext]
structure VASS (d : ℕ) (Q : Type*) where
  /-- Finite set of control states `Q`. -/
  states : Finset Q
  /-- The state set is nonempty (`Q ≠ ∅`). -/
  states_nonempty : states.Nonempty
  /-- Finite set of transitions `T ⊆ Q × ℤ^d × Q`. -/
  transitions : Finset (Transition d Q)
  /-- Every transition starts in `states`. -/
  src_mem : ∀ t ∈ transitions, t.src ∈ states
  /-- Every transition ends in `states`. -/
  dst_mem : ∀ t ∈ transitions, t.dst ∈ states
  /-- Every state has at least one outgoing transition. -/
  out_exists : ∀ q ∈ states, ∃ t ∈ transitions, t.src = q

namespace VASS

variable {d : ℕ} {Q : Type*}

/-- Every VASS has at least one transition. -/
theorem transitions_nonempty (A : VASS d Q) : A.transitions.Nonempty := by
  obtain ⟨q, hq⟩ := A.states_nonempty
  obtain ⟨t, ht, _⟩ := A.out_exists q hq
  exact ⟨t, ht⟩

/-- Maximum absolute value of any counter update component (`max_A`, `main.tex:532`). -/
@[expose] def maxUpdate (A : VASS d Q) : ℕ :=
  A.transitions.sup fun t => Finset.univ.sup fun i => (t.update i).natAbs

/-- Characterization of `VASS.maxUpdate` as a nested `Finset.sup`. -/
theorem maxUpdate_eq_sup (A : VASS d Q) :
    A.maxUpdate = A.transitions.sup fun t => Finset.univ.sup fun i => (t.update i).natAbs := rfl

theorem natAbs_update_le_maxUpdate (A : VASS d Q) {t : Transition d Q} (ht : t ∈ A.transitions)
    (i : Fin d) : (t.update i).natAbs ≤ A.maxUpdate :=
  le_trans (Finset.le_sup (f := fun j => (t.update j).natAbs) (Finset.mem_univ i))
    (Finset.le_sup (f := fun t' => Finset.univ.sup fun j => (t'.update j).natAbs) ht)

theorem neg_maxUpdate_le_update (A : VASS d Q) {t : Transition d Q} (ht : t ∈ A.transitions)
    (i : Fin d) : -(A.maxUpdate : ℤ) ≤ t.update i := by
  have h : (t.update i).natAbs ≤ A.maxUpdate := A.natAbs_update_le_maxUpdate ht i
  have habs : |t.update i| ≤ (A.maxUpdate : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  linarith [neg_abs_le (t.update i)]

theorem update_le_maxUpdate (A : VASS d Q) {t : Transition d Q} (ht : t ∈ A.transitions)
    (i : Fin d) : t.update i ≤ (A.maxUpdate : ℤ) := by
  have h : (t.update i).natAbs ≤ A.maxUpdate := A.natAbs_update_le_maxUpdate ht i
  have habs : |t.update i| ≤ (A.maxUpdate : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  exact (le_abs_self _).trans habs

/-- The update matrix `U ∈ ℤ^{d × T}` (`main.tex:535-537`), with `U(i, t) = t.update i`. -/
@[expose] def updateMatrix (A : VASS d Q) : Matrix (Fin d) A.transitions ℤ :=
  Matrix.of fun i t => t.1.update i

/-- The oriented incidence matrix `F ∈ ℤ^{Q × T}` (`main.tex:538-544`), with
`F(p, t) = 1` if `t = (p, u, q)` with `p ≠ q`, `-1` if `t = (q, u, p)` with `p ≠ q`,
and `0` otherwise. -/
@[expose] def incidenceMatrix [DecidableEq Q] (A : VASS d Q) :
    Matrix A.states A.transitions ℤ :=
  Matrix.of fun p t =>
    (if t.1.src = p.1 then (1 : ℤ) else 0) - (if t.1.dst = p.1 then (1 : ℤ) else 0)

theorem incidenceMatrix_apply_src_ne_dst [DecidableEq Q] (A : VASS d Q) (p : A.states)
    (t : A.transitions) :
    A.incidenceMatrix p t =
      (if t.1.src = p.1 then (1 : ℤ) else 0) - (if t.1.dst = p.1 then (1 : ℤ) else 0) := rfl

theorem vecMul_incidenceMatrix [DecidableEq Q] {R : Type*} [CommRing R] (A : VASS d Q)
    (w : A.states → R) (t : A.transitions) :
    (w ᵥ* A.incidenceMatrix.map (Int.cast : ℤ → R)) t =
      w ⟨t.1.src, A.src_mem t.1 t.2⟩ - w ⟨t.1.dst, A.dst_mem t.1 t.2⟩ := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, incidenceMatrix, Matrix.of_apply]
  have hsplit : ∀ p : A.states,
      w p * (((if t.1.src = p.1 then (1 : ℤ) else 0) -
        (if t.1.dst = p.1 then (1 : ℤ) else 0) : ℤ) : R) =
      (if t.1.src = p.1 then w p else 0) - (if t.1.dst = p.1 then w p else 0) := by
    intro p
    split_ifs <;> simp
  simp_rw [hsplit, sum_sub_distrib]
  have h1 : ∑ p : A.states, (if t.1.src = p.1 then w p else 0) =
      w ⟨t.1.src, A.src_mem t.1 t.2⟩ := by
    rw [Finset.sum_eq_single ⟨t.1.src, A.src_mem t.1 t.2⟩]
    · simp
    · intro b _ hb
      have hne : t.1.src ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∑ p : A.states, (if t.1.dst = p.1 then w p else 0) =
      w ⟨t.1.dst, A.dst_mem t.1 t.2⟩ := by
    rw [Finset.sum_eq_single ⟨t.1.dst, A.dst_mem t.1 t.2⟩]
    · simp
    · intro b _ hb
      have hne : t.1.dst ≠ b.1 := fun h => hb (Subtype.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

theorem mulVec_incidenceMatrix [DecidableEq Q] {R : Type*} [CommRing R] (A : VASS d Q)
    (μ : A.transitions → R) (p : A.states) :
    (A.incidenceMatrix.map (Int.cast : ℤ → R) *ᵥ μ) p =
      (∑ t : A.transitions, if t.1.src = p.1 then μ t else 0) -
        ∑ t : A.transitions, if t.1.dst = p.1 then μ t else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, incidenceMatrix, Matrix.of_apply]
  have hsplit : ∀ t : A.transitions,
      (((if t.1.src = p.1 then (1 : ℤ) else 0) -
        (if t.1.dst = p.1 then (1 : ℤ) else 0) : ℤ) : R) * μ t =
      (if t.1.src = p.1 then μ t else 0) - (if t.1.dst = p.1 then μ t else 0) := by
    intro t
    split_ifs <;> simp
  simp_rw [hsplit, sum_sub_distrib]

theorem sum_mulVec_incidenceMatrix [DecidableEq Q] {R : Type*} [CommRing R] (A : VASS d Q)
    (μ : A.transitions → R) :
    ∑ p : A.states, (A.incidenceMatrix.map (Int.cast : ℤ → R) *ᵥ μ) p = 0 := by
  have h : (fun _ : A.states => (1 : R)) ⬝ᵥ
      (A.incidenceMatrix.map (Int.cast : ℤ → R) *ᵥ μ) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have h0 : (fun _ : A.states => (1 : R)) ᵥ*
        A.incidenceMatrix.map (Int.cast : ℤ → R) = 0 := by
      funext t
      rw [A.vecMul_incidenceMatrix]
      simp
    rw [h0, zero_dotProduct]
  simpa [dotProduct] using h

end VASS

/-! ### Paths, Cycles, and Increments -/

/-- Predicate asserting that a list of transitions forms a chained walk starting at `q`. -/
@[expose] def IsChainFrom {d : ℕ} {Q : Type*} : Q → List (Transition d Q) → Prop
  | _, [] => True
  | q, t :: ts => t.src = q ∧ IsChainFrom t.dst ts

/-- Endpoint of a list of transitions starting from `q`. -/
@[expose] def chainEnd {d : ℕ} {Q : Type*} : Q → List (Transition d Q) → Q
  | q, [] => q
  | _, t :: ts => chainEnd t.dst ts

/-- Endpoint of an empty transition chain. -/
theorem chainEnd_nil {d : ℕ} {Q : Type*} (q : Q) :
    chainEnd q ([] : List (Transition d Q)) = q := rfl

/-- Endpoint of a non-empty transition chain `t :: ts`. -/
theorem chainEnd_cons {d : ℕ} {Q : Type*} (q : Q) (t : Transition d Q)
    (ts : List (Transition d Q)) : chainEnd q (t :: ts) = chainEnd t.dst ts := rfl

theorem isChainFrom_append {d : ℕ} {Q : Type*} {q : Q} {l₁ l₂ : List (Transition d Q)} :
    IsChainFrom q (l₁ ++ l₂) ↔ IsChainFrom q l₁ ∧ IsChainFrom (chainEnd q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => simp [IsChainFrom, chainEnd]
  | cons t ts ih =>
    simp only [List.cons_append, IsChainFrom, chainEnd, ih, and_assoc]

theorem chainEnd_append {d : ℕ} {Q : Type*} (q : Q) (l₁ l₂ : List (Transition d Q)) :
    chainEnd q (l₁ ++ l₂) = chainEnd (chainEnd q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => rfl
  | cons t ts ih => exact ih t.dst

theorem isChainFrom_take {d : ℕ} {Q : Type*} {q : Q} {l : List (Transition d Q)} (k : ℕ)
    (h : IsChainFrom q l) : IsChainFrom q (l.take k) := by
  have hsp : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  rw [hsp, isChainFrom_append] at h
  exact h.1

theorem isChainFrom_drop {d : ℕ} {Q : Type*} {q : Q} {l : List (Transition d Q)} (k : ℕ)
    (h : IsChainFrom q l) : IsChainFrom (chainEnd q (l.take k)) (l.drop k) := by
  have hsp : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  rw [hsp, isChainFrom_append] at h
  exact h.2

/-- A finite path in a VASS `A` (allowing length `0` for empty remainders and concatenations;
cycles require length `≥ 1`). -/
@[ext]
structure VPath {d : ℕ} {Q : Type*} (A : VASS d Q) where
  /-- Starting control state. -/
  start : Q
  /-- The starting state belongs to `A.states`. -/
  start_mem : start ∈ A.states
  /-- Sequence of transitions traversed by the path. -/
  edges : List (Transition d Q)
  /-- Every edge belongs to `A.transitions`. -/
  edges_mem : ∀ t ∈ edges, t ∈ A.transitions
  /-- Transitions form a consecutive chain starting at `start`. -/
  chain : IsChainFrom start edges

namespace VPath

variable {d : ℕ} {Q : Type*} {A : VASS d Q}

/-- Ending control state of a path. -/
@[expose] def endState (π : VPath A) : Q :=
  chainEnd π.start π.edges

/-- Characterization of `VPath.endState` via `chainEnd`. -/
theorem endState_eq_chainEnd (π : VPath A) : π.endState = chainEnd π.start π.edges := rfl

theorem endState_mem (π : VPath A) : π.endState ∈ A.states := by
  rcases π with ⟨q, hq, l, hl, hc⟩
  simp only [endState]
  induction l generalizing q with
  | nil => exact hq
  | cons t ts ih =>
    exact ih t.dst (A.dst_mem t (hl t List.mem_cons_self))
      (fun t' ht' => hl t' (List.mem_cons_of_mem t ht')) hc.2

/-- Length of a path (number of transitions). -/
@[expose] def length (π : VPath A) : ℕ :=
  π.edges.length

/-- Characterization of `VPath.length` as edge-list length. -/
theorem length_eq_edges_length (π : VPath A) : π.length = π.edges.length := rfl

/-- Total counter effect `eff(π) = u₁ + ⋯ + uₙ ∈ ℤ^d` of a path. -/
@[expose] def effect (π : VPath A) : Fin d → ℤ :=
  fun i => (π.edges.map fun t => t.update i).sum

/-- Coordinate formula for `VPath.effect`. -/
theorem effect_eq_sum (π : VPath A) (i : Fin d) :
    π.effect i = (π.edges.map fun t => t.update i).sum := rfl

/-- Empty (zero-length) path at a state `q ∈ A.states`. -/
@[expose] def nil (A : VASS d Q) (q : Q) (hq : q ∈ A.states) : VPath A where
  start := q
  start_mem := hq
  edges := []
  edges_mem := by simp
  chain := trivial

@[simp]
theorem nil_start (A : VASS d Q) (q : Q) (hq : q ∈ A.states) : (nil A q hq).start = q := rfl

/-- Edge list of the empty path `VPath.nil`. -/
theorem nil_edges (A : VASS d Q) (q : Q) (hq : q ∈ A.states) : (nil A q hq).edges = [] := rfl

@[simp]
theorem nil_endState (A : VASS d Q) (q : Q) (hq : q ∈ A.states) : (nil A q hq).endState = q := rfl

@[simp]
theorem nil_length (A : VASS d Q) (q : Q) (hq : q ∈ A.states) : (nil A q hq).length = 0 := rfl

@[simp]
theorem nil_effect (A : VASS d Q) (q : Q) (hq : q ∈ A.states) : (nil A q hq).effect = 0 := by
  funext i
  simp [nil, effect]

/-- Single-edge path for a transition `t ∈ A.transitions`. -/
@[expose] def single (A : VASS d Q) (t : Transition d Q) (ht : t ∈ A.transitions) : VPath A where
  start := t.src
  start_mem := A.src_mem t ht
  edges := [t]
  edges_mem := by
    intro t' ht'
    rw [List.mem_singleton.mp ht']
    exact ht
  chain := ⟨rfl, trivial⟩

@[simp]
theorem single_start (A : VASS d Q) (t : Transition d Q) (ht : t ∈ A.transitions) :
    (single A t ht).start = t.src := rfl

/-- Edge list of a single-edge path `VPath.single`. -/
theorem single_edges (A : VASS d Q) (t : Transition d Q) (ht : t ∈ A.transitions) :
    (single A t ht).edges = [t] := rfl

@[simp]
theorem single_endState (A : VASS d Q) (t : Transition d Q) (ht : t ∈ A.transitions) :
    (single A t ht).endState = t.dst := rfl

@[simp]
theorem single_length (A : VASS d Q) (t : Transition d Q) (ht : t ∈ A.transitions) :
    (single A t ht).length = 1 := rfl

@[simp]
theorem single_effect (A : VASS d Q) (t : Transition d Q) (ht : t ∈ A.transitions) :
    (single A t ht).effect = t.update := by
  funext i
  simp [single, effect]

/-- Concatenation `α ⊙ β` of two compatible paths. -/
@[expose] def append (α β : VPath A) (h : α.endState = β.start) : VPath A where
  start := α.start
  start_mem := α.start_mem
  edges := α.edges ++ β.edges
  edges_mem := by
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact α.edges_mem t h1
    · exact β.edges_mem t h2
  chain := isChainFrom_append.mpr ⟨α.chain, by
    change IsChainFrom α.endState β.edges
    rw [h]
    exact β.chain⟩

@[simp]
theorem append_start (α β : VPath A) (h : α.endState = β.start) :
    (α.append β h).start = α.start := rfl

@[simp]
theorem append_endState (α β : VPath A) (h : α.endState = β.start) :
    (α.append β h).endState = β.endState := by
  simp only [append, endState, chainEnd_append]
  change chainEnd α.endState β.edges = chainEnd β.start β.edges
  rw [h]

@[simp]
theorem append_length (α β : VPath A) (h : α.endState = β.start) :
    (α.append β h).length = α.length + β.length := by
  simp [append, length]

@[simp]
theorem append_effect (α β : VPath A) (h : α.endState = β.start) :
    (α.append β h).effect = α.effect + β.effect := by
  funext i
  simp [append, effect, List.map_append, List.sum_append]

/-- Edge list of concatenated paths. -/
theorem append_edges (α β : VPath A) (h : α.endState = β.start) :
    (α.append β h).edges = α.edges ++ β.edges := rfl

/-- Prefix of a path of length `min k π.length`. -/
@[expose] def take (π : VPath A) (k : ℕ) : VPath A where
  start := π.start
  start_mem := π.start_mem
  edges := π.edges.take k
  edges_mem := fun t ht => π.edges_mem t (List.mem_of_mem_take ht)
  chain := isChainFrom_take k π.chain

/-- Starting state of a path prefix. -/
theorem take_start (π : VPath A) (k : ℕ) : (π.take k).start = π.start := rfl

/-- Edge list of a path prefix. -/
theorem take_edges (π : VPath A) (k : ℕ) : (π.take k).edges = π.edges.take k := rfl

/-- Length of a path prefix. -/
theorem take_length (π : VPath A) (k : ℕ) : (π.take k).length = min k π.length :=
  List.length_take

/-- Taking the full length of a path returns the path itself. -/
theorem take_length_self (π : VPath A) : π.take π.length = π :=
  VPath.ext rfl List.take_length

/-- Suffix of a path obtained by dropping the first `k` edges. -/
@[expose] def drop (π : VPath A) (k : ℕ) : VPath A where
  start := (π.take k).endState
  start_mem := (π.take k).endState_mem
  edges := π.edges.drop k
  edges_mem := fun t ht => π.edges_mem t (List.mem_of_mem_drop ht)
  chain := isChainFrom_drop k π.chain

/-- Starting state of a path suffix. -/
theorem drop_start (π : VPath A) (k : ℕ) : (π.drop k).start = (π.take k).endState := rfl

/-- Edge list of a path suffix. -/
theorem drop_edges (π : VPath A) (k : ℕ) : (π.drop k).edges = π.edges.drop k := rfl

/-- Length of a path suffix. -/
theorem drop_length (π : VPath A) (k : ℕ) : (π.drop k).length = π.length - k :=
  List.length_drop

theorem take_append_drop (π : VPath A) (k : ℕ) :
    (π.take k).append (π.drop k) rfl = π :=
  VPath.ext rfl (List.take_append_drop k π.edges)

/-- Lift a path from a sub-VASS `A'` into a super-VASS `A`. -/
@[expose] def mapSub {A' A : VASS d Q} (hQ : A'.states ⊆ A.states)
    (hT : A'.transitions ⊆ A.transitions) (π : VPath A') : VPath A where
  start := π.start
  start_mem := hQ π.start_mem
  edges := π.edges
  edges_mem := fun t ht => hT (π.edges_mem t ht)
  chain := π.chain

@[simp]
theorem mapSub_start {A' A : VASS d Q} (hQ : A'.states ⊆ A.states)
    (hT : A'.transitions ⊆ A.transitions) (π : VPath A') :
    (π.mapSub hQ hT).start = π.start := rfl

@[simp]
theorem mapSub_endState {A' A : VASS d Q} (hQ : A'.states ⊆ A.states)
    (hT : A'.transitions ⊆ A.transitions) (π : VPath A') :
    (π.mapSub hQ hT).endState = π.endState := rfl

@[simp]
theorem mapSub_length {A' A : VASS d Q} (hQ : A'.states ⊆ A.states)
    (hT : A'.transitions ⊆ A.transitions) (π : VPath A') :
    (π.mapSub hQ hT).length = π.length := rfl

@[simp]
theorem mapSub_effect {A' A : VASS d Q} (hQ : A'.states ⊆ A.states)
    (hT : A'.transitions ⊆ A.transitions) (π : VPath A') :
    (π.mapSub hQ hT).effect = π.effect := rfl

/-- A path is a cycle if it has positive length and starts and ends at the same state. -/
@[expose] def IsCycle (π : VPath A) : Prop :=
  1 ≤ π.length ∧ π.endState = π.start

/-- A cycle is simple if the visited initial states `p₀, …, p_{n-1}` are pairwise distinct
(`main.tex:571-572, 588`). -/
@[expose] def IsSimpleCycle (π : VPath A) : Prop :=
  π.IsCycle ∧ (π.edges.map Transition.src).Nodup

theorem IsSimpleCycle.length_le_card {π : VPath A} (h : π.IsSimpleCycle) :
    π.length ≤ A.states.card := by
  classical
  have hsub : (π.edges.map Transition.src).toFinset ⊆ A.states := by
    intro q hq
    rw [List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨t, ht, rfl⟩
    exact A.src_mem t (π.edges_mem t ht)
  have hcard : (π.edges.map Transition.src).length = (π.edges.map Transition.src).toFinset.card :=
    (List.toFinset_card_of_nodup h.2).symm
  calc π.length = (π.edges.map Transition.src).length := by simp [length]
    _ = (π.edges.map Transition.src).toFinset.card := hcard
    _ ≤ A.states.card := Finset.card_le_card hsub

private lemma isChainFrom_replicate_flatten {q : Q} {l : List (Transition d Q)}
    (hc : IsChainFrom q l) (he : chainEnd q l = q) (k : ℕ) :
    IsChainFrom q (List.replicate k l).flatten ∧
      chainEnd q (List.replicate k l).flatten = q := by
  induction k with
  | zero => simp [IsChainFrom, chainEnd]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, isChainFrom_append, chainEnd_append]
    rw [he]
    exact ⟨⟨hc, ih.1⟩, ih.2⟩

/-- Repeat a cycle `k` times (`k = 0` yields the empty path at `π.start`). -/
def repeatCycle (π : VPath A) (hcyc : π.IsCycle) (k : ℕ) : VPath A where
  start := π.start
  start_mem := π.start_mem
  edges := (List.replicate k π.edges).flatten
  edges_mem := by
    intro t ht
    rw [List.mem_flatten] at ht
    rcases ht with ⟨l, hl, htl⟩
    rw [(List.mem_replicate.mp hl).2] at htl
    exact π.edges_mem t htl
  chain := (isChainFrom_replicate_flatten π.chain hcyc.2 k).1

theorem repeatCycle_start (π : VPath A) (hcyc : π.IsCycle) (k : ℕ) :
    (π.repeatCycle hcyc k).start = π.start := by rfl

theorem repeatCycle_endState (π : VPath A) (hcyc : π.IsCycle) (k : ℕ) :
    (π.repeatCycle hcyc k).endState = π.start :=
  (isChainFrom_replicate_flatten π.chain hcyc.2 k).2

theorem repeatCycle_length (π : VPath A) (hcyc : π.IsCycle) (k : ℕ) :
    (π.repeatCycle hcyc k).length = k * π.length := by
  simp [repeatCycle, length]

theorem repeatCycle_effect (π : VPath A) (hcyc : π.IsCycle) (k : ℕ) :
    (π.repeatCycle hcyc k).effect = fun i => (k : ℤ) * π.effect i := by
  funext i
  simp only [repeatCycle, effect]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih,
      Nat.cast_add, Nat.cast_one]
    ring

theorem repeatCycle_zero (π : VPath A) (hcyc : π.IsCycle) :
    π.repeatCycle hcyc 0 = VPath.nil A π.start π.start_mem :=
  VPath.ext rfl rfl

theorem repeatCycle_succ (π : VPath A) (hcyc : π.IsCycle) (k : ℕ) :
    π.repeatCycle hcyc (k + 1) =
      π.append (π.repeatCycle hcyc k) (hcyc.2.trans (π.repeatCycle_start hcyc k).symm) :=
  VPath.ext rfl (by simp [repeatCycle, append, List.replicate_succ])

/-- Every component of `π.effect` is bounded in absolute value by `π.length * A.maxUpdate`. -/
theorem abs_effect_le (π : VPath A) (i : Fin d) :
    |π.effect i| ≤ (π.length : ℤ) * (A.maxUpdate : ℤ) := by
  rcases π with ⟨q, hq, l, hl, hc⟩
  simp only [effect, length]
  clear hc
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ht : |t.update i| ≤ (A.maxUpdate : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast A.natAbs_update_le_maxUpdate (hl t List.mem_cons_self) i
    have hts := ih (fun t' ht' => hl t' (List.mem_cons_of_mem t ht'))
    calc |t.update i + (ts.map fun x => x.update i).sum|
        ≤ |t.update i| + |(ts.map fun x => x.update i).sum| := abs_add_le _ _
      _ ≤ (A.maxUpdate : ℤ) + (ts.length : ℤ) * (A.maxUpdate : ℤ) := add_le_add ht hts
      _ = ((ts.length : ℤ) + 1) * (A.maxUpdate : ℤ) := by ring

theorem neg_length_mul_maxUpdate_le_effect (π : VPath A) (i : Fin d) :
    -((π.length : ℤ) * (A.maxUpdate : ℤ)) ≤ π.effect i := by
  have h := π.abs_effect_le i
  linarith [neg_abs_le (π.effect i)]

theorem effect_le_length_mul_maxUpdate (π : VPath A) (i : Fin d) :
    π.effect i ≤ (π.length : ℤ) * (A.maxUpdate : ℤ) :=
  (le_abs_self _).trans (π.abs_effect_le i)

/-- The transition multiplicity vector `μ_π ∈ ℕ^T` counting occurrences of each transition in
`π`. -/
@[expose] def countTrans [DecidableEq Q] (π : VPath A) (t : A.transitions) : ℕ :=
  π.edges.count t.1

/-- Characterization of `VPath.countTrans` via `List.count`. -/
theorem countTrans_eq_count [DecidableEq Q] (π : VPath A) (t : A.transitions) :
    π.countTrans t = π.edges.count t.1 := rfl

theorem sum_countTrans [DecidableEq Q] (π : VPath A) :
    ∑ t : A.transitions, π.countTrans t = π.length := by
  rcases π with ⟨q, hq, l, hl, hc⟩
  simp only [countTrans, length]
  clear hc
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.count_cons, List.length_cons]
    have hmem : e ∈ A.transitions := hl e List.mem_cons_self
    have hes : ∀ t ∈ es, t ∈ A.transitions := fun t ht => hl t (List.mem_cons_of_mem e ht)
    have hsum : (∑ t : A.transitions, (if e == t.1 then 1 else 0)) = 1 := by
      rw [Finset.sum_eq_single ⟨e, hmem⟩]
      · simp
      · intro b _ hb
        have hne : e ≠ b.1 := fun h => hb (Subtype.ext h.symm)
        simp [beq_false_of_ne hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_add_distrib, ih hes, hsum]

theorem mulVec_updateMatrix_countTrans [DecidableEq Q] (π : VPath A) :
    A.updateMatrix *ᵥ (fun t => (π.countTrans t : ℤ)) = π.effect := by
  funext i
  rcases π with ⟨q, hq, l, hl, hc⟩
  simp only [Matrix.mulVec, dotProduct, VASS.updateMatrix, Matrix.of_apply, countTrans, effect]
  clear hc
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons]
    have hmem : e ∈ A.transitions := hl e List.mem_cons_self
    have hes : ∀ t ∈ es, t ∈ A.transitions := fun t ht => hl t (List.mem_cons_of_mem e ht)
    have h1 : ∀ t : A.transitions,
        t.1.update i * (((es.count t.1 + if e == t.1 then 1 else 0) : ℕ) : ℤ) =
        t.1.update i * (es.count t.1 : ℤ) + if e = t.1 then t.1.update i else 0 := by
      intro t
      by_cases h : e = t.1
      · subst h
        simp [mul_add]
      · simp [h]
    simp_rw [h1, Finset.sum_add_distrib, ih hes]
    have hsingle : (∑ t : A.transitions, if e = t.1 then t.1.update i else 0) = e.update i := by
      rw [Finset.sum_eq_single ⟨e, hmem⟩]
      · simp
      · intro b _ hb
        have hne : e ≠ b.1 := fun h => hb (Subtype.ext h.symm)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsingle, add_comm]

theorem mulVec_incidenceMatrix_countTrans [DecidableEq Q] (π : VPath A) (p : A.states) :
    (A.incidenceMatrix *ᵥ (fun t => (π.countTrans t : ℤ))) p =
      (if π.start = p.1 then (1 : ℤ) else 0) - (if π.endState = p.1 then (1 : ℤ) else 0) := by
  rcases π with ⟨q, hq, l, hl, hc⟩
  simp only [endState, countTrans]
  induction l generalizing q with
  | nil =>
    simp only [Matrix.mulVec, dotProduct, List.count_nil, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, chainEnd]
    exact (sub_self _).symm
  | cons e es ih =>
    have hmem : e ∈ A.transitions := hl e List.mem_cons_self
    have hes : ∀ t ∈ es, t ∈ A.transitions := fun t ht => hl t (List.mem_cons_of_mem e ht)
    have hsrc : e.src = q := hc.1
    have hstep :
        (A.incidenceMatrix *ᵥ fun t : A.transitions =>
          (((es.count t.1 + if e == t.1 then 1 else 0) : ℕ) : ℤ)) p =
        (A.incidenceMatrix *ᵥ fun t : A.transitions => (es.count t.1 : ℤ)) p +
          A.incidenceMatrix p ⟨e, hmem⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ t : A.transitions,
          A.incidenceMatrix p t * (((es.count t.1 + if e == t.1 then 1 else 0) : ℕ) : ℤ) =
          A.incidenceMatrix p t * (es.count t.1 : ℤ) +
            if e = t.1 then A.incidenceMatrix p t else 0 := by
        intro t
        by_cases h : e = t.1
        · subst h
          simp [mul_add]
        · simp [h]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨e, hmem⟩]
      · simp
      · intro b _ hb
        have hne : e ≠ b.1 := fun h => hb (Subtype.ext h.symm)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [List.count_cons, chainEnd]
    rw [hstep, ih e.dst (A.dst_mem e hmem) hes hc.2]
    simp only [VASS.incidenceMatrix, Matrix.of_apply, hsrc]
    by_cases h1 : q = p.1 <;> by_cases h2 : e.dst = p.1 <;>
      by_cases h3 : chainEnd e.dst es = p.1 <;> simp [h1, h2, h3] <;> ring

theorem mulVec_incidenceMatrix_countTrans_of_isCycle [DecidableEq Q] {π : VPath A}
    (hcyc : π.IsCycle) :
    A.incidenceMatrix *ᵥ (fun t => (π.countTrans t : ℤ)) = 0 := by
  funext p
  rw [π.mulVec_incidenceMatrix_countTrans p, hcyc.2, sub_self]
  rfl

end VPath

namespace VASS

variable {d : ℕ} {Q : Type*}

/-- The set `Inc(A) ⊆ ℤ^d` of effects of all simple cycles of `A` (`main.tex:574-577`). -/
@[expose] def incSet (A : VASS d Q) : Set (Fin d → ℤ) :=
  {v | ∃ π : VPath A, π.IsSimpleCycle ∧ π.effect = v}

/-- Real-cast image of `Inc(A)` in `ℝ^d`. -/
@[expose] def incRealSet (A : VASS d Q) : Set (Fin d → ℝ) :=
  (fun (v : Fin d → ℤ) (i : Fin d) => (v i : ℝ)) '' A.incSet

/-- Membership characterization for `VASS.incRealSet`. -/
theorem mem_incRealSet {A : VASS d Q} {v : Fin d → ℝ} :
    v ∈ A.incRealSet ↔ ∃ u ∈ A.incSet, (fun i => (u i : ℝ)) = v := Iff.rfl

theorem incSet_finite (A : VASS d Q) : A.incSet.Finite := by
  classical
  let lists : Finset (List (Transition d Q)) :=
    (Finset.range (A.states.card + 1)).biUnion fun k =>
      (Fintype.piFinset fun _ : Fin k => A.transitions).image List.ofFn
  have hsub : A.incSet ⊆
      lists.image (fun l => fun i : Fin d => (l.map fun t => t.update i).sum) := by
    rintro v ⟨π, hsimp, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨π.edges, ?_, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨π.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hsimp.length_le_card), ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun j : Fin π.length => π.edges[j.1]'j.2, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      exact π.edges_mem _ (List.getElem_mem j.2)
    · exact List.ofFn_getElem
  exact (Finset.finite_toSet _).subset hsub

/-- `Inc(A)` as a finite set `Finset (Fin d → ℤ)`. -/
noncomputable def incFinset (A : VASS d Q) : Finset (Fin d → ℤ) :=
  A.incSet_finite.toFinset

@[simp]
theorem mem_incFinset (A : VASS d Q) {v : Fin d → ℤ} : v ∈ A.incFinset ↔ v ∈ A.incSet :=
  Set.Finite.mem_toFinset _

/-! ### Sub-VASSs, Strong Connectivity, and SCCs -/

/-- `A'` is a sub-VASS of `A` (`main.tex:593`). -/
@[expose] def IsSubVASS (A' A : VASS d Q) : Prop :=
  A'.states ⊆ A.states ∧ A'.transitions ⊆ A.transitions

theorem isSubVASS_refl (A : VASS d Q) : A.IsSubVASS A :=
  ⟨Subset.rfl, Subset.rfl⟩

theorem isSubVASS_trans {A₁ A₂ A₃ : VASS d Q} (h₁ : A₁.IsSubVASS A₂) (h₂ : A₂.IsSubVASS A₃) :
    A₁.IsSubVASS A₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem IsSubVASS.antisymm {A₁ A₂ : VASS d Q} (h₁ : A₁.IsSubVASS A₂) (h₂ : A₂.IsSubVASS A₁) :
    A₁ = A₂ := by
  ext <;> simp only [Finset.Subset.antisymm h₁.1 h₂.1, Finset.Subset.antisymm h₁.2 h₂.2]

theorem IsSubVASS.incSet_subset {A' A : VASS d Q} (h : A'.IsSubVASS A) :
    A'.incSet ⊆ A.incSet := by
  rintro v ⟨π, hsimp, rfl⟩
  exact ⟨π.mapSub h.1 h.2, hsimp, rfl⟩

theorem IsSubVASS.incRealSet_subset {A' A : VASS d Q} (h : A'.IsSubVASS A) :
    A'.incRealSet ⊆ A.incRealSet :=
  Set.image_mono h.incSet_subset

/-- A VASS is strongly connected if for every pair of states `p, q ∈ Q` there is a nonempty path
from `p` to `q` (`main.tex:593-594`). -/
@[expose] def StronglyConnected (A : VASS d Q) : Prop :=
  ∀ p ∈ A.states, ∀ q ∈ A.states, ∃ π : VPath A,
    π.start = p ∧ π.endState = q ∧ 1 ≤ π.length

/-- `A'` is a sub-VASS contained in state set `S` and transition set `T'`. -/
@[expose] def IsSubVASSOf (A' : VASS d Q) (S : Finset Q) (T' : Finset (Transition d Q)) : Prop :=
  A'.states ⊆ S ∧ A'.transitions ⊆ T'

/-- `A'` is a strongly connected component (maximal strongly connected VASS) inside `(S, T')`
(`main.tex:595, 1042`). -/
@[expose] def IsSCCOf (A' : VASS d Q) (S : Finset Q) (T' : Finset (Transition d Q)) : Prop :=
  A'.IsSubVASSOf S T' ∧ A'.StronglyConnected ∧
    ∀ B : VASS d Q, B.IsSubVASSOf S T' → B.StronglyConnected → A'.IsSubVASS B → B = A'

/-- `A'` is a strongly connected component (SCC) of `A` (`main.tex:595`). -/
@[expose] def IsSCC (A' A : VASS d Q) : Prop :=
  A'.IsSCCOf A.states A.transitions

theorem IsSCC.isSubVASS {A' A : VASS d Q} (h : A'.IsSCC A) : A'.IsSubVASS A :=
  h.1

theorem IsSCC.stronglyConnected {A' A : VASS d Q} (h : A'.IsSCC A) : A'.StronglyConnected :=
  h.2.1

/-! ### Configurations, Computations, and Termination Complexity -/

/-- Size `‖v‖ = max_{i} v(i)` of a counter vector `v ∈ ℕ^d` (`main.tex:600-602`). -/
@[expose] def vecSize (v : Fin d → ℕ) : ℕ :=
  Finset.univ.sup v

theorem le_vecSize (v : Fin d → ℕ) (i : Fin d) : v i ≤ vecSize v :=
  Finset.le_sup (Finset.mem_univ i)

theorem vecSize_le_iff {v : Fin d → ℕ} {n : ℕ} : vecSize v ≤ n ↔ ∀ i, v i ≤ n :=
  Finset.sup_le_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

theorem vecSize_const (n : ℕ) [NeZero d] : vecSize (fun _ : Fin d => n) = n := by
  apply le_antisymm
  · exact vecSize_le_iff.mpr fun _ => le_rfl
  · exact le_vecSize (fun _ : Fin d => n) ⟨0, NeZero.pos d⟩

/-- A path `π` yields a valid (zero-avoiding) computation from initial counter vector `v₀ ∈ ℕ^d`
iff every intermediate counter vector remains componentwise nonnegative (`main.tex:604`). -/
@[expose] def IsValidComp (A : VASS d Q) (v₀ : Fin d → ℕ) (π : VPath A) : Prop :=
  ∀ k ≤ π.length, ∀ i : Fin d, 0 ≤ (v₀ i : ℤ) + (π.take k).effect i

/-- Counter vector reached at the end of a valid computation `π` from `v₀`. -/
@[expose] def compEndVec (A : VASS d Q) (v₀ : Fin d → ℕ) (π : VPath A) : Fin d → ℕ :=
  fun i => ((v₀ i : ℤ) + π.effect i).toNat

/-- Coordinate formula for `VASS.compEndVec`. -/
theorem compEndVec_eq_toNat (A : VASS d Q) (v₀ : Fin d → ℕ) (π : VPath A) (i : Fin d) :
    A.compEndVec v₀ π i = ((v₀ i : ℤ) + π.effect i).toNat := rfl

theorem compEndVec_cast {A : VASS d Q} {v₀ : Fin d → ℕ} {π : VPath A}
    (h : A.IsValidComp v₀ π) (i : Fin d) :
    (A.compEndVec v₀ π i : ℤ) = (v₀ i : ℤ) + π.effect i := by
  have hnn : 0 ≤ (v₀ i : ℤ) + π.effect i := by
    have hk := h π.length le_rfl i
    have htake : (π.take π.length).effect = π.effect := by
      funext j
      simp [VPath.take, VPath.effect, VPath.length]
    rwa [htake] at hk
  exact Int.toNat_of_nonneg hnn

theorem isValidComp_mono {A : VASS d Q} {v₁ v₂ : Fin d → ℕ} {π : VPath A}
    (hle : ∀ i, v₁ i ≤ v₂ i) (h : A.IsValidComp v₁ π) : A.IsValidComp v₂ π := by
  intro k hk i
  have hi : (v₁ i : ℤ) ≤ (v₂ i : ℤ) := Int.ofNat_le.mpr (hle i)
  linarith [h k hk i]

theorem isValidComp_nil (A : VASS d Q) (q : Q) (hq : q ∈ A.states) (v₀ : Fin d → ℕ) :
    A.IsValidComp v₀ (VPath.nil A q hq) := by
  intro k hk i
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  simp [VPath.take, VPath.nil, VPath.effect]

theorem isValidComp_append_iff {A : VASS d Q} {v₀ : Fin d → ℕ} {α β : VPath A}
    (h : α.endState = β.start) :
    A.IsValidComp v₀ (α.append β h) ↔
      A.IsValidComp v₀ α ∧ A.IsValidComp (A.compEndVec v₀ α) β := by
  constructor
  · intro hab
    have hα : A.IsValidComp v₀ α := by
      intro k hk i
      have h1 := hab k (by simp [VPath.append_length]; omega) i
      have htake : ((α.append β h).take k).effect i = (α.take k).effect i := by
        simp only [VPath.take, VPath.append, VPath.effect]
        rw [List.take_append_of_le_length hk]
      rwa [htake] at h1
    refine ⟨hα, ?_⟩
    intro k hk i
    have h1 := hab (α.length + k) (by simp [VPath.append_length]; omega) i
    have htake : ((α.append β h).take (α.length + k)).effect i =
        α.effect i + (β.take k).effect i := by
      simp only [VPath.take, VPath.append, VPath.effect, VPath.length]
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.map_append, List.sum_append]
    rw [htake] at h1
    rw [compEndVec_cast hα i]
    linarith
  · rintro ⟨hα, hβ⟩ k hk i
    by_cases hle : k ≤ α.length
    · have htake : ((α.append β h).take k).effect i = (α.take k).effect i := by
        simp only [VPath.take, VPath.append, VPath.effect]
        rw [List.take_append_of_le_length hle]
      rw [htake]
      exact hα k hle i
    · have hlt : α.edges.length < k := Nat.lt_of_not_ge hle
      have hk' : k - α.length ≤ β.length := by
        rw [VPath.append_length] at hk
        omega
      have htake : ((α.append β h).take k).effect i =
          α.effect i + (β.take (k - α.length)).effect i := by
        simp only [VPath.take, VPath.append, VPath.effect, VPath.length]
        rw [List.take_append, List.take_of_length_le hlt.le, List.map_append, List.sum_append]
      rw [htake]
      have h2 := hβ (k - α.length) hk' i
      rw [compEndVec_cast hα i] at h2
      linarith

theorem isValidComp_of_ge_length_mul_maxUpdate {A : VASS d Q} {v₀ : Fin d → ℕ} {π : VPath A}
    (h : ∀ i : Fin d, π.length * A.maxUpdate ≤ v₀ i) : A.IsValidComp v₀ π := by
  intro k hk i
  have h1 : -(((π.take k).length : ℤ) * (A.maxUpdate : ℤ)) ≤ (π.take k).effect i :=
    (π.take k).neg_length_mul_maxUpdate_le_effect i
  have hlen : (π.take k).length ≤ π.length := by
    simp [VPath.take, VPath.length]
  have h2 : ((π.take k).length : ℤ) * (A.maxUpdate : ℤ) ≤ (π.length : ℤ) * (A.maxUpdate : ℤ) := by
    gcongr
  have h3 : (π.length : ℤ) * (A.maxUpdate : ℤ) ≤ (v₀ i : ℤ) := by
    exact_mod_cast h i
  linarith

theorem isValidComp_sub {A' A : VASS d Q} (h : A'.IsSubVASS A) {v₀ : Fin d → ℕ}
    {π : VPath A'} :
    A.IsValidComp v₀ (π.mapSub h.1 h.2) ↔ A'.IsValidComp v₀ π := Iff.rfl

/-- `L(p v)`: supremum of lengths of all valid computations initiated in `p v`
(`def-VASS-compl`, `main.tex:612`). -/
@[expose] noncomputable def pathLen (A : VASS d Q) (p : Q) (v : Fin d → ℕ) : ℕ∞ :=
  ⨆ (π : VPath A) (_ : π.start = p) (_ : A.IsValidComp v π), (π.length : ℕ∞)

theorem length_le_pathLen {A : VASS d Q} {p : Q} {v : Fin d → ℕ} {π : VPath A}
    (hp : π.start = p) (hv : A.IsValidComp v π) : (π.length : ℕ∞) ≤ A.pathLen p v :=
  le_iSup_of_le π (le_iSup_of_le hp (le_iSup_of_le hv le_rfl))

theorem pathLen_le_iff {A : VASS d Q} {p : Q} {v : Fin d → ℕ} {ℓ : ℕ∞} :
    A.pathLen p v ≤ ℓ ↔
      ∀ π : VPath A, π.start = p → A.IsValidComp v π → (π.length : ℕ∞) ≤ ℓ := by
  simp only [pathLen, iSup_le_iff]

/-- Strict lower-bound characterization of `VASS.pathLen`. -/
theorem lt_pathLen_iff {A : VASS d Q} {p : Q} {v : Fin d → ℕ} {ℓ : ℕ∞} :
    ℓ < A.pathLen p v ↔
      ∃ π : VPath A, π.start = p ∧ A.IsValidComp v π ∧ ℓ < (π.length : ℕ∞) := by
  simp only [pathLen, lt_iSup_iff, exists_prop]

theorem pathLen_mono {A : VASS d Q} {p : Q} {v₁ v₂ : Fin d → ℕ} (hle : ∀ i, v₁ i ≤ v₂ i) :
    A.pathLen p v₁ ≤ A.pathLen p v₂ := by
  rw [pathLen_le_iff]
  intro π hp hv
  exact length_le_pathLen hp (isValidComp_mono hle hv)

/-- Termination complexity `𝓛(n) = sup {L(p v) | p ∈ Q, ‖v‖ = n}`
(`def-VASS-compl`, `main.tex:612-615`). -/
@[expose] noncomputable def termComplexity (A : VASS d Q) (n : ℕ) : ℕ∞ :=
  ⨆ (p ∈ A.states) (v : Fin d → ℕ) (_ : vecSize v = n), A.pathLen p v

/-- Upper-bound characterization of `VASS.termComplexity`. -/
theorem termComplexity_le_iff {A : VASS d Q} {n : ℕ} {ℓ : ℕ∞} :
    A.termComplexity n ≤ ℓ ↔
      ∀ p ∈ A.states, ∀ (v : Fin d → ℕ), vecSize v = n →
        ∀ π : VPath A, π.start = p → A.IsValidComp v π → (π.length : ℕ∞) ≤ ℓ := by
  simp only [termComplexity, pathLen, iSup_le_iff]

theorem pathLen_le_termComplexity {A : VASS d Q} {p : Q} (hp : p ∈ A.states)
    {v : Fin d → ℕ} : A.pathLen p v ≤ A.termComplexity (vecSize v) :=
  le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le v (le_iSup_of_le rfl le_rfl)))

theorem termComplexity_eq_iSup_const (A : VASS d Q) [NeZero d] (n : ℕ) :
    A.termComplexity n = ⨆ (p ∈ A.states), A.pathLen p (fun _ => n) := by
  apply le_antisymm
  · simp only [termComplexity, iSup_le_iff]
    intro p hp v hv
    refine le_iSup_of_le p (le_iSup_of_le hp ?_)
    exact pathLen_mono fun i => hv ▸ le_vecSize v i
  · simp only [iSup_le_iff]
    intro p hp
    simpa [vecSize_const n] using pathLen_le_termComplexity (v := fun _ : Fin d => n) hp

theorem termComplexity_mono (A : VASS d Q) [NeZero d] {m n : ℕ} (h : m ≤ n) :
    A.termComplexity m ≤ A.termComplexity n := by
  rw [termComplexity_eq_iSup_const, termComplexity_eq_iSup_const]
  refine iSup_mono fun p => iSup_mono fun _ => pathLen_mono fun _ => h

theorem length_le_termComplexity {A : VASS d Q} {v : Fin d → ℕ} {π : VPath A}
    (hv : A.IsValidComp v π) : (π.length : ℕ∞) ≤ A.termComplexity (vecSize v) :=
  (length_le_pathLen rfl hv).trans (pathLen_le_termComplexity π.start_mem)

theorem termComplexity_le_of_sub {A' A : VASS d Q} (h : A'.IsSubVASS A) (n : ℕ) :
    A'.termComplexity n ≤ A.termComplexity n := by
  simp only [termComplexity, pathLen, iSup_le_iff]
  intro p hp v hv π hstart hvalid
  exact le_iSup_of_le p (le_iSup_of_le (h.1 hp) (le_iSup_of_le v (le_iSup_of_le hv
    (le_iSup_of_le (π.mapSub h.1 h.2) (le_iSup_of_le hstart
      (le_iSup_of_le ((isValidComp_sub h).mpr hvalid) le_rfl))))))

/-- A VASS is terminating iff `𝓛(n) < ∞` for all `n ∈ ℕ` (`def-VASS-compl`, `main.tex:616`). -/
@[expose] def IsTerminating (A : VASS d Q) : Prop :=
  ∀ n : ℕ, A.termComplexity n ≠ ⊤

/-- Characterization of `VASS.IsTerminating`. -/
theorem isTerminating_iff (A : VASS d Q) :
    A.IsTerminating ↔ ∀ n : ℕ, A.termComplexity n ≠ ⊤ := Iff.rfl

theorem isTerminating_of_isBigO {A : VASS d Q} [NeZero d] {f : ℕ → ℕ}
    (h : IsBigO A.termComplexity f) : A.IsTerminating := by
  rcases h with ⟨a, _, N, hN⟩
  intro n
  have hle : A.termComplexity n ≤ A.termComplexity (max n N) :=
    A.termComplexity_mono (le_max_left n N)
  rcases hN (max n N) (le_max_right n N) with ⟨k, hk, _⟩
  intro htop
  rw [htop, hk, top_le_iff] at hle
  exact ENat.natCast_ne_top k hle

end VASS

/-! ### Linear Maps, Quasi-Ranking Functions, and Ranking Functions -/

/-- A rational linear map `f(p v) = c_f · v + w_f(p)` for a `d`-dimensional VASS
(`main.tex:860-866`). -/
@[ext]
structure LinearMapVASS (d : ℕ) (Q : Type*) where
  /-- Normal vector `c_f ∈ ℚ^d`. -/
  normal : Fin d → ℚ
  /-- State weight vector `w_f ∈ ℚ^Q`. -/
  weight : Q → ℚ

namespace LinearMapVASS

variable {d : ℕ} {Q : Type*}

/-- Value `f(p v) = c_f · v + w_f(p)` at configuration `p v`. -/
@[expose] def eval (f : LinearMapVASS d Q) (p : Q) (v : Fin d → ℕ) : ℚ :=
  (∑ i : Fin d, f.normal i * (v i : ℚ)) + f.weight p

/-- Formula for evaluating a `LinearMapVASS` on a configuration. -/
theorem eval_eq (f : LinearMapVASS d Q) (p : Q) (v : Fin d → ℕ) :
    f.eval p v = (∑ i : Fin d, f.normal i * (v i : ℚ)) + f.weight p := rfl

/-- Transition change `c_f · u + w_f(q) - w_f(p)` along `t = (p, u, q)`. -/
@[expose] def delta (f : LinearMapVASS d Q) (t : Transition d Q) : ℚ :=
  (∑ i : Fin d, f.normal i * (t.update i : ℚ)) + f.weight t.dst - f.weight t.src

/-- Formula for `LinearMapVASS.delta` along a transition. -/
theorem delta_eq (f : LinearMapVASS d Q) (t : Transition d Q) :
    f.delta t = (∑ i : Fin d, f.normal i * (t.update i : ℚ)) + f.weight t.dst - f.weight t.src :=
  rfl

/-- A transition `t` is `f`-ranked iff `c_f · u + w_f(q) ≤ w_f(p) - 1` (`main.tex:867-868`). -/
@[expose] def IsRanked (f : LinearMapVASS d Q) (t : Transition d Q) : Prop :=
  f.delta t ≤ -1

/-- Characterization of `LinearMapVASS.IsRanked` via `delta`. -/
theorem isRanked_iff (f : LinearMapVASS d Q) (t : Transition d Q) :
    f.IsRanked t ↔ f.delta t ≤ -1 := Iff.rfl

/-- A transition `t` is `f`-neutral iff `c_f · u + w_f(q) = w_f(p)` (`main.tex:868-869`). -/
@[expose] def IsNeutral (f : LinearMapVASS d Q) (t : Transition d Q) : Prop :=
  f.delta t = 0

/-- Characterization of `LinearMapVASS.IsNeutral` via `delta`. -/
theorem isNeutral_iff (f : LinearMapVASS d Q) (t : Transition d Q) :
    f.IsNeutral t ↔ f.delta t = 0 := Iff.rfl

/-- `f` is a quasi-ranking function (QRF) for `A` (`main.tex:869-872`). -/
@[expose] def IsQRF (A : VASS d Q) (f : LinearMapVASS d Q) : Prop :=
  (∀ i : Fin d, 0 ≤ f.normal i) ∧ ∀ t ∈ A.transitions, f.IsRanked t ∨ f.IsNeutral t

/-- `f` is a ranking function (RF) for `A` (`main.tex:872-873`). -/
@[expose] def IsRF (A : VASS d Q) (f : LinearMapVASS d Q) : Prop :=
  (∀ i : Fin d, 0 ≤ f.normal i) ∧ ∀ t ∈ A.transitions, f.IsRanked t

/-- `f` is positive if every component of its normal is strictly positive (`main.tex:874-875`). -/
@[expose] def IsPositive (f : LinearMapVASS d Q) : Prop :=
  ∀ i : Fin d, 0 < f.normal i

/-- Pointwise sum of two linear maps. -/
@[expose] def add (f g : LinearMapVASS d Q) : LinearMapVASS d Q where
  normal := fun i => f.normal i + g.normal i
  weight := fun q => f.weight q + g.weight q

/-- Scaling of a linear map by a rational scalar. -/
@[expose] def smul (k : ℚ) (f : LinearMapVASS d Q) : LinearMapVASS d Q where
  normal := fun i => k * f.normal i
  weight := fun q => k * f.weight q

/-- Normal vector of a scaled linear map. -/
theorem smul_normal (k : ℚ) (f : LinearMapVASS d Q) (i : Fin d) :
    (smul k f).normal i = k * f.normal i := rfl

/-- State weights of a scaled linear map. -/
theorem smul_weight (k : ℚ) (f : LinearMapVASS d Q) (q : Q) :
    (smul k f).weight q = k * f.weight q := rfl

/-- Zero linear map (`c = 0, w = 0`), which is trivially a QRF for every VASS. -/
@[expose] def zero : LinearMapVASS d Q where
  normal := fun _ => 0
  weight := fun _ => 0

theorem delta_add (f g : LinearMapVASS d Q) (t : Transition d Q) :
    (f.add g).delta t = f.delta t + g.delta t := by
  simp only [add, delta, add_mul, Finset.sum_add_distrib]
  ring

theorem delta_smul (k : ℚ) (f : LinearMapVASS d Q) (t : Transition d Q) :
    (f.smul k).delta t = k * f.delta t := by
  simp only [smul, delta, mul_assoc, ← Finset.mul_sum]
  ring

theorem delta_zero (t : Transition d Q) : (zero : LinearMapVASS d Q).delta t = 0 := by
  simp [zero, delta]

theorem isQRF_zero (A : VASS d Q) : (zero : LinearMapVASS d Q).IsQRF A :=
  ⟨fun _ => le_rfl, fun t _ => Or.inr (delta_zero t)⟩

theorem IsRF.isQRF {A : VASS d Q} {f : LinearMapVASS d Q} (h : f.IsRF A) : f.IsQRF A :=
  ⟨h.1, fun t ht => Or.inl (h.2 t ht)⟩

theorem IsQRF.delta_nonpos {A : VASS d Q} {f : LinearMapVASS d Q} (h : f.IsQRF A)
    {t : Transition d Q} (ht : t ∈ A.transitions) : f.delta t ≤ 0 := by
  rcases h.2 t ht with hr | hn
  · exact hr.trans (by norm_num)
  · exact hn.le

theorem IsQRF.add {A : VASS d Q} {f g : LinearMapVASS d Q} (hf : f.IsQRF A) (hg : g.IsQRF A) :
    (f.add g).IsQRF A := by
  refine ⟨fun i => add_nonneg (hf.1 i) (hg.1 i), fun t ht => ?_⟩
  rw [IsRanked, IsNeutral, delta_add]
  rcases hf.2 t ht with hfr | hfn <;> rcases hg.2 t ht with hgr | hgn
  · rw [IsRanked] at hfr hgr; left; linarith
  · rw [IsRanked] at hfr; rw [IsNeutral] at hgn; left; linarith
  · rw [IsNeutral] at hfn; rw [IsRanked] at hgr; left; linarith
  · rw [IsNeutral] at hfn hgn; right; linarith

theorem IsQRF.of_subVASS {A' A : VASS d Q} (hsub : A'.IsSubVASS A) {f : LinearMapVASS d Q}
    (hf : f.IsQRF A) : f.IsQRF A' :=
  ⟨hf.1, fun t ht => hf.2 t (hsub.2 ht)⟩

theorem delta_eq_matrix [DecidableEq Q] (A : VASS d Q) (f : LinearMapVASS d Q)
    (t : A.transitions) :
    f.delta t.1 =
      (f.normal ᵥ* A.updateMatrix.map (Int.cast : ℤ → ℚ)) t -
        ((fun p : A.states => f.weight p.1) ᵥ*
          A.incidenceMatrix.map (Int.cast : ℤ → ℚ)) t := by
  rw [A.vecMul_incidenceMatrix]
  simp only [delta, Matrix.vecMul, dotProduct, VASS.updateMatrix, Matrix.map_apply,
    Matrix.of_apply]
  ring

/-- Sum of `f.delta` along any path `π` equals `c_f · eff(π) + w_f(end) - w_f(start)`. -/
theorem sum_delta_path {A : VASS d Q} (f : LinearMapVASS d Q) (π : VPath A) :
    (π.edges.map f.delta).sum =
      (∑ i : Fin d, f.normal i * (π.effect i : ℚ)) + f.weight π.endState - f.weight π.start := by
  rcases π with ⟨q, hq, l, hl, hc⟩
  simp only [VPath.effect, VPath.endState]
  induction l generalizing q with
  | nil =>
    simp [chainEnd]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, chainEnd]
    rw [ih e.dst (A.dst_mem e (hl e List.mem_cons_self))
      (fun t ht => hl t (List.mem_cons_of_mem e ht)) hc.2]
    have hsum : ∑ i : Fin d,
        f.normal i * ((e.update i + (es.map fun t => t.update i).sum : ℤ) : ℚ) =
        (∑ i : Fin d, f.normal i * (e.update i : ℚ)) +
          ∑ i : Fin d, f.normal i * (((es.map fun t => t.update i).sum : ℤ) : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_add, mul_add]
    rw [hsum, delta, hc.1]
    ring

theorem eval_compEndVec {A : VASS d Q} (f : LinearMapVASS d Q) {v₀ : Fin d → ℕ} {π : VPath A}
    (hv : A.IsValidComp v₀ π) :
    f.eval π.endState (A.compEndVec v₀ π) = f.eval π.start v₀ + (π.edges.map f.delta).sum := by
  rw [sum_delta_path]
  simp only [eval]
  have hsum : ∑ i : Fin d, f.normal i * (A.compEndVec v₀ π i : ℚ) =
      (∑ i : Fin d, f.normal i * (v₀ i : ℚ)) +
        ∑ i : Fin d, f.normal i * (π.effect i : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((A.compEndVec v₀ π i : ℤ) : ℚ) = (v₀ i : ℚ) + (π.effect i : ℚ) := by
      exact_mod_cast A.compEndVec_cast hv i
    have hcast' : (A.compEndVec v₀ π i : ℚ) = (v₀ i : ℚ) + (π.effect i : ℚ) := by
      simpa using hcast
    rw [hcast']
    ring
  rw [hsum]
  ring

theorem sum_delta_cycle {A : VASS d Q} (f : LinearMapVASS d Q) {π : VPath A} (hcyc : π.IsCycle) :
    (π.edges.map f.delta).sum = ∑ i : Fin d, f.normal i * (π.effect i : ℚ) := by
  rw [sum_delta_path, hcyc.2, add_sub_cancel_right]

end LinearMapVASS

end Papers.arxiv_1804_10985
