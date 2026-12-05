module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Bortolussi, Zeger Hoogeboom,
   Frank W. Takes, "Computing Minimum Weight Cycles to Leverage Mispricings in Cryptocurrency
   Market Networks", arXiv:1807.05715, https://arxiv.org/abs/1807.05715. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1807_05715.MinWeightCycle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Witness Matrices, Randomized Isolation, Cycle Backtracking, and Polynomial Min-Plus Encoding

Formalizes Subsections 5.3 and 5.4 of Bortolussi, Hoogeboom, and Takes (`arXiv:1807.05715`,
`main.tex:337-371`):

1. **Witness & successor matrices (`main.tex:340-343`)**: formalizes witness matrices `W` for
   `(min, +)` products `C = A * B` and successor matrices `Π` for shortest-path trees.
2. **Deterministic unique-witness algorithm (`main.tex:348-356`, Zwick 2002)**: bit-partition
   sampling `I_l = {k | bit_l(k) = 1}` recovers every unique witness in `⌈log₂ n⌉ + 1`
   restricted distance products, together with a sharpness counterexample when multiple
   witnesses exist.
3. **Randomized general witness algorithm (`main.tex:358-361`, Seidel / Alon–Naor / Zwick)**:
   proves zero false positives under the verification guard, deterministic completeness
   whenever any sampled subset isolates a witness, exact hypergeometric counting
   `|{R ∈ ([m] choose q) | |R ∩ S| = 1}| = |S| * choose (m - |S|) (q - 1)`, the universal
   dyadic-scale lower bound `≥ 1 / 16` at some scale `r ≤ ⌈log₂ m⌉`, and the multi-trial
   union bound `≤ n^2 * (15 / 16)^s` (`≤ 1 / n` for `s ≥ 48 ⌈log n⌉`).
4. **Path & cycle backtracking (`main.tex:340-346, 362-366`)**: proves path reconstruction from
   both successor matrices (strictly positive weights) and repeated-squaring midpoint witness
   matrices (general nonnegative weights, including `0`-weight edges), plus cycle
   reconstruction from a tripartite triangle and original exchange-rate profit lookup.
5. **Bounded-integer distance product via polynomial matrix multiplication & complexity
   (`main.tex:368-371`, Alon–Galil–Margalit 1997)**: proves exact degree/coefficient extraction
   of `(A * B)` and witness counts from ring matrix multiplication over `ℤ[X]`, and shows that
   `O(n^2)` preprocessing and `O(n)` postprocessing are dominated by `O(M n^ω)` for `ω ≥ 2`.

## Main definitions

- `Papers.arxiv_1807_05715.IsWitness`, `IsWitnessMatrix`, `IsSuccessorMatrix`
- `Papers.arxiv_1807_05715.restrictedDistProd`, `bitSet`, `uniqueWitnessVal`
- `Papers.arxiv_1807_05715.uniqueWitnessOnSubset`, `verifiedWitnessStep`,
  `verifiedWitnessSearch`, `isolatingSubsets`
- `Papers.arxiv_1807_05715.reconstructPath`, `reconstructSquaringWalk`,
  `reconstructCycleFromTriangle`
- `Papers.arxiv_1807_05715.polyEncodeMatrix`

## Main results

- `Papers.arxiv_1807_05715.exists_isWitnessMatrix`
- `Papers.arxiv_1807_05715.uniqueWitnessVal_eq_of_unique` and
  `Papers.arxiv_1807_05715.uniqueWitnessVal_nonunique_counterexample`
- `Papers.arxiv_1807_05715.verifiedWitnessSearch_sound` and
  `Papers.arxiv_1807_05715.verifiedWitnessSearch_complete_of_isolated`
- `Papers.arxiv_1807_05715.card_isolatingSubsets`,
  `Papers.arxiv_1807_05715.exists_scale_isolation_prob_ge`, and
  `Papers.arxiv_1807_05715.randomized_witness_union_bound`
- `Papers.arxiv_1807_05715.reconstructPath_correct_of_pos`,
  `Papers.arxiv_1807_05715.reconstructSquaringWalk_correct`, and
  `Papers.arxiv_1807_05715.reconstructCycleFromTriangle_profitable`
- `Papers.arxiv_1807_05715.polyEncodeMatrix_mul_spec` and
  `Papers.arxiv_1807_05715.preprocessing_postprocessing_dominated`
-/

public section

open Cslib.Algorithms.ShortestPaths MinTropical Polynomial

namespace Papers.arxiv_1807_05715

universe u

/-! ### Witness Matrices and Successor Matrices (`main.tex:340-343`) -/

section WitnessBasics

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type u}

/-- `k` is a witness for entry `(u, v)` of the `(min, +)` distance product `A * B`
(`main.tex:343`): `(A * B) u v = A u k * B k v` (i.e. `c_{uv} = a_{uk} + b_{kv}`). -/
def IsWitness [Fintype V] (A B : Matrix V V (MinTropical R)) (u v k : V) : Prop :=
  (A * B) u v = A u k * B k v

theorem isWitness_iff [Fintype V] (A B : Matrix V V (MinTropical R)) (u v k : V) :
    IsWitness A B u v k ↔ (A * B) u v = A u k * B k v := by
  rfl

/-- `IsWitness` is decidable whenever equality on `R` is decidable. -/
instance instDecidableIsWitness [Fintype V] [DecidableEq R]
    (A B : Matrix V V (MinTropical R)) (u v k : V) : Decidable (IsWitness A B u v k) := by
  rw [isWitness_iff]
  exact inferInstance

/-- `W` is a witness matrix for the distance product `A * B` (`main.tex:342-343`). -/
def IsWitnessMatrix [Fintype V] (A B : Matrix V V (MinTropical R)) (W : Matrix V V V) : Prop :=
  ∀ u v : V, IsWitness A B u v (W u v)

/-- Every `(min, +)` product on a finite nonempty vertex set admits a witness matrix. -/
theorem exists_isWitnessMatrix [Fintype V] [Nonempty V] (A B : Matrix V V (MinTropical R)) :
    ∃ W : Matrix V V V, IsWitnessMatrix A B W := by
  have h : ∀ u v : V, ∃ k : V, IsWitness A B u v k := by
    intro u v
    obtain ⟨k, -, hk⟩ := exists_sum_eq Finset.univ_nonempty (fun k : V ↦ A u k * B k v)
    exact ⟨k, by rw [isWitness_iff, Matrix.mul_apply, hk]⟩
  choose W hW using h
  exact ⟨W, hW⟩

/-- `succ` is a successor matrix for shortest distances `D` on weight matrix `W` (`main.tex:340`):
whenever `u ≠ v` and `D u v < ∞`, `k = succ u v` satisfies `D u v = W u k + D k v`. -/
def IsSuccessorMatrix (W D : Matrix V V (MinTropical R)) (succ : Matrix V V V) : Prop :=
  ∀ u v : V, u ≠ v → D u v ≠ 0 → D u v = W u (succ u v) * D (succ u v) v

end WitnessBasics

/-! ### Deterministic Unique-Witness Algorithm (`main.tex:348-356`) -/

section UniqueWitness

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]

/-- The subset-restricted distance product `A[*, I] ⋆ B[I, *]` (`main.tex:354`). -/
def restrictedDistProd {V : Type u} (A B : Matrix V V (MinTropical R)) (I : Finset V) :
    Matrix V V (MinTropical R) :=
  Matrix.of fun u v ↦ ∑ k ∈ I, A u k * B k v

theorem restrictedDistProd_apply {V : Type u} (A B : Matrix V V (MinTropical R)) (I : Finset V)
    (u v : V) : restrictedDistProd A B I u v = ∑ k ∈ I, A u k * B k v := by
  rfl

/-- Restricting the intermediate index set `I` can only increase (or preserve) the tropical
minimum. -/
theorem mul_le_restrictedDistProd {V : Type u} [Fintype V] (A B : Matrix V V (MinTropical R))
    (I : Finset V) (u v : V) : (A * B) u v ≤ restrictedDistProd A B I u v := by
  rw [restrictedDistProd_apply]
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [Finset.sum_empty]
    exact le_zero _
  · obtain ⟨k, -, hk⟩ := exists_sum_eq hI (fun k : V ↦ A u k * B k v)
    rw [hk, Matrix.mul_apply]
    exact sum_le_of_mem _ (Finset.mem_univ k)

/-- **Subset-product witness characterization (`main.tex:355`).** For any finite entry
`(A * B) u v ≠ 0`, the restricted product `(A[*, I] ⋆ B[I, *]) u v` matches `(A * B) u v`
if and only if `I` contains a witness for `(u, v)`. -/
theorem restrictedDistProd_eq_mul_iff {V : Type u} [Fintype V]
    (A B : Matrix V V (MinTropical R)) (I : Finset V) {u v : V} (hfin : (A * B) u v ≠ 0) :
    restrictedDistProd A B I u v = (A * B) u v ↔ ∃ k ∈ I, IsWitness A B u v k := by
  constructor
  · intro heq
    rcases I.eq_empty_or_nonempty with rfl | hI
    · rw [restrictedDistProd_apply, Finset.sum_empty] at heq
      exact absurd heq.symm hfin
    · obtain ⟨k, hkI, hk⟩ := exists_sum_eq hI (fun k : V ↦ A u k * B k v)
      exact ⟨k, hkI, by rw [isWitness_iff, ← heq, restrictedDistProd_apply, hk]⟩
  · rintro ⟨k, hkI, hwk⟩
    apply le_antisymm
    · rw [restrictedDistProd_apply]
      exact (sum_le_of_mem _ hkI).trans hwk.symm.le
    · exact mul_le_restrictedDistProd A B I u v

/-- Bit-partition set `I_l = {k ∈ Fin n | bit_l(k) = 1}` (`main.tex:351`). -/
def bitSet (n l : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ k.val.testBit l

theorem mem_bitSet {n l : ℕ} {k : Fin n} : k ∈ bitSet n l ↔ k.val.testBit l = true := by
  simp [bitSet]

/-- Binary reconstruction identity: summing `2^l` over set bits `l < B` recovers any `x < 2^B`. -/
private theorem sum_testBit_two_pow :
    ∀ (B x : ℕ), x < 2 ^ B →
      (∑ l ∈ Finset.range B, if x.testBit l then 2 ^ l else 0) = x
  | 0, x, hx => by
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero] at hx ⊢
    omega
  | B + 1, x, hx => by
    rw [Finset.sum_range_succ']
    have hdiv : x / 2 < 2 ^ B := by
      rw [pow_succ'] at hx
      omega
    have ih := sum_testBit_two_pow B (x / 2) hdiv
    have hshift :
        (∑ l ∈ Finset.range B, if x.testBit (l + 1) then 2 ^ (l + 1) else 0) =
          2 * ∑ l ∈ Finset.range B, if (x / 2).testBit l then 2 ^ l else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [hshift, ih, pow_zero, Nat.testBit_zero]
    have hmod : (if decide (x % 2 = 1) = true then 1 else 0) = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [hmod]
    omega

/-- Deterministic unique-witness bit-by-bit recovery value (`main.tex:354-356`), running
`⌈log₂ n⌉ + 1` restricted distance products. -/
noncomputable def uniqueWitnessVal {n : ℕ} (A B : Matrix (Fin n) (Fin n) (MinTropical R))
    (u v : Fin n) : ℕ := by
  classical
  exact ∑ l ∈ Finset.range (Nat.clog 2 n + 1),
    if restrictedDistProd A B (bitSet n l) u v = (A * B) u v then 2 ^ l else 0

/-- **Correctness of the deterministic unique-witness algorithm (`main.tex:348-356`, Zwick 2002).**
If `(u, v)` has a finite distance-product entry and a unique witness `k*`, then `uniqueWitnessVal`
recovers `k*.val` exactly in `⌈log₂ n⌉ + 1` restricted distance products. -/
theorem uniqueWitnessVal_eq_of_unique {n : ℕ} (A B : Matrix (Fin n) (Fin n) (MinTropical R))
    {u v kstar : Fin n} (hfin : (A * B) u v ≠ 0) (hw : IsWitness A B u v kstar)
    (huniq : ∀ k : Fin n, IsWitness A B u v k → k = kstar) :
    uniqueWitnessVal A B u v = kstar.val := by
  classical
  have hterm : ∀ l : ℕ,
      (restrictedDistProd A B (bitSet n l) u v = (A * B) u v) ↔ kstar.val.testBit l = true := by
    intro l
    rw [restrictedDistProd_eq_mul_iff A B (bitSet n l) hfin]
    constructor
    · rintro ⟨k, hk, hwk⟩
      rw [huniq k hwk] at hk
      exact mem_bitSet.1 hk
    · intro hbit
      exact ⟨kstar, mem_bitSet.2 hbit, hw⟩
  have hsum : uniqueWitnessVal A B u v =
      ∑ l ∈ Finset.range (Nat.clog 2 n + 1), if kstar.val.testBit l then 2 ^ l else 0 := by
    rw [uniqueWitnessVal]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : kstar.val.testBit l = true
    · have hl : restrictedDistProd A B (bitSet n l) u v = (A * B) u v := (hterm l).2 h
      simp [h, hl]
    · have hl : restrictedDistProd A B (bitSet n l) u v ≠ (A * B) u v :=
        fun h' ↦ h ((hterm l).1 h')
      simp [h, hl]
  rw [hsum]
  apply sum_testBit_two_pow
  have hlt : kstar.val < 2 ^ Nat.clog 2 n :=
    lt_of_lt_of_le kstar.isLt (Nat.le_pow_clog (by omega) n)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

/-- Sharpness counterexample showing why unique-witness bit extraction fails when multiple
witnesses exist (`main.tex:358`): with witnesses `k₁ = 1` (`01₂`) and `k₂ = 2` (`10₂`), bit
extraction returns `3` (`11₂`), which is not a witness. -/
theorem uniqueWitnessVal_nonunique_counterexample :
    ∃ A B : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℕ)),
      IsWitness A B 0 0 1 ∧
      IsWitness A B 0 0 2 ∧
      uniqueWitnessVal A B 0 0 = 3 ∧
      ¬ IsWitness A B 0 0 3 := by
  let A : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℕ)) :=
    Matrix.of fun u k ↦
      if u = 0 ∧ (k = 1 ∨ k = 2) then trop (1 : WithTop ℕ) else 0
  let B : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℕ)) :=
    Matrix.of fun k v ↦
      if v = 0 ∧ (k = 1 ∨ k = 2) then trop (1 : WithTop ℕ) else 0
  have hmul : (A * B) 0 0 = trop (2 : WithTop ℕ) := by decide
  have hw1 : IsWitness A B 0 0 1 := by
    rw [isWitness_iff, hmul]
    decide
  have hw2 : IsWitness A B 0 0 2 := by
    rw [isWitness_iff, hmul]
    decide
  have hnot3 : ¬ IsWitness A B 0 0 3 := by
    rw [isWitness_iff, hmul]
    decide
  have hval : uniqueWitnessVal A B 0 0 = 3 := by
    classical
    have hclog : Nat.clog 2 4 = 2 := by decide
    have h0 : restrictedDistProd A B (bitSet 4 0) 0 0 = (A * B) 0 0 := by decide
    have h1 : restrictedDistProd A B (bitSet 4 1) 0 0 = (A * B) 0 0 := by decide
    have h2 : restrictedDistProd A B (bitSet 4 2) 0 0 ≠ (A * B) 0 0 := by decide
    rw [uniqueWitnessVal, hclog]
    simp [Finset.sum_range_succ, h0, h1, h2]
  exact ⟨A, B, hw1, hw2, hval, hnot3⟩

end UniqueWitness

/-! ### Randomized General Witness Algorithm & Hypergeometric Isolation (`main.tex:358-361`) -/

section RandomizedWitness

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]

/-- Unique-witness bit extraction restricted to a sampled subset `R_s ⊆ Fin n` (`main.tex:360`). -/
noncomputable def uniqueWitnessOnSubset {n : ℕ} (A B : Matrix (Fin n) (Fin n) (MinTropical R))
    (Rs : Finset (Fin n)) (u v : Fin n) : ℕ := by
  classical
  exact ∑ l ∈ Finset.range (Nat.clog 2 n + 1),
    if restrictedDistProd A B (Rs ∩ bitSet n l) u v = (A * B) u v then 2 ^ l else 0

/-- If the sampled subset `Rs` intersects the witness set of `(u, v)` in a unique element
`kstar`, then `uniqueWitnessOnSubset` recovers `kstar.val` exactly (`main.tex:360-361`). -/
theorem uniqueWitnessOnSubset_eq_of_unique_inter {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical R)) (Rs : Finset (Fin n)) {u v kstar : Fin n}
    (hfin : (A * B) u v ≠ 0) (hkR : kstar ∈ Rs) (hw : IsWitness A B u v kstar)
    (huniq : ∀ k ∈ Rs, IsWitness A B u v k → k = kstar) :
    uniqueWitnessOnSubset A B Rs u v = kstar.val := by
  classical
  have hterm : ∀ l : ℕ,
      (restrictedDistProd A B (Rs ∩ bitSet n l) u v = (A * B) u v) ↔
        kstar.val.testBit l = true := by
    intro l
    rw [restrictedDistProd_eq_mul_iff A B (Rs ∩ bitSet n l) hfin]
    constructor
    · rintro ⟨k, hk, hwk⟩
      rw [Finset.mem_inter] at hk
      rw [huniq k hk.1 hwk] at hk
      exact mem_bitSet.1 hk.2
    · intro hbit
      exact ⟨kstar, Finset.mem_inter.2 ⟨hkR, mem_bitSet.2 hbit⟩, hw⟩
  have hsum : uniqueWitnessOnSubset A B Rs u v =
      ∑ l ∈ Finset.range (Nat.clog 2 n + 1), if kstar.val.testBit l then 2 ^ l else 0 := by
    rw [uniqueWitnessOnSubset]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : kstar.val.testBit l = true
    · have hl : restrictedDistProd A B (Rs ∩ bitSet n l) u v = (A * B) u v := (hterm l).2 h
      simp [h, hl]
    · have hl : restrictedDistProd A B (Rs ∩ bitSet n l) u v ≠ (A * B) u v :=
        fun h' ↦ h ((hterm l).1 h')
      simp [h, hl]
  rw [hsum]
  apply sum_testBit_two_pow
  have hlt : kstar.val < 2 ^ Nat.clog 2 n :=
    lt_of_lt_of_le kstar.isLt (Nat.le_pow_clog (by omega) n)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

/-- Single verified witness extraction step on subset `Rs`: computes `w' = uniqueWitnessOnSubset`
and verifies `c_{uv} = A[u, w'] + B[w', v]` (`main.tex:361`). -/
noncomputable def verifiedWitnessStep {n : ℕ} (A B : Matrix (Fin n) (Fin n) (MinTropical R))
    (Rs : Finset (Fin n)) (u v : Fin n) : Option (Fin n) := by
  classical
  let w := uniqueWitnessOnSubset A B Rs u v
  exact if hw : w < n then
    let k : Fin n := ⟨w, hw⟩
    if (A * B) u v = A u k * B k v then some k else none
  else none

/-- Iterated verified witness search across a list of sampled subsets (`main.tex:359-361`). -/
noncomputable def verifiedWitnessSearch {n : ℕ} (A B : Matrix (Fin n) (Fin n) (MinTropical R)) :
    List (Finset (Fin n)) → Fin n → Fin n → Option (Fin n)
  | [], _, _ => none
  | Rs :: rest, u, v =>
    match verifiedWitnessStep A B Rs u v with
    | some k => some k
    | none => verifiedWitnessSearch A B rest u v

/-- **Zero false positives (`main.tex:361`).** Any candidate returned by `verifiedWitnessSearch`
is guaranteed to be a valid witness for `(A * B) u v`. -/
theorem verifiedWitnessSearch_sound {n : ℕ} (A B : Matrix (Fin n) (Fin n) (MinTropical R))
    (samples : List (Finset (Fin n))) {u v k : Fin n}
    (h : verifiedWitnessSearch A B samples u v = some k) :
    IsWitness A B u v k := by
  induction samples with
  | nil => simp [verifiedWitnessSearch] at h
  | cons Rs rest ih =>
    rw [verifiedWitnessSearch] at h
    cases hstep : verifiedWitnessStep A B Rs u v with
    | none =>
      rw [hstep] at h
      exact ih h
    | some k' =>
      rw [hstep] at h
      injection h with hkk
      subst hkk
      classical
      simp only [verifiedWitnessStep] at hstep
      split_ifs at hstep with hlt hcheck
      · injection hstep with hEq
        rw [← hEq]
        exact hcheck

/-- **Deterministic isolation completeness (`main.tex:360-361`).** Whenever any sampled subset
`Rs ∈ samples` intersects the witness set of `(u, v)` in a unique element (for finite
`(A * B) u v`), `verifiedWitnessSearch` is guaranteed to return a valid witness. -/
theorem verifiedWitnessSearch_complete_of_isolated {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MinTropical R)) (samples : List (Finset (Fin n)))
    {u v : Fin n} (hfin : (A * B) u v ≠ 0)
    (hiso : ∃ Rs ∈ samples, ∃ kstar ∈ Rs, IsWitness A B u v kstar ∧
      ∀ k ∈ Rs, IsWitness A B u v k → k = kstar) :
    ∃ k : Fin n, verifiedWitnessSearch A B samples u v = some k ∧ IsWitness A B u v k := by
  induction samples with
  | nil =>
    rcases hiso with ⟨_, hmem, _⟩
    simp at hmem
  | cons Rs rest ih =>
    rw [verifiedWitnessSearch]
    cases hstep : verifiedWitnessStep A B Rs u v with
    | some k =>
      have hwk : IsWitness A B u v k :=
        verifiedWitnessSearch_sound A B [Rs] (by simp [verifiedWitnessSearch, hstep])
      exact ⟨k, rfl, hwk⟩
    | none =>
      rcases hiso with ⟨R', hmem, kstar, hkR, hw, huniq⟩
      rcases List.mem_cons.1 hmem with rfl | hrest
      · exfalso
        have hval := uniqueWitnessOnSubset_eq_of_unique_inter A B R' hfin hkR hw huniq
        classical
        simp only [verifiedWitnessStep, hval, kstar.isLt, ↓reduceDIte, Fin.eta] at hstep
        have hw' : (A * B) u v = A u kstar * B kstar v := hw
        simp [hw'] at hstep
      · exact ih ⟨R', hrest, kstar, hkR, hw, huniq⟩

/-- The family of `q`-element subsets of `Fin m` that intersect `S` in a unique element. -/
def isolatingSubsets (m q : ℕ) (S : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  (Finset.univ.powersetCard q).filter fun Rs ↦ (Rs ∩ S).card = 1

/-- **Exact hypergeometric isolation count.** For `1 ≤ q`, the number of `q`-subsets of `Fin m`
intersecting `S` in exactly one element equals `|S| * choose (m - |S|) (q - 1)`. -/
theorem card_isolatingSubsets {m q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin m)) :
    (isolatingSubsets m q S).card = S.card * (m - S.card).choose (q - 1) := by
  let comp : Finset (Fin m) := Finset.univ \ S
  have hcomp_card : comp.card = m - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hbij : (S ×ˢ comp.powersetCard (q - 1)).card = (isolatingSubsets m q S).card := by
    refine Finset.card_bij (fun p _ ↦ insert p.1 p.2) ?_ ?_ ?_
    · rintro ⟨a, T⟩ hp
      rcases Finset.mem_product.1 hp with ⟨haS, hT⟩
      rcases Finset.mem_powersetCard.1 hT with ⟨hTsub, hTcard⟩
      have haT : a ∉ T := fun ha ↦ (Finset.mem_sdiff.1 (hTsub ha)).2 haS
      have hcard : (insert a T).card = q := by
        rw [Finset.card_insert_of_notMem haT, hTcard]
        omega
      have hinter : insert a T ∩ S = {a} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hxT, hxS⟩
          · rfl
          · exact absurd hxS (Finset.mem_sdiff.1 (hTsub hxT)).2
        · rintro rfl
          exact ⟨Or.inl rfl, haS⟩
      exact Finset.mem_filter.2
        ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩, by rw [hinter]; simp⟩
    · rintro ⟨a₁, T₁⟩ hp₁ ⟨a₂, T₂⟩ hp₂ heq
      rcases Finset.mem_product.1 hp₁ with ⟨ha₁S, hT₁⟩
      rcases Finset.mem_product.1 hp₂ with ⟨ha₂S, hT₂⟩
      rcases Finset.mem_powersetCard.1 hT₁ with ⟨hT₁sub, _⟩
      rcases Finset.mem_powersetCard.1 hT₂ with ⟨hT₂sub, _⟩
      have hinter₁ : insert a₁ T₁ ∩ S = {a₁} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_right fun hxT ↦
          (Finset.mem_sdiff.1 (hT₁sub hxT)).2 hxS, ?_⟩
        rintro rfl
        exact ⟨Or.inl rfl, ha₁S⟩
      have hinter₂ : insert a₂ T₂ ∩ S = {a₂} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_right fun hxT ↦
          (Finset.mem_sdiff.1 (hT₂sub hxT)).2 hxS, ?_⟩
        rintro rfl
        exact ⟨Or.inl rfl, ha₂S⟩
      have haeq : a₁ = a₂ := Finset.singleton_injective (by rw [← hinter₁, heq, hinter₂])
      subst haeq
      have ha₁T₁ : a₁ ∉ T₁ := fun h ↦ (Finset.mem_sdiff.1 (hT₁sub h)).2 ha₁S
      have ha₁T₂ : a₁ ∉ T₂ := fun h ↦ (Finset.mem_sdiff.1 (hT₂sub h)).2 ha₁S
      have hTeq : T₁ = T₂ := by
        have := congrArg (fun s ↦ s.erase a₁) heq
        simpa only [Finset.erase_insert ha₁T₁, Finset.erase_insert ha₁T₂] using this
      exact Prod.ext rfl hTeq
    · intro Rs hRs
      rcases Finset.mem_filter.1 hRs with ⟨hRcard, hinter_card⟩
      rcases Finset.mem_powersetCard.1 hRcard with ⟨_, hqR⟩
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hinter_card
      have haRS : a ∈ Rs ∩ S := ha_eq ▸ Finset.mem_singleton_self a
      have haR : a ∈ Rs := (Finset.mem_inter.1 haRS).1
      have haS : a ∈ S := (Finset.mem_inter.1 haRS).2
      refine ⟨(a, Rs.erase a), Finset.mem_product.2 ⟨haS, Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_erase.1 hx with ⟨hxa, hxR⟩
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun hxS ↦ hxa ?_⟩
        have hxRS : x ∈ Rs ∩ S := Finset.mem_inter.2 ⟨hxR, hxS⟩
        rw [ha_eq, Finset.mem_singleton] at hxRS
        exact hxRS
      · rw [Finset.card_erase_of_mem haR, hqR]
      · exact Finset.insert_erase haR
  rw [← hbij, Finset.card_product, Finset.card_powersetCard, hcomp_card]

/-- Double-counting first moment of `|R ∩ S|` over `q`-subsets of `Fin m`. -/
private theorem sum_inter_card_powersetCard {m q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin m)) :
    (∑ Rs ∈ (Finset.univ : Finset (Fin m)).powersetCard q, (Rs ∩ S).card) =
      S.card * (m - 1).choose (q - 1) := by
  have hrew : ∀ Rs : Finset (Fin m), (Rs ∩ S).card = ∑ a ∈ S, if a ∈ Rs then 1 else 0 := by
    intro Rs
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext a
    simp [and_comm]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hfiber : ∀ a ∈ S,
      (∑ Rs ∈ (Finset.univ : Finset (Fin m)).powersetCard q, if a ∈ Rs then 1 else 0) =
        (m - 1).choose (q - 1) := by
    intro a _
    rw [Finset.sum_boole, Nat.cast_id]
    let comp : Finset (Fin m) := Finset.univ.erase a
    have hcomp : comp.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hbij :
        (comp.powersetCard (q - 1)).card =
          (((Finset.univ : Finset (Fin m)).powersetCard q).filter (fun Rs ↦ a ∈ Rs)).card := by
      refine Finset.card_bij (fun T _ ↦ insert a T) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_powersetCard.1 hT with ⟨hTsub, hTcard⟩
        have haT : a ∉ T := fun ha ↦ (Finset.mem_erase.1 (hTsub ha)).1 rfl
        exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem haT, hTcard]; omega⟩, Finset.mem_insert_self a T⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ :=
          fun ha ↦ (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT₁).1 ha)).1 rfl
        have ha₂ : a ∉ T₂ :=
          fun ha ↦ (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT₂).1 ha)).1 rfl
        have := congrArg (fun s ↦ s.erase a) heq
        simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · intro Rs hRs
        rcases Finset.mem_filter.1 hRs with ⟨hRcard, haR⟩
        rcases Finset.mem_powersetCard.1 hRcard with ⟨_, hqR⟩
        refine ⟨Rs.erase a, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, Finset.insert_erase haR⟩
        · intro x hx
          exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem haR, hqR]
    rw [← hbij, Finset.card_powersetCard, hcomp]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Double-counting second factorial moment `|R ∩ S| * (|R ∩ S| - 1)` over `q`-subsets of
`Fin m`. -/
private theorem sum_inter_card_falling_powersetCard {m q : ℕ} (hq : 2 ≤ q) (S : Finset (Fin m)) :
    (∑ Rs ∈ (Finset.univ : Finset (Fin m)).powersetCard q,
        (Rs ∩ S).card * ((Rs ∩ S).card - 1)) =
      S.card * (S.card - 1) * (m - 2).choose (q - 2) := by
  let P : Finset (Fin m × Fin m) := S.offDiag
  have hPcard : P.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hrew : ∀ Rs : Finset (Fin m),
      (Rs ∩ S).card * ((Rs ∩ S).card - 1) =
        ∑ p ∈ P, if p.1 ∈ Rs ∧ p.2 ∈ Rs then 1 else 0 := by
    intro Rs
    rw [Finset.sum_boole, Nat.cast_id]
    have hset : P.filter (fun p ↦ p.1 ∈ Rs ∧ p.2 ∈ Rs) = (Rs ∩ S).offDiag := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_inter]
      tauto
    rw [hset, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hfiber : ∀ p ∈ P,
      (∑ Rs ∈ (Finset.univ : Finset (Fin m)).powersetCard q,
          if p.1 ∈ Rs ∧ p.2 ∈ Rs then 1 else 0) =
        (m - 2).choose (q - 2) := by
    rintro ⟨a, b⟩ hp
    have hab : a ≠ b := (Finset.mem_offDiag.1 hp).2.2
    rw [Finset.sum_boole, Nat.cast_id]
    let comp : Finset (Fin m) := (Finset.univ.erase a).erase b
    have hcomp : comp.card = m - 2 := by
      have hbmem : b ∈ (Finset.univ : Finset (Fin m)).erase a :=
        Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hbij :
        (comp.powersetCard (q - 2)).card =
          (((Finset.univ : Finset (Fin m)).powersetCard q).filter
            (fun Rs ↦ a ∈ Rs ∧ b ∈ Rs)).card := by
      refine Finset.card_bij (fun T _ ↦ insert a (insert b T)) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_powersetCard.1 hT with ⟨hTsub, hTcard⟩
        have hbT : b ∉ T := fun hb ↦ (Finset.mem_erase.1 (hTsub hb)).1 rfl
        have haT : a ∉ T :=
          fun ha ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 (hTsub ha)).2).1 rfl
        have habT : a ∉ insert b T := by
          simp [hab, haT]
        exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem habT, Finset.card_insert_of_notMem hbT, hTcard]
          omega⟩, ⟨Finset.mem_insert_self a _,
            Finset.mem_insert_of_mem (Finset.mem_insert_self b T)⟩⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have hb₁ : b ∉ T₁ :=
          fun hb ↦ (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT₁).1 hb)).1 rfl
        have hb₂ : b ∉ T₂ :=
          fun hb ↦ (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT₂).1 hb)).1 rfl
        have ha₁ : a ∉ T₁ := fun ha ↦
          (Finset.mem_erase.1 (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT₁).1 ha)).2).1 rfl
        have ha₂ : a ∉ T₂ := fun ha ↦
          (Finset.mem_erase.1 (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT₂).1 ha)).2).1 rfl
        have hab₁ : a ∉ insert b T₁ := by simp [hab, ha₁]
        have hab₂ : a ∉ insert b T₂ := by simp [hab, ha₂]
        have h1 := congrArg (fun s ↦ (s.erase a).erase b) heq
        simpa only [Finset.erase_insert hab₁, Finset.erase_insert hab₂,
          Finset.erase_insert hb₁, Finset.erase_insert hb₂] using h1
      · intro Rs hRs
        rcases Finset.mem_filter.1 hRs with ⟨hRcard, haR, hbR⟩
        rcases Finset.mem_powersetCard.1 hRcard with ⟨_, hqR⟩
        have hbRa : b ∈ Rs.erase a := Finset.mem_erase.2 ⟨hab.symm, hbR⟩
        refine ⟨(Rs.erase a).erase b, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_erase.1 hx with ⟨hxb, hx'⟩
          rcases Finset.mem_erase.1 hx' with ⟨hxa, _⟩
          exact Finset.mem_erase.2 ⟨hxb, Finset.mem_erase.2 ⟨hxa, Finset.mem_univ x⟩⟩
        · rw [Finset.card_erase_of_mem hbRa, Finset.card_erase_of_mem haR, hqR]
          omega
        · rw [Finset.insert_erase hbRa, Finset.insert_erase haR]
    rw [← hbij, Finset.card_powersetCard, hcomp]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hPcard]

/-- Bonferroni lower bound on `isolatingSubsets` in `ℕ`. -/
private theorem bonferroni_isolatingSubsets {m q : ℕ} (hq : 2 ≤ q) (S : Finset (Fin m)) :
    S.card * (m - 1).choose (q - 1) ≤
      (isolatingSubsets m q S).card + S.card * (S.card - 1) * (m - 2).choose (q - 2) := by
  rw [← sum_inter_card_powersetCard (by omega) S,
    ← sum_inter_card_falling_powersetCard hq S]
  have hiso : (isolatingSubsets m q S).card =
      ∑ Rs ∈ (Finset.univ : Finset (Fin m)).powersetCard q,
        if (Rs ∩ S).card = 1 then 1 else 0 := by
    rw [isolatingSubsets, Finset.sum_boole, Nat.cast_id]
  rw [hiso, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Rs _
  have hpoint : ∀ x : ℕ, x ≤ (if x = 1 then 1 else 0) + x * (x - 1) := by
    intro x
    rcases x with _ | _ | k
    · simp
    · simp
    · have hne : k + 1 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, zero_add, Nat.add_sub_cancel]
      nlinarith
  exact hpoint (Rs ∩ S).card

/-- **Universal dyadic-scale isolation lower bound (`main.tex:358-360`).** For every `m ≥ 1` and
every nonempty witness set `S ⊆ Fin m`, there exists a scale `r ≤ ⌈log₂ m⌉` such that with
subset size `q = max 1 (m / 2^r)`, at least `1 / 16` of all `q`-element subsets of `Fin m`
isolate a unique element of `S`. -/
theorem exists_scale_isolation_prob_ge {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin m)}
    (hS : S.Nonempty) :
    ∃ r ≤ Nat.clog 2 m,
      let q := max 1 (m / 2 ^ r)
      1 ≤ q ∧ q ≤ m ∧
      (1 / 16 : ℝ) ≤ ((isolatingSubsets m q S).card : ℝ) / (m.choose q : ℝ) := by
  set d := S.card with hd_def
  have hd1 : 1 ≤ d := Finset.card_pos.2 hS
  by_cases hd_eq1 : d = 1
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hq : max 1 (m / 2 ^ 0) = m := by simp [Nat.max_eq_right hm]
    simp only [hq]
    refine ⟨hm, le_rfl, ?_⟩
    rw [card_isolatingSubsets hm S, ← hd_def, hd_eq1, one_mul, Nat.choose_self, Nat.choose_self]
    norm_num
  · by_cases hlarge : m < 4 * d
    · refine ⟨Nat.clog 2 m, le_rfl, ?_⟩
      have hdiv : m / 2 ^ Nat.clog 2 m ≤ 1 := by
        have hle := Nat.le_pow_clog (by omega : 1 < 2) m
        exact Nat.div_le_of_le_mul (by omega)
      have hq : max 1 (m / 2 ^ Nat.clog 2 m) = 1 := by omega
      simp only [hq]
      refine ⟨le_rfl, hm, ?_⟩
      rw [card_isolatingSubsets le_rfl S, ← hd_def, Nat.sub_self, Nat.choose_zero_right, mul_one,
        Nat.choose_one_right]
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [div_le_div_iff₀ (by norm_num) hmpos]
      have : (m : ℝ) < 4 * (d : ℝ) := by exact_mod_cast hlarge
      linarith
    · push Not at hlarge
      have hd2 : 2 ≤ d := by omega
      let r := Nat.clog 2 (2 * d)
      have hr_le : r ≤ Nat.clog 2 m := Nat.clog_mono_right 2 (by omega)
      have h2d_le : 2 * d ≤ 2 ^ r := Nat.le_pow_clog (by omega) (2 * d)
      have hr_pos : 1 ≤ r := by
        have h1 : 1 < 2 * d := by omega
        have h0 : r ≠ 0 := by
          intro hr0
          rw [hr0, pow_zero] at h2d_le
          omega
        omega
      have hpow_lt : 2 ^ r < 4 * d := by
        have hpred : 2 ^ (r - 1) < 2 * d := by
          by_contra hge
          push Not at hge
          have hle : r ≤ r - 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 hge
          omega
        have hstep : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ']
        omega
      have hpow_le_m : 2 ^ r ≤ m := by omega
      let q := m / 2 ^ r
      have hq1 : 1 ≤ q := Nat.div_pos hpow_le_m (by positivity)
      have hqm : q ≤ m := Nat.div_le_self m (2 ^ r)
      have hqmax : max 1 (m / 2 ^ r) = q := Nat.max_eq_right hq1
      refine ⟨r, hr_le, ?_⟩
      simp only [hqmax]
      refine ⟨hq1, hqm, ?_⟩
      have hdq_ub : 2 * (d * q) ≤ m := by
        have h1 : 2 ^ r * q ≤ m := Nat.mul_div_le m (2 ^ r)
        nlinarith
      have hdq_lb : m < 8 * (d * q) := by
        have h1 : m < 2 ^ r * (q + 1) := by
          have hrem := Nat.mod_lt m (by positivity : 0 < 2 ^ r)
          have hdm : 2 ^ r * q + m % 2 ^ r = m := Nat.div_add_mod m (2 ^ r)
          nlinarith
        nlinarith
      by_cases hq_eq1 : q = 1
      · rw [hq_eq1, card_isolatingSubsets le_rfl S, ← hd_def, Nat.sub_self, Nat.choose_zero_right,
          mul_one, Nat.choose_one_right]
        have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        rw [div_le_div_iff₀ (by norm_num) hmpos]
        have : (m : ℝ) < 8 * (d : ℝ) := by exact_mod_cast (by simpa [hq_eq1] using hdq_lb)
        linarith
      · have hq2 : 2 ≤ q := by omega
        have hm2 : 2 ≤ m := by omega
        have hbonf := bonferroni_isolatingSubsets hq2 S
        rw [← hd_def] at hbonf
        have hch1 : m * (m - 1).choose (q - 1) = q * m.choose q := by
          have := Nat.add_one_mul_choose_eq (m - 1) (q - 1)
          rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hq1] at this
          linarith
        have hch2 : (m - 1) * (m - 2).choose (q - 2) = (q - 1) * (m - 1).choose (q - 1) := by
          have := Nat.add_one_mul_choose_eq (m - 2) (q - 2)
          have hm1 : m - 2 + 1 = m - 1 := by omega
          have hq1' : q - 2 + 1 = q - 1 := by omega
          rw [hm1, hq1'] at this
          linarith
        have hchoose_pos : 0 < m.choose q := Nat.choose_pos hqm
        have hnat_ineq :
            d * (m - 1) * (m - 1).choose (q - 1) ≤
              (m - 1) * (isolatingSubsets m q S).card +
                d * (d - 1) * (q - 1) * (m - 1).choose (q - 1) := by
          have hmul := Nat.mul_le_mul_left (m - 1) hbonf
          rw [Nat.mul_add] at hmul
          calc d * (m - 1) * (m - 1).choose (q - 1)
              = (m - 1) * (d * (m - 1).choose (q - 1)) := by ring
            _ ≤ (m - 1) * (isolatingSubsets m q S).card +
                (m - 1) * (d * (d - 1) * (m - 2).choose (q - 2)) := hmul
            _ = (m - 1) * (isolatingSubsets m q S).card +
                d * (d - 1) * ((m - 1) * (m - 2).choose (q - 2)) := by ring
            _ = (m - 1) * (isolatingSubsets m q S).card +
                d * (d - 1) * (q - 1) * (m - 1).choose (q - 1) := by rw [hch2]; ring
        have hhalf : 2 * ((d - 1) * (q - 1)) ≤ m - 1 := by
          have h1 : (d - 1) * (q - 1) + d + q = d * q + 1 := by
            zify [hd1, hq1]
            ring
          omega
        have hnat_half :
            d * (m - 1) * (m - 1).choose (q - 1) ≤
              2 * ((m - 1) * (isolatingSubsets m q S).card) := by
          have hsub : 2 * (d * (d - 1) * (q - 1)) ≤ d * (m - 1) := by
            calc 2 * (d * (d - 1) * (q - 1))
                = d * (2 * ((d - 1) * (q - 1))) := by ring
              _ ≤ d * (m - 1) := Nat.mul_le_mul_left d hhalf
          have := Nat.mul_le_mul_left 2 hnat_ineq
          have : 2 * (d * (d - 1) * (q - 1) * (m - 1).choose (q - 1)) ≤
              d * (m - 1) * (m - 1).choose (q - 1) := by
            calc 2 * (d * (d - 1) * (q - 1) * (m - 1).choose (q - 1))
                = 2 * (d * (d - 1) * (q - 1)) * (m - 1).choose (q - 1) := by ring
              _ ≤ d * (m - 1) * (m - 1).choose (q - 1) := Nat.mul_le_mul_right _ hsub
          omega
        have hnat_final :
            m * (m - 1) * m.choose q ≤
              16 * m * (m - 1) * (isolatingSubsets m q S).card := by
          have hstep1 :
              m * (d * (m - 1) * (m - 1).choose (q - 1)) ≤
                m * (2 * ((m - 1) * (isolatingSubsets m q S).card)) :=
            Nat.mul_le_mul_left m hnat_half
          have hlhs : m * (d * (m - 1) * (m - 1).choose (q - 1)) =
              (d * q) * (m - 1) * m.choose q := by
            calc m * (d * (m - 1) * (m - 1).choose (q - 1))
                = d * (m - 1) * (m * (m - 1).choose (q - 1)) := by ring
              _ = d * (m - 1) * (q * m.choose q) := by rw [hch1]
              _ = (d * q) * (m - 1) * m.choose q := by ring
          rw [hlhs] at hstep1
          have hstep2 : m * (m - 1) * m.choose q ≤ 8 * ((d * q) * (m - 1) * m.choose q) := by
            calc m * (m - 1) * m.choose q
                ≤ (8 * (d * q)) * (m - 1) * m.choose q :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdq_lb.le)
              _ = 8 * ((d * q) * (m - 1) * m.choose q) := by ring
          calc m * (m - 1) * m.choose q
              ≤ 8 * ((d * q) * (m - 1) * m.choose q) := hstep2
            _ ≤ 8 * (m * (2 * ((m - 1) * (isolatingSubsets m q S).card))) :=
                Nat.mul_le_mul_left 8 hstep1
            _ = 16 * m * (m - 1) * (isolatingSubsets m q S).card := by ring
        have hcancel : m.choose q ≤ 16 * (isolatingSubsets m q S).card := by
          have hpos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
          have hrew : (m * (m - 1)) * m.choose q ≤
              (m * (m - 1)) * (16 * (isolatingSubsets m q S).card) := by
            linarith
          exact Nat.le_of_mul_le_mul_left hrew hpos
        have hch_real : (0 : ℝ) < (m.choose q : ℝ) := by exact_mod_cast hchoose_pos
        rw [div_le_div_iff₀ (by norm_num) hch_real]
        have hcast : (m.choose q : ℝ) ≤ 16 * ((isolatingSubsets m q S).card : ℝ) := by
          exact_mod_cast hcancel
        linarith

/-- **Multi-trial failure probability amplification and union bound (`main.tex:358-360`).**
If each of `n^2` matrix entries has single-trial isolation probability at least `1 / 16` at its
matching dyadic scale, then across `s` independent uniform trials per scale the union-bound
failure probability over all `n^2` entries is at most `n^2 * (15 / 16)^s`. Moreover, for
`n ≥ 2` and `s ≥ 48 * ⌈log n⌉`, this failure probability is at most `1 / n`. -/
theorem randomized_witness_union_bound {n s : ℕ} (hn : 2 ≤ n)
    (hs : 48 * Nat.ceil (Real.log (n : ℝ)) ≤ s) :
    (n : ℝ) ^ 2 * (15 / 16 : ℝ) ^ s ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1516 : (15 / 16 : ℝ) ≤ Real.exp (- (1 / 16 : ℝ)) := by
    have := Real.add_one_le_exp (- (1 / 16 : ℝ))
    linarith
  have hpow_le : (15 / 16 : ℝ) ^ s ≤ (15 / 16 : ℝ) ^ (48 * Nat.ceil (Real.log (n : ℝ))) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have hstep : (15 / 16 : ℝ) ^ (48 * Nat.ceil (Real.log (n : ℝ))) ≤
      Real.exp (- (3 : ℝ) * Real.log (n : ℝ)) := by
    calc (15 / 16 : ℝ) ^ (48 * Nat.ceil (Real.log (n : ℝ)))
        ≤ (Real.exp (- (1 / 16 : ℝ))) ^ (48 * Nat.ceil (Real.log (n : ℝ))) :=
          pow_le_pow_left₀ (by norm_num) h1516 _
      _ = Real.exp (((48 * Nat.ceil (Real.log (n : ℝ)) : ℕ) : ℝ) * (- (1 / 16 : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (- (3 : ℝ) * Real.log (n : ℝ)) := by
          apply Real.exp_le_exp.2
          have hceil : Real.log (n : ℝ) ≤ (Nat.ceil (Real.log (n : ℝ)) : ℝ) := Nat.le_ceil _
          push_cast
          linarith
  have hexp_eq : Real.exp (- (3 : ℝ) * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 3 := by
    rw [show - (3 : ℝ) * Real.log (n : ℝ) = - (3 * Real.log (n : ℝ)) by ring, Real.exp_neg,
      show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
  calc (n : ℝ) ^ 2 * (15 / 16 : ℝ) ^ s
      ≤ (n : ℝ) ^ 2 * (15 / 16 : ℝ) ^ (48 * Nat.ceil (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ (n : ℝ) ^ 2 * Real.exp (- (3 : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3) := by rw [hexp_eq]
    _ = 1 / (n : ℝ) := by
        have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [hne]

end RandomizedWitness

/-! ### Path Reconstruction, Cycle Backtracking & Profit Recovery (`main.tex:340-346, 362-366`) -/

section CycleBacktracking

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V : Type u}

/-- Follow successor matrix `succ` for up to `fuel` steps from `u` to `v` (`main.tex:340`). -/
def reconstructPath [DecidableEq V] (succ : Matrix V V V) : ℕ → V → V → List V
  | 0, _, _ => []
  | fuel + 1, u, v =>
    if u = v then [] else
      let k := succ u v
      k :: reconstructPath succ fuel k v

/-- **Path reconstruction from repeated-squaring midpoint witness matrices (`main.tex:342-345`).**
Works for ALL nonnegative-weight graphs (including zero-weight edges such as `w_e^IV = 0`):
recursively splits a `2^(t+1)`-hop distance entry `(u, v)` at its witness `k = Wits t u v`. -/
def reconstructSquaringWalk [DecidableEq V] (Wits : ℕ → Matrix V V V) : ℕ → V → V → List V
  | 0, u, v => if u = v then [] else [v]
  | t + 1, u, v =>
    let k := Wits t u v
    reconstructSquaringWalk Wits t u k ++ reconstructSquaringWalk Wits t k v

/-- **Correctness of midpoint-witness walk reconstruction (`main.tex:342-345`).**
If `Wits t` is a witness matrix for the squaring step
`((1 + W) ^ 2^t) * ((1 + W) ^ 2^t) = (1 + W) ^ 2^(t+1)` and `W` has no negative cycles, then
`reconstructSquaringWalk Wits t u v` returns a walk from `u` to `v` of exact weight
`((1 + W) ^ 2^t) u v` whenever that entry is finite. -/
theorem reconstructSquaringWalk_correct [Fintype V] [DecidableEq V]
    {W : Matrix V V (MinTropical R)} (hW : NoNegCycle W) (Wits : ℕ → Matrix V V V)
    (hWits : ∀ t : ℕ, IsWitnessMatrix ((1 + W) ^ (2 ^ t)) ((1 + W) ^ (2 ^ t)) (Wits t)) :
    ∀ (t : ℕ) (u v : V), (((1 + W) ^ (2 ^ t)) : Matrix V V (MinTropical R)) u v ≠ 0 →
      (reconstructSquaringWalk Wits t u v).getLastD u = v ∧
      walkWeight W u (reconstructSquaringWalk Wits t u v) =
        (((1 + W) ^ (2 ^ t)) : Matrix V V (MinTropical R)) u v
  | 0, u, v, _ => by
    simp only [reconstructSquaringWalk, pow_zero, pow_one]
    rw [one_add_eq_withOneDiag hW]
    by_cases huv : u = v
    · subst huv
      simp [withOneDiag]
    · simp [huv, withOneDiag]
  | t + 1, u, v, hfin => by
    let k := Wits t u v
    have hpow : ((1 + W) ^ (2 ^ (t + 1)) : Matrix V V (MinTropical R)) =
        (1 + W) ^ (2 ^ t) * (1 + W) ^ (2 ^ t) := by
      rw [pow_succ, mul_two, pow_add]
    have hwk : (((1 + W) ^ (2 ^ (t + 1))) : Matrix V V (MinTropical R)) u v =
        (((1 + W) ^ (2 ^ t)) : Matrix V V (MinTropical R)) u k *
        (((1 + W) ^ (2 ^ t)) : Matrix V V (MinTropical R)) k v := by
      rw [hpow]
      exact hWits t u v
    have hfin1 : (((1 + W) ^ (2 ^ t)) : Matrix V V (MinTropical R)) u k ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hwk
      exact hfin hwk
    have hfin2 : (((1 + W) ^ (2 ^ t)) : Matrix V V (MinTropical R)) k v ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hwk
      exact hfin hwk
    obtain ⟨hlast1, hw1⟩ := reconstructSquaringWalk_correct hW Wits hWits t u k hfin1
    obtain ⟨hlast2, hw2⟩ := reconstructSquaringWalk_correct hW Wits hWits t k v hfin2
    simp only [reconstructSquaringWalk]
    refine ⟨?_, ?_⟩
    · rw [List.getLastD_append, hlast1, hlast2]
    · rw [walkWeight_append, hlast1, hw1, hw2, ← hwk]

/-- **Successor-matrix path reconstruction for strictly positive weights (`main.tex:340`).**
When every edge weight is strictly positive (`W a b = 0 ∨ 1 < W a b`) and `D` is the exact
shortest-distance matrix with successor matrix `succ`, following `succ` from `u` to `v` for at
most `card V` steps produces a simple (`Nodup`) shortest path from `u` to `v` of exact weight
`D u v`. -/
theorem reconstructPath_correct_of_pos [Fintype V] [DecidableEq V]
    {W D : Matrix V V (MinTropical R)} {succ : Matrix V V V}
    (hpos : ∀ a b : V, W a b = 0 ∨ 1 < W a b)
    (hDdiag : ∀ u : V, D u u = 1)
    (hsucc : IsSuccessorMatrix W D succ)
    {u v : V} (hfin : D u v ≠ 0) :
    (u :: reconstructPath succ (Fintype.card V) u v).Nodup ∧
    (reconstructPath succ (Fintype.card V) u v).getLastD u = v ∧
    walkWeight W u (reconstructPath succ (Fintype.card V) u v) = D u v := by
  have hstep_lt : ∀ a b : V, a ≠ b → D a b ≠ 0 →
      D (succ a b) b < D a b ∧ D (succ a b) b ≠ 0 := by
    intro a b hab hfab
    have heq := hsucc a b hab hfab
    have hWne : W a (succ a b) ≠ 0 := fun h0 ↦ hfab (by rw [heq, h0, zero_mul])
    have hDne : D (succ a b) b ≠ 0 := fun h0 ↦ hfab (by rw [heq, h0, mul_zero])
    have hWgt : 1 < W a (succ a b) := (hpos a (succ a b)).resolve_left hWne
    have hDuntrop : untrop (D (succ a b) b) ≠ ⊤ := fun htop ↦
      hDne (untrop_injective (by simpa only [untrop_zero] using htop))
    refine ⟨?_, hDne⟩
    rw [heq, ← untrop_lt_iff, untrop_mul]
    rw [← untrop_lt_iff] at hWgt
    have hlt := (add_lt_add_iff_left_of_ne_top hDuntrop).2 hWgt
    simpa [untrop_one] using hlt
  have haux : ∀ (fuel : ℕ) (a : V), D a v ≠ 0 →
      (a :: reconstructPath succ fuel a v).Nodup ∧
      (∀ w ∈ reconstructPath succ fuel a v, D w v < D a v) ∧
      ((reconstructPath succ fuel a v).length = fuel ∨
        ((reconstructPath succ fuel a v).getLastD a = v ∧
          walkWeight W a (reconstructPath succ fuel a v) = D a v)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro a _
      simp [reconstructPath]
    | succ fuel ih =>
      intro a hfa
      by_cases hav : a = v
      · subst hav
        refine ⟨by simp [reconstructPath], by simp [reconstructPath], Or.inr ?_⟩
        simp [reconstructPath, hDdiag]
      · obtain ⟨hlt, hfk⟩ := hstep_lt a v hav hfa
        obtain ⟨hnd, hlt_all, hterm⟩ := ih (succ a v) hfk
        have ha_not_mem : a ∉ succ a v :: reconstructPath succ fuel (succ a v) v := by
          intro hmem
          rcases List.mem_cons.1 hmem with heq | htail
          · exact lt_irrefl (D a v) (by simpa only [← heq] using hlt)
          · exact lt_irrefl _ ((hlt_all a htail).trans hlt)
        refine ⟨?_, ?_, ?_⟩
        · simpa [reconstructPath, hav] using List.nodup_cons.2 ⟨ha_not_mem, hnd⟩
        · intro w hw
          simp only [reconstructPath, hav, ↓reduceIte, List.mem_cons] at hw
          rcases hw with rfl | htail
          · exact hlt
          · exact (hlt_all w htail).trans hlt
        · rcases hterm with hlen | ⟨hlast, hw⟩
          · exact Or.inl (by simp [reconstructPath, hav, hlen])
          · refine Or.inr ⟨?_, ?_⟩
            · simp only [reconstructPath, hav, ↓reduceIte, List.getLastD_cons]
              exact hlast
            · simp only [reconstructPath, hav, ↓reduceIte, walkWeight_cons, hw]
              exact (hsucc a v hav hfa).symm
  obtain ⟨hnd, _, hterm⟩ := haux (Fintype.card V) u hfin
  rcases hterm with hlen | ⟨hlast, hw⟩
  · exfalso
    have hcard := hnd.length_le_card
    simp only [List.length_cons, hlen] at hcard
    omega
  · exact ⟨hnd, hlast, hw⟩

/-- Reconstruct a closed walk in `G` from a triangle `(x^1, y^2, z^3)` in `G'` using
reconstructed shortest paths `p₁ : x ↝ y` and `p₂ : z ↝ x` (`main.tex:344-345, 362`). -/
def reconstructCycleFromTriangle (p₁ : List V) (z : V) (p₂ : List V) : List V :=
  p₁ ++ z :: p₂

theorem reconstructCycleFromTriangle_eq (p₁ : List V) (z : V) (p₂ : List V) :
    reconstructCycleFromTriangle p₁ z p₂ = p₁ ++ z :: p₂ := by
  rfl

/-- **End-to-end cycle reconstruction and arbitrage verification (`main.tex:344-345, 362-366`).**
Given a `MarketNetwork G` with transformed tropical matrix `W = toTropicalMatrix G w`, a
triangle `(x^1, y^2, z^3)` in `G'(D, W)`, and reconstructed paths `p₁ : x ↝ y` and `p₂ : z ↝ x`
of weights `D x y` and `D z x`, the combined walk `C = p₁ ++ z :: p₂` is a valid cycle in `G`
whose additive weight equals `triangleWeight D W x y z`. Moreover, evaluating
`cycleProduct G x C` on the original exchange rates certifies arbitrage (`IsProfitableCycle`)
iff `1 < cycleProduct G x C`. -/
theorem reconstructCycleFromTriangle_spec {R' : Type*}
    [AddCancelCommMonoid R'] [LinearOrder R'] [IsOrderedAddMonoid R']
    (G : MarketNetwork V) [DecidableRel G.graph.Adj] (w : V → V → R')
    (D : Matrix V V (MinTropical (WithTop R')))
    {x y z : V} {p₁ p₂ : List V}
    (htri : IsTripartiteTriangle D (toTropicalMatrix G w) x y z)
    (hp₁_last : p₁.getLastD x = y)
    (hp₁_wt : walkWeight (toTropicalMatrix G w) x p₁ = D x y)
    (hp₂_last : p₂.getLastD z = x)
    (hp₂_wt : walkWeight (toTropicalMatrix G w) z p₂ = D z x) :
    let C := reconstructCycleFromTriangle p₁ z p₂
    IsCycle G x C ∧
    walkWeight (toTropicalMatrix G w) x C = triangleWeight D (toTropicalMatrix G w) x y z ∧
    (IsProfitableCycle G x C ↔ 1 < cycleProduct G x C) := by
  rw [isTripartiteTriangle_iff] at htri
  have hval₁ : IsValidWalk G x p₁ :=
    (walkWeight_toTropicalMatrix_ne_zero_iff G w x p₁).1 (hp₁_wt.symm ▸ htri.1)
  have hval₂ : IsValidWalk G z p₂ :=
    (walkWeight_toTropicalMatrix_ne_zero_iff G w z p₂).1 (hp₂_wt.symm ▸ htri.2.2)
  have hadj_yz : G.graph.Adj y z := by
    by_contra hnot
    exact htri.2.1 (toTropicalMatrix_apply_of_not_adj G w hnot)
  have hcyc : IsCycle G x (reconstructCycleFromTriangle p₁ z p₂) := by
    rw [isCycle_iff, reconstructCycleFromTriangle]
    refine ⟨by simp, ?_, ?_⟩
    · rw [List.getLastD_append, hp₁_last, List.getLastD_cons, hp₂_last]
    · rw [isValidWalk_append, hp₁_last, isValidWalk_cons]
      exact ⟨hval₁, hadj_yz, hval₂⟩
  have hwt : walkWeight (toTropicalMatrix G w) x (reconstructCycleFromTriangle p₁ z p₂) =
      triangleWeight D (toTropicalMatrix G w) x y z := by
    rw [reconstructCycleFromTriangle, walkWeight_append, hp₁_last, walkWeight_cons, hp₁_wt,
      hp₂_wt, triangleWeight_eq, mul_assoc]
  exact ⟨hcyc, hwt, by rw [isProfitableCycle_iff]; exact and_iff_right hcyc⟩

end CycleBacktracking

/-! ### Bounded-Integer Distance Product via Polynomial Matrix Multiplication (`main.tex:368-371`)
-/

section PolynomialMinPlus

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (e : ℕ) :
    (∑ k ∈ s, f k).coeff e = ∑ k ∈ s, (f k).coeff e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Encode a bounded nonnegative integer matrix `A` (with finite entries `≤ M`) as a polynomial
matrix over `ℤ[X]` following Alon–Galil–Margalit (1997) (`main.tex:369`): finite entry `a ≤ M`
maps to `X ^ (M - a)` and `⊤` (no edge) maps to `0`. -/
noncomputable def polyEncodeMatrix {n : ℕ} (M : ℕ)
    (A : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℕ))) :
    Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun i j ↦
    match untrop (A i j) with
    | ⊤ => 0
    | (a : ℕ) => if a ≤ M then Polynomial.X ^ (M - a) else 0

/-- **Alon–Galil–Margalit (1997) polynomial reduction of bounded-integer distance product to
ring matrix multiplication (`main.tex:369`).**
Let `A, B` be `n × n` matrices over `MinTropical (WithTop ℕ)` whose finite entries lie in
`{0, …, M}`, and let `P = polyEncodeMatrix M A * polyEncodeMatrix M B`. Then for all `i, j`:
1. `P i j = 0 ↔ (A * B) i j = 0` (`∞`), and
2. whenever `(A * B) i j = trop (d : WithTop ℕ)`, we have `d ≤ 2 * M`,
   `(P i j).natDegree = 2 * M - d`, and `(P i j).coeff (2 * M - d)` equals the exact number of
   witnesses `k` for `(A * B) i j`. -/
theorem polyEncodeMatrix_mul_spec {n M : ℕ}
    {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℕ))}
    (hA : ∀ i j (a : ℕ), untrop (A i j) = ↑a → a ≤ M)
    (hB : ∀ i j (b : ℕ), untrop (B i j) = ↑b → b ≤ M)
    (i j : Fin n) :
    let P := polyEncodeMatrix M A * polyEncodeMatrix M B
    (P i j = 0 ↔ (A * B) i j = 0) ∧
    ∀ d : ℕ, (A * B) i j = trop (d : WithTop ℕ) →
      d ≤ 2 * M ∧
      (P i j).natDegree = 2 * M - d ∧
      (P i j).coeff (2 * M - d) =
        ((Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k).card : ℤ) := by
  classical
  let P := polyEncodeMatrix M A * polyEncodeMatrix M B
  have hterm_coeff : ∀ (k : Fin n) (e : ℕ),
      (polyEncodeMatrix M A i k * polyEncodeMatrix M B k j).coeff e =
        if ∃ a b : ℕ, untrop (A i k) = ↑a ∧ untrop (B k j) = ↑b ∧ 2 * M - (a + b) = e
        then (1 : ℤ) else 0 := by
    intro k e
    simp only [polyEncodeMatrix, Matrix.of_apply]
    cases ha : untrop (A i k) with
    | top => simp
    | coe a =>
      have haM : a ≤ M := hA i k a ha
      cases hb : untrop (B k j) with
      | top => simp [haM]
      | coe b =>
        have hbM : b ≤ M := hB k j b hb
        simp only [haM, hbM, ↓reduceIte, ← pow_add, Polynomial.coeff_X_pow]
        have hexp : M - a + (M - b) = 2 * M - (a + b) := by omega
        rw [hexp]
        by_cases he : e = 2 * M - (a + b)
        · simp [he]
        · simp [he, Ne.symm he]
  have hP_coeff : ∀ e : ℕ,
      (P i j).coeff e =
        ((Finset.univ.filter fun k : Fin n ↦
          ∃ a b : ℕ, untrop (A i k) = ↑a ∧ untrop (B k j) = ↑b ∧
            2 * M - (a + b) = e).card : ℤ) := by
    intro e
    change (∑ k : Fin n, polyEncodeMatrix M A i k * polyEncodeMatrix M B k j).coeff e = _
    rw [coeff_finset_sum]
    simp_rw [hterm_coeff]
    rw [Finset.sum_boole]
  have hpart2 : ∀ d : ℕ, (A * B) i j = trop (d : WithTop ℕ) →
      d ≤ 2 * M ∧
      (P i j).natDegree = 2 * M - d ∧
      (P i j).coeff (2 * M - d) =
        ((Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k).card : ℤ) := by
    intro d hd
    have hne0 : (A * B) i j ≠ 0 := by
      rw [hd]
      intro h0
      have := congrArg untrop h0
      exact WithTop.coe_ne_top this
    have hnonempty : Nonempty (Fin n) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      apply hne0
      rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty]
    obtain ⟨k₀, -, hk₀⟩ := exists_sum_eq (Finset.univ_nonempty (α := Fin n))
      (fun k : Fin n ↦ A i k * B k j)
    have hk₀_eq : A i k₀ * B k₀ j = trop (d : WithTop ℕ) := by
      rw [← hk₀, ← Matrix.mul_apply, hd]
    have hk₀_sum : untrop (A i k₀) + untrop (B k₀ j) = (d : WithTop ℕ) := by
      simpa only [untrop_mul, untrop_trop] using congrArg untrop hk₀_eq
    obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := WithTop.add_eq_coe.1 hk₀_sum
    have hab₀' : a₀ + b₀ = d := by simpa only [Nat.cast_id] using hab₀
    have hd_le : d ≤ 2 * M := by
      have ha₀M := hA i k₀ a₀ ha₀.symm
      have hb₀M := hB k₀ j b₀ hb₀.symm
      omega
    have hfilter_eq :
        (Finset.univ.filter fun k : Fin n ↦
          ∃ a b : ℕ, untrop (A i k) = ↑a ∧ untrop (B k j) = ↑b ∧ 2 * M - (a + b) = 2 * M - d) =
        (Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isWitness_iff, hd]
      constructor
      · rintro ⟨a, b, ha, hb, hexp⟩
        have haM := hA i k a ha
        have hbM := hB k j b hb
        have hab : a + b = d := by omega
        apply untrop_injective
        rw [untrop_trop, untrop_mul, ha, hb]
        exact_mod_cast hab.symm
      · intro hwk
        have hsum : untrop (A i k) + untrop (B k j) = (d : WithTop ℕ) := by
          simpa only [untrop_mul, untrop_trop] using (congrArg untrop hwk).symm
        obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.1 hsum
        have : a + b = d := by simpa only [Nat.cast_id] using hab
        exact ⟨a, b, ha.symm, hb.symm, by omega⟩
    have hcoeff_top : (P i j).coeff (2 * M - d) =
        ((Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k).card : ℤ) := by
      rw [hP_coeff, hfilter_eq]
    have hcoeff_ne : (P i j).coeff (2 * M - d) ≠ 0 := by
      rw [hcoeff_top]
      have hk₀_mem : k₀ ∈ Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k := by
        simp [isWitness_iff, hd, hk₀_eq]
      have hcard_pos : 0 < (Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k).card :=
        Finset.card_pos.2 ⟨k₀, hk₀_mem⟩
      exact_mod_cast hcard_pos.ne'
    have hdeg_le : (P i j).natDegree ≤ 2 * M - d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro e he
      rw [hP_coeff]
      have hempty : (Finset.univ.filter fun k : Fin n ↦
          ∃ a b : ℕ, untrop (A i k) = ↑a ∧ untrop (B k j) = ↑b ∧ 2 * M - (a + b) = e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro k _ ⟨a, b, ha, hb, hexp⟩
        have hle : (A * B) i j ≤ A i k * B k j := by
          rw [Matrix.mul_apply]
          exact sum_le_of_mem _ (Finset.mem_univ k)
        rw [hd, ← untrop_le_iff, untrop_trop, untrop_mul, ha, hb] at hle
        have hle' : d ≤ a + b := by exact_mod_cast hle
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hdeg_eq : (P i j).natDegree = 2 * M - d :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    exact ⟨hd_le, hdeg_eq, hcoeff_top⟩
  refine ⟨?_, hpart2⟩
  constructor
  · intro hP0
    by_contra hne0
    cases hval : untrop ((A * B) i j) with
    | top => exact hne0 (untrop_injective (by simpa only [untrop_zero] using hval))
    | coe d =>
      have hd : (A * B) i j = trop (d : WithTop ℕ) := untrop_injective (by simpa using hval)
      obtain ⟨-, -, hcoeff⟩ := hpart2 d hd
      have hP0' : P i j = 0 := hP0
      rw [hP0', Polynomial.coeff_zero] at hcoeff
      have hnonempty : Nonempty (Fin n) := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        exact hne0 (by rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty])
      obtain ⟨k₀, -, hk₀⟩ := exists_sum_eq (Finset.univ_nonempty (α := Fin n))
        (fun k : Fin n ↦ A i k * B k j)
      have hk₀_mem : k₀ ∈ Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k := by
        simp [isWitness_iff, Matrix.mul_apply, hk₀]
      have hpos : 0 < (Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k).card :=
        Finset.card_pos.2 ⟨k₀, hk₀_mem⟩
      have : (Finset.univ.filter fun k : Fin n ↦ IsWitness A B i j k).card = 0 := by
        exact_mod_cast hcoeff.symm
      omega
  · intro hAB0
    ext e
    change (P i j).coeff e = (0 : ℤ[X]).coeff e
    rw [Polynomial.coeff_zero, hP_coeff]
    have hempty : (Finset.univ.filter fun k : Fin n ↦
        ∃ a b : ℕ, untrop (A i k) = ↑a ∧ untrop (B k j) = ↑b ∧ 2 * M - (a + b) = e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro k _ ⟨a, b, ha, hb, _⟩
      have hle : (A * B) i j ≤ A i k * B k j := by
        rw [Matrix.mul_apply]
        exact sum_le_of_mem _ (Finset.mem_univ k)
      rw [hAB0, ← untrop_le_iff, untrop_zero, untrop_mul, ha, hb] at hle
      have hsum_coe : (a : WithTop ℕ) + (b : WithTop ℕ) = ((a + b : ℕ) : WithTop ℕ) := rfl
      rw [hsum_coe] at hle
      exact WithTop.coe_ne_top (top_unique hle)
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- **Preprocessing and postprocessing complexity dominance (`main.tex:371`).**
The weight transformation (`≤ n^2` edges), tripartite graph construction (`≤ 3 n^2` edges),
and final cycle exchange-rate lookup (`≤ 2 n` edges) together take at most `6 n^2` operations,
which is bounded by `6 M n^ω` for every `n ≥ 1`, `M ≥ 1`, and matrix multiplication exponent
`ω ≥ 2`. -/
theorem preprocessing_postprocessing_dominated {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {ω : ℝ} (hω : 2 ≤ ω) :
    ((n ^ 2 + 3 * n ^ 2 + 2 * n : ℕ) : ℝ) ≤ 6 * (M : ℝ) * (n : ℝ) ^ ω := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hn1 hω
  have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by norm_cast
  rw [hsq] at hpow
  have hlin : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hcomb : ((n ^ 2 + 3 * n ^ 2 + 2 * n : ℕ) : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by
    push_cast
    linarith
  calc ((n ^ 2 + 3 * n ^ 2 + 2 * n : ℕ) : ℝ)
      ≤ 6 * (n : ℝ) ^ 2 := hcomb
    _ ≤ 6 * (1 * (n : ℝ) ^ ω) := by linarith
    _ ≤ 6 * ((M : ℝ) * (n : ℝ) ^ ω) := by
        have : 0 ≤ (n : ℝ) ^ ω := by positivity
        nlinarith
    _ = 6 * (M : ℝ) * (n : ℝ) ^ ω := by ring

end PolynomialMinPlus

end Papers.arxiv_1807_05715
