module

public import Papers.arxiv_1811_10059.AlmostTrivial
public import Papers.arxiv_1811_10059.UnconditionalCycles

/-!
# Almost Periodic Infinite Words, Fiber Counting, and Non-Paradoxicality of `G₁`

Formalization of the second half of Section 3 of `arXiv:1811.10059v1` (*Non-paradoxical action of
automata groups on infinite words* by Victoriia Korchemna), under standard Lean axioms:

1. **Periodic and `l`-almost periodic infinite words and minimal period words**:
   Repeating infinite words `repeatWord`, periodic infinite words `IsPeriodicWord`, `l`-almost
   periodic infinite words `IsAlmostPeriodic` and their finite-prefix concatenation
   characterization (`isAlmostPeriodic_iff_exists_prependWord`), minimal positive period length
   `almostPeriodLength` with Euclidean-division divisibility of all positive periods
   (`almostPeriodLength_dvd_of_periodic`), shortest repeating period word `almostPeriodWord`
   recovering `wordDrop w l` (`IsAlmostPeriodic.wordDrop_eq_repeatWord`), and the concrete
   quaternary benchmark `exampleWord12301` (`123010101...`) having minimal period `[0, 1]` at
   offset `3` and `[1, 0]` at offset `4`.
2. **Action of unconditional cycles on `l`-almost periodic words**:
   Preservation of periodicity with period `Nat.lcm t c` under an unconditional cycle of length `c`
   (`IsUnconditionalCycleOfLength.periodic_smul`) and `l`-almost periodicity preservation with
   period dividing `Nat.lcm (almostPeriodLength l w) c` in both section and bounded-step forms
   (`isAlmostPeriodic_smul_and_dvd_lcm`, `isAlmostPeriodic_smul_and_dvd_lcm_of_steps`).
3. **Factorial-period sets `P_n^l`, maximal UC length `n(l)`, and partial invariance**:
   The set `almostPeriodicFactSet` ($P_n^l$) of `l`-almost periodic words whose minimal period
   length divides `n!`, the maximal minimal UC length `maxUcLength` ($n(l)$) across level-`l`
   sections with inversion symmetry `maxUcLength_inv`, and stability of `P_c^l \ ℕℂ(g, l)` under
   `g` whenever `maxUcLength g l ≤ c` (`image_almostPeriodicFactSet_diff_nonCyclicInfWords_subset`).
4. **Primitive periods `𝕋_N`, fiber decomposition `P_{(T)}^l`, and non-paradoxicality of `G₁`**:
   Primitive period words `IsPrimitivePeriodWord`, the finite nonempty set
   `primitivePeriodsDvdFact` ($\mathbb{T}_N$), the fiber decomposition of `P_N^l` into pairwise
   disjoint fibers `almostPeriodicWithPeriod` ($P_{(T)}^l$) of cardinality `|X|^l` meeting
   `ℕℂ(g, l)` in `NC(g, l)` elements, the escape bound `natCard_almostPeriodicFactSet_escape_le`,
   and non-paradoxicality and amenability of the action of `almostCyclicSubgroup X` ($G_1$) and
   all its subgroups on `ℕ → X` (`not_paradoxical_almostCyclicSubgroup`,
   `isAmenable_almostCyclicSubgroup`, `not_paradoxical_of_le_almostCyclicSubgroup`).
5. **Subgroup hierarchy `G₀ < G₁` and non-abelian intended-domain witness**:
   Section-set inclusion `nonCyclicSectionSet_subset_nonTrivialSectionSet` and count bound
   `nonCyclicCount_le_nonTrivialCount` ($NC(g, l) \le NS(g, l)$), subgroup inclusion
   `almostTrivialSubgroup_le_almostCyclicSubgroup` ($G_0 \le G_1$), strict separation by 1-state
   constant permutation automata (`constPermAut_notMem_almostTrivialSubgroup`,
   `almostTrivialSubgroup_lt_almostCyclicSubgroup`, $G_0 < G_1$), and the infinite non-abelian
   binary subgroup `extendedGrigorchukGroup` lying in $G_1$ outside $G_0$ with non-paradoxical and
   amenable action on `ℕ → Fin 2`.

## Main declarations

* `Papers.arxiv_1811_10059.repeatWord`, `Papers.arxiv_1811_10059.periodic_repeatWord`,
  `Papers.arxiv_1811_10059.wordPrefix_repeatWord_length`,
  `Papers.arxiv_1811_10059.IsPeriodicWord`, `Papers.arxiv_1811_10059.IsAlmostPeriodic`,
  `Papers.arxiv_1811_10059.isAlmostPeriodic_iff_exists_prependWord`,
  `Papers.arxiv_1811_10059.almostPeriodLength`,
  `Papers.arxiv_1811_10059.almostPeriodLength_dvd_of_periodic`,
  `Papers.arxiv_1811_10059.almostPeriodWord`,
  `Papers.arxiv_1811_10059.IsAlmostPeriodic.wordDrop_eq_repeatWord`,
  `Papers.arxiv_1811_10059.exampleWord12301`,
  `Papers.arxiv_1811_10059.almostPeriodWord_three_exampleWord12301`,
  `Papers.arxiv_1811_10059.almostPeriodWord_four_exampleWord12301`
* `Papers.arxiv_1811_10059.IsUnconditionalCycleOfLength.periodic_smul`,
  `Papers.arxiv_1811_10059.isAlmostPeriodic_smul_and_dvd_lcm`,
  `Papers.arxiv_1811_10059.isAlmostPeriodic_smul_and_dvd_lcm_of_steps`
* `Papers.arxiv_1811_10059.almostPeriodicFactSet`, `Papers.arxiv_1811_10059.maxUcLength`,
  `Papers.arxiv_1811_10059.ucLength_restrict_le_maxUcLength`,
  `Papers.arxiv_1811_10059.maxUcLength_inv`,
  `Papers.arxiv_1811_10059.image_almostPeriodicFactSet_diff_nonCyclicInfWords_subset`
* `Papers.arxiv_1811_10059.IsPrimitivePeriodWord`,
  `Papers.arxiv_1811_10059.primitivePeriodsDvdFact`,
  `Papers.arxiv_1811_10059.almostPeriodicWithPeriod`,
  `Papers.arxiv_1811_10059.biUnion_almostPeriodicWithPeriod_eq`,
  `Papers.arxiv_1811_10059.natCard_almostPeriodicWithPeriod`,
  `Papers.arxiv_1811_10059.natCard_almostPeriodicWithPeriod_inter_nonCyclicInfWords`,
  `Papers.arxiv_1811_10059.natCard_almostPeriodicFactSet`,
  `Papers.arxiv_1811_10059.natCard_almostPeriodicFactSet_inter_nonCyclicInfWords`,
  `Papers.arxiv_1811_10059.natCard_almostPeriodicFactSet_escape_le`,
  `Papers.arxiv_1811_10059.not_paradoxical_almostCyclicSubgroup`,
  `Papers.arxiv_1811_10059.isAmenable_almostCyclicSubgroup`,
  `Papers.arxiv_1811_10059.not_paradoxical_of_le_almostCyclicSubgroup`,
  `Papers.arxiv_1811_10059.isAmenable_of_le_almostCyclicSubgroup`,
  `Papers.arxiv_1811_10059.not_paradoxical_zpowers_constPermAut`
* `Papers.arxiv_1811_10059.nonCyclicSectionSet_subset_nonTrivialSectionSet`,
  `Papers.arxiv_1811_10059.nonCyclicCount_le_nonTrivialCount`,
  `Papers.arxiv_1811_10059.IsAlmostTrivial.isAlmostCyclic`,
  `Papers.arxiv_1811_10059.almostTrivialSubgroup_le_almostCyclicSubgroup`,
  `Papers.arxiv_1811_10059.nonTrivialCount_constPermAut_of_ne_one`,
  `Papers.arxiv_1811_10059.constPermAut_notMem_almostTrivialSubgroup`,
  `Papers.arxiv_1811_10059.almostTrivialSubgroup_lt_almostCyclicSubgroup`,
  `Papers.arxiv_1811_10059.extendedGrigorchukGroup`,
  `Papers.arxiv_1811_10059.instInfiniteExtendedGrigorchukGroup`,
  `Papers.arxiv_1811_10059.exists_mul_ne_mul_extendedGrigorchukGroup`,
  `Papers.arxiv_1811_10059.not_extendedGrigorchukGroup_le_almostTrivialSubgroup`,
  `Papers.arxiv_1811_10059.extendedGrigorchukGroup_le_almostCyclicSubgroup`,
  `Papers.arxiv_1811_10059.not_paradoxical_extendedGrigorchukGroup`,
  `Papers.arxiv_1811_10059.isAmenable_extendedGrigorchukGroup`

## Source correspondence

* `ActionOfAutomataGroups.tex` (`arXiv:1811.10059v1`):
  * `l`-almost periodic words, minimal repeating period words, and the `123010101` example
    (lines 179–180): `repeatWord`, `IsPeriodicWord`, `IsAlmostPeriodic`,
    `isAlmostPeriodic_iff_exists_prependWord`, `almostPeriodLength`,
    `almostPeriodLength_dvd_of_periodic`, `almostPeriodWord`,
    `IsAlmostPeriodic.wordDrop_eq_repeatWord`, `exampleWord12301`,
    `almostPeriodWord_three_exampleWord12301`, `almostPeriodWord_four_exampleWord12301`.
  * Lemma 1 (lines 181–192): `IsUnconditionalCycleOfLength.periodic_smul`,
    `isAlmostPeriodic_smul_and_dvd_lcm`, `isAlmostPeriodic_smul_and_dvd_lcm_of_steps`.
  * Definition of `P_n^l`, `n(l)`, and Lemma 2 (lines 194–203): `almostPeriodicFactSet`,
    `maxUcLength`, `ucLength_restrict_le_maxUcLength`, `maxUcLength_inv`,
    `image_almostPeriodicFactSet_diff_nonCyclicInfWords_subset`.
  * Theorem 2 and fiber counting on `𝕋_N` and `P_{(T)}^l` (lines 175–177, 205–218):
    `IsPrimitivePeriodWord`, `primitivePeriodsDvdFact`, `finite_primitivePeriodsDvdFact`,
    `nonempty_primitivePeriodsDvdFact`, `almostPeriodicWithPeriod`,
    `pairwiseDisjoint_almostPeriodicWithPeriod`, `biUnion_almostPeriodicWithPeriod_eq`,
    `biUnion_almostPeriodicWithPeriod_inter_nonCyclicInfWords_eq`,
    `natCard_almostPeriodicWithPeriod`,
    `natCard_almostPeriodicWithPeriod_inter_nonCyclicInfWords`,
    `natCard_almostPeriodicFactSet`, `natCard_almostPeriodicFactSet_inter_nonCyclicInfWords`,
    `natCard_almostPeriodicFactSet_escape_le`, `not_paradoxical_almostCyclicSubgroup`,
    `isAmenable_almostCyclicSubgroup`, `not_paradoxical_of_le_almostCyclicSubgroup`,
    `isAmenable_of_le_almostCyclicSubgroup`, `not_paradoxical_zpowers_constPermAut`.
  * Subgroup hierarchy $G_0 < G_1$, separation by `moorInv`, and infinite non-abelian subgroup
    witness in $G_1$ outside $G_0$ (lines 136–140, 146, 173–177):
    `nonCyclicSectionSet_subset_nonTrivialSectionSet`, `nonCyclicCount_le_nonTrivialCount`,
    `IsAlmostTrivial.isAlmostCyclic`, `almostTrivialSubgroup_le_almostCyclicSubgroup`,
    `nonTrivialCount_constPermAut_of_ne_one`, `constPermAut_notMem_almostTrivialSubgroup`,
    `almostTrivialSubgroup_lt_almostCyclicSubgroup`, `extendedGrigorchukGroup`,
    `instInfiniteExtendedGrigorchukGroup`, `exists_mul_ne_mul_extendedGrigorchukGroup`,
    `not_extendedGrigorchukGroup_le_almostTrivialSubgroup`,
    `extendedGrigorchukGroup_le_almostCyclicSubgroup`, `not_paradoxical_extendedGrigorchukGroup`,
    `isAmenable_extendedGrigorchukGroup`.
-/

public section

open TreeAut

namespace Papers.arxiv_1811_10059

/-! ### 1. Periodic and `l`-Almost Periodic Infinite Words and Minimal Period Words -/

section AlmostPeriodicWords

/-- Infinite periodic word $T^\omega : \mathbb{N} \to X$ obtained by repeating a nonempty finite
word $T \in X^*$, reading `T[k % T.length]` at index `k`. -/
@[expose] def repeatWord {X : Type*} (T : List X) (hT : T ≠ []) : ℕ → X :=
  fun k ↦ T[k % T.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hT))

/-- Definitional unfolding of `TreeAut.repeatWord`. -/
theorem repeatWord_def {X : Type*} (T : List X) (hT : T ≠ []) :
    repeatWord T hT = fun k ↦ T[k % T.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hT)) := rfl

/-- Coordinatewise evaluation of `repeatWord T hT` at index `k`. -/
@[simp, grind =]
theorem repeatWord_apply {X : Type*} (T : List X) (hT : T ≠ []) (k : ℕ) :
    repeatWord T hT k = T[k % T.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hT)) := rfl

/-- Below `T.length`, `repeatWord T hT k` agrees with `T[k]`. -/
theorem repeatWord_of_lt {X : Type*} (T : List X) (hT : T ≠ []) {k : ℕ} (hk : k < T.length) :
    repeatWord T hT k = T[k] := by
  simp [Nat.mod_eq_of_lt hk]

/-- The infinite word `repeatWord T hT` is periodic with period `T.length`. -/
theorem periodic_repeatWord {X : Type*} (T : List X) (hT : T ≠ []) :
    Function.Periodic (repeatWord T hT) T.length :=
  fun k ↦ by simp [Nat.add_mod_right]

/-- Extracting the prefix of length `T.length` from `repeatWord T hT` recovers `T`. -/
@[simp, grind =]
theorem wordPrefix_repeatWord_length {X : Type*} (T : List X) (hT : T ≠ []) :
    wordPrefix (repeatWord T hT) T.length = T :=
  List.ext_getElem (length_wordPrefix _ _) fun i h₁ h₂ ↦ by
    rw [getElem_wordPrefix _ _ _ h₁, repeatWord_of_lt T hT h₂]

/-- An infinite word `v : ℕ → X` is periodic if it admits a positive period `t > 0` satisfying
`Function.Periodic v t`. -/
@[expose] def IsPeriodicWord {X : Type*} (v : ℕ → X) : Prop :=
  ∃ t : ℕ, 0 < t ∧ Function.Periodic v t

/-- Definitional unfolding of `IsPeriodicWord`. -/
theorem isPeriodicWord_def {X : Type*} (v : ℕ → X) :
    IsPeriodicWord v = ∃ t : ℕ, 0 < t ∧ Function.Periodic v t := rfl

/-- Equivalence characterization of `IsPeriodicWord`. -/
@[grind =]
theorem isPeriodicWord_iff {X : Type*} {v : ℕ → X} :
    IsPeriodicWord v ↔ ∃ t : ℕ, 0 < t ∧ Function.Periodic v t := Iff.rfl

/-- Every repeating word `repeatWord T hT` of a nonempty list `T` is periodic. -/
@[simp, grind .]
theorem isPeriodicWord_repeatWord {X : Type*} (T : List X) (hT : T ≠ []) :
    IsPeriodicWord (repeatWord T hT) :=
  ⟨T.length, List.length_pos_iff.mpr hT, periodic_repeatWord T hT⟩

/-- An infinite word `w : ℕ → X` is `l`-almost periodic if its `l`-step tail `wordDrop w l` is
periodic. -/
@[expose] def IsAlmostPeriodic {X : Type*} (l : ℕ) (w : ℕ → X) : Prop :=
  IsPeriodicWord (wordDrop w l)

/-- Definitional unfolding of `TreeAut.IsAlmostPeriodic`. -/
theorem isAlmostPeriodic_def {X : Type*} (l : ℕ) (w : ℕ → X) :
    IsAlmostPeriodic l w = IsPeriodicWord (wordDrop w l) := rfl

/-- Equivalence characterization of `TreeAut.IsAlmostPeriodic`. -/
@[grind =]
theorem isAlmostPeriodic_iff {X : Type*} {l : ℕ} {w : ℕ → X} :
    IsAlmostPeriodic l w ↔ IsPeriodicWord (wordDrop w l) := Iff.rfl

/-- At offset `0`, `0`-almost periodicity coincides with periodicity. -/
@[simp, grind =]
theorem isAlmostPeriodic_zero_iff {X : Type*} {w : ℕ → X} :
    IsAlmostPeriodic 0 w ↔ IsPeriodicWord w := by
  rw [isAlmostPeriodic_iff, wordDrop_zero]

/-- Concatenation characterization of `l`-almost periodic infinite words: `w` is `l`-almost
periodic if and only if `w = prependWord u v` for some finite word `u` of length `l` and periodic
infinite word `v`. -/
theorem isAlmostPeriodic_iff_exists_prependWord {X : Type*} {l : ℕ} {w : ℕ → X} :
    IsAlmostPeriodic l w ↔
      ∃ (u : List X) (v : ℕ → X), u.length = l ∧ IsPeriodicWord v ∧ w = prependWord u v := by
  refine ⟨fun hw ↦ ⟨wordPrefix w l, wordDrop w l, length_wordPrefix w l, hw,
    (prependWord_wordPrefix_wordDrop w l).symm⟩, ?_⟩
  rintro ⟨u, v, rfl, hv, rfl⟩
  rw [isAlmostPeriodic_iff, wordDrop_prependWord_self]
  exact hv

/-- Minimal positive period length of `wordDrop w l` when `w` is `l`-almost periodic, or `0`
otherwise. -/
@[expose] noncomputable def almostPeriodLength {X : Type*} (l : ℕ) (w : ℕ → X) : ℕ := by
  classical exact if hw : IsAlmostPeriodic l w then Nat.find hw else 0

/-- `almostPeriodLength l w` is positive if and only if `w` is `l`-almost periodic. -/
@[simp, grind =]
theorem almostPeriodLength_pos_iff {X : Type*} {l : ℕ} {w : ℕ → X} :
    0 < almostPeriodLength l w ↔ IsAlmostPeriodic l w := by
  classical
  rw [almostPeriodLength]
  split_ifs with hw
  · exact ⟨fun _ ↦ hw, fun _ ↦ (Nat.find_spec hw).1⟩
  · simp [hw]

/-- `almostPeriodLength l w = 0` if and only if `w` is not `l`-almost periodic. -/
theorem almostPeriodLength_eq_zero_iff {X : Type*} {l : ℕ} {w : ℕ → X} :
    almostPeriodLength l w = 0 ↔ ¬ IsAlmostPeriodic l w := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, almostPeriodLength_pos_iff, Classical.not_not]

/-- When `w` is `l`-almost periodic, `wordDrop w l` is periodic with period
`almostPeriodLength l w`. -/
theorem IsAlmostPeriodic.periodic_wordDrop {X : Type*} {l : ℕ} {w : ℕ → X}
    (hw : IsAlmostPeriodic l w) :
    Function.Periodic (wordDrop w l) (almostPeriodLength l w) := by
  classical
  simpa [almostPeriodLength, hw] using (Nat.find_spec hw).2

/-- Euclidean-division divisibility for minimal periods: if `0 < p` and `wordDrop w l` has period
`p`, then `w` is `l`-almost periodic and `almostPeriodLength l w` divides `p`. -/
theorem almostPeriodLength_dvd_of_periodic {X : Type*} {l p : ℕ} {w : ℕ → X}
    (hp_pos : 0 < p) (hp : Function.Periodic (wordDrop w l) p) :
    IsAlmostPeriodic l w ∧ almostPeriodLength l w ∣ p := by
  classical
  have hw : IsAlmostPeriodic l w := ⟨p, hp_pos, hp⟩
  refine ⟨hw, ?_⟩
  set t := almostPeriodLength l w with ht_def
  have ht_pos : 0 < t := almostPeriodLength_pos_iff.mpr hw
  have ht_per : Function.Periodic (wordDrop w l) t := hw.periodic_wordDrop
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have hr_pos : 0 < p % t := Nat.pos_of_ne_zero hmod
  have hr_lt : p % t < t := Nat.mod_lt p ht_pos
  have hr_per : Function.Periodic (wordDrop w l) (p % t) := fun k ↦ by
    have hmul : wordDrop w l (k + p % t + (p / t) * t) = wordDrop w l (k + p % t) :=
      ht_per.nat_mul (p / t) (k + p % t)
    have hp_split : k + p % t + (p / t) * t = k + p := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mod_add_div]
    rw [← hmul, hp_split, hp k]
  have ht_eq : t = Nat.find hw := by
    rw [ht_def, almostPeriodLength]
    split_ifs
    rfl
  rw [ht_eq] at hr_lt hr_pos hr_per
  exact Nat.find_min hw hr_lt ⟨hr_pos, hr_per⟩

/-- Minimal period length depends only on the shifted tail `wordDrop w l`. -/
theorem almostPeriodLength_congr_wordDrop {X : Type*} {l₁ l₂ : ℕ} {w₁ w₂ : ℕ → X}
    (h : wordDrop w₁ l₁ = wordDrop w₂ l₂) :
    almostPeriodLength l₁ w₁ = almostPeriodLength l₂ w₂ := by
  by_cases hw₁ : IsAlmostPeriodic l₁ w₁
  · have hw₂ : IsAlmostPeriodic l₂ w₂ := by
      rwa [isAlmostPeriodic_iff, ← h]
    have hdvd₁ : almostPeriodLength l₂ w₂ ∣ almostPeriodLength l₁ w₁ :=
      (almostPeriodLength_dvd_of_periodic (almostPeriodLength_pos_iff.mpr hw₁)
        (h ▸ hw₁.periodic_wordDrop)).2
    have hdvd₂ : almostPeriodLength l₁ w₁ ∣ almostPeriodLength l₂ w₂ :=
      (almostPeriodLength_dvd_of_periodic (almostPeriodLength_pos_iff.mpr hw₂)
        (h.symm ▸ hw₂.periodic_wordDrop)).2
    exact Nat.dvd_antisymm hdvd₂ hdvd₁
  · have hw₂ : ¬ IsAlmostPeriodic l₂ w₂ := by
      rwa [isAlmostPeriodic_iff, ← h]
    rw [almostPeriodLength_eq_zero_iff.mpr hw₁, almostPeriodLength_eq_zero_iff.mpr hw₂]

/-- Shortest repeating period word starting at index `l` of `w : ℕ → X`, defined as the prefix of
`wordDrop w l` of length `almostPeriodLength l w` (or `[]` when `w` is not `l`-almost periodic). -/
@[expose] noncomputable def almostPeriodWord {X : Type*} (l : ℕ) (w : ℕ → X) : List X :=
  wordPrefix (wordDrop w l) (almostPeriodLength l w)

/-- Definitional unfolding of `TreeAut.almostPeriodWord`. -/
theorem almostPeriodWord_def {X : Type*} (l : ℕ) (w : ℕ → X) :
    almostPeriodWord l w = wordPrefix (wordDrop w l) (almostPeriodLength l w) := rfl

/-- The minimal period word `almostPeriodWord l w` has length `almostPeriodLength l w`. -/
@[simp, grind =]
theorem length_almostPeriodWord {X : Type*} (l : ℕ) (w : ℕ → X) :
    (almostPeriodWord l w).length = almostPeriodLength l w :=
  length_wordPrefix _ _

/-- The minimal period word depends only on the shifted tail `wordDrop w l`. -/
theorem almostPeriodWord_congr_wordDrop {X : Type*} {l₁ l₂ : ℕ} {w₁ w₂ : ℕ → X}
    (h : wordDrop w₁ l₁ = wordDrop w₂ l₂) :
    almostPeriodWord l₁ w₁ = almostPeriodWord l₂ w₂ := by
  rw [almostPeriodWord_def, almostPeriodWord_def, almostPeriodLength_congr_wordDrop h, h]

/-- When `w` is `l`-almost periodic, `almostPeriodWord l w` is nonempty. -/
theorem IsAlmostPeriodic.almostPeriodWord_ne_nil {X : Type*} {l : ℕ} {w : ℕ → X}
    (hw : IsAlmostPeriodic l w) :
    almostPeriodWord l w ≠ [] :=
  List.length_pos_iff.mp (by rw [length_almostPeriodWord]; exact almostPeriodLength_pos_iff.mpr hw)

/-- For any `l`-almost periodic word `w`, the `l`-step tail `wordDrop w l` equals the infinite
repetition of `almostPeriodWord l w`. -/
theorem IsAlmostPeriodic.wordDrop_eq_repeatWord {X : Type*} {l : ℕ} {w : ℕ → X}
    (hw : IsAlmostPeriodic l w) :
    wordDrop w l = repeatWord (almostPeriodWord l w) hw.almostPeriodWord_ne_nil := by
  funext k
  have ht : 0 < almostPeriodLength l w := almostPeriodLength_pos_iff.mpr hw
  dsimp only [repeatWord, almostPeriodWord]
  rw [getElem_wordPrefix _ _ _ (by simpa using Nat.mod_lt k ht), length_wordPrefix]
  exact (hw.periodic_wordDrop.map_mod_nat k).symm

/-- For any two distinct letters `a ≠ b`, the alternating infinite word `repeatWord [a, b]` has
minimal period length `2`. -/
theorem almostPeriodLength_repeatWord_pair_of_ne {X : Type*} {a b : X} (hab : a ≠ b) :
    almostPeriodLength 0 (repeatWord [a, b] (by simp)) = 2 := by
  set v := repeatWord [a, b] (by simp)
  have hper2 : Function.Periodic (wordDrop v 0) 2 := by
    rw [wordDrop_zero]
    exact periodic_repeatWord [a, b] (by simp)
  obtain ⟨hv, hdvd⟩ := almostPeriodLength_dvd_of_periodic (by decide : 0 < 2) hper2
  have hpos : 0 < almostPeriodLength 0 v := almostPeriodLength_pos_iff.mpr hv
  have hle : almostPeriodLength 0 v ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : almostPeriodLength 0 v ≠ 1 := by
    intro h1
    have hp1 : Function.Periodic v 1 := by
      simpa [h1, wordDrop_zero] using hv.periodic_wordDrop
    have heq : v (0 + 1) = v 0 := hp1 0
    simp [v] at heq
    exact hab heq.symm
  omega

/-- Concrete quaternary infinite word `123010101...` on `Fin 4`, formed by prepending `[1, 2, 3]` to
the alternating periodic tail `010101...`. -/
@[expose] def exampleWord12301 : ℕ → Fin 4 :=
  prependWord [1, 2, 3] (repeatWord [0, 1] (by simp))

/-- Definitional unfolding of `TreeAut.exampleWord12301`. -/
theorem exampleWord12301_def :
    exampleWord12301 = prependWord [1, 2, 3] (repeatWord [0, 1] (by simp)) := rfl

/-- Viewed as a `3`-almost periodic infinite word, `exampleWord12301` (`123010101...`) has minimal
period word `[0, 1]`. -/
theorem almostPeriodWord_three_exampleWord12301 :
    almostPeriodWord 3 exampleWord12301 = [0, 1] := by
  have hdrop : wordDrop exampleWord12301 3 = repeatWord [0, 1] (by simp) := by
    simpa [exampleWord12301_def] using
      wordDrop_prependWord_self ([1, 2, 3] : List (Fin 4)) (repeatWord [0, 1] (by simp))
  have hdrop0 : wordDrop exampleWord12301 3 = wordDrop (repeatWord [0, 1] (by simp)) 0 := by
    rw [hdrop, wordDrop_zero]
  rw [almostPeriodWord_congr_wordDrop hdrop0, almostPeriodWord_def, wordDrop_zero,
    almostPeriodLength_repeatWord_pair_of_ne (by decide : (0 : Fin 4) ≠ 1)]
  exact wordPrefix_repeatWord_length [0, 1] (by simp)

/-- Viewed as a `4`-almost periodic infinite word, `exampleWord12301` (`123010101...`) has minimal
period word `[1, 0]`. -/
theorem almostPeriodWord_four_exampleWord12301 :
    almostPeriodWord 4 exampleWord12301 = [1, 0] := by
  have hdrop3 : wordDrop exampleWord12301 3 = repeatWord [0, 1] (by simp) := by
    simpa [exampleWord12301_def] using
      wordDrop_prependWord_self ([1, 2, 3] : List (Fin 4)) (repeatWord [0, 1] (by simp))
  have hdrop4 : wordDrop exampleWord12301 4 = repeatWord [1, 0] (by simp) := by
    change wordDrop exampleWord12301 (3 + 1) = repeatWord [1, 0] (by simp)
    rw [← wordDrop_add, hdrop3]
    funext k
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
      simp [Nat.add_mod, hk]
  have hdrop0 : wordDrop exampleWord12301 4 = wordDrop (repeatWord [1, 0] (by simp)) 0 := by
    rw [hdrop4, wordDrop_zero]
  rw [almostPeriodWord_congr_wordDrop hdrop0, almostPeriodWord_def, wordDrop_zero,
    almostPeriodLength_repeatWord_pair_of_ne (by decide : (1 : Fin 4) ≠ 0)]
  exact wordPrefix_repeatWord_length [1, 0] (by simp)

end AlmostPeriodicWords

/-! ### 2. Action of Unconditional Cycles on Almost Periodic Words -/

section UnconditionalCycleAction

/-- If `h : TreeAut X` forms an unconditional cycle of length `c` and `v : ℕ → X` is periodic with
period `t`, then `h • v` is periodic with period `Nat.lcm t c`. -/
theorem IsUnconditionalCycleOfLength.periodic_smul {X : Type*} {h : TreeAut X} {c t : ℕ}
    (hh : IsUnconditionalCycleOfLength h c) {v : ℕ → X} (hv : Function.Periodic v t) :
    Function.Periodic (h • v) (Nat.lcm t c) := by
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_left t c
  have hvL : Function.Periodic v (Nat.lcm t c) := by
    rw [hk, Nat.mul_comm]
    exact hv.nat_mul k
  have hdrop_v : wordDrop v (Nat.lcm t c) = v := by
    funext m
    rw [wordDrop_apply, Nat.add_comm]
    exact hvL m
  have hrest : h.restrict (wordPrefix v (Nat.lcm t c)) = h :=
    hh.restrict_eq_of_dvd (by rw [length_wordPrefix]; exact Nat.dvd_lcm_right t c)
  have hdrop_smul : wordDrop (h • v) (Nat.lcm t c) = h • v := by
    rw [wordDrop_smul, hrest, hdrop_v]
  intro m
  calc (h • v) (m + Nat.lcm t c)
      = wordDrop (h • v) (Nat.lcm t c) m := by rw [wordDrop_apply, Nat.add_comm]
    _ = (h • v) m := congrFun hdrop_smul m

/-- If `w : ℕ → X` is `l`-almost periodic and the section `g.restrict (wordPrefix w l)` forms an
unconditional cycle of length `c`, then `g • w` is `l`-almost periodic and its minimal period length
`almostPeriodLength l (g • w)` divides `Nat.lcm (almostPeriodLength l w) c`. -/
theorem isAlmostPeriodic_smul_and_dvd_lcm {X : Type*} {g : TreeAut X} {l c : ℕ} {w : ℕ → X}
    (hw : IsAlmostPeriodic l w)
    (huc : IsUnconditionalCycleOfLength (g.restrict (wordPrefix w l)) c) :
    IsAlmostPeriodic l (g • w) ∧
      almostPeriodLength l (g • w) ∣ Nat.lcm (almostPeriodLength l w) c := by
  have hlcm_pos : 0 < Nat.lcm (almostPeriodLength l w) c :=
    Nat.lcm_pos (almostPeriodLength_pos_iff.mpr hw) huc.1
  have hper : Function.Periodic (wordDrop (g • w) l) (Nat.lcm (almostPeriodLength l w) c) := by
    rw [wordDrop_smul]
    exact huc.periodic_smul hw.periodic_wordDrop
  exact almostPeriodLength_dvd_of_periodic hlcm_pos hper

/-- Bounded-step form of `isAlmostPeriodic_smul_and_dvd_lcm`: if `w : ℕ → X` is `l`-almost periodic
and moves `g` into an unconditional cycle of length `c` in `s ≤ l` steps, then `g • w` is `l`-almost
periodic and `almostPeriodLength l (g • w)` divides `Nat.lcm (almostPeriodLength l w) c`. -/
theorem isAlmostPeriodic_smul_and_dvd_lcm_of_steps {X : Type*} {g : TreeAut X} {l c : ℕ}
    {w : ℕ → X} (hw : IsAlmostPeriodic l w)
    (hsteps : ∃ s ≤ l, IsUnconditionalCycleOfLength (g.restrict (wordPrefix w s)) c) :
    IsAlmostPeriodic l (g • w) ∧
      almostPeriodLength l (g • w) ∣ Nat.lcm (almostPeriodLength l w) c := by
  obtain ⟨s, hsl, hs⟩ := hsteps
  have hsplit : wordPrefix w l = wordPrefix w s ++ wordPrefix (wordDrop w s) (l - s) := by
    conv_lhs => rw [← Nat.add_sub_of_le hsl]
    exact wordPrefix_add w s (l - s)
  refine isAlmostPeriodic_smul_and_dvd_lcm hw ?_
  rw [hsplit, restrict_append]
  exact hs.restrict _

end UnconditionalCycleAction

/-! ### 3. Factorial-Period Sets `P_n^l`, Maximal UC Length `n(l)`, and Partial Invariance -/

section FactorialPeriodSetAndMaxUcLength

/-- Set $P_n^l$ of `l`-almost periodic infinite words `w : ℕ → X` whose minimal period length
`almostPeriodLength l w` divides `n!`. -/
@[expose] def almostPeriodicFactSet (X : Type*) (l n : ℕ) : Set (ℕ → X) :=
  {w : ℕ → X | IsAlmostPeriodic l w ∧ almostPeriodLength l w ∣ n.factorial}

/-- Definitional unfolding of `almostPeriodicFactSet`. -/
theorem almostPeriodicFactSet_def (X : Type*) (l n : ℕ) :
    almostPeriodicFactSet X l n =
      {w : ℕ → X | IsAlmostPeriodic l w ∧ almostPeriodLength l w ∣ n.factorial} := rfl

/-- Membership characterization for `almostPeriodicFactSet`. -/
@[simp, grind =]
theorem mem_almostPeriodicFactSet_iff {X : Type*} {l n : ℕ} {w : ℕ → X} :
    w ∈ almostPeriodicFactSet X l n ↔
      IsAlmostPeriodic l w ∧ almostPeriodLength l w ∣ n.factorial := Iff.rfl

/-- Since `0 < n!`, `w ∈ almostPeriodicFactSet X l n` holds if and only if
`almostPeriodLength l w ∣ n.factorial`. -/
theorem mem_almostPeriodicFactSet_iff_dvd {X : Type*} {l n : ℕ} {w : ℕ → X} :
    w ∈ almostPeriodicFactSet X l n ↔ almostPeriodLength l w ∣ n.factorial := by
  refine ⟨And.right, fun hdvd ↦ ⟨?_, hdvd⟩⟩
  rw [← almostPeriodLength_pos_iff, Nat.pos_iff_ne_zero]
  exact ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero n) hdvd

/-- Maximal minimal unconditional-cycle length `n(l)` among all level-`l` vertex sections of
`g : TreeAut X` over a finite alphabet `X`. -/
@[expose] noncomputable def maxUcLength {X : Type*} [Finite X] (g : TreeAut X) (l : ℕ) : ℕ := by
  classical
  have := Fintype.ofFinite X
  exact Finset.univ.sup fun u : List.Vector X l ↦ ucLength (g.restrict u.toList)

/-- Every word `v` of length `l` has `ucLength (g.restrict v) ≤ maxUcLength g l`. -/
theorem ucLength_restrict_le_maxUcLength {X : Type*} [Finite X] (g : TreeAut X) {l : ℕ}
    (v : List X) (hv : v.length = l) :
    ucLength (g.restrict v) ≤ maxUcLength g l := by
  rw [maxUcLength]
  refine Finset.le_sup (b := ⟨v, hv⟩)
    (f := fun u : List.Vector X l ↦ ucLength (g.restrict u.toList)) ?_
  exact @Finset.mem_univ (List.Vector X l) ?_ ⟨v, hv⟩

/-- Upper-bound characterization of `maxUcLength g l`: `maxUcLength g l ≤ c` if and only if every
word `v` of length `l` satisfies `ucLength (g.restrict v) ≤ c`. -/
theorem maxUcLength_le_iff {X : Type*} [Finite X] {g : TreeAut X} {l c : ℕ} :
    maxUcLength g l ≤ c ↔ ∀ v : List X, v.length = l → ucLength (g.restrict v) ≤ c := by
  refine ⟨fun h v hv ↦ (ucLength_restrict_le_maxUcLength g v hv).trans h, fun h ↦ ?_⟩
  rw [maxUcLength]
  exact Finset.sup_le fun u _ ↦ h u.toList u.toList_length

/-- Maximal minimal UC length at depth `l` is invariant under group inversion. -/
@[simp, grind =]
theorem maxUcLength_inv {X : Type*} [Finite X] (g : TreeAut X) (l : ℕ) :
    maxUcLength g⁻¹ l = maxUcLength g l := by
  have hle : ∀ h : TreeAut X, maxUcLength h⁻¹ l ≤ maxUcLength h l := fun h ↦
    maxUcLength_le_iff.mpr fun v hv ↦ by
      rw [restrict_inv, ucLength_inv]
      exact ucLength_restrict_le_maxUcLength h (h⁻¹ v) (by simp [hv])
  exact le_antisymm (hle g) (inv_inv g ▸ hle g⁻¹)

/-- Over a finite alphabet `X`, whenever `maxUcLength g l ≤ c`, the boundary action of `g` maps
`almostPeriodicFactSet X l c \ nonCyclicInfWords g l` into `almostPeriodicFactSet X l c`. -/
theorem image_almostPeriodicFactSet_diff_nonCyclicInfWords_subset {X : Type*} [Finite X]
    (g : TreeAut X) {l c : ℕ} (hc : maxUcLength g l ≤ c) :
    (g • ·) '' (almostPeriodicFactSet X l c \ nonCyclicInfWords g l) ⊆
      almostPeriodicFactSet X l c := by
  rintro _ ⟨w, ⟨⟨hw, ht_dvd⟩, hw_nc⟩, rfl⟩
  have huc : IsUnconditionalCycle (g.restrict (wordPrefix w l)) :=
    notMem_nonCyclicInfWords_iff.mp hw_nc
  set k := ucLength (g.restrict (wordPrefix w l))
  have hk_pos : 0 < k := ucLength_pos_iff.mpr huc
  have hk_le : k ≤ c :=
    (ucLength_restrict_le_maxUcLength g (wordPrefix w l) (length_wordPrefix w l)).trans hc
  have hk_dvd : k ∣ c.factorial := Nat.dvd_factorial hk_pos hk_le
  obtain ⟨hgw, hdvd_lcm⟩ :=
    isAlmostPeriodic_smul_and_dvd_lcm hw huc.isUnconditionalCycleOfLength_ucLength
  exact ⟨hgw, hdvd_lcm.trans (Nat.lcm_dvd ht_dvd hk_dvd)⟩

end FactorialPeriodSetAndMaxUcLength

/-! ### 4. Primitive Period Set `𝕋_N`, Fiber Decomposition `P_{(T)}^l`, and Non-Paradoxicality -/

section FiberDecompositionAndNonParadoxicality

/-- A finite word `T : List X` is a primitive period word if it is nonempty and its infinite
repetition `repeatWord T` has minimal positive period `T.length`. -/
@[expose] def IsPrimitivePeriodWord {X : Type*} (T : List X) : Prop :=
  ∃ hT : T ≠ [], almostPeriodLength 0 (repeatWord T hT) = T.length

/-- Definitional unfolding of `TreeAut.IsPrimitivePeriodWord`. -/
theorem isPrimitivePeriodWord_def {X : Type*} (T : List X) :
    IsPrimitivePeriodWord T =
      ∃ hT : T ≠ [], almostPeriodLength 0 (repeatWord T hT) = T.length := rfl

/-- Equivalence characterization of `TreeAut.IsPrimitivePeriodWord`. -/
@[grind =]
theorem isPrimitivePeriodWord_iff {X : Type*} {T : List X} :
    IsPrimitivePeriodWord T ↔
      ∃ hT : T ≠ [], almostPeriodLength 0 (repeatWord T hT) = T.length := Iff.rfl

/-- Every primitive period word is nonempty. -/
theorem IsPrimitivePeriodWord.ne_nil {X : Type*} {T : List X} (h : IsPrimitivePeriodWord T) :
    T ≠ [] := h.choose

/-- Evaluating `almostPeriodLength 0 (repeatWord T hT)` on a primitive period word `T` recovers
`T.length`. -/
theorem IsPrimitivePeriodWord.almostPeriodLength_repeatWord {X : Type*} {T : List X}
    (h : IsPrimitivePeriodWord T) (hT : T ≠ []) :
    almostPeriodLength 0 (repeatWord T hT) = T.length :=
  h.choose_spec

/-- Every singleton word `[x]` is a primitive period word of length `1`. -/
theorem isPrimitivePeriodWord_singleton {X : Type*} (x : X) :
    IsPrimitivePeriodWord [x] := by
  refine ⟨List.cons_ne_nil x [], ?_⟩
  have hper : Function.Periodic (wordDrop (repeatWord [x] (List.cons_ne_nil x [])) 0) 1 := by
    rw [wordDrop_zero]
    exact periodic_repeatWord [x] (List.cons_ne_nil x [])
  exact Nat.dvd_one.mp (almostPeriodLength_dvd_of_periodic Nat.one_pos hper).2

/-- Every pair `[a, b]` of distinct letters `a ≠ b` is a primitive period word of length `2`. -/
theorem isPrimitivePeriodWord_pair_of_ne {X : Type*} {a b : X} (hab : a ≠ b) :
    IsPrimitivePeriodWord [a, b] :=
  ⟨by simp, almostPeriodLength_repeatWord_pair_of_ne hab⟩

/-- For any `l`-almost periodic word `w`, its minimal period word `almostPeriodWord l w` is a
primitive period word. -/
theorem IsAlmostPeriodic.isPrimitivePeriodWord_almostPeriodWord {X : Type*} {l : ℕ} {w : ℕ → X}
    (hw : IsAlmostPeriodic l w) :
    IsPrimitivePeriodWord (almostPeriodWord l w) := by
  refine ⟨hw.almostPeriodWord_ne_nil, ?_⟩
  have hdrop : wordDrop (repeatWord (almostPeriodWord l w) hw.almostPeriodWord_ne_nil) 0 =
      wordDrop w l := by
    rw [wordDrop_zero, ← hw.wordDrop_eq_repeatWord]
  rw [almostPeriodLength_congr_wordDrop hdrop, length_almostPeriodWord]

/-- Set $\mathbb{T}_N$ of primitive period words `T : List X` whose length divides `N!`. -/
@[expose] def primitivePeriodsDvdFact (X : Type*) (N : ℕ) : Set (List X) :=
  {T : List X | IsPrimitivePeriodWord T ∧ T.length ∣ N.factorial}

/-- Definitional unfolding of `TreeAut.primitivePeriodsDvdFact`. -/
theorem primitivePeriodsDvdFact_def (X : Type*) (N : ℕ) :
    primitivePeriodsDvdFact X N =
      {T : List X | IsPrimitivePeriodWord T ∧ T.length ∣ N.factorial} := rfl

/-- Membership characterization for `TreeAut.primitivePeriodsDvdFact`. -/
@[simp, grind =]
theorem mem_primitivePeriodsDvdFact_iff {X : Type*} {N : ℕ} {T : List X} :
    T ∈ primitivePeriodsDvdFact X N ↔ IsPrimitivePeriodWord T ∧ T.length ∣ N.factorial := Iff.rfl

/-- Every singleton word `[x]` belongs to `primitivePeriodsDvdFact X N`. -/
theorem singleton_mem_primitivePeriodsDvdFact {X : Type*} (x : X) (N : ℕ) :
    [x] ∈ primitivePeriodsDvdFact X N :=
  ⟨isPrimitivePeriodWord_singleton x, by simp⟩

/-- Over any nonempty alphabet `X`, `primitivePeriodsDvdFact X N` is nonempty. -/
theorem nonempty_primitivePeriodsDvdFact {X : Type*} [Nonempty X] (N : ℕ) :
    (primitivePeriodsDvdFact X N).Nonempty :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨[x₀], singleton_mem_primitivePeriodsDvdFact x₀ N⟩

/-- Over any finite alphabet `X`, `primitivePeriodsDvdFact X N` is finite. -/
theorem finite_primitivePeriodsDvdFact {X : Type*} [Finite X] (N : ℕ) :
    (primitivePeriodsDvdFact X N).Finite := by
  let emb : primitivePeriodsDvdFact X N → Σ k : Fin (N.factorial + 1), List.Vector X k.val :=
    fun T ↦ ⟨⟨T.1.length, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.factorial_pos N) T.2.2)⟩,
      ⟨T.1, rfl⟩⟩
  have hemb : Function.Injective emb := fun T₁ T₂ h ↦
    Subtype.ext (congrArg (fun s : Σ k : Fin (N.factorial + 1), List.Vector X k.val ↦ s.2.toList) h)
  exact Set.finite_coe_iff.mp (Finite.of_injective emb hemb)

/-- Over any finite nonempty alphabet `X`, `Nat.card (primitivePeriodsDvdFact X N)` is positive. -/
theorem natCard_primitivePeriodsDvdFact_pos {X : Type*} [Finite X] [Nonempty X] (N : ℕ) :
    0 < Nat.card (primitivePeriodsDvdFact X N) := by
  have : Finite (primitivePeriodsDvdFact X N) := (finite_primitivePeriodsDvdFact N).to_subtype
  have : Nonempty (primitivePeriodsDvdFact X N) := (nonempty_primitivePeriodsDvdFact N).to_subtype
  exact Nat.card_pos

/-- Fiber $P_{(T)}^l$ of `l`-almost periodic infinite words `w : ℕ → X` whose minimal period word at
offset `l` equals `T`. -/
@[expose] def almostPeriodicWithPeriod {X : Type*} (l : ℕ) (T : List X) : Set (ℕ → X) :=
  {w : ℕ → X | IsAlmostPeriodic l w ∧ almostPeriodWord l w = T}

/-- Definitional unfolding of `TreeAut.almostPeriodicWithPeriod`. -/
theorem almostPeriodicWithPeriod_def {X : Type*} (l : ℕ) (T : List X) :
    almostPeriodicWithPeriod l T =
      {w : ℕ → X | IsAlmostPeriodic l w ∧ almostPeriodWord l w = T} := rfl

/-- Membership characterization for `TreeAut.almostPeriodicWithPeriod`. -/
@[simp, grind =]
theorem mem_almostPeriodicWithPeriod_iff {X : Type*} {l : ℕ} {T : List X} {w : ℕ → X} :
    w ∈ almostPeriodicWithPeriod l T ↔ IsAlmostPeriodic l w ∧ almostPeriodWord l w = T := Iff.rfl

/-- For any primitive period word `T`, `almostPeriodicWithPeriod l T` consists of all infinite words
whose `l`-step tail equals `repeatWord T`. -/
theorem IsPrimitivePeriodWord.almostPeriodicWithPeriod_eq {X : Type*} {T : List X}
    (hprim : IsPrimitivePeriodWord T) (l : ℕ) (hT : T ≠ [] := hprim.ne_nil) :
    almostPeriodicWithPeriod l T = {w : ℕ → X | wordDrop w l = repeatWord T hT} := by
  ext w
  simp only [mem_almostPeriodicWithPeriod_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hw, hword⟩ ↦ ?_, fun hdrop ↦ ?_⟩
  · subst hword
    exact hw.wordDrop_eq_repeatWord
  · have hw : IsAlmostPeriodic l w := by
      rw [isAlmostPeriodic_iff, hdrop]
      exact isPeriodicWord_repeatWord T hT
    have hdrop0 : wordDrop w l = wordDrop (repeatWord T hT) 0 := by
      rw [hdrop, wordDrop_zero]
    have hlen : almostPeriodLength l w = T.length := by
      rw [almostPeriodLength_congr_wordDrop hdrop0, hprim.almostPeriodLength_repeatWord hT]
    refine ⟨hw, ?_⟩
    rw [almostPeriodWord_def, hdrop, hlen, wordPrefix_repeatWord_length]

/-- For `T ∈ primitivePeriodsDvdFact X N`, `almostPeriodicWithPeriod l T` coincides with the tail
cylinder `{w | wordDrop w l = repeatWord T hT.1.ne_nil}`. -/
theorem almostPeriodicWithPeriod_eq_of_mem_primitivePeriodsDvdFact {X : Type*} {l N : ℕ}
    {T : List X} (hT : T ∈ primitivePeriodsDvdFact X N) :
    almostPeriodicWithPeriod l T = {w : ℕ → X | wordDrop w l = repeatWord T hT.1.ne_nil} :=
  hT.1.almostPeriodicWithPeriod_eq l

/-- Distinct period words index pairwise disjoint fibers `almostPeriodicWithPeriod l T`. -/
theorem pairwiseDisjoint_almostPeriodicWithPeriod (X : Type*) (l N : ℕ) :
    (primitivePeriodsDvdFact X N).PairwiseDisjoint (almostPeriodicWithPeriod (X := X) l) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ hne (hw₁.2.symm.trans hw₂.2)

/-- Disjoint-union decomposition $P_N^l = \bigsqcup_{T \in \mathbb{T}_N} P_{(T)}^l$. -/
theorem biUnion_almostPeriodicWithPeriod_eq (X : Type*) (l N : ℕ) :
    (⋃ T ∈ primitivePeriodsDvdFact X N, almostPeriodicWithPeriod l T) =
      almostPeriodicFactSet X l N := by
  ext w
  simp only [Set.mem_iUnion, mem_primitivePeriodsDvdFact_iff, mem_almostPeriodicWithPeriod_iff,
    mem_almostPeriodicFactSet_iff]
  refine ⟨?_, fun ⟨hw, hdvd⟩ ↦
    ⟨almostPeriodWord l w, ⟨hw.isPrimitivePeriodWord_almostPeriodWord, by simpa using hdvd⟩,
      hw, rfl⟩⟩
  rintro ⟨T, ⟨_, hdvd⟩, hw, rfl⟩
  exact ⟨hw, by simpa using hdvd⟩

/-- Fiber decomposition of the non-cyclic intersection
$P_N^l \cap \mathbb{NC}(g, l) = \bigsqcup_{T \in \mathbb{T}_N} (P_{(T)}^l \cap \mathbb{NC}(g, l))$.
-/
theorem biUnion_almostPeriodicWithPeriod_inter_nonCyclicInfWords_eq {X : Type*} (g : TreeAut X)
    (l N : ℕ) :
    (⋃ T ∈ primitivePeriodsDvdFact X N, almostPeriodicWithPeriod l T ∩ nonCyclicInfWords g l) =
      almostPeriodicFactSet X l N ∩ nonCyclicInfWords g l := by
  rw [← Set.iUnion₂_inter, biUnion_almostPeriodicWithPeriod_eq]

/-- Over a finite alphabet `X`, each fiber `almostPeriodicWithPeriod l T` with
`T ∈ primitivePeriodsDvdFact X N` is finite. -/
theorem finite_almostPeriodicWithPeriod {X : Type*} [Finite X] {l N : ℕ} {T : List X}
    (hT : T ∈ primitivePeriodsDvdFact X N) :
    (almostPeriodicWithPeriod l T).Finite := by
  rw [almostPeriodicWithPeriod_eq_of_mem_primitivePeriodsDvdFact hT]
  exact Set.finite_coe_iff.mp
    (Finite.of_equiv (List.Vector X l) (cylinderEquiv (repeatWord T hT.1.ne_nil) l))

/-- Over a finite alphabet `X`, each fiber `almostPeriodicWithPeriod l T` with
`T ∈ primitivePeriodsDvdFact X N` has cardinality `|X|^l`. -/
theorem natCard_almostPeriodicWithPeriod {X : Type*} [Finite X] {l N : ℕ} {T : List X}
    (hT : T ∈ primitivePeriodsDvdFact X N) :
    Nat.card (almostPeriodicWithPeriod l T) = Nat.card X ^ l := by
  classical
  cases nonempty_fintype X
  rw [almostPeriodicWithPeriod_eq_of_mem_primitivePeriodsDvdFact hT]
  calc Nat.card {w : ℕ → X | wordDrop w l = repeatWord T hT.1.ne_nil}
      = Nat.card (List.Vector X l) :=
        (Nat.card_congr (cylinderEquiv (repeatWord T hT.1.ne_nil) l)).symm
    _ = Nat.card X ^ l := by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_vector]

/-- For every `T ∈ primitivePeriodsDvdFact X N`, the intersection
`almostPeriodicWithPeriod l T ∩ nonCyclicInfWords g l` has cardinality `nonCyclicCount g l`. -/
theorem natCard_almostPeriodicWithPeriod_inter_nonCyclicInfWords {X : Type*} (g : TreeAut X)
    {l N : ℕ} {T : List X} (hT : T ∈ primitivePeriodsDvdFact X N) :
    Nat.card (almostPeriodicWithPeriod l T ∩ nonCyclicInfWords g l : Set (ℕ → X)) =
      nonCyclicCount g l := by
  rw [almostPeriodicWithPeriod_eq_of_mem_primitivePeriodsDvdFact hT]
  exact card_wordDrop_eq_inter_nonCyclicInfWords g l (repeatWord T hT.1.ne_nil)

private theorem natCard_biUnion_const {α β : Type*} {I : Set α} (hI : I.Finite) {F : α → Set β}
    (hF_fin : ∀ i ∈ I, (F i).Finite) (hdisj : I.PairwiseDisjoint F) {k : ℕ}
    (hcard : ∀ i ∈ I, Nat.card (F i) = k) :
    Nat.card (⋃ i ∈ I, F i) = Nat.card I * k := by
  classical
  let G : α → Finset β := fun i ↦ if hi : i ∈ I then (hF_fin i hi).toFinset else ∅
  let U : Finset β := hI.toFinset.biUnion G
  have hG_coe : ∀ {i : α}, i ∈ I → (G i : Set β) = F i := fun {i} hi ↦ by
    simp only [G, hi, ↓reduceDIte, Set.Finite.coe_toFinset]
  have hG_mem : ∀ {i : α}, i ∈ I → ∀ x : β, x ∈ G i ↔ x ∈ F i := fun {i} hi x ↦ by
    simp [G, hi]
  have hU_coe : (U : Set β) = ⋃ i ∈ I, F i := by
    ext x
    simp only [U, Finset.coe_biUnion, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, (hG_mem hi x).mp hx⟩,
      fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, (hG_mem hi x).mpr hx⟩⟩
  have hG_disj : (hI.toFinset : Set α).PairwiseDisjoint G := by
    intro i hi j hj hij
    have hi' : i ∈ I := hI.mem_toFinset.mp hi
    have hj' : j ∈ I := hI.mem_toFinset.mp hj
    change Disjoint (G i) (G j)
    rw [← Finset.disjoint_coe, hG_coe hi', hG_coe hj']
    exact hdisj hi' hj' hij
  have hG_card : ∀ i ∈ hI.toFinset, (G i).card = k := fun i hi ↦ by
    have hi' : i ∈ I := hI.mem_toFinset.mp hi
    rw [← Set.ncard_coe_finset, hG_coe hi', ← Nat.card_coe_set_eq, hcard i hi']
  have hI_card : hI.toFinset.card = Nat.card I := by
    rw [← Set.ncard_coe_finset, hI.coe_toFinset, Nat.card_coe_set_eq]
  rw [← hU_coe, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion hG_disj,
    Finset.sum_congr rfl hG_card, Finset.sum_const, smul_eq_mul, hI_card]

/-- Over a finite alphabet `X`, `almostPeriodicFactSet X l N` is finite. -/
theorem finite_almostPeriodicFactSet {X : Type*} [Finite X] (l N : ℕ) :
    (almostPeriodicFactSet X l N).Finite := by
  rw [← biUnion_almostPeriodicWithPeriod_eq]
  exact (finite_primitivePeriodsDvdFact N).biUnion fun _ hT ↦ finite_almostPeriodicWithPeriod hT

/-- Over a nonempty alphabet `X`, `almostPeriodicFactSet X l N` is nonempty. -/
theorem nonempty_almostPeriodicFactSet {X : Type*} [Nonempty X] (l N : ℕ) :
    (almostPeriodicFactSet X l N).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun _ ↦ x₀, ?_⟩
  obtain ⟨hw, hdvd⟩ := almostPeriodLength_dvd_of_periodic (l := l) (w := fun _ ↦ x₀)
    Nat.one_pos (fun _ ↦ rfl)
  exact ⟨hw, hdvd.trans (one_dvd _)⟩

/-- Exact cardinality $|P_N^l| = |\mathbb{T}_N| \cdot |X|^l$ over a finite alphabet `X`. -/
theorem natCard_almostPeriodicFactSet {X : Type*} [Finite X] (l N : ℕ) :
    Nat.card (almostPeriodicFactSet X l N) =
      Nat.card (primitivePeriodsDvdFact X N) * Nat.card X ^ l := by
  rw [← biUnion_almostPeriodicWithPeriod_eq]
  exact natCard_biUnion_const (finite_primitivePeriodsDvdFact N)
    (fun _ hT ↦ finite_almostPeriodicWithPeriod hT)
    (pairwiseDisjoint_almostPeriodicWithPeriod X l N)
    (fun _ hT ↦ natCard_almostPeriodicWithPeriod hT)

/-- Exact cardinality $|P_N^l \cap \mathbb{NC}(g, l)| = |\mathbb{T}_N| \cdot NC(g, l)$ over a
finite alphabet `X`. -/
theorem natCard_almostPeriodicFactSet_inter_nonCyclicInfWords {X : Type*} [Finite X]
    (g : TreeAut X) (l N : ℕ) :
    Nat.card (almostPeriodicFactSet X l N ∩ nonCyclicInfWords g l : Set (ℕ → X)) =
      Nat.card (primitivePeriodsDvdFact X N) * nonCyclicCount g l := by
  rw [← biUnion_almostPeriodicWithPeriod_inter_nonCyclicInfWords_eq]
  exact natCard_biUnion_const (finite_primitivePeriodsDvdFact N)
    (fun _ hT ↦ (finite_almostPeriodicWithPeriod hT).inter_of_left _)
    ((pairwiseDisjoint_almostPeriodicWithPeriod X l N).mono fun _ ↦ Set.inter_subset_left)
    (fun _ hT ↦ natCard_almostPeriodicWithPeriod_inter_nonCyclicInfWords g hT)

/-- Escape bound for `almostPeriodicFactSet X l N`: if `maxUcLength g l ≤ N`, at most
`Nat.card (primitivePeriodsDvdFact X N) * nonCyclicCount g l` words in `P_N^l` are moved outside
`P_N^l` by `g`. -/
theorem natCard_almostPeriodicFactSet_escape_le {X : Type*} [Finite X] (g : TreeAut X)
    {l N : ℕ} (hN : maxUcLength g l ≤ N) :
    Nat.card {w : ℕ → X | w ∈ almostPeriodicFactSet X l N ∧ g • w ∉ almostPeriodicFactSet X l N} ≤
      Nat.card (primitivePeriodsDvdFact X N) * nonCyclicCount g l := by
  have hsub :
      {w : ℕ → X | w ∈ almostPeriodicFactSet X l N ∧ g • w ∉ almostPeriodicFactSet X l N} ⊆
        almostPeriodicFactSet X l N ∩ nonCyclicInfWords g l := by
    rintro w ⟨hw_in, hw_out⟩
    refine ⟨hw_in, ?_⟩
    by_contra hw_nc
    exact hw_out (image_almostPeriodicFactSet_diff_nonCyclicInfWords_subset g hN
      ⟨w, ⟨hw_in, hw_nc⟩, rfl⟩)
  rw [← natCard_almostPeriodicFactSet_inter_nonCyclicInfWords g l N, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hsub ((finite_almostPeriodicFactSet l N).inter_of_left _)

/-- Over any finite nontrivial alphabet `X`, the boundary `ℕ → X` of infinite words is not
paradoxical under the action of `almostCyclicSubgroup X` ($G_1$). -/
theorem not_paradoxical_almostCyclicSubgroup {X : Type*} [Finite X] [Nontrivial X] :
    ¬ TauCeti.Paradoxical (almostCyclicSubgroup X) (Set.univ : Set (ℕ → X)) := by
  refine not_paradoxical_univ_of_forall_escape fun d h ↦ ?_
  have ho :
      (fun l : ℕ ↦ ∑ i : Fin d, (nonCyclicCount ((h i).1⁻¹) l : ℝ)) =o[Filter.atTop]
        (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l)) := by
    have hfn :
        (fun l : ℕ ↦ ∑ i : Fin d, (nonCyclicCount ((h i).1⁻¹) l : ℝ)) =
          ∑ i : Fin d, fun l : ℕ ↦ (nonCyclicCount ((h i).1⁻¹) l : ℝ) :=
      funext fun _ ↦ by simp
    rw [hfn]
    exact Asymptotics.IsLittleO.sum fun i _ ↦
      isAlmostCyclic_iff.mp ((almostCyclicSubgroup X).inv_mem (h i).2)
  have hg_pos : ∀ l : ℕ, (0 : ℝ) < ‖((Nat.card X : ℝ) ^ l)‖ := fun l ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_pos (Nat.cast_pos.mpr (zero_lt_one.trans Finite.one_lt_card)) l
  obtain ⟨l, hl⟩ := Filter.eventually_atTop.mp
    (ho.eventuallyLT_norm_of_eventually_pos (Filter.Eventually.of_forall hg_pos))
  have hlt_real := hl l le_rfl
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hlt_real
  have hsum_lt : ∑ i : Fin d, nonCyclicCount ((h i).1⁻¹) l < Nat.card X ^ l := by
    exact_mod_cast hlt_real
  let N : ℕ := Finset.univ.sup fun i : Fin d ↦ maxUcLength (h i).1 l
  refine ⟨almostPeriodicFactSet X l N, finite_almostPeriodicFactSet l N,
    nonempty_almostPeriodicFactSet l N, ?_⟩
  have hescape : ∀ i : Fin d,
      Nat.card {w : ℕ → X |
          w ∈ almostPeriodicFactSet X l N ∧ (h i)⁻¹ • w ∉ almostPeriodicFactSet X l N} ≤
        Nat.card (primitivePeriodsDvdFact X N) * nonCyclicCount ((h i).1⁻¹) l := fun i ↦ by
    have hi_le : maxUcLength ((h i).1⁻¹) l ≤ N := by
      rw [maxUcLength_inv]
      exact Finset.le_sup (f := fun j : Fin d ↦ maxUcLength (h j).1 l) (Finset.mem_univ i)
    exact natCard_almostPeriodicFactSet_escape_le ((h i).1⁻¹) hi_le
  calc ∑ i : Fin d, Nat.card {w : ℕ → X |
          w ∈ almostPeriodicFactSet X l N ∧ (h i)⁻¹ • w ∉ almostPeriodicFactSet X l N}
      ≤ ∑ i : Fin d, Nat.card (primitivePeriodsDvdFact X N) * nonCyclicCount ((h i).1⁻¹) l :=
        Finset.sum_le_sum fun i _ ↦ hescape i
    _ = Nat.card (primitivePeriodsDvdFact X N) * ∑ i : Fin d, nonCyclicCount ((h i).1⁻¹) l := by
        rw [← Finset.mul_sum]
    _ < Nat.card (primitivePeriodsDvdFact X N) * Nat.card X ^ l :=
        Nat.mul_lt_mul_of_pos_left hsum_lt (natCard_primitivePeriodsDvdFact_pos N)
    _ = Nat.card (almostPeriodicFactSet X l N) := (natCard_almostPeriodicFactSet l N).symm

/-- Over any finite nontrivial alphabet `X`, the left action of `almostCyclicSubgroup X` ($G_1$) on
the space `ℕ → X` of infinite words is amenable. -/
theorem isAmenable_almostCyclicSubgroup {X : Type*} [Finite X] [Nontrivial X] :
    MulAction.IsAmenable (almostCyclicSubgroup X) (ℕ → X) :=
  MulAction.isAmenable_iff_not_paradoxical.mpr not_paradoxical_almostCyclicSubgroup

/-- Any subgroup `H ≤ almostCyclicSubgroup X` over a finite nontrivial alphabet `X` acts
non-paradoxically on the space `ℕ → X` of infinite words. -/
theorem not_paradoxical_of_le_almostCyclicSubgroup {X : Type*} [Finite X] [Nontrivial X]
    {H : Subgroup (TreeAut X)} (hH : H ≤ almostCyclicSubgroup X) :
    ¬ TauCeti.Paradoxical H (Set.univ : Set (ℕ → X)) :=
  fun hP ↦ not_paradoxical_almostCyclicSubgroup
    (hP.of_smul_eq (Subgroup.inclusion hH) fun _ _ ↦ rfl)

/-- Any subgroup `H ≤ almostCyclicSubgroup X` over a finite nontrivial alphabet `X` acts amenably
on the space `ℕ → X` of infinite words. -/
theorem isAmenable_of_le_almostCyclicSubgroup {X : Type*} [Finite X] [Nontrivial X]
    {H : Subgroup (TreeAut X)} (hH : H ≤ almostCyclicSubgroup X) :
    MulAction.IsAmenable H (ℕ → X) :=
  MulAction.isAmenable_iff_not_paradoxical.mpr (not_paradoxical_of_le_almostCyclicSubgroup hH)

/-- For any permutation `σ : Equiv.Perm X` of a finite nontrivial alphabet `X`, the cyclic subgroup
generated by the 1-state constant permutation automaton `constPermAut σ` acts non-paradoxically on
`ℕ → X`. -/
theorem not_paradoxical_zpowers_constPermAut {X : Type*} [Finite X] [Nontrivial X]
    (σ : Equiv.Perm X) :
    ¬ TauCeti.Paradoxical (Subgroup.zpowers (constPermAut σ)) (Set.univ : Set (ℕ → X)) :=
  not_paradoxical_of_le_almostCyclicSubgroup
    (Subgroup.zpowers_le.mpr (constPermAut_mem_almostCyclicSubgroup σ))

end FiberDecompositionAndNonParadoxicality

/-! ### 5. Subgroup Hierarchy `G₀ < G₁` and Non-Abelian Intended-Domain Witness -/

section SubgroupHierarchy

/-- Since `1 : TreeAut X` is an unconditional cycle, `nonCyclicSectionSet g l` is contained in
`nonTrivialSectionSet g l`. -/
theorem nonCyclicSectionSet_subset_nonTrivialSectionSet {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonCyclicSectionSet g l ⊆ nonTrivialSectionSet g l := fun _ hw ↦ by
  rw [mem_nonCyclicSectionSet_iff] at hw
  rw [mem_nonTrivialSectionSet_iff]
  exact fun h1 ↦ hw (h1 ▸ isUnconditionalCycle_one)

/-- Over a finite alphabet `X`, the non-cyclic section count is bounded above by the nontrivial
section count: $NC(g, l) \le NS(g, l)$. -/
theorem nonCyclicCount_le_nonTrivialCount {X : Type*} [Finite X] (g : TreeAut X) (l : ℕ) :
    nonCyclicCount g l ≤ nonTrivialCount g l := by
  cases nonempty_fintype X
  rw [nonCyclicCount_def, nonTrivialCount_def, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (nonCyclicSectionSet_subset_nonTrivialSectionSet g l)

/-- Over a finite alphabet `X`, every almost-trivial rooted tree automorphism is almost cyclic. -/
theorem IsAlmostTrivial.isAlmostCyclic {X : Type*} [Finite X] {g : TreeAut X}
    (hg : IsAlmostTrivial g) : IsAlmostCyclic g := by
  rw [isAlmostTrivial_iff] at hg
  rw [isAlmostCyclic_iff]
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun l ↦ ?_)).trans_isLittleO hg
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast nonCyclicCount_le_nonTrivialCount g l

/-- Over a finite alphabet `X`, the almost-trivial subgroup `almostTrivialSubgroup X` ($G_0$) is
contained in the almost-cyclic subgroup `almostCyclicSubgroup X` ($G_1$). -/
theorem almostTrivialSubgroup_le_almostCyclicSubgroup (X : Type*) [Finite X] :
    almostTrivialSubgroup X ≤ almostCyclicSubgroup X := fun _ hg ↦
  mem_almostCyclicSubgroup_iff.mpr (mem_almostTrivialSubgroup_iff.mp hg).isAlmostCyclic

/-- For any non-identity alphabet permutation `σ ≠ 1` over a finite alphabet `X`, every length-`l`
word moves `constPermAut σ` to a nontrivial section, so $NS(\mathrm{constPermAut}(\sigma), l) =
|X|^l$. -/
theorem nonTrivialCount_constPermAut_of_ne_one {X : Type*} [Finite X] {σ : Equiv.Perm X}
    (hσ : σ ≠ 1) (l : ℕ) : nonTrivialCount (constPermAut σ) l = Nat.card X ^ l := by
  cases nonempty_fintype X
  have hset : nonTrivialSectionSet (constPermAut σ) l = Set.univ :=
    Set.eq_univ_of_forall fun w ↦
      mem_nonTrivialSectionSet_iff.mpr (restrict_constPermAut_ne_one_of_ne_one hσ w.toList)
  rw [nonTrivialCount_def, hset, Nat.card_coe_set_eq, Set.ncard_univ,
    Nat.card_eq_fintype_card, card_vector, Nat.card_eq_fintype_card]

/-- Over a finite nontrivial alphabet `X`, the 1-state constant permutation automaton
`constPermAut σ` of any non-identity permutation `σ ≠ 1` does not belong to
`almostTrivialSubgroup X` ($G_0$). -/
theorem constPermAut_notMem_almostTrivialSubgroup {X : Type*} [Finite X] [Nontrivial X]
    {σ : Equiv.Perm X} (hσ : σ ≠ 1) : constPermAut σ ∉ almostTrivialSubgroup X := by
  intro hmem
  have htend := isAlmostTrivial_iff_tendsto_div.mp (mem_almostTrivialSubgroup_iff.mp hmem)
  have hpos : (0 : ℝ) < Nat.card X :=
    Nat.cast_pos.mpr (zero_lt_one.trans Finite.one_lt_card)
  have hconst :
      (fun l : ℕ ↦ (nonTrivialCount (constPermAut σ) l : ℝ) / (Nat.card X : ℝ) ^ l) =
        fun _ : ℕ ↦ (1 : ℝ) := by
    funext l
    rw [nonTrivialCount_constPermAut_of_ne_one hσ l, Nat.cast_pow,
      div_self (pow_ne_zero l hpos.ne')]
  rw [hconst] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Over any finite nontrivial alphabet `X`, `almostTrivialSubgroup X` ($G_0$) is a strict subgroup
of `almostCyclicSubgroup X` ($G_1$). -/
theorem almostTrivialSubgroup_lt_almostCyclicSubgroup (X : Type*) [Finite X] [Nontrivial X] :
    almostTrivialSubgroup X < almostCyclicSubgroup X := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hswap : Equiv.swap x y ≠ 1 := fun h ↦ hxy <| by
    have hx := congrArg (fun p : Equiv.Perm X ↦ p x) h
    simpa [Equiv.swap_apply_left] using hx.symm
  exact lt_of_le_not_ge (almostTrivialSubgroup_le_almostCyclicSubgroup X) fun hge ↦
    constPermAut_notMem_almostTrivialSubgroup hswap (hge (constPermAut_mem_almostCyclicSubgroup _))

section Fin2Extended

open TreeAut.Fin2

/-- Subgroup of `TreeAut (Fin 2)` generated by the First Grigorchuk group `Fin2.grigorchukGroup`
and the 1-state binary bit-flip involution `constPermAut (Equiv.swap 0 1)`. -/
@[expose] def extendedGrigorchukGroup : Subgroup (TreeAut (Fin 2)) :=
  Fin2.grigorchukGroup ⊔ Subgroup.zpowers (constPermAut (Equiv.swap 0 1))

/-- Definitional unfolding of `extendedGrigorchukGroup`. -/
theorem extendedGrigorchukGroup_def :
    extendedGrigorchukGroup =
      Fin2.grigorchukGroup ⊔ Subgroup.zpowers (constPermAut (Equiv.swap 0 1)) := rfl

/-- `extendedGrigorchukGroup` is infinite, as it contains the infinite First Grigorchuk group
`Fin2.grigorchukGroup`. -/
instance instInfiniteExtendedGrigorchukGroup : Infinite extendedGrigorchukGroup :=
  Infinite.of_injective
    (fun g : grigorchukGroup ↦ (⟨g.1, Subgroup.mem_sup_left g.2⟩ : extendedGrigorchukGroup))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- `extendedGrigorchukGroup` is non-abelian, witnessed by the non-commuting generators
`grigorchukA` and `grigorchukB`. -/
theorem exists_mul_ne_mul_extendedGrigorchukGroup :
    ∃ g h : extendedGrigorchukGroup, g * h ≠ h * g :=
  ⟨⟨grigorchukA, Subgroup.mem_sup_left grigorchukA_mem_grigorchukGroup⟩,
   ⟨grigorchukB, Subgroup.mem_sup_left grigorchukB_mem_grigorchukGroup⟩,
   fun h ↦ grigorchukA_mul_grigorchukB_ne (congrArg Subtype.val h)⟩

/-- `extendedGrigorchukGroup` is not contained in `almostTrivialSubgroup (Fin 2)` ($G_0$), as
`constPermAut (Equiv.swap 0 1)` belongs to `extendedGrigorchukGroup` yet lies outside $G_0$. -/
theorem not_extendedGrigorchukGroup_le_almostTrivialSubgroup :
    ¬ extendedGrigorchukGroup ≤ almostTrivialSubgroup (Fin 2) := by
  intro hle
  have hswap : Equiv.swap (0 : Fin 2) 1 ≠ 1 :=
    fun h ↦ absurd (congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h) (by decide)
  have hmem : constPermAut (Equiv.swap (0 : Fin 2) 1) ∈ extendedGrigorchukGroup :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  exact constPermAut_notMem_almostTrivialSubgroup hswap (hle hmem)

/-- `extendedGrigorchukGroup` is contained in `almostCyclicSubgroup (Fin 2)` ($G_1$). -/
theorem extendedGrigorchukGroup_le_almostCyclicSubgroup :
    extendedGrigorchukGroup ≤ almostCyclicSubgroup (Fin 2) :=
  sup_le
    (grigorchukGroup_le_almostTrivialSubgroup.trans
      (almostTrivialSubgroup_le_almostCyclicSubgroup (Fin 2)))
    (Subgroup.zpowers_le.mpr (constPermAut_mem_almostCyclicSubgroup _))

/-- The binary infinite-word space `ℕ → Fin 2` is not paradoxical under the action of
`extendedGrigorchukGroup`. -/
theorem not_paradoxical_extendedGrigorchukGroup :
    ¬ TauCeti.Paradoxical extendedGrigorchukGroup (Set.univ : Set (ℕ → Fin 2)) :=
  not_paradoxical_of_le_almostCyclicSubgroup extendedGrigorchukGroup_le_almostCyclicSubgroup

/-- The action of `extendedGrigorchukGroup` on the binary infinite-word space `ℕ → Fin 2` is
amenable. -/
theorem isAmenable_extendedGrigorchukGroup :
    MulAction.IsAmenable extendedGrigorchukGroup (ℕ → Fin 2) :=
  isAmenable_of_le_almostCyclicSubgroup extendedGrigorchukGroup_le_almostCyclicSubgroup

end Fin2Extended

end SubgroupHierarchy

end Papers.arxiv_1811_10059
