module

public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary
public import Papers.arxiv_1811_10059.Defs

/-!
# Unconditional Cycles, Non-Cyclic Section Counts, and the Subgroup `G₁`

Formalization of the first half of Section 3 of `arXiv:1811.10059v1` (*Non-paradoxical action of
automata groups on infinite words* by Victoriia Korchemna), under standard Lean axioms:

1. **Unconditional cycles (UCs) on invertible Mealy automata and rooted tree automorphisms**:
   State-level unconditional cycles `Mealy.IsUnconditionalCycle` and bounded-step UC entry
   `Mealy.MovesToUCInSteps`, level-homogeneous tree automorphisms `IsLevelHomogeneous` and their
   coordinatewise boundary action, unconditional cycles `IsUnconditionalCycleOfLength` and
   `IsUnconditionalCycle` on `TreeAut X`, exact equivalence with finite-cycle Mealy realizations
   (`isUnconditionalCycleOfLength_iff_exists_mealyAutomaton`), inversion invariance, and minimal
   UC length `ucLength` dividing every valid cycle period.
2. **LCM composition law for unconditional cycles**:
   Cartesian-product cycle construction of exact minimal length `Nat.lcm n m` on sequential Mealy
   compositions (`Mealy.isUnconditionalCycle_seqComp_lcm` and `Mealy.movesToUCInSteps_seqComp_lcm`)
   and the induced section composition laws `isUnconditionalCycleOfLength_seq_mul_lcm` and
   `isUnconditionalCycleOfLength_mul_lcm` on `TreeAut X`.
3. **Non-cyclic counts `NC(g, l)`, cylinder sets `ℕℂ(g, l)`, the subgroup `G₁`, and 1-state
   permutation automata**:
   Non-cyclic level-`l` section sets `nonCyclicSectionSet`, counts `nonCyclicCount`, and
   infinite-word subsets `nonCyclicInfWords`, inversion invariance `nonCyclicCount_inv` and
   subadditivity `nonCyclicCount_mul_le`, the subgroup `almostCyclicSubgroup` ($G_1$) where
   $NC(g, l) = o(|X|^l)$, and the 1-state constant permutation / involution automaton
   `constPermAut` whose sections never reach `1` when `σ ≠ 1` yet always lie in `G₁`.

## Main declarations

* `Papers.arxiv_1811_10059.Mealy.IsUnconditionalCycle`,
  `Papers.arxiv_1811_10059.Mealy.IsUnconditionalCycle.inv`,
  `Papers.arxiv_1811_10059.Mealy.MovesToUCInSteps`,
  `Papers.arxiv_1811_10059.Mealy.isUnconditionalCycle_seqComp_lcm`,
  `Papers.arxiv_1811_10059.Mealy.movesToUCInSteps_seqComp_lcm`
* `Papers.arxiv_1811_10059.IsLevelHomogeneous`,
  `Papers.arxiv_1811_10059.IsLevelHomogeneous.smul_infWord_apply`,
  `Papers.arxiv_1811_10059.IsUnconditionalCycleOfLength`,
  `Papers.arxiv_1811_10059.IsUnconditionalCycleOfLength.restrict_eq_of_dvd`,
  `Papers.arxiv_1811_10059.isUnconditionalCycleOfLength_iff_exists_mealyAutomaton`,
  `Papers.arxiv_1811_10059.IsUnconditionalCycle`,
  `Papers.arxiv_1811_10059.exists_le_isUnconditionalCycleOfLength_take_iff`,
  `Papers.arxiv_1811_10059.ucLength`,
  `Papers.arxiv_1811_10059.IsUnconditionalCycleOfLength.ucLength_dvd`,
  `Papers.arxiv_1811_10059.isUnconditionalCycleOfLength_seq_mul_lcm`,
  `Papers.arxiv_1811_10059.isUnconditionalCycleOfLength_mul_lcm`
* `Papers.arxiv_1811_10059.nonCyclicSectionSet`, `Papers.arxiv_1811_10059.nonCyclicCount`,
  `Papers.arxiv_1811_10059.nonCyclicInfWords`,
  `Papers.arxiv_1811_10059.card_wordDrop_eq_inter_nonCyclicInfWords`,
  `Papers.arxiv_1811_10059.nonCyclicCount_inv`, `Papers.arxiv_1811_10059.nonCyclicCount_mul_le`,
  `Papers.arxiv_1811_10059.IsAlmostCyclic`, `Papers.arxiv_1811_10059.almostCyclicSubgroup`,
  `Papers.arxiv_1811_10059.constPermAut`,
  `Papers.arxiv_1811_10059.constPermAut_mem_almostCyclicSubgroup`

## Source correspondence

* `ActionOfAutomataGroups.tex` (`arXiv:1811.10059v1`):
  * Section 3 opening example `moorInv` (lines 136–140): `constPermAut`, `restrict_constPermAut`,
    `smul_infWord_constPermAut`, `constPermAut_ne_one_iff`,
    `restrict_constPermAut_ne_one_of_ne_one`, `isUnconditionalCycleOfLength_constPermAut`,
    `constPermAut_mul`, `nonCyclicCount_constPermAut`, `constPermAut_mem_almostCyclicSubgroup`.
  * Definition 1 & UC remarks (lines 142–146): `Mealy.IsUnconditionalCycle`,
    `Mealy.MovesToUCInSteps`, `IsLevelHomogeneous`, `IsUnconditionalCycleOfLength`,
    `isUnconditionalCycleOfLength_iff_exists_mealyAutomaton`, `IsUnconditionalCycle`,
    `isUnconditionalCycleOfLength_one`, `isUnconditionalCycle_one`,
    `Mealy.IsTrivialState.isUnconditionalCycleOfLength_toTreeAut`,
    `exists_le_isUnconditionalCycleOfLength_take_iff`, `ucLength`.
  * Proposition 2 (lines 148–154): `Mealy.isUnconditionalCycle_seqComp_lcm`,
    `Mealy.movesToUCInSteps_seqComp_lcm`, `isUnconditionalCycleOfLength_seq_mul_lcm`,
    `isUnconditionalCycleOfLength_mul_lcm`.
  * `NC(g, l)`, `ℕℂ(g, l)`, Proposition 3, and subgroup `G₁` (lines 156–174):
    `nonCyclicSectionSet`, `nonCyclicCount`, `nonCyclicInfWords`,
    `card_wordDrop_eq_inter_nonCyclicInfWords`, `nonCyclicCount_inv`, `nonCyclicCount_mul_le`,
    `nonCyclicCount_seq_mul_le`, `IsAlmostCyclic`, `isAlmostCyclic_iff_tendsto_div`,
    `almostCyclicSubgroup`.
-/

public section

open TreeAut

namespace Papers.arxiv_1811_10059

private theorem take_apply {X : Type*} (g : TreeAut X) (w : List X) (k : ℕ) :
    (g w).take k = g (w.take k) := by
  have hpref : g (w.take k) <+: g w := g.isPrefix_apply (List.take_prefix k w)
  rw [List.prefix_iff_eq_take, g.length_apply, List.length_take, ← g.length_apply w,
    ← List.take_take, List.take_length] at hpref
  exact hpref.symm

/-! ### 1. Unconditional Cycles on Invertible Mealy Automata -/

namespace Mealy

section UnconditionalCycle

open TreeAut.MealyAutomaton

variable {Q S X : Type*}

/-- States `c 0, ..., c (n - 1)` of an invertible Mealy automaton `M` form an unconditional cycle
(UC) of positive length `n` if every single-letter transition from `c i` is independent of the
input letter `x : X` and advances to `c ((i + 1) mod n)`. -/
@[expose] def IsUnconditionalCycle (M : MealyAutomaton Q X) {n : ℕ} (hn : 0 < n)
    (c : Fin n → Q) : Prop :=
  ∀ (i : Fin n) (x : X), M.step (c i) x = c ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Definitional unfolding of `Mealy.IsUnconditionalCycle`. -/
theorem isUnconditionalCycle_def (M : MealyAutomaton Q X) {n : ℕ} (hn : 0 < n) (c : Fin n → Q) :
    IsUnconditionalCycle M hn c =
      ∀ (i : Fin n) (x : X), M.step (c i) x = c ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Equivalence characterization of `Mealy.IsUnconditionalCycle`. -/
@[simp, grind =]
theorem isUnconditionalCycle_iff {M : MealyAutomaton Q X} {n : ℕ} {hn : 0 < n} {c : Fin n → Q} :
    IsUnconditionalCycle M hn c ↔
      ∀ (i : Fin n) (x : X), M.step (c i) x = c ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := Iff.rfl

/-- Along any finite word `v`, an unconditional cycle `c` advances its index by `v.length` modulo
`n`, regardless of the letters of `v`. -/
theorem IsUnconditionalCycle.stepWord {M : MealyAutomaton Q X} {n : ℕ} {hn : 0 < n}
    {c : Fin n → Q} (hc : IsUnconditionalCycle M hn c) (i : Fin n) (v : List X) :
    M.stepWord (c i) v = c ⟨(i.val + v.length) % n, Nat.mod_lt _ hn⟩ := by
  induction v generalizing i with
  | nil =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | cons x v ih =>
    rw [stepWord_cons, hc i x, ih]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, List.length_cons, Nat.add_assoc, Nat.add_comm 1 v.length]

/-- Along any infinite word `w`, at step `k` an unconditional cycle `c` is at state
`c ((i + k) mod n)`. -/
theorem IsUnconditionalCycle.stepInf {M : MealyAutomaton Q X} {n : ℕ} {hn : 0 < n}
    {c : Fin n → Q} (hc : IsUnconditionalCycle M hn c) (i : Fin n) (w : ℕ → X) (k : ℕ) :
    M.stepInf (c i) w k = c ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ := by
  rw [congrFun (M.stepInf_def (c i) w) k, hc.stepWord, length_wordPrefix]

/-- Swapping input and output labels to form the inverse Mealy automaton `M.inv` preserves every
unconditional cycle on `Q`. -/
theorem IsUnconditionalCycle.inv {M : MealyAutomaton Q X} {n : ℕ} {hn : 0 < n}
    {c : Fin n → Q} (hc : IsUnconditionalCycle M hn c) :
    IsUnconditionalCycle M.inv hn c :=
  fun i y ↦ by rw [step_inv]; exact hc i ((M.output (c i))⁻¹ y)

/-- A finite word `w` moves state `q` of `M` to an unconditional cycle of length `n` in `s` steps
if `s ≤ w.length` and after reading the length-`s` prefix `w.take s`, `M` enters a state belonging
to an unconditional cycle of length `n`. -/
@[expose] def MovesToUCInSteps (M : MealyAutomaton Q X) (q : Q) (w : List X) (n s : ℕ) : Prop :=
  s ≤ w.length ∧
    ∃ (hn : 0 < n) (c : Fin n → Q) (i : Fin n),
      IsUnconditionalCycle M hn c ∧ M.stepWord q (w.take s) = c i

/-- Definitional unfolding of `Mealy.MovesToUCInSteps`. -/
theorem movesToUCInSteps_def (M : MealyAutomaton Q X) (q : Q) (w : List X) (n s : ℕ) :
    MovesToUCInSteps M q w n s =
      (s ≤ w.length ∧
        ∃ (hn : 0 < n) (c : Fin n → Q) (i : Fin n),
          IsUnconditionalCycle M hn c ∧ M.stepWord q (w.take s) = c i) := rfl

/-- Equivalence characterization of `Mealy.MovesToUCInSteps`. -/
@[grind =]
theorem movesToUCInSteps_iff {M : MealyAutomaton Q X} {q : Q} {w : List X} {n s : ℕ} :
    MovesToUCInSteps M q w n s ↔
      s ≤ w.length ∧
        ∃ (hn : 0 < n) (c : Fin n → Q) (i : Fin n),
          IsUnconditionalCycle M hn c ∧ M.stepWord q (w.take s) = c i := Iff.rfl

/-- Once `M` reaches an unconditional cycle of length `n` after `s` steps of `w`, it remains in
that same unconditional cycle at every later step `t` with `s ≤ t ≤ w.length`. -/
theorem MovesToUCInSteps.mono_steps {M : MealyAutomaton Q X} {q : Q} {w : List X} {n s t : ℕ}
    (h : MovesToUCInSteps M q w n s) (hst : s ≤ t) (htw : t ≤ w.length) :
    MovesToUCInSteps M q w n t := by
  obtain ⟨-, hn, c, i, hc, hstep⟩ := h
  refine ⟨htw, hn, c, ⟨(i.val + ((w.take t).drop s).length) % n, Nat.mod_lt _ hn⟩, hc, ?_⟩
  have hsplit : w.take t = w.take s ++ (w.take t).drop s := by
    conv_lhs => rw [← List.take_append_drop s (w.take t)]
    rw [List.take_take, Nat.min_eq_left hst]
  conv_lhs => rw [hsplit]
  rw [stepWord_append, hstep, hc.stepWord]

/-- If `w` moves `q` in `M` to an unconditional cycle of length `n` in `s` steps, then the output
word `M.toTreeAut q w` moves `q` in `M.inv` to the same unconditional cycle in `s` steps. -/
theorem MovesToUCInSteps.inv_toTreeAut {M : MealyAutomaton Q X} {q : Q} {w : List X} {n s : ℕ}
    (h : MovesToUCInSteps M q w n s) :
    MovesToUCInSteps M.inv q (M.toTreeAut q w) n s := by
  obtain ⟨hsw, hn, c, i, hc, hstep⟩ := h
  refine ⟨by simpa using hsw, hn, c, i, hc.inv, ?_⟩
  rw [take_apply, stepWord_inv_toTreeAut, hstep]

/-- Given unconditional cycles `cA` of length `n` in `A` and `cB` of length `m` in `B`, starting at
any `(i₀, j₀)` yields an unconditional cycle of length `Nat.lcm n m` in the sequential composition
`A.seqComp B`; moreover, when `cA` and `cB` are injective, the product cycle has exact minimal
length `Nat.lcm n m` (it is injective on `Fin (Nat.lcm n m)`). -/
theorem isUnconditionalCycle_seqComp_lcm {A : MealyAutomaton Q X} {B : MealyAutomaton S X}
    {n m : ℕ} {hn : 0 < n} {hm : 0 < m} {cA : Fin n → Q} {cB : Fin m → S}
    (hcA : IsUnconditionalCycle A hn cA) (hcB : IsUnconditionalCycle B hm cB)
    (i₀ : Fin n) (j₀ : Fin m) :
    IsUnconditionalCycle (A.seqComp B) (Nat.lcm_pos hn hm)
      (fun k : Fin (Nat.lcm n m) ↦
        (cA ⟨(i₀.val + k.val) % n, Nat.mod_lt _ hn⟩,
         cB ⟨(j₀.val + k.val) % m, Nat.mod_lt _ hm⟩)) ∧
    (Function.Injective cA → Function.Injective cB →
      Function.Injective (fun k : Fin (Nat.lcm n m) ↦
        (cA ⟨(i₀.val + k.val) % n, Nat.mod_lt _ hn⟩,
         cB ⟨(j₀.val + k.val) % m, Nat.mod_lt _ hm⟩))) := by
  refine ⟨fun k x ↦ ?_, fun hinjA hinjB k₁ k₂ heq ↦ ?_⟩
  · rw [step_seqComp, hcA, hcB]
    refine Prod.ext (congrArg cA (Fin.ext ?_)) (congrArg cB (Fin.ext ?_))
    · dsimp only
      have h1 : (i₀.val + k.val) % n + 1 ≡ i₀.val + (k.val + 1) [MOD n] := by
        rw [← Nat.add_assoc]
        exact (Nat.mod_modEq _ n).add_right 1
      have h2 : i₀.val + (k.val + 1) % Nat.lcm n m ≡ i₀.val + (k.val + 1) [MOD n] :=
        ((Nat.mod_modEq (k.val + 1) (Nat.lcm n m)).of_dvd (Nat.dvd_lcm_left n m)).add_left i₀.val
      exact h1.trans h2.symm
    · dsimp only
      have h1 : (j₀.val + k.val) % m + 1 ≡ j₀.val + (k.val + 1) [MOD m] := by
        rw [← Nat.add_assoc]
        exact (Nat.mod_modEq _ m).add_right 1
      have h2 : j₀.val + (k.val + 1) % Nat.lcm n m ≡ j₀.val + (k.val + 1) [MOD m] :=
        ((Nat.mod_modEq (k.val + 1) (Nat.lcm n m)).of_dvd (Nat.dvd_lcm_right n m)).add_left j₀.val
      exact h1.trans h2.symm
  · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hmA : i₀.val + k₁.val ≡ i₀.val + k₂.val [MOD n] := Fin.mk.inj (hinjA h1)
    have hmB : j₀.val + k₁.val ≡ j₀.val + k₂.val [MOD m] := Fin.mk.inj (hinjB h2)
    have hlcm : k₁.val ≡ k₂.val [MOD Nat.lcm n m] :=
      Nat.mod_lcm (hmA.add_left_cancel' i₀.val) (hmB.add_left_cancel' j₀.val)
    exact Fin.ext (hlcm.eq_of_lt_of_lt k₁.isLt k₂.isLt)

/-- If `w` moves state `q` of `A` to a UC of length `n` in `s` steps and `A.toTreeAut q w` moves
state `r` of `B` to a UC of length `m` in `t` steps, then `w` moves `(q, r)` in `A.seqComp B` to a
UC of length `Nat.lcm n m` in `max s t` steps. -/
theorem movesToUCInSteps_seqComp_lcm {A : MealyAutomaton Q X} {B : MealyAutomaton S X}
    {q : Q} {r : S} {w : List X} {n m s t : ℕ}
    (hA : MovesToUCInSteps A q w n s) (hB : MovesToUCInSteps B r (A.toTreeAut q w) m t) :
    MovesToUCInSteps (A.seqComp B) (q, r) w (Nat.lcm n m) (max s t) := by
  have htw : t ≤ w.length := by simpa using hB.1
  have hk : max s t ≤ w.length := max_le hA.1 htw
  obtain ⟨-, hn, cA, i₀, hcA, hstepA⟩ := hA.mono_steps (le_max_left s t) hk
  obtain ⟨-, hm, cB, j₀, hcB, hstepB⟩ :=
    hB.mono_steps (le_max_right s t) (by simpa using hk)
  rw [take_apply] at hstepB
  refine ⟨hk, Nat.lcm_pos hn hm, _, ⟨0, Nat.lcm_pos hn hm⟩,
    (isUnconditionalCycle_seqComp_lcm hcA hcB i₀ j₀).1, ?_⟩
  rw [stepWord_seqComp, hstepA, hstepB]
  simp [Nat.mod_eq_of_lt i₀.isLt, Nat.mod_eq_of_lt j₀.isLt]

end UnconditionalCycle

end Mealy

/-! ### 2. Level-Homogeneous Automorphisms and Unconditional Cycles on `TreeAut` -/

section LevelHomogeneousAndUC

variable {X : Type*}

/-- A rooted tree automorphism `h : TreeAut X` is level-homogeneous if its vertex section
`h.restrict u` depends only on the length `u.length` of `u`. -/
@[expose] def IsLevelHomogeneous (h : TreeAut X) : Prop :=
  ∀ u v : List X, u.length = v.length → h.restrict u = h.restrict v

/-- Definitional unfolding of `IsLevelHomogeneous`. -/
theorem isLevelHomogeneous_def (h : TreeAut X) :
    IsLevelHomogeneous h = ∀ u v : List X, u.length = v.length → h.restrict u = h.restrict v := rfl

/-- Equivalence characterization of `IsLevelHomogeneous`. -/
@[grind =]
theorem isLevelHomogeneous_iff {h : TreeAut X} :
    IsLevelHomogeneous h ↔ ∀ u v : List X, u.length = v.length → h.restrict u = h.restrict v :=
  Iff.rfl

/-- `h` is level-homogeneous if and only if at every finite word `v`, the single-letter section
`(h.restrict v).restrictLetter x` is independent of the letter `x : X`. -/
theorem isLevelHomogeneous_iff_forall_restrictLetter {h : TreeAut X} :
    IsLevelHomogeneous h ↔
      ∀ (v : List X) (x y : X),
        (h.restrict v).restrictLetter x = (h.restrict v).restrictLetter y := by
  refine ⟨fun hh v x y ↦ ?_, fun hlet u ↦ ?_⟩
  · rw [← restrict_singleton, ← restrict_singleton, ← restrict_append, ← restrict_append]
    exact hh (v ++ [x]) (v ++ [y]) (by simp)
  · induction u using List.reverseRecOn with
    | nil =>
      intro v hv
      have hv0 : v = [] := List.length_eq_zero_iff.mp hv.symm
      rw [hv0]
    | append_singleton u' x ih =>
      intro v hv
      rcases List.eq_nil_or_concat v with rfl | ⟨v', y, rfl⟩
      · simp at hv
      · rw [List.length_append, List.length_concat, List.length_singleton] at hv
        have huv : u'.length = v'.length := Nat.succ.inj hv
        rw [List.concat_eq_append, restrict_append, restrict_append, restrict_singleton,
          restrict_singleton, ih v' huv, hlet v' x y]

/-- The identity rooted tree automorphism is level-homogeneous. -/
@[simp]
theorem isLevelHomogeneous_one : IsLevelHomogeneous (1 : TreeAut X) :=
  fun _ _ _ ↦ by simp

/-- Level-homogeneous tree automorphisms are closed under group multiplication. -/
theorem IsLevelHomogeneous.mul {g h : TreeAut X} (hg : IsLevelHomogeneous g)
    (hh : IsLevelHomogeneous h) : IsLevelHomogeneous (g * h) :=
  fun u v huv ↦ by
    rw [restrict_mul, restrict_mul, hg (h u) (h v) (by simp [huv]), hh u v huv]

/-- Level-homogeneous tree automorphisms are closed under group inversion. -/
theorem IsLevelHomogeneous.inv {h : TreeAut X} (hh : IsLevelHomogeneous h) :
    IsLevelHomogeneous h⁻¹ :=
  fun u v huv ↦ by
    rw [restrict_inv, restrict_inv, hh (h⁻¹ u) (h⁻¹ v) (by simp [huv])]

/-- `h⁻¹` is level-homogeneous if and only if `h` is level-homogeneous. -/
@[simp, grind =]
theorem isLevelHomogeneous_inv_iff {h : TreeAut X} :
    IsLevelHomogeneous h⁻¹ ↔ IsLevelHomogeneous h :=
  ⟨fun hh ↦ inv_inv h ▸ hh.inv, IsLevelHomogeneous.inv⟩

/-- Every vertex section of a level-homogeneous tree automorphism is level-homogeneous. -/
theorem IsLevelHomogeneous.restrict {h : TreeAut X} (hh : IsLevelHomogeneous h) (u : List X) :
    IsLevelHomogeneous (h.restrict u) :=
  fun v₁ v₂ hv ↦ by
    rw [← restrict_append, ← restrict_append]
    exact hh (u ++ v₁) (u ++ v₂) (by simp [hv])

/-- A level-homogeneous automorphism acts coordinatewise on infinite words: the `k`-th letter of
`h • w` depends only on `k` and `w k`. -/
theorem IsLevelHomogeneous.smul_infWord_apply {h : TreeAut X} (hh : IsLevelHomogeneous h)
    (w₁ w₂ : ℕ → X) (k : ℕ) (hw : w₁ k = w₂ k) :
    (h • w₁) k = (h • w₂) k := by
  rw [TreeAut.smul_infWord_apply, TreeAut.smul_infWord_apply,
    hh (wordPrefix w₁ k) (wordPrefix w₂ k) (by simp), hw]

/-- A rooted tree automorphism `h : TreeAut X` forms an unconditional cycle of length `n` if
`0 < n`, `h` is level-homogeneous, and every word `v` of length `n` has section `h.restrict v = h`.
-/
@[expose] def IsUnconditionalCycleOfLength (h : TreeAut X) (n : ℕ) : Prop :=
  0 < n ∧ IsLevelHomogeneous h ∧ ∀ v : List X, v.length = n → h.restrict v = h

/-- Definitional unfolding of `IsUnconditionalCycleOfLength`. -/
theorem isUnconditionalCycleOfLength_def (h : TreeAut X) (n : ℕ) :
    IsUnconditionalCycleOfLength h n =
      (0 < n ∧ IsLevelHomogeneous h ∧ ∀ v : List X, v.length = n → h.restrict v = h) := rfl

/-- Equivalence characterization of `IsUnconditionalCycleOfLength`. -/
@[grind =]
theorem isUnconditionalCycleOfLength_iff {h : TreeAut X} {n : ℕ} :
    IsUnconditionalCycleOfLength h n ↔
      0 < n ∧ IsLevelHomogeneous h ∧ ∀ v : List X, v.length = n → h.restrict v = h := Iff.rfl

/-- If `h` forms an unconditional cycle of length `n`, then `h.restrict v = h` for every word `v`
whose length is a multiple of `n`. -/
theorem IsUnconditionalCycleOfLength.restrict_eq_of_dvd {h : TreeAut X} {n : ℕ}
    (hh : IsUnconditionalCycleOfLength h n) {v : List X} (hdvd : n ∣ v.length) :
    h.restrict v = h := by
  obtain ⟨k, hk⟩ := hdvd
  induction k generalizing v with
  | zero =>
    rw [Nat.mul_zero, List.length_eq_zero_iff] at hk
    simp [hk]
  | succ k ih =>
    rw [Nat.mul_succ] at hk
    have hle : n * k ≤ v.length := by omega
    have hsplit : v = v.take (n * k) ++ v.drop (n * k) :=
      (List.take_append_drop (n * k) v).symm
    rw [hsplit, restrict_append, ih (by simp [List.length_take, Nat.min_eq_left hle]),
      hh.2.2 _ (by simp [List.length_drop, hk])]

/-- Any positive multiple `m` of an unconditional-cycle period `n` of `h` is also an
unconditional-cycle period of `h`. -/
theorem IsUnconditionalCycleOfLength.dvd {h : TreeAut X} {n m : ℕ}
    (hh : IsUnconditionalCycleOfLength h n) (hm : 0 < m) (hdvd : n ∣ m) :
    IsUnconditionalCycleOfLength h m :=
  ⟨hm, hh.2.1, fun _ hv ↦ hh.restrict_eq_of_dvd (hv ▸ hdvd)⟩

/-- Every vertex section `h.restrict u` of an unconditional cycle of length `n` is also an
unconditional cycle of length `n`. -/
theorem IsUnconditionalCycleOfLength.restrict {h : TreeAut X} {n : ℕ}
    (hh : IsUnconditionalCycleOfLength h n) (u : List X) :
    IsUnconditionalCycleOfLength (h.restrict u) n := by
  refine ⟨hh.1, hh.2.1.restrict u, fun v hv ↦ ?_⟩
  rw [← restrict_append]
  let p := (u ++ v).take n
  let q := (u ++ v).drop n
  have hp : p.length = n := by
    simp [p, List.length_take, hv]
  have hq : q.length = u.length := by
    simp [q, List.length_drop, hv]
  have hpq : u ++ v = p ++ q := (List.take_append_drop n (u ++ v)).symm
  rw [hpq, restrict_append, hh.2.2 p hp, hh.2.1 q u hq]

/-- Every state in a Mealy unconditional cycle of length `n` induces a tree automorphism satisfying
`IsUnconditionalCycleOfLength n`. -/
theorem Mealy.IsUnconditionalCycle.isUnconditionalCycleOfLength_toTreeAut {Q X : Type*}
    {M : MealyAutomaton Q X} {n : ℕ} {hn : 0 < n} {c : Fin n → Q}
    (hc : Mealy.IsUnconditionalCycle M hn c) (i : Fin n) :
    IsUnconditionalCycleOfLength (M.toTreeAut (c i)) n := by
  refine ⟨hn, fun u v huv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [M.restrict_toTreeAut, M.restrict_toTreeAut, hc.stepWord, hc.stepWord, huv]
  · rw [M.restrict_toTreeAut, hc.stepWord]
    congr 2
    apply Fin.ext
    simp [hv, Nat.mod_eq_of_lt i.isLt]

/-- If `w` moves state `q` of `M` to a UC of length `n` in `s` steps, then the section of
`M.toTreeAut q` at `w.take s` satisfies `IsUnconditionalCycleOfLength n`. -/
theorem Mealy.MovesToUCInSteps.isUnconditionalCycleOfLength_restrict_take {Q X : Type*}
    {M : MealyAutomaton Q X} {q : Q} {w : List X} {n s : ℕ}
    (h : Mealy.MovesToUCInSteps M q w n s) :
    IsUnconditionalCycleOfLength ((M.toTreeAut q).restrict (w.take s)) n := by
  obtain ⟨-, hn, c, i, hc, hstep⟩ := h
  rw [M.restrict_toTreeAut, hstep]
  exact hc.isUnconditionalCycleOfLength_toTreeAut i

/-- Exact Mealy realization equivalence: `h : TreeAut X` forms an unconditional cycle of length `n`
if and only if `0 < n` and `h` is realized by state `0` of an invertible Mealy automaton on
`Fin n` whose states `id : Fin n → Fin n` form an unconditional cycle. -/
theorem isUnconditionalCycleOfLength_iff_exists_mealyAutomaton {h : TreeAut X} {n : ℕ} :
    IsUnconditionalCycleOfLength h n ↔
      ∃ (hn : 0 < n) (M : MealyAutomaton (Fin n) X),
        Mealy.IsUnconditionalCycle M hn id ∧ M.toTreeAut ⟨0, hn⟩ = h := by
  classical
  refine ⟨fun ⟨hn, hlh, hper⟩ ↦ ?_, fun ⟨hn, M, hc, hM⟩ ↦ ?_⟩
  · let g : Fin n → TreeAut X := fun i ↦
      if hX : Nonempty X then h.restrict (List.replicate i.val (Classical.choice hX)) else h
    let M : MealyAutomaton (Fin n) X :=
      { output := fun i ↦ (g i).firstLevelPerm
        step := fun i _ ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ }
    have hg0 : g ⟨0, hn⟩ = h := by
      simp only [g]
      split_ifs <;> simp
    have hg_wreath : ∀ i : Fin n, g i = wreathMk (M.output i) (fun x ↦ g (M.step i x)) := by
      intro i
      rw [← wreathMk_firstLevelPerm_restrictLetter (g i)]
      congr 1
      funext x
      have hgi : g i = h.restrict (List.replicate i.val x) := by
        dsimp only [g]
        rw [dite_eq_left_of_eq_true (eq_true ⟨x⟩)]
        exact hlh _ _ (by simp)
      have hgnext : g (M.step i x) = h.restrict (List.replicate ((i.val + 1) % n) x) := by
        dsimp only [g, M]
        rw [dite_eq_left_of_eq_true (eq_true ⟨x⟩)]
        exact hlh _ _ (by simp)
      rw [hgi, hgnext, ← restrict_singleton, ← restrict_append,
        hlh (List.replicate i.val x ++ [x]) (List.replicate (i.val + 1) x) (by simp)]
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i.val + 1 = n := by omega
        rw [heq, Nat.mod_self, List.replicate_zero, restrict_nil,
          hper (List.replicate n x) (List.length_replicate)]
    exact ⟨hn, M, fun _ _ ↦ rfl, (M.eq_toTreeAut_of_wreathMk hg_wreath ⟨0, hn⟩).symm.trans hg0⟩
  · rw [← hM]
    exact hc.isUnconditionalCycleOfLength_toTreeAut ⟨0, hn⟩

/-- A rooted tree automorphism `h : TreeAut X` is an unconditional cycle if it forms an
unconditional cycle of some positive length `n`. -/
@[expose] def IsUnconditionalCycle (h : TreeAut X) : Prop :=
  ∃ n : ℕ, IsUnconditionalCycleOfLength h n

/-- Definitional unfolding of `IsUnconditionalCycle`. -/
theorem isUnconditionalCycle_def (h : TreeAut X) :
    IsUnconditionalCycle h = ∃ n : ℕ, IsUnconditionalCycleOfLength h n := rfl

/-- Equivalence characterization of `IsUnconditionalCycle`. -/
@[grind =]
theorem isUnconditionalCycle_iff {h : TreeAut X} :
    IsUnconditionalCycle h ↔ ∃ n : ℕ, IsUnconditionalCycleOfLength h n := Iff.rfl

/-- An automorphism satisfying `IsUnconditionalCycleOfLength n` satisfies `IsUnconditionalCycle`. -/
theorem IsUnconditionalCycleOfLength.isUnconditionalCycle {h : TreeAut X} {n : ℕ}
    (hh : IsUnconditionalCycleOfLength h n) : IsUnconditionalCycle h :=
  ⟨n, hh⟩

/-- Every unconditional cycle on `TreeAut X` is level-homogeneous. -/
theorem IsUnconditionalCycle.isLevelHomogeneous {h : TreeAut X} (hh : IsUnconditionalCycle h) :
    IsLevelHomogeneous h :=
  let ⟨_, hn⟩ := hh
  hn.2.1

/-- Every vertex section of an unconditional cycle on `TreeAut X` is an unconditional cycle. -/
theorem IsUnconditionalCycle.restrict {h : TreeAut X} (hh : IsUnconditionalCycle h) (u : List X) :
    IsUnconditionalCycle (h.restrict u) :=
  let ⟨n, hn⟩ := hh
  ⟨n, hn.restrict u⟩

/-- The identity rooted tree automorphism `1` is an unconditional cycle of length `1`. -/
theorem isUnconditionalCycleOfLength_one : IsUnconditionalCycleOfLength (1 : TreeAut X) 1 :=
  ⟨Nat.one_pos, isLevelHomogeneous_one, fun _ _ ↦ one_restrict _⟩

/-- The identity rooted tree automorphism `1` is an unconditional cycle. -/
@[simp, grind .]
theorem isUnconditionalCycle_one : IsUnconditionalCycle (1 : TreeAut X) :=
  ⟨1, isUnconditionalCycleOfLength_one⟩

/-- Any trivial state `q` of an invertible Mealy automaton `M` induces an unconditional cycle of
length `1` in `TreeAut X`. -/
theorem Mealy.IsTrivialState.isUnconditionalCycleOfLength_toTreeAut {Q X : Type*}
    {M : MealyAutomaton Q X} {q : Q} (hq : Mealy.IsTrivialState M q) :
    IsUnconditionalCycleOfLength (M.toTreeAut q) 1 := by
  rw [Mealy.isTrivialState_iff.mp hq]
  exact isUnconditionalCycleOfLength_one

/-- Reaching an unconditional cycle of length `n` after reading some prefix `w.take s` (`s ≤ |w|`)
is equivalent to `IsUnconditionalCycleOfLength (g.restrict w) n`. -/
theorem exists_le_isUnconditionalCycleOfLength_take_iff {g : TreeAut X} {w : List X} {n : ℕ} :
    (∃ s ≤ w.length, IsUnconditionalCycleOfLength (g.restrict (w.take s)) n) ↔
      IsUnconditionalCycleOfLength (g.restrict w) n := by
  refine ⟨fun ⟨s, _, hs⟩ ↦ ?_, fun hw ↦ ⟨w.length, le_rfl, by simpa using hw⟩⟩
  have hw : g.restrict w = (g.restrict (w.take s)).restrict (w.drop s) := by
    rw [← restrict_append, List.take_append_drop]
  rw [hw]
  exact hs.restrict (w.drop s)

/-- If `w` moves state `q` of `M` to a UC of length `n` in `s` steps, then the full section
`(M.toTreeAut q).restrict w` satisfies `IsUnconditionalCycleOfLength n`. -/
theorem Mealy.MovesToUCInSteps.isUnconditionalCycleOfLength_restrict {Q X : Type*}
    {M : MealyAutomaton Q X} {q : Q} {w : List X} {n s : ℕ}
    (h : Mealy.MovesToUCInSteps M q w n s) :
    IsUnconditionalCycleOfLength ((M.toTreeAut q).restrict w) n :=
  exists_le_isUnconditionalCycleOfLength_take_iff.mp
    ⟨s, h.1, h.isUnconditionalCycleOfLength_restrict_take⟩

/-- Unconditional cycles of length `n` on `TreeAut X` are closed under inversion. -/
theorem IsUnconditionalCycleOfLength.inv {h : TreeAut X} {n : ℕ}
    (hh : IsUnconditionalCycleOfLength h n) : IsUnconditionalCycleOfLength h⁻¹ n :=
  ⟨hh.1, hh.2.1.inv, fun v hv ↦ by
    rw [restrict_inv, hh.2.2 (h⁻¹ v) (by simp [hv])]⟩

/-- `h⁻¹` is an unconditional cycle of length `n` if and only if `h` is. -/
theorem isUnconditionalCycleOfLength_inv_iff {h : TreeAut X} {n : ℕ} :
    IsUnconditionalCycleOfLength h⁻¹ n ↔ IsUnconditionalCycleOfLength h n :=
  ⟨fun hh ↦ inv_inv h ▸ hh.inv, IsUnconditionalCycleOfLength.inv⟩

/-- Unconditional cycles on `TreeAut X` are closed under inversion. -/
theorem IsUnconditionalCycle.inv {h : TreeAut X} (hh : IsUnconditionalCycle h) :
    IsUnconditionalCycle h⁻¹ :=
  let ⟨n, hn⟩ := hh
  ⟨n, hn.inv⟩

/-- `h⁻¹` is an unconditional cycle if and only if `h` is an unconditional cycle. -/
@[simp, grind =]
theorem isUnconditionalCycle_inv_iff {h : TreeAut X} :
    IsUnconditionalCycle h⁻¹ ↔ IsUnconditionalCycle h :=
  exists_congr fun _ ↦ isUnconditionalCycleOfLength_inv_iff

/-- Minimal positive cycle length of an unconditional cycle `h : TreeAut X`, or `0` when `h` is not
an unconditional cycle. -/
@[expose] noncomputable def ucLength (h : TreeAut X) : ℕ := by
  classical exact if hh : IsUnconditionalCycle h then Nat.find hh else 0

/-- `ucLength h` is positive if and only if `h` is an unconditional cycle. -/
theorem ucLength_pos_iff {h : TreeAut X} :
    0 < ucLength h ↔ IsUnconditionalCycle h := by
  classical
  rw [ucLength]
  split_ifs with hh
  · exact ⟨fun _ ↦ hh, fun _ ↦ (Nat.find_spec hh).1⟩
  · simp [hh]

/-- `ucLength h = 0` if and only if `h` is not an unconditional cycle. -/
theorem ucLength_eq_zero_iff {h : TreeAut X} :
    ucLength h = 0 ↔ ¬ IsUnconditionalCycle h := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, ucLength_pos_iff, Classical.not_not]

/-- When `h` is an unconditional cycle, `h` forms an unconditional cycle of length `ucLength h`. -/
theorem IsUnconditionalCycle.isUnconditionalCycleOfLength_ucLength {h : TreeAut X}
    (hh : IsUnconditionalCycle h) : IsUnconditionalCycleOfLength h (ucLength h) := by
  classical
  simpa [ucLength, hh] using Nat.find_spec hh

/-- The minimal cycle length `ucLength h` divides every period `n` for which
`IsUnconditionalCycleOfLength h n` holds. -/
theorem IsUnconditionalCycleOfLength.ucLength_dvd {h : TreeAut X} {n : ℕ}
    (hh : IsUnconditionalCycleOfLength h n) : ucLength h ∣ n := by
  classical
  have huc : IsUnconditionalCycle h := ⟨n, hh⟩
  have hd : IsUnconditionalCycleOfLength h (ucLength h) := huc.isUnconditionalCycleOfLength_ucLength
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have hr : 0 < n % ucLength h := Nat.pos_of_ne_zero hmod
  have hlt : n % ucLength h < ucLength h := Nat.mod_lt n hd.1
  have hrem : IsUnconditionalCycleOfLength h (n % ucLength h) := by
    refine ⟨hr, hh.2.1, fun v hv ↦ ?_⟩
    have hv_pos : 0 < v.length := hv ▸ hr
    let u : List X := List.replicate (ucLength h * (n / ucLength h)) v[0]
    have hu : h.restrict u = h := hd.restrict_eq_of_dvd (by simp [u])
    have huv : h.restrict (u ++ v) = h := hh.2.2 (u ++ v) (by
      rw [List.length_append, List.length_replicate, hv, Nat.add_comm, Nat.mod_add_div])
    rwa [restrict_append, hu] at huv
  exact Nat.find_min huc (by simpa [ucLength, huc] using hlt) hrem

/-- The minimal cycle length `ucLength h` is at most any valid UC period `n` of `h`. -/
theorem IsUnconditionalCycleOfLength.ucLength_le {h : TreeAut X} {n : ℕ}
    (hh : IsUnconditionalCycleOfLength h n) : ucLength h ≤ n :=
  Nat.le_of_dvd hh.1 hh.ucLength_dvd

/-- The identity automorphism `1 : TreeAut X` has minimal UC length `1`. -/
@[simp, grind =]
theorem ucLength_one : ucLength (1 : TreeAut X) = 1 :=
  Nat.dvd_one.mp isUnconditionalCycleOfLength_one.ucLength_dvd

/-- Minimal UC length is invariant under group inversion. -/
@[simp, grind =]
theorem ucLength_inv (h : TreeAut X) : ucLength h⁻¹ = ucLength h := by
  by_cases hh : IsUnconditionalCycle h
  · exact Nat.dvd_antisymm hh.isUnconditionalCycleOfLength_ucLength.inv.ucLength_dvd
      (isUnconditionalCycleOfLength_inv_iff.mp
        hh.inv.isUnconditionalCycleOfLength_ucLength).ucLength_dvd
  · rw [ucLength_eq_zero_iff.mpr hh,
      ucLength_eq_zero_iff.mpr (mt isUnconditionalCycle_inv_iff.mp hh)]

/-- Product of two unconditional cycles of lengths `n` and `m` in `TreeAut X` is an unconditional
cycle of length `Nat.lcm n m`. -/
theorem IsUnconditionalCycleOfLength.mul_lcm {g h : TreeAut X} {n m : ℕ}
    (hg : IsUnconditionalCycleOfLength g n) (hh : IsUnconditionalCycleOfLength h m) :
    IsUnconditionalCycleOfLength (g * h) (Nat.lcm n m) := by
  have hlcm : 0 < Nat.lcm n m := Nat.lcm_pos hg.1 hh.1
  have hg' := hg.dvd hlcm (Nat.dvd_lcm_left n m)
  have hh' := hh.dvd hlcm (Nat.dvd_lcm_right n m)
  refine ⟨hlcm, hg.2.1.mul hh.2.1, fun v hv ↦ ?_⟩
  rw [restrict_mul, hg'.2.2 (h v) (by simp [hv]), hh'.2.2 v hv]

/-- Sequential composition law for UC lengths: if `w` moves `g` to an unconditional cycle of length
`n` and `g w` moves `h` to an unconditional cycle of length `m`, then `w` moves the sequential
product `h * g` (`v ↦ h (g v)`) to an unconditional cycle of length `Nat.lcm n m`. -/
theorem isUnconditionalCycleOfLength_seq_mul_lcm {g h : TreeAut X} {w : List X} {n m : ℕ}
    (hg : IsUnconditionalCycleOfLength (g.restrict w) n)
    (hh : IsUnconditionalCycleOfLength (h.restrict (g w)) m) :
    IsUnconditionalCycleOfLength ((h * g).restrict w) (Nat.lcm n m) := by
  rw [restrict_mul, Nat.lcm_comm]; exact hh.mul_lcm hg

/-- Left-action composition law for UC lengths: if `w` moves `h` to an unconditional cycle of
length `m` and `h w` moves `g` to an unconditional cycle of length `n`, then `w` moves `g * h` to
an unconditional cycle of length `Nat.lcm n m`. -/
theorem isUnconditionalCycleOfLength_mul_lcm {g h : TreeAut X} {w : List X} {n m : ℕ}
    (hh : IsUnconditionalCycleOfLength (h.restrict w) m)
    (hg : IsUnconditionalCycleOfLength (g.restrict (h w)) n) :
    IsUnconditionalCycleOfLength ((g * h).restrict w) (Nat.lcm n m) := by
  rw [restrict_mul]; exact hg.mul_lcm hh

/-- If `w` moves `h` to an unconditional cycle and `h w` moves `g` to an unconditional cycle, then
`w` moves `g * h` to an unconditional cycle. -/
theorem isUnconditionalCycle_mul_restrict {g h : TreeAut X} {w : List X}
    (hh : IsUnconditionalCycle (h.restrict w)) (hg : IsUnconditionalCycle (g.restrict (h w))) :
    IsUnconditionalCycle ((g * h).restrict w) :=
  let ⟨m, hm⟩ := hh; let ⟨n, hn⟩ := hg
  ⟨Nat.lcm n m, isUnconditionalCycleOfLength_mul_lcm hm hn⟩

end LevelHomogeneousAndUC

/-! ### 3. `NC(g, l)`, `ℕℂ(g, l)`, Subgroup `G₁`, and 1-State Permutation Automata -/

section NonCyclicCountsAndSubgroup

/-- Set of length-`l` words `w : List.Vector X l` whose section `g.restrict w.toList` is not an
unconditional cycle. -/
@[expose] def nonCyclicSectionSet {X : Type*} (g : TreeAut X) (l : ℕ) : Set (List.Vector X l) :=
  {w | ¬ IsUnconditionalCycle (g.restrict w.toList)}

/-- Definitional unfolding of `nonCyclicSectionSet`. -/
theorem nonCyclicSectionSet_def {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonCyclicSectionSet g l = {w | ¬ IsUnconditionalCycle (g.restrict w.toList)} := rfl

/-- Membership characterization for `nonCyclicSectionSet`. -/
@[simp, grind =]
theorem mem_nonCyclicSectionSet_iff {X : Type*} {g : TreeAut X} {l : ℕ} {w : List.Vector X l} :
    w ∈ nonCyclicSectionSet g l ↔ ¬ IsUnconditionalCycle (g.restrict w.toList) := Iff.rfl

/-- Number `NC(g, l)` of length-`l` words over `X` that do not move `g` to any unconditional cycle.
-/
@[expose] noncomputable def nonCyclicCount {X : Type*} (g : TreeAut X) (l : ℕ) : ℕ :=
  Nat.card (nonCyclicSectionSet g l)

/-- Definitional unfolding of `TreeAut.nonCyclicCount`. -/
theorem nonCyclicCount_def {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonCyclicCount g l = Nat.card (nonCyclicSectionSet g l) := rfl

/-- Every word moves the identity automorphism `1` to an unconditional cycle, so
`nonCyclicCount 1 l = 0`. -/
@[simp, grind =]
theorem nonCyclicCount_one {X : Type*} (l : ℕ) :
    nonCyclicCount (1 : TreeAut X) l = 0 := by
  rw [nonCyclicCount_def]
  have : IsEmpty (nonCyclicSectionSet (1 : TreeAut X) l) :=
    ⟨fun ⟨w, hw⟩ ↦ hw (by simp)⟩
  simp

/-- Over a finite alphabet `X`, `nonCyclicCount g l` is bounded by the total number `|X|^l` of
length-`l` words. -/
theorem nonCyclicCount_le_card_pow {X : Type*} [Finite X] (g : TreeAut X) (l : ℕ) :
    nonCyclicCount g l ≤ Nat.card X ^ l := by
  classical
  cases nonempty_fintype X
  rw [nonCyclicCount_def, Nat.card_coe_set_eq]
  calc (nonCyclicSectionSet g l).ncard
      ≤ (Set.univ : Set (List.Vector X l)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card (List.Vector X l) := by rw [Set.ncard_univ]
    _ = Nat.card X ^ l := by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_vector]

/-- Set `ℕℂ(g, l)` of infinite words `w : ℕ → X` whose length-`l` prefix `wordPrefix w l` does not
move `g` to any unconditional cycle. -/
@[expose] def nonCyclicInfWords {X : Type*} (g : TreeAut X) (l : ℕ) : Set (ℕ → X) :=
  {w : ℕ → X | ¬ IsUnconditionalCycle (g.restrict (wordPrefix w l))}

/-- Definitional unfolding of `nonCyclicInfWords`. -/
theorem nonCyclicInfWords_def {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonCyclicInfWords g l =
      {w : ℕ → X | ¬ IsUnconditionalCycle (g.restrict (wordPrefix w l))} := rfl

/-- Membership characterization for `nonCyclicInfWords`. -/
@[simp, grind =]
theorem mem_nonCyclicInfWords_iff {X : Type*} {g : TreeAut X} {l : ℕ} {w : ℕ → X} :
    w ∈ nonCyclicInfWords g l ↔ ¬ IsUnconditionalCycle (g.restrict (wordPrefix w l)) := Iff.rfl

/-- Prepending a length-`l` vector `u` to any infinite tail `v` lands in `nonCyclicInfWords g l`
if and only if `u ∈ nonCyclicSectionSet g l`. -/
theorem prependWord_toList_mem_nonCyclicInfWords_iff {X : Type*} {g : TreeAut X} {l : ℕ}
    (u : List.Vector X l) (v : ℕ → X) :
    prependWord u.toList v ∈ nonCyclicInfWords g l ↔ u ∈ nonCyclicSectionSet g l := by
  have hpref : wordPrefix (prependWord u.toList v) l = u.toList := by
    simpa [u.toList_length] using wordPrefix_prependWord_self u.toList v
  rw [mem_nonCyclicInfWords_iff, hpref, mem_nonCyclicSectionSet_iff]

/-- A length-`l` word `w` lies outside `nonCyclicSectionSet g l` if and only if
`g.restrict w.toList` is an unconditional cycle. -/
theorem notMem_nonCyclicSectionSet_iff {X : Type*} {g : TreeAut X} {l : ℕ}
    {w : List.Vector X l} :
    w ∉ nonCyclicSectionSet g l ↔ IsUnconditionalCycle (g.restrict w.toList) := by
  simp

/-- An infinite word `w` lies outside `nonCyclicInfWords g l` if and only if
`g.restrict (wordPrefix w l)` is an unconditional cycle. -/
theorem notMem_nonCyclicInfWords_iff {X : Type*} {g : TreeAut X} {l : ℕ} {w : ℕ → X} :
    w ∉ nonCyclicInfWords g l ↔ IsUnconditionalCycle (g.restrict (wordPrefix w l)) := by
  simp

/-- For any fixed infinite tail `v : ℕ → X`, the set of infinite words with `l`-step tail `v` that
lie in `nonCyclicInfWords g l` has cardinality `nonCyclicCount g l`. -/
theorem card_wordDrop_eq_inter_nonCyclicInfWords {X : Type*} (g : TreeAut X) (l : ℕ)
    (v : ℕ → X) :
    Nat.card ↑({w : ℕ → X | wordDrop w l = v} ∩ nonCyclicInfWords g l) =
      nonCyclicCount g l := by
  let e : nonCyclicSectionSet g l ≃
      ↑({w : ℕ → X | wordDrop w l = v} ∩ nonCyclicInfWords g l) :=
    { toFun := fun u ↦
        ⟨(cylinderEquiv v l u.1).1, (cylinderEquiv v l u.1).2,
          (prependWord_toList_mem_nonCyclicInfWords_iff u.1 v).mpr u.2⟩
      invFun := fun w ↦
        ⟨(cylinderEquiv v l).symm ⟨w.1, w.2.1⟩, by
          rw [mem_nonCyclicSectionSet_iff, cylinderEquiv_symm_apply]
          exact mem_nonCyclicInfWords_iff.mp w.2.2⟩
      left_inv := fun u ↦
        Subtype.ext ((cylinderEquiv v l).symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val ((cylinderEquiv v l).apply_symm_apply ⟨w.1, w.2.1⟩) }
  exact (Nat.card_congr e).symm

/-- Inversion invariance of non-cyclic section counts: `NC(g⁻¹, l) = NC(g, l)` for every alphabet
`X`, automorphism `g : TreeAut X`, and level `l : ℕ`. -/
theorem nonCyclicCount_inv {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonCyclicCount g⁻¹ l = nonCyclicCount g l := by
  have hmem : ∀ w : List.Vector X l,
      w ∈ nonCyclicSectionSet g l ↔ levelHom l g w ∈ nonCyclicSectionSet g⁻¹ l := fun w ↦ by
    rw [mem_nonCyclicSectionSet_iff, mem_nonCyclicSectionSet_iff, levelHom_toList, restrict_inv,
      inv_apply_self, isUnconditionalCycle_inv_iff]
  exact (Nat.card_congr ((levelHom l g).subtypeEquiv hmem)).symm

/-- Subadditivity of `NC(·, l)` under left group multiplication over a finite alphabet `X`:
`NC(g * h, l) ≤ NC(g, l) + NC(h, l)`. -/
theorem nonCyclicCount_mul_le {X : Type*} [Finite X] (g h : TreeAut X) (l : ℕ) :
    nonCyclicCount (g * h) l ≤ nonCyclicCount g l + nonCyclicCount h l := by
  classical
  cases nonempty_fintype X
  have hsub : nonCyclicSectionSet (g * h) l ⊆
      (levelHom l h).symm '' nonCyclicSectionSet g l ∪ nonCyclicSectionSet h l := by
    intro w hw
    rw [mem_nonCyclicSectionSet_iff] at hw
    by_cases hh : IsUnconditionalCycle (h.restrict w.toList)
    · refine Or.inl ⟨levelHom l h w, ?_, (levelHom l h).symm_apply_apply w⟩
      rw [mem_nonCyclicSectionSet_iff, levelHom_toList]
      exact fun hg ↦ hw (isUnconditionalCycle_mul_restrict hh hg)
    · exact Or.inr hh
  rw [nonCyclicCount_def, nonCyclicCount_def, nonCyclicCount_def, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  calc (nonCyclicSectionSet (g * h) l).ncard
      ≤ ((levelHom l h).symm '' nonCyclicSectionSet g l ∪ nonCyclicSectionSet h l).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ ((levelHom l h).symm '' nonCyclicSectionSet g l).ncard +
          (nonCyclicSectionSet h l).ncard :=
        Set.ncard_union_le _ _
    _ = (nonCyclicSectionSet g l).ncard + (nonCyclicSectionSet h l).ncard := by
        rw [Set.ncard_image_of_injective _ (levelHom l h).symm.injective]

/-- Subadditivity of `NC(·, l)` under sequential composition `h * g` over a finite alphabet `X`:
`NC(h * g, l) ≤ NC(g, l) + NC(h, l)`. -/
theorem nonCyclicCount_seq_mul_le {X : Type*} [Finite X] (g h : TreeAut X) (l : ℕ) :
    nonCyclicCount (h * g) l ≤ nonCyclicCount g l + nonCyclicCount h l :=
  (nonCyclicCount_mul_le h g l).trans (Nat.add_comm _ _).le

/-- A rooted tree automorphism `g : TreeAut X` is almost cyclic (`g ∈ G₁`) if
`NC(g, l) = o(|X|^l)` as `l → ∞`. -/
@[expose] def IsAlmostCyclic {X : Type*} (g : TreeAut X) : Prop :=
  (fun l : ℕ ↦ (nonCyclicCount g l : ℝ)) =o[Filter.atTop] (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l))

/-- Definitional unfolding of `IsAlmostCyclic`. -/
theorem isAlmostCyclic_def {X : Type*} (g : TreeAut X) :
    IsAlmostCyclic g =
      ((fun l : ℕ ↦ (nonCyclicCount g l : ℝ)) =o[Filter.atTop]
        (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l))) := rfl

/-- Equivalence characterization of `IsAlmostCyclic`. -/
@[grind =]
theorem isAlmostCyclic_iff {X : Type*} {g : TreeAut X} :
    IsAlmostCyclic g ↔
      (fun l : ℕ ↦ (nonCyclicCount g l : ℝ)) =o[Filter.atTop]
        (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l)) := Iff.rfl

/-- Over a finite nontrivial alphabet `X`, `g` is almost cyclic if and only if the non-cyclic
density `NC(g, l) / |X|^l` tends to `0` as `l → ∞`. -/
theorem isAlmostCyclic_iff_tendsto_div {X : Type*} [Finite X] [Nontrivial X] {g : TreeAut X} :
    IsAlmostCyclic g ↔
      Filter.Tendsto (fun l : ℕ ↦ (nonCyclicCount g l : ℝ) / (Nat.card X : ℝ) ^ l)
        Filter.atTop (nhds 0) := by
  have hcard : (0 : ℝ) < Nat.card X :=
    Nat.cast_pos.mpr (zero_lt_one.trans Finite.one_lt_card)
  rw [isAlmostCyclic_iff, Asymptotics.isLittleO_iff_tendsto']
  exact Filter.Eventually.of_forall fun l h0 ↦ absurd h0 (pow_ne_zero l hcard.ne')

/-- The identity rooted tree automorphism is almost cyclic. -/
theorem isAlmostCyclic_one {X : Type*} : IsAlmostCyclic (1 : TreeAut X) := by
  rw [isAlmostCyclic_iff]
  simp

/-- Almost cyclic tree automorphisms are closed under group inversion. -/
theorem IsAlmostCyclic.inv {X : Type*} {g : TreeAut X} (hg : IsAlmostCyclic g) :
    IsAlmostCyclic g⁻¹ := by
  rw [isAlmostCyclic_iff]
  simp_rw [nonCyclicCount_inv]
  exact hg

/-- Almost cyclic tree automorphisms are closed under group multiplication. -/
theorem IsAlmostCyclic.mul {X : Type*} [Finite X] {g h : TreeAut X}
    (hg : IsAlmostCyclic g) (hh : IsAlmostCyclic h) :
    IsAlmostCyclic (g * h) := by
  rw [isAlmostCyclic_iff]
  have hsum : (fun l : ℕ ↦ (nonCyclicCount g l : ℝ) + (nonCyclicCount h l : ℝ))
      =o[Filter.atTop] (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l)) := hg.add hh
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hsum
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun l ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact_mod_cast nonCyclicCount_mul_le g h l

/-- Subgroup `G₁ ≤ TreeAut X` of rooted tree automorphisms `g` over a finite alphabet `X` that
almost always move into unconditional cycles (`NC(g, l) = o(|X|^l)`). -/
@[expose] def almostCyclicSubgroup (X : Type*) [Finite X] : Subgroup (TreeAut X) where
  carrier := {g | IsAlmostCyclic g}
  one_mem' := isAlmostCyclic_one
  mul_mem' hg hh := hg.mul hh
  inv_mem' hg := hg.inv

/-- Membership in `almostCyclicSubgroup X` holds iff `IsAlmostCyclic g`. -/
@[simp, grind =]
theorem mem_almostCyclicSubgroup_iff {X : Type*} [Finite X] {g : TreeAut X} :
    g ∈ almostCyclicSubgroup X ↔ IsAlmostCyclic g := Iff.rfl

/-- Rooted tree automorphism induced by the 1-state invertible Mealy automaton on `Unit` that
applies a fixed alphabet permutation `σ : Equiv.Perm X` at every level. -/
@[expose] def constPermAut {X : Type*} (σ : Equiv.Perm X) : TreeAut X :=
  (⟨fun _ : Unit ↦ σ, fun _ _ ↦ ()⟩ : MealyAutomaton Unit X).toTreeAut ()

/-- Definitional unfolding of `TreeAut.constPermAut`. -/
theorem constPermAut_def {X : Type*} (σ : Equiv.Perm X) :
    constPermAut σ =
      (⟨fun _ : Unit ↦ σ, fun _ _ ↦ ()⟩ : MealyAutomaton Unit X).toTreeAut () := rfl

/-- Every vertex section of `constPermAut σ` equals `constPermAut σ`. -/
@[simp, grind =]
theorem restrict_constPermAut {X : Type*} (σ : Equiv.Perm X) (v : List X) :
    (constPermAut σ).restrict v = constPermAut σ := by
  rw [constPermAut_def, MealyAutomaton.restrict_toTreeAut]

/-- Every single-letter section of `constPermAut σ` equals `constPermAut σ`. -/
@[simp, grind =]
theorem restrictLetter_constPermAut {X : Type*} (σ : Equiv.Perm X) (x : X) :
    (constPermAut σ).restrictLetter x = constPermAut σ :=
  restrict_constPermAut σ [x]

/-- The first-level permutation of `constPermAut σ` is `σ`. -/
@[simp, grind =]
theorem firstLevelPerm_constPermAut {X : Type*} (σ : Equiv.Perm X) :
    (constPermAut σ).firstLevelPerm = σ := by
  rw [constPermAut_def, MealyAutomaton.firstLevelPerm_toTreeAut]

/-- `constPermAut σ` acts coordinatewise as `σ ∘ w` on infinite words. -/
@[simp, grind =]
theorem smul_infWord_constPermAut {X : Type*} (σ : Equiv.Perm X) (w : ℕ → X) :
    constPermAut σ • w = σ ∘ w := by
  funext k
  simp

/-- `constPermAut σ` acts letter-by-letter as `σ` on infinite words. -/
@[grind =]
theorem smul_infWord_constPermAut_apply {X : Type*} (σ : Equiv.Perm X) (w : ℕ → X) (k : ℕ) :
    (constPermAut σ • w) k = σ (w k) := by
  simp

/-- `constPermAut σ` equals `1` if and only if `σ = 1`. -/
@[simp, grind =]
theorem constPermAut_eq_one_iff {X : Type*} {σ : Equiv.Perm X} :
    constPermAut σ = 1 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg firstLevelPerm h
  · subst h
    let M : MealyAutomaton Unit X := ⟨fun _ ↦ 1, fun _ _ ↦ ()⟩
    exact (M.eq_toTreeAut_of_wreathMk (g := fun _ ↦ 1) (fun _ ↦ wreathMk_one.symm) ()).symm

/-- `constPermAut σ` is nontrivial if and only if `σ ≠ 1`. -/
theorem constPermAut_ne_one_iff {X : Type*} {σ : Equiv.Perm X} :
    constPermAut σ ≠ 1 ↔ σ ≠ 1 :=
  not_congr constPermAut_eq_one_iff

/-- When `σ ≠ 1`, no finite word `v` moves `constPermAut σ` to the trivial state `1`. -/
theorem restrict_constPermAut_ne_one_of_ne_one {X : Type*} {σ : Equiv.Perm X}
    (hσ : σ ≠ 1) (v : List X) :
    (constPermAut σ).restrict v ≠ 1 := by
  rw [restrict_constPermAut]
  exact constPermAut_ne_one_iff.mpr hσ

/-- For every alphabet permutation `σ`, `constPermAut σ` forms an unconditional cycle of length `1`.
-/
theorem isUnconditionalCycleOfLength_constPermAut {X : Type*} (σ : Equiv.Perm X) :
    IsUnconditionalCycleOfLength (constPermAut σ) 1 :=
  ⟨Nat.one_pos, fun _ _ _ ↦ by simp, fun v _ ↦ restrict_constPermAut σ v⟩

/-- For every alphabet permutation `σ`, `constPermAut σ` is an unconditional cycle. -/
@[simp, grind .]
theorem isUnconditionalCycle_constPermAut {X : Type*} (σ : Equiv.Perm X) :
    IsUnconditionalCycle (constPermAut σ) :=
  (isUnconditionalCycleOfLength_constPermAut σ).isUnconditionalCycle

/-- `constPermAut` maps the identity permutation `1` to `1 : TreeAut X`. -/
theorem constPermAut_one {X : Type*} : constPermAut (1 : Equiv.Perm X) = 1 :=
  constPermAut_eq_one_iff.mpr rfl

/-- `constPermAut` preserves group multiplication of alphabet permutations. -/
theorem constPermAut_mul {X : Type*} (σ τ : Equiv.Perm X) :
    constPermAut (σ * τ) = constPermAut σ * constPermAut τ :=
  FaithfulSMul.eq_of_smul_eq_smul (α := ℕ → X) fun w ↦ funext fun k ↦ by
    rw [mul_smul]; simp

/-- `constPermAut` preserves group inversion of alphabet permutations. -/
theorem constPermAut_inv {X : Type*} (σ : Equiv.Perm X) :
    constPermAut σ⁻¹ = (constPermAut σ)⁻¹ := by
  apply mul_left_cancel (a := constPermAut σ)
  rw [← constPermAut_mul, mul_inv_cancel, mul_inv_cancel, constPermAut_one]

/-- Every `constPermAut σ` has minimal UC length `1`. -/
@[simp, grind =]
theorem ucLength_constPermAut {X : Type*} (σ : Equiv.Perm X) :
    ucLength (constPermAut σ) = 1 :=
  Nat.dvd_one.mp (isUnconditionalCycleOfLength_constPermAut σ).ucLength_dvd

/-- Every finite word moves `constPermAut σ` into an unconditional cycle immediately, so
`NC(constPermAut σ, l) = 0` for all `l`. -/
@[simp, grind =]
theorem nonCyclicCount_constPermAut {X : Type*} (σ : Equiv.Perm X) (l : ℕ) :
    nonCyclicCount (constPermAut σ) l = 0 := by
  rw [nonCyclicCount_def]
  have : IsEmpty (nonCyclicSectionSet (constPermAut σ) l) :=
    ⟨fun ⟨w, hw⟩ ↦ hw (by simp)⟩
  simp

/-- For any finite alphabet `X` and permutation `σ : Equiv.Perm X`, `constPermAut σ` belongs to the
almost-cyclic subgroup `almostCyclicSubgroup X` ($G_1$). -/
theorem constPermAut_mem_almostCyclicSubgroup {X : Type*} [Finite X] (σ : Equiv.Perm X) :
    constPermAut σ ∈ almostCyclicSubgroup X := by
  rw [mem_almostCyclicSubgroup_iff, isAlmostCyclic_iff]
  simp

end NonCyclicCountsAndSubgroup

end Papers.arxiv_1811_10059
