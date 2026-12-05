module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Grigorchuk
public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary
public import Papers.arxiv_1811_10059.Defs

/-!
# Automata That Almost Always Move to the Trivial State

Formalization of Section 2 of `arXiv:1811.10059v1` (*Non-paradoxical action of automata groups on
infinite words* by Victoriia Korchemna) under standard Lean axioms:

1. **Trivial and nontrivial section sets and counts (`trivialSectionSet`, `nonTrivialSectionSet`,
   `nonTrivialCount`)**:
   Sets $\mathbf{S}(g, l)$ and $\mathbf{NS}(g, l)$ of length-$l$ words moving $g \in
   \mathrm{Aut}(X^*)$ to trivial or nontrivial vertex sections, nontrivial section count
   $NS(g, l) = |\mathbf{NS}(g, l)|$, Mealy-state count bridge
   `Mealy.natCard_not_isTrivialState_stepWord_eq`, and finite-alphabet complement identities
   $|\mathbf{S}(g, l)| = |X|^l - NS(g, l)$.
2. **Inversion invariance and subadditivity of $NS(g, l)$**:
   Unconditional inversion symmetry $NS(g^{-1}, l) = NS(g, l)$ (`nonTrivialCount_inv`) and
   product subadditivity $NS(g h, l) \le NS(g, l) + NS(h, l)$ (`nonTrivialCount_mul_le`,
   `nonTrivialCount_seq_mul_le`).
3. **Almost-trivial subgroup $G_0$, polynomial automata, and concrete automaton groups**:
   Asymptotic condition $NS(g, l) = o(|X|^l)$ (`IsAlmostTrivial`), the subgroup
   `almostTrivialSubgroup` ($G_0 \le \mathrm{Aut}(X^*)$), bounded and polynomial activity
   (`HasBoundedActivity`, `HasPolynomialActivity`) with inclusion in $G_0$, and concrete
   inclusions for `TreeAut.Fin2.odometer` and the infinite nonabelian $2$-group
   `TreeAut.Fin2.grigorchukGroup`.
4. **Non-paradoxical boundary action of $G_0$**:
   Injectivity of adding-machine orbits on $X^\omega$, consecutive-word blocks
   `consecutiveWords` along `alphabetOdometer`, prefix-distribution bijections and escape bounds
   into $X^\omega \setminus F'$, and proof that $X^\omega$ is not $G_0$-paradoxical
   (`not_paradoxical_almostTrivialSubgroup`), hence $G_0$ and `TreeAut.Fin2.grigorchukGroup` act
   amenably on $X^\omega$.
5. **Infinite non-polynomial automaton in $G_0$**:
   Explicit infinite-state invertible Mealy automaton `infNonPolyAutomaton` over `Fin 4` whose
   states `infNonPolyState` ($i \ge 1$) have infinitely many distinct sections, satisfy
   $2^l \le NS(q_i, l) \le 3^l$, do not have polynomial activity, and belong to
   `almostTrivialSubgroup (Fin 4)`.

## Main declarations

* `Papers.arxiv_1811_10059.trivialSectionSet`, `Papers.arxiv_1811_10059.nonTrivialSectionSet`,
  `Papers.arxiv_1811_10059.nonTrivialCount`,
  `Papers.arxiv_1811_10059.Mealy.natCard_not_isTrivialState_stepWord_eq`,
  `Papers.arxiv_1811_10059.nonTrivialCount_le_card_pow`,
  `Papers.arxiv_1811_10059.natCard_trivialSectionSet`
* `Papers.arxiv_1811_10059.nonTrivialCount_inv`, `Papers.arxiv_1811_10059.nonTrivialCount_mul_le`,
  `Papers.arxiv_1811_10059.nonTrivialCount_seq_mul_le`
* `Papers.arxiv_1811_10059.IsAlmostTrivial`,
  `Papers.arxiv_1811_10059.isAlmostTrivial_iff_tendsto_div`,
  `Papers.arxiv_1811_10059.almostTrivialSubgroup`, `Papers.arxiv_1811_10059.HasBoundedActivity`,
  `Papers.arxiv_1811_10059.HasPolynomialActivity`,
  `Papers.arxiv_1811_10059.HasBoundedActivity.hasPolynomialActivity`,
  `Papers.arxiv_1811_10059.HasPolynomialActivity.mem_almostTrivialSubgroup`,
  `Papers.arxiv_1811_10059.nonTrivialCount_odometer`,
  `Papers.arxiv_1811_10059.odometer_mem_almostTrivialSubgroup`,
  `Papers.arxiv_1811_10059.grigorchukGroup_le_almostTrivialSubgroup`
* `Papers.arxiv_1811_10059.zpow_alphabetOdometer_smul_injective`,
  `Papers.arxiv_1811_10059.consecutiveWords`,
  `Papers.arxiv_1811_10059.natCard_consecutiveWords_block`,
  `Papers.arxiv_1811_10059.natCard_consecutiveWords_superset`,
  `Papers.arxiv_1811_10059.bijOn_wordPrefix_consecutiveWords_subblock`,
  `Papers.arxiv_1811_10059.smul_mem_consecutiveWords_superset_of_restrict_eq_one`,
  `Papers.arxiv_1811_10059.natCard_escape_consecutiveWords_le`,
  `Papers.arxiv_1811_10059.not_paradoxical_almostTrivialSubgroup`,
  `Papers.arxiv_1811_10059.isAmenable_almostTrivialSubgroup`,
  `Papers.arxiv_1811_10059.not_paradoxical_of_le_almostTrivialSubgroup`,
  `Papers.arxiv_1811_10059.not_paradoxical_grigorchukGroup`
* `Papers.arxiv_1811_10059.infNonPolyAutomaton`, `Papers.arxiv_1811_10059.infNonPolyState`,
  `Papers.arxiv_1811_10059.infNonPolyState_ne_one`,
  `Papers.arxiv_1811_10059.injective_infNonPolyState`,
  `Papers.arxiv_1811_10059.infinite_range_restrict_infNonPolyState`,
  `Papers.arxiv_1811_10059.two_pow_le_nonTrivialCount_infNonPolyState`,
  `Papers.arxiv_1811_10059.nonTrivialCount_infNonPolyState_le_three_pow`,
  `Papers.arxiv_1811_10059.not_hasPolynomialActivity_infNonPolyState`,
  `Papers.arxiv_1811_10059.infNonPolyState_mem_almostTrivialSubgroup`

## Source correspondence

* `ActionOfAutomataGroups.tex` (`arXiv:1811.10059v1`):
  * Section 2 definitions (lines 83 & 95): `trivialSectionSet`, `nonTrivialSectionSet`,
    `nonTrivialSectionSet_eq_compl`, `nonTrivialCount`,
    `Mealy.natCard_not_isTrivialState_stepWord_eq`, `nonTrivialCount_le_card_pow`,
    `natCard_trivialSectionSet`.
  * Proposition 1 (lines 85–101): `nonTrivialCount_inv`, `nonTrivialCount_mul_le`,
    `nonTrivialCount_seq_mul_le`.
  * Abstract (line 21) & Section 2 subgroup $G_0$ and polynomial automata (lines 103–105):
    `IsAlmostTrivial`, `isAlmostTrivial_iff_tendsto_div`, `almostTrivialSubgroup`,
    `HasBoundedActivity`, `HasPolynomialActivity`, `HasBoundedActivity.hasPolynomialActivity`,
    `HasPolynomialActivity.mem_almostTrivialSubgroup`, `nonTrivialCount_odometer`,
    `odometer_mem_almostTrivialSubgroup`, `grigorchukGroup_le_almostTrivialSubgroup`.
  * Theorem 1 (lines 107–121): `zpow_alphabetOdometer_smul_injective`, `consecutiveWords`,
    `natCard_consecutiveWords_block`, `natCard_consecutiveWords_superset`,
    `bijOn_wordPrefix_consecutiveWords_subblock`,
    `smul_mem_consecutiveWords_superset_of_restrict_eq_one`,
    `natCard_escape_consecutiveWords_le`, `not_paradoxical_almostTrivialSubgroup`,
    `isAmenable_almostTrivialSubgroup`, `not_paradoxical_of_le_almostTrivialSubgroup`,
    `not_paradoxical_grigorchukGroup`.
  * Remark 1 (lines 123–131): `infNonPolyAutomaton`, `infNonPolyState`, `infNonPolyState_ne_one`,
    `injective_infNonPolyState`, `infinite_range_restrict_infNonPolyState`,
    `two_pow_le_nonTrivialCount_infNonPolyState`, `nonTrivialCount_infNonPolyState_le_three_pow`,
    `not_hasPolynomialActivity_infNonPolyState`, `infNonPolyState_mem_almostTrivialSubgroup`.
-/

public section

open Filter Function Set TreeAut
open scoped Asymptotics

namespace Papers.arxiv_1811_10059

/-! ### 1. Trivial and Nontrivial Section Sets and Counts -/

section SectionSetsAndCounts

/-- Set $\mathbf{S}(g, l) = \{w \in X^l \mid g|_w = 1\}$ of length-$l$ words over $X$ at which the
vertex section of $g \in \mathrm{Aut}(X^*)$ is trivial. -/
@[expose] def trivialSectionSet {X : Type*} (g : TreeAut X) (l : ℕ) : Set (List.Vector X l) :=
  {w | g.restrict w.toList = 1}

/-- Definitional unfolding of `trivialSectionSet`. -/
theorem trivialSectionSet_def {X : Type*} (g : TreeAut X) (l : ℕ) :
    trivialSectionSet g l = {w | g.restrict w.toList = 1} := rfl

/-- Membership in `trivialSectionSet g l` holds iff `g.restrict w.toList = 1`. -/
@[simp, grind =]
theorem mem_trivialSectionSet_iff {X : Type*} {g : TreeAut X} {l : ℕ} {w : List.Vector X l} :
    w ∈ trivialSectionSet g l ↔ g.restrict w.toList = 1 := Iff.rfl

/-- Every length-$l$ word belongs to `trivialSectionSet (1 : TreeAut X) l`. -/
@[simp, grind =]
theorem trivialSectionSet_one {X : Type*} (l : ℕ) :
    trivialSectionSet (1 : TreeAut X) l = Set.univ := by
  ext w
  simp

/-- Set $\mathbf{NS}(g, l) = \{w \in X^l \mid g|_w \neq 1\}$ of length-$l$ words over $X$ at which
the vertex section of $g \in \mathrm{Aut}(X^*)$ is nontrivial. -/
@[expose] def nonTrivialSectionSet {X : Type*} (g : TreeAut X) (l : ℕ) : Set (List.Vector X l) :=
  {w | g.restrict w.toList ≠ 1}

/-- Definitional unfolding of `nonTrivialSectionSet`. -/
theorem nonTrivialSectionSet_def {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonTrivialSectionSet g l = {w | g.restrict w.toList ≠ 1} := rfl

/-- Membership in `nonTrivialSectionSet g l` holds iff `g.restrict w.toList ≠ 1`. -/
@[simp, grind =]
theorem mem_nonTrivialSectionSet_iff {X : Type*} {g : TreeAut X} {l : ℕ} {w : List.Vector X l} :
    w ∈ nonTrivialSectionSet g l ↔ g.restrict w.toList ≠ 1 := Iff.rfl

/-- `nonTrivialSectionSet g l` is the set complement of `trivialSectionSet g l` in
`List.Vector X l`. -/
theorem nonTrivialSectionSet_eq_compl {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonTrivialSectionSet g l = (trivialSectionSet g l)ᶜ := by
  ext w
  simp

/-- The identity automorphism has no nontrivial sections at any level $l$. -/
@[simp, grind =]
theorem nonTrivialSectionSet_one {X : Type*} (l : ℕ) :
    nonTrivialSectionSet (1 : TreeAut X) l = ∅ := by
  ext w
  simp

/-- Number $NS(g, l) = |\mathbf{NS}(g, l)|$ of length-$l$ words over $X$ at which $g$ has a
nontrivial vertex section. -/
@[expose] noncomputable def nonTrivialCount {X : Type*} (g : TreeAut X) (l : ℕ) : ℕ :=
  Nat.card (nonTrivialSectionSet g l)

/-- Definitional unfolding of `nonTrivialCount`. -/
theorem nonTrivialCount_def {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonTrivialCount g l = Nat.card (nonTrivialSectionSet g l) := rfl

/-- At every level $l$, the identity tree automorphism has `nonTrivialCount` equal to $0$. -/
@[simp, grind =]
theorem nonTrivialCount_one {X : Type*} (l : ℕ) : nonTrivialCount (1 : TreeAut X) l = 0 := by
  rw [nonTrivialCount_def, nonTrivialSectionSet_one]
  simp

/-- For any invertible Mealy automaton $M$ and initial state $q$, the number of length-$l$ words
that do not move $q$ to a trivial state equals `nonTrivialCount (M.toTreeAut q) l`. -/
theorem Mealy.natCard_not_isTrivialState_stepWord_eq {Q X : Type*}
    (M : MealyAutomaton Q X) (q : Q) (l : ℕ) :
    Nat.card {w : List.Vector X l | ¬ Mealy.IsTrivialState M (M.stepWord q w.toList)} =
      nonTrivialCount (M.toTreeAut q) l := by
  have hset :
      {w : List.Vector X l | ¬ Mealy.IsTrivialState M (M.stepWord q w.toList)} =
        nonTrivialSectionSet (M.toTreeAut q) l := by
    ext w
    simp
  rw [hset, nonTrivialCount_def]

private theorem natCard_vector {X : Type*} [Finite X] (l : ℕ) :
    Nat.card (List.Vector X l) = Nat.card X ^ l := by
  cases nonempty_fintype X
  rw [Nat.card_eq_fintype_card, card_vector, Nat.card_eq_fintype_card]

/-- Over a finite alphabet $X$, the number $NS(g, l)$ of nontrivial length-$l$ sections is at most
$|X|^l$. -/
theorem nonTrivialCount_le_card_pow {X : Type*} [Finite X] (g : TreeAut X) (l : ℕ) :
    nonTrivialCount g l ≤ Nat.card X ^ l := by
  cases nonempty_fintype X
  rw [nonTrivialCount_def, ← natCard_vector (X := X) l]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Over a finite alphabet $X$, the number $|\mathbf{S}(g, l)|$ of length-$l$ words moving $g$ to
the trivial section equals $|X|^l - NS(g, l)$. -/
theorem natCard_trivialSectionSet {X : Type*} [Finite X] (g : TreeAut X) (l : ℕ) :
    Nat.card (trivialSectionSet g l) = Nat.card X ^ l - nonTrivialCount g l := by
  cases nonempty_fintype X
  have hsum : (trivialSectionSet g l).ncard + (trivialSectionSet g l)ᶜ.ncard =
      Nat.card (List.Vector X l) := Set.ncard_add_ncard_compl (trivialSectionSet g l)
  rw [← nonTrivialSectionSet_eq_compl, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← nonTrivialCount_def, natCard_vector] at hsum
  omega

end SectionSetsAndCounts

/-! ### 2. Inversion Invariance and Product Subadditivity -/

section InversionAndSubadditivity

/-- Unconditional inversion symmetry $NS(g^{-1}, l) = NS(g, l)$ for any alphabet $X$, automorphism
$g \in \mathrm{Aut}(X^*)$, and level $l \in \mathbb{N}$. -/
@[simp, grind =]
theorem nonTrivialCount_inv {X : Type*} (g : TreeAut X) (l : ℕ) :
    nonTrivialCount g⁻¹ l = nonTrivialCount g l := by
  rw [nonTrivialCount_def, nonTrivialCount_def]
  refine Nat.card_congr
    { toFun := fun u ↦ ⟨(levelHom l g).symm u.1, ?_⟩
      invFun := fun v ↦ ⟨levelHom l g v.1, ?_⟩
      left_inv := fun u ↦ Subtype.ext ((levelHom l g).apply_symm_apply u.1)
      right_inv := fun v ↦ Subtype.ext ((levelHom l g).symm_apply_apply v.1) }
  · have hu : g⁻¹.restrict u.1.toList ≠ 1 := u.2
    rw [restrict_inv, inv_ne_one] at hu
    simpa [show ((levelHom l g).symm u.1).toList = g⁻¹ u.1.toList from rfl] using hu
  · have hv : g.restrict v.1.toList ≠ 1 := v.2
    rw [mem_nonTrivialSectionSet_iff, levelHom_toList, restrict_inv, inv_apply_self, inv_ne_one]
    exact hv

/-- Over a finite alphabet $X$, nontrivial section counts satisfy product subadditivity
$NS(g h, l) \le NS(g, l) + NS(h, l)$ for all $g, h \in \mathrm{Aut}(X^*)$ and $l \in \mathbb{N}$. -/
theorem nonTrivialCount_mul_le {X : Type*} [Finite X] (g h : TreeAut X) (l : ℕ) :
    nonTrivialCount (g * h) l ≤ nonTrivialCount g l + nonTrivialCount h l := by
  cases nonempty_fintype X
  have hsub : nonTrivialSectionSet (g * h) l ⊆
      nonTrivialSectionSet h l ∪ (levelHom l h) ⁻¹' nonTrivialSectionSet g l := by
    intro w hw
    rw [mem_nonTrivialSectionSet_iff, restrict_mul] at hw
    by_contra hmem
    rw [mem_union, not_or] at hmem
    have hh1 : h.restrict w.toList = 1 := not_not.mp hmem.1
    have hg1 : g.restrict (h w.toList) = 1 := by
      have hpre : levelHom l h w ∉ nonTrivialSectionSet g l := hmem.2
      rw [mem_nonTrivialSectionSet_iff, levelHom_toList, not_not] at hpre
      exact hpre
    rw [hg1, hh1, mul_one] at hw
    exact hw rfl
  have hcard_pre :
      ((levelHom l h) ⁻¹' nonTrivialSectionSet g l).ncard = nonTrivialCount g l := by
    rw [← Nat.card_coe_set_eq, nonTrivialCount_def]
    exact Nat.card_congr
      { toFun := fun u ↦ ⟨levelHom l h u.1, u.2⟩
        invFun := fun v ↦ ⟨(levelHom l h).symm v.1, by simp [v.2]⟩
        left_inv := fun u ↦ Subtype.ext ((levelHom l h).symm_apply_apply u.1)
        right_inv := fun v ↦ Subtype.ext ((levelHom l h).apply_symm_apply v.1) }
  have hcard_gh : (nonTrivialSectionSet (g * h) l).ncard = nonTrivialCount (g * h) l := by
    rw [← Nat.card_coe_set_eq, nonTrivialCount_def]
  have hcard_h : (nonTrivialSectionSet h l).ncard = nonTrivialCount h l := by
    rw [← Nat.card_coe_set_eq, nonTrivialCount_def]
  have hle1 : (nonTrivialSectionSet (g * h) l).ncard ≤
      (nonTrivialSectionSet h l ∪ (levelHom l h) ⁻¹' nonTrivialSectionSet g l).ncard :=
    Set.ncard_le_ncard hsub
  have hle2 : (nonTrivialSectionSet h l ∪ (levelHom l h) ⁻¹' nonTrivialSectionSet g l).ncard ≤
      (nonTrivialSectionSet h l).ncard + ((levelHom l h) ⁻¹' nonTrivialSectionSet g l).ncard :=
    Set.ncard_union_le _ _
  rw [hcard_gh] at hle1
  rw [hcard_h, hcard_pre] at hle2
  exact hle1.trans (hle2.trans_eq (Nat.add_comm _ _))

/-- Sequential-composition form of subadditivity: over a finite alphabet $X$,
$NS(h g, l) \le NS(g, l) + NS(h, l)$ for all $g, h \in \mathrm{Aut}(X^*)$ and $l \in \mathbb{N}$. -/
theorem nonTrivialCount_seq_mul_le {X : Type*} [Finite X] (g h : TreeAut X) (l : ℕ) :
    nonTrivialCount (h * g) l ≤ nonTrivialCount g l + nonTrivialCount h l :=
  (nonTrivialCount_mul_le h g l).trans_eq (Nat.add_comm _ _)

end InversionAndSubadditivity

/-! ### 3. Subgroup `G₀`, Polynomial Automata, Odometer, and Grigorchuk Group -/

section AlmostTrivialSubgroupAndPolynomial

/-- A rooted tree automorphism $g \in \mathrm{Aut}(X^*)$ is almost trivial if
$NS(g, l) = o(|X|^l)$ as $l \to \infty$. -/
@[expose] def IsAlmostTrivial {X : Type*} (g : TreeAut X) : Prop :=
  (fun l : ℕ ↦ (nonTrivialCount g l : ℝ)) =o[Filter.atTop] (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l))

/-- Definitional unfolding of `IsAlmostTrivial`. -/
theorem isAlmostTrivial_def {X : Type*} (g : TreeAut X) :
    IsAlmostTrivial g =
      ((fun l : ℕ ↦ (nonTrivialCount g l : ℝ)) =o[Filter.atTop]
        (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l))) := rfl

/-- Equivalence characterization of `IsAlmostTrivial`. -/
@[grind =]
theorem isAlmostTrivial_iff {X : Type*} {g : TreeAut X} :
    IsAlmostTrivial g ↔
      (fun l : ℕ ↦ (nonTrivialCount g l : ℝ)) =o[Filter.atTop]
        (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l)) := Iff.rfl

/-- Over a finite nontrivial alphabet $X$, an automorphism $g \in \mathrm{Aut}(X^*)$ satisfies
`IsAlmostTrivial g` if and only if $NS(g, l) / |X|^l \to 0$ as $l \to \infty$. -/
theorem isAlmostTrivial_iff_tendsto_div {X : Type*} [Finite X] [Nontrivial X] {g : TreeAut X} :
    IsAlmostTrivial g ↔
      Filter.Tendsto (fun l : ℕ ↦ (nonTrivialCount g l : ℝ) / (Nat.card X : ℝ) ^ l)
        Filter.atTop (nhds 0) := by
  have hcard : 1 < Nat.card X := Finite.one_lt_card
  have hpos : (0 : ℝ) < Nat.card X := by exact_mod_cast Nat.zero_lt_of_lt hcard
  rw [isAlmostTrivial_iff, Asymptotics.isLittleO_iff_tendsto']
  exact Eventually.of_forall fun l hpow ↦ absurd hpow (pow_ne_zero l hpos.ne')

/-- Subgroup $G_0 \le \mathrm{Aut}(X^*)$ of rooted tree automorphisms over a finite alphabet $X$
satisfying $NS(g, l) = o(|X|^l)$ as $l \to \infty$. -/
@[expose] def almostTrivialSubgroup (X : Type*) [Finite X] : Subgroup (TreeAut X) where
  carrier := {g | IsAlmostTrivial g}
  one_mem' := by
    change IsAlmostTrivial (1 : TreeAut X)
    rw [isAlmostTrivial_iff]
    simpa only [nonTrivialCount_one, Nat.cast_zero] using
      (Asymptotics.isLittleO_zero (fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l)) Filter.atTop :
        (fun _ : ℕ ↦ (0 : ℝ)) =o[Filter.atTop] fun l : ℕ ↦ ((Nat.card X : ℝ) ^ l))
  mul_mem' {g h} hg hh := by
    change IsAlmostTrivial g at hg
    change IsAlmostTrivial h at hh
    change IsAlmostTrivial (g * h)
    rw [isAlmostTrivial_iff] at hg hh ⊢
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun l ↦ ?_)).trans_isLittleO
      (hg.add hh)
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact_mod_cast nonTrivialCount_mul_le g h l
  inv_mem' {g} hg := by
    change IsAlmostTrivial g at hg
    change IsAlmostTrivial g⁻¹
    rw [isAlmostTrivial_iff] at hg ⊢
    simpa only [nonTrivialCount_inv] using hg

/-- Membership in `almostTrivialSubgroup X` holds iff `IsAlmostTrivial g`. -/
@[simp, grind =]
theorem mem_almostTrivialSubgroup_iff {X : Type*} [Finite X] {g : TreeAut X} :
    g ∈ almostTrivialSubgroup X ↔ IsAlmostTrivial g := Iff.rfl

/-- A rooted tree automorphism $g \in \mathrm{Aut}(X^*)$ has bounded activity if $NS(g, l)$ is
uniformly bounded across all levels $l \in \mathbb{N}$. -/
@[expose] def HasBoundedActivity {X : Type*} (g : TreeAut X) : Prop :=
  ∃ C : ℕ, ∀ l : ℕ, nonTrivialCount g l ≤ C

/-- Definitional unfolding of `HasBoundedActivity`. -/
theorem hasBoundedActivity_def {X : Type*} (g : TreeAut X) :
    HasBoundedActivity g = ∃ C : ℕ, ∀ l : ℕ, nonTrivialCount g l ≤ C := rfl

/-- Equivalence characterization of `HasBoundedActivity`. -/
@[grind =]
theorem hasBoundedActivity_iff {X : Type*} {g : TreeAut X} :
    HasBoundedActivity g ↔ ∃ C : ℕ, ∀ l : ℕ, nonTrivialCount g l ≤ C := Iff.rfl

/-- A rooted tree automorphism $g \in \mathrm{Aut}(X^*)$ has polynomial activity if there exist
$C, d \in \mathbb{N}$ such that $NS(g, l) \le C (l + 1)^d$ for all $l \in \mathbb{N}$. -/
@[expose] def HasPolynomialActivity {X : Type*} (g : TreeAut X) : Prop :=
  ∃ C d : ℕ, ∀ l : ℕ, nonTrivialCount g l ≤ C * (l + 1) ^ d

/-- Definitional unfolding of `HasPolynomialActivity`. -/
theorem hasPolynomialActivity_def {X : Type*} (g : TreeAut X) :
    HasPolynomialActivity g = ∃ C d : ℕ, ∀ l : ℕ, nonTrivialCount g l ≤ C * (l + 1) ^ d := rfl

/-- Equivalence characterization of `HasPolynomialActivity`. -/
@[grind =]
theorem hasPolynomialActivity_iff {X : Type*} {g : TreeAut X} :
    HasPolynomialActivity g ↔ ∃ C d : ℕ, ∀ l : ℕ, nonTrivialCount g l ≤ C * (l + 1) ^ d := Iff.rfl

/-- Every bounded-activity tree automorphism has polynomial activity (with degree $d = 0$). -/
theorem HasBoundedActivity.hasPolynomialActivity {X : Type*} {g : TreeAut X}
    (hg : HasBoundedActivity g) : HasPolynomialActivity g := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, 0, fun l ↦ by simpa using hC l⟩

private theorem poly_shift_isLittleO_const_pow (C d : ℕ) {r : ℝ} (hr : 1 < r) :
    (fun l : ℕ ↦ (C : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d) =o[Filter.atTop] (fun l : ℕ ↦ r ^ l) := by
  have hpos : 0 < r := zero_lt_one.trans hr
  have hpow : (fun n : ℕ ↦ (n : ℝ) ^ d) =o[Filter.atTop] (fun n : ℕ ↦ r ^ n) :=
    isLittleO_pow_const_const_pow_of_one_lt d hr
  have hshift : (fun l : ℕ ↦ ((l + 1 : ℕ) : ℝ) ^ d) =o[Filter.atTop] (fun l : ℕ ↦ r ^ (l + 1)) :=
    hpow.comp_tendsto (Filter.tendsto_add_atTop_nat 1)
  have hbase : (fun l : ℕ ↦ r ^ (l + 1)) =O[Filter.atTop] (fun l : ℕ ↦ r ^ l) := by
    refine Asymptotics.IsBigO.of_bound r (Eventually.of_forall fun l ↦ ?_)
    rw [pow_succ', Real.norm_of_nonneg (mul_nonneg hpos.le (pow_nonneg hpos.le l)),
      Real.norm_of_nonneg (pow_nonneg hpos.le l)]
  exact (hshift.trans_isBigO hbase).const_mul_left (C : ℝ)

/-- Over a finite nontrivial alphabet $X$, every polynomial-activity tree automorphism belongs to
`almostTrivialSubgroup X`. -/
theorem HasPolynomialActivity.mem_almostTrivialSubgroup {X : Type*} [Finite X] [Nontrivial X]
    {g : TreeAut X} (hg : HasPolynomialActivity g) : g ∈ almostTrivialSubgroup X := by
  obtain ⟨C, d, hCd⟩ := hg
  have hr : (1 : ℝ) < Nat.card X := by exact_mod_cast (Finite.one_lt_card (α := X))
  rw [mem_almostTrivialSubgroup_iff, isAlmostTrivial_iff]
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun l ↦ ?_)).trans_isLittleO
    (poly_shift_isLittleO_const_pow C d hr)
  have hnonneg : (0 : ℝ) ≤ (C : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d := by positivity
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg]
  exact_mod_cast hCd l

/-- Over a finite nontrivial alphabet $X$, every bounded-activity tree automorphism belongs to
`almostTrivialSubgroup X`. -/
theorem HasBoundedActivity.mem_almostTrivialSubgroup {X : Type*} [Finite X] [Nontrivial X]
    {g : TreeAut X} (hg : HasBoundedActivity g) : g ∈ almostTrivialSubgroup X :=
  hg.hasPolynomialActivity.mem_almostTrivialSubgroup

section Fin2Activity

open TreeAut.Fin2

private theorem restrict_odometer_ne_one_iff (u : List (Fin 2)) :
    odometer.restrict u ≠ 1 ↔ u = List.replicate u.length 1 := by
  induction u with
  | nil => simp [odometer_ne_one]
  | cons x u ih =>
    fin_cases x
    · simp [List.replicate_succ]
    · change (odometer.restrict (1 :: u) ≠ 1) ↔ 1 :: u = List.replicate (u.length + 1) 1
      rw [restrict_cons, restrictLetter_odometer_one, ih, List.replicate_succ, List.cons.injEq]
      simp

/-- At every level $l \in \mathbb{N}$, the binary odometer `Fin2.odometer` has exactly $1$
nontrivial vertex section (namely at the all-ones word $1^l$). -/
@[simp, grind =]
theorem nonTrivialCount_odometer (l : ℕ) : nonTrivialCount odometer l = 1 := by
  let ones : List.Vector (Fin 2) l := ⟨List.replicate l 1, List.length_replicate⟩
  have hset : nonTrivialSectionSet odometer l = {ones} := by
    ext w
    rw [mem_nonTrivialSectionSet_iff, restrict_odometer_ne_one_iff, w.toList_length,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ List.Vector.eq _ _ h, congrArg List.Vector.toList⟩
  rw [nonTrivialCount_def, hset]
  exact Nat.card_unique

/-- The binary odometer `Fin2.odometer` has bounded activity. -/
theorem hasBoundedActivity_odometer : HasBoundedActivity odometer :=
  ⟨1, fun l ↦ (nonTrivialCount_odometer l).le⟩

/-- The binary odometer `Fin2.odometer` belongs to `almostTrivialSubgroup (Fin 2)`. -/
theorem odometer_mem_almostTrivialSubgroup : odometer ∈ almostTrivialSubgroup (Fin 2) :=
  hasBoundedActivity_odometer.mem_almostTrivialSubgroup

private theorem nonTrivialCount_fin2_succ (g : TreeAut (Fin 2)) (l : ℕ) :
    nonTrivialCount g (l + 1) =
      nonTrivialCount (g.restrictLetter 0) l + nonTrivialCount (g.restrictLetter 1) l := by
  let S0 : Set (List.Vector (Fin 2) (l + 1)) :=
    {w | ∃ u ∈ nonTrivialSectionSet (g.restrictLetter 0) l, w = 0 ::ᵥ u}
  let S1 : Set (List.Vector (Fin 2) (l + 1)) :=
    {w | ∃ u ∈ nonTrivialSectionSet (g.restrictLetter 1) l, w = 1 ::ᵥ u}
  have hunion : nonTrivialSectionSet g (l + 1) = S0 ∪ S1 := by
    ext w
    obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons w
    fin_cases x
    · simp only [S0, S1, mem_nonTrivialSectionSet_iff, List.Vector.toList_cons, restrict_cons,
        mem_union, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ Or.inl ⟨u, h, rfl⟩, ?_⟩
      rintro (⟨u', hu', heq⟩ | ⟨u', _, heq⟩)
      · have hu_eq : u = u' := by
          have htl := congrArg List.Vector.toList heq
          simp only [List.Vector.toList_cons, List.cons.injEq] at htl
          exact List.Vector.eq _ _ htl.2
        exact hu_eq ▸ hu'
      · have hhd := congrArg (fun v : List.Vector (Fin 2) (l + 1) ↦ v.head) heq
        simp at hhd
    · simp only [S0, S1, mem_nonTrivialSectionSet_iff, List.Vector.toList_cons, restrict_cons,
        mem_union, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ Or.inr ⟨u, h, rfl⟩, ?_⟩
      rintro (⟨u', _, heq⟩ | ⟨u', hu', heq⟩)
      · have hhd := congrArg (fun v : List.Vector (Fin 2) (l + 1) ↦ v.head) heq
        simp at hhd
      · have hu_eq : u = u' := by
          have htl := congrArg List.Vector.toList heq
          simp only [List.Vector.toList_cons, List.cons.injEq] at htl
          exact List.Vector.eq _ _ htl.2
        exact hu_eq ▸ hu'
  have hdisj : Disjoint S0 S1 := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u0, -, rfl⟩ ⟨u1, -, heq⟩
    have hhd := congrArg (fun v : List.Vector (Fin 2) (l + 1) ↦ v.head) heq
    simp at hhd
  have hcard0 : S0.ncard = nonTrivialCount (g.restrictLetter 0) l := by
    rw [← Nat.card_coe_set_eq, nonTrivialCount_def]
    refine Nat.card_congr
      { toFun := fun w ↦ ⟨w.1.tail, ?_⟩
        invFun := fun u ↦ ⟨0 ::ᵥ u.1, u.1, u.2, rfl⟩
        left_inv := fun ⟨_, u, _, rfl⟩ ↦
          Subtype.ext (congrArg (0 ::ᵥ ·) (List.Vector.tail_cons 0 u))
        right_inv := fun u ↦ Subtype.ext (List.Vector.tail_cons 0 u.1) }
    obtain ⟨u, hu, hw⟩ := w.2
    rwa [hw, List.Vector.tail_cons]
  have hcard1 : S1.ncard = nonTrivialCount (g.restrictLetter 1) l := by
    rw [← Nat.card_coe_set_eq, nonTrivialCount_def]
    refine Nat.card_congr
      { toFun := fun w ↦ ⟨w.1.tail, ?_⟩
        invFun := fun u ↦ ⟨1 ::ᵥ u.1, u.1, u.2, rfl⟩
        left_inv := fun ⟨_, u, _, rfl⟩ ↦
          Subtype.ext (congrArg (1 ::ᵥ ·) (List.Vector.tail_cons 1 u))
        right_inv := fun u ↦ Subtype.ext (List.Vector.tail_cons 1 u.1) }
    obtain ⟨u, hu, hw⟩ := w.2
    rwa [hw, List.Vector.tail_cons]
  rw [nonTrivialCount_def, Nat.card_coe_set_eq, hunion, Set.ncard_union_eq hdisj, hcard0, hcard1]

private theorem nonTrivialCount_grigorchukA_succ (k : ℕ) :
    nonTrivialCount grigorchukA (k + 1) = 0 := by
  rw [nonTrivialCount_fin2_succ, restrictLetter_grigorchukA, restrictLetter_grigorchukA,
    nonTrivialCount_one, add_zero]

private theorem nonTrivialCount_grigorchuk_bcd_le_two (l : ℕ) :
    nonTrivialCount grigorchukB l ≤ 2 ∧
      nonTrivialCount grigorchukC l ≤ 2 ∧
      nonTrivialCount grigorchukD l ≤ 2 := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    rcases l with _ | _ | k
    · have hb := nonTrivialCount_le_card_pow grigorchukB 0
      have hc := nonTrivialCount_le_card_pow grigorchukC 0
      have hd := nonTrivialCount_le_card_pow grigorchukD 0
      simp only [pow_zero] at hb hc hd
      omega
    · have hb := nonTrivialCount_le_card_pow grigorchukB 1
      have hc := nonTrivialCount_le_card_pow grigorchukC 1
      have hd := nonTrivialCount_le_card_pow grigorchukD 1
      have hcard2 : Nat.card (Fin 2) = 2 := Nat.card_fin 2
      rw [pow_one, hcard2] at hb hc hd
      exact ⟨hb, hc, hd⟩
    · obtain ⟨ihB, ihC, ihD⟩ := ih (k + 1) (Nat.lt_succ_self (k + 1))
      refine ⟨?_, ?_, ?_⟩
      · rw [nonTrivialCount_fin2_succ, restrictLetter_grigorchukB_zero,
          restrictLetter_grigorchukB_one, nonTrivialCount_grigorchukA_succ, zero_add]
        exact ihC
      · rw [nonTrivialCount_fin2_succ, restrictLetter_grigorchukC_zero,
          restrictLetter_grigorchukC_one, nonTrivialCount_grigorchukA_succ, zero_add]
        exact ihD
      · rw [nonTrivialCount_fin2_succ, restrictLetter_grigorchukD_zero,
          restrictLetter_grigorchukD_one, nonTrivialCount_one, zero_add]
        exact ihB

/-- Generator `Fin2.grigorchukA` of the First Grigorchuk group has bounded activity. -/
theorem hasBoundedActivity_grigorchukA : HasBoundedActivity grigorchukA :=
  ⟨1, fun l ↦ by
    cases l with
    | zero => simpa using nonTrivialCount_le_card_pow grigorchukA 0
    | succ k => simp [nonTrivialCount_grigorchukA_succ]⟩

/-- Generator `Fin2.grigorchukB` of the First Grigorchuk group has bounded activity. -/
theorem hasBoundedActivity_grigorchukB : HasBoundedActivity grigorchukB :=
  ⟨2, fun l ↦ (nonTrivialCount_grigorchuk_bcd_le_two l).1⟩

/-- Generator `Fin2.grigorchukC` of the First Grigorchuk group has bounded activity. -/
theorem hasBoundedActivity_grigorchukC : HasBoundedActivity grigorchukC :=
  ⟨2, fun l ↦ (nonTrivialCount_grigorchuk_bcd_le_two l).2.1⟩

/-- Generator `Fin2.grigorchukD` of the First Grigorchuk group has bounded activity. -/
theorem hasBoundedActivity_grigorchukD : HasBoundedActivity grigorchukD :=
  ⟨2, fun l ↦ (nonTrivialCount_grigorchuk_bcd_le_two l).2.2⟩

/-- The First Grigorchuk group `Fin2.grigorchukGroup` is contained in
`almostTrivialSubgroup (Fin 2)`. -/
theorem grigorchukGroup_le_almostTrivialSubgroup :
    grigorchukGroup ≤ almostTrivialSubgroup (Fin 2) := by
  rw [grigorchukGroup_def, Subgroup.closure_le]
  rintro g (rfl | rfl | rfl | rfl)
  · exact hasBoundedActivity_grigorchukA.mem_almostTrivialSubgroup
  · exact hasBoundedActivity_grigorchukB.mem_almostTrivialSubgroup
  · exact hasBoundedActivity_grigorchukC.mem_almostTrivialSubgroup
  · exact hasBoundedActivity_grigorchukD.mem_almostTrivialSubgroup

end Fin2Activity

end AlmostTrivialSubgroupAndPolynomial

/-! ### 4. Consecutive Words Along the Adding Machine and Non-Paradoxicality of `G₀` -/

section NonParadoxicalBoundaryAction

private theorem zpow_eq_one_of_isSphericallyTransitive_fix {X : Type*}
    {g : TreeAut X} (hg : g.IsSphericallyTransitive) {n : ℕ} {v : List.Vector X n} {k : ℤ}
    (hfix : (levelHom n g ^ k) v = v) : levelHom n g ^ k = 1 := by
  ext1 u
  obtain ⟨m, hm⟩ := (hg.isCycleOn_univ n).2 (Set.mem_univ v) (Set.mem_univ u)
  have hm' : (levelHom n g ^ m) v = u := hm
  rw [← hm', ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply, hfix,
    Equiv.Perm.one_apply]

/-- Over a finite nontrivial alphabet $X$, integer powers of any spherically transitive tree
automorphism act freely on every infinite word $w : \mathbb{N} \to X$. -/
theorem zpow_smul_infWord_injective_of_isSphericallyTransitive {X : Type*} [Finite X] [Nontrivial X]
    {g : TreeAut X} (hg : g.IsSphericallyTransitive) (w : ℕ → X) :
    Function.Injective (fun k : ℤ ↦ (g ^ k) • w) := by
  intro a b hab
  by_contra hne
  let k : ℤ := b - a
  have hk0 : k ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let n : ℕ := k.natAbs
  have hn_pos : 0 < n := Int.natAbs_pos.mpr hk0
  have hpref : wordPrefix ((g ^ a) • w) n = wordPrefix ((g ^ b) • w) n :=
    congrArg (fun u ↦ wordPrefix u n) hab
  rw [wordPrefix_smul, wordPrefix_smul] at hpref
  have hfix_list : (g ^ k) (wordPrefix w n) = wordPrefix w n := by
    calc (g ^ k) (wordPrefix w n)
        = (g ^ (-a)) ((g ^ b) (wordPrefix w n)) := by
          rw [← mul_apply, ← zpow_add, show -a + b = k by omega]
      _ = (g ^ (-a)) ((g ^ a) (wordPrefix w n)) := by rw [← hpref]
      _ = wordPrefix w n := by rw [← mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, one_apply]
  let v₀ : List.Vector X n := ⟨wordPrefix w n, length_wordPrefix w n⟩
  have hfix : (levelHom n g ^ k) v₀ = v₀ := by
    apply List.Vector.eq
    rw [← map_zpow, levelHom_toList]
    exact hfix_list
  have hdvd_int : (orderOf (levelHom n g) : ℤ) ∣ k :=
    orderOf_dvd_iff_zpow_eq_one.mpr (zpow_eq_one_of_isSphericallyTransitive_fix hg hfix)
  have hdvd_nat : orderOf (levelHom n g) ∣ n := Int.natCast_dvd.mp hdvd_int
  rw [hg.orderOf_levelHom n] at hdvd_nat
  have hle : Nat.card X ^ n ≤ n := Nat.le_of_dvd hn_pos hdvd_nat
  have hcard : 2 ≤ Nat.card X := Finite.one_lt_card
  have hpow : 2 ^ n ≤ Nat.card X ^ n := Nat.pow_le_pow_left hcard n
  exact Nat.not_lt.mpr (hpow.trans hle) Nat.lt_two_pow_self

/-- Over a finite nontrivial alphabet $X$, the orbit map $k \mapsto \tau^k \cdot w$ of
`alphabetOdometer X` on any infinite word $w : \mathbb{N} \to X$ is injective. -/
theorem zpow_alphabetOdometer_smul_injective {X : Type*} [Finite X] [Nontrivial X]
    (w : ℕ → X) :
    Function.Injective (fun k : ℤ ↦ (alphabetOdometer X ^ k) • w) :=
  zpow_smul_infWord_injective_of_isSphericallyTransitive
    (isSphericallyTransitive_alphabetOdometer X) w

/-- Set $\{ \tau^k \cdot w \mid a \le k < b \}$ of consecutive infinite words along the
adding-machine orbit of $w : \mathbb{N} \to X$, where $\tau = \mathrm{alphabetOdometer}(X)$. -/
@[expose] noncomputable def consecutiveWords {X : Type*} [Finite X] [Nonempty X]
    (w : ℕ → X) (a b : ℤ) : Set (ℕ → X) :=
  (fun k : ℤ ↦ (alphabetOdometer X ^ k) • w) '' Set.Ico a b

/-- Definitional unfolding of `consecutiveWords`. -/
theorem consecutiveWords_def {X : Type*} [Finite X] [Nonempty X]
    (w : ℕ → X) (a b : ℤ) :
    consecutiveWords w a b = (fun k : ℤ ↦ (alphabetOdometer X ^ k) • w) '' Set.Ico a b := rfl

/-- Membership in `consecutiveWords w a b` holds iff $v = \tau^k \cdot w$ for some
$k \in [a, b)$. -/
@[simp, grind =]
theorem mem_consecutiveWords_iff {X : Type*} [Finite X] [Nonempty X]
    {w : ℕ → X} {a b : ℤ} {v : ℕ → X} :
    v ∈ consecutiveWords w a b ↔
      ∃ k : ℤ, (a ≤ k ∧ k < b) ∧ (alphabetOdometer X ^ k) • w = v := Iff.rfl

private def icoAddNatEquiv (a : ℤ) (n : ℕ) : Fin n ≃ Set.Ico a (a + n) where
  toFun i := ⟨a + i.1, ⟨by omega, by omega⟩⟩
  invFun k := ⟨(k.1 - a).toNat, by have := k.2.1; have := k.2.2; omega⟩
  left_inv i := by
    ext
    dsimp only
    omega
  right_inv k := by
    ext
    have hk := k.2.1
    dsimp only
    omega

/-- Every interval `consecutiveWords w a b` of consecutive words is finite. -/
theorem finite_consecutiveWords {X : Type*} [Finite X] [Nonempty X]
    (w : ℕ → X) (a b : ℤ) : (consecutiveWords w a b).Finite :=
  (Set.finite_Ico a b).image _

/-- Monotonicity of `consecutiveWords` under expansion of the index interval $[a, b) \subseteq
[a', b')$. -/
theorem consecutiveWords_mono {X : Type*} [Finite X] [Nonempty X]
    (w : ℕ → X) {a a' b b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    consecutiveWords w a b ⊆ consecutiveWords w a' b' :=
  Set.image_mono (Set.Ico_subset_Ico ha hb)

/-- Whenever $a < b$, `consecutiveWords w a b` is nonempty. -/
theorem nonempty_consecutiveWords {X : Type*} [Finite X] [Nonempty X]
    (w : ℕ → X) {a b : ℤ} (hab : a < b) : (consecutiveWords w a b).Nonempty :=
  (Set.nonempty_Ico.mpr hab).image _

/-- Over a finite nontrivial alphabet $X$, `consecutiveWords w a (a + n)` has exact cardinality
$n$. -/
theorem natCard_consecutiveWords_add_natCast {X : Type*} [Finite X] [Nontrivial X]
    (w : ℕ → X) (a : ℤ) (n : ℕ) :
    Nat.card (consecutiveWords w a (a + n)) = n := by
  have hinj := zpow_alphabetOdometer_smul_injective w
  let e : Fin n ≃ consecutiveWords w a (a + n) :=
    (icoAddNatEquiv a n).trans (Equiv.Set.image _ (Set.Ico a (a + n)) hinj)
  exact (Nat.card_congr e.symm).trans (Nat.card_fin n)

/-- Cardinality of the primary block $F = \{w + 1, \dots, w + s |X|^l\}$ equals $s |X|^l$. -/
theorem natCard_consecutiveWords_block {X : Type*} [Finite X] [Nontrivial X]
    (w : ℕ → X) (l s : ℕ) :
    Nat.card (consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l)) = s * Nat.card X ^ l := by
  have heq : (1 : ℤ) + s * (Nat.card X : ℤ) ^ l = 1 + ((s * Nat.card X ^ l : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq]
  exact natCard_consecutiveWords_add_natCast w 1 (s * Nat.card X ^ l)

/-- Cardinality of the enlarged block $F' = \{w + 1 - |X|^l, \dots, w + (s + 1) |X|^l\}$ equals
$(s + 2) |X|^l$. -/
theorem natCard_consecutiveWords_superset {X : Type*} [Finite X] [Nontrivial X]
    (w : ℕ → X) (l s : ℕ) :
    Nat.card
      (consecutiveWords w (1 - (Nat.card X : ℤ) ^ l) (1 + (s + 1) * (Nat.card X : ℤ) ^ l)) =
        (s + 2) * Nat.card X ^ l := by
  have heq : (1 : ℤ) + (s + 1) * (Nat.card X : ℤ) ^ l =
      (1 - (Nat.card X : ℤ) ^ l) + (((s + 2) * Nat.card X ^ l : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq]
  exact natCard_consecutiveWords_add_natCast w (1 - (Nat.card X : ℤ) ^ l) ((s + 2) * Nat.card X ^ l)

/-- Over a finite nontrivial alphabet $X$, any block `consecutiveWords w a (a + |X|^l)` of $|X|^l$
consecutive words maps bijectively onto `List.Vector X l` via length-$l$ prefix extraction. -/
theorem bijOn_wordPrefix_consecutiveWords {X : Type*} [Finite X] [Nontrivial X]
    (w : ℕ → X) (a : ℤ) (l : ℕ) :
    Set.BijOn (fun v : ℕ → X ↦ (⟨wordPrefix v l, length_wordPrefix v l⟩ : List.Vector X l))
      (consecutiveWords w a (a + (Nat.card X : ℤ) ^ l)) Set.univ := by
  cases nonempty_fintype X
  let f : (ℕ → X) → List.Vector X l := fun v ↦ ⟨wordPrefix v l, length_wordPrefix v l⟩
  let S : Set (ℕ → X) := consecutiveWords w a (a + (Nat.card X : ℤ) ^ l)
  have hmaps : Set.MapsTo f S Set.univ := fun _ _ ↦ Set.mem_univ _
  have hinj : Set.InjOn f S := by
    rintro v₁ ⟨k₁, hk₁, rfl⟩ v₂ ⟨k₂, hk₂, rfl⟩ hfv
    have hpref : wordPrefix ((alphabetOdometer X ^ k₁) • w) l =
        wordPrefix ((alphabetOdometer X ^ k₂) • w) l := congrArg List.Vector.toList hfv
    rw [wordPrefix_smul, wordPrefix_smul] at hpref
    let u₀ : List.Vector X l := ⟨wordPrefix w l, length_wordPrefix w l⟩
    have hfix : (levelHom l (alphabetOdometer X) ^ (k₂ - k₁)) u₀ = u₀ := by
      apply List.Vector.eq
      rw [← map_zpow, levelHom_toList]
      calc (alphabetOdometer X ^ (k₂ - k₁)) (wordPrefix w l)
          = (alphabetOdometer X ^ (-k₁)) ((alphabetOdometer X ^ k₂) (wordPrefix w l)) := by
            rw [← mul_apply, ← zpow_add, show -k₁ + k₂ = k₂ - k₁ by omega]
        _ = (alphabetOdometer X ^ (-k₁)) ((alphabetOdometer X ^ k₁) (wordPrefix w l)) := by
            rw [← hpref]
        _ = wordPrefix w l := by
            rw [← mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, one_apply]
    have hτ := isSphericallyTransitive_alphabetOdometer X
    have hdvd_int : (orderOf (levelHom l (alphabetOdometer X)) : ℤ) ∣ (k₂ - k₁) :=
      orderOf_dvd_iff_zpow_eq_one.mpr (zpow_eq_one_of_isSphericallyTransitive_fix hτ hfix)
    have hdvd_nat : orderOf (levelHom l (alphabetOdometer X)) ∣ (k₂ - k₁).natAbs :=
      Int.natCast_dvd.mp hdvd_int
    rw [hτ.orderOf_levelHom l] at hdvd_nat
    have hlt_abs : (k₂ - k₁).natAbs < Nat.card X ^ l := by
      have hk₁l := hk₁.1
      have hk₁u := hk₁.2
      have hk₂l := hk₂.1
      have hk₂u := hk₂.2
      have hpow_cast : ((Nat.card X ^ l : ℕ) : ℤ) = (Nat.card X : ℤ) ^ l := by push_cast; rfl
      omega
    have habs0 : (k₂ - k₁).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_abs
    have hk_eq : k₁ = k₂ := by omega
    rw [hk_eq]
  classical
  have hS_fin : S.Finite := finite_consecutiveWords w a (a + (Nat.card X : ℤ) ^ l)
  let _ : Fintype S := hS_fin.fintype
  have hcardS : Fintype.card S = Fintype.card (List.Vector X l) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_vector]
    have heq : a + (Nat.card X : ℤ) ^ l = a + ((Nat.card X ^ l : ℕ) : ℤ) := by push_cast; rfl
    change Nat.card (consecutiveWords w a (a + (Nat.card X : ℤ) ^ l)) = Nat.card X ^ l
    rw [heq]
    exact natCard_consecutiveWords_add_natCast w a (Nat.card X ^ l)
  let g_map : S → List.Vector X l := fun x ↦ f x.1
  have hg_inj : Function.Injective g_map := fun x₁ x₂ hx ↦ Subtype.ext (hinj x₁.2 x₂.2 hx)
  have hg_bij : Function.Bijective g_map :=
    (Fintype.bijective_iff_injective_and_card g_map).mpr ⟨hg_inj, hcardS⟩
  have hsurj : Set.SurjOn f S Set.univ := fun u _ ↦ by
    obtain ⟨x, hx⟩ := hg_bij.2 u
    exact ⟨x.1, x.2, hx⟩
  exact ⟨hmaps, hinj, hsurj⟩

/-- Every sub-block $F_j = \{w + 1 + j |X|^l, \dots, w + (j + 1) |X|^l\}$ maps bijectively onto
`List.Vector X l` under length-$l$ prefix extraction. -/
theorem bijOn_wordPrefix_consecutiveWords_subblock {X : Type*} [Finite X] [Nontrivial X]
    (w : ℕ → X) (j l : ℕ) :
    Set.BijOn (fun v : ℕ → X ↦ (⟨wordPrefix v l, length_wordPrefix v l⟩ : List.Vector X l))
      (consecutiveWords w (1 + j * (Nat.card X : ℤ) ^ l) (1 + (j + 1) * (Nat.card X : ℤ) ^ l))
      Set.univ := by
  have heq : (1 : ℤ) + ((j : ℤ) + 1) * (Nat.card X : ℤ) ^ l =
      (1 + (j : ℤ) * (Nat.card X : ℤ) ^ l) + (Nat.card X : ℤ) ^ l := by ring
  rw [heq]
  exact bijOn_wordPrefix_consecutiveWords w (1 + j * (Nat.card X : ℤ) ^ l) l

private theorem restrict_finOdometer_eq_one_of_lsbDigitVal_succ_lt {m l : ℕ} [NeZero m]
    {u : List.Vector (Fin m) l} (h : lsbDigitVal u + 1 < m ^ l) :
    (finOdometer m).restrict u.toList = 1 := by
  induction l with
  | zero =>
    rw [lsbDigitVal_zero, pow_zero] at h
    omega
  | succ l ih =>
    obtain ⟨x, v, rfl⟩ := List.Vector.exists_eq_cons u
    rw [List.Vector.toList_cons, restrict_cons, restrictLetter_finOdometer]
    by_cases hx : x.val + 1 = m
    · simp only [hx, ↓reduceIte]
      apply ih
      rw [lsbDigitVal_cons, pow_succ'] at h
      have hmul : m * (lsbDigitVal v + 1) < m * m ^ l := by
        calc m * (lsbDigitVal v + 1)
            = (x.val + 1) + m * lsbDigitVal v := by rw [hx]; ring
          _ = x.val + m * lsbDigitVal v + 1 := by ring
          _ < m * m ^ l := h
      exact lt_of_mul_lt_mul_left hmul (Nat.zero_le m)
    · simp [hx]

private theorem lsbDigitVal_finOdometer_pow_zero {m l r : ℕ} [NeZero m] (hr : r < m ^ l) :
    lsbDigitVal (levelHom l (finOdometer m ^ r)
      ((lsbDigitEquiv m l).symm ⟨0, Nat.pow_pos (NeZero.pos m)⟩)) = r := by
  let u₀ : List.Vector (Fin m) l := (lsbDigitEquiv m l).symm ⟨0, Nat.pow_pos (NeZero.pos m)⟩
  have hu₀ : lsbDigitVal u₀ = 0 :=
    congrArg Fin.val ((lsbDigitEquiv m l).apply_symm_apply ⟨0, Nat.pow_pos (NeZero.pos m)⟩)
  have hmod : ∀ k : ℕ, lsbDigitVal (levelHom l (finOdometer m ^ k) u₀) = k % m ^ l := by
    intro k
    induction k with
    | zero => simp [hu₀]
    | succ k ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply, lsbDigitVal_finOdometer, ih, Nat.mod_add_mod]
  exact (hmod r).trans (Nat.mod_eq_of_lt hr)

private theorem finOdometer_pow_smul_prependWord_zero {m l r : ℕ} [NeZero m]
    (hr : r < m ^ l) (t : ℕ → Fin m) :
    (finOdometer m ^ r) •
        prependWord ((lsbDigitEquiv m l).symm ⟨0, Nat.pow_pos (NeZero.pos m)⟩).toList t =
      prependWord (levelHom l (finOdometer m ^ r)
        ((lsbDigitEquiv m l).symm ⟨0, Nat.pow_pos (NeZero.pos m)⟩)).toList t := by
  let u₀ : List.Vector (Fin m) l := (lsbDigitEquiv m l).symm ⟨0, Nat.pow_pos (NeZero.pos m)⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have hr_lt : r < m ^ l := Nat.lt_of_succ_lt hr
    rw [pow_succ', mul_smul, ih hr_lt, smul_prependWord]
    have hval : lsbDigitVal (levelHom l (finOdometer m ^ r) u₀) = r :=
      lsbDigitVal_finOdometer_pow_zero hr_lt
    have hsec : (finOdometer m).restrict (levelHom l (finOdometer m ^ r) u₀).toList = 1 :=
      restrict_finOdometer_eq_one_of_lsbDigitVal_succ_lt (by rw [hval]; exact hr)
    rw [hsec, one_smul]
    rfl

private theorem exists_zpow_finOdometer_smul_of_wordDrop_eq {m l : ℕ} [NeZero m]
    {v₁ v₂ : ℕ → Fin m} (hdrop : wordDrop v₂ l = wordDrop v₁ l) :
    ∃ δ : ℤ, -((m : ℤ) ^ l) < δ ∧ δ < (m : ℤ) ^ l ∧ v₂ = (finOdometer m ^ δ) • v₁ := by
  let t : ℕ → Fin m := wordDrop v₁ l
  let u₀ : List.Vector (Fin m) l := (lsbDigitEquiv m l).symm ⟨0, Nat.pow_pos (NeZero.pos m)⟩
  let w₀ : ℕ → Fin m := prependWord u₀.toList t
  let p₁ : List.Vector (Fin m) l := ⟨wordPrefix v₁ l, length_wordPrefix v₁ l⟩
  let p₂ : List.Vector (Fin m) l := ⟨wordPrefix v₂ l, length_wordPrefix v₂ l⟩
  let r₁ : ℕ := lsbDigitVal p₁
  let r₂ : ℕ := lsbDigitVal p₂
  have hr₁ : r₁ < m ^ l := lsbDigitVal_lt p₁
  have hr₂ : r₂ < m ^ l := lsbDigitVal_lt p₂
  have hp₁ : levelHom l (finOdometer m ^ r₁) u₀ = p₁ := by
    apply (lsbDigitEquiv m l).injective
    ext
    exact lsbDigitVal_finOdometer_pow_zero hr₁
  have hp₂ : levelHom l (finOdometer m ^ r₂) u₀ = p₂ := by
    apply (lsbDigitEquiv m l).injective
    ext
    exact lsbDigitVal_finOdometer_pow_zero hr₂
  have hv₁ : (finOdometer m ^ r₁) • w₀ = v₁ := by
    rw [finOdometer_pow_smul_prependWord_zero hr₁ t, hp₁]
    exact prependWord_wordPrefix_wordDrop v₁ l
  have hv₂ : (finOdometer m ^ r₂) • w₀ = v₂ := by
    rw [finOdometer_pow_smul_prependWord_zero hr₂ t, hp₂]
    change prependWord (wordPrefix v₂ l) (wordDrop v₁ l) = v₂
    rw [← hdrop, prependWord_wordPrefix_wordDrop]
  refine ⟨(r₂ : ℤ) - (r₁ : ℤ), ?_, ?_, ?_⟩
  · have hcast : ((m ^ l : ℕ) : ℤ) = (m : ℤ) ^ l := by push_cast; rfl
    omega
  · have hcast : ((m ^ l : ℕ) : ℤ) = (m : ℤ) ^ l := by push_cast; rfl
    omega
  · rw [← hv₁, ← hv₂, ← mul_smul, ← zpow_natCast, ← zpow_natCast, ← zpow_add, sub_add_cancel]

private theorem wordPrefix_comp {X Y : Type*} (f : X → Y) (w : ℕ → X) (n : ℕ) :
    wordPrefix (f ∘ w) n = List.map f (wordPrefix w n) := by
  rw [wordPrefix_def, wordPrefix_def, List.map_ofFn]
  rfl

private theorem congr_smul_infWord {X Y : Type*} (e : X ≃ Y) (g : TreeAut X) (w : ℕ → X) :
    congr e g • (e ∘ w) = e ∘ (g • w) := by
  apply eq_of_forall_wordPrefix_eq
  intro n
  rw [wordPrefix_smul, congr_apply, wordPrefix_comp, wordPrefix_comp, wordPrefix_smul,
    List.map_map]
  simp

private theorem alphabetOdometer_eq_congr (X : Type*) [Finite X] [Nonempty X] :
    alphabetOdometer X =
      let _ : NeZero (Nat.card X) := ⟨Nat.pos_iff_ne_zero.mp Nat.card_pos⟩
      congr (Finite.equivFin X).symm (finOdometer (Nat.card X)) := rfl

private theorem exists_zpow_alphabetOdometer_smul_of_wordDrop_eq {X : Type*}
    [Finite X] [Nonempty X] {l : ℕ} {v₁ v₂ : ℕ → X} (hdrop : wordDrop v₂ l = wordDrop v₁ l) :
    ∃ δ : ℤ, -((Nat.card X : ℤ) ^ l) < δ ∧ δ < (Nat.card X : ℤ) ^ l ∧
      v₂ = (alphabetOdometer X ^ δ) • v₁ := by
  let m : ℕ := Nat.card X
  let _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp Nat.card_pos⟩
  let e : Fin m ≃ X := (Finite.equivFin X).symm
  have hdrop' : wordDrop (e.symm ∘ v₂) l = wordDrop (e.symm ∘ v₁) l := by
    funext k
    exact congrArg e.symm (congrFun hdrop k)
  obtain ⟨δ, hδ_lo, hδ_hi, hδ_eq⟩ := exists_zpow_finOdometer_smul_of_wordDrop_eq hdrop'
  refine ⟨δ, hδ_lo, hδ_hi, ?_⟩
  have hv₁_comp : e ∘ (e.symm ∘ v₁) = v₁ := by funext k; simp
  have hv₂_comp : e ∘ (e.symm ∘ v₂) = v₂ := by funext k; simp
  rw [alphabetOdometer_eq_congr X, ← map_zpow]
  change v₂ = congr e (finOdometer m ^ δ) • v₁
  rw [← hv₁_comp, congr_smul_infWord, ← hδ_eq, hv₂_comp]

/-- If an infinite word $v \in F = \{w + 1, \dots, w + s |X|^l\}$ moves $g \in \mathrm{Aut}(X^*)$
to the trivial section at level $l$, then $g \cdot v$ remains inside the enlarged block
$F' = \{w + 1 - |X|^l, \dots, w + (s + 1) |X|^l\}$. -/
theorem smul_mem_consecutiveWords_superset_of_restrict_eq_one {X : Type*} [Finite X] [Nonempty X]
    {g : TreeAut X} {w v : ℕ → X} {l s : ℕ}
    (hv : v ∈ consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l))
    (hsec : g.restrict (wordPrefix v l) = 1) :
    g • v ∈ consecutiveWords w (1 - (Nat.card X : ℤ) ^ l) (1 + (s + 1) * (Nat.card X : ℤ) ^ l) := by
  obtain ⟨k, ⟨hk_lo, hk_hi⟩, rfl⟩ := hv
  have hdrop : wordDrop (g • ((alphabetOdometer X ^ k) • w)) l =
      wordDrop ((alphabetOdometer X ^ k) • w) l :=
    wordDrop_smul_eq_of_restrict_eq_one hsec
  obtain ⟨δ, hδ_lo, hδ_hi, hδ_eq⟩ := exists_zpow_alphabetOdometer_smul_of_wordDrop_eq hdrop
  refine ⟨δ + k, ⟨?_, ?_⟩, ?_⟩
  · omega
  · have hexp : (1 : ℤ) + ((s : ℤ) + 1) * (Nat.card X : ℤ) ^ l =
        1 + (s : ℤ) * (Nat.card X : ℤ) ^ l + (Nat.card X : ℤ) ^ l := by ring
    omega
  · dsimp only
    rw [zpow_add, mul_smul, ← hδ_eq]

private theorem natCard_consecutiveWords_nonTrivialPrefix_le {X : Type*} [Finite X] [Nontrivial X]
    (g : TreeAut X) (w : ℕ → X) (l s : ℕ) :
    Nat.card {v : ℕ → X |
      v ∈ consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l) ∧
        g.restrict (wordPrefix v l) ≠ 1} ≤ s * nonTrivialCount g l := by
  cases nonempty_fintype X
  induction s with
  | zero =>
    have hemp : {v : ℕ → X |
        v ∈ consecutiveWords w 1 (1 + (0 : ℕ) * (Nat.card X : ℤ) ^ l) ∧
          g.restrict (wordPrefix v l) ≠ 1} = ∅ := by
      ext v
      simp
    rw [hemp]
    simp
  | succ s ih =>
    let A : Set (ℕ → X) :=
      {v | v ∈ consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l) ∧
        g.restrict (wordPrefix v l) ≠ 1}
    let B : Set (ℕ → X) :=
      {v | v ∈ consecutiveWords w (1 + s * (Nat.card X : ℤ) ^ l)
        (1 + (s + 1 : ℕ) * (Nat.card X : ℤ) ^ l) ∧ g.restrict (wordPrefix v l) ≠ 1}
    have hsplit : {v : ℕ → X |
        v ∈ consecutiveWords w 1 (1 + (s + 1 : ℕ) * (Nat.card X : ℤ) ^ l) ∧
          g.restrict (wordPrefix v l) ≠ 1} ⊆ A ∪ B := by
      rintro v ⟨⟨k, ⟨hk1, hk2⟩, rfl⟩, hsec⟩
      by_cases hmid : k < 1 + s * (Nat.card X : ℤ) ^ l
      · exact Or.inl ⟨⟨k, ⟨hk1, hmid⟩, rfl⟩, hsec⟩
      · exact Or.inr ⟨⟨k, ⟨not_lt.mp hmid, hk2⟩, rfl⟩, hsec⟩
    have hA_fin : A.Finite :=
      (finite_consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l)).subset fun _ hv ↦ hv.1
    have hB_fin : B.Finite :=
      (finite_consecutiveWords w (1 + s * (Nat.card X : ℤ) ^ l)
        (1 + (s + 1 : ℕ) * (Nat.card X : ℤ) ^ l)).subset fun _ hv ↦ hv.1
    have hB_le : B.ncard ≤ nonTrivialCount g l := by
      have hbij := bijOn_wordPrefix_consecutiveWords_subblock w s l
      let f : (ℕ → X) → List.Vector X l := fun v ↦ ⟨wordPrefix v l, length_wordPrefix v l⟩
      have hinjB : Set.InjOn f B := hbij.injOn.mono fun _ hv ↦ hv.1
      have hmapsB : Set.MapsTo f B (nonTrivialSectionSet g l) := fun _ hv ↦ hv.2
      rw [nonTrivialCount_def, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard_of_injOn f hmapsB hinjB (Set.toFinite _)
    have hle1 : {v : ℕ → X |
        v ∈ consecutiveWords w 1 (1 + (s + 1 : ℕ) * (Nat.card X : ℤ) ^ l) ∧
          g.restrict (wordPrefix v l) ≠ 1}.ncard ≤ (A ∪ B).ncard :=
      Set.ncard_le_ncard hsplit (hA_fin.union hB_fin)
    have hle2 : (A ∪ B).ncard ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    rw [← Nat.card_coe_set_eq] at hle1
    rw [← Nat.card_coe_set_eq] at hle2
    have hA_le : Nat.card A ≤ s * nonTrivialCount g l := ih
    calc Nat.card {v : ℕ → X |
          v ∈ consecutiveWords w 1 (1 + (s + 1 : ℕ) * (Nat.card X : ℤ) ^ l) ∧
            g.restrict (wordPrefix v l) ≠ 1}
        ≤ Nat.card A + B.ncard := hle1.trans hle2
      _ ≤ s * nonTrivialCount g l + nonTrivialCount g l := Nat.add_le_add hA_le hB_le
      _ = (s + 1) * nonTrivialCount g l := by ring

/-- Over a finite nontrivial alphabet $X$, at most $s \cdot NS(g, l)$ words in
$F = \{w + 1, \dots, w + s |X|^l\}$ are mapped by $g \in \mathrm{Aut}(X^*)$ outside
$F' = \{w + 1 - |X|^l, \dots, w + (s + 1) |X|^l\}$. -/
theorem natCard_escape_consecutiveWords_le {X : Type*} [Finite X] [Nontrivial X]
    (g : TreeAut X) (w : ℕ → X) (l s : ℕ) :
    Nat.card {v : ℕ → X |
      v ∈ consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l) ∧
        g • v ∉ consecutiveWords w (1 - (Nat.card X : ℤ) ^ l)
          (1 + (s + 1) * (Nat.card X : ℤ) ^ l)} ≤ s * nonTrivialCount g l := by
  let E : Set (ℕ → X) :=
    {v | v ∈ consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l) ∧
      g • v ∉ consecutiveWords w (1 - (Nat.card X : ℤ) ^ l)
        (1 + (s + 1) * (Nat.card X : ℤ) ^ l)}
  let N : Set (ℕ → X) :=
    {v | v ∈ consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l) ∧
      g.restrict (wordPrefix v l) ≠ 1}
  have hsub : E ⊆ N := fun v ⟨hvF, hvOut⟩ ↦
    ⟨hvF, fun hsec ↦ hvOut (smul_mem_consecutiveWords_superset_of_restrict_eq_one hvF hsec)⟩
  have hN_fin : N.Finite :=
    (finite_consecutiveWords w 1 (1 + s * (Nat.card X : ℤ) ^ l)).subset fun _ hv ↦ hv.1
  have hle : E.ncard ≤ N.ncard := Set.ncard_le_ncard hsub hN_fin
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hle
  exact hle.trans (natCard_consecutiveWords_nonTrivialPrefix_le g w l s)

/-- Over any finite nontrivial alphabet $X$, the space $X^\omega = (\mathbb{N} \to X)$ of infinite
words is not paradoxical under the boundary action of `almostTrivialSubgroup X` ($G_0$). -/
theorem not_paradoxical_almostTrivialSubgroup {X : Type*} [Finite X] [Nontrivial X] :
    ¬ TauCeti.Paradoxical (almostTrivialSubgroup X) (Set.univ : Set (ℕ → X)) := by
  refine not_paradoxical_univ_of_forall_superset_escape fun d h ↦ ?_
  have hcard : 1 < Nat.card X := Finite.one_lt_card
  have hcard_pos : 0 < Nat.card X := Nat.zero_lt_of_lt hcard
  let x₀ : X := Classical.arbitrary X
  let w : ℕ → X := fun _ ↦ x₀
  have hlim : ∀ i : Fin d,
      Filter.Tendsto
        (fun l : ℕ ↦ (nonTrivialCount ((h i : TreeAut X)⁻¹) l : ℝ) / (Nat.card X : ℝ) ^ l)
        Filter.atTop (nhds 0) := fun i ↦
    isAlmostTrivial_iff_tendsto_div.mp
      (mem_almostTrivialSubgroup_iff.mp ((almostTrivialSubgroup X).inv_mem (h i).2))
  have hsum_lim :
      Filter.Tendsto
        (fun l : ℕ ↦ ∑ i : Fin d,
          (nonTrivialCount ((h i : TreeAut X)⁻¹) l : ℝ) / (Nat.card X : ℝ) ^ l)
        Filter.atTop (nhds 0) := by
    have hfinset : ∀ s : Finset (Fin d),
        Filter.Tendsto
          (fun l : ℕ ↦ ∑ i ∈ s,
            (nonTrivialCount ((h i : TreeAut X)⁻¹) l : ℝ) / (Nat.card X : ℝ) ^ l)
          Filter.atTop (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hadd := (hlim a).add ih
        rw [add_zero] at hadd
        exact hadd.congr fun l ↦ (Finset.sum_insert ha).symm
    exact hfinset Finset.univ
  have hev : ∀ᶠ l : ℕ in Filter.atTop,
      (∑ i : Fin d, (nonTrivialCount ((h i : TreeAut X)⁻¹) l : ℝ) / (Nat.card X : ℝ) ^ l) <
        1 / 4 :=
    hsum_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨l, hl⟩ := hev.exists
  have hM_pos : 0 < Nat.card X ^ l := Nat.pow_pos hcard_pos
  have hM_real_pos : (0 : ℝ) < (Nat.card X : ℝ) ^ l := by exact_mod_cast hM_pos
  have hsum_lt_real :
      (∑ i : Fin d, (nonTrivialCount ((h i : TreeAut X)⁻¹) l : ℝ)) <
        (1 / 4 : ℝ) * (Nat.card X : ℝ) ^ l := by
    rw [← Finset.sum_div] at hl
    exact (div_lt_iff₀ hM_real_pos).mp hl
  have hsum_lt_nat :
      4 * ∑ i : Fin d, nonTrivialCount ((h i : TreeAut X)⁻¹) l < Nat.card X ^ l := by
    have h4 : (4 : ℝ) * ∑ i : Fin d, (nonTrivialCount ((h i : TreeAut X)⁻¹) l : ℝ) <
        (Nat.card X : ℝ) ^ l := by linarith
    exact_mod_cast h4
  let F : Set (ℕ → X) := consecutiveWords w 1 (1 + (8 : ℕ) * (Nat.card X : ℤ) ^ l)
  let F' : Set (ℕ → X) :=
    consecutiveWords w (1 - (Nat.card X : ℤ) ^ l) (1 + (8 + 1 : ℕ) * (Nat.card X : ℤ) ^ l)
  have hM_int_pos : (0 : ℤ) < (Nat.card X : ℤ) ^ l := by exact_mod_cast hM_pos
  refine ⟨F, F', finite_consecutiveWords _ _ _, finite_consecutiveWords _ _ _,
    nonempty_consecutiveWords w (by push_cast; omega),
    consecutiveWords_mono w (by omega) (by push_cast; omega), ?_⟩
  have hcardF : Nat.card F = 8 * Nat.card X ^ l := natCard_consecutiveWords_block w l 8
  have hcardF' : Nat.card F' = 10 * Nat.card X ^ l := natCard_consecutiveWords_superset w l 8
  have hesc_sum :
      ∑ i : Fin d, Nat.card {v : ℕ → X | v ∈ F ∧ (h i)⁻¹ • v ∉ F'} ≤
        8 * ∑ i : Fin d, nonTrivialCount ((h i : TreeAut X)⁻¹) l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact natCard_escape_consecutiveWords_le ((h i : TreeAut X)⁻¹) w l 8
  rw [hcardF, hcardF']
  omega

/-- Over any finite nontrivial alphabet $X$, the boundary action of `almostTrivialSubgroup X`
($G_0$) on $X^\omega = (\mathbb{N} \to X)$ is amenable. -/
theorem isAmenable_almostTrivialSubgroup {X : Type*} [Finite X] [Nontrivial X] :
    MulAction.IsAmenable (almostTrivialSubgroup X) (ℕ → X) :=
  MulAction.isAmenable_iff_not_paradoxical.mpr not_paradoxical_almostTrivialSubgroup

/-- Over a finite nontrivial alphabet $X$, any subgroup $H \le G_0$ (`almostTrivialSubgroup X`)
acts non-paradoxically on $X^\omega = (\mathbb{N} \to X)$. -/
theorem not_paradoxical_of_le_almostTrivialSubgroup {X : Type*} [Finite X] [Nontrivial X]
    {H : Subgroup (TreeAut X)} (hH : H ≤ almostTrivialSubgroup X) :
    ¬ TauCeti.Paradoxical H (Set.univ : Set (ℕ → X)) := by
  intro hP
  obtain ⟨m, n, hm, hn, A, B, g, h, hAE, hBE, hdisj, hcovA, hcovB⟩ :=
    (hasParadoxicalCover_iff_paradoxical Set.univ_nonempty).mpr hP
  refine not_paradoxical_almostTrivialSubgroup
    ((hasParadoxicalCover_iff_paradoxical Set.univ_nonempty).mp
      ⟨m, n, hm, hn, A, B,
        fun i ↦ ⟨(g i).1, hH (g i).2⟩, fun j ↦ ⟨(h j).1, hH (h j).2⟩,
        hAE, hBE, hdisj, hcovA, hcovB⟩)

/-- Over a finite nontrivial alphabet $X$, any subgroup $H \le G_0$ (`almostTrivialSubgroup X`)
acts amenably on $X^\omega = (\mathbb{N} \to X)$. -/
theorem isAmenable_of_le_almostTrivialSubgroup {X : Type*} [Finite X] [Nontrivial X]
    {H : Subgroup (TreeAut X)} (hH : H ≤ almostTrivialSubgroup X) :
    MulAction.IsAmenable H (ℕ → X) :=
  MulAction.isAmenable_iff_not_paradoxical.mpr (not_paradoxical_of_le_almostTrivialSubgroup hH)

section Fin2Boundary

open TreeAut.Fin2

/-- The First Grigorchuk group `Fin2.grigorchukGroup` acts non-paradoxically on the binary boundary
$\{0, 1\}^\omega = (\mathbb{N} \to \mathrm{Fin}\,2)$. -/
theorem not_paradoxical_grigorchukGroup :
    ¬ TauCeti.Paradoxical grigorchukGroup (Set.univ : Set (ℕ → Fin 2)) :=
  not_paradoxical_of_le_almostTrivialSubgroup grigorchukGroup_le_almostTrivialSubgroup

/-- The First Grigorchuk group `Fin2.grigorchukGroup` acts amenably on the binary boundary
$\{0, 1\}^\omega = (\mathbb{N} \to \mathrm{Fin}\,2)$. -/
theorem isAmenable_grigorchukGroup :
    MulAction.IsAmenable grigorchukGroup (ℕ → Fin 2) :=
  isAmenable_of_le_almostTrivialSubgroup grigorchukGroup_le_almostTrivialSubgroup

end Fin2Boundary

end NonParadoxicalBoundaryAction

/-! ### 5. Infinite Non-Polynomial Mealy Automaton in `almostTrivialSubgroup (Fin 4)` -/

section InfiniteNonPolynomialAutomaton

/-- Explicit infinite-state invertible Mealy automaton on state set $\mathbb{N}$ over `Fin 4`
whose positive states induce non-polynomial automorphisms in `almostTrivialSubgroup (Fin 4)`. -/
@[expose] def infNonPolyAutomaton : MealyAutomaton ℕ (Fin 4) where
  output
    | 0 => 1
    | 1 => Equiv.swap 0 1
    | _ + 2 => 1
  step
    | 0, _ => 0
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 2
    | 1, 3 => 1
    | _ + 2, 0 => 0
    | k + 2, 1 => k + 1
    | k + 2, 2 => k + 3
    | k + 2, 3 => k + 2

/-- Rooted tree automorphism $q_i \in \mathrm{Aut}(\{0, 1, 2, 3\}^*)$ induced by state $i \in
\mathbb{N}$ of `infNonPolyAutomaton`. -/
@[expose] def infNonPolyState (i : ℕ) : TreeAut (Fin 4) :=
  infNonPolyAutomaton.toTreeAut i

/-- Definitional unfolding of `infNonPolyState`. -/
theorem infNonPolyState_def (i : ℕ) :
    infNonPolyState i = infNonPolyAutomaton.toTreeAut i := rfl

/-- State $0$ of `infNonPolyAutomaton` induces the identity tree automorphism. -/
@[simp, grind =]
theorem infNonPolyState_zero : infNonPolyState 0 = 1 := by
  ext1 w
  induction w with
  | nil => simp
  | cons x u ih =>
    change infNonPolyAutomaton.toTreeAut 0 (x :: u) = x :: u
    rw [apply_cons, MealyAutomaton.firstLevelPerm_toTreeAut,
      MealyAutomaton.restrictLetter_toTreeAut]
    have hout : infNonPolyAutomaton.output 0 = 1 := rfl
    have hstep : infNonPolyAutomaton.step 0 x = 0 := rfl
    rw [hout, hstep, Equiv.Perm.one_apply, ← infNonPolyState_def, ih, one_apply]

/-- First-level permutation of `infNonPolyState 1` is `Equiv.swap 0 1`. -/
@[simp, grind =]
theorem firstLevelPerm_infNonPolyState_one :
    (infNonPolyState 1).firstLevelPerm = Equiv.swap 0 1 := by
  simp [infNonPolyState, infNonPolyAutomaton]

/-- First-level permutation of `infNonPolyState (k + 2)` is `1`. -/
@[simp, grind =]
theorem firstLevelPerm_infNonPolyState_add_two (k : ℕ) :
    (infNonPolyState (k + 2)).firstLevelPerm = 1 := by
  simp [infNonPolyState, infNonPolyAutomaton]

private theorem stepWord_infNonPolyAutomaton_replicate_one :
    ∀ k j : ℕ, infNonPolyAutomaton.stepWord (j + k + 1) (List.replicate k 1) = j + 1
  | 0, j => rfl
  | k + 1, j => by
    rw [List.replicate_succ, MealyAutomaton.stepWord_cons]
    have hstep : infNonPolyAutomaton.step (j + (k + 1) + 1) 1 = j + k + 1 := rfl
    rw [hstep]
    exact stepWord_infNonPolyAutomaton_replicate_one k j

private theorem infNonPolyState_one_ne_one : infNonPolyState 1 ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun g : TreeAut (Fin 4) ↦ g.firstLevelPerm 0) h
  simp at h0

/-- Every positive state $i \ge 1$ of `infNonPolyAutomaton` induces a non-identity tree
automorphism. -/
theorem infNonPolyState_ne_one {i : ℕ} (hi : 1 ≤ i) : infNonPolyState i ≠ 1 := by
  intro h
  let k : ℕ := i - 1
  have hi_eq : 0 + k + 1 = i := by omega
  have hsec := congrArg (fun g : TreeAut (Fin 4) ↦ g.restrict (List.replicate k 1)) h
  rw [infNonPolyState_def, MealyAutomaton.restrict_toTreeAut, ← hi_eq,
    stepWord_infNonPolyAutomaton_replicate_one, zero_add, ← infNonPolyState_def, one_restrict]
      at hsec
  exact infNonPolyState_one_ne_one hsec

/-- Distinct states $i \neq j$ in $\mathbb{N}$ induce distinct tree automorphisms
`infNonPolyState i ≠ infNonPolyState j`. -/
theorem injective_infNonPolyState : Function.Injective infNonPolyState := by
  have hlt : ∀ {i j : ℕ}, i < j → infNonPolyState i ≠ infNonPolyState j := by
    intro i j hij heq
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [infNonPolyState_zero] at heq
      exact infNonPolyState_ne_one (Nat.succ_le_of_lt hij) heq.symm
    · let k : ℕ := i - 1
      let d : ℕ := j - i - 1
      have hi_eq : 0 + k + 1 = i := by omega
      have hj_eq : (d + 1) + k + 1 = j := by omega
      have hsec := congrArg (fun g : TreeAut (Fin 4) ↦ g.restrict (List.replicate k 1)) heq
      rw [infNonPolyState_def, infNonPolyState_def, MealyAutomaton.restrict_toTreeAut,
        MealyAutomaton.restrict_toTreeAut, ← hi_eq, ← hj_eq,
        stepWord_infNonPolyAutomaton_replicate_one, stepWord_infNonPolyAutomaton_replicate_one,
        zero_add, ← infNonPolyState_def, ← infNonPolyState_def] at hsec
      have h0 := congrArg (fun g : TreeAut (Fin 4) ↦ g.firstLevelPerm 0) hsec
      rw [firstLevelPerm_infNonPolyState_one, show d + 1 + 1 = d + 2 from rfl,
        firstLevelPerm_infNonPolyState_add_two] at h0
      simp at h0
  intro i j heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (hlt hij)
  · rfl
  · exact absurd heq.symm (hlt hji)

private theorem step_infNonPolyAutomaton_two {q : ℕ} (hq : 1 ≤ q) :
    infNonPolyAutomaton.step q 2 = q + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  cases k <;> rfl

private theorem stepWord_infNonPolyAutomaton_replicate_two {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    infNonPolyAutomaton.stepWord i (List.replicate n 2) = i + n := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, MealyAutomaton.stepWord_cons, step_infNonPolyAutomaton_two hi,
      ih (by omega)]
    omega

/-- For every state $i \ge 1$, the set of vertex sections $\{(q_i)|_v \mid v \in \{0, 1, 2, 3\}^*\}$
is infinite; hence `infNonPolyState i` cannot be realized by any finite-state Mealy automaton. -/
theorem infinite_range_restrict_infNonPolyState {i : ℕ} (hi : 1 ≤ i) :
    (Set.range fun v : List (Fin 4) ↦ (infNonPolyState i).restrict v).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ infNonPolyState (i + n)) :=
    injective_infNonPolyState.comp (add_right_injective i)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨List.replicate n 2, ?_⟩
  dsimp only
  rw [infNonPolyState_def, MealyAutomaton.restrict_toTreeAut,
    stepWord_infNonPolyAutomaton_replicate_two hi n, ← infNonPolyState_def]

private theorem stepWord_infNonPolyAutomaton_pos_of_two_or_three {i : ℕ} (hi : 1 ≤ i)
    {v : List (Fin 4)} (hv : ∀ x ∈ v, x = 2 ∨ x = 3) :
    1 ≤ infNonPolyAutomaton.stepWord i v := by
  induction v generalizing i with
  | nil => simpa using hi
  | cons x u ih =>
    rw [MealyAutomaton.stepWord_cons]
    have hx := hv x List.mem_cons_self
    have hu : ∀ y ∈ u, y = 2 ∨ y = 3 := fun y hy ↦ hv y (List.mem_cons_of_mem x hy)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rcases hx with rfl | rfl
    · cases k <;> exact ih (by dsimp [infNonPolyAutomaton]; omega) hu
    · cases k <;> exact ih (by dsimp [infNonPolyAutomaton]; omega) hu

private def twoThreeEmbed : Fin 2 → Fin 4
  | 0 => 2
  | 1 => 3

private theorem twoThreeEmbed_injective : Function.Injective twoThreeEmbed := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [twoThreeEmbed] at h ⊢

/-- For every state $i \ge 1$ and level $l \in \mathbb{N}$, every word in $\{2, 3\}^l$ moves
`infNonPolyState i` to a nontrivial section, giving $2^l \le NS(q_i, l)$. -/
theorem two_pow_le_nonTrivialCount_infNonPolyState {i : ℕ} (hi : 1 ≤ i) (l : ℕ) :
    2 ^ l ≤ nonTrivialCount (infNonPolyState i) l := by
  let emb : List.Vector (Fin 2) l → nonTrivialSectionSet (infNonPolyState i) l :=
    fun u ↦ ⟨u.map twoThreeEmbed, by
      rw [mem_nonTrivialSectionSet_iff, infNonPolyState_def, MealyAutomaton.restrict_toTreeAut,
        ← infNonPolyState_def]
      refine infNonPolyState_ne_one (stepWord_infNonPolyAutomaton_pos_of_two_or_three hi ?_)
      rw [List.Vector.toList_map]
      intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      fin_cases b <;> simp [twoThreeEmbed]⟩
  have hemb_inj : Function.Injective emb := fun u₁ u₂ h ↦ by
    have hlist := congrArg (fun z : nonTrivialSectionSet (infNonPolyState i) l ↦ z.1.toList) h
    simp only [emb, List.Vector.toList_map] at hlist
    exact List.Vector.eq _ _ (List.map_injective_iff.mpr twoThreeEmbed_injective hlist)
  have hcard : Nat.card (List.Vector (Fin 2) l) = 2 ^ l := by
    rw [natCard_vector, Nat.card_fin]
  rw [← hcard, nonTrivialCount_def]
  exact Nat.card_le_card_of_injective emb hemb_inj

private theorem step_infNonPolyAutomaton_zero_letter (q : ℕ) :
    infNonPolyAutomaton.step q 0 = 0 := by
  rcases q with _ | _ | _ <;> rfl

private theorem stepWord_infNonPolyAutomaton_zero_state (v : List (Fin 4)) :
    infNonPolyAutomaton.stepWord 0 v = 0 := by
  induction v with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem stepWord_infNonPolyAutomaton_eq_zero_of_mem_zero (q : ℕ) {v : List (Fin 4)}
    (hv : (0 : Fin 4) ∈ v) : infNonPolyAutomaton.stepWord q v = 0 := by
  induction v generalizing q with
  | nil => simp at hv
  | cons x u ih =>
    rw [List.mem_cons] at hv
    rw [MealyAutomaton.stepWord_cons]
    rcases hv with rfl | hu
    · rw [step_infNonPolyAutomaton_zero_letter]
      exact stepWord_infNonPolyAutomaton_zero_state u
    · exact ih (infNonPolyAutomaton.step q x) hu

/-- For every state $i \in \mathbb{N}$ and level $l \in \mathbb{N}$, every word containing $0$
moves `infNonPolyState i` to the trivial section, giving $NS(q_i, l) \le 3^l$. -/
theorem nonTrivialCount_infNonPolyState_le_three_pow (i l : ℕ) :
    nonTrivialCount (infNonPolyState i) l ≤ 3 ^ l := by
  let proj : Fin 4 → Fin 3 := fun x ↦ ⟨x.val - 1, by omega⟩
  let f : nonTrivialSectionSet (infNonPolyState i) l → List.Vector (Fin 3) l :=
    fun w ↦ w.1.map proj
  have hno_zero : ∀ (w : nonTrivialSectionSet (infNonPolyState i) l) (x : Fin 4),
      x ∈ w.1.toList → x ≠ 0 := by
    rintro ⟨w, hw⟩ x hx rfl
    rw [mem_nonTrivialSectionSet_iff, infNonPolyState_def, MealyAutomaton.restrict_toTreeAut,
      stepWord_infNonPolyAutomaton_eq_zero_of_mem_zero i hx, ← infNonPolyState_def,
      infNonPolyState_zero] at hw
    exact hw rfl
  have hlist_inj : ∀ {u₁ u₂ : List (Fin 4)},
      (∀ x ∈ u₁, x ≠ 0) → (∀ x ∈ u₂, x ≠ 0) →
      List.map proj u₁ = List.map proj u₂ → u₁ = u₂ := by
    intro u₁
    induction u₁ with
    | nil =>
      intro u₂ _ _ h
      cases u₂ <;> simp at h ⊢
    | cons x₁ t₁ ih =>
      intro u₂ h₁ h₂ h
      rcases u₂ with _ | ⟨x₂, t₂⟩
      · simp at h
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      have hx₁ : x₁.val ≠ 0 := fun h0 ↦ h₁ x₁ List.mem_cons_self (Fin.ext h0)
      have hx₂ : x₂.val ≠ 0 := fun h0 ↦ h₂ x₂ List.mem_cons_self (Fin.ext h0)
      have hp := congrArg Fin.val h.1
      dsimp only [proj] at hp
      refine ⟨Fin.ext (by omega), ih (fun y hy ↦ h₁ y (List.mem_cons_of_mem x₁ hy))
        (fun y hy ↦ h₂ y (List.mem_cons_of_mem x₂ hy)) h.2⟩
  have hf_inj : Function.Injective f := fun w₁ w₂ hw ↦ by
    apply Subtype.ext
    apply List.Vector.eq
    have hmap : List.map proj w₁.1.toList = List.map proj w₂.1.toList := by
      simpa [f, List.Vector.toList_map] using congrArg List.Vector.toList hw
    exact hlist_inj (hno_zero w₁) (hno_zero w₂) hmap
  have hcard3 : Nat.card (List.Vector (Fin 3) l) = 3 ^ l := by
    rw [natCard_vector, Nat.card_fin]
  rw [← hcard3, nonTrivialCount_def]
  exact Nat.card_le_card_of_injective f hf_inj

/-- For every state $i \ge 1$, `infNonPolyState i` does not have polynomial activity. -/
theorem not_hasPolynomialActivity_infNonPolyState {i : ℕ} (hi : 1 ≤ i) :
    ¬ HasPolynomialActivity (infNonPolyState i) := by
  rintro ⟨C, d, hCd⟩
  have ho : (fun l : ℕ ↦ (C : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d) =o[Filter.atTop]
      (fun l : ℕ ↦ (2 : ℝ) ^ l) :=
    poly_shift_isLittleO_const_pow C d (by norm_num : (1 : ℝ) < 2)
  have hself : (fun l : ℕ ↦ (2 : ℝ) ^ l) =o[Filter.atTop] (fun l : ℕ ↦ (2 : ℝ) ^ l) := by
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun l ↦ ?_)).trans_isLittleO ho
    have hle : 2 ^ l ≤ C * (l + 1) ^ d :=
      (two_pow_le_nonTrivialCount_infNonPolyState hi l).trans (hCd l)
    have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
    have hpos2 : (0 : ℝ) ≤ (C : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d := by positivity
    rw [one_mul, Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2]
    exact_mod_cast hle
  obtain ⟨l, hl⟩ := (hself.def (by norm_num : (0 : ℝ) < 1 / 2)).exists
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  rw [Real.norm_of_nonneg hpow_pos.le] at hl
  linarith

/-- Every state $i \in \mathbb{N}$ of `infNonPolyAutomaton` belongs to
`almostTrivialSubgroup (Fin 4)`. -/
theorem infNonPolyState_mem_almostTrivialSubgroup (i : ℕ) :
    infNonPolyState i ∈ almostTrivialSubgroup (Fin 4) := by
  rw [mem_almostTrivialSubgroup_iff, isAlmostTrivial_iff, Nat.card_fin]
  have ho : (fun l : ℕ ↦ (3 : ℝ) ^ l) =o[Filter.atTop] (fun l : ℕ ↦ (4 : ℝ) ^ l) :=
    isLittleO_pow_pow_of_lt_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun l ↦ ?_)).trans_isLittleO ho
  have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ l := by positivity
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos]
  exact_mod_cast nonTrivialCount_infNonPolyState_le_three_pow i l

/-- The entire automaton group generated by `infNonPolyAutomaton` is contained in
`almostTrivialSubgroup (Fin 4)`. -/
theorem infNonPolyAutomaton_automatonGroup_le_almostTrivialSubgroup :
    infNonPolyAutomaton.automatonGroup ≤ almostTrivialSubgroup (Fin 4) := by
  rw [MealyAutomaton.automatonGroup_def, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact infNonPolyState_mem_almostTrivialSubgroup i

/-- The automaton group generated by `infNonPolyAutomaton` acts non-paradoxically on
$\{0, 1, 2, 3\}^\omega = (\mathbb{N} \to \mathrm{Fin}\,4)$. -/
theorem not_paradoxical_infNonPolyAutomaton_automatonGroup :
    ¬ TauCeti.Paradoxical infNonPolyAutomaton.automatonGroup (Set.univ : Set (ℕ → Fin 4)) :=
  not_paradoxical_of_le_almostTrivialSubgroup
    infNonPolyAutomaton_automatonGroup_le_almostTrivialSubgroup

end InfiniteNonPolynomialAutomaton

end Papers.arxiv_1811_10059

end
