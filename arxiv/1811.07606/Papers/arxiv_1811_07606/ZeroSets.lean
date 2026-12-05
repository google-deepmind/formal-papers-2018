module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Deb Ray, Atanu Mondal, "On Rings of
   Baire one functions", arXiv:1811.07606, https://arxiv.org/abs/1811.07606, DOI:
   https://doi.org/10.4995/agt.2019.10776. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_1811_07606.BaireOneRing

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Irrational

/-!
# Zero Sets and Complete Separation in $B_1(X)$

This module formalizes Section 4 ("Zero sets in $B_1(X)$", lines 179–260) of A. Deb Ray and Atanu
Mondal, *On Rings of Baire one functions* (`arXiv:1811.07606`), under standard Lean axioms.

Given any topological space `X`, we define the families $Z(B_1(X))$, $\mathrm{coz}(B_1(X))$, and
$Z(B_1^*(X))$ of zero sets, cozero sets, and bounded-function zero sets of `BaireOneMap X`, prove
their finite lattice and algebraic zero-set identities, formalize the four families of examples
(continuous zero sets and clopen sets, nonnegative/nonpositive loci, closed sublevel/superlevel
sets, and strict open-interval preimage cozero sets), establish $Z(B_1(X)) = Z(B_1^*(X))$, prove
that zero sets in $B_1(X)$ are $G_\delta$ and cozero sets are $F_\sigma$
(`Descriptive.IsBoldfaceSigma0 2`), show on `ℝ` via $\mathbb{Q}$ that $Z(B_1(\mathbb{R}))$ is not
closed under countable unions, establish uniform-bound clamping of continuous approximants and
pointwise $M$-test series closure in $B_1(X)$ to prove countable-intersection closure of
$Z(B_1(X))$, and develop complete separation by $B_1(X)$ (`AreBaireOneCompletelySeparated`),
including its unbounded-witness and $\{0, 1\}$-valued characterizations, one-sidedness under
topological closure on $[0, 1]$, and characterization via disjoint zero sets in $Z(B_1(X))$.

## Main declarations

- `Papers.arxiv_1811_07606.BaireOneMap.zeroSets`,
  `Papers.arxiv_1811_07606.BaireOneMap.cozeroSet`,
  `Papers.arxiv_1811_07606.BaireOneMap.cozeroSets`,
  `Papers.arxiv_1811_07606.BaireOneMap.boundedZeroSets`: families of zero sets, cozero sets, and
  bounded Baire-one zero sets on `X`, together with algebraic zero-set identities (`zeroSet_zero`,
  `zeroSet_one`, `zeroSet_mul`, `zeroSet_sq_add_sq`, `zeroSet_abs_add_abs`, `zeroSet_abs`,
  `zeroSet_neg`, `zeroSet_pow`, `union_mem_zeroSets`, `inter_mem_zeroSets`).
- `Papers.arxiv_1811_07606.BaireOneMap.continuousMap_zeroSet_eq`,
  `Papers.arxiv_1811_07606.BaireOneMap.zeroSets_continuous_subset`,
  `Papers.arxiv_1811_07606.BaireOneMap.isClopen_mem_zeroSets`,
  `Papers.arxiv_1811_07606.BaireOneMap.setOf_nonneg_eq_zeroSet_sub_abs`,
  `Papers.arxiv_1811_07606.BaireOneMap.setOf_nonpos_eq_zeroSet_add_abs`,
  `Papers.arxiv_1811_07606.BaireOneMap.setOf_le_mem_zeroSets`,
  `Papers.arxiv_1811_07606.BaireOneMap.setOf_ge_mem_zeroSets`,
  `Papers.arxiv_1811_07606.BaireOneMap.setOf_lt_mem_cozeroSets`,
  `Papers.arxiv_1811_07606.BaireOneMap.setOf_gt_mem_cozeroSets`: canonical zero-set and
  cozero-set families in $B_1(X)$.
- `Papers.arxiv_1811_07606.BaireOneMap.id_inf_one_not_mem_boundedSubring_real`,
  `Papers.arxiv_1811_07606.BaireOneMap.abs_inf_one_mem_boundedSubring`,
  `Papers.arxiv_1811_07606.BaireOneMap.zeroSet_abs_inf_one`,
  `Papers.arxiv_1811_07606.BaireOneMap.exists_mem_boundedSubring_zeroSet_eq`,
  `Papers.arxiv_1811_07606.BaireOneMap.zeroSets_eq_boundedZeroSets`: bounded-witness comparison
  and equality $Z(B_1(X)) = Z(B_1^*(X))$.
- `Papers.arxiv_1811_07606.BaireOneMap.isGδ_zeroSet`,
  `Papers.arxiv_1811_07606.BaireOneMap.isBoldfaceSigma0_two_cozeroSet`,
  `Papers.arxiv_1811_07606.BaireOneMap.singleton_mem_zeroSets_real`,
  `Papers.arxiv_1811_07606.BaireOneMap.rat_range_not_mem_zeroSets_real`,
  `Papers.arxiv_1811_07606.BaireOneMap.exists_iUnion_mem_zeroSets_not_mem_zeroSets_real`:
  $G_\delta$ / $F_\sigma$ regularity and failure of countable-union closure on $\mathbb{R}$.
- `Papers.arxiv_1811_07606.exists_continuous_abs_le_tendsto`,
  `Papers.arxiv_1811_07606.BaireOneMap.exists_continuousMap_abs_le_tendsto`,
  `Papers.arxiv_1811_07606.summable_apply_of_abs_le`,
  `Papers.arxiv_1811_07606.isBaireClassOne_tsum_of_abs_le`,
  `Papers.arxiv_1811_07606.BaireOneMap.tsumOfBound`,
  `Papers.arxiv_1811_07606.BaireOneMap.iInter_mem_zeroSets`: uniform-bound continuous
  approximation, Weierstrass $M$-test series in $B_1(X)$, and countable-intersection closure of
  $Z(B_1(X))$.
- `Papers.arxiv_1811_07606.AreBaireOneCompletelySeparated`,
  `Papers.arxiv_1811_07606.areBaireOneCompletelySeparated_iff_exists_le_ge`,
  `Papers.arxiv_1811_07606.areBaireOneCompletelySeparated_iff_exists_zero_one`,
  `Papers.arxiv_1811_07606.AreBaireOneCompletelySeparated.of_closure`,
  `Papers.arxiv_1811_07606.areBaireOneCompletelySeparated_Ico_singleton_one`,
  `Papers.arxiv_1811_07606.not_areBaireOneCompletelySeparated_closure_Ico_singleton_one`,
  `Papers.arxiv_1811_07606.areBaireOneCompletelySeparated_iff_exists_disjoint_zeroSets`:
  complete separation by $B_1(X)$, $[0, 1)$ vs $\{1\}$ closure counterexample, and disjoint
  zero-set characterization.

## Source correspondence

- `main.tex`, Section 4 ("Zero sets in $B_1(X)$", lines 179–260):
  - Lines 180–182: `BaireOneMap.zeroSets`, `BaireOneMap.cozeroSet`, `BaireOneMap.cozeroSets`,
    `BaireOneMap.boundedZeroSets`, `BaireOneMap.zeroSet_zero`, `BaireOneMap.zeroSet_one`,
    `BaireOneMap.zeroSet_mul`, `BaireOneMap.zeroSet_sq_add_sq`, `BaireOneMap.zeroSet_abs_add_abs`,
    `BaireOneMap.zeroSet_abs`, `BaireOneMap.zeroSet_neg`, `BaireOneMap.zeroSet_pow`,
    `BaireOneMap.union_mem_zeroSets`, `BaireOneMap.inter_mem_zeroSets`.
  - Lines 183–189 (four example families): `BaireOneMap.continuousMap_zeroSet_eq`,
    `BaireOneMap.zeroSets_continuous_subset`, `BaireOneMap.isClopen_mem_zeroSets`,
    `BaireOneMap.setOf_nonneg_eq_zeroSet_sub_abs`, `BaireOneMap.setOf_nonpos_eq_zeroSet_add_abs`,
    `BaireOneMap.setOf_le_mem_zeroSets`, `BaireOneMap.setOf_ge_mem_zeroSets`,
    `BaireOneMap.setOf_lt_mem_cozeroSets`, `BaireOneMap.setOf_gt_mem_cozeroSets`.
  - Line 190 ($Z(B_1(X)) = Z(B_1^*(X))$): `BaireOneMap.id_inf_one_not_mem_boundedSubring_real`,
    `BaireOneMap.abs_inf_one_mem_boundedSubring`, `BaireOneMap.zeroSet_abs_inf_one`,
    `BaireOneMap.exists_mem_boundedSubring_zeroSet_eq`, `BaireOneMap.zeroSets_eq_boundedZeroSets`.
  - Lines 191–200 (Theorem 4.1 , Corollary 4.2, and $\mathbb{Q}$ observation):
    `BaireOneMap.isGδ_zeroSet`, `BaireOneMap.isGδ_of_mem_zeroSets`,
    `BaireOneMap.isBoldfaceSigma0_two_cozeroSet`,
    `BaireOneMap.isBoldfaceSigma0_two_of_mem_cozeroSets`,
    `BaireOneMap.exists_isClosed_iUnion_of_mem_cozeroSets`,
    `BaireOneMap.singleton_mem_zeroSets_real`, `BaireOneMap.rat_range_eq_iUnion_singleton`,
    `BaireOneMap.rat_range_not_mem_zeroSets_real`,
    `BaireOneMap.exists_iUnion_mem_zeroSets_not_mem_zeroSets_real`.
  - Lines 202–216 (Lemma 4.3 ): `exists_continuous_abs_le_tendsto`,
    `BaireOneMap.exists_continuousMap_abs_le_tendsto`.
  - Lines 217–230 (Lemma 4.4 ): `summable_apply_of_abs_le`,
    `isBaireClassOne_tsum_of_abs_le`, `BaireOneMap.tsumOfBound`,
    `BaireOneMap.tsumOfBound_mem_boundedSubring` (proved without requiring strict positivity
    `0 < M k`).
  - Lines 231–237 (Theorem 4.5 ): `BaireOneMap.iInter_mem_zeroSets`.
  - Lines 238–253 (Definition 4.6, equivalences, closure remark, and Example 4.7):
    `AreBaireOneCompletelySeparated`, `areBaireOneCompletelySeparated_iff_exists_le_ge`,
    `areBaireOneCompletelySeparated_iff_exists_zero_one`,
    `AreBaireOneCompletelySeparated.of_closure`,
    `areBaireOneCompletelySeparated_Ico_singleton_one`,
    `not_areBaireOneCompletelySeparated_closure_Ico_singleton_one`.
  - Lines 254–260 (Theorem 4.8 ):
    `areBaireOneCompletelySeparated_iff_exists_disjoint_zeroSets`.

## Formalization Notes

- In Section 4 (`main.tex`, line 190, `arXiv:1811.07606`), to show that every $f \in B_1(X)$ shares
  its zero set with an element of $B_1^*(X)$, the text writes $g = f \wedge \mathbf{1}$. When $f$
  is unbounded below on $X$, $f \wedge \mathbf{1}$ is bounded above by $1$ rather than bounded on
  $X$, as witnessed for the identity map on $\mathbb{R}$ by
  `BaireOneMap.id_inf_one_not_mem_boundedSubring_real`. Replacing $f \wedge \mathbf{1}$ with
  $|f| \wedge \mathbf{1}$ (`BaireOneMap.abs_inf_one_mem_boundedSubring`,
  `BaireOneMap.zeroSet_abs_inf_one`) provides a bounded Baire class one witness on every
  topological space `X`, preserving `BaireOneMap.exists_mem_boundedSubring_zeroSet_eq` and the
  family equality `BaireOneMap.zeroSets_eq_boundedZeroSets`.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_1811_07606

namespace BaireOneMap

/-! ### Zero Sets, Cozero Sets, and Algebraic Identities in $B_1(X)$ -/

section ZeroAndCozeroSets

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The family $Z(B_1(X)) = \{Z(f) \mid f \in B_1(X)\}$ of zero sets of real-valued Baire class one
functions on `X`. -/
def zeroSets : Set (Set X) := Set.range (zeroSet (X := X))

variable (X) in
/-- Unfolds `BaireOneMap.zeroSets` as `Set.range BaireOneMap.zeroSet`. -/
theorem zeroSets_def : zeroSets X = Set.range (zeroSet (X := X)) := rfl

/-- Membership characterization for `BaireOneMap.zeroSets`. -/
@[grind =]
theorem mem_zeroSets_iff {Z : Set X} : Z ∈ zeroSets X ↔ ∃ f : BaireOneMap X, f.zeroSet = Z :=
  Iff.rfl

/-- Every `f.zeroSet` belongs to `BaireOneMap.zeroSets X`. -/
theorem zeroSet_mem_zeroSets (f : BaireOneMap X) : f.zeroSet ∈ zeroSets X := ⟨f, rfl⟩

/-- The cozero set $\mathrm{coz}(f) = X \setminus Z(f) = \{x \in X : f(x) \neq 0\}$ of
`f : BaireOneMap X`. -/
def cozeroSet (f : BaireOneMap X) : Set X := (f.zeroSet)ᶜ

/-- Unfolds `BaireOneMap.cozeroSet` as the complement of `f.zeroSet`. -/
theorem cozeroSet_def (f : BaireOneMap X) : f.cozeroSet = (f.zeroSet)ᶜ := rfl

/-- Pointwise membership characterization for `BaireOneMap.cozeroSet`. -/
@[simp, grind =]
theorem mem_cozeroSet_iff {f : BaireOneMap X} {x : X} : x ∈ f.cozeroSet ↔ f x ≠ 0 := Iff.rfl

/-- The complement of `f.cozeroSet` recovers `f.zeroSet`. -/
theorem compl_cozeroSet (f : BaireOneMap X) : (f.cozeroSet)ᶜ = f.zeroSet := compl_compl f.zeroSet

variable (X) in
/-- The family of cozero sets in $B_1(X)$, consisting of complements of zero sets in
`BaireOneMap.zeroSets X`. -/
def cozeroSets : Set (Set X) := {U : Set X | Uᶜ ∈ zeroSets X}

variable (X) in
/-- Unfolds `BaireOneMap.cozeroSets`. -/
theorem cozeroSets_def : cozeroSets X = {U : Set X | Uᶜ ∈ zeroSets X} := rfl

/-- Membership characterization for `BaireOneMap.cozeroSets`. -/
@[grind =]
theorem mem_cozeroSets_iff {U : Set X} : U ∈ cozeroSets X ↔ Uᶜ ∈ zeroSets X := Iff.rfl

/-- Every `f.cozeroSet` belongs to `BaireOneMap.cozeroSets X`. -/
theorem cozeroSet_mem_cozeroSets (f : BaireOneMap X) : f.cozeroSet ∈ cozeroSets X := by
  rw [mem_cozeroSets_iff, compl_cozeroSet]
  exact f.zeroSet_mem_zeroSets

/-- Characterization of `BaireOneMap.cozeroSets X` as the range of `BaireOneMap.cozeroSet`. -/
theorem mem_cozeroSets_iff_exists_cozeroSet {U : Set X} :
    U ∈ cozeroSets X ↔ ∃ f : BaireOneMap X, f.cozeroSet = U := by
  rw [mem_cozeroSets_iff, mem_zeroSets_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩⟩
  · rw [cozeroSet_def, hf, compl_compl]
  · rw [← hf, compl_cozeroSet]

variable (X) in
/-- The family `BaireOneMap.cozeroSets X` coincides with `Set.range BaireOneMap.cozeroSet`. -/
theorem cozeroSets_eq_range_cozeroSet : cozeroSets X = Set.range (cozeroSet (X := X)) :=
  Set.ext fun _ ↦ mem_cozeroSets_iff_exists_cozeroSet

variable (X) in
/-- The family $Z(B_1^*(X)) = \{Z(f) \mid f \in B_1^*(X)\}$ of zero sets of bounded real-valued
Baire class one functions on `X`. -/
def boundedZeroSets : Set (Set X) := {Z : Set X | ∃ f ∈ boundedSubring X, f.zeroSet = Z}

variable (X) in
/-- Unfolds `BaireOneMap.boundedZeroSets`. -/
theorem boundedZeroSets_def :
    boundedZeroSets X = {Z : Set X | ∃ f ∈ boundedSubring X, f.zeroSet = Z} := rfl

/-- Membership characterization for `BaireOneMap.boundedZeroSets`. -/
@[grind =]
theorem mem_boundedZeroSets_iff {Z : Set X} :
    Z ∈ boundedZeroSets X ↔ ∃ f ∈ boundedSubring X, f.zeroSet = Z := Iff.rfl

/-- The zero set of `0 : BaireOneMap X` is the entire space `Set.univ`. -/
@[simp]
theorem zeroSet_zero : (0 : BaireOneMap X).zeroSet = Set.univ := by
  ext x; simp

/-- The entire space `Set.univ` is a zero set in $B_1(X)$. -/
theorem univ_mem_zeroSets : (Set.univ : Set X) ∈ zeroSets X := ⟨0, zeroSet_zero⟩

/-- The zero set of `1 : BaireOneMap X` is empty. -/
@[simp]
theorem zeroSet_one : (1 : BaireOneMap X).zeroSet = ∅ := by
  ext x; simp

/-- The zero set of any nonzero constant in `BaireOneMap X` is empty. -/
theorem zeroSet_const_of_ne_zero {c : ℝ} (hc : c ≠ 0) : (const X c).zeroSet = ∅ := by
  ext x; simp [hc]

/-- The empty set `∅` is a zero set in $B_1(X)$. -/
theorem empty_mem_zeroSets : (∅ : Set X) ∈ zeroSets X := ⟨1, zeroSet_one⟩

/-- The zero set of a product in $B_1(X)$ is the union of the zero sets:
$Z(f \cdot g) = Z(f) \cup Z(g)$. -/
@[simp]
theorem zeroSet_mul (f g : BaireOneMap X) : (f * g).zeroSet = f.zeroSet ∪ g.zeroSet := by
  ext x; simp [mul_eq_zero]

/-- The family `BaireOneMap.zeroSets X` is closed under binary unions. -/
theorem union_mem_zeroSets {A B : Set X} (hA : A ∈ zeroSets X) (hB : B ∈ zeroSets X) :
    A ∪ B ∈ zeroSets X := by
  rcases hA with ⟨f, rfl⟩
  rcases hB with ⟨g, rfl⟩
  exact ⟨f * g, zeroSet_mul f g⟩

/-- The zero set of a sum of squares in $B_1(X)$ is the intersection of the zero sets:
$Z(f^2 + g^2) = Z(f) \cap Z(g)$. -/
theorem zeroSet_sq_add_sq (f g : BaireOneMap X) :
    (f ^ 2 + g ^ 2).zeroSet = f.zeroSet ∩ g.zeroSet := by
  ext x
  simp only [mem_zeroSet_iff, add_apply, pow_apply, mem_inter_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  have hf2 : f x ^ 2 = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
  have hg2 : g x ^ 2 = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
  exact ⟨sq_eq_zero_iff.mp hf2, sq_eq_zero_iff.mp hg2⟩

/-- The zero set of a sum of moduli in $B_1(X)$ is the intersection of the zero sets:
$Z(|f| + |g|) = Z(f) \cap Z(g)$. -/
theorem zeroSet_abs_add_abs (f g : BaireOneMap X) :
    (|f| + |g|).zeroSet = f.zeroSet ∩ g.zeroSet := by
  ext x
  simp only [mem_zeroSet_iff, add_apply, abs_apply, mem_inter_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  have hfa : |f x| = 0 := by linarith [abs_nonneg (f x), abs_nonneg (g x)]
  have hga : |g x| = 0 := by linarith [abs_nonneg (f x), abs_nonneg (g x)]
  exact ⟨abs_eq_zero.mp hfa, abs_eq_zero.mp hga⟩

/-- The family `BaireOneMap.zeroSets X` is closed under binary intersections. -/
theorem inter_mem_zeroSets {A B : Set X} (hA : A ∈ zeroSets X) (hB : B ∈ zeroSets X) :
    A ∩ B ∈ zeroSets X := by
  rcases hA with ⟨f, rfl⟩
  rcases hB with ⟨g, rfl⟩
  exact ⟨|f| + |g|, zeroSet_abs_add_abs f g⟩

/-- Taking pointwise modulus preserves the zero set: $Z(|f|) = Z(f)$. -/
@[simp]
theorem zeroSet_abs (f : BaireOneMap X) : |f|.zeroSet = f.zeroSet := by
  ext x; simp

/-- Pointwise negation preserves the zero set: $Z(-f) = Z(f)$. -/
@[simp]
theorem zeroSet_neg (f : BaireOneMap X) : (-f).zeroSet = f.zeroSet := by
  ext x; simp

/-- Every nonzero natural power preserves the zero set: $Z(f^n) = Z(f)$ for `n ≠ 0`. -/
theorem zeroSet_pow (f : BaireOneMap X) {n : ℕ} (hn : n ≠ 0) : (f ^ n).zeroSet = f.zeroSet := by
  ext x; simp [pow_eq_zero_iff hn]

/-- Cozero set of `0 : BaireOneMap X` is empty. -/
@[simp]
theorem cozeroSet_zero : (0 : BaireOneMap X).cozeroSet = ∅ := by
  ext x; simp

/-- Cozero set of `1 : BaireOneMap X` is `Set.univ`. -/
@[simp]
theorem cozeroSet_one : (1 : BaireOneMap X).cozeroSet = Set.univ := by
  ext x; simp

/-- Cozero set of a product is the intersection of the cozero sets. -/
@[simp]
theorem cozeroSet_mul (f g : BaireOneMap X) : (f * g).cozeroSet = f.cozeroSet ∩ g.cozeroSet := by
  rw [cozeroSet_def, zeroSet_mul, compl_union, ← cozeroSet_def, ← cozeroSet_def]

/-- The family `BaireOneMap.cozeroSets X` is closed under binary intersections. -/
theorem inter_mem_cozeroSets {U V : Set X} (hU : U ∈ cozeroSets X) (hV : V ∈ cozeroSets X) :
    U ∩ V ∈ cozeroSets X := by
  rw [mem_cozeroSets_iff, compl_inter]
  exact union_mem_zeroSets hU hV

/-- The family `BaireOneMap.cozeroSets X` is closed under binary unions. -/
theorem union_mem_cozeroSets {U V : Set X} (hU : U ∈ cozeroSets X) (hV : V ∈ cozeroSets X) :
    U ∪ V ∈ cozeroSets X := by
  rw [mem_cozeroSets_iff, compl_union]
  exact inter_mem_zeroSets hU hV

end ZeroAndCozeroSets

/-! ### Canonical Families of Zero and Cozero Sets in $B_1(X)$ -/

section Examples

variable {X : Type*} [TopologicalSpace X]

/-- Embedding `f : C(X, ℝ)` into `BaireOneMap X` preserves its zero set. -/
theorem continuousMap_zeroSet_eq (f : C(X, ℝ)) : (ofContinuousMap f).zeroSet = f.zeroSet := rfl

/-- Every continuous zero set `f.zeroSet` (`f : C(X, ℝ)`) belongs to `BaireOneMap.zeroSets X`. -/
theorem continuousMap_zeroSet_mem_zeroSets (f : C(X, ℝ)) : f.zeroSet ∈ zeroSets X :=
  ⟨ofContinuousMap f, continuousMap_zeroSet_eq f⟩

variable (X) in
/-- Every zero set of a continuous real-valued function on `X` is a zero set in $B_1(X)$:
$\mathcal{Z}(X) \subseteq Z(B_1(X))$. -/
theorem zeroSets_continuous_subset : TopologicalSpace.zeroSets X ⊆ zeroSets X := by
  rintro Z ⟨f, rfl⟩
  exact continuousMap_zeroSet_mem_zeroSets f

/-- Every clopen subset `K` of `X` is the zero set of a continuous function in `C(X, ℝ)`. -/
theorem isClopen_mem_zeroSets_continuous {K : Set X} (hK : IsClopen K) :
    K ∈ TopologicalSpace.zeroSets X := by
  refine ⟨⟨Kᶜ.indicator (fun _ : X ↦ (1 : ℝ)), hK.compl.continuous_indicator continuous_const⟩, ?_⟩
  ext x
  simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.coe_mk, indicator_apply_eq_zero,
    mem_compl_iff, Classical.not_not, one_ne_zero, imp_false]

/-- Every clopen subset `K` of `X` belongs to `BaireOneMap.zeroSets X`, since it is the zero set of
a continuous real-valued function on `X`. -/
theorem isClopen_mem_zeroSets {K : Set X} (hK : IsClopen K) : K ∈ zeroSets X :=
  zeroSets_continuous_subset X (isClopen_mem_zeroSets_continuous hK)

/-- Every clopen subset `K` of `X` also belongs to `BaireOneMap.cozeroSets X`. -/
theorem isClopen_mem_cozeroSets {K : Set X} (hK : IsClopen K) : K ∈ cozeroSets X :=
  isClopen_mem_zeroSets hK.compl

/-- For any `f : BaireOneMap X`, the nonnegative locus `{x : X | 0 ≤ f x}` is the zero set of
`f - |f|`. -/
theorem setOf_nonneg_eq_zeroSet_sub_abs (f : BaireOneMap X) :
    {x : X | 0 ≤ f x} = (f - |f|).zeroSet := by
  ext x
  simp only [mem_ofPred_eq, mem_zeroSet_iff, sub_apply, abs_apply, sub_eq_zero]
  exact ⟨fun h ↦ (abs_of_nonneg h).symm, fun h ↦ h ▸ abs_nonneg (f x)⟩

/-- For any `f : BaireOneMap X`, `{x : X | 0 ≤ f x}` belongs to `BaireOneMap.zeroSets X`. -/
theorem setOf_nonneg_mem_zeroSets (f : BaireOneMap X) : {x : X | 0 ≤ f x} ∈ zeroSets X :=
  ⟨f - |f|, (setOf_nonneg_eq_zeroSet_sub_abs f).symm⟩

/-- For any `f : BaireOneMap X`, the nonpositive locus `{x : X | f x ≤ 0}` is the zero set of
`f + |f|`. -/
theorem setOf_nonpos_eq_zeroSet_add_abs (f : BaireOneMap X) :
    {x : X | f x ≤ 0} = (f + |f|).zeroSet := by
  ext x
  simp only [mem_ofPred_eq, mem_zeroSet_iff, add_apply, abs_apply]
  refine ⟨fun h ↦ by rw [abs_of_nonpos h, add_neg_cancel], fun h ↦ ?_⟩
  linarith [abs_nonneg (f x)]

/-- For any `f : BaireOneMap X`, `{x : X | f x ≤ 0}` belongs to `BaireOneMap.zeroSets X`. -/
theorem setOf_nonpos_mem_zeroSets (f : BaireOneMap X) : {x : X | f x ≤ 0} ∈ zeroSets X :=
  ⟨f + |f|, (setOf_nonpos_eq_zeroSet_add_abs f).symm⟩

/-- Explicit zero-set representation of the closed sublevel set `{x : X | f x ≤ r}`. -/
theorem setOf_le_eq_zeroSet (f : BaireOneMap X) (r : ℝ) :
    {x : X | f x ≤ r} = ((f - const X r) + |f - const X r|).zeroSet := by
  rw [← setOf_nonpos_eq_zeroSet_add_abs]
  ext x
  simp

/-- For any `f : BaireOneMap X` and `r : ℝ`, the sublevel set `{x : X | f x ≤ r}` belongs to
`BaireOneMap.zeroSets X`. -/
theorem setOf_le_mem_zeroSets (f : BaireOneMap X) (r : ℝ) : {x : X | f x ≤ r} ∈ zeroSets X :=
  ⟨(f - const X r) + |f - const X r|, (setOf_le_eq_zeroSet f r).symm⟩

/-- Explicit zero-set representation of the closed superlevel set `{x : X | r ≤ f x}`. -/
theorem setOf_ge_eq_zeroSet (f : BaireOneMap X) (r : ℝ) :
    {x : X | r ≤ f x} = ((f - const X r) - |f - const X r|).zeroSet := by
  rw [← setOf_nonneg_eq_zeroSet_sub_abs]
  ext x
  simp [sub_nonneg]

/-- For any `f : BaireOneMap X` and `r : ℝ`, the superlevel set `{x : X | r ≤ f x}` belongs to
`BaireOneMap.zeroSets X`. -/
theorem setOf_ge_mem_zeroSets (f : BaireOneMap X) (r : ℝ) : {x : X | r ≤ f x} ∈ zeroSets X :=
  ⟨(f - const X r) - |f - const X r|, (setOf_ge_eq_zeroSet f r).symm⟩

/-- For any `f : BaireOneMap X` and `r : ℝ`, the strict sublevel set `{x : X | f x < r}` is a
cozero set in `BaireOneMap.cozeroSets X`. -/
theorem setOf_lt_mem_cozeroSets (f : BaireOneMap X) (r : ℝ) : {x : X | f x < r} ∈ cozeroSets X := by
  rw [mem_cozeroSets_iff]
  have hcompl : {x : X | f x < r}ᶜ = {x : X | r ≤ f x} := by ext x; simp
  rw [hcompl]
  exact setOf_ge_mem_zeroSets f r

/-- For any `f : BaireOneMap X` and `r : ℝ`, the strict superlevel set `{x : X | r < f x}` is a
cozero set in `BaireOneMap.cozeroSets X`. -/
theorem setOf_gt_mem_cozeroSets (f : BaireOneMap X) (r : ℝ) : {x : X | r < f x} ∈ cozeroSets X := by
  rw [mem_cozeroSets_iff]
  have hcompl : {x : X | r < f x}ᶜ = {x : X | f x ≤ r} := by ext x; simp
  rw [hcompl]
  exact setOf_le_mem_zeroSets f r

end Examples

/-! ### Bounded Witnesses and Equality $Z(B_1(X)) = Z(B_1^*(X))$ -/

section BoundedZeroSets

variable {X : Type*} [TopologicalSpace X]

/-- Counterexample on `ℝ` to the literal witness $f \wedge \mathbf{1}$: for the continuous identity
map $f(x) = x$, the function $f \wedge \mathbf{1}$ is unbounded below on `ℝ` and hence does not
belong to `BaireOneMap.boundedSubring ℝ`. -/
theorem id_inf_one_not_mem_boundedSubring_real :
    ofContinuousMap (ContinuousMap.id ℝ) ⊓ 1 ∉ boundedSubring ℝ := by
  rw [mem_boundedSubring_iff]
  rintro ⟨M, hM⟩
  let x : ℝ := -(|M| + 1)
  have hx_lt_zero : x < 0 := by dsimp only [x]; linarith [abs_nonneg M]
  have hx_le_one : x ≤ 1 := hx_lt_zero.le.trans zero_le_one
  have hval : (ofContinuousMap (ContinuousMap.id ℝ) ⊓ 1) x = x := by
    change min x 1 = x
    exact min_eq_left hx_le_one
  have hbound : |x| ≤ M := by simpa only [hval] using hM x
  have habs : |x| = |M| + 1 := by
    rw [abs_of_neg hx_lt_zero]
    dsimp only [x]
    ring
  linarith [le_abs_self M, habs, hbound]

/-- For every `f : BaireOneMap X`, the truncated modulus `|f| ⊓ 1` belongs to
`BaireOneMap.boundedSubring X` with uniform bound `1`. -/
theorem abs_inf_one_mem_boundedSubring (f : BaireOneMap X) : |f| ⊓ 1 ∈ boundedSubring X := by
  refine ⟨1, fun x ↦ ?_⟩
  have hnonneg : 0 ≤ (|f| ⊓ 1) x := le_min (abs_nonneg (f x)) zero_le_one
  have hle_one : (|f| ⊓ 1) x ≤ 1 := min_le_right |f x| 1
  exact abs_le.mpr ⟨by linarith, hle_one⟩

/-- Truncating `|f|` at any strictly positive constant `c` preserves the zero set. -/
theorem zeroSet_abs_inf_const_pos (f : BaireOneMap X) {c : ℝ} (hc : 0 < c) :
    (|f| ⊓ const X c).zeroSet = f.zeroSet := by
  ext x
  simp only [mem_zeroSet_iff, inf_apply, abs_apply, const_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, min_eq_left hc.le]⟩
  rcases le_total |f x| c with hle | hle
  · rw [min_eq_left hle] at h
    exact abs_eq_zero.mp h
  · rw [min_eq_right hle] at h
    linarith

/-- For every `f : BaireOneMap X`, `(|f| ⊓ 1).zeroSet = f.zeroSet`. -/
@[simp]
theorem zeroSet_abs_inf_one (f : BaireOneMap X) : (|f| ⊓ 1).zeroSet = f.zeroSet :=
  zeroSet_abs_inf_const_pos f zero_lt_one

/-- Every `f : BaireOneMap X` shares its zero set with a bounded Baire class one function in
`BaireOneMap.boundedSubring X`. -/
theorem exists_mem_boundedSubring_zeroSet_eq (f : BaireOneMap X) :
    ∃ g ∈ boundedSubring X, g.zeroSet = f.zeroSet :=
  ⟨|f| ⊓ 1, abs_inf_one_mem_boundedSubring f, zeroSet_abs_inf_one f⟩

variable (X) in
/-- On any topological space `X`, $B_1(X)$ and $B_1^*(X)$ determine the exact same family of zero
sets: $Z(B_1(X)) = Z(B_1^*(X))$. -/
theorem zeroSets_eq_boundedZeroSets : zeroSets X = boundedZeroSets X := by
  ext Z
  simp only [mem_zeroSets_iff, mem_boundedZeroSets_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ exists_mem_boundedSubring_zeroSet_eq f, fun ⟨f, _, hf⟩ ↦ ⟨f, hf⟩⟩

end BoundedZeroSets

/-! ### $G_\delta$ Zero Sets, $F_\sigma$ Cozero Sets, and Failure of Countable Unions on
$\mathbb{R}$ -/

section RegularityAndRatCounterexample

open PaperLib

variable {X : Type*} [TopologicalSpace X]

/-- For every `f : BaireOneMap X`, its zero set `f.zeroSet` is a $G_\delta$ subset of `X`, proved
via the $F_\sigma$ preimage of `ℝ \ {0}`. -/
theorem isGδ_zeroSet (f : BaireOneMap X) : IsGδ f.zeroSet := by
  obtain ⟨F, hFc, hFeq⟩ :=
    f.exists_isClosed_iUnion_eq_preimage (isOpen_compl_singleton (x := (0 : ℝ)))
  refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ (F n)ᶜ, fun n ↦ (hFc n).isOpen_compl, ?_⟩
  have hcompl : f.zeroSet = (f ⁻¹' ({0}ᶜ))ᶜ := by
    ext x
    simp
  rw [hcompl, hFeq, compl_iUnion]

/-- Every member of `BaireOneMap.zeroSets X` is a $G_\delta$ subset of `X`. -/
theorem isGδ_of_mem_zeroSets {Z : Set X} (hZ : Z ∈ zeroSets X) : IsGδ Z := by
  rcases hZ with ⟨f, rfl⟩
  exact f.isGδ_zeroSet

/-- Every zero set `f.zeroSet` (`f : BaireOneMap X`) belongs to $\boldsymbol{\Pi}^0_2$. -/
theorem isBoldfacePi0_two_zeroSet (f : BaireOneMap X) : Descriptive.IsBoldfacePi0 2 f.zeroSet :=
  Descriptive.isBoldfacePi0_two_iff_isGδ.mpr f.isGδ_zeroSet

/-- Every cozero set `f.cozeroSet` (`f : BaireOneMap X`) is an $F_\sigma$ subset of `X`
(`Descriptive.IsBoldfaceSigma0 2`). -/
theorem isBoldfaceSigma0_two_cozeroSet (f : BaireOneMap X) :
    Descriptive.IsBoldfaceSigma0 2 f.cozeroSet :=
  Descriptive.isBoldfaceSigma0_compl_iff.mpr f.isBoldfacePi0_two_zeroSet

/-- Every member of `BaireOneMap.cozeroSets X` belongs to $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$). -/
theorem isBoldfaceSigma0_two_of_mem_cozeroSets {U : Set X} (hU : U ∈ cozeroSets X) :
    Descriptive.IsBoldfaceSigma0 2 U := by
  rw [← compl_compl U, Descriptive.isBoldfaceSigma0_compl_iff,
    Descriptive.isBoldfacePi0_two_iff_isGδ]
  exact isGδ_of_mem_zeroSets hU

/-- Every member of `BaireOneMap.cozeroSets X` is a countable union of closed subsets of `X`. -/
theorem exists_isClosed_iUnion_of_mem_cozeroSets {U : Set X} (hU : U ∈ cozeroSets X) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n :=
  Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp
    (isBoldfaceSigma0_two_of_mem_cozeroSets hU)

/-- Every singleton `{x}` in `ℝ` belongs to `BaireOneMap.zeroSets ℝ`. -/
theorem singleton_mem_zeroSets_real (x : ℝ) : ({x} : Set ℝ) ∈ zeroSets ℝ := by
  refine ⟨ofContinuousMap (ContinuousMap.id ℝ) - const ℝ x, ?_⟩
  ext y
  simp [sub_eq_zero]

/-- The subset of rational numbers in `ℝ` is the countable union of its singleton subsets. -/
theorem rat_range_eq_iUnion_singleton :
    Set.range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, ({(q : ℝ)} : Set ℝ) := by
  ext x
  simp [eq_comm]

/-- By the Baire category theorem on `ℝ`, `Set.range ((↑) : ℚ → ℝ)` is not a $G_\delta$ subset of
`ℝ`. -/
theorem not_isGδ_rat_range_real : ¬ IsGδ (Set.range ((↑) : ℚ → ℝ)) := by
  intro hG
  have hd : Dense (Set.range ((↑) : ℚ → ℝ) ∩ {x : ℝ | Irrational x}) :=
    Rat.denseRange_cast.inter_of_Gδ hG IsGδ.setOfPred_irrational dense_irrational
  have hemp : Set.range ((↑) : ℚ → ℝ) ∩ {x : ℝ | Irrational x} = ∅ := Set.inter_compl_self _
  rw [hemp] at hd
  exact Set.notMem_empty (0 : ℝ)
    (by simpa only [closure_empty] using hd (0 : ℝ))

/-- The set `Set.range ((↑) : ℚ → ℝ)` of rational numbers does not belong to
`BaireOneMap.zeroSets ℝ`, because every zero set in $B_1(\mathbb{R})$ is $G_\delta$. -/
theorem rat_range_not_mem_zeroSets_real : Set.range ((↑) : ℚ → ℝ) ∉ zeroSets ℝ :=
  fun h ↦ not_isGδ_rat_range_real (isGδ_of_mem_zeroSets h)

/-- Countable unions of zero sets in $B_1(\mathbb{R})$ need not belong to $Z(B_1(\mathbb{R}))$,
witnessed by enumerating rational singletons in `ℝ`. -/
theorem exists_iUnion_mem_zeroSets_not_mem_zeroSets_real :
    ∃ A : ℕ → Set ℝ, (∀ n, A n ∈ zeroSets ℝ) ∧ (⋃ n, A n) ∉ zeroSets ℝ := by
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  refine ⟨fun n ↦ {((e n : ℚ) : ℝ)}, fun n ↦ singleton_mem_zeroSets_real _, ?_⟩
  have heq : (⋃ n : ℕ, ({((e n : ℚ) : ℝ)} : Set ℝ)) = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp only [mem_iUnion, mem_singleton_iff, mem_range]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨e n, hn.symm⟩, fun ⟨q, hq⟩ ↦ ⟨e.symm q, by simp [hq]⟩⟩
  rw [heq]
  exact rat_range_not_mem_zeroSets_real

end RegularityAndRatCounterexample

end BaireOneMap

/-! ### Uniform-Bound Clamping, Pointwise $M$-Test Series, and Countable Intersections -/

section SeriesAndCountableInter

variable {X : Type*} [TopologicalSpace X]

/-- If `f : X → ℝ` is of Baire class one and uniformly bounded by `M` (`∀ x, |f x| ≤ M`), then
there exists a sequence of continuous functions `g : ℕ → X → ℝ` with the same uniform bound `M`
converging pointwise to `f` on `X`. -/
theorem exists_continuous_abs_le_tendsto {f : X → ℝ} (hf : IsBaireClassOne f) {M : ℝ}
    (hM : ∀ x : X, |f x| ≤ M) :
    ∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, |g n x| ≤ M) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  obtain ⟨u, huc, hut⟩ := isBaireClassOne_iff.mp hf
  let g : ℕ → X → ℝ := fun n x ↦ max (-M) (min M (u n x))
  refine ⟨g, fun n ↦ continuous_const.max (continuous_const.min (huc n)), fun n x ↦ ?_, fun x ↦ ?_⟩
  · have hM_nonneg : 0 ≤ M := (abs_nonneg (f x)).trans (hM x)
    exact abs_le.mpr ⟨le_max_left (-M) _, max_le (by linarith) (min_le_left M _)⟩
  · obtain ⟨hlo, hhi⟩ := abs_le.mp (hM x)
    have hlim := (tendsto_const_nhds (x := -M)).max ((tendsto_const_nhds (x := M)).min (hut x))
    rwa [min_eq_right hhi, max_eq_right hlo] at hlim

/-- Bundled continuous-map version of uniform-bound clamping: if `f : BaireOneMap X` satisfies
`∀ x, |f x| ≤ M`, there exists `g : ℕ → C(X, ℝ)` with `∀ n x, |g n x| ≤ M` converging pointwise to
`f`. -/
theorem BaireOneMap.exists_continuousMap_abs_le_tendsto (f : BaireOneMap X) {M : ℝ}
    (hM : ∀ x : X, |f x| ≤ M) :
    ∃ g : ℕ → C(X, ℝ), (∀ n x, |g n x| ≤ M) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  obtain ⟨g, hgc, hgb, hgt⟩ := exists_continuous_abs_le_tendsto f.isBaireClassOne hM
  exact ⟨fun n ↦ ⟨g n, hgc n⟩, hgb, hgt⟩

/-- Direct comparison summability guard for pointwise infinite series of functions: if `M : ℕ → ℝ`
is summable and `|f k x| ≤ M k` for all `k` and `x`, then `fun k ↦ f k x` is summable at every
`x : X`. -/
theorem summable_apply_of_abs_le {Y : Type*} {f : ℕ → Y → ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ k x, |f k x| ≤ M k) (x : Y) : Summable (fun k ↦ f k x) :=
  hM.of_norm_bounded fun k ↦ by simpa only [Real.norm_eq_abs] using hb k x

/-- **Weierstrass $M$-Test for Baire Class One Functions**: if `f : ℕ → X → ℝ` is a sequence of
Baire class one functions on an arbitrary topological space `X` dominated pointwise by a summable
sequence `M : ℕ → ℝ` (`∀ k x, |f k x| ≤ M k`), then the pointwise infinite sum `fun x ↦ ∑' k, f k x`
is also of Baire class one on `X`, witnessed by diagonal partial sums of uniformly clamped
continuous approximants. -/
theorem isBaireClassOne_tsum_of_abs_le {f : ℕ → X → ℝ} {M : ℕ → ℝ}
    (hf : ∀ k, IsBaireClassOne (f k)) (hM : Summable M) (hb : ∀ k x, |f k x| ≤ M k) :
    IsBaireClassOne (fun x ↦ ∑' k, f k x) := by
  choose g hgc hgb hgt using fun k ↦ exists_continuous_abs_le_tendsto (hf k) (hb k)
  let h : ℕ → X → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, g k n x
  have hhc (n : ℕ) : Continuous (h n) := by
    suffices ∀ m : ℕ, Continuous (fun x ↦ ∑ k ∈ Finset.range m, g k n x) from this n
    intro m
    exact Nat.rec
      (by simp only [Finset.sum_range_zero]; exact continuous_const)
      (fun k ih ↦ by simp only [Finset.sum_range_succ]; exact ih.add (hgc k n))
      m
  refine isBaireClassOne_iff.mpr ⟨h, hhc, fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hM_nonneg (k : ℕ) : 0 ≤ M k := (abs_nonneg (f k x)).trans (hb k x)
  have hf_sum : Summable (fun k ↦ f k x) := summable_apply_of_abs_le hM hb x
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hM.hasSum.tendsto_sum_nat δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hf_sum.hasSum.tendsto_sum_nat δ hδ
  let K : ℕ := max N₁ N₂
  have hKM : dist (∑ k ∈ Finset.range K, M k) (∑' k, M k) < δ := hN₁ K (le_max_left N₁ N₂)
  have hKf : dist (∑ k ∈ Finset.range K, f k x) (∑' k, f k x) < δ := hN₂ K (le_max_right N₁ N₂)
  have hhead_tend : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, (g k n x - f k x)) atTop (𝓝 0) :=
    Nat.rec
      (by simp only [Finset.sum_range_zero]; exact tendsto_const_nhds)
      (fun k ih ↦ by
        simp only [Finset.sum_range_succ]
        have hk : Tendsto (fun n ↦ g k n x - f k x) atTop (𝓝 0) := by
          simpa only [sub_self] using (hgt k x).sub (tendsto_const_nhds (x := f k x))
        simpa only [add_zero] using ih.add hk)
      K
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hhead_tend δ hδ
  refine ⟨max K N, fun n hn ↦ ?_⟩
  have hKn : K ≤ n := (le_max_left K N).trans hn
  have hNn : N ≤ n := (le_max_right K N).trans hn
  have hhead_lt : |∑ k ∈ Finset.range K, (g k n x - f k x)| < δ := by
    simpa only [Real.dist_eq, sub_zero] using hN n hNn
  have hM_le_tsum : ∑ k ∈ Finset.range n, M k ≤ ∑' k, M k :=
    hM.sum_le_tsum (Finset.range n) fun k _ ↦ hM_nonneg k
  have hMK_le_tsum : ∑ k ∈ Finset.range K, M k ≤ ∑' k, M k :=
    hM.sum_le_tsum (Finset.range K) fun k _ ↦ hM_nonneg k
  have hM_tail : (∑' k, M k) - ∑ k ∈ Finset.range K, M k < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hMK_le_tsum)] at hKM
    exact hKM
  have hg_tail : |∑ k ∈ Finset.Ico K n, g k n x| < δ := by
    calc |∑ k ∈ Finset.Ico K n, g k n x|
      _ ≤ ∑ k ∈ Finset.Ico K n, |g k n x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico K n, M k := Finset.sum_le_sum fun k _ ↦ hgb k n x
      _ = (∑ k ∈ Finset.range n, M k) - ∑ k ∈ Finset.range K, M k := Finset.sum_Ico_eq_sub _ hKn
      _ ≤ (∑' k, M k) - ∑ k ∈ Finset.range K, M k := sub_le_sub_right hM_le_tsum _
      _ < δ := hM_tail
  have hf_tail : |(∑' k, f k x) - ∑ k ∈ Finset.range K, f k x| < δ := by
    rwa [Real.dist_eq, abs_sub_comm] at hKf
  have hsplit_g : h n x =
      (∑ k ∈ Finset.range K, g k n x) + ∑ k ∈ Finset.Ico K n, g k n x :=
    (Finset.sum_range_add_sum_Ico _ hKn).symm
  have hdecomp : h n x - ∑' k, f k x =
      (∑ k ∈ Finset.range K, (g k n x - f k x)) + (∑ k ∈ Finset.Ico K n, g k n x) -
        ((∑' k, f k x) - ∑ k ∈ Finset.range K, f k x) := by
    rw [hsplit_g, Finset.sum_sub_distrib]
    ring
  rw [Real.dist_eq, hdecomp]
  have htri1 : |(∑ k ∈ Finset.range K, (g k n x - f k x)) + (∑ k ∈ Finset.Ico K n, g k n x) -
      ((∑' k, f k x) - ∑ k ∈ Finset.range K, f k x)| ≤
      |(∑ k ∈ Finset.range K, (g k n x - f k x)) + ∑ k ∈ Finset.Ico K n, g k n x| +
        |(∑' k, f k x) - ∑ k ∈ Finset.range K, f k x| := abs_sub _ _
  have htri2 : |(∑ k ∈ Finset.range K, (g k n x - f k x)) + ∑ k ∈ Finset.Ico K n, g k n x| ≤
      |∑ k ∈ Finset.range K, (g k n x - f k x)| + |∑ k ∈ Finset.Ico K n, g k n x| :=
    abs_add_le _ _
  have h3δ : 3 * δ = ε := by dsimp only [δ]; ring
  linarith

namespace BaireOneMap

/-- Bundled pointwise infinite sum in `BaireOneMap X` for a sequence `f : ℕ → BaireOneMap X`
dominated pointwise by a summable sequence `M : ℕ → ℝ`. -/
noncomputable def tsumOfBound (f : ℕ → BaireOneMap X) {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ k x, |f k x| ≤ M k) : BaireOneMap X where
  toFun x := ∑' k, f k x
  isBaireClassOne_toFun := by
    exact isBaireClassOne_tsum_of_abs_le (fun k ↦ (f k).isBaireClassOne) hM hb

/-- Unfolds `BaireOneMap.tsumOfBound` on the underlying function. -/
theorem tsumOfBound_def (f : ℕ → BaireOneMap X) {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ k x, |f k x| ≤ M k) : ⇑(tsumOfBound f hM hb) = fun x ↦ ∑' k, f k x := rfl

/-- Pointwise evaluation of `BaireOneMap.tsumOfBound`. -/
@[simp, grind =]
theorem tsumOfBound_apply (f : ℕ → BaireOneMap X) {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ k x, |f k x| ≤ M k) (x : X) : tsumOfBound f hM hb x = ∑' k, f k x := rfl

/-- Pointwise modulus bound `|tsumOfBound f hM hb x| ≤ ∑' k, M k`. -/
theorem abs_tsumOfBound_apply_le (f : ℕ → BaireOneMap X) {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ k x, |f k x| ≤ M k) (x : X) : |tsumOfBound f hM hb x| ≤ ∑' k, M k := by
  simpa only [tsumOfBound_apply, ← Real.norm_eq_abs] using
    tsum_of_norm_bounded hM.hasSum (fun k ↦ by simpa only [← Real.norm_eq_abs] using hb k x)

/-- Every dominated series `BaireOneMap.tsumOfBound f hM hb` belongs to
`BaireOneMap.boundedSubring X`, bounded uniformly by `∑' k, M k`. -/
theorem tsumOfBound_mem_boundedSubring (f : ℕ → BaireOneMap X) {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ k x, |f k x| ≤ M k) : tsumOfBound f hM hb ∈ boundedSubring X :=
  ⟨∑' k, M k, abs_tsumOfBound_apply_le f hM hb⟩

/-- For a sequence `g : ℕ → BaireOneMap X` of nonnegative Baire class one functions dominated by a
summable sequence `M : ℕ → ℝ`, the zero set of `tsumOfBound g hM hb` is the countable intersection
`⋂ n, (g n).zeroSet`. -/
theorem zeroSet_tsumOfBound_of_nonneg (g : ℕ → BaireOneMap X) {M : ℕ → ℝ} (hM : Summable M)
    (hg0 : ∀ n, 0 ≤ g n) (hb : ∀ n x, |g n x| ≤ M n) :
    (tsumOfBound g hM hb).zeroSet = ⋂ n, (g n).zeroSet := by
  ext x
  simp only [mem_zeroSet_iff, tsumOfBound_apply, mem_iInter]
  refine ⟨fun hsum n ↦ ?_, fun hall ↦ by simp [hall]⟩
  have hle : g n x ≤ ∑' k, g k x :=
    (summable_apply_of_abs_le hM hb x).le_tsum n fun j _ ↦ hg0 j x
  exact le_antisymm (hle.trans_eq hsum) (hg0 n x)

/-- The family `BaireOneMap.zeroSets X` is closed under countable intersections: for any sequence
`A : ℕ → Set X` in $Z(B_1(X))$, `⋂ n, A n` belongs to $Z(B_1(X))$, witnessed by
$\sum_{n=0}^{\infty} (|f_n| \wedge 2^{-n})$. -/
theorem iInter_mem_zeroSets {A : ℕ → Set X} (hA : ∀ n, A n ∈ zeroSets X) :
    (⋂ n, A n) ∈ zeroSets X := by
  choose f hf using hA
  let M : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ n
  have hM : Summable M := by simpa only [M, one_div] using summable_geometric_two
  let g : ℕ → BaireOneMap X := fun n ↦ |f n| ⊓ const X (M n)
  have hg0 (n : ℕ) : 0 ≤ g n := fun x ↦ le_min (abs_nonneg (f n x)) (pow_nonneg (by norm_num) n)
  have hb (n : ℕ) (x : X) : |g n x| ≤ M n := by
    rw [abs_of_nonneg (hg0 n x)]
    exact min_le_right |f n x| (M n)
  refine ⟨tsumOfBound g hM hb, ?_⟩
  rw [zeroSet_tsumOfBound_of_nonneg g hM hg0 hb]
  refine Set.iInter_congr fun n ↦ ?_
  rw [zeroSet_abs_inf_const_pos (f n) (by positivity : 0 < M n), hf n]

/-- Dual countable-union closure for `BaireOneMap.cozeroSets X`. -/
theorem iUnion_mem_cozeroSets {U : ℕ → Set X} (hU : ∀ n, U n ∈ cozeroSets X) :
    (⋃ n, U n) ∈ cozeroSets X := by
  rw [mem_cozeroSets_iff, compl_iUnion]
  exact iInter_mem_zeroSets hU

end BaireOneMap

end SeriesAndCountableInter

/-! ### Complete Separation by $B_1(X)$ and Characterization via Disjoint Zero Sets -/

section CompleteSeparation

/-- Two subsets `A` and `B` of a topological space `X` are **completely separated by $B_1(X)$**
(`AreBaireOneCompletelySeparated A B`) if there exist a bounded Baire class one function
`f ∈ BaireOneMap.boundedSubring X` and real numbers `r < s` such that `f = r` on `A`, `f = s` on
`B`, and `r ≤ f x ≤ s` for all `x : X`. -/
def AreBaireOneCompletelySeparated {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ f ∈ BaireOneMap.boundedSubring X, ∃ r s : ℝ,
    r < s ∧ (∀ x ∈ A, f x = r) ∧ (∀ x ∈ B, f x = s) ∧ ∀ x : X, r ≤ f x ∧ f x ≤ s

/-- Unfolds `AreBaireOneCompletelySeparated`. -/
theorem areBaireOneCompletelySeparated_def {X : Type*} [TopologicalSpace X] (A B : Set X) :
    AreBaireOneCompletelySeparated A B =
      (∃ f ∈ BaireOneMap.boundedSubring X, ∃ r s : ℝ,
        r < s ∧ (∀ x ∈ A, f x = r) ∧ (∀ x ∈ B, f x = s) ∧ ∀ x : X, r ≤ f x ∧ f x ≤ s) := rfl

/-- Equivalence characterization of `AreBaireOneCompletelySeparated`. -/
@[grind =]
theorem areBaireOneCompletelySeparated_iff {X : Type*} [TopologicalSpace X] {A B : Set X} :
    AreBaireOneCompletelySeparated A B ↔
      ∃ f ∈ BaireOneMap.boundedSubring X, ∃ r s : ℝ,
        r < s ∧ (∀ x ∈ A, f x = r) ∧ (∀ x ∈ B, f x = s) ∧ ∀ x : X, r ≤ f x ∧ f x ≤ s := Iff.rfl

section GeneralSpace

variable {X : Type*} [TopologicalSpace X]

/-- Complete separation by $B_1(X)$ is symmetric. -/
theorem AreBaireOneCompletelySeparated.symm {A B : Set X}
    (h : AreBaireOneCompletelySeparated A B) : AreBaireOneCompletelySeparated B A := by
  obtain ⟨f, hf, r, s, hrs, hA, hB, hIcc⟩ := h
  refine ⟨-f, (BaireOneMap.boundedSubring X).neg_mem hf, -s, -r, neg_lt_neg hrs,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · simp [hB x hx]
  · simp [hA x hx]
  · exact ⟨neg_le_neg (hIcc x).2, neg_le_neg (hIcc x).1⟩

/-- Symmetry equivalence for `AreBaireOneCompletelySeparated`. -/
theorem areBaireOneCompletelySeparated_comm {A B : Set X} :
    AreBaireOneCompletelySeparated A B ↔ AreBaireOneCompletelySeparated B A :=
  ⟨AreBaireOneCompletelySeparated.symm, AreBaireOneCompletelySeparated.symm⟩

/-- Complete separation by $B_1(X)$ is downward-monotone in both set arguments. -/
theorem AreBaireOneCompletelySeparated.mono {A A' B B' : Set X}
    (h : AreBaireOneCompletelySeparated A' B') (hA : A ⊆ A') (hB : B ⊆ B') :
    AreBaireOneCompletelySeparated A B := by
  obtain ⟨f, hf, r, s, hrs, hA', hB', hIcc⟩ := h
  exact ⟨f, hf, r, s, hrs, fun x hx ↦ hA' x (hA hx), fun x hx ↦ hB' x (hB hx), hIcc⟩

/-- Any two subsets completely separated by $B_1(X)$ are disjoint. -/
theorem AreBaireOneCompletelySeparated.disjoint {A B : Set X}
    (h : AreBaireOneCompletelySeparated A B) : Disjoint A B := by
  obtain ⟨f, _, r, s, hrs, hA, hB, _⟩ := h
  exact Set.disjoint_left.mpr fun x hxA hxB ↦ hrs.ne ((hA x hxA).symm.trans (hB x hxB))

/-- The empty set is completely separated from any subset `B` by $B_1(X)$. -/
theorem areBaireOneCompletelySeparated_empty_left (B : Set X) :
    AreBaireOneCompletelySeparated ∅ B :=
  ⟨1, (BaireOneMap.boundedSubring X).one_mem, 0, 1, zero_lt_one,
    fun _ hx ↦ hx.elim, fun _ _ ↦ rfl, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

/-- Any subset `A` is completely separated from the empty set by $B_1(X)$. -/
theorem areBaireOneCompletelySeparated_empty_right (A : Set X) :
    AreBaireOneCompletelySeparated A ∅ :=
  (areBaireOneCompletelySeparated_empty_left A).symm

/-- Unbounded-inequality characterization: `A` and `B` are completely separated by $B_1(X)$ if and
only if there exist a (not necessarily bounded) `g : BaireOneMap X` and `r < s` with `g ≤ r` on `A`
and `s ≤ g` on `B`, proved by clamping via `(const X r ⊔ g) ⊓ const X s`. -/
theorem areBaireOneCompletelySeparated_iff_exists_le_ge {A B : Set X} :
    AreBaireOneCompletelySeparated A B ↔
      ∃ g : BaireOneMap X, ∃ r s : ℝ, r < s ∧ (∀ x ∈ A, g x ≤ r) ∧ (∀ x ∈ B, s ≤ g x) := by
  refine ⟨fun ⟨f, _, r, s, hrs, hA, hB, _⟩ ↦
    ⟨f, r, s, hrs, fun x hx ↦ (hA x hx).le, fun x hx ↦ (hB x hx).ge⟩, ?_⟩
  rintro ⟨g, r, s, hrs, hA, hB⟩
  let f : BaireOneMap X := (BaireOneMap.const X r ⊔ g) ⊓ BaireOneMap.const X s
  have hrf : BaireOneMap.const X r ≤ f := fun x ↦ le_min (le_max_left r (g x)) hrs.le
  have hfs : f ≤ BaireOneMap.const X s := fun x ↦ min_le_right _ s
  have hf_bdd : f ∈ BaireOneMap.boundedSubring X :=
    BaireOneMap.mem_boundedSubring_of_le (BaireOneMap.const_mem_boundedSubring r)
      (BaireOneMap.const_mem_boundedSubring s) hrf hfs
  refine ⟨f, hf_bdd, r, s, hrs, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ⟨hrf x, hfs x⟩⟩
  · change min (max r (g x)) s = r
    rw [max_eq_left (hA x hx), min_eq_left hrs.le]
  · change min (max r (g x)) s = s
    rw [max_eq_right (hrs.le.trans (hB x hx)), min_eq_right (hB x hx)]

/-- Canonical `[0, 1]`-valued characterization: `A` and `B` are completely separated by $B_1(X)$ if
and only if there exists `f ∈ BaireOneMap.boundedSubring X` taking value `0` on `A`, `1` on `B`,
and values in `[0, 1]` everywhere on `X`, proved by postcomposing with the affine homeomorphism
`y ↦ (y - r) / (s - r)`. -/
theorem areBaireOneCompletelySeparated_iff_exists_zero_one {A B : Set X} :
    AreBaireOneCompletelySeparated A B ↔
      ∃ f ∈ BaireOneMap.boundedSubring X,
        (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) ∧ ∀ x : X, 0 ≤ f x ∧ f x ≤ 1 := by
  refine ⟨?_, fun ⟨f, hf, hA, hB, hIcc⟩ ↦ ⟨f, hf, 0, 1, zero_lt_one, hA, hB, hIcc⟩⟩
  rintro ⟨g, _, r, s, hrs, hA, hB, hIcc⟩
  have hsr : 0 < s - r := sub_pos.mpr hrs
  let φ : C(ℝ, ℝ) := ⟨fun y ↦ (y - r) / (s - r), (continuous_id.sub continuous_const).div_const _⟩
  let f : BaireOneMap X := BaireOneMap.compContinuous φ g
  have hfIcc (x : X) : 0 ≤ f x ∧ f x ≤ 1 := by
    change 0 ≤ (g x - r) / (s - r) ∧ (g x - r) / (s - r) ≤ 1
    exact ⟨div_nonneg (sub_nonneg.mpr (hIcc x).1) hsr.le,
      (div_le_one hsr).mpr (sub_le_sub_right (hIcc x).2 r)⟩
  have hf_bdd : f ∈ BaireOneMap.boundedSubring X :=
    ⟨1, fun x ↦ abs_le.mpr ⟨by linarith [(hfIcc x).1], (hfIcc x).2⟩⟩
  refine ⟨f, hf_bdd, fun x hx ↦ ?_, fun x hx ↦ ?_, hfIcc⟩
  · change (g x - r) / (s - r) = 0
    rw [hA x hx, sub_self, zero_div]
  · change (g x - r) / (s - r) = 1
    rw [hB x hx, div_self hsr.ne']

/-- One-sided closure implication: if `closure A` and `closure B` are completely separated by
$B_1(X)$, then `A` and `B` are completely separated by $B_1(X)$. -/
theorem AreBaireOneCompletelySeparated.of_closure {A B : Set X}
    (h : AreBaireOneCompletelySeparated (closure A) (closure B)) :
    AreBaireOneCompletelySeparated A B :=
  h.mono subset_closure subset_closure

end GeneralSpace

/-! ### Counterexample to Closure Equivalence on $[0, 1]$ -/

section UnitIntervalExample

/-- In the unit interval `Set.Icc (0 : ℝ) 1`, the half-open interval
`A = {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1}` and the singleton `B = {1}` are completely separated by
$B_1([0, 1])$, witnessed by the pointwise limit of $f_n(x) = x^{n + 1}$. -/
theorem areBaireOneCompletelySeparated_Ico_singleton_one :
    AreBaireOneCompletelySeparated
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1}
      ({⟨1, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)) := by
  let u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun x ↦ (x : ℝ) ^ (n + 1), continuous_subtype_val.pow (n + 1)⟩
  let f₀ : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ if (x : ℝ) = 1 then 1 else 0
  have hu_tend (x : Set.Icc (0 : ℝ) 1) : Tendsto (fun n ↦ u n x) atTop (𝓝 (f₀ x)) := by
    by_cases hx : (x : ℝ) = 1
    · simp only [u, ContinuousMap.coe_mk, f₀, hx, ↓reduceIte]
      simpa only [one_pow] using tendsto_const_nhds (x := (1 : ℝ))
    · have hx_lt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx
      have hpow : Tendsto (fun n : ℕ ↦ (x : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1 hx_lt).comp (tendsto_add_atTop_nat 1)
      simpa only [u, ContinuousMap.coe_mk, f₀, hx, ↓reduceIte] using hpow
  let f : BaireOneMap (Set.Icc (0 : ℝ) 1) := BaireOneMap.ofTendstoContinuous u f₀ hu_tend
  rw [areBaireOneCompletelySeparated_iff_exists_zero_one]
  have hfIcc (x : Set.Icc (0 : ℝ) 1) : 0 ≤ f x ∧ f x ≤ 1 := by
    change 0 ≤ f₀ x ∧ f₀ x ≤ 1
    dsimp only [f₀]
    split_ifs <;> norm_num
  refine ⟨f, ⟨1, fun x ↦ abs_le.mpr ⟨by linarith [(hfIcc x).1], (hfIcc x).2⟩⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_, hfIcc⟩
  · change f₀ x = 0
    have hne : (x : ℝ) ≠ 1 := ne_of_lt hx
    simp only [f₀, hne, ↓reduceIte]
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    change f₀ ⟨1, _⟩ = 1
    simp [f₀]

/-- The closures in `Set.Icc (0 : ℝ) 1` of `{x | (x : ℝ) < 1}` and `{1}` both contain `1` and
hence are not disjoint, so they cannot be completely separated by $B_1([0, 1])$. -/
theorem not_areBaireOneCompletelySeparated_closure_Ico_singleton_one :
    ¬ AreBaireOneCompletelySeparated
      (closure {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1})
      (closure ({⟨1, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1))) := by
  intro hsep
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hp₁B : p₁ ∈ closure ({p₁} : Set (Set.Icc (0 : ℝ) 1)) :=
    subset_closure (Set.mem_singleton p₁)
  have hp₁A : p₁ ∈ closure {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let y₀ : ℝ := max 0 (1 - ε / 2)
    have hy₀_Icc : y₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left 0 _, max_le zero_le_one (by linarith)⟩
    have hy₀_lt : y₀ < 1 := max_lt zero_lt_one (by linarith)
    refine ⟨⟨y₀, hy₀_Icc⟩, hy₀_lt, ?_⟩
    change dist (1 : ℝ) y₀ < ε
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy₀_Icc.2)]
    have hge : 1 - ε / 2 ≤ y₀ := le_max_right 0 _
    linarith
  exact Set.disjoint_left.mp hsep.disjoint hp₁A hp₁B

/-- Explicit witness that the closure equivalence for continuous complete separation fails in the
reverse direction for $B_1(X)$. -/
theorem exists_areBaireOneCompletelySeparated_not_closure :
    ∃ A B : Set (Set.Icc (0 : ℝ) 1),
      AreBaireOneCompletelySeparated A B ∧
        ¬ AreBaireOneCompletelySeparated (closure A) (closure B) :=
  ⟨{x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < 1}, {⟨1, by norm_num⟩},
    areBaireOneCompletelySeparated_Ico_singleton_one,
    not_areBaireOneCompletelySeparated_closure_Ico_singleton_one⟩

end UnitIntervalExample

/-! ### Characterization of Complete Separation via Disjoint Zero Sets in $B_1(X)$ -/

section DisjointZeroSets

variable {X : Type*} [TopologicalSpace X]

/-- Any two disjoint zero sets in `BaireOneMap.zeroSets X` are completely separated by $B_1(X)$,
witnessed by $h = |f| \cdot (|f| + |g|)^{-1}$. -/
theorem areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint {Z₁ Z₂ : Set X}
    (hZ₁ : Z₁ ∈ BaireOneMap.zeroSets X) (hZ₂ : Z₂ ∈ BaireOneMap.zeroSets X)
    (hdisj : Disjoint Z₁ Z₂) : AreBaireOneCompletelySeparated Z₁ Z₂ := by
  rcases hZ₁ with ⟨f, rfl⟩
  rcases hZ₂ with ⟨g, rfl⟩
  have hzero_empty : (|f| + |g|).zeroSet = ∅ := by
    rw [BaireOneMap.zeroSet_abs_add_abs, hdisj.eq_bot]
    rfl
  have hne (x : X) : |f x| + |g x| ≠ 0 := by
    simpa only [BaireOneMap.add_apply, BaireOneMap.abs_apply] using
      BaireOneMap.zeroSet_eq_empty_iff.mp hzero_empty x
  have hpos (x : X) : 0 < |f x| + |g x| :=
    lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hne x).symm
  let h : BaireOneMap X := |f| * (|f| + |g|).invOfZeroSetEqEmpty hzero_empty
  have hh_apply (x : X) : h x = |f x| * (|f x| + |g x|)⁻¹ := rfl
  have hhIcc (x : X) : 0 ≤ h x ∧ h x ≤ 1 := by
    rw [hh_apply]
    refine ⟨mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hpos x).le), ?_⟩
    calc |f x| * (|f x| + |g x|)⁻¹
      _ ≤ (|f x| + |g x|) * (|f x| + |g x|)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
            (inv_nonneg.mpr (hpos x).le)
      _ = 1 := mul_inv_cancel₀ (hne x)
  rw [areBaireOneCompletelySeparated_iff_exists_zero_one]
  refine ⟨h, ⟨1, fun x ↦ abs_le.mpr ⟨by linarith [(hhIcc x).1], (hhIcc x).2⟩⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_, hhIcc⟩
  · rw [hh_apply, BaireOneMap.mem_zeroSet_iff.mp hx, abs_zero, zero_mul]
  · have hgx : g x = 0 := BaireOneMap.mem_zeroSet_iff.mp hx
    have hfx_ne : |f x| ≠ 0 := by simpa only [hgx, abs_zero, add_zero] using hne x
    rw [hh_apply, hgx, abs_zero, add_zero, mul_inv_cancel₀ hfx_ne]

/-- **Zero-Set Characterization of Complete Separation in $B_1(X)$**: two subsets `A` and `B` of a
topological space `X` are completely separated by $B_1(X)$ if and only if they are contained in
disjoint zero sets in `BaireOneMap.zeroSets X`. -/
theorem areBaireOneCompletelySeparated_iff_exists_disjoint_zeroSets {A B : Set X} :
    AreBaireOneCompletelySeparated A B ↔
      ∃ Z₁ ∈ BaireOneMap.zeroSets X, ∃ Z₂ ∈ BaireOneMap.zeroSets X,
        A ⊆ Z₁ ∧ B ⊆ Z₂ ∧ Disjoint Z₁ Z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨Z₁, hZ₁, Z₂, hZ₂, hA, hB, hdisj⟩ ↦
    (areBaireOneCompletelySeparated_of_mem_zeroSets_disjoint hZ₁ hZ₂ hdisj).mono hA hB⟩
  obtain ⟨f, _, hA, hB, _⟩ := areBaireOneCompletelySeparated_iff_exists_zero_one.mp h
  refine ⟨{x : X | f x ≤ 1 / 3}, BaireOneMap.setOf_le_mem_zeroSets f (1 / 3),
    {x : X | 2 / 3 ≤ f x}, BaireOneMap.setOf_ge_mem_zeroSets f (2 / 3),
    fun x hx ↦ ?_, fun x hx ↦ ?_, Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · change f x ≤ 1 / 3
    rw [hA x hx]
    norm_num
  · change (2 / 3 : ℝ) ≤ f x
    rw [hB x hx]
    norm_num
  · simp only [mem_ofPred_eq] at hx₁ hx₂
    linarith

end DisjointZeroSets

end CompleteSeparation

end Papers.arxiv_1811_07606
