module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomek Bartoszynski, Saharon Shelah, "A note
   on small sets of reals", arXiv:1805.02703v1, https://arxiv.org/abs/1805.02703v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Small Sets, Small* Sets, and Null Sets in Cantor Space

Core definitions and foundational API for Bartoszyński and Shelah, *"A note on small sets of
reals"* (`arXiv:1805.02703v1`), working on Cantor space `ℕ → Bool` equipped with the fair product
probability measure `cantorUniformMeasure` (`Measure.infinitePi` of `uniformBoolPMF.toMeasure`).

## Main declarations

- `Papers.arxiv_1805_02703.uniformBoolPMF`, `Papers.arxiv_1805_02703.cantorUniformMeasure`: the
  fair coin-flip PMF on `Bool` and fair product probability measure on `ℕ → Bool`.
- `Papers.arxiv_1805_02703.cantorNullSets`: the $\sigma$-ideal $\mathcal{N}$ of
  `cantorUniformMeasure`-null subsets of `ℕ → Bool`.
- `Papers.arxiv_1805_02703.restrictBlock`: restriction of a binary assignment on `B : Finset ℕ`
  to a subset `A ⊆ B`.
- `Papers.arxiv_1805_02703.limsupBlockSet`: the limsup set $(I_n, J_n)_{n \in \omega}$ of
  points in `ℕ → Bool` whose restriction to `I n` belongs to `J n` for infinitely many `n`.
- `Papers.arxiv_1805_02703.IsSmallBlockSeq`, `Papers.arxiv_1805_02703.IsPartition`: pairwise
  disjointness + summability condition and partition of `ℕ` into nonempty finite sets.
- `Papers.arxiv_1805_02703.IsSmall`, `Papers.arxiv_1805_02703.smallSets`,
  `Papers.arxiv_1805_02703.IsSmallStar`, `Papers.arxiv_1805_02703.smallStarSets`: small sets
  ($\mathcal{S}$) and small$^\star$ sets ($\mathcal{S}^\star$).
- `Papers.arxiv_1805_02703.idealSum`, `Papers.arxiv_1805_02703.idealIter`,
  `Papers.arxiv_1805_02703.idealClosure`: the family sum $\mathcal{A} \oplus \mathcal{B}$ and
  iterated ideal closure $\mathcal{A} \cup (\mathcal{A} \oplus \mathcal{A}) \cup \dots$.
- `Papers.arxiv_1805_02703.smallStarSets_subset_smallSets`,
  `Papers.arxiv_1805_02703.smallSets_subset_cantorNullSets`,
  `Papers.arxiv_1805_02703.isSmall_iff_exists_isPartition`,
  `Papers.arxiv_1805_02703.isSmallStar_iff_zero`,
  `Papers.arxiv_1805_02703.idealSum_self_of_ideal`,
  `Papers.arxiv_1805_02703.mem_idealClosure_mono`,
  `Papers.arxiv_1805_02703.mem_idealClosure_union`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.02703v1`, Section 1):
- Section 1 (`main.tex:131-136`): `cantorUniformMeasure`, `cantorNullSets`.
- Definition 1 (`main.tex:155-179`): `limsupBlockSet`, `IsSmallBlockSeq`, `IsPartition`, `IsSmall`,
  `smallSets`, `IsSmallStar`, `smallStarSets`, `isSmall_iff_exists_isPartition`,
  `isSmallStar_iff_zero`.
- Inclusion remark (`main.tex:182`): `smallStarSets_subset_smallSets`,
  `smallSets_subset_cantorNullSets`.
- Definition 2 and ideal-sum remarks (`main.tex:201-212`): `idealSum`, `idealSum_self_of_ideal`,
  `idealIter`, `idealClosure`, `mem_idealClosure_mono`, `mem_idealClosure_union`,
  `cantorNullSets_idealSum_self`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Function

namespace Papers.arxiv_1805_02703

/-! ### Restriction and transport helpers on finite coordinate blocks -/

/-- Restriction of an assignment `s : ∀ _ : B, Bool` to a subblock `A ⊆ B`. -/
@[expose] def restrictBlock {A B : Finset ℕ} (hAB : A ⊆ B) (s : ∀ _ : B, Bool) :
    ∀ _ : A, Bool :=
  fun i ↦ s ⟨i.1, hAB i.2⟩

lemma restrictBlock_def {A B : Finset ℕ} (hAB : A ⊆ B) (s : ∀ _ : B, Bool) :
    restrictBlock hAB s = fun i ↦ s ⟨i.1, hAB i.2⟩ := rfl

@[simp, grind =]
theorem restrictBlock_apply {A B : Finset ℕ} (hAB : A ⊆ B) (s : ∀ _ : B, Bool) (i : A) :
    restrictBlock hAB s i = s ⟨i.1, hAB i.2⟩ := rfl

@[simp]
theorem restrictBlock_comp_restrict {A B : Finset ℕ} (hAB : A ⊆ B) (x : ℕ → Bool) :
    restrictBlock hAB (B.restrict x) = A.restrict x := rfl

@[simp]
theorem restrictBlock_restrictBlock {A B C : Finset ℕ} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (s : ∀ _ : C, Bool) :
    restrictBlock hAB (restrictBlock hBC s) = restrictBlock (hAB.trans hBC) s := rfl

/-- Transport a `Finset (∀ _ : A, Bool)` along an equality `A = B`. -/
@[expose] def castBlockFinset {A B : Finset ℕ} (h : A = B)
    (J : Finset (∀ _ : A, Bool)) : Finset (∀ _ : B, Bool) :=
  h ▸ J

@[simp]
theorem card_castBlockFinset {A B : Finset ℕ} (h : A = B) (J : Finset (∀ _ : A, Bool)) :
    (castBlockFinset h J).card = J.card := by
  subst h; rfl

@[simp]
theorem restrict_mem_castBlockFinset {A B : Finset ℕ} (h : A = B)
    (J : Finset (∀ _ : A, Bool)) (x : ℕ → Bool) :
    B.restrict x ∈ castBlockFinset h J ↔ A.restrict x ∈ J := by
  subst h; rfl

/-! ### Measure zero sets in Cantor space -/

/-- Fair coin-flip `PMF` on `Bool` assigning probability $1/2$ to both `false` and `true`. -/
@[expose] noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

lemma uniformBoolPMF_def :
    uniformBoolPMF = PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
      (by rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) :=
  rfl

@[simp, grind =]
theorem uniformBoolPMF_apply (b : Bool) : uniformBoolPMF b = 2⁻¹ := by
  rw [uniformBoolPMF_def, PMF.ofFintype_apply]

/-- The standard fair product probability measure on Cantor space `ℕ → Bool`, assigning measure
$2^{-|s|}$ to each basic cylinder determined on a finite coordinate set `s`. -/
@[expose] noncomputable def cantorUniformMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformBoolPMF.toMeasure

lemma cantorUniformMeasure_def :
    cantorUniformMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformBoolPMF.toMeasure := rfl

/-- `cantorUniformMeasure` is a Borel probability measure on `ℕ → Bool`. -/
@[expose] instance instIsProbabilityMeasureCantorUniform :
    IsProbabilityMeasure cantorUniformMeasure := by
  rw [cantorUniformMeasure_def]
  infer_instance

/-- The collection $\mathcal{N}$ of all `cantorUniformMeasure`-null subsets of Cantor
space `ℕ → Bool`. -/
@[expose] def cantorNullSets : Set (Set (ℕ → Bool)) :=
  {X : Set (ℕ → Bool) | cantorUniformMeasure X = 0}

lemma cantorNullSets_def :
    cantorNullSets = {X : Set (ℕ → Bool) | cantorUniformMeasure X = 0} := rfl

@[simp, grind =]
theorem mem_cantorNullSets_iff {X : Set (ℕ → Bool)} :
    X ∈ cantorNullSets ↔ cantorUniformMeasure X = 0 := Iff.rfl

/-- The empty set has measure zero. -/
theorem empty_mem_cantorNullSets : (∅ : Set (ℕ → Bool)) ∈ cantorNullSets := by
  simp

/-- Subsets of measure zero sets have measure zero. -/
theorem mem_cantorNullSets_mono {X Y : Set (ℕ → Bool)} (hXY : X ⊆ Y)
    (hY : Y ∈ cantorNullSets) : X ∈ cantorNullSets :=
  measure_mono_null hXY hY

/-- Finite unions of measure zero sets have measure zero. -/
theorem mem_cantorNullSets_union {X Y : Set (ℕ → Bool)}
    (hX : X ∈ cantorNullSets) (hY : Y ∈ cantorNullSets) : X ∪ Y ∈ cantorNullSets :=
  measure_union_null hX hY

/-- Countable unions of measure zero sets have measure zero. -/
theorem mem_cantorNullSets_iUnion {ι : Type*} [Countable ι] {X : ι → Set (ℕ → Bool)}
    (hX : ∀ i, X i ∈ cantorNullSets) : (⋃ i, X i) ∈ cantorNullSets :=
  measure_iUnion_null hX

/-- The whole Cantor space does not have measure zero. -/
theorem univ_notMem_cantorNullSets : (Set.univ : Set (ℕ → Bool)) ∉ cantorNullSets := by
  simp [mem_cantorNullSets_iff]

/-! ### Block cylinder sequences, small sets, and small* sets -/

/-- The limsup set $(I_n, J_n)_{n \in \omega}$ of sequences $x \in 2^\omega$ such that
$x \upharpoonright I_n \in J_n$ for infinitely many $n$. -/
@[expose] def limsupBlockSet (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool)) :
    Set (ℕ → Bool) :=
  Filter.limsup (fun n ↦ MeasureTheory.cylinder (I n) (J n : Set (∀ _ : I n, Bool)))
    Filter.atTop

lemma limsupBlockSet_def (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool)) :
    limsupBlockSet I J =
      Filter.limsup (fun n ↦ MeasureTheory.cylinder (I n) (J n : Set (∀ _ : I n, Bool)))
        Filter.atTop := rfl

@[simp, grind =]
theorem mem_limsupBlockSet_iff {I : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)}
    {x : ℕ → Bool} :
    x ∈ limsupBlockSet I J ↔ ∃ᶠ n in Filter.atTop, (I n).restrict x ∈ J n := by
  rw [limsupBlockSet_def, Filter.limsup_eq_iInf_iSup_of_nat]
  simp [Filter.frequently_atTop, MeasureTheory.mem_cylinder]

/-- A point belongs to `limsupBlockSet I J` iff the set of matching indices is infinite. -/
theorem mem_limsupBlockSet_iff_infinite {I : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)}
    {x : ℕ → Bool} :
    x ∈ limsupBlockSet I J ↔ {n : ℕ | (I n).restrict x ∈ J n}.Infinite := by
  rw [mem_limsupBlockSet_iff, Set.infinite_iff_exists_gt, Filter.frequently_atTop]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨b, hb, hpb⟩ := h (a + 1)
    exact ⟨b, hpb, by omega⟩
  · obtain ⟨b, hpb, hab⟩ := h a
    exact ⟨b, le_of_lt hab, hpb⟩

/-- A point belongs to `limsupBlockSet I J` iff for every $N$ there exists $n \ge N$ with
$x \upharpoonright I_n \in J_n$. -/
theorem mem_limsupBlockSet_iff_forall_exists {I : ℕ → Finset ℕ}
    {J : ∀ n, Finset (∀ _ : I n, Bool)} {x : ℕ → Bool} :
    x ∈ limsupBlockSet I J ↔ ∀ N : ℕ, ∃ n ≥ N, (I n).restrict x ∈ J n := by
  rw [mem_limsupBlockSet_iff, Filter.frequently_atTop]

/-- Conditions (a)–(d) for a witnessing sequence `(I, J)`: the finite sets `I n` are pairwise
disjoint and $\sum_{n} |J_n| / 2^{|I_n|} < \infty$. -/
@[expose] def IsSmallBlockSeq (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool)) : Prop :=
  Pairwise (Disjoint on I) ∧
    Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (I n).card)

lemma isSmallBlockSeq_def (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool)) :
    IsSmallBlockSeq I J =
      (Pairwise (Disjoint on I) ∧
        Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (I n).card)) := rfl

@[simp, grind =]
theorem isSmallBlockSeq_iff {I : ℕ → Finset ℕ} {J : ∀ n, Finset (∀ _ : I n, Bool)} :
    IsSmallBlockSeq I J ↔
      Pairwise (Disjoint on I) ∧
        Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (I n).card) := Iff.rfl

/-- The coordinate blocks of a small block sequence are pairwise disjoint. -/
theorem IsSmallBlockSeq.pairwise_disjoint {I : ℕ → Finset ℕ}
    {J : ∀ n, Finset (∀ _ : I n, Bool)} (h : IsSmallBlockSeq I J) :
    Pairwise (Disjoint on I) := h.1

/-- The relative cylinder densities `|J n| / 2 ^ |I n|` of a small block sequence are summable. -/
theorem IsSmallBlockSeq.summable {I : ℕ → Finset ℕ}
    {J : ∀ n, Finset (∀ _ : I n, Bool)} (h : IsSmallBlockSeq I J) :
    Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (I n).card) := h.2

/-- A sequence `I : ℕ → Finset ℕ` is a partition of `ℕ` into nonempty finite sets. -/
@[expose] def IsPartition (I : ℕ → Finset ℕ) : Prop :=
  Pairwise (Disjoint on I) ∧ (∀ n, (I n).Nonempty) ∧ (∀ k : ℕ, ∃ n, k ∈ I n)

lemma isPartition_def (I : ℕ → Finset ℕ) :
    IsPartition I =
      (Pairwise (Disjoint on I) ∧ (∀ n, (I n).Nonempty) ∧ (∀ k : ℕ, ∃ n, k ∈ I n)) := rfl

@[simp, grind =]
theorem isPartition_iff {I : ℕ → Finset ℕ} :
    IsPartition I ↔
      Pairwise (Disjoint on I) ∧ (∀ n, (I n).Nonempty) ∧ (∀ k : ℕ, ∃ n, k ∈ I n) := Iff.rfl

/-- Distinct blocks of a partition of `ℕ` are disjoint. -/
theorem IsPartition.pairwise_disjoint {I : ℕ → Finset ℕ} (hI : IsPartition I) :
    Pairwise (Disjoint on I) := hI.1

/-- Every block of a partition `I` of `ℕ` is nonempty. -/
theorem IsPartition.nonempty {I : ℕ → Finset ℕ} (hI : IsPartition I) (n : ℕ) :
    (I n).Nonempty := hI.2.1 n

/-- Every natural number belongs to some block of a partition `I` of `ℕ`. -/
theorem IsPartition.exists_mem {I : ℕ → Finset ℕ} (hI : IsPartition I) (k : ℕ) :
    ∃ n, k ∈ I n := hI.2.2 k

/-- Each natural number belongs to at most one block of a partition `I` of `ℕ`. -/
theorem IsPartition.eq_of_mem {I : ℕ → Finset ℕ} (hI : IsPartition I) {k n m : ℕ}
    (hn : k ∈ I n) (hm : k ∈ I m) : n = m := by
  by_contra hne
  exact Finset.disjoint_left.mp (hI.1 hne) hn hm

/-- Under `cantorUniformMeasure`, a cylinder determined by `J ⊆ 2^s` has measure
`|J| / 2^{|s|}`. -/
theorem cantorUniformMeasure_cylinder_finset (s : Finset ℕ) (J : Finset (∀ _ : s, Bool)) :
    cantorUniformMeasure (MeasureTheory.cylinder s (J : Set (∀ _ : s, Bool))) =
      (J.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ s.card := by
  classical
  have hmap :
      cantorUniformMeasure (MeasureTheory.cylinder s (J : Set (∀ _ : s, Bool))) =
        (Measure.pi fun _ : s ↦ uniformBoolPMF.toMeasure)
          (J : Set (∀ _ : s, Bool)) := by
    rw [MeasureTheory.cylinder, ← Measure.map_apply (Finset.measurable_restrict s)
      J.finite_toSet.measurableSet, cantorUniformMeasure_def, Measure.infinitePi_map_restrict]
  rw [hmap]
  have hcoe : (J : Set (∀ _ : s, Bool)) = ⋃ f ∈ J, ({f} : Set (∀ _ : s, Bool)) := by
    ext f; simp
  have hsum : (Measure.pi fun _ : s ↦ uniformBoolPMF.toMeasure)
        (J : Set (∀ _ : s, Bool)) =
      ∑ f ∈ J, (Measure.pi fun _ : s ↦ uniformBoolPMF.toMeasure) {f} := by
    rw [hcoe, measure_biUnion_finset]
    · intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    · intro b _
      exact measurableSet_singleton b
  rw [hsum]
  have hpt : ∀ f : (∀ _ : s, Bool),
      (Measure.pi fun _ : s ↦ uniformBoolPMF.toMeasure) {f} =
        (2⁻¹ : ℝ≥0∞) ^ s.card := by
    intro f
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    have hconst : ∀ i : s, uniformBoolPMF.toMeasure {f i} = (2⁻¹ : ℝ≥0∞) :=
      fun i ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformBoolPMF_apply]
    simp [hconst, Finset.prod_const]
  simp_rw [hpt, Finset.sum_const, nsmul_eq_mul]

/-- Real-valued cylinder measure formula. -/
theorem cantorUniformMeasure_cylinder_eq_ofReal (s : Finset ℕ) (J : Finset (∀ _ : s, Bool)) :
    cantorUniformMeasure (MeasureTheory.cylinder s (J : Set (∀ _ : s, Bool))) =
      ENNReal.ofReal ((J.card : ℝ) / (2 : ℝ) ^ s.card) := by
  rw [cantorUniformMeasure_cylinder_finset, div_eq_mul_inv,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← inv_pow,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_num

/-- Every `limsupBlockSet I J` with `IsSmallBlockSeq I J` has `cantorUniformMeasure` zero. -/
theorem limsupBlockSet_mem_cantorNullSets {I : ℕ → Finset ℕ}
    {J : ∀ n, Finset (∀ _ : I n, Bool)} (hIJ : IsSmallBlockSeq I J) :
    limsupBlockSet I J ∈ cantorNullSets := by
  rw [mem_cantorNullSets_iff, limsupBlockSet_def]
  refine MeasureTheory.measure_limsup_atTop_eq_zero ?_
  have htsum_eq :
      ∑' n, cantorUniformMeasure (MeasureTheory.cylinder (I n) (J n : Set (∀ _ : I n, Bool))) =
        ENNReal.ofReal (∑' n, ((J n).card : ℝ) / (2 : ℝ) ^ (I n).card) := by
    simp_rw [cantorUniformMeasure_cylinder_eq_ofReal]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hIJ.summable).symm
  rw [htsum_eq]
  exact ENNReal.ofReal_ne_top

/-- A subset $X \subseteq 2^\omega$ is *small* ($X \in \mathcal{S}$) if there exist pairwise
disjoint finite sets $I_n \subset \mathbb{N}$ and $J_n \subseteq 2^{I_n}$ with
$\sum_n |J_n|/2^{|I_n|} < \infty$ such that $X \subseteq (I_n, J_n)_{n \in \omega}$. -/
@[expose] def IsSmall (X : Set (ℕ → Bool)) : Prop :=
  ∃ (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool)),
    IsSmallBlockSeq I J ∧ X ⊆ limsupBlockSet I J

lemma isSmall_def (X : Set (ℕ → Bool)) :
    IsSmall X =
      (∃ (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool)),
        IsSmallBlockSeq I J ∧ X ⊆ limsupBlockSet I J) := rfl

@[simp, grind =]
theorem isSmall_iff {X : Set (ℕ → Bool)} :
    IsSmall X ↔
      ∃ (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool)),
        IsSmallBlockSeq I J ∧ X ⊆ limsupBlockSet I J := Iff.rfl

/-- The family $\mathcal{S}$ of small subsets of Cantor space. -/
@[expose] def smallSets : Set (Set (ℕ → Bool)) := {X | IsSmall X}

lemma smallSets_def : smallSets = {X | IsSmall X} := rfl

@[simp, grind =]
theorem mem_smallSets_iff {X : Set (ℕ → Bool)} : X ∈ smallSets ↔ IsSmall X := Iff.rfl

/-- Any subset of a small set in Cantor space is small. -/
theorem IsSmall.mono {X Y : Set (ℕ → Bool)} (hXY : X ⊆ Y) (hY : IsSmall Y) : IsSmall X := by
  obtain ⟨I, J, hIJ, hsub⟩ := hY
  exact ⟨I, J, hIJ, hXY.trans hsub⟩

/-- Every small subset of Cantor space has `cantorUniformMeasure` zero. -/
theorem IsSmall.mem_cantorNullSets {X : Set (ℕ → Bool)} (hX : IsSmall X) :
    X ∈ cantorNullSets := by
  obtain ⟨I, J, hIJ, hsub⟩ := hX
  exact mem_cantorNullSets_mono hsub (limsupBlockSet_mem_cantorNullSets hIJ)

/-- Every small set has `cantorUniformMeasure` zero ($\mathcal{S} \subseteq \mathcal{N}$). -/
theorem smallSets_subset_cantorNullSets : smallSets ⊆ cantorNullSets :=
  fun _ hX ↦ hX.mem_cantorNullSets

/-- A subset $X \subseteq 2^\omega$ is *small$^\star$* ($X \in \mathcal{S}^\star$) if it is
witnessed by disjoint intervals $I_n = [k_n, k_{n+1})$ for a strictly increasing sequence
$k : \mathbb{N} \to \mathbb{N}$. -/
@[expose] def IsSmallStar (X : Set (ℕ → Bool)) : Prop :=
  ∃ (k : ℕ → ℕ) (J : ∀ n, Finset (∀ _ : Finset.Ico (k n) (k (n + 1)), Bool)),
    StrictMono k ∧
      Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (Finset.Ico (k n) (k (n + 1))).card) ∧
      X ⊆ limsupBlockSet (fun n ↦ Finset.Ico (k n) (k (n + 1))) J

lemma isSmallStar_def (X : Set (ℕ → Bool)) :
    IsSmallStar X =
      (∃ (k : ℕ → ℕ) (J : ∀ n, Finset (∀ _ : Finset.Ico (k n) (k (n + 1)), Bool)),
        StrictMono k ∧
          Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (Finset.Ico (k n) (k (n + 1))).card) ∧
          X ⊆ limsupBlockSet (fun n ↦ Finset.Ico (k n) (k (n + 1))) J) := rfl

@[simp, grind =]
theorem isSmallStar_iff {X : Set (ℕ → Bool)} :
    IsSmallStar X ↔
      ∃ (k : ℕ → ℕ) (J : ∀ n, Finset (∀ _ : Finset.Ico (k n) (k (n + 1)), Bool)),
        StrictMono k ∧
          Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (Finset.Ico (k n) (k (n + 1))).card) ∧
          X ⊆ limsupBlockSet (fun n ↦ Finset.Ico (k n) (k (n + 1))) J := Iff.rfl

/-- The family $\mathcal{S}^\star$ of small$^\star$ subsets of Cantor space. -/
@[expose] def smallStarSets : Set (Set (ℕ → Bool)) := {X | IsSmallStar X}

lemma smallStarSets_def : smallStarSets = {X | IsSmallStar X} := rfl

@[simp, grind =]
theorem mem_smallStarSets_iff {X : Set (ℕ → Bool)} : X ∈ smallStarSets ↔ IsSmallStar X := Iff.rfl

/-- Any subset of a small$^\star$ set in Cantor space is small$^\star$. -/
theorem IsSmallStar.mono {X Y : Set (ℕ → Bool)} (hXY : X ⊆ Y) (hY : IsSmallStar Y) :
    IsSmallStar X := by
  obtain ⟨k, J, hk, hsum, hsub⟩ := hY
  exact ⟨k, J, hk, hsum, hXY.trans hsub⟩

private lemma pairwise_disjoint_Ico_of_strictMono {k : ℕ → ℕ} (hk : StrictMono k) :
    Pairwise (Disjoint on fun n ↦ Finset.Ico (k n) (k (n + 1))) := by
  intro n m hnm
  wlog hlt : n < m generalizing n m
  · exact (this hnm.symm (lt_of_le_of_ne (le_of_not_gt hlt) hnm.symm)).symm
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_Ico] at hx₁ hx₂
  have hle : k (n + 1) ≤ k m := hk.monotone (Nat.succ_le_of_lt hlt)
  omega

/-- Every small$^\star$ set is small. -/
theorem IsSmallStar.isSmall {X : Set (ℕ → Bool)} (hX : IsSmallStar X) : IsSmall X := by
  obtain ⟨k, J, hk, hsum, hsub⟩ := hX
  exact ⟨fun n ↦ Finset.Ico (k n) (k (n + 1)), J,
    ⟨pairwise_disjoint_Ico_of_strictMono hk, hsum⟩, hsub⟩

/-- Every small$^\star$ set is small ($\mathcal{S}^\star \subseteq \mathcal{S}$). -/
theorem smallStarSets_subset_smallSets : smallStarSets ⊆ smallSets :=
  fun _ hX ↦ hX.isSmall

/-! ### Partition normalization for small and small* witnesses -/

private lemma card_restrictBlock_preimage {A B : Finset ℕ} (hAB : A ⊆ B)
    (J : Finset (∀ _ : A, Bool)) :
    (Finset.univ.filter fun s : (∀ _ : B, Bool) ↦ restrictBlock hAB s ∈ J).card =
      J.card * 2 ^ (B.card - A.card) := by
  classical
  let e : (∀ _ : B, Bool) ≃ (∀ _ : A, Bool) × (∀ _ : ↥(B \ A), Bool) :=
    { toFun := fun s ↦
        (restrictBlock hAB s, restrictBlock Finset.sdiff_subset s)
      invFun := fun p i ↦
        if hi : i.1 ∈ A then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
      left_inv := fun s ↦ by
        funext i
        by_cases hi : i.1 ∈ A <;> simp [hi, restrictBlock_apply]
      right_inv := fun p ↦ by
        ext i
        · simp [restrictBlock_apply, i.2]
        · have hnot : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
          simp [restrictBlock_apply, hnot] }
  have hcard_prod :
      (Finset.univ.filter fun s : (∀ _ : B, Bool) ↦ restrictBlock hAB s ∈ J).card =
        (J ×ˢ (Finset.univ : Finset (∀ _ : ↥(B \ A), Bool))).card := by
    refine Finset.card_bij (fun s _ ↦ e s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp [e, Finset.mem_product, hs]
    · intro s₁ _ s₂ _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : restrictBlock hAB (e.symm p) = p.1 := by
        funext i
        simp [e, restrictBlock_apply, i.2]
      rwa [h1]
  rw [hcard_prod, Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_bool, Finset.card_univ, Fintype.card_coe, Finset.card_sdiff_of_subset hAB]

private lemma card_restrictBlock_preimage_div {A B : Finset ℕ} (hAB : A ⊆ B)
    (J : Finset (∀ _ : A, Bool)) :
    ((Finset.univ.filter fun s : (∀ _ : B, Bool) ↦ restrictBlock hAB s ∈ J).card : ℝ) /
        (2 : ℝ) ^ B.card =
      (J.card : ℝ) / (2 : ℝ) ^ A.card := by
  rw [card_restrictBlock_preimage hAB J]
  have hle : A.card ≤ B.card := Finset.card_le_card hAB
  have hB : B.card = A.card + (B.card - A.card) := (Nat.add_sub_cancel' hle).symm
  push_cast
  conv_lhs => rhs; rw [hB, pow_add]
  have hpos : (2 : ℝ) ^ (B.card - A.card) ≠ 0 := by positivity
  field_simp [hpos]

private lemma notMem_of_empty_of_summable {I : ℕ → Finset ℕ}
    {J : ∀ n, Finset (∀ _ : I n, Bool)}
    (hsum : Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (I n).card)) :
    ∃ N : ℕ, ∀ n ≥ N, I n = ∅ → J n = ∅ := by
  have htend := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  refine ⟨N, fun n hn hI ↦ ?_⟩
  have hdist := hN n hn
  have hIcard : (I n).card = 0 := hI ▸ Finset.card_empty
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hIcard, pow_zero, div_one] at hdist
  have hcard : (J n).card = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hdist)
  exact Finset.card_eq_zero.mp hcard

private lemma summable_of_even_and_odd {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (heven : Summable (fun k ↦ f (2 * k))) (hodd : Summable (fun k ↦ f (2 * k + 1))) :
    Summable f := by
  refine summable_of_sum_range_le hf (c := ∑' k, f (2 * k) + ∑' k, f (2 * k + 1)) fun N ↦ ?_
  have hsub : Finset.range N ⊆
      (Finset.range N).image (2 * ·) ∪ (Finset.range N).image (fun k ↦ 2 * k + 1) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨m / 2, Finset.mem_range.mpr (by omega), by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨m / 2, Finset.mem_range.mpr (by omega), by omega⟩)
  calc ∑ m ∈ Finset.range N, f m
      ≤ ∑ m ∈ (Finset.range N).image (2 * ·) ∪ (Finset.range N).image (fun k ↦ 2 * k + 1), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hf m
    _ = ∑ m ∈ (Finset.range N).image (2 * ·), f m +
          ∑ m ∈ (Finset.range N).image (fun k ↦ 2 * k + 1), f m := by
        refine Finset.sum_union (Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_)
        simp only [Finset.mem_image] at hm₁ hm₂
        obtain ⟨a, _, rfl⟩ := hm₁
        obtain ⟨b, _, hb⟩ := hm₂
        omega
    _ = ∑ k ∈ Finset.range N, f (2 * k) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega),
          Finset.sum_image (fun a _ b _ h ↦ by omega)]
    _ ≤ ∑' k, f (2 * k) + ∑' k, f (2 * k + 1) :=
        add_le_add (heven.sum_le_tsum _ fun k _ ↦ hf (2 * k))
          (hodd.sum_le_tsum _ fun k _ ↦ hf (2 * k + 1))

private lemma exists_infinite_nonempty_partition {I : ℕ → Finset ℕ}
    {J : ∀ n, Finset (∀ _ : I n, Bool)} (hdisj : Pairwise (Disjoint on I))
    (hsum : Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (I n).card))
    (hinf : {n : ℕ | (I n).Nonempty}.Infinite) :
    ∃ (I' : ℕ → Finset ℕ) (J' : ∀ n, Finset (∀ _ : I' n, Bool)),
      IsPartition I' ∧ IsSmallBlockSeq I' J' ∧ limsupBlockSet I J ⊆ limsupBlockSet I' J' := by
  classical
  let S : Set ℕ := {n : ℕ | (I n).Nonempty}
  have hS_inf : S.Infinite := hinf
  let e : ℕ → ℕ := Nat.nth (· ∈ S)
  have he_inj : Function.Injective e := Nat.nth_injective hS_inf
  have he_mem : ∀ k, e k ∈ S := fun k ↦ Nat.nth_mem_of_infinite hS_inf k
  have he_strict : StrictMono e := Nat.nth_strictMono hS_inf
  let I₁ : ℕ → Finset ℕ := fun k ↦ I (e k)
  let J₁ : ∀ k, Finset (∀ _ : I₁ k, Bool) := fun k ↦ J (e k)
  have hI₁_disj : Pairwise (Disjoint on I₁) := fun a b hab ↦ hdisj (he_inj.ne hab)
  have hI₁_ne : ∀ k, (I₁ k).Nonempty := he_mem
  have hI₁_sum : Summable (fun k ↦ ((J₁ k).card : ℝ) / (2 : ℝ) ^ (I₁ k).card) :=
    hsum.comp_injective he_inj
  have hsub₁ : limsupBlockSet I J ⊆ limsupBlockSet I₁ J₁ := by
    obtain ⟨N₀, hN₀⟩ := notMem_of_empty_of_summable hsum
    intro x hx
    rw [mem_limsupBlockSet_iff_forall_exists] at hx ⊢
    intro K
    obtain ⟨n, hn, hxn⟩ := hx (max N₀ (e K))
    have hn_ne : (I n).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hJn := hN₀ n (le_trans (le_max_left _ _) hn) hempty
      simp [hJn] at hxn
    have hnS : n ∈ S := hn_ne
    obtain ⟨k, rfl⟩ : ∃ k, e k = n := ⟨Nat.count (· ∈ S) n, Nat.nth_count hnS⟩
    have hk : K ≤ k := he_strict.le_iff_le.mp (le_trans (le_max_right _ _) hn)
    exact ⟨k, hk, hxn⟩
  let U : Set ℕ := {m : ℕ | ∀ k, m ∉ I₁ k}
  by_cases hU_fin : U.Finite
  · let I' : ℕ → Finset ℕ := fun k ↦ if k = 0 then I₁ 0 ∪ hU_fin.toFinset else I₁ k
    have hsub0 : I₁ 0 ⊆ I' 0 := by simp [I']
    let J' : ∀ k, Finset (∀ _ : I' k, Bool) := fun k ↦
      if hk : k = 0 then
        castBlockFinset (show I' 0 = I' k from by rw [hk])
          (Finset.univ.filter fun s : (∀ _ : I' 0, Bool) ↦ restrictBlock hsub0 s ∈ J₁ 0)
      else
        castBlockFinset (show I₁ k = I' k from by simp [I', hk]) (J₁ k)
    have hdisj' : Pairwise (Disjoint on I') := by
      intro a b hab
      wlog ha : a = 0 generalizing a b
      · by_cases hb : b = 0
        · exact (this hab.symm hb).symm
        · simp only [Function.onFun, I', ha, hb, ↓reduceIte]
          exact hI₁_disj hab
      subst ha
      have hb : b ≠ 0 := hab.symm
      simp only [Function.onFun, I', ↓reduceIte, hb, Finset.disjoint_union_left]
      refine ⟨hI₁_disj hab, Finset.disjoint_left.mpr fun m hmU hmb ↦ ?_⟩
      exact (hU_fin.mem_toFinset.mp hmU) b hmb
    refine ⟨I', J', ⟨hdisj', ?_, ?_⟩, ⟨hdisj', ?_⟩, ?_⟩
    · intro k
      by_cases hk : k = 0
      · subst hk; simp [I', (hI₁_ne 0).inl]
      · simp [I', hk, hI₁_ne k]
    · intro m
      by_cases hm : m ∈ U
      · exact ⟨0, by simp [I', hU_fin.mem_toFinset.mpr hm]⟩
      · simp only [U, Set.mem_ofPred_eq, not_forall, not_not] at hm
        obtain ⟨k, hk⟩ := hm
        refine ⟨k, ?_⟩
        by_cases hk0 : k = 0
        · subst hk0; simp [I', hk]
        · simp [I', hk0, hk]
    · have hterm_eq : ∀ k,
          ((J' (k + 1)).card : ℝ) / (2 : ℝ) ^ (I' (k + 1)).card =
            ((J₁ (k + 1)).card : ℝ) / (2 : ℝ) ^ (I₁ (k + 1)).card := fun k ↦ by
        have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
        have hIeq : I₁ (k + 1) = I' (k + 1) := by simp [I']
        have hcard : (J' (k + 1)).card = (J₁ (k + 1)).card := by
          simp only [J', dite_eq_right hk, card_castBlockFinset]
        rw [hcard, ← hIeq]
      rw [← summable_nat_add_iff 1] at hI₁_sum ⊢
      exact hI₁_sum.congr fun k ↦ (hterm_eq k).symm
    · refine hsub₁.trans fun x hx ↦ ?_
      rw [mem_limsupBlockSet_iff_forall_exists] at hx ⊢
      intro N
      obtain ⟨k, hk, hxk⟩ := hx (max N 1)
      have hk0 : k ≠ 0 := by omega
      refine ⟨k, le_trans (le_max_left _ _) hk, ?_⟩
      simp only [J', dite_eq_right hk0, restrict_mem_castBlockFinset]
      exact hxk
  · have hU_inf : U.Infinite := hU_fin
    let u : ℕ → ℕ := Nat.nth (· ∈ U)
    have hu_inj : Function.Injective u := Nat.nth_injective hU_inf
    have hu_mem : ∀ k, u k ∈ U := fun k ↦ Nat.nth_mem_of_infinite hU_inf k
    let I' : ℕ → Finset ℕ := fun n ↦ if n % 2 = 0 then I₁ (n / 2) else {u (n / 2)}
    let J' : ∀ n, Finset (∀ _ : I' n, Bool) := fun n ↦
      if hn : n % 2 = 0 then
        castBlockFinset (show I₁ (n / 2) = I' n from by simp [I', hn]) (J₁ (n / 2))
      else ∅
    have hdisj' : Pairwise (Disjoint on I') := by
      intro a b hab
      rw [Function.onFun]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · simp only [I', ha, ↓reduceIte, hb]
        exact hI₁_disj fun hdiv ↦ hab (by omega)
      · simp only [I', ha, ↓reduceIte, hb, show ¬(1 : ℕ) = 0 by omega,
          Finset.disjoint_singleton_right]
        exact hu_mem (b / 2) (a / 2)
      · simp only [I', ha, hb, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte,
          Finset.disjoint_singleton_left]
        exact hu_mem (a / 2) (b / 2)
      · simp only [I', ha, hb, show ¬(1 : ℕ) = 0 by omega, ↓reduceIte, Finset.disjoint_singleton]
        intro h
        exact hab (by have := hu_inj h; omega)
    refine ⟨I', J', ⟨hdisj', ?_, ?_⟩, ⟨hdisj', ?_⟩, ?_⟩
    · intro n
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · simp [I', hn, hI₁_ne]
      · simp [I', hn]
    · intro m
      by_cases hm : m ∈ U
      · refine ⟨2 * Nat.count (· ∈ U) m + 1, ?_⟩
        have hmod : (2 * Nat.count (· ∈ U) m + 1) % 2 = 1 := by omega
        have hdiv : (2 * Nat.count (· ∈ U) m + 1) / 2 = Nat.count (· ∈ U) m := by omega
        simp [I', hmod, hdiv, u, Nat.nth_count hm]
      · simp only [U, Set.mem_ofPred_eq, not_forall, not_not] at hm
        obtain ⟨k, hk⟩ := hm
        refine ⟨2 * k, ?_⟩
        simp [I', hk]
    · refine summable_of_even_and_odd (fun n ↦ by positivity) ?_ ?_
      · have heven : ∀ k,
            ((J' (2 * k)).card : ℝ) / (2 : ℝ) ^ (I' (2 * k)).card =
              ((J₁ k).card : ℝ) / (2 : ℝ) ^ (I₁ k).card := fun k ↦ by
          have hmod : (2 * k) % 2 = 0 := by omega
          have hdiv : (2 * k) / 2 = k := by omega
          have hIeq : I₁ k = I' (2 * k) := by simp [I', hmod, hdiv]
          have hcard : (J' (2 * k)).card = (J₁ k).card := by
            simp only [J', dite_eq_left hmod, card_castBlockFinset]
            exact congr_arg (fun m ↦ (J₁ m).card) hdiv
          rw [hcard, ← hIeq]
        simpa [heven] using hI₁_sum
      · have hodd : ∀ k,
            ((J' (2 * k + 1)).card : ℝ) / (2 : ℝ) ^ (I' (2 * k + 1)).card = 0 := by
          intro k
          simp [J']
        simp_rw [hodd]
        exact summable_zero
    · refine hsub₁.trans fun x hx ↦ ?_
      rw [mem_limsupBlockSet_iff_forall_exists] at hx ⊢
      intro N
      obtain ⟨k, hk, hxk⟩ := hx N
      refine ⟨2 * k, by omega, ?_⟩
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simp only [J', dite_eq_left hmod, restrict_mem_castBlockFinset]
      exact (congr_arg (fun m ↦ (I₁ m).restrict x ∈ J₁ m) hdiv).mpr hxk

/-- Without loss of generality, a small set admits a witnessing sequence `(I, J)` where
`{I n : n ∈ ℕ}` is a partition of `ℕ` into nonempty finite sets. -/
theorem isSmall_iff_exists_isPartition {X : Set (ℕ → Bool)} :
    IsSmall X ↔
      ∃ (I : ℕ → Finset ℕ) (J : ∀ n, Finset (∀ _ : I n, Bool)),
        IsPartition I ∧ IsSmallBlockSeq I J ∧ X ⊆ limsupBlockSet I J := by
  refine ⟨?_, fun ⟨I, J, _, hIJ, hsub⟩ ↦ ⟨I, J, hIJ, hsub⟩⟩
  rintro ⟨I, J, ⟨hdisj, hsum⟩, hsub⟩
  by_cases hinf : {n : ℕ | (I n).Nonempty}.Infinite
  · obtain ⟨I', J', hpart, hIJ', hsub'⟩ := exists_infinite_nonempty_partition hdisj hsum hinf
    exact ⟨I', J', hpart, hIJ', hsub.trans hsub'⟩
  · obtain ⟨N₀, hN₀⟩ := notMem_of_empty_of_summable hsum
    rw [Set.not_infinite] at hinf
    let N₁ := hinf.toFinset.sup id + 1
    have hX_empty : X = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨n, hn, hxn⟩ := (mem_limsupBlockSet_iff_forall_exists.mp (hsub hx)) (max N₀ N₁)
      have hIn_empty : I n = ∅ := by
        by_contra hne
        have hn_mem : n ∈ hinf.toFinset :=
          hinf.mem_toFinset.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hle : n ≤ hinf.toFinset.sup id := Finset.le_sup (f := id) hn_mem
        omega
      rw [hN₀ n (le_trans (le_max_left _ _) hn) hIn_empty] at hxn
      simp at hxn
    subst hX_empty
    refine ⟨fun n ↦ {n}, fun _ ↦ ∅, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, Set.empty_subset _⟩
    · intro a b hab; simp [Function.onFun, hab]
    · intro n; exact Finset.singleton_nonempty n
    · intro k; exact ⟨k, Finset.mem_singleton_self k⟩
    · intro a b hab; simp [Function.onFun, hab]
    · simp

/-- Without loss of generality, a small$^\star$ witness `k` can be chosen with `k 0 = 0`. -/
theorem isSmallStar_iff_zero {X : Set (ℕ → Bool)} :
    IsSmallStar X ↔
      ∃ (k : ℕ → ℕ) (J : ∀ n, Finset (∀ _ : Finset.Ico (k n) (k (n + 1)), Bool)),
        k 0 = 0 ∧ StrictMono k ∧
          Summable (fun n ↦ ((J n).card : ℝ) / (2 : ℝ) ^ (Finset.Ico (k n) (k (n + 1))).card) ∧
          X ⊆ limsupBlockSet (fun n ↦ Finset.Ico (k n) (k (n + 1))) J := by
  refine ⟨?_, fun ⟨k, J, _, hk, hsum, hsub⟩ ↦ ⟨k, J, hk, hsum, hsub⟩⟩
  rintro ⟨k, J, hk, hsum, hsub⟩
  rcases eq_or_ne (k 0) 0 with hk0 | hk0
  · exact ⟨k, J, hk0, hk, hsum, hsub⟩
  · let k' : ℕ → ℕ := fun n ↦ match n with | 0 => 0 | m + 1 => k m
    let J' : ∀ n, Finset (∀ _ : Finset.Ico (k' n) (k' (n + 1)), Bool) := fun n ↦
      match n with
      | 0 => ∅
      | m + 1 => J m
    refine ⟨k', J', rfl, ?_, ?_, ?_⟩
    · refine strictMono_nat_of_lt_succ fun n ↦ ?_
      cases n with
      | zero => exact Nat.pos_of_ne_zero hk0
      | succ m => exact hk (Nat.lt_succ_self m)
    · rw [← summable_nat_add_iff 1]
      exact hsum
    · intro x hx
      rw [mem_limsupBlockSet_iff_forall_exists]
      intro N
      obtain ⟨m, hm, hxm⟩ := (mem_limsupBlockSet_iff_forall_exists.mp (hsub hx)) N
      exact ⟨m + 1, Nat.le_succ_of_le hm, hxm⟩

/-! ### Ideal sum operation $\mathcal{A} \oplus \mathcal{B}$ -/

/-- The family sum $\mathcal{A} \oplus \mathcal{B} = \{X : \exists a \in \mathcal{A},\ \exists b \in
\mathcal{B},\ X \subseteq a \cup b\}$. -/
@[expose] def idealSum {α : Type*} (𝒜 ℬ : Set (Set α)) : Set (Set α) :=
  {X : Set α | ∃ a ∈ 𝒜, ∃ b ∈ ℬ, X ⊆ a ∪ b}

lemma idealSum_def {α : Type*} (𝒜 ℬ : Set (Set α)) :
    idealSum 𝒜 ℬ = {X : Set α | ∃ a ∈ 𝒜, ∃ b ∈ ℬ, X ⊆ a ∪ b} := rfl

@[simp, grind =]
theorem mem_idealSum_iff {α : Type*} {𝒜 ℬ : Set (Set α)} {X : Set α} :
    X ∈ idealSum 𝒜 ℬ ↔ ∃ a ∈ 𝒜, ∃ b ∈ ℬ, X ⊆ a ∪ b := Iff.rfl

/-- The family sum `idealSum` is monotone in both set-family arguments. -/
theorem idealSum_mono {α : Type*} {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (Set α)}
    (h𝒜 : 𝒜₁ ⊆ 𝒜₂) (hℬ : ℬ₁ ⊆ ℬ₂) : idealSum 𝒜₁ ℬ₁ ⊆ idealSum 𝒜₂ ℬ₂ := by
  rintro X ⟨a, ha, b, hb, hsub⟩
  exact ⟨a, h𝒜 ha, b, hℬ hb, hsub⟩

/-- A set family `𝒜` is contained in `idealSum 𝒜 ℬ` whenever `ℬ` is nonempty. -/
theorem subset_idealSum_left {α : Type*} {𝒜 ℬ : Set (Set α)} (hℬ : ℬ.Nonempty) :
    𝒜 ⊆ idealSum 𝒜 ℬ := by
  obtain ⟨b, hb⟩ := hℬ
  exact fun X hX ↦ ⟨X, hX, b, hb, Set.subset_union_left⟩

/-- A set family `ℬ` is contained in `idealSum 𝒜 ℬ` whenever `𝒜` is nonempty. -/
theorem subset_idealSum_right {α : Type*} {𝒜 ℬ : Set (Set α)} (h𝒜 : 𝒜.Nonempty) :
    ℬ ⊆ idealSum 𝒜 ℬ := by
  obtain ⟨a, ha⟩ := h𝒜
  exact fun X hX ↦ ⟨a, ha, X, hX, Set.subset_union_right⟩

/-- If $\mathcal{J}$ is a (nonempty, downward-closed, union-closed) ideal, then
$\mathcal{J} \oplus \mathcal{J} = \mathcal{J}$. -/
theorem idealSum_self_of_ideal {α : Type*} {𝒥 : Set (Set α)}
    (hne : 𝒥.Nonempty)
    (hsub : ∀ ⦃A B : Set α⦄, A ⊆ B → B ∈ 𝒥 → A ∈ 𝒥)
    (hunion : ∀ ⦃A B : Set α⦄, A ∈ 𝒥 → B ∈ 𝒥 → A ∪ B ∈ 𝒥) :
    idealSum 𝒥 𝒥 = 𝒥 := by
  refine Set.Subset.antisymm ?_ (subset_idealSum_left hne)
  rintro X ⟨a, ha, b, hb, hX⟩
  exact hsub hX (hunion ha hb)

/-- The measure-zero ideal satisfies $\mathcal{N} \oplus \mathcal{N} = \mathcal{N}$. -/
theorem cantorNullSets_idealSum_self : idealSum cantorNullSets cantorNullSets = cantorNullSets :=
  idealSum_self_of_ideal ⟨∅, empty_mem_cantorNullSets⟩
    (fun _ _ ↦ mem_cantorNullSets_mono) (fun _ _ ↦ mem_cantorNullSets_union)

/-- The family sum `idealSum` is associative. -/
theorem idealSum_assoc {α : Type*} (𝒜 ℬ 𝒞 : Set (Set α)) :
    idealSum (idealSum 𝒜 ℬ) 𝒞 = idealSum 𝒜 (idealSum ℬ 𝒞) := by
  ext X
  simp only [mem_idealSum_iff]
  constructor
  · rintro ⟨u, ⟨a, ha, b, hb, hu⟩, c, hc, hX⟩
    exact ⟨a, ha, b ∪ c, ⟨b, hb, c, hc, Subset.rfl⟩,
      hX.trans ((Set.union_subset_union_left c hu).trans_eq (Set.union_assoc a b c))⟩
  · rintro ⟨a, ha, v, ⟨b, hb, c, hc, hv⟩, hX⟩
    exact ⟨a ∪ b, ⟨a, ha, b, hb, Subset.rfl⟩, c, hc,
      hX.trans ((Set.union_subset_union_right a hv).trans_eq (Set.union_assoc a b c).symm)⟩

/-- Iterated family sum: `idealIter 𝒜 0 = 𝒜` and `idealIter 𝒜 (n + 1) = idealIter 𝒜 n ⊕ 𝒜`. -/
@[expose] def idealIter {α : Type*} (𝒜 : Set (Set α)) : ℕ → Set (Set α)
  | 0 => 𝒜
  | n + 1 => idealSum (idealIter 𝒜 n) 𝒜

@[simp]
theorem idealIter_zero {α : Type*} (𝒜 : Set (Set α)) : idealIter 𝒜 0 = 𝒜 := rfl

@[simp]
theorem idealIter_succ {α : Type*} (𝒜 : Set (Set α)) (n : ℕ) :
    idealIter 𝒜 (n + 1) = idealSum (idealIter 𝒜 n) 𝒜 := rfl

/-- Addition law for iterated family sums:
`idealIter 𝒜 (m + n + 1) = idealIter 𝒜 m ⊕ idealIter 𝒜 n`. -/
theorem idealIter_add {α : Type*} (𝒜 : Set (Set α)) (m n : ℕ) :
    idealIter 𝒜 (m + n + 1) = idealSum (idealIter 𝒜 m) (idealIter 𝒜 n) := by
  induction n with
  | zero => simp [idealIter]
  | succ n ih =>
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, idealIter_succ, ih, idealSum_assoc,
      ← idealIter_succ]

/-- The union $\mathcal{A} \cup (\mathcal{A} \oplus \mathcal{A}) \cup
(\mathcal{A} \oplus \mathcal{A} \oplus \mathcal{A}) \cup \dots$ generated by `𝒜`. -/
@[expose] def idealClosure {α : Type*} (𝒜 : Set (Set α)) : Set (Set α) :=
  ⋃ n : ℕ, idealIter 𝒜 n

lemma idealClosure_def {α : Type*} (𝒜 : Set (Set α)) :
    idealClosure 𝒜 = ⋃ n : ℕ, idealIter 𝒜 n := rfl

@[simp, grind =]
theorem mem_idealClosure_iff {α : Type*} {𝒜 : Set (Set α)} {X : Set α} :
    X ∈ idealClosure 𝒜 ↔ ∃ n : ℕ, X ∈ idealIter 𝒜 n := by
  simp [idealClosure_def]

/-- Every set in `𝒜` belongs to `idealClosure 𝒜`. -/
theorem subset_idealClosure {α : Type*} (𝒜 : Set (Set α)) : 𝒜 ⊆ idealClosure 𝒜 :=
  fun _ hX ↦ mem_idealClosure_iff.mpr ⟨0, hX⟩

/-- Whenever `𝒜` is nonempty, `∅` belongs to `idealClosure 𝒜`. -/
theorem empty_mem_idealClosure {α : Type*} {𝒜 : Set (Set α)} (h𝒜 : 𝒜.Nonempty) :
    (∅ : Set α) ∈ idealClosure 𝒜 := by
  obtain ⟨a, ha⟩ := h𝒜
  exact mem_idealClosure_iff.mpr ⟨1, a, ha, a, ha, Set.empty_subset _⟩

/-- `idealClosure 𝒜` is downward closed under inclusion. -/
theorem mem_idealClosure_mono {α : Type*} {𝒜 : Set (Set α)} {X Y : Set α}
    (hXY : X ⊆ Y) (hY : Y ∈ idealClosure 𝒜) : X ∈ idealClosure 𝒜 := by
  obtain ⟨n, hn⟩ := mem_idealClosure_iff.mp hY
  cases n with
  | zero => exact mem_idealClosure_iff.mpr ⟨1, Y, hn, Y, hn, hXY.trans Set.subset_union_left⟩
  | succ m =>
    obtain ⟨u, hu, a, ha, hYu⟩ := hn
    exact mem_idealClosure_iff.mpr ⟨m + 1, u, hu, a, ha, hXY.trans hYu⟩

/-- `idealClosure 𝒜` is closed under binary unions. -/
theorem mem_idealClosure_union {α : Type*} {𝒜 : Set (Set α)} {X Y : Set α}
    (hX : X ∈ idealClosure 𝒜) (hY : Y ∈ idealClosure 𝒜) : X ∪ Y ∈ idealClosure 𝒜 := by
  obtain ⟨m, hm⟩ := mem_idealClosure_iff.mp hX
  obtain ⟨n, hn⟩ := mem_idealClosure_iff.mp hY
  refine mem_idealClosure_iff.mpr ⟨m + n + 1, ?_⟩
  rw [idealIter_add]
  exact ⟨X, hm, Y, hn, Subset.rfl⟩

/-- When `𝒜` is nonempty, `idealClosure 𝒜` satisfies `J ⊕ J = J`. -/
theorem idealClosure_idealSum_self {α : Type*} {𝒜 : Set (Set α)} (h𝒜 : 𝒜.Nonempty) :
    idealSum (idealClosure 𝒜) (idealClosure 𝒜) = idealClosure 𝒜 :=
  idealSum_self_of_ideal ⟨∅, empty_mem_idealClosure h𝒜⟩
    (fun _ _ ↦ mem_idealClosure_mono) (fun _ _ ↦ mem_idealClosure_union)

/-! ### Concrete positive and negative witnesses -/

/-- The empty set is small$^\star$. -/
theorem empty_mem_smallStarSets : (∅ : Set (ℕ → Bool)) ∈ smallStarSets :=
  ⟨id, fun _ ↦ ∅, strictMono_id, by simp, Set.empty_subset _⟩

/-- The constant empty-Finset sequence is not a partition. -/
theorem not_isPartition_const_empty : ¬ IsPartition (fun _ : ℕ ↦ (∅ : Finset ℕ)) := by
  intro h
  exact (h.nonempty 0).ne_empty rfl

/-- Selecting all assignments on every singleton coordinate block does not form a small sequence. -/
theorem not_isSmallBlockSeq_full :
    ¬ IsSmallBlockSeq (fun n : ℕ ↦ ({n} : Finset ℕ)) (fun _ ↦ Finset.univ) := by
  rintro ⟨_, hsum⟩
  have hterm : ∀ n : ℕ, ((Finset.univ : Finset (∀ _ : ({n} : Finset ℕ), Bool)).card : ℝ) /
      (2 : ℝ) ^ ({n} : Finset ℕ).card = 1 := fun n ↦ by
    simp [Finset.card_univ, Fintype.card_pi, Finset.card_singleton]
  simp_rw [hterm] at hsum
  have hzero := hsum.tendsto_atTop_zero
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hzero
  norm_num at h1

end Papers.arxiv_1805_02703
