module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomek Bartoszynski, Saharon Shelah, "A note
   on small sets of reals", arXiv:1805.02703v1, https://arxiv.org/abs/1805.02703v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1805_02703.Defs

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Topology.Instances.CantorSpace

/-!
# Representation and Small* Decomposition of Null Sets in Cantor Space

Prefix-cylinder characterization of `cantorUniformMeasure`-null sets in Cantor space `ℕ → Bool`
and Bartoszyński's decomposition of every measure-zero set into a union of two small$^\star$ sets,
formalizing the preliminary results in Bartoszyński and Shelah, *"A note on small sets of reals"*
(`arXiv:1805.02703v1`), unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1805_02703.mem_cantorNullSets_iff_exists_seq`: a set $X \subseteq 2^\omega$ has
  `cantorUniformMeasure` zero iff there exists $F : \forall n,\ \mathrm{Finset}\ (2^n)$ with
  $\sum_n |F_n| / 2^n < \infty$ covering $X$ infinitely often on initial segments.
- `Papers.arxiv_1805_02703.bartoszynski_null_decomposition`: every null set $X \in \mathcal{N}$
  is covered by the union of two small$^\star$ block-limsup sets on interleaved intervals
  $[n_k, n_{k+1})$ and $[m_k, m_{k+1})$ with $n_k < m_k < n_{k+1}$.
- `Papers.arxiv_1805_02703.exists_eq_union_smallStarSets_of_mem_cantorNullSets`: every null set
  is equal to a union of two small$^\star$ sets.
- `Papers.arxiv_1805_02703.idealSum_smallStarSets_eq_cantorNullSets`,
  `Papers.arxiv_1805_02703.idealSum_smallSets_eq_cantorNullSets`,
  `Papers.arxiv_1805_02703.idealSum_smallStarSets_eq_idealSum_smallSets`: the ideal-sum
  identities $\mathcal{S}^\star \oplus \mathcal{S}^\star = \mathcal{S} \oplus \mathcal{S} =
  \mathcal{N}$.
- `Papers.arxiv_1805_02703.singleton_mem_cantorNullSets`,
  `Papers.arxiv_1805_02703.evenZeroCantorSet`,
  `Papers.arxiv_1805_02703.evenZeroCantorSet_mem_cantorNullSets`,
  `Papers.arxiv_1805_02703.not_countable_evenZeroCantorSet`: concrete countable and uncountable
  witnesses in $\mathcal{N} = \mathcal{S}^\star \oplus \mathcal{S}^\star$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1805.02703v1`, Section 1 Theorem 3 and Section 2 lines 228–370):
- Theorem 3 (`main.tex:215-219`) and Theorem 5 (`main.tex:276-283`):
  `idealSum_smallStarSets_eq_cantorNullSets`, `idealSum_smallSets_eq_cantorNullSets`,
  `idealSum_smallStarSets_eq_idealSum_smallSets`.
- Lemma 4 (`main.tex:141-148`, `233-272`): `mem_cantorNullSets_iff_exists_seq`.
- Theorem 6 (`main.tex:285-369`): `bartoszynski_null_decomposition`,
  `exists_eq_union_smallStarSets_of_mem_cantorNullSets`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Function Topology

namespace Papers.arxiv_1805_02703

/-! ### Prefix-cylinder characterization of Cantor measure-zero sets -/

private lemma exists_prefix_wordCylinder_subset_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {z : ℕ → Bool} (hz : z ∈ U) :
    ∃ n : ℕ, PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ z i) ⊆ U := by
  have hmem : U ∈ 𝓝 z := hU.mem_nhds hz
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, t, ht_nhds, htU⟩ := hmem
  let N := I.sup id + 1
  refine ⟨N, fun y hy ↦ htU fun i hi ↦ ?_⟩
  have hi_lt : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have h1 := PiNat.mem_wordCylinder_iff.mp hy i (by rw [List.length_ofFn]; exact hi_lt)
  rw [List.getElem_ofFn] at h1
  rw [h1]
  exact mem_of_mem_nhds (ht_nhds i)

private lemma cantorUniformMeasure_wordCylinder (w : List Bool) :
    cantorUniformMeasure (PiNat.wordCylinder w) = (2⁻¹ : ℝ≥0∞) ^ w.length := by
  let f : ∀ _ : Finset.range w.length, Bool := fun i ↦ w[i.1]'(Finset.mem_range.mp i.2)
  have hcyl : PiNat.wordCylinder w =
      MeasureTheory.cylinder (Finset.range w.length)
        (({f} : Finset (∀ _ : Finset.range w.length, Bool)) :
          Set (∀ _ : Finset.range w.length, Bool)) := by
    ext x
    simp only [PiNat.mem_wordCylinder_iff, MeasureTheory.mem_cylinder, Finset.coe_singleton,
      Set.mem_singleton_iff, funext_iff, Subtype.forall, Finset.mem_range, f]
    rfl
  rw [hcyl, cantorUniformMeasure_cylinder_finset, Finset.card_singleton, Nat.cast_one,
    one_mul, Finset.card_range]

/-- Minimal finite binary words whose cylinder is contained in `U`. -/
private def minimalCoverWords (U : Set (ℕ → Bool)) : Set (List Bool) :=
  {w : List Bool | PiNat.wordCylinder w ⊆ U ∧
    ∀ v : List Bool, v <+: w → v ≠ w → ¬ PiNat.wordCylinder v ⊆ U}

private lemma pairwiseDisjoint_minimalCoverWords (U : Set (ℕ → Bool)) :
    (minimalCoverWords U).PairwiseDisjoint PiNat.wordCylinder := by
  intro w₁ hw₁ w₂ hw₂ hne
  rw [Function.onFun, PiNat.disjoint_wordCylinder_iff]
  rintro (h12 | h21)
  · exact hw₂.2 w₁ h12 hne hw₁.1
  · exact hw₁.2 w₂ h21 hne.symm hw₂.1

private lemma eq_of_isPrefix_of_length_eq {α : Type*} {v w : List α} (h : v <+: w)
    (hlen : v.length = w.length) : v = w := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.length_append, Nat.left_eq_add] at hlen
  rw [List.length_eq_zero_iff.mp hlen, List.append_nil]

private lemma exists_mem_minimalCoverWords_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    {z : ℕ → Bool} (hz : z ∈ U) :
    ∃ w ∈ minimalCoverWords U, z ∈ PiNat.wordCylinder w := by
  classical
  have hex : ∃ m : ℕ, PiNat.wordCylinder (List.ofFn fun i : Fin m ↦ z i) ⊆ U :=
    exists_prefix_wordCylinder_subset_of_isOpen hU hz
  let m₀ : ℕ := Nat.find hex
  let w : List Bool := List.ofFn fun i : Fin m₀ ↦ z i
  refine ⟨w, ⟨Nat.find_spec hex, ?_⟩, ?_⟩
  · intro v hv hne hvU
    have hv_le : v.length ≤ m₀ := by simpa [w] using hv.length_le
    have hv_lt : v.length < m₀ := lt_of_le_of_ne hv_le fun hlen ↦
      hne (eq_of_isPrefix_of_length_eq hv (by simpa [w] using hlen))
    have hv_eq : v = List.ofFn fun i : Fin v.length ↦ z i := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      obtain ⟨t, hvt⟩ := hv
      have hiw : i < w.length := by simpa [w] using lt_of_lt_of_le hi₁ hv_le
      have hget : w[i]'hiw = v[i]'hi₁ := by
        simp only [← hvt]
        exact List.getElem_append_left hi₁
      have hwget : w[i]'hiw = z i := by simp [w]
      rw [← hget, hwget, List.getElem_ofFn]
    rw [hv_eq] at hvU
    exact Nat.find_min hex hv_lt hvU
  · exact PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by simp [w]

private lemma biUnion_minimalCoverWords_eq {U : Set (ℕ → Bool)} (hU : IsOpen U) :
    (⋃ w ∈ minimalCoverWords U, PiNat.wordCylinder w) = U := by
  refine Subset.antisymm (iUnion₂_subset fun w hw ↦ hw.1) fun z hz ↦ ?_
  obtain ⟨w, hw, hzw⟩ := exists_mem_minimalCoverWords_of_isOpen hU hz
  exact mem_iUnion₂.mpr ⟨w, hw, hzw⟩

private lemma length_gt_of_wordCylinder_subset {U : Set (ℕ → Bool)} {n : ℕ}
    (hμ : cantorUniformMeasure U < (2⁻¹ : ℝ≥0∞) ^ (n + 1)) {w : List Bool}
    (hw : PiNat.wordCylinder w ⊆ U) : n < w.length := by
  by_contra hle
  push Not at hle
  have hpow : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ (2⁻¹ : ℝ≥0∞) ^ w.length :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hmeas : (2⁻¹ : ℝ≥0∞) ^ w.length ≤ cantorUniformMeasure U := by
    rw [← cantorUniformMeasure_wordCylinder w]
    exact measure_mono hw
  exact not_lt_of_ge (hpow.trans hmeas) hμ

private lemma summable_two_inv_pow_succ : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) := by
  have h1 : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) =
      fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n * (2⁻¹ : ℝ) := by funext n; ring
  exact h1 ▸ summable_geometric_two.mul_right _

private noncomputable def levelMinimalFinset (U : Set (ℕ → Bool)) (k : ℕ) :
    Finset (Fin k → Bool) := by
  classical
  exact Finset.univ.filter fun s : Fin k → Bool ↦ List.ofFn s ∈ minimalCoverWords U

private lemma mem_levelMinimalFinset_iff {U : Set (ℕ → Bool)} {k : ℕ} {s : Fin k → Bool} :
    s ∈ levelMinimalFinset U k ↔ List.ofFn s ∈ minimalCoverWords U := by
  classical
  simp [levelMinimalFinset]

private lemma sum_levelMinimalFinset_le {U : Set (ℕ → Bool)} {n : ℕ}
    (hμ : cantorUniformMeasure U ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((levelMinimalFinset U k).card : ℝ) / (2 : ℝ) ^ k ≤
      (2⁻¹ : ℝ) ^ (n + 1) := by
  classical
  let S : Finset (Σ k : ℕ, Fin k → Bool) := (Finset.range K).sigma (levelMinimalFinset U)
  have hdisj : (S : Set (Σ k : ℕ, Fin k → Bool)).PairwiseDisjoint
      (fun p ↦ PiNat.wordCylinder (List.ofFn p.2)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hm₁ : List.ofFn p₁.2 ∈ minimalCoverWords U :=
      mem_levelMinimalFinset_iff.mp (Finset.mem_sigma.mp hp₁).2
    have hm₂ : List.ofFn p₂.2 ∈ minimalCoverWords U :=
      mem_levelMinimalFinset_iff.mp (Finset.mem_sigma.mp hp₂).2
    refine pairwiseDisjoint_minimalCoverWords U hm₁ hm₂ fun heq ↦ hne ?_
    have hk : p₁.1 = p₂.1 := by simpa using congr_arg List.length heq
    rcases p₁ with ⟨k₁, s₁⟩
    rcases p₂ with ⟨k₂, s₂⟩
    dsimp at hk
    subst hk
    exact Sigma.ext rfl (heq_of_eq (List.ofFn_injective heq))
  have hsub : (⋃ p ∈ S, PiNat.wordCylinder (List.ofFn p.2)) ⊆ U :=
    iUnion₂_subset fun p hp ↦ (mem_levelMinimalFinset_iff.mp (Finset.mem_sigma.mp hp).2).1
  have hmeas_sum :
      ∑ p ∈ S, cantorUniformMeasure (PiNat.wordCylinder (List.ofFn p.2)) ≤
        (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    rw [← measure_biUnion_finset hdisj fun p _ ↦ PiNat.measurableSet_wordCylinder _]
    exact (measure_mono hsub).trans hμ
  have hsigma :
      ∑ p ∈ S, cantorUniformMeasure (PiNat.wordCylinder (List.ofFn p.2)) =
        ENNReal.ofReal
          (∑ k ∈ Finset.range K, ((levelMinimalFinset U k).card : ℝ) / (2 : ℝ) ^ k) := by
    rw [Finset.sum_sigma, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [cantorUniformMeasure_wordCylinder, List.length_ofFn]
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← inv_pow,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  rw [hsigma] at hmeas_sum
  have hrhs : (2⁻¹ : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 1)) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  rw [hrhs] at hmeas_sum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas_sum

private lemma cantorNullSets_of_exists_seq {X : Set (ℕ → Bool)}
    (F : ∀ n : ℕ, Finset (Fin n → Bool))
    (hsum : Summable (fun n ↦ ((F n).card : ℝ) / (2 : ℝ) ^ n))
    (hsub : X ⊆ {x : ℕ → Bool | ∃ᶠ n in Filter.atTop, (fun i : Fin n ↦ x i) ∈ F n}) :
    X ∈ cantorNullSets := by
  let e : ∀ n : ℕ, (∀ _ : Finset.range n, Bool) ≃ (Fin n → Bool) := fun n ↦
    { toFun := fun s i ↦ s ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun t j ↦ t ⟨j.1, Finset.mem_range.mp j.2⟩
      left_inv := fun s ↦ by funext j; rfl
      right_inv := fun t ↦ by funext i; rfl }
  let J : ∀ n : ℕ, Finset (∀ _ : Finset.range n, Bool) :=
    fun n ↦ (F n).map (e n).symm.toEmbedding
  let A : ℕ → Set (ℕ → Bool) :=
    fun n ↦ MeasureTheory.cylinder (Finset.range n) (J n : Set (∀ _ : Finset.range n, Bool))
  have hX_sub : X ⊆ Filter.limsup A Filter.atTop := by
    refine hsub.trans fun x hx ↦ ?_
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.mem_ofPred_eq, Filter.frequently_atTop] at hx
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      exists_prop]
    intro N
    obtain ⟨n, hn, hxn⟩ := hx N
    refine ⟨n, hn, ?_⟩
    simp only [A, J, MeasureTheory.mem_cylinder, Finset.mem_coe, Finset.mem_map_equiv]
    exact hxn
  have hA_null : cantorUniformMeasure (Filter.limsup A Filter.atTop) = 0 := by
    refine MeasureTheory.measure_limsup_atTop_eq_zero ?_
    have hmeas : ∀ n : ℕ, cantorUniformMeasure (A n) =
        ENNReal.ofReal (((F n).card : ℝ) / (2 : ℝ) ^ n) := fun n ↦ by
      dsimp only [A]
      rw [cantorUniformMeasure_cylinder_eq_ofReal]
      simp [J]
    simp_rw [hmeas]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  rw [mem_cantorNullSets_iff]
  exact measure_mono_null hX_sub hA_null

private lemma exists_seq_of_mem_cantorNullSets {X : Set (ℕ → Bool)} (hX : X ∈ cantorNullSets) :
    ∃ F : ∀ n : ℕ, Finset (Fin n → Bool),
      Summable (fun n ↦ ((F n).card : ℝ) / (2 : ℝ) ^ n) ∧
      X ⊆ {x : ℕ → Bool | ∃ᶠ n in Filter.atTop, (fun i : Fin n ↦ x i) ∈ F n} := by
  classical
  rw [mem_cantorNullSets_iff] at hX
  have hexU : ∀ n : ℕ, ∃ U : Set (ℕ → Bool),
      X ⊆ U ∧ IsOpen U ∧ cantorUniformMeasure U < (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (n + 1) := ENNReal.pow_pos (by norm_num) (n + 1)
    simpa [hX] using Set.exists_isOpen_lt_of_lt X ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) (hX ▸ hpos)
  choose U hXU hUopen hUmeas using hexU
  let F : ∀ k : ℕ, Finset (Fin k → Bool) := fun k ↦
    Finset.univ.filter fun s : Fin k → Bool ↦ ∃ n < k, List.ofFn s ∈ minimalCoverWords (U n)
  refine ⟨F, ?_, ?_⟩
  · refine summable_of_sum_range_le (fun k ↦ by positivity) (c := 1) fun K ↦ ?_
    have hcard_le : ∀ k ∈ Finset.range K,
        ((F k).card : ℝ) ≤ ∑ n ∈ Finset.range K, ((levelMinimalFinset (U n) k).card : ℝ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hsub_fin : F k ⊆ (Finset.range K).biUnion (fun n ↦ levelMinimalFinset (U n) k) := by
        intro s hs
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨n, hnk, hsn⟩ := hs
        exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (lt_trans hnk hk),
          mem_levelMinimalFinset_iff.mpr hsn⟩
      exact_mod_cast (Finset.card_le_card hsub_fin).trans Finset.card_biUnion_le
    calc ∑ k ∈ Finset.range K, ((F k).card : ℝ) / (2 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range K,
            (∑ n ∈ Finset.range K, ((levelMinimalFinset (U n) k).card : ℝ)) / (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k hk ↦
            div_le_div_of_nonneg_right (hcard_le k hk) (by positivity)
      _ = ∑ n ∈ Finset.range K,
            ∑ k ∈ Finset.range K, ((levelMinimalFinset (U n) k).card : ℝ) / (2 : ℝ) ^ k := by
          simp_rw [Finset.sum_div]; exact Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range K, (2⁻¹ : ℝ) ^ (n + 1) :=
          Finset.sum_le_sum fun n _ ↦ sum_levelMinimalFinset_le (le_of_lt (hUmeas n)) K
      _ ≤ 1 := by
          have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) = 1 := by
            have h1 : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) =
                fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n * (2⁻¹ : ℝ) := by funext n; ring
            rw [h1, tsum_mul_right, tsum_geometric_two]; norm_num
          rw [← hgeom]
          exact summable_two_inv_pow_succ.sum_le_tsum (Finset.range K) fun n _ ↦ by positivity
  · intro x hx
    rw [Set.mem_ofPred_eq, Filter.frequently_atTop]
    intro N
    have hxU : x ∈ ⋃ w ∈ minimalCoverWords (U N), PiNat.wordCylinder w := by
      rw [biUnion_minimalCoverWords_eq (hUopen N)]
      exact hXU N hx
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hxU
    have hlen : N < w.length := length_gt_of_wordCylinder_subset (hUmeas N) hw.1
    refine ⟨w.length, le_of_lt hlen, ?_⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨N, hlen, ?_⟩
    have hofFn : (List.ofFn fun i : Fin w.length ↦ x i) = w :=
      List.ext_getElem (by simp) fun i _ hi₂ ↦ by
        rw [List.getElem_ofFn]; exact PiNat.mem_wordCylinder_iff.mp hxw i hi₂
    rwa [hofFn]

/-- A subset $X \subseteq 2^\omega$ has `cantorUniformMeasure` zero if and only if there exists a
sequence of finite sets $F_n \subseteq 2^n$ with $\sum_n |F_n| / 2^n < \infty$ such that every
$x \in X$ satisfies $x \upharpoonright n \in F_n$ for infinitely many $n$. -/
theorem mem_cantorNullSets_iff_exists_seq {X : Set (ℕ → Bool)} :
    X ∈ cantorNullSets ↔
      ∃ F : ∀ n : ℕ, Finset (Fin n → Bool),
        Summable (fun n ↦ ((F n).card : ℝ) / (2 : ℝ) ^ n) ∧
        X ⊆ {x : ℕ → Bool | ∃ᶠ n in Filter.atTop, (fun i : Fin n ↦ x i) ∈ F n} :=
  ⟨exists_seq_of_mem_cantorNullSets, fun ⟨F, hsum, hsub⟩ ↦
    cantorNullSets_of_exists_seq F hsum hsub⟩

/-! ### Bartoszyński's decomposition of null sets into two small* sets -/

private lemma sum_Ico_le_tsum_nat_add {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f)
    {b c : ℕ} (hbc : b ≤ c) :
    ∑ i ∈ Finset.Ico b c, f i ≤ ∑' i : ℕ, f (i + b) := by
  have h1 : ∑ i ∈ Finset.range b, f i + ∑ i ∈ Finset.Ico b c, f i =
      ∑ i ∈ Finset.range c, f i := Finset.sum_range_add_sum_Ico f hbc
  have h2 : ∑ i ∈ Finset.range c, f i ≤ ∑' i : ℕ, f i :=
    hf.sum_le_tsum (Finset.range c) fun i _ ↦ hf0 i
  have h3 : ∑ i ∈ Finset.range b, f i + ∑' i : ℕ, f (i + b) = ∑' i : ℕ, f i :=
    hf.sum_add_tsum_nat_add b
  linarith

private lemma exists_gt_pow_mul_tsum_lt (f : ℕ → ℝ) (a : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℕ, a < j ∧ (2 : ℝ) ^ a * (∑' i : ℕ, f (i + j)) < δ := by
  have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ a * (∑' i : ℕ, f (i + j))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_sum_nat_add f).const_mul ((2 : ℝ) ^ a)
  have hev : ∀ᶠ j : ℕ in atTop, (2 : ℝ) ^ a * (∑' i : ℕ, f (i + j)) < δ :=
    (tendsto_order.mp htend).2 δ hδ
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨max (a + 1) N, lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left _ _),
    hN _ (le_max_right _ _)⟩

private noncomputable def nextCutoff (f : ℕ → ℝ) (a : ℕ) (δ : ℝ) (hδ : 0 < δ) : ℕ := by
  classical
  exact Nat.find (exists_gt_pow_mul_tsum_lt f a hδ)

private lemma lt_nextCutoff (f : ℕ → ℝ) (a : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    a < nextCutoff f a δ hδ := by
  classical
  exact (Nat.find_spec (exists_gt_pow_mul_tsum_lt f a hδ)).1

private lemma pow_mul_tsum_nextCutoff_lt (f : ℕ → ℝ) (a : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (2 : ℝ) ^ a * (∑' i : ℕ, f (i + nextCutoff f a δ hδ)) < δ := by
  classical
  exact (Nat.find_spec (exists_gt_pow_mul_tsum_lt f a hδ)).2

private noncomputable def nCutoff (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let mk := nextCutoff f (nCutoff f k) ((2⁻¹ : ℝ) ^ (k + 1)) (by positivity)
    nextCutoff f mk ((2⁻¹ : ℝ) ^ (k + 1)) (by positivity)

private noncomputable def mCutoff (f : ℕ → ℝ) (k : ℕ) : ℕ :=
  nextCutoff f (nCutoff f k) ((2⁻¹ : ℝ) ^ (k + 1)) (by positivity)

/-- Assignments on `[a, c)` that agree on `[a, i) = [0, i) ∩ [a, c)` with some `t ∈ F i` for some
`i ∈ [b, c)`. -/
private noncomputable def blockWitnessFinset (F : ∀ i : ℕ, Finset (Fin i → Bool)) (a b c : ℕ) :
    Finset (∀ _ : Finset.Ico a c, Bool) := by
  classical
  exact Finset.univ.filter fun s : (∀ _ : Finset.Ico a c, Bool) ↦
    ∃ i ∈ Finset.Ico b c, ∃ t ∈ F i,
      ∀ r : Finset.Ico a c, (hr : r.1 < i) → s r = t ⟨r.1, hr⟩

private lemma mem_blockWitnessFinset_iff {F : ∀ i : ℕ, Finset (Fin i → Bool)} {a b c : ℕ}
    {s : ∀ _ : Finset.Ico a c, Bool} :
    s ∈ blockWitnessFinset F a b c ↔
      ∃ i ∈ Finset.Ico b c, ∃ t ∈ F i,
        ∀ r : Finset.Ico a c, (hr : r.1 < i) → s r = t ⟨r.1, hr⟩ := by
  classical
  simp [blockWitnessFinset]

private noncomputable def prefixExtFinset {i : ℕ} (a c : ℕ) (t : Fin i → Bool) :
    Finset (∀ _ : Finset.Ico a c, Bool) := by
  classical
  exact Finset.univ.filter fun s : (∀ _ : Finset.Ico a c, Bool) ↦
    ∀ r : Finset.Ico a c, (hr : r.1 < i) → s r = t ⟨r.1, hr⟩

private lemma card_prefixExtFinset {a i c : ℕ} (hai : a ≤ i) (t : Fin i → Bool) :
    (prefixExtFinset a c t).card = 2 ^ (c - i) := by
  classical
  have hbij : (prefixExtFinset a c t).card =
      (Finset.univ : Finset (∀ _ : Finset.Ico i c, Bool)).card := by
    refine Finset.card_bij
      (fun s _ ↦ fun r : Finset.Ico i c ↦
        s ⟨r.1, Finset.mem_Ico.mpr ⟨le_trans hai (Finset.mem_Ico.mp r.2).1,
          (Finset.mem_Ico.mp r.2).2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [prefixExtFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      funext r
      by_cases hr : r.1 < i
      · rw [hs₁ r hr, hs₂ r hr]
      · have hmem : r.1 ∈ Finset.Ico i c :=
          Finset.mem_Ico.mpr ⟨le_of_not_gt hr, (Finset.mem_Ico.mp r.2).2⟩
        exact congr_fun h ⟨r.1, hmem⟩
    · intro u _
      let s : ∀ _ : Finset.Ico a c, Bool := fun r ↦
        if hr : r.1 < i then t ⟨r.1, hr⟩
        else u ⟨r.1, Finset.mem_Ico.mpr ⟨le_of_not_gt hr, (Finset.mem_Ico.mp r.2).2⟩⟩
      refine ⟨s, ?_, ?_⟩
      · simp only [prefixExtFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro r hr
        simp [s, dite_eq_left hr]
      · funext r
        have hnot : ¬ r.1 < i := not_lt_of_ge (Finset.mem_Ico.mp r.2).1
        simp [s, dite_eq_right hnot]
  rw [hbij, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
    Finset.card_univ, Fintype.card_coe, Nat.card_Ico]

private lemma card_blockWitnessFinset_div_le (F : ∀ i : ℕ, Finset (Fin i → Bool))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((blockWitnessFinset F a b c).card : ℝ) / (2 : ℝ) ^ (Finset.Ico a c).card ≤
      (2 : ℝ) ^ a * ∑ i ∈ Finset.Ico b c, ((F i).card : ℝ) / (2 : ℝ) ^ i := by
  classical
  have hsub : blockWitnessFinset F a b c ⊆
      (Finset.Ico b c).biUnion (fun i ↦ (F i).biUnion (prefixExtFinset a c)) := by
    intro s hs
    obtain ⟨i, hi, t, ht, hst⟩ := mem_blockWitnessFinset_iff.mp hs
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩⟩
    simp only [prefixExtFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hst
  have hcard_nat : (blockWitnessFinset F a b c).card ≤
      ∑ i ∈ Finset.Ico b c, (F i).card * 2 ^ (c - i) := by
    calc (blockWitnessFinset F a b c).card
        ≤ ((Finset.Ico b c).biUnion (fun i ↦ (F i).biUnion (prefixExtFinset a c))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.Ico b c, ((F i).biUnion (prefixExtFinset a c)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.Ico b c, ∑ t ∈ F i, (prefixExtFinset a c t).card :=
          Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.Ico b c, (F i).card * 2 ^ (c - i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hai : a ≤ i := le_trans hab (Finset.mem_Ico.mp hi).1
          simp_rw [card_prefixExtFinset hai, Finset.sum_const, smul_eq_mul]
  have hac : a ≤ c := le_trans hab hbc
  calc ((blockWitnessFinset F a b c).card : ℝ) / (2 : ℝ) ^ (Finset.Ico a c).card
      ≤ (∑ i ∈ Finset.Ico b c, (((F i).card : ℝ) * (2 : ℝ) ^ (c - i))) /
          (2 : ℝ) ^ (c - a) := by
        rw [Nat.card_Ico]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_nat) (by positivity)
    _ = ∑ i ∈ Finset.Ico b c,
          (((F i).card : ℝ) * (2 : ℝ) ^ (c - i)) / (2 : ℝ) ^ (c - a) := Finset.sum_div _ _ _
    _ = ∑ i ∈ Finset.Ico b c, (2 : ℝ) ^ a * (((F i).card : ℝ) / (2 : ℝ) ^ i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hic : i ≤ c := le_of_lt (Finset.mem_Ico.mp hi).2
        rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
        calc ((F i).card : ℝ) * (2 : ℝ) ^ (c - i) * (2 : ℝ) ^ i
            = ((F i).card : ℝ) * ((2 : ℝ) ^ (c - i) * (2 : ℝ) ^ i) := by ring
          _ = ((F i).card : ℝ) * (2 : ℝ) ^ c := by rw [← pow_add, Nat.sub_add_cancel hic]
          _ = ((F i).card : ℝ) * ((2 : ℝ) ^ a * (2 : ℝ) ^ (c - a)) := by
              rw [← pow_add, Nat.add_sub_of_le hac]
          _ = (2 : ℝ) ^ a * ((F i).card : ℝ) * (2 : ℝ) ^ (c - a) := by ring
    _ = (2 : ℝ) ^ a * ∑ i ∈ Finset.Ico b c, ((F i).card : ℝ) / (2 : ℝ) ^ i := by
        rw [Finset.mul_sum]

private lemma restrict_mem_blockWitnessFinset {F : ∀ i : ℕ, Finset (Fin i → Bool)}
    {a b c i : ℕ} {x : ℕ → Bool} (hi : i ∈ Finset.Ico b c)
    (hx : (fun j : Fin i ↦ x j) ∈ F i) :
    (Finset.Ico a c).restrict x ∈ blockWitnessFinset F a b c :=
  mem_blockWitnessFinset_iff.mpr ⟨i, hi, fun j : Fin i ↦ x j, hx, fun _ _ ↦ rfl⟩

private lemma exists_mem_interleaved_Ico (n m : ℕ → ℕ) :
    ∀ K i : ℕ, m 0 ≤ i → i < m K →
      ∃ k < K, i ∈ Finset.Ico (m k) (n (k + 1)) ∨ i ∈ Finset.Ico (n (k + 1)) (m (k + 1)) := by
  intro K
  induction K with
  | zero => intro i h0 hi; omega
  | succ K ih =>
    intro i h0 hi
    by_cases hlt : i < m K
    · obtain ⟨k, hkK, hmem⟩ := ih i h0 hlt
      exact ⟨k, Nat.lt_succ_of_lt hkK, hmem⟩
    · refine ⟨K, Nat.lt_succ_self K, ?_⟩
      by_cases hlt' : i < n (K + 1)
      · exact Or.inl (Finset.mem_Ico.mpr ⟨le_of_not_gt hlt, hlt'⟩)
      · exact Or.inr (Finset.mem_Ico.mpr ⟨le_of_not_gt hlt', hi⟩)

/-- Bartoszyński's decomposition of Cantor null sets: for every $X \in \mathcal{N}$, there exist
interleaved strictly increasing index sequences $n_k < m_k < n_{k+1}$ and finite block families
$J_k \subseteq 2^{[n_k, n_{k+1})}$ and $J'_k \subseteq 2^{[m_k, m_{k+1})}$ whose block limsup sets
are small$^\star$ and cover $X$. -/
theorem bartoszynski_null_decomposition {X : Set (ℕ → Bool)} (hX : X ∈ cantorNullSets) :
    ∃ (n m : ℕ → ℕ)
      (J : ∀ k, Finset (∀ _ : Finset.Ico (n k) (n (k + 1)), Bool))
      (J' : ∀ k, Finset (∀ _ : Finset.Ico (m k) (m (k + 1)), Bool)),
      (∀ k, n k < m k ∧ m k < n (k + 1)) ∧
      IsSmallStar (limsupBlockSet (fun k ↦ Finset.Ico (n k) (n (k + 1))) J) ∧
      IsSmallStar (limsupBlockSet (fun k ↦ Finset.Ico (m k) (m (k + 1))) J') ∧
      X ⊆ limsupBlockSet (fun k ↦ Finset.Ico (n k) (n (k + 1))) J ∪
        limsupBlockSet (fun k ↦ Finset.Ico (m k) (m (k + 1))) J' := by
  obtain ⟨F, hF_sum, hF_sub⟩ := mem_cantorNullSets_iff_exists_seq.mp hX
  let f : ℕ → ℝ := fun i ↦ ((F i).card : ℝ) / (2 : ℝ) ^ i
  have hf0 : ∀ i, 0 ≤ f i := fun i ↦ by positivity
  let n : ℕ → ℕ := nCutoff f
  let m : ℕ → ℕ := mCutoff f
  have hnm : ∀ k, n k < m k ∧ m k < n (k + 1) := fun k ↦
    ⟨lt_nextCutoff f (n k) (by positivity), lt_nextCutoff f (m k) (by positivity)⟩
  have hn_strict : StrictMono n :=
    strictMono_nat_of_lt_succ fun k ↦ lt_trans (hnm k).1 (hnm k).2
  have hm_strict : StrictMono m :=
    strictMono_nat_of_lt_succ fun k ↦ lt_trans (hnm k).2 (hnm (k + 1)).1
  let J : ∀ k, Finset (∀ _ : Finset.Ico (n k) (n (k + 1)), Bool) :=
    fun k ↦ blockWitnessFinset F (n k) (m k) (n (k + 1))
  let J' : ∀ k, Finset (∀ _ : Finset.Ico (m k) (m (k + 1)), Bool) :=
    fun k ↦ blockWitnessFinset F (m k) (n (k + 1)) (m (k + 1))
  have hJ_sum : Summable
      (fun k ↦ ((J k).card : ℝ) / (2 : ℝ) ^ (Finset.Ico (n k) (n (k + 1))).card) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) summable_two_inv_pow_succ
    calc ((J k).card : ℝ) / (2 : ℝ) ^ (Finset.Ico (n k) (n (k + 1))).card
        ≤ (2 : ℝ) ^ n k * ∑ i ∈ Finset.Ico (m k) (n (k + 1)), f i :=
          card_blockWitnessFinset_div_le F (le_of_lt (hnm k).1) (le_of_lt (hnm k).2)
      _ ≤ (2 : ℝ) ^ n k * ∑' i : ℕ, f (i + m k) :=
          mul_le_mul_of_nonneg_left
            (sum_Ico_le_tsum_nat_add hf0 hF_sum (le_of_lt (hnm k).2)) (by positivity)
      _ ≤ (2⁻¹ : ℝ) ^ (k + 1) := le_of_lt (pow_mul_tsum_nextCutoff_lt f (n k) (by positivity))
  have hJ'_sum : Summable
      (fun k ↦ ((J' k).card : ℝ) / (2 : ℝ) ^ (Finset.Ico (m k) (m (k + 1))).card) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) summable_two_inv_pow_succ
    calc ((J' k).card : ℝ) / (2 : ℝ) ^ (Finset.Ico (m k) (m (k + 1))).card
        ≤ (2 : ℝ) ^ m k * ∑ i ∈ Finset.Ico (n (k + 1)) (m (k + 1)), f i :=
          card_blockWitnessFinset_div_le F (le_of_lt (hnm k).2) (le_of_lt (hnm (k + 1)).1)
      _ ≤ (2 : ℝ) ^ m k * ∑' i : ℕ, f (i + n (k + 1)) :=
          mul_le_mul_of_nonneg_left
            (sum_Ico_le_tsum_nat_add hf0 hF_sum (le_of_lt (hnm (k + 1)).1)) (by positivity)
      _ ≤ (2⁻¹ : ℝ) ^ (k + 1) := le_of_lt (pow_mul_tsum_nextCutoff_lt f (m k) (by positivity))
  refine ⟨n, m, J, J', hnm, ?_, ?_, ?_⟩
  · rw [isSmallStar_iff]
    exact ⟨n, J, hn_strict, hJ_sum, Subset.rfl⟩
  · rw [isSmallStar_iff]
    exact ⟨m, J', hm_strict, hJ'_sum, Subset.rfl⟩
  · intro x hx
    by_contra hx_not
    rw [Set.mem_union, not_or, mem_limsupBlockSet_iff_forall_exists,
      mem_limsupBlockSet_iff_forall_exists] at hx_not
    rcases hx_not with ⟨hnot₁, hnot₂⟩
    push Not at hnot₁ hnot₂
    obtain ⟨N₁, hN₁⟩ := hnot₁
    obtain ⟨N₂, hN₂⟩ := hnot₂
    let N := max N₁ N₂
    have hfreq := hF_sub hx
    rw [Set.mem_ofPred_eq, Filter.frequently_atTop] at hfreq
    obtain ⟨i, hiN, hxi⟩ := hfreq (m N)
    have hm0 : m 0 ≤ i := le_trans (hm_strict.monotone (Nat.zero_le N)) hiN
    have hiK : i < m (i + 1) := lt_of_lt_of_le (Nat.lt_succ_self i) (hm_strict.id_le (i + 1))
    obtain ⟨k, _, hk_mem⟩ := exists_mem_interleaved_Ico n m (i + 1) i hm0 hiK
    have hik_lt : i < m (k + 1) := by
      rcases hk_mem with hk₁ | hk₂
      · exact lt_trans (Finset.mem_Ico.mp hk₁).2 (hnm (k + 1)).1
      · exact (Finset.mem_Ico.mp hk₂).2
    have hNk : N ≤ k :=
      Nat.lt_succ_iff.mp (hm_strict.lt_iff_lt.mp (lt_of_le_of_lt hiN hik_lt))
    rcases hk_mem with hk₁ | hk₂
    · exact hN₁ k (le_trans (le_max_left _ _) hNk) (restrict_mem_blockWitnessFinset hk₁ hxi)
    · exact hN₂ k (le_trans (le_max_right _ _) hNk) (restrict_mem_blockWitnessFinset hk₂ hxi)

/-- Every Cantor measure-zero set is equal to the union of two small$^\star$ sets. -/
theorem exists_eq_union_smallStarSets_of_mem_cantorNullSets {X : Set (ℕ → Bool)}
    (hX : X ∈ cantorNullSets) :
    ∃ A ∈ smallStarSets, ∃ B ∈ smallStarSets, X = A ∪ B := by
  obtain ⟨n, m, J, J', _, hS₁, hS₂, hsub⟩ := bartoszynski_null_decomposition hX
  let A₀ := limsupBlockSet (fun k ↦ Finset.Ico (n k) (n (k + 1))) J
  let B₀ := limsupBlockSet (fun k ↦ Finset.Ico (m k) (m (k + 1))) J'
  refine ⟨X ∩ A₀, mem_smallStarSets_iff.mpr (hS₁.mono inter_subset_right),
    X ∩ B₀, mem_smallStarSets_iff.mpr (hS₂.mono inter_subset_right), ?_⟩
  rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]

/-! ### Ideal-sum identities for small* sets, small sets, and null sets -/

/-- The family sum of small$^\star$ sets with itself equals the measure-zero ideal:
$\mathcal{S}^\star \oplus \mathcal{S}^\star = \mathcal{N}$. -/
theorem idealSum_smallStarSets_eq_cantorNullSets :
    idealSum smallStarSets smallStarSets = cantorNullSets := by
  refine Subset.antisymm ?_ fun X hX ↦ ?_
  · have hsub : smallStarSets ⊆ cantorNullSets :=
      smallStarSets_subset_smallSets.trans smallSets_subset_cantorNullSets
    exact (idealSum_mono hsub hsub).trans_eq cantorNullSets_idealSum_self
  · obtain ⟨n, m, J, J', _, hS₁, hS₂, hcov⟩ := bartoszynski_null_decomposition hX
    rw [mem_idealSum_iff]
    exact ⟨limsupBlockSet (fun k ↦ Finset.Ico (n k) (n (k + 1))) J,
      mem_smallStarSets_iff.mpr hS₁,
      limsupBlockSet (fun k ↦ Finset.Ico (m k) (m (k + 1))) J',
      mem_smallStarSets_iff.mpr hS₂, hcov⟩

/-- The family sum of small sets with itself equals the measure-zero ideal:
$\mathcal{S} \oplus \mathcal{S} = \mathcal{N}$. -/
theorem idealSum_smallSets_eq_cantorNullSets :
    idealSum smallSets smallSets = cantorNullSets := by
  refine Subset.antisymm ?_ ?_
  · exact (idealSum_mono smallSets_subset_cantorNullSets smallSets_subset_cantorNullSets).trans_eq
      cantorNullSets_idealSum_self
  · rw [← idealSum_smallStarSets_eq_cantorNullSets]
    exact idealSum_mono smallStarSets_subset_smallSets smallStarSets_subset_smallSets

/-- The family sums of small$^\star$ sets and of small sets coincide:
$\mathcal{S}^\star \oplus \mathcal{S}^\star = \mathcal{S} \oplus \mathcal{S}$. -/
theorem idealSum_smallStarSets_eq_idealSum_smallSets :
    idealSum smallStarSets smallStarSets = idealSum smallSets smallSets := by
  rw [idealSum_smallStarSets_eq_cantorNullSets, idealSum_smallSets_eq_cantorNullSets]

/-! ### Non-vacuity and concrete witnesses -/

/-- Every singleton in Cantor space has `cantorUniformMeasure` zero. -/
theorem singleton_mem_cantorNullSets (x : ℕ → Bool) :
    ({x} : Set (ℕ → Bool)) ∈ cantorNullSets := by
  rw [mem_cantorNullSets_iff_exists_seq]
  refine ⟨fun n ↦ {fun i : Fin n ↦ x i}, ?_, ?_⟩
  · have hterm : (fun n : ℕ ↦ (({fun i : Fin n ↦ x i} : Finset (Fin n → Bool)).card : ℝ) /
        (2 : ℝ) ^ n) = fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n := by
      funext n; simp [one_div, inv_pow]
    exact hterm ▸ summable_geometric_two
  · intro y hy
    rw [mem_singleton_iff.mp hy, Set.mem_ofPred_eq, Filter.frequently_atTop]
    exact fun N ↦ ⟨N, le_rfl, Finset.mem_singleton_self _⟩

/-- The subset of Cantor space consisting of sequences vanishing on all even coordinates. -/
def evenZeroCantorSet : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∀ n : ℕ, x (2 * n) = false}

/-- Unfolded definition of `evenZeroCantorSet`. -/
lemma evenZeroCantorSet_def :
    evenZeroCantorSet = {x : ℕ → Bool | ∀ n : ℕ, x (2 * n) = false} := by rfl

/-- Membership characterization for `evenZeroCantorSet`. -/
@[simp, grind =]
theorem mem_evenZeroCantorSet_iff {x : ℕ → Bool} :
    x ∈ evenZeroCantorSet ↔ ∀ n : ℕ, x (2 * n) = false := by rfl

/-- The set `evenZeroCantorSet` has `cantorUniformMeasure` zero and hence decomposes as a union of
two small$^\star$ sets. -/
theorem evenZeroCantorSet_mem_cantorNullSets :
    evenZeroCantorSet ∈ cantorNullSets := by
  have hsmall : IsSmall evenZeroCantorSet := by
    let I : ℕ → Finset ℕ := fun m ↦ (Finset.Ico (m * m) ((m + 1) * (m + 1))).image (2 * ·)
    let J : ∀ m, Finset (∀ _ : I m, Bool) := fun m ↦ {fun _ ↦ false}
    rw [isSmall_iff]
    refine ⟨I, J, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      wlog hlt : a < b generalizing a b
      · exact (this hab.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)).symm
      rw [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [I, Finset.mem_image, Finset.mem_Ico] at hk₁ hk₂
      obtain ⟨r₁, ⟨_, hr₁⟩, rfl⟩ := hk₁
      obtain ⟨r₂, ⟨hr₂, _⟩, heq⟩ := hk₂
      have hsq : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hlt hlt
      omega
    · refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) summable_geometric_two
      have hcard : (I m).card = 2 * m + 1 := by
        dsimp only [I]
        rw [Finset.card_image_of_injective _ (fun x y (h : 2 * x = 2 * y) ↦ by omega),
          Nat.card_Ico]
        have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
        omega
      rw [Finset.card_singleton, Nat.cast_one, hcard, one_div, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    · intro x hx
      rw [mem_evenZeroCantorSet_iff] at hx
      rw [mem_limsupBlockSet_iff_forall_exists]
      refine fun N ↦ ⟨N, le_rfl, ?_⟩
      simp only [J, Finset.mem_singleton]
      funext r
      obtain ⟨n, _, hnr⟩ := Finset.mem_image.mp r.2
      change x r.1 = false
      exact hnr ▸ hx n
  exact hsmall.mem_cantorNullSets

/-- The measure-zero set `evenZeroCantorSet` is uncountable, witnessing that
`bartoszynski_null_decomposition` and `idealSum_smallStarSets_eq_cantorNullSets` apply to
uncountable subsets of Cantor space. -/
theorem not_countable_evenZeroCantorSet : ¬ evenZeroCantorSet.Countable := by
  intro hcount
  let φ : (ℕ → Bool) → evenZeroCantorSet := fun y ↦
    ⟨fun k ↦ if k % 2 = 0 then false else y (k / 2),
      mem_evenZeroCantorSet_iff.mpr fun _ ↦ by simp⟩
  have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦ by
    funext n
    have hn := congr_fun (congr_arg Subtype.val h) (2 * n + 1)
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simpa [φ, hmod, hdiv] using hn
  have : Countable evenZeroCantorSet := hcount.to_subtype
  obtain ⟨f, hf⟩ := @exists_surjective_nat (ℕ → Bool) ⟨fun _ ↦ false⟩ hφ_inj.countable
  obtain ⟨n, hn⟩ := hf fun k ↦ !(f k k)
  have hnn := congr_fun hn n
  cases f n n <;> simp at hnn

end Papers.arxiv_1805_02703
