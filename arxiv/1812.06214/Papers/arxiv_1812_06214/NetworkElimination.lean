module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gheorghe Craciun, Jiaxin Jin, Polly Y. Yu,
   "An efficient characterization of complex-balanced, detailed-balanced, and weakly reversible
   systems", arXiv:1812.06214v4, https://arxiv.org/abs/1812.06214. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_06214.MassActionSystems

import Mathlib.Tactic.NormNum

/-!
# Mass-Action Virtual-Source Elimination and Deficiency Reduction

This module formalizes virtual-source elimination on Euclidean mass-action systems, preservation of
weak reversibility and reversibility, no-new-nodes realization theorems over source complexes, and
exact deficiency reduction by `1` under virtual-source elimination from Gheorghe Craciun, Jiaxin
Jin, and Polly Y. Yu, *An Efficient Characterization of Complex-Balanced, Detailed-Balanced, and
Weakly Reversible Systems* (`arXiv:1812.06214v4`):

1. **Outgoing rate sums and virtual-source elimination**: total outgoing rate `outRate` and the
   explicit redirected mass-action system `eliminateVirtualSource`, deleting a virtual source `y*`
   from `V_G`, redirecting reaction pairs `u → y* → v` (`u ≠ v`) with rate increment
   `k_{u → y*} (k_{y* → v} / outRate M y*)`, and preserving `DynamicallyEquiv`.
2. **Preservation of weak reversibility and reversibility, and no-new-nodes theorems**: simple-path
   shortcutting across `y*`, preservation of `IsWeaklyReversible` and `IsReversible`, isolated
   non-source complex deletion `eraseIsolatedComplex`, and characterizations of dynamical
   equivalence to weakly reversible or reversible systems using only source complexes
   `V_{G'} ⊆ V_s`.
3. **Deficiency reduction under virtual-source elimination**: invariance of linkage-class count
   `ℓ_{G'} = ℓ_G` and stoichiometric subspace `S_{G'} = S_G`, positive deficiency bound
   `1 ≤ δ_G`, and exact deficiency drop `δ_{G'} = δ_G - 1`, illustrated on
   `twoTargetWeaklyReversibleMAS`.

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

* `MassActionSystem.outRate`, `MassActionSystem.outRate_pos_iff_mem_sourceComplexes`,
  `MassActionSystem.eliminateVirtualSource`, `MassActionSystem.eliminateVirtualSource_rate_of_ne`,
  `MassActionSystem.mem_reactions_eliminateVirtualSource_iff`,
  `MassActionSystem.dynamicallyEquiv_eliminateVirtualSource`
* `MassActionSystem.reflTransGen_reactions_eliminateVirtualSource`,
  `MassActionSystem.isWeaklyReversible_eliminateVirtualSource`,
  `MassActionSystem.isReversible_eliminateVirtualSource`, `MassActionSystem.eraseIsolatedComplex`,
  `MassActionSystem.exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_sourceComplexes`,
  `MassActionSystem.exists_dynamicallyEquiv_isReversible_iff_subset_sourceComplexes`
* `MassActionSystem.numLinkageClasses_eliminateVirtualSource`,
  `MassActionSystem.stoichiometricSubspace_eliminateVirtualSource`,
  `MassActionSystem.stoichiometricRank_eliminateVirtualSource`,
  `MassActionSystem.one_le_deficiency_of_isVirtualSource`,
  `MassActionSystem.deficiency_eliminateVirtualSource_add_one`,
  `MassActionSystem.deficiency_eliminateVirtualSource`,
  `MassActionSystem.isVirtualSource_twoTargetWeaklyReversibleMAS_sqY5`,
  `MassActionSystem.isVirtualSource_twoTargetWeaklyReversibleMAS_sqY6`,
  `MassActionSystem.deficiency_eliminateVirtualSource_twoTargetWeaklyReversibleMAS_sqY5`

## Source correspondence (`arXiv:1812.06214v4`)

* Section 4 (Theorem 4.8): `outRate`, `eliminateVirtualSource`,
  `eliminateVirtualSource_rate_of_ne`, `mem_reactions_eliminateVirtualSource_iff`,
  `dynamicallyEquiv_eliminateVirtualSource`, `reflTransGen_reactions_eliminateVirtualSource`,
  `isWeaklyReversible_eliminateVirtualSource`, `eraseIsolatedComplex`,
  `exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_sourceComplexes`.
* Section 4 (Theorem 4.10): `isReversible_eliminateVirtualSource`,
  `isReversible_eraseIsolatedComplex`,
  `exists_dynamicallyEquiv_isReversible_iff_subset_sourceComplexes`.
* Section 4.1 (Theorem 4.12): `numLinkageClasses_eliminateVirtualSource`,
  `stoichiometricSubspace_eliminateVirtualSource`, `stoichiometricRank_eliminateVirtualSource`,
  `one_le_deficiency_of_isVirtualSource`, `deficiency_eliminateVirtualSource_add_one`,
  `deficiency_eliminateVirtualSource`, `isVirtualSource_twoTargetWeaklyReversibleMAS_sqY5`,
  `deficiency_eliminateVirtualSource_twoTargetWeaklyReversibleMAS_sqY5`.
-/

public section

namespace Papers.arxiv_1812_06214

open Finset Function Relation ReactionNetwork

namespace MassActionSystem

/-! ### Total outgoing rate and explicit virtual-source elimination -/

section Elimination
variable {n : ℕ}

/-- Total outgoing rate constant sum `∑_{y ∈ V_G} k_{y₀ → y}` from a vector `y₀ ∈ ℝⁿ`. -/
@[expose] noncomputable def outRate (M : MassActionSystem n) (y₀ : Fin n → ℝ) : ℝ :=
  ∑ y ∈ M.network.complexes, M.rate y₀ y

/-- Definitional expansion of `MassActionSystem.outRate`. -/
theorem outRate_def (M : MassActionSystem n) (y₀ : Fin n → ℝ) :
    M.outRate y₀ = ∑ y ∈ M.network.complexes, M.rate y₀ y := rfl

/-- Total outgoing rate at any vector `y₀ ∈ ℝⁿ` is nonnegative. -/
theorem outRate_nonneg (M : MassActionSystem n) (y₀ : Fin n → ℝ) : 0 ≤ M.outRate y₀ :=
  Finset.sum_nonneg fun y _ ↦ M.rate_nonneg y₀ y

/-- If `y₀` is not a source complex of `M.network`, its total outgoing rate vanishes. -/
theorem outRate_eq_zero_of_not_mem_sourceComplexes {M : MassActionSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ M.network.sourceComplexes) : M.outRate y₀ = 0 := by
  rw [outRate_def]
  exact Finset.sum_eq_zero fun y _ ↦
    M.rate_eq_zero_of_notMem (M.network.not_mem_reactions_left_of_not_mem_sourceComplexes hy₀ y)

/-- If `y₀` is not a complex of `M.network`, its total outgoing rate vanishes. -/
theorem outRate_eq_zero_of_not_mem_complexes {M : MassActionSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ M.network.complexes) : M.outRate y₀ = 0 :=
  M.outRate_eq_zero_of_not_mem_sourceComplexes fun hsrc ↦
    hy₀ (M.network.sourceComplexes_subset_complexes hsrc)

/-- Total outgoing rate at `y₀` is strictly positive iff `y₀ ∈ M.network.sourceComplexes`. -/
@[simp, grind =] theorem outRate_pos_iff_mem_sourceComplexes {M : MassActionSystem n}
    {y₀ : Fin n → ℝ} : 0 < M.outRate y₀ ↔ y₀ ∈ M.network.sourceComplexes := by
  refine ⟨fun hpos ↦ by_contra fun hnot ↦ ?_, fun hmem ↦ ?_⟩
  · rw [M.outRate_eq_zero_of_not_mem_sourceComplexes hnot] at hpos
    exact lt_irrefl 0 hpos
  · obtain ⟨y', hy'⟩ := ReactionNetwork.mem_sourceComplexes.mp hmem
    rw [outRate_def]
    exact lt_of_lt_of_le (M.rate_pos hy')
      (Finset.single_le_sum (fun y _ ↦ M.rate_nonneg y₀ y) (M.network.snd_mem_complexes hy'))

/-- Every virtual source `y₀` of `M` has strictly positive total outgoing rate. -/
theorem IsVirtualSource.outRate_pos {M : MassActionSystem n} {y₀ : Fin n → ℝ}
    (h : M.IsVirtualSource y₀) : 0 < M.outRate y₀ :=
  M.outRate_pos_iff_mem_sourceComplexes.mpr h.mem_sourceComplexes

/-- Decomposes `M.netReactionVector y₀` as `(∑_{y ∈ V_G} k_{y₀ → y} • y) - outRate M y₀ • y₀`. -/
theorem netReactionVector_eq_sum_sub_outRate_smul (M : MassActionSystem n) (y₀ : Fin n → ℝ) :
    M.netReactionVector y₀ =
      (∑ y ∈ M.network.complexes, M.rate y₀ y • y) - M.outRate y₀ • y₀ := by
  rw [netReactionVector_def, outRate_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_sub _ _ _

/-- Every virtual source `y₀` equals the convex combination
`∑_{y ∈ V_G} (k_{y₀ → y} / outRate M y₀) • y` of its outgoing target complexes. -/
theorem IsVirtualSource.eq_sum_div_outRate_smul {M : MassActionSystem n} {y₀ : Fin n → ℝ}
    (h : M.IsVirtualSource y₀) :
    y₀ = ∑ y ∈ M.network.complexes, (M.rate y₀ y / M.outRate y₀) • y := by
  have hsum : ∑ y ∈ M.network.complexes, M.rate y₀ y • y = M.outRate y₀ • y₀ :=
    sub_eq_zero.mp (M.netReactionVector_eq_sum_sub_outRate_smul y₀ ▸ h.netReactionVector_eq_zero)
  have hne : M.outRate y₀ ≠ 0 := h.outRate_pos.ne'
  calc
    y₀ = (M.outRate y₀)⁻¹ • (M.outRate y₀ • y₀) := by rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (M.outRate y₀)⁻¹ • ∑ y ∈ M.network.complexes, M.rate y₀ y • y := by rw [← hsum]
    _ = ∑ y ∈ M.network.complexes, (M.rate y₀ y / M.outRate y₀) • y := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [← mul_smul, div_eq_mul_inv, mul_comm]

private lemma sum_div_outRate_smul_sub {M : MassActionSystem n} {yStar : Fin n → ℝ}
    (hVirt : M.IsVirtualSource yStar) (z : Fin n → ℝ) :
    ∑ y ∈ M.network.complexes, (M.rate yStar y / M.outRate yStar) • (y - z) = yStar - z := by
  have hsum_one : ∑ y ∈ M.network.complexes, M.rate yStar y / M.outRate yStar = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← outRate_def]
    exact mul_inv_cancel₀ hVirt.outRate_pos.ne'
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← hVirt.eq_sum_div_outRate_smul,
    ← Finset.sum_smul, hsum_one, one_smul]

private lemma redirectedRate_pos_iff {M : MassActionSystem n} {yStar u v : Fin n → ℝ}
    [Decidable (u ≠ yStar ∧ v ≠ yStar ∧ u ≠ v)] (hVirt : M.IsVirtualSource yStar) :
    0 < (if u ≠ yStar ∧ v ≠ yStar ∧ u ≠ v then
        M.rate u v + M.rate u yStar * (M.rate yStar v / M.outRate yStar) else 0) ↔
      u ≠ yStar ∧ v ≠ yStar ∧ u ≠ v ∧
        ((u, v) ∈ M.network.reactions ∨
          ((u, yStar) ∈ M.network.reactions ∧ (yStar, v) ∈ M.network.reactions)) := by
  split_ifs with hne
  · rcases hne with ⟨hu, hv, huv⟩
    simp only [ne_eq, hu, hv, huv, not_false_eq_true, true_and]
    have hB : 0 < M.outRate yStar := hVirt.outRate_pos
    have h2_nn : 0 ≤ M.rate u yStar * (M.rate yStar v / M.outRate yStar) :=
      mul_nonneg (M.rate_nonneg u yStar) (div_nonneg (M.rate_nonneg yStar v) hB.le)
    refine ⟨fun hpos ↦ ?_, fun hor ↦ ?_⟩
    · by_cases huv_mem : (u, v) ∈ M.network.reactions
      · exact .inl huv_mem
      · right
        rw [M.rate_eq_zero_of_notMem huv_mem, zero_add] at hpos
        have hu_pos := pos_of_mul_pos_left hpos (div_nonneg (M.rate_nonneg yStar v) hB.le)
        have hdiv_pos := pos_of_mul_pos_right hpos (M.rate_nonneg u yStar)
        exact ⟨rate_pos_iff_mem_reactions.mp hu_pos,
          rate_pos_iff_mem_reactions.mp ((div_pos_iff_of_pos_right hB).mp hdiv_pos)⟩
    · rcases hor with huv_mem | ⟨huy_mem, hyv_mem⟩
      · exact add_pos_of_pos_of_nonneg (M.rate_pos huv_mem) h2_nn
      · exact add_pos_of_nonneg_of_pos (M.rate_nonneg u v)
          (mul_pos (M.rate_pos huy_mem) (div_pos (M.rate_pos hyv_mem) hB))
  · simp only [lt_irrefl, false_iff]; tauto

/-- Eliminates a virtual source `yStar` from a mass-action system `M`, deleting `yStar` from the
complex set and redirecting every reaction pair `u → yStar → v` (`u ≠ v`, `u, v ≠ yStar`) into
`u → v` with added rate constant `k_{u → yStar} (k_{yStar → v} / outRate M yStar)`. -/
@[expose] noncomputable def eliminateVirtualSource (M : MassActionSystem n) (yStar : Fin n → ℝ)
    (hVirt : M.IsVirtualSource yStar) : MassActionSystem n := by
  classical exact
    { network :=
        { complexes := M.network.complexes.erase yStar
          reactions :=
            ((M.network.complexes.erase yStar) ×ˢ (M.network.complexes.erase yStar)).filter fun e ↦
              0 < if e.1 ≠ yStar ∧ e.2 ≠ yStar ∧ e.1 ≠ e.2 then
                M.rate e.1 e.2 + M.rate e.1 yStar * (M.rate yStar e.2 / M.outRate yStar)
              else 0
          reactions_subset := fun _ he ↦ Finset.mem_product.mp (Finset.mem_filter.mp he).1
          loopless := fun _ hy ↦ by have hpos := (Finset.mem_filter.mp hy).2; simp at hpos }
      rate := fun u v ↦
        if u ≠ yStar ∧ v ≠ yStar ∧ u ≠ v then
          M.rate u v + M.rate u yStar * (M.rate yStar v / M.outRate yStar)
        else 0
      rate_pos := fun _ _ h ↦ (Finset.mem_filter.mp h).2
      rate_eq_zero_of_notMem := fun u v hnot ↦ by
        by_contra hnz
        have hnn : 0 ≤ if u ≠ yStar ∧ v ≠ yStar ∧ u ≠ v then
            M.rate u v + M.rate u yStar * (M.rate yStar v / M.outRate yStar) else 0 := by
          split_ifs
          · exact add_nonneg (M.rate_nonneg u v) (mul_nonneg (M.rate_nonneg u yStar)
              (div_nonneg (M.rate_nonneg yStar v) hVirt.outRate_pos.le))
          · exact le_rfl
        have hpos := lt_of_le_of_ne hnn (Ne.symm hnz)
        obtain ⟨hu, hv, _, hor⟩ := (redirectedRate_pos_iff hVirt).mp hpos
        have huV : u ∈ M.network.complexes :=
          hor.elim M.network.fst_mem_complexes fun h ↦ M.network.fst_mem_complexes h.1
        have hvV : v ∈ M.network.complexes :=
          hor.elim M.network.snd_mem_complexes fun h ↦ M.network.snd_mem_complexes h.2
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hu, huV⟩, Finset.mem_erase.mpr ⟨hv, hvV⟩⟩, hpos⟩) }

@[simp, grind =] theorem mem_complexes_eliminateVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hVirt : M.IsVirtualSource yStar) {y : Fin n → ℝ} :
    y ∈ (M.eliminateVirtualSource yStar hVirt).network.complexes ↔
      y ∈ M.network.complexes ∧ y ≠ yStar := by
  classical simp [eliminateVirtualSource, and_comm]

/-- As sets in `ℝⁿ`, the complexes of `M.eliminateVirtualSource yStar hVirt` equal
`V_G \ {yStar}`. -/
@[simp] theorem coe_complexes_eliminateVirtualSource (M : MassActionSystem n)
    (yStar : Fin n → ℝ) (hVirt : M.IsVirtualSource yStar) :
    ((M.eliminateVirtualSource yStar hVirt).network.complexes : Set (Fin n → ℝ)) =
      (M.network.complexes : Set (Fin n → ℝ)) \ {yStar} := by
  ext y; simp [mem_complexes_eliminateVirtualSource]

/-- Eliminating a virtual source removes `yStar` from the complex set, reducing the complex count:
`|V_{G'}| + 1 = |V_G|`. -/
theorem card_complexes_eliminateVirtualSource_add_one (M : MassActionSystem n)
    (yStar : Fin n → ℝ) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.complexes.card + 1 =
      M.network.complexes.card := by
  classical
  have heq : (M.eliminateVirtualSource yStar hVirt).network.complexes =
      M.network.complexes.erase yStar := by
    ext y; simp [mem_complexes_eliminateVirtualSource, and_comm]
  rw [heq]
  exact Finset.card_erase_add_one hVirt.mem_complexes

/-- Eliminating a virtual source reduces the number of complexes by `1`: `|V_{G'}| = |V_G| - 1`. -/
@[simp] theorem card_complexes_eliminateVirtualSource (M : MassActionSystem n)
    (yStar : Fin n → ℝ) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.complexes.card =
      M.network.complexes.card - 1 := by
  have h := M.card_complexes_eliminateVirtualSource_add_one yStar hVirt; omega

/-- Off-diagonal rate formula for `M.eliminateVirtualSource yStar hVirt` away from `yStar`. -/
theorem eliminateVirtualSource_rate_of_ne (M : MassActionSystem n) (yStar : Fin n → ℝ)
    (hVirt : M.IsVirtualSource yStar) {u v : Fin n → ℝ}
    (hu : u ≠ yStar) (hv : v ≠ yStar) (huv : u ≠ v) :
    (M.eliminateVirtualSource yStar hVirt).rate u v =
      M.rate u v + M.rate u yStar * (M.rate yStar v / M.outRate yStar) := by
  classical simp [eliminateVirtualSource, hu, hv, huv]

@[simp] theorem eliminateVirtualSource_rate_left (M : MassActionSystem n) (yStar : Fin n → ℝ)
    (hVirt : M.IsVirtualSource yStar) (v : Fin n → ℝ) :
    (M.eliminateVirtualSource yStar hVirt).rate yStar v = 0 := by
  classical simp [eliminateVirtualSource]

@[simp] theorem eliminateVirtualSource_rate_right (M : MassActionSystem n) (yStar : Fin n → ℝ)
    (hVirt : M.IsVirtualSource yStar) (u : Fin n → ℝ) :
    (M.eliminateVirtualSource yStar hVirt).rate u yStar = 0 := by
  classical simp [eliminateVirtualSource]

/-- Characterization of the reactions of `M.eliminateVirtualSource yStar hVirt`: a pair `(u, v)` is
a reaction of `G'` iff `u ≠ yStar`, `v ≠ yStar`, `u ≠ v`, and either `(u, v)` was already a
reaction of `G` or `(u, yStar)` and `(yStar, v)` were both reactions of `G`. -/
@[simp, grind =] theorem mem_reactions_eliminateVirtualSource_iff {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hVirt : M.IsVirtualSource yStar) {u v : Fin n → ℝ} :
    (u, v) ∈ (M.eliminateVirtualSource yStar hVirt).network.reactions ↔
      u ≠ yStar ∧ v ≠ yStar ∧ u ≠ v ∧
        ((u, v) ∈ M.network.reactions ∨
          ((u, yStar) ∈ M.network.reactions ∧ (yStar, v) ∈ M.network.reactions)) := by
  classical
  rw [← rate_pos_iff_mem_reactions]
  unfold eliminateVirtualSource; dsimp only
  exact redirectedRate_pos_iff hVirt

/-- Source complexes of `M.eliminateVirtualSource yStar hVirt` are contained in the source
complexes of `M`. -/
theorem sourceComplexes_eliminateVirtualSource_subset (M : MassActionSystem n)
    (yStar : Fin n → ℝ) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.sourceComplexes ⊆
      M.network.sourceComplexes := by
  intro u hu
  obtain ⟨v, huv⟩ := ReactionNetwork.mem_sourceComplexes.mp hu
  obtain ⟨_, _, _, hor⟩ := (mem_reactions_eliminateVirtualSource_iff hVirt).mp huv
  exact hor.elim (fun h ↦ ReactionNetwork.mem_sourceComplexes.mpr ⟨v, h⟩)
    fun h ↦ ReactionNetwork.mem_sourceComplexes.mpr ⟨yStar, h.1⟩

/-- Eliminating a virtual source preserves the mass-action dynamics: `M` and
`M.eliminateVirtualSource yStar hVirt` are dynamically equivalent. -/
theorem dynamicallyEquiv_eliminateVirtualSource (M : MassActionSystem n) (yStar : Fin n → ℝ)
    (hVirt : M.IsVirtualSource yStar) :
    M.DynamicallyEquiv (M.eliminateVirtualSource yStar hVirt) := by
  classical
  let M' := M.eliminateVirtualSource yStar hVirt
  rw [dynamicallyEquiv_iff_forall_netReactionVector]
  intro y₀
  by_cases hy₀Star : y₀ = yStar
  · subst hy₀Star
    have hnot : y₀ ∉ M'.network.complexes := by simp [M', mem_complexes_eliminateVirtualSource]
    rw [hVirt.netReactionVector_eq_zero, M'.netReactionVector_eq_zero_of_not_mem_complexes hnot]
  · have hM'_sum : M'.netReactionVector y₀ =
        ∑ y ∈ M.network.complexes.erase yStar, M'.rate y₀ y • (y - y₀) := by
      rw [netReactionVector_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp [M', mem_complexes_eliminateVirtualSource, and_comm]
    have hM_split : M.netReactionVector y₀ =
        M.rate y₀ yStar • (yStar - y₀) +
          ∑ y ∈ M.network.complexes.erase yStar, M.rate y₀ y • (y - y₀) := by
      rw [netReactionVector_def,
        ← Finset.add_sum_erase M.network.complexes _ hVirt.mem_complexes]
    have hrate_term : ∀ y ∈ M.network.complexes.erase yStar,
        M'.rate y₀ y • (y - y₀) =
          M.rate y₀ y • (y - y₀) +
            (M.rate y₀ yStar * (M.rate yStar y / M.outRate yStar)) • (y - y₀) := by
      intro y hy
      by_cases hyy₀ : y = y₀
      · subst hyy₀; simp
      · rw [M.eliminateVirtualSource_rate_of_ne yStar hVirt hy₀Star (Finset.mem_erase.mp hy).1
          (Ne.symm hyy₀), add_smul]
    rw [hM'_sum, Finset.sum_congr rfl hrate_term, Finset.sum_add_distrib, hM_split, add_comm]
    congr 1
    have hextend :
        ∑ y ∈ M.network.complexes.erase yStar,
          (M.rate y₀ yStar * (M.rate yStar y / M.outRate yStar)) • (y - y₀) =
        ∑ y ∈ M.network.complexes,
          (M.rate y₀ yStar * (M.rate yStar y / M.outRate yStar)) • (y - y₀) := by
      rw [← Finset.add_sum_erase M.network.complexes _ hVirt.mem_complexes]; simp
    rw [hextend, ← sum_div_outRate_smul_sub hVirt y₀, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul]

end Elimination

/-! ### Preservation of weak reversibility and reversibility, and no-new-nodes theorems -/

section ReversibilityAndNoNewNodes
variable {n : ℕ}

private lemma exists_nodup_isChain_cons_of_reflTransGen {α : Type*} {r : α → α → Prop}
    {u v : α} (h : ReflTransGen r u v) :
    ∃ l : List α, List.Nodup (u :: l) ∧ List.IsChain r (u :: l) ∧
      (u :: l).getLast (List.cons_ne_nil u l) = v := by
  classical
  refine ReflTransGen.head_induction_on h ⟨[], List.nodup_singleton v, .singleton v, rfl⟩ ?_
  intro a b hab _ ih
  obtain ⟨l, hnodup, hchain, hlast⟩ := ih
  by_cases ha : a ∈ b :: l
  · rcases List.mem_cons.mp ha with rfl | hal
    · exact ⟨l, hnodup, hchain, hlast⟩
    · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hal
      have hbl_eq : b :: l = (b :: l₁) ++ (a :: l₂) := by rw [hl, List.cons_append]
      have hnd₂ : List.Nodup (a :: l₂) := by rw [hbl_eq] at hnodup; exact hnodup.of_append_right
      have hch₂ : List.IsChain r (a :: l₂) := by
        rw [hbl_eq] at hchain; exact (List.isChain_append.mp hchain).2.1
      have hlast₂ : (a :: l₂).getLast (List.cons_ne_nil a l₂) = v := by
        have hlast' := hlast; simp only [hbl_eq] at hlast'
        rwa [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a l₂)] at hlast'
      exact ⟨l₂, hnd₂, hch₂, hlast₂⟩
  · exact ⟨b :: l, List.nodup_cons.mpr ⟨ha, hnodup⟩, .cons_cons hab hchain,
      by rw [List.getLast_cons_cons]; exact hlast⟩

private lemma reflTransGen_eliminateVirtualSource_of_nodup_chain
    {M : MassActionSystem n} {yStar : Fin n → ℝ} (hVirt : M.IsVirtualSource yStar) :
    ∀ (m : ℕ) (u v : Fin n → ℝ) (l : List (Fin n → ℝ)),
      l.length = m → List.Nodup (u :: l) →
      List.IsChain (fun a b ↦ (a, b) ∈ M.network.reactions) (u :: l) →
      (u :: l).getLast (List.cons_ne_nil u l) = v → u ≠ yStar → v ≠ yStar →
      ReflTransGen (fun a b ↦ (a, b) ∈ (M.eliminateVirtualSource yStar hVirt).network.reactions)
        u v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u v l hlen hnodup hchain hlast hu hv
    match l with
    | [] =>
      simp only [List.getLast_singleton] at hlast; subst hlast; exact .refl
    | [w] =>
      simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast; subst hlast
      rw [List.isChain_cons_cons] at hchain
      have huv : u ≠ w := fun h ↦ (List.nodup_cons.mp hnodup).1 (List.mem_singleton.mpr h)
      exact .single ((mem_reactions_eliminateVirtualSource_iff hVirt).mpr
        ⟨hu, hv, huv, .inl hchain.1⟩)
    | w :: z :: rest =>
      rw [List.isChain_cons_cons, List.isChain_cons_cons] at hchain
      obtain ⟨huw, hwz, hchain_z⟩ := hchain
      have hnd_u := List.nodup_cons.mp hnodup
      have hnd_w := List.nodup_cons.mp hnd_u.2
      have hlast_w : (w :: z :: rest).getLast (List.cons_ne_nil w _) = v := by
        simpa only [List.getLast_cons_cons] using hlast
      have hlast_z : (z :: rest).getLast (List.cons_ne_nil z rest) = v := by
        simpa only [List.getLast_cons_cons] using hlast_w
      by_cases hw : w = yStar
      · subst hw
        have hz : z ≠ w := fun hzw ↦ hnd_w.1 (hzw ▸ List.mem_cons_self)
        have huz : u ≠ z := fun huz ↦ hnd_u.1 (huz ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have huz_mem : (u, z) ∈ (M.eliminateVirtualSource w hVirt).network.reactions :=
          (mem_reactions_eliminateVirtualSource_iff hVirt).mpr ⟨hu, hz, huz, .inr ⟨huw, hwz⟩⟩
        exact .head huz_mem
          (ih rest.length (by simp [← hlen]) z v rest rfl hnd_w.2 hchain_z hlast_z hz hv)
      · have huv_ne : u ≠ w := fun huw_eq ↦ hnd_u.1 (huw_eq ▸ List.mem_cons_self)
        have huw_mem : (u, w) ∈ (M.eliminateVirtualSource yStar hVirt).network.reactions :=
          (mem_reactions_eliminateVirtualSource_iff hVirt).mpr ⟨hu, hw, huv_ne, .inl huw⟩
        exact .head huw_mem (ih (z :: rest).length (by simp [← hlen]) w v (z :: rest) rfl
          hnd_u.2 (.cons_cons hwz hchain_z) hlast_w hw hv)

/-- **Simple-path shortcut lemma**: any directed reaction path in `M` between complexes
`u ≠ yStar` and `v ≠ yStar` shortcuts across `yStar` to a directed reaction path in
`M.eliminateVirtualSource yStar hVirt`. -/
theorem reflTransGen_reactions_eliminateVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hVirt : M.IsVirtualSource yStar) {u v : Fin n → ℝ}
    (hpath : ReflTransGen (fun a b ↦ (a, b) ∈ M.network.reactions) u v)
    (hu : u ≠ yStar) (hv : v ≠ yStar) :
    ReflTransGen (fun a b ↦ (a, b) ∈ (M.eliminateVirtualSource yStar hVirt).network.reactions)
      u v := by
  obtain ⟨l, hnodup, hchain, hlast⟩ := exists_nodup_isChain_cons_of_reflTransGen hpath
  exact reflTransGen_eliminateVirtualSource_of_nodup_chain hVirt l.length u v l rfl
    hnodup hchain hlast hu hv

/-- Virtual-source elimination preserves weak reversibility of the underlying reaction network. -/
theorem isWeaklyReversible_eliminateVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hWR : M.network.IsWeaklyReversible) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.IsWeaklyReversible := by
  rw [ReactionNetwork.isWeaklyReversible_iff_forall_reaction_reflTransGen] at hWR ⊢
  intro u v huv
  obtain ⟨hu, hv, _, hor⟩ := (mem_reactions_eliminateVirtualSource_iff hVirt).mp huv
  have hvu : ReflTransGen (fun a b ↦ (a, b) ∈ M.network.reactions) v u :=
    hor.elim (fun h ↦ hWR h) fun h ↦ (hWR h.2).trans (hWR h.1)
  exact reflTransGen_reactions_eliminateVirtualSource hVirt hvu hv hu

/-- Virtual-source elimination preserves reversibility of the underlying reaction network. -/
theorem isReversible_eliminateVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hRev : M.network.IsReversible) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.IsReversible := by
  intro u v huv
  obtain ⟨hu, hv, huv_ne, hor⟩ := (mem_reactions_eliminateVirtualSource_iff hVirt).mp huv
  refine (mem_reactions_eliminateVirtualSource_iff hVirt).mpr ⟨hv, hu, huv_ne.symm, ?_⟩
  exact hor.elim (fun h ↦ .inl (hRev h)) fun h ↦ .inr ⟨hRev h.2, hRev h.1⟩

/-- Deletes an isolated non-source complex `yStar ∉ M.network.sourceComplexes` from a weakly
reversible mass-action system `M`, leaving all reactions and rate constants unchanged. -/
@[expose] noncomputable def eraseIsolatedComplex (M : MassActionSystem n)
    (hWR : M.network.IsWeaklyReversible) (yStar : Fin n → ℝ)
    (hNotSrc : yStar ∉ M.network.sourceComplexes) : MassActionSystem n := by
  classical exact
    { network :=
        { complexes := M.network.complexes.erase yStar
          reactions := M.network.reactions
          reactions_subset := fun e he ↦ by
            have hsub := M.network.reactions_subset he
            have h1 : e.1 ≠ yStar := fun h ↦
              M.network.not_mem_reactions_left_of_not_mem_sourceComplexes hNotSrc e.2 (h ▸ he)
            have h2 : e.2 ≠ yStar := fun h ↦
              hWR.not_mem_reactions_right_of_not_mem_sourceComplexes hNotSrc e.1 (h ▸ he)
            exact ⟨Finset.mem_erase.mpr ⟨h1, hsub.1⟩, Finset.mem_erase.mpr ⟨h2, hsub.2⟩⟩
          loopless := M.network.loopless }
      rate := M.rate
      rate_pos := M.rate_pos
      rate_eq_zero_of_notMem := M.rate_eq_zero_of_notMem }

@[simp, grind =] theorem mem_complexes_eraseIsolatedComplex {M : MassActionSystem n}
    (hWR : M.network.IsWeaklyReversible) {yStar : Fin n → ℝ}
    (hNotSrc : yStar ∉ M.network.sourceComplexes) {y : Fin n → ℝ} :
    y ∈ (M.eraseIsolatedComplex hWR yStar hNotSrc).network.complexes ↔
      y ∈ M.network.complexes ∧ y ≠ yStar := by
  classical simp [eraseIsolatedComplex, and_comm]

@[simp] theorem reactions_eraseIsolatedComplex (M : MassActionSystem n)
    (hWR : M.network.IsWeaklyReversible) (yStar : Fin n → ℝ)
    (hNotSrc : yStar ∉ M.network.sourceComplexes) :
    (M.eraseIsolatedComplex hWR yStar hNotSrc).network.reactions = M.network.reactions := rfl

@[simp] theorem rate_eraseIsolatedComplex (M : MassActionSystem n)
    (hWR : M.network.IsWeaklyReversible) (yStar : Fin n → ℝ)
    (hNotSrc : yStar ∉ M.network.sourceComplexes) (u v : Fin n → ℝ) :
    (M.eraseIsolatedComplex hWR yStar hNotSrc).rate u v = M.rate u v := rfl

/-- Deleting an isolated non-source complex from a weakly reversible mass-action system preserves
dynamical equivalence. -/
theorem dynamicallyEquiv_eraseIsolatedComplex (M : MassActionSystem n)
    (hWR : M.network.IsWeaklyReversible) (yStar : Fin n → ℝ)
    (hNotSrc : yStar ∉ M.network.sourceComplexes) :
    M.DynamicallyEquiv (M.eraseIsolatedComplex hWR yStar hNotSrc) := by
  intro x _; rw [vectorField_def, vectorField_def, reactions_eraseIsolatedComplex]; rfl

/-- Deleting an isolated non-source complex from a weakly reversible mass-action system preserves
weak reversibility. -/
theorem isWeaklyReversible_eraseIsolatedComplex (M : MassActionSystem n)
    (hWR : M.network.IsWeaklyReversible) (yStar : Fin n → ℝ)
    (hNotSrc : yStar ∉ M.network.sourceComplexes) :
    (M.eraseIsolatedComplex hWR yStar hNotSrc).network.IsWeaklyReversible := by
  rw [ReactionNetwork.isWeaklyReversible_iff_forall_reaction_reflTransGen] at hWR ⊢
  simpa only [reactions_eraseIsolatedComplex] using hWR

/-- Deleting an isolated non-source complex from a reversible mass-action system preserves
reversibility. -/
theorem isReversible_eraseIsolatedComplex {M : MassActionSystem n}
    (hRev : M.network.IsReversible) (yStar : Fin n → ℝ)
    (hNotSrc : yStar ∉ M.network.sourceComplexes) :
    (M.eraseIsolatedComplex hRev.isWeaklyReversible yStar hNotSrc).network.IsReversible :=
  fun _ _ huv ↦ hRev huv

private lemma exists_subset_sourceComplexes_of_step {P : ReactionNetwork n → Prop}
    (hWR_of_P : ∀ {G : ReactionNetwork n}, P G → G.IsWeaklyReversible)
    (hElim : ∀ {M₁ : MassActionSystem n} {yStar : Fin n → ℝ} (hVirt : M₁.IsVirtualSource yStar),
      P M₁.network → P (M₁.eliminateVirtualSource yStar hVirt).network)
    (hIso : ∀ {M₁ : MassActionSystem n} (hP : P M₁.network) {yStar : Fin n → ℝ}
      (hNotSrc : yStar ∉ M₁.network.sourceComplexes),
      P (M₁.eraseIsolatedComplex (hWR_of_P hP) yStar hNotSrc).network)
    {M M₀ : MassActionSystem n} (hP₀ : P M₀.network) (hDE₀ : M.DynamicallyEquiv M₀) :
    ∃ M' : MassActionSystem n, P M'.network ∧
      M'.network.complexes ⊆ M.network.sourceComplexes ∧ M.DynamicallyEquiv M' := by
  classical
  have hlt_sdiff : ∀ {V S : Finset (Fin n → ℝ)} {yStar : Fin n → ℝ},
      yStar ∈ V → yStar ∉ S → ((V.erase yStar) \ S).card < (V \ S).card := by
    intro V S yStar hyV hyS
    have heq : (V.erase yStar) \ S = (V \ S).erase yStar := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [heq]; exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hyV, hyS⟩)
  suffices hind : ∀ (k : ℕ) (M₁ : MassActionSystem n),
      (M₁.network.complexes \ M.network.sourceComplexes).card = k →
      P M₁.network → M.DynamicallyEquiv M₁ →
      ∃ M' : MassActionSystem n, P M'.network ∧
        M'.network.complexes ⊆ M.network.sourceComplexes ∧ M.DynamicallyEquiv M' from
    hind _ M₀ rfl hP₀ hDE₀
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M₁ hcard hP hDE
    by_cases hsub : M₁.network.complexes ⊆ M.network.sourceComplexes
    · exact ⟨M₁, hP, hsub, hDE⟩
    · obtain ⟨yStar, hyV₁, hyNotM⟩ := Finset.not_subset.mp hsub
      by_cases hySrc₁ : yStar ∈ M₁.network.sourceComplexes
      · have hVirt : M₁.IsVirtualSource yStar :=
          ⟨hySrc₁, (dynamicallyEquiv_iff_forall_netReactionVector.mp hDE yStar).symm.trans
            (M.netReactionVector_eq_zero_of_not_mem_sourceComplexes hyNotM)⟩
        let M₂ := M₁.eliminateVirtualSource yStar hVirt
        have hV₂ : M₂.network.complexes = M₁.network.complexes.erase yStar := by
          ext y; simp [M₂, mem_complexes_eliminateVirtualSource, and_comm]
        exact ih _ (hcard ▸ hV₂ ▸ hlt_sdiff hyV₁ hyNotM) M₂ rfl (hElim hVirt hP)
          (hDE.trans (M₁.dynamicallyEquiv_eliminateVirtualSource yStar hVirt))
      · let M₂ := M₁.eraseIsolatedComplex (hWR_of_P hP) yStar hySrc₁
        have hV₂ : M₂.network.complexes = M₁.network.complexes.erase yStar := by
          ext y; simp [M₂, mem_complexes_eraseIsolatedComplex, and_comm]
        exact ih _ (hcard ▸ hV₂ ▸ hlt_sdiff hyV₁ hyNotM) M₂ rfl (hIso hP hySrc₁)
          (hDE.trans (M₁.dynamicallyEquiv_eraseIsolatedComplex (hWR_of_P hP) yStar hySrc₁))

/-- **No-new-nodes theorem for weakly reversible mass-action realizations**: a mass-action system
`M` is dynamically equivalent to some weakly reversible mass-action system if and only if it is
dynamically equivalent to a weakly reversible mass-action system whose complexes are all source
complexes of `M` (`V_{G'} ⊆ V_{G,s}`). -/
theorem exists_dynamicallyEquiv_isWeaklyReversible_iff_subset_sourceComplexes
    (M : MassActionSystem n) :
    (∃ M' : MassActionSystem n, M'.network.IsWeaklyReversible ∧ M.DynamicallyEquiv M') ↔
      (∃ M' : MassActionSystem n, M'.network.IsWeaklyReversible ∧
        M'.network.complexes ⊆ M.network.sourceComplexes ∧ M.DynamicallyEquiv M') :=
  ⟨fun ⟨_, hWR, hDE⟩ ↦ exists_subset_sourceComplexes_of_step id
      (fun hVirt h ↦ isWeaklyReversible_eliminateVirtualSource h hVirt)
      (fun h _ hNot ↦ isWeaklyReversible_eraseIsolatedComplex _ h _ hNot) hWR hDE,
    fun ⟨M', hWR, _, hDE⟩ ↦ ⟨M', hWR, hDE⟩⟩

/-- **No-new-nodes theorem for reversible mass-action realizations**: a mass-action system `M` is
dynamically equivalent to some reversible mass-action system if and only if it is dynamically
equivalent to a reversible mass-action system whose complexes are all source complexes of `M`
(`V_{G'} ⊆ V_{G,s}`). -/
theorem exists_dynamicallyEquiv_isReversible_iff_subset_sourceComplexes
    (M : MassActionSystem n) :
    (∃ M' : MassActionSystem n, M'.network.IsReversible ∧ M.DynamicallyEquiv M') ↔
      (∃ M' : MassActionSystem n, M'.network.IsReversible ∧
        M'.network.complexes ⊆ M.network.sourceComplexes ∧ M.DynamicallyEquiv M') :=
  ⟨fun ⟨_, hRev, hDE⟩ ↦ exists_subset_sourceComplexes_of_step
      ReactionNetwork.IsReversible.isWeaklyReversible
      (fun hVirt h ↦ isReversible_eliminateVirtualSource h hVirt)
      (fun h _ hNot ↦ isReversible_eraseIsolatedComplex h _ hNot) hRev hDE,
    fun ⟨M', hRev, _, hDE⟩ ↦ ⟨M', hRev, hDE⟩⟩

end ReversibilityAndNoNewNodes

/-! ### Linkage classes, stoichiometric subspace, and deficiency reduction -/

section DeficiencyReduction
variable {n : ℕ}

private lemma reflTransGen_toDigraph_iff_reactions {G : ReactionNetwork n} {u v : G.complexes} :
    ReflTransGen G.toDigraph.Adj u v ↔
      ReflTransGen (fun a b ↦ (a, b) ∈ G.reactions) u.1 v.1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail hxy
  · have hlift : ∀ {a b : Fin n → ℝ},
        ReflTransGen (fun x y ↦ (x, y) ∈ G.reactions) a b →
          (ha : a ∈ G.complexes) → (hb : b ∈ G.complexes) →
          ReflTransGen G.toDigraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro _ _; exact .refl
      | @tail x y _ hxy ih => intro ha _; exact (ih ha (G.fst_mem_complexes hxy)).tail hxy
    exact fun h ↦ hlift h u.2 v.2

private lemma wccEliminateVirtualSource_bijective {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hWR : M.network.IsWeaklyReversible) (hVirt : M.IsVirtualSource yStar) :
    let M' := M.eliminateVirtualSource yStar hVirt
    let ι : M'.network.complexes → M.network.complexes := fun u ↦
      ⟨u.1, ((mem_complexes_eliminateVirtualSource hVirt).mp u.2).1⟩
    ∃ f : M'.network.toDigraph.WCC → M.network.toDigraph.WCC,
      (∀ u : M'.network.complexes,
        f (M'.network.toDigraph.toWCC u) = M.network.toDigraph.toWCC (ι u)) ∧
      Function.Bijective f := by
  let M' := M.eliminateVirtualSource yStar hVirt
  let ι : M'.network.complexes → M.network.complexes := fun u ↦
    ⟨u.1, ((mem_complexes_eliminateVirtualSource hVirt).mp u.2).1⟩
  let uStar : M.network.complexes := ⟨yStar, hVirt.mem_complexes⟩
  let f : M'.network.toDigraph.WCC → M.network.toDigraph.WCC := fun W ↦
    W.lift (fun u ↦ M.network.toDigraph.toWCC (ι u)) fun u v p hp ↦ by
      clear hp
      induction p with
      | nil => rfl
      | @cons a b _ hadj _ ih =>
        have hm : ∀ {x y : M'.network.complexes}, (x.1, y.1) ∈ M'.network.reactions →
            M.network.toDigraph.toWCC (ι x) = M.network.toDigraph.toWCC (ι y) := fun hxy ↦ by
          rcases ((mem_reactions_eliminateVirtualSource_iff hVirt).mp hxy).2.2.2 with
            hxy_M | ⟨hxyS, hySy⟩
          · exact Digraph.toWCC_eq_of_adj hxy_M
          · exact (Digraph.toWCC_eq_of_adj (v := uStar) hxyS).trans
              (Digraph.toWCC_eq_of_adj (u := uStar) hySy)
        exact (hadj.2.elim hm fun hba ↦ (hm hba).symm).trans ih
  refine ⟨f, fun _ ↦ rfl, ?_, ?_⟩
  · intro W₁ W₂ hW
    obtain ⟨u, rfl⟩ := M'.network.toDigraph.toWCC_surjective W₁
    obtain ⟨v, rfl⟩ := M'.network.toDigraph.toWCC_surjective W₂
    have hpathM' := reflTransGen_reactions_eliminateVirtualSource hVirt
      (reflTransGen_toDigraph_iff_reactions.mp (hWR (ι u) (ι v) hW))
      ((mem_complexes_eliminateVirtualSource hVirt).mp u.2).2
      ((mem_complexes_eliminateVirtualSource hVirt).mp v.2).2
    exact Digraph.toWCC_eq_of_reflTransGen (reflTransGen_toDigraph_iff_reactions.mpr hpathM')
  · intro W
    obtain ⟨w, rfl⟩ := M.network.toDigraph.toWCC_surjective W
    by_cases hw : w.1 = yStar
    · obtain ⟨y₁, hy₁⟩ := ReactionNetwork.mem_sourceComplexes.mp hVirt.mem_sourceComplexes
      have hy₁_M' : y₁ ∈ M'.network.complexes := (mem_complexes_eliminateVirtualSource hVirt).mpr
        ⟨M.network.snd_mem_complexes hy₁, (M.network.ne_of_mem_reactions hy₁).symm⟩
      refine ⟨M'.network.toDigraph.toWCC ⟨y₁, hy₁_M'⟩, ?_⟩
      have hw_eq : w = uStar := Subtype.ext hw
      exact hw_eq ▸ (Digraph.toWCC_eq_of_adj (D := M.network.toDigraph) (u := uStar)
        (v := ⟨y₁, M.network.snd_mem_complexes hy₁⟩) hy₁).symm
    · exact ⟨M'.network.toDigraph.toWCC
        ⟨w.1, (mem_complexes_eliminateVirtualSource hVirt).mpr ⟨w.2, hw⟩⟩, rfl⟩

/-- Eliminating a virtual source from a weakly reversible mass-action system preserves the number
of linkage classes: `ℓ_{G'} = ℓ_G`. -/
theorem numLinkageClasses_eliminateVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hWR : M.network.IsWeaklyReversible) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.numLinkageClasses =
      M.network.numLinkageClasses := by
  obtain ⟨f, _, hbij⟩ := wccEliminateVirtualSource_bijective hWR hVirt
  rw [ReactionNetwork.numLinkageClasses_def, ReactionNetwork.numLinkageClasses_def]
  exact Nat.card_congr (Equiv.ofBijective f hbij)

private lemma sub_mem_stoichiometricSubspace_of_chain_avoiding
    {M : MassActionSystem n} {yStar : Fin n → ℝ} (hVirt : M.IsVirtualSource yStar)
    (h_in : ∀ z, (z, yStar) ∈ M.network.reactions →
      yStar - z ∈ (M.eliminateVirtualSource yStar hVirt).network.stoichiometricSubspace) :
    ∀ (l : List (Fin n → ℝ)) (u : Fin n → ℝ),
      List.IsChain (fun a b ↦ (a, b) ∈ M.network.reactions) (u :: l) →
      (u :: l).getLast (List.cons_ne_nil u l) = yStar →
      (∀ x ∈ (u :: l).dropLast, x ≠ yStar) →
      yStar - u ∈ (M.eliminateVirtualSource yStar hVirt).network.stoichiometricSubspace := by
  let G' := (M.eliminateVirtualSource yStar hVirt).network
  intro l
  induction l with
  | nil =>
    intro u _ hlast _
    simp only [List.getLast_singleton] at hlast; subst hlast
    rw [sub_self]; exact G'.stoichiometricSubspace.zero_mem
  | cons w rest ih =>
    intro u hchain hlast havoid
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨huw, hchain_w⟩ := hchain
    have hu_ne : u ≠ yStar := havoid u <| by
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w rest)]; exact List.mem_cons_self
    match rest with
    | [] =>
      simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast; subst hlast
      exact h_in u huw
    | z :: rest' =>
      have hw_avoid : ∀ x ∈ (w :: z :: rest').dropLast, x ≠ yStar := fun x hx ↦ havoid x <| by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w (z :: rest'))]
        exact List.mem_cons_of_mem u hx
      have hw_ne : w ≠ yStar := hw_avoid w <| by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z rest')]; exact List.mem_cons_self
      have hlast_w : (w :: z :: rest').getLast (List.cons_ne_nil w _) = yStar := by
        simpa only [List.getLast_cons_cons] using hlast
      have hyw : yStar - w ∈ G'.stoichiometricSubspace := ih w hchain_w hlast_w hw_avoid
      have huw_M' : (u, w) ∈ G'.reactions :=
        (mem_reactions_eliminateVirtualSource_iff hVirt).mpr
          ⟨hu_ne, hw_ne, M.network.ne_of_mem_reactions huw, .inl huw⟩
      have hsum := G'.stoichiometricSubspace.add_mem hyw
        (G'.sub_mem_stoichiometricSubspace_of_mem_reactions huw_M')
      rwa [sub_add_sub_cancel] at hsum

/-- Eliminating a virtual source from a weakly reversible mass-action system preserves the
stoichiometric subspace: `S_{G'} = S_G`. -/
theorem stoichiometricSubspace_eliminateVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hWR : M.network.IsWeaklyReversible) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.stoichiometricSubspace =
      M.network.stoichiometricSubspace := by
  let M' := M.eliminateVirtualSource yStar hVirt
  refine le_antisymm ?_ ?_
  · rw [ReactionNetwork.stoichiometricSubspace_def, Submodule.span_le]
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    obtain ⟨_, _, _, hor⟩ := (mem_reactions_eliminateVirtualSource_iff hVirt).mp huv
    rcases hor with huv_M | ⟨huy, hyv⟩
    · exact M.network.sub_mem_stoichiometricSubspace_of_mem_reactions huv_M
    · have hadd := M.network.stoichiometricSubspace.add_mem
        (M.network.sub_mem_stoichiometricSubspace_of_mem_reactions hyv)
        (M.network.sub_mem_stoichiometricSubspace_of_mem_reactions huy)
      rwa [sub_add_sub_cancel] at hadd
  · have h_in : ∀ z, (z, yStar) ∈ M.network.reactions →
        yStar - z ∈ M'.network.stoichiometricSubspace := by
      intro z hzy
      rw [← sum_div_outRate_smul_sub hVirt z]
      refine M'.network.stoichiometricSubspace.sum_mem fun y _ ↦ ?_
      by_cases hyv : (yStar, y) ∈ M.network.reactions
      · by_cases hyz : y = z
        · subst hyz; simp
        · have hzy_M' : (z, y) ∈ M'.network.reactions :=
            (mem_reactions_eliminateVirtualSource_iff hVirt).mpr
              ⟨M.network.ne_of_mem_reactions hzy, (M.network.ne_of_mem_reactions hyv).symm,
                Ne.symm hyz, .inr ⟨hzy, hyv⟩⟩
          exact M'.network.stoichiometricSubspace.smul_mem _
            (M'.network.sub_mem_stoichiometricSubspace_of_mem_reactions hzy_M')
      · rw [M.rate_eq_zero_of_notMem hyv, zero_div, zero_smul]
        exact M'.network.stoichiometricSubspace.zero_mem
    rw [ReactionNetwork.stoichiometricSubspace_def, Submodule.span_le]
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    by_cases hv : v = yStar
    · subst hv; exact h_in u huv
    · by_cases hu : u = yStar
      · subst hu
        have hpath := ReactionNetwork.isWeaklyReversible_iff_forall_reaction_reflTransGen.mp hWR huv
        obtain ⟨l, hnodup, hchain, hlast⟩ := exists_nodup_isChain_cons_of_reflTransGen hpath
        have havoid : ∀ x ∈ (v :: l).dropLast, x ≠ u := by
          intro x hx hxu; subst hxu
          have hend : (v :: l).dropLast ++ [x] = v :: l := by
            simpa only [hlast] using List.dropLast_append_getLast (List.cons_ne_nil v l)
          rw [← hend, List.nodup_append] at hnodup
          exact hnodup.2.2 x hx x (List.mem_singleton_self x) rfl
        have hneg := M'.network.stoichiometricSubspace.neg_mem
          (sub_mem_stoichiometricSubspace_of_chain_avoiding hVirt h_in l v hchain hlast havoid)
        rwa [neg_sub] at hneg
      · exact M'.network.sub_mem_stoichiometricSubspace_of_mem_reactions <|
          (mem_reactions_eliminateVirtualSource_iff hVirt).mpr
            ⟨hu, hv, M.network.ne_of_mem_reactions huv, .inl huv⟩

/-- Eliminating a virtual source from a weakly reversible mass-action system preserves the
stoichiometric rank: `s_{G'} = s_G`. -/
theorem stoichiometricRank_eliminateVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hWR : M.network.IsWeaklyReversible) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.stoichiometricRank =
      M.network.stoichiometricRank := by
  rw [ReactionNetwork.stoichiometricRank_def, ReactionNetwork.stoichiometricRank_def,
    stoichiometricSubspace_eliminateVirtualSource hWR hVirt]

/-- Exact additive deficiency reduction under virtual-source elimination on a weakly reversible
mass-action system: `δ_{G'} + 1 = δ_G`. -/
theorem deficiency_eliminateVirtualSource_add_one {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hWR : M.network.IsWeaklyReversible) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.deficiency + 1 = M.network.deficiency := by
  have h1 := ReactionNetwork.deficiency_add_numLinkageClasses_add_stoichiometricRank
    (M.eliminateVirtualSource yStar hVirt).network
  have h2 := M.network.deficiency_add_numLinkageClasses_add_stoichiometricRank
  have hV := M.card_complexes_eliminateVirtualSource_add_one yStar hVirt
  have hL := numLinkageClasses_eliminateVirtualSource hWR hVirt
  have hS := stoichiometricRank_eliminateVirtualSource hWR hVirt
  omega

/-- Every weakly reversible mass-action system possessing a virtual source has network deficiency
at least `1`. -/
theorem one_le_deficiency_of_isVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hWR : M.network.IsWeaklyReversible) (hVirt : M.IsVirtualSource yStar) :
    1 ≤ M.network.deficiency := by
  have h := deficiency_eliminateVirtualSource_add_one hWR hVirt; omega

/-- **Deficiency reduction theorem**: eliminating a virtual source `yStar` from a weakly reversible
mass-action system `M` reduces the network deficiency by `1` (`δ_{G'} = δ_G - 1`). -/
theorem deficiency_eliminateVirtualSource {M : MassActionSystem n}
    {yStar : Fin n → ℝ} (hWR : M.network.IsWeaklyReversible) (hVirt : M.IsVirtualSource yStar) :
    (M.eliminateVirtualSource yStar hVirt).network.deficiency = M.network.deficiency - 1 := by
  have h := deficiency_eliminateVirtualSource_add_one hWR hVirt; omega

end DeficiencyReduction

/-! ### Planar benchmark: virtual-source elimination on `twoTargetWeaklyReversibleMAS` -/

section PlanarBenchmark

private lemma not_mem_sourceComplexes_twoTargetSquare {y₀ : Fin 2 → ℝ}
    (h : y₀ = sqY5 ∨ y₀ = sqY6) : y₀ ∉ twoTargetSquareNetwork.sourceComplexes := by
  rintro hsrc
  obtain ⟨y, hy⟩ := ReactionNetwork.mem_sourceComplexes.mp hsrc
  rcases h with rfl | rfl <;>
    (rcases (mem_reactions_twoTargetSquareNetwork _).mp hy with h' | h' | h' | h' <;>
      norm_num [sqY1_def, sqY2_def, sqY3_def, sqY4_def, sqY5_def, sqY6_def] at h')

private lemma netReactionVector_twoTargetWeaklyReversibleMAS_eq_zero_of_not_mem_square
    {y₀ : Fin 2 → ℝ} (hy₀ : y₀ ∉ twoTargetSquareNetwork.sourceComplexes) :
    twoTargetWeaklyReversibleMAS.netReactionVector y₀ = 0 := by
  rw [← dynamicallyEquiv_iff_forall_netReactionVector.mp
    dynamicallyEquiv_twoTargetSquareMAS_twoTargetWeaklyReversibleMAS y₀]
  exact twoTargetSquareMAS.netReactionVector_eq_zero_of_not_mem_sourceComplexes hy₀

/-- The interior complex `sqY5 = (1, 1)` is a virtual source of `twoTargetWeaklyReversibleMAS`. -/
theorem isVirtualSource_twoTargetWeaklyReversibleMAS_sqY5 :
    twoTargetWeaklyReversibleMAS.IsVirtualSource sqY5 :=
  ⟨ReactionNetwork.mem_sourceComplexes.mpr ⟨sqY1, by simp⟩,
    netReactionVector_twoTargetWeaklyReversibleMAS_eq_zero_of_not_mem_square
      (not_mem_sourceComplexes_twoTargetSquare (.inl rfl))⟩

/-- The interior complex `sqY6 = (2, 1)` is a virtual source of `twoTargetWeaklyReversibleMAS`. -/
theorem isVirtualSource_twoTargetWeaklyReversibleMAS_sqY6 :
    twoTargetWeaklyReversibleMAS.IsVirtualSource sqY6 :=
  ⟨ReactionNetwork.mem_sourceComplexes.mpr ⟨sqY3, by simp⟩,
    netReactionVector_twoTargetWeaklyReversibleMAS_eq_zero_of_not_mem_square
      (not_mem_sourceComplexes_twoTargetSquare (.inr rfl))⟩

/-- Eliminating the virtual source `sqY5` from `twoTargetWeaklyReversibleMAS` reduces the network
deficiency from `3` to `2` while preserving weak reversibility and dynamical equivalence. -/
theorem deficiency_eliminateVirtualSource_twoTargetWeaklyReversibleMAS_sqY5 :
    (twoTargetWeaklyReversibleMAS.eliminateVirtualSource sqY5
      isVirtualSource_twoTargetWeaklyReversibleMAS_sqY5).network.deficiency = 2 := by
  rw [deficiency_eliminateVirtualSource isWeaklyReversible_twoTargetWeaklyReversibleNetwork
    isVirtualSource_twoTargetWeaklyReversibleMAS_sqY5, network_twoTargetWeaklyReversibleMAS,
    deficiency_twoTargetWeaklyReversibleNetwork]

end PlanarBenchmark

end MassActionSystem

end Papers.arxiv_1812_06214
