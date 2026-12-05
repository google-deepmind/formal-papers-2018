module

public import Papers.arxiv_1803_04521.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Exact First and Second Moments of Root-of-Unity Subset Sums

Exact expectation and second-moment formulas for the without-replacement root-of-unity subset-sum
random variables $X_l(m, N) = U_l(m, N) + i V_l(m, N)$ from Section 1 of Romeo Meštrović,
"A note on some sub-Gaussian random variables" (`arXiv:1803.04521v1`), including the degenerate
real-axis case $N = 2l$ where $V_l(m, N) = 0$.

## Main declarations

* **Subset incidence counting**: `card_subsetOmega_mem`, `card_subsetOmega_mem_two`.
* **Master bilinear expectation identity**: `integral_linear_subset_sum`,
  `integral_mul_subset_sum`.
* **First moments (Eq. (4))**: `integral_rvX_eq_zero`, `integral_rvU_eq_zero`,
  `integral_rvV_eq_zero`.
* **Second moments (Eq. (5)–(6))**: `integral_norm_sq_rvX_eq`, `integral_rvX_sq_eq_zero`,
  `integral_rvU_sq_eq`, `integral_rvV_sq_eq`, `rvV_eq_zero_of_eq_two_mul`,
  `integral_rvU_sq_eq_of_eq_two_mul`.

## Source correspondence

`main.tex` (`arXiv:1803.04521v1`), Section 1 (Eq. (4), Eq. (5), and Eq. (6)).

## Formalization notes

None in this module; the $N = 2l$ degeneracy of $V_l(m, N)$ is isolated here and used in
`Papers/arxiv_1803_04521/Errata.lean` to analyze Theorem 2.1(iii), Theorem 2.2(iii), and
Proposition 2.3(iii).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1803_04521

/-! ### Combinatorial incidence counts on `SubsetOmega N m` -/

section Combinatorics

private lemma card_powersetCard_filter_mem {N m a : ℕ} (hm1 : 1 ≤ m) (ha : a ∈ Finset.Icc 1 N) :
    ((Finset.Icc 1 N).powersetCard m |>.filter (a ∈ ·)).card = (N - 1).choose (m - 1) := by
  let I := Finset.Icc 1 N
  have hbij : Finset.card ((I.erase a).powersetCard (m - 1)) =
      Finset.card ((I.powersetCard m).filter (a ∈ ·)) := by
    refine Finset.card_bij (fun T _ ↦ insert a T) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      have ha_not : a ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨⟨Finset.insert_subset ha (hT.1.trans (Finset.erase_subset _ _)), ?_⟩,
        Finset.mem_insert_self a T⟩
      rw [Finset.card_insert_of_notMem ha_not, hT.2]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_powersetCard] at hT₁ hT₂
      have ha₁ : a ∉ T₁ := fun h ↦ (Finset.mem_erase.mp (hT₁.1 h)).1 rfl
      have ha₂ : a ∉ T₂ := fun h ↦ (Finset.mem_erase.mp (hT₂.1 h)).1 rfl
      have h1 := congrArg (fun s ↦ s.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      refine ⟨S.erase a, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hS.2⟩
      · exact Finset.erase_subset_erase a hS.1.1
      · rw [Finset.card_erase_of_mem hS.2, hS.1.2]
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem ha, Nat.card_Icc]
  simp

/-- Number of `m`-element subsets in `SubsetOmega N m` containing a given `a ∈ Finset.Icc 1 N`. -/
theorem card_subsetOmega_mem {N m a : ℕ} (hm1 : 1 ≤ m) (ha : a ∈ Finset.Icc 1 N) :
    (Finset.univ.filter (fun S : SubsetOmega N m ↦ a ∈ S.sets)).card =
      (N - 1).choose (m - 1) := by
  have hbij : (Finset.univ.filter (fun S : SubsetOmega N m ↦ a ∈ S.sets)).card =
      ((Finset.Icc 1 N).powersetCard m |>.filter (a ∈ ·)).card := by
    refine Finset.card_bij (fun S _ ↦ S.sets) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      exact ⟨S.mem_powersetCard, hS.2⟩
    · intro S₁ _ S₂ _ heq
      exact SubsetOmega.ext heq
    · intro T hT
      rw [Finset.mem_filter] at hT
      exact ⟨⟨T, hT.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.2⟩, rfl⟩
  rw [hbij, card_powersetCard_filter_mem hm1 ha]

private lemma card_powersetCard_filter_mem_two {N m a b : ℕ} (hm2 : 2 ≤ m)
    (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) (hab : a ≠ b) :
    ((Finset.Icc 1 N).powersetCard m |>.filter (fun S ↦ a ∈ S ∧ b ∈ S)).card =
      (N - 2).choose (m - 2) := by
  let I := Finset.Icc 1 N
  let J := (I.erase a).erase b
  have hb_er : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hbij : Finset.card (J.powersetCard (m - 2)) =
      Finset.card ((I.powersetCard m).filter (fun S ↦ a ∈ S ∧ b ∈ S)) := by
    refine Finset.card_bij (fun T _ ↦ insert a (insert b T)) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hbT : b ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have haT : a ∉ T := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT.1 h))).1 rfl
      have ha_ins : a ∉ insert b T := by
        rw [Finset.mem_insert]
        exact not_or.mpr ⟨hab, haT⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset ha (Finset.insert_subset hb
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩,
        Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
      rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbT, hT.2]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_powersetCard] at hT₁ hT₂
      have hb₁ : b ∉ T₁ := fun h ↦ (Finset.mem_erase.mp (hT₁.1 h)).1 rfl
      have hb₂ : b ∉ T₂ := fun h ↦ (Finset.mem_erase.mp (hT₂.1 h)).1 rfl
      have ha₁ : a ∉ insert b T₁ := by
        rw [Finset.mem_insert]
        exact not_or.mpr
          ⟨hab, fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT₁.1 h))).1 rfl⟩
      have ha₂ : a ∉ insert b T₂ := by
        rw [Finset.mem_insert]
        exact not_or.mpr
          ⟨hab, fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT₂.1 h))).1 rfl⟩
      have h1 := congrArg (fun s ↦ (s.erase a).erase b) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂,
        Finset.erase_insert hb₁, Finset.erase_insert hb₂] using h1
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      have hb_erS : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS.2.2⟩
      refine ⟨(S.erase a).erase b, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.erase_subset_erase b (Finset.erase_subset_erase a hS.1.1)
      · rw [Finset.card_erase_of_mem hb_erS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
        omega
      · rw [Finset.insert_erase hb_erS, Finset.insert_erase hS.2.1]
  rw [← hbij, Finset.card_powersetCard]
  have hJ : J.card = N - 2 := by
    dsimp [J]
    rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha, Nat.card_Icc]
    omega
  rw [hJ]

/-- Number of `m`-element subsets in `SubsetOmega N m` containing two distinct elements
`a, b ∈ Finset.Icc 1 N` (`0` when `m < 2`, and `(N - 2).choose (m - 2)` when `2 ≤ m`). -/
theorem card_subsetOmega_mem_two {N m a b : ℕ} (ha : a ∈ Finset.Icc 1 N)
    (hb : b ∈ Finset.Icc 1 N) (hab : a ≠ b) :
    (Finset.univ.filter (fun S : SubsetOmega N m ↦ a ∈ S.sets ∧ b ∈ S.sets)).card =
      if 2 ≤ m then (N - 2).choose (m - 2) else 0 := by
  split_ifs with hm2
  · have hbij : (Finset.univ.filter (fun S : SubsetOmega N m ↦ a ∈ S.sets ∧ b ∈ S.sets)).card =
        ((Finset.Icc 1 N).powersetCard m |>.filter (fun S ↦ a ∈ S ∧ b ∈ S)).card := by
      refine Finset.card_bij (fun S _ ↦ S.sets) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS ⊢
        exact ⟨S.mem_powersetCard, hS.2⟩
      · intro S₁ _ S₂ _ heq
        exact SubsetOmega.ext heq
      · intro T hT
        rw [Finset.mem_filter] at hT
        exact ⟨⟨T, hT.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.2⟩, rfl⟩
    rw [hbij, card_powersetCard_filter_mem_two hm2 ha hb hab]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨haS, hbS⟩
    have h2 : 2 ≤ S.sets.card := Finset.one_lt_card.mpr ⟨a, haS, b, hbS, hab⟩
    rw [S.card_sets] at h2
    omega

private lemma add_one_mul_choose_eq' (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      calc (n + 1 + 1) * (n + 1).choose (k + 1)
          = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) +
              (n.choose k + n.choose (k + 1)) := by
            rw [Nat.choose_succ_succ]; ring
        _ = (k + 1) * (n + 1).choose (k + 1) + (k + 2) * (n + 1).choose (k + 2) +
              (n + 1).choose (k + 1) := by
            rw [ih k, ih (k + 1), Nat.choose_succ_succ]
        _ = (k + 2) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) := by ring
        _ = (k + 2) * (n + 2).choose (k + 2) := by rw [← Nat.choose_succ_succ]

private lemma choose_ratio_one {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ((N - 1).choose (m - 1) : ℝ) / (N.choose m : ℝ) = (m : ℝ) / (N : ℝ) := by
  have hN1 : 1 ≤ N := hm1.trans hmN
  have hpos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat : N * (N - 1).choose (m - 1) = m * N.choose m := by
    have h := add_one_mul_choose_eq' (N - 1) (m - 1)
    rwa [Nat.sub_add_cancel hN1, Nat.sub_add_cancel hm1] at h
  have hreal : (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) = (m : ℝ) * (N.choose m : ℝ) := by
    exact_mod_cast hnat
  rw [div_eq_div_iff hpos.ne' hNpos.ne']
  linarith

private lemma choose_ratio_two {N m : ℕ} (hN2 : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ((if 2 ≤ m then (N - 2).choose (m - 2) else 0 : ℕ) : ℝ) / (N.choose m : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  split_ifs with hm2
  · have hpos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmN)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hnat1 : N * (N - 1).choose (m - 1) = m * N.choose m := by
      have h := add_one_mul_choose_eq' (N - 1) (m - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hm1] at h
    have hnat2 : (N - 1) * (N - 2).choose (m - 2) = (m - 1) * (N - 1).choose (m - 1) := by
      have h := add_one_mul_choose_eq' (N - 2) (m - 2)
      have hNsub : N - 2 + 1 = N - 1 := by omega
      have hmsub : m - 2 + 1 = m - 1 := by omega
      rwa [hNsub, hmsub] at h
    have hnat : N * ((N - 1) * (N - 2).choose (m - 2)) = m * ((m - 1) * N.choose m) := by
      calc N * ((N - 1) * (N - 2).choose (m - 2))
          = N * ((m - 1) * (N - 1).choose (m - 1)) := by rw [hnat2]
        _ = (m - 1) * (N * (N - 1).choose (m - 1)) := by ring
        _ = (m - 1) * (m * N.choose m) := by rw [hnat1]
        _ = m * ((m - 1) * N.choose m) := by ring
    have hreal : (N : ℝ) * (((N : ℝ) - 1) * ((N - 2).choose (m - 2) : ℝ)) =
        (m : ℝ) * (((m : ℝ) - 1) * (N.choose m : ℝ)) := by
      have hc := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hm1] at hc
      exact hc
    rw [div_eq_div_iff hpos.ne' (mul_ne_zero hN0 hNm1)]
    linarith
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    simp

end Combinatorics

/-! ### Master expectation identities for subset sums -/

section MasterExpectations

/-- Expectation of a linear subset sum $\sum_{a \in S} f(a)$ over `uniformSubsetMeasure N m`. -/
theorem integral_linear_subset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (f : ℕ → E) :
    ∫ S : SubsetOmega N m, (∑ a ∈ S.sets, f a) ∂(uniformSubsetMeasure N m) =
      ((m : ℝ) / (N : ℝ)) • ∑ a ∈ Finset.Icc 1 N, f a := by
  rw [integral_uniformSubsetMeasure]
  have hsum : (∑ S : SubsetOmega N m, ∑ a ∈ S.sets, f a) =
      ∑ a ∈ Finset.Icc 1 N, ((N - 1).choose (m - 1) : ℝ) • f a := by
    have hrew : ∀ S : SubsetOmega N m, (∑ a ∈ S.sets, f a) =
        ∑ a ∈ Finset.Icc 1 N, if a ∈ S.sets then f a else 0 := fun S ↦ by
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun ha ↦ ⟨S.sets_subset ha, ha⟩, fun h ↦ h.2⟩
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_subsetOmega_mem hm1 ha,
      Nat.cast_smul_eq_nsmul]
  rw [hsum, ← Finset.smul_sum, smul_smul, inv_mul_eq_div, choose_ratio_one hm1 hmN]

/-- Master expectation formula for products of two complex subset sums
$(\sum_{a \in S} f(a)) (\sum_{b \in S} g(b))$ under `uniformSubsetMeasure N m`. -/
theorem integral_mul_subset_sum {N m : ℕ} (hN2 : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (f g : ℕ → ℂ) :
    ∫ S : SubsetOmega N m, (∑ a ∈ S.sets, f a) * (∑ b ∈ S.sets, g b)
        ∂(uniformSubsetMeasure N m) =
      (((m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) : ℝ) : ℂ) *
        (∑ a ∈ Finset.Icc 1 N, f a * g a) +
      (((m : ℝ) * ((m : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) : ℝ) : ℂ) *
        ((∑ a ∈ Finset.Icc 1 N, f a) * (∑ b ∈ Finset.Icc 1 N, g b)) := by
  let I := Finset.Icc 1 N
  rw [integral_uniformSubsetMeasure]
  have hprod : ∀ S : SubsetOmega N m,
      (∑ a ∈ S.sets, f a) * (∑ b ∈ S.sets, g b) =
        ∑ a ∈ I, ∑ b ∈ I, if a ∈ S.sets ∧ b ∈ S.sets then f a * g b else 0 := fun S ↦ by
    rw [Finset.sum_mul_sum]
    have h1 : ∀ a ∈ S.sets, (∑ b ∈ S.sets, f a * g b) =
        ∑ b ∈ I, if a ∈ S.sets ∧ b ∈ S.sets then f a * g b else 0 := fun a ha ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      simp only [Finset.mem_filter]
      exact ⟨fun hb ↦ ⟨S.sets_subset hb, ha, hb⟩, fun h ↦ h.2.2⟩
    rw [Finset.sum_congr rfl h1]
    have h2 : ∀ a ∈ I \ S.sets,
        (∑ b ∈ I, if a ∈ S.sets ∧ b ∈ S.sets then f a * g b else 0) = 0 := fun a ha ↦ by
      have ha_not : a ∉ S.sets := (Finset.mem_sdiff.mp ha).2
      simp [ha_not]
    rw [← Finset.sum_sdiff (fun x hx ↦ S.sets_subset hx), Finset.sum_eq_zero h2, zero_add]
  simp_rw [hprod]
  rw [Finset.sum_comm]
  have hswap : ∀ a ∈ I, (∑ S : SubsetOmega N m, ∑ b ∈ I,
      if a ∈ S.sets ∧ b ∈ S.sets then f a * g b else 0) =
      ∑ b ∈ I, (∑ S : SubsetOmega N m, if a ∈ S.sets ∧ b ∈ S.sets then f a * g b else 0) :=
    fun a _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  have hsplit : ∀ a ∈ I, (∑ b ∈ I, ∑ S : SubsetOmega N m,
      if a ∈ S.sets ∧ b ∈ S.sets then f a * g b else 0) =
      (((N - 1).choose (m - 1) : ℕ) : ℂ) * (f a * g a) +
      (((if 2 ≤ m then (N - 2).choose (m - 2) else 0 : ℕ) : ℂ) *
        ∑ b ∈ I.erase a, f a * g b) := fun a ha ↦ by
    rw [← Finset.add_sum_erase I _ ha]
    congr 1
    · simp only [and_self]
      rw [← Finset.sum_filter, Finset.sum_const, card_subsetOmega_mem hm1 ha, nsmul_eq_mul]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      have hbI : b ∈ I := Finset.mem_of_mem_erase hb
      rw [← Finset.sum_filter, Finset.sum_const, card_subsetOmega_mem_two ha hbI hab, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hoff : (∑ a ∈ I, ∑ b ∈ I.erase a, f a * g b) =
      (∑ a ∈ I, f a) * (∑ b ∈ I, g b) - ∑ a ∈ I, f a * g a := by
    have h1 : ∀ a ∈ I, (∑ b ∈ I.erase a, f a * g b) =
        (∑ b ∈ I, f a * g b) - f a * g a := fun a ha ↦
      eq_sub_of_add_eq' (Finset.add_sum_erase I (fun b ↦ f a * g b) ha)
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
  rw [hoff, Algebra.smul_def, Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_natCast]
  set c₁ : ℝ := ((N - 1).choose (m - 1) : ℝ) / (N.choose m : ℝ)
  set c₂ : ℝ := ((if 2 ≤ m then (N - 2).choose (m - 2) else 0 : ℕ) : ℝ) / (N.choose m : ℝ)
  have hc₁ : c₁ = (m : ℝ) / (N : ℝ) := choose_ratio_one hm1 hmN
  have hc₂ : c₂ = (m : ℝ) * ((m : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) :=
    choose_ratio_two hN2 hm1 hmN
  have hcombine : (N.choose m : ℂ)⁻¹ *
      ((((N - 1).choose (m - 1) : ℕ) : ℂ) * (∑ a ∈ I, f a * g a) +
        (((if 2 ≤ m then (N - 2).choose (m - 2) else 0 : ℕ) : ℂ) *
          ((∑ a ∈ I, f a) * (∑ b ∈ I, g b) - ∑ a ∈ I, f a * g a))) =
      ((c₁ - c₂ : ℝ) : ℂ) * (∑ a ∈ I, f a * g a) +
        (c₂ : ℂ) * ((∑ a ∈ I, f a) * (∑ b ∈ I, g b)) := by
    dsimp [c₁, c₂]
    split_ifs <;> · push_cast; ring
  rw [hcombine, hc₁, hc₂]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  dsimp only [I]
  field_simp [hN0, hNm1]
  ring

end MasterExpectations

/-! ### Exact first and second moments of `rvX`, `rvU`, and `rvV` (Eq. (4)–(6)) -/

section Moments

/-- Eq. (4) (`main.tex:196`): for $1 \le l \le N - 1$ and $1 \le m \le N$,
$\mathbb{E}[X_l(m, N)] = 0$. -/
theorem integral_rvX_eq_zero {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∫ S, rvX N l m S ∂(uniformSubsetMeasure N m) = 0 := by
  have hN0 : N ≠ 0 := by omega
  simp_rw [rvX_def]
  rw [integral_linear_subset_sum hm1 hmN (rootUnit N l),
    sum_rootUnit_Icc_eq_zero hN0 hl1 hl2, smul_zero]

/-- Eq. (4) (`main.tex:196`): for $1 \le l \le N - 1$ and $1 \le m \le N$,
$\mathbb{E}[U_l(m, N)] = 0$. -/
theorem integral_rvU_eq_zero {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∫ S, rvU N l m S ∂(uniformSubsetMeasure N m) = 0 := by
  have hint : Integrable (rvX N l m) (uniformSubsetMeasure N m) := Integrable.of_finite
  have h := (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint).symm
  change (∫ S, rvX N l m S ∂(uniformSubsetMeasure N m)).re =
    ∫ S, rvU N l m S ∂(uniformSubsetMeasure N m) at h
  rw [← h, integral_rvX_eq_zero hl1 hl2 hm1 hmN, Complex.zero_re]

/-- Eq. (4) (`main.tex:196`): for $1 \le l \le N - 1$ and $1 \le m \le N$,
$\mathbb{E}[V_l(m, N)] = 0$. -/
theorem integral_rvV_eq_zero {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∫ S, rvV N l m S ∂(uniformSubsetMeasure N m) = 0 := by
  have hint : Integrable (rvX N l m) (uniformSubsetMeasure N m) := Integrable.of_finite
  have h := (ContinuousLinearMap.integral_comp_comm Complex.imCLM hint).symm
  change (∫ S, rvX N l m S ∂(uniformSubsetMeasure N m)).im =
    ∫ S, rvV N l m S ∂(uniformSubsetMeasure N m) at h
  rw [← h, integral_rvX_eq_zero hl1 hl2 hm1 hmN, Complex.zero_im]

/-- Eq. (5) (`main.tex:201`): for $1 \le l \le N - 1$ and $1 \le m \le N$,
$\mathbb{E}[|X_l(m, N)|^2] = \frac{m(N - m)}{N - 1}$. -/
theorem integral_norm_sq_rvX_eq {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∫ S, ‖rvX N l m S‖ ^ 2 ∂(uniformSubsetMeasure N m) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) := by
  have hN2 : 2 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  have hC : ∫ S, ((‖rvX N l m S‖ ^ 2 : ℝ) : ℂ) ∂(uniformSubsetMeasure N m) =
      (((m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) : ℝ) : ℂ) := by
    have hpt : ∀ S : SubsetOmega N m, ((‖rvX N l m S‖ ^ 2 : ℝ) : ℂ) =
        (∑ a ∈ S.sets, rootUnit N l a) * (∑ b ∈ S.sets, star (rootUnit N l b)) := fun S ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, rvX_def, map_sum]
      simp only [Complex.star_def]
    simp_rw [hpt]
    rw [integral_mul_subset_sum hN2 hm1 hmN (rootUnit N l) (fun b ↦ star (rootUnit N l b))]
    have hdiag : (∑ a ∈ Finset.Icc 1 N, rootUnit N l a * star (rootUnit N l a)) = (N : ℂ) := by
      have h1 : ∀ a ∈ Finset.Icc 1 N, rootUnit N l a * star (rootUnit N l a) = 1 := fun a _ ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rootUnit]
        norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
      simp
    rw [hdiag, sum_rootUnit_Icc_eq_zero hN0 hl1 hl2, zero_mul, mul_zero, add_zero]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    field_simp [hNne]
  have hre := congrArg Complex.re hC
  have hint : Integrable (fun S ↦ ((‖rvX N l m S‖ ^ 2 : ℝ) : ℂ)) (uniformSubsetMeasure N m) :=
    Integrable.of_finite
  have hcomm := (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint).symm
  change (∫ S, ((‖rvX N l m S‖ ^ 2 : ℝ) : ℂ) ∂(uniformSubsetMeasure N m)).re =
    ∫ S, ‖rvX N l m S‖ ^ 2 ∂(uniformSubsetMeasure N m) at hcomm
  rw [hcomm, Complex.ofReal_re] at hre
  exact hre

/-- Complex second moment $\mathbb{E}[X_l(m, N)^2] = 0$ for $1 \le l \le N - 1$, $1 \le m \le N$,
and $N \ne 2l$. -/
theorem integral_rvX_sq_eq_zero {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN2l : N ≠ 2 * l) :
    ∫ S, (rvX N l m S) ^ 2 ∂(uniformSubsetMeasure N m) = 0 := by
  have hN2 : 2 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  have hpt : ∀ S : SubsetOmega N m, (rvX N l m S) ^ 2 =
      (∑ a ∈ S.sets, rootUnit N l a) * (∑ b ∈ S.sets, rootUnit N l b) := fun S ↦ by
    rw [sq, rvX_def]
  simp_rw [hpt]
  rw [integral_mul_subset_sum hN2 hm1 hmN (rootUnit N l) (rootUnit N l)]
  simp_rw [← sq]
  rw [sum_rootUnit_sq_Icc_eq_zero hN0 hl1 hl2 hN2l,
    sum_rootUnit_Icc_eq_zero hN0 hl1 hl2, mul_zero, zero_pow two_ne_zero, mul_zero, add_zero]

/-- Eq. (6) (`main.tex:207`): for $1 \le l \le N - 1$, $1 \le m \le N$, and $N \ne 2l$,
$\mathbb{E}[U_l(m, N)^2] = \frac{m(N - m)}{2(N - 1)}$. -/
theorem integral_rvU_sq_eq {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN2l : N ≠ 2 * l) :
    ∫ S, (rvU N l m S) ^ 2 ∂(uniformSubsetMeasure N m) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1)) := by
  have hint_sq : Integrable (fun S ↦ (rvX N l m S) ^ 2) (uniformSubsetMeasure N m) :=
    Integrable.of_finite
  have hint_U : Integrable (fun S ↦ (rvU N l m S) ^ 2) (uniformSubsetMeasure N m) :=
    Integrable.of_finite
  have hint_V : Integrable (fun S ↦ (rvV N l m S) ^ 2) (uniformSubsetMeasure N m) :=
    Integrable.of_finite
  have hdiff : (∫ S, (rvU N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) -
      (∫ S, (rvV N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) = 0 := by
    have hre : ((∫ S, (rvX N l m S) ^ 2 ∂(uniformSubsetMeasure N m))).re = 0 := by
      rw [integral_rvX_sq_eq_zero hl1 hl2 hm1 hmN hN2l, Complex.zero_re]
    have hcomm := (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_sq).symm
    change ((∫ S, (rvX N l m S) ^ 2 ∂(uniformSubsetMeasure N m))).re =
      ∫ S, ((rvX N l m S) ^ 2).re ∂(uniformSubsetMeasure N m) at hcomm
    have hpt : ∀ S : SubsetOmega N m,
        ((rvX N l m S) ^ 2).re = (rvU N l m S) ^ 2 - (rvV N l m S) ^ 2 := fun S ↦ by
      rw [sq, Complex.mul_re, rvU_def, rvV_def, sq, sq]
    simp_rw [hpt] at hcomm
    rw [hcomm, integral_sub hint_U hint_V] at hre
    exact hre
  have hsum : (∫ S, (rvU N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) +
      (∫ S, (rvV N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) := by
    rw [← integral_add hint_U hint_V]
    simp_rw [← norm_sq_rvX_eq]
    exact integral_norm_sq_rvX_eq hl1 hl2 hm1 hmN
  have hhalf : (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) =
      2 * ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1))) := by
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      linarith
    field_simp [hNm1]
  linarith

/-- Eq. (6) (`main.tex:207`): for $1 \le l \le N - 1$, $1 \le m \le N$, and $N \ne 2l$,
$\mathbb{E}[V_l(m, N)^2] = \frac{m(N - m)}{2(N - 1)}$. -/
theorem integral_rvV_sq_eq {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN2l : N ≠ 2 * l) :
    ∫ S, (rvV N l m S) ^ 2 ∂(uniformSubsetMeasure N m) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1)) := by
  have hint_U : Integrable (fun S ↦ (rvU N l m S) ^ 2) (uniformSubsetMeasure N m) :=
    Integrable.of_finite
  have hint_V : Integrable (fun S ↦ (rvV N l m S) ^ 2) (uniformSubsetMeasure N m) :=
    Integrable.of_finite
  have hsum : (∫ S, (rvU N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) +
      (∫ S, (rvV N l m S) ^ 2 ∂(uniformSubsetMeasure N m)) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) := by
    rw [← integral_add hint_U hint_V]
    simp_rw [← norm_sq_rvX_eq]
    exact integral_norm_sq_rvX_eq hl1 hl2 hm1 hmN
  have hU := integral_rvU_sq_eq hl1 hl2 hm1 hmN hN2l
  have hhalf : (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) =
      2 * ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1))) := by
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      linarith
    field_simp [hNm1]
  linarith

/-- When $N = 2l$ ($l \ge 1$), every root $e^{-i 2 n l \pi / (2l)} = (-1)^n$ is real, so
$V_l(m, 2l) = 0$ identically. -/
theorem rvV_eq_zero_of_eq_two_mul {N l m : ℕ} (hl : 1 ≤ l) (hN2l : N = 2 * l)
    (S : SubsetOmega N m) : rvV N l m S = 0 := by
  subst hN2l
  rw [rvV_def, rvX_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [rootUnit_im]
  have harg : 2 * Real.pi * (n : ℝ) * (l : ℝ) / ((2 * l : ℕ) : ℝ) = (n : ℝ) * Real.pi := by
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hl0]
  rw [harg, Real.sin_nat_mul_pi, neg_zero]

/-- When $N = 2l$ ($1 \le l \le N - 1$, $1 \le m \le N$), $U_l(m, 2l)^2 = |X_l(m, 2l)|^2$ and
$\mathbb{E}[U_l(m, 2l)^2] = \frac{m(N - m)}{N - 1}$. -/
theorem integral_rvU_sq_eq_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hN2l : N = 2 * l) :
    ∫ S, (rvU N l m S) ^ 2 ∂(uniformSubsetMeasure N m) =
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) := by
  have hpt : ∀ S : SubsetOmega N m, (rvU N l m S) ^ 2 = ‖rvX N l m S‖ ^ 2 := fun S ↦ by
    rw [norm_sq_rvX_eq, rvV_eq_zero_of_eq_two_mul hl1 hN2l S, zero_pow two_ne_zero, add_zero]
  simp_rw [hpt]
  exact integral_norm_sq_rvX_eq hl1 hl2 hm1 hmN

end Moments

end Papers.arxiv_1803_04521

end
