module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kayal, Chandan Saha, Sébastien
   Tavenas, "On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree",
   toc-v014a016, DOI: https://doi.org/10.4086/toc.2018.v014a016. Original paper copyright (c)
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_v014a016.Circuits
public import Papers.toc_v014a016.HomogeneousDecomp
public import Papers.toc_v014a016.ConstDepthDecomp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SetFamily.LYM

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Monomials and Homogeneous Multi-r-ic Formula Lower Bounds

This module formalizes Sections 4.2–4.3 (Definition 4.5, Lemma 4.6, Theorem 4.7, Lemma 4.8,
Lemma 4.9, Claim 4.10, target polynomial `P_{N,r}`, Proposition 4.11) together with the main
homogeneous formula lower bounds **Theorem 1.2** and **Theorem 1.3** (and Remark 5.7) of Kayal,
Saha, and Tavenas (`toc-v014a016`, `doi:10.4086/toc.2018.v014a016`).

## Main definitions

* `Papers.toc_v014a016.IsExtremalMonomial`, `Papers.toc_v014a016.extremalMonomials`:
  `d`-extremal monomials (Definition 4.5).
* `Papers.toc_v014a016.targetPolyP`: the explicit homogeneous multi-`r`-ic target polynomial
  `P_{N, r}` (Eq. (4.38)).

## Main results

* `Papers.toc_v014a016.sperner_theorem`: Theorem 4.7 (Sperner's theorem, via Mathlib's
  `IsAntichain.sperner`).
* `Papers.toc_v014a016.card_extremalMonomials_le_of_isHomogeneous`: Lemma 4.8.
* `Papers.toc_v014a016.card_extremal_partner_le`: Claim 4.10.
* `Papers.toc_v014a016.card_extremalMonomials_prod_le`: Lemma 4.9.
* `Papers.toc_v014a016.card_extremalMonomials_le_of_hasForm`: Lemma 4.6.
* `Papers.toc_v014a016.targetPolyP_depthThree_upper_bound`: Proposition 4.11.
* `Papers.toc_v014a016.theorem_1_2_lower_bound`, `Papers.toc_v014a016.theorem_1_2`:
  Theorem 1.2 (`2^Ω(log² N)` lower bound + depth-3 upper bound for `P_{N,r}`).
* `Papers.toc_v014a016.theorem_1_3_explicit`, `Papers.toc_v014a016.theorem_1_3`:
  Theorem 1.3 and Remark 5.7 (constant-depth homogeneous multi-`r`-ic lower bound).
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

variable {K : Type*} {N : ℕ}

/-! ### Definition 4.5 & Theorem 4.7: Extremal Monomials and Sperner's Theorem -/

/-- A monomial exponent vector `m` is `d`-extremal if for every variable `x_j`, its degree `m j`
is either `0` or `d j` (Definition 4.5). -/
def IsExtremalMonomial (d : Fin N → ℕ) (m : Fin N →₀ ℕ) : Prop :=
  ∀ j, m j = 0 ∨ m j = d j

/-- The finset of `d`-extremal monomials appearing with nonzero coefficient in `f`. -/
noncomputable def extremalMonomials [CommSemiring K] (d : Fin N → ℕ)
    (f : MvPolynomial (Fin N) K) : Finset (Fin N →₀ ℕ) := by
  classical
  exact f.support.filter (IsExtremalMonomial d)

/-- The number of `d`-extremal monomials is sub-additive across finite sums. -/
theorem card_extremalMonomials_sum_le [CommSemiring K] {ι : Type*} (d : Fin N → ℕ)
    (s : Finset ι) (T : ι → MvPolynomial (Fin N) K) :
    (extremalMonomials d (∑ i ∈ s, T i)).card ≤ ∑ i ∈ s, (extremalMonomials d (T i)).card := by
  classical
  have hsub : extremalMonomials d (∑ i ∈ s, T i) ⊆ s.biUnion fun i ↦ extremalMonomials d (T i) := by
    intro m hm
    rw [extremalMonomials, Finset.mem_filter] at hm
    have hmem : m ∈ s.biUnion fun i ↦ (T i).support :=
      MvPolynomial.support_sum hm.1
    obtain ⟨i, hi, hmi⟩ := Finset.mem_biUnion.mp hmem
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hmi, hm.2⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- **Theorem 4.7 (Sperner's Theorem)**: any antichain in `Finset α` has cardinality at most
`(|α|).choose (|α| / 2)` (directly recalling Mathlib's `IsAntichain.sperner`). -/
theorem sperner_theorem {α : Type*} [Fintype α] {𝒜 : Finset (Finset α)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    𝒜.card ≤ (Fintype.card α).choose (Fintype.card α / 2) :=
  h𝒜.sperner

/-! ### Lemma 4.8, Claim 4.10, Lemma 4.9, and Lemma 4.6 -/

/-- **Lemma 4.8 (combinatorial form)**: if `g` is a homogeneous multi-`d`-ic polynomial and
`N₁ = |Supp(d)|`, then the number of `d`-extremal monomials in `g` is at most
`N₁.choose (N₁ / 2)`. -/
theorem card_extremalMonomials_le_choose [CommSemiring K] {d : Fin N → ℕ}
    {g : MvPolynomial (Fin N) K} {deg : ℕ} (hg_hom : g.IsHomogeneous deg) :
    (extremalMonomials d g).card ≤ (degSupp d).card.choose ((degSupp d).card / 2) := by
  classical
  set S := degSupp d
  let toSet : (Fin N →₀ ℕ) → Finset S := fun m ↦ Finset.univ.filter fun j : S ↦ m j.1 = d j.1
  let 𝒜 : Finset (Finset S) := (extremalMonomials d g).image toSet
  have hinj : Set.InjOn toSet (extremalMonomials d g) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hex₁ : IsExtremalMonomial d m₁ := (Finset.mem_filter.mp hm₁).2
    have hex₂ : IsExtremalMonomial d m₂ := (Finset.mem_filter.mp hm₂).2
    ext j
    by_cases hj : j ∈ S
    · have hiff : m₁ j = d j ↔ m₂ j = d j := by
        have hmem := Finset.ext_iff.mp heq ⟨j, hj⟩
        simpa [toSet] using hmem
      have hdj : d j ≠ 0 := mem_degSupp.mp hj
      rcases hex₁ j with h1 | h1 <;> rcases hex₂ j with h2 | h2
      · rw [h1, h2]
      · exact absurd (hiff.mpr h2) (by rw [h1]; exact hdj.symm)
      · exact absurd (hiff.mp h1) (by rw [h2]; exact hdj.symm)
      · rw [h1, h2]
    · have hdj : d j = 0 := by simpa [S, mem_degSupp] using hj
      rcases hex₁ j with h1 | h1 <;> rcases hex₂ j with h2 | h2 <;> omega
  have hdeg_eq : ∀ m ∈ extremalMonomials d g, ∑ j ∈ toSet m, d j.1 = deg := fun m hm ↦ by
    have hsupp : m ∈ g.support := (Finset.mem_filter.mp hm).1
    have hex : IsExtremalMonomial d m := (Finset.mem_filter.mp hm).2
    have htot : ∑ j : Fin N, m j = deg := by
      have hdeg := hg_hom (MvPolynomial.mem_support_iff.mp hsupp)
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      have hsub : ∑ j ∈ m.support, m j = ∑ j : Fin N, m j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        exact Finsupp.notMem_support_iff.mp hj
      rw [hsub] at hdeg
      exact hdeg
    rw [← htot]
    have h1 : ∑ j : Fin N, m j = ∑ j : S, m j.1 := by
      rw [Finset.sum_coe_sort S (fun j ↦ m j)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hdj : d j = 0 := by simpa [S, mem_degSupp] using hj
      rcases hex j with h0 | hd0 <;> omega
    rw [h1]
    have h2 : ∑ j : S, m j.1 = ∑ j ∈ toSet m, m j.1 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hne : m j.1 ≠ d j.1 := by simpa [toSet] using hj
      rcases hex j.1 with h0 | hd0
      · exact h0
      · exact absurd hd0 hne
    rw [h2]
    exact Finset.sum_congr rfl fun j hj ↦ ((Finset.mem_filter.mp hj).2).symm
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset S)) := by
    intro A₁ hA₁ A₂ hA₂ hne hsub
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₁)
    obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₂)
    have hssub : toSet m₁ ⊂ toSet m₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    obtain ⟨x, hx₂, hx₁⟩ := Finset.exists_of_ssubset hssub
    have hdx_pos : 0 < d x.1 := Nat.pos_of_ne_zero (mem_degSupp.mp x.2)
    have hlt : ∑ j ∈ toSet m₁, d j.1 < ∑ j ∈ toSet m₂, d j.1 := by
      have hsplit := Finset.sum_sdiff hsub (f := fun j : S ↦ d j.1)
      have hx_sdiff : x ∈ toSet m₂ \ toSet m₁ := Finset.mem_sdiff.mpr ⟨hx₂, hx₁⟩
      have hpos : 0 < ∑ j ∈ toSet m₂ \ toSet m₁, d j.1 :=
        lt_of_lt_of_le hdx_pos
          (Finset.single_le_sum (f := fun j : S ↦ d j.1) (fun _ _ ↦ Nat.zero_le _) hx_sdiff)
      omega
    rw [hdeg_eq m₁ hm₁, hdeg_eq m₂ hm₂] at hlt
    exact lt_irrefl deg hlt
  have hsperner := sperner_theorem hanti
  rw [Fintype.card_coe, Finset.card_image_of_injOn hinj] at hsperner
  exact hsperner

/-- **Lemma 4.8 (asymptotic upper bound)**: if `g` is homogeneous and `N₁ = |Supp(d)| ≥ 1`,
then `|(extremalMonomials d g)| ≤ 2^{N₁} / √N₁`. -/
theorem card_extremalMonomials_le_of_isHomogeneous [CommSemiring K] {d : Fin N → ℕ}
    {g : MvPolynomial (Fin N) K} {deg : ℕ} (hg_hom : g.IsHomogeneous deg)
    (hpos : 1 ≤ (degSupp d).card) :
    ((extremalMonomials d g).card : ℝ) ≤
      (2 : ℝ) ^ (degSupp d).card / Real.sqrt ((degSupp d).card : ℝ) :=
  (Nat.cast_le.mpr (card_extremalMonomials_le_choose hg_hom)).trans
    (choose_half_le_two_pow_div_sqrt hpos)

/-- The finset of monomials `m₂` in `g₂` whose sum `m₁ + m₂` is `(e + d₂)`-extremal. -/
noncomputable def extremalPartners [CommSemiring K] (e d₂ : Fin N → ℕ) (m₁ : Fin N →₀ ℕ)
    (g₂ : MvPolynomial (Fin N) K) : Finset (Fin N →₀ ℕ) := by
  classical
  exact g₂.support.filter fun m₂ ↦ IsExtremalMonomial (fun i ↦ e i + d₂ i) (m₁ + m₂)

/-- **Claim 4.10**: fix an `e`-extremal monomial `m₁` and a homogeneous multi-`d₂`-ic polynomial
`g₂`, with `d = e + d₂` and `Z = Supp(d₂) \ Supp(e)`. The number of monomials `m₂` in `g₂` such
that `m₁ + m₂` is `d`-extremal is at most `(|Z|).choose (|Z| / 2)`. -/
theorem card_extremal_partner_le_choose [CommSemiring K] {e d₂ : Fin N → ℕ}
    {m₁ : Fin N →₀ ℕ} (hm₁ : IsExtremalMonomial e m₁)
    {g₂ : MvPolynomial (Fin N) K} {deg₂ : ℕ} (hg₂_mr : IsMultiRPoly d₂ g₂)
    (hg₂_hom : g₂.IsHomogeneous deg₂) :
    (extremalPartners e d₂ m₁ g₂).card ≤
      (degSupp d₂ \ degSupp e).card.choose ((degSupp d₂ \ degSupp e).card / 2) := by
  classical
  set Z : Finset (Fin N) := degSupp d₂ \ degSupp e
  set P : Finset (Fin N →₀ ℕ) := extremalPartners e d₂ m₁ g₂
  -- For any `m₂ ∈ P`, outside `Z` the coordinate `m₂ j` is uniquely fixed by `m₁`.
  have hfixed : ∀ m₂ ∈ P, ∀ j : Fin N, j ∉ Z →
      m₂ j = if m₁ j = 0 then 0 else d₂ j := fun m₂ hm₂ j hjZ ↦ by
    have hm₂_supp : m₂ ∈ g₂.support := (Finset.mem_filter.mp hm₂).1
    have hm₂_ext : IsExtremalMonomial (fun i ↦ e i + d₂ i) (m₁ + m₂) := (Finset.mem_filter.mp hm₂).2
    have hm₂_le : m₂ j ≤ d₂ j :=
      (coeff_exp_le_degreeOf hm₂_supp j).trans (isMultiRPoly_iff.mp hg₂_mr j)
    by_cases hje : j ∈ degSupp e
    · have hej_pos : 0 < e j := Nat.pos_of_ne_zero (mem_degSupp.mp hje)
      rcases hm₁ j with h10 | h1e
      · simp only [h10, ↓reduceIte]
        rcases hm₂_ext j with hsum0 | hsumd
        · simp only [Finsupp.add_apply, h10, zero_add] at hsum0; exact hsum0
        · simp only [Finsupp.add_apply, h10, zero_add] at hsumd; omega
      · have h1ne : m₁ j ≠ 0 := by omega
        simp only [h1ne, ↓reduceIte]
        rcases hm₂_ext j with hsum0 | hsumd
        · simp only [Finsupp.add_apply] at hsum0; omega
        · simp only [Finsupp.add_apply] at hsumd; omega
    · have hd₂0 : d₂ j = 0 := by
        by_contra hne
        exact hjZ (Finset.mem_sdiff.mpr ⟨mem_degSupp.mpr hne, hje⟩)
      split_ifs <;> omega
  -- Inside `Z`, `e j = 0`, so `m₁ j = 0`, hence `m₂ j ∈ {0, d₂ j}` with `d₂ j > 0`.
  have hZ_ext : ∀ m₂ ∈ P, ∀ j ∈ Z, m₂ j = 0 ∨ m₂ j = d₂ j := fun m₂ hm₂ j hjZ ↦ by
    have hj_not_e : j ∉ degSupp e := (Finset.mem_sdiff.mp hjZ).2
    have hej0 : e j = 0 := by simpa [mem_degSupp] using hj_not_e
    have hm₁0 : m₁ j = 0 := by rcases hm₁ j with h | h <;> omega
    have hm₂_ext := (Finset.mem_filter.mp hm₂).2 j
    simpa [Finsupp.add_apply, hm₁0, hej0] using hm₂_ext
  let toSet : (Fin N →₀ ℕ) → Finset Z := fun m₂ ↦ Finset.univ.filter fun j : Z ↦ m₂ j.1 = d₂ j.1
  let 𝒜 : Finset (Finset Z) := P.image toSet
  have hinj : Set.InjOn toSet P := by
    intro a ha b hb heq
    ext j
    by_cases hjZ : j ∈ Z
    · have hiff : a j = d₂ j ↔ b j = d₂ j := by
        have hmem := Finset.ext_iff.mp heq ⟨j, hjZ⟩
        simpa [toSet] using hmem
      have hd₂ne : d₂ j ≠ 0 := mem_degSupp.mp (Finset.mem_sdiff.mp hjZ).1
      rcases hZ_ext a ha j hjZ with ha0 | had <;> rcases hZ_ext b hb j hjZ with hb0 | hbd
      · rw [ha0, hb0]
      · exact absurd (hiff.mpr hbd) (by rw [ha0]; exact hd₂ne.symm)
      · exact absurd (hiff.mp had) (by rw [hb0]; exact hd₂ne.symm)
      · rw [had, hbd]
    · rw [hfixed a ha j hjZ, hfixed b hb j hjZ]
  -- Total degree of `m₂ ∈ P` splits as `(∑ j ∈ toSet m₂, d₂ j) + const`.
  set constDeg : ℕ := ∑ j ∈ Finset.univ \ Z, if m₁ j = 0 then 0 else d₂ j
  have hdeg_split : ∀ m₂ ∈ P, (∑ j ∈ toSet m₂, d₂ j.1) + constDeg = deg₂ := fun m₂ hm₂ ↦ by
    have hm₂_supp : m₂ ∈ g₂.support := (Finset.mem_filter.mp hm₂).1
    have htot : ∑ j : Fin N, m₂ j = deg₂ := by
      have hdeg := hg₂_hom (MvPolynomial.mem_support_iff.mp hm₂_supp)
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      have hsub : ∑ j ∈ m₂.support, m₂ j = ∑ j : Fin N, m₂ j :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj
      rw [hsub] at hdeg
      exact hdeg
    rw [← htot]
    have hpart : (∑ j ∈ Z, m₂ j) + (∑ j ∈ Finset.univ \ Z, m₂ j) = ∑ j : Fin N, m₂ j := by
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ Z)
    rw [← hpart]
    congr 1
    · rw [← Finset.sum_coe_sort Z (fun j ↦ m₂ j)]
      have h2 : ∑ j : Z, m₂ j.1 = ∑ j ∈ toSet m₂, m₂ j.1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hne : m₂ j.1 ≠ d₂ j.1 := by simpa [toSet] using hj
        rcases hZ_ext m₂ hm₂ j.1 j.2 with h0 | hd0
        · exact h0
        · exact absurd hd0 hne
      rw [h2]
      exact Finset.sum_congr rfl fun j hj ↦ ((Finset.mem_filter.mp hj).2).symm
    · exact Finset.sum_congr rfl fun j hj ↦ (hfixed m₂ hm₂ j (Finset.mem_sdiff.mp hj).2).symm
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset Z)) := by
    intro A₁ hA₁ A₂ hA₂ hne hsub
    obtain ⟨m₁', hm₁', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₁)
    obtain ⟨m₂', hm₂', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₂)
    have hssub : toSet m₁' ⊂ toSet m₂' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    obtain ⟨x, hx₂, hx₁⟩ := Finset.exists_of_ssubset hssub
    have hdx_pos : 0 < d₂ x.1 := Nat.pos_of_ne_zero (mem_degSupp.mp (Finset.mem_sdiff.mp x.2).1)
    have hlt : ∑ j ∈ toSet m₁', d₂ j.1 < ∑ j ∈ toSet m₂', d₂ j.1 := by
      have hsplit := Finset.sum_sdiff hsub (f := fun j : Z ↦ d₂ j.1)
      have hx_sdiff : x ∈ toSet m₂' \ toSet m₁' := Finset.mem_sdiff.mpr ⟨hx₂, hx₁⟩
      have hpos : 0 < ∑ j ∈ toSet m₂' \ toSet m₁', d₂ j.1 :=
        lt_of_lt_of_le hdx_pos
          (Finset.single_le_sum (f := fun j : Z ↦ d₂ j.1) (fun _ _ ↦ Nat.zero_le _) hx_sdiff)
      omega
    have h1 := hdeg_split m₁' hm₁'
    have h2 := hdeg_split m₂' hm₂'
    omega
  have hsperner := sperner_theorem hanti
  rw [Fintype.card_coe, Finset.card_image_of_injOn hinj] at hsperner
  exact hsperner

/-- **Claim 4.10 (real bound)** when `|Supp(d₂) \ Supp(e)| ≥ 1`. -/
theorem card_extremal_partner_le [CommSemiring K] {e d₂ : Fin N → ℕ}
    {m₁ : Fin N →₀ ℕ} (hm₁ : IsExtremalMonomial e m₁)
    {g₂ : MvPolynomial (Fin N) K} {deg₂ : ℕ} (hg₂_mr : IsMultiRPoly d₂ g₂)
    (hg₂_hom : g₂.IsHomogeneous deg₂) (hpos : 1 ≤ (degSupp d₂ \ degSupp e).card) :
    ((extremalPartners e d₂ m₁ g₂).card : ℝ) ≤
      (2 : ℝ) ^ (degSupp d₂ \ degSupp e).card /
        Real.sqrt ((degSupp d₂ \ degSupp e).card : ℝ) :=
  (Nat.cast_le.mpr (card_extremal_partner_le_choose hm₁ hg₂_mr hg₂_hom)).trans
    (choose_half_le_two_pow_div_sqrt hpos)

/-- Helper: every `(e + d₂)`-extremal monomial of `g₁ * g₂` (where `g₁` is multi-`e`-ic and `g₂`
is multi-`d₂`-ic) factors as `m₁ + m₂` with `m₁ ∈ extremalMonomials e g₁` and `m₂ ∈ g₂.support`. -/
private theorem card_extremalMonomials_mul_le [CommSemiring K] {e d₂ : Fin N → ℕ}
    {g₁ g₂ : MvPolynomial (Fin N) K} {deg₂ : ℕ}
    (hg₁_mr : IsMultiRPoly e g₁) (hg₂_mr : IsMultiRPoly d₂ g₂) (hg₂_hom : g₂.IsHomogeneous deg₂) :
    (extremalMonomials (fun i ↦ e i + d₂ i) (g₁ * g₂)).card ≤
      (extremalMonomials e g₁).card *
        (degSupp d₂ \ degSupp e).card.choose ((degSupp d₂ \ degSupp e).card / 2) := by
  classical
  let fiber : (Fin N →₀ ℕ) → Finset (Fin N →₀ ℕ) := fun m₁ ↦
    (extremalPartners e d₂ m₁ g₂).image (fun m₂ ↦ m₁ + m₂)
  have hsub : extremalMonomials (fun i ↦ e i + d₂ i) (g₁ * g₂) ⊆
      (extremalMonomials e g₁).biUnion fiber := by
    intro m hm
    rw [extremalMonomials, Finset.mem_filter] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul g₁ g₂ hm.1)
    have hm₁_ext : IsExtremalMonomial e m₁ := fun i ↦ by
      have hle₁ : m₁ i ≤ e i := (coeff_exp_le_degreeOf hm₁ i).trans (isMultiRPoly_iff.mp hg₁_mr i)
      have hle₂ : m₂ i ≤ d₂ i := (coeff_exp_le_degreeOf hm₂ i).trans (isMultiRPoly_iff.mp hg₂_mr i)
      rcases hm.2 i with h0 | hd
      · simp only [Finsupp.add_apply] at h0; left; omega
      · simp only [Finsupp.add_apply] at hd; right; omega
    exact Finset.mem_biUnion.mpr ⟨m₁, Finset.mem_filter.mpr ⟨hm₁, hm₁_ext⟩,
      Finset.mem_image.mpr ⟨m₂, Finset.mem_filter.mpr ⟨hm₂, hm.2⟩, rfl⟩⟩
  calc
    (extremalMonomials (fun i ↦ e i + d₂ i) (g₁ * g₂)).card
        ≤ ((extremalMonomials e g₁).biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ m₁ ∈ extremalMonomials e g₁, (fiber m₁).card := Finset.card_biUnion_le
    _ ≤ ∑ m₁ ∈ extremalMonomials e g₁,
          (degSupp d₂ \ degSupp e).card.choose ((degSupp d₂ \ degSupp e).card / 2) := by
          refine Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.card_image_le.trans ?_
          exact card_extremal_partner_le_choose (Finset.mem_filter.mp hm₁).2 hg₂_mr hg₂_hom
    _ = (extremalMonomials e g₁).card *
          (degSupp d₂ \ degSupp e).card.choose ((degSupp d₂ \ degSupp e).card / 2) := by simp

/-- **Lemma 4.9**: for `v ≥ 1` homogeneous multi-`dj`-ic polynomials `g_1, ..., g_v` with
`d = ∑ dj` and fresh-variable counts `N_i = |Supp(dj i) \ ⋃_{j < i} Supp(dj j)| ≥ 1`, the number
of `d`-extremal monomials in `∏ g_i` is at most
`2^(∑ N_i) / √(∏ N_i)`. -/
theorem card_extremalMonomials_prod_le [CommSemiring K] :
    ∀ {v : ℕ} (_hv : 1 ≤ v) (dj : Fin v → Fin N → ℕ) (g : Fin v → MvPolynomial (Fin N) K),
      (∀ i, IsMultiRPoly (dj i) (g i) ∧ ∃ e, (g i).IsHomogeneous e) →
      (∀ i : Fin v, 1 ≤ (degSupp (dj i) \
        (Finset.univ.filter fun j : Fin v ↦ j < i).biUnion fun j ↦ degSupp (dj j)).card) →
      let fresh : Fin v → ℕ := fun i ↦
        (degSupp (dj i) \
          (Finset.univ.filter fun j : Fin v ↦ j < i).biUnion fun j ↦ degSupp (dj j)).card
      ((extremalMonomials (fun x ↦ ∑ i, dj i x) (∏ i, g i)).card : ℝ) ≤
        (2 : ℝ) ^ (∑ i, fresh i) / Real.sqrt (∏ i, (fresh i : ℝ)) := by
  intro v
  induction v with
  | zero => intro hv; omega
  | succ v' ih =>
    intro _ dj g hg hpos
    rcases v' with _ | v''
    · -- Base case `v = 1`: directly Lemma 4.8.
      obtain ⟨e, he⟩ := (hg 0).2
      have hfr0 : (degSupp (dj 0) \
          (Finset.univ.filter fun j : Fin 1 ↦ j < 0).biUnion fun j ↦ degSupp (dj j)).card =
          (degSupp (dj 0)).card := by simp
      have hpos0 : 1 ≤ (degSupp (dj 0)).card := by simpa [hfr0] using hpos 0
      simpa [Fin.prod_univ_one, Fin.sum_univ_one, hfr0] using
        card_extremalMonomials_le_of_isHomogeneous (d := dj 0) he hpos0
    · -- Inductive step `v = v'' + 2`: split off the last factor `Fin.last (v'' + 1)`.
      let dj' : Fin (v'' + 1) → Fin N → ℕ := fun i ↦ dj i.castSucc
      let g' : Fin (v'' + 1) → MvPolynomial (Fin N) K := fun i ↦ g i.castSucc
      let e_pre : Fin N → ℕ := fun x ↦ ∑ i : Fin (v'' + 1), dj' i x
      let d_last : Fin N → ℕ := dj (Fin.last (v'' + 1))
      have hprev_eq : ∀ i : Fin (v'' + 1),
          (Finset.univ.filter fun j : Fin (v'' + 2) ↦ j < i.castSucc).biUnion
            (fun j ↦ degSupp (dj j)) =
          (Finset.univ.filter fun j : Fin (v'' + 1) ↦ j < i).biUnion
            (fun j ↦ degSupp (dj' j)) := fun i ↦ by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hx⟩
          have hlt : j.val < i.val := hj
          let j' : Fin (v'' + 1) := ⟨j.val, Nat.lt_trans hlt i.isLt⟩
          exact ⟨j', hlt, by simpa [dj', show j = j'.castSucc from rfl] using hx⟩
        · rintro ⟨j', hj', hx⟩
          exact ⟨j'.castSucc, hj', by simpa [dj'] using hx⟩
      have hlast_eq : (Finset.univ.filter fun j : Fin (v'' + 2) ↦ j < Fin.last (v'' + 1)).biUnion
          (fun j ↦ degSupp (dj j)) = degSupp e_pre := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_degSupp,
          e_pre]
        constructor
        · rintro ⟨j, hj, hne⟩
          have hjeq : j = (⟨j.val, hj⟩ : Fin (v'' + 1)).castSucc := rfl
          rw [hjeq] at hne
          intro h0
          exact hne ((Finset.sum_eq_zero_iff.mp h0) ⟨j.val, hj⟩ (Finset.mem_univ _))
        · intro hne
          obtain ⟨j', _, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          exact ⟨j'.castSucc, j'.isLt, hj'⟩
      have hpos' : ∀ i : Fin (v'' + 1),
          1 ≤ (degSupp (dj' i) \
            (Finset.univ.filter fun j : Fin (v'' + 1) ↦ j < i).biUnion
              fun j ↦ degSupp (dj' j)).card := fun i ↦ by
        simpa [dj', hprev_eq i] using hpos i.castSucc
      have hih := ih (by omega) dj' g' (fun i ↦ hg i.castSucc) hpos'
      obtain ⟨elast, helast⟩ := (hg (Fin.last (v'' + 1))).2
      have hmr_pre : IsMultiRPoly e_pre (∏ i : Fin (v'' + 1), g' i) :=
        isMultiRPoly_iff.mpr fun x ↦
          (MvPolynomial.degreeOf_prod_le x _ _).trans
            (Finset.sum_le_sum fun i _ ↦ isMultiRPoly_iff.mp (hg i.castSucc).1 x)
      have hmul_nat := card_extremalMonomials_mul_le hmr_pre (hg (Fin.last (v'' + 1))).1 helast
      have hpos_last : 1 ≤ (degSupp d_last \ degSupp e_pre).card := by
        simpa [d_last, hlast_eq] using hpos (Fin.last (v'' + 1))
      have hlast_real := choose_half_le_two_pow_div_sqrt hpos_last
      have hsum_eq : (fun x ↦ ∑ i : Fin (v'' + 2), dj i x) = fun x ↦ e_pre x + d_last x :=
        funext fun x ↦ Fin.sum_univ_castSucc (fun i ↦ dj i x)
      have hprod_eq : (∏ i : Fin (v'' + 2), g i) =
          (∏ i : Fin (v'' + 1), g' i) * g (Fin.last (v'' + 1)) :=
        Fin.prod_univ_castSucc g
      dsimp only
      rw [hsum_eq, hprod_eq]
      set F_pre : Fin (v'' + 1) → ℕ := fun i ↦
        (degSupp (dj' i) \
          (Finset.univ.filter fun j : Fin (v'' + 1) ↦ j < i).biUnion
            fun j ↦ degSupp (dj' j)).card
      set F_last : ℕ := (degSupp d_last \ degSupp e_pre).card
      have hsum_fresh : ∑ i : Fin (v'' + 2), (degSupp (dj i) \
          (Finset.univ.filter fun j : Fin (v'' + 2) ↦ j < i).biUnion
            fun j ↦ degSupp (dj j)).card = (∑ i, F_pre i) + F_last := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by simp [F_pre, dj', hprev_eq i]
        · simp [F_last, d_last, hlast_eq]
      have hprod_fresh : ∏ i : Fin (v'' + 2), ((degSupp (dj i) \
          (Finset.univ.filter fun j : Fin (v'' + 2) ↦ j < i).biUnion
            fun j ↦ degSupp (dj j)).card : ℝ) = (∏ i, (F_pre i : ℝ)) * (F_last : ℝ) := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · exact Finset.prod_congr rfl fun i _ ↦ by simp [F_pre, dj', hprev_eq i]
        · simp [F_last, d_last, hlast_eq]
      rw [hsum_fresh, hprod_fresh, pow_add,
        Real.sqrt_mul (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _), mul_div_mul_comm]
      have hcast : ((extremalMonomials (fun x ↦ e_pre x + d_last x)
            ((∏ i, g' i) * g (Fin.last (v'' + 1)))).card : ℝ) ≤
          ((extremalMonomials e_pre (∏ i, g' i)).card : ℝ) *
            ((F_last.choose (F_last / 2) : ℕ) : ℝ) := by exact_mod_cast hmul_nat
      exact hcast.trans (mul_le_mul hih hlast_real (Nat.cast_nonneg _)
        (div_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)))

/-- **Lemma 4.6**: if `T` has a `(d, v, L)`-form with `1 ≤ v` and `1 ≤ L`, then the number of
`d`-extremal monomials in `T` is at most `2^N / L^(v / 2)`. -/
theorem card_extremalMonomials_le_of_hasForm [CommSemiring K] {d : Fin N → ℕ} {v L : ℕ}
    (hv : 1 ≤ v) (hL : 1 ≤ L) {T : MvPolynomial (Fin N) K} (hT : HasForm d v L T) :
    ((extremalMonomials d T).card : ℝ) ≤ (2 : ℝ) ^ N / (L : ℝ) ^ ((v : ℝ) / 2) := by
  classical
  obtain ⟨_, g, dj, hg, rfl, hdsum, hfresh⟩ := hasForm_iff.mp hT
  let Fset : Fin v → Finset (Fin N) := fun i ↦
    degSupp (dj i) \ (Finset.univ.filter fun j : Fin v ↦ j < i).biUnion fun j ↦ degSupp (dj j)
  have hpos : ∀ i : Fin v, 1 ≤ (Fset i).card := fun i ↦ le_trans hL (hfresh i)
  have h49 := card_extremalMonomials_prod_le hv dj g hg hpos
  have hd_eq : d = fun x ↦ ∑ i, dj i x := funext hdsum
  rw [hd_eq]
  -- Pairwise disjointness of `Fset i` implies `∑ (Fset i).card ≤ N`.
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin v)) Fset := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Finset.mem_sdiff.mp hxj).2 (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, (Finset.mem_sdiff.mp hxi).1⟩)
    · exact (Finset.mem_sdiff.mp hxi).2 (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, (Finset.mem_sdiff.mp hxj).1⟩)
  have hsum_le : ∑ i : Fin v, (Fset i).card ≤ N := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hpow_le : (2 : ℝ) ^ (∑ i : Fin v, (Fset i).card) ≤ (2 : ℝ) ^ N :=
    pow_le_pow_right₀ (by norm_num) hsum_le
  have hprod_ge : (L : ℝ) ^ v ≤ ∏ i : Fin v, ((Fset i).card : ℝ) := by
    calc
      (L : ℝ) ^ v = ∏ _i : Fin v, (L : ℝ) := by simp
      _ ≤ ∏ i : Fin v, ((Fset i).card : ℝ) := by
          gcongr with i _
          exact Nat.cast_le.mpr (hfresh i)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hsqrt_ge : (L : ℝ) ^ ((v : ℝ) / 2) ≤ Real.sqrt (∏ i : Fin v, ((Fset i).card : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (L : ℝ) ^ ((v : ℝ) / 2) = ((L : ℝ) ^ v) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (L : ℝ) v, ← Real.rpow_mul hLpos.le]
      congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hprod_ge (by norm_num)
  calc
    ((extremalMonomials (fun x ↦ ∑ i, dj i x) (∏ i, g i)).card : ℝ)
        ≤ (2 : ℝ) ^ (∑ i : Fin v, (Fset i).card) /
            Real.sqrt (∏ i : Fin v, ((Fset i).card : ℝ)) := h49
    _ ≤ (2 : ℝ) ^ N / (L : ℝ) ^ ((v : ℝ) / 2) := by
        exact div_le_div₀ (by positivity) hpow_le (by positivity) hsqrt_ge

/-! ### Section 4.3: Target Polynomial `P_{N,r}` and Proposition 4.11 -/

/-- The explicit homogeneous multi-`r`-ic target polynomial
`P_{N, r}(x_1, ..., x_N) = ∑_{S ∈ choose [N] (N/2)} ∏_{j ∈ S} x_j^r` (Eq. (4.38)). -/
noncomputable def targetPolyP (K : Type*) [CommSemiring K] (N r : ℕ) : MvPolynomial (Fin N) K :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (N / 2), ∏ j ∈ S, (X j) ^ r

/-- Explicit expansion of `targetPolyP K N r`. -/
theorem targetPolyP_eq [CommSemiring K] (N r : ℕ) :
    targetPolyP K N r =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (N / 2), ∏ j ∈ S, (X j) ^ r := by
  rw [targetPolyP]

/-- `targetPolyP K N r` is homogeneous of degree `r * (N / 2)`. -/
theorem isHomogeneous_targetPolyP [CommSemiring K] (N r : ℕ) :
    (targetPolyP K N r).IsHomogeneous (r * (N / 2)) := by
  rw [targetPolyP]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS ↦ ?_
  have hcard : S.card = N / 2 := (Finset.mem_powersetCard.mp hS).2
  have hprod : (∏ j ∈ S, (X j : MvPolynomial (Fin N) K) ^ r).IsHomogeneous (∑ _j ∈ S, r) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_X K j).pow r
  simpa [Finset.sum_const, smul_eq_mul, hcard, mul_comm] using hprod

/-- `targetPolyP K N r` is multi-`r`-ic. -/
theorem isMultiScalarPoly_targetPolyP [CommSemiring K] (N r : ℕ) :
    IsMultiScalarPoly r (targetPolyP K N r) := by
  rw [isMultiScalarPoly_iff]
  intro i
  rw [targetPolyP]
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro S _
  refine (MvPolynomial.degreeOf_prod_le i _ _).trans ?_
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single i]
    · have hpow : ((X i : MvPolynomial (Fin N) K) ^ r).degreeOf i ≤ r := by
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
        intro e he
        have hX : (X i : MvPolynomial (Fin N) K) ^ r = monomial (Finsupp.single i r) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hX] at he
        have heq : e = Finsupp.single i r :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
        simp [heq]
      exact hpow
    · intro j _ hji
      rw [MvPolynomial.degreeOf_eq_sup]
      apply Nat.eq_zero_of_le_zero
      rw [Finset.sup_le_iff]
      intro e he
      rw [MvPolynomial.X_pow_eq_monomial] at he
      have heq : e = Finsupp.single j r :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
      simp [heq, Finsupp.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact absurd hi h
  · have hzero : ∑ j ∈ S, ((X j : MvPolynomial (Fin N) K) ^ r).degreeOf i = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [MvPolynomial.degreeOf_eq_sup]
      apply Nat.eq_zero_of_le_zero
      rw [Finset.sup_le_iff]
      intro e he
      rw [MvPolynomial.X_pow_eq_monomial] at he
      have heq : e = Finsupp.single j r :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
      simp [heq, Finsupp.single_eq_of_ne (Ne.symm hji)]
    omega

/-- `targetPolyP K N r` has exactly `N.choose (N / 2)` `r`-extremal monomials over any nontrivial
semiring `K` when `1 ≤ r`. -/
theorem card_extremalMonomials_targetPolyP [CommSemiring K] [Nontrivial K] {N r : ℕ} (hr : 1 ≤ r) :
    (extremalMonomials (fun _ ↦ r) (targetPolyP K N r)).card = N.choose (N / 2) := by
  classical
  let expOf : Finset (Fin N) → (Fin N →₀ ℕ) := fun S ↦ ∑ j ∈ S, Finsupp.single j r
  have hexp_apply : ∀ (S : Finset (Fin N)) (i : Fin N), expOf S i = if i ∈ S then r else 0 := by
    intro S i
    change Finsupp.applyAddHom i (∑ j ∈ S, Finsupp.single j r) = _
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact Finsupp.single_eq_of_ne (Ne.symm hji)
      · intro h; exact absurd hi h
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun h ↦ hi (h ▸ hj))
  have hinj : Function.Injective expOf := by
    intro S₁ S₂ h
    ext i
    have hi := congrArg (fun f : Fin N →₀ ℕ ↦ f i) h
    simp only [hexp_apply] at hi
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
    · exact iff_of_true h1 h2
    · simp only [h1, h2, ↓reduceIte] at hi; omega
    · simp only [h1, h2, ↓reduceIte] at hi; omega
    · exact iff_of_false h1 h2
  have hprod_eq : ∀ S : Finset (Fin N),
      (∏ j ∈ S, (X j : MvPolynomial (Fin N) K) ^ r) = monomial (expOf S) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [expOf]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
      congr 1
      simp [expOf, Finset.sum_insert ha]
  have hpoly_eq : targetPolyP K N r =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard (N / 2), monomial (expOf S) 1 := by
    rw [targetPolyP]
    exact Finset.sum_congr rfl fun S _ ↦ hprod_eq S
  have hset_eq : extremalMonomials (fun _ ↦ r) (targetPolyP K N r) =
      ((Finset.univ : Finset (Fin N)).powersetCard (N / 2)).image expOf := by
    ext m
    simp only [extremalMonomials, Finset.mem_filter, MvPolynomial.mem_support_iff,
      Finset.mem_image, hpoly_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    constructor
    · intro ⟨hsum_ne, _⟩
      obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      split_ifs at hne with hSm
      · exact ⟨S, hS, hSm⟩
      · exact absurd rfl hne
    · rintro ⟨S, hS, rfl⟩
      refine ⟨?_, fun j ↦ by simp only [hexp_apply]; split_ifs <;> simp⟩
      rw [Finset.sum_eq_single S]
      · simp
      · intro S' _ hne
        have hne' : expOf S' ≠ expOf S := fun h ↦ hne (hinj h)
        simp [hne']
      · intro h; exact absurd hS h
  rw [hset_eq, Finset.card_image_of_injective _ hinj, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Helper for Proposition 4.11: if `ξ : Fin r → K` are `r` distinct `r`-th roots of unity in a
field `K`, then `X_j^r - C (a^r) = ∏ i, (X_j - C (ξ i * a))` for every `a ∈ K`. -/
private theorem X_pow_sub_C_pow_eq_prod [Field K] {r : ℕ} (hr : 1 ≤ r)
    {ξ : Fin r → K} (hξ_inj : Function.Injective ξ) (hξ_root : ∀ i, ξ i ^ r = 1)
    (j : Fin N) (a : K) :
    (X j : MvPolynomial (Fin N) K) ^ r - C (a ^ r) =
      ∏ i : Fin r, (X j - C (ξ i * a)) := by
  classical
  by_cases ha : a = 0
  · subst ha
    have hr0 : r ≠ 0 := by omega
    simp [zero_pow hr0]
  · -- Work in `K[X]`: `U^r - C (a^r)` is monic of degree `r` with `r` distinct roots `ξ i * a`.
    let q : Polynomial K := Polynomial.X ^ r - Polynomial.C (a ^ r)
    have hmonic : q.Monic := by
      have hdeg : (Polynomial.C (a ^ r) : Polynomial K).natDegree <
          (Polynomial.X ^ r : Polynomial K).natDegree := by
        simp; omega
      exact (Polynomial.monic_X_pow r).sub_of_left
        (Polynomial.degree_lt_degree hdeg)
    have hroots_inj : Function.Injective (fun i : Fin r ↦ ξ i * a) := fun i₁ i₂ h ↦
      hξ_inj (mul_right_cancel₀ ha h)
    let R : Finset K := Finset.univ.image fun i : Fin r ↦ ξ i * a
    have hRcard : R.card = r := by
      rw [Finset.card_image_of_injective _ hroots_inj, Finset.card_univ, Fintype.card_fin]
    have hRsub : R.val ⊆ q.roots := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      rw [Polynomial.mem_roots hmonic.ne_zero]
      simp [q, mul_pow, hξ_root i]
    have hRnodup : R.val.Nodup := R.nodup
    have hle : R.val ≤ q.roots := (Multiset.le_iff_subset hRnodup).mpr hRsub
    have hdeg_q : q.natDegree = r := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp; omega
    have hcard_eq : q.roots.card = q.natDegree := by
      have h1 : R.val.card ≤ q.roots.card := Multiset.card_le_card hle
      have h2 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
      have h3 : R.val.card = r := hRcard
      omega
    have hroots_eq : q.roots = R.val :=
      (Multiset.eq_of_le_of_card_le hle (by rw [hcard_eq, hdeg_q]; exact hRcard.ge)).symm
    have hq_prod : q = ∏ i : Fin r, (Polynomial.X - Polynomial.C (ξ i * a)) := by
      have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard_eq
      rw [hroots_eq] at hfac
      rw [← hfac]
      change (R.val.map fun x ↦ Polynomial.X - Polynomial.C x).prod = _
      rw [← Finset.prod_eq_multiset_prod, Finset.prod_image (fun i₁ _ i₂ _ h ↦ hroots_inj h)]
    have heval := congrArg (Polynomial.aeval (X j : MvPolynomial (Fin N) K)) hq_prod
    simpa [q, map_sub, map_pow, map_prod, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq] using heval

/-- Helper for Proposition 4.11: if a field `K` has at least `(N + 1) * r` elements (i.e., no
finset of size `< (N + 1) * r` exhausts `K`) and `1 ≤ r`, then there exist `N + 1` elements
`a : Fin (N + 1) → K` whose `r`-th powers are pairwise distinct. -/
private theorem exists_distinct_rth_powers [Field K] {N r : ℕ} (hr : 1 ≤ r)
    (hcard : ∀ S : Finset K, S.card < (N + 1) * r → ∃ x : K, x ∉ S) :
    ∃ a : Fin (N + 1) → K, Function.Injective fun k ↦ a k ^ r := by
  classical
  suffices h : ∀ m ≤ N + 1, ∃ a : Fin m → K, Function.Injective fun k ↦ a k ^ r from
    h (N + 1) le_rfl
  intro m
  induction m with
  | zero => intro _; exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hm)
    -- Every value `a k ^ r` has at most `r` `r`-th roots in `K`.
    let badPoly : Fin m → Polynomial K := fun k ↦ Polynomial.X ^ r - Polynomial.C (a k ^ r)
    let bad : Finset K := Finset.univ.biUnion fun k : Fin m ↦ (badPoly k).roots.toFinset
    have hbad_card : bad.card < (N + 1) * r := by
      have h1 : bad.card ≤ ∑ k : Fin m, ((badPoly k).roots.toFinset).card := Finset.card_biUnion_le
      have h2 : ∀ k : Fin m, ((badPoly k).roots.toFinset).card ≤ r := fun k ↦ by
        calc
          ((badPoly k).roots.toFinset).card ≤ (badPoly k).roots.card := Multiset.toFinset_card_le _
          _ ≤ (badPoly k).natDegree := Polynomial.card_roots' _
          _ ≤ r := by
            refine (Polynomial.natDegree_sub_le _ _).trans ?_
            simp
      have h3 : bad.card ≤ m * r := by
        calc
          bad.card ≤ ∑ _k : Fin m, r := h1.trans (Finset.sum_le_sum fun k _ ↦ h2 k)
          _ = m * r := by simp
      have hlt : m * r < (N + 1) * r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      exact lt_of_le_of_lt h3 hlt
    obtain ⟨x, hx⟩ := hcard bad hbad_card
    refine ⟨Fin.snoc a x, fun i j ↦ ?_⟩
    have hx_ne : ∀ k : Fin m, x ^ r ≠ a k ^ r := fun k hpow ↦ by
      apply hx
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Multiset.mem_toFinset.mpr ?_⟩
      have hne0 : badPoly k ≠ 0 := by
        intro h0
        have hdeg : (badPoly k).natDegree = r := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simp; omega
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
      rw [Polynomial.mem_roots hne0]
      simp [badPoly, hpow]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd hij (hx_ne j')
    · refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd hij.symm (hx_ne i')
      · simp only [Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (ha hij)

/-- **Proposition 4.11**: over any field `K` containing `r` distinct `r`-th roots of unity and
having at least `(N + 1) * r` elements (in particular whenever `|K| ≥ 2 * N * r` for `N ≥ 1`),
`P_{N, r}` is computed by a multi-`r`-ic (nonhomogeneous) `ΣΠΣ` circuit of top fan-in `N + 1` and
size at most `(N + 1) * (2 * N * r + 1)`. -/
theorem targetPolyP_depthThree_upper_bound [Field K] {N r : ℕ} (hr : 1 ≤ r)
    {ξ : Fin r → K} (hξ_inj : Function.Injective ξ) (hξ_root : ∀ i, ξ i ^ r = 1)
    (hcard : ∀ S : Finset K, S.card < (N + 1) * r → ∃ x : K, x ∉ S) :
    ∃ C : DepthThreeCircuit K (Fin N),
      C.IsMultiR r ∧
      C.polynomial = targetPolyP K N r ∧
      C.topFanIn = N + 1 ∧
      C.size ≤ (N + 1) * (2 * N * r + 1) := by
  classical
  obtain ⟨a, ha_inj⟩ := exists_distinct_rth_powers (N := N) hr hcard
  let b : Fin (N + 1) → K := fun k ↦ a k ^ r
  have hb_inj : Set.InjOn b (Finset.univ : Finset (Fin (N + 1))) := fun _ _ _ _ h ↦ ha_inj h
  -- Extract the `p = N - N / 2` coefficient of `Q(U) = ∏ j : Fin N, (C (X j ^ r) - U)`
  -- via Lagrange basis polynomials over `b`.
  set p : ℕ := N - N / 2
  let lam : Fin (N + 1) → K := fun k ↦ (-1 : K) ^ p * (Lagrange.basis Finset.univ b k).coeff p
  let eNR : Fin (N * r) ≃ Fin N × Fin r := finProdFinEquiv.symm
  let circ : DepthThreeCircuit K (Fin N) :=
    { topFanIn := N + 1
      outCoeff := lam
      terms := fun k ↦
        { fanIn := N * r
          factors := fun idx ↦
            let ⟨j, i⟩ := eNR idx
            { coeffs := fun v ↦ if v = j then 1 else 0
              constTerm := -(ξ i * a k) } } }
  refine ⟨circ, ?_, ?_, rfl, ?_⟩
  · -- Multi-`r`-ic check: variable `v` appears in `(N * r)` factors exactly `r` times (`j = v`).
    intro v
    rw [DepthThreeCircuit.formalDeg_eq, Finset.sup_le_iff]
    intro k _
    change ∑ idx : Fin (N * r), ((circ.terms k).factors idx).formalDeg v ≤ r
    rw [← eNR.symm.sum_comp]
    have hsum : ∑ p : Fin N × Fin r,
        ((circ.terms k).factors (eNR.symm p)).formalDeg v =
        ∑ j : Fin N, ∑ _i : Fin r, if v = j then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hvj : v = j
      · simp only [hvj, ↓reduceIte]
        exact AffineForm.formalDeg_eq_one (by simp [circ])
      · simp only [hvj, ↓reduceIte]
        exact AffineForm.formalDeg_eq_zero (by simp [circ, hvj])
    rw [hsum, Finset.sum_eq_single v]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  · -- Polynomial equality via Lagrange interpolation on `Q(U) = ∏ j : Fin N, (C (X j ^ r) - U)`.
    let Q : Polynomial (MvPolynomial (Fin N) K) :=
      ∏ j : Fin N, (Polynomial.C ((X j : MvPolynomial (Fin N) K) ^ r) - Polynomial.X)
    -- Step 1: `Q.coeff p = (-1)^p * targetPolyP K N r`.
    have hQ_coeff : Q.coeff p = C ((-1 : K) ^ p) * targetPolyP K N r := by
      -- Expand `∏ j : Fin N, (C (X j ^ r) + (-X))` via `Finset.prod_add`.
      have hQ_exp : Q = ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          (∏ j ∈ S, Polynomial.C ((X j : MvPolynomial (Fin N) K) ^ r)) *
          ∏ _j ∈ Finset.univ \ S, (-Polynomial.X) := by
        simp only [Q, sub_eq_add_neg]
        exact Finset.prod_add _ _ Finset.univ
      rw [hQ_exp, Polynomial.finsetSum_coeff]
      have hterm : ∀ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          ((∏ j ∈ S, Polynomial.C ((X j : MvPolynomial (Fin N) K) ^ r)) *
            ∏ _j ∈ Finset.univ \ S, (-Polynomial.X)).coeff p =
            if S.card = N / 2 then C ((-1 : K) ^ p) * ∏ j ∈ S, (X j) ^ r else 0 := by
        intro S _
        have h1 : (∏ j ∈ S, Polynomial.C ((X j : MvPolynomial (Fin N) K) ^ r)) =
            Polynomial.C (∏ j ∈ S, (X j : MvPolynomial (Fin N) K) ^ r) := by
          rw [map_prod]
        have h2 :
            (∏ _j ∈ Finset.univ \ S, (-Polynomial.X : Polynomial (MvPolynomial (Fin N) K))) =
            Polynomial.C (C ((-1 : K) ^ (Finset.univ \ S).card)) *
              Polynomial.X ^ (Finset.univ \ S).card := by
          rw [Finset.prod_const, neg_eq_neg_one_mul, mul_pow]
          simp [map_pow]
        rw [h1, h2, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        have hcard_sdiff : (Finset.univ \ S).card = N - S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin]
        have hSle : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
        have hiff : p = (Finset.univ \ S).card ↔ S.card = N / 2 := by
          rw [hcard_sdiff]; omega
        by_cases hS : S.card = N / 2
        · have hp_eq : p = (Finset.univ \ S).card := hiff.mpr hS
          simp only [hp_eq, hS, ↓reduceIte]
          rw [← hp_eq, mul_comm]
        · have hne : p ≠ (Finset.univ \ S).card := mt hiff.mp hS
          simp only [hne, hS, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, targetPolyP, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext S
      simp [Finset.mem_powersetCard]
    -- Step 2: Lagrange interpolation expresses `Q` from its evaluations `Q.eval (C (b k))`.
    have hQ_natDeg : Q.natDegree ≤ N := by
      have hterm_deg : ∀ j : Fin N,
          (Polynomial.C ((X j : MvPolynomial (Fin N) K) ^ r) - Polynomial.X).natDegree ≤ 1 :=
        fun j ↦ (Polynomial.natDegree_sub_le _ _).trans (by simp)
      refine (Polynomial.natDegree_prod_le Finset.univ
        (fun j : Fin N ↦ Polynomial.C ((X j : MvPolynomial (Fin N) K) ^ r) - Polynomial.X)).trans ?_
      exact (Finset.sum_le_sum fun j _ ↦ hterm_deg j).trans (by simp)
    -- Lift Lagrange interpolation from `K` to `MvPolynomial (Fin N) K` coefficientwise.
    have hLag_coeff : Q.coeff p =
        ∑ k : Fin (N + 1), C ((Lagrange.basis Finset.univ b k).coeff p) * Q.eval (C (b k)) := by
      ext m
      let qm : Polynomial K :=
        ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i ((Q.coeff i).coeff m)
      have hqm_coeff : ∀ j < N + 1, qm.coeff j = (Q.coeff j).coeff m := fun j hj ↦ by
        simp only [qm, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      have hqm_deg : qm.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        have hi' : i < N + 1 := Finset.mem_range.mp hi
        exact (Polynomial.degree_monomial_le i _).trans_lt
          (WithBot.coe_lt_coe.mpr (by simp [hi']))
      have hqm_eval : ∀ c : K, qm.eval c = (Q.eval (C c)).coeff m := fun c ↦ by
        have hQ_sum : Q = ∑ i ∈ Finset.range (N + 1),
            Polynomial.C (Q.coeff i) * Polynomial.X ^ i :=
          Polynomial.as_sum_range_C_mul_X_pow' Q (Nat.lt_succ_of_le hQ_natDeg)
        conv_rhs => rw [hQ_sum]
        simp only [qm, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_pow, mul_comm (Q.coeff i), MvPolynomial.coeff_C_mul, mul_comm]
      let g : Polynomial K :=
        ∑ k : Fin (N + 1), Polynomial.C (qm.eval (b k)) * Lagrange.basis Finset.univ b k
      have hg_deg : g.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro k _
        by_cases h0 : qm.eval (b k) = 0
        · simp [h0]
        · rw [Polynomial.degree_C_mul h0, Lagrange.degree_basis hb_inj (Finset.mem_univ k)]
          exact WithBot.coe_lt_coe.mpr (by simp)
      have hqm_eq_g : qm = g := by
        refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hb_inj hqm_deg hg_deg
          fun i _ ↦ ?_
        simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        rw [Finset.sum_eq_single i]
        · rw [Lagrange.eval_basis_self hb_inj (Finset.mem_univ i), mul_one]
        · intro k _ hki
          rw [Lagrange.eval_basis_of_ne hki (Finset.mem_univ i), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hp_lt : p < N + 1 := by omega
      rw [← hqm_coeff p hp_lt, hqm_eq_g]
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hqm_eval (b k), mul_comm]
    -- Step 3: `Q.eval (C (b k)) = (circ.terms k).polynomial`.
    have hQ_eval : ∀ k : Fin (N + 1), Q.eval (C (b k)) = (circ.terms k).polynomial := fun k ↦ by
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        b, DepthThreeTerm.polynomial_eq, circ]
      rw [← eNR.symm.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [X_pow_sub_C_pow_eq_prod hr hξ_inj hξ_root j (a k)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [AffineForm.polynomial_eq, Equiv.apply_symm_apply, map_neg, sub_eq_add_neg]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ j) h
    -- Combine Steps 1–3!
    have hneg1 : C ((-1 : K) ^ p) * C ((-1 : K) ^ p) = (1 : MvPolynomial (Fin N) K) := by
      rw [← map_mul, ← mul_pow]; simp
    calc
      circ.polynomial = ∑ k : Fin (N + 1), C (lam k) * (circ.terms k).polynomial := rfl
      _ = ∑ k : Fin (N + 1), C ((-1 : K) ^ p) *
            (C ((Lagrange.basis Finset.univ b k).coeff p) * Q.eval (C (b k))) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [lam, map_mul, hQ_eval k, mul_assoc]
      _ = C ((-1 : K) ^ p) * Q.coeff p := by rw [← Finset.mul_sum, ← hLag_coeff]
      _ = (C ((-1 : K) ^ p) * C ((-1 : K) ^ p)) * targetPolyP K N r := by
          rw [hQ_coeff, mul_assoc]
      _ = targetPolyP K N r := by rw [hneg1, one_mul]
  · -- Size bound: `circ.size ≤ (N + 1) * (2 * N * r + 1)`.
    rw [DepthThreeCircuit.size_eq]
    have hterm_size : ∀ k : Fin (N + 1),
        (circ.terms k).fanIn +
          ∑ idx : Fin (circ.terms k).fanIn,
            (Finset.univ.filter fun v : Fin N ↦ ((circ.terms k).factors idx).coeffs v ≠ 0).card ≤
          2 * N * r := fun k ↦ by
      have h1 : ∀ idx : Fin (N * r),
          (Finset.univ.filter fun v : Fin N ↦
            ((circ.terms k).factors idx).coeffs v ≠ 0).card ≤ 1 := by
        intro idx
        have hsub :
            (Finset.univ.filter fun v : Fin N ↦ ((circ.terms k).factors idx).coeffs v ≠ 0) ⊆
            {(eNR idx).1} := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, circ,
            Finset.mem_singleton] at hv ⊢
          by_contra hne
          exact hv (by simp [hne])
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      have h2 : ∑ idx : Fin (N * r),
          (Finset.univ.filter fun v : Fin N ↦ ((circ.terms k).factors idx).coeffs v ≠ 0).card ≤
          N * r := by
        calc
          _ ≤ ∑ _idx : Fin (N * r), 1 := Finset.sum_le_sum fun idx _ ↦ h1 idx
          _ = N * r := by simp
      calc
        (circ.terms k).fanIn +
            ∑ idx : Fin (circ.terms k).fanIn,
              (Finset.univ.filter fun v : Fin N ↦
                ((circ.terms k).factors idx).coeffs v ≠ 0).card
            ≤ N * r + N * r := Nat.add_le_add_left h2 (N * r)
        _ = 2 * N * r := by ring
    refine (Nat.add_le_add_left
      (Finset.sum_le_sum (g := fun _ ↦ 2 * N * r) fun k _ ↦ by convert hterm_size k)
      circ.topFanIn).trans (le_of_eq ?_)
    simp [circ]; ring

/-! ### Theorem 1.2: Homogeneous Multi-r-ic Formula Lower Bound -/

/-- Express `(√N)^t` as `2^(t * log₂ N / 2)`. -/
private theorem sqrt_rpow_eq_two_rpow {N : ℕ} (hNpos : (0 : ℝ) < (N : ℝ)) (t : ℝ) :
    (Real.sqrt N) ^ t = (2 : ℝ) ^ (t * Real.logb 2 N / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
  have hN_eq : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 N :=
    (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
  conv_lhs => rw [hN_eq]
  rw [← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-- Express `2 * √N` as `2^(1 + log₂ N / 2)`. -/
private theorem two_mul_sqrt_eq_two_rpow {N : ℕ} (hNpos : (0 : ℝ) < (N : ℝ)) :
    2 * Real.sqrt N = (2 : ℝ) ^ (1 + Real.logb 2 N / 2) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one]
  congr 1
  simpa [Real.rpow_one] using sqrt_rpow_eq_two_rpow hNpos 1

/-- **Theorem 1.2 (explicit lower bound)**: for `r ≥ 1` and `N ≥ 16`, any homogeneous multi-`r`-ic
formula `F` over any field `K` computing `targetPolyP K N r` has leaf size at least
`2^((log₂ N)² / 16 - (log₂ N) / 4) / (2 √N)`. -/
theorem theorem_1_2_lower_bound [Field K] {N r : ℕ} (hr : 1 ≤ r) (hN : 16 ≤ N)
    {F : SPFormula K N} (hF_hom : IsHomogeneousFormula F) (hF_mr : IsMultiScalarFormula r F)
    (hF_comp : F.polynomial = targetPolyP K N r) :
    (2 : ℝ) ^ ((Real.logb 2 N) ^ 2 / 16 - Real.logb 2 N / 4) / (2 * Real.sqrt N) ≤
      (treeLeaves F : ℝ) := by
  set v := Nat.log 2 N / 4
  set L := Nat.ceil (Real.sqrt N)
  have hlog_ge : 4 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 4 ≤ N)
  have hv1 : 1 ≤ v := by omega
  have hL1 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hceil : Real.sqrt N ≤ (L : ℝ) := Nat.le_ceil (Real.sqrt N)
      rw [h0] at hceil; norm_num at hceil; linarith)
  obtain ⟨T, hT_form, hT_sum⟩ := log_product_decomp_cor hr hN hF_hom hF_mr
  -- Count `r`-extremal monomials on both sides.
  have hcard_P := card_extremalMonomials_targetPolyP (K := K) (N := N) hr
  have hsub := card_extremalMonomials_sum_le (fun _ ↦ r) Finset.univ T
  rw [← hT_sum, hF_comp, hcard_P] at hsub
  have hterm : ∀ i : Fin (treeLeaves F),
      ((extremalMonomials (fun _ ↦ r) (T i)).card : ℝ) ≤
        (2 : ℝ) ^ N / (L : ℝ) ^ ((v : ℝ) / 2) := fun i ↦
    card_extremalMonomials_le_of_hasForm hv1 hL1 (hT_form i)
  have hupper : (N.choose (N / 2) : ℝ) ≤
      (treeLeaves F : ℝ) * ((2 : ℝ) ^ N / (L : ℝ) ^ ((v : ℝ) / 2)) := by
    calc
      (N.choose (N / 2) : ℝ)
          ≤ ∑ i : Fin (treeLeaves F), ((extremalMonomials (fun _ ↦ r) (T i)).card : ℝ) := by
            exact_mod_cast hsub
      _ ≤ ∑ _i : Fin (treeLeaves F), ((2 : ℝ) ^ N / (L : ℝ) ^ ((v : ℝ) / 2)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (treeLeaves F : ℝ) * ((2 : ℝ) ^ N / (L : ℝ) ^ ((v : ℝ) / 2)) := by simp
  have hlower := choose_half_ge_two_pow_div_two_sqrt (n := N) (by omega)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hLv_pos : (0 : ℝ) < (L : ℝ) ^ ((v : ℝ) / 2) := by positivity
  have hs_ge_Lv : (L : ℝ) ^ ((v : ℝ) / 2) / (2 * Real.sqrt N) ≤ (treeLeaves F : ℝ) := by
    have h1 : (2 : ℝ) ^ N / (2 * Real.sqrt N) ≤
        (treeLeaves F : ℝ) * ((2 : ℝ) ^ N / (L : ℝ) ^ ((v : ℝ) / 2)) := hlower.trans hupper
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt N)]
    have h2 : (2 : ℝ) ^ N * (L : ℝ) ^ ((v : ℝ) / 2) ≤
        (treeLeaves F : ℝ) * (2 : ℝ) ^ N * (2 * Real.sqrt N) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt N)).mp h1
      have h3 := mul_le_mul_of_nonneg_right this hLv_pos.le
      have hsimp : (treeLeaves F : ℝ) * ((2 : ℝ) ^ N / (L : ℝ) ^ ((v : ℝ) / 2)) *
          (2 * Real.sqrt N) * (L : ℝ) ^ ((v : ℝ) / 2) =
          (treeLeaves F : ℝ) * (2 : ℝ) ^ N * (2 * Real.sqrt N) := by
        field_simp
      linarith
    have hcancel := le_of_mul_le_mul_left (by linarith :
      (2 : ℝ) ^ N * (L : ℝ) ^ ((v : ℝ) / 2) ≤
        (2 : ℝ) ^ N * ((treeLeaves F : ℝ) * (2 * Real.sqrt N))) h2N_pos
    exact hcancel
  -- Lower bound `L^(v / 2) ≥ (√N)^(v / 2) = N^(v / 4) = 2^(v * log₂ N / 4)`
  -- `≥ 2^((log₂ N)² / 16 - log₂ N / 4)`.
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_ge : Real.logb 2 N / 4 - 1 ≤ (v : ℝ) := by
    have hlt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) N
    have hlog_lt : Real.logb 2 N < (Nat.log 2 N : ℝ) + 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hNpos]
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at hlt
      exact hlt
    have hdiv : (Nat.log 2 N : ℝ) - 3 ≤ 4 * (v : ℝ) := by
      have hnat : Nat.log 2 N ≤ 4 * v + 3 := by omega
      have hcast : (Nat.log 2 N : ℝ) ≤ 4 * (v : ℝ) + 3 := by exact_mod_cast hnat
      linarith
    linarith
  have hLv_lower : (2 : ℝ) ^ ((Real.logb 2 N) ^ 2 / 16 - Real.logb 2 N / 4) ≤
      (L : ℝ) ^ ((v : ℝ) / 2) := by
    have h1 : (Real.sqrt N) ^ ((v : ℝ) / 2) ≤ (L : ℝ) ^ ((v : ℝ) / 2) :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) (Nat.le_ceil _) (by positivity)
    have h2 : (Real.sqrt N) ^ ((v : ℝ) / 2) = (2 : ℝ) ^ ((v : ℝ) * Real.logb 2 N / 4) := by
      rw [sqrt_rpow_eq_two_rpow hNpos]; congr 1; ring
    have hlog_nn : 0 ≤ Real.logb 2 N :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
    have hexp : (Real.logb 2 N) ^ 2 / 16 - Real.logb 2 N / 4 ≤ (v : ℝ) * Real.logb 2 N / 4 := by
      nlinarith
    calc
      (2 : ℝ) ^ ((Real.logb 2 N) ^ 2 / 16 - Real.logb 2 N / 4)
          ≤ (2 : ℝ) ^ ((v : ℝ) * Real.logb 2 N / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (Real.sqrt N) ^ ((v : ℝ) / 2) := h2.symm
      _ ≤ (L : ℝ) ^ ((v : ℝ) / 2) := h1
  exact (div_le_div_of_nonneg_right hLv_lower (by positivity)).trans hs_ge_Lv

/-- **Theorem 1.2 (superpolynomial `2^Ω(log² N)` bound and depth-3 upper bound)**:
for every `N ≥ 2^26` and `r ≥ 1`, every homogeneous multi-`r`-ic formula computing `P_{N, r}`
has size at least `2^((log₂ N)² / 32)`; moreover, if `K` has `r` distinct `r`-th roots of unity
and at least `(N + 1) * r` elements, `P_{N, r}` is computed by a multi-`r`-ic `ΣΠΣ` circuit of
size at most `(N + 1) * (2 * N * r + 1)`. -/
theorem theorem_1_2 [Field K] {N r : ℕ} (hr : 1 ≤ r) (hN : 2 ^ 26 ≤ N) :
    (∀ F : SPFormula K N, IsHomogeneousFormula F → IsMultiScalarFormula r F →
        F.polynomial = targetPolyP K N r →
        (2 : ℝ) ^ ((Real.logb 2 N) ^ 2 / 32) ≤ (treeLeaves F : ℝ)) ∧
    ((∃ ξ : Fin r → K, Function.Injective ξ ∧ ∀ i, ξ i ^ r = 1) →
      (∀ S : Finset K, S.card < (N + 1) * r → ∃ x : K, x ∉ S) →
      ∃ C : DepthThreeCircuit K (Fin N),
        C.IsMultiR r ∧ C.polynomial = targetPolyP K N r ∧
        C.size ≤ (N + 1) * (2 * N * r + 1)) := by
  refine ⟨fun F hhom hmr hcomp ↦ ?_, fun ⟨ξ, hinj, hroot⟩ hcard ↦ ?_⟩
  · have hbound := theorem_1_2_lower_bound hr (by omega) hhom hmr hcomp
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog26 : (26 : ℝ) ≤ Real.logb 2 N := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hNpos]
      have h226 : (2 : ℝ) ^ (26 : ℝ) = ((2 ^ 26 : ℕ) : ℝ) := by norm_num
      rw [h226]
      exact_mod_cast hN
    have hsqrt_eq : 2 * Real.sqrt N = (2 : ℝ) ^ (1 + Real.logb 2 N / 2) :=
      two_mul_sqrt_eq_two_rpow hNpos
    have hdiv : (2 : ℝ) ^ ((Real.logb 2 N) ^ 2 / 16 - Real.logb 2 N / 4) / (2 * Real.sqrt N) =
        (2 : ℝ) ^ ((Real.logb 2 N) ^ 2 / 16 - 3 * Real.logb 2 N / 4 - 1) := by
      rw [hsqrt_eq, ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    rw [hdiv] at hbound
    have hexp :
        (Real.logb 2 N) ^ 2 / 32 ≤ (Real.logb 2 N) ^ 2 / 16 - 3 * Real.logb 2 N / 4 - 1 := by
      nlinarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hbound
  · obtain ⟨C, hmr, hpoly, _, hsize⟩ := targetPolyP_depthThree_upper_bound hr hinj hroot hcard
    exact ⟨C, hmr, hpoly, hsize⟩

/-! ### Theorem 1.3 and Remark 5.7: Constant-Depth Homogeneous Multi-r-ic Lower Bounds -/

/-- **Theorem 1.3 (explicit form / Remark 5.7)**: for `1 ≤ r`, `1 ≤ p`, even `N ≥ 2` (so
`deg(P_{N,r}) = r * (N / 2)`), and any `1 ≤ v` with `(8 * r * v)^p * 2 ≤ N / 2` (equivalently
`v ≤ (1 / (8 * r)) * (N / 4)^(1 / p)`), every homogeneous multi-`r`-ic formula `F` of
product-depth at most `p` computing `targetPolyP K N r` has leaf size at least
`2^(v / 2) / (2 √N)`. -/
theorem theorem_1_3_explicit [Field K] {N r p v : ℕ} (hr : 1 ≤ r) (hv : 1 ≤ v) (hN : 2 ≤ N)
    (hpow : (8 * r * v) ^ p * 2 ≤ N / 2)
    {F : SPFormula K N} (hF_hom : IsHomogeneousFormula F) (hF_mr : IsMultiScalarFormula r F)
    (hF_pd : F.productDepth ≤ p) (hF_comp : F.polynomial = targetPolyP K N r) :
    (2 : ℝ) ^ ((v : ℝ) / 2) / (2 * Real.sqrt N) ≤ (treeLeaves F : ℝ) := by
  have hdeg_pow : (8 * r * v) ^ p * (2 * r) ≤ r * (N / 2) := by
    have := Nat.mul_le_mul_left r hpow
    linarith
  have hF_deg : F.polynomial.IsHomogeneous (r * (N / 2)) := by
    rw [hF_comp]; exact isHomogeneous_targetPolyP N r
  obtain ⟨s, T, hs_le, hT_form, hT_sum⟩ :=
    const_depth_decomp hr hv hdeg_pow hF_hom hF_mr hF_pd hF_deg
  have hcard_P := card_extremalMonomials_targetPolyP (K := K) (N := N) hr
  have hsub := card_extremalMonomials_sum_le (fun _ ↦ r) Finset.univ T
  rw [← hT_sum, hF_comp, hcard_P] at hsub
  have hterm : ∀ i : Fin s,
      ((extremalMonomials (fun _ ↦ r) (T i)).card : ℝ) ≤
        (2 : ℝ) ^ N / (2 : ℝ) ^ ((v : ℝ) / 2) := fun i ↦ by
    simpa using card_extremalMonomials_le_of_hasForm hv (by omega : 1 ≤ 2) (hT_form i)
  have hupper : (N.choose (N / 2) : ℝ) ≤
      (s : ℝ) * ((2 : ℝ) ^ N / (2 : ℝ) ^ ((v : ℝ) / 2)) := by
    calc
      (N.choose (N / 2) : ℝ)
          ≤ ∑ i : Fin s, ((extremalMonomials (fun _ ↦ r) (T i)).card : ℝ) := by exact_mod_cast hsub
      _ ≤ ∑ _i : Fin s, ((2 : ℝ) ^ N / (2 : ℝ) ^ ((v : ℝ) / 2)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (s : ℝ) * ((2 : ℝ) ^ N / (2 : ℝ) ^ ((v : ℝ) / 2)) := by simp
  have hlower := choose_half_ge_two_pow_div_two_sqrt (n := N) (by omega)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2v_pos : (0 : ℝ) < (2 : ℝ) ^ ((v : ℝ) / 2) := by positivity
  have hs_real : (2 : ℝ) ^ ((v : ℝ) / 2) / (2 * Real.sqrt N) ≤ (s : ℝ) := by
    have h1 : (2 : ℝ) ^ N / (2 * Real.sqrt N) ≤
        (s : ℝ) * ((2 : ℝ) ^ N / (2 : ℝ) ^ ((v : ℝ) / 2)) := hlower.trans hupper
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt N)]
    have h2 : (2 : ℝ) ^ N * (2 : ℝ) ^ ((v : ℝ) / 2) ≤
        (2 : ℝ) ^ N * ((s : ℝ) * (2 * Real.sqrt N)) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt N)).mp h1
      have h3 := mul_le_mul_of_nonneg_right this h2v_pos.le
      have hsimp : (s : ℝ) * ((2 : ℝ) ^ N / (2 : ℝ) ^ ((v : ℝ) / 2)) *
          (2 * Real.sqrt N) * (2 : ℝ) ^ ((v : ℝ) / 2) =
          (2 : ℝ) ^ N * ((s : ℝ) * (2 * Real.sqrt N)) := by
        field_simp
      linarith
    exact le_of_mul_le_mul_left h2 h2N_pos
  exact hs_real.trans (Nat.cast_le.mpr hs_le)

/-- **Theorem 1.3 (asymptotic constant-depth lower bound + depth-3 upper bound)**:
if `r ≥ 1`, `p ≥ 1`, `N` is even with `log₂ N ≥ 2 ^ 81` (equivalently `N ≥ 2 ^ (2 ^ 81)`, so
`log₂ log₂ N ≥ 81`), and `p ≤ 0.9 * log₂ N / (log₂ r + log₂ (log₂ N))` (Eq. (1.1)), then every
homogeneous multi-`r`-ic formula `F` of product-depth at most `p` computing `P_{N, r}` has size at
least `2 ^ ((1 / 64) * (1 / r) * (N / 4) ^ (1 / p))`. -/
theorem theorem_1_3 [Field K] {N r p : ℕ} (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hNeven : Even N) (hN : (2 : ℝ) ^ (81 : ℕ) ≤ Real.logb 2 N)
    (hp_le : (p : ℝ) ≤ (9 / 10 : ℝ) * Real.logb 2 N /
      (Real.logb 2 r + Real.logb 2 (Real.logb 2 N))) :
    (∀ F : SPFormula K N, IsHomogeneousFormula F → IsMultiScalarFormula r F →
        F.productDepth ≤ p → F.polynomial = targetPolyP K N r →
        (2 : ℝ) ^ ((1 / 64 : ℝ) * (1 / (r : ℝ)) * ((N : ℝ) / 4) ^ (1 / (p : ℝ))) ≤
          (treeLeaves F : ℝ)) ∧
    ((∃ ξ : Fin r → K, Function.Injective ξ ∧ ∀ i, ξ i ^ r = 1) →
      (∀ S : Finset K, S.card < (N + 1) * r → ∃ x : K, x ∉ S) →
      ∃ C : DepthThreeCircuit K (Fin N),
        C.IsMultiR r ∧ C.polynomial = targetPolyP K N r ∧
        C.size ≤ (N + 1) * (2 * N * r + 1)) := by
  refine ⟨fun F hhom hmr hpd hcomp ↦ ?_, fun ⟨ξ, hinj, hroot⟩ hcard ↦ ?_⟩
  · have hN2 : 2 ≤ N := by
      by_contra hlt
      have h01 : N = 0 ∨ N = 1 := by omega
      rcases h01 with rfl | rfl <;> norm_num at hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
    have hppos : (0 : ℝ) < (p : ℝ) := by positivity
    have hlogN_ge : (2 : ℝ) ^ (81 : ℕ) ≤ Real.logb 2 N := hN
    have hlogN_pos : (0 : ℝ) < Real.logb 2 N := lt_of_lt_of_le (by positivity) hlogN_ge
    have hloglogN_ge : (81 : ℝ) ≤ Real.logb 2 (Real.logb 2 N) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hlogN_pos]
      simpa [Real.rpow_natCast] using hlogN_ge
    have hlogr_nn : 0 ≤ Real.logb 2 r :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hr)
    have hdenom_pos : 0 < Real.logb 2 r + Real.logb 2 (Real.logb 2 N) := by linarith
    -- Set `A = (1 / (8 * r)) * (N / 4) ^ (1 / p)` and `v = ⌊A⌋₊`.
    set A : ℝ := (1 / (8 * (r : ℝ))) * ((N : ℝ) / 4) ^ (1 / (p : ℝ))
    have hA_pos : 0 < A := by positivity
    have hlogA_eq : Real.logb 2 A =
        (Real.logb 2 N - 2) / (p : ℝ) - Real.logb 2 r - 3 := by
      have hN4 : (0 : ℝ) < (N : ℝ) / 4 := by positivity
      have h8r : (0 : ℝ) < 8 * (r : ℝ) := by positivity
      rw [show A = ((N : ℝ) / 4) ^ (1 / (p : ℝ)) / (8 * (r : ℝ)) by ring,
        Real.logb_div (by positivity) h8r.ne',
        Real.logb_rpow_eq_mul_logb_of_pos hN4,
        Real.logb_div hNpos.ne' (by norm_num),
        Real.logb_mul (by norm_num) hrpos.ne']
      have hlog4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        ring
      have hlog8 : Real.logb 2 8 = 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        ring
      rw [hlog4, hlog8]
      ring
    -- From `hp_le`, `(log₂ N) / p ≥ (10 / 9) * (log₂ r + log₂ log₂ N)`.
    have hdiv_ge : (10 / 9 : ℝ) * (Real.logb 2 r + Real.logb 2 (Real.logb 2 N)) ≤
        Real.logb 2 N / (p : ℝ) := by
      have hmul := (le_div_iff₀ hdenom_pos).mp hp_le
      rw [le_div_iff₀ hppos]
      linarith
    have h2divp : 2 / (p : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hppos]
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hlogA_ge : Real.logb 2 (16 * Real.logb 2 N) ≤ Real.logb 2 A := by
      have hlog16 : Real.logb 2 (16 * Real.logb 2 N) = 4 + Real.logb 2 (Real.logb 2 N) := by
        rw [Real.logb_mul (by norm_num) hlogN_pos.ne']
        have : Real.logb 2 16 = 4 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          ring
        rw [this]
      rw [hlog16, hlogA_eq]
      have hsplit : (Real.logb 2 N - 2) / (p : ℝ) = Real.logb 2 N / (p : ℝ) - 2 / (p : ℝ) :=
        sub_div _ _ _
      rw [hsplit]
      linarith
    have hA_ge : 16 * Real.logb 2 N ≤ A := by
      have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hA_pos).mp hlogA_ge
      exact this
    set v : ℕ := Nat.floor A
    have hA_ge_2 : 2 ≤ A := by linarith
    have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt : A < (v : ℝ) + 1 := Nat.lt_floor_add_one A
      rw [h0] at hlt; norm_num at hlt; linarith)
    have hv_half : A / 2 ≤ (v : ℝ) := by
      have hlt := Nat.lt_floor_add_one A
      linarith
    -- Check `(8 * r * v)^p * 2 ≤ N / 2`.
    have hv_pow : (8 * r * v) ^ p * 2 ≤ N / 2 := by
      have hv_le_A : (v : ℝ) ≤ A := Nat.floor_le hA_pos.le
      have h8rv_le : (8 * r * v : ℝ) ≤ ((N : ℝ) / 4) ^ (1 / (p : ℝ)) := by
        have h1 : (8 * (r : ℝ)) * (v : ℝ) ≤ (8 * (r : ℝ)) * A :=
          mul_le_mul_of_nonneg_left hv_le_A (by positivity)
        have h2 : (8 * (r : ℝ)) * A = ((N : ℝ) / 4) ^ (1 / (p : ℝ)) := by
          simp only [A]; field_simp
        linarith
      have hpow_r : ((8 * r * v : ℕ) : ℝ) ^ p ≤ (N : ℝ) / 4 := by
        calc
          ((8 * r * v : ℕ) : ℝ) ^ p
              = (8 * (r : ℝ) * (v : ℝ)) ^ (p : ℝ) := by push_cast; rw [Real.rpow_natCast]
          _ ≤ (((N : ℝ) / 4) ^ (1 / (p : ℝ))) ^ (p : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ = (N : ℝ) / 4 := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hppos.ne', Real.rpow_one]
      have hpow_nat : (8 * r * v) ^ p * 4 ≤ N := by
        have h4 : (((8 * r * v) ^ p * 4 : ℕ) : ℝ) ≤ (N : ℝ) := by
          push_cast at hpow_r ⊢; linarith
        exact_mod_cast h4
      obtain ⟨m, rfl⟩ := hNeven
      omega
    have hexpl := theorem_1_3_explicit hr hv1 hN2 hv_pow hhom hmr hpd hcomp
    have hsqrt_eq : 2 * Real.sqrt N = (2 : ℝ) ^ (1 + Real.logb 2 N / 2) :=
      two_mul_sqrt_eq_two_rpow hNpos
    have hdiv : (2 : ℝ) ^ ((v : ℝ) / 2) / (2 * Real.sqrt N) =
        (2 : ℝ) ^ ((v : ℝ) / 2 - Real.logb 2 N / 2 - 1) := by
      rw [hsqrt_eq, ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    rw [hdiv] at hexpl
    have hexp : (1 / 64 : ℝ) * (1 / (r : ℝ)) * ((N : ℝ) / 4) ^ (1 / (p : ℝ)) ≤
        (v : ℝ) / 2 - Real.logb 2 N / 2 - 1 := by
      have hA_eq : (1 / 64 : ℝ) * (1 / (r : ℝ)) * ((N : ℝ) / 4) ^ (1 / (p : ℝ)) = A / 8 := by
        simp only [A]; ring
      rw [hA_eq]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hexpl
  · obtain ⟨C, hmr, hpoly, _, hsize⟩ := targetPolyP_depthThree_upper_bound hr hinj hroot hcard
    exact ⟨C, hmr, hpoly, hsize⟩

end Papers.toc_v014a016
