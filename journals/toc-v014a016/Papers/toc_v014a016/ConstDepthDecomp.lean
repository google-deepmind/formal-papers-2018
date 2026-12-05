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

public import Papers.toc_v014a016.FormulaExtract

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Homogeneous Multi-r-ic Formula Decompositions

This module formalizes Section 5 (Lemma 5.1, Definition 5.2, Lemma 5.3, Claim 5.4, Lemma 5.5,
Claim 5.6) of Kayal, Saha, and Tavenas (`toc-v014a016`, `doi:10.4086/toc.2018.v014a016`).

## Main definitions

* `Papers.toc_v014a016.IsBalanced`: a `(d, t, L)`-balanced polynomial (Definition 5.2).

## Main results

* `Papers.toc_v014a016.exists_balanced_product_node`: Claim 5.4.
* `Papers.toc_v014a016.balanced_decomp`: Lemma 5.3.
* `Papers.toc_v014a016.greedy_fresh_step`: Claim 5.6.
* `Papers.toc_v014a016.hasForm_of_isBalanced`: Lemma 5.5.
* `Papers.toc_v014a016.const_depth_decomp`: Lemma 5.1.
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

variable {K : Type*} {N : ℕ}

/-! ### Section 5: Constant-Depth Homogeneous Multi-r-ic Decompositions -/

/-- A polynomial `T` is `(d, t, L)`-balanced if `T` is multi-`d`-ic and factors as `∏ j, g j`
of `t` homogeneous multi-`(dj j)`-ic polynomials with `d = ∑ j, dj j` and `|Supp(dj j)| ≥ L`
for all `j` (Definition 5.2). -/
def IsBalanced [CommSemiring K] (d : Fin N → ℕ) (t L : ℕ) (T : MvPolynomial (Fin N) K) : Prop :=
  IsMultiRPoly d T ∧
    ∃ (g : Fin t → MvPolynomial (Fin N) K) (dj : Fin t → Fin N → ℕ),
      (∀ j, IsMultiRPoly (dj j) (g j) ∧ ∃ e, (g j).IsHomogeneous e) ∧
      T = ∏ j, g j ∧
      (∀ i, d i = ∑ j, dj j i) ∧
      ∀ j : Fin t, L ≤ (degSupp (dj j)).card

/-- Grouping excess factors reduces an `(d, a, L)`-balanced polynomial to a `(d, t, L)`-balanced
polynomial whenever `1 ≤ t ≤ a` (remark following Definition 5.2). -/
theorem IsBalanced.mono_t [CommSemiring K] {d : Fin N → ℕ} {a t L : ℕ}
    {T : MvPolynomial (Fin N) K} (ht : 1 ≤ t) (hta : t ≤ a) (hT : IsBalanced d a L T) :
    IsBalanced d t L T := by
  obtain ⟨hT_mr, g, dj, hg, hprod, hsum, hcard⟩ := hT
  -- Keep factors `0, ..., t - 2` and merge all factors `j ≥ t - 1` into the last factor `t - 1`.
  let lastSet : Finset (Fin a) := Finset.univ.filter fun j : Fin a ↦ t - 1 ≤ j.val
  let g' : Fin t → MvPolynomial (Fin N) K := fun k ↦
    if h : k.val < t - 1 then g ⟨k.val, by omega⟩ else ∏ j ∈ lastSet, g j
  let dj' : Fin t → Fin N → ℕ := fun k i ↦
    if h : k.val < t - 1 then dj ⟨k.val, by omega⟩ i else ∑ j ∈ lastSet, dj j i
  have hlast_mem : (⟨t - 1, by omega⟩ : Fin a) ∈ lastSet := by
    simp only [lastSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_rfl
  refine ⟨hT_mr, g', dj', ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only [g', dj']
    split_ifs with hk
    · exact hg ⟨k.val, by omega⟩
    · refine ⟨isMultiRPoly_iff.mpr fun i ↦ (MvPolynomial.degreeOf_prod_le i _ _).trans
          (Finset.sum_le_sum fun j _ ↦ isMultiRPoly_iff.mp (hg j).1 i), ?_⟩
      choose e he using fun j ↦ (hg j).2
      exact ⟨∑ j ∈ lastSet, e j, MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦ he j⟩
  · rw [hprod]
    have hsplit : ∏ j : Fin a, g j =
        (∏ j ∈ Finset.univ.filter (fun j : Fin a ↦ j.val < t - 1), g j) *
        ∏ j ∈ lastSet, g j := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin a ↦ j.val < t - 1)]
      congr 2; ext j; simp [lastSet]
    rw [hsplit]
    have hsplit' : ∏ k : Fin t, g' k =
        (∏ k ∈ Finset.univ.filter (fun k : Fin t ↦ k.val < t - 1), g' k) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin t ↦ ¬ k.val < t - 1), g' k :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin t ↦ k.val < t - 1) g').symm
    rw [hsplit']
    congr 1
    · refine Finset.prod_bij (fun j hj ↦ ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (fun x : Fin t ↦ x.val) h))
        (fun k hk ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
        (fun j hj ↦ by simp [g', (Finset.mem_filter.mp hj).2])
    · have hsing : Finset.univ.filter (fun k : Fin t ↦ ¬ k.val < t - 1) = {⟨t - 1, by omega⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hsing, Finset.prod_singleton]
      simp [g']
  · intro i
    rw [hsum i]
    have hsplit : ∑ j : Fin a, dj j i =
        (∑ j ∈ Finset.univ.filter (fun j : Fin a ↦ j.val < t - 1), dj j i) +
        ∑ j ∈ lastSet, dj j i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin a ↦ j.val < t - 1)]
      congr 2; ext j; simp [lastSet]
    rw [hsplit]
    have hsplit' : ∑ k : Fin t, dj' k i =
        (∑ k ∈ Finset.univ.filter (fun k : Fin t ↦ k.val < t - 1), dj' k i) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin t ↦ ¬ k.val < t - 1), dj' k i :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin t ↦ k.val < t - 1) (fun k ↦ dj' k i)).symm
    rw [hsplit']
    congr 1
    · refine Finset.sum_bij (fun j hj ↦ ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (fun x : Fin t ↦ x.val) h))
        (fun k hk ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
        (fun j hj ↦ by simp [dj', (Finset.mem_filter.mp hj).2])
    · have hsing : Finset.univ.filter (fun k : Fin t ↦ ¬ k.val < t - 1) = {⟨t - 1, by omega⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hsing, Finset.sum_singleton]
      simp [dj']
  · intro k
    dsimp only [dj']
    split_ifs with hk
    · exact hcard ⟨k.val, by omega⟩
    · refine (hcard ⟨t - 1, by omega⟩).trans (Finset.card_le_card fun i hi ↦ ?_)
      rw [mem_degSupp] at hi ⊢
      intro h0
      exact hi ((Finset.sum_eq_zero_iff.mp h0) ⟨t - 1, by omega⟩ hlast_mem)

/-- Multiplying a `(d₁, t, L)`-balanced polynomial by a homogeneous multi-`d₂`-ic polynomial
yields a `(d₁ + d₂, t, L)`-balanced polynomial (for `t ≥ 1`). -/
theorem IsBalanced.mul_homogeneous [CommSemiring K] {d₁ d₂ : Fin N → ℕ} {t L : ℕ} (ht : 1 ≤ t)
    {T P : MvPolynomial (Fin N) K} (hT : IsBalanced d₁ t L T)
    (hP_mr : IsMultiRPoly d₂ P) (hP_hom : ∃ e, P.IsHomogeneous e) :
    IsBalanced (fun i ↦ d₁ i + d₂ i) t L (P * T) := by
  obtain ⟨hT_mr, g, dj, hg, hprod, hsum, hcard⟩ := hT
  let g' : Fin t → MvPolynomial (Fin N) K := fun j ↦ if j.val = 0 then P * g j else g j
  let dj' : Fin t → Fin N → ℕ := fun j i ↦ if j.val = 0 then d₂ i + dj j i else dj j i
  refine ⟨isMultiRPoly_iff.mpr fun i ↦ (MvPolynomial.degreeOf_mul_le i _ _).trans
      (by
        rw [add_comm]
        exact Nat.add_le_add (isMultiRPoly_iff.mp hT_mr i) (isMultiRPoly_iff.mp hP_mr i)),
    g', dj', ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [g', dj']
    split_ifs
    · obtain ⟨eP, heP⟩ := hP_hom
      obtain ⟨eG, heG⟩ := (hg j).2
      exact ⟨isMultiRPoly_iff.mpr fun i ↦ (MvPolynomial.degreeOf_mul_le i _ _).trans
        (Nat.add_le_add (isMultiRPoly_iff.mp hP_mr i) (isMultiRPoly_iff.mp (hg j).1 i)),
        ⟨eP + eG, heP.mul heG⟩⟩
    · exact hg j
  · rw [hprod]
    have h0 : (⟨0, ht⟩ : Fin t) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ g' h0, ← Finset.mul_prod_erase Finset.univ g h0]
    have her : ∏ j ∈ Finset.univ.erase ⟨0, ht⟩, g' j =
        ∏ j ∈ Finset.univ.erase ⟨0, ht⟩, g j :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [g', hne]
    rw [her]; simp [g', mul_assoc]
  · intro i
    dsimp only
    rw [hsum i]
    have h0 : (⟨0, ht⟩ : Fin t) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ dj' j i) h0,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ dj j i) h0]
    have her : ∑ j ∈ Finset.univ.erase ⟨0, ht⟩, dj' j i =
        ∑ j ∈ Finset.univ.erase ⟨0, ht⟩, dj j i :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [dj', hne]
    rw [her]; simp [dj']; omega
  · intro j
    refine (hcard j).trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [mem_degSupp] at hi ⊢
    dsimp only [dj']
    split_ifs <;> omega

/-- Greedy pair-merging helper for Claim 5.4: given a list of homogeneous multi-`dj`-ic factors
with `∑ dj ≤ r`, `∑ deg = deg_α ≥ 2 * r`, and each `4 * t * deg_i < deg_α`, the product is
`(∑ dj, t, 2)`-balanced. -/
private theorem isBalanced_of_small_factors [CommSemiring K] {r t degα : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hdegα : 2 * r ≤ degα)
    {m : ℕ} {d : Fin N → ℕ} (hd_le : ∀ i, d i ≤ r)
    {dj : Fin m → Fin N → ℕ} (hsum_d : ∀ i, d i = ∑ j, dj j i)
    {g : Fin m → MvPolynomial (Fin N) K} {ej : Fin m → ℕ}
    (hg_mr : ∀ j, IsMultiRPoly (dj j) (g j))
    (hg_hom : ∀ j, (g j).IsHomogeneous (ej j))
    (hsum_e : ∑ j, ej j = degα)
    (he_lt : ∀ j, 4 * t * ej j < degα)
    (he_le_d : ∀ j, ej j ≤ ∑ i, dj j i) :
    IsBalanced d t 2 (∏ j, g j) := by
  classical
  suffices hmerge : ∀ (S : Finset (Fin m)),
      ∃ (a : ℕ) (gp : Fin a → MvPolynomial (Fin N) K) (dp : Fin a → Fin N → ℕ)
        (ep : Fin a → ℕ) (H : Finset (Fin m)),
        H ⊆ S ∧
        (∀ k, IsMultiRPoly (dp k) (gp k) ∧ (gp k).IsHomogeneous (ep k) ∧
          2 ≤ (degSupp (dp k)).card ∧ 2 * t * ep k < degα) ∧
        (∀ j ∈ H, (degSupp (dj j)).card ≤ 1) ∧
        (degSupp (fun i ↦ ∑ j ∈ H, dj j i)).card ≤ 1 ∧
        (∏ j ∈ S, g j) = (∏ k, gp k) * (∏ j ∈ H, g j) ∧
        (∀ i, ∑ j ∈ S, dj j i = (∑ k, dp k i) + ∑ j ∈ H, dj j i) ∧
        (∑ j ∈ S, ej j) = (∑ k, ep k) + ∑ j ∈ H, ej j by
    obtain ⟨a, gp, dp, ep, H, _, hgp, _, hH_card, hprod, hsumd, hsume⟩ := hmerge Finset.univ
    let h : MvPolynomial (Fin N) K := ∏ j ∈ H, g j
    let dh : Fin N → ℕ := fun i ↦ ∑ j ∈ H, dj j i
    let eh : ℕ := ∑ j ∈ H, ej j
    have hh_mr : IsMultiRPoly dh h := isMultiRPoly_iff.mpr fun i ↦
      (MvPolynomial.degreeOf_prod_le i _ _).trans
        (Finset.sum_le_sum fun j _ ↦ isMultiRPoly_iff.mp (hg_mr j) i)
    have hh_hom : h.IsHomogeneous eh :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦ hg_hom j
    have heh_le : eh ≤ r := by
      have h1 : eh ≤ ∑ i : Fin N, dh i := by
        calc
          eh = ∑ j ∈ H, ej j := rfl
          _ ≤ ∑ j ∈ H, ∑ i : Fin N, dj j i := Finset.sum_le_sum fun j _ ↦ he_le_d j
          _ = ∑ i : Fin N, ∑ j ∈ H, dj j i := Finset.sum_comm
      have h2 : ∑ i : Fin N, dh i = ∑ i ∈ degSupp dh, dh i := by
        rw [← Finset.sum_subset (Finset.subset_univ (degSupp dh))]
        intro i _ hi
        have h0 : dh i = 0 := by simpa [mem_degSupp] using hi
        exact h0
      have h3 : ∀ i, dh i ≤ r := fun i ↦ by
        have hle : dh i ≤ d i := by
          rw [hsum_d i, hsumd i]
          exact Nat.le_add_left _ _
        exact hle.trans (hd_le i)
      calc
        eh ≤ ∑ i ∈ degSupp dh, dh i := by rw [← h2]; exact h1
        _ ≤ ∑ _i ∈ degSupp dh, r := Finset.sum_le_sum fun i _ ↦ h3 i
        _ = (degSupp dh).card * r := by simp
        _ ≤ 1 * r := Nat.mul_le_mul_right r hH_card
        _ = r := one_mul r
    have ha_ge : t ≤ a := by
      have h1 : degα * (2 * t) ≤ (∑ k : Fin a, 2 * t * ep k) + 2 * t * eh := by
        rw [← Finset.mul_sum, ← mul_add, ← hsume, hsum_e, mul_comm]
      by_cases ha0 : a = 0
      · subst ha0
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hsume
        have hdeg0 : degα = 0 := by omega
        --Wait: if `r = 0`, `degα` could be `0`, contradicted by `4 * t * ej < degα` if nonempty!
        --Actually if `r ≥ 1` then `degα ≥ 2`, and if `degα = 0` then `he_lt` fails for any `j`,
        --wait: if `eh = degα` and `eh ≤ r` and `2 * r ≤ degα`, then `r = 0` and `degα = 0`!
        --Check: we pass `1 ≤ r` when calling `isBalanced_of_small_factors`!
        omega
      · have hstrict : ∑ k : Fin a, 2 * t * ep k < a * degα := by
          calc
            ∑ k : Fin a, 2 * t * ep k
                < ∑ _k : Fin a, degα := Finset.sum_lt_sum_of_nonempty
                  (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero ha0⟩⟩)
                  (fun k _ ↦ (hgp k).2.2.2)
            _ = a * degα := by simp
        have hr_le : 2 * t * eh ≤ t * degα := by nlinarith
        nlinarith
    have ha1 : 1 ≤ a := le_trans ht ha_ge
    let last : Fin a := ⟨a - 1, by omega⟩
    let gp' : Fin a → MvPolynomial (Fin N) K := fun k ↦ if k = last then gp k * h else gp k
    let dp' : Fin a → Fin N → ℕ := fun k i ↦ if k = last then dp k i + dh i else dp k i
    have hbal_a : IsBalanced d a 2 (∏ j, g j) := by
      refine ⟨isMultiRPoly_iff.mpr fun i ↦ (MvPolynomial.degreeOf_prod_le i _ _).trans
          (by rw [hsum_d i]; exact Finset.sum_le_sum fun j _ ↦ isMultiRPoly_iff.mp (hg_mr j) i),
        gp', dp', ?_, ?_, ?_, ?_⟩
      · intro k
        dsimp only [gp', dp']
        split_ifs
        · exact ⟨isMultiRPoly_iff.mpr fun i ↦ (MvPolynomial.degreeOf_mul_le i _ _).trans
            (Nat.add_le_add (isMultiRPoly_iff.mp (hgp k).1 i) (isMultiRPoly_iff.mp hh_mr i)),
            ⟨ep k + eh, (hgp k).2.1.mul hh_hom⟩⟩
        · exact ⟨(hgp k).1, ⟨ep k, (hgp k).2.1⟩⟩
      · rw [hprod]
        have hmem : last ∈ Finset.univ := Finset.mem_univ last
        rw [← Finset.mul_prod_erase Finset.univ gp' hmem,
          ← Finset.mul_prod_erase Finset.univ gp hmem]
        have her : ∏ k ∈ Finset.univ.erase last, gp' k =
            ∏ k ∈ Finset.univ.erase last, gp k :=
          Finset.prod_congr rfl fun k hk ↦ by simp [gp', (Finset.mem_erase.mp hk).1]
        rw [her]; simp only [gp', ↓reduceIte]; ring
      · intro i
        rw [hsum_d i, hsumd i]
        have hmem : last ∈ Finset.univ := Finset.mem_univ last
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ dp' k i) hmem,
          ← Finset.add_sum_erase Finset.univ (fun k ↦ dp k i) hmem]
        have her : ∑ k ∈ Finset.univ.erase last, dp' k i =
            ∑ k ∈ Finset.univ.erase last, dp k i :=
          Finset.sum_congr rfl fun k hk ↦ by simp [dp', (Finset.mem_erase.mp hk).1]
        rw [her]; simp only [dp', ↓reduceIte]; ring
      · intro k
        refine (hgp k).2.2.1.trans (Finset.card_le_card fun i hi ↦ ?_)
        rw [mem_degSupp] at hi ⊢
        dsimp only [dp']
        split_ifs <;> omega
    exact hbal_a.mono_t ht ha_ge
  -- Prove `hmerge` by induction on `S`.
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h0 : degSupp (fun _ : Fin N ↦ 0) = ∅ := by ext i; simp [mem_degSupp]
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ∅, Finset.Subset.refl _, fun k ↦ k.elim0,
      fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [h0], by simp,
      fun _ ↦ by simp, by simp⟩
  | @insert j₀ S hj₀ ih =>
    obtain ⟨a, gp, dp, ep, H, hHS, hgp, hH1, hHsupp, hprod, hsumd, hsume⟩ := ih
    have hj₀H : j₀ ∉ H := fun h ↦ hj₀ (hHS h)
    -- Case 1: `|Supp(dj j₀)| ≥ 2`: add `g j₀` directly to `gp`.
    by_cases hge2 : 2 ≤ (degSupp (dj j₀)).card
    · refine ⟨a + 1, Fin.cons (g j₀) gp, Fin.cons (dj j₀) dp, Fin.cons (ej j₀) ep, H,
        hHS.trans (Finset.subset_insert _ _), ?_, hH1, hHsupp, ?_, ?_, ?_⟩
      · intro k
        refine Fin.cases ?_ hgp k
        simp only [Fin.cons_zero]
        exact ⟨hg_mr j₀, hg_hom j₀, hge2, by have := he_lt j₀; nlinarith⟩
      · rw [Finset.prod_insert hj₀, hprod, Fin.prod_univ_succ, Fin.cons_zero]
        simp [mul_assoc]
      · intro i
        rw [Finset.sum_insert hj₀, hsumd i, Fin.sum_univ_succ, Fin.cons_zero]
        simp [add_assoc]
      · rw [Finset.sum_insert hj₀, hsume, Fin.sum_univ_succ, Fin.cons_zero]
        simp [add_assoc]
    -- Case 2: `|Supp(dj j₀)| ≤ 1`.
    have hle1 : (degSupp (dj j₀)).card ≤ 1 := by omega
    by_cases hcomb : (degSupp (fun i ↦ ∑ j ∈ insert j₀ H, dj j i)).card ≤ 1
    · -- Subcase 2a: inserting `j₀` into `H` keeps total support size `≤ 1`.
      refine ⟨a, gp, dp, ep, insert j₀ H, Finset.insert_subset_insert j₀ hHS, hgp, ?_, hcomb,
        ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjH
        · exact hle1
        · exact hH1 j hjH
      · rw [Finset.prod_insert hj₀, Finset.prod_insert hj₀H, hprod]; ring
      · intro i; rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀H, hsumd i]; ring
      · rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀H, hsume]; ring
    · -- Subcase 2b: `|Supp(∑_{j ∈ insert j₀ H} dj j)| ≥ 2`, so some `j₁ ∈ H` has disjoint
      -- singleton support from `j₀`! Pair `(j₀, j₁)` into `gp` and drop `j₁` from `H`.
      have hcard_ge2 : 2 ≤ (degSupp (fun i ↦ ∑ j ∈ insert j₀ H, dj j i)).card := by omega
      have hpair : ∃ j₁ ∈ H, 2 ≤ (degSupp (fun i ↦ dj j₀ i + dj j₁ i)).card := by
        have hsub : degSupp (fun i ↦ ∑ j ∈ insert j₀ H, dj j i) ⊆
            degSupp (dj j₀) ∪ degSupp (fun i ↦ ∑ j ∈ H, dj j i) := by
          intro i hi
          rw [mem_degSupp, Finset.sum_insert hj₀H] at hi
          rw [Finset.mem_union, mem_degSupp, mem_degSupp]
          omega
        have hle_sum := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h0eq1 : (degSupp (dj j₀)).card = 1 := by omega
        have hHeq1 : (degSupp (fun i ↦ ∑ j ∈ H, dj j i)).card = 1 := by omega
        obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp h0eq1
        obtain ⟨v₁, hv₁⟩ := Finset.card_eq_one.mp hHeq1
        have hvne : v₀ ≠ v₁ := by
          intro heq
          subst heq
          have hunion : degSupp (dj j₀) ∪ degSupp (fun i ↦ ∑ j ∈ H, dj j i) = {v₀} := by
            rw [hv₀, hv₁, Finset.union_idempotent]
          have := (Finset.card_le_card hsub).trans_eq (by rw [hunion, Finset.card_singleton])
          omega
        have hv₁_mem : v₁ ∈ degSupp (fun i ↦ ∑ j ∈ H, dj j i) := by
          rw [hv₁]; exact Finset.mem_singleton_self _
        obtain ⟨j₁, hj₁H, hj₁ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mem_degSupp.mp hv₁_mem)
        refine ⟨j₁, hj₁H, ?_⟩
        have hv₀_in : v₀ ∈ degSupp (fun i ↦ dj j₀ i + dj j₁ i) := by
          have : v₀ ∈ degSupp (dj j₀) := by rw [hv₀]; exact Finset.mem_singleton_self _
          rw [mem_degSupp] at this ⊢; omega
        have hv₁_in : v₁ ∈ degSupp (fun i ↦ dj j₀ i + dj j₁ i) := by
          rw [mem_degSupp]; omega
        have hpair_sub : ({v₀, v₁} : Finset (Fin N)) ⊆ degSupp (fun i ↦ dj j₀ i + dj j₁ i) :=
          Finset.insert_subset hv₀_in (Finset.singleton_subset_iff.mpr hv₁_in)
        have hcard_pair : ({v₀, v₁} : Finset (Fin N)).card = 2 := Finset.card_pair hvne
        exact hcard_pair ▸ Finset.card_le_card hpair_sub
      obtain ⟨j₁, hj₁H, hpair2⟩ := hpair
      refine ⟨a + 1, Fin.cons (g j₀ * g j₁) gp, Fin.cons (fun i ↦ dj j₀ i + dj j₁ i) dp,
        Fin.cons (ej j₀ + ej j₁) ep, H.erase j₁,
        (Finset.erase_subset _ _).trans (hHS.trans (Finset.subset_insert _ _)), ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · intro k
        refine Fin.cases ?_ hgp k
        simp only [Fin.cons_zero]
        refine ⟨isMultiRPoly_iff.mpr fun i ↦ (MvPolynomial.degreeOf_mul_le i _ _).trans
            (Nat.add_le_add (isMultiRPoly_iff.mp (hg_mr j₀) i) (isMultiRPoly_iff.mp (hg_mr j₁) i)),
          (hg_hom j₀).mul (hg_hom j₁), hpair2, ?_⟩
        have hlt0 := he_lt j₀
        have hlt1 := he_lt j₁
        nlinarith
      · intro j hj; exact hH1 j (Finset.mem_of_mem_erase hj)
      · refine (Finset.card_le_card ?_).trans hHsupp
        intro i hi
        rw [mem_degSupp] at hi ⊢
        intro h0
        apply hi
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_of_mem_erase hj)
      · rw [Finset.prod_insert hj₀, hprod, ← Finset.mul_prod_erase H g hj₁H,
          Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring
      · intro i
        rw [Finset.sum_insert hj₀, hsumd i, ← Finset.add_sum_erase H (fun j ↦ dj j i) hj₁H,
          Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring
      · rw [Finset.sum_insert hj₀, hsume, ← Finset.add_sum_erase H ej hj₁H,
          Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring

/-- Any nonzero homogeneous multi-`d`-ic polynomial of degree `e` satisfies `e ≤ ∑ i, d i`. -/
theorem deg_le_sum_of_isMultiRPoly [CommSemiring K] {d : Fin N → ℕ} {e : ℕ}
    {f : MvPolynomial (Fin N) K} (hf_ne : f ≠ 0) (hf_hom : f.IsHomogeneous e)
    (hf_mr : IsMultiRPoly d f) :
    e ≤ ∑ i, d i := by
  obtain ⟨m, hm⟩ : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf_ne
  have hm_deg : ∑ i ∈ m.support, m i = e := by
    have := hf_hom (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← hm_deg]
  calc
    ∑ i ∈ m.support, m i ≤ ∑ i : Fin N, m i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ i : Fin N, d i := Finset.sum_le_sum fun i _ ↦
        (coeff_exp_le_degreeOf hm i).trans (isMultiRPoly_iff.mp hf_mr i)

/-- **Claim 5.4**: in a uniformly homogeneous certified multi-`d`-ic formula `Φ` (with `d ≤ r`) of
product-depth at most `p` computing a nonzero polynomial of degree `deg ≥ 2 * r`, where
`1 ≤ r`, `1 ≤ t`, and `(4 * t) ^ p * (2 * r) ≤ deg`, there exists a node `p_α` whose sub-formula
computes a `(p_α.subLabel, t, 2)`-balanced polynomial. -/
theorem exists_balanced_product_node [Field K] {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∀ {p deg : ℕ} {d : Fin N → ℕ} (Φ : CertifiedFormula K N d),
      (∀ i, d i ≤ r) →
      Φ.productDepth ≤ p →
      Φ.IsUniformHomog deg →
      Φ.polynomial ≠ 0 →
      2 * r ≤ deg →
      (4 * t) ^ p * (2 * r) ≤ deg →
      ∃ pα : CertifiedFormula.NodePath Φ,
        IsBalanced pα.subLabel t 2 pα.subFormula.polynomial := by
  intro p deg d Φ hd hpd hhom hne hdeg hpow
  induction Φ generalizing p deg with
  | input j d hj =>
    have hdeg1 : deg = 1 := hhom.isHomogeneous.inj_right
      (by rw [CertifiedFormula.polynomial_input]; exact isHomogeneous_X K j) hne
    omega
  | const a d =>
    have hdeg0 : deg = 0 := hhom.isHomogeneous.inj_right
      (by rw [CertifiedFormula.polynomial_const]; exact isHomogeneous_C (Fin N) a) hne
    omega
  | @add m c d args ih =>
    have hhom' := CertifiedFormula.isUniformHomog_add_iff.mp hhom
    have hex : ∃ k : Fin m, (args k).polynomial ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [CertifiedFormula.polynomial_add]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
    obtain ⟨k, hk⟩ := hex
    have hkpd : (args k).productDepth ≤ p := by
      rw [CertifiedFormula.productDepth_add] at hpd
      exact (Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ k)).trans hpd
    obtain ⟨pα, hbal⟩ := ih k hd hkpd (hhom' k) hk hdeg hpow
    exact ⟨.addChild k pα, hbal⟩
  | @mul m d dj args hargs ih =>
    have hp1 : 1 ≤ p := by
      rw [CertifiedFormula.productDepth_mul] at hpd
      omega
    obtain ⟨ej, rfl, hej⟩ := CertifiedFormula.isUniformHomog_mul_iff.mp hhom
    have hchild_ne : ∀ j : Fin m, (args j).polynomial ≠ 0 := fun j hj ↦ by
      apply hne
      rw [CertifiedFormula.polynomial_mul]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    by_cases hsmall : ∀ j : Fin m, 4 * t * ej j < ∑ k, ej k
    · refine ⟨.here, ?_⟩
      change IsBalanced d t 2 (CertifiedFormula.mul d dj args hargs).polynomial
      rw [CertifiedFormula.polynomial_mul]
      refine isBalanced_of_small_factors (r := r) hr ht hdeg hd hargs
        (fun j ↦ (args j).isMultiRPoly) (fun j ↦ (hej j).isHomogeneous) rfl hsmall
        (fun j ↦ deg_le_sum_of_isMultiRPoly (hchild_ne j) (hej j).isHomogeneous
          (args j).isMultiRPoly)
    · push Not at hsmall
      obtain ⟨k, hk_big⟩ := hsmall
      have hkd : ∀ i, dj k i ≤ r := fun i ↦ by
        have hle : dj k i ≤ d i := by
          rw [hargs i]
          exact Finset.single_le_sum (f := fun j ↦ dj j i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ k)
        exact hle.trans (hd i)
      have hkpd : (args k).productDepth ≤ p - 1 := by
        rw [CertifiedFormula.productDepth_mul] at hpd
        have hle := Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ k)
        omega
      have hkpow : (4 * t) ^ (p - 1) * (2 * r) ≤ ej k := by
        have h1 : 4 * t * ((4 * t) ^ (p - 1) * (2 * r)) = (4 * t) ^ p * (2 * r) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1]
        have h2 : 4 * t * ((4 * t) ^ (p - 1) * (2 * r)) ≤ 4 * t * ej k := by linarith
        exact Nat.le_of_mul_le_mul_left h2 (by omega)
      have hkdeg : 2 * r ≤ ej k := by
        have h1 : 1 ≤ (4 * t) ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      obtain ⟨pα, hbal⟩ := ih k hkd hkpd (hej k) (hchild_ne k) hkdeg hkpow
      exact ⟨.mulChild k pα, hbal⟩

/-- Auxiliary size induction for Lemma 5.3 on uniformly homogeneous certified formulas. -/
private theorem balanced_decomp_aux [Field K] {r t p deg : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hdeg : 2 * r ≤ deg) (hpow : (4 * t) ^ p * (2 * r) ≤ deg) :
    ∀ (s : ℕ) (Φ : CertifiedFormula K N (fun _ ↦ r)),
      Φ.leafCount ≤ s →
      Φ.productDepth ≤ p →
      Φ.IsUniformHomog deg →
      ∃ (m : ℕ) (T : Fin m → MvPolynomial (Fin N) K),
        m ≤ Φ.leafCount ∧
        (∀ i, IsBalanced (fun _ ↦ r) t 2 (T i)) ∧
        Φ.polynomial = ∑ i, T i := by
  intro s
  induction s with
  | zero =>
    intro Φ hs
    have := Φ.one_le_leafCount
    omega
  | succ s' ih =>
    intro Φ hs hpd hhom
    by_cases h0 : Φ.polynomial = 0
    · exact ⟨0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0, by simp [h0]⟩
    · obtain ⟨pα, hbal⟩ :=
        exists_balanced_product_node hr ht Φ (fun _ ↦ le_rfl) hpd hhom h0 hdeg hpow
      obtain ⟨Ψ, Λ, hpeq, hpleaf, _, hpdΛ, hphom⟩ := CertifiedFormula.extractNode pα
      obtain ⟨⟨eΨ, hΨhom⟩, hΛhom⟩ := hphom deg hhom
      have hterm_bal : IsBalanced (fun _ ↦ r) t 2 (Ψ.polynomial * pα.subFormula.polynomial) := by
        have h := hbal.mul_homogeneous ht Ψ.isMultiRPoly ⟨eΨ, hΨhom.isHomogeneous⟩
        have hd_eq : (fun i : Fin N ↦ pα.subLabel i + (r - pα.subLabel i)) = fun _ ↦ r :=
          funext fun i ↦ Nat.add_sub_of_le (pα.subLabel_le i)
        rwa [hd_eq] at h
      cases Λ with
      | none =>
        refine ⟨1, fun _ ↦ Ψ.polynomial * pα.subFormula.polynomial, Φ.one_le_leafCount,
          fun _ ↦ hterm_bal, ?_⟩
        simpa using hpeq
      | some L0 =>
        have hL0_leaf : L0.leafCount ≤ s' := by
          have hp_pos := pα.subFormula.one_le_leafCount
          have hl : pα.subFormula.leafCount + L0.leafCount ≤ Φ.leafCount := by simpa using hpleaf
          omega
        obtain ⟨m₁, T₁, hm₁_le, hT₁_bal, hT₁_sum⟩ :=
          ih L0 hL0_leaf ((hpdΛ L0 rfl).trans hpd) (hΛhom L0 rfl)
        refine ⟨m₁ + 1, Fin.cons (Ψ.polynomial * pα.subFormula.polynomial) T₁, ?_, ?_, ?_⟩
        · have hp_pos := pα.subFormula.one_le_leafCount
          have hl : pα.subFormula.leafCount + L0.leafCount ≤ Φ.leafCount := by simpa using hpleaf
          omega
        · intro j; exact Fin.cases hterm_bal hT₁_bal j
        · rw [hpeq, Option.elim_some, hT₁_sum, Fin.sum_univ_succ, Fin.cons_zero]
          simp

/-- **Lemma 5.3**: a homogeneous multi-`r`-ic formula `F` of product-depth at most `p` computing a
degree-`d` (`d ≥ 2 * r`) homogeneous polynomial with `1 ≤ t` and `(4 * t)^p * (2 * r) ≤ d`
decomposes into `s ≤ treeLeaves F` homogeneous `((r, ..., r), t, 2)`-balanced polynomials. -/
theorem balanced_decomp [Field K] {r t p d : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hd : 2 * r ≤ d) (hpow : (4 * t) ^ p * (2 * r) ≤ d)
    {F : SPFormula K N} (hF_hom : IsHomogeneousFormula F) (hF_mr : IsMultiScalarFormula r F)
    (hF_pd : F.productDepth ≤ p) (hF_deg : F.polynomial.IsHomogeneous d) :
    ∃ (s : ℕ) (T : Fin s → MvPolynomial (Fin N) K),
      s ≤ treeLeaves F ∧
      (∀ i, IsBalanced (fun _ ↦ r) t 2 (T i)) ∧
      F.polynomial = ∑ i, T i := by
  obtain ⟨Φ, hpoly, hleaf, hpd, hΦhom⟩ :=
    exists_certifiedFormula (isMultiRFormula_iff.mpr (isMultiScalarFormula_iff.mp hF_mr))
  rw [← hpoly] at hF_deg
  obtain ⟨Φ', hΦ'hom, hΦ'poly, hΦ'leaf, hΦ'pd⟩ := Φ.exists_uniformHomog (hΦhom hF_hom) hF_deg
  obtain ⟨m, T, hm_le, hT_bal, hT_sum⟩ :=
    balanced_decomp_aux hr ht hd hpow Φ'.leafCount Φ' le_rfl (hΦ'pd.trans (hpd.trans hF_pd)) hΦ'hom
  exact ⟨m, T, hm_le.trans (hΦ'leaf.trans_eq hleaf), hT_bal, by rw [← hpoly, ← hΦ'poly, hT_sum]⟩

/-- **Claim 5.6**: greedy fresh-factor selection invariant for converting an `((r,...,r), t, 2)`-
balanced factorization into an `((r,...,r), v, 2)`-form. -/
theorem greedy_fresh_step [CommSemiring K] {r t v : ℕ} (hr : 1 ≤ r) (ht : t = 2 * r * v)
    {g : Fin t → MvPolynomial (Fin N) K} {dj : Fin t → Fin N → ℕ}
    (_hg : ∀ j, IsMultiRPoly (dj j) (g j) ∧ ∃ e, (g j).IsHomogeneous e)
    (hsum_le : ∀ i, ∑ j : Fin t, dj j i ≤ r)
    (hsupp2 : ∀ j : Fin t, 2 ≤ (degSupp (dj j)).card) :
    ∀ k ≤ v,
      ∃ (seq : Fin k → Fin t) (B : Finset (Fin t)),
        Function.Injective seq ∧
        (∀ a : Fin k, seq a ∉ B) ∧
        t - 2 * r * k ≤ B.card ∧
        (∀ a : Fin k,
          2 ≤ (degSupp (dj (seq a)) \
            (Finset.univ.filter fun b : Fin k ↦ b < a).biUnion
              fun b ↦ degSupp (dj (seq b))).card) ∧
        (∀ j ∈ B,
          2 ≤ (degSupp (dj j) \
            Finset.univ.biUnion fun a : Fin k ↦ degSupp (dj (seq a))).card) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, Finset.univ, fun a ↦ a.elim0, fun a ↦ a.elim0, by simp,
      fun a ↦ a.elim0, fun j _ ↦ by simpa using hsupp2 j⟩
  | succ k ih =>
    intro hk
    obtain ⟨seq, B, hinj, hdisj, hBcard, hfresh, hBfresh⟩ := ih (Nat.le_of_succ_le hk)
    have hBne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty] at hBcard
      have : 2 * r * (k + 1) ≤ 2 * r * v := Nat.mul_le_mul_left (2 * r) hk
      have hmul : 2 * r * (k + 1) = 2 * r * k + 2 * r := by ring
      omega
    set E : Finset (Fin N) := Finset.univ.biUnion fun a : Fin k ↦ degSupp (dj (seq a))
    let suppZ : Fin t → Finset (Fin N) := fun j ↦ degSupp (dj j) \ E
    -- Pick `u ∈ B` minimizing `(suppZ u).card`.
    obtain ⟨u, huB, humin⟩ := Finset.exists_min_image B (fun j ↦ (suppZ j).card) hBne
    have hu_ge2 : 2 ≤ (suppZ u).card := hBfresh u huB
    -- Define the neighbours `F_nbr ⊆ B.erase u` with `|suppZ j \ suppZ u| ≤ 1`.
    set Fnbr : Finset (Fin t) :=
      (B.erase u).filter fun j ↦ (suppZ j \ suppZ u).card ≤ 1
    -- Double-count pairs `(x, j)` with `x ∈ suppZ u`, `j ∈ insert u Fnbr`, `x ∈ degSupp (dj j)`.
    have hFnbr_bound : Fnbr.card + 1 ≤ 2 * r := by
      have hu_not : u ∉ Fnbr := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      set U := insert u Fnbr
      -- Upper bound by summing over `x ∈ suppZ u`: each `x` appears in at most `r` indices in `U`.
      have hupper : ∑ j ∈ U, (suppZ u ∩ degSupp (dj j)).card ≤ (suppZ u).card * r := by
        have hswap : ∑ j ∈ U, (suppZ u ∩ degSupp (dj j)).card =
            ∑ x ∈ suppZ u, (U.filter fun j ↦ x ∈ degSupp (dj j)).card := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          have hlhs : ∀ j ∈ U, ∑ x ∈ suppZ u ∩ degSupp (dj j), 1 =
              ∑ x ∈ suppZ u, if x ∈ degSupp (dj j) then 1 else 0 := fun j _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
          rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
        rw [hswap]
        calc
          ∑ x ∈ suppZ u, (U.filter fun j ↦ x ∈ degSupp (dj j)).card
              ≤ ∑ x ∈ suppZ u, r := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                calc
                  (U.filter fun j ↦ x ∈ degSupp (dj j)).card
                      = ∑ _j ∈ U.filter (fun j ↦ x ∈ degSupp (dj j)), 1 := by simp
                  _ ≤ ∑ j ∈ U.filter (fun j ↦ x ∈ degSupp (dj j)), dj j x :=
                        Finset.sum_le_sum fun j hj ↦ by
                          have hne : dj j x ≠ 0 := mem_degSupp.mp (Finset.mem_filter.mp hj).2
                          omega
                  _ ≤ ∑ j : Fin t, dj j x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                  _ ≤ r := hsum_le x
          _ = (suppZ u).card * r := by simp
      -- Lower bound: `u` contributes `|suppZ u|` and each `j ∈ Fnbr` contributes `≥ |suppZ u| - 1`.
      have hlower : ((suppZ u).card - 1) * (Fnbr.card + 1) ≤
          ∑ j ∈ U, (suppZ u ∩ degSupp (dj j)).card := by
        rw [Finset.sum_insert hu_not]
        have hu_int : (suppZ u ∩ degSupp (dj u)).card = (suppZ u).card := by
          congr 1; exact Finset.inter_eq_left.mpr Finset.sdiff_subset
        have hF_each : ∀ j ∈ Fnbr, (suppZ u).card - 1 ≤ (suppZ u ∩ degSupp (dj j)).card := by
          intro j hj
          have hjB : j ∈ B := Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1
          have hmin : (suppZ u).card ≤ (suppZ j).card := humin j hjB
          have hsdiff_le : (suppZ j \ suppZ u).card ≤ 1 := (Finset.mem_filter.mp hj).2
          have hpart : (suppZ j ∩ suppZ u).card + (suppZ j \ suppZ u).card = (suppZ j).card :=
            Finset.card_inter_add_card_sdiff _ _
          have hsub : suppZ j ∩ suppZ u ⊆ suppZ u ∩ degSupp (dj j) := fun x hx ↦
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
              Finset.sdiff_subset (Finset.mem_inter.mp hx).1⟩
          have hcard_le := Finset.card_le_card hsub
          omega
        calc
          ((suppZ u).card - 1) * (Fnbr.card + 1)
              = ((suppZ u).card - 1) + Fnbr.card * ((suppZ u).card - 1) := by ring
          _ ≤ (suppZ u).card + ∑ j ∈ Fnbr, (suppZ u ∩ degSupp (dj j)).card := by
              refine Nat.add_le_add (by omega) ?_
              calc
                Fnbr.card * ((suppZ u).card - 1) = ∑ _j ∈ Fnbr, ((suppZ u).card - 1) := by simp
                _ ≤ ∑ j ∈ Fnbr, (suppZ u ∩ degSupp (dj j)).card := Finset.sum_le_sum hF_each
          _ = (suppZ u ∩ degSupp (dj u)).card + ∑ j ∈ Fnbr, (suppZ u ∩ degSupp (dj j)).card := by
              rw [hu_int]
      have hmul : ((suppZ u).card - 1) * (Fnbr.card + 1) ≤ ((suppZ u).card - 1) * (2 * r) := by
        have h2 : (suppZ u).card ≤ 2 * ((suppZ u).card - 1) := by omega
        calc
          ((suppZ u).card - 1) * (Fnbr.card + 1)
              ≤ (suppZ u).card * r := hlower.trans hupper
          _ ≤ 2 * ((suppZ u).card - 1) * r := Nat.mul_le_mul_right r h2
          _ = ((suppZ u).card - 1) * (2 * r) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    let seq' : Fin (k + 1) → Fin t := Fin.snoc seq u
    let B' : Finset (Fin t) := (B.erase u) \ Fnbr
    refine ⟨seq', B', ?_, ?_, ?_, ?_, ?_⟩
    · intro a₁ a₂
      refine Fin.lastCases ?_ (fun a₁' ↦ ?_) a₁
      · refine Fin.lastCases (fun _ ↦ rfl) (fun a₂' h ↦ ?_) a₂
        simp only [seq', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd (h ▸ huB) (hdisj a₂')
      · refine Fin.lastCases (fun h ↦ ?_) (fun a₂' h ↦ ?_) a₂
        · simp only [seq', Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd (h.symm ▸ huB) (hdisj a₁')
        · simp only [seq', Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hinj h)
    · intro a
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · intro ha
        simp only [seq', Fin.snoc_last] at ha
        exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).1 rfl
      · intro ha
        simp only [seq', Fin.snoc_castSucc] at ha
        exact hdisj a' (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ha).1)
    · have hsub : Fnbr ⊆ B.erase u := Finset.filter_subset _ _
      have hcard' : B'.card = (B.erase u).card - Fnbr.card := Finset.card_sdiff_of_subset hsub
      rw [hcard', Finset.card_erase_of_mem huB]
      have hmul : 2 * r * (k + 1) = 2 * r * k + 2 * r := by ring
      omega
    · intro a
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · have hU : (Finset.univ.filter fun b : Fin (k + 1) ↦ b < Fin.last k).biUnion
            (fun b ↦ degSupp (dj (seq' b))) = E := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, E]
          constructor
          · rintro ⟨b, hb, hi⟩
            let b' : Fin k := ⟨b.val, hb⟩
            have hbeq : b = b'.castSucc := rfl
            rw [hbeq] at hi
            simp only [seq', Fin.snoc_castSucc] at hi
            exact ⟨b', hi⟩
          · rintro ⟨b, hi⟩
            exact ⟨b.castSucc, b.isLt, by simpa [seq'] using hi⟩
        rw [hU]
        simpa [seq', suppZ] using hu_ge2
      · have hU : (Finset.univ.filter fun b : Fin (k + 1) ↦ b < a'.castSucc).biUnion
            (fun b ↦ degSupp (dj (seq' b))) =
            (Finset.univ.filter fun b : Fin k ↦ b < a').biUnion
              (fun b ↦ degSupp (dj (seq b))) := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨b, hb, hi⟩
            have hlt : b.val < a'.val := hb
            let b' : Fin k := ⟨b.val, Nat.lt_trans hlt a'.isLt⟩
            have hbeq : b = b'.castSucc := rfl
            rw [hbeq] at hi
            simp only [seq', Fin.snoc_castSucc] at hi
            exact ⟨b', hlt, hi⟩
          · rintro ⟨b', hb', hi⟩
            exact ⟨b'.castSucc, hb', by simpa [seq'] using hi⟩
        rw [hU]
        simpa [seq'] using hfresh a'
    · intro j hj
      have hj_er : j ∈ B.erase u := (Finset.mem_sdiff.mp hj).1
      have hj_not : j ∉ Fnbr := (Finset.mem_sdiff.mp hj).2
      have hgt1 : ¬ (suppZ j \ suppZ u).card ≤ 1 := fun hle ↦
        hj_not (Finset.mem_filter.mpr ⟨hj_er, hle⟩)
      have hU : Finset.univ.biUnion (fun a : Fin (k + 1) ↦ degSupp (dj (seq' a))) =
          E ∪ degSupp (dj u) := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, E]
        constructor
        · rintro ⟨a, ha⟩
          revert ha
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · intro ha; exact Or.inr (by simpa [seq'] using ha)
          · intro ha; exact Or.inl ⟨a', by simpa [seq'] using ha⟩
        · rintro (⟨a', ha'⟩ | hu')
          · exact ⟨a'.castSucc, by simpa [seq'] using ha'⟩
          · exact ⟨Fin.last k, by simpa [seq'] using hu'⟩
      have hsdiff_eq : degSupp (dj j) \ (E ∪ degSupp (dj u)) = suppZ j \ suppZ u := by
        ext i; simp [suppZ]; tauto
      rw [hU, hsdiff_eq]
      omega

/-- **Lemma 5.5**: for `r, v ≥ 1` and `t = 2 * r * v`, any `((r, ..., r), t, 2)`-balanced
polynomial has an `((r, ..., r), v, 2)`-form. -/
theorem hasForm_of_isBalanced [CommSemiring K] {r v : ℕ} (hr : 1 ≤ r) (hv : 1 ≤ v)
    {T : MvPolynomial (Fin N) K} (hT : IsBalanced (fun _ ↦ r) (2 * r * v) 2 T) :
    HasForm (fun _ ↦ r) v 2 T := by
  classical
  obtain ⟨hT_mr, g, dj, hg, hprod, hsum, hsupp2⟩ := hT
  obtain ⟨seq, _, hinj, _, _, hfresh, _⟩ :=
    greedy_fresh_step hr rfl hg (fun i ↦ le_of_eq (hsum i).symm) hsupp2 v le_rfl
  -- Keep `seq 0, ..., seq (v - 2)` and merge `seq (v - 1)` with all remaining factors outside
  -- `range seq`.
  let img : Finset (Fin (2 * r * v)) := Finset.univ.image seq
  let rem : Finset (Fin (2 * r * v)) := Finset.univ \ img
  let last : Fin v := ⟨v - 1, by omega⟩
  let g' : Fin v → MvPolynomial (Fin N) K := fun a ↦
    if a = last then g (seq a) * ∏ j ∈ rem, g j else g (seq a)
  let dj' : Fin v → Fin N → ℕ := fun a i ↦
    if a = last then dj (seq a) i + ∑ j ∈ rem, dj j i else dj (seq a) i
  rw [hasForm_iff]
  refine ⟨hT_mr, g', dj', ?_, ?_, ?_, ?_⟩
  · intro a
    dsimp only [g', dj']
    split_ifs
    · choose e he using fun j ↦ (hg j).2
      refine ⟨isMultiRPoly_iff.mpr fun i ↦ (MvPolynomial.degreeOf_mul_le i _ _).trans
          (Nat.add_le_add (isMultiRPoly_iff.mp (hg (seq a)).1 i)
            ((MvPolynomial.degreeOf_prod_le i _ _).trans
              (Finset.sum_le_sum fun j _ ↦ isMultiRPoly_iff.mp (hg j).1 i))),
        ⟨e (seq a) + ∑ j ∈ rem, e j, (he (seq a)).mul
          (MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦ he j)⟩⟩
    · exact hg (seq a)
  · rw [hprod]
    have hsplit : ∏ j : Fin (2 * r * v), g j = (∏ j ∈ img, g j) * ∏ j ∈ rem, g j :=
      (Finset.prod_sdiff (Finset.subset_univ img)).symm.trans (mul_comm _ _)
    rw [hsplit, Finset.prod_image (fun x _ y _ h ↦ hinj h)]
    have hlast_mem : last ∈ Finset.univ := Finset.mem_univ last
    rw [← Finset.mul_prod_erase Finset.univ g' hlast_mem,
      ← Finset.mul_prod_erase Finset.univ (fun a ↦ g (seq a)) hlast_mem]
    have her : ∏ a ∈ Finset.univ.erase last, g' a =
        ∏ a ∈ Finset.univ.erase last, g (seq a) :=
      Finset.prod_congr rfl fun a ha ↦ by simp [g', (Finset.mem_erase.mp ha).1]
    rw [her]; simp only [g', ↓reduceIte]; ring
  · intro i
    have hsum_i : r = ∑ j, dj j i := hsum i
    rw [hsum_i]
    have hsplit : ∑ j : Fin (2 * r * v), dj j i = (∑ j ∈ img, dj j i) + ∑ j ∈ rem, dj j i :=
      (Finset.sum_sdiff (Finset.subset_univ img)).symm.trans (add_comm _ _)
    rw [hsplit, Finset.sum_image (fun x _ y _ h ↦ hinj h)]
    have hlast_mem : last ∈ Finset.univ := Finset.mem_univ last
    rw [← Finset.add_sum_erase Finset.univ (fun a ↦ dj' a i) hlast_mem,
      ← Finset.add_sum_erase Finset.univ (fun a ↦ dj (seq a) i) hlast_mem]
    have her : ∑ a ∈ Finset.univ.erase last, dj' a i =
        ∑ a ∈ Finset.univ.erase last, dj (seq a) i :=
      Finset.sum_congr rfl fun a ha ↦ by simp [dj', (Finset.mem_erase.mp ha).1]
    rw [her]; simp only [dj', ↓reduceIte]; ring
  · intro a
    have hprev_eq : (Finset.univ.filter fun b : Fin v ↦ b < a).biUnion (fun b ↦ degSupp (dj' b)) =
        (Finset.univ.filter fun b : Fin v ↦ b < a).biUnion (fun b ↦ degSupp (dj (seq b))) := by
      refine Finset.biUnion_congr rfl fun b hb ↦ ?_
      have hne : b ≠ last := by
        have hlt : b.val < a.val := (Finset.mem_filter.mp hb).2
        have ha_le : a.val ≤ v - 1 := by omega
        intro h; have := congrArg Fin.val h; simp [last] at this; omega
      simp [dj', hne]
    rw [hprev_eq]
    refine (hfresh a).trans (Finset.card_le_card (Finset.sdiff_subset_sdiff ?_ Finset.Subset.rfl))
    intro i hi
    rw [mem_degSupp] at hi ⊢
    dsimp only [dj']
    split_ifs <;> omega

/-- **Lemma 5.1**: a homogeneous multi-`r`-ic formula `F` of size `s = treeLeaves F` and
product-depth at most `p` computing a degree-`d` homogeneous polynomial decomposes into `≤ s`
homogeneous `((r, ..., r), v, 2)`-form polynomials whenever `1 ≤ r`, `1 ≤ v`, and
`(8 * r * v)^p * (2 * r) ≤ d` (equivalently `v ≤ (1 / (8 * r)) * (d / (2 * r))^(1 / p)`). -/
theorem const_depth_decomp [Field K] {r v p d : ℕ} (hr : 1 ≤ r) (hv : 1 ≤ v)
    (hpow : (8 * r * v) ^ p * (2 * r) ≤ d)
    {F : SPFormula K N} (hF_hom : IsHomogeneousFormula F) (hF_mr : IsMultiScalarFormula r F)
    (hF_pd : F.productDepth ≤ p) (hF_deg : F.polynomial.IsHomogeneous d) :
    ∃ (s : ℕ) (T : Fin s → MvPolynomial (Fin N) K),
      s ≤ treeLeaves F ∧
      (∀ i, HasForm (fun _ ↦ r) v 2 (T i)) ∧
      F.polynomial = ∑ i, T i := by
  have hd : 2 * r ≤ d := by
    have h1 : 1 ≤ (8 * r * v) ^ p := Nat.one_le_pow _ _ (by positivity)
    nlinarith
  have ht_pow : (4 * (2 * r * v)) ^ p * (2 * r) ≤ d := by
    simpa [show 4 * (2 * r * v) = 8 * r * v by ring] using hpow
  obtain ⟨s, T, hs_le, hT_bal, hT_sum⟩ :=
    balanced_decomp hr (t := 2 * r * v) (by nlinarith) hd ht_pow hF_hom hF_mr hF_pd hF_deg
  exact ⟨s, T, hs_le, fun i ↦ hasForm_of_isBalanced hr hv (hT_bal i), hT_sum⟩

end Papers.toc_v014a016

