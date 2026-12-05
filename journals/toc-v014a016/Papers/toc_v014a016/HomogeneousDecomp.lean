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

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Product Decomposition for Homogeneous Multi-r-ic Formulas

This module formalizes Lemma 4.2 and Corollary 4.4 of Kayal, Saha, and Tavenas (`toc-v014a016`,
`doi:10.4086/toc.2018.v014a016`).

## Main results

* `Papers.toc_v014a016.CertifiedFormula.exists_single_var_of_leafCount_one`,
  `Papers.toc_v014a016.CertifiedFormula.exists_leaf_or_balanced_node`: tree-splitting helpers.
* `Papers.toc_v014a016.log_product_decomp`: Lemma 4.2.
* `Papers.toc_v014a016.log_product_decomp_cor`: Corollary 4.4.
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

variable {K : Type*} {N : ℕ}

namespace CertifiedFormula

/-! ### Finding a Balanced-Support Node in a Fan-in-2 Formula (Lemma 4.2 Helper) -/

/-- A node path targeting a leaf (input, constant, or nullary gate) of a certified formula. -/
def NodePath.IsLeaf {d : Fin N → ℕ} {Φ : CertifiedFormula K N d} (p : NodePath Φ) : Prop :=
  p.subFormula.leafCount = 1

/-- Any certified formula with leaf count `1` computes a polynomial depending on at most one
variable `a ∈ degSupp d`. -/
theorem exists_single_var_of_leafCount_one [CommSemiring K] {d : Fin N → ℕ}
    (Φ : CertifiedFormula K N d) (h1 : Φ.leafCount = 1) :
    ∃ oa : Option (Fin N), (∀ a, oa = some a → a ∈ degSupp d) ∧
      ∀ i, Φ.polynomial.degreeOf i ≤ if oa = some i then d i else 0 := by
  induction Φ with
  | input j d hj =>
    refine ⟨some j, fun a ha ↦ ?_, fun i ↦ ?_⟩
    · injection ha with ha'; subst ha'; exact mem_degSupp.mpr (by omega)
    · rw [polynomial_input]
      have hdeg : (X j : MvPolynomial (Fin N) K).degreeOf i ≤ if j = i then 1 else 0 := by
        simpa [SPFormula.polynomial_input] using
          degreeOf_polynomial_le_formalDeg (K := K) (.input j) i
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceIte] at hdeg ⊢
        exact hdeg.trans hj
      · simp only [Option.some.injEq, hij, ↓reduceIte] at hdeg ⊢
        exact hdeg
  | const a d =>
    refine ⟨none, (fun _ h ↦ by cases h), fun i ↦ ?_⟩
    simp [polynomial_const]
  | @add m c d args ih =>
    cases m with
    | zero =>
      refine ⟨none, (fun _ h ↦ by cases h), fun i ↦ ?_⟩
      simp [polynomial_add]
    | succ m =>
      have hm0 : m = 0 := by
        rw [leafCount_add_succ] at h1
        have hsum : m + 1 ≤ ∑ j : Fin (m + 1), (args j).leafCount := by
          calc
            m + 1 = ∑ _j : Fin (m + 1), 1 := by simp
            _ ≤ ∑ j : Fin (m + 1), (args j).leafCount :=
                Finset.sum_le_sum fun j _ ↦ (args j).one_le_leafCount
        omega
      subst hm0
      have h0 : (args 0).leafCount = 1 := by
        simpa [leafCount_add_succ] using h1
      obtain ⟨oa, hoa, hdeg⟩ := ih 0 h0
      refine ⟨oa, hoa, fun i ↦ ?_⟩
      rw [polynomial_add]
      change (∑ j : Fin 1, C (c j) * (args j).polynomial).degreeOf i ≤ _
      rw [Fin.sum_univ_one]
      have hmul : (C (c 0) * (args 0).polynomial).degreeOf i ≤ (args 0).polynomial.degreeOf i := by
        calc
          (C (c 0) * (args 0).polynomial).degreeOf i
              ≤ (C (c 0)).degreeOf i + (args 0).polynomial.degreeOf i :=
                MvPolynomial.degreeOf_mul_le i _ _
          _ = (args 0).polynomial.degreeOf i := by simp
      exact hmul.trans (hdeg i)
  | @mul m d dj args hargs ih =>
    cases m with
    | zero =>
      refine ⟨none, (fun _ h ↦ by cases h), fun i ↦ ?_⟩
      simp [polynomial_mul]
    | succ m =>
      have hm0 : m = 0 := by
        rw [leafCount_mul_succ] at h1
        have hsum : m + 1 ≤ ∑ j : Fin (m + 1), (args j).leafCount := by
          calc
            m + 1 = ∑ _j : Fin (m + 1), 1 := by simp
            _ ≤ ∑ j : Fin (m + 1), (args j).leafCount :=
                Finset.sum_le_sum fun j _ ↦ (args j).one_le_leafCount
        omega
      subst hm0
      have h0 : (args 0).leafCount = 1 := by
        simpa [leafCount_mul_succ] using h1
      obtain ⟨oa, hoa, hdeg⟩ := ih 0 h0
      have hd_eq : ∀ i, d i = dj 0 i := fun i ↦ by simpa using hargs i
      refine ⟨oa, fun a ha ↦ ?_, fun i ↦ ?_⟩
      · rw [mem_degSupp, hd_eq a]; exact mem_degSupp.mp (hoa a ha)
      · rw [polynomial_mul]
        change (∏ j : Fin 1, (args j).polynomial).degreeOf i ≤ _
        rw [Fin.prod_univ_one, hd_eq i]
        exact hdeg i

/-- In a fan-in-at-most-2 certified formula with `2 ≤ Φ.leafCount` and `3 ≤ |Supp(d)|`, either
there is a leaf path `p` with `|Supp(d)| ≤ 3 * |Supp(d_p)|`, or there is a strict sub-formula
path `p` (`p.subFormula.leafCount < Φ.leafCount`) with
`|Supp(d)| ≤ 3 * |Supp(d_p)|` and `3 * |Supp(d_p)| ≤ 2 * |Supp(d)|`. -/
theorem exists_leaf_or_balanced_node {d : Fin N → ℕ} (Φ : CertifiedFormula K N d)
    (hfan : Φ.FanInAtMostTwo) (M : ℕ) (hM : 2 * M < 3 * (degSupp d).card) :
    (∃ p : NodePath Φ, p.subFormula.leafCount = 1 ∧ M ≤ 3 * (degSupp p.subLabel).card) ∨
    (∃ p : NodePath Φ, p.subFormula.leafCount < Φ.leafCount ∧
      M ≤ 3 * (degSupp p.subLabel).card ∧ 3 * (degSupp p.subLabel).card ≤ 2 * M) := by
  induction Φ with
  | input i d hi =>
    exact Or.inl ⟨.here, leafCount_input i d hi, by rw [NodePath.subLabel_here]; omega⟩
  | const a d =>
    exact Or.inl ⟨.here, leafCount_const a d, by rw [NodePath.subLabel_here]; omega⟩
  | @add m c d args ih =>
    have hfan' := fanInAtMostTwo_add_iff.mp hfan
    cases m with
    | zero =>
      exact Or.inl ⟨.here, leafCount_add_zero c d args, by rw [NodePath.subLabel_here]; omega⟩
    | succ m =>
      rcases ih 0 (hfan'.2 0) hM with ⟨p, h1, hge⟩ | ⟨p, hlt, hge, hle⟩
      · exact Or.inl ⟨.addChild 0 p, h1, hge⟩
      · refine Or.inr ⟨.addChild 0 p, ?_, hge, hle⟩
        have hle0 : (args 0).leafCount ≤ (CertifiedFormula.add c d args).leafCount := by
          rw [leafCount_add_succ]
          exact Finset.single_le_sum (f := fun j ↦ (args j).leafCount) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (0 : Fin (m + 1)))
        rw [NodePath.subFormula_addChild]
        exact hlt.trans_le hle0
  | @mul m d dj args hargs ih =>
    have hfan' := fanInAtMostTwo_mul_iff.mp hfan
    cases m with
    | zero =>
      exact Or.inl ⟨.here, leafCount_mul_zero d dj args hargs,
        by rw [NodePath.subLabel_here]; omega⟩
    | succ m =>
      cases m with
      | zero =>
        have hd0 : ∀ i, d i = dj 0 i := fun i ↦ by simpa using hargs i
        have hcard : (degSupp (dj 0)).card = (degSupp d).card := by
          congr 1; ext i; simp [mem_degSupp, hd0 i]
        rcases ih 0 (hfan'.2 0) (by omega) with ⟨p, h1, hge⟩ | ⟨p, hlt, hge, hle⟩
        · exact Or.inl ⟨.mulChild 0 p, h1, hge⟩
        · refine Or.inr ⟨.mulChild 0 p, ?_, hge, hle⟩
          have hle0 : (args 0).leafCount = (CertifiedFormula.mul d dj args hargs).leafCount := by
            simp [leafCount_mul_succ]
          rw [NodePath.subFormula_mulChild]
          exact hle0 ▸ hlt
      | succ m' =>
        have hm0 : m' = 0 := by have := hfan'.1; omega
        subst hm0
        -- Binary product gate: `d = dj 0 + dj 1`, so `|Supp(d)| ≤ |Supp(dj 0)| + |Supp(dj 1)|`.
        have hsub : degSupp d ⊆ degSupp (dj 0) ∪ degSupp (dj 1) := by
          intro i hi
          rw [mem_degSupp, hargs i, Fin.sum_univ_two] at hi
          rw [Finset.mem_union, mem_degSupp, mem_degSupp]
          omega
        have hcard_add : (degSupp d).card ≤ (degSupp (dj 0)).card + (degSupp (dj 1)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hleaf_lt : ∀ j : Fin 2,
            (args j).leafCount < (CertifiedFormula.mul d dj args hargs).leafCount := fun j ↦ by
          have hsum2 : (CertifiedFormula.mul d dj args hargs).leafCount =
              (args 0).leafCount + (args 1).leafCount := by
            rw [leafCount_mul_succ]
            exact Fin.sum_univ_two fun k : Fin 2 ↦ (args k).leafCount
          rw [hsum2]
          have h0 := (args 0).one_le_leafCount
          have h1 := (args 1).one_le_leafCount
          fin_cases j <;> dsimp <;> omega
        -- Pick the child `k` with the larger support.
        have hmax : ∃ k : Fin 2, M ≤ 3 * (degSupp (dj k)).card := by
          by_cases h0 : M ≤ 3 * (degSupp (dj 0)).card
          · exact ⟨0, h0⟩
          · exact ⟨1, by omega⟩
        obtain ⟨k, hk⟩ := hmax
        by_cases hbig : 2 * M < 3 * (degSupp (dj k)).card
        · rcases ih k (hfan'.2 k) hbig with ⟨p, h1, hge⟩ | ⟨p, hlt, hge, hle⟩
          · exact Or.inl ⟨.mulChild k p, h1, hge⟩
          · exact Or.inr ⟨.mulChild k p, hlt.trans (hleaf_lt k), hge, hle⟩
        · exact Or.inr ⟨.mulChild k .here, hleaf_lt k, hk,
            by rw [NodePath.subLabel_mulChild, NodePath.subLabel_here]; omega⟩

end CertifiedFormula

/-! ### Lemma 4.2 and Corollary 4.4: Log-Product Decomposition -/

/-- Auxiliary induction for Lemma 4.2 on uniformly homogeneous fan-in-2 certified formulas,
returning at most `Φ.leafCount` homogeneous `(d, v, L)`-form summands. -/
private theorem log_product_decomp_aux [Field K] :
    ∀ (v s : ℕ) {L : ℕ} {d : Fin N → ℕ} {deg : ℕ} (Φ : CertifiedFormula K N d),
      1 ≤ v →
      Φ.leafCount ≤ s →
      Φ.IsUniformHomog deg →
      3 ^ (v - 1) * L ≤ (degSupp d).card →
      ∃ (t : ℕ) (T : Fin t → MvPolynomial (Fin N) K),
        t ≤ Φ.leafCount ∧
        (∀ i, HasForm d v L (T i)) ∧
        Φ.polynomial = ∑ i, T i := by
  intro v
  induction v with
  | zero => intro _ _ _ _ _ hv; omega
  | succ v' ihv =>
    intro s
    induction s with
    | zero =>
      intro L d deg Φ _ hs
      have := Φ.one_le_leafCount
      omega
    | succ s' ihs =>
      intro L d deg Φ _ hs hhom hsupp
      -- Case `v' = 0` (`v = 1`): `Φ.polynomial` is already in `(d, 1, L)`-form!
      rcases v' with _ | v''
      · refine ⟨1, fun _ ↦ Φ.polynomial, Φ.one_le_leafCount, fun _ ↦ ?_, by simp⟩
        rw [hasForm_iff]
        refine ⟨Φ.isMultiRPoly, fun _ ↦ Φ.polynomial, fun _ ↦ d,
          fun _ ↦ ⟨Φ.isMultiRPoly, ⟨deg, hhom.isHomogeneous⟩⟩, by simp, fun _ ↦ by simp,
          fun j ↦ ?_⟩
        have hemp : (Finset.univ.filter fun k : Fin 1 ↦ k < j) = ∅ := by
          ext k; fin_cases k; fin_cases j; simp
        simpa [hemp] using hsupp
      -- Now `v = v'' + 2 ≥ 2`. Binarize `Φ` first.
      obtain ⟨Ψ, hfan, hΨhom, hΨpoly, hΨleaf⟩ := Φ.exists_binarize hhom
      have hv_ge : 2 ≤ v'' + 2 := by omega
      have hpow_ge : v'' + 2 ≤ 3 ^ (v'' + 1) := by
        clear * -
        induction v'' with
        | zero => omega
        | succ k ih =>
          rw [pow_succ]
          omega
      -- Base case `Ψ.leafCount = 1`.
      by_cases h1 : Ψ.leafCount = 1
      · obtain ⟨oa, hoa, hdeg_single⟩ := Ψ.exists_single_var_of_leafCount_one h1
        have hvL : (v'' + 2) * L ≤ (degSupp d).card :=
          (Nat.mul_le_mul_right L hpow_ge).trans hsupp
        refine ⟨1, fun _ ↦ Φ.polynomial, Φ.one_le_leafCount, fun _ ↦ ?_, by simp⟩
        rw [← hΨpoly]
        exact hasForm_of_single_var (by omega) hvL ⟨deg, hΨhom.isHomogeneous⟩ oa hoa hdeg_single
      -- Now `Ψ.leafCount ≥ 2`. If `L = 0`, trivial `(d, v, 0)`-form via `(Φ, d), (1, 0), ...`.
      rcases Nat.eq_zero_or_pos L with rfl | hLpos
      · refine ⟨1, fun _ ↦ Φ.polynomial, Φ.one_le_leafCount, fun _ ↦ ?_, by simp⟩
        rw [hasForm_iff]
        refine ⟨Φ.isMultiRPoly, fun j ↦ if j.val = 0 then Φ.polynomial else 1,
          fun j ↦ if j.val = 0 then d else 0, fun j ↦ ?_, ?_, fun i ↦ ?_, fun _ ↦ Nat.zero_le _⟩
        · dsimp only
          split_ifs
          · exact ⟨Φ.isMultiRPoly, ⟨deg, hhom.isHomogeneous⟩⟩
          · exact ⟨isMultiRPoly_iff.mpr fun _ ↦ by simp,
              ⟨0, by simpa using isHomogeneous_C (Fin N) (1 : K)⟩⟩
        · symm
          rw [Finset.prod_eq_single (0 : Fin (v'' + 2))]
          · simp
          · intro j _ hne; have : j.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · symm
          rw [Finset.sum_eq_single (0 : Fin (v'' + 2))]
          · simp
          · intro j _ hne; have : j.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      -- Now `L ≥ 1` and `|Supp(d)| ≥ 3^(v'' + 1) * L ≥ 3`.
      have hsupp' : 3 ^ (v'' + 1) * L ≤ (degSupp d).card := by simpa using hsupp
      have hM : 2 * (degSupp d).card < 3 * (degSupp d).card := by
        have hpos : 0 < (degSupp d).card := by
          have h3 : 1 ≤ 3 ^ (v'' + 1) := Nat.one_le_pow _ _ (by omega)
          have hmul : 1 * 1 ≤ 3 ^ (v'' + 1) * L := Nat.mul_le_mul h3 hLpos
          omega
        omega
      rcases Ψ.exists_leaf_or_balanced_node hfan (degSupp d).card hM with
        ⟨p, hp1, hpsupp⟩ | ⟨p, hplt, hpge, hple⟩
      · -- Case 1: a leaf `α` with `|Supp(d_α)| ≥ |Supp(d)| / 3 ≥ 3^(v'') * L ≥ (v - 1) * L`.
        obtain ⟨Ψext, Λ, hpeq, hpleaf, _, _, hphom⟩ := CertifiedFormula.extractNode p
        obtain ⟨⟨eΨ, hΨext_hom⟩, hΛhom⟩ := hphom deg hΨhom
        have hα_supp : (v'' + 1) * L ≤ (degSupp p.subLabel).card := by
          have h3 : 3 * (3 ^ v'' * L) ≤ 3 * (degSupp p.subLabel).card := by
            calc
              3 * (3 ^ v'' * L) = 3 ^ (v'' + 1) * L := by rw [pow_succ]; ring
              _ ≤ (degSupp d).card := hsupp
              _ ≤ 3 * (degSupp p.subLabel).card := hpsupp
          have hpow1 : v'' + 1 ≤ 3 ^ v'' := by
            clear * -
            induction v'' with
            | zero => omega
            | succ k ih => rw [pow_succ]; omega
          have h2 : 3 ^ v'' * L ≤ (degSupp p.subLabel).card := by omega
          exact (Nat.mul_le_mul_right L hpow1).trans h2
        -- Construct `(d, v, L)`-form for `Ψext.polynomial * p.subFormula.polynomial`.
        obtain ⟨oa, hoa, hdeg_single⟩ := p.subFormula.exists_single_var_of_leafCount_one hp1
        obtain ⟨dj, hdjsum, hdjcard, hdjdisj, hdj0⟩ :=
          exists_disjoint_deg_decomp p.subLabel (v := v'' + 1) (L := L) (by omega) hα_supp oa hoa
        -- Take the first `v'' + 1` tuples with `|Supp| = L` by trimming each `dj j` to size `L`,
        -- or simply use exact size-`L` subsets! Wait: Eq. (4.8) needs `|Supp(dj j)| = L` so the
        -- remainder `d - ∑_{j < v-1} dj j` still has `|Supp(d)| - (v-1) L ≥ L` fresh variables!
        have htrim : ∀ j : Fin (v'' + 1),
            ∃ S : Finset (Fin N), S ⊆ degSupp (dj j) ∧ S.card = L ∧
              (j.val = 0 → ∀ a, oa = some a → a ∈ S) := fun j ↦ by
          by_cases hj0 : j.val = 0
          · cases hoa_eq : oa with
            | none =>
              obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hdjcard j)
              exact ⟨S, hSsub, hScard, fun _ _ h ↦ by cases h⟩
            | some a =>
              have ha_in : a ∈ degSupp (dj j) := by
                have hj0' : j = ⟨0, by omega⟩ := Fin.ext hj0
                rw [hj0', mem_degSupp, hdj0 a hoa_eq]
                exact mem_degSupp.mp (hoa a hoa_eq)
              have hcard_er : L - 1 ≤ ((degSupp (dj j)).erase a).card := by
                rw [Finset.card_erase_of_mem ha_in]; have := hdjcard j; omega
              obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hcard_er
              refine ⟨insert a S', Finset.insert_subset ha_in
                (hS'sub.trans (Finset.erase_subset _ _)), ?_, fun _ a' ha' ↦ ?_⟩
              · rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hS'sub h)).1 rfl),
                  hS'card]; omega
              · injection ha' with ha''; subst ha''; exact Finset.mem_insert_self _ _
          · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hdjcard j)
            exact ⟨S, hSsub, hScard, fun h ↦ absurd h hj0⟩
        choose Sj hSj_sub hSj_card hSj_a using htrim
        let dj' : Fin (v'' + 1) → Fin N → ℕ := fun j i ↦ if i ∈ Sj j then dj j i else 0
        have hdj'_supp : ∀ j, degSupp (dj' j) = Sj j := fun j ↦ by
          ext i
          simp only [mem_degSupp, dj']
          by_cases hi : i ∈ Sj j
          · simp [hi, mem_degSupp.mp (hSj_sub j hi)]
          · simp [hi]
        have hdj'_le : ∀ i, ∑ j : Fin (v'' + 1), dj' j i ≤ d i := fun i ↦ by
          calc
            ∑ j : Fin (v'' + 1), dj' j i
                ≤ ∑ j : Fin (v'' + 1), dj j i :=
                  Finset.sum_le_sum fun j _ ↦ by dsimp only [dj']; split_ifs <;> omega
            _ = p.subLabel i := (hdjsum i).symm
            _ ≤ d i := p.subLabel_le i
        let dlast : Fin N → ℕ := fun i ↦ d i - ∑ j : Fin (v'' + 1), dj' j i
        let dfull : Fin (v'' + 2) → Fin N → ℕ := Fin.snoc dj' dlast
        let gfull : Fin (v'' + 2) → MvPolynomial (Fin N) K :=
          Fin.snoc (fun j : Fin (v'' + 1) ↦ if j.val = 0 then p.subFormula.polynomial else 1)
            Ψext.polynomial
        have hterm_form : HasForm d (v'' + 2) L (Ψext.polynomial * p.subFormula.polynomial) := by
          rw [hasForm_iff]
          refine ⟨isMultiRPoly_iff.mpr fun i ↦ ?_, gfull, dfull, ?_, ?_, ?_, ?_⟩
          · calc
              (Ψext.polynomial * p.subFormula.polynomial).degreeOf i
                  ≤ Ψext.polynomial.degreeOf i + p.subFormula.polynomial.degreeOf i :=
                    MvPolynomial.degreeOf_mul_le i _ _
              _ ≤ (d i - p.subLabel i) + p.subLabel i :=
                    Nat.add_le_add (isMultiRPoly_iff.mp Ψext.isMultiRPoly i)
                      (isMultiRPoly_iff.mp p.subFormula.isMultiRPoly i)
              _ = d i := Nat.sub_add_cancel (p.subLabel_le i)
          · intro j
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp only [gfull, dfull, Fin.snoc_last]
              refine ⟨isMultiRPoly_iff.mpr fun i ↦
                  (isMultiRPoly_iff.mp Ψext.isMultiRPoly i).trans ?_,
                ⟨eΨ, hΨext_hom.isHomogeneous⟩⟩
              have hle : ∑ k : Fin (v'' + 1), dj' k i ≤ p.subLabel i := by
                rw [hdjsum i]
                exact Finset.sum_le_sum fun k _ ↦ by dsimp only [dj']; split_ifs <;> omega
              dsimp only [dlast]; omega
            · simp only [gfull, dfull, Fin.snoc_castSucc]
              split_ifs with hj0
              · obtain ⟨degα, _, hαhom⟩ := p.exists_subDeg hΨhom
                refine ⟨isMultiRPoly_iff.mpr fun i ↦ (hdeg_single i).trans ?_,
                  ⟨degα, hαhom.isHomogeneous⟩⟩
                split_ifs with hia
                · have hj0' : j' = ⟨0, by omega⟩ := Fin.ext hj0
                  have haSj' : i ∈ Sj ⟨0, by omega⟩ := hj0' ▸ hSj_a j' hj0 i hia
                  rw [hj0']
                  simp only [dj', haSj', ↓reduceIte, hdj0 i hia]
                  exact le_rfl
                · exact Nat.zero_le _
              · exact ⟨isMultiRPoly_iff.mpr fun _ ↦ by simp,
                  ⟨0, by simpa using isHomogeneous_C (Fin N) (1 : K)⟩⟩
          · rw [Fin.prod_univ_castSucc]
            simp only [gfull, Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.prod_eq_single (0 : Fin (v'' + 1))]
            · simp [mul_comm]
            · intro j _ hne; have : j.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i
            rw [Fin.sum_univ_castSucc]
            simp only [dfull, Fin.snoc_last, Fin.snoc_castSucc, dlast]
            have := hdj'_le i
            omega
          · intro j
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp only [dfull, Fin.snoc_last]
              have hU : (Finset.univ.filter fun k : Fin (v'' + 2) ↦ k < Fin.last (v'' + 1)).biUnion
                  (fun k ↦ degSupp (dfull k)) =
                  Finset.univ.biUnion fun k : Fin (v'' + 1) ↦ Sj k := by
                ext x
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨k, hk, hx⟩
                  refine ⟨⟨k.val, hk⟩, ?_⟩
                  have hkeq : k = (⟨k.val, hk⟩ : Fin (v'' + 1)).castSucc := rfl
                  dsimp only [dfull] at hx
                  rw [hkeq, Fin.snoc_castSucc, hdj'_supp] at hx
                  exact hx
                · rintro ⟨k, hx⟩
                  exact ⟨k.castSucc, k.isLt, by simpa [dfull, hdj'_supp] using hx⟩
              rw [hU]
              have hsub_sdiff : degSupp d \ (Finset.univ.biUnion Sj) ⊆
                  degSupp dlast \ (Finset.univ.biUnion Sj) := by
                intro i hi
                rw [Finset.mem_sdiff] at hi ⊢
                refine ⟨?_, hi.2⟩
                have hzero : ∑ k : Fin (v'' + 1), dj' k i = 0 := by
                  refine Finset.sum_eq_zero fun k _ ↦ ?_
                  have hnot : i ∉ Sj k := fun h ↦
                    hi.2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, h⟩)
                  simp [dj', hnot]
                rw [mem_degSupp, show dlast i = d i by simp [dlast, hzero]]
                exact mem_degSupp.mp hi.1
              have hcard_U : (Finset.univ.biUnion Sj).card ≤ (v'' + 1) * L := by
                calc
                  (Finset.univ.biUnion Sj).card
                      ≤ ∑ k : Fin (v'' + 1), (Sj k).card := Finset.card_biUnion_le
                  _ = ∑ _k : Fin (v'' + 1), L := Finset.sum_congr rfl fun k _ ↦ hSj_card k
                  _ = (v'' + 1) * L := by simp
              have hdiff_le : (degSupp d).card - (Finset.univ.biUnion Sj).card ≤
                  (degSupp d \ Finset.univ.biUnion Sj).card := Finset.le_card_sdiff _ _
              have hfinal : (degSupp d).card ≥ (v'' + 2) * L :=
                (Nat.mul_le_mul_right L hpow_ge).trans hsupp
              have hstep : (v'' + 2) * L = (v'' + 1) * L + L := by ring
              have hcard_sd := Finset.card_le_card hsub_sdiff
              change L ≤ (degSupp dlast \ Finset.univ.biUnion Sj).card
              omega
            · simp only [dfull, Fin.snoc_castSucc, hdj'_supp]
              have hdisj_prev : Disjoint (Sj j')
                  ((Finset.univ.filter fun k : Fin (v'' + 2) ↦ k < j'.castSucc).biUnion
                    fun k ↦ degSupp (dfull k)) := by
                rw [Finset.disjoint_biUnion_right]
                intro k hk
                have hklt : k.val < j'.val := (Finset.mem_filter.mp hk).2
                let k' : Fin (v'' + 1) := ⟨k.val, Nat.lt_trans hklt j'.isLt⟩
                have hkeq : k = k'.castSucc := rfl
                dsimp only [dfull]
                rw [hkeq, Fin.snoc_castSucc, hdj'_supp]
                exact (hdjdisj j' k' (fun h ↦ by
                    have hv := congrArg Fin.val h
                    dsimp only [k'] at hv
                    omega)).mono (hSj_sub j') (hSj_sub k')
              rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj_prev, hSj_card j']
        -- Now handle `Λ` via induction hypothesis on `s'`.
        cases Λ with
        | none =>
          refine ⟨1, fun _ ↦ Ψext.polynomial * p.subFormula.polynomial, Φ.one_le_leafCount,
            fun _ ↦ hterm_form, ?_⟩
          rw [← hΨpoly]; simpa using hpeq
        | some L0 =>
          have hL0_leaf : L0.leafCount ≤ s' := by
            have hl : 1 + L0.leafCount ≤ Ψ.leafCount := by simpa [hp1] using hpleaf
            omega
          obtain ⟨t₁, T₁, ht₁_le, hT₁_form, hT₁_sum⟩ :=
            ihs L0 (by omega) hL0_leaf (hΛhom L0 rfl) hsupp
          refine ⟨t₁ + 1, Fin.cons (Ψext.polynomial * p.subFormula.polynomial) T₁, ?_, ?_, ?_⟩
          · have hl : 1 + L0.leafCount ≤ Ψ.leafCount := by simpa [hp1] using hpleaf
            omega
          · intro j; exact Fin.cases hterm_form hT₁_form j
          · rw [← hΨpoly, hpeq, Option.elim_some, hT₁_sum, Fin.sum_univ_succ, Fin.cons_zero]
            simp
      · -- Case 2: strict sub-formula `p` with `|Supp(d)|/3 ≤ |Supp(d_p)| ≤ 2|Supp(d)|/3`.
        obtain ⟨Ψext, Λ, hpeq, hpleaf, _, _, hphom⟩ := CertifiedFormula.extractNode p
        obtain ⟨⟨eΨ, hΨext_hom⟩, hΛhom⟩ := hphom deg hΨhom
        obtain ⟨degα, _, hαhom⟩ := p.exists_subDeg hΨhom
        have hα_supp : 3 ^ v'' * L ≤ (degSupp p.subLabel).card := by
          have : 3 * (3 ^ v'' * L) = 3 ^ (v'' + 1) * L := by rw [pow_succ]; ring
          omega
        -- Apply IH on `v'' + 1` to `p.subFormula`.
        obtain ⟨t₂, T₂, ht₂_le, hT₂_form, hT₂_sum⟩ :=
          ihv p.subFormula.leafCount p.subFormula (by omega) le_rfl hαhom hα_supp
        -- Each `T₂ j * Ψext.polynomial` has a `(d, v'' + 2, L)`-form!
        have hmul_form : ∀ j : Fin t₂,
            HasForm d (v'' + 2) L (T₂ j * Ψext.polynomial) := fun j ↦ by
          obtain ⟨hT₂_mr, g, dj, hg, hT₂_prod, hdjsum, hdjfresh⟩ := hasForm_iff.mp (hT₂_form j)
          let drem : Fin N → ℕ := fun i ↦ d i - p.subLabel i
          let dfull2 : Fin (v'' + 2) → Fin N → ℕ := Fin.snoc dj drem
          rw [hasForm_iff]
          refine ⟨isMultiRPoly_iff.mpr fun i ↦ ?_, Fin.snoc g Ψext.polynomial, dfull2,
            ?_, ?_, ?_, ?_⟩
          · calc
              (T₂ j * Ψext.polynomial).degreeOf i
                  ≤ (T₂ j).degreeOf i + Ψext.polynomial.degreeOf i :=
                    MvPolynomial.degreeOf_mul_le i _ _
              _ ≤ p.subLabel i + (d i - p.subLabel i) :=
                    Nat.add_le_add (isMultiRPoly_iff.mp hT₂_mr i)
                      (isMultiRPoly_iff.mp Ψext.isMultiRPoly i)
              _ = d i := Nat.add_sub_of_le (p.subLabel_le i)
          · intro k
            refine Fin.lastCases ?_ (fun k' ↦ ?_) k
            · simp only [dfull2, Fin.snoc_last]
              exact ⟨Ψext.isMultiRPoly, ⟨eΨ, hΨext_hom.isHomogeneous⟩⟩
            · simp only [dfull2, Fin.snoc_castSucc]; exact hg k'
          · rw [Fin.prod_univ_castSucc]; simp [hT₂_prod]
          · intro i
            rw [Fin.sum_univ_castSucc]
            simp only [dfull2, Fin.snoc_last, Fin.snoc_castSucc, drem]
            rw [← hdjsum i]
            exact (Nat.add_sub_of_le (p.subLabel_le i)).symm
          · intro k
            refine Fin.lastCases ?_ (fun k' ↦ ?_) k
            · simp only [dfull2, Fin.snoc_last]
              have hU : (Finset.univ.filter fun l : Fin (v'' + 2) ↦ l < Fin.last (v'' + 1)).biUnion
                  (fun l ↦ degSupp (dfull2 l)) = degSupp p.subLabel := by
                ext i
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                  mem_degSupp]
                constructor
                · rintro ⟨l, hl, hne⟩
                  have hleq : l = (⟨l.val, hl⟩ : Fin (v'' + 1)).castSucc := rfl
                  dsimp only [dfull2] at hne
                  rw [hleq, Fin.snoc_castSucc] at hne
                  rw [hdjsum i]
                  intro h0
                  exact hne ((Finset.sum_eq_zero_iff.mp h0) ⟨l.val, hl⟩ (Finset.mem_univ _))
                · intro hne
                  rw [hdjsum i] at hne
                  obtain ⟨l', _, hl'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
                  exact ⟨l'.castSucc, l'.isLt, by simpa [dfull2] using hl'⟩
              rw [hU]
              have hsub_sdiff : degSupp d \ degSupp p.subLabel ⊆
                  degSupp drem \ degSupp p.subLabel := by
                intro i hi
                rw [Finset.mem_sdiff, mem_degSupp, mem_degSupp] at hi ⊢
                refine ⟨?_, hi.2⟩
                push Not at hi
                simp [drem, hi.2, hi.1]
              have hcard_le : (degSupp d).card - (degSupp p.subLabel).card ≤
                  (degSupp d \ degSupp p.subLabel).card := Finset.le_card_sdiff _ _
              have h3 : 3 * L ≤ (degSupp d).card := by
                have hpow : 3 ≤ 3 ^ (v'' + 1) := by
                  calc 3 = 3 ^ 1 := by norm_num
                    _ ≤ 3 ^ (v'' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                exact (Nat.mul_le_mul_right L hpow).trans hsupp
              have := Finset.card_le_card hsub_sdiff
              omega
            · simp only [dfull2, Fin.snoc_castSucc]
              have hU : (Finset.univ.filter fun l : Fin (v'' + 2) ↦ l < k'.castSucc).biUnion
                  (fun l ↦ degSupp (dfull2 l)) =
                  (Finset.univ.filter fun l : Fin (v'' + 1) ↦ l < k').biUnion
                    (fun l ↦ degSupp (dj l)) := by
                ext i
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨l, hl, hi⟩
                  have hlt : l.val < k'.val := hl
                  let l' : Fin (v'' + 1) := ⟨l.val, Nat.lt_trans hlt k'.isLt⟩
                  have hleq : l = l'.castSucc := rfl
                  dsimp only [dfull2] at hi
                  rw [hleq, Fin.snoc_castSucc] at hi
                  exact ⟨l', hlt, hi⟩
                · rintro ⟨l', hl', hi⟩
                  exact ⟨l'.castSucc, hl', by simpa [dfull2] using hi⟩
              rw [hU]
              exact hdjfresh k'
        -- Now handle `Λ` via IH on `s'`.
        cases Λ with
        | none =>
          refine ⟨t₂, fun j ↦ T₂ j * Ψext.polynomial, by omega, hmul_form, ?_⟩
          rw [← hΨpoly, hpeq, Option.elim_none, add_zero, hT₂_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        | some L0 =>
          have hL0_leaf : L0.leafCount ≤ s' := by
            have hp_pos := p.subFormula.one_le_leafCount
            have hl : p.subFormula.leafCount + L0.leafCount ≤ Ψ.leafCount := by simpa using hpleaf
            omega
          obtain ⟨t₁, T₁, ht₁_le, hT₁_form, hT₁_sum⟩ :=
            ihs L0 (by omega) hL0_leaf (hΛhom L0 rfl) hsupp
          refine ⟨t₂ + t₁, Fin.append (fun j ↦ T₂ j * Ψext.polynomial) T₁, ?_, ?_, ?_⟩
          · have hl : p.subFormula.leafCount + L0.leafCount ≤ Ψ.leafCount := by simpa using hpleaf
            omega
          · intro j
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
            · simpa using hmul_form a
            · simpa using hT₁_form b
          · rw [← hΨpoly, hpeq, Option.elim_some, hT₂_sum, hT₁_sum, Fin.sum_univ_add]
            simp only [Fin.append_left, Fin.append_right]
            rw [Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Lemma 4.2 (Log-product decomposition)**: if an `N`-variate polynomial `f` is computed by a
homogeneous multi-`d`-ic formula `F` of leaf size `s = treeLeaves F` and
`|Supp(d)| ≥ 3^(v - 1) * ⌈√N⌉` (`v ≥ 1`), then `f` is a sum of `s` homogeneous
`(d, v, ⌈√N⌉)`-form polynomials. -/
theorem log_product_decomp [Field K] {v : ℕ} (hv : 1 ≤ v) {d : Fin N → ℕ}
    {F : SPFormula K N} (hF_hom : IsHomogeneousFormula F) (hF_mr : IsMultiRFormula d F)
    (hsupp : 3 ^ (v - 1) * Nat.ceil (Real.sqrt N) ≤ (degSupp d).card) :
    ∃ T : Fin (treeLeaves F) → MvPolynomial (Fin N) K,
      (∀ i, HasForm d v (Nat.ceil (Real.sqrt N)) (T i)) ∧
      F.polynomial = ∑ i, T i := by
  obtain ⟨Φ, hpoly, hleaf, _, hΦhom⟩ := exists_certifiedFormula hF_mr
  obtain ⟨deg, hdeg⟩ := hF_hom.isHomogeneous
  rw [← hpoly] at hdeg
  obtain ⟨Φ', hΦ'hom, hΦ'poly, hΦ'leaf, _⟩ := Φ.exists_uniformHomog (hΦhom hF_hom) hdeg
  obtain ⟨t, T, ht_le, hT_form, hT_sum⟩ :=
    log_product_decomp_aux v Φ'.leafCount Φ' hv le_rfl hΦ'hom hsupp
  have ht_le_F : t ≤ treeLeaves F := ht_le.trans (hΦ'leaf.trans_eq hleaf)
  have hvL : v * Nat.ceil (Real.sqrt N) ≤ (degSupp d).card := by
    have hpow : v ≤ 3 ^ (v - 1) := by
      cases v with
      | zero => omega
      | succ v' =>
        clear * -
        induction v' with
        | zero => omega
        | succ k ih =>
          have h1 : k + 1 + 1 - 1 = k + 1 := by omega
          have h2 : k + 1 - 1 = k := by omega
          rw [h1, pow_succ]
          rw [h2] at ih
          omega
    exact (Nat.mul_le_mul_right _ hpow).trans hsupp
  refine ⟨fun i ↦ if h : i.val < t then T ⟨i.val, h⟩ else 0, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hT_form ⟨i.val, h⟩
    · exact hasForm_zero hv hvL
  · rw [← hpoly, ← hΦ'poly, hT_sum]
    have hsplit : ∑ i : Fin (treeLeaves F), (if h : i.val < t then T ⟨i.val, h⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (treeLeaves F) ↦ i.val < t),
          (if h : i.val < t then T ⟨i.val, h⟩ else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (treeLeaves F) ↦ i.val < t)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (treeLeaves F) ↦ ¬ i.val < t),
          (if h : i.val < t then T ⟨i.val, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [h0, add_zero]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (fun x : Fin t ↦ x.val) h))
      (fun j _ ↦ ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt ht_le_F⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])

/-- Pure integer support inequality for Corollary 4.4: for `16 ≤ N` and `v = Nat.log 2 N / 4`,
`3^(v - 1) * ⌈√N⌉ ≤ N`. -/
private theorem three_pow_mul_ceil_sqrt_le {N : ℕ} (hN : 16 ≤ N) :
    3 ^ (Nat.log 2 N / 4 - 1) * Nat.ceil (Real.sqrt N) ≤ N := by
  set v := Nat.log 2 N / 4
  have hlog : 4 ≤ Nat.log 2 N := by
    have : 2 ^ 4 ≤ N := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  have hv1 : 1 ≤ v := by omega
  have h16 : 16 ^ v ≤ N := by
    have h4v : 4 * v ≤ Nat.log 2 N := Nat.mul_div_le _ _
    calc
      16 ^ v = (2 ^ 4) ^ v := by norm_num
      _ = 2 ^ (4 * v) := by rw [← pow_mul]
      _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by omega) h4v
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h3le4 : 3 * 3 ^ (v - 1) ≤ 4 ^ v := by
    rw [← pow_succ', Nat.sub_add_cancel hv1]
    exact Nat.pow_le_pow_left (by omega) v
  have hceil : (Nat.ceil (Real.sqrt N) : ℝ) ≤ 2 * Real.sqrt N := by
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
    calc
      (Nat.ceil (Real.sqrt N) : ℝ) ≤ Real.sqrt N + 1 :=
        (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
      _ ≤ 2 * Real.sqrt N := by linarith
  have h4le : (4 : ℝ) ^ v ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    have : ((4 : ℝ) ^ v) ^ 2 = (16 : ℝ) ^ v := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    exact_mod_cast h16
  have hreal : (3 * 3 ^ (v - 1) : ℝ) * (Nat.ceil (Real.sqrt N) : ℝ) ≤ 2 * (N : ℝ) := by
    have h3r : (3 * 3 ^ (v - 1) : ℝ) ≤ (4 : ℝ) ^ v := by exact_mod_cast h3le4
    calc
      (3 * 3 ^ (v - 1) : ℝ) * (Nat.ceil (Real.sqrt N) : ℝ)
          ≤ (4 : ℝ) ^ v * (2 * Real.sqrt N) := by gcongr
      _ ≤ Real.sqrt N * (2 * Real.sqrt N) := by gcongr
      _ = 2 * (Real.sqrt N) ^ 2 := by ring
      _ = 2 * (N : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hnat : 3 * (3 ^ (v - 1) * Nat.ceil (Real.sqrt N)) ≤ 2 * N := by
    exact_mod_cast (show (3 * (3 ^ (v - 1) * Nat.ceil (Real.sqrt N)) : ℕ) ≤ (2 * N : ℝ) by
      push_cast; linarith)
  omega

/-- **Corollary 4.4**: for `r ≥ 1` and `N ≥ 16`, any `N`-variate polynomial computed by a
homogeneous multi-`r`-ic formula `F` of size `s = treeLeaves F` is a sum of `s` homogeneous
`((r, ..., r), ⌊log₂ N / 4⌋, ⌈√N⌉)`-form polynomials. -/
theorem log_product_decomp_cor [Field K] {r : ℕ} (hr : 1 ≤ r) (hN : 16 ≤ N)
    {F : SPFormula K N} (hF_hom : IsHomogeneousFormula F) (hF_mr : IsMultiScalarFormula r F) :
    ∃ T : Fin (treeLeaves F) → MvPolynomial (Fin N) K,
      (∀ i, HasForm (fun _ ↦ r) (Nat.log 2 N / 4) (Nat.ceil (Real.sqrt N)) (T i)) ∧
      F.polynomial = ∑ i, T i := by
  have hlog : 4 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 4 ≤ N)
  have hsupp : 3 ^ (Nat.log 2 N / 4 - 1) * Nat.ceil (Real.sqrt N) ≤
      (degSupp (fun _ : Fin N ↦ r)).card := by
    have hcard : (degSupp (fun _ : Fin N ↦ r)).card = N := by
      have heq : degSupp (fun _ : Fin N ↦ r) = Finset.univ := by
        ext i; simp only [mem_degSupp, Finset.mem_univ, iff_true]; omega
      rw [heq, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    exact three_pow_mul_ceil_sqrt_le hN
  exact log_product_decomp (by omega) hF_hom
    (isMultiRFormula_iff.mpr (isMultiScalarFormula_iff.mp hF_mr)) hsupp

end Papers.toc_v014a016
