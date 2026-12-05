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

public import Papers.toc_v014a016.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forms, Homogeneous Normalization, Binarization, and Node Extraction

This module formalizes Definition 4.1 (`HasForm`), homogeneous normalization and binarization of
certified multi-`r`-ic formulas, and Proposition 4.3 (`extractNode`) of Kayal, Saha, and Tavenas
(`toc-v014a016`, `doi:10.4086/toc.2018.v014a016`).

## Main definitions

* `Papers.toc_v014a016.HasForm`: a polynomial in `(d, v, L)`-form (Definition 4.1).
* `Papers.toc_v014a016.CertifiedFormula.IsUniformHomog`: uniformly homogeneous certified formulas.
* `Papers.toc_v014a016.CertifiedFormula.FanInAtMostTwo`: fan-in at most `2` certified formulas.
* `Papers.toc_v014a016.CertifiedFormula.NodePath`: root-to-node paths in certified formulas.

## Main results

* `Papers.toc_v014a016.exists_disjoint_deg_decomp`, `Papers.toc_v014a016.hasForm_zero`,
  `Papers.toc_v014a016.hasForm_of_single_var`: support-partitioning helpers.
* `Papers.toc_v014a016.CertifiedFormula.exists_uniformHomog`: homogeneous pruning.
* `Papers.toc_v014a016.CertifiedFormula.exists_binarize`: fan-in-2 binarization.
* `Papers.toc_v014a016.CertifiedFormula.extractNode`: Proposition 4.3.
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

variable {K : Type*} {N : ℕ}

/-! ### Definition 4.1: `(d, v, L)`-Forms and Degree Support Partitioning -/

/-- A polynomial `T` has a `(d, v, L)`-form if `T` is multi-`d`-ic and factors as `∏ j, g j`
where each `g j` is a homogeneous multi-`(dj j)`-ic polynomial, `d = ∑ j, dj j`, and each
`degSupp (dj j)` contains at least `L` fresh variables not occurring in earlier `degSupp (dj k)`
for `k < j` (Definition 4.1). -/
def HasForm [CommSemiring K] (d : Fin N → ℕ) (v L : ℕ) (T : MvPolynomial (Fin N) K) : Prop :=
  IsMultiRPoly d T ∧
    ∃ (g : Fin v → MvPolynomial (Fin N) K) (dj : Fin v → Fin N → ℕ),
      (∀ j, IsMultiRPoly (dj j) (g j) ∧ ∃ e, (g j).IsHomogeneous e) ∧
      T = ∏ j, g j ∧
      (∀ i, d i = ∑ j, dj j i) ∧
      ∀ j : Fin v,
        L ≤ (degSupp (dj j) \
          (Finset.univ.filter fun k : Fin v ↦ k < j).biUnion fun k ↦ degSupp (dj k)).card

/-- Characterization of `HasForm`. -/
theorem hasForm_iff [CommSemiring K] {d : Fin N → ℕ} {v L : ℕ} {T : MvPolynomial (Fin N) K} :
    HasForm d v L T ↔
      IsMultiRPoly d T ∧
        ∃ (g : Fin v → MvPolynomial (Fin N) K) (dj : Fin v → Fin N → ℕ),
          (∀ j, IsMultiRPoly (dj j) (g j) ∧ ∃ e, (g j).IsHomogeneous e) ∧
          T = ∏ j, g j ∧
          (∀ i, d i = ∑ j, dj j i) ∧
          ∀ j : Fin v,
            L ≤ (degSupp (dj j) \
              (Finset.univ.filter fun k : Fin v ↦ k < j).biUnion fun k ↦ degSupp (dj k)).card :=
  Iff.rfl

/-- Every polynomial in `(d, v, L)`-form is homogeneous. -/
theorem HasForm.isHomogeneous [CommSemiring K] {d : Fin N → ℕ} {v L : ℕ}
    {T : MvPolynomial (Fin N) K} (hT : HasForm d v L T) :
    ∃ e, T.IsHomogeneous e := by
  obtain ⟨_, g, _, hg, rfl, _, _⟩ := hT
  choose e he using fun j ↦ (hg j).2
  exact ⟨∑ j, e j, MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦ he j⟩

/-- Helper: partition a degree tuple `d` with `v * L ≤ |Supp(d)|` (`1 ≤ v`) into `v` degree tuples
with pairwise disjoint supports each of size at least `L`, placing any chosen index `a` into the
first block when `a ∈ degSupp d`. -/
theorem exists_disjoint_deg_decomp (d : Fin N → ℕ) {v L : ℕ} (hv : 1 ≤ v)
    (hL : v * L ≤ (degSupp d).card) (oa : Option (Fin N))
    (hoa : ∀ a, oa = some a → a ∈ degSupp d) :
    ∃ dj : Fin v → Fin N → ℕ,
      (∀ i, d i = ∑ j, dj j i) ∧
      (∀ j, L ≤ (degSupp (dj j)).card) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (degSupp (dj j₁)) (degSupp (dj j₂))) ∧
      (∀ a, oa = some a → dj ⟨0, hv⟩ a = d a) := by
  classical
  set S := degSupp d
  have hS_pos : 0 < S.card ∨ L = 0 := by
    rcases Nat.eq_zero_or_pos L with rfl | hLp
    · exact Or.inr rfl
    · exact Or.inl (by nlinarith)
  -- Enumerate `S` via an equivalence `e : Fin S.card ≃ S`, sending `0` to `a` if `oa = some a`.
  have he_exists : ∃ e : Fin S.card ≃ S,
      ∀ a (ha : oa = some a), ∃ h0 : 0 < S.card, (e ⟨0, h0⟩).1 = a := by
    let e0 : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    cases oa with
    | none => exact ⟨e0, fun _ h ↦ by cases h⟩
    | some a =>
      have haS : a ∈ S := hoa a rfl
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
      let idx : Fin S.card := e0.symm ⟨a, haS⟩
      refine ⟨(Equiv.swap ⟨0, hpos⟩ idx).trans e0, fun a' ha' ↦ ?_⟩
      injection ha' with ha''
      subst ha''
      refine ⟨hpos, ?_⟩
      simp [idx]
  obtain ⟨e, he⟩ := he_exists
  -- Assign each `k : Fin S.card` to block `min (k / L) (v - 1)` when `L > 0`, or block `0`.
  let block : Fin S.card → Fin v := fun k ↦
    if hL0 : L = 0 then ⟨0, hv⟩
    else ⟨min (k.val / L) (v - 1), by omega⟩
  let dj : Fin v → Fin N → ℕ := fun j i ↦
    if hi : i ∈ S then if block (e.symm ⟨i, hi⟩) = j then d i else 0 else 0
  refine ⟨dj, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single (block (e.symm ⟨i, hi⟩))]
      · simp [dj, hi]
      · intro j _ hj; simp [dj, hi, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hdi : d i = 0 := by simpa [S] using hi
      rw [hdi]
      exact (Finset.sum_eq_zero fun j _ ↦ by simp [dj, hi]).symm
  · intro j
    rcases Nat.eq_zero_or_pos L with rfl | hLp
    · exact Nat.zero_le _
    · have hsub : (Finset.range L).attach.image
          (fun t ↦ (e ⟨j.val * L + t.1, by
            have hj : j.val + 1 ≤ v := j.isLt
            have htL : t.1 < L := Finset.mem_range.mp t.2
            nlinarith⟩).1) ⊆ degSupp (dj j) := by
        intro x hx
        obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hx
        have htL : t < L := Finset.mem_range.mp ht
        set idx : Fin S.card := ⟨j.val * L + t, by have hj := j.isLt; nlinarith⟩
        have hxS : (e idx).1 ∈ S := (e idx).2
        have hblk : block (e.symm ⟨(e idx).1, hxS⟩) = j := by
          have heq : e.symm ⟨(e idx).1, hxS⟩ = idx := by
            apply e.injective
            simp
          rw [heq]
          ext
          simp only [block, Nat.ne_of_gt hLp, ↓reduceDIte]
          have hdiv : (j.val * L + t) / L = j.val := by
            rw [mul_comm j.val L, Nat.mul_add_div hLp, Nat.div_eq_of_lt htL, add_zero]
          have hlt : j.val ≤ v - 1 := by omega
          simp [idx, hdiv, min_eq_left hlt]
        simp only [mem_degSupp, dj, hxS, ↓reduceDIte, hblk, ↓reduceIte]
        exact mem_degSupp.mp hxS
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn] at hcard
      · simpa using hcard
      · intro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ heq
        have ht₁' : t₁ < L := Finset.mem_range.mp ht₁
        have ht₂' : t₂ < L := Finset.mem_range.mp ht₂
        have heq' : e ⟨j.val * L + t₁, by have hj := j.isLt; nlinarith⟩ =
            e ⟨j.val * L + t₂, by have hj := j.isLt; nlinarith⟩ := Subtype.ext heq
        have hval := congrArg Fin.val (e.injective heq')
        change j.val * L + t₁ = j.val * L + t₂ at hval
        exact Subtype.ext (Nat.add_left_cancel hval)
  · intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [mem_degSupp, dj] at hi₁ hi₂
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte] at hi₁ hi₂
      by_cases h1 : block (e.symm ⟨i, hi⟩) = j₁
      · by_cases h2 : block (e.symm ⟨i, hi⟩) = j₂
        · exact hne (h1.symm.trans h2)
        · simp [h2] at hi₂
      · simp [h1] at hi₁
    · simp [hi] at hi₁
  · intro a ha
    obtain ⟨h0, he0⟩ := he a ha
    have haS : a ∈ S := hoa a ha
    have hidx : e.symm ⟨a, haS⟩ = ⟨0, h0⟩ := by
      apply e.injective
      exact Subtype.ext (by simp [he0])
    have hblk : block (e.symm ⟨a, haS⟩) = ⟨0, hv⟩ := by
      rw [hidx]
      ext
      simp only [block]
      split_ifs <;> simp
    simp [dj, haS, hblk]

/-- The zero polynomial has a `(d, v, L)`-form whenever `1 ≤ v` and `v * L ≤ |Supp(d)|`. -/
theorem hasForm_zero [CommSemiring K] {d : Fin N → ℕ} {v L : ℕ} (hv : 1 ≤ v)
    (hL : v * L ≤ (degSupp d).card) :
    HasForm (K := K) d v L 0 := by
  obtain ⟨dj, hsum, hcard, hdisj, _⟩ :=
    exists_disjoint_deg_decomp d hv hL none (fun _ h ↦ by cases h)
  refine ⟨isMultiRPoly_zero d, fun j ↦ if j.val = 0 then 0 else 1, dj, ?_, ?_, hsum, ?_⟩
  · intro j
    dsimp only
    split_ifs
    · exact ⟨isMultiRPoly_zero _, ⟨0, MvPolynomial.isHomogeneous_zero _ _ _⟩⟩
    · exact ⟨isMultiRPoly_one _, ⟨0, by simpa using MvPolynomial.isHomogeneous_C (Fin N) (1 : K)⟩⟩
  · symm
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hv⟩ : Fin v)) (by simp)
  · intro j
    have hsub : degSupp (dj j) \
        (Finset.univ.filter fun k : Fin v ↦ k < j).biUnion (fun k ↦ degSupp (dj k)) =
        degSupp (dj j) := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_biUnion_right]
      intro k hk
      exact hdisj j k (ne_of_gt (Finset.mem_filter.mp hk).2)
    rw [hsub]
    exact hcard j

/-- A polynomial depending on at most one variable `x_a` (with `d a ≥ 1` and homogeneous) has a
`(d, v, L)`-form whenever `1 ≤ v` and `v * L ≤ |Supp(d)|`. -/
theorem hasForm_of_single_var [CommSemiring K] {d : Fin N → ℕ} {v L : ℕ} (hv : 1 ≤ v)
    (hL : v * L ≤ (degSupp d).card) {f : MvPolynomial (Fin N) K}
    (hf_hom : ∃ e, f.IsHomogeneous e) (oa : Option (Fin N))
    (hoa : ∀ a, oa = some a → a ∈ degSupp d)
    (hf_deg : ∀ i, f.degreeOf i ≤ if oa = some i then d i else 0) :
    HasForm d v L f := by
  obtain ⟨dj, hsum, hcard, hdisj, ha0⟩ := exists_disjoint_deg_decomp d hv hL oa hoa
  refine ⟨isMultiRPoly_iff.mpr fun i ↦ ?_, fun j ↦ if j.val = 0 then f else 1, dj, ?_, ?_, hsum,
    ?_⟩
  · refine (hf_deg i).trans ?_
    split_ifs <;> omega
  · intro j
    dsimp only
    split_ifs with hj
    · refine ⟨isMultiRPoly_iff.mpr fun i ↦ (hf_deg i).trans ?_, hf_hom⟩
      split_ifs with hia
      · have hj0 : j = ⟨0, hv⟩ := Fin.ext hj
        rw [hj0, ha0 i hia]
      · exact Nat.zero_le _
    · exact ⟨isMultiRPoly_one _, ⟨0, by simpa using MvPolynomial.isHomogeneous_C (Fin N) (1 : K)⟩⟩
  · symm
    rw [Finset.prod_eq_single (⟨0, hv⟩ : Fin v)]
    · simp
    · intro j _ hne
      have hval : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [hval]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j
    have hsub : degSupp (dj j) \
        (Finset.univ.filter fun k : Fin v ↦ k < j).biUnion (fun k ↦ degSupp (dj k)) =
        degSupp (dj j) := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_biUnion_right]
      intro k hk
      exact hdisj j k (ne_of_gt (Finset.mem_filter.mp hk).2)
    rw [hsub]
    exact hcard j

/-! ### Strictly Homogeneous Pruning and Binarization of Certified Formulas -/

namespace CertifiedFormula

/-- Clean strictly homogeneous predicate: children of `add` all share degree `deg` and children of
`mul` carry degrees summing to `deg` (`exists_uniformHomog` replaces any zero product with
`const 0`). -/
def IsUniformHomog [CommSemiring K] : {d : Fin N → ℕ} → CertifiedFormula K N d → ℕ → Prop
  | _, .input i _ _, deg => (X i : MvPolynomial (Fin N) K).IsHomogeneous deg
  | _, .const a _, deg => (C a : MvPolynomial (Fin N) K).IsHomogeneous deg
  | _, .add _ _ args, deg => ∀ j, IsUniformHomog (args j) deg
  | _, .mul _ _ args _, deg =>
      ∃ ej : Fin _ → ℕ, deg = ∑ j, ej j ∧ ∀ j, IsUniformHomog (args j) (ej j)

/-- Characterization of `IsUniformHomog` on an input leaf. -/
@[simp] theorem isUniformHomog_input [CommSemiring K] {i : Fin N} {d : Fin N → ℕ} {hi : 1 ≤ d i}
    {deg : ℕ} :
    (input (K := K) i d hi).IsUniformHomog deg ↔ (X i : MvPolynomial (Fin N) K).IsHomogeneous deg :=
  Iff.rfl

/-- Characterization of `IsUniformHomog` on a constant leaf. -/
@[simp] theorem isUniformHomog_const [CommSemiring K] {a : K} {d : Fin N → ℕ} {deg : ℕ} :
    (const a d).IsUniformHomog deg ↔ (C a : MvPolynomial (Fin N) K).IsHomogeneous deg :=
  Iff.rfl

/-- Characterization of `IsUniformHomog` on an addition gate. -/
theorem isUniformHomog_add_iff [CommSemiring K] {m : ℕ} {c : Fin m → K} {d : Fin N → ℕ}
    {args : Fin m → CertifiedFormula K N d} {deg : ℕ} :
    (add c d args).IsUniformHomog deg ↔ ∀ j, (args j).IsUniformHomog deg := Iff.rfl

/-- Characterization of `IsUniformHomog` on a multiplication gate. -/
theorem isUniformHomog_mul_iff [CommSemiring K] {m : ℕ} {d : Fin N → ℕ} {dj : Fin m → Fin N → ℕ}
    {args : (j : Fin m) → CertifiedFormula K N (dj j)} {hargs : ∀ i, d i = ∑ j, dj j i}
    {deg : ℕ} :
    (mul d dj args hargs).IsUniformHomog deg ↔
      ∃ ej : Fin m → ℕ, deg = ∑ j, ej j ∧ ∀ j, (args j).IsUniformHomog (ej j) := Iff.rfl

/-- A homogeneous certified formula computes a homogeneous polynomial. -/
theorem IsHomogeneous.exists_isHomogeneous [CommSemiring K] {d : Fin N → ℕ}
    {Φ : CertifiedFormula K N d} (hΦ : Φ.IsHomogeneous) :
    ∃ deg, Φ.polynomial.IsHomogeneous deg := by
  cases Φ with
  | input i _ _ => exact ⟨1, by simpa using MvPolynomial.isHomogeneous_X K i⟩
  | const a _ => exact ⟨0, by simpa using MvPolynomial.isHomogeneous_C (Fin N) a⟩
  | add c d args => exact ((isHomogeneous_add_iff c d args).mp hΦ).1
  | mul d dj args hargs => exact ((isHomogeneous_mul_iff d dj args hargs).mp hΦ).1

/-- A uniformly homogeneous certified formula computes a homogeneous polynomial of its degree. -/
theorem IsUniformHomog.isHomogeneous [CommSemiring K] {d : Fin N → ℕ}
    {Φ : CertifiedFormula K N d} {deg : ℕ} (h : Φ.IsUniformHomog deg) :
    Φ.polynomial.IsHomogeneous deg := by
  induction Φ generalizing deg with
  | input i d hi => simpa using h
  | const a d => simpa using h
  | add c d args ih =>
    rw [polynomial_add]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ (ih j (h j)).C_mul _
  | mul d dj args hargs ih =>
    obtain ⟨ej, rfl, hej⟩ := h
    rw [polynomial_mul]
    exact MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦ ih j (hej j)

/-- Every uniformly homogeneous certified formula is homogeneous. -/
theorem IsUniformHomog.toIsHomogeneous [CommSemiring K] {d : Fin N → ℕ}
    {Φ : CertifiedFormula K N d} {deg : ℕ} (h : Φ.IsUniformHomog deg) :
    Φ.IsHomogeneous := by
  induction Φ generalizing deg with
  | input i d hi => exact isHomogeneous_input i d hi
  | const a d => exact isHomogeneous_const a d
  | add c d args ih =>
    exact (isHomogeneous_add_iff c d args).mpr ⟨⟨deg, h.isHomogeneous⟩, fun j ↦ ih j (h j)⟩
  | mul d dj args hargs ih =>
    obtain ⟨ej, rfl, hej⟩ := h
    exact (isHomogeneous_mul_iff d dj args hargs).mpr
      ⟨⟨∑ j, ej j, IsUniformHomog.isHomogeneous ⟨ej, rfl, hej⟩⟩, fun j ↦ ih j (hej j)⟩

/-- Pruning a homogeneous certified formula over a field produces a uniformly homogeneous certified
formula computing the exact same polynomial with no larger leaf count or product-depth. -/
theorem exists_uniformHomog [Field K] {d : Fin N → ℕ} (Φ : CertifiedFormula K N d)
    (hΦ : Φ.IsHomogeneous) {deg : ℕ} (hdeg : Φ.polynomial.IsHomogeneous deg) :
    ∃ Φ' : CertifiedFormula K N d,
      Φ'.IsUniformHomog deg ∧
      Φ'.polynomial = Φ.polynomial ∧
      Φ'.leafCount ≤ Φ.leafCount ∧
      Φ'.productDepth ≤ Φ.productDepth := by
  classical
  induction Φ generalizing deg with
  | input i d hi => exact ⟨.input i d hi, by simpa using hdeg, rfl, le_rfl, le_rfl⟩
  | const a d => exact ⟨.const a d, by simpa using hdeg, rfl, le_rfl, le_rfl⟩
  | @add m c d args ih =>
    have hΦ' := (isHomogeneous_add_iff c d args).mp hΦ
    set S : Finset (Fin m) := Finset.univ.filter fun j ↦ (args j).polynomial.IsHomogeneous deg
    have hsum_eq :
        ∑ j ∈ S, C (c j) * (args j).polynomial = (CertifiedFormula.add c d args).polynomial := by
      have hcomp := congrArg (MvPolynomial.homogeneousComponent deg) (polynomial_add c d args)
      rw [MvPolynomial.homogeneousComponent_eq_self hdeg, map_sum] at hcomp
      rw [hcomp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.homogeneousComponent_C_mul]
      by_cases hj : (args j).polynomial.IsHomogeneous deg
      · simp only [hj, ↓reduceIte, MvPolynomial.homogeneousComponent_eq_self hj]
      · simp only [hj, ↓reduceIte]
        obtain ⟨ej, hej⟩ := (hΦ'.2 j).exists_isHomogeneous
        have hne : deg ≠ ej := fun h ↦ hj (h ▸ hej)
        have h0 : MvPolynomial.homogeneousComponent deg (args j).polynomial = 0 := by
          rw [MvPolynomial.homogeneousComponent_of_mem hej]
          simp [hne]
        rw [h0, mul_zero]
    by_cases hS : S.Nonempty
    · let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      have hchild : ∀ k : Fin S.card,
          ∃ Ψ : CertifiedFormula K N d,
            Ψ.IsUniformHomog deg ∧
            Ψ.polynomial = (args (eS k).1).polynomial ∧
            Ψ.leafCount ≤ (args (eS k).1).leafCount ∧
            Ψ.productDepth ≤ (args (eS k).1).productDepth := fun k ↦
        ih (eS k).1 (hΦ'.2 (eS k).1) (Finset.mem_filter.mp (eS k).2).2
      choose Ψ hΨu hΨp hΨl hΨd using hchild
      refine ⟨.add (fun k ↦ c (eS k).1) d Ψ, hΨu, ?_, ?_, ?_⟩
      · rw [polynomial_add, ← hsum_eq, ← Finset.sum_coe_sort S, ← eS.sum_comp]
        exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (hΨp k)
      · have hScard : 1 ≤ S.card := Finset.card_pos.mpr hS
        have hm1 : 1 ≤ m := by
          obtain ⟨x, _⟩ := hS
          exact Fin.pos x
        rw [leafCount_add_of_pos hScard, leafCount_add_of_pos hm1]
        calc
          ∑ k : Fin S.card, (Ψ k).leafCount
              ≤ ∑ k : Fin S.card, (args (eS k).1).leafCount :=
                Finset.sum_le_sum fun k _ ↦ hΨl k
          _ = ∑ j ∈ S, (args j).leafCount := by
                rw [← Finset.sum_coe_sort S, ← eS.sum_comp]
          _ ≤ ∑ j : Fin m, (args j).leafCount :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      · rw [productDepth_add, productDepth_add]
        exact Finset.sup_le fun k _ ↦
          (hΨd k).trans (Finset.le_sup (f := fun j ↦ (args j).productDepth)
            (Finset.mem_univ (eS k).1))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [hS, Finset.sum_empty] at hsum_eq
      refine ⟨.const 0 d, by simpa using MvPolynomial.isHomogeneous_zero (Fin N) K deg,
        by simp [← hsum_eq], by rw [leafCount_const]; exact one_le_leafCount _, by simp⟩
  | @mul m d dj args hargs ih =>
    have hΦ' := (isHomogeneous_mul_iff d dj args hargs).mp hΦ
    by_cases h0 : (CertifiedFormula.mul d dj args hargs).polynomial = 0
    · refine ⟨.const 0 d, by simpa using MvPolynomial.isHomogeneous_zero (Fin N) K deg,
        by simp [h0], by rw [leafCount_const]; exact one_le_leafCount _, by simp⟩
    · choose ej hej using fun j ↦ (hΦ'.2 j).exists_isHomogeneous
      have hprod_hom :
          (CertifiedFormula.mul d dj args hargs).polynomial.IsHomogeneous (∑ j, ej j) := by
        rw [polynomial_mul]
        exact MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦ hej j
      have hdeg_eq : deg = ∑ j, ej j := hdeg.inj_right hprod_hom h0
      choose Ψ hΨu hΨp hΨl hΨd using fun j ↦ ih j (hΦ'.2 j) (hej j)
      refine ⟨.mul d dj Ψ hargs, ⟨ej, hdeg_eq, hΨu⟩, ?_, ?_, ?_⟩
      · rw [polynomial_mul, polynomial_mul]
        exact Finset.prod_congr rfl fun j _ ↦ hΨp j
      · cases m with
        | zero => simp
        | succ m' =>
          rw [leafCount_mul_succ, leafCount_mul_succ]
          exact Finset.sum_le_sum fun j _ ↦ hΨl j
      · rw [productDepth_mul, productDepth_mul]
        exact Nat.add_le_add_right
          (Finset.sup_le fun j _ ↦ (hΨd j).trans
            (Finset.le_sup (f := fun k ↦ (args k).productDepth) (Finset.mem_univ j))) 1

/-- Every internal gate of a certified formula has fan-in at most `2`. -/
def FanInAtMostTwo : {d : Fin N → ℕ} → CertifiedFormula K N d → Prop
  | _, .input _ _ _ => True
  | _, .const _ _ => True
  | _, @CertifiedFormula.add _ _ m _ _ args => m ≤ 2 ∧ ∀ j, FanInAtMostTwo (args j)
  | _, @CertifiedFormula.mul _ _ m _ _ args _ => m ≤ 2 ∧ ∀ j, FanInAtMostTwo (args j)

/-- Characterization of `FanInAtMostTwo` on an addition gate. -/
theorem fanInAtMostTwo_add_iff {m : ℕ} {c : Fin m → K} {d : Fin N → ℕ}
    {args : Fin m → CertifiedFormula K N d} :
    (add c d args).FanInAtMostTwo ↔ m ≤ 2 ∧ ∀ j, (args j).FanInAtMostTwo := Iff.rfl

/-- Characterization of `FanInAtMostTwo` on a multiplication gate. -/
theorem fanInAtMostTwo_mul_iff {m : ℕ} {d : Fin N → ℕ} {dj : Fin m → Fin N → ℕ}
    {args : (j : Fin m) → CertifiedFormula K N (dj j)} {hargs : ∀ i, d i = ∑ j, dj j i} :
    (mul d dj args hargs).FanInAtMostTwo ↔ m ≤ 2 ∧ ∀ j, (args j).FanInAtMostTwo := Iff.rfl

/-- Helper: binarize a non-empty list of uniformly homogeneous certified formulas under addition. -/
private theorem exists_binarize_add [CommSemiring K] {d : Fin N → ℕ} {deg : ℕ} :
    ∀ {m : ℕ} (c : Fin (m + 1) → K) (args : Fin (m + 1) → CertifiedFormula K N d),
      (∀ j, (args j).FanInAtMostTwo) →
      (∀ j, (args j).IsUniformHomog deg) →
      ∃ Ψ : CertifiedFormula K N d,
        Ψ.FanInAtMostTwo ∧
        Ψ.IsUniformHomog deg ∧
        Ψ.polynomial = ∑ j, C (c j) * (args j).polynomial ∧
        Ψ.leafCount = ∑ j, (args j).leafCount
  | 0, c, args, hfan, hhom => by
    refine ⟨.add c d args, ⟨by omega, hfan⟩, hhom, by simp, by simp⟩
  | 1, c, args, hfan, hhom => by
    refine ⟨.add c d args, ⟨by omega, hfan⟩, hhom, by simp, by simp⟩
  | m + 2, c, args, hfan, hhom => by
    obtain ⟨Ψtail, htfan, hthom, htpoly, htleaf⟩ :=
      exists_binarize_add (fun j : Fin (m + 2) ↦ c j.succ) (fun j ↦ args j.succ)
        (fun j ↦ hfan j.succ) (fun j ↦ hhom j.succ)
    refine ⟨.add ![c 0, 1] d ![args 0, Ψtail],
      ⟨by omega, Fin.forall_fin_two.mpr ⟨hfan 0, htfan⟩⟩,
      Fin.forall_fin_two.mpr ⟨hhom 0, hthom⟩, ?_, ?_⟩
    · simp only [polynomial_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_one, one_mul, htpoly]
      exact (Fin.sum_univ_succ fun j : Fin (m + 3) ↦ C (c j) * (args j).polynomial).symm
    · rw [leafCount_add_succ, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, htleaf]
      exact (Fin.sum_univ_succ fun j : Fin (m + 3) ↦ (args j).leafCount).symm

/-- Helper: binarize a non-empty list of uniformly homogeneous certified formulas under
multiplication. -/
private theorem exists_binarize_mul [CommSemiring K] :
    ∀ {m : ℕ} {d : Fin N → ℕ} {dj : Fin (m + 1) → Fin N → ℕ}
      (args : (j : Fin (m + 1)) → CertifiedFormula K N (dj j)),
      (∀ i, d i = ∑ j, dj j i) → ∀ {ej : Fin (m + 1) → ℕ},
      (∀ j, (args j).FanInAtMostTwo) →
      (∀ j, (args j).IsUniformHomog (ej j)) →
      ∃ Ψ : CertifiedFormula K N d,
        Ψ.FanInAtMostTwo ∧
        Ψ.IsUniformHomog (∑ j, ej j) ∧
        Ψ.polynomial = ∏ j, (args j).polynomial ∧
        Ψ.leafCount = ∑ j, (args j).leafCount
  | 0, d, dj, args, hargs, ej, hfan, hhom => by
    refine ⟨.mul d dj args hargs, ⟨by omega, hfan⟩, ⟨ej, rfl, hhom⟩, by simp, by simp⟩
  | 1, d, dj, args, hargs, ej, hfan, hhom => by
    refine ⟨.mul d dj args hargs, ⟨by omega, hfan⟩, ⟨ej, rfl, hhom⟩, by simp, by simp⟩
  | m + 2, d, dj, args, hargs, ej, hfan, hhom => by
    let dtail : Fin N → ℕ := fun i ↦ ∑ j : Fin (m + 2), dj j.succ i
    obtain ⟨Ψtail, htfan, hthom, htpoly, htleaf⟩ :=
      exists_binarize_mul (d := dtail) (dj := fun j ↦ dj j.succ) (fun j ↦ args j.succ)
        (fun _ ↦ rfl) (ej := fun j ↦ ej j.succ) (fun j ↦ hfan j.succ) (fun j ↦ hhom j.succ)
    let dj2 : Fin 2 → Fin N → ℕ := ![dj 0, dtail]
    let args2 : (j : Fin 2) → CertifiedFormula K N (dj2 j) :=
      Fin.cases (args 0) (Fin.cases Ψtail fun i ↦ i.elim0)
    have hsum2 : ∀ i, d i = ∑ j : Fin 2, dj2 j i := fun i ↦ by
      rw [hargs i, Fin.sum_univ_succ, Fin.sum_univ_two]
      rfl
    refine ⟨.mul d dj2 args2 hsum2, ⟨by omega, ?_⟩, ⟨![ej 0, ∑ j : Fin (m + 2), ej j.succ], ?_, ?_⟩,
      ?_, ?_⟩
    · intro j; fin_cases j
      · exact hfan 0
      · exact htfan
    · rw [Fin.sum_univ_succ, Fin.sum_univ_two]; rfl
    · intro j; fin_cases j
      · exact hhom 0
      · exact hthom
    · rw [polynomial_mul, Fin.prod_univ_two]
      change (args 0).polynomial * Ψtail.polynomial = ∏ j, (args j).polynomial
      rw [htpoly]
      exact (Fin.prod_univ_succ fun j : Fin (m + 3) ↦ (args j).polynomial).symm
    · rw [leafCount_mul_succ, Fin.sum_univ_two]
      change (args 0).leafCount + Ψtail.leafCount = ∑ j, (args j).leafCount
      rw [htleaf]
      exact (Fin.sum_univ_succ fun j : Fin (m + 3) ↦ (args j).leafCount).symm

/-- Any uniformly homogeneous certified formula can be binarized (fan-in at most `2` at every gate)
without changing its polynomial, degree label, uniform homogeneity, or leaf count. -/
theorem exists_binarize [CommSemiring K] {d : Fin N → ℕ} {deg : ℕ}
    (Φ : CertifiedFormula K N d) (hΦ : Φ.IsUniformHomog deg) :
    ∃ Ψ : CertifiedFormula K N d,
      Ψ.FanInAtMostTwo ∧
      Ψ.IsUniformHomog deg ∧
      Ψ.polynomial = Φ.polynomial ∧
      Ψ.leafCount = Φ.leafCount := by
  induction Φ generalizing deg with
  | input i d hi => exact ⟨.input i d hi, trivial, hΦ, rfl, rfl⟩
  | const a d => exact ⟨.const a d, trivial, hΦ, rfl, rfl⟩
  | @add m c d args ih =>
    cases m with
    | zero => exact ⟨.add c d args, ⟨by omega, fun j ↦ j.elim0⟩, hΦ, rfl, rfl⟩
    | succ m =>
      choose Ψ hfan hhom hpoly hleaf using fun j ↦ ih j (hΦ j)
      obtain ⟨Ψ', hfan', hhom', hpoly', hleaf'⟩ := exists_binarize_add c Ψ hfan hhom
      refine ⟨Ψ', hfan', hhom', ?_, ?_⟩
      · rw [hpoly', polynomial_add]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hpoly j)
      · rw [hleaf', leafCount_add_succ]
        exact Finset.sum_congr rfl fun j _ ↦ hleaf j
  | @mul m d dj args hargs ih =>
    obtain ⟨ej, rfl, hej⟩ := hΦ
    cases m with
    | zero => exact ⟨.mul d dj args hargs, ⟨by omega, fun j ↦ j.elim0⟩,
        ⟨ej, rfl, hej⟩, rfl, rfl⟩
    | succ m =>
      choose Ψ hfan hhom hpoly hleaf using fun j ↦ ih j (hej j)
      obtain ⟨Ψ', hfan', hhom', hpoly', hleaf'⟩ :=
        exists_binarize_mul Ψ hargs hfan hhom
      refine ⟨Ψ', hfan', hhom', ?_, ?_⟩
      · rw [hpoly', polynomial_mul]
        exact Finset.prod_congr rfl fun j _ ↦ hpoly j
      · rw [hleaf', leafCount_mul_succ]
        exact Finset.sum_congr rfl fun j _ ↦ hleaf j

/-! ### Proposition 4.3: Node Extraction in Certified Formulas -/

/-- A path from the root to a node `α` inside a certified formula `Φ`. -/
inductive NodePath : {d : Fin N → ℕ} → CertifiedFormula K N d → Type _ where
  /-- The root node itself. -/
  | here {d : Fin N → ℕ} {Φ : CertifiedFormula K N d} : NodePath Φ
  /-- Descend into the `k`-th child of an addition gate. -/
  | addChild {m : ℕ} {c : Fin m → K} {d : Fin N → ℕ} {args : Fin m → CertifiedFormula K N d}
      (k : Fin m) (p : NodePath (args k)) : NodePath (.add c d args)
  /-- Descend into the `k`-th child of a multiplication gate. -/
  | mulChild {m : ℕ} {d : Fin N → ℕ} {dj : Fin m → Fin N → ℕ}
      {args : (j : Fin m) → CertifiedFormula K N (dj j)} {hargs : ∀ i, d i = ∑ j, dj j i}
      (k : Fin m) (p : NodePath (args k)) : NodePath (.mul d dj args hargs)

/-- The degree label `d_α` at the node targeted by `p`. -/
@[expose] def NodePath.subLabel {d : Fin N → ℕ} {Φ : CertifiedFormula K N d} :
    NodePath Φ → (Fin N → ℕ)
  | .here => d
  | .addChild _ p => p.subLabel
  | .mulChild _ p => p.subLabel

/-- The sub-formula `Φ_α` rooted at the node targeted by `p`. -/
@[expose] def NodePath.subFormula {d : Fin N → ℕ} {Φ : CertifiedFormula K N d} :
    (p : NodePath Φ) → CertifiedFormula K N p.subLabel
  | .here => Φ
  | .addChild _ p => p.subFormula
  | .mulChild _ p => p.subFormula

/-- Degree label at the root path `.here`. -/
theorem NodePath.subLabel_here {d : Fin N → ℕ} {Φ : CertifiedFormula K N d} :
    (NodePath.here (Φ := Φ)).subLabel = d := rfl

/-- Degree label at a child path of an addition gate. -/
theorem NodePath.subLabel_addChild {m : ℕ} {c : Fin m → K} {d : Fin N → ℕ}
    {args : Fin m → CertifiedFormula K N d} (k : Fin m) (p : NodePath (args k)) :
    (NodePath.addChild (c := c) k p).subLabel = p.subLabel := rfl

/-- Degree label at a child path of a multiplication gate. -/
theorem NodePath.subLabel_mulChild {m : ℕ} {d : Fin N → ℕ} {dj : Fin m → Fin N → ℕ}
    {args : (j : Fin m) → CertifiedFormula K N (dj j)} {hargs : ∀ i, d i = ∑ j, dj j i}
    (k : Fin m) (p : NodePath (args k)) :
    (NodePath.mulChild (hargs := hargs) k p).subLabel = p.subLabel := rfl

/-- Sub-formula at the root path `.here`. -/
theorem NodePath.subFormula_here {d : Fin N → ℕ} {Φ : CertifiedFormula K N d} :
    (NodePath.here (Φ := Φ)).subFormula = Φ := rfl

/-- Sub-formula at a child path of an addition gate. -/
theorem NodePath.subFormula_addChild {m : ℕ} {c : Fin m → K} {d : Fin N → ℕ}
    {args : Fin m → CertifiedFormula K N d} (k : Fin m) (p : NodePath (args k)) :
    (NodePath.addChild (c := c) k p).subFormula = p.subFormula := rfl

/-- Sub-formula at a child path of a multiplication gate. -/
theorem NodePath.subFormula_mulChild {m : ℕ} {d : Fin N → ℕ} {dj : Fin m → Fin N → ℕ}
    {args : (j : Fin m) → CertifiedFormula K N (dj j)} {hargs : ∀ i, d i = ∑ j, dj j i}
    (k : Fin m) (p : NodePath (args k)) :
    (NodePath.mulChild (hargs := hargs) k p).subFormula = p.subFormula := rfl

/-- Every node's degree label is componentwise at most the root's degree label. -/
theorem NodePath.subLabel_le {d : Fin N → ℕ} {Φ : CertifiedFormula K N d} (p : NodePath Φ)
    (i : Fin N) : p.subLabel i ≤ d i := by
  induction p with
  | here => exact le_rfl
  | addChild k _ ih => exact ih
  | @mulChild m d dj args hargs k _ ih =>
    rw [hargs i]
    exact ih.trans (Finset.single_le_sum (f := fun j ↦ dj j i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k))

/-- Every node's sub-formula has degree at most the root's degree when uniformly homogeneous. -/
theorem NodePath.exists_subDeg [CommSemiring K] {d : Fin N → ℕ} {Φ : CertifiedFormula K N d}
    {deg : ℕ} (hΦ : Φ.IsUniformHomog deg) (p : NodePath Φ) :
    ∃ degα, degα ≤ deg ∧ p.subFormula.IsUniformHomog degα := by
  induction p generalizing deg with
  | here => exact ⟨deg, le_rfl, hΦ⟩
  | addChild k _ ih => exact ih (hΦ k)
  | mulChild k _ ih =>
    obtain ⟨ej, rfl, hej⟩ := hΦ
    obtain ⟨degα, hle, hhom⟩ := ih (hej k)
    exact ⟨degα, hle.trans (Finset.single_le_sum (f := ej) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)), hhom⟩

/-- **Proposition 4.3**: for any node `α` (path `p`) in a certified multi-`d`-ic formula `Φ`,
there exist a certified multi-`(d - d_α)`-ic formula `Ψ` and an optional certified multi-`d`-ic
formula `Λ` (where `none` denotes `0` with `0` leaves) such that:
1. `Φ.polynomial = Ψ.polynomial * Φ_α.polynomial + Λ.polynomial`,
2. `Φ_α.leafCount + Λ.leafCount ≤ Φ.leafCount`,
3. if `Φ` is uniformly homogeneous of degree `deg`, then `Ψ` is uniformly homogeneous (of degree
   `deg - deg_α`) and `Λ` (if `some`) is uniformly homogeneous of degree `deg`,
4. `Ψ.productDepth ≤ Φ.productDepth` and `Λ.productDepth ≤ Φ.productDepth`. -/
theorem extractNode [CommSemiring K] {d : Fin N → ℕ} {Φ : CertifiedFormula K N d}
    (p : NodePath Φ) :
    ∃ (Ψ : CertifiedFormula K N fun i ↦ d i - p.subLabel i)
      (Λ : Option (CertifiedFormula K N d)),
      Φ.polynomial = Ψ.polynomial * p.subFormula.polynomial +
        Λ.elim 0 CertifiedFormula.polynomial ∧
      p.subFormula.leafCount + Λ.elim 0 CertifiedFormula.leafCount ≤ Φ.leafCount ∧
      Ψ.productDepth ≤ Φ.productDepth ∧
      (∀ L, Λ = some L → L.productDepth ≤ Φ.productDepth) ∧
      (∀ deg, Φ.IsUniformHomog deg →
        (∃ e, Ψ.IsUniformHomog e) ∧ (∀ L, Λ = some L → L.IsUniformHomog deg)) := by
  classical
  induction p with
  | @here d Φ =>
    refine ⟨.const 1 (fun i ↦ d i - d i), none, ?_, ?_, ?_, (fun _ h ↦ by cases h),
      fun deg _ ↦ ⟨⟨0, isUniformHomog_const.mpr (isHomogeneous_C (Fin N) (1 : K))⟩,
        fun _ h ↦ by cases h⟩⟩
    · dsimp only [NodePath.subLabel, NodePath.subFormula]
      simp
    · dsimp only [NodePath.subLabel, NodePath.subFormula]
      simp
    · dsimp only [NodePath.subLabel]
      simp
  | @addChild m c d args k p ih =>
    obtain ⟨Ψ, Λ, hpoly, hleaf, hpdΨ, hpdΛ, hhom⟩ := ih
    let Ψ' : CertifiedFormula K N (fun i ↦ d i - p.subLabel i) :=
      .add ![c k] (fun i ↦ d i - p.subLabel i) ![Ψ]
    let S : Finset (Fin m) := Finset.univ.erase k
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hm1 : 1 ≤ m := Fin.pos k
    have hleaf_root : (CertifiedFormula.add c d args).leafCount = ∑ j : Fin m, (args j).leafCount :=
      leafCount_add_of_pos hm1 c d args
    have hsplit_sum : ∀ f : Fin m → MvPolynomial (Fin N) K,
        ∑ j : Fin m, f j = f k + ∑ j ∈ S, f j := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
    have hsplit_nat : ∀ f : Fin m → ℕ, ∑ j : Fin m, f j = f k + ∑ j ∈ S, f j := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
    have hΨ'pd : Ψ'.productDepth ≤ (CertifiedFormula.add c d args).productDepth := by
      have h1 : Ψ'.productDepth = Ψ.productDepth := by simp [Ψ']
      rw [h1, productDepth_add]
      exact hpdΨ.trans (Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ k))
    have hΨ'poly : Ψ'.polynomial = C (c k) * Ψ.polynomial := by simp [Ψ']
    cases Λ with
    | none =>
      by_cases hS : S.card = 0
      · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS
        refine ⟨Ψ', none, ?_, ?_, hΨ'pd, (fun _ h ↦ by cases h), fun deg hdeg ↦ ?_⟩
        · dsimp only [NodePath.subLabel, NodePath.subFormula]
          simp only [polynomial_add, Option.elim_none, add_zero]
          rw [hsplit_sum, hSempty, Finset.sum_empty, add_zero, hΨ'poly]
          have hp : (args k).polynomial = Ψ.polynomial * p.subFormula.polynomial := by
            simpa using hpoly
          rw [hp]; ring
        · dsimp only [NodePath.subLabel, NodePath.subFormula]
          simp only [Option.elim_none, add_zero]
          rw [hleaf_root, hsplit_nat, hSempty, Finset.sum_empty, add_zero]
          simpa using hleaf
        · obtain ⟨⟨e, he⟩, _⟩ := hhom deg (hdeg k)
          exact ⟨⟨e, fun j ↦ by fin_cases j; exact he⟩, fun _ h ↦ by cases h⟩
      · let Λ' : CertifiedFormula K N d :=
          .add (fun t : Fin S.card ↦ c (eS t).1) d (fun t ↦ args (eS t).1)
        have hΛ'leaf : Λ'.leafCount = ∑ j ∈ S, (args j).leafCount := by
          rw [leafCount_add_of_pos (Nat.pos_of_ne_zero hS), ← Finset.sum_coe_sort S,
            ← eS.sum_comp]
        refine ⟨Ψ', some Λ', ?_, ?_, hΨ'pd, fun L hL ↦ ?_, fun deg hdeg ↦ ?_⟩
        · dsimp only [NodePath.subLabel, NodePath.subFormula]
          simp only [polynomial_add, Option.elim_some, Λ']
          rw [hsplit_sum, hΨ'poly]
          have hp : (args k).polynomial = Ψ.polynomial * p.subFormula.polynomial := by
            simpa using hpoly
          have hSib : ∑ j ∈ S, C (c j) * (args j).polynomial =
              ∑ t : Fin S.card, C (c (eS t).1) * (args (eS t).1).polynomial := by
            rw [← Finset.sum_coe_sort S, ← eS.sum_comp]
          rw [hp, hSib]; ring
        · dsimp only [NodePath.subLabel, NodePath.subFormula]
          simp only [Option.elim_some]
          rw [hleaf_root, hsplit_nat, hΛ'leaf]
          have hl : p.subFormula.leafCount ≤ (args k).leafCount := by simpa using hleaf
          omega
        · injection hL with hL'; subst hL'
          rw [productDepth_add, productDepth_add]
          exact Finset.sup_le fun t _ ↦
            Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ (eS t).1)
        · obtain ⟨⟨e, he⟩, _⟩ := hhom deg (hdeg k)
          refine ⟨⟨e, fun j ↦ by fin_cases j; exact he⟩, fun L hL ↦ ?_⟩
          injection hL with hL'; subst hL'
          exact fun t ↦ hdeg (eS t).1
    | some L0 =>
      let Λ' : CertifiedFormula K N d :=
        .add (Fin.cases (c k) fun t : Fin S.card ↦ c (eS t).1) d
          (Fin.cases L0 fun t : Fin S.card ↦ args (eS t).1)
      have hΛ'leaf : Λ'.leafCount = L0.leafCount + ∑ j ∈ S, (args j).leafCount := by
        simp only [Λ', leafCount_add_succ, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
        congr 1
        rw [← Finset.sum_coe_sort S, ← eS.sum_comp]
      refine ⟨Ψ', some Λ', ?_, ?_, hΨ'pd, fun L hL ↦ ?_, fun deg hdeg ↦ ?_⟩
      · dsimp only [NodePath.subLabel, NodePath.subFormula]
        simp only [polynomial_add, Option.elim_some, Λ', Fin.sum_univ_succ, Fin.cases_zero,
          Fin.cases_succ]
        rw [hsplit_sum, hΨ'poly]
        have hp : (args k).polynomial = Ψ.polynomial * p.subFormula.polynomial + L0.polynomial := by
          simpa using hpoly
        have hSib : ∑ j ∈ S, C (c j) * (args j).polynomial =
            ∑ t : Fin S.card, C (c (eS t).1) * (args (eS t).1).polynomial := by
          rw [← Finset.sum_coe_sort S, ← eS.sum_comp]
        rw [hp, hSib]; ring
      · dsimp only [NodePath.subLabel, NodePath.subFormula]
        simp only [Option.elim_some]
        rw [hleaf_root, hsplit_nat, hΛ'leaf]
        have hl : p.subFormula.leafCount + L0.leafCount ≤ (args k).leafCount := by
          simpa using hleaf
        omega
      · injection hL with hL'; subst hL'
        rw [productDepth_add, productDepth_add]
        refine Finset.sup_le fun t _ ↦ ?_
        refine Fin.cases ?_ (fun s ↦ ?_) t
        · exact (hpdΛ L0 rfl).trans
            (Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ k))
        · exact Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ (eS s).1)
      · obtain ⟨⟨e, he⟩, hL0⟩ := hhom deg (hdeg k)
        refine ⟨⟨e, fun j ↦ by fin_cases j; exact he⟩, fun L hL ↦ ?_⟩
        injection hL with hL'; subst hL'
        intro t
        exact Fin.cases (hL0 L0 rfl) (fun s ↦ hdeg (eS s).1) t
  | @mulChild m d dj args hargs k p ih =>
    obtain ⟨Ψ, Λ, hpoly, hleaf, hpdΨ, hpdΛ, hhom⟩ := ih
    let S : Finset (Fin m) := Finset.univ.erase k
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hm1 : 1 ≤ m := Fin.pos k
    have hleaf_root : (CertifiedFormula.mul d dj args hargs).leafCount =
        ∑ j : Fin m, (args j).leafCount := leafCount_mul_of_pos hm1 d dj args hargs
    have hsplit_prod : ∀ f : Fin m → MvPolynomial (Fin N) K,
        ∏ j : Fin m, f j = f k * ∏ j ∈ S, f j := fun f ↦
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k)).symm
    have hsplit_nat : ∀ f : Fin m → ℕ, ∑ j : Fin m, f j = f k + ∑ j ∈ S, f j := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
    let djΨ : Fin (S.card + 1) → Fin N → ℕ :=
      Fin.cases (fun i ↦ dj k i - p.subLabel i) (fun t ↦ dj (eS t).1)
    have hsumΨ : ∀ i, d i - p.subLabel i = ∑ t : Fin (S.card + 1), djΨ t i := fun i ↦ by
      rw [Fin.sum_univ_succ]
      simp only [djΨ, Fin.cases_zero, Fin.cases_succ]
      have hSib : ∑ t : Fin S.card, dj (eS t).1 i = ∑ j ∈ S, dj j i := by
        rw [← Finset.sum_coe_sort S, ← eS.sum_comp]
      rw [hSib, hargs i, hsplit_nat]
      have hle : p.subLabel i ≤ dj k i := p.subLabel_le i
      omega
    let argsΨ : (t : Fin (S.card + 1)) → CertifiedFormula K N (djΨ t) :=
      Fin.cases Ψ (fun t ↦ args (eS t).1)
    let Ψ' : CertifiedFormula K N (fun i ↦ d i - p.subLabel i) :=
      .mul (fun i ↦ d i - p.subLabel i) djΨ argsΨ hsumΨ
    have hΨ'poly : Ψ'.polynomial = Ψ.polynomial * ∏ j ∈ S, (args j).polynomial := by
      rw [polynomial_mul, Fin.prod_univ_succ]
      change Ψ.polynomial * ∏ t : Fin S.card, (args (eS t).1).polynomial = _
      congr 1
      rw [← Finset.prod_coe_sort S, ← eS.prod_comp]
    have hΨ'pd : Ψ'.productDepth ≤ (CertifiedFormula.mul d dj args hargs).productDepth := by
      rw [productDepth_mul, productDepth_mul]
      refine Nat.add_le_add_right (Finset.sup_le fun t _ ↦ ?_) 1
      refine Fin.cases ?_ (fun s ↦ ?_) t
      · exact hpdΨ.trans
          (Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ k))
      · exact Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ (eS s).1)
    cases Λ with
    | none =>
      refine ⟨Ψ', none, ?_, ?_, hΨ'pd, (fun _ h ↦ by cases h), fun deg hdeg ↦ ?_⟩
      · dsimp only [NodePath.subLabel, NodePath.subFormula]
        simp only [polynomial_mul, Option.elim_none, add_zero]
        rw [hsplit_prod, hΨ'poly]
        have hp : (args k).polynomial = Ψ.polynomial * p.subFormula.polynomial := by
          simpa using hpoly
        rw [hp]; ring
      · dsimp only [NodePath.subLabel, NodePath.subFormula]
        simp only [Option.elim_none, add_zero]
        rw [hleaf_root, hsplit_nat]
        have hl : p.subFormula.leafCount ≤ (args k).leafCount := by simpa using hleaf
        omega
      · obtain ⟨ej, rfl, hej⟩ := hdeg
        obtain ⟨⟨e, he⟩, _⟩ := hhom (ej k) (hej k)
        refine ⟨⟨e + ∑ t : Fin S.card, ej (eS t).1,
          ⟨Fin.cases e (fun t ↦ ej (eS t).1), ?_, fun t ↦ ?_⟩⟩, fun _ h ↦ by cases h⟩
        · rw [Fin.sum_univ_succ]; simp
        · exact Fin.cases he (fun s ↦ hej (eS s).1) t
    | some L0 =>
      let djΛ : Fin (S.card + 1) → Fin N → ℕ :=
        Fin.cases (dj k) (fun t ↦ dj (eS t).1)
      have hsumΛ : ∀ i, d i = ∑ t : Fin (S.card + 1), djΛ t i := fun i ↦ by
        rw [Fin.sum_univ_succ]
        simp only [djΛ, Fin.cases_zero, Fin.cases_succ]
        have hSib : ∑ t : Fin S.card, dj (eS t).1 i = ∑ j ∈ S, dj j i := by
          rw [← Finset.sum_coe_sort S, ← eS.sum_comp]
        rw [hSib, hargs i, hsplit_nat]
      let argsΛ : (t : Fin (S.card + 1)) → CertifiedFormula K N (djΛ t) :=
        Fin.cases L0 (fun t ↦ args (eS t).1)
      let Λ' : CertifiedFormula K N d := .mul d djΛ argsΛ hsumΛ
      have hΛ'poly : Λ'.polynomial = L0.polynomial * ∏ j ∈ S, (args j).polynomial := by
        rw [polynomial_mul, Fin.prod_univ_succ]
        change L0.polynomial * ∏ t : Fin S.card, (args (eS t).1).polynomial = _
        congr 1
        rw [← Finset.prod_coe_sort S, ← eS.prod_comp]
      have hΛ'leaf : Λ'.leafCount = L0.leafCount + ∑ j ∈ S, (args j).leafCount := by
        rw [leafCount_mul_succ, Fin.sum_univ_succ]
        change L0.leafCount + ∑ t : Fin S.card, (args (eS t).1).leafCount = _
        congr 1
        rw [← Finset.sum_coe_sort S, ← eS.sum_comp]
      refine ⟨Ψ', some Λ', ?_, ?_, hΨ'pd, fun L hL ↦ ?_, fun deg hdeg ↦ ?_⟩
      · dsimp only [NodePath.subLabel, NodePath.subFormula]
        simp only [polynomial_mul, Option.elim_some]
        rw [hsplit_prod, hΨ'poly, hΛ'poly]
        have hp : (args k).polynomial = Ψ.polynomial * p.subFormula.polynomial + L0.polynomial := by
          simpa using hpoly
        rw [hp]; ring
      · dsimp only [NodePath.subLabel, NodePath.subFormula]
        simp only [Option.elim_some]
        rw [hleaf_root, hsplit_nat, hΛ'leaf]
        have hl : p.subFormula.leafCount + L0.leafCount ≤ (args k).leafCount := by
          simpa using hleaf
        omega
      · injection hL with hL'; subst hL'
        rw [productDepth_mul, productDepth_mul]
        refine Nat.add_le_add_right (Finset.sup_le fun t _ ↦ ?_) 1
        refine Fin.cases ?_ (fun s ↦ ?_) t
        · exact (hpdΛ L0 rfl).trans
            (Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ k))
        · exact Finset.le_sup (f := fun j ↦ (args j).productDepth) (Finset.mem_univ (eS s).1)
      · obtain ⟨ej, rfl, hej⟩ := hdeg
        obtain ⟨⟨e, he⟩, hL0⟩ := hhom (ej k) (hej k)
        refine ⟨⟨e + ∑ t : Fin S.card, ej (eS t).1,
          ⟨Fin.cases e (fun t ↦ ej (eS t).1), by rw [Fin.sum_univ_succ]; simp,
            fun t ↦ Fin.cases he (fun s ↦ hej (eS s).1) t⟩⟩, fun L hL ↦ ?_⟩
        injection hL with hL'; subst hL'
        refine ⟨Fin.cases (ej k) (fun t ↦ ej (eS t).1), ?_,
          fun t ↦ Fin.cases (hL0 L0 rfl) (fun s ↦ hej (eS s).1) t⟩
        rw [Fin.sum_univ_succ, Fin.cases_zero]
        simp only [Fin.cases_succ]
        have hSib : ∑ t : Fin S.card, ej (eS t).1 = ∑ j ∈ S, ej j := by
          rw [← Finset.sum_coe_sort S, ← eS.sum_comp]
        rw [hSib, hsplit_nat]

end CertifiedFormula

end Papers.toc_v014a016
