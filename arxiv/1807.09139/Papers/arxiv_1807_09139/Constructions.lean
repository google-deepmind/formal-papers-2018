module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Valyuzhenich, Konstantin Vorob'ev,
   "Minimum supports of functions on the Hamming graphs with spectral constraints",
   arXiv:1807.09139v3, https://arxiv.org/abs/1807.09139, DOI:
   https://doi.org/10.1016/j.disc.2019.01.015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.HammingSpectrum

/-!
# Constructions of Minimum-Support Eigenfunctions on Hamming Graphs

Formalizes Section 3 of *Minimum supports of functions on the Hamming graphs with spectral
constraints* (`arXiv:1807.09139v3`), defining the elementary eigenfunction families $A_1, A_2, A_3,
A_4$, iterated tensor products, the function classes $F_1(n, q, i, j)$ and $F_2(n, q, i, j)$,
spectral membership and exact support cardinality (`constructions_of_eigenfunctions`), and the
slice/tensor closure lemmas used in the inductive characterizations.

## Main declarations

- `Papers.arxiv_1807_09139.elemA1`, `Papers.arxiv_1807_09139.setA1`
- `Papers.arxiv_1807_09139.elemA2`, `Papers.arxiv_1807_09139.setA2`
- `Papers.arxiv_1807_09139.elemA3`, `Papers.arxiv_1807_09139.setA3`
- `Papers.arxiv_1807_09139.elemA4`, `Papers.arxiv_1807_09139.setA4`
- `Papers.arxiv_1807_09139.eigenvectors_of_product`,
  `Papers.arxiv_1807_09139.product_of_functions`
- `Papers.arxiv_1807_09139.funcClassF1`, `Papers.arxiv_1807_09139.funcClassF2`
- `Papers.arxiv_1807_09139.constructions_of_eigenfunctions_one`
- `Papers.arxiv_1807_09139.constructions_of_eigenfunctions_two`
- `Papers.arxiv_1807_09139.constructions_of_eigenfunctions`

## Source correspondence

- Section 3 (`MSV2.tex`, lines 94–188):
  - `a_1(k, m)`, `A_1`: `elemA1`, `setA1`.
  - `a_2(k, m)`, `A_2`: `elemA2`, `setA2`.
  - `A_3`: `elemA3`, `setA3`.
  - `a_4(m)`, `A_4`: `elemA4`, `setA4`.
  - Lemma 1 (lines 157–160): `eigenvectors_of_product`
    (from `SimpleGraph.boxProdTensorFun_mem_eigenspace`).
  - Corollary 1 (lines 163–166): `product_of_functions`
    (from `SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace`).
  - `F_1(n, q, i, j)`, `F_2(n, q, i, j)` (lines 171, 173): `funcClassF1`, `funcClassF2`.
  - Lemma 2 (lines 174–183): `constructions_of_eigenfunctions_one`,
    `constructions_of_eigenfunctions_two`, `constructions_of_eigenfunctions`.

## Formalization notes

In `MSV2.tex` (lines 171 and 173), the definitions of $F_1(n, q, i, j)$ and $F_2(n, q, i, j)$
describe $c$ simply as a constant without stating $c \ne 0$. Both `funcClassF1` and `funcClassF2`
enforce `c ≠ 0` so that the zero function is excluded and the support formulas in Lemma 2 hold for
$q \ge 2$ (witnessed by `Papers.arxiv_1807_09139.constructions_literal_c_zero_counterexample` in
`Examples.lean`). See `README.md` (`Formalization Notes`).
-/

public section

open Finset Function

namespace Papers.arxiv_1807_09139

/-! ### 1. Elementary Eigenfunctions $A_1, A_2, A_3, A_4$ -/

section Elementary

/-- Elementary function `a₁(k, m)` on `Fin 2 → Fin q`: `1` when `x 0 = k ∧ x 1 ≠ m`, `-1` when
`x 1 = m ∧ x 0 ≠ k`, and `0` otherwise. -/
@[expose, nolint defsWithUnderscore] def elemA1 (q : ℕ) (k m : Fin q) : (Fin 2 → Fin q) → ℝ :=
  fun x ↦ if x 0 = k ∧ x 1 ≠ m then 1 else if x 1 = m ∧ x 0 ≠ k then -1 else 0

/-- Definitional expansion of `elemA1`. -/
theorem elemA1_def (q : ℕ) (k m : Fin q) :
    elemA1 q k m =
      fun x ↦ if x 0 = k ∧ x 1 ≠ m then 1 else if x 1 = m ∧ x 0 ≠ k then -1 else 0 := rfl

@[simp, grind =]
theorem elemA1_apply (q : ℕ) (k m : Fin q) (x : Fin 2 → Fin q) :
    elemA1 q k m x =
      if x 0 = k ∧ x 1 ≠ m then 1 else if x 1 = m ∧ x 0 ≠ k then -1 else 0 := rfl

/-- The set `A₁` of elementary functions `elemA1 q k m` for `k, m : Fin q`. -/
@[expose, nolint defsWithUnderscore] def setA1 (q : ℕ) : Set ((Fin 2 → Fin q) → ℝ) :=
  {f | ∃ k m : Fin q, f = elemA1 q k m}

/-- Definitional expansion of `setA1`. -/
theorem setA1_def (q : ℕ) : setA1 q = {f | ∃ k m : Fin q, f = elemA1 q k m} := rfl

@[simp, grind =]
theorem mem_setA1_iff (q : ℕ) (f : (Fin 2 → Fin q) → ℝ) :
    f ∈ setA1 q ↔ ∃ k m : Fin q, f = elemA1 q k m := Iff.rfl

/-- Every `elemA1 q k m` belongs to `U_1(2, q)`. -/
theorem elemA1_mem_eigenspace (q : ℕ) (k m : Fin q) :
    elemA1 q k m ∈ SimpleGraph.uniformHammingEigenspace 2 q 1 := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt (Fin.pos k)
  rw [SimpleGraph.uniformHammingEigenspace_of_mem (by decide) (by decide),
    SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
  intro x
  let f₀ : Fin q → Fin 2 → Fin q := fun a ↦ ![a, x 1]
  let f₁ : Fin q → Fin 2 → Fin q := fun b ↦ ![x 0, b]
  have hf₀_inj : Function.Injective f₀ := fun a₁ a₂ h ↦ congrFun h 0
  have hf₁_inj : Function.Injective f₁ := fun b₁ b₂ h ↦ congrFun h 1
  let s₁ : Finset (Fin 2 → Fin q) := (Finset.univ.erase (x 0)).image f₀
  let s₂ : Finset (Fin 2 → Fin q) := (Finset.univ.erase (x 1)).image f₁
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [s₁, s₂, Finset.mem_image, Finset.mem_erase] at hy₁ hy₂
    rcases hy₁ with ⟨a, ⟨ha, _⟩, rfl⟩
    rcases hy₂ with ⟨b, ⟨_, _⟩, hb⟩
    exact ha (congrFun hb 0).symm
  have hunion : (SimpleGraph.uniformHammingGraph 2 q).neighborFinset x = s₁ ∪ s₂ := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.uniformHammingGraph_adj,
      Finset.mem_union, s₁, s₂, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hne, heq⟩
      fin_cases i
      · left
        refine ⟨y 0, hne.symm, funext fun j ↦ ?_⟩
        fin_cases j
        · rfl
        · simpa [f₀] using heq 1 (by decide)
      · right
        refine ⟨y 1, hne.symm, funext fun j ↦ ?_⟩
        fin_cases j
        · simpa [f₁] using heq 0 (by decide)
        · rfl
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · refine ⟨0, by simpa [f₀] using ha.symm, fun j hj ↦ ?_⟩
        fin_cases j
        · exact (hj rfl).elim
        · rfl
      · refine ⟨1, by simpa [f₁] using hb.symm, fun j hj ↦ ?_⟩
        fin_cases j
        · rfl
        · exact (hj rfl).elim
  have hsum :
      ∑ y ∈ (SimpleGraph.uniformHammingGraph 2 q).neighborFinset x, elemA1 q k m y =
        (∑ a ∈ Finset.univ.erase (x 0), elemA1 q k m (f₀ a)) +
          ∑ b ∈ Finset.univ.erase (x 1), elemA1 q k m (f₁ b) := by
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ hf₀_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hf₁_inj h)]
  rw [hsum]
  have heig : SimpleGraph.uniformHammingEigenvalue 2 q 1 = (q : ℝ) - 2 := by
    simp [SimpleGraph.uniformHammingEigenvalue_def]; ring
  rw [heig]
  have hsum_f₀ : ∑ a : Fin q, elemA1 q k m (f₀ a) =
      if x 1 = m then -((q : ℝ) - 1) else 1 := by
    have ha_sum : ∑ a : Fin q, elemA1 q k m (f₀ a) =
        elemA1 q k m (f₀ k) + ∑ a ∈ Finset.univ.erase k, elemA1 q k m (f₀ a) :=
      (Finset.add_sum_erase Finset.univ (fun a ↦ elemA1 q k m (f₀ a)) (Finset.mem_univ k)).symm
    rw [ha_sum]
    have hk_val : elemA1 q k m (f₀ k) = if x 1 = m then 0 else 1 := by
      by_cases hx1 : x 1 = m <;> simp [f₀, hx1]
    have hrest : ∀ a ∈ Finset.univ.erase k, elemA1 q k m (f₀ a) =
        if x 1 = m then -1 else 0 := fun a ha ↦ by
      have hak : a ≠ k := (Finset.mem_erase.mp ha).1
      by_cases hx1 : x 1 = m <;> simp [f₀, hx1, hak]
    rw [hk_val, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
    by_cases hx1 : x 1 = m <;> simp [hx1]
  have hsum_f₁ : ∑ b : Fin q, elemA1 q k m (f₁ b) =
      if x 0 = k then ((q : ℝ) - 1) else -1 := by
    have hb_sum : ∑ b : Fin q, elemA1 q k m (f₁ b) =
        elemA1 q k m (f₁ m) + ∑ b ∈ Finset.univ.erase m, elemA1 q k m (f₁ b) :=
      (Finset.add_sum_erase Finset.univ (fun b ↦ elemA1 q k m (f₁ b)) (Finset.mem_univ m)).symm
    rw [hb_sum]
    have hm_val : elemA1 q k m (f₁ m) = if x 0 = k then 0 else -1 := by
      by_cases hx0 : x 0 = k <;> simp [f₁, hx0]
    have hrest : ∀ b ∈ Finset.univ.erase m, elemA1 q k m (f₁ b) =
        if x 0 = k then 1 else 0 := fun b hb ↦ by
      have hbm : b ≠ m := (Finset.mem_erase.mp hb).1
      by_cases hx0 : x 0 = k <;> simp [f₁, hx0, hbm]
    rw [hm_val, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
    by_cases hx0 : x 0 = k <;> simp [hx0]
  have hadd₀ := Finset.add_sum_erase Finset.univ (fun a ↦ elemA1 q k m (f₀ a))
    (Finset.mem_univ (x 0))
  have hadd₁ := Finset.add_sum_erase Finset.univ (fun b ↦ elemA1 q k m (f₁ b))
    (Finset.mem_univ (x 1))
  have hx₀_eq : elemA1 q k m (f₀ (x 0)) = elemA1 q k m x := by
    refine congrArg (elemA1 q k m) (funext fun i ↦ ?_)
    fin_cases i <;> rfl
  have hx₁_eq : elemA1 q k m (f₁ (x 1)) = elemA1 q k m x := by
    refine congrArg (elemA1 q k m) (funext fun i ↦ ?_)
    fin_cases i <;> rfl
  rw [hsum_f₀, hx₀_eq] at hadd₀
  rw [hsum_f₁, hx₁_eq] at hadd₁
  by_cases hx0 : x 0 = k <;> by_cases hx1 : x 1 = m
  · have hk0 : (fun a ↦ elemA1 q k m (f₀ a)) = (fun a ↦ elemA1 q k m (f₀ a)) := rfl
    have he0 : Finset.univ.erase (x 0) = Finset.univ.erase k := by rw [hx0]
    have he1 : Finset.univ.erase (x 1) = Finset.univ.erase m := by rw [hx1]
    simp only [hx0, hx1, ↓reduceIte] at hadd₀ hadd₁
    have hval : elemA1 q k m x = 0 := by simp [hx0, hx1]
    rw [he0, he1, hval]; linarith
  · have he0 : Finset.univ.erase (x 0) = Finset.univ.erase k := by rw [hx0]
    simp only [hx0, hx1, ↓reduceIte] at hadd₀ hadd₁
    have hval : elemA1 q k m x = 1 := by simp [hx0, hx1]
    rw [he0, hval]; linarith
  · have he1 : Finset.univ.erase (x 1) = Finset.univ.erase m := by rw [hx1]
    simp only [hx0, hx1, ↓reduceIte] at hadd₀ hadd₁
    have hval : elemA1 q k m x = -1 := by simp [hx0, hx1]
    rw [he1, hval]; linarith
  · simp only [hx0, hx1, ↓reduceIte] at hadd₀ hadd₁
    have hval : elemA1 q k m x = 0 := by simp [hx0, hx1]
    rw [hval]; linarith

/-- The support cardinality of `elemA1 q k m` equals `2 * (q - 1)`. -/
@[simp]
theorem ncard_support_elemA1 (q : ℕ) (k m : Fin q) :
    (Function.support (elemA1 q k m)).ncard = 2 * (q - 1) := by
  classical
  have hq : 1 ≤ q := Nat.succ_le_of_lt (Fin.pos k)
  let g₁ : Fin q → Fin 2 → Fin q := fun b ↦ ![k, b]
  let g₂ : Fin q → Fin 2 → Fin q := fun a ↦ ![a, m]
  have hg₁_inj : Function.Injective g₁ := fun _ _ h ↦ congrFun h 1
  have hg₂_inj : Function.Injective g₂ := fun _ _ h ↦ congrFun h 0
  let s₁ : Finset (Fin 2 → Fin q) := (Finset.univ.erase m).image g₁
  let s₂ : Finset (Fin 2 → Fin q) := (Finset.univ.erase k).image g₂
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [s₁, s₂, Finset.mem_image, Finset.mem_erase] at hx₁ hx₂
    rcases hx₁ with ⟨b, _, rfl⟩
    rcases hx₂ with ⟨a, ⟨ha, _⟩, ha_eq⟩
    exact ha (congrFun ha_eq 0)
  have hsupp : Function.support (elemA1 q k m) = ((s₁ ∪ s₂ : Finset (Fin 2 → Fin q)) : Set _) := by
    ext x
    simp only [Function.mem_support, elemA1_apply, Finset.mem_coe, Finset.mem_union, s₁, s₂,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hne
      by_cases hx0 : x 0 = k
      · by_cases hx1 : x 1 = m
        · simp [hx0, hx1] at hne
        · left; refine ⟨x 1, hx1, funext fun i ↦ ?_⟩; fin_cases i <;> simp [g₁, hx0]
      · by_cases hx1 : x 1 = m
        · right; refine ⟨x 0, hx0, funext fun i ↦ ?_⟩; fin_cases i <;> simp [g₂, hx1]
        · simp [hx0, hx1] at hne
    · rintro (⟨b, hbm, rfl⟩ | ⟨a, hak, rfl⟩)
      · simp [g₁, hbm]
      · simp [g₂, hak]
  rw [hsupp, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hg₁_inj, Finset.card_image_of_injective _ hg₂_inj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Elementary function `a₂(k, m)` on `Fin 1 → Fin q`: `1` at `k`, `-1` at `m`, `0` elsewhere. -/
@[expose, nolint defsWithUnderscore] def elemA2 (q : ℕ) (k m : Fin q) : (Fin 1 → Fin q) → ℝ :=
  fun x ↦ if x 0 = k then 1 else if x 0 = m then -1 else 0

/-- Definitional expansion of `elemA2`. -/
theorem elemA2_def (q : ℕ) (k m : Fin q) :
    elemA2 q k m = fun x ↦ if x 0 = k then 1 else if x 0 = m then -1 else 0 := rfl

@[simp, grind =]
theorem elemA2_apply (q : ℕ) (k m : Fin q) (x : Fin 1 → Fin q) :
    elemA2 q k m x = if x 0 = k then 1 else if x 0 = m then -1 else 0 := rfl

/-- The set `A₂` of elementary functions `elemA2 q k m` with `k ≠ m`. -/
@[expose, nolint defsWithUnderscore] def setA2 (q : ℕ) : Set ((Fin 1 → Fin q) → ℝ) :=
  {f | ∃ k m : Fin q, k ≠ m ∧ f = elemA2 q k m}

/-- Definitional expansion of `setA2`. -/
theorem setA2_def (q : ℕ) : setA2 q = {f | ∃ k m : Fin q, k ≠ m ∧ f = elemA2 q k m} := rfl

@[simp, grind =]
theorem mem_setA2_iff (q : ℕ) (f : (Fin 1 → Fin q) → ℝ) :
    f ∈ setA2 q ↔ ∃ k m : Fin q, k ≠ m ∧ f = elemA2 q k m := Iff.rfl

/-- For `k ≠ m`, `elemA2 q k m` belongs to `U_1(1, q)`. -/
theorem elemA2_mem_eigenspace (q : ℕ) {k m : Fin q} (hkm : k ≠ m) :
    elemA2 q k m ∈ SimpleGraph.uniformHammingEigenspace 1 q 1 := by
  rw [SimpleGraph.uniformHammingEigenspace_of_mem (by decide) (by decide),
    SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
  intro x
  have heig : SimpleGraph.uniformHammingEigenvalue 1 q 1 = -1 := by
    simp [SimpleGraph.uniformHammingEigenvalue_def]; ring
  rw [heig]
  have hnbr : (SimpleGraph.uniformHammingGraph 1 q).neighborFinset x =
      Finset.univ.erase x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.uniformHammingGraph_adj,
      Finset.mem_erase, Finset.mem_univ, and_true, ne_comm]
    refine ⟨fun ⟨_, hne, _⟩ h ↦ hne (congrFun h _), fun hne ↦ ?_⟩
    exact ⟨0, fun h ↦ hne (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h),
      fun j hj ↦ (hj (Fin.fin_one_eq_zero j).symm).elim⟩
  have htot : ∑ y : Fin 1 → Fin q, elemA2 q k m y = 0 := by
    let e : (Fin 1 → Fin q) ≃ Fin q := Equiv.funUnique (Fin 1) (Fin q)
    have hsum : ∑ y : Fin 1 → Fin q, elemA2 q k m y =
        ∑ a : Fin q, (if a = k then (1 : ℝ) else if a = m then -1 else 0) :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ite_eq_left_iff.mpr (by simp)]
    have hm_mem : m ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkm.symm, Finset.mem_univ m⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase k) _ hm_mem,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkm.symm, ite_eq_left_iff.mpr (by simp)]
    have hrest : ∀ a ∈ (Finset.univ.erase k).erase m,
        (if a = k then (1 : ℝ) else if a = m then -1 else 0) = 0 := fun a ha ↦ by
      have ha1 := Finset.mem_erase.mp ha
      have ha2 := Finset.mem_erase.mp ha1.2
      simp [ha1.1, ha2.1]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, smul_zero]
    ring
  rw [hnbr]
  have hadd := Finset.add_sum_erase Finset.univ (elemA2 q k m) (Finset.mem_univ x)
  rw [htot] at hadd
  linarith

/-- For `k ≠ m`, `elemA2 q k m` has support cardinality `2`. -/
@[simp]
theorem ncard_support_elemA2 (q : ℕ) {k m : Fin q} (hkm : k ≠ m) :
    (Function.support (elemA2 q k m)).ncard = 2 := by
  classical
  let fk : Fin 1 → Fin q := fun _ ↦ k
  let fm : Fin 1 → Fin q := fun _ ↦ m
  have hne : fk ≠ fm := fun h ↦ hkm (congrFun h 0)
  have hsupp : Function.support (elemA2 q k m) = (({fk, fm} : Finset (Fin 1 → Fin q)) : Set _) := by
    ext x
    simp only [Function.mem_support, elemA2_apply, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h0k : x 0 = k
      · left; exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h0k
      · by_cases h0m : x 0 = m
        · right; exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h0m
        · simp [h0k, h0m] at hx
    · rintro (rfl | rfl)
      · simp [fk]
      · simp [fm, hkm.symm]
  rw [hsupp, Set.ncard_coe_finset, Finset.card_pair hne]

/-- Constant-`1` function `a₃` on `Fin 1 → Fin q`. -/
@[expose, nolint defsWithUnderscore] def elemA3 (q : ℕ) : (Fin 1 → Fin q) → ℝ := fun _ ↦ 1

/-- Definitional expansion of `elemA3`. -/
theorem elemA3_def (q : ℕ) : elemA3 q = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem elemA3_apply (q : ℕ) (x : Fin 1 → Fin q) : elemA3 q x = 1 := rfl

/-- The singleton set `A₃ = {elemA3 q}`. -/
@[expose, nolint defsWithUnderscore] def setA3 (q : ℕ) : Set ((Fin 1 → Fin q) → ℝ) := {elemA3 q}

/-- Definitional expansion of `setA3`. -/
theorem setA3_def (q : ℕ) : setA3 q = {elemA3 q} := rfl

@[simp, grind =]
theorem mem_setA3_iff (q : ℕ) (f : (Fin 1 → Fin q) → ℝ) : f ∈ setA3 q ↔ f = elemA3 q :=
  Set.mem_singleton_iff

/-- `elemA3 q` belongs to `U_0(1, q)`. -/
theorem elemA3_mem_eigenspace (q : ℕ) :
    elemA3 q ∈ SimpleGraph.uniformHammingEigenspace 1 q 0 := by
  rw [SimpleGraph.uniformHammingEigenspace_of_mem (by decide) (by decide),
    SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
  intro x
  have hq : 1 ≤ q := Nat.succ_le_of_lt (Fin.pos (x 0))
  have hdeg : ((SimpleGraph.uniformHammingGraph 1 q).neighborFinset x).card = q - 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_uniformHammingGraph, mul_one]
  simp only [elemA3_apply, Finset.sum_const, hdeg, nsmul_eq_mul, mul_one,
    SimpleGraph.uniformHammingEigenvalue_def, Nat.cast_one, one_mul, Int.cast_zero, mul_zero,
    sub_zero, Nat.cast_sub hq]

/-- `elemA3 q` has support cardinality `q`. -/
@[simp]
theorem ncard_support_elemA3 (q : ℕ) :
    (Function.support (elemA3 q)).ncard = q := by
  have hsupp : Function.support (elemA3 q) = ((Finset.univ : Finset (Fin 1 → Fin q)) : Set _) := by
    ext x; simp
  rw [hsupp, Set.ncard_coe_finset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, pow_one]

/-- Elementary indicator function `a₄(m)` on `Fin 1 → Fin q`: `1` at `m`, `0` elsewhere. -/
@[expose, nolint defsWithUnderscore] def elemA4 (q : ℕ) (m : Fin q) : (Fin 1 → Fin q) → ℝ :=
  fun x ↦ if x 0 = m then 1 else 0

/-- Definitional expansion of `elemA4`. -/
theorem elemA4_def (q : ℕ) (m : Fin q) :
    elemA4 q m = fun x ↦ if x 0 = m then 1 else 0 := rfl

@[simp, grind =]
theorem elemA4_apply (q : ℕ) (m : Fin q) (x : Fin 1 → Fin q) :
    elemA4 q m x = if x 0 = m then 1 else 0 := rfl

/-- The set `A₄` of elementary functions `elemA4 q m` for `m : Fin q`. -/
@[expose, nolint defsWithUnderscore] def setA4 (q : ℕ) : Set ((Fin 1 → Fin q) → ℝ) :=
  {f | ∃ m : Fin q, f = elemA4 q m}

/-- Definitional expansion of `setA4`. -/
theorem setA4_def (q : ℕ) : setA4 q = {f | ∃ m : Fin q, f = elemA4 q m} := rfl

@[simp, grind =]
theorem mem_setA4_iff (q : ℕ) (f : (Fin 1 → Fin q) → ℝ) :
    f ∈ setA4 q ↔ ∃ m : Fin q, f = elemA4 q m := Iff.rfl

/-- Every `elemA4 q m` belongs to `U_{[0, 1]}(1, q)`. -/
theorem elemA4_mem_eigenspaceSum (q : ℕ) (m : Fin q) :
    elemA4 q m ∈ SimpleGraph.uniformHammingEigenspaceSum 1 q 0 1 := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt (Fin.pos m)
  rw [SimpleGraph.uniformHammingEigenspaceSum_def]
  have htop := SimpleGraph.iSup_uniformHammingEigenspace_eq_top 1 hq
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at htop
  rw [htop]
  trivial

/-- Every `elemA4 q m` has support cardinality `1`. -/
@[simp]
theorem ncard_support_elemA4 (q : ℕ) (m : Fin q) :
    (Function.support (elemA4 q m)).ncard = 1 := by
  have hsupp : Function.support (elemA4 q m) =
      (({fun _ ↦ m} : Finset (Fin 1 → Fin q)) : Set _) := by
    ext x
    simp only [Function.mem_support, elemA4_apply, Finset.mem_coe, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h0 : x 0 = m
      · exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h0
      · simp [h0] at hx
    · rintro rfl; simp
  rw [hsupp, Set.ncard_coe_finset, Finset.card_singleton]

end Elementary

/-! ### 2. Recasting, Iterated Tensor Products, and Function Classes $F_1, F_2$ -/

section Classes

/-- Recast a function on `Fin m → Fin q` to `Fin n → Fin q` along an equality `m = n`. -/
@[expose, nolint defsWithUnderscore]
def recastFun {m n q : ℕ} (h : m = n) (f : (Fin m → Fin q) → ℝ) :
    (Fin n → Fin q) → ℝ :=
  fun x ↦ f (fun i ↦ x (i.cast h))

/-- Definitional expansion of `recastFun`. -/
theorem recastFun_def {m n q : ℕ} (h : m = n) (f : (Fin m → Fin q) → ℝ) :
    recastFun h f = fun x ↦ f (fun i ↦ x (i.cast h)) := rfl

@[simp, grind =]
theorem recastFun_apply {m n q : ℕ} (h : m = n) (f : (Fin m → Fin q) → ℝ)
    (x : Fin n → Fin q) :
    recastFun h f x = f (fun i ↦ x (i.cast h)) := rfl

@[simp]
theorem recastFun_rfl {n q : ℕ} (f : (Fin n → Fin q) → ℝ) : recastFun rfl f = f := rfl

@[simp]
theorem recastFun_smul {m n q : ℕ} (h : m = n) (c : ℝ) (f : (Fin m → Fin q) → ℝ) :
    recastFun h (c • f) = c • recastFun h f := rfl

@[simp]
theorem ncard_support_recastFun {m n q : ℕ} (h : m = n) (f : (Fin m → Fin q) → ℝ) :
    (Function.support (recastFun h f)).ncard = (Function.support f).ncard := by
  subst h; rfl

@[simp]
theorem recastFun_mem_uniformHammingEigenspaceSum {m n q : ℕ} (h : m = n)
    (f : (Fin m → Fin q) → ℝ) (i j : ℤ) :
    recastFun h f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j ↔
      f ∈ SimpleGraph.uniformHammingEigenspaceSum m q i j := by
  subst h; rfl

/-- Iterated Hamming tensor product of `k` two-variable functions on `Fin 2 → Fin q`. -/
@[expose, nolint defsWithUnderscore] def tensorProdTwo {q : ℕ} :
    (k : ℕ) → (Fin k → (Fin 2 → Fin q) → ℝ) → (Fin (2 * k) → Fin q) → ℝ
  | 0, _ => fun _ ↦ 1
  | k + 1, g =>
    SimpleGraph.uniformHammingTensorFun (tensorProdTwo k (fun j ↦ g j.castSucc))
      (g (Fin.last k))

/-- Iterated Hamming tensor product of `k` one-variable functions on `Fin 1 → Fin q`. -/
@[expose, nolint defsWithUnderscore] def tensorProdOne {q : ℕ} :
    (k : ℕ) → (Fin k → (Fin 1 → Fin q) → ℝ) → (Fin k → Fin q) → ℝ
  | 0, _ => fun _ ↦ 1
  | k + 1, h =>
    SimpleGraph.uniformHammingTensorFun (tensorProdOne k (fun j ↦ h j.castSucc))
      (h (Fin.last k))

@[simp]
theorem tensorProdTwo_zero {q : ℕ} (g : Fin 0 → (Fin 2 → Fin q) → ℝ) :
    tensorProdTwo 0 g = fun _ ↦ 1 := rfl

@[simp]
theorem tensorProdTwo_succ {q : ℕ} (k : ℕ) (g : Fin (k + 1) → (Fin 2 → Fin q) → ℝ) :
    tensorProdTwo (k + 1) g =
      SimpleGraph.uniformHammingTensorFun (tensorProdTwo k (fun j ↦ g j.castSucc))
        (g (Fin.last k)) := rfl

@[simp]
theorem tensorProdOne_zero {q : ℕ} (h : Fin 0 → (Fin 1 → Fin q) → ℝ) :
    tensorProdOne 0 h = fun _ ↦ 1 := rfl

@[simp]
theorem tensorProdOne_succ {q : ℕ} (k : ℕ) (h : Fin (k + 1) → (Fin 1 → Fin q) → ℝ) :
    tensorProdOne (k + 1) h =
      SimpleGraph.uniformHammingTensorFun (tensorProdOne k (fun j ↦ h j.castSucc))
        (h (Fin.last k)) := rfl

/-- Flat product evaluation for `tensorProdTwo`. -/
@[simp]
theorem tensorProdTwo_apply {q : ℕ} (k : ℕ) (g : Fin k → (Fin 2 → Fin q) → ℝ)
    (x : Fin (2 * k) → Fin q) :
    tensorProdTwo k g x =
      ∏ j : Fin k, g j ![x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tensorProdTwo_succ, SimpleGraph.uniformHammingTensorFun_apply, ih, Fin.prod_univ_castSucc]
    refine congr_arg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_) ?_
    · refine congrArg (g j.castSucc) (funext fun t ↦ ?_)
      fin_cases t <;> rfl
    · refine congrArg (g (Fin.last k)) (funext fun t ↦ ?_)
      fin_cases t
      · refine congrArg x (Fin.ext ?_); simp [Fin.natAdd]
      · refine congrArg x (Fin.ext ?_); simp [Fin.natAdd]

/-- Flat product evaluation for `tensorProdOne`. -/
@[simp]
theorem tensorProdOne_apply {q : ℕ} (k : ℕ) (h : Fin k → (Fin 1 → Fin q) → ℝ)
    (x : Fin k → Fin q) :
    tensorProdOne k h x = ∏ j : Fin k, h j (fun _ ↦ x j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tensorProdOne_succ, SimpleGraph.uniformHammingTensorFun_apply, ih, Fin.prod_univ_castSucc]
    congr 1
    refine congrArg (h (Fin.last k)) (funext fun t ↦ ?_)
    rw [Fin.fin_one_eq_zero t]; rfl

private lemma one_mem_uniformHammingEigenspace_zero (q : ℕ) :
    (fun _ : Fin 0 → Fin q ↦ (1 : ℝ)) ∈ SimpleGraph.uniformHammingEigenspace 0 q 0 := by
  rw [SimpleGraph.uniformHammingEigenspace_of_mem le_rfl le_rfl,
    SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
  intro x
  have hbot : (SimpleGraph.uniformHammingGraph 0 q).neighborFinset x = ∅ := by
    ext y; simp
  rw [hbot, Finset.sum_empty]
  simp

private lemma ncard_support_one_fin_zero (q : ℕ) :
    (Function.support (fun _ : Fin 0 → Fin q ↦ (1 : ℝ))).ncard = 1 := by
  have hsupp : Function.support (fun _ : Fin 0 → Fin q ↦ (1 : ℝ)) =
      ((Finset.univ : Finset (Fin 0 → Fin q)) : Set _) := by
    ext x
    simp only [Function.mem_support, Finset.mem_coe, Finset.mem_univ, iff_true]
    exact one_ne_zero
  rw [hsupp, Set.ncard_coe_finset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, pow_zero]

private lemma tensorProdTwo_mem_eigenspace {q : ℕ} (k : ℕ)
    (g : Fin k → (Fin 2 → Fin q) → ℝ) (hg : ∀ j, g j ∈ setA1 q) :
    tensorProdTwo k g ∈ SimpleGraph.uniformHammingEigenspace (2 * k) q k := by
  induction k with
  | zero => simpa using one_mem_uniformHammingEigenspace_zero q
  | succ k ih =>
    rw [tensorProdTwo_succ]
    have hg0 : ∀ j : Fin k, g j.castSucc ∈ setA1 q := fun j ↦ hg j.castSucc
    have hlast : g (Fin.last k) ∈ SimpleGraph.uniformHammingEigenspace 2 q 1 := by
      obtain ⟨a, b, hab⟩ := (mem_setA1_iff q _).mp (hg (Fin.last k))
      rw [hab]; exact elemA1_mem_eigenspace q a b
    simpa [Nat.mul_succ, Nat.cast_add, Nat.cast_one] using
      SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace (ih _ hg0) hlast

private lemma ncard_support_tensorProdTwo {q : ℕ} (k : ℕ)
    (g : Fin k → (Fin 2 → Fin q) → ℝ) (hg : ∀ j, g j ∈ setA1 q) :
    (Function.support (tensorProdTwo k g)).ncard = (2 * (q - 1)) ^ k := by
  induction k with
  | zero => simp [ncard_support_one_fin_zero]
  | succ k ih =>
    rw [tensorProdTwo_succ, SimpleGraph.ncard_support_uniformHammingTensorFun,
      ih _ fun j ↦ hg j.castSucc]
    obtain ⟨a, b, hab⟩ := (mem_setA1_iff q _).mp (hg (Fin.last k))
    rw [hab, ncard_support_elemA1, pow_succ]

private lemma tensorProdOne_mem_eigenspace_of_setA2 {q : ℕ} (k : ℕ)
    (h : Fin k → (Fin 1 → Fin q) → ℝ) (hh : ∀ j, h j ∈ setA2 q) :
    tensorProdOne k h ∈ SimpleGraph.uniformHammingEigenspace k q k := by
  induction k with
  | zero => simpa using one_mem_uniformHammingEigenspace_zero q
  | succ k ih =>
    rw [tensorProdOne_succ]
    have hlast : h (Fin.last k) ∈ SimpleGraph.uniformHammingEigenspace 1 q 1 := by
      obtain ⟨a, b, hab, hfun⟩ := (mem_setA2_iff q _).mp (hh (Fin.last k))
      rw [hfun]; exact elemA2_mem_eigenspace q hab
    simpa [Nat.cast_add, Nat.cast_one] using
      SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace
        (ih _ fun j ↦ hh j.castSucc) hlast

private lemma ncard_support_tensorProdOne_of_setA2 {q : ℕ} (k : ℕ)
    (h : Fin k → (Fin 1 → Fin q) → ℝ) (hh : ∀ j, h j ∈ setA2 q) :
    (Function.support (tensorProdOne k h)).ncard = 2 ^ k := by
  induction k with
  | zero => simp [ncard_support_one_fin_zero]
  | succ k ih =>
    rw [tensorProdOne_succ, SimpleGraph.ncard_support_uniformHammingTensorFun,
      ih _ fun j ↦ hh j.castSucc]
    obtain ⟨a, b, hab, hfun⟩ := (mem_setA2_iff q _).mp (hh (Fin.last k))
    rw [hfun, ncard_support_elemA2 q hab, pow_succ]

private lemma tensorProdOne_mem_eigenspace_of_setA3 {q : ℕ} (k : ℕ)
    (h : Fin k → (Fin 1 → Fin q) → ℝ) (hh : ∀ j, h j ∈ setA3 q) :
    tensorProdOne k h ∈ SimpleGraph.uniformHammingEigenspace k q 0 := by
  induction k with
  | zero => simpa using one_mem_uniformHammingEigenspace_zero q
  | succ k ih =>
    rw [tensorProdOne_succ]
    have hlast : h (Fin.last k) ∈ SimpleGraph.uniformHammingEigenspace 1 q 0 := by
      simp_rw [mem_setA3_iff] at hh
      rw [hh (Fin.last k)]; exact elemA3_mem_eigenspace q
    simpa using SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace
      (ih _ fun j ↦ hh j.castSucc) hlast

private lemma ncard_support_tensorProdOne_of_setA3 {q : ℕ} (k : ℕ)
    (h : Fin k → (Fin 1 → Fin q) → ℝ) (hh : ∀ j, h j ∈ setA3 q) :
    (Function.support (tensorProdOne k h)).ncard = q ^ k := by
  induction k with
  | zero => simp [ncard_support_one_fin_zero]
  | succ k ih =>
    rw [tensorProdOne_succ, SimpleGraph.ncard_support_uniformHammingTensorFun,
      ih _ fun j ↦ hh j.castSucc]
    simp_rw [mem_setA3_iff] at hh
    rw [hh (Fin.last k), ncard_support_elemA3, pow_succ]

private lemma tensorProdOne_mem_eigenspaceSum_of_setA4 {q : ℕ} (k : ℕ)
    (v : Fin k → (Fin 1 → Fin q) → ℝ) (hv : ∀ j, v j ∈ setA4 q) :
    tensorProdOne k v ∈ SimpleGraph.uniformHammingEigenspaceSum k q 0 k := by
  induction k with
  | zero =>
    simpa [SimpleGraph.uniformHammingEigenspaceSum_self] using
      one_mem_uniformHammingEigenspace_zero q
  | succ k ih =>
    rw [tensorProdOne_succ]
    have hlast : v (Fin.last k) ∈ SimpleGraph.uniformHammingEigenspaceSum 1 q 0 1 := by
      obtain ⟨m, hm⟩ := (mem_setA4_iff q _).mp (hv (Fin.last k))
      rw [hm]; exact elemA4_mem_eigenspaceSum q m
    simpa [Nat.cast_add, Nat.cast_one] using
      SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspaceSum
        (ih _ fun j ↦ hv j.castSucc) hlast

private lemma ncard_support_tensorProdOne_of_setA4 {q : ℕ} (k : ℕ)
    (v : Fin k → (Fin 1 → Fin q) → ℝ) (hv : ∀ j, v j ∈ setA4 q) :
    (Function.support (tensorProdOne k v)).ncard = 1 := by
  induction k with
  | zero => simp [ncard_support_one_fin_zero]
  | succ k ih =>
    rw [tensorProdOne_succ, SimpleGraph.ncard_support_uniformHammingTensorFun,
      ih _ fun j ↦ hv j.castSucc]
    obtain ⟨m, hm⟩ := (mem_setA4_iff q _).mp (hv (Fin.last k))
    rw [hm, ncard_support_elemA4, mul_one]

/-- **Lemma 1** (`MSV2.tex:157-160`): if `f₁` and `f₂` are `λ`- and `μ`-eigenfunctions of finite
graphs `G₁` and `G₂`, then `f₁ · f₂` is a `(λ + μ)`-eigenfunction of `G₁ □ G₂`. -/
theorem eigenvectors_of_product {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {μ₁ μ₂ : ℝ} {f₁ : V → ℝ} {f₂ : W → ℝ}
    (hf₁ : f₁ ∈ G₁.eigenspace μ₁) (hf₂ : f₂ ∈ G₂.eigenspace μ₂) :
    SimpleGraph.boxProdTensorFun f₁ f₂ ∈ (G₁ □ G₂).eigenspace (μ₁ + μ₂) :=
  SimpleGraph.boxProdTensorFun_mem_eigenspace hf₁ hf₂

/-- **Corollary 1** (`MSV2.tex:163-166`): if `f₁ ∈ U_i(m, q)` and `f₂ ∈ U_j(n, q)`, then
`f₁ · f₂ ∈ U_{i + j}(m + n, q)`. -/
theorem product_of_functions {m n q : ℕ} {i j : ℤ}
    {f₁ : (Fin m → Fin q) → ℝ} {f₂ : (Fin n → Fin q) → ℝ}
    (hf₁ : f₁ ∈ SimpleGraph.uniformHammingEigenspace m q i)
    (hf₂ : f₂ ∈ SimpleGraph.uniformHammingEigenspace n q j) :
    SimpleGraph.uniformHammingTensorFun f₁ f₂ ∈
      SimpleGraph.uniformHammingEigenspace (m + n) q (i + j) :=
  SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace hf₁ hf₂

/-- The class `F₁(n, q, i, j)` for `n ≥ i + j` (with `i ≤ j`): nonzero scalar multiples of
tensor products of `i` factors from `setA1 q`, `n - i - j` factors from `setA3 q`, and `j - i`
factors from `setA4 q`. -/
@[expose, nolint defsWithUnderscore] def funcClassF1 (n q i j : ℕ) : Set ((Fin n → Fin q) → ℝ) :=
  {f | ∃ (hij : i ≤ j) (hn : i + j ≤ n) (c : ℝ)
      (g : Fin i → (Fin 2 → Fin q) → ℝ)
      (h : Fin (n - i - j) → (Fin 1 → Fin q) → ℝ)
      (v : Fin (j - i) → (Fin 1 → Fin q) → ℝ),
      c ≠ 0 ∧ (∀ s, g s ∈ setA1 q) ∧ (∀ s, h s ∈ setA3 q) ∧ (∀ s, v s ∈ setA4 q) ∧
        f = recastFun (by omega : (2 * i + (n - i - j)) + (j - i) = n)
          (c • SimpleGraph.uniformHammingTensorFun
            (SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g) (tensorProdOne (n - i - j) h))
            (tensorProdOne (j - i) v))}

/-- Definitional expansion of `funcClassF1`. -/
theorem funcClassF1_def (n q i j : ℕ) :
    funcClassF1 n q i j =
      {f | ∃ (hij : i ≤ j) (hn : i + j ≤ n) (c : ℝ)
          (g : Fin i → (Fin 2 → Fin q) → ℝ)
          (h : Fin (n - i - j) → (Fin 1 → Fin q) → ℝ)
          (v : Fin (j - i) → (Fin 1 → Fin q) → ℝ),
          c ≠ 0 ∧ (∀ s, g s ∈ setA1 q) ∧ (∀ s, h s ∈ setA3 q) ∧ (∀ s, v s ∈ setA4 q) ∧
            f = recastFun (by omega : (2 * i + (n - i - j)) + (j - i) = n)
              (c • SimpleGraph.uniformHammingTensorFun
                (SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g)
                  (tensorProdOne (n - i - j) h))
                (tensorProdOne (j - i) v))} := rfl

/-- The class `F₂(n, q, i, j)` for `i + j > n` (with `i ≤ j ≤ n`): nonzero scalar multiples of
tensor products of `n - j` factors from `setA1 q`, `i + j - n` factors from `setA2 q`, and
`j - i` factors from `setA4 q`. -/
@[expose, nolint defsWithUnderscore] def funcClassF2 (n q i j : ℕ) : Set ((Fin n → Fin q) → ℝ) :=
  {f | ∃ (hij : i ≤ j) (hjn : j ≤ n) (hn : n < i + j) (c : ℝ)
      (g : Fin (n - j) → (Fin 2 → Fin q) → ℝ)
      (h : Fin (i + j - n) → (Fin 1 → Fin q) → ℝ)
      (v : Fin (j - i) → (Fin 1 → Fin q) → ℝ),
      c ≠ 0 ∧ (∀ s, g s ∈ setA1 q) ∧ (∀ s, h s ∈ setA2 q) ∧ (∀ s, v s ∈ setA4 q) ∧
        f = recastFun (by omega : (2 * (n - j) + (i + j - n)) + (j - i) = n)
          (c • SimpleGraph.uniformHammingTensorFun
            (SimpleGraph.uniformHammingTensorFun (tensorProdTwo (n - j) g)
              (tensorProdOne (i + j - n) h))
            (tensorProdOne (j - i) v))}

/-- Definitional expansion of `funcClassF2`. -/
theorem funcClassF2_def (n q i j : ℕ) :
    funcClassF2 n q i j =
      {f | ∃ (hij : i ≤ j) (hjn : j ≤ n) (hn : n < i + j) (c : ℝ)
          (g : Fin (n - j) → (Fin 2 → Fin q) → ℝ)
          (h : Fin (i + j - n) → (Fin 1 → Fin q) → ℝ)
          (v : Fin (j - i) → (Fin 1 → Fin q) → ℝ),
          c ≠ 0 ∧ (∀ s, g s ∈ setA1 q) ∧ (∀ s, h s ∈ setA2 q) ∧ (∀ s, v s ∈ setA4 q) ∧
            f = recastFun (by omega : (2 * (n - j) + (i + j - n)) + (j - i) = n)
              (c • SimpleGraph.uniformHammingTensorFun
                (SimpleGraph.uniformHammingTensorFun (tensorProdTwo (n - j) g)
                  (tensorProdOne (i + j - n) h))
                (tensorProdOne (j - i) v))} := rfl

private lemma ncard_support_smul_ne_zero {V : Type*} (c : ℝ) (hc : c ≠ 0) (f : V → ℝ) :
    (Function.support (c • f)).ncard = (Function.support f).ncard := by
  have hsupp : Function.support (c • f) = Function.support f := by
    ext x; simp [Function.mem_support, hc]
  rw [hsupp]

/-- **Lemma 2 (part 1)** (`MSV2.tex:174-183`): if `i + j ≤ n` and `f ∈ F₁(n, q, i, j)`, then
`f ∈ U_{[i, j]}(n, q)` and `|f| = 2^i (q - 1)^i q^{n - i - j}`. -/
theorem constructions_of_eigenfunctions_one {n q i j : ℕ} (hn : i + j ≤ n)
    {f : (Fin n → Fin q) → ℝ} (hf : f ∈ funcClassF1 n q i j) :
    f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j ∧
      (Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n - i - j) := by
  rcases hf with ⟨hij, _, c, g, h, v, hc, hg, hh, hv, rfl⟩
  have h12 : SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g)
      (tensorProdOne (n - i - j) h) ∈
      SimpleGraph.uniformHammingEigenspace (2 * i + (n - i - j)) q ((i : ℤ) + 0) :=
    SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace
      (tensorProdTwo_mem_eigenspace i g hg) (tensorProdOne_mem_eigenspace_of_setA3 _ h hh)
  have h12_sum : SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g)
      (tensorProdOne (n - i - j) h) ∈
      SimpleGraph.uniformHammingEigenspaceSum (2 * i + (n - i - j)) q i i := by
    simpa [SimpleGraph.uniformHammingEigenspaceSum_self] using h12
  have h123 : SimpleGraph.uniformHammingTensorFun
      (SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g) (tensorProdOne (n - i - j) h))
      (tensorProdOne (j - i) v) ∈
      SimpleGraph.uniformHammingEigenspaceSum ((2 * i + (n - i - j)) + (j - i)) q
        ((i : ℤ) + 0) ((i : ℤ) + ((j - i : ℕ) : ℤ)) :=
    SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspaceSum h12_sum
      (tensorProdOne_mem_eigenspaceSum_of_setA4 (j - i) v hv)
  have hmem : recastFun (by omega : (2 * i + (n - i - j)) + (j - i) = n)
      (c • SimpleGraph.uniformHammingTensorFun
        (SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g) (tensorProdOne (n - i - j) h))
        (tensorProdOne (j - i) v)) ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j := by
    rw [recastFun_mem_uniformHammingEigenspaceSum]
    refine Submodule.smul_mem _ c ?_
    have hi0 : (i : ℤ) + 0 = (i : ℤ) := add_zero _
    have hij' : (i : ℤ) + ((j - i : ℕ) : ℤ) = (j : ℤ) := by omega
    rwa [hi0, hij'] at h123
  refine ⟨hmem, ?_⟩
  rw [ncard_support_recastFun, ncard_support_smul_ne_zero c hc,
    SimpleGraph.ncard_support_uniformHammingTensorFun,
    SimpleGraph.ncard_support_uniformHammingTensorFun,
    ncard_support_tensorProdTwo i g hg, ncard_support_tensorProdOne_of_setA3 _ h hh,
    ncard_support_tensorProdOne_of_setA4 _ v hv, mul_one, mul_pow]

/-- **Lemma 2 (part 2)** (`MSV2.tex:174-183`): if `i + j > n` and `f ∈ F₂(n, q, i, j)`, then
`f ∈ U_{[i, j]}(n, q)` and `|f| = 2^i (q - 1)^{n - j}`. -/
theorem constructions_of_eigenfunctions_two {n q i j : ℕ} (hn : n < i + j)
    {f : (Fin n → Fin q) → ℝ} (hf : f ∈ funcClassF2 n q i j) :
    f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j ∧
      (Function.support f).ncard = 2 ^ i * (q - 1) ^ (n - j) := by
  rcases hf with ⟨hij, hjn, _, c, g, h, v, hc, hg, hh, hv, rfl⟩
  have h12 : SimpleGraph.uniformHammingTensorFun (tensorProdTwo (n - j) g)
      (tensorProdOne (i + j - n) h) ∈
      SimpleGraph.uniformHammingEigenspace (2 * (n - j) + (i + j - n)) q
        (((n - j : ℕ) : ℤ) + ((i + j - n : ℕ) : ℤ)) :=
    SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspace
      (tensorProdTwo_mem_eigenspace (n - j) g hg) (tensorProdOne_mem_eigenspace_of_setA2 _ h hh)
  have h12_sum : SimpleGraph.uniformHammingTensorFun (tensorProdTwo (n - j) g)
      (tensorProdOne (i + j - n) h) ∈
      SimpleGraph.uniformHammingEigenspaceSum (2 * (n - j) + (i + j - n)) q i i := by
    have heq : ((n - j : ℕ) : ℤ) + ((i + j - n : ℕ) : ℤ) = (i : ℤ) := by omega
    rw [heq] at h12
    rw [SimpleGraph.uniformHammingEigenspaceSum_self]
    exact h12
  have h123 : SimpleGraph.uniformHammingTensorFun
      (SimpleGraph.uniformHammingTensorFun (tensorProdTwo (n - j) g)
        (tensorProdOne (i + j - n) h))
      (tensorProdOne (j - i) v) ∈
      SimpleGraph.uniformHammingEigenspaceSum ((2 * (n - j) + (i + j - n)) + (j - i)) q
        ((i : ℤ) + 0) ((i : ℤ) + ((j - i : ℕ) : ℤ)) :=
    SimpleGraph.uniformHammingTensorFun_mem_uniformHammingEigenspaceSum h12_sum
      (tensorProdOne_mem_eigenspaceSum_of_setA4 (j - i) v hv)
  have hmem : recastFun (by omega : (2 * (n - j) + (i + j - n)) + (j - i) = n)
      (c • SimpleGraph.uniformHammingTensorFun
        (SimpleGraph.uniformHammingTensorFun (tensorProdTwo (n - j) g)
          (tensorProdOne (i + j - n) h))
        (tensorProdOne (j - i) v)) ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j := by
    rw [recastFun_mem_uniformHammingEigenspaceSum]
    refine Submodule.smul_mem _ c ?_
    have hi0 : (i : ℤ) + 0 = (i : ℤ) := add_zero _
    have hij' : (i : ℤ) + ((j - i : ℕ) : ℤ) = (j : ℤ) := by omega
    rwa [hi0, hij'] at h123
  refine ⟨hmem, ?_⟩
  rw [ncard_support_recastFun, ncard_support_smul_ne_zero c hc,
    SimpleGraph.ncard_support_uniformHammingTensorFun,
    SimpleGraph.ncard_support_uniformHammingTensorFun,
    ncard_support_tensorProdTwo (n - j) g hg, ncard_support_tensorProdOne_of_setA2 _ h hh,
    ncard_support_tensorProdOne_of_setA4 _ v hv, mul_one, mul_pow]
  have hexp : (n - j) + (i + j - n) = i := by omega
  calc
    2 ^ (n - j) * (q - 1) ^ (n - j) * 2 ^ (i + j - n)
        = (2 ^ (n - j) * 2 ^ (i + j - n)) * (q - 1) ^ (n - j) := by ring
    _ = 2 ^ ((n - j) + (i + j - n)) * (q - 1) ^ (n - j) := by rw [← pow_add]
    _ = 2 ^ i * (q - 1) ^ (n - j) := by rw [hexp]

/-- **Lemma 2** (`MSV2.tex:174-183`): combined statement of parts 1 and 2. -/
theorem constructions_of_eigenfunctions (n q i j : ℕ) :
    (i + j ≤ n → ∀ f ∈ funcClassF1 n q i j,
      f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j ∧
        (Function.support f).ncard = 2 ^ i * (q - 1) ^ i * q ^ (n - i - j)) ∧
    (n < i + j → ∀ f ∈ funcClassF2 n q i j,
      f ∈ SimpleGraph.uniformHammingEigenspaceSum n q i j ∧
        (Function.support f).ncard = 2 ^ i * (q - 1) ^ (n - j)) :=
  ⟨fun hn _ hf ↦ constructions_of_eigenfunctions_one hn hf,
   fun hn _ hf ↦ constructions_of_eigenfunctions_two hn hf⟩

/-! ### 3. Structural Closure Lemmas for Inductive Proofs -/

private lemma funcClassF1_apply {n q i j : ℕ}
    {hdim : (2 * i + (n - i - j)) + (j - i) = n} {c : ℝ}
    {g : Fin i → (Fin 2 → Fin q) → ℝ}
    {h : Fin (n - i - j) → (Fin 1 → Fin q) → ℝ}
    {v : Fin (j - i) → (Fin 1 → Fin q) → ℝ} (x : Fin n → Fin q) :
    recastFun hdim
        (c • SimpleGraph.uniformHammingTensorFun
          (SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g) (tensorProdOne (n - i - j) h))
          (tensorProdOne (j - i) v)) x =
      c * ((∏ s : Fin i, g s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩]) *
          (∏ s : Fin (n - i - j), h s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩)) *
          (∏ s : Fin (j - i), v s (fun _ ↦ x ⟨2 * i + (n - i - j) + s.1, by omega⟩))) := by
  simp only [recastFun_apply, Pi.smul_apply, smul_eq_mul, SimpleGraph.uniformHammingTensorFun_apply,
    tensorProdTwo_apply, tensorProdOne_apply]
  rfl

private lemma funcClassF2_apply {n q i j : ℕ}
    {hdim : (2 * (n - j) + (i + j - n)) + (j - i) = n} {c : ℝ}
    {g : Fin (n - j) → (Fin 2 → Fin q) → ℝ}
    {h : Fin (i + j - n) → (Fin 1 → Fin q) → ℝ}
    {v : Fin (j - i) → (Fin 1 → Fin q) → ℝ} (x : Fin n → Fin q) :
    recastFun hdim
        (c • SimpleGraph.uniformHammingTensorFun
          (SimpleGraph.uniformHammingTensorFun (tensorProdTwo (n - j) g)
            (tensorProdOne (i + j - n) h))
          (tensorProdOne (j - i) v)) x =
      c * ((∏ s : Fin (n - j), g s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩]) *
          (∏ s : Fin (i + j - n), h s (fun _ ↦ x ⟨2 * (n - j) + s.1, by omega⟩)) *
          (∏ s : Fin (j - i),
            v s (fun _ ↦ x ⟨2 * (n - j) + (i + j - n) + s.1, by omega⟩))) := by
  simp only [recastFun_apply, Pi.smul_apply, smul_eq_mul, SimpleGraph.uniformHammingTensorFun_apply,
    tensorProdTwo_apply, tensorProdOne_apply]
  rfl

private lemma fin_cast_cast {a b : ℕ} (h1 : a = b) (h2 : b = a) (s : Fin b) :
    Fin.cast h1 (Fin.cast h2 s) = s := Fin.ext rfl

private def insertAtEndPerm (n m : ℕ) (hm : m ≤ n) : Equiv.Perm (Fin (n + 1)) where
  toFun t :=
    if ht1 : t.1 < m then ⟨t.1, Nat.lt_trans ht1 (Nat.lt_succ_of_le hm)⟩
    else if ht2 : t.1 < n then ⟨t.1 + 1, by omega⟩
    else ⟨m, Nat.lt_succ_of_le hm⟩
  invFun t :=
    if ht1 : t.1 < m then ⟨t.1, Nat.lt_trans ht1 (Nat.lt_succ_of_le hm)⟩
    else if ht2 : t.1 = m then ⟨n, Nat.lt_succ_self n⟩
    else ⟨t.1 - 1, by omega⟩
  left_inv t := by
    ext; dsimp
    by_cases h1 : t.1 < m
    · simp [h1]
    · by_cases h2 : t.1 < n
      · have h1' : ¬ t.1 + 1 < m := by omega
        have h2' : t.1 + 1 ≠ m := by omega
        simp [h1, h2, h1', h2']
      · have hnot : ¬ m < m := Nat.lt_irrefl m
        simp [h1, h2]; omega
  right_inv t := by
    ext; dsimp
    by_cases h1 : t.1 < m
    · simp [h1]
    · by_cases h2 : t.1 = m
      · have hnot : ¬ n < m := not_lt_of_ge hm
        simp [h2, hnot]
      · have h1' : ¬ t.1 - 1 < m := by omega
        have h2' : t.1 - 1 < n := by omega
        simp [h1, h2, h1', h2']; omega

private lemma insertAtEndPerm_lt (n m : ℕ) (hm : m ≤ n) {t : Fin (n + 1)} (ht : t.1 < m) :
    (insertAtEndPerm n m hm t).1 = t.1 := by
  dsimp [insertAtEndPerm]; simp [ht]

private lemma insertAtEndPerm_mid (n m : ℕ) (hm : m ≤ n) {t : Fin (n + 1)} (ht1 : m ≤ t.1)
    (ht2 : t.1 < n) : (insertAtEndPerm n m hm t).1 = t.1 + 1 := by
  have h1 : ¬ t.1 < m := not_lt_of_ge ht1
  dsimp [insertAtEndPerm]; simp [h1, ht2]

private lemma insertAtEndPerm_last (n m : ℕ) (hm : m ≤ n) {t : Fin (n + 1)} (ht : t.1 = n) :
    (insertAtEndPerm n m hm t).1 = m := by
  have h1 : ¬ t.1 < m := by omega
  have h2 : ¬ t.1 < n := by omega
  dsimp [insertAtEndPerm]; simp [h1, h2]

private def insertPairAtEndPerm (n m : ℕ) (hm : m ≤ n) : Equiv.Perm (Fin (n + 2)) where
  toFun t :=
    if ht1 : t.1 < m then ⟨t.1, by omega⟩
    else if ht2 : t.1 < n then ⟨t.1 + 2, by omega⟩
    else ⟨m + (t.1 - n), by omega⟩
  invFun t :=
    if ht1 : t.1 < m then ⟨t.1, by omega⟩
    else if ht2 : t.1 < m + 2 then ⟨n + (t.1 - m), by omega⟩
    else ⟨t.1 - 2, by omega⟩
  left_inv t := by
    ext; dsimp
    by_cases h1 : t.1 < m
    · simp [h1]
    · by_cases h2 : t.1 < n
      · have h1' : ¬ t.1 + 2 < m := by omega
        have h2' : ¬ t.1 + 2 < m + 2 := by omega
        simp [h1, h2, h1', h2']
      · have h1' : ¬ m + (t.1 - n) < m := by omega
        have h2' : m + (t.1 - n) < m + 2 := by omega
        simp [h1, h2, h1', h2']; omega
  right_inv t := by
    ext; dsimp
    by_cases h1 : t.1 < m
    · simp [h1]
    · by_cases h2 : t.1 < m + 2
      · have h1' : ¬ n + (t.1 - m) < m := by omega
        have h2' : ¬ n + (t.1 - m) < n := by omega
        simp [h1, h2, h1', h2']; omega
      · have h1' : ¬ t.1 - 2 < m := by omega
        have h2' : t.1 - 2 < n := by omega
        simp [h1, h2, h1', h2']; omega

private lemma insertPairAtEndPerm_lt (n m : ℕ) (hm : m ≤ n) {t : Fin (n + 2)} (ht : t.1 < m) :
    (insertPairAtEndPerm n m hm t).1 = t.1 := by
  dsimp [insertPairAtEndPerm]; simp [ht]

private lemma insertPairAtEndPerm_mid (n m : ℕ) (hm : m ≤ n) {t : Fin (n + 2)} (ht1 : m ≤ t.1)
    (ht2 : t.1 < n) : (insertPairAtEndPerm n m hm t).1 = t.1 + 2 := by
  have h1 : ¬ t.1 < m := not_lt_of_ge ht1
  dsimp [insertPairAtEndPerm]; simp [h1, ht2]

private lemma insertPairAtEndPerm_ge (n m : ℕ) (hm : m ≤ n) {t : Fin (n + 2)} (ht : n ≤ t.1) :
    (insertPairAtEndPerm n m hm t).1 = m + (t.1 - n) := by
  have h1 : ¬ t.1 < m := by omega
  have h2 : ¬ t.1 < n := not_lt_of_ge ht
  dsimp [insertPairAtEndPerm]; simp [h1, h2]

/-- Appending an `A₄` factor at the last coordinate maps `F₁(n, q, i, j)` into
`F₁(n + 1, q, i, j + 1)`. -/
theorem funcClassF1_append_elemA4 {n q i j : ℕ} {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ funcClassF1 n q i j) {v₀ : (Fin 1 → Fin q) → ℝ} (hv₀ : v₀ ∈ setA4 q) :
    SimpleGraph.uniformHammingTensorFun f v₀ ∈ funcClassF1 (n + 1) q i (j + 1) := by
  rcases hf with ⟨hij, hn, c, g, h, v, hc, hg, hh, hv, rfl⟩
  let h' : Fin (n + 1 - i - (j + 1)) → (Fin 1 → Fin q) → ℝ :=
    fun s ↦ h (s.cast (by omega))
  let v' : Fin (j + 1 - i) → (Fin 1 → Fin q) → ℝ := fun s ↦
    if hs : s.1 < j - i then v ⟨s.1, hs⟩ else v₀
  refine ⟨by omega, by omega, c, g, h', v', hc, hg, fun s ↦ hh _, fun s ↦ ?_, ?_⟩
  · dsimp [v']; split_ifs with hs
    · exact hv _
    · exact hv₀
  · ext x
    rw [SimpleGraph.uniformHammingTensorFun_apply, funcClassF1_apply, funcClassF1_apply]
    have hp_h :
        ∏ s : Fin (n + 1 - i - (j + 1)), h' s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩) =
          ∏ s : Fin (n - i - j), h s (fun _ ↦ x (Fin.castAdd 1 ⟨2 * i + s.1, by omega⟩)) := by
      refine Finset.prod_equiv (finCongr (by omega : n + 1 - i - (j + 1) = n - i - j))
        (by simp) fun s _ ↦ ?_
      simp [h', Fin.castAdd]
    have hp_v :
        ∏ s : Fin (j + 1 - i), v' s (fun _ ↦ x ⟨2 * i + (n + 1 - i - (j + 1)) + s.1, by omega⟩) =
          (∏ s : Fin (j - i),
            v s (fun _ ↦ x (Fin.castAdd 1 ⟨2 * i + (n - i - j) + s.1, by omega⟩))) *
            v₀ (fun s ↦ x (Fin.natAdd n s)) := by
      let e : Fin (j + 1 - i) ≃ Fin ((j - i) + 1) := finCongr (by omega)
      rw [Fintype.prod_equiv e _ (fun s ↦
        (if hs : s.1 < j - i then v ⟨s.1, hs⟩ else v₀)
          (fun _ ↦ x ⟨2 * i + (n + 1 - i - (j + 1)) + s.1, by omega⟩)) fun s ↦ by
        simp [e, v']]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hlt : (s.castSucc : Fin (j - i + 1)).1 < j - i := s.2
        have hval : (s.castSucc : Fin (j - i + 1)).1 = s.1 := rfl
        simp only [hlt, ↓reduceDIte]
        refine (congrArg (fun idx ↦ v idx _) (Fin.ext hval)).trans ?_
        refine congrArg (v s) (funext fun _ ↦ congrArg x (Fin.ext ?_))
        simp [Fin.castAdd]; omega
      · have hlt : ¬ (Fin.last (j - i)).1 < j - i := Nat.lt_irrefl _
        simp only [hlt, ↓reduceDIte]
        refine congrArg v₀ (funext fun t ↦ congrArg x (Fin.ext ?_))
        rw [Fin.fin_one_eq_zero t]; simp [Fin.natAdd]; omega
    rw [hp_h, hp_v]
    have hp_g :
        ∏ s : Fin i, g s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] =
          ∏ s : Fin i, g s ![x (Fin.castAdd 1 ⟨2 * s.1, by omega⟩),
            x (Fin.castAdd 1 ⟨2 * s.1 + 1, by omega⟩)] := rfl
    rw [hp_g]; ring

/-- Splitting off the last coordinate from `f ∈ F₁(n + 1, q, i, j)` when `i < j` produces
`f' ∈ F₁(n, q, i, j - 1)` and `v₀ ∈ setA4 q` with `f = uniformHammingTensorFun f' v₀`. -/
theorem funcClassF1_split_last_of_lt {n q i j : ℕ} (hij : i < j)
    {f : (Fin (n + 1) → Fin q) → ℝ} (hf : f ∈ funcClassF1 (n + 1) q i j) :
    ∃ f' ∈ funcClassF1 n q i (j - 1), ∃ v₀ ∈ setA4 q,
      f = SimpleGraph.uniformHammingTensorFun f' v₀ := by
  rcases hf with ⟨_, hn, c, g, h, v, hc, hg, hh, hv, rfl⟩
  let h' : Fin (n - i - (j - 1)) → (Fin 1 → Fin q) → ℝ :=
    fun s ↦ h (s.cast (by omega))
  let v' : Fin (j - 1 - i) → (Fin 1 → Fin q) → ℝ :=
    fun s ↦ v ⟨s.1, by omega⟩
  let v₀ : (Fin 1 → Fin q) → ℝ := v ⟨j - 1 - i, by omega⟩
  refine ⟨recastFun (by omega : (2 * i + (n - i - (j - 1))) + (j - 1 - i) = n)
      (c • SimpleGraph.uniformHammingTensorFun
        (SimpleGraph.uniformHammingTensorFun (tensorProdTwo i g)
          (tensorProdOne (n - i - (j - 1)) h'))
        (tensorProdOne (j - 1 - i) v')),
    ⟨by omega, by omega, c, g, h', v', hc, hg, fun s ↦ hh _, fun s ↦ hv _, rfl⟩,
    v₀, hv _, ?_⟩
  ext x
  rw [SimpleGraph.uniformHammingTensorFun_apply, funcClassF1_apply, funcClassF1_apply]
  have hp_h :
      ∏ s : Fin (n + 1 - i - j), h s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩) =
        ∏ s : Fin (n - i - (j - 1)),
          h' s (fun _ ↦ x (Fin.castAdd 1 ⟨2 * i + s.1, by omega⟩)) := by
    refine Finset.prod_equiv (finCongr (by omega : n + 1 - i - j = n - i - (j - 1)))
      (by simp) fun s _ ↦ ?_
    simp [h', Fin.castAdd]
  have hp_v :
      ∏ s : Fin (j - i), v s (fun _ ↦ x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩) =
        (∏ s : Fin (j - 1 - i),
          v' s (fun _ ↦ x (Fin.castAdd 1 ⟨2 * i + (n - i - (j - 1)) + s.1, by omega⟩))) *
          v₀ (fun s ↦ x (Fin.natAdd n s)) := by
    let e : Fin (j - i) ≃ Fin ((j - 1 - i) + 1) := finCongr (by omega)
    rw [Fintype.prod_equiv e _ (fun s ↦
      v ⟨s.1, by omega⟩ (fun _ ↦ x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩)) fun s ↦ by
      simp [e]]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun s _ ↦ ?_
      dsimp only [v']
      refine (congrArg (fun idx ↦ v idx _) (Fin.ext rfl)).trans ?_
      refine congrArg (v ⟨s.1, by omega⟩) (funext fun _ ↦ congrArg x (Fin.ext ?_))
      simp [Fin.castAdd]; omega
    · refine (congrArg (fun idx ↦ v idx _) (Fin.ext rfl)).trans ?_
      refine congrArg (v ⟨j - 1 - i, by omega⟩) (funext fun t ↦ congrArg x (Fin.ext ?_))
      rw [Fin.fin_one_eq_zero t]; simp [Fin.natAdd]; omega
  rw [hp_h, hp_v]
  have hp_g :
      ∏ s : Fin i, g s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] =
        ∏ s : Fin i, g s ![x (Fin.castAdd 1 ⟨2 * s.1, by omega⟩),
          x (Fin.castAdd 1 ⟨2 * s.1 + 1, by omega⟩)] := rfl
  rw [hp_g]; ring

/-- Appending an `A₃` factor at the last coordinate maps `F₁(n, q, i, j)` to a permutation of
`F₁(n + 1, q, i, j)`. -/
theorem funcClassF1_append_elemA3 {n q i j : ℕ} {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ funcClassF1 n q i j) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingTensorFun f (elemA3 q)) σ ∈
        funcClassF1 (n + 1) q i j := by
  rcases hf with ⟨hij, hn, c, g, h, v, hc, hg, hh, hv, rfl⟩
  let m : ℕ := 2 * i + (n - i - j)
  have hm : m ≤ n := by omega
  let σ : Equiv.Perm (Fin (n + 1)) := insertAtEndPerm n m hm
  let h' : Fin (n + 1 - i - j) → (Fin 1 → Fin q) → ℝ := fun s ↦
    if hs : s.1 < n - i - j then h ⟨s.1, hs⟩ else elemA3 q
  let v' : Fin (j - i) → (Fin 1 → Fin q) → ℝ := v
  refine ⟨σ, hij, by omega, c, g, h', v', hc, hg, fun s ↦ ?_, hv, ?_⟩
  · dsimp [h']; split_ifs with hs
    · exact hh _
    · exact rfl
  · ext x
    rw [SimpleGraph.uniformHammingPerm_apply, SimpleGraph.uniformHammingTensorFun_apply,
      funcClassF1_apply, funcClassF1_apply]
    have hp_g :
        ∏ s : Fin i, g s ![x (σ (Fin.castAdd 1 ⟨2 * s.1, by omega⟩)),
            x (σ (Fin.castAdd 1 ⟨2 * s.1 + 1, by omega⟩))] =
          ∏ s : Fin i, g s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      congr 1; refine funext fun t ↦ ?_; fin_cases t
      · refine congrArg x (Fin.ext ?_)
        exact insertAtEndPerm_lt n m hm (by simp [Fin.castAdd, m]; omega)
      · refine congrArg x (Fin.ext ?_)
        exact insertAtEndPerm_lt n m hm (by simp [Fin.castAdd, m]; omega)
    have hp_h :
        (∏ s : Fin (n - i - j),
            h s (fun _ ↦ x (σ (Fin.castAdd 1 ⟨2 * i + s.1, by omega⟩)))) *
            elemA3 q (fun t ↦ x (σ (Fin.natAdd n t))) =
          ∏ s : Fin (n + 1 - i - j), h' s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩) := by
      let e : Fin (n + 1 - i - j) ≃ Fin ((n - i - j) + 1) := finCongr (by omega)
      have hp_eq :
          ∏ s : Fin (n + 1 - i - j), h' s (fun _ ↦ x ⟨2 * i + s.1, by omega⟩) =
            ∏ s : Fin ((n - i - j) + 1),
              h' (e.symm s) (fun _ ↦ x ⟨2 * i + (e.symm s).1, by omega⟩) :=
        Fintype.prod_equiv e _ _ (fun s ↦ by
          dsimp only [e]
          simp only [Equiv.symm_apply_apply])
      rw [hp_eq, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hs' : (e.symm s.castSucc).1 < n - i - j := s.2
        have hval : (e.symm s.castSucc).1 = s.1 := rfl
        change (h s fun _ ↦ x (σ (Fin.castAdd 1 ⟨2 * i + s.1, by omega⟩))) =
          (if hs : (e.symm s.castSucc).1 < n - i - j then h ⟨(e.symm s.castSucc).1, hs⟩
            else elemA3 q) fun _ ↦ x ⟨2 * i + (e.symm s.castSucc).1, by omega⟩
        simp only [hs', ↓reduceDIte]
        refine (congrArg (fun idx ↦ h idx _) (Fin.ext hval.symm)).trans ?_
        refine congrArg (h s) (funext fun _ ↦ congrArg x (Fin.ext ?_))
        rw [insertAtEndPerm_lt n m hm (by simp [Fin.castAdd, m])]
        simp [Fin.castAdd, hval]
      · have hnot : ¬ (e.symm (Fin.last (n - i - j))).1 < n - i - j := by
          simp [e]
        dsimp only [h']
        simp only [hnot, ↓reduceDIte]
        simp [elemA3_apply]
    have hp_v :
        ∏ s : Fin (j - i),
            v s (fun _ ↦ x (σ (Fin.castAdd 1 ⟨2 * i + (n - i - j) + s.1, by omega⟩))) =
          ∏ s : Fin (j - i), v' s (fun _ ↦ x ⟨2 * i + (n + 1 - i - j) + s.1, by omega⟩) := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      refine congrArg (v s) (funext fun _ ↦ congrArg x (Fin.ext ?_))
      rw [insertAtEndPerm_mid n m hm (by simp [Fin.castAdd, m]) (by simp [Fin.castAdd]; omega)]
      simp [Fin.castAdd]; omega
    rw [hp_g, ← hp_h, hp_v]; ring

/-- Appending an `A₁` factor at the last two coordinates produces a permutation of
`F₁(n + 2, q, i + 1, j + 1)`. -/
theorem funcClassF1_append_elemA1 {n q i j : ℕ} {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ funcClassF1 n q i j) {g₀ : (Fin 2 → Fin q) → ℝ} (hg₀ : g₀ ∈ setA1 q) :
    ∃ σ : Equiv.Perm (Fin (n + 2)),
      SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingTensorFun f g₀) σ ∈
        funcClassF1 (n + 2) q (i + 1) (j + 1) := by
  rcases hf with ⟨hij, hn, c, g, h, v, hc, hg, hh, hv, rfl⟩
  have hm : 2 * i ≤ n := by omega
  let σ : Equiv.Perm (Fin (n + 2)) := insertPairAtEndPerm n (2 * i) hm
  let g' : Fin (i + 1) → (Fin 2 → Fin q) → ℝ := Fin.snoc g g₀
  let h' : Fin (n + 2 - (i + 1) - (j + 1)) → (Fin 1 → Fin q) → ℝ :=
    fun s ↦ h (s.cast (by omega))
  let v' : Fin (j + 1 - (i + 1)) → (Fin 1 → Fin q) → ℝ :=
    fun s ↦ v (s.cast (by omega))
  refine ⟨σ, by omega, by omega, c, g', h', v', hc, fun s ↦ ?_,
    fun s ↦ hh _, fun s ↦ hv _, ?_⟩
  · refine Fin.lastCases ?_ (fun t ↦ ?_) s
    · simpa [g'] using hg₀
    · simpa [g'] using hg t
  · ext x
    rw [SimpleGraph.uniformHammingPerm_apply, SimpleGraph.uniformHammingTensorFun_apply,
      funcClassF1_apply, funcClassF1_apply]
    have hp_g :
        (∏ s : Fin i, g s ![x (σ (Fin.castAdd 2 ⟨2 * s.1, by omega⟩)),
            x (σ (Fin.castAdd 2 ⟨2 * s.1 + 1, by omega⟩))]) *
            g₀ (fun s ↦ x (σ (Fin.natAdd n s))) =
          ∏ s : Fin (i + 1), g' s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        simp only [g', Fin.snoc_castSucc]
        congr 1; refine funext fun t ↦ ?_; fin_cases t
        · refine congrArg x (Fin.ext ?_)
          exact insertPairAtEndPerm_lt n (2 * i) hm (by simp [Fin.castAdd])
        · refine congrArg x (Fin.ext ?_)
          exact insertPairAtEndPerm_lt n (2 * i) hm (by simp [Fin.castAdd]; omega)
      · simp only [g', Fin.snoc_last]
        congr 1; refine funext fun t ↦ ?_; fin_cases t
        · refine congrArg x (Fin.ext ?_)
          rw [insertPairAtEndPerm_ge n (2 * i) hm (by simp [Fin.natAdd])]
          simp [Fin.natAdd]
        · refine congrArg x (Fin.ext ?_)
          rw [insertPairAtEndPerm_ge n (2 * i) hm (by simp [Fin.natAdd])]
          simp [Fin.natAdd]
    have hp_h :
        ∏ s : Fin (n - i - j),
            h s (fun _ ↦ x (σ (Fin.castAdd 2 ⟨2 * i + s.1, by omega⟩))) =
          ∏ s : Fin (n + 2 - (i + 1) - (j + 1)),
            h' s (fun _ ↦ x ⟨2 * (i + 1) + s.1, by omega⟩) := by
      refine Finset.prod_equiv (finCongr (by omega : n - i - j = n + 2 - (i + 1) - (j + 1)))
        (by simp) fun s _ ↦ ?_
      refine (congrArg (fun idx ↦ h idx _) (Fin.ext rfl)).trans ?_
      refine congrArg (h _) (funext fun _ ↦ congrArg x (Fin.ext ?_))
      rw [insertPairAtEndPerm_mid n (2 * i) hm (by simp [Fin.castAdd])
        (by simp [Fin.castAdd]; omega)]
      simp [Fin.castAdd]; omega
    have hp_v :
        ∏ s : Fin (j - i),
            v s (fun _ ↦ x (σ (Fin.castAdd 2 ⟨2 * i + (n - i - j) + s.1, by omega⟩))) =
          ∏ s : Fin (j + 1 - (i + 1)),
            v' s (fun _ ↦ x ⟨2 * (i + 1) + (n + 2 - (i + 1) - (j + 1)) + s.1, by omega⟩) := by
      refine Finset.prod_equiv (finCongr (by omega : j - i = j + 1 - (i + 1)))
        (by simp) fun s _ ↦ ?_
      refine (congrArg (fun idx ↦ v idx _) (Fin.ext rfl)).trans ?_
      refine congrArg (v _) (funext fun _ ↦ congrArg x (Fin.ext ?_))
      rw [insertPairAtEndPerm_mid n (2 * i) hm (by simp [Fin.castAdd]; omega)
        (by simp [Fin.castAdd]; omega)]
      simp [Fin.castAdd]; omega
    rw [← hp_g, hp_h, hp_v]; ring

/-- Appending an `A₄` factor at the last coordinate maps `F₂(n, q, i, j)` into
`F₂(n + 1, q, i, j + 1)`. -/
theorem funcClassF2_append_elemA4 {n q i j : ℕ} {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ funcClassF2 n q i j) {v₀ : (Fin 1 → Fin q) → ℝ} (hv₀ : v₀ ∈ setA4 q) :
    SimpleGraph.uniformHammingTensorFun f v₀ ∈ funcClassF2 (n + 1) q i (j + 1) := by
  rcases hf with ⟨hij, hjn, hn, c, g, h, v, hc, hg, hh, hv, rfl⟩
  let g' : Fin (n + 1 - (j + 1)) → (Fin 2 → Fin q) → ℝ :=
    fun s ↦ g (s.cast (by omega))
  let h' : Fin (i + (j + 1) - (n + 1)) → (Fin 1 → Fin q) → ℝ :=
    fun s ↦ h (s.cast (by omega))
  let v' : Fin (j + 1 - i) → (Fin 1 → Fin q) → ℝ := fun s ↦
    if hs : s.1 < j - i then v ⟨s.1, hs⟩ else v₀
  refine ⟨by omega, by omega, by omega, c, g', h', v', hc, fun s ↦ hg _, fun s ↦ hh _,
    fun s ↦ ?_, ?_⟩
  · dsimp [v']; split_ifs with hs
    · exact hv _
    · exact hv₀
  · ext x
    rw [SimpleGraph.uniformHammingTensorFun_apply, funcClassF2_apply, funcClassF2_apply]
    have hp_g :
        ∏ s : Fin (n + 1 - (j + 1)), g' s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] =
          ∏ s : Fin (n - j), g s ![x (Fin.castAdd 1 ⟨2 * s.1, by omega⟩),
            x (Fin.castAdd 1 ⟨2 * s.1 + 1, by omega⟩)] := by
      refine Finset.prod_equiv (finCongr (by omega : n + 1 - (j + 1) = n - j))
        (by simp) fun s _ ↦ ?_
      refine (congrArg (fun idx ↦ g idx _) (Fin.ext rfl)).trans ?_
      rfl
    have hp_h :
        ∏ s : Fin (i + (j + 1) - (n + 1)),
            h' s (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + s.1, by omega⟩) =
          ∏ s : Fin (i + j - n),
            h s (fun _ ↦ x (Fin.castAdd 1 ⟨2 * (n - j) + s.1, by omega⟩)) := by
      refine Finset.prod_equiv (finCongr (by omega : i + (j + 1) - (n + 1) = i + j - n))
        (by simp) fun s _ ↦ ?_
      refine (congrArg (fun idx ↦ h idx _) (Fin.ext rfl)).trans ?_
      refine congrArg (h _) (funext fun _ ↦ congrArg x (Fin.ext ?_))
      simp [Fin.castAdd]
    have hp_v :
        ∏ s : Fin (j + 1 - i),
            v' s (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + (i + (j + 1) - (n + 1)) + s.1, by omega⟩) =
          (∏ s : Fin (j - i),
            v s (fun _ ↦ x (Fin.castAdd 1 ⟨2 * (n - j) + (i + j - n) + s.1, by omega⟩))) *
            v₀ (fun s ↦ x (Fin.natAdd n s)) := by
      let e : Fin (j + 1 - i) ≃ Fin ((j - i) + 1) := finCongr (by omega)
      rw [Fintype.prod_equiv e _ (fun s ↦
        (if hs : s.1 < j - i then v ⟨s.1, hs⟩ else v₀)
          (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + (i + (j + 1) - (n + 1)) + s.1, by omega⟩)) fun s ↦ by
        simp [e, v']]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hlt : (s.castSucc : Fin (j - i + 1)).1 < j - i := s.2
        have hval : (s.castSucc : Fin (j - i + 1)).1 = s.1 := rfl
        simp only [hlt, ↓reduceDIte]
        refine (congrArg (fun idx ↦ v idx _) (Fin.ext hval)).trans ?_
        refine congrArg (v s) (funext fun _ ↦ congrArg x (Fin.ext ?_))
        simp [Fin.castAdd]; omega
      · have hlt : ¬ (Fin.last (j - i)).1 < j - i := Nat.lt_irrefl _
        simp only [hlt, ↓reduceDIte]
        refine congrArg v₀ (funext fun t ↦ congrArg x (Fin.ext ?_))
        rw [Fin.fin_one_eq_zero t]; simp [Fin.natAdd]; omega
    rw [hp_g, hp_h, hp_v]; ring

/-- Appending an `A₂` factor at the last coordinate maps `F₂(n, q, i, j)` into a permutation of
`F₂(n + 1, q, i + 1, j + 1)`. -/
theorem funcClassF2_append_elemA2 {n q i j : ℕ} {f : (Fin n → Fin q) → ℝ}
    (hf : f ∈ funcClassF2 n q i j) {h₀ : (Fin 1 → Fin q) → ℝ} (hh₀ : h₀ ∈ setA2 q) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingTensorFun f h₀) σ ∈
        funcClassF2 (n + 1) q (i + 1) (j + 1) := by
  rcases hf with ⟨hij, hjn, hn, c, g, h, v, hc, hg, hh, hv, rfl⟩
  let m : ℕ := 2 * (n - j) + (i + j - n)
  have hm : m ≤ n := by omega
  let σ : Equiv.Perm (Fin (n + 1)) := insertAtEndPerm n m hm
  let g' : Fin (n + 1 - (j + 1)) → (Fin 2 → Fin q) → ℝ :=
    fun s ↦ g (s.cast (by omega))
  let h' : Fin (i + 1 + (j + 1) - (n + 1)) → (Fin 1 → Fin q) → ℝ := fun s ↦
    if hs : s.1 < i + j - n then h ⟨s.1, hs⟩ else h₀
  let v' : Fin (j + 1 - (i + 1)) → (Fin 1 → Fin q) → ℝ :=
    fun s ↦ v (s.cast (by omega))
  refine ⟨σ, by omega, by omega, by omega, c, g', h', v', hc, fun s ↦ hg _, fun s ↦ ?_,
    fun s ↦ hv _, ?_⟩
  · dsimp [h']; split_ifs with hs
    · exact hh _
    · exact hh₀
  · ext x
    rw [SimpleGraph.uniformHammingPerm_apply, SimpleGraph.uniformHammingTensorFun_apply,
      funcClassF2_apply, funcClassF2_apply]
    have hp_g :
        ∏ s : Fin (n - j), g s ![x (σ (Fin.castAdd 1 ⟨2 * s.1, by omega⟩)),
            x (σ (Fin.castAdd 1 ⟨2 * s.1 + 1, by omega⟩))] =
          ∏ s : Fin (n + 1 - (j + 1)),
            g' s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] := by
      refine Finset.prod_equiv (finCongr (by omega : n - j = n + 1 - (j + 1)))
        (by simp) fun s _ ↦ ?_
      refine (congrArg (fun idx ↦ g idx _) (Fin.ext rfl)).trans ?_
      congr 1; refine funext fun t ↦ ?_; fin_cases t
      · refine congrArg x (Fin.ext ?_)
        exact insertAtEndPerm_lt n m hm (by simp [Fin.castAdd, m]; omega)
      · refine congrArg x (Fin.ext ?_)
        exact insertAtEndPerm_lt n m hm (by simp [Fin.castAdd, m]; omega)
    have hp_h :
        (∏ s : Fin (i + j - n),
            h s (fun _ ↦ x (σ (Fin.castAdd 1 ⟨2 * (n - j) + s.1, by omega⟩)))) *
            h₀ (fun s ↦ x (σ (Fin.natAdd n s))) =
          ∏ s : Fin (i + 1 + (j + 1) - (n + 1)),
            h' s (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + s.1, by omega⟩) := by
      let e : Fin (i + 1 + (j + 1) - (n + 1)) ≃ Fin ((i + j - n) + 1) := finCongr (by omega)
      have hp_eq :
          ∏ s : Fin (i + 1 + (j + 1) - (n + 1)),
              h' s (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + s.1, by omega⟩) =
            ∏ s : Fin ((i + j - n) + 1),
              h' (e.symm s) (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + (e.symm s).1, by omega⟩) :=
        Fintype.prod_equiv e _ _ (fun s ↦ by
          dsimp only [e]
          simp only [Equiv.symm_apply_apply])
      rw [hp_eq, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hs' : (e.symm s.castSucc).1 < i + j - n := s.2
        have hval : (e.symm s.castSucc).1 = s.1 := rfl
        change (h s fun _ ↦ x (σ (Fin.castAdd 1 ⟨2 * (n - j) + s.1, by omega⟩))) =
          (if hs : (e.symm s.castSucc).1 < i + j - n then h ⟨(e.symm s.castSucc).1, hs⟩ else h₀)
            fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + (e.symm s.castSucc).1, by omega⟩
        simp only [hs', ↓reduceDIte]
        refine (congrArg (fun idx ↦ h idx _) (Fin.ext hval.symm)).trans ?_
        refine congrArg (h s) (funext fun _ ↦ congrArg x (Fin.ext ?_))
        rw [insertAtEndPerm_lt n m hm (by simp [Fin.castAdd, m])]
        simp [Fin.castAdd, hval]
      · have hnot : ¬ (e.symm (Fin.last (i + j - n))).1 < i + j - n := by
          simp [e]
        dsimp only [h']
        simp only [hnot, ↓reduceDIte]
        refine congrArg h₀ (funext fun t ↦ congrArg x (Fin.ext ?_))
        rw [Fin.fin_one_eq_zero t]
        rw [insertAtEndPerm_last n m hm (by simp [Fin.natAdd])]
        simp [m]; omega
    have hp_v :
        ∏ s : Fin (j - i),
            v s (fun _ ↦ x (σ (Fin.castAdd 1 ⟨2 * (n - j) + (i + j - n) + s.1, by omega⟩))) =
          ∏ s : Fin (j + 1 - (i + 1)),
            v' s (fun _ ↦
              x ⟨2 * (n + 1 - (j + 1)) + (i + 1 + (j + 1) - (n + 1)) + s.1, by omega⟩) := by
      refine Finset.prod_equiv (finCongr (by omega : j - i = j + 1 - (i + 1)))
        (by simp) fun s _ ↦ ?_
      refine (congrArg (fun idx ↦ v idx _) (Fin.ext rfl)).trans ?_
      refine congrArg (v _) (funext fun _ ↦ congrArg x (Fin.ext ?_))
      rw [insertAtEndPerm_mid n m hm (by simp [Fin.castAdd, m]) (by simp [Fin.castAdd]; omega)]
      simp [Fin.castAdd]; omega
    rw [hp_g, ← hp_h, hp_v]; ring

/-- At the boundary `n = i + j` (with `i ≤ j`), appending an `A₂` factor maps `F₁(n, q, i, j)`
to a permutation of `F₂(n + 1, q, i + 1, j + 1)`. -/
theorem funcClassF1_append_elemA2_boundary {n q i j : ℕ} (hn : i + j = n)
    {f : (Fin n → Fin q) → ℝ} (hf : f ∈ funcClassF1 n q i j)
    {h₀ : (Fin 1 → Fin q) → ℝ} (hh₀ : h₀ ∈ setA2 q) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingTensorFun f h₀) σ ∈
        funcClassF2 (n + 1) q (i + 1) (j + 1) := by
  rcases hf with ⟨hij, _, c, g, _, v, hc, hg, _, hv, rfl⟩
  let m : ℕ := 2 * i
  have hm : m ≤ n := by omega
  let σ : Equiv.Perm (Fin (n + 1)) := insertAtEndPerm n m hm
  let g' : Fin (n + 1 - (j + 1)) → (Fin 2 → Fin q) → ℝ :=
    fun s ↦ g (s.cast (by omega))
  let h' : Fin (i + 1 + (j + 1) - (n + 1)) → (Fin 1 → Fin q) → ℝ := fun _ ↦ h₀
  let v' : Fin (j + 1 - (i + 1)) → (Fin 1 → Fin q) → ℝ :=
    fun s ↦ v (s.cast (by omega))
  refine ⟨σ, by omega, by omega, by omega, c, g', h', v', hc, fun s ↦ hg _, fun _ ↦ hh₀,
    fun s ↦ hv _, ?_⟩
  ext x
  rw [SimpleGraph.uniformHammingPerm_apply, SimpleGraph.uniformHammingTensorFun_apply,
    funcClassF1_apply, funcClassF2_apply]
  have hp_g :
      ∏ s : Fin i, g s ![x (σ (Fin.castAdd 1 ⟨2 * s.1, by omega⟩)),
          x (σ (Fin.castAdd 1 ⟨2 * s.1 + 1, by omega⟩))] =
        ∏ s : Fin (n + 1 - (j + 1)),
          g' s ![x ⟨2 * s.1, by omega⟩, x ⟨2 * s.1 + 1, by omega⟩] := by
    refine Finset.prod_equiv (finCongr (by omega : i = n + 1 - (j + 1)))
      (by simp) fun s _ ↦ ?_
    refine (congrArg (fun idx ↦ g idx _) (Fin.ext rfl)).trans ?_
    congr 1; refine funext fun t ↦ ?_; fin_cases t
    · refine congrArg x (Fin.ext ?_)
      exact insertAtEndPerm_lt n m hm (by simp [Fin.castAdd, m])
    · refine congrArg x (Fin.ext ?_)
      have hsi : s.1 < i := by have hs := s.2; omega
      have hlt : (Fin.castAdd 1 ⟨2 * s.1 + 1, by omega⟩ : Fin (n + 1)).1 < m := by
        simp [Fin.castAdd, m]; omega
      exact insertAtEndPerm_lt n m hm hlt
  have hp_h0 : ∀ (hf_any : Fin (n - i - j) → (Fin 1 → Fin q) → ℝ),
      ∏ s : Fin (n - i - j),
        hf_any s (fun _ ↦ x (σ (Fin.castAdd 1 ⟨2 * i + s.1, by have := s.2; omega⟩))) = 1 :=
    fun _ ↦ by
      have hempty : IsEmpty (Fin (n - i - j)) := ⟨fun s ↦ by have := s.2; omega⟩
      exact Finset.prod_eq_one fun s _ ↦ (hempty.false s).elim
  have hp_h1 :
      h₀ (fun s ↦ x (σ (Fin.natAdd n s))) =
        ∏ s : Fin (i + 1 + (j + 1) - (n + 1)),
          h' s (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + s.1, by omega⟩) := by
    let e : Fin (i + 1 + (j + 1) - (n + 1)) ≃ Fin 1 := finCongr (by omega)
    have hp_eq :
        ∏ s : Fin (i + 1 + (j + 1) - (n + 1)),
            h' s (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + s.1, by omega⟩) =
          ∏ s : Fin 1,
            h' (e.symm s) (fun _ ↦ x ⟨2 * (n + 1 - (j + 1)) + (e.symm s).1, by omega⟩) :=
      Fintype.prod_equiv e _ _ (fun s ↦ by
        dsimp only [e]
        simp only [Equiv.symm_apply_apply])
    rw [hp_eq, Fin.prod_univ_one]
    dsimp only [h']
    refine congrArg h₀ (funext fun t ↦ congrArg x (Fin.ext ?_))
    rw [Fin.fin_one_eq_zero t]
    rw [insertAtEndPerm_last n m hm (by simp [Fin.natAdd])]
    simp [m]; omega
  have hp_v :
      ∏ s : Fin (j - i),
          v s (fun _ ↦ x (σ (Fin.castAdd 1 ⟨2 * i + (n - i - j) + s.1, by omega⟩))) =
        ∏ s : Fin (j + 1 - (i + 1)),
          v' s (fun _ ↦
            x ⟨2 * (n + 1 - (j + 1)) + (i + 1 + (j + 1) - (n + 1)) + s.1, by omega⟩) := by
    refine Finset.prod_equiv (finCongr (by omega : j - i = j + 1 - (i + 1)))
      (by simp) fun s _ ↦ ?_
    refine (congrArg (fun idx ↦ v idx _) (Fin.ext rfl)).trans ?_
    refine congrArg (v _) (funext fun _ ↦ congrArg x (Fin.ext ?_))
    have hge : m ≤ (Fin.castAdd 1 ⟨2 * i + (n - i - j) + s.1, by omega⟩ : Fin (n + 1)).1 := by
      change 2 * i ≤ 2 * i + (n - i - j) + s.1
      omega
    rw [insertAtEndPerm_mid n m hm hge (by simp [Fin.castAdd]; omega)]
    simp [Fin.castAdd]; omega
  rw [hp_g, hp_h0, hp_h1, hp_v, mul_one]; ring

/-- Equivalence between `F₁(n, q, i, j)` and permutations on `F₁`: `F₁` is invariant under
coordinate permutations when quantified existentially as `∃ σ, f_σ ∈ F₁(n, q, i, j)`. -/
theorem funcClassF1_perm_of_exists_perm {n q i j : ℕ} {f : (Fin n → Fin q) → ℝ}
    (σ τ : Equiv.Perm (Fin n)) (h : SimpleGraph.uniformHammingPerm f σ ∈ funcClassF1 n q i j) :
    SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingPerm f τ) (σ * τ⁻¹) ∈
      funcClassF1 n q i j := by
  rwa [SimpleGraph.uniformHammingPerm_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Permutation invariance for `F₂(n, q, i, j)`. -/
theorem funcClassF2_perm_of_exists_perm {n q i j : ℕ} {f : (Fin n → Fin q) → ℝ}
    (σ τ : Equiv.Perm (Fin n)) (h : SimpleGraph.uniformHammingPerm f σ ∈ funcClassF2 n q i j) :
    SimpleGraph.uniformHammingPerm (SimpleGraph.uniformHammingPerm f τ) (σ * τ⁻¹) ∈
      funcClassF2 n q i j := by
  rwa [SimpleGraph.uniformHammingPerm_mul, mul_assoc, inv_mul_cancel, mul_one]

end Classes

end Papers.arxiv_1807_09139

