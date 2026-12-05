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
public import Papers.toc_v014a016.Circuits
public import Papers.toc_v014a016.DepthThree
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted Skewed Partials and Low-Support Depth-Four Lower Bounds (Section 7, Theorem 1.9)

This module formalizes Section 7 and Theorem 1.9 of Kayal, Saha, and Tavenas,
*On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree*
(`toc-v014a016`, `doi:10.4086/toc.2018.v014a016`).

## Main definitions

* `Papers.toc_v014a016.sspSpace`, `Papers.toc_v014a016.sspComplexity`: shifted skewed partials
  subspace and dimension `SSP_{ℓ, Y, k}(f) = dim(z^{≤ ℓ} · σ_Y(∂_Y^{=k} f))` (Definition 7.2).
* `Papers.toc_v014a016.SSPVar`, `Papers.toc_v014a016.sspHardPoly`: the explicit polynomial
  family `F_{n, α, k, e}` specializing to `F_{n, d, k}` (`e = 1`, Eq. (7.17)) and `F_{n, k, r, α}`
  (`e = r`, Eq. (7.27)).

## Main results

* `Papers.toc_v014a016.sspComplexity_add_le`: **Proposition 7.3** (sub-additivity of `SSP`).
* `Papers.toc_v014a016.sspComplexity_depthFour_le`: **Lemma 7.4** (`SSP` upper bound for
  multi-`r`-ic `ΣΠΣΠ^{τ}` circuits).
* `Papers.toc_v014a016.exists_hamming_packing`: **Claim 7.10** (greedy Hamming-distance packing).
* `Papers.toc_v014a016.sspComplexity_sspHardPoly_ge`: **Lemma 7.5 / Lemma 7.9 / Eq. (7.30)**
  (unified `SSP` lower bound via Bonferroni inclusion-exclusion).
* `Papers.toc_v014a016.claim_7_7`: **Claim 7.7** (second-term domination bound).
* `Papers.toc_v014a016.theorem_7_6`: **Theorem 7.6** (low-support multi-`r`-ic `ΣΠΣΠ^{τ}` lower
  bound for `F_{n, d, k}`).
* `Papers.toc_v014a016.theorem_7_8`: **Theorem 7.8** (`2^Ω(N / τ)` lower bound + small `ΠΣΠ`
  upper bound for `F_{N, r}`).
* `Papers.toc_v014a016.theorem_1_9`: **Theorem 1.9** (`2^Ω(N)` multi-`r`-ic `ΣΠΣ` lower bound +
  small `ΠΣΠ` upper bound).
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Section 7.1: Shifted Skewed Partials (`SSP`) and Proposition 7.3 -/

section SSPDef

variable {K σ : Type*}

/-- The shifted skewed partials subspace `span_K(z^{≤ ℓ} · σ_Y(∂_Y^{=k} f))` (Definition 7.2). -/
@[expose] noncomputable def sspSpace (K : Type*) [Field K] [DecidableEq σ] (Y : Set σ)
    (Z : Finset σ) (ℓ k : ℕ) (f : MvPolynomial σ K) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K { p : MvPolynomial σ K |
    ∃ (e : σ →₀ ℕ) (α : Fin k → Y),
      e ∈ expVectorsLe Z ℓ ∧
      p = monomial e 1 * zeroOut K Y (iteratedPDeriv (fun t ↦ (α t).1) f) }

/-- The shifted skewed partials complexity `SSP_{ℓ, Y, k}(f)` (Definition 7.2). -/
@[expose] noncomputable def sspComplexity (K : Type*) [Field K] [DecidableEq σ] (Y : Set σ)
    (Z : Finset σ) (ℓ k : ℕ) (f : MvPolynomial σ K) : ℕ :=
  Module.finrank K (sspSpace K Y Z ℓ k f)

/-- `sspSpace` is finite-dimensional whenever the variable type `σ` is finite. -/
theorem sspSpace_finite [Field K] [Finite σ] [DecidableEq σ] (Y : Set σ) (Z : Finset σ) (ℓ k : ℕ)
    (f : MvPolynomial σ K) :
    Module.Finite K (sspSpace K Y Z ℓ k f) := by
  have hfin : ({ p : MvPolynomial σ K |
      ∃ (e : σ →₀ ℕ) (α : Fin k → Y),
        e ∈ expVectorsLe Z ℓ ∧
        p = monomial e 1 * zeroOut K Y (iteratedPDeriv (fun t ↦ (α t).1) f) }).Finite := by
    have hsub : { p : MvPolynomial σ K |
        ∃ (e : σ →₀ ℕ) (α : Fin k → Y),
          e ∈ expVectorsLe Z ℓ ∧
          p = monomial e 1 * zeroOut K Y (iteratedPDeriv (fun t ↦ (α t).1) f) } ⊆
        Set.range (fun q : (expVectorsLe Z ℓ) × (Fin k → Y) ↦
          monomial q.1.1 1 * zeroOut K Y (iteratedPDeriv (fun t ↦ (q.2 t).1) f)) := by
      rintro p ⟨e, α, he, rfl⟩
      exact ⟨(⟨e, he⟩, α), rfl⟩
    exact (Set.finite_range _).subset hsub
  exact Module.Finite.span_of_finite K hfin

/-- The `SSP` subspace of `0` is `⊥`. -/
@[simp] theorem sspSpace_zero [Field K] [DecidableEq σ] (Y : Set σ) (Z : Finset σ) (ℓ k : ℕ) :
    sspSpace K Y Z ℓ k (0 : MvPolynomial σ K) = ⊥ := by
  rw [sspSpace, Submodule.span_eq_bot]
  rintro _ ⟨e, α, _, rfl⟩
  simp

/-- The `SSP` complexity of `0` is `0`. -/
@[simp] theorem sspComplexity_zero [Field K] [DecidableEq σ] (Y : Set σ) (Z : Finset σ)
    (ℓ k : ℕ) :
    sspComplexity K Y Z ℓ k (0 : MvPolynomial σ K) = 0 := by
  rw [sspComplexity, sspSpace_zero, finrank_bot]

/-- Scalar multiplication does not enlarge `sspSpace`. -/
theorem sspSpace_C_mul_le [Field K] [DecidableEq σ] (Y : Set σ) (Z : Finset σ) (ℓ k : ℕ) (c : K)
    (f : MvPolynomial σ K) :
    sspSpace K Y Z ℓ k (C c * f) ≤ sspSpace K Y Z ℓ k f := by
  rw [sspSpace, Submodule.span_le]
  rintro _ ⟨e, α, he, rfl⟩
  have hsmul : C c * f = c • f := by rw [smul_eq_C_mul]
  rw [hsmul, map_smul, map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨e, α, he, rfl⟩)

/-- Sub-additivity of `sspSpace`. -/
theorem sspSpace_add_le [Field K] [DecidableEq σ] (Y : Set σ) (Z : Finset σ) (ℓ k : ℕ)
    (g h : MvPolynomial σ K) :
    sspSpace K Y Z ℓ k (g + h) ≤ sspSpace K Y Z ℓ k g ⊔ sspSpace K Y Z ℓ k h := by
  rw [sspSpace, Submodule.span_le]
  rintro _ ⟨e, α, he, rfl⟩
  rw [map_add, map_add, mul_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨e, α, he, rfl⟩)
    (Submodule.subset_span ⟨e, α, he, rfl⟩)

/-- **Proposition 7.3**: sub-additivity of `SSP` complexity. -/
theorem sspComplexity_add_le [Field K] [Finite σ] [DecidableEq σ] (Y : Set σ) (Z : Finset σ)
    (ℓ k : ℕ) (g h : MvPolynomial σ K) :
    sspComplexity K Y Z ℓ k (g + h) ≤ sspComplexity K Y Z ℓ k g + sspComplexity K Y Z ℓ k h := by
  have : Module.Finite K (sspSpace K Y Z ℓ k g) := sspSpace_finite Y Z ℓ k g
  have : Module.Finite K (sspSpace K Y Z ℓ k h) := sspSpace_finite Y Z ℓ k h
  have hmono := Submodule.finrank_mono (sspSpace_add_le Y Z ℓ k g h)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (sspSpace K Y Z ℓ k g) (sspSpace K Y Z ℓ k h)
  rw [sspComplexity, sspComplexity, sspComplexity]
  omega

/-- Sub-additivity of `sspComplexity` over finite sums. -/
theorem sspComplexity_sum_le [Field K] [Finite σ] [DecidableEq σ] {ι : Type*} (Y : Set σ)
    (Z : Finset σ) (ℓ k : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ K) :
    sspComplexity K Y Z ℓ k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sspComplexity K Y Z ℓ k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sspComplexity_add_le Y Z ℓ k (f a) _).trans (Nat.add_le_add_left ih _)

end SSPDef

/-! ### Section 7.2: Upper Bound for Multi-r-ic Low-Support Depth-Four Circuits (Lemma 7.4) -/

section Lemma74

variable {K σ : Type*}

/-- Any polynomial of `Z`-degree at most `B` lies in the `K`-span of
`{ monomial e 1 * q | e ∈ expVectorsLe Z B, q ∈ supported K Y }` (when `Y = Zᶜ`). -/
private theorem mem_span_expVectorsLe_mul_supported [Field K] [DecidableEq σ] {Y : Set σ}
    {Z : Finset σ} (hpart : ∀ v, v ∈ Y ↔ v ∉ Z) {B : ℕ} {f : MvPolynomial σ K}
    (hf : zDegree (Z : Set σ) f ≤ B) :
    f ∈ Submodule.span K { p : MvPolynomial σ K |
      ∃ e ∈ expVectorsLe Z B, ∃ q ∈ MvPolynomial.supported K Y, p = monomial e 1 * q } := by
  classical
  rw [MvPolynomial.as_sum f]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  let mZ : σ →₀ ℕ := m.filter fun v ↦ v ∈ Z
  let mY : σ →₀ ℕ := m.filter fun v ↦ v ∉ Z
  have hm_eq : m = mZ + mY := by
    ext v
    simp only [Finsupp.add_apply, mZ, mY, Finsupp.filter_apply]
    by_cases hv : v ∈ Z <;> simp [hv]
  have hmZ_mem : mZ ∈ expVectorsLe Z B := by
    rw [mem_expVectorsLe_iff]
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · simp only [mZ, Finsupp.filter_apply] at hv
      by_contra hnot; simp [hnot] at hv
    · have hle := (sum_filter_le_zDegree hm).trans hf
      have hsum : mZ.sum (fun _ k ↦ k) = m.sum (fun i k ↦ if i ∈ Z then k else 0) := by
        rw [Finsupp.sum, Finsupp.sum]
        have hsub : mZ.support ⊆ m.support := fun v hv ↦ by
          rw [Finsupp.mem_support_iff] at hv ⊢
          simp only [mZ, Finsupp.filter_apply] at hv
          split_ifs at hv
          · exact hv
          · exact absurd rfl hv
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvZ : v ∈ Z := by
            have hne := Finsupp.mem_support_iff.mp hv
            simp only [mZ, Finsupp.filter_apply] at hne
            by_contra hnot; simp [hnot] at hne
          simp [mZ, hvZ]
        · intro v _ hvnot
          have h0 : mZ v = 0 := Finsupp.notMem_support_iff.mp hvnot
          simp only [mZ, Finsupp.filter_apply] at h0
          by_cases hvZ : v ∈ Z
          · simp [hvZ] at h0; simp [hvZ, h0]
          · simp [hvZ]
      omega
  have hmY_supp : monomial mY (f.coeff m) ∈ MvPolynomial.supported K Y := by
    rw [MvPolynomial.mem_supported]
    intro v hv
    obtain ⟨e, he, hve⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp (Finset.mem_coe.mp hv)
    have heq : e = mY := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    subst heq
    have hne := Finsupp.mem_support_iff.mp hve
    simp only [mY, Finsupp.filter_apply] at hne
    rw [hpart v]
    intro hvZ; simp [hvZ] at hne
  refine Submodule.subset_span ⟨mZ, hmZ_mem, monomial mY (f.coeff m), hmY_supp, ?_⟩
  rw [MvPolynomial.monomial_mul_monomial, one_mul, ← hm_eq]

/-- Greedy factor-merging step for Lemma 7.4: any list of polynomials each of `Z`-degree at most
`B` and total `Z`-degree at most `M` can be merged (by multiplying pairs whose combined `Z`-degree
is at most `B`) into a list with the same product, each factor of `Z`-degree at most `B`, and
pairwise sums exceeding `B` (hence length `≤ max 1 (2 * M / B)` when `1 ≤ B`). -/
private theorem merge_low_zDegree_factors [CommSemiring K] (Z : Set σ) (B : ℕ) :
    ∀ (L : List (MvPolynomial σ K)),
      (∀ q ∈ L, zDegree Z q ≤ B) →
      ∃ L' : List (MvPolynomial σ K),
        L'.prod = L.prod ∧
        (∀ q ∈ L', zDegree Z q ≤ B) ∧
        (L'.map (zDegree Z)).sum ≤ (L.map (zDegree Z)).sum ∧
        ∀ i j : Fin L'.length, i ≠ j → B < zDegree Z (L'.get i) + zDegree Z (L'.get j) := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind len ih =>
    intro hB
    by_cases hex : ∃ (i j : Fin L.length), i < j ∧ zDegree Z (L.get i) + zDegree Z (L.get j) ≤ B
    · obtain ⟨i, j, hij, hsum⟩ := hex
      -- Remove indices `i < j` and cons their product `L[i] * L[j]`.
      let rest : List (MvPolynomial σ K) := (L.eraseIdx j.val).eraseIdx i.val
      let L1 : List (MvPolynomial σ K) := (L.get i * L.get j) :: rest
      have hL1_len : L1.length < len := by
        have h1 : (L.eraseIdx j.val).length = L.length - 1 := List.length_eraseIdx_of_lt j.isLt
        have hi_lt : i.val < (L.eraseIdx j.val).length := by omega
        have h2 : rest.length = (L.eraseIdx j.val).length - 1 := List.length_eraseIdx_of_lt hi_lt
        simp only [L1, List.length_cons]
        omega
      -- Helper: product and sum of a list split at an index `k`.
      have hprod_erase : ∀ (M : List (MvPolynomial σ K)) (k : Fin M.length),
          M.prod = M.get k * (M.eraseIdx k.val).prod := by
        intro M
        induction M with
        | nil => intro k; exact k.elim0
        | cons x xs ihM =>
          intro k
          refine Fin.cases ?_ (fun k' ↦ ?_) k
          · simp
          · simp only [List.prod_cons, List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ,
              List.eraseIdx_cons_succ]
            have hrec := ihM k'
            simp only [List.get_eq_getElem] at hrec
            rw [hrec]; ring
      have hsum_erase : ∀ (M : List (MvPolynomial σ K)) (k : Fin M.length),
          (M.map (zDegree Z)).sum =
            zDegree Z (M.get k) + ((M.eraseIdx k.val).map (zDegree Z)).sum := by
        intro M
        induction M with
        | nil => intro k; exact k.elim0
        | cons x xs ihM =>
          intro k
          refine Fin.cases ?_ (fun k' ↦ ?_) k
          · simp
          · simp only [List.map_cons, List.sum_cons, List.get_eq_getElem, List.getElem_cons_succ,
              Fin.val_succ, List.eraseIdx_cons_succ]
            have hrec := ihM k'
            simp only [List.get_eq_getElem] at hrec
            omega
      have hi_lt : i.val < (L.eraseIdx j.val).length := by
        rw [List.length_eraseIdx_of_lt j.isLt]; omega
      have hget_i : (L.eraseIdx j.val).get ⟨i.val, hi_lt⟩ = L.get i := by
        simp only [List.get_eq_getElem]
        exact List.getElem_eraseIdx_of_lt hi_lt hij
      have hL1_prod : L1.prod = L.prod := by
        rw [hprod_erase L j, hprod_erase (L.eraseIdx j.val) ⟨i.val, hi_lt⟩, hget_i]
        simp only [L1, rest, List.prod_cons]
        ring
      have hL1_sum : (L1.map (zDegree Z)).sum ≤ (L.map (zDegree Z)).sum := by
        rw [hsum_erase L j, hsum_erase (L.eraseIdx j.val) ⟨i.val, hi_lt⟩, hget_i]
        simp only [L1, rest, List.map_cons, List.sum_cons]
        have hmul := zDegree_mul_le Z (L.get i) (L.get j)
        omega
      have hL1_B : ∀ q ∈ L1, zDegree Z q ≤ B := by
        intro q hq
        simp only [L1, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact (zDegree_mul_le Z _ _).trans hsum
        · exact hB q (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hq))
      obtain ⟨L', hprod', hB', hsum', hpair'⟩ := ih L1.length hL1_len L1 rfl hL1_B
      exact ⟨L', hprod'.trans hL1_prod, hB', hsum'.trans hL1_sum, hpair'⟩
    · refine ⟨L, rfl, hB, le_rfl, fun i j hne ↦ ?_⟩
      push Not at hex
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hex i j hlt
      · rw [add_comm]; exact hex j i hgt

/-- Equation (7.11) for all `k : ℕ`: every `k`-th order `Y`-partial derivative of
`(∏ i : Fin D, Q i) * R` (with `zDegree Z (Q i) ≤ B` and `R ∈ supported K Y`) lies in the `K`-span
of `(∏ i ∈ S, Q i) * monomial e 1 * q` with `S ⊆ Fin D`, `S.card = D - k`,
`e ∈ expVectorsLe Z (k * B)`, and `q ∈ supported K Y`. -/
private theorem iteratedPDeriv_prod_low_zDeg_mem_span [Field K] [DecidableEq σ] {Y : Set σ}
    {Z : Finset σ} (hpart : ∀ v, v ∈ Y ↔ v ∉ Z) {D B : ℕ} (Q : Fin D → MvPolynomial σ K)
    (hQ : ∀ i, zDegree (Z : Set σ) (Q i) ≤ B) {R : MvPolynomial σ K}
    (hR : R ∈ MvPolynomial.supported K Y) (k : ℕ) (α : Fin k → Y) :
    iteratedPDeriv (fun t ↦ (α t).1) ((∏ i : Fin D, Q i) * R) ∈
      Submodule.span K { p : MvPolynomial σ K |
        ∃ (S : Finset (Fin D)) (e : σ →₀ ℕ) (q : MvPolynomial σ K),
          S.card = D - k ∧ e ∈ expVectorsLe Z (k * B) ∧ q ∈ MvPolynomial.supported K Y ∧
          p = (∏ i ∈ S, Q i) * monomial e 1 * q } := by
  classical
  induction k with
  | zero =>
    simp only [iteratedPDeriv_zero, one_apply_eq_self, Nat.sub_zero]
    refine Submodule.subset_span ⟨Finset.univ, 0, R, by simp, ?_, hR, by simp⟩
    rw [mem_expVectorsLe_iff]; simp
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply]
    have hprev := ih (Fin.tail α)
    have hmap : pderiv (α 0).1 (iteratedPDeriv (fun t ↦ (Fin.tail α t).1)
        ((∏ i : Fin D, Q i) * R)) ∈
        Submodule.map (pderiv (α 0).1).toLinearMap
          (Submodule.span K { p : MvPolynomial σ K |
            ∃ (S : Finset (Fin D)) (e : σ →₀ ℕ) (q : MvPolynomial σ K),
              S.card = D - k ∧ e ∈ expVectorsLe Z (k * B) ∧ q ∈ MvPolynomial.supported K Y ∧
              p = (∏ i ∈ S, Q i) * monomial e 1 * q }) :=
      Submodule.mem_map_of_mem hprev
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨p, ⟨S, e, q, hScard, he, hq, rfl⟩, rfl⟩
    change pderiv (α 0).1 ((∏ i ∈ S, Q i) * monomial e 1 * q) ∈ _
    -- `pderiv (α 0).1 (monomial e 1) = 0` since `e` is supported on `Z` and `(α 0).1 ∈ Y`.
    have hyZ : (α 0).1 ∉ Z := (hpart (α 0).1).mp (α 0).2
    have hpe : pderiv (α 0).1 (monomial e (1 : K)) = 0 := by
      have he0 : e (α 0).1 = 0 := by
        by_contra hne
        exact hyZ ((mem_expVectorsLe_iff.mp he).1 (α 0).1 hne)
      rw [pderiv_monomial, he0, Nat.cast_zero, mul_zero, map_zero]
    rw [Derivation.leibniz, Derivation.leibniz, hpe, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_zero, zero_add, pderiv_finset_prod, Finset.mul_sum, Finset.mul_sum]
    -- Helper: multiplying `(∏ i ∈ A, Q i) * (z-deg ≤ B) * monomial e 1 * q'` lands in the span.
    have habsorb : ∀ (A : Finset (Fin D)) (hA : A.card = D - (k + 1)) (g : MvPolynomial σ K)
        (hg : zDegree (Z : Set σ) g ≤ B) (q' : MvPolynomial σ K)
        (hq' : q' ∈ MvPolynomial.supported K Y),
        (∏ i ∈ A, Q i) * g * monomial e 1 * q' ∈
          Submodule.span K { p : MvPolynomial σ K |
            ∃ (S' : Finset (Fin D)) (e' : σ →₀ ℕ) (q'' : MvPolynomial σ K),
              S'.card = D - (k + 1) ∧ e' ∈ expVectorsLe Z ((k + 1) * B) ∧
              q'' ∈ MvPolynomial.supported K Y ∧ p = (∏ i ∈ S', Q i) * monomial e' 1 * q'' } := by
      intro A hA g hg q' hq'
      have hg_span := mem_span_expVectorsLe_mul_supported hpart hg
      let lm : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
        LinearMap.mulLeft K ((∏ i ∈ A, Q i) * monomial e 1 * q')
      have hmem : lm g ∈ Submodule.map lm (Submodule.span K { p : MvPolynomial σ K |
          ∃ e₁ ∈ expVectorsLe Z B, ∃ q₁ ∈ MvPolynomial.supported K Y, p = monomial e₁ 1 * q₁ }) :=
        Submodule.mem_map_of_mem hg_span
      have hlm_eq : lm g = (∏ i ∈ A, Q i) * g * monomial e 1 * q' := by
        simp only [lm, LinearMap.mulLeft_apply]; ring
      rw [← hlm_eq]
      rw [Submodule.map_span] at hmem
      refine Submodule.span_le.mpr ?_ hmem
      rintro _ ⟨_, ⟨e₁, he₁, q₁, hq₁, rfl⟩, rfl⟩
      have he_add : e + e₁ ∈ expVectorsLe Z ((k + 1) * B) := by
        rw [mem_expVectorsLe_iff] at he he₁ ⊢
        refine ⟨fun v hv ↦ ?_, ?_⟩
        · by_cases h1 : e v = 0
          · exact he₁.1 v (by simp only [Finsupp.add_apply, h1, zero_add] at hv; exact hv)
          · exact he.1 v h1
        · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          have := he.2; have := he₁.2
          calc e.sum (fun _ v ↦ v) + e₁.sum (fun _ v ↦ v) ≤ k * B + B := Nat.add_le_add ‹_› ‹_›
            _ = (k + 1) * B := by ring
      refine Submodule.subset_span
        ⟨A, e + e₁, q' * q₁, hA, he_add, Subalgebra.mul_mem _ hq' hq₁, ?_⟩
      simp only [lm, LinearMap.mulLeft_apply]
      rw [show (monomial (e + e₁) (1 : K)) = monomial e 1 * monomial e₁ 1 by
        rw [MvPolynomial.monomial_mul_monomial, one_mul]]
      ring
    refine Submodule.add_mem _ ?_ ?_
    · -- Derivative hits `q`
      by_cases hS : S.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hS
        have hA : (S.erase i₀).card = D - (k + 1) := by
          rw [Finset.card_erase_of_mem hi₀, hScard]; omega
        have hprod_eq : (∏ i ∈ S, Q i) = (∏ i ∈ S.erase i₀, Q i) * Q i₀ := by
          rw [mul_comm, Finset.mul_prod_erase S Q hi₀]
        rw [hprod_eq]
        exact habsorb (S.erase i₀) hA (Q i₀) (hQ i₀) (pderiv (α 0).1 q)
          (pderiv_mem_supported hq (α 0).1)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        have hDle : D ≤ k := by simp at hScard; omega
        have hA : (∅ : Finset (Fin D)).card = D - (k + 1) := by simp; omega
        have he' : e ∈ expVectorsLe Z ((k + 1) * B) := by
          rw [mem_expVectorsLe_iff] at he ⊢
          refine ⟨he.1, he.2.trans ?_⟩
          exact Nat.mul_le_mul_right B (Nat.le_succ k)
        exact Submodule.subset_span
          ⟨∅, e, pderiv (α 0).1 q, hA, he', pderiv_mem_supported hq (α 0).1, rfl⟩
    · -- Derivative hits `∏ i ∈ S, Q i`
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      have hA : (S.erase j).card = D - (k + 1) := by
        rw [Finset.card_erase_of_mem hj, hScard]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j, hj⟩
        omega
      have hzd : zDegree (Z : Set σ) (pderiv (α 0).1 (Q j)) ≤ B :=
        (zDegree_pderiv_le_of_notMem (Z := (Z : Set σ)) hyZ (Q j)).trans (hQ j)
      rw [show q * (monomial e 1 * ((∏ i ∈ S.erase j, Q i) * pderiv (α 0).1 (Q j))) =
          (∏ i ∈ S.erase j, Q i) * pderiv (α 0).1 (Q j) * monomial e 1 * q by ring]
      exact habsorb (S.erase j) hA (pderiv (α 0).1 (Q j)) hzd q hq

/-- **Lemma 7.4**: upper bound on the `SSP` complexity of any multi-`r`-ic `ΣΠΣΠ` circuit with
`Z`-bottom support at most `τ` (for `1 ≤ r`, `1 ≤ τ`, and `k ≤ 2 * |Z| / τ`). -/
theorem sspComplexity_depthFour_le [Field K] [Finite σ] [DecidableEq σ] {Y : Set σ} {Z : Finset σ}
    (hpart : ∀ v, v ∈ Y ↔ v ∉ Z) {r τ ℓ k : ℕ} (hr : 1 ≤ r) (hτ : 1 ≤ τ)
    (hk : k ≤ 2 * Z.card / τ) (C : DepthFourCircuit K σ) (hC : C.IsMultiR r)
    (hsupp : C.ZSupportAtMost (Z : Set σ) τ) :
    sspComplexity K Y Z ℓ k C.polynomial ≤
      C.top * (2 * Z.card / τ).choose k * (Z.card + ℓ + k * r * τ).choose Z.card := by
  classical
  rw [DepthFourCircuit.polynomial_eq]
  refine (sspComplexity_sum_le Y Z ℓ k Finset.univ _).trans ?_
  calc
    ∑ i : Fin C.top, sspComplexity K Y Z ℓ k (MvPolynomial.C (C.outCoeff i) * C.topPoly i)
        ≤ ∑ _i : Fin C.top,
            (2 * Z.card / τ).choose k * (Z.card + ℓ + k * r * τ).choose Z.card := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases ho : C.outCoeff i = 0
          · simp [ho]
          · have : Module.Finite K (sspSpace K Y Z ℓ k (C.topPoly i)) :=
              sspSpace_finite Y Z ℓ k _
            refine (Submodule.finrank_mono (sspSpace_C_mul_le Y Z ℓ k _ _)).trans ?_
            -- Build the list of factors of `C.topPoly i`, each of `Z`-degree `≤ r * τ`.
            let L : List (MvPolynomial σ K) :=
              List.ofFn fun a : Fin (C.topArity i) ↦ C.middlePoly (C.topInputs i a)
            have hL_prod : L.prod = C.topPoly i := by
              simp only [L, DepthFourCircuit.topPoly_eq]
              exact List.prod_ofFn
            have hL_B : ∀ q ∈ L, zDegree (Z : Set σ) q ≤ r * τ := by
              intro q hq
              obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hq
              have hdeg : ∀ z ∈ Z, (C.middlePoly (C.topInputs i a)).degreeOf z ≤ r := by
                intro z _
                have h1 := C.degreeOf_middlePoly_le (C.topInputs i a) z
                have h2 : C.middleFormalDeg (C.topInputs i a) z ≤ C.topFormalDeg i z :=
                  Finset.single_le_sum (f := fun b ↦ C.middleFormalDeg (C.topInputs i b) z)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
                have h3 : C.topFormalDeg i z ≤ C.formalDeg z :=
                  C.topFormalDeg_le_formalDeg i z ho
                exact h1.trans (h2.trans (h3.trans (hC z)))
              exact (zDegree_le_mul_polyZSuppSize hdeg).trans
                (Nat.mul_le_mul_left r (C.polyZSuppSize_middlePoly_le hsupp _))
            have hL_sum : (L.map (zDegree (Z : Set σ))).sum ≤ Z.card * r := by
              have hmap : (L.map (zDegree (Z : Set σ))).sum =
                  ∑ a : Fin (C.topArity i),
                    zDegree (Z : Set σ) (C.middlePoly (C.topInputs i a)) := by
                simp only [L, List.map_ofFn]
                exact List.sum_ofFn
              rw [hmap]
              calc
                ∑ a : Fin (C.topArity i), zDegree (Z : Set σ) (C.middlePoly (C.topInputs i a))
                    ≤ ∑ a : Fin (C.topArity i), ∑ z ∈ Z,
                        (C.middlePoly (C.topInputs i a)).degreeOf z :=
                      Finset.sum_le_sum fun a _ ↦ zDegree_le_sum_degreeOf Z _
                _ ≤ ∑ a : Fin (C.topArity i), ∑ z ∈ Z,
                      C.middleFormalDeg (C.topInputs i a) z :=
                    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun z _ ↦
                      C.degreeOf_middlePoly_le _ z
                _ = ∑ z ∈ Z, C.topFormalDeg i z := Finset.sum_comm
                _ ≤ ∑ z ∈ Z, C.formalDeg z :=
                    Finset.sum_le_sum fun z _ ↦ C.topFormalDeg_le_formalDeg i z ho
                _ ≤ ∑ _z ∈ Z, r := Finset.sum_le_sum fun z _ ↦ hC z
                _ = Z.card * r := by simp
            -- Merge pairs with combined `Z`-degree `≤ r * τ`.
            obtain ⟨L', hL'prod, hL'B, hL'sum, hL'pair⟩ :=
              merge_low_zDegree_factors (Z : Set σ) (r * τ) L hL_B
            set D : ℕ := L'.length
            let Q : Fin D → MvPolynomial σ K := fun j ↦ L'.get j
            have hQ_prod : ∏ j : Fin D, Q j = C.topPoly i := by
              rw [← hL_prod, ← hL'prod]
              have hof : List.ofFn Q = L' := List.ofFn_get L'
              rw [← hof, List.prod_ofFn]
            have hD_choose : D.choose (D - k) ≤ (2 * Z.card / τ).choose k := by
              by_cases hD2 : 2 ≤ D
              · -- Cyclic pairing `j` with `(j + 1) % D` gives `D * (r * τ) ≤ 2 * (Z.card * r)`.
                have h2sum : D * (r * τ) ≤ 2 * (L'.map (zDegree (Z : Set σ))).sum := by
                  have hsum_Q : (L'.map (zDegree (Z : Set σ))).sum =
                      ∑ j : Fin D, zDegree (Z : Set σ) (Q j) := by
                    have hof : List.ofFn (zDegree (Z : Set σ) ∘ Q) =
                        L'.map (zDegree (Z : Set σ)) := by
                      rw [← List.map_ofFn, List.ofFn_get]
                    rw [← hof, List.sum_ofFn]
                    rfl
                  rw [hsum_Q]
                  let nxt : Fin D → Fin D := fun j ↦ ⟨(j.val + 1) % D, Nat.mod_lt _ (by omega)⟩
                  have hnxt_ne : ∀ j : Fin D, j ≠ nxt j := fun j h ↦ by
                    have hv := congrArg Fin.val h
                    simp only [nxt] at hv
                    by_cases hlt : j.val + 1 < D
                    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                    · have hlast : j.val + 1 = D := by omega
                      rw [hlast, Nat.mod_self] at hv; omega
                  have hnxt_bij : Function.Bijective nxt := by
                    rw [← Finite.injective_iff_bijective]
                    intro a b h
                    have hv := congrArg Fin.val h
                    simp only [nxt] at hv
                    by_cases ha : a.val + 1 < D <;> by_cases hb : b.val + 1 < D
                    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; exact Fin.ext (by omega)
                    · have hb' : b.val + 1 = D := by omega
                      rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hv; omega
                    · have ha' : a.val + 1 = D := by omega
                      rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
                    · exact Fin.ext (by omega)
                  have hsum_nxt : ∑ j : Fin D, zDegree (Z : Set σ) (Q (nxt j)) =
                      ∑ j : Fin D, zDegree (Z : Set σ) (Q j) :=
                    Fintype.sum_bijective nxt hnxt_bij _ _ (fun _ ↦ rfl)
                  calc
                    D * (r * τ) = ∑ _j : Fin D, (r * τ) := by simp
                    _ ≤ ∑ j : Fin D,
                          (zDegree (Z : Set σ) (Q j) + zDegree (Z : Set σ) (Q (nxt j))) :=
                        Finset.sum_le_sum fun j _ ↦ Nat.le_of_lt (hL'pair j (nxt j) (hnxt_ne j))
                    _ = (∑ j : Fin D, zDegree (Z : Set σ) (Q j)) +
                          (∑ j : Fin D, zDegree (Z : Set σ) (Q (nxt j))) := Finset.sum_add_distrib
                    _ = 2 * ∑ j : Fin D, zDegree (Z : Set σ) (Q j) := by rw [hsum_nxt]; ring
                have hD_le : D ≤ 2 * Z.card / τ := by
                  have h1 : D * (r * τ) ≤ 2 * (Z.card * r) :=
                    h2sum.trans (Nat.mul_le_mul_left 2 (hL'sum.trans hL_sum))
                  have h2 : D * τ ≤ 2 * Z.card := by
                    have hmul : (D * τ) * r ≤ (2 * Z.card) * r := by linarith
                    exact Nat.le_of_mul_le_mul_right hmul hr
                  exact (Nat.le_div_iff_mul_le hτ).mpr h2
                by_cases hkD : k ≤ D
                · rw [Nat.choose_symm hkD]
                  exact Nat.choose_le_choose k hD_le
                · have hsub0 : D - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hkD)
                  rw [hsub0, Nat.choose_zero_right]
                  exact Nat.choose_pos hk
              · -- `D ≤ 1`: `D.choose (D - k) = 1 ≤ (2 * Z.card / τ).choose k`.
                have hch1 : D.choose (D - k) = 1 := by
                  have hD01 : D = 0 ∨ D = 1 := by omega
                  rcases hD01 with hD0 | hD1
                  · rw [hD0]; simp
                  · rw [hD1]; cases k <;> simp
                rw [hch1]
                exact Nat.choose_pos hk
            -- Equation (7.9): `sspSpace` lies in span of `(∏ j ∈ S, σ_Y(Q j)) * monomial e 1`.
            let gens : Finset (MvPolynomial σ K) :=
              ((Finset.univ : Finset (Fin D)).powersetCard (D - k) ×ˢ
                expVectorsLe Z (ℓ + k * (r * τ))).image fun p ↦
                  (∏ j ∈ p.1, zeroOut K Y (Q j)) * monomial p.2 1
            have hspan : sspSpace K Y Z ℓ k (C.topPoly i) ≤ Submodule.span K (gens : Set _) := by
              rw [sspSpace, Submodule.span_le]
              rintro _ ⟨e₀, α, he₀, rfl⟩
              have h711 := iteratedPDeriv_prod_low_zDeg_mem_span hpart Q
                (fun j ↦ hL'B (L'.get j) (List.get_mem _ _))
                (R := 1) (Subalgebra.one_mem _) k α
              rw [mul_one, hQ_prod] at h711
              let lm : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
                (LinearMap.mulLeft K (monomial e₀ 1)).comp (zeroOut K Y).toLinearMap
              have hmem := Submodule.mem_map_of_mem (f := lm) h711
              rw [Submodule.map_span] at hmem
              refine Submodule.span_le.mpr ?_ hmem
              rintro _ ⟨_, ⟨S, e₁, q, hScard, he₁, hq, rfl⟩, rfl⟩
              change monomial e₀ 1 * zeroOut K Y ((∏ j ∈ S, Q j) * monomial e₁ 1 * q) ∈ _
              obtain ⟨c, hc⟩ := exists_C_zeroOut_of_supported hq
              have hz_e1 : zeroOut K Y (monomial e₁ (1 : K)) = monomial e₁ 1 := by
                refine zeroOut_monomial_of_disjoint 1 fun v hv ↦ ?_
                rw [hpart v]; push Not
                exact (mem_expVectorsLe_iff.mp he₁).1 v (Finsupp.mem_support_iff.mp hv)
              rw [map_mul, map_mul, map_prod, hz_e1, hc]
              have hmul : monomial e₀ (1 : K) * ((∏ j ∈ S, zeroOut K Y (Q j)) *
                  monomial e₁ 1 * MvPolynomial.C c) =
                  c • ((∏ j ∈ S, zeroOut K Y (Q j)) * monomial (e₀ + e₁) 1) := by
                rw [smul_eq_C_mul, show (monomial (e₀ + e₁) (1 : K)) =
                  monomial e₀ 1 * monomial e₁ 1 by rw [MvPolynomial.monomial_mul_monomial, one_mul]]
                ring
              rw [hmul]
              refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
              rw [Finset.mem_coe, Finset.mem_image]
              refine ⟨(S, e₀ + e₁), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.subset_univ S, hScard⟩, ?_⟩, rfl⟩
              rw [mem_expVectorsLe_iff] at he₀ he₁ ⊢
              refine ⟨fun v hv ↦ ?_, ?_⟩
              · by_cases h1 : e₀ v = 0
                · exact he₁.1 v (by simp only [Finsupp.add_apply, h1, zero_add] at hv; exact hv)
                · exact he₀.1 v h1
              · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
                exact Nat.add_le_add he₀.2 he₁.2
            have : Module.Finite K (Submodule.span K (gens : Set (MvPolynomial σ K))) :=
              Module.Finite.span_of_finite K (Finset.finite_toSet gens)
            calc
              sspComplexity K Y Z ℓ k (C.topPoly i)
                  ≤ Module.finrank K (Submodule.span K (gens : Set (MvPolynomial σ K))) :=
                    Submodule.finrank_mono hspan
              _ ≤ gens.card :=
                    (finrank_span_le_card (gens : Set (MvPolynomial σ K))).trans_eq (by simp)
              _ ≤ (((Finset.univ : Finset (Fin D)).powersetCard (D - k)) ×ˢ
                    expVectorsLe Z (ℓ + k * (r * τ))).card := Finset.card_image_le
              _ = D.choose (D - k) * (Z.card + (ℓ + k * (r * τ))).choose Z.card := by
                    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
                      Fintype.card_fin, card_expVectorsLe]
              _ ≤ (2 * Z.card / τ).choose k * (Z.card + ℓ + k * r * τ).choose Z.card := by
                    have heq : Z.card + (ℓ + k * (r * τ)) = Z.card + ℓ + k * r * τ := by ring
                    rw [heq]
                    exact Nat.mul_le_mul_right _ hD_choose
    _ = C.top * (2 * Z.card / τ).choose k * (Z.card + ℓ + k * r * τ).choose Z.card := by
          simp [mul_assoc]

end Lemma74

/-! ### Sections 7.3, 7.5, 7.6: Unified Hard Family `F_{n, α, k, e}`, Claim 7.10, Lemma 7.5/7.9 -/

section SSPHardFamily

variable {K : Type*}

/-- Variable type for `F_{n, α, k, e}`: `n^2 * k` `y`-variables (`Sum.inl (i, a, b)`) and
`2 * α * n * k` `z`-variables (`Sum.inr (i, c, a)`). -/
abbrev SSPVar (n α k : ℕ) : Type :=
  (Fin k × Fin n × Fin n) ⊕ (Fin k × Fin (2 * α) × Fin n)

/-- The `y`-variable set of `F_{n, α, k, e}`. -/
@[expose] def sspY (n α k : ℕ) : Set (SSPVar n α k) :=
  { v | v.isLeft }

/-- Every `Sum.inl` variable belongs to `sspY`. -/
theorem mem_sspY_inl (n α k : ℕ) (p : Fin k × Fin n × Fin n) :
    Sum.inl p ∈ sspY n α k := by
  simp [sspY]

/-- No `Sum.inr` variable belongs to `sspY`. -/
theorem notMem_sspY_inr (n α k : ℕ) (p : Fin k × Fin (2 * α) × Fin n) :
    Sum.inr p ∉ sspY n α k := by
  simp [sspY]

/-- The `z`-variable finset of `F_{n, α, k, e}`. -/
@[expose] def sspZ (n α k : ℕ) : Finset (SSPVar n α k) :=
  Finset.univ.filter fun v ↦ v.isRight

/-- Every `Sum.inr` variable belongs to `sspZ`. -/
theorem mem_sspZ_inr (n α k : ℕ) (p : Fin k × Fin (2 * α) × Fin n) :
    Sum.inr p ∈ sspZ n α k := by
  simp [sspZ]

/-- `sspY` and `sspZ` partition `SSPVar n α k`. -/
theorem sspY_iff_notMem_Z (n α k : ℕ) (v : SSPVar n α k) :
    v ∈ sspY n α k ↔ v ∉ sspZ n α k := by
  cases v <;> simp [sspY, sspZ]

/-- Cardinality of `sspZ n α k` is `2 * α * n * k`. -/
theorem card_sspZ (n α k : ℕ) : (sspZ n α k).card = 2 * α * n * k := by
  have h : sspZ n α k =
      Finset.univ.image (Sum.inr : Fin k × Fin (2 * α) × Fin n → SSPVar n α k) := by
    ext v; cases v <;> simp [sspZ]
  rw [h, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Total number of variables in `SSPVar n α k` is `(n^2 + 2 * α * n) * k`. -/
theorem card_sspVar (n α k : ℕ) :
    Fintype.card (SSPVar n α k) = (n ^ 2 + 2 * α * n) * k := by
  simp only [SSPVar, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The `i`-th factor
`g_i(y_i, z_i) = ∑_{a, b} y_{i, a, b} ∏_{c < α} z_{i, c, a}^e z_{i, c+α, b}^e`
(Eq. (7.18) for `e = 1`, Eq. (7.28) for `e = r`). -/
@[expose] noncomputable def sspHardFactor (K : Type*) [CommSemiring K] (n α k e : ℕ) (i : Fin k) :
    MvPolynomial (SSPVar n α k) K :=
  ∑ a : Fin n, ∑ b : Fin n,
    X (Sum.inl (i, a, b)) *
      ∏ c : Fin α,
        X (Sum.inr (i, ⟨c.val, by omega⟩, a)) ^ e *
        X (Sum.inr (i, ⟨c.val + α, by omega⟩, b)) ^ e

/-- Explicit sum expansion of `sspHardFactor`. -/
theorem sspHardFactor_eq (K : Type*) [CommSemiring K] (n α k e : ℕ) (i : Fin k) :
    sspHardFactor K n α k e i =
      ∑ a : Fin n, ∑ b : Fin n,
        X (Sum.inl (i, a, b)) *
          ∏ c : Fin α,
            X (Sum.inr (i, ⟨c.val, by omega⟩, a)) ^ e *
            X (Sum.inr (i, ⟨c.val + α, by omega⟩, b)) ^ e := by
  rw [sspHardFactor]

/-- The explicit hard polynomial `F_{n, α, k, e} = ∏ i, g_i` (Eq. (7.17) for `e = 1` and
Eq. (7.27) for `e = r`). -/
@[expose] noncomputable def sspHardPoly (K : Type*) [CommSemiring K] (n α k e : ℕ) :
    MvPolynomial (SSPVar n α k) K :=
  ∏ i : Fin k, sspHardFactor K n α k e i

/-- Product expansion of `sspHardPoly`. -/
theorem sspHardPoly_eq (K : Type*) [CommSemiring K] (n α k e : ℕ) :
    sspHardPoly K n α k e = ∏ i : Fin k, sspHardFactor K n α k e i := by
  rw [sspHardPoly]

/-- `sspHardPoly K n α k r` is computed by a multi-`r`-ic `Π^{[k]} Σ^{[n^2]} Π^{[2 α + 1]}`
circuit of size `1 + k + k * (n^2 + (2 * α * r + 1) * n^2)` (when `1 ≤ r`). -/
theorem sspHardPoly_piSigmaPi [CommSemiring K] {n α k r : ℕ} (hr : 1 ≤ r) :
    ∃ C : PiSigmaPiCircuit K (SSPVar n α k),
      C.polynomial = sspHardPoly K n α k r ∧
      C.IsMultiR r ∧
      C.SupportAtMost (2 * α + 1) ∧
      C.size = 1 + k + k * (n * n + (2 * α * r + 1) * (n * n)) := by
  classical
  let eqv := (finProdFinEquiv (m := n) (n := n)).symm
  let monExp : Fin k → Fin n → Fin n → (SSPVar n α k →₀ ℕ) := fun i a b ↦
    Finsupp.single (Sum.inl (i, a, b)) 1 +
      ∑ c : Fin α,
        (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, a)) r +
         Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, b)) r)
  let C : PiSigmaPiCircuit K (SSPVar n α k) :=
    { topFanIn := k
      middleFanIn := fun _ ↦ n * n
      coeff := fun _ _ ↦ 1
      exp := fun i j ↦ monExp i (eqv j).1 (eqv j).2 }
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · -- Polynomial equality
    rw [PiSigmaPiCircuit.polynomial_eq, sspHardPoly]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sspHardFactor, ← eqv.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [C, Equiv.apply_symm_apply, monExp]
    have hsum_mon : ∀ (s : Finset (Fin α)),
        monomial (∑ c ∈ s, (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, a) : SSPVar n α k) r +
          Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, b)) r)) (1 : K) =
        ∏ c ∈ s, (X (Sum.inr (i, ⟨c.val, by omega⟩, a)) ^ r *
          X (Sum.inr (i, ⟨c.val + α, by omega⟩, b)) ^ r) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih =>
        rw [Finset.sum_insert hc, Finset.prod_insert hc, ← ih,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
    rw [← hsum_mon Finset.univ, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  · -- `IsMultiR r`
    intro v
    rw [PiSigmaPiCircuit.formalDeg_eq]
    let i₀ : Fin k := match v with | Sum.inl (i, _, _) => i | Sum.inr (i, _, _) => i
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sup_le_iff]
      intro j _
      simp only [C, monExp, Finsupp.add_apply]
      change Finsupp.single _ 1 v + Finsupp.applyAddHom v (∑ c : Fin α, _) ≤ r
      rw [map_sum]
      cases v with
      | inl p =>
        rcases p with ⟨i, a', b'⟩
        have hsum0 : ∑ c : Fin α,
            Finsupp.applyAddHom (Sum.inl (i, a', b') : SSPVar n α k)
              (Finsupp.single (Sum.inr (i₀, ⟨c.val, by omega⟩, (eqv j).1)) r +
               Finsupp.single (Sum.inr (i₀, ⟨c.val + α, by omega⟩, (eqv j).2)) r) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by simp
        rw [hsum0, add_zero, Finsupp.single_apply]
        split_ifs <;> omega
      | inr p =>
        rcases p with ⟨i, q, d⟩
        simp only [Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add]
        by_cases hq : q.val < α
        · rw [Finset.sum_eq_single ⟨q.val, hq⟩]
          · simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inr.injEq, Prod.mk.injEq]
            have hne : ¬ (i₀ = i ∧ (⟨q.val + α, by omega⟩ : Fin (2 * α)) = q ∧ (eqv j).2 = d) := by
              intro h
              have hval := congrArg Fin.val h.2.1
              dsimp only at hval
              omega
            simp only [hne, ↓reduceIte, add_zero]
            split_ifs <;> omega
          · intro c _ hc
            simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inr.injEq, Prod.mk.injEq]
            have h1 : ¬ (i₀ = i ∧ (⟨c.val, by omega⟩ : Fin (2 * α)) = q ∧ (eqv j).1 = d) := by
              intro h
              have hval := congrArg Fin.val h.2.1
              dsimp only at hval
              exact hc (Fin.ext hval)
            have h2 : ¬ (i₀ = i ∧ (⟨c.val + α, by omega⟩ : Fin (2 * α)) = q ∧ (eqv j).2 = d) := by
              intro h
              have hval := congrArg Fin.val h.2.1
              dsimp only at hval
              omega
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single ⟨q.val - α, by omega⟩]
          · simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inr.injEq, Prod.mk.injEq]
            have hne : ¬ (i₀ = i ∧ (⟨q.val - α, by omega⟩ : Fin (2 * α)) = q ∧ (eqv j).1 = d) := by
              intro h
              have hval := congrArg Fin.val h.2.1
              dsimp only at hval
              omega
            simp only [hne, ↓reduceIte, zero_add]
            split_ifs <;> omega
          · intro c _ hc
            simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, Finsupp.single_apply,
              Sum.inr.injEq, Prod.mk.injEq]
            have h1 : ¬ (i₀ = i ∧ (⟨c.val, by omega⟩ : Fin (2 * α)) = q ∧ (eqv j).1 = d) := by
              intro h
              have hval := congrArg Fin.val h.2.1
              dsimp only at hval
              omega
            have h2 : ¬ (i₀ = i ∧ (⟨c.val + α, by omega⟩ : Fin (2 * α)) = q ∧ (eqv j).2 = d) := by
              intro h
              have hval := congrArg Fin.val h.2.1
              dsimp only at hval
              exact hc (Fin.ext (by dsimp only; omega))
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      apply Nat.eq_zero_of_le_zero
      rw [Finset.sup_le_iff]
      intro j _
      simp only [C, monExp, Finsupp.add_apply]
      change Finsupp.single _ 1 v + Finsupp.applyAddHom v (∑ c : Fin α, _) ≤ 0
      rw [map_sum]
      cases v with
      | inl p =>
        rcases p with ⟨i', a', b'⟩
        have hne : i ≠ i' := hi
        have h1 : Finsupp.single (Sum.inl (i, (eqv j).1, (eqv j).2) : SSPVar n α k) 1
            (Sum.inl (i', a', b')) = 0 := by simp [hne]
        have h2 : ∑ c : Fin α, Finsupp.applyAddHom (Sum.inl (i', a', b') : SSPVar n α k)
            (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, (eqv j).1)) r +
             Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, (eqv j).2)) r) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by simp
        omega
      | inr p =>
        rcases p with ⟨i', q, d⟩
        have hne : i ≠ i' := hi
        have h1 : Finsupp.single (Sum.inl (i, (eqv j).1, (eqv j).2) : SSPVar n α k) 1
            (Sum.inr (i', q, d)) = 0 := by simp
        have h2 : ∑ c : Fin α, Finsupp.applyAddHom (Sum.inr (i', q, d) : SSPVar n α k)
            (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, (eqv j).1)) r +
             Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, (eqv j).2)) r) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by simp [hne]
        omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Support at most `2 * α + 1`
    intro i j
    simp only [C, monExp]
    let pairExp : Fin α → (SSPVar n α k →₀ ℕ) := fun c ↦
      Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, (eqv j).1)) r +
      Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, (eqv j).2)) r
    have hcard_sum : ∀ s : Finset (Fin α), (∑ c ∈ s, pairExp c).support.card ≤ 2 * s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih =>
        rw [Finset.sum_insert hc, Finset.card_insert_of_notMem hc]
        have h1 : (pairExp c + ∑ c' ∈ s, pairExp c').support.card ≤
            (pairExp c).support.card + (∑ c' ∈ s, pairExp c').support.card :=
          (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
        have h2 : (pairExp c).support.card ≤
            (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, (eqv j).1) :
              SSPVar n α k) r).support.card +
            (Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, (eqv j).2) :
              SSPVar n α k) r).support.card :=
          (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
        have h3 : (Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, (eqv j).1) :
            SSPVar n α k) r).support.card ≤ 1 :=
          (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
        have h4 : (Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, (eqv j).2) :
            SSPVar n α k) r).support.card ≤ 1 :=
          (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
        omega
    let yExp : SSPVar n α k →₀ ℕ := Finsupp.single (Sum.inl (i, (eqv j).1, (eqv j).2)) 1
    have htop : (yExp + ∑ c : Fin α, pairExp c).support.card ≤
        yExp.support.card + (∑ c : Fin α, pairExp c).support.card :=
      (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
    have h1 : yExp.support.card ≤ 1 := by simp [yExp]
    have h2 := hcard_sum Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    change (yExp + ∑ c : Fin α, pairExp c).support.card ≤ 2 * α + 1
    omega
  · -- Size calculation
    rw [PiSigmaPiCircuit.size_eq]
    have hexp_sum : ∀ (i : Fin k) (j : Fin (n * n)),
        (C.exp i j).sum (fun _ m ↦ m) = 2 * α * r + 1 := by
      intro i j
      simp only [C, monExp]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      let pairExp : Fin α → (SSPVar n α k →₀ ℕ) := fun c ↦
        Finsupp.single (Sum.inr (i, ⟨c.val, by omega⟩, (eqv j).1)) r +
        Finsupp.single (Sum.inr (i, ⟨c.val + α, by omega⟩, (eqv j).2)) r
      have hsum_s : ∀ s : Finset (Fin α),
          (∑ c ∈ s, pairExp c).sum (fun _ m ↦ m) = 2 * s.card * r := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert c s hc ih =>
          rw [Finset.sum_insert hc, Finset.card_insert_of_notMem hc,
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, ih]
          ring
      change 1 + (∑ c : Fin α, pairExp c).sum (fun _ m ↦ m) = 2 * α * r + 1
      rw [hsum_s Finset.univ, Finset.card_univ, Fintype.card_fin]
      ring
    simp only [C, hexp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

end SSPHardFamily

end Papers.toc_v014a016
