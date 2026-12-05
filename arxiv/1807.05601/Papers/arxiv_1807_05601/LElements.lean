module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Flaut and Diana Savin,
   "Some remarks regarding l elements defined in algebras obtained by the Cayley-Dickson
   process", arXiv:1807.05601 (v1), https://arxiv.org/abs/1807.05601 (DOI:
   10.1016/j.chaos.2018.11.002). Original paper copyright (c) 2018 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Octonion.CayleyDickson.Basic
public import PaperLib.Algebra.Octonion.CayleyDickson.Basis
public import PaperLib.Algebra.Octonion.CayleyDickson.Ladder
public import PaperLib.Algebra.Octonion.CayleyDickson.Tower
public import Papers.arxiv_1807_05601.LNumbers

/-!
# $l$-Elements in Cayley–Dickson Algebras (`arXiv:1807.05601`, Sections 1 and 3)

This module formalizes Section 1's basis and quaternion-norm identities together with Section 3 of
Cristina Flaut and Diana Savin, *Some remarks regarding $l$ elements defined in algebras obtained by
the Cayley-Dickson process* (`arXiv:1807.05601v1`, `main.tex`, lines 98--221 and 361--548), inside
`namespace Papers.arxiv_1807_05601`.

## Main declarations

* **Section 1 basis and quaternion-norm equations**:
  `basis_sq_eq_smul_one_ne_zero`, `basis_mul_anticomm_unique`, `cdNorm_two_eq`.
* **Companion product (`lSeqProd`)**:
  `lSeqProd`, `lSeqProd_def`, `lSeqProd_zero`, `lSeqProd_one`, `lSeqProd_two`, `lSeqProd_add_two`,
  `lSeqProd_three`, `lSeqProd_four`, `lSeqProd_succ_of_one_le`, `lSeqProd_eq_prod_Icc`,
  `lSeqProd_pos`.
* **Nontrivial idempotents (`IsNontrivialIdempotent`)**:
  `IsNontrivialIdempotent`, `isNontrivialIdempotent_iff`.
* **Parameter helper and $l$-elements (`lElem`)**:
  `negOneSnocParam`, `negOneSnocParam_def`, `negOneSnocParam_init`, `negOneSnocParam_last`,
  `negOneSnocParam_neg_one`, `negOneSnocParam_two`, `eq_negOneSnocParam_of_init_of_last`, `lElem`,
  `lElem_def`, `repr_lElem`, `fst_lElem`, `snd_lElem`, `lElem_ne_zero`, `lElem_ne_one`,
  `cdTrace_lElem`, `cdNorm_sub_one`, `cdNorm_lElem_sub_one`.
* **Proposition 3.1 (norm formulas, ordered-field invertibility, and `ZMod` counterexamples)**:
  `cdNorm_lElem_neg_one_of_one_le`, `cdNorm_lElem_negOneSnocParam`, `cdNorm_lElem_neg_one`,
  `cdNorm_lElem_negOneSnocParam_ne_zero`, `isTwoSidedInverse_lElem_negOneSnocParam`,
  `exists_isTwoSidedInverse_lElem_negOneSnocParam`,
  `exists_isTwoSidedInverse_lElem_real_of_not_mem_Ioo`,
  `exists_isTwoSidedInverse_lElem_rat_of_not_mem_Ioo`, `cdNorm_lElem_zmod_three_eq_zero`,
  `not_exists_isTwoSidedInverse_lElem_zmod_three`,
  `not_exists_isTwoSidedInverse_lElem_zmod_five_zero`.
* **Theorem 3.2 (rank-of-apparition divisibility, `ZMod q` invertibility, and non-idempotence)**:
  `isLucasPair_lNum`, `exists_isLeast_pos_dvd_lNum`, `isLeast_pos_dvd_lNum_eq_lucasRank`,
  `dvd_lNum_iff_of_isLeast`, `isTwoSidedInverse_lElem_zmod_of_even`,
  `exists_isTwoSidedInverse_lElem_zmod_of_even`, `lElem_mul_self_ne_lElem_zmod_of_odd_dvd`,
  `not_isNontrivialIdempotent_lElem_zmod_of_odd_dvd`.

## Source correspondence

From `main.tex` (`arXiv:1807.05601v1`):
* Section 1, Equation `(1.3)` (lines 161--166): `basis_sq_eq_smul_one_ne_zero`.
* Section 1, Equation `(1.4)` (lines 167--174): `basis_mul_anticomm_unique`.
* Section 1, Equation `(1.5)` (lines 184--190): `cdNorm_two_eq`.
* Section 3, companion product $S_t$ (lines 367--371): `lSeqProd` and its API.
* Section 3, Equation `(3.1)` (lines 373--379): `lElem` and `negOneSnocParam`.
* Section 3, Proposition 3.1, Equations `(3.2)` and `(3.3)` (lines 381--460):
  `cdNorm_lElem_negOneSnocParam` (part 1),
  `exists_isTwoSidedInverse_lElem_negOneSnocParam` (repaired part 2),
  `cdNorm_lElem_neg_one` (part 3).
* Section 3, nontrivial idempotents (lines 462--463): `IsNontrivialIdempotent`.
* Section 3, Theorem 3.2 (lines 465--542):
  `dvd_lNum_iff_of_isLeast` (part 1), `exists_isTwoSidedInverse_lElem_zmod_of_even` (part 2),
  `lElem_mul_self_ne_lElem_zmod_of_odd_dvd` and
  `not_isNontrivialIdempotent_lElem_zmod_of_odd_dvd` (part 3).

## Formalization notes

* **Proposition 3.1(2) (`main.tex`, `arXiv:1807.05601v1`, lines 381--402 and 445--450)**:
  Proposition 3.1 states $P_n$ is invertible in $A_t((-1, \dots, -1, v)/K)$ for every
  $K \in \{\mathbb{Q}, \mathbb{R}, \mathbb{Z}_q\}$ ($q$ prime) and $v \in \mathbb{R} \setminus
  (-1, 1)$. Over a finite field $K = \mathbb{Z}_q$, however, the norm $S_{t-1}(p_a - v p_b)$ can
  vanish modulo $q$ even for $v = -1$ and odd prime $q$: for $l = 2$, $q = 3$, $t \ge 2$,
  $3 \mid S_t$, so $\mathbf{n}(P_n) = 0$ for every $n \in \mathbb{N}$
  (`cdNorm_lElem_zmod_three_eq_zero`, `not_exists_isTwoSidedInverse_lElem_zmod_three`), and even
  when $\gcd(q, S_t) = 1$ (e.g. $q = 5$, $l = 2$, $t = 2$, $n = 0$), $\mathbf{n}(P_0) = 6 p_3 = 30
  \equiv 0 \pmod{5}$ (`not_exists_isTwoSidedInverse_lElem_zmod_five_zero`). We formalize the sharp
  ordered-field statement (`1 ≤ l`, `2 ≤ t`, `1 ≤ |v|`) and specialize it to $\mathbb{R}$ and
  $\mathbb{Q}$ (`exists_isTwoSidedInverse_lElem_real_of_not_mem_Ioo`,
  `exists_isTwoSidedInverse_lElem_rat_of_not_mem_Ioo`).
* **Minor formalization notes**: Equation `(3.1)` (line 378) and Proposition 3.1 (line 388) print
  $e_{t-1}$ for the final basis vector $e_{2^t - 1}$; Proposition 3.1(2) requires the Section 2
  standing hypothesis $1 \le l$ (line 233); Theorem 3.2(2) holds for all $n \in \mathbb{N}$ without
  requiring $n \ge d$; and in Theorem 3.2(3) non-vanishing of $P_n$ and $P_n - 1$ follows from
  coprimality of consecutive $l$-numbers before inferring vanishing of both norms.
-/

public section

namespace Papers.arxiv_1807_05601

/-! ### 1. Section 1 basis and quaternion-norm equations -/

section BasisAndNorm

open PaperLib.CayleyDickson (Tower)
open PaperLib.CayleyDickson.Tower

/-- Over any field `K` with nonzero doubling parameters `γ : Fin t → K`, every basis element
`e_i = basis K γ i` satisfies `e_i * e_i = σ_i • 1` with nonzero scalar coefficient
`basisMulCoeff γ i i ≠ 0`. -/
theorem basis_sq_eq_smul_one_ne_zero {K : Type*} [Field K] {t : ℕ} {γ : Fin t → K}
    (hγ : ∀ k : Fin t, γ k ≠ 0) (i : Fin (2 ^ t)) :
    basis K γ i * basis K γ i = basisMulCoeff γ i i • (1 : Tower K t γ) ∧
      basisMulCoeff γ i i ≠ 0 :=
  ⟨basis_sq γ i, (isUnit_basisMulCoeff (fun k ↦ (hγ k).isUnit) i i).ne_zero⟩

/-- Over any field `K` with nonzero doubling parameters `γ : Fin t → K`, distinct imaginary basis
elements `e_i, e_j` (`0 < i`, `0 < j`, `i ≠ j`) anticommute and satisfy `e_i * e_j = β • e_k` with
`k = i ^^^ j` and `β = basisMulCoeff γ i j ≠ 0` uniquely determined by `i` and `j`. -/
theorem basis_mul_anticomm_unique {K : Type*} [Field K] {t : ℕ} {γ : Fin t → K}
    (hγ : ∀ k : Fin t, γ k ≠ 0) {i j : Fin (2 ^ t)}
    (hi : 0 < (i : ℕ)) (hj : 0 < (j : ℕ)) (hij : i ≠ j) :
    basis K γ i * basis K γ j = -(basis K γ j * basis K γ i) ∧
      basis K γ i * basis K γ j =
        basisMulCoeff γ i j •
          basis K γ ⟨(i : ℕ) ^^^ (j : ℕ), Nat.xor_lt_two_pow i.isLt j.isLt⟩ ∧
      basisMulCoeff γ i j ≠ 0 ∧
      ∀ (β : K) (k : Fin (2 ^ t)),
        basis K γ i * basis K γ j = β • basis K γ k →
          β = basisMulCoeff γ i j ∧
            k = ⟨(i : ℕ) ^^^ (j : ℕ), Nat.xor_lt_two_pow i.isLt j.isLt⟩ := by
  let kXor : Fin (2 ^ t) := ⟨(i : ℕ) ^^^ (j : ℕ), Nat.xor_lt_two_pow i.isLt j.isLt⟩
  have hne : basisMulCoeff γ i j ≠ 0 :=
    (isUnit_basisMulCoeff (fun k ↦ (hγ k).isUnit) i j).ne_zero
  refine ⟨basis_mul_anticomm γ hi hj hij, basis_mul γ i j, hne, fun β k hmul ↦ ?_⟩
  have h1 : basisMulCoeff γ i j • basis K γ kXor = β • basis K γ k :=
    (basis_mul γ i j).symm.trans hmul
  have hk_eq : k = kXor := by
    by_contra hkne
    have hr := congrArg (fun z ↦ (basis K γ).repr z kXor) h1
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, Finsupp.single_apply, hkne, ↓reduceIte] at hr
    exact hne hr
  subst hk_eq
  have hr := congrArg (fun z ↦ (basis K γ).repr z kXor) h1
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hr
  exact ⟨hr.symm, rfl⟩

/-- Explicit coordinate norm formula in the generalized quaternion algebra `Tower R 2 ![g₁, g₂]`
over any commutative ring `R`. -/
theorem cdNorm_two_eq {R : Type*} [CommRing R] (g₁ g₂ : R) (x : Tower R 2 ![g₁, g₂]) :
    cdNorm x =
      ((basis R ![g₁, g₂]).repr x 0) ^ 2 -
        g₁ * ((basis R ![g₁, g₂]).repr x 1) ^ 2 -
        g₂ * ((basis R ![g₁, g₂]).repr x 2) ^ 2 +
        g₁ * g₂ * ((basis R ![g₁, g₂]).repr x 3) ^ 2 := by
  let γ : Fin 2 → R := ![g₁, g₂]
  have h0 : Fin.init γ (Fin.last 0) = g₁ := rfl
  have h1 : γ (Fin.last 1) = g₂ := rfl
  have hw0 : cdNorm (basis R γ 0) = 1 := by
    rw [basis_zero, cdNorm_one]
  have hw1 : cdNorm (basis R γ 1) = -g₁ := by
    rw [basis_apply_lt γ (by decide), basis_apply_ge (Fin.init γ) (by decide),
      basis_zero_step, cdNorm_inl, cdNorm_inr, cdNorm_one, h0, mul_one]
  have hw2 : cdNorm (basis R γ 2) = -g₂ := by
    rw [basis_apply_ge γ (by decide),
      show (⟨(2 : Fin (2 ^ 2)).val - 2 ^ 1, by omega⟩ : Fin (2 ^ 1)) = 0 from Fin.ext (by decide),
      basis_zero, cdNorm_inr, cdNorm_one, h1, mul_one]
  have hw3 : cdNorm (basis R γ 3) = g₁ * g₂ := by
    rw [basis_apply_ge γ (by decide), basis_apply_ge (Fin.init γ) (by decide),
      basis_zero_step, cdNorm_inr, cdNorm_inr, cdNorm_one, h0, h1]
    ring
  have heq : (Finset.univ : Finset (Fin (2 ^ 2))) = {0, 1, 2, 3} := by decide
  rw [cdNorm_eq_sum_basisNormWeight γ x]
  simp only [← cdNorm_basis γ]
  rw [heq]
  simp only [Finset.mem_insert, Finset.mem_singleton, (by decide : (0 : Fin 4) ≠ 1),
    (by decide : (0 : Fin 4) ≠ 2), (by decide : (0 : Fin 4) ≠ 3), (by decide : (1 : Fin 4) ≠ 2),
    (by decide : (1 : Fin 4) ≠ 3), (by decide : (2 : Fin 4) ≠ 3), or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, hw0, hw1, hw2, hw3]
  ring

end BasisAndNorm

/-! ### 2. Section 3 companion product `lSeqProd` -/

section LSeqProd

/-- Companion product sequence `S_t = M_2 M_3 ⋯ M_t` associated with `lNum l`, with
`S_0 = S_1 = 1` and `S_{t + 2} = S_{t + 1} * lSeqFactor l (t + 2)`. -/
@[expose] def lSeqProd (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | t + 2 => lSeqProd l (t + 1) * lSeqFactor l (t + 2)

/-- Recursive unfolding equation for `Papers.arxiv_1807_05601.lSeqProd`. -/
theorem lSeqProd_def (l t : ℕ) :
    lSeqProd l t = match t with
      | 0 => 1
      | 1 => 1
      | t + 2 => lSeqProd l (t + 1) * lSeqFactor l (t + 2) := by
  cases t with
  | zero => rfl
  | succ t => cases t <;> rfl

@[simp, grind =]
theorem lSeqProd_zero (l : ℕ) : lSeqProd l 0 = 1 :=
  rfl

@[simp, grind =]
theorem lSeqProd_one (l : ℕ) : lSeqProd l 1 = 1 :=
  rfl

/-- Explicit evaluation of `lSeqProd l 2`. -/
@[grind =]
theorem lSeqProd_two (l : ℕ) : lSeqProd l 2 = l ^ 2 + 2 := by
  simp [lSeqProd_def]

@[simp, grind =]
theorem lSeqProd_add_two (l t : ℕ) :
    lSeqProd l (t + 2) = lSeqProd l (t + 1) * lSeqFactor l (t + 2) :=
  rfl

/-- Explicit evaluation of `lSeqProd l 3`. -/
theorem lSeqProd_three (l : ℕ) :
    lSeqProd l 3 = (l ^ 2 + 2) * ((l ^ 2 + 2) ^ 2 - 2) := by
  rw [show (3 : ℕ) = 1 + 2 by decide, lSeqProd_add_two, lSeqProd_two, lSeqFactor_three]

/-- Explicit evaluation of `lSeqProd l 4`. -/
theorem lSeqProd_four (l : ℕ) :
    lSeqProd l 4 =
      (l ^ 2 + 2) * ((l ^ 2 + 2) ^ 2 - 2) * (((l ^ 2 + 2) ^ 2 - 2) ^ 2 - 2) := by
  rw [show (4 : ℕ) = 2 + 2 by decide, lSeqProd_add_two, lSeqProd_three,
    lSeqFactor_succ l (by decide), lSeqFactor_three]

/-- Step recurrence `lSeqProd l (t + 1) = lSeqProd l t * lSeqFactor l (t + 1)` for `1 ≤ t`. -/
theorem lSeqProd_succ_of_one_le (l : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    lSeqProd l (t + 1) = lSeqProd l t * lSeqFactor l (t + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [show m + 1 + 1 = m + 2 by omega, lSeqProd_add_two]

/-- Product formula `lSeqProd l t = ∏ k ∈ Finset.Icc 2 t, lSeqFactor l k` for all `l, t : ℕ`. -/
theorem lSeqProd_eq_prod_Icc (l t : ℕ) :
    lSeqProd l t = ∏ k ∈ Finset.Icc 2 t, lSeqFactor l k := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih1 =>
    rw [lSeqProd_add_two, ih1, ← Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 2)]

/-- Strict positivity `0 < lSeqProd l t` for all `l, t : ℕ`. -/
theorem lSeqProd_pos (l t : ℕ) : 0 < lSeqProd l t := by
  rw [lSeqProd_eq_prod_Icc]
  exact Finset.prod_pos fun k hk ↦ lSeqFactor_pos l (Finset.mem_Icc.mp hk).1

end LSeqProd

/-! ### 3. Section 3 nontrivial idempotents -/

section NontrivialIdempotent

/-- An element `x` of a unital nonassociative ring `A` is a *nontrivial idempotent* if `x ≠ 0`,
`x ≠ 1`, and `x * x = x`. -/
@[expose] def IsNontrivialIdempotent {A : Type*} [NonAssocRing A] (x : A) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ x * x = x

@[simp, grind =]
theorem isNontrivialIdempotent_iff {A : Type*} [NonAssocRing A] {x : A} :
    IsNontrivialIdempotent x ↔ x ≠ 0 ∧ x ≠ 1 ∧ x * x = x :=
  Iff.rfl

end NontrivialIdempotent

/-! ### 4. Parameter helper and $l$-elements in Cayley–Dickson towers -/

section LElem

open PaperLib.CayleyDickson (Tower)
open PaperLib.CayleyDickson.Tower

/-- Parameter tuple `(-1, ..., -1, v) : Fin t → R` having `-1` in the first `t - 1` slots and `v`
in the last slot (when `1 ≤ t`). -/
@[expose] def negOneSnocParam {R : Type*} [CommRing R] (t : ℕ) (v : R) : Fin t → R :=
  fun i ↦ if (i : ℕ) + 1 < t then -1 else v

/-- Coordinatewise unfolding formula for `negOneSnocParam`. -/
theorem negOneSnocParam_def {R : Type*} [CommRing R] (t : ℕ) (v : R) (i : Fin t) :
    negOneSnocParam t v i = if (i : ℕ) + 1 < t then -1 else v :=
  rfl

/-- Deleting the last slot of `negOneSnocParam (t + 1) v` gives the constant `-1` tuple. -/
theorem negOneSnocParam_init {R : Type*} [CommRing R] (t : ℕ) (v : R) :
    Fin.init (negOneSnocParam (t + 1) v) = fun _ ↦ (-1 : R) := by
  funext i
  simp [Fin.init, negOneSnocParam_def]

@[simp, grind =]
theorem negOneSnocParam_last {R : Type*} [CommRing R] (t : ℕ) (v : R) :
    negOneSnocParam (t + 1) v (Fin.last t) = v := by
  rw [negOneSnocParam_def, Fin.val_last]
  simp

@[simp, grind =]
theorem negOneSnocParam_neg_one {R : Type*} [CommRing R] (t : ℕ) :
    negOneSnocParam t (-1 : R) = fun _ ↦ (-1 : R) := by
  funext i
  rw [negOneSnocParam_def]
  split_ifs <;> rfl

@[simp, grind =]
theorem negOneSnocParam_two {R : Type*} [CommRing R] (v : R) :
    negOneSnocParam 2 v = ![-1, v] := by
  funext i
  fin_cases i <;> simp [negOneSnocParam_def]

/-- Characterization of `negOneSnocParam (t + 1) v` via `Fin.init` and `Fin.last t`. -/
theorem eq_negOneSnocParam_of_init_of_last {R : Type*} [CommRing R] {t : ℕ}
    {γ : Fin (t + 1) → R} (hinit : Fin.init γ = fun _ ↦ (-1 : R)) {v : R}
    (hlast : γ (Fin.last t) = v) :
    γ = negOneSnocParam (t + 1) v := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [hlast, negOneSnocParam_last]
  · intro j
    have hj : γ j.castSucc = -1 := congrFun hinit j
    have hj' : negOneSnocParam (t + 1) v j.castSucc = -1 :=
      congrFun (negOneSnocParam_init t v) j
    rw [hj, hj']

/-- The $n$-th $l$-element `P_n` in `Tower R t γ`, defined as
`∑ i : Fin (2 ^ t), (lNum l (n + i.val) : R) • basis R γ i`. -/
@[expose] noncomputable def lElem (R : Type*) [CommRing R] {t : ℕ} (γ : Fin t → R) (l n : ℕ) :
    Tower R t γ :=
  ∑ i : Fin (2 ^ t), (lNum l (n + i.val) : R) • basis R γ i

/-- Definitional unfolding of `Papers.arxiv_1807_05601.lElem`. -/
theorem lElem_def (R : Type*) [CommRing R] {t : ℕ} (γ : Fin t → R) (l n : ℕ) :
    lElem R γ l n = ∑ i : Fin (2 ^ t), (lNum l (n + i.val) : R) • basis R γ i :=
  rfl

@[simp, grind =]
theorem repr_lElem (R : Type*) [CommRing R] {t : ℕ} (γ : Fin t → R) (l n : ℕ)
    (i : Fin (2 ^ t)) :
    (basis R γ).repr (lElem R γ l n) i = (lNum l (n + i.val) : R) := by
  classical
  rw [lElem_def, map_sum]
  simp [Finsupp.single_apply]

@[simp, grind =]
theorem fst_lElem (R : Type*) [CommRing R] {t : ℕ} (γ : Fin (t + 1) → R) (l n : ℕ) :
    (lElem R γ l n).fst = lElem R (Fin.init γ) l n := by
  let fstHom : Tower R (t + 1) γ →+ Tower R t (Fin.init γ) :=
    { toFun := fst, map_zero' := fst_zero, map_add' := fst_add }
  have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  let e : Fin (2 ^ t + 2 ^ t) ≃ Fin (2 ^ (t + 1)) := finCongr h2.symm
  rw [lElem_def, ← Equiv.sum_comp e, Fin.sum_univ_add, fst_add]
  change fstHom (∑ j : Fin (2 ^ t), _) + fstHom (∑ j : Fin (2 ^ t), _) = lElem R (Fin.init γ) l n
  rw [map_sum, map_sum]
  have hleft :
      ∑ j : Fin (2 ^ t),
          fstHom ((lNum l (n + (e (Fin.castAdd (2 ^ t) j)).val) : R) •
            basis R γ (e (Fin.castAdd (2 ^ t) j))) =
        lElem R (Fin.init γ) l n := by
    rw [lElem_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (e (Fin.castAdd (2 ^ t) j) : ℕ) = j.val := rfl
    have hlt : (e (Fin.castAdd (2 ^ t) j) : ℕ) < 2 ^ t := by rw [hj]; exact j.isLt
    change ((lNum l (n + (e (Fin.castAdd (2 ^ t) j)).val) : R) •
      basis R γ (e (Fin.castAdd (2 ^ t) j))).fst = _
    rw [basis_apply_lt γ hlt, fst_smul, fst_inl]
    exact congrArg₂ (fun m k ↦ (lNum l (n + m) : R) • basis R (Fin.init γ) k)
      hj (Fin.ext hj)
  have hright :
      ∑ j : Fin (2 ^ t),
          fstHom ((lNum l (n + (e (Fin.natAdd (2 ^ t) j)).val) : R) •
            basis R γ (e (Fin.natAdd (2 ^ t) j))) =
        0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (e (Fin.natAdd (2 ^ t) j) : ℕ) = 2 ^ t + j.val := rfl
    have hge : 2 ^ t ≤ (e (Fin.natAdd (2 ^ t) j) : ℕ) := by rw [hj]; omega
    change ((lNum l (n + (e (Fin.natAdd (2 ^ t) j)).val) : R) •
      basis R γ (e (Fin.natAdd (2 ^ t) j))).fst = 0
    rw [basis_apply_ge γ hge, fst_smul, fst_inr, smul_zero]
  rw [hleft, hright, add_zero]

@[simp, grind =]
theorem snd_lElem (R : Type*) [CommRing R] {t : ℕ} (γ : Fin (t + 1) → R) (l n : ℕ) :
    (lElem R γ l n).snd = lElem R (Fin.init γ) l (n + 2 ^ t) := by
  let sndHom : Tower R (t + 1) γ →+ Tower R t (Fin.init γ) :=
    { toFun := snd, map_zero' := snd_zero, map_add' := snd_add }
  have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  let e : Fin (2 ^ t + 2 ^ t) ≃ Fin (2 ^ (t + 1)) := finCongr h2.symm
  rw [lElem_def, ← Equiv.sum_comp e, Fin.sum_univ_add, snd_add]
  change sndHom (∑ j : Fin (2 ^ t), _) + sndHom (∑ j : Fin (2 ^ t), _) =
    lElem R (Fin.init γ) l (n + 2 ^ t)
  rw [map_sum, map_sum]
  have hleft :
      ∑ j : Fin (2 ^ t),
          sndHom ((lNum l (n + (e (Fin.castAdd (2 ^ t) j)).val) : R) •
            basis R γ (e (Fin.castAdd (2 ^ t) j))) =
        0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (e (Fin.castAdd (2 ^ t) j) : ℕ) = j.val := rfl
    have hlt : (e (Fin.castAdd (2 ^ t) j) : ℕ) < 2 ^ t := by rw [hj]; exact j.isLt
    change ((lNum l (n + (e (Fin.castAdd (2 ^ t) j)).val) : R) •
      basis R γ (e (Fin.castAdd (2 ^ t) j))).snd = 0
    rw [basis_apply_lt γ hlt, snd_smul, snd_inl, smul_zero]
  have hright :
      ∑ j : Fin (2 ^ t),
          sndHom ((lNum l (n + (e (Fin.natAdd (2 ^ t) j)).val) : R) •
            basis R γ (e (Fin.natAdd (2 ^ t) j))) =
        lElem R (Fin.init γ) l (n + 2 ^ t) := by
    rw [lElem_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (e (Fin.natAdd (2 ^ t) j) : ℕ) = 2 ^ t + j.val := rfl
    have hge : 2 ^ t ≤ (e (Fin.natAdd (2 ^ t) j) : ℕ) := by rw [hj]; omega
    change ((lNum l (n + (e (Fin.natAdd (2 ^ t) j)).val) : R) •
      basis R γ (e (Fin.natAdd (2 ^ t) j))).snd = _
    rw [basis_apply_ge γ hge, snd_smul, snd_inr]
    exact congrArg₂ (fun m k ↦ (lNum l m : R) • basis R (Fin.init γ) k)
      (by rw [hj]; omega) (Fin.ext (by dsimp only; rw [hj]; omega))
  rw [hleft, hright, zero_add]

private lemma false_of_coprime_cast_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {a b : ℕ} (hcop : Nat.Coprime a b) (ha : (a : R) = 0) (hb : (b : R) = 0) : False := by
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    simpa [Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab a b).symm
  have hcast := congrArg (Int.cast (R := R)) hbez
  push_cast at hcast
  rw [ha, hb, zero_mul, zero_mul, add_zero] at hcast
  exact zero_ne_one hcast

/-- Over any nontrivial commutative ring `R`, for `1 ≤ t`, `lElem R γ l n ≠ 0`. -/
theorem lElem_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {t : ℕ} (ht : 1 ≤ t)
    (γ : Fin t → R) (l n : ℕ) : lElem R γ l n ≠ 0 := by
  have hpow : 2 ≤ 2 ^ t :=
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  intro h0
  have hr0 := congrArg (fun z ↦ (basis R γ).repr z ⟨0, by omega⟩) h0
  have hr1 := congrArg (fun z ↦ (basis R γ).repr z ⟨1, by omega⟩) h0
  rw [repr_lElem, (basis R γ).repr.map_zero, Finsupp.zero_apply, add_zero] at hr0
  rw [repr_lElem, (basis R γ).repr.map_zero, Finsupp.zero_apply] at hr1
  exact false_of_coprime_cast_eq_zero (coprime_lNum_succ l n) hr0 hr1

/-- Over any nontrivial commutative ring `R`, for `2 ≤ t`, `lElem R γ l n ≠ 1`. -/
theorem lElem_ne_one {R : Type*} [CommRing R] [Nontrivial R] {t : ℕ} (ht : 2 ≤ t)
    (γ : Fin t → R) (l n : ℕ) : lElem R γ l n ≠ 1 := by
  classical
  have hpow : 4 ≤ 2 ^ t :=
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  intro h1
  have hr1 := congrArg (fun z ↦ (basis R γ).repr z ⟨1, by omega⟩) h1
  have hr2 := congrArg (fun z ↦ (basis R γ).repr z ⟨2, by omega⟩) h1
  have hne1 : (0 : Fin (2 ^ t)) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  have hne2 : (0 : Fin (2 ^ t)) ≠ ⟨2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  rw [repr_lElem, ← basis_zero γ, Module.Basis.repr_self, Finsupp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at hr1
  rw [repr_lElem, ← basis_zero γ, Module.Basis.repr_self, Finsupp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hr2
  exact false_of_coprime_cast_eq_zero (coprime_lNum_succ l (n + 1))
    hr1 (by simpa [add_assoc] using hr2)

/-- Scalar trace of an $l$-element: `cdTrace (lElem R γ l n) = 2 * (lNum l n : R)`. -/
theorem cdTrace_lElem (R : Type*) [CommRing R] {t : ℕ} (γ : Fin t → R) (l n : ℕ) :
    cdTrace (lElem R γ l n) = 2 * (lNum l n : R) := by
  rw [cdTrace_eq_two_mul_repr_zero, repr_lElem, Fin.val_zero, add_zero]

/-- General shifted-by-one norm identity `cdNorm (x - 1) = cdNorm x - cdTrace x + 1` in
`Tower R t γ`. -/
theorem cdNorm_sub_one {R : Type*} [CommRing R] {t : ℕ} {γ : Fin t → R} (x : Tower R t γ) :
    cdNorm (x - 1) = cdNorm x - cdTrace x + 1 := by
  induction t with
  | zero =>
    rw [cdNorm_zero_step, cdNorm_zero_step, cdTrace_zero_step, map_sub, map_one]
    ring
  | succ t ih =>
    rw [cdNorm_succ_step, cdNorm_succ_step, cdTrace_succ_step, fst_sub, snd_sub, fst_one, snd_one,
      sub_zero, ih]
    ring

/-- Shifted-by-one norm identity `cdNorm (lElem R γ l n - 1)` for any $l$-element. -/
theorem cdNorm_lElem_sub_one (R : Type*) [CommRing R] {t : ℕ} (γ : Fin t → R) (l n : ℕ) :
    cdNorm (lElem R γ l n - 1) =
      cdNorm (lElem R γ l n) - 2 * (lNum l n : R) + 1 := by
  rw [cdNorm_sub_one, cdTrace_lElem]

end LElem

/-! ### 5. Proposition 3.1: norm formulas, ordered-field invertibility, and counterexamples -/

section Prop31

open PaperLib.CayleyDickson (Tower)
open PaperLib.CayleyDickson.Tower

private lemma cdNorm_lElem_zero {R : Type*} [CommRing R] (γ : Fin 0 → R) (l n : ℕ) :
    cdNorm (lElem R γ l n) = (lNum l n : R) ^ 2 := by
  rw [lElem_def, Finset.sum_eq_single (0 : Fin (2 ^ 0))
    (fun b _ hb ↦ absurd (Fin.ext (by omega)) hb)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Fin.val_zero, add_zero, basis_zero, cdNorm_smul, cdNorm_one, mul_one]

private lemma cdNorm_lElem_neg_one_succ {R : Type*} [CommRing R] (l : ℕ) :
    ∀ (m : ℕ) (γ : Fin (m + 1) → R), (∀ k : Fin (m + 1), γ k = -1) → ∀ n : ℕ,
      cdNorm (lElem R γ l n) =
        (lSeqProd l (m + 1) : R) *
          (lNum l (2 * n + 2 ^ (m + 1) - 1) : R)
  | 0, γ, hγ, n => by
    rw [cdNorm_succ_step, fst_lElem, snd_lElem, cdNorm_lElem_zero, cdNorm_lElem_zero,
      hγ (Fin.last 0), pow_zero, lSeqProd_one, Nat.cast_one, one_mul, pow_one]
    have hsq := lNum_sq_add_lNum_succ_sq l n
    have hcast := congrArg (Nat.cast (R := R)) hsq
    push_cast at hcast
    rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, ← hcast]
    ring
  | m + 1, γ, hγ, n => by
    have ih1 := cdNorm_lElem_neg_one_succ l m (Fin.init γ) (fun j ↦ hγ j.castSucc) n
    have ih2 :=
      cdNorm_lElem_neg_one_succ l m (Fin.init γ) (fun j ↦ hγ j.castSucc) (n + 2 ^ (m + 1))
    have h2pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
    have hidx1 : 2 * (n + 2 ^ (m + 1)) + 2 ^ (m + 1) - 1 =
        (2 * n + 2 ^ (m + 1) - 1) + 2 ^ (m + 2) := by
      rw [hpow2]
      omega
    have hidx2 : (2 * n + 2 ^ (m + 1) - 1) + 2 ^ (m + 2 - 1) =
        2 * n + 2 ^ (m + 2) - 1 := by
      rw [show m + 2 - 1 = m + 1 by omega, hpow2]
      omega
    have hadd := lNum_add_two_pow l (2 * n + 2 ^ (m + 1) - 1) (k := m + 2)
      (by omega)
    rw [hidx2] at hadd
    have hadd_R := congrArg (Nat.cast (R := R)) hadd
    push_cast at hadd_R
    rw [cdNorm_succ_step, fst_lElem, snd_lElem, ih1, ih2, hγ (Fin.last (m + 1)), hidx1]
    calc
      (lSeqProd l (m + 1) : R) *
            (lNum l (2 * n + 2 ^ (m + 1) - 1) : R) -
          (-1 : R) *
            ((lSeqProd l (m + 1) : R) *
              (lNum l ((2 * n + 2 ^ (m + 1) - 1) + 2 ^ (m + 2)) : R))
        = (lSeqProd l (m + 1) : R) *
            ((lNum l (2 * n + 2 ^ (m + 1) - 1) : R) +
              (lNum l ((2 * n + 2 ^ (m + 1) - 1) + 2 ^ (m + 2)) : R)) := by ring
      _ = (lSeqProd l (m + 1) : R) *
            ((lSeqFactor l (m + 2) : R) *
              (lNum l (2 * n + 2 ^ (m + 2) - 1) : R)) := by rw [hadd_R]
      _ = (lSeqProd l (m + 2) : R) *
            (lNum l (2 * n + 2 ^ (m + 2) - 1) : R) := by
          rw [lSeqProd_add_two, Nat.cast_mul, mul_assoc]

/-- Norm of an $l$-element in `Tower R t γ` with `γ_k = -1` for all `k` (`1 ≤ t`):
`cdNorm (lElem R γ l n) = S_t * p_{2n + 2^t - 1}`. -/
theorem cdNorm_lElem_neg_one_of_one_le {R : Type*} [CommRing R] {t : ℕ} (ht : 1 ≤ t)
    {γ : Fin t → R} (hγ : ∀ k : Fin t, γ k = -1) (l n : ℕ) :
    cdNorm (lElem R γ l n) =
      (lSeqProd l t : R) * (lNum l (2 * n + 2 ^ t - 1) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact cdNorm_lElem_neg_one_succ l m γ hγ n

/-- Norm formula for `lElem R (negOneSnocParam t v) l n` when `2 ≤ t`:
`cdNorm (lElem R (negOneSnocParam t v) l n)` equals
`S_{t - 1} * (p_{2n + 2^{t-1} - 1} - v * p_{2n + 2^{t+1} - 1 - 2^{t-1}})`. -/
theorem cdNorm_lElem_negOneSnocParam {R : Type*} [CommRing R] {t : ℕ} (ht : 2 ≤ t) (v : R)
    (l n : ℕ) :
    cdNorm (lElem R (negOneSnocParam t v) l n) =
      (lSeqProd l (t - 1) : R) *
        ((lNum l (2 * n + 2 ^ (t - 1) - 1) : R) -
          v * (lNum l (2 * n + 2 ^ (t + 1) - 1 - 2 ^ (t - 1)) : R)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [show m + 2 = (m + 1) + 1 by omega]
  have hinit : ∀ k : Fin (m + 1), Fin.init (negOneSnocParam (m + 1 + 1) v) k = -1 :=
    fun k ↦ congrFun (negOneSnocParam_init (m + 1) v) k
  have h1 : cdNorm (lElem R (Fin.init (negOneSnocParam (m + 1 + 1) v)) l n) =
      (lSeqProd l (m + 1) : R) *
        (lNum l (2 * n + 2 ^ (m + 1) - 1) : R) :=
    cdNorm_lElem_neg_one_of_one_le (by omega) hinit l n
  have h2 : cdNorm (lElem R (Fin.init (negOneSnocParam (m + 1 + 1) v)) l (n + 2 ^ (m + 1))) =
      (lSeqProd l (m + 1) : R) *
        (lNum l (2 * (n + 2 ^ (m + 1)) + 2 ^ (m + 1) - 1) : R) :=
    cdNorm_lElem_neg_one_of_one_le (by omega) hinit l (n + 2 ^ (m + 1))
  have h2pow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
  have hidx : 2 * (n + 2 ^ (m + 1)) + 2 ^ (m + 1) - 1 =
      2 * n + 2 ^ (m + 1 + 1 + 1) - 1 - 2 ^ (m + 1 + 1 - 1) := by
    rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 + 1 = (m + 1) + 2 by omega,
      pow_add 2 (m + 1) 2]
    omega
  rw [cdNorm_succ_step, fst_lElem, snd_lElem, negOneSnocParam_last, h1, h2, hidx,
    show m + 1 + 1 - 1 = m + 1 by omega]
  ring

/-- Specializing `v = -1` for `2 ≤ t` gives
`cdNorm (lElem R (negOneSnocParam t (-1)) l n) = S_t * p_{2n + 2^t - 1}`. -/
theorem cdNorm_lElem_neg_one {R : Type*} [CommRing R] {t : ℕ} (ht : 2 ≤ t) (l n : ℕ) :
    cdNorm (lElem R (negOneSnocParam t (-1 : R)) l n) =
      (lSeqProd l t : R) * (lNum l (2 * n + 2 ^ t - 1) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h2pow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hidx1 : 2 * n + 2 ^ (m + 2 + 1) - 1 - 2 ^ (m + 2 - 1) =
      (2 * n + 2 ^ (m + 1) - 1) + 2 ^ (m + 2) := by
    rw [hsub1, show m + 2 + 1 = m + 1 + 2 by omega, show m + 2 = m + 1 + 1 by omega,
      pow_add 2 (m + 1) 2, pow_succ 2 (m + 1)]
    omega
  have hidx2 : (2 * n + 2 ^ (m + 1) - 1) + 2 ^ (m + 2 - 1) = 2 * n + 2 ^ (m + 2) - 1 := by
    rw [hsub1, pow_succ 2 (m + 1)]
    omega
  have hadd := lNum_add_two_pow l (2 * n + 2 ^ (m + 1) - 1) (k := m + 2)
    (by omega)
  rw [hidx2] at hadd
  have hadd_R := congrArg (Nat.cast (R := R)) hadd
  push_cast at hadd_R
  rw [cdNorm_lElem_negOneSnocParam ht (-1 : R) l n, hidx1, hsub1, neg_one_mul, sub_neg_eq_add,
    hadd_R, ← mul_assoc, ← Nat.cast_mul, ← lSeqProd_add_two]

/-- Over any linearly ordered field `K`, if `1 ≤ l`, `2 ≤ t`, and `1 ≤ |v|`, then
`cdNorm (lElem K (negOneSnocParam t v) l n) ≠ 0` for all `n : ℕ`. -/
theorem cdNorm_lElem_negOneSnocParam_ne_zero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {l t : ℕ} (hl : 1 ≤ l) (ht : 2 ≤ t) {v : K} (hv : 1 ≤ |v|)
    (n : ℕ) :
    cdNorm (lElem K (negOneSnocParam t v) l n) ≠ 0 := by
  rw [cdNorm_lElem_negOneSnocParam ht v l n]
  have hS : (lSeqProd l (t - 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lSeqProd_pos l (t - 1)).ne'
  set a : ℕ := 2 * n + 2 ^ (t - 1) - 1
  set b : ℕ := 2 * n + 2 ^ (t + 1) - 1 - 2 ^ (t - 1)
  have h2ge : 2 ≤ 2 ^ (t - 1) := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow4 : 2 ^ (t + 1) = 4 * 2 ^ (t - 1) := by
    rw [show t + 1 = (t - 1) + 2 by omega, pow_add]
    ring
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hab : a + 2 ≤ b := by dsimp [a, b]; rw [hpow4]; omega
  have hpa_pos : (0 : K) < (lNum l a : K) :=
    Nat.cast_pos.mpr (lNum_pos hl ha1)
  have hlt : (lNum l a : K) < (lNum l b : K) :=
    Nat.cast_lt.mpr (lNum_lt_of_add_two_le hl ha1 hab)
  have hdiff : (lNum l a : K) - v * (lNum l b : K) ≠ 0 := by
    rcases le_abs.mp hv with hv1 | hvn1
    · have hmul : (lNum l b : K) ≤ v * (lNum l b : K) :=
        le_mul_of_one_le_left (hpa_pos.trans hlt).le hv1
      linarith
    · have hvb : 0 ≤ -v * (lNum l b : K) :=
        mul_nonneg (by linarith) (hpa_pos.trans hlt).le
      linarith
  exact mul_ne_zero hS hdiff

/-- Over any linearly ordered field `K`, if `1 ≤ l`, `2 ≤ t`, and `1 ≤ |v|`, then
`(cdNorm P_n)⁻¹ • star P_n` is a two-sided inverse of `P_n`. -/
theorem isTwoSidedInverse_lElem_negOneSnocParam {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {l t : ℕ} (hl : 1 ≤ l) (ht : 2 ≤ t) {v : K} (hv : 1 ≤ |v|)
    (n : ℕ) :
    NonAssocRing.IsTwoSidedInverse (lElem K (negOneSnocParam t v) l n)
      ((cdNorm (lElem K (negOneSnocParam t v) l n))⁻¹ •
        star (lElem K (negOneSnocParam t v) l n)) :=
  isTwoSidedInverse_inv_smul_star (cdNorm_lElem_negOneSnocParam_ne_zero hl ht hv n)

/-- Over any linearly ordered field `K`, if `1 ≤ l`, `2 ≤ t`, and `1 ≤ |v|`, then
`lElem K (negOneSnocParam t v) l n` is two-sided invertible for every `n : ℕ`. -/
theorem exists_isTwoSidedInverse_lElem_negOneSnocParam {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {l t : ℕ} (hl : 1 ≤ l) (ht : 2 ≤ t) {v : K} (hv : 1 ≤ |v|)
    (n : ℕ) :
    ∃ y : Tower K t (negOneSnocParam t v),
      NonAssocRing.IsTwoSidedInverse (lElem K (negOneSnocParam t v) l n) y :=
  exists_isTwoSidedInverse_of_cdNorm_ne_zero (cdNorm_lElem_negOneSnocParam_ne_zero hl ht hv n)

private lemma one_le_abs_of_not_mem_Ioo {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {v : K} (hv : v ∉ Set.Ioo (-1 : K) 1) : 1 ≤ |v| := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hv
  rcases hv with hle | hge
  · exact le_trans (by linarith) (neg_le_abs v)
  · exact hge.trans (le_abs_self v)

/-- Over `ℝ`, for `1 ≤ l`, `2 ≤ t`, and `v ∉ Set.Ioo (-1 : ℝ) 1`, every $l$-element
`lElem ℝ (negOneSnocParam t v) l n` is two-sided invertible. -/
theorem exists_isTwoSidedInverse_lElem_real_of_not_mem_Ioo {l t : ℕ} (hl : 1 ≤ l) (ht : 2 ≤ t)
    {v : ℝ} (hv : v ∉ Set.Ioo (-1 : ℝ) 1) (n : ℕ) :
    ∃ y : Tower ℝ t (negOneSnocParam t v),
      NonAssocRing.IsTwoSidedInverse (lElem ℝ (negOneSnocParam t v) l n) y :=
  exists_isTwoSidedInverse_lElem_negOneSnocParam hl ht (one_le_abs_of_not_mem_Ioo hv) n

/-- Over `ℚ`, for `1 ≤ l`, `2 ≤ t`, and `v ∉ Set.Ioo (-1 : ℚ) 1`, every $l$-element
`lElem ℚ (negOneSnocParam t v) l n` is two-sided invertible. -/
theorem exists_isTwoSidedInverse_lElem_rat_of_not_mem_Ioo {l t : ℕ} (hl : 1 ≤ l) (ht : 2 ≤ t)
    {v : ℚ} (hv : v ∉ Set.Ioo (-1 : ℚ) 1) (n : ℕ) :
    ∃ y : Tower ℚ t (negOneSnocParam t v),
      NonAssocRing.IsTwoSidedInverse (lElem ℚ (negOneSnocParam t v) l n) y :=
  exists_isTwoSidedInverse_lElem_negOneSnocParam hl ht (one_le_abs_of_not_mem_Ioo hv) n

private lemma not_exists_isTwoSidedInverse_of_cdNorm_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {t : ℕ} (ht : t ≤ 3) {γ : Fin t → R} {x : Tower R t γ} (hx : cdNorm x = 0) :
    ¬ ∃ y : Tower R t γ, NonAssocRing.IsTwoSidedInverse x y := by
  rintro ⟨y, -, hxy⟩
  have h := congrArg cdNorm hxy
  rw [cdNorm_mul_of_le_three ht γ x y, hx, zero_mul, cdNorm_one] at h
  exact zero_ne_one h

/-- Finite-field counterexample (`q = 3`): in `Tower (ZMod 3) t (-1)` (`2 ≤ t`, `l = 2`), every
$l$-element has norm `0` modulo `3`. -/
theorem cdNorm_lElem_zmod_three_eq_zero {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    cdNorm (lElem (ZMod 3) (negOneSnocParam t (-1 : ZMod 3)) 2 n) = 0 := by
  rw [cdNorm_lElem_neg_one ht 2 n]
  have hdvd : 3 ∣ lSeqProd 2 t := by
    rw [lSeqProd_eq_prod_Icc]
    have h2mem : 2 ∈ Finset.Icc 2 t := Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
    have h2dvd : lSeqFactor 2 2 ∣ ∏ k ∈ Finset.Icc 2 t,
        lSeqFactor 2 k :=
      Finset.dvd_prod_of_mem _ h2mem
    exact dvd_trans (by decide : 3 ∣ lSeqFactor 2 2) h2dvd
  rw [(ZMod.natCast_eq_zero_iff _ 3).mpr hdvd, zero_mul]

/-- Finite-field counterexample (`q = 3`, non-invertibility): `3` is prime,
`ringChar (ZMod 3) ≠ 2`, `-1 ∉ Set.Ioo (-1) 1`, and `(-1 : ZMod 3) ≠ 0`, yet no Pell quaternion
`lElem (ZMod 3) (negOneSnocParam 2 (-1)) 2 n` has a two-sided inverse. -/
theorem not_exists_isTwoSidedInverse_lElem_zmod_three :
    Nat.Prime 3 ∧ ringChar (ZMod 3) ≠ 2 ∧ ((-1 : ℝ) ∉ Set.Ioo (-1 : ℝ) 1) ∧
      (-1 : ZMod 3) ≠ 0 ∧
      ∀ n : ℕ, ¬ ∃ y : Tower (ZMod 3) 2 (negOneSnocParam 2 (-1 : ZMod 3)),
        NonAssocRing.IsTwoSidedInverse (lElem (ZMod 3) (negOneSnocParam 2 (-1 : ZMod 3)) 2 n) y :=
  ⟨by decide, by rw [ZMod.ringChar_zmod_n]; decide, fun h ↦ by linarith [h.1], by decide,
    fun n ↦ not_exists_isTwoSidedInverse_of_cdNorm_eq_zero (by decide)
      (cdNorm_lElem_zmod_three_eq_zero le_rfl n)⟩

/-- Finite-field counterexample (`q = 5`, `n = 0`): even with `Nat.Coprime 5 (lSeqProd 2 2)`, `P_0`
has norm `0` and is not invertible in `Tower (ZMod 5) 2 (negOneSnocParam 2 (-1))`. -/
theorem not_exists_isTwoSidedInverse_lElem_zmod_five_zero :
    Nat.Prime 5 ∧ ringChar (ZMod 5) ≠ 2 ∧ ((-1 : ℝ) ∉ Set.Ioo (-1 : ℝ) 1) ∧
      (-1 : ZMod 5) ≠ 0 ∧ Nat.Coprime 5 (lSeqProd 2 2) ∧
      ¬ ∃ y : Tower (ZMod 5) 2 (negOneSnocParam 2 (-1 : ZMod 5)),
        NonAssocRing.IsTwoSidedInverse
          (lElem (ZMod 5) (negOneSnocParam 2 (-1 : ZMod 5)) 2 0) y := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, by rw [ZMod.ringChar_zmod_n]; decide, fun h ↦ by linarith [h.1], by decide,
    by decide, not_exists_isTwoSidedInverse_of_cdNorm_eq_zero (by decide) ?_⟩
  rw [cdNorm_lElem_neg_one le_rfl 2 0, lSeqProd_two]
  decide

end Prop31

/-! ### 6. Theorem 3.2: rank of apparition, `ZMod q` invertibility, and non-idempotence -/

section RankOfApparition

open LinearRecurrence

/-- Lucas-pair instance for the $l$-number sequence `(p_n)_{n ≥ 0}` with `1 ≤ l`: characteristic
roots `(l ± √(l ^ 2 + 4)) / 2` and parameters `(P, Q) = (l, -1)`. -/
theorem isLucasPair_lNum {l : ℕ} (hl : 1 ≤ l) :
    IsLucasPair
      ((((l : ℝ) + Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2 : ℝ) : ℂ)
      ((((l : ℝ) - Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2 : ℝ) : ℂ)
      (l : ℤ) (-1) := by
  set α : ℝ := ((l : ℝ) + Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2
  set β : ℝ := ((l : ℝ) - Real.sqrt ((l : ℝ) ^ 2 + 4)) / 2
  have hl_real : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hsq : Real.sqrt ((l : ℝ) ^ 2 + 4) ^ 2 = (l : ℝ) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  have hsqrt_gt : (2 : ℝ) < Real.sqrt ((l : ℝ) ^ 2 + 4) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hα_gt : (1 : ℝ) < α := by dsimp [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hmul_real : α * β = -1 := by
    dsimp [α, β]
    nlinarith
  have hβ_neg : β < 0 := by nlinarith
  refine ⟨by dsimp [α, β]; norm_cast; ring, by exact_mod_cast hmul_real, by omega, by decide,
    isCoprime_one_right.neg_right, fun k hk hpow ↦ ?_⟩
  have hdiv : 1 < ‖(α : ℂ) / (β : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hα_pos, abs_of_neg hβ_neg, one_lt_div (by linarith)]
    have hneg_beta_lt : -β < 1 := by nlinarith
    linarith
  have h1 := one_lt_pow₀ hdiv (by omega : k ≠ 0)
  rw [← norm_pow, hpow, norm_one] at h1
  exact lt_irrefl 1 h1

/-- Existence of the least positive index `d` with `q ∣ lNum l d` for any prime `q`. -/
theorem exists_isLeast_pos_dvd_lNum (l : ℕ) {q : ℕ} (hq : q.Prime) :
    ∃ d : ℕ, IsLeast {k : ℕ | 0 < k ∧ q ∣ lNum l k} d := by
  obtain ⟨k, hk1, hdvd⟩ := exists_pos_dvd_lehmerSeqInt ((l : ℤ) ^ 2) hq.one_lt.le
    (by simp : Nat.Coprime q (-1 : ℤ).natAbs)
  have hdvd' : q ∣ lNum l k := by
    rw [← Int.natCast_dvd_natCast, coe_lNum_eq_lucasSeqInt]
    exact dvd_trans hdvd (lehmerSeqInt_dvd_lucasSeqInt (l : ℤ) (-1) k)
  let S : Set ℕ := {k : ℕ | 0 < k ∧ q ∣ lNum l k}
  have hne : S.Nonempty := ⟨k, hk1, hdvd'⟩
  exact ⟨sInf S, Nat.sInf_mem hne, fun m hm ↦ Nat.sInf_le hm⟩

/-- Identification of the least positive index `d` with `q ∣ lNum l d` with `lucasRank l (-1) q`. -/
theorem isLeast_pos_dvd_lNum_eq_lucasRank {l q d : ℕ} (hq : q.Prime)
    (hd : IsLeast {k : ℕ | 0 < k ∧ q ∣ lNum l k} d) :
    d = lucasRank (l : ℤ) (-1) q := by
  have hset : {k : ℕ | 1 ≤ k ∧ (q : ℤ) ∣ lucasSeqInt (l : ℤ) (-1) k} =
      {k : ℕ | 0 < k ∧ q ∣ lNum l k} := by
    ext k
    simp only [Set.mem_ofPred_eq, ← coe_lNum_eq_lucasSeqInt, Int.natCast_dvd_natCast]
    exact and_congr_left' (by omega)
  have hif : 1 ≤ q ∧ Nat.Coprime q (-1 : ℤ).natAbs := ⟨hq.one_lt.le, by simp⟩
  rw [lucasRank_def, ite_eq_left_iff.mpr fun h ↦ absurd hif h, hset]
  exact le_antisymm (hd.2 (Nat.sInf_mem ⟨d, hd.1⟩)) (Nat.sInf_le hd.1)

/-- For `1 ≤ l`, prime `q`, and the least positive index `d` with `q ∣ lNum l d`,
`q ∣ lNum l n ↔ d ∣ n` for every `n : ℕ`. -/
theorem dvd_lNum_iff_of_isLeast {l q d : ℕ} (hl : 1 ≤ l) (hq : q.Prime)
    (hd : IsLeast {k : ℕ | 0 < k ∧ q ∣ lNum l k} d) (n : ℕ) :
    q ∣ lNum l n ↔ d ∣ n := by
  have hrank : d = lucasRank (l : ℤ) (-1) q := isLeast_pos_dvd_lNum_eq_lucasRank hq hd
  have hqneg : ¬ (q : ℤ) ∣ (-1 : ℤ) := fun h ↦ by
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
    exact hq.not_dvd_one hq1
  rw [hrank, ← Int.natCast_dvd_natCast, coe_lNum_eq_lucasSeqInt]
  exact @IsLucasPair.dvd_lucasSeqInt_iff _ _ (l : ℤ) (-1) (isLucasPair_lNum hl) q hq hqneg n

end RankOfApparition

section Thm32

open PaperLib.CayleyDickson (Tower)
open PaperLib.CayleyDickson.Tower

private lemma cdNorm_lElem_zmod_ne_zero_of_even {l t q d : ℕ} (hq : q.Prime) (hl : 1 ≤ l)
    (ht : 2 ≤ t) (hcop : Nat.Coprime q (lSeqProd l t))
    (hd : IsLeast {k : ℕ | 0 < k ∧ q ∣ lNum l k} d) (hdeven : Even d)
    (n : ℕ) :
    cdNorm (lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [cdNorm_lElem_neg_one_of_one_le (by omega) (fun _ ↦ rfl) l n]
  have hS_ne : (lSeqProd l t : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff _ q).mp h0
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hp_ne : (lNum l (2 * n + 2 ^ t - 1) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd_q : q ∣ lNum l (2 * n + 2 ^ t - 1) :=
      (ZMod.natCast_eq_zero_iff _ q).mp h0
    have hdvd_d : d ∣ 2 * n + 2 ^ t - 1 :=
      (dvd_lNum_iff_of_isLeast hl hq hd (2 * n + 2 ^ t - 1)).mp hdvd_q
    have heven_idx : Even (2 * n + 2 ^ t - 1) :=
      even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hdeven) hdvd_d)
    have h2pow : 2 ≤ 2 ^ t :=
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    have h2even : Even (2 ^ t) := by
      rw [show t = (t - 1) + 1 by omega, pow_succ']
      exact even_two_mul _
    have hodd_idx : Odd (2 * n + 2 ^ t - 1) := by
      rw [Nat.odd_iff]
      obtain ⟨u, hu⟩ := h2even
      omega
    exact Nat.not_odd_iff_even.mpr heven_idx hodd_idx
  exact mul_ne_zero hS_ne hp_ne

/-- Under `hq : q.Prime`, `1 ≤ l`, `2 ≤ t`, `Nat.Coprime q (lSeqProd l t)`, and an even rank of
apparition `d`, `(cdNorm P_n)⁻¹ • star P_n` is a two-sided inverse of `P_n` in
`Tower (ZMod q) t (fun _ ↦ -1)` for every `n : ℕ`. -/
theorem isTwoSidedInverse_lElem_zmod_of_even {l t q d : ℕ} (hq : q.Prime) (hl : 1 ≤ l)
    (ht : 2 ≤ t) (hcop : Nat.Coprime q (lSeqProd l t))
    (hd : IsLeast {k : ℕ | 0 < k ∧ q ∣ lNum l k} d) (hdeven : Even d)
    (n : ℕ) :
    NonAssocRing.IsTwoSidedInverse (lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n)
      ((cdNorm (lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n))⁻¹ •
        star (lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n)) := by
  have : Fact q.Prime := ⟨hq⟩
  exact isTwoSidedInverse_inv_smul_star
    (cdNorm_lElem_zmod_ne_zero_of_even hq hl ht hcop hd hdeven n)

/-- Under `hq : q.Prime`, `1 ≤ l`, `2 ≤ t`, `Nat.Coprime q (lSeqProd l t)`, and an even rank of
apparition `d`, every $l$-element `lElem (ZMod q) (fun _ ↦ -1) l n` is two-sided invertible for all
`n : ℕ`. -/
theorem exists_isTwoSidedInverse_lElem_zmod_of_even {l t q d : ℕ} (hq : q.Prime) (hl : 1 ≤ l)
    (ht : 2 ≤ t) (hcop : Nat.Coprime q (lSeqProd l t))
    (hd : IsLeast {k : ℕ | 0 < k ∧ q ∣ lNum l k} d) (hdeven : Even d)
    (n : ℕ) :
    ∃ y : Tower (ZMod q) t (fun _ : Fin t ↦ (-1 : ZMod q)),
      NonAssocRing.IsTwoSidedInverse (lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n) y :=
  ⟨_, isTwoSidedInverse_lElem_zmod_of_even hq hl ht hcop hd hdeven n⟩

/-- For `t = 2` or `t = 3`, `q.Prime`, `1 ≤ l`, `Nat.Coprime q (lSeqProd l t)`, and odd rank of
apparition `d ∣ 2 ^ t - 1`, no $l$-element in `Tower (ZMod q) t (fun _ ↦ -1)` satisfies
`P_n * P_n = P_n`. -/
theorem lElem_mul_self_ne_lElem_zmod_of_odd_dvd {l t q d : ℕ} (ht : t = 2 ∨ t = 3)
    (hq : q.Prime) (hl : 1 ≤ l) (hcop : Nat.Coprime q (lSeqProd l t))
    (hd : IsLeast {k : ℕ | 0 < k ∧ q ∣ lNum l k} d) (hdodd : Odd d)
    (hddvd : d ∣ 2 ^ t - 1) (n : ℕ) :
    lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n *
        lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n ≠
      lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n := by
  have : Fact q.Prime := ⟨hq⟩
  have ht2 : 2 ≤ t := by rcases ht with rfl | rfl <;> omega
  have ht3 : t ≤ 3 := by rcases ht with rfl | rfl <;> omega
  set P := lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n
  intro hsq
  have hP0 : P ≠ 0 := lElem_ne_zero (by omega) _ l n
  have hP1 : P ≠ 1 := lElem_ne_one ht2 _ l n
  have hPsub1_ne : P - 1 ≠ 0 := sub_ne_zero.mpr hP1
  have hmul1 : P * (P - 1) = 0 := by rw [mul_sub, mul_one, hsq, sub_self]
  have hmul2 : (P - 1) * P = 0 := by rw [sub_mul, one_mul, hsq, sub_self]
  have hnorm1 : cdNorm P = 0 :=
    (exists_mul_eq_zero_of_le_three_iff_cdNorm_eq_zero ht3 _ hP0).mp ⟨P - 1, hPsub1_ne, hmul1⟩
  have hnorm2 : cdNorm (P - 1) = 0 :=
    (exists_mul_eq_zero_of_le_three_iff_cdNorm_eq_zero ht3 _ hPsub1_ne).mp ⟨P, hP0, hmul2⟩
  have hnorm_eq : (lSeqProd l t : ZMod q) *
      (lNum l (2 * n + 2 ^ t - 1) : ZMod q) = 0 := by
    rw [← cdNorm_lElem_neg_one_of_one_le (by omega) (fun _ ↦ rfl) l n]
    exact hnorm1
  have hS_ne : (lSeqProd l t : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff _ q).mp h0
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hp_idx0 : (lNum l (2 * n + 2 ^ t - 1) : ZMod q) = 0 :=
    (mul_eq_zero.mp hnorm_eq).resolve_left hS_ne
  have hdvd_idx : d ∣ 2 * n + 2 ^ t - 1 :=
    (dvd_lNum_iff_of_isLeast hl hq hd (2 * n + 2 ^ t - 1)).mp
      ((ZMod.natCast_eq_zero_iff _ q).mp hp_idx0)
  have h1pow : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
  have hsplit : 2 * n + 2 ^ t - 1 = 2 * n + (2 ^ t - 1) := by omega
  rw [hsplit] at hdvd_idx
  have hdvd_2n : d ∣ 2 * n := (Nat.dvd_add_left hddvd).mp hdvd_idx
  have hcop_d2 : Nat.Coprime d 2 := hdodd.coprime_two_right
  have hdvd_n : d ∣ n := hcop_d2.dvd_of_dvd_mul_left hdvd_2n
  have hq_pn : q ∣ lNum l n :=
    (dvd_lNum_iff_of_isLeast hl hq hd n).mpr hdvd_n
  have hpn0 : (lNum l n : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hq_pn
  rw [cdNorm_lElem_sub_one, hnorm1, hpn0, mul_zero, sub_zero, zero_add] at hnorm2
  exact one_ne_zero hnorm2

/-- For `t = 2` or `t = 3`, `q.Prime`, `1 ≤ l`, `Nat.Coprime q (lSeqProd l t)`, and odd rank of
apparition `d ∣ 2 ^ t - 1`, no $l$-element in `Tower (ZMod q) t (fun _ ↦ -1)` is a nontrivial
idempotent. -/
theorem not_isNontrivialIdempotent_lElem_zmod_of_odd_dvd {l t q d : ℕ} (ht : t = 2 ∨ t = 3)
    (hq : q.Prime) (hl : 1 ≤ l) (hcop : Nat.Coprime q (lSeqProd l t))
    (hd : IsLeast {k : ℕ | 0 < k ∧ q ∣ lNum l k} d) (hdodd : Odd d)
    (hddvd : d ∣ 2 ^ t - 1) (n : ℕ) :
    ¬ IsNontrivialIdempotent (lElem (ZMod q) (fun _ : Fin t ↦ (-1 : ZMod q)) l n) :=
  fun h ↦ lElem_mul_self_ne_lElem_zmod_of_odd_dvd ht hq hl hcop hd hdodd hddvd n h.2.2

/-! ### 7. Concrete non-vacuity checks -/

/-- Joint satisfiability witness for even-rank `ZMod q` invertibility at `l = 2, t = 2, q = 7,
d = 6`. -/
example (n : ℕ) :
    ∃ y : Tower (ZMod 7) 2 (fun _ : Fin 2 ↦ (-1 : ZMod 7)),
      NonAssocRing.IsTwoSidedInverse
        (lElem (ZMod 7) (fun _ : Fin 2 ↦ (-1 : ZMod 7)) 2 n) y := by
  have hd : IsLeast {k : ℕ | 0 < k ∧ 7 ∣ lNum 2 k} 6 := by
    refine ⟨by decide, fun k hk ↦ ?_⟩
    by_contra! hlt
    interval_cases k
    · exact absurd hk.1 (by decide)
    all_goals revert hk; decide
  exact exists_isTwoSidedInverse_lElem_zmod_of_even (l := 2) (t := 2) (q := 7) (d := 6)
    (by decide) (by decide) le_rfl (by decide) hd (by decide) n

/-- Joint satisfiability witness for odd-rank `ZMod q` non-idempotence at `l = 2, t = 2, q = 5,
d = 3`. -/
example (n : ℕ) :
    ¬ IsNontrivialIdempotent
      (lElem (ZMod 5) (fun _ : Fin 2 ↦ (-1 : ZMod 5)) 2 n) := by
  have hd : IsLeast {k : ℕ | 0 < k ∧ 5 ∣ lNum 2 k} 3 := by
    refine ⟨by decide, fun k hk ↦ ?_⟩
    by_contra! hlt
    interval_cases k
    · exact absurd hk.1 (by decide)
    all_goals revert hk; decide
  exact not_isNontrivialIdempotent_lElem_zmod_of_odd_dvd (l := 2) (t := 2) (q := 5) (d := 3)
    (Or.inl rfl) (by decide) (by decide) (by decide) hd (by decide) (by decide) n

/-- Joint satisfiability witness for ordered-field invertibility at `K = ℚ, v = 3, l = 1, t = 3`. -/
example (n : ℕ) :
    ∃ y : Tower ℚ 3 (negOneSnocParam 3 (3 : ℚ)),
      NonAssocRing.IsTwoSidedInverse (lElem ℚ (negOneSnocParam 3 (3 : ℚ)) 1 n) y :=
  exists_isTwoSidedInverse_lElem_rat_of_not_mem_Ioo (l := 1) (t := 3) (v := (3 : ℚ))
    le_rfl (by decide) (fun h ↦ by norm_num at h) n

end Thm32

end Papers.arxiv_1807_05601
