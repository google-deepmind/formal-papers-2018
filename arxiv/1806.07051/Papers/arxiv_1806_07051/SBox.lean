module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Saha, Krishnendu Rarhi, Abhishek
   Bhattacharya, "Systematization of a 256-bit lightweight block cipher Marvin",
   arXiv:1806.07051, https://arxiv.org/abs/1806.07051. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_1806_07051.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact Cryptanalysis of Marvin's 4-Bit S-Box (Algorithm 3, `main.tex:187-218`)

This module completely characterizes the 4-bit S-box `marvinSBoxFun` specified in Algorithm 3
(`main.tex:192-209`) of `arXiv:1806.07051`:

## Main results

* **Confirmed properties (`main.tex:190-191`)**:
  * `marvinSBoxEquiv`: `marvinSBoxFun` is a bijection on `Fin 4 → ZMod 2` with explicit 4-AND,
    4-XOR inverse `marvinSBoxInvFun`.
  * `boolAlgebraicDegree`, `boolAlgebraicDegree_eq_totalDegree_of_isMultilinearPoly`, and
    `marvinSBox_algebraicDegree_eq_three`: the vectorial algebraic degree of Algorithm 3 over
    `MvPolynomial (Fin 4) (ZMod 2)` is exactly `3` (coordinate degrees `3, 2, 2, 3`).
  * `marvinSBox_maxAbsWalsh_eq_eight` and `marvinSBox_maxLinearCorr_eq_half`: its maximum
    nontrivial Walsh–Hadamard magnitude is `8`, giving maximum linear correlation `2⁻¹`
    (`marvinSBox_maxLinearPotential_eq_quarter` gives squared correlation `2⁻²`).
* **Refuted claims (`main.tex:189-190, 313`)**:
  * `not_involutive_marvinSBox`: `marvinSBoxFun` is **not** involutive (witness
    `![0, 0, 1, 1]`, whose orbit is the 3-cycle `0x3 ↦ 0xb ↦ 0x5 ↦ 0x3`; its exact order is `6`,
    proved in `orderOf_marvinSBoxEquiv`).
  * `marvinSBox_diffUniformity_eq_eight`, `marvinSBox_maxDiffProb_eq_half`, and
    `marvinSBox_maxDiffProb_ne_quarter`: its differential uniformity is `8` (maximum nontrivial
    differential probability `8/16 = 2⁻¹ ≠ 2⁻²`, witnessed by `Δin = ![1, 0, 0, 0]`,
    `Δout = ![0, 1, 0, 0]`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1806_07051

/-! ### 1. Bijectivity, explicit inverse, and order 6 (refuting involutivity) -/

/-- Explicit inverse of Marvin's 4-bit S-box (reversing the four steps of Algorithm 3). -/
@[expose] def marvinSBoxInvFun (v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  let p := v 0
  let x := v 1
  let s := v 2
  let t := v 3
  let b := p + t * s
  let c := t + s * b
  let d := s + x * c
  let a := x + b * c
  ![a, b, c, d]

private def vec4OfFin16 (k : Fin 16) : Fin 4 → ZMod 2 :=
  ![((k.val / 8 % 2 : ℕ) : ZMod 2), ((k.val / 4 % 2 : ℕ) : ZMod 2),
    ((k.val / 2 % 2 : ℕ) : ZMod 2), ((k.val % 2 : ℕ) : ZMod 2)]

private def fin16OfVec4 (v : Fin 4 → ZMod 2) : Fin 16 :=
  ⟨8 * (v 0).val + 4 * (v 1).val + 2 * (v 2).val + (v 3).val, by
    have h0 : (v 0).val < 2 := ZMod.val_lt (v 0)
    have h1 : (v 1).val < 2 := ZMod.val_lt (v 1)
    have h2 : (v 2).val < 2 := ZMod.val_lt (v 2)
    have h3 : (v 3).val < 2 := ZMod.val_lt (v 3)
    omega⟩

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma vec4OfFin16_fin16OfVec4 (v : Fin 4 → ZMod 2) :
    vec4OfFin16 (fin16OfVec4 v) = v := by
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  rcases zmod2_cases (v 0) with h0 | h0 <;> rcases zmod2_cases (v 1) with h1 | h1 <;>
    rcases zmod2_cases (v 2) with h2 | h2 <;> rcases zmod2_cases (v 3) with h3 | h3 <;>
    · rw [hv, h0, h1, h2, h3]
      decide

private lemma fin16OfVec4_vec4OfFin16 (k : Fin 16) :
    fin16OfVec4 (vec4OfFin16 k) = k := by
  fin_cases k <;> decide

private def vec4EquivFin16 : (Fin 4 → ZMod 2) ≃ Fin 16 where
  toFun := fin16OfVec4
  invFun := vec4OfFin16
  left_inv := vec4OfFin16_fin16OfVec4
  right_inv := fin16OfVec4_vec4OfFin16

private lemma forall_vec4_iff (P : (Fin 4 → ZMod 2) → Prop) :
    (∀ v : Fin 4 → ZMod 2, P v) ↔ ∀ k : Fin 16, P (vec4OfFin16 k) :=
  ⟨fun h k ↦ h (vec4OfFin16 k), fun h v ↦ vec4OfFin16_fin16OfVec4 v ▸ h (fin16OfVec4 v)⟩

/-- `marvinSBoxInvFun` is a left inverse of `marvinSBoxFun`. -/
theorem marvinSBoxInvFun_leftInverse : Function.LeftInverse marvinSBoxInvFun marvinSBoxFun := by
  rw [Function.LeftInverse, forall_vec4_iff]
  intro k
  fin_cases k <;> decide

/-- `marvinSBoxInvFun` is a right inverse of `marvinSBoxFun`. -/
theorem marvinSBoxInvFun_rightInverse : Function.RightInverse marvinSBoxInvFun marvinSBoxFun := by
  rw [Function.RightInverse, Function.LeftInverse, forall_vec4_iff]
  intro k
  fin_cases k <;> decide

/-- Marvin's 4-bit S-box as a permutation `Equiv.Perm (Fin 4 → ZMod 2)`. -/
def marvinSBoxEquiv : Equiv.Perm (Fin 4 → ZMod 2) where
  toFun := marvinSBoxFun
  invFun := marvinSBoxInvFun
  left_inv := marvinSBoxInvFun_leftInverse
  right_inv := marvinSBoxInvFun_rightInverse

@[simp] theorem marvinSBoxEquiv_apply (v : Fin 4 → ZMod 2) :
    marvinSBoxEquiv v = marvinSBoxFun v := by
  rfl

@[simp] theorem marvinSBoxEquiv_symm_apply (v : Fin 4 → ZMod 2) :
    marvinSBoxEquiv.symm v = marvinSBoxInvFun v := by
  rfl

/-- `marvinSBoxFun` is bijective on `Fin 4 → ZMod 2`. -/
theorem marvinSBoxFun_bijective : Function.Bijective marvinSBoxFun :=
  marvinSBoxEquiv.bijective

/-- `marvinSBoxFun` fixes the all-zero nibble `0`. -/
theorem marvinSBoxFun_zero : marvinSBoxFun 0 = 0 := by
  decide

/-- Explicit evaluation on `0x3 = ![0, 0, 1, 1]`: `S(0x3) = 0xb = ![1, 0, 1, 1]`. -/
theorem marvinSBoxFun_three :
    marvinSBoxFun ![0, 0, 1, 1] = ![1, 0, 1, 1] := by
  decide

/-- Explicit double evaluation on `0x3`: `S(S(0x3)) = 0x5 = ![0, 1, 0, 1]`. -/
theorem marvinSBoxFun_twice_three :
    marvinSBoxFun (marvinSBoxFun ![0, 0, 1, 1]) = ![0, 1, 0, 1] := by
  decide

/-- **Refutation of Algorithm 3 involutivity (`main.tex:189, 313`)**:
the 4-bit S-box specified in Algorithm 3 (`main.tex:192-209`) is **not** involutive;
on `v = ![0, 0, 1, 1]`, `S (S v) = ![0, 1, 0, 1] ≠ v`. -/
theorem not_involutive_marvinSBox : ¬ Function.Involutive marvinSBoxFun := by
  intro hinv
  have h := hinv ![0, 0, 1, 1]
  rw [marvinSBoxFun_twice_three] at h
  exact absurd (congrFun h 1) (by decide)

/-- `marvinSBoxEquiv` has sixth power equal to the identity permutation. -/
theorem marvinSBoxEquiv_pow_six : marvinSBoxEquiv ^ 6 = 1 := by
  ext v : 1
  revert v
  rw [forall_vec4_iff]
  intro k
  fin_cases k <;> decide

/-- The exact permutation order of Marvin's Algorithm 3 S-box is `6` (not `2`). -/
theorem orderOf_marvinSBoxEquiv : orderOf marvinSBoxEquiv = 6 := by
  have h6 : marvinSBoxEquiv ^ 6 = 1 := marvinSBoxEquiv_pow_six
  have hdvd : orderOf marvinSBoxEquiv ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hne1 : marvinSBoxEquiv ^ 1 ≠ 1 := by
    intro h
    have hv := congrArg (fun e : Equiv.Perm (Fin 4 → ZMod 2) ↦ e ![0, 0, 1, 1]) h
    simp only [pow_one, Equiv.Perm.one_apply, marvinSBoxEquiv_apply, marvinSBoxFun_three] at hv
    exact absurd (congrFun hv 0) (by decide)
  have hne2 : marvinSBoxEquiv ^ 2 ≠ 1 := by
    intro h
    have hv := congrArg (fun e : Equiv.Perm (Fin 4 → ZMod 2) ↦ e ![0, 0, 1, 1]) h
    simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, marvinSBoxEquiv_apply,
      marvinSBoxFun_twice_three] at hv
    exact absurd (congrFun hv 1) (by decide)
  have hne3 : marvinSBoxEquiv ^ 3 ≠ 1 := by
    intro h
    have hv := congrArg (fun e : Equiv.Perm (Fin 4 → ZMod 2) ↦ e ![0, 0, 0, 1]) h
    have hval : (marvinSBoxEquiv ^ 3) ![0, 0, 0, 1] = ![0, 0, 1, 0] := by decide
    rw [hval, Equiv.Perm.one_apply] at hv
    exact absurd (congrFun hv 2) (by decide)
  have hle : orderOf marvinSBoxEquiv ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < orderOf marvinSBoxEquiv := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨6, by omega, h6⟩)
  have hne4 : orderOf marvinSBoxEquiv ≠ 4 := fun h4 ↦ by
    rw [h4] at hdvd; exact absurd hdvd (by decide)
  have hne5 : orderOf marvinSBoxEquiv ≠ 5 := fun h5 ↦ by
    rw [h5] at hdvd; exact absurd hdvd (by decide)
  have hcases : orderOf marvinSBoxEquiv = 1 ∨ orderOf marvinSBoxEquiv = 2 ∨
      orderOf marvinSBoxEquiv = 3 ∨ orderOf marvinSBoxEquiv = 6 := by omega
  rcases hcases with ho | ho | ho | ho
  · have hp := pow_orderOf_eq_one marvinSBoxEquiv
    rw [ho] at hp
    exact absurd hp hne1
  · have hp := pow_orderOf_eq_one marvinSBoxEquiv
    rw [ho] at hp
    exact absurd hp hne2
  · have hp := pow_orderOf_eq_one marvinSBoxEquiv
    rw [ho] at hp
    exact absurd hp hne3
  · exact ho

/-! ### 2. Algebraic degree = 3 (`main.tex:190`) over `MvPolynomial (Fin n) (ZMod 2)` -/

/-- A multivariate polynomial over `ZMod 2` is multilinear (squarefree, ANF form) when every
variable appears with exponent at most `1` in every monomial of its support. -/
def IsMultilinearPoly {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ 1

theorem IsMultilinearPoly.le_one {n : ℕ} {p : MvPolynomial (Fin n) (ZMod 2)}
    (hp : IsMultilinearPoly p) {m : Fin n →₀ ℕ} (hm : m ∈ p.support) (i : Fin n) :
    m i ≤ 1 :=
  hp m hm i

/-- Algebraic degree of a Boolean function `f : (Fin n → ZMod 2) → ZMod 2`: minimum total degree
of an `n`-variable polynomial over `ZMod 2` evaluating to `f` on `Fin n → ZMod 2`. -/
noncomputable def boolAlgebraicDegree {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial (Fin n) (ZMod 2),
    p.totalDegree = d ∧ ∀ v : Fin n → ZMod 2, MvPolynomial.eval v p = f v}

/-- Clamp every positive exponent of a monomial to `1` (reduction modulo `Xᵢ² - Xᵢ`). -/
private noncomputable def clampExp {n : ℕ} (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.mapRange (fun e ↦ if e = 0 then 0 else 1) (by simp)

/-- Reduce any polynomial over `ZMod 2` modulo `Xᵢ² - Xᵢ` to an evaluation-equivalent
multilinear polynomial of no larger total degree. -/
noncomputable def reduceSquarefree {n : ℕ} (q : MvPolynomial (Fin n) (ZMod 2)) :
    MvPolynomial (Fin n) (ZMod 2) :=
  ∑ m ∈ q.support, MvPolynomial.monomial (clampExp m) (q.coeff m)

private lemma clampExp_le_one {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) : clampExp m i ≤ 1 := by
  simp only [clampExp, Finsupp.mapRange_apply]
  split_ifs <;> omega

private lemma clampExp_le {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) : clampExp m i ≤ m i := by
  simp only [clampExp, Finsupp.mapRange_apply]
  split_ifs with h <;> omega

theorem isMultilinearPoly_reduceSquarefree {n : ℕ} (q : MvPolynomial (Fin n) (ZMod 2)) :
    IsMultilinearPoly (reduceSquarefree q) := by
  intro m hm i
  classical
  have hsub : (reduceSquarefree q).support ⊆
      q.support.biUnion (fun m' ↦ (MvPolynomial.monomial (clampExp m') (q.coeff m')).support) := by
    unfold reduceSquarefree
    exact MvPolynomial.support_sum
  rcases Finset.mem_biUnion.mp (hsub hm) with ⟨m', _, hm'⟩
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  subst heq
  exact clampExp_le_one m' i

theorem totalDegree_reduceSquarefree_le {n : ℕ} (q : MvPolynomial (Fin n) (ZMod 2)) :
    (reduceSquarefree q).totalDegree ≤ q.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hsub : (reduceSquarefree q).support ⊆
      q.support.biUnion (fun m' ↦ (MvPolynomial.monomial (clampExp m') (q.coeff m')).support) := by
    unfold reduceSquarefree
    exact MvPolynomial.support_sum
  rcases Finset.mem_biUnion.mp (hsub hm) with ⟨m', hm'q, hm'⟩
  have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  subst heq
  have hle_sum : (clampExp m').sum (fun _ e ↦ e) ≤ m'.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.sum_le_sum fun i _ ↦ clampExp_le m' i
  exact le_trans hle_sum (MvPolynomial.le_totalDegree hm'q)

theorem eval_reduceSquarefree {n : ℕ} (q : MvPolynomial (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    MvPolynomial.eval v (reduceSquarefree q) = MvPolynomial.eval v q := by
  unfold reduceSquarefree
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [clampExp, Finsupp.mapRange_apply]
  rcases zmod2_cases (v i) with hv | hv
  · rw [hv]
    cases h : m i with
    | zero => simp
    | succ k => simp
  · rw [hv]
    split_ifs <;> simp

private lemma eq_zero_of_isMultilinearPoly_eval_eq_zero {n : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hml : IsMultilinearPoly p)
    (heval : ∀ v : Fin n → ZMod 2, MvPolynomial.eval v p = 0) : p = 0 := by
  by_contra hp
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  rcases Finset.exists_min_image p.support (fun m ↦ ∑ i : Fin n, m i) hne with
    ⟨m₀, hm₀, hmin⟩
  let v₀ : Fin n → ZMod 2 := fun i ↦ (m₀ i : ZMod 2)
  have h0 : MvPolynomial.eval v₀ p = 0 := heval v₀
  rw [MvPolynomial.eval_eq'] at h0
  have hterm : ∀ m ∈ p.support,
      p.coeff m * (∏ i : Fin n, v₀ i ^ m i) =
        if m = m₀ then p.coeff m₀ else 0 := by
    intro m hm
    by_cases heq : m = m₀
    · simp only [heq, ↓reduceIte]
      have hprod : (∏ i : Fin n, v₀ i ^ m₀ i) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hle1 : m₀ i ≤ 1 := hml m₀ hm₀ i
        have h01 : m₀ i = 0 ∨ m₀ i = 1 := by omega
        rcases h01 with h | h
        · simp [v₀, h]
        · simp [v₀, h]
      rw [hprod, mul_one]
    · have hex : ∃ i : Fin n, m i = 1 ∧ m₀ i = 0 := by
        by_contra hall
        push Not at hall
        have hle_pt : ∀ i : Fin n, m i ≤ m₀ i := by
          intro i
          have h1 : m i ≤ 1 := hml m hm i
          have h2 : m₀ i ≤ 1 := hml m₀ hm₀ i
          have h01 : m i = 0 ∨ m i = 1 := by omega
          rcases h01 with hmi | hmi
          · omega
          · have hne0 := hall i hmi
            omega
        have hsum_le : ∑ i : Fin n, m i ≤ ∑ i : Fin n, m₀ i :=
          Finset.sum_le_sum fun i _ ↦ hle_pt i
        have hsum_ge : ∑ i : Fin n, m₀ i ≤ ∑ i : Fin n, m i := hmin m hm
        have hsum_eq : ∑ i : Fin n, m i = ∑ i : Fin n, m₀ i := le_antisymm hsum_le hsum_ge
        have hpt_eq : ∀ i : Fin n, m i = m₀ i := by
          intro i
          by_contra hlt_ne
          have hlt : m i < m₀ i := lt_of_le_of_ne (hle_pt i) hlt_ne
          have hstrict : ∑ j : Fin n, m j < ∑ j : Fin n, m₀ j :=
            Finset.sum_lt_sum (fun j _ ↦ hle_pt j) ⟨i, Finset.mem_univ i, hlt⟩
          omega
        exact heq (Finsupp.ext hpt_eq)
      rcases hex with ⟨i, hmi, hm0i⟩
      have hprod0 : (∏ j : Fin n, v₀ j ^ m j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [v₀, hmi, hm0i])
      simp [heq, hprod0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
  simp only [hm₀, ↓reduceIte] at h0
  exact (MvPolynomial.mem_support_iff.mp hm₀) h0

/-- **Uniqueness of ANF representation**: two multilinear polynomials over `ZMod 2` that agree
as functions on `Fin n → ZMod 2` are identical. -/
theorem eq_of_isMultilinearPoly_eval_eq {n : ℕ}
    {p₁ p₂ : MvPolynomial (Fin n) (ZMod 2)}
    (h1 : IsMultilinearPoly p₁) (h2 : IsMultilinearPoly p₂)
    (heq : ∀ v : Fin n → ZMod 2, MvPolynomial.eval v p₁ = MvPolynomial.eval v p₂) :
    p₁ = p₂ := by
  classical
  have hml : IsMultilinearPoly (p₁ - p₂) := by
    intro m hm i
    have hsub : (p₁ - p₂).support ⊆ p₁.support ∪ p₂.support := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.support_add).trans ?_
      refine Finset.union_subset_union_right fun x hx ↦ ?_
      rw [MvPolynomial.mem_support_iff] at hx ⊢
      intro h0
      apply hx
      simp [h0]
    rcases Finset.mem_union.mp (hsub hm) with hm1 | hm2
    · exact h1 m hm1 i
    · exact h2 m hm2 i
  have h0 : p₁ - p₂ = 0 :=
    eq_zero_of_isMultilinearPoly_eval_eq_zero hml fun v ↦ by
      rw [map_sub, heq v, sub_self]
  exact sub_eq_zero.mp h0

/-- **Exact algebraic degree from a multilinear ANF polynomial**: if `p` is multilinear and
evaluates to `f` on `Fin n → ZMod 2`, then `boolAlgebraicDegree f = p.totalDegree`. -/
theorem boolAlgebraicDegree_eq_totalDegree_of_isMultilinearPoly {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} {p : MvPolynomial (Fin n) (ZMod 2)}
    (hml : IsMultilinearPoly p)
    (heval : ∀ v : Fin n → ZMod 2, MvPolynomial.eval v p = f v) :
    boolAlgebraicDegree f = p.totalDegree := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨p, rfl, heval⟩
  · have hne : {d : ℕ | ∃ q : MvPolynomial (Fin n) (ZMod 2),
        q.totalDegree = d ∧ ∀ v : Fin n → ZMod 2, MvPolynomial.eval v q = f v}.Nonempty :=
      ⟨p.totalDegree, p, rfl, heval⟩
    rw [boolAlgebraicDegree, le_csInf_iff' hne]
    rintro d ⟨q, rfl, hq⟩
    have hred_eq : reduceSquarefree q = p :=
      eq_of_isMultilinearPoly_eval_eq (isMultilinearPoly_reduceSquarefree q) hml fun v ↦ by
        rw [eval_reduceSquarefree, hq v, heval v]
    rw [← hred_eq]
    exact totalDegree_reduceSquarefree_le q

/-- The `i`-th output coordinate Boolean function of Marvin's 4-bit S-box. -/
@[expose] def marvinSBoxCoord (i : Fin 4) (v : Fin 4 → ZMod 2) : ZMod 2 :=
  marvinSBoxFun v i

/-- Vectorial algebraic degree of an `n`-bit S-box: maximum algebraic degree over all `n`
coordinate Boolean functions. -/
noncomputable def sboxAlgebraicDegree {n : ℕ}
    (S : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ boolAlgebraicDegree (fun v ↦ S v i)

private lemma support_list_sum_monomial_subset (L : List (Fin 4 →₀ ℕ)) :
    (L.map fun m ↦ MvPolynomial.monomial m (1 : ZMod 2)).sum.support ⊆ L.toFinset := by
  classical
  induction L with
  | nil => simp
  | cons m ms ih =>
    intro x hx
    simp only [List.map_cons, List.sum_cons] at hx
    rcases Finset.mem_union.mp (MvPolynomial.support_add hx) with h1 | h2
    · have hxm := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
      subst hxm
      simp
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem m (List.mem_toFinset.mp (ih h2)))

private noncomputable def mon0 : Fin 4 →₀ ℕ := Finsupp.single 0 1
private noncomputable def mon1 : Fin 4 →₀ ℕ := Finsupp.single 1 1
private noncomputable def mon2 : Fin 4 →₀ ℕ := Finsupp.single 2 1
private noncomputable def mon3 : Fin 4 →₀ ℕ := Finsupp.single 3 1
private noncomputable def mon02 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
private noncomputable def mon12 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
private noncomputable def mon13 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
private noncomputable def mon23 : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
private noncomputable def mon012 : Fin 4 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

private lemma mon_ne_of_apply {m₁ m₂ : Fin 4 →₀ ℕ} (i : Fin 4) (h : m₁ i ≠ m₂ i) :
    m₁ ≠ m₂ :=
  fun heq ↦ h (congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) heq)

private lemma deg_mon0 : (mon0.sum fun _ e ↦ e) = 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [mon0]
private lemma deg_mon1 : (mon1.sum fun _ e ↦ e) = 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [mon1]
private lemma deg_mon2 : (mon2.sum fun _ e ↦ e) = 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [mon2]
private lemma deg_mon3 : (mon3.sum fun _ e ↦ e) = 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [mon3]
private lemma deg_mon02 : (mon02.sum fun _ e ↦ e) = 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [Fin.sum_univ_succ, mon02]
private lemma deg_mon12 : (mon12.sum fun _ e ↦ e) = 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [Fin.sum_univ_succ, mon12]
private lemma deg_mon13 : (mon13.sum fun _ e ↦ e) = 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [Fin.sum_univ_succ, mon13]
private lemma deg_mon23 : (mon23.sum fun _ e ↦ e) = 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [Fin.sum_univ_succ, mon23]
private lemma deg_mon012 : (mon012.sum fun _ e ↦ e) = 3 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [Fin.sum_univ_succ, mon012]

private lemma eval_mon0 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon0 (1 : ZMod 2)) = v 0 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon0]

private lemma eval_mon1 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon1 (1 : ZMod 2)) = v 1 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon1]

private lemma eval_mon2 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon2 (1 : ZMod 2)) = v 2 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon2]

private lemma eval_mon3 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon3 (1 : ZMod 2)) = v 3 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon3]

private lemma eval_mon02 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon02 (1 : ZMod 2)) = v 0 * v 2 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon02]

private lemma eval_mon12 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon12 (1 : ZMod 2)) = v 1 * v 2 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon12]

private lemma eval_mon13 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon13 (1 : ZMod 2)) = v 1 * v 3 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon13]

private lemma eval_mon23 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon23 (1 : ZMod 2)) = v 2 * v 3 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon23]

private lemma eval_mon012 (v : Fin 4 → ZMod 2) :
    MvPolynomial.eval v (MvPolynomial.monomial mon012 (1 : ZMod 2)) = v 0 * v 1 * v 2 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp [Fin.prod_univ_succ, mon012, mul_assoc]

private lemma algebraicDegree_marvinSBoxCoord_of_poly (idx : Fin 4)
    (L : List (Fin 4 →₀ ℕ)) (mTop : Fin 4 →₀ ℕ) (d : ℕ)
    (evalFn : (Fin 4 → ZMod 2) → ZMod 2)
    (hml : ∀ m ∈ L, ∀ i : Fin 4, m i ≤ 1)
    (hdeg_le : ∀ m ∈ L, (m.sum fun _ e ↦ e) ≤ d)
    (hmTop_deg : (mTop.sum fun _ e ↦ e) = d)
    (hmTop_coeff : ((L.map fun m ↦ MvPolynomial.monomial m (1 : ZMod 2)).sum).coeff mTop = 1)
    (hsym : ∀ v : Fin 4 → ZMod 2,
      MvPolynomial.eval v ((L.map fun m ↦ MvPolynomial.monomial m (1 : ZMod 2)).sum) = evalFn v)
    (heval16 : ∀ k : Fin 16, evalFn (vec4OfFin16 k) = marvinSBoxCoord idx (vec4OfFin16 k)) :
    boolAlgebraicDegree (marvinSBoxCoord idx) = d := by
  let p : MvPolynomial (Fin 4) (ZMod 2) := (L.map fun m ↦ MvPolynomial.monomial m 1).sum
  have hp_ml : IsMultilinearPoly p := by
    intro m hm i
    exact hml m (List.mem_toFinset.mp (support_list_sum_monomial_subset L hm)) i
  have hp_eval : ∀ v : Fin 4 → ZMod 2, MvPolynomial.eval v p = marvinSBoxCoord idx v := by
    rw [forall_vec4_iff]
    intro k
    rw [hsym]
    exact heval16 k
  have hp_deg : p.totalDegree = d := by
    apply le_antisymm
    · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro m hm
      exact hdeg_le m (List.mem_toFinset.mp (support_list_sum_monomial_subset L hm))
    · have hmTop_mem : mTop ∈ p.support := by
        rw [MvPolynomial.mem_support_iff, hmTop_coeff]
        decide
      rw [← hmTop_deg]
      exact MvPolynomial.le_totalDegree hmTop_mem
  rw [boolAlgebraicDegree_eq_totalDegree_of_isMultilinearPoly hp_ml hp_eval, hp_deg]

/-- Output coordinate `0` (`a' = p`) of `marvinSBoxFun` has exact algebraic degree `3`
(ANF `b + ac + bd + cd + abc`). -/
theorem marvinSBox_coord0_algebraicDegree :
    boolAlgebraicDegree (marvinSBoxCoord 0) = 3 := by
  refine algebraicDegree_marvinSBoxCoord_of_poly 0 [mon1, mon02, mon13, mon23, mon012] mon012 3
    (fun v ↦ v 1 + (v 0 * v 2 + (v 1 * v 3 + (v 2 * v 3 + (v 0 * v 1 * v 2 + 0)))))
    ?_ ?_ deg_mon012 ?_ ?_ (fun k ↦ by fin_cases k <;> decide)
  · intro m hm i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      fin_cases i <;> simp [mon1, mon02, mon13, mon23, mon012]
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      simp [deg_mon1, deg_mon02, deg_mon13, deg_mon23, deg_mon012]
  · have h1 : mon1 ≠ mon012 := mon_ne_of_apply 0 (by simp [mon1, mon012])
    have h2 : mon02 ≠ mon012 := mon_ne_of_apply 1 (by simp [mon02, mon012])
    have h3 : mon13 ≠ mon012 := mon_ne_of_apply 0 (by simp [mon13, mon012])
    have h4 : mon23 ≠ mon012 := mon_ne_of_apply 0 (by simp [mon23, mon012])
    simp [MvPolynomial.coeff_monomial, h1, h2, h3, h4]
  · intro v
    simp [eval_mon1, eval_mon02, eval_mon13, eval_mon23, eval_mon012]

/-- Output coordinate `1` (`b' = x`) of `marvinSBoxFun` has exact algebraic degree `2`
(ANF `a + bc`). -/
theorem marvinSBox_coord1_algebraicDegree :
    boolAlgebraicDegree (marvinSBoxCoord 1) = 2 := by
  refine algebraicDegree_marvinSBoxCoord_of_poly 1 [mon0, mon12] mon12 2
    (fun v ↦ v 0 + (v 1 * v 2 + 0))
    ?_ ?_ deg_mon12 ?_ ?_ (fun k ↦ by fin_cases k <;> decide)
  · intro m hm i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> fin_cases i <;> simp [mon0, mon12]
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [deg_mon0, deg_mon12]
  · have h1 : mon0 ≠ mon12 := mon_ne_of_apply 0 (by simp [mon0, mon12])
    simp [MvPolynomial.coeff_monomial, h1]
  · intro v
    simp [eval_mon0, eval_mon12]

/-- Output coordinate `2` (`c' = s`) of `marvinSBoxFun` has exact algebraic degree `2`
(ANF `d + ac + bc`). -/
theorem marvinSBox_coord2_algebraicDegree :
    boolAlgebraicDegree (marvinSBoxCoord 2) = 2 := by
  refine algebraicDegree_marvinSBoxCoord_of_poly 2 [mon3, mon02, mon12] mon02 2
    (fun v ↦ v 3 + (v 0 * v 2 + (v 1 * v 2 + 0)))
    ?_ ?_ deg_mon02 ?_ ?_ (fun k ↦ by fin_cases k <;> decide)
  · intro m hm i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> fin_cases i <;> simp [mon3, mon02, mon12]
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp [deg_mon3, deg_mon02, deg_mon12]
  · have h1 : mon3 ≠ mon02 := mon_ne_of_apply 0 (by simp [mon3, mon02])
    have h2 : mon12 ≠ mon02 := mon_ne_of_apply 0 (by simp [mon12, mon02])
    simp [MvPolynomial.coeff_monomial, h1, h2]
  · intro v
    simp [eval_mon3, eval_mon02, eval_mon12]

/-- Output coordinate `3` (`d' = t`) of `marvinSBoxFun` has exact algebraic degree `3`
(ANF `c + bc + bd + abc`). -/
theorem marvinSBox_coord3_algebraicDegree :
    boolAlgebraicDegree (marvinSBoxCoord 3) = 3 := by
  refine algebraicDegree_marvinSBoxCoord_of_poly 3 [mon2, mon12, mon13, mon012] mon012 3
    (fun v ↦ v 2 + (v 1 * v 2 + (v 1 * v 3 + (v 0 * v 1 * v 2 + 0))))
    ?_ ?_ deg_mon012 ?_ ?_ (fun k ↦ by fin_cases k <;> decide)
  · intro m hm i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      fin_cases i <;> simp [mon2, mon12, mon13, mon012]
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      simp [deg_mon2, deg_mon12, deg_mon13, deg_mon012]
  · have h1 : mon2 ≠ mon012 := mon_ne_of_apply 0 (by simp [mon2, mon012])
    have h2 : mon12 ≠ mon012 := mon_ne_of_apply 0 (by simp [mon12, mon012])
    have h3 : mon13 ≠ mon012 := mon_ne_of_apply 0 (by simp [mon13, mon012])
    simp [MvPolynomial.coeff_monomial, h1, h2, h3]
  · intro v
    simp [eval_mon2, eval_mon12, eval_mon13, eval_mon012]

/-- **Algebraic degree of Marvin's S-box (`main.tex:190`)**:
the vectorial algebraic degree of Algorithm 3 (`marvinSBoxFun`) is exactly `3`. -/
theorem marvinSBox_algebraicDegree_eq_three :
    sboxAlgebraicDegree marvinSBoxFun = 3 := by
  unfold sboxAlgebraicDegree
  have h0 : boolAlgebraicDegree (fun v ↦ marvinSBoxFun v 0) = 3 :=
    marvinSBox_coord0_algebraicDegree
  have h1 : boolAlgebraicDegree (fun v ↦ marvinSBoxFun v 1) = 2 :=
    marvinSBox_coord1_algebraicDegree
  have h2 : boolAlgebraicDegree (fun v ↦ marvinSBoxFun v 2) = 2 :=
    marvinSBox_coord2_algebraicDegree
  have h3 : boolAlgebraicDegree (fun v ↦ marvinSBoxFun v 3) = 3 :=
    marvinSBox_coord3_algebraicDegree
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  simp [h0, h1, h2, h3]

/-! ### 3. Differential uniformity = 8 and max differential probability = 2⁻¹ ≠ 2⁻² -/

private def marvinTable16 (k : Fin 16) : Fin 16 :=
  fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k))

private def ddtCount16 (da db : Fin 16) : ℕ :=
  (Finset.univ.filter fun x : Fin 16 ↦
    (marvinTable16 ⟨x.val ^^^ da.val, Nat.xor_lt_two_pow (n := 4) x.isLt da.isLt⟩).val ^^^
      (marvinTable16 x).val = db.val).card

private lemma vec4OfFin16_xor (x y : Fin 16) :
    vec4OfFin16 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩ =
      vec4OfFin16 x + vec4OfFin16 y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma ddtCount_eq_ddtCount16 (Δin Δout : Fin 4 → ZMod 2) :
    ddtCount marvinSBoxFun Δin Δout = ddtCount16 (fin16OfVec4 Δin) (fin16OfVec4 Δout) := by
  rw [ddtCount_eq_card]
  unfold ddtCount16
  refine Finset.card_bij (fun x _ ↦ fin16OfVec4 x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hsum :
        vec4OfFin16 ⟨(fin16OfVec4 x).val ^^^ (fin16OfVec4 Δin).val,
          Nat.xor_lt_two_pow (n := 4) (fin16OfVec4 x).isLt (fin16OfVec4 Δin).isLt⟩ = x + Δin := by
      rw [vec4OfFin16_xor, vec4OfFin16_fin16OfVec4, vec4OfFin16_fin16OfVec4]
    have hL : marvinTable16 ⟨(fin16OfVec4 x).val ^^^ (fin16OfVec4 Δin).val,
        Nat.xor_lt_two_pow (n := 4) (fin16OfVec4 x).isLt (fin16OfVec4 Δin).isLt⟩ =
        fin16OfVec4 (marvinSBoxFun (x + Δin)) := by
      simp only [marvinTable16, hsum]
    have hR : marvinTable16 (fin16OfVec4 x) = fin16OfVec4 (marvinSBoxFun x) := by
      simp only [marvinTable16, vec4OfFin16_fin16OfVec4]
    rw [hL, hR]
    have hvec := vec4OfFin16_xor (fin16OfVec4 (marvinSBoxFun (x + Δin)))
      (fin16OfVec4 (marvinSBoxFun x))
    rw [vec4OfFin16_fin16OfVec4, vec4OfFin16_fin16OfVec4, hx] at hvec
    have hfin := congrArg fin16OfVec4 hvec
    rw [fin16OfVec4_vec4OfFin16] at hfin
    exact congrArg Fin.val hfin
  · intro x₁ _ x₂ _ h
    exact vec4EquivFin16.injective h
  · intro k hk
    refine ⟨vec4OfFin16 k, ?_, fin16OfVec4_vec4OfFin16 k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hsum :
        vec4OfFin16 ⟨k.val ^^^ (fin16OfVec4 Δin).val,
          Nat.xor_lt_two_pow (n := 4) k.isLt (fin16OfVec4 Δin).isLt⟩ = vec4OfFin16 k + Δin := by
      rw [vec4OfFin16_xor, vec4OfFin16_fin16OfVec4]
    have hL : marvinTable16 ⟨k.val ^^^ (fin16OfVec4 Δin).val,
        Nat.xor_lt_two_pow (n := 4) k.isLt (fin16OfVec4 Δin).isLt⟩ =
        fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k + Δin)) := by
      simp only [marvinTable16, hsum]
    have hR : marvinTable16 k = fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k)) := rfl
    rw [hL, hR] at hk
    have hvec := vec4OfFin16_xor (fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k + Δin)))
      (fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k)))
    rw [vec4OfFin16_fin16OfVec4, vec4OfFin16_fin16OfVec4] at hvec
    have hkfin : (⟨(fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k + Δin))).val ^^^
        (fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k))).val,
        Nat.xor_lt_two_pow (n := 4)
          (fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k + Δin))).isLt
          (fin16OfVec4 (marvinSBoxFun (vec4OfFin16 k))).isLt⟩ : Fin 16) = fin16OfVec4 Δout :=
      Fin.ext hk
    rw [hkfin, vec4OfFin16_fin16OfVec4] at hvec
    exact hvec.symm

/-- Exact DDT entry `(1000 → 0100)`: `8` solutions out of `16` (probability `1/2`). -/
theorem marvinSBox_ddtCount_e0_e1 :
    ddtCount marvinSBoxFun ![1, 0, 0, 0] ![0, 1, 0, 0] = 8 := by
  rw [ddtCount_eq_ddtCount16]
  decide

/-- Exact DDT entry `(0100 → 1000)`: `4` solutions out of `16` (probability `1/4`). -/
theorem marvinSBox_ddtCount_e1_e0 :
    ddtCount marvinSBoxFun ![0, 1, 0, 0] ![1, 0, 0, 0] = 4 := by
  rw [ddtCount_eq_ddtCount16]
  decide

private lemma ddtCount16_le_eight (da : Fin 16) (hda : da ≠ 0) (db : Fin 16) :
    ddtCount16 da db ≤ 8 := by
  fin_cases da
  · exact absurd rfl hda
  all_goals fin_cases db <;> decide

/-- **Exact differential uniformity of Marvin's Algorithm 3 S-box**: `diffUniformity = 8`
(not `4`). -/
theorem marvinSBox_diffUniformity_eq_eight :
    diffUniformity marvinSBoxFun = 8 := by
  rw [diffUniformity_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [ddtCount_eq_ddtCount16]
    have hda : fin16OfVec4 p.1 ≠ 0 := by
      intro h0
      apply hp
      have h := congrArg vec4OfFin16 h0
      rw [vec4OfFin16_fin16OfVec4] at h
      exact h.trans (by decide)
    exact ddtCount16_le_eight (fin16OfVec4 p.1) hda (fin16OfVec4 p.2)
  · calc
      8 = ddtCount marvinSBoxFun ![1, 0, 0, 0] ![0, 1, 0, 0] := marvinSBox_ddtCount_e0_e1.symm
      _ ≤ _ := by
        refine Finset.le_sup (b := (![1, 0, 0, 0], ![0, 1, 0, 0]))
          (f := fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
            ddtCount marvinSBoxFun p.1 p.2) ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩

/-- **Exact maximum nontrivial differential probability of Algorithm 3**: `2⁻¹ = 1/2`. -/
theorem marvinSBox_maxDiffProb_eq_half :
    maxDiffProb marvinSBoxFun = (2 : ℝ) ^ (-1 : ℤ) := by
  rw [maxDiffProb_eq_div, marvinSBox_diffUniformity_eq_eight]
  norm_num

/-- **Refutation of differential probability `2⁻²` (`main.tex:190`)**:
Algorithm 3's S-box has maximum nontrivial differential probability `2⁻¹ ≠ 2⁻²`. -/
theorem marvinSBox_maxDiffProb_ne_quarter :
    maxDiffProb marvinSBoxFun ≠ (2 : ℝ) ^ (-2 : ℤ) := by
  rw [marvinSBox_maxDiffProb_eq_half]
  norm_num

/-! ### 4. Walsh–Hadamard spectrum and linear correlation (`main.tex:191`) -/

private def parity4 (a x : Fin 16) : Bool :=
  (((a.val &&& x.val) / 8 + (a.val &&& x.val) / 4 + (a.val &&& x.val) / 2 +
    (a.val &&& x.val)) % 2) == 1

private def walshCoeff16 (a b : Fin 16) : ℤ :=
  ∑ x : Fin 16, if parity4 a x == parity4 b (marvinTable16 x) then (1 : ℤ) else -1

private lemma dotProduct_eq_zero_iff_parity4 (a x : Fin 16) :
    (vec4OfFin16 a ⬝ᵥ vec4OfFin16 x = 0) ↔ parity4 a x = false := by
  fin_cases a <;> fin_cases x <;> decide

private lemma walshCoeff_eq_walshCoeff16 (a b : Fin 4 → ZMod 2) :
    walshCoeff marvinSBoxFun a b = walshCoeff16 (fin16OfVec4 a) (fin16OfVec4 b) := by
  rw [walshCoeff_eq_sum]
  unfold walshCoeff16
  refine Fintype.sum_equiv vec4EquivFin16 _ _ fun x ↦ ?_
  have ha : vec4OfFin16 (fin16OfVec4 a) = a := vec4OfFin16_fin16OfVec4 a
  have hb : vec4OfFin16 (fin16OfVec4 b) = b := vec4OfFin16_fin16OfVec4 b
  have hx : vec4OfFin16 (fin16OfVec4 x) = x := vec4OfFin16_fin16OfVec4 x
  have hsx : vec4OfFin16 (marvinTable16 (fin16OfVec4 x)) = marvinSBoxFun x := by
    simp only [marvinTable16, hx, vec4OfFin16_fin16OfVec4]
  have h1 : (a ⬝ᵥ x = 0) ↔ parity4 (fin16OfVec4 a) (fin16OfVec4 x) = false := by
    have h := dotProduct_eq_zero_iff_parity4 (fin16OfVec4 a) (fin16OfVec4 x)
    rwa [ha, hx] at h
  have h2 : (b ⬝ᵥ marvinSBoxFun x = 0) ↔
      parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x)) = false := by
    have h := dotProduct_eq_zero_iff_parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x))
    rwa [hb, hsx] at h
  have hiff : (a ⬝ᵥ x + b ⬝ᵥ marvinSBoxFun x = 0) ↔
      (parity4 (fin16OfVec4 a) (fin16OfVec4 x) ==
        parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x))) = true := by
    rcases zmod2_cases (a ⬝ᵥ x) with hax | hax <;>
      rcases zmod2_cases (b ⬝ᵥ marvinSBoxFun x) with hbs | hbs
    · have hp1 := h1.mp hax
      have hp2 := h2.mp hbs
      simp [hax, hbs, hp1, hp2]
    · have hp1 := h1.mp hax
      have hp2 : parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x)) = true := by
        cases h : parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x))
        · exact absurd (h2.mpr h) (by rw [hbs]; decide)
        · rfl
      simp [hax, hbs, hp1, hp2]
    · have hp1 : parity4 (fin16OfVec4 a) (fin16OfVec4 x) = true := by
        cases h : parity4 (fin16OfVec4 a) (fin16OfVec4 x)
        · exact absurd (h1.mpr h) (by rw [hax]; decide)
        · rfl
      have hp2 := h2.mp hbs
      simp [hax, hbs, hp1, hp2]
    · have hp1 : parity4 (fin16OfVec4 a) (fin16OfVec4 x) = true := by
        cases h : parity4 (fin16OfVec4 a) (fin16OfVec4 x)
        · exact absurd (h1.mpr h) (by rw [hax]; decide)
        · rfl
      have hp2 : parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x)) = true := by
        cases h : parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x))
        · exact absurd (h2.mpr h) (by rw [hbs]; decide)
        · rfl
      have hsum2 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hax, hbs, hsum2, hp1, hp2]
  change (if a ⬝ᵥ x + b ⬝ᵥ marvinSBoxFun x = 0 then (1 : ℤ) else -1) =
    if (parity4 (fin16OfVec4 a) (fin16OfVec4 x) ==
      parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x))) = true then (1 : ℤ) else -1
  by_cases hc : a ⬝ᵥ x + b ⬝ᵥ marvinSBoxFun x = 0
  · rw [hc]
    simp only [↓reduceIte, hiff.mp hc]
  · have hfalse :
        (parity4 (fin16OfVec4 a) (fin16OfVec4 x) ==
          parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x))) = false := by
      cases h : (parity4 (fin16OfVec4 a) (fin16OfVec4 x) ==
          parity4 (fin16OfVec4 b) (marvinTable16 (fin16OfVec4 x)))
      · rfl
      · exact absurd (hiff.mpr h) hc
    simp only [hc, hfalse, ↓reduceIte, Bool.false_eq_true]

/-- Witness Walsh–Hadamard coefficient achieving `|W| = 8`. -/
theorem marvinSBox_walshCoeff_witness :
    walshCoeff marvinSBoxFun ![0, 0, 0, 1] ![0, 0, 1, 0] = 8 := by
  rw [walshCoeff_eq_walshCoeff16]
  decide

private lemma walshCoeff16_natAbs_le_eight (a b : Fin 16) (hb : b ≠ 0) :
    (walshCoeff16 a b).natAbs ≤ 8 := by
  fin_cases b
  · exact absurd rfl hb
  all_goals fin_cases a <;> decide

/-- Maximum nontrivial absolute Walsh–Hadamard coefficient of `marvinSBoxFun` is `8`. -/
theorem marvinSBox_maxAbsWalsh_eq_eight :
    maxAbsWalsh marvinSBoxFun = 8 := by
  rw [maxAbsWalsh_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [walshCoeff_eq_walshCoeff16]
    have hb : fin16OfVec4 p.2 ≠ 0 := by
      intro h0
      apply hp
      have h := congrArg vec4OfFin16 h0
      rw [vec4OfFin16_fin16OfVec4] at h
      exact h.trans (by decide)
    exact walshCoeff16_natAbs_le_eight (fin16OfVec4 p.1) (fin16OfVec4 p.2) hb
  · calc
      8 = (walshCoeff marvinSBoxFun ![0, 0, 0, 1] ![0, 0, 1, 0]).natAbs := by
        rw [marvinSBox_walshCoeff_witness]; rfl
      _ ≤ _ := by
        refine Finset.le_sup (b := (![0, 0, 0, 1], ![0, 0, 1, 0]))
          (f := fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
            (walshCoeff marvinSBoxFun p.1 p.2).natAbs) ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩

/-- **Linear correlation of Marvin's S-box (`main.tex:191, 298`)**:
under the correlation convention `|C(a, b)| = |W(a, b)| / 16`, the maximum nontrivial linear
correlation of Algorithm 3 is exactly `2⁻¹`. -/
theorem marvinSBox_maxLinearCorr_eq_half :
    maxLinearCorr marvinSBoxFun = (2 : ℝ) ^ (-1 : ℤ) := by
  rw [maxLinearCorr_eq_div, marvinSBox_maxAbsWalsh_eq_eight]
  norm_num

/-- **Linear potential (squared correlation) of Marvin's S-box**:
the maximum nontrivial squared correlation `C(a, b)^2` of Algorithm 3 is exactly `2⁻²`. -/
theorem marvinSBox_maxLinearPotential_eq_quarter :
    maxLinearPotential marvinSBoxFun = (2 : ℝ) ^ (-2 : ℤ) := by
  rw [maxLinearPotential_eq_sq, marvinSBox_maxLinearCorr_eq_half]
  norm_num

end Papers.arxiv_1806_07051
