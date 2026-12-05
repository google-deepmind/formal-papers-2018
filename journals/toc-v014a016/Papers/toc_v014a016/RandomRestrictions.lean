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
public import Papers.toc_v014a016.ShiftedSkewedPartials
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random Restrictions for Multi-r-ic Depth-Four Circuits (Section 8.2: Lemmas 8.1, 8.2, Claim 8.4)

This module formalizes Section 8.2 of Kayal, Saha, and Tavenas, *On the Size of Homogeneous and of
Depth-Four Formulas with Low Individual Degree* (`toc-v014a016`,
`doi:10.4086/toc.2018.v014a016`), constructing the permutation-based random restriction family
`S` of size `(n!)^(2 * α * k)` that maps both `IMM_{n, (2α+3)k}` to `F_{n, d, k}` (`e = 1`) and
`IMMP_{n, d', r}` to `F_{n, k, r, α}` (`e = r`), while reducing bottom `Z`-support of any small
`ΣΠΣΠ` circuit to at most `τ` with probability at least `1 - s * (e / n)^τ`.

## Main definitions

* `Papers.toc_v014a016.immPow`: the powered iterated matrix multiplication polynomial
  `IMMP` (Eq. (8.7)–(8.8), equal to `IMM_{n, (2α+3)k}` when `e = 1`).
* `Papers.toc_v014a016.immRestriction`: the restriction `σ_π` associated to a tuple of
  permutations `π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)` (Eq. (8.10)–(8.13)).

## Main results

* `Papers.toc_v014a016.claim_8_4_factorial`, `Papers.toc_v014a016.claim_8_4_perm`:
  **Claim 8.4** (probability that a uniform random permutation agrees with a constraint set `C`
  is at most `(e / n)^|C|`).
* `Papers.toc_v014a016.immRestriction_inj`: every `σ_π` is injective on surviving variables.
* `Papers.toc_v014a016.projection_immPow_immRestriction`: `σ_π(IMMP) = F_{n, α, k, e}`.
* `Papers.toc_v014a016.lemma_8_1`: **Lemma 8.1 / Lemma 8.2** (counting and existence of a
  support-reducing restriction `σ_π` preserving multi-`r`-icity).
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Claim 8.4: Permutation Agreement Probability Bound -/

section Claim84

/-- **Claim 8.4 (factorial bound)**: for `1 ≤ n` and `c ≤ n`,
`((n - c)! : ℝ) / (n! : ℝ) ≤ (Real.exp 1 / n)^c`. Proved via log-convexity of
`c ↦ n^c * (n - c)! / (e^c * n!)` without Stirling's formula. -/
theorem claim_8_4_factorial {n c : ℕ} (hn : 1 ≤ n) (hcn : c ≤ n) :
    (((n - c).factorial : ℝ) / (n.factorial : ℝ)) ≤ (Real.exp 1 / (n : ℝ)) ^ c := by
  let f : ℕ → ℝ := fun j ↦
    ((n : ℝ) ^ j * ((n - j).factorial : ℝ)) / ((Real.exp 1) ^ j * (n.factorial : ℝ))
  have hf0 : f 0 = 1 := by simp [f, Nat.factorial_ne_zero]
  have hfn : f n ≤ 1 := by
    simp only [f, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [div_le_one (by positivity)]
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ j ∈ Finset.range (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (n : ℝ) ^ j / (j.factorial : ℝ))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
      rw [← hexp]; exact hterm.trans hsum
    exact (div_le_iff₀ (by positivity)).mp hle
  have hstep : ∀ j < n,
      f (j + 1) = f j * ((n : ℝ) / (Real.exp 1 * ((n - j : ℕ) : ℝ))) := fun j hj ↦ by
    have hfac : (n - j).factorial = (n - j) * (n - (j + 1)).factorial := by
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ, ← hsub]
    have hfac_r : ((n - j).factorial : ℝ) = ((n - j : ℕ) : ℝ) * ((n - (j + 1)).factorial : ℝ) := by
      exact_mod_cast hfac
    have hnj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [f, pow_succ, hfac_r]
    field_simp [hnj_ne, he_ne, hnf_ne]
  have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ by positivity
  have hfc_le : f c ≤ 1 := by
    by_cases hbranch : (n : ℝ) ≤ Real.exp 1 * ((n - c : ℕ) : ℝ)
    · -- For all `j < c`, `n - c ≤ n - j`, so `f (j + 1) ≤ f j`; descend to `f 0 = 1`.
      have hdown : ∀ k ≤ c, f k ≤ f 0 := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ih =>
          intro hk
          have hklt : k < n := by omega
          have hnj : ((n - c : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
            exact_mod_cast (show n - c ≤ n - k by omega)
          have hratio : (n : ℝ) / (Real.exp 1 * ((n - k : ℕ) : ℝ)) ≤ 1 := by
            rw [div_le_one (by have : 0 < n - k := (by omega); positivity)]
            have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
            nlinarith
          have hle : f (k + 1) ≤ f k := by
            rw [hstep k hklt]
            calc
              f k * ((n : ℝ) / (Real.exp 1 * ((n - k : ℕ) : ℝ)))
                  ≤ f k * 1 := mul_le_mul_of_nonneg_left hratio (hf_nn k)
              _ = f k := mul_one _
          exact hle.trans (ih (Nat.le_of_succ_le hk))
      exact (hdown c le_rfl).trans_eq hf0
    · -- For all `c ≤ j < n`, `n - j ≤ n - c`, so `f j ≤ f (j + 1)`; ascend to `f n ≤ 1`.
      push Not at hbranch
      have hup : ∀ d ≤ n - c, f (n - d) ≤ f n := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          set j : ℕ := n - (d + 1)
          have hjlt : j < n := by omega
          have hj1 : j + 1 = n - d := by omega
          have hnj : ((n - j : ℕ) : ℝ) ≤ ((n - c : ℕ) : ℝ) := by
            exact_mod_cast (show n - j ≤ n - c by omega)
          have hratio : 1 ≤ (n : ℝ) / (Real.exp 1 * ((n - j : ℕ) : ℝ)) := by
            rw [one_le_div (by have : 0 < n - j := (by omega); positivity)]
            have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
            nlinarith
          have hle : f j ≤ f (j + 1) := by
            rw [hstep j hjlt]
            calc
              f j = f j * 1 := (mul_one _).symm
              _ ≤ f j * ((n : ℝ) / (Real.exp 1 * ((n - j : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hratio (hf_nn j)
          rw [hj1] at hle
          exact hle.trans (ih (Nat.le_of_succ_le hd))
      have hsub : n - (n - c) = c := by omega
      have hle := hup (n - c) le_rfl
      rw [hsub] at hle
      exact hle.trans hfn
  -- Convert `f c ≤ 1` into `((n - c)! / n!) ≤ (e / n)^c`.
  have hden_pos : (0 : ℝ) < (Real.exp 1) ^ c * (n.factorial : ℝ) := by positivity
  have hmul : (n : ℝ) ^ c * ((n - c).factorial : ℝ) ≤ (Real.exp 1) ^ c * (n.factorial : ℝ) :=
    (div_le_one hden_pos).mp hfc_le
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Claim 8.4 (permutation count)**: for `1 ≤ n` and any constraint set
`C : Finset (Fin n × Fin n)`, the number of permutations `π : Equiv.Perm (Fin n)` satisfying
`∀ p ∈ C, π p.1 = p.2` is at most `n! * (e / n)^|C|`. -/
theorem claim_8_4_perm {n : ℕ} (hn : 1 ≤ n) (C : Finset (Fin n × Fin n)) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ p ∈ C, π p.1 = p.2).card : ℝ) ≤
      (n.factorial : ℝ) * (Real.exp 1 / (n : ℝ)) ^ C.card := by
  classical
  set S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ ∀ p ∈ C, π p.1 = p.2
  by_cases hS : S.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hS
    have hπ₀_spec : ∀ p ∈ C, π₀ p.1 = p.2 := (Finset.mem_filter.mp hπ₀).2
    let A : Finset (Fin n) := C.image Prod.fst
    have hA_card : A.card = C.card := by
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
      have h2 : p₁.2 = p₂.2 := by
        rw [← hπ₀_spec p₁ hp₁, ← hπ₀_spec p₂ hp₂, heq]
      exact Prod.ext heq h2
    have hC_le_n : C.card ≤ n := by
      rw [← hA_card]
      exact (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    -- Map `σ ∈ S` injectively to `Equiv.Perm { x : Fin n // x ∉ A }` via `π₀⁻¹ * σ`.
    let fixMap : { π : Equiv.Perm (Fin n) // π ∈ S } → Equiv.Perm { x : Fin n // x ∉ A } :=
      fun ⟨π, hπ⟩ ↦
        have hfix : ∀ a ∈ A, (π₀⁻¹ * π) a = a := by
          intro a ha
          obtain ⟨p, hpC, rfl⟩ := Finset.mem_image.mp ha
          rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hπ).2 p hpC, ← hπ₀_spec p hpC,
            ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
        have hmem_compl : ∀ x : Fin n, x ∉ A → (π₀⁻¹ * π) x ∉ A := by
          intro x hx hmem
          have h1 : (π₀⁻¹ * π) ((π₀⁻¹ * π) x) = (π₀⁻¹ * π) x := hfix _ hmem
          have h2 : (π₀⁻¹ * π) x = x := (π₀⁻¹ * π).injective h1
          exact hx (h2 ▸ hmem)
        have hmem_compl_inv : ∀ x : Fin n, x ∉ A → (π₀⁻¹ * π)⁻¹ x ∉ A := by
          intro x hx hmem
          have h1 : (π₀⁻¹ * π) ((π₀⁻¹ * π)⁻¹ x) = (π₀⁻¹ * π)⁻¹ x := hfix _ hmem
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
          exact hx (h1 ▸ hmem)
        { toFun := fun ⟨x, hx⟩ ↦ ⟨(π₀⁻¹ * π) x, hmem_compl x hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨(π₀⁻¹ * π)⁻¹ x, hmem_compl_inv x hx⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
            dsimp only
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
            dsimp only
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]) }
    have hfix_inj : Function.Injective fixMap := by
      intro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ h
      apply Subtype.ext
      have hmul : π₀⁻¹ * π₁ = π₀⁻¹ * π₂ := by
        apply Equiv.ext
        intro x
        by_cases hx : x ∈ A
        · obtain ⟨p, hpC, rfl⟩ := Finset.mem_image.mp hx
          simp only [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hπ₁).2 p hpC,
            (Finset.mem_filter.mp hπ₂).2 p hpC]
        · have hx' := congrArg (fun τ : Equiv.Perm { y : Fin n // y ∉ A } ↦ (τ ⟨x, hx⟩).1) h
          exact hx'
      exact mul_left_cancel hmul
    have hS_le : S.card ≤ (n - C.card).factorial := by
      calc
        S.card = Fintype.card { π : Equiv.Perm (Fin n) // π ∈ S } := (Fintype.card_coe S).symm
        _ ≤ Fintype.card (Equiv.Perm { x : Fin n // x ∉ A }) :=
            Fintype.card_le_of_injective _ hfix_inj
        _ = (Fintype.card { x : Fin n // x ∉ A }).factorial := Fintype.card_perm
        _ = (n - C.card).factorial := by
            congr 1
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA_card]
    have hfac := claim_8_4_factorial hn hC_le_n
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hfac
    calc
      (S.card : ℝ) ≤ ((n - C.card).factorial : ℝ) := Nat.cast_le.mpr hS_le
      _ ≤ (Real.exp 1 / (n : ℝ)) ^ C.card * (n.factorial : ℝ) := hmul
      _ = (n.factorial : ℝ) * (Real.exp 1 / (n : ℝ)) ^ C.card := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity

end Claim84

/-! ### Powered IMM (`IMMP`) and Permutation Restrictions (Lemma 8.1 / 8.2) -/

section Lemma81

variable {K : Type*}

/-- Exponent assigned to layer `l` in `IMMP`: `1` on the middle `y`-layer `l % (2α+3) = α+1`,
and `e` on all other layers (Eq. (8.8)). -/
@[expose] def immPowExp (α e : ℕ) (l : ℕ) : ℕ :=
  if l % (2 * α + 3) = α + 1 then 1 else e

/-- When `e = 1`, `immPowExp` is identically `1`. -/
theorem immPowExp_one (α l : ℕ) : immPowExp α 1 l = 1 := by
  simp only [immPowExp]; split_ifs <;> rfl

/-- Every value of `immPowExp α e l` is either `1` or `e`. -/
theorem immPowExp_eq_one_or (α e l : ℕ) : immPowExp α e l = 1 ∨ immPowExp α e l = e := by
  simp only [immPowExp]; split_ifs <;> simp

/-- If `immPowExp α e l ≠ 1`, then `immPowExp α e l = e`. -/
theorem immPowExp_eq_of_ne_one {α e l : ℕ} (h : immPowExp α e l ≠ 1) : immPowExp α e l = e :=
  (immPowExp_eq_one_or α e l).resolve_left h

/-- The powered iterated matrix multiplication polynomial `IMMP_{n, d', e}` on `(2α + 3) * k`
layers (Eq. (8.7)). When `e = 1`, this equals `imm K n ((2 * α + 3) * k)`. -/
noncomputable def immPow (K : Type*) [CommSemiring K] (n α k e : ℕ) [NeZero n] :
    MvPolynomial (Fin ((2 * α + 3) * k) × Fin n × Fin n) K :=
  MvPolynomial.aeval
    (fun v : Fin ((2 * α + 3) * k) × Fin n × Fin n ↦
      (X v : MvPolynomial _ K) ^ immPowExp α e v.1.val)
    (imm K n ((2 * α + 3) * k))

/-- Explicit matrix-product formula for `immPow`. -/
theorem immPow_eq_prod [CommSemiring K] (n α k e : ℕ) [NeZero n] :
    immPow K n α k e =
      (List.ofFn fun j : Fin ((2 * α + 3) * k) ↦
        (MvPolynomial.aeval fun v : Fin ((2 * α + 3) * k) × Fin n × Fin n ↦
          (X v : MvPolynomial _ K) ^ immPowExp α e v.1.val).mapMatrix
            (immMatrix K n ((2 * α + 3) * k) j)).prod 0 0 := by
  change ((MvPolynomial.aeval fun v : Fin ((2 * α + 3) * k) × Fin n × Fin n ↦
      (X v : MvPolynomial _ K) ^ immPowExp α e v.1.val).mapMatrix
        (List.ofFn (immMatrix K n ((2 * α + 3) * k))).prod) 0 0 = _
  rw [map_list_prod, List.map_ofFn]
  rfl

/-- When `e = 1`, `immPow` coincides identically with `imm`. -/
theorem immPow_one [CommSemiring K] (n α k : ℕ) [NeZero n] :
    immPow K n α k 1 = imm K n ((2 * α + 3) * k) := by
  have hexp : ∀ v : Fin ((2 * α + 3) * k) × Fin n × Fin n,
      (X v : MvPolynomial _ K) ^ immPowExp α 1 v.1.val = X v := fun v ↦ by
    simp only [immPowExp]; split_ifs <;> simp
  simp only [immPow, hexp]
  exact MvPolynomial.aeval_X_left_apply (imm K n ((2 * α + 3) * k))

/-- Right-suffix composition `π_{i, α-1} ∘ ⋯ ∘ π_{i, α-m}` for block `i` (used in Eq. (8.12)). -/
def permRightSuffix {n α k : ℕ} (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n))
    (i : Fin k) : (m : ℕ) → m ≤ α → Equiv.Perm (Fin n)
  | 0, _ => 1
  | m + 1, hm => permRightSuffix π i m (Nat.le_of_succ_le hm) * π (i, ⟨α - 1 - m, by omega⟩)

/-- Left-prefix composition `π_{i, α+m-1} ∘ ⋯ ∘ π_{i, α}` for block `i` (used in Eq. (8.13)). -/
def permLeftPrefix {n α k : ℕ} (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n))
    (i : Fin k) : (m : ℕ) → m ≤ α → Equiv.Perm (Fin n)
  | 0, _ => 1
  | m + 1, hm => π (i, ⟨α + m, by omega⟩) * permLeftPrefix π i m (Nat.le_of_succ_le hm)

private lemma block_div_lt {α k : ℕ} (l : Fin ((2 * α + 3) * k)) :
    l.val / (2 * α + 3) < k :=
  Nat.div_lt_of_lt_mul l.isLt

private lemma block_idx_lt {α k : ℕ} (i : Fin k) {s : ℕ} (hs : s < 2 * α + 3) :
    i.val * (2 * α + 3) + s < (2 * α + 3) * k := by
  have hi := i.isLt
  nlinarith

/-- The permutation restriction `σ_π` mapping `IMM_{n, (2α+3)k}` variables to `SSPVar n α k ⊕ Bool`
(Eq. (8.10)–(8.13)). -/
def immRestriction {n α k : ℕ} [NeZero n] (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) :
    (Fin ((2 * α + 3) * k) × Fin n × Fin n) → SSPVar n α k ⊕ Bool :=
  fun ⟨l, a, b⟩ ↦
    let i : Fin k := ⟨l.val / (2 * α + 3), block_div_lt l⟩
    let r := l.val % (2 * α + 3)
    if hr0 : r = 0 then Sum.inr (decide (a = 0))
    else if hr1 : r ≤ α then
      let q : Fin (2 * α) := ⟨r - 1, by omega⟩
      if π (i, q) a = b then
        Sum.inl (Sum.inr (i, q, permRightSuffix π i (α - r) (by omega) b))
      else Sum.inr false
    else if hr2 : r = α + 1 then
      Sum.inl (Sum.inl (i, a, b))
    else if hr3 : r ≤ 2 * α + 1 then
      let q : Fin (2 * α) := ⟨r - 2, by omega⟩
      if π (i, q) a = b then
        Sum.inl (Sum.inr (i, q, (permLeftPrefix π i (r - (α + 2)) (by omega)).symm a))
      else Sum.inr false
    else Sum.inr (decide (b = 0))

/-- Every restriction `immRestriction π` is injective on surviving variables (Lemma 8.1(2)). -/
theorem immRestriction_inj {n α k : ℕ} [NeZero n]
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) :
    ∀ u₁ u₂ v, immRestriction π u₁ = Sum.inl v → immRestriction π u₂ = Sum.inl v → u₁ = u₂ := by
  intro ⟨l₁, a₁, b₁⟩ ⟨l₂, a₂, b₂⟩ v h1 h2
  have hdecode : ∀ (l : Fin ((2 * α + 3) * k)) (a b : Fin n),
      immRestriction π (l, a, b) = Sum.inl v →
      let i : Fin k := ⟨l.val / (2 * α + 3), block_div_lt l⟩
      (l.val % (2 * α + 3) = α + 1 ∧ v = Sum.inl (i, a, b)) ∨
      (1 ≤ l.val % (2 * α + 3) ∧ l.val % (2 * α + 3) ≤ α ∧
        ∃ (hq : l.val % (2 * α + 3) - 1 < 2 * α) (hs : α - l.val % (2 * α + 3) ≤ α),
          π (i, ⟨l.val % (2 * α + 3) - 1, hq⟩) a = b ∧
          v = Sum.inr (i, ⟨l.val % (2 * α + 3) - 1, hq⟩,
            permRightSuffix π i (α - l.val % (2 * α + 3)) hs b)) ∨
      (α + 2 ≤ l.val % (2 * α + 3) ∧ l.val % (2 * α + 3) ≤ 2 * α + 1 ∧
        ∃ (hq : l.val % (2 * α + 3) - 2 < 2 * α) (hs : l.val % (2 * α + 3) - (α + 2) ≤ α),
          π (i, ⟨l.val % (2 * α + 3) - 2, hq⟩) a = b ∧
          v = Sum.inr (i, ⟨l.val % (2 * α + 3) - 2, hq⟩,
            (permLeftPrefix π i (l.val % (2 * α + 3) - (α + 2)) hs).symm a)) := by
    intro l a b h
    simp only [immRestriction] at h
    split_ifs at h with hr0 hr1 hpi1 hr2 hr3 hpi3
    · right; left
      exact ⟨by omega, hr1, by omega, by omega, hpi1, (Sum.inl.inj h).symm⟩
    · left; exact ⟨hr2, (Sum.inl.inj h).symm⟩
    · right; right
      exact ⟨by omega, hr3, by omega, by omega, hpi3, (Sum.inl.inj h).symm⟩
  rcases hdecode l₁ a₁ b₁ h1 with ⟨hm1, hv1⟩ | ⟨hm1a, hm1b, hq1, hs1, hpi1, hv1⟩ |
      ⟨hm1a, hm1b, hq1, hs1, hpi1, hv1⟩ <;>
    rcases hdecode l₂ a₂ b₂ h2 with ⟨hm2, hv2⟩ | ⟨hm2a, hm2b, hq2, hs2, hpi2, hv2⟩ |
      ⟨hm2a, hm2b, hq2, hs2, hpi2, hv2⟩ <;>
    rw [hv1] at hv2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq] at hv2
  · rcases hv2 with ⟨hdiv, ha, hb⟩
    have hl : l₁ = l₂ := Fin.ext (by
      have d1 := Nat.div_add_mod l₁.val (2 * α + 3)
      have d2 := Nat.div_add_mod l₂.val (2 * α + 3)
      rw [← d1, ← d2, hdiv, hm1, hm2])
    exact Prod.ext hl (Prod.ext (Fin.ext ha) (Fin.ext hb))
  · rcases hv2 with ⟨hdiv, hqeq, hceq⟩
    have hmod : l₁.val % (2 * α + 3) = l₂.val % (2 * α + 3) := by omega
    have hl : l₁ = l₂ := Fin.ext (by
      have d1 := Nat.div_add_mod l₁.val (2 * α + 3)
      have d2 := Nat.div_add_mod l₂.val (2 * α + 3)
      rw [← d1, ← d2, hdiv, hmod])
    subst hl
    have hb : b₁ = b₂ :=
      (permRightSuffix π _ (α - l₁.val % (2 * α + 3)) hs1).injective (Fin.ext hceq)
    subst hb
    have ha : a₁ = a₂ := (π _).injective (hpi1.trans hpi2.symm)
    subst ha; rfl
  · rcases hv2 with ⟨_, hqeq, _⟩; omega
  · rcases hv2 with ⟨_, hqeq, _⟩; omega
  · rcases hv2 with ⟨hdiv, hqeq, hceq⟩
    have hmod : l₁.val % (2 * α + 3) = l₂.val % (2 * α + 3) := by omega
    have hl : l₁ = l₂ := Fin.ext (by
      have d1 := Nat.div_add_mod l₁.val (2 * α + 3)
      have d2 := Nat.div_add_mod l₂.val (2 * α + 3)
      rw [← d1, ← d2, hdiv, hmod])
    subst hl
    have ha : a₁ = a₂ :=
      (permLeftPrefix π _ (l₁.val % (2 * α + 3) - (α + 2)) hs1).symm.injective (Fin.ext hceq)
    subst ha
    have hb : b₁ = b₂ := hpi1.symm.trans hpi2
    subst hb; rfl

private theorem immRestriction_zero {n α k : ℕ} [NeZero n]
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (i : Fin k) (a b : Fin n) :
    immRestriction π (⟨i.val * (2 * α + 3), by have hi := i.isLt; nlinarith⟩, a, b) =
      Sum.inr (decide (a = 0)) := by
  have hmod : (i.val * (2 * α + 3)) % (2 * α + 3) = 0 := Nat.mul_mod_left i.val (2 * α + 3)
  simp only [immRestriction, hmod, ↓reduceDIte]

private theorem immRestriction_left {n α k : ℕ} [NeZero n]
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (i : Fin k) {m : ℕ} (hm : m < α)
    (a b : Fin n) :
    immRestriction π (⟨i.val * (2 * α + 3) + (m + 1), block_idx_lt i (by omega)⟩, a, b) =
      if π (i, ⟨m, by omega⟩) a = b then
        Sum.inl (Sum.inr (i, ⟨m, by omega⟩, permRightSuffix π i (α - (m + 1)) (by omega) b))
      else Sum.inr false := by
  have hmod : (i.val * (2 * α + 3) + (m + 1)) % (2 * α + 3) = m + 1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (i.val * (2 * α + 3) + (m + 1)) / (2 * α + 3) = i.val := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  simp only [immRestriction, hmod]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  have hi_eq : (⟨(i.val * (2 * α + 3) + (m + 1)) / (2 * α + 3),
      block_div_lt ⟨i.val * (2 * α + 3) + (m + 1), block_idx_lt i (by omega)⟩⟩ : Fin k) = i :=
    Fin.ext hdiv
  have hq_eq : (⟨m + 1 - 1, by omega⟩ : Fin (2 * α)) = ⟨m, by omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [hi_eq, hq_eq]

private theorem immRestriction_mid {n α k : ℕ} [NeZero n]
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (i : Fin k) (a b : Fin n) :
    immRestriction π (⟨i.val * (2 * α + 3) + (α + 1), block_idx_lt i (by omega)⟩, a, b) =
      Sum.inl (Sum.inl (i, a, b)) := by
  have hmod : (i.val * (2 * α + 3) + (α + 1)) % (2 * α + 3) = α + 1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (i.val * (2 * α + 3) + (α + 1)) / (2 * α + 3) = i.val := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  simp only [immRestriction, hmod]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left trivial]
  have hi_eq : (⟨(i.val * (2 * α + 3) + (α + 1)) / (2 * α + 3),
      block_div_lt ⟨i.val * (2 * α + 3) + (α + 1), block_idx_lt i (by omega)⟩⟩ : Fin k) = i :=
    Fin.ext hdiv
  rw [hi_eq]

private theorem immRestriction_right {n α k : ℕ} [NeZero n]
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (i : Fin k) {m : ℕ} (hm : m < α)
    (a b : Fin n) :
    immRestriction π (⟨i.val * (2 * α + 3) + (α + 2 + m), block_idx_lt i (by omega)⟩, a, b) =
      if π (i, ⟨m + α, by omega⟩) a = b then
        Sum.inl (Sum.inr (i, ⟨m + α, by omega⟩, (permLeftPrefix π i m (by omega)).symm a))
      else Sum.inr false := by
  have hmod : (i.val * (2 * α + 3) + (α + 2 + m)) % (2 * α + 3) = α + 2 + m := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (i.val * (2 * α + 3) + (α + 2 + m)) / (2 * α + 3) = i.val := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  simp only [immRestriction, hmod]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]
  have hi_eq : (⟨(i.val * (2 * α + 3) + (α + 2 + m)) / (2 * α + 3),
      block_div_lt ⟨i.val * (2 * α + 3) + (α + 2 + m), block_idx_lt i (by omega)⟩⟩ : Fin k) = i :=
    Fin.ext hdiv
  have hq_eq : (⟨α + 2 + m - 2, by omega⟩ : Fin (2 * α)) = ⟨m + α, by omega⟩ :=
    Fin.ext (by simp only; omega)
  have hcast_lp : ∀ {a' b' : ℕ} (hab : a' = b') (ha : a' ≤ α) (hb : b' ≤ α),
      permLeftPrefix π i a' ha = permLeftPrefix π i b' hb := by
    rintro a' _ rfl _ _; rfl
  rw [hi_eq, hq_eq, hcast_lp (show α + 2 + m - (α + 2) = m by omega)]

private theorem immRestriction_last {n α k : ℕ} [NeZero n]
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (i : Fin k) (a b : Fin n) :
    immRestriction π (⟨i.val * (2 * α + 3) + (2 * α + 2), block_idx_lt i (by omega)⟩, a, b) =
      Sum.inr (decide (b = 0)) := by
  have hmod : (i.val * (2 * α + 3) + (2 * α + 2)) % (2 * α + 3) = 2 * α + 2 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [immRestriction, hmod]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]

private theorem permRightSuffix_zero {n α k : ℕ}
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (i : Fin k) (m : ℕ) (hm : m ≤ α)
    (h0 : m = 0) : permRightSuffix π i m hm = 1 := by
  subst h0; rfl

private theorem list_ofFn_prod_blocks {M : Type*} [Monoid M] (L k : ℕ) (f : Fin (L * k) → M) :
    (List.ofFn f).prod =
      (List.ofFn fun i : Fin k ↦
        (List.ofFn fun s : Fin L ↦
          f ⟨i.val * L + s.val, by
            have h1 : i.val * L + s.val < (i.val + 1) * L := by
              rw [Nat.succ_mul]; exact Nat.add_lt_add_left s.isLt _
            rw [Nat.mul_comm L k]
            exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right L i.isLt)⟩).prod).prod := by
  suffices h : ∀ m (hm : m ≤ k),
      (List.ofFn fun l : Fin (L * m) ↦
          f ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.mul_le_mul_left L hm)⟩).prod =
        (List.ofFn fun i : Fin m ↦
          (List.ofFn fun s : Fin L ↦
            f ⟨i.val * L + s.val, by
              have h1 : i.val * L + s.val < (i.val + 1) * L := by
                rw [Nat.succ_mul]; exact Nat.add_lt_add_left s.isLt _
              rw [Nat.mul_comm L k]
              exact Nat.lt_of_lt_of_le h1
                (Nat.mul_le_mul_right L (Nat.lt_of_lt_of_le i.isLt hm))⟩).prod).prod by
    exact h k le_rfl
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hlist : (List.ofFn fun l : Fin (L * (m + 1)) ↦
            f ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.mul_le_mul_left L hm)⟩) =
        (List.ofFn fun l : Fin (L * m) ↦
            f ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.mul_le_mul_left L hm')⟩) ++
        (List.ofFn fun s : Fin L ↦
            f ⟨m * L + s.val, by
              have h1 : m * L + s.val < (m + 1) * L := by
                rw [Nat.succ_mul]; exact Nat.add_lt_add_left s.isLt _
              rw [Nat.mul_comm L k]
              exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right L hm)⟩) := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_append]; ring
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        split_ifs with hjm
        · rfl
        · congr 1; apply Fin.ext; simp only [Nat.mul_comm m L]; omega
    rw [hlist, List.prod_append, ih hm']
    conv_rhs => rw [List.ofFn_succ', List.prod_concat]
    rfl

/-- Restricted `IMMP` layer matrix `M l` after applying `immRestriction π`. -/
private noncomputable def immPowMatrix (K : Type*) [CommSemiring K] (n α k e : ℕ) [NeZero n]
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (l : Fin ((2 * α + 3) * k)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (SSPVar n α k) K) :=
  ((projection (DepthFourCircuit.boolToConst K (immRestriction π))).comp
    (MvPolynomial.aeval fun v : Fin ((2 * α + 3) * k) × Fin n × Fin n ↦
      (X v : MvPolynomial _ K) ^ immPowExp α e v.1.val)).mapMatrix
    (immMatrix K n ((2 * α + 3) * k) l)

private theorem immPowMatrix_apply [CommSemiring K] {n α k e : ℕ} [NeZero n]
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (l : Fin ((2 * α + 3) * k)) (a b : Fin n) :
    immPowMatrix K n α k e π l a b =
      (Sum.elim X (fun c ↦ MvPolynomial.C c)
        (DepthFourCircuit.boolToConst K (immRestriction π) (l, a, b))) ^
          immPowExp α e l.val := by
  simp only [immPowMatrix, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix, Matrix.of_apply,
    AlgHom.comp_apply, aeval_X, map_pow, projection_X]

/-- Helper: each single block of `2 * α + 3` restricted `IMMP` matrices multiplies to a rank-1
matrix with `(0, 0)`-entry `sspHardFactor K n α k e i`. -/
private theorem immRestriction_block_eval [CommSemiring K] {n α k e : ℕ} [NeZero n] (he : 1 ≤ e)
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) (i : Fin k) (u v : Fin n) :
    ((List.ofFn fun s : Fin (2 * α + 3) ↦
      immPowMatrix K n α k e π ⟨i.val * (2 * α + 3) + s.val, block_idx_lt i s.isLt⟩).prod) u v =
      if u = 0 ∧ v = 0 then sspHardFactor K n α k e i else 0 := by
  classical
  have he0 : e ≠ 0 := by omega
  let M := immPowMatrix K n α k e π
  let leftProd (m : ℕ) (hm : m ≤ α) :
      Matrix (Fin n) (Fin n) (MvPolynomial (SSPVar n α k) K) :=
    (List.ofFn fun s : Fin (m + 1) ↦
      M ⟨i.val * (2 * α + 3) + s.val, block_idx_lt i (by have := s.isLt; omega)⟩).prod
  have hleft : ∀ m (hm : m ≤ α) (u b : Fin n),
      leftProd m hm u b =
        if u = 0 then
          ∏ c : Fin m, X (Sum.inr (i, ⟨c.val, by omega⟩,
            permRightSuffix π i (α - m) (by omega) b)) ^ e
        else 0 := by
    intro m
    induction m with
    | zero =>
      intro hm u b
      simp only [leftProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, Fin.val_zero, add_zero, M, immPowMatrix_apply, DepthFourCircuit.boolToConst_apply]
      rw [immRestriction_zero π i u b]
      have hmod : (i.val * (2 * α + 3)) % (2 * α + 3) = 0 := Nat.mul_mod_left i.val (2 * α + 3)
      have hexp : immPowExp α e (i.val * (2 * α + 3)) = e := by
        simp only [immPowExp, hmod]; rw [ite_eq_right (by omega)]
      rw [hexp]
      by_cases hu : u = 0 <;> simp [hu, zero_pow he0]
    | succ m ih =>
      intro hm u b
      have hsplit : leftProd (m + 1) hm =
          leftProd m (Nat.le_of_succ_le hm) *
            M ⟨i.val * (2 * α + 3) + (m + 1), block_idx_lt i (by omega)⟩ := by
        simp only [leftProd, List.ofFn_succ', List.prod_concat]; rfl
      rw [hsplit, Matrix.mul_apply]
      have hmod : (i.val * (2 * α + 3) + (m + 1)) % (2 * α + 3) = m + 1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hexp : immPowExp α e (i.val * (2 * α + 3) + (m + 1)) = e := by
        simp only [immPowExp, hmod]; rw [ite_eq_right (by omega)]
      have hMm : ∀ x : Fin n,
          M ⟨i.val * (2 * α + 3) + (m + 1), block_idx_lt i (by omega)⟩ x b =
            if π (i, ⟨m, by omega⟩) x = b then
              X (Sum.inr (i, ⟨m, by omega⟩, permRightSuffix π i (α - (m + 1)) (by omega) b)) ^ e
            else 0 := fun x ↦ by
        simp only [M, immPowMatrix_apply, hexp, DepthFourCircuit.boolToConst_apply]
        rw [immRestriction_left π i (by omega)]
        split_ifs <;> simp [zero_pow he0]
      simp_rw [hMm]
      let x₀ : Fin n := (π (i, ⟨m, by omega⟩)).symm b
      rw [Finset.sum_eq_single x₀]
      · rw [ih (Nat.le_of_succ_le hm) u x₀]
        have hpx : π (i, ⟨m, by omega⟩) x₀ = b := Equiv.apply_symm_apply _ b
        rw [ite_eq_left hpx]
        by_cases hu : u = 0
        · rw [ite_eq_left hu, ite_eq_left hu, Fin.prod_univ_castSucc]
          congr 1
          refine Finset.prod_congr rfl fun c _ ↦ ?_
          have hstep_r : permRightSuffix π i (α - m) (by omega) x₀ =
              permRightSuffix π i (α - (m + 1)) (by omega) b := by
            have hsub : α - m = (α - (m + 1)) + 1 := by omega
            have hidx : α - 1 - (α - (m + 1)) = m := by omega
            generalize_proofs hp1 hp2
            have heq_f : permRightSuffix π i (α - m) hp1 =
                permRightSuffix π i (α - (m + 1)) hp2 * π (i, ⟨m, by omega⟩) := by
              have haux : ∀ (s : ℕ) (hs : s + 1 ≤ α),
                  permRightSuffix π i (s + 1) hs =
                    permRightSuffix π i s (Nat.le_of_succ_le hs) *
                      π (i, ⟨α - 1 - s, by omega⟩) := fun _ _ ↦ rfl
              have h1 := haux (α - (m + 1)) (by omega)
              have hfin : (⟨α - 1 - (α - (m + 1)), by omega⟩ : Fin (2 * α)) =
                  ⟨m, by omega⟩ := Fin.ext hidx
              rw [hfin] at h1
              have hcast : ∀ {a b' : ℕ} (hab : a = b') (ha : a ≤ α) (hb : b' ≤ α),
                  permRightSuffix π i a ha = permRightSuffix π i b' hb := by
                rintro a _ rfl _ _; rfl
              exact (hcast hsub hp1 (by omega)).trans h1
            rw [heq_f, Equiv.Perm.mul_apply, hpx]
          rw [hstep_r]
          simp only [Fin.val_castSucc]
        · simp [hu]
      · intro x _ hne
        have hnp : π (i, ⟨m, by omega⟩) x ≠ b := fun h ↦
          hne ((π (i, ⟨m, by omega⟩)).injective (h.trans (Equiv.apply_symm_apply _ b).symm))
        simp [hnp]
      · intro h; exact absurd (Finset.mem_univ _) h
  let rightProd (m : ℕ) (hm : m ≤ α) :
      Matrix (Fin n) (Fin n) (MvPolynomial (SSPVar n α k) K) :=
    (List.ofFn fun s : Fin m ↦
      M ⟨i.val * (2 * α + 3) + (α + 2 + s.val),
        block_idx_lt i (by have := s.isLt; omega)⟩).prod
  have hright : ∀ m (hm : m ≤ α) (b w : Fin n),
      rightProd m hm b w =
        if w = permLeftPrefix π i m hm b then
          ∏ c : Fin m, X (Sum.inr (i, ⟨c.val + α, by omega⟩, b)) ^ e
        else 0 := by
    intro m
    induction m with
    | zero =>
      intro hm b w
      simp only [rightProd, List.ofFn_zero, List.prod_nil, Matrix.one_apply, permLeftPrefix,
        Equiv.Perm.one_apply, Finset.univ_eq_empty, Finset.prod_empty]
      by_cases hbw : b = w <;> simp [hbw, eq_comm]
    | succ m ih =>
      intro hm b w
      have hsplit : rightProd (m + 1) hm =
          rightProd m (Nat.le_of_succ_le hm) *
            M ⟨i.val * (2 * α + 3) + (α + 2 + m), block_idx_lt i (by omega)⟩ := by
        simp only [rightProd, List.ofFn_succ', List.prod_concat]; rfl
      rw [hsplit, Matrix.mul_apply]
      have hmod : (i.val * (2 * α + 3) + (α + 2 + m)) % (2 * α + 3) = α + 2 + m := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hexp : immPowExp α e (i.val * (2 * α + 3) + (α + 2 + m)) = e := by
        simp only [immPowExp, hmod]; rw [ite_eq_right (by omega)]
      have hMm : ∀ x : Fin n,
          M ⟨i.val * (2 * α + 3) + (α + 2 + m), block_idx_lt i (by omega)⟩ x w =
            if π (i, ⟨m + α, by omega⟩) x = w then
              X (Sum.inr (i, ⟨m + α, by omega⟩,
                (permLeftPrefix π i m (Nat.le_of_succ_le hm)).symm x)) ^ e
            else 0 := fun x ↦ by
        simp only [M, immPowMatrix_apply, hexp, DepthFourCircuit.boolToConst_apply]
        rw [immRestriction_right π i (by omega)]
        split_ifs <;> simp [zero_pow he0]
      let x₀ : Fin n := permLeftPrefix π i m (Nat.le_of_succ_le hm) b
      rw [Finset.sum_eq_single x₀]
      · rw [ih (Nat.le_of_succ_le hm) b x₀, ite_eq_left rfl, hMm x₀]
        have hsym : (permLeftPrefix π i m (Nat.le_of_succ_le hm)).symm x₀ = b :=
          Equiv.symm_apply_apply _ b
        rw [hsym]
        have hpref_eq : permLeftPrefix π i (m + 1) hm b = π (i, ⟨m + α, by omega⟩) x₀ := by
          simp only [permLeftPrefix, Equiv.Perm.mul_apply, x₀]
          have hq : (⟨α + m, by omega⟩ : Fin (2 * α)) = ⟨m + α, by omega⟩ :=
            Fin.ext (by simp only; omega)
          rw [hq]
        rw [hpref_eq]
        by_cases hw : w = π (i, ⟨m + α, by omega⟩) x₀
        · rw [ite_eq_left hw.symm, ite_eq_left hw, Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
        · rw [ite_eq_right (Ne.symm hw), ite_eq_right hw, mul_zero]
      · intro x _ hne
        rw [ih (Nat.le_of_succ_le hm) b x, ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hblock_split :
      (List.ofFn fun s : Fin (2 * α + 3) ↦
        M ⟨i.val * (2 * α + 3) + s.val, block_idx_lt i s.isLt⟩).prod =
      leftProd α le_rfl *
        M ⟨i.val * (2 * α + 3) + (α + 1), block_idx_lt i (by omega)⟩ *
        rightProd α le_rfl *
        M ⟨i.val * (2 * α + 3) + (2 * α + 2), block_idx_lt i (by omega)⟩ := by
    have hlist : (List.ofFn fun s : Fin (2 * α + 3) ↦
          M ⟨i.val * (2 * α + 3) + s.val, block_idx_lt i s.isLt⟩) =
        (List.ofFn fun s : Fin (α + 1) ↦
          M ⟨i.val * (2 * α + 3) + s.val, block_idx_lt i (by have := s.isLt; omega)⟩) ++
        [M ⟨i.val * (2 * α + 3) + (α + 1), block_idx_lt i (by omega)⟩] ++
        (List.ofFn fun s : Fin α ↦
          M ⟨i.val * (2 * α + 3) + (α + 2 + s.val),
            block_idx_lt i (by have := s.isLt; omega)⟩) ++
        [M ⟨i.val * (2 * α + 3) + (2 * α + 2), block_idx_lt i (by omega)⟩] := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_nil]
        omega
      · intro j hj1 hj2
        rw [List.getElem_ofFn]
        simp only [List.length_ofFn] at hj1
        have hlen1 : (List.ofFn fun s : Fin (α + 1) ↦
            M ⟨i.val * (2 * α + 3) + s.val,
              block_idx_lt i (by have := s.isLt; omega)⟩).length = α + 1 := List.length_ofFn
        have hlen2 : (List.ofFn fun s : Fin α ↦
            M ⟨i.val * (2 * α + 3) + (α + 2 + s.val),
              block_idx_lt i (by have := s.isLt; omega)⟩).length = α := List.length_ofFn
        by_cases h1 : j < α + 1
        · rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_cons, List.length_nil, hlen1, hlen2]
              omega),
            List.getElem_append_left (by
              simp only [List.length_append, List.length_cons, List.length_nil, hlen1]; omega),
            List.getElem_append_left (by omega), List.getElem_ofFn]
        · by_cases h2 : j = α + 1
          · subst h2
            rw [List.getElem_append_left (by
                simp only [List.length_append, List.length_cons, List.length_nil, hlen1, hlen2]
                omega),
              List.getElem_append_left (by
                simp only [List.length_append, List.length_cons, List.length_nil, hlen1]; omega),
              List.getElem_append_right (by omega)]
            simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
          · by_cases h3 : j < 2 * α + 2
            · rw [List.getElem_append_left (by
                  simp only [List.length_append, List.length_cons, List.length_nil, hlen1, hlen2]
                  omega),
                List.getElem_append_right (by
                  simp only [List.length_append, List.length_cons, List.length_nil, hlen1]; omega),
                List.getElem_ofFn]
              congr 1; apply Fin.ext
              simp only [List.length_append, List.length_cons, List.length_nil, hlen1]
              omega
            · rw [List.getElem_append_right (by
                  simp only [List.length_append, List.length_cons, List.length_nil, hlen1, hlen2]
                  omega)]
              have hj_eq : j = 2 * α + 2 := by omega
              have hidx0 : 2 * α + 2 - (α + 1 + 1 + α) = 0 := by omega
              simp only [hj_eq, List.length_append, List.length_cons, List.length_nil,
                hlen1, hlen2, hidx0, List.getElem_cons_zero]
    simp only [leftProd, rightProd, hlist, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, mul_assoc]
  have hM_mid : ∀ a b : Fin n,
      M ⟨i.val * (2 * α + 3) + (α + 1), block_idx_lt i (by omega)⟩ a b =
        X (Sum.inl (i, a, b)) := by
    intro a b
    have hmod : (i.val * (2 * α + 3) + (α + 1)) % (2 * α + 3) = α + 1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hexp : immPowExp α e (i.val * (2 * α + 3) + (α + 1)) = 1 := by
      simp only [immPowExp, hmod, ↓reduceIte]
    simp only [M, immPowMatrix_apply, hexp, DepthFourCircuit.boolToConst_apply]
    rw [immRestriction_mid]
    simp only [Sum.elim_inl, pow_one]
  have hM_last : ∀ w v : Fin n,
      M ⟨i.val * (2 * α + 3) + (2 * α + 2), block_idx_lt i (by omega)⟩ w v =
        if v = 0 then 1 else 0 := by
    intro w v
    have hmod : (i.val * (2 * α + 3) + (2 * α + 2)) % (2 * α + 3) = 2 * α + 2 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hexp : immPowExp α e (i.val * (2 * α + 3) + (2 * α + 2)) = e := by
      simp only [immPowExp, hmod]; rw [ite_eq_right (by omega)]
    simp only [M, immPowMatrix_apply, hexp, DepthFourCircuit.boolToConst_apply]
    rw [immRestriction_last]
    by_cases hv : v = 0 <;> simp [hv, zero_pow he0]
  change ((List.ofFn fun s : Fin (2 * α + 3) ↦
    M ⟨i.val * (2 * α + 3) + s.val, block_idx_lt i s.isLt⟩).prod) u v = _
  rw [hblock_split]
  simp only [Matrix.mul_apply, hleft α le_rfl, hM_mid, hright α le_rfl, hM_last,
    permRightSuffix_zero π i (α - α) _ (Nat.sub_self α), Equiv.Perm.one_apply]
  by_cases huv : u = 0 ∧ v = 0
  · rcases huv with ⟨rfl, rfl⟩
    rw [sspHardFactor_eq]
    simp only [and_self, ↓reduceIte, mul_one]
    rw [Finset.sum_comm]
    simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.prod_mul_distrib]; ring
  · rw [ite_eq_right huv]
    rcases not_and_or.mp huv with hu | hv
    · simp [hu]
    · simp [hv]

/-- **Lemma 8.1(1) / Theorem 1.6 restriction identity**: for every `π` and every `1 ≤ e`,
applying `immRestriction π` to `immPow K n α k e` yields `sspHardPoly K n α k e` identically!
(In particular, for `e = 1`, `immRestriction π` maps `imm K n ((2 * α + 3) * k)` to
`sspHardPoly K n α k 1 = F_{n, d, k}`.) -/
theorem projection_immPow_immRestriction [CommSemiring K] {n α k e : ℕ} [NeZero n] (he : 1 ≤ e)
    (π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) :
    projection (DepthFourCircuit.boolToConst K (immRestriction π)) (immPow K n α k e) =
      sspHardPoly K n α k e := by
  classical
  let M := immPowMatrix K n α k e π
  let blockMat (i : Fin k) : Matrix (Fin n) (Fin n) (MvPolynomial (SSPVar n α k) K) :=
    (List.ofFn fun s : Fin (2 * α + 3) ↦
      M ⟨i.val * (2 * α + 3) + s.val, block_idx_lt i s.isLt⟩).prod
  have hblock_ev : ∀ (i : Fin k) (u v : Fin n),
      blockMat i u v = if u = 0 ∧ v = 0 then sspHardFactor K n α k e i else 0 :=
    immRestriction_block_eval he π
  have hprod_B : ∀ m (hm : m ≤ k),
      ((List.ofFn fun i : Fin m ↦ blockMat ⟨i.val, by omega⟩).prod) 0 0 =
        ∏ i : Fin m, sspHardFactor K n α k e ⟨i.val, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.ofFn_succ', List.prod_concat, Matrix.mul_apply, Fin.prod_univ_castSucc]
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hm), hblock_ev ⟨m, hm⟩ 0 0, ite_eq_left ⟨rfl, rfl⟩]
      · intro c _ hc
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hblock_ev ⟨m, hm⟩ c 0, ite_eq_right (by simp [hc]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  change (((projection (DepthFourCircuit.boolToConst K (immRestriction π))).comp
    (MvPolynomial.aeval fun v : Fin ((2 * α + 3) * k) × Fin n × Fin n ↦
      (X v : MvPolynomial _ K) ^ immPowExp α e v.1.val)).mapMatrix
    (List.ofFn (immMatrix K n ((2 * α + 3) * k))).prod) 0 0 = sspHardPoly K n α k e
  rw [map_list_prod, List.map_ofFn]
  have hM_eq : List.ofFn
      (((projection (DepthFourCircuit.boolToConst K (immRestriction π))).comp
        (MvPolynomial.aeval fun v : Fin ((2 * α + 3) * k) × Fin n × Fin n ↦
          (X v : MvPolynomial _ K) ^ immPowExp α e v.1.val)).mapMatrix ∘
        immMatrix K n ((2 * α + 3) * k)) =
      List.ofFn M := rfl
  rw [hM_eq, list_ofFn_prod_blocks (2 * α + 3) k M]
  exact (hprod_B k le_rfl).trans rfl

/-- **Lemma 8.1 / Lemma 8.2**: for `3 ≤ n`, `1 ≤ α`, `1 ≤ τ`, any `ΣΠΣΠ` circuit `C` on
`Fin ((2 * α + 3) * k) × Fin n × Fin n`:
1. The number of permutation tuples `π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n)` is
   `(n!)^(2 * α * k)`.
2. For EVERY `π`, `C.restrict01 (immRestriction π)` computes the projected polynomial, preserves
   `top`, `middle`, `bottom`, `size`, and preserves `IsMultiR r`.
3. The number of `π` for which `C.restrict01 (immRestriction π)` has `Z`-bottom support at most `τ`
   is at least `(1 - C.bottom * (e / n)^τ) * (n!)^(2 * α * k)` (and hence whenever
   `C.size * (e / n)^τ < 1`, there exists `π` achieving `ZSupportAtMost (sspZ n α k) τ`). -/
theorem lemma_8_1 [CommSemiring K] {n α k τ : ℕ} [NeZero n] (hn : 3 ≤ n)
    (C : DepthFourCircuit K (Fin ((2 * α + 3) * k) × Fin n × Fin n))
    [DecidablePred fun π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n) ↦
      (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ] :
    let Ω := Fin k × Fin (2 * α) → Equiv.Perm (Fin n)
    Fintype.card Ω = (n.factorial) ^ (2 * α * k) ∧
    ((1 - (C.size : ℝ) * (Real.exp 1 / (n : ℝ)) ^ τ) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun π : Ω ↦
        (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ).card : ℝ)) := by
  classical
  intro Ω
  have hcard_Ω : Fintype.card Ω = (n.factorial) ^ (2 * α * k) := by
    simp only [Ω, Fintype.card_fun, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin]
    ring
  refine ⟨hcard_Ω, ?_⟩
  -- Map `(i, q) : Fin k × Fin (2 * α)` to the corresponding `IMM` layer (Eq. (8.15)).
  let layerOf : Fin k × Fin (2 * α) → Fin ((2 * α + 3) * k) := fun ⟨i, q⟩ ↦
    ⟨i.val * (2 * α + 3) + (if q.val < α then q.val + 1 else q.val + 2),
      block_idx_lt i (by have hq := q.isLt; split_ifs <;> omega)⟩
  have hlayer_inj : Function.Injective layerOf := by
    intro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
    have hv := congrArg Fin.val h
    simp only [layerOf] at hv
    have hr1 : (if q₁.val < α then q₁.val + 1 else q₁.val + 2) < 2 * α + 3 := by
      have := q₁.isLt; split_ifs <;> omega
    have hr2 : (if q₂.val < α then q₂.val + 1 else q₂.val + 2) < 2 * α + 3 := by
      have := q₂.isLt; split_ifs <;> omega
    have hLpos : 0 < 2 * α + 3 := by omega
    have hdiv1 : (i₁.val * (2 * α + 3) +
        if q₁.val < α then q₁.val + 1 else q₁.val + 2) / (2 * α + 3) = i₁.val := by
      rw [mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hr1, add_zero]
    have hdiv2 : (i₂.val * (2 * α + 3) +
        if q₂.val < α then q₂.val + 1 else q₂.val + 2) / (2 * α + 3) = i₂.val := by
      rw [mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hr2, add_zero]
    have hi : i₁ = i₂ := Fin.ext (by rw [← hdiv1, ← hdiv2, hv])
    subst hi
    have hq : q₁ = q₂ := Fin.ext (by split_ifs at hv <;> omega)
    subst hq; rfl
  -- For each bottom gate `b`, let `bad b` be the set of `π : Ω` where `b` survives
  -- with `Z`-support strictly greater than `τ`.
  let bad (b : Fin C.bottom) : Finset Ω :=
    Finset.univ.filter fun π ↦
      (∀ v ∈ (C.bottomExp b).support, immRestriction π v ≠ Sum.inr false) ∧
      τ < (monomialZSupp (sspZ n α k : Set _) ((C.restrict01 (immRestriction π)).bottomExp b)).card
  -- Every `π` failing `ZSupportAtMost` belongs to `bad b` for some `b : Fin C.bottom`.
  have hbad_cover : (Finset.univ.filter fun π : Ω ↦
      ¬ (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ) ⊆
      Finset.univ.biUnion bad := by
    intro π hπ
    have hnot := (Finset.mem_filter.mp hπ).2
    simp only [DepthFourCircuit.zSupportAtMost_iff, not_forall, not_le] at hnot
    obtain ⟨j, b, hmc, hgt⟩ := hnot
    refine Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_, hgt⟩⟩
    by_contra hnot_surv
    exact hmc ((DepthFourCircuit.middleCoeff_restrict01 (immRestriction π) C j b).trans
      (ite_eq_right hnot_surv))
  -- Bound `|bad b| ≤ (e / n)^τ * |Ω|` for every `b : Fin C.bottom`.
  have hbad_bound : ∀ b : Fin C.bottom,
      ((bad b).card : ℝ) ≤ (Real.exp 1 / (n : ℝ)) ^ τ * (Fintype.card Ω : ℝ) := by
    intro b
    let Cset (iq : Fin k × Fin (2 * α)) : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun ab ↦ (layerOf iq, ab.1, ab.2) ∈ (C.bottomExp b).support
    by_cases hbig : τ ≤ ∑ iq : Fin k × Fin (2 * α), (Cset iq).card
    · -- Any `π ∈ bad b` satisfies `∀ iq, ∀ ab ∈ Cset iq, π iq ab.1 = ab.2`.
      let agrees (iq : Fin k × Fin (2 * α)) : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter fun σ ↦ ∀ ab ∈ Cset iq, σ ab.1 = ab.2
      have hsub_pi : bad b ⊆ Fintype.piFinset agrees := by
        intro π hπ
        have hsurv := (Finset.mem_filter.mp hπ).2.1
        rw [Fintype.mem_piFinset]
        intro ⟨i, q⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨a, c⟩ hab ↦ ?_⟩
        have hmem : (layerOf (i, q), a, c) ∈ (C.bottomExp b).support :=
          (Finset.mem_filter.mp hab).2
        have hne := hsurv _ hmem
        have hLpos : 0 < 2 * α + 3 := by omega
        by_cases hq : q.val < α
        · have hlay : layerOf (i, q) =
              ⟨i.val * (2 * α + 3) + (q.val + 1), block_idx_lt i (by omega)⟩ :=
            Fin.ext (by simp only [layerOf, hq, ↓reduceIte])
          rw [hlay, immRestriction_left π i hq] at hne
          have hq_eq : (⟨q.val, by omega⟩ : Fin (2 * α)) = q := Fin.ext rfl
          rw [hq_eq] at hne
          by_contra hnp
          exact hne (by simp [hnp])
        · have hq_sub : q.val - α < α := by have := q.isLt; omega
          have hlay : layerOf (i, q) =
              ⟨i.val * (2 * α + 3) + (α + 2 + (q.val - α)), block_idx_lt i (by omega)⟩ :=
            Fin.ext (by simp only [layerOf, hq, ↓reduceIte]; omega)
          rw [hlay, immRestriction_right π i hq_sub] at hne
          have hq_eq : (⟨q.val - α + α, by omega⟩ : Fin (2 * α)) = q :=
            Fin.ext (by simp only; omega)
          rw [hq_eq] at hne
          by_contra hnp
          exact hne (by simp [hnp])
      have hcard_le : ((bad b).card : ℝ) ≤ ∏ iq : Fin k × Fin (2 * α), ((agrees iq).card : ℝ) := by
        have h1 : (bad b).card ≤ (Fintype.piFinset agrees).card := Finset.card_le_card hsub_pi
        rw [Fintype.card_piFinset] at h1
        exact_mod_cast h1
      have he_le1 : Real.exp 1 / (n : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := Real.exp_one_lt_d9
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc
        ((bad b).card : ℝ)
            ≤ ∏ iq : Fin k × Fin (2 * α), ((agrees iq).card : ℝ) := hcard_le
        _ ≤ ∏ iq : Fin k × Fin (2 * α),
              ((n.factorial : ℝ) * (Real.exp 1 / (n : ℝ)) ^ (Cset iq).card) := by
            gcongr with iq _
            exact claim_8_4_perm (by omega) (Cset iq)
        _ = (∏ _iq : Fin k × Fin (2 * α), (n.factorial : ℝ)) *
              (∏ iq : Fin k × Fin (2 * α), (Real.exp 1 / (n : ℝ)) ^ (Cset iq).card) :=
            Finset.prod_mul_distrib
        _ = (Fintype.card Ω : ℝ) *
              (Real.exp 1 / (n : ℝ)) ^ (∑ iq : Fin k × Fin (2 * α), (Cset iq).card) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, ← Finset.prod_pow_eq_pow_sum, hcard_Ω, Nat.cast_pow]
            congr 1; congr 1; ring
        _ ≤ (Fintype.card Ω : ℝ) * (Real.exp 1 / (n : ℝ)) ^ τ :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by positivity) he_le1 hbig) (Nat.cast_nonneg _)
        _ = (Real.exp 1 / (n : ℝ)) ^ τ * (Fintype.card Ω : ℝ) := mul_comm _ _
    · -- If `∑ |Cset iq| < τ`, then `bad b = ∅` (every `Z`-variable comes from some `Cset iq`).
      have hemp : bad b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        have hgt := (Finset.mem_filter.mp hπ).2.2
        -- Every `z ∈ monomialZSupp Z (bottomExp' b)` comes from some `(layerOf iq, a, c) ∈ supp`.
        let Xprime : Finset (Fin ((2 * α + 3) * k) × Fin n × Fin n) :=
          (Finset.univ : Finset (Fin k × Fin (2 * α))).biUnion fun iq ↦
            (Cset iq).image fun ab ↦ (layerOf iq, ab.1, ab.2)
        have hXcard : Xprime.card = ∑ iq : Fin k × Fin (2 * α), (Cset iq).card := by
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun iq _ ↦ Finset.card_image_of_injective _ ?_
            intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
          · intro iq₁ _ iq₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro v h1 h2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            simp only [Prod.mk.injEq] at heq
            exact hne (hlayer_inj heq.1).symm
        have hZsub :
            monomialZSupp (sspZ n α k : Set _)
              ((C.restrict01 (immRestriction π)).bottomExp b) ⊆
            Xprime.biUnion fun v ↦
              match immRestriction π v with | Sum.inl z => {z} | Sum.inr _ => ∅ := by
          intro z hz
          obtain ⟨hz_supp, hzZ⟩ := mem_monomialZSupp.mp hz
          have hne0 := (congrArg (fun f : SSPVar n α k →₀ ℕ ↦ f z)
            (DepthFourCircuit.bottomExp_restrict01 (immRestriction π) C b)).symm.trans_ne
              (Finsupp.mem_support_iff.mp hz_supp)
          simp only [Finsupp.sum] at hne0
          change Finsupp.applyAddHom z (∑ a ∈ (C.bottomExp b).support, _) ≠ 0 at hne0
          rw [map_sum] at hne0
          obtain ⟨v, hv_supp, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
          rw [Finsupp.applyAddHom_apply] at hv_ne
          cases hρv : immRestriction π v with
          | inr _ =>
            rw [hρv] at hv_ne
            simp only [Finsupp.zero_apply, ne_eq, not_true_eq_false] at hv_ne
          | inl z' =>
            rw [hρv] at hv_ne
            simp only [Finsupp.single_apply] at hv_ne
            have hzz : z' = z := by by_contra h; simp [h] at hv_ne
            subst hzz
            -- Since `z' ∈ sspZ`, `z' = Sum.inr _`, so `v` must lie in `Xprime`!
            have hz_right : Sum.isRight z' = true :=
              (Finset.mem_filter.mp (Finset.mem_coe.mp hzZ)).2
            rcases v with ⟨l, a, c⟩
            have hv_in : (l, a, c) ∈ Xprime := by
              simp only [immRestriction] at hρv
              split_ifs at hρv with hr0 hr1 hpi1 hr2 hr3 hpi3
              · let iq : Fin k × Fin (2 * α) :=
                  (⟨l.val / (2 * α + 3), block_div_lt l⟩,
                   ⟨l.val % (2 * α + 3) - 1, by omega⟩)
                have hlay : layerOf iq = l := by
                  ext
                  have hlt : l.val % (2 * α + 3) - 1 < α := by omega
                  simp only [layerOf, iq, hlt, ↓reduceIte]
                  have hdm := Nat.div_add_mod l.val (2 * α + 3)
                  rw [mul_comm] at hdm
                  omega
                refine Finset.mem_biUnion.mpr ⟨iq, Finset.mem_univ _, Finset.mem_image.mpr
                  ⟨(a, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlay]; exact hv_supp⟩,
                    by rw [hlay]⟩⟩
              · have hz_eq := Sum.inl.inj hρv
                rw [← hz_eq] at hz_right; simp at hz_right
              · let iq : Fin k × Fin (2 * α) :=
                  (⟨l.val / (2 * α + 3), block_div_lt l⟩,
                   ⟨l.val % (2 * α + 3) - 2, by omega⟩)
                have hlay : layerOf iq = l := by
                  ext
                  have hnot : ¬ (l.val % (2 * α + 3) - 2 < α) := by omega
                  simp only [layerOf, iq, hnot, ↓reduceIte]
                  have hdm := Nat.div_add_mod l.val (2 * α + 3)
                  rw [mul_comm] at hdm
                  omega
                refine Finset.mem_biUnion.mpr ⟨iq, Finset.mem_univ _, Finset.mem_image.mpr
                  ⟨(a, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlay]; exact hv_supp⟩,
                    by rw [hlay]⟩⟩
            refine Finset.mem_biUnion.mpr ⟨(l, a, c), hv_in, ?_⟩
            simp [hρv]
        have hZle :
            (monomialZSupp (sspZ n α k : Set _)
              ((C.restrict01 (immRestriction π)).bottomExp b)).card ≤
            Xprime.card := by
          calc
            (monomialZSupp (sspZ n α k : Set _)
                ((C.restrict01 (immRestriction π)).bottomExp b)).card
                ≤ (Xprime.biUnion fun v ↦
                    match immRestriction π v with | Sum.inl z => {z} | Sum.inr _ => ∅).card :=
                  Finset.card_le_card hZsub
            _ ≤ ∑ v ∈ Xprime,
                  (match immRestriction π v with
                    | Sum.inl z => ({z} : Finset _) | Sum.inr _ => ∅).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ Xprime, 1 := Finset.sum_le_sum
                (f := fun v ↦ (match immRestriction π v with
                  | Sum.inl z => ({z} : Finset _) | Sum.inr _ => ∅).card)
                fun v _ ↦ by cases immRestriction π v <;> simp
            _ = Xprime.card := by simp
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Union bound over all `b : Fin C.bottom`!
  have hbad_tot : ((Finset.univ.filter fun π : Ω ↦
        ¬ (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ).card : ℝ) ≤
      (C.size : ℝ) * (Real.exp 1 / (n : ℝ)) ^ τ * (Fintype.card Ω : ℝ) := by
    have h1 : ((Finset.univ.filter fun π : Ω ↦
          ¬ (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ).card : ℝ) ≤
        ∑ b : Fin C.bottom, ((bad b).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_cover).trans Finset.card_biUnion_le
    calc
      ((Finset.univ.filter fun π : Ω ↦
            ¬ (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ).card : ℝ)
          ≤ ∑ b : Fin C.bottom, ((bad b).card : ℝ) := h1
      _ ≤ ∑ _b : Fin C.bottom, ((Real.exp 1 / (n : ℝ)) ^ τ * (Fintype.card Ω : ℝ)) :=
          Finset.sum_le_sum fun b _ ↦ hbad_bound b
      _ = (C.bottom : ℝ) * ((Real.exp 1 / (n : ℝ)) ^ τ * (Fintype.card Ω : ℝ)) := by simp
      _ ≤ (C.size : ℝ) * ((Real.exp 1 / (n : ℝ)) ^ τ * (Fintype.card Ω : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr C.bottom_le_size) (by positivity)
      _ = (C.size : ℝ) * (Real.exp 1 / (n : ℝ)) ^ τ * (Fintype.card Ω : ℝ) := by ring
  have hcomp : ((Finset.univ.filter fun π : Ω ↦
        (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ).card : ℝ) +
      ((Finset.univ.filter fun π : Ω ↦
        ¬ (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ).card : ℝ) =
      (Fintype.card Ω : ℝ) := by
    have hnat := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω))
      (p := fun π : Ω ↦ (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ)
    rw [Finset.card_univ] at hnat
    exact_mod_cast hnat
  linarith

/-- Existence corollary of Lemma 8.1: whenever `(C.size : ℝ) * (e / n)^τ < 1`, there exists `π`
such that `C.restrict01 (immRestriction π)` has `Z`-bottom support at most `τ`. -/
theorem exists_low_support_restriction [CommSemiring K] {n α k τ : ℕ} [NeZero n]
    (hn : 3 ≤ n)
    (C : DepthFourCircuit K (Fin ((2 * α + 3) * k) × Fin n × Fin n))
    (hsmall : (C.size : ℝ) * (Real.exp 1 / (n : ℝ)) ^ τ < 1) :
    ∃ π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n),
      (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ := by
  classical
  obtain ⟨hcard, hprob⟩ := lemma_8_1 hn C
  have hΩ_pos : (0 : ℝ) < (Fintype.card (Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) : ℝ) := by
    rw [hcard]; positivity
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n) ↦
      (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ).card : ℝ) := by
    have h1 : 0 < (1 - (C.size : ℝ) * (Real.exp 1 / (n : ℝ)) ^ τ) *
        (Fintype.card (Fin k × Fin (2 * α) → Equiv.Perm (Fin n)) : ℝ) :=
      mul_pos (sub_pos.mpr hsmall) hΩ_pos
    exact lt_of_lt_of_le h1 hprob
  have hne : (Finset.univ.filter fun π : Fin k × Fin (2 * α) → Equiv.Perm (Fin n) ↦
      (C.restrict01 (immRestriction π)).ZSupportAtMost (sspZ n α k : Set _) τ).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨π, hπ⟩ := hne
  exact ⟨π, (Finset.mem_filter.mp hπ).2⟩

end Lemma81

end Papers.toc_v014a016
