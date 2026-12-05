module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minglong Qi, Shenwu Xiong, "On a Theorem of
   Kyureghyan and Pott", arXiv:1810.02599, https://arxiv.org/abs/1810.02599. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_02599.MainResults

import Papers.arxiv_1810_02599.DuodecicJacobi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples 1–2 and Refutation of Kyureghyan–Pott Corollary 4 & Theorem 2

This module formalizes Counterexample 1 ($q = 49 = 7^2$, `main.tex:353-365`), Counterexample 2
($q \in \{193, 769, 12289\}$, `main.tex:366-376`), the refutation of Corollary 1 (Corollary 4 of
[4], `main.tex:336-350`) and Kyureghyan–Pott's Theorem 2 (`main.tex:288, 406`), and the Case-1
disproof of the literal statement $I_3(1) = 0$ appearing at `main.tex:358, 370` (showing instead
that $I_3(1) = -3 \neq 0$, whence $(I_3(1) + 3) \bmod 4 = 0$).

All counterexample theorems are proved universally over **every** finite field $\mathbb{F}_q$ of
the stated cardinality and **every** primitive element $\alpha \in \mathbb{F}_q$, accompanied by
unconditional existence witnesses.
-/

public section

namespace Papers.arxiv_1810_02599

open Finset Polynomial

/-! ### 1. Disproof of literal $I_3(1) = 0$ and shared cubic Jacobsthal congruences -/

section CubicJacobsthalAndInvariance

/-- Every finite field `F` has a primitive root of order `Fintype.card F - 1`. -/
private lemma exists_primitiveRoot_finiteField (F : Type*) [Field F] [Fintype F] :
    ∃ α : F, IsPrimitiveRoot α (Fintype.card F - 1) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨(g : F), ?_⟩
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · have h1 : g ^ (Fintype.card F - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
    exact congrArg Units.val h1
  · intro l hl
    have hu : g ^ l = 1 := Units.ext (by simpa using hl)
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hu

/-- Disproof of the literal equality $I_3(1) = 0$ (`main.tex:358, 370`):
for any finite field $\mathbb{F}_q$ with $q = 3f + 1$ and $f$ even, $I_3(1)$ is odd and hence
$I_3(1) \neq 0$. -/
theorem jacobsthalI_three_one_ne_zero_of_even_quot {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : ℕ} (hq : Fintype.card F = 3 * f + 1) (hf : Even f) :
    jacobsthalI 3 (1 : F) ≠ 0 := by
  obtain ⟨α, hα⟩ := exists_primitiveRoot_finiteField F
  have hI0 := jacobsthalI_inv_pow_eq hα hq ⟨1, rfl⟩ hf (t := 0) (by omega)
  simp only [pow_zero, inv_one, mul_one, ↓reduceIte] at hI0
  obtain ⟨m, rfl⟩ := hf
  intro h0
  rw [h0] at hI0
  set c0 : ℕ := cosetNegCount α 3 (m + m) 0
  have hlin : (3 : ℤ) * ((m : ℤ) + (m : ℤ) - 1 - 2 * (c0 : ℤ)) = 0 := by
    push_cast at hI0; linarith
  omega

/-- Helper: from `I_3(1) = -3` and `I_3(α⁻¹) ≡ I_3(α⁻²) ≡ 0 [ZMOD 4]` on a finite field with
$q = 2^k \cdot 3 + 1$ ($k \ge 2$), deduce all Jacobsthal congruences and Eq. (3)/(4) statuses of
Counterexamples 1 and 2 (`main.tex:357-363, 369-375`). -/
private lemma cubic_counterexample_jacobsthal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {k : ℕ} (hk : 2 ≤ k)
    (hq : Fintype.card F = 2 ^ k * 3 + 1)
    (hI0 : jacobsthalI 3 (1 : F) = -3)
    (hI1 : jacobsthalI 3 ((α ^ 1)⁻¹) ≡ 0 [ZMOD 4])
    (hI2 : jacobsthalI 3 ((α ^ 2)⁻¹) ≡ 0 [ZMOD 4]) :
    jacobsthalI 3 (1 : F) = -3 ∧
    (∀ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 0 ∨ (jacobsthalI 3 β + 3) % 4 = 2) ∧
    (∃ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 2 ∧ ¬ (jacobsthalI 3 β ≡ -(3 : ℤ) [ZMOD 4])) ∧
    (∀ β : F, β ≠ 0 → β ∉ Submonoid.powers (α ^ 3) → jacobsthalI 3 β ≡ 0 [ZMOD 4]) ∧
    kpCor4Condition α 3 ∧
    ¬ negLemma2Condition α 3 := by
  have hα0 : α ≠ 0 := primitiveRoot_ne_zero hα
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hf4 : 4 ∣ 2 ^ k := by
    refine ⟨2 ^ (k - 2), ?_⟩
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
  have hodd : Odd (Fintype.card F) := by
    obtain ⟨m, hm⟩ := hf4
    exact ⟨6 * m, by rw [hq, hm]; ring⟩
  have hmem_powers : ∀ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 0 ∨ (jacobsthalI 3 β + 3) % 4 = 2 := by
    intro β hβ
    obtain ⟨m, hm⟩ := hβ
    change (α ^ 3) ^ m = β at hm
    subst hm
    have hpow : (α ^ 3) ^ m = (α ^ m) ^ 3 * 1 := by rw [← pow_mul, mul_comm 3 m, pow_mul, mul_one]
    rw [hpow, jacobsthalI_mul_pow_of_odd hodd3 (pow_ne_zero m hα0) 1,
      quadraticChar_pow_primitiveRoot hα hodd, hI0]
    rcases Nat.even_or_odd m with he | ho
    · left; rw [he.neg_one_pow]; decide
    · right; rw [ho.neg_one_pow]; decide
  have hwit : ∃ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 2 ∧ ¬ (jacobsthalI 3 β ≡ -(3 : ℤ) [ZMOD 4]) := by
    refine ⟨α ^ 3, ⟨1, pow_one _⟩, ?_⟩
    have hval : jacobsthalI 3 (α ^ 3) = 3 := by
      have h := jacobsthalI_mul_pow_of_odd hodd3 hα0 (1 : F)
      rw [mul_one, quadraticChar_primitiveRoot hα hodd, hI0] at h
      linarith
    rw [hval]
    exact ⟨by decide, by decide⟩
  have hnot_mem : ∀ β : F, β ≠ 0 → β ∉ Submonoid.powers (α ^ 3) →
      jacobsthalI 3 β ≡ 0 [ZMOD 4] := by
    intro β hβ0 hnot
    obtain ⟨n, _, rfl⟩ := primitiveRoot_exists_pow_eq hα hβ0
    have hndvd : ¬ 3 ∣ n := by
      rintro ⟨m, rfl⟩
      exact hnot ⟨m, by change (α ^ 3) ^ m = _; rw [← pow_mul]⟩
    have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · set m := (n + 2) / 3
      have hm : 3 * m = n + 2 := by omega
      have hrew : α ^ n = (α ^ m) ^ 3 * (α ^ 2)⁻¹ := by
        rw [← pow_mul, mul_comm m 3, hm, pow_add, mul_inv_cancel_right₀ (pow_ne_zero 2 hα0)]
      rw [hrew, jacobsthalI_mul_pow_of_odd hodd3 (pow_ne_zero m hα0)]
      have h0 := hI2.mul_left (quadraticChar F (α ^ m))
      simpa using h0
    · set m := (n + 1) / 3
      have hm : 3 * m = n + 1 := by omega
      have hrew : α ^ n = (α ^ m) ^ 3 * (α ^ 1)⁻¹ := by
        rw [← pow_mul, mul_comm m 3, hm, pow_add, mul_inv_cancel_right₀ (pow_ne_zero 1 hα0)]
      rw [hrew, jacobsthalI_mul_pow_of_odd hodd3 (pow_ne_zero m hα0)]
      have h0 := hI1.mul_left (quadraticChar F (α ^ m))
      simpa using h0
  have hkp : kpCor4Condition α 3 := by
    rw [kpCor4Condition_iff]
    left
    obtain ⟨β, hβmem, _, hβne⟩ := hwit
    exact ⟨β, hβmem, hβne⟩
  have hnot_neg : ¬ negLemma2Condition α 3 := by
    rw [negLemma2Condition_iff]
    rintro (h0 | ⟨t, ht1, ht2, hnt⟩)
    · exact h0 (by rw [hI0]; rfl)
    · interval_cases t
      · exact hnt hI1
      · exact hnt hI2
  exact ⟨hI0, hmem_powers, hwit, hnot_mem, hkp, hnot_neg⟩

/-- Field-isomorphism invariance of `jacobsthalI`, `slceSeq`, `slcePoly`, and `slceGcd`. -/
private lemma ringEquiv_invariance {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] (e : F₁ ≃+* F₂) :
    (∀ x : F₁, quadraticChar F₂ (e x) = quadraticChar F₁ x) ∧
    (∀ n a, jacobsthalI n (e a) = jacobsthalI n a) ∧
    (∀ α : F₁, slceGcd (e α) = slceGcd α) := by
  have hcard : Fintype.card F₂ = Fintype.card F₁ := Fintype.card_congr e.symm.toEquiv
  have hsq : ∀ x : F₁, IsSquare (e x) ↔ IsSquare x := by
    intro x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      rw [map_mul, e.apply_symm_apply, hy]
    · rintro ⟨y, hy⟩
      exact ⟨e y, by rw [hy, map_mul]⟩
  have hη : ∀ x : F₁, quadraticChar F₂ (e x) = quadraticChar F₁ x := by
    intro x
    by_cases hx : x = 0
    · subst hx; rw [map_zero, quadraticChar_zero, quadraticChar_zero]
    · have hex : e x ≠ 0 := fun h ↦ hx (e.injective (by rw [h, map_zero]))
      by_cases hsqx : IsSquare x
      · rw [(quadraticChar_one_iff_isSquare hex).mpr ((hsq x).mpr hsqx),
          (quadraticChar_one_iff_isSquare hx).mpr hsqx]
      · rw [quadraticChar_neg_one_iff_not_isSquare.mpr (fun h ↦ hsqx ((hsq x).mp h)),
          quadraticChar_neg_one_iff_not_isSquare.mpr hsqx]
  have hI : ∀ n a, jacobsthalI n (e a) = jacobsthalI n a := by
    intro n a
    rw [jacobsthalI_eq_sum, jacobsthalI_eq_sum]
    symm
    refine Finset.sum_bij (fun c _ ↦ e c) ?_ ?_ ?_ ?_
    · intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hc0 (e.injective (by rw [h, map_zero])), Finset.mem_univ _⟩
    · intro c₁ _ c₂ _ h; exact e.injective h
    · intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      refine ⟨e.symm y, Finset.mem_erase.mpr
        ⟨fun h ↦ hy0 (by rw [← e.apply_symm_apply y, h, map_zero]), Finset.mem_univ _⟩,
        e.apply_symm_apply y⟩
    · intro c _; rw [← map_pow, ← map_add, hη]
  have hgcd : ∀ α : F₁, slceGcd (e α) = slceGcd α := by
    intro α
    have hseq : slceSeq (e α) = slceSeq α := by
      funext i
      rw [slceSeq_apply, slceSeq_apply, ← map_pow, ← map_one e, ← map_add, hη]
    have hpoly : slcePoly (e α) = slcePoly α := by
      rw [slcePoly_eq_periodPoly, slcePoly_eq_periodPoly, hseq, hcard]
    rw [slceGcd_eq_gcd, slceGcd_eq_gcd, hcard, hpoly]
  exact ⟨hη, hI, hgcd⟩

/-- Helper: explicit finite-sum expansion of `slcePoly α`. -/
private lemma slcePoly_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    slcePoly α = ∑ i ∈ Finset.range (Fintype.card F - 1), C (slceSeq α i) * X ^ i := by
  ext n
  rw [slcePoly_eq_periodPoly, coeff_periodPoly, ← Polynomial.lcoeff_apply, map_sum]
  by_cases hn : n < Fintype.card F - 1
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
    · intro i _ hne
      simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [ite_eq_right hn]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : n ≠ i := fun h ↦ hn (h ▸ Finset.mem_range.mp hi)
    simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, hne]

/-- Primitive-element invariance of `slceGcd` for $q = 2^k \cdot 3 + 1$: replacing a primitive
element $\alpha$ by $\alpha^u$ with $\gcd(u, q - 1) = 1$ preserves `slceGcd`. -/
theorem slceGcd_pow_of_coprime_three_two_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {k u : ℕ} (hk : 1 ≤ k)
    (hq : Fintype.card F = 2 ^ k * 3 + 1) (hcop : Nat.Coprime u (Fintype.card F - 1)) :
    slceGcd (α ^ u) = slceGcd α := by
  set N : ℕ := Fintype.card F - 1
  have hN : N = 2 ^ k * 3 := by omega
  have hN2 : 1 < N := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hNpos : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨hN2⟩
  have hX1_irr : Irreducible (X + 1 : (ZMod 2)[X]) := irreducible_X_add_one_zmod2
  have hg3_irr : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := irreducible_X_sq_add_X_add_one_zmod2
  have hne_X1_g3 : (X + 1 : (ZMod 2)[X]) ≠ X ^ 2 + X + 1 := by
    intro h
    have he := congrArg (eval 1) h
    have h1 : eval 1 (X + 1 : (ZMod 2)[X]) = 0 := by
      simp only [eval_add, eval_X, eval_one]; decide
    have h2 : eval 1 (X ^ 2 + X + 1 : (ZMod 2)[X]) = 1 := by
      simp only [eval_add, eval_pow, eval_X, one_pow, eval_one]; decide
    rw [h1, h2] at he
    exact zero_ne_one he
  have hg3_eq : geomPoly 3 = X ^ 2 + X + 1 := by
    rw [geomPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hfac : (X ^ N + 1 : (ZMod 2)[X]) = (X + 1) ^ (2 ^ k) * (X ^ 2 + X + 1) ^ (2 ^ k) := by
    rw [hN, zmod2_X_pow_two_pow_mul_add_one, ← X_add_one_mul_geomPoly, hg3_eq, mul_pow]
  -- Core one-way divisibility transfer for any primitive root `β` and `w` coprime to `N`.
  have hdir : ∀ (β : F), IsPrimitiveRoot β N → ∀ w : ℕ, Nat.Coprime w N →
      ∀ (p : (ZMod 2)[X]), (p = X + 1 ∨ p = X ^ 2 + X + 1) →
      ∀ m ≤ 2 ^ k, p ^ m ∣ slceGcd (β ^ w) → p ^ m ∣ slceGcd β := by
    intro β hβ w hw p hp m hm hdvd_w
    have hp_dvd_XN : p ^ m ∣ (X ^ N + 1 : (ZMod 2)[X]) := by
      rw [hfac]
      rcases hp with rfl | rfl
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _
    have hp_comp : p ∣ p.comp (X ^ w) := by
      rcases hp with rfl | rfl
      · rw [add_comp, X_comp, one_comp]
        exact ⟨geomPoly w, (X_add_one_mul_geomPoly w).symm⟩
      · have hndvd3 : ¬ 3 ∣ w := by
          intro h3w
          have h3N : 3 ∣ N := ⟨2 ^ k, by omega⟩
          have h31 : 3 ∣ 1 := hw ▸ Nat.dvd_gcd h3w h3N
          omega
        have hcomp : (X ^ 2 + X + 1 : (ZMod 2)[X]).comp (X ^ w) = X ^ (2 * w) + X ^ w + 1 := by
          simp only [add_comp, pow_comp, X_comp, one_comp, ← pow_mul, mul_comm w 2]
        rw [hcomp]
        have h3dvd : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 3 + 1 := by
          rw [← hg3_eq]; exact ⟨X + 1, by rw [mul_comm, X_add_one_mul_geomPoly]⟩
        have hshift : ∀ a b : ℕ, (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ (3 * a + b) + X ^ b := by
          intro a b
          have h : (X ^ (3 * a + b) + X ^ b : (ZMod 2)[X]) = X ^ b * (X ^ (3 * a) + 1) := by
            rw [pow_add]; ring
          rw [h]
          exact dvd_mul_of_dvd_right (h3dvd.trans (X_pow_add_one_dvd_X_pow_mul_add_one 3 a)) _
        have hmod3 : w % 3 = 1 ∨ w % 3 = 2 := by omega
        set q3 := w / 3
        rcases hmod3 with hr1 | hr2
        · have hw_eq : w = 3 * q3 + 1 := by omega
          have h2w_eq : 2 * w = 3 * (2 * q3) + 2 := by omega
          have hsum : (X ^ (2 * w) + X ^ w + 1 : (ZMod 2)[X]) =
              (X ^ (3 * (2 * q3) + 2) + X ^ 2) + (X ^ (3 * q3 + 1) + X ^ 1) +
                (X ^ 2 + X + 1) := by
            rw [h2w_eq, hw_eq, pow_one]
            calc X ^ (3 * (2 * q3) + 2) + X ^ (3 * q3 + 1) + 1
                = (X ^ (3 * (2 * q3) + 2) + X ^ (3 * q3 + 1) + 1) +
                    ((X ^ 2 + X ^ 2) + (X + X)) := by
                  rw [zmod2_poly_add_self, zmod2_poly_add_self, add_zero, add_zero]
              _ = (X ^ (3 * (2 * q3) + 2) + X ^ 2) + (X ^ (3 * q3 + 1) + X) +
                    (X ^ 2 + X + 1) := by ring
          rw [hsum]
          exact dvd_add (dvd_add (hshift (2 * q3) 2) (hshift q3 1)) (dvd_refl _)
        · have hw_eq : w = 3 * q3 + 2 := by omega
          have h2w_eq : 2 * w = 3 * (2 * q3 + 1) + 1 := by omega
          have hsum : (X ^ (2 * w) + X ^ w + 1 : (ZMod 2)[X]) =
              (X ^ (3 * (2 * q3 + 1) + 1) + X ^ 1) + (X ^ (3 * q3 + 2) + X ^ 2) +
                (X ^ 2 + X + 1) := by
            rw [h2w_eq, hw_eq, pow_one]
            calc X ^ (3 * (2 * q3 + 1) + 1) + X ^ (3 * q3 + 2) + 1
                = (X ^ (3 * (2 * q3 + 1) + 1) + X ^ (3 * q3 + 2) + 1) +
                    ((X ^ 2 + X ^ 2) + (X + X)) := by
                  rw [zmod2_poly_add_self, zmod2_poly_add_self, add_zero, add_zero]
              _ = (X ^ (3 * (2 * q3 + 1) + 1) + X) + (X ^ (3 * q3 + 2) + X ^ 2) +
                    (X ^ 2 + X + 1) := by ring
          rw [hsum]
          exact dvd_add (dvd_add (hshift (2 * q3 + 1) 1) (hshift q3 2)) (dvd_refl _)
    have hcong : (X ^ N + 1 : (ZMod 2)[X]) ∣ (slcePoly (β ^ w)).comp (X ^ w) + slcePoly β := by
      have hQ_comp : (slcePoly (β ^ w)).comp (X ^ w) =
          ∑ i ∈ Finset.range N, C (slceSeq β ((w * i) % N)) * X ^ (w * i) := by
        rw [slcePoly_eq_sum]
        simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        rw [slceSeq_apply, slceSeq_apply, ← pow_mul]
        have hpow_mod : β ^ (w * i) = β ^ ((w * i) % N) := by
          conv_lhs => rw [← Nat.div_add_mod (w * i) N]
          rw [pow_add, pow_mul, hβ.pow_eq_one, one_pow, one_mul]
        rw [hpow_mod]
      have hP_bij : slcePoly β =
          ∑ i ∈ Finset.range N, C (slceSeq β ((w * i) % N)) * X ^ ((w * i) % N) := by
        rw [slcePoly_eq_sum]
        symm
        let wZ : (ZMod N)ˣ := ZMod.unitOfCoprime w hw
        set v : ℕ := (wZ⁻¹ : (ZMod N)ˣ).val.val
        have hvw : (v * w) % N = 1 := by
          have h1 : ((v * w : ℕ) : ZMod N) = 1 := by
            push_cast
            have hv : (v : ZMod N) = (wZ⁻¹ : (ZMod N)ˣ).val := ZMod.natCast_zmod_val _
            have hw' : (w : ZMod N) = wZ.val := by simp [wZ]
            rw [hv, hw', ← Units.val_mul, inv_mul_cancel, Units.val_one]
          have h2 := congrArg ZMod.val h1
          rwa [ZMod.val_natCast, ZMod.val_one] at h2
        have hwv : (w * v) % N = 1 := by rwa [mul_comm]
        refine Finset.sum_bij (fun i _ ↦ (w * i) % N) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hNpos)
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_range] at hi₁ hi₂
          have h1 : (v * ((w * i₁) % N)) % N = i₁ := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc,
              Nat.mul_mod (v * w), hvw, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi₁]
          have h2 : (v * ((w * i₂) % N)) % N = i₂ := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc,
              Nat.mul_mod (v * w), hvw, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi₂]
          rw [← h1, ← h2, heq]
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨(v * j) % N, Finset.mem_range.mpr (Nat.mod_lt _ hNpos), ?_⟩
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc,
            Nat.mul_mod (w * v), hwv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hj]
        · intro _ _; rfl
      rw [hQ_comp, hP_bij, ← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun i _ ↦ ?_
      have hX : (X ^ (w * i) : (ZMod 2)[X]) = X ^ ((w * i) % N) * X ^ (N * ((w * i) / N)) := by
        rw [← pow_add, add_comm, Nat.div_add_mod]
      have hterm : C (slceSeq β ((w * i) % N)) * X ^ (w * i) +
          C (slceSeq β ((w * i) % N)) * X ^ ((w * i) % N) =
          C (slceSeq β ((w * i) % N)) * X ^ ((w * i) % N) * (X ^ (N * ((w * i) / N)) + 1) := by
        rw [hX]; ring
      rw [hterm]
      exact dvd_mul_of_dvd_right (X_pow_add_one_dvd_X_pow_mul_add_one N _) _
    have hpm_dvd_Q : p ^ m ∣ slcePoly (β ^ w) := by
      rw [slceGcd_eq_gcd] at hdvd_w
      exact hdvd_w.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hpm_dvd_Qcomp : p ^ m ∣ (slcePoly (β ^ w)).comp (X ^ w) := by
      obtain ⟨r, hr⟩ := hpm_dvd_Q
      have hcomp_eq : (slcePoly (β ^ w)).comp (X ^ w) = (p.comp (X ^ w)) ^ m * r.comp (X ^ w) := by
        rw [hr, mul_comp, pow_comp]
      rw [hcomp_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_comp m) _
    have hpm_dvd_P : p ^ m ∣ slcePoly β := by
      have hsum := dvd_add (hp_dvd_XN.trans hcong) hpm_dvd_Qcomp
      rwa [add_comm ((slcePoly (β ^ w)).comp (X ^ w)), add_assoc, zmod2_poly_add_self,
        add_zero] at hsum
    rw [slceGcd_eq_gcd]
    exact EuclideanDomain.dvd_gcd hp_dvd_XN hpm_dvd_P
  -- Construct inverse exponent `v` with `(α ^ u) ^ v = α`.
  let uZ : (ZMod N)ˣ := ZMod.unitOfCoprime u hcop
  set v : ℕ := (uZ⁻¹ : (ZMod N)ˣ).val.val
  have hvu : (v * u) % N = 1 := by
    have h1 : ((v * u : ℕ) : ZMod N) = 1 := by
      push_cast
      have hv : (v : ZMod N) = (uZ⁻¹ : (ZMod N)ˣ).val := ZMod.natCast_zmod_val _
      have hu' : (u : ZMod N) = uZ.val := by simp [uZ]
      rw [hv, hu', ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one] at h2
  have hv_cop : Nat.Coprime v N := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_)
    have hd1 : Nat.gcd v N ∣ v * u := dvd_mul_of_dvd_left (Nat.gcd_dvd_left v N) u
    have hd2 : Nat.gcd v N ∣ N := Nat.gcd_dvd_right v N
    have hd3 : Nat.gcd v N ∣ (v * u) % N := (Nat.dvd_mod_iff hd2).mpr hd1
    rwa [hvu] at hd3
  have huv_pow : (α ^ u) ^ v = α := by
    rw [← pow_mul, mul_comm u v]
    conv_lhs => rw [← Nat.div_add_mod (v * u) N, hvu]
    rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul, pow_one]
  have hαu : IsPrimitiveRoot (α ^ u) N := hα.pow_of_coprime u hcop
  have hdvd1 : slceGcd (α ^ u) ∣ (X + 1 : (ZMod 2)[X]) ^ (2 ^ k) * (X ^ 2 + X + 1) ^ (2 ^ k) := by
    rw [← hfac, slceGcd_eq_gcd]; exact EuclideanDomain.gcd_dvd_left _ _
  have hdvd2 : slceGcd α ∣ (X + 1 : (ZMod 2)[X]) ^ (2 ^ k) * (X ^ 2 + X + 1) ^ (2 ^ k) := by
    rw [← hfac, slceGcd_eq_gcd]; exact EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨i₁, j₁, hi₁, hj₁, hgcd₁⟩ := zmod2_dvd_mul_pow_irreducible hX1_irr hg3_irr hne_X1_g3 hdvd1
  obtain ⟨i₂, j₂, hi₂, hj₂, hgcd₂⟩ := zmod2_dvd_mul_pow_irreducible hX1_irr hg3_irr hne_X1_g3 hdvd2
  have hcop_X1_g3 : IsCoprime (X + 1 : (ZMod 2)[X]) (X ^ 2 + X + 1) := by
    rw [← hg3_eq]; exact isCoprime_X_add_one_geomPoly_of_odd ⟨1, rfl⟩
  have hexp_le : ∀ {p q : (ZMod 2)[X]}, Irreducible p → IsCoprime p q →
      ∀ {a b c : ℕ}, p ^ a ∣ p ^ b * q ^ c → a ≤ b := by
    intro p q hp hcop_pq a b c hdvd
    have hd1 : p ^ a ∣ p ^ b := hcop_pq.pow.dvd_of_dvd_mul_right hdvd
    by_contra hlt
    have hsucc : p ^ (b + 1) ∣ p ^ b := (pow_dvd_pow p (by omega)).trans hd1
    have hmul : p ^ b * p ∣ p ^ b * 1 := by simpa [pow_succ] using hsucc
    have h1 : p ∣ 1 := (mul_dvd_mul_iff_left (pow_ne_zero b hp.ne_zero)).mp hmul
    exact hp.not_isUnit (isUnit_of_dvd_one h1)
  have hi_le : i₁ ≤ i₂ := by
    have h1 : (X + 1 : (ZMod 2)[X]) ^ i₁ ∣ slceGcd (α ^ u) := by
      rw [hgcd₁]; exact dvd_mul_right _ _
    have h2 := hdir α hα u hcop (X + 1) (Or.inl rfl) i₁ hi₁ h1
    rw [hgcd₂] at h2
    exact hexp_le hX1_irr hcop_X1_g3 h2
  have hi_ge : i₂ ≤ i₁ := by
    have h1 : (X + 1 : (ZMod 2)[X]) ^ i₂ ∣ slceGcd ((α ^ u) ^ v) := by
      rw [huv_pow, hgcd₂]; exact dvd_mul_right _ _
    have h2 := hdir (α ^ u) hαu v hv_cop (X + 1) (Or.inl rfl) i₂ hi₂ h1
    rw [hgcd₁] at h2
    exact hexp_le hX1_irr hcop_X1_g3 h2
  have hj_le : j₁ ≤ j₂ := by
    have h1 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ j₁ ∣ slceGcd (α ^ u) := by
      rw [hgcd₁]; exact dvd_mul_left _ _
    have h2 := hdir α hα u hcop (X ^ 2 + X + 1) (Or.inr rfl) j₁ hj₁ h1
    rw [hgcd₂, mul_comm] at h2
    exact hexp_le hg3_irr hcop_X1_g3.symm h2
  have hj_ge : j₂ ≤ j₁ := by
    have h1 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ j₂ ∣ slceGcd ((α ^ u) ^ v) := by
      rw [huv_pow, hgcd₂]; exact dvd_mul_left _ _
    have h2 := hdir (α ^ u) hαu v hv_cop (X ^ 2 + X + 1) (Or.inr rfl) j₂ hj₂ h1
    rw [hgcd₁, mul_comm] at h2
    exact hexp_le hg3_irr hcop_X1_g3.symm h2
  rw [hgcd₁, hgcd₂, le_antisymm hi_le hi_ge, le_antisymm hj_le hj_ge]

end CubicJacobsthalAndInvariance

/-! ### 2. Concrete model of $\mathbb{F}_{49}$ and Counterexample 1 (`main.tex:353-365`) -/

section Counterexample1

/-- Concrete finite field $\mathbb{F}_{49} \cong \mathbb{F}_7[t]/(t^2 - 3)$ used internally to
verify Counterexample 1 and lift it to arbitrary finite fields of cardinality $49$. -/
@[ext]
private structure F49 where
  a : ZMod 7
  b : ZMod 7
deriving DecidableEq

private def F49.zero : F49 := ⟨0, 0⟩
private def F49.one : F49 := ⟨1, 0⟩
private def F49.add (x y : F49) : F49 := ⟨x.a + y.a, x.b + y.b⟩
private def F49.neg (x : F49) : F49 := ⟨-x.a, -x.b⟩
private def F49.mul (x y : F49) : F49 :=
  ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩

private instance instZeroF49 : Zero F49 := ⟨F49.zero⟩
private instance instOneF49 : One F49 := ⟨F49.one⟩
private instance instAddF49 : Add F49 := ⟨F49.add⟩
private instance instNegF49 : Neg F49 := ⟨F49.neg⟩
private instance instMulF49 : Mul F49 := ⟨F49.mul⟩

private lemma f49_zero_a : (0 : F49).a = 0 := rfl
private lemma f49_zero_b : (0 : F49).b = 0 := rfl
private lemma f49_one_a : (1 : F49).a = 1 := rfl
private lemma f49_one_b : (1 : F49).b = 0 := rfl
private lemma f49_add_a (x y : F49) : (x + y).a = x.a + y.a := rfl
private lemma f49_add_b (x y : F49) : (x + y).b = x.b + y.b := rfl
private lemma f49_mul_a (x y : F49) : (x * y).a = x.a * y.a + 3 * x.b * y.b := rfl
private lemma f49_mul_b (x y : F49) : (x * y).b = x.a * y.b + x.b * y.a := rfl

private instance instFintypeF49 : Fintype F49 :=
  Fintype.ofEquiv (ZMod 7 × ZMod 7)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.a, x.b), fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_F49 : Fintype.card F49 = 49 := by
  rw [Fintype.card_congr
    (⟨fun x ↦ (x.a, x.b), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : F49 ≃ ZMod 7 × ZMod 7),
    Fintype.card_prod, ZMod.card 7]

private instance instCommRingF49 : CommRing F49 where
  zero := F49.zero
  one := F49.one
  add := F49.add
  neg := F49.neg
  mul := F49.mul
  sub x y := F49.add x (F49.neg y)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨(n : ZMod 7), 0⟩
  intCast n := ⟨(n : ZMod 7), 0⟩
  add_assoc a b c := by ext <;> simp only [f49_add_a, f49_add_b] <;> ring
  zero_add a := by ext <;> simp only [f49_add_a, f49_add_b, f49_zero_a, f49_zero_b] <;> ring
  add_zero a := by ext <;> simp only [f49_add_a, f49_add_b, f49_zero_a, f49_zero_b] <;> ring
  add_comm a b := by ext <;> simp only [f49_add_a, f49_add_b] <;> ring
  neg_add_cancel a := by
    ext
    · change -a.a + a.a = 0; ring
    · change -a.b + a.b = 0; ring
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by ext <;> simp only [f49_mul_a, f49_mul_b] <;> ring
  one_mul a := by ext <;> simp only [f49_mul_a, f49_mul_b, f49_one_a, f49_one_b] <;> ring
  mul_one a := by ext <;> simp only [f49_mul_a, f49_mul_b, f49_one_a, f49_one_b] <;> ring
  left_distrib a b c := by
    ext <;> simp only [f49_add_a, f49_add_b, f49_mul_a, f49_mul_b] <;> ring
  right_distrib a b c := by
    ext <;> simp only [f49_add_a, f49_add_b, f49_mul_a, f49_mul_b] <;> ring
  zero_mul a := by ext <;> simp only [f49_mul_a, f49_mul_b, f49_zero_a, f49_zero_b] <;> ring
  mul_zero a := by ext <;> simp only [f49_mul_a, f49_mul_b, f49_zero_a, f49_zero_b] <;> ring
  mul_comm a b := by ext <;> simp only [f49_mul_a, f49_mul_b] <;> ring
  natCast_zero := by ext <;> rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ZMod 7) = (n : ZMod 7) + 1; push_cast; rfl
    · change (0 : ZMod 7) = 0 + 0; simp
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by
    ext
    · change ((Int.negSucc n : ℤ) : ZMod 7) = -((n + 1 : ℕ) : ZMod 7)
      rw [Int.negSucc_eq]; push_cast; rfl
    · change (0 : ZMod 7) = -0; simp

private lemma f49_exists_inv : ∀ x : F49, x ≠ 0 → ∃ y : F49, F49.mul x y = 1 := by
  decide

private noncomputable instance instFieldF49 : Field F49 := by
  have : Nontrivial F49 := ⟨⟨0, 1, by decide⟩⟩
  refine Field.ofIsUnitOrEqZero fun x ↦ ?_
  by_cases hx : x = 0
  · exact Or.inr hx
  · left
    obtain ⟨y, hy⟩ := f49_exists_inv x hx
    exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

/-- Structurally recursive binary exponentiation on `F49` for fast kernel `decide` checks. -/
private def f49PowAux : ℕ → F49 → ℕ → F49
  | 0, _, _ => F49.one
  | fuel + 1, x, n =>
    if n = 0 then F49.one
    else
      let half := f49PowAux fuel x (n / 2)
      let sq := F49.mul half half
      if n % 2 = 0 then sq else F49.mul sq x

private lemma f49PowAux_eq :
    ∀ (fuel : ℕ) (x : F49) (n : ℕ), n < 2 ^ fuel → x ^ n = f49PowAux fuel x n := by
  intro fuel
  induction fuel with
  | zero =>
    intro x n hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | succ fuel ih =>
    intro x n hn
    unfold f49PowAux
    by_cases h0 : n = 0
    · subst h0; simp; rfl
    · rw [ite_eq_right h0]
      have hlt : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hhalf := ih x (n / 2) hlt
      by_cases he : n % 2 = 0
      · rw [ite_eq_left he]
        have hdiv : n = n / 2 + n / 2 := by omega
        conv_lhs => rw [hdiv, pow_add, hhalf]
        rfl
      · rw [ite_eq_right he]
        have hdiv : n = (n / 2 + n / 2) + 1 := by omega
        conv_lhs => rw [hdiv, pow_succ, pow_add, hhalf]
        rfl

private def f49Pow (x : F49) (n : ℕ) : F49 := f49PowAux 7 x n

private lemma f49_pow_eq (x : F49) {n : ℕ} (hn : n < 128) : x ^ n = f49Pow x n :=
  f49PowAux_eq 7 x n (by simpa using hn)

private def α49 : F49 := ⟨1, 1⟩

private lemma f49_char_ne_two : ringChar F49 ≠ 2 := by
  have hodd : Odd (Fintype.card F49) := ⟨24, by rw [card_F49]; norm_num⟩
  exact ringChar_ne_two_of_odd_card hodd

private lemma f49_quadChar_neg_one_iff (x : F49) :
    quadraticChar F49 x = -1 ↔ f49Pow x 24 = ⟨6, 0⟩ := by
  have hpow := quadraticChar_eq_pow_of_char_ne_two' f49_char_ne_two x
  rw [card_F49, show 49 / 2 = 24 by rfl, f49_pow_eq x (by omega)] at hpow
  have hm1 : (-1 : F49) = ⟨6, 0⟩ := by decide
  have h1ne : (1 : F49) ≠ ⟨6, 0⟩ := by decide
  constructor
  · intro h; rw [← hpow, h, Int.cast_neg, Int.cast_one, hm1]
  · intro h
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at h
      exact (by decide : f49Pow 0 24 ≠ ⟨6, 0⟩) h
    rcases quadraticChar_dichotomy hx0 with h1 | hneg1
    · exfalso; rw [h1, Int.cast_one] at hpow; exact h1ne (hpow.trans h)
    · exact hneg1

private lemma isPrimitiveRoot_α49 : IsPrimitiveRoot α49 (Fintype.card F49 - 1) := by
  rw [card_F49, show 49 - 1 = 48 by rfl, IsPrimitiveRoot.iff_def]
  refine ⟨by rw [f49_pow_eq α49 (by omega)]; decide, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hd : Nat.gcd l 48 ∣ 48 := Nat.gcd_dvd_right l 48
  have hd_lt : Nat.gcd l 48 < 48 := by
    have hle : Nat.gcd l 48 ≤ 48 := Nat.le_of_dvd (by omega) hd
    have hne : Nat.gcd l 48 ≠ 48 := fun heq ↦ hndvd (heq ▸ Nat.gcd_dvd_left l 48)
    omega
  have hpow_gcd : α49 ^ Nat.gcd l 48 = 1 := by
    have hne0 : α49 ≠ 0 := by decide
    let u : F49ˣ := Units.mk0 α49 hne0
    have h1 : u ^ l = 1 := Units.ext (by simpa [u] using hl)
    have h2 : u ^ 48 = 1 := Units.ext (by
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0,
        f49_pow_eq α49 (n := 48) (by omega)]
      decide)
    have hord : orderOf u ∣ Nat.gcd l 48 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    exact congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hord)
  have h24_or_16 : Nat.gcd l 48 ∣ 24 ∨ Nat.gcd l 48 ∣ 16 := by
    obtain ⟨q, hq⟩ := hd
    have hgpos : 0 < Nat.gcd l 48 := Nat.gcd_pos_of_pos_right l (by omega)
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl <;> omega
    have h23 : 2 ∣ q ∨ 3 ∣ q := by
      have hqle : q ≤ 48 := Nat.le_of_dvd (by omega) ⟨Nat.gcd l 48, by rw [mul_comm, ← hq]⟩
      interval_cases q <;> omega
    rcases h23 with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; exact ⟨r, by linarith⟩
    · right; exact ⟨r, by linarith⟩
  rcases h24_or_16 with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h24 : f49Pow α49 24 = 1 := by
      rw [← f49_pow_eq α49 (by omega), hr, pow_mul, hpow_gcd, one_pow]
    exact absurd h24 (by decide)
  · have h16 : f49Pow α49 16 = 1 := by
      rw [← f49_pow_eq α49 (by omega), hr, pow_mul, hpow_gcd, one_pow]
    exact absurd h16 (by decide)

private lemma f49_coset3_counts :
    cosetNegCount α49 3 16 0 = 8 ∧
    cosetNegCount α49 3 16 1 = 6 ∧
    cosetNegCount α49 3 16 2 = 10 := by
  have hrew : ∀ j < 3, cosetNegCount α49 3 16 j =
      ((Finset.range 16).filter
        (fun k ↦ f49Pow (F49.add (f49Pow α49 (j + k * 3)) F49.one) 24 = ⟨6, 0⟩)).card := by
    intro j hj
    rw [cosetNegCount_eq_card]
    have hfil : ((Finset.range 16).filter (fun k ↦ slceSeq α49 (j + k * 3) = 1)) =
        ((Finset.range 16).filter
          (fun k ↦ f49Pow (F49.add (f49Pow α49 (j + k * 3)) F49.one) 24 = ⟨6, 0⟩)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, slceSeq_eq_one_iff]
      refine and_congr_right fun hk ↦ ?_
      rw [f49_pow_eq α49 (by omega)]
      exact f49_quadChar_neg_one_iff _
    rw [hfil]
  rw [hrew 0 (by omega), hrew 1 (by omega), hrew 2 (by omega)]
  exact ⟨by decide, by decide, by decide⟩

private lemma f49_coset8_mod2 :
    ∀ t < 8, (cosetNegCount α49 8 6 t : ZMod 2) = if t % 2 = 1 then 1 else 0 := by
  have hrew : ∀ t < 8, cosetNegCount α49 8 6 t =
      ((Finset.range 6).filter
        (fun k ↦ f49Pow (F49.add (f49Pow α49 (t + k * 8)) F49.one) 24 = ⟨6, 0⟩)).card := by
    intro t ht
    rw [cosetNegCount_eq_card]
    have hfil : ((Finset.range 6).filter (fun k ↦ slceSeq α49 (t + k * 8) = 1)) =
        ((Finset.range 6).filter
          (fun k ↦ f49Pow (F49.add (f49Pow α49 (t + k * 8)) F49.one) 24 = ⟨6, 0⟩)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, slceSeq_eq_one_iff]
      refine and_congr_right fun hk ↦ ?_
      rw [f49_pow_eq α49 (by omega)]
      exact f49_quadChar_neg_one_iff _
    rw [hfil]
  intro t ht
  rw [hrew t ht]
  interval_cases t <;> decide

private lemma f49_coset12_mod2 :
    ∀ t < 12, (cosetNegCount α49 12 4 t : ZMod 2) =
      if t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 then 1 else 0 := by
  have hrew : ∀ t < 12, cosetNegCount α49 12 4 t =
      ((Finset.range 4).filter
        (fun k ↦ f49Pow (F49.add (f49Pow α49 (t + k * 12)) F49.one) 24 = ⟨6, 0⟩)).card := by
    intro t ht
    rw [cosetNegCount_eq_card]
    have hfil : ((Finset.range 4).filter (fun k ↦ slceSeq α49 (t + k * 12) = 1)) =
        ((Finset.range 4).filter
          (fun k ↦ f49Pow (F49.add (f49Pow α49 (t + k * 12)) F49.one) 24 = ⟨6, 0⟩)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, slceSeq_eq_one_iff]
      refine and_congr_right fun hk ↦ ?_
      rw [f49_pow_eq α49 (by omega)]
      exact f49_quadChar_neg_one_iff _
    rw [hfil]
  intro t ht
  rw [hrew t ht]
  interval_cases t <;> decide

/-- Direct ring isomorphism `F49 ≃+* F` for any finite field `F` of cardinality 49. -/
private noncomputable def ringEquivF49 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 49) : F49 ≃+* F := by
  classical
  have hchar7 : CharP F 7 := by
    obtain ⟨p, hcp, m, hp, hpm⟩ := FiniteField.card' (K := F)
    rw [hcard] at hpm
    have hp7 : p = 7 := by
      have hdvd : p ∣ 49 := by rw [hpm]; exact dvd_pow_self p (by have := m.pos; omega)
      have h49 : (49 : ℕ) = 7 ^ 2 := by norm_num
      rw [h49] at hdvd
      have h7 : p ∣ 7 := hp.dvd_of_dvd_pow hdvd
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
    subst hp7
    exact hcp
  have hodd : Odd (Fintype.card F) := ⟨24, by rw [hcard]; norm_num⟩
  have h3ne0 : (3 : F) ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ 3 := (CharP.cast_eq_zero_iff F 7 3).mp h0
    omega
  have h3pow6 : (3 : F) ^ 6 = 1 := by
    have h729 : ((729 : ℕ) : F) = (1 : F) := by
      have h : (729 : ℕ) = 7 * 104 + 1 := by norm_num
      rw [h, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 7, zero_mul, zero_add, Nat.cast_one]
    have h3 : (3 : F) ^ 6 = ((729 : ℕ) : F) := by norm_num
    rw [h3, h729]
  have h3sq : IsSquare (3 : F) := by
    rw [← quadraticChar_one_iff_isSquare h3ne0]
    have hpow := quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne_two_of_odd_card hodd) (3 : F)
    rw [hcard] at hpow
    have h24 : (3 : F) ^ 24 = 1 := by
      calc (3 : F) ^ 24 = ((3 : F) ^ 6) ^ 4 := by ring
        _ = 1 ^ 4 := by rw [h3pow6]
        _ = 1 := one_pow 4
    rw [h24] at hpow
    rcases quadraticChar_dichotomy h3ne0 with h1 | hm1
    · exact h1
    · exfalso
      rw [hm1, Int.cast_neg, Int.cast_one] at hpow
      have h2 : ((2 : ℕ) : F) = 0 := by
        have : (1 : F) + 1 = 0 := by linear_combination -hpow
        simpa [one_add_one_eq_two] using this
      have hdvd : 7 ∣ 2 := (CharP.cast_eq_zero_iff F 7 2).mp h2
      omega
  let s : F := h3sq.choose
  have hs : s * s = 3 := h3sq.choose_spec.symm
  let φ : ZMod 7 →+* F := ZMod.castHom (dvd_refl 7) F
  let f : F49 →+* F :=
    { toFun := fun x ↦ φ x.a + φ x.b * s
      map_one' := by change φ 1 + φ 0 * s = 1; simp
      map_zero' := by change φ 0 + φ 0 * s = 0; simp
      map_add' := fun x y ↦ by
        change φ (x.a + y.a) + φ (x.b + y.b) * s = (φ x.a + φ x.b * s) + (φ y.a + φ y.b * s)
        rw [map_add, map_add]; ring
      map_mul' := fun x y ↦ by
        change φ (x.a * y.a + 3 * x.b * y.b) + φ (x.a * y.b + x.b * y.a) * s =
          (φ x.a + φ x.b * s) * (φ y.a + φ y.b * s)
        simp only [map_add, map_mul, map_ofNat]
        calc φ x.a * φ y.a + 3 * φ x.b * φ y.b + (φ x.a * φ y.b + φ x.b * φ y.a) * s
            = φ x.a * φ y.a + (s * s) * φ x.b * φ y.b + (φ x.a * φ y.b + φ x.b * φ y.a) * s := by
              rw [hs]
          _ = (φ x.a + φ x.b * s) * (φ y.a + φ y.b * s) := by ring }
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [card_F49, hcard]⟩
  exact RingEquiv.ofBijective f hbij

/-- Concrete data for Counterexample 1 on `(F49, α49)`. -/
private lemma f49_concrete_data :
    jacobsthalI 3 (1 : F49) = -3 ∧
    jacobsthalI 3 ((α49 ^ 1)⁻¹) ≡ 0 [ZMOD 4] ∧
    jacobsthalI 3 ((α49 ^ 2)⁻¹) ≡ 0 [ZMOD 4] ∧
    slceGcd α49 = (X + 1 : (ZMod 2)[X]) ^ 6 * (X ^ 2 + X + 1) ^ 2 := by
  have hq3 : Fintype.card F49 = 3 * 16 + 1 := by rw [card_F49]
  obtain ⟨hc0, hc1, hc2⟩ := f49_coset3_counts
  have hI0 : jacobsthalI 3 (1 : F49) = -3 := by
    have h := jacobsthalI_inv_pow_eq isPrimitiveRoot_α49 hq3 ⟨1, rfl⟩ ⟨8, rfl⟩ (t := 0) (by omega)
    simp only [pow_zero, inv_one, mul_one, ↓reduceIte, hc0] at h
    norm_num at h; exact h
  have hI1 : jacobsthalI 3 ((α49 ^ 1)⁻¹) ≡ 0 [ZMOD 4] := by
    have h := jacobsthalI_inv_pow_eq isPrimitiveRoot_α49 hq3 ⟨1, rfl⟩ ⟨8, rfl⟩ (t := 1) (by omega)
    simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero, hc1] at h
    rw [h]; decide
  have hI2 : jacobsthalI 3 ((α49 ^ 2)⁻¹) ≡ 0 [ZMOD 4] := by
    have h := jacobsthalI_inv_pow_eq isPrimitiveRoot_α49 hq3 ⟨1, rfl⟩ ⟨8, rfl⟩ (t := 2) (by omega)
    simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero, hc2] at h
    rw [h]; decide
  have hfold8 : foldedPoly α49 8 6 = X * (X + 1) ^ 6 := by
    have hrhs : (X * (X + 1) ^ 6 : (ZMod 2)[X]) = X + X ^ 3 + X ^ 5 + X ^ 7 := by
      have h4 : (X + 1 : (ZMod 2)[X]) ^ 4 = X ^ 4 + 1 := by
        simpa using zmod2_poly_add_pow_two_pow (X : (ZMod 2)[X]) 1 2
      have h2 : (X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 2 + 1 := by
        simpa using zmod2_poly_add_pow_two_pow (X : (ZMod 2)[X]) 1 1
      calc X * (X + 1) ^ 6 = X * ((X + 1) ^ 4 * (X + 1) ^ 2) := by ring
        _ = X * ((X ^ 4 + 1) * (X ^ 2 + 1)) := by rw [h4, h2]
        _ = X + X ^ 3 + X ^ 5 + X ^ 7 := by ring
    rw [hrhs]
    ext t
    rw [coeff_foldedPoly]
    by_cases ht : t < 8
    · rw [ite_eq_left ht, sum_slceSeq_eq_cosetNegCount, f49_coset8_mod2 t ht]
      simp only [coeff_add, coeff_X, coeff_X_pow]
      interval_cases t <;> decide
    · rw [ite_eq_right ht]
      simp only [coeff_add, coeff_X, coeff_X_pow]
      have h1 : 1 ≠ t := by omega
      have h3 : t ≠ 3 := by omega
      have h5 : t ≠ 5 := by omega
      have h7 : t ≠ 7 := by omega
      rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h5, ite_eq_right h7]
      simp
  have hfold12 : foldedPoly α49 12 4 = X * (X + 1) ^ 6 * (X ^ 2 + X + 1) ^ 2 := by
    have hrhs : (X * (X + 1) ^ 6 * (X ^ 2 + X + 1) ^ 2 : (ZMod 2)[X]) =
        X + X ^ 5 + X ^ 7 + X ^ 11 := by
      have h4 : (X + 1 : (ZMod 2)[X]) ^ 4 = X ^ 4 + 1 := by
        simpa using zmod2_poly_add_pow_two_pow (X : (ZMod 2)[X]) 1 2
      have hg3 : (X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) = X ^ 3 + 1 := by
        have := X_add_one_mul_geomPoly 3
        rw [geomPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at this
        simpa [add_assoc, add_comm, add_left_comm] using this
      have h6 : ((X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1)) ^ 2 = X ^ 6 + 1 := by
        rw [hg3]
        have h := zmod2_poly_add_pow_two_pow (X ^ 3 : (ZMod 2)[X]) 1 1
        rw [pow_one, one_pow, ← pow_mul] at h
        exact h
      calc X * (X + 1) ^ 6 * (X ^ 2 + X + 1) ^ 2
          = X * (X + 1) ^ 4 * ((X + 1) * (X ^ 2 + X + 1)) ^ 2 := by ring
        _ = X * (X ^ 4 + 1) * (X ^ 6 + 1) := by rw [h4, h6]
        _ = X + X ^ 5 + X ^ 7 + X ^ 11 := by ring
    rw [hrhs]
    ext t
    rw [coeff_foldedPoly]
    by_cases ht : t < 12
    · rw [ite_eq_left ht, sum_slceSeq_eq_cosetNegCount, f49_coset12_mod2 t ht]
      simp only [coeff_add, coeff_X, coeff_X_pow]
      interval_cases t <;> decide
    · rw [ite_eq_right ht]
      simp only [coeff_add, coeff_X, coeff_X_pow]
      have h1 : 1 ≠ t := by omega
      have h5 : t ≠ 5 := by omega
      have h7 : t ≠ 7 := by omega
      have h11 : t ≠ 11 := by omega
      rw [ite_eq_right h1, ite_eq_right h5, ite_eq_right h7, ite_eq_right h11]
      simp
  have hX1_irr : Irreducible (X + 1 : (ZMod 2)[X]) := irreducible_X_add_one_zmod2
  have hg3_irr : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := irreducible_X_sq_add_X_add_one_zmod2
  have hg3_eq : geomPoly 3 = X ^ 2 + X + 1 := by
    rw [geomPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hne_X1_g3 : (X + 1 : (ZMod 2)[X]) ≠ X ^ 2 + X + 1 := by
    intro h; have he := congrArg (eval 1) h
    have h1 : eval 1 (X + 1 : (ZMod 2)[X]) = 0 := by
      simp only [eval_add, eval_X, eval_one]; decide
    have h2 : eval 1 (X ^ 2 + X + 1 : (ZMod 2)[X]) = 1 := by
      simp only [eval_add, eval_pow, eval_X, one_pow, eval_one]; decide
    rw [h1, h2] at he; exact zero_ne_one he
  have hfac48 : (X ^ (Fintype.card F49 - 1) + 1 : (ZMod 2)[X]) =
      (X + 1) ^ 16 * (X ^ 2 + X + 1) ^ 16 := by
    rw [card_F49, show 49 - 1 = 2 ^ 4 * 3 by rfl, zmod2_X_pow_two_pow_mul_add_one,
      ← X_add_one_mul_geomPoly, hg3_eq, mul_pow]
    norm_num
  have hdvd48 : slceGcd α49 ∣ (X + 1 : (ZMod 2)[X]) ^ 16 * (X ^ 2 + X + 1) ^ 16 := by
    rw [← hfac48, slceGcd_eq_gcd]; exact EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨i, j, _, _, hgcd_ij⟩ := zmod2_dvd_mul_pow_irreducible hX1_irr hg3_irr hne_X1_g3 hdvd48
  have hX8 : (X + 1 : (ZMod 2)[X]) ^ 8 = X ^ 8 + 1 := by
    simpa using zmod2_poly_add_pow_two_pow (X : (ZMod 2)[X]) 1 3
  have hX12 : (X ^ 12 + 1 : (ZMod 2)[X]) = (X + 1) ^ 4 * (X ^ 2 + X + 1) ^ 4 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by rfl, zmod2_X_pow_two_pow_mul_add_one,
      ← X_add_one_mul_geomPoly, hg3_eq, mul_pow]
    norm_num
  have hq8 : Fintype.card F49 = 8 * 6 + 1 := by rw [card_F49]
  have hq12 : Fintype.card F49 = 12 * 4 + 1 := by rw [card_F49]
  have hcop_X1_g3 : IsCoprime (X + 1 : (ZMod 2)[X]) (X ^ 2 + X + 1) := by
    rw [← hg3_eq]; exact isCoprime_X_add_one_geomPoly_of_odd ⟨1, rfl⟩
  have hdvd_i6 : (X + 1 : (ZMod 2)[X]) ^ 6 ∣ slceGcd α49 := by
    rw [slceGcd_eq_gcd]
    refine EuclideanDomain.dvd_gcd
      (by rw [hfac48]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) ?_
    rw [dvd_slcePoly_iff_dvd_foldedPoly α49 hq8 (by rw [← hX8]; exact pow_dvd_pow _ (by omega)),
      hfold8]
    exact dvd_mul_left _ _
  have hnot_i7 : ¬ (X + 1 : (ZMod 2)[X]) ^ 7 ∣ slceGcd α49 := by
    intro h7
    have h7S : (X + 1 : (ZMod 2)[X]) ^ 7 ∣ slcePoly α49 := by
      rw [slceGcd_eq_gcd] at h7; exact h7.trans (EuclideanDomain.gcd_dvd_right _ _)
    rw [dvd_slcePoly_iff_dvd_foldedPoly α49 hq8 (by rw [← hX8]; exact pow_dvd_pow _ (by omega)),
      hfold8] at h7S
    have hmul : (X + 1 : (ZMod 2)[X]) ^ 6 * (X + 1) ∣ (X + 1) ^ 6 * X := by
      simpa [pow_succ, mul_comm] using h7S
    have h1 : (X + 1 : (ZMod 2)[X]) ∣ X :=
      (mul_dvd_mul_iff_left (pow_ne_zero 6 hX1_irr.ne_zero)).mp hmul
    obtain ⟨q, hq⟩ := h1
    have he := congrArg (eval 1) hq
    have h11 : eval 1 (X + 1 : (ZMod 2)[X]) = 0 := by
      simp only [eval_add, eval_X, eval_one]; decide
    rw [eval_X, eval_mul, h11, zero_mul] at he
    exact one_ne_zero he
  have hdvd_j2 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 ∣ slceGcd α49 := by
    rw [slceGcd_eq_gcd]
    refine EuclideanDomain.dvd_gcd
      (by rw [hfac48]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) ?_
    rw [dvd_slcePoly_iff_dvd_foldedPoly α49 hq12
      (by rw [hX12]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _), hfold12]
    exact dvd_mul_left _ _
  have hnot_j3 : ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 3 ∣ slceGcd α49 := by
    intro h3
    have h3S : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 3 ∣ slcePoly α49 := by
      rw [slceGcd_eq_gcd] at h3; exact h3.trans (EuclideanDomain.gcd_dvd_right _ _)
    rw [dvd_slcePoly_iff_dvd_foldedPoly α49 hq12
      (by rw [hX12]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _), hfold12] at h3S
    have hmul : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 2 + X + 1) ∣
        (X ^ 2 + X + 1) ^ 2 * (X * (X + 1) ^ 6) := by
      simpa [pow_succ, mul_comm] using h3S
    have hg3_dvd : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X * (X + 1) ^ 6 :=
      (mul_dvd_mul_iff_left (pow_ne_zero 2 hg3_irr.ne_zero)).mp hmul
    have hcop6 : IsCoprime (X ^ 2 + X + 1 : (ZMod 2)[X]) ((X + 1) ^ 6) :=
      hcop_X1_g3.symm.pow_right
    have hg3_dvd_X : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X := hcop6.dvd_of_dvd_mul_right hg3_dvd
    have hdeg := natDegree_le_of_dvd hg3_dvd_X X_ne_zero
    have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
      rw [← hg3_eq]; exact natDegree_geomPoly (by omega)
    rw [hdeg2, natDegree_X] at hdeg
    omega
  have hi_eq : i = 6 := by
    have hge : 6 ≤ i := by
      rw [hgcd_ij] at hdvd_i6
      have hd1 : (X + 1 : (ZMod 2)[X]) ^ 6 ∣ (X + 1) ^ i :=
        hcop_X1_g3.pow.dvd_of_dvd_mul_right hdvd_i6
      by_contra hlt
      have hsucc : (X + 1 : (ZMod 2)[X]) ^ (i + 1) ∣ (X + 1) ^ i :=
        (pow_dvd_pow _ (by omega)).trans hd1
      have hmul : (X + 1 : (ZMod 2)[X]) ^ i * (X + 1) ∣ (X + 1) ^ i * 1 := by
        simpa [pow_succ] using hsucc
      exact hX1_irr.not_isUnit (isUnit_of_dvd_one
        ((mul_dvd_mul_iff_left (pow_ne_zero i hX1_irr.ne_zero)).mp hmul))
    have hle : i ≤ 6 := by
      by_contra hgt; apply hnot_i7; rw [hgcd_ij]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    omega
  have hj_eq : j = 2 := by
    have hge : 2 ≤ j := by
      rw [hgcd_ij, mul_comm] at hdvd_j2
      have hd1 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 ∣ (X ^ 2 + X + 1) ^ j :=
        hcop_X1_g3.symm.pow.dvd_of_dvd_mul_right hdvd_j2
      by_contra hlt
      have hsucc : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (j + 1) ∣ (X ^ 2 + X + 1) ^ j :=
        (pow_dvd_pow _ (by omega)).trans hd1
      have hmul : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ j * (X ^ 2 + X + 1) ∣
          (X ^ 2 + X + 1) ^ j * 1 := by
        simpa [pow_succ] using hsucc
      exact hg3_irr.not_isUnit (isUnit_of_dvd_one
        ((mul_dvd_mul_iff_left (pow_ne_zero j hg3_irr.ne_zero)).mp hmul))
    have hle : j ≤ 2 := by
      by_contra hgt; apply hnot_j3; rw [hgcd_ij]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    omega
  rw [hgcd_ij, hi_eq, hj_eq]
  exact ⟨hI0, hI1, hI2, rfl⟩

/-- **Counterexample 1** (`\label{example1}`, `main.tex:353-365`):
For *every* finite field $\mathbb{F}_{49}$ ($q = 2^4 \cdot 3 + 1 = 7^2$) and *every* primitive
element $\alpha \in \mathbb{F}_{49}$:
- $I_3(1) = -3$ (repairing the literal typo $I_3(1) = 0$ at `main.tex:358`, so
  $(I_3(1) + 3) \bmod 4 = 0$),
- $(I_3(\beta) + 3) \bmod 4 \in \{0, 2\}$ for all $\beta \in \langle \alpha^3 \rangle$ (with
  explicit witness $\beta = \alpha^3$ giving $2$),
- $I_3(\beta) \equiv 0 \pmod 4$ for all
  $\beta \in \mathbb{F}_{49}^* \setminus \langle \alpha^3 \rangle$,
- Kyureghyan–Pott's Corollary 4 condition holds while Lemma 2's condition also holds, and
- $\gcd(x^{48} + 1, S_{49}(x)) = (x + 1)^6 (x^2 + x + 1)^2 \neq (x + 1)^i$ for every $i \ge 1$. -/
theorem counterexample1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (hcard : Fintype.card F = 49) :
    jacobsthalI 3 (1 : F) = -3 ∧
    (∀ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 0 ∨ (jacobsthalI 3 β + 3) % 4 = 2) ∧
    (∃ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 2 ∧ ¬ (jacobsthalI 3 β ≡ -(3 : ℤ) [ZMOD 4])) ∧
    (∀ β : F, β ≠ 0 → β ∉ Submonoid.powers (α ^ 3) → jacobsthalI 3 β ≡ 0 [ZMOD 4]) ∧
    kpCor4Condition α 3 ∧
    ¬ negLemma2Condition α 3 ∧
    slceGcd α = (X + 1 : (ZMod 2)[X]) ^ 6 * (X ^ 2 + X + 1) ^ 2 ∧
    ¬ ∃ i, 1 ≤ i ∧ slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i := by
  let e : F49 ≃+* F := ringEquivF49 hcard
  obtain ⟨_, hI_eq, hgcd_eq⟩ := ringEquiv_invariance e
  obtain ⟨hI0_49, hI1_49, hI2_49, hgcd_49⟩ := f49_concrete_data
  let α' : F := e α49
  have hα' : IsPrimitiveRoot α' (Fintype.card F - 1) := by
    have h := isPrimitiveRoot_α49.map_of_injective e.injective
    rwa [card_F49, ← hcard] at h
  have hI0' : jacobsthalI 3 (1 : F) = -3 := by rw [← map_one e, hI_eq, hI0_49]
  have hI1' : jacobsthalI 3 ((α' ^ 1)⁻¹) ≡ 0 [ZMOD 4] := by
    rw [show (α' ^ 1)⁻¹ = e ((α49 ^ 1)⁻¹) by simp [α'], hI_eq]; exact hI1_49
  have hI2' : jacobsthalI 3 ((α' ^ 2)⁻¹) ≡ 0 [ZMOD 4] := by
    rw [show (α' ^ 2)⁻¹ = e ((α49 ^ 2)⁻¹) by simp [α'], hI_eq]; exact hI2_49
  have hgcd' : slceGcd α' = (X + 1 : (ZMod 2)[X]) ^ 6 * (X ^ 2 + X + 1) ^ 2 := by
    rw [hgcd_eq, hgcd_49]
  obtain ⟨u, _, hu_eq⟩ := primitiveRoot_exists_pow_eq hα' (primitiveRoot_ne_zero hα)
  have hu_cop : Nat.Coprime u (Fintype.card F - 1) := by
    have hαu : IsPrimitiveRoot (α' ^ u) (Fintype.card F - 1) := by rwa [hu_eq]
    exact (hα'.pow_iff_coprime (by omega) u).mp hαu
  have hgcd_α : slceGcd α = (X + 1 : (ZMod 2)[X]) ^ 6 * (X ^ 2 + X + 1) ^ 2 := by
    rw [← hu_eq, slceGcd_pow_of_coprime_three_two_pow hα' (k := 4) (by omega)
      (by rw [hcard]; norm_num) hu_cop, hgcd']
  have hdata' := cubic_counterexample_jacobsthal hα' (k := 4) (by omega)
    (by rw [hcard]; norm_num) hI0' hI1' hI2'
  have hnot_cube : ∀ t, 1 ≤ t → t ≤ 2 → (α ^ t)⁻¹ ∉ Submonoid.powers (α' ^ 3) := by
    intro t ht1 ht2 hmem
    obtain ⟨m, hm⟩ := hmem
    change (α' ^ 3) ^ m = (α ^ t)⁻¹ at hm
    have hpow : α' ^ (3 * m + u * t) = 1 := by
      rw [pow_add, pow_mul, hm, pow_mul, hu_eq,
        inv_mul_cancel₀ (pow_ne_zero t (primitiveRoot_ne_zero hα))]
    have hdvd : Fintype.card F - 1 ∣ 3 * m + u * t := hα'.dvd_of_pow_eq_one _ hpow
    have h3N : 3 ∣ Fintype.card F - 1 := by rw [hcard]; exact ⟨16, rfl⟩
    have h3ut : 3 ∣ u * t := by
      have h3sum := h3N.trans hdvd
      exact (Nat.dvd_add_right ⟨m, rfl⟩).mp h3sum
    have h3u : ¬ 3 ∣ u := by
      intro h3
      have h31 : 3 ∣ 1 := hu_cop ▸ Nat.dvd_gcd h3 h3N
      omega
    have h3t : 3 ∣ t := ((by decide : Nat.Prime 3).dvd_mul.mp h3ut).resolve_left h3u
    omega
  have hI1 : jacobsthalI 3 ((α ^ 1)⁻¹) ≡ 0 [ZMOD 4] :=
    hdata'.2.2.2.1 _ (inv_ne_zero (pow_ne_zero 1 (primitiveRoot_ne_zero hα)))
      (hnot_cube 1 le_rfl (by omega))
  have hI2 : jacobsthalI 3 ((α ^ 2)⁻¹) ≡ 0 [ZMOD 4] :=
    hdata'.2.2.2.1 _ (inv_ne_zero (pow_ne_zero 2 (primitiveRoot_ne_zero hα)))
      (hnot_cube 2 (by omega) le_rfl)
  have hdata := cubic_counterexample_jacobsthal hα (k := 4) (by omega)
    (by rw [hcard]; norm_num) hI0' hI1 hI2
  have hne_pow : ¬ ∃ i, 1 ≤ i ∧ slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i := by
    rintro ⟨i, _, hi⟩
    have hdvd_g3 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ (X + 1) ^ i := by
      rw [← hi, hgcd_α]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hg3_eq : geomPoly 3 = X ^ 2 + X + 1 := by
      rw [geomPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
    have hcop : IsCoprime (X ^ 2 + X + 1 : (ZMod 2)[X]) ((X + 1) ^ i) := by
      rw [← hg3_eq]; exact (isCoprime_X_add_one_geomPoly_of_odd ⟨1, rfl⟩).symm.pow_right
    have hu : IsUnit (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
      isUnit_of_dvd_one (hcop.isUnit_of_dvd' (dvd_refl _) hdvd_g3 |>.dvd)
    exact irreducible_X_sq_add_X_add_one_zmod2.not_isUnit hu
  exact ⟨hdata.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1, hdata.2.2.2.2.1, hdata.2.2.2.2.2,
    hgcd_α, hne_pow⟩

/-- Unconditional existence witness for Counterexample 1: there exists a finite field of
cardinality $49$ with a primitive element. -/
theorem counterexample1_exists :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (α : F),
      Fintype.card F = 49 ∧ IsPrimitiveRoot α (Fintype.card F - 1) :=
  ⟨F49, instFieldF49, instFintypeF49, inferInstance, α49, card_F49, isPrimitiveRoot_α49⟩

end Counterexample1

/-! ### 3. Counterexample 2 (`main.tex:366-376`) and refutation of Corollary 1 & KP Theorem 2 -/

section Counterexample2AndRefutations

/-- Proth primality test for primes of the form $p = 3 \cdot 2^k + 1$ ($k \ge 2$). -/
private lemma proth_prime_three_two_pow {p k a : ℕ} (hk : 2 ≤ k) (hp : p = 3 * 2 ^ k + 1)
    (ha : (a : ZMod p) ^ (3 * 2 ^ (k - 1)) = -1) : p.Prime := by
  have hp_ge : 13 ≤ p := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  by_contra hnot
  have hmin : ∃ q, q.Prime ∧ q ∣ p ∧ q * q ≤ p := by
    have hfac := Nat.minFac_prime (by omega : p ≠ 1)
    have hle : p.minFac * p.minFac ≤ p := by
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnot
      simpa [sq] using hsq
    exact ⟨p.minFac, hfac, Nat.minFac_dvd p, hle⟩
  obtain ⟨q, hq, hqdvd, hqsq⟩ := hmin
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : q ≠ 2 := by
    intro h2
    rw [h2] at hqdvd
    have hev : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩
    obtain ⟨m, hm⟩ := hev
    rw [hp, hm] at hqdvd
    omega
  have ha_q : (a : ZMod q) ^ (3 * 2 ^ (k - 1)) = -1 := by
    have hmap := congrArg (ZMod.castHom hqdvd (ZMod q)) ha
    simpa [map_pow, map_neg, map_one, map_natCast] using hmap
  have ha_ne0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hpos : 3 * 2 ^ (k - 1) ≠ 0 := by positivity
    rw [h0, zero_pow hpos] at ha_q
    exact one_ne_zero (neg_eq_zero.mp ha_q.symm)
  let u : (ZMod q)ˣ := Units.mk0 a ha_ne0
  have hmul2 : 3 * 2 ^ k = (3 * 2 ^ (k - 1)) * 2 := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hu_top : u ^ (3 * 2 ^ k) = 1 := by
    apply Units.ext
    change (a : ZMod q) ^ (3 * 2 ^ k) = 1
    rw [hmul2, pow_mul, ha_q]
    ring
  have hu_half : u ^ (3 * 2 ^ (k - 1)) ≠ 1 := by
    intro h1
    have hval : (a : ZMod q) ^ (3 * 2 ^ (k - 1)) = 1 := congrArg Units.val h1
    rw [ha_q] at hval
    have h2 : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -hval
      simpa [one_add_one_eq_two] using this
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hq2 := hq.two_le
    have hle := Nat.le_of_dvd (by omega) hd2
    omega
  have hord_dvd : orderOf u ∣ 3 * 2 ^ k := orderOf_dvd_of_pow_eq_one hu_top
  have hord_ndvd : ¬ orderOf u ∣ 3 * 2 ^ (k - 1) :=
    fun hd ↦ hu_half (orderOf_dvd_iff_pow_eq_one.mp hd)
  have h2k_dvd : 2 ^ k ∣ orderOf u := by
    obtain ⟨b, hb⟩ := hord_dvd
    have hb_odd : ¬ 2 ∣ b := by
      rintro ⟨c, rfl⟩
      apply hord_ndvd
      exact ⟨c, by linarith⟩
    have h2k_mul : 2 ^ k ∣ orderOf u * b := ⟨3, by linarith⟩
    have hcop_b : Nat.Coprime (2 ^ k) b :=
      (Nat.coprime_pow_left_iff (by omega : 0 < k) 2 b).mpr
        (Nat.prime_two.coprime_iff_not_dvd.mpr hb_odd)
    exact hcop_b.dvd_of_dvd_mul_right h2k_mul
  have hord_card : orderOf u ∣ q - 1 := by
    have h := orderOf_dvd_card (x := u)
    rwa [Fintype.card_units, ZMod.card q] at h
  have h2k_q : 2 ^ k ∣ q - 1 := h2k_dvd.trans hord_card
  have hqpos : 0 < q - 1 := by have := hq.two_le; omega
  have hq_ge : 2 ^ k + 1 ≤ q := by
    have := Nat.le_of_dvd hqpos h2k_q
    omega
  have h4le : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  nlinarith

private lemma prime_193 : Nat.Prime 193 :=
  proth_prime_three_two_pow (k := 6) (a := 5) (by omega) (by norm_num) (by decide)

private lemma prime_769 : Nat.Prime 769 :=
  proth_prime_three_two_pow (k := 8) (a := 11) (by omega) (by norm_num) (by decide)

private lemma prime_12289 : Nat.Prime 12289 :=
  proth_prime_three_two_pow (k := 12) (a := 11) (by omega) (by norm_num) (by decide)

/-- Unified Counterexample 2 theorem for any prime $q = 1 + 3 \cdot 4^m$ ($m \ge 3$) whose proper
representation $q = x^2 + 4y^2$ has $3 \nmid x$ and $y/2$ odd. -/
private lemma counterexample2_of_three_four_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {m : ℕ} (hm : 3 ≤ m)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F = 1 + 3 * 4 ^ m)
    {x y : ℤ} (hrep : IsProperRep (Fintype.card F) x y) (h3x : ¬ (3 : ℤ) ∣ x)
    (hy_odd : Odd (y / 2)) :
    jacobsthalI 3 (1 : F) = -3 ∧
    (∀ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 0 ∨ (jacobsthalI 3 β + 3) % 4 = 2) ∧
    (∃ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 2 ∧ ¬ (jacobsthalI 3 β ≡ -(3 : ℤ) [ZMOD 4])) ∧
    (∀ β : F, β ≠ 0 → β ∉ Submonoid.powers (α ^ 3) → jacobsthalI 3 β ≡ 0 [ZMOD 4]) ∧
    kpCor4Condition α 3 ∧
    ¬ negLemma2Condition α 3 ∧
    slceGcd α = (X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 2 + X + 1) ^ 2 ∧
    ¬ ∃ i, 1 ≤ i ∧ slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i := by
  obtain ⟨hI0, hI1, hI2, hcos12⟩ :=
    duodecic_data_of_prime_three_four_pow hα hm hp hq hrep h3x hy_odd
  have h2m_pow : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  have hq2m : Fintype.card F = 2 ^ (2 * m) * 3 + 1 := by rw [hq, h2m_pow]; ring
  have hdata := cubic_counterexample_jacobsthal hα (k := 2 * m) (by omega) hq2m hI0 hI1 hI2
  have hfold12 : foldedPoly α 12 (4 ^ (m - 1)) = X ^ 3 * (X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 := by
    have hg3 : (X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) = X ^ 3 + 1 := by
      have := X_add_one_mul_geomPoly 3
      rw [geomPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at this
      simpa [add_assoc, add_comm, add_left_comm] using this
    have h6 : ((X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1)) ^ 2 = X ^ 6 + 1 := by
      rw [hg3]
      have h := zmod2_poly_add_pow_two_pow (X ^ 3 : (ZMod 2)[X]) 1 1
      rw [pow_one, one_pow, ← pow_mul] at h
      exact h
    have hrhs : (X ^ 3 * (X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 : (ZMod 2)[X]) = X ^ 3 + X ^ 9 := by
      calc X ^ 3 * (X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2
          = X ^ 3 * ((X + 1) * (X ^ 2 + X + 1)) ^ 2 := by ring
        _ = X ^ 3 * (X ^ 6 + 1) := by rw [h6]
        _ = X ^ 3 + X ^ 9 := by ring
    rw [hrhs]
    ext t
    rw [coeff_foldedPoly]
    by_cases ht : t < 12
    · rw [ite_eq_left ht, sum_slceSeq_eq_cosetNegCount, hcos12 t ht, coeff_add, coeff_X_pow,
        coeff_X_pow]
      interval_cases t <;> decide
    · rw [ite_eq_right ht, coeff_add, coeff_X_pow, coeff_X_pow]
      have h3 : t ≠ 3 := by omega
      have h9 : t ≠ 9 := by omega
      rw [ite_eq_right h3, ite_eq_right h9, add_zero]
  have hX1_irr : Irreducible (X + 1 : (ZMod 2)[X]) := irreducible_X_add_one_zmod2
  have hg3_irr : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := irreducible_X_sq_add_X_add_one_zmod2
  have hg3_eq : geomPoly 3 = X ^ 2 + X + 1 := by
    rw [geomPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hne_X1_g3 : (X + 1 : (ZMod 2)[X]) ≠ X ^ 2 + X + 1 := by
    intro h; have he := congrArg (eval 1) h
    have h1 : eval 1 (X + 1 : (ZMod 2)[X]) = 0 := by
      simp only [eval_add, eval_X, eval_one]; decide
    have h2 : eval 1 (X ^ 2 + X + 1 : (ZMod 2)[X]) = 1 := by
      simp only [eval_add, eval_pow, eval_X, one_pow, eval_one]; decide
    rw [h1, h2] at he; exact zero_ne_one he
  have hcop_X1_g3 : IsCoprime (X + 1 : (ZMod 2)[X]) (X ^ 2 + X + 1) := by
    rw [← hg3_eq]; exact isCoprime_X_add_one_geomPoly_of_odd ⟨1, rfl⟩
  have hfac : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) =
      (X + 1) ^ (2 ^ (2 * m)) * (X ^ 2 + X + 1) ^ (2 ^ (2 * m)) := by
    have hsub : Fintype.card F - 1 = 2 ^ (2 * m) * 3 := by omega
    rw [hsub, zmod2_X_pow_two_pow_mul_add_one, ← X_add_one_mul_geomPoly, hg3_eq, mul_pow]
  have h2m_ge4 : 4 ≤ 2 ^ (2 * m) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdvd_all : slceGcd α ∣
      (X + 1 : (ZMod 2)[X]) ^ (2 ^ (2 * m)) * (X ^ 2 + X + 1) ^ (2 ^ (2 * m)) := by
    rw [← hfac, slceGcd_eq_gcd]; exact EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨i, j, _, _, hgcd_ij⟩ := zmod2_dvd_mul_pow_irreducible hX1_irr hg3_irr hne_X1_g3 hdvd_all
  have hX12 : (X ^ 12 + 1 : (ZMod 2)[X]) = (X + 1) ^ 4 * (X ^ 2 + X + 1) ^ 4 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by rfl, zmod2_X_pow_two_pow_mul_add_one,
      ← X_add_one_mul_geomPoly, hg3_eq, mul_pow]
    norm_num
  have h4m1 : 4 ^ m = 4 * 4 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hq12 : Fintype.card F = 12 * 4 ^ (m - 1) + 1 := by omega
  have hdvd_i2 : (X + 1 : (ZMod 2)[X]) ^ 2 ∣ slceGcd α := by
    rw [slceGcd_eq_gcd]
    refine EuclideanDomain.dvd_gcd
      (by rw [hfac]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) ?_
    rw [dvd_slcePoly_iff_dvd_foldedPoly α hq12
      (by rw [hX12]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _), hfold12]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hnot_i3 : ¬ (X + 1 : (ZMod 2)[X]) ^ 3 ∣ slceGcd α := by
    intro h3
    have h3S : (X + 1 : (ZMod 2)[X]) ^ 3 ∣ slcePoly α := by
      rw [slceGcd_eq_gcd] at h3; exact h3.trans (EuclideanDomain.gcd_dvd_right _ _)
    rw [dvd_slcePoly_iff_dvd_foldedPoly α hq12
      (by rw [hX12]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _), hfold12] at h3S
    have hmul : (X + 1 : (ZMod 2)[X]) ^ 2 * (X + 1) ∣
        (X + 1) ^ 2 * (X ^ 3 * (X ^ 2 + X + 1) ^ 2) := by
      have : (X ^ 3 * (X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 : (ZMod 2)[X]) =
          (X + 1) ^ 2 * (X ^ 3 * (X ^ 2 + X + 1) ^ 2) := by ring
      rw [← this]; simpa [pow_succ] using h3S
    have h1 : (X + 1 : (ZMod 2)[X]) ∣ X ^ 3 * (X ^ 2 + X + 1) ^ 2 :=
      (mul_dvd_mul_iff_left (pow_ne_zero 2 hX1_irr.ne_zero)).mp hmul
    obtain ⟨q, hq_eq⟩ := h1
    have he := congrArg (eval 1) hq_eq
    have h11 : eval 1 (X + 1 : (ZMod 2)[X]) = 0 := by
      simp only [eval_add, eval_X, eval_one]; decide
    have h1g : eval 1 (X ^ 2 + X + 1 : (ZMod 2)[X]) = 1 := by
      simp only [eval_add, eval_pow, eval_X, one_pow, eval_one]; decide
    rw [eval_mul, eval_pow, eval_X, eval_pow, h1g, eval_mul, h11, zero_mul] at he
    norm_num at he
  have hdvd_j2 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 ∣ slceGcd α := by
    rw [slceGcd_eq_gcd]
    refine EuclideanDomain.dvd_gcd
      (by rw [hfac]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) ?_
    rw [dvd_slcePoly_iff_dvd_foldedPoly α hq12
      (by rw [hX12]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _), hfold12]
    exact dvd_mul_left _ _
  have hnot_j3 : ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 3 ∣ slceGcd α := by
    intro h3
    have h3S : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 3 ∣ slcePoly α := by
      rw [slceGcd_eq_gcd] at h3; exact h3.trans (EuclideanDomain.gcd_dvd_right _ _)
    rw [dvd_slcePoly_iff_dvd_foldedPoly α hq12
      (by rw [hX12]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _), hfold12] at h3S
    have hmul : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 2 + X + 1) ∣
        (X ^ 2 + X + 1) ^ 2 * (X ^ 3 * (X + 1) ^ 2) := by
      simpa [pow_succ, mul_comm] using h3S
    have hg3_dvd : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 3 * (X + 1) ^ 2 :=
      (mul_dvd_mul_iff_left (pow_ne_zero 2 hg3_irr.ne_zero)).mp hmul
    have hcop2 : IsCoprime (X ^ 2 + X + 1 : (ZMod 2)[X]) ((X + 1) ^ 2) :=
      hcop_X1_g3.symm.pow_right
    have hg3_dvd_X3 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 3 := hcop2.dvd_of_dvd_mul_right hg3_dvd
    have hcop_X : IsCoprime (X ^ 2 + X + 1 : (ZMod 2)[X]) X :=
      ⟨1, X + 1, by
        have : (1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) + (X + 1) * X =
            (X ^ 2 + X ^ 2) + (X + X) + 1 := by ring
        rw [this, zmod2_poly_add_self, zmod2_poly_add_self, add_zero, zero_add]⟩
    have hu : IsUnit (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
      isUnit_of_dvd_one (hcop_X.pow_right.isUnit_of_dvd' (dvd_refl _) hg3_dvd_X3 |>.dvd)
    exact hg3_irr.not_isUnit hu
  have hi_eq : i = 2 := by
    have hge : 2 ≤ i := by
      rw [hgcd_ij] at hdvd_i2
      have hd1 : (X + 1 : (ZMod 2)[X]) ^ 2 ∣ (X + 1) ^ i :=
        hcop_X1_g3.pow.dvd_of_dvd_mul_right hdvd_i2
      by_contra hlt
      have hsucc : (X + 1 : (ZMod 2)[X]) ^ (i + 1) ∣ (X + 1) ^ i :=
        (pow_dvd_pow _ (by omega)).trans hd1
      have hmul : (X + 1 : (ZMod 2)[X]) ^ i * (X + 1) ∣ (X + 1) ^ i * 1 := by
        simpa [pow_succ] using hsucc
      exact hX1_irr.not_isUnit (isUnit_of_dvd_one
        ((mul_dvd_mul_iff_left (pow_ne_zero i hX1_irr.ne_zero)).mp hmul))
    have hle : i ≤ 2 := by
      by_contra hgt; apply hnot_i3; rw [hgcd_ij]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    omega
  have hj_eq : j = 2 := by
    have hge : 2 ≤ j := by
      rw [hgcd_ij, mul_comm] at hdvd_j2
      have hd1 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ 2 ∣ (X ^ 2 + X + 1) ^ j :=
        hcop_X1_g3.symm.pow.dvd_of_dvd_mul_right hdvd_j2
      by_contra hlt
      have hsucc : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (j + 1) ∣ (X ^ 2 + X + 1) ^ j :=
        (pow_dvd_pow _ (by omega)).trans hd1
      have hmul : (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ j * (X ^ 2 + X + 1) ∣
          (X ^ 2 + X + 1) ^ j * 1 := by
        simpa [pow_succ] using hsucc
      exact hg3_irr.not_isUnit (isUnit_of_dvd_one
        ((mul_dvd_mul_iff_left (pow_ne_zero j hg3_irr.ne_zero)).mp hmul))
    have hle : j ≤ 2 := by
      by_contra hgt; apply hnot_j3; rw [hgcd_ij]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    omega
  have hgcd_eq : slceGcd α = (X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 2 + X + 1) ^ 2 := by
    rw [hgcd_ij, hi_eq, hj_eq]
  have hne_pow : ¬ ∃ i, 1 ≤ i ∧ slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i := by
    rintro ⟨k', _, hk'⟩
    have hdvd_g3 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ (X + 1) ^ k' := by
      rw [← hk', hgcd_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hu : IsUnit (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
      isUnit_of_dvd_one (hcop_X1_g3.symm.pow_right.isUnit_of_dvd' (dvd_refl _) hdvd_g3 |>.dvd)
    exact hg3_irr.not_isUnit hu
  exact ⟨hdata.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1, hdata.2.2.2.2.1, hdata.2.2.2.2.2,
    hgcd_eq, hne_pow⟩

/-- **Counterexample 2** (`\label{example2}`, `main.tex:366-376`):
For *every* finite field $\mathbb{F}_q$ with
$q \in \{193 = 2^6 \cdot 3 + 1, 769 = 2^8 \cdot 3 + 1, 12289 = 2^{12} \cdot 3 + 1\}$ and *every*
primitive element $\alpha \in \mathbb{F}_q$:
- $I_3(1) = -3$ (repairing the literal typo $I_3(1) = 0$ at `main.tex:370`, so
  $(I_3(1) + 3) \bmod 4 = 0$),
- $(I_3(\beta) + 3) \bmod 4 \in \{0, 2\}$ for all $\beta \in \langle \alpha^3 \rangle$ (with
  explicit witness $\beta = \alpha^3$ giving $2$),
- $I_3(\beta) \equiv 0 \pmod 4$ for all
  $\beta \in \mathbb{F}_q^* \setminus \langle \alpha^3 \rangle$,
- Kyureghyan–Pott's Corollary 4 condition holds while Lemma 2's condition also holds, and
- $\gcd(x^{q-1} + 1, S_q(x)) = (x + 1)^2 (x^2 + x + 1)^2 \neq (x + 1)^i$ for every $i \ge 1$. -/
theorem counterexample2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    (hcard : Fintype.card F = 193 ∨ Fintype.card F = 769 ∨ Fintype.card F = 12289) :
    jacobsthalI 3 (1 : F) = -3 ∧
    (∀ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 0 ∨ (jacobsthalI 3 β + 3) % 4 = 2) ∧
    (∃ β ∈ Submonoid.powers (α ^ 3),
      (jacobsthalI 3 β + 3) % 4 = 2 ∧ ¬ (jacobsthalI 3 β ≡ -(3 : ℤ) [ZMOD 4])) ∧
    (∀ β : F, β ≠ 0 → β ∉ Submonoid.powers (α ^ 3) → jacobsthalI 3 β ≡ 0 [ZMOD 4]) ∧
    kpCor4Condition α 3 ∧
    ¬ negLemma2Condition α 3 ∧
    slceGcd α = (X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 2 + X + 1) ^ 2 ∧
    ¬ ∃ i, 1 ≤ i ∧ slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i := by
  rcases hcard with h193 | h769 | h12289
  · have hp : (Fintype.card F).Prime := by rw [h193]; exact prime_193
    have hrep : IsProperRep (Fintype.card F) (-7) 6 := by
      rw [h193, isProperRep_iff]
      exact ⟨by norm_num, ⟨55, 2, by norm_num⟩, by decide⟩
    exact counterexample2_of_three_four_pow hα (m := 3) (by omega) hp
      (by rw [h193]; norm_num) hrep (by decide) ⟨1, by norm_num⟩
  · have hp : (Fintype.card F).Prime := by rw [h769]; exact prime_769
    have hrep : IsProperRep (Fintype.card F) 25 6 := by
      rw [h769, isProperRep_iff]
      exact ⟨by norm_num, ⟨-123, 4, by norm_num⟩, by decide⟩
    exact counterexample2_of_three_four_pow hα (m := 4) (by omega) hp
      (by rw [h769]; norm_num) hrep (by decide) ⟨1, by norm_num⟩
  · have hp : (Fintype.card F).Prime := by rw [h12289]; exact prime_12289
    have hrep : IsProperRep (Fintype.card F) 25 54 := by
      rw [h12289, isProperRep_iff]
      exact ⟨by norm_num, ⟨-4424, 9, by norm_num⟩, by decide⟩
    exact counterexample2_of_three_four_pow hα (m := 6) (by omega) hp
      (by rw [h12289]; norm_num) hrep (by decide) ⟨13, by norm_num⟩

/-- Unconditional existence witnesses for all three prime fields $q \in \{193, 769, 12289\}$ of
Counterexample 2. -/
theorem counterexample2_exists :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (α : F),
      Fintype.card F = 193 ∧ IsPrimitiveRoot α (Fintype.card F - 1)) ∧
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (α : F),
      Fintype.card F = 769 ∧ IsPrimitiveRoot α (Fintype.card F - 1)) ∧
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (α : F),
      Fintype.card F = 12289 ∧ IsPrimitiveRoot α (Fintype.card F - 1)) := by
  have hmk : ∀ p : ℕ, p.Prime →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (α : F),
        Fintype.card F = p ∧ IsPrimitiveRoot α (Fintype.card F - 1) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨α, hα⟩ := exists_primitiveRoot_finiteField (ZMod p)
    exact ⟨ZMod p, inferInstance, inferInstance, inferInstance, α, ZMod.card p, hα⟩
  exact ⟨hmk 193 prime_193, hmk 769 prime_769, hmk 12289 prime_12289⟩

/-- Disproof of the literal `I_3(1) = 0` claims at `main.tex:358, 370` for all four counterexample
field sizes $q \in \{49, 193, 769, 12289\}$: in every such finite field, $I_3(1) = -3 \neq 0$. -/
theorem jacobsthalI_three_one_counterexamples_disproof {F : Type*} [Field F] [Fintype F]
    [DecidableEq F]
    (hcard : Fintype.card F = 49 ∨ Fintype.card F = 193 ∨
      Fintype.card F = 769 ∨ Fintype.card F = 12289) :
    jacobsthalI 3 (1 : F) = -3 ∧ jacobsthalI 3 (1 : F) ≠ 0 := by
  obtain ⟨α, hα⟩ := exists_primitiveRoot_finiteField F
  rcases hcard with h49 | h2
  · have h := (counterexample1 hα h49).1
    exact ⟨h, by omega⟩
  · have h := (counterexample2 hα h2).1
    exact ⟨h, by omega⟩

/-- Refutation of the equivalence between Eq. (4) (`kpCor4Condition`) and Eq. (3)
(`negLemma2Condition`) (`main.tex:334, 352, 378`). -/
theorem not_kpCor4Condition_iff_negLemma2Condition :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (α : F) (k r : ℕ),
      IsPrimitiveRoot α (Fintype.card F - 1) →
      2 ≤ k → r.Prime → Odd r → IsPrimitiveRoot (2 : ZMod r) (r - 1) →
      Fintype.card F = 2 ^ k * r + 1 →
      (kpCor4Condition α r ↔ negLemma2Condition α r)) := by
  intro hall
  obtain ⟨F, hF, hFin, hDec, α, hcard, hα⟩ := counterexample2_exists.1
  have hprim : IsPrimitiveRoot (2 : ZMod 3) (3 - 1) := theorem1_witness_k2.2.2.1
  have hce := counterexample2 hα (Or.inl hcard)
  have hiff := hall F α 6 3 hα (by omega) (by decide) ⟨1, rfl⟩ hprim
    (by rw [hcard]; norm_num)
  exact hce.2.2.2.2.2.1 (hiff.mp hce.2.2.2.2.1)

/-- **Refutation of Corollary 1** (Corollary 4 of Kyureghyan–Pott,
`main.tex:336-350`): the biconditional of Corollary 4 in [4] is false. -/
theorem not_corollary1_kp :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (α : F) (k r : ℕ),
      IsPrimitiveRoot α (Fintype.card F - 1) →
      2 ≤ k → r.Prime → Odd r → IsPrimitiveRoot (2 : ZMod r) (r - 1) →
      Fintype.card F = 2 ^ k * r + 1 →
      ((∃ i, 1 ≤ i ∧ slceGcd α = (X + 1 : (ZMod 2)[X]) ^ i) ↔ kpCor4Condition α r)) := by
  intro hall
  have hprim : IsPrimitiveRoot (2 : ZMod 3) (3 - 1) := theorem1_witness_k2.2.2.1
  have hce := counterexample1 isPrimitiveRoot_α49 card_F49
  have hiff := hall F49 α49 4 3 isPrimitiveRoot_α49 (by omega) (by decide) ⟨1, rfl⟩ hprim
    (by rw [card_F49]; norm_num)
  exact hce.2.2.2.2.2.2.2 (hiff.mpr hce.2.2.2.2.1)

/-- **Refutation of Kyureghyan–Pott's Theorem 2** (`main.tex:288, 406`): replacing Eq. (3) in
Theorem 1 by Kyureghyan–Pott's Eq. (4) (`kpCor4Condition`) yields a false statement, refuted by
$\mathbb{F}_{193}$ ($193 = 2^6 \cdot 3 + 1 = (-7)^2 + 4 \cdot 6^2$). -/
theorem not_theorem2_kp :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (α : F) (k r : ℕ) (x y : ℤ),
      IsPrimitiveRoot α (Fintype.card F - 1) →
      1 ≤ k → r.Prime → Odd r → IsProperRep (Fintype.card F) x y →
      IsPrimitiveRoot (2 : ZMod r) (r - 1) →
      Fintype.card F = 2 ^ k * r + 1 →
      ((if k = 2 then slceFeedbackPoly α = (X ^ (Fintype.card F - 1) + 1) / (X + 1)
        else ∃ i, 2 ≤ i ∧ i ≤ 2 ^ k ∧
          (Odd ((2 ^ (k - 2) * (r : ℤ) + y) / 2) → i ≤ 4) ∧
          slceFeedbackPoly α = (X ^ (Fintype.card F - 1) + 1) / (X + 1) ^ i) ↔
        kpCor4Condition α r)) := by
  intro hall
  obtain ⟨F, hF, hFin, hDec, α, hcard, hα⟩ := counterexample2_exists.1
  have hprim : IsPrimitiveRoot (2 : ZMod 3) (3 - 1) := theorem1_witness_k2.2.2.1
  have hrep : IsProperRep (Fintype.card F) (-7) 6 := by
    rw [hcard, isProperRep_iff]
    exact ⟨by norm_num, ⟨55, 2, by norm_num⟩, by decide⟩
  have hce := counterexample2 hα (Or.inl hcard)
  have hiff_kp := hall F α 6 3 (-7) 6 hα (by omega) (by decide) ⟨1, rfl⟩ hrep hprim
    (by rw [hcard]; norm_num)
  have hiff_thm1 := theorem1 hα (k := 6) (r := 3) (by decide) ⟨1, rfl⟩ hrep hprim
    (by rw [hcard]; norm_num)
  exact hce.2.2.2.2.2.1 (hiff_thm1.mp (hiff_kp.mpr hce.2.2.2.2.1))

end Counterexample2AndRefutations

end Papers.arxiv_1810_02599
