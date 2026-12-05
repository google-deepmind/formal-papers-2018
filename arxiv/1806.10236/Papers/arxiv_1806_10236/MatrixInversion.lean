module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongwan Haah, "Product Decomposition of
   Periodic Functions in Quantum Signal Processing", arXiv:1806.10236,
   https://arxiv.org/abs/1806.10236, DOI: https://doi.org/10.22331/q-2019-10-07-190. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1806_10236.Laurent

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Matrix Inversion Polynomial Approximation (Section 6, Lemma 6 of `arXiv:1806.10236`)

This module formalizes Section 6 (, Lemma 6 ,
`main.tex:1216–1293`) of Jeongwan Haah, *Product Decomposition of Periodic Functions in Quantum
Signal Processing* (`arXiv:1806.10236`):

- `chebyshevDivTerm`: the reciprocal factor $q_k(z) = \sum_{j=0}^{k-1} z^{k - 1 - 2j}$
  satisfying $(z - z^{-1}) q_k(z) = z^k - z^{-k}$;
- `approxInverseLaurent`: the genuine pure anti-reciprocal Laurent polynomial $f(z)$ of degree
  $\le 2b' - 1$ realizing `eq:ckspoly`;
- `binomial_truncation_bound` (`eq:binomial`, `main.tex:1257`) via
  `Cslib.sum_filter_le_abs_sub_choose_mul_pow_le`;
- `approx_inverse_error` (`eq:ckspoly`, `main.tex:1221–1228`) and
  `approx_inverse_uniform_bound` (`|f(z)| \le 2b'/\kappa`, `main.tex:1230`).
-/

public section

namespace Papers.arxiv_1806_10236

open LaurentPolynomial

/-- Auxiliary reciprocal Chebyshev-like factor
$q_k(z) = \sum_{j=0}^{k-1} z^{k - 1 - 2j}$ satisfying $(z - z^{-1}) q_k(z) = z^k - z^{-k}$
(`main.tex:1282`). -/
noncomputable def chebyshevDivTerm (k : ℕ) : ℂ[T;T⁻¹] :=
  ∑ j ∈ Finset.range k, LaurentPolynomial.T ((k : ℤ) - 1 - 2 * j)

/-- Telescoping identity $(T - T^{-1}) q_k(T) = T^k - T^{-k}$ (`main.tex:1282`). -/
theorem T_sub_inv_mul_chebyshevDivTerm (k : ℕ) :
    (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * chebyshevDivTerm k =
      LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ)) := by
  induction k with
  | zero => simp [chebyshevDivTerm]
  | succ k ih =>
    have hsplit : chebyshevDivTerm (k + 1) =
        LaurentPolynomial.T 1 * chebyshevDivTerm k + LaurentPolynomial.T (-(k : ℤ)) := by
      rw [chebyshevDivTerm, chebyshevDivTerm, Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← LaurentPolynomial.T_add]
        congr 1; omega
      · congr 1; omega
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)),
      mul_assoc, ih, mul_sub, sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add]
    have h1 : (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
    have h2 : (-1 : ℤ) + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, h2]
    ring

/-- The genuine Laurent polynomial $f(z)$ approximating $1/(\kappa \sin \varphi) =
2i / (\kappa (z - z^{-1}))$ from Lemma 6 (`eq:ckspoly`, `main.tex:1225, 1233–1242`). -/
noncomputable def approxInverseLaurent (κ : ℝ) (b b' : ℕ) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.C ((-(2 : ℂ) * Complex.I) / ((2 : ℂ) ^ (2 * b) * (κ : ℂ))) *
    ∑ k ∈ Finset.Icc 1 b',
      LaurentPolynomial.C ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
        (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ))) *
        chebyshevDivTerm k

/-- `approxInverseLaurent κ b b'` has degree $\le 2 b' - 1$ and is pure anti-reciprocal
real-on-circle (`main.tex:1233–1242, 1296`). -/
theorem approxInverseLaurent_properties (κ : ℝ) (b b' : ℕ) :
    HasLaurentDegreeLe (2 * b' - 1) (approxInverseLaurent κ b b') ∧
    IsRealLaurent (LaurentPolynomial.C Complex.I * approxInverseLaurent κ b b') ∧
    IsAntiReciprocal (LaurentPolynomial.C Complex.I * approxInverseLaurent κ b b') ∧
    IsPureLaurent (approxInverseLaurent κ b b') := by
  have hT_deg : ∀ m : ℤ, HasLaurentDegreeLe m.natAbs (LaurentPolynomial.T m) := by
    intro m
    rw [hasLaurentDegreeLe_iff]
    intro j hj
    have hT : (LaurentPolynomial.T m : ℂ[T;T⁻¹]) = AddMonoidAlgebra.single m 1 := by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
    rw [hT, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    refine ite_eq_right_iff.mpr fun hmj ↦ ?_
    subst hmj
    have : |m| = (m.natAbs : ℤ) := (Int.natCast_natAbs m).symm
    omega
  have hcheb_deg : ∀ k : ℕ, HasLaurentDegreeLe (k - 1) (chebyshevDivTerm k) := by
    intro k
    rw [chebyshevDivTerm, hasLaurentDegreeLe_iff]
    intro j hj
    have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → ℂ[T;T⁻¹]),
        (∑ i ∈ s, g i).coeff j = ∑ i ∈ s, (g i).coeff j := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (g a).coeff j + (∑ i ∈ s, g i).coeff j = _
        rw [ih]
    rw [hsum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hnat : ((k : ℤ) - 1 - 2 * (i : ℤ)).natAbs ≤ k - 1 := by omega
    exact (hasLaurentDegreeLe_mono hnat (hT_deg _)).coeff_eq_zero hj
  have hcheb_real : ∀ k : ℕ, IsRealLaurent (chebyshevDivTerm k) := by
    intro k
    rw [isRealLaurent_iff]
    intro j
    rw [chebyshevDivTerm]
    have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → ℂ[T;T⁻¹]),
        (∑ i ∈ s, g i).coeff j = ∑ i ∈ s, (g i).coeff j := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (g a).coeff j + (∑ i ∈ s, g i).coeff j = _
        rw [ih]
    rw [hsum_coeff, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hT : (LaurentPolynomial.T ((k : ℤ) - 1 - 2 * i) : ℂ[T;T⁻¹]) =
        AddMonoidAlgebra.single ((k : ℤ) - 1 - 2 * i) 1 := by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
    rw [hT, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  have hcheb_rec : ∀ k : ℕ, IsReciprocal (chebyshevDivTerm k) := by
    intro k
    rw [isReciprocal_iff, chebyshevDivTerm, map_sum]
    simp_rw [LaurentPolynomial.invert_T]
    refine Finset.sum_bij (fun j _ ↦ k - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      congr 1; omega
  have hsum_deg : ∀ s : Finset ℕ,
      (∀ k ∈ s, 1 ≤ k ∧ k ≤ b') →
      HasLaurentDegreeLe (2 * b' - 1)
        (∑ k ∈ s, LaurentPolynomial.C ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
          (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ))) *
          chebyshevDivTerm k) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, hasLaurentDegreeLe_iff]; intro _ _; simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have ha_bnd := hs a (Finset.mem_insert_self a s)
      have hterm_deg : HasLaurentDegreeLe (2 * b' - 1)
          (LaurentPolynomial.C ((Nat.choose (2 * b) (b + a) : ℝ) : ℂ) *
            (LaurentPolynomial.T (a : ℤ) - LaurentPolynomial.T (-(a : ℤ))) *
            chebyshevDivTerm a) := by
        rw [mul_assoc]
        apply hasLaurentDegreeLe_C_mul
        have hdiff : HasLaurentDegreeLe a
            (LaurentPolynomial.T (a : ℤ) - LaurentPolynomial.T (-(a : ℤ))) :=
          hasLaurentDegreeLe_sub
            (by simpa using hT_deg (a : ℤ))
            (by simpa using hT_deg (-(a : ℤ)))
        exact hasLaurentDegreeLe_mono (by omega)
          (hasLaurentDegreeLe_mul hdiff (hcheb_deg a))
      exact hasLaurentDegreeLe_add hterm_deg
        (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
  have hdeg : HasLaurentDegreeLe (2 * b' - 1) (approxInverseLaurent κ b b') :=
    hasLaurentDegreeLe_C_mul _ (hsum_deg _ fun k hk ↦ Finset.mem_Icc.mp hk)
  have hIf_eq : LaurentPolynomial.C Complex.I * approxInverseLaurent κ b b' =
      LaurentPolynomial.C (((2 / ((2 : ℝ) ^ (2 * b) * κ) : ℝ) : ℂ)) *
        ∑ k ∈ Finset.Icc 1 b',
          LaurentPolynomial.C ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
            (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ))) *
            chebyshevDivTerm k := by
    rw [approxInverseLaurent, ← mul_assoc, ← map_mul]
    congr 2
    push_cast
    rw [mul_div_assoc', show Complex.I * (-(2 : ℂ) * Complex.I) = 2 by
      rw [show Complex.I * (-(2 : ℂ) * Complex.I) = -(2 : ℂ) * Complex.I ^ 2 by ring,
        Complex.I_sq]; ring]
  have hreal_mul : ∀ {f g : ℂ[T;T⁻¹]}, IsRealLaurent f → IsRealLaurent g →
      IsRealLaurent (f * g) := by
    intro f g hf hg
    rw [isRealLaurent_iff]
    intro m
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Complex.im_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Complex.mul_im, hf.im_coeff a, hg.im_coeff (-a + m)]
    ring
  have hS_real : IsRealLaurent
      (∑ k ∈ Finset.Icc 1 b',
        LaurentPolynomial.C ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
          (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ))) *
          chebyshevDivTerm k) := by
    have hind : ∀ s : Finset ℕ, IsRealLaurent
        (∑ k ∈ s, LaurentPolynomial.C ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
          (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ))) *
          chebyshevDivTerm k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, isRealLaurent_iff]; intro _; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hterm : IsRealLaurent
            (LaurentPolynomial.C ((Nat.choose (2 * b) (b + a) : ℝ) : ℂ) *
              (LaurentPolynomial.T (a : ℤ) - LaurentPolynomial.T (-(a : ℤ))) *
              chebyshevDivTerm a) := by
          apply hreal_mul _ (hcheb_real a)
          apply hreal_mul
          · rw [isRealLaurent_iff]; intro j
            rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply]
            split_ifs <;> simp
          · rw [isRealLaurent_iff]; intro j
            change ((LaurentPolynomial.T (a : ℤ) : ℂ[T;T⁻¹]).coeff j -
              (LaurentPolynomial.T (-(a : ℤ)) : ℂ[T;T⁻¹]).coeff j).im = 0
            have hT : ∀ m : ℤ, ((LaurentPolynomial.T m : ℂ[T;T⁻¹]).coeff j).im = 0 := by
              intro m
              have h1 : (LaurentPolynomial.T m : ℂ[T;T⁻¹]) = AddMonoidAlgebra.single m 1 := by
                rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
              rw [h1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
              split_ifs <;> simp
            rw [Complex.sub_im, hT (a : ℤ), hT (-(a : ℤ)), sub_zero]
        rw [isRealLaurent_iff]
        intro j
        change ((LaurentPolynomial.C ((Nat.choose (2 * b) (b + a) : ℝ) : ℂ) *
            (LaurentPolynomial.T (a : ℤ) - LaurentPolynomial.T (-(a : ℤ))) *
            chebyshevDivTerm a).coeff j +
          (∑ k ∈ s, LaurentPolynomial.C ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
            (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ))) *
            chebyshevDivTerm k).coeff j).im = 0
        rw [Complex.add_im, hterm.im_coeff j, ih.im_coeff j, add_zero]
    exact hind _
  have hIf_real : IsRealLaurent (LaurentPolynomial.C Complex.I * approxInverseLaurent κ b b') := by
    rw [hIf_eq, isRealLaurent_iff]
    intro j
    rw [LaurentPolynomial.coeff_C_mul, Complex.im_ofReal_mul, hS_real.im_coeff j, mul_zero]
  have hIf_anti : IsAntiReciprocal
      (LaurentPolynomial.C Complex.I * approxInverseLaurent κ b b') := by
    rw [hIf_eq, isAntiReciprocal_iff, map_mul, LaurentPolynomial.invert_C, map_sum, ← mul_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, LaurentPolynomial.invert_C, map_sub, LaurentPolynomial.invert_T,
      LaurentPolynomial.invert_T, neg_neg, (hcheb_rec k).invert_eq]
    ring
  exact ⟨hdeg, hIf_real, hIf_anti,
    ⟨isRealOnCircle_of_I_mul_real_antiReciprocal hIf_real hIf_anti,
      Or.inr ⟨hIf_real, hIf_anti⟩⟩⟩

/-- Exact formula matching `eq:ckspoly` (`main.tex:1225`) whenever $z \neq 0, \pm 1$. -/
theorem evalC_approxInverseLaurent_eq {κ : ℝ} (b b' : ℕ) (hbb' : b' ≤ b)
    {z : ℂ} (hz0 : z ≠ 0) (hz_sub : z - z⁻¹ ≠ 0) :
    evalC z (approxInverseLaurent κ b b') =
      (2 * Complex.I / ((2 : ℂ) ^ (2 * b) * (κ : ℂ) * (z - z⁻¹))) *
        ∑ k ∈ Finset.Icc (-(b' : ℤ)) (b' : ℤ),
          ((Nat.choose (2 * b) (b + k).toNat : ℝ) : ℂ) * (1 - z ^ (2 * k)) := by
  have hsymm_sum :
      (∑ k ∈ Finset.Icc (-(b' : ℤ)) (b' : ℤ),
          ((Nat.choose (2 * b) (b + k).toNat : ℝ) : ℂ) * (1 - z ^ (2 * k))) =
      ∑ k ∈ Finset.Icc 1 b',
        ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
          (2 - z ^ (2 * (k : ℤ)) - z ^ (-(2 * (k : ℤ)))) := by
    have hsplit : Finset.Icc (-(b' : ℤ)) (b' : ℤ) =
        {0} ∪ (Finset.Icc 1 b').image (fun k : ℕ ↦ (k : ℤ)) ∪
          (Finset.Icc 1 b').image (fun k : ℕ ↦ -(k : ℤ)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy m 0 with hlt | rfl | hgt
        · right
          exact ⟨(-m).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; left; rfl
        · left; right
          exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro ((rfl | ⟨k, ⟨h1, h2⟩, rfl⟩) | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hdisj1 : Disjoint ({0} : Finset ℤ)
        ((Finset.Icc 1 b').image (fun k : ℕ ↦ (k : ℤ))) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨k, hk, h0⟩
      rw [Finset.mem_Icc] at hk; omega
    have hdisj2 : Disjoint
        (({0} : Finset ℤ) ∪ (Finset.Icc 1 b').image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.Icc 1 b').image (fun k : ℕ ↦ -(k : ℤ))) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
        at hm1 hm2
      obtain ⟨k, ⟨h1, _⟩, rfl⟩ := hm2
      rcases hm1 with h0 | ⟨j, ⟨hj1, _⟩, hj⟩ <;> omega
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
      Finset.sum_image (fun a _ b _ h ↦ by omega),
      Finset.sum_image (fun a _ b _ h ↦ by omega)]
    simp only [mul_zero, zpow_zero, sub_self, mul_zero, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ b := le_trans (Finset.mem_Icc.mp hk).2 hbb'
    have hto1 : ((b : ℤ) + (k : ℤ)).toNat = b + k := by omega
    have hto2 : ((b : ℤ) + -(k : ℤ)).toNat = b - k := by omega
    have hchoose : Nat.choose (2 * b) (b - k) = Nat.choose (2 * b) (b + k) := by
      have hsub : 2 * b - (b + k) = b - k := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    rw [hto1, hto2, hchoose]
    have hneg2 : 2 * -(k : ℤ) = -(2 * (k : ℤ)) := by ring
    rw [hneg2]
    ring
  rw [hsymm_sum, approxInverseLaurent, evalC_mul hz0, evalC_C, evalC_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htel : (z - z⁻¹) * evalC z (chebyshevDivTerm k) = z ^ (k : ℤ) - z ^ (-(k : ℤ)) := by
    have h := congr_arg (evalC z) (T_sub_inv_mul_chebyshevDivTerm k)
    rw [evalC_mul hz0, evalC_sub, evalC_T, evalC_T, evalC_sub, evalC_T, evalC_T] at h
    simpa [zpow_one, zpow_neg] using h
  have hcheb_eq : evalC z (chebyshevDivTerm k) = (z ^ (k : ℤ) - z ^ (-(k : ℤ))) / (z - z⁻¹) :=
    eq_div_of_mul_eq hz_sub (by rwa [mul_comm])
  rw [evalC_mul hz0, evalC_mul hz0, evalC_C, evalC_sub, evalC_T, evalC_T, hcheb_eq]
  have hsq : (z ^ (k : ℤ) - z ^ (-(k : ℤ))) ^ 2 =
      z ^ (2 * (k : ℤ)) + z ^ (-(2 * (k : ℤ))) - 2 := by
    have h1 : (z ^ (k : ℤ)) ^ 2 = z ^ (2 * (k : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    have h2 : (z ^ (-(k : ℤ))) ^ 2 = z ^ (-(2 * (k : ℤ))) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    have h3 : z ^ (k : ℤ) * z ^ (-(k : ℤ)) = 1 := by
      rw [← zpow_add₀ hz0, add_neg_cancel, zpow_zero]
    linear_combination h1 + h2 - 2 * h3
  have hmain : (-(2 : ℂ) * Complex.I) * (z ^ (k : ℤ) - z ^ (-(k : ℤ))) *
      (z ^ (k : ℤ) - z ^ (-(k : ℤ))) =
      (2 * Complex.I) * (2 - z ^ (2 * (k : ℤ)) - z ^ (-(2 * (k : ℤ)))) := by
    linear_combination (-(2 : ℂ) * Complex.I) * hsq
  calc
    (-(2 : ℂ) * Complex.I) / ((2 : ℂ) ^ (2 * b) * (κ : ℂ)) *
        (((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) * (z ^ (k : ℤ) - z ^ (-(k : ℤ))) *
          ((z ^ (k : ℤ) - z ^ (-(k : ℤ))) / (z - z⁻¹)))
        = (((-(2 : ℂ) * Complex.I) * (z ^ (k : ℤ) - z ^ (-(k : ℤ))) *
            (z ^ (k : ℤ) - z ^ (-(k : ℤ)))) * ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ)) *
          ((2 : ℂ) ^ (2 * b) * (κ : ℂ) * (z - z⁻¹))⁻¹ := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    _ = ((2 * Complex.I * (2 - z ^ (2 * (k : ℤ)) - z ^ (-(2 * (k : ℤ))))) *
            ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ)) *
          ((2 : ℂ) ^ (2 * b) * (κ : ℂ) * (z - z⁻¹))⁻¹ := by rw [hmain]
    _ = 2 * Complex.I / ((2 : ℂ) ^ (2 * b) * (κ : ℂ) * (z - z⁻¹)) *
          (((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
            (2 - z ^ (2 * (k : ℤ)) - z ^ (-(2 * (k : ℤ))))) := by
          simp only [div_eq_mul_inv]; ring

/-- **Binomial Truncation Bound (`eq:binomial`, `main.tex:1257`)** proved via
`Cslib.sum_filter_le_abs_sub_choose_mul_pow_le` from
`CslibFrontier.Foundations.Combinatorics.BinomialTail`:
for integers $b \ge b' \ge 1$ and $z \in U(1)$,
$\left|1 - \left(\frac{z + z^{-1}}{2}\right)^{2b} - 2^{-2b} \sum_{k=-b'}^{b'} \binom{2b}{b+k}
(1 - z^{2k})\right| \le 4 e^{-b'^2 / b}$. -/
theorem binomial_truncation_bound {b b' : ℕ} (hb' : 1 ≤ b') (hbb' : b' ≤ b)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 - ((z + z⁻¹) / 2) ^ (2 * b)) -
      ((2 : ℂ) ^ (2 * b))⁻¹ *
        ∑ k ∈ Finset.Icc (-(b' : ℤ)) (b' : ℤ),
          ((Nat.choose (2 * b) (b + k).toNat : ℝ) : ℂ) * (1 - z ^ (2 * k))‖ ≤
      4 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ))) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hfull : 1 - ((z + z⁻¹) / 2) ^ (2 * b) =
      ((2 : ℂ) ^ (2 * b))⁻¹ *
        ∑ j ∈ Finset.range (2 * b + 1),
          ((Nat.choose (2 * b) j : ℝ) : ℂ) * (1 - z ^ (2 * ((j : ℤ) - (b : ℤ)))) := by
    have hbinom := add_pow z z⁻¹ (2 * b)
    have hsum_choose : (∑ j ∈ Finset.range (2 * b + 1),
        ((Nat.choose (2 * b) j : ℝ) : ℂ)) = (2 : ℂ) ^ (2 * b) := by
      have hnat := Nat.sum_range_choose (2 * b)
      have hC : (∑ j ∈ Finset.range (2 * b + 1), (Nat.choose (2 * b) j : ℂ)) =
          (2 : ℂ) ^ (2 * b) := by exact_mod_cast hnat
      simpa only [Complex.ofReal_natCast] using hC
    have hpow_z : ((z + z⁻¹) / 2) ^ (2 * b) =
        ((2 : ℂ) ^ (2 * b))⁻¹ *
          ∑ j ∈ Finset.range (2 * b + 1),
            ((Nat.choose (2 * b) j : ℝ) : ℂ) * z ^ (2 * ((j : ℤ) - (b : ℤ))) := by
      rw [div_pow, div_eq_inv_mul, hbinom]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hzp : z ^ j * (z⁻¹) ^ (2 * b - j) = z ^ (2 * ((j : ℤ) - (b : ℤ))) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz0]
        congr 1; omega
      simp only [Complex.ofReal_natCast]
      rw [mul_comm _ ((Nat.choose (2 * b) j : ℂ)), hzp]
    have h2ne : (2 : ℂ) ^ (2 * b) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [hpow_z]
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hsum_choose, mul_sub, inv_mul_cancel₀ h2ne]
  have htrunc_eq :
      (∑ k ∈ Finset.Icc (-(b' : ℤ)) (b' : ℤ),
          ((Nat.choose (2 * b) (b + k).toNat : ℝ) : ℂ) * (1 - z ^ (2 * k))) =
      ∑ j ∈ (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ ¬((b' : ℝ) < |(j : ℝ) - (b : ℝ)|)),
        ((Nat.choose (2 * b) j : ℝ) : ℂ) * (1 - z ^ (2 * ((j : ℤ) - (b : ℤ)))) := by
    refine Finset.sum_bij (fun k _ ↦ ((b : ℤ) + k).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      push Not
      have hcast : ((((b : ℤ) + k).toNat : ℕ) : ℝ) - (b : ℝ) = (k : ℝ) := by
        have h1 : (((b : ℤ) + k).toNat : ℤ) = (b : ℤ) + k := by omega
        have h2 : ((((b : ℤ) + k).toNat : ℕ) : ℝ) = (b : ℝ) + (k : ℝ) := by exact_mod_cast h1
        linarith
      rw [hcast]
      exact abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hle : |(j : ℝ) - (b : ℝ)| ≤ (b' : ℝ) := not_lt.mp hj.2
      have hbounds := abs_le.mp hle
      have hk_lo : -(b' : ℤ) ≤ (j : ℤ) - (b : ℤ) := by exact_mod_cast hbounds.1
      have hk_hi : (j : ℤ) - (b : ℤ) ≤ (b' : ℤ) := by exact_mod_cast hbounds.2
      exact ⟨(j : ℤ) - (b : ℤ), Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      congr 2
      have h1 : (((b : ℤ) + k).toNat : ℤ) - (b : ℤ) = k := by omega
      rw [h1]
  rw [hfull, htrunc_eq, ← mul_sub]
  have hdiff_sum :
      (∑ j ∈ Finset.range (2 * b + 1),
          ((Nat.choose (2 * b) j : ℝ) : ℂ) * (1 - z ^ (2 * ((j : ℤ) - (b : ℤ))))) -
      (∑ j ∈ (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ ¬((b' : ℝ) < |(j : ℝ) - (b : ℝ)|)),
          ((Nat.choose (2 * b) j : ℝ) : ℂ) * (1 - z ^ (2 * ((j : ℤ) - (b : ℤ))))) =
      ∑ j ∈ (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ (b' : ℝ) < |(j : ℝ) - (b : ℝ)|),
        ((Nat.choose (2 * b) j : ℝ) : ℂ) * (1 - z ^ (2 * ((j : ℤ) - (b : ℤ)))) := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (2 * b + 1))
      (fun j : ℕ ↦ (b' : ℝ) < |(j : ℝ) - (b : ℝ)|)
      (fun j : ℕ ↦ ((Nat.choose (2 * b) j : ℝ) : ℂ) * (1 - z ^ (2 * ((j : ℤ) - (b : ℤ)))))
    exact (eq_sub_of_add_eq hpart).symm
  rw [hdiff_sum, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  have hcslib := Cslib.sum_filter_le_abs_sub_choose_mul_pow_le (2 * b)
    (p := (2 : ℝ)⁻¹) (t := (b' : ℝ)) (by norm_num) (by norm_num) (Nat.cast_nonneg b')
  have hcslib_simp :
      (∑ k ∈ (Finset.range (2 * b + 1)).filter (fun k : ℕ ↦ (b' : ℝ) ≤ |(k : ℝ) - (b : ℝ)|),
        (Nat.choose (2 * b) k : ℝ) * ((2 : ℝ) ^ (2 * b))⁻¹) ≤
      2 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ))) := by
    have hmean : ((2 * b : ℕ) : ℝ) * (2 : ℝ)⁻¹ = (b : ℝ) := by push_cast; ring
    have hprob : ∀ k ∈ Finset.range (2 * b + 1),
        (Nat.choose (2 * b) k : ℝ) * (2 : ℝ)⁻¹ ^ k * (1 - (2 : ℝ)⁻¹) ^ (2 * b - k) =
        (Nat.choose (2 * b) k : ℝ) * ((2 : ℝ) ^ (2 * b))⁻¹ := by
      intro k hk
      have hk_le : k ≤ 2 * b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, mul_assoc, ← pow_add,
        Nat.add_sub_of_le hk_le, inv_pow]
    have hexp_eq : -2 * (b' : ℝ) ^ 2 / ((2 * b : ℕ) : ℝ) = -((b' : ℝ) ^ 2 / (b : ℝ)) := by
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
      push_cast; field_simp [ne_of_gt hb_pos]
    rw [hmean, hexp_eq] at hcslib
    calc
      _ = ∑ k ∈ (Finset.range (2 * b + 1)).filter (fun k : ℕ ↦ (b' : ℝ) ≤ |(k : ℝ) - (b : ℝ)|),
            (Nat.choose (2 * b) k : ℝ) * (2 : ℝ)⁻¹ ^ k * (1 - (2 : ℝ)⁻¹) ^ (2 * b - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ (hprob k (Finset.mem_filter.mp hk).1).symm
      _ ≤ 2 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ))) := hcslib
  have hsub_filt :
      (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ (b' : ℝ) < |(j : ℝ) - (b : ℝ)|) ⊆
      (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ (b' : ℝ) ≤ |(j : ℝ) - (b : ℝ)|) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.le⟩
  calc
    ((2 : ℝ) ^ (2 * b))⁻¹ *
        ‖∑ j ∈ (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ (b' : ℝ) < |(j : ℝ) - (b : ℝ)|),
          ((Nat.choose (2 * b) j : ℝ) : ℂ) * (1 - z ^ (2 * ((j : ℤ) - (b : ℤ))))‖
        ≤ ((2 : ℝ) ^ (2 * b))⁻¹ *
          ∑ j ∈ (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ (b' : ℝ) < |(j : ℝ) - (b : ℝ)|),
            ‖((Nat.choose (2 * b) j : ℝ) : ℂ) * (1 - z ^ (2 * ((j : ℤ) - (b : ℤ))))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((2 : ℝ) ^ (2 * b))⁻¹ *
          ∑ j ∈ (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ (b' : ℝ) < |(j : ℝ) - (b : ℝ)|),
            ((Nat.choose (2 * b) j : ℝ) * 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          rw [norm_mul, Complex.norm_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc
            ‖(1 : ℂ) - z ^ (2 * ((j : ℤ) - (b : ℤ)))‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ (2 * ((j : ℤ) - (b : ℤ)))‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_one, norm_zpow, hz, one_zpow]; norm_num
    _ = 2 * ∑ j ∈ (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ (b' : ℝ) < |(j : ℝ) - (b : ℝ)|),
          (Nat.choose (2 * b) j : ℝ) * ((2 : ℝ) ^ (2 * b))⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ 2 * ∑ j ∈ (Finset.range (2 * b + 1)).filter (fun j : ℕ ↦ (b' : ℝ) ≤ |(j : ℝ) - (b : ℝ)|),
          (Nat.choose (2 * b) j : ℝ) * ((2 : ℝ) ^ (2 * b))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_filt (fun _ _ _ ↦ by positivity)
    _ ≤ 2 * (2 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ)))) :=
          mul_le_mul_of_nonneg_left hcslib_simp zero_le_two
    _ = 4 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ))) := by ring

/-- **Lemma 6 (, `eq:ckspoly`, `main.tex:1216–1229`)**:
For $\varepsilon > 0$, $\kappa \ge 1$, integers $b \ge b' \ge 1$ with
$b \ge \kappa^2 \ln(2/\varepsilon)$ and $b' \ge \sqrt{b \ln(8/\varepsilon)}$, and $z \in U(1)$
satisfying $|\sin\varphi| = |(z - z^{-1})/(2i)| \ge 1/\kappa$, the Laurent polynomial
$f = \mathrm{approxInverseLaurent}\;\kappa\;b\;b'$ satisfies
$|2i / (\kappa (z - z^{-1})) - f(z)| \le \varepsilon$. -/
theorem approx_inverse_error {ε κ : ℝ} {b b' : ℕ}
    (hε : 0 < ε) (hκ : 1 ≤ κ) (hb' : 1 ≤ b') (hbb' : b' ≤ b)
    (hb : κ ^ 2 * Real.log (2 / ε) ≤ (b : ℝ))
    (hb'_sq : Real.sqrt ((b : ℝ) * Real.log (8 / ε)) ≤ (b' : ℝ))
    {z : ℂ} (hz : ‖z‖ = 1) (hsin : 1 / κ ≤ ‖(z - z⁻¹) / (2 * Complex.I)‖) :
    ‖2 * Complex.I / ((κ : ℂ) * (z - z⁻¹)) - evalC z (approxInverseLaurent κ b b')‖ ≤ ε := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hz_sub_ne : z - z⁻¹ ≠ 0 := by
    intro h0
    rw [h0, zero_div, norm_zero] at hsin
    linarith [div_pos zero_lt_one hκ_pos]
  rw [evalC_approxInverseLaurent_eq b b' hbb' hz0 hz_sub_ne]
  set h : ℂ := ((2 : ℂ) ^ (2 * b))⁻¹ *
    ∑ k ∈ Finset.Icc (-(b' : ℤ)) (b' : ℤ),
      ((Nat.choose (2 * b) (b + k).toNat : ℝ) : ℂ) * (1 - z ^ (2 * k))
  have hfactor :
      2 * Complex.I / ((κ : ℂ) * (z - z⁻¹)) -
        2 * Complex.I / ((2 : ℂ) ^ (2 * b) * (κ : ℂ) * (z - z⁻¹)) *
          ∑ k ∈ Finset.Icc (-(b' : ℤ)) (b' : ℤ),
            ((Nat.choose (2 * b) (b + k).toNat : ℝ) : ℂ) * (1 - z ^ (2 * k)) =
      (2 * Complex.I / ((κ : ℂ) * (z - z⁻¹))) * (1 - h) := by
    dsimp only [h]
    have h2ne : (2 : ℂ) ^ (2 * b) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hκ_pos)
    field_simp [h2ne, hκC, hz_sub_ne]
  rw [hfactor, norm_mul]
  have hpref_le : ‖2 * Complex.I / ((κ : ℂ) * (z - z⁻¹))‖ ≤ 1 := by
    have h1 : ‖2 * Complex.I / ((κ : ℂ) * (z - z⁻¹))‖ =
        (κ * ‖(z - z⁻¹) / (2 * Complex.I)‖)⁻¹ := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hκ_pos.le,
        norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have hne : ‖z - z⁻¹‖ ≠ 0 := norm_ne_zero_iff.mpr hz_sub_ne
      field_simp [ne_of_gt hκ_pos, hne]
    rw [h1]
    have hprod_ge : 1 ≤ κ * ‖(z - z⁻¹) / (2 * Complex.I)‖ := by
      have := mul_le_mul_of_nonneg_left hsin hκ_pos.le
      rwa [mul_one_div_cancel (ne_of_gt hκ_pos)] at this
    exact inv_le_one_of_one_le₀ hprod_ge
  set g : ℂ := 1 - ((z + z⁻¹) / 2) ^ (2 * b)
  have h1_sub_g : ‖1 - g‖ ≤ Real.exp (-((b : ℝ) / κ ^ 2)) := by
    have hsub : 1 - g = ((z + z⁻¹) / 2) ^ (2 * b) := by simp [g]
    rw [hsub, norm_pow, pow_mul]
    have hpyth : ‖(z + z⁻¹) / 2‖ ^ 2 + ‖(z - z⁻¹) / (2 * Complex.I)‖ ^ 2 = 1 := by
      have hz_inv : z⁻¹ = star z := by
        have hmul : z * star z = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
        exact inv_eq_of_mul_eq_one_right hmul
      have hre : (z + z⁻¹) / 2 = (z.re : ℂ) := by
        rw [hz_inv, Complex.star_def, Complex.add_conj]; push_cast; ring
      have him : (z - z⁻¹) / (2 * Complex.I) = (z.im : ℂ) := by
        rw [hz_inv, Complex.star_def, Complex.sub_conj]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        push_cast; field_simp [hI]
      rw [hre, him, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      have hns := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hz, one_pow] at hns
      nlinarith
    have hcos_le : ‖(z + z⁻¹) / 2‖ ^ 2 ≤ 1 - 1 / κ ^ 2 := by
      have hsq : (1 / κ) ^ 2 ≤ ‖(z - z⁻¹) / (2 * Complex.I)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin 2
      rw [div_pow, one_pow] at hsq
      linarith
    have h1_exp : ‖(z + z⁻¹) / 2‖ ^ 2 ≤ Real.exp (-(1 / κ ^ 2)) := by
      have := Real.add_one_le_exp (-(1 / κ ^ 2))
      linarith
    calc
      (‖(z + z⁻¹) / 2‖ ^ 2) ^ b
          ≤ (Real.exp (-(1 / κ ^ 2))) ^ b := pow_le_pow_left₀ (sq_nonneg _) h1_exp b
      _ = Real.exp (-((b : ℝ) / κ ^ 2)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hbinom : ‖g - h‖ ≤ 4 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ))) :=
    binomial_truncation_bound hb' hbb' hz
  have h1h : ‖1 - h‖ ≤
      Real.exp (-((b : ℝ) / κ ^ 2)) + 4 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ))) := by
    have hsplit : 1 - h = (1 - g) + (g - h) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1_sub_g hbinom)
  have hterm1 : Real.exp (-((b : ℝ) / κ ^ 2)) ≤ min 1 (ε / 2) := by
    rw [le_min_iff]
    refine ⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)), ?_⟩
    have hlog : Real.log (2 / ε) ≤ (b : ℝ) / κ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hκ_pos)).mpr (by linarith)
    calc
      Real.exp (-((b : ℝ) / κ ^ 2))
          ≤ Real.exp (-Real.log (2 / ε)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = (Real.exp (Real.log (2 / ε)))⁻¹ := Real.exp_neg _
      _ = (2 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = ε / 2 := by field_simp [ne_of_gt hε]
  have hterm2 : 4 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ))) ≤ min 4 (ε / 2) := by
    rw [le_min_iff]
    refine ⟨by have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity :
        (0 : ℝ) ≤ (b' : ℝ) ^ 2 / (b : ℝ))); linarith, ?_⟩
    by_cases hε8 : ε ≤ 8
    · have hlog_nonneg : 0 ≤ Real.log (8 / ε) :=
        Real.log_nonneg ((one_le_div hε).mpr hε8)
      have hb'_sq' : (b : ℝ) * Real.log (8 / ε) ≤ (b' : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb'_sq 2
        rwa [Real.sq_sqrt (mul_nonneg hb_pos.le hlog_nonneg)] at hsq
      have hlog : Real.log (8 / ε) ≤ (b' : ℝ) ^ 2 / (b : ℝ) :=
        (le_div_iff₀ hb_pos).mpr (by linarith)
      calc
        4 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ)))
            ≤ 4 * Real.exp (-Real.log (8 / ε)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) (by norm_num)
        _ = 4 * (Real.exp (Real.log (8 / ε)))⁻¹ := by rw [Real.exp_neg]
        _ = 4 * (8 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / 2 := by field_simp [ne_of_gt hε]; ring
    · push Not at hε8
      have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity :
        (0 : ℝ) ≤ (b' : ℝ) ^ 2 / (b : ℝ)))
      linarith
  have hsum_le_eps :
      Real.exp (-((b : ℝ) / κ ^ 2)) + 4 * Real.exp (-((b' : ℝ) ^ 2 / (b : ℝ))) ≤ ε := by
    have h1 := (le_min_iff.mp hterm1).2
    have h2 := (le_min_iff.mp hterm2).2
    linarith
  calc
    ‖2 * Complex.I / ((κ : ℂ) * (z - z⁻¹))‖ * ‖1 - h‖
        ≤ 1 * ‖1 - h‖ := mul_le_mul_of_nonneg_right hpref_le (norm_nonneg _)
    _ = ‖1 - h‖ := one_mul _
    _ ≤ ε := h1h.trans hsum_le_eps

/-- **Lemma 6 Uniform Bound (`main.tex:1230`)**:
For every $\kappa > 0$, $b \ge b' \ge 1$, and every $z \in U(1)$ (including $z = \pm 1$),
$|f(z)| \le 2 b' / \kappa$. -/
theorem approx_inverse_uniform_bound {κ : ℝ} (hκ : 0 < κ) {b b' : ℕ} (hbb' : b' ≤ b)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖evalC z (approxInverseLaurent κ b b')‖ ≤ 2 * (b' : ℝ) / κ := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [approxInverseLaurent, evalC_mul hz0, evalC_C, evalC_sum, norm_mul, norm_div, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_mul, norm_pow,
    Complex.norm_ofNat, Complex.norm_of_nonneg hκ.le]
  have hcheb_norm : ∀ k : ℕ, ‖evalC z (chebyshevDivTerm k)‖ ≤ (k : ℝ) := by
    intro k
    rw [chebyshevDivTerm, evalC_sum]
    calc
      ‖∑ j ∈ Finset.range k, evalC z (LaurentPolynomial.T ((k : ℤ) - 1 - 2 * j))‖
          ≤ ∑ j ∈ Finset.range k, ‖evalC z (LaurentPolynomial.T ((k : ℤ) - 1 - 2 * j))‖ :=
            norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range k, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [evalC_T, norm_zpow, hz, one_zpow]
      _ = (k : ℝ) := by simp
  have hsum_choose_half :
      2 * (∑ k ∈ Finset.Icc 1 b', (Nat.choose (2 * b) (b + k) : ℝ)) ≤ (2 : ℝ) ^ (2 * b) := by
    have hnat : 2 * (∑ k ∈ Finset.Icc 1 b', Nat.choose (2 * b) (b + k)) ≤ 2 ^ (2 * b) := by
      have hpos : (∑ k ∈ Finset.Icc 1 b', Nat.choose (2 * b) (b + k)) =
          ∑ j ∈ (Finset.Icc 1 b').image (fun k ↦ b + k), Nat.choose (2 * b) j := by
        rw [Finset.sum_image (fun a _ c _ h ↦ by omega)]
      have hneg : (∑ k ∈ Finset.Icc 1 b', Nat.choose (2 * b) (b + k)) =
          ∑ j ∈ (Finset.Icc 1 b').image (fun k ↦ b - k), Nat.choose (2 * b) j := by
        rw [Finset.sum_image (fun a ha c hc h ↦ by
          have ha' := (Finset.mem_Icc.mp ha).2
          have hc' := (Finset.mem_Icc.mp hc).2
          omega)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := (Finset.mem_Icc.mp hk).2
        have hsub : 2 * b - (b + k) = b - k := by omega
        rw [← hsub, Nat.choose_symm (by omega)]
      have hdisj : Disjoint
          ((Finset.Icc 1 b').image (fun k ↦ b + k))
          ((Finset.Icc 1 b').image (fun k ↦ b - k)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hj1
        obtain ⟨k₂, hk₂, h⟩ := Finset.mem_image.mp hj2
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      have hsub : ((Finset.Icc 1 b').image (fun k ↦ b + k)) ∪
          ((Finset.Icc 1 b').image (fun k ↦ b - k)) ⊆ Finset.range (2 * b + 1) := by
        intro j hj
        rw [Finset.mem_range]
        rcases Finset.mem_union.mp hj with h1 | h2
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
          have := (Finset.mem_Icc.mp hk).2; omega
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
          omega
      rw [two_mul]
      calc
        (∑ k ∈ Finset.Icc 1 b', Nat.choose (2 * b) (b + k)) +
            (∑ k ∈ Finset.Icc 1 b', Nat.choose (2 * b) (b + k))
            = (∑ j ∈ (Finset.Icc 1 b').image (fun k ↦ b + k), Nat.choose (2 * b) j) +
              (∑ j ∈ (Finset.Icc 1 b').image (fun k ↦ b - k), Nat.choose (2 * b) j) :=
              congrArg₂ (· + ·) hpos hneg
        _ = ∑ j ∈ ((Finset.Icc 1 b').image (fun k ↦ b + k)) ∪
              ((Finset.Icc 1 b').image (fun k ↦ b - k)), Nat.choose (2 * b) j :=
              (Finset.sum_union hdisj).symm
        _ ≤ ∑ j ∈ Finset.range (2 * b + 1), Nat.choose (2 * b) j := Finset.sum_le_sum_of_subset hsub
        _ = 2 ^ (2 * b) := Nat.sum_range_choose (2 * b)
    exact_mod_cast hnat
  calc
    (2 : ℝ) / ((2 : ℝ) ^ (2 * b) * κ) *
        ‖∑ k ∈ Finset.Icc 1 b',
          evalC z (LaurentPolynomial.C ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
            (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ))) *
            chebyshevDivTerm k)‖
        ≤ (2 : ℝ) / ((2 : ℝ) ^ (2 * b) * κ) *
          ∑ k ∈ Finset.Icc 1 b',
            ‖evalC z (LaurentPolynomial.C ((Nat.choose (2 * b) (b + k) : ℝ) : ℂ) *
              (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-(k : ℤ))) *
              chebyshevDivTerm k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (2 : ℝ) / ((2 : ℝ) ^ (2 * b) * κ) *
          ∑ k ∈ Finset.Icc 1 b', (Nat.choose (2 * b) (b + k) : ℝ) * (2 * (b' : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
          rw [evalC_mul hz0, evalC_mul hz0, evalC_C, evalC_sub, evalC_T, evalC_T,
            norm_mul, norm_mul, Complex.norm_of_nonneg (Nat.cast_nonneg _)]
          have hdiff_le : ‖z ^ (k : ℤ) - z ^ (-(k : ℤ))‖ ≤ 2 := by
            calc
              ‖z ^ (k : ℤ) - z ^ (-(k : ℤ))‖
                  ≤ ‖z ^ (k : ℤ)‖ + ‖z ^ (-(k : ℤ))‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_zpow, norm_zpow, hz, one_zpow, one_zpow]; norm_num
          have hk_le : (k : ℝ) ≤ (b' : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
          have hcheb_le : ‖evalC z (chebyshevDivTerm k)‖ ≤ (b' : ℝ) :=
            (hcheb_norm k).trans hk_le
          have hprod_le : ‖z ^ (k : ℤ) - z ^ (-(k : ℤ))‖ * ‖evalC z (chebyshevDivTerm k)‖ ≤
              2 * (b' : ℝ) :=
            mul_le_mul hdiff_le hcheb_le (norm_nonneg _) zero_le_two
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
    _ = (2 * (b' : ℝ) / κ) *
          ((2 * ∑ k ∈ Finset.Icc 1 b', (Nat.choose (2 * b) (b + k) : ℝ)) / (2 : ℝ) ^ (2 * b)) := by
          rw [← Finset.sum_mul]
          have h2ne : (2 : ℝ) ^ (2 * b) ≠ 0 := by positivity
          field_simp [ne_of_gt hκ, h2ne]
    _ ≤ (2 * (b' : ℝ) / κ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (div_le_one (by positivity)).mpr hsum_choose_half
    _ = 2 * (b' : ℝ) / κ := mul_one _

end Papers.arxiv_1806_10236
