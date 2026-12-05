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

public import Papers.arxiv_1806_10236.Laurent

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Complementing Laurent Polynomials (Lemma 4 of `arXiv:1806.10236`)

This module formalizes Section 3.2, Lemma 4 (, `main.tex:441–509`)
and the even-exponent root-finding reduction of Section 5 (`main.tex:1145–1156`) of Jeongwan
Haah, *Product Decomposition of Periodic Functions in Quantum Signal Processing*
(`arXiv:1806.10236`):

- `shiftPoly`: shifting a Laurent polynomial $p$ of degree $n'$ to the ordinary polynomial
  $z^{n'} p(z) \in \mathbb{C}[X]$ of degree $2n'$;
- `innerRoots`: the multiset $\mathcal{D}$ of roots of $z^{n'} p(z)$ inside the open unit disk
  (`eq:innerRoots`);
- `fejerRieszFactor`: the balanced factor
  $e(z) = z^{-\lfloor n'/2 \rfloor} \prod_{r \in \mathcal{D}} (z - r)$ (`eq:ez`);
- `fejer_riesz_factorization`: every real reciprocal Laurent polynomial $p$ positive on $U(1)$
  factors as $p(z) = \alpha e(z) e(1/z)$ with $\alpha > 0$, $e$ real, and
  $\deg e \le \lceil n'/2 \rceil$;
- `exists_complementing_polynomials`: Lemma 4 (`lem:complementing`), constructing pure
  real-on-circle $c(z) = c_+(z)$ and $d(z) = i d_-(z)$ of degree $\le n$ with
  $a^2 + b^2 + c^2 + d^2 = 1$;
- `even_exponent_fejer_riesz`: the Section 5 reduction $g(z^2) = 1 - a(z)^2 - b(z)^2$ with
  $e(z) = \prod_{c \in \mathcal{D}_g} (z - c z^{-1})$.
-/

public section

namespace Papers.arxiv_1806_10236

open scoped ComplexConjugate
open LaurentPolynomial

/-- Helper: integer coefficient of `Polynomial.toLaurent f`. -/
private theorem coeff_toLaurent_int (f : Polynomial ℂ) (m : ℤ) :
    f.toLaurent.coeff m =
      match m with
      | Int.ofNat k => f.coeff k
      | Int.negSucc _ => 0 := by
  have h := congr_fun (congr_arg DFunLike.coe (LaurentPolynomial.coeff_toLaurent f)) m
  change f.toLaurent.coeff m = _ at h
  rw [h]
  cases m with
  | ofNat k =>
    change (AddMonoidAlgebra.coeff f).mapDomain Nat.castEmbedding (Nat.castEmbedding k) = f.coeff k
    rw [← Finsupp.embDomain_eq_mapDomain]
    exact Finsupp.embDomain_apply_self Nat.castEmbedding (AddMonoidAlgebra.coeff f) k
  | negSucc k =>
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨r, hr⟩
    simp only [Nat.castEmbedding_apply] at hr
    omega

/-- Helper: coefficient of a finite sum of Laurent polynomials. -/
private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[T;T⁻¹]) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).coeff k + (∑ i ∈ s, f i).coeff k = _
    rw [ih]

/-- The ordinary polynomial $P(X) = \sum_{k=0}^{2n'} p_{k-n'} X^k$ representing $z^{n'} p(z)$
when $p$ has symmetric Laurent degree $\le n'$. -/
noncomputable def shiftPoly (n' : ℕ) (p : ℂ[T;T⁻¹]) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (2 * n' + 1), Polynomial.C (p.coeff ((k : ℤ) - n')) * Polynomial.X ^ k

/-- Coefficient formula for `shiftPoly`. -/
theorem coeff_shiftPoly (n' : ℕ) (p : ℂ[T;T⁻¹]) (k : ℕ) :
    (shiftPoly n' p).coeff k =
      if k < 2 * n' + 1 then p.coeff ((k : ℤ) - n') else 0 := by
  rw [shiftPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbk
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    refine ite_eq_right_iff.mpr fun hkb ↦ ?_
    subst hkb
    exact absurd (Finset.mem_range.mp hb) hk

/-- Embedding `shiftPoly n' p` into Laurent polynomials yields $T^{n'} p$. -/
theorem toLaurent_shiftPoly {n' : ℕ} {p : ℂ[T;T⁻¹]} (hdeg : HasLaurentDegreeLe n' p) :
    (shiftPoly n' p).toLaurent = LaurentPolynomial.T (n' : ℤ) * p := by
  ext m
  rw [coeff_toLaurent_int, LaurentPolynomial.coeff_T_mul]
  cases m with
  | ofNat k =>
    dsimp only
    rw [coeff_shiftPoly]
    split_ifs with hk
    · rfl
    · have hgt : (n' : ℤ) < |((k : ℤ) - (n' : ℤ))| := by
        rw [abs_of_nonneg (by omega)]
        omega
      exact (hdeg.coeff_eq_zero hgt).symm
  | negSucc k =>
    dsimp only
    have hgt : (n' : ℤ) < |Int.negSucc k - (n' : ℤ)| := by
      rw [Int.negSucc_eq, abs_of_neg (by omega)]
      omega
    exact (hdeg.coeff_eq_zero hgt).symm

/-- Evaluation of `shiftPoly n' p` at $z \neq 0$ equals $z^{n'} p(z)$. -/
theorem eval_shiftPoly {n' : ℕ} {p : ℂ[T;T⁻¹]} (hdeg : HasLaurentDegreeLe n' p)
    {z : ℂ} (hz : z ≠ 0) :
    (shiftPoly n' p).eval z = z ^ n' * evalC z p := by
  rw [← evalC_toLaurent hz, toLaurent_shiftPoly hdeg, evalC_mul hz, evalC_T, zpow_natCast]

/-- `shiftPoly n' p` has `natDegree = 2 * n'` whenever $p_{n'} \neq 0$. -/
theorem natDegree_shiftPoly {n' : ℕ} {p : ℂ[T;T⁻¹]} (hne : p.coeff n' ≠ 0) :
    (shiftPoly n' p).natDegree = 2 * n' := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_shiftPoly]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_shiftPoly, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    have hsub : ((2 * n' : ℕ) : ℤ) - (n' : ℤ) = (n' : ℤ) := by omega
    rwa [hsub]

/-- Leading coefficient of `shiftPoly n' p`. -/
theorem leadingCoeff_shiftPoly {n' : ℕ} {p : ℂ[T;T⁻¹]} (hne : p.coeff n' ≠ 0) :
    (shiftPoly n' p).leadingCoeff = p.coeff n' := by
  rw [Polynomial.leadingCoeff, natDegree_shiftPoly hne, coeff_shiftPoly,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  congr 1
  omega

/-- Constant term of `shiftPoly n' p` is $p_{-n'}$. -/
theorem eval_zero_shiftPoly (n' : ℕ) (p : ℂ[T;T⁻¹]) :
    (shiftPoly n' p).eval 0 = p.coeff (-(n' : ℤ)) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_shiftPoly,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  simp

/-- `shiftPoly n' p` is preserved by coefficient-wise complex conjugation when $p$ is real. -/
theorem map_starRingEnd_shiftPoly {n' : ℕ} {p : ℂ[T;T⁻¹]} (hreal : IsRealLaurent p) :
    (shiftPoly n' p).map (starRingEnd ℂ) = shiftPoly n' p := by
  ext k
  rw [Polynomial.coeff_map, coeff_shiftPoly]
  split_ifs with hk
  · exact Complex.conj_eq_iff_im.mpr (hreal.im_coeff _)
  · exact map_zero _

/-- Helper: distributing `T 1` across a multiset product in $\mathbb{C}[T, T^{-1}]$. -/
private theorem T_card_mul_prod_map {α : Type*} (s : Multiset α) (f : α → ℂ[T;T⁻¹]) :
    LaurentPolynomial.T (s.card : ℤ) * (s.map f).prod =
      (s.map fun r ↦ LaurentPolynomial.T 1 * f r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
      Multiset.prod_cons]
    calc
      LaurentPolynomial.T ((s.card : ℤ) + 1) * (f a * (s.map f).prod)
          = (LaurentPolynomial.T 1 * f a) *
              (LaurentPolynomial.T (s.card : ℤ) * (s.map f).prod) := by
            rw [LaurentPolynomial.T_add]; ring
      _ = (LaurentPolynomial.T 1 * f a) * (s.map fun r ↦ LaurentPolynomial.T 1 * f r).prod := by
            rw [ih]

/-- Helper: factoring scalar constants out of a multiset product. -/
private theorem prod_map_C_mul {α : Type*} (s : Multiset α)
    (c : α → ℂ) (g : α → ℂ[T;T⁻¹]) :
    (s.map fun r ↦ LaurentPolynomial.C (c r) * g r).prod =
      LaurentPolynomial.C (s.map c).prod * (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, ih]
    ring

/-- Helper: `toLaurent` of a multiset product of linear factors. -/
private theorem toLaurent_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).toLaurent =
      (s.map fun r ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
      Polynomial.toLaurent_X, Polynomial.toLaurent_C, ih]

/-- Helper: `invert` of a multiset product of linear factors. -/
private theorem invert_prod_T_sub_C (s : Multiset ℂ) :
    LaurentPolynomial.invert ((s.map fun r ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C r).prod) =
      (s.map fun r ↦ LaurentPolynomial.T (-1) - LaurentPolynomial.C r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
      LaurentPolynomial.invert_T, LaurentPolynomial.invert_C, ih]

/-- Helper: `Polynomial.map (starRingEnd ℂ)` on a multiset product of linear factors. -/
private theorem map_starRingEnd_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).map (starRingEnd ℂ) =
      ((s.map (starRingEnd ℂ)).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, ih]

/-- Helper: `natDegree` of a multiset product of monic linear factors. -/
private theorem natDegree_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hmonic : ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).Monic := by
      apply Polynomial.monic_multiset_prod_of_monic
      intro r _
      exact Polynomial.monic_X_sub_C r
    have hmonic1 : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [Polynomial.natDegree_mul hmonic1.ne_zero hmonic.ne_zero,
      Polynomial.natDegree_X_sub_C, ih, add_comm]

/-- Helper: roots of a nonzero scalar multiple of a multiset product of linear factors. -/
private theorem roots_C_mul_prod_X_sub_C {c : ℂ} (hc : c ≠ 0) (s : Multiset ℂ) :
    (Polynomial.C c * (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).roots = s := by
  rw [Polynomial.roots_C_mul _ hc]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hmonic : ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).Monic := by
      apply Polynomial.monic_multiset_prod_of_monic
      intro r _
      exact Polynomial.monic_X_sub_C r
    have hne : (Polynomial.X - Polynomial.C a) *
        (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod ≠ 0 :=
      mul_ne_zero (Polynomial.monic_X_sub_C a).ne_zero hmonic.ne_zero
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, ih]
    simp

/-- Helper: a multiset product of nonzero complex numbers is nonzero. -/
private theorem multiset_prod_ne_zero {s : Multiset ℂ} (hs : ∀ x ∈ s, x ≠ 0) : s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

/-- The multiset $\mathcal{D}$ of roots of $z^{n'} p(z)$ inside the open unit disk
(`eq:innerRoots`, `main.tex:473`). -/
noncomputable def innerRoots (n' : ℕ) (p : ℂ[T;T⁻¹]) : Multiset ℂ :=
  (shiftPoly n' p).roots.filter fun r ↦ ‖r‖ < 1

/-- The balanced Fejér–Riesz factor $e(z) = z^{-\lfloor n'/2 \rfloor} \prod_{r \in \mathcal{D}}
(z - r)$ (`eq:ez`, `main.tex:479`). -/
noncomputable def fejerRieszFactor (n' : ℕ) (p : ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.T (-((n' / 2 : ℕ) : ℤ)) *
    (((innerRoots n' p).map fun r ↦ Polynomial.X - Polynomial.C r).prod).toLaurent

/-- Helper: `HasLaurentDegreeLe` for `T (-k) * E.toLaurent` when `E.natDegree ≤ m`. -/
private theorem hasLaurentDegreeLe_T_neg_mul_toLaurent {E : Polynomial ℂ} {m k d : ℕ}
    (hE : E.natDegree ≤ m) (hk : k ≤ d) (hmk : m ≤ k + d) :
    HasLaurentDegreeLe d (LaurentPolynomial.T (-(k : ℤ)) * E.toLaurent) := by
  rw [hasLaurentDegreeLe_iff]
  intro j hj
  rw [LaurentPolynomial.coeff_T_mul, coeff_toLaurent_int]
  have hsub : j - -(k : ℤ) = j + k := by omega
  rw [hsub]
  cases hjk : (j + (k : ℤ)) with
  | negSucc _ => rfl
  | ofNat r =>
    dsimp only
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hr : m < r := by
      simp only [Int.ofNat_eq_natCast] at hjk
      have hjpos : (d : ℤ) < j ∨ (d : ℤ) < -j := lt_abs.mp hj
      rcases hjpos with h1 | h2 <;> omega
    exact lt_of_le_of_lt hE hr

/-- Helper: `laurentConj` of `T j` is `T j`. -/
private theorem laurentConj_T (j : ℤ) :
    laurentConj (LaurentPolynomial.T j) = LaurentPolynomial.T j := by
  ext l
  rw [coeff_laurentConj]
  have hT : (LaurentPolynomial.T j : ℂ[T;T⁻¹]) = AddMonoidAlgebra.single j 1 := by
    rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
  rw [hT, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

/-- Helper: `laurentConj` of `C x` is `C (star x)`. -/
private theorem laurentConj_C (x : ℂ) :
    laurentConj (LaurentPolynomial.C x) = LaurentPolynomial.C (starRingEnd ℂ x) := by
  ext l
  rw [coeff_laurentConj, ← LaurentPolynomial.single_eq_C, ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- **Fejér–Riesz Factorization** (`main.tex:465–505`): every real reciprocal Laurent polynomial
$p$ of exact degree $n'$ that is strictly positive on $U(1)$ factors as
$p(z) = \alpha e(z) e(1/z)$ where $e = \mathrm{fejerRieszFactor}\; n'\; p$ is real of degree
$\le \lceil n'/2 \rceil$, $\alpha > 0$, and the inner root multiset $\mathcal{D}$ has cardinality
$n'$ and is closed under complex conjugation. -/
theorem fejer_riesz_factorization {n' : ℕ} {p : ℂ[T;T⁻¹]}
    (hreal : IsRealLaurent p) (hrec : IsReciprocal p) (hdeg : HasLaurentDegree n' p)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (evalC z p).re) :
    (innerRoots n' p).card = n' ∧
    (innerRoots n' p).map (starRingEnd ℂ) = innerRoots n' p ∧
    IsRealLaurent (fejerRieszFactor n' p) ∧
    HasLaurentDegreeLe ((n' + 1) / 2) (fejerRieszFactor n' p) ∧
    ∃ α : ℝ, 0 < α ∧
      p = LaurentPolynomial.C (α : ℂ) * fejerRieszFactor n' p *
        LaurentPolynomial.invert (fejerRieszFactor n' p) := by
  have hreal_circle : IsRealOnCircle p := isRealOnCircle_of_isReal_of_isReciprocal hreal hrec
  have hlead_ne : p.coeff n' ≠ 0 := by
    rcases hdeg.leading_ne_zero with h | h
    · exact h
    · have hcoeff := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff n') hrec.invert_eq
      rw [LaurentPolynomial.invert_apply] at hcoeff
      rwa [← hcoeff]
  set P : Polynomial ℂ := shiftPoly n' p
  have hP_toL : P.toLaurent = LaurentPolynomial.T (n' : ℤ) * p :=
    toLaurent_shiftPoly hdeg.degreeLe
  have hP_deg : P.natDegree = 2 * n' := natDegree_shiftPoly hlead_ne
  have hP_lead : P.leadingCoeff = p.coeff n' := leadingCoeff_shiftPoly hlead_ne
  have hP_zero : P.eval 0 ≠ 0 := by
    rw [eval_zero_shiftPoly]
    have hcoeff := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff n') hrec.invert_eq
    rw [LaurentPolynomial.invert_apply] at hcoeff
    rwa [hcoeff]
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hP_card : P.roots.card = 2 * n' := by
    rw [Polynomial.splits_iff_card_roots.mp hP_splits, hP_deg]
  have hP_fact : Polynomial.C (p.coeff n') *
      (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod = P := by
    rw [← hP_lead]
    exact Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hP_card, hP_deg])
  have hroots_ne_zero : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    exact hP_zero (Polynomial.isRoot_of_mem_roots hr)
  have hroots_norm_ne_one : ∀ r ∈ P.roots, ‖r‖ ≠ 1 := by
    intro r hr hnorm
    have hr0 : r ≠ 0 := hroots_ne_zero r hr
    have hev : P.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [eval_shiftPoly hdeg.degreeLe hr0] at hev
    have hp0 : evalC r p = 0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero n' hr0)
    have hgt := hpos r hnorm
    rw [hp0, Complex.zero_re] at hgt
    exact lt_irrefl 0 hgt
  have hL1 : P.toLaurent = LaurentPolynomial.C (p.coeff n') *
      (P.roots.map fun r ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C r).prod := by
    conv_lhs => rw [← hP_fact]
    rw [map_mul, Polynomial.toLaurent_C, toLaurent_prod_X_sub_C]
  -- Show `P.roots.map (·⁻¹) = P.roots` via Laurent inversion
  have hroots_inv : P.roots.map (·⁻¹) = P.roots := by
    have hinvL : LaurentPolynomial.invert P.toLaurent =
        LaurentPolynomial.T (-(n' : ℤ)) * p := by
      rw [hP_toL, map_mul, LaurentPolynomial.invert_T, hrec.invert_eq]
    have hT2 : LaurentPolynomial.T ((2 * n' : ℕ) : ℤ) * LaurentPolynomial.invert P.toLaurent =
        P.toLaurent := by
      rw [hinvL, ← mul_assoc, ← LaurentPolynomial.T_add, hP_toL]
      congr 2
      omega
    have hprod_id : (P.roots.map fun r ↦
          LaurentPolynomial.T 1 * (LaurentPolynomial.T (-1) - LaurentPolynomial.C r)).prod =
        (P.roots.map fun r ↦
          LaurentPolynomial.C (-r) * (LaurentPolynomial.T 1 - LaurentPolynomial.C r⁻¹)).prod := by
      congr 1
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := hroots_ne_zero r hr
      rw [mul_sub, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hr0, map_neg, map_neg, map_one]
      ring
    have hL2 : P.toLaurent =
        (Polynomial.C (p.coeff n' * (P.roots.map (-·)).prod) *
          ((P.roots.map (·⁻¹)).map fun s ↦ Polynomial.X - Polynomial.C s).prod).toLaurent := by
      rw [← hT2, hL1, map_mul, LaurentPolynomial.invert_C, invert_prod_T_sub_C]
      calc
        LaurentPolynomial.T ((2 * n' : ℕ) : ℤ) *
            (LaurentPolynomial.C (p.coeff n') *
              (P.roots.map fun r ↦ LaurentPolynomial.T (-1) - LaurentPolynomial.C r).prod)
            = LaurentPolynomial.C (p.coeff n') *
              (LaurentPolynomial.T (P.roots.card : ℤ) *
                (P.roots.map fun r ↦ LaurentPolynomial.T (-1) - LaurentPolynomial.C r).prod) := by
              rw [hP_card]; ring
        _ = LaurentPolynomial.C (p.coeff n') *
              (P.roots.map fun r ↦
                LaurentPolynomial.T 1 *
                  (LaurentPolynomial.T (-1) - LaurentPolynomial.C r)).prod := by
              rw [T_card_mul_prod_map]
        _ = LaurentPolynomial.C (p.coeff n') *
              (LaurentPolynomial.C (P.roots.map (-·)).prod *
                (P.roots.map fun r ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C r⁻¹).prod) := by
              rw [hprod_id, prod_map_C_mul]
        _ = LaurentPolynomial.C (p.coeff n' * (P.roots.map (-·)).prod) *
              ((P.roots.map (·⁻¹)).map fun s ↦
                LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod := by
              rw [← mul_assoc, ← map_mul, Multiset.map_map]; rfl
        _ = (Polynomial.C (p.coeff n' * (P.roots.map (-·)).prod) *
              ((P.roots.map (·⁻¹)).map fun s ↦ Polynomial.X - Polynomial.C s).prod).toLaurent := by
              symm
              rw [map_mul, Polynomial.toLaurent_C, toLaurent_prod_X_sub_C]
    have hP_eq : P = Polynomial.C (p.coeff n' * (P.roots.map (-·)).prod) *
        ((P.roots.map (·⁻¹)).map fun s ↦ Polynomial.X - Polynomial.C s).prod :=
      (Polynomial.toLaurent_inj _ _).mp hL2
    have hprod_ne : (P.roots.map (-·)).prod ≠ 0 := by
      apply multiset_prod_ne_zero
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact neg_ne_zero.mpr (hroots_ne_zero r hr)
    have hc_ne : p.coeff n' * (P.roots.map (-·)).prod ≠ 0 := mul_ne_zero hlead_ne hprod_ne
    have hroots_eq := congr_arg Polynomial.roots hP_eq
    rw [roots_C_mul_prod_X_sub_C hc_ne] at hroots_eq
    exact hroots_eq.symm
  -- Partition `P.roots = 𝒟 + 𝒪` with `𝒪 = 𝒟.map (·⁻¹)`
  set 𝒟 : Multiset ℂ := innerRoots n' p
  set 𝒪 : Multiset ℂ := P.roots.filter fun r ↦ 1 < ‖r‖
  have hpart : 𝒟 + 𝒪 = P.roots := by
    have hnot : P.roots.filter (fun r ↦ ¬(‖r‖ < 1)) = 𝒪 := by
      refine Multiset.filter_congr fun r hr ↦ ?_
      have hne1 := hroots_norm_ne_one r hr
      constructor
      · intro hge
        exact lt_of_le_of_ne (not_lt.mp hge) hne1.symm
      · intro hgt
        exact not_lt.mpr hgt.le
    rw [← hnot]
    exact Multiset.filter_add_not (fun r : ℂ ↦ ‖r‖ < 1) P.roots
  have hO_eq : 𝒪 = 𝒟.map (·⁻¹) := by
    have h1 : 𝒪 = (P.roots.map (·⁻¹)).filter (fun s ↦ 1 < ‖s‖) := by
      rw [hroots_inv]
    rw [h1, Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun r hr ↦ ?_
    have hr0 : 0 < ‖r‖ := norm_pos_iff.mpr (hroots_ne_zero r hr)
    simp only [Function.comp_apply, norm_inv]
    exact one_lt_inv_iff₀.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hr0, h⟩⟩
  have hD_card : 𝒟.card = n' := by
    have hsum : 𝒟.card + 𝒪.card = 2 * n' := by
      rw [← Multiset.card_add, hpart, hP_card]
    rw [hO_eq, Multiset.card_map] at hsum
    omega
  -- Conjugate closure of `𝒟`
  have hroots_conj : P.roots.map (starRingEnd ℂ) = P.roots := by
    rw [← hP_splits.roots_map (starRingEnd ℂ), map_starRingEnd_shiftPoly hreal]
  have hD_conj : 𝒟.map (starRingEnd ℂ) = 𝒟 := by
    have hfilt : 𝒟 = (P.roots.map (starRingEnd ℂ)).filter (fun s ↦ ‖s‖ < 1) := by
      dsimp only [𝒟, innerRoots]
      rw [hroots_conj]
    conv_rhs => rw [hfilt]
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun r _ ↦ ?_
    simp [Function.comp_apply]
  -- Reality and degree bound of `fejerRieszFactor n' p`
  set E : Polynomial ℂ := (𝒟.map fun r ↦ Polynomial.X - Polynomial.C r).prod
  have hE_real : E.map (starRingEnd ℂ) = E := by
    rw [map_starRingEnd_prod_X_sub_C, hD_conj]
  have he_real : IsRealLaurent (fejerRieszFactor n' p) := by
    rw [isRealLaurent_iff]
    intro k
    rw [fejerRieszFactor, LaurentPolynomial.coeff_T_mul, coeff_toLaurent_int]
    cases hsub : (k - -((n' / 2 : ℕ) : ℤ)) with
    | negSucc _ => simp
    | ofNat m =>
      have hcm := congr_arg (fun Q : Polynomial ℂ ↦ Q.coeff m) hE_real
      rw [Polynomial.coeff_map] at hcm
      exact Complex.conj_eq_iff_im.mp hcm
  have he_deg : HasLaurentDegreeLe ((n' + 1) / 2) (fejerRieszFactor n' p) := by
    apply hasLaurentDegreeLe_T_neg_mul_toLaurent (m := n')
    · rw [natDegree_prod_X_sub_C, hD_card]
    · omega
    · omega
  -- Exact algebraic factorization `e * invert e = C c * p`
  have hD_ne_zero : ∀ r ∈ 𝒟, r ≠ 0 :=
    fun r hr ↦ hroots_ne_zero r (Multiset.mem_of_mem_filter hr)
  have hD_prod_ne : (𝒟.map (-·)).prod ≠ 0 := by
    apply multiset_prod_ne_zero
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact neg_ne_zero.mpr (hD_ne_zero r hr)
  have hprod_D : (𝒟.map fun r ↦
        LaurentPolynomial.T 1 * (LaurentPolynomial.T (-1) - LaurentPolynomial.C r)).prod =
      (𝒟.map fun r ↦
        LaurentPolynomial.C (-r) * (LaurentPolynomial.T 1 - LaurentPolynomial.C r⁻¹)).prod := by
    congr 1
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ 0 := hD_ne_zero r hr
    rw [mul_sub, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hr0, map_neg, map_neg, map_one]
    ring
  have he_inv_e : fejerRieszFactor n' p * LaurentPolynomial.invert (fejerRieszFactor n' p) =
      LaurentPolynomial.C ((𝒟.map (-·)).prod * (p.coeff n')⁻¹) * p := by
    have hcancel : fejerRieszFactor n' p * LaurentPolynomial.invert (fejerRieszFactor n' p) =
        E.toLaurent * LaurentPolynomial.invert E.toLaurent := by
      rw [fejerRieszFactor, map_mul, LaurentPolynomial.invert_T]
      calc
        LaurentPolynomial.T (-((n' / 2 : ℕ) : ℤ)) * E.toLaurent *
            (LaurentPolynomial.T (-(-((n' / 2 : ℕ) : ℤ))) * LaurentPolynomial.invert E.toLaurent)
            = (LaurentPolynomial.T (-((n' / 2 : ℕ) : ℤ)) *
                LaurentPolynomial.T (-(-((n' / 2 : ℕ) : ℤ)))) *
              (E.toLaurent * LaurentPolynomial.invert E.toLaurent) := by ring
        _ = E.toLaurent * LaurentPolynomial.invert E.toLaurent := by
              rw [← LaurentPolynomial.T_add, neg_neg, neg_add_cancel, LaurentPolynomial.T_zero,
                one_mul]
    rw [hcancel]
    have hinvE : LaurentPolynomial.invert E.toLaurent =
        LaurentPolynomial.T (-(n' : ℤ)) * LaurentPolynomial.C (𝒟.map (-·)).prod *
          (𝒪.map fun s ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod := by
      rw [toLaurent_prod_X_sub_C, invert_prod_T_sub_C]
      calc
        (𝒟.map fun r ↦ LaurentPolynomial.T (-1) - LaurentPolynomial.C r).prod
            = LaurentPolynomial.T (-(n' : ℤ)) *
              (LaurentPolynomial.T (𝒟.card : ℤ) *
                (𝒟.map fun r ↦ LaurentPolynomial.T (-1) - LaurentPolynomial.C r).prod) := by
              rw [hD_card, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
                LaurentPolynomial.T_zero, one_mul]
        _ = LaurentPolynomial.T (-(n' : ℤ)) *
              (𝒟.map fun r ↦
                LaurentPolynomial.T 1 *
                  (LaurentPolynomial.T (-1) - LaurentPolynomial.C r)).prod := by
              rw [T_card_mul_prod_map]
        _ = LaurentPolynomial.T (-(n' : ℤ)) *
              (LaurentPolynomial.C (𝒟.map (-·)).prod *
                (𝒟.map fun r ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C r⁻¹).prod) := by
              rw [hprod_D, prod_map_C_mul]
        _ = LaurentPolynomial.T (-(n' : ℤ)) * LaurentPolynomial.C (𝒟.map (-·)).prod *
              (𝒪.map fun s ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod := by
              rw [hO_eq, Multiset.map_map, mul_assoc]; rfl
    rw [hinvE, toLaurent_prod_X_sub_C]
    have hprod_merge :
        (𝒟.map fun r ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C r).prod *
          (𝒪.map fun s ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod =
        (P.roots.map fun s ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod := by
      rw [← Multiset.prod_add, ← Multiset.map_add, hpart]
    have hL1_inv : LaurentPolynomial.C (p.coeff n')⁻¹ * P.toLaurent =
        (P.roots.map fun s ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod := by
      rw [hL1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlead_ne, map_one, one_mul]
    calc
      (𝒟.map fun r ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C r).prod *
          (LaurentPolynomial.T (-(n' : ℤ)) * LaurentPolynomial.C (𝒟.map (-·)).prod *
            (𝒪.map fun s ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod)
          = LaurentPolynomial.T (-(n' : ℤ)) * LaurentPolynomial.C (𝒟.map (-·)).prod *
            ((𝒟.map fun r ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C r).prod *
              (𝒪.map fun s ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod) := by ring
      _ = LaurentPolynomial.T (-(n' : ℤ)) * LaurentPolynomial.C (𝒟.map (-·)).prod *
            (P.roots.map fun s ↦ LaurentPolynomial.T 1 - LaurentPolynomial.C s).prod := by
            rw [hprod_merge]
      _ = LaurentPolynomial.T (-(n' : ℤ)) * LaurentPolynomial.C (𝒟.map (-·)).prod *
            (LaurentPolynomial.C (p.coeff n')⁻¹ * P.toLaurent) := by rw [← hL1_inv]
      _ = LaurentPolynomial.C ((𝒟.map (-·)).prod * (p.coeff n')⁻¹) *
            ((LaurentPolynomial.T (-(n' : ℤ)) * LaurentPolynomial.T (n' : ℤ)) * p) := by
            rw [hP_toL, map_mul]; ring
      _ = LaurentPolynomial.C ((𝒟.map (-·)).prod * (p.coeff n')⁻¹) * p := by
            rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
  -- Invert the nonzero constant and prove it is strictly positive real by evaluating at `z = 1`
  set αC : ℂ := p.coeff n' * ((𝒟.map (-·)).prod)⁻¹
  have hp_eq_αC : p = LaurentPolynomial.C αC * fejerRieszFactor n' p *
      LaurentPolynomial.invert (fejerRieszFactor n' p) := by
    have hmul := congr_arg (fun g : ℂ[T;T⁻¹] ↦ LaurentPolynomial.C αC * g) he_inv_e
    have h1 : αC * ((𝒟.map (-·)).prod * (p.coeff n')⁻¹) = 1 := by
      simp only [αC]
      field_simp [hlead_ne, hD_prod_ne]
    rw [← mul_assoc (LaurentPolynomial.C αC) (LaurentPolynomial.C _),
      ← map_mul, h1, map_one, one_mul] at hmul
    rw [mul_assoc, hmul]
  have hev1 : evalC 1 p = αC * (evalC 1 (fejerRieszFactor n' p)) ^ 2 := by
    have h := congr_arg (evalC 1) hp_eq_αC
    rw [evalC_mul one_ne_zero, evalC_mul one_ne_zero, evalC_C,
      evalC_invert one_ne_zero, inv_one] at h
    simpa [sq, mul_assoc] using h
  have hp1_im : (evalC 1 p).im = 0 := hreal_circle.im_evalC (by simp)
  have hp1_re : 0 < (evalC 1 p).re := hpos 1 (by simp)
  have he1_im : (evalC 1 (fejerRieszFactor n' p)).im = 0 := by
    rw [evalC_eq_sum_of_support_subset (Finset.Subset.refl _), Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [he_real.im_coeff k]
  have he1_eq : evalC 1 (fejerRieszFactor n' p) =
      ((evalC 1 (fejerRieszFactor n' p)).re : ℂ) := by
    apply Complex.ext <;> simp [he1_im]
  have hp1_eq : evalC 1 p = ((evalC 1 p).re : ℂ) := by
    apply Complex.ext <;> simp [hp1_im]
  have he1_ne : (evalC 1 (fejerRieszFactor n' p)).re ≠ 0 := by
    intro h0
    rw [he1_eq, h0, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero] at hev1
    rw [hev1, Complex.zero_re] at hp1_re
    exact lt_irrefl 0 hp1_re
  have hαC_eq : αC = (((evalC 1 p).re / (evalC 1 (fejerRieszFactor n' p)).re ^ 2 : ℝ) : ℂ) := by
    rw [hp1_eq, he1_eq] at hev1
    have hsq_ne : ((evalC 1 (fejerRieszFactor n' p)).re : ℂ) ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr he1_ne)
    rw [Complex.ofReal_div, Complex.ofReal_pow, eq_div_iff hsq_ne]
    exact hev1.symm
  refine ⟨hD_card, hD_conj, he_real, he_deg,
    (evalC 1 p).re / (evalC 1 (fejerRieszFactor n' p)).re ^ 2, ?_, ?_⟩
  · exact div_pos hp1_re (sq_pos_of_ne_zero he1_ne)
  · rwa [← hαC_eq]

/-- **Lemma 4 (, `main.tex:441–509`)**:
Given real-on-circle Laurent polynomials $a, b$ of degree at most $n$ such that
$a(\eta)^2 + b(\eta)^2 < 1$ for all $\eta \in U(1)$ and $a^2 + b^2$ is reciprocal, there exist
pure real-on-circle Laurent polynomials $c = c_+$ (real reciprocal) and $d = i d_-$
(pure imaginary anti-reciprocal, hence real-on-circle) of degree at most $n$ such that
$a^2 + b^2 + c^2 + d^2 = 1$. -/
theorem exists_complementing_polynomials {n : ℕ} {a b : ℂ[T;T⁻¹]}
    (ha_deg : HasLaurentDegreeLe n a) (hb_deg : HasLaurentDegreeLe n b)
    (ha_real : IsRealOnCircle a) (hb_real : IsRealOnCircle b)
    (hstrict : ∀ η : ℂ, ‖η‖ = 1 → (evalC η a).re ^ 2 + (evalC η b).re ^ 2 < 1)
    (hrec : IsReciprocal (a ^ 2 + b ^ 2)) :
    ∃ c d : ℂ[T;T⁻¹],
      HasLaurentDegreeLe n c ∧ HasLaurentDegreeLe n d ∧
      IsPureLaurent c ∧ IsPureLaurent d ∧
      c = laurentPlus c ∧ d = LaurentPolynomial.C Complex.I * laurentMinus d ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
  set p : ℂ[T;T⁻¹] := 1 - a ^ 2 - b ^ 2
  have hp_deg2n : HasLaurentDegreeLe (2 * n) p := by
    have h1 : HasLaurentDegreeLe (2 * n) (1 : ℂ[T;T⁻¹]) := by
      rw [hasLaurentDegreeLe_iff]
      intro k hk
      have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; omega
      change (LaurentPolynomial.C (1 : ℂ)).coeff k = 0
      rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk0
    have ha2 : HasLaurentDegreeLe (2 * n) (a ^ 2) := by
      rw [sq, two_mul]; exact hasLaurentDegreeLe_mul ha_deg ha_deg
    have hb2 : HasLaurentDegreeLe (2 * n) (b ^ 2) := by
      rw [sq, two_mul]; exact hasLaurentDegreeLe_mul hb_deg hb_deg
    exact hasLaurentDegreeLe_sub (hasLaurentDegreeLe_sub h1 ha2) hb2
  have hp_circle : IsRealOnCircle p := by
    have h1 : IsRealOnCircle (1 : ℂ[T;T⁻¹]) := by simpa using isRealOnCircle_C_real 1
    exact isRealOnCircle_sub
      (isRealOnCircle_sub h1 (by rw [sq]; exact isRealOnCircle_mul ha_real ha_real))
      (by rw [sq]; exact isRealOnCircle_mul hb_real hb_real)
  have hp_rec : IsReciprocal p := by
    rw [isReciprocal_iff, show p = 1 - (a ^ 2 + b ^ 2) by ring, map_sub, map_one, hrec.invert_eq]
  have hp_real : IsRealLaurent p :=
    (isRealLaurent_iff_isReciprocal_of_isRealOnCircle hp_circle).mpr hp_rec
  have hp_pos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (evalC z p).re := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have ha_eq : evalC z a = ((evalC z a).re : ℂ) := by
      apply Complex.ext <;> simp [ha_real.im_evalC hz]
    have hb_eq : evalC z b = ((evalC z b).re : ℂ) := by
      apply Complex.ext <;> simp [hb_real.im_evalC hz]
    have hpz : evalC z p = (1 - (evalC z a).re ^ 2 - (evalC z b).re ^ 2 : ℝ) := by
      dsimp only [p]
      rw [evalC_sub, evalC_sub, evalC_one, evalC_pow hz0, evalC_pow hz0]
      conv_lhs => rw [ha_eq, hb_eq]
      push_cast; ring
    rw [hpz, Complex.ofReal_re]
    linarith [hstrict z hz]
  have hp_ne : p ≠ 0 := by
    intro h0
    have h1 := hp_pos 1 (by simp)
    rw [h0, evalC_zero, Complex.zero_re] at h1
    exact lt_irrefl 0 h1
  set n' : ℕ := laurentDeg p
  have hn'_le : n' ≤ 2 * n := (hasLaurentDegreeLe_iff_laurentDeg_le (2 * n) p).mp hp_deg2n
  have hp_exact : HasLaurentDegree n' p := hasLaurentDegree_laurentDeg hp_ne
  obtain ⟨_, _, he_real, he_deg, α, hα_pos, hp_fact⟩ :=
    fejer_riesz_factorization hp_real hp_rec hp_exact hp_pos
  set e : ℂ[T;T⁻¹] := fejerRieszFactor n' p
  set f : ℂ[T;T⁻¹] := LaurentPolynomial.C (Real.sqrt α : ℂ) * e
  set c : ℂ[T;T⁻¹] := laurentPlus f
  set d : ℂ[T;T⁻¹] := laurentMinus f
  have hf_deg : HasLaurentDegreeLe n f := by
    have hceil : (n' + 1) / 2 ≤ n := by omega
    exact hasLaurentDegreeLe_C_mul _ (hasLaurentDegreeLe_mono hceil he_deg)
  have hf_real : IsRealLaurent f := by
    rw [isRealLaurent_iff]
    intro k
    dsimp only [f]
    rw [LaurentPolynomial.coeff_C_mul, Complex.im_ofReal_mul, he_real.im_coeff k, mul_zero]
  have hc_deg : HasLaurentDegreeLe n c := hasLaurentDegreeLe_laurentPlus hf_deg
  have hd_deg : HasLaurentDegreeLe n d := hasLaurentDegreeLe_laurentMinus hf_deg
  have hc_real : IsRealLaurent c := isRealLaurent_laurentPlus_of_isReal hf_real
  have hc_rec : IsReciprocal c := isReciprocal_laurentPlus f
  have hc_pure : IsPureLaurent c :=
    ⟨isRealOnCircle_of_isReal_of_isReciprocal hc_real hc_rec, Or.inl ⟨hc_real, hc_rec⟩⟩
  obtain ⟨hId_real, hId_anti⟩ := isRealLaurent_C_I_mul_laurentMinus_of_isReal hf_real
  have hd_pure : IsPureLaurent d :=
    ⟨isRealOnCircle_of_I_mul_real_antiReciprocal hId_real hId_anti,
      Or.inr ⟨hId_real, hId_anti⟩⟩
  have hc_plus : c = laurentPlus c := eq_laurentPlus_of_isReciprocal hc_rec
  have hd_minus : d = LaurentPolynomial.C Complex.I * laurentMinus d :=
    eq_C_I_mul_laurentMinus_of_isAntiReciprocal (isAntiReciprocal_laurentMinus f)
  have hsq_sum : c ^ 2 + d ^ 2 = p := by
    rw [laurentPlus_sq_add_laurentMinus_sq]
    dsimp only [f]
    rw [map_mul, LaurentPolynomial.invert_C]
    have hsqrt : LaurentPolynomial.C (Real.sqrt α : ℂ) * LaurentPolynomial.C (Real.sqrt α : ℂ) =
        LaurentPolynomial.C (α : ℂ) := by
      rw [← map_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le]
    calc
      LaurentPolynomial.C (Real.sqrt α : ℂ) * e *
          (LaurentPolynomial.C (Real.sqrt α : ℂ) * LaurentPolynomial.invert e)
          = (LaurentPolynomial.C (Real.sqrt α : ℂ) * LaurentPolynomial.C (Real.sqrt α : ℂ)) *
            e * LaurentPolynomial.invert e := by ring
      _ = LaurentPolynomial.C (α : ℂ) * e * LaurentPolynomial.invert e := by rw [hsqrt]
      _ = p := hp_fact.symm
  refine ⟨c, d, hc_deg, hd_deg, hc_pure, hd_pure, hc_plus, hd_minus, ?_⟩
  rw [add_assoc, hsq_sum]
  dsimp only [p]
  ring

/-- Corollary of Lemma 4 for pure real-on-circle $a, b$ (`main.tex:446–449`). -/
theorem exists_complementing_polynomials_of_isPure {n : ℕ} {a b : ℂ[T;T⁻¹]}
    (ha_deg : HasLaurentDegreeLe n a) (hb_deg : HasLaurentDegreeLe n b)
    (ha_pure : IsPureLaurent a) (hb_pure : IsPureLaurent b)
    (hstrict : ∀ η : ℂ, ‖η‖ = 1 → (evalC η a).re ^ 2 + (evalC η b).re ^ 2 < 1) :
    ∃ c d : ℂ[T;T⁻¹],
      HasLaurentDegreeLe n c ∧ HasLaurentDegreeLe n d ∧
      IsPureLaurent c ∧ IsPureLaurent d ∧
      c = laurentPlus c ∧ d = LaurentPolynomial.C Complex.I * laurentMinus d ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 :=
  exists_complementing_polynomials ha_deg hb_deg ha_pure.realOnCircle hb_pure.realOnCircle
    hstrict (by
      rw [isReciprocal_iff, map_add, (isReciprocal_sq_of_isPure ha_pure).invert_eq,
        (isReciprocal_sq_of_isPure hb_pure).invert_eq])

/-- Substitution $z \mapsto z^2$ on scalar Laurent polynomials (`main.tex:1149`). -/
noncomputable def substSqScalar (g : ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff
    (g.coeff.embDomain ⟨(fun k : ℤ ↦ 2 * k), fun _ _ h ↦ by dsimp at h; omega⟩)

/-- Coefficient formula for `substSqScalar`. -/
theorem coeff_substSqScalar (g : ℂ[T;T⁻¹]) (k : ℤ) :
    (substSqScalar g).coeff k = if k % 2 = 0 then g.coeff (k / 2) else 0 := by
  set emb : ℤ ↪ ℤ := ⟨fun m : ℤ ↦ 2 * m, fun _ _ h ↦ by dsimp at h; omega⟩
  change (g.coeff.embDomain emb) k = _
  split_ifs with heven
  · have hk : k = emb (k / 2) := by
      change k = 2 * (k / 2)
      omega
    conv_lhs => rw [hk]
    exact Finsupp.embDomain_apply_self emb g.coeff (k / 2)
  · apply Finsupp.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    have hm' : 2 * m = k := hm
    omega

/-- Evaluation of `substSqScalar g` at $z$ equals `evalC (z ^ 2) g`. -/
theorem evalC_substSqScalar (z : ℂ) (g : ℂ[T;T⁻¹]) :
    evalC z (substSqScalar g) = evalC (z ^ 2) g := by
  have hsub : (substSqScalar g).coeff.support ⊆
      g.coeff.support.image (fun m : ℤ ↦ 2 * m) := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    change (substSqScalar g).coeff k ≠ 0 at hk
    rw [coeff_substSqScalar] at hk
    split_ifs at hk with heven
    · exact Finset.mem_image.mpr ⟨k / 2, Finsupp.mem_support_iff.mpr hk, by omega⟩
    · exact absurd rfl hk
  rw [evalC_eq_sum_of_support_subset hsub,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    evalC_eq_sum_of_support_subset (Finset.Subset.refl _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_substSqScalar, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]
  congr 1
  rw [show (z ^ (2 * m) : ℂ) = (z ^ (2 : ℤ)) ^ m by rw [zpow_mul], zpow_two, ← sq]

/-- **Section 5 Even-Exponent Reduction** (`main.tex:1145–1156`): if a real reciprocal Laurent
polynomial $p(z)$ of degree $\le 2n$ positive on $U(1)$ is supported only on even exponents (for
instance $p = 1 - a^2 - b^2$ when $a$ has only even powers and $b$ has only odd powers), then
there exists a real reciprocal Laurent polynomial $g$ of exact degree $m \le n$ with
$g(z^2) = p(z)$ such that $e(z) = \prod_{c \in \mathcal{D}_g} (z - c z^{-1})$ is real of degree
$\le m \le n$ and satisfies $p(z) = \alpha e(z) e(1/z)$ for some $\alpha > 0$. -/
theorem even_exponent_fejer_riesz {n : ℕ} {p : ℂ[T;T⁻¹]}
    (hreal : IsRealLaurent p) (hrec : IsReciprocal p) (hdeg : HasLaurentDegreeLe (2 * n) p)
    (heven : ∀ k : ℤ, k % 2 ≠ 0 → p.coeff k = 0)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (evalC z p).re) :
    ∃ (m : ℕ) (g : ℂ[T;T⁻¹]) (α : ℝ),
      m ≤ n ∧ IsRealLaurent g ∧ IsReciprocal g ∧ HasLaurentDegree m g ∧
      substSqScalar g = p ∧ 0 < α ∧
      let e : ℂ[T;T⁻¹] :=
        ((innerRoots m g).map fun c ↦
          LaurentPolynomial.T 1 - LaurentPolynomial.C c * LaurentPolynomial.T (-1)).prod
      IsRealLaurent e ∧ HasLaurentDegreeLe n e ∧
        p = LaurentPolynomial.C (α : ℂ) * e * LaurentPolynomial.invert e := by
  set g : ℂ[T;T⁻¹] :=
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      LaurentPolynomial.C (p.coeff (2 * k)) * LaurentPolynomial.T k
  have hg_coeff : ∀ k : ℤ, g.coeff k = p.coeff (2 * k) := by
    intro k
    dsimp only [g]
    rw [coeff_finset_sum]
    have hterm : ∀ j : ℤ,
        (LaurentPolynomial.C (p.coeff (2 * j)) * LaurentPolynomial.T j).coeff k =
          if j = k then p.coeff (2 * j) else 0 := by
      intro j
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    simp_rw [hterm]
    by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; exact ite_eq_right_iff.mpr fun h ↦ absurd h hbk
      · intro hnot; exact absurd hk hnot
    · rw [Finset.sum_eq_zero]
      · have hgt : ((2 * n : ℕ) : ℤ) < |2 * k| := by
          rw [Finset.mem_Icc] at hk
          rw [abs_mul, show |(2 : ℤ)| = 2 by decide]
          rcases le_or_gt 0 k with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        exact (hdeg.coeff_eq_zero hgt).symm
      · intro b hb
        exact ite_eq_right_iff.mpr fun hbk ↦ by subst hbk; exact absurd hb hk
  have hsubst : substSqScalar g = p := by
    ext k
    rw [coeff_substSqScalar]
    split_ifs with hk
    · rw [hg_coeff]
      congr 1; omega
    · exact (heven k hk).symm
  have hg_real : IsRealLaurent g := by
    rw [isRealLaurent_iff]
    intro k
    rw [hg_coeff]
    exact hreal.im_coeff (2 * k)
  have hg_rec : IsReciprocal g := by
    rw [isReciprocal_iff]
    ext k
    rw [LaurentPolynomial.invert_apply, hg_coeff, hg_coeff]
    have h := congr_arg (fun q : ℂ[T;T⁻¹] ↦ q.coeff (2 * k)) hrec.invert_eq
    rw [LaurentPolynomial.invert_apply] at h
    simpa [mul_neg] using h
  have hg_deg_le : HasLaurentDegreeLe n g := by
    rw [hasLaurentDegreeLe_iff]
    intro k hk
    rw [hg_coeff]
    have h2 : ((2 * n : ℕ) : ℤ) < |2 * k| := by
      rw [abs_mul, show |(2 : ℤ)| = 2 by decide]
      omega
    exact hdeg.coeff_eq_zero h2
  have hg_pos : ∀ w : ℂ, ‖w‖ = 1 → 0 < (evalC w g).re := by
    intro w hw
    set z : ℂ := Complex.exp ((Complex.arg w / 2 : ℝ) * Complex.I)
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hz_sq : z ^ 2 = w := by
      have harg := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, Complex.ofReal_one, one_mul] at harg
      rw [← harg, sq, ← Complex.exp_add]
      congr 1
      push_cast; ring
    have hev : evalC w g = evalC z p := by
      rw [← hz_sq, ← evalC_substSqScalar z g, hsubst]
    rw [hev]
    exact hpos z hz_norm
  have hg_ne : g ≠ 0 := by
    intro h0
    have h1 := hg_pos 1 (by simp)
    rw [h0, evalC_zero, Complex.zero_re] at h1
    exact lt_irrefl 0 h1
  set m : ℕ := laurentDeg g
  have hm_le : m ≤ n := (hasLaurentDegreeLe_iff_laurentDeg_le n g).mp hg_deg_le
  have hg_exact : HasLaurentDegree m g := hasLaurentDegree_laurentDeg hg_ne
  obtain ⟨hcard, hconj, _, _, α, hα_pos, hg_fact⟩ :=
    fejer_riesz_factorization hg_real hg_rec hg_exact hg_pos
  set e : ℂ[T;T⁻¹] :=
    ((innerRoots m g).map fun c ↦
      LaurentPolynomial.T 1 - LaurentPolynomial.C c * LaurentPolynomial.T (-1)).prod
  have he_real : IsRealLaurent e := by
    have hconj_e : laurentConj e = e := by
      have hmap : ∀ s : Multiset ℂ,
          laurentConj ((s.map fun c ↦
            LaurentPolynomial.T 1 - LaurentPolynomial.C c * LaurentPolynomial.T (-1)).prod) =
          ((s.map (starRingEnd ℂ)).map fun c ↦
            LaurentPolynomial.T 1 - LaurentPolynomial.C c * LaurentPolynomial.T (-1)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
            laurentConj_T, laurentConj_C, ih]
      rw [hmap, hconj]
    rw [isRealLaurent_iff]
    intro k
    have hk := congr_arg (fun q : ℂ[T;T⁻¹] ↦ q.coeff k) hconj_e
    rw [coeff_laurentConj] at hk
    exact Complex.conj_eq_iff_im.mp hk
  have he_deg : HasLaurentDegreeLe n e := by
    have hdeg_s : ∀ s : Multiset ℂ,
        HasLaurentDegreeLe s.card
          ((s.map fun c ↦
            LaurentPolynomial.T 1 - LaurentPolynomial.C c * LaurentPolynomial.T (-1)).prod) := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        rw [hasLaurentDegreeLe_iff]
        intro k hk
        have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk
        simp only [Multiset.map_zero, Multiset.prod_zero]
        change (LaurentPolynomial.C (1 : ℂ)).coeff k = 0
        rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk0
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        have h1 : HasLaurentDegreeLe 1
            (LaurentPolynomial.T 1 - LaurentPolynomial.C a * LaurentPolynomial.T (-1)) := by
          rw [hasLaurentDegreeLe_iff]
          intro k hk
          have hk1 : k ≠ 1 := by intro h; subst h; simp at hk
          have hkm1 : k ≠ -1 := by intro h; subst h; simp at hk
          change (LaurentPolynomial.T 1).coeff k -
            (LaurentPolynomial.C a * LaurentPolynomial.T (-1)).coeff k = 0
          have hT1 : (LaurentPolynomial.T 1 : ℂ[T;T⁻¹]) = AddMonoidAlgebra.single 1 1 := by
            rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
          rw [hT1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkm1), sub_self]
        rw [add_comm]
        exact hasLaurentDegreeLe_mul h1 ih
    exact hasLaurentDegreeLe_mono (by rw [hcard]; exact hm_le) (hdeg_s (innerRoots m g))
  have hp_fact : p = LaurentPolynomial.C (α : ℂ) * e * LaurentPolynomial.invert e := by
    apply eq_of_evalC_eq_on_circle
    intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    rw [← hsubst, evalC_substSqScalar z g, hg_fact]
    rw [evalC_mul hz2, evalC_mul hz2, evalC_C, evalC_invert hz2,
      evalC_mul hz0, evalC_mul hz0, evalC_C, evalC_invert hz0]
    rw [mul_assoc (α : ℂ), mul_assoc (α : ℂ)]
    congr 1
    have hfactor : ∀ s : Multiset ℂ,
        (evalC (z ^ 2) ((s.map fun c ↦ Polynomial.X - Polynomial.C c).prod).toLaurent) *
        (evalC (z ^ 2)⁻¹ ((s.map fun c ↦ Polynomial.X - Polynomial.C c).prod).toLaurent) =
        evalC z ((s.map fun c ↦
          LaurentPolynomial.T 1 - LaurentPolynomial.C c * LaurentPolynomial.T (-1)).prod) *
        evalC z⁻¹ ((s.map fun c ↦
          LaurentPolynomial.T 1 - LaurentPolynomial.C c * LaurentPolynomial.T (-1)).prod) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, map_mul,
          evalC_mul hz2, evalC_mul (inv_ne_zero hz2), evalC_mul hz0, evalC_mul (inv_ne_zero hz0)]
        have hstep :
            evalC (z ^ 2) (Polynomial.X - Polynomial.C a).toLaurent *
              evalC (z ^ 2)⁻¹ (Polynomial.X - Polynomial.C a).toLaurent =
            evalC z (LaurentPolynomial.T 1 - LaurentPolynomial.C a * LaurentPolynomial.T (-1)) *
              evalC z⁻¹
                (LaurentPolynomial.T 1 - LaurentPolynomial.C a * LaurentPolynomial.T (-1)) := by
          rw [evalC_toLaurent hz2, evalC_toLaurent (inv_ne_zero hz2),
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            evalC_sub, evalC_T, evalC_mul hz0, evalC_C, evalC_T,
            evalC_sub, evalC_T, evalC_mul (inv_ne_zero hz0), evalC_C, evalC_T]
          simp only [zpow_one, zpow_neg, inv_inv]
          field_simp [hz0]
        set F1 : ℂ[T;T⁻¹] := ((s.map fun c ↦ Polynomial.X - Polynomial.C c).prod).toLaurent
        set F2 : ℂ[T;T⁻¹] :=
          (s.map fun c ↦
            LaurentPolynomial.T 1 - LaurentPolynomial.C c * LaurentPolynomial.T (-1)).prod
        calc
          (evalC (z ^ 2) (Polynomial.X - Polynomial.C a).toLaurent * evalC (z ^ 2) F1) *
            (evalC (z ^ 2)⁻¹ (Polynomial.X - Polynomial.C a).toLaurent * evalC (z ^ 2)⁻¹ F1)
              = (evalC (z ^ 2) (Polynomial.X - Polynomial.C a).toLaurent *
                  evalC (z ^ 2)⁻¹ (Polynomial.X - Polynomial.C a).toLaurent) *
                (evalC (z ^ 2) F1 * evalC (z ^ 2)⁻¹ F1) := by ring
          _ = (evalC z (LaurentPolynomial.T 1 - LaurentPolynomial.C a * LaurentPolynomial.T (-1)) *
                evalC z⁻¹
                  (LaurentPolynomial.T 1 - LaurentPolynomial.C a * LaurentPolynomial.T (-1))) *
              (evalC z F2 * evalC z⁻¹ F2) := by rw [hstep, ih]
          _ = _ := by ring
    rw [fejerRieszFactor, evalC_mul hz2, evalC_mul (inv_ne_zero hz2), evalC_T, evalC_T]
    have hTcancel :
        ((z ^ 2) ^ (-((m / 2 : ℕ) : ℤ))) * (((z ^ 2)⁻¹) ^ (-((m / 2 : ℕ) : ℤ))) = 1 := by
      rw [inv_zpow, zpow_neg, inv_inv, inv_mul_cancel₀ (zpow_ne_zero _ hz2)]
    set Eg : ℂ[T;T⁻¹] :=
      (((innerRoots m g).map fun c ↦ Polynomial.X - Polynomial.C c).prod).toLaurent
    calc
      ((z ^ 2) ^ (-((m / 2 : ℕ) : ℤ)) * evalC (z ^ 2) Eg) *
        (((z ^ 2)⁻¹) ^ (-((m / 2 : ℕ) : ℤ)) * evalC (z ^ 2)⁻¹ Eg)
          = (((z ^ 2) ^ (-((m / 2 : ℕ) : ℤ)) * ((z ^ 2)⁻¹) ^ (-((m / 2 : ℕ) : ℤ))) *
            (evalC (z ^ 2) Eg * evalC (z ^ 2)⁻¹ Eg)) := by ring
      _ = evalC z e * evalC z⁻¹ e := by rw [hTcancel, one_mul, hfactor]
  exact ⟨m, g, α, hm_le, hg_real, hg_rec, hg_exact, hsubst, hα_pos, he_real, he_deg, hp_fact⟩

end Papers.arxiv_1806_10236
