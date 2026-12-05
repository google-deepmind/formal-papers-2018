module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Behr, Giuseppe Dattoli, Gérard H.
   E. Duchamp, Silvia Licciardi, Karol A. Penson, "Operational Methods in the Study of
   Sobolev-Jacobi Polynomials", arXiv:1810.09793 (v2), https://arxiv.org/abs/1810.09793, DOI:
   https://doi.org/10.3390/math7020124. Original paper copyright (c) 2019 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09793.UmbralIntegral
public import Papers.arxiv_1810_09793.SobolevJacobi
public import Papers.arxiv_1810_09793.HermiteAndLacunary
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Papers.arxiv_1810_09793.UmbralExamples
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tricomi-Bessel Functions and Exponential Generating Functions for `\alpha = -1, \beta > -1`

Formalization of Section 4 of *Operational Methods in the Study of
Sobolev-Jacobi Polynomials* (`arXiv:1810.09793v2`, `umbral-SJ-BDDLP-arXivV2.tex`), proved under
standard Lean axioms.

## Main declarations

- Gamma-rewriting and umbral integral representations of `\tilde{P}_n^{(-1, \beta)}(x)`
  (L680–696): `map_sjPolyBeta_ofReal`, `ofReal_eval_sjPolyBeta`, `isNotNonposInt_add_one_iff`,
  `sjPolyBeta_eval_eq_gamma_sum`, `sjPolyBeta_real_eval_eq_gamma_sum`,
  `sjPolyBeta_eval_eq_umbralEval_expanded`, `sjPolyBeta_eval_eq_umbralEval`,
  `sjPolyBeta_real_eval_eq_umbralEval`.
- Rescaled Sobolev-Jacobi polynomials `P_n^{(-1, \beta)}(x)` (L700–701): `rescaledSJPolyBeta`,
  `eval_rescaledSJPolyBeta_eq_gamma_sum`, `eval_rescaledSJPolyBeta_eq_umbralEval`.
- Tricomi-Bessel functions `C_\alpha` (L722–727): `tricomiBessel`, `tricomiBesselNegPS`,
  `tricomiBesselPS`, `hasSum_tricomiBessel_neg`, `tricomiBessel_neg_eq_besselI`,
  `tricomiBessel_neg_ofReal_eq_besselI`, `tricomiBessel_neg_ofReal_eq_real_besselI`,
  `umbralEvalPS_tricomiBesselNegPS`, `umbralIntSeries_tricomiBessel_neg`.
- 1-shifted EGF `\mathcal{G}_{P_{1,1}}^{(-1, \beta)}(\lambda; x)` via Lemma 1
  (Eqs. (57a)–(59a)): `umbralEvalPS_mul_disjoint`, `rescaledSJShiftedEGF`,
  `rescaledSJShiftedEGF_eq_umbralEvalPS`, `rescaledSJShiftedEGF_eq_tricomiBesselNegPS`,
  `hasSum_rescaledSJShiftedEGF`, `hasSum_rescaledSJShiftedEGF_real`.
- Non-shifted EGF `\mathcal{G}_{P_{1,0}}^{(-1, \beta)}(\lambda; x)` and Note 4 (Eq. (59b)):
  `rescaledSJEGF`, `derivative_rescaledSJEGF`, `rescaledSJEGF_eq_one_add_antideriv`,
  `tricomiProductUV`, `rescaledSJEGF_coeff_two_paper_prefactor_ne`,
  `rescaledSJEGF_eq_repaired_umbralEvalPS`, `hasSum_rescaledSJEGF_repaired`,
  `hasSum_rescaledSJEGF_repaired_real`.

## Formalization notes

- Note 4 (Eq. (59b)): the prefactor `v` inside `\hat{\mathbb{I}}(v C_1(-\lambda uv(x-1))
  C_\beta(-\lambda uv(x+1)))` yields `\hat{\mathbb{I}}(u^n v^{n+1}) = \Gamma(n)/\Gamma(n+1) = 1/n`
  for `n \ge 1` instead of `1/(n+1)`, giving coefficient `7/2 \ne 7/4` at `\lambda^2` for
  `\beta = 0, x = 2` (`rescaledSJEGF_coeff_two_paper_prefactor_ne`). Replacing `v` by `u v^2` yields
  `\hat{\mathbb{I}}(u^{n+1} v^{n+2}) = 1/(n+1)` for all `n \ge 0` and repairs the identity
  (`rescaledSJEGF_eq_repaired_umbralEvalPS`, `hasSum_rescaledSJEGF_repaired`).
-/

public section
noncomputable section

namespace Papers.arxiv_1810_09793

open PowerSeries
open scoped BigOperators

/-! ### Helper Lemmas -/

private lemma inUmbralDomain_empty_u {𝒱 𝒳 : Type*}
    (P : AddMonoidAlgebra ℂ ((Empty ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ)) : InUmbralDomain P :=
  (inUmbralDomain_iff _).mpr fun _ _ ↦ (isAdmissibleExp_iff _).mpr fun u _ ↦ Empty.elim u

private lemma inUmbralPSDomain_empty_u {𝒱 𝒳 : Type*}
    (S : PowerSeries (AddMonoidAlgebra ℂ ((Empty ⊕ 𝒱 ⊕ 𝒳) →₀ ℂ))) : InUmbralPSDomain S :=
  (inUmbralPSDomain_iff _).mpr fun _ ↦ inUmbralDomain_empty_u _

private lemma eq_of_mem_support_single_te {α β : Type*} [Zero β] {a x : α} {b : β}
    (h : x ∈ (Finsupp.single a b).support) : x = a := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
  by_contra hne; exact h (ite_eq_right_iff.mpr fun heq ↦ (hne heq.symm).elim)

private lemma disjoint_support_single_te {𝒜 : Type*} {a b : 𝒜} (hab : a ≠ b) (x y : ℂ) :
    Disjoint (Finsupp.single a x).support (Finsupp.single b y).support :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hab ((eq_of_mem_support_single_te h1).symm.trans (eq_of_mem_support_single_te h2))

private lemma umbralEval_vVar_mul_vVar_ne {𝒱 : Type*} {v₁ v₂ : 𝒱} (hv : v₁ ≠ v₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    umbralEval (vVar (𝒰 := Empty) (𝒳 := Empty) v₁ z₁ * vVar v₂ z₂) =
      (Complex.Gamma z₁)⁻¹ * (Complex.Gamma z₂)⁻¹ := by
  have hdisj := disjoint_support_single_te
    (a := (Sum.inr (Sum.inl v₁) : Empty ⊕ 𝒱 ⊕ Empty)) (b := Sum.inr (Sum.inl v₂))
    (fun h ↦ hv (Sum.inl.inj (Sum.inr.inj h))) z₁ z₂
  rw [vVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, umbralEval_genMonomial,
    umbralMonomialWeight_add_of_disjoint hdisj, umbralMonomialWeight_single_v,
    umbralMonomialWeight_single_v, ite_eq_right_iff.mpr (fun h ↦ (hz₁ h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hz₂ h).elim)]

private lemma ring_choose_ofReal (x : ℝ) (n : ℕ) :
    ((Ring.choose x n : ℝ) : ℂ) = Ring.choose (x : ℂ) n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]; congr 1
  induction n with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_mul,
      Complex.ofReal_mul, ih]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma ring_choose_eq_prod_div (z : ℂ) (m : ℕ) :
    Ring.choose z m = (∏ j ∈ Finset.range m, (z - (j : ℂ))) / (m.factorial : ℂ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, div_eq_inv_mul]; congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma ring_choose_add_eq_Gamma_div {β : ℂ} (hβ : IsNotNonposInt (β + 1))
    {n k : ℕ} (hk : k < n) :
    Ring.choose ((n : ℂ) + β) (n - k) =
      Complex.Gamma ((n : ℂ) + β + 1) /
        (Complex.Gamma (((n - k : ℕ) : ℂ) + 1) * Complex.Gamma (β + (k : ℂ) + 1)) := by
  have hasc : ∀ m : ℕ, ∀ w : ℂ,
      (ascPochhammer ℂ m).eval w = ∏ j ∈ Finset.range m, (w + (j : ℂ)) := fun m w ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]
  have hprod : ∏ j ∈ Finset.range (n - k), ((n : ℂ) + β - (j : ℂ)) =
      (ascPochhammer ℂ (n - k)).eval (β + 1 + (k : ℂ)) := by
    rw [hasc, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < n - k := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hG := ascPochhammer_eval_eq_Gamma_div (isNotNonposInt_add_nat hβ k) (n - k)
  rw [ring_choose_eq_prod_div, hprod, hG, Complex.Gamma_nat_eq_factorial,
    show β + 1 + (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) + β + 1 by
      rw [Nat.cast_sub (by omega)]; ring,
    show β + 1 + (k : ℂ) = β + (k : ℂ) + 1 by ring, div_div, mul_comm]

private lemma ring_choose_two_mul_add_sub_one_ne_zero {β : ℂ} (hβ : IsNotNonposInt (β + 1))
    {n : ℕ} (hn : 1 ≤ n) : Ring.choose (2 * (n : ℂ) + β - 1) n ≠ 0 := by
  rw [ring_choose_eq_prod_div]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hjlt : j < n := Finset.mem_range.mp hj
  rw [show 2 * (n : ℂ) + β - 1 - (j : ℂ) = (β + 1) + ((2 * n - 2 - j : ℕ) : ℂ) by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
  exact isNotNonposInt_ne_zero (isNotNonposInt_add_nat hβ (2 * n - 2 - j))

private lemma coeff_subst_C_mul_X {R : Type*} [CommRing R] (f : PowerSeries R) (c : R) (n : ℕ) :
    coeff n (f.subst (C c * X)) = c ^ n * coeff n f := by
  have hhas : HasSubst (C c * X) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff _ = 0; rw [map_mul, constantCoeff_X, mul_zero])
  rw [coeff_subst' hhas]
  have hterm : ∀ d : ℕ, coeff d f • coeff n ((C c * X) ^ d) =
      if d = n then c ^ n * coeff n f else 0 := fun d ↦ by
    rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
    split_ifs with h1 h2 h2
    · subst h1; simp [smul_eq_mul, mul_comm]
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · simp
  simp_rw [hterm]
  rw [finsum_eq_single _ n (fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ (hd h).elim),
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma coeff_subst_C_mul_X_alg {R : Type*} [CommRing R] [Algebra ℂ R]
    (f : PowerSeries ℂ) (c : R) (n : ℕ) :
    coeff n ((f.map (algebraMap ℂ R)).subst (C c * X)) = coeff n f • c ^ n := by
  rw [coeff_subst_C_mul_X, coeff_map, Algebra.smul_def, mul_comm]

/-! ### Section 4.1: Gamma-Rewriting and Umbral Representation of `\tilde{P}_n^{(-1, \beta)}` -/

/-- Equivalence between `IsNotNonposInt (α + 1)` and `α ∈ ℂ \ ℤ_{< 0}` (L722). -/
theorem isNotNonposInt_add_one_iff (α : ℂ) :
    IsNotNonposInt (α + 1) ↔ ∀ k : ℕ, α ≠ -((k + 1 : ℕ) : ℂ) := by
  rw [isNotNonposInt_iff]
  refine forall_congr' fun k ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · push_cast at h ⊢; linear_combination h

/-- Real parameters `β > -1` satisfy the pole-avoidance condition `β + 1 ∈ ℂ \ ℤ_{≤ 0}`. -/
theorem isNotNonposInt_ofReal_add_one {β : ℝ} (hβ : -1 < β) :
    IsNotNonposInt ((β : ℂ) + 1) :=
  isNotNonposInt_of_re_pos (by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith)

/-- Casting `sjPolyBeta ℝ β n` to `ℂ[X]` coincides with `sjPolyBeta ℂ (β : ℂ) n`. -/
theorem map_sjPolyBeta_ofReal (β : ℝ) (n : ℕ) :
    (sjPolyBeta ℝ β n).map Complex.ofRealHom = sjPolyBeta ℂ (β : ℂ) n := by
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n <;> simp
  · rw [sjPolyBeta_of_two_le ℝ β hge, sjPolyBeta_of_two_le ℂ (β : ℂ) hge]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, Complex.ofRealHom_eq_coe, Complex.ofReal_inv, Complex.ofReal_mul]
    congr 1
    · congr 2
      simpa [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_one] using ring_choose_ofReal (2 * (n : ℝ) + β - 1) n
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 3; congr 1
      · simpa [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one] using
          ring_choose_ofReal ((n : ℝ) - 1) k
      · simpa [Complex.ofReal_add, Complex.ofReal_natCast] using
          ring_choose_ofReal ((n : ℝ) + β) (n - k)

/-- Complex evaluation bridge for `sjPolyBeta ℝ β n`. -/
theorem ofReal_eval_sjPolyBeta (β x : ℝ) (n : ℕ) :
    Complex.ofReal ((sjPolyBeta ℝ β n).eval x) = (sjPolyBeta ℂ (β : ℂ) n).eval (x : ℂ) := by
  rw [← map_sjPolyBeta_ofReal, Polynomial.eval_map]
  change Complex.ofRealHom ((sjPolyBeta ℝ β n).eval x) =
    (sjPolyBeta ℝ β n).eval₂ Complex.ofRealHom (Complex.ofRealHom x)
  exact (Polynomial.eval₂_hom Complex.ofRealHom x).symm

/-- Gamma-function rewriting of `\tilde{P}_n^{(-1, \beta)}(z)` for `n ≥ 1` and
`β ∈ ℂ \ ℤ_{< 0}` (L683–685). -/
theorem sjPolyBeta_eval_eq_gamma_sum {β : ℂ} (hβ : IsNotNonposInt (β + 1)) {n : ℕ} (hn : 1 ≤ n)
    (z : ℂ) :
    (sjPolyBeta ℂ β n).eval z =
      (Ring.choose (2 * (n : ℂ) + β - 1) n)⁻¹ * Complex.Gamma ((n : ℂ) + β + 1) *
        ∑ k ∈ Finset.range n,
          (Nat.choose (n - 1) k : ℂ) * (z - 1) ^ (n - k) * (z + 1) ^ k /
            (Complex.Gamma (((n - k : ℕ) : ℂ) + 1) * Complex.Gamma (β + (k : ℂ) + 1)) := by
  have hpoly : sjPolyBeta ℂ β n =
      (Ring.choose (2 * (n : ℂ) + β - 1) n)⁻¹ • ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Ring.choose ((n : ℂ) - 1) k * Ring.choose ((n : ℂ) + β) (n - k)) *
          (Polynomial.X - 1) ^ (n - k) * (Polynomial.X + 1) ^ k := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simpa using sjPolyBeta_one_eq_formula ℂ (isNotNonposInt_ne_zero hβ)
    · exact sjPolyBeta_of_two_le ℂ β hgt
  rw [hpoly, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have heval_sum : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℂ,
      (∑ k ∈ s, f k).eval z = ∑ k ∈ s, (f k).eval z := fun s f ↦ by
    change (Polynomial.evalRingHom z) (∑ k ∈ s, f k) = _; rw [map_sum]; rfl
  rw [heval_sum, Finset.sum_range_succ]
  have hsub : (n : ℂ) - 1 = ((n - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hn]; simp
  have hlast :
      (Polynomial.C (Ring.choose ((n : ℂ) - 1) n * Ring.choose ((n : ℂ) + β) (n - n)) *
        (Polynomial.X - 1) ^ (n - n) * (Polynomial.X + 1) ^ n).eval z = 0 := by
    rw [hsub, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hlast, add_zero, mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < n := Finset.mem_range.mp hk
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [hsub, Ring.choose_natCast, ring_choose_add_eq_Gamma_div hβ hklt]; ring

/-- Real-parameter specialization (`β > -1`) of the Gamma-function rewriting (L683–685). -/
theorem sjPolyBeta_real_eval_eq_gamma_sum {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Complex.ofReal ((sjPolyBeta ℝ β n).eval x) =
      (Ring.choose (2 * (n : ℂ) + (β : ℂ) - 1) n)⁻¹ * Complex.Gamma ((n : ℂ) + (β : ℂ) + 1) *
        ∑ k ∈ Finset.range n,
          (Nat.choose (n - 1) k : ℂ) * ((x : ℂ) - 1) ^ (n - k) * ((x : ℂ) + 1) ^ k /
            (Complex.Gamma (((n - k : ℕ) : ℂ) + 1) * Complex.Gamma ((β : ℂ) + (k : ℂ) + 1)) := by
  rw [ofReal_eval_sjPolyBeta]
  exact sjPolyBeta_eval_eq_gamma_sum (isNotNonposInt_ofReal_add_one hβ) hn (x : ℂ)

private lemma binomial_umbral_integrand (β z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 0 2 * vVar 1 (β + 1) *
        ((z - 1) • vVar 0 1 + (z + 1) • vVar 1 1) ^ (n - 1) =
      ∑ k ∈ Finset.range n,
        ((Nat.choose (n - 1) k : ℂ) * (z - 1) ^ (n - 1 - k) * (z + 1) ^ k) •
          (vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 0 (((n - k : ℕ) : ℂ) + 1) *
            vVar 1 (β + (k : ℂ) + 1)) := by
  rw [add_comm ((z - 1) • vVar 0 1), add_pow, Nat.sub_add_cancel hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < n := Finset.mem_range.mp hk
  rw [smul_pow, smul_pow, vVar_pow, vVar_pow, mul_one, mul_one, ← nsmul_eq_mul',
    ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul]
  congr 1
  · ring
  · calc vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 0 2 * vVar 1 (β + 1) *
            (vVar 1 (k : ℂ) * vVar 0 ((n - 1 - k : ℕ) : ℂ))
        = (vVar 0 2 * vVar 0 ((n - 1 - k : ℕ) : ℂ)) * (vVar 1 (β + 1) * vVar 1 (k : ℂ)) := by ring
      _ = vVar 0 (((n - k : ℕ) : ℂ) + 1) * vVar 1 (β + (k : ℂ) + 1) := by
          rw [vVar_mul_vVar, vVar_mul_vVar]; congr 2
          · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            push_cast; ring
          · ring

private lemma gamma_sum_eq_umbralEval_expanded {β : ℂ} (hβ : IsNotNonposInt (β + 1))
    (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range n,
        (Nat.choose (n - 1) k : ℂ) * (z - 1) ^ (n - k) * (z + 1) ^ k /
          (Complex.Gamma (((n - k : ℕ) : ℂ) + 1) * Complex.Gamma (β + (k : ℂ) + 1)) =
      (z - 1) * umbralEval
        (∑ k ∈ Finset.range n,
          ((Nat.choose (n - 1) k : ℂ) * (z - 1) ^ (n - 1 - k) * (z + 1) ^ k) •
            (vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 0 (((n - k : ℕ) : ℂ) + 1) *
              vVar 1 (β + (k : ℂ) + 1))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < n := Finset.mem_range.mp hk
  have hv0 : (((n - k : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n - k)
  have hv1 : β + (k : ℂ) + 1 ≠ 0 := by
    rw [show β + (k : ℂ) + 1 = β + 1 + (k : ℂ) by ring]
    exact isNotNonposInt_ne_zero (isNotNonposInt_add_nat hβ k)
  rw [map_smul, smul_eq_mul, umbralEval_vVar_mul_vVar_ne (by decide : (0 : Fin 2) ≠ 1) hv0 hv1,
    show (z - 1) ^ (n - k) = (z - 1) * (z - 1) ^ (n - 1 - k) by
      rw [← pow_succ', show n - 1 - k + 1 = n - k by omega]]; ring

/-- Intermediate binomial-expanded umbral integral representation of
`\tilde{P}_n^{(-1, \beta)}(z)` (L686–690). -/
theorem sjPolyBeta_eval_eq_umbralEval_expanded {β : ℂ} (hβ : IsNotNonposInt (β + 1))
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (sjPolyBeta ℂ β n).eval z =
      (Ring.choose (2 * (n : ℂ) + β - 1) n)⁻¹ * Complex.Gamma ((n : ℂ) + β + 1) * (z - 1) *
        umbralEval
          (∑ k ∈ Finset.range n,
            ((Nat.choose (n - 1) k : ℂ) * (z - 1) ^ (n - 1 - k) * (z + 1) ^ k) •
              (vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 0 (((n - k : ℕ) : ℂ) + 1) *
                vVar 1 (β + (k : ℂ) + 1))) := by
  rw [sjPolyBeta_eval_eq_gamma_sum hβ hn z, gamma_sum_eq_umbralEval_expanded hβ n z]; ring

/-- Umbral integral representation of `\tilde{P}_n^{(-1, \beta)}(z)` for `n ≥ 1` and
`β ∈ ℂ \ ℤ_{< 0}` (L691–695), including membership in `InUmbralDomain`. -/
theorem sjPolyBeta_eval_eq_umbralEval {β : ℂ} (hβ : IsNotNonposInt (β + 1))
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    let P : AddMonoidAlgebra ℂ ((Empty ⊕ Fin 2 ⊕ Empty) →₀ ℂ) :=
      vVar 0 2 * vVar 1 (β + 1) * ((z - 1) • vVar 0 1 + (z + 1) • vVar 1 1) ^ (n - 1)
    InUmbralDomain P ∧
      (sjPolyBeta ℂ β n).eval z =
        (Ring.choose (2 * (n : ℂ) + β - 1) n)⁻¹ * Complex.Gamma ((n : ℂ) + β + 1) * (z - 1) *
          umbralEval P :=
  ⟨inUmbralDomain_empty_u _, by
    rw [sjPolyBeta_eval_eq_umbralEval_expanded hβ hn z, binomial_umbral_integrand β z hn]⟩

/-- Real-parameter specialization (`β > -1`) of the umbral integral representation (L691–695). -/
theorem sjPolyBeta_real_eval_eq_umbralEval {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    let P : AddMonoidAlgebra ℂ ((Empty ⊕ Fin 2 ⊕ Empty) →₀ ℂ) :=
      vVar 0 2 * vVar 1 ((β : ℂ) + 1) *
        (((x : ℂ) - 1) • vVar 0 1 + ((x : ℂ) + 1) • vVar 1 1) ^ (n - 1)
    InUmbralDomain P ∧
      Complex.ofReal ((sjPolyBeta ℝ β n).eval x) =
        (Ring.choose (2 * (n : ℂ) + (β : ℂ) - 1) n)⁻¹ * Complex.Gamma ((n : ℂ) + (β : ℂ) + 1) *
          ((x : ℂ) - 1) * umbralEval P := by
  rw [ofReal_eval_sjPolyBeta]
  exact sjPolyBeta_eval_eq_umbralEval (isNotNonposInt_ofReal_add_one hβ) hn (x : ℂ)

/-! ### Section 4.2: Rescaled Sobolev-Jacobi Polynomials `P_n^{(-1, \beta)}` (L700–701) -/

/-- Rescaled Sobolev-Jacobi polynomials `P_n^{(-1, \beta)}(X)` (L700–701): `P_0 = 1` and
`P_n = \binom{2n + \beta - 1}{n} \Gamma(n + \beta + 1)^{-1} \tilde{P}_n^{(-1, \beta)}`. -/
def rescaledSJPolyBeta (β : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | n => (Ring.choose (2 * (n : ℂ) + β - 1) n / Complex.Gamma ((n : ℂ) + β + 1)) •
      sjPolyBeta ℂ β n

@[simp]
theorem rescaledSJPolyBeta_zero (β : ℂ) : rescaledSJPolyBeta β 0 = 1 := by rfl

theorem rescaledSJPolyBeta_of_one_le (β : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    rescaledSJPolyBeta β n =
      (Ring.choose (2 * (n : ℂ) + β - 1) n / Complex.Gamma ((n : ℂ) + β + 1)) •
        sjPolyBeta ℂ β n := by
  rcases n with _ | m <;> [omega; rfl]

/-- Closed Gamma-sum formula for `P_n^{(-1, \beta)}(z)` (`n ≥ 1`, `β ∈ ℂ \ ℤ_{< 0}`). -/
theorem eval_rescaledSJPolyBeta_eq_gamma_sum {β : ℂ} (hβ : IsNotNonposInt (β + 1))
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (rescaledSJPolyBeta β n).eval z =
      ∑ k ∈ Finset.range n,
        (Nat.choose (n - 1) k : ℂ) * (z - 1) ^ (n - k) * (z + 1) ^ k /
          (Complex.Gamma (((n - k : ℕ) : ℂ) + 1) * Complex.Gamma (β + (k : ℂ) + 1)) := by
  rw [rescaledSJPolyBeta_of_one_le β hn, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, sjPolyBeta_eval_eq_gamma_sum hβ hn z]
  have hch := ring_choose_two_mul_add_sub_one_ne_zero hβ hn
  have hG : Complex.Gamma ((n : ℂ) + β + 1) ≠ 0 := by
    rw [show (n : ℂ) + β + 1 = β + 1 + (n : ℂ) by ring]
    exact isNotNonposInt_Gamma_ne_zero (isNotNonposInt_add_nat hβ n)
  field_simp [hch, hG]

/-- Umbral integral representation of `P_n^{(-1, \beta)}(z)` (`n ≥ 1`, `β ∈ ℂ \ ℤ_{< 0}`). -/
theorem eval_rescaledSJPolyBeta_eq_umbralEval {β : ℂ} (hβ : IsNotNonposInt (β + 1))
    {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    let P : AddMonoidAlgebra ℂ ((Empty ⊕ Fin 2 ⊕ Empty) →₀ ℂ) :=
      vVar 0 2 * vVar 1 (β + 1) * ((z - 1) • vVar 0 1 + (z + 1) • vVar 1 1) ^ (n - 1)
    InUmbralDomain P ∧ (rescaledSJPolyBeta β n).eval z = (z - 1) * umbralEval P :=
  ⟨inUmbralDomain_empty_u _, by
    rw [eval_rescaledSJPolyBeta_eq_gamma_sum hβ hn z, gamma_sum_eq_umbralEval_expanded hβ n z,
      binomial_umbral_integrand β z hn]⟩

/-! ### Section 4.3: Tricomi-Bessel Functions `C_\alpha` (L722–727) -/

/-- Entire Tricomi-Bessel function
`C_\alpha(z) = \sum_{r \ge 0} (-z)^r / (r! \Gamma(r + \alpha + 1))` (L724). -/
def tricomiBessel (α z : ℂ) : ℂ := Complex.regularizedHGFun 0 {α + 1} (-z)

theorem tricomiBessel_def (α z : ℂ) :
    tricomiBessel α z = Complex.regularizedHGFun 0 {α + 1} (-z) := by rfl

theorem tricomiBessel_neg_eq_regularizedHGFun (α z : ℂ) :
    tricomiBessel α (-z) = Complex.regularizedHGFun 0 {α + 1} z := by
  rw [tricomiBessel_def, neg_neg]

/-- `tricomiBessel α` is an entire function on `ℂ`. -/
theorem analyticOnNhd_tricomiBessel (α : ℂ) : AnalyticOnNhd ℂ (tricomiBessel α) Set.univ :=
  fun z _ ↦ (Complex.analyticAt_regularizedHGFun_zero (-z)).comp analyticAt_id.neg

/-- Formal power series `C_\alpha(-Z) = \sum_{r \ge 0} Z^r / (r! \Gamma(r + \alpha + 1))`
(L724). -/
def tricomiBesselNegPS (α : ℂ) : PowerSeries ℂ :=
  mk fun r ↦ ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + α + 1))⁻¹

theorem tricomiBesselNegPS_def (α : ℂ) :
    tricomiBesselNegPS α =
      mk fun r ↦ ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + α + 1))⁻¹ := by rfl

@[simp]
theorem coeff_tricomiBesselNegPS (α : ℂ) (r : ℕ) :
    coeff r (tricomiBesselNegPS α) =
      ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + α + 1))⁻¹ := by
  simp [tricomiBesselNegPS_def]

/-- Formal power series `C_\alpha(Z) = \sum_{r \ge 0} (-1)^r Z^r / (r! \Gamma(r + \alpha + 1))`
(L724). -/
def tricomiBesselPS (α : ℂ) : PowerSeries ℂ :=
  mk fun r ↦ (-1 : ℂ) ^ r / ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + α + 1))

theorem tricomiBesselPS_def (α : ℂ) :
    tricomiBesselPS α =
      mk fun r ↦ (-1 : ℂ) ^ r / ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + α + 1)) := by rfl

@[simp]
theorem coeff_tricomiBesselPS (α : ℂ) (r : ℕ) :
    coeff r (tricomiBesselPS α) =
      (-1 : ℂ) ^ r / ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + α + 1)) := by
  simp [tricomiBesselPS_def]

theorem tricomiBesselPS_subst_neg_X (α : ℂ) :
    (tricomiBesselPS α).subst (-X) = tricomiBesselNegPS α := by
  rw [show (-X : PowerSeries ℂ) = C (-1 : ℂ) * X by simp]
  ext r
  rw [coeff_subst_C_mul_X, coeff_tricomiBesselPS, coeff_tricomiBesselNegPS, mul_div_assoc',
    ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_div]

/-- Power-series `HasSum` characterization of `C_\alpha(-z)` (L724, first equality). -/
theorem hasSum_tricomiBessel_neg (α z : ℂ) :
    HasSum (fun r : ℕ ↦ z ^ r / ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + α + 1)))
      (tricomiBessel α (-z)) := by
  rw [tricomiBessel_neg_eq_regularizedHGFun]
  have hz : z ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries 0 {α + 1}).radius := by
    rw [Complex.radius_regularizedHGFunSeries_zero_eq_top]; simp
  refine ((Complex.regularizedHGFunSeries 0 {α + 1}).hasSum hz).congr_fun fun r ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, Complex.regularizedHGFunSeries_coeff]
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, smul_eq_mul, div_eq_mul_inv, one_mul,
    show α + 1 + (r : ℂ) = (r : ℂ) + α + 1 by ring]

/-- Modified Bessel bridge `C_\alpha(-z) = z^{-\alpha/2} I_\alpha(2 \sqrt{z})` for all `z ≠ 0`
in `ℂ` (L724, second equality). -/
theorem tricomiBessel_neg_eq_besselI (α : ℂ) {z : ℂ} (hz : z ≠ 0) :
    tricomiBessel α (-z) = z ^ (-α / 2) * Complex.besselI α (2 * z ^ (1 / 2 : ℂ)) := by
  rw [Complex.besselI_def, mul_div_cancel_left₀ _ two_ne_zero]
  have hsq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    convert Complex.exp_log hz using 2; push_cast; ring
  have hlog : Complex.log (z ^ (1 / 2 : ℂ)) = Complex.log z * (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hz, Complex.log_exp] <;>
      simp only [Complex.mul_im, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
        Complex.one_im, zero_div, mul_zero, Complex.log_im] <;>
      linarith [Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, Real.pi_pos]
  have hne : z ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _
  have hpow : z ^ (-α / 2) * (z ^ (1 / 2 : ℂ)) ^ α = 1 := by
    rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hne, hlog, ← Complex.exp_add]
    have h0 : Complex.log z * (-α / 2) + Complex.log z * (1 / 2 : ℂ) * α = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [hsq, ← mul_assoc, hpow, one_mul, tricomiBessel_neg_eq_regularizedHGFun]

/-- Positive-real specialization of the modified Bessel bridge (L724). -/
theorem tricomiBessel_neg_ofReal_eq_besselI (α : ℂ) {x : ℝ} (hx : 0 < x) :
    tricomiBessel α (-(x : ℂ)) =
      (x : ℂ) ^ (-α / 2) * Complex.besselI α (2 * (Real.sqrt x : ℂ)) := by
  have hsqrt : ((x : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt x : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hx.le]
  rw [tricomiBessel_neg_eq_besselI α (Complex.ofReal_ne_zero.mpr hx.ne'), hsqrt]

/-- Real-order, positive-real bridge linking `tricomiBessel` directly to `Real.besselI`. -/
theorem tricomiBessel_neg_ofReal_eq_real_besselI (α : ℝ) {x : ℝ} (hx : 0 < x) :
    tricomiBessel (α : ℂ) (-(x : ℂ)) =
      ((x ^ (-α / 2) * Real.besselI α (2 * Real.sqrt x) : ℝ) : ℂ) := by
  rw [tricomiBessel_neg_ofReal_eq_besselI (α : ℂ) hx, Complex.ofReal_mul,
    Real.ofReal_besselI_of_pos α (by positivity), Complex.ofReal_cpow hx.le]; simp

/-- Formal power series umbral representation
`C_\alpha(-Z) = \hat{\mathbb{I}}(v^{\alpha+1} e^{v Z})` for `\alpha \in \mathbb{C} \setminus
\mathbb{Z}_{< 0}` (L724, third equality). -/
theorem umbralEvalPS_tricomiBesselNegPS {α : ℂ} (hα : IsNotNonposInt (α + 1)) :
    let S : PowerSeries (AddMonoidAlgebra ℂ ((Empty ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
      mk fun r ↦ ((r.factorial : ℂ)⁻¹) • (vVar () (α + 1) * (vVar () 1) ^ r)
    InUmbralPSDomain S ∧ umbralEvalPS S = tricomiBesselNegPS α := by
  refine ⟨inUmbralPSDomain_empty_u _, PowerSeries.ext fun r ↦ ?_⟩
  rw [coeff_umbralEvalPS, coeff_mk, coeff_tricomiBesselNegPS, map_smul, smul_eq_mul, vVar_pow,
    mul_one, vVar_mul_vVar,
    umbralEval_vVar () (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hα r)),
    show α + 1 + (r : ℂ) = (r : ℂ) + α + 1 by ring, mul_inv]

/-- Analytic umbral series representation `C_\alpha(-z) = \hat{\mathbb{I}}(v^{\alpha+1} e^{v z})`
for `\alpha \in \mathbb{C} \setminus \mathbb{Z}_{< 0}` and all `z : ℂ` (L724). -/
theorem umbralIntSeries_tricomiBessel_neg {α : ℂ} (hα : IsNotNonposInt (α + 1)) (z : ℂ) :
    let f : ℕ → AddMonoidAlgebra ℂ ((Empty ⊕ Unit ⊕ Empty) →₀ ℂ) :=
      fun r ↦ (z ^ r / (r.factorial : ℂ)) • vVar () ((r : ℂ) + α + 1)
    InUmbralSeriesDomain emptyAlgHom f ∧
      umbralIntSeries emptyAlgHom f = tricomiBessel α (-z) := by
  intro f
  have hterm : ∀ r : ℕ, emptyAlgHom (umbralInt (f r)) =
      z ^ r / ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + α + 1)) := fun r ↦ by
    rw [← umbralEval_def]; dsimp only [f]
    have hne : (r : ℂ) + α + 1 ≠ 0 := by
      rw [show (r : ℂ) + α + 1 = α + 1 + (r : ℂ) by ring]
      exact isNotNonposInt_ne_zero (isNotNonposInt_add_nat hα r)
    rw [map_smul, smul_eq_mul, umbralEval_vVar () hne]; ring
  have hs : HasSum (fun r ↦ emptyAlgHom (umbralInt (f r))) (tricomiBessel α (-z)) := by
    simp_rw [hterm]; exact hasSum_tricomiBessel_neg α z
  exact ⟨(inUmbralSeriesDomain_iff _ _).mpr ⟨fun _ ↦ inUmbralDomain_empty_u _, hs.summable⟩,
    by rw [umbralIntSeries_def, hs.tsum_eq]⟩

/-! ### Section 4.4: 1-Shifted EGF `\mathcal{G}_{P_{1,1}}^{(-1, \beta)}` (Lemma 1) -/

/-- Scalar specialization (`𝒳 = Empty`) of `umbralIntPS_mul_disjoint` (Lemma 1). -/
theorem umbralEvalPS_mul_disjoint {𝒰 𝒱 : Type*} {P : (𝒰 ⊕ 𝒱 ⊕ Empty) → Prop}
    {S₁ S₂ : PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ Empty) →₀ ℂ))}
    (hP₁ : ∀ n, SupportedOn P (coeff n S₁))
    (hP₂ : ∀ n, SupportedOn (fun a ↦ ¬ P a) (coeff n S₂)) :
    umbralEvalPS (S₁ * S₂) = umbralEvalPS S₁ * umbralEvalPS S₂ := by
  have hmap : ∀ S : PowerSeries (AddMonoidAlgebra ℂ ((𝒰 ⊕ 𝒱 ⊕ Empty) →₀ ℂ)),
      umbralEvalPS S = (umbralIntPS S).map emptyAlgHom.toRingHom := fun S ↦ by
    ext n; rw [coeff_umbralEvalPS, coeff_map, coeff_umbralIntPS, umbralEval_def]; rfl
  rw [hmap, hmap, hmap, umbralIntPS_mul_disjoint hP₁ hP₂, map_mul]

/-- The 1-shifted exponential generating function
`\mathcal{G}_{P_{1,1}}^{(-1, \beta)}(\lambda; x) = \sum_{n \ge 0} (\lambda^n / n!) P_{n+1}(x)`
(L706). -/
def rescaledSJShiftedEGF (β x : ℂ) : PowerSeries ℂ :=
  egfOfSeq fun n ↦ (rescaledSJPolyBeta β (n + 1)).eval x

theorem rescaledSJShiftedEGF_def (β x : ℂ) :
    rescaledSJShiftedEGF β x = egfOfSeq fun n ↦ (rescaledSJPolyBeta β (n + 1)).eval x := by rfl

@[simp]
theorem coeff_rescaledSJShiftedEGF (β x : ℂ) (n : ℕ) :
    coeff n (rescaledSJShiftedEGF β x) =
      ((n.factorial : ℂ)⁻¹) * (rescaledSJPolyBeta β (n + 1)).eval x := by
  simp [rescaledSJShiftedEGF_def]

theorem rescaledSJShiftedEGF_eq_lacunaryEGF (β x : ℂ) :
    rescaledSJShiftedEGF β x = lacunaryEGF 1 1 fun n ↦ (rescaledSJPolyBeta β n).eval x := by
  ext n; simp

private lemma supportedOn_vVar {𝒰 𝒱 𝒳 : Type*} {P : (𝒰 ⊕ 𝒱 ⊕ 𝒳) → Prop}
    {v : 𝒱} (hv : P (Sum.inr (Sum.inl v))) (z : ℂ) :
    SupportedOn P (vVar (𝒰 := 𝒰) (𝒳 := 𝒳) v z) := by
  rw [vVar_def, genVar_def]
  exact supportedOn_genMonomial fun _ ha ↦ eq_of_mem_support_single_te ha ▸ hv

private lemma umbralEval_vVar_shift {𝒱 : Type*} (v : 𝒱) {α : ℂ} (hα : IsNotNonposInt (α + 1))
    (r : ℕ) :
    umbralEval (vVar (𝒰 := Empty) (𝒱 := 𝒱) (𝒳 := Empty) v (α + 1) * (vVar v 1) ^ r) =
      (Complex.Gamma ((r : ℂ) + α + 1))⁻¹ := by
  rw [vVar_pow, mul_one, vVar_mul_vVar,
    umbralEval_vVar v (isNotNonposInt_ne_zero (isNotNonposInt_add_nat hα r)),
    show α + 1 + (r : ℂ) = (r : ℂ) + α + 1 by ring]

private lemma antidiagonal_sum_vVar_eq_pow (β x : ℂ) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
        (((p.1.factorial : ℂ)⁻¹ * (x - 1) ^ p.1) •
          (vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 0 2 * (vVar 0 1) ^ p.1)) *
        (((p.2.factorial : ℂ)⁻¹ * (x + 1) ^ p.2) •
          (vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 1 (β + 1) * (vVar 1 1) ^ p.2)) =
      ((n.factorial : ℂ)⁻¹) •
        (vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 0 2 * vVar 1 (β + 1) *
          ((x - 1) • vVar 0 1 + (x + 1) • vVar 1 1) ^ n) := by
  rw [add_pow, Finset.mul_sum, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcast : (Nat.choose n k : ℂ) * ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) =
      (n.factorial : ℂ) := by
    exact_mod_cast (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkle] :
      Nat.choose n k * (k.factorial * (n - k).factorial) = n.factorial)
  have hfac : ((k.factorial : ℂ)⁻¹ * ((n - k).factorial : ℂ)⁻¹) =
      ((n.factorial : ℂ)⁻¹) * (Nat.choose n k : ℂ) := by
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hch0 : (Nat.choose n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkle).ne'
    rw [← hcast]; field_simp [hk0, hnk0, hch0]
  rw [smul_pow, smul_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul]
  dsimp only; congr 1
  · calc ((k.factorial : ℂ)⁻¹ * (x - 1) ^ k) * (((n - k).factorial : ℂ)⁻¹ * (x + 1) ^ (n - k))
        = ((k.factorial : ℂ)⁻¹ * ((n - k).factorial : ℂ)⁻¹) *
            ((x - 1) ^ k * (x + 1) ^ (n - k)) := by ring
      _ = ((n.factorial : ℂ)⁻¹) * (Nat.choose n k : ℂ) * ((x - 1) ^ k * (x + 1) ^ (n - k)) := by
          rw [hfac]
      _ = _ := by ring
  · ring

/-- Umbral power-series derivation and factorization `(*)` of the 1-shifted EGF
`\mathcal{G}_{P_{1,1}}^{(-1, \beta)}(\lambda; x)` via Lemma 1 (Eq. (59a)). -/
theorem rescaledSJShiftedEGF_eq_umbralEvalPS {β : ℂ} (hβ : IsNotNonposInt (β + 1)) (x : ℂ) :
    let S_joint : PowerSeries (AddMonoidAlgebra ℂ ((Empty ⊕ Fin 2 ⊕ Empty) →₀ ℂ)) :=
      mk fun n ↦ ((n.factorial : ℂ)⁻¹) •
        (vVar 0 2 * vVar 1 (β + 1) * ((x - 1) • vVar 0 1 + (x + 1) • vVar 1 1) ^ n)
    let S_1 : PowerSeries (AddMonoidAlgebra ℂ ((Empty ⊕ Fin 2 ⊕ Empty) →₀ ℂ)) :=
      mk fun n ↦ (((n.factorial : ℂ)⁻¹) * (x - 1) ^ n) • (vVar 0 2 * (vVar 0 1) ^ n)
    let S_β : PowerSeries (AddMonoidAlgebra ℂ ((Empty ⊕ Fin 2 ⊕ Empty) →₀ ℂ)) :=
      mk fun n ↦ (((n.factorial : ℂ)⁻¹) * (x + 1) ^ n) • (vVar 1 (β + 1) * (vVar 1 1) ^ n)
    InUmbralPSDomain S_joint ∧
      rescaledSJShiftedEGF β x = (x - 1) • umbralEvalPS S_joint ∧
      umbralEvalPS S_joint = umbralEvalPS S_1 * umbralEvalPS S_β := by
  intro S_joint S_1 S_β
  have hprod : S_1 * S_β = S_joint := PowerSeries.ext fun n ↦ by
    rw [coeff_mul]; simp only [S_1, S_β, S_joint, coeff_mk]
    exact antidiagonal_sum_vVar_eq_pow β x n
  refine ⟨inUmbralPSDomain_empty_u _, PowerSeries.ext fun n ↦ ?_, ?_⟩
  · rw [coeff_rescaledSJShiftedEGF, map_smul, coeff_umbralEvalPS, smul_eq_mul]
    dsimp only [S_joint]
    rw [coeff_mk, map_smul, smul_eq_mul,
      (eval_rescaledSJPolyBeta_eq_umbralEval hβ (Nat.succ_pos n) x).2, Nat.succ_sub_one]; ring
  · rw [← hprod]
    let P : Empty ⊕ Fin 2 ⊕ Empty → Prop := fun a ↦ Sum.inr (Sum.inl 0) = a
    refine umbralEvalPS_mul_disjoint (P := P) (fun n ↦ ?_) (fun n ↦ ?_)
    · simp only [S_1, coeff_mk, vVar_pow]
      exact supportedOn_smul _ (supportedOn_mul (supportedOn_vVar rfl _) (supportedOn_vVar rfl _))
    · simp only [S_β, coeff_mk, vVar_pow]
      have hne : ¬ P (Sum.inr (Sum.inl 1)) := fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (Sum.inr.inj h))
      exact supportedOn_smul _ (supportedOn_mul (supportedOn_vVar hne _) (supportedOn_vVar hne _))

/-- Formal power series formula for the 1-shifted EGF of rescaled SJ polynomials (L719):
`\mathcal{G}_{P_{1,1}}^{(-1, \beta)}(\lambda; x) = (x - 1) C_1(-\lambda(x-1))`
`\cdot C_\beta(-\lambda(x+1))`. -/
theorem rescaledSJShiftedEGF_eq_tricomiBesselNegPS {β : ℂ} (hβ : IsNotNonposInt (β + 1)) (x : ℂ) :
    rescaledSJShiftedEGF β x =
      C (x - 1) * (tricomiBesselNegPS 1).subst (C (x - 1) * X) *
        (tricomiBesselNegPS β).subst (C (x + 1) * X) := by
  obtain ⟨_, hegf, hfac⟩ := rescaledSJShiftedEGF_eq_umbralEvalPS hβ x
  have h1 : IsNotNonposInt ((1 : ℂ) + 1) := by simpa using isNotNonposInt_nat_add_one 1
  have hsmul : ∀ (c : ℂ) (F : PowerSeries ℂ), c • F = C c * F := fun c F ↦ by
    ext n; simp [coeff_C_mul]
  rw [hegf, hfac, hsmul, mul_assoc]; congr 1; congr 1
  · ext r
    rw [coeff_umbralEvalPS, coeff_mk, coeff_subst_C_mul_X, coeff_tricomiBesselNegPS, map_smul,
      smul_eq_mul, show (2 : ℂ) = (1 : ℂ) + 1 by norm_num,
      umbralEval_vVar_shift (0 : Fin 2) h1 r, mul_inv]; ring
  · ext r
    rw [coeff_umbralEvalPS, coeff_mk, coeff_subst_C_mul_X, coeff_tricomiBesselNegPS, map_smul,
      smul_eq_mul, umbralEval_vVar_shift (1 : Fin 2) hβ r, mul_inv]; ring

private lemma hasSum_antidiagonal_of_prod {a b : ℕ → ℂ} {h : ℕ × ℕ → ℂ} {s : ℂ}
    (ha : Summable a) (hb : Summable b) (hmul : ∀ p, h p = a p.1 * b p.2)
    (hprod : Summable h) (htsum : ∑' p, h p = s) :
    HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, h p) s := by
  have hprod' : Summable fun p : ℕ × ℕ ↦ a p.1 * b p.2 := hprod.congr hmul
  have hs := (summable_sum_mul_antidiagonal_of_summable_mul hprod').hasSum
  have hts : (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) = s := by
    rw [← ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb hprod', ha.tsum_mul_tsum hb hprod',
      ← tsum_congr hmul, htsum]
  rw [hts] at hs
  exact hs.congr_fun fun n ↦ Finset.sum_congr rfl fun p _ ↦ hmul p

/-- Analytic `HasSum` formula for the 1-shifted EGF over `ℂ` (L706–721), proved via
`umbralIntSeries_mul_disjoint_complex` (Lemma 1). -/
theorem hasSum_rescaledSJShiftedEGF {β : ℂ} (hβ : IsNotNonposInt (β + 1)) (lam x : ℂ) :
    HasSum (fun n : ℕ ↦ (lam ^ n / (n.factorial : ℂ)) * (rescaledSJPolyBeta β (n + 1)).eval x)
      ((x - 1) * tricomiBessel 1 (-lam * (x - 1)) * tricomiBessel β (-lam * (x + 1))) := by
  have h1 : IsNotNonposInt ((1 : ℂ) + 1) := by simpa using isNotNonposInt_nat_add_one 1
  let f : ℕ → AddMonoidAlgebra ℂ ((Empty ⊕ Fin 2 ⊕ Empty) →₀ ℂ) :=
    fun r ↦ ((lam * (x - 1)) ^ r / (r.factorial : ℂ)) • (vVar 0 2 * (vVar 0 1) ^ r)
  let g : ℕ → AddMonoidAlgebra ℂ ((Empty ⊕ Fin 2 ⊕ Empty) →₀ ℂ) :=
    fun s ↦ ((lam * (x + 1)) ^ s / (s.factorial : ℂ)) • (vVar 1 (β + 1) * (vVar 1 1) ^ s)
  have hsf :
      HasSum (fun r ↦ emptyAlgHom (umbralInt (f r))) (tricomiBessel 1 (-lam * (x - 1))) := by
    rw [show -lam * (x - 1) = -(lam * (x - 1)) by ring]
    refine (hasSum_tricomiBessel_neg 1 (lam * (x - 1))).congr_fun fun r ↦ ?_
    rw [← umbralEval_def]; dsimp only [f]
    rw [map_smul, smul_eq_mul, show (2 : ℂ) = (1 : ℂ) + 1 by norm_num,
      umbralEval_vVar_shift (0 : Fin 2) h1 r]; ring
  have hsg :
      HasSum (fun s ↦ emptyAlgHom (umbralInt (g s))) (tricomiBessel β (-lam * (x + 1))) := by
    rw [show -lam * (x + 1) = -(lam * (x + 1)) by ring]
    refine (hasSum_tricomiBessel_neg β (lam * (x + 1))).congr_fun fun s ↦ ?_
    rw [← umbralEval_def]; dsimp only [g]
    rw [map_smul, smul_eq_mul, umbralEval_vVar_shift (1 : Fin 2) hβ s]; ring
  let P : Empty ⊕ Fin 2 ⊕ Empty → Prop := fun a ↦ Sum.inr (Sum.inl 0) = a
  have hP1 : ∀ r, SupportedOn P (f r) := fun r ↦ by
    dsimp only [f]; rw [vVar_pow]
    exact supportedOn_smul _ (supportedOn_mul (supportedOn_vVar rfl _) (supportedOn_vVar rfl _))
  have hP2 : ∀ s, SupportedOn (fun a ↦ ¬ P a) (g s) := fun s ↦ by
    dsimp only [g]; rw [vVar_pow]
    have hne : ¬ P (Sum.inr (Sum.inl 1)) := fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (Sum.inr.inj h))
    exact supportedOn_smul _ (supportedOn_mul (supportedOn_vVar hne _) (supportedOn_vVar hne _))
  obtain ⟨hdom_prod, htsum_prod⟩ := umbralIntSeries_mul_disjoint_complex emptyAlgHom hP1 hP2
    ((inUmbralSeriesDomain_iff _ _).mpr ⟨fun _ ↦ inUmbralDomain_empty_u _, hsf.summable⟩)
    ((inUmbralSeriesDomain_iff _ _).mpr ⟨fun _ ↦ inUmbralDomain_empty_u _, hsg.summable⟩)
  have hmul : ∀ p : ℕ × ℕ, emptyAlgHom (umbralInt (f p.1 * g p.2)) =
      emptyAlgHom (umbralInt (f p.1)) * emptyAlgHom (umbralInt (g p.2)) := fun p ↦ by
    rw [umbralInt_mul_disjoint (hP1 p.1) (hP2 p.2), map_mul]
  have hts : (∑' p : ℕ × ℕ, emptyAlgHom (umbralInt (f p.1 * g p.2))) =
      tricomiBessel 1 (-lam * (x - 1)) * tricomiBessel β (-lam * (x + 1)) := by
    rw [umbralIntSeries_def, umbralIntSeries_def, umbralIntSeries_def,
      hsf.tsum_eq, hsg.tsum_eq] at htsum_prod
    exact htsum_prod
  have hanti_hasSum := hasSum_antidiagonal_of_prod hsf.summable hsg.summable hmul
    ((inUmbralSeriesDomain_iff _ _).mp hdom_prod).2 hts
  have hanti_term : ∀ n : ℕ,
      (x - 1) * (∑ p ∈ Finset.antidiagonal n, emptyAlgHom (umbralInt (f p.1 * g p.2))) =
        (lam ^ n / (n.factorial : ℂ)) * (rescaledSJPolyBeta β (n + 1)).eval x := fun n ↦ by
    have hsum_alg : ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 =
        (lam ^ n) • ∑ p ∈ Finset.antidiagonal n,
          (((p.1.factorial : ℂ)⁻¹ * (x - 1) ^ p.1) •
            (vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 0 2 * (vVar 0 1) ^ p.1)) *
          (((p.2.factorial : ℂ)⁻¹ * (x + 1) ^ p.2) •
            (vVar (𝒰 := Empty) (𝒱 := Fin 2) (𝒳 := Empty) 1 (β + 1) * (vVar 1 1) ^ p.2)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [f, g]
      rw [mul_pow, mul_pow, div_eq_inv_mul, div_eq_inv_mul, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_smul, ← Finset.mem_antidiagonal.mp hp, pow_add]
      congr 1; ring
    have hstep : (∑ p ∈ Finset.antidiagonal n, emptyAlgHom (umbralInt (f p.1 * g p.2))) =
        umbralEval (∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ (umbralEval_def _).symm
    rw [hstep, hsum_alg, antidiagonal_sum_vVar_eq_pow β x n, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, (eval_rescaledSJPolyBeta_eq_umbralEval hβ (Nat.succ_pos n) x).2,
      Nat.succ_sub_one]; ring
  have hscaled := hanti_hasSum.mul_left (x - 1)
  rw [← mul_assoc] at hscaled
  exact hscaled.congr_fun fun n ↦ (hanti_term n).symm

/-- Real-parameter (`β > -1`) specialization of `hasSum_rescaledSJShiftedEGF` (L706–721). -/
theorem hasSum_rescaledSJShiftedEGF_real {β : ℝ} (hβ : -1 < β) (lam x : ℂ) :
    HasSum (fun n : ℕ ↦
        (lam ^ n / (n.factorial : ℂ)) * (rescaledSJPolyBeta (β : ℂ) (n + 1)).eval x)
      ((x - 1) * tricomiBessel 1 (-lam * (x - 1)) * tricomiBessel (β : ℂ) (-lam * (x + 1))) :=
  hasSum_rescaledSJShiftedEGF (isNotNonposInt_ofReal_add_one hβ) lam x

/-! ### Section 4.5: Non-Shifted EGF `\mathcal{G}_{P_{1,0}}^{(-1, \beta)}` and Note 4 (Eq. (59b)) -/

/-- The non-shifted exponential generating function
`\mathcal{G}_{P_{1,0}}^{(-1, \beta)}(\lambda; x) = \sum_{n \ge 0} (\lambda^n / n!) P_n(x)`
(L732). -/
def rescaledSJEGF (β x : ℂ) : PowerSeries ℂ :=
  egfOfSeq fun n ↦ (rescaledSJPolyBeta β n).eval x

theorem rescaledSJEGF_def (β x : ℂ) :
    rescaledSJEGF β x = egfOfSeq fun n ↦ (rescaledSJPolyBeta β n).eval x := by rfl

@[simp]
theorem coeff_rescaledSJEGF (β x : ℂ) (n : ℕ) :
    coeff n (rescaledSJEGF β x) =
      ((n.factorial : ℂ)⁻¹) * (rescaledSJPolyBeta β n).eval x := by
  simp [rescaledSJEGF_def]

/-- Formal derivative link
`\partial_\lambda \mathcal{G}_{P_{1,0}}^{(-1,\beta)} = \mathcal{G}_{P_{1,1}}^{(-1,\beta)}`. -/
theorem derivative_rescaledSJEGF (β x : ℂ) :
    derivative (rescaledSJEGF β x) = rescaledSJShiftedEGF β x := by
  ext n
  rw [coeff_derivative, coeff_rescaledSJEGF, coeff_rescaledSJShiftedEGF, Nat.factorial_succ]
  push_cast
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn1]

/-- Term-by-term formal integration link between unshifted and 1-shifted EGF (L732). -/
theorem rescaledSJEGF_eq_one_add_antideriv (β x : ℂ) :
    rescaledSJEGF β x =
      1 + mk fun n ↦
        if n = 0 then 0 else ((n : ℂ)⁻¹) * coeff (n - 1) (rescaledSJShiftedEGF β x) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    simp only [map_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_mk,
      Nat.add_sub_cancel, coeff_rescaledSJEGF, coeff_rescaledSJShiftedEGF, Nat.factorial_succ]
    push_cast; rw [mul_inv]; ring

/-- The formal umbral power series `C_1(-\lambda u v (x - 1)) C_\beta(-\lambda u v (x + 1))`
over `AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)` appearing in L734. -/
def tricomiProductUV (β x : ℂ) :
    PowerSeries (AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
  let R := AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)
  let uv : R := uVar () 1 * vVar () 1
  ((tricomiBesselNegPS 1).map (algebraMap ℂ R)).subst (C ((x - 1) • uv) * X) *
    ((tricomiBesselNegPS β).map (algebraMap ℂ R)).subst (C ((x + 1) • uv) * X)

theorem tricomiProductUV_def (β x : ℂ) :
    let R := AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)
    let uv : R := uVar () 1 * vVar () 1
    tricomiProductUV β x =
      ((tricomiBesselNegPS 1).map (algebraMap ℂ R)).subst (C ((x - 1) • uv) * X) *
        ((tricomiBesselNegPS β).map (algebraMap ℂ R)).subst (C ((x + 1) • uv) * X) := by rfl

/-- Coefficient formula for `tricomiProductUV β x` in terms of the Tricomi-Bessel product. -/
theorem coeff_tricomiProductUV (β x : ℂ) (n : ℕ) :
    coeff n (tricomiProductUV β x) =
      (coeff n ((tricomiBesselNegPS 1).subst (C (x - 1) * X) *
          (tricomiBesselNegPS β).subst (C (x + 1) * X))) •
        (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () 1 * vVar () 1) ^ n := by
  rw [tricomiProductUV_def, coeff_mul, coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [coeff_subst_C_mul_X_alg, coeff_subst_C_mul_X_alg, coeff_subst_C_mul_X, coeff_subst_C_mul_X,
    smul_pow, smul_pow, smul_smul, smul_smul, smul_mul_smul_comm, ← pow_add,
    Finset.mem_antidiagonal.mp hp]; congr 1; ring

private lemma mul_coeff_tricomiProduct_eq_shifted {β : ℂ} (hβ : IsNotNonposInt (β + 1))
    (x : ℂ) (m : ℕ) :
    (x - 1) * coeff m ((tricomiBesselNegPS 1).subst (C (x - 1) * X) *
        (tricomiBesselNegPS β).subst (C (x + 1) * X)) =
      coeff m (rescaledSJShiftedEGF β x) := by
  rw [rescaledSJShiftedEGF_eq_tricomiBesselNegPS hβ x, mul_assoc, coeff_C_mul]

private lemma umbralEval_uVar_mul_vVar_of_ne_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    umbralEval (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () a * vVar () b) =
      Complex.Gamma a * (Complex.Gamma b)⁻¹ := by
  have hdisj := disjoint_support_single_te
    (a := (Sum.inl () : Unit ⊕ Unit ⊕ Empty)) (b := Sum.inr (Sum.inl ()))
    (fun h ↦ by cases h) a b
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, umbralEval_genMonomial,
    umbralMonomialWeight_add_of_disjoint hdisj, umbralMonomialWeight_single_u,
    umbralMonomialWeight_single_v, ite_eq_right_iff.mpr (fun h ↦ (ha h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hb h).elim)]

private lemma inUmbralDomain_smul_uVar_vVar (c : ℂ) {a : ℂ}
    (ha : a ≠ 0 → IsNotNonposInt a) (b : ℂ) :
    InUmbralDomain (c • (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () a * vVar () b)) := by
  rw [inUmbralDomain_iff]; intro α hα
  rw [uVar_def, vVar_def, genVar_def, genVar_def, genMonomial_mul, genMonomial_def,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single] at hα
  have hαeq := eq_of_mem_support_single_te hα; subst hαeq
  rw [isAdmissibleExp_iff]; intro u hu; cases u
  have heval :
      ((Finsupp.single (Sum.inl () : Unit ⊕ Unit ⊕ Empty) a +
        Finsupp.single (Sum.inr (Sum.inl ())) b : (Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) (Sum.inl ()) =
      a := by simp
  rw [heval] at hu ⊢; exact ha hu

/-- Formalization Note 4 witness (Eq. (59b)): at `β = 0` (`β > -1`) and `x = 2`, the printed
integrand `v C_1(-\lambda uv (x - 1)) C_\beta(-\lambda uv (x + 1))` lies inside
`dom(\hat{\mathbb{I}})`, yet its `\lambda^2`-coefficient after `\hat{\mathbb{I}}` equals `7 / 2`
whereas `\mathrm{coeff}_2(\mathcal{G}_{P_{1,0}}^{(-1, 0)}(\lambda; 2)) = 7 / 4`. -/
theorem rescaledSJEGF_coeff_two_paper_prefactor_ne :
    let S_paper : PowerSeries (AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
      C (vVar () 1) * tricomiProductUV 0 2
    (-1 : ℝ) < 0 ∧ InUmbralPSDomain S_paper ∧
      coeff 2 (rescaledSJEGF 0 2) = 7 / 4 ∧
      coeff 2 (1 + X * ((2 - 1 : ℂ) • umbralEvalPS S_paper)) = 7 / 2 ∧
      coeff 2 (1 + X * ((2 - 1 : ℂ) • umbralEvalPS S_paper)) ≠ coeff 2 (rescaledSJEGF 0 2) ∧
      1 + X * ((2 - 1 : ℂ) • umbralEvalPS S_paper) ≠ rescaledSJEGF 0 2 := by
  intro S_paper
  have hcoeff_S : ∀ m : ℕ, coeff m S_paper =
      (coeff m ((tricomiBesselNegPS 1).subst (C (2 - 1 : ℂ) * X) *
          (tricomiBesselNegPS 0).subst (C (2 + 1 : ℂ) * X))) •
        (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () (m : ℂ) * vVar () ((m : ℂ) + 1)) := by
    intro m; dsimp only [S_paper]
    rw [coeff_C_mul, coeff_tricomiProductUV, mul_smul_comm, mul_pow, uVar_pow, vVar_pow, mul_one]
    congr 1
    calc vVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () 1 * (uVar () (m : ℂ) * vVar () (m : ℂ))
        = uVar () (m : ℂ) * (vVar () (m : ℂ) * vVar () 1) := by ring
      _ = uVar () (m : ℂ) * vVar () ((m : ℂ) + 1) := by rw [vVar_mul_vVar]
  have hdom : InUmbralPSDomain S_paper := (inUmbralPSDomain_iff _).mpr fun m ↦ by
    rw [hcoeff_S m]
    refine inUmbralDomain_smul_uVar_vVar _ (fun hm ↦ ?_) _
    cases m with
    | zero => exact (hm (by simp)).elim
    | succ k => simpa using isNotNonposInt_nat_add_one k
  have h0 : IsNotNonposInt ((0 : ℂ) + 1) := by simpa using isNotNonposInt_nat_add_one 0
  have hP2 : (rescaledSJPolyBeta 0 2).eval 2 = 7 / 2 := by
    rw [eval_rescaledSJPolyBeta_eq_gamma_sum h0 (by decide : 1 ≤ 2) 2, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton]
    norm_num [show ((2 : ℕ) : ℂ) + 1 = (3 : ℂ) by norm_num,
      show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_one]
  have hlhs : coeff 2 (rescaledSJEGF 0 2) = 7 / 4 := by
    rw [coeff_rescaledSJEGF, hP2]; norm_num [Nat.factorial]
  have hrhs : coeff 2 (1 + X * ((2 - 1 : ℂ) • umbralEvalPS S_paper)) = 7 / 2 := by
    rw [map_add, coeff_one, ite_eq_right_iff.mpr (by decide), zero_add, coeff_succ_X_mul,
      map_smul, coeff_umbralEvalPS, smul_eq_mul, hcoeff_S 1, map_smul, smul_eq_mul,
      umbralEval_uVar_mul_vVar_of_ne_zero (by norm_num) (by norm_num), ← mul_assoc,
      mul_coeff_tricomiProduct_eq_shifted h0 2 1, coeff_rescaledSJShiftedEGF, hP2, Nat.cast_one,
      Complex.Gamma_one, show (1 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hne : coeff 2 (1 + X * ((2 - 1 : ℂ) • umbralEvalPS S_paper)) ≠
      coeff 2 (rescaledSJEGF 0 2) := by rw [hlhs, hrhs]; norm_num
  exact ⟨by norm_num, hdom, hlhs, hrhs, hne, fun h ↦ hne (congrArg (coeff 2) h)⟩

private lemma coeff_repaired_umbral_series (β x : ℂ) (m : ℕ) :
    coeff m (C (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () 1 * vVar () 2) *
        tricomiProductUV β x) =
      (coeff m ((tricomiBesselNegPS 1).subst (C (x - 1) * X) *
          (tricomiBesselNegPS β).subst (C (x + 1) * X))) •
        (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () ((m : ℂ) + 1) *
          vVar () ((m : ℂ) + 2)) := by
  rw [coeff_C_mul, coeff_tricomiProductUV, mul_smul_comm, mul_pow, uVar_pow, vVar_pow, mul_one]
  congr 1
  calc (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () 1 * vVar () 2) *
        (uVar () (m : ℂ) * vVar () (m : ℂ))
      = (uVar () (m : ℂ) * uVar () 1) * (vVar () (m : ℂ) * vVar () 2) := by ring
    _ = uVar () ((m : ℂ) + 1) * vVar () ((m : ℂ) + 2) := by rw [uVar_mul_uVar, vVar_mul_vVar]

private lemma umbralEval_uVar_succ_vVar_succ_succ (m : ℕ) :
    umbralEval (uVar (𝒰 := Unit) (𝒱 := Unit) (𝒳 := Empty) () ((m : ℂ) + 1) *
        vVar () ((m : ℂ) + 2)) = ((m : ℂ) + 1)⁻¹ := by
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm2 : (m : ℂ) + 2 ≠ 0 := by
    rw [show (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [umbralEval_uVar_mul_vVar_of_ne_zero hm1 hm2,
    show (m : ℂ) + 2 = ((m : ℂ) + 1) + 1 by ring, Complex.Gamma_add_one _ hm1]
  have hGm := isNotNonposInt_Gamma_ne_zero (isNotNonposInt_nat_add_one m)
  field_simp [hm1, hGm]

/-- Sharp repaired formal power series identity for the non-shifted EGF (repairing L733–735 by
replacing prefactor `v` with `u v^2`). -/
theorem rescaledSJEGF_eq_repaired_umbralEvalPS {β : ℂ} (hβ : IsNotNonposInt (β + 1)) (x : ℂ) :
    let S_rep : PowerSeries (AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
      C (uVar () 1 * vVar () 2) * tricomiProductUV β x
    InUmbralPSDomain S_rep ∧
      rescaledSJEGF β x = 1 + X * ((x - 1) • umbralEvalPS S_rep) := by
  intro S_rep
  refine ⟨(inUmbralPSDomain_iff _).mpr fun m ↦ by
      rw [coeff_repaired_umbral_series]
      exact inUmbralDomain_smul_uVar_vVar _ (fun _ ↦ isNotNonposInt_nat_add_one m) _,
    PowerSeries.ext fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ m =>
    rw [map_add, coeff_one, ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m h).elim), zero_add,
      coeff_succ_X_mul, map_smul, coeff_umbralEvalPS, smul_eq_mul, coeff_repaired_umbral_series,
      map_smul, smul_eq_mul, umbralEval_uVar_succ_vVar_succ_succ, ← mul_assoc,
      mul_coeff_tricomiProduct_eq_shifted hβ x m, coeff_rescaledSJShiftedEGF,
      coeff_rescaledSJEGF, Nat.factorial_succ]; push_cast; rw [mul_inv]; ring

/-- Analytic `HasSum` version of the repaired non-shifted EGF identity (L732–735 with prefactor
`u v^2`) for all `β ∈ ℂ \ ℤ_{< 0}` and `lam, x ∈ ℂ`. -/
theorem hasSum_rescaledSJEGF_repaired {β : ℂ} (hβ : IsNotNonposInt (β + 1)) (lam x : ℂ) :
    let S_rep : PowerSeries (AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
      C (uVar () 1 * vVar () 2) * tricomiProductUV β x
    let f : ℕ → AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ) :=
      fun m ↦ (lam ^ m) • coeff m S_rep
    InUmbralSeriesDomain emptyAlgHom f ∧
      HasSum (fun n : ℕ ↦ (lam ^ n / (n.factorial : ℂ)) * (rescaledSJPolyBeta β n).eval x)
        (1 + lam * (x - 1) * umbralIntSeries emptyAlgHom f) := by
  intro S_rep f
  let a : ℕ → ℂ := fun r ↦
    (lam * (x - 1)) ^ r / ((r.factorial : ℂ) * Complex.Gamma ((r : ℂ) + 1 + 1))
  let b : ℕ → ℂ := fun s ↦
    (lam * (x + 1)) ^ s / ((s.factorial : ℂ) * Complex.Gamma ((s : ℂ) + β + 1))
  have hcauchy_norm : Summable fun m : ℕ ↦ ‖∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2‖ :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm
      (hasSum_tricomiBessel_neg 1 (lam * (x - 1))).summable.norm
      (hasSum_tricomiBessel_neg β (lam * (x + 1))).summable.norm
  have hval : ∀ m : ℕ, emptyAlgHom (umbralInt (f m)) =
      (∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2) * ((m : ℂ) + 1)⁻¹ := fun m ↦ by
    rw [← umbralEval_def]; dsimp only [f, S_rep]
    rw [map_smul, smul_eq_mul, coeff_repaired_umbral_series, map_smul, smul_eq_mul,
      umbralEval_uVar_succ_vVar_succ_succ, ← mul_assoc]; congr 1
    rw [coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [coeff_subst_C_mul_X, coeff_subst_C_mul_X, coeff_tricomiBesselNegPS,
      coeff_tricomiBesselNegPS]
    dsimp only [a, b]; rw [← Finset.mem_antidiagonal.mp hp, pow_add, mul_pow, mul_pow]; ring
  have hf_summable : Summable fun m ↦ emptyAlgHom (umbralInt (f m)) := by
    refine Summable.of_norm (hcauchy_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    rw [hval m, norm_mul, norm_inv]
    have hge : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    calc ‖∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2‖ * ‖(m : ℂ) + 1‖⁻¹
        ≤ ‖∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2‖ * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ hge
      _ = ‖∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2‖ := mul_one _
  refine ⟨(inUmbralSeriesDomain_iff _ _).mpr ⟨fun m ↦ by
      dsimp only [f, S_rep]; rw [coeff_repaired_umbral_series, smul_smul]
      exact inUmbralDomain_smul_uVar_vVar _ (fun _ ↦ isNotNonposInt_nat_add_one m) _,
    hf_summable⟩, ?_⟩
  have hshift : HasSum (fun m : ℕ ↦ lam * (x - 1) * emptyAlgHom (umbralInt (f m)))
      (lam * (x - 1) * umbralIntSeries emptyAlgHom f) := by
    rw [umbralIntSeries_def]; exact hf_summable.hasSum.mul_left (lam * (x - 1))
  have hsucc : ∀ m : ℕ,
      (lam ^ (m + 1) / ((m + 1).factorial : ℂ)) * (rescaledSJPolyBeta β (m + 1)).eval x =
        lam * (x - 1) * emptyAlgHom (umbralInt (f m)) := fun m ↦ by
    rw [← umbralEval_def]; dsimp only [f, S_rep]
    rw [map_smul, smul_eq_mul, coeff_repaired_umbral_series, map_smul, smul_eq_mul,
      umbralEval_uVar_succ_vVar_succ_succ]
    have hFm := mul_coeff_tricomiProduct_eq_shifted hβ x m
    calc (lam ^ (m + 1) / ((m + 1).factorial : ℂ)) * (rescaledSJPolyBeta β (m + 1)).eval x
        = (lam * lam ^ m) * coeff m (rescaledSJShiftedEGF β x) * ((m : ℂ) + 1)⁻¹ := by
          rw [coeff_rescaledSJShiftedEGF, pow_succ', Nat.factorial_succ]
          push_cast; rw [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [← hFm]; ring
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one] using hshift.congr_fun hsucc

/-- Real-parameter (`β > -1`) specialization of `hasSum_rescaledSJEGF_repaired`. -/
theorem hasSum_rescaledSJEGF_repaired_real {β : ℝ} (hβ : -1 < β) (lam x : ℂ) :
    let S_rep : PowerSeries (AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ)) :=
      C (uVar () 1 * vVar () 2) * tricomiProductUV (β : ℂ) x
    let f : ℕ → AddMonoidAlgebra ℂ ((Unit ⊕ Unit ⊕ Empty) →₀ ℂ) :=
      fun m ↦ (lam ^ m) • coeff m S_rep
    InUmbralSeriesDomain emptyAlgHom f ∧
      HasSum (fun n : ℕ ↦ (lam ^ n / (n.factorial : ℂ)) * (rescaledSJPolyBeta (β : ℂ) n).eval x)
        (1 + lam * (x - 1) * umbralIntSeries emptyAlgHom f) :=
  hasSum_rescaledSJEGF_repaired (isNotNonposInt_ofReal_add_one hβ) lam x

end Papers.arxiv_1810_09793
