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

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar Laurent Polynomials on $U(1)$ (Definition 3 of `arXiv:1806.10236`)

This module formalizes the scalar Laurent polynomial classes from Section 3.2 (Definition 3,
`main.tex:409–435`) of Jeongwan Haah, *Product Decomposition of Periodic Functions in Quantum
Signal Processing* (`arXiv:1806.10236`):

- `evalC`: evaluation of $f \in \mathbb{C}[T, T^{-1}]$ at $z \in \mathbb{C}$, agreeing with
  `TauCeti.laurentEval` on $\mathbb{C}^\times$;
- `IsRealLaurent`, `HasLaurentDegreeLe`, `laurentDeg`, `HasLaurentDegree`, `IsReciprocal`,
  `IsAntiReciprocal`, `IsRealOnCircle`, `IsPureLaurent`;
- `laurentPlus` ($f_+$) and `laurentMinus` ($f_-$), the conjugate-symmetry and
  real-plus/minus characterizations of `IsRealOnCircle`, the two-of-three equivalence among
  real, real-on-circle, and reciprocal, and real-algebra closure.
-/

public section

namespace Papers.arxiv_1806_10236

open scoped ComplexConjugate
open LaurentPolynomial

/-- Evaluation of a complex Laurent polynomial $f \in \mathbb{C}[T, T^{-1}]$ at $z \in \mathbb{C}$,
matching $\sum_k c_k z^k$ for all $z \neq 0$. -/
noncomputable def evalC (z : ℂ) (f : ℂ[T;T⁻¹]) : ℂ :=
  f.coeff.sum fun k c ↦ c * z ^ k

/-- `evalC` agrees with `TauCeti.laurentEval` on nonzero complex numbers. -/
theorem evalC_eq_laurentEval {z : ℂ} (hz : z ≠ 0) (f : ℂ[T;T⁻¹]) :
    evalC z f = TauCeti.laurentEval (Units.mk0 z hz) f := by
  rw [evalC, TauCeti.laurentEval_eq_eval₂, LaurentPolynomial.eval₂_eq_smeval,
    LaurentPolynomial.smeval_eq_sum]
  refine Finsupp.sum_congr fun k _ ↦ ?_
  simp [smul_eq_mul, Units.val_zpow_eq_zpow_val]

@[simp]
theorem evalC_zero (z : ℂ) : evalC z 0 = 0 := by
  simp [evalC]

@[simp]
theorem evalC_C (z a : ℂ) : evalC z (LaurentPolynomial.C a) = a := by
  rw [evalC, ← LaurentPolynomial.single_eq_C]
  have h : (AddMonoidAlgebra.single (0 : ℤ) a : ℂ[T;T⁻¹]).coeff = Finsupp.single 0 a := rfl
  rw [h, Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem evalC_one (z : ℂ) : evalC z 1 = 1 := by
  have h1 : (1 : ℂ[T;T⁻¹]) = LaurentPolynomial.C 1 := rfl
  rw [h1, evalC_C]

@[simp]
theorem evalC_T (z : ℂ) (k : ℤ) : evalC z (LaurentPolynomial.T k) = z ^ k := by
  rw [evalC]
  have hT : (LaurentPolynomial.T k : ℂ[T;T⁻¹]).coeff = Finsupp.single k (1 : ℂ) := by
    have : (LaurentPolynomial.T k : ℂ[T;T⁻¹]) = AddMonoidAlgebra.single k 1 := by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
    rw [this]; rfl
  rw [hT, Finsupp.sum_single_index (by simp), one_mul]

/-- `evalC` is additive. -/
theorem evalC_add (z : ℂ) (f g : ℂ[T;T⁻¹]) : evalC z (f + g) = evalC z f + evalC z g := by
  unfold evalC
  have hfg : (f + g).coeff = f.coeff + g.coeff := rfl
  rw [hfg]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

/-- `evalC` respects negation. -/
theorem evalC_neg (z : ℂ) (f : ℂ[T;T⁻¹]) : evalC z (-f) = -evalC z f := by
  have h := evalC_add z f (-f)
  rw [add_neg_cancel, evalC_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `evalC` respects subtraction. -/
theorem evalC_sub (z : ℂ) (f g : ℂ[T;T⁻¹]) : evalC z (f - g) = evalC z f - evalC z g := by
  rw [sub_eq_add_neg, evalC_add, evalC_neg, ← sub_eq_add_neg]

/-- `evalC` respects scalar multiplication. -/
theorem evalC_smul (z a : ℂ) (f : ℂ[T;T⁻¹]) : evalC z (a • f) = a * evalC z f := by
  unfold evalC
  have h : (a • f).coeff = a • f.coeff := rfl
  rw [h, Finsupp.sum_smul_index (by intro _; simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun k _ ↦ by ring

/-- `evalC` respects multiplication at nonzero $z$. -/
theorem evalC_mul {z : ℂ} (hz : z ≠ 0) (f g : ℂ[T;T⁻¹]) :
    evalC z (f * g) = evalC z f * evalC z g := by
  simp only [evalC_eq_laurentEval hz, map_mul]

/-- `evalC` respects natural-number powers at nonzero $z$. -/
theorem evalC_pow {z : ℂ} (hz : z ≠ 0) (f : ℂ[T;T⁻¹]) (n : ℕ) :
    evalC z (f ^ n) = (evalC z f) ^ n := by
  simp only [evalC_eq_laurentEval hz, map_pow]

/-- `evalC` respects finite sums. -/
theorem evalC_sum {ι : Type*} (s : Finset ι) (z : ℂ) (f : ι → ℂ[T;T⁻¹]) :
    evalC z (∑ i ∈ s, f i) = ∑ i ∈ s, evalC z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, evalC_add, ih, Finset.sum_insert ha]

/-- `evalC` respects finite products at nonzero $z$. -/
theorem evalC_prod {ι : Type*} (s : Finset ι) {z : ℂ} (hz : z ≠ 0) (f : ι → ℂ[T;T⁻¹]) :
    evalC z (∏ i ∈ s, f i) = ∏ i ∈ s, evalC z (f i) := by
  simp only [evalC_eq_laurentEval hz, map_prod]

/-- `evalC z (invert f) = evalC z⁻¹ f` for $z \neq 0$. -/
theorem evalC_invert {z : ℂ} (hz : z ≠ 0) (f : ℂ[T;T⁻¹]) :
    evalC z (LaurentPolynomial.invert f) = evalC z⁻¹ f := by
  rw [evalC_eq_laurentEval hz, TauCeti.laurentEval_invert,
    evalC_eq_laurentEval (inv_ne_zero hz)]
  congr 1
  ext
  simp

/-- `evalC z (Polynomial.toLaurent p) = Polynomial.eval z p` for $z \neq 0$. -/
theorem evalC_toLaurent {z : ℂ} (hz : z ≠ 0) (p : Polynomial ℂ) :
    evalC z p.toLaurent = p.eval z := by
  rw [evalC_eq_laurentEval hz, TauCeti.laurentEval_eq_eval₂, LaurentPolynomial.eval₂_toLaurent]
  rfl

/-- Coefficient-wise complex conjugation of a scalar Laurent polynomial. -/
noncomputable def laurentConj : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ)

/-- Coefficient formula for `laurentConj`. -/
@[simp]
theorem coeff_laurentConj (f : ℂ[T;T⁻¹]) (k : ℤ) :
    (laurentConj f).coeff k = star (f.coeff k) := by
  rw [laurentConj, AddMonoidAlgebra.coeff_mapRingHom]
  rfl

/-- Evaluation of `laurentConj f` at `z` equals the complex conjugate of `evalC (star z) f`. -/
theorem evalC_laurentConj (z : ℂ) (f : ℂ[T;T⁻¹]) :
    evalC z (laurentConj f) = star (evalC (star z) f) := by
  rw [evalC, evalC]
  have hsub : (laurentConj f).coeff.support ⊆ f.coeff.support := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk ⊢
    change (laurentConj f).coeff k ≠ 0 at hk
    rw [coeff_laurentConj] at hk
    intro h0
    exact hk (by simp [h0])
  rw [Finsupp.sum_of_support_subset (laurentConj f).coeff hsub _ (by intro k _; simp)]
  rw [Finsupp.sum, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (laurentConj f).coeff k * z ^ k = star (f.coeff k * (star z) ^ k)
  rw [coeff_laurentConj, star_mul', star_zpow₀, star_star]

/-- On the unit circle $U(1)$, `star (evalC z f) = evalC z⁻¹ (laurentConj f)`. -/
theorem star_evalC_on_circle {z : ℂ} (hz : ‖z‖ = 1) (f : ℂ[T;T⁻¹]) :
    star (evalC z f) = evalC z (LaurentPolynomial.invert (laurentConj f)) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hinv : z⁻¹ = star z := by
    have hmul : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
    exact inv_eq_of_mul_eq_one_right hmul
  rw [evalC_invert hz0, hinv, evalC_laurentConj, star_star]

/-- A Laurent polynomial that vanishes on the entire unit circle $U(1)$ is identically zero. -/
theorem eq_zero_of_evalC_eq_zero_on_circle {f : ℂ[T;T⁻¹]}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → evalC z f = 0) : f = 0 := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have hp_zero : ∀ z : ℂ, ‖z‖ = 1 → p.eval z = 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    rw [← evalC_toLaurent hz0, hp, evalC_mul hz0, hf z hz, zero_mul]
  have hp0 : p = 0 := by
    by_contra hne
    have hinf : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
      have hinj : Function.Injective (fun θ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦
          Complex.exp ((θ : ℝ) * Complex.I)) := by
        intro a b hab
        ext
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
        have hre : (a : ℝ) = (b : ℝ) + (k : ℝ) * (2 * Real.pi) := by
          have h1 := congr_arg Complex.im hk
          have h2 : (↑k * (2 * ↑Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
            have : (↑k * (2 * ↑Real.pi * Complex.I) : ℂ) =
                (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.mul_I_im, Complex.ofReal_re]
          rw [Complex.add_im, h2] at h1
          simpa [Complex.mul_I_im, Complex.ofReal_re] using h1
        have hpi : 0 < 2 * Real.pi := by positivity
        have hk0 : k = 0 := by
          by_contra hk'
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
          rcases le_or_gt 0 k with hkpos | hkneg
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
              rw [abs_of_nonneg (by exact_mod_cast hkpos : (0 : ℝ) ≤ (k : ℝ))] at h1
              exact h1
            have := a.2.2; have := b.2.1; nlinarith
          · have hk1 : (k : ℝ) ≤ -1 := by
              rw [abs_of_neg (by exact_mod_cast hkneg : (k : ℝ) < 0)] at h1
              linarith
            have := a.2.1; have := b.2.2; nlinarith
        subst hk0
        simp only [Int.cast_zero, zero_mul, add_zero] at hre
        exact hre
      have hsub : Set.range (fun θ : Set.Ico (0 : ℝ) (2 * Real.pi) ↦
          Complex.exp ((θ : ℝ) * Complex.I)) ⊆ {z : ℂ | ‖z‖ = 1} := by
        rintro _ ⟨θ, rfl⟩
        exact Complex.norm_exp_ofReal_mul_I (θ : ℝ)
      have hIco : Set.Infinite (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
        Set.Ico_infinite (by positivity)
      have : Infinite (Set.Ico (0 : ℝ) (2 * Real.pi)) := Set.infinite_coe_iff.mpr hIco
      exact (Set.infinite_range_of_injective hinj).mono hsub
    have hfin : {z : ℂ | p.eval z = 0}.Finite := by
      have hsub : {z : ℂ | p.eval z = 0} ⊆ (p.roots.toFinset : Set ℂ) := by
        intro z hz
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot.def]
        exact hz
      exact (p.roots.toFinset.finite_toSet).subset hsub
    exact hinf (hfin.subset fun z hz ↦ hp_zero z hz)
  have hmul : f * LaurentPolynomial.T n = 0 := by rw [← hp, hp0, map_zero]
  calc
    f = f * LaurentPolynomial.T n * LaurentPolynomial.T (-n) := by
          rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = 0 := by rw [hmul, zero_mul]

/-- Two Laurent polynomials that agree on the unit circle $U(1)$ are equal. -/
theorem eq_of_evalC_eq_on_circle {f g : ℂ[T;T⁻¹]}
    (h : ∀ z : ℂ, ‖z‖ = 1 → evalC z f = evalC z g) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_evalC_eq_zero_on_circle
  intro z hz
  rw [evalC_sub, h z hz, sub_self]

/-- A Laurent polynomial with real coefficients (Definition 3, `main.tex:410`). -/
def IsRealLaurent (f : ℂ[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, (f.coeff k).im = 0

/-- Characterization of `IsRealLaurent`. -/
theorem isRealLaurent_iff (f : ℂ[T;T⁻¹]) :
    IsRealLaurent f ↔ ∀ k : ℤ, (f.coeff k).im = 0 := Iff.rfl

/-- Every coefficient of a real Laurent polynomial has zero imaginary part. -/
theorem IsRealLaurent.im_coeff {f : ℂ[T;T⁻¹]} (hf : IsRealLaurent f) (k : ℤ) :
    (f.coeff k).im = 0 := hf k

/-- A Laurent polynomial has degree at most $n$ if all coefficients with $|k| > n$ vanish. -/
def HasLaurentDegreeLe (n : ℕ) (f : ℂ[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, (n : ℤ) < |k| → f.coeff k = 0

/-- Characterization of `HasLaurentDegreeLe`. -/
theorem hasLaurentDegreeLe_iff (n : ℕ) (f : ℂ[T;T⁻¹]) :
    HasLaurentDegreeLe n f ↔ ∀ k : ℤ, (n : ℤ) < |k| → f.coeff k = 0 := Iff.rfl

/-- Coefficients beyond the degree bound vanish. -/
theorem HasLaurentDegreeLe.coeff_eq_zero {n : ℕ} {f : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe n f) {k : ℤ} (hk : (n : ℤ) < |k|) : f.coeff k = 0 := hf k hk

/-- The symmetric Laurent degree $\max \{ |k| : c_k \neq 0 \}$ (Definition 3, `main.tex:411`),
taking value $0$ on the zero polynomial. -/
noncomputable def laurentDeg (f : ℂ[T;T⁻¹]) : ℕ :=
  f.coeff.support.sup Int.natAbs

/-- A Laurent polynomial has exact symmetric degree $n$ (`main.tex:411`). -/
structure HasLaurentDegree (n : ℕ) (f : ℂ[T;T⁻¹]) : Prop where
  /-- All coefficients with $|k| > n$ vanish. -/
  degreeLe : HasLaurentDegreeLe n f
  /-- At least one of the degree-$\pm n$ coefficients is nonzero. -/
  leading_ne_zero : f.coeff n ≠ 0 ∨ f.coeff (-(n : ℤ)) ≠ 0

/-- `HasLaurentDegreeLe n f` is equivalent to `laurentDeg f ≤ n`. -/
theorem hasLaurentDegreeLe_iff_laurentDeg_le (n : ℕ) (f : ℂ[T;T⁻¹]) :
    HasLaurentDegreeLe n f ↔ laurentDeg f ≤ n := by
  constructor
  · intro h
    rw [laurentDeg, Finset.sup_le_iff]
    intro k hk
    by_contra hlt
    push Not at hlt
    have hk' : (n : ℤ) < |k| := by
      have : (n : ℤ) < (k.natAbs : ℤ) := by exact_mod_cast hlt
      simpa [Int.natCast_natAbs] using this
    exact (Finsupp.mem_support_iff.mp hk) (h k hk')
  · intro h k hk
    by_contra hne
    have hmem : k ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hle : k.natAbs ≤ n := le_trans (Finset.le_sup (f := Int.natAbs) hmem) h
    have hle' : |k| ≤ (n : ℤ) := by
      have : (k.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
      simpa [Int.natCast_natAbs] using this
    linarith

/-- Any nonzero Laurent polynomial has exact symmetric degree `laurentDeg f`. -/
theorem hasLaurentDegree_laurentDeg {f : ℂ[T;T⁻¹]} (hf : f ≠ 0) :
    HasLaurentDegree (laurentDeg f) f := by
  refine ⟨(hasLaurentDegreeLe_iff_laurentDeg_le _ _).mpr le_rfl, ?_⟩
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hf
    ext k
    exact congr_fun (congr_arg DFunLike.coe h0) k
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup f.coeff.support hne Int.natAbs
  have hmax' : laurentDeg f = k.natAbs := hmax
  have hck : f.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rcases Int.natAbs_eq k with hpos | hneg
  · left; rwa [hmax', ← hpos]
  · right
    have hk' : k = -((laurentDeg f : ℕ) : ℤ) := by rw [hmax']; omega
    rwa [← hk']

/-- Evaluation of `f` as a finite sum over any `Finset ℤ` containing `f.coeff.support`. -/
theorem evalC_eq_sum_of_support_subset {f : ℂ[T;T⁻¹]} {s : Finset ℤ}
    (hs : f.coeff.support ⊆ s) (z : ℂ) :
    evalC z f = ∑ k ∈ s, f.coeff k * z ^ k := by
  rw [evalC]
  exact Finsupp.sum_of_support_subset f.coeff hs _ (by intro k _; simp)

/-- Evaluation of a Laurent polynomial of degree $\le n$ as a sum over `Finset.Icc (-n) n`. -/
theorem evalC_eq_sum_Icc {n : ℕ} {f : ℂ[T;T⁻¹]} (hf : HasLaurentDegreeLe n f) (z : ℂ) :
    evalC z f = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f.coeff k * z ^ k := by
  refine evalC_eq_sum_of_support_subset ?_ z
  intro k hk
  rw [Finset.mem_Icc]
  have hle : |k| ≤ (n : ℤ) := by
    by_contra hgt
    push Not at hgt
    exact (Finsupp.mem_support_iff.mp hk) (hf k hgt)
  exact abs_le.mp hle

/-- Degree bound for addition of Laurent polynomials. -/
theorem hasLaurentDegreeLe_add {n : ℕ} {f g : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe n f) (hg : HasLaurentDegreeLe n g) :
    HasLaurentDegreeLe n (f + g) := by
  intro k hk
  change f.coeff k + g.coeff k = 0
  rw [hf k hk, hg k hk, add_zero]

/-- Degree bound for negation of a Laurent polynomial. -/
theorem hasLaurentDegreeLe_neg {n : ℕ} {f : ℂ[T;T⁻¹]} (hf : HasLaurentDegreeLe n f) :
    HasLaurentDegreeLe n (-f) := by
  intro k hk
  change -(f.coeff k) = 0
  rw [hf k hk, neg_zero]

/-- Degree bound for subtraction of Laurent polynomials. -/
theorem hasLaurentDegreeLe_sub {n : ℕ} {f g : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe n f) (hg : HasLaurentDegreeLe n g) :
    HasLaurentDegreeLe n (f - g) := by
  rw [sub_eq_add_neg]
  exact hasLaurentDegreeLe_add hf (hasLaurentDegreeLe_neg hg)

/-- Degree bound for scalar multiplication of a Laurent polynomial. -/
theorem hasLaurentDegreeLe_C_mul {n : ℕ} {f : ℂ[T;T⁻¹]} (a : ℂ) (hf : HasLaurentDegreeLe n f) :
    HasLaurentDegreeLe n (LaurentPolynomial.C a * f) := by
  intro k hk
  rw [← LaurentPolynomial.smul_eq_C_mul]
  change a * f.coeff k = 0
  rw [hf k hk, mul_zero]

/-- Degree bound for multiplication of Laurent polynomials. -/
theorem hasLaurentDegreeLe_mul {m n : ℕ} {f g : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe m f) (hg : HasLaurentDegreeLe n g) :
    HasLaurentDegreeLe (m + n) (f * g) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : (m : ℤ) < |a|
  · rw [hf a ha, zero_mul]
  · push Not at ha
    have hb : (n : ℤ) < |-a + k| := by
      have htri : |k| ≤ |a| + |-a + k| := by
        calc
          |k| = |a + (-a + k)| := by ring_nf
          _ ≤ |a| + |-a + k| := abs_add_le a (-a + k)
      have : ((m + n : ℕ) : ℤ) = (m : ℤ) + (n : ℤ) := by omega
      linarith
    rw [hg (-a + k) hb, mul_zero]

/-- Degree bound is preserved by `LaurentPolynomial.invert`. -/
theorem hasLaurentDegreeLe_invert {n : ℕ} {f : ℂ[T;T⁻¹]} (hf : HasLaurentDegreeLe n f) :
    HasLaurentDegreeLe n (LaurentPolynomial.invert f) := by
  intro k hk
  rw [LaurentPolynomial.invert_apply]
  exact hf (-k) (by rwa [abs_neg])

/-- Monotonicity of `HasLaurentDegreeLe`. -/
theorem hasLaurentDegreeLe_mono {m n : ℕ} (hmn : m ≤ n) {f : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe m f) : HasLaurentDegreeLe n f := by
  intro k hk
  exact hf k (lt_of_le_of_lt (by exact_mod_cast hmn) hk)

/-- A Laurent polynomial $f$ is reciprocal if $f(z) = f(1/z)$ (Definition 3, `main.tex:412`). -/
def IsReciprocal (f : ℂ[T;T⁻¹]) : Prop :=
  LaurentPolynomial.invert f = f

/-- Characterization of `IsReciprocal`. -/
theorem isReciprocal_iff (f : ℂ[T;T⁻¹]) :
    IsReciprocal f ↔ LaurentPolynomial.invert f = f := Iff.rfl

/-- Reciprocal Laurent polynomials satisfy `invert f = f`. -/
theorem IsReciprocal.invert_eq {f : ℂ[T;T⁻¹]} (hf : IsReciprocal f) :
    LaurentPolynomial.invert f = f := hf

/-- A Laurent polynomial $f$ is anti-reciprocal if $f(z) = -f(1/z)$ (`main.tex:412`). -/
def IsAntiReciprocal (f : ℂ[T;T⁻¹]) : Prop :=
  LaurentPolynomial.invert f = -f

/-- Characterization of `IsAntiReciprocal`. -/
theorem isAntiReciprocal_iff (f : ℂ[T;T⁻¹]) :
    IsAntiReciprocal f ↔ LaurentPolynomial.invert f = -f := Iff.rfl

/-- Anti-reciprocal Laurent polynomials satisfy `invert f = -f`. -/
theorem IsAntiReciprocal.invert_eq {f : ℂ[T;T⁻¹]} (hf : IsAntiReciprocal f) :
    LaurentPolynomial.invert f = -f := hf

/-- A Laurent polynomial $f$ is real-on-circle if $f(z) \in \mathbb{R}$ for all $z \in U(1)$
(Definition 3, `main.tex:413`). -/
def IsRealOnCircle (f : ℂ[T;T⁻¹]) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → (evalC z f).im = 0

/-- Characterization of `IsRealOnCircle`. -/
theorem isRealOnCircle_iff (f : ℂ[T;T⁻¹]) :
    IsRealOnCircle f ↔ ∀ z : ℂ, ‖z‖ = 1 → (evalC z f).im = 0 := Iff.rfl

/-- A real-on-circle Laurent polynomial has real values on $U(1)$. -/
theorem IsRealOnCircle.im_evalC {f : ℂ[T;T⁻¹]} (hf : IsRealOnCircle f) {z : ℂ} (hz : ‖z‖ = 1) :
    (evalC z f).im = 0 := hf z hz

/-- A real-on-circle Laurent polynomial $f$ is pure if $f$ is real reciprocal or $i f$ is real
anti-reciprocal (Definition 3, `main.tex:414–415`). -/
structure IsPureLaurent (f : ℂ[T;T⁻¹]) : Prop where
  /-- $f$ takes real values on the unit circle. -/
  realOnCircle : IsRealOnCircle f
  /-- Either $f$ is real reciprocal or $i f$ is real anti-reciprocal. -/
  parity : (IsRealLaurent f ∧ IsReciprocal f) ∨
    (IsRealLaurent (LaurentPolynomial.C Complex.I * f) ∧
      IsAntiReciprocal (LaurentPolynomial.C Complex.I * f))

/-- Reciprocal part $f_+(z) = \frac{f(z) + f(1/z)}{2}$ (`main.tex:421`). -/
noncomputable def laurentPlus (f : ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.C (2⁻¹ : ℂ) * (f + LaurentPolynomial.invert f)

/-- Anti-reciprocal part $f_-(z) = \frac{f(z) - f(1/z)}{2i}$ (`main.tex:421`). -/
noncomputable def laurentMinus (f : ℂ[T;T⁻¹]) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.C ((2 * Complex.I)⁻¹ : ℂ) * (f - LaurentPolynomial.invert f)

/-- Decomposition $f = f_+ + i f_-$. -/
theorem eq_laurentPlus_add_I_mul_laurentMinus (f : ℂ[T;T⁻¹]) :
    f = laurentPlus f + LaurentPolynomial.C Complex.I * laurentMinus f := by
  ext k
  simp only [laurentPlus, laurentMinus, ← LaurentPolynomial.smul_eq_C_mul]
  change f.coeff k = 2⁻¹ * (f.coeff k + (LaurentPolynomial.invert f).coeff k) +
    Complex.I * ((2 * Complex.I)⁻¹ * (f.coeff k - (LaurentPolynomial.invert f).coeff k))
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Coefficient formula for `laurentPlus`. -/
theorem coeff_laurentPlus (f : ℂ[T;T⁻¹]) (k : ℤ) :
    (laurentPlus f).coeff k = (2⁻¹ : ℂ) * (f.coeff k + f.coeff (-k)) := by
  rw [laurentPlus, ← LaurentPolynomial.smul_eq_C_mul]
  change (2⁻¹ : ℂ) * (f.coeff k + (LaurentPolynomial.invert f).coeff k) = _
  rw [LaurentPolynomial.invert_apply]

/-- Coefficient formula for `laurentMinus`. -/
theorem coeff_laurentMinus (f : ℂ[T;T⁻¹]) (k : ℤ) :
    (laurentMinus f).coeff k = ((2 * Complex.I)⁻¹ : ℂ) * (f.coeff k - f.coeff (-k)) := by
  rw [laurentMinus, ← LaurentPolynomial.smul_eq_C_mul]
  change ((2 * Complex.I)⁻¹ : ℂ) * (f.coeff k - (LaurentPolynomial.invert f).coeff k) = _
  rw [LaurentPolynomial.invert_apply]

/-- Involution property of `LaurentPolynomial.invert`. -/
theorem invert_invert (f : ℂ[T;T⁻¹]) :
    LaurentPolynomial.invert (LaurentPolynomial.invert f) = f := by
  ext k
  simp [LaurentPolynomial.invert_apply]

/-- `laurentPlus f` is reciprocal. -/
theorem isReciprocal_laurentPlus (f : ℂ[T;T⁻¹]) : IsReciprocal (laurentPlus f) := by
  rw [IsReciprocal, laurentPlus, map_mul, LaurentPolynomial.invert_C, map_add,
    invert_invert, add_comm]

/-- `laurentMinus f` is anti-reciprocal. -/
theorem isAntiReciprocal_laurentMinus (f : ℂ[T;T⁻¹]) : IsAntiReciprocal (laurentMinus f) := by
  rw [IsAntiReciprocal, laurentMinus, map_mul, LaurentPolynomial.invert_C, map_sub,
    invert_invert]
  ring

/-- `laurentPlus` preserves degree bounds. -/
theorem hasLaurentDegreeLe_laurentPlus {n : ℕ} {f : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe n f) : HasLaurentDegreeLe n (laurentPlus f) :=
  hasLaurentDegreeLe_C_mul _ (hasLaurentDegreeLe_add hf (hasLaurentDegreeLe_invert hf))

/-- `laurentMinus` preserves degree bounds. -/
theorem hasLaurentDegreeLe_laurentMinus {n : ℕ} {f : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe n f) : HasLaurentDegreeLe n (laurentMinus f) :=
  hasLaurentDegreeLe_C_mul _ (hasLaurentDegreeLe_sub hf (hasLaurentDegreeLe_invert hf))

/-- If `f` is real, then `laurentPlus f` is real. -/
theorem isRealLaurent_laurentPlus_of_isReal {f : ℂ[T;T⁻¹]} (hf : IsRealLaurent f) :
    IsRealLaurent (laurentPlus f) := by
  intro k
  rw [coeff_laurentPlus, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
    Complex.im_ofReal_mul, Complex.add_im, hf k, hf (-k), add_zero, mul_zero]

/-- If `f` is real, then `C I * laurentMinus f` is real and anti-reciprocal. -/
theorem isRealLaurent_C_I_mul_laurentMinus_of_isReal {f : ℂ[T;T⁻¹]} (hf : IsRealLaurent f) :
    IsRealLaurent (LaurentPolynomial.C Complex.I * laurentMinus f) ∧
      IsAntiReciprocal (LaurentPolynomial.C Complex.I * laurentMinus f) := by
  have hEq : LaurentPolynomial.C Complex.I * laurentMinus f =
      LaurentPolynomial.C (2⁻¹ : ℂ) * (f - LaurentPolynomial.invert f) := by
    rw [laurentMinus, ← mul_assoc, ← map_mul]
    congr 2
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
  rw [hEq]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [← LaurentPolynomial.smul_eq_C_mul]
    change ((2⁻¹ : ℂ) * (f.coeff k - (LaurentPolynomial.invert f).coeff k)).im = 0
    rw [LaurentPolynomial.invert_apply, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.im_ofReal_mul, Complex.sub_im, hf k, hf (-k), sub_zero, mul_zero]
  · rw [IsAntiReciprocal, map_mul, LaurentPolynomial.invert_C, map_sub, invert_invert]
    ring

/-- Reciprocal Laurent polynomials satisfy `f = laurentPlus f`. -/
theorem eq_laurentPlus_of_isReciprocal {f : ℂ[T;T⁻¹]} (hf : IsReciprocal f) :
    f = laurentPlus f := by
  ext k
  rw [coeff_laurentPlus]
  have hk := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff k) hf
  rw [LaurentPolynomial.invert_apply] at hk
  rw [hk]
  ring

/-- Anti-reciprocal Laurent polynomials satisfy `f = C I * laurentMinus f`. -/
theorem eq_C_I_mul_laurentMinus_of_isAntiReciprocal {f : ℂ[T;T⁻¹]} (hf : IsAntiReciprocal f) :
    f = LaurentPolynomial.C Complex.I * laurentMinus f := by
  ext k
  rw [← LaurentPolynomial.smul_eq_C_mul]
  change f.coeff k = Complex.I * (laurentMinus f).coeff k
  rw [coeff_laurentMinus]
  have hk := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff k) hf
  rw [LaurentPolynomial.invert_apply] at hk
  change f.coeff (-k) = -(f.coeff k) at hk
  rw [hk]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Algebraic sum-of-squares identity `laurentPlus f ^ 2 + laurentMinus f ^ 2 = f * invert f`
(`eq:czdz`, `main.tex:504`). -/
theorem laurentPlus_sq_add_laurentMinus_sq (f : ℂ[T;T⁻¹]) :
    laurentPlus f ^ 2 + laurentMinus f ^ 2 = f * LaurentPolynomial.invert f := by
  have h2I : ((2 * Complex.I)⁻¹ : ℂ) ^ 2 = -(4⁻¹ : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  have h2 : (2⁻¹ : ℂ) ^ 2 = (4⁻¹ : ℂ) := by norm_num
  simp only [laurentPlus, laurentMinus, mul_pow, ← map_pow, h2, h2I]
  have h4 : LaurentPolynomial.C (4⁻¹ : ℂ) * (4 : ℂ[T;T⁻¹]) = 1 := by
    have : (4 : ℂ[T;T⁻¹]) = LaurentPolynomial.C (4 : ℂ) := (map_ofNat LaurentPolynomial.C 4).symm
    rw [this, ← map_mul]
    norm_num
  calc
    LaurentPolynomial.C (4⁻¹ : ℂ) * (f + LaurentPolynomial.invert f) ^ 2 +
        LaurentPolynomial.C (-(4⁻¹ : ℂ)) * (f - LaurentPolynomial.invert f) ^ 2
        = LaurentPolynomial.C (4⁻¹ : ℂ) * (4 : ℂ[T;T⁻¹]) * (f * LaurentPolynomial.invert f) := by
          rw [map_neg]; ring
    _ = f * LaurentPolynomial.invert f := by rw [h4, one_mul]

/-- Characterization of real-on-circle Laurent polynomials via conjugate symmetry of coefficients:
$f$ is real-on-circle iff $a_k = \overline{a_{-k}}$ for all $k \in \mathbb{Z}$ (`main.tex:425`). -/
theorem isRealOnCircle_iff_coeff_conj (f : ℂ[T;T⁻¹]) :
    IsRealOnCircle f ↔ ∀ k : ℤ, f.coeff k = star (f.coeff (-k)) := by
  constructor
  · intro hf
    have heq : f = LaurentPolynomial.invert (laurentConj f) := by
      apply eq_of_evalC_eq_on_circle
      intro z hz
      rw [← star_evalC_on_circle hz]
      exact (Complex.conj_eq_iff_im.mpr (hf z hz)).symm
    intro k
    have hk := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff k) heq
    simpa [LaurentPolynomial.invert_apply, coeff_laurentConj] using hk
  · intro h z hz
    have heq : f = LaurentPolynomial.invert (laurentConj f) := by
      ext k
      simp [LaurentPolynomial.invert_apply, coeff_laurentConj, h k]
    have hconj : star (evalC z f) = evalC z f := by
      rw [star_evalC_on_circle hz, ← heq]
    exact Complex.conj_eq_iff_im.mp hconj

/-- Characterization from `main.tex:417–424`: $f$ is real-on-circle iff both $f_+$ and $f_-$ are
real Laurent polynomials. -/
theorem isRealOnCircle_iff_plus_minus_real (f : ℂ[T;T⁻¹]) :
    IsRealOnCircle f ↔ IsRealLaurent (laurentPlus f) ∧ IsRealLaurent (laurentMinus f) := by
  rw [isRealOnCircle_iff_coeff_conj]
  constructor
  · intro h
    constructor
    · intro k
      simp only [laurentPlus, ← LaurentPolynomial.smul_eq_C_mul]
      change ((2⁻¹ : ℂ) * (f.coeff k + (LaurentPolynomial.invert f).coeff k)).im = 0
      rw [LaurentPolynomial.invert_apply]
      have hk := h (-k)
      rw [neg_neg] at hk
      rw [hk]
      simp
    · intro k
      simp only [laurentMinus, ← LaurentPolynomial.smul_eq_C_mul]
      change (((2 * Complex.I)⁻¹ : ℂ) * (f.coeff k - (LaurentPolynomial.invert f).coeff k)).im = 0
      rw [LaurentPolynomial.invert_apply]
      have hk := h (-k)
      rw [neg_neg] at hk
      rw [hk]
      have hsub : f.coeff k - star (f.coeff k) = (2 * (f.coeff k).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp; ring
      rw [hsub]
      have hsimp : ((2 * Complex.I)⁻¹ : ℂ) * ((2 * (f.coeff k).im : ℂ) * Complex.I) =
          ((f.coeff k).im : ℂ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
      rw [hsimp, Complex.ofReal_im]
  · rintro ⟨hp, hm⟩ k
    have hpk := hp k
    have hmk := hm k
    simp only [laurentPlus, laurentMinus, ← LaurentPolynomial.smul_eq_C_mul] at hpk hmk
    change ((2⁻¹ : ℂ) * (f.coeff k + (LaurentPolynomial.invert f).coeff k)).im = 0 at hpk
    change (((2 * Complex.I)⁻¹ : ℂ) * (f.coeff k - (LaurentPolynomial.invert f).coeff k)).im = 0
      at hmk
    rw [LaurentPolynomial.invert_apply] at hpk hmk
    have h1 : (f.coeff k).im + (f.coeff (-k)).im = 0 := by
      have h2inv : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
      rw [h2inv, Complex.im_ofReal_mul] at hpk
      simp only [Complex.add_im, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at hpk
      exact hpk
    have h2 : (f.coeff k).re - (f.coeff (-k)).re = 0 := by
      have h2I : ((2 * Complex.I)⁻¹ : ℂ) = -(2⁻¹ : ℝ) * Complex.I := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        simp [Complex.I_sq]
      rw [h2I] at hmk
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
        Complex.sub_im] at hmk
      linarith
    apply Complex.ext
    · simp; linarith
    · simp; linarith

/-- Any real-on-circle Laurent polynomial is real iff it is reciprocal (`main.tex:428–429`). -/
theorem isRealLaurent_iff_isReciprocal_of_isRealOnCircle {f : ℂ[T;T⁻¹]}
    (hf : IsRealOnCircle f) : IsRealLaurent f ↔ IsReciprocal f := by
  have hconj := (isRealOnCircle_iff_coeff_conj f).mp hf
  constructor
  · intro hreal
    ext k
    rw [LaurentPolynomial.invert_apply]
    have hk := hconj (-k)
    rw [neg_neg] at hk
    rw [hk, Complex.star_def, Complex.conj_eq_iff_im.mpr (hreal k)]
  · intro hrec k
    have hk := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff k) hrec
    rw [LaurentPolynomial.invert_apply] at hk
    have hc := hconj k
    rw [hk] at hc
    exact Complex.conj_eq_iff_im.mp hc.symm

/-- Any real and reciprocal Laurent polynomial is real-on-circle (`main.tex:430–432`). -/
theorem isRealOnCircle_of_isReal_of_isReciprocal {f : ℂ[T;T⁻¹]}
    (hreal : IsRealLaurent f) (hrec : IsReciprocal f) : IsRealOnCircle f := by
  rw [isRealOnCircle_iff_coeff_conj]
  intro k
  have hk := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff k) hrec
  rw [LaurentPolynomial.invert_apply] at hk
  rw [hk, Complex.star_def, Complex.conj_eq_iff_im.mpr (hreal k)]

/-- Any Laurent polynomial with `C I * f` real and anti-reciprocal is real-on-circle. -/
theorem isRealOnCircle_of_I_mul_real_antiReciprocal {f : ℂ[T;T⁻¹]}
    (hreal : IsRealLaurent (LaurentPolynomial.C Complex.I * f))
    (hanti : IsAntiReciprocal (LaurentPolynomial.C Complex.I * f)) : IsRealOnCircle f := by
  rw [isRealOnCircle_iff_coeff_conj]
  intro k
  have hrk := hreal (-k)
  have hak := congr_arg (fun g : ℂ[T;T⁻¹] ↦ g.coeff k) hanti
  simp only [← LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.invert_apply] at hrk hak
  change (Complex.I * f.coeff (-k)).im = 0 at hrk
  change Complex.I * f.coeff (-k) = -(Complex.I * f.coeff k) at hak
  have hre : (f.coeff (-k)).re = 0 := by simpa using hrk
  have hfk : f.coeff k = -f.coeff (-k) := by
    have hmul := congr_arg (fun z : ℂ ↦ -Complex.I * z) hak
    simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_neg] at hmul
    exact neg_eq_iff_eq_neg.mp hmul.symm
  rw [hfk]
  apply Complex.ext
  · simp [hre]
  · simp

/-- `IsRealOnCircle` is closed under constants in $\mathbb{R}$. -/
theorem isRealOnCircle_C_real (r : ℝ) : IsRealOnCircle (LaurentPolynomial.C (r : ℂ)) := by
  intro z _
  simp

/-- `IsRealOnCircle` is closed under addition. -/
theorem isRealOnCircle_add {f g : ℂ[T;T⁻¹]}
    (hf : IsRealOnCircle f) (hg : IsRealOnCircle g) : IsRealOnCircle (f + g) := by
  intro z hz
  rw [evalC_add, Complex.add_im, hf z hz, hg z hz, add_zero]

/-- `IsRealOnCircle` is closed under negation. -/
theorem isRealOnCircle_neg {f : ℂ[T;T⁻¹]} (hf : IsRealOnCircle f) : IsRealOnCircle (-f) := by
  intro z hz
  rw [evalC_neg, Complex.neg_im, hf z hz, neg_zero]

/-- `IsRealOnCircle` is closed under subtraction. -/
theorem isRealOnCircle_sub {f g : ℂ[T;T⁻¹]}
    (hf : IsRealOnCircle f) (hg : IsRealOnCircle g) : IsRealOnCircle (f - g) := by
  rw [sub_eq_add_neg]
  exact isRealOnCircle_add hf (isRealOnCircle_neg hg)

/-- `IsRealOnCircle` is closed under multiplication (`main.tex:435`). -/
theorem isRealOnCircle_mul {f g : ℂ[T;T⁻¹]}
    (hf : IsRealOnCircle f) (hg : IsRealOnCircle g) : IsRealOnCircle (f * g) := by
  intro z hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [evalC_mul hz0, Complex.mul_im, hf z hz, hg z hz]
  ring

/-- `IsRealOnCircle` is closed under real scalar multiplication. -/
theorem isRealOnCircle_smul_real (r : ℝ) {f : ℂ[T;T⁻¹]}
    (hf : IsRealOnCircle f) : IsRealOnCircle (LaurentPolynomial.C (r : ℂ) * f) :=
  isRealOnCircle_mul (isRealOnCircle_C_real r) hf

/-- If $f$ is pure, then $f^2$ is reciprocal. -/
theorem isReciprocal_sq_of_isPure {f : ℂ[T;T⁻¹]} (hf : IsPureLaurent f) :
    IsReciprocal (f ^ 2) := by
  rcases hf.parity with ⟨_, hrec⟩ | ⟨_, hanti⟩
  · rw [IsReciprocal, map_pow, hrec]
  · have hanti' : LaurentPolynomial.invert f = -f := by
      have h := hanti
      rw [IsAntiReciprocal, map_mul, LaurentPolynomial.invert_C] at h
      have hmul := congr_arg (fun g : ℂ[T;T⁻¹] ↦ LaurentPolynomial.C (-Complex.I) * g) h
      simp only [← mul_assoc, ← map_mul, mul_neg, neg_mul, Complex.I_mul_I, neg_neg,
        map_one, one_mul] at hmul
      exact hmul
    rw [IsReciprocal, map_pow, hanti', neg_sq]

end Papers.arxiv_1806_10236
