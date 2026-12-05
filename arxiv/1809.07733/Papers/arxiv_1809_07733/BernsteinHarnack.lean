module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Reverse Markov- and
   Bernstein-type inequalities for incomplete polynomials", arXiv:1809.07733 (v1),
   https://arxiv.org/abs/1809.07733. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_1809_07733.Defs

import PaperLib.Analysis.Polynomial.Bernstein
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nonnegative Bernstein Factorization and Complex Harnack Subinterval Bounds

Real factorization of polynomials with restricted complex zeros in the open disk with diameter
$(0, 1)$ into a low-degree factor and a factor with nonnegative Bernstein coefficients on $[0, 1]$,
together with quantitative Harnack-type comparison bounds between shifted complex cosine evaluations
and real subintervals of $[0, 1]$, proved under standard Lean axioms.

## Main declarations

- `HasNonnegBernstein`, `hasNonnegBernstein_def`: predicate expressing that $B \in \mathbb{R}[X]$
  admits a degree-$d$ Bernstein basis expansion on $[0, 1]$ with nonnegative coefficients.
- `exists_factor_nonnegBernstein`: every nonzero $P \in \mathbb{R}[X]$ of degree at most $N$ having
  at most $\kappa$ complex roots (counted with multiplicity) in `openUnitDiameterDisk` factors as
  $P = A B$ with $\deg A \le \kappa$, $\deg B \le N$, and `HasNonnegBernstein B.natDegree B`.
- `cosHalfMap`, `cosHalfMap_def`, `cosHalfMap_ofReal`, `cosHalfMap_neg`, `cosHalfMap_add_two_pi`,
  `cosHalfMap_pi_sub`, `norm_cosHalfMap_add_mul_I`, `norm_one_sub_cosHalfMap_add_mul_I`: the
  holomorphic map $\zeta \mapsto (1 + \cos \zeta) / 2$ sending $\mathbb{R}$ onto $[0, 1]$, its
  reflection and periodicity symmetries, and its exact modulus identities on horizontal lines.
- `exists_harnack_interval`: for a polynomial $B$ satisfying `HasNonnegBernstein d B` with
  $d H^2 \le \kappa / 16$ ($0 < H \le 1 / 16$), $\theta_0 \in [0, \pi / 2]$, and $s \in \{H, -H\}$,
  there exists a subinterval $[a, b] \subseteq [0, 1]$ at controlled relative distance from
  $z = (1 + \cos(\theta_0 + i s)) / 2$ on which $|B(z)| \le 2 e^{85\kappa} B(u)$.

## Source correspondence

- Section 3, preparatory Bernstein–Harnack infrastructure for Lemma 3.6 (`main.tex`,
  lines 148–152, following P. B. Borwein, *Markov's inequality for polynomials with real zeros*,
  Proc. Amer. Math. Soc. 93 (1985), 43–48, and T. Erdélyi, *Bernstein-type inequalities for the
  derivatives of constrained polynomials*, Proc. Amer. Math. Soc. 112 (1991), 829–838):
  `HasNonnegBernstein`, `exists_factor_nonnegBernstein`, `cosHalfMap`, `exists_harnack_interval`.
-/

public section

namespace Papers.arxiv_1809_07733

attribute [local instance 10] Classical.propDecidable

open Complex Polynomial Set

/-! ### Step 1: Real factorization and nonnegative Bernstein representation -/

/-- Evaluation of the complexified polynomial `P.map (algebraMap ℝ ℂ)` at a real point `x` agrees
with real evaluation cast to `ℂ`. -/
theorem eval_map_ofReal_eq (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, Complex.ofReal_add, hp, hq]
  | monomial n a =>
    simp

private lemma eval_map_conj (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (star z) = star ((P.map (algebraMap ℝ ℂ)).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add, star_add, hp, hq]
  | monomial n a =>
    simp

private lemma star_mem_openUnitDiameterDisk {z : ℂ} (hz : z ∈ openUnitDiameterDisk) :
    star z ∈ openUnitDiameterDisk := by
  rw [mem_openUnitDiameterDisk_iff, Metric.mem_ball] at hz ⊢
  have h1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hdist : dist (star z) (1 / 2 : ℂ) = dist z (1 / 2 : ℂ) := by
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖star z - (1 / 2 : ℂ)‖ = ‖star (z - (1 / 2 : ℂ))‖ := by rw [star_sub, h1]
      _ = ‖z - (1 / 2 : ℂ)‖ := norm_star _
  rwa [hdist]

private noncomputable def realQuadFactor (z : ℂ) : ℝ[X] :=
  (X - C z.re) ^ 2 + C (z.im ^ 2)

private lemma realQuadFactor_natDegree (z : ℂ) : (realQuadFactor z).natDegree = 2 := by
  have hpow : ((X - C z.re : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow' (by simp [monic_X_sub_C]), natDegree_X_sub_C]
  have hdeg : (C (z.im ^ 2) : ℝ[X]).natDegree < ((X - C z.re : ℝ[X]) ^ 2).natDegree := by
    rw [hpow, natDegree_C]
    decide
  rw [realQuadFactor, natDegree_add_eq_left_of_natDegree_lt hdeg, hpow]

private lemma realQuadFactor_monic (z : ℂ) : (realQuadFactor z).Monic := by
  have h1 : Monic ((X - C z.re : ℝ[X]) ^ 2) := (monic_X_sub_C z.re).pow 2
  have hpow : ((X - C z.re : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow' (by simp [monic_X_sub_C]), natDegree_X_sub_C]
  have hdeg : (C (z.im ^ 2) : ℝ[X]).degree < ((X - C z.re : ℝ[X]) ^ 2).degree := by
    rw [degree_eq_natDegree h1.ne_zero, hpow]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  exact h1.add_of_left hdeg

private lemma map_realQuadFactor (z : ℂ) :
    (realQuadFactor z).map (algebraMap ℝ ℂ) = (X - C z) * (X - C (star z)) := by
  refine Polynomial.funext fun w ↦ ?_
  simp only [realQuadFactor, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_mul]
  change (w - (z.re : ℂ)) ^ 2 + ((z.im ^ 2 : ℝ) : ℂ) = (w - z) * (w - star z)
  apply Complex.ext <;> simp [sq] <;> ring

private lemma realQuadFactor_dvd_of_root {P : ℝ[X]} {z : ℂ} (hz_im : z.im ≠ 0)
    (hroot : (P.map (algebraMap ℝ ℂ)).eval z = 0) :
    realQuadFactor z ∣ P := by
  have hne : star z ≠ z := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    exact hz_im (by linarith)
  have hroot_conj : (P.map (algebraMap ℝ ℂ)).eval (star z) = 0 := by
    rw [eval_map_conj, hroot, star_zero]
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hroot
  have hR_root : R.eval (star z) = 0 := by
    have h0 : (P.map (algebraMap ℝ ℂ)).eval (star z) = (star z - z) * R.eval (star z) := by
      rw [hR, eval_mul, eval_sub, eval_X, eval_C]
    rw [hroot_conj] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (sub_ne_zero.mpr hne)
  obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr hR_root
  have hdvd_c : (realQuadFactor z).map (algebraMap ℝ ℂ) ∣ P.map (algebraMap ℝ ℂ) :=
    ⟨S, by rw [hR, hS, map_realQuadFactor]; ring⟩
  exact (Polynomial.map_dvd_map (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    (realQuadFactor_monic z)).mp hdvd_c

private lemma roots_realQuadFactor (z : ℂ) :
    ((realQuadFactor z).map (algebraMap ℝ ℂ)).roots = {z, star z} := by
  rw [map_realQuadFactor, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero z)
    (X_sub_C_ne_zero (star z))), roots_X_sub_C, roots_X_sub_C]
  rfl

private lemma exists_factor_disk_roots :
    ∀ (c : ℕ) {P : ℝ[X]}, P ≠ 0 →
      ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card = c →
      ∃ A B : ℝ[X], P = A * B ∧ A ≠ 0 ∧ B ≠ 0 ∧ A.natDegree = c ∧
        ∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z ∉ openUnitDiameterDisk
  | 0, P, hP, hc => by
    refine ⟨1, P, (one_mul P).symm, one_ne_zero, hP, natDegree_one, fun z hz hmem ↦ ?_⟩
    have hPc : P.map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective |>.mpr hP
    have hroot : z ∈ (P.map (algebraMap ℝ ℂ)).roots := (mem_roots hPc).mpr hz
    have hfilt : z ∈ (P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk) :=
      Multiset.mem_filter.mpr ⟨hroot, hmem⟩
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨z, hfilt⟩ |>.ne' hc
  | c + 1, P, hP, hc => by
    have hPc : P.map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective |>.mpr hP
    have hpos :
        0 < ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card := by
      omega
    obtain ⟨z, hz_filt⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    obtain ⟨hz_roots, hz_disk⟩ := Multiset.mem_filter.mp hz_filt
    have hz_eval : (P.map (algebraMap ℝ ℂ)).eval z = 0 := (mem_roots hPc).mp hz_roots
    by_cases hz_im : z.im = 0
    · have hz_re : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl hz_im.symm
      have hPr : P.eval z.re = 0 := by
        have h1 := eval_map_ofReal_eq P z.re
        rw [hz_re, hz_eval] at h1
        exact Complex.ofReal_eq_zero.mp h1.symm
      obtain ⟨P₁, hP₁⟩ := dvd_iff_isRoot.mpr hPr
      have hP₁_ne : P₁ ≠ 0 := right_ne_zero_of_mul (hP₁ ▸ hP)
      have hmap_mul : P.map (algebraMap ℝ ℂ) = (X - C z) * P₁.map (algebraMap ℝ ℂ) := by
        rw [hP₁, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        change (X - C (z.re : ℂ)) * P₁.map (algebraMap ℝ ℂ) = _
        rw [hz_re]
      have hP₁c : P₁.map (algebraMap ℝ ℂ) ≠ 0 :=
        Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective |>.mpr hP₁_ne
      have hroots_eq :
          (P.map (algebraMap ℝ ℂ)).roots = {z} + (P₁.map (algebraMap ℝ ℂ)).roots := by
        rw [hmap_mul, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero z) hP₁c), roots_X_sub_C]
      have hc₁ :
          ((P₁.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card = c := by
        rw [hroots_eq, Multiset.filter_add, Multiset.card_add,
          Multiset.filter_singleton, ite_eq_left hz_disk, Multiset.card_singleton] at hc
        omega
      obtain ⟨A₁, B, hP₁_eq, hA₁_ne, hB_ne, hA₁_deg, hB_roots⟩ :=
        exists_factor_disk_roots c hP₁_ne hc₁
      refine ⟨(X - C z.re) * A₁, B, by rw [hP₁, hP₁_eq, mul_assoc],
        mul_ne_zero (X_sub_C_ne_zero z.re) hA₁_ne, hB_ne, ?_, hB_roots⟩
      rw [natDegree_mul (X_sub_C_ne_zero z.re) hA₁_ne, natDegree_X_sub_C, hA₁_deg]
      omega
    · obtain ⟨P₁, hP₁⟩ := realQuadFactor_dvd_of_root hz_im hz_eval
      have hQ_ne : realQuadFactor z ≠ 0 := (realQuadFactor_monic z).ne_zero
      have hP₁_ne : P₁ ≠ 0 := right_ne_zero_of_mul (hP₁ ▸ hP)
      have hQc : (realQuadFactor z).map (algebraMap ℝ ℂ) ≠ 0 :=
        Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective |>.mpr hQ_ne
      have hP₁c : P₁.map (algebraMap ℝ ℂ) ≠ 0 :=
        Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective |>.mpr hP₁_ne
      have hroots_eq : (P.map (algebraMap ℝ ℂ)).roots =
          {z, star z} + (P₁.map (algebraMap ℝ ℂ)).roots := by
        rw [hP₁, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hQc hP₁c),
          roots_realQuadFactor z]
      have hQ_filt :
          (({z, star z} : Multiset ℂ).filter (· ∈ openUnitDiameterDisk)).card = 2 := by
        have hsz : star z ∈ openUnitDiameterDisk := star_mem_openUnitDiameterDisk hz_disk
        rw [Multiset.insert_eq_cons, Multiset.filter_cons_of_pos _ hz_disk,
          Multiset.filter_singleton, ite_eq_left hsz]
        rfl
      have hc₁ :
          ((P₁.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card = c - 1 := by
        rw [hroots_eq, Multiset.filter_add, Multiset.card_add, hQ_filt] at hc
        omega
      obtain ⟨A₁, B, hP₁_eq, hA₁_ne, hB_ne, hA₁_deg, hB_roots⟩ :=
        exists_factor_disk_roots (c - 1) hP₁_ne hc₁
      have hc_ge : 1 ≤ c := by
        rw [hroots_eq, Multiset.filter_add, Multiset.card_add, hQ_filt] at hc
        omega
      refine ⟨realQuadFactor z * A₁, B, by rw [hP₁, hP₁_eq, mul_assoc],
        mul_ne_zero hQ_ne hA₁_ne, hB_ne, ?_, hB_roots⟩
      rw [natDegree_mul hQ_ne hA₁_ne, realQuadFactor_natDegree, hA₁_deg]
      omega

/-- A polynomial $B \in \mathbb{R}[X]$ satisfies `HasNonnegBernstein d B` if it can be represented
in the degree-$d$ Bernstein basis on $[0, 1]$ with nonnegative coefficients:
$B(x) = \sum_{j=0}^d a_j \binom{d}{j} x^j (1 - x)^{d - j}$ with $a_j \ge 0$. -/
def HasNonnegBernstein (d : ℕ) (B : ℝ[X]) : Prop :=
  ∃ a : ℕ → ℝ, (∀ j ≤ d, 0 ≤ a j) ∧
    B = ∑ j ∈ Finset.range (d + 1), C (a j) * bernsteinPolynomial ℝ d j

/-- Definitional unfolding of `HasNonnegBernstein`. -/
theorem hasNonnegBernstein_def (d : ℕ) (B : ℝ[X]) :
    HasNonnegBernstein d B ↔
      ∃ a : ℕ → ℝ, (∀ j ≤ d, 0 ≤ a j) ∧
        B = ∑ j ∈ Finset.range (d + 1), C (a j) * bernsteinPolynomial ℝ d j := by
  rfl

private lemma hasNonnegBernstein_mul {d₁ d₂ : ℕ} {B₁ B₂ : ℝ[X]}
    (h₁ : HasNonnegBernstein d₁ B₁) (h₂ : HasNonnegBernstein d₂ B₂) :
    HasNonnegBernstein (d₁ + d₂) (B₁ * B₂) := by
  classical
  rcases h₁ with ⟨a₁, ha₁, rfl⟩
  rcases h₂ with ⟨a₂, ha₂, rfl⟩
  let S := Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)
  refine ⟨fun k ↦ ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 = k),
      a₁ p.1 * a₂ p.2 * ((d₁.choose p.1 * d₂.choose p.2 : ℝ) / ((d₁ + d₂).choose k : ℝ)),
    fun k _hk ↦ Finset.sum_nonneg fun p hp ↦ ?_, ?_⟩
  · rcases Finset.mem_filter.mp hp with ⟨hpS, _⟩
    rcases Finset.mem_product.mp hpS with ⟨hp₁, hp₂⟩
    have h₁le : p.1 ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
    have h₂le : p.2 ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₂)
    exact mul_nonneg (mul_nonneg (ha₁ p.1 h₁le) (ha₂ p.2 h₂le)) (by positivity)
  · rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm : ∀ p ∈ S,
        (C (a₁ p.1) * bernsteinPolynomial ℝ d₁ p.1) *
          (C (a₂ p.2) * bernsteinPolynomial ℝ d₂ p.2) =
        C (a₁ p.1 * a₂ p.2 *
          ((d₁.choose p.1 * d₂.choose p.2 : ℝ) / ((d₁ + d₂).choose (p.1 + p.2) : ℝ))) *
          bernsteinPolynomial ℝ (d₁ + d₂) (p.1 + p.2) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      have h₁le : p.1 ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
      have h₂le : p.2 ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₂)
      calc
        (C (a₁ p.1) * bernsteinPolynomial ℝ d₁ p.1) *
            (C (a₂ p.2) * bernsteinPolynomial ℝ d₂ p.2)
          = C (a₁ p.1 * a₂ p.2) *
              (bernsteinPolynomial ℝ d₁ p.1 * bernsteinPolynomial ℝ d₂ p.2) := by
            rw [C_mul]; ring
        _ = C (a₁ p.1 * a₂ p.2 *
              ((d₁.choose p.1 * d₂.choose p.2 : ℝ) / ((d₁ + d₂).choose (p.1 + p.2) : ℝ))) *
              bernsteinPolynomial ℝ (d₁ + d₂) (p.1 + p.2) := by
            rw [bernsteinPolynomial_mul h₁le h₂le, ← mul_assoc, ← C_mul]
    rw [Finset.sum_congr rfl hterm]
    symm
    calc
      ∑ k ∈ Finset.range (d₁ + d₂ + 1),
          C (∑ p ∈ S.filter (fun p ↦ p.1 + p.2 = k),
            a₁ p.1 * a₂ p.2 *
              ((d₁.choose p.1 * d₂.choose p.2 : ℝ) / ((d₁ + d₂).choose k : ℝ))) *
            bernsteinPolynomial ℝ (d₁ + d₂) k
        = ∑ k ∈ Finset.range (d₁ + d₂ + 1),
            ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 = k),
              C (a₁ p.1 * a₂ p.2 *
                ((d₁.choose p.1 * d₂.choose p.2 : ℝ) / ((d₁ + d₂).choose (p.1 + p.2) : ℝ))) *
                bernsteinPolynomial ℝ (d₁ + d₂) (p.1 + p.2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ p ∈ S,
            C (a₁ p.1 * a₂ p.2 *
              ((d₁.choose p.1 * d₂.choose p.2 : ℝ) / ((d₁ + d₂).choose (p.1 + p.2) : ℝ))) *
              bernsteinPolynomial ℝ (d₁ + d₂) (p.1 + p.2) := by
          refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
          rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
          exact Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hp₁
            have := Finset.mem_range.mp hp₂
            omega)

private lemma hasNonnegBernstein_linear {r : ℝ} (hr : (r : ℂ) ∉ openUnitDiameterDisk) :
    HasNonnegBernstein 1 (X - C r) ∨ HasNonnegBernstein 1 (-(X - C r)) := by
  have hr_out : r ≤ 0 ∨ 1 ≤ r := by
    rw [ofReal_mem_openUnitDiameterDisk_iff, Set.mem_Ioo, not_and_or] at hr
    rcases hr with h | h
    · exact Or.inl (not_lt.mp h)
    · exact Or.inr (not_lt.mp h)
  rcases hr_out with hr0 | hr1
  · left
    refine ⟨fun j ↦ if j = 0 then -r else 1 - r, fun j _ ↦ by dsimp; split_ifs <;> linarith, ?_⟩
    refine Polynomial.funext fun x ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ite_true, Nat.one_ne_zero, ite_false, bernsteinPolynomial, eval_add, eval_mul, eval_C,
      eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
    norm_num
    ring
  · right
    refine ⟨fun j ↦ if j = 0 then r else r - 1, fun j _ ↦ by dsimp; split_ifs <;> linarith, ?_⟩
    refine Polynomial.funext fun x ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ite_true, Nat.one_ne_zero, ite_false, bernsteinPolynomial, eval_neg, eval_add, eval_mul,
      eval_C, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
    norm_num
    ring

private lemma hasNonnegBernstein_quad {z : ℂ} (hz : z ∉ openUnitDiameterDisk) :
    HasNonnegBernstein 2 (realQuadFactor z) := by
  have hre_im : 0 ≤ z.re ^ 2 - z.re + z.im ^ 2 := by
    rw [mem_openUnitDiameterDisk_iff_re_im, not_lt] at hz
    exact hz
  let a : ℕ → ℝ := fun j ↦
    if j = 0 then z.re ^ 2 + z.im ^ 2
    else if j = 1 then z.re ^ 2 - z.re + z.im ^ 2
    else (1 - z.re) ^ 2 + z.im ^ 2
  refine ⟨a, fun j _ ↦ ?_, ?_⟩
  · dsimp only [a]
    split_ifs <;> positivity
  · refine Polynomial.funext fun x ↦ ?_
    simp only [a, realQuadFactor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, bernsteinPolynomial, eval_add, eval_mul, eval_C, eval_natCast, eval_pow,
      eval_sub, eval_one, eval_X]
    norm_num
    ring

private lemma exists_sign_hasNonnegBernstein :
    ∀ (d : ℕ) {B : ℝ[X]}, B ≠ 0 → B.natDegree = d →
      (∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z ∉ openUnitDiameterDisk) →
      HasNonnegBernstein d B ∨ HasNonnegBernstein d (-B) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro B hB hd hroots
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · obtain ⟨b, hb⟩ : ∃ b : ℝ, B = C b := ⟨B.coeff 0, eq_C_of_natDegree_eq_zero hd⟩
      rcases le_total 0 b with hc | hc
      · left
        refine ⟨fun _ ↦ b, fun _ _ ↦ hc, ?_⟩
        rw [hb]
        simp [bernsteinPolynomial]
      · right
        refine ⟨fun _ ↦ -b, fun _ _ ↦ by linarith, ?_⟩
        rw [hb, ← C_neg]
        simp [bernsteinPolynomial]
    · have hBc_deg : 0 < (B.map (algebraMap ℝ ℂ)).natDegree := by
        rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hd]
      obtain ⟨z, hz_eval⟩ := IsAlgClosed.exists_root (B.map (algebraMap ℝ ℂ))
        (natDegree_pos_iff_degree_pos.mp hBc_deg).ne'
      have hz_out : z ∉ openUnitDiameterDisk := hroots z hz_eval
      by_cases hz_im : z.im = 0
      · have hz_re : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl hz_im.symm
        have hBr : B.eval z.re = 0 := by
          have h1 := eval_map_ofReal_eq B z.re
          rw [hz_re, hz_eval] at h1
          exact Complex.ofReal_eq_zero.mp h1.symm
        obtain ⟨B₁, hB₁⟩ := dvd_iff_isRoot.mpr hBr
        have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul (hB₁ ▸ hB)
        have hd₁ : B₁.natDegree = d - 1 := by
          have := natDegree_mul (X_sub_C_ne_zero z.re) hB₁_ne
          rw [← hB₁, hd, natDegree_X_sub_C] at this
          omega
        have hB₁_roots :
            ∀ w : ℂ, (B₁.map (algebraMap ℝ ℂ)).eval w = 0 → w ∉ openUnitDiameterDisk :=
          fun w hw ↦ hroots w (by rw [hB₁, Polynomial.map_mul, eval_mul, hw, mul_zero])
        have hlin := hasNonnegBernstein_linear (r := z.re) (by rwa [hz_re])
        have hind := ih (d - 1) (by omega) hB₁_ne hd₁ hB₁_roots
        have hd_add : 1 + (d - 1) = d := by omega
        rcases hlin with hL | hL <;> rcases hind with hR | hR
        · left
          have hm := hasNonnegBernstein_mul hL hR
          rwa [hd_add, ← hB₁] at hm
        · right
          have hm := hasNonnegBernstein_mul hL hR
          rwa [hd_add, mul_neg, ← hB₁] at hm
        · right
          have hm := hasNonnegBernstein_mul hL hR
          rwa [hd_add, neg_mul, ← hB₁] at hm
        · left
          have hm := hasNonnegBernstein_mul hL hR
          rwa [hd_add, neg_mul_neg, ← hB₁] at hm
      · obtain ⟨B₁, hB₁⟩ := realQuadFactor_dvd_of_root hz_im hz_eval
        have hQ_ne : realQuadFactor z ≠ 0 := (realQuadFactor_monic z).ne_zero
        have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul (hB₁ ▸ hB)
        have hd_ge2 : 2 ≤ d := by
          have := natDegree_mul hQ_ne hB₁_ne
          rw [← hB₁, hd, realQuadFactor_natDegree] at this
          omega
        have hd₁ : B₁.natDegree = d - 2 := by
          have := natDegree_mul hQ_ne hB₁_ne
          rw [← hB₁, hd, realQuadFactor_natDegree] at this
          omega
        have hB₁_roots :
            ∀ w : ℂ, (B₁.map (algebraMap ℝ ℂ)).eval w = 0 → w ∉ openUnitDiameterDisk :=
          fun w hw ↦ hroots w (by rw [hB₁, Polynomial.map_mul, eval_mul, hw, mul_zero])
        have hQ_bern := hasNonnegBernstein_quad hz_out
        have hind := ih (d - 2) (by omega) hB₁_ne hd₁ hB₁_roots
        have hd_add : 2 + (d - 2) = d := by omega
        rcases hind with hR | hR
        · left
          have hm := hasNonnegBernstein_mul hQ_bern hR
          rwa [hd_add, ← hB₁] at hm
        · right
          have hm := hasNonnegBernstein_mul hQ_bern hR
          rwa [hd_add, mul_neg, ← hB₁] at hm

/-- Every nonzero real polynomial $P$ of degree at most $N$ having at most $\kappa$ complex roots
(counted with multiplicity) in `openUnitDiameterDisk` factors over $\mathbb{R}$ as $P = A B$ with
$\deg A \le \kappa$, $\deg B \le N$, and `HasNonnegBernstein B.natDegree B`. -/
theorem exists_factor_nonnegBernstein {P : ℝ[X]} (hP : P ≠ 0) {N κ : ℕ}
    (hdeg : P.natDegree ≤ N)
    (hroots : ((P.map (algebraMap ℝ ℂ)).roots.filter (· ∈ openUnitDiameterDisk)).card ≤ κ) :
    ∃ A B : ℝ[X], P = A * B ∧ A.natDegree ≤ κ ∧ B.natDegree ≤ N ∧
      HasNonnegBernstein B.natDegree B := by
  obtain ⟨A₀, B₀, hP_eq, hA₀_ne, hB₀_ne, hA₀_deg, hB₀_roots⟩ :=
    exists_factor_disk_roots _ hP rfl
  have hB₀_deg : B₀.natDegree ≤ N := by
    have hmul := natDegree_mul hA₀_ne hB₀_ne
    rw [← hP_eq] at hmul
    omega
  rcases exists_sign_hasNonnegBernstein B₀.natDegree hB₀_ne rfl hB₀_roots with hpos | hneg
  · exact ⟨A₀, B₀, hP_eq, hA₀_deg.trans_le hroots, hB₀_deg, hpos⟩
  · refine ⟨-A₀, -B₀, by rw [neg_mul_neg, hP_eq], ?_, ?_, ?_⟩
    · rw [natDegree_neg]; exact hA₀_deg.trans_le hroots
    · rw [natDegree_neg]; exact hB₀_deg
    · rwa [natDegree_neg]

/-! ### Step 2: Shifted cosine norm identity and one-sided Harnack bound -/

/-- The shifted complex cosine map $\zeta \mapsto (1 + \cos \zeta) / 2$ sending $\mathbb{R}$ onto
$[0, 1]$. -/
noncomputable def cosHalfMap (ζ : ℂ) : ℂ :=
  (1 + Complex.cos ζ) / 2

/-- Definitional unfolding of `cosHalfMap`. -/
theorem cosHalfMap_def (ζ : ℂ) : cosHalfMap ζ = (1 + Complex.cos ζ) / 2 := by
  rfl

/-- Restriction of `cosHalfMap` to $\mathbb{R}$:
`cosHalfMap (θ : ℂ) = ((1 + Real.cos θ) / 2 : ℂ)`. -/
@[simp, grind =]
theorem cosHalfMap_ofReal (θ : ℝ) : cosHalfMap (θ : ℂ) = (((1 + Real.cos θ) / 2 : ℝ) : ℂ) := by
  simp [cosHalfMap, Complex.ofReal_cos]

/-- Even symmetry `cosHalfMap (-ζ) = cosHalfMap ζ`. -/
@[simp, grind =]
theorem cosHalfMap_neg (ζ : ℂ) : cosHalfMap (-ζ) = cosHalfMap ζ := by
  simp [cosHalfMap, Complex.cos_neg]

/-- $2\pi$-periodicity `cosHalfMap (ζ + 2 * π) = cosHalfMap ζ`. -/
@[simp, grind =]
theorem cosHalfMap_add_two_pi (ζ : ℂ) : cosHalfMap (ζ + 2 * (Real.pi : ℂ)) = cosHalfMap ζ := by
  simp [cosHalfMap, Complex.cos_add_two_pi]

/-- Reflection symmetry `cosHalfMap (π - ζ) = 1 - cosHalfMap ζ`. -/
theorem cosHalfMap_pi_sub (ζ : ℂ) : cosHalfMap ((Real.pi : ℂ) - ζ) = 1 - cosHalfMap ζ := by
  simp only [cosHalfMap, Complex.cos_pi_sub]
  ring

private lemma cosh_sub_one_div_two (s : ℝ) :
    (Real.cosh s - 1) / 2 = Real.sinh (s / 2) ^ 2 := by
  have h2 := Real.cosh_two_mul (s / 2)
  have h1 := Real.cosh_sq_sub_sinh_sq (s / 2)
  rw [show 2 * (s / 2) = s by ring] at h2
  linarith

/-- Exact modulus of `cosHalfMap` along a horizontal line:
$\|(1 + \cos(\theta_0 + i s)) / 2\| = (1 + \cos \theta_0) / 2 + \sinh^2(s / 2)$. -/
theorem norm_cosHalfMap_add_mul_I (θ₀ s : ℝ) :
    ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I)‖ =
      (1 + Real.cos θ₀) / 2 + Real.sinh (s / 2) ^ 2 := by
  have hcos : 1 + Complex.cos ((θ₀ : ℂ) + (s : ℂ) * I) =
      ((1 + Real.cos θ₀ * Real.cosh s : ℝ) : ℂ) +
        ((-Real.sin θ₀ * Real.sinh s : ℝ) : ℂ) * I := by
    rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    push_cast
    ring
  have hcosh_ge : 0 ≤ Real.cosh s + Real.cos θ₀ := by
    have h1 : 1 ≤ Real.cosh s := by
      nlinarith [Real.cosh_sq' s, sq_nonneg (Real.sinh s), Real.cosh_pos s]
    linarith [Real.neg_one_le_cos θ₀]
  have hsq : ‖1 + Complex.cos ((θ₀ : ℂ) + (s : ℂ) * I)‖ ^ 2 =
      (Real.cosh s + Real.cos θ₀) ^ 2 := by
    rw [hcos, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have htrig := Real.sin_sq_add_cos_sq θ₀
    have hhyp := Real.cosh_sq_sub_sinh_sq s
    nlinarith
  have hnorm : ‖1 + Complex.cos ((θ₀ : ℂ) + (s : ℂ) * I)‖ = Real.cosh s + Real.cos θ₀ :=
    (sq_eq_sq₀ (norm_nonneg _) hcosh_ge).mp hsq
  calc
    ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I)‖ =
        ‖1 + Complex.cos ((θ₀ : ℂ) + (s : ℂ) * I)‖ / 2 := by
      simp [cosHalfMap]
    _ = (Real.cosh s + Real.cos θ₀) / 2 := by rw [hnorm]
    _ = (1 + Real.cos θ₀) / 2 + (Real.cosh s - 1) / 2 := by ring
    _ = (1 + Real.cos θ₀) / 2 + Real.sinh (s / 2) ^ 2 := by rw [cosh_sub_one_div_two]

/-- Exact modulus of `1 - cosHalfMap` along a horizontal line:
$\|1 - (1 + \cos(\theta_0 + i s)) / 2\| = (1 - \cos \theta_0) / 2 + \sinh^2(s / 2)$. -/
theorem norm_one_sub_cosHalfMap_add_mul_I (θ₀ s : ℝ) :
    ‖1 - cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I)‖ =
      (1 - Real.cos θ₀) / 2 + Real.sinh (s / 2) ^ 2 := by
  have h1 : 1 - cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) =
      cosHalfMap (((Real.pi - θ₀ : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I) := by
    rw [← cosHalfMap_pi_sub]
    congr 1
    push_cast
    ring
  rw [h1, norm_cosHalfMap_add_mul_I, Real.cos_pi_sub]
  have hsinh : Real.sinh (-s / 2) ^ 2 = Real.sinh (s / 2) ^ 2 := by
    rw [show -s / 2 = -(s / 2) by ring, Real.sinh_neg, neg_sq]
  rw [hsinh]
  ring

private lemma sinh_half_sq_le_tight {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 16) :
    Real.sinh (H / 2) ^ 2 ≤ (9 / 32) * H ^ 2 := by
  have h_abs : |H / 2| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have he1 : Real.exp (H / 2) - 1 - H / 2 ≤ (H / 2) ^ 2 :=
    (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h_abs)).2
  have he2 : -(H / 2) + 1 ≤ Real.exp (-(H / 2)) := Real.add_one_le_exp (-(H / 2))
  have hsinh_nn : 0 ≤ Real.sinh (H / 2) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith : -(H / 2) ≤ H / 2)]
  have hH2 : H ^ 2 ≤ H / 16 := by nlinarith
  have hsinh_ub : Real.sinh (H / 2) ≤ (65 / 128) * H := by
    rw [Real.sinh_eq]
    have hq : (H / 2) ^ 2 = H ^ 2 / 4 := by ring
    linarith
  have hsq : Real.sinh (H / 2) ^ 2 ≤ ((65 / 128) * H) ^ 2 :=
    pow_le_pow_left₀ hsinh_nn hsinh_ub 2
  have hsq' : ((65 / 128) * H) ^ 2 = (4225 / 16384) * H ^ 2 := by ring
  have hH2_nn : 0 ≤ H ^ 2 := sq_nonneg H
  linarith

private lemma sinh_half_sq_le {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 16) :
    Real.sinh (H / 2) ^ 2 ≤ H ^ 2 / 3 := by
  have ht := sinh_half_sq_le_tight hH0 hH1
  have hH2_nn : 0 ≤ H ^ 2 := sq_nonneg H
  linarith

private lemma eval_bernstein_norm_le {d : ℕ} {B : ℝ[X]} {a : ℕ → ℝ}
    (ha : ∀ j ≤ d, 0 ≤ a j)
    (hB : B = ∑ j ∈ Finset.range (d + 1), C (a j) * bernsteinPolynomial ℝ d j)
    (θ₀ H : ℝ) (s : ℝ) (hs : s = H ∨ s = -H) :
    let u₀ := (1 + Real.cos θ₀) / 2
    let σ := Real.sinh (H / 2) ^ 2
    ‖(B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I))‖ ≤
      ∑ j ∈ Finset.range (d + 1),
        a j * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j) := by
  intro u₀ σ
  set z := cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I)
  have hσ_eq : Real.sinh (s / 2) ^ 2 = σ := by
    rcases hs with rfl | rfl
    · rfl
    · dsimp [σ]; rw [show -H / 2 = -(H / 2) by ring, Real.sinh_neg, neg_sq]
  have hz1 : ‖z‖ = u₀ + σ := by
    dsimp [z, u₀]; rw [norm_cosHalfMap_add_mul_I, hσ_eq]
  have hz2 : ‖1 - z‖ = 1 - u₀ + σ := by
    dsimp [z, u₀]
    rw [norm_one_sub_cosHalfMap_add_mul_I, hσ_eq]
    ring
  rw [hB, Polynomial.map_sum, eval_finsetSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have haj : 0 ≤ a j := ha j hj_le
  simp only [bernsteinPolynomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_natCast,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, eval_mul,
    eval_C, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  change ‖((a j : ℝ) : ℂ) * ((d.choose j : ℂ) * z ^ j * (1 - z) ^ (d - j))‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg haj,
    Complex.norm_natCast, norm_pow, norm_pow, hz1, hz2]
  ring_nf
  exact le_rfl

private lemma cos_diff_lower_bound {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 3 * Real.pi / 4) :
    (y + x) * (y - x) / (3 * Real.pi ^ 2) ≤ (1 + Real.cos x) / 2 - (1 + Real.cos y) / 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiff : (1 + Real.cos x) / 2 - (1 + Real.cos y) / 2 =
      Real.sin ((y + x) / 2) * Real.sin ((y - x) / 2) := by
    have hcs := Real.cos_sub_cos x y
    rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg,
      show (x + y) / 2 = (y + x) / 2 by ring] at hcs
    linarith
  rw [hdiff]
  have h2 := Real.mul_le_sin (x := (y - x) / 2) (by linarith) (by linarith)
  have hp2 : 0 ≤ 2 / Real.pi * ((y - x) / 2) := mul_nonneg (by positivity) (by linarith)
  by_cases hsum : y + x ≤ Real.pi
  · have h1 := Real.mul_le_sin (x := (y + x) / 2) (by linarith) (by linarith)
    have hp1 : 0 ≤ 2 / Real.pi * ((y + x) / 2) := mul_nonneg (by positivity) (by linarith)
    have hmul := mul_le_mul h1 h2 hp2 (hp1.trans h1)
    calc
      (y + x) * (y - x) / (3 * Real.pi ^ 2)
        ≤ (2 / Real.pi * ((y + x) / 2)) * (2 / Real.pi * ((y - x) / 2)) := by
          have : (2 / Real.pi * ((y + x) / 2)) * (2 / Real.pi * ((y - x) / 2)) =
              (y + x) * (y - x) / Real.pi ^ 2 := by field_simp
          rw [this]
          have hnn : 0 ≤ (y + x) * (y - x) := mul_nonneg (by linarith) (by linarith)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg Real.pi]
      _ ≤ Real.sin ((y + x) / 2) * Real.sin ((y - x) / 2) := hmul
  · push Not at hsum
    rw [← Real.sin_pi_sub ((y + x) / 2)]
    have h1 := Real.mul_le_sin (x := Real.pi - (y + x) / 2) (by linarith) (by linarith)
    have hp1 : 0 ≤ 2 / Real.pi * (Real.pi - (y + x) / 2) :=
      mul_nonneg (by positivity) (by linarith)
    have hmul := mul_le_mul h1 h2 hp2 (hp1.trans h1)
    have hge : (y + x) / 6 ≤ Real.pi - (y + x) / 2 := by linarith
    calc
      (y + x) * (y - x) / (3 * Real.pi ^ 2)
        = (2 / Real.pi * ((y + x) / 6)) * (2 / Real.pi * ((y - x) / 2)) := by
          field_simp; ring
      _ ≤ (2 / Real.pi * (Real.pi - (y + x) / 2)) * (2 / Real.pi * ((y - x) / 2)) := by
          gcongr
      _ ≤ Real.sin (Real.pi - (y + x) / 2) * Real.sin ((y - x) / 2) := hmul

private lemma cos_diff_upper_bound (x y : ℝ) :
    |(1 + Real.cos x) / 2 - (1 + Real.cos y) / 2| ≤ |y + x| * |y - x| / 4 := by
  have hdiff : (1 + Real.cos x) / 2 - (1 + Real.cos y) / 2 =
      Real.sin ((y + x) / 2) * Real.sin ((y - x) / 2) := by
    have hcs := Real.cos_sub_cos x y
    rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg,
      show (x + y) / 2 = (y + x) / 2 by ring] at hcs
    linarith
  rw [hdiff, abs_mul]
  have h1 : |Real.sin ((y + x) / 2)| ≤ |y + x| / 2 := by
    simpa [abs_div] using Real.abs_sin_le_abs (x := (y + x) / 2)
  have h2 : |Real.sin ((y - x) / 2)| ≤ |y - x| / 2 := by
    simpa [abs_div] using Real.abs_sin_le_abs (x := (y - x) / 2)
  calc
    |Real.sin ((y + x) / 2)| * |Real.sin ((y - x) / 2)|
      ≤ (|y + x| / 2) * (|y - x| / 2) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = |y + x| * |y - x| / 4 := by ring

private lemma div_pow_mul_div_pow_le_exp {x₁ y₁ x₂ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (j m : ℕ) :
    x₁ ^ j * x₂ ^ m ≤
      Real.exp ((j : ℝ) * (x₁ - y₁) / y₁ + (m : ℝ) * (x₂ - y₂) / y₂) * (y₁ ^ j * y₂ ^ m) := by
  have hr₁ : x₁ / y₁ ≤ Real.exp ((x₁ - y₁) / y₁) := by
    have heq : x₁ / y₁ = (x₁ - y₁) / y₁ + 1 := by field_simp; ring
    rw [heq]
    exact Real.add_one_le_exp _
  have hr₂ : x₂ / y₂ ≤ Real.exp ((x₂ - y₂) / y₂) := by
    have heq : x₂ / y₂ = (x₂ - y₂) / y₂ + 1 := by field_simp; ring
    rw [heq]
    exact Real.add_one_le_exp _
  have hp₁ : (x₁ / y₁) ^ j ≤ Real.exp ((j : ℝ) * ((x₁ - y₁) / y₁)) := by
    calc
      (x₁ / y₁) ^ j ≤ (Real.exp ((x₁ - y₁) / y₁)) ^ j :=
        pow_le_pow_left₀ (div_nonneg hx₁ hy₁.le) hr₁ j
      _ = Real.exp ((j : ℝ) * ((x₁ - y₁) / y₁)) := (Real.exp_nat_mul _ j).symm
  have hp₂ : (x₂ / y₂) ^ m ≤ Real.exp ((m : ℝ) * ((x₂ - y₂) / y₂)) := by
    calc
      (x₂ / y₂) ^ m ≤ (Real.exp ((x₂ - y₂) / y₂)) ^ m :=
        pow_le_pow_left₀ (div_nonneg hx₂ hy₂.le) hr₂ m
      _ = Real.exp ((m : ℝ) * ((x₂ - y₂) / y₂)) := (Real.exp_nat_mul _ m).symm
  have hmul := mul_le_mul hp₁ hp₂ (by positivity) (by positivity)
  rw [← Real.exp_add, div_pow, div_pow, div_mul_div_comm,
    div_le_iff₀ (mul_pos (pow_pos hy₁ j) (pow_pos hy₂ m))] at hmul
  simpa [mul_div_assoc] using hmul

private lemma affine_le_max_endpoints {A B t₀ t₁ t : ℝ} (ht₀ : t₀ ≤ t) (ht₁ : t ≤ t₁) :
    A * t + B ≤ max (A * t₀ + B) (A * t₁ + B) := by
  rcases le_or_gt 0 A with hA | hA
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

private lemma norm_cosHalfMap_sub_right_endpoint_le {θ₀ s α H : ℝ}
    (hθ₀_nn : 0 ≤ θ₀) (hs_abs : |s| = H) (hH_pos : 0 < H) (hH_le : H ≤ 1 / 16)
    (hα_nn : 0 ≤ α) (hα_up : α + H ≤ 3 * Real.pi / 4)
    (hdist_θ : |α - θ₀| ≤ 4 * H) (hsum_le : θ₀ + α ≤ 4 * (2 * α + H)) :
    ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (((1 + Real.cos α) / 2 : ℝ) : ℂ)‖ ≤
      336 * (((1 + Real.cos α) / 2) - ((1 + Real.cos (α + H)) / 2)) := by
  set L := (1 + Real.cos α) / 2 - (1 + Real.cos (α + H)) / 2
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hL_ge : (2 * α + H) * H ≤ 48 * L := by
    have h1 := cos_diff_lower_bound hα_nn (by linarith : α ≤ α + H) hα_up
    rw [show α + H + α = 2 * α + H by ring, show α + H - α = H by ring] at h1
    have h2 : (2 * α + H) * H / 48 ≤ L := by
      refine le_trans ?_ h1
      have hnn : 0 ≤ (2 * α + H) * H := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
      nlinarith
    linarith
  have hz_re : cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (((1 + Real.cos α) / 2 : ℝ) : ℂ) =
      (((1 + Real.cos θ₀) / 2 - (1 + Real.cos α) / 2 +
          Real.cos θ₀ * Real.sinh (s / 2) ^ 2 : ℝ) : ℂ) +
        ((-Real.sin θ₀ * Real.sinh s / 2 : ℝ) : ℂ) * I := by
    simp only [cosHalfMap, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    have hcosh := cosh_sub_one_div_two s
    have hcosh' : Real.cosh s = 1 + 2 * Real.sinh (s / 2) ^ 2 := by linarith
    rw [hcosh']
    push_cast
    ring
  have hnorm_le : ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (((1 + Real.cos α) / 2 : ℝ) : ℂ)‖ ≤
      |(1 + Real.cos θ₀) / 2 - (1 + Real.cos α) / 2| +
        |Real.cos θ₀ * Real.sinh (s / 2) ^ 2| +
        |-Real.sin θ₀ * Real.sinh s / 2| := by
    rw [hz_re]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_add_le ((1 + Real.cos θ₀) / 2 - (1 + Real.cos α) / 2)
      (Real.cos θ₀ * Real.sinh (s / 2) ^ 2)]
  have hterm1 : |(1 + Real.cos θ₀) / 2 - (1 + Real.cos α) / 2| ≤
      4 * ((2 * α + H) * H) := by
    have hc := cos_diff_upper_bound θ₀ α
    have h1 : |α + θ₀| ≤ 4 * (2 * α + H) := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc
      |(1 + Real.cos θ₀) / 2 - (1 + Real.cos α) / 2| ≤ |α + θ₀| * |α - θ₀| / 4 := hc
      _ ≤ (4 * (2 * α + H)) * (4 * H) / 4 := by gcongr
      _ = 4 * ((2 * α + H) * H) := by ring
  have hσ_le : Real.sinh (s / 2) ^ 2 ≤ H ^ 2 / 3 := by
    have heq_abs : Real.sinh (s / 2) ^ 2 = Real.sinh (|s| / 2) ^ 2 := by
      rcases abs_cases s with ⟨hpos_s, _⟩ | ⟨hneg_s, _⟩
      · rw [hpos_s]
      · rw [hneg_s, show -s / 2 = -(s / 2) by ring, Real.sinh_neg, neg_sq]
    rw [heq_abs, hs_abs]
    exact sinh_half_sq_le hH_pos hH_le
  have hH2_le : H ^ 2 ≤ (2 * α + H) * H := by nlinarith
  have hterm2 : |Real.cos θ₀ * Real.sinh (s / 2) ^ 2| ≤ (1 / 3) * ((2 * α + H) * H) := by
    have habs_prod :
        |Real.cos θ₀ * Real.sinh (s / 2) ^ 2| ≤ Real.sinh (s / 2) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sinh (s / 2)))]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one θ₀)
    exact habs_prod.trans (hσ_le.trans (by linarith))
  have hsinh_le : |Real.sinh s| ≤ 9 * H / 8 := by
    have hsinhH : Real.sinh H ^ 2 ≤ (9 * H / 8) ^ 2 := by
      have htwo : H = 2 * (H / 2) := by ring
      conv_lhs => rw [htwo, Real.sinh_two_mul]
      rw [mul_pow, mul_pow]
      have hch_half : Real.cosh (H / 2) ^ 2 ≤ 9 / 8 := by
        have hH2 : H ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hH_pos.le hH_le 2
        rw [Real.cosh_sq']
        linarith [sinh_half_sq_le hH_pos hH_le]
      have hsh_half := sinh_half_sq_le_tight hH_pos hH_le
      nlinarith [sq_nonneg (Real.sinh (H / 2))]
    have hpos : 0 ≤ Real.sinh H := by
      rw [Real.sinh_eq]
      have : Real.exp (-H) ≤ Real.exp H := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hsinh_abs : |Real.sinh s| = Real.sinh H := by
      rcases eq_or_eq_neg_of_abs_eq hs_abs with rfl | rfl
      · exact abs_of_nonneg hpos
      · rw [Real.sinh_neg, abs_neg, abs_of_nonneg hpos]
    rw [hsinh_abs]
    nlinarith
  have hterm3 : |-Real.sin θ₀ * Real.sinh s / 2| ≤ (9 / 4) * ((2 * α + H) * H) := by
    have hsin_θ : |Real.sin θ₀| ≤ 4 * (2 * α + H) := by
      refine (Real.abs_sin_le_abs (x := θ₀)).trans ?_
      rw [abs_of_nonneg hθ₀_nn]
      linarith
    have hm := mul_le_mul hsin_θ hsinh_le (abs_nonneg _) (by positivity)
    rw [abs_div, abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
    calc
      |Real.sin θ₀| * |Real.sinh s| / 2
        ≤ (4 * (2 * α + H)) * (9 * H / 8) / 2 :=
          div_le_div_of_nonneg_right hm zero_le_two
      _ = (9 / 4) * ((2 * α + H) * H) := by ring
  calc
    ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (((1 + Real.cos α) / 2 : ℝ) : ℂ)‖
      ≤ |(1 + Real.cos θ₀) / 2 - (1 + Real.cos α) / 2| +
          |Real.cos θ₀ * Real.sinh (s / 2) ^ 2| +
          |-Real.sin θ₀ * Real.sinh s / 2| := hnorm_le
    _ ≤ 4 * ((2 * α + H) * H) + (1 / 3) * ((2 * α + H) * H) +
          (9 / 4) * ((2 * α + H) * H) := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (79 / 12) * ((2 * α + H) * H) := by ring
    _ ≤ 7 * ((2 * α + H) * H) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 7 * (48 * L) := mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    _ = 336 * L := by ring

private lemma eval_bernstein_sum_eq {d : ℕ} {B : ℝ[X]} {coeff : ℕ → ℝ}
    (hB_eq : B = ∑ j ∈ Finset.range (d + 1), C (coeff j) * bernsteinPolynomial ℝ d j) (u : ℝ) :
    B.eval u =
      ∑ j ∈ Finset.range (d + 1), coeff j * (d.choose j : ℝ) * u ^ j * (1 - u) ^ (d - j) := by
  rw [hB_eq, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bernsteinPolynomial, eval_mul, eval_C, eval_natCast, eval_pow, eval_sub,
    eval_one, eval_X]
  ring

private lemma one_sub_cos_half_le (θ : ℝ) : 1 - (1 + Real.cos θ) / 2 ≤ θ ^ 2 / 4 := by
  have h1 : 1 - (1 + Real.cos θ) / 2 = Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have h2 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith [show (θ / 2) ^ 2 = θ ^ 2 / 4 by ring]

private lemma abs_eq_of_eq_or_neg {s H : ℝ} (hH : 0 < H) (hs : s = H ∨ s = -H) : |s| = H := by
  rcases hs with rfl | rfl
  · exact abs_of_pos hH
  · rw [abs_neg, abs_of_pos hH]

private lemma sinh_half_sq_pos {H : ℝ} (hH : 0 < H) : 0 < Real.sinh (H / 2) ^ 2 := by
  have hsh_ne : Real.sinh (H / 2) ≠ 0 := by
    rw [Real.sinh_eq]
    have : Real.exp (-(H / 2)) < Real.exp (H / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  positivity

private lemma cos_half_subinterval_bounds {α H : ℝ} (hα : 0 ≤ α) (hH : 0 < H)
    (hup : α + H ≤ 3 * Real.pi / 4) :
    0 ≤ (1 + Real.cos (α + H)) / 2 ∧
      (1 + Real.cos (α + H)) / 2 < (1 + Real.cos α) / 2 ∧
      (1 + Real.cos α) / 2 ≤ 1 := by
  refine ⟨by linarith [Real.neg_one_le_cos (α + H)], ?_, by linarith [Real.cos_le_one α]⟩
  have h1 := cos_diff_lower_bound hα (by linarith : α ≤ α + H) hup
  rw [show α + H + α = 2 * α + H by ring, show α + H - α = H by ring] at h1
  have hpos : 0 < (2 * α + H) * H / (3 * Real.pi ^ 2) := by positivity
  linarith

private lemma bernstein_term_le_exp_mul {d j : ℕ} {c u₀ σ u C_exp : ℝ}
    (hc : 0 ≤ c) (hu_pos : 0 < u) (h1u_pos : 0 < 1 - u)
    (h1 : 0 ≤ u₀ + σ) (h2 : 0 ≤ 1 - u₀ + σ)
    (hexp : (j : ℝ) * (u₀ + σ - u) / u +
      ((d - j : ℕ) : ℝ) * (1 - u₀ + σ - (1 - u)) / (1 - u) ≤ C_exp) :
    c * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j) ≤
      Real.exp C_exp * (c * (d.choose j : ℝ) * u ^ j * (1 - u) ^ (d - j)) := by
  have hcj : 0 ≤ c * (d.choose j : ℝ) := mul_nonneg hc (by positivity)
  have hpow := (div_pow_mul_div_pow_le_exp hu_pos h1u_pos h1 h2 j (d - j)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity))
  calc
    c * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j)
      = (c * (d.choose j : ℝ)) * ((u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j)) := by ring
    _ ≤ (c * (d.choose j : ℝ)) * (Real.exp C_exp * (u ^ j * (1 - u) ^ (d - j))) :=
      mul_le_mul_of_nonneg_left hpow hcj
    _ = Real.exp C_exp * (c * (d.choose j : ℝ) * u ^ j * (1 - u) ^ (d - j)) := by ring

private lemma exists_harnack_interval_small {d κ : ℕ} {B : ℝ[X]} {coeff : ℕ → ℝ}
    (hcoeff : ∀ j ≤ d, 0 ≤ coeff j)
    (hB_eq : B = ∑ j ∈ Finset.range (d + 1), C (coeff j) * bernsteinPolynomial ℝ d j)
    {H : ℝ} (hH_pos : 0 < H) (hH_le : H ≤ 1 / 16)
    (hdH : (d : ℝ) * H ^ 2 ≤ (κ : ℝ) / 16)
    {θ₀ : ℝ} (hθ₀_nn : 0 ≤ θ₀) (hsmall : θ₀ ≤ 6 * H)
    {s : ℝ} (hs : s = H ∨ s = -H) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (b : ℂ)‖ ≤ 336 * (b - a) ∧
      ∀ u ∈ Icc a b,
        ‖(B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I))‖ ≤
          2 * Real.exp (85 * (κ : ℝ)) * B.eval u := by
  let u₀ := (1 + Real.cos θ₀) / 2
  let σ := Real.sinh (H / 2) ^ 2
  let α := θ₀ + 4 * H
  have hα_nn : 0 ≤ α := by dsimp [α]; linarith
  have hα_up : α + H ≤ 3 * Real.pi / 4 := by dsimp [α]; linarith [Real.two_le_pi]
  let b := (1 + Real.cos α) / 2
  let a := (1 + Real.cos (α + H)) / 2
  obtain ⟨ha_nn, hab, hb_le⟩ := cos_half_subinterval_bounds hα_nn hH_pos hα_up
  have hdist_b : ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (b : ℂ)‖ ≤ 336 * (b - a) :=
    norm_cosHalfMap_sub_right_endpoint_le hθ₀_nn (abs_eq_of_eq_or_neg hH_pos hs) hH_pos hH_le
      hα_nn hα_up (by rw [show α - θ₀ = 4 * H by dsimp [α]; ring, abs_of_pos (by positivity)])
      (by dsimp [α]; linarith)
  have hnorm_sum := eval_bernstein_norm_le hcoeff hB_eq θ₀ H s hs
  dsimp only at hnorm_sum
  have hσ_pos : 0 < σ := sinh_half_sq_pos hH_pos
  have hσ_le : σ ≤ H ^ 2 / 3 := sinh_half_sq_le hH_pos hH_le
  have hu₀_nn : 0 ≤ u₀ := by dsimp [u₀]; linarith [Real.neg_one_le_cos θ₀]
  have hu₀_le : u₀ ≤ 1 := by dsimp [u₀]; linarith [Real.cos_le_one θ₀]
  refine ⟨a, b, ha_nn, hab, hb_le, hdist_b, fun u hu ↦ ?_⟩
  have ha_ge_half : 1 / 2 ≤ a := by
    dsimp [a]
    have : 0 ≤ Real.cos (α + H) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp [α]; linarith [Real.two_le_pi], by dsimp [α]; linarith [Real.two_le_pi]⟩
    linarith
  have hu_pos : 0 < u := by linarith [hu.1]
  have h1_sub_u_pos : 0 < 1 - u := by
    have hb_lt1 : b < 1 := by
      have h0 := cos_diff_lower_bound (le_refl 0) hα_nn (by linarith)
      have hpos : 0 < (α + 0) * (α - 0) / (3 * Real.pi ^ 2) := by
        have : 0 < α := by dsimp [α]; linarith
        positivity
      rw [Real.cos_zero] at h0
      dsimp [b]; linarith
    linarith [hu.2]
  have h1_sub_le : 1 - u₀ + σ ≤ 1 - u := by
    have hgap := cos_diff_lower_bound hθ₀_nn (by dsimp [α]; linarith : θ₀ ≤ α)
      (by dsimp [α]; linarith)
    have hgap' : H ^ 2 / 3 ≤ u₀ - b := by
      refine le_trans ?_ hgap
      have h1 : 16 * H ^ 2 ≤ (α + θ₀) * (α - θ₀) := by
        rw [show α - θ₀ = 4 * H by dsimp [α]; ring]
        have : 4 * H ≤ α + θ₀ := by dsimp [α]; linarith
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
      nlinarith
    linarith [hu.2]
  have hu₀_sub_a : u₀ - a ≤ 85 * H ^ 2 / 4 := by
    have hc := cos_diff_upper_bound θ₀ (α + H)
    have hge : u₀ - a ≤ |u₀ - a| := le_abs_self _
    refine hge.trans (hc.trans ?_)
    have h1 : |α + H + θ₀| ≤ 17 * H := by
      rw [abs_of_nonneg (by dsimp [α]; linarith)]
      dsimp [α]; linarith
    have h2 : |α + H - θ₀| ≤ 5 * H := by
      rw [show α + H - θ₀ = 5 * H by dsimp [α]; ring, abs_of_pos (by positivity)]
    calc
      |α + H + θ₀| * |α + H - θ₀| / 4 ≤ (17 * H) * (5 * H) / 4 := by gcongr
      _ = 85 * H ^ 2 / 4 := by ring
  have hsum_le :
      ∑ j ∈ Finset.range (d + 1),
        coeff j * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j) ≤
      Real.exp (85 * (κ : ℝ)) * B.eval u := by
    rw [eval_bernstein_sum_eq hB_eq u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine bernstein_term_le_exp_mul (hcoeff j hj_le) hu_pos h1_sub_u_pos
      (by linarith) (by linarith) ?_
    have ht2 : ((d - j : ℕ) : ℝ) * (1 - u₀ + σ - (1 - u)) / (1 - u) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) h1_sub_u_pos.le
    have hdiff_nn : 0 ≤ u₀ + σ - u := by linarith [hu.2, h1_sub_le]
    have ht1 : (j : ℝ) * (u₀ + σ - u) / u ≤ 44 * ((d : ℝ) * H ^ 2) := by
      have hj_d : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hj_le
      have hnum : u₀ + σ - u ≤ 22 * H ^ 2 := by linarith [hu.1, hu₀_sub_a, hσ_le]
      have hm : (j : ℝ) * (u₀ + σ - u) ≤ (d : ℝ) * (22 * H ^ 2) :=
        mul_le_mul hj_d hnum hdiff_nn (by positivity)
      have hu_ge_half : (1 / 2 : ℝ) ≤ u := le_trans ha_ge_half hu.1
      calc
        (j : ℝ) * (u₀ + σ - u) / u
          ≤ ((d : ℝ) * (22 * H ^ 2)) / (1 / 2) :=
            div_le_div₀ (by positivity) hm (by norm_num) hu_ge_half
        _ = 44 * ((d : ℝ) * H ^ 2) := by ring
    have hκ_nn : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    linarith [hdH]
  have hB_nn : 0 ≤ B.eval u := by
    rw [eval_bernstein_sum_eq hB_eq u]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have := hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    positivity
  have hexp_pos : 0 ≤ Real.exp (85 * (κ : ℝ)) := Real.exp_nonneg _
  linarith [mul_nonneg hexp_pos hB_nn]

private lemma subset_bernstein_sum_le_eval {d : ℕ} {B : ℝ[X]} {coeff : ℕ → ℝ}
    (hcoeff : ∀ j ≤ d, 0 ≤ coeff j)
    (hB_eq : B = ∑ j ∈ Finset.range (d + 1), C (coeff j) * bernsteinPolynomial ℝ d j)
    {S : Finset ℕ} (hS : S ⊆ Finset.range (d + 1)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : 0 ≤ 1 - u) :
    ∑ j ∈ S, coeff j * (d.choose j : ℝ) * u ^ j * (1 - u) ^ (d - j) ≤ B.eval u := by
  rw [eval_bernstein_sum_eq hB_eq u]
  refine Finset.sum_le_sum_of_subset_of_nonneg hS fun j hj _ ↦ ?_
  have := hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  positivity

private lemma exists_harnack_interval_dom_le {d κ : ℕ} {B : ℝ[X]} {coeff : ℕ → ℝ}
    (hcoeff : ∀ j ≤ d, 0 ≤ coeff j)
    (hB_eq : B = ∑ j ∈ Finset.range (d + 1), C (coeff j) * bernsteinPolynomial ℝ d j)
    {H : ℝ} (hH_pos : 0 < H) (hH_le : H ≤ 1 / 16)
    (hdH : (d : ℝ) * H ^ 2 ≤ (κ : ℝ) / 16)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2)) (hlarge : 6 * H < θ₀)
    {s : ℝ} (hs : s = H ∨ s = -H)
    (hdom :
      let u₀ := (1 + Real.cos θ₀) / 2
      let σ := Real.sinh (H / 2) ^ 2
      let term (j : ℕ) : ℝ := coeff j * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j)
      ∑ j ∈ (Finset.range (d + 1)).filter (fun j : ℕ ↦ ¬((j : ℝ) ≤ (d : ℝ) * u₀)), term j ≤
        ∑ j ∈ (Finset.range (d + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (d : ℝ) * u₀), term j) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (b : ℂ)‖ ≤ 336 * (b - a) ∧
      ∀ u ∈ Icc a b,
        ‖(B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I))‖ ≤
          2 * Real.exp (85 * (κ : ℝ)) * B.eval u := by
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hθ₀_pos : 0 < θ₀ := by linarith
  let u₀ := (1 + Real.cos θ₀) / 2
  let σ := Real.sinh (H / 2) ^ 2
  have hσ_pos : 0 < σ := sinh_half_sq_pos hH_pos
  have hσ_le : σ ≤ H ^ 2 / 3 := sinh_half_sq_le hH_pos hH_le
  have hu₀_nn : 0 ≤ u₀ := by dsimp [u₀]; linarith [Real.neg_one_le_cos θ₀]
  have hu₀_le : u₀ ≤ 1 := by dsimp [u₀]; linarith [Real.cos_le_one θ₀]
  have hnorm_sum := eval_bernstein_norm_le hcoeff hB_eq θ₀ H s hs
  let term (j : ℕ) : ℝ := coeff j * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j)
  let S_le := (Finset.range (d + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (d : ℝ) * u₀)
  let S_gt := (Finset.range (d + 1)).filter (fun j : ℕ ↦ ¬((j : ℝ) ≤ (d : ℝ) * u₀))
  have hsplit : ∑ j ∈ Finset.range (d + 1), term j =
      ∑ j ∈ S_le, term j + ∑ j ∈ S_gt, term j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1))
      (fun j : ℕ ↦ (j : ℝ) ≤ (d : ℝ) * u₀) term).symm
  change ∑ j ∈ S_gt, term j ≤ ∑ j ∈ S_le, term j at hdom
  change ‖(B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I))‖ ≤
    ∑ j ∈ Finset.range (d + 1), term j at hnorm_sum
  let α := θ₀ + 2 * H
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_nn : 0 ≤ α := hα_pos.le
  have hα_up : α + H ≤ 3 * Real.pi / 4 := by dsimp [α]; linarith [hθ₀.2]
  let b := (1 + Real.cos α) / 2
  let a := (1 + Real.cos (α + H)) / 2
  obtain ⟨ha_nn, hab, hb_le⟩ := cos_half_subinterval_bounds hα_nn hH_pos hα_up
  have hdist_b : ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (b : ℂ)‖ ≤ 336 * (b - a) :=
    norm_cosHalfMap_sub_right_endpoint_le hθ₀.1 (abs_eq_of_eq_or_neg hH_pos hs) hH_pos hH_le
      hα_nn hα_up
      (by rw [show α - θ₀ = 2 * H by dsimp [α]; ring, abs_of_pos (by positivity)]; linarith)
      (by dsimp [α]; linarith [hθ₀.1])
  refine ⟨a, b, ha_nn, hab, hb_le, hdist_b, fun u hu ↦ ?_⟩
  have ha_ge_quarter : 1 / 4 ≤ a := by
    dsimp [a]
    have hcos_ge : -(1 / 2 : ℝ) ≤ Real.cos (α + H) := by
      have h1 : α + H ≤ Real.pi / 2 + 3 * H := by dsimp [α]; linarith [hθ₀.2]
      have h2 : Real.cos (α + H) = -Real.sin (α + H - Real.pi / 2) := by
        conv_lhs =>
          rw [show α + H = (α + H - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
      by_cases hle : α + H ≤ Real.pi / 2
      · have : 0 ≤ Real.cos (α + H) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
        linarith
      · push Not at hle
        have hsin_le : Real.sin (α + H - Real.pi / 2) ≤ α + H - Real.pi / 2 :=
          Real.sin_le (by linarith)
        linarith
    linarith
  have hu_pos : 0 < u := by linarith [hu.1]
  have h1_sub_b : θ₀ ^ 2 / 48 ≤ 1 - b := by
    have h0 := cos_diff_lower_bound (le_refl 0) hα_nn (by linarith)
    rw [Real.cos_zero] at h0
    have h1 : θ₀ ^ 2 ≤ (α + 0) * (α - 0) := by
      rw [add_zero, sub_zero, ← sq]
      exact pow_le_pow_left₀ hθ₀_pos.le (by dsimp [α]; linarith) 2
    have h2 : θ₀ ^ 2 / 48 ≤ (α + 0) * (α - 0) / (3 * Real.pi ^ 2) := by
      have hpi2 : 3 * Real.pi ^ 2 ≤ 48 := by
        have : Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
        linarith
      exact div_le_div₀ (by positivity) h1 (by positivity) hpi2
    dsimp [b] at *; linarith
  have h1_sub_u_ge : θ₀ ^ 2 / 48 ≤ 1 - u := by linarith [hu.2]
  have h1_sub_u_pos : 0 < 1 - u := by
    have : 0 < θ₀ ^ 2 / 48 := by positivity
    linarith
  have h1_sub_le : 1 - u₀ + σ ≤ 1 - u := by
    have hgap := cos_diff_lower_bound hθ₀.1 (by dsimp [α]; linarith : θ₀ ≤ α)
      (by dsimp [α]; linarith)
    have hgap' : H ^ 2 / 3 ≤ u₀ - b := by
      refine le_trans ?_ hgap
      have h1 : 16 * H ^ 2 ≤ (α + θ₀) * (α - θ₀) := by
        rw [show α - θ₀ = 2 * H by dsimp [α]; ring,
          show 16 * H ^ 2 = (8 * H) * (2 * H) by ring]
        exact mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (by positivity)
      have hpi2 : 3 * Real.pi ^ 2 ≤ 48 := by
        have : Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
        linarith
      calc
        H ^ 2 / 3 = 16 * H ^ 2 / 48 := by ring
        _ ≤ (α + θ₀) * (α - θ₀) / (3 * Real.pi ^ 2) :=
          div_le_div₀ ((by positivity : 0 ≤ 16 * H ^ 2).trans h1) h1 (by positivity) hpi2
    linarith [hu.2]
  have hu₀_sub_u_nn : 0 ≤ u₀ - u := by linarith [h1_sub_le]
  have hu₀_sub_u_le : u₀ - u ≤ 15 * θ₀ * H / 8 := by
    have hc := cos_diff_upper_bound θ₀ (α + H)
    have h1 : u₀ - a ≤ |u₀ - a| := le_abs_self _
    have h2 : |α + H + θ₀| ≤ 5 * θ₀ / 2 := by
      rw [abs_of_nonneg (by dsimp [α]; linarith)]
      dsimp [α]; linarith
    have h3 : |α + H - θ₀| ≤ 3 * H := by
      rw [show α + H - θ₀ = 3 * H by dsimp [α]; ring, abs_of_pos (by positivity)]
    have ha_diff : u₀ - a ≤ 15 * θ₀ * H / 8 := calc
      u₀ - a ≤ |α + H + θ₀| * |α + H - θ₀| / 4 := h1.trans hc
      _ ≤ (5 * θ₀ / 2) * (3 * H) / 4 := by gcongr
      _ = 15 * θ₀ * H / 8 := by ring
    linarith [hu.1]
  have h1_sub_u₀_le : 1 - u₀ ≤ θ₀ ^ 2 / 4 := one_sub_cos_half_le θ₀
  have hS_le_bound : ∑ j ∈ S_le, term j ≤ Real.exp (85 * (κ : ℝ)) * B.eval u := by
    have hsub_sum := subset_bernstein_sum_le_eval hcoeff hB_eq (S := S_le)
      (Finset.filter_subset _ _) hu_pos.le h1_sub_u_pos.le
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsub_sum (Real.exp_nonneg _))
    rcases Finset.mem_filter.mp hj with ⟨hj_range, hj_u₀⟩
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_range)
    refine bernstein_term_le_exp_mul (hcoeff j hj_le) hu_pos h1_sub_u_pos
      (by linarith : 0 ≤ u₀ + σ) (by linarith : 0 ≤ 1 - u₀ + σ) ?_
    have hd_sub : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub hj_le
    rw [hd_sub]
    set A₁ := (u₀ + σ - u) / u
    set A₂ := (1 - u₀ + σ - (1 - u)) / (1 - u)
    have hlin : (j : ℝ) * (u₀ + σ - u) / u +
        ((d : ℝ) - (j : ℝ)) * (1 - u₀ + σ - (1 - u)) / (1 - u) =
        (A₁ - A₂) * (j : ℝ) + (d : ℝ) * A₂ := by
      dsimp [A₁, A₂]; ring
    rw [hlin]
    have hmax := affine_le_max_endpoints (A := A₁ - A₂) (B := (d : ℝ) * A₂)
      (Nat.cast_nonneg j) hj_u₀
    have hκ_nn : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    refine hmax.trans (max_le ?_ ?_)
    · have hA₂_np : A₂ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) h1_sub_u_pos.le
      have hd_A₂ : (d : ℝ) * A₂ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hA₂_np
      linarith
    · have hval : (A₁ - A₂) * ((d : ℝ) * u₀) + (d : ℝ) * A₂ =
          (d : ℝ) * ((u₀ - u) ^ 2 / (u * (1 - u)) +
            σ * (u₀ / u + (1 - u₀) / (1 - u))) := by
        dsimp [A₁, A₂]
        field_simp [hu_pos.ne', h1_sub_u_pos.ne']
        ring
      rw [hval]
      have hq1 : (u₀ - u) ^ 2 / (u * (1 - u)) ≤ 675 * H ^ 2 := by
        have hnum : (u₀ - u) ^ 2 ≤ (15 * θ₀ * H / 8) ^ 2 :=
          pow_le_pow_left₀ hu₀_sub_u_nn hu₀_sub_u_le 2
        have hden : θ₀ ^ 2 / 192 ≤ u * (1 - u) := calc
          θ₀ ^ 2 / 192 = (1 / 4) * (θ₀ ^ 2 / 48) := by ring
          _ ≤ u * (1 - u) :=
            mul_le_mul (le_trans ha_ge_quarter hu.1) h1_sub_u_ge (by positivity) hu_pos.le
        have hden_pos : 0 < θ₀ ^ 2 / 192 := by positivity
        calc
          (u₀ - u) ^ 2 / (u * (1 - u)) ≤ (15 * θ₀ * H / 8) ^ 2 / (θ₀ ^ 2 / 192) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
          _ = 675 * H ^ 2 := by
            have hθ_ne : θ₀ ^ 2 ≠ 0 := by positivity
            field_simp [hθ_ne]; ring
      have hq2 : σ * (u₀ / u + (1 - u₀) / (1 - u)) ≤ 6 * H ^ 2 := by
        have hb1 : u₀ / u ≤ 4 := by
          rw [div_le_iff₀ hu_pos]
          linarith [le_trans ha_ge_quarter hu.1]
        have hb2 : (1 - u₀) / (1 - u) ≤ 12 := by
          rw [div_le_iff₀ h1_sub_u_pos]
          linarith [h1_sub_u₀_le, h1_sub_u_ge]
        calc
          σ * (u₀ / u + (1 - u₀) / (1 - u)) ≤ (H ^ 2 / 3) * (4 + 12) :=
            mul_le_mul hσ_le (add_le_add hb1 hb2) (by positivity) (by positivity)
          _ ≤ 6 * H ^ 2 := by linarith [sq_nonneg H]
      calc
        (d : ℝ) * ((u₀ - u) ^ 2 / (u * (1 - u)) + σ * (u₀ / u + (1 - u₀) / (1 - u)))
          ≤ (d : ℝ) * (675 * H ^ 2 + 6 * H ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hq1 hq2) (Nat.cast_nonneg d)
        _ = 681 * ((d : ℝ) * H ^ 2) := by ring
        _ ≤ 681 * ((κ : ℝ) / 16) := mul_le_mul_of_nonneg_left hdH (by norm_num)
        _ ≤ 85 * (κ : ℝ) := by linarith
  linarith

private lemma exists_harnack_interval_dom_gt {d κ : ℕ} {B : ℝ[X]} {coeff : ℕ → ℝ}
    (hcoeff : ∀ j ≤ d, 0 ≤ coeff j)
    (hB_eq : B = ∑ j ∈ Finset.range (d + 1), C (coeff j) * bernsteinPolynomial ℝ d j)
    {H : ℝ} (hH_pos : 0 < H) (hH_le : H ≤ 1 / 16)
    (hdH : (d : ℝ) * H ^ 2 ≤ (κ : ℝ) / 16)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2)) (hlarge : 6 * H < θ₀)
    {s : ℝ} (hs : s = H ∨ s = -H)
    (hdom :
      let u₀ := (1 + Real.cos θ₀) / 2
      let σ := Real.sinh (H / 2) ^ 2
      let term (j : ℕ) : ℝ := coeff j * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j)
      ∑ j ∈ (Finset.range (d + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (d : ℝ) * u₀), term j ≤
        ∑ j ∈ (Finset.range (d + 1)).filter (fun j : ℕ ↦ ¬((j : ℝ) ≤ (d : ℝ) * u₀)), term j) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (b : ℂ)‖ ≤ 336 * (b - a) ∧
      ∀ u ∈ Icc a b,
        ‖(B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I))‖ ≤
          2 * Real.exp (85 * (κ : ℝ)) * B.eval u := by
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hθ₀_pos : 0 < θ₀ := by linarith
  let u₀ := (1 + Real.cos θ₀) / 2
  let σ := Real.sinh (H / 2) ^ 2
  have hσ_pos : 0 < σ := sinh_half_sq_pos hH_pos
  have hσ_le : σ ≤ H ^ 2 / 3 := sinh_half_sq_le hH_pos hH_le
  have hu₀_ge : 1 / 2 ≤ u₀ := by
    dsimp [u₀]
    have hcos_nn : 0 ≤ Real.cos θ₀ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₀.1], hθ₀.2⟩
    linarith
  have hu₀_le : u₀ ≤ 1 := by dsimp [u₀]; linarith [Real.cos_le_one θ₀]
  have hnorm_sum := eval_bernstein_norm_le hcoeff hB_eq θ₀ H s hs
  let term (j : ℕ) : ℝ := coeff j * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j)
  let S_le := (Finset.range (d + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (d : ℝ) * u₀)
  let S_gt := (Finset.range (d + 1)).filter (fun j : ℕ ↦ ¬((j : ℝ) ≤ (d : ℝ) * u₀))
  have hsplit : ∑ j ∈ Finset.range (d + 1), term j =
      ∑ j ∈ S_le, term j + ∑ j ∈ S_gt, term j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1))
      (fun j : ℕ ↦ (j : ℝ) ≤ (d : ℝ) * u₀) term).symm
  change ∑ j ∈ S_le, term j ≤ ∑ j ∈ S_gt, term j at hdom
  change ‖(B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I))‖ ≤
    ∑ j ∈ Finset.range (d + 1), term j at hnorm_sum
  let α := θ₀ - 3 * H
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_nn : 0 ≤ α := hα_pos.le
  have hα_up : α + H ≤ 3 * Real.pi / 4 := by dsimp [α]; linarith [hθ₀.2]
  let b := (1 + Real.cos α) / 2
  let a := (1 + Real.cos (α + H)) / 2
  obtain ⟨ha_nn, hab, hb_le⟩ := cos_half_subinterval_bounds hα_nn hH_pos hα_up
  have hdist_b : ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (b : ℂ)‖ ≤ 336 * (b - a) :=
    norm_cosHalfMap_sub_right_endpoint_le hθ₀.1 (abs_eq_of_eq_or_neg hH_pos hs) hH_pos hH_le
      hα_nn hα_up
      (by rw [show α - θ₀ = -(3 * H) by dsimp [α]; ring, abs_neg,
        abs_of_pos (by positivity)]; linarith)
      (by dsimp [α]; linarith)
  refine ⟨a, b, ha_nn, hab, hb_le, hdist_b, fun u hu ↦ ?_⟩
  have ha_ge_half : 1 / 2 ≤ a := by
    dsimp [a]
    have : 0 ≤ Real.cos (α + H) :=
      Real.cos_nonneg_of_mem_Icc ⟨by dsimp [α]; linarith, by dsimp [α]; linarith [hθ₀.2]⟩
    linarith
  have hu_pos : 0 < u := by linarith [hu.1]
  have h1_sub_b : θ₀ ^ 2 / 192 ≤ 1 - b := by
    have h0 := cos_diff_lower_bound (le_refl 0) hα_nn (by linarith)
    rw [Real.cos_zero] at h0
    have hα_ge : θ₀ / 2 ≤ α := by dsimp [α]; linarith
    have h1 : θ₀ ^ 2 / 4 ≤ (α + 0) * (α - 0) := by
      rw [add_zero, sub_zero, ← sq, show θ₀ ^ 2 / 4 = (θ₀ / 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hα_ge 2
    have h2 : θ₀ ^ 2 / 192 ≤ (α + 0) * (α - 0) / (3 * Real.pi ^ 2) := by
      have hpi2 : 3 * Real.pi ^ 2 ≤ 48 := by
        have : Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
        linarith
      calc
        θ₀ ^ 2 / 192 = (θ₀ ^ 2 / 4) / 48 := by ring
        _ ≤ (α + 0) * (α - 0) / (3 * Real.pi ^ 2) :=
          div_le_div₀ (by positivity) h1 (by positivity) hpi2
    dsimp [b] at *; linarith
  have h1_sub_u_ge : θ₀ ^ 2 / 192 ≤ 1 - u := by linarith [hu.2]
  have h1_sub_u_pos : 0 < 1 - u := by
    have : 0 < θ₀ ^ 2 / 192 := by positivity
    linarith
  have hu_sub_u₀_ge : σ ≤ u - u₀ := by
    have hgap := cos_diff_lower_bound (by dsimp [α]; linarith : 0 ≤ α + H)
      (by dsimp [α]; linarith : α + H ≤ θ₀) (by linarith [hθ₀.2])
    have hgap' : H ^ 2 / 3 ≤ a - u₀ := by
      refine le_trans ?_ hgap
      have h1 : 16 * H ^ 2 ≤ (θ₀ + (α + H)) * (θ₀ - (α + H)) := by
        rw [show θ₀ - (α + H) = 2 * H by dsimp [α]; ring,
          show 16 * H ^ 2 = (8 * H) * (2 * H) by ring]
        exact mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (by positivity)
      have hpi2 : 3 * Real.pi ^ 2 ≤ 48 := by
        have : Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_le 2
        linarith
      calc
        H ^ 2 / 3 = 16 * H ^ 2 / 48 := by ring
        _ ≤ (θ₀ + (α + H)) * (θ₀ - (α + H)) / (3 * Real.pi ^ 2) :=
          div_le_div₀ ((by positivity : 0 ≤ 16 * H ^ 2).trans h1) h1 (by positivity) hpi2
    linarith [hu.1]
  have hu_sub_u₀_nn : 0 ≤ u - u₀ := by linarith
  have hu_sub_u₀_le : u - u₀ ≤ 3 * θ₀ * H / 2 := by
    have hc := cos_diff_upper_bound α θ₀
    have h1 : b - u₀ ≤ |b - u₀| := le_abs_self _
    have h2 : |θ₀ + α| ≤ 2 * θ₀ := by
      rw [abs_of_nonneg (by dsimp [α]; linarith)]
      dsimp [α]; linarith
    have h3 : |θ₀ - α| ≤ 3 * H := by
      rw [show θ₀ - α = 3 * H by dsimp [α]; ring, abs_of_pos (by positivity)]
    have hb_diff : b - u₀ ≤ 3 * θ₀ * H / 2 := calc
      b - u₀ ≤ |θ₀ + α| * |θ₀ - α| / 4 := h1.trans hc
      _ ≤ (2 * θ₀) * (3 * H) / 4 := by gcongr
      _ = 3 * θ₀ * H / 2 := by ring
    linarith [hu.2]
  have h1_sub_u₀_le : 1 - u₀ ≤ θ₀ ^ 2 / 4 := one_sub_cos_half_le θ₀
  have hS_gt_bound : ∑ j ∈ S_gt, term j ≤ Real.exp (85 * (κ : ℝ)) * B.eval u := by
    have hsub_sum := subset_bernstein_sum_le_eval hcoeff hB_eq (S := S_gt)
      (Finset.filter_subset _ _) hu_pos.le h1_sub_u_pos.le
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsub_sum (Real.exp_nonneg _))
    rcases Finset.mem_filter.mp hj with ⟨hj_range, hj_gt⟩
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_range)
    have hj_u₀ : (d : ℝ) * u₀ ≤ (j : ℝ) := le_of_not_ge hj_gt
    refine bernstein_term_le_exp_mul (hcoeff j hj_le) hu_pos h1_sub_u_pos
      (by linarith : 0 ≤ u₀ + σ) (by linarith : 0 ≤ 1 - u₀ + σ) ?_
    have hd_sub : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub hj_le
    rw [hd_sub]
    set A₁ := (u₀ + σ - u) / u
    set A₂ := (1 - u₀ + σ - (1 - u)) / (1 - u)
    have hlin : (j : ℝ) * (u₀ + σ - u) / u +
        ((d : ℝ) - (j : ℝ)) * (1 - u₀ + σ - (1 - u)) / (1 - u) =
        (A₁ - A₂) * (j : ℝ) + (d : ℝ) * A₂ := by
      dsimp [A₁, A₂]; ring
    rw [hlin]
    have hmax := affine_le_max_endpoints (A := A₁ - A₂) (B := (d : ℝ) * A₂)
      hj_u₀ (Nat.cast_le.mpr hj_le)
    have hκ_nn : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    refine hmax.trans (max_le ?_ ?_)
    · have hval : (A₁ - A₂) * ((d : ℝ) * u₀) + (d : ℝ) * A₂ =
          (d : ℝ) * ((u - u₀) ^ 2 / (u * (1 - u)) +
            σ * (u₀ / u + (1 - u₀) / (1 - u))) := by
        dsimp [A₁, A₂]
        field_simp [hu_pos.ne', h1_sub_u_pos.ne']
        ring
      rw [hval]
      have hq1 : (u - u₀) ^ 2 / (u * (1 - u)) ≤ 864 * H ^ 2 := by
        have hnum : (u - u₀) ^ 2 ≤ (3 * θ₀ * H / 2) ^ 2 :=
          pow_le_pow_left₀ hu_sub_u₀_nn hu_sub_u₀_le 2
        have hden : θ₀ ^ 2 / 384 ≤ u * (1 - u) := calc
          θ₀ ^ 2 / 384 = (1 / 2) * (θ₀ ^ 2 / 192) := by ring
          _ ≤ u * (1 - u) :=
            mul_le_mul (le_trans ha_ge_half hu.1) h1_sub_u_ge (by positivity) hu_pos.le
        have hden_pos : 0 < θ₀ ^ 2 / 384 := by positivity
        calc
          (u - u₀) ^ 2 / (u * (1 - u)) ≤ (3 * θ₀ * H / 2) ^ 2 / (θ₀ ^ 2 / 384) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
          _ = 864 * H ^ 2 := by
            have hθ_ne : θ₀ ^ 2 ≠ 0 := by positivity
            field_simp [hθ_ne]; ring
      have hq2 : σ * (u₀ / u + (1 - u₀) / (1 - u)) ≤ 17 * H ^ 2 := by
        have hb1 : u₀ / u ≤ 2 := by
          rw [div_le_iff₀ hu_pos]
          linarith [le_trans ha_ge_half hu.1]
        have hb2 : (1 - u₀) / (1 - u) ≤ 48 := by
          rw [div_le_iff₀ h1_sub_u_pos]
          linarith [h1_sub_u₀_le, h1_sub_u_ge]
        calc
          σ * (u₀ / u + (1 - u₀) / (1 - u)) ≤ (H ^ 2 / 3) * (2 + 48) :=
            mul_le_mul hσ_le (add_le_add hb1 hb2) (by positivity) (by positivity)
          _ ≤ 17 * H ^ 2 := by linarith [sq_nonneg H]
      calc
        (d : ℝ) * ((u - u₀) ^ 2 / (u * (1 - u)) + σ * (u₀ / u + (1 - u₀) / (1 - u)))
          ≤ (d : ℝ) * (864 * H ^ 2 + 17 * H ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hq1 hq2) (Nat.cast_nonneg d)
        _ = 881 * ((d : ℝ) * H ^ 2) := by ring
        _ ≤ 881 * ((κ : ℝ) / 16) := mul_le_mul_of_nonneg_left hdH (by norm_num)
        _ ≤ 85 * (κ : ℝ) := by linarith
    · have hval : (A₁ - A₂) * (d : ℝ) + (d : ℝ) * A₂ = (d : ℝ) * A₁ := by ring
      rw [hval]
      have hA₁_np : A₁ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hu_pos.le
      have hd_A₁ : (d : ℝ) * A₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hA₁_np
      linarith
  linarith

/-- One-sided Harnack subinterval comparison for polynomials with nonnegative Bernstein
coefficients: if `HasNonnegBernstein d B`, $0 < H \le 1 / 16$, $d H^2 \le \kappa / 16$,
$\theta_0 \in [0, \pi / 2]$, and $s \in \{H, -H\}$, then there exists a subinterval
$[a, b] \subseteq [0, 1]$ with $|z - b| \le 336 (b - a)$ ($z = (1 + \cos(\theta_0 + i s)) / 2$)
such that $\|B(z)\| \le 2 e^{85\kappa} B(u)$ for every $u \in [a, b]$. -/
theorem exists_harnack_interval {d κ : ℕ} {B : ℝ[X]}
    (hbern : HasNonnegBernstein d B) {H : ℝ} (hH_pos : 0 < H) (hH_le : H ≤ 1 / 16)
    (hdH : (d : ℝ) * H ^ 2 ≤ (κ : ℝ) / 16)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (Real.pi / 2)) {s : ℝ} (hs : s = H ∨ s = -H) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ‖cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I) - (b : ℂ)‖ ≤ 336 * (b - a) ∧
      ∀ u ∈ Icc a b,
        ‖(B.map (algebraMap ℝ ℂ)).eval (cosHalfMap ((θ₀ : ℂ) + (s : ℂ) * I))‖ ≤
          2 * Real.exp (85 * (κ : ℝ)) * B.eval u := by
  rcases hbern with ⟨coeff, hcoeff, hB_eq⟩
  by_cases hsmall : θ₀ ≤ 6 * H
  · exact exists_harnack_interval_small hcoeff hB_eq hH_pos hH_le hdH hθ₀.1 hsmall hs
  · push Not at hsmall
    let u₀ := (1 + Real.cos θ₀) / 2
    let σ := Real.sinh (H / 2) ^ 2
    let term (j : ℕ) : ℝ := coeff j * (d.choose j : ℝ) * (u₀ + σ) ^ j * (1 - u₀ + σ) ^ (d - j)
    let S_le := (Finset.range (d + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (d : ℝ) * u₀)
    let S_gt := (Finset.range (d + 1)).filter (fun j : ℕ ↦ ¬((j : ℝ) ≤ (d : ℝ) * u₀))
    rcases le_total (∑ j ∈ S_gt, term j) (∑ j ∈ S_le, term j) with hdom | hdom
    · exact exists_harnack_interval_dom_le hcoeff hB_eq hH_pos hH_le hdH hθ₀ hsmall hs hdom
    · exact exists_harnack_interval_dom_gt hcoeff hB_eq hH_pos hH_le hdH hθ₀ hsmall hs hdom

end Papers.arxiv_1809_07733
