module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minglong Qi, Shenwu Xiong, "On a Theorem of
   Kyureghyan and Pott", arXiv:1810.02599, https://arxiv.org/abs/1810.02599. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic Properties for arXiv:1810.02599

This module formalizes all Section 1 definitions from Minglong Qi and Shenwu Xiong,
*On a Theorem of Kyureghyan and Pott* (`arXiv:1810.02599`), together with foundational algebraic
lemmas over `𝔽₂[X]` and finite fields `𝔽_q`:

* Binary polynomial utilities over `𝔽₂[X]`, including characteristic-2 identities
  `zmod2_poly_add_self` and `zmod2_X_pow_two_pow_mul_add_one`.
* Periodic generating polynomials `periodPoly`, linear feedback polynomials `IsFeedbackPoly` and
  `linearFeedbackPoly`, and `linearComplexity`, proving Eq. (1) and Eq. (2) (`main.tex:210-230`).
* Cyclotomic classes `cyclotomicClass` $C_i^d$ and cyclotomic numbers `cyclotomicNumber` $(l, m)_d$
  (`main.tex:232-244`).
* Proper representations `IsProperRep` $q = x^2 + 4y^2$ with $\gcd(x, q) = 1$, $x \equiv 1 \pmod 4$
  (`main.tex:246-247`).
* Jacobsthal sums `jacobsthalI` $I_n(a)$ and `jacobsthalH` $H_n(a)$ (`main.tex:258-264`).
* The Sidel'nikov–Lempel–Cohn–Eastman (SLCE) sequence `slceSeq`, polynomial `slcePoly`,
  GCD `slceGcd`, linear feedback polynomial `slceFeedbackPoly`, and linear complexity
  `slceLinearComplexity` (`main.tex:266-286`).
-/

public section

namespace Papers.arxiv_1810_02599

open Finset Polynomial

/-! ### 1. Binary polynomial utilities over `ZMod 2` -/

section BinaryPoly

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- In `(ZMod 2)[X]`, the only unit is `1`. -/
theorem zmod2_poly_isUnit_iff (p : (ZMod 2)[X]) : IsUnit p ↔ p = 1 := by
  constructor
  · intro hp
    rw [Polynomial.isUnit_iff] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    have hr1 : r = 1 := by
      have hne : r ≠ 0 := hr.ne_zero
      fin_cases r
      · exact absurd rfl hne
      · rfl
    rw [hr1, map_one]
  · rintro rfl
    exact isUnit_one

/-- In `(ZMod 2)[X]`, associated polynomials are equal. -/
theorem zmod2_poly_associated_iff (p q : (ZMod 2)[X]) : Associated p q ↔ p = q := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : (ZMod 2)[X]) = 1 := (zmod2_poly_isUnit_iff u).mp u.isUnit
    rw [hu, mul_one]
  · rintro rfl
    exact Associated.refl p

/-- Mutual divisibility in `(ZMod 2)[X]` implies equality. -/
theorem zmod2_poly_eq_of_dvd_dvd {p q : (ZMod 2)[X]} (h1 : p ∣ q) (h2 : q ∣ p) : p = q :=
  (zmod2_poly_associated_iff p q).mp (associated_of_dvd_dvd h1 h2)

/-- Every nonzero polynomial in `(ZMod 2)[X]` is monic. -/
theorem zmod2_poly_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  change p.leadingCoeff = 1
  generalize p.leadingCoeff = c at hlc ⊢
  fin_cases c
  · exact absurd rfl hlc
  · rfl

/-- Over `ZMod 2`, `p - q = p + q`. -/
theorem zmod2_poly_sub_eq_add (p q : (ZMod 2)[X]) : p - q = p + q := by
  ext n
  simp only [coeff_sub, coeff_add]
  generalize p.coeff n = a
  generalize q.coeff n = b
  fin_cases a <;> fin_cases b <;> decide

/-- Over `ZMod 2`, `p + p = 0`. -/
theorem zmod2_poly_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  rw [← zmod2_poly_sub_eq_add, sub_self]

/-- Over `ZMod 2`, `(p + q) ^ (2 ^ k) = p ^ (2 ^ k) + q ^ (2 ^ k)`. -/
theorem zmod2_poly_add_pow_two_pow (p q : (ZMod 2)[X]) (k : ℕ) :
    (p + q) ^ (2 ^ k) = p ^ (2 ^ k) + q ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
    have h2 : ∀ a b : (ZMod 2)[X], (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
        _ = a ^ 2 + b ^ 2 := by rw [zmod2_poly_add_self, add_zero]
    exact h2 _ _

/-- Over `ZMod 2`, `X ^ (2 ^ k * d) + 1 = (X ^ d + 1) ^ (2 ^ k)`. -/
theorem zmod2_X_pow_two_pow_mul_add_one (k d : ℕ) :
    (X : (ZMod 2)[X]) ^ (2 ^ k * d) + 1 = (X ^ d + 1) ^ (2 ^ k) := by
  rw [zmod2_poly_add_pow_two_pow, one_pow, ← pow_mul, mul_comm]

/-- For any `n`, `(X ^ n + 1 : (ZMod 2)[X]).natDegree = n`. -/
theorem natDegree_X_pow_add_one_zmod2 (n : ℕ) :
    (X ^ n + 1 : (ZMod 2)[X]).natDegree = n := by
  have h1 : (X ^ n + 1 : (ZMod 2)[X]) = X ^ n - C (1 : ZMod 2) := by
    rw [map_one, zmod2_poly_sub_eq_add]
  rw [h1]
  exact natDegree_X_pow_sub_C (n := n) (a := (1 : ZMod 2))

/-- For positive `n`, `(X ^ n + 1 : (ZMod 2)[X]) ≠ 0`. -/
theorem X_pow_add_one_ne_zero_zmod2 {n : ℕ} (hn : 0 < n) :
    (X ^ n + 1 : (ZMod 2)[X]) ≠ 0 := by
  intro h
  have hdeg := natDegree_X_pow_add_one_zmod2 n
  rw [h, natDegree_zero] at hdeg
  omega

/-- The geometric polynomial $g_d(x) = \sum_{j=0}^{d-1} x^j \in \mathbb{F}_2[x]$. -/
noncomputable def geomPoly (d : ℕ) : (ZMod 2)[X] :=
  ∑ j ∈ Finset.range d, X ^ j

/-- Sum formula for `geomPoly d`. -/
theorem geomPoly_eq_sum (d : ℕ) : geomPoly d = ∑ j ∈ Finset.range d, (X : (ZMod 2)[X]) ^ j := by
  rfl

/-- `(X + 1) * geomPoly d = X ^ d + 1` in `(ZMod 2)[X]`. -/
theorem X_add_one_mul_geomPoly (d : ℕ) :
    (X + 1 : (ZMod 2)[X]) * geomPoly d = X ^ d + 1 := by
  rw [geomPoly, ← zmod2_poly_sub_eq_add X 1, ← zmod2_poly_sub_eq_add (X ^ d) 1, mul_comm]
  exact geom_sum_mul X d

/-- Evaluation of `geomPoly d` at `1` equals `(d : ZMod 2)`. -/
theorem eval_one_geomPoly (d : ℕ) : (geomPoly d).eval 1 = (d : ZMod 2) := by
  simp [geomPoly]

/-- For odd `d`, `geomPoly d` evaluates to `1` at `1`. -/
theorem eval_one_geomPoly_of_odd {d : ℕ} (hd : Odd d) : (geomPoly d).eval 1 = 1 := by
  rw [eval_one_geomPoly]
  obtain ⟨m, rfl⟩ := hd
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

/-- For positive `d`, `geomPoly d` has degree `d - 1`. -/
theorem natDegree_geomPoly {d : ℕ} (hd : 0 < d) : (geomPoly d).natDegree = d - 1 := by
  have hfac := X_add_one_mul_geomPoly d
  have hX1 : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
    simpa [pow_one] using X_pow_add_one_ne_zero_zmod2 (n := 1) (by omega)
  have hXd1 : (X ^ d + 1 : (ZMod 2)[X]) ≠ 0 := X_pow_add_one_ne_zero_zmod2 hd
  have hgne : geomPoly d ≠ 0 := fun h ↦ hXd1 (by rw [← hfac, h, mul_zero])
  have hdegX1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
    simp
  have hdegXd1 : (X ^ d + 1 : (ZMod 2)[X]).natDegree = d := natDegree_X_pow_add_one_zmod2 d
  have hmul := congrArg natDegree hfac
  rw [natDegree_mul hX1 hgne, hdegX1, hdegXd1] at hmul
  omega

/-- `X + 1` is irreducible in `(ZMod 2)[X]`. -/
theorem irreducible_X_add_one_zmod2 : Irreducible (X + 1 : (ZMod 2)[X]) := by
  rw [← zmod2_poly_sub_eq_add, ← map_one C]
  exact irreducible_X_sub_C (1 : ZMod 2)

/-- For odd `d`, `X + 1` and `geomPoly d` are coprime in `(ZMod 2)[X]`. -/
theorem isCoprime_X_add_one_geomPoly_of_odd {d : ℕ} (hd : Odd d) :
    IsCoprime (X + 1 : (ZMod 2)[X]) (geomPoly d) := by
  rw [irreducible_X_add_one_zmod2.coprime_iff_not_dvd]
  intro hdvd
  rw [← zmod2_poly_sub_eq_add, ← map_one C, dvd_iff_isRoot, IsRoot.def,
    eval_one_geomPoly_of_odd hd] at hdvd
  exact one_ne_zero hdvd

/-- `X ^ 2 + X + 1` is irreducible in `(ZMod 2)[X]`. -/
theorem irreducible_X_sq_add_X_add_one_zmod2 : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hp_eq : (X ^ 2 + X + 1 : (ZMod 2)[X]) = geomPoly 3 := by
    simp [geomPoly, Finset.sum_range_succ]
    ring
  have hpdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [hp_eq, natDegree_geomPoly (by omega)]
  have hpne : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hpdeg; omega
  refine ⟨?_, ?_⟩
  · intro hu
    rw [zmod2_poly_isUnit_iff] at hu
    rw [hu, natDegree_one] at hpdeg
    omega
  · intro a b hab
    have hane : a ≠ 0 := fun h ↦ hpne (by rw [hab, h, zero_mul])
    have hbne : b ≠ 0 := fun h ↦ hpne (by rw [hab, h, mul_zero])
    have hdeg := congrArg natDegree hab
    rw [hpdeg, natDegree_mul hane hbne] at hdeg
    by_cases ha0 : a.natDegree = 0
    · left
      have haC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero ha0
      have hc0 : a.coeff 0 ≠ 0 := fun h ↦ hane (by rw [haC, h, map_zero])
      have hc1 : a.coeff 0 = 1 := by
        generalize a.coeff 0 = c at hc0 ⊢
        fin_cases c
        · exact absurd rfl hc0
        · rfl
      rw [haC, hc1, map_one]
      exact isUnit_one
    · by_cases hb0 : b.natDegree = 0
      · right
        have hbC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hb0
        have hc0 : b.coeff 0 ≠ 0 := fun h ↦ hbne (by rw [hbC, h, map_zero])
        have hc1 : b.coeff 0 = 1 := by
          generalize b.coeff 0 = c at hc0 ⊢
          fin_cases c
          · exact absurd rfl hc0
          · rfl
        rw [hbC, hc1, map_one]
        exact isUnit_one
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have ha_monic : a.Monic := zmod2_poly_monic_of_ne_zero hane
        set c0 := a.coeff 0
        have ha_form : a = X + C c0 := by
          ext n
          rcases n with _ | _ | n
          · simp [c0]
          · have hlc : a.coeff 1 = 1 := by
              rw [← ha1]
              exact ha_monic.coeff_natDegree
            simp [hlc]
          · have hgt : a.natDegree < n + 2 := by omega
            simp [coeff_eq_zero_of_natDegree_lt hgt, coeff_X]
        have hroot : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval c0 = 0 := by
          have hev := congrArg (eval c0) hab
          rw [eval_mul, ha_form] at hev
          have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
          have haz : (X + C c0).eval c0 = 0 := by
            simp only [eval_add, eval_X, eval_C]
            exact hadd c0
          rw [haz, zero_mul] at hev
          exact hev
        have hnr : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
        simp only [eval_add, eval_pow, eval_X, eval_one] at hroot
        exact hnr c0 hroot

/-- `X ^ d + 1` divides `X ^ (d * f) + 1` in `(ZMod 2)[X]`. -/
theorem X_pow_add_one_dvd_X_pow_mul_add_one (d f : ℕ) :
    (X ^ d + 1 : (ZMod 2)[X]) ∣ X ^ (d * f) + 1 := by
  rw [← zmod2_poly_sub_eq_add (X ^ d) 1, ← zmod2_poly_sub_eq_add (X ^ (d * f)) 1, pow_mul]
  simpa [one_pow] using sub_dvd_pow_sub_pow (X ^ d : (ZMod 2)[X]) 1 f

/-- `EuclideanDomain.gcd` in `(ZMod 2)[X]` equals any common divisor divisible by all common
divisors. -/
theorem zmod2_gcd_eq_of_dvd {a b g : (ZMod 2)[X]} (hga : g ∣ a) (hgb : g ∣ b)
    (hmax : ∀ d, d ∣ a → d ∣ b → d ∣ g) : EuclideanDomain.gcd a b = g :=
  zmod2_poly_eq_of_dvd_dvd
    (hmax _ (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b))
    (EuclideanDomain.dvd_gcd hga hgb)

/-- In `(ZMod 2)[X]`, `EuclideanDomain.gcd a b` is commutative. -/
theorem zmod2_gcd_comm (a b : (ZMod 2)[X]) :
    EuclideanDomain.gcd a b = EuclideanDomain.gcd b a :=
  zmod2_poly_eq_of_dvd_dvd
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right a b) (EuclideanDomain.gcd_dvd_left a b))
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right b a) (EuclideanDomain.gcd_dvd_left b a))

end BinaryPoly

/-! ### 2. Periodic sequences, linear complexity, and linear feedback polynomials -/

section PeriodicLFSR

/-- The generating polynomial $S_N(x) = \sum_{i=0}^{N-1} s_i x^i \in F[x]$ of an $N$-periodic
sequence (`main.tex:212-214`). -/
noncomputable def periodPoly {F : Type*} [Semiring F] (s : ℕ → F) (N : ℕ) : F[X] :=
  ∑ i ∈ Finset.range N, C (s i) * X ^ i

/-- Coefficient formula for `periodPoly`. -/
theorem coeff_periodPoly {F : Type*} [Semiring F] (s : ℕ → F) (N n : ℕ) :
    (periodPoly s N).coeff n = if n < N then s n else 0 := by
  rw [periodPoly, coeff_finset_sum]
  by_cases hn : n < N
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp
    · intro i _ hne
      simp [coeff_C_mul, coeff_X_pow, hne.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hn) hmem
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : n ≠ i := fun h ↦ hn (h ▸ Finset.mem_range.mp hi)
    simp [coeff_C_mul, coeff_X_pow, hne]

/-- Degree bound for `periodPoly`: either `periodPoly s N = 0` or `(periodPoly s N).natDegree < N`.
-/
theorem periodPoly_eq_zero_or_natDegree_lt {F : Type*} [Semiring F] (s : ℕ → F) (N : ℕ) :
    periodPoly s N = 0 ∨ (periodPoly s N).natDegree < N := by
  by_cases h0 : periodPoly s N = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    by_contra hge
    push Not at hge
    have hlc : (periodPoly s N).coeff (periodPoly s N).natDegree = 0 := by
      rw [coeff_periodPoly, ite_eq_right (by omega)]
    exact leadingCoeff_ne_zero.mpr h0 hlc

/-- A polynomial $c(x) = \sum_{j=0}^L c_j x^j \in F[x]$ is a linear feedback polynomial generating
the sequence `s : ℕ → F` (`main.tex:215-222`) if $c_0 = 1$ and
$\sum_{j=0}^{L} c_j s_{i-j} = 0$ for all $i \ge L$. -/
def IsFeedbackPoly {F : Type*} [CommRing F] (c : F[X]) (s : ℕ → F) : Prop :=
  c.coeff 0 = 1 ∧
    ∀ i, c.natDegree ≤ i → ∑ j ∈ Finset.range (c.natDegree + 1), c.coeff j * s (i - j) = 0

/-- The linear complexity of a sequence `s : ℕ → F` is the minimum degree of a linear feedback
polynomial generating `s` (`main.tex:215-218`). -/
noncomputable def linearComplexity {F : Type*} [CommRing F] (s : ℕ → F) : ℕ :=
  sInf {L : ℕ | ∃ c : F[X], c.natDegree = L ∧ IsFeedbackPoly c s}

/-- The canonical linear feedback polynomial
$c(x) = (x^N - 1) / \gcd(S_N(x), x^N - 1)$ of an $N$-periodic sequence (`main.tex:224-226`). -/
noncomputable def linearFeedbackPoly {F : Type*} [Field F] [DecidableEq F]
    (s : ℕ → F) (N : ℕ) : F[X] :=
  (X ^ N - 1) / EuclideanDomain.gcd (periodPoly s N) (X ^ N - 1)

private lemma periodic_powerSeries_mul (s : ℕ → ZMod 2) {N : ℕ}
    (hs : Function.Periodic s N) :
    ((1 + PowerSeries.X ^ N : PowerSeries (ZMod 2)) * PowerSeries.mk s) =
      (periodPoly s N : PowerSeries (ZMod 2)) := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_periodPoly,
    PowerSeries.coeff_X_pow_mul']
  by_cases hn : n < N
  · rw [ite_eq_left hn, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right hn, ite_eq_left (by omega), PowerSeries.coeff_mk]
    have hper : s n = s (n - N) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : N ≤ n)]
      exact hs (n - N)
    rw [hper]
    generalize s (n - N) = a
    fin_cases a <;> decide

private lemma powerSeries_one_add_X_pow_mul_cancel {N : ℕ} (hN : 0 < N)
    {A B : PowerSeries (ZMod 2)}
    (h : (1 + PowerSeries.X ^ N) * A = (1 + PowerSeries.X ^ N) * B) : A = B := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn := congrArg (PowerSeries.coeff n) h
    rw [add_mul, one_mul, add_mul, one_mul, map_add, map_add,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at hn
    by_cases hle : N ≤ n
    · rw [ite_eq_left hle, ite_eq_left hle, ih (n - N) (by omega)] at hn
      exact add_right_cancel hn
    · rw [ite_eq_right hle, ite_eq_right hle, add_zero, add_zero] at hn
      exact hn

private lemma coeff_poly_mul_powerSeries (c : (ZMod 2)[X]) (s : ℕ → ZMod 2) (i : ℕ)
    (hi : c.natDegree ≤ i) :
    PowerSeries.coeff i ((c : PowerSeries (ZMod 2)) * PowerSeries.mk s) =
      ∑ j ∈ Finset.range (c.natDegree + 1), c.coeff j * s (i - j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro j hj hnot
  rw [Finset.mem_range] at hj hnot
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- Characterization of binary linear feedback polynomials of an $N$-periodic sequence
(`main.tex:223-226`): $c \in \mathbb{F}_2[x]$ generates $s$ iff $c(0) = 1$ and
$(x^N + 1) \mid c(x) S_N(x)$. -/
theorem isFeedbackPoly_iff_dvd_zmod2 {s : ℕ → ZMod 2} {N : ℕ} (hN : 0 < N)
    (hs : Function.Periodic s N) (c : (ZMod 2)[X]) :
    IsFeedbackPoly c s ↔ c.coeff 0 = 1 ∧ (X ^ N + 1 : (ZMod 2)[X]) ∣ c * periodPoly s N := by
  have h1X : ((X ^ N + 1 : (ZMod 2)[X]) : PowerSeries (ZMod 2)) =
      1 + PowerSeries.X ^ N := by
    rw [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one, add_comm]
  constructor
  · rintro ⟨hc0, hrec⟩
    refine ⟨hc0, ?_⟩
    let P : (ZMod 2)[X] :=
      ∑ i ∈ Finset.range c.natDegree,
        C (PowerSeries.coeff i ((c : PowerSeries (ZMod 2)) * PowerSeries.mk s)) * X ^ i
    have hPF : (c : PowerSeries (ZMod 2)) * PowerSeries.mk s = (P : PowerSeries (ZMod 2)) := by
      ext i
      rw [Polynomial.coeff_coe]
      by_cases hi : i < c.natDegree
      · rw [coeff_finset_sum, Finset.sum_eq_single i]
        · simp
        · intro k _ hne; simp [coeff_C_mul, coeff_X_pow, hne.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr hi) hmem
      · rw [coeff_poly_mul_powerSeries c s i (by omega), hrec i (by omega), coeff_finset_sum]
        symm
        apply Finset.sum_eq_zero
        intro k hk
        have hne : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_range.mp hk)
        simp [coeff_C_mul, coeff_X_pow, hne]
    have hmul : ((c * periodPoly s N : (ZMod 2)[X]) : PowerSeries (ZMod 2)) =
        (((X ^ N + 1) * P : (ZMod 2)[X]) : PowerSeries (ZMod 2)) := by
      rw [Polynomial.coe_mul, ← periodic_powerSeries_mul s hs,
        ← mul_assoc, mul_comm (c : PowerSeries (ZMod 2)), mul_assoc, hPF,
        Polynomial.coe_mul, h1X]
    have hpoly : c * periodPoly s N = (X ^ N + 1) * P := by
      ext n
      have := congrArg (PowerSeries.coeff n) hmul
      simpa only [Polynomial.coeff_coe] using this
    exact ⟨P, hpoly⟩
  · rintro ⟨hc0, P, hpoly⟩
    refine ⟨hc0, ?_⟩
    have hcne : c ≠ 0 := fun h ↦ by simp [h] at hc0
    have hmul : (1 + PowerSeries.X ^ N : PowerSeries (ZMod 2)) *
        ((c : PowerSeries (ZMod 2)) * PowerSeries.mk s) =
        (1 + PowerSeries.X ^ N : PowerSeries (ZMod 2)) * (P : PowerSeries (ZMod 2)) := by
      calc (1 + PowerSeries.X ^ N) * ((c : PowerSeries (ZMod 2)) * PowerSeries.mk s)
          = (c : PowerSeries (ZMod 2)) * ((1 + PowerSeries.X ^ N) * PowerSeries.mk s) := by ring
        _ = (c : PowerSeries (ZMod 2)) * (periodPoly s N : PowerSeries (ZMod 2)) := by
            rw [periodic_powerSeries_mul s hs]
        _ = ((c * periodPoly s N : (ZMod 2)[X]) : PowerSeries (ZMod 2)) :=
            (Polynomial.coe_mul c (periodPoly s N)).symm
        _ = (((X ^ N + 1) * P : (ZMod 2)[X]) : PowerSeries (ZMod 2)) := by rw [hpoly]
        _ = (1 + PowerSeries.X ^ N) * (P : PowerSeries (ZMod 2)) := by
            rw [Polynomial.coe_mul, h1X]
    have hPF : (c : PowerSeries (ZMod 2)) * PowerSeries.mk s = (P : PowerSeries (ZMod 2)) :=
      powerSeries_one_add_X_pow_mul_cancel hN hmul
    have hPdeg : P = 0 ∨ P.natDegree < c.natDegree := by
      by_cases hP0 : P = 0
      · exact Or.inl hP0
      · right
        have hXN1 : (X ^ N + 1 : (ZMod 2)[X]) ≠ 0 := X_pow_add_one_ne_zero_zmod2 hN
        have hS0 : periodPoly s N ≠ 0 := by
          intro hS
          rw [hS, mul_zero] at hpoly
          exact hP0 ((mul_eq_zero.mp hpoly.symm).resolve_left hXN1)
        have hSlt : (periodPoly s N).natDegree < N :=
          (periodPoly_eq_zero_or_natDegree_lt s N).resolve_left hS0
        have hXN1deg : (X ^ N + 1 : (ZMod 2)[X]).natDegree = N :=
          natDegree_X_pow_add_one_zmod2 N
        have hdeg := congrArg natDegree hpoly
        rw [natDegree_mul hcne hS0, natDegree_mul hXN1 hP0, hXN1deg] at hdeg
        omega
    intro i hi
    rw [← coeff_poly_mul_powerSeries c s i hi, hPF, Polynomial.coeff_coe]
    rcases hPdeg with rfl | hlt
    · simp
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Divisibility characterization of `IsFeedbackPoly` via `linearFeedbackPoly` over `ZMod 2`. -/
theorem isFeedbackPoly_iff_linearFeedbackPoly_dvd {s : ℕ → ZMod 2} {N : ℕ} (hN : 0 < N)
    (hs : Function.Periodic s N) (c : (ZMod 2)[X]) :
    IsFeedbackPoly c s ↔ c.coeff 0 = 1 ∧ linearFeedbackPoly s N ∣ c := by
  rw [isFeedbackPoly_iff_dvd_zmod2 hN hs]
  refine and_congr_right fun _ ↦ ?_
  set g := EuclideanDomain.gcd (periodPoly s N) (X ^ N - 1 : (ZMod 2)[X])
  have hXN : (X ^ N - 1 : (ZMod 2)[X]) = X ^ N + 1 := zmod2_poly_sub_eq_add _ _
  have hXNne : (X ^ N + 1 : (ZMod 2)[X]) ≠ 0 := X_pow_add_one_ne_zero_zmod2 hN
  have hgdvd : g ∣ X ^ N + 1 := hXN ▸ EuclideanDomain.gcd_dvd_right _ _
  have hgne : g ≠ 0 := fun h ↦ hXNne (zero_dvd_iff.mp (h ▸ hgdvd))
  have hfg : linearFeedbackPoly s N * g = X ^ N + 1 := by
    rw [linearFeedbackPoly, mul_comm, EuclideanDomain.mul_div_cancel' hgne
      (EuclideanDomain.gcd_dvd_right _ _), hXN]
  obtain ⟨S', hS'⟩ := EuclideanDomain.gcd_dvd_left (periodPoly s N) (X ^ N - 1 : (ZMod 2)[X])
  have hcop : IsCoprime (linearFeedbackPoly s N) S' := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (periodPoly s N) (X ^ N - 1 : (ZMod 2)[X])
    set a := EuclideanDomain.gcdA (periodPoly s N) (X ^ N - 1 : (ZMod 2)[X])
    set b := EuclideanDomain.gcdB (periodPoly s N) (X ^ N - 1 : (ZMod 2)[X])
    refine ⟨b, a, ?_⟩
    have hmul : g * (b * linearFeedbackPoly s N + a * S') = g * 1 := by
      calc g * (b * linearFeedbackPoly s N + a * S')
          = (g * S') * a + (linearFeedbackPoly s N * g) * b := by ring
        _ = periodPoly s N * a + (X ^ N - 1) * b := by rw [← hS', hfg, ← hXN]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hgne hmul
  constructor
  · rintro ⟨q, hq⟩
    have h1 : linearFeedbackPoly s N * (g * q) = g * (c * S') := by
      calc linearFeedbackPoly s N * (g * q)
          = (linearFeedbackPoly s N * g) * q := by ring
        _ = (X ^ N + 1) * q := by rw [hfg]
        _ = c * periodPoly s N := hq.symm
        _ = c * (g * S') := by rw [hS']
        _ = g * (c * S') := by ring
    have h2 : linearFeedbackPoly s N * q = c * S' := by
      apply mul_left_cancel₀ hgne
      calc g * (linearFeedbackPoly s N * q) = linearFeedbackPoly s N * (g * q) := by ring
        _ = g * (c * S') := h1
    exact hcop.dvd_of_dvd_mul_right ⟨q, h2.symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q * S', ?_⟩
    calc linearFeedbackPoly s N * q * periodPoly s N
        = linearFeedbackPoly s N * q * (g * S') := by rw [hS']
      _ = (linearFeedbackPoly s N * g) * (q * S') := by ring
      _ = (X ^ N + 1) * (q * S') := by rw [hfg]

private lemma linearFeedbackPoly_mul_gcd_zmod2 {s : ℕ → ZMod 2} {N : ℕ} (hN : 0 < N) :
    linearFeedbackPoly s N * EuclideanDomain.gcd (X ^ N + 1 : (ZMod 2)[X]) (periodPoly s N) =
      X ^ N + 1 ∧
    EuclideanDomain.gcd (X ^ N + 1 : (ZMod 2)[X]) (periodPoly s N) ≠ 0 ∧
    linearFeedbackPoly s N ≠ 0 := by
  have hXN : (X ^ N - 1 : (ZMod 2)[X]) = X ^ N + 1 := zmod2_poly_sub_eq_add _ _
  have hXNne : (X ^ N + 1 : (ZMod 2)[X]) ≠ 0 := X_pow_add_one_ne_zero_zmod2 hN
  set g := EuclideanDomain.gcd (periodPoly s N) (X ^ N - 1 : (ZMod 2)[X])
  have hgne : g ≠ 0 :=
    fun h ↦ hXNne (zero_dvd_iff.mp (h ▸ (hXN ▸ EuclideanDomain.gcd_dvd_right _ _)))
  have hfg : linearFeedbackPoly s N * g = X ^ N + 1 := by
    rw [linearFeedbackPoly, mul_comm, EuclideanDomain.mul_div_cancel' hgne
      (EuclideanDomain.gcd_dvd_right _ _), hXN]
  have hcomm : g = EuclideanDomain.gcd (X ^ N + 1 : (ZMod 2)[X]) (periodPoly s N) := by
    rw [← hXN]
    exact zmod2_gcd_comm _ _
  have hfne : linearFeedbackPoly s N ≠ 0 := fun h ↦ hXNne (by rw [← hfg, h, zero_mul])
  rw [← hcomm]
  exact ⟨hfg, hgne, hfne⟩

/-- Eq. (1) (`main.tex:224-226`): `linearFeedbackPoly s N` generates `s` over `ZMod 2`. -/
theorem isFeedbackPoly_linearFeedbackPoly {s : ℕ → ZMod 2} {N : ℕ} (hN : 0 < N)
    (hs : Function.Periodic s N) : IsFeedbackPoly (linearFeedbackPoly s N) s := by
  rw [isFeedbackPoly_iff_linearFeedbackPoly_dvd hN hs]
  refine ⟨?_, dvd_rfl⟩
  obtain ⟨hfg, _, _⟩ := linearFeedbackPoly_mul_gcd_zmod2 (s := s) hN
  have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hfg
  simp only [mul_coeff_zero, coeff_add, coeff_X_pow, hN.ne'.symm, ↓reduceIte, coeff_one,
    zero_add] at h0
  have hmul1 : ∀ a b : ZMod 2, a * b = 1 → a = 1 := by decide
  exact hmul1 _ _ h0

/-- Eq. (2) (`main.tex:228-230`): for an $N$-periodic binary sequence `s`,
`linearComplexity s = N - (EuclideanDomain.gcd (X ^ N + 1) (periodPoly s N)).natDegree`. -/
theorem linearComplexity_eq_sub_natDegree_gcd {s : ℕ → ZMod 2} {N : ℕ} (hN : 0 < N)
    (hs : Function.Periodic s N) :
    linearComplexity s =
      N - (EuclideanDomain.gcd (X ^ N + 1 : (ZMod 2)[X]) (periodPoly s N)).natDegree := by
  obtain ⟨hfg, hgne, hfne⟩ := linearFeedbackPoly_mul_gcd_zmod2 (s := s) hN
  have hXNdeg : (X ^ N + 1 : (ZMod 2)[X]).natDegree = N := natDegree_X_pow_add_one_zmod2 N
  have hfdeg : (linearFeedbackPoly s N).natDegree =
      N - (EuclideanDomain.gcd (X ^ N + 1 : (ZMod 2)[X]) (periodPoly s N)).natDegree := by
    have hmul := congrArg natDegree hfg
    rw [natDegree_mul hfne hgne, hXNdeg] at hmul
    omega
  rw [← hfdeg, linearComplexity]
  apply le_antisymm
  · exact Nat.sInf_le ⟨linearFeedbackPoly s N, rfl, isFeedbackPoly_linearFeedbackPoly hN hs⟩
  · refine le_csInf ⟨(linearFeedbackPoly s N).natDegree, linearFeedbackPoly s N, rfl,
        isFeedbackPoly_linearFeedbackPoly hN hs⟩ ?_
    rintro L ⟨c, rfl, hc⟩
    obtain ⟨hc0, hdvd⟩ := (isFeedbackPoly_iff_linearFeedbackPoly_dvd hN hs c).mp hc
    have hcne : c ≠ 0 := fun h ↦ by simp [h] at hc0
    exact Polynomial.natDegree_le_of_dvd hdvd hcne

/-- `linearFeedbackPoly s N` is the unique minimal-degree feedback polynomial generating `s` over
`ZMod 2`. -/
theorem eq_linearFeedbackPoly_of_isFeedbackPoly_minimal {s : ℕ → ZMod 2} {N : ℕ} (hN : 0 < N)
    (hs : Function.Periodic s N) {c : (ZMod 2)[X]} (hc : IsFeedbackPoly c s)
    (hdeg : c.natDegree = linearComplexity s) : c = linearFeedbackPoly s N := by
  obtain ⟨hc0, u, rfl⟩ := (isFeedbackPoly_iff_linearFeedbackPoly_dvd hN hs c).mp hc
  have hne : linearFeedbackPoly s N * u ≠ 0 := fun h ↦ by simp [h] at hc0
  have hfne : linearFeedbackPoly s N ≠ 0 := left_ne_zero_of_mul hne
  have hune : u ≠ 0 := right_ne_zero_of_mul hne
  have hle : (linearFeedbackPoly s N).natDegree = linearComplexity s := by
    rw [linearComplexity_eq_sub_natDegree_gcd hN hs]
    obtain ⟨hfg, hgne, _⟩ := linearFeedbackPoly_mul_gcd_zmod2 (s := s) hN
    have hmul := congrArg natDegree hfg
    rw [natDegree_mul hfne hgne, natDegree_X_pow_add_one_zmod2 N] at hmul
    omega
  rw [natDegree_mul hfne hune, hle] at hdeg
  have hu0 : u.natDegree = 0 := by omega
  have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu0
  have hu0ne : u.coeff 0 ≠ 0 := fun h ↦ hune (by rw [huC, h, map_zero])
  have hu1 : u.coeff 0 = 1 := by
    generalize u.coeff 0 = a at hu0ne ⊢
    fin_cases a
    · exact absurd rfl hu0ne
    · rfl
  rw [huC, hu1, map_one, mul_one]

end PeriodicLFSR

/-! ### 3. Cyclotomic classes, cyclotomic numbers, and proper representations -/

section CyclotomicAndRep

/-- The cyclotomic class $C_i^d = \{\alpha^{kd+i} \mid 0 \le k \le f - 1\}$ of order $d$ in
$\mathbb{F}_q^*$ with respect to a primitive element $\alpha$ (`main.tex:232-235`). -/
def cyclotomicClass {F : Type*} [Field F] [DecidableEq F]
    (α : F) (d f i : ℕ) : Finset F :=
  (Finset.range f).image (fun k ↦ α ^ (k * d + i))

/-- The cyclotomic number $(l, m)_d = |(C_l^d + 1) \cap C_m^d|$ of order $d$ (`main.tex:240-244`).
-/
def cyclotomicNumber {F : Type*} [Field F] [DecidableEq F]
    (α : F) (d f l m : ℕ) : ℕ :=
  ((cyclotomicClass α d f l).image (· + 1) ∩ cyclotomicClass α d f m).card

/-- A primitive element $\alpha$ of a finite field $\mathbb{F}_q$ is nonzero. -/
theorem primitiveRoot_ne_zero {F : Type*} [Field F] [Fintype F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) : α ≠ 0 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  exact hα.ne_zero (by omega)

/-- The exponents `α ^ 0, α ^ 1, ..., α ^ (q - 2)` are pairwise distinct. -/
theorem primitiveRoot_pow_inj {F : Type*} [Field F] [Fintype F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {i j : ℕ}
    (hi : i < Fintype.card F - 1) (hj : j < Fintype.card F - 1) (heq : α ^ i = α ^ j) :
    i = j :=
  hα.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) heq

/-- Every nonzero element of a finite field $\mathbb{F}_q$ is of the form $\alpha^i$ for a unique
$0 \le i < q - 1$. -/
theorem primitiveRoot_exists_pow_eq {F : Type*} [Field F] [Fintype F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {x : F} (hx : x ≠ 0) :
    ∃ i < Fintype.card F - 1, α ^ i = x := by
  classical
  let s : Finset F := (Finset.range (Fintype.card F - 1)).image (fun i ↦ α ^ i)
  have hsub : s ⊆ Finset.univ.erase 0 := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨pow_ne_zero i (primitiveRoot_ne_zero hα), Finset.mem_univ _⟩
  have hcard_s : s.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact primitiveRoot_pow_inj hα
      (Finset.mem_range.mp (Finset.mem_coe.mp hi))
      (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hij
  have hcard_nz : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have heq : s = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hxmem : x ∈ s := heq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxmem
  exact ⟨i, Finset.mem_range.mp hi, hix⟩

/-- Cardinality of a cyclotomic class $C_i^d$ when $q = df + 1$. -/
theorem card_cyclotomicClass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) (i : ℕ) :
    (cyclotomicClass α d f i).card = f := by
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul, zero_add] at hq
    have := Fintype.one_lt_card (α := F)
    omega
  rw [cyclotomicClass, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq
  have hk₁' : k₁ < f := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
  have hk₂' : k₂ < f := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
  have hα0 : α ≠ 0 := primitiveRoot_ne_zero hα
  have hcancel : α ^ (k₁ * d) = α ^ (k₂ * d) := by
    dsimp only at heq
    rw [pow_add, pow_add] at heq
    exact mul_right_cancel₀ (pow_ne_zero i hα0) heq
  have hlt1 : k₁ * d < Fintype.card F - 1 := by
    rw [hq, Nat.add_sub_cancel, mul_comm d f]
    exact Nat.mul_lt_mul_of_pos_right hk₁' hdpos
  have hlt2 : k₂ * d < Fintype.card F - 1 := by
    rw [hq, Nat.add_sub_cancel, mul_comm d f]
    exact Nat.mul_lt_mul_of_pos_right hk₂' hdpos
  have hmul : k₁ * d = k₂ * d := primitiveRoot_pow_inj hα hlt1 hlt2 hcancel
  exact Nat.eq_of_mul_eq_mul_right hdpos hmul

/-- The cyclotomic classes $C_0^d, \dots, C_{d-1}^d$ partition $\mathbb{F}_q^*$
(`main.tex:237-239`). -/
theorem biUnion_cyclotomicClass_eq_erase_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) :
    (Finset.range d).biUnion (fun i ↦ cyclotomicClass α d f i) = Finset.univ.erase 0 := by
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul, zero_add] at hq
    have := Fintype.one_lt_card (α := F)
    omega
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, cyclotomicClass, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨i, _, k, _, rfl⟩
    exact pow_ne_zero _ (primitiveRoot_ne_zero hα)
  · intro hx
    obtain ⟨n, hn, rfl⟩ := primitiveRoot_exists_pow_eq hα hx
    refine ⟨n % d, Nat.mod_lt n hdpos, n / d, ?_, ?_⟩
    · rw [hq, Nat.add_sub_cancel] at hn
      exact Nat.div_lt_of_lt_mul hn
    · congr 1
      have := Nat.div_add_mod n d
      rw [mul_comm (n / d) d]
      omega

/-- A proper representation $q = x^2 + 4y^2$ with $\gcd(x, q) = 1$ and $x \equiv 1 \pmod 4$
(`main.tex:246-247`). -/
def IsProperRep (q : ℕ) (x y : ℤ) : Prop :=
  (q : ℤ) = x ^ 2 + 4 * y ^ 2 ∧ IsCoprime x (q : ℤ) ∧ x % 4 = 1

/-- Characterization of `IsProperRep`. -/
theorem isProperRep_iff (q : ℕ) (x y : ℤ) :
    IsProperRep q x y ↔ (q : ℤ) = x ^ 2 + 4 * y ^ 2 ∧ IsCoprime x (q : ℤ) ∧ x % 4 = 1 := by
  exact Iff.rfl

/-- Any integer with a proper representation satisfies $q \equiv 1 \pmod 4$. -/
theorem IsProperRep.mod_four_eq_one {q : ℕ} {x y : ℤ} (h : IsProperRep q x y) : q % 4 = 1 := by
  obtain ⟨heq, _, hx4⟩ := h
  have h1 : (q : ℤ) % 4 = 1 := by
    rw [heq]
    have hx : x = 4 * (x / 4) + 1 := by omega
    rw [hx]
    have : (4 * (x / 4) + 1) ^ 2 + 4 * y ^ 2 =
        4 * (4 * (x / 4) ^ 2 + 2 * (x / 4) + y ^ 2) + 1 := by ring
    rw [this]
    omega
  omega

/-- If $q \equiv 1 \pmod 8$ has proper representation $q = x^2 + 4y^2$, then $y$ is even. -/
theorem IsProperRep.even_y_of_mod_eight {q : ℕ} {x y : ℤ} (h : IsProperRep q x y)
    (hq8 : q % 8 = 1) : Even y := by
  obtain ⟨heq, _, hx4⟩ := h
  have hq8z : (q : ℤ) % 8 = 1 := by omega
  have hx : x = 4 * (x / 4) + 1 := by omega
  have hsq : x ^ 2 % 8 = 1 := by
    rw [hx]
    have : (4 * (x / 4) + 1) ^ 2 = 8 * (2 * (x / 4) ^ 2 + x / 4) + 1 := by ring
    rw [this]
    omega
  have hy2 : (4 * y ^ 2) % 8 = 0 := by omega
  have hy_even : y % 2 = 0 := by
    by_contra hne
    have hyodd : y = 2 * (y / 2) + 1 := by omega
    rw [hyodd] at hy2
    have : 4 * (2 * (y / 2) + 1) ^ 2 = 8 * (2 * (y / 2) ^ 2 + 2 * (y / 2)) + 4 := by ring
    rw [this] at hy2
    omega
  exact ⟨y / 2, by omega⟩

/-- If $q = p^m$ ($p$ prime, $m \ge 1$) has a proper representation, then $p \equiv 1 \pmod 4$. -/
theorem IsProperRep.prime_mod_four_eq_one {q p m : ℕ} {x y : ℤ} (h : IsProperRep q x y)
    (hp : p.Prime) (hm : 1 ≤ m) (hpm : q = p ^ m) : p % 4 = 1 := by
  have hq4 : q % 4 = 1 := IsProperRep.mod_four_eq_one h
  obtain ⟨heq, hcop, hx4⟩ := h
  have hpdvd : (p : ℤ) ∣ (q : ℤ) := by
    rw [hpm]
    exact_mod_cast dvd_pow_self p (by omega : m ≠ 0)
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro hdvd
    have h1 : (p : ℤ) ∣ 1 := by
      obtain ⟨a, b, hab⟩ := hcop
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hdvd a) (dvd_mul_of_dvd_right hpdvd b)
    have hple : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h1)
    have := hp.two_le
    omega
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    have hxne : (x : ZMod p) ≠ 0 := by
      intro hz
      exact hpx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hz)
    refine ⟨(2 * y : ZMod p) * (x : ZMod p)⁻¹, ?_⟩
    have hmod : ((x ^ 2 + 4 * y ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [← heq]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mpr hpdvd
    push_cast at hmod
    have h4 : (4 : ZMod p) * (y : ZMod p) ^ 2 = -((x : ZMod p) ^ 2) :=
      eq_neg_of_add_eq_zero_right hmod
    have : ((2 * (y : ZMod p)) * (x : ZMod p)⁻¹) * ((2 * (y : ZMod p)) * (x : ZMod p)⁻¹) =
        ((4 : ZMod p) * (y : ZMod p) ^ 2) * ((x : ZMod p)⁻¹) ^ 2 := by ring
    rw [this, h4, neg_mul, ← mul_pow, mul_inv_cancel₀ hxne, one_pow]
  have hne3 : p % 4 ≠ 3 := by
    have hcard := FiniteField.isSquare_neg_one_iff.mp hsq
    rwa [ZMod.card p] at hcard
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  omega

end CyclotomicAndRep

/-! ### 4. Jacobsthal sums and SLCE sequences -/

section JacobsthalAndSLCE

/-- The first Jacobsthal sum $I_n(a) = \sum_{c \in \mathbb{F}_q^*} \eta(c^n + a)$
(`main.tex:259-264`). -/
def jacobsthalI {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (a : F) : ℤ :=
  ∑ c ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (c ^ n + a)

/-- Sum formula for `jacobsthalI`. -/
theorem jacobsthalI_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (a : F) :
    jacobsthalI n a = ∑ c ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (c ^ n + a) := by
  rfl

/-- The second Jacobsthal sum $H_n(a) = \sum_{c \in \mathbb{F}_q^*} \eta(c)\eta(c^n + a)$
(`main.tex:259-264`). -/
def jacobsthalH {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (a : F) : ℤ :=
  ∑ c ∈ (Finset.univ : Finset F).erase 0, quadraticChar F c * quadraticChar F (c ^ n + a)

/-- Sum formula for `jacobsthalH`. -/
theorem jacobsthalH_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (a : F) :
    jacobsthalH n a =
      ∑ c ∈ (Finset.univ : Finset F).erase 0, quadraticChar F c * quadraticChar F (c ^ n + a) := by
  rfl

/-- Scaling identity for odd-exponent Jacobsthal sums:
$I_n(b^n a) = \eta(b) I_n(a)$ for odd $n$ and $b \neq 0$. -/
theorem jacobsthalI_mul_pow_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : Odd n) {b : F} (hb : b ≠ 0) (a : F) :
    jacobsthalI n (b ^ n * a) = quadraticChar F b * jacobsthalI n a := by
  unfold jacobsthalI
  rw [Finset.mul_sum]
  have hηpow : quadraticChar F (b ^ n) = quadraticChar F b := by
    rw [map_pow]
    obtain ⟨k, rfl⟩ := hn
    rw [pow_add, pow_mul, pow_one]
    have hsq : (quadraticChar F b) ^ 2 = 1 := quadraticChar_sq_one hb
    rw [hsq, one_pow, one_mul]
  refine Finset.sum_bij (fun c _ ↦ b⁻¹ * c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_erase] at hc ⊢
    exact ⟨mul_ne_zero (inv_ne_zero hb) hc.1, Finset.mem_univ _⟩
  · intro c₁ _ c₂ _ h
    exact mul_left_cancel₀ (inv_ne_zero hb) h
  · intro y hy
    rw [Finset.mem_erase] at hy
    refine ⟨b * y, Finset.mem_erase.mpr ⟨mul_ne_zero hb hy.1, Finset.mem_univ _⟩, ?_⟩
    rw [inv_mul_cancel_left₀ hb]
  · intro c _
    have h1 : c ^ n + b ^ n * a = b ^ n * ((b⁻¹ * c) ^ n + a) := by
      rw [mul_add, ← mul_pow, mul_inv_cancel_left₀ hb]
    rw [h1, map_mul, hηpow]

/-- The Sidel'nikov–Lempel–Cohn–Eastman (SLCE) binary sequence $S_q = (s_0, s_1, \dots)$ of period
$q - 1$ over $\mathbb{F}_2$ (`main.tex:266-273`). -/
def slceSeq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) (i : ℕ) : ZMod 2 :=
  if quadraticChar F (α ^ i + 1) = -1 then 1 else 0

/-- Termwise evaluation formula for `slceSeq`. -/
theorem slceSeq_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) (i : ℕ) :
    slceSeq α i = if quadraticChar F (α ^ i + 1) = -1 then 1 else 0 := by
  rfl

/-- `slceSeq α i = 1` iff `quadraticChar F (α ^ i + 1) = -1`. -/
theorem slceSeq_eq_one_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) (i : ℕ) :
    slceSeq α i = 1 ↔ quadraticChar F (α ^ i + 1) = -1 := by
  rw [slceSeq_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ absurd h01 (by decide), fun h' ↦ absurd h' h⟩

/-- The SLCE sequence is $(q - 1)$-periodic when $\alpha$ is a primitive element of $\mathbb{F}_q$.
-/
theorem periodic_slceSeq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    Function.Periodic (slceSeq α) (Fintype.card F - 1) := by
  intro i
  simp only [slceSeq, pow_add, hα.pow_eq_one, mul_one]

/-- The SLCE polynomial $S_q(x) = \sum_{i=0}^{q-2} s_i x^i \in \mathbb{F}_2[x]$
(`main.tex:276-278`). -/
noncomputable def slcePoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) : (ZMod 2)[X] :=
  periodPoly (slceSeq α) (Fintype.card F - 1)

/-- `slcePoly α` equals `periodPoly (slceSeq α) (Fintype.card F - 1)`. -/
theorem slcePoly_eq_periodPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    slcePoly α = periodPoly (slceSeq α) (Fintype.card F - 1) := by
  rfl

/-- The GCD $\gcd(x^{q-1} + 1, S_q(x)) \in \mathbb{F}_2[x]$ (`main.tex:281`). -/
noncomputable def slceGcd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) : (ZMod 2)[X] :=
  EuclideanDomain.gcd (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) (slcePoly α)

/-- Formula for `slceGcd α`. -/
theorem slceGcd_eq_gcd {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    slceGcd α = EuclideanDomain.gcd (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) (slcePoly α) := by
  rfl

/-- The linear feedback polynomial $(x^{q-1} + 1) / \gcd(x^{q-1} + 1, S_q(x))$ of $S_q$
(`main.tex:280-282`). -/
noncomputable def slceFeedbackPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) : (ZMod 2)[X] :=
  (X ^ (Fintype.card F - 1) + 1) / slceGcd α

/-- Formula for `slceFeedbackPoly α`. -/
theorem slceFeedbackPoly_eq_div {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α : F) :
    slceFeedbackPoly α = (X ^ (Fintype.card F - 1) + 1) / slceGcd α := by
  rfl

/-- The linear complexity $LC_q = q - 1 - \deg(\gcd(x^{q-1} + 1, S_q(x)))$ of $S_q$
(`main.tex:284-286`). -/
noncomputable def slceLinearComplexity {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) : ℕ :=
  (Fintype.card F - 1) - (slceGcd α).natDegree

/-- `slceFeedbackPoly α` coincides with `linearFeedbackPoly (slceSeq α) (Fintype.card F - 1)`. -/
theorem slceFeedbackPoly_eq_linearFeedbackPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) :
    slceFeedbackPoly α = linearFeedbackPoly (slceSeq α) (Fintype.card F - 1) := by
  rw [slceFeedbackPoly, linearFeedbackPoly, slceGcd, slcePoly,
    zmod2_poly_sub_eq_add, zmod2_gcd_comm]

/-- `slceLinearComplexity α` equals the LFSR linear complexity of `slceSeq α`. -/
theorem slceLinearComplexity_eq_linearComplexity {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    slceLinearComplexity α = linearComplexity (slceSeq α) := by
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [slceLinearComplexity, linearComplexity_eq_sub_natDegree_gcd hq (periodic_slceSeq hα),
    slceGcd, slcePoly]

/-- `slceFeedbackPoly α * slceGcd α = X ^ (Fintype.card F - 1) + 1`. -/
theorem slceFeedbackPoly_mul_slceGcd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) :
    slceFeedbackPoly α * slceGcd α = X ^ (Fintype.card F - 1) + 1 := by
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hXNne : (X ^ (Fintype.card F - 1) + 1 : (ZMod 2)[X]) ≠ 0 :=
    X_pow_add_one_ne_zero_zmod2 hq
  have hgne : slceGcd α ≠ 0 :=
    fun h ↦ hXNne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
  rw [slceFeedbackPoly, mul_comm]
  exact EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_left _ _)

/-- Reduction of `slcePoly α` modulo `X ^ d + 1` when `q - 1 = d * f`: the folded polynomial
$S_2(x) = \sum_{t=0}^{d-1} \left(\sum_{k=0}^{f-1} s_{t+kd}\right) x^t \in \mathbb{F}_2[x]$
(`main.tex:317-324`). -/
noncomputable def foldedPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d f : ℕ) : (ZMod 2)[X] :=
  ∑ t ∈ Finset.range d, C (∑ k ∈ Finset.range f, slceSeq α (t + k * d)) * X ^ t

/-- Sum formula for `foldedPoly`. -/
theorem foldedPoly_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d f : ℕ) :
    foldedPoly α d f =
      ∑ t ∈ Finset.range d, C (∑ k ∈ Finset.range f, slceSeq α (t + k * d)) * X ^ t := by
  rfl

/-- Coefficient formula for `foldedPoly`. -/
theorem coeff_foldedPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) (d f t : ℕ) :
    (foldedPoly α d f).coeff t =
      if t < d then ∑ k ∈ Finset.range f, slceSeq α (t + k * d) else 0 := by
  rw [foldedPoly, coeff_finset_sum]
  by_cases ht : t < d
  · rw [ite_eq_left ht, Finset.sum_eq_single t]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro i _ hne
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr ht) hnot
  · rw [ite_eq_right ht]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : t ≠ i := fun h ↦ ht (h ▸ Finset.mem_range.mp hi)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]

/-- `X ^ d + 1` divides `slcePoly α + foldedPoly α d f` when `q = d * f + 1`. -/
theorem X_pow_add_one_dvd_slcePoly_add_foldedPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) {d f : ℕ} (hq : Fintype.card F = d * f + 1) :
    (X ^ d + 1 : (ZMod 2)[X]) ∣ slcePoly α + foldedPoly α d f := by
  have hsub : Fintype.card F - 1 = d * f := by omega
  have hsplit : slcePoly α =
      ∑ t ∈ Finset.range d, ∑ k ∈ Finset.range f, C (slceSeq α (t + k * d)) * X ^ (t + k * d) := by
    rw [slcePoly, periodPoly, hsub]
    have hcard : Finset.range (d * f) =
        (Finset.range d ×ˢ Finset.range f).image (fun p ↦ p.1 + p.2 * d) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · intro hn
        have hdpos : 0 < d := by
          by_contra h
          have : d = 0 := by omega
          simp [this] at hn
        refine ⟨n % d, n / d, ⟨Nat.mod_lt n hdpos, Nat.div_lt_of_lt_mul hn⟩, ?_⟩
        have hdm := Nat.div_add_mod n d
        rw [mul_comm (n / d) d]
        omega
      · rintro ⟨t, k, ⟨ht, hk⟩, rfl⟩
        have hk1 : k + 1 ≤ f := hk
        calc t + k * d < d + k * d := Nat.add_lt_add_right ht _
          _ = (k + 1) * d := by ring
          _ ≤ f * d := Nat.mul_le_mul_right d hk1
          _ = d * f := mul_comm f d
    rw [hcard, Finset.sum_image, Finset.sum_product]
    intro ⟨t₁, k₁⟩ h₁ ⟨t₂, k₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    have ht : t₁ = t₂ := by
      have h1 : (t₁ + k₁ * d) % d = t₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1]
      have h2 : (t₂ + k₂ * d) % d = t₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.1]
      rw [← h1, ← h2, heq]
    subst ht
    have hk : k₁ = k₂ := by
      have hdpos : 0 < d := by omega
      have hmul : k₁ * d = k₂ * d := by omega
      exact Nat.eq_of_mul_eq_mul_right hdpos hmul
    rw [hk]
  have hfold : foldedPoly α d f =
      ∑ t ∈ Finset.range d, ∑ k ∈ Finset.range f, C (slceSeq α (t + k * d)) * X ^ t := by
    simp only [foldedPoly, map_sum, Finset.sum_mul]
  rw [hsplit, hfold, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun t _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun k _ ↦ ?_
  have hterm : C (slceSeq α (t + k * d)) * X ^ (t + k * d) + C (slceSeq α (t + k * d)) * X ^ t =
      C (slceSeq α (t + k * d)) * X ^ t * (X ^ (d * k) + 1) := by
    rw [pow_add, mul_comm k d]
    ring
  rw [hterm]
  exact dvd_mul_of_dvd_right (X_pow_add_one_dvd_X_pow_mul_add_one d k) _

/-- Any divisor `p` of `X ^ d + 1` divides `slcePoly α` iff `p` divides `foldedPoly α d f`. -/
theorem dvd_slcePoly_iff_dvd_foldedPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α : F) {d f : ℕ} (hq : Fintype.card F = d * f + 1) {p : (ZMod 2)[X]}
    (hp : p ∣ X ^ d + 1) :
    p ∣ slcePoly α ↔ p ∣ foldedPoly α d f := by
  have hdiff : p ∣ slcePoly α + foldedPoly α d f :=
    hp.trans (X_pow_add_one_dvd_slcePoly_add_foldedPoly α hq)
  constructor
  · intro h
    have := dvd_add hdiff h
    rwa [add_comm (slcePoly α), add_assoc, zmod2_poly_add_self, add_zero] at this
  · intro h
    have := dvd_add hdiff h
    rwa [add_assoc, zmod2_poly_add_self, add_zero] at this

end JacobsthalAndSLCE

end Papers.arxiv_1810_02599
